# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
#
# Redistribution and use in source and binary forms, with or without modification, are permitted
# provided that the following conditions are met:
# 1. Redistributions of source code must retain the above copyright notice, this list of conditions
#    and the following disclaimer.
# 2. Redistributions in binary form must reproduce the above copyright notice, this list of
#    conditions and the following disclaimer in the documentation and/or other materials provided
#    with the distribution.
# 3. Neither the name of the copyright holder nor the names of its contributors may be used to
#    endorse or promote products derived from this software without specific prior written
#    permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR
# IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
# FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR
# CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER
# IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
# OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Lean data and statements from the certificates output/blp_cert.json and output/bll_cert.json.

Every certificate  d T = sum_k C_k o G_k  is scaled to integer coefficients and printed as an identity of
symbols (see weyl_cert): the Lean side checks it with `ring`.
Usage:  python -I lean_cert_gen.py point|line-nf|line-op   (prints the body of a Lean section)."""
import json
import os
import sys
from functools import reduce as fold
from math import lcm

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
u, v, a, b = sp.symbols('u v a b')
GENSHIFTS = {}


def P(s):
    return sp.expand(sp.sympify(s.replace('^', '**'), locals={'u': u, 'v': v}))


def shifts(op):
    """{'i,j': 'poly(u, v)'} (coefficient of th_u^i th_v^j) -> {(k, l): psi(a, b)} (coefficient of u^k v^l)."""
    out = {}
    for key, c in op.items():
        i, j = map(int, key.split(','))
        for (k, l), q in sp.Poly(P(c), u, v).terms():
            out[(k, l)] = sp.expand(out.get((k, l), 0) + q * a**i * b**j)
    return {m: e for m, e in out.items() if e != 0}


def sym_of_shifts(sh):
    return sp.expand(sum(psi * u**k * v**l for (k, l), psi in sh.items()))


def sym(op):
    return sym_of_shifts(shifts(op))


def th_u(sh, c=1):
    """shifts of th_u o G (times c)."""
    return {m: sp.expand(c * (a + m[0]) * psi) for m, psi in sh.items()}


def denoms(e):
    e = sp.expand(e)
    if e == 0:
        return 1
    return fold(lcm, [int(sp.Rational(q).q) for q in sp.Poly(e, u, v, a, b).coeffs()], 1)


def lean_poly(e, names, width=96, indent='    '):
    e = sp.expand(e)
    if e == 0:
        return '0'
    terms = []
    for mon, q in sorted(sp.Poly(e, u, v, a, b).terms(), reverse=True):
        q = sp.Rational(q)
        assert q.q == 1, q
        q = int(q)
        fac = [('%s ^ %d' % (n, k) if k > 1 else n) for n, k in zip(names, mon) if k > 0]
        mag = abs(q)
        body = ' * '.join(([str(mag)] if mag != 1 or not fac else []) + fac)
        terms.append(('-' if q < 0 else '+', body))
    out, line = [], ('-' if terms[0][0] == '-' else '') + terms[0][1]
    for sg, body in terms[1:]:
        piece = ' %s %s' % (sg, body)
        if len(indent) + len(line) + len(piece) > width:
            out.append(line)
            line = sg + ' ' + body
        else:
            line += piece
    out.append(line)
    return ('\n' + indent).join(out)


def lean_shiftop(sh, names, indent='  '):
    items = []
    for (k, l), psi in sorted(sh.items()):
        un = used_names(psi, names)
        items.append('(%d, %d, fun %s %s => %s)' % (k, l, un[2], un[3],
                                                   lean_poly(psi, names, indent=indent + '    ')))
    return '[' + (',\n' + indent + ' ').join(items) + ']'


def used_names(e, names):
    fs = sp.expand(e).free_symbols
    return [n if x in fs else '_' + n for n, x in zip(names, (u, v, a, b))]


def emit_def(name, e, names, doc):
    return '/-- %s -/\ndef %s (%s : R) : R :=\n    %s\n\n' % (doc, name, ' '.join(used_names(e, names)),
                                                        lean_poly(e, names))


def cert_theorem(name, doc, d, T, R, pairs, names, opnames, defs_prefix, simp_extra=(), tlean=None):
    """pairs: list of (cofactor symbol, generator Lean name, generator scale c) with the cofactor of the scaled
    generator equal to cofactor / c. T, R symbols (R may be 0). Returns (defs, theorem)."""
    pairs = [(sp.expand(sc / c), g) for sc, g, c in pairs if sp.expand(sc) != 0]
    L = fold(lcm, [denoms(x) for x in [d, T, R] + [p for p, _ in pairs]], 1)
    d, R = sp.expand(L * d), sp.expand(L * R)
    pairs = [(sp.expand(L * p), g) for p, g in pairs]
    defs, rhs, unfold = [], [], set()
    if R != 0:
        rhs.append('(%s)' % lean_poly(R, names, indent='      '))
    for k, (p, g) in enumerate(pairs):
        if len(sp.Poly(p, u, v, a, b).terms()) > 6:
            dn = '%s_%d' % (defs_prefix, k)
            defs.append(emit_def(dn, p, names, 'A cofactor of `%s`.' % name))
            rhs.append('comp %s %s %s' % (dn, g, ' '.join(names)))
            unfold.add(dn)
        else:
            rhs.append('comp (fun %s => %s) %s %s' % (' '.join(used_names(p, names)), lean_poly(p, names, indent='      '),
                                                     g, ' '.join(names)))
        unfold.add(g)
    if tlean is not None:
        tstr = '%s %s' % (tlean[0], ' '.join(names))
        unfold.add(tlean[1])
    elif len(sp.Poly(T, u, v, a, b).terms()) > 30:
        defs.insert(0, emit_def(name + '_T', T, names, 'The operator of `%s`.' % name))
        unfold.add(name + '_T')
        tstr = '%s_T %s' % (name, ' '.join(names))
    else:
        tstr = lean_poly(T, names, indent='      ')
    lhs = tstr if d == 1 else '(%s) * (%s)' % (lean_poly(d, names, indent='      '), tstr)
    simp = ['comp'] + sorted(unfold) + list(simp_extra) + [
        'List.map_cons', 'List.map_nil', 'List.sum_cons', 'List.sum_nil']
    thm = '/-- %s -/\ntheorem %s (%s : R) :\n    %s =\n      %s := by\n  simp only [%s]\n  ring\n' % (
        doc, name, ' '.join(names), lhs, '\n      + '.join(rhs), ', '.join(simp))
    return ''.join(defs), thm


def nf_block(certs, names, opnames, gens, prefix, thnames):
    out = []
    for c in certs:
        a0, b0 = c['monomial']
        var = 0 if c['op'] == thnames[0][0] else 1
        T = a**(a0 + (var == 0)) * b**(b0 + (var == 1))
        if not c['A1'] and not c['A2']:
            continue
        nm = '%s_%s_%d_%d' % (prefix, thnames[var][1], a0, b0)
        doc = 'Normal form of `%s ∘ %s` modulo `P₁`, `P₂`.' % (
            thnames[var][2], mono_str(a0, b0, thnames))
        pairs = [(sym(c['A1']), gens[0], 1), (sym(c['A2']), gens[1], 1)]
        df, th = cert_theorem(nm, doc, P(c['d']), T, sym(c['R']), pairs, names, opnames, nm)
        out.append(df + th)
    return '\n'.join(out)


def mono_str(a0, b0, thnames):
    parts = []
    for k, (_, _, n) in zip((a0, b0), thnames):
        if k == 1:
            parts.append(n)
        elif k > 1:
            parts.append('%s^%d' % (n, k))
    return ' '.join(parts) if parts else '1'


def main(which):
    if which == 'point':
        C = json.load(open(os.path.join(OUT, 'blp_cert.json')))
        names = ['y', 's', 'a', 'b']
        out = ['-- generated by lean_cert_gen.py point']
        n1 = shifts(C['n1'])
        sh = {'P1ops': shifts(C['P1']), 'P2ops': shifts(C['P2']), 'n1ops': n1, 'thn1ops': th_u(n1)}
        for nm, s_ in sh.items():
            GENSHIFTS[nm] = max(max(m) for m in s_)
            out.append('/-- The terms of `%s`. -/\ndef %s : ShiftOp R :=\n  %s\n' % (nm[:-3], nm, lean_shiftop(s_, names)))
        out.append(nf_block(C['normal_forms'], names, None, ['P1ops', 'P2ops'], 'nf',
                            [('th_y', 'y', 'θ_y'), ('th_s', 's', 'θ_s')]))
        for st in C['stability']:
            nm = {'th_y^2 n1': 'stab_yy', 'th_s n1': 'stab_s', 'th_s th_y n1': 'stab_sy'}[st['target']]
            tsh = {'stab_yy': th_u(th_u(n1)), 'stab_s': {m: sp.expand((b + m[1]) * p) for m, p in n1.items()},
                   'stab_sy': {m: sp.expand((b + m[1]) * p) for m, p in th_u(n1).items()}}[nm]
            pairs = [(sym(st['B0']), 'n1ops', 1), (sym(st['B1']), 'thn1ops', 1), (sym(st['A1']), 'P1ops', 1),
                     (sym(st['A2']), 'P2ops', 1)]
            df, th = cert_theorem(nm, 'Stability of `N`: `%s` lies in `K n₁ + K θ_y n₁` modulo `P₁`, `P₂`.'
                                  % st['target'].replace('th_y', 'θ_y').replace('th_s', 'θ_s').replace('n1', 'n₁'),
                                  P(st['d']), sym_of_shifts(tsh), 0, pairs, names, None, nm,
                                  tlean={'stab_yy': ('comp (fun _ _ a _ => a) thn1ops', 'thn1ops'),
                                         'stab_s': ('comp (fun _ _ _ b => b) n1ops', 'n1ops'),
                                         'stab_sy': ('comp (fun _ _ _ b => b) thn1ops', 'thn1ops')}[nm])
            out.append(df + th)
        op = C['operator']
        pairs = [(sym(op['B0']), 'n1ops', 1), (sym(op['B1']), 'thn1ops', 1), (sym(op['A1']), 'P1ops', 1),
                 (sym(op['A2']), 'P2ops', 1)]
        df, th = cert_theorem('Ls_mem', '**`𝓛_s` lies in the left ideal of `P₁`, `P₂`, `n₁`.**', P(op['d']),
                              sym(C['L']), 0, pairs, names, None, 'Ls_cof')
        out.append(df + th)
        print('\n'.join(out))
    elif which in ('line-nf', 'line-op'):
        C = json.load(open(os.path.join(OUT, 'bll_cert.json')))
        if which == 'line-nf':
            Q = C['Q']
            names = ['q1', 'q2', 'a', 'b']
            n1 = shifts(Q['n1'])
            g = [n1, th_u(n1), th_u(th_u(n1))]
            sh = {'P1ops': shifts(Q['P1']), 'P2ops': shifts(Q['P2']), 'n1ops': g[0], 'thn1ops': g[1], 'th2n1ops': g[2]}
            out = ['-- generated by lean_cert_gen.py line-nf']
            for nm, s_ in sh.items():
                GENSHIFTS[nm] = max(max(m) for m in s_)
                out.append('/-- The terms of `%s`. -/\ndef %s : ShiftOp R :=\n  %s\n' % (nm[:-3], nm, lean_shiftop(s_, names)))
            out.append(nf_block(Q['normal_forms'], names, None, ['P1ops', 'P2ops'], 'nf',
                                [('th_1', '1', 'θ₁'), ('th_2', '2', 'θ₂')]))
            for st in Q['stability']:
                nm = {'th_1^3 n1': 'stab_111', 'th_2 n1': 'stab_2', 'th_2 th_1 n1': 'stab_21',
                      'th_2 th_1^2 n1': 'stab_211'}[st['target']]
                thv = lambda sh_: {m: sp.expand((b + m[1]) * p) for m, p in sh_.items()}
                tsh = {'stab_111': th_u(g[2]), 'stab_2': thv(g[0]), 'stab_21': thv(g[1]), 'stab_211': thv(g[2])}[nm]
                pairs = [(sym(st['B'][0]), 'n1ops', 1), (sym(st['B'][1]), 'thn1ops', 1),
                         (sym(st['B'][2]), 'th2n1ops', 1), (sym(st['A1']), 'P1ops', 1), (sym(st['A2']), 'P2ops', 1)]
                df, th = cert_theorem(nm, 'Stability of `N`: `%s` lies in `K n₁ + K θ₁ n₁ + K θ₁² n₁` modulo '
                                      '`P₁`, `P₂`.' % st['target'].replace('th_1', 'θ₁').replace('th_2', 'θ₂')
                                      .replace('n1', 'n₁').replace('^2', '²').replace('^3', '³'),
                                      P(st['d']), sym_of_shifts(tsh), 0, pairs, names, None, nm,
                                      tlean={'stab_111': ('comp (fun _ _ a _ => a) th2n1ops', 'th2n1ops'),
                                             'stab_2': ('comp (fun _ _ _ b => b) n1ops', 'n1ops'),
                                             'stab_21': ('comp (fun _ _ _ b => b) thn1ops', 'thn1ops'),
                                             'stab_211': ('comp (fun _ _ _ b => b) th2n1ops', 'th2n1ops')}[nm])
                out.append(df + th)
            print('\n'.join(out))
        else:
            Tt = C['t']
            names = ['t', 'q', 'a', 'b']
            n1 = shifts(Tt['n1'])
            g = [n1, th_u(n1, sp.Rational(1, 2)), th_u(th_u(n1, sp.Rational(1, 2)), sp.Rational(1, 2))]
            gens = [('P1ops', shifts(Tt['P1'])), ('P2ops', shifts(Tt['P2'])), ('n1ops', g[0]),
                    ('thn1ops', g[1]), ('th2n1ops', g[2])]
            scale = {}
            out = ['-- generated by lean_cert_gen.py line-op']
            for nm, s_ in gens:
                c = fold(lcm, [denoms(p) for p in s_.values()], 1)
                scale[nm] = c
                GENSHIFTS[nm] = max(max(m) for m in s_)
                out.append('/-- The terms of `%d %s`. -/\ndef %s : ShiftOp R :=\n  %s\n'
                           % (c, nm[:-3], nm, lean_shiftop({m: c * p for m, p in s_.items()}, names)))
            out.append('-- scales: %s' % scale)
            B = Tt['B']
            pairs = [(sym(B[0]), 'n1ops', scale['n1ops']), (sym(B[1]), 'thn1ops', scale['thn1ops']),
                     (sym(B[2]), 'th2n1ops', scale['th2n1ops']), (sym(Tt['A1']), 'P1ops', scale['P1ops']),
                     (sym(Tt['A2']), 'P2ops', scale['P2ops'])]
            df, th = cert_theorem('L9_mem', '**`t^19 𝓛_s` lies in the left ideal of `P₁`, `P₂`, `n₁`.**',
                                  P(Tt['d']), sym(Tt['L9tN']), 0, pairs, names, None, 'L9_cof')
            out.append(df + th)
            print('\n'.join(out))


if __name__ == '__main__':
    main(sys.argv[1])
