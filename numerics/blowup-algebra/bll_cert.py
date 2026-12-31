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
"""Certificates for the D-module steps of the asymptotic-structure lemma of the line blow-up
(lem:bll-H0(1); appendix sec:suppA-line-algebra), in D = Q[Q1, Q2]<th_1, th_2> (u = Q1, v = Q2):

 1. normal forms: for each of the twelve standard monomials th_1^a th_2^b (a <= 3, b <= 2) and each of th_1, th_2,
    th o th_1^a th_2^b = sum_std c_m th^m + A1 o P1 + A2 o P2, with c_m in Q[Q1, Q2] (no denominator);
 2. stability of N = K n1 + K th_1 n1 + K th_1^2 n1: th_1^3 n1, th_2 n1, th_2 th_1 n1, th_2 th_1^2 n1 lie in
    Q[Q] n1 + Q[Q] th_1 n1 + Q[Q] th_1^2 n1 + D P1 + D P2;
 3. the operator: on the Euler line Q1 = w^2, Q2 = s w the operator L9 = sum_k p_k(w, s) th_w^k (output/L9_line.txt,
    written by bll_h0.py) lies in the left ideal of P1, P2 and n1. With t = w, Q1 = t^2, th_1 = th_t / 2, th_2 = th_Q2
    and th_w = th_t + th_Q2 (at fixed s), the identity is checked in Q[t, Q2]<th_t, th_Q2> (u = t, v = Q2):
    d t^N L9 = B0 o n1 + B1 o th_1 n1 + B2 o th_1^2 n1 + A1 o P1 + A2 o P2.
Every certificate is verified a second time through symbols. Writes output/bll_cert.json and output/bll_cert.txt.
Run:  python -I bll_cert.py  (python-flint, sympy; needs output/L9_line.txt from bll_h0.py)."""
import json
import os
import sys

import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import weyl_cert as W

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


u, v = W.U, W.V
one = W.ONE
T = lambda a, b: {(a, b): one}


def lin(c1, c2, c0):
    return W.clean({(0, 0): c0 * one, (1, 0): c1 * one, (0, 1): c2 * one})


def ops(th1):
    """P1, P2, n1 with th_1 = th1 * th_u (th1 = 1 in the Q-coordinates, 1/2 in the t-coordinates), Q1 = q1, Q2 = v."""
    q1 = u if th1 == 1 else u**2
    t1 = lin(th1, 0, 0)
    t1p = lambda c1, c2, c0: lin(th1 * c1, c2, c0)
    R1 = W.compose(t1p(1, 2, 1), t1p(-1, 1, 0))
    R2 = W.compose(t1p(1, 2, 1), t1p(1, 2, 2))
    t1_4 = W.compose(W.compose(t1, t1), W.compose(t1, t1))
    P1 = W.add(t1_4, W.neg(W.scale(q1, R1)))
    P2 = W.add(W.compose(T(0, 2), t1p(-1, 1, 0)), W.scale(v, R2))
    t1_2 = W.compose(t1, t1)
    n1 = W.add(W.scale(3 * one, W.compose(t1_2, t1)), W.scale(-6 * one, W.compose(t1_2, T(0, 1))),
               W.scale(4 * one, W.compose(t1, T(0, 2))), W.scale(3 * q1, t1p(1, -1, 0)),
               W.scale(8 * v, W.compose(t1, t1p(1, 2, 1))))
    return P1, P2, n1, t1


reducible = lambda m: 1 if m[1] >= 3 else (0 if m[0] >= 4 else None)
std = [(a, b) for b in range(3) for a in range(4)]
cert = {}

# 1-2. Q-coordinates
P1, P2, n1, t1 = ops(1)
rels = [(P1, (4, 0)), (P2, (0, 3))]
gens = [P1, P2]
assert P1[(4, 0)] == one and P2[(0, 3)] == one
nfs, ok, dens = [], True, set()
for (a, b) in std:
    for var, name in ((0, 'th_1'), (1, 'th_2')):
        tgt = T(a + 1, b) if var == 0 else T(a, b + 1)
        d, R, C = W.reduce(tgt, rels, reducible)
        ok &= W.verify_symbol(d, tgt, C + [{(0, 0): one}], gens + [R])
        dens.add(str(d))
        nfs.append({'op': name, 'monomial': [a, b], 'd': d, 'R': R, 'A1': C[0], 'A2': C[1]})
say('1. normal forms of th_1, th_2 on the 12 standard monomials th_1^a th_2^b (a <= 3, b <= 2): 24 certificates',
    'verified through symbols:', ok, '; denominators:', dens,
    '; max total degree of the coefficients in Q:', max(c.total_degree() for x in nfs for c in x['R'].values()))
cert['Q'] = {'P1': P1, 'P2': P2, 'n1': n1, 'normal_forms': nfs, 'stability': []}
g = [n1, W.th(0, n1), W.th(0, W.th(0, n1))]
for name, tgt in (('th_1^3 n1', W.th(0, g[2])), ('th_2 n1', W.th(1, g[0])), ('th_2 th_1 n1', W.th(1, g[1])),
                  ('th_2 th_1^2 n1', W.th(1, g[2]))):
    d, Bs, Cs = W.membership(tgt, rels, reducible, std, g)
    good = W.verify_symbol(d, tgt, Bs + Cs, g + gens)
    cert['Q']['stability'].append({'target': name, 'd': d, 'B': Bs, 'A1': Cs[0], 'A2': Cs[1]})
    say('2. %s: d =' % name, d, '; verified:', good, '; sizes B0, B1, B2, A1, A2:', [W.size(x) for x in Bs + Cs])

# 3. t-coordinates
import flint
P1t, P2t, n1t, t1t = ops(flint.fmpq(1, 2))
relst = [(P1t, (4, 0)), (P2t, (0, 3))]
gt = [n1t, W.compose(t1t, n1t), W.compose(t1t, W.compose(t1t, n1t))]
w, s = sp.symbols('w s')
pk = {}
for line in open(os.path.join(OUT, 'L9_line.txt')):
    if line.startswith('p_'):
        k, e = line.split('=', 1)
        pk[int(k.strip()[2:])] = sp.expand(sp.sympify(e, locals={'w': w, 's': s}))
N = max(sp.degree(pk[k], s) for k in pk)
tw = lin(1, 1, 0)
L9 = {}
pw = {(0, 0): one}
for k in range(10):
    P = sp.Poly(sp.expand(pk[k] * w**N), w, s)
    coef = W.CTX2.from_dict({(i - j, j): flint.fmpq(int(c.p), int(c.q)) for (i, j), c in P.terms()})
    L9 = W.add(L9, W.scale(coef, pw))
    pw = W.compose(tw, pw)
d, Bs, Cs = W.membership(L9, relst, reducible, std, gt)
good = W.verify_symbol(d, L9, Bs + Cs, gt + [P1t, P2t])
say('3. t^%d L9 in Q[t, Q2]<th_t, th_Q2>: d =' % N, d.factor(), '; verified through symbols:', good)
say('   sizes (terms) B0, B1, B2, A1, A2:', [W.size(x) for x in Bs + Cs],
    '; orders of A1, A2:', [max(a + b for (a, b) in x) for x in Cs])
cert['t'] = {'N': N, 'P1': P1t, 'P2': P2t, 'n1': n1t, 'L9tN': L9, 'd': d, 'B': Bs, 'A1': Cs[0], 'A2': Cs[1]}


def walk(x):
    if isinstance(x, dict) and x and all(isinstance(k, tuple) for k in x):
        return {'%d,%d' % k: str(v) for k, v in x.items()}
    if isinstance(x, dict):
        return {k: walk(v) for k, v in x.items()}
    if isinstance(x, list):
        return [walk(v) for v in x]
    if isinstance(x, (str, int)):
        return x
    return str(x)


with open(os.path.join(OUT, 'bll_cert.json'), 'w') as fh:
    json.dump(walk(cert), fh, indent=1)
with open(os.path.join(OUT, 'bll_cert.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
