# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, the authors.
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
"""Exact Hirzebruch-Riemann-Roch on Bl_l Y (Y a smooth cubic threefold, l a line), with td(Bl_l Y) = td(B)/td(L)
restricted from B = Bl_l P^4 and int_{Bl_l Y} = int_B L . (-).  Objects are K-classes of line bundles
O(aH + bE); Phi_m(O(b)) = j_*(p^*O_l(b) (x) O_E(m)), O_E(1) = O(-E)|_E, is O(bH - mE) - O(bH - (m+1)E).
The classes of pi^* Ku(Y) are the v in pi^* K(Y) with chi(O, v) = chi(O(H), v) = 0 (rank 2).

Checks: the Euler (chi) matrices of Orlov's decomposition and of the decompositions D^I, D^II, D^III and
D^III_{pi/4} of the paper are block upper unitriangular, with the 2 x 2 block of pi^* Ku(Y); the six classes form
a basis of K_num (x) Q; and the pairings used in the proofs.  Writes output/ktheory_lineY.txt.  Run: python -I
ktheory_lineY.py (seconds)."""
import os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


x, E = sp.symbols('x E')
H = x + E
L = 3 * x + 2 * E
G = sp.groebner([x**3, (x + E)**2 * E], E, x, order='grevlex', domain='QQ')


def red(f):
    return G.reduce(sp.expand(f))[1]


def trunc_exp(D, sign=1):
    return red(sum((sign * D)**k / sp.factorial(k) for k in range(5)))


def td_line(D):
    # D / (1 - e^{-D}) = 1 + D/2 + D^2/12 - D^4/720
    return red(1 + D / 2 + D**2 / 12 - D**4 / 720)


def inv_series(f):
    c = f.subs({x: 0, E: 0})
    n = red(f / c - 1)
    out = 1
    p = 1
    for _ in range(5):
        p = red(-p * n)
        out = out + p
    return red(out / c)


tdB = red(td_line(x)**3 * td_line(H)**2 * td_line(E))
tdY = red(tdB * inv_series(td_line(L)))


def intY(f):
    r = sp.Poly(red(L * f), x, E)
    return r.coeff_monomial(x**2 * E**2)


def ch(cls):
    """cls: dict {(a, b): mult} for sum mult * [O(aH + bE)]."""
    return red(sum(mm * trunc_exp(a * H + b * E) for (a, b), mm in cls.items()))


def dual(f):
    p = sp.Poly(sp.expand(f), x, E)
    return sum(c * (-1)**(i + j) * x**i * E**j for (i, j), c in p.terms())


_CH = {}


def _chi_lb(a, b):
    k = (a, b)
    if k not in _CH:
        _CH[k] = intY(trunc_exp(-a[0] * H - a[1] * E) * trunc_exp(b[0] * H + b[1] * E) * tdY)
    return _CH[k]


def chi(A, B):
    """chi(A, B) = sum over the line-bundle terms (bilinear, so symbolic multiplicities are allowed)."""
    return sp.expand(sum(ma * mb * _chi_lb(ka, kb) for ka, ma in A.items() for kb, mb in B.items()))


def lb(a, b=0):
    return {(a, b): 1}


def Phi(m, b):
    return {(b, -m): 1, (b, -m - 1): -1}


def plus(*cs):
    out = {}
    for c in cs:
        for k, v in c.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def neg(c):
    return {k: -v for k, v in c.items()}


say('chi(O) =', chi(lb(0), lb(0)), '; int td =', intY(tdY), '; chi(O(H)) =', chi(lb(0), lb(1)), '; chi(O(x)) =', chi(lb(0), {(1, -1): 1}))
# Ku(Y) classes inside pi^* K(Y) = span O(kH), k = -3..0
c0, c1, c2, c3 = sp.symbols('c0:4')
v = {(0, 0): c0, (-1, 0): c1, (-2, 0): c2, (-3, 0): c3}
eqs = [chi(lb(0), v), chi(lb(1), v)]
sol = sp.solve(eqs, [c0, c1], dict=True)[0]
ku1 = {k: sp.sympify(val).subs(sol).subs({c2: 1, c3: 0}) for k, val in v.items()}
ku2 = {k: sp.sympify(val).subs(sol).subs({c2: 0, c3: 1}) for k, val in v.items()}
ku1 = {k: val for k, val in ku1.items() if val != 0}
ku2 = {k: val for k, val in ku2.items() if val != 0}
say('Ku classes: k1 =', ku1, ', k2 =', ku2, '; Gram on Ku:', [[chi(a, b) for b in (ku1, ku2)] for a in (ku1, ku2)])
KU = ('Ku', None)
DEC = {
    'Orlov <pi*Ku, O, O(H), Phi_0(O), Phi_0(O(1))>': [KU, ('O', lb(0)), ('O(H)', lb(1)), ('Phi0(0)', Phi(0, 0)), ('Phi0(1)', Phi(0, 1))],
    'D^I <Phi_-1(O(-1)), Phi_-1(O), O(-H), pi*Ku, O>': [('Phi-1(-1)', Phi(-1, -1)), ('Phi-1(0)', Phi(-1, 0)), ('O(-H)', lb(-1)), KU, ('O', lb(0))],
    'D^II <Phi_-1(O(-1)), O(-H), Phi_-1(O), pi*Ku, O>': [('Phi-1(-1)', Phi(-1, -1)), ('O(-H)', lb(-1)), ('Phi-1(0)', Phi(-1, 0)), KU, ('O', lb(0))],
    'D^III_pi/4 <O(E-H), Phi_-1(O(-1)), Phi_-1(O), pi*Ku, O>': [('O(E-H)', lb(-1, 1)), ('Phi-1(-1)', Phi(-1, -1)), ('Phi-1(0)', Phi(-1, 0)), KU, ('O', lb(0))],
    'D^III <O(E-H), Phi_-1(O), pi*Ku, O, O(H-E)>': [('O(E-H)', lb(-1, 1)), ('Phi-1(0)', Phi(-1, 0)), KU, ('O', lb(0)), ('O(H-E)', lb(1, -1))],
}
for name, seq in DEC.items():
    cls = []
    for lab, c in seq:
        if c is None:
            cls += [('k1', ku1), ('k2', ku2)]
        else:
            cls.append((lab, c))
    M = sp.Matrix([[chi(a[1], b[1]) for b in cls] for a in cls])
    nb = len(cls)
    ok = True
    for i in range(nb):
        for j in range(i):
            if M[i, j] != 0 and not (cls[i][0] in ('k1', 'k2') and cls[j][0] in ('k1', 'k2')):
                ok = False
        if cls[i][0] not in ('k1', 'k2') and M[i, i] != 1:
            ok = False
    # basis of K_num (x) Q: rank of the Gram matrix
    say(name, ': block upper unitriangular:', ok, '; rank of the Gram matrix:', M.rank())
    say('   ', [c[0] for c in cls], M.tolist())
say('pairings used:')
O_mH = lb(-1)
for lab, A, B in [
    ('chi(Phi_-1(O(b)), O(-H)) for b = -1, 0, 1', None, None),
]:
    pass
for b in (-1, 0, 1):
    say('   chi(Phi_-1(O(%d)), O(-H)) =' % b, chi(Phi(-1, b), O_mH), '; chi(O(-H), Phi_-1(O(%d))) =' % b, chi(O_mH, Phi(-1, b)))
say('   chi(Phi_-1(O), Phi_-1(O(-1))) =', chi(Phi(-1, 0), Phi(-1, -1)), '; chi(Phi_-1(O(-1)), Phi_-1(O)) =', chi(Phi(-1, -1), Phi(-1, 0)))
say('   chi(Phi_-1(G), Phi_-1(G\')) = chi_l(G, G\') on l = P^1 (Phi_-1 fully faithful): e.g. chi(Phi_-1(O(1)), Phi_-1(O)) =',
    chi(Phi(-1, 1), Phi(-1, 0)), '(chi(O(1), O) = 0), chi(Phi_-1(O), Phi_-1(O(2))) =', chi(Phi(-1, 0), Phi(-1, 2)))
say('   K-theory: [O(E-H)] - [O(-H)] - [Phi_-1(O(-1))] =', plus(lb(-1, 1), neg(lb(-1)), neg(Phi(-1, -1))))
say('   chi(O(E-H), O(-H)) =', chi(lb(-1, 1), O_mH), '; chi(Phi_-1(O(-1)), O(E-H)) =', chi(Phi(-1, -1), lb(-1, 1)))
say('   chi(Phi_0(O(1)), Phi_-1(O(-1))) =', chi(Phi(0, 1), Phi(-1, -1)), '(so <Phi_-1(O(-1)), ..., Phi_0(O(1))> is not semiorthogonal)')
say('   duals: [O(E-H)]^v = [O(H-E)]; [Phi_-1(O(b))]^v = -[Phi_0(O(-b))]: check chi against all line bundles:',
    all(chi(lb(a, c), plus(neg(Phi(0, 1)))) == chi(lb(a, c), {(-k[0], -k[1]): vv for k, vv in Phi(-1, -1).items()}) for a in range(-2, 3) for c in range(-2, 3)))
with open(os.path.join(OUT, 'ktheory_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
