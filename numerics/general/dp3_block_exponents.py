# SPDX-License-Identifier: BSD-3-Clause
"""Cubic-surface centre: the exponents of the regular part of the rank-8 block are real.

Setting of ../block_ode.py (case dp3): with y_1 = 1/t, y_2 = s/t^2 (t = z) the ambient charges of
Bl_S X, S = X cap P^3, are annihilated by
    theta_e^2 + y_1 (theta_H + theta_e + 1),     theta_H^5 - 3 y_2 (3 theta_H + 1)(3 theta_H + 2)(theta_H + theta_e + 1).
A formal solution in the block of the eigenvalue 0 (Batyrev frame) is t^a (c_0(s) + c_1(s) t + ...).
The lowest equations are, with eta = s d/ds,
    (1 - a - eta) c_0 = 0,   (a + eta) c_1 = (a + 2 eta)^2 c_0,   (3 eta + 1)(3 eta + 2)(a + eta) c_1 = 0,
hence c_0 = s^(1-a) and (4 - 3a)(5 - 3a)(2 - a)^2 = 0: the exponent a lies in {4/3, 5/3, 2}, all real.
These operators are the unreduced system, of rank 12 (the Batyrev ring), in which the eigenvalue 0 has
multiplicity 3; the ambient part (rank 8) has multiplicity 2 there, so two of the three exponents occur
in the ambient block.  Which two is not decided here (by Iritani's decomposition, 4/3 and 5/3, the
exponents 1/3, 2/3 of the regular part of the quantum connection of S shifted by 1); reality is all that
the supplement uses.
The script re-derives these three equations and then tests each candidate to higher order, with
c_k = sum_{j <= k} g_{k,j} s^(1-a-j).  Exact rational arithmetic.
Run:  python -I dp3_block_exponents.py > output/dp3_block_exponents.txt
"""
import sympy as sp

s, t, a = sp.symbols('s t a')
eta_ = sp.Symbol('eta')

def operators(G, aval):
    th1 = lambda f: sp.expand(-(aval * f + t * sp.diff(f, t) + 2 * s * sp.diff(f, s)))
    th2 = lambda f: sp.expand(s * sp.diff(f, s))
    L2 = lambda f: th2(f) + th1(f) + f
    e1 = th1(th1(G)) + L2(G) / t
    H5 = G
    for _ in range(5): H5 = th2(H5)
    inner = L2(G); inner = 3 * th2(inner) + 2 * inner; inner = 3 * th2(inner) + inner
    e2 = H5 - 3 * s / t**2 * inner
    return sp.expand(e1), sp.expand(e2)

# --- lowest equations, symbolic a
c0, c1 = sp.Function('c0')(s), sp.Function('c1')(s)
e1, e2 = operators(c0 + c1 * t, a)
def in_eta(expr, fs):
    out = {}
    for f in fs:
        poly = 0
        for k in range(8, -1, -1):
            co = expr.coeff(sp.Derivative(f, (s, k))) if k else expr.coeff(f)
            poly += sp.cancel(co / s**k) * sp.prod([eta_ - j for j in range(k)])
        out[str(f.func)] = sp.factor(poly)
    return out
print('eq1, t^-1:', in_eta(e1.coeff(t, -1), [c0]))
print('eq1, t^0 :', in_eta(e1.coeff(t, 0), [c0, c1]))
print('eq2, t^-2:', in_eta(e2.coeff(t, -2), [c0]))
print('eq2, t^-1:', in_eta(e2.coeff(t, -1), [c0, c1]))
print('with eta c_0 = (1-a) c_0:  (3eta+1)(3eta+2)(a+2eta)^2 at eta = 1-a  =',
      sp.factor(((3 * eta_ + 1) * (3 * eta_ + 2) * (a + 2 * eta_)**2).subs(eta_, 1 - a)))

# --- higher order test of each candidate
K = 5
for av in (sp.Rational(4, 3), sp.Rational(5, 3), sp.Integer(2)):
    gam = {(k, j): (sp.Integer(1) if (k, j) == (0, 0) else sp.Symbol('g_%d_%d' % (k, j)))
           for k in range(K + 1) for j in range(k + 1)}
    G = sum(gam[k, j] * t**k * s**(-j) for k in range(K + 1) for j in range(k + 1))   # times t^a s^(1-a)
    # conjugate the operators by s^(1-a): s d/ds -> s d/ds + (1 - a)
    th1 = lambda f: sp.expand(-(av * f + t * sp.diff(f, t) + 2 * (s * sp.diff(f, s) + (1 - av) * f)))
    th2 = lambda f: sp.expand(s * sp.diff(f, s) + (1 - av) * f)
    L2 = lambda f: th2(f) + th1(f) + f
    e1 = sp.expand(th1(th1(G)) + L2(G) / t)
    H5 = G
    for _ in range(5): H5 = th2(H5)
    inner = L2(G); inner = 3 * th2(inner) + 2 * inner; inner = 3 * th2(inner) + inner
    e2 = sp.expand(H5 - 3 * s / t**2 * inner)
    S_ = sp.Symbol('S')                      # S = 1/s
    eqs = []
    for e, top in ((e1, K - 2), (e2, K - 3)):
        p = sp.Poly(sp.expand((e * t**2).subs(s, 1 / S_) * S_), t, S_)
        for (i, j), co in p.terms():
            if i - 2 <= top: eqs.append(co)
    unknowns = [v for v in gam.values() if v != 1]
    sol = sp.solve(eqs, unknowns, dict=True)
    print('a = %s: %d equations up to t^%d resp. t^%d: %s' % (av, len(eqs), K - 2, K - 3,
          'formal solution exists' if sol else 'NO formal solution'))
    if sol:
        print('     c_1 = (%s) s^(1-a) + (%s) s^(-a)' % (sol[0].get(gam[1, 0], gam[1, 0]), sol[0].get(gam[1, 1], gam[1, 1])))
