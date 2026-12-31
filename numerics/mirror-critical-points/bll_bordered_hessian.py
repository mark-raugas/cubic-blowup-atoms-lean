# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Run from this folder: python -I bll_bordered_hessian.py
"""Bordered Hessian of W_0|Z_R at the conifold point of the Bl_l X mirror.

W_0 = t2+t3+t4+t1 t2 t3 t4,  W_1 = s/P + t5 + t1,  P = t1...t5,
in logarithmic coordinates x_i = log t_i.  Exact (sympy), parametrised by
r in (0, 2^{-1/2}) as in the proof of Lemma bll-osc(2).
"""
import sympy as sp

r = sp.symbols('r', positive=True)
x = sp.symbols('x1:6', real=True)
s = sp.symbols('s', positive=True)
t = [sp.exp(xi) for xi in x]
P = sp.Mul(*t)
W0 = t[1] + t[2] + t[3] + t[0]*t[1]*t[2]*t[3]
W1 = s/P + t[4] + t[0]
mu = sp.symbols('mu')

# critical point, from the Lagrange equations (derived in MEMO):
t1 = (1 - 2*r**2)/3
a = r/t1                     # t2 = t3 = t4 = a
t5 = (1 - t1)/2
s_r = r**3*(1 + r**2)**2/(1 - 2*r**2)**2
m = t1*a**3
p = t5                       # p = s/P = t5 at the critical point
mu_r = -(a + m)/p

sub = {x[0]: sp.log(t1), x[1]: sp.log(a), x[2]: sp.log(a), x[3]: sp.log(a),
       x[4]: sp.log(t5), s: s_r}

# 1. the point lies on Z_R and the Lagrange equations hold
assert sp.simplify(W1.subs(sub) - 1) == 0
grad0 = [sp.diff(W0, xi) for xi in x]
grad1 = [sp.diff(W1, xi) for xi in x]
for g0, g1 in zip(grad0, grad1):
    assert sp.simplify((g0 - mu_r*g1).subs(sub)) == 0
# 2. value = f(t_c) of the Lemma
assert sp.simplify(W0.subs(sub) - 9*r*(1 - r**2)/(1 - 2*r**2)**2) == 0

# 3. bordered Hessian
L = W0 - mu*W1
H = sp.Matrix(5, 5, lambda i, j: sp.diff(L, x[i], x[j]))
B = sp.zeros(6, 6)
for i in range(5):
    B[0, i+1] = B[i+1, 0] = grad1[i]
    for j in range(5):
        B[i+1, j+1] = H[i, j]
Bs = B.subs(sub).subs(mu, mu_r)
D = sp.factor(sp.simplify(Bs.det()))
print('bordered Hessian determinant =', D)
num, den = sp.fraction(sp.together(D))
print('numerator factors:', sp.factor_list(num))
print('denominator factors:', sp.factor_list(den))
# 4. closed form: D = -81 r^4 (1+r^2)(1+3r^2-2r^4)/(1-2r^2)^5, negative on (0, 2^{-1/2})
target = -81*r**4*(1 + r**2)*(1 + 3*r**2 - 2*r**4)/(1 - 2*r**2)**5
assert sp.cancel(D - target) == 0
# 5. entries of the Hessian block and border (the shape used in CubicBlowupAtoms.BlowupLineConifold)
Hs = H.subs(sub).subs(mu, mu_r).applyfunc(sp.factor)
g = sp.Matrix([sp.factor(gi.subs(sub)) for gi in grad1])
print('Hessian block:', Hs.tolist())
print('border:', g.T.tolist())
# 6. the restricted Hessian on ker(grad W1) is positive definite at sample r (a minimum)
for rv in [sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(7, 10)]:
    Hn = Hs.subs(r, rv)
    N = sp.Matrix.hstack(*g.subs(r, rv).T.nullspace())
    Hr = N.T*Hn*N
    minors = [Hr[:k, :k].det() for k in range(1, 5)]
    print(rv, 'leading minors of restricted Hessian:', minors)
    assert all(m > 0 for m in minors)
# 7. the canonical point s = 1: r(1), T(r(1)) = xi_0(1), D(r(1))
r1 = sp.nsolve(r**3*(1 + r**2)**2 - (1 - 2*r**2)**2, r, 0.5)
print('s=1: r =', r1, ' xi_0(1) =', (9*r*(1 - r**2)/(1 - 2*r**2)**2).subs(r, r1),
      ' t_c =', ((1 - 2*r**2)/3).subs(r, r1), ' D =', target.subs(r, r1))
print('OK')
