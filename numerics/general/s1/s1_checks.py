# SPDX-License-Identifier: BSD-3-Clause
"""Cubic-surface centre: certificates for Proposition gc:prop:dp3(3) and the text after it.

(1) Indicial certificate for the block of the centre (eigenvalue -1 in the frame of dp3_connection.py,
    0 in the supplement).  N = A - u, kappa spans ker N, ell spans the left kernel, ell mu kappa = 0, and the
    row vector a with a N = ell (rho + 1 + mu) gives a (rho + mu) kappa = -3s(3rho + 1)(3rho + 2).
    Hence a formal solution exp(-u/z) z^rho (v_0 + v_1 z + ...) with v_0 != 0 has rho in {-1/3, -2/3}:
    no exponent of the block is an integer.  Also: ker N is spanned by kappa (explicit partial inverse).
(2) The same for the atom block (eigenvalue 0 here, 1 in the supplement): the polynomial is rho(rho + 1).
(3) The cubic surface itself: the block of -6 of h* on (1, h, pt), mu = diag(-1, 0, 1): residue after
    the formal reduction, eigenvalues -1/3, -2/3 (the exponents 1/3, 2/3 of the regular part, mod Z).
(4) Serre operator of B_8 = O_S^perp in D^b(S) = <B_8, O_S> on its W(E6)-invariant numerical classes:
    Gram matrix [[-1, 0], [3, -3]] in the basis [O] - [pt], [O(K)] - [O]; G^{-1} G^T has characteristic
    polynomial x^2 + x + 1 (eigenvalues the primitive cube roots of unity), as the formal monodromy of the
    block of the centre requires; on the rank-0 classes (0, alpha, 0) the form is symmetric.
Run:  python -I s1_checks.py > output/s1_checks.txt
"""
import sympy as sp

s, rho, x = sp.symbols('s rho x')
A = sp.Matrix([[0, 12*s, 0, 18*s, 18*s, 72*s**2, 0, 180*s**2],
               [2, 0, 1, 30*s, 0, 45*s, 45*s, 0],
               [1, 0, -1, 12*s, 12*s, 0, 0, 72*s**2],
               [0, 2, 0, 0, 1, 12*s, 0, 18*s],
               [0, 1, 2, 0, -1, 30*s, 30*s, 0],
               [0, 0, 0, 2, 0, 0, 1, 0],
               [0, 0, 0, 1, 2, 0, -1, 12*s],
               [0, 0, 0, 0, 0, 3, 2, 0]])          # c_1* on b = (1, H, eta, H^2, H eta, H^3, H^2 eta, H^4), q_e = 1
mu = sp.diag(-2, -1, -1, 0, 0, 1, 1, 2)
I8 = sp.eye(8)
Z = lambda M: M.applyfunc(sp.cancel) == sp.zeros(*M.shape)

print('(1) centre block, u = -1')
N = A + I8
kap = sp.Matrix([0, 0, 0, 0, -6*s, -1, 1, 1])
ell = sp.Matrix([[-1, 0, 1, 6*s, 0, 0, 0, 0]])
a = sp.Matrix([[0, -rho, rho + 1, 0, rho, 15*rho*s, -6*s*(rho + 1), 0]])
print('    N kappa = 0:', Z(N * kap), '  ell N = 0:', Z(ell * N), '  ell kappa = 0:', Z(ell * kap),
      '  ell mu kappa = 0:', Z(ell * mu * kap))
print('    a N = ell (rho + 1 + mu):', Z(a * N - ell * ((rho + 1) * I8 + mu)))
print('    a (rho + mu) kappa =', sp.factor((a * (rho * I8 + mu) * kap)[0]))
# partial inverse: Q N = I - kappa e_8^T  (so N v = 0 implies v = v_8 kappa)
Qs = sp.Matrix(8, 8, sp.symbols('q0:64'))
e8 = sp.Matrix([[0, 0, 0, 0, 0, 0, 0, 1]])
sol = sp.solve(list(Qs * N - (I8 - kap * e8)), list(Qs), dict=True)[0]
Q = Qs.subs(sol)
Q = Q.subs({v: 0 for v in Q.free_symbols if v != s})
Qn = (6 * s * (432 * s + 1) * Q).applyfunc(sp.factor)
print('    6s(432s + 1) Q =', Qn.tolist())
print('    check Qn N = 6s(432s + 1)(I - kappa e_8^T):', Z(Qn * N - 6 * s * (432 * s + 1) * (I8 - kap * e8)),
      ' (so for s != 0, -1/432, N v = 0 implies v = v_8 kappa)')

print('(2) atom block, u = 0')
N0 = A
k0 = N0.nullspace()
l0 = N0.T.nullspace()
assert len(k0) == 1 and len(l0) == 1
k0 = k0[0]; l0 = l0[0].T
print('    kernel', list(k0.applyfunc(sp.factor)), ' left kernel', list(l0.applyfunc(sp.factor)),
      ' ell mu kappa =', sp.simplify((l0 * mu * k0)[0]))
av = sp.Matrix(1, 8, sp.symbols('b0:8'))
sl = sp.solve(list(av * N0 - l0 * ((rho + 1) * I8 + mu)), list(av), dict=True)[0]
a0 = av.subs(sl); a0 = a0.subs({v: 0 for v in a0.free_symbols if v not in (s, rho)})
print('    a (rho + mu) kappa =', sp.factor((a0 * (rho * I8 + mu) * k0)[0]))

print('(3) cubic surface S: block of -6 of h* on (1, h, pt)')
M = sp.Matrix([[0, 108, 252], [1, 9, 36], [0, 3, 0]])
muS = sp.diag(-1, 0, 1)
NS = M + 6 * sp.eye(3)
kS = NS.nullspace()[0]; lS = NS.T.nullspace()[0].T
print('    kernel', list(kS), ' left kernel', list(lS), ' ell mu kappa =', (lS * muS * kS)[0])
bv = sp.Matrix(1, 3, sp.symbols('c0:3'))
sl = sp.solve(list(bv * NS - lS * ((rho + 1) * sp.eye(3) + muS)), list(bv), dict=True)[0]
aS = bv.subs(sl); aS = aS.subs({v: 0 for v in aS.free_symbols if v != rho})
print('    a (rho + mu) kappa =', sp.factor((aS * (rho * sp.eye(3) + muS) * kS)[0]))

print('(4) B_8 = O_S^perp: Euler form on the invariant classes (r, mK, ch_2), K^2 = 3')
def chi(E, F):
    rE, mE, eE = E; rF, mF, eF = F
    return rE*rF + rE*eF + rF*eE - 3*mE*mF - sp.Rational(3, 2)*(rE*mF - rF*mE)
O = (1, 0, 0); pt = (0, 0, 1); OK = (1, 1, sp.Rational(3, 2))
sub = lambda P, Q_: tuple(p - q for p, q in zip(P, Q_))
a_, b_ = sub(O, pt), sub(OK, O)
print('    chi(O, a) =', chi(O, a_), ' chi(O, b) =', chi(O, b_), ' (both in O^perp)')
G = sp.Matrix([[chi(a_, a_), chi(a_, b_)], [chi(b_, a_), chi(b_, b_)]])
S_ = G.inv() * G.T
print('    G =', G.tolist(), '  G^{-1} G^T =', S_.tolist(), '  char. poly', sp.factor(S_.charpoly(x).as_expr()))
print('    exp(2 pi i rho) for rho = -1/3, -2/3 are the roots of x^2 + x + 1:',
      [abs(complex(sp.N((sp.exp(2*sp.pi*sp.I*r))**2 + sp.exp(2*sp.pi*sp.I*r) + 1, 30))) < 1e-25 for r in (sp.Rational(-1, 3), sp.Rational(-2, 3))])
