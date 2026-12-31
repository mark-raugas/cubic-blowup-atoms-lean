# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Exact checks for prop:G4-Om1: stability of O(-1)
for the glued conditions of thm:G4, and the strengthened prop:G4-bounds(c).

On X (cubic fourfold, ambient classes Q[H]/(H^5), H^4 = 3):
  rho(O(-1)) has the class of Omega^2(2)|_X, iota^! O(-1) = 0 on classes,
  chi(O(k), O(-1)) = (0, 0, 1), [Phi J_0] = [O_A iota^!O], O_A^3 = id on K(Ku),
  Z(Phi J_0) = -9 - 3iY, so Z_tau(J_0[3]) = 9 + 3iY.
On (P^3, B_0):  ch^{-1}(Xi R) = (-12, 9, 21/8) = 3(lambda_1 + lambda_2)-image, and the numerical
  steps of the case analysis of prop:G4-bounds(c) (no f in F_alpha).
Run from this folder:  python -I omin1_checks.py
"""
import sympy as sp

R = sp.Rational
H, h, al = sp.symbols('H h alpha', positive=True)


def trunc(p, x, n):
    p = sp.expand(p)
    return sum(p.coeff(x, i) * x**i for i in range(n + 1))


def ex(a, x=H, n=4):
    return trunc(sp.series(sp.exp(a * x), x, 0, n + 1).removeO(), x, n)


# ---------------- the cubic fourfold X ----------------
tdX = trunc(sp.series((H / (1 - sp.exp(-H)))**6 * ((1 - sp.exp(-3 * H)) / (3 * H)),
                      H, 0, 5).removeO(), H, 4)


def chi(a, b):
    return 3 * sp.expand(trunc(sp.expand(a.subs(H, -H)) * b * tdX, H, 4)).coeff(H, 4)


O = lambda k: ex(k)
pt = H**4 / 3


def OL(k):
    c = sp.symbols('c')
    e = H**3 / 3 + c * H**4 / 3
    return e.subs(c, sp.solve(chi(O(0), e) - (k + 1), c)[0])


L = lambda E, a: sp.expand(a - chi(E, a) * E)
Rm = lambda E, a: sp.expand(a - chi(a, E) * E)


def istar(a):
    for k in (2, 1, 0):
        a = L(O(k), a)
    return a


def ishr(a):
    for k in (-3, -2, -1):
        a = Rm(O(k), a)
    return a


OA = lambda a: L(O(0), trunc(a * ex(1), H, 4))          # degree shift
Phi = lambda a: ishr(trunc(a * ex(-1), H, 4))           # its inverse on Ku
l1, l2 = istar(OL(1)), istar(OL(2))


def coords(a):
    u, v = sp.symbols('u v')
    s = sp.solve(sp.Poly(sp.expand(a - u * l1 - v * l2), H).coeffs(), [u, v])
    assert sp.expand(a - s[u] * l1 - s[v] * l2) == 0
    return (s[u], s[v])


Y = 2 * al**2 + R(7, 8)
Zk = lambda a: sp.expand(coords(a)[0] * (3 - sp.I * Y) + coords(a)[1] * 2 * sp.I * Y)

Om22 = 15 * O(0) - 6 * O(1) + O(2)                      # Omega^2(2)|_X (Koszul)
th = ishr(O(0))                                         # iota^!O
J0 = Phi(th)

# rho(O(-1)) = O(-1) - iota^* O(-1) has the class of Omega^2(2)|_X; so rho(O(-1)[4]) =
# Omega^2(2)|_X[2], of class 15[O[2]] + 6[O(1)[1]] + [O(2)]
assert sp.expand(O(-1) - istar(O(-1)) - Om22) == 0
assert sp.expand(istar(O(-1)) + J0) == 0                # lambda(O(-1)[1]) = J_0
assert ishr(O(-1)) == 0                                 # iota^! O(-1) = 0
assert [chi(O(k), O(-1)) for k in range(3)] == [0, 0, 1]
assert [chi(O(k), Om22) for k in range(3)] == [0, 0, 1]  # Hom(O(k)[2-k], rho F) only k = 2
# Phi J_0 = Phi^2 iota^!O = O_A iota^!O [-2]  (O_A^3 = [2]); classes:
assert sp.expand(Phi(J0) - OA(th)) == 0
for a in (l1, l2):
    assert sp.expand(OA(OA(OA(a))) - a) == 0
assert coords(J0) == (3, 0) and coords(OA(th)) == (-3, -3)
assert sp.expand(Zk(OA(th)) - (-9 - 3 * sp.I * Y)) == 0
# Z_tau(J_0[3]) = Z_sigma(Phi J_0 [3]) = -Z(O_A iota^!O) = 9 + 3iY: first quadrant
zt = sp.expand(-Zk(OA(th)))
assert sp.re(zt) == 9 and sp.expand(sp.im(zt) - 3 * Y) == 0
print('X: rho(O(-1)[4]) = Omega^2(2)[2], lambda(O(-1)[4]) = J_0[3], Z_tau(J_0[3]) =', zt)

# ---------------- (P^3, B_0) ----------------
B0 = 1 + ex(-1, h, 3) + 2 * ex(-2, h, 3)
B1 = 2 + ex(-1, h, 3) + ex(-2, h, 3)
Bj = lambda j: trunc((B0 if j % 2 == 0 else B1) * ex(j // 2, h, 3), h, 3)


def chm1(c):
    c = trunc(c * (1 - R(11, 32) * h**2) * ex(1, h, 3), h, 2)
    return tuple(sp.expand(c).coeff(h, i) for i in range(3))


disc = lambda v: v[1]**2 - 2 * v[0] * v[2]
mu = lambda v: R(v[1] - v[0], v[0])                     # slope c_1/rk from ch^{-1}
T1 = 4 - ex(-1, h, 3)
P3 = trunc(Bj(-1) * T1, h, 3)
N4 = Bj(0) + P3
XiR = chm1(Bj(2) - N4)
xiA = lambda x, y: (4 * x - 8 * y, 3 * x, R(-7, 8) * x + R(7, 4) * y)
assert XiR == (-12, 9, R(21, 8)) == xiA(3, 3)
assert chm1(Bj(2)) == (4, 3, R(9, 8)) and chm1(Bj(-1)) == (4, -3, R(9, 8))
assert chm1(N4) == (16, -6, R(-3, 2)) and chm1(P3) == (12, -5, R(-13, 8))

# case rk f > 0:  f = B_2, nu_alpha(B_2) = (9/8 - 2 alpha^2)/3 > 0 on (0, 1/4); not in the Ku plane
nuB2 = (chm1(Bj(2))[2] - al**2 / 2 * 4) / 3
assert sp.simplify(nuB2 - (R(9, 8) - 2 * al**2) / 3) == 0
assert all(nuB2.subs(al, R(k, 400)) > 0 for k in range(1, 100))
assert chm1(Bj(2))[2] != R(-7, 32) * 4
# case rk f = 0: ch^{-1}(f) = (0, n, 0), n > 0; the rank-4 sheaf has ch^{-1} = (4, 3 - n, 9/8)
for n in range(1, 40):
    v = (4, 3 - n, R(9, 8))
    assert disc(v) == (n - 3)**2 - 9
    if n < 3:                                           # torsion branch: K_2 in T_mu needs n < 3
        assert disc(v) < 0
    if n >= 3 and disc(v) >= 0:                         # sheaf branch: M in F_mu, Bogomolov
        assert n >= 6
        if mu(chm1(Bj(-1))) <= mu(v):                   # Hom(B_{-1}, M) != 0
            assert n == 6 and v == chm1(Bj(-1))
        assert mu(chm1(Bj(0))) > mu(v)                  # Hom(B_0, M) = 0
# Hom(P_3, B_{-1}) = H^0(Omega(1) + Omega + Omega(-1)^2) = 0 (Bott on P^3)
h0Om = lambda k: 0 if k <= 1 else 4 * sp.binomial(k + 2, 3) - sp.binomial(k + 3, 3)
assert sum(h0Om(1 + d) for d in (0, -1, -2, -2)) == 0

# the lattice of possible classes (x, y) of E_1 (very general X), for the record
cands = [(x, y) for x in range(-3, 0) for y in range(-3, 4)
         if 0 <= 2 * y - x <= 3]
print('classes (x, y) of E_1 allowed by charges alone:', cands)

# ---------------- phases ----------------
# O_A iota^!O in P(1, 3/2] gives J_0[3] in P_tau(2, 5/2], inside P_tau(s, s+1] for s in [3/2, 2)
for s in [R(3, 2) + R(k, 20) for k in range(10)]:
    assert s < 2 and R(5, 2) <= s + 1 and 2 - s > 0
print('all O(-1) identities verified')
