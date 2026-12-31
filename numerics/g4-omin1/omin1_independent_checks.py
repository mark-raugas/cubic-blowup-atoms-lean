# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent checks for prop:G4-Om1, the strengthened
prop:G4-bounds(c) and the explicit threshold eq:G4-threshold of thm:G4 and prop:G4-Om1.

Written from scratch (no code shared with omin1_checks.py in this folder):
  * X: Todd class from c(T_X) = (1+H)^6/(1+3H); projections iota^*, iota^! by solving the
    orthogonality conditions (not by iterated mutations); rotation O(E) = L_O(E(1)) on classes.
  * K_num(Ku)_Q of a very general X computed as the kernel of chi(O(k), -), k = 0, 1, 2.
  * (P^3, B_0): Chern characters of the B_0-modules of lem:G4-images(3) built directly.
  * Cross-check: the lattice coordinates (x, y) found on X agree with ch^{-1}(Xi E) found on P^3
    through (F5): ch^{-1}(Xi E) = x(4,3,-7/8) + y(-8,0,7/4), for E = J_0, iota^!O, O iota^!O[-1].
  * Cohomology of O_X(m) and the Hom tables used in prop:G4-Om1 (ii), (iii), and between the
    factors of the natural decomposition <O(-1), Ku, O, O(1)>.
  * Phases: Z(O iota^!O) in the open third quadrant (consistent with P(1, 3/2]); an explicit
    threshold for |W(O(2))| (r > |U| / sin(pi min(m - b, 1/2))), tested on random data,
    and the uniform threshold (3 sqrt 10 + 6|W(O(1)[1])| + 15|W(O[2])|) / sin(pi min(m - b, 1/2))
    that serves prop:G4-Om1 and thm:G4 at once (m = min(a+1, c+2, 2-s)).
Run from this folder:  python -I omin1_independent_checks.py
"""
import math
import random

import sympy as sp

Q = sp.Rational
H = sp.symbols('H')
N = 4  # dim X


def tr(p, n=N):
    p = sp.expand(p)
    return sum(p.coeff(H, i) * H**i for i in range(n + 1))


def ser(f, n=N):
    return tr(sp.series(f, H, 0, n + 1).removeO(), n)


# ---- Todd class of X from Chern classes (independent of the exp-quotient formula) ----
cT = ser((1 + H)**6 / (1 + 3 * H))
c = [sp.expand(cT).coeff(H, i) * H**i for i in range(5)]
c1, c2, c3, c4 = c[1], c[2], c[3], c[4]
td = tr(1 + c1 / 2 + (c1**2 + c2) / 12 + c1 * c2 / 24
        + (-c1**4 + 4 * c1**2 * c2 + 3 * c2**2 + c1 * c3 - c4) / 720)
deg = lambda p: 3 * sp.expand(tr(p)).coeff(H, 4)          # int_X H^4 = 3
dual = lambda a: sp.expand(a.subs(H, -H))
chi = lambda a, b: deg(dual(a) * b * td)
O = lambda k: ser(sp.exp(k * H))
assert chi(O(0), O(0)) == 1 and chi(O(0), O(1)) == 6 and chi(O(0), O(2)) == 21
assert chi(O(0), O(3)) == 55 and chi(O(0), O(-3)) == 1     # H^4(O(-3)) = C
for m in (-1, -2):
    assert chi(O(0), O(m)) == 0


def proj_left(a):
    """iota^* on classes: a - sum a_k O(k) with chi(O(k), .) = 0, k = 0, 1, 2."""
    s = sp.symbols('s0:3')
    b = a - sum(s[k] * O(k) for k in range(3))
    sol = sp.solve([chi(O(k), b) for k in range(3)], s)
    return sp.expand(b.subs(sol))


def proj_right(a):
    """iota^! on classes: a - sum b_j O(-j), j = 1, 2, 3, with chi(O(k), .) = 0."""
    s = sp.symbols('t1:4')
    b = a - sum(s[j - 1] * O(-j) for j in (1, 2, 3))
    sol = sp.solve([chi(O(k), b) for k in range(3)], s)
    return sp.expand(b.subs(sol))


inKu = lambda a: all(chi(O(k), a) == 0 for k in range(3))
rot = lambda a: sp.expand(tr(a * O(1)) - chi(O(0), tr(a * O(1))) * O(0))   # O = L_O(- (1))

# lines: [L] = H^3/3 rationally (very general X); O_L(j) has chi(O, O_L(j)) = j + 1
e = sp.symbols('e')


def OL(j):
    a = H**3 / 3 + e * H**4 / 3
    return sp.expand(a.subs(e, sp.solve(chi(O(0), a) - (j + 1), e)[0]))


l1, l2 = proj_left(OL(1)), proj_left(OL(2))
assert inKu(l1) and inKu(l2)
G = sp.Matrix(2, 2, lambda i, j: chi([l1, l2][i], [l1, l2][j]))
assert G == sp.Matrix([[-2, 1], [1, -2]])                  # A_2, chi = -(Mukai)


def xy(a):
    u, v = sp.symbols('u v')
    sol = sp.solve(sp.Poly(sp.expand(a - u * l1 - v * l2), H).coeffs(), [u, v], dict=True)
    assert len(sol) == 1
    return (sol[0][u], sol[0][v])


# rotation: preserves Ku, O^3 = id on classes (shadow of O^3 = [2], KuzCY Cor 3.18 + (9))
for a in (l1, l2):
    assert inKu(rot(a)) and sp.expand(rot(rot(rot(a))) - a) == 0

# the objects
Om = lambda p: sum((-1)**j * sp.binomial(6, p - j) * O(j) for j in range(p + 1))  # Omega^p(p)
J0 = sp.expand(-proj_left(O(-1)))                         # J_0 = iota^*O(-1)[1]
iO = proj_right(O(0))                                     # iota^! O
OiO = rot(iO)                                             # O iota^! O
assert proj_right(O(-1)) == 0                             # iota^! O(-1) = 0
assert sp.expand(rot(J0) - iO) == 0                       # J_0 = Phi iota^!O, Phi = O^{-1}
PhiJ0 = rot(rot(J0))                                      # Phi = O^2 on classes
assert sp.expand(PhiJ0 - OiO) == 0                        # Phi J_0 = O iota^!O [-2]
assert sp.expand(O(-1) - proj_left(O(-1)) - Om(2)) == 0   # rho(O(-1)) has class of Omega^2(2)
assert Om(2) == sp.expand(15 * O(0) - 6 * O(1) + O(2))
# lem:G4-images(1), third triangle: [O iota^!O] = [Omega^4(4)] - [Omega^1(1)]
assert sp.expand(OiO - (Om(4) - Om(1))) == 0
assert sp.expand(iO - (-Om(3) + O(0))) == 0               # second triangle
assert xy(J0) == (3, 0) and xy(iO) == (0, 3) and xy(OiO) == (-3, -3)

# ---- (P^3, B_0): direct Chern characters ----
h = sp.symbols('h')
trh = lambda p, n=3: sum(sp.expand(p).coeff(h, i) * h**i for i in range(n + 1))
Lh = lambda k: trh(sp.series(sp.exp(k * h), h, 0, 4).removeO())
FB = {0: 1 + Lh(-1) + 2 * Lh(-2), 1: 2 + Lh(-1) + Lh(-2)}
B = lambda j: trh(FB[j % 2] * Lh(j // 2))
Tm = 4 - Lh(-1)                     # T(-h)  (Euler)
Op = 4 - Lh(1)                      # Omega(h)


def chm1(p):
    p = trh(trh(p * (1 - Q(11, 32) * h**2)) * Lh(1), 2)
    return tuple(sp.expand(p).coeff(h, i) for i in range(3))


sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
xi = lambda x, y: (4 * x - 8 * y, 3 * x, Q(-7, 8) * x + Q(7, 4) * y)
A_ = trh(Op * Lh(1) * B(0))
K_ = A_ + B(1)
Nm = trh(Tm * B(0)) + trh(Op * B(1))
P3 = trh(Tm * B(-1))
N4 = B(0) + P3
for j in range(-2, 4):              # c_1(B_j) = 2j - 5, rank 4
    v = chm1(B(j))
    assert v[0] == 4 and v[1] - v[0] == 2 * j - 5
# cross-checks X <-> P^3 through (F5)
assert sub(chm1(K_), chm1(B(-1))) == xi(*xy(J0))          # Xi J_0 = [B_{-1}[1] -> . -> K]
assert tuple(-x for x in chm1(Nm)) == xi(*xy(iO))         # Xi iota^!O = N[1]
assert sub(chm1(B(2)), chm1(N4)) == xi(*[-t for t in xy(OiO)])  # Xi(O iota^!O[-1])
assert sub(chm1(B(2)), chm1(N4)) == (-12, 9, Q(21, 8))

# case analysis of the strengthened (c)
disc = lambda v: v[1]**2 - 2 * v[0] * v[2]
mu = lambda v: Q(v[1] - v[0], v[0])
for t in range(-3, 4):              # Delta invariant under twist by O(t h)
    assert disc(chm1(trh(B(2) * Lh(t)))) == disc(chm1(B(2)))
al = sp.symbols('alpha', positive=True)
rB2 = chm1(B(2))[2] - al**2 / 2 * 4
assert sp.expand(rB2 - (Q(9, 8) - 2 * al**2)) == 0 and all(
    rB2.subs(al, Q(k, 101)) > 0 for k in range(1, 26))       # 0 < alpha < 1/4
assert mu(chm1(B(-1))) == Q(-7, 4) and mu(chm1(B(0))) == Q(-5, 4)
sols = []
for n in [Q(k, 4) for k in range(1, 200)]:                 # all rational n > 0 on a grid
    v = sub(chm1(B(2)), (0, n, 0))
    ok_bog = disc(v) >= 0
    torsion_case = mu(v) > -1 and ok_bog                    # H^0 t in T_mu
    sheaf_case = mu(v) <= -1 and ok_bog and mu(chm1(B(-1))) <= mu(v) and mu(chm1(B(0))) > mu(v)
    assert not torsion_case
    if sheaf_case:
        sols.append(n)
assert sols == [6] and sub(chm1(B(2)), (0, 6, 0)) == chm1(B(-1))
# Hom(P_3, B_{-1}) = H^0(Omega(h) (x) Forg B_0): h^0(Omega_{P^3}(k)) via Euler sequence
h0O = lambda k: 0 if k < 0 else sp.binomial(k + 3, 3)
h0Om = lambda k: 0 if k <= 1 else 4 * h0O(k - 1) - h0O(k)
assert [h0Om(k) for k in (1, 0, -1)] == [0, 0, 0] and h0Om(2) == 6

# ---- cohomology of O_X(m) and the Hom tables ----


def hX(i, m):
    """h^i(O_X(m)) for the cubic fourfold (Kodaira/Serre: only H^0, m >= 0, and H^4, m <= -3)."""
    if i == 0:
        return chi(O(0), O(m)) if m >= 0 else 0
    if i == 4:
        return chi(O(0), O(-3 - m)) if m <= -3 else 0
    return 0


ext = lambda a, b, j: hX(j, b - a)                         # Ext^j(O(a), O(b))
# (iii): Hom(O(k)[2-k], O(-1)[4]) = Ext^{2+k}(O(k), O(-1))
assert [ext(k, -1, 2 + k) for k in range(3)] == [0, 0, 1]
# (ii): Hom(O(-1)[4], O(k)[2-k][j]) = Ext^{j-2-k}(O(-1), O(k)) = 0 for j <= 0
assert all(ext(-1, k, j - 2 - k) == 0 for k in range(3) for j in range(-6, 1))
# natural decomposition: Hom^{<=0}(O[1], O(1)) = 0, Ext^1(O[1], O(1)) = H^0(O(1)) = 6;
assert all(ext(0, 1, j - 1) == 0 for j in range(-5, 1)) and ext(0, 1, 0) == 6
# natural decomposition: Hom^{<=0}(O(-1)[4], O[1]) = Hom^{<=0}(O(-1)[4], O(1)) = 0
assert all(ext(-1, 0, j - 3) == 0 and ext(-1, 1, j - 4) == 0 for j in range(-5, 1))

# ---- charges and phases ----
Y = 2 * al**2 + Q(7, 8)
Zl = {(1, 0): 3 - sp.I * Y, (0, 1): 2 * sp.I * Y}
Z = lambda a: sp.expand(xy(a)[0] * Zl[(1, 0)] + xy(a)[1] * Zl[(0, 1)])
assert sp.expand(Z(OiO) - (-9 - 3 * sp.I * Y)) == 0      # third quadrant: phase in (1, 3/2) mod 2
assert sp.expand(Z(J0) - (9 - 3 * sp.I * Y)) == 0        # J_0[1] in A_alpha: phase of J_0 in (-1,0)
# consistency of the windows with chi: chi(O iota^!O, Phi K^x) = 9, chi(O iota^!O, P_L) = 6
v = lambda a: sp.Matrix([xy(a)])
assert (v(OiO) * G * sp.Matrix([2, 1]))[0] == 9 and (v(OiO) * G * sp.Matrix([1, 1]))[0] == 6


def phase(z):
    return math.atan2(z.imag, z.real) / math.pi


random.seed(20261228)
bad = 0
for _ in range(20000):
    a_ = random.uniform(0.0001, 0.2499)
    Yv = 2 * a_**2 + 7 / 8
    s = random.uniform(1.5, 1.9999)
    b = random.uniform(0.001, 2 - s - 1e-4)
    p1 = random.uniform(b + 1e-4, 1)
    p0 = random.uniform(b + 1e-4, 1)
    m = min(p1, p0, 2 - s)
    if m <= b:
        continue
    w1 = random.uniform(0.1, 10) * complex(math.cos(math.pi * p1), math.sin(math.pi * p1))
    w0 = random.uniform(0.1, 10) * complex(math.cos(math.pi * p0), math.sin(math.pi * p0))
    Vl = complex(math.cos(-math.pi * s), math.sin(-math.pi * s)) * complex(9, 3 * Yv)
    U = Vl + 6 * w1 + 15 * w0
    # uniform bound (M2): |V(lambda F)| = 3 sqrt(9 + Y^2) < 3 sqrt(10) for alpha < 1/4, and it
    # also covers thm:G4, where |V(K^x)| = 6 and the coefficients are 5, 10
    Ub = 3 * math.sqrt(10) + 6 * abs(w1) + 15 * abs(w0)
    assert abs(U) <= Ub and 6 + 5 * abs(w1) + 10 * abs(w0) <= Ub
    rstar = abs(U) / math.sin(math.pi * min(m - b, 0.5))
    r = rstar * (1 + 1e-9) + 1e-9
    # thm:G4 with the same uniform threshold: N_x charge 6 e^{i pi (2-s)} + 5 w1 + 10 w0 + W(O(2))
    rx = Ub / math.sin(math.pi * min(m - b, 0.5)) * (1 + 1e-9)
    Zx = rx * complex(math.cos(math.pi * b), math.sin(math.pi * b)) + 6 * complex(
        math.cos(math.pi * (2 - s)), math.sin(math.pi * (2 - s))) + 5 * w1 + 10 * w0
    if not (0 < phase(Zx) < m):
        bad += 1
    Zf = r * complex(math.cos(math.pi * b), math.sin(math.pi * b)) + U
    ph = phase(Zf)
    if not (0 < ph < m):
        bad += 1
    # V(lambda F) has tau_s-phase in (2-s, 5/2-s]: the one charge value is consistent
    phV = phase(Vl) % 2
    assert 2 - s < phV <= 2.5 - s + 1e-12
assert bad == 0
print('omin1 independent checks: all assertions passed (20000 random threshold tests)')
