# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Classes on a cubic fourfold X in the ambient part Q[H]/(H^5) of K_num(X).

Checks, in exact arithmetic, the classes used in subsec:G4 of this paper:
  lambda_1, lambda_2 (BLMS), K^x, F_L, P_L, iota^! O(k), J_k = Phi iota^! O(k),
  J_0 = iota^* O(-1)[1] = 3 lambda_1, iota^! O = 3 lambda_2,
  O_A iota^! O = -3 lambda_1 - 3 lambda_2, and the BLMS central charge Z_alpha.
Run:  python -I g4_classes.py
"""
import sympy as sp

H = sp.symbols('H')
al = sp.symbols('alpha', positive=True)
R = sp.Rational


def tr(p, n=4):
    p = sp.expand(p)
    return sum(p.coeff(H, i) * H**i for i in range(n + 1))


def ex(a):
    return tr(sp.series(sp.exp(a * H), H, 0, 5).removeO())


# Todd class of X: td(P^5)|_X / td(O(3))
tdX = tr(sp.series((H / (1 - sp.exp(-H)))**6 * ((1 - sp.exp(-3 * H)) / (3 * H)),
                   H, 0, 5).removeO())


def integ(p):
    return 3 * sp.expand(p).coeff(H, 4)          # H^4 = 3


def dual(c):
    return sp.expand(c.subs(H, -H))


def chi(a, b):
    return integ(tr(dual(a) * b * tdX))


def O(k):
    return ex(k)


def OL(k):
    c = sp.symbols('c')
    e = H**3 / 3 + c * H**4 / 3
    return e.subs(c, sp.solve(chi(O(0), e) - (k + 1), c)[0])


pt = H**4 / 3


def Lmut(E, a):          # class of L_E(a) = cone(E (x) RHom(E,a) -> a)
    return sp.expand(a - chi(E, a) * E)


def Rmut(E, a):          # class of R_E(a) = fibre(a -> E (x) RHom(a,E)^*)
    return sp.expand(a - chi(a, E) * E)


def istar(a):            # iota^* = L_O L_O(1) L_O(2)
    for k in (2, 1, 0):
        a = Lmut(O(k), a)
    return a


def ishriek(a):          # iota^! = R_O(-1) R_O(-2) R_O(-3)
    for k in (-3, -2, -1):
        a = Rmut(O(k), a)
    return a


l1 = istar(OL(1))
l2 = istar(OL(2))
assert [[-chi(a, b) for b in (l1, l2)] for a in (l1, l2)] == [[2, -1], [-1, 2]]


def coords(a):
    u, v = sp.symbols('u v')
    s = sp.solve(sp.Poly(sp.expand(a - u * l1 - v * l2), H).coeffs(), [u, v])
    assert sp.expand(a - s[u] * l1 - s[v] * l2) == 0
    return (s[u], s[v])


def OA(a):               # degree shift O_A = L_O o (- (x) O(1)) on A_X
    return Lmut(O(0), tr(a * ex(1)))


def Phi(a):              # Phi = O_A^{-1} = iota^! o (- (x) O(-1))
    return ishriek(tr(a * ex(-1)))


y = 2 * al**2 + R(7, 8)
Z1 = 3 - sp.I * y        # Z_alpha(lambda_1), BLMS proof of Prop. 9.10
Z2 = 2 * sp.I * y        # Z_alpha(lambda_2)


def Z(a):
    u, v = coords(a)
    return sp.expand(u * Z1 + v * Z2)


Kx = istar(pt)
FL = 4 * O(0) - O(1) + OL(1)
J = [Phi(ishriek(O(k))) for k in range(3)]
sh = [ishriek(O(k)) for k in range(3)]
# Omega^p(p) on P^5 restricted to X, from the Koszul resolution

tab = {
    'K^x': Kx, 'F_L': FL, 'Phi F_L': Phi(FL), 'Phi K^x': Phi(Kx),
    'iota^!O': sh[0], 'iota^!O(1)': sh[1], 'iota^!O(2)': sh[2],
    'J_0': J[0], 'J_1': J[1], 'J_2': J[2], 'O_A iota^!O': OA(sh[0]),
}
for n, a in tab.items():
    print(f'{n:14s} = {coords(a)}  v^2 = {-chi(a, a)}  Z_alpha = {Z(a)}')

assert coords(Kx) == (-1, 1) and coords(Phi(Kx)) == (2, 1)
assert coords(FL) == (1, 0) and coords(Phi(FL)) == (-1, -1)
assert coords(J[0]) == (3, 0) and coords(sh[0]) == (0, 3)
assert coords(OA(sh[0])) == (-3, -3)
assert coords(OA(l1)) == (0, 1) and coords(OA(l2)) == (-1, -1)
# J_0 = iota^*O(-1)[1]:  O(-1)[1] -> J_0 -> Omega^2(2)|_X
assert sp.expand(J[0] + istar(O(-1))) == 0
# iota^!O:  Omega^3(3)[1] -> iota^!O -> O;  O_A iota^!O:  Omega^4(4)[2] -> . -> Omega(1)[1]
Om33 = sum((-1)**j * sp.binomial(6, 3 - j) * O(j) for j in range(4))           # Omega^3(3)|_X
Om44 = sum((-1)**j * sp.binomial(6, 4 - j) * O(j) for j in range(5))           # Omega^4(4)|_X
Om11 = 6 * O(0) - O(1)                                                       # Omega^1(1)
Om22 = 15 * O(0) - 6 * O(1) + O(2)                                           # Omega^2(2)
assert sp.expand(J[0] - (Om22 - O(-1))) == 0
assert sp.expand(sh[0] - (O(0) - Om33)) == 0
assert sp.expand(OA(sh[0]) - (Om44 - Om11)) == 0
# triangles  iota^!O (x) H^0(O(k)) -> iota^!O(k) -> O_A(iota^!O(k-1)),  k = 1, 2
assert sp.expand(sh[1] - 6 * sh[0] - OA(sh[0])) == 0
assert sp.expand(sh[2] - 21 * sh[0] - OA(sh[1])) == 0
assert sp.expand(J[1] - 6 * J[0] - sh[0]) == 0
assert sp.expand(J[2] - 21 * J[0] - sh[1]) == 0
# N_x = [O^10 -> O(1)^5 -> O(2)],  K^x = O_x - N_x
assert sp.expand(Kx - (pt - (10 * O(0) - 5 * O(1) + O(2)))) == 0
print('all class identities verified')
