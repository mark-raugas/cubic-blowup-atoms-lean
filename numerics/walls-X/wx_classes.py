# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Exact checks for Theorem wallsX:thm:proj and Section walls:subsec:X (sympy; all identities are asserts).

(1) Classes on a cubic fourfold in the ambient part of K_num(X) (functions of g4_classes.py in this folder):
    the class identities used for O(2) and for a skyscraper along D_theta, and the charges Z_tau,
    tau = Phi^* sigma_alpha.
(2) The numerical types (k, c) = (-rk/4, ch_1^{-1}) of the possible destabilising subobjects of
    J_0[1], iota^! O and R = O_A iota^! O[-1], from the sign bounds of Lemma wallsX:lem:signs, the
    parity c = k (mod 2) and, for cubics with K_num(A_X) = A_2 + A_2^perp, c in 3Z.
(3) Ranks and first Chern classes of the B_0-modules used in the proof of Theorem wallsX:thm:proj.
(4) The limiting phases (charge varpi) of the projections and the intercepts of the gaps.
Run:  python -I wx_classes.py   (writes output/wx_classes.txt)"""
import os, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import g4_classes as g
R = sp.Rational
out = []
def say(s):
    out.append(s); print(s)

# (1) classes
O = g.O; l1, l2 = g.l1, g.l2
sh = g.sh; J = g.J; Kx = g.Kx; pt = g.pt
assert g.coords(J[0]) == (3, 0) and g.coords(sh[0]) == (0, 3) and g.coords(g.OA(sh[0])) == (-3, -3)
assert sp.expand(O(2) - (O(-1) + 6 * O(1) - 15 * O(0) + 3 * l1)) == 0
kx = g.Phi(Kx)
assert g.coords(kx) == (2, 1)
assert sp.expand(pt - (O(1) - 5 * O(0) + O(-1) + kx)) == 0
assert g.coords(sh[1]) == (-3, 15) and g.coords(J[1]) == (18, 3)
Y = sp.symbols('Y', positive=True)
def Ztau(a):                      # Z_alpha o Phi, with Z_alpha(l1) = 3 - iY, Z_alpha(l2) = 2iY
    u, v = g.coords(g.Phi(a))
    return sp.expand(u * (3 - sp.I * Y) + v * 2 * sp.I * Y)
assert Ztau(l1) == -3 - sp.I * Y and Ztau(l2) == 3 - sp.I * Y
assert Ztau(Kx) == 6 and Ztau(sh[0]) == 9 - 3 * sp.I * Y and sp.expand(Ztau(-J[0]) - (9 + 3 * sp.I * Y)) == 0
assert sp.expand(Ztau(kx) + 3 + 3 * sp.I * Y) == 0
say('(1) [O(2)] = [O(-1)] + 6[O(1)] - 15[O] + 3 lambda_1;  [O_x] = [O(1)] - 5[O] + [O(-1)] + Phi[K^x], Phi[K^x] = 2 lambda_1 + lambda_2')
say('    Z_tau: lambda_1 -> -3 - iY, lambda_2 -> 3 - iY, K^x -> 6, iota^!O -> 9 - 3iY, J_0[3] -> 9 + 3iY, Phi K^x -> -3 - 3iY')
say('    [iota^!O(1)] = -3 lambda_1 + 15 lambda_2, [J_1] = 18 lambda_1 + 3 lambda_2')

# (2) numerical types.  Z_alpha(E') = c + i k Y, k = -rk Xi(E')/4, c = ch_1^{-1}(Xi E'), c = k (mod 2).
def types(Zc, Zk, cmin, cmax, klist):
    """subobjects (k, c) of an object with Z = Zc + i Zk Y, cmin <= c <= cmax, whose phase in (0,1) exceeds that of the object."""
    res = []
    for k in klist:
        for c in range(cmin, cmax + 1):
            if (c - k) % 2: continue
            # phase(c + ikY) > phase(Zc + i Zk Y), both in the open upper half plane:  c * Zk < Zc * k
            if c * Zk < Zc * k: res.append((k, c))
    return res
tJ = types(-9, 3, -8, 40, [1, 2])           # J_0[1]: every nonzero quotient has Re Z < 0, so c > -9
assert tJ == [(1, -7), (1, -5), (2, -8)]
tE = types(0, 6, -1, 40, [1, 2, 3, 4, 5])    # iota^!O: c >= -ch_1(N_T) = -1
assert tE == [(1, -1), (3, -1), (5, -1)]
tR = types(9, 3, 0, 40, [1, 2])             # R: c >= 0
assert tR == [(1, 1), (2, 0), (2, 2), (2, 4)]
split = lambda L: [x for x in L if x[1] % 3 == 0]
assert split(tJ) == [] and split(tE) == [] and split(tR) == [(2, 0)]
say('(2) destabilising types (k, c): J_0[1]: %s; iota^!O: %s; R: %s' % (tJ, tE, tR))
say('    with c in 3Z (K_num = A_2 + A_2^perp): J_0[1]: none; iota^!O: none; R: (2, 0) only, excluded by the sheaf argument')
# classes (x, y) in A_2^* of these types:  c = 3x, k = 2y - x
for nm, L in (('J_0[1]', tJ), ('iota^!O', tE), ('R', tR)):
    cl = [(R(c, 3), (k + R(c, 3)) / 2) for k, c in L]
    sq = [2 * (x * x - x * y + y * y) for x, y in cl]
    say('    %s: classes (x, y) = %s, squares of the A_2-part %s' % (nm, cl, sq))
# extreme phases:  tan(pi(1 - phi)) = kY/|c|
say('    largest phases: J_0[1]: (1,-7), tan(pi(1-phi)) = Y/7;  iota^!O: (1,-1), phase 1/2 + arctan(1/Y)/pi;  R: (1,1), tan(pi phi) = Y')
say('    smallest quotient phases: J_0[1]: Z = -1 + iY;  iota^!O: Z = 1 + iY;  R: Z = 7 + iY (the quotient of type (2,0) is excluded)')

# (3) B_0-modules: (rank, c_1) of Forg, and ch_1^{-1} = c_1 + rank
B = lambda j: (4, 2 * j - 5)
def tens(a, b):
    return (a[0] * b[0], a[0] * b[1] + b[0] * a[1])
T_ = (3, 1)        # T(-h) on P^3
Om = (3, -1)       # Omega(h)
Om2 = (3, 2)       # Omega(2h)
A = tens(Om2, (1, 0)); A = (A[0] * 4, 4 * Om2[1] + 3 * B(0)[1])
def tb(E, j):
    return (4 * E[0], 4 * E[1] + E[0] * B(j)[1])
mods = {'B_-1': B(-1), 'B_0': B(0), 'B_1': B(1), 'B_2': B(2), 'A = Omega(2h) B_0': tb(Om2, 0), 'T(-h) B_0': tb(T_, 0),
        'Omega(h) B_1': tb(Om, 1), 'P_3 = T(-h) B_-1': tb(T_, -1)}
mods['K'] = (mods['A = Omega(2h) B_0'][0] + 4, mods['A = Omega(2h) B_0'][1] + B(1)[1])
mods['N'] = (24, mods['T(-h) B_0'][1] + mods['Omega(h) B_1'][1])
mods['N_4'] = (16, B(0)[1] + mods['P_3 = T(-h) B_-1'][1])
assert mods['T(-h) B_0'] == (12, -11) and mods['Omega(h) B_1'] == (12, -13) and mods['P_3 = T(-h) B_-1'] == (12, -17)
assert mods['N'] == (24, -24) and mods['N_4'] == (16, -22) and mods['K'] == (16, -10)
ch1 = {k: v[0] + v[1] for k, v in mods.items()}
assert ch1['N'] == 0 and ch1['T(-h) B_0'] == 1 and ch1['Omega(h) B_1'] == -1
assert -ch1['N_4'] + ch1['B_2'] == 9          # ch_1^{-1}(Xi R) = 9
assert -ch1['B_-1'] + ch1['K'] == 9           # ch_1^{-1}(Xi J_0) = 9
say('(3) (rank, c_1) and ch_1^{-1}: ' + '; '.join('%s %s, %d' % (k, v, ch1[k]) for k, v in mods.items()))

# (4) limiting phases: varpi(lambda_2) = i w, varpi(lambda_1) = w e^{-i pi/6}
w1 = sp.exp(-sp.I * sp.pi / 6); w2 = sp.I
vp = lambda x, y: sp.nsimplify(sp.simplify(sp.arg(sp.expand_complex(x * w1 + y * w2)) / sp.pi))
assert vp(0, 3) == R(1, 2) and vp(-3, 0) == R(5, 6) and vp(-3, -3) == R(-5, 6) and vp(-1, 1) == R(2, 3)
pU = sp.arg(sp.expand_complex(-3 * w1 + 15 * w2)) / sp.pi
say('(4) varpi-phases mod 2: iota^!O 1/2, J_0[-1] 5/6 (lift -7/6), O_A iota^!O -5/6 (lift 7/6), K^x 2/3, iota^!O(1) (class) %.6f' % float(pU))
say('    intercepts (canonical path, tau_0 = sigma_alpha): beta_{a,0} = theta/pi - 1/2, beta_b = 1/6 - theta/pi, '
    'beta_{a,1} in [theta/pi + 1/6, theta/pi + %.4f]' % float(R(4, 3) - pU))
say('ALL CHECKS PASSED')
open(os.path.join(HERE, 'output', 'wx_classes.txt'), 'w').write('\n'.join(out) + '\n')
