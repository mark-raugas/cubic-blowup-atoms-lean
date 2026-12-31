# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Exact lattice data for (H3) of Bl_P X (sympy, HRR on X~ through ../ringY.py).

1. K_num(A_X) with lambda_1, lambda_2, lambda_3 (chi-Gram check), the degree shift Psi v = L_O(v(1)) on it,
   its order and eigenvalues, the A_2^perp generator x and the Psi-eigencovectors.
2. The duality involution iota: (pi^* v)^vee = pi^* iota(v) + m [O] in K_num(X~) (no other components).
3. delta = the A_X-class of j_*O_E(E): chi(E_3, pi^* v) = chi(delta, v).
4. With Omega = kappa_- f_- u + (kappa_0/8) f_0 x + kappa_+ f_+ ubar (u the zeta-eigenvector with (u, l1) = 1):
   the (-2)-classes delta with (Omega, delta) = 0 for real kappa_0 and imaginary kappa_+-: only +-lambda_3.
5. Local monodromies of the sigma-equation as a check: Psi^{+-1} (sigma = 0) and the reflection s = s_{lambda_3}
   (sigma_c): Psi^{+-1} s and s Psi^{+-1} have characteristic polynomial (lambda + 1)^3 and M + 1 of rank 2 (one
   Jordan block), as the exponents 1/2, 1/2, 1/2 of D at infinity require.
Output: output/lattice_h3.txt
"""
import os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import sympy as sp
from ringY import *

out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)

# pi^*[P] and ch(O_P) as in ../ktheory_plane.py
a_, b_, c_ = sp.symbols('a b c')
Pc = add(scal(a_, mono(2, 0)), scal(b_, mono(1, 1)), scal(c_, mono(0, 2)))
sol = sp.solve([integX(mul(Pc, mono(2, 0))) - 1, integX(mul(Pc, mono(1, 1))) - 1, integX(mul(Pc, mono(0, 2))) + 2], [a_, b_, c_])
Pv = [sp.sympify(t).subs(sol) for t in Pc]
pt = scal(sp.Rational(1, 3), mono(4, 0))
chOP = sub(Pv, scal(sp.Rational(1, 4), pt))
O = lambda k: ch_line(k, 0)
R = sp.Rational
lam = [add(scal(R(-19, 3), O(0)), scal(5, O(1)), scal(-2, O(2)), scal(R(1, 3), O(3))),
       add(scal(3, O(0)), scal(R(-19, 3), O(1)), scal(5, O(2)), scal(-2, O(3)), scal(R(1, 3), O(4))),
       sub(chOP, O(0))]
G = sp.Matrix(3, 3, lambda i, j: chi(lam[i], lam[j]))
say('chi-Gram of lambda_1..3:', G.tolist(), ' det', G.det())
say('in A_X: chi(O(k), lambda_i), k = 0,1,2:', [[chi(O(k), l) for k in range(3)] for l in lam])
def coords(v):
    """coordinates of an A_X class in the basis lambda (via chi(lambda_i, v))"""
    return list(G.T.solve(sp.Matrix([chi(l, v) for l in lam])))
def comb(c): return add(*[scal(c[i], lam[i]) for i in range(3)])
# check that coords reproduce numerically equal classes
def numeq(u, v):
    probe = [const(1), mono(1, 0), mono(2, 0), mono(1, 1), mono(0, 2), mono(3, 0), mono(2, 1), mono(1, 2), mono(4, 0)]
    return all(sp.simplify(integX(mul(sub(u, v), p))) == 0 for p in probe)

# 1. Psi
def Psi(v):
    v1 = mul(v, O(1)); return sub(v1, scal(chi(O(0), v1), O(0)))
Pm = sp.Matrix(3, 3, lambda i, j: 0)
for j in range(3):
    pv = Psi(lam[j])
    assert all(chi(O(k), pv) == 0 for k in range(3))
    cj = coords(pv); assert numeq(pv, comb(cj))
    for i in range(3): Pm[i, j] = cj[i]
say('Psi on (lambda_1, lambda_2, lambda_3) (columns):', Pm.tolist())
say('Psi^3 =', (Pm ** 3).tolist(), '; char poly', sp.factor(Pm.charpoly().as_expr()))
say('Psi is a chi-isometry:', (Pm.T * G * Pm - G) == sp.zeros(3, 3))
x = sp.Matrix([1, 2, -3])
say('x = l1 + 2 l2 - 3 l3: chi(l1, x), chi(l2, x) =', (G * x)[0], (G * x)[1], '; Psi x - x =', list(Pm * x - x),
    '; Mukai (x, x) = -chi =', -(x.T * G * x)[0], '; Mukai (x, l3) =', -(G * x)[2])
zeta = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
# eigencovectors: c(Psi v) = mu c(v)  <=>  Pm^T c = mu c
for mu, name in [(zeta, 'zeta  (e = -1/3)'), (1, '1     (e = 0)'), (sp.conjugate(zeta), 'zeta^-1 (e = 1/3)')]:
    ns = (Pm.T - mu * sp.eye(3)).nullspace()
    v = ns[0] / ns[0][0] if ns[0][0] != 0 else ns[0] / ns[0][2]
    say('covector with c(Psi v) = %s c(v): (c(l1), c(l2), c(l3)) proportional to' % name, [sp.nsimplify(sp.simplify(t)) for t in v])

# 2. duality
names = ['O(-H)', 'O(-f)', 'jO_E(E)', 'l1', 'l2', 'l3', 'O', 'O(f)', 'O(H)']
basis = [ch_line(-1, 0), ch_line(0, -1), ch_jE(0, 1)] + lam + [ch_line(0, 0), ch_line(0, 1), ch_line(1, 0)]
probe = [mono(a, b) for (a, b) in BASIS]
Mb = sp.Matrix([[integX(mul(v, p)) for v in basis] for p in probe])
say('rank of the 9 classes in H^*_amb:', Mb.rank())
for i in range(3):
    dv = dual(lam[i])
    cvec = Mb.solve_least_squares(sp.Matrix([integX(mul(dv, p)) for p in probe]))
    assert Mb * cvec == sp.Matrix([integX(mul(dv, p)) for p in probe])
    say('(pi^* l%d)^vee =' % (i + 1), ' + '.join('%s %s' % (cvec[k], names[k]) for k in range(9) if cvec[k] != 0))
# 3. delta
E3 = ch_jE(0, 1)
row = [chi(E3, l) for l in lam]
say('chi(j_*O_E(E), pi^* l_i) =', row, '; chi(l3, l_i) =', list(G[2, :]), '; chi(l_i, E3) =', [chi(l, E3) for l in lam])

# 4. (-2)-classes orthogonal to Omega
a, b, c = sp.symbols('a b c', integer=True)
dsq = -(sp.Matrix([a, b, c]).T * G * sp.Matrix([a, b, c]))[0]
say('Mukai delta^2 for delta = a l1 + b l2 + c l3:', sp.expand(dsq))
# Re w(delta) = 0 forces b = 2a; then delta^2 = -2
sols = [(aa, 2 * aa, cc) for aa in range(-50, 51) for cc in range(-200, 201) if dsq.subs({a: aa, b: 2 * aa, c: cc}) == -2]
say('(-2)-classes with b = 2a (|a| <= 50, |c| <= 200):', sols, '; delta^2 restricted: ', sp.factor(dsq.subs(b, 2 * a)))
# 5. monodromy check
Sref = sp.Matrix(3, 3, lambda i, j: 0)
for j in range(3):
    e = sp.zeros(3, 1); e[j] = 1
    img = e + (-(e.T * G * sp.Matrix([0, 0, 1]))[0]) * sp.Matrix([0, 0, 1])      # s v = v + (v, l3) l3, (.,.) = -chi
    for i in range(3): Sref[i, j] = img[i]
say('s_{lambda_3} on (lambda_1, lambda_2, lambda_3) (columns):', Sref.tolist(), '; isometry:', Sref.T * G * Sref == G)
lam_ = sp.symbols('lam')
for nm, M in (('Psi s', Pm * Sref), ('s Psi', Sref * Pm), ('Psi^-1 s', Pm.inv() * Sref), ('s Psi^-1', Sref * Pm.inv())):
    cp = sp.factor(M.charpoly(lam_).as_expr()); rk = (M + sp.eye(3)).rank()
    say('  %s: char poly %s, rank(M + 1) = %d' % (nm, cp, rk))
    assert sp.expand(cp - (lam_ + 1)**3) == 0 and rk == 2
with open(os.path.join(HERE, 'output', 'lattice_h3.txt'), 'w') as fh: fh.write('\n'.join(out) + '\n')
