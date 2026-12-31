# SPDX-License-Identifier: BSD-3-Clause
"""Independent check of gc:prop:dp3 and gc:rem:original-form (cubic-surface centre), and constants of section gc:sec:supp of the supplement.

(1) The quartic factor of gc:prop:dp3(1): discriminant and values at 0 and 1 (exact), and, by numerical
    continuation from s -> 0, which simple eigenvalue meets the atom eigenvalue 1 at s = 1/16.
(2) Lattice obstruction to a thirteen-component spectral decomposition: the Euler form on the classes
    Phi(x), ch(x) = (0, alpha, 0), alpha in c_1(S)^perp, is the E6 Cartan form (chi = -alpha.alpha' for
    rank-0 classes, Phi fully faithful).  Eight completely orthogonal exceptional objects would give a
    lattice (Z^8, identity form) containing these classes.  Exhaustive search: the E6 root lattice has
    no isometric embedding in Z^8 (simple roots -> norm-2 vectors +-e_i +-e_j with the Cartan
    inner products).  Also run for D_5 and A_5 as positive controls.
(3) Exponents of the atom block of Bl_S X (the block of u = 1 of the quantum differential equation):
    (a + 3 eta) c_0 = 0 and (3 eta + 1)(3 eta + 2) c_0 = 0 give a in {1, 2}, real; the supplement's
    gc:prop:dp3(3) states only the block of 0.
(4) Constants of section gc:sec:supp of the supplement.
Run from this directory:  python -I dp3_review2.py > output/dp3_review2.txt
"""
import itertools
import numpy as np
import sympy as sp

s, l = sp.symbols('s lam')
q = l**4 - 3*l**3 + (3 - 216*s)*l**2 - (540*s + 1)*l + 11664*s**2 + 27*s
print('(1) disc =', sp.factor(sp.discriminant(q, l)), '  q(0) =', sp.factor(q.subs(l, 0)), '  q(1) =', sp.factor(q.subs(l, 1)))
prev = None
for sv in np.geomspace(1e-8, 1 / 16, 6000):
    r = np.roots([1, -3, 3 - 216*sv, -(540*sv + 1), 11664*sv**2 + 27*sv])
    if prev is None:
        prev = np.array(sorted(r, key=abs)); lab = ['from S (near 0)' if abs(z) < .5 else 'from X (near 1)' for z in prev]
        continue
    new = []
    for pv in prev:
        k = np.argmin(abs(r - pv)); new.append(r[k]); r = np.delete(r, k)
    prev = np.array(new)
print('    roots at s = 1/16, continued from s = 1e-8:', [(a_, complex(np.round(b_, 6))) for a_, b_ in zip(lab, prev)])

def cartan(kind):
    if kind == 'E6':   # Bourbaki: 1-3-4-5-6, 2-4
        edges = [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]; n = 6
    elif kind == 'D5':
        edges = [(0, 1), (1, 2), (2, 3), (2, 4)]; n = 5
    else:
        edges = [(i, i + 1) for i in range(4)]; n = 5
    C = 2 * np.eye(n, dtype=int)
    for i, j in edges: C[i, j] = C[j, i] = -1
    return C
vecs = []
for i, j in itertools.combinations(range(8), 2):
    for si, sj in itertools.product((1, -1), repeat=2):
        v = np.zeros(8, dtype=int); v[i] = si; v[j] = sj; vecs.append(v)
def embeds(C):
    n = len(C); found = []
    def rec(chosen):
        k = len(chosen)
        if k == n: found.append(list(chosen)); return True
        cands = [vecs[0]] if k == 0 else vecs          # norm-2 vectors form one orbit of the signed permutations
        for v in cands:
            if all(int(v @ chosen[j]) == C[k, j] for j in range(k)):
                chosen.append(v)
                if rec(chosen): return True
                chosen.pop()
        return False
    rec([]); return found[0] if found else None
for kind in ('A5', 'D5', 'E6'):
    e = embeds(cartan(kind))
    print('(2) %s root lattice isometrically in (Z^8, id): %s' % (kind, 'YES' if e is not None else 'NO'))

a, eta = sp.symbols('a eta')
print('(3) atom block: c_0 = s^(-a/3);  (3eta+1)(3eta+2) at eta = -a/3 :', sp.factor(((3*eta + 1)*(3*eta + 2)).subs(eta, -a/3)))

h, xi, t, b, A, beta_, kap, rho = sp.symbols('h xi t b A beta kappa rho')
j_, r_ = sp.symbols('j r', integer=True)
print('(4) exponent of -lambda_j minus that of e^{-i pi (2j+1)/(r-1)}:',
      sp.simplify(sp.I*sp.pi - 2*sp.pi*sp.I*(j_ + r_/2)/(r_ - 1) + sp.I*sp.pi*(2*j_ + 1)/(r_ - 1)))
for m_ in (0, 1):
    lhs = sp.exp(sp.I*sp.pi*(2*m_ - 1)*h) - sp.exp(sp.I*sp.pi*(4*m_ - 1)*h) - sp.exp(sp.I*sp.pi*(4*m_ - 3)*h)
    print('    exponential identity, m = %d: lhs + e^{%s 3 pi i h} = %s' % (m_, '-' if m_ == 0 else '+', sp.simplify(lhs + sp.exp((-3 if m_ == 0 else 3)*sp.pi*sp.I*h))))
x = sp.Symbol('x')
gam = sp.series(sp.gamma(1 + x)**5 / (sp.gamma(1 + 2*x)*sp.gamma(1 + 3*x)), x, 0, 3).removeO()
print('    Gamma ratio: Gamma(1+h)^5/(Gamma(1+2h)Gamma(1+3h)) mod h^3 =', sp.nsimplify(sp.simplify(gam)), ' (1 - 2 pi^2/3 h^2 expected)')
mukai = lambda v, w: v[1]*w[1]*6 - v[0]*w[2] - v[2]*w[0]        # (r, d h, e), h^2 = 6
eth = (1, t, 3*t**2); vO = (1, b, 3*b**2 + 1)
print('    (e^{th}, v(O_S(b))) + 3(t-b)^2 + 1 =', sp.expand(mukai(eth, vO) + 3*(t - b)**2 + 1))
pa = lambda aa: [A*((beta_ - aa)**2 + kap), 2*A*(beta_ - aa), A]          # c0, c1, c2
B = lambda P, Q: P[1]*Q[1] - 2*(P[0]*Q[2] + P[2]*Q[0])
print('    pairing: B(p_a, p_b) + 2A^2((a-b)^2 + 2 kappa) =', sp.expand(B(pa(a), pa(b)) + 2*A**2*((a - b)**2 + 2*kap)))
print('    pairing: chi(G_a,G_b) = chi(O_S((b-a)h)) =', sp.expand(2 + (b - a)**2*6/2), '-> kappa = 1/3 from (a-b)^2 + 2 kappa ~ (a-b)^2 + 2/3')
ls = sp.Symbol('L')    # L = log s/(2 pi i)
for sg in (1, -1):
    tauH = ls - sg*sp.Rational(1, 4)          # tau_H(-+27 i s) = log(-+ i s)/(2 pi i) + O(s)
    k = sp.solve(sp.Eq(3*tauH + kap, 3*ls + sg*sp.Rational(9, 4)), kap)[0]
    print('    cubic: copy with x = %s27is: kappa = %s' % ('-' if sg == 1 else '+', k))
dd, rr, ee, y = sp.symbols('d r e y', real=True)
T = sp.Rational(1, 2) + sp.I*y
val = mukai((1, T, 3*T**2), (rr, dd, ee))
print('    imaginary part: Im (e^{th}, (r,dh,e)) at t = 1/2 + iy =', sp.factor(sp.im(sp.expand(val))))
print('         value at (2,h,2):', sp.expand(val.subs({rr: 2, dd: 1, ee: 2})))
