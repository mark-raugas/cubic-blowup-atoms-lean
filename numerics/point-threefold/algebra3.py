# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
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
"""Exact algebra (sympy) for Y~ = Bl_p Y, Y a smooth cubic threefold, Y~ in |L| = |3H - E| on B = Bl_p P^4.

 A. H*(B) = Q[x,E]/(x^4, (x+E)E), x = H - E, int_B x^3 E = 1; c1(B) = 5x + 2E, c1(Y~) = 2x, int_{Y~} x^3 = 2.
 B. Spectrum: Batyrev ring R_s = Q(s)[x,E]/(x^4 - E L, (x+E)E - s L^2) (q = 1), quotient L.R_s, charpoly of
    c1 = 2x, Jordan structure at 0, Q_s(V), discriminant, rho = 1 locus, relation V = (4/27) U to the fourfold.
 C. Euler pairings chi(F,G) = int_B ch(F)^vee ch(G) td(B) (1 - e^{-L}) on ambient classes; the Kuznetsov
    classes k1, k2 of the paper; Orlov-type decompositions A and B (chi-semiorthogonality), mutation identities,
    the Stokes-orthogonality solutions that fix the carriers.
 D. Stokes directions arg(u' - u) on a grid of s, the free intervals G_s, F_s, and the regimes.
Run:  python -I algebra3.py   (output: output/algebra3.txt)"""
import math, cmath, os
import sympy as sp
import numpy as np
OUT = []
def pr(*a):
    t = ' '.join(str(v) for v in a); print(t, flush=True); OUT.append(t)

x, E, eps, lam, s, w, V, U = sp.symbols('x E eps lam s w V U')
H = x + E; L = 3*x + 2*E

pr('=== A. cohomology of B = Bl_p P^4 ===')
def red(p):
    P = sp.Poly(sp.expand(p), x, E); out = 0
    for (a, b), c in P.terms():
        if b == 0:
            if a <= 3: out += c*x**a
        else:
            n = a + b - 1
            if n <= 3: out += c*(-1)**(b-1)*x**n*E
    return sp.expand(out)
def mul(a, b): return red(a*b)
def integ(p):
    p = red(p)
    return sp.Poly(p, x, E).coeff_monomial(x**3*E) if p != 0 else 0
pr('int_B x^3E =', integ(x**3*E), ' int_B H^4 =', integ(H**4), ' int_B E^4 =', integ(E**4), ' x^4 =', red(x**4))
pr('c1(B) = 5H - 3E =', sp.expand(5*H - 3*E), ';  c1(B) - L =', sp.expand(5*H - 3*E - L), '= 2x = c1(Y~)')
pr('int_{Y~} x^3 = int_B L x^3 =', integ(L*x**3), '(degree of the projection f: Y~ -> P^3)')
pr('L.e = 1, L.lt = 2 (H.e = 0, H.lt = 1, E.e = -1, E.lt = 1); c1(Y~).e = 2, c1(Y~).lt = 0: weak Fano, c1.beta in 2Z')

pr('\n=== B. spectrum (q = 1) ===')
G = sp.groebner([x**4 - E*L, (x + E)*E - s*L**2], x, E, order='grevlex', domain='QQ(s)')
lead = [sp.Poly(g, x, E).monoms(order='grevlex')[0] for g in G.exprs]
basis = [x**i*E**j for i in range(10) for j in range(10) if not any(i >= p and j >= q for p, q in lead)]
n = len(basis)
def co(f):
    P = sp.Poly(G.reduce(sp.expand(f))[1], x, E); return [sp.together(P.coeff_monomial(b)) for b in basis]
M = sp.Matrix([co(L*b) for b in basis]).T
cols = []; cur = sp.zeros(n, 0)
for k in range(n):
    tt = cur.row_join(M[:, k])
    if tt.rank(simplify=True) > cur.shape[1]: cur, cols = tt, cols + [k]
Bm = cur
C = sp.Matrix.hstack(*[(Bm.T*Bm).LUsolve(Bm.T*sp.Matrix(co(2*x*L*basis[k]))) for k in cols]).applyfunc(sp.simplify)
cp = sp.factor(C.charpoly(lam).as_expr())
pr('dim R_s =', n, '  dim L.R_s =', Bm.shape[1])
pr('charpoly of c1 = 2x on L.R_s:', cp)
Q = (1-4*s)**2*V**2 + 4*(1-36*s)*V - 432*s
pr('equals lam^2 Q_s(lam^2)/(1-4s)^2:', sp.simplify(cp - lam**2*Q.subs(V, lam**2)/(1-4*s)**2) == 0)
pr('rank c1, rank c1^2 on L.R_s:', C.rank(simplify=True), (C*C).rank(simplify=True), '(one Jordan block of size 2 at 0)')
quad = (1-4*s)*w**2 + (1-12*s)*w - 9*s
pr('E = w x on the points with x != 0: (x+E)E = sL^2 gives', sp.factor(sp.expand((1+w)*w - s*(3+2*w)**2)), '= 0')
pr('x^4 = EL gives x^2 = w(3+2w), V = (2x)^2: Res_w(quad, V - 4w(3+2w)) =', sp.factor(sp.resultant(quad, V - 4*w*(3+2*w), w)))
pr('disc_V Q_s =', sp.factor(sp.discriminant(Q, V)), ';  Q_s(0) =', Q.subs(V, 0), ';  product of roots =', sp.factor(-432*s/(1-4*s)**2))
P4 = (1-4*s)**2*U**2 + 27*(1-36*s)*U - 19683*s
pr('fourfold relation: Q_s(4U/27)*(27/4)^2 = P_s(U):', sp.expand(Q.subs(V, 4*U/27)*sp.Rational(729, 16) - P4) == 0)
pr('Res_V(Q_s(V), Q_s(-V)) =', sp.factor(sp.resultant(Q, Q.subs(V, -V), V)), ' => rho = u_+/r_S = 1 iff s = 1/36')
pr('rho_threefold^2 = rho_fourfold^3 (same s)')
def spec(sv):
    a, b, c = (1-4*sv)**2, 4*(1-36*sv), -432*sv
    Vp = (-b + math.sqrt(b*b - 4*a*c))/(2*a); Vm = (-b - math.sqrt(b*b - 4*a*c))/(2*a)
    return math.sqrt(Vp), math.sqrt(-Vm)
for sv in [1e-3, 1/200, 1/50, 1/36, 1/20, 1/8, 1/5, 0.24]:
    up, rS = spec(sv)
    pr('  s=%-8.5g u_+=%.6f r_S=%.6f rho=%.5f beta=arg(u_+ + i r_S)=%.3f deg  (pi/2 - beta = %.3f deg)' % (
        sv, up, rS, up/rS, math.degrees(math.atan2(rS, up)), 90 - math.degrees(math.atan2(rS, up))))
sv = sp.symbols('sv', positive=True)
pr('small s: V_+ =', sp.series(sp.solve(Q, V)[1].subs(s, sv), sv, 0, 2), ' (108 s = T_Y^2 Q_Y, Q_Y = s)')

pr('\n=== C. Euler pairings on ambient classes ===')
def series_fn(f, y, N=4):
    se = sp.series(f(eps), eps, 0, N+1).removeO(); out = 0; yp = 1
    for k in range(N+1): out += se.coeff(eps, k)*yp; yp = mul(yp, y)
    return red(out)
tdf = lambda D: series_fn(lambda e: e/(1 - sp.exp(-e)), D)
td = tdf(x)
for _ in range(3): td = mul(td, tdf(x))
td = mul(mul(td, tdf(H)), tdf(E)); td = mul(td, series_fn(lambda e: 1 - sp.exp(-e), L))
def dual(p):
    P = sp.Poly(red(p), x, E); return sp.expand(sum(c*(-1)**(a+b)*x**a*E**b for (a, b), c in P.terms()))
def chi(a, b): return integ(mul(mul(dual(a), b), td))
def O(a, b): return series_fn(sp.exp, a*H + b*E)
def jOE(m): return red(O(0, -m) - O(0, -(m+1)))
k = sp.symbols('k')
val = sp.expand(integ(mul(red(series_fn(sp.exp, k*x)), td)))
pr('chi(O(k x)) =', sp.factor(val), ' = chi(P3,O(k)) + chi(P3,O(k-2)):',
   sp.simplify(val - sp.binomial(k+3, 3).expand(func=True) - sp.binomial(k+1, 3).expand(func=True)) == 0)
pr('chi(pi*O(k)), k=-2..3:', [chi(O(0, 0), O(kk, 0)) for kk in range(-2, 4)], '(cubic threefold: -1,0,1,5,15,34)')
pr('chi(jOE(m), jOE(m)) =', chi(jOE(0), jOE(0)), ' chi(jOE(m-1), jOE(m)) =', chi(jOE(-1), jOE(0)), ' chi(jOE(m), jOE(m-1)) =', chi(jOE(0), jOE(-1)))
k1 = red(10*O(0, 0) - 5*O(1, 0) + O(2, 0)); k2 = red(41*O(0, 0) - 15*O(1, 0) + O(3, 0))
pr('Kuznetsov classes k1 = 10[O]-5[O(1)]+[O(2)], k2 = 41[O]-15[O(1)]+[O(3)] (pulled back):')
pr('  chi(O,k), chi(O(1),k), chi(jOE,k), chi(k,jOE(-1)), chi(k, pi*O(-1)) for k1, k2:',
   [[chi(O(0, 0), kk), chi(O(1, 0), kk), chi(jOE(0), kk), chi(kk, jOE(-1)), chi(kk, O(-1, 0))] for kk in (k1, k2)])
Gk = sp.Matrix([[chi(a, b) for b in (k1, k2)] for a in (k1, k2)])
pr('  chi-Gram on (k1, k2):', Gk.tolist(), ' det =', Gk.det(), ' symmetrised:', (Gk + Gk.T).tolist())
# Psi = L_O o (- x O(1)) on K(Ku(Y)): [Psi v] = [v(1)] - chi(O, v(1)) [O]  (computed on Y via pullback)
def tw(p): return red(mul(p, O(1, 0)))
Pk = [red(tw(kk) - chi(O(0, 0), tw(kk))*O(0, 0)) for kk in (k1, k2)]
A_ = sp.Matrix([[chi(a, b) for b in (k1, k2)] for a in (k1, k2)])
cPsi = [A_.solve(sp.Matrix([chi(a, pk) for a in (k1, k2)])) for pk in Pk]
pr('  Psi k1 = %s, Psi k2 = %s  (in the basis k1, k2; paper: -5k1+k2, -21k1+4k2)' % (list(cPsi[0]), list(cPsi[1])))
pr('  [pi*G (x) O(H-E)] = [pi*(G(1))] - rk(G)[jOE]:',
   all(red(mul(kk, O(1, -1)) - tw(kk) + chi(jOE(0), kk)*0 + sp.Poly(red(kk), x, E).coeff_monomial(1)*jOE(0)) == 0 for kk in (k1, k2)),
   '(rk k1 =', sp.Poly(k1, x, E).coeff_monomial(1), ', rk k2 =', sp.Poly(k2, x, E).coeff_monomial(1), ')')
pr('mutations:  [O(E-H)] = [pi*O(-1)] + [jOE(-1)]:', red(O(-1, 1) - O(-1, 0) - jOE(-1)) == 0,
   ';  [O(-E)] = [O] - [jOE]:', red(O(0, -1) - O(0, 0) + jOE(0)) == 0)
pr('  chi(jOE(-1), pi*O(-1)) =', chi(jOE(-1), O(-1, 0)), '(= dim of RHom up to sign: C[-1])', ' chi(O, jOE) =', chi(O(0, 0), jOE(0)),
   ' chi(jOE, O) =', chi(jOE(0), O(0, 0)), ' chi(pi*O(-1), jOE(-1)) =', chi(O(-1, 0), jOE(-1)))
dA = [('jOE(-1)', jOE(-1)), ('pi*O(-1)', O(-1, 0)), ('k1', k1), ('k2', k2), ('O', O(0, 0)), ('jOE', jOE(0))]
dB = [('O(E-H)', O(-1, 1)), ('jOE(-1)', jOE(-1)), ('k1', k1), ('k2', k2), ('O(-E)', O(0, -1)), ('O', O(0, 0))]
for name, seq in (('A', dA), ('B', dB)):
    bad = [(seq[j][0], seq[i][0]) for i in range(len(seq)) for j in range(i+1, len(seq))
           if chi(seq[j][1], seq[i][1]) != 0 and not {seq[i][0], seq[j][0]} <= {'k1', 'k2'}]
    ex = [chi(c, c) for nm, c in seq if nm not in ('k1', 'k2')]
    pr('decomposition %s: chi(later, earlier) = 0 off Ku: %s; chi(E_j,E_j) = %s' % (name, bad == [], ex))
    Gm = sp.Matrix([[chi(a, b) for nb, b in seq] for na, a in seq]); pr('   Gram matrix', Gm.tolist(), ' det', Gm.det())
pr('Stokes orthogonality, regime A, line of xi_1 in span(O(E-H), jOE(-1)) with chi(., jOE(-1)) = 0:')
a, b = sp.symbols('a b')
F = a*O(-1, 1) + b*jOE(-1); sol = sp.solve(chi(F, jOE(-1)), b); pr('  b =', sol, ' class', red(F.subs(b, sol[0]).subs(a, 1)) == red(O(-1, 0)) and 'pi*O(-1)')
pr('Stokes orthogonality, regime B, line of eta_0 in span(jOE, O) with chi(O, .) = 0:')
F = a*jOE(0) + b*O(0, 0); sol = sp.solve(chi(O(0, 0), F), b); pr('  b =', sol, ' class = -[O(-E)]:', red(F.subs(b, sol[0]).subs(a, 1) + O(0, -1)) == 0)
pr('Basis check: Gram det of {pi*O(-1), pi*O, pi*O(1), pi*O(2), jOE(-1), jOE} =',
   sp.Matrix([[chi(p, q_) for q_ in [O(-1, 0), O(0, 0), O(1, 0), O(2, 0), jOE(-1), jOE(0)]] for p in [O(-1, 0), O(0, 0), O(1, 0), O(2, 0), jOE(-1), jOE(0)]]).det())

pr('\n=== D. Stokes directions and free intervals ===')
def wrap(t):
    t = (t + math.pi) % (2*math.pi) - math.pi; return t if t > -math.pi + 1e-15 else t + 2*math.pi
def free(dirs, c):
    rel = sorted(wrap(d - c) for d in dirs)
    lo = max([r for r in rel if r < -1e-13], default=rel[-1] - 2*math.pi); hi = min([r for r in rel if r > 1e-13], default=rel[0] + 2*math.pi)
    return c + lo, c + hi
ok = True; worst = 10
for sv in np.concatenate([np.geomspace(1e-7, 1e-2, 300), np.linspace(1e-2, 0.25 - 1e-7, 3000)]):
    up, rS = spec(sv); beta = math.atan2(rS, up)
    ev = {'xi0': up, 'xi1': -up, 'eta0': -1j*rS, 'eta1': 1j*rS, '0': 0j}
    rows = {u: [cmath.phase(ev[v] - ev[u]) for v in ev if v != u] for u in ev}
    G_ = free(rows['xi0'], 0.0); F_ = free(rows['eta0'], -math.pi/2)
    ok &= abs(G_[0] + math.pi - beta) < 1e-9 and abs(G_[1] - math.pi + beta) < 1e-9
    ok &= abs(F_[0] + math.pi + beta) < 1e-9 and abs(F_[1] - beta) < 1e-9
    # intervals of the other carriers, containing theta in (0,pi/2)
    X1a = free(rows['xi1'], beta/2); E0b = free(rows['eta0'], (beta + math.pi/2)/2); E1 = free(rows['eta1'], math.pi/2)
    ok &= abs(X1a[0]) < 1e-9 and abs(X1a[1] - beta) < 1e-9 and abs(E0b[0] - beta) < 1e-9 and abs(E0b[1] - math.pi/2) < 1e-9
    ok &= abs(E1[0] + beta) < 1e-9 and abs(E1[1] - math.pi - beta) < 1e-9
    Z0 = free(rows['0'], math.pi/4); ok &= abs(Z0[0]) < 1e-9 and abs(Z0[1] - math.pi/2) < 1e-9
    # the ray -pi/2: eta0 unique maximiser of Re(u e^{i pi/2}) = -Im u, margin r_S
    vals = sorted([-(ev[u]).imag for u in ev], reverse=True); worst = min(worst, (vals[0] - vals[1])/rS)
    # xi0 unique maximiser of Re u for every s
    ok &= up > 0
pr('on 3300 values of s in (0,1/4): G_s = (-(pi-beta), pi-beta), F_s = (-pi-beta, beta); the xi1-line is constant on (0,beta),')
pr('  the eta0-line on (beta, pi/2), the eta1-line on (-beta, pi+beta), A_0 on (0, pi/2):', ok)
pr('  eta0 = -i r_S is the unique maximiser of -Im u along arg z = -pi/2, relative margin min (gap/r_S) =', round(worst, 12))
pr('  xi0 = u_+ is the unique maximiser of Re u for every s (the others have real part -u_+, 0, 0, 0)')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'algebra3.txt'), 'w').write('\n'.join(OUT) + '\n')
