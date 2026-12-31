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
"""Exact GKZ / D-module elimination for X~ = Bl_P X (cubic fourfold X in C8, P a plane), uniformly in sigma:
the ambient quantum D-module in the toric coordinates (y1, y2) = (q/z, Q'/z^2), its rank-9 quotient, the order-9
operator L9 along the curve y1 = w, y2 = sigma w^2 (q = 1, w = 1/z) with coefficients in Z[sigma][w], and its formal
structure at w = infinity over Q(sigma).

Steps (each printed with its result):
 1. P1 = th1^3 - y1 (th1 + 2 th2 + 1)(th1 - th2),  P2 = th2^3 (th2 - th1) - y2 (th1 + 2 th2 + 1)(th1 + 2 th2 + 2) annihilate
    the I-series and n = -th2 (3 th1^2 - 6 th1 th2 + 4 th2^2) + 3 y1 th2 (th1 - th2) + 8 y2 (th1 + 2 th2 + 1) maps it into
    Ann(L), up to total degree NT (series check).
 2. M = D/(D P1 + D P2): exact normal forms on the 12 monomials th1^a th2^b (a <= 2, b <= 3) (leading monomials th1^3,
    th2^4, both monic); connection matrices polynomial in y; integrability.
 3. N = span(n, th1 n, th1^2 n) is stable under th1, th2; with nine standard monomials it gives a basis of M with
    constant determinant; the symbols of n, th1 n, th1^2 n at y = 0 span Ann(L) in H*(Y). So M9 = M/N is the ambient
    quantum D-module, with connection matrices polynomial in y.
 4. Curve y1 = w, y2 = sigma w^2 (th_w = th1 + 2 th2): cyclic determinant of [1]; L9 = sum_k p_k(w, sigma) th_w^k,
    primitive in Z[sigma, w]; check L . (L9 I) = 0 on the w-series at three rational sigma.
 5. Newton polygon at w = infinity over Q[sigma]: vertex coefficients, the slope-1 edge polynomial (= unit c^3 P6(-c)),
    the slope-0 indicial polynomial (= unit (a-1)(a-2)(a-3)), the resonance obstructions (no logarithm), the next order
    (nu + 2) * quintic on the slope-1 edge and its resultant with P6(-c); the exceptional set in sigma.
 6. Batyrev ring R = Q(sigma)[H, f]/(f^3 - E L, H^3 E - sigma L^2), E = H - f: the Jordan type of c1* = L at 0 on L R,
    from the gcd of the coordinates of L^2 P6(L) and the vanishing of L^3 P6(L).
Writes output/gkz_plane.txt (log) and output/L9_plane.txt (the coefficients p_k).
Run:  python -I gkz_plane.py   (needs sympy and python-flint; about a minute)."""
import os, sys, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from flint import fmpq
import series_plane as S

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    t = ' '.join(str(x) for x in a); print(t, flush=True); LOG.append(t)
T0 = time.time()

# ---------- 1. series checks -------------------------------------------------------------------------------------
NT = 9
C = S.coeffs(NT)
y1, y2, t1s, t2s = sp.symbols('y1 y2 t1 t2')
def opd(e):
    P = sp.Poly(sp.expand(e), y1, y2, t1s, t2s)
    return {m: fmpq(int(c.p), int(c.q)) for m, c in P.terms()}
P1e = t1s**3 - y1 * (t1s + 2*t2s + 1) * (t1s - t2s)
P2e = t2s**3 * (t2s - t1s) - y2 * (t1s + 2*t2s + 1) * (t1s + 2*t2s + 2)
ne = -t2s*(3*t1s**2 - 6*t1s*t2s + 4*t2s**2) + 3*y1*t2s*(t1s - t2s) + 8*y2*(t1s + 2*t2s + 1)
degs = [(a, b) for a in range(NT + 1) for b in range(NT + 1 - a) if a + b <= NT - 2]
ok1 = all(all(x == 0 for x in S.apply_op(opd(e), C, d)) for e in (P1e, P2e) for d in degs)
ok2 = all(all(x == 0 for x in S.mul(S.Lv, S.apply_op(opd(ne), C, d))) for d in degs)
say('1. P1, P2 annihilate the I-series, and L.(n I) = 0, up to total degree %d in (y1, y2):' % (NT - 2), ok1, ok2)

# ---------- 2. M ----------------------------------------------------------------------------------------------------
std = [(a, b) for b in range(4) for a in range(3)]
sidx = {m: i for i, m in enumerate(std)}; NS = 12
def op_add(o, p, c=1):
    r = dict(o)
    for k, v in p.items(): r[k] = sp.expand(r.get(k, 0) + c * v)
    return {k: v for k, v in r.items() if v != 0}
def mono_times(a, b, op):
    """th1^a th2^b o op (op = {(a, b): polynomial in y})"""
    r = op
    for _ in range(b): r = op_add({(k[0], k[1] + 1): v for k, v in r.items()}, {k: y2 * sp.diff(v, y2) for k, v in r.items()})
    for _ in range(a): r = op_add({(k[0] + 1, k[1]): v for k, v in r.items()}, {k: y1 * sp.diff(v, y1) for k, v in r.items()})
    return r
def from_expr(e):
    P = sp.Poly(sp.expand(e), t1s, t2s)
    return {mon: sp.expand(cf.as_expr()) for mon, cf in P.terms()}
red1 = from_expr(y1 * (t1s + 2*t2s + 1) * (t1s - t2s))                      # th1^3 = ...   mod D P1
red2 = from_expr(t1s * t2s**3 + y2 * (t1s + 2*t2s + 1) * (t1s + 2*t2s + 2))  # th2^4 = ...   mod D P2
def nf(op):
    """normal form; the order (total degree, then th2-degree) decreases at each step"""
    op = {k: sp.expand(v) for k, v in op.items() if sp.expand(v) != 0}
    while True:
        big = [k for k in op if k[0] >= 3 or k[1] >= 4]
        if not big: return op
        k = max(big, key=lambda m: (m[0] + m[1], m[1])); cc = op.pop(k); a, b = k
        rep = mono_times(a - 3, b, red1) if a >= 3 else mono_times(a, b - 4, red2)
        op = op_add(op, {kk: cc * vv for kk, vv in rep.items()})
def tovec(op):
    v = sp.zeros(NS, 1)
    for k, cc in op.items(): v[sidx[k]] += cc
    return v
A1 = sp.zeros(NS, NS); A2 = sp.zeros(NS, NS)
for (a, b) in std:
    A1[:, sidx[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    A2[:, sidx[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))
def th1(v): return (v.applyfunc(lambda c: y1 * sp.diff(c, y1)) + A1 * v).applyfunc(sp.expand)
def th2(v): return (v.applyfunc(lambda c: y2 * sp.diff(c, y2)) + A2 * v).applyfunc(sp.expand)
integ = all((th1(th2(sp.eye(NS)[:, j])) - th2(th1(sp.eye(NS)[:, j]))).applyfunc(sp.expand) == sp.zeros(NS, 1) for j in range(NS))
say('2. M on th1^a th2^b (a <= 2, b <= 3): connection matrices polynomial in y:',
    all(sp.denom(sp.together(e)).is_number for e in list(A1) + list(A2)), '; integrable:', integ)

# ---------- 3. N and M9 ---------------------------------------------------------------------------------------------
n1 = tovec(nf(from_expr(ne))); n2 = th1(n1); n3 = th1(n2)
keep = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
Bq = sp.Matrix.hstack(*[sp.eye(NS)[:, sidx[m]] for m in keep], n1, n2, n3)
say('3. det(complement monomials', keep, ', n, th1 n, th1^2 n) =', sp.factor(Bq.det()))
Binv = Bq.inv().applyfunc(sp.cancel)
stab = all(all(sp.cancel(x) == 0 for x in (Binv * f(g))[:9]) for g in (n1, n2, n3) for f in (th1, th2))
say('   N stable under th1 and th2:', stab, '; th2 n in N:', all(sp.cancel(x) == 0 for x in (Binv * th2(n1))[:9]))
Hs, fs = sp.symbols('H f')
def symb(e):   # value at y = 0, th1 = -f, th2 = -H
    return sp.expand(e.subs({y1: 0, y2: 0}).subs({t1s: -fs, t2s: -Hs}, simultaneous=True))
syms = [symb(ne), symb(t1s * ne), symb(t1s**2 * ne)]
G = sp.groebner([fs**3, Hs**4 - Hs**3 * fs], Hs, fs, order='grevlex')
hb = [Hs**a * fs**b for a in range(4) for b in range(3)]
def coords(p):
    r = sp.Poly(G.reduce(sp.expand(p))[1], Hs, fs); return [r.coeff_monomial(m) for m in hb]
annL = sp.Matrix([coords((2 * Hs + fs) * m) for m in hb]).T.nullspace()
Smat = sp.Matrix([coords(p) for p in syms]).T
say('   symbols at y = 0:', [sp.factor(G.reduce(p)[1]) for p in syms])
say('   they span Ann(L) (dimension %d):' % len(annL), Smat.rank() == 3 and sp.Matrix.hstack(Smat, *annL).rank() == 3)
cols9 = [sidx[m] for m in keep]
B1 = (Binv[:9, :] * A1)[:, cols9].applyfunc(sp.expand); B2 = (Binv[:9, :] * A2)[:, cols9].applyfunc(sp.expand)
def U1(v): return (v.applyfunc(lambda c: y1 * sp.diff(c, y1)) + B1 * v).applyfunc(sp.expand)
def U2(v): return (v.applyfunc(lambda c: y2 * sp.diff(c, y2)) + B2 * v).applyfunc(sp.expand)
say('   M9 connection polynomial in y:', all(sp.denom(sp.together(e)).is_number for e in list(B1) + list(B2)),
    '; integrable:', all((U1(U2(sp.eye(9)[:, j])) - U2(U1(sp.eye(9)[:, j]))).applyfunc(sp.expand) == sp.zeros(9, 1) for j in range(9)))

# ---------- 4. curve, cyclic vector, L9 -----------------------------------------------------------------------------
w, s = sp.symbols('w sigma')
Bw = (B1 + 2 * B2).subs({y1: w, y2: s * w**2}).applyfunc(sp.expand)
vs = [sp.eye(9)[:, 0]]
for k in range(9):
    v = vs[-1]; vs.append((v.applyfunc(lambda c: w * sp.diff(c, w)) + Bw * v).applyfunc(sp.expand))
K = sp.QQ[w, s]; F = K.get_field()
Wm = DomainMatrix([[K.from_sympy(vs[k][i]) for k in range(9)] for i in range(9)], (9, 9), K)
detW = sp.factor(K.to_sympy(Wm.det()))
say('4. cyclic determinant det(1, th_w 1, ..., th_w^8 1) in M9 =', detW)
WF = DomainMatrix([[F.from_sympy(vs[k][i]) for k in range(9)] for i in range(9)], (9, 9), F)
bF = DomainMatrix([[F.from_sympy(vs[9][i])] for i in range(9)], (9, 1), F)
sol = WF.lu_solve(bF)
cs = [F.to_sympy(sol[i, 0].element) for i in range(9)]
den = sp.lcm([sp.denom(sp.together(e)) for e in cs])
p = {9: sp.expand(den)}
for k in range(9): p[k] = sp.expand(sp.cancel(-cs[k] * den))
g = sp.gcd_list([p[k] for k in p]); p = {k: sp.expand(sp.cancel(p[k] / g)) for k in p}
cont = sp.gcd_list([c for k in p for c in sp.Poly(p[k], w, s).coeffs()])
p = {k: sp.expand(p[k] / cont) for k in p}
deg = {k: sp.degree(p[k], w) for k in p}
say('   L9 = sum_k p_k(w, sigma) th_w^k, p_k in Z[sigma][w] primitive; Newton points (k, deg_w p_k):', [(k, deg[k]) for k in range(10)],
    '; sigma-degrees:', [sp.degree(p[k], s) for k in range(10)], ' [%.0f s]' % (time.time() - T0))
with open(os.path.join(OUT, 'L9_plane.txt'), 'w') as fh:
    fh.write('# L9 = sum_k p_k(w,sigma) theta_w^k annihilates the nine ambient charges of Bl_P X along y1 = w, y2 = sigma w^2\n')
    for k in range(10): fh.write('p_%d = %s\n' % (k, sp.factor(p[k])))
NW = 40
def series_w(sv, N):
    Cn = S.coeffs(N); B = [S.zero() for _ in range(N + 1)]
    for (d1, d2), cv in Cn.items():
        if d1 + 2 * d2 <= N: B[d1 + 2 * d2] = S.add(B[d1 + 2 * d2], S.scal(sv**d2, cv))
    return B
for sv in (fmpq(1, 20), fmpq(1, 3), fmpq(2)):
    B = series_w(sv, NW); bad = 0
    pk = {k: sp.Poly(p[k].subs(s, sp.Rational(int(sv.p), int(sv.q))), w) for k in p}
    for m in range(NW + 1):
        acc = S.zero()
        for k in range(10):
            for (d,), cf in pk[k].terms():
                if m - d < 0: continue
                v = B[m - d]
                for _ in range(k): v = S.mul(S.add(S.const(m - d), S.scal(-1, S.Lv)), v)   # th_w on w^n: n - (f + 2H)
                acc = S.add(acc, S.scal(fmpq(int(cf.p), int(cf.q)), v))
        if any(cc != 0 for cc in S.mul(S.Lv, acc)): bad += 1
    say('   sigma = %s: L.(L9 I) = 0 up to w^%d:' % (sv, NW), bad == 0)

# ---------- 5. formal structure at w = infinity, uniformly in sigma ------------------------------------------------
c, nu, a, lam = sp.symbols('c nu a lam')
lead = {k: sp.factor(sp.Poly(p[k], w).LC()) for k in p}
say('5. leading coefficients in w (vertices k = 0, 3, 9; the others lie on the edges):')
for k in range(10): say('   k = %d:' % k, lead[k])
P6 = lam**6 + 3*lam**5 + (3 - 48*s)*lam**4 + (1 - 960*s)*lam**3 + (768*s**2 - 2424*s)*lam**2 + (-13056*s**2 - 2268*s)*lam + (-4096*s**3 + 3456*s**2 - 729*s)
top = deg[0]; c9 = deg[9] + 9
on1 = all(k + deg[k] == c9 for k in range(3, 10)) and all(k + deg[k] < c9 for k in range(3))
on0 = all(deg[k] == top for k in range(4)) and all(deg[k] < top for k in range(4, 10))
say('   slope-1 edge k = 3..9 (k + deg = %d) and slope-0 edge k = 0..3 (deg = %d), all other points strictly below:' % (c9, top), on1 and on0)
ch1 = sum(lead[k] * c**k for k in range(3, 10))
say('   slope-1 edge polynomial / (c^3 P6(-c)) =', sp.factor(sp.cancel(ch1 / (c**3 * P6.subs(lam, -c)))))
def chi(m):   # L w^-b = sum_m chi_m(b) w^(m - b)
    return sp.expand(sum(sp.Poly(p[k], w).coeff_monomial(w**m) * (-a)**k for k in range(10)))
chi0, chi1, chi2 = chi(top), chi(top - 1), chi(top - 2)
say('   slope-0 indicial polynomial (f = w^-a = z^a): chi0(a) =', sp.factor(chi0))
say('   f = w^-a sum_j b_j w^-j: order j gives chi0(a + j) b_j + chi1(a + j - 1) b_(j-1) + chi2(a + j - 2) b_(j-2) + ... = 0;')
say('   resonance obstructions: chi1(1) =', sp.factor(chi1.subs(a, 1)), '(a = 1, j = 1); chi1(2) =', sp.factor(chi1.subs(a, 2)),
    '(a = 2, j = 1, and a = 1, j = 2 with b_1 free); chi2(1) =', sp.factor(chi2.subs(a, 1)), '(a = 1, j = 2)')
say('   => three formal solutions z (1 + O(z)), z^2 (1 + O(z)), z^3 (1 + O(z)), without logarithms')
gg = sp.Integer(1); acc = 0
for k in range(10):
    acc += p[k] * gg; gg = sp.expand((c * w + nu) * gg + w * sp.diff(gg, w))
Pw = sp.Poly(sp.expand(acc), w)
nxt = sp.expand(Pw.coeff_monomial(w**(c9 - 1)))
P6m = sp.expand(P6.subs(lam, -c))
rem = sp.factor(sp.rem(sp.Poly(nxt, c), sp.Poly(P6m, c)).as_expr())
say('   f = e^(c w) w^nu: order w^%d is the edge polynomial; order w^%d modulo P6(-c):' % (c9, c9 - 1), rem)
qf = [f for f, m in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu)][0]
say('   Res_c(P6(-c), quintic) =', sp.factor(sp.resultant(sp.Poly(P6m, c), sp.Poly(qf, c))))
say('   disc_lam P6 =', sp.factor(sp.discriminant(P6, lam)), ';  P6(0) =', sp.factor(P6.subs(lam, 0)))
excl = sp.factor(lead[0] * lead[9])
say('   exceptional set: zeros of', excl, '; real ones:', sorted(set(float(r) for f, m in sp.factor_list(excl)[1] for r in sp.Poly(f, s).nroots() if abs(sp.im(r)) < 1e-12)))
say('   => for 0 < sigma < 27/64 the slope-0 part has length 3 and exponents 1, 2, 3 without logarithms, and nu = -2 at the six',
    'simple nonzero roots u of P6: formal solutions e^(-u/z) z^2 (1 + O(z)).  [%.0f s]' % (time.time() - T0))

# ---------- 6. Batyrev ring: cyclicity and Jordan type --------------------------------------------------------------
Hb, fb = sp.symbols('Hb fb')
Eb = Hb - fb; Lb = 2 * Hb + fb
Gb = sp.groebner([fb**3 - Eb * Lb, Hb**3 * Eb - s * Lb**2], Hb, fb, order='grevlex', domain=sp.QQ.frac_field(s))
mons = sorted({m for m in itertools.product(range(6), range(6)) if not any(m[0] >= lm[0] and m[1] >= lm[1] for lm in
              [sp.Poly(g_, Hb, fb).monoms(order='grevlex')[0] for g_ in Gb.exprs])})
say('6. Batyrev ring: standard monomials (H^i f^j):', mons, '(dimension %d)' % len(mons))
def cb(f_):
    r_ = sp.Poly(Gb.reduce(sp.expand(f_))[1], Hb, fb); return [sp.factor(r_.coeff_monomial(Hb**i * fb**j)) for (i, j) in mons]
P6L = sp.expand(P6.subs(lam, Lb))
J2 = cb(Lb**2 * P6L); J3 = cb(Lb**3 * P6L)
say('   L^2 P6(L) (= L P6(L) on the generator L of L R): gcd of its coordinates =', sp.factor(sp.gcd_list([sp.numer(sp.together(x)) for x in J2 if x != 0])),
    '; L^3 P6(L) = 0:', all(sp.simplify(x) == 0 for x in J3))
say('   => on L R the minimal polynomial of c1* is lam^2 P6(lam) for sigma != 27/64, so the eigenvalue 0 (multiplicity 3) has',
    'Jordan type (2,1) (so c1* has no cyclic vector on the ambient part, while [1] is cyclic for the D-module, step 4).'
    '  total %.0f s' % (time.time() - T0))
with open(os.path.join(OUT, 'gkz_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
