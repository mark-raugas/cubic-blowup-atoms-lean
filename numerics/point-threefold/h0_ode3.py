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
"""Exact computer algebra behind the asymptotic-structure lemma for Y~ = Bl_p Y (Y a smooth cubic threefold):
the ambient quantum D-module of Y~ in the mirror coordinates (X = q z^-2, s), its order-6 quantum differential
equation in X over Q(s), and its formal structure at X = infinity (z = 0).

 1. I-series of Bl_p P^4 twisted by L = 3H - E; check that P1 = th_X^4 + X(th_X+2th_s+1)(th_X-th_s) and
    P2 = th_s(th_s-th_X) - s(th_X+2th_s+1)(th_X+2th_s+2) annihilate it (up to total degree N).
 2. M = D/(P1,P2) on th_X^a th_s^b (a<=3, b<=1), rank 8; integrability.
 3. The quantum Lefschetz relation n1: the operators of order <= (3,1), degree <= 1 in X and <= 2 in s that map
    the I-series into Ann(L) (solved for exactly); N = span(n1, th_X n1) is a rank-2 sub-D-module; symbol and its
    annihilator L.H*(B) (dimension 6).
 4. Cyclic vector [1] of M6 = M/N and the order-6 operator L6 = sum_k p_k(X,s) th_X^k.
 5. Newton polygon of L6 at X = infinity; slope-0 indicial polynomial; slope-1/2 edge polynomial (= Q_s up to a
    unit); exponent nu of the exponential solutions; resultants.
Run:  python -I h0_ode3.py   (output: output/h0_ode3.txt)"""
import os
import sympy as sp
from flint import fmpq, fmpq_mat
OUT = []
def pr(*a):
    t = ' '.join(str(v) for v in a); print(t, flush=True); OUT.append(t)
N = 12
DIM = 8   # basis x^a (a<=3), x^a E (a<=3); index a + 4b
def mul(u, v):
    w = [fmpq(0)]*DIM
    for i in range(DIM):
        if u[i] == 0: continue
        a, b = i % 4, i // 4
        for j in range(DIM):
            if v[j] == 0: continue
            c, d = j % 4, j // 4
            A, B, sg = a + c, b + d, 1
            if B == 2: A, B, sg = A + 1, 1, -1
            if A > 3: continue
            w[A + 4*B] += sg*u[i]*v[j]
    return w
def const(c): w = [fmpq(0)]*DIM; w[0] = fmpq(c); return w
def add(u, v): return [a + b for a, b in zip(u, v)]
def scal(c, u): return [c*a for a in u]
def pw(u, k):
    o = const(1)
    for _ in range(k): o = mul(o, u)
    return o
xv = [fmpq(0)]*DIM; xv[1] = fmpq(1)
Ev = [fmpq(0)]*DIM; Ev[4] = fmpq(1)
Hv = add(xv, Ev); Lv = add(scal(3, xv), scal(2, Ev))
def inv(u):
    c = u[0]; n = scal(1/c, add(u, const(-c))); out = const(1); p = const(1)
    for _ in range(5): p = mul(p, scal(-1, n)); out = add(out, p)
    return scal(1/c, out)
def lin(v, k): return add(v, const(-k))
C = {}
for d1 in range(N + 1):
    for d2 in range(N + 1 - d1):
        n, m = d1 + 2*d2, d2 - d1
        c = const(1)
        for k in range(1, n + 1): c = mul(c, lin(Lv, k))
        for k in range(1, d1 + 1): c = mul(c, pw(inv(lin(xv, k)), 4))
        for k in range(1, d2 + 1): c = mul(c, inv(lin(Hv, k)))
        if m >= 0:
            for k in range(1, m + 1): c = mul(c, inv(lin(Ev, k)))
        else:
            for k in range(0, -m): c = mul(c, add(Ev, const(k)))
        C[(d1, d2)] = c
def apply_series(op, d):
    out = const(0)
    for (i, j, a, b), q in op.items():
        e1, e2 = d[0] - i, d[1] - j
        if e1 < 0 or e2 < 0 or (e1, e2) not in C: continue
        tX = add(const(e1), scal(-1, xv)); tS = add(const(e2), scal(-1, Hv))
        out = add(out, scal(q, mul(mul(pw(tX, a), pw(tS, b)), C[(e1, e2)])))
    return out
Xs, ss, tX_, tS_ = sp.symbols('X s tX tS')
def poly_op(expr):
    P = sp.Poly(sp.expand(expr), Xs, ss, tX_, tS_); return {mon: sp.Rational(cf) for mon, cf in P.terms()}
def qq(op): return {k: fmpq(int(v.p), int(v.q)) for k, v in op.items()}
A_ = tX_ + 2*tS_
P1e = tX_**4 + Xs*(A_ + 1)*(tX_ - tS_)
P2e = tS_*(tS_ - tX_) - ss*(A_ + 1)*(A_ + 2)
P1, P2 = qq(poly_op(P1e)), qq(poly_op(P2e))
degs = [(d1, d2) for d1 in range(N + 1) for d2 in range(N + 1 - d1)]
bad = sum(1 for d in degs for op in (P1, P2) if any(v != 0 for v in apply_series(op, d)))
pr('1. P1, P2 annihilate the I-series up to total degree %d:' % N, bad == 0)

# ---- 3a. solve for n1 -------------------------------------------------------------------------------
mons = [(i, j, a, b) for i in range(2) for j in range(3) for a in range(4) for b in range(2)]
rowsq = []
for d in degs:
    if sum(d) > N - 2: continue
    vecs = [mul(Lv, apply_series({m: fmpq(1)}, d)) for m in mons]
    for comp in range(DIM): rowsq.append([vecs[k][comp] for k in range(len(mons))])
Mq = sp.Matrix(len(rowsq), len(mons), lambda r, c: sp.Rational(int(rowsq[r][c].p), int(rowsq[r][c].q)))
ns = Mq.nullspace()
pr('3. operators sum c X^i s^j th_X^a th_s^b (i<=1, j<=2, a<=3, b<=1) mapping the series into Ann(L): dim', len(ns))
X, s = sp.symbols('X s')
cands = [sp.expand(sum(v[k]*Xs**m[0]*ss**m[1]*tX_**m[2]*tS_**m[3] for k, m in enumerate(mons))) for v in ns]
for c_ in cands: pr('   ', sp.factor(c_))
n1e = (3 + 4*ss)*tX_**3 + 4*ss*tX_**2 - 2*(1 - 4*ss)*tX_**2*tS_ + 3*Xs*(tX_ - tS_)
n1 = qq(poly_op(n1e))
pr('   take n1 = (3+4s) th_X^3 + 4s th_X^2 - 2(1-4s) th_X^2 th_s + 3X(th_X - th_s) (the first, times 3):',
   sp.expand(3*cands[0] - n1e) == 0)
bad = sum(1 for d in degs if any(v != 0 for v in mul(Lv, apply_series(n1, d))))
pr('   n1 maps the I-series into Ann(L) up to total degree %d:' % N, bad == 0)

# ---- 2. the D-module M -----------------------------------------------------------------------------------
std = [(a, b) for b in range(2) for a in range(4)]
sidx = {m: i for i, m in enumerate(std)}
def op_add(o, p, c=1):
    r = dict(o)
    for k, v in p.items(): r[k] = r.get(k, 0) + c*v
    return {k: v for k, v in r.items() if v != 0}
def mono_times(a, b, op):
    r = op
    for _ in range(b): r = op_add({(k[0], k[1] + 1): v for k, v in r.items()}, {k: s*sp.diff(v, s) for k, v in r.items()})
    for _ in range(a): r = op_add({(k[0] + 1, k[1]): v for k, v in r.items()}, {k: X*sp.diff(v, X) for k, v in r.items()})
    return r
def from_expr(e):
    P = sp.Poly(sp.expand(e), tX_, tS_)
    return {mon: sp.sympify(cf.as_expr()).subs({Xs: X, ss: s}) for mon, cf in P.terms()}
red4 = {k: -X*v for k, v in from_expr((A_ + 1)*(tX_ - tS_)).items()}
red2 = {k: v/(1 - 4*s) for k, v in from_expr((1 + 4*ss)*tS_*tX_ + ss*(tX_**2 + 3*tX_ + 6*tS_ + 2)).items()}
def nf(op):
    op = {k: sp.cancel(v) for k, v in op.items() if v != 0}
    while True:
        big = [k for k in op if k[1] >= 2 or k[0] >= 4]
        if not big: return op
        k = max(big, key=lambda m: (m[0] + m[1], m[1]))
        cc = op.pop(k); a, b = k
        rep = mono_times(a, b - 2, red2) if b >= 2 else mono_times(a - 4, b, red4)
        op = op_add(op, {kk: cc*vv for kk, vv in rep.items()})
        op = {kk: sp.cancel(vv) for kk, vv in op.items() if sp.cancel(vv) != 0}
def tovec(op):
    v = sp.zeros(8, 1)
    for k, cc in op.items(): v[sidx[k]] += cc
    return v.applyfunc(sp.cancel)
AX = sp.zeros(8, 8); AS = sp.zeros(8, 8)
for (a, b) in std:
    AX[:, sidx[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    AS[:, sidx[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))
def thX(v): return (v.applyfunc(lambda cc: X*sp.diff(cc, X)) + AX*v).applyfunc(sp.cancel)
def thS(v): return (v.applyfunc(lambda cc: s*sp.diff(cc, s)) + AS*v).applyfunc(sp.cancel)
integ = all((thX(thS(sp.eye(8)[:, j])) - thS(thX(sp.eye(8)[:, j]))).applyfunc(sp.cancel) == sp.zeros(8, 1) for j in range(8))
pr('2. M = D/(P1,P2) on the 8 standard monomials: connection integrable:', integ)
n1op = {}
for (i, j, a, b), q in poly_op(n1e).items(): n1op[(a, b)] = n1op.get((a, b), 0) + q*X**i*s**j
n1v = tovec(nf(n1op)); n1w = thX(n1v)
Nmat = sp.Matrix.hstack(n1v, n1w)
inv_ok = all(sp.Matrix.hstack(Nmat, f(v)).rank(simplify=True) == 2 for v in (n1v, n1w) for f in (thX, thS))
pr('3. N = span(n1, th_X n1) has rank', Nmat.rank(simplify=True), 'and is stable under th_X, th_s:', inv_ok)
x_, E_ = sp.symbols('x E')
sig = sp.expand(sum(q*(-x_)**a*(-(x_ + E_))**b for (i, j, a, b), q in poly_op(n1e).items() if i == 0 and j == 0))
pr('   symbol of n1 at X = s = 0:', sp.factor(sig))
Gb = sp.groebner([x_**4, (x_ + E_)*E_], E_, x_, order='lex')
hb = [x_**a*E_**b for b in range(2) for a in range(4)]
def coords(f):
    r = sp.Poly(Gb.reduce(sp.expand(f))[1], x_, E_); return [r.coeff_monomial(m) for m in hb]
Msig = sp.Matrix([coords(sig*m) for m in hb]).T
ann = Msig.nullspace()
Lspan = sp.Matrix([coords((3*x_ + 2*E_)*m) for m in hb]).T
same = len(ann) == 6 and Lspan.rank() == 6 and sp.Matrix.hstack(Lspan, *ann).rank() == 6
pr('   Ann(symbol) has dimension', len(ann), 'and equals L.H*(Bl_p P^4):', same)
q6 = [(a, b) for b in range(2) for a in range(3)]
Bq = sp.Matrix.hstack(*[sp.eye(8)[:, sidx[m]] for m in q6], n1v, n1w)
pr('   th_X^a th_s^b (a<=2, b<=1) span a complement of N: det =', sp.factor(Bq.det()))
def proj(v): return (Bq.LUsolve(v)[:6, :]).applyfunc(sp.cancel)

# ---- 4. cyclic vector and L6 ---------------------------------------------------------------------------
one = sp.eye(8)[:, 0]; vs = [one]
for k in range(6): vs.append(thX(vs[-1]))
pv = [proj(v) for v in vs]
Wr = sp.Matrix.hstack(*pv[:6])
pr('4. det(1, th_X 1, ..., th_X^5 1) in M6 =', sp.factor(Wr.det()))
cf = Wr.LUsolve(pv[6]).applyfunc(sp.factor)
den = sp.factor(sp.lcm([sp.denom(sp.together(cc)) for cc in cf]))
p = {6: den}
for k in range(6): p[k] = sp.factor(sp.cancel(-cf[k]*den))
pr('   L6 = sum_k p_k(X,s) th_X^k, with')
for k in range(7): pr('     p_%d =' % k, p[k])
L6op = {}
for k in range(7):
    P = sp.Poly(sp.expand(p[k]), X, s)
    for (i, j), q in P.terms(): L6op[(i, j, k, 0)] = fmpq(int(q.p), int(q.q))
bad = sum(1 for d in degs if any(v != 0 for v in mul(Lv, apply_series(L6op, d))))
pr('   L6 maps the I-series into Ann(L) up to total degree %d:' % N, bad == 0)

# ---- 5. formal structure at X = infinity -----------------------------------------------------------------
a, wv, c, nu, t = sp.symbols('a w c nu t')
dg = {k: sp.degree(p[k], X) for k in p}
lead = {k: sp.factor(sp.Poly(p[k], X).LC()) for k in p}
pr('5. Newton points (k, deg_X p_k):', [(k, dg[k]) for k in range(7)])
top = max(dg.values()); hull0 = [k for k in p if dg[k] == top]
k0 = max(hull0); D6 = dg[6]
slope = sp.Rational(top - D6, 6 - k0)
hull1 = [k for k in p if sp.Rational(dg[k]) == top - slope*(k - k0) and k >= k0]
below = all(dg[k] <= top and dg[k] <= top - slope*(k - k0) for k in p)
pr('   slope-0 edge over k in', sorted(hull0), '; edge of slope -%s through k in %s; all points on or below:' % (slope, sorted(hull1)), below)
pr('   leading coefficients on the edges:', {k: lead[k] for k in sorted(set(hull0 + hull1))})
chi_ = sp.factor(sum(lead[k]*(-a)**k for k in hull0))
pr('   slope-0 edge, f = X^(-a):  chi(a) =', chi_, '  roots:', sp.solve(chi_, a))
ep = sp.factor(sum(lead[k]*wv**k for k in hull1))
pr('   slope-%s edge, f = exp(2w X^(1/2)) (th_X -> w X^(1/2)):' % slope, ep)
Vv = sp.symbols('V')
Qs = (1 - 4*s)**2*Vv**2 + 4*(1 - 36*s)*Vv - 432*s
e4 = sp.expand(sp.cancel(ep/wv**min(hull1)))
pr('   with c = 2w = -u, V = u^2 = 4w^2: edge polynomial / Q_s(V) =', sp.factor(sp.cancel(sp.expand(e4.subs(wv**4, Vv**2/16).subs(wv**2, Vv/4))/Qs)))
Dop = lambda g: sp.expand(sp.Rational(1, 2)*((nu + c*t)*g + t*sp.diff(g, t)))
g = sp.Integer(1); acc = 0
for k in range(7): acc += sp.expand(p[k].subs(X, t**2))*g; g = Dop(g)
Pt = sp.Poly(sp.expand(acc), t); dT = Pt.degree()
topc = sp.expand(Pt.coeff_monomial(t**dT)); nxt = sp.expand(Pt.coeff_monomial(t**(dT - 1)))
qu = [f for f, mlt in sp.factor_list(topc)[1] if sp.degree(f, c) == 4][0]
rem = sp.factor(sp.rem(nxt, qu, c))
pr('   f = exp(c t) t^nu, t = X^(1/2): order t^%d gives the quartic' % dT, qu)
pr('   order t^%d, modulo the quartic:' % (dT - 1), rem)
fl = [f for f, mlt in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu) and sp.degree(f, c) > 1]
for fac in fl: pr('   Res_c(quartic, %s) =' % fac, sp.factor(sp.resultant(qu, fac, c)))
pr('   disc_c(quartic) =', sp.factor(sp.discriminant(qu, c)), '; quartic at c = 0:', sp.factor(qu.subs(c, 0)))
pr('   => nu as given by the linear factor in nu at every root c; in z (q = 1, t = 1/z): e^(c/z) z^(-nu) (1 + O(z)), c = -u.')
# Poincare rank in t: coefficient of d^k/dt^k has t-degree <= k + 2 max_{j>=k} deg_X p_j
pr('   t-degrees k + 2 max_{j>=k} deg p_j, k = 0..6:', [k + 2*max(dg[j] for j in range(k, 7)) for k in range(7)],
   ' (top coefficient: degree', 6 + 2*dg[6], ', leading', sp.factor(sp.Poly(p[6], X).LC()*sp.Rational(1, 2**6)), ')')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'h0_ode3.txt'), 'w').write('\n'.join(OUT) + '\n')
