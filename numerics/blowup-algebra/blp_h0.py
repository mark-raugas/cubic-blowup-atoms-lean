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
# OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Exact computer algebra behind the asymptotic-structure lemma for X~ = Bl_p X (cubic fourfold X):
the ambient quantum D-module of X~ in the mirror coordinates (X = q z^-3, s), its order-8 quantum differential
equation in X over Q(s), and the formal structure of that equation at X = infinity (z = 0).

Steps (each printed with its result):
 1. I-function series of Bl_p P^5 twisted by L = 3H - E (exact rationals, H*(Bl_p P^5) = Q[x,E]/(x^5,(x+E)E)).
    Check: the GKZ operators P1, P2 annihilate it (coefficientwise up to total degree N; the general proof is
    the recursion of the coefficients).
 2. M = D/(P1,P2): connection matrices on the standard monomials th_X^a th_s^b (a<=4, b<=1) over Q(X,s)
    by exact normal forms; integrability.
 3. n1 = (3+4s) th_X^4 + 4s th_X^3 - 2(1-4s) th_X^3 th_s - 3X(th_X - th_s). N = span(n1, th_X n1) is a
    sub-D-module of M of rank 2 (exact invariance check). Its symbol at X = s = 0 is x^3(x-2E), and
    Ann(x^3(x-2E)) = L.H*(Bl_p P^5) (dimension 8): so the solutions of M8 = M/N are exactly the eight
    functions int_{X~} I alpha, alpha ambient (the quantum central charges).
 4. Cyclic vector [1] of M8 for th_X and the order-8 operator L8 = sum_k p_k(X,s) th_X^k with
    L8 [1] = 0 in M8; check that L8 maps the series into Ann(L).
 5. Newton polygon of L8 at X = infinity, indicial polynomial of the slope-0 edge, characteristic polynomial
    of the slope-1/3 edge (= P_s up to a unit), exponent of the exponential formal solutions, resultants.
Run:  python -I blp_h0.py > output/blp_h0.txt   (needs sympy and python-flint; about 20 s)."""
import sympy as sp
from flint import fmpq

N = 14  # series order for the consistency checks

# ---------- 1. series -------------------------------------------------------------------------------------
def mul(u, v):
    w = [fmpq(0)] * 10
    for i in range(10):
        if u[i] == 0: continue
        a, b = i % 5, i // 5
        for j in range(10):
            if v[j] == 0: continue
            c, d = j % 5, j // 5
            A, B, sg = a + c, b + d, 1
            if B == 2: A, B, sg = A + 1, 1, -1          # E^2 = -xE
            if A > 4: continue                          # x^5 = 0
            w[A + 5 * B] += sg * u[i] * v[j]
    return w
def const(c): w = [fmpq(0)] * 10; w[0] = fmpq(c); return w
def add(u, v): return [a + b for a, b in zip(u, v)]
def scal(c, u): return [c * a for a in u]
def pw(u, k):
    o = const(1)
    for _ in range(k): o = mul(o, u)
    return o
xv = [fmpq(0)] * 10; xv[1] = fmpq(1)
Ev = [fmpq(0)] * 10; Ev[5] = fmpq(1)
Hv = add(xv, Ev); Lv = add(scal(3, xv), scal(2, Ev))
def inv(u):
    c = u[0]; n = scal(1 / c, add(u, const(-c))); out = const(1); p = const(1)
    for _ in range(6): p = mul(p, scal(-1, n)); out = add(out, p)
    return scal(1 / c, out)
def lin(v, k): return add(v, const(-k))
C = {}
for d1 in range(N + 1):
    for d2 in range(N + 1 - d1):
        n, m = d1 + 2 * d2, d2 - d1
        c = const(1)
        for k in range(1, n + 1): c = mul(c, lin(Lv, k))
        for k in range(1, d1 + 1): c = mul(c, pw(inv(lin(xv, k)), 5))
        for k in range(1, d2 + 1): c = mul(c, inv(lin(Hv, k)))
        if m >= 0:
            for k in range(1, m + 1): c = mul(c, inv(lin(Ev, k)))
        else:
            for k in range(0, -m): c = mul(c, add(Ev, const(k)))
        C[(d1, d2)] = c
# a series operator is a dict {(i,j,a,b): q}: q X^i s^j th_X^a th_s^b (coefficients to the left)
def apply_series(op, d):
    """coefficient of X^d1 s^d2 (times X^-x s^-H) of op applied to I."""
    out = const(0)
    for (i, j, a, b), q in op.items():
        e1, e2 = d[0] - i, d[1] - j
        if e1 < 0 or e2 < 0 or (e1, e2) not in C: continue
        tX = add(const(e1), scal(-1, xv)); tS = add(const(e2), scal(-1, Hv))
        out = add(out, scal(q, mul(mul(pw(tX, a), pw(tS, b)), C[(e1, e2)])))
    return out
Xs, ss, tX_, tS_ = sp.symbols('X s tX tS')
def poly_op(expr):
    P = sp.Poly(sp.expand(expr), Xs, ss, tX_, tS_)
    return {mon: sp.Rational(cf) for mon, cf in P.terms()}
def qq(op): return {k: fmpq(int(v.p), int(v.q)) for k, v in op.items()}
A_ = tX_ + 2 * tS_
P1e = tX_**5 - Xs * (A_ + 1) * (tX_ - tS_)
P2e = tS_ * (tS_ - tX_) - ss * (A_ + 1) * (A_ + 2)
n1e = (3 + 4 * ss) * tX_**4 + 4 * ss * tX_**3 - 2 * (1 - 4 * ss) * tX_**3 * tS_ - 3 * Xs * (tX_ - tS_)
P1, P2, n1 = qq(poly_op(P1e)), qq(poly_op(P2e)), qq(poly_op(n1e))
degs = [(d1, d2) for d1 in range(N + 1) for d2 in range(N + 1 - d1)]
bad = sum(1 for d in degs for op in (P1, P2) if any(v != 0 for v in apply_series(op, d)))
print('1. P1, P2 annihilate the I-series up to total degree %d:' % N, bad == 0)
bad = sum(1 for d in degs if any(v != 0 for v in mul(Lv, apply_series(n1, d))))
print('   n1 maps the I-series into Ann(L) up to total degree %d:' % N, bad == 0)

# ---------- 2. the D-module M = D/(P1,P2) over Q(X,s) ---------------------------------------------------
X, s = sp.symbols('X s')
std = [(a, b) for b in range(2) for a in range(5)]
sidx = {m: i for i, m in enumerate(std)}
def op_add(o, p, c=1):
    r = dict(o)
    for k, v in p.items(): r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v != 0}
def mono_times(a, b, op):
    """th_X^a th_s^b o op, op = {(a,b): coefficient in Q(X,s)}"""
    r = op
    for _ in range(b): r = op_add({(k[0], k[1] + 1): v for k, v in r.items()}, {k: s * sp.diff(v, s) for k, v in r.items()})
    for _ in range(a): r = op_add({(k[0] + 1, k[1]): v for k, v in r.items()}, {k: X * sp.diff(v, X) for k, v in r.items()})
    return r
def from_expr(e):
    P = sp.Poly(sp.expand(e), tX_, tS_)
    return {mon: sp.sympify(cf.as_expr()).subs({Xs: X, ss: s}) for mon, cf in P.terms()}
red5 = {k: X * v for k, v in from_expr((A_ + 1) * (tX_ - tS_)).items()}                       # th_X^5 = ...
red2 = {k: v / (1 - 4 * s) for k, v in
        from_expr((1 + 4 * ss) * tS_ * tX_ + ss * (tX_**2 + 3 * tX_ + 6 * tS_ + 2)).items()}   # th_s^2 = ...
def nf(op):
    op = {k: sp.cancel(v) for k, v in op.items() if v != 0}
    while True:
        big = [k for k in op if k[1] >= 2 or k[0] >= 5]
        if not big: return op
        k = max(big, key=lambda m: (m[0] + m[1], m[1]))
        cc = op.pop(k); a, b = k
        rep = mono_times(a, b - 2, red2) if b >= 2 else mono_times(a - 5, b, red5)
        op = op_add(op, {kk: cc * vv for kk, vv in rep.items()})
        op = {kk: sp.cancel(vv) for kk, vv in op.items() if sp.cancel(vv) != 0}
def tovec(op):
    v = sp.zeros(10, 1)
    for k, cc in op.items(): v[sidx[k]] += cc
    return v.applyfunc(sp.cancel)
AX = sp.zeros(10, 10); AS = sp.zeros(10, 10)
for (a, b) in std:
    AX[:, sidx[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    AS[:, sidx[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))
def thX(v): return (v.applyfunc(lambda cc: X * sp.diff(cc, X)) + AX * v).applyfunc(sp.cancel)
def thS(v): return (v.applyfunc(lambda cc: s * sp.diff(cc, s)) + AS * v).applyfunc(sp.cancel)
integ = all((thX(thS(sp.eye(10)[:, j])) - thS(thX(sp.eye(10)[:, j]))).applyfunc(sp.cancel) == sp.zeros(10, 1) for j in range(10))
print('2. M = D/(P1,P2) on the 10 standard monomials: connection integrable:', integ)

# ---------- 3. the rank-2 submodule N and the quotient M8 ------------------------------------------------
n1op = {}
for (i, j, a, b), q in poly_op(n1e).items(): n1op[(a, b)] = n1op.get((a, b), 0) + q * X**i * s**j
n1v = tovec(nf(n1op)); n1w = thX(n1v)
Nmat = sp.Matrix.hstack(n1v, n1w)
inv_ok = all(sp.Matrix.hstack(Nmat, f(v)).rank(simplify=True) == 2 for v in (n1v, n1w) for f in (thX, thS))
print('3. N = span(n1, th_X n1) has rank', Nmat.rank(simplify=True), 'and is stable under th_X, th_s:', inv_ok)
x_, E_ = sp.symbols('x E')
sig = sp.expand(sum(q * (-x_)**a * (-(x_ + E_))**b for (i, j, a, b), q in poly_op(n1e).items() if i == 0 and j == 0))
print('   symbol of n1 at X = s = 0:', sp.factor(sig))
G = sp.groebner([x_**5, (x_ + E_) * E_], E_, x_, order='lex')   # normal monomials x^a, x^a E
hb = [x_**a * E_**b for b in range(2) for a in range(5)]
def coords(f):
    r = sp.Poly(G.reduce(sp.expand(f))[1], x_, E_); return [r.coeff_monomial(m) for m in hb]
Msig = sp.Matrix([coords(sig * m) for m in hb]).T
ann = Msig.nullspace()
Lspan = sp.Matrix([coords((3 * x_ + 2 * E_) * m) for m in hb]).T
same = len(ann) == 8 and Lspan.rank() == 8 and sp.Matrix.hstack(Lspan, *ann).rank() == 8
print('   Ann(symbol) has dimension', len(ann), 'and equals L.H*(Bl_p P^5):', same)
q8 = [(a, b) for b in range(2) for a in range(4)]
Bq = sp.Matrix.hstack(*[sp.eye(10)[:, sidx[m]] for m in q8], n1v, n1w)
print('   th_X^a th_s^b (a<=3, b<=1) span a complement of N: det =', sp.factor(Bq.det()))
def proj(v): return (Bq.LUsolve(v)[:8, :]).applyfunc(sp.cancel)

# ---------- 4. cyclic vector and L8 -------------------------------------------------------------------
one = sp.eye(10)[:, 0]; vs = [one]
for k in range(8): vs.append(thX(vs[-1]))
pv = [proj(v) for v in vs]
Wr = sp.Matrix.hstack(*pv[:8])
print('4. det(1, th_X 1, ..., th_X^7 1) in M8 =', sp.factor(Wr.det()))
cf = Wr.LUsolve(pv[8]).applyfunc(sp.factor)
den = sp.factor(sp.lcm([sp.denom(sp.together(cc)) for cc in cf]))
p = {8: den}
for k in range(8): p[k] = sp.factor(sp.cancel(-cf[k] * den))
print('   L8 = sum_k p_k(X,s) th_X^k, with')
for k in range(9): print('     p_%d =' % k, p[k])
L8op = {}
for k in range(9):
    P = sp.Poly(sp.expand(p[k]), X, s)
    for (i, j), q in P.terms(): L8op[(i, j, k, 0)] = fmpq(int(q.p), int(q.q))
bad = sum(1 for d in degs if any(v != 0 for v in mul(Lv, apply_series(L8op, d))))
print('   L8 maps the I-series into Ann(L) up to total degree %d:' % N, bad == 0)

# ---------- 5. formal structure at X = infinity ---------------------------------------------------------
a, w, U, c, nu, t = sp.symbols('a w U c nu t')
dg = {k: sp.degree(p[k], X) for k in p}
lead = {k: sp.factor(sp.Poly(p[k], X).LC()) for k in p}
print('5. Newton points (k, deg_X p_k):', [(k, dg[k]) for k in range(9)])
hull0 = [k for k in p if dg[k] == 3]; hull1 = [k for k in p if 3 * dg[k] + k == 11]
below = all(dg[k] <= 3 and 3 * dg[k] + k <= 11 for k in p)
print('   slope-0 edge: k in', hull0, '; slope-1/3 edge: k in', hull1, '; all points on or below the two edges:', below)
print('   leading coefficients on the edges:', {k: lead[k] for k in sorted(set(hull0 + hull1))})
chi = sp.factor(sum(lead[k] * (-a)**k for k in hull0))
print('   slope-0 edge, f = X^(-a):  chi(a) =', chi)
ep = sp.factor(sum(lead[k] * w**k for k in hull1))
print('   slope-1/3 edge, f = exp(3w X^(1/3)):', ep)
Ps = (1 - 4 * s)**2 * U**2 + 27 * (1 - 36 * s) * U - 19683 * s
e6 = sp.expand(sp.cancel(ep / w**2))
e6U = sp.expand(e6.subs(w**6, U**2 / 729).subs(w**3, -U / 27))
print('   with w = -u/3, U = u^3: edge polynomial / P_s(U) =', sp.factor(sp.cancel(e6U / Ps)))
Dop = lambda g: sp.expand(sp.Rational(1, 3) * ((nu + c * t) * g + t * sp.diff(g, t)))
g = sp.Integer(1); acc = 0
for k in range(9): acc += sp.expand(p[k].subs(X, t**3)) * g; g = Dop(g)
Pt = sp.Poly(sp.expand(acc), t); top = sp.expand(Pt.coeff_monomial(t**11)); nxt = sp.expand(Pt.coeff_monomial(t**10))
sx = [f for f, mlt in sp.factor_list(top)[1] if sp.degree(f, c) == 6][0]
rem = sp.factor(sp.rem(nxt, sx, c))
print('   f = exp(c t) t^nu, t = X^(1/3): order t^11 gives the sextic', sx)
print('   order t^10, modulo the sextic:', rem)
fac = [f for f, mlt in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu) and sp.degree(f, c) > 1][0]
print('   Res_c(sextic, %s) =' % fac, sp.factor(sp.resultant(sx, fac, c)))
print('   disc_c(sextic) =', sp.factor(sp.discriminant(sx, c)))
print('   => nu = -2 at every root c; in z (q = 1, t = 1/z): e^(c/z) z^2 (1 + O(z)), c = -u.')
