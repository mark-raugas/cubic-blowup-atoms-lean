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
"""Exact computer algebra for the asymptotic structure of the ambient quantum D-module of X~ = Bl_P X:
the GKZ module of Y = Bl_P P^5 twisted by L = 2H + f, its quantum-Lefschetz quotient of rank 9, the order-9
operator in w = 1/z (q = 1, Qp = sigma, so y1 = w, y2 = sigma w^2) over Q(w, sigma), and its formal structure
at w = infinity (z = 0).

Steps:
 1. series check: P1, P2 and n annihilate the I-series (n: modulo Ann(L)) up to total degree N.
 2. M = D/(P1, P2) on the 12 standard monomials th1^a th2^b (a <= 2, b <= 3) over Q(y1,y2); integrability.
 3. N = D-span of n (rank 3), symbol of n, Ann(symbol) = L.H*(Y) (dimension 9); M9 = M/N.
 4. cyclic vector [1] for th_w = th1 + 2 th2 on the curve y2 = sigma y1^2; operator L9 = sum_k p_k(w,sigma) th_w^k.
 5. Newton polygon at w = infinity: slope-1 edge (exponential factors) vs the spectrum, exponent nu of the
    exponential formal solutions, slope-0 edge (indicial polynomial of the zero block).
Usage: python -I h0_plane.py [SIGMA]  (SIGMA rational: steps 4-5 at that value, much faster).
Output: output/h0_plane[_SIGMA].txt (and output/h0_plane_ops[_SIGMA].txt with the coefficients p_k)."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from flint import fmpq
import series_plane as S

OUT = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
Nser = 9
C = S.coeffs(Nser)
y1s, y2s, t1s, t2s = sp.symbols('y1 y2 t1 t2')
def poly_op(e):
    P = sp.Poly(sp.expand(e), y1s, y2s, t1s, t2s)
    return {m: sp.Rational(c) for m, c in P.terms()}
def qq(op): return {k: fmpq(int(v.p), int(v.q)) for k, v in op.items()}
P1e = t1s**3 - y1s * (t1s + 2*t2s + 1) * (t1s - t2s)
P2e = t2s**3 * (t2s - t1s) - y2s * (t1s + 2*t2s + 1) * (t1s + 2*t2s + 2)
ne = -t2s * (3*t1s**2 - 6*t1s*t2s + 4*t2s**2) + 3*y1s*t2s*(t1s - t2s) + 8*y2s*(t1s + 2*t2s + 1)
degs = [(a, b) for a in range(Nser + 1) for b in range(Nser + 1 - a) if a + b <= Nser - 2]
ok1 = all(all(x == 0 for x in S.apply_op(qq(poly_op(e)), C, d)) for e in (P1e, P2e) for d in degs)
ok2 = all(all(x == 0 for x in S.mul(S.Lv, S.apply_op(qq(poly_op(ne)), C, d))) for d in degs)
say('1. P1 =', P1e, '; P2 =', P2e)
say('   n =', ne)
say('   P1, P2 annihilate the I-series, n maps it into Ann(L), up to total degree %d:' % (Nser - 2), ok1, ok2)

# ---------- 2. the D-module M over Q(y1,y2) ---------------------------------------------------------------------
y1, y2 = sp.symbols('y1 y2')
std = [(a, b) for b in range(4) for a in range(3)]
sidx = {m: i for i, m in enumerate(std)}
NS = len(std)
def op_add(o, p, c=1):
    r = dict(o)
    for k, v in p.items(): r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v != 0}
def mono_times(a, b, op):
    """th1^a th2^b o op, op = {(a,b): coefficient in Q(y1,y2)}"""
    r = op
    for _ in range(b): r = op_add({(k[0], k[1] + 1): v for k, v in r.items()}, {k: y2 * sp.diff(v, y2) for k, v in r.items()})
    for _ in range(a): r = op_add({(k[0] + 1, k[1]): v for k, v in r.items()}, {k: y1 * sp.diff(v, y1) for k, v in r.items()})
    return r
def from_expr(e):
    P = sp.Poly(sp.expand(e), t1s, t2s)
    return {mon: sp.sympify(cf.as_expr()).subs({y1s: y1, y2s: y2}) for mon, cf in P.terms()}
red1 = from_expr(y1s * (t1s + 2*t2s + 1) * (t1s - t2s))                      # th1^3 = ...
red2 = from_expr(t1s * t2s**3 + y2s * (t1s + 2*t2s + 1) * (t1s + 2*t2s + 2))  # th2^4 = ...
def nf(op):
    op = {k: sp.cancel(v) for k, v in op.items() if v != 0}
    while True:
        big = [k for k in op if k[0] >= 3 or k[1] >= 4]
        if not big: return op
        k = max(big, key=lambda m: (m[0] + m[1], m[1]))
        cc = op.pop(k); a, b = k
        rep = mono_times(a - 3, b, red1) if a >= 3 else mono_times(a, b - 4, red2)
        op = op_add(op, {kk: cc * vv for kk, vv in rep.items()})
        op = {kk: sp.cancel(vv) for kk, vv in op.items() if sp.cancel(vv) != 0}
def tovec(op):
    v = sp.zeros(NS, 1)
    for k, cc in op.items(): v[sidx[k]] += cc
    return v.applyfunc(sp.cancel)
A1 = sp.zeros(NS, NS); A2 = sp.zeros(NS, NS)
for (a, b) in std:
    A1[:, sidx[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    A2[:, sidx[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))
def th1(v): return (v.applyfunc(lambda c: y1 * sp.diff(c, y1)) + A1 * v).applyfunc(sp.cancel)
def th2(v): return (v.applyfunc(lambda c: y2 * sp.diff(c, y2)) + A2 * v).applyfunc(sp.cancel)
integ = all((th1(th2(sp.eye(NS)[:, j])) - th2(th1(sp.eye(NS)[:, j]))).applyfunc(sp.cancel) == sp.zeros(NS, 1) for j in range(NS))
say('2. M = D/(P1,P2) on the 12 standard monomials th1^a th2^b (a<=2, b<=3): connection integrable:', integ,
    ' [%.0f s]' % (time.time() - T0))

# ---------- 3. N and M9 -------------------------------------------------------------------------------------------
nop = {}
for (i, j, a, b), q in poly_op(ne).items(): nop[(a, b)] = nop.get((a, b), 0) + q * y1**i * y2**j
nv = tovec(nf(nop))
gensN = [nv]
for _ in range(4):
    added = False
    for g in list(gensN):
        for f in (th1, th2):
            w_ = f(g)
            if sp.Matrix.hstack(*gensN, w_).rank(simplify=True) > len(gensN):
                gensN.append(w_); added = True
    if not added: break
Nmat = sp.Matrix.hstack(*gensN)
stable = all(sp.Matrix.hstack(Nmat, f(g)).rank(simplify=True) == len(gensN) for g in gensN for f in (th1, th2))
say('3. N = D.n has rank', len(gensN), '; stable under th1, th2:', stable)
H_, f_ = sp.symbols('H f')
sig = sp.expand(sum(q * (-f_)**a * (-H_)**b for (i, j, a, b), q in poly_op(ne).items() if i == 0 and j == 0))
say('   symbol of n at y = 0 (th1 -> -f, th2 -> -H):', sp.factor(sig))
G = sp.groebner([f_**3, H_**4 - H_**3 * f_], H_, f_, order='grevlex')
hb = [H_**a * f_**b for a in range(4) for b in range(3)]
def coords(p):
    r = sp.Poly(G.reduce(sp.expand(p))[1], H_, f_); return [r.coeff_monomial(m) for m in hb]
Msig = sp.Matrix([coords(sig * m) for m in hb]).T
ann = Msig.nullspace()
Lspan = sp.Matrix([coords((2 * H_ + f_) * m) for m in hb]).T
same = len(ann) == 9 and Lspan.rank() == 9 and sp.Matrix.hstack(Lspan, *ann).rank() == 9
say('   Ann(symbol) has dimension', len(ann), 'and equals L.H*(Y):', same)
q9 = None
import itertools
for drop in itertools.combinations(range(NS), 3):
    keep = [m for i, m in enumerate(std) if i not in drop]
    Bq = sp.Matrix.hstack(*[sp.eye(NS)[:, sidx[m]] for m in keep], *gensN)
    d = sp.factor(Bq.det())
    if d != 0:
        q9 = keep; break
say('   complement of N: th1^a th2^b for', q9, '; det =', d)
def proj(v): return (Bq.LUsolve(v)[:9, :]).applyfunc(sp.cancel)

# ---------- 4. cyclic vector and L9 on the curve y1 = w, y2 = sigma w^2 ---------------------------------------
w, s = sp.symbols('w sigma')
SIG = sys.argv[1] if len(sys.argv) > 1 else None   # optional rational value of sigma for steps 4-5
if SIG is not None:
    s = sp.Rational(SIG); say('   steps 4-5 at sigma =', s)
def thw(v): return (th1(v) + 2 * th2(v)).applyfunc(sp.cancel)
one = sp.eye(NS)[:, sidx[(0, 0)]]; vs = [one]
for k in range(9): vs.append(thw(vs[-1]))
sub_ = {y1: w, y2: s * w**2}
pv = [proj(v).subs(sub_).applyfunc(sp.cancel) for v in vs]
Wr = sp.Matrix.hstack(*pv[:9])
dW = sp.factor(Wr.det())
say('4. det(1, th_w 1, ..., th_w^8 1) in M9 =', dW, ' [%.0f s]' % (time.time() - T0))
def solve_fixed_sigma():
    """Cramer's rule by exact evaluation and interpolation (sigma rational): clear the denominators column by
    column, so that W' x' = b' has polynomial entries in w, evaluate the determinants at rational points with
    flint and interpolate (degree bounds from the column degrees; checked at extra points)."""
    from flint import fmpq_mat, fmpq
    cols = [[sp.together(e) for e in v] for v in pv]
    cden = [sp.lcm([sp.fraction(e)[1] for e in c]) for c in cols]
    polc = [[sp.Poly(sp.cancel(e * cden[j]), w) for e in cols[j]] for j in range(10)]
    cdeg = [max(P.degree() for P in polc[j]) for j in range(10)]
    def ev(P, x): return sum((fmpq(int(sp.Rational(c).p), int(sp.Rational(c).q)) * x ** e[0] for e, c in P.terms()), fmpq(0))
    def dets(x):
        M = [[ev(polc[j][i], x) for j in range(10)] for i in range(9)]
        base = fmpq_mat([[M[i][j] for j in range(9)] for i in range(9)]).det()
        out = []
        for k in range(9):
            out.append(fmpq_mat([[M[i][9] if j == k else M[i][j] for j in range(9)] for i in range(9)]).det())
        return base, out
    dmax = sum(sorted(cdeg)[-9:]) + 1
    xs = [fmpq(n + 2, 3) for n in range(dmax + 4)]
    vals = [dets(x) for x in xs]
    def interp(ys):
        pts = [(sp.Rational(int(x.p), int(x.q)), sp.Rational(int(y.p), int(y.q))) for x, y in zip(xs[:dmax + 1], ys[:dmax + 1])]
        P = sp.expand(sp.interpolate(pts, w))
        ok = all(P.subs(w, sp.Rational(int(x.p), int(x.q))) == sp.Rational(int(y.p), int(y.q)) for x, y in zip(xs[dmax + 1:], ys[dmax + 1:]))
        return P, ok
    D0, ok0 = interp([v[0] for v in vals])
    Nk = [interp([v[1][k] for v in vals]) for k in range(9)]
    say('   fixed-sigma solve: degree bound', dmax, '; interpolation checks:', ok0 and all(o for _, o in Nk))
    # x'_k = N_k / D0 solves W' x' = b'; x_k = x'_k c_k / c_9 (x' = diag(c)^-1 x c_9)
    cf = [sp.cancel(Nk[k][0] / D0 * cden[k] / cden[9]) for k in range(9)]
    return cf
if SIG is not None:
    cf = solve_fixed_sigma()
else:
    cf = Wr.LUsolve(pv[9]).applyfunc(sp.factor)
den = sp.factor(sp.lcm([sp.denom(sp.together(cc)) for cc in cf]))
p = {9: den}
for k in range(9): p[k] = sp.factor(sp.cancel(-cf[k] * den))
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'h0_plane_ops%s.txt' % ('' if SIG is None else '_' + SIG.replace('/', '_'))), 'w') as fh:
    for k in range(10): fh.write('p_%d = %s\n' % (k, p[k]))
say('   L9 = sum_k p_k(w,sigma) th_w^k; p_9 =', p[9], '; all p_k written to h0_plane_ops.txt')
# check: L9 maps the series into Ann(L) (as an operator in th1, th2 on the curve: th_w = th1 + 2 th2, w = y1, sigma = y2/y1^2)
L9op = {}
for k in range(10):
    e = sp.expand(sp.cancel(p[k]))
    P = sp.Poly(sp.expand(e), w, s) if SIG is None else sp.Poly(sp.expand(e), w)
    for ij, q in P.terms():
        i, j = ij if SIG is None else (ij[0], 0)
        # w^i sigma^j = y1^(i-2j) y2^j ; th_w^k = (th1 + 2 th2)^k
        for kk in range(k + 1):
            c = sp.binomial(k, kk) * 2**(k - kk)
            key = (i - 2*j, j, kk, k - kk)
            L9op[key] = L9op.get(key, 0) + q * c
neg = [k for k in L9op if k[0] < 0 and L9op[k] != 0]
if SIG is None: say('   L9 has polynomial coefficients in (y1, y2):', not neg)
bad = 0 if SIG is not None else sum(1 for d in degs if any(x != 0 for x in S.mul(S.Lv, S.apply_op(qq({k: v for k, v in L9op.items() if v != 0}), C, d))))
say('   L9 maps the I-series into Ann(L) up to total degree %d:' % (Nser - 2), bad == 0 if SIG is None else 'not checked at a fixed sigma')

# ---------- 5. formal structure at w = infinity ---------------------------------------------------------------
dg = {k: sp.degree(sp.expand(p[k]), w) for k in p}
lead = {k: sp.factor(sp.Poly(sp.expand(p[k]), w).LC()) for k in p}
say('5. Newton points (k, deg_w p_k):', [(k, dg[k]) for k in range(10)])
top0 = max(dg.values())
hull0 = [k for k in p if dg[k] == top0]
kmax = max(hull0)
# slope-1 edge: points with deg + k maximal along the line through (9, dg[9])
c9 = dg[9] + 9
hull1 = [k for k in p if dg[k] + k == c9]
below = all(dg[k] <= top0 and dg[k] + k <= c9 for k in p)
say('   slope-0 edge: k in', hull0, '; slope-1 edge: k in', hull1, '; all points on or below:', below)
a, c, nu, t = sp.symbols('a c nu t')
chi0 = sp.factor(sum(lead[k] * (-a)**k for k in hull0))
say('   slope-0 edge, f = w^(-a) (= z^a):  chi(a) =', chi0)
ep = sp.factor(sum(lead[k] * c**k for k in hull1))
say('   slope-1 edge, f = exp(c w):', ep)
lam = sp.symbols('lam')
P6 = lam**6 + 3*lam**5 + (3 - 48*s)*lam**4 + (1 - 960*s)*lam**3 + (768*s**2 - 2424*s)*lam**2 + (-13056*s**2 - 2268*s)*lam + (-4096*s**3 + 3456*s**2 - 729*s)
q6 = sp.factor(sp.cancel(ep / P6.subs(lam, -c)))
say('   edge polynomial / P6(-c) =', q6)
# next order: f = exp(c w) w^nu
Dop = lambda g: sp.expand((nu + c * t) * g + t * sp.diff(g, t))
g = sp.Integer(1); acc = 0
for k in range(10): acc += sp.expand(p[k].subs(w, t)) * g; g = Dop(g)
Pt = sp.Poly(sp.expand(acc), t)
top = sp.expand(Pt.coeff_monomial(t**c9)); nxt = sp.expand(Pt.coeff_monomial(t**(c9 - 1)))
sx = sp.Poly(P6.subs(lam, -c), c)
rem = sp.factor(sp.rem(sp.Poly(nxt, c), sx).as_expr())
say('   order w^%d, modulo P6(-c):' % (c9 - 1), rem)
fl = sp.factor_list(rem)[1]
fac = [f for f, m in fl if f.has(c) and not f.has(nu)]
for f in fac:
    say('   Res_c(P6(-c), %s) =' % f, sp.factor(sp.resultant(sx.as_expr(), f, c)))
say('   disc_c P6(-c) =', sp.factor(sp.discriminant(sx.as_expr(), c)), ' [%.0f s]' % (time.time() - T0))
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'h0_plane%s.txt' % ('' if SIG is None else '_' + SIG.replace('/', '_'))), 'w') as fh:
    fh.write('\n'.join(OUT) + '\n')
