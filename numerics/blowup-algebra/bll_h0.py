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
"""Exact GKZ / D-module elimination behind the asymptotic-structure lemma for X~ = Bl_l X (cubic fourfold X,
l a line): the ambient quantum D-module of X~ in the toric coordinates (Q1, Q2) = (Q^e, Q^l'), its rank-9
quotient, the order-9 quantum differential operator L9 along the Euler line Q1 = w^2, Q2 = s w (q = 1, w = 1/z),
with coefficients in Q[s][w], and the formal structure of L9 at w = infinity, uniformly in s.

Steps (each printed with its result):
 1. I-series of Bl_l P^5 (H*(Y) = Q[x,E]/(x^4, H^2 E), H = x + E), twisted by L = 3x + 2E, exact rationals.
    Check: the GKZ operators
        P1 = T1^4 - Q1 (T1 + 2 T2 + 1)(T2 - T1),   P2 = T2^2 (T2 - T1) + Q2 (T1 + 2 T2 + 1)(T1 + 2 T2 + 2)
    (T_i = Q_i d/dQ_i) annihilate it up to total degree NT.
 2. M = D/(D P1 + D P2) over Q(Q1,Q2): exact normal forms (leading monomials T1^4, T2^3, both monic) on the
    12 standard monomials T1^a T2^b (a <= 3, b <= 2); connection matrices polynomial in Q; integrability.
 3. n1 = 3T1^3 - 6T1^2 T2 + 4T1 T2^2 + 3Q1 (T1 - T2) + 8Q2 T1 (T1 + 2T2 + 1) (found by an ansatz with
    coefficients of degree <= 1 in Q, one-dimensional kernel; it is then checked exactly):
    N = span(n1, T1 n1, T1^2 n1) is stable under T1, T2 (exact), T2 n1 lies in N; the monomials T1^a T2^b
    (a, b <= 2) span a complement with constant determinant 72. Symbols at Q = 0: a3, x a3, x^2 a3 with
    a3 = x(x^2 + 2xE + 4E^2); they span Ann(L) (dimension 3). Hence the solutions of M9 = M/N are exactly the
    nine functions int_Y I L alpha (the ambient quantum central charges).
 4. M9 restricted to the Euler line; cyclic vector [1]; L9 = sum_k p_k(w,s) theta_w^k in Q[s][w].
    Check: L9 maps the I-series into Ann(L) (series in w at three rational s up to order NW); comparison with
    the operator fitted at s = 1/10.
 5. Newton polygon of L9 at w = infinity over Q[s]: vertex coefficients, the slope-1 edge polynomial
    (= unit(s) c^2 P_s(-c)), the slope-0 indicial polynomial (= unit(s) (a-1)(a-2)), absence of the log term,
    the next-order factor (nu + 2) * sextic, and the resultant; the exceptional set in s.
 6. theta_s [1] = sum_k r_k theta_w^k [1] in M9 on the Euler line; r_k bounded at w = infinity with limits
    (0, 1/3, 0, ..., 0): on the zero block s d/ds acts on the coefficient of z as -1/3 (homogeneity).
 7. Cyclicity of 1 for c1* on the ambient quantum ring (Krylov minors over Q[s]).
Writes output/bll_h0.txt (log) and output/L9_line.txt (the coefficients p_k); reads output/bll_qde_fit_1_10.txt
(the operator fitted at s = 1/10 by bll_qde_fit.py) for the comparison in step 4.
Run:  python -I bll_h0.py   (needs sympy and python-flint; about 1 min)."""
import os
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from flint import fmpq, fmpq_mat

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    t = ' '.join(str(x) for x in a); print(t, flush=True); LOG.append(t)

# ---------- 1. ring and series ----------------------------------------------------------------------------
BAS = [(a, b) for b in range(3) for a in range(4)]          # x^a E^b
IDX = {m: i for i, m in enumerate(BAS)}
def mono_mul(a, b, c, d):
    out = {}
    def addm(i, j, cf):
        if i > 3: return
        if j <= 2:
            out[(i, j)] = out.get((i, j), 0) + cf; return
        addm(i + 1, j - 1, -2 * cf); addm(i + 2, j - 2, -cf)  # E^3 = -2xE^2 - x^2E  ((x+E)^2 E = 0)
    addm(a + c, b + d, 1)
    return out
MT = {(i, j): [(IDX[k], cf) for k, cf in mono_mul(*BAS[i], *BAS[j]).items()] for i in range(12) for j in range(12)}
def mul(u, v):
    w_ = [fmpq(0)] * 12
    for i in range(12):
        if u[i] == 0: continue
        for j in range(12):
            if v[j] == 0: continue
            for k, cf in MT[(i, j)]: w_[k] += cf * u[i] * v[j]
    return w_
def const(c): v = [fmpq(0)] * 12; v[0] = fmpq(c); return v
def lin(cx, cE, c0=0):
    v = const(c0); v[IDX[(1, 0)]] += cx; v[IDX[(0, 1)]] += cE; return v
def add(u, v): return [a + b for a, b in zip(u, v)]
def scal(c, u): return [c * a for a in u]
def inv(u):
    c = u[0]; n = scal(1 / c, add(u, const(-c))); out = const(1); p = const(1)
    for _ in range(6): p = mul(p, scal(-1, n)); out = add(out, p)
    return scal(1 / c, out)
X_ = lin(1, 0); E_ = lin(0, 1); H_ = lin(1, 1); L_ = lin(3, 2)
def series2(NT):
    """c_(d1,d2) of I = Q1^-x Q2^-H sum Q1^d1 Q2^d2 c_d, d1 + d2 <= NT."""
    C = {}; c0b = const(1)
    for b in range(NT + 1):
        if b > 0:
            c0b = mul(c0b, mul(add(L_, const(-(2 * b - 1))), add(L_, const(-2 * b))))
            c0b = mul(c0b, inv(mul(mul(add(H_, const(-b)), add(H_, const(-b))), add(E_, const(-b)))))
        c = c0b
        for a in range(0, NT + 1 - b):
            if a > 0:
                c = mul(c, mul(add(L_, const(-(2 * b + a))), add(E_, const(-(b - a + 1)))))
                xa = add(X_, const(-a)); c = mul(c, inv(mul(mul(xa, xa), mul(xa, xa))))
            C[(a, b)] = c
    return C
NT = 10
C2 = series2(NT)
def apply2(op, d):
    """coefficient of Q^d (after the factor Q1^-x Q2^-H) of op applied to I; op = {(i,j,a,b): fmpq}."""
    out = const(0)
    for (i, j, a, b), q in op.items():
        e = (d[0] - i, d[1] - j)
        if e not in C2: continue
        t1 = add(const(e[0]), scal(-1, X_)); t2 = add(const(e[1]), scal(-1, H_)); v = C2[e]
        for _ in range(a): v = mul(t1, v)
        for _ in range(b): v = mul(t2, v)
        out = add(out, scal(q, v))
    return out
Q1, Q2, T1, T2 = sp.symbols('Q1 Q2 T1 T2')
def opd(expr):
    P = sp.Poly(sp.expand(expr), Q1, Q2, T1, T2)
    return {m: fmpq(int(c.p), int(c.q)) for m, c in P.terms()}
R1 = (T1 + 2 * T2 + 1) * (T2 - T1); R2 = (T1 + 2 * T2 + 1) * (T1 + 2 * T2 + 2)
P1e = T1**4 - Q1 * R1; P2e = T2**2 * (T2 - T1) + Q2 * R2
degs = [(a, b) for a in range(NT + 1) for b in range(NT + 1 - a)]
ok = all(all(v == 0 for v in apply2(opd(P), d)) for P in (P1e, P2e) for d in degs)
say('1. P1, P2 annihilate the I-series up to total degree %d in (Q1,Q2):' % NT, ok)

# ansatz for n1: coefficients of degree <= 1 in Q, T-monomials of degree <= 3 among the standard ones
mons = [(a, b) for a in range(4) for b in range(3) if a + b <= 3]
unk = [(i, j, a, b) for (i, j) in [(0, 0), (1, 0), (0, 1)] for (a, b) in mons]
cols = [{d: mul(L_, apply2({u: fmpq(1)}, d)) for d in degs} for u in unk]
rows = [[cols[k][d][cmp] for k in range(len(unk))] for d in degs for cmp in range(12)]
A = fmpq_mat(len(rows), len(unk), [e for r in rows for e in r])
Rr, rk = A.rref()
say('   ansatz for n1 (%d unknowns): kernel dimension %d' % (len(unk), len(unk) - rk))
n1e = 3 * T1**3 - 6 * T1**2 * T2 + 4 * T1 * T2**2 + 3 * Q1 * (T1 - T2) + 8 * Q2 * T1 * (T1 + 2 * T2 + 1)
ok = all(all(v == 0 for v in mul(L_, apply2(opd(n1e), d))) for d in degs)
say('   n1 =', n1e, '; L.(n1 I) = 0 up to total degree %d:' % NT, ok)

# ---------- 2. normal forms in M --------------------------------------------------------------------------
STD = [(a, b) for b in range(3) for a in range(4)]
SI = {m: i for i, m in enumerate(STD)}
def T_to_op(expr):
    P = sp.Poly(sp.expand(expr), T1, T2)
    return {m: sp.expand(c.as_expr()) for m, c in P.terms()}
def left_mul_mono(a, b, op):
    """T1^a T2^b o op; T1^a T2^b Q1^i Q2^j = Q1^i Q2^j (T1+i)^a (T2+j)^b."""
    out = {}
    for (c, d), coef in op.items():
        for (i, j), q in sp.Poly(coef, Q1, Q2).terms():
            e = sp.expand(q * Q1**i * Q2**j * (T1 + i)**a * (T2 + j)**b * T1**c * T2**d)
            for m, cc in T_to_op(e).items(): out[m] = sp.expand(out.get(m, 0) + cc)
    return {m: c for m, c in out.items() if c != 0}
red4 = T_to_op(Q1 * R1)                       # T1^4 = Q1 R1           mod D P1
red3 = T_to_op(T1 * T2**2 - Q2 * R2)          # T2^3 = T1 T2^2 - Q2 R2  mod D P2
def nf(op):
    """normal form; the order (total degree, then T2-degree) decreases at each step, so this terminates."""
    op = {m: sp.expand(c) for m, c in op.items() if sp.expand(c) != 0}
    while True:
        big = [m for m in op if m[0] >= 4 or m[1] >= 3]
        if not big: return op
        m = max(big, key=lambda m: (m[0] + m[1], m[1])); c = op.pop(m); a, b = m
        rep = left_mul_mono(a, b - 3, red3) if b >= 3 else left_mul_mono(a - 4, b, red4)
        for mm, cc in rep.items(): op[mm] = sp.expand(op.get(mm, 0) + c * cc)
        op = {mm: cc for mm, cc in op.items() if cc != 0}
def tovec(op):
    v = [sp.Integer(0)] * 12
    for m, c in op.items(): v[SI[m]] += c
    return sp.Matrix(v)
A1 = sp.zeros(12, 12); A2 = sp.zeros(12, 12)
for (a, b) in STD:
    A1[:, SI[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    A2[:, SI[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))
def th1(v): return (v.applyfunc(lambda c: Q1 * sp.diff(c, Q1)) + A1 * v).applyfunc(sp.expand)
def th2(v): return (v.applyfunc(lambda c: Q2 * sp.diff(c, Q2)) + A2 * v).applyfunc(sp.expand)
integ = all((th1(th2(sp.eye(12)[:, j])) - th2(th1(sp.eye(12)[:, j]))).applyfunc(sp.expand) == sp.zeros(12, 1) for j in range(12))
say('2. M on the 12 standard monomials: connection matrices polynomial in Q of degree <=',
    max(sp.Poly(e, Q1, Q2).total_degree() for e in list(A1) + list(A2) if e != 0), '; integrable:', integ)

# ---------- 3. the rank-3 submodule N and the quotient M9 ----------------------------------------------
n1 = tovec(nf(T_to_op(n1e))); n2 = th1(n1); n3 = th1(n2)
comp = [(a, b) for b in range(3) for a in range(3)]
Bq = sp.Matrix.hstack(*[sp.eye(12)[:, SI[m]] for m in comp], n1, n2, n3)
say('3. det(T1^a T2^b (a,b <= 2), n1, T1 n1, T1^2 n1) =', sp.factor(Bq.det()))
Binv = Bq.inv().applyfunc(sp.cancel)
say('   inverse polynomial in Q:', all(sp.denom(sp.together(e)).is_number for e in Binv))
stab = all(all(sp.cancel(x) == 0 for x in (Binv * f(g))[:9]) for g in (n1, n2, n3) for f in (th1, th2))
say('   N = span(n1, T1 n1, T1^2 n1) stable under T1 and T2:', stab,
    '; T2 n1 in N:', all(sp.cancel(x) == 0 for x in (Binv * th2(n1))[:9]))
x, E = sp.symbols('x E')
def symb(vecexpr):   # an operator sum c_ab(Q) T1^a T2^b -> its value at Q = 0, T1 = -x, T2 = -H
    return sp.expand(vecexpr.subs({Q1: 0, Q2: 0}).subs({T1: -x, T2: -(x + E)}, simultaneous=True))
syms = [symb(n1e), symb(T1 * n1e), symb(T1**2 * n1e)]
G = sp.groebner([x**4, (x + E)**2 * E], E, x, order='grevlex')
hb = [x**a * E**b for b in range(3) for a in range(4)]
def coords(f):
    r = sp.Poly(G.reduce(sp.expand(f))[1], x, E); return [r.coeff_monomial(m) for m in hb]
annL = sp.Matrix([coords((3 * x + 2 * E) * m) for m in hb]).T.nullspace()
Smat = sp.Matrix([coords(f) for f in syms]).T
say('   symbols at Q = 0:', [sp.factor(G.reduce(f)[1]) for f in syms])
say('   they span Ann(L) (dim %d):' % len(annL), Smat.rank() == 3 and sp.Matrix.hstack(Smat, *annL).rank() == 3)
cols9 = [SI[m] for m in comp]
B1 = (Binv[:9, :] * A1)[:, cols9].applyfunc(sp.expand); B2 = (Binv[:9, :] * A2)[:, cols9].applyfunc(sp.expand)
def U1(v): return (v.applyfunc(lambda c: Q1 * sp.diff(c, Q1)) + B1 * v).applyfunc(sp.expand)
def U2(v): return (v.applyfunc(lambda c: Q2 * sp.diff(c, Q2)) + B2 * v).applyfunc(sp.expand)
say('   M9 connection polynomial in Q and integrable:',
    all((U1(U2(sp.eye(9)[:, j])) - U2(U1(sp.eye(9)[:, j]))).applyfunc(sp.expand) == sp.zeros(9, 1) for j in range(9)))

# ---------- 4. Euler line, cyclic vector, L9 ------------------------------------------------------------
w, s = sp.symbols('w s')
Bw = (2 * B1 + B2).subs({Q1: w**2, Q2: s * w}).applyfunc(sp.expand)
vs = [sp.eye(9)[:, 0]]
for k in range(9):
    v = vs[-1]; vs.append((v.applyfunc(lambda c: w * sp.diff(c, w)) + Bw * v).applyfunc(sp.expand))
K = sp.QQ[w, s]; F = K.get_field()
Wm = DomainMatrix([[K.from_sympy(vs[k][i]) for k in range(9)] for i in range(9)], (9, 9), K)
detW = sp.expand(K.to_sympy(Wm.det()))
cW = sp.Poly(detW, w).all_coeffs()
say('4. cyclic determinant det(1, th_w 1, ..., th_w^8 1) in M9: w-degree', sp.degree(detW, w),
    ', lowest w-degree', min(m[0] for m in sp.Poly(detW, w).monoms()),
    '; gcd of its w-coefficients:', sp.factor(sp.gcd_list([c for c in cW if c != 0])))
say('   coefficient of w^18:', sp.factor(sp.Poly(detW, w).coeff_monomial(w**18)), ' of w^5:', sp.factor(sp.Poly(detW, w).coeff_monomial(w**5)))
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
say('   L9 = sum_k p_k(w,s) theta_w^k, p_k in Z[s][w] (primitive); Newton points (k, deg_w p_k):', [(k, deg[k]) for k in range(10)])
with open(os.path.join(OUT, 'L9_line.txt'), 'w') as fh:
    fh.write('# L9 = sum_k p_k(w,s) theta_w^k annihilates the nine ambient charges of Bl_l X along Q1 = w^2, Q2 = s w\n')
    for k in range(10): fh.write('p_%d = %s\n' % (k, sp.factor(p[k])))
# check on the w-series at three values of s: L . (L9 I) = 0
def series_w(sv, NMAX):
    B = [const(0) for _ in range(NMAX + 1)]
    for (a, b), cvec in series2(NMAX).items():
        if 2 * a + b <= NMAX: B[2 * a + b] = add(B[2 * a + b], scal(sv**b, cvec))
    return B
C_ = lin(3, 1)   # 2x + H = c1
NW = 60
for sv in (fmpq(1, 10), fmpq(1, 3), fmpq(2)):
    B = series_w(sv, NW); bad = 0
    pk = {k: sp.Poly(p[k].subs(s, sp.Rational(int(sv.p), int(sv.q))), w) for k in p}
    for m in range(NW + 1):
        acc = const(0)
        for k in range(10):
            for (d,), cf in pk[k].terms():
                if m - d < 0: continue
                v = B[m - d]
                for _ in range(k): v = mul(add(const(m - d), scal(-1, C_)), v)
                acc = add(acc, scal(fmpq(int(cf.p), int(cf.q)), v))
        if any(cc != 0 for cc in mul(L_, acc)): bad += 1
    say('   s = %s: L.(L9 I) = 0 up to w^%d:' % (sv, NW), bad == 0)
fit = os.path.join(OUT, 'bll_qde_fit_1_10.txt')
if os.path.exists(fit):
    fp = {}
    for line in open(fit):
        line = line.strip()
        if line.startswith('p_') and '=' in line:
            k = int(line[2]); fp[k] = sp.sympify(line.split('=', 1)[1], locals={'w': w})
    ratios = {sp.factor(sp.cancel(p[k].subs(s, sp.Rational(1, 10)) / fp[k])) for k in fp}
    say('   comparison with the operator fitted at s = 1/10 (ratios p_k / p_k^fit):', ratios)

# ---------- 5. formal structure at w = infinity, uniformly in s -----------------------------------------
c, nu, a, lam = sp.symbols('c nu a lam')
lead = {k: sp.factor(sp.Poly(p[k], w).LC()) for k in p}
say('5. leading coefficients (vertices k = 0, 2, 9; the others lie on the edges):')
for k in range(10): say('   k = %d:' % k, lead[k])
P7 = (lam**7 - 16 * s * lam**6 + (96 * s**2 + 8) * lam**5 - (256 * s**3 + 933 * s) * lam**4
      + (256 * s**4 - 4696 * s**2 + 16) * lam**3 + (432 * s**3 - 6264 * s) * lam**2 - 972 * s**2 * lam + 729 * s**3 - 11664 * s)
on1 = all(k + deg[k] == 22 for k in range(2, 10)) and all(k + deg[k] < 22 for k in range(2))
on0 = all(deg[k] == 20 for k in range(3)) and all(deg[k] < 20 for k in range(3, 10))
say('   slope-1 edge k = 2..9 (k + deg = 22) and slope-0 edge k = 0..2 (deg = 20), others strictly below:', on1 and on0)
ch1 = sum(lead[k] * c**k for k in range(2, 10))
say('   slope-1 edge polynomial / (c^2 P_s(-c)) =', sp.factor(sp.cancel(ch1 / (c**2 * P7.subs(lam, -c)))))
chi = sp.factor(sum(lead[k] * (-a)**k for k in range(3)))
say('   slope-0 indicial polynomial (f = w^-a = z^a):', chi)
chi1 = sum(sp.Poly(p[k], w).coeff_monomial(w**19) * (-a)**k for k in range(4))
say('   resonance a = 1 -> a + 1 = 2: next-order obstruction chi1(1) =', sp.factor(chi1.subs(a, 1)), '(no log term)')
gg = sp.Integer(1); acc = 0
for k in range(10):
    acc += p[k] * gg; gg = sp.expand((c * w + nu) * gg + w * sp.diff(gg, w))
Pw = sp.Poly(sp.expand(acc), w)
nxt = sp.expand(Pw.coeff_monomial(w**21))
P7m = sp.expand(P7.subs(lam, -c))
rem = sp.factor(sp.rem(sp.Poly(nxt, c), sp.Poly(P7m, c)).as_expr())
say('   f = e^(c w) w^nu: order w^22 is the edge polynomial; order w^21 modulo P_s(-c):', rem)
sx = [f for f, m in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu)][0]
say('   Res_c(P_s(-c), sextic) =', sp.factor(sp.resultant(sp.Poly(P7m, c), sp.Poly(sx, c))))
say('   disc_lambda P_s =', sp.factor(sp.discriminant(P7, lam)), ';  P_s(0) =', sp.factor(P7.subs(lam, 0)))
q4 = 32768 * s**4 - 256965 * s**2 - 256; q6 = 131072 * s**6 - 4679563 * s**4 + 43744384 * s**2 + 4096
say('   exceptional set Sigma: s (s^2 - 16) q4(s) q6(s) = 0; its points:')
for f in (q4, q6):
    for r in sp.Poly(f, s).nroots(n=8): say('     ', r)
say('   => for s outside Sigma: nu = -2 at each of the seven simple nonzero roots u of P_s; formal solutions',
    'e^{-u/z} z^2 (1 + O(z)) and z (1 + O(z)), z^2 (1 + O(z)) without logarithms.')

# ---------- 6. theta_s on the zero block: homogeneity of the zero-sector form ------------------------
B2w = B2.subs({Q1: w**2, Q2: s * w}).applyfunc(sp.expand)
bS = DomainMatrix([[F.from_sympy(B2w[i, 0])] for i in range(9)], (9, 1), F)
solS = WF.lu_solve(bS)
rk = [sp.cancel(F.to_sympy(solS[i, 0].element)) for i in range(9)]
lims = []
for k in range(9):
    nk, dk = sp.fraction(sp.together(rk[k]))
    assert sp.degree(nk, w) <= sp.degree(dk, w)
    lims.append(sp.factor(sp.Poly(nk, w).LC() / sp.Poly(dk, w).LC()) if sp.degree(nk, w) == sp.degree(dk, w) else sp.Integer(0))
say('6. theta_s [1] = sum_k r_k(w,s) theta_w^k [1] in M9 on the Euler line (theta_s = s d/ds at fixed w):')
say('   w-degrees (num, den):', [(sp.degree(sp.fraction(sp.together(x))[0], w), sp.degree(sp.fraction(sp.together(x))[1], w)) for x in rk])
say('   r_k(w = infinity) =', lims)
say('   on a zero-block expansion f ~ a1 w^-1 + a2 w^-2 + ...: s da1/ds = (sum_k r_k(oo) (-1)^k) a1 =',
    sp.factor(sum(lims[k] * (-1)**k for k in range(9))), '* a1;  the a2-coefficient of s da2/ds:',
    sp.factor(sum(lims[k] * (-2)**k for k in range(9))))
denS = sp.factor(sp.lcm([sp.fraction(sp.together(x))[1] for x in rk]))
say('   common denominator of the r_k (its zeros in s at w = infinity: those of the leading coefficient):',
    sp.factor(sp.Poly(denS, w).LC()))

# ---------- 7. cyclicity of 1 for c1* on the ambient quantum ring, uniformly in s ----------------------
import itertools
xb, Eb = sp.symbols('xb Eb')
Gb = sp.groebner([xb**4 - Eb * (3 * xb + 2 * Eb), (xb + Eb)**2 * Eb - s * (3 * xb + 2 * Eb)**2], Eb, xb, order='grevlex')
hbb = [xb**a_ * Eb**b_ for b_ in range(3) for a_ in range(4)]
def cb(f_):
    r_ = sp.Poly(Gb.reduce(sp.expand(f_))[1], xb, Eb); return [r_.coeff_monomial(m) for m in hbb]
kv = []; v_ = 3 * xb + 2 * Eb
for k in range(9):
    kv.append(cb(v_)); v_ = sp.expand(Gb.reduce(sp.expand((3 * xb + Eb) * v_))[1])
Ks = sp.QQ[s]
KM = DomainMatrix([[Ks.from_sympy(kv[j][i]) for j in range(9)] for i in range(12)], (12, 9), Ks)
gK = Ks.zero
for cmb in itertools.combinations(range(12), 9):
    d_ = KM.extract(list(cmb), list(range(9))).det()
    if d_: gK = Ks.gcd(gK, d_)
say('7. Batyrev ring R_s = Q[s][x,E]/(x^4 - E L, H^2 E - s L^2) (basis x^a E^b, a <= 3, b <= 2); the Krylov vectors',
    'L, C L, ..., C^8 L (C = 3x + E) of the ambient quantum ring L R_s: gcd of the 9 x 9 minors =', sp.factor(Ks.to_sympy(gK)))
say('   => 1 is a cyclic vector of c1* on H_amb for every s outside Sigma (also at s = 0).')

with open(os.path.join(OUT, 'bll_h0.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
