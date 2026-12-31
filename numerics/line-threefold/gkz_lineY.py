# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, the authors.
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
"""Exact GKZ / D-module elimination for Bl_l Y (Y a smooth cubic threefold, l a line): the ambient quantum D-module in
the toric coordinates (Q1, Q2) = (Q^e, Q^l'), its rank-6 quantum Lefschetz quotient M6, the order-6 operator L6
along the Euler line Q1 = w, Q2 = s w (q = 1, w = 1/z), with coefficients in Z[s][w], and its formal structure at
w = infinity, uniformly in s.

Steps (each printed with its result):
 1. the GKZ operators P1 = T1^3 + Q1 (T1 + 2T2 + 1)(T2 - T1), P2 = T2^2 (T2 - T1) + Q2 (T1 + 2T2 + 1)(T1 + 2T2 + 2)
    annihilate the I-series (exact, up to total degree NT); the opposite sign in P1 fails.
 2. M = D/(D P1 + D P2) over Q(Q1,Q2): normal forms on the 9 standard monomials T1^a T2^b (a, b <= 2).
 3. n1 = 3T1^2 - 6T1 T2 + 4T2^2 - 3Q1 (T1 - T2) + 8Q2 (T1 + 2T2 + 1) (the unique operator of T-degree <= 2 with
    coefficients of degree <= 1 in Q killing L.I); N = span(n1, T1 n1, T1^2 n1) is stable, its symbols at Q = 0
    span Ann(L), and a complement of 6 monomials has constant determinant. M6 = M/N.
 4. Euler line, cyclic vector [1], L6 = sum_k p_k(w,s) theta_w^k, check on the w-series at three values of s.
 5. Newton polygon at w = infinity: slope-1 edge polynomial (= unit(s) c^2 P_s(-c)), slope-0 indicial polynomial,
    log obstruction, next-order exponent nu, exceptional set Sigma.
 6. theta_s [1] = sum_k r_k theta_w^k [1]; r_k(w = infinity): homogeneity of the zero block.
 7. cyclicity of 1 for C = 2x + E on L.R_s (Krylov minors over Q[s]).
Writes output/gkz_lineY.txt and output/L6_lineY.txt.  Run: python -I gkz_lineY.py (about a minute)."""
import os
import sys
import itertools
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from flint import fmpq, fmpq_mat
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringY import N as NB, const, lin, add, scal, mul, X_, E_, H_, L_, C1_, series2

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


NT = 9
C2 = series2(NT)


def apply2(op, d):
    out = const(0)
    for (i, j, a, b), q in op.items():
        e = (d[0] - i, d[1] - j)
        if e not in C2:
            continue
        t1 = add(const(e[0]), scal(-1, X_))
        t2 = add(const(e[1]), scal(-1, H_))
        v = C2[e]
        for _ in range(a):
            v = mul(t1, v)
        for _ in range(b):
            v = mul(t2, v)
        out = add(out, scal(q, v))
    return out


Q1, Q2, T1, T2 = sp.symbols('Q1 Q2 T1 T2')


def opd(expr):
    P = sp.Poly(sp.expand(expr), Q1, Q2, T1, T2)
    return {m: fmpq(int(c.p), int(c.q)) for m, c in P.terms()}


R1 = (T1 + 2 * T2 + 1) * (T2 - T1)
R2 = (T1 + 2 * T2 + 1) * (T1 + 2 * T2 + 2)
P1e = T1**3 + Q1 * R1
P2e = T2**2 * (T2 - T1) + Q2 * R2
degs = [(a, b) for a in range(NT + 1) for b in range(NT + 1 - a)]
ok = all(all(v == 0 for v in apply2(opd(P), d)) for P in (P1e, P2e) for d in degs)
bad = all(all(v == 0 for v in apply2(opd(T1**3 - Q1 * R1), d)) for d in degs)
say('1. P1, P2 annihilate the I-series up to total degree %d:' % NT, ok, '; with the opposite sign in P1:', bad)

mons = [(a, b) for a in range(3) for b in range(3) if a + b <= 2]
unk = [(i, j, a, b) for (i, j) in [(0, 0), (1, 0), (0, 1)] for (a, b) in mons]
cols = [{d: mul(L_, apply2({u: fmpq(1)}, d)) for d in degs} for u in unk]
rows = [[cols[k][d][cmp] for k in range(len(unk))] for d in degs for cmp in range(NB)]
A = fmpq_mat(len(rows), len(unk), [e for r in rows for e in r])
Rr, rk = A.rref()
say('   ansatz for n1 (%d unknowns: T-degree <= 2, Q-degree <= 1): kernel dimension %d' % (len(unk), len(unk) - rk))
n1e = 3 * T1**2 - 6 * T1 * T2 + 4 * T2**2 - 3 * Q1 * (T1 - T2) + 8 * Q2 * (T1 + 2 * T2 + 1)
ok = all(all(v == 0 for v in mul(L_, apply2(opd(n1e), d))) for d in degs)
say('   n1 =', n1e, '; L.(n1 I) = 0 up to total degree %d:' % NT, ok)

# ---------- 2. normal forms in M --------------------------------------------------------------------------
STD = [(a, b) for b in range(3) for a in range(3)]
SI = {m: i for i, m in enumerate(STD)}


def T_to_op(expr):
    P = sp.Poly(sp.expand(expr), T1, T2)
    return {m: sp.expand(c.as_expr()) for m, c in P.terms()}


def left_mul_mono(a, b, op):
    out = {}
    for (c, d), coef in op.items():
        for (i, j), q in sp.Poly(coef, Q1, Q2).terms():
            e = sp.expand(q * Q1**i * Q2**j * (T1 + i)**a * (T2 + j)**b * T1**c * T2**d)
            for m, cc in T_to_op(e).items():
                out[m] = sp.expand(out.get(m, 0) + cc)
    return {m: c for m, c in out.items() if c != 0}


red3a = T_to_op(-Q1 * R1)                      # T1^3 = -Q1 R1            mod D P1
red3b = T_to_op(T1 * T2**2 - Q2 * R2)          # T2^3 = T1 T2^2 - Q2 R2    mod D P2


def nf(op):
    op = {m: sp.expand(c) for m, c in op.items() if sp.expand(c) != 0}
    while True:
        big = [m for m in op if m[0] >= 3 or m[1] >= 3]
        if not big:
            return op
        m = max(big, key=lambda m: (m[0] + m[1], m[1]))
        c = op.pop(m)
        a, b = m
        rep = left_mul_mono(a, b - 3, red3b) if b >= 3 else left_mul_mono(a - 3, b, red3a)
        for mm, cc in rep.items():
            op[mm] = sp.expand(op.get(mm, 0) + c * cc)
        op = {mm: cc for mm, cc in op.items() if cc != 0}


def tovec(op):
    v = [sp.Integer(0)] * 9
    for m, c in op.items():
        v[SI[m]] += c
    return sp.Matrix(v)


A1 = sp.zeros(9, 9)
A2 = sp.zeros(9, 9)
for (a, b) in STD:
    A1[:, SI[(a, b)]] = tovec(nf({(a + 1, b): sp.Integer(1)}))
    A2[:, SI[(a, b)]] = tovec(nf({(a, b + 1): sp.Integer(1)}))


def th1(v):
    return (v.applyfunc(lambda c: Q1 * sp.diff(c, Q1)) + A1 * v).applyfunc(sp.expand)


def th2(v):
    return (v.applyfunc(lambda c: Q2 * sp.diff(c, Q2)) + A2 * v).applyfunc(sp.expand)


integ = all((th1(th2(sp.eye(9)[:, j])) - th2(th1(sp.eye(9)[:, j]))).applyfunc(sp.expand) == sp.zeros(9, 1) for j in range(9))
say('2. M on the 9 standard monomials: connection matrices polynomial in Q of degree <=',
    max(sp.Poly(e, Q1, Q2).total_degree() for e in list(A1) + list(A2) if e != 0), '; integrable:', integ)

# ---------- 3. the rank-3 submodule N and the quotient M6 ----------------------------------------------
n1 = tovec(nf(T_to_op(n1e)))
n2 = th1(n1)
n3 = th1(n2)
comp = None
for cand in itertools.combinations(STD, 6):
    Bq = sp.Matrix.hstack(*[sp.eye(9)[:, SI[m]] for m in cand], n1, n2, n3)
    dB = sp.factor(Bq.det())
    if dB != 0 and dB.is_number:
        comp = list(cand)
        break
say('3. complement monomials', comp, '; det(complement, n1, T1 n1, T1^2 n1) =', dB)
Binv = Bq.inv().applyfunc(sp.cancel)
say('   inverse polynomial in Q:', all(sp.denom(sp.together(e)).is_number for e in Binv))
stab = all(all(sp.cancel(x) == 0 for x in (Binv * f(g))[:6]) for g in (n1, n2, n3) for f in (th1, th2))
say('   N = span(n1, T1 n1, T1^2 n1) stable under T1 and T2:', stab)
x, E = sp.symbols('x E')


def symb(e):
    return sp.expand(e.subs({Q1: 0, Q2: 0}).subs({T1: -x, T2: -(x + E)}, simultaneous=True))


syms = [symb(n1e), symb(T1 * n1e), symb(T1**2 * n1e)]
G = sp.groebner([x**3, (x + E)**2 * E], E, x, order='grevlex')
hb = [x**a * E**b for b in range(3) for a in range(3)]


def coords(f):
    r = sp.Poly(G.reduce(sp.expand(f))[1], x, E)
    return [r.coeff_monomial(m) for m in hb]


annL = sp.Matrix([coords((3 * x + 2 * E) * m) for m in hb]).T.nullspace()
Smat = sp.Matrix([coords(f) for f in syms]).T
say('   symbols at Q = 0:', [sp.factor(G.reduce(f)[1]) for f in syms])
say('   they span Ann(L) (dim %d):' % len(annL), Smat.rank() == 3 and sp.Matrix.hstack(Smat, *annL).rank() == 3)
cols6 = [SI[m] for m in comp]
B1 = (Binv[:6, :] * A1)[:, cols6].applyfunc(sp.expand)
B2 = (Binv[:6, :] * A2)[:, cols6].applyfunc(sp.expand)


def U1(v):
    return (v.applyfunc(lambda c: Q1 * sp.diff(c, Q1)) + B1 * v).applyfunc(sp.expand)


def U2(v):
    return (v.applyfunc(lambda c: Q2 * sp.diff(c, Q2)) + B2 * v).applyfunc(sp.expand)


say('   M6 connection polynomial in Q and integrable:',
    all((U1(U2(sp.eye(6)[:, j])) - U2(U1(sp.eye(6)[:, j]))).applyfunc(sp.expand) == sp.zeros(6, 1) for j in range(6)))
assert comp[0] == (0, 0)

# ---------- 4. Euler line, cyclic vector, L6 ------------------------------------------------------------
w, s = sp.symbols('w s')
Bw = (B1 + B2).subs({Q1: w, Q2: s * w}).applyfunc(sp.expand)
vs = [sp.eye(6)[:, 0]]
for k in range(6):
    v = vs[-1]
    vs.append((v.applyfunc(lambda c: w * sp.diff(c, w)) + Bw * v).applyfunc(sp.expand))
K = sp.QQ[w, s]
F = K.get_field()
Wm = DomainMatrix([[K.from_sympy(vs[k][i]) for k in range(6)] for i in range(6)], (6, 6), K)
detW = sp.expand(K.to_sympy(Wm.det()))
say('4. cyclic determinant det(1, th_w 1, ..., th_w^5 1) in M6:', sp.factor(detW))
WF = DomainMatrix([[F.from_sympy(vs[k][i]) for k in range(6)] for i in range(6)], (6, 6), F)
bF = DomainMatrix([[F.from_sympy(vs[6][i])] for i in range(6)], (6, 1), F)
sol = WF.lu_solve(bF)
cs = [F.to_sympy(sol[i, 0].element) for i in range(6)]
den = sp.lcm([sp.denom(sp.together(e)) for e in cs])
p = {6: sp.expand(den)}
for k in range(6):
    p[k] = sp.expand(sp.cancel(-cs[k] * den))
g = sp.gcd_list([p[k] for k in p])
p = {k: sp.expand(sp.cancel(p[k] / g)) for k in p}
cont = sp.gcd_list([c for k in p for c in sp.Poly(p[k], w, s).coeffs()])
p = {k: sp.expand(p[k] / cont) for k in p}
deg = {k: sp.degree(p[k], w) for k in p}
say('   L6 = sum_k p_k(w,s) theta_w^k, p_k in Z[s][w]; Newton points (k, deg_w p_k):', [(k, deg[k]) for k in range(7)])
with open(os.path.join(OUT, 'L6_lineY.txt'), 'w') as fh:
    fh.write('# L6 = sum_k p_k(w,s) theta_w^k annihilates the six ambient charges of Bl_l Y along Q1 = w, Q2 = s w\n')
    for k in range(7):
        fh.write('p_%d = %s\n' % (k, sp.factor(p[k])))


def series_w(sv, NMAX):
    B = [const(0) for _ in range(NMAX + 1)]
    for (a, b), cvec in series2(NMAX).items():
        if a + b <= NMAX:
            B[a + b] = add(B[a + b], scal(sv**b, cvec))
    return B


NW = 40
for sv in (fmpq(1, 10), fmpq(1, 3), fmpq(2)):
    B = series_w(sv, NW)
    nbad = 0
    pk = {k: sp.Poly(p[k].subs(s, sp.Rational(int(sv.p), int(sv.q))), w) for k in p}
    for m in range(NW + 1):
        acc = const(0)
        for k in range(7):
            for (d,), cf in pk[k].terms():
                if m - d < 0:
                    continue
                v = B[m - d]
                for _ in range(k):
                    v = mul(add(const(m - d), scal(-1, C1_)), v)
                acc = add(acc, scal(fmpq(int(cf.p), int(cf.q)), v))
        if any(cc != 0 for cc in mul(L_, acc)):
            nbad += 1
    say('   s = %s: L.(L6 I) = 0 up to w^%d:' % (sv, NW), nbad == 0)

# ---------- 5. formal structure at w = infinity ----------------------------------------------------------
c, nu, a, lam = sp.symbols('c nu a lam')
lead = {k: sp.factor(sp.Poly(p[k], w).LC()) for k in p}
say('5. leading coefficients in w:')
for k in range(7):
    say('   k = %d: deg %d, LC =' % (k, deg[k]), lead[k])
PY = (lam**4 + (2 - 12 * s) * lam**3 + (48 * s**2 - 142 * s + 1) * lam**2 - 2 * s * (32 * s**2 + 164 * s + 117) * lam
      - 27 * s * (s + 4))
D0 = max(deg[k] for k in range(7))
top1 = max(k + deg[k] for k in range(7))
edge1 = [k for k in range(7) if k + deg[k] == top1]
edge0 = [k for k in range(7) if deg[k] == D0]
say('   max deg =', D0, 'attained at k =', edge0, '; max k + deg =', top1, 'attained at k =', edge1)
ch1 = sum(lead[k] * c**k for k in edge1)
say('   slope-1 edge polynomial / (c^2 P_s(-c)) =', sp.factor(sp.cancel(ch1 / (c**2 * PY.subs(lam, -c)))))
chi = sp.factor(sum(lead[k] * (-a)**k for k in edge0))
say('   slope-0 indicial polynomial (f = w^-a = z^a):', chi)
roots_a = sp.solve(chi, a)
say('   indicial roots:', roots_a)
chi1 = sum(sp.Poly(p[k], w).coeff_monomial(w**(D0 - 1)) * (-a)**k for k in range(7))
for r in roots_a:
    for r2 in roots_a:
        if r2 != r and (r2 - r).is_integer and r2 - r > 0:
            say('   resonance a = %s -> %s: next-order obstruction chi1(%s) =' % (r, r2, r), sp.factor(chi1.subs(a, r)))
gg = sp.Integer(1)
acc = 0
for k in range(7):
    acc += p[k] * gg
    gg = sp.expand((c * w + nu) * gg + w * sp.diff(gg, w))
Pw = sp.Poly(sp.expand(acc), w)
nxt = sp.expand(Pw.coeff_monomial(w**(top1 - 1)))
PYm = sp.expand(PY.subs(lam, -c))
rem = sp.factor(sp.rem(sp.Poly(nxt, c), sp.Poly(PYm, c)).as_expr())
say('   f = e^(c w) w^nu: order w^%d is the edge polynomial; order w^%d modulo P_s(-c):' % (top1, top1 - 1), rem)
say('   disc_lambda P_s =', sp.factor(sp.discriminant(PY, lam)), ';  P_s(0) =', sp.factor(PY.subs(lam, 0)))
say('   leading coefficient of p_6 in w, factored:', lead[6])

# ---------- 6. theta_s on the zero block -------------------------------------------------------------------
B2w = B2.subs({Q1: w, Q2: s * w}).applyfunc(sp.expand)
bS = DomainMatrix([[F.from_sympy(B2w[i, 0])] for i in range(6)], (6, 1), F)
solS = WF.lu_solve(bS)
rk_ = [sp.cancel(F.to_sympy(solS[i, 0].element)) for i in range(6)]
lims = []
for k in range(6):
    nk, dk = sp.fraction(sp.together(rk_[k]))
    assert sp.degree(nk, w) <= sp.degree(dk, w)
    lims.append(sp.factor(sp.Poly(nk, w).LC() / sp.Poly(dk, w).LC()) if sp.degree(nk, w) == sp.degree(dk, w) else sp.Integer(0))
say('6. theta_s [1] = sum_k r_k(w,s) theta_w^k [1] in M6 on the Euler line (theta_s = s d/ds at fixed w):')
say('   r_k(w = infinity) =', lims)
for r in roots_a:
    say('   on a zero-block term a_r w^-%s: s da/ds = (sum_k r_k(oo) (-%s)^k) a =' % (r, r),
        sp.factor(sum(lims[k] * (-r)**k for k in range(6))), '* a')
denS = sp.factor(sp.lcm([sp.fraction(sp.together(x_))[1] for x_ in rk_]))
say('   common denominator of the r_k, leading coefficient in w:', sp.factor(sp.Poly(denS, w).LC()))

# ---------- 7. cyclicity of 1 for c1* on the ambient quantum ring ------------------------------------------
xb, Eb = sp.symbols('xb Eb')
Gb = sp.groebner([xb**3 - Eb * (3 * xb + 2 * Eb), (xb + Eb)**2 * Eb - s * (3 * xb + 2 * Eb)**2], Eb, xb, order='grevlex')
mon9 = sorted(set(sp.Poly(Gb.reduce(xb**a_ * Eb**b_)[1], xb, Eb).monoms()[0] for a_ in range(3) for b_ in range(3)))
hbb = [xb**a_ * Eb**b_ for b_ in range(4) for a_ in range(4)]


def cb(f_):
    r_ = sp.Poly(Gb.reduce(sp.expand(f_))[1], xb, Eb)
    return [r_.coeff_monomial(m) for m in hbb]


kv = []
v_ = 3 * xb + 2 * Eb
for k in range(6):
    kv.append(cb(v_))
    v_ = sp.expand(Gb.reduce(sp.expand((2 * xb + Eb) * v_))[1])
nz = [i for i in range(len(hbb)) if any(kv[j][i] != 0 for j in range(6))]
Ks = sp.QQ[s]
KM = DomainMatrix([[Ks.from_sympy(kv[j][i]) for j in range(6)] for i in nz], (len(nz), 6), Ks)
gK = Ks.zero
for cmb in itertools.combinations(range(len(nz)), 6):
    d_ = KM.extract(list(cmb), list(range(6))).det()
    if d_:
        gK = Ks.gcd(gK, d_)
say('7. Batyrev ring R_s = Q[s][x,E]/(x^3 - E L, H^2 E - s L^2); Krylov vectors L, C L, ..., C^5 L (C = 2x + E) of',
    'L R_s: gcd of the 6 x 6 minors =', sp.factor(Ks.to_sympy(gK)))
with open(os.path.join(OUT, 'gkz_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')

# ---------- 8. the next-order exponent nu = -3/2 at every simple nonzero root ----------------------------
cub = [f for f, m in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu)][0]
rc = sp.factor(sp.resultant(sp.Poly(PYm, c), sp.Poly(cub, c)))
say('8. Res_c(P_s(-c), cubic factor of the order-w^9 term) =', rc)
for f_, m_ in sp.factor_list(rc)[1]:
    if sp.degree(f_, s) > 0:
        say('   zeros of', f_, ':', [sp.N(r_, 8) for r_ in sp.Poly(f_, s).nroots(n=8)])
with open(os.path.join(OUT, 'gkz_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
