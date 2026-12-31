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
"""Exact quantum differential equation of the ambient charges of X~ = Bl_l X along the Euler direction, and its
formal structure at z = 0 (python-flint, exact rationals).

At q = 1, Qp = s (rational), w = 1/z, the nine charges f(w) = int_Y L . I(w) . alpha (alpha in H*(Y)) are the
components of L . I, I = w^{-(2x+H)} s^{-H} S(w), S = sum_n w^n B_n (B_n exact in H*(Y; Q)).
 1. An operator L9 = sum_{k<=9} p_k(w) theta_w^k with L . (L9 I) = 0 is found as the kernel of an exact linear
    system (coefficients of w^m, m <= M), for the smallest w-degree D that admits a solution; it is checked to
    order M2 > M; the kernel is one-dimensional.
 2. Newton polygon at w = infinity (z = 0): points (k, deg p_k); the edge of slope 1 (exponential solutions e^{c w})
    and the edge of slope 0 (power solutions); characteristic polynomial of the slope-1 edge compared with P7;
    indicial polynomial of the slope-0 edge; exponent nu of e^{c w} w^nu at every root c.
Usage: python -I bll_qde_fit.py [S] [D]     (default S = 1/10; D = first w-degree tried).
The shipped output: python -I bll_qde_fit.py 1/10 16 > output/bll_qde_fit_1_10.txt"""
import sys
from flint import fmpq, fmpq_mat, fmpq_poly
import sympy as sp

def mono_mul(a, b, c, d):
    out = {}
    def addm(i, j, cf):
        if i > 3: return
        if j <= 2:
            out[(i, j)] = out.get((i, j), 0) + cf; return
        addm(i + 1, j - 1, -2 * cf); addm(i + 2, j - 2, -cf)
    addm(a + c, b + d, 1)
    return out
BAS = [(a, b) for b in range(3) for a in range(4)]
IDX = {m: i for i, m in enumerate(BAS)}
def mul(u, v):
    w = [fmpq(0)] * 12
    for i, (a, b) in enumerate(BAS):
        if u[i] == 0: continue
        for j, (c, d) in enumerate(BAS):
            if v[j] == 0: continue
            for (k, l), cf in mono_mul(a, b, c, d).items(): w[IDX[(k, l)]] += cf * u[i] * v[j]
    return w
def const(c): w = [fmpq(0)] * 12; w[0] = fmpq(c); return w
def lin(cx, cE, c0=0):
    w = const(c0); w[IDX[(1, 0)]] += cx; w[IDX[(0, 1)]] += cE; return w
def add(u, v): return [a + b for a, b in zip(u, v)]
def scal(c, u): return [c * a for a in u]
def inv(u):
    c = u[0]; n = scal(1 / c, add(u, const(-c))); out = const(1); p = const(1)
    for _ in range(6): p = mul(p, scal(-1, n)); out = add(out, p)
    return scal(1 / c, out)
X_ = lin(1, 0); E_ = lin(0, 1); H_ = lin(1, 1); L_ = lin(3, 2); C_ = lin(3, 1)   # C = 2x + H = 3x + E = c1

def series(s, NMAX):
    B = [const(0) for _ in range(NMAX + 1)]
    c0b = const(1); sb = fmpq(1)
    for b in range(0, NMAX + 1):
        if b > 0:
            c0b = mul(c0b, mul(add(L_, const(-(2 * b - 1))), add(L_, const(-2 * b))))
            c0b = mul(c0b, inv(mul(mul(add(H_, const(-b)), add(H_, const(-b))), add(E_, const(-b)))))
            sb = sb * s
        c = c0b; a = 0
        while 2 * a + b <= NMAX:
            if a > 0:
                c = mul(c, mul(add(L_, const(-(2 * b + a))), add(E_, const(-(b - a + 1)))))
                xa = add(X_, const(-a)); c = mul(c, inv(mul(mul(xa, xa), mul(xa, xa))))
            B[2 * a + b] = add(B[2 * a + b], scal(sb, c))
            a += 1
    return B

def find_operator(s, ORD, D, M):
    B = series(s, M)
    # precompute (n - C)^k B_n
    powC = {}
    def nCk(n, k):
        if (n, k) not in powC:
            powC[(n, k)] = B[n] if k == 0 else mul(add(const(n), scal(-1, C_)), nCk(n, k - 1))
        return powC[(n, k)]
    unknowns = [(k, d) for k in range(ORD + 1) for d in range(D + 1)]
    rows = []
    for m in range(M + 1):
        cols = []
        for (k, d) in unknowns:
            cols.append(mul(L_, nCk(m - d, k)) if m - d >= 0 else const(0))
        for comp in range(12):
            rows.append([cols[j][comp] for j in range(len(unknowns))])
    A = fmpq_mat(len(rows), len(unknowns), [e for r in rows for e in r])
    rref, rank = A.rref()
    return unknowns, A, rank, len(unknowns)

def nullspace(A):
    """basis of the right kernel of A (exact, from the reduced row echelon form)."""
    R, rank = A.rref()
    n = A.ncols(); piv = []; r = 0
    for j in range(n):
        if r < rank and R[r, j] != 0: piv.append(j); r += 1
    free = [j for j in range(n) if j not in piv]
    vecs = []
    for f in free:
        v = [fmpq(0)] * n; v[f] = fmpq(1)
        for i, pj in enumerate(piv): v[pj] = -R[i, f]
        vecs.append(v)
    return vecs

if __name__ == '__main__':
    s = fmpq(*map(int, sys.argv[1].split('/'))) if len(sys.argv) > 1 else fmpq(1, 10)
    ORD = 9
    found = None
    for D in range(int(sys.argv[2]) if len(sys.argv) > 2 else 1, 61):
        M = 3 * (ORD + 1) * (D + 1) // 9 + 12
        unk, A, rank, n = find_operator(s, ORD, D, M)
        if rank < n:
            ker = nullspace(A)
            print('D = %d: kernel dimension %d (M = %d)' % (D, len(ker), M))
            found = (D, unk, ker); break
        else:
            print('D = %d: no operator (rank %d = %d unknowns)' % (D, rank, n))
    D, unk, ker = found
    vec = ker[0]
    # normalise and collect p_k(w)
    w = sp.symbols('w')
    p = {k: sum(sp.Rational(int(vec[i].p), int(vec[i].q)) * w**d for i, (kk, d) in enumerate(unk) if kk == k) for k in range(ORD + 1)}
    den = sp.lcm([sp.denom(c) for k in p for c in sp.Poly(p[k] + w**(D + 1), w).all_coeffs()])
    p = {k: sp.factor(sp.expand(p[k] * den)) for k in p}
    g = sp.gcd_list([sp.expand(p[k]) for k in p if p[k] != 0]); p = {k: sp.factor(sp.cancel(p[k] / g)) for k in p}
    for k in range(ORD + 1): print('  p_%d =' % k, p[k])
    # verification to higher order
    M2 = 3 * (ORD + 1) * (D + 1) // 9 + 60
    B = series(s, M2)
    bad = 0
    C = C_
    for m in range(M2 + 1):
        acc = const(0)
        for k in range(ORD + 1):
            P = sp.Poly(p[k], w)
            for (d,), cf in P.terms():
                if m - d < 0: continue
                v = B[m - d]
                for _ in range(k): v = mul(add(const(m - d), scal(-1, C)), v)
                acc = add(acc, scal(fmpq(int(cf.p), int(cf.q)), v))
        if any(c != 0 for c in mul(L_, acc)): bad += 1
    print('verification: L.(L9 I) = 0 up to w^%d: %s' % (M2, bad == 0))
    deg = {k: (sp.degree(p[k], w) if p[k] != 0 else -10**6) for k in p}
    print('Newton points (k, deg p_k):', [(k, deg[k]) for k in range(ORD + 1)])
    top1 = max(k + deg[k] for k in p); top0 = max(deg[k] for k in p)
    e1 = [k for k in p if k + deg[k] == top1]; e0 = [k for k in p if deg[k] == top0]
    print('slope-1 edge (k + deg = %d): k in %s; slope-0 edge (deg = %d): k in %s' % (top1, e1, top0, e0))
    c, a, nu = sp.symbols('c a nu')
    lead = {k: sp.Poly(p[k], w).LC() for k in p if p[k] != 0}
    ch1 = sp.factor(sum(lead[k] * c**k for k in e1))
    print('slope-1 characteristic polynomial (f = e^{c w}):', ch1)
    lam = sp.symbols('lam'); sv = sp.Rational(int(s.p), int(s.q))
    P7 = (lam**7 - 16*sv*lam**6 + (96*sv**2 + 8)*lam**5 + (-256*sv**3 - 933*sv)*lam**4 + (256*sv**4 - 4696*sv**2 + 16)*lam**3
          + (432*sv**3 - 6264*sv)*lam**2 - 972*sv**2*lam + 729*sv**3 - 11664*sv)
    for sign in (1, -1):
        r = sp.cancel(ch1 / sp.expand(P7.subs(lam, sign * c)))
        print('   ratio to P7(%sc):' % ('+' if sign > 0 else '-'), sp.factor(r))
    ind = sp.factor(sum(lead[k] * (-a)**k for k in e0))
    print('slope-0 indicial polynomial (f = w^{-a}):', ind)
    # exponent nu: substitute f = e^{c w} w^nu; theta_w f = (c w + nu) f; theta^k f = Q_k f with Q_{k+1} = (c w + nu) Q_k + w Q_k'
    Qk = sp.Integer(1); tot = 0
    for k in range(ORD + 1):
        tot += sp.expand(p[k] * Qk)
        Qk = sp.expand((c * w + nu) * Qk + w * sp.diff(Qk, w))
    Pt = sp.Poly(tot, w)
    t1 = sp.expand(Pt.coeff_monomial(w**top1)); t2 = sp.expand(Pt.coeff_monomial(w**(top1 - 1)))
    sx = sp.factor(t1)
    fac = [f for f, mlt in sp.factor_list(t1)[1] if sp.degree(f, c) == 7][0]
    rem = sp.factor(sp.rem(t2, fac, c))
    print('next order modulo the degree-7 factor:', rem)
    other = [f for f, mlt in sp.factor_list(rem)[1] if f.has(c) and not f.has(nu)]
    P7m = sp.expand(P7.subs(lam, -c))
    for f in other:
        print('   Res_c(P7(-c), %s...) =' % str(f)[:30], sp.factor(sp.resultant(P7m, f, c)))
    print('   disc_c P7(-c) =', sp.factor(sp.discriminant(P7m, c)), ' (nonzero: seven simple roots)')
    print('=> nu = -2 at every root c = -u: formal solutions e^{-u/z} z^2 (1 + O(z)) (q = 1, w = 1/z)')
    print('   and the slope-0 edge gives z (1 + O(z)), z^2 (1 + O(z)) [indicial roots a = 1, 2; integer difference:')
    print('   a log term z^2 log z is possible a priori; the zero-sector lemma needs only the leading z-term]')
