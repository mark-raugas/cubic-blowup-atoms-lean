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
"""The quantum-Lefschetz operator n1 of the point and the line blow-ups: uniqueness in the stated form.

For a blow-up B~ of P^5 (the point: H*(B~) = Q[x,E]/(x^5, (x+E)E); the line: Q[x,E]/(x^4, H^2 E)) with I-series
I = Y1^-x Y2^-H sum Y^d c_d and L = 3x + 2E, an operator n kills the ambient charges int L I alpha iff L.(n I) = 0.
The ansatz space is that of the paper (line: coefficients of degree <= 1 in (Q1, Q2), monomials th_1^a th_2^b of
degree <= 3 with a <= 3, b <= 2; point: coefficients of degree <= 1 in (y, s), monomials th_y^a th_s^b of degree
<= 4 with b <= 1). The conditions "coefficient of Y^d of L.(n I) vanishes", for |d| <= D, are necessary, so the
rank of this exact linear system bounds the dimension of the solution space from above; it is 1 for D = 6, 8, 10,
and the kernel is spanned by n1. That n1 itself kills the charges is the exact argument of the paper (N stable,
rank of M/N, leading terms), with the certificates of blp_cert.py and bll_cert.py. Hence n1 is, up to a scalar,
the unique operator of the stated form that kills the charges.
Run:  python -I bl_n1_ansatz.py  (python-flint, sympy; seconds). Writes output/bl_n1_ansatz.txt."""
import os
import sympy as sp
from flint import fmpq, fmpq_mat

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
LOG = []
def say(*a):
    t = ' '.join(str(x) for x in a); print(t, flush=True); LOG.append(t)


def point_setup():
    """the I-series of the point blow-up, coefficients up to total degree N."""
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
    N = 12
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
    def apply_series(op, d):
        """coefficient of X^d1 s^d2 (times X^-x s^-H) of op applied to I."""
        out = const(0)
        for (i, j, a, b), q in op.items():
            e1, e2 = d[0] - i, d[1] - j
            if e1 < 0 or e2 < 0 or (e1, e2) not in C: continue
            tX = add(const(e1), scal(-1, xv)); tS = add(const(e2), scal(-1, Hv))
            out = add(out, scal(q, mul(mul(pw(tX, a), pw(tS, b)), C[(e1, e2)])))
        return out
    return mul, apply_series, Lv, N


def line_setup():
    """the I-series of the line blow-up, coefficients up to total degree NT."""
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
    NT = 12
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
    return mul, apply2, L_, NT


def kernel(rows, ncol):
    """kernel of the exact rational matrix (list of rows) as a list of vectors."""
    A = fmpq_mat(len(rows), ncol, [e for r in rows for e in r])
    R, rk = A.rref()
    piv, r = [], 0
    for c in range(ncol):
        if r < rk and R[r, c] != 0:
            piv.append(c); r += 1
    free = [c for c in range(ncol) if c not in piv]
    out = []
    for f in free:
        v = [fmpq(0)] * ncol; v[f] = fmpq(1)
        for i, c in enumerate(piv): v[c] = -R[i, f]
        out.append(v)
    return out


def run(name, setup, coeffs, mons, n1, names):
    mul, apply, Lv, Nmax = setup()
    unk = [(i, j, a, b) for (i, j) in coeffs for (a, b) in mons]
    say('%s: ansatz with coefficients %s and monomials %s: %d unknowns' % (
        name, ['%s^%d %s^%d' % (names[0], i, names[1], j) for i, j in coeffs], mons, len(unk)))
    for D in (6, 8, 10, Nmax):
        degs = [(d1, d2) for d1 in range(D + 1) for d2 in range(D + 1 - d1)]
        cols = [{d: mul(Lv, apply({u: fmpq(1)}, d)) for d in degs} for u in unk]
        nc = len(cols[0][degs[0]])
        rows = [[cols[k][d][cmp] for k in range(len(unk))] for d in degs for cmp in range(nc)]
        ker = kernel(rows, len(unk))
        say('   conditions up to total degree %d: %d equations, kernel dimension %d' % (D, len(rows), len(ker)))
    v = ker[0]
    piv = next(k for k in range(len(unk)) if n1.get(unk[k], 0) != 0)
    sc = fmpq(n1[unk[piv]]) / v[piv]
    same = all(sc * v[k] == fmpq(n1.get(unk[k], 0)) for k in range(len(unk)))
    say('   the kernel is spanned by n1:', same)
    T1, T2, Y1, Y2 = sp.symbols('%s %s %s %s' % (names[2], names[3], names[0], names[1]))
    expr = sum(sp.Rational(int((sc * v[k]).p), int((sc * v[k]).q)) * Y1**unk[k][0] * Y2**unk[k][1] * T1**unk[k][2]
               * T2**unk[k][3] for k in range(len(unk)))
    say('   kernel vector:', sp.factor_terms(sp.expand(expr)))


def as_dict(expr, syms):
    P = sp.Poly(sp.expand(expr), *syms)
    return {m: fmpq(int(c.p), int(c.q)) for m, c in P.terms()}


if __name__ == '__main__':
    y, s, ty, ts = sp.symbols('y s th_y th_s')
    n1p = (3 + 4 * s) * ty**4 + 4 * s * ty**3 - 2 * (1 - 4 * s) * ty**3 * ts - 3 * y * (ty - ts)
    run('point', point_setup, [(0, 0), (1, 0), (0, 1)],
        [(a, b) for a in range(5) for b in range(2) if a + b <= 4], as_dict(n1p, (y, s, ty, ts)),
        ('y', 's', 'th_y', 'th_s'))
    Q1, Q2, T1, T2 = sp.symbols('Q1 Q2 th_1 th_2')
    n1l = 3 * T1**3 - 6 * T1**2 * T2 + 4 * T1 * T2**2 + 3 * Q1 * (T1 - T2) + 8 * Q2 * T1 * (T1 + 2 * T2 + 1)
    run('line', line_setup, [(0, 0), (1, 0), (0, 1)],
        [(a, b) for a in range(4) for b in range(3) if a + b <= 3], as_dict(n1l, (Q1, Q2, T1, T2)),
        ('Q1', 'Q2', 'th_1', 'th_2'))
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, 'bl_n1_ansatz.txt'), 'w') as fh:
        fh.write('\n'.join(LOG) + '\n')
