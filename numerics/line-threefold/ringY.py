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
"""Exact arithmetic in H^*(B), B = Bl_l P^4 (l a line), for the blow-up Bl_l Y of a smooth cubic threefold Y along
a line: H^*(B) = Q[x,E]/(x^3, (x+E)^2 E), basis x^a E^b (a, b <= 2), H = x + E, L = 3x + 2E = [Bl_l Y],
c1(Bl_l Y) = 2x + E, int_B x^2 H^2 = 1. The I-function coefficients
    c_{d1,d2} = prod_{j=1}^{d1+2d2} (L - j) prod_{j=1}^{d1} (x - j)^-3 prod_{j=1}^{d2} (H - j)^-2 phi_E(d2 - d1)
of I = Q1^{-x} Q2^{-H} sum Q1^d1 Q2^d2 c_d (Q1 = Q^e, Q2 = Q^{l'}), exact rationals (python-flint fmpq).
Module only; imported by the other scripts of this folder."""
from flint import fmpq

BAS = [(a, b) for b in range(3) for a in range(3)]          # x^a E^b
IDX = {m: i for i, m in enumerate(BAS)}
N = len(BAS)


def _mono_mul(a, b, c, d):
    out = {}

    def addm(i, j, cf):
        if i > 2:
            return
        if j <= 2:
            out[(i, j)] = out.get((i, j), 0) + cf
            return
        addm(i + 1, j - 1, -2 * cf)      # E^3 = -2 x E^2 - x^2 E   ((x+E)^2 E = 0)
        addm(i + 2, j - 2, -cf)
    addm(a + c, b + d, 1)
    return out


MT = {(i, j): [(IDX[k], cf) for k, cf in _mono_mul(*BAS[i], *BAS[j]).items()] for i in range(N) for j in range(N)}


def mul(u, v):
    w_ = [fmpq(0)] * N
    for i in range(N):
        if u[i] == 0:
            continue
        for j in range(N):
            if v[j] == 0:
                continue
            for k, cf in MT[(i, j)]:
                w_[k] += cf * u[i] * v[j]
    return w_


def const(c):
    v = [fmpq(0)] * N
    v[0] = fmpq(c)
    return v


def lin(cx, cE, c0=0):
    v = const(c0)
    v[IDX[(1, 0)]] += cx
    v[IDX[(0, 1)]] += cE
    return v


def add(u, v):
    return [a + b for a, b in zip(u, v)]


def scal(c, u):
    return [c * a for a in u]


def inv(u):
    c = u[0]
    n = scal(1 / c, add(u, const(-c)))
    out = const(1)
    p = const(1)
    for _ in range(5):
        p = mul(p, scal(-1, n))
        out = add(out, p)
    return scal(1 / c, out)


def power(u, k):
    r = const(1)
    for _ in range(k):
        r = mul(r, u)
    return r


X_ = lin(1, 0)
E_ = lin(0, 1)
H_ = lin(1, 1)
L_ = lin(3, 2)
C1_ = lin(2, 1)
TOP = IDX[(2, 2)]


def integral(u):
    """int_B u: x^2 E^2 = x^2 H^2 - 2 x^3 E - x^4 ... computed from x^2 H^2 = 1 and x^3 = 0:
    x^2 H^2 = x^2 E^2 (as x^3 = 0), so int x^2 E^2 = 1; the other top monomials x E^3 = -x^2 E^2 etc are reduced."""
    return u[TOP]


def series2(NT):
    """c_(d1,d2) for d1 + d2 <= NT."""
    C = {}
    c0b = const(1)
    for b in range(NT + 1):
        if b > 0:
            c0b = mul(c0b, mul(add(L_, const(-(2 * b - 1))), add(L_, const(-2 * b))))
            c0b = mul(c0b, inv(mul(mul(add(H_, const(-b)), add(H_, const(-b))), add(E_, const(-b)))))
        c = c0b
        for a in range(0, NT + 1 - b):
            if a > 0:
                c = mul(c, mul(add(L_, const(-(2 * b + a))), add(E_, const(-(b - a + 1)))))
                xa = add(X_, const(-a))
                c = mul(c, inv(mul(mul(xa, xa), xa)))
            C[(a, b)] = c
    return C
