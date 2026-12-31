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
"""Exact I-function coefficients of X~ = Bl_P X in H*(Y; Q) (python-flint fmpq), for the D-module computations.
Convention: I = y1^(-f) y2^(-H) sum_{d1,d2} y1^d1 y2^d2 C_{d1,d2}; theta_1 = y1 d/dy1 and theta_2 = y2 d/dy2 act on
the (d1,d2)-term as multiplication by d1 - f and d2 - H. Imported by h0_plane.py."""
from flint import fmpq
BASIS = [(a, b) for a in range(4) for b in range(3)]
IDX = {m: i for i, m in enumerate(BASIS)}
NB = 12
def _mono(a, b):
    while a > 3: a -= 1; b += 1
    return None if b > 2 else IDX[(a, b)]
MT = [[_mono(a + c, b + d) for (c, d) in BASIS] for (a, b) in BASIS]
TOP = IDX[(3, 2)]
def zero(): return [fmpq(0)] * NB
def const(c): v = zero(); v[0] = fmpq(c); return v
def mul(u, v):
    w = [fmpq(0)] * NB
    for i in range(NB):
        if u[i] == 0: continue
        for j in range(NB):
            k = MT[i][j]
            if k is not None and v[j] != 0: w[k] += u[i] * v[j]
    return w
def add(u, v): return [a + b for a, b in zip(u, v)]
def scal(c, u): return [c * a for a in u]
def gen(a, b): v = zero(); v[_mono(a, b)] = fmpq(1); return v
Hv = gen(1, 0); fv = gen(0, 1); Ev = add(Hv, scal(-1, fv)); Lv = add(scal(2, Hv), fv)
def pw(u, k):
    o = const(1)
    for _ in range(k): o = mul(o, u)
    return o
def inv(u):
    c = u[0]; n = scal(1 / c, add(u, const(-c))); out = const(1); p = const(1)
    for _ in range(6): p = mul(p, scal(-1, n)); out = add(out, p)
    return scal(1 / c, out)
def lin(v, k): return add(v, const(-k))
def coeffs(N):
    C = {}
    for d1 in range(N + 1):
        for d2 in range(N + 1 - d1):
            n, m = d1 + 2 * d2, d2 - d1
            c = const(1)
            for k in range(1, n + 1): c = mul(c, lin(Lv, k))
            for k in range(1, d1 + 1): c = mul(c, pw(inv(lin(fv, k)), 3))
            for k in range(1, d2 + 1): c = mul(c, pw(inv(lin(Hv, k)), 3))
            if m >= 0:
                for k in range(1, m + 1): c = mul(c, inv(lin(Ev, k)))
            else:
                for k in range(0, -m): c = mul(c, add(Ev, const(k)))
            C[(d1, d2)] = c
    return C
def apply_op(op, C, d):
    """coefficient of y^d (times y1^-f y2^-H) of op applied to I; op = {(i,j,a,b): q}: q y1^i y2^j th1^a th2^b"""
    out = zero()
    for (i, j, a, b), q in op.items():
        e1, e2 = d[0] - i, d[1] - j
        if e1 < 0 or e2 < 0 or (e1, e2) not in C: continue
        t1 = add(const(e1), scal(-1, fv)); t2 = add(const(e2), scal(-1, Hv))
        out = add(out, scal(q, mul(mul(pw(t1, a), pw(t2, b)), C[(e1, e2)])))
    return out
