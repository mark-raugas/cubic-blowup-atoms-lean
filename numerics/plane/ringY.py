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
"""Exact cohomology ring of Y = Bl_P P^5 (sympy rationals): H*(Y) = Q[H,f]/(f^3, H^4 - H^3 f), basis H^a f^b
(a <= 3, b <= 2), int_Y H^3 f^2 = 1. Classes of X~ (ambient) are represented by lifts to H*(Y); int_X~ = int_Y L.
Imported by the other scripts."""
import sympy as sp

BASIS = [(a, b) for a in range(4) for b in range(3)]
IDX = {m: i for i, m in enumerate(BASIS)}
NB = len(BASIS)

def zero(): return [sp.Integer(0)] * NB
def const(c):
    v = zero(); v[0] = sp.sympify(c); return v
def mono(a, b):
    """normal form of H^a f^b as a vector"""
    v = zero()
    while a > 3:            # H^4 = H^3 f
        a -= 1; b += 1
    if b > 2: return v       # f^3 = 0
    v[IDX[(a, b)]] = sp.Integer(1); return v
_MT = {}
for i, (a, b) in enumerate(BASIS):
    for j, (c, d) in enumerate(BASIS):
        _MT[(i, j)] = mono(a + c, b + d)
def mul(u, v):
    w = zero()
    for i in range(NB):
        if u[i] == 0: continue
        for j in range(NB):
            if v[j] == 0: continue
            m = _MT[(i, j)]
            for k in range(NB):
                if m[k] != 0: w[k] += u[i] * v[j] * m[k]
    return w
def add(*us): return [sum(x) for x in zip(*us)]
def scal(c, u): return [c * x for x in u]
def sub(u, v): return add(u, scal(-1, v))
def integY(u): return u[IDX[(3, 2)]]
Hv = mono(1, 0); fv = mono(0, 1); Ev = sub(Hv, fv); Lv = add(scal(2, Hv), fv)
def integX(u): return integY(mul(Lv, u))
def series(n, coeffs):
    """sum_k coeffs[k] n^k, n nilpotent (n^6 = 0 in positive degree)"""
    out = zero(); p = const(1)
    for k, c in enumerate(coeffs):
        if k > 0: p = mul(p, n)
        out = add(out, scal(c, p))
        if k >= 6: break
    return out
def expn(n): return series(n, [sp.Rational(1, sp.factorial(k)) for k in range(7)])
def todd(n):
    """n/(1-e^{-n})"""
    t = sp.symbols('t'); s = sp.series(t / (1 - sp.exp(-t)), t, 0, 7).removeO()
    return series(n, [s.coeff(t, k) for k in range(7)])
def inv(u):
    c = u[0]; n = scal(1 / c, sub(u, const(c)))
    return scal(1 / c, series(n, [(-1)**k for k in range(7)]))
def dual(u):
    """ch(F^vee) from ch(F): (-1)^k on degree k"""
    return [x * (-1)**(a + b) for x, (a, b) in zip(u, BASIS)]
TD_Y = mul(mul(mul(todd(Hv), todd(Hv)), mul(todd(Hv), todd(fv))), mul(mul(todd(fv), todd(fv)), todd(Ev)))
TD_X = mul(TD_Y, inv(todd(Lv)))
def chi(chF, chG): return integX(mul(mul(dual(chF), chG), TD_X))
def ch_line(a, b):
    """ch O(aH + bf)"""
    return expn(add(scal(a, Hv), scal(b, fv)))
def ch_jE(a, m):
    """ch j_*(O_E(aH) (x) O_E(mE)) = ch O(aH + mE) - ch O(aH + (m-1)E)"""
    return sub(expn(add(scal(a, Hv), scal(m, Ev))), expn(add(scal(a, Hv), scal(m - 1, Ev))))
