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
"""Arb engine (python-flint) for the quantum central charge of X~ = Bl_P X, the blow-up of a cubic fourfold along
a plane, from the I-function of the ample hypersurface X~ in |L| = |2H + f| on Y = Bl_P P^5.

Coordinates: q = Q^e = 1, Qp = Q^{l'} = sigma, w = 1/z, so y1 = w and y2 = sigma w^2; the mirror map is trivial.
  Z_z(F) = (2 pi)^2 int_Y L . I(w) . Gamma^ . Ch(F),
  I(w) = exp(-f log w - H log(sigma w^2)) sum_{n >= 0} w^n B_n(sigma),  B_n = sum_{d1 + 2 d2 = n} sigma^d2 C_{d1,d2},
  C_{d1,d2} = prod_{k=1}^{n}(L-k) / [prod_{k=1}^{d1}(f-k)^3 prod_{k=1}^{d2}(H-k)^3] . phi_E(d2-d1).
Gamma^ = Gamma(1+H)^3 Gamma(1+f)^3 Gamma(1+E) / Gamma(1+L), Ch(O(D)) = exp(2 pi i D).
Every B_n is a polynomial in sigma, and the w-series is entire. Ball arithmetic bounds rounding only; the
truncation of the w-series at n <= NMAX is not bounded rigorously (the terms decay factorially).
"""
from flint import acb, arb, ctx
import math

BASIS = [(a, b) for a in range(4) for b in range(3)]
IDX = {m: i for i, m in enumerate(BASIS)}
NB = 12
def _mono(a, b):
    while a > 3: a -= 1; b += 1
    return None if b > 2 else IDX[(a, b)]
MT = [[_mono(a + c, b + d) for (c, d) in BASIS] for (a, b) in BASIS]
TOP = IDX[(3, 2)]

def zero(): return [acb(0)] * NB
def const(c):
    v = zero(); v[0] = acb(c); return v
def mul(u, v):
    w = [acb(0)] * NB
    for i in range(NB):
        ui = u[i]
        if ui == 0: continue
        row = MT[i]
        for j in range(NB):
            k = row[j]
            if k is not None and v[j] != 0: w[k] += ui * v[j]
    return w
def add(u, v): return [a + b for a, b in zip(u, v)]
def sub(u, v): return [a - b for a, b in zip(u, v)]
def scal(c, u): return [c * a for a in u]
def integ(u): return u[TOP]
def gen(a, b):
    v = zero(); v[_mono(a, b)] = acb(1); return v
Hv = gen(1, 0); fv = gen(0, 1); Ev = sub(Hv, fv); Lv = add(scal(2, Hv), fv)
def series(n, coeffs):
    out = scal(coeffs[0], const(1)); p = const(1)
    for k in range(1, min(len(coeffs), 6)):
        p = mul(p, n); out = add(out, scal(coeffs[k], p))
    return out
def expn(n): return series(n, [acb(1) / math.factorial(k) for k in range(6)])
def inv_shift(n, k, power=1):
    """(n - k)^(-power), k != 0, n nilpotent"""
    return series(n, [acb(math.comb(power + j - 1, j)) * acb(-k) ** (-power) * acb(k) ** (-j) for j in range(6)])
def lgamma1p(n):
    c = [acb(0), -acb(arb.const_euler())] + [acb((-1) ** k) * acb(arb(k).zeta()) / k for k in range(2, 6)]
    return series(n, c)

class Engine:
    def __init__(self, sigma, nmax, prec=400):
        """sigma: a rational number given as a string, int, Fraction or (num, den); it is converted to a ball
        only after the working precision is set."""
        from fractions import Fraction
        ctx.prec = prec
        fr = Fraction(*sigma) if isinstance(sigma, tuple) else Fraction(str(sigma))
        self.sigma_q = fr
        self.sigma = acb(fr.numerator) / fr.denominator; self.nmax = nmax
        s = self.sigma
        Lm = lambda k: sub(Lv, const(k))
        # C_{0,d2}
        C = {(0, 0): const(1)}
        for d2 in range(1, nmax // 2 + 1):
            n = 2 * d2
            c = mul(mul(Lm(n - 1), Lm(n)), C[(0, d2 - 1)])
            c = mul(series(Hv, [acb(1)]) if False else inv_shift(Hv, d2, 3), c)
            c = mul(inv_shift(Ev, d2), c)                    # phi_E(d2)/phi_E(d2-1) = (E - d2)^(-1)
            C[(0, d2)] = c
        for d2 in range(0, nmax // 2 + 1):
            for d1 in range(1, nmax - 2 * d2 + 1):
                n = d1 + 2 * d2; m = d2 - d1
                c = mul(Lm(n), C[(d1 - 1, d2)])
                c = mul(sub(Ev, const(m + 1)), c)            # phi_E(m)/phi_E(m+1) = E - m - 1
                c = mul(inv_shift(fv, d1, 3), c)
                C[(d1, d2)] = c
        self.B = []
        for n in range(nmax + 1):
            b = zero(); sp = acb(1)
            for d2 in range(0, n // 2 + 1):
                b = add(b, scal(sp, C[(n - 2 * d2, d2)])); sp = sp * s
            self.B.append(b)
        G = add(add(scal(3, lgamma1p(Hv)), scal(3, lgamma1p(fv))), sub(lgamma1p(Ev), lgamma1p(Lv)))
        self.Gam = expn(G)
    def Ivec(self, z):
        z = acb(z); w = 1 / z
        S = zero(); wn = acb(1)
        for b in self.B:
            S = add(S, scal(wn, b)); wn = wn * w
        lw = w.log(); ls = self.sigma.log()
        pref = expn(add(scal(-lw, fv), scal(-(ls + 2 * lw), Hv)))
        return mul(pref, S)
    def charge(self, chvec, Iv):
        pi = acb(arb.pi())
        return (2 * pi) ** 2 * integ(mul(mul(Lv, Iv), mul(self.Gam, chvec)))

TPI = None
def ch_line(a, b):
    tpi = 2 * acb(arb.pi()) * acb(0, 1)
    return expn(scal(tpi, add(scal(a, Hv), scal(b, fv))))
def ch_jE(a, m):
    """j_*(p^*O_P(a) (x) O_E(mE)) = O(aH + mE) - O(aH + (m-1)E)"""
    tpi = 2 * acb(arb.pi()) * acb(0, 1)
    return sub(expn(scal(tpi, add(scal(a, Hv), scal(m, Ev)))), expn(scal(tpi, add(scal(a, Hv), scal(m - 1, Ev)))))
def ch_piP():
    """Ch(pi^* O_P) = pi^*([P] - pt/4) with (2 pi i)^k weights: pi^*[P] = -H^2 + 2Hf - f^2, pt = H^4/3"""
    tpi = 2 * acb(arb.pi()) * acb(0, 1)
    P = add(add(scal(-1, gen(2, 0)), scal(2, gen(1, 1))), scal(-1, gen(0, 2)))
    pt = scal(acb(1) / 3, gen(3, 1))     # H^4 = H^3 f
    return sub(scal(tpi ** 2, P), scal(tpi ** 4 / 4, pt))
