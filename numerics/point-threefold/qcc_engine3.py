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
"""Arb (python-flint) engine: quantum central charge of Y~ = Bl_p Y (Y a cubic threefold)
via the hypergeometric I-function of the ample hypersurface Y~ in |3H-E| on B = Bl_p P^4 (mirror coordinates q=1, s):
Z~_z(F) = (2 pi)^(3/2) int_B L . I_s(z^-2) . Gamma^ . Ch F. Ball arithmetic: every value carries a rigorous error radius for rounding; the truncation of the series
(d1 <= D1, adaptive in d2) is not bounded, so the results are not certified."""
from flint import acb, acb_mat, arb, ctx
import math, cmath, time

class Ring:
    """Graded Artinian ring with basis b_0..b_{N-1}; multiplication matrices for generators."""
    def __init__(self, N, gens, integ):
        self.N = N; self.gens = gens; self.integ = integ  # integ: list of ints (int of basis_i)
        self.I = acb_mat(N, N, [acb(1) if i == j else acb(0) for i in range(N) for j in range(N)])
    def zero(self): return acb_mat(self.N, 1, [acb(0)]*self.N)
    def one(self):
        v = self.zero(); v[0, 0] = acb(1); return v
    def lin(self, coeffs):  # element sum c_g * gen_g (degree-1) as vector
        v = self.zero()
        for g, c in coeffs.items():
            col = self.gens[g] * self.one()
            for i in range(self.N): v[i, 0] += acb(c) * col[i, 0]
        return v
    def matof(self, v):
        # multiplication matrix of element v: M e_j = v * b_j; columns: M[:,j] = Mv * e_j
        # build from basis matrices
        M = acb_mat(self.N, self.N)
        for i in range(self.N):
            c = v[i, 0]
            if c != 0:
                M = M + self.basismat[i] * c
        return M
    def mul(self, a, b): return self.matof(a) * b
    def integrate(self, v): return sum((v[i, 0] * self.integ[i] for i in range(self.N)), acb(0))
    def taylor(self, n_vec, coeffs):
        """sum_k coeffs[k] n^k for nilpotent n (vector)."""
        Mn = self.matof(n_vec)
        out = self.one() * coeffs[0]; p = self.one()
        for k in range(1, len(coeffs)):
            p = Mn * p
            out = out + p * coeffs[k]
        return out

def make_ring(N, monos, mulgen, integ_mono):
    """monos: list of monomial keys; mulgen[g](key) -> (coef, key) or None."""
    idx = {m: i for i, m in enumerate(monos)}
    gens = {}
    for g, f in mulgen.items():
        M = acb_mat(N, N)
        for j, m in enumerate(monos):
            r = f(m)
            if r is not None:
                c, k = r; M[idx[k], j] = acb(c)
        gens[g] = M
    integ = [1 if m == integ_mono else 0 for m in monos]
    R = Ring(N, gens, integ)
    # basis multiplication matrices: monomial = product of generators
    R.idx = idx; R.monos = monos
    return R

def log_gamma1p_coeffs(K):
    # log Gamma(1+y) = -gamma y + sum_{k>=2} (-1)^k zeta(k)/k y^k
    c = [acb(0), -acb(arb.const_euler())]
    for k in range(2, K + 1):
        c.append(acb((-1) ** k) * acb(arb(k).zeta()) / k)
    return c

def exp_series_nil(R, n_vec, K):
    # exp(n) for nilpotent n
    fact = [acb(1)]
    for k in range(1, K + 1): fact.append(fact[-1] / k)
    return R.taylor(n_vec, fact)

def gamma1p_nil(R, n_vec, K):
    c = log_gamma1p_coeffs(K)
    return exp_series_nil(R, R.taylor(n_vec, c), K)

def inv_shift(R, n_vec, k, K, power=1):
    # (n - k)^(-power) for nilpotent n, k != 0: = (-k)^(-p) (1 - n/k)^(-p)
    coeffs = []
    for j in range(K + 1):
        coeffs.append(acb(math.comb(power + j - 1, j)) * acb(-k) ** (-power) * acb(k) ** (-j))
    return R.taylor(n_vec, coeffs)

def finalize(R, gen_order):
    R.basismat = []
    for m in R.monos:
        M = R.I
        for g, e in zip(gen_order, m):
            for _ in range(e): M = R.gens[g] * M
        R.basismat.append(M)
    return R

def ring_BlP4():
    # H^*(Bl_p P^4) = Q[x,E]/(x^4, (x+E)E), x = H - E; basis x^a (a<=3), x^a E (a<=3); int x^3 E = 1
    monos = [(a, 0) for a in range(4)] + [(a, 1) for a in range(4)]
    def mx(m):
        a, b = m
        return (1, (a+1, b)) if a+1 <= 3 else None
    def mE(m):
        a, b = m
        if b == 0: return (1, (a, 1))
        return (-1, (a+1, 1)) if a+1 <= 3 else None   # E^2 = -xE
    R = make_ring(8, monos, {'x': mx, 'E': mE}, (3, 1))
    return finalize(R, ['x', 'E'])
K = 4
def setup(prec):
    ctx.prec = prec
    R = ring_BlP4()
    x = R.lin({'x': 1}); E = R.lin({'E': 1})
    H = x + E; L = x * acb(3) + E * acb(2)
    return R, x, E, H, L

def Bcoeffs(R, x, E, H, L, s, D1, tol_bits=None, verbose=False):
    """B_{d1}(s) = sum_{d2} s^{d2} c_{d1,d2}, ring vectors, d1 = 0..D1."""
    s = acb(s)
    ML = R.matof(L); I = R.I
    # E-factor fE(m)
    cache_fE = {}
    def fE(m):
        if m in cache_fE: return cache_fE[m]
        if m == 0: v = R.one()
        elif m > 0: v = R.mul(inv_shift(R, E, m, K), fE(m-1))
        else:       # fE(m) = fE(m+1) * (E - (m+1))
            v = R.mul(E - R.one()*acb(m+1), fE(m+1))
        cache_fE[m] = R.matof(v) if False else v
        return v
    MfE = {}
    def MfEm(m):
        if m not in MfE: MfE[m] = R.matof(fE(m))
        return MfE[m]
    invx5 = {}; invH = {}
    P0 = R.one(); rows = []
    tol = acb(2) ** (-(tol_bits or ctx.prec))
    for d1 in range(D1 + 1):
        if d1 > 0:
            M = (ML - I * acb(d1)) * R.matof(inv_shift(R, x, d1, K, power=4))
            P0 = M * P0
        P = P0; B = R.zero(); sp = acb(1); d2 = 0; peak = 0
        while True:
            term = (MfEm(d2 - d1) * P) * sp
            B = B + term
            nrm = max(abs(term[i, 0].mid()) for i in range(R.N)) if True else 0
            nrm = float(arb(nrm).log()) if nrm != 0 else -1e9
            peak = max(peak, nrm) if d2 > 0 else nrm
            if d2 > 8 and nrm < peak - (tol_bits or ctx.prec) * 0.6931 - 10 and nrm < float(abs(B[0,0].mid()).log() if B[0,0]!=0 else 0) - (tol_bits or ctx.prec)*0.6931:
                break
            # step d2 -> d2+1
            n = d1 + 2 * d2
            if d2 + 1 not in invH: invH[d2 + 1] = R.matof(inv_shift(R, H, d2 + 1, K))
            P = invH[d2 + 1] * ((ML - I * acb(n + 1)) * ((ML - I * acb(n + 2)) * P))
            sp = sp * s; d2 += 1
        rows.append(B)
        if verbose and d1 % 20 == 0: print('d1', d1, 'd2max', d2, flush=True)
    return rows

def objects(R, x, E, H, L, A2):
    pi = acb(arb.pi()); tpi = 2 * pi * acb(0, 1)
    ex = lambda v, c: exp_series_nil(R, v * c, K)
    lg = log_gamma1p_coeffs(K)
    logG = R.taylor(x, lg) * acb(4) + R.taylor(H, lg) + R.taylor(E, lg) - R.taylor(L, lg)
    Gam = exp_series_nil(R, logG, K)
    obj = {}
    for k in range(-3, 5):
        obj['pi*O(%d)' % k] = ex(H, tpi * k)
        obj['O(%dx)' % k] = ex(x, tpi * k)
    for m in range(-4, 4):
        obj['jO_E(%d)' % m] = ex(E, -tpi * m) - ex(E, -tpi * (m + 1))
    obj['O(-E)'] = ex(E, -tpi)
    for name, coeffs in A2.items():   # combinations of pi*O(k)
        v = R.zero()
        for k, a in coeffs.items(): v = v + ex(H, tpi * k) * acb(a)
        obj[name] = v
    W = {n: R.mul(L, R.mul(Gam, c)) for n, c in obj.items()}
    return W

def Ivec(R, x, H, rows, s, z, Fs):
    logX = -2 * z.log(); X = logX.exp()
    S = R.zero(); Xd = acb(1)
    for B in rows:
        S = S + B * Xd; Xd = Xd * X
    pref = exp_series_nil(R, x * (-logX) + H * (-acb(s).log()), K)
    return R.mul(pref, S) * (acb(1) / Fs)

def Zvals(R, Iv, W):
    pi = acb(arb.pi())
    return {n: (2 * pi) ** acb(1.5) * R.integrate(R.mul(Iv, w)) for n, w in W.items()}
