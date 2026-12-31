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
"""Zero sector of X~ = Bl_P X and the test of the atom hypothesis; numerical test of the P-line parameter.

Usage: python -I zero_sector_plane.py SIGMA [THETA_DEG ...]
1. For the basis lambda_1, lambda_2, lambda_3 of K_num(A_X) (lambda_3 = [O_P] - [O]), Z_z(pi^* lambda_i) is
   evaluated along arg z = theta, z = e^{i theta}/t, t = kappa (8..40), kappa = 3.6556/max|u|, and Z/z is fitted to
   c1 + sum_{1<=k<=3} t^-k (a_k0 + a_k1 log t + ... + a_kk log^k t)  (the zero block of c1* has Jordan type (2,1),
   so logarithms occur); varpi~(lambda_i) = c1. Two fit windows and two rays measure the error.
2. Mukai form (v,w) = -chi(v,w) on K_num(A_X) (Gram -[[-2,1,0],[1,-2,-1],[0,-1,2]], signature (2,1)).
   Omega with (Omega, v) = varpi~(v): test that Re Omega, Im Omega span a positive 2-plane, the orientation
   against the BLMS central charge (varpi_B(lambda_2) = zeta varpi_B(lambda_1), varpi_B = 0 on A_2^perp), and
   that no (-2)-class is orthogonal to Omega (such a class lies on the negative line Pi^perp: it is one of two
   explicit real vectors, tested for integrality).
3. P-line parameter: the leading rate of Z(j_* O_E(E)) on kappa [20, 40] along each ray, compared with P0 and with the
   rates of the other eigenvalues; a component of relative size eps on the fastest P-line would change the
   fitted rate unless eps < exp(-(gap) t_max).
Output: output/zero_sector_<SIGMA>.txt
"""
import os, sys, cmath, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction
from flint import acb, arb, acb_poly
from qcc_plane import *
from spectrum_names import named

def main():
    sg = Fraction(sys.argv[1]).limit_denominator(10**6)
    thetas = [float(a) for a in sys.argv[2:]] or [15.0, 30.0]
    nmax = 600
    eng = Engine((sg.numerator, sg.denominator), nmax, 3 * nmax + 300)
    polys = [acb_poly([eng.B[n][k] for n in range(nmax + 1)]) for k in range(NB)]
    tpi = 2 * acb(arb.pi()) * acb(0, 1); third = acb(1) / 3
    eH = lambda k: expn(scal(tpi * k, Hv))
    lam = [add(add(scal(-19 * third, eH(0)), scal(5, eH(1))), add(scal(-2, eH(2)), scal(third, eH(3)))),
           add(add(scal(3, eH(0)), scal(-19 * third, eH(1))), add(add(scal(5, eH(2)), scal(-2, eH(3))), scal(third, eH(4)))),
           sub(ch_piP(), eH(0))]
    jEE = ch_jE(0, 1)
    pi = acb(arb.pi())
    def Z(ch, z):
        w = 1 / acb(z); Sv = [p(w) for p in polys]
        lw = w.log(); ls = eng.sigma.log()
        Iv = mul(expn(add(scal(-lw, fv), scal(-(ls + 2 * lw), Hv))), Sv)
        v = (2 * pi) ** 2 * integ(mul(mul(Lv, Iv), mul(eng.Gam, ch)))
        return complex(v.real.mid(), v.imag.mid())
    out = []
    def say(*a):
        s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)
    spec = named(float(sg))
    kappa = 3.6556 / max(abs(u) for u in spec.values())    # t-scale: z u is scale invariant; keeps nmax adequate
    say('sigma = %s; spectrum:' % sg, ', '.join('%s=%.5f%+.5fi' % (k, v.real, v.imag) for k, v in spec.items()))
    def basis(t):
        r = [1.0]
        for k in range(1, 4):
            for j in range(k + 1): r.append(math.log(t) ** j / t ** k)
        return r
    est = {}
    for th in thetas:
        e = cmath.exp(1j * math.radians(th))
        for lo in (8, 12):
            ts = kappa * np.arange(lo, 40.01, 1.0)
            A = np.array([basis(t) for t in ts], dtype=complex)
            vals = []
            for ch in lam:
                y = np.array([Z(ch, e / t) / (e / t) for t in ts])
                c, *_ = np.linalg.lstsq(A, y, rcond=None); vals.append(c[0])
            est[(th, lo)] = np.array(vals)
            say('theta = %5.1f, t in [%d, 40]: varpi(lambda_i) =' % (th, lo), ', '.join('%.8f%+.8fi' % (v.real, v.imag) for v in vals))
    allv = np.array(list(est.values()))
    vp = allv[-1]
    err = max(np.max(np.abs(v - vp)) for v in allv)
    say('spread of the estimates (rays and windows):', '%.2e' % err, '; |varpi| ~ %.3e' % np.max(np.abs(vp)))
    # Mukai lattice
    G = -np.array([[-2, 1, 0], [1, -2, -1], [0, -1, 2]], dtype=float)
    Om = np.linalg.solve(G, vp)                       # (Omega, lambda_i) = sum_j G_ij Omega_j = varpi_i
    a, b = Om.real, Om.imag
    Pg = np.array([[a @ G @ a, a @ G @ b], [b @ G @ a, b @ G @ b]])
    say('Mukai Gram of (Re Omega, Im Omega):', np.array2string(Pg, precision=6), '; eigenvalues', np.linalg.eigvalsh(Pg))
    zeta = cmath.exp(2j * math.pi / 3)
    # BLMS form: varpi_B(lambda1) = 1, varpi_B(lambda2) = zeta, varpi_B(mu) = 0 for mu in A_2^perp
    # A_2^perp in coordinates: v with (v, lambda1) = (v, lambda2) = 0
    M2 = G[:2, :]
    _, _, Vt = np.linalg.svd(M2); mu = Vt[-1]
    # varpi_B(v) = (Omega_B, v); Omega_B in A_2 (x) C
    W = np.array([[1, 0, 0], [0, 1, 0], mu])          # rows: lambda1, lambda2, mu in coordinates
    tgt = np.array([1, zeta, 0])
    OmB = np.linalg.solve(W @ G, tgt)
    aB, bB = OmB.real, OmB.imag
    D = np.array([[a @ G @ aB, a @ G @ bB], [b @ G @ aB, b @ G @ bB]])
    say('orientation det against BLMS:', '%.6e' % np.linalg.det(D), '(positive: same component P^+)')
    say('Im(conj varpi(lambda1) varpi(lambda2)) = %.6e' % (np.conj(vp[0]) * vp[1]).imag)
    # (-2)-classes orthogonal to Omega lie on the kernel of v -> varpi(v) = (G Omega) . v, the line
    # spanned by n = (G a) x (G b) (Euclidean cross product; negative, as Re/Im Omega span a positive plane)
    n = np.cross(G @ a, G @ b)
    nn = n @ G @ n
    say('negative line: (n, n) = %.6e' % nn)
    d = n * math.sqrt(-2 / nn) if nn < 0 else None
    if d is not None:
        frac = np.abs(d - np.round(d))
        say('the two real (-2)-vectors on it: +-', np.array2string(d, precision=6), '; distance to Z^3: %.3e' % np.max(frac),
            '(nonzero: no (-2)-class is orthogonal to Omega)')
    # 3. the P-line parameter: rate of j_* O_E(E)
    for th in thetas:
        e = cmath.exp(1j * math.radians(th))
        ts = kappa * np.arange(20, 40.01, 0.5)
        ys = [cmath.log(Z(jEE, e / t)) for t in ts]
        un = [ys[0]]
        for yv in ys[1:]:
            dd = yv - un[-1]; dd = complex(dd.real, (dd.imag + math.pi) % (2 * math.pi) - math.pi); un.append(un[-1] + dd)
        A = np.vstack([np.ones_like(ts), ts, np.log(ts), 1 / ts, 1 / ts ** 2]).T.astype(complex)
        c, *_ = np.linalg.lstsq(A, np.array(un), rcond=None)
        u = -c[1] * e
        rates = {k: -(v * np.conj(e)).real for k, v in spec.items()}
        fast = max((r, k) for k, r in rates.items() if k in ('Pp', 'Pm'))
        gap = fast[0] - rates['P0']
        say('j_*O_E(E), theta = %5.1f: fitted u = %.10f%+.10fi, |u - P0| = %.2e; growth rates %s; fastest P-line %s,'
            ' gap %.3f: relative component < ~exp(-%.0f)' % (th, u.real, u.imag, abs(u - spec['P0']),
            ', '.join('%s %.3f' % kv for kv in rates.items()), fast[1], gap, gap * 40 * kappa))
    od = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
    with open(os.path.join(od, 'zero_sector_%s.txt' % sys.argv[1]), 'w') as fh: fh.write('\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
