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
"""72-ray scan of the leading exponential rate of the quantum central charge of objects of Bl_P X.

Usage: python -I sector_scan_plane.py SIGMA T [PREC] [NMAX]
For each ray arg z = theta (5 degree grid) and each object F, log Z_z(F) is followed along z = e^{i theta}/t for
t in [T/2, T] (phase unwrapped by small steps) and fitted to A + B t + nu log t + b/t; the rate is u = -B e^{i theta}.
It is matched to the nearest eigenvalue (names of spectrum_names.py). Output: output/scan_plane_<SIGMA>.txt/.json.
"""
import os, sys, json, cmath, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from flint import acb, arb, acb_poly, ctx
from qcc_plane import *
from spectrum_names import named

def objects():
    O = {}
    for a in range(-2, 4):
        for b in range(-2, 3):
            O['O(%dH%+dE)' % (a, b)] = expn(scal(2 * acb(arb.pi()) * acb(0, 1), add(scal(a, Hv), scal(b, Ev))))
    for a in range(-3, 4):
        for m in range(-2, 3):
            O['jE(%dH%+dE)' % (a, m)] = ch_jE(a, m)
    tpi = 2 * acb(arb.pi()) * acb(0, 1)
    eH = lambda k: expn(scal(tpi * k, Hv))
    for k in range(-1, 3):
        O['piO_P(%d)' % k] = mul(ch_piP(), eH(k))
    third = acb(1) / 3
    O['lam1'] = add(add(scal(-19 * third, eH(0)), scal(5, eH(1))), add(scal(-2, eH(2)), scal(third, eH(3))))
    O['lam2'] = add(add(scal(3, eH(0)), scal(-19 * third, eH(1))), add(add(scal(5, eH(2)), scal(-2, eH(3))), scal(third, eH(4))))
    O['lam3'] = sub(ch_piP(), eH(0))
    return O

def main():
    sigma = float(sys.argv[1]); T = float(sys.argv[2])
    prec = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    from fractions import Fraction
    sg = Fraction(sys.argv[1]).limit_denominator(10**6)
    prec = max(prec, 3 * nmax + 200)
    eng = Engine((sg.numerator, sg.denominator), nmax, prec)
    polys = [acb_poly([eng.B[n][k] for n in range(nmax + 1)]) for k in range(NB)]
    # integration Gram on the basis
    Gm = [[acb(1) if MT[i][j] == TOP else acb(0) for j in range(NB)] for i in range(NB)]
    objs = objects()
    W = {}
    for nm, ch in objs.items():
        v = mul(mul(Lv, eng.Gam), ch)
        W[nm] = [sum((Gm[i][j] * v[j] for j in range(NB)), acb(0)) for i in range(NB)]
    pi = acb(arb.pi())
    def charges(z):
        w = 1 / acb(z)
        S = [p(w) for p in polys]
        lw = w.log(); ls = eng.sigma.log()
        Iv = mul(expn(add(scal(-lw, fv), scal(-(ls + 2 * lw), Hv))), S)
        return {nm: (2 * pi) ** 2 * sum((Iv[i] * W[nm][i] for i in range(NB)), acb(0)) for nm in W}
    spec = named(sigma)
    umax = max(abs(u) for u in spec.values())
    delta = min(0.4 / umax, T / 40)
    ts = np.arange(T / 2, T + 1e-9, delta)
    res = {}
    for k in range(72):
        th = math.radians(5 * k - 180)
        logs = {nm: [] for nm in W}; prev = {}
        for t in ts:
            Zs = charges(cmath.exp(1j * th) / t)
            for nm, Z in Zs.items():
                c = complex(Z.real.mid(), Z.imag.mid()) if Z != 0 else 0j
                if c == 0: lz = complex(-1e300, 0)
                else: lz = cmath.log(c)
                if nm in prev:
                    d = lz - prev[nm][0]; d = complex(d.real, (d.imag + math.pi) % (2 * math.pi) - math.pi)
                    lz = prev[nm][1] + d
                    prev[nm] = (cmath.log(c) if c != 0 else lz, lz)
                else:
                    prev[nm] = (lz, lz)
                logs[nm].append(lz)
        A = np.vstack([np.ones_like(ts), ts, np.log(ts), 1 / ts]).T
        row = {}
        for nm, ls_ in logs.items():
            y = np.array(ls_)
            coef, *_ = np.linalg.lstsq(A.astype(complex), y, rcond=None)
            u = -coef[1] * cmath.exp(1j * th)
            name = min(spec, key=lambda n: abs(spec[n] - u))
            row[nm] = (name, abs(spec[name] - u), coef[2].real, u.real, u.imag)
        res[5 * k - 180] = row
        print('ray %4d done' % (5 * k - 180), flush=True)
    od = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
    with open(os.path.join(od, 'scan_plane_%s.json' % sys.argv[1]), 'w') as fh:
        json.dump({'sigma': sigma, 'T': T, 'spectrum': {k: [v.real, v.imag] for k, v in spec.items()}, 'rays': res}, fh)
    with open(os.path.join(od, 'scan_plane_%s.txt' % sys.argv[1]), 'w') as fh:
        fh.write('sigma = %s, T = %s, prec = %d, nmax = %d\n' % (sys.argv[1], T, prec, nmax))
        fh.write('spectrum: ' + '  '.join('%s=%.5f%+.5fi' % (k, v.real, v.imag) for k, v in spec.items()) + '\n')
        fh.write('per object: rays (degrees) carrying each eigenvalue name (fit residual < 5%% of the spectral scale)\n')
        scale = umax
        for nm in W:
            segs = {}
            for th in sorted(res):
                n_, d_, nu_, *_ = res[th][nm]
                lab = n_ if d_ < 0.05 * scale else '?'
                segs.setdefault(lab, []).append(th)
            fh.write('%-14s ' % nm + '; '.join('%s: %s' % (lab, compress(v)) for lab, v in segs.items()) + '\n')
def compress(v):
    out = []; start = prev = v[0]
    for x in v[1:]:
        if x == prev + 5: prev = x; continue
        out.append('%d..%d' % (start, prev) if start != prev else '%d' % start); start = prev = x
    out.append('%d..%d' % (start, prev) if start != prev else '%d' % start)
    return ','.join(out)
if __name__ == '__main__':
    main()
