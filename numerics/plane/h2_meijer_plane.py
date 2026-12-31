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
"""Numerical checks of the Meijer G-function lemma (Lemma lem:blpl-meijer) at sigma = 0, in the
frame without the factor sigma^{-H}: for F = j_*(p^*O_P(b) (x) O_E(mE)),
  Z0(F) = (2 pi)^3 i int_P Gamma(1+h)^3 e^{-pi i h} e^{2 pi i (b+m) h} w^{-2h} G(x; h),
  G(x; h) = G^{3,0}_{2,3}(x | 1-h, 2h; 0, 0, 0),  log x = log w - pi i (1 - 2m).
Checks: (1) the f-residue identity behind it, at sample (h, w, m) (residue sum of the Barnes integral, mpmath);
(2) the full identity against the series of Lemma lem:blpl-mirror at sigma = 0 (engine qcc_plane.py), at sample z;
(3) the Mellin-convolution formula G(x | 1-h, 2h+1; 0,0,0) = int_0^1 int_0^1 e^{-x/(uv)} (1-u)^{-h} (1-v)^{2h}
    du dv / (uv Gamma(1-h) Gamma(1+2h)) and G(x | 1-h, 2h) = (2h - theta_x) G(x | 1-h, 2h+1);
(4) decay rates of Z0 along arg z = pi (approached from Im z > 0) for m = 1 (the classes Phi+ K(P)), growth for m = 0.
Writes output/h2_meijer_plane.txt.  Run: python -I h2_meijer_plane.py   (a few minutes)."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import mpmath as mp
from flint import acb, arb, ctx
import qcc_plane as Q
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
mp.mp.dps = 25
def fres(h, w, m, N=90):
    """Res_{f=0} of the f-dependent part of the E-supported charge (see the lemma)"""
    def F(f):
        tot = 0; term = mp.mpf(1)
        for d in range(N):
            if d > 0: term *= (2*h + f - d) * (h - f + d - 1) / (f - d)**3
            tot += term * w**d
        return (mp.gamma(1+f)**3 / (mp.gamma(1+2*h+f) * mp.gamma(1-h+f)) * mp.exp(mp.pi*1j*f) * mp.exp(-f*mp.log(w))
                * tot * mp.exp(-2j*mp.pi*m*f) * (2*h + f))
    return mp.taylor(F, 0, 2)[2]
def Gres(Lx, a1, a2, N=60):
    """G^{3,0}_{2,3}(x | a1, a2; 0,0,0) as minus the sum of the residues at s = 0, 1, 2, ... (log x = Lx)"""
    tot = 0
    for d in range(N):
        g = lambda th: (lambda s: mp.gamma(-s)**3 / (mp.gamma(a1-s) * mp.gamma(a2-s)) * mp.exp(s*Lx))(d + 0.4*mp.exp(1j*th)) * 0.4j * mp.exp(1j*th)
        tot += mp.quad(g, [0, mp.pi, 2*mp.pi]) / (2j*mp.pi)
    return -tot
worst = 0
for m in (0, 1):
    for h in (mp.mpc('0.013', '0.007'), mp.mpf('-0.02')):
        for w in (mp.mpf(-3), mp.mpc(-5, 1), mp.mpc(2, 3)):
            Lx = mp.log(w) - 1j*mp.pi*(1 - 2*m)
            worst = max(worst, abs(fres(h, w, m) / Gres(Lx, 1-h, 2*h) - 1))
say('(1) f-residue = G^{3,0}_{2,3}: max relative deviation over 12 samples %.1e' % worst)
assert worst < 1e-15
ctx.prec = 200
NMAX = 240
C = [Q.const(1)]
for d1 in range(1, NMAX + 1):
    c = Q.mul(Q.sub(Q.Lv, Q.const(d1)), C[-1]); c = Q.mul(Q.sub(Q.Ev, Q.const(-d1 + 1)), c); c = Q.mul(Q.inv_shift(Q.fv, d1, 3), c); C.append(c)
Gam = Q.expn(Q.add(Q.add(Q.scal(3, Q.lgamma1p(Q.Hv)), Q.scal(3, Q.lgamma1p(Q.fv))), Q.sub(Q.lgamma1p(Q.Ev), Q.lgamma1p(Q.Lv))))
def Z0(ch, z):
    z = acb(z.real, z.imag); w = 1 / z; S = Q.zero(); wn = acb(1)
    for bb in C: S = Q.add(S, Q.scal(wn, bb)); wn *= w
    I = Q.mul(Q.expn(Q.scal(-w.log(), Q.add(Q.fv, Q.scal(2, Q.Hv)))), S)
    v = (2 * acb(arb.pi()))**2 * Q.integ(Q.mul(Q.mul(Q.Lv, I), Q.mul(Gam, ch)))
    return complex(float(v.real.mid()), float(v.imag.mid()))
def rhs(b, m, z, K=12, rad=0.05):
    w = 1 / mp.mpc(z); Lw = mp.log(w)
    pts = [rad * mp.exp(2j*mp.pi*k/K) for k in range(K)]
    vals = [mp.gamma(1+h)**3 * mp.exp(-1j*mp.pi*h + 2j*mp.pi*(b+m)*h - 2*h*Lw) * fres(h, w, m) for h in pts]
    c2 = sum(v * p**(-2) for v, p in zip(vals, pts)) / K
    return (2*mp.pi)**3 * 1j * c2
worst = 0
for (b, m) in ((0, 1), (1, 0), (-1, 1)):
    for z in (0.1 * complex(math.cos(1.745), math.sin(1.745)), complex(-0.2, 0.05)):
        a = Z0(Q.ch_jE(b, m), z); r = complex(rhs(b, m, z))
        worst = max(worst, abs(a - r) / abs(a))
say('(2) Z0(j_*(p^*O(b) (x) O_E(mE))) from the I-series = the Meijer formula: max relative deviation %.1e (6 samples)' % worst)
assert worst < 1e-8
worst = 0
for h in (mp.mpc('0.05', '0.03'), mp.mpf('-0.1')):
    for xx in (mp.mpf('0.7'), mp.mpf(3)):
        conv = mp.quad(lambda u, v: mp.exp(-xx/(u*v)) * (1-u)**(-h) * (1-v)**(2*h) / (u*v), [0, 1], [0, 1]) / (mp.gamma(1-h) * mp.gamma(1+2*h))
        g1 = Gres(mp.log(xx), 1-h, 2*h+1)
        worst = max(worst, abs(conv / g1 - 1))
        dg = mp.diff(lambda y: Gres(mp.log(y), 1-h, 2*h+1), xx) * xx
        worst = max(worst, abs((2*h*g1 - dg) / Gres(mp.log(xx), 1-h, 2*h) - 1))
say('(3) Mellin convolution and the shift relation: max relative deviation %.1e' % worst)
assert worst < 1e-8
for m in (1, 0):
    for b in (0, 1, -1):
        vals = [abs(Z0(Q.ch_jE(b, m), r * complex(math.cos(math.pi - 1e-7), math.sin(math.pi - 1e-7)))) for r in (0.1, 0.05, 0.025)]   # arg z = pi from above
        rates = [math.log(vals[i+1] / vals[i]) / (1 / [0.1, 0.05, 0.025][i+1] - 1 / [0.1, 0.05, 0.025][i]) for i in range(2)]
        say('(4) arg z = pi, F = j_*(p^*O(%d) (x) O_E(%dE)): |Z0| at |z| = 0.1, 0.05, 0.025: %s; rate d log|Z0| / d(1/|z|): %s'
            % (b, m, ['%.3e' % v for v in vals], ['%.3f' % v for v in rates]))
        assert (m == 1 and all(abs(v + 1) < 0.15 for v in rates)) or (m == 0 and all(v > -0.1 for v in rates))
with open(os.path.join(HERE, 'output', 'h2_meijer_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
