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
"""The two-variable frame, the cusp and the cut for Bl_l Y (Y a smooth cubic threefold, l a line).

 1. The Gram matrix of the six classical products x^a H^b (a <= 2, b <= 1) on Bl_l Y, int_{Bl_l Y} = int_B L . (-),
    and its determinant (exact; the frame lemma of the satellite plane).
 2. The cusp at s_c = (13 sqrt13 - 46)/27: P_{s_c}(lam) = (lam - lam_c)^2 Q(lam) exactly, with Q(lam_c) != 0 and
    disc Q != 0, and the factors of disc_lam P_s other than 27s^2 + 92s - 3 do not vanish at s_c, which is a simple
    zero of that factor (so the discriminant vanishes to order exactly 3).
 3. At s = s_c + 0.005, in ball arithmetic: every direction arg(u' - u) of the spectrum {0} u {P_s = 0}; the only one
    in [45, 135] degrees is 90 = arg(zeta_+ - zeta_-), and the rows of eta_+, xi_0 and 0 lie within 1 degree of 0 or
    180.
 4. The cut of the satellite plane (numerical, a grid of the disc |s| <= s_*): the two eigenvalues of C(s) near -1
    (the roots of P_s near -1, shifted by -2s) have real part <= -3/4 and the four others modulus <= 1/4.
Writes output/frame_lineY.txt.  Run: python -I frame_lineY.py (about a minute)."""
import os
import sys
import numpy as np
import sympy as sp
from flint import arb, acb, acb_poly, ctx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ringY as R  # noqa: E402

OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


# 1. the Gram matrix of x^a H^b
mons = [(a, b) for b in range(2) for a in range(3)]


def cls(a, b):
    return R.mul(R.power(R.X_, a), R.power(R.H_, b))


G = sp.Matrix(6, 6, lambda i, j: sp.Rational(str(R.integral(R.mul(R.L_, R.mul(cls(*mons[i]), cls(*mons[j])))))))
say('1. Gram matrix of x^a H^b, (a, b) in', mons, ':', G.tolist())
say('   determinant:', G.det())

# 2. the cusp
s, lam = sp.symbols('s lam')
P = lam**4 + (2 - 12*s)*lam**3 + (48*s**2 - 142*s + 1)*lam**2 - 2*s*(32*s**2 + 164*s + 117)*lam - 27*s*(s + 4)
sc = (13*sp.sqrt(13) - 46) / 27
lc = -(35 + 13*sp.sqrt(13)) / 54
q, r = sp.div(sp.Poly(sp.expand(P.subs(s, sc)), lam), sp.Poly(sp.expand((lam - lc)**2), lam))
Q = sp.expand(q.as_expr())
say('2. P_{s_c} = (lam - lam_c)^2 Q, remainder', sp.simplify(r.as_expr()), '; Q =', Q)
say('   Q(lam_c) =', sp.nsimplify(sp.simplify(Q.subs(lam, lc))), '=', sp.N(Q.subs(lam, lc), 12),
    '; disc Q =', sp.nsimplify(sp.simplify(sp.discriminant(Q, lam))), '=', sp.N(sp.discriminant(Q, lam), 12))
say('   roots of Q:', [sp.N(t, 10) for t in sp.solve(Q, lam)])
d = sp.factor(sp.discriminant(P, lam))
say('   disc_lam P_s =', d, '; at s_c: s =', sp.N(sc, 10), ', 128 s - 1 =', sp.N(128*sc - 1, 10),
    '; disc of 27s^2 + 92s - 3 =', sp.discriminant(27*s**2 + 92*s - 3, s))

# 3. the rows at s_c + 0.005, in ball arithmetic
ctx.prec = 200
sb = (arb(13).sqrt() * 13 - 46) / 27 + arb('0.005')
S = acb(sb)
pol = acb_poly([-27 * S * (S + 4), -2 * S * (32 * S * S + 164 * S + 117), 48 * S * S - 142 * S + 1, 2 - 12 * S, acb(1)])
rts = pol.roots()
spec = list(rts) + [acb(0)]
names = []
for u in spec:
    if abs(float(u.real.mid())) < 1e-30 and abs(float(u.imag.mid())) < 1e-30:
        names.append('0')
    elif u.imag.contains(0):
        names.append('xi_0' if float(u.real.mid()) > 0 else 'eta_+')
    else:
        names.append('zeta_+' if float(u.imag.mid()) > 0 else 'zeta_-')
PI = arb.pi()
say('3. s = s_c + 0.005: spectrum', [(n, complex(float(u.real.mid()), float(u.imag.mid()))) for n, u in zip(names, spec)])
inside = []
for i, u in enumerate(spec):
    degs = []
    for j, v in enumerate(spec):
        if i == j:
            continue
        dv = v - u
        if dv.imag.contains(0) and not dv.real.contains(0):
            # a real difference (the imaginary parts of the real roots are exact zeros up to the enclosure)
            a = arb(0) if float(dv.real.mid()) > 0 else arb(180)
            degs.append(a)
        else:
            a = dv.arg() * 180 / PI
            degs.append(a)
    deg_f = []
    for a in degs:
        x = float(a.mid()) % 360
        deg_f.append(x)
        lo, hi = (a - 45), (135 - a)
        if not (lo < 0 or hi < 0):
            inside.append((names[i], a.str(6)))
    near = all(min(abs(x), abs(x - 180), abs(x - 360)) < 1 for x in deg_f)
    say('   row of %-6s: directions (deg, mod 360):' % names[i], ['%.4f' % x for x in deg_f],
        '; within 1 deg of 0 or 180:', near)
say('   directions in [45, 135]:', inside)

# 4. the cut
sstar = 5e-4
worst_eta, worst_other = -9.0, 0.0
for rr in np.linspace(1e-9, sstar, 200):
    for ph in np.linspace(0, 2 * np.pi, 721):
        sv = rr * np.exp(1j * ph)
        u = np.roots([1, 2 - 12*sv, 48*sv**2 - 142*sv + 1, -2*sv*(32*sv**2 + 164*sv + 117), -27*sv*(sv + 4)])
        v = np.concatenate([u, [0]]) - 2 * sv
        near1 = v[np.abs(v + 1) < 0.5]
        far = v[np.abs(v + 1) >= 0.5]
        assert len(near1) == 2
        worst_eta = max(worst_eta, float(near1.real.max()))
        worst_other = max(worst_other, float(np.abs(far).max()))
say('4. |s| <= %g (grid 200 x 721): max Re of the two eigenvalues of C(s) near -1: %.4f; max modulus of the others: %.4f'
    % (sstar, worst_eta, worst_other))

OD = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
os.makedirs(OD, exist_ok=True)
with open(os.path.join(OD, 'frame_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(OUT) + '\n')
