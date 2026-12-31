# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Certified loop geometry for the Psi-equivariance of the zero block of Bl_P X (ball arithmetic).

Along sigma = r0 e^{i phi}, 0 <= phi <= 2 pi, r0 = 10^-4, follow the direction psi(phi) = PSI0 + phi/3, PSI0 = 30 deg.
Certified: (1) the roots of P6 stay simple and nonzero (Smith discs, as in ../loop_plane.py); (2) psi(phi) is
admissible for the 0-row along the whole loop: no track u satisfies arg u = psi(phi), and the least angular distance
between psi(phi) and arg u(phi) over all tracks is printed; (3) at sigma = r0: 0 < PSI0 < arg X+ (so A_0(PSI0) is the
class space of pi^* A_X, lemma lem:blpl-zero), the end ray PSI0 + 120 deg lies in (-90 deg, arg X+ + 90 deg) (the sector
of lemma lem:blpl-zero(1)), and Re(X+ e^{-i(PSI0 + 120 deg)}) > 0 (Z(O(-H)) is recessive along the end ray).
Writes output/loop_psi.txt.  Run: python -I loop_psi.py   (a few seconds)."""
import os, time, math
import numpy as np
from flint import arb, acb, ctx, fmpq

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
T0 = time.time()
ctx.prec = 64
R0 = arb(fmpq(1, 10**4)); NARC = int(os.environ.get('NARC', '20000'))
PI = arb.pi(); PSI0 = PI / 6
def coeffs(s):
    return [s * 0 + 1, s * 0 + 3, 3 - 48*s, 1 - 960*s, 768*s**2 - 2424*s, -(13056*s**2 + 2268*s), -4096*s**3 + 3456*s**2 - 729*s]
def smith(sb, zs):
    cs = coeffs(sb); out = []
    for i in range(6):
        den = acb(1)
        for j in range(6):
            if j != i: den *= zs[i] - zs[j]
        v = acb(0)
        for c in cs: v = v * zs[i] + c
        rad = (abs(v / den) * 6).upper()
        out.append(acb(arb(zs[i].real, rad), arb(zs[i].imag, rad)))
    for i in range(6):
        if out[i].overlaps(acb(0)): raise RuntimeError('a root disc contains 0')
        for j in range(i + 1, 6):
            if out[i].overlaps(out[j]): raise RuntimeError('discs overlap')
    return out
def angle_from_positive_axis(q):
    """lower bound (deg) for |arg q| when Re q > 0; 90 if Re q <= 0 is not excluded but Im q != 0 or Re q < 0"""
    if q.real > 0:
        at = (q.imag / q.real).atan()
        return abs(math.degrees(float(at.mid()))) - math.degrees(float(at.rad()))
    if q.real.contains(0) and q.imag.contains(0): raise RuntimeError('undecided')
    return 90.0
prev = None; minmarg = 1e9; worst = None
for k in range(NARC):
    a = 2 * PI * k / NARC; b = 2 * PI * (k + 1) / NARC
    ph = arb((a + b) / 2, ((b - a) / 2).upper())
    sb = acb(R0) * acb(0, ph).exp()
    m = complex(float(sb.real.mid()), float(sb.imag.mid()))
    zs = [acb(complex(z).real, complex(z).imag) for z in
          np.roots([1, 3, 3 - 48*m, 1 - 960*m, 768*m**2 - 2424*m, -(13056*m**2 + 2268*m), -4096*m**3 + 3456*m**2 - 729*m])]
    D = smith(sb, zs)
    if prev is not None:
        for i in range(6):
            if len([j for j in range(6) if D[j].overlaps(prev[i])]) != 1: raise RuntimeError('tracks not linked at arc %d' % k)
    rot = acb(0, -(PSI0 + ph / 3)).exp()
    for j in range(6):
        q = D[j] * rot
        if q.real > 0 and q.imag.contains(0): raise RuntimeError('0-row direction meets psi at arc %d' % k)
        lo = angle_from_positive_axis(q)
        if lo < minmarg: minmarg = lo; worst = (k, j)
    prev = D
say('1. %d arcs of |sigma| = 1e-4: roots simple, nonzero and linked' % NARC)
say('2. psi(phi) = 30 deg + phi/3 is admissible for the 0-row along the loop; least angle to a direction arg u: %.3f deg'
    ' (arc %d)' % (minmarg, worst[0]))
# 3. at sigma = r0
sb = acb(R0)
zs = [acb(complex(z).real, complex(z).imag) for z in np.roots([float(c.real.mid()) for c in coeffs(sb)])]
D = smith(sb, zs)
up = sorted([d for d in D if d.imag > 0], key=lambda d: float(d.imag.mid()))
Xp = up[-1]                                     # Im X+ > Im P+ > 0 (lemma lem:blpl-rootgeom (L))
argXp = Xp.arg()
endray = PSI0 + 2 * PI / 3
say('3. at sigma = r0: arg X+ in', argXp * 180 / PI, 'deg; PSI0 < arg X+:', bool(PSI0 < argXp),
    '; end ray 150 deg < arg X+ + 90 deg:', bool(endray < argXp + PI / 2),
    '; Re(X+ e^{-i 150 deg}) =', (Xp * acb(0, -endray).exp()).real, '> 0:', bool((Xp * acb(0, -endray).exp()).real > 0))
say('   time %.1f s' % (time.time() - T0))
with open(os.path.join(OUT, 'loop_psi.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
