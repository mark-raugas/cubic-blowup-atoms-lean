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
"""Certified loop geometry for the plane blow-up (ball arithmetic): continue the six roots of P6 along the circle
sigma = r0 e^{i phi}, 0 <= phi <= 2 pi, r0 = 10^-4 (below the modulus 8.5e-4 of the complex zeros of disc P6), and
follow the direction psi(phi) = phi/3 (psi = 0 at phi = 0).
Certified: (1) along the circle the roots stay simple and nonzero, and the tracks end as X0 -> X+ -> X- -> X0 and
P0 -> P+ -> P- -> P0; (2) every direction arg(u' - u) of the row of the track u starting at X0 (u' another track or 0)
stays away from psi(phi): the least distance is printed.
The roots are enclosed by Smith's theorem: for approximate roots z_i (numpy) the discs D(z_i, 6 |P(z_i)| / prod |z_i - z_j|),
with sigma a ball covering an arc, are pairwise disjoint, so each holds exactly one root for every sigma on the arc;
consecutive arcs are linked when each disc meets exactly one disc of the next arc.
Writes output/loop_plane.txt.  Run: python -I loop_plane.py   (about a minute)."""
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
def coeffs(s):   # highest degree first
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
PI = arb.pi()
prev = None; track = None; start = None; perm = {}; minmarg = 1e9; worst = None
for k in range(NARC):
    a = 2 * PI * k / NARC; b = 2 * PI * (k + 1) / NARC
    ph = arb((a + b) / 2, ((b - a) / 2).upper())
    sb = acb(R0) * acb(0, ph).exp()
    m = complex(float(sb.real.mid()), float(sb.imag.mid()))
    zs = [acb(complex(z).real, complex(z).imag) for z in
          np.roots([1, 3, 3 - 48*m, 1 - 960*m, 768*m**2 - 2424*m, -(13056*m**2 + 2268*m), -4096*m**3 + 3456*m**2 - 729*m])]
    D = smith(sb, zs)
    if prev is None:
        D0 = D
        # at phi = 0 (sigma = r0 > 0): X0 is the root with the largest real part (it is real and positive)
        start = max(range(6), key=lambda i: float(D[i].real.mid())); track = start
    else:
        nxt = {}
        for i in range(6):
            hit = [j for j in range(6) if D[j].overlaps(prev[i])]
            if len(hit) != 1: raise RuntimeError('tracks not linked at arc %d' % k)
            nxt[i] = hit[0]
        if sorted(nxt.values()) != list(range(6)): raise RuntimeError('linking not bijective')
        track = nxt[track]
        perm = {i: nxt[perm.get(i, i)] for i in range(6)} if perm else nxt
    rot = acb(0, -ph / 3).exp()
    for j in range(7):
        if j == track: continue
        dv = (D[j] if j < 6 else acb(0)) - D[track]
        q = dv * rot
        if q.real > 0 and q.imag.contains(0): raise RuntimeError('direction meets psi at arc %d' % k)
        if q.real > 0:
            lo = abs(math.degrees(float((q.imag / q.real).atan().mid()))) - math.degrees(float((q.imag / q.real).atan().rad()))
        else:
            if q.real.contains(0) and q.imag.contains(0): raise RuntimeError('undecided at arc %d' % k)
            lo = 90.0     # Re <= 0 or Im != 0 with Re undecided: at least about 90 deg from psi
        if lo < minmarg: minmarg = lo; worst = (k, j)
    prev = D
# final linking back to the start discs
fin = {}
for i in range(6):
    hit = [j for j in range(6) if D0[j].overlaps(prev[i])]
    if len(hit) != 1: raise RuntimeError('loop not closed')
    fin[i] = hit[0]
end = fin[track]
def name(i, Dset):
    z = Dset[i]
    if z.imag.contains(0): return 'X0' if z.real > 0 else 'P0'
    ups = sorted([j for j in range(6) if Dset[j].imag > 0], key=lambda j: float(Dset[j].imag.mid()))
    los = sorted([j for j in range(6) if Dset[j].imag < 0], key=lambda j: -float(Dset[j].imag.mid()))
    if i in ups: return ['P+', 'X+'][ups.index(i)]
    return ['P-', 'X-'][los.index(i)]
permfull = {name(i, D0): name(fin[perm[i]], D0) for i in range(6)}
say('1. %d arcs of the circle |sigma| = 1e-4: roots simple and nonzero, tracks linked; permutation of the endpoints:' % NARC, permfull)
say('   the track starting at X0 ends at', name(end, D0))
say('2. least angle between psi(phi) = phi/3 and a direction of the row of that track (where the direction is within 90 deg):'
    ' %.3f deg (arc %d, partner %d)' % (minmarg, worst[0], worst[1]))
say('   time %.1f s' % (time.time() - T0))
with open(os.path.join(OUT, 'loop_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
