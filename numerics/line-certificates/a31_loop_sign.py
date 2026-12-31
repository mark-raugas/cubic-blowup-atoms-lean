# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""lem:bll-loops(3).  Along the clockwise circle s = r0 e^{-2 pi i a}, r0 = 1e-4,
the track u(a) starting at xi_+ is enclosed by Smith discs exactly as in
loop_cert.py in this folder (N = 200000 arcs, 80-bit balls, the same linking).
There the sign of f(a) = Im(u(a) e^{-i psi_w}), psi_w = pi/12, is certified + on an initial run of
arcs, - on a final run, and undecided on one run in between.  Here, on every arc of the undecided
run (with a margin of arcs on both sides), the derivative
    f'(a) = Im( u'(a) e^{-i psi_w} ),   u'(a) = -(dP/ds)(u, s) / (dP/dlambda)(u, s) * ds/da,
    ds/da = -2 pi i s,
is enclosed in ball arithmetic with u the Smith disc (as a box) and s the ball covering the arc.
If f' < 0 on the whole undecided run, f is strictly decreasing there, so it has exactly one zero
on the run: the sign changes exactly once, from + to -.
Also: the sign is certified nonzero on every arc outside the run (so no other change occurs).
Usage: python -I a31_loop_sign.py [N]"""
import math, cmath, sys, time
import numpy as np
from flint import arb, acb, ctx
ctx.prec = 80
PI = arb.pi()
def coeffs(s):
    return [acb(1), -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]
def npcoeffs(s):
    return [1, -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]
def horner(cs, z):
    v = acb(0)
    for c in cs: v = v*z + c
    return v
def discs(s_ball, s_mid):
    z = np.roots(npcoeffs(s_mid))
    zs = [acb(complex(v).real, complex(v).imag) for v in z]
    cs = coeffs(s_ball); out = []
    for i in range(7):
        den = acb(1)
        for j in range(7):
            if j != i: den *= (zs[i] - zs[j])
        Wi = horner(cs, zs[i]) / den
        out.append((complex(z[i]), float((abs(Wi) * 7).upper()) * (1 + 1e-12) + 1e-300))
    for i in range(7):
        for j in range(i + 1, 7):
            if abs(out[i][0] - out[j][0]) <= out[i][1] + out[j][1]: return None
    return out
def sball_circle(r0, sign, ta, tb):
    tm = (ta + tb) / 2; tr = (tb - ta) / 2
    s = acb(r0) * (acb(0, sign * 2) * PI * arb(tm, tr)).exp()
    return s, r0 * cmath.exp(sign * 2j * math.pi * tm)
def box(c, r): return acb(arb(c.real, r), arb(c.imag, r))
def label_at(s):
    z = np.roots(npcoeffs(s)); d = {}
    d['X0'] = z[np.argmax(z.real)]
    up = sorted([v for v in z if abs(v - 2j) < 0.5], key=abs); d['Spi'], d['Spo'] = up
    lo = sorted([v for v in z if abs(v + 2j) < 0.5], key=abs); d['Smi'], d['Smo'] = lo
    rest = [v for v in z if min(abs(v - d[k]) for k in d) > 1e-12]
    d['Xp'] = [v for v in rest if v.imag > 0][0]; d['Xm'] = [v for v in rest if v.imag < 0][0]
    return d
def link(prev, cur):
    perm = []
    for (c, r) in prev:
        hits = [j for j, (c2, r2) in enumerate(cur) if abs(c - c2) <= r + r2]
        if len(hits) != 1: return None
        perm.append(hits[0])
    if len(set(perm)) != 7: return None
    return [cur[j] for j in perm]
# dP/dlambda and dP/ds
def dPdl(s, z):
    cs = coeffs(s); n = 7; v = acb(0)
    for k, c in enumerate(cs[:-1]): v = v * z + c * (n - k)
    return v
def dPds(s, z):
    # d/ds of the coefficients (highest degree first)
    dc = [acb(0), acb(-16), 192*s, -(768*s**2 + 933), 1024*s**3 - 9392*s, 1296*s**2 - 6264, -1944*s, 2187*s**2 - 11664]
    return horner(dc, z)
T0 = time.time()
r0 = 1e-4; N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
d0 = label_at(r0); keys = list(d0); ix = keys.index('Xp')
psi = PI / 12; rot = (acb(0, 1) * (-psi)).exp()
signs = []; Dtrack = []; prev = None
for k in range(N):
    sb, sm = sball_circle(r0, -1, k / N, (k + 1) / N)
    D = discs(sb, sm)
    if D is None: raise RuntimeError('discs not disjoint at k=%d' % k)
    D = [min(D, key=lambda cr: abs(cr[0] - d0[key])) for key in keys] if prev is None else link(prev, D)
    if D is None: raise RuntimeError('linking failed at k=%d' % k)
    prev = D
    c, r = D[ix]; im = (box(c, r) * rot).imag
    signs.append(1 if im > 0 else (-1 if im < 0 else 0)); Dtrack.append((c, r))
und = [k for k, g in enumerate(signs) if g == 0]
assert und, 'no undecided arcs'
k1, k2 = und[0], und[-1]
assert und == list(range(k1, k2 + 1)), 'undecided arcs do not form one run'
assert all(g == 1 for g in signs[:k1]) and all(g == -1 for g in signs[k2 + 1:]), 'sign not + before / - after the run'
print('N = %d arcs; Xp-track sign of Im(u e^{-i psi_w}): + on arcs [0, %d), undecided on [%d, %d] (a in [%.7f, %.7f]), - on (%d, %d)'
      % (N, k1, k1, k2, k1 / N, (k2 + 1) / N, k2, N))
MARG = 50
fmax = None; dpl_min = None
for k in range(max(0, k1 - MARG), min(N, k2 + 1 + MARG)):
    sb, sm = sball_circle(r0, -1, k / N, (k + 1) / N)
    c, r = Dtrack[k]; u = box(c, r)
    dl = dPdl(sb, u)
    assert not dl.contains(0)
    dsda = acb(0, -2) * PI * sb
    du = -dPds(sb, u) / dl * dsda
    fp = (du * rot).imag
    up = float(fp.upper())
    fmax = up if fmax is None else max(fmax, up)
    if not fp < 0: raise RuntimeError('derivative sign undecided at arc %d: %s' % (k, fp.str(5)))
print("f'(a) < 0 certified on arcs [%d, %d] (the run plus %d arcs each side); max upper bound of f' = %.6f"
      % (max(0, k1 - MARG), min(N, k2 + 1 + MARG) - 1, MARG, fmax))
print('=> on the clockwise loop the sign of Im(u e^{-i psi_w}) on the Xp-track changes exactly once, from + to -,')
print('   at a unique a_* in [%.7f, %.7f]' % (k1 / N, (k2 + 1) / N))
print(' t = %.1f s' % (time.time() - T0))
