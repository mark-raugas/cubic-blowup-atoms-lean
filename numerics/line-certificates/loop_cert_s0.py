# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Interval certification (python-flint arb) of the reference geometry (S^0) of the line blow-up on [S0_LO, s_+):
pi/4 is not in the rows of Spi, Spo (eta^in_+, eta^out_+), and 3pi/4 is not in the row of Xp (xi_+). This is the
"further check" sweep in the proof of Lemma lem:bll-rootgeom (appendix sec:suppA-line-roots); no proof uses it. It replaces the slower
(S0) part of loop_cert.py.
Root enclosures: Smith's theorem for the monic P_s. For approximate roots z_i (midpoint, numpy) put
W_i = P_s(z_i)/prod_{j!=i}(z_i - z_j), evaluated in ball arithmetic with s a ball covering the whole parameter
interval; if the discs D(z_i, 7|W_i|) are pairwise disjoint, each contains exactly one root of P_s for every s in
the ball. Tracks are linked between consecutive intervals when each disc meets exactly one disc of the next one.
Directions arg(u' - u) are enclosed by arb's arg of a box containing the difference of two discs.
Adaptive intervals on [S0_LO, 2.79]; on the end piece [2.79, 2.8006], which contains s_+, the merging pair
Spo, Smo is enclosed as one component of two discs, which holds exactly two roots.
The printed minimum distances are certified lower bounds, rounded down to 3 decimals.
Usage: python -I loop_cert_s0.py [S0_LO]   (default 1e-4)"""
import math, cmath, sys, time
import numpy as np
from flint import arb, acb, ctx
ctx.prec = 80
PI = arb.pi()
def coeffs(s):   # P_s, highest degree first, s an acb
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
    """7 discs (centre complex, radius float upper bound), or None if not disjoint."""
    z = np.roots(npcoeffs(s_mid))
    # Newton polish at midpoint
    zs = [acb(complex(v).real, complex(v).imag) for v in z]
    cs = coeffs(s_ball)
    out = []
    for i in range(7):
        den = acb(1)
        for j in range(7):
            if j != i: den *= (zs[i] - zs[j])
        Wi = horner(cs, zs[i]) / den
        r = float((abs(Wi) * 7).upper()) * (1 + 1e-12) + 1e-300
        out.append((complex(z[i]), r))
    for i in range(7):
        for j in range(i + 1, 7):
            if abs(out[i][0] - out[j][0]) <= out[i][1] + out[j][1]: return None
    return out
def sball_circle(r0, sign, ta, tb):
    tm = (ta + tb) / 2; tr = (tb - ta) / 2
    t = arb(tm, tr)
    s = acb(r0) * (acb(0, sign * 2) * PI * t).exp()
    smid = r0 * cmath.exp(sign * 2j * math.pi * tm)
    return s, smid
def box(c, r):  # acb box containing the disc D(c, r)
    return acb(arb(c.real, r), arb(c.imag, r))
def angdist(d_c, d_r, ref):
    """lower bound (deg) of the distance mod 2pi between arg of every point of D(d_c, d_r) and ref (arb, radians)."""
    if abs(d_c) <= d_r * 1.000001: return 0.0
    w = box(d_c, d_r) * acb(0, -1).__mul__(ref).exp() if False else box(d_c, d_r) * (acb(0, 1) * (-ref)).exp()
    if w.real < 0: return 90.0           # certainly more than 90 deg away
    a = w.arg()                           # Re w not certainly negative: arg is safe unless the box meets the cut
    lo = abs(a).lower() if not a.contains(0) else arb(0)
    return float((lo * 180 / PI).lower())
def fl3(v):
    return math.floor(v * 1000) / 1000
def label_at(s):
    z = np.roots(npcoeffs(s)); d = {}
    d['X0'] = z[np.argmax(z.real)]
    up = sorted([v for v in z if abs(v - 2j) < 0.5], key=abs); d['Spi'], d['Spo'] = up
    lo = sorted([v for v in z if abs(v + 2j) < 0.5], key=abs); d['Smi'], d['Smo'] = lo
    rest = [v for v in z if min(abs(v - d[k]) for k in d) > 1e-12]
    d['Xp'] = [v for v in rest if v.imag > 0][0]; d['Xm'] = [v for v in rest if v.imag < 0][0]
    return d
def link(prev, cur):
    """prev, cur: lists of (c, r) in track order / root order; returns permutation of cur into track order."""
    perm = []
    for (c, r) in prev:
        hits = [j for j, (c2, r2) in enumerate(cur) if abs(c - c2) <= r + r2]
        if len(hits) != 1: return None
        perm.append(hits[0])
    if len(set(perm)) != 7: return None
    return [cur[j] for j in perm]
def run_circle(r0, sign, N):
    d0 = label_at(r0); keys = list(d0)
    tracks = []; prev = None; maxr = 0.0
    for k in range(N):
        sb, sm = sball_circle(r0, sign, k / N, (k + 1) / N)
        D = discs(sb, sm)
        if D is None: raise RuntimeError('discs not disjoint at k=%d' % k)
        if prev is None:
            D = [min(D, key=lambda cr: abs(cr[0] - d0[key])) for key in keys]
            assert len({id(x) for x in D}) == 7
        else:
            D = link(prev, D)
            if D is None: raise RuntimeError('linking failed at k=%d' % k)
        tracks.append(D); prev = D; maxr = max(maxr, max(r for c, r in D))
    return keys, tracks, maxr
def endmap(keys, tracks, r0):
    d0 = label_at(r0); last = tracks[-1]
    out = {}
    for i, key in enumerate(keys):
        c, r = last[i]
        hit = [k2 for k2 in keys if abs(d0[k2] - c) <= r + 1e-9]
        out[key] = hit[0] if len(hit) == 1 else hit
    return out
T0 = time.time()
# ---- (S0) on [S0_LO, s_+) ---------------------------------------------------------------------------------
S0_LO = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
print('=== (S0) on [%g, s_+)' % S0_LO)
splus = math.sqrt((256965 + math.sqrt(256965**2 + 4*32768*256)) / (2*32768))
d0 = label_at(S0_LO); keys = list(d0)
REF = {'Spi': PI / 4, 'Spo': PI / 4, 'Xp': 3 * PI / 4}
CONJ = {'Spi': 'Smi', 'Spo': 'Smo', 'Xp': 'Xm'}   # conjugate partner: direction exactly -90 deg (s < s_+, non-real)
def row_ok(D):
    for u in REF:
        i = keys.index(u); c, r = D[i]
        for j in range(7):
            if j != i and keys[j] != CONJ[u] and (D[j][1] + r) > 0.01 * abs(D[j][0] - c): return False
    return True
def row_min(D, mins, cl=None):
    for u in REF:
        i = keys.index(u); c, r = D[i]
        for j in range(7):
            if j == i: continue
            if keys[j] == CONJ[u]: continue   # conjugate pair: direction -90 deg exactly, 135 or 225 deg from REF
            mins[u] = min(mins[u], angdist(D[j][0] - c, D[j][1] + r, REF[u]))
        mins[u] = min(mins[u], angdist(-c, r, REF[u]))
prev = None; a = S0_LO; h = S0_LO * 1e-3; mins = {u: 1e9 for u in REF}; nint = 0
STOP = 2.79
while a < STOP and h > 1e-15:
    b = min(a + h, STOP)
    sb = acb(arb((a + b) / 2, (b - a) / 2)); sm = (a + b) / 2
    D = discs(sb, sm)
    if D is None: h /= 2; continue
    D = [min(D, key=lambda cr: abs(cr[0] - d0[key])) for key in keys] if prev is None else link(prev, D)
    if D is None or not row_ok(D): h /= 2; continue
    row_min(D, mins); prev = D; a = b; nint += 1; h *= 1.25
    if nint % 20000 == 0: print('   ... s = %.9f, intervals %d, h = %.2e, mins %s' % (a, nint, h, {k: round(v, 2) for k, v in mins.items()}), flush=True)
print('  covered [%g, %.9f] with %d intervals; certified min distances (deg): %s' % (S0_LO, a, nint, {k: fl3(v) for k, v in mins.items()}))
# end piece [2.79, 2.8006] (contains s_+): Smith's theorem with the two near-coincident roots replaced by the
# points m +- i*delta (any distinct points are allowed); the two discs then form one component, which holds exactly
# two roots; the other five discs must be disjoint from it and from each other.
delta = 1e-3; a0 = a; nE = 0; m2 = {u: 1e9 for u in REF}; END = 2.8006; W = 2e-5
pairkeys = None
while a < END:
    b = min(a + W, END); sb = acb(arb((a + b) / 2, (b - a) / 2)); sm = (a + b) / 2
    z = list(np.roots(npcoeffs(sm)))
    z.sort(key=lambda v: abs(v - (-1.43)))
    m = (z[0] + z[1]).real / 2
    pts = [complex(m, delta), complex(m, -delta)] + z[2:]
    zs = [acb(v.real, v.imag) for v in pts]; cs = coeffs(sb); Dd = []
    for i_ in range(7):
        den = acb(1)
        for j in range(7):
            if j != i_: den *= (zs[i_] - zs[j])
        Dd.append((pts[i_], float((abs(horner(cs, zs[i_]) / den) * 7).upper())))
    C = (complex(m, 0), delta + max(Dd[0][1], Dd[1][1]))
    rest = Dd[2:]
    ok = all(abs(C[0] - c) > C[1] + r for c, r in rest) and all(abs(rest[x][0] - rest[y][0]) > rest[x][1] + rest[y][1] for x in range(5) for y in range(x + 1, 5))
    if not ok: raise RuntimeError('end piece failed at %g' % a)
    # link: at the first step, the pair must be the tracks Spo, Smo of the main run
    if pairkeys is None:
        pairkeys = [k for k, (c, r) in zip(keys, prev) if abs(c - C[0]) <= r + C[1]]
        other = {k: [j for j, (c2, r2) in enumerate(rest) if abs(c - c2) <= r + r2] for k, (c, r) in zip(keys, prev) if k not in pairkeys}
        assert all(len(v) == 1 for v in other.values()), other
        omap = {k: v[0] for k, v in other.items()}
        print('  end piece: the merging pair is', pairkeys)
        cur = {k: rest[omap[k]] for k in omap}
    else:
        new = {}
        for k, (c, r) in cur.items():
            hit = [j for j, (c2, r2) in enumerate(rest) if abs(c - c2) <= r + r2]
            assert len(hit) == 1; new[k] = rest[hit[0]]
        cur = new
    DE = dict(cur); DE['Spo'] = C; DE['Smo'] = C
    Dl = [DE[k] for k in keys]
    row_min(Dl, m2)
    a = b; nE += 1
print('  end piece [%.4f, %.4f] (%d intervals, delta = %g): certified min distances (deg): %s' % (a0, END, nE, delta, {k: fl3(v) for k, v in m2.items()}))
print('  overall (S0) on [%g, s_+): %s' % (S0_LO, {k: fl3(min(mins[k], m2[k])) for k in REF}))
print(' t = %.1f s' % (time.time() - T0))
