# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Interval certification (python-flint arb) of root conditions of the line blow-up:
  (L) Lemma lem:bll-loops at r0 = 1e-4 (ccw and cw circles), and the reverse-loop bookkeeping of lem:bll-zero(4);
  (Sr0) the standing Stokes geometry (S)_{r0} at the single point s = r0, and 15 deg in the window Theta_{r0};
  (S0) the reference geometry on [S0_LO, s_+): pi/4 not in the rows of Spi, Spo, 3pi/4 not in the row of Xp.
      This part is slow; the sweep of (S0) quoted in the paper is loop_cert_s0.py (adaptive steps, and the
      merging pair near s_+ enclosed as one two-root component).
Root enclosures: Smith's theorem for the monic P_s. For approximate roots z_i (midpoint, numpy) put
W_i = P_s(z_i)/prod_{j!=i}(z_i - z_j), evaluated in ball arithmetic with s a ball covering the whole parameter
interval; if the discs D(z_i, 7|W_i|) are pairwise disjoint, each contains exactly one root of P_s for every s in
the ball. Tracks are linked between consecutive intervals when each disc meets exactly one disc of the next one.
Directions arg(u' - u) are enclosed by arb's arg of a box containing the difference of two discs.
Usage: python -I loop_cert.py [S0_LO] [N]"""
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
def angdist_float_sanity(): pass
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
r0 = 1e-4; N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
print('=== (L) Lemma loops at r0 = 1e-4, N = %d intervals per loop' % N)
keys, tr, maxr = run_circle(r0, +1, N)
print(' ccw: max disc radius %.2e; end map %s' % (maxr, endmap(keys, tr, r0)))
ref = PI / 4
for key in ('X0', 'Spi'):
    i = keys.index(key); m = 1e9
    for D in tr:
        c, r = D[i]
        for j in range(7):
            if j == i: continue
            m = min(m, angdist(D[j][0] - c, D[j][1] + r, ref))
        m = min(m, angdist(-c, r, ref))
    print(' ccw: %s-track row: certified min distance of its directions from pi/4 >= %.3f deg' % (key, m))
psi = PI / 12
keys, tr, maxr = run_circle(r0, -1, N)
print(' cw: max disc radius %.2e; end map %s' % (maxr, endmap(keys, tr, r0)))
rot = (acb(0, 1) * (-psi)).exp()
ix = keys.index('Xp')
first = None; signs = []
for k, D in enumerate(tr):
    c, r = D[ix]; im = (box(c, r) * rot).imag
    sg = 1 if im > 0 else (-1 if im < 0 else 0); signs.append(sg)
    if sg != signs[0] and first is None: first = k
nchg = sum(1 for a, b in zip(signs, signs[1:]) if a != b)
print(' cw: Xp-track: sign of Im(u e^{-i psi}) at start %d; first non-certain/changed interval k = %s (t ~ %.4f); sign changes/uncertain transitions %d; final sign %d'
      % (signs[0], first, first / N, nchg, signs[-1]))
mrec = 1e9; mrow = 1e9
for D in tr[first:]:
    c, r = D[ix]
    mrec = min(mrec, 90 - angdist(c, r, psi) if False else None or mrec)
# recessiveness: max |arg(u e^{-i psi})| over t >= t_first, as an upper bound
mx = 0.0
for D in tr[first:]:
    c, r = D[ix]
    a = (box(c, r) * rot).arg()
    mx = max(mx, float((abs(a) * 180 / PI).upper()))
print(' cw: after entry, |arg(u e^{-i psi})| <= %.3f deg, i.e. Re(u e^{-i psi}) >= %.4f |u|' % (mx, math.cos(math.radians(mx))))
for D in tr[first:]:
    c, r = D[ix]
    for j in range(7):
        if j == ix: continue
        mrow = min(mrow, angdist(D[j][0] - c, D[j][1] + r, psi))
    mrow = min(mrow, angdist(-c, r, psi))
print(' cw: after entry, directions of the Xp-track row stay >= %.3f deg from psi' % mrow)
far = {}
for j, key in enumerate(keys):
    if j == ix: continue
    far[key] = round(min(angdist(D[j][0], D[j][1], psi) for D in tr), 3)
print(' cw: other tracks, certified min angular distance from the ray e^{i psi} R_>0:', far)
print(' t = %.1f s' % (time.time() - T0))
# ---- (Sr0): standing geometry at s = r0 exactly ---------------------------------------------------------
print('=== (Sr0) Stokes geometry at s = r0')
sb = acb(r0); D = discs(sb, r0)
lab = label_at(r0)
DD = {k: min(D, key=lambda cr: abs(cr[0] - lab[k])) for k in lab}
DD['0'] = (0j, 0.0)
def dirball(a, b):   # enclosure (deg, arb) of arg(DD[b] - DD[a])
    c = DD[b][0] - DD[a][0]; r = DD[b][1] + DD[a][1]
    return box(c, r).arg() * 180 / PI
def show_row(u):
    out = []
    for v in DD:
        if v == u: continue
        a = dirball(u, v); out.append((v, float(a.mid()), float(a.rad())))
    return sorted(out, key=lambda x: x[1])
for u in ('Xp', 'Spi', 'Spo', 'X0'):
    print('  row of %s: %s' % (u, [(v, round(m, 4), '%.1e' % r) for v, m, r in show_row(u)]))
print('  Im parts: Xp %.6f  Spi %.6f  Spo %.6f (regime A iff Im Xp < Im Spi)' % (lab['Xp'].imag, lab['Spi'].imag, lab['Spo'].imag))
ties = []
for a_ in DD:
    for b_ in DD:
        if a_ < b_:
            x = dirball(a_, b_); ties.append((a_, b_, x))
tmod = sorted((float(x.mid()) % 180, float(x.rad())) for a_, b_, x in ties if not (a_ == '0' and b_ == 'X0') and not (a_ == 'X0' and b_ == '0'))
print('  slope ties arg(u - u\') mod 180 (deg), (0,X0) excluded (tie at 0/180 exactly):', [(round(t, 4), '%.0e' % r) for t, r in tmod])
print('  Re-coincidence angles (tie + 90 mod 180):', sorted(round((t + 90) % 180, 4) for t, r in tmod))
print(' t = %.1f s' % (time.time() - T0))
# ---- (S0) on [S0_LO, s_+) ---------------------------------------------------------------------------------
S0_LO = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
print('=== (S0) on [%g, s_+)' % S0_LO)
splus = math.sqrt((256965 + math.sqrt(256965**2 + 4*32768*256)) / (2*32768))
d0 = label_at(S0_LO); keys = list(d0)
REF = {'Spi': PI / 4, 'Spo': PI / 4, 'Xp': 3 * PI / 4}
def row_ok(D):
    for u in REF:
        i = keys.index(u); c, r = D[i]
        for j in range(7):
            if j != i and (D[j][1] + r) > 0.004 * abs(D[j][0] - c): return False
    return True
def row_min(D, mins, cl=None):
    for u in REF:
        i = keys.index(u); c, r = D[i]
        for j in range(7):
            if j == i: continue
            if cl is not None and {keys[i], keys[j]} == set(cl): continue   # conjugate pair: direction -90 exactly
            mins[u] = min(mins[u], angdist(D[j][0] - c, D[j][1] + r, REF[u]))
        mins[u] = min(mins[u], angdist(-c, r, REF[u]))
prev = None; a = S0_LO; h = S0_LO * 1e-3; mins = {u: 1e9 for u in REF}; nint = 0
STOP = splus - 1e-7
while a < STOP and h > 1e-15:
    b = min(a + h, STOP)
    sb = acb(arb((a + b) / 2, (b - a) / 2)); sm = (a + b) / 2
    D = discs(sb, sm)
    if D is None: h /= 2; continue
    D = [min(D, key=lambda cr: abs(cr[0] - d0[key])) for key in keys] if prev is None else link(prev, D)
    if D is None or not row_ok(D): h /= 2; continue
    row_min(D, mins); prev = D; a = b; nint += 1; h *= 1.25
    if nint % 2000 == 0: print('   ... s = %.9f, intervals %d, h = %.2e, mins %s' % (a, nint, h, {k: round(v, 2) for k, v in mins.items()}), flush=True)
print('  covered [%g, %.9f] with %d intervals; certified min distances (deg): %s' % (S0_LO, a, nint, {k: round(v, 3) for k, v in mins.items()}))
# end piece [a, s_+]: Smith discs, allowing the two discs of the colliding pair to form one component
sb = acb(arb((a + splus + 1e-9) / 2, (splus + 1e-9 - a) / 2)); sm = (a + splus) / 2
z = np.roots(npcoeffs(sm)); zs = [acb(complex(v).real, complex(v).imag) for v in z]; cs = coeffs(sb)
Dend = []
for i in range(7):
    den = acb(1)
    for j in range(7):
        if j != i: den *= (zs[i] - zs[j])
    Dend.append((complex(z[i]), float((abs(horner(cs, zs[i]) / den) * 7).upper())))
# identify the tracks by nearest centre
lab = {}
for k, (c, r) in zip(keys, prev):
    lab[k] = min(range(7), key=lambda j: abs(Dend[j][0] - c))
pair = [k for k in keys if any(abs(Dend[lab[k]][0] - Dend[lab[k2]][0]) <= Dend[lab[k]][1] + Dend[lab[k2]][1] for k2 in keys if k2 != k)]
print('  end piece [%.9f, s_+ + 1e-9]: overlapping discs:', pair, ' max radius %.2e' % max(r for c, r in Dend) % a)
# component check: the pair's union is disjoint from the other discs
others_ok = all(abs(Dend[lab[k]][0] - Dend[lab[k2]][0]) > Dend[lab[k]][1] + Dend[lab[k2]][1]
                for k in keys for k2 in keys if k < k2 and not (k in pair and k2 in pair))
print('  the pair forms one component disjoint from the others (Smith: it holds exactly two roots):', others_ok)
if set(pair) == {'Spo', 'Smo'} and others_ok:
    # enclose each member of the pair by the union, i.e. by a disc around the centre of the union
    c1, r1 = Dend[lab['Spo']]; c2, r2 = Dend[lab['Smo']]
    cm = (c1 + c2) / 2; rm = abs(c1 - c2) / 2 + max(r1, r2)
    DE = [Dend[lab[k]] for k in keys]
    DE[keys.index('Spo')] = (cm, rm); DE[keys.index('Smo')] = (cm, rm)
    m2 = {u: 1e9 for u in REF}; row_min(DE, m2, cl=('Spo', 'Smo'))
    print('  end piece certified min distances (deg), pair direction -90 exactly:', {k: round(v, 3) for k, v in m2.items()})
print(' t = %.1f s' % (time.time() - T0))
