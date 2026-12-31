# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Certified root geometry for the crossing of Lemma lem:bll-crossing (the path certificate of its parts (1)-(3)):
the track of X_+ and the track of S^in_+ (xi_+ and eta^in_+ in the paper), continued from s = r0 = 1e-4 to the
zero s_c of q_6 near -0.0096765 i, meet there without branching, and a small loop around s_c exchanges the slope
order of the pair twice.

Path (all in the s-plane):
  (I)   the real segment [r0, R1], R1 = 19/2500 = 0.0076;
  (II)  the clockwise arc |s| = R1 from arg s = 0 to arg s = -pi/2;
  (III) the counterclockwise circle |s - c0| = RC, c0 = -0.0096765 i, RC = 0.0020765, from arg = pi/2 (that is,
        from s = -R1 i, the end of (II)) once around.
Root enclosures: Smith's theorem for the monic P_s with s a ball covering a parameter interval (as in
loop_cert.py); tracks linked between consecutive intervals. Differences of two root discs are formed in ball
arithmetic (acb boxes around the double-precision centres), so all directions and signs below are certified;
the float comparisons used for disjointness and linking carry a relative safety factor 1 + 1e-9.
X, S denote the tracks of X_+ = xi_+ and S^in_+ = eta^in_+; psi is psi_m of the lemma.
Checks (each one asserted):
  (a) along (I)-(III), every direction arg(u' - u) of the rows of the two tracks, u' another root or 0, except the
      two mutual directions arg(S - X), arg(X - S), stays at least MARGIN away from psi = pi/36 (5 degrees);
      no disc contains 0;
  (a') Lemma lem:bll-crossing(2): on every interval of (I)-(II), Im((S - X) e^{-i psi}) > 0 is certified (an
      uncertain sign counts as a failure), so arg(S - X) != psi (row of X admissible); and arg(X - S) stays at
      least MARGIN away from psi (row of S admissible);
  (b) at s = r0 the two rows have no direction in [psi, pi/4];
  (c) Lemma lem:bll-crossing(3): on (III) the end map of the tracks is the identity; the intervals fall into five
      consecutive runs, Im((S - X) e^{-i psi}) certified > 0, uncertain (J_1), certified < 0, uncertain (J_2),
      certified > 0; on every interval of J_1, Re((S - X) e^{-i psi}) < 0 is certified (so arg(S - X) != psi:
      the row of X is admissible across J_1), and on every interval of J_2, Re((S - X) e^{-i psi}) > 0 (so
      arg(X - S) != psi: the row of S is admissible across J_2);
  (d) the closed disc |s - c0| <= RC contains exactly one point of Sigma (zeros of s(s^2-16) q4(s) q6(s)), the
      zero s_c of q6, enclosed exactly; it is a simple zero of q6, and P_{s_c} has one double root (numerically).
The printed lower bounds are rounded down.
Usage: python -I a30_crossing_path.py [N]   (N intervals per unit of path parameter; default 2000)."""
import math, cmath, sys, time
import numpy as np
from flint import arb, acb, ctx, fmpz_poly, acb_poly
ctx.prec = 96
PI = arb.pi()
PSI = PI / 36
MARGIN_DEG = 30.0
SAFE = 1 + 1e-9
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
            if abs(out[i][0] - out[j][0]) <= (out[i][1] + out[j][1]) * SAFE: return None
    return out
def box(c, r): return acb(arb(c.real, r), arb(c.imag, r))
def dball(Dj, Di):
    """acb enclosure of all differences u_j - u_i with u_j, u_i in the discs Dj, Di (formed in ball arithmetic)."""
    return box(Dj[0], Dj[1]) - box(Di[0], Di[1])
def angdist(w, ref):
    """certified lower bound (deg) of the distance mod 2pi of arg(w), w in the acb box, from ref."""
    w = w * (acb(0, 1) * (-ref)).exp()
    if w.real.contains(0) and w.imag.contains(0): return 0.0
    if w.real < 0: return 90.0
    a = w.arg()
    lo = abs(a).lower() if not a.contains(0) else arb(0)
    return float((lo * 180 / PI).lower())
def floor_to(v, d):
    """v rounded down to d decimals (printed lower bounds stay lower bounds)."""
    return math.floor(v * 10**d) / 10**d
def sgn(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)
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
        hits = [j for j, (c2, r2) in enumerate(cur) if abs(c - c2) <= (r + r2) * SAFE]
        if len(hits) != 1: return None
        perm.append(hits[0])
    if len(set(perm)) != 7: return None
    return [cur[j] for j in perm]
R0 = arb(1) / 10000; R1 = arb(19) / 2500
C0 = acb(0, -arb(96765) / 10**7); RC = arb(20765) / 10**7
def seg_ball(piece, ta, tb):
    """s-ball covering the piece of path for parameter t in [ta, tb] (t in [0,1] on each piece)."""
    t = arb((ta + tb) / 2, (tb - ta) / 2); tm = (ta + tb) / 2
    if piece == 1:
        s = acb(R0 + (R1 - R0) * t); sm = float(R0.mid()) + (float(R1.mid()) - float(R0.mid())) * tm
    elif piece == 2:
        s = acb(R1) * (acb(0, -1) * PI / 2 * t).exp(); sm = float(R1.mid()) * cmath.exp(-1j * math.pi / 2 * tm)
    else:
        s = C0 + acb(RC) * (acb(0, 1) * (PI / 2 + 2 * PI * t)).exp()
        sm = complex(C0.real.mid(), C0.imag.mid()) + float(RC.mid()) * cmath.exp(1j * (math.pi / 2 + 2 * math.pi * tm))
    return s, complex(sm)
def fine(D, keys):
    """angular resolution: for the rows of Xp and Spi, r_i + r_j <= 0.02 |c_i - c_j| (about 1.2 deg), also vs 0."""
    for u in ('Xp', 'Spi'):
        i = keys.index(u); c, r = D[i]
        if r > 0.02 * abs(c): return False
        for j in range(7):
            if j != i and D[j][1] + r > 0.02 * abs(D[j][0] - c): return False
    return True
def run(N):
    """adaptive: each piece is cut into N (4N for the loop) intervals, bisected until the Smith discs are disjoint
    and link uniquely to those of the previous interval."""
    lab = label_at(float(R0.mid())); keys = list(lab)
    prev = None; out = {1: [], 2: [], 3: []}; maxr = 0
    for piece, n in ((1, N), (2, N), (3, 4 * N)):
        stack = [(k / n, (k + 1) / n) for k in range(n - 1, -1, -1)]
        while stack:
            ta, tb = stack.pop()
            sb, sm = seg_ball(piece, ta, tb)
            D = discs(sb, sm)
            if D is not None:
                if prev is None:
                    D = [min(D, key=lambda cr: abs(cr[0] - lab[key])) for key in keys]
                else:
                    D = link(prev, D)
            if D is not None and not fine(D, keys): D = None
            if D is None:
                if tb - ta < 1e-12: raise RuntimeError('subdivision failed: piece %d t %.6g' % (piece, ta))
                tm = (ta + tb) / 2; stack.append((tm, tb)); stack.append((ta, tm)); continue
            for c, r in D:
                if abs(c) <= r * SAFE: raise RuntimeError('a disc contains 0: piece %d t %.6g' % (piece, ta))
            out[piece].append(D); prev = D; maxr = max(maxr, max(r for c, r in D))
    return keys, out, maxr
T0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
keys, tr, maxr = run(N)
ix, isp = keys.index('Xp'), keys.index('Spi')
print('tracks certified along (I)-(III), %d + %d + %d intervals, max disc radius %.2e, no disc contains 0'
      % (len(tr[1]), len(tr[2]), len(tr[3]), maxr))
# (a)
mins = {}
for piece in (1, 2, 3):
    for D in tr[piece]:
        for i in (ix, isp):
            c, r = D[i]
            for j in range(7):
                if j == i or {i, j} == {ix, isp}: continue
                key = (piece, keys[i], keys[j])
                mins[key] = min(mins.get(key, 1e9), angdist(dball(D[j], D[i]), PSI))
            key = (piece, keys[i], '0')
            mins[key] = min(mins.get(key, 1e9), angdist(-box(c, r), PSI))
worst = min(mins.values())
print('(a) min certified distance from psi = 5 deg of the directions of the rows of Xp, Spi (mutual excluded): %.3f deg'
      % floor_to(worst, 3))
for piece in (1, 2, 3):
    w = min((v, k) for k, v in mins.items() if k[0] == piece)
    print('    piece %d: %.3f deg (%s vs %s)' % (piece, floor_to(w[0], 3), w[1][1], w[1][2]))
assert worst >= MARGIN_DEG
# (a') Lemma (2): on (I)-(II), Im((S - X) e^{-i psi}) > 0 certified on every interval; arg(X - S) far from psi
rot = (acb(0, 1) * (-PSI)).exp()
m_sp = min(angdist(dball(D[ix], D[isp]), PSI) for piece in (1, 2) for D in tr[piece])
sg = [sgn((dball(D[isp], D[ix]) * rot).imag) for piece in (1, 2) for D in tr[piece]]
npos, nneg, nunc = sg.count(1), sg.count(-1), sg.count(0)
print("(a') on (I)-(II): Im((S - X) e^{-i psi}) certified > 0 on %d of %d intervals (< 0: %d, uncertain: %d);"
      % (npos, len(sg), nneg, nunc))
print("     arg(X - S) stays >= %.3f deg from psi" % floor_to(m_sp, 3))
assert npos == len(sg) and nneg == 0 and nunc == 0
assert m_sp >= MARGIN_DEG
# (b)
sb = acb(R0); D = discs(sb, float(R0.mid())); labr = label_at(float(R0.mid()))
DD = {k: min(D, key=lambda cr: abs(cr[0] - labr[k])) for k in labr}; DD['0'] = (0j, 0.0)
ok = True
for u in ('Xp', 'Spi'):
    for v in DD:
        if v == u: continue
        d = dball(DD[v], DD[u]).arg()
        lo, hi = float(d.lower()), float(d.upper())
        if hi >= float(PSI.lower()) and lo <= float((PI / 4).upper()): ok = False
        print('    at r0: arg(%s - %s) in [%.6f, %.6f] deg' % (v, u, lo * 180 / math.pi, hi * 180 / math.pi))
print('(b) at r0 no direction of the rows of Xp, Spi in [5 deg, 45 deg]:', ok); assert ok
# (c)
last, first = tr[3][-1], tr[2][-1]
emap = all(abs(last[i][0] - first[i][0]) <= (last[i][1] + first[i][1]) * SAFE for i in range(7))
others_far = all(abs(last[i][0] - first[j][0]) > (last[i][1] + first[j][1]) * SAFE for i in range(7) for j in range(7) if i != j)
print('(c) end map of the loop (III) is the identity:', emap and others_far); assert emap and others_far
signs, resigns = [], []
for D in tr[3]:
    d = dball(D[isp], D[ix]) * rot
    signs.append(sgn(d.imag)); resigns.append(sgn(d.real))
runs = []
for k, sg in enumerate(signs):
    if not runs or runs[-1][0] != sg: runs.append([sg, k, k])
    else: runs[-1][2] = k
print('    sign runs of Im((S - X) e^{-i psi}) on (III) (sign, first, last interval): %s' % [tuple(r) for r in runs])
assert [r[0] for r in runs] == [1, 0, -1, 0, 1], 'sign pattern on (III) is not + J1 - J2 +'
for name, r, want in (('J_1', runs[1], -1), ('J_2', runs[3], 1)):
    rs = resigns[r[1]:r[2] + 1]
    k = (r[1] + r[2]) // 2; D = tr[3][k]; dd = D[isp][0] - D[ix][0]
    print('    %s = intervals %d..%d: Re((S - X) e^{-i psi}) certified %s 0 on %d of %d intervals; '
          'at the middle arg(S - X) ~ %.3f deg, |S - X| ~ %.4f'
          % (name, r[1], r[2], '<' if want < 0 else '>', rs.count(want), len(rs),
             math.degrees(cmath.phase(dd)), abs(dd)))
    assert all(v == want for v in rs), 'role on %s not certified' % name
mind = min(float(abs(dball(D[isp], D[ix])).lower()) for D in tr[3])
print('    min certified |S - X| on (III): %.4f' % floor_to(mind, 4))
assert mind >= 0.12
# (d)
s = fmpz_poly([0, 1])
q4 = 32768 * s**4 - 256965 * s**2 - 256
q6 = 131072 * s**6 - 4679563 * s**4 + 43744384 * s**2 + 4096
SIG = s * (s**2 - 16) * q4 * q6
inside = []
for r in SIG.complex_roots():
    z = r[0]
    dist = abs(z - C0)
    if not (dist > RC + 1e-3 * RC or dist < RC - 1e-3 * RC):
        raise RuntimeError('a point of Sigma is near the circle')
    if dist < RC: inside.append(z)
print('(d) points of Sigma in the disc |s - c0| < RC: %d; enclosure %s' % (len(inside), inside))
assert len(inside) == 1
z = inside[0]
q6c = acb_poly([int(c) for c in q6.coeffs()])(z); dq6c = acb_poly([int(c) for c in q6.derivative().coeffs()])(z)
print('    q6(s_c) contains 0:', q6c.contains(0), '; d/ds q6 at s_c:', dq6c)
assert q6c.contains(0) and not dq6c.contains(0)
zr = np.roots(npcoeffs(complex(z.real.mid(), z.imag.mid())))
zr = sorted(zr, key=lambda v: (round(v.imag, 6), v.real))
dmin = sorted((abs(a - b), a, b) for i, a in enumerate(zr) for j, b in enumerate(zr) if i < j)
print('    roots of P at s_c (numerical): closest pair %.2e at %s, next closest %.4f' % (dmin[0][0], dmin[0][1], dmin[1][0]))
print('t = %.1f s' % (time.time() - T0))
