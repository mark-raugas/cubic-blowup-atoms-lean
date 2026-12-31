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
"""Certified root geometry for the proof of (H2) for Bl_P X (Lemma lem:blpl-H2geom).
psi_c = 3 pi / 5 (108 degrees) throughout; r0 = 1e-4.

(A) At sigma = r0 (Smith discs of the six roots of P6, ball arithmetic):
  (A1) the row of P0 has no direction in (0, psi_c] other than arg(X+ - P0); arg(X0 - P0) = arg(0 - P0) = 0;
  (A2) the row of P+ has no direction in (0, 4 pi/3] other than arg(X+ - P+); the row of P- has none in
       [psi_c, psi_c + 2 pi/3]; no direction arg(v - u), u in {P0, P+, P-}, v in {0, X0, X+, X-}, lies in [psi_c, pi];
  (A3) at psi_c the slopes satisfy c(P-) < c(P+) < c(P0) (c_u = -Im(u e^{-i psi}) / pi);
(B) Galois loops sigma = r0 e^{i phi}, 0 <= phi <= 2 pi, with the rotating direction psi(phi) = psi_c + phi/3:
  the tracks starting at P0 and at P+ end at P+ and at P-, and psi(phi) stays away from every direction of
  their rows (least distance printed);
(C) crossing loop: (I) the segment [r0, R1], (II) the counterclockwise arc |sigma| = R1 from arg 0 to arg c0,
  (III) the counterclockwise circle |sigma - c0| = RC starting at R1 c0/|c0|, with R1 = |c0| - RC,
  c0 = (-6558425 + 5425433 i) 1e-10, RC = 1e-4. X, P denote the tracks of X+ and P0, direction psi_c.
  (C1) along (I)-(III) every non-mutual direction of the rows of X, P stays >= MARGIN from psi_c; no disc contains 0;
  (C2) on (I)-(II) Im((P - X) e^{-i psi_c}) > 0 is certified and arg(X - P) stays >= MARGIN from psi_c;
  (C3) on (III) the end map is the identity; the sign runs of Im((P - X) e^{-i psi_c}) are + J1 - J2 +; on J1
       Re((P - X) e^{-i psi_c}) < 0 (the row of X is admissible across J1), on J2 > 0 (the row of P is);
  (C4) the closed disc |sigma - c0| <= RC contains exactly one zero of Delta(sigma) = sigma (64 sigma - 27)(64 sigma + 1)
       (128 sigma + 63) C(sigma), C the cubic factor of disc P6 (Lemma lem:blpl-H0), and it is a simple zero of C.
Writes output/h2_cert_plane.txt.  Run: python -I h2_cert_plane.py [N]   (N initial intervals per piece, refined adaptively; default 500; about 10 min)."""
import os, sys, time, math, cmath
import numpy as np
from flint import arb, acb, ctx, fmpz_poly, fmpq

HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
T0 = time.time()
ctx.prec = 96
PI = arb.pi(); PSI = 3 * PI / 5
MARGIN_DEG = 20.0
SAFE = 1 + 1e-9
def coeffs(s):
    return [acb(1), acb(3), 3 - 48*s, 1 - 960*s, 768*s**2 - 2424*s, -(13056*s**2 + 2268*s), -4096*s**3 + 3456*s**2 - 729*s]
def npcoeffs(s):
    return [1, 3, 3 - 48*s, 1 - 960*s, 768*s**2 - 2424*s, -(13056*s**2 + 2268*s), -4096*s**3 + 3456*s**2 - 729*s]
def horner(cs, z):
    v = acb(0)
    for c in cs: v = v*z + c
    return v
def discs(s_ball, s_mid):
    z = np.roots(npcoeffs(s_mid)); zs = [acb(complex(v).real, complex(v).imag) for v in z]
    cs = coeffs(s_ball); out = []
    for i in range(6):
        den = acb(1)
        for j in range(6):
            if j != i: den *= (zs[i] - zs[j])
        r = float((abs(horner(cs, zs[i]) / den) * 6).upper()) * (1 + 1e-12) + 1e-300
        out.append((complex(z[i]), r))
    for i in range(6):
        for j in range(i + 1, 6):
            if abs(out[i][0] - out[j][0]) <= (out[i][1] + out[j][1]) * SAFE: return None
    return out
def box(c, r): return acb(arb(c.real, r), arb(c.imag, r))
def dball(Dj, Di): return box(Dj[0], Dj[1]) - box(Di[0], Di[1])
def angdist(w, ref):
    """certified lower bound (deg) of the distance mod 2 pi of arg(w), w in the box, from the ball ref"""
    w = w * (acb(0, 1) * (-ref)).exp()
    if w.real.contains(0) and w.imag.contains(0): return 0.0
    if w.real < 0: return 90.0
    a = w.arg(); lo = abs(a).lower() if not a.contains(0) else arb(0)
    return float((lo * 180 / PI).lower())
def sgn(x): return 1 if x > 0 else (-1 if x < 0 else 0)
def link(prev, cur):
    perm = []
    for (c, r) in prev:
        hits = [j for j, (c2, r2) in enumerate(cur) if abs(c - c2) <= (r + r2) * SAFE]
        if len(hits) != 1: return None
        perm.append(hits[0])
    if len(set(perm)) != 6: return None
    return [cur[j] for j in perm]
def label(D):
    """names at sigma = r0 > 0: X0, P0 real (X0 > 0 > P0); upper half plane: X+ has the larger imaginary part"""
    idx = sorted(range(6), key=lambda i: D[i][0].imag)
    lo, mid, hi = idx[:2], idx[2:4], idx[4:]
    d = {}
    a, b = sorted(mid, key=lambda i: D[i][0].real); d['P0'], d['X0'] = a, b
    d['P+'], d['X+'] = sorted(hi, key=lambda i: D[i][0].imag)
    d['X-'], d['P-'] = sorted(lo, key=lambda i: D[i][0].imag)
    return d
NAMES = ['X0', 'X+', 'X-', 'P0', 'P+', 'P-']
R0 = arb(fmpq(1, 10**4))
C0 = acb(arb(fmpq(-6558425, 10**10)), arb(fmpq(5425433, 10**10))); RC = arb(fmpq(1, 10**4))
U0 = C0 / abs(C0); BETA = C0.arg(); R1 = abs(C0) - RC
def fine(D, track_idx):
    for i in track_idx:
        c, r = D[i]
        if r > 0.02 * abs(c): return False
        for j in range(6):
            if j != i and D[j][1] + r > 0.02 * abs(D[j][0] - c): return False
    return True
def run(pieces, track_idx, start):
    """pieces: list of (s_ball_fn(t ball), s_mid_fn(t float), n); adaptive bisection; returns per-piece lists of
    (t_ball, D) with D ordered as the starting discs"""
    prev = start; out = []
    for sfn, mfn, n in pieces:
        res = []; stack = [(k / n, (k + 1) / n) for k in range(n - 1, -1, -1)]
        while stack:
            ta, tb = stack.pop(); tbl = arb((ta + tb) / 2, (tb - ta) / 2)
            D = discs(sfn(tbl), mfn((ta + tb) / 2))
            if D is not None: D = link(prev, D)
            if D is not None and not fine(D, track_idx): D = None
            if D is None:
                if tb - ta < 1e-13: raise RuntimeError('subdivision failed at t %.6g' % ta)
                tm = (ta + tb) / 2; stack.append((tm, tb)); stack.append((ta, tm)); continue
            for c, r in D:
                if abs(c) <= r * SAFE: raise RuntimeError('a disc contains 0')
            res.append((tbl, D)); prev = D
        out.append(res)
    return out
# ---------------- (A) at sigma = r0
D0 = discs(acb(R0), float(R0.mid())); L = label(D0)
say('(A) sigma = r0 = 1e-4: six disjoint Smith discs; names', {k: '%.6f%+.6fi' % (D0[L[k]][0].real, D0[L[k]][0].imag) for k in NAMES})
for k in ('X0', 'P0'):
    assert D0[L[k]][1] < 1e-10
# X0 and P0 are real (P6 has real coefficients, exactly two real roots; the discs meet R and are conjugation-stable)
def rowdirs(D, Lab, u):
    out = {}
    for v in NAMES + ['0']:
        if v == u: continue
        dv = (box(*D[Lab[v]]) if v != '0' else acb(0)) - box(*D[Lab[u]])
        out[v] = dv
    return out
def deg_iv(w):
    a = w.arg(); return float(a.lower()) * 180 / math.pi, float(a.upper()) * 180 / math.pi
def notin(w, lo, hi):
    """certified: arg(w) (in (-pi, pi]) not in the closed interval [lo, hi] (radian balls), lo, hi in (-pi, pi]"""
    if w.imag.contains(0) and w.real.contains(0): return False
    if w.imag.contains(0):     # near the negative axis the principal arg is ill-defined: decide by Re
        if w.real < 0: return not (hi >= PI - 1e-30)
        return bool(lo > 0) or bool(hi < 0)
    a = w.arg(); return bool(a < lo) or bool(a > hi)
ok = True
for u in ('P0', 'P+', 'P-'):
    for v, w in rowdirs(D0, L, u).items():
        say('    arg(%s - %s) in [%.4f, %.4f] deg' % (v, u, *deg_iv(w)) if not (w.imag.contains(0)) else
            '    arg(%s - %s): %s' % (v, u, '0 (real, positive)' if w.real > 0 else 'pi (real, negative)'))
# (A1)
for v, w in rowdirs(D0, L, 'P0').items():
    if v in ('X0', '0'):
        assert w.real > 0  # both differences are real positive: X0 - P0 > 0, -P0 > 0
        continue
    if v == 'X+': continue
    assert notin(w, arb(0), PSI), ('A1', v)
# (A2)
for v, w in rowdirs(D0, L, 'P+').items():
    if v == 'X+': continue
    # (0, 4 pi / 3] = (0, pi] u (-pi, -2 pi/3]
    assert notin(w, arb(0), PI) and notin(w, -PI, -2 * PI / 3), ('A2 P+', v)
for v, w in rowdirs(D0, L, 'P-').items():
    # [psi_c, psi_c + 2 pi/3] = [3pi/5, pi] u (-pi, -2pi/3 + ...]: 3pi/5 + 2pi/3 = 19 pi/15 = -11 pi/15
    assert notin(w, PSI, PI) and notin(w, -PI, -11 * PI / 15), ('A2 P-', v)
for u in ('P0', 'P+', 'P-'):
    for v, w in rowdirs(D0, L, u).items():
        if v.startswith('P'): continue
        assert notin(w, PSI, PI), ('A2 outside', u, v)
say('(A1) row of P0: no direction in (0, psi_c] except arg(X+ - P0); arg(X0 - P0) = arg(0 - P0) = 0   [certified]')
say('(A2) row of P+: none in (0, 4pi/3] except arg(X+ - P+); row of P-: none in [psi_c, psi_c + 2pi/3];')
say('     no direction from the P-group to {0, X0, X+, X-} in [psi_c, pi]   [certified]')
rot = (acb(0, 1) * (-PSI)).exp()
cm, cp, c0 = [-(box(*D0[L[k]]) * rot).imag for k in ('P-', 'P+', 'P0')]
assert cp - cm > 0 and c0 - cp > 0
say('(A3) at psi_c: c(P-) < c(P+) < c(P0)   [certified]')
# ---------------- (B) Galois loops at radius r0
N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
pieceB = [(lambda t: acb(R0) * (acb(0, 1) * 2 * PI * t).exp(),
           lambda t: float(R0.mid()) * cmath.exp(2j * math.pi * t), 4 * N)]
for u, want in (('P0', 'P+'), ('P+', 'P-')):
    i = L[u]
    tr = run(pieceB, [i], D0)[0]
    last = tr[-1][1]
    end = [j for j in range(6) if abs(last[i][0] - D0[j][0]) <= (last[i][1] + D0[j][1]) * SAFE]
    assert len(end) == 1
    endname = [k for k in NAMES if L[k] == end[0]][0]
    worst = 1e9
    for tbl, D in tr:
        psi = PSI + 2 * PI * tbl / 3
        for j in range(6):
            if j == i: continue
            worst = min(worst, angdist(dball(D[j], D[i]), psi))
        worst = min(worst, angdist(-box(*D[i]), psi))
    say('(B) Galois loop |sigma| = r0, psi(phi) = psi_c + phi/3: track %s ends at %s; %d intervals; least distance of'
        ' psi(phi) from the row: %.3f deg' % (u, endname, len(tr), worst))
    assert endname == want and worst >= MARGIN_DEG
# ---------------- (C) crossing loop
ix, ip = L['X+'], L['P0']
cmid = complex(float(C0.real.mid()), float(C0.imag.mid())); u0m = cmid / abs(cmid); r1m = float(R1.mid()); rcm = float(RC.mid())
bm = cmath.phase(cmid)
piecesC = [
    (lambda t: acb(R0 + (R1 - R0) * t), lambda t: float(R0.mid()) + (r1m - float(R0.mid())) * t, N),
    (lambda t: acb(R1) * (acb(0, 1) * BETA * t).exp(), lambda t: r1m * cmath.exp(1j * bm * t), N),
    (lambda t: C0 - acb(RC) * U0 * (acb(0, 1) * 2 * PI * t).exp(), lambda t: cmid - rcm * u0m * cmath.exp(2j * math.pi * t), 4 * N)]
trC = run(piecesC, [ix, ip], D0)
say('(C) tracks of X+ and P0 certified along (I)-(III): %d + %d + %d intervals' % tuple(len(p) for p in trC))
mins = {}
for k, piece in enumerate(trC):
    for tbl, D in piece:
        for i in (ix, ip):
            for j in range(6):
                if j == i or {i, j} == {ix, ip}: continue
                key = (k + 1, [n for n in NAMES if L[n] == i][0], [n for n in NAMES if L[n] == j][0])
                mins[key] = min(mins.get(key, 1e9), angdist(dball(D[j], D[i]), PSI))
            key = (k + 1, [n for n in NAMES if L[n] == i][0], '0')
            mins[key] = min(mins.get(key, 1e9), angdist(-box(*D[i]), PSI))
worst = min(mins.values()); wk = min(mins, key=mins.get)
say('(C1) least distance from psi_c of the non-mutual directions of the rows of X+, P0: %.3f deg (piece %d, %s vs %s)' % (worst, *wk))
assert worst >= MARGIN_DEG
sg = [sgn((dball(D[ip], D[ix]) * rot).imag) for piece in trC[:2] for tbl, D in piece]
msp = min(angdist(dball(D[ix], D[ip]), PSI) for piece in trC[:2] for tbl, D in piece)
say('(C2) on (I)-(II): Im((P - X) e^{-i psi_c}) certified > 0 on %d of %d intervals; arg(X - P) stays >= %.3f deg from psi_c'
    % (sg.count(1), len(sg), msp))
assert sg.count(1) == len(sg) and msp >= MARGIN_DEG
first, last = trC[1][-1][1], trC[2][-1][1]
emap = all(abs(last[i][0] - first[i][0]) <= (last[i][1] + first[i][1]) * SAFE for i in range(6))
far = all(abs(last[i][0] - first[j][0]) > (last[i][1] + first[j][1]) * SAFE for i in range(6) for j in range(6) if i != j)
assert emap and far
signs = [sgn((dball(D[ip], D[ix]) * rot).imag) for tbl, D in trC[2]]
res = [sgn((dball(D[ip], D[ix]) * rot).real) for tbl, D in trC[2]]
runs = []
for k, s in enumerate(signs):
    if not runs or runs[-1][0] != s: runs.append([s, k, k])
    else: runs[-1][2] = k
say('(C3) end map of (III) is the identity; sign runs of Im((P - X) e^{-i psi_c}) on (III): %s' % [tuple(r) for r in runs])
assert [r[0] for r in runs] == [1, 0, -1, 0, 1]
for nm, r, want in (('J1', runs[1], -1), ('J2', runs[3], 1)):
    rs = res[r[1]:r[2] + 1]
    D = trC[2][(r[1] + r[2]) // 2][1]; dd = D[ip][0] - D[ix][0]
    say('     %s: Re((P - X) e^{-i psi_c}) certified %s 0 on %d of %d intervals; there arg(P - X) ~ %.2f deg'
        % (nm, '<' if want < 0 else '>', rs.count(want), len(rs), math.degrees(cmath.phase(dd))))
    assert all(v == want for v in rs)
mind = min(float(abs(dball(D[ip], D[ix])).lower()) for tbl, D in trC[2])
say('     min certified |P - X| on (III): %.4f' % mind)
s = fmpz_poly([0, 1]); Cub = 16777216 * s**3 + 37289984 * s**2 + 48896 * s + 27
SIG = s * (64 * s - 27) * (64 * s + 1) * (128 * s + 63) * Cub     # the zeros of Delta(sigma), Lemma lem:blpl-H0
inside = []
for rr in SIG.complex_roots():
    zz = rr[0]; dist = abs(zz - C0)
    if not (dist > RC * (1 + fmpq(1, 1000)) or dist < RC * (1 - fmpq(1, 1000))): raise RuntimeError('Sigma near circle')
    if dist < RC: inside.append(zz)
assert len(inside) == 1
zz = inside[0]
cv = sum((acb(int(c)) * zz**k for k, c in enumerate(Cub.coeffs())), acb(0))
dcv = sum((acb(int(c)) * zz**k for k, c in enumerate(Cub.derivative().coeffs())), acb(0))
assert cv.contains(0) and not dcv.contains(0)
zr = np.roots(npcoeffs(complex(float(zz.real.mid()), float(zz.imag.mid()))))
dm = sorted(abs(a - b) for i, a in enumerate(zr) for j, b in enumerate(zr) if i < j)
say('(C4) exactly one point of Sigma in the disc, the zero %s of C, simple; numerically P6 has a double root there'
    ' (closest pair %.1e, next %.3f)' % (zz, dm[0], dm[1]))
say('time %.1f s' % (time.time() - T0))
os.makedirs(OUT, exist_ok=True)
with open(os.path.join(OUT, 'h2_cert_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
