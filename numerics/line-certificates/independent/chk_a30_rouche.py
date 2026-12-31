# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent check (not used in the text): a second certification of the root geometry of Lemma
lem:bll-crossing, by a different method from ../a30_crossing_path.py.

Method: root enclosures by a Rouche test against the linear Taylor part
(|a0| + sum_{k>=2} |a_k| r^k < |a1| r  for P_s(z0 + h) = sum a_k h^k, all s in the s-box), s-boxes built from
chord bounds (not arb exp), labels from mpmath roots, chunks run in parallel and linked at shared endpoints.
X, S denote the tracks of xi_+ and eta^in_+; psi = psi_m = 5 deg.
Usage: python -I chk_a30_rouche.py [nproc]   (nproc worker processes; default 4)
"""
import sys, math, cmath, time
import numpy as np
from multiprocessing import Pool
from flint import arb, acb, ctx

ctx.prec = 80
PSI_DEG = 5.0
R0, R1 = 1e-4, 0.0076
C0, RC = -0.0096765j, 0.0020765


def npco(s):
    return [1, -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]


def acbco(sb):
    s = sb
    return [acb(1), -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]


def point(piece, t):
    if piece == 1:
        return R0 + (R1 - R0) * t
    if piece == 2:
        return R1 * cmath.exp(-1j * math.pi / 2 * t)
    return C0 + RC * cmath.exp(1j * (math.pi / 2 + 2 * math.pi * t))


def sbox(piece, ta, tb):
    """acb box containing the path piece for t in [ta, tb] (chord/arc-length bound around the midpoint)."""
    tm = 0.5 * (ta + tb)
    sm = point(piece, tm)
    if piece == 1:
        rad = (R1 - R0) * (tb - ta) / 2
    elif piece == 2:
        rad = R1 * (math.pi / 2) * (tb - ta) / 2
    else:
        rad = RC * (2 * math.pi) * (tb - ta) / 2
    rad = rad * (1 + 1e-9) + 1e-18
    return acb(arb(sm.real, rad), arb(sm.imag, rad)), sm


def taylor(cs, z0):
    """coefficients a_0..a_7 of P(z0 + h) (repeated synthetic division), cs leading first."""
    c = list(cs)
    n = len(c) - 1
    out = []
    for k in range(n + 1):
        # divide c by (x - z0): remainder is value
        b = [c[0]]
        for j in range(1, len(c)):
            b.append(b[-1] * z0 + c[j])
        out.append(b[-1])
        c = b[:-1]
    return out  # out[k] = a_k


def enclose(sb, sm):
    z = np.roots(npco(sm))
    cs = acbco(sb)
    res = []
    for z0c in z:
        z0 = acb(z0c.real, z0c.imag)
        a = taylor(cs, z0)
        a0 = float(abs(a[0]).upper())
        a1 = float(abs(a[1]).lower())
        if a1 <= 0:
            return None
        r = 2.0 * a0 / a1 * (1 + 1e-6) + 1e-16 * (1 + abs(z0c))
        rb = arb(r)
        lhs = abs(a[0])
        for k in range(2, 8):
            lhs = lhs + abs(a[k]) * rb ** k
        if not (lhs < abs(a[1]) * rb):
            return None
        res.append((complex(z0c), r))
    for i in range(7):
        for j in range(i + 1, 7):
            if abs(res[i][0] - res[j][0]) <= (res[i][1] + res[j][1]) * (1 + 1e-9):
                return None
    return res


def link(prev, cur):
    perm = []
    for (c, r) in prev:
        hits = [j for j, (c2, r2) in enumerate(cur) if abs(c - c2) <= (r + r2) * (1 + 1e-9)]
        if len(hits) != 1:
            return None
        perm.append(hits[0])
    if len(set(perm)) != 7:
        return None
    return [cur[j] for j in perm]


def resolved(D):
    for i in range(7):
        c, r = D[i]
        if r > 0.01 * abs(c):
            return False
        for j in range(7):
            if j != i and D[i][1] + D[j][1] > 0.01 * abs(D[i][0] - D[j][0]):
                return False
    return True


def chunk(args):
    piece, ta0, tb0, n = args
    stack = [(ta0 + (tb0 - ta0) * k / n, ta0 + (tb0 - ta0) * (k + 1) / n) for k in range(n - 1, -1, -1)]
    seq = []
    prev = None
    while stack:
        ta, tb = stack.pop()
        sb, sm = sbox(piece, ta, tb)
        D = enclose(sb, sm)
        if D is not None and prev is not None:
            D = link(prev, D)
        if D is not None and not resolved(D):
            D = None
        if D is None:
            if tb - ta < 1e-13:
                raise RuntimeError('fail piece %d t %g' % (piece, ta))
            tm = 0.5 * (ta + tb)
            stack.append((tm, tb)); stack.append((ta, tm))
            continue
        seq.append(D); prev = D
    return seq


def arg_lower_dist(dc, dr, ref):
    """certified lower bound (deg) on the distance mod 360 between arg of any point of D(dc, dr) and ref (deg)."""
    m = abs(dc)
    if m <= dr * (1 + 1e-9):
        return 0.0
    half = math.degrees(math.asin(min(1.0, dr / m)))
    d = (math.degrees(cmath.phase(dc)) - ref + 180.0) % 360.0 - 180.0
    return max(0.0, abs(d) - half - 1e-9)


def sign_of(val_c, rad):
    if val_c > rad * (1 + 1e-9):
        return 1
    if val_c < -rad * (1 + 1e-9):
        return -1
    return 0


def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    T0 = time.time()
    # labels at r0 (mpmath, high precision)
    import mpmath as mp
    mp.mp.dps = 40
    rts = [complex(v) for v in mp.polyroots([mp.mpf(c) for c in npco(mp.mpf('0.0001'))], maxsteps=200, extraprec=200)]
    X0 = max(rts, key=lambda v: v.real)
    near_p = sorted([v for v in rts if abs(v - 2j) < 0.3], key=lambda v: v.imag)
    Spi, Spo = near_p
    rest = [v for v in rts if v not in (X0, Spi, Spo) and abs(v + 2j) > 0.3]
    Xp = [v for v in rest if v.imag > 0][0]
    print('labels at r0: X0=%.6f, Xp=%s, Spi=%s, Spo=%s' % (X0.real, Xp, Spi, Spo))
    # chunks
    jobs = []
    for piece, nch, nper in ((1, 24, 200), (2, 24, 200), (3, 96, 400)):
        for k in range(nch):
            jobs.append((piece, k / nch, (k + 1) / nch, nper))
    with Pool(nproc) as pool:
        seqs = pool.map(chunk, jobs, chunksize=1)
    # link chunks: first chunk to labels
    allD = []
    pieces = []
    first = seqs[0][0]
    order = []
    for lab in (Xp, Spi):
        order.append(min(range(7), key=lambda j: abs(first[j][0] - lab)))
    ix0, is0 = order
    # also check label discs contain the mpmath roots uniquely
    for lab, j in ((Xp, ix0), (Spi, is0)):
        assert abs(first[j][0] - lab) < first[j][1] + 1e-12 or abs(first[j][0] - lab) < 1e-6
    prev = None
    for (job, seq) in zip(jobs, seqs):
        if prev is not None:
            L = link(prev, seq[0])
            assert L is not None, 'chunk link failed at %s' % (job,)
            # permutation mapping seq order to prev order
            perm = []
            for (c, r) in prev:
                perm.append([j for j, (c2, r2) in enumerate(seq[0]) if abs(c - c2) <= (r + r2) * (1 + 1e-9)][0])
            seq = [[D[j] for j in perm] for D in seq]
            # verify internal consistency after permuting
        for D in seq:
            allD.append(D); pieces.append(job[0])
        prev = seq[-1]
    n = len(allD)
    print('intervals: %d (pieces: %d, %d, %d)' % (n, pieces.count(1), pieces.count(2), pieces.count(3)))
    print('max radius %.3e; any disc containing 0: %s' % (max(r for D in allD for c, r in D),
          any(abs(c) <= r for D in allD for c, r in D)))
    ix, isp = ix0, is0
    # (1) non-mutual directions of rows of X and S vs psi
    worst = {1: 1e9, 2: 1e9, 3: 1e9}
    worst_who = {}
    for D, p in zip(allD, pieces):
        for i in (ix, isp):
            ci, ri = D[i]
            for j in list(range(7)) + ['zero']:
                if j == i:
                    continue
                if j != 'zero' and {i, j} == {ix, isp}:
                    continue
                if j == 'zero':
                    dc, dr = -ci, ri
                else:
                    dc, dr = D[j][0] - ci, D[j][1] + ri
                v = arg_lower_dist(dc, dr, PSI_DEG)
                if v < worst[p]:
                    worst[p] = v; worst_who[p] = (i, j)
    print('(1) min distance from psi of non-mutual row directions: piece1 %.3f, piece2 %.3f, piece3 %.3f deg'
          % (worst[1], worst[2], worst[3]), worst_who)
    rot = cmath.exp(-1j * math.radians(PSI_DEG))
    # (2) on pieces 1-2: Im((S-X)e^{-i psi}) > 0 and arg(X - S) far from psi
    ims = []; m2 = 1e9
    for D, p in zip(allD, pieces):
        if p == 3:
            continue
        dc = (D[isp][0] - D[ix][0]); dr = D[isp][1] + D[ix][1]
        ims.append(sign_of((dc * rot).imag, dr))
        m2 = min(m2, arg_lower_dist(-dc, dr, PSI_DEG))
    print('(2) pieces 1-2: signs of Im((S-X)e^{-i psi}): +%d, -%d, uncertain %d; min dist of arg(X-S) from psi %.3f deg'
          % (ims.count(1), ims.count(-1), ims.count(0), m2))
    # (3) loop
    loop = [D for D, p in zip(allD, pieces) if p == 3]
    start = [D for D, p in zip(allD, pieces) if p == 2][-1]
    end = loop[-1]
    ident = all(abs(end[i][0] - start[i][0]) <= end[i][1] + start[i][1] for i in range(7)) and \
        all(abs(end[i][0] - start[j][0]) > end[i][1] + start[j][1] for i in range(7) for j in range(7) if i != j)
    print('(3) loop end map identity:', ident)
    sg = []; re_sg = []; mind = 1e9; wind = 0.0; prevph = None
    for D in loop:
        dc = D[isp][0] - D[ix][0]; dr = D[isp][1] + D[ix][1]
        w = dc * rot
        sg.append(sign_of(w.imag, dr)); re_sg.append(sign_of(w.real, dr))
        mind = min(mind, abs(dc) - dr)
        ph = cmath.phase(dc)
        if prevph is not None:
            dph = (ph - prevph + math.pi) % (2 * math.pi) - math.pi
            wind += dph
        prevph = ph
    runs = []
    for k, (a, b) in enumerate(zip(sg, re_sg)):
        if not runs or runs[-1][0] != a:
            runs.append([a, k, k, set([b])])
        else:
            runs[-1][2] = k; runs[-1][3].add(b)
    print('    sign runs of Im((S-X)e^{-i psi}) (sign, k0, k1, set of signs of Re((S-X)e^{-i psi})):')
    for r in runs:
        print('     ', r[0], r[1], r[2], sorted(r[3]))
    print('    min |S - X| on loop (certified lower bound): %.4f; winding number of S - X: %.4f' % (mind, wind / (2 * math.pi)))
    # 0 also in rows: worst on loop includes zero above
    # (b) at r0: rows of X and S, no direction in [5, 45] deg
    D = allD[0]
    ok = True
    for i in (ix, isp):
        for j in list(range(7)) + ['zero']:
            if j == i:
                continue
            dc = (-D[i][0]) if j == 'zero' else (D[j][0] - D[i][0])
            dr = D[i][1] if j == 'zero' else D[i][1] + D[j][1]
            a = math.degrees(cmath.phase(dc)); half = math.degrees(math.asin(min(1, dr / abs(dc))))
            if a + half >= 5 and a - half <= 45:
                ok = False
    print('(b) at r0 (first interval) no row direction of X, S in [5,45] deg:', ok)
    print('time %.1f s' % (time.time() - T0))


if __name__ == '__main__':
    main()
