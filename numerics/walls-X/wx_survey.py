# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Numerical survey (floating point; evidence, not proof) for Remark wallsX:rem:lifts(ii).

(1) Times 0.3 <= t <= 6 at which the conditions (K) of Proposition wallsX:prop:geometric hold
    modulo 2, with eps_* = arctan(Y/3)/pi (cubics with K_num(A_X) = A_2 + A_2^perp) and with
    eps_* = arctan(Y/7)/pi (every smooth cubic), on a grid of step 0.002; for each window the
    integers (n_-1, n_0, n_1) of the natural glued path that is geometric there.
(2) For the first window of some angles: the set G(t) of rotations psi for which the heart
    P(psi, psi+1] is glued from D_theta, on a grid of times from the window to t = 10, computed
    from the exact criterion (the conditions (G_psi) in the proof of Proposition walls:prop:sharp)
    with the phases of a cubic with K_num = A_2 + A_2^perp and the bound 1/2 for the largest phase
    of iota^! O(1).
Frame as in wx_geom.py (alpha = 1/8).  Run:  python -I wx_survey.py   (about 12 minutes, 14 processes)."""
import sys, os, math, cmath
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, ctx
import cubic

Y = 29 / 32
E3 = math.atan(Y / 3) / math.pi
E7 = math.atan(Y / 7) / math.pi
L1x3 = {0: 15, 1: -6, 2: 1, -1: -1}
L2x3 = {0: 1, -3: -1, -2: 6, -1: -15}

def cz(v):
    return complex(float(v.real.mid()), float(v.imag.mid()))

def data(thd, t):
    ctx.prec = int(20 * t + 300)
    th = math.radians(thd)
    z = acb(arb(th).cos(), arb(th).sin()) / arb(t)
    ZO = {k: cz(cubic.Zclass(4, z, {k: 1})) for k in (-1, 0, 1)}
    z1 = cz(cubic.Zclass(4, z, L1x3)) / 3; z2 = cz(cubic.Zclass(4, z, L2x3)) / 3
    det = z1.real * z2.imag - z2.real * z1.imag
    # M z1 = -3 - iY, M z2 = 3 - iY
    inv = [[z2.imag / det, -z2.real / det], [-z1.imag / det, z1.real / det]]
    B = [[-3, 3], [-Y, -Y]]
    M = [[sum(B[i][k] * inv[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    ap = lambda w: complex(M[0][0] * w.real + M[0][1] * w.imag, M[1][0] * w.real + M[1][1] * w.imag)
    W = {k: ap(v) for k, v in ZO.items()}
    return ZO, W, det, th

ph = lambda w: cmath.phase(w) / math.pi

def kcond(thd, t, es):
    ZO, W, det, th = data(thd, t)
    a1, aF, a0 = ph(W[1]), ph(W[-1]), ph(W[0])
    R2 = W[-1] - 15 * W[0] - complex(9, 3 * Y); Rx = W[-1] - 5 * W[0] - complex(3, 3 * Y)
    Wx = W[1] + Rx
    ax = ph(Wx)
    ok = (det > 0 and -es < a1 < 0 and (R2 * W[1].conjugate()).imag > 0 and (Rx * W[1].conjugate()).imag > 0
          and Wx.imag < 0 and Wx.real > 0 and a1 < aF < es and (W[-1] * Wx.conjugate()).imag > 0
          and max(aF, 0, ax) < a0 < 1 + a1)
    return ok, (a1, aF, a0, ax), ZO, th

def dinv(p):
    k = math.floor(p + 0.5); r = (p - k) * math.pi
    return k + math.atan2(math.sqrt(3) * math.sin(r), Y * math.cos(r)) / math.pi

def integers(thd, t, a, ZO, th):
    """integers of the path whose tau-frame lifts are p_1 = a_1 + 2, p_0 = a_0, p_-1 = a_F - 2 (atom lift f_infty = dinv + 2/3)."""
    a1, aF, a0, ax = a
    p = {1: a1 + 2, 0: a0, -1: aF - 2}
    n = {}
    for k in (-1, 0, 1):
        Pk = dinv(p[k]) + 2 / 3 + th / math.pi
        base = 9 * math.sin(th + 2 * math.pi * k / 3) / math.pi * t + 2 * th / math.pi + 4 * k / 3
        n[k] = round((Pk - base) / 2)
    return (n[-1], n[0], n[1])

def scan(args):
    thd, es = args
    wins = []; cur = None
    t = 0.3
    while t < 6.0001:
        ok, a, ZO, th = kcond(thd, t, es)
        if ok:
            if cur is None: cur = [t, t, integers(thd, t, a, ZO, th)]
            cur[1] = t
        elif cur is not None:
            wins.append(tuple(cur)); cur = None
        t = round(t + 0.002, 6)
    if cur is not None: wins.append(tuple(cur))
    return thd, es, wins

def arcs(p1, p0, pm, e0, e1, em):
    """length of G mod 1: psi with (G_psi), from the exact criterion; grid of 2000 points."""
    cnt = 0
    N = 2000
    for i in range(N):
        psi = i / N
        k = {}
        for name, p in (('1', p1), ('0', p0), ('m', pm)):
            k[name] = math.floor(psi - p) + 1          # p + k in (psi, psi+1]
        if not (k['1'] < k['0'] < k['m']): continue
        if not (e0 + k['0'] <= psi and e1 + k['1'] <= psi and em + k['m'] > psi + 1): continue
        cnt += 1
    return cnt / N

def persist(args):
    thd, t0 = args
    ok, a, ZO, th = kcond(thd, t0, E3)
    a1, aF, a0, ax = a
    prev = {1: a1 + 2, 0: a0, -1: aF - 2}
    out = []
    t = t0
    worst = (9, None)
    while t < 10.0001:
        ZO, W, det, th = data(thd, t)
        cur = {}
        for k in (-1, 0, 1):
            q = ph(W[k])
            cur[k] = q + 2 * round((prev[k] - q) / 2)
        prev = cur
        g = arcs(cur[1], cur[0], cur[-1], -E3, 0.5, E3 - 2)
        gaps = (cur[0] + E3, cur[1] - 0.5, E3 - 2 - cur[-1], cur[1] - cur[0], cur[0] - cur[-1])
        if g < worst[0]: worst = (g, t)
        out.append((t, g, gaps))
        if min(gaps) >= 1 and t > t0 + 0.2:
            break
        t = round(t + 0.004, 6)
    return thd, t0, ok, worst, out[-1], len(out), det > 0

if __name__ == '__main__':
    lines = ['Numerical survey (floating point).  alpha = 1/8, Y = 29/32, eps3 = %.5f, eps7 = %.5f.' % (E3, E7), '',
             '(1) windows of (K) on the grid 0.3 <= t <= 6, step 0.002: theta | eps_* | [t_first, t_last] (n_-1, n_0, n_1) sum']
    angles = (3, 6, 9, 12, 15, 18, 21, 24, 27)
    with Pool(14) as pool:
        for thd, es, wins in pool.imap(scan, [(a, e) for a in angles for e in (E3, E7)]):
            s = '; '.join('[%.3f, %.3f] %s sum %d' % (w[0], w[1], w[2], sum(w[2])) for w in wins) or 'none'
            lines.append('%2d | %s | %s' % (thd, 'eps3' if es == E3 else 'eps7', s)); print(lines[-1], flush=True)
        lines += ['', '(2) glued set G(t) from the first window on (phases of a cubic with K_num = A_2 + A_2^perp): theta | t_* | (K) at t_* | '
                  'min over the grid of the length of G mod 1, and where | last grid time, G, the five gaps (a0, a1, b, 01, -10) there | grid points']
        for thd, t0, ok, worst, last, npts, dpos in pool.imap(persist, [(3, 4.702), (6, 3.104), (9, 2.3113), (12, 5.2205), (18, 5.786)]):
            lines.append('%2d | %.4f | %s | %.4f at t = %.3f | t = %.3f: %.3f, gaps %s | %d' % (
                thd, t0, ok, worst[0], worst[1], last[0], last[1], ', '.join('%.3f' % x for x in last[2]), npts)); print(lines[-1], flush=True)
    open(os.path.join(HERE, 'output', 'wx_survey.txt'), 'w').write('\n'.join(lines) + '\n')
