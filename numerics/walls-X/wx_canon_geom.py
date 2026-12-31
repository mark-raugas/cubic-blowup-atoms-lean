# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The canonical natural path near t = 0.3 (floating point; numerical evidence for Remark wallsX:rem:canonical(ii)).

Frame: sigma_alpha (alpha = 1/8, Y = 29/32): M_t Z_t(lambda_1) = 3 - iY, M_t Z_t(lambda_2) = 2iY; in this frame
Phi(K^x) has phase 2, iota^!O phase 1/2, J_0[-1] = iota^*O(-1) phase -1 - eps, O_A iota^!O phase 1 + eps,
eps = arctan(Y/3)/pi (cubics with K_num = A_2 + A_2^perp).  The phases p_k of O(k) are continued from t = 6,
where they are the lifts nearest to delta(c_k t + theta/pi + 4k/3) (all integers 0).

For each angle the script lists the grid times at which the hypotheses of Proposition wallsX:prop:direct hold:
  (G)  a heart P(psi, psi+1] glued from D_theta containing O(1), O[1], O(-1)[4] and Phi(K^x):
       max(3/2, p_0, p_1 - 1, p_-1 + 3, 1) < min(p_0 + 1, p_1, p_-1 + 4, 2 - eps, 2)
       (with the bound 1 + eps for the largest phase of iota^!O(1), which is below 3/2);
  (D2) p_1 < phi_x < min(p_-1 + 4, 2), phi_x the lift of the phase of Z(O_x) in (p_1, p_1 + 2];
  (D3) m_Lambda > 5 |W(O)|, m_Lambda the minimum of Im(e^{-i pi phi_x} z) over the nonzero values z of Z_alpha
       on A_2 with phase in [2, psi_max + 1]   (psi_max the upper end of the interval in (G)).
(D1), the vanishing of Hom from the atom heart to O_x, needs the phases of K^x for sigma_alpha; it holds if
O_A sigma_alpha lies in the orbit of sigma_alpha (then K^x[-2] has phase 1 - arctan(Y)/pi < 3/2).
Then, from the first such time, the length of the glued set G(t) mod 1 up to the time all five gaps exceed 1.
Run:  python -I wx_canon_geom.py   (about 4 minutes, 12 processes)"""
import sys, os, math, cmath
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, ctx
import cubic
from wx_survey import arcs

Y = 29 / 32
EPS = math.atan(Y / 3) / math.pi
L1x3 = {0: 15, 1: -6, 2: 1, -1: -1}
L2x3 = {0: 1, -3: -1, -2: 6, -1: -15}

def cz(v):
    return complex(float(v.real.mid()), float(v.imag.mid()))

def delta(u):
    k = math.floor(u + 0.5); r = (u - k) * math.pi
    return k + math.atan2(Y * math.sin(r), math.sqrt(3) * math.cos(r)) / math.pi

def frame(thd, t):
    ctx.prec = int(20 * t + 300)
    th = math.radians(thd)
    z = acb(arb(th).cos(), arb(th).sin()) / arb(t)
    ZO = {k: cz(cubic.Zclass(4, z, {k: 1})) for k in (-1, 0, 1)}
    z1 = cz(cubic.Zclass(4, z, L1x3)) / 3; z2 = cz(cubic.Zclass(4, z, L2x3)) / 3
    det = z1.real * z2.imag - z2.real * z1.imag
    inv = [[z2.imag / det, -z2.real / det], [-z1.imag / det, z1.real / det]]
    B = [[3, 0], [-Y, 2 * Y]]
    M = [[sum(B[i][k] * inv[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    ap = lambda w: complex(M[0][0] * w.real + M[0][1] * w.imag, M[1][0] * w.real + M[1][1] * w.imag)
    return {k: ap(v) for k, v in ZO.items()}, det

def mlam(phix, top):
    """min of Im(e^{-i pi phix} z) over nonzero z = 3x + iY(2y - x), (x, y) in Z^2, with phase in [2, top]."""
    best = None
    for x in range(-40, 41):
        for y in range(-40, 41):
            if x == 0 and y == 0: continue
            zz = complex(3 * x, Y * (2 * y - x))
            p = cmath.phase(zz) / math.pi
            if p < -1e-12: continue
            p += 2
            if p > top + 1e-12: continue
            v = (zz * cmath.exp(-1j * math.pi * phix)).imag
            if best is None or v < best: best = v
    return best

def run(thd):
    th = math.radians(thd)
    c = {k: 9 * math.sin(th + 2 * math.pi * k / 3) / math.pi for k in (-1, 0, 1)}
    ts = [6.0 * 0.996 ** i for i in range(0, 800)]
    prev = None; rows = []
    for t in ts:
        W, det = frame(thd, t)
        ph = {k: cmath.phase(W[k]) / math.pi for k in W}
        lead = prev or {k: delta(c[k] * t + th / math.pi + 4 * k / 3) for k in (-1, 0, 1)}
        p = {k: ph[k] + 2 * round((lead[k] - ph[k]) / 2) for k in ph}
        prev = p
        # O_x = O(1) - 5 O + O(-1) + Phi K^x,  Z_alpha(Phi K^x) = 6
        Wx = W[1] - 5 * W[0] + W[-1] + 6
        px = cmath.phase(Wx) / math.pi
        phix = px + 2 * math.ceil((p[1] - px) / 2)
        lo = max(1.5, p[0], p[1] - 1, p[-1] + 3, 1.0); hi = min(p[0] + 1, p[1], p[-1] + 4, 2 - EPS, 2.0)
        G = hi - lo
        D2 = min(phix - p[1], min(p[-1] + 4, 2.0) - phix)
        D3 = (mlam(phix, hi + 1) - 5 * abs(W[0])) if (G > 0 and D2 > 0) else float('nan')
        gl = arcs(p[1], p[0], p[-1], 0.5, 1 + EPS, -1 - EPS)
        gaps = (p[0] - 0.5, p[1] - 1 - EPS, -1 - EPS - p[-1], p[1] - p[0], p[0] - p[-1])
        rows.append(dict(t=t, det=det, p=p, phix=phix, G=G, D2=D2, D3=D3, gl=gl, gaps=gaps, absW={k: abs(v) for k, v in W.items()}))
    good = [r for r in rows if r['det'] > 0 and r['G'] > 0 and r['D2'] > 0 and r['D3'] > 0]
    res = dict(thd=thd)
    if good:
        tg = max(r['t'] for r in good); t1 = min(r['t'] for r in good)
        best = max(good, key=lambda r: min(r['G'], r['D2']))
        after = [r for r in rows if r['t'] >= best['t']]
        res.update(window=(t1, tg), best=best, minG=min(r['gl'] for r in after),
                   entry=min((r['t'] for r in after if min(r['gaps']) >= 1), default=None))
        # the path below the window: where does the glued set become empty
        below = [r for r in rows if r['t'] < t1 and r['gl'] == 0]
        res['unglued_below'] = max((r['t'] for r in below), default=None)
    else:
        res['window'] = None
        res['maxgl_small'] = max((r['gl'] for r in rows if r['t'] < 0.5), default=0)
    return res

if __name__ == '__main__':
    out = ['Canonical natural path (all integers 0), sigma_alpha-frame, floating point.', '',
           'theta | grid times with (G), (D2), (D3) | at the best time: t, length of the interval in (G), margin of (D2), margin of (D3), '
           'p_1, p_0 + 1, p_-1 + 4, phi_x, |W(O(-1))|, |W(O)|, |W(O(1))| | min length of G(t) mod 1 from there on | '
           'first grid time with all five gaps >= 1 | largest earlier grid time with G(t) empty']
    with Pool(12) as pool:
        for r in pool.imap(run, (10, 20, 23, 24, 25, 26, 27, 28, 29, 29.5)):
            if r['window'] is None:
                out.append('%4s | none (largest length of G(t) for t < 0.5: %.3f)' % (r['thd'], r['maxgl_small']))
            else:
                b = r['best']
                out.append('%4s | [%.4f, %.4f] | t = %.4f: %.4f, %.4f, %.3f; %.4f, %.4f, %.4f, %.4f; %.3f, %.4f, %.3f | %.4f | %s | %s' % (
                    r['thd'], r['window'][0], r['window'][1], b['t'], b['G'], b['D2'], b['D3'], b['p'][1], b['p'][0] + 1, b['p'][-1] + 4, b['phix'],
                    b['absW'][-1], b['absW'][0], b['absW'][1], r['minG'], '%.4f' % r['entry'] if r['entry'] else 'none',
                    '%.4f' % r['unglued_below'] if r['unglued_below'] else 'none'))
            print(out[-1], flush=True)
    open(os.path.join(HERE, 'output', 'wx_canon_geom.txt'), 'w').write('\n'.join(out) + '\n')
