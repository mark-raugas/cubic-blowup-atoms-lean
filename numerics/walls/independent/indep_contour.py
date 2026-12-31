# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent check of the numerics of Section walls:subsec:Y, by another method.

The supplement certifies its numbers with cubic.Zclass (python-flint), which sums the residue series of
    Z_z(B) = (2 pi)^{3/2} sum_d Res_{s=-d} Gamma(s)^5/Gamma(3s) x^{-s} T_B(s),  x = z^{-2},
    T_B(s) = sum_k m_k exp(2 pi i k s),  z = e^{i theta}/t.
Here the same function is evaluated with mpmath by contour QUADRATURE instead: the residue sum is
(1/2 pi i) times the integral over the hairpin  -N - ih -> c - ih -> c + ih -> -N + ih  (c = 1/2,
h = 1), on which Gamma(s)^5/Gamma(3s) decays like exp(-2|s| log|s|) while T_B stays bounded.
Gauss-Legendre (48 nodes per unit segment, 8 pieces on the vertical one), working precision 45 digits.  Floating point, not
certified: it is an independent cross-check of the certified values.

Checks:  (A) the root of g_a = 1 (t_sharp) at the supplement's angles;  (B) t_kappa and the margins of
(H), (S) of walls:thm:geometric;  (C) the angle scan "(H) holds at t_kappa for 18 <= theta < 90,
fails for theta <= 15";  (D) the times of walls:rem:picture;  (E) the phase of Z(i^!O(1)) against
that of B_a (walls:prop:twisted);  (F) the gaps as t -> 0 (walls:rem:lifts);  (G) at the wall g_b = 1 of the canonical
path, whether the heart P(beta - 1, beta] is glued (needed for Omega(1)|_Y to decay there).
Run:  python -I indep_contour.py [part]     (parts A..G; default all; uses <= 16 processes)."""
import sys, json, math, os
from multiprocessing import Pool
import mpmath as mp

DPS = 45
mp.mp.dps = DPS
NODES = None

CL = {  # classes in the O(k) basis (3x for the rational ones); see ../walls_classes.py
    'O': {0: 1}, 'Om': {-1: 1},
    'Ba': {0: 1, -1: -5, -2: 1}, 'Bb': {1: 1, 0: -5, -1: 1},
    'Oy3': {0: 1, -1: -3, -2: 3, -3: -1}, 'ky3': {0: -2, -2: 3, -3: -1},
    'iy3': {0: 1, -1: -15, -2: 6, -3: -1}, 'Il3': {0: 1, -1: 5, -2: -4, -3: 1},
    'Ba1': {1: 1, -1: -24, -2: 5},   # 5[B_a] + [B_b] = [i^!O(1)]
}
KS = (-3, -2, -1, 0, 1)


def nodes():
    global NODES
    if NODES is None:
        gl = mp.calculus.quadrature.GaussLegendre(mp.mp)
        NODES = gl.calc_nodes(5, mp.mp.prec)          # 48 nodes on [-1, 1]
    return NODES


def Zk(theta, t, h=1, c=mp.mpf('0.5')):
    """Z_z(O(k)) for k in KS, z = e^{i theta}/t, by quadrature on the hairpin."""
    theta = mp.mpf(theta); t = mp.mpf(t)
    logx = 2 * mp.log(t) - 2j * theta
    N = int(30 + 14 * float(t))
    nd = nodes()
    acc = {k: mp.mpc(0) for k in KS}
    def seg(a, b, im, sign):
        # s = sigma + i im, sigma from a to b (a < b), contributes sign * int ds
        half = (b - a) / 2; mid = (a + b) / 2
        for x, w in nd:
            s = mp.mpc(mid + half * x, im)
            F = mp.exp(5 * mp.loggamma(s) - mp.loggamma(3 * s) - s * logx) * (w * half * sign)
            e = mp.exp(2j * mp.pi * s)
            p = F * mp.exp(-2j * mp.pi * 3 * s)      # k = -3
            for k in KS:
                acc[k] += p
                p *= e
    for j in range(-N, 0):
        seg(mp.mpf(j), mp.mpf(j + 1), -h, +1)      # lower line, left to right
        seg(mp.mpf(j), mp.mpf(j + 1), +h, -1)      # upper line, right to left
    seg(mp.mpf(0), c, -h, +1); seg(mp.mpf(0), c, +h, -1)
    # vertical segment s = c + i y, y from -h to h, ds = i dy, in 8 pieces (it passes at distance c
    # from the pole at 0; one 48-node piece leaves an error ~ 1e-14)
    for j in range(8):
        y0 = -h + j * (2 * h) / mp.mpf(8); hh = h / mp.mpf(8)
        for x, w in nd:
            s = mp.mpc(c, y0 + hh * (x + 1))
            F = mp.exp(5 * mp.loggamma(s) - mp.loggamma(3 * s) - s * logx) * (w * hh * 1j)
            e = mp.exp(2j * mp.pi * s)
            p = F * mp.exp(-2j * mp.pi * 3 * s)
            for k in KS:
                acc[k] += p
                p *= e
    pref = (2 * mp.pi) ** mp.mpf(1.5) / (2j * mp.pi)
    return {k: pref * acc[k] for k in KS}


def Zall(theta, t):
    zk = Zk(theta, t)
    return {n: sum(m * zk[k] for k, m in cl.items()) for n, cl in CL.items()}


def ph(z):
    return float(mp.arg(z) / mp.pi)


def near(p, ref):
    return p + 2 * round((ref - p) / 2)


def leads(theta, t):
    r = 6 * math.sqrt(3) * math.sin(theta) / math.pi
    return dict(a=r * t + 3 * theta / (2 * math.pi), b=-r * t + 3 * theta / (2 * math.pi) - 1.5,
                al=1 / 3 + 2 * theta / (3 * math.pi), be=-1 + 2 * theta / (3 * math.pi))


def phases(theta, t, prev):
    """phases at t, lifts continued from prev (dict) or from the leading terms."""
    Z = Zall(theta, t)
    ref = prev if prev is not None else leads(theta, t)
    a = near(ph(Z['O']), ref['a']); b = near(ph(Z['Om']), ref['b'])
    al = near(ph(Z['Ba']), ref['al']); be = near(ph(Z['Bb']), ref['be'])
    ky = near(ph(Z['ky3']), al + 0.5); iy = near(ph(Z['iy3']), al + 0.5)
    lam = near(ph(Z['Il3']) + 1, al + 0.5)
    om = near(ph(Z['Oy3']), a + 0.5)
    b1 = near(ph(Z['Ba1']), al)
    return dict(t=t, a=a, b=b, al=al, be=be, ky=ky, iy=iy, lam=lam, om=om, b1=b1)


def H_margin(r):
    return min(r['a'], r['be'] + 2) - max(r['iy'], r['b'] + 2, r['ky'] - 1), min(r['ky'], r['b'] + 3) - r['a']


def track(theta_deg, t_hi=3.0, t_lo=0.1, q=0.985):
    th = math.radians(theta_deg)
    rows = []; prev = None; t = t_hi
    while t >= t_lo:
        r = phases(th, t, prev); rows.append(r); prev = r; t *= q
    return rows


def root(theta_deg, rows, key, lo_hi=None, it=40):
    """bisection for fun(t) = 0 between consecutive grid rows (decreasing t), lifts from the grid."""
    th = math.radians(theta_deg)
    funs = {'ga': lambda r: r['a'] - r['al'] - 1, 'gb': lambda r: r['be'] - r['b'] - 1,
            'gc2': lambda r: r['a'] - r['b'] - 2, 'kap': lambda r: r['ky'] - r['b'] - 3,
            'lam': lambda r: r['a'] - r['lam']}
    f = funs[key]
    for r0, r1 in zip(rows, rows[1:]):
        if f(r0) > 0 >= f(r1):
            hi, lo = r0['t'], r1['t']; ref = r0
            for _ in range(it):
                mid = (hi + lo) / 2
                rm = phases(th, mid, ref)
                if f(rm) > 0: hi = mid; ref = rm
                else: lo = mid
            return (lo + hi) / 2, phases(th, (lo + hi) / 2, ref)
    return None, None


def job(args):
    part, thd = args
    out = {'theta': thd}
    if part in ('A', 'D'):
        rows = track(thd, 3.0, 0.1)
        ta, ra = root(thd, rows, 'ga')
        out['t_sharp'] = ta
        out['gb_at_t_sharp'] = ra['be'] - ra['b'] if ra else None
        ga = [r['a'] - r['al'] for r in rows]
        # monotonicity of g_a on the grid above the root
        out['ga_increasing_on_grid_above_0.2'] = all(x > y for x, y, r in zip(ga, ga[1:], rows[1:]) if r['t'] > 0.2)
        if part == 'D':
            for key in ('gb', 'gc2', 'lam', 'kap'):
                out['t_' + key] = root(thd, rows, key)[0]
    if part in ('B', 'C'):
        rows = track(thd, 3.0, 0.15)
        tk, rk = root(thd, rows, 'kap')
        out['t_kappa'] = tk
        if rk is not None:
            m1, m2 = H_margin(rk)
            out['H_margin'] = min(m1, m2); out['H_parts'] = (m1, m2)
            out['S_margin'] = min(rk['ky'], rk['b'] + 3) - rk['om']
            out['om_minus_a'] = rk['om'] - rk['a']
            out['ga'] = rk['a'] - rk['al']; out['gb'] = rk['be'] - rk['b']; out['gc'] = rk['a'] - rk['b']
            out['a_minus_iota'] = rk['a'] - rk['iy']
            out['phases'] = {k: rk[k] for k in ('a', 'b', 'al', 'be', 'ky', 'iy', 'om')}
    if part == 'E':
        rows = track(thd, 3.0, 0.2, q=0.9)
        out['phase_iO1_minus_alpha'] = [(round(r['t'], 4), r['b1'] - r['al']) for r in rows]
    if part == 'F':
        rows = track(thd, 3.0, 1e-3, q=0.96)
        ga = [(r['t'], r['a'] - r['al']) for r in rows]; gb = [(r['t'], r['be'] - r['b']) for r in rows]
        out['ga_small_t'] = ga[-3:]; out['gb_small_t'] = gb[-3:]
        out['ga_monotone'] = all(x[1] > y[1] for x, y in zip(ga, ga[1:]))
        out['gb_monotone'] = all(x[1] > y[1] for x, y in zip(gb, gb[1:]))
        out['min_ga'] = min(g for _, g in ga); out['min_gb'] = min(g for _, g in gb)
    if part == 'G':
        # the wall g_b = 1 of the canonical path: is there a glued heart P(beta - 1, beta] (which holds
        # B_b and O(-1)[1] at its top phase, so that Omega(1)|_Y would be strictly semistable)?  With
        # O[-3] in it, the conditions are a - beta > 2 and alpha - beta < 2; with O[-2], alpha - beta < 1.
        rows = track(thd, 3.0, 0.1)
        tb, rb = root(thd, rows, 'gb')
        out['t_b'] = tb
        if rb is not None:
            out['ga_at_t_b'] = rb['a'] - rb['al']
            out['a_minus_beta_minus_2'] = rb['a'] - rb['be'] - 2
            out['alpha_minus_beta'] = rb['al'] - rb['be']
            out['lam_minus_a'] = rb['lam'] - rb['a']
    return part, out


ANG = {
    'A': (15, 20, 25, 30, 40, 45, 50, 60, 70, 75, 80, 85, 89),
    'B': (45, 50, 60, 70, 80, 89),
    'C': (10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 30, 35, 40, 55, 65, 75, 85, 88),
    'D': (30, 45, 60, 80),
    'E': (30, 60),
    'F': (20, 45, 80),
    'G': (30, 45, 50, 60, 70, 80, 89),
}

if __name__ == '__main__':
    parts = sys.argv[1:] or list('ABCDEFG')
    here = os.path.dirname(os.path.abspath(__file__))
    tasks = [(p, a) for p in parts for a in ANG[p]]
    res = {}
    with Pool(min(16, len(tasks))) as pool:
        for p, o in pool.imap_unordered(job, tasks):
            res.setdefault(p, []).append(o)
            print(p, json.dumps(o, default=str)[:400], flush=True)
    for p in res:
        res[p].sort(key=lambda o: o['theta'])
    os.makedirs(os.path.join(here, 'output'), exist_ok=True)
    with open(os.path.join(here, 'output', 'indep_contour_%s.json' % ''.join(parts)), 'w') as fh:
        json.dump(res, fh, indent=1, default=str)
