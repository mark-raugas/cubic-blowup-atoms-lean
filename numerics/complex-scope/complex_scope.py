# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""How far the entry theorems of the blow-ups extend off the real locus.

NUMERICAL ONLY (floating point, numpy roots, mpmath hypergeometric functions).  Not used in
any proof; it illustrates the size of the open set U_D of Corollary tr:cor:complex.

For each centre (point of X, line, point of Y, plane) and each real value rho_0 of the
modulus on a grid, with D the decomposition of the regime of rho_0, the script walks up and
down the vertical segment rho_0 + i y, continuing the eigenvalues by nearest-neighbour
matching, and at each step computes the set of rays theta at which the slopes
c_u = -Im(u e^{-i theta})/pi are strictly ordered as in D (the order (12.1), eq:complex-order).  That set is an intersection of open half-circles, hence an arc; the walk stops
when the arc is empty or two eigenvalues collide.  It reports h_+ and h_-, the heights reached.
For the plane it also checks that Omega_sigma lies in P_0^+ (Corollary tr:cor:complex(3)) through the closed form of
Theorem thm:blpl-H3, continued to complex sigma: positivity of (Omega, conj Omega), the value
(Omega, lambda_3) and the minimum of |(Omega, delta)| over (-2)-classes delta with small
coefficients.

Run from this folder:  python -I complex_scope.py
        (writes output/complex_scope.out.txt)
"""
import cmath
import math
import os
import sys

import numpy as np

ZETA = cmath.exp(2j * math.pi / 3)


# ---------------------------------------------------------------- spectra (nonzero part)
def point_roots(s):
    # nonzero eigenvalues: lambda^3 = U, P_s(U) = (1-4s)^2 U^2 + 27(1-36s) U - 19683 s
    return np.roots([(1 - 4 * s) ** 2, 0, 0, 27 * (1 - 36 * s), 0, 0, -19683 * s])


def threefold_roots(s):
    # lambda^2 = V, Q_s(V) = (1-4s)^2 V^2 + 4(1-36s) V - 432 s
    return np.roots([(1 - 4 * s) ** 2, 0, 4 * (1 - 36 * s), 0, -432 * s])


def line_roots(s):
    return np.roots([1, -16 * s, 96 * s ** 2 + 8, -(256 * s ** 3 + 933 * s),
                     256 * s ** 4 - 4696 * s ** 2 + 16, 432 * s ** 3 - 6264 * s,
                     -972 * s ** 2, 729 * s ** 3 - 11664 * s])


def plane_roots(sg):
    return np.roots([1, 3, 3 - 48 * sg, 1 - 960 * sg, 768 * sg ** 2 - 2424 * sg,
                     -(13056 * sg ** 2 + 2268 * sg), -4096 * sg ** 3 + 3456 * sg ** 2 - 729 * sg])


# ---------------------------------------------------------------- labels at real points
def label_point(s):
    r = point_roots(s)
    up = max(r, key=lambda z: z.real if abs(z.imag) < 1e-9 else -1e9).real   # u_+ > 0
    rs = -min(r, key=lambda z: z.real if abs(z.imag) < 1e-9 else 1e9).real   # r_S > 0
    lab = {'xi0': up, 'xi1': up * ZETA, 'xi2': up * ZETA ** 2,
           'eta0': -rs, 'eta1': -rs * ZETA, 'eta2': -rs * ZETA ** 2}
    return {k: complex(min(r, key=lambda z: abs(z - v))) for k, v in lab.items()}


def label_threefold(s):
    r = threefold_roots(s)
    up = max(z.real for z in r if abs(z.imag) < 1e-9)
    rs = max(z.imag for z in r if abs(z.real) < 1e-9)
    lab = {'xi0': up, 'xi1': -up, 'eta0': -1j * rs, 'eta1': 1j * rs}
    return {k: complex(min(r, key=lambda z: abs(z - v))) for k, v in lab.items()}


def track_real(rootfun, start_labels, s_from, s_to, n=4000):
    """Continue labelled roots along the real segment [s_from, s_to] (geometric grid)."""
    lab = dict(start_labels)
    for s in np.geomspace(s_from, s_to, n)[1:]:
        r = list(rootfun(s))
        new = {}
        for k, v in lab.items():
            j = min(range(len(r)), key=lambda i: abs(r[i] - v))
            new[k] = complex(r.pop(j))
        lab = new
    return lab


def label_line(s):
    s_small = 1e-6
    r = line_roots(s_small)
    xi0 = max((z for z in r if abs(z.imag) < 1e-6), key=lambda z: z.real)
    upper = sorted((z for z in r if z.imag > 1e-6), key=lambda z: abs(z))
    xip = upper[0]                                   # the xi-triple tends to 0
    sat = sorted(upper[1:], key=lambda z: z.imag)    # eta_in has the smaller imaginary part
    lab = {'xi0': xi0, 'xi+': xip, 'xi-': xip.conjugate(), 'ein+': sat[0], 'eout+': sat[1],
           'ein-': sat[0].conjugate(), 'eout-': sat[1].conjugate()}
    lab = {k: complex(min(r, key=lambda z: abs(z - v))) for k, v in lab.items()}
    return track_real(line_roots, lab, s_small, s)


def label_plane(sg):
    s_small = 1e-7
    r = plane_roots(s_small)
    reals = sorted((z.real for z in r if abs(z.imag) < 1e-7))
    upper = sorted((z for z in r if z.imag > 1e-7), key=lambda z: abs(z))
    lab = {'xi0': reals[-1], 'eta0': reals[0], 'xi+': upper[0], 'xi-': upper[0].conjugate(),
           'eta+': upper[1], 'eta-': upper[1].conjugate()}
    lab = {k: complex(min(r, key=lambda z: abs(z - v))) for k, v in lab.items()}
    return track_real(plane_roots, lab, s_small, sg)


# ---------------------------------------------------------------- orders of the decompositions
ORDERS = {
    'point': {'A': ['eta2', 'xi1', 'eta0', 'Z', 'xi0', 'xi2', 'eta1'],
              'B': ['xi1', 'eta2', 'eta0', 'Z', 'xi0', 'eta1', 'xi2'],
              'C': ['xi1', 'eta2', 'eta0', 'Z', 'xi0', 'xi2', 'eta1']},
    'threefold': {'A': ['eta1', 'xi1', 'Z', 'xi0', 'eta0'],
                  'B': ['xi1', 'eta1', 'Z', 'eta0', 'xi0']},
    'line': {'A': ['eout+', 'ein+', 'xi+', 'Z', 'xi0', 'xi-', 'ein-', 'eout-'],
             'C': ['eout+', 'xi+', 'ein+', 'Z', 'xi0', 'ein-', 'xi-', 'eout-'],
             'B': ['xi+', 'eout+', 'ein+', 'Z', 'xi0', 'ein-', 'eout-', 'xi-'],
             "B'": ['xi+', 'ein+', 'eout+', 'Z', 'xi0', 'eout-', 'ein-', 'xi-']},
    'plane': {'-': ['xi+', 'eta+', 'eta0', 'Z', 'xi0', 'eta-', 'xi-']},
}


def arc(labels, order, theta_ref):
    """Open arc of theta near theta_ref with c strictly increasing along `order`.

    c_j < c_{j+1}  <=>  Im((u_j - u_{j+1}) e^{-i theta}) > 0  <=>  theta in (a - pi, a),
    a = arg(u_j - u_{j+1}) (mod 2 pi).  Returns (lo, hi) or None."""
    u = [0j if k == 'Z' else labels[k] for k in order]
    lo, hi = -math.inf, math.inf
    for a_, b_ in zip(u, u[1:]):
        d = a_ - b_
        if abs(d) < 1e-12:
            return None
        a = cmath.phase(d)
        a = theta_ref + ((a - theta_ref) % (2 * math.pi))        # a in [ref, ref + 2pi)
        if a - theta_ref < math.pi:
            l, h = a - math.pi, a                               # contains theta_ref
        else:
            right = (a - math.pi, a)
            left = (a - 3 * math.pi, a - 2 * math.pi)
            l, h = right if right[0] - theta_ref < theta_ref - left[1] else left
        lo, hi = max(lo, l), min(hi, h)
    return (lo, hi) if lo < hi else None


def walk(rootfun, labels0, order, rho0, theta0, sign, ymax, steps, extra=None):
    """Walk rho0 + i*sign*y, y in [0, ymax]; return the height reached and the last arc."""
    lab, ref = dict(labels0), theta0
    last = arc(lab, order, ref)
    if last is None:
        return 0.0, None, 'empty at y=0'
    for y in np.linspace(0, ymax, steps)[1:]:
        rho = rho0 + 1j * sign * y
        r = list(rootfun(rho))
        dmin = min(abs(a - b) for i, a in enumerate(r) for b in r[i + 1:])
        if dmin < 1e-7 * max(1.0, max(abs(z) for z in r)):
            return y, last, 'collision'
        new = {}
        for k, v in lab.items():
            j = min(range(len(r)), key=lambda i: abs(r[i] - v))
            new[k] = complex(r.pop(j))
        lab = new
        a = arc(lab, order, ref)
        if a is None:
            return y, last, 'tie'
        if extra is not None:
            ok, why = extra(rho)
            if not ok:
                return y, last, why
        last, ref = a, 0.5 * (a[0] + a[1])
    return ymax, last, 'ymax'


# ---------------------------------------------------------------- the plane: Omega_sigma
def plane_omega(sg):
    import mpmath as mp
    x = mp.mpc(64 * sg / 27)
    ym = x ** (-mp.mpf(1) / 6) * mp.hyp2f1(mp.mpf(1) / 12, mp.mpf(1) / 12, mp.mpf(2) / 3, x)
    yp = x ** (mp.mpf(1) / 6) * mp.hyp2f1(mp.mpf(5) / 12, mp.mpf(5) / 12, mp.mpf(4) / 3, x)
    g = mp.gamma
    t1 = g(mp.mpf(4) / 3) * g(mp.mpf(7) / 12) ** 2 / (g(mp.mpf(2) / 3) * g(mp.mpf(11) / 12) ** 2)
    t2 = (2 + mp.sqrt(3)) ** 2 * t1
    km = mp.mpf(1)
    kp = -km / (t1 * t2)
    k0 = km * (t1 + t2) / (mp.sqrt(3) * t1 * t2)
    M = mp.matrix([[2, -1, 0], [-1, 2, 1], [0, 1, -2]])          # Mukai form = -chi
    # u in A2 (x) C with (u, l1) = 1, (u, l2) = zeta: solve on span(l1, l2)
    zeta = mp.exp(2j * mp.pi / 3)
    A = mp.matrix([[M[0, 0], M[1, 0]], [M[0, 1], M[1, 1]]])
    c = mp.lu_solve(A, mp.matrix([1, zeta]))
    u = mp.matrix([c[0], c[1], 0])
    ubar = mp.matrix([mp.conj(c[0]), mp.conj(c[1]), 0])
    xperp = mp.matrix([1, 2, -3])
    Om = 1j * km * ym ** 2 * u + (k0 / 8) * ym * yp * xperp + 1j * kp * yp ** 2 * ubar
    return [complex(Om[i]) for i in range(3)], np.array([[2, -1, 0], [-1, 2, 1], [0, 1, -2]], float)


def plane_condition(sg, deltas):
    Om, M = plane_omega(sg)
    Om = np.array(Om)
    iso = Om @ M @ Om
    pos = (Om @ M @ Om.conj()).real
    l3 = (Om @ M @ np.array([0, 0, 1.0]))
    nrm = math.sqrt(abs(pos))
    mind = min(abs(Om @ M @ d) for d in deltas) / nrm
    return pos, abs(iso) / nrm ** 2, abs(l3) / nrm, mind


def minus2_classes(B=12):
    M = np.array([[2, -1, 0], [-1, 2, 1], [0, 1, -2]])
    out = []
    for a in range(-B, B + 1):
        for b in range(-B, B + 1):
            for c in range(-B, B + 1):
                v = np.array([a, b, c])
                if v @ M @ v == -2:
                    out.append(v.astype(float))
    return out


# ---------------------------------------------------------------- driver
def regime_point(s):
    return 'A' if s < 1 / 36 else ('B' if s > 1 / 36 else None)


def main():
    lines = []
    P = lines.append
    P('complex_scope.py: heights h_+/h_- reached along rho_0 + i y keeping the slope order of D')
    P('(NUMERICAL; nearest-neighbour continuation; step = ymax/steps).')
    P('')
    # point of X: regimes A (s<1/36), C (all s), B (s>1/36); reference ray = middle of window
    P('== point of X (modulus s, D^A, D^B, D^C) ==')
    P(f"{'s0':>10} {'D':>2} {'theta0[deg]':>11} {'h_+':>10} {'stop_+':>10} {'h_-':>10} {'stop_-':>10}")
    for s0 in [0.002, 0.005, 0.01, 0.02, 0.03, 0.05, 0.08, 0.12, 0.16, 0.20, 0.23]:
        lab = label_point(s0)
        up = lab['xi0'].real
        rs = -lab['eta0'].real
        rho = up / rs
        beta = math.atan2(math.sqrt(3) * rho, 2 - rho)
        tmax = min(beta, 2 * math.pi / 3 - beta, math.pi / 6)
        regs = []
        if s0 < 1 / 36:
            regs.append(('A', 0.5 * (math.pi / 3 - beta)))
        if s0 > 1 / 36 and beta - math.pi / 3 > 0:
            regs.append(('B', 0.5 * min(beta - math.pi / 3, tmax)))
        lo = abs(beta - math.pi / 3)
        if lo < tmax:
            regs.append(('C', 0.5 * (lo + tmax)))
        for D, th0 in regs:
            hp, _, wp = walk(point_roots, lab, ORDERS['point'][D], s0, th0, +1, 0.6, 3000)
            hm, _, wm = walk(point_roots, lab, ORDERS['point'][D], s0, th0, -1, 0.6, 3000)
            P(f"{s0:10.4f} {D:>2} {math.degrees(th0):11.3f} {hp:10.4f} {wp:>10} {hm:10.4f} {wm:>10}")
    P('')
    P('== point of Y (modulus s, D^A for theta<beta, D^B for theta>beta) ==')
    P(f"{'s0':>10} {'D':>2} {'theta0[deg]':>11} {'h_+':>10} {'stop_+':>10} {'h_-':>10} {'stop_-':>10}")
    for s0 in [0.002, 0.01, 0.03, 0.08, 0.15, 0.22]:
        lab = label_threefold(s0)
        beta = math.atan2(lab['eta1'].imag, lab['xi0'].real)
        for D, th0 in (('A', 0.5 * beta), ('B', 0.5 * (beta + math.pi / 2))):
            hp, _, wp = walk(threefold_roots, lab, ORDERS['threefold'][D], s0, th0, +1, 0.6, 3000)
            hm, _, wm = walk(threefold_roots, lab, ORDERS['threefold'][D], s0, th0, -1, 0.6, 3000)
            P(f"{s0:10.4f} {D:>2} {math.degrees(th0):11.3f} {hp:10.4f} {wp:>10} {hm:10.4f} {wm:>10}")
    P('')
    P('== line (modulus s, regimes A, C, B, B\') ==')
    P(f"{'s0':>10} {'D':>2} {'theta0[deg]':>11} {'h_+':>10} {'stop_+':>10} {'h_-':>10} {'stop_-':>10}")
    for s0, D in [(0.005, 'A'), (0.01, 'A'), (0.017, 'C'), (0.0333, 'B'), (0.3, 'B'), (1.0, 'B'),
                  (1.3, "B'"), (2.0, "B'")]:
        lab = label_line(s0)
        a0 = arc(lab, ORDERS['line'][D], 1e-4)
        if a0 is None:
            P(f"{s0:10.4f} {D:>2} order of D fails near theta=0+"); continue
        th0 = 0.5 * (max(a0[0], 0.0) + a0[1])
        ymax = 0.5 * s0
        hp, _, wp = walk(line_roots, lab, ORDERS['line'][D], s0, th0, +1, ymax, 3000)
        hm, _, wm = walk(line_roots, lab, ORDERS['line'][D], s0, th0, -1, ymax, 3000)
        P(f"{s0:10.4f} {D:>2} {math.degrees(th0):11.3f} {hp:10.5f} {wp:>10} {hm:10.5f} {wm:>10}"
          f"   (window at y=0: ({math.degrees(max(a0[0],0)):.2f}, {math.degrees(a0[1]):.2f}) deg)")
    P('')
    P('== plane (modulus sigma); (ii): (Om,conj Om) > 0, |(Om,l3)|, min |(Om,delta)| over (-2)-classes ==')
    deltas = minus2_classes(10)
    P(f"(-2)-classes with coefficients in [-10,10]: {len(deltas)}")
    P(f"{'sig0':>8} {'theta0[deg]':>11} {'h_+':>9} {'stop_+':>8} {'h_-':>9} {'stop_-':>8}  checks at sig0 +- i h/2")
    for sg0 in [0.01, 0.05, 0.1, 0.2, 0.3, 0.4]:
        lab = label_plane(sg0)
        a0 = arc(lab, ORDERS['plane']['-'], 1e-4)
        th0 = 0.5 * (max(a0[0], 0.0) + a0[1])
        ymax = 0.5 * sg0

        def extra(rho):
            pos, iso, l3, mind = plane_condition(rho, deltas)
            if pos <= 0:
                return False, 'P0+ pos'
            if mind < 1e-6:
                return False, 'P0+ (-2)'
            return True, ''
        hp, _, wp = walk(plane_roots, lab, ORDERS['plane']['-'], sg0, th0, +1, ymax, 400, extra)
        hm, _, wm = walk(plane_roots, lab, ORDERS['plane']['-'], sg0, th0, -1, ymax, 400, extra)
        ck = []
        for sgn, h in ((+1, hp), (-1, hm)):
            pos, iso, l3, mind = plane_condition(sg0 + 1j * sgn * h / 2, deltas)
            ck.append(f"pos={pos:.3g} iso={iso:.1e} l3={l3:.3g} mind={mind:.3g}")
        P(f"{sg0:8.3f} {math.degrees(th0):11.3f} {hp:9.4f} {wp:>8} {hm:9.4f} {wm:>8}  " + ' | '.join(ck))
    out = '\n'.join(lines) + '\n'
    sys.stdout.write(out)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'complex_scope.out.txt'), 'w') as f:
        f.write(out)


if __name__ == '__main__':
    main()
