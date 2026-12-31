# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Further checks for the sweep of run_rays.py.

(1) Duality.  At a real point, Z_z(F) = conj Z_{bar z}(F^vee) (lem:bll-duality, whose proof is general), so
    D_{-theta} is the dual of D_theta in reversed order with conjugated eigenvalues, and
    D_{2 pi - theta} = (D_theta)^vee (x) omega.  Checked at the class level at theta0.
    Where c_1 = r c: D_{2 pi / r - theta} = (D_theta)^vee (x) O(-c), also checked.
(2) Certified separation of the Stokes directions (ball arithmetic, python-flint): the pairs of
    eigenvalues are grouped by direction mod pi; coincidences forced by the symmetries are exact
    (conjugate pairs and real pairs: exact zeros in ball arithmetic; Z/3 and Z/2 orbits: a
    polynomial identity in u_+, r_S), all other pairs of directions are certified distinct, and a
    certified lower bound for the least angle between distinct directions is printed.
(3) Line: at each threshold s*, the decompositions on the common ray psi = theta_1(s*)/2 computed from
    s*(1 - 1e-3) and from s*(1 + 1e-3) coincide.
(4) If 0 is an interior point of the convex hull of the other eigenvalues, the atom is interior at
    every admissible ray (the converse fails when 0 lies on an edge of the hull, e.g. for Y; the exact
    criterion is that 0 is not a vertex, tr:cor:rays); the sufficient condition is checked on
    a grid of the parameter (floating point).
Run:  python -I check_rays.py > output/check_rays.txt
"""
import sys, os, math, cmath, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import numpy as np
from flint import arb, acb, fmpz_poly, fmpq, ctx
import rays_cases as C
from rays_engine import sweep, dualized, stokes_directions, slope

ctx.prec = 200
R = sp.Rational
ALLOK = True

def say(ok, msg):
    global ALLOK
    ALLOK &= bool(ok)
    print('  [%s] %s' % ('ok' if ok else 'FAIL', msg))

# ------------------------------------------------------------------ (1) duality
CONJ = {
    'X': {'z0': 'z0', 'z1': 'z2', 'z2': 'z1', '0': '0'},
    'Y': {'p': 'p', 'm': 'm', '0': '0'},
    'BlpX': {'x0': 'x0', 'x1': 'x2', 'x2': 'x1', 'e0': 'e0', 'e1': 'e2', 'e2': 'e1', '0': '0'},
    'BlpY': {'x0': 'x0', 'x1': 'x1', 'e0': 'e1', 'e1': 'e0', '0': '0'},
    'line': {'x0': 'x0', 'x+': 'x-', 'x-': 'x+', 'in+': 'in-', 'in-': 'in+', 'out+': 'out-', 'out-': 'out+', '0': '0'},
    'plane': {'x0': 'x0', 'x+': 'x-', 'x-': 'x+', 'e0': 'e0', 'e+': 'e-', 'e-': 'e+', '0': '0'},
}
CASES = {
    'X': (C.cubic, (4,), [None]), 'Y': (C.cubic, (3,), [None]),
    'BlpX': (C.point_fourfold, (), [R(1, 1000), R(1, 100), R(1, 30), R(1, 20), R(1, 8)]),
    'BlpY': (C.point_threefold, (), [R(1, 100), R(1, 20)]),
    'line': (C.line, (), [R(1, 100), R(17, 1000), R(1, 30), R(13, 10)]),
    'plane': (C.plane, (), [R(1, 100), R(1, 10), R(2, 5)]),
}
built = {k: f(*a) for k, (f, a, _) in CASES.items()}

print('(1) duality at the class level')
for name, (_, _, params) in CASES.items():
    case = built[name]
    for p in params:
        spec = case['spec'](p)
        dec0, th0 = case['start'](p)
        d = dec0.copy()
        sweep(d, spec, th0, 2 * math.pi - th0, verbose=False)
        ref = dualized(dec0, CONJ[name], case['omega'])
        ok = d.labels() == ref.labels() and d.same_spaces(ref)
        msg = '%s, parameter %s: D(2pi - theta0) = D(theta0)^vee (x) omega' % (name, p)
        if case['rot']:
            r, Dv, rl = case['rot']
            d2 = dec0.copy()
            if 2 * math.pi / r - th0 > th0:
                sweep(d2, spec, th0, 2 * math.pi / r - th0, verbose=False)
                conj_rot = {a: rl[CONJ[name][a]] for a in CONJ[name]}
                ref2 = dualized(dec0, conj_rot, Dv)
                ok2 = d2.labels() == ref2.labels() and d2.same_spaces(ref2)
                ok &= ok2
                msg += '; D(2pi/%d - theta0) = D(theta0)^vee (x) O(-c_1/%d): %s' % (r, r, ok2)
        say(ok, msg)

# ------------------------------------------------------------------ (2) certified directions
print('\n(2) certified separation of the Stokes directions')

def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]

def cluster_real(vecs):
    """vecs: dict pair -> (arb, arb) difference vector in a real basis.  Cluster by certified
    non-parallelism; exact zeros of the cross product (ball exactly 0) are coincidences."""
    pairs = list(vecs)
    clusters = []
    for pr in pairs:
        placed = False
        for cl in clusters:
            c = cross(vecs[pr], vecs[cl[0]])
            if c == 0:                         # exact zero ball
                cl.append(pr); placed = True; break
        if not placed:
            clusters.append([pr])
    sep = None
    for i, j in itertools.combinations(range(len(clusters)), 2):
        a, b = vecs[clusters[i][0]], vecs[clusters[j][0]]
        c = cross(a, b)
        if c.contains(0):
            return clusters, None
        na = (a[0] * a[0] + a[1] * a[1]).sqrt(); nb = (b[0] * b[0] + b[1] * b[1]).sqrt()
        sn = (abs(c) / (na * nb)).lower()      # |sin| of the angle between the directions (in the real basis)
        sep = sn if sep is None else min(sep, sn)
    return clusters, sep

def arb_roots_conj(coeffs_fmpq):
    """Certified roots of a rational polynomial, as (re, im) with exact conjugate symmetry."""
    den = 1
    for c in coeffs_fmpq:
        den = den * c.q // math.gcd(int(den), int(c.q))
    P = fmpz_poly([int(c * den) for c in reversed(coeffs_fmpq)])
    rts = P.complex_roots()
    out = []
    for z, mult in rts:
        assert mult == 1
        out.append(z)
    return out

def certify_conj_case(name, coeffs, spec_float, params):
    for p in params:
        q = fmpq(int(p.p), int(p.q))
        rts = arb_roots_conj(coeffs(q))
        spec = spec_float(p)
        lab = {}
        for a, u in spec.items():
            if a == '0':
                lab[a] = (arb(0), arb(0)); continue
            if u.imag < -1e-12:
                continue
            j = min(range(len(rts)), key=lambda i: abs(complex(rts[i]) - u))
            z = rts[j]
            im = z.imag if abs(u.imag) > 1e-12 else arb(0)
            if abs(u.imag) <= 1e-12:
                assert z.imag.contains(0)
            lab[a] = (z.real, im)
        for a, u in spec.items():
            if a != '0' and u.imag < -1e-12:
                b = CONJ[name][a]
                lab[a] = (lab[b][0], -lab[b][1])
        vecs = {}
        for a, b in itertools.combinations(lab, 2):
            if CONJ[name][a] == b and a != b:          # conjugate pair: the difference is exactly imaginary
                vecs[(a, b)] = (arb(0), 2 * lab[a][1])
            else:
                vecs[(a, b)] = (lab[a][0] - lab[b][0], lab[a][1] - lab[b][1])
        clusters, sep = cluster_real(vecs)
        nfloat = len(stokes_directions(spec, -1e-6, math.pi - 1e-6))
        multi = [cl for cl in clusters if len(cl) > 1]
        say(sep is not None and len(clusters) == nfloat,
            '%s, parameter %s: %d distinct directions mod pi (floating point: %d), certified; least |sin angle| >= %s; '
            'exact coincidences: %s' % (name, p, len(clusters), nfloat, sep, multi))

def line_coeffs_q(s):
    return [fmpq(1), -16 * s, 96 * s**2 + 8, -(256 * s**3 + 933 * s), 256 * s**4 - 4696 * s**2 + 16,
            432 * s**3 - 6264 * s, -972 * s**2, 729 * s**3 - 11664 * s]

def plane_coeffs_q(g):
    return [fmpq(1), fmpq(3), 3 - 48 * g, 1 - 960 * g, 768 * g**2 - 2424 * g, -(13056 * g**2 + 2268 * g),
            -4096 * g**3 + 3456 * g**2 - 729 * g]

certify_conj_case('line', line_coeffs_q, C.line_spectrum, CASES['line'][2])
certify_conj_case('plane', plane_coeffs_q, C.plane_spectrum, CASES['plane'][2])

# point blow-ups: eigenvalues in the real basis (1, zeta) resp. (1, i), coefficients polynomial in u, r
u_, r_ = sp.symbols('u r', positive=True)
def certify_point(name, vec_sym, ur, params):
    for p in params:
        uu, rr = ur(p)
        vs = {(a, b): (vec_sym[a][0] - vec_sym[b][0], vec_sym[a][1] - vec_sym[b][1])
              for a, b in itertools.combinations(vec_sym, 2)}
        pairs = list(vs)
        clusters = []
        ok = True
        for pr in pairs:
            for cl in clusters:
                if sp.expand(cross(vs[pr], vs[cl[0]])) == 0:      # identity in u, r: forced by the symmetry
                    cl.append(pr); break
            else:
                clusters.append([pr])
        ev = lambda e: arb_eval(e, uu, rr)
        for i, j in itertools.combinations(range(len(clusters)), 2):
            c = ev(sp.expand(cross(vs[clusters[i][0]], vs[clusters[j][0]])))
            ok &= not c.contains(0)
        spec = built[name]['spec'](p)
        nfloat = len(stokes_directions(spec, -1e-6, math.pi - 1e-6))
        say(ok and len(clusters) == nfloat, '%s, parameter %s: %d distinct directions mod pi (floating point: %d), '
            'certified distinct; coincidences are identities in (u_+, r_S)' % (name, p, len(clusters), nfloat))

def arb_eval(e, uu, rr):
    P = sp.Poly(e, u_, r_)
    tot = arb(0)
    for (i, j), c in P.terms():
        tot += arb(int(c.p)) / arb(int(c.q)) * uu**i * rr**j
    return tot

def ur_X(s):
    s = arb(int(s.p)) / arb(int(s.q))
    A, B, Cc = (1 - 4 * s)**2, 27 * (1 - 36 * s), -19683 * s
    d = (B * B - 4 * A * Cc).sqrt()
    return ((-B + d) / (2 * A)).root(3), (-((-B - d) / (2 * A))).root(3)

def ur_Y(s):
    s = arb(int(s.p)) / arb(int(s.q))
    A, B, Cc = (1 - 4 * s)**2, 4 * (1 - 36 * s), -432 * s
    d = (B * B - 4 * A * Cc).sqrt()
    return ((-B + d) / (2 * A)).sqrt(), (-((-B - d) / (2 * A))).sqrt()

zk = [(1, 0), (0, 1), (-1, -1)]                       # 1, zeta, zeta^2 in the basis (1, zeta)
vecX = {'x%d' % k: (u_ * zk[k][0], u_ * zk[k][1]) for k in range(3)}
vecX.update({'e%d' % k: (-r_ * zk[k][0], -r_ * zk[k][1]) for k in range(3)})
vecX['0'] = (sp.Integer(0), sp.Integer(0))
certify_point('BlpX', vecX, ur_X, CASES['BlpX'][2])
vecY = {'x0': (u_, 0), 'x1': (-u_, 0), 'e0': (0, -r_), 'e1': (0, r_), '0': (sp.Integer(0), sp.Integer(0))}
certify_point('BlpY', vecY, ur_Y, CASES['BlpY'][2])

# ------------------------------------------------------------------ (3) line thresholds
print('\n(3) line: the two sides of each threshold agree on a common ray')
case = built['line']
for nm, sstar in (('s_AC', C.LINE_S['AC']), ('s_CB', C.LINE_S['CB']), ("s_BB'", C.LINE_S['BBp'])):
    spec_star = C.line_spectrum(sstar)
    ties = stokes_directions(spec_star, 1e-5, math.pi)
    psi = 0.5 * ties[0]
    res = []
    for sgn in (-1, 1):
        s = sstar * (1 + sgn * 1e-3)
        spec = case['spec'](s)
        d, th0 = case['start'](s)
        assert th0 < psi
        sweep(d, spec, th0, psi, verbose=False)
        okl = d.check_slopes(spec_star, psi) and d.check_semiorthogonal()
        res.append((d, okl, case['regime'](s)))
    same = res[0][0].labels() == res[1][0].labels() and res[0][0].same_spaces(res[1][0])
    say(same and res[0][1] and res[1][1],
        '%s = %.8f: theta_1(s*) = %.4f deg, psi = %.5f; regimes %s / %s give the same decomposition, '
        'slope-ordered at s*: %s' % (nm, sstar, math.degrees(ties[0]), psi, res[0][2], res[1][2], ' '.join(res[0][0].labels())))
    ids = []
    for c in res[0][0].comps:
        hit = [n for n, v in case['names'].items() if len(c['vecs']) == 1 and (v == c['vecs'][0] or v == -c['vecs'][0])]
        ids.append(hit[0] if hit else ('[atom]' if len(c['vecs']) > 1 else '?'))
    print('        classes at the threshold: ' + ' | '.join(ids))

# ------------------------------------------------------------------ (4) convex hull
print('\n(4) 0 in the interior of the convex hull of the nonzero eigenvalues (grid, floating point)')
def interior(spec):
    args = sorted(cmath.phase(u) for a, u in spec.items() if a != '0')
    gaps = [args[i + 1] - args[i] for i in range(len(args) - 1)] + [args[0] + 2 * math.pi - args[-1]]
    return max(gaps) < math.pi - 1e-9, math.pi - max(gaps)

for name, grid in (('BlpX', np.linspace(0.001, 0.249, 125)), ('BlpY', np.linspace(0.001, 0.249, 125)),
                   ('line', np.exp(np.linspace(math.log(1e-3), math.log(2.79), 160))),
                   ('plane', np.exp(np.linspace(math.log(1e-4), math.log(27 / 64 * 0.999), 120)))):
    res = [interior(built[name]['spec'](float(p))) for p in grid]
    say(all(r[0] for r in res), '%s: %d grid points in [%.4g, %.4g]; least margin pi - (largest angular gap) = %.4f'
        % (name, len(grid), grid[0], grid[-1], min(r[1] for r in res)))

print('\nALL CHECKS PASS' if ALLOK else '\nSOME CHECK FAILED')
