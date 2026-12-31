# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The six cases of the paper as data for rays_engine: ambient ring, classes, spectrum, starting decomposition.

Each constructor returns a dict with
  lat      the ambient lattice in the basis (exceptional classes of the starting decomposition, atom basis),
  start    function(parameter) -> (Decomposition, theta0) : the decomposition of the paper on its window,
  spec     function(parameter) -> dict label -> complex eigenvalue (label '0' is the atom),
  omega    the canonical class K (the full turn theta -> theta + 2 pi twists by O(K)),
  rot      None, or (order r, divisor D, relabelling) : theta -> theta + 2 pi / r twists by O(D),
  names    dict name -> coordinate vector of named classes, for identification.
Sources: prop:natural-sod, rem:natural-sod-threefold, prop:blp-natural (n = 4 and n = 3),
prop:bll-natural with lem:bll-objects(5) and eq:bll-orders, prop:blpl-natural.
"""
import math, cmath
import numpy as np
import sympy as sp
from rays_engine import Ambient, Lattice, Decomposition, atom_basis

Z3 = cmath.exp(2j * math.pi / 3)


def _build(amb, exc, left_n, span, names_cls):
    """exc: list of (name, class) in the order of the starting decomposition; atom after the first left_n."""
    left = [c for _, c in exc[:left_n]]; right = [c for _, c in exc[left_n:]]
    at = atom_basis(amb, span, left, right)
    lat = Lattice(amb, [c for _, c in exc] + at)
    n = lat.n
    e = lambda i: sp.Matrix([1 if j == i else 0 for j in range(n)])
    names = {nm: lat.coords(c) for nm, c in names_cls.items()}
    for i, (nm, _) in enumerate(exc):
        names.setdefault(nm, e(i))
    return lat, e, len(exc), len(at), names


def _dec(lat, e, m, r, order, left_n, exc_names):
    """order: eigenvalue labels of the exceptional objects, in the order of the decomposition."""
    comps = [dict(label=order[i], vecs=[e(i)], word=exc_names[i]) for i in range(left_n)]
    comps.append(dict(label='0', vecs=[e(m + k) for k in range(r)], word='A'))
    comps += [dict(label=order[i], vecs=[e(i)], word=exc_names[i]) for i in range(left_n, m)]
    return Decomposition(lat, comps, '0')


# ---------------------------------------------------------------- cubic fourfold and threefold
def cubic(n):
    h = sp.Symbol('h')
    amb = Ambient([h], [h**(n + 2)], [h] * (n + 2), 3 * h, h**(n + 1), n + 1)
    O = lambda k: amb.ex(k * h)
    span = [O(k) for k in range(-3, 4)]
    if n == 4:
        exc = [('O(-1)', O(-1)), ('O', O(0)), ('O(1)', O(1))]; order = ['z1', 'z0', 'z2']
        spec = lambda _=None: {'z0': 9, 'z1': 9 * Z3, 'z2': 9 * Z3**2, '0': 0}
        rot = (3, -h, {'z0': 'z1', 'z1': 'z2', 'z2': 'z0', '0': '0'}); th0 = math.pi / 12
    else:
        T = 6 * math.sqrt(3)
        exc = [('O(-1)', O(-1)), ('O', O(0))]; order = ['m', 'p']
        spec = lambda _=None: {'p': T, 'm': -T, '0': 0}
        rot = (2, -h, {'p': 'm', 'm': 'p', '0': '0'}); th0 = math.pi / 4
    names_cls = {'O(%d)' % k: O(k) for k in range(-4, 4)}
    lat, e, m, r, names = _build(amb, exc, 1, span, names_cls)
    start = lambda _=None: (_dec(lat, e, m, r, order, 1, [nm for nm, _ in exc]), th0)
    return dict(lat=lat, start=start, spec=spec, omega=-(n - 1) * h, rot=rot, names=names, amb=amb)


# ---------------------------------------------------------------- point blow-ups
def _point_amb(N):
    """Bl_p P^N, hypersurface 3H - E."""
    H, E = sp.symbols('H E')
    rels = [H * E, H**(N + 1), E**(N + 1), H**N - (-1)**(N - 1) * E**N]
    amb = Ambient([H, E], rels, [H - E] * N + [E, H], 3 * H - E, H**N, N)
    return amb, H, E


def point_fourfold():
    amb, H, E = _point_amb(5)
    P = lambda k: amb.ex(k * H)
    jE = lambda m: amb.red(amb.ex(-m * E) - amb.ex(-(m + 1) * E))
    lb = lambda a, b: amb.ex(a * H + b * E)
    a, b, c = jE(-2), jE(-1), jE(0)
    F0 = amb.red(a - 3 * b + P(-1))
    span = [lb(i, j) for i in range(-2, 3) for j in range(-2, 3)]
    # basis: the exceptional objects of D^A; the other regimes are expressed in it
    exc = [('b', b), ('p-1', P(-1)), ('F0', F0), ('O', P(0)), ('p1', P(1)), ('c', c)]
    names_cls = {'a': a, 'm': lb(-1, 1), 'n': lb(1, -1), 'O(-E)': lb(0, -1), 'O(E)': lb(0, 1)}
    for i in range(-3, 4):
        for j in range(-3, 4):
            names_cls.setdefault('O(%dH%+dE)' % (i, j), lb(i, j))
    for k in range(-5, 4):
        names_cls.setdefault('jO_E(%d)' % k, jE(k))
    lat, e, m, r, names = _build(amb, exc, 3, span, names_cls)

    def spectrum(s):
        s = float(s)
        A, B, C = (1 - 4 * s)**2, 27 * (1 - 36 * s), -19683 * s
        d = math.sqrt(B * B - 4 * A * C)
        Up, Um = (-B + d) / (2 * A), (-B - d) / (2 * A)
        up, rS = Up**(1 / 3), (-Um)**(1 / 3)
        ev = {'x%d' % k: up * Z3**k for k in range(3)}
        ev.update({'e%d' % k: -rS * Z3**k for k in range(3)})
        ev['0'] = 0
        return ev

    def beta(s):
        ev = spectrum(s)
        return cmath.phase(ev['x1'] - ev['e0'])

    def start(s):
        bt = beta(s)
        comp = lambda nm, lab: dict(label=lab, vecs=[names[nm]], word=nm)
        atom = dict(label='0', vecs=[e(m + k) for k in range(r)], word='A')
        if bt < math.pi / 3:           # regime A on (0, min(beta, pi/3 - beta))
            row = [('b', 'e2'), ('p-1', 'x1'), ('F0', 'e0'), None, ('O', 'x0'), ('p1', 'x2'), ('c', 'e1')]
            th0 = 0.5 * min(bt, math.pi / 3 - bt)
        else:                          # regime B on (0, min(beta - pi/3, 2pi/3 - beta))
            row = [('m', 'x1'), ('b', 'e2'), ('F0', 'e0'), None, ('O', 'x0'), ('c', 'e1'), ('n', 'x2')]
            th0 = 0.5 * min(bt - math.pi / 3, 2 * math.pi / 3 - bt)
        comps = [atom if x is None else comp(*x) for x in row]
        return Decomposition(lat, comps, '0'), th0

    rl = {'x0': 'x1', 'x1': 'x2', 'x2': 'x0', 'e0': 'e1', 'e1': 'e2', 'e2': 'e0', '0': '0'}
    return dict(lat=lat, start=start, spec=spectrum, omega=-3 * (H - E), rot=(3, -(H - E), rl), names=names,
                amb=amb, beta=beta)


def point_threefold():
    amb, H, E = _point_amb(4)
    P = lambda k: amb.ex(k * H)
    jE = lambda m: amb.red(amb.ex(-m * E) - amb.ex(-(m + 1) * E))
    lb = lambda a, b: amb.ex(a * H + b * E)
    span = [lb(i, j) for i in range(-2, 3) for j in range(-2, 3)]
    exc = [('b', jE(-1)), ('p-1', P(-1)), ('O', P(0)), ('c', jE(0))]
    names_cls = {'m': lb(-1, 1), 'O(-E)': lb(0, -1)}
    for i in range(-3, 4):
        for j in range(-3, 4):
            names_cls.setdefault('O(%dH%+dE)' % (i, j), lb(i, j))
    for k in range(-5, 4):
        names_cls.setdefault('jO_E(%d)' % k, jE(k))
    lat, e, m, r, names = _build(amb, exc, 2, span, names_cls)

    def spectrum(s):
        s = float(s)
        A, B, C = (1 - 4 * s)**2, 4 * (1 - 36 * s), -432 * s
        d = math.sqrt(B * B - 4 * A * C)
        Vp, Vm = (-B + d) / (2 * A), (-B - d) / (2 * A)
        u, rS = math.sqrt(Vp), math.sqrt(-Vm)
        return {'x0': u, 'x1': -u, 'e0': -1j * rS, 'e1': 1j * rS, '0': 0}

    def beta(s):
        ev = spectrum(s)
        return cmath.phase(ev['x0'] + ev['e1'])

    def start(s):                       # D^A on (0, beta)
        return _dec(lat, e, m, r, ['e1', 'x1', 'x0', 'e0'], 2, [nm for nm, _ in exc]), 0.5 * beta(s)

    rl = {'x0': 'x1', 'x1': 'x0', 'e0': 'e1', 'e1': 'e0', '0': '0'}
    return dict(lat=lat, start=start, spec=spectrum, omega=-2 * (H - E), rot=(2, -(H - E), rl), names=names,
                amb=amb, beta=beta)


# ---------------------------------------------------------------- continuation of labelled roots
def _track(coeffs, labelled0, p0, p1, steps=400):
    """Follow the labelled roots of the polynomial coeffs(p) from p0 to p1 (geometric steps)."""
    cur = dict(labelled0)
    for k in range(1, steps + 1):
        p = p0 * (p1 / p0)**(k / steps)
        rts = list(np.roots(coeffs(p)))
        new = {}
        for lab, u in sorted(cur.items(), key=lambda kv: kv[0]):
            j = min(range(len(rts)), key=lambda i: abs(rts[i] - u))
            new[lab] = complex(rts.pop(j))
        cur = new
    return cur


# ---------------------------------------------------------------- line
LINE_S = dict(AC=0.01305865832, CB=0.02170557812, BBp=1.15805010319, splus=2.80053)


def line_coeffs(s):
    return [1, -16 * s, 96 * s**2 + 8, -(256 * s**3 + 933 * s), 256 * s**4 - 4696 * s**2 + 16,
            432 * s**3 - 6264 * s, -972 * s**2, 729 * s**3 - 11664 * s]


def line_spectrum(s):
    """Roots of P_s (spectrum of c_1* + 2s), labelled by continuation from s -> 0; '0' is the K3 block."""
    s0 = 1e-4
    rts = sorted(np.roots(line_coeffs(s0)), key=abs)
    tri, sat = rts[:3], rts[3:]
    lab = {}
    lab['x0'] = [u for u in tri if abs(u.imag) < 1e-9][0]
    lab['x+'] = [u for u in tri if u.imag > 1e-9][0]
    lab['x-'] = [u for u in tri if u.imag < -1e-9][0]
    up = sorted([u for u in sat if u.imag > 0], key=lambda u: u.imag)
    dn = sorted([u for u in sat if u.imag < 0], key=lambda u: -u.imag)
    lab['in+'], lab['out+'] = up
    lab['in-'], lab['out-'] = dn
    lab = {k: complex(v) for k, v in lab.items()}
    out = _track(line_coeffs, lab, s0, float(s), steps=max(200, int(600 * abs(math.log(float(s) / s0)) / 10)))
    out['0'] = 0
    return out


def line():
    x, E = sp.symbols('x E')
    H = x + E
    amb = Ambient([x, E], [x**4, H**2 * E], [H] * 2 + [x] * 4 + [E], 3 * H - E, H**5, 5)
    lb = lambda a, b: amb.ex(a * H + b * E)
    Phi = lambda m, k: amb.red(amb.ex(k * H) * (amb.ex(-m * E) - amb.ex(-(m + 1) * E)))
    span = [lb(i, j) for i in range(-2, 3) for j in range(-2, 3)]
    exc = [('Phi-1(-1)', Phi(-1, -1)), ('Phi-1(0)', Phi(-1, 0)), ('p-1', lb(-1, 0)), ('O', lb(0, 0)),
           ('p1', lb(1, 0)), ('Phi0(0)', Phi(0, 0)), ('Phi0(1)', Phi(0, 1))]
    names_cls = {'O(E-H)': lb(-1, 1), 'O(H-E)': lb(1, -1)}
    for m in range(-3, 3):
        for k in range(-3, 4):
            names_cls.setdefault('Phi%d(%d)' % (m, k), Phi(m, k))
    for i in range(-3, 4):
        for j in range(-3, 4):
            names_cls.setdefault('O(%dH%+dE)' % (i, j), lb(i, j))
    lat, e, m, r, names = _build(amb, exc, 3, span, names_cls)
    D = {
        'A': [('Phi-1(-1)', 'out+'), ('Phi-1(0)', 'in+'), ('p-1', 'x+'), None, ('O', 'x0'), ('p1', 'x-'), ('Phi0(0)', 'in-'), ('Phi0(1)', 'out-')],
        'C': [('Phi-1(-1)', 'out+'), ('p-1', 'x+'), ('Phi-1(0)', 'in+'), None, ('O', 'x0'), ('Phi0(0)', 'in-'), ('p1', 'x-'), ('Phi0(1)', 'out-')],
        'B': [('O(E-H)', 'x+'), ('Phi-1(-1)', 'out+'), ('Phi-1(0)', 'in+'), None, ('O', 'x0'), ('Phi0(0)', 'in-'), ('Phi0(1)', 'out-'), ('O(H-E)', 'x-')],
        "B'": [('O(E-H)', 'x+'), ('Phi-1(0)', 'in+'), ('Phi-1(1)', 'out+'), None, ('O', 'x0'), ('Phi0(-1)', 'out-'), ('Phi0(0)', 'in-'), ('O(H-E)', 'x-')],
    }

    def regime(s):
        s = float(s)
        return 'A' if s < LINE_S['AC'] else 'C' if s < LINE_S['CB'] else 'B' if s < LINE_S['BBp'] else "B'"

    def start(s, th0=None):
        from rays_engine import stokes_directions
        spec = line_spectrum(s)
        t1 = stokes_directions(spec, 0.0, math.pi)[0]
        comp = lambda nm, lab: dict(label=lab, vecs=[names[nm]], word=nm)
        atom = dict(label='0', vecs=[e(m + k) for k in range(r)], word='A')
        comps = [atom if z is None else comp(*z) for z in D[regime(s)]]
        return Decomposition(lat, comps, '0'), 0.5 * t1

    return dict(lat=lat, start=start, spec=line_spectrum, omega=-(3 * H - 2 * E), rot=None, names=names, amb=amb,
                regime=regime)


# ---------------------------------------------------------------- plane
def plane_coeffs(g):
    return [1, 3, 3 - 48 * g, 1 - 960 * g, 768 * g**2 - 2424 * g, -(13056 * g**2 + 2268 * g),
            -4096 * g**3 + 3456 * g**2 - 729 * g]


def plane_spectrum(g):
    g0 = 1e-5
    rts = list(np.roots(plane_coeffs(g0)))
    xi = sorted(rts, key=abs)[:3]; et = sorted(rts, key=abs)[3:]
    lab = {}
    for nm, tri in (('x', xi), ('e', et)):
        lab[nm + '0'] = [u for u in tri if abs(u.imag) < 1e-9][0]
        lab[nm + '+'] = [u for u in tri if u.imag > 1e-9][0]
        lab[nm + '-'] = [u for u in tri if u.imag < -1e-9][0]
    lab = {k: complex(v) for k, v in lab.items()}
    out = _track(plane_coeffs, lab, g0, float(g), steps=max(200, int(600 * abs(math.log(float(g) / g0)) / 10)))
    out['0'] = 0
    return out


def plane():
    f, E = sp.symbols('f E')
    H = f + E
    amb = Ambient([f, E], [f**3, H**3 * E], [H] * 3 + [f] * 3 + [E], 3 * H - E, H**5, 5)
    lb = lambda a, b: amb.ex(a * H + b * E)          # O(aH + bE); O(f) = O(H - E)
    span = [lb(i, j) for i in range(-2, 3) for j in range(-2, 3)]
    jEE = amb.red(lb(0, 1) - lb(0, 0))               # j_*O_E(E)
    exc = [('O(-H)', lb(-1, 0)), ('O(-f)', lb(-1, 1)), ('jO_E(E)', jEE), ('O', lb(0, 0)), ('O(f)', lb(1, -1)),
           ('O(H)', lb(1, 0))]
    names_cls = {}
    for i in range(-3, 4):
        for j in range(-3, 4):
            names_cls.setdefault('O(%dH%+dE)' % (i, j), lb(i, j))
    lat, e, m, r, names = _build(amb, exc, 3, span, names_cls)
    order = ['x+', 'e+', 'e0', 'x0', 'e-', 'x-']

    def start(g):
        from rays_engine import stokes_directions
        spec = plane_spectrum(g)
        t1 = stokes_directions(spec, 0.0, math.pi)[0]
        return _dec(lat, e, m, r, order, 3, [nm for nm, _ in exc]), 0.5 * t1

    return dict(lat=lat, start=start, spec=plane_spectrum, omega=-(3 * H - E), rot=None, names=names, amb=amb)
