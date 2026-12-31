# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent analytic check of Table rays:tab:X.

Quantum central charge of the cubic fourfold X at tau = 0 from its I-function (index 3, J = I):
    Z_z(alpha) = (2 pi)^2 int_X I(z^{-3}) . alpha,   I(y) = sum_d y^{d - h} prod_{k=1}^{3d} (3h - k) / prod_{k=1}^{d} (h - k)^6,
alpha = Gamma^_X Ch F, Gamma^_X = Gamma(1+h)^6 / Gamma(1+3h), int_X = int_{P^5} 3h (the same convention as
eq:blp-Z for the blow-up).  For each interval of Table rays:tab:X in (0, 2pi/3) and a ray in its middle,
the claimed exceptional classes F carrying u are tested along five rays of the sector |arg z - theta| < pi/2:
R_F = e^{u/z} z^{-2} Z_z(F) must have spreads over the rays that decrease with t; the atom (classes of A_X)
must have z^{-1} Z_z -> varpi, the same on every interval.  Controls: the objects of the neighbouring
interval that the table says have mutated.
Run:  python -I x_charge_rays.py > output/x_charge_rays.txt
"""
import math, cmath
import mpmath as mp
from fractions import Fraction as Fr

mp.mp.dps = 120
N = 6          # H^*(P^5) truncated at h^6 = 0

def pmul(p, q):
    r = [0] * N
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j in range(N - i):
            r[i + j] += a * q[j]
    return r

def pfun(co, a, one, zero):
    out = [one * co[0]] + [zero] * (N - 1)
    pw = [one] + [zero] * (N - 1)
    for k in range(1, N):
        pw = pmul(pw, a)
        out = [x + co[k] * y for x, y in zip(out, pw)]
    return out

def integ_X(p):
    return 3 * p[4]          # int_X a = int_{P^5} 3h a, int_{P^5} h^5 = 1

def inv_shift(a, k, one, zero):
    return pfun([-one / k * (one / k) ** j for j in range(N)], a, one, zero)

# exact Euler form on X
def fexp(a):
    return pfun([Fr(1, math.factorial(k)) for k in range(N)], a, Fr(1), Fr(0))
hF = [Fr(0), Fr(1)] + [Fr(0)] * 4
def ftodd(a):
    return pfun([Fr(1), Fr(1, 2), Fr(1, 12), Fr(0), Fr(-1, 720), Fr(0)], a, Fr(1), Fr(0))
def fitodd(a):
    return pfun([Fr((-1) ** k, math.factorial(k + 1)) for k in range(N)], a, Fr(1), Fr(0))
TD = [Fr(1)] + [Fr(0)] * 5
for _ in range(6):
    TD = pmul(TD, ftodd(hF))
TD = pmul(TD, fitodd([3 * x for x in hF]))

def ch(F):
    out = [Fr(0)] * N
    for k, m in F.items():
        out = [x + m * y for x, y in zip(out, fexp([k * x for x in hF]))]
    return out

def chi(F, G):
    d = [c * (-1) ** i for i, c in enumerate(ch(F))]
    return integ_X(pmul(pmul(d, ch(G)), TD))

def O(k):
    return {k: 1}
def kadd(F, G, c=1):
    d = dict(F)
    for k, v in G.items():
        d[k] = d.get(k, 0) + c * v
    return {k: v for k, v in d.items() if v != 0}
def lmut(e, F):
    return kadd(F, e, -chi(e, F))
def rmut(e, F):
    return kadd(F, e, -chi(F, e))

def atom_classes():
    """A_2: classes v in span(O(-2..3)) with chi(O(k), v) = 0 for k = 0, 1, 2 (Kuznetsov's <A_X, O, O(1), O(2)>),
    modulo numerical equivalence; two independent ones"""
    import sympy as sp
    cands = [O(k) for k in range(-2, 4)]
    M = sp.Matrix([[chi(O(k), c) for c in cands] for k in range(3)])
    out = []
    for v in M.nullspace():
        v = v * sp.lcm([x.q for x in v])
        F = {}
        for co, c in zip(v, cands):
            if co != 0:
                F = kadd(F, c, int(co))
        out.append(F)
    # numerical rank of the ambient lattice is 5, so the nullspace (dim 3) contains one trivial class
    span = [O(k) for k in range(0, 5)]
    basis, rows = [], []
    for F in out:
        r = [chi(F, g) for g in span]
        if sp.Matrix(rows + [r]).rank() > len(rows):
            basis.append(F); rows.append(r)
    return basis[:2]

class Charge:
    def __init__(self, D=200):
        one, zero = mp.mpf(1), mp.mpf(0)
        h = [zero, one] + [zero] * 4
        L = [zero, 3 * one] + [zero] * 4
        self.G = []
        num = [one] + [zero] * 5
        den = [one] + [zero] * 5
        for d in range(D + 1):
            if d > 0:
                for k in range(3 * d - 2, 3 * d + 1):
                    num = pmul(num, [L[0] - k] + L[1:])
                iv = inv_shift(h, d, one, zero)
                iv6 = pmul(pmul(pmul(iv, iv), pmul(iv, iv)), pmul(iv, iv))
                den = pmul(den, iv6)
            self.G.append(pmul(num, den))
        co = [zero, -mp.euler] + [(-1) ** k * mp.zeta(k) / k for k in range(2, N)]
        lg = lambda a: pfun(co, a, one, zero)
        tot = [6 * x - y for x, y in zip(lg(h), lg(L))]
        self.gh = pfun([one / math.factorial(k) for k in range(N)], tot, one, zero)
        self.h = h

    def I(self, t, phi):
        logz = -mp.log(t) + 1j * mp.mpf(phi)
        logy = -3 * logz
        y = mp.exp(logy)
        S = [mp.mpc(0)] * N
        yp = mp.mpc(1)
        mx = mp.mpf(0)
        for Gd in self.G:
            term = [yp * g for g in Gd]
            S = [a + b for a, b in zip(S, term)]
            mx = max(mx, max(abs(v) for v in term))
            yp *= y
        assert max(abs(v) for v in term) < mx * mp.mpf(10) ** -40
        e = pfun([mp.mpf(1) / math.factorial(k) for k in range(N)], [-logy * x for x in self.h], mp.mpc(1), mp.mpc(0))
        return pmul(e, S)

    def Z(self, Iv, F):
        c = ch(F)
        w = 2j * mp.pi
        Chc = [mp.mpf(c[i].numerator) / c[i].denominator * w ** i for i in range(N)]
        return (2 * mp.pi) ** 2 * integ_X(pmul(Iv, pmul(self.gh, Chc)))

def main():
    print(__doc__.split('\n')[0])
    print('chi(O,O(1)) =', chi(O(0), O(1)), ' chi(O,O(2)) =', chi(O(0), O(2)), ' chi(O(1),O) =', chi(O(1), O(0)))
    A = atom_classes()
    print('A_2 basis (line-bundle combinations):', A, ' Gram:', [[chi(a, b) for b in A] for a in A])
    C = Charge()
    z3 = cmath.exp(2j * math.pi / 3)
    U = {'9': 9, '9z': 9 * z3, '9z2': 9 * z3 ** 2}
    Om1 = kadd(O(1), O(0), -chi(O(0), O(1)))     # class of L_O O(1) up to sign: O(1) - 6 O
    T2 = kadd(O(-2), O(-1), -chi(O(-2), O(-1)))  # R_{O(-1)} O(-2) up to sign
    rows = [
        ('(0, pi/6)', math.pi / 12, [(O(-1), '9z', 'O(-1)'), (O(0), '9', 'O'), (O(1), '9z2', 'O(1)')], []),
        ('(pi/6, pi/3)', math.pi / 4, [(O(-1), '9z', 'O(-1)'), (Om1, '9z2', 'Omega(1)|X'), (O(0), '9', 'O')],
         [(O(1), '9z2', 'O(1) [mutated at pi/6]')]),
        ('(pi/3, pi/2)', 5 * math.pi / 12, [(O(-1), '9z', 'O(-1)'), (T2, '9z2', 'T(-2)|X'), (O(0), '9', 'O')],
         [(Om1, '9z2', 'Omega(1)|X [mutated at pi/3]')]),
        ('(pi/2, 2pi/3)', 7 * math.pi / 12, [(O(-2), '9z2', 'O(-2)'), (O(-1), '9z', 'O(-1)'), (O(0), '9', 'O')],
         [(T2, '9z2', 'T(-2)|X [mutated at pi/2]')]),
    ]
    offs = [-1.4, -0.7, 0.0, 0.7, 1.4]
    ts = [6, 10, 14]
    cache = {}
    def getI(t, ph):
        k = (t, round(ph, 12))
        if k not in cache:
            cache[k] = C.I(t, ph)
        return cache[k]
    def spreads(th, val):
        tab = [[val(mp.exp(1j * mp.mpf(th + o)) / t, getI(t, th + o)) for t in ts] for o in offs]
        cen = offs.index(0.0)
        return [max(abs(tab[i][k] / tab[cen][k] - 1) for i in range(len(offs))) for k in range(len(ts))], tab[cen][-1]
    fmt = lambda s: ' -> '.join(mp.nstr(x, 2) for x in s)
    for name, th, claimed, controls in rows:
        print('\ninterval %s, ray %.1f deg (spreads at t = %s)' % (name, math.degrees(th), ts))
        for F, lab, nm in claimed:
            u = U[lab]
            sp_, cen = spreads(th, lambda z, Iv: mp.exp(u / z) * z ** -2 * C.Z(Iv, F))
            print('  %-14s carries %-4s R(central, t=%d) = %-26s spread: %s' % (nm, lab, ts[-1], mp.nstr(cen, 8), fmt(sp_)))
        for k, a in enumerate(A):
            sp_, cen = spreads(th, lambda z, Iv: C.Z(Iv, a) / z)
            print('  atom v%d                z^-1 Z (central, t=%d) = %-26s spread: %s' % (k + 1, ts[-1], mp.nstr(cen, 8), fmt(sp_)))
        for F, lab, nm in controls:
            u = U[lab]
            sp_, cen = spreads(th, lambda z, Iv: mp.exp(u / z) * z ** -2 * C.Z(Iv, F))
            print('  control %-26s carries %-4s spread: %s' % (nm, lab, fmt(sp_)))
    # the rotation: on (2pi/3, 5pi/6) the atom is A_X(-1); its charge limit is that of A_X up to the rotation
    th = 3 * math.pi / 4
    print('\ninterval (2pi/3, 5pi/6), ray 135 deg: atom A_X(-1), classes v(-1)')
    for k, a in enumerate(A):
        a1 = {kk - 1: m for kk, m in a.items()}
        sp_, cen = spreads(th, lambda z, Iv: C.Z(Iv, a1) / z)
        sp2, cen2 = spreads(th, lambda z, Iv: C.Z(Iv, a) / z)
        _, ref = spreads(7 * math.pi / 12, lambda z, Iv: C.Z(Iv, a) / z)
        print('  v%d(-1): z^-1 Z (central) = %-26s spread: %s;   control v%d (unmutated): spread %s' % (
            k + 1, mp.nstr(cen, 8), fmt(sp_), k + 1, fmt(sp2)))
        print('     limit of v%d(-1) / limit of v%d on (pi/2, 2pi/3) = %s  (zeta^-1 = %s): with Phi = (x) O(-1) the form is'
              ' varpi o Psi^-1 = zeta^-1 varpi, not varpi' % (k + 1, k + 1, mp.nstr(cen / ref, 5), mp.nstr(mp.exp(-2j * mp.pi / 3), 5)))

if __name__ == '__main__':
    main()
