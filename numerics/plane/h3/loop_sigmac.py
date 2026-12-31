# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The monodromy of the zero block of Bl_P X around sigma_c = 27/64: certified geometry and the K-theory bookkeeping.

1. Certified (ball arithmetic, Smith discs as in ../loop_plane.py): along sigma = sigma_c + rho e^{i phi},
   rho = RHO (default 1e-3), with the fixed ray psi = PSI (default 8 deg): the six roots of P6 stay simple and
   nonzero; the root P0 near 0 winds twice around 0 (net change of arg P0 = 4 pi); for every pair {u, v} of the seven
   points {0, roots} other than {0, P0}, the direction arg(v - u) stays away from psi modulo pi (least distance
   printed); and 0 < psi < theta_1 = arg(X0 - P-) at sigma_c - rho (psi lies in the window).
2. Exact (sympy): in the rank-4 lattice spanned by E3 = j_*O_E(E) and K_num(A_X) (chi(l_i, E3) = 0,
   chi(E3, l_i) = (0, 1, -2), chi(E3, E3) = 1), the four slope flips of the pair (E3, A_X) along the loop --
   alternately a mutation of the line of E3 through A_X (when arg(0 - P0) = psi) and of A_X through the line of E3
   (when arg P0 = psi), each forced by the Stokes inclusion and chi-semiorthogonality in slope order -- return the
   line of E3 and the subspace K_num(A_X), and act on K_num(A_X) by the reflection s_{lambda_3}; both starting events
   are tried.
Output: output/loop_sigmac.txt
"""
import os, sys, math
import numpy as np
from flint import arb, acb, ctx, fmpq
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
ctx.prec = 200
RHO = fmpq(1, 1000); NARC = int(os.environ.get('NARC', '20000'))
PI = arb.pi(); PSI = PI * 8 / 180
SC = fmpq(27, 64)
_u = sp.symbols('u')
_sg = sp.Rational(27, 64) + _u
_CU = [sp.Poly(sp.expand(c), _u).all_coeffs()[::-1] for c in
       [_sg * 0 + 1, _sg * 0 + 3, 3 - 48*_sg, 1 - 960*_sg, 768*_sg**2 - 2424*_sg, -(13056*_sg**2 + 2268*_sg), -4096*_sg**3 + 3456*_sg**2 - 729*_sg]]
_CU = [[fmpq(int(sp.numer(c)), int(sp.denom(c))) for c in cl] for cl in _CU]
def coeffs(ub):
    """coefficients of P6 (highest degree first) at sigma = 27/64 + u, as polynomials in u (no cancellation of large
    terms in ball arithmetic)"""
    out = []
    for cl in _CU:
        v = acb(0); up = acb(1)
        for c in cl: v += acb(arb(c)) * up; up *= ub
        out.append(v)
    return out
def smith(sb, zs):
    cs = coeffs(sb); out = []
    for i in range(6):
        den = acb(1)
        for j in range(6):
            if j != i: den *= zs[i] - zs[j]
        v = acb(0)
        for c in cs: v = v * zs[i] + c
        rad = (abs(v / den) * 6).upper()
        out.append(acb(arb(zs[i].real, rad), arb(zs[i].imag, rad)))
    for i in range(6):
        if out[i].overlaps(acb(0)): raise RuntimeError('a root disc contains 0')
        for j in range(i + 1, 6):
            if out[i].overlaps(out[j]): raise RuntimeError('discs overlap')
    return out
def nroots(sb):
    import mpmath as mp
    mp.mp.dps = 50
    m = mp.mpc(sb.real.mid().str(40, radius=False), sb.imag.mid().str(40, radius=False))
    cs = [1, 3, 3 - 48*m, 1 - 960*m, 768*m**2 - 2424*m, -(13056*m**2 + 2268*m), -4096*m**3 + 3456*m**2 - 729*m]
    rs = mp.polyroots(cs, maxsteps=200, extraprec=200)
    return [acb(arb(r.real.__str__()), arb(r.imag.__str__())) if False else acb(float(r.real), float(r.imag)) for r in rs], rs
def refine(sb, rs):
    import mpmath as mp
    return [acb(arb(mp.nstr(r.real, 45)), arb(mp.nstr(r.imag, 45))) for r in rs]
rot = acb(0, -PSI).exp()
prev = None; P0i = None; argsum = arb(0); minmarg = 1e9; lastarg = None; lastsign = None; flips = []; undecided = 0
for k in range(NARC):
    a = 2 * PI * k / NARC; b = 2 * PI * (k + 1) / NARC
    ph = arb((a + b) / 2, ((b - a) / 2).upper())
    ub = acb(arb(RHO)) * acb(0, ph + PI).exp()      # sigma = sigma_c + u, start at sigma_c - rho (phi = pi)
    sb = acb(arb(SC)) + ub
    _, rs = nroots(sb)
    D = smith(ub, refine(sb, rs))
    if prev is None:
        P0i = min(range(6), key=lambda i: float(abs(D[i]).mid()))
    else:
        nxt = {}
        for i in range(6):
            hit = [j for j in range(6) if D[j].overlaps(prev[i])]
            if len(hit) != 1: raise RuntimeError('tracks not linked at arc %d' % k)
            nxt[i] = hit[0]
        P0i = nxt[P0i]
    # winding of P0: the arc disc lies in an open half-plane through 0 (so arg P0 changes by less than pi over the
    # arc), and the change is the principal argument of the ratio of tight point discs at the arc endpoints
    dk = D[P0i]
    if not (dk.real > 0 or dk.real < 0 or dk.imag > 0 or dk.imag < 0): raise RuntimeError('P0 disc meets both axes')
    if k < NARC:
        upt = acb(arb(RHO)) * acb(0, arb(2 * PI * k / NARC) + PI).exp()
        _, rp = nroots(acb(arb(SC)) + upt)
        Dp = smith(upt, refine(None, rp))
        cur = [d for d in Dp if d.overlaps(dk)]
        if len(cur) != 1: raise RuntimeError('point disc of P0 not identified')
        cur = cur[0]
        if lastarg is not None:
            argsum += (cur / lastarg).arg()
        else:
            first_pt = cur
        lastarg = cur
        qq = cur * rot                                  # sign of Im(P0 e^{-i psi}): the slope order of (0, P0)
        sg = 1 if qq.imag > 0 else (-1 if qq.imag < 0 else 0)
        if sg == 0: undecided += 1
        elif lastsign is not None and sg != lastsign: flips.append((k, 'arg P0 = psi' if qq.real > 0 else ('arg P0 = psi + pi' if qq.real < 0 else '?')))
        if sg != 0: lastsign = sg
    pts = [acb(0)] + D
    for i in range(7):
        for j in range(i + 1, 7):
            if {i, j} == {0, 1 + P0i}: continue
            q = (pts[j] - pts[i]) * rot
            if q.imag.contains(0): raise RuntimeError('direction meets psi mod pi at arc %d (%d,%d)' % (k, i, j))
            if not q.real.contains(0):
                at = (q.imag / q.real).atan()
                lo = abs(math.degrees(float(at.mid()))) - math.degrees(float(at.rad()))
            else:
                lo = 90.0
            if lo < minmarg: minmarg = lo
    if k == 0:
        lo_pts = sorted([d for d in D if d.imag < 0], key=lambda d: -float(d.imag.mid()))
        Pm = lo_pts[0]                                     # Im P- > Im X- (conjugate of (L))
        X0 = max(D, key=lambda d: float(d.real.mid()))
        th1 = (X0 - Pm).arg()
        say('at sigma_c - rho: P0 =', D[P0i], '; theta_1 = arg(X0 - P-) =', th1 * 180 / PI, 'deg; psi < theta_1:', bool(PSI < th1))
    prev = D
argsum += (first_pt / lastarg).arg()
say('1. %d arcs of |sigma - 27/64| = %s: roots simple, nonzero, linked; net change of arg P0 = %s pi' % (NARC, RHO, argsum / PI))
say('   slope flips of the pair (0, P0) (sign changes of Im(P0 e^{-i psi}) at the arc endpoints; %d undecided points):' % undecided, flips)
say('   every direction (mod pi) of a pair other than {0, P0} stays at least %.3f deg from psi = 8 deg' % minmarg)

# 2. K-theory bookkeeping
G3 = sp.Matrix([[-2, 1, 0], [1, -2, -1], [0, -1, 2]])
C = sp.zeros(4, 4); C[0, 0] = 1
for i in range(3):
    for j in range(3): C[1 + i, 1 + j] = G3[i, j]
for i, r in enumerate([0, 1, -2]): C[0, 1 + i] = r
chi = lambda u, v: (u.T * C * v)[0]
E = sp.Matrix([1, 0, 0, 0]); A = [sp.Matrix([0, 1, 0, 0]), sp.Matrix([0, 0, 1, 0]), sp.Matrix([0, 0, 0, 1])]
def mutE(Ecls, Ab, left):
    """the line of E moves past A: E' in E + A with chi(E', A) = 0 (E' to the right, left=False) or chi(A, E') = 0"""
    cs = sp.symbols('c0:3'); a = sum((cs[k] * Ab[k] for k in range(3)), sp.zeros(4, 1))
    eqs = [chi(Ecls - a, b) if not left else chi(b, Ecls - a) for b in Ab]
    return (Ecls - a).subs(sp.solve(eqs, cs))
def mutA(Ab, Ecls, to_right):
    """A moves past the line of E: v -> v - chi(v, E) E (A to the right of E: R_E) or v - chi(E, v) E (L_E)"""
    return [v - chi(v, Ecls) * Ecls if to_right else v - chi(Ecls, v) * Ecls for v in Ab]
for first in ('E', 'A'):
    Ec, Ab = E, A; order = 'EA'       # start: <E3, A_X> (E3 left)
    for step in range(4):
        kind = first if step % 2 == 0 else ('A' if first == 'E' else 'E')
        if kind == 'E':
            Ec = mutE(Ec, Ab, left=(order == 'AE')); order = order[::-1]
        else:
            Ab = mutA(Ab, Ec, to_right=(order == 'AE')); order = order[::-1]
    # Ab are the transported images of l1, l2, l3
    Mimg = [list(v[1:]) for v in Ab]
    say('2. first event = mutation of %s: final line of E3 = %s, order %s; images of l1, l2, l3 = %s' %
        ('the E3-line' if first == 'E' else 'A_X', list(Ec), order, Mimg))
s3 = [[1, 0, 0], [0, 1, 1], [0, 0, -1]]
say('   s_lambda3 (v -> v - chi(v, l3) l3): images', s3)
with open(os.path.join(HERE, 'output', 'loop_sigmac.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
