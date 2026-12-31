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
"""Certification of the root conditions of the plane blow-up for every sigma in (0, sigma_c), sigma_c = 27/64, by
exact event polynomials in sigma plus one rigorous evaluation per event-free interval (no sweep in sigma).

Spectrum: 0 and the six roots of P6 (X0 > 0 > P0 real; X+, P+ the upper roots, Im X+ > Im P+; X-, P- conjugate).
For a difference d = u' - u of two points of the spectrum the position of arg d is read off the signs of
    Re d,  Im d,  Im(d conj(g)),  Im(d g),     g = 8 + 3i,  phi = arg g = 20.556 deg,
i.e. its position among the eight rays 0, phi, 90, 180 - phi, 180, 180 + phi, 270, -phi (deg) and the eight open sectors
between them. A sign changes only at an exact event:
 * Re d = 0 or Im d = 0: y = d^2 real, a zero of disc_y E or disc_y Q, where
   Res_lam(P6(lam), P6(lam + d)) = d^6 E(sigma, d^2) and P6(d) P6(-d) = Q(sigma, d^2)
   (permanent real roots y: conjugate pairs (90 deg), X0 - P0, X0, P0 (0 deg) are excluded);
 * Im(d g) = 0 or Im(d conj g) = 0: yt = y g^2 (or its conjugate) real, a common real root of the real and imaginary
   parts of g^(2n) E(sigma, yt / g^2) (resp. Q), i.e. a zero of their resultant R_E (resp. R_Q);
 * the pivot V = (X+ - P+)(-P+) = b^2 - a b with (a, b) = (X+, P+): V real happens only when V meets its conjugate, the
   value of (X-, P-), i.e. at a zero of disc_V of the factor of G(sigma, V) = prod_{a != b} (V - b^2 + a b).
Between consecutive events in (0, sigma_c) all signs are constant; each condition below is a function of the signs, so it
is decided by one rigorous evaluation (exact root isolation of P6 at a rational sigma). At each event, Smith's theorem
in ball arithmetic on a rational interval around it encloses the six roots for every sigma in the interval, decides the
conditions at the event and links the labels across it.
Conditions (directions mod 2 pi; omega(u, u') in (0, pi] is arg(u - u') mod pi):
 (L)  Im X+ > Im P+ > 0 and P0 < 0 < X0 (the labels);
 (W1) theta1 = arg(X0 - P-) lies in (0, phi);
 (W2) omega(P+, P0) and omega(P-, X-) are not in (0, phi];
 (W3) omega(X+, P+) is not in (0, arg(-P-)]: Im(X+ - P+) = 0, or Im(X+ - P+) and Im V have the same sign;
      as arg(X0 - P-) < arg(-P-), with (W1), (W2) this makes (X0, P-) the first slope tie above theta = 0;
 (X)  every direction arg(u - X+), u != X+, lies in (180 deg, 360 deg - phi]: none in (-phi, 180 deg];
 (P)  every direction arg(v - u), u in {P0, P+, P-}, v in {0, X0, X+, X-}, has |arg| < 180 deg - phi;
 (R)  every direction arg(u - X0), u != X0, lies in (90 deg, 270 deg): Re u < X0.
Writes output/stokes_exact_plane.txt.  Run: python -I stokes_exact_plane.py   (about a minute)."""
import os, time, functools, math
from flint import fmpz_mpoly_ctx, fmpz_poly, fmpq_poly, fmpq, arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
T0 = time.time()
ctx.prec = 320
SC = fmpq(27, 64)

# ---- 1. exact event polynomials ------------------------------------------------------------------------------
def P6(x, s):
    return (x**6 + 3*x**5 + (3 - 48*s)*x**4 + (1 - 960*s)*x**3 + (768*s**2 - 2424*s)*x**2
            - (13056*s**2 + 2268*s)*x - 4096*s**3 + 3456*s**2 - 729*s)
c3 = fmpz_mpoly_ctx.get(('s', 'd', 'l'), 'lex'); s3, d3, l3 = c3.gens()
c2 = fmpz_mpoly_ctx.get(('s', 'y'), 'lex')
def even_to_y(F, shift):
    dct = {}
    for (es, ed, el), c in F.to_dict().items():
        assert el == 0 and (ed - shift) % 2 == 0
        dct[(es, (ed - shift) // 2)] = c
    return c2.from_dict(dct)
E = even_to_y(P6(l3, s3).resultant(P6(l3 + d3, s3), 'l'), 6)
Q = even_to_y(P6(d3, s3) * P6(-d3, s3), 0)
say('1. E(sigma, y), Q(sigma, y): degrees (sigma, y) =', E.degrees(), Q.degrees(), '; leading y-coefficients:',
    [c for (es, ey), c in E.to_dict().items() if ey == E.degrees()[1]], [c for (es, ey), c in Q.to_dict().items() if ey == Q.degrees()[1]])
def upoly(F, var=0):
    cs = {}
    for ex, c in F.to_dict().items():
        assert all(e == 0 for i, e in enumerate(ex) if i != var)
        cs[ex[var]] = cs.get(ex[var], 0) + c
    return fmpz_poly([cs.get(i, 0) for i in range(max(cs) + 1)])
def rotRI(F):
    """g^(2n) F(sigma, yt/g^2) = A + i B with A, B in Z[sigma, yt]; g^2 = 55 + 48 i"""
    n = F.degrees()[1]
    def gpow(m):
        a, b = 1, 0
        for _ in range(m): a, b = a*55 - b*48, a*48 + b*55
        return a, b
    A, B = {}, {}
    for (es, ey), c in F.to_dict().items():
        a, b = gpow(n - ey)
        A[(es, ey)] = A.get((es, ey), 0) + c*a; B[(es, ey)] = B.get((es, ey), 0) + c*b
    return c2.from_dict(A), c2.from_dict(B)
c4 = fmpz_mpoly_ctx.get(('s', 'V', 'b', 'a'), 'lex'); s4, V4, b4, a4 = c4.gens()
G = P6(b4, s4).resultant(P6(a4, s4).resultant(V4 - b4**2 + a4*b4, 'a'), 'b')
cG = fmpz_mpoly_ctx.get(('s', 'V'), 'lex')
Gfac = []
for f, m in G.factor()[1]:
    dd = {}
    for (es, ev, eb, ea), c in f.to_dict().items(): dd[(es, ev)] = c
    ff = cG.from_dict(dd)
    if ff.degrees()[1] >= 2: Gfac.append(ff)
say('   G(sigma, V) = V^6 times irreducible factors of V-degree', [f.degrees()[1] for f in Gfac])
EVP = {}
for name, F in ([('disc_y E', E.discriminant('y')), ('disc_y Q', Q.discriminant('y'))]
                + [('R_' + nm, (lambda AB: AB[0].resultant(AB[1], 'y'))(rotRI(H))) for nm, H in [('E', E), ('Q', Q)]]
                + [('disc_V G%d' % f.degrees()[1], f.discriminant('V')) for f in Gfac]):
    cst, fac = upoly(F).factor()
    EVP[name] = [(f, m) for f, m in fac]
    say('   %-10s = const * prod of irreducible factors of sigma-degree^mult: %s' % (name, ' '.join('%d^%d' % (f.degree(), m) for f, m in fac)))
say('   time %.1f s' % (time.time() - T0))

# ---- 2. events in (0, sigma_c) -------------------------------------------------------------------------------
events = []; seen = []
for name, fl in EVP.items():
    for f, m in fl:
        if f.degree() < 1: continue
        if any(f == g or f == -g for g in seen): continue     # the same factor from several polynomials
        seen.append(f)
        if f == fmpz_poly([-27, 64]) or f == fmpz_poly([27, -64]): continue
        for r, mult in f.complex_roots():
            if r.imag != 0 or not (r.real > 0): continue
            x = r.real
            if x < arb(SC): events.append((x, name, f.degree()))
            elif not (x > arb(SC)): raise RuntimeError('undecided position w.r.t. sigma_c')
events.sort(key=lambda e: float(e[0].mid()))
merged = []
for e in events:      # the same root may come from several factorisations: merge equal isolating balls
    if merged and merged[-1][0].overlaps(e[0]):
        raise RuntimeError('two events not separated: %s %s' % (merged[-1], e))
    merged.append(e)
events = merged
say('2. events in (0, sigma_c): %d' % len(events))
for x, name, deg in events: say('   %s  (%s, factor of degree %d)' % (x.mid().str(16, radius=False), name, deg))
def to_fmpq(x):
    man, ex = x.mid().man_exp(); man, ex = int(man), int(ex)
    return fmpq(man * 2**ex) if ex >= 0 else fmpq(man, 2**(-ex))
def nice_rational(lo, hi):
    k = 1
    while True:
        den = 10**k; num = (lo * den).floor() + 1
        q = fmpq(num, den)
        if lo < q < hi: return q
        k += 1

# ---- 3. roots and labels -------------------------------------------------------------------------------------
def Pq(s):
    return fmpq_poly([-4096*s**3 + 3456*s**2 - 729*s, -(13056*s**2 + 2268*s), 768*s**2 - 2424*s, 1 - 960*s, 3 - 48*s, 3, 1])
def Pb(s):   # highest degree first, s an acb ball
    return [acb(1), acb(3), 3 - 48*s, 1 - 960*s, 768*s**2 - 2424*s, -(13056*s**2 + 2268*s), -4096*s**3 + 3456*s**2 - 729*s]
def roots_at(sq):
    rts = [r for r, m in Pq(sq).complex_roots()]
    assert len(rts) == 6
    return rts
def smith(a, b):
    m = (a + b) / 2
    zs = [acb(r.real.mid(), r.imag.mid()) for r in roots_at(m)]
    sb = acb(arb(m, arb((b - a) / 2).upper()))
    cs = Pb(sb); out = []
    for i in range(6):
        den = acb(1)
        for j in range(6):
            if j != i: den *= zs[i] - zs[j]
        v = acb(0)
        for c in cs: v = v * zs[i] + c
        rad = (abs(v / den) * 6).upper()
        out.append(acb(arb(zs[i].real, rad), arb(zs[i].imag, rad)))
    for i in range(6):
        for j in range(i + 1, 6):
            if out[i].overlaps(out[j]): raise RuntimeError('Smith discs overlap on [%s, %s]' % (a, b))
    return out
def _imcmp(r1, r2):
    if r1.imag < r2.imag: return -1
    if r1.imag > r2.imag: return 1
    raise RuntimeError('imaginary parts not separated')
IMKEY = functools.cmp_to_key(_imcmp)
def label(rts):
    real = [r for r in rts if r.imag.contains(0)]
    up = [r for r in rts if r.imag > 0]; lo = [r for r in rts if r.imag < 0]
    if len(real) != 2 or len(up) != 2 or len(lo) != 2: raise RuntimeError('cannot separate the half-planes')
    pos = [r for r in real if r.real > 0]; neg = [r for r in real if r.real < 0]
    if len(pos) != 1 or len(neg) != 1: raise RuntimeError('real roots: signs not decided')
    up = sorted(up, key=IMKEY)
    d = {'X0': pos[0], 'P0': neg[0], 'Pp': up[0], 'Xp': up[1], 'Z': acb(0)}
    for k, kc in [('Xp', 'Xm'), ('Pp', 'Pm')]:
        cand = [r for r in lo if r.overlaps(d[k].conjugate())]
        if len(cand) != 1: raise RuntimeError('conjugate not identified')
        d[kc] = cand[0]
    return d
NAMES = ['Z', 'X0', 'P0', 'Xp', 'Xm', 'Pp', 'Pm']

# ---- 4. positions and conditions -----------------------------------------------------------------------------
PHI = math.atan2(3, 8)
RAYS = [0, PHI, math.pi/2, math.pi - PHI, math.pi, math.pi + PHI, 3*math.pi/2, 2*math.pi - PHI]
gR, gI = 8, 3
def fsigns(th):
    c, s_ = math.cos(th), math.sin(th)
    v = (c, s_, s_*gR - c*gI, s_*gR + c*gI)     # Re d, Im d, Im(d conj g), Im(d g)
    return tuple(0 if abs(x) < 1e-12 else (1 if x > 0 else -1) for x in v)
CELLS = []
for p in range(16):
    th = RAYS[p // 2] if p % 2 == 0 else (RAYS[p // 2] + (RAYS[(p // 2 + 1) % 8] + (2*math.pi if p == 15 else 0))) / 2
    CELLS.append(fsigns(th))
def sgn(x):
    if x > 0: return 1
    if x < 0: return -1
    return None
def bsigns(d):
    return [sgn(d.real), sgn(d.imag), sgn(d.imag*gR - d.real*gI), sgn(d.imag*gR + d.real*gI)]
def cells(d):
    sg = bsigns(d)
    return {p for p in range(16) if all(sg[k] is None or sg[k] == CELLS[p][k] for k in range(4))}
def check(d):
    bad = []
    if not cells(d['X0'] - d['Pm']) <= {1}: bad.append('W1')
    for (u, v) in (('Pp', 'P0'), ('Pm', 'Xm')):
        if cells(d[u] - d[v]) & {1, 2, 9, 10}: bad.append('W2 %s-%s' % (u, v))
    d1 = d['Xp'] - d['Pp']; V = d1 * (-d['Pp'])
    s1, sV = sgn(d1.imag), sgn(V.imag)
    if not (s1 is not None and sV is not None and s1 * sV > 0):
        bad.append('W3 (signs %s, %s)' % (s1, sV))
    for u in NAMES:
        if u != 'Xp' and not cells(d[u] - d['Xp']) <= set(range(9, 15)): bad.append('X: %s - Xp' % u)
    for u in NAMES:
        if u != 'X0' and not cells(d[u] - d['X0']) <= set(range(5, 12)): bad.append('R: %s - X0' % u)
    for u in ('P0', 'Pp', 'Pm'):
        for v in ('Z', 'X0', 'Xp', 'Xm'):
            if cells(d[v] - d[u]) & {6, 7, 8, 9, 10}: bad.append('P: %s - %s' % (v, u))
    return bad
def deg(z): return float(z.arg().mid()) * 180 / math.pi

# ---- 5. sweep over the events --------------------------------------------------------------------------------
say('3. intervals and events (sample sigma, theta1, arg(X+ - P+), max arg(u - X+), max |arg(v - P_k)|; conditions)')
lo = fmpq(0); allbad = []; maxw = arb(0); evs = events + [(None, 'sigma_c', 0)]
summ = {'th1': 0.0, 'X': -360.0, 'P': 0.0}
for k, (x, name, dg) in enumerate(evs):
    if x is not None:
        wdt = x.rad() * 4 + arb(2)**-200
        a = to_fmpq(x - wdt); b = to_fmpq(x + wdt)
        assert arb(a) < x and x < arb(b)
        if maxw < arb(b - a): maxw = arb(b - a)
        hi = a
    else:
        hi = SC
    sq = fmpq(1, 10**4) if (k == 0 and fmpq(1, 10**4) < hi) else nice_rational(lo, hi)
    d = label(roots_at(sq)); bad = check(d); allbad += bad
    xs = max(deg(d[u] - d['Xp']) for u in NAMES if u != 'Xp' and deg(d[u] - d['Xp']) < 0)
    ps = max(abs(deg(d[v] - d[u])) for u in ('P0', 'Pp', 'Pm') for v in ('Z', 'X0', 'Xp', 'Xm'))
    say('   (%.6g, %s): sigma = %s, theta1 = %.3f, arg(X+ - P+) = %.3f, max arg(u - X+) = %.3f, max |arg(v - P)| = %.3f; %s' % (
        float(lo), ('%.6g' % float(hi)) if x is not None else 'sigma_c', sq, deg(d['X0'] - d['Pm']), deg(d['Xp'] - d['Pp']),
        xs, ps, 'OK' if not bad else bad))
    if x is None: break
    D = smith(a, b)
    da = label(roots_at(a)); db = label(roots_at(b))
    dE = {'Z': acb(0)}
    for key in ('X0', 'P0', 'Xp', 'Pp', 'Xm', 'Pm'):
        hit = [i for i in range(6) if D[i].overlaps(da[key])]; assert len(hit) == 1
        dE[key] = D[hit[0]]
        hb = [kk for kk in db if kk != 'Z' and db[kk].overlaps(dE[key])]
        if hb != [key]: raise RuntimeError('labels change across the event %s: %s -> %s' % (x, key, hb))
    bad = check(dE); allbad += bad
    say('   event %s [%s]: labels carried; conditions %s' % (x.mid().str(12, radius=False), name, 'OK' if not bad else bad))
    lo = b
say('   width of the rational brackets around the events: < %s' % maxw.upper().str(3, radius=False))
say('4. result: %s' % ('(L), (W1)-(W3), (X), (P), (R) CERTIFIED for every sigma in (0, 27/64)' if not allbad else 'FAILURES: %s' % allbad))
say('   total time %.1f s' % (time.time() - T0))
with open(os.path.join(OUT, 'stokes_exact_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
