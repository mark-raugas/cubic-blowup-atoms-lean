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
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER
# IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
# OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Certification of the root conditions (S^0) and (S)_s of the line blow-up for every s in (0, s_+), by exact
event polynomials in s plus one certified evaluation per event-free interval (no sweep in s).

Directions of the spectrum {0} u {roots of P_s}: d = u' - u. Put y = d^2.
 * E(s, y): Res_lam(P_s(lam), P_s(lam + d)) = d^7 E(s, d^2)   (the 21 unordered root differences, degree 21 in y);
 * Q(s, y): P_s(d) P_s(-d) = Q(s, d^2)                        (the 7 differences u - 0, degree 7 in y).
A direction moves between the open octants (k pi/4, (k+1) pi/4) only when y crosses the real axis or the imaginary
axis. Off the permanent roots y = (u - conj u)^2 < 0 (conjugate pairs) and y = X0^2 > 0, a crossing of the real
axis is a collision of the roots y, conj(y) of a real polynomial, so it happens at a zero of disc_y E or disc_y Q;
a point of the imaginary axis is a common real root v = y'^2 of the real and imaginary parts of E(s, i y') (resp.
Q), so it happens at a zero of R_E = Res_v(A, B) (resp. R_Q). Exact factorisation and exact root isolation of
these polynomials (flint) give the finite event set in (0, s_+). Between consecutive events every direction stays
in one open octant (or on its permanent ray), the imaginary parts of the upper roots keep their order, and each
condition below is a union of octants and rays, so it is constant there. Each interval is decided by one
evaluation at a rational point (rigorous root isolation of P_s with rational coefficients), each event by Smith's
theorem on a rational interval [a, b] around it (ball arithmetic over the whole interval).
Labels: X+ (upper root of the X triple), S^in_+, S^out_+ (the upper satellites, S^in the one with the smaller
imaginary part for small s). On the first interval the order Im X+ < Im S^in_+ < Im S^out_+ holds near s = 0 by
continuity of the roots (P_0 = lam^3 (lam^2 + 4)^2) and the definition of S^in; across each event the tracks are
linked through the Smith discs, so the labels are carried exactly.
Conditions (positions: rays k pi/4 and open octants; directions mod 2 pi, row of u = {arg(u' - u)}):
 (a) the rows of S^in_+, S^out_+ have no direction in (0, pi/4], except arg(S^in_+ - S^out_+) in the row of
     S^out_+ in regime B', which lies in (0, pi/4);
 (b) the row of X+ has in (0, 3pi/4) exactly arg(S^in - X+), arg(S^out - X+) in A,
     arg(S^out - X+) in C, none in B, B';
 (c) in A the rows of S^in_+, S^out_+, in C the row of S^out_+, have no direction in (0, 3pi/4];
 (S0) pi/4 is not a direction of the rows of S^in_+, S^out_+, and 3pi/4 is not one of the row of X+ (every s).
Writes output/bll_events.txt.  Run: python -I bll_events.py   (a few seconds)."""
import os, sys, time, functools
from flint import fmpz_mpoly_ctx, fmpz_poly, fmpq_poly, fmpq, fmpz, arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
T0 = time.time()
ctx.prec = 320

# ---- 1. exact event polynomials ------------------------------------------------------------------------------
c3 = fmpz_mpoly_ctx.get(('s', 'd', 'l'), 'lex'); s3, d3, l3 = c3.gens()
def P3(x, s):
    return (x**7 - 16*s*x**6 + (96*s**2 + 8)*x**5 - (256*s**3 + 933*s)*x**4 + (256*s**4 - 4696*s**2 + 16)*x**3
            + (432*s**3 - 6264*s)*x**2 - 972*s**2*x + 729*s**3 - 11664*s)
c2 = fmpz_mpoly_ctx.get(('s', 'y'), 'lex'); S2, Y2 = c2.gens()
def even_to_y(F, shift):
    dct = {}
    for (es, ed, el), c in F.to_dict().items():
        assert el == 0 and (ed - shift) % 2 == 0
        dct[(es, (ed - shift) // 2)] = c
    return c2.from_dict(dct)
RES = P3(l3, s3).resultant(P3(l3 + d3, s3), 'l')
E = even_to_y(RES, 7)
Q = even_to_y(P3(d3, s3) * P3(-d3, s3), 0)
say('1. E(s, y): degrees (s, y) =', E.degrees(), ' irreducible:', len(E.factor()[1]) == 1 and E.factor()[1][0][1] == 1)
say('   Q(s, y): degrees (s, y) =', Q.degrees(), ' leading y-coefficients: E', [c for (es, ey), c in E.to_dict().items() if ey == 21],
    ' Q', [c for (es, ey), c in Q.to_dict().items() if ey == 7])
def upoly(F):
    cs = {}
    for (es, ey), c in F.to_dict().items(): assert ey == 0; cs[es] = c
    return fmpz_poly([cs.get(i, 0) for i in range(max(cs) + 1)])
def imag_axis(F):
    """F(s, i y') = A(s, y'^2) + i y' B(s, y'^2); returns A, B in (s, v)."""
    A, B = {}, {}
    for (es, ey), c in F.to_dict().items():
        if ey % 2 == 0: A[(es, ey // 2)] = A.get((es, ey // 2), 0) + (1 if ey % 4 == 0 else -1) * c
        else: B[(es, ey // 2)] = B.get((es, ey // 2), 0) + (1 if ey % 4 == 1 else -1) * c
    return c2.from_dict(A), c2.from_dict(B)
EVP = {}
for name, F in [('disc_y E', E.discriminant('y')), ('disc_y Q', Q.discriminant('y'))] + \
        [('R_' + nm, (lambda AB: AB[0].resultant(AB[1], 'y'))(imag_axis(G))) for nm, G in [('E', E), ('Q', Q)]]:
    cst, fac = F.factor()
    EVP[name] = [(upoly(f), m) for f, m in fac]
    say('   %-8s = const * prod of irreducible factors of s-degree^mult: %s' % (name, ' '.join('%d^%d' % (upoly(f).degree(), m) for f, m in fac)))
q4 = fmpz_poly([-256, 0, -256965, 0, 32768])
q6 = fmpz_poly([4096, 0, 43744384, 0, -4679563, 0, 131072])
# F90 of the maximiser lemma: Res_lam(P_s(lam), P_s(2mu - lam)) = c P_s(mu) S_s(mu)^2, R = Res_mu(P_s, S_s)
c3m = fmpz_mpoly_ctx.get(('s', 'm', 'l'), 'lex'); sm_, mm_, lm_ = c3m.gens()
RR = P3(lm_, sm_).resultant(P3(2*mm_ - lm_, sm_), 'l')
Sfac = [f for f, m in RR.factor()[1] if m == 2][0]
_cst, _fl = P3(mm_, sm_).resultant(Sfac, 'm').factor()
def _up(F):
    cs = {}
    for (es, em, el), c in F.to_dict().items(): cs[es] = c
    return fmpz_poly([cs.get(i, 0) for i in range(max(cs) + 1)])
F90 = [_up(f) for f, m in _fl if _up(f).degree() == 90][0]
for name, fl in EVP.items():
    for f, m in fl:
        tag = [nm for nm, g in (('s', fmpz_poly([0, 1])), ('q4', q4), ('q6', q6), ('F90', F90)) if f == g or f == -g]
        if tag: say('   %s: its factor of degree %d is %s' % (name, f.degree(), tag[0]))
SPLUS = [r for r, _ in q4.complex_roots() if r.imag == 0 and r.real > 0][0].real
say('   s_+ = %s (root of q4)' % SPLUS.str(15))
say('   time %.1f s' % (time.time() - T0))

# ---- 2. events in (0, s_+) -----------------------------------------------------------------------------------
events = []
for name, fl in EVP.items():
    for f, m in fl:
        if f.degree() < 1: continue
        for r, mult in f.complex_roots():
            if r.imag != 0 or not (r.real > 0): continue
            x = r.real
            if f == q4 or (f.degree() == q4.degree() and f(0) == q4(0)): continue   # s_+ itself
            if x < SPLUS: events.append((x, name, f.degree()))
            elif not (x > SPLUS): raise RuntimeError('undecided position w.r.t. s_+')
events.sort(key=lambda e: float(e[0].mid()))
for i in range(len(events) - 1):
    assert events[i][0] < events[i + 1][0], 'events not separated'
say('2. events in (0, s_+): %d' % len(events))
for x, name, deg in events: say('   %s  (%s, factor of degree %d)' % (x.mid().str(16, radius=False), name, deg))
def to_fmpq(x, digits=40):
    """a rational close to the arb x"""
    man, ex = x.mid().man_exp(); man, ex = int(man), int(ex)
    return fmpq(man * 2**ex) if ex >= 0 else fmpq(man, 2**(-ex))
def nice_rational(lo, hi):
    """a rational with small denominator strictly between the fmpq lo < hi"""
    k = 1
    while True:
        den = 10**k; num = (lo * den).floor() + 1
        q = fmpq(num, den)
        if lo < q < hi: return q
        k += 1

# ---- 3. roots ------------------------------------------------------------------------------------------------
def Pcoeffs_q(sq):    # fmpq_poly of P_s at rational s
    s = sq
    return fmpq_poly([729*s**3 - 11664*s, -972*s**2, 432*s**3 - 6264*s, 256*s**4 - 4696*s**2 + 16,
                      -(256*s**3 + 933*s), 96*s**2 + 8, -16*s, 1])
def Pcoeffs_b(sb):    # coefficient list, highest degree first, s an acb ball
    s = sb
    return [acb(1), -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]
def roots_at(sq):
    rts = [r for r, m in Pcoeffs_q(sq).complex_roots()]
    assert len(rts) == 7
    return rts
def smith(a, b):
    """discs (acb boxes) holding exactly one root of P_s for every s in [a, b], centred at the roots at (a+b)/2"""
    m = (a + b) / 2
    zs = [acb(r.real.mid(), r.imag.mid()) for r in roots_at(m)]
    sb = acb(arb(m, arb((b - a) / 2).upper()))
    cs = Pcoeffs_b(sb); out = []
    for i in range(7):
        den = acb(1)
        for j in range(7):
            if j != i: den *= zs[i] - zs[j]
        v = acb(0)
        for c in cs: v = v * zs[i] + c
        rad = (abs(v / den) * 7).upper()
        out.append(acb(arb(zs[i].real, rad), arb(zs[i].imag, rad)))
    for i in range(7):
        for j in range(i + 1, 7):
            if out[i].overlaps(out[j]): raise RuntimeError('Smith discs overlap on [%s, %s]' % (a, b))
    return out
def label(rts, rank):
    """rts: 7 acb enclosures; rank: dict label -> Im-rank among the three upper roots. Returns label -> acb."""
    real = [r for r in rts if r.imag.contains(0)]
    up = [r for r in rts if r.imag > 0]; lo = [r for r in rts if r.imag < 0]
    if len(real) != 1 or len(up) != 3 or len(lo) != 3: raise RuntimeError('cannot separate the half-planes')
    up_sorted = sorted(up, key=IMKEY)
    for i in range(2):
        if not (up_sorted[i].imag < up_sorted[i + 1].imag): return None   # imaginary parts not separated
    d = {'X0': real[0], 'Z': acb(0)}
    for k, i in rank.items(): d[k] = up_sorted[i]
    for k, kc in [('Xp', 'Xm'), ('Spi', 'Smi'), ('Spo', 'Smo')]:
        cand = [r for r in lo if r.overlaps(d[k].conjugate())]
        if len(cand) != 1: raise RuntimeError('conjugate not identified')
        d[kc] = cand[0]
    return d
def _imcmp(r1, r2):
    if r1.imag < r2.imag: return -1
    if r1.imag > r2.imag: return 1
    raise RuntimeError('imaginary parts not separated')
IMKEY = functools.cmp_to_key(_imcmp)
def rank_of(d):
    up = sorted(['Xp', 'Spi', 'Spo'], key=lambda k: IMKEY(d[k]))
    return {k: up.index(k) for k in up}
REGIME = {('Xp', 'Spi', 'Spo'): 'A', ('Spi', 'Xp', 'Spo'): 'C', ('Spi', 'Spo', 'Xp'): 'B', ('Spo', 'Spi', 'Xp'): "B'"}
def regime(rank):
    return REGIME.get(tuple(sorted(rank, key=lambda k: rank[k])), '?')

# ---- 4. positions of directions ------------------------------------------------------------------------------
import math
POS_SIGNS = []
for p in range(16):        # p even: ray (p/2) pi/4; p odd: open octant
    th = p * math.pi / 8
    sg = []
    for v in (math.cos(th), math.sin(th), math.cos(th) - math.sin(th), math.cos(th) + math.sin(th)):
        sg.append(0 if abs(v) < 1e-12 else (1 if v > 0 else -1))
    POS_SIGNS.append(sg)
def sgn(x):
    if x > 0: return 1
    if x < 0: return -1
    return None   # undecided
def positions(dz):
    q = [dz.real, dz.imag, dz.real - dz.imag, dz.real + dz.imag]
    sg = [sgn(v) for v in q]
    return {p for p in range(16) if all(sg[k] is None or sg[k] == POS_SIGNS[p][k] for k in range(4))}
NAMES = ['X0', 'Xp', 'Xm', 'Spi', 'Spo', 'Smi', 'Smo', 'Z']
def rows(d):
    return {u: {v: positions(d[v] - d[u]) for v in NAMES if v != u} for u in ('Xp', 'Spi', 'Spo')}
OPEN_PI4 = {1, 2}; IN_3PI4 = {1, 2, 3, 4, 5}; UPTO_3PI4 = {1, 2, 3, 4, 5, 6}
def check(d, reg, where):
    R = rows(d); bad = []
    # (S0)
    for u in ('Spi', 'Spo'):
        for v, ps in R[u].items():
            if 2 in ps: bad.append('S0: pi/4 possible in row %s (%s)' % (u, v))
    for v, ps in R['Xp'].items():
        if 6 in ps: bad.append('S0: 3pi/4 possible in row Xp (%s)' % v)
    if reg in ('A', 'C', 'B', "B'"):
        # (a)
        for u in ('Spi', 'Spo'):
            for v, ps in R[u].items():
                if reg == "B'" and u == 'Spo' and v == 'Spi':
                    if not ps <= {1}: bad.append("(a): arg(Spi - Spo) not certainly in (0, pi/4) in B'")
                elif ps & OPEN_PI4: bad.append('(a): row %s, %s possibly in (0, pi/4]' % (u, v))
        # (b)
        listed = {'A': {'Spi', 'Spo'}, 'C': {'Spo'}, 'B': set(), "B'": set()}[reg]
        for v, ps in R['Xp'].items():
            if v in listed:
                if not ps <= IN_3PI4: bad.append('(b): row Xp, %s not certainly in range' % v)
            elif ps & IN_3PI4: bad.append('(b): row Xp, unlisted %s possibly in (0, 3pi/4)' % v)
        # (c)
        for u in {'A': ('Spi', 'Spo'), 'C': ('Spo',)}.get(reg, ()):
            for v, ps in R[u].items():
                if ps & UPTO_3PI4: bad.append('(c): row %s, %s possibly in (0, 3pi/4]' % (u, v))
    return bad
def onrays(d):
    """pairs whose direction is not certainly in an open octant (only the permanent rays excluded)"""
    out = []
    for i, u in enumerate(NAMES):
        for v in NAMES[i + 1:]:
            ps = positions(d[v] - d[u])
            if len(ps) > 1 or (ps and min(ps) % 2 == 0):
                perm = {('Xp', 'Xm'), ('Spi', 'Smi'), ('Spo', 'Smo'), ('X0', 'Z')}
                if (u, v) in perm: continue
                out.append('%s-%s:%s' % (v, u, sorted(ps)))
    return out
def degs(d, u, v):
    return float((d[v] - d[u]).arg().mid()) * 180 / math.pi

# ---- 5. sweep over events -------------------------------------------------------------------------------------
say('3. intervals and events (Im-order of the upper roots, regime, conditions)')
rank = {'Xp': 0, 'Spi': 1, 'Spo': 2}
lo = fmpq(0); allbad = []; thresholds = []; maxw = arb(0)
evs = events + [(None, 's_+', 0)]
for k, (x, name, deg) in enumerate(evs):
    # rational bracket [a, b] of the event
    if x is not None:
        w = x.rad() * 4 + arb(2)**-200
        a = to_fmpq(x - w); b = to_fmpq(x + w)
        assert arb(a) < x and x < arb(b)
        maxw = max(maxw, arb(b - a)) if maxw < arb(b - a) else maxw
        hi = a
    else:
        hi = to_fmpq(SPLUS - arb(2)**-60); assert arb(hi) < SPLUS
    # sample point of the interval (lo, hi)
    sq = nice_rational(lo, hi) if k > 0 else fmpq(1, 10**4) if fmpq(1, 10**4) < hi else nice_rational(lo, hi)
    d = label(roots_at(sq), rank)
    if d is None: raise RuntimeError('Im parts not separated at sample')
    reg = regime(rank); bad = check(d, reg, 'sample')
    allbad += bad
    say('   interval (%s, %s): sample s = %s, regime %s, conditions %s' % (
        float(lo), float(hi) if x is not None else 's_+', sq, reg, 'OK' if not bad else bad))
    if sq == fmpq(1, 10**4):
        R0 = rows(d)
        ok0 = all(R0['Xp'][v] <= {3, 4, 5} for v in ('Spi', 'Spo'))
        allbad += [] if ok0 else ['r0: crossing directions of the row of Xp not in (pi/4, 3pi/4)']
        say('      s = r0: arg(Spi - Xp), arg(Spo - Xp) certainly in (pi/4, 3pi/4): %s' % ok0)
    if reg == 'A':
        say('      A: arg(Spi-Xp) = %.4f, arg(Spo-Xp) = %.4f, arg(Spo-Spi) = %.4f deg' % (degs(d, 'Xp', 'Spi'), degs(d, 'Xp', 'Spo'), degs(d, 'Spi', 'Spo')))
    if x is None: break
    # at the event: Smith discs on [a, b], labels carried from a to b
    D = smith(a, b)
    da = label(roots_at(a), rank)
    if da is None or rank_of(da) != rank: raise RuntimeError('order changed before the event')
    lab = {}
    for key in ('Xp', 'Spi', 'Spo'):
        hit = [i for i in range(7) if D[i].overlaps(da[key])]; assert len(hit) == 1; lab[key] = D[hit[0]]
    rb = roots_at(b); newd = {}
    for key in ('Xp', 'Spi', 'Spo'):
        hit = [r for r in rb if r.overlaps(lab[key])]; assert len(hit) == 1; newd[key] = hit[0]
    newrank = rank_of(newd)
    # the event itself, with the disc enclosures valid on all of [a, b]
    dE = {'Z': acb(0)}
    dE['X0'] = [D[i] for i in range(7) if D[i].imag.contains(0)][0]
    for key in ('Xp', 'Spi', 'Spo'): dE[key] = lab[key]
    for kk, kc in [('Xp', 'Xm'), ('Spi', 'Smi'), ('Spo', 'Smo')]:
        dE[kc] = [D[i] for i in range(7) if D[i].overlaps(dE[kk].conjugate())][0]
    is_thr = newrank != rank
    if is_thr:
        thresholds.append((x, regime(rank), regime(newrank)))
    bad = check(dE, '?' if is_thr else reg, 'event')
    allbad += bad
    say('   event %s [%s]: on a ray: %s; %s; conditions %s' % (
        x.mid().str(12, radius=False), name, ', '.join(onrays(dE)) or '-',
        ('threshold %s -> %s' % (regime(rank), regime(newrank))) if is_thr else 'no change of order',
        'OK' if not bad else bad))
    rank = newrank; lo = b
say('   width of the rational brackets around the events: < %s' % maxw.upper().str(3, radius=False))
say('4. thresholds (exact: roots of the degree-76 factor of disc_y E):')
for x, r1, r2 in thresholds: say('   %s -> %s at s = %s' % (r1, r2, x.str(20)))
say('5. result: %s' % ('(S0) and (S)_s CERTIFIED on (0, s_+) minus the thresholds' if not allbad else 'FAILURES: %s' % allbad))
say('   total time %.1f s' % (time.time() - T0))
with open(os.path.join(OUT, 'bll_events.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
