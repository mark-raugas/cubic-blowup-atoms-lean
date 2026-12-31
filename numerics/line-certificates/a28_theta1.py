# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Ball-arithmetic enclosures of theta_1(s) for Bl_l X (cor:C, cor:bll-tau0,
tab:centres, def:bll-window and the text after it).

theta_1(s) = least theta in (0, pi) at which two slopes tie, i.e. the least value in (0, pi) of
arg(u - u') mod pi over pairs of distinct points u, u' of the spectrum {0} u {P_s = 0}
(eigenvalues of c1* + 2s; the common shift by 2s changes no difference).
At rational s the seven roots of P_s are isolated rigorously (flint fmpq_poly.complex_roots, which
validates the enclosures), every difference is enclosed as an acb, and its tie angle
arg(d) mod pi as an arb.  The pair (xi_0, 0) has d real exactly (xi_0 is the only real root), so its
tie is 0 mod pi and lies outside (0, pi).  Every other difference must have certified nonzero
imaginary part; theta_1 is then the least of the tie enclosures, and it is certified when its upper
bound lies below the lower bound of every other tie.
At the thresholds s_AC, s_CB, s_BB' (roots of F_76, coefficients read from the Lean
module CubicBlowupAtoms/BlowupLineRoots.lean, copied to F76.txt), s is a ball of radius < 1e-40 around the exact root, obtained by
exact bisection; the seven roots are enclosed by acb_poly.roots on the ball polynomial (validated
isolation for every s in the ball).  Exactly two more pairs then have undecided Im d: the two upper roots
with equal imaginary parts at the threshold and their conjugates, whose ties are exactly 0 there; theta_1(threshold) is the
least of the remaining ties.
Usage: python -I a28_theta1.py [F76.txt | path to CubicBlowupAtoms/BlowupLineRoots.lean]"""
import re, sys, os
from fractions import Fraction
from flint import arb, acb, acb_poly, fmpq_poly, fmpq, ctx, fmpz_poly
ctx.prec = 256
PI = arb.pi()
DEG = 180 / PI

def coeffs_low(sv):  # P_s, lowest degree first, for s an arb/acb/fmpq
    return [729*sv**3 - 11664*sv, -972*sv**2, 432*sv**3 - 6264*sv, 256*sv**4 - 4696*sv**2 + 16,
            -(256*sv**3 + 933*sv), 96*sv**2 + 8, -16*sv, 1]

def roots_exact(sq):
    sq = fmpq(sq.numerator, sq.denominator)
    rts = fmpq_poly(coeffs_low(sq)).complex_roots()
    assert all(m == 1 for r, m in rts) and len(rts) == 7
    return [r for r, m in rts]

def roots_ball(sball):
    p = acb_poly([acb(c) for c in coeffs_low(acb(sball))])
    rts = p.roots()                                  # validated isolation (raises otherwise)
    assert len(rts) == 7
    return rts

def is_real_root(r):
    return r.imag.contains(0) and not (r.imag > 0 or r.imag < 0)

def ties(rts):
    """list of (tie arb in radians or None if Im d undecided, label)"""
    pts = [(acb(0), '0')] + [(r, 'u%d' % i) for i, r in enumerate(rts)]
    out = []
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = pts[j][0] - pts[i][0]
            if d.imag > 0: a = d.arg()
            elif d.imag < 0: a = d.arg() + PI
            else: a = None
            out.append((a, pts[i][1], pts[j][1], d))
    return out

def name_roots(rts):
    """names by the conventions of lem:bll-spectrum (valid off thresholds in the given regime)"""
    real = [r for r in rts if is_real_root(r)]
    up = sorted([r for r in rts if r.imag > 0], key=lambda r: float(r.imag.mid()))
    return real, up

def theta1(rts, allow_undecided=0):
    T = ties(rts)
    und = [t for t in T if t[0] is None]
    # the pair (0, xi_0) is real exactly; any other undecided pair is allowed only at a threshold
    real_pairs = [t for t in und if t[1] == '0' and is_real_root(t[3]) ]
    others_und = [t for t in und if t not in real_pairs]
    assert len(real_pairs) == 1, 'expected exactly one real difference (0, xi_0)'
    assert len(others_und) == allow_undecided, 'undecided ties: %r' % [(t[1], t[2], t[3].str(5)) for t in others_und]
    dec = sorted([t for t in T if t[0] is not None], key=lambda t: float(t[0].mid()))
    lo = dec[0]
    second = dec[1]
    certified = lo[0].upper() < second[0].lower()
    return lo, second, certified, others_und

def report(tag, rts, allow_undecided=0):
    lo, second, ok, und = theta1(rts, allow_undecided)
    th = lo[0] * DEG
    print('  %-26s theta_1 = %s deg  (pair %s,%s; next tie %s deg; minimiser certified: %s)%s'
          % (tag, th.str(10, radius=True), lo[1], lo[2], (second[0] * DEG).str(6), ok,
             '' if not und else '  [threshold pairs %s excluded]' % ', '.join('%s,%s (Im d = %s)' % (t[1], t[2], t[3].imag.str(3)) for t in und)))
    return th, ok

print('=== theta_1 at rational s (exact P_s, validated root isolation, %d bits)' % ctx.prec)
res = {}
for sq, name in [(Fraction(1, 10**4), 's = 10^-4'), (Fraction(1, 100), 's = 0.01'), (Fraction(1, 30), 's = 1/30'),
                 (Fraction(1), 's = 1 (tau = 0)'), (Fraction(2), 's = 2'), (Fraction(17, 1000), 's = 0.017'), (Fraction(1, 10), 's = 0.1'),
                 (Fraction(13, 10), 's = 1.3')]:
    th, ok = report(name, roots_exact(sq)); res[name] = (th, ok)

# ---- thresholds ------------------------------------------------------------------------------------
# F_76 (lowest coefficient first): by default F76.txt next to this script, a copy of F76L in
# the Lean module CubicBlowupAtoms/BlowupLineRoots.lean; a path to that .lean file may be given instead.
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'F76.txt')
src = open(path).read()
if path.endswith('.lean'):
    m = re.search(r'def F76L : List ℤ :=\s*\[(.*?)\]', src, re.S)
    F76 = fmpz_poly([int(x) for x in m.group(1).replace('\n', ' ').split(',')])
else:
    F76 = fmpz_poly([int(x) for x in src.split()])
print('F76 degree', F76.degree())
def ev(p, q):  # exact rational evaluation
    return fmpq_poly(p)(fmpq(q.numerator, q.denominator))
def refine(a, b, width=Fraction(1, 10**45)):
    fa = ev(F76, a); fb = ev(F76, b); assert fa * fb < 0
    while b - a > width:
        mth = (a + b) / 2; fm = ev(F76, mth)
        if fm == 0: return mth, mth
        if (fm > 0) == (fa > 0): a, fa = mth, fm
        else: b = mth
    return a, b
print('=== theta_1 at the thresholds (s a ball around the exact root of F_76)')
for (A, B, name) in [(Fraction(12306, 10**6), Fraction(13673, 10**6), 's_AC'),
                     (Fraction(21194, 10**6), Fraction(21878, 10**6), 's_CB'),
                     (Fraction(1137702, 10**6), Fraction(1225218, 10**6), "s_BB'")]:
    a, b = refine(A, B)
    sball = (arb(a.numerator) / a.denominator).union(arb(b.numerator) / b.denominator)
    print('  %s in %s, ball radius %s' % (name, sball.str(20), sball.rad().str(3)))
    rts = roots_ball(sball)
    th, ok = report(name, rts, allow_undecided=2); res[name] = (th, ok)
print('ALL CERTIFIED:', all(ok for th, ok in res.values()))
