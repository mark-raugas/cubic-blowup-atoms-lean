# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The switch point of Property O for Bl_l X (text after thm:bll-H1).

Eigenvalues of c1* at tau(s), q = 1, are v = u - 2s (u a root of P_s) and -2s (K3 block).
Q(v) = P_s(v + 2s).  For 0 < s < s_+ the only real root of Q is r = xi_0 - 2s; the others come in
conjugate pairs v, conj(v) with |v|^2 = v conj(v).  So |v| = r for a non-real root v iff the product
of two roots of Q equals the square of a third.  With M(t) = prod_{i<j}(t - v_i v_j) (char. poly of
Lambda^2 of the companion matrix), every such s is a root of
    G(s) = Res_r(Q(r), M(r^2)).
M is obtained exactly from Res_x(Q(x), x^7 Q(t/x)) = c * M(t)^2 * prod_i (t - v_i^2) and
prod_i (t - v_i^2) = -Q(x)Q(-x)|_{x^2=t}.  The K3 eigenvalue -2s has modulus r iff r = 2s, i.e.
Q(2s) = P_s(4s) = 0; and r > 0 iff P_s(2s) < 0 there (Q(0) = P_s(2s)).
Outputs: the factorisation of G, real-root isolation on (0, s_+) (exact, flint), and certified
sample checks (acb roots of P_s at rational s) of which event is a genuine modulus tie.
Usage: python -I a29_propO.py"""
import sys, time
from fractions import Fraction
import flint
from flint import fmpz_mpoly_ctx, fmpz_poly, fmpq_poly, fmpq, arb, acb, acb_poly, ctx

T0 = time.time()
R = fmpz_mpoly_ctx.get(('x', 't', 's'), 'lex')
x, t, s = R.gens()
def P(lam, s):
    return (lam**7 - 16*s*lam**6 + (96*s**2 + 8)*lam**5 - (256*s**3 + 933*s)*lam**4
            + (256*s**4 - 4696*s**2 + 16)*lam**3 + (432*s**3 - 6264*s)*lam**2 - 972*s**2*lam
            + 729*s**3 - 11664*s)
Qx = P(x + 2*s, s)
# x^7 Q(t/x): substitute coefficientwise
# build x^7 Q(t/x) = sum_k a_k(s) t^k x^(7-k), where Q = sum_k a_k(s) x^k
terms = {}
for (ex, et, es), c in zip(Qx.monoms(), Qx.coeffs()):
    assert et == 0
    terms.setdefault(ex, 0)
    terms[ex] += c * s**es
Qrev = sum(a * t**k * x**(7 - k) for k, a in terms.items())
Rx = Qx.resultant(Qrev, 'x')                     # polynomial in t, s
# -Q(x)Q(-x) with x^2 = t
QQ = -(Qx * Qx.compose(-x, t, s))
QQt = sum(c * t**(ex // 2) * s**es for (ex, et, es), c in zip(QQ.monoms(), QQ.coeffs()) if True)
assert all(ex % 2 == 0 for (ex, et, es) in QQ.monoms())
q, rem = divmod(Rx, QQt)
assert rem == 0, 'division failed'
M = q.sqrt()                                       # raises if not a square up to sign
if M is None or M * M != q:
    M = (-q).sqrt(); assert M * M == -q
print('M(t): t-degree', M.degrees()[1], ' s-degree', M.degrees()[2], flush=True)
Mr = M.compose(x, x * x, s)                        # M(x^2)
G = Qx.resultant(Mr, 'x')                          # polynomial in s only
print('G(s) computed: s-degree', G.degrees()[2], ' t = %.1f s' % (time.time() - T0), flush=True)
# convert to fmpz_poly in s
deg = G.degrees()[2]
co = [0] * (deg + 1)
for (ex, et, es), c in zip(G.monoms(), G.coeffs()): co[es] += int(c)
Gs = fmpz_poly(co)
cont, fac = Gs.factor()
print('content', cont)
SPLUS_LO, SPLUS_HI = Fraction(28005, 10000), Fraction(28006, 10000)
events = []
for f, e in fac:
    d = f.degree()
    print('  factor degree %3d, multiplicity %d' % (d, e))
    events.append((f, e))
# exact real-root isolation in (0, s_+): use fmpq_poly real roots via sign changes on a fine
# rational grid followed by bisection (exact rational arithmetic), plus Sturm count check (sympy)
import sympy as sp
S = sp.symbols('s')
tot = []
for f, e in fac:
    pf = sp.Poly(list(reversed([int(c) for c in f.coeffs()])), S)
    ivs = pf.intervals()                            # exact isolating intervals of all real roots
    for (a, b), m in ivs:
        a, b = Fraction(int(sp.numer(a)), int(sp.denom(a))), Fraction(int(sp.numer(b)), int(sp.denom(b)))
        if b <= 0 or a >= SPLUS_HI: continue
        # refine to width 1e-12
        lo, hi = a, b
        fv = lambda v: pf.eval(sp.Rational(v.numerator, v.denominator))
        if lo == hi:
            tot.append((f.degree(), e, lo, hi)); continue
        flo = fv(lo)
        while hi - lo > Fraction(1, 10**14):
            mid = (lo + hi) / 2; fm = fv(mid)
            if fm == 0: lo = hi = mid; break
            if (fm > 0) == (flo > 0): lo, flo = mid, fm
            else: hi = mid
        tot.append((f.degree(), e, lo, hi))
tot.sort(key=lambda z: z[2])
print('real roots of G in (0, s_+) (factor degree, multiplicity, isolating interval):')
for d, e, lo, hi in tot:
    print('  deg %3d  mult %d  [%.14f, %.14f]' % (d, e, float(lo), float(hi)))
# the K3 tie Q(2s) = P_s(4s) and positivity of r: P_s(2s)
P4 = sp.Poly(sp.expand(P(4*S, S)), S); P2 = sp.Poly(sp.expand(P(2*S, S)), S)
print('P_s(4s) =', sp.factor(P4.as_expr()), '; real roots:', [sp.N(r, 12) for r in sp.real_roots(P4)])
print('P_s(2s) =', sp.factor(P2.as_expr()), '; real roots:', [sp.N(r, 12) for r in sp.real_roots(P2)])
# certified evaluation: at rational s, isolate the roots of P_s and compare |u - 2s| with r
ctx.prec = 200
def moduli(sq):
    sq = fmpq(sq.numerator, sq.denominator)
    co = [729*sq**3 - 11664*sq, -972*sq**2, 432*sq**3 - 6264*sq, 256*sq**4 - 4696*sq**2 + 16,
          -(256*sq**3 + 933*sq), 96*sq**2 + 8, -16*sq, 1]
    roots = fmpq_poly(co).complex_roots()
    vs = [ro - acb(arb(2) * arb(sq)) for ro, m in roots]
    real = [v for v in vs if v.imag.contains(0) and not (v.imag > 0 or v.imag < 0)]
    assert len(real) == 1
    r = real[0].real
    others = sorted([(abs(v), v) for v in vs if v is not real[0]], key=lambda z: -float(z[0].mid()))
    return r, others
def check(sq, label=''):
    r, others = moduli(sq)
    big = [(m, v) for m, v in others if not (m < r)]
    ok = all(m < r for m, v in others) and (2*arb(sq.numerator)/sq.denominator < r)
    print('  s = %-22s r = xi0-2s = %s; largest other |v| = %s (v = %s); Property O certified: %s %s'
          % (sq, r.str(12), others[0][0].str(12), others[0][1].str(8), ok, label))
    return ok
print('certified checks at rational s (acb root isolation, 200 bits):')
for sq in [Fraction(1, 10**4), Fraction(1, 100), Fraction(1234, 100000), Fraction(12389, 10**6),
           Fraction(12390, 10**6), Fraction(1239, 100000), Fraction(124, 10**4), Fraction(13, 1000), Fraction(1, 30),
           Fraction(1, 2), Fraction(1), Fraction(2), Fraction(27, 10), Fraction(2800, 1000)]:
    check(sq)
big = [f for f, e in fac if f.degree() == 168][0]
import os
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'F168.txt'), 'w') as fh:
    fh.write(' '.join(str(int(c)) for c in big.coeffs()) + '\n')
print('F168: coefficients (lowest first) written to output/F168.txt; odd coefficients all zero:',
      all(int(c) == 0 for c in big.coeffs()[1::2]), '; max bits', max(abs(int(c)).bit_length() for c in big.coeffs()))
for f, e in fac:
    print('  factor deg %d mult %d: %s' % (f.degree(), e, str(f) if f.degree() <= 6 else '(F168)'))
print(' t = %.1f s' % (time.time() - T0))
