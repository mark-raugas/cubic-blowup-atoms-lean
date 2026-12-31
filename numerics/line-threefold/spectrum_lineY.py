# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, the authors.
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
"""Spectrum and root geometry for Bl_l Y (Y a smooth cubic threefold, l a line), exact (sympy) and in ball arithmetic
(python-flint arb), at q = 1.

 1. Ring checks: int c1^3 = 18, int H^3 = 3, dim H_amb = 6; the Batyrev ring R_s, char poly of C = 2x + E on L.R_s
    (= lambda^2 P_s), Jordan type at 0 (ranks of C, C^2 at three s); disc P_s; P_s(0).
 2. The complement: the Batyrev character on pi^* H^3(Y) (x -> 0, H -> gamma) forces gamma = 0 (kappa = -2).
 3. Real-root structure: Sigma n R_{>0} = {1/128, s_c}; Sturm counts at rational points of the three intervals;
    local structure at s = 1/128 (two real lines: a crossing) and at s_c (quadratic part a square: a cusp, the
    difference of the colliding roots ~ (s - s_c)^{3/2}); which roots collide (labels by continuity from s -> 0).
 4. Midpoint events: Res_mu(P_s(mu), S_s(mu)), S_s the midpoint polynomial; its positive roots; in (s_c, oo) the only
    one is s_e = 4.0574..., where Re zeta = eta_+; Re zeta < xi_0 on (s_c, oo), so xi_0 is the unique maximiser of Re u
    for every s > 0.
 5. Windows theta_1(s) in ball arithmetic at sample points; slope orders; Property O at s = 1 (tau = 0).
 6. Large s: P_s(4s + mu) and the limit theta_1 -> 0.
Writes output/spectrum_lineY.txt.  Run: python -I spectrum_lineY.py (about a minute)."""
import os
import sympy as sp
from flint import arb, acb, acb_poly, fmpq, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


s, lam, mu, x, E, t, m = sp.symbols('s lam mu x E t m')
PY = (lam**4 + (2 - 12 * s) * lam**3 + (48 * s**2 - 142 * s + 1) * lam**2 - 2 * s * (32 * s**2 + 164 * s + 117) * lam
      - 27 * s * (s + 4))

# ---------- 1. ring ----------------------------------------------------------------------------------------
G = sp.groebner([x**3, (x + E)**2 * E], E, x, order='grevlex')
H = x + E
L = 3 * x + 2 * E


def intB(f):
    r = sp.Poly(G.reduce(sp.expand(f))[1], x, E)
    return r.coeff_monomial(x**2 * E**2)


say('1. int_B x^2 H^2 =', intB(x**2 * H**2), '; int_Y c1^3 =', intB(L * (2 * x + E)**3), '; int_Y H^3 =', intB(L * H**3),
    '; int_Y x^2 H =', intB(L * x**2 * H), '; int_Y E^3 =', intB(L * E**3))
Gb = sp.groebner([x**3 - E * L, (x + E)**2 * E - s * L**2], E, x, order='grevlex')
mons = sorted({mm for a in range(5) for b in range(5) for mm in sp.Poly(Gb.reduce(x**a * E**b)[1], x, E).monoms()})
say('   Batyrev ring R_s: standard monomials', mons, '(dim %d)' % len(mons))


def vec(f):
    r = sp.Poly(Gb.reduce(sp.expand(f))[1], x, E)
    return [r.coeff_monomial(x**a * E**b) for (a, b) in mons]


Lsub = sp.Matrix([vec(L * x**a * E**b) for (a, b) in mons]).T
basisL = Lsub.columnspace()
say('   dim L.R_s =', len(basisL))
Bm = sp.Matrix.hstack(*basisL)
Cm = sp.Matrix.hstack(*[sp.Matrix(vec((2 * x + E) * sum(bv[i] * x**mons[i][0] * E**mons[i][1] for i in range(len(mons)))))
                        for bv in basisL])
Mc = (Bm.pinv() * Cm).applyfunc(sp.cancel)
assert (Bm * Mc - Cm).applyfunc(sp.cancel) == sp.zeros(*Cm.shape)
cp = sp.factor(Mc.charpoly(lam).as_expr())
say('   char poly of C = 2x + E on L.R_s:', cp, '; = lambda^2 P_s:', sp.cancel(cp / (lam**2 * PY)) == 1)
for sv in (sp.Rational(1, 7), sp.Rational(1, 300), sp.Rational(1, 20)):
    Ms = Mc.subs(s, sv)
    say('   s = %s: rank C = %d, rank C^2 = %d (Jordan type (2) at 0)' % (sv, Ms.rank(), (Ms * Ms).rank()))
disc = sp.factor(sp.discriminant(PY, lam))
say('   disc_lambda P_s =', disc, '; P_s(0) =', sp.factor(PY.subs(lam, 0)))

# ---------- 2. the complement -----------------------------------------------------------------------------
g_, a_ = sp.symbols('gamma alpha')
r1 = sp.expand(a_**3 - (g_ - a_) * (2 * g_ + a_))
r2 = sp.expand(g_**2 * (g_ - a_) - s * (2 * g_ + a_)**2)
say('2. Batyrev character on pi^*H^3(Y), x -> alpha, H -> gamma = (beta + 2)s: relations', r1, '=0,', r2, '=0;',
    'alpha = 0 (curves of class e lie in E) gives', sp.solve([r1.subs(a_, 0), r2.subs(a_, 0)], g_), '=> beta = -2')

# ---------- 3. real roots -------------------------------------------------------------------------------
sc = (13 * sp.sqrt(13) - 46) / 27
lc = -(35 + 13 * sp.sqrt(13)) / 54
say('3. positive zeros of s * P_s(0) * disc: 1/128 and s_c = (13 sqrt13 - 46)/27 =', sp.N(sc, 15))
Pl = sp.Poly(PY, lam)
for sv in (sp.Rational(1, 256), sp.Rational(1, 50), sp.Rational(1, 10), sp.Integer(1), sp.Integer(5), sp.Integer(100)):
    p_ = sp.Poly(PY.subs(s, sv), lam)
    say('   s = %s: number of real roots %d; real roots %s' % (sv, p_.count_roots(), [sp.N(r_, 10) for r_ in p_.real_roots()]))
fac = sp.factor(PY.subs(s, sp.Rational(1, 128)))
say('   P_{1/128} =', fac)
Q2 = sp.Poly(sp.expand(PY.subs({s: sp.Rational(1, 128) + t, lam: sp.Rational(-27, 32) + m})), t, m)
qf = {mm: c for mm, c in Q2.terms() if sum(mm) <= 2}
say('   at (s, lam) = (1/128, -27/32): terms of order <= 2:', qf, '; discriminant of the quadratic part:',
    qf.get((1, 1), 0)**2 - 4 * qf.get((2, 0), 0) * qf.get((0, 2), 0), '> 0: two real lines, a crossing')
Qc = sp.Poly(sp.expand(PY.subs({s: sc + t, lam: lc + m})), t, m)
qc = {mm: sp.nsimplify(sp.simplify(c)) for mm, c in Qc.terms() if sum(mm) <= 2}
say('   at (s_c, lam_c), lam_c = -(35 + 13 sqrt13)/54 =', sp.N(lc, 12), ': P = d_lam P = d_s P = 0:',
    [sp.simplify(e.subs({s: sc, lam: lc})) for e in (PY, sp.diff(PY, lam), sp.diff(PY, s))])
dq = sp.simplify(qc.get((1, 1), 0)**2 - 4 * qc.get((2, 0), 0) * qc.get((0, 2), 0))
say('   discriminant of the quadratic part at (s_c, lam_c):', dq, '(zero: the quadratic part is a square, a cusp);',
    'cubic coefficient along the line is nonzero, so the colliding roots differ by c (s - s_c)^{3/2}, c != 0')
# along m = -k t (the kernel line of the square), the cubic term:
k_ = sp.simplify(qc[(1, 1)] / (2 * qc[(0, 2)]))
cub = sp.simplify(sp.expand(sum(c * t**i * (-k_ * t)**j for (i, j), c in Qc.terms() if i + j == 3)) / t**3)
say('   kernel line m = -%s t; cubic form there / t^3 =' % sp.N(k_, 10), sp.N(cub, 12))

# labels by continuity
ctx.prec = 200


def roots_at(sv):
    sv = arb(sv) if not isinstance(sv, (arb, acb)) else sv
    c = [-27 * sv * (sv + 4), -2 * sv * (32 * sv**2 + 164 * sv + 117), 48 * sv**2 - 142 * sv + 1, 2 - 12 * sv, 1]
    return acb_poly([acb(cc) for cc in c]).roots()


for sv in (fmpq(1, 10**4), fmpq(1, 256), fmpq(1, 64), fmpq(1, 32)):
    rr = sorted(roots_at(arb(sv)), key=lambda z: float(z.real.mid()))
    say('   s = %s: roots (ball enclosures, sorted): %s' % (sv, [r_.real.str(8, radius=False) for r_ in rr]))
say('   continuity from s -> 0 (xi_0,1 = +-sqrt(108 s) + ..., eta_+- = -1 -+ 2 sqrt(s) + ...): order on (0, 1/128):',
    'eta_- < eta_+ < xi_1 < 0 < xi_0; at 1/128 xi_1 and eta_+ cross at -27/32; on (1/128, s_c): eta_- < xi_1 < eta_+ < 0 < xi_0;',
    'at s_c the two most negative (eta_-, xi_1) meet at lam_c and become the pair zeta_+- (Im zeta_+ > 0)')

# ---------- 4. midpoint events -------------------------------------------------------------------------
R = sp.factor_list(sp.resultant(PY, PY.subs(lam, 2 * mu - lam), lam))
Sm = [f for f, mm in R[1] if mm == 2 and sp.degree(f, mu) > 1][0]
F = sp.factor_list(sp.resultant(PY.subs(lam, mu), Sm, mu))
say('4. Res_lam(P(lam), P(2mu - lam)) = const * P(mu) * S(mu)^2, deg_mu S =', sp.degree(Sm, mu))
for f, mm in F[1]:
    if sp.degree(f, s) > 0:
        pos = [r_ for r_ in sp.Poly(f, s).real_roots() if r_ > 0]
        say('   factor of degree %d (mult %d) of Res_mu(P, S): positive roots %s' % (sp.degree(f, s), mm, [sp.N(r_, 12) for r_ in pos]))
F11 = [f for f, mm in F[1] if sp.degree(f, s) == 11][0]
se = [r_ for r_ in sp.Poly(F11, s).real_roots() if r_ > sc][0]
iv = sp.Poly(F11, s).intervals(eps=sp.Rational(1, 10**12))
say('   in (s_c, oo) the only root is s_e in', [i for i in iv if i[0][0] > 1][0][0], '~', sp.N(se, 14))
for sv in (1, 10):
    rr = roots_at(arb(sv))
    cz = [r_ for r_ in rr if float(r_.imag.mid()) > 1e-9][0]
    reals = sorted([float(r_.real.mid()) for r_ in rr if abs(float(r_.imag.mid())) < 1e-9])
    say('   s = %s: Re zeta = %s, eta_+ = %.10g, xi_0 = %.10g' % (sv, cz.real.str(10, radius=False), reals[0], reals[1]))
say('   => on (s_c, s_e) Re zeta < eta_+ < 0 < xi_0, on (s_e, oo) eta_+ < Re zeta < xi_0; xi_0 is the unique maximiser of',
    'Re u for every s > 0 (on (0, s_c) all roots are real and xi_0 is the only positive one)')

# ---------- 5. windows ------------------------------------------------------------------------------------
pi = arb.pi()


def nreal(sv):
    return sp.Poly(PY.subs(s, sp.Rational(int(sv.p), int(sv.q))), lam).count_roots()


def classify(sv):
    """roots as balls; the real ones are those whose ball meets the real axis, checked against the Sturm count."""
    rr = list(roots_at(arb(sv)))
    re_ = [r_ for r_ in rr if r_.imag.contains(0)]
    assert len(re_) == nreal(sv)
    return rr, re_


def window(sv):
    """least positive tie theta = arg(u - u') mod 180 (degrees), u, u' in {0} u {roots}; ties of two real points
    lie at 0 and are skipped."""
    rr, re_ = classify(sv)
    pts = [(r_, r_ in re_) for r_ in rr] + [(acb(0), True)]
    ties = []
    for i in range(5):
        for j in range(i + 1, 5):
            if pts[i][1] and pts[j][1]:
                continue
            d = pts[i][0] - pts[j][0]
            assert not d.imag.contains(0)
            a = d.arg() / pi * 180
            if float(a.mid()) < 0:
                a = a + 180
            ties.append(a)
    th = min(ties, key=lambda a: float(a.mid()))
    return th, rr


say('5. windows theta_1(s) (degrees, ball arithmetic):')
for sv in (fmpq(1, 10**4), fmpq(1, 256), fmpq(1, 50), fmpq(1, 32)):
    rr, re_ = classify(sv)
    say('   s = %s: all four roots real (Sturm): %s -> Theta_s = (0, 180)' % (sv, len(re_) == 4))
for sv in (fmpq(1, 30), fmpq(1, 25), fmpq(1, 20), fmpq(1, 10), fmpq(1, 2), fmpq(1), fmpq(4), fmpq(5), fmpq(10), fmpq(100)):
    th, rr = window(sv)
    say('   s = %s: theta_1 = %s deg' % (sv, th.str(10)))
# Property O at s = 1
rr = roots_at(arb(1))
ev = [r_ - 2 for r_ in rr] + [acb(-2)]
mods = sorted([(abs(e), e) for e in ev], key=lambda z: -float(z[0].mid()))
say('   s = 1 (tau = 0): eigenvalues of c1* = u - 2 and -2 (x 12): moduli', [m_[0].str(8) for m_ in mods],
    '; T =', mods[0][1].real.str(12), '; second modulus', mods[1][0].str(8))

# ---------- 6. large s -------------------------------------------------------------------------------
Pl = sp.expand(PY.subs(lam, 4 * s + mu))
say('6. P_s(4s + mu) =', sp.collect(Pl, mu), '; so as s -> oo: xi_0, zeta_+- = 4s + 864^{1/3} s^{2/3} zeta_3^k (1 + o(1)),',
    'eta_+ ~ -27/(64 s); theta_1(s) ~ arg(zeta_+ - eta_+) -> 0 like s^{-1/3}')
with open(os.path.join(OUT, 'spectrum_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
