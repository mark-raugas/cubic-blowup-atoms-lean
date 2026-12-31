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
"""Exact computations for the plane blow-up X~ = Bl_P X of a cubic fourfold X containing a plane P (sympy).

Toric model: Y = Bl_P P^5 (P = {x3 = x4 = x5 = 0}), a P^3-bundle over P^2; f = H - E is the pull-back of O(1)
of P^2 under the projection from P. X~ in |L|, L = 3H - E = 2H + f. H*(Y) = Q[H,f]/(f^3, H^3(H-f)),
int_Y H^3 f^2 = 1. Curve classes: e (line in a fibre P^2 of E_Y = P x P^2 -> P), l' (line in a fibre P^3 of
Y -> P^2). Novikov variables q = Q^e, Qp = Q^{l'}; degree-0 coordinate sigma = Qp/q^2.
"""
import sympy as sp

H, f, lam, q, Qp, z, sg = sp.symbols('H f lam q Qp z sigma')
E = H - f; L = 2*H + f; c1 = 2*H + f
out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); out.append(s)

# ---------- 1. classical ring ----------------------------------------------------------------------------------
basis = [H**a * f**b for a in range(4) for b in range(3)]
def nf_classical(p):
    G = sp.groebner([f**3, H**3*(H - f)], H, f, order='grevlex')
    return G.reduce(sp.expand(p))[1]
def integ(p):
    r = sp.Poly(nf_classical(p), H, f)
    # degree-5 part: H^5 = H^4 f = H^3 f^2 = 1, H^2 f^3 = 0
    tot = 0
    for (a, b), c in r.terms():
        if a + b == 5:
            tot += c * (1 if b <= 2 else 0)
    return tot
say('1. dim H*(Y) =', len(basis), '; int_Y H^5, H^4 f, H^3 f^2 =', integ(H**5), integ(H**4*f), integ(H**3*f**2))
say('   int_X~ H^4 =', integ(L*H**4), '; int_X~ c1^4 =', integ(L*c1**4), '; int_X~ f^2 H^2 =', integ(L*f**2*H**2),
    '; int_X~ E^4 =', integ(L*E**4), '; int_X~ f^4 =', integ(L*f**4))
say('   D_0,D_1,D_2 ~ H; D_3,D_4,D_5 ~ f; D_E = E = H - f; c1(Y) = 3H + 3f + E = 4H + 2f; c1(X~) = c1(Y) - L = 2H + f')
say('   e: (H,f).e = (0,1), E.e = -1, L.e = 1, c1.e = 1;  l\': (H,f).l\' = (1,0), E.l\' = 1, L.l\' = 2, c1.l\' = 2')

# ---------- 2. I-function: no z^{-1} term (trivial mirror map) --------------------------------------------------
def Icoef(d1, d2, zz):
    """coefficient of q^d1 Qp^d2 in the I-function of X~ (classical-ring valued rational function of z)."""
    num = sp.prod([L + k*zz for k in range(1, d1 + 2*d2 + 1)])
    den = sp.prod([(H + k*zz)**3 for k in range(1, d2 + 1)]) * sp.prod([(f + k*zz)**3 for k in range(1, d1 + 1)])
    m = d2 - d1   # E.beta
    eE = sp.prod([E + k*zz for k in range(1, m + 1)]) if m >= 0 else 1/sp.prod([E + k*zz for k in range(m + 1, 1)])
    return num / den / eE
w = sp.symbols('w')   # w = 1/z
z1 = []
for d1 in range(0, 4):
    for d2 in range(0, 3):
        if d1 == d2 == 0: continue
        c = sp.series(sp.together(Icoef(d1, d2, 1/w)), w, 0, 2).removeO()
        c1w = sp.expand(c).coeff(w, 1)
        c1w = nf_classical(sp.expand(L*c1w))   # restrict to X~ (multiply by L)
        if c1w != 0: z1.append((d1, d2, c1w))
say('2. z^{-1}-coefficients of I restricted to X~ for d1<=3, d2<=2:', z1 if z1 else 'none', '(mirror map trivial: J = I)')
say('   reason: z-degree of the beta-term is -c1.beta - (coh. degree); c1.beta = 1 only for beta = e, and the e-term')
say('   carries the factor E (E.e = -1), of cohomological degree 1.')

# ---------- 3. Batyrev ring and spectrum ------------------------------------------------------------------------
rels = [f**3 - q*E*L, H**3*E - Qp*L**2]
Gq = sp.groebner([r.subs({q: 1, Qp: sg}) for r in rels], H, f, order='grevlex', domain=sp.QQ.frac_field(sg))
say('3. Groebner leading monomials of the Batyrev ideal (q=1, Qp=sigma):', [sp.Poly(g, H, f).monoms()[0] for g in Gq.exprs])
def nfq(p): return Gq.reduce(sp.expand(p))[1]
B = basis
def vec(p):
    P = sp.Poly(nfq(p), H, f)
    return [sp.together(P.coeff_monomial(b)) for b in B]
def mulmat(g): return sp.Matrix([vec(g*b) for b in B]).T
ML = mulmat(L)
img = ML.columnspace()
say('   dim R =', len(B), '; rank of L on R =', len(img), ' (= dim of the ambient part L.R)')
# matrix of multiplication by c1 = L on L.R
Bimg = sp.Matrix.hstack(*img)
coords = []
for v in img:
    w_ = ML * v
    sol = Bimg.solve_least_squares(w_) if False else None
Mimg = (Bimg.T*Bimg).inv() * Bimg.T * ML * Bimg
Mimg = Mimg.applyfunc(sp.cancel)
cp = sp.factor(Mimg.charpoly(lam).as_expr())
say('   charpoly of c1* on L.R (dim 9):', cp)

# ---------- 4. structure of the spectrum ------------------------------------------------------------------------
P6 = sp.factor(sp.cancel(cp / lam**3))
P6e = sp.expand(P6)
say('4. P6 =', P6e)
say('   P6(0) =', sp.factor(P6e.subs(lam, 0)), '; P6(-1) =', sp.factor(P6e.subs(lam, -1)), '; P6 at sigma = 0:',
    sp.factor(P6e.subs(sg, 0)))
say('   disc_lam P6 =', sp.factor(sp.discriminant(P6e, lam)))
cub = 16777216*sg**3 + 37289984*sg**2 + 48896*sg + 27
say('   real roots of the cubic factor of the discriminant:', [sp.N(r, 8) for r in sp.Poly(cub, sg).real_roots()])
ranks = [(Mimg**k).applyfunc(sp.cancel).rank(simplify=True) for k in (1, 2, 3)]
say('   ranks of c1*, (c1*)^2, (c1*)^3 on L.R at generic sigma:', ranks,
    '(9 - rank = dim ker; 6 = 9 - 3: the eigenvalue 0 is semisimple of multiplicity 3 iff all ranks are 6)')
for sv in (sp.Rational(1, 20), sp.Rational(27, 64)):
    Ms = Mimg.subs(sg, sv)
    say('   sigma = %s: ranks of c1*, (c1*)^2, (c1*)^3 =' % sv, [(Ms**k).rank() for k in (1, 2, 3)])
# Sturm count of real roots of P6 for sample sigma, and of positive roots (one: X0)
for sv in (sp.Rational(1, 1000), sp.Rational(1, 20), sp.Rational(2, 5), sp.Rational(1, 2), 1, 5):
    Pv = sp.Poly(P6e.subs(sg, sv), lam)
    say('   sigma = %s: real roots of P6 = %d, positive = %d' % (sv, Pv.count_roots(), Pv.count_roots(0, sp.oo) - (1 if Pv.eval(0) == 0 else 0)))
import os
od = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output'); os.makedirs(od, exist_ok=True)
with open(os.path.join(od, 'plane_spectrum.txt'), 'w') as fh:
    fh.write('\n'.join(out) + '\n')
