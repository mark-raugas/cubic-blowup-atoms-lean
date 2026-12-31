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
"""Ball-arithmetic certification of (iv) in the proof of the spectrum lemma of the plane blow-up
(sympy, python-flint): xi_0 is the unique eigenvalue of maximal real part for every sigma > 0.

A second root u with Re u = xi_0 makes xi_0 the midpoint of a conjugate pair, so sigma is a zero of
Res_c(P6(c), F(c)) for a non-diagonal factor F of Res_lam(P6(lam), P6(2c - lam)). This script
 1. recomputes these resultants exactly and counts the positive real zeros of each of their
    irreducible factors exactly (Sturm sequences);
 2. isolates the positive zeros of the one factor that has any (degree 9) in rational intervals;
 3. at each zero, with sigma as a real ball, encloses the six roots of P6 by ball arithmetic and
    checks that exactly one of them is real and positive (xi_0), and that every other root has real
    part below 0, so that Re u = xi_0 does not hold there for a root u != xi_0: the coincidence of
    real parts at such a sigma is between two other roots.
Run from this folder:  python -I realmax_plane.py   (a few seconds; writes output/realmax_plane.txt)."""
import os
import sympy as sp
from flint import arb, acb, acb_poly, ctx

ctx.prec = 200
out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)

s, lam, c = sp.symbols('sigma lam c')
P6 = (lam**6 + 3*lam**5 + (3 - 48*s)*lam**4 + (1 - 960*s)*lam**3 + (768*s**2 - 2424*s)*lam**2
      + (-13056*s**2 - 2268*s)*lam + (-4096*s**3 + 3456*s**2 - 729*s))

# 1. midpoint resultants and the positive zeros of their factors
Q = sp.factor(sp.resultant(P6, P6.subs(lam, 2*c - lam), lam))
facs = [f for f, m in sp.factor_list(Q)[1] if f.has(c)]
diag = [f for f in facs if sp.degree(f, c) == 6 and sp.rem(sp.Poly(f, c), sp.Poly(P6.subs(lam, c), c)).is_zero]
rest = [f for f in facs if f not in diag]
say('1. Res_lam(P6(lam), P6(2c - lam)): diagonal factor P6(c) found:', len(diag) == 1,
    '; non-diagonal factors of degrees', [sp.degree(f, c) for f in rest], 'in c')
positive = []
for f in rest:
    R = sp.resultant(P6.subs(lam, c), f, c)
    for g, m in sp.factor_list(R)[1]:
        if not g.has(s):
            continue
        gp = sp.Poly(g, s)
        npos = gp.count_roots(0, None) - (1 if gp.eval(0) == 0 else 0)
        say('   factor of degree %d in sigma (multiplicity %d): %d positive real zero(s) (exact count)'
            % (gp.degree(), m, npos))
        if npos:
            positive.append(gp)
assert len(positive) == 1 and positive[0].degree() == 9

# 2. exact isolation of the positive zeros of the degree-9 factor
g9 = positive[0]
ivs = [(a_, b_) for (a_, b_), mult in g9.intervals(eps=sp.Rational(1, 10**30)) if a_ >= 0]
say('2. degree-9 factor: positive zeros isolated in rational intervals of width < 1e-30:',
    ', '.join('%.12g' % float((a_ + b_) / 2) for a_, b_ in ivs))
assert len(ivs) == 2

# 3. ball roots of P6 at each zero
coeffs = [sp.Poly(P6, lam).coeff_monomial(lam**k) for k in range(7)]
def ball(q):
    q = sp.Rational(q)
    return arb(int(q.p)) / int(q.q)
ok = True
sigma_c = sp.Rational(27, 64)
for a_, b_ in ivs:
    mid = (a_ + b_) / 2
    rad = (b_ - a_) / 2
    sig = arb(ball(mid), float(rad) * 2)              # a real ball containing the zero
    assert sig.contains(ball(a_)) and sig.contains(ball(b_))
    pc = []
    for k in range(7):
        ck = sp.Poly(coeffs[k], s)
        val = arb(0)
        for (e,), cf in ck.terms():
            val += ball(cf) * sig**e
        pc.append(acb(val))
    roots = acb_poly(pc).roots()
    assert len(roots) == 6
    real_pos = [r for r in roots if r.imag.contains(0) and r.real > 0]
    others = [r for r in roots if r not in real_pos]
    xi0 = real_pos[0] if len(real_pos) == 1 else None
    maxre = max(float(r.real.upper()) for r in others)
    cond = xi0 is not None and all(r.real < 0 for r in others)
    ok = ok and cond
    say('3. sigma = %.10f (%s sigma_c): xi_0 in %s;' % (float(mid), '<' if mid < sigma_c else '>', xi0.real.str(8, radius=True)))
    say('   real parts of the other five roots:', ', '.join(r.real.str(8, radius=True) for r in others))
    say('   every other root has real part <= %.6f < 0 < xi_0: %s' % (maxre, cond))
say('Result: at both zeros xi_0 is the unique root of maximal real part:', ok)
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'realmax_plane.txt'), 'w') as fh:
    fh.write('\n'.join(out) + '\n')
