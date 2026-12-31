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
"""Exact checks for the Gamma line of O on Bl_P X (sympy):
 1. the positive real locus Z_R = {t in R_{>0}^5 : sigma/(t1...t5) + t1 + t3 = 1} of the mirror (q = 1, Qp = sigma),
    W0 = t2 + t4 + t5 + t3 t4 t5: the Lagrange system has exactly one solution on Z_R, given by a in (1/3, 1/2) with
    sigma = a^3 (3a-1)^3 / (1-2a)^6, critical value T = (3a-1)/(1-2a)^3; the resultant shows T is a root of P6;
 2. P6 has exactly one positive root for sigma > 0 (constant number of real roots; Descartes at one point);
 3. the positive root X0 is the unique maximiser of Re u over the spectrum for every sigma > 0: a second root with
    Re u = X0 would make X0 the midpoint of a conjugate pair, i.e. a common root of P6(c) and of the midpoint
    polynomial; the resultant R(sigma) of the two, with spurious factors removed, has no positive root
    except two zeros of a factor of degree 9, evaluated numerically here and certified by ball
    arithmetic in realmax_plane.py.
Output: output/mirror_plane.txt."""
import os, sympy as sp, numpy as np
out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)
a, T, s, lam, c, y = sp.symbols('a T sigma lam c y')
P6 = lam**6 + 3*lam**5 + (3 - 48*s)*lam**4 + (1 - 960*s)*lam**3 + (768*s**2 - 2424*s)*lam**2 + (-13056*s**2 - 2268*s)*lam + (-4096*s**3 + 3456*s**2 - 729*s)

# 1. Lagrange system on Z_R (derived by hand, verified here symbolically)
t1, t2, t3, t4, t5, L = sp.symbols('t1:6 Lmb', positive=True)
W0 = t2 + t4 + t5 + t3*t4*t5
W1 = s/(t1*t2*t3*t4*t5) + t1 + t3
sol_a = {t1: a, t3: 1 - 2*a, t4: (3*a - 1)/(1 - 2*a)**2, t5: (3*a - 1)/(1 - 2*a)**2}
x_ = (3*a - 1)/(1 - 2*a)**2
sol_a[t2] = x_ * a / (1 - 2*a)
sig_a = a**3 * (3*a - 1)**3 / (1 - 2*a)**6
lag = [sp.simplify((sp.diff(W0, v) * v - L * sp.diff(W1, v) * v).subs(sol_a).subs(s, sig_a)) for v in (t1, t2, t3, t4, t5)]
Lval = sp.solve(lag[1], L)[0]
say('1. critical point: t1 = a, t3 = 1-2a, t4 = t5 = (3a-1)/(1-2a)^2, t2 = a t4/(1-2a), sigma = a^3(3a-1)^3/(1-2a)^6')
say('   Lagrange equations satisfied:', all(sp.simplify(e.subs(L, Lval)) == 0 for e in lag), '; W1 = 1:',
    sp.simplify(W1.subs(sol_a).subs(s, sig_a) - 1) == 0)
Tval = sp.simplify(W0.subs(sol_a))
say('   critical value T(a) =', sp.factor(Tval))
say('   d sigma^(1/3)/da = ', sp.factor(sp.diff(a*(3*a - 1)/(1 - 2*a)**2, a)), '> 0 on (1/3,1/2): unique critical point for each sigma > 0')
R = sp.factor(sp.resultant(sp.numer(sp.together(T - Tval)), sp.numer(sp.together(s - sig_a)), a))
say('   Res_a(T - T(a), sigma - sigma(a)) =', R)
say('   P6(T) divides it:', sp.rem(sp.Poly(R, T), sp.Poly(P6.subs(lam, T), T)).is_zero)
# uniqueness of the positive solution of the Lagrange system: a general derivation
say('   (derivation: t1 = sigma/P from d/dt1; t4 = t5 from d/dt4 - d/dt5; t3 = 1 - 2a from W1 = 1; then x = (3a-1)/(1-2a)^2 and')
say('    positivity forces 1/3 < a < 1/2)')
# 2. number of positive roots
say('2. P6(0) =', sp.factor(P6.subs(lam, 0)), '; disc has no root in sigma > 0 (see plane_spectrum); at sigma = 1/20:',
    sp.Poly(P6.subs(s, sp.Rational(1, 20)), lam).count_roots(0, None), 'positive root(s),',
    sp.Poly(P6.subs(s, sp.Rational(1, 20)), lam).count_roots(), 'real roots')
# 3. midpoints
Q = sp.resultant(P6, P6.subs(lam, 2*c - lam), lam)
Q = sp.factor(Q)
say('3. midpoint polynomial Res_lam(P6(lam), P6(2c - lam)) factors as (deg in c):', [(sp.degree(f, c), m) for f, m in sp.factor_list(Q)[1]])
facs = [f for f, m in sp.factor_list(Q)[1] if f.has(c)]
# the factor P6(c) (diagonal i = j) appears; the others carry the midpoints of distinct pairs
diag = [f for f in facs if sp.rem(sp.Poly(f, c), sp.Poly(P6.subs(lam, c), c)).is_zero and sp.degree(f, c) == 6]
rest = [f for f in facs if f not in diag]
say('   diagonal factor found:', len(diag) == 1, '; other factors (deg in c):', [sp.degree(f, c) for f in rest])
for f in rest:
    Rs = sp.factor(sp.resultant(P6.subs(lam, c), f, c))
    fl = sp.factor_list(Rs)[1]
    say('   Res_c(P6(c), midpoint factor) = const *', ' * '.join('(%s)^%d' % (sp.factor(g), m) if sp.degree(g, s) < 4 else '(deg-%d poly)^%d' % (sp.degree(g, s), m) for g, m in fl))
    for g, m in fl:
        rr = [r for r in sp.Poly(g, s).nroots(n=30) if abs(sp.im(r)) < 1e-25 and sp.re(r) > 0]
        if rr: say('     positive roots of a factor of degree %d:' % sp.degree(g, s), [sp.N(r, 12) for r in rr])
        for r in rr:
            rv = float(sp.re(r))
            roots = np.roots([float(x) for x in sp.Poly(P6.subs(s, rv), lam).all_coeffs()])
            X0 = max(roots.real[abs(roots.imag) < 1e-9])
            others = [u for u in roots if abs(u - X0) > 1e-9]
            say('       at sigma = %.10g: X0 = %.8f, max Re of the other roots = %.8f' % (rv, X0, max(u.real for u in others)))
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'mirror_plane.txt'), 'w') as fh:
    fh.write('\n'.join(out) + '\n')
