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
"""The Gamma line of Bl_l Y: the critical-point analysis of the mirror potential, exact (sympy).

Mirror (Iritani's nef-partition mirror, fan of B = Bl_l P^4 with rays b0 = -(e1+..+e4), b_i = e_i, b_E = e1+e2+e3,
partition I1 = {0, 4, 1} (sum = L), I0 = {2, 3, E} (sum = 2x + E = c1)): at q = 1,
    W1 = s/(t1 t2 t3 t4) + t4 + t1,   W0 = t2 + t3 + t1 t2 t3,   Z_R = {t in R_{>0}^4 : W1 = 1}.
 1. the Lagrange equations of W0 on Z_R (logarithmic coordinates) have, for each s > 0, exactly one solution,
    parametrised by t1 in (0, 1/3): t2 = t3 = (1 - 3 t1)/(2 t1^2), t4 = (1 - t1)/2, s = s(t1) with s' < 0 and
    s: (0, 1/3) -> (0, oo) bijective; the critical value T(t1) = W0 satisfies P_{s(t1)}(T(t1)) = 0 identically;
 2. W0 is proper on Z_R, so the critical point is the global minimum, and it is the positive root xi_0(s);
 3. the bordered Hessian determinant in logarithmic coordinates, factored, has constant sign on (0, 1/3): the
    minimum is nondegenerate;
 4. a numerical value at s = 1.
Writes output/mirror_lineY.txt.  Run: python -I mirror_lineY.py (seconds)."""
import os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


s, lam, mu = sp.symbols('s lam mu')
t1, t2, t3, t4 = sp.symbols('t1:5', positive=True)
u = sp.symbols('u1:5')
PY = (lam**4 + (2 - 12 * s) * lam**3 + (48 * s**2 - 142 * s + 1) * lam**2 - 2 * s * (32 * s**2 + 164 * s + 117) * lam
      - 27 * s * (s + 4))
W1 = s / (t1 * t2 * t3 * t4) + t4 + t1
W0 = t2 + t3 + t1 * t2 * t3
T = [t1, t2, t3, t4]
g0 = [sp.expand(ti * sp.diff(W0, ti)) for ti in T]
g1 = [sp.expand(ti * sp.diff(W1, ti)) for ti in T]
say('1. Lagrange equations t_i dW0/dt_i = mu t_i dW1/dt_i:')
for i in range(4):
    say('   ', g0[i], '=', 'mu*(', g1[i], ')')
a = (1 - 3 * t1) / (2 * t1**2)
p = (1 - t1) / 2
sub = {t2: a, t3: a, t4: p}
sval = sp.factor(sp.simplify((t1 * a * a * p * p)))
muv = sp.simplify(-(a + t1 * a * a) / p)
ok = all(sp.simplify((g0[i] - muv * g1[i]).subs(sub).subs(s, sval)) == 0 for i in range(4))
ok2 = sp.simplify(W1.subs(sub).subs(s, sval) - 1) == 0
say('   solution t2 = t3 = (1 - 3 t1)/(2 t1^2), t4 = (1 - t1)/2, mu =', sp.factor(muv), ', s(t1) =', sval, ':', ok and ok2)
say('   derivation: t4 dW1/dt4 = 0 forces t4 = s/P (mu != 0, as the left side of the t2-equation is > 0); the t2, t3',
    'equations give t2 = t3; then t1 equation gives s/P = t1 + t1^2 t2, and W1 = 1 gives 3 t1 + 2 t1^2 t2 = 1.')
ds = sp.factor(sp.diff(sval, t1))
say('   ds/dt1 =', ds, '(< 0 on (0, 1/3)); s -> oo as t1 -> 0, s -> 0 as t1 -> 1/3')
Tv = sp.factor(sp.simplify(W0.subs(sub)))
say('   critical value T(t1) = W0 =', Tv)
say('   P_{s(t1)}(T(t1)) =', sp.simplify(PY.subs({s: sval, lam: Tv})))
say('   T(t1) > 0 on (0, 1/3): it is a positive root of P_s, i.e. xi_0(s) (the only positive root, P_s(0) < 0 and',
    'one sign change argument: P has exactly one positive real root for s > 0, see spectrum_lineY.txt)')
# 3. bordered Hessian in log coordinates
v = sp.symbols('v1:5')
ex = {t1: sp.exp(v[0]), t2: sp.exp(v[1]), t3: sp.exp(v[2]), t4: sp.exp(v[3])}
W0v = W0.subs(ex)
W1v = W1.subs(ex)
Lag = W0v - sp.Symbol('m') * W1v
Hm = sp.Matrix(4, 4, lambda i, j: sp.diff(Lag, v[i], v[j]))
gW1 = sp.Matrix([sp.diff(W1v, vi) for vi in v])
Bord = sp.zeros(5, 5)
Bord[0, 1:] = gW1.T
Bord[1:, 0] = gW1
Bord[1:, 1:] = Hm
back = {sp.exp(v[0]): t1, sp.exp(v[1]): t2, sp.exp(v[2]): t3, sp.exp(v[3]): t4}
Bt = Bord.subs({v[0]: sp.log(t1), v[1]: sp.log(t2), v[2]: sp.log(t3), v[3]: sp.log(t4)}).applyfunc(sp.simplify)
Bt = Bt.subs(sp.Symbol('m'), muv).subs(sub).subs(s, sval).applyfunc(sp.simplify)
dB = sp.factor(sp.simplify(Bt.det()))
say('3. bordered Hessian determinant at the critical point =', dB)
num, den = sp.fraction(sp.together(dB))
say('   numerator factors:', sp.factor_list(num), '; real roots of the numerator factors in (0, 1/3):',
    [r_ for f_, m_ in sp.factor_list(num)[1] for r_ in sp.Poly(f_, t1).real_roots() if 0 < r_ < sp.Rational(1, 3)] if sp.Poly(num, t1).degree() > 0 else [])
for tv in (sp.Rational(1, 100), sp.Rational(1, 10), sp.Rational(1, 4), sp.Rational(33, 100)):
    say('   t1 = %s: s = %s, det = %s' % (tv, sp.N(sval.subs(t1, tv), 8), sp.N(dB.subs(t1, tv), 8)))
say('   for one constraint the bordered determinant is -|grad W1|^2 det(Hess on ker dW1); a negative value with the',
    'global-minimum property gives a positive definite Hessian (3 x 3): nondegenerate minimum.')
# 4. s = 1
tc = [r_ for r_ in sp.Poly(sp.numer(sp.together(sval - 1)), t1).nroots(n=20) if r_.is_real and 0 < r_ < sp.Rational(1, 3)]
say('4. s = 1: t1 =', tc, ', T =', [sp.N(Tv.subs(t1, r_), 15) for r_ in tc], ', det =', [sp.N(dB.subs(t1, r_), 8) for r_ in tc])
with open(os.path.join(OUT, 'mirror_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
