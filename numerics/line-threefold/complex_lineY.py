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
"""Bl_l Y at complex parameters: the exceptional set and the point s = -3/4, exact (SymPy; NumPy for step 5).

 1. Sigma = zeros of s (s+4)(4s+3)(128s-1)(27s^2+92s-3); disc_lambda P_s and P_s(0); the points at which two
    eigenvalues of c1* + 2s on H_amb coincide are the zeros of s P_s(0) disc_lambda P_s, and 4s+3 divides neither.
 2. The rank-6 quotient M6 of the ambient D-module (the construction of gkz_lineY.py, steps 2-3), on the Euler
    line at s = -3/4: cyclic determinant of [1], Newton points of the annihilator, slope-1 edge polynomial,
    next-order exponent nu with its resultant, slope-0 indicial polynomial; the same at a generic s = 1/7 for
    comparison, and at s = -3/4 for other cyclic vectors.
 3. Batyrev ring L.R_s: ranks of C = c1* + 2s and C^2 at s = -3/4 and at generic s; rank of C + 27/32 at
    s = 1/128; the restriction of C to its generalised 0-eigenspace near s = -3/4, a nilpotent 2 x 2 matrix with
    a simple zero at s = -3/4.
 4. The crossing disc |s - 1/128| <= 1/500: no root of P_s on the imaginary axis (an exact bound and Sturm).
 5. Numerical, not used in the proofs: heights reached by the order conditions of Section 12 along vertical
    segments rho0 + iy from real window points, at the mid-window ray, continuing the roots (NumPy).
Writes output/complex_lineY.txt.  Run: python -I complex_lineY.py (under a minute)."""
import cmath
import math
import os
import itertools
import sympy as sp
from sympy.polys.matrices import DomainMatrix
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


s, lam, w, a, c, nu, t = sp.symbols('s lam w a c nu t')
PY = (lam**4 + (2 - 12 * s) * lam**3 + (48 * s**2 - 142 * s + 1) * lam**2
      - 2 * s * (32 * s**2 + 164 * s + 117) * lam - 27 * s * (s + 4))

# ---------- 1. Sigma and the collision points ------------------------------------------------------------
disc = sp.factor(sp.discriminant(PY, lam))
P0 = sp.factor(PY.subs(lam, 0))
say('1. disc_lambda P_s =', disc, '; P_s(0) =', P0)
say('   4s+3 divides disc:', sp.rem(sp.Poly(sp.expand(disc), s), sp.Poly(4 * s + 3, s)).is_zero,
    '; divides P_s(0):', sp.rem(sp.Poly(sp.expand(P0), s), sp.Poly(4 * s + 3, s)).is_zero)
say('   roots of 27s^2+92s-3:', sp.solve(27 * s**2 + 92 * s - 3, s),
    '=', [sp.N(r_, 12) for r_ in sp.solve(27 * s**2 + 92 * s - 3, s)])

# ---------- 2. M6 (as in gkz_lineY.py, steps 2-3) ----------------------------------------------------------
Q1, Q2, T1, T2 = sp.symbols('Q1 Q2 T1 T2')
R1 = (T1 + 2 * T2 + 1) * (T2 - T1)
R2 = (T1 + 2 * T2 + 1) * (T1 + 2 * T2 + 2)
n1e = 3 * T1**2 - 6 * T1 * T2 + 4 * T2**2 - 3 * Q1 * (T1 - T2) + 8 * Q2 * (T1 + 2 * T2 + 1)
STD = [(i, j) for j in range(3) for i in range(3)]
SI = {m: i for i, m in enumerate(STD)}


def T_to_op(expr):
    P = sp.Poly(sp.expand(expr), T1, T2)
    return {m: sp.expand(cf.as_expr()) for m, cf in P.terms()}


def left_mul_mono(i0, j0, op):
    out = {}
    for (ci, dj), coef in op.items():
        for (i, j), q in sp.Poly(coef, Q1, Q2).terms():
            e = sp.expand(q * Q1**i * Q2**j * (T1 + i)**i0 * (T2 + j)**j0 * T1**ci * T2**dj)
            for m, cc in T_to_op(e).items():
                out[m] = sp.expand(out.get(m, 0) + cc)
    return {m: cf for m, cf in out.items() if cf != 0}


red3a = T_to_op(-Q1 * R1)
red3b = T_to_op(T1 * T2**2 - Q2 * R2)


def nf(op):
    op = {m: sp.expand(cf) for m, cf in op.items() if sp.expand(cf) != 0}
    while True:
        big = [m for m in op if m[0] >= 3 or m[1] >= 3]
        if not big:
            return op
        m = max(big, key=lambda m: (m[0] + m[1], m[1]))
        cf = op.pop(m)
        i0, j0 = m
        rep = left_mul_mono(i0, j0 - 3, red3b) if j0 >= 3 else left_mul_mono(i0 - 3, j0, red3a)
        for mm, cc in rep.items():
            op[mm] = sp.expand(op.get(mm, 0) + cf * cc)
        op = {mm: cc for mm, cc in op.items() if cc != 0}


def tovec(op):
    v = [sp.Integer(0)] * 9
    for m, cf in op.items():
        v[SI[m]] += cf
    return sp.Matrix(v)


A1 = sp.zeros(9, 9)
A2 = sp.zeros(9, 9)
for (i, j) in STD:
    A1[:, SI[(i, j)]] = tovec(nf({(i + 1, j): sp.Integer(1)}))
    A2[:, SI[(i, j)]] = tovec(nf({(i, j + 1): sp.Integer(1)}))


def th1(v):
    return (v.applyfunc(lambda e: Q1 * sp.diff(e, Q1)) + A1 * v).applyfunc(sp.expand)


n1 = tovec(nf(T_to_op(n1e)))
n2 = th1(n1)
n3 = th1(n2)
for cand in itertools.combinations(STD, 6):
    Bq = sp.Matrix.hstack(*[sp.eye(9)[:, SI[m]] for m in cand], n1, n2, n3)
    dB = sp.factor(Bq.det())
    if dB != 0 and dB.is_number:
        comp = list(cand)
        break
assert comp[0] == (0, 0)
Binv = Bq.inv().applyfunc(sp.cancel)
cols6 = [SI[m] for m in comp]
B1 = (Binv[:6, :] * A1)[:, cols6].applyfunc(sp.expand)
B2 = (Binv[:6, :] * A2)[:, cols6].applyfunc(sp.expand)
Bw = (B1 + B2).subs({Q1: w, Q2: s * w}).applyfunc(sp.expand)
say('2. M6: complement monomials', comp, ', determinant', dB)


def annihilator(sv, v0):
    B = Bw.subs(s, sv).applyfunc(sp.expand)
    vs = [v0]
    for k in range(6):
        v = vs[-1]
        vs.append((v.applyfunc(lambda e: w * sp.diff(e, w)) + B * v).applyfunc(sp.expand))
    K = sp.QQ[w]
    F = K.get_field()
    W = DomainMatrix([[F.from_sympy(vs[k][i]) for k in range(6)] for i in range(6)], (6, 6), F)
    detW = sp.factor(F.to_sympy(W.det()))
    b = DomainMatrix([[F.from_sympy(vs[6][i])] for i in range(6)], (6, 1), F)
    sol = W.lu_solve(b)
    cs = [F.to_sympy(sol[i, 0].element) for i in range(6)]
    den = sp.lcm([sp.denom(sp.together(e)) for e in cs])
    p = {6: sp.expand(den)}
    for k in range(6):
        p[k] = sp.expand(sp.cancel(-cs[k] * den))
    g = sp.gcd_list([p[k] for k in p])
    p = {k: sp.expand(sp.cancel(p[k] / g)) for k in p}
    return detW, p


def report(sv, v0, name, nextorder=False):
    detW, p = annihilator(sv, v0)
    deg = {k: sp.degree(p[k], w) for k in p}
    lead = {k: sp.Poly(p[k], w).LC() for k in p}
    D0 = max(deg.values())
    top1 = max(k + deg[k] for k in range(7))
    e0 = [k for k in range(7) if deg[k] == D0]
    e1 = [k for k in range(7) if k + deg[k] == top1]
    Psv = PY.subs(s, sv)
    say('   s =', sv, ', cyclic vector', name, ': det =', detW)
    say('     Newton points', [(k, deg[k]) for k in range(7)])
    say('     slope-1 edge / c^2 P(-c) =', sp.factor(sp.cancel(sum(lead[k] * c**k for k in e1) / (c**2 * Psv.subs(lam, -c)))))
    say('     slope-0 indicial polynomial:', sp.factor(sum(lead[k] * (-a)**k for k in e0)))
    if nextorder:
        gg = sp.Integer(1)
        acc = 0
        for k in range(7):
            acc += p[k] * gg
            gg = sp.expand((c * w + nu) * gg + w * sp.diff(gg, w))
        Pw = sp.Poly(sp.expand(acc), w)
        PYm = sp.expand(Psv.subs(lam, -c))
        rem = sp.factor(sp.rem(sp.Poly(sp.expand(Pw.coeff_monomial(w**(top1 - 1))), c), sp.Poly(PYm, c)).as_expr())
        say('     next order mod P(-c):', rem)
        for f_, m_ in sp.factor_list(rem)[1]:
            if f_.has(c) and not f_.has(nu):
                say('     Res_c(P(-c), ', f_, ') =', sp.resultant(sp.Poly(PYm, c), sp.Poly(f_, c)))
        say('     16 P =', sp.expand(16 * Psv), '; disc =', sp.discriminant(Psv, lam), '; P(0) =', Psv.subs(lam, 0))


e6 = sp.eye(6)
s1 = sp.Rational(-3, 4)
report(s1, e6[:, 0], '[1]', nextorder=True)
report(sp.Rational(1, 7), e6[:, 0], '[1]')
report(s1, e6[:, 0] + e6[:, 1], '[1] + [T1]')
report(s1, e6[:, 0] + w * e6[:, 3], '[1] + w [T2]')

# ---------- 3. Batyrev ring: ranks and the nilpotent part near s = -3/4 ----------------------------------------
x, E = sp.symbols('x E')
L = 3 * x + 2 * E
Gb = sp.groebner([x**3 - E * L, (x + E)**2 * E - s * L**2], E, x, order='grevlex')
mons = sorted({mm for i in range(5) for j in range(5) for mm in sp.Poly(Gb.reduce(x**i * E**j)[1], x, E).monoms()})


def vec(f):
    r_ = sp.Poly(Gb.reduce(sp.expand(f))[1], x, E)
    return [r_.coeff_monomial(x**i * E**j) for (i, j) in mons]


basisL = sp.Matrix([vec(L * x**i * E**j) for (i, j) in mons]).T.columnspace()
Bm = sp.Matrix.hstack(*basisL)
Cm = sp.Matrix.hstack(*[sp.Matrix(vec((2 * x + E) * sum(bv[i] * x**mons[i][0] * E**mons[i][1]
                                                        for i in range(len(mons))))) for bv in basisL])
Mc = (Bm.pinv() * Cm).applyfunc(sp.cancel)
say('3. L.R_s: dim', Mc.shape[0], ', char. polynomial of C = 2x + E:', sp.factor(Mc.charpoly(lam).as_expr()))
for sv in [s1, sp.Rational(1, 7), sp.Rational(-1, 2), sp.Rational(-7, 8)]:
    M = Mc.subs(s, sv)
    say('   s =', sv, ': rank C =', M.rank(), ', rank C^2 =', (M * M).rank())
M = Mc.subs(s, sp.Rational(1, 128))
say('   s = 1/128: rank(C + 27/32) =', (M + sp.Rational(27, 32) * sp.eye(6)).rank())
Ms = Mc.subs(s, s1 + t).applyfunc(sp.cancel)
K2 = (Ms * Ms).nullspace()
Bk = sp.Matrix.hstack(*K2).applyfunc(sp.cancel)
Nk = (Bk.pinv() * Ms * Bk).applyfunc(sp.factor)
say('   t = s + 3/4: dim ker C^2 over Q(t) =', len(K2), '; C on ker C^2 =', Nk)
Nhat = (Nk / t).applyfunc(sp.cancel)
say('   C / t on ker C^2 at t = 0:', Nhat.subs(t, 0), '; its square:', (Nhat.subs(t, 0))**2,
    '; trace and determinant of C on ker C^2:', sp.factor(Nk.trace()), sp.factor(Nk.det()))

# ---------- 4. the crossing disc ------------------------------------------------------------------------------
d, y = sp.symbols('d y', real=True)
s0 = sp.Rational(1, 128)
r0 = sp.Rational(1, 500)
P0t = sp.expand(PY.subs(s, s0).subs(lam, sp.I * y))
mod2 = sp.expand(sp.re(P0t)**2 + sp.im(P0t)**2).subs(y, t)
Pd = sp.Poly(sp.expand(PY.subs(s, s0 + d) - PY.subs(s, s0)), d, lam)
bound = sum(abs(cf) * r0**j * t**k for (j, k), cf in Pd.terms())
G = sp.Poly(sp.expand(mod2 - bound**2), t)
say('4. |s - 1/128| <= 1/500, s = 1/128 + d, lambda = i y, t = |y|:')
say('   bound on |P_s(iy) - P_{1/128}(iy)|:', sp.expand(bound))
say('   G(t) = |P_{1/128}(it)|^2 - bound^2: degree', G.degree(), ', leading coefficient', G.LC(), ', G(0) =', G.eval(0))
say('   real roots of G (Sturm):', G.count_roots())
say('   zeros of disc_lambda P_s in the disc: s = 1/128 only:',
    [z for z in [0, s0] + sp.solve(27 * s**2 + 92 * s - 3, s) if abs(sp.N(z - s0)) <= r0])

# ---------- 5. heights of the chamber of the real windows (numerical) ----------------------------------------


def nroots(sv):
    return np.roots([1, 2 - 12 * sv, 48 * sv**2 - 142 * sv + 1, -2 * sv * (32 * sv**2 + 164 * sv + 117),
                     -27 * sv * (sv + 4)])


def track(prev, sv):
    r_ = nroots(sv)
    out, used = [], set()
    for p_ in prev:
        j = min((k for k in range(4) if k not in used), key=lambda k: abs(r_[k] - p_))
        used.add(j)
        out.append(r_[j])
    return out


def ordered(rho0):
    r_ = nroots(rho0)
    re_ = sorted([z for z in r_ if abs(z.imag) < 1e-12], key=lambda z: z.real)
    if len(re_) == 4:
        return [complex(z) for z in re_], 3          # eta_-, eta_+, xi_1, xi_0 (I) or eta_-, xi_1, eta_+, xi_0 (II)
    zp = [z for z in r_ if z.imag > 1e-12][0]
    zm = [z for z in r_ if z.imag < -1e-12][0]
    return [zp, re_[0], re_[1], zm], 2               # zeta_+, eta_+ | xi_0, zeta_-


def theta1(rho0):
    us = list(nroots(rho0)) + [0j]
    dirs = [math.atan2((u - v).imag, (u - v).real) % math.pi for u in us for v in us if u != v]
    return min(d_ for d_ in dirs if d_ > 1e-12)


def conditions(us, p_, th):
    e = cmath.exp(-1j * th)
    m = len(us)
    for j in range(m - 1):
        if j != p_ - 1 and not ((us[j] - us[j + 1]) * e).imag > 0:
            return False
    if not (us[p_ - 1] * e).imag > 0:
        return False
    return not (p_ < m and not (us[p_] * e).imag < 0)


def height(rho0, sign, n=20000):
    us, p_ = ordered(rho0)
    th = math.pi / 2 if p_ == 3 else theta1(rho0) / 2
    ymax = rho0 / 2
    for i in range(1, n + 1):
        y_ = sign * i * ymax / n
        us = track(us, rho0 + 1j * y_)
        if not conditions(us, p_, th):
            return abs(y_)
    return None


say('5. heights |y| at which the order conditions of Section 12 first fail along rho0 + iy (None: holds up to rho0/2), numerically')
for rho0 in [0.005, 0.01, 0.02, 0.03, 0.031, 0.034, 0.05, 0.1, 0.5, 1.0, 4.0, 10.0]:
    hs = [height(rho0, sg) for sg in (1, -1)]
    say('   rho0 =', rho0, ': above', *['None' if h_ is None else '%.6g' % h_ for h_ in hs[:1]],
        ', below', *['None' if h_ is None else '%.6g' % h_ for h_ in hs[1:]])

with open(os.path.join(OUT, 'complex_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
