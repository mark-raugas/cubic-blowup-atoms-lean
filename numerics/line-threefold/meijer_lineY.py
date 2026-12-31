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
"""The satellite pair of Bl_l Y at s = 0 as a Meijer G-function (mpmath, high precision).

Remove the factor s^{-H} from I and put s = 0: I0(w) = w^{-x-H} sum_a w^a c_{a,0}, and
Z0_z(gamma) = (2 pi)^{3/2} int_B L . I0 . Gamma_hat(Bl_l Y) . gamma, Gamma_hat = Gamma(1+x)^3 Gamma(1+H)^2 Gamma(1+E) / Gamma(1+L).
For F = Phi_{-1}(O(b)) = j_*(p^*O_l(b) (x) O(E)|_E), Ch F = e^{2 pi i b H}(e^{2 pi i E} - 1), the claim is
    Z0_z(Ch F) = (2 pi)^{3/2} 2 pi i int_l Gamma(1+h)^2 e^{pi i h} e^{2 pi i b h} w^{-h} G^{3,0}_{2,3}(x | 1-h, 2h ; 0, 0, 0),
log x = log w + pi i, h = c1(O_l(1)) (int_l = coefficient of h).  On the ray arg z = pi, x = 1/|z|.
Checks: the two sides agree at generic complex w and on the ray; on the ray |Z0(Ch F)| e^{x} grows at most like a
power of x, while the classes outside the satellite plane (O, O(H), pi^*O(-1)) do not decay.
Writes output/meijer_lineY.txt.  Run: python -I meijer_lineY.py (about a minute)."""
import os
import sys
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringY import BAS, IDX, N, MT

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []
mp.mp.dps = 80


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


def mul(u, v):
    w_ = [mp.mpc(0)] * N
    for i in range(N):
        if u[i] == 0:
            continue
        for j in range(N):
            if v[j] == 0:
                continue
            for k, cf in MT[(i, j)]:
                w_[k] += cf * u[i] * v[j]
    return w_


def const(c):
    v = [mp.mpc(0)] * N
    v[0] = mp.mpc(c)
    return v


def lin(cx, cE, c0=0):
    v = const(c0)
    v[IDX[(1, 0)]] += cx
    v[IDX[(0, 1)]] += cE
    return v


def add(*us):
    return [sum(c) for c in zip(*us)]


def scal(c, u):
    return [c * a for a in u]


def fun(coeffs, D):
    """sum_k coeffs[k] D^k for nilpotent D (D^5 = 0)."""
    out = const(0)
    p = const(1)
    for k in range(5):
        out = add(out, scal(coeffs[k], p))
        p = mul(p, D)
    return out


def taylor(f):
    return mp.taylor(f, 0, 4)


X, E_, H, L = lin(1, 0), lin(0, 1), lin(1, 1), lin(3, 2)
tg = taylor(lambda e: mp.gamma(1 + e))
tgi = taylor(lambda e: 1 / mp.gamma(1 + e))
GH = mul(mul(mul(fun(tg, X), mul(fun(tg, X), fun(tg, X))), mul(fun(tg, H), fun(tg, H))), mul(fun(tg, E_), fun(tgi, L)))


def inv(u):
    c = u[0]
    n = scal(1 / c, add(u, const(-c)))
    out = const(1)
    p = const(1)
    for _ in range(5):
        p = mul(p, scal(-1, n))
        out = add(out, p)
    return scal(1 / c, out)


AMAX = 260
CA = [const(1)]
for a in range(1, AMAX + 1):
    xa = add(X, const(-a))
    CA.append(mul(CA[-1], mul(mul(add(L, const(-a)), add(E_, const(a - 1))), inv(mul(xa, mul(xa, xa))))))


def Z0(gamma, logw):
    w = mp.exp(logw)
    S = const(0)
    wa = mp.mpc(1)
    for a in range(AMAX + 1):
        S = add(S, scal(wa, CA[a]))
        wa *= w
    pre = fun(taylor(lambda e: mp.exp(-e * logw)), H)
    pre = mul(pre, fun(taylor(lambda e: mp.exp(-e * logw)), X))
    v = mul(mul(mul(L, pre), mul(S, GH)), gamma)
    return (2 * mp.pi) ** 1.5 * v[IDX[(2, 2)]]


def ch_lb(b, e):
    return fun(taylor(lambda t: mp.exp(2j * mp.pi * t)), lin(b, b + e))   # O(bH + eE): b x + (b + e) E


def ch_phi(b):
    return add(ch_lb(b, 1), scal(-1, ch_lb(b, 0)))


def rhs(b, logw):
    logx = logw + 1j * mp.pi
    x = mp.exp(logx)

    def F(h):
        G = mp.meijerg([[], [1 - h, 2 * h]], [[0, 0, 0], []], x)
        return mp.gamma(1 + h) ** 2 * mp.exp(1j * mp.pi * h * (1 + 2 * b) - h * logw) * G
    return (2 * mp.pi) ** 1.5 * 2j * mp.pi * mp.diff(F, 0)


say('1. Z0(Ch Phi_{-1}(O(b))) against the Meijer formula (relative difference):')
for logw in (mp.mpc(0.3, -0.7), mp.mpc(-0.5, -2.0), mp.mpc(1.2, -2.5)):   # Im log x = Im log w + pi in (-pi, pi), the principal branch of mpmath
    for b in (0, -1, 1):
        l_, r_ = Z0(ch_phi(b), logw), rhs(b, logw)
        say('   log w = %s, b = %2d: |lhs - rhs| / |rhs| = %s' % (mp.nstr(logw, 3), b, mp.nstr(abs(l_ - r_) / abs(r_), 3)))
say('2. on the ray arg z = pi (log w = -log|z| - i pi, x = 1/|z|):')
for xx in (4, 8, 12, 16, 20, 24):
    logw = mp.mpc(mp.log(xx), -mp.pi)
    vals = []
    for b in (0, -1):
        l_, r_ = Z0(ch_phi(b), logw), rhs(b, logw)
        vals.append('b = %2d: |Z0| e^x = %s (rel. diff. to Meijer %s)' % (b, mp.nstr(abs(l_) * mp.exp(xx), 6), mp.nstr(abs(l_ - r_) / abs(r_), 3)))
    other = [mp.nstr(abs(Z0(g, logw)), 6) for g in (const(1), ch_lb(1, 0), ch_lb(-1, 0))]
    say('   x = %2d: %s; %s; |Z0| of O, O(H), O(-H): %s' % (xx, vals[0], vals[1], other))
with open(os.path.join(OUT, 'meijer_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
