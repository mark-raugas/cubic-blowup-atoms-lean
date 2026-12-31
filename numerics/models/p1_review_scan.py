# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
p1_review_scan.py -- non-rigorous scans (python-flint), an independent check
(point values at 128 bits; each arg increment is asserted to have radius < 1e-9, which
catches the cancellation that 53 bits suffers for tau > 15):

  (a) the remark after prop:eps-range: "for |eps| <= 1, |g_B| between the walls stays
      below 0.2 on the rays tested" -- scanned over a grid of rays psi = -theta;
  (b) the remainder R of arXiv:2608.12191v4, Proposition A.7 (two clocks), against delta = |eps|/(4 pi s_0), for all
      tau up to 40, including rays near the hidden resonance and near psi -> 0;
  (c) eq:t1 at fixed theta close to -pi/2: the relative error of t_1 against
      pi/(2 m eps |cos theta|) is not small uniformly in theta.

g on a ray is the continuous argument of rho, accumulated over a fine tau grid.
Usage:  python -I p1_review_scan.py
"""
import math

from flint import acb, arb, ctx

ctx.prec = 128
I = acb(0, 1)
PI = math.pi


def rho(w):
    return 1 + arb.pi() * I * w.bessel_i(0) / w.bessel_k(0)


def arg_step(psi, t, tprev):
    """Arg(rho(t e^{i psi}) / rho(tprev e^{i psi})), raising the precision until the
    enclosure has radius < 1e-9."""
    for prec in (128, 256, 512, 1024):
        ctx.prec = prec
        e = acb(arb(psi).cos(), arb(psi).sin())
        r = rho(acb(t) * e)
        r0 = rho(acb(tprev) * e) if tprev > 0 else acb(1)
        d = (r / r0).arg()
        if float(d.rad()) < 1e-9:
            ctx.prec = 128
            return float(d.mid())
    raise RuntimeError((psi, t))


def gap_curve(psi, taus):
    g, tprev, out = 0.0, 0.0, []
    for t in taus:
        g += arg_step(psi, t, tprev) / PI
        tprev = t
        out.append(g)
    return out


def grid(T, n):
    small = [1e-6 * (1.02 ** k) for k in range(int(math.log(1e6) / math.log(1.02)) + 1)]
    return small + [1.0 + (T - 1.0) * k / n for k in range(1, n + 1)]


def walls(taus, g):
    for i in range(1, len(g)):
        if g[i - 1] < 1 <= g[i]:
            return taus[i - 1] + (1 - g[i - 1]) * (taus[i] - taus[i - 1]) / (g[i] - g[i - 1])
    return None


taus = grid(40.0, 8000)
print('(a) max |g_B| on [t0min, t0max], |eps| <= 1')
worst, worst_ratio = 0.0, 0.0
for psi in [0.15, 0.3, 0.5, 0.8, 1.0, 1.2, 1.4, 1.5, PI / 2, 1.7, 2.0, 2.5]:
    for eps in [-1.0, -0.5, -0.2, 0.2, 0.5, 1.0]:
        p1, p2 = psi + eps / 2, psi
        if not (0 < p1 < PI):
            continue
        g1, g2 = gap_curve(p1, taus), gap_curve(p2, taus)
        w1, w2 = walls(taus, g1), walls(taus, g2)
        lo, hi = min(w1, w2), max(w1, w2)
        m = max((abs(a - b) for t, a, b in zip(taus, g1, g2) if lo <= t <= hi), default=0.0)
        s0 = min(math.sin(p1), math.sin(p2))
        worst, worst_ratio = max(worst, m), max(worst_ratio, m * s0 / abs(eps))
        if m > 0.1:
            print(f'   psi={psi:.3f} eps={eps:+.2f}  s0={s0:.3f}  max|g_B| between walls = {m:.4f}'
                  f'  (x s0/|eps| = {m * s0 / abs(eps):.4f})')
print(f'   worst over the grid: {worst:.4f};  worst max|g_B| s0/|eps| = {worst_ratio:.4f}')
print(f'   heuristic sharp constant: |g_B| <= (1+eta_max)|eps|/(4 s0) between the walls,')
print(f'   i.e. range |eps| < 4 s0/(1+eta_max) = {4 / 1.1377375297:.3f} s0')

print('(b) |R|/delta over tau in (0, 40]')
for psi, eps in [(0.15, 0.1), (0.3, 0.25), (1.0, 0.5), (PI / 2 - 0.05, 0.2), (PI / 2, -0.8),
                 (2.5, 0.3)]:
    p1, p2 = psi + eps / 2, psi
    g1, g2 = gap_curve(p1, taus), gap_curve(p2, taus)
    s0 = min(math.sin(p1), math.sin(p2))
    delta = abs(eps) / (4 * PI * s0)
    R = max(abs((a - b) - (2 / PI) * t * (math.sin(p1) - math.sin(p2)))
            for t, a, b in zip(taus, g1, g2))
    print(f'   psi={psi:.4f} eps={eps:+.2f}  max|R| = {R:.3e}  delta = {delta:.3e}  ratio = {R / delta:.3f}')

print('(c) t_1 * 2 m eps |cos theta| / pi at fixed theta, eps = 0.05 (m = 1): should be 1 + O(eps)')
eps = 0.05
for th in [-0.3 * PI, -0.45 * PI, -0.49 * PI, -0.495 * PI, -PI / 2 + eps / 4 + 1e-3]:
    psi = -th
    p1 = psi + eps / 2
    sf = (4 / PI) * abs(math.sin(p1) - math.sin(psi))
    ratio = (1 / sf) * 2 * eps * abs(math.cos(th)) / PI
    print(f'   theta = {th / PI:+.4f} pi   (1/s_f) / (pi/(2 eps|cos theta|)) = {ratio:.4f}')
