# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
p1_cert.py -- certified (ball arithmetic, python-flint arb/acb) constants for the
P^1 and P^1 x P^1 models (arXiv:2608.12191v4, Sections 4 and 6; the supplement, §S.8.6 (app:P1-angle)).

Every printed enclosure is rigorous given the analytic statements of the supplement
that it quotes:

  (1) tau_0(pi/2) = y_{0,1}, the first zero of Y_0 (prop:imag-axis).  We certify a
      sign change of Y_0 on a short interval with J_0 > 0 there; by prop:imag-axis the
      sign of Im rho on the imaginary axis is -sign(Y_0), and g < 2 there.
  (2) eta_max = 4 y_{0,1}/pi - 1 (prop:P1-eta).
  (3) tau_0''(pi/2) = 2 y^2 J_1(y)/J_0(y) at y = y_{0,1} (thm:tau0-angle), and the
      coefficient c_2 = tau_0''(pi/2)/8 of the wall separation at cos(theta) = 0.
  (4) tau_0(psi) for psi = 0.3 pi, pi/10 by bisection on the sign of Im rho, valid
      because 0 < g < 2 on the bracket (g < (2/pi) tau sin psi + 1/2 by lem:G-bounds);
      then tau_0'(psi) = tau_0 Im F / Re F (thm:tau0-angle) on the ball, the coefficient
      tau_0'(0.3 pi)/2 of the separation, and eta(pi/10), s t_0(pi/10).
  (5) g - s t at tau = 39, psi = pi/2: g - (2/pi) tau sin psi = 1/2 + (1/pi) Arg S,
      S = -i rho e^{-2w}, valid once |S - 1| < 1 (certified at the point only; the
      branch along the ray is certified independently in p1_review.py, part (Z),
      with the same value).

Usage:  python -I p1_cert.py [--prec 160]
"""
import argparse

from flint import acb, arb, ctx

ap = argparse.ArgumentParser()
ap.add_argument('--prec', type=int, default=160)
args = ap.parse_args()
ctx.prec = args.prec

PI = arb.pi()
I = acb(0, 1)


def K0(w):
    return acb(w).bessel_k(0)


def I0(w):
    return acb(w).bessel_i(0)


def F(w):
    k = K0(w)
    return 1 / (k * (k + PI * I * I0(w)))


def rho(w):
    return 1 + PI * I * I0(w) / K0(w)


def ray(psi, tau):
    return acb(tau) * (I * psi).exp()


def show(name, x):
    print(f'{name:38s} {x.str(20, radius=True)}')


# ---- (1) tau_0(pi/2) = y_{0,1} --------------------------------------------------
def Y0(x):
    return arb(x).bessel_y(0)


def J0(x):
    return arb(x).bessel_j(0)


def J1(x):
    return arb(x).bessel_j(1)


a, b = arb('0.893576966279166'), arb('0.893576966279168')
for _ in range(40):                     # bisection on the certified sign of Y_0
    m = (a + b) / 2
    m = arb(m.mid())
    y = Y0(m)
    if y < 0:
        a = m
    elif y > 0:
        b = m
    else:
        break
assert Y0(a) < 0 and Y0(b) > 0
yb = arb.union(a, b)
assert J0(yb) > 0
show('y_{0,1} = tau_0(pi/2)', yb)
# cross-check on the original definition: Im rho(i a) > 0 > Im rho(i b)
assert rho(I * a).imag > 0 and rho(I * b).imag < 0
show('|rho(i y)| - 1 at y_{0,1} (should be 0)', abs(rho(I * yb)) - 1)

# ---- (2) eta_max ------------------------------------------------------------------
eta_max = 4 * yb / PI - 1
show('eta(pi/2) = 4 y_{0,1}/pi - 1', eta_max)
show('s t_0 at psi = pi/2: (1+eta)/2', (1 + eta_max) / 2)
assert eta_max < arb('0.13774') and eta_max > arb('0.13773')

# ---- (3) tau_0''(pi/2) and c_2 ----------------------------------------------------
t2 = 2 * yb ** 2 * J1(yb) / J0(yb)
show("tau_0''(pi/2) = 2y^2 J_1/J_0", t2)
show("c_2 = tau_0''(pi/2)/8", t2 / 8)
# cross-check against the general formula d/dy log F(iy) = 2 J_1/J_0 at y_{0,1}:
h = arb('1e-12')
dlogF = ((F(I * (yb + h)).real).log() - (F(I * (yb - h)).real).log()) / (2 * h)
show('  check: d/dy log F(iy) (difference)', dlogF)
show('  check: 2 J_1/J_0', 2 * J1(yb) / J0(yb))


# ---- (4) tau_0 at psi = 0.3 pi and pi/10 -------------------------------------------
def tau0(psi, lo, hi, steps=60):
    lo, hi = arb(lo), arb(hi)
    # bracket: 0 < g < 2 needs tau sin psi < 3 pi / 4 (lem:G-bounds)
    assert hi * psi.sin() < 3 * PI / 4
    assert rho(ray(psi, lo)).imag > 0 and rho(ray(psi, hi)).imag < 0
    for _ in range(steps):
        m = arb(((lo + hi) / 2).mid())
        s = rho(ray(psi, m)).imag
        if s > 0:
            lo = m
        elif s < 0:
            hi = m
        else:
            break
    return arb.union(lo, hi)


for label, psi, lo, hi in [('0.3 pi', PI * arb('0.3'), '0.9', '1.2'),
                           ('pi/10', PI / 10, '2.0', '3.0'),
                           ('pi/2 (via rho)', PI / 2, '0.85', '0.95')]:
    t = tau0(psi, lo, hi)
    w = ray(psi, t)
    Fw = F(w)
    d1 = t * Fw.imag / Fw.real
    eta = 4 * t * psi.sin() / PI - 1
    print(f'-- psi = {label}')
    show('  tau_0(psi)', t)
    show("  tau_0'(psi) = tau_0 Im F/Re F", d1)
    show("  tau_0'(psi)/2 (coefficient of eps)", d1 / 2)
    show('  eta(psi)', eta)
    show('  s t_0 = (1+eta)/2', (1 + eta) / 2)

# ---- (5) g - s t at tau = 39 on the imaginary axis -----------------------------------
w = I * 39
S = -I * rho(w) * (-2 * w).exp()
assert abs(S - 1) < 1
show('g - st at tau=39, psi=pi/2', arb(1) / 2 + S.arg() / PI)
