# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Run from this folder: python -I a26_param.py
"""The parametrisation of Z_R for Bl_p Y (cubic threefold), Lemma lem:blp-osc(1) for n = 3.

Z_R = {t in R^4_{>0} : s q/P + t1 + t2 + P/q = 1},  P = t1 t2 t3 t4,
(lam, sig, l3) in (0,1)^2 x R:  v = v_- + (v_+ - v_-) lam,  R = 1 - v - s/v,
t1 = sig R, t2 = (1 - sig) R, t3 = e^{l3}, t4 = q v/(t1 t2 t3).
Checks exactly (sympy): W1 = 1 on the image; R = (1-4s) lam (1-lam)/v; the volume form
Omega = dlog t1 ^ ... ^ dlog t4 / dW1 = dlam dsig dl3 / (sqrt(1-4s) lam(1-lam) sig(1-sig));
W0 = t3 + q v^3/((1-4s)^2 lam^2 (1-lam)^2 sig(1-sig) t3).
"""
import sympy as sp

q, lam, sig, l3, w, g = sp.symbols('q lam sig l3 w g', positive=True)
s = (1 - g ** 2) / 4               # g = sqrt(1 - 4s) in (0, 1)
vm, vp = (1 - g) / 2, (1 + g) / 2
v = vm + (vp - vm) * lam
R = sp.cancel(1 - v - s / v)
assert sp.cancel(R - (1 - 4 * s) * lam * (1 - lam) / v) == 0

# coordinates (lam, sig, l3, w) on the torus near Z_R: t1 + t2 = R(v) + w, so W1 = 1 + w
T = R + w
t1, t2, t3 = sig * T, (1 - sig) * T, sp.exp(l3)
t4 = q * v / (t1 * t2 * t3)
P = t1 * t2 * t3 * t4
W1 = s * q / P + t1 + t2 + P / q
assert sp.cancel(W1 - (1 + w)) == 0
# log t4 = log q + log v - log t1 - log t2 - l3, written out so that the derivatives are rational
logs = [sp.log(sig) + sp.log(T), sp.log(1 - sig) + sp.log(T), l3,
        sp.log(q) + sp.log(v) - sp.log(sig) - sp.log(1 - sig) - 2 * sp.log(T) - l3]
J = sp.Matrix(4, 4, lambda i, j: sp.diff(logs[i], [lam, sig, l3, w][j]))
J = J.applyfunc(sp.cancel)
detJ = sp.cancel(J.det(method='berkowitz').subs(w, 0))
target = 1 / (g * lam * (1 - lam) * sig * (1 - sig))
# dlog t ^4 = det J dlam dsig dl3 dw and dW1 = dw, so Omega = |det J| dlam dsig dl3 at w = 0
print('det J at w=0:', sp.factor(detJ))
assert sp.cancel(detJ ** 2 - target ** 2) == 0

W0 = (t3 + t4).subs(w, 0)
assert sp.cancel(W0 - (t3 + q * v ** 3 / ((1 - 4 * s) ** 2 * lam ** 2 * (1 - lam) ** 2
                                           * sig * (1 - sig) * t3))) == 0

# the dominating bound: Re W0 >= t3 + k0/(D t3) with D = lam^2(1-lam)^2 sig(1-sig) <= 1/64, and
# t3 + a/t3 >= sqrt(a) + (t3 + a0/t3)/2 (a >= a0), 1/(xy) >= 1/(2x) + 1/(2y) (x + y <= 2):
#   |e^{-W0/z} Omega| <= C e^{-sqrt(k0)/(2 z lam(1-lam))}/(lam(1-lam))
#                        * e^{-sqrt(k0)/(2 z sqrt(sig(1-sig)))}/(sig(1-sig))
#                        * e^{-(t3 + 64 k0/t3)/(2z)}
# (proved in CubicBlowupAtoms.BlowupThreefoldParam). Spot check of the pointwise bound:
import math
import random
random.seed(1)
for _ in range(2000):
    L, Sg, t, k0, z = (random.random(), random.random(), 10 ** random.uniform(-3, 3),
                       random.uniform(0.01, 2), random.uniform(0.05, 5))
    D = L ** 2 * (1 - L) ** 2 * Sg * (1 - Sg)
    # compare logarithms (both sides underflow for small lam, sig)
    lhs = -(t + k0 / (D * t)) / z - math.log(L * (1 - L) * Sg * (1 - Sg))
    rhs = (-math.sqrt(k0) / (2 * z * L * (1 - L)) - math.sqrt(k0) / (2 * z * math.sqrt(Sg * (1 - Sg)))
           - (t + 64 * k0 / t) / (2 * z) - math.log(L * (1 - L) * Sg * (1 - Sg)))
    assert lhs <= rhs + 1e-9 * abs(rhs)
print('OK')
