# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Omega_sigma in closed form and the P_0^+ conditions on (0, 27/64) (mpmath, 40 digits; a check of the exact
argument of h3-fragment.tex, not part of it).

Omega_sigma = kappa_- y_-^2 u + (kappa_0/8) y_- y_+ x + kappa_+ y_+^2 ubar  (Mukai form -chi on K_num(A_X)), with
kappa_+- = i k_+-, r = k_+/k_- = -1/(t1 t2), s = kappa_0/k_- = -r (t1 + t2)/sqrt3 (from a_1(lambda_3) ~ u_0 u_1/2),
k_- = 1 (the scale is irrelevant).  On a grid of sigma: the Gram matrix of (Re Omega, Im Omega), (Omega, Omega),
the orientation determinant against the BLMS charge, Omega(lambda_3); and the ratios against the fits of
../output/zero_sector_*.txt and output/zero_kappa.txt.
Output: output/h3_conditions.txt
"""
import os
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 40
F = mp.mpf; G = mp.gamma; third = F(1) / 3
out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)
Am = G(2 * third) * G(F(1) / 2) / G(F(7) / 12) ** 2; Bm = G(2 * third) * G(-F(1) / 2) / G(F(1) / 12) ** 2
Ap = G(4 * third) * G(F(1) / 2) / G(F(11) / 12) ** 2; Bp = G(4 * third) * G(-F(1) / 2) / G(F(5) / 12) ** 2
t1 = Ap / Am; t2 = Bp / Bm
r = -1 / (t1 * t2); s = -r * (t1 + t2) / mp.sqrt(3)
km = mp.mpc(0, 1); kp = mp.mpc(0, r); k0 = s
zeta = mp.exp(2j * mp.pi / 3)
Gchi = mp.matrix([[-2, 1, 0], [1, -2, -1], [0, -1, 2]]); M = -Gchi          # Mukai form
cm = mp.matrix([1, zeta, 1j / mp.sqrt(3)]); c0 = mp.matrix([0, 0, 1]); cp = mp.matrix([1, 1 / zeta, -1j / mp.sqrt(3)])
def ym(x): return x ** (-F(1) / 6) * mp.hyp2f1(F(1) / 12, F(1) / 12, 2 * third, x)
def yp(x): return x ** (F(1) / 6) * mp.hyp2f1(F(5) / 12, F(5) / 12, 4 * third, x)
def varpi(sg):
    x = 64 * mp.mpf(sg) / 27
    a, b = ym(x), yp(x)
    return [km * cm[i] * a * a + k0 * c0[i] * a * b + kp * cp[i] * b * b for i in range(3)], b / a
def Omega(vp):
    return mp.lu_solve(M, mp.matrix(vp))                                     # (Omega, lambda_i) = varpi_i
def form(u, v): return (u.T * M * v)[0]
OmB = Omega([1, zeta, 0])
worst = {}
grid = [F(k) / 1000 for k in (1, 5, 10, 30, 50, 100, 150, 200, 250, 300, 350, 400, 410, 420, 421)] + [F(27) / 64 - F(10) ** -8]
say('sigma, t = y+/y-, Gram(Re, Im) eigenvalues / |Omega|^2, (Omega,Omega)/(Omega,bar Omega), orientation det, Omega(lambda_3)/|Omega|')
for sg in grid:
    vp, t = varpi(sg)
    Om = Omega(vp)
    a = mp.matrix([mp.re(z) for z in Om]); b = mp.matrix([mp.im(z) for z in Om])
    Pg = mp.matrix([[form(a, a), form(a, b)], [form(b, a), form(b, b)]])
    ev = mp.eigsy(Pg)[0]
    nrm = form(a, a) + form(b, b)
    aB = mp.matrix([mp.re(z) for z in OmB]); bB = mp.matrix([mp.im(z) for z in OmB])
    D = mp.matrix([[form(a, aB), form(a, bB)], [form(b, aB), form(b, bB)]])
    iso = (Om.T * M * Om)[0] / nrm
    say('%-12s %-10s %s %s  %-10s %-10s %s' % (mp.nstr(sg, 8), mp.nstr(t, 8), mp.nstr(ev[0] / nrm, 6), mp.nstr(ev[1] / nrm, 6),
        mp.nstr(abs(iso), 3), mp.nstr(mp.det(D), 6), mp.nstr(vp[2] / mp.sqrt(nrm), 6)))
# comparison with the fits (normalised by the lambda_1 value)
fits = {F(1) / 20: (18784.67907435j, -16574.34997209 - 9392.34123444j, -6820.35329063),
        F(1) / 5: (11742.67043120j, -10717.95081999 - 5871.17261840j, -2631.94426390),
        F(2) / 5: (9263.35110243j, -8992.11739539 - 4627.91695268j, -576.69221770),
        F(21) / 50: (9109.35560637j, -8941.40678450 - 4545.07944805j, -338.72168337)}
say('closed form vs. fits of ../output/zero_sector_*.txt (theta = 15 deg, t in [12, 40]), ratios to varpi(lambda_1):')
for sg, fv in fits.items():
    vp, _ = varpi(sg)
    say('  sigma = %s: closed form %s, %s ; fit %s, %s' % (mp.nstr(sg, 4), mp.nstr(vp[1] / vp[0], 8), mp.nstr(vp[2] / vp[0], 8),
        mp.nstr(mp.mpc(fv[1]) / fv[0], 8), mp.nstr(mp.mpc(fv[2]) / fv[0], 8)))
with open(os.path.join(HERE, 'output', 'h3_conditions.txt'), 'w') as fh: fh.write('\n'.join(out) + '\n')
