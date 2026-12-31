# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""High-precision zero-block coefficients of Bl_P X and the constants kappa_e of Omega_sigma.

Usage: python -I zero_kappa.py [SIGMA ...]        (default: 1/2000 1/1000 1/500 1/300 1/200 1/100)
1. At a rational sigma, the three formal zero-block solutions phi_a = z^a (1 + O(z)), a = 1, 2, 3, of the scalar
   operator L9 (../output/L9_plane.txt), normalised so that phi_1 has no z^2, z^3 terms and phi_2 no z^3 term,
   are computed exactly (fmpq recursion).  Z(pi^* lambda_i) is evaluated with the arb engine ../qcc_plane.py along
   the ray arg z = THETA (default 40 deg, inside (0, psi_0)) at t = 1/|z| in [T0, T1], and fitted to
   A phi_1 + B phi_2 + C phi_3 with the phi_a truncated at the optimal order; varpi(lambda_i) = A.
2. With several sigma, varpi(lambda_i)(sigma) is fitted to the Frobenius basis of the hypergeometric operator
   27 th (th^2 - 1/9) - 64 sigma (th + 1/2)^3 (th = sigma d/dsigma), f_e = x^e 3F2(...; x), x = 64 sigma/27,
   e = -1/3, 0, 1/3, giving the constants c_e(lambda_i).
Output: output/zero_kappa.txt
Numerical: ball arithmetic bounds rounding only; truncations are not bounded rigorously.
"""
import os, sys, math, cmath
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from fractions import Fraction
import sympy as sp
import mpmath as mp
from flint import acb, arb, acb_poly, fmpq, ctx
from qcc_plane import Engine, expn, scal, add, sub, mul, integ, Hv, fv, Lv, ch_piP, NB
from spectrum_names import named

def load_L9():
    s, w = sp.symbols('sigma w')
    P = {}
    with open(os.path.join(HERE, '..', 'output', 'L9_plane.txt')) as fh:
        for line in fh:
            if line.startswith('p_'):
                k, e = line.split('=', 1); P[int(k.strip()[2:])] = sp.sympify(e)
    return P, s, w

def formal(sig, K, P, s, w):
    """chi_m(b) and the three formal solutions (exact fmpq coefficients b_j of z^(a+j)), j < K."""
    coef = {}
    for k, pk in P.items():
        pw = sp.Poly(sp.expand(pk.subs(s, sp.Rational(sig.numerator, sig.denominator))), w)
        for (m,), c in pw.terms(): coef[(k, m)] = fmpq(int(sp.numer(c)), int(sp.denom(c)))
    M = max(m for (_, m) in coef)
    def chi(m, b):
        r = fmpq(0)
        for k in range(10):
            c = coef.get((k, m))
            if c is not None: r += c * fmpq(-b) ** k
        return r
    sols = {}
    for a in (1, 2, 3):
        bb = [fmpq(1)]
        for N in range(1, K):
            rhs = fmpq(0)
            for i in range(1, min(N, M) + 1):
                rhs -= bb[N - i] * chi(M - i, a + N - i)
            c16 = chi(M, a + N)
            if c16 == 0:
                assert rhs == 0, 'resonance obstruction'
                bb.append(fmpq(0))
            else:
                bb.append(rhs / c16)
        sols[a] = bb
    return sols, M

def main():
    args = sys.argv[1:] or ['1/2000', '1/1000', '1/500', '1/300', '1/200', '1/100']
    theta = math.radians(40.0)
    P, s, w = load_L9()
    out = []
    def say(*a):
        t = ' '.join(str(x) for x in a); print(t, flush=True); out.append(t)
    mp.mp.dps = 60
    res = {}
    for arg in args:
        sig = Fraction(arg)
        spec = named(float(sig))
        umin = min(abs(v) for k, v in spec.items() if k != 'Z')
        umax = max(abs(v) for v in spec.values())
        T1 = int(min(260, 115 / umin)); T0 = int(0.6 * T1)
        K = int(umin * T0) + 40
        sols, M = formal(sig, K, P, s, w)
        nmax = int(math.e * umax * T1) + 120
        prec = int(3.4 * (umax * T1 / math.log(10) + 60)) + 200
        eng = Engine((sig.numerator, sig.denominator), nmax, prec)
        polys = [acb_poly([eng.B[n][k] for n in range(nmax + 1)]) for k in range(NB)]
        tpi = 2 * acb(arb.pi()) * acb(0, 1); third = acb(1) / 3
        eH = lambda k: expn(scal(tpi * k, Hv))
        lam = [add(add(scal(-19 * third, eH(0)), scal(5, eH(1))), add(scal(-2, eH(2)), scal(third, eH(3)))),
               add(add(scal(3, eH(0)), scal(-19 * third, eH(1))), add(add(scal(5, eH(2)), scal(-2, eH(3))), scal(third, eH(4)))),
               sub(ch_piP(), eH(0))]
        pi = acb(arb.pi())
        def Z(ch, z):
            ww = 1 / z; Sv = [p(ww) for p in polys]
            lw = ww.log(); ls = eng.sigma.log()
            Iv = mul(expn(add(scal(-lw, fv), scal(-(ls + 2 * lw), Hv))), Sv)
            return (2 * pi) ** 2 * integ(mul(mul(Lv, Iv), mul(eng.Gam, ch)))
        e = acb(math.cos(theta), math.sin(theta))
        ts = [T0 + (T1 - T0) * j / 8 for j in range(9)]
        rows = []; ys = [[] for _ in lam]; rad = []
        for t in ts:
            z = e / t
            Kopt = int(umin * t)
            ph = []
            for a in (1, 2, 3):
                acc = acb(0); zp = z ** a
                for j in range(min(Kopt, K)):
                    acc += acb(sols[a][j]) * zp; zp *= z
                ph.append(acc)
            rows.append([complex(p.real.mid(), p.imag.mid()) for p in ph])
            for i, ch in enumerate(lam):
                v = Z(ch, z); ys[i].append(mp.mpc(v.real.mid().str(70, radius=False), v.imag.mid().str(70, radius=False))); rad.append(max(float(v.real.rad()), float(v.imag.rad())))
        # least squares in mpmath (ph values recomputed at mp precision)
        A = mp.matrix(len(ts), 3)
        for r, t in enumerate(ts):
            z = mp.mpc(mp.cos(theta), mp.sin(theta)) / t
            Kopt = int(umin * t)
            for c, a in enumerate((1, 2, 3)):
                A[r, c] = sum(mp.mpf(int(sols[a][j].p)) / int(sols[a][j].q) * z ** (a + j) for j in range(min(Kopt, K)))
        vals = []
        for i in range(3):
            b = mp.matrix(ys[i])
            x = mp.qr_solve(A, b)[0]
            vals.append(x[0])
            resid = mp.norm(A * x - b) / mp.norm(b)
            say('sigma=%s lambda_%d: varpi = %s   (B=%s, C=%s, rel. residual %s)' % (arg, i + 1, mp.nstr(x[0], 28),
                mp.nstr(x[1], 8), mp.nstr(x[2], 8), mp.nstr(resid, 3)))
        say('   max ball radius %.1e;' % max(rad), 't in [%d, %d], K = %d, nmax = %d, prec = %d, umin = %.4f, est. truncation error ~ exp(-%.1f)' % (
            T0, T1, K, nmax, prec, umin, umin * T0))
        res[sig] = vals
    # fit to the hypergeometric basis
    def basis(sg):
        x = mp.mpf(64) * mp.mpf(sg.numerator) / sg.denominator / 27
        third = mp.mpf(1) / 3
        return [x ** (-third) * mp.hyp3f2(1 / mp.mpf(6), 1 / mp.mpf(6), 1 / mp.mpf(6), third, 2 * third, x),
                mp.hyp3f2(0.5, 0.5, 0.5, 2 * third, 4 * third, x),
                x ** third * mp.hyp3f2(5 / mp.mpf(6), 5 / mp.mpf(6), 5 / mp.mpf(6), 4 * third, 5 * third, x)]
    sgs = sorted(res)
    if len(sgs) >= 3:
        A = mp.matrix([basis(sg) for sg in sgs])
        C = []
        for i in range(3):
            b = mp.matrix([res[sg][i] for sg in sgs])
            x, rn = mp.qr_solve(A, b)
            C.append(x)
            say('c_e(lambda_%d), e = -1/3, 0, 1/3:' % (i + 1), ', '.join(mp.nstr(c, 25) for c in x), ' residual', mp.nstr(rn, 3))
        zeta = mp.exp(2j * mp.pi / 3)
        km = C[0][0]; kp = C[0][2]; k0 = C[2][1]
        say('equivariance: c_-(l2)/c_-(l1) - zeta =', mp.nstr(C[1][0] / km - zeta, 3),
            '; c_+(l2)/c_+(l1) - zeta^-1 =', mp.nstr(C[1][2] / kp - 1 / zeta, 3),
            '; c_0(l1), c_0(l2) =', mp.nstr(C[0][1], 3), mp.nstr(C[1][1], 3))
        say('lambda_3: c_-(l3)/(kappa_- i/sqrt3) - 1 =', mp.nstr(C[2][0] / (km * 1j / mp.sqrt(3)) - 1, 3),
            '; c_+(l3)/(-kappa_+ i/sqrt3) - 1 =', mp.nstr(C[2][2] / (-kp * 1j / mp.sqrt(3)) - 1, 3))
        say('kappa_- =', mp.nstr(km, 30)); say('kappa_+ =', mp.nstr(kp, 30)); say('kappa_0 =', mp.nstr(k0, 30))
        say('isotropy 3 kappa_0^2 / (16 kappa_+ kappa_-) - 1 =', mp.nstr(3 * k0 ** 2 / (16 * kp * km) - 1, 5))
        G = mp.gamma
        tc = G(mp.mpf(4) / 3) * G(mp.mpf(7) / 12) ** 2 / (G(mp.mpf(2) / 3) * G(mp.mpf(11) / 12) ** 2)
        r = (kp / km).imag if False else (kp / km)
        sv = k0 / (km / 1j)
        g = lambda t: r * t ** 2 + mp.sqrt(3) * sv * t - 1
        say('t(1) =', mp.nstr(tc, 25), '; g(t(1)) =', mp.nstr(g(tc), 5), '(a_1(lambda_3) at sigma_c, normalised)')
        # monodromy of D around x = 1 in the lattice basis, from the fitted c_e(lambda_i)
        F = mp.mpf
        Am = G(2 * F(1) / 3) * G(F(1) / 2) / G(F(7) / 12) ** 2; Bm = G(2 * F(1) / 3) * G(-F(1) / 2) / G(F(1) / 12) ** 2
        Ap = G(4 * F(1) / 3) * G(F(1) / 2) / G(F(11) / 12) ** 2; Bp = G(4 * F(1) / 3) * G(-F(1) / 2) / G(F(5) / 12) ** 2
        Pm = mp.matrix([[Am, Bm], [Ap, Bp]]); N = Pm * mp.diag([1, -1]) * mp.inverse(Pm)   # (y_-, y_+) -> N (y_-, y_+)
        # Sym^2 action on (f_-, f_0, f_+) = (y_-^2, y_- y_+, y_+^2)
        n11, n12, n21, n22 = N[0, 0], N[0, 1], N[1, 0], N[1, 1]
        S2 = mp.matrix([[n11 ** 2, 2 * n11 * n12, n12 ** 2], [n11 * n21, n11 * n22 + n12 * n21, n12 * n22], [n21 ** 2, 2 * n21 * n22, n22 ** 2]])
        Cm = mp.matrix([[C[i][k] for k in range(3)] for i in range(3)])     # a_1(lambda_i) = sum_e Cm[i, e] f_e
        # T a_1(v) = sum_e c_e(v) (S2 f)_e = a_1(M v):  Cm S2 = M^T Cm  (M acting on coordinates of v)
        MT = Cm * S2 * mp.inverse(Cm)
        say('monodromy of D around sigma_c on (lambda_1, lambda_2, lambda_3) (rows: images):')
        for i in range(3): say('   ', [mp.nstr(MT[i, j], 12) for j in range(3)])
        say('   expected s_lambda3: lambda_1 -> lambda_1, lambda_2 -> lambda_2 + lambda_3, lambda_3 -> -lambda_3')
    with open(os.path.join(HERE, 'output', 'zero_kappa.txt'), 'w') as fh: fh.write('\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
