# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
p1_review.py -- independent ball-arithmetic check of the constants of the P^1 models
(arXiv:2608.12191v4, Sections 4 and 6; the supplement, §S.8.6 (app:P1-angle)), an independent check.  It does not import
p1_cert.py and uses different methods where possible:

  (T) the gap g on a ray is computed by *certified argument tracking*: the ray is cut into
      segments, rho is evaluated on a ball containing each whole segment, and the
      segment is accepted only if Re(rho(segment) * conj(rho(a))) > 0, so the continuous
      argument changes by the principal Arg(rho(b)/rho(a)) on it.  The start point
      tau_s = 1e-6 is covered by the elementary bound |rho - 1| = pi|I_0/K_0| < 1/4 on
      the closed half-disc |w| <= 1e-6 (|I_0| <= 1.000001, |K_0| >= log(2/r) - gamma - 1e-9
      >= 13), so there g = Arg(rho)/pi.  Nothing from lem:G-bounds or prop:imag-axis is
      used for g.
  (W) tau_0(psi) is bracketed by (T) (g(lo) < 1 < g(hi) < 2) and refined by bisection
      on the sign of Im rho, valid on [lo, hi] because g is increasing there
      (arXiv:2608.12191v4, Lemma 4.3).
  (N) y_{0,1} by the interval Newton operator on Y_0 (Y_0' = -Y_1), not by bisection.
  (D) tau_0''(pi/2) both from the closed form 2y^2 J_1/J_0 and from
      tau_0 Re(w_0 F'(w_0)/F(w_0)) with F'/F = K_1/K_0 + (K_1 - i pi I_1)/(K_0 + i pi I_0),
      evaluated on the ball w_0 = i y_{0,1} (no J, Y used), plus a finite-difference
      cross-check of tau_0 itself (non-rigorous).
  (H) the hidden resonance: g on the rays psi and pi - psi by (T), and
      |rho(w)| |rho(-conj w)| = 1.
  (Z) g - st at tau = 39 on the imaginary axis: (T) cannot get there (arb's K_0 on complex
      balls blows up for |w| > 5), so this one uses prop:imag-axis, with the branch of
      theta_0 fixed by a certified count of the zeros of J_0 in (0, 39).

Usage:  python -I p1_review.py [--prec 128]   (output: p1_review_out.txt, about 2 s)
"""
import argparse

from flint import acb, arb, ctx

ap = argparse.ArgumentParser()
ap.add_argument('--prec', type=int, default=128)
args = ap.parse_args()
ctx.prec = args.prec

PI = arb.pi()
I = acb(0, 1)


def show(name, x, d=18):
    print(f'{name:44s} {x.str(d, radius=True)}')


def rho(w):
    w = acb(w)
    return 1 + PI * I * w.bessel_i(0) / w.bessel_k(0)


def F(w):
    w = acb(w)
    k = w.bessel_k(0)
    return 1 / (k * (k + PI * I * w.bessel_i(0)))


def eiphi(psi):
    return (I * psi).exp()


# ---- elementary constants -----------------------------------------------------------
print('== elementary constants')
show('4 pi/(2 pi + 1)', 4 * PI / (2 * PI + 1))


# ---- (N) y_{0,1} by interval Newton ---------------------------------------------------
def newton_Y0(lo, hi, it=8):
    X = arb.union(arb(lo), arb(hi))
    for i in range(it):
        m = arb(X.mid())
        d = -X.bessel_y(1)                  # Y_0' = -Y_1 on the whole interval
        assert not d.contains(0)
        N = m - m.bessel_y(0) / d
        if i == 0:                          # N(X) inside X: a unique zero in X
            assert N.lower() > X.lower() and N.upper() < X.upper()
        X = N.intersection(X)
    return X


y01 = newton_Y0('0.85', '0.95')
assert y01.bessel_j(0) > 0
print('== y_{0,1} (interval Newton on Y_0)')
show('y_{0,1}', y01, 22)
show('4 y_{0,1}/pi - 1', 4 * y01 / PI - 1)
show('4 pi/(4 y_{0,1} + 1)', 4 * PI / (4 * y01 + 1))


# ---- (T) certified argument tracking ----------------------------------------------------
def track(psi, taus, tau_s=arb('1e-6')):
    """Return {tau: enclosure of g(tau e^{i psi})} for the increasing list taus."""
    e = eiphi(psi)
    g = rho(tau_s * e).arg() / PI
    a = arb(tau_s)
    out = {}
    targets = sorted(taus, key=lambda t: float(t.mid()))
    k = 0
    step = arb('0.02')
    while k < len(targets):
        T = targets[k]
        # step: geometric below 1, then adaptive (halved until the segment test passes)
        b = a * arb('1.05') if a < 1 else a + step
        last = False
        if not b < T:
            b, last = T, True
        seg = arb((a + b) / 2, ((b - a) / 2).upper())  # ball containing [a, b]
        ra = rho(a * e)
        rs = rho(acb(seg) * e)
        if not (rs * ra.conjugate()).real > 0:
            if a < 1 or step < arb('1e-8'):
                raise RuntimeError(f'tracking failed at tau = {a}')
            step = step / 2
            continue
        g = g + (rho(b * e) / ra).arg() / PI
        if last:
            a = T
            out[float(T.mid())] = g
            k += 1
        else:
            a = arb(b.mid())
            step = min(step * 2, arb('0.02')) if step < arb('0.02') else step
    return out


def tau0(psi, lo, hi, steps=70):
    lo, hi = arb(lo), arb(hi)
    G = track(psi, [lo, hi])
    glo, ghi = G[float(lo.mid())], G[float(hi.mid())]
    assert glo < 1 and ghi > 1 and ghi < 2, (glo, ghi)
    e = eiphi(psi)
    for _ in range(steps):
        m = arb(((lo + hi) / 2).mid())
        s = rho(m * e).imag
        if s > 0:
            lo = m
        elif s < 0:
            hi = m
        else:
            break
    return arb.union(lo, hi)


print('== (W) walls, by tracking + bisection')
res = {}
for label, psi, lo, hi in [('pi/2', PI / 2, '0.85', '0.95'),
                           ('0.3 pi', PI * arb('0.3'), '1.0', '1.2'),
                           ('pi/10', PI / 10, '2.5', '2.7')]:
    t = tau0(psi, lo, hi)
    w = t * eiphi(psi)
    Fw = F(w)
    d1 = t * Fw.imag / Fw.real
    eta = 4 * t * psi.sin() / PI - 1
    res[label] = (t, d1)
    print(f'-- psi = {label}')
    show('  tau_0', t)
    show("  tau_0'/2 = tau_0 Im F/(2 Re F)", d1 / 2)
    show('  eta', eta)
    show('  s t_0 = (1 + eta)/2', (1 + eta) / 2)
assert res['pi/2'][0].overlaps(y01)

# ---- (D) tau_0''(pi/2) two ways -----------------------------------------------------------
print("== (D) tau_0''(pi/2)")
cf = 2 * y01 ** 2 * y01.bessel_j(1) / y01.bessel_j(0)
w0 = I * y01
k0, k1 = w0.bessel_k(0), w0.bessel_k(1)
i0, i1 = w0.bessel_i(0), w0.bessel_i(1)
dlogF = k1 / k0 + (k1 - PI * I * i1) / (k0 + PI * I * i0)
viaF = y01 * (w0 * dlogF).real
show('  closed form 2 y^2 J_1/J_0', cf)
show('  tau_0 Re(w_0 F\'/F) at w_0 = i y_{0,1}', viaF)
show('  c_2 = tau_0\'\'/8', cf / 8)
show('  Im(w_0 F\'/F) (should contain 0)', (w0 * dlogF).imag)
assert cf.overlaps(viaF)
# non-rigorous finite difference of tau_0 itself (bisection only, at 128 bits)
h = arb('1e-4')
tp = tau0(PI / 2 + h, '0.85', '0.95')
tm = tau0(PI / 2 - h, '0.85', '0.95')
fd = (arb(tp.mid()) - 2 * arb(y01.mid()) + arb(tm.mid())) / h ** 2
print(f"  finite difference (h = 1e-4, O(h^2))      {fd.str(8)}")
h = arb('1e-4')
psi = PI * arb('0.3')
fd1 = (arb(tau0(psi + h, '1.0', '1.2').mid()) - arb(tau0(psi - h, '1.0', '1.2').mid())) / (2 * h)
print(f"  finite difference tau_0'(0.3 pi)/2          {(fd1 / 2).str(8)}")

# ---- g - s t at tau = 39 on the imaginary axis --------------------------------------------
# Ball evaluation of K_0 on complex balls is useless for |w| > 5 (radius blow-up), so (T)
# cannot reach tau = 39.  Instead: by prop:imag-axis g(iy) = 1 + (2/pi) theta_0(y), where
# theta_0 increases from -pi/2 and equals (k - 1/2) pi exactly at the k-th zero of J_0.
# So theta_0(39) is the value of atan2(Y_0, J_0) lying in ((n - 1/2) pi, (n + 1/2) pi),
# n = #{zeros of J_0 in (0, 39)}, counted rigorously below (on each cell J_0 has a certified
# sign, or J_0' = -J_1 has one and J_0 changes sign).  This fixes the branch that
# p1_cert.py (5) takes as principal at the point.
def count_zeros_J0(a, b, n=200000):
    a, b = arb(a), arb(b)
    cnt = 0
    for k in range(n):
        lo, hi = a + (b - a) * k / n, a + (b - a) * (k + 1) / n
        X = arb.union(lo, hi)
        if not X.bessel_j(0).contains(0):
            continue
        assert not X.bessel_j(1).contains(0), k     # J_0 monotone on the cell
        flo, fhi = lo.bessel_j(0), hi.bessel_j(0)
        assert not flo.contains(0) and not fhi.contains(0), k
        cnt += 1 if (flo > 0) != (fhi > 0) else 0
    return cnt


print('== g - st at tau = 39, psi = pi/2 (prop:imag-axis + certified zero count of J_0)')
y = arb(39)
nJ = count_zeros_J0('0.001', '39')                    # J_0 > 0 on (0, 0.001]
th = arb.atan2(y.bessel_y(0), y.bessel_j(0))
while th < (nJ - arb(1) / 2) * PI:
    th = th + 2 * PI
while th > (nJ + arb(1) / 2) * PI:
    th = th - 2 * PI
assert th > (nJ - arb(1) / 2) * PI and th < (nJ + arb(1) / 2) * PI
g39 = 1 + 2 * th / PI
print(f'  zeros of J_0 in (0, 39): {nJ}')
show('  g(39 i)', g39)
show('  g(39 i) - (2/pi) 39', g39 - 2 * y / PI)
# the low end of (T) on the same axis, as a check of prop:imag-axis itself
G = track(PI / 2, [arb('2.404825557695773'), arb('3.9')])
show('  (T) g(i * 2.404825557695773) [= 2 at j_{0,1}]', G[2.404825557695773], 14)
# 3.9 lies in (j_{0,1}, y_{0,2}), where theta_0 is in (pi/2, pi), the principal atan2
show('  prop:imag-axis 1 + (2/pi) theta_0(3.9)',
     1 + 2 * arb.atan2(arb('3.9').bessel_y(0), arb('3.9').bessel_j(0)) / PI, 14)
show('  (T) g(3.9 i)', G[3.9], 14)

# ---- (H) the hidden resonance --------------------------------------------------------------
print('== (H) hidden resonance: g on psi and pi - psi')
for psi in [arb('0.6'), PI / 2 - arb('0.075'), arb('1.2')]:
    taus = [arb('0.5'), arb('1.5'), arb('2.5')]
    A = track(psi, taus)
    B = track(PI - psi, taus)
    for t in taus:
        k = float(t.mid())
        d = A[k] - B[k]
        assert d.contains(0)
        w = t * eiphi(psi)
        prod = abs(rho(w)) * abs(rho(-w.conjugate()))
        print(f'  psi={float(psi.mid()):.4f} tau={k:.1f}  g={A[k].str(12)}'
              f'  g(psi)-g(pi-psi)={d.str(3, radius=True)}  |rho(w)||rho(-w*)|={prod.str(12)}')
print('done')
