# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Checks for cor:fourfold-natural: ques:krz for smooth cubic
fourfolds containing no plane.

1. Sheaf cohomology h^i(O_X(m)) of a smooth cubic fourfold X in P^5 (Koszul + Serre duality),
   cross-checked against chi(O_X(m)) from Hirzebruch-Riemann-Roch on the ambient classes.
2. The Hom patterns used in the proof (rotated factor hearts and condition (2)):
     Hom(O[1], O(1)[k])      = H^{k-1}(O(1))   = 0 for k <= 0,  Ext^1 = H^0(O(1)) = C^6;
     Hom(O(-1)[4], O[1][k])  = H^{k-3}(O(1))   = 0 for k <= 0;
     Hom(O(-1)[4], O(1)[k])  = H^{k-4}(O(2))   = 0 for k <= 0.
3. The window arithmetic, on random data in the range of thm:G4 / prop:G4-Om1, with the true
   charge V(lambda F) = e^{-i pi s}(9 + 3iY), Y = 2 alpha^2 + 7/8, and |W(O(2))| just above the
   threshold eq:G4-threshold: psi in (0, m); t = psi - 1 in (-1, 1 - s); O[1], O(1) in the
   rotated heart; iota^!O[1], iota^!O(1) below; lambda F above; and for a' = half the maximum
   the shifts in (t + a', t + a' + 1] are unique (a' is the epsilon of the paper).
Run from this folder:  python -I natural_checks.py
(needs sympy, numpy)
"""
import math
import random

import numpy as np
import sympy as sp

# ------------------------------------------------------------------ 1. h^i(O_X(m))


def h0P5(d):
    return math.comb(d + 5, 5) if d >= 0 else 0


def hOX(i, m):
    if i == 0:
        return h0P5(m) - h0P5(m - 3)
    if i == 4:
        return h0P5(-3 - m) - h0P5(-6 - m)
    return 0


H = sp.symbols('H')


def chi_hrr(m):
    """chi(O_X(m)) = int_X e^{mH} td(X), H^4 = 3, c(T_X) = (1+H)^6/(1+3H)."""
    cT = sp.series((1 + H) ** 6 / (1 + 3 * H), H, 0, 5).removeO()
    # Todd class from the Chern roots via the log of x/(1-e^{-x})
    x = sp.symbols('x')
    logtd = sp.series(sp.log(x / (1 - sp.exp(-x))), x, 0, 5).removeO()
    # sum over roots of a power series f(x)=sum a_k x^k is sum a_k p_k, p_k power sums
    c = [sp.expand(cT).coeff(H, k) for k in range(5)]
    e = [c[k] * H ** k for k in range(5)]
    p = [sp.Integer(4)]  # p_0 = rank 4
    for k in range(1, 5):  # Newton
        s = sum((-1) ** (j - 1) * e[j] * p[k - j] for j in range(1, k))
        p.append(sp.expand(s + (-1) ** (k - 1) * k * e[k]))
    L = sum(logtd.coeff(x, k) * p[k] for k in range(1, 5))
    td = sp.series(sp.exp(L), H, 0, 5).removeO()
    tot = sp.expand(sp.series(sp.exp(m * H) * td, H, 0, 5).removeO())
    return tot.coeff(H, 4) * 3


for m in range(-8, 6):
    chi = sum((-1) ** i * hOX(i, m) for i in range(5))
    assert chi == chi_hrr(m), (m, chi, chi_hrr(m))
assert (hOX(0, 0), hOX(0, 1), hOX(0, 2), hOX(4, -3)) == (1, 6, 21, 1)
assert all(hOX(i, m) == 0 for i in (1, 2, 3) for m in range(-10, 10))
print("h^i(O_X(m)): Koszul table = HRR chi for -8 <= m <= 5; h0 = 1, 6, 21; h4(O(-3)) = 1")


def hom_line(i, p, j, q, k):
    """dim Hom(O(i)[p], O(j)[q][k]) = h^{q+k-p}(O_X(j-i))."""
    return hOX(q + k - p, j - i)


# ------------------------------------------------------------------ 2. Hom patterns
for k in range(-6, 1):
    assert hom_line(0, 1, 1, 0, k) == 0          # Hom^{<=0}(O[1], O(1)) = 0
    assert hom_line(-1, 4, 0, 1, k) == 0         # Hom^{<=0}(O(-1)[4], O[1]) = 0
    assert hom_line(-1, 4, 1, 0, k) == 0         # Hom^{<=0}(O(-1)[4], O(1)) = 0
assert hom_line(0, 1, 1, 0, 1) == 6              # Ext^1(O[1], O(1)) = H^0(O(1)) = C^6
# the Kuznetsov-side vanishings already used in prop:G4-Om1 (consistency)
for kk in range(3):
    assert hom_line(-1, 4, kk, 2 - kk, 0) == 0   # Hom(F, O(k)[2-k]) = H^{-2-k}(O(k+1)) = 0
assert [hom_line(kk, 2 - kk, -1, 4, 0) for kk in range(3)] == [0, 0, 1]
print("Hom patterns: Hom^{<=0}(O[1],O(1)) = Hom^{<=0}(O(-1)[4],O[1]) = Hom^{<=0}(O(-1)[4],O(1)) = 0;"
      " Ext^1(O[1],O(1)) = 6")

# ------------------------------------------------------------------ 3. windows
rng = random.Random(20261228)


def phase(z):
    a = math.atan2(z.imag, z.real) / math.pi
    return a if a > 0 else a + 2.0  # (0, 2]; upper half-plane and R_<0 give (0, 1]


def is_int_unique(p, lo, hi, mshift):
    """the integers m with p + m in (lo, hi], hi = lo + 1 -- exactly [mshift]?"""
    ms = [m for m in range(-6, 7) if lo < p + m <= hi]
    return ms == [mshift]


N = 20000
worst = {}
for trial in range(N):
    alpha = rng.uniform(1e-4, 0.25 - 1e-4)
    s0 = rng.uniform(1.5, 2 - 1e-3)
    s = rng.uniform(s0, 2 - 1e-6)
    m_T = 2 - s
    a1 = rng.uniform(1e-3, 1.0)          # a + 1 = phase of O(1)[1]
    c2 = rng.uniform(1e-3, 1.0)          # c + 2 = phase of O[2]
    m = min(a1, c2, m_T)
    b = m * rng.uniform(1e-3, 1 - 1e-3)
    Y = 2 * alpha ** 2 + 7 / 8
    Vlam = np.exp(-1j * math.pi * s) * (9 + 3j * Y)
    w1 = rng.uniform(0.1, 10) * np.exp(1j * math.pi * a1)
    w0 = rng.uniform(0.1, 10) * np.exp(1j * math.pi * c2)
    thr = (3 * math.sqrt(10) + 6 * abs(w1) + 15 * abs(w0)) / math.sin(math.pi * min(m - b, 0.5))
    R = thr * (1 + 1e-6 + rng.random())
    ZF = Vlam + R * np.exp(1j * math.pi * b) + 6 * w1 + 15 * w0
    assert ZF.imag > 0, (s, alpha, Vlam, b, R, a1, c2, ZF)
    psi = phase(ZF)
    assert 0 < psi < m, (psi, m)
    a, c = a1 - 1, c2 - 2
    t = psi - 1
    assert -1 < t < 1 - s <= -0.5
    # lambda F: tau-phases in (2, 5/2], tau_s-phases in (2 - s, 5/2 - s]; above the heart
    assert 2 - s > psi
    # iota^!O(k): tau-phases <= s0 - 2 + k; in tau_s normalisation, after the shifts used
    p0, p1 = s0 - 2 - rng.random(), s0 - 1 - rng.random()
    assert p0 - s + 1 <= -1 < t and p1 - s <= -1 < t
    amax = min(c2 - psi, a1 - psi, 2 - s - psi)
    for ap in (0.0, amax / 2, amax * (1 - 1e-9)):
        lo, hi = psi - 1 + ap, psi + ap           # (t + a', t + a' + 1], exact upper end
        assert is_int_unique(psi, lo, hi, 0)      # only O(-1)[4]
        assert is_int_unique(c, lo, hi, 1)        # only O[1]
        assert is_int_unique(a, lo, hi, 0)        # only O(1)
        assert hi < 2 - s                     # lambda F above the window
        assert p0 - s + 1 <= lo and p1 - s <= lo  # iota^!O[1], iota^!O(1) below
    worst['amax'] = min(worst.get('amax', 9), amax)
    worst['gapT'] = min(worst.get('gapT', 9), m_T - psi)
print(f"windows: {N} random conditions in the range of thm:G4/prop:G4-Om1 at the threshold: all hold"
      f" (min a'_max = {worst['amax']:.2e}, min (2-s)-psi = {worst['gapT']:.2e})")

# the threshold is not needed in the limit: psi -> b as |W(O(2))| -> oo
alpha, s, a1, c2, b = 0.1, 1.8, 0.5, 0.6, 0.05
Y = 2 * alpha ** 2 + 7 / 8
Vlam = np.exp(-1j * math.pi * s) * (9 + 3j * Y)
w1, w0 = np.exp(1j * math.pi * a1), np.exp(1j * math.pi * c2)
for R in (1e3, 1e6, 1e9):
    psi = phase(Vlam + R * np.exp(1j * math.pi * b) + 6 * w1 + 15 * w0)
    assert abs(psi - b) < 50 / R
print("psi -> b as |W(O(2))| -> oo: ok")
print("all checks passed")
