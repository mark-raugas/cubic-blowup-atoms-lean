# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent checks for cor:fourfold-natural.

Written without reusing natural_checks.py in this folder. (a' below is the epsilon of the paper.)

A. h^i(O_X(m)) for a smooth cubic fourfold X in P^5, from the long exact sequence of
   0 -> O_P(m-3) -> O_P(m) -> O_X(m) -> 0 with Bott's formula on P^5, cross-checked against
   Serre duality (omega_X = O(-3)) and the Hilbert series (1 - T^3)/(1 - T)^6.
B. A generic Hom calculator, dim Hom(O(i)[p], O(j)[q]) = h^{q-p}(O_X(j-i)):
   semiorthogonality of D_theta = <O(-1), A_X, O, O(1)> among its exceptional factors, and the
   CP vanishings between the exceptional factor slabs, with the objects in each slab found from
   the phases (not hard-coded), on random data; Ext^1(O[1], O(1)) = 6.
C. Exact certification (Fourier-Motzkin over Q, strict/non-strict) that the hypotheses of
   prop:G4-Om1 imply every inequality used in the proof: t-range, the shifts in the heart and in
   each window (t + a', t + a' + 1], lambda F above, iota^!O[1], iota^!O(1) below, a' < 1/2, and
   that the a'-interval is nonempty.  Each of the three bounds on a' is shown to be needed.
D. Adversarial threshold test: |W(O(2))| at (1 + 1e-12) x eq:G4-threshold, V(lambda F) of any
   phase in (2-s, 5/2-s] and modulus up to 3 sqrt(10) (not only the true charge), b close to m:
   always 0 < psi < m.
Run from this folder:  python -I review_natural.py
(needs sympy, numpy)
"""
import itertools
import math
import random
from fractions import Fraction as Q

import numpy as np
import sympy as sp

# ------------------------------------------------------------------ A. cohomology


def h_P5(i, d):
    """Bott: h^0(O_P5(d)) = C(d+5,5) for d >= 0, h^5(O_P5(d)) = h^0(O_P5(-6-d)), else 0."""
    if i == 0:
        return math.comb(d + 5, 5) if d >= 0 else 0
    if i == 5:
        return h_P5(0, -6 - d)
    return 0


def h_X(i, m):
    """LES of 0 -> O(m-3) --f--> O(m) -> O_X(m) -> 0 on P^5.  f is injective on H^0 and
    surjective on H^5 (its Serre dual is f: H^0(O(-6-m)) -> H^0(O(-3-m)), injective).  So
    H^0(O_X(m)) = coker on H^0, H^4(O_X(m)) = ker on H^5, and H^1 = H^2 = H^3 = 0 (Bott)."""
    if i == 0:
        return h_P5(0, m) - h_P5(0, m - 3)
    if i == 4:
        return h_P5(5, m - 3) - h_P5(5, m)
    return 0


T = sp.symbols('T')
hs = sp.series((1 - T ** 3) / (1 - T) ** 6, T, 0, 12).removeO()
for m in range(-12, 12):
    if m >= 0:
        assert h_X(0, m) == hs.coeff(T, m), m
    assert h_X(4, m) == h_X(0, -3 - m), m                 # Serre duality
    chi = sum((-1) ** i * h_X(i, m) for i in range(5))
    assert chi == sum((-1) ** i * h_X(i, -3 - m) for i in range(5))
assert [h_X(0, m) for m in range(4)] == [1, 6, 21, 55]
assert [h_X(4, m) for m in (-3, -4, -2, -1, 0)] == [1, 6, 0, 0, 0]
print("A. h^i(O_X(m)): LES = Hilbert series = Serre duality; h^0 = 1,6,21,55; h^4(O(-3)) = 1")

# ------------------------------------------------------------------ B. Hom calculator


def hom(i, p, j, q):
    """dim Hom(O(i)[p], O(j)[q]) = h^{q-p}(O_X(j-i))."""
    k = q - p
    return h_X(k, j - i) if 0 <= k <= 4 else 0


def hom_le0(i, p, j, q):
    """total dim of Hom(O(i)[p], O(j)[q][k]), k <= 0."""
    return sum(hom(i, p, j, q + k) for k in range(-12, 1))


# semiorthogonality of D_theta among exceptional factors: Hom^*(later, earlier) = 0
order = [-1, 0, 1]
for x, y in itertools.combinations(order, 2):     # x earlier, y later
    assert all(hom(y, 0, x, k) == 0 for k in range(-8, 9)), (x, y)
# exceptionality
assert all(hom(i, 0, i, k) == (1 if k == 0 else 0) for i in order for k in range(-8, 9))
# Serre functor S(O(2)) = O(-1)[4]: Hom(O(2), O(2)) dual to Hom(O(2), O(-1)[4])
assert hom(2, 0, -1, 4) == 1
print("B. D_theta exceptional factors semiorthogonal; S(O(2)) = O(-1)[4] checked")


def shifts_in(phase, lo, hi):
    """integers n with phase + n in (lo, hi]."""
    return [n for n in range(-8, 9) if lo < phase + n <= hi]


rng = random.Random(4417)
N = 20000
for _ in range(N):
    s0 = rng.uniform(1.5, 2 - 1e-6)
    s = rng.uniform(s0, 2 - 1e-9)
    a1 = rng.uniform(1e-6, 1)
    c2 = rng.uniform(1e-6, 1)
    m = min(a1, c2, 2 - s)
    psi = rng.uniform(1e-9, m * (1 - 1e-7))   # float margins; C is exact
    a, c = a1 - 1, c2 - 2
    amax = min(c2 - psi, a1 - psi, 2 - s - psi)
    for ap in (0.0, rng.uniform(0, amax), amax * (1 - 1e-6)):
        lo, hi = psi - 1 + ap, psi + ap
        # phases: O(-1) phase psi - 4 (O(-1)[4] has psi), O phase c, O(1) phase a
        SF = [(-1, 4 + n) for n in shifts_in(psi, lo, hi)]   # O(-1)[4+n], phase psi+n
        S0 = [(0, n) for n in shifts_in(c, lo, hi)]
        S1 = [(1, n) for n in shifts_in(a, lo, hi)]
        assert SF == [(-1, 4)] and S0 == [(0, 1)] and S1 == [(1, 0)], (SF, S0, S1)
        for A, B in ((SF, S0), (SF, S1), (S0, S1)):
            for (i, p), (j, q) in itertools.product(A, B):
                assert hom_le0(i, p, j, q) == 0
        # A_X pairs: iota^!O[1], iota^!O(1) have tau_s-phase <= s0-1-s <= -1 <= lo
        assert s0 - 1 - s <= lo + 1e-12
        # lambda F has tau_s-phases > 2 - s > hi
        assert hi < 2 - s
assert sum(hom(0, 1, 1, 1 + k) for k in (0,)) == 6      # Ext^1(O[1], O(1)) = H^0(O(1))
print(f"B. {N} random configurations: slab contents from phases, all exceptional CP pairs vanish;"
      " Ext^1(O[1],O(1)) = 6")

# ------------------------------------------------------------------ C. exact certification
V = sp.symbols('s0 s a c psi philo P0 P1 ap')
s0_, s_, a_, c_, psi_, philo_, P0_, P1_, ap_ = V
BYNAME = {str(v): v for v in V}


def lin(e):
    e = sp.expand(e)
    return ({v: Q(str(e.coeff(v))) for v in V if e.coeff(v) != 0},
            Q(str(e.subs({v: 0 for v in V}))))


def lt(x, y):   # x < y  <=>  x - y < 0
    co, k = lin(x - y)
    return (co, k, True)


def le(x, y):
    co, k = lin(x - y)
    return (co, k, False)


def neg(ineq):
    co, k, strict = ineq          # not(L < 0) <=> -L <= 0 ; not(L <= 0) <=> -L < 0
    return ({v: -x for v, x in co.items()}, -k, not strict)


def fm_infeasible(system):
    sysl = [(dict(c), k, st) for c, k, st in system]
    for v in V:
        pos = [q for q in sysl if q[0].get(v, 0) > 0]
        negs = [q for q in sysl if q[0].get(v, 0) < 0]
        rest = [q for q in sysl if q[0].get(v, 0) == 0]
        new = {}
        for (cp, kp, sp_), (cn, kn, sn) in itertools.product(pos, negs):
            lp, ln = -cn[v], cp[v]
            co = {}
            for w in set(cp) | set(cn):
                x = lp * cp.get(w, 0) + ln * cn.get(w, 0)
                if x != 0 and w != v:
                    co[w] = x
            k = lp * kp + ln * kn
            # normalise for dedupe
            sc = max([abs(x) for x in co.values()] + [abs(k), Q(1)])
            co = {w: x / sc for w, x in co.items()}
            key = (tuple(sorted((str(w), x) for w, x in co.items())), k / sc)
            st = sp_ or sn
            if key in new:
                new[key] = new[key] or st
            else:
                new[key] = st
        sysl = rest + [({BYNAME[w]: x for w, x in key[0]}, key[1], st) for key, st in new.items()]
    for co, k, st in sysl:
        assert not co
        if (st and k >= 0) or (not st and k > 0):
            return True
    return False


H = [le(sp.Rational(3, 2), s0_), le(s0_, s_), lt(s_, 2),
     lt(0, a_ + 1), le(a_ + 1, 1), lt(0, c_ + 2), le(c_ + 2, 1),
     lt(0, psi_), lt(psi_, a_ + 1), lt(psi_, c_ + 2), lt(psi_, 2 - s_),
     lt(2 - s_, philo_), le(P0_, s0_ - 2), le(P1_, s0_ - 1)]
HA = [lt(0, ap_), lt(ap_, c_ + 2 - psi_), lt(ap_, a_ + 1 - psi_), lt(ap_, 2 - s_ - psi_)]
H0 = [le(0, ap_), lt(ap_, c_ + 2 - psi_), lt(ap_, a_ + 1 - psi_), lt(ap_, 2 - s_ - psi_)]
t = psi_ - 1
lo, hi = t + ap_, t + ap_ + 1
targets = {
    "t > -1": lt(-1, t), "t < 1-s": lt(t, 1 - s_), "1-s <= -1/2": le(1 - s_, sp.Rational(-1, 2)),
    "a' < 1/2": lt(ap_, sp.Rational(1, 2)),
    "F=O(-1)[4] in window": None,
    "psi > lo": lt(lo, psi_), "psi <= hi": le(psi_, hi), "psi-1 <= lo": le(psi_ - 1, lo),
    "psi+1 > hi": lt(hi, psi_ + 1),
    "c+1 > lo": lt(lo, c_ + 1), "c+1 <= hi": le(c_ + 1, hi), "c <= lo": le(c_, lo),
    "c+2 > hi": lt(hi, c_ + 2),
    "a > lo": lt(lo, a_), "a <= hi": le(a_, hi), "a-1 <= lo": le(a_ - 1, lo),
    "a+1 > hi": lt(hi, a_ + 1),
    "lambdaF above: hi < philo": lt(hi, philo_),
    "iota^!O[1] below: P0-s+1 <= lo": le(P0_ - s_ + 1, lo),
    "iota^!O(1) below: P1-s <= lo": le(P1_ - s_, lo),
    "iota^! <= -1": le(P0_ - s_ + 1, -1),
}
del targets["F=O(-1)[4] in window"]
for name, tg in targets.items():
    for hyps, lab in ((H + HA, "a'>0"), (H + H0, "a'>=0")):
        assert fm_infeasible(hyps + [neg(tg)]), (name, lab)
for name, tg in {"c+2-psi > 0": lt(psi_, c_ + 2), "a+1-psi > 0": lt(psi_, a_ + 1),
                 "2-s-psi > 0": lt(psi_, 2 - s_)}.items():
    assert fm_infeasible(H + [neg(tg)]), name
assert not fm_infeasible(H + HA)                 # hypotheses consistent
# each bound on a' is needed: drop it and some window statement fails (FM finds a model)
drop = {"c+2-psi": ("c+1 > lo", 1), "a+1-psi": ("a > lo", 2), "2-s-psi": ("lambdaF above: hi < philo", 3)}
for nm, (tg, idx) in drop.items():
    hyps = H + [h for i, h in enumerate(HA) if i != idx]
    assert not fm_infeasible(hyps + [neg(targets[tg])]), nm
print(f"C. Fourier-Motzkin over Q: {len(targets)} window statements follow from the hypotheses"
      " (a' > 0 and a' = 0); a'-interval nonempty; each of the three bounds on a' is needed")

# ------------------------------------------------------------------ D. adversarial threshold
rng = np.random.default_rng(1228)
M = 50000
for _ in range(M):
    s0 = rng.uniform(1.5, 2)
    s = rng.uniform(s0, 2)
    a1, c2 = rng.uniform(1e-4, 1, 2)
    m = min(a1, c2, 2 - s)
    b = m * (1 - 10 ** rng.uniform(-9, -0.01))
    w1 = 10 ** rng.uniform(-2, 2) * np.exp(1j * np.pi * a1)
    w0 = 10 ** rng.uniform(-2, 2) * np.exp(1j * np.pi * c2)
    # lambda F has tau_s-phases in (2-s, 5/2-s] (prop:G4-Om1), so arg V(lambda F)/pi lies there;
    # the modulus is only bounded, |V| < 3 sqrt(10)
    Vl = 3 * math.sqrt(10) * rng.uniform(0, 1) * np.exp(1j * np.pi * rng.uniform(2 - s, 2.5 - s))
    thr = (3 * math.sqrt(10) + 6 * abs(w1) + 15 * abs(w0)) / math.sin(math.pi * min(m - b, 0.5))
    Z = Vl + thr * (1 + 1e-12) * np.exp(1j * np.pi * b) + 6 * w1 + 15 * w0
    assert Z.imag > 0 or (Z.imag == 0 and Z.real < 0)
    psi = math.atan2(Z.imag, Z.real) / math.pi
    assert 0 < psi < m, (psi, m)
print(f"D. {M} adversarial conditions at the threshold, V(lambda F) anywhere in its window: 0 < psi < m")
print("all checks passed")
