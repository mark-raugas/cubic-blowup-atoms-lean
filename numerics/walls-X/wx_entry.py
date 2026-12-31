# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Entry time of the canonical natural path of a cubic fourfold X with K_num(A_X) = A_2 + A_2^perp
(Theorem wallsX:thm:entry).

Gaps of the path with all integers 0 and tau_0 = sigma_alpha (Theorem thm:entry-explicit(2)), with the
intercepts that follow from the semistability of iota^! O and iota^* O(-1) (Theorem wallsX:thm:proj):
   g_{a,0} = c_0 t + theta/pi - 1/2          (two-sided, error e_{a,0}),
   g_b     = -c_{-1} t + 1/6 - theta/pi      (two-sided, error e_b),
   g_{a,1} >= c_1 t + theta/pi + 1/6 - e_{a,1},
   g_{jk}  = (c_k - c_j) t + 4(k - j)/3      (two-sided, error e_{jk}),
c_k = 9 sin(theta + 2 pi k/3)/pi, errors (arcsin eps_k + arcsin eta)/pi resp. (arcsin eps_j + arcsin eps_k)/pi with
the bounds of Lemmas lem:exc-error(2) and lem:atom-error.  For each angle:
   T+_g = inf{T : lower bound of g > 1 on [T, oo)},   T-_{a,0}: a time with upper bound of g_{a,0} <= 1,
and a certified root of g_{a,0} = 1 (ball arithmetic, the lift fixed by Lemma lem:phase-error).
Run:  python -I wx_entry.py   (writes output/wx_entry.txt)"""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, ctx, fmpq
import cubic
from wx_geom import eps_exc, eta_atom, asin_pi, L2x3

ctx.prec = 300
PI = arb.pi()

def setup(thd):
    th = PI * thd / 180
    c = {k: 9 * (th + 2 * PI * k / 3).sin() / PI for k in (-1, 0, 1)}
    return th, c

def errs(thd, t):
    ee = eps_exc(thd, t); et = eta_atom(t)
    if not bool(et < 1): return None
    s = {k: (asin_pi(ee[k]) if bool(ee[k] < 1) else None) for k in ee}
    return s, asin_pi(et)

def lower(thd, name, t):
    """certified lower bound of the gap at time t (None if an error bound is not < 1)."""
    th, c = setup(thd); r = errs(thd, t)
    if r is None: return None
    s, se = r
    tp = th / PI
    if name == 'a0': return None if s[0] is None else c[0] * t + tp - arb(1) / 2 - s[0] - se
    if name == 'b': return None if s[-1] is None else -c[-1] * t + arb(1) / 6 - tp - s[-1] - se
    if name == 'a1': return None if s[1] is None else c[1] * t + tp + arb(1) / 6 - s[1] - se
    j, k = name
    if s[j] is None or s[k] is None: return None
    return (c[k] - c[j]) * t + arb(4 * (k - j)) / 3 - s[j] - s[k]

def upper_a0(thd, t):
    th, c = setup(thd); r = errs(thd, t)
    if r is None or r[0][0] is None: return None
    s, se = r
    return c[0] * t + th / PI - arb(1) / 2 + s[0] + se

def Tplus(thd, name):
    """smallest grid time T (1e-4) from which the lower bound, which increases with t, exceeds 1."""
    ok = lambda T: (lambda v: v is not None and bool(v > 1))(lower(thd, name, arb(fmpq(int(round(T * 10000)), 10000))))
    lo, hi = 1e-3, 1.0
    while not ok(hi): hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if ok(mid): hi = mid
        else: lo = mid
    return math.ceil(hi * 10000) / 10000

def Tminus(thd):
    ok = lambda T: (lambda v: v is not None and bool(v <= 1))(upper_a0(thd, arb(fmpq(int(round(T * 10000)), 10000))))
    lo, hi = 0.5, 1.0
    while ok(hi): lo = hi; hi *= 2
    while not ok(lo):
        lo += 0.05
        if lo >= hi: return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if ok(mid): lo = mid
        else: hi = mid
    return math.floor(lo * 10000) / 10000

def ga0(thd, tq):
    """certified g_{a,0}(t) = phase(O) - phase(iota^!O): the value of arg(Z_t(O)/Z_t(lambda_2))/pi in the unit interval about the leading term."""
    t = arb(tq)
    old = ctx.prec
    ctx.prec = int(20 * float(t.mid()) + 400)
    try:
        t = arb(tq)
        thh = arb.pi() * thd / 180
        z = acb(thh.cos(), thh.sin()) / t
        q = (cubic.Zclass(4, z, {0: 1}) / cubic.Zclass(4, z, L2x3)).arg() / arb.pi()
    finally:
        ctx.prec = old
    th, c = setup(thd)
    lead = c[0] * t + th / PI - arb(1) / 2
    r = errs(thd, t); s, se = r
    assert s[0] is not None and bool(s[0] + se < arb(1) / 2)
    m = round(float(((lead - q) / 2).mid()))
    v = q + 2 * m
    assert bool(abs(v - lead) < s[0] + se), (v, lead)
    return v

def root(thd, lo, hi):
    lo = fmpq(int(lo * 10 ** 9), 10 ** 9); hi = fmpq(int(hi * 10 ** 9) + 1, 10 ** 9)
    assert bool(ga0(thd, lo) < 1) and bool(ga0(thd, hi) > 1)
    while hi - lo > fmpq(1, 10 ** 8):
        mid = (lo + hi) / 2
        v = ga0(thd, mid)
        if bool(v < 1): lo = mid
        elif bool(v > 1): hi = mid
        else: break
    return lo, hi

if __name__ == '__main__':
    out = ['Canonical natural path of a cubic fourfold with K_num(A_X) = A_2 + A_2^perp.', '',
           'theta | T-_{a,0} | T+_{a,0} | T+_b | T+_{a,1} | T+_{-1,0} | T+_{0,1} | T+_{-1,1} | max of the other T+ | certified root of g_{a,0} = 1 | '
           'pi (3/2 - theta/pi)/(9 sin theta) | entry wall certified']
    for thd in (2, 3, 5, 7, 10, 15, 20, 25, 28):
        Tm = Tminus(thd)
        Tp = {n: Tplus(thd, n) for n in ('a0', 'b', 'a1', (-1, 0), (0, 1), (-1, 1))}
        oth = max(v for k, v in Tp.items() if k != 'a0')
        lo, hi = root(thd, Tm, Tp['a0'])
        lead = math.pi * (1.5 - thd / 180) / (9 * math.sin(math.radians(thd)))
        cert = oth <= Tm
        out.append('%2d | %.4f | %.4f | %.4f | %.4f | %.4f | %.4f | %.4f | %.4f | [%.7f, %.7f] | %.4f | %s' % (
            thd, Tm, Tp['a0'], Tp['b'], Tp['a1'], Tp[(-1, 0)], Tp[(0, 1)], Tp[(-1, 1)], oth, float(arb(lo).mid()), float(arb(hi).mid()), lead, cert))
        print(out[-1], flush=True)
    open(os.path.join(HERE, 'output', 'wx_entry.txt'), 'w').write('\n'.join(out) + '\n')
