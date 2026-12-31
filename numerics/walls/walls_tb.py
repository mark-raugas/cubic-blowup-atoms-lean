# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The wall g_b = 1 of the canonical natural path of the cubic threefold (Theorem
walls:thm:Y(4) and Remark walls:rem:picture).

By Lemma walls:lem:hearts, Omega(1)|_Y is stable at a time with 0 < g_b < 1 and a - beta >= 2, where
a, beta are the phases of O and of B_b = i^*O(-1); beta + 2 = lambda is the phase of I_l[1].  For
each angle this script

  (1) brackets a time with g_b = 1: certified t_- < t_+ with g_b(t_-) < 1 < g_b(t_+), t_+ - t_- <= 2e-9;
  (2) evaluates the phases on the ball T = [t_-, t_+] (ball arithmetic in t, so the enclosures hold
      at every time of the bracket) and decides the sign of a - beta - 2 on T;
  (3) records 0 < g_a < 1 and g_c > 2 on T.

The lifts of the phases are fixed by Lemma lem:phase-error where the stated error
bounds are < 1 (class Y of walls_entry.py); where a bound is >= 1 the angle is reported as not
certified.  A comparison that cannot be decided counts as failed.
Run: python -I walls_tb.py   (at most 16 processes; writes output/walls_tb.txt, output/walls_tb.json)."""
import sys, os, json
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import arb, ctx
import walls_entry as we

ANGLES = [30, 40, 45, 46, 47, 48, 49, 50, 55, 60, 70, 80, 85, 89]

def hull(lo, hi):
    return arb((lo + hi) / 2, (hi - lo) / 2 + arb(10) ** (-30))

def run(thd):
    ctx.prec = 400
    y = we.Y(thd)
    res = {'theta': thd, 'certified': False}
    Tp = y.Tplus('b')
    hi = Tp; lo = None; t = Tp
    for _ in range(600):
        t = t * arb('0.985')
        g = y.gb(t)
        if g is None:
            res['why'] = 'an error bound is >= 1 at t = %s before g_b < 1 is reached' % t.str(6, radius=False)
            return res
        if bool(g < 1): lo = t; break
        if bool(g > 1): hi = t
        else:
            res['why'] = 'undecided comparison'; return res
    if lo is None:
        res['why'] = 'no time with g_b < 1 found'; return res
    for _ in range(34):
        mid = arb(((lo + hi) / 2).mid())
        g = y.gb(mid)
        if g is None: break
        if bool(g < 1): lo = mid
        elif bool(g > 1): hi = mid
        else: break
    lo = arb(lo.mid()); hi = arb(hi.mid())
    T = hull(lo, hi)
    ph = y.phases(T)
    if any(p is None for p in ph):
        res['why'] = 'an error bound is >= 1 on the bracket'; return res
    a, b, al, be = ph
    m = a - be - 2
    ga, gb, gc = a - al, be - b, a - b
    res.update(lo=lo.str(12, radius=False), hi=hi.str(12, radius=False),
               width=float((hi - lo).mid()),
               margin=m.str(8), margin_mid=float(m.mid()),
               positive=bool(m > 0), negative=bool(m < 0),
               ga=ga.str(8), gc=gc.str(8),
               gb_on_T=gb.str(8),
               ga_in_01=bool(ga > 0) and bool(ga < 1), gc_gt_2=bool(gc > 2),
               al_minus_be=(al - be).str(8))
    # the path is glued at every t >= t_-: lower bounds of g_a, g_b, g_c from the stated error bounds,
    # which increase with t (as in walls_path.py, condition (P))
    ea, eb = y.e_a(lo), y.e_b(lo)
    ec = we.asin_pi(we.eps0(y.ell(lo))) + we.asin_pi(we.epsm1(y.ell(lo), y.th))
    La = y.r * lo + y.beta_a - ea; Lb = y.r * lo + y.beta_b - eb; Lc = 2 * y.r * lo + arb(3) / 2 - ec
    res['glued_from_t_minus'] = bool(La > 0) and bool(Lb > 0) and bool(Lc > 2)
    res['lower_bounds'] = [La.str(5, radius=False), Lb.str(5, radius=False), Lc.str(5, radius=False)]
    res['certified'] = ((res['positive'] or res['negative']) and res['ga_in_01'] and res['gc_gt_2']
                        and res['glued_from_t_minus'])
    return res

if __name__ == '__main__':
    with Pool(min(16, len(ANGLES))) as p:
        rows = p.map(run, ANGLES)
    out = ['Wall g_b = 1 of the canonical natural path (n_a = n_b = 0): certified bracket [t_-, t_+] of a time',
           'with g_b = 1, and the sign of a - beta - 2 = a - lambda on the whole bracket (ball arithmetic in t).',
           'At g_b = 1, a - beta - 2 = g_c - 3.  Last column: lower bounds of g_a, g_b, g_c valid for all t >= t_- (glued from t_- on).',
           'theta | t_- | t_+ | a - beta - 2 on [t_-, t_+] | sign | g_a on the bracket | g_c on the bracket | alpha - beta | lower bounds']
    for r in rows:
        if 'lo' not in r:
            out.append('%3d | not certified: %s' % (r['theta'], r['why'])); continue
        sign = '> 0 (glued heart: stable before)' if r['positive'] else \
               ('< 0 (not glued: open)' if r['negative'] else 'undecided')
        out.append('%3d | %s | %s | %s | %s | %s | %s | %s | %s%s' % (
            r['theta'], r['lo'], r['hi'], r['margin'], sign, r['ga'], r['gc'], r['al_minus_be'],
            ', '.join(r['lower_bounds']),
            '' if r['certified'] else ' | NOT CERTIFIED'))
    os.makedirs(os.path.join(HERE, 'output'), exist_ok=True)
    open(os.path.join(HERE, 'output', 'walls_tb.txt'), 'w').write('\n'.join(out) + '\n')
    json.dump(rows, open(os.path.join(HERE, 'output', 'walls_tb.json'), 'w'), indent=1)
    print('\n'.join(out))
