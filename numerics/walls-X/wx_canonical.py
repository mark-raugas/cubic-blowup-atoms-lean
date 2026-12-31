# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The canonical natural path of the cubic fourfold (tau_0 = sigma_alpha, all integers 0): where it can be glued
and where a skyscraper can be semistable (Proposition wallsX:prop:canonical, Remark wallsX:rem:canonical(i)).

Two necessary conditions, valid on every smooth cubic fourfold:
  glued from D_theta at time t   =>  ghat(t) := phase(O) - phase(Z_t(lambda_2)) > 0
        (the largest Harder-Narasimhan phase of iota^!O is at least the phase of its charge);
  some skyscraper semistable     =>  g_{-1,1}(t) := phase(O(1)) - phase(O(-1)) <= 4  and
                                     g_{-1,0}(t) := phase(O) - phase(O(-1)) <= 4.
Part 1 (floating point): the phases are continued from t = 6 down to t = 0.05 on a grid of ratio 0.995;
  t_0 = largest zero of ghat, t_4 = the time with g_{-1,1} = 4.
Part 2 (certified, ball arithmetic): a rational time T' with ghat(T') < 0 (exact evaluation; the lift is fixed
  by Lemma lem:phase-error) and with one of the lower bounds (c_1 - c_-1) t + 8/3 - e_{-1,1}(t),
  (c_0 - c_-1) t + 4/3 - e_{-1,0}(t) larger than 4 at t = T', hence for all t >= T' (the bounds increase with t).
Run:  python -I wx_canonical.py   (writes output/wx_canonical.txt; about 3 minutes)"""
import sys, os, math, cmath
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, ctx, fmpq
import cubic
from wx_geom import eps_exc, eta_atom, asin_pi, L2x3

def cz(v):
    return complex(float(v.real.mid()), float(v.imag.mid()))

def trace(thd):
    th = math.radians(thd)
    c = {k: 9 * math.sin(th + 2 * math.pi * k / 3) / math.pi for k in (-1, 0, 1)}
    ts = [6.0 * 0.995 ** i for i in range(0, 956)]
    prev = None; rows = []
    for t in ts:
        ctx.prec = int(20 * t + 300)
        z = acb(arb(th).cos(), arb(th).sin()) / arb(t)
        vals = {k: cz(cubic.Zclass(4, z, {k: 1})) for k in (-1, 0, 1)}
        vals['a'] = cz(cubic.Zclass(4, z, L2x3))
        ph = {k: cmath.phase(v) / math.pi for k, v in vals.items()}
        if prev is None:
            lead = {k: c[k] * t + 2 * th / math.pi + 4 * k / 3 for k in (-1, 0, 1)}
            lead['a'] = 0.5 + th / math.pi
        else:
            lead = prev
        cur = {k: ph[k] + 2 * round((lead[k] - ph[k]) / 2) for k in ph}
        prev = cur
        rows.append((t, cur[0] - cur['a'], cur[1] - cur[-1], cur[0] - cur[-1], cur[1] - cur[0]))
    t0 = t4 = t40 = None
    for r0, r1 in zip(rows, rows[1:]):
        if t0 is None and r0[1] > 0 >= r1[1]: t0 = r1[0] + (r0[0] - r1[0]) * (0 - r1[1]) / (r0[1] - r1[1])
        if t4 is None and r0[2] > 4 >= r1[2]: t4 = r1[0] + (r0[0] - r1[0]) * (4 - r1[2]) / (r0[2] - r1[2])
        if t40 is None and r0[3] > 4 >= r1[3]: t40 = r1[0] + (r0[0] - r1[0]) * (4 - r1[3]) / (r0[3] - r1[3])
    both = [r[0] for r in rows if r[1] > 0 and r[2] < 4 and r[3] < 4]
    return thd, t0, t4, t40, (min(both), max(both)) if both else None, rows[-1]

def certify(thd, Tq):
    ctx.prec = 400
    PI = arb.pi(); th = PI * thd / 180; t = arb(Tq)
    c = {k: 9 * (th + 2 * PI * k / 3).sin() / PI for k in (-1, 0, 1)}
    ee = eps_exc(thd, t); et = eta_atom(t)
    if not (bool(ee[0] < 1) and bool(ee[-1] < 1) and bool(et < 1)):
        return dict(ok=False, why='an error bound is >= 1 at T\'', eps=ee)
    s = {k: (asin_pi(ee[k]) if bool(ee[k] < 1) else None) for k in ee}; se = asin_pi(et)
    z = acb(th.cos(), th.sin()) / t
    q = (cubic.Zclass(4, z, {0: 1}) / cubic.Zclass(4, z, L2x3)).arg() / PI
    lead = c[0] * t + th / PI - arb(1) / 2
    v = q + 2 * round(float(((lead - q) / 2).mid()))
    assert bool(abs(v - lead) < s[0] + se) and bool(s[0] + se < arb(1) / 2)
    low11 = None if s[1] is None else (c[1] - c[-1]) * t + arb(8) / 3 - s[1] - s[-1]
    low10 = (c[0] - c[-1]) * t + arb(4) / 3 - s[0] - s[-1]
    ok = bool(v < 0) and (bool(low10 > 4) or (low11 is not None and bool(low11 > 4)))
    return dict(ok=ok, ghat=v, low11=low11, low10=low10, eps=ee)

if __name__ == '__main__':
    out = ['Canonical natural path of the cubic fourfold.', '',
           'Part 1 (floating point): theta | t_0 (ghat = 0) | t_4 (g_{-1,1} = 4) | time with g_{-1,0} = 4 | grid times with ghat > 0, g_{-1,1} < 4, g_{-1,0} < 4 | '
           'leading order: t_0 = pi(1/2 - theta/pi)/(9 sin theta), t_4 = 4 pi/(27 sqrt3 cos theta)']
    angles = (2, 3, 5, 7, 10, 15, 20, 22, 23, 24, 25, 27, 29)
    with Pool(13) as pool:
        for thd, t0, t4, t40, both, last in pool.imap(trace, angles):
            th = math.radians(thd)
            out.append('%2d | %s | %s | %s | %s | %.4f, %.4f' % (thd, '%.4f' % t0 if t0 else 'none', '%.4f' % t4 if t4 else 'none', '%.4f' % t40 if t40 else 'none',
                       ('[%.4f, %.4f]' % both) if both else 'none', math.pi * (0.5 - thd / 180) / (9 * math.sin(th)),
                       4 * math.pi / (27 * math.sqrt(3) * math.cos(th))))
            print(out[-1], flush=True)
    out += ['', "Part 2 (certified): theta | T' | ghat(T') | lower bound of g_{-1,0} at T' | lower bound of g_{-1,1} at T' | eps_-1, eps_0, eps_1 at T' | certified"]
    for thd, Tq in ((2, fmpq(4)), (3, fmpq(28, 10)), (5, fmpq(176, 100)), (7, fmpq(125, 100)), (10, fmpq(88, 100))):
        r = certify(thd, Tq)
        if 'ghat' in r:
            out.append("%2d | %s | %.5f | %.4f | %s | %.4f, %.4f, %.4f | %s" % (thd, Tq, float(r['ghat'].mid()), float(r['low10'].mid()),
                       'n/a' if r['low11'] is None else '%.4f' % float(r['low11'].mid()),
                       float(r['eps'][-1].mid()), float(r['eps'][0].mid()), float(r['eps'][1].mid()), r['ok']))
        else:
            out.append("%2d | %s | not certified: %s (eps_1 = %.3f)" % (thd, Tq, r['why'], float(r['eps'][1].mid())))
        print(out[-1], flush=True)
    open(os.path.join(HERE, 'output', 'wx_canonical.txt'), 'w').write('\n'.join(out) + '\n')
