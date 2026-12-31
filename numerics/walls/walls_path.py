# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The canonical natural path of the cubic threefold below the entry time
(Theorem walls:thm:geometric and the table of wall times).

For the natural glued path with n_a = n_b = 0 and an angle theta, write a, b for the phases of O,
O(-1), alpha, beta for those of B_a = i^!O, B_b = i^*O(-1), kappa for that of the middle piece k_y
of a skyscraper, iota for that of i^!O_y, lam for that of I_l[1] and omega for that of O_y.

Numerical part (floating point, phases continued from the asymptotics): the times
  t_a (g_a = 1), t_b (g_b = 1), t_dense (a = lam, g_a ~ 2/3), t_sky (omega = b + 3),
  t_exit (g_c = 2).
Certified part (arb balls; lifts fixed by Lemma lem:phase-error and the stated error bounds): at
a rational time t_g,
  (H)  max(iota, alpha, b+2, kappa-1, a-1) < min(a, kappa, b+3, beta+2)   (a glued heart
       containing O_y exists, and Hom(A_T, O_y) = 0),
  (S)  omega < min(kappa, b+3)                                              (stability of O_y),
  (P)  the lower bounds r t + beta_a - e_a, r t + beta_b - e_b, 2 r t + 3/2 - e_c of g_a, g_b,
       g_c, which increase with t, exceed 0, 0, 2 at t_g  (the path is glued on [t_g, oo)).
Run: python -I walls_path.py   (writes output/walls_path.txt)."""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import acb, arb, ctx
import cubic
from walls_entry import Y, PI, eps0, epsm1, etaY, asin_pi, f

ctx.prec = 400
O0 = {0: 1}; OM = {-1: 1}; BA = {0: 1, -1: -5, -2: 1}; BB = {1: 1, 0: -5, -1: 1}
OY = {0: 1, -1: -3, -2: 3, -3: -1}          # 3 [O_y]
KY = {0: -2, -2: 3, -3: -1}                 # 3 [k_y]
IY = {0: 1, -1: -15, -2: 6, -3: -1}         # 3 [i^!O_y]
IL = {0: 1, -1: 5, -2: -4, -3: 1}           # 3 [I_l]   (checked in check_IL)

def check_IL():
    from fractions import Fraction as Fr
    # chi(O(-m), I_l) = chi(O_Y(m)) - chi(O_l(m)) = chi(O_Y(m)) - (m + 1), m = 0..3
    def chi_line(m):
        b = lambda x, k: math.prod(Fr(x - i, i + 1) for i in range(k))
        return b(m + 4, 4) - b(m + 1, 4)
    for m in range(0, 4):
        assert sum(Fr(c, 3) * chi_line(k + m) for k, c in IL.items()) == chi_line(m) - (m + 1), m

def cz(theta, t, mk):
    z = acb(math.cos(theta), math.sin(theta)) / acb(t)
    v = cubic.Zclass(3, z, mk)
    return complex(float(v.real.mid()), float(v.imag.mid()))

def lift(p, lo):
    return p + 2 * math.ceil((lo - p) / 2)

def trace(thd, ts):
    th = math.radians(thd)
    r = 6 * math.sqrt(3) * math.sin(th) / math.pi
    t0 = ts[0]
    init = [r * t0 + 3 * th / (2 * math.pi), -r * t0 + 3 * th / (2 * math.pi) - 1.5,
            1 / 3 + 2 * th / (3 * math.pi), -1 + 2 * th / (3 * math.pi)]
    prev = None; rows = []
    for t in ts:
        vals = [cz(th, t, m) for m in (O0, OM, BA, BB, OY, KY, IY, IL)]
        ph = [math.atan2(v.imag, v.real) / math.pi for v in vals]
        base = [p + 2 * round(((init if prev is None else prev)[i] - p) / 2) for i, p in enumerate(ph[:4])]
        prev = base
        a, b, al, be = base
        ky = lift(ph[5], al); iy = lift(ph[6], al); lam = lift(-ph[7] if False else ph[7] + 1, al)
        oy = lift(ph[4], ky - 1.0) if True else None      # nearest lift below ky + 1
        if oy - ky > 0.5: oy -= 2
        rows.append(dict(t=t, a=a, b=b, al=al, be=be, ky=ky, iy=iy, lam=lam, oy=oy))
    return rows

def point(thd, t):
    """floating-point phases at one time; lifts nearest to the leading asymptotics."""
    th = math.radians(thd)
    r = 6 * math.sqrt(3) * math.sin(th) / math.pi
    lead = [r * t + 3 * th / (2 * math.pi), -r * t + 3 * th / (2 * math.pi) - 1.5,
            1 / 3 + 2 * th / (3 * math.pi), -1 + 2 * th / (3 * math.pi)]
    vals = [cz(th, t, m) for m in (O0, OM, BA, BB, OY, KY, IY, IL)]
    ph = [math.atan2(v.imag, v.real) / math.pi for v in vals]
    a, b, al, be = [p + 2 * round((l - p) / 2) for p, l in zip(ph[:4], lead)]
    ky = lift(ph[5], al); iy = lift(ph[6], al); lam = lift(ph[7] + 1, al)
    oy = lift(ph[4], ky - 1.0)
    if oy - ky > 0.5: oy -= 2
    return dict(t=t, a=a, b=b, al=al, be=be, ky=ky, iy=iy, lam=lam, oy=oy)

def bisect(fun, lo, hi, n=60):
    flo = fun(lo)
    for _ in range(n):
        mid = (lo + hi) / 2
        if (fun(mid) > 0) == (flo > 0): lo = mid
        else: hi = mid
    return (lo + hi) / 2

def crossing(rows, fun):
    """largest t at which fun changes sign (linear interpolation); rows are in decreasing t."""
    for r0, r1 in zip(rows, rows[1:]):
        f0, f1 = fun(r0), fun(r1)
        if f0 > 0 >= f1:
            return r1['t'] + (r0['t'] - r1['t']) * (0 - f1) / (f0 - f1)
    return None

def certify(thd, tg):
    y = Y(thd); th = y.th; t = arb(tg)
    res = {}
    ell = y.ell(t)
    e0, em, et = eps0(ell), epsm1(ell, th), etaY(1 / t)
    res['eps0'], res['epsm1'], res['eta'] = e0, em, et
    if not (bool(e0 < 1) and bool(em < 1) and bool(et < 1)):
        res['ok'] = False; res['why'] = 'an error bound is >= 1 at t_g: lifts not certified'
        return res
    a, b, al, be = y.phases(t)
    eat = asin_pi(et)
    ky = y.phase(KY, t, arb(7) / 6 + 2 * th / (3 * PI), eat)
    iy = y.phase(IY, t, arb(1) / 2 + 2 * th / (3 * PI), eat)
    v = cubic.Zclass(3, y.z(t), OY)
    p = v.arg() / PI
    oy = p + 2 * round(float(((ky - p) / 2).mid()))
    lo = iy.max(al).max(b + 2).max(ky - 1).max(a - 1)
    hi = a.min(ky).min(b + 3).min(be + 2)
    H = bool(lo < hi)
    S = bool(oy < ky) and bool(oy < b + 3) and bool(oy > a)
    ea, eb = y.e_a(t), y.e_b(t)
    ec = asin_pi(e0) + asin_pi(em)
    La = y.r * t + y.beta_a - ea; Lb = y.r * t + y.beta_b - eb; Lc = 2 * y.r * t + arb(3) / 2 - ec
    P = bool(La > 0) and bool(Lb > 0) and bool(Lc > 2)
    res.update(a=a, b=b, al=al, be=be, ky=ky, iy=iy, oy=oy, lo=lo, hi=hi, H=H, S=S, P=P, La=La, Lb=Lb, Lc=Lc,
               marginS=(ky.min(b + 3) - oy), ok=H and S and P)
    return res

if __name__ == '__main__':
    check_IL()
    out = ['Canonical natural path of the cubic threefold (n_a = n_b = 0).', '',
           'Numerical wall times (floating point): theta | t_a (g_a=1) | t_b (g_b=1) | t_dense (a = phase I_l[1]) | '
           't_sky (O_y leaves) | t_exit (g_c = 2) | g_a(t_b) | g_a, g_b at t_exit']
    ts = [3.0 * 0.985 ** k for k in range(0, 330)]
    cert = []
    for thd in (10, 15, 18, 20, 25, 30, 40, 45, 50, 60, 70, 80, 89):
        rows = trace(thd, ts)
        ga = lambda r: r['a'] - r['al']; gb = lambda r: r['be'] - r['b']; gc = lambda r: r['a'] - r['b']
        ta = crossing(rows, lambda r: ga(r) - 1); tb = crossing(rows, lambda r: gb(r) - 1)
        td = crossing(rows, lambda r: r['a'] - r['lam'])
        tex = crossing(rows, lambda r: gc(r) - 2)
        # geometric window: (H) and (S) in floating point
        def H(r):
            return min(r['a'], r['ky'], r['b'] + 3, r['be'] + 2) - max(r['iy'], r['al'], r['b'] + 2, r['ky'] - 1, r['a'] - 1)
        def S(r):
            return min(r['ky'], r['b'] + 3) - r['oy']
        good = [r for r in rows if H(r) > 0 and S(r) > 0 and r['oy'] > r['a'] and ga(r) > 0 and gb(r) > 0 and gc(r) > 2]
        tsky = crossing(rows, lambda r: r['oy'] - (r['b'] + 3)) if good else None
        near = min(rows, key=lambda r: abs(r['t'] - tb)) if tb else None
        nex = min(rows, key=lambda r: abs(r['t'] - tex)) if tex else None
        fm = lambda x: 'n/a' if x is None else '%.5f' % x
        out.append('%3d | %s | %s | %s | %s | %s | %s | %s' % (thd, fm(ta), fm(tb), fm(td), fm(tsky), fm(tex),
                   fm(ga(near)) if near else 'n/a', ('%.3f, %.3f' % (ga(nex), gb(nex))) if nex else 'n/a'))
        print(out[-1], flush=True)
        # the time t_kappa at which O(-1)[3] and k_y have the same phase: there (S) holds as soon as a < kappa
        tk = crossing(rows, lambda r: r['ky'] - (r['b'] + 3))
        if tk is not None:
            tk = bisect(lambda t: (lambda r: r['ky'] - (r['b'] + 3))(point(thd, t)), tk * 0.98, tk / 0.98)
            rk = point(thd, tk * (1 - 1e-7))
            cert.append((thd, '%.7f' % tk, [min((r['t'] for r in good), default=float('nan')), max((r['t'] for r in good), default=float('nan'))],
                         S(rk), H(rk), ga(rk), gb(rk), gc(rk)))
        else:
            cert.append((thd, None, None, None, None, None, None, None))
    out += ['', 'Geometric point: theta | t_g = t_kappa (phase(O(-1)[3]) = phase(k_y), 7 decimals) | grid window of (H),(S) | certified (H) | (S) | (P) | margin of (S) | window hi - lo | lower bounds of g_a, g_b, g_c at t_g | eps_0, eps_-1, eta at t_g']
    for thd, tg, win, s, h, xa, xb, xc in cert:
        if tg is None:
            out.append('%3d | no time with phase(O(-1)[3]) = phase(k_y) on the grid' % thd); print(out[-1], flush=True); continue
        if not (s > 0 and h > 0):
            out.append('%3d | %s | floating point: (H) or (S) fails at t_kappa: window %.4f, margin (S) %.2e; g_a, g_b, g_c = %.3f, %.3f, %.3f' % (
                thd, tg, h, s, xa, xb, xc)); print(out[-1], flush=True); continue
        c = certify(thd, tg)
        if 'H' not in c:
            out.append('%3d | %s | [%.4f, %.4f] | not certified: %s (floating point: margin (S) %.2e, window %.4f, g_a, g_b, g_c = %.3f, %.3f, %.3f; eps_0 = %s, eps_-1 = %s)' % (
                thd, tg, win[0], win[1], c['why'], s, h, xa, xb, xc, f(c['eps0'], 4), f(c['epsm1'], 4)))
        else:
            out.append('%3d | %s | [%.4f, %.4f] | %s | %s | %s | %s | %s | %s, %s, %s | %s, %s, %s' % (
                thd, tg, win[0], win[1], c['H'], c['S'], c['P'], f(c['marginS'], 5), f(c['hi'] - c['lo'], 5),
                f(c['La'], 4), f(c['Lb'], 4), f(c['Lc'], 4), f(c['eps0'], 4), f(c['epsm1'], 4), f(c['eta'], 4)))
            out.append('      phases at t_g: a = %s, b + 3 = %s, alpha = %s, beta + 2 = %s, kappa = %s, iota = %s, omega = %s' % (
                f(c['a'], 8), f(c['b'] + 3, 8), f(c['al'], 8), f(c['be'] + 2, 8), f(c['ky'], 8), f(c['iy'], 8), f(c['oy'], 8)))
        print(out[-1], flush=True)
    os.makedirs(os.path.join(HERE, 'output'), exist_ok=True)
    with open(os.path.join(HERE, 'output', 'walls_path.txt'), 'w') as fh:
        fh.write('\n'.join(out) + '\n')
