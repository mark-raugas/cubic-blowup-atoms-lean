# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Certified wall times of the canonical natural path of the cubic threefold at angles where the
stated error bound eps_{-1} for the phase of O(-1) is >= 1 (Theorems walls:thm:Y(4) and
walls:thm:geometric; subsection sec:suppA-walls of the supplement).

The supplement fixes the lift of every phase by Lemma lem:phase-error, which needs the stated error bound
to be < 1.  At 30 degrees the bound eps_{-1} of Lemma lem:exc-error is >= 1 for t <= 0.5006, so
the lift of b = phi(O(-1)) is not fixed there.  This script fixes it by continuation instead:

  (1) t_1: a time with eps_0, eps_{-1}, eta < 1 at which the lower bounds r t + beta_a - e_a,
      r t + beta_b - e_b, 2 r t + 3/2 - e_c of g_a, g_b, g_c exceed 0, 0, 2.  These bounds increase
      with t, so the path is glued on [t_1, oo), and on [t_1, oo) the lift of Lemma lem:phase-error
      is the continuous lift (it is within arcsin(eps)/pi < 1/2 of the continuous leading term).
  (2) [t_lo, t_1] is covered by intervals I = [s', s] (s' < s), walking down from s = t_1.  On each,
      Z_t(O(-1)) is evaluated on the ball I (ball arithmetic in t); if Re(Z_t(O(-1)) / Z_s(O(-1))) > 0
      on all of I, then Z_t(O(-1)) != 0 on I and the continuous lift is
      b(t) = b(s) + Arg(Z_t(O(-1)) / Z_s(O(-1))) / pi there, with b(s) known.  On I the phases
      a, alpha, beta are fixed by Lemma lem:phase-error (eps_0, eta < 1 on [t_lo, oo)) and enclosed
      by its bounds (leading term +- arcsin(bound)/pi), and g_a > 0, g_b > 0, g_c > 2 are checked on
      the ball.  So T_gl can be taken to be t_lo (Theorem walls:thm:Y).
  (3) the wall g_b = 1: certified t_- < t_+ with g_b(t_-) < 1 < g_b(t_+), t_+ - t_- <= 2e-9, and on
      the ball [t_-, t_+]: 0 < g_a < 1, g_c > 2, and the value of a - beta - 2 = g_c - 3 at g_b = 1.
  (4) the time t_kappa with kappa = b + 3 (phases of k_y and O(-1)[3]): a certified bracket, and the
      conditions (H), (S) of Theorem walls:thm:geometric at t_kappa rounded to seven decimals.

A comparison that the enclosures do not decide counts as failed.
Run: python -I omega1_cert.py [angles]   (default 10 15 20 25 30 35 40 45; at most 16 processes;
writes output/omega1_cert.txt and output/omega1_cert.json)."""
import sys, os, json, math
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, acb_series, ctx
import walls_entry as we
from walls_entry import PI, eps0, epsm1, etaY, asin_pi
import cubic

O0 = {0: 1}; OM = {-1: 1}; BA = {0: 1, -1: -5, -2: 1}; BB = {1: 1, 0: -5, -1: 1}
OY = {0: 1, -1: -3, -2: 3, -3: -1}          # 3 [O_y]
KY = {0: -2, -2: 3, -3: -1}                 # 3 [k_y]
IY = {0: 1, -1: -15, -2: 6, -3: -1}         # 3 [i^!O_y]

def Zclass(n, z, mk):
    """cubic.Zclass, also for a wide ball z: the truncation order D is the one cubic.Zclass chooses at
    the midpoint of z (its stopping rule compares balls and need not terminate for a wide ball); the
    tail bound of cubic.tail_bound is then evaluated for the ball itself, so the enclosure is
    certified for every z in the ball."""
    if bool(z.real.rad() == 0) and bool(z.imag.rad() == 0):
        return cubic.Zclass(n, z, mk)
    zm = acb(z.real.mid(), z.imag.mid())
    r = n - 1; q = n + 2
    logm = -r * zm.log()
    D = int(3 * float(abs(logm.real.exp()).mid()) ** (1.0 / (n - 1))) + 40
    pi2i = 2 * acb.pi() * acb(0, 1)
    h = acb_series([0, 1], prec=q)
    T = sum(((pi2i * k) * h).exp() * m for k, m in mk.items())
    R = lambda d, hh: (3 * hh - 3 * d).rgamma()
    while True:     # cubic.Zclass at the midpoint
        S = cubic.residue_series(q, R, logm, D, extra=T)
        try:
            tb = cubic.tail_bound(q, logm, D, 'Z', mk=mk)
        except ValueError:
            D += 40; continue
        if tb < arb(2) ** (-ctx.prec // 3) * abs(S).max(arb(2) ** (-ctx.prec // 2)):
            break
        D += 40
    logx = -r * z.log()
    while True:
        try:
            tb = cubic.tail_bound(q, logx, D, 'Z', mk=mk); break
        except ValueError:
            D += 40
    S = cubic.residue_series(q, R, logx, D, extra=T)
    S += acb(arb(0, 1), arb(0, 1)) * tb
    return (2 * acb.pi()) ** (arb(n) / 2) * S

def phase(y, mk, t, lead, err):
    """as walls_entry.Y.phase (Lemma lem:phase-error), with Zclass above."""
    if err is None or not bool(err < 1): return None
    p = Zclass(3, y.z(t), mk).arg() / PI
    ph = p + 2 * round(float(((lead - p) / 2).mid()))
    if not bool(abs(ph - lead) < err): return None
    return ph

def hull(lo, hi):
    return arb((lo + hi) / 2, (hi - lo) / 2 + arb(10) ** (-30))

class Path:
    def __init__(self, thd, t_lo):
        self.y = y = we.Y(thd); self.thd = thd
        self.t_lo = arb(t_lo)
        self.cover = []          # list of (s_lo, s_hi, b(s_hi) ball, Z(O(-1)) at s_hi)
        self.log = {}

    # --- lemma lifts (eps_0, eta < 1 on [t_lo, oo)) ---
    def a(self, t):
        y = self.y
        return phase(y, O0, t, y.r * t + 3 * y.th / (2 * PI), asin_pi(eps0(y.ell(t))))
    def ku(self, mk, t, lead):
        return phase(self.y, mk, t, lead, asin_pi(etaY(1 / t)))
    def al(self, t): return self.ku(BA, t, arb(1) / 3 + 2 * self.y.th / (3 * PI))
    def be(self, t): return self.ku(BB, t, -1 + 2 * self.y.th / (3 * PI))
    def b_lemma(self, t):
        y = self.y
        return phase(y, OM, t, -y.r * t + 3 * y.th / (2 * PI) - arb(3) / 2, asin_pi(epsm1(y.ell(t), y.th)))
    def Zm(self, t):
        return Zclass(3, self.y.z(t), OM)

    def find_t1(self):
        """least t on a 1% grid upward from t_lo with eps_{-1} < 1 and the lower bounds (glued on [t, oo))."""
        y = self.y; t = self.t_lo
        for _ in range(2000):
            em = epsm1(y.ell(t), y.th)
            if bool(em < 1):
                ea, eb = y.e_a(t), y.e_b(t)
                ec = asin_pi(eps0(y.ell(t))) + asin_pi(em)
                if ea is not None and eb is not None:
                    La = y.r * t + y.beta_a - ea; Lb = y.r * t + y.beta_b - eb
                    Lc = 2 * y.r * t + arb(3) / 2 - ec
                    if bool(La > 0) and bool(Lb > 0) and bool(Lc > 2) and bool(etaY(1 / t) < 1):
                        self.log['t1'] = t.str(8, radius=False)
                        self.log['lower_bounds_at_t1'] = [x.str(5, radius=False) for x in (La, Lb, Lc)]
                        self.log['eps_m1_at_t1'] = em.str(5, radius=False)
                        return arb(t.mid())
            t = arb((t * arb('1.01')).mid())
        raise RuntimeError('no t_1')

    def build_cover(self, h0='0.0002'):
        y = self.y
        assert bool(eps0(y.ell(self.t_lo)) < 1) and bool(etaY(1 / self.t_lo) < 1)
        t1 = self.find_t1()
        s = t1; bs = self.b_lemma(s); Zs = self.Zm(s)
        assert bs is not None
        h = arb(h0); n = 0; mins = {'ga': None, 'gb': None, 'gc': None, 'reW': None}
        lead_ok = True
        while bool(s > self.t_lo):
            sl = s - h
            if bool(sl < self.t_lo): sl = self.t_lo
            I = hull(sl, s)
            W = self.Zm(I) / Zs
            ok = bool(W.real > 0)
            if ok:
                bI = bs + W.arg() / PI
                # a, alpha, beta on I: the enclosures of Lemma lem:phase-error themselves (leading
                # term +- arcsin(bound)/pi), which need no evaluation of the charges on the ball
                e0 = asin_pi(eps0(y.ell(I))); et = asin_pi(etaY(1 / I))
                aI = y.r * I + 3 * y.th / (2 * PI) + arb(0, e0.upper())
                alI = arb(1) / 3 + 2 * y.th / (3 * PI) + arb(0, et.upper())
                beI = -1 + 2 * y.th / (3 * PI) + arb(0, et.upper())
                ga, gb, gc = aI - alI, beI - bI, aI - bI
                ok = bool(ga > 0) and bool(gb > 0) and bool(gc > 2)
            if not ok:
                h = h / 2
                if bool(h < arb('1e-9')): raise RuntimeError('cover failed near t = %s' % s.str(8))
                continue
            for k, v in (('ga', ga.lower()), ('gb', gb.lower()), ('gc', gc.lower()), ('reW', (W.real / abs(W)).lower())):
                mins[k] = v if mins[k] is None else mins[k].min(v)
            # point value at sl, by the same continuation
            Zl = self.Zm(sl)
            Wl = Zl / Zs
            assert bool(Wl.real > 0)
            bl = bs + Wl.arg() / PI
            # compare with the lift nearest to the leading term (information only)
            lead = -y.r * sl + 3 * y.th / (2 * PI) - arb(3) / 2
            if abs(float((bl - lead).mid())) >= 1: lead_ok = False
            self.cover.append((sl, s, bs, Zs))
            s, bs, Zs = sl, bl, Zl
            n += 1
            if n % 50 == 0: h = (h * 2).min(arb(h0))
        fm = lambda x: 'none (no interval needed)' if x is None else x.str(5, radius=False)
        self.log['cover'] = dict(t_lo=self.t_lo.str(8, radius=False), t1=t1.str(8, radius=False), intervals=n,
                                 min_ga=fm(mins['ga']), min_gb=fm(mins['gb']),
                                 min_gc=fm(mins['gc']),
                                 min_cos_arg_increment=fm(mins['reW']),
                                 continued_lift_within_1_of_leading_term=lead_ok)
        self.t1 = t1

    def b(self, t):
        """continuous lift of b on a point or ball t inside [t_lo, oo)."""
        if bool(t >= self.t1): return self.b_lemma(t)
        for (sl, sh, bs, Zs) in self.cover:
            if bool(t >= sl) and bool(t <= sh):
                W = self.Zm(t) / Zs
                if not bool(W.real > 0): return None
                return bs + W.arg() / PI
        return None   # straddles two intervals or below t_lo

    def phases(self, t):
        return self.a(t), self.b(t), self.al(t), self.be(t)

    def bisect(self, fun, lo, hi, n=34):
        """fun(lo) < 0 < fun(hi) certified on input; returns a bracket of width (hi-lo)/2^n."""
        for _ in range(n):
            mid = arb(((lo + hi) / 2).mid())
            v = fun(mid)
            if v is None: return None
            if bool(v < 0): lo = mid
            elif bool(v > 0): hi = mid
            else: break
        return arb(lo.mid()), arb(hi.mid())

    def scan_root(self, fun, start, factor='0.995'):
        """downward search from start for a sign change of fun (> 0 at start); bracket then bisection."""
        t = start; v = fun(t)
        if v is None or not bool(v > 0): return None
        hi = t
        while bool(t > self.t_lo):
            t = arb((t * arb(factor)).mid())
            if bool(t < self.t_lo): return None
            v = fun(t)
            if v is None: return None
            if bool(v < 0): return self.bisect(fun, t, hi)
            if bool(v > 0): hi = t
            else: return None
        return None

    def wall_b(self, start):
        res = {}
        br = self.scan_root(lambda t: (lambda p: None if p[1] is None else p[3] - p[1] - 1)(self.phases(t)), start)
        if br is None: res['ok'] = False; res['why'] = 'no bracket'; return res
        lo, hi = br
        T = hull(lo, hi)
        a, b, al, be = self.phases(T)
        if b is None:   # bracket straddles two cover intervals: evaluate on each half
            res['ok'] = False; res['why'] = 'bracket straddles'; return res
        ga, gb, gc = a - al, be - b, a - b
        m = a - be - 2
        res.update(t_lo=lo.str(12, radius=False), t_hi=hi.str(12, radius=False), ga=ga.str(8), gb=gb.str(8),
                   gc=gc.str(8), a_minus_beta_minus_2=m.str(8), margin_mid=float(m.mid()),
                   ga_in_01=bool(ga > 0) and bool(ga < 1), gc_gt_2=bool(gc > 2),
                   gb_lo_lt1=bool(self.phases(lo)[3] - self.phases(lo)[1] < 1),
                   gb_hi_gt1=bool(self.phases(hi)[3] - self.phases(hi)[1] > 1))
        res['ok'] = res['ga_in_01'] and res['gc_gt_2'] and res['gb_lo_lt1'] and res['gb_hi_gt1']
        return res

    def geometric(self, start):
        y = self.y; th = y.th
        ky = lambda t: self.ku(KY, t, arb(7) / 6 + 2 * th / (3 * PI))
        def f(t):
            b = self.b(t)
            return None if b is None else ky(t) - (b + 3)
        res = {}
        br = self.scan_root(lambda t: (lambda v: None if v is None else -v)(f(t)), start)
        if br is None:
            br = self.scan_root(f, start)
        if br is None: res['ok'] = False; res['why'] = 'no time with kappa = b + 3 above t_lo; t_lo is above t_kappa (at 10 and 15 degrees (H) fails at t_kappa, numerically)'; return res
        lo, hi = br
        tg = arb(round(float(((lo + hi) / 2).mid()), 7))
        tg = arb(repr(round(float(((lo + hi) / 2).mid()), 7)))
        a, b, al, be = self.phases(tg)
        k = ky(tg)
        iy = self.ku(IY, tg, arb(1) / 2 + 2 * th / (3 * PI))
        v = Zclass(3, y.z(tg), OY)
        p = v.arg() / PI
        oy = p + 2 * round(float(((k - p) / 2).mid()))
        Hlo = iy.max(al).max(b + 2).max(k - 1).max(a - 1)
        Hhi = a.min(k).min(b + 3).min(be + 2)
        H = bool(Hlo < Hhi) and bool(a < k) and bool(a < b + 3)
        S = bool(oy < k) and bool(oy < b + 3) and bool(oy > a)
        res.update(bracket=[lo.str(12, radius=False), hi.str(12, radius=False)], t_g=tg.str(10, radius=False),
                   H=H, S=S, marginS=(k.min(b + 3) - oy).str(6), windowH=(Hhi - Hlo).str(6),
                   glued_on_t_g_oo=bool(tg >= self.t_lo),
                   phases=dict(a=a.str(9), b_plus_3=(b + 3).str(9), alpha=al.str(9), beta_plus_2=(be + 2).str(9),
                               kappa=k.str(9), iota=iy.str(9), omega=oy.str(9)))
        res['ok'] = H and S and res['glued_on_t_g_oo']
        return res

T_LO = {10: '0.95', 15: '0.68', 20: '0.415', 25: '0.366', 30: '0.332', 35: '0.31', 40: '0.288', 45: '0.276'}

def run(thd):
    ctx.prec = 400
    P = Path(thd, T_LO[thd])
    P.build_cover()
    out = {'theta': thd, 'log': P.log}
    Tb = P.y.Tplus('b')     # g_b > 1 on [T_b^+, oo), from the stated bounds
    start = Tb if bool(Tb > P.t1) else P.t1
    out['wall_b'] = P.wall_b(start)
    out['geometric'] = P.geometric(start)
    return out

if __name__ == '__main__':
    angles = [int(x) for x in sys.argv[1:]] or [10, 15, 20, 25, 30, 35, 40, 45]
    with Pool(min(16, len(angles))) as pool:
        rows = pool.map(run, angles)
    txt = ['Canonical natural path of the cubic threefold: lift of phi(O(-1)) by certified continuation',
           '(ball arithmetic in t), the wall g_b = 1 and the geometric point t_kappa.', '']
    for r in rows:
        c = r['log']['cover']
        txt.append('theta = %d: cover of [%s, %s] by %d intervals; on it min g_a = %s, min g_b = %s, min g_c = %s; '
                   'lower bounds at t_1 (g_a, g_b, g_c) = %s; eps_-1(t_1) = %s; continued lift within 1 of the leading term: %s'
                   % (r['theta'], c['t_lo'], c['t1'], c['intervals'], c['min_ga'], c['min_gb'], c['min_gc'],
                      ', '.join(r['log']['lower_bounds_at_t1']), r['log']['eps_m1_at_t1'],
                      c['continued_lift_within_1_of_leading_term']))
        w = r['wall_b']
        if 't_lo' in w:
            txt.append('  g_b = 1: [t_-, t_+] = [%s, %s]; on it g_a = %s, g_c = %s, a - beta - 2 = %s; certified: %s'
                       % (w['t_lo'], w['t_hi'], w['ga'], w['gc'], w['a_minus_beta_minus_2'], w['ok']))
        else:
            txt.append('  g_b = 1: not certified (%s)' % w.get('why', ''))
        g = r['geometric']
        if 't_g' in g:
            txt.append('  kappa = b + 3: bracket [%s, %s]; at t_g = %s: (H) %s (window %s), (S) %s (margin %s); certified: %s'
                       % (g['bracket'][0], g['bracket'][1], g['t_g'], g['H'], g['windowH'], g['S'], g['marginS'], g['ok']))
            txt.append('    phases at t_g: ' + ', '.join('%s = %s' % kv for kv in g['phases'].items()))
        else:
            txt.append('  geometric point: not certified (%s)' % g.get('why', ''))
    os.makedirs(os.path.join(HERE, 'output'), exist_ok=True)
    open(os.path.join(HERE, 'output', 'omega1_cert.txt'), 'w').write('\n'.join(txt) + '\n')
    json.dump(rows, open(os.path.join(HERE, 'output', 'omega1_cert.json'), 'w'), indent=1)
    print('\n'.join(txt))
