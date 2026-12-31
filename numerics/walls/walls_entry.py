# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Sharp entry times along the natural glued paths (Theorem walls:thm:Y-entry and
Theorem wallsX:thm:entry).

The sharp criterion (Proposition walls:prop:sharp) replaces the thresholds 2 of Proposition
prop:entry-criterion by 1.  For the cubic threefold Y and the path with n_a = n_b = 0 only the
gaps g_a = phi(O) - phi(i^!O) and g_b = phi(i^*O(-1)) - phi(O(-1)) matter, and the entry time is
t_sharp = sup{t : min(g_a, g_b)(t) <= 1}.  This script

  (1) evaluates the error bounds of Lemmas lem:exc-error and lem:atom-error of the supplement, as stated
      there (M = 1.061; eta = 0.0330 t^(-2/3) + 0.00505 t^(-4/3); fourfold constants likewise);
  (2) computes T_plus (g > 1 certified for all t >= T_plus) and T_minus (g <= 1 certified at
      T_minus) from the bounds alone;
  (3) certifies point values of g_a, g_b by ball arithmetic (cubic.Zclass), the integer lifts being
      fixed by Lemma lem:phase-error wherever the error bounds are < 1, and brackets the root of
      g_a = 1 to 1e-9;
  (4) certifies g_a' > 0 on [T_mon, oo) by Cauchy estimates for the error terms on discs (so the
      root is unique and transversal when T_mon <= t_lo);
  (5) checks g_b > 1 at and after the root, and the scaling r t_sharp = 4/3 - 5 theta/(6 pi) + delta;
  (6) fourfold: T_plus with threshold 1 for the six gaps (n = 0), from the bounds alone.

All comparisons are made on arb balls; a comparison that cannot be decided counts as failed.
Run: python -I walls_entry.py   (writes output/walls_entry.txt, output/walls_entry.json)."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import acb, arb, ctx
import cubic

ctx.prec = 400
PI = arb.pi()
deg = lambda d: PI * arb(d) / 180
Q = lambda s: arb(s)                     # decimal string -> ball
M_Y = Q('1.061'); K1Y = Q('0.0330'); K2Y = Q('0.00505')
SQ3 = arb(3).sqrt()

# ---- error bounds of the supplement, as stated-----------------------------------------------------
def eps0(ell):
    return M_Y / (2 * ell) + 1 / (16 * ell) + M_Y / (32 * ell * ell)

def epsm1(ell, thp):
    """bound for 1 + E at lambda = ell e^{i(pi - thp)}, 0 < thp <= pi/2: c = sin, g = sin^(3/2)."""
    c = thp.sin(); g = c ** (arb(3) / 2)
    return M_Y / (2 * c * c * ell) + 1 / (16 * g * c * ell) + M_Y / (32 * g * c * c * ell * ell)

def etaY(x):
    """bound for |eta_v| at |z| = x (t = 1/x)."""
    return K1Y * x ** (arb(2) / 3) + K2Y * x ** (arb(4) / 3)

def asin_pi(x):
    return x.asin() / PI if bool(x < 1) else None

def bisect_first(fun, lo, hi, iters=70):
    """least t in [lo, hi] (up to 2^-iters) with fun(t) True; fun is monotone False -> True."""
    if not fun(hi): return None
    if fun(lo): return lo
    for _ in range(iters):
        mid = (lo + hi) / 2
        if fun(mid): hi = mid
        else: lo = mid
    return hi

class Y:
    def __init__(self, thd, na=0, nb=0):
        self.thd = thd; self.th = th = deg(thd)
        self.r = 6 * SQ3 * th.sin() / PI
        self.beta_a = 5 * th / (6 * PI) - arb(1) / 3 + 2 * na
        self.beta_b = arb(1) / 2 - 5 * th / (6 * PI) + 2 * nb
        self.na, self.nb = na, nb
    def ell(self, t): return 3 * SQ3 * t
    def e_a(self, t):
        x = asin_pi(eps0(self.ell(t))); y = asin_pi(etaY(1 / t))
        return None if x is None or y is None else x + y
    def e_b(self, t):
        x = asin_pi(epsm1(self.ell(t), self.th)); y = asin_pi(etaY(1 / t))
        return None if x is None or y is None else x + y
    def Tplus(self, which, thr=1):
        beta, err = (self.beta_a, self.e_a) if which == 'a' else (self.beta_b, self.e_b)
        def ok(t):
            e = err(t)
            return e is not None and bool(self.r * t + beta - e > thr)
        return bisect_first(ok, arb(1) / 50, arb(10) ** 5)
    def Tminus(self, which, thr=1):
        beta, err = (self.beta_a, self.e_a) if which == 'a' else (self.beta_b, self.e_b)
        def fails(t):
            e = err(t)
            return e is not None and bool(self.r * t + beta + e <= thr)
        Tp = self.Tplus(which, thr)
        lo = arb(1) / 50
        # fails is monotone (True ... False) where the bounds are finite; find the first t with a finite
        # bound, then bisect for the last failing time
        t0 = bisect_first(lambda t: err(t) is not None, lo, Tp)
        if t0 is None or not fails(t0): return None
        hi = Tp
        for _ in range(60):
            mid = (t0 + hi) / 2
            if fails(mid): t0 = mid
            else: hi = mid
        return t0
    # ---- certified point values -----------------------------------------------------------
    def z(self, t):
        return acb(self.th.cos(), self.th.sin()) / t
    def phase(self, mk, t, lead, err):
        """certified phi = lift of arg Z / pi with |phi - lead| <= err < 1/2 + ...; needs err < 1."""
        if err is None or not bool(err < 1): return None
        v = cubic.Zclass(3, self.z(t), mk)
        p = v.arg() / PI
        # the lift is the unique p + 2m within err of lead (Lemma lem:phase-error)
        m = ((lead - p) / 2).mid()
        m = int(m.floor().unique_fmpz()) if False else round(float(m))
        ph = p + 2 * m
        assert bool(abs(ph - lead) < err + arb(10) ** (-20)), (ph, lead, err)
        return ph
    def phases(self, t):
        th, r = self.th, self.r
        ex0 = asin_pi(eps0(self.ell(t))); exm = asin_pi(epsm1(self.ell(t), th)); eat = asin_pi(etaY(1 / t))
        a = self.phase({0: 1}, t, r * t + 3 * th / (2 * PI) + 2 * self.na, ex0)
        b = self.phase({-1: 1}, t, -r * t + 3 * th / (2 * PI) - arb(3) / 2 - 2 * self.nb, exm)
        al = self.phase({0: 1, -1: -5, -2: 1}, t, arb(1) / 3 + 2 * th / (3 * PI), eat)
        be = self.phase({1: 1, 0: -5, -1: 1}, t, -1 + 2 * th / (3 * PI), eat)
        return a, b, al, be
    def ga(self, t):
        a, b, al, be = self.phases(t)
        return None if a is None or al is None else a - al
    def gb(self, t):
        a, b, al, be = self.phases(t)
        return None if b is None or be is None else be - b
    def root_a(self, thr=1):
        """bracket [lo, hi] with g_a(lo) < thr < g_a(hi), certified; hi - lo ~ 1e-9."""
        Tp = self.Tplus('a', thr)
        hi = Tp
        lo = None
        t = Tp
        for _ in range(400):
            t = t * arb('0.97')
            g = self.ga(t)
            if g is None: return None
            if bool(g < thr): lo = t; break
            if bool(g > thr): hi = t
            else: return None
        if lo is None: return None
        for _ in range(34):
            mid = (lo + hi) / 2
            mid = arb(mid.mid())
            g = self.ga(mid)
            if bool(g < thr): lo = mid
            elif bool(g > thr): hi = mid
            else: break
        return arb(lo.mid()), arb(hi.mid())
    # ---- monotonicity by Cauchy estimates ---------------------------------------------------
    def Dbound(self, t, s, sp):
        """upper bound for |g_a'(t) - r| (None if the discs leave the domains of the bounds)."""
        th = self.th; ell = self.ell(t)
        if not bool(s < 1) or not bool(sp <= th.sin()): return None
        ang = th + s.asin()
        if bool(ang <= PI / 2):
            supE = eps0(ell * (1 - s))
        elif bool(ang < PI):
            x = eps0(ell * (1 - s)); y = epsm1(ell * (1 - s), PI - ang)
            supE = x.max(y)
        else:
            return None
        e0 = eps0(ell); et = etaY(1 / t)
        if not bool(e0 < 1) or not bool(et < 1): return None
        dE = 3 * SQ3 * supE / (s * ell) / (1 - e0)
        dEta = etaY((1 + sp) / t) / (sp * t) / (1 - et)
        return (dE + dEta) / PI
    def Tmon(self):
        """least t (on the bisection grid) with D(t) < r for the best of a few disc radii; D decreases."""
        best = None
        sp = self.th.sin().min(arb(1) / 2) * arb('0.999')
        for s in ('0.3', '0.4', '0.5', '0.6'):
            s = arb(s)
            def ok(t):
                D = self.Dbound(t, s, sp)
                return D is not None and bool(D < self.r)
            T = bisect_first(ok, arb(1) / 50, arb(10) ** 5, iters=50)
            if T is not None and (best is None or bool(T < best)): best = T
        return best

# ---- fourfold bounds (Lemma lem:exc-error(2), Lemma lem:atom-error), threshold 1 -------------
def X_table(thd, thr=1):
    th = deg(thd)
    c = {-1: -9 * (2 * PI / 3 - th).sin() / PI, 0: 9 * th.sin() / PI, 1: 9 * (PI / 3 - th).sin() / PI}
    def eps(k, t):
        ell = 3 * t
        if k == 0: ck, M1, M2 = arb(1), Q('0.3617'), Q('1.371')
        else: ck, M1, M2 = (PI / 3 + k * th).cos(), Q('0.614'), Q('1.36')
        e = M1 / (3 * ck * ck * ell)
        return M2 / (3 * ck * ck * ell) + e / ck + M2 * e / (3 * ck * ck * ell)
    eta = lambda t: Q('0.01668') / t + Q('0.00158') / (t * t)
    def T(rate, beta, errs):
        def ok(t):
            es = [asin_pi(f(t)) for f in errs]
            return all(e is not None for e in es) and bool(rate * t + beta - sum(es, arb(0)) > thr)
        return bisect_first(ok, arb(1) / 50, arb(10) ** 7)
    res = {}
    for (j, k) in ((-1, 0), (0, 1), (-1, 1)):
        res['c(%d,%d)' % (j, k)] = T(c[k] - c[j], arb(4) * (k - j) / 3, [lambda t, j=j: eps(j, t), lambda t, k=k: eps(k, t)])
    res['a0'] = T(c[0], th / PI - 1, [lambda t: eps(0, t), eta])
    res['a1'] = T(c[1], th / PI - arb(1) / 6, [lambda t: eps(1, t), eta])
    res['b'] = T(-c[-1], -th / PI - arb(2) / 3, [lambda t: eps(-1, t), eta])
    return res

def f(x, d=9):
    return 'n/a' if x is None else x.str(d, radius=False)

if __name__ == '__main__':
    out = []; js = {'Y': {}, 'X': {}}
    out.append('Cubic threefold, natural glued path with n_a = n_b = 0, thresholds 1 (sharp criterion).')
    out.append('columns: theta | T_a^- <= t_sharp-bracket from bounds <= T_a^+ | certified root bracket of g_a = 1 [lo, hi] |'
               ' T_mon | unique | T_b^+ | g_b(lo) | r t_sharp - (4/3 - 5 theta/(6 pi)) | e_a(lo) | old T_a (thr 2)')
    for thd in (15, 20, 25, 30, 40, 45, 50, 60, 70, 75, 80, 85, 89):
        y = Y(thd)
        Tap, Tam, Tbp = y.Tplus('a'), y.Tminus('a'), y.Tplus('b')
        Ta2 = y.Tplus('a', 2)
        rt = y.root_a()
        Tmon = y.Tmon()
        row = {'Ta_plus': f(Tap), 'Ta_minus': f(Tam), 'Tb_plus': f(Tbp), 'Ta_plus_thr2': f(Ta2), 'T_mon': f(Tmon)}
        if rt is not None:
            lo, hi = rt
            uniq = Tmon is not None and bool(Tmon <= lo)
            gb_lo = y.gb(lo)
            gb_ok = (Tbp is not None and bool(Tbp <= lo)) or False
            delta_lo = y.r * lo - (arb(4) / 3 - 5 * y.th / (6 * PI))
            delta_hi = y.r * hi - (arb(4) / 3 - 5 * y.th / (6 * PI))
            ea = y.e_a(lo)
            assert bool(abs(delta_lo) <= ea) and bool(abs(delta_hi) <= ea)
            row.update(root_lo=f(lo, 12), root_hi=f(hi, 12), unique=uniq, gb_at_root=f(gb_lo), gb_gt1_after_root=gb_ok,
                       delta=f(delta_hi, 6), e_a=f(ea, 6), gb_point_gt1=bool(gb_lo > 1) if gb_lo is not None else None)
            out.append('%3d | %s <= . <= %s | [%s, %s] | %s | %s | %s | %s | %s | %s | %s' % (
                thd, f(Tam, 6), f(Tap, 6), f(lo, 12), f(hi, 12), f(Tmon, 6), uniq, f(Tbp, 6), f(gb_lo, 6), f(delta_hi, 6), f(ea, 6), f(Ta2, 6)))
        else:
            out.append('%3d | %s <= . <= %s | no certified root | %s | - | %s | - | - | - | %s' % (thd, f(Tam, 6), f(Tap, 6), f(Tmon, 6), f(Tbp, 6), f(Ta2, 6)))
        js['Y'][thd] = row
        print(out[-1], flush=True)
    out.append('')
    out.append('Small angles: r t_sharp -> 4/3 (n_a = 0); from the bounds alone, r T_a^+ and r T_a^-:')
    for thd in ('5', '2', '1', '0.5', '0.1', '0.01'):
        y = Y(arb(thd))
        Tap, Tam = y.Tplus('a'), y.Tminus('a')
        out.append('  theta = %s deg: r T_a^- = %s, r T_a^+ = %s, 4/3 - 5 theta/(6 pi) = %s' % (
            thd, f(y.r * Tam, 8) if Tam is not None else 'n/a', f(y.r * Tap, 8), f(arb(4) / 3 - 5 * y.th / (6 * PI), 8)))
        print(out[-1], flush=True)
    out.append('')
    out.append('Cubic fourfold, natural glued path, all integers 0, threshold 1: T_plus for the six gaps and their maximum;')
    out.append('in brackets the maximum for threshold 2 (Theorem thm:entry-explicit).')
    out.append('theta | c(-1,0) | c(0,1) | c(-1,1) | a0 | a1 | b | max | [max thr 2]')
    for thd in (2, 5, 10, 15, 20, 25, 28):
        r1 = X_table(thd, 1); r2 = X_table(thd, 2)
        mx = lambda r: max((v for v in r.values()), key=lambda v: float(v.mid()))
        js['X'][thd] = {k: f(v) for k, v in r1.items()}
        out.append('%3d | %s | %s | %s | %s | %s | %s | %s | [%s]' % (
            thd, f(r1['c(-1,0)'], 5), f(r1['c(0,1)'], 5), f(r1['c(-1,1)'], 5), f(r1['a0'], 5), f(r1['a1'], 5), f(r1['b'], 5),
            f(mx(r1), 6), f(mx(r2), 6)))
        print(out[-1], flush=True)
    os.makedirs(os.path.join(HERE, 'output'), exist_ok=True)
    with open(os.path.join(HERE, 'output', 'walls_entry.txt'), 'w') as fh:
        fh.write('\n'.join(out) + '\n')
    with open(os.path.join(HERE, 'output', 'walls_entry.json'), 'w') as fh:
        json.dump(js, fh, indent=1)
