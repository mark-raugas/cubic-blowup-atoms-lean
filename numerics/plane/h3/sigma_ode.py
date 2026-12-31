# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The sigma-equation of the zero-block coefficients of Bl_P X (exact, sympy) and its hypergeometric structure.

1. Apply the GKZ operators P1, P2 and n (lemma lem:blpl-H0) in the coordinates (w, sigma), y1 = w, y2 = sigma w^2,
   th1 = th_w - 2 th_s, th2 = th_s (th_s = sigma d/dsigma at fixed w), to G = sum_{k=1}^{K} a_k(sigma) w^-k and
   read off the coefficients of w^1, w^0, w^-1, w^-2.  Eliminate a_2 between n[w^0] and P1[w^-1]:
   the equation D a_1 = 0, D = 27 th (th^2 - 1/9) - 64 sigma (th + 1/2)^3.
2. D in x = 64 sigma/27 is the hypergeometric operator th(th - 1/3)(th + 1/3) - x (th + 1/2)^3: Riemann scheme,
   Frobenius solutions f_e = x^e 3F2, Clausen f_e = y_e'^2 with y_- = x^{-1/6} 2F1(1/12,1/12;2/3;x),
   y_+ = x^{1/6} 2F1(5/12,5/12;4/3;x), f_0 = y_- y_+ (checked numerically to 50 digits); t = y_+/y_- at x = 1;
   the x = 1 connection coefficients and t2/t1 = cot(pi/12)^2 = (2 + sqrt 3)^2.
3. (exact) D is the symmetric square of the Gauss operator L2 = th^2 - 1/36 - x (th + 1/4)^2 annihilating y_- and y_+:
   the third-order operator annihilating all products of solutions of L2 equals D up to a left factor, so
   y_- y_+ solves D.
Output: output/sigma_ode.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
import sympy as sp
import mpmath as mp

out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); out.append(s)

w, s = sp.symbols('w sigma', positive=True)
K = 6
a = [None] + [sp.Function('a%d' % k)(s) for k in range(1, K + 1)]
G = sum(a[k] * w ** (-k) for k in range(1, K + 1))
thw = lambda f: sp.expand(w * sp.diff(f, w))
ths = lambda f: sp.expand(s * sp.diff(f, s))
th2 = ths
th1 = lambda f: sp.expand(thw(f) - 2 * ths(f))
y1 = w; y2 = s * w ** 2
def P1(f):
    g = th1(f); g3 = th1(th1(g))
    h = th1(f) - th2(f); h = th1(h) + 2 * th2(h) + h
    return sp.expand(g3 - y1 * h)
def P2(f):
    g = th2(th2(th2(th2(f) - th1(f))))
    h = th1(f) + 2 * th2(f) + 2 * f; h = th1(h) + 2 * th2(h) + h
    return sp.expand(g - y2 * h)
def nop(f):
    t1f = th1(f); t2f = th2(f)
    q = 3 * th1(t1f) - 6 * th1(t2f) + 4 * th2(t2f)
    return sp.expand(-th2(q) + 3 * y1 * th2(t1f - t2f) + 8 * y2 * (th1(f) + 2 * th2(f) + f))
def coeff(e, m):
    return sp.simplify(sp.Poly(sp.expand(e * w ** K), w).coeff_monomial(w ** (m + K)))
E1, E2, En = P1(G), P2(G), nop(G)
for name, E in (('P1', E1), ('P2', E2), ('n', En)):
    for m in (2, 1, 0, -1):
        say('%s [w^%d] =' % (name, m), sp.factor(coeff(E, m)))
# elimination: n[w^0] gives a2 = -3 th(1 + 3 th) a1 / (8 sigma); insert in P1[w^-1]
Th = lambda f, k=1: f if k == 0 else Th(sp.expand(s * sp.diff(f, s)), k - 1)
a1 = a[1]
a2expr = sp.expand(-3 * (Th(a1) + 3 * Th(a1, 2)) / (8 * s))
chk = sp.simplify(coeff(En, 0).subs(a[2], a2expr).doit())
say('n[w^0] with a2 = -3 th(1+3th) a1/(8 sigma):', chk)
p1 = coeff(E1, -1).subs(a[2], a2expr).doit()
p1 = sp.expand(sp.simplify(p1 * 8 * s))
Dop = sp.expand(27 * (Th(a1, 3) - Th(a1) / 9) - 64 * s * (Th(a1, 3) + sp.Rational(3, 2) * Th(a1, 2) + sp.Rational(3, 4) * Th(a1) + a1 / 8))
ratio = sp.simplify(p1 / Dop)
say('8 sigma P1[w^-1] after elimination  /  D a1  =', ratio)
say('so  D a1 = 0,  D = 27 th (th^2 - 1/9) - 64 sigma (th + 1/2)^3  (th = sigma d/dsigma)')
# a3 from P2[w^-1]
say('P2[w^-1]: 2 sigma a3 = th^3 (3 th + 1) a1 (not needed for D)')

# ---------- 2. hypergeometric structure ---------------------------------------------------------------------------
mp.mp.dps = 50
x = mp.mpf('0.37')
third = mp.mpf(1) / 3
f = {-1: x ** (-third) * mp.hyp3f2(mp.mpf(1) / 6, mp.mpf(1) / 6, mp.mpf(1) / 6, third, 2 * third, x),
     0: mp.hyp3f2(0.5, 0.5, 0.5, 2 * third, 4 * third, x),
     1: x ** third * mp.hyp3f2(mp.mpf(5) / 6, mp.mpf(5) / 6, mp.mpf(5) / 6, 4 * third, 5 * third, x)}
ym = x ** (-mp.mpf(1) / 6) * mp.hyp2f1(mp.mpf(1) / 12, mp.mpf(1) / 12, 2 * third, x)
yp = x ** (mp.mpf(1) / 6) * mp.hyp2f1(mp.mpf(5) / 12, mp.mpf(5) / 12, 4 * third, x)
say('Clausen at x = 0.37: f_- - y_-^2 =', mp.nstr(f[-1] - ym ** 2, 3), '; f_+ - y_+^2 =', mp.nstr(f[1] - yp ** 2, 3),
    '; f_0 - y_- y_+ =', mp.nstr(f[0] - ym * yp, 3))
# D f_e = 0 in sigma (numerical derivative check)
for e, fe in ((-1, lambda X: X ** (-third) * mp.hyp3f2(mp.mpf(1) / 6, mp.mpf(1) / 6, mp.mpf(1) / 6, third, 2 * third, X)),
              (0, lambda X: mp.hyp3f2(0.5, 0.5, 0.5, 2 * third, 4 * third, X)),
              (1, lambda X: X ** third * mp.hyp3f2(mp.mpf(5) / 6, mp.mpf(5) / 6, mp.mpf(5) / 6, 4 * third, 5 * third, X))):
    sg = mp.mpf('0.15'); h = lambda S: fe(64 * S / 27)
    d = [mp.diff(h, sg, k) for k in range(4)]
    th1v = sg * d[1]; th2v = sg * d[1] + sg ** 2 * d[2]; th3v = sg * d[1] + 3 * sg ** 2 * d[2] + sg ** 3 * d[3]
    val = 27 * (th3v - th1v / 9) - 64 * sg * (th3v + 1.5 * th2v + 0.75 * th1v + d[0] / 8)
    say('D f_%+d at sigma = 0.15:' % e, mp.nstr(val, 3))
G_ = mp.gamma; F = mp.mpf
A_m = G_(2 * third) * G_(F(1) / 2) / G_(F(7) / 12) ** 2; B_m = G_(2 * third) * G_(-F(1) / 2) / G_(F(1) / 12) ** 2
A_p = G_(4 * third) * G_(F(1) / 2) / G_(F(11) / 12) ** 2; B_p = G_(4 * third) * G_(-F(1) / 2) / G_(F(5) / 12) ** 2
t1 = A_p / A_m; t2 = B_p / B_m
say('x = 1: y_-+ = A_-+ u_0 + B_-+ u_1/2;  t1 = A_+/A_- = t(1) =', mp.nstr(t1, 30), '; t2 = B_+/B_- =', mp.nstr(t2, 30))
say('t2/t1 =', mp.nstr(t2 / t1, 30), '; (2 + sqrt3)^2 =', mp.nstr((2 + mp.sqrt(3)) ** 2, 30))
xs = mp.mpf(1) - mp.mpf(10) ** -12
tt = (xs ** (F(1) / 6) * mp.hyp2f1(F(5) / 12, F(5) / 12, 4 * third, xs)) / (xs ** (-F(1) / 6) * mp.hyp2f1(F(1) / 12, F(1) / 12, 2 * third, xs))
say('t(1 - 1e-12) =', mp.nstr(tt, 20))
rex = -A_m * B_m / (A_p * B_p); sex = -rex * (t1 + t2) / mp.sqrt(3)
say('Conjecture C constants: r = kappa_+/kappa_- =', mp.nstr(rex, 30), '; s = kappa_0/(-i kappa_-) =', mp.nstr(sex, 30))
say('isotropy 3 s^2 + 16 r =', mp.nstr(3 * sex ** 2 + 16 * rex, 5))
say('|r| t1^2 =', mp.nstr(abs(rex) * t1 ** 2, 30), '; (2 - sqrt3)^2 =', mp.nstr((2 - mp.sqrt(3)) ** 2, 30), '(< 1: Gram_22 > 0 on [0, t1])')
# ---------- 3. D = Sym^2 of the Gauss operator (exact) -------------------------------------------------------------
X_ = sp.symbols('x', positive=True); F_ = sp.Function('F')
th = lambda g: sp.expand(X_ * sp.diff(g, X_))
yv = F_(X_)
L2 = sp.expand(th(th(yv)) - yv / 36 - X_ * (th(th(yv)) + th(yv) / 2 + yv / 16))
A2 = sp.simplify(L2.coeff(sp.Derivative(yv, (X_, 2))))
pa = sp.simplify(L2.coeff(sp.Derivative(yv, X_)) / A2); qb = sp.simplify((L2 - A2 * sp.Derivative(yv, (X_, 2)) - L2.coeff(sp.Derivative(yv, X_)) * sp.Derivative(yv, X_)).subs(yv, 1) / A2)
# y'' + pa y' + qb y = 0  =>  w = y1 y2 solves w''' + 3 pa w'' + (2 pa^2 + pa' + 4 qb) w' + (4 pa qb + 2 qb') w = 0
wv = sp.Function('W')(X_)
sym2 = (sp.diff(wv, X_, 3) + 3 * pa * sp.diff(wv, X_, 2) + (2 * pa**2 + sp.diff(pa, X_) + 4 * qb) * sp.diff(wv, X_)
        + (4 * pa * qb + 2 * sp.diff(qb, X_)) * wv)
Dx = sp.expand(th(th(th(wv))) - th(wv) / 9 - X_ * (th(th(th(wv))) + sp.Rational(3, 2) * th(th(wv)) + sp.Rational(3, 4) * th(wv) + wv / 8))
lead = sp.simplify(Dx.coeff(sp.Derivative(wv, (X_, 3))))
diffop = sp.simplify(sp.expand(Dx / lead - sym2))
say('Sym^2 of L2 = th^2 - 1/36 - x(th + 1/4)^2 minus D/(leading coefficient):', diffop)
assert diffop == 0
with open(os.path.join(HERE, 'output', 'sigma_ode.txt'), 'w') as fh: fh.write('\n'.join(out) + '\n')
