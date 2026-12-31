# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Independent check (not used in the text): different method from the certificates in ..
# independent check of a31_loop_sign.py: numpy tracking of the xi_+ track on s = r0 e^{-2 pi i a}; rigorous part by a
# Krawczyk test in mpmath interval arithmetic (rectangular complex intervals, hand-written), then
# interval enclosure of f'(a) = Im(u' e^{-i psi}), u' = 2 pi i s P_s / P_lam, on each arc.
import numpy as np
from mpmath import iv, mpf
iv.prec = 120
N = 200000; r0 = 1e-4; psi = np.pi/12
def P(s): return [1, -16*s, 96*s**2+8, -(256*s**3+933*s), 256*s**4-4696*s**2+16, 432*s**3-6264*s, -972*s**2, 729*s**3-11664*s]
# names at r0
s = 1e-7; r = np.roots(P(s)); up = [v for v in r if v.imag > 1e-9]; xp = min(up, key=abs)
cur = xp
def tr(cur, s):
    r = np.roots(P(s)); d = np.abs(r - cur); j = np.argsort(d); assert d[j[1]] > 5*d[j[0]]; return r[j[0]]
for sv in np.geomspace(1e-7, r0, 20000): cur = tr(cur, sv)
fvals = []; cents = []
for k in range(N):
    a = (k + 0.5)/N; sv = r0*np.exp(-2j*np.pi*a); cur = tr(cur, sv); cents.append(cur)
    fvals.append((cur*np.exp(-1j*psi)).imag)
fvals = np.array(fvals)
chg = np.where(np.diff(np.sign(fvals)) != 0)[0]
print('numpy: sign changes of f at arc midpoints:', chg, ' a ~', (chg + 1)/N)
# complex interval arithmetic on pairs (re, im) of iv.mpf
class C:
    def __init__(s, re, im=0): s.re = iv.mpf(re); s.im = iv.mpf(im)
    def __neg__(s): return C(-s.re, -s.im)
    def __add__(s, o): o = cc(o); return C(s.re + o.re, s.im + o.im)
    __radd__ = __add__
    def __sub__(s, o): o = cc(o); return C(s.re - o.re, s.im - o.im)
    def __rsub__(s, o): return cc(o) - s
    def __mul__(s, o): o = cc(o); return C(s.re*o.re - s.im*o.im, s.re*o.im + s.im*o.re)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = cc(o); d = o.re*o.re + o.im*o.im
        assert d.a > 0
        return C((s.re*o.re + s.im*o.im)/d, (s.im*o.re - s.re*o.im)/d)
def cc(x):
    if isinstance(x, C): return x
    if isinstance(x, complex): return C(iv.mpf(x.real), iv.mpf(x.imag))
    return C(iv.mpf(x), iv.mpf(0))
def horner(cs, z):
    v = cc(0)
    for c in cs: v = v*z + c
    return v
def coeffsC(s):
    return [cc(1), -16*s, 96*s*s + 8, -(256*s*s*s + 933*s), 256*s*s*s*s - 4696*s*s + 16, 432*s*s*s - 6264*s, -972*s*s, 729*s*s*s - 11664*s]
def dlam(s): cs = coeffsC(s); return [c*(7 - i) for i, c in enumerate(cs[:-1])]
def ds(s): return [cc(0), cc(-16), 192*s, -(768*s*s + 933), 1024*s*s*s - 9392*s, 1296*s*s - 6264, -1944*s, 2187*s*s - 11664]
PI = iv.pi
def sbox(k):
    a = iv.mpf([mpf(k)/N, mpf(k + 1)/N])
    return C(r0*iv.cos(2*PI*a), -r0*iv.sin(2*PI*a))
def inside(A, B):  # A strictly inside B
    return B.re.a < A.re.a and A.re.b < B.re.b and B.im.a < A.im.a and A.im.b < B.im.b
def krawczyk(k, m, rad):
    S = sbox(k); mC = cc(complex(m)); X = C(iv.mpf([m.real - rad, m.real + rad]), iv.mpf([m.imag - rad, m.imag + rad]))
    a = (k + 0.5)/N; sm = r0*np.exp(-2j*np.pi*a)
    Y = 1/np.polyval(np.polyder(np.poly1d(P(sm))), m); Yc = cc(complex(Y))
    K = mC - Yc*horner(coeffsC(S), mC) + (cc(1) - Yc*horner(dlam(S), X))*(X - mC)
    return inside(K, X), X, S
k1, k2 = chg[0] - 60, chg[0] + 60
fmax = -1e9; rot = cc(complex(np.exp(-1j*psi)))
for k in range(k1, k2 + 1):
    ok, X, S = krawczyk(k, cents[k], 2e-5)
    assert ok, 'Krawczyk failed at %d' % k
    du = cc(complex(0, 2))*PI*S*horner(ds(S), X)/horner(dlam(S), X)
    fp = (du*rot).im
    fmax = max(fmax, float(fp.b))
    if k in (k1, k2): print('  arc %d: f(X) in [%s, %s]' % (k, float((X*rot).im.a), float((X*rot).im.b)))
print("Krawczyk boxes (radius 2e-5) verified on arcs [%d, %d]; max f' upper bound = %.6f" % (k1, k2, fmax))
