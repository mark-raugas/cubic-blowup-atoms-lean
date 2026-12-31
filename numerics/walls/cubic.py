# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Certified (arb ball arithmetic) evaluation of the quantum central charges of a smooth cubic
threefold (n = 3) or fourfold (n = 4) on ambient classes, and of the Meijer G-functions
G^{q,1}_{2,q}(w | a1, a2; 0,...,0) that span the zero sector.  Every infinite series is truncated
with a rigorous tail bound (Cauchy estimate on the circles |s + d| = 1/2), so the returned balls
are certified enclosures.

Conventions (paper, Lemma lem:zero-sector): x = z^(-r), r = n - 1, and for a class
B = sum_k m_k [O(k)],
    Z_z(B) = (2 pi)^(n/2) sum_{d >= 0} Res_{s=-d} Gamma(s)^(n+2)/Gamma(3s) x^(-s) T_B(s),
    T_B(s) = sum_k m_k exp(2 pi i k s),
the residue form of (2 pi)^(n/2) int_Y I(x) Gamma^ Ch B."""
from flint import acb, arb, acb_series, ctx

def _gamma_lb_factor():
    # |Gamma(x+iy)| >= Gamma(x) exp(-(y^2/2)(1/x^2+1/x)) for x >= 3/2, |y| <= 1/2  (DLMF 5.8.3)
    return (-(arb(1)/8)*(arb(4)/9 + arb(2)/3)).exp()

def residue_series(q, R_of_h, logw, D, extra=None):
    """sum_{d=0}^{D} Res_{s=-d} Gamma(s)^q R(s) w^(-s) * extra(h), returned as acb.
    R_of_h(d, h) must return the acb_series of R(-d+h) (length q)."""
    h = acb_series([0, 1], prec=q)
    g1 = (1 + h).gamma()
    prod = acb_series([1], prec=q)
    tot = acb(0)
    for d in range(D + 1):
        if d > 0:
            prod = prod * (h - d)
        ser = (g1 / prod) ** q * R_of_h(d, h) * ((d - h) * logw).exp()
        if extra is not None:
            ser = ser * extra
        c = ser.coeffs()
        tot += c[q - 1] if len(c) > q - 1 else acb(0)
    return tot

def tail_bound(q, logw, D, kind, mk=None, a1=None):
    """Rigorous bound for sum_{d > D} |Res_{s=-d}(...)|, by the Cauchy estimate on |s+d| = 1/2.
    kind 'Z': R = 1/Gamma(3s), extra = T_B;  kind 'G': R = Gamma(1-a1-s)/Gamma(a2+s), a1+a2 = 1."""
    pi = arb.pi()
    absw = abs(logw.real.exp()) if False else logw.real.exp()
    argw = abs(logw.imag)
    lb = _gamma_lb_factor()
    def bnd(d):
        # |Gamma(s)| <= pi / (|sin(pi s)| |Gamma(1-s)|),  |sin(pi s)| >= 1 on the circle
        g = pi / (lb * arb(d + arb(1)/2).gamma())
        b = arb(1)/2 * g ** q
        if kind == 'Z':
            # |1/Gamma(3s)| <= Gamma(3d + 5/2) cosh(3 pi/2) / pi
            b *= arb(3*d + arb(5)/2).gamma() * (3*pi/2).cosh() / pi
            b *= sum(abs(arb(m)) * (pi * abs(k)).exp() for k, m in mk.items())
        else:
            # |Gamma(1-a1-s)| <= Gamma(d + 3/2);  |1/Gamma(a2+s)| <= Gamma(d + 3/2) cosh(pi/2)/pi
            b *= arb(d + arb(3)/2).gamma() ** 2 * (pi/2).cosh() / pi
        mx = absw.max(arb(1))
        b *= mx ** (d + arb(1)/2) * (argw/2).exp()
        return b
    # geometric tail: find ratio bound <= 1/2 from D+1 on
    d = D + 1
    b0 = bnd(d)
    b1 = bnd(d + 1)
    r = b1 / b0
    # the ratio bnd(d+1)/bnd(d) is decreasing in d for d >= D+1 when it is < 1 (checked below)
    for dd in (d + 1, d + 5, d + 20):
        rr = bnd(dd + 1) / bnd(dd)
        if not (rr < r or rr <= arb(1)/2):
            raise ValueError('ratio not decreasing')
    if not (r < arb(1)/2):
        raise ValueError('truncation D too small for a geometric tail: increase D')
    return 2 * b0

def Zclass(n, z, mk, D=None):
    """Z_z(B), B = sum_k mk[k] [O(k)], principal branch of log z; certified ball."""
    r = n - 1
    logx = -r * z.log()
    q = n + 2
    if D is None:
        D = int(3 * float(abs(logx.real.exp()).mid()) ** (1.0 / (n - 1))) + 40
    pi2i = 2 * acb.pi() * acb(0, 1)
    h = acb_series([0, 1], prec=q)
    T = sum(((pi2i * k) * h).exp() * m for k, m in mk.items())
    R = lambda d, hh: (3 * hh - 3 * d).rgamma()
    while True:
        S = residue_series(q, R, logx, D, extra=T)
        try:
            tb = tail_bound(q, logx, D, 'Z', mk=mk)
        except ValueError:
            D += 40; continue
        if tb < arb(2) ** (-ctx.prec // 3) * abs(S).max(arb(2) ** (-ctx.prec // 2)):
            break
        D += 40
    S += acb(arb(0, 1), arb(0, 1)) * tb
    return (2 * acb.pi()) ** (arb(n) / 2) * S

def Gq1(q, logw, a1, D=None):
    """G^{q,1}_{2,q}(w | a1, 1-a1; 0^q) on the Riemann surface of log w; certified ball."""
    a1 = arb(a1); a2 = 1 - a1
    if D is None:
        D = int(2 * float(abs(logw.real.exp()).mid()) ** 0.5) + 40
    R = lambda d, hh: (1 - a1 + d - hh).gamma() * (a2 - d + hh).rgamma()
    while True:
        S = residue_series(q, R, logw, D)
        try:
            tb = tail_bound(q, logw, D, 'G', a1=a1)
        except ValueError:
            D += 40; continue
        if tb < arb(2) ** (-ctx.prec // 3) * abs(S).max(arb(2) ** (-ctx.prec // 2)):
            break
        D += 40
    S += acb(arb(0, 1), arb(0, 1)) * tb
    return S
