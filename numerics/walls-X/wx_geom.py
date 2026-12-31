# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Geometric points on natural glued paths of the cubic fourfold (Theorem wallsX:thm:reach).

For an angle theta and a rational time t_* this script certifies, in ball arithmetic:

(K)  the conditions under which the natural glued path with suitable lifts is, at t_*, a rotation of
     a condition tau_s * nu glued from the Kuznetsov decomposition in which O(-1)[4] and all
     skyscrapers are stable (Proposition wallsX:prop:geometric);
(P)  the inequalities at t_* which, with the error bounds of the supplement (Lemmas lem:exc-error(2),
     lem:atom-error) and the monotonicity of the leading phases, keep the path glued from D_theta
     for every t >= t_* (Proposition wallsX:prop:persist, through Lemma wallsX:lem:from-tstar:
     (a) and the lower end of J on the P-side, (b), (c) as gaps of the lifted phases P_k).

Frame.  alpha = 1/8, Y = 2 alpha^2 + 7/8 = 29/32, tau = Phi^* sigma_alpha, so
Z_tau(lambda_1) = -3 - iY, Z_tau(lambda_2) = 3 - iY, Z_tau(K^x) = 6 (phase 2).  M_t is the real-linear
map with M_t Z_t = Z_tau on A_2, W_k = M_t Z_t(O(k)), and a_k = arg(W_k)/pi in (-1, 1].
eps7 = arctan(Y/7)/pi (valid for every smooth X), eps3 = arctan(Y/3)/pi (X with K_num = A_2 + A_2^perp).

Run:  python -I wx_geom.py     (writes output/wx_geom.txt; about 1 minute)"""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'walls'))
from flint import acb, arb, ctx, fmpq
import cubic

PI = lambda: arb.pi()
YQ = fmpq(29, 32)

def Y():
    return arb(29) / 32

# classes in the basis [O(k)]  (g4_classes.py):  3 lambda_1 = J_0 = Omega^2(2) - O(-1),  3 lambda_2 = iota^! O
L1x3 = {0: 15, 1: -6, 2: 1, -1: -1}
L2x3 = {0: 1, -3: -1, -2: 6, -1: -15}

def zt(thd, t):
    th = PI() * thd / 180
    return acb(th.cos(), th.sin()) / t, th

def charges(thd, t):
    z, th = zt(thd, t)
    ZO = {k: cubic.Zclass(4, z, {k: 1}) for k in (-1, 0, 1)}
    Z1 = cubic.Zclass(4, z, L1x3) / 3
    Z2 = cubic.Zclass(4, z, L2x3) / 3
    return ZO, Z1, Z2, th

def frame(Z1, Z2):
    """M with M Z1 = -3 - iY, M Z2 = 3 - iY (real-linear), as a function on acb; and det."""
    a, b, c, d = Z1.real, Z2.real, Z1.imag, Z2.imag          # columns Z1, Z2
    det = a * d - b * c
    # inverse of [[a, b], [c, d]] is 1/det [[d, -b], [-c, a]];  B = [[-3, 3], [-Y, -Y]]
    y = Y()
    m11 = (-3 * d + 3 * (-c)) / det; m12 = (-3 * (-b) + 3 * a) / det
    m21 = (-y * d - y * (-c)) / det; m22 = (-y * (-b) - y * a) / det
    def M(w):
        return acb(m11 * w.real + m12 * w.imag, m21 * w.real + m22 * w.imag)
    return M, det

def argpi(w):
    return w.arg() / PI()

def asin_pi(x):
    return x.asin() / PI()

def eps_exc(thd, t):
    """the bounds eps_k(t) of Lemma lem:exc-error(2), k = -1, 0, 1."""
    th = PI() * thd / 180
    ell = 3 * t
    out = {}
    for k, (g, M1, M2) in {0: (arb(1), arb('0.3617'), arb('1.371')),
                           1: ((PI() / 3 + th).cos(), arb('0.614'), arb('1.36')),
                           -1: ((PI() / 3 - th).cos(), arb('0.614'), arb('1.36'))}.items():
        e = M1 / (3 * g * g * ell)
        out[k] = M2 / (3 * g * g * ell) + e / g + M2 * e / (3 * g * g * ell)
    return out

def eta_atom(t):
    return arb('0.01668') / t + arb('0.00158') / (t * t)

def dinv(p):
    """lifted phase function of D^{-1} = diag(1/sqrt3, 1/Y): fixes the half-integers; for arb p."""
    k = math.floor(float(p.mid()) + 0.5)
    r = (p - k) * PI()
    return k + acb(Y() * r.cos(), arb(3).sqrt() * r.sin()).arg() / PI()

def dfun(u):
    """inverse of dinv."""
    k = math.floor(float(u.mid()) + 0.5)
    r = (u - k) * PI()
    return k + acb(arb(3).sqrt() * r.cos(), Y() * r.sin()).arg() / PI()

def finf(p):          # f^tau_infty(p) = dinv(p) + 2/3
    return dinv(p) + arb(2) / 3

def finf_inv(q):
    return dfun(q - arb(2) / 3)

def certify(thd, tq, prec=None, split=False, persist=True):
    ctx.prec = prec or int(20 * (int(tq.p) / int(tq.q)) + 700)
    t = arb(tq)
    res = {'theta': thd, 't': str(tq)}
    ZO, Z1, Z2, th = charges(thd, t)
    M, det = frame(Z1, Z2)
    res['det>0'] = bool(det > 0)
    W = {k: M(v) for k, v in ZO.items()}
    y = Y()
    e7 = (y / 7).atan() / PI(); e3 = (y / 3).atan() / PI()
    es = e3 if split else e7          # eps_*: e3 needs K_num = A_2 + A_2^perp
    aF, a0, a1 = argpi(W[-1]), argpi(W[0]), argpi(W[1])
    # O(2) and O_x, and the two thin inequalities, from the class identities
    #   [O(2)] = [O(-1)] + 6[O(1)] - 15[O] + 3 lambda_1,   [O_x] = [O(1)] - 5[O] + [O(-1)] + (2 lambda_1 + lambda_2)
    R2 = W[-1] - 15 * W[0] - acb(9, 3 * y)
    Rx = W[-1] - 5 * W[0] - acb(3, 3 * y)
    W2 = 6 * W[1] + R2
    Wx = W[1] + Rx
    cross2 = (R2 * W[1].conjugate()).imag        # > 0  <=>  arg W_2 > arg W_1  (both near the direction of W_1)
    crossx = (Rx * W[1].conjugate()).imag
    ax = argpi(Wx)
    res.update(aF=aF, a0=a0, a1=a1, ax=ax, e7=e7, e3=e3, absW={k: abs(v) for k, v in W.items()})
    K = {}
    K['a1 in (-eps*, 0)'] = bool(a1 > -es) and bool(a1 < 0)
    K['arg W_2 > arg W_1'] = bool(cross2 > 0) and bool(W[1].real > 0) and bool(W2.real > 0)
    K['arg W_x > arg W_1'] = bool(crossx > 0) and bool(Wx.real > 0)
    K['a_x < 0'] = bool(Wx.imag < 0)
    K['a1 < aF < eps*'] = bool(aF > a1) and bool(aF < es)
    K['a_x < aF'] = bool((W[-1] * Wx.conjugate()).imag > 0) and bool(W[-1].real > 0)
    K['max(a_x, aF) < a0 < 1 + a1'] = bool(a0 > aF) and bool(a0 > 0) and bool(a0 < 1 + a1)
    res['K'] = K
    res['K_ok'] = all(K.values()) and res['det>0']
    if not persist:
        return res
    # lifts in the tau-frame (K^x at phase 2)
    p = {1: a1 + 2, 0: a0, -1: aF - 2}
    # quantum-frame phases and the integers of the path
    c = {k: 9 * (th + 2 * PI() * k / 3).sin() / PI() for k in (-1, 0, 1)}
    ee = eps_exc(thd, t); et = eta_atom(t)
    res['eps_k'] = ee; res['eta'] = et
    if not (all(bool(v < 1) for v in ee.values()) and bool(et < 1)):
        res['P_ok'] = False; res['why'] = 'an error bound is >= 1'
        return res
    sl = {k: asin_pi(ee[k]) for k in ee}; se = asin_pi(et)
    lead = {}; n = {}
    for k in (-1, 0, 1):
        Pk = finf(p[k]) + th / PI()                    # within se of the lifted phase of Z_t(O(k))
        base = c[k] * t + 2 * th / PI() + arb(4 * k) / 3
        nk = round(float(((Pk - base) / 2).mid()))
        lead[k] = base + 2 * nk; n[k] = nk
        # consistency: the exact phase of Z_t(O(k)) is congruent to lead_k within the bound of the lemma
        ex = argpi(ZO[k])
        d = ex - lead[k]
        d = d - 2 * round(float((d / 2).mid()))
        res.setdefault('lead_err', {})[k] = d
        assert bool(abs(d) < sl[k]), (k, d, sl[k])
        assert bool(abs(Pk - lead[k] - d) < se + arb(10) ** -20), (k, Pk - lead[k], d)
    res['n'] = n
    thp = th / PI()
    psi_hi = finf_inv(lead[0] - sl[0] - se - thp)
    psi_lo = finf_inv(lead[-1] + sl[-1] + se - thp) + 2
    Jlo = psi_lo.max(-es); Jhi = psi_hi.min(es)
    e1hat = arb(1) / 2 if split else arb(1) / 2 + (1 / y).atan() / PI()
    P = {}
    P['J nonempty'] = bool(Jlo < Jhi)
    P['(a) p_1 >= e1hat + 1'] = bool(lead[1] - sl[1] - se - thp > finf(e1hat + 1))
    P['(b) P_1 - P_0 >= 1'] = bool(lead[1] - lead[0] - sl[1] - sl[0] > 1)
    P['(c) P_0 - P_-1 >= 1'] = bool(lead[0] - lead[-1] - sl[0] - sl[-1] > 1)
    res['P'] = P; res['J'] = (Jlo, Jhi)
    res['margins'] = dict(J=Jhi - Jlo, a=lead[1] - sl[1] - se - thp - finf(e1hat + 1),
                          b=lead[1] - lead[0] - sl[1] - sl[0] - 1, c=lead[0] - lead[-1] - sl[0] - sl[-1] - 1)
    res['P_ok'] = all(P.values())
    return res

def f(x, d=5):
    return ('%%.%df' % d) % float(x.mid())

CASES = [(5, fmpq(2696, 100)), (10, fmpq(9678, 1000)), (15, fmpq(17380, 1000)), (20, fmpq(56034, 1000))]
# earliest windows found on the grid of wx_survey.py: conditions (K) only
EARLY = [(3, fmpq(4702, 1000), False), (6, fmpq(3104, 1000), True), (9, fmpq(23113, 10000), True),
         (12, fmpq(52205, 10000), True), (18, fmpq(5786, 1000), True)]

def report(r, out):
    out.append('   a_1 = %s, a_F = %s, a_0 = %s, a_x = %s; eps7 = %s, eps3 = %s' % (
        f(r['a1']), f(r['aF']), f(r['a0']), f(r['ax']), f(r['e7']), f(r['e3'])))
    out.append('   |W(O(-1))| = %.3e, |W(O)| = %.3e, |W(O(1))| = %.3e' % tuple(float(r['absW'][k].mid()) for k in (-1, 0, 1)))
    out.append('   (K): ' + '; '.join('%s: %s' % kv for kv in r['K'].items()))

if __name__ == '__main__':
    out = ['Geometric points on natural glued paths of the cubic fourfold (alpha = 1/8, Y = 29/32).', '',
           'A. Conditions (K) with eps_* = eps7 and conditions (P): every smooth cubic fourfold.', '']
    for thd, tq in CASES:
        r = certify(thd, tq)
        out.append('theta = %d deg, t_* = %s = %.4f: (K) %s, (P) %s' % (thd, r['t'], int(tq.p) / int(tq.q), r['K_ok'], r.get('P_ok')))
        report(r, out)
        if 'P' in r:
            out.append('   integers (n_-1, n_0, n_1) = (%d, %d, %d), sum %d' % (r['n'][-1], r['n'][0], r['n'][1], sum(r['n'].values())))
            out.append('   eps_-1, eps_0, eps_1, eta = %s, %s, %s, %s' % (f(r['eps_k'][-1], 4), f(r['eps_k'][0], 4), f(r['eps_k'][1], 4), f(r['eta'], 5)))
            out.append('   exact phase minus leading phase (k = -1, 0, 1): %s' % ', '.join('%.2e' % float(r['lead_err'][k].mid()) for k in (-1, 0, 1)))
            out.append('   (P): ' + '; '.join('%s: %s' % kv for kv in r['P'].items()))
            out.append('   J = [%s, %s); margins: J %s, (a) %s, (b) %s, (c) %s' % (
                f(r['J'][0]), f(r['J'][1]), f(r['margins']['J'], 4), f(r['margins']['a'], 4), f(r['margins']['b'], 4), f(r['margins']['c'], 4)))
        else:
            out.append('   (P) not evaluated: ' + r.get('why', ''))
        print('\n'.join(out[-9:]), flush=True)
    out += ['', 'B. Conditions (K) at the earliest windows of the survey (no statement (P)); eps_* = eps3 needs K_num(A_X) = A_2 + A_2^perp.', '']
    for thd, tq, split in EARLY:
        r = certify(thd, tq, split=split, persist=False)
        out.append('theta = %d deg, t_* = %s = %.4f, eps_* = %s: (K) %s' % (thd, r['t'], int(tq.p) / int(tq.q), 'eps3' if split else 'eps7', r['K_ok']))
        report(r, out)
        print('\n'.join(out[-4:]), flush=True)
    open(os.path.join(HERE, 'output', 'wx_geom.txt'), 'w').write('\n'.join(out) + '\n')
