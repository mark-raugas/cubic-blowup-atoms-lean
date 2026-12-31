# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Independent analytic check of rays:cor:blp(2).

Computes the quantum central charge of X~ = Bl_p X at tau(s, 1) directly from the I-function of
Lemma lem:blp-mirror,  Z_z(alpha) = (2 pi)^2 int_B L . I_s(z^{-3}) . alpha^,  alpha^ = Gamma^ Ch F,
by summing the double series in high precision (mpmath), and tests the claimed sector of each
class along several rays of the sector |arg z - theta| < pi/2 + eps:

    R_F(z) = e^{u/z} z^{-2} Z_z(F)        (exceptional F carrying u; expected -> const)
    R_v(z) = z^{-1} Z_z(v)                (atom class v, eigenvalue 0; expected -> varpi(v))

A class in the claimed line gives values that agree across all rays and radii up to O(z); a class
outside it blows up exponentially on some ray of the sector.  Nothing from the parent directory is
imported: the ring, the Euler form, the classes and the mutations are recomputed here.
Run:  python -I blp_charge_rays.py > output/blp_charge_rays.txt
"""
import sys, math, cmath, time
import mpmath as mp
from fractions import Fraction as Fr

mp.mp.dps = 170
DEG = 5   # H^*(B) = Q[x,E]/(x^5, E^2 + xE); element = (P, Q) meaning P(x) + Q(x) E, deg P, Q <= 4

# ------------------------------------------------------------------ ring H^*(B), generic coefficients
def rz(z=0):
    return ([z] * 5, [z] * 5)

def radd(a, b):
    return ([p + q for p, q in zip(a[0], b[0])], [p + q for p, q in zip(a[1], b[1])])

def rscale(c, a):
    return ([c * p for p in a[0]], [c * p for p in a[1]])

def pmul(p, q):
    r = [0] * 5
    for i, pi in enumerate(p):
        if pi == 0:
            continue
        for j in range(5 - i):
            r[i + j] += pi * q[j]
    return r

def rmul(a, b):
    # (P1 + Q1 E)(P2 + Q2 E) = P1 P2 + (P1 Q2 + Q1 P2 - x Q1 Q2) E
    P = pmul(a[0], b[0])
    QQ = pmul(a[1], b[1])
    Q = [u + v - (QQ[i - 1] if i > 0 else 0) for i, (u, v) in enumerate(zip(pmul(a[0], b[1]), pmul(a[1], b[0])))]
    return (P, Q)

def rconst(c, zero=0):
    return ([c] + [zero] * 4, [zero] * 5)

def integ(a):
    return a[1][4]          # int_B x^4 E = 1, int_B x^5 = 0

def rfun(coeffs, a, one, zero):
    """sum_k coeffs[k] a^k for nilpotent a (a has no constant term), k <= 5"""
    out = rconst(one * coeffs[0], zero)
    pw = rconst(one, zero)
    for k in range(1, 6):
        pw = rmul(pw, a)
        out = radd(out, rscale(coeffs[k], pw))
    return out

def lin(cx, cE, c0=0):
    """c0 + cx x + cE E"""
    return ([c0, cx, 0, 0, 0], [cE, 0, 0, 0, 0])

X_, E_ = lin(1, 0), lin(0, 1)
H_ = lin(1, 1)
L_ = lin(3, 2)

def inv_shift(a, k, one, zero):
    """(a - k)^{-1}, a nilpotent, k != 0"""
    return rfun([-one / k * (one / k) ** j for j in range(6)], a, one, zero)

# ------------------------------------------------------------------ exact ring for the Euler form
def frl(cx, cE, c0=0):
    return ([Fr(c0), Fr(cx), Fr(0), Fr(0), Fr(0)], [Fr(cE), Fr(0), Fr(0), Fr(0), Fr(0)])

def fexp(a):
    return rfun([Fr(1, math.factorial(k)) for k in range(6)], a, Fr(1), Fr(0))

def ftodd(a):
    # t/(1-e^{-t}) = 1 + t/2 + t^2/12 - t^4/720
    return rfun([Fr(1), Fr(1, 2), Fr(1, 12), Fr(0), Fr(-1, 720), Fr(0)], a, Fr(1), Fr(0))

def fitodd(a):
    # (1-e^{-t})/t = 1 - t/2 + t^2/6 - t^3/24 + t^4/120 - t^5/720
    return rfun([Fr((-1) ** k, math.factorial(k + 1)) for k in range(6)], a, Fr(1), Fr(0))

def fdual(a):
    return ([c * (-1) ** i for i, c in enumerate(a[0])], [-c * (-1) ** i for i, c in enumerate(a[1])])

TD = rconst(Fr(1), Fr(0))
for D in [frl(1, 0)] * 5 + [frl(1, 1), frl(0, 1)]:
    TD = rmul(TD, ftodd(D))
TD = rmul(TD, fitodd(frl(3, 2)))
LF = frl(3, 2)

def chi(F, G):
    """Euler form on X~ = Bl_p X: int_B L ch(F)^vee ch(G) td(B)/td(L)"""
    return integ(rmul(LF, rmul(rmul(fdual(ch(F)), ch(G)), TD)))

# K-classes: dict {(a, b): mult} for sum mult [O(aH + bE)]
def K(*terms):
    d = {}
    for (a, b), m in terms:
        d[(a, b)] = d.get((a, b), 0) + m
    return {k: v for k, v in d.items() if v != 0}

def kadd(F, G, c=1):
    d = dict(F)
    for k, v in G.items():
        d[k] = d.get(k, 0) + c * v
    return {k: v for k, v in d.items() if v != 0}

def ch(F):
    # aH + bE = a x + (a + b) E, since H = x + E
    out = rconst(Fr(0), Fr(0))
    for (a, b), m in F.items():
        D = ([Fr(0), Fr(a), Fr(0), Fr(0), Fr(0)], [Fr(a + b), Fr(0), Fr(0), Fr(0), Fr(0)])
        out = radd(out, rscale(Fr(m), fexp(D)))
    return out

def star(F):
    """F^vee (x) O(E - H) on line-bundle combinations"""
    return {(-a - 1, -b + 1): m for (a, b), m in F.items()}

def lmut(e, F):
    return kadd(F, e, -chi(e, F))

def rmutK(e, F):
    return kadd(F, e, -chi(F, e))

O = K(((0, 0), 1))
p = lambda k: K(((k, 0), 1))
jE = lambda k: K(((0, -k), 1), ((0, -k - 1), -1))     # j_* O_E(k) = O(-kE) - O(-(k+1)E)
a_, b_, c_ = jE(-2), jE(-1), jE(0)
m_, n_ = K(((-1, 1), 1)), K(((1, -1), 1))
F0 = kadd(kadd(a_, b_, -3), p(-1))
F1 = rmutK(b_, a_)
G_ = rmutK(m_, a_)
Lam = lmut(O, p(1))
OmE = K(((0, -1), 1))

# ------------------------------------------------------------------ the charge
EULER = mp.euler
def gamma_hat():
    one, zero = mp.mpf(1), mp.mpf(0)
    co = [zero, -EULER] + [(-1) ** k * mp.zeta(k) / k for k in range(2, 6)]
    def lg(a):   # log Gamma(1 + a)
        return rfun(co, a, one, zero)
    tot = rconst(zero, zero)
    for D in [X_] * 5 + [H_, E_]:
        tot = radd(tot, lg(D))
    tot = radd(tot, rscale(-one, lg(L_)))
    return rfun([one / math.factorial(k) for k in range(6)], tot, one, zero)   # exp of nilpotent

def Ch(F):
    """Ch = sum (2 pi i)^k ch_k, as a complex ring element"""
    c = ch(F)
    w = 2j * mp.pi
    P = [mp.mpc(mp.mpf(c[0][i].numerator) / c[0][i].denominator) * w ** i for i in range(5)]
    Q = [mp.mpc(mp.mpf(c[1][i].numerator) / c[1][i].denominator) * w ** (i + 1) for i in range(5)]
    return (P, Q)

def series_G(s, D1, tol_digits):
    """G_{d1} = sum_{d2} s^{d2} c_{d1,d2}, d1 <= D1 (real ring elements)"""
    one, zero = mp.mpf(1), mp.mpf(0)
    s = mp.mpf(s)
    D2max = 3 * D1 + 60 + int(1.3 * tol_digits / max(1e-3, -math.log10(4 * float(s) * 1.05)))
    NA = D1 + 2 * D2max + 2
    Lr = ([mp.mpf(v) for v in L_[0]], [mp.mpf(v) for v in L_[1]])
    A = [rconst(one, zero)]
    for k in range(1, NA + 1):
        A.append(rmul(A[-1], radd(Lr, rconst(-k * one, zero))))
    Xr = ([mp.mpf(v) for v in X_[0]], [mp.mpf(v) for v in X_[1]])
    Hr = ([mp.mpf(v) for v in H_[0]], [mp.mpf(v) for v in H_[1]])
    Er = ([mp.mpf(v) for v in E_[0]], [mp.mpf(v) for v in E_[1]])
    Xinv = [rconst(one, zero)]
    for k in range(1, D1 + 1):
        iv = inv_shift(Xr, k, one, zero)
        iv5 = rmul(rmul(iv, iv), rmul(rmul(iv, iv), iv))
        Xinv.append(rmul(Xinv[-1], iv5))
    Hinv = [rconst(one, zero)]
    for k in range(1, D2max + 1):
        Hinv.append(rmul(Hinv[-1], inv_shift(Hr, k, one, zero)))
    phi = {0: rconst(one, zero)}
    for m in range(1, D2max + 1):
        phi[m] = rmul(phi[m - 1], inv_shift(Er, m, one, zero))
    for m in range(-1, -D1 - 1, -1):
        phi[m] = rmul(phi[m + 1], radd(Er, rconst((-m - 1) * one, zero)))
    G = []
    eps = mp.mpf(10) ** (-tol_digits)
    for d1 in range(D1 + 1):
        acc = rconst(zero, zero)
        big = zero
        sp_ = one
        for d2 in range(D2max + 1):
            term = rscale(sp_, rmul(rmul(A[d1 + 2 * d2], Hinv[d2]), phi[d2 - d1]))
            acc = radd(acc, term)
            nt = max(abs(v) for v in term[0] + term[1])
            big = max(big, nt)
            if d2 > d1 + 5 and nt < eps * big:
                break
            sp_ *= s
        else:
            raise RuntimeError('d2 sum not converged at d1=%d' % d1)
        G.append(rmul(Xinv[d1], acc))
    return G

class Charge:
    def __init__(self, s, D1=190, tol=120):
        t0 = time.time()
        self.s = mp.mpf(s)
        self.G = series_G(s, D1, tol)
        self.F = mp.sqrt(1 - 4 * self.s)          # F(s)^{-1} = sqrt(1 - 4s)
        self.gh = gamma_hat()
        self.Lc = ([mp.mpc(v) for v in L_[0]], [mp.mpc(v) for v in L_[1]])
        self.time = time.time() - t0

    def I(self, t, phi):
        """I_s(y), y = z^{-3}, z = e^{i phi}/t (q = 1), on the universal cover"""
        logz = -mp.log(t) + 1j * mp.mpf(phi)
        logy = -3 * logz
        y = mp.exp(logy)
        S = rconst(mp.mpc(0), mp.mpc(0))
        yp = mp.mpc(1)
        mx = mp.mpf(0)
        for d1, Gd in enumerate(self.G):
            term = rscale(yp, Gd)
            S = radd(S, term)
            mx = max(mx, max(abs(v) for v in term[0] + term[1]))
            yp *= y
        last = max(abs(v) for v in term[0] + term[1])
        expo = radd(rscale(-logy, ([mp.mpc(v) for v in X_[0]], [mp.mpc(v) for v in X_[1]])),
                    rscale(-mp.log(self.s), ([mp.mpc(v) for v in H_[0]], [mp.mpc(v) for v in H_[1]])))
        e = rfun([mp.mpf(1) / math.factorial(k) for k in range(6)], expo, mp.mpc(1), mp.mpc(0))
        return rscale(self.F, rmul(e, S)), last / mx, mx

    def Z(self, Iv, F):
        al = rmul(([mp.mpc(v) for v in self.gh[0]], [mp.mpc(v) for v in self.gh[1]]), Ch(F))
        return (2 * mp.pi) ** 2 * integ(rmul(self.Lc, rmul(Iv, al)))

# ------------------------------------------------------------------ spectrum
def spectrum(s):
    A, B, C = (1 - 4 * s) ** 2, 27 * (1 - 36 * s), -19683 * s
    d = math.sqrt(B * B - 4 * A * C)
    up, rS = ((-B + d) / (2 * A)) ** (1 / 3), (-(-B - d) / (2 * A)) ** (1 / 3)
    z3 = cmath.exp(2j * math.pi / 3)
    ev = {'x%d' % k: up * z3 ** k for k in range(3)}
    ev.update({'e%d' % k: -rS * z3 ** k for k in range(3)})
    ev['0'] = 0
    return ev, up, rS

def admissible_gap(ev, th):
    """least |sin| distance of th from a Stokes direction arg(u - u') mod pi"""
    g = 9
    us = list(ev.values())
    for i in range(len(us)):
        for j in range(i + 1, len(us)):
            g = min(g, abs(math.sin(th - cmath.phase(us[i] - us[j]))))
    return g

def atom_basis(left, right):
    """two classes v with chi(v, left) = 0 and chi(right, v) = 0, from combinations of line bundles,
    independent modulo numerical equivalence (tested against the exceptional objects)"""
    import sympy as sp
    cands = [K(((i, j), 1)) for i in range(-2, 3) for j in range(-2, 3)]
    rows = [[chi(c, e) for c in cands] for e in left] + [[chi(e, c) for c in cands] for e in right]
    M = sp.Matrix(rows)
    ns = M.nullspace()
    # numerical classes: pair with a spanning set to detect numerically trivial combinations
    span = cands
    vecs, gram = [], []
    for v in ns:
        v = v * sp.lcm([x.q for x in v])
        F = {}
        for coef, c in zip(v, cands):
            if coef != 0:
                F = kadd(F, c, int(coef))
        row = [chi(F, g) for g in span]
        test = sp.Matrix(gram + [row])
        if test.rank() > len(gram):
            vecs.append(F)
            gram.append(row)
        if len(vecs) == 2:
            break
    return vecs

def fit_c0(samples):
    """samples: (z, R) on one ray at the two largest radii; R = c0 + c1 z solved exactly; returns c0"""
    (z1, R1), (z2, R2) = samples[-2:]
    return (R1 * z2 - R2 * z1) / (z2 - z1)

def ray_test(ch_, getI, th, offs, ts, value):
    """value(z, Iv) -> R.  Returns (c0 on each ray, spreads): c0 from the two largest t on each ray,
    spreads[k] = max over rays of |R(t_k, ray) / R(t_k, central) - 1|.  A class in the claimed line has
    spreads decreasing in t (O(z) and exponentially decaying transients); a class outside it has
    spreads growing exponentially in t."""
    c0s, table = [], []
    for o in offs:
        smp = []
        for t in ts:
            ph = th + o
            Iv = getI(t, ph)
            z = mp.exp(1j * mp.mpf(ph)) / t
            smp.append((z, value(z, Iv)))
        c0s.append(fit_c0(smp))
        table.append([R for _, R in smp])
    cen = offs.index(0.0)
    spreads = [max(abs(table[i][k] / table[cen][k] - 1) for i in range(len(offs))) for k in range(len(ts))]
    return c0s, spreads

def spread(c0s, centre):
    ref = c0s[centre]
    return max(abs(c / ref - 1) for c in c0s) if ref != 0 else mp.inf

def fmt(spreads):
    return ' -> '.join(mp.nstr(x, 2) for x in spreads)

def run():
    print(__doc__.split('\n')[0])
    print('mp.dps =', mp.mp.dps)
    print('\nEuler form: chi(O,O) =', chi(O, O), ' chi(O, p1) =', chi(O, p(1)), ' chi(O, p2) =', chi(O, p(2)),
          ' chi(b,b) =', chi(b_, b_), ' chi(a,b) =', chi(a_, b_), ' chi(F0,F0) =', chi(F0, F0))
    left, right = [b_, p(-1), F0], [O, p(1), c_]
    V = atom_basis(left, right)
    print('atom lattice of D^A, basis v1, v2 (line-bundle combinations):')
    for v in V:
        print('   ', v)
    print('  Gram matrix of chi on it:', [[chi(v, w) for w in V] for v in V],
          '  chi(b, v_i) =', [chi(b_, v) for v in V])
    LbV = [lmut(b_, v) for v in V]
    ts = [8, 14, 20]
    for s in [Fr(1, 50), Fr(1, 20)]:
        sf = float(s)
        ev, up, rS = spectrum(sf)
        rho = up / rS
        beta = math.atan2(math.sqrt(3) * rho, 2 - rho)
        print('\n================ s = %s:  u_+ = %.6f, r_S = %.6f, beta = %.4f deg' % (s, up, rS, math.degrees(beta)))
        ch_ = Charge(sf)
        print('series built in %.1f s' % ch_.time)
        names = {id(b_): 'b', id(m_): 'm', id(G_): 'G', id(Lam): 'Lam', id(O): 'O', id(c_): 'c', id(F0): 'F0', id(n_): 'n'}
        Ivals = {}
        def getI(t, ph):
            key = (t, round(ph, 12))
            if key not in Ivals:
                Iv, tail, mx = ch_.I(t, ph)
                assert tail < mp.mpf(10) ** (-40), 'd1 series not converged'
                Ivals[key] = Iv
            return Ivals[key]
        def row_star(row, labels):
            z3 = cmath.exp(2j * math.pi / 3)
            out = []
            for F, lab in reversed(list(zip(row, labels))):
                if F is None:
                    out.append((None, '0', 'atom'))
                    continue
                v = z3 * ev[lab].conjugate()
                lab2 = min(ev, key=lambda k: abs(ev[k] - v))
                out.append((star(F), lab2, 'star'))
            return out
        if beta < math.pi / 3:
            th1 = math.pi / 3 - beta
            rowA = ([b_, p(-1), F0, None, O, p(1), c_], ['e2', 'x1', 'e0', '0', 'x0', 'x2', 'e1'], 'D^A')
            rowM = ([m_, G_, b_, None, Lam, O, c_], ['x1', 'e0', 'e2', '0', 'x2', 'x0', 'e1'], "D^C'")
            tests = [(2 * math.pi / 3 - th1 / 2, rowA), (2 * math.pi / 3 - (math.pi / 6 + beta) / 2, rowM)]
        else:
            th1 = beta - math.pi / 3
            rowB = ([m_, b_, F0, None, O, c_, n_], ['x1', 'e2', 'e0', '0', 'x0', 'e1', 'x2'], 'D^B')
            rowM = ([m_, G_, b_, None, Lam, O, c_], ['x1', 'e0', 'e2', '0', 'x2', 'x0', 'e1'], "D^C'")
            tests = [(2 * math.pi / 3 - th1 / 2, rowB), (2 * math.pi / 3 - (math.pi / 6 + 2 * math.pi / 3 - beta) / 2, rowM)]
        th0 = 0.5 * min(beta, 2 * math.pi / 3 - beta, math.pi / 6, abs(beta - math.pi / 3))
        offs0 = [-1.35, -0.7, 0.0, 0.7, 1.35]
        print('\n(0) theta0 = %.4f deg in Theta_s.  Gamma line: e^{u_+/z} z^{-2} Z(O); atom: z^{-1} Z(pi^* v_i).' % math.degrees(th0))
        print('    c0 = constant term of R = c0 + c1 z through the two largest t on each ray; raw spread = max over rays of |R/R(central ray) - 1| at each t;'
              ' rays theta0 + %s rad' % offs0)
        c0s, sp_ = ray_test(ch_, getI, th0, offs0, ts, lambda z, Iv: mp.exp(ev['x0'] / z) * z ** -2 * ch_.Z(Iv, O))
        print('    O (Gamma line, u_+):   c0 central = %s   c0 spread %s; raw spread at t=%s: %s' % (mp.nstr(c0s[2], 10), mp.nstr(spread(c0s, 2), 3), ts, fmt(sp_)))
        varpi0 = []
        for k, v in enumerate(V):
            c0s, sp_ = ray_test(ch_, getI, th0, offs0, ts, lambda z, Iv, v=v: ch_.Z(Iv, v) / z)
            varpi0.append(c0s[2])
            print('    pi^*v%d (atom, 0):       c0 central = %s   c0 spread %s; raw spread: %s' % (k + 1, mp.nstr(c0s[2], 10), mp.nstr(spread(c0s, 2), 3), fmt(sp_)))
        row0, lab0, rn0 = tests[0][1]
        print('    window decomposition %s at theta0 (calibration: these lines are Prop. prop:blp-natural):' % rn0)
        for F, lab in zip(row0, lab0):
            if F is None:
                continue
            u = ev[lab]
            c0s, sp_ = ray_test(ch_, getI, th0, offs0, ts, lambda z, Iv: mp.exp(u / z) * z ** -2 * ch_.Z(Iv, F))
            print('      %-5s carries %-3s c0 central = %-28s raw spread: %s' % (names.get(id(F), 'p_k'), lab, mp.nstr(c0s[2], 10), fmt(sp_)))
        for th, (row, labels, rname) in tests:
            print('\n(1) theta = %.4f deg = 2pi/3 - theta\', theta\' in the interval of %s;  min |sin(theta - Stokes)| = %.4f'
                  % (math.degrees(th), rname, admissible_gap(ev, th)))
            dec = row_star(row, labels)
            sl = [-(ev[lab] * cmath.exp(-1j * th)).imag / math.pi for _, lab, _ in dec]
            print('  claimed: reversed starred row of %s with the atom L_b pi^*A_X; eigenvalues %s; slopes increasing: %s'
                  % (rname, [lab for _, lab, _ in dec], all(x < y for x, y in zip(sl, sl[1:]))))
            comps = [[F] if F is not None else LbV for F, _, _ in dec]
            so = all(chi(x, y) == 0 for i in range(len(comps)) for j in range(i) for x in comps[i] for y in comps[j])
            print('  numerically semiorthogonal: %s;  chi(E,E) = 1: %s' % (so, all(chi(F, F) == 1 for F, _, _ in dec if F is not None)))
            offs1 = [-1.40, -0.7, 0.0, 0.7, 1.40]
            orig = [x for x in reversed(row)]
            for (F, lab, _), F_orig in zip(dec, orig):
                if F is None:
                    continue
                u = ev[lab]
                c0s, sp_ = ray_test(ch_, getI, th, offs1, ts, lambda z, Iv: mp.exp(u / z) * z ** -2 * ch_.Z(Iv, F))
                print('   %-9s carries %-3s  c0 central = %-28s c0 spread %-9s raw spread: %s'
                      % ('(' + names.get(id(F_orig), 'p_k') + ')^*', lab, mp.nstr(c0s[2], 10), mp.nstr(spread(c0s, 2), 2), fmt(sp_)))
            for name, cls, ref in [('L_b pi^*v1', LbV[0], varpi0[0]), ('L_b pi^*v2', LbV[1], varpi0[1])]:
                c0s, sp_ = ray_test(ch_, getI, th, offs1, ts, lambda z, Iv: ch_.Z(Iv, cls) / z)
                print('   atom %-12s c0 central = %-28s raw spread: %s;  |c0/varpi(theta0) - 1| = %s'
                      % (name, mp.nstr(c0s[2], 10), fmt(sp_), mp.nstr(abs(c0s[2] / ref - 1), 3)))
            print('  controls (should fail):')
            for name, cls in [('pi^*v1 (unmutated atom)', V[0]), ('pi^*v2 (unmutated atom)', V[1])]:
                c0s, sp_ = ray_test(ch_, getI, th, offs1, ts, lambda z, Iv: ch_.Z(Iv, cls) / z)
                print('   %-26s raw spread: %s' % (name, fmt(sp_)))
            for name, cls, lab in [('Lam with xi_2 (pre-pi/3)', Lam, 'x2')]:
                u = ev[lab]
                c0s, sp_ = ray_test(ch_, getI, th, offs1, ts, lambda z, Iv: mp.exp(u / z) * z ** -2 * ch_.Z(Iv, cls))
                print('   %-26s raw spread: %s' % (name, fmt(sp_)))
        sys.stdout.flush()

if __name__ == '__main__':
    run()
