# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Second set of checks of the toric model of Section sec:tf (Lemma tf-mirror, Proposition tf-spectrum): the I-function coefficients against the paper's
GKZ operators, the leading terms (z^0, z^{-1}), the spectral-curve asymptotics, the zero
crossings and the discriminants.  Exact over Q unless stated.  `python -I family_checks2.py`.
"""
import os, sys, cmath
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sympy import (symbols, groebner, Poly, expand, binomial, harmonic, Rational, factor,
                   discriminant, nroots, Integer, cancel, S)

x, E, s, q, lam, w, t1, t2 = symbols('x E s q lam w t1 t2')
OK = []


def check(name, cond):
    OK.append((name, bool(cond)))
    print(('  ok   ' if cond else '  FAIL ') + name)


class Trunc:
    """H^*(B) = Q[x,E]/(x^{n+1-k}, (x+E)^{k+1}E)."""
    def __init__(self, n, k):
        self.n, self.k = n, k
        self.H = x + E
        self.L = 3 * x + 2 * E
        self.G = groebner([x ** (n + 1 - k), self.H ** (k + 1) * E], x, E, order='grevlex', domain='QQ')

    def red(self, a):
        return self.G.reduce(expand(a))[1]

    def mul(self, a, b):
        return self.red(a * b)

    def inv_sub(self, D, j):
        # (D - j)^{-1} = -sum_m D^m / j^{m+1}, D nilpotent of order <= n+2
        return self.red(-sum(D ** m / Integer(j) ** (m + 1) for m in range(self.n + 2)))

    def phiE(self, m):
        r = S(1)
        if m >= 0:
            for j in range(1, m + 1):
                r = self.mul(r, self.inv_sub(E, j))
        else:
            for j in range(0, -m):
                r = self.mul(r, E + j)
        return r

    def c(self, d1, d2):
        n, k = self.n, self.k
        r = S(1)
        for j in range(1, d1 + 2 * d2 + 1):
            r = self.mul(r, self.L - j)
        for j in range(1, d1 + 1):
            r = self.mul(r, self.inv_sub(x, j) ** 1)
            for _ in range(n - k):
                r = self.mul(r, self.inv_sub(x, j))
        for j in range(1, d2 + 1):
            for _ in range(k + 1):
                r = self.mul(r, self.inv_sub(self.H, j))
        return self.mul(r, self.phiE(d2 - d1))


def apply_op(T, terms, d1, d2, cache):
    """(P F)_{d1,d2} for P = sum q^i s^j phi_ij(theta1, theta2), F = sum q^{d1-x}s^{d2-H} c_d."""
    tot = S(0)
    for (i, j, phi) in terms:
        if d1 - i < 0 or d2 - j < 0:
            continue
        key = (d1 - i, d2 - j)
        if key not in cache:
            cache[key] = T.c(*key)
        a, b = (d1 - i) - x, (d2 - j) - T.H
        tot += T.mul(phi.subs({t1: a, t2: b}, simultaneous=True), cache[key])
    return T.red(tot)


# The paper's operators (theta1 = theta_q or theta_y, theta2 = theta_s), as (i, j, phi_ij).
PAPER_OPS = {
    (4, 0): ([(0, 0, t1 ** 5), (1, 0, -(t1 + 2 * t2 + 1) * (t1 - t2))],
             [(0, 0, t2 * (t2 - t1)), (0, 1, -(t1 + 2 * t2 + 1) * (t1 + 2 * t2 + 2))]),
    (3, 0): ([(0, 0, t1 ** 4), (1, 0, (t1 + 2 * t2 + 1) * (t1 - t2))],
             [(0, 0, t2 * (t2 - t1)), (0, 1, -(t1 + 2 * t2 + 1) * (t1 + 2 * t2 + 2))]),
    (4, 1): ([(0, 0, t1 ** 4), (1, 0, -(t1 + 2 * t2 + 1) * (t2 - t1))],
             [(0, 0, t2 ** 2 * (t2 - t1)), (0, 1, (t1 + 2 * t2 + 1) * (t1 + 2 * t2 + 2))]),
    (4, 2): ([(0, 0, t1 ** 3), (1, 0, -(t1 - t2) * (t1 + 2 * t2 + 1))],
             [(0, 0, t2 ** 3 * (t2 - t1)), (0, 1, -(t1 + 2 * t2 + 1) * (t1 + 2 * t2 + 2))]),
}


def family_ops(n, k):
    a = n - 1 - k
    return ([(0, 0, t1 ** (n + 1 - k)), (1, 0, (-1) ** a * (t1 + 2 * t2 + 1) * (t1 - t2))],
            [(0, 0, t2 ** (k + 1) * (t2 - t1)), (0, 1, -(-1) ** k * (t1 + 2 * t2 + 1) * (t1 + 2 * t2 + 2))])


def main():
    D = 4
    print('== the paper\'s GKZ operators annihilate the unified series (coefficients d1,d2 <= %d) ==' % D)
    for (n, k) in [(4, 0), (4, 1), (4, 2), (3, 0), (3, 1)]:
        T = Trunc(n, k)
        cache = {}
        fam = family_ops(n, k)
        for label, ops in [('family', fam)] + ([('paper', PAPER_OPS[(n, k)])] if (n, k) in PAPER_OPS else []):
            good = True
            for P in ops:
                for d1 in range(D + 1):
                    for d2 in range(D + 1):
                        if apply_op(T, P, d1, d2, cache) != 0:
                            good = False
            check(f'({n},{k}) {label} P1, P2 annihilate sum q^(d1-x) s^(d2-H) c_d', good)
        # leading terms
        c01 = Poly(T.c(0, 1), x, E)
        c10 = Poly(T.c(1, 0), x, E)
        if k == 0:
            ok0 = all(Poly(T.c(0, d), x, E).coeff_monomial(1) == binomial(2 * d, d) for d in range(6))
            check(f'({n},0) degree-0 part of c_(0,d) = C(2d,d)  [F(s) = (1-4s)^(-1/2)]', ok0)
            ok1 = True
            for d in range(1, 6):
                P = Poly(T.c(0, d), x, E)
                lin = P.coeff_monomial(x) * x + P.coeff_monomial(E) * E
                want = -binomial(2 * d, d) * (x * (harmonic(2 * d) + harmonic(d))
                                              + 2 * (x + E) * (harmonic(2 * d) - harmonic(d)))
                ok1 &= expand(lin - want) == 0
            check(f'({n},0) degree-1 part of c_(0,d) gives the paper\'s mirror map (independent of n)', ok1)
        if k == 1:
            check(f'({n},1) c_l\' has constant term -2  [J = e^(-2s/z) I]', c01.coeff_monomial(1) == -2)
        if n - 1 - k == 1:
            check(f'({n},{k}) c_e has constant term 0  [no z^-1 term from e]', c10.coeff_monomial(1) == 0)
    print('\n== spectral curve asymptotics as s -> 0 (q = 1), numerically ==')
    from family_checks import batyrev  # same directory
    for (n, k) in [(4, 0), (4, 1), (4, 2), (3, 0), (3, 1)]:
        G, basis, damb, A, cp = batyrev(n, k)
        a = n - 1 - k
        sv = Rational(1, 10 ** 9)
        Pl = Poly(cancel((cp * ((1 - 4 * s) ** 2 if k == 0 else 1)).subs(s, sv)), lam)
        roots = [complex(r) for r in nroots(Pl, n=30, maxsteps=200)]
        nz = [r for r in roots if abs(r) > 1e-12]
        Tx = (n - 1) * 27 ** (1 / (n - 1)) * float(sv) ** (1 / (n - 1))
        predX = [Tx * cmath.exp(2j * cmath.pi * m / (n - 1)) for m in range(n - 1)]
        predE = [a * cmath.exp(1j * cmath.pi * (2 * m + 1) / a) for m in range(a)] if a > 0 else []
        cnt = len(nz)
        check(f'({n},{k}) number of nonzero eigenvalues = (n-1) + (n-1-k)(k+1) = {(n-1)+a*(k+1)}', cnt == (n - 1) + a * (k + 1))
        okX = all(min(abs(r - p) for r in nz) < 1e-3 * abs(p) for p in predX)
        okE = all(sum(1 for r in nz if abs(r - p) < 1e-2) == k + 1 for p in predE)
        check(f'({n},{k}) X-branch ~ (n-1)(27qs)^(1/(n-1)) zeta^j and exceptional branch (n-1-k)(-q)^(1/(n-1-k)), mult k+1', okX and okE)
    print('\n== zero crossings: w = -(n-1)/k on the spectral curve ==')
    G, basis, damb, A, cp = batyrev(4, 1)
    P = cancel(cp / lam ** 2)
    check('(4,1) P_s(0) = -729 s (16 - s^2); crossing s = 4', expand(P.subs(lam, 0) + 729 * s * (16 - s ** 2)) == 0)
    # w=-3 on s^2(3+2w)^3 = w^3(1+w)^4
    check('(4,1) w = -3 gives s^2 = 16', expand((s ** 2 * (3 + 2 * w) ** 3 - w ** 3 * (1 + w) ** 4).subs(w, -3).subs(s, 4)) == 0)
    G, basis, damb, A, cp = batyrev(4, 2)
    P = cancel(cp / lam ** 3)
    check('(4,2) P6(0) = -s(64s-27)^2; crossing at sigma_c = 27/64 = w^3(1+w)^3 at w = -3/2',
          expand(P.subs(lam, 0) + s * (64 * s - 27) ** 2) == 0 and (Rational(-3, 2) ** 3 * Rational(-1, 2) ** 3) == Rational(27, 64))
    G, basis, damb, A, cp = batyrev(3, 1)
    P = cancel(cp / lam ** 2)
    print('   (3,1) nonzero part:', factor(P), '  P(0) =', factor(P.subs(lam, 0)))
    print('   (3,1) discriminant:', factor(discriminant(Poly(P, lam))))
    print('\n== discriminants against the paper ==')
    G, basis, damb, A, cp = batyrev(4, 1)
    P = Poly(cancel(cp / lam ** 2), lam)
    q4 = 32768 * s ** 4 - 256965 * s ** 2 - 256
    q6 = 131072 * s ** 6 - 4679563 * s ** 4 + 43744384 * s ** 2 + 4096
    check('(4,1) disc = 3^15 s^4 q4^3 q6^2', expand(discriminant(P) - 3 ** 15 * s ** 4 * q4 ** 3 * q6 ** 2) == 0)
    G, basis, damb, A, cp = batyrev(4, 2)
    P = Poly(cancel(cp / lam ** 3), lam)
    check('(4,2) disc = 3^18 s^4 (64s+1)^3 (16777216s^3+37289984s^2+48896s+27)^2',
          expand(discriminant(P) - 3 ** 18 * s ** 4 * (64 * s + 1) ** 3 * (16777216 * s ** 3 + 37289984 * s ** 2 + 48896 * s + 27) ** 2) == 0)
    U = symbols('U')
    check('(4,0) disc_U P_s = 729(1+12s)^3',
          expand(discriminant(Poly((1 - 4 * s) ** 2 * U ** 2 + 27 * (1 - 36 * s) * U - 19683 * s, U)) - 729 * (1 + 12 * s) ** 3) == 0)
    check('(3,0) disc_V Q_s = 16(1+12s)^3',
          expand(discriminant(Poly((1 - 4 * s) ** 2 * U ** 2 + 4 * (1 - 36 * s) * U - 432 * s, U)) - 16 * (1 + 12 * s) ** 3) == 0)
    print('\n== failures:', [nm for nm, c in OK if not c])
    return 0 if all(c for _, c in OK) else 1


if __name__ == '__main__':
    sys.exit(main())
