# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Checks of the toric model Bl_{P^k} P^{n+1} > V~ in |3H - E| of Section sec:tf (Lemma tf-toric,
eq:tf-batyrev, Proposition tf-spectrum, Remark tf-line-Y) against the case-by-case statements of
Sections sec:blowup, sec:blowup-line and sec:blowup-plane ("the paper").

Exact computations over Q(s) with q = 1 (sympy).  Run with `python -I family_checks.py`.
"""
import sys
from sympy import (symbols, groebner, Matrix, QQ, Poly, factor, expand, simplify, binomial,
                   harmonic, Rational, gcd, resultant, discriminant, cancel, together, sqrt, nsimplify)

x, E, s, q, lam, w = symbols('x E s q lam w')
CASES = [(4, 0), (4, 1), (4, 2), (3, 0), (3, 1)]
OK = []


def check(name, cond):
    OK.append((name, bool(cond)))
    print(('  ok   ' if cond else '  FAIL ') + name)


def data(n, k):
    H = x + E
    L = 3 * x + 2 * E           # = 3H - E = 2H + x
    C = (n - 1) * x + k * E     # c_1(V~) = (n-1)H - (n-k-1)E
    N1 = n + 1 - k
    return H, L, C, N1


def mult_matrix(G, basis, f):
    """Matrix of multiplication by f on the quotient with Groebner basis G and monomial basis."""
    cols = []
    for b in basis:
        r = G.reduce(expand(f * b))[1]
        P = Poly(r, x, E)
        cols.append([P.coeff_monomial(m) for m in basis])
    return Matrix(cols).T


def std_monomials(G, gens):
    lead = [Poly(g, *gens).monoms(order=G.order)[0] for g in G.exprs]
    mons, frontier = [], [(0, 0)]
    seen = set()
    while frontier:
        m = frontier.pop()
        if m in seen:
            continue
        seen.add(m)
        if any(all(m[i] >= l[i] for i in range(2)) for l in lead):
            continue
        mons.append(m)
        frontier += [(m[0] + 1, m[1]), (m[0], m[1] + 1)]
        if len(mons) > 200:
            raise RuntimeError('infinite')
    return [x ** a * E ** b for a, b in sorted(mons)]


def classical(n, k):
    H, L, C, N1 = data(n, k)
    G = groebner([x ** N1, H ** (k + 1) * E], x, E, order='grevlex')
    basis = std_monomials(G, (x, E))
    # integral: int_B x^{n-k} H^{k+1} = 1, on the top-degree monomial
    top = G.reduce(expand(x ** (n - k) * H ** (k + 1)))[1]
    def integ(a):
        r = Poly(G.reduce(expand(a))[1], x, E)
        t = Poly(top, x, E)
        # top degree n+1 part, one-dimensional
        deg = n + 1
        ra = sum(c for (i, j), c in r.terms() if i + j == deg and (i, j) == t.monoms()[0])
        return ra / t.coeffs()[0] if t.coeffs() else 0
    ML = mult_matrix(G, basis, L)
    return G, basis, integ, ML.rank()


def batyrev(n, k, qv=1):
    H, L, C, N1 = data(n, k)
    G = groebner([x ** N1 - qv * E * L, H ** (k + 1) * E - s * L ** 2], x, E, order='grevlex',
                 domain=QQ.frac_field(s))
    basis = std_monomials(G, (x, E))
    ML = mult_matrix(G, basis, L)
    MC = mult_matrix(G, basis, C)
    # L.R = column space of ML; C acts on it
    cs = ML.columnspace()
    B = Matrix.hstack(*cs)
    # solve B * A = MC * B
    A = (B.T * B).inv() * B.T * MC * B
    A = A.applyfunc(cancel)
    cp = factor(A.charpoly(lam).as_expr())
    return G, basis, B.shape[1], A, cp


def main():
    print('== classical ring H(B) = Q[x,E]/(x^{n+1-k}, (x+E)^{k+1}E) ==')
    expect_dimB = {(4, 0): 10, (4, 1): 12, (4, 2): 12, (3, 0): 8}
    expect_amb = {(4, 0): 8, (4, 1): 9, (4, 2): 9, (3, 0): 6}
    for n, k in CASES:
        H, L, C, N1 = data(n, k)
        G, basis, integ, ramb = classical(n, k)
        dimB = len(basis)
        print(f'(n,k)=({n},{k}): dim H(B)={dimB}, dim H_amb(V~)={ramb}, c1={C}')
        check(f'({n},{k}) dim H(B) = (n-k+1)(k+2)', dimB == (n - k + 1) * (k + 2))
        if (n, k) in expect_dimB:
            check(f'({n},{k}) dim H(B) paper', dimB == expect_dimB[(n, k)])
            check(f'({n},{k}) dim H_amb paper', ramb == expect_amb[(n, k)])
        # intersection numbers quoted in the paper
        iV = lambda a: integ(L * a)
        if (n, k) == (4, 0):
            check('point int_B x^4 E = 1', integ(x ** 4 * E) == 1)
            check('point int_V x^4 = 2', iV(x ** 4) == 2)
        if (n, k) == (4, 1):
            check('line int_B x^3 E^2 = 1', integ(x ** 3 * E ** 2) == 1)
            check('line int_V H^4 = 3', iV(H ** 4) == 3)
            check('line int_V c1^4 = 163', iV(C ** 4) == 163)
            check('line int_V E^4 = 1', iV(E ** 4) == 1)
        if (n, k) == (4, 2):
            f = x
            check('plane int_B H^3f^2=H^4f=H^5=1',
                  integ(H ** 3 * f ** 2) == 1 and integ(H ** 4 * f) == 1 and integ(H ** 5) == 1)
            check('plane int_V c1^4=192, H^4=3, H^2f^2=2, f^4=0, E^4=3',
                  (iV(C ** 4), iV(H ** 4), iV(H ** 2 * f ** 2), iV(f ** 4), iV(E ** 4)) == (192, 3, 2, 0, 3))
            check('plane c1 = L', expand(C - L) == 0)
        if (n, k) == (3, 0):
            check('threefold int_B x^3 E = 1', integ(x ** 3 * E) == 1)
            check('threefold int_V x^3 = 2', iV(x ** 3) == 2)
        if (n, k) == (3, 1):
            print('   (3,1) new: int_V c1^3 =', iV(C ** 3), ' int_V H^3 =', iV(H ** 3),
                  ' int_V E^3 =', iV(E ** 3))
        # curve classes: e (x.e=1,H.e=0), l' (x.l'=0,H.l'=1)
        ce, cl = (n - 1) * 1 + k * (-1), k * 1
        check(f'({n},{k}) c1.e = n-1-k, c1.l\' = k', (ce, cl) == (n - 1 - k, k))
        # c1(B) = sum of toric divisors = (k+1)H + (n+1-k)x + E
        c1B = expand((k + 1) * H + (n + 1 - k) * x + E)
        check(f'({n},{k}) c1(B) = (n+2)H-(n-k)E and c1(B)-L = c1(V~)',
              expand(c1B - ((n + 2) * H - (n - k) * E)) == 0 and expand(c1B - L - C) == 0)

    print('\n== Batyrev ring R = Q(s)[x,E]/(x^{n+1-k} - qEL, (x+E)^{k+1}E - sL^2), q = 1 ==')
    paper = {
        (4, 0): lambda l: l ** 2 * ((1 - 4 * s) ** 2 * l ** 6 + 27 * (1 - 36 * s) * l ** 3 - 19683 * s) / (1 - 4 * s) ** 2,
        (4, 1): lambda l: l ** 2 * (l ** 7 - 16 * s * l ** 6 + (96 * s ** 2 + 8) * l ** 5 - (256 * s ** 3 + 933 * s) * l ** 4
                                    + (256 * s ** 4 - 4696 * s ** 2 + 16) * l ** 3 + (432 * s ** 3 - 6264 * s) * l ** 2
                                    - 972 * s ** 2 * l + 729 * s ** 3 - 11664 * s),
        (4, 2): lambda l: l ** 3 * (l ** 6 + 3 * l ** 5 + (3 - 48 * s) * l ** 4 + (1 - 960 * s) * l ** 3
                                    + (768 * s ** 2 - 2424 * s) * l ** 2 - (13056 * s ** 2 + 2268 * s) * l
                                    - 4096 * s ** 3 + 3456 * s ** 2 - 729 * s),
        (3, 0): lambda l: l ** 2 * ((1 - 4 * s) ** 2 * l ** 4 + 4 * (1 - 36 * s) * l ** 2 - 432 * s) / (1 - 4 * s) ** 2,
    }
    expect_R = {(4, 0): 10, (4, 1): 12, (4, 2): 12, (3, 0): 8}
    for n, k in CASES:
        G, basis, damb, A, cp = batyrev(n, k)
        print(f'({n},{k}): dim R={len(basis)}, dim L.R={damb}')
        print('   charpoly of c1 (shifted by 2s if k=1) on L.R:', cp)
        check(f'({n},{k}) dim R = dim H(B)', len(basis) == (n - k + 1) * (k + 2))
        if (n, k) in paper:
            check(f'({n},{k}) dim R paper', len(basis) == expect_R[(n, k)])
            check(f'({n},{k}) dim L.R paper', damb == expect_amb[(n, k)])
            check(f'({n},{k}) charpoly = paper', cancel(cp - paper[(n, k)](lam)) == 0)
        # Jordan type at 0: ranks of A, A^2 at a sample s
        for sv in [Rational(1, 7), Rational(1, 50)]:
            As = A.subs(s, sv)
            r1, r2, r3 = As.rank(), (As ** 2).rank(), (As ** 3).rank()
            print(f'   s={sv}: rank C = {r1}, C^2 = {r2}, C^3 = {r3}  (dim {damb})')
        # spectral curve: x^{n-1-k} = q w(3+2w), x^k w(1+w)^{k+1} = s(3+2w)^2, lam = (n-1+kw)x
    print('\n== spectral curve (points of Spec R with x != 0, E = w x) ==')
    # k = 0: (1-4s)w^2 + (1-12s)w - 9s = 0 and lam^{n-1} = (n-1)^{n-1} w(3+2w)
    quad = (1 - 4 * s) * w ** 2 + (1 - 12 * s) * w - 9 * s
    U = symbols('U')
    P4 = (1 - 4 * s) ** 2 * U ** 2 + 27 * (1 - 36 * s) * U - 19683 * s
    for n in (3, 4):
        res = factor(resultant(quad, U - (n - 1) ** (n - 1) * w * (3 + 2 * w), w))
        print(f'   n={n}, k=0: Res_w = {res}')
        if n == 4:
            check('point: Res_w(quad, U - 27w(3+2w)) = P_s(U)', expand(res - P4) == 0)
        else:
            Q3 = (1 - 4 * s) ** 2 * U ** 2 + 4 * (1 - 36 * s) * U - 432 * s
            check('threefold: Res_w(quad, V - 4w(3+2w)) = Q_s(V)', expand(res - Q3) == 0)
    check('Q_s(4U/27)(27/4)^2 = P_s(U)  [(n-1)^{n-1} rescaling]',
          expand(Rational(27, 4) ** 2 * ((1 - 4 * s) ** 2 * (4 * U / 27) ** 2 + 4 * (1 - 36 * s) * (4 * U / 27) - 432 * s) - P4) == 0)
    # k >= 1: eliminate x
    for n, k in [(4, 1), (4, 2), (3, 1)]:
        H, L, C, N1 = data(n, k)
        a, b = n - 1 - k, k
        # x^a = w(3+2w), x^b w (1+w)^{k+1} = s (3+2w)^2, lam = (n-1+k w) x
        X = symbols('X')
        e1 = X ** a - w * (3 + 2 * w)
        e2 = X ** b * w * (1 + w) ** (k + 1) - s * (3 + 2 * w) ** 2
        r = factor(resultant(e1, e2, X))
        print(f'   ({n},{k}): Res_x = {r}')
        # eliminate to lam
        e3 = lam - (n - 1 + k * w) * X
        rr = factor(resultant(resultant(e1, e3, X), resultant(e2, e3, X), w))
        print(f'      lam-eliminant: {rr}')
        if (n, k) in paper:
            # nonzero part
            tz = factor(cancel(paper[(n, k)](lam) / lam ** (2 if k == 1 else 3)))
            check(f'({n},{k}) spectral curve eliminant divisible by paper P', cancel(rr / tz).is_polynomial(lam))
    print('\n== GKZ operators: symbols at theta_1 -> -x, theta_2 -> -H ==')
    t1, t2 = symbols('t1 t2')
    for n, k in CASES:
        H, L, C, N1 = data(n, k)
        P1 = t1 ** N1 + (-1) ** (n - 1 - k) * q * (t1 + 2 * t2) * (t1 - t2)
        P2 = t2 ** (k + 1) * (t2 - t1) - (-1) ** k * s * (t1 + 2 * t2) ** 2
        S1 = expand(P1.subs({t1: -x, t2: -H}, simultaneous=True))
        S2 = expand(P2.subs({t1: -x, t2: -H}, simultaneous=True))
        check(f'({n},{k}) symbol P1 = (-1)^a (x^N1 - qEL)', expand(S1 - (-1) ** N1 * (x ** N1 - q * E * L)) == 0)
        check(f'({n},{k}) symbol P2 = (-1)^k (H^(k+1)E - sL^2)', expand(S2 - (-1) ** k * (H ** (k + 1) * E - s * L ** 2)) == 0)
    print('\n== failures:', [nm for nm, c in OK if not c])
    return 0 if all(c for _, c in OK) else 1


if __name__ == '__main__':
    sys.exit(main())
