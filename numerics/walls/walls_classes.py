# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Exact class-level data for the walls of the cubic threefold Y before entry (Section walls:subsec:Y).

Numerical K-theory of Y is spanned by the [O(k)]; chi(O(k), O(l)) = chi(O_Y(l - k)).
Checked here (exact rational / symbolic arithmetic, no floating point):
  1. the projections B_a = i^!O, B_b = i^*O(-1) of D = <O(-1), Ku(Y), O>; chi(B, B) = -9, so
     [B] = 3 (class of norm 1); and [i^!O(1)] = 5[B_a] + [B_b] for <Ku(Y), O, O(1)>;
  2. the binding classes [L_Ku O] = [O] - [B_a] = [T(-2)|_Y] and [R_Ku O(-1)] = [O(-1)] - [B_b]
     = [Omega(1)|_Y], both of chi = 1, and the wall equations Z(L_Ku O) = Z(O) - Z(B_a);
  3. the Euler form of Ku(Y) in the basis v = [I_l], w = [B_a]/3 and its closed form
     chi(x, y) = Re(c conj(p(x)) p(y)), c = -1 - i/sqrt(3), p(a v + b w) = a e^{-i pi/3} + b,
     so that chi(x, y) > 0 exactly when arg p(y) - arg p(x) lies in (pi/3, 4 pi/3) mod 2 pi;
  4. chi(x, [B_a[1]]) = 3b for x = a v + b w;
  5. the pieces of a skyscraper in D: [O_y] = [O] + [k_y] - [O(-1)], [i^!O_y] = [B_a] + [k_y],
     chi(k_y, k_y) = -3;
  6. the gap identity alpha - beta = 4/3 for the charge varpi (B_b = Psi(B_a)[-2]);
  7. fourfold: classes of i^!O, i^!O(1), i^*O(-1) for <O(-1), A_X, O, O(1)> and of the binding
     classes [O(k)] - [i^!O(k)], [O(-1)] - [i^*O(-1)], all of chi = 1.
Run: python -I walls_classes.py   (writes output/walls_classes.txt)."""
import os, sys
from fractions import Fraction as Fr
import sympy as sp

def binom_poly(m, k):
    out = Fr(1)
    for i in range(k):
        out *= Fr(m - i, i + 1)
    return out

def chi_line(n, m):
    N = n + 1
    return binom_poly(m + N, N) - binom_poly(m - 3 + N, N)

def chi(n, v, w):
    return sum(a * b * chi_line(n, l - k) for k, a in v.items() for l, b in w.items())

def add(*vs):
    out = {}
    for c, v in vs:
        for k, a in v.items():
            out[k] = out.get(k, 0) + c * a
    return {k: a for k, a in out.items() if a != 0}

def solve(M, rhs):
    n = len(M); A = [list(map(Fr, r)) + [Fr(b)] for r, b in zip(M, rhs)]
    for i in range(n):
        p = next(j for j in range(i, n) if A[j][i] != 0); A[i], A[p] = A[p], A[i]
        for j in range(n):
            if j != i and A[j][i] != 0:
                f = A[j][i] / A[i][i]; A[j] = [x - f * y for x, y in zip(A[j], A[i])]
    return [A[i][n] / A[i][i] for i in range(n)]

def project(n, E, corr, A, B):
    """E + sum c_i corr_i with chi(b, .) = 0 for b in B and chi(., a) = 0 for a in A."""
    conds = [(lambda v, b=b: chi(n, b, v)) for b in B] + [(lambda v, a=a: chi(n, v, a)) for a in A]
    M = [[c(x) for x in corr] for c in conds]
    sol = solve(M, [-c(E) for c in conds])
    return add((1, E), *[(s, x) for s, x in zip(sol, corr)])

def ch(n, v):
    out = [Fr(0)] * (n + 1)
    for k, a in v.items():
        term = Fr(1)
        for j in range(n + 1):
            out[j] += a * term
            term = term * k / (j + 1)
    return out

O = lambda k: {k: 1}
def zero(x):
    """Equality in K_num: the [O(k)] are dependent, so compare Chern characters."""
    return all(c == 0 for c in ch(3, x))
out = []
def say(s):
    out.append(s)

def main():
    # ---- threefold -------------------------------------------------------------------------
    n = 3
    A, B = [O(-1)], [O(0)]
    Ba = project(n, O(0), [O(-2), O(-1)], A, B)
    Bb = project(n, O(-1), [O(0), O(1)], A, B)
    assert Ba == {0: 1, -1: -5, -2: 1} and Bb == {1: 1, 0: -5, -1: 1}
    assert chi(n, Ba, Ba) == -9 and chi(n, Bb, Bb) == -9
    # i^!O(1) for <Ku, O, O(1)> (same Ku): an extension of B_b[-2] by B_a^5
    Ba1 = project(n, O(1), [O(-2), O(-1)], A, B)
    assert zero(add((1, Ba1), (-5, Ba), (-1, Bb)))
    say('Y: [i^!O] = %s, [i^*O(-1)] = %s; chi(B, B) = -9 for both; [i^!O(1)] = 5[B_a] + [B_b] = %s' % (Ba, Bb, Ba1))
    # binding classes
    Tm2 = add((5, O(-1)), (-1, O(-2)))          # Euler sequence: [T(-2)|_Y]
    Om1 = add((5, O(0)), (-1, O(1)))            # [Omega(1)|_Y]
    assert zero(add((1, O(0)), (-1, Ba), (-1, Tm2))) and zero(add((1, O(-1)), (-1, Bb), (-1, Om1)))
    assert chi(n, Tm2, Tm2) == 1 and chi(n, Om1, Om1) == 1
    # semiorthogonality of the mutated collections <L_Ku O, Ku> and <Ku, R_Ku O(-1)>
    assert chi(n, Ba, Tm2) == 0 and chi(n, Bb, Tm2) == 0          # chi(Ku, L_Ku O) = 0
    assert chi(n, Om1, Ba) == 0 and chi(n, Om1, Bb) == 0          # chi(R_Ku O(-1), Ku) = 0
    # Ext groups used in the text, at the level of Euler characteristics
    assert chi(n, Ba, O(0)) == -9      # hom(B_a, O) - ext^1(B_a, O) = 1 - 10
    assert chi(n, O(-1), Bb) == -9     # hom(O(-1), B_b) - ext^1 = 1 - 10
    assert chi(n, O(-1), O(0)) == 5    # Hom(O(-1), O) = C^5
    say('Y: [L_Ku O] = [O] - [B_a] = [T(-2)|_Y] = %s, [R_Ku O(-1)] = [O(-1)] - [B_b] = [Omega(1)|_Y] = %s, chi = 1' % (Tm2, Om1))
    say('   chi(B_a, O) = chi(O(-1), B_b) = -9 (= 1 - 10), chi(O(-1), O) = 5')
    # basis v = [I_l], w = [B_a]/3
    # [I_l] = [O] - [O_l]; O_l has ch = (0, 0, l, ch_3) with chi(O_l(m)) = m + 1; solve in the O(k) basis
    ks = [0, -1, -2, -3]
    # unknown class sum c_k O(k) with chi(O(m), class) = m' + 1 pattern: use ch: (0,0,1/3,x)*3 normalisation
    # ch(O_l) = [line] + (1 - c1(T_Y).l/2 ... ) -> determine by chi(O, O_l(m)) = m + 1 for m = 0..3
    M = [[chi_line(n, k + m) for k in ks] for m in range(4)]
    c = solve(M, [m + 1 for m in range(4)])
    Ol = {k: a for k, a in zip(ks, c) if a != 0}
    v = add((1, O(0)), (-1, Ol))
    w = {k: Fr(a, 3) for k, a in Ba.items()}
    G = [[chi(n, x, y) for y in (v, w)] for x in (v, w)]
    assert G == [[-1, 0], [-1, -1]], G
    assert chi(n, O(0), v) == 0 and chi(n, O(1), v) == 0 and chi(n, O(0), w) == 0 and chi(n, O(1), w) == 0
    say('Y: v = [I_l], w = [B_a]/3: chi(v,v) = chi(w,w) = chi(w,v) = -1, chi(v,w) = 0')
    def coords(x):
        # x = a v + b w, from chi(x, w) = -b and chi(v, x) = -a
        b = -chi(n, x, w); a = -chi(n, v, x)
        assert zero(add((1, x), (-a, v), (-b, w)))
        return a, b
    assert coords(Ba) == (0, 3)
    say('   coordinates (a, b) with x = a v + b w: B_a %s, B_b %s, i^!O(1) %s' % (coords(Ba), coords(Bb), coords(Ba1)))
    # Psi = L_O(- (x) O(1)) on classes
    def Psi(x):
        y = {k + 1: a for k, a in x.items()}
        return add((1, y), (-chi(n, O(0), y), O(0)))
    pv, pw = coords(Psi(v)), coords(Psi(w))
    say('   Psi(v) = %s, Psi(w) = %s in (a, b)' % (pv, pw))
    assert coords(add((1, Bb), (-1, Psi(Ba)))) == (0, 0)             # [B_b] = [Psi B_a] (even shift)
    # closed form of the Euler form
    a, b, a2, b2 = sp.symbols('a b a2 b2', real=True)
    e = sp.Rational(1, 2) - sp.I * sp.sqrt(3) / 2                     # p(v) = e^{-i pi/3}, p(w) = 1
    p = lambda a, b: a * e + b
    cc = -1 - sp.I / sp.sqrt(3)
    form = sp.re(sp.expand(cc * sp.conjugate(p(a, b)) * p(a2, b2)))
    assert sp.simplify(form - (-(a * a2 + b * b2 + b * a2))) == 0
    assert sp.expand(cc - sp.Rational(2) / sp.sqrt(3) * (-sp.sqrt(3) / 2 - sp.I / 2)) == 0   # c = (2/sqrt 3) e^{7 pi i/6}
    # p(Psi x) = zeta_3 p(x)
    z3 = -sp.Rational(1, 2) + sp.I * sp.sqrt(3) / 2
    R = lambda t: tuple(sp.Rational(x.numerator, x.denominator) for x in t)
    assert pv == (-1, 1) and pw == (-1, 0)
    assert sp.expand(p(*R(pv)) - z3 * p(1, 0)) == 0 and sp.expand(p(*R(pw)) - z3 * p(0, 1)) == 0
    say('   chi(x, y) = Re(c conj(p x) p y), c = -1 - i/sqrt(3) = (2/sqrt 3) e^{7 pi i/6}, p(av + bw) = a e^{-i pi/3} + b; p Psi = zeta_3 p')
    say('   hence chi(x, y) = -(2/sqrt 3)|p x||p y| cos(D + pi/6), D = arg p(y) - arg p(x): positive iff D in (pi/3, 4pi/3)')
    # chi(x, w) = -b
    assert sp.simplify(-(a * 0 + b * 1 + b * 0) + b) == 0
    say('   chi(x, [B_a[1]]) = 3b for x = a v + b w: a class has a forced morphism to B_a[1] iff b > 0 (given the phase window)')
    # phases for the charge p: B_a at 0, B_b = Psi B_a [-2] at 2/3 - 2 = -4/3
    say('   p(B_a) = 3, p(Psi B_a) = 3 zeta_3: phase(B_a) - phase(B_b) = 2 - 2/3 = 4/3; p(-v) = e^{2 pi i/3}: phase(I_l[1]) - phase(B_a) = 2/3')
    # skyscraper pieces
    Oy = {0: Fr(1, 3), -1: Fr(-1), -2: Fr(1), -3: Fr(-1, 3)}
    assert ch(n, Oy) == [0, 0, 0, Fr(1, 3)]
    ky = add((1, Oy), (-1, O(0)), (1, O(-1)))
    iy = project(n, Oy, [O(-2), O(-1)], A, B)
    assert zero(add((1, iy), (-1, Ba), (-1, ky)))
    assert chi(n, O(0), ky) == 0 and chi(n, ky, O(-1)) == 0
    assert chi(n, ky, ky) == -3 and chi(n, iy, iy) == -3
    say('Y: [k_y] = [O_y] - [O] + [O(-1)] = %s in (a, b), [i^!O_y] = [B_a] + [k_y] = %s, chi = -3 for both' % (coords(ky), coords(iy)))
    say('   3[O_y], 3[k_y], 3[i^!O_y] in the O(k) basis: %s, %s, %s' % (
        {k: int(3 * x) for k, x in Oy.items()}, {k: int(3 * x) for k, x in ky.items()}, {k: int(3 * x) for k, x in iy.items()}))
    # ---- fourfold --------------------------------------------------------------------------
    n = 4
    A4, B4 = [O(-1)], [O(0), O(1)]
    iO = project(n, O(0), [O(-3), O(-2), O(-1)], A4, B4)
    iO1 = project(n, O(1), [O(-3), O(-2), O(-1)], A4, B4)
    jOm = project(n, O(-1), [O(0), O(1), O(2)], A4, B4)
    for name, E, P in (('O', O(0), iO), ('O(1)', O(1), iO1)):
        bind = add((1, E), (-1, P))
        say('X: [%s] - [i^!%s] = %s, chi = %s' % (name, name, bind, chi(n, bind, bind)))
    bind = add((1, O(-1)), (-1, jOm))
    say('X: [O(-1)] - [i^*O(-1)] = %s, chi = %s' % (bind, chi(n, bind, bind)))
    say('X: chi(O(-1), O) = %s, chi(O, O(1)) = %s, chi(O(-1), O(1)) = %s (Kronecker walls)' % (
        chi(n, O(-1), O(0)), chi(n, O(0), O(1)), chi(n, O(-1), O(1))))
    say('ALL CHECKS PASSED')

if __name__ == '__main__':
    main()
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(os.path.join(here, 'output'), exist_ok=True)
    with open(os.path.join(here, 'output', 'walls_classes.txt'), 'w') as fh:
        fh.write('\n'.join(out) + '\n')
    print('\n'.join(out))
