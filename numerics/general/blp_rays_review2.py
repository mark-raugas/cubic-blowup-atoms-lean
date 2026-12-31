# SPDX-License-Identifier: BSD-3-Clause
"""Independent check of Table gc:tab:blp-rays.

Independent of blp_all_rays.py in this folder: no Todd class and no cohomology ring.
  * Euler pairings on X~ = Bl_p X come from line-bundle Euler characteristics only:
      chi(O(lH + kE)) = chi_X(O(l)) + sum_{i=1}^{k} chi_P3(O(-i))           (k >= 0)
                      = chi_X(O(l)) - sum_{i=0}^{|k|-1} chi_P3(O(i))         (k < 0),
    from 0 -> O(D - E) -> O(D) -> O_E(D) -> 0 and O_E(lH + kE) = O_P3(-k).
    K-classes are formal combinations of line bundles; N(X~) is the quotient by the radical of chi.
  * The table is not read: it is re-derived.  Start from D^A (beta < pi/3) or D^B (beta > pi/3) with the
    eigenvalue labels of the paper, Prop. prop:blp-natural; compute the eigenvalues from P_s
    (lem:blp-spectrum); at each non-admissible direction psi* in (0, pi/3), in increasing order, apply
    gc:lem:mutation to every tied pair (u_1, u_2), u_2 - u_1 in e^{i psi*} R_{>0}: the segment
    <B_{u_2}, B_{u_1}> must be consecutive and becomes <L_{B_{u_2}} B_{u_1}, B_{u_2}>.
  * Each derived row is compared with the paper's row (classes up to sign, eigenvalue labels), checked for
    numerical semiorthogonality including the orthogonality to pi^* N(A_X), and for the slope order
    (left triple < 0 < right triple, strictly increasing) at 25 points of each interval.
Run from this directory:  python -I blp_rays_review2.py > output/blp_rays_review2.txt
"""
import cmath, itertools, math
from fractions import Fraction as Fr
import sympy as sp

def chiX(l):        # chi(O_X(l)) for a cubic fourfold X: chi(O_P5(l)) - chi(O_P5(l - 3))
    f = lambda m: Fr((m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1), 120)
    return f(l) - f(l - 3)
chiP3 = lambda k: Fr((k + 3) * (k + 2) * (k + 1), 6)
def chi_lb(l, k):
    if k >= 0:
        return chiX(l) + sum(chiP3(-i) for i in range(1, k + 1))
    return chiX(l) - sum(chiP3(i) for i in range(0, -k))

def lb(l, k): return {(l, k): Fr(1)}
def add(*terms):
    out = {}
    for c, v in terms:
        for key, x in v.items(): out[key] = out.get(key, 0) + c * x
    return {k: x for k, x in out.items() if x != 0}
def chi(A, B):
    return sum(x * y * chi_lb(l2 - l1, k2 - k1) for (l1, k1), x in A.items() for (l2, k2), y in B.items())
Lmut = lambda Y, X: add((1, X), (-chi(Y, X), Y))       # [L_Y X]
Rmut = lambda X, Y: add((1, X), (-chi(X, Y), Y))       # [R_Y X]

# numerical Grothendieck group: rank of chi on a large spanning set
span = [lb(l, k) for l in range(-3, 4) for k in range(-4, 5)]
Gm = sp.Matrix([[chi(x, y) for y in span] for x in span])
print('rank of chi on line bundles O(lH+kE), |l|<=3, |k|<=4:', Gm.rank(), '(expected 8)')
def coords(v):     # functional coordinates: chi(span_i, v)
    return sp.Matrix([chi(x, v) for x in span])
def same(u, v):    # equality in N(X~) up to sign
    return (coords(u) - coords(v)).is_zero_matrix or (coords(u) + coords(v)).is_zero_matrix

a, b, c = add((1, lb(0, 2)), (-1, lb(0, 1))), add((1, lb(0, 1)), (-1, lb(0, 0))), add((1, lb(0, 0)), (-1, lb(0, -1)))
p = {k: lb(k, 0) for k in (-1, 0, 1)}
m, n, OmE = lb(-1, 1), lb(1, -1), lb(0, -1)
F1 = Rmut(a, b); F0 = Rmut(F1, p[-1]); G = Rmut(a, m); Lam = Lmut(p[0], p[1]); n1 = Lmut(p[0], n)
named = {'a': a, 'b': b, 'c': c, 'p-1': p[-1], 'O': p[0], 'p1': p[1], 'm': m, 'n': n, 'O(-E)': OmE,
         'F0': F0, 'F1': F1, 'G': G, 'Lam': Lam, "n'": n1}
print("[F0] = [a] - 3[b] + [p-1] (lem:blp-objects(3)):", same(F0, add((1, a), (-3, b), (1, p[-1]))))
print('chi(a,b) =', chi(a, b), ' chi(F1, p-1) =', chi(F1, p[-1]))
for lhs, rhs, txt in [(Lmut(b, p[-1]), m, 'L_b p-1 = m'), (Lmut(c, n), p[1], 'L_c n = p1'),
                      (Lmut(p[-1], F0), F1, 'L_p-1 F0 = F1'), (Lmut(b, F1), a, 'L_b F1 = a'),
                      (Lmut(m, G), a, 'L_m G = a'), (Lmut(p[0], c), OmE, 'L_O c = O(-E)'),
                      (Lmut(b, F0), G, 'L_b F0 = G'), (Lmut(OmE, n1), Lam, "L_O(-E) n' = Lam")]:
    sgn = '+' if (coords(lhs) - coords(rhs)).is_zero_matrix else ('-' if (coords(lhs) + coords(rhs)).is_zero_matrix else 'FAIL')
    print('  class identity %-18s sign %s' % (txt, sgn))

# pi^* N(A_X): combinations of O(lH), l = -2..2, with chi(O(kH), v) = 0 for k = 0, 1, 2
Ms = sp.Matrix([[chi(lb(k, 0), lb(l, 0)) for l in range(-2, 3)] for k in range(3)])
AX = [add(*[(Fr(int(v[i])) if v[i].is_integer else Fr(str(v[i])), lb(l, 0)) for i, l in enumerate(range(-2, 3))])
      for v in Ms.nullspace()]
print('dim pi^* N(A_X) =', len(AX))

def check_row(objs):
    cl = objs
    ok = all(chi(cl[i], cl[j]) == 0 for i in range(6) for j in range(i)) and all(chi(x, x) == 1 for x in cl)
    ok &= all(chi(v, x) == 0 for v in AX for x in cl[:3])        # Hom(pi^*A_X, left) = 0
    ok &= all(chi(x, v) == 0 for v in AX for x in cl[3:])        # Hom(right, pi^*A_X) = 0
    rk = sp.Matrix([[chi(x, y) for y in span] for x in cl + AX]).rank()
    return ok and rk == 8

def spectrum(sv):
    U = sp.Symbol('U')
    rts = sp.Poly((1 - 4 * sv)**2 * U**2 + 27 * (1 - 36 * sv) * U - 19683 * sv, U).nroots(n=30)
    Up = max(float(sp.re(r)) for r in rts); Um = min(float(sp.re(r)) for r in rts)
    up, rS = Up ** (1 / 3), (-Um) ** (1 / 3)
    z = cmath.exp(2j * math.pi / 3)
    ev = {'x%d' % k: up * z**k for k in range(3)}; ev.update({'e%d' % k: -rS * z**k for k in range(3)})
    return ev, cmath.phase(ev['x1'] - ev['e0'])
slope = lambda u, th: -(u * cmath.exp(-1j * th)).imag / math.pi

DA = [('b', 'e2'), ('p-1', 'x1'), ('F0', 'e0'), ('O', 'x0'), ('p1', 'x2'), ('c', 'e1')]
DB = [('m', 'x1'), ('b', 'e2'), ('F0', 'e0'), ('O', 'x0'), ('c', 'e1'), ('n', 'x2')]
# the table of the paper, transcribed (Table gc:tab:blp-rays); the output column '= table' compares with it
TABLE = {
 'beta<pi/6':      [DA, [('b','e2'),('F1','e0'),('p-1','x1'),('O','x0'),('p1','x2'),('c','e1')],
                    [('a','e0'),('b','e2'),('p-1','x1'),('Lam','x2'),('O','x0'),('c','e1')],
                    [('a','e0'),('m','x1'),('b','e2'),('Lam','x2'),('O','x0'),('c','e1')]],
 'pi/6<beta<pi/3': [DA, [('m','x1'),('b','e2'),('F0','e0'),('O','x0'),('p1','x2'),('c','e1')],
                    [('m','x1'),('G','e0'),('b','e2'),('Lam','x2'),('O','x0'),('c','e1')],
                    [('a','e0'),('m','x1'),('b','e2'),('Lam','x2'),('O','x0'),('c','e1')]],
 'pi/3<beta<pi/2': [DB, [('m','x1'),('b','e2'),('F0','e0'),('O','x0'),('p1','x2'),('c','e1')],
                    [('m','x1'),('G','e0'),('b','e2'),('Lam','x2'),('O','x0'),('c','e1')],
                    [('m','x1'),('G','e0'),('b','e2'),('Lam','x2'),('O(-E)','e1'),('O','x0')]],
 'beta>pi/2':      [DB, [('m','x1'),('b','e2'),('F0','e0'),('O(-E)','e1'),('O','x0'),('n','x2')],
                    [('m','x1'),('G','e0'),('b','e2'),('O(-E)','e1'),("n'",'x2'),('O','x0')],
                    [('m','x1'),('G','e0'),('b','e2'),('Lam','x2'),('O(-E)','e1'),('O','x0')]],
}
def rng(beta):
    if beta < math.pi / 6: return 'beta<pi/6'
    if beta < math.pi / 3: return 'pi/6<beta<pi/3'
    if beta < math.pi / 2: return 'pi/3<beta<pi/2'
    return 'beta>pi/2'

# thresholds of beta in s (lem:blp-spectrum(4)): rho = 1/2 at s_1, 1 at 1/36, 2 at s_2
for sv, want in [(sp.Rational(44281166, 10**10), math.pi / 6), (sp.Rational(1, 36), math.pi / 3),
                 (sp.Rational(959599851, 10**10), math.pi / 2)]:
    print('beta(%s) = %.8f, expected %.8f' % (sv, spectrum(sv)[1], want))

ALL = True
samples = [sp.Rational(1, 2000), sp.Rational(1, 400), sp.Rational(4, 1000), sp.Rational(5, 1000), sp.Rational(1, 100),
           sp.Rational(1, 40), sp.Rational(1, 37), sp.Rational(1, 35), sp.Rational(1, 25), sp.Rational(1, 15),
           sp.Rational(9, 100), sp.Rational(1, 10), sp.Rational(3, 20), sp.Rational(1, 5), sp.Rational(6, 25)]
for sv in samples:
    ev, beta = spectrum(sv)
    allu = dict(ev); allu['0'] = 0
    ties = sorted({round(cmath.phase(u - v) % math.pi, 10) for u, v in itertools.combinations(allu.values(), 2)
                   if 1e-9 < cmath.phase(u - v) % math.pi < math.pi / 3 - 1e-9})
    row = list(DA if beta < math.pi / 3 else DB)
    rows = [list(row)]
    okmut = True
    for psi in ties:
        cls = {e: o for o, e in row}
        for e1, e2 in itertools.permutations(ev, 2):
            d = ev[e2] - ev[e1]
            if abs(cmath.phase(d) - psi) < 1e-8:
                pos = {e: k for k, (_, e) in enumerate(row)}
                okmut &= pos[e2] + 1 == pos[e1] and (pos[e1] != 3)     # consecutive, not across the atom
                i = pos[e2]
                new = Lmut(named[row[i][0]], named[row[i + 1][0]])
                # find the name of the new class among the named objects
                nm = [k for k, v in named.items() if same(v, new)]
                row[i], row[i + 1] = ((nm[0] if nm else '?'), e1), row[i]
        rows.append(list(row))
    ends = [0.0] + list(ties) + [math.pi / 3]
    okslope = True
    for k, r in enumerate(rows):
        for fr in [j / 26 for j in range(1, 26)]:
            th = ends[k] + fr * (ends[k + 1] - ends[k])
            sl = [slope(ev[e], th) for _, e in r]
            seq = sl[:3] + [0.0] + sl[3:]
            okslope &= all(seq[j] < seq[j + 1] for j in range(6))
    okgram = all(check_row([named[o] for o, _ in r]) for r in rows)
    oktable = len(rows) == 4 and all([(o, e) for o, e in r] == d for r, d in zip(rows, TABLE[rng(beta)]))
    ALL &= okmut and okslope and okgram and oktable
    print('s = %-10s beta = %.5f %-15s ties %s | consecutive %s slopes %s gram+A_X %s = table %s'
          % (sv, beta, rng(beta), ['%.4f' % t for t in ties], okmut, okslope, okgram, oktable))
    if not oktable:
        for r in rows: print('     derived:', r)
print('\nALL CHECKS PASS' if ALL else '\nSOME CHECK FAILED')
