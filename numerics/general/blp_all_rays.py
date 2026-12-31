# SPDX-License-Identifier: BSD-3-Clause
"""Point blow-up of a cubic fourfold: the decompositions on all admissible rays 0 < theta < pi/3.

Checks, at the level of numerical classes, Table gc:tab:blp-rays of the paper:
  (a) every listed collection of six exceptional objects is numerically semiorthogonal with
      chi(E, E) = 1 (upper unitriangular Gram matrix), and its left and right triples span the
      same lattices as (j_*O_E(-2), j_*O_E(-1), pi^*O(-1)) and (O, pi^*O(1), j_*O_E);
  (b) the eigenvalue attached to each object has strictly increasing phase slope
      c_u(theta) = -Im(u e^{-i theta})/pi along the collection, with 0 (the atom) between the triples,
      at sample points (s, theta) of each interval;
  (c) consecutive intervals differ by the mutation of gc:lem:mutation at the tie between them:
      for a tied pair u_1, u_2 with u_2 - u_1 in e^{i psi*} R_{>0}, the segment <B_{u_2}, B_{u_1}>
      becomes <L_{B_{u_2}} B_{u_1}, B_{u_2}>, i.e. [B'_{u_1}] = [B_{u_1}] - chi(B_{u_2}, B_{u_1}) [B_{u_2}];
  (d) the non-admissible directions in (0, pi/3) are exactly pi/6 and {beta, pi/3 - beta} (beta < pi/3)
      or {beta - pi/3, 2pi/3 - beta} (beta > pi/3), on a grid of s.
Exact rational arithmetic for (a), (c); floating point for (b), (d).
Run:  python -I blp_all_rays.py > output/blp_all_rays.txt
"""
import itertools, math, cmath
import sympy as sp

H, E = sp.symbols('H E')

def red(p):
    """reduce in H^*(Bl_p P^5) = Q[H,E]/(HE, H^6, E^6, H^5 - E^5)"""
    p = sp.Poly(sp.expand(p), H, E)
    out = 0
    for (i, j), c in p.terms():
        if i > 0 and j > 0: continue
        if i + j > 5: continue
        out += c * H**i * E**j
    return sp.expand(out)

def integ(p):
    p = sp.Poly(red(p), H, E)
    return p.coeff_monomial(H**5) + p.coeff_monomial(E**5)

def ser(f, x, n=6):
    t = sp.symbols('t')
    return sp.series(f(t), t, 0, n).removeO().subs(t, x)

ex = lambda D: red(ser(sp.exp, D))
todd1 = lambda D: red(ser(lambda t: t / (1 - sp.exp(-t)), D))
itodd1 = lambda D: red(ser(lambda t: (1 - sp.exp(-t)) / t, D))
L = 3 * H - E
td = 1
for D in [H - E] * 5 + [E, H]:
    td = red(td * todd1(D))
td = red(td * itodd1(L))          # Todd class of the blow-up X~, restricted from B

def dual(ch):
    p = sp.Poly(ch, H, E)
    return sum(c * (-1)**(i + j) * H**i * E**j for (i, j), c in p.terms())

def chi(a, b):
    return integ(L * dual(a) * b * td)

P = lambda k: ex(k * H)
jE = lambda m: red(ex(-m * E) - ex(-(m + 1) * E))     # j_*O_E(m), O_E(1) = O(-E)|_E
a, b, c = jE(-2), jE(-1), jE(0)
Pm, P0, P1 = P(-1), P(0), P(1)
M, N, OmE = ex(E - H), ex(H - E), ex(-E)
Rmut = lambda X, Y: red(X - chi(X, Y) * Y)     # class of R_Y X  (X to the right of Y ... <X,Y> -> <Y, R_Y X>)
Lmut = lambda Y, X: red(X - chi(Y, X) * Y)     # class of L_Y X  (<Y,X> -> <L_Y X, Y>)
F0 = red(a - 3 * b + Pm)
F1 = Rmut(a, b)                 # R_{j_*O_E(-1)} j_*O_E(-2)
G = Rmut(a, M)                  # R_{O(E-H)} j_*O_E(-2)
Lam = Lmut(P0, P1)              # L_O pi^*O(1)
LN = Lmut(P0, N)                # L_O O(H-E)
names = {'a': a, 'b': b, 'c': c, 'Pm': Pm, 'P0': P0, 'P1': P1, 'M': M, 'N': N, 'OmE': OmE,
         'F0': F0, 'F1': F1, 'G': G, 'Lam': Lam, 'LN': LN}
print('checks of named classes:')
print('  [F0] = R_{Pm} R_b a      :', red(Rmut(Rmut(a, b), Pm) - F0) == 0)
print('  [L_b Pm] = [O(E-H)]      :', red(Lmut(b, Pm) - M) == 0)
print('  [R_c P1] = [O(H-E)]      :', red(Rmut(P1, c) - N) == 0)
print('  [L_O c]  = -[O(-E)]      :', red(Lmut(P0, c) + OmE) == 0)
print('  [L_b F0] = [R_M a]       :', red(Lmut(b, F0) - G) == 0)
print('  [L_Pm F0] = [R_b a]      :', red(Lmut(Pm, F0) - F1) == 0)
print('  [L_{O(-E)} L_O N] = -[Lam]:', red(Lmut(OmE, LN) + Lam) == 0 or red(Lmut(OmE, LN) - Lam) == 0)

# table: key -> (list of (object, eigenvalue)), left triple | right triple
T = {
 'A':   [('b', 'e2'), ('Pm', 'x1'), ('F0', 'e0'), ('P0', 'x0'), ('P1', 'x2'), ('c', 'e1')],
 'C':   [('M', 'x1'), ('b', 'e2'), ('F0', 'e0'), ('P0', 'x0'), ('P1', 'x2'), ('c', 'e1')],
 'B':   [('M', 'x1'), ('b', 'e2'), ('F0', 'e0'), ('P0', 'x0'), ('c', 'e1'), ('N', 'x2')],
 'A1':  [('b', 'e2'), ('F1', 'e0'), ('Pm', 'x1'), ('P0', 'x0'), ('P1', 'x2'), ('c', 'e1')],
 'A2':  [('a', 'e0'), ('b', 'e2'), ('Pm', 'x1'), ('Lam', 'x2'), ('P0', 'x0'), ('c', 'e1')],
 'C1':  [('M', 'x1'), ('G', 'e0'), ('b', 'e2'), ('Lam', 'x2'), ('P0', 'x0'), ('c', 'e1')],
 'D-':  [('a', 'e0'), ('M', 'x1'), ('b', 'e2'), ('Lam', 'x2'), ('P0', 'x0'), ('c', 'e1')],
 'B1':  [('M', 'x1'), ('b', 'e2'), ('F0', 'e0'), ('OmE', 'e1'), ('P0', 'x0'), ('N', 'x2')],
 'B2':  [('M', 'x1'), ('G', 'e0'), ('b', 'e2'), ('OmE', 'e1'), ('LN', 'x2'), ('P0', 'x0')],
 'D+':  [('M', 'x1'), ('G', 'e0'), ('b', 'e2'), ('Lam', 'x2'), ('OmE', 'e1'), ('P0', 'x0')],
}

def span_eq(objs, ref):
    Mx = sp.Matrix([[chi(names[o], r) for r in basis10] for o in objs])
    Mr = sp.Matrix([[chi(r0, r) for r in basis10] for r0 in ref])
    return Mx.rank() == 3 and Mx.col_join(Mr).rank() == 3

basis10 = [ex(k * H) for k in range(6)] + [ex(-k * E) for k in range(1, 5)]
print('\n(a) Gram matrices (chi(E_i, E_j), i > j must vanish) and spans')
ok_all = True
for key, row in T.items():
    cl = [names[o] for o, _ in row]
    lower = [chi(cl[i], cl[j]) for i in range(6) for j in range(i)]
    diag = [chi(x, x) for x in cl]
    okl = span_eq([o for o, _ in row[:3]], [a, b, Pm]); okr = span_eq([o for o, _ in row[3:]], [P0, P1, c])
    ok = all(v == 0 for v in lower) and all(v == 1 for v in diag) and okl and okr
    ok_all &= ok
    print('  %-3s lower = %s  diag = %s  spans %s %s  -> %s' % (key, lower, diag, okl, okr, 'OK' if ok else 'FAIL'))

# spectrum
def spectrum(s):
    Us = sp.Poly((1 - 4 * s)**2 * sp.Symbol('U')**2 + 27 * (1 - 36 * s) * sp.Symbol('U') - 19683 * s).nroots()
    Up = max(float(sp.re(u)) for u in Us); Um = min(float(sp.re(u)) for u in Us)
    up = Up ** (1 / 3); rS = (-Um) ** (1 / 3)
    z = cmath.exp(2j * math.pi / 3)
    ev = {'x%d' % k: up * z**k for k in range(3)}
    ev.update({'e%d' % k: -rS * z**k for k in range(3)})
    rho = up / rS
    beta = math.atan2(math.sqrt(3) * rho, 2 - rho)
    return ev, beta

slope = lambda u, th: -(u * cmath.exp(-1j * th)).imag / math.pi

def intervals(beta):
    """sorted ties in (0, pi/3) and the key of the decomposition on each interval"""
    if beta < math.pi / 3:
        ties = {'T3': beta, 'T1': math.pi / 3 - beta, 'T2': math.pi / 6}
        keys = ['A', 'A1', 'A2', 'D-'] if beta < math.pi / 6 else ['A', 'C', 'C1', 'D-']
    else:
        ties = {"T1'": beta - math.pi / 3, "T3'": 2 * math.pi / 3 - beta, 'T2': math.pi / 6}
        keys = ['B', 'C', 'C1', 'D+'] if beta < math.pi / 2 else ['B', 'B1', 'B2', 'D+']
    order = sorted(ties.items(), key=lambda kv: kv[1])
    return order, keys

print('\n(b), (c), (d) at sample s')
for s in [sp.Rational(1, 1000), sp.Rational(1, 300), sp.Rational(1, 100), sp.Rational(1, 50),
          sp.Rational(1, 30), sp.Rational(1, 20), sp.Rational(1, 12), sp.Rational(1, 8), sp.Rational(1, 5)]:
    ev, beta = spectrum(s)
    order, keys = intervals(beta)
    # (d): all directions of differences mod pi in (0, pi/3)
    allu = dict(ev); allu['0'] = 0
    dirs = set()
    for u, v in itertools.combinations(allu.values(), 2):
        d = cmath.phase(u - v) % math.pi
        if 1e-9 < d < math.pi / 3 - 1e-9: dirs.add(round(d, 9))
    okd = dirs == set(round(v, 9) for _, v in order)
    ends = [0.0] + [v for _, v in order] + [math.pi / 3]
    okb = True
    for i, key in enumerate(keys):
        for fr in (0.2, 0.5, 0.8):
            th = ends[i] + fr * (ends[i + 1] - ends[i])
            sl = [slope(ev[e], th) for _, e in T[key]]
            seq = sl[:3] + [0.0] + sl[3:]
            okb &= all(seq[k] < seq[k + 1] for k in range(6))
    # (c): mutation at each tie
    okc = True
    for i, (tname, psi) in enumerate(order):
        before, after = T[keys[i]], T[keys[i + 1]]
        pos_b = {e: k for k, (_, e) in enumerate(before)}; pos_a = {e: k for k, (_, e) in enumerate(after)}
        cls_b = {e: names[o] for o, e in before}; cls_a = {e: names[o] for o, e in after}
        changed = set()
        for e1, e2 in itertools.permutations(ev, 2):
            d = ev[e2] - ev[e1]
            if abs((cmath.phase(d) - psi + math.pi) % (2 * math.pi) - math.pi) < 1e-9:   # u2 - u1 in e^{i psi} R_{>0}
                okc &= pos_b[e2] + 1 == pos_b[e1] and pos_a[e1] + 1 == pos_a[e2]
                pred = Lmut(cls_b[e2], cls_b[e1])
                okc &= (red(pred - cls_a[e1]) == 0 or red(pred + cls_a[e1]) == 0) and red(cls_a[e2] - cls_b[e2]) == 0
                changed |= {e1, e2}
        for e in ev:
            if e not in changed: okc &= red(cls_a[e] - cls_b[e]) == 0
    ok_all &= okd and okb and okc
    print('  s = %-7s beta = %.4f  ties %s  keys %s  dirs %s  slopes %s  mutations %s'
          % (s, beta, ', '.join('%s=%.4f' % kv for kv in order), keys, okd, okb, okc))
print('\nALL CHECKS PASS' if ok_all else '\nSOME CHECK FAILED')
