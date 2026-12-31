# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
#
# Redistribution and use in source and binary forms, with or without modification, are permitted
# provided that the following conditions are met:
# 1. Redistributions of source code must retain the above copyright notice, this list of conditions
#    and the following disclaimer.
# 2. Redistributions in binary form must reproduce the above copyright notice, this list of
#    conditions and the following disclaimer in the documentation and/or other materials provided
#    with the distribution.
# 3. Neither the name of the copyright holder nor the names of its contributors may be used to
#    endorse or promote products derived from this software without specific prior written
#    permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR
# IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
# FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR
# CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER
# IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
# OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Exact K-theory of X~ = Bl_P X (HRR on the ambient part): Euler pairings, Orlov's collection, the class of the
plane and the rank-3 lattice K_num(A_X) for X very general in C_8. Output: output/ktheory_plane.txt."""
import sympy as sp
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringY import *

out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); out.append(s)

# pi^*[P] in the ambient H^4 = <H^2, Hf, f^2>: int pi^*P . (H^2, Hf, f^2) = (1, 1, -2)
a, b, c = sp.symbols('a b c')
Pc = add(scal(a, mono(2, 0)), scal(b, mono(1, 1)), scal(c, mono(0, 2)))
sol = sp.solve([integX(mul(Pc, mono(2, 0))) - 1, integX(mul(Pc, mono(1, 1))) - 1, integX(mul(Pc, mono(0, 2))) + 2], [a, b, c])
Pv = [sp.sympify(x).subs(sol) for x in Pc]
pt = scal(sp.Rational(1, 3), mono(4, 0))
say('pi^*[P] =', sol, '; int (pi^*P)^2 =', integX(mul(Pv, Pv)), '(P^2 = 3); int pi^*P.H^2 =', integX(mul(Pv, mono(2, 0))))
say('c_2(N_{P/X}) = 3, c_1 = 0, so ch(O_P) = [P] - pt/4 on X')
chOP = sub(Pv, scal(sp.Rational(1, 4), pt))
chOPk = lambda k: mul(chOP, ch_line(k, 0))
say('chi(O_P,O_P) =', chi(chOP, chOP), '; chi(O,O_P) =', chi(const(1), chOP), '; chi(O_P(1),O_P) =', chi(chOPk(1), chOP))
say('checks: chi(O,O) =', chi(const(1), const(1)), '; chi(O, O(H)) =', chi(const(1), ch_line(1, 0)),
    '(= h^0(O_X(1)) = 6); chi(O,O(f)) =', chi(const(1), ch_line(0, 1)), '(= 3); chi(O,O(E)) =', chi(const(1), ch_line(1, -1)))

# Orlov collection after pi^*A_X
names = ['O', 'O(H)', 'O(2H)', 'jO_E', 'jO_E(H)', 'jO_E(2H)']
chs = [ch_line(0, 0), ch_line(1, 0), ch_line(2, 0), ch_jE(0, 0), ch_jE(1, 0), ch_jE(2, 0)]
G = sp.Matrix(6, 6, lambda i, j: chi(chs[i], chs[j]))
say('Orlov <pi*A_X, O, O(H), O(2H), jO_E, jO_E(H), jO_E(2H)>: Gram chi(E_i,E_j) =', G.tolist())

# K_num(A_X): A_X = {v : chi(O(k), v) = 0, k = 0,1,2}; lattice spanned by O(k), O_P(k)
gens = {'O(%d)' % k: ch_line(k, 0) for k in range(-2, 6)}
gens.update({'O_P(%d)' % k: chOPk(k) for k in range(-2, 4)})
gn = list(gens)
# coordinates: ch in the 6-dim algebraic part of H*(X) seen through int over pairing with a basis
probe = [const(1), mono(1, 0), mono(2, 0), Pv, mono(3, 0), mono(4, 0)]
coord = lambda v: [integX(mul(v, p)) for p in probe]
M = sp.Matrix([coord(gens[n]) for n in gn]).T
say('rank of <O(k), O_P(k)> in H*_alg(X) (numerical classes) =', M.rank())
# integral basis of the lattice via Smith/HNF of the coefficient lattice
lat = sp.Matrix([coord(gens[n]) for n in gn])
# A_X part: integer combinations sum c_n gens[n] with chi(O(k), .) = 0
cons = sp.Matrix([[chi(ch_line(k, 0), gens[n]) for n in gn] for k in range(3)])
ker = cons.nullspace()
say('dimension of the A_X-part of the span:', len(ker))
# lambda_1, lambda_2: projections as in Kuznetsov / AT (classes of A_2) and lambda_P from O_P(1)
def proj_class(v):
    """left projection to A_X: v - sum c_k O(k) with chi(O(k), result) = 0 (solved exactly)"""
    cs = sp.symbols('c0:3')
    w = sub(v, add(*[scal(cs[k], ch_line(k, 0)) for k in range(3)]))
    sl = sp.solve([chi(ch_line(k, 0), w) for k in range(3)], cs)
    return [sp.sympify(x).subs(sl) for x in w], sl
lam1, s1 = proj_class(ch_line(3, 0))
lam2, s2 = proj_class(ch_line(4, 0))
lamP, sP = proj_class(chOPk(1))
lamP0, sP0 = proj_class(chOP)
basisA = {'l1 = pr O(3)': lam1, 'l2 = pr O(4)': lam2, 'lP = pr O_P(1)': lamP, 'lP0 = pr O_P': lamP0}
say('projections (coefficients of O, O(1), O(2) subtracted):', {'O(3)': s1, 'O(4)': s2, 'O_P(1)': sP, 'O_P': sP0})
nm = list(basisA)
Gm = sp.Matrix(4, 4, lambda i, j: chi(basisA[nm[i]], basisA[nm[j]]))
say('chi on', nm, '=', Gm.tolist())

# ---------- integral lattice K_num(A_X) ------------------------------------------------------------------------
from flint import fmpz_mat
line = mul(Pv, mono(1, 0))                                 # class of a line in P: h.P on X
cc = sp.symbols('cc'); chl = add(line, scal(cc, pt))
cv = sp.solve(chi(const(1), chl) - 1, cc)[0]; chl = [sp.sympify(x).subs(cc, cv) for x in chl]
cls = {}
for k in range(-3, 7): cls['O(%d)' % k] = ch_line(k, 0)
for k in range(-3, 4): cls['O_P(%d)' % k] = chOPk(k)
for k in range(-2, 3): cls['O_l(%d)' % k] = mul(chl, ch_line(k, 0))
cls['O_pt'] = pt
ref = [ch_line(k, 0) for k in range(5)] + [chOP]
Gref = sp.Matrix(6, 6, lambda i, j: chi(ref[i], ref[j]))
def rowof(v): return [int(chi(r, v)) for r in ref]          # chi(ref_j, v): integer coordinates
def ch_from_row(r):
    y = Gref.solve(sp.Matrix(list(r)))
    return add(*[scal(y[i], ref[i]) for i in range(6)])
def hnf_rows(rows):
    H = fmpz_mat([list(r) for r in rows]).hnf()
    return [[int(H[i, j]) for j in range(H.ncols())] for i in range(H.nrows()) if any(H[i, j] != 0 for j in range(H.ncols()))]
rowsZ = hnf_rows([rowof(cls[n]) for n in cls])
say('Z-rank of the lattice spanned by O(k), O_P(k), O_l(k), O_pt (numerical classes):', len(rowsZ))
Bz = [ch_from_row(r) for r in rowsZ]
# A_X-part: v = sum n_i Bz_i with chi(O(k), v) = 0, k = 0,1,2 (integer kernel, saturated)
C3 = fmpz_mat([[int(chi(ch_line(k, 0), b)) for b in Bz] for k in range(3)])
# integer kernel via HNF of [C3^T | I]
aug = fmpz_mat([[int(C3[k, i]) for k in range(3)] + [1 if j == i else 0 for j in range(6)] for i in range(6)]).hnf()
kerZ = [[int(aug[i, 3 + j]) for j in range(6)] for i in range(6) if all(aug[i, k] == 0 for k in range(3))]
lamb = [add(*[scal(r[i], Bz[i]) for i in range(6)]) for r in kerZ]
Gl = sp.Matrix(len(lamb), len(lamb), lambda i, j: chi(lamb[i], lamb[j]))
say('K_num(A_X) has rank', len(lamb), '; chi-Gram on an HNF basis =', Gl.tolist(), '; det =', Gl.det())
# a reduced basis: lambda_1, lambda_2 spanning A_2 (classes of the paper) and lambda_3
def express(v):
    """coordinates of an A_X class v in the HNF basis lamb (must be integral)"""
    A = sp.Matrix([[integX(mul(l, p)) for l in lamb] for p in probe])
    b = sp.Matrix([integX(mul(v, p)) for p in probe])
    return list(A.solve_least_squares(b))
import itertools
A2Q = [lam1, lam2]                     # pr O(3), pr O(4): a Q-basis of A_2 (x) Q
def in_A2(v):
    M = sp.Matrix([[integX(mul(u, p)) for u in A2Q + [v]] for p in probe]); return M.rank() <= 2
small = []
for t in itertools.product(range(-4, 5), repeat=3):
    if not any(t): continue
    v = add(*[scal(t[i], lamb[i]) for i in range(3)])
    small.append((chi(v, v), t, in_A2(v)))
roots = sorted(set((t for c, t, a in small if c == -2 and a)))
say('classes in K_num(A_X) cap A_2(x)Q with chi(v,v) = -2 (coefficients <= 4 on the HNF basis):', roots)
# the A_2-sublattice: t in Z^3 with ch_2(v(t)) . (3P - h^2) = 0
fP = sub(scal(3, Pv), mono(2, 0))
func = [integX(mul(l, fP)) for l in lamb]
den = sp.lcm([sp.denom(x) for x in func]); func = [int(x * den) for x in func]
aug = fmpz_mat([[func[i]] + [1 if j == i else 0 for j in range(3)] for i in range(3)]).hnf()
kA2 = [[int(aug[i, 1 + j]) for j in range(3)] for i in range(3) if aug[i, 0] == 0]
A2b = [add(*[scal(r[i], lamb[i]) for i in range(3)]) for r in kA2]
say('A_2 sublattice: chi-Gram on its HNF basis =', [[chi(a, b) for b in A2b] for a in A2b])
# reduce to chi = [[-2,1],[1,-2]]
best = None
for t in itertools.product(range(-5, 6), repeat=4):
    a1 = add(scal(t[0], A2b[0]), scal(t[1], A2b[1])); a2 = add(scal(t[2], A2b[0]), scal(t[3], A2b[1]))
    if t[0]*t[3] - t[1]*t[2] in (1, -1) and chi(a1, a1) == -2 and chi(a2, a2) == -2 and chi(a1, a2) == 1:
        best = (a1, a2); break
V1, V2 = best
r1 = express(V1); r2 = express(V2)
done = None
for t in itertools.product(range(-4, 5), repeat=3):
    if sp.Matrix([r1, r2, list(t)]).det() in (1, -1):
        V3c = add(*[scal(t[i], lamb[i]) for i in range(3)])
        key = (abs(chi(V1, V3c)) + abs(chi(V2, V3c)), abs(chi(V3c, V3c)))
        if done is None or key < done[0]: done = (key, t, V3c)
_, r3, V3 = done
Gb = sp.Matrix(3, 3, lambda i, j: chi([V1, V2, V3][i], [V1, V2, V3][j]))
say('basis lambda_1, lambda_2 (A_2), lambda_3 of K_num(A_X): HNF coefficients', r1, r2, r3, '; chi-Gram =', Gb.tolist(), '; det =', Gb.det())
LAMBDA = {'lambda1': V1, 'lambda2': V2, 'lambda3': V3}
# express in terms of O(k), O_P(k): solve with the generators O(0..5), O_P(0), O_P(1)
gl = [ch_line(k, 0) for k in range(6)] + [chOP, chOPk(1)]
for nmv, v in LAMBDA.items():
    cs = sp.symbols('y0:8')
    eqs = [integX(mul(sub(v, add(*[scal(cs[i], gl[i]) for i in range(8)])), p)) for p in probe]
    sl = sp.solve(eqs, cs, dict=True)[0]
    free = [c for c in cs if c not in sl]
    sl = {c: sp.sympify(sl.get(c, c)).subs({f: 0 for f in free}) for c in cs}
    say('  %s =' % nmv, ' + '.join('(%s)%s' % (sl[cs[i]], (['O(%d)' % k for k in range(6)] + ['O_P', 'O_P(1)'])[i]) for i in range(8) if sl[cs[i]] != 0))
_ev = [complex(sp.N(x, 30)).real for x in sp.Matrix(-Gb).eigenvals(multiple=True)]
say('Mukai form -chi: eigenvalues %s ; signature (%d, %d)' % (', '.join('%.6f' % x for x in sorted(_ev)), sum(x > 0 for x in _ev), sum(x < 0 for x in _ev)))
# ---- the window decomposition <O(-H), O(-f), j_*O_E(E), pi^*A_X, O, O(f), O(H)> -------------------------------
_chP = add(scal(-1, mono(2, 0)), scal(2, mono(1, 1)), scal(-1, mono(0, 2)), scal(sp.Rational(-1, 12), mono(3, 1)))
_O = lambda k: ch_line(k, 0)
_lam = [add(scal(sp.Rational(-19, 3), _O(0)), scal(5, _O(1)), scal(-2, _O(2)), scal(sp.Rational(1, 3), _O(3))),
        add(scal(3, _O(0)), scal(sp.Rational(-19, 3), _O(1)), scal(5, _O(2)), scal(-2, _O(3)), scal(sp.Rational(1, 3), _O(4))),
        sub(_chP, _O(0))]
_seq = [('O(-H)', ch_line(-1, 0)), ('O(-f)', ch_line(0, -1)), ('jO_E(E)', ch_jE(0, 1)), ('O', _O(0)), ('O(f)', ch_line(0, 1)), ('O(H)', _O(1))]
say('window decomposition: Gram chi(E_i,E_j) of', [n for n, _ in _seq], '=', [[chi(a, b) for _, b in _seq] for _, a in _seq])
say('  chi(pi^*lambda_i, E_j), j <= 3:', [[chi(l, e) for _, e in _seq[:3]] for l in _lam],
    '; chi(E_j, pi^*lambda_i), j >= 4:', [[chi(e, l) for _, e in _seq[3:]] for l in _lam])
say('  lambda Gram on X~ (pi^* preserves chi):', [[chi(a, b) for b in _lam] for a in _lam])
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'ktheory_plane.txt'), 'w').write('\n'.join(out) + '\n')
