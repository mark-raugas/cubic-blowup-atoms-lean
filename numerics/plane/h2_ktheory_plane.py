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
"""Exact K-theory identities for the proof of (H2) (subsection S11.1, `subsec:blpl-H2`), with a formal twist
parameter x (classes e^{xh} in K(P) (x) C, written through their Chern characters).
  Phi+(G) = j_*(p^*G (x) O_E(E)),  Phi-(G) = j_*p^*G,  O(k) = O(kH);  cd = complex conjugation composed with duality.
Checks:
  1. chi(Phi+ e^{ah}, Phi+ e^{bh}) = chi_P(e^{(b-a)h}) = (b-a+1)(b-a+2)/2  (Phi+ is fully faithful);
  2. chi(O(k), Phi+ e^{xh}) = 0 and chi(Phi+ e^{xh}, O(k)) = -(x-k-2)(x-k-1)/2;
  3. on Phi+(K(P)): with v = r + d h + c h^2 and T = (x) O(-H), chi(v, Tv) = chi(v, T^2 v) = 2rc - d^2;
  4. Phi+(G) (x) O(L) = Phi-(G (x) O(3)) and cd(Phi+ e^{xh}) = -Phi-(e^{-conj(x) h});
  5. the window lines at x = 0: Phi+ O_P = j_*O_E(E); Phi+ O_P(-1) - chi(Phi+ O_P(-1), O(-1)) O(-1) = O(-f);
     cd(O(-f)) = O(f);
  6. (consistency) with x free, the window reality condition cd(w+) ~ w- (w- obtained by the mutations of the proof)
     forces Re x = 0, the same condition as the reality at psi = pi;
  7. (consistency) the line of P0 at psi = pi: at x = 0 it is Phi+(O_P) + mu Phi+(O_P(-1)) (one jump, across
     arg(P+ - P0), by a component on the line of P+; mu is the Stokes number of Remark S11.9, `sc` in the code), and
     reality cd(A) ~ A (x) O(L) forces mu = -3; without the jump (mu = 0) reality would force Re x = -3/2
     (s and t denote Re x and Im x in checks 4 and 6 and in the last line of check 7; the first printed line of check 7 writes s for mu).
Writes output/h2_ktheory_plane.txt.  Run: python -I h2_ktheory_plane.py   (a few seconds)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from ringY import *
import sympy as sp
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
x, a, b, k = sp.symbols('x a b k'); s, t = sp.symbols('s t', real=True)
def ex(c, v): return expn(scal(c, v))
def PhiP(c): return mul(ex(c, Hv), sub(expn(Ev), const(1)))
def PhiM(c): return mul(ex(c, Hv), sub(const(1), expn(scal(-1, Ev))))
def O(c): return ex(c, Hv)
def cd(v): return [sp.conjugate(c) for c in dual(v)]
B = [ch_line(i, j) for i in range(-1, 2) for j in range(-1, 2)]
assert sp.Matrix([[chi(b1, b2) for b2 in B] for b1 in B]).rank() == 9
def coord(v): return sp.Matrix([sp.expand(chi(bb, v)) for bb in B])
def same(u, v): return all(sp.simplify(e) == 0 for e in coord(sub(u, v)))
def prop(u, v): return sp.Matrix.hstack(coord(u), coord(v)).rank() <= 1
e1 = sp.factor(chi(PhiP(a), PhiP(b))); say('1. chi(Phi+ e^{ah}, Phi+ e^{bh}) =', e1)
assert sp.expand(e1 - (b - a + 1) * (b - a + 2) / 2) == 0
e2a = sp.expand(chi(O(k), PhiP(x))); e2b = sp.factor(chi(PhiP(x), O(k)))
say('2. chi(O(k), Phi+ e^{xh}) =', e2a, ';  chi(Phi+ e^{xh}, O(k)) =', e2b)
assert e2a == 0 and sp.expand(e2b + (x - k - 2) * (x - k - 1) / 2) == 0
r, d, c = sp.symbols('r d c')
def PhiPv(r, d, c):     # Phi+ of the class with ch = r + d h + c h^2
    return add(scal(r, PhiP(0)), scal(d, sub(PhiP(0), PhiP(-1))), scal(c, sub(sub(PhiP(0), scal(2, PhiP(-1))), scal(-1, PhiP(-2)))))
# ch O_P - ch O_P(-1) = h - h^2/2 ; ch O_P - 2 ch O_P(-1) + ch O_P(-2) = h^2 ; so d h = d (O - O(-1)) + (d/2) h^2
def vcls(r, d, c): return PhiPv(r, d, c + d / 2)
v = vcls(r, d, c)
def T(u, n=1): return mul(ex(-n, Hv), u)
e3a = sp.expand(chi(v, T(v))); e3b = sp.expand(chi(v, T(v, 2))); e3c = sp.expand(chi(v, v))
say('3. chi(v,Tv) =', e3a, '; chi(v,T^2 v) =', e3b, '; chi(v,v) =', e3c)
assert sp.expand(e3a - (2 * r * c - d**2)) == 0 and sp.expand(e3b - (2 * r * c - d**2)) == 0
say('4. Phi+(G) (x) O(L) = Phi-(G(3)):', same(mul(PhiP(x), ch_line(2, 1)), PhiM(x + 3)))
assert same(mul(PhiP(x), ch_line(2, 1)), PhiM(x + 3))
X = s + sp.I * t
ok4 = same(cd(PhiP(X)), scal(-1, PhiM(-(s - sp.I * t)))); say('   cd(Phi+ e^{xh}) = -Phi-(e^{-conj(x) h}):', ok4); assert ok4
def mutR(u, l): return sub(u, scal(sp.expand(chi(u, l)) / chi(l, l), l))
w0 = PhiP(0); wp = mutR(PhiP(-1), O(-1))
ok5 = (same(w0, ch_jE(0, 1)), prop(wp, ch_line(0, -1)), same(cd(ch_line(0, -1)), ch_line(0, 1)))
say('5. Phi+ O_P = j_*O_E(E), the mutation of Phi+ O_P(-1) past O(-H) spans O(-f), cd O(-f) = O(f):', ok5)
assert all(ok5)
# 6. consistency: window reality with x free
cs = sp.symbols('c0:9'); vv = [sum(cs[i] * B[i][j] for i in range(9)) for j in range(NB)]
sol = list(sp.linsolve([chi(vv, PhiP(kk)) for kk in range(3)] + [chi(vv, O(-1)), chi(O(0), vv), chi(O(1), vv)], cs))[0]
free = sorted(set().union(*[sp.sympify(e).free_symbols for e in sol]), key=str)
A0 = [[sp.expand(sum(sp.sympify(sol[i]).subs({g: (1 if g == f0 else 0) for g in free}) * B[i][j] for i in range(9))) for j in range(NB)] for f0 in free]
say('6. A0 := {v : chi(v, Phi+ K(P)) = chi(v, O(-1)) = chi(O, v) = chi(O(1), v) = 0} has dimension', len(A0),
    '; chi(O(2), A0) =', [chi(O(2), aa) for aa in A0])
wpX = mutR(PhiP(X - 1), O(-1)); bX = mutR(PhiP(X + 1), O(-1))
ys = sp.symbols('y0:3'); dd = sp.symbols('dd')
wm = add(bX, *[scal(ys[i], A0[i]) for i in range(3)], scal(dd, O(0)))
sl = sp.solve([chi(wm, aa) for aa in A0] + [chi(wm, O(0))], list(ys) + [dd], dict=True)[0]
wm = [sp.expand(cc.subs(sl)) for cc in wm]
M = sp.Matrix.hstack(coord(cd(wpX)), coord(wm))
minors = [sp.factor(sp.expand(M[i, 0] * M[j, 1] - M[j, 0] * M[i, 1])) for i in range(9) for j in range(i + 1, 9)]
g = sp.gcd_list([m for m in minors if m != 0])
say('   window reality cd(w+) ~ w-: gcd of the 2x2 minors =', sp.factor(g))
assert sp.simplify(g / s).is_number
# 7. the line of P0 at psi = pi
sc = sp.symbols('sc')
AP0 = add(PhiP(0), scal(sc, PhiP(-1)))
Mr = sp.Matrix.hstack(coord(cd(AP0)), coord(mul(AP0, ch_line(2, 1))))
mins7 = [sp.factor(sp.expand(Mr[i, 0] * Mr[j, 1] - Mr[j, 0] * Mr[i, 1])) for i in range(9) for j in range(i + 1, 9)]
sol7 = sp.solve([m for m in mins7 if m != 0], sc, dict=True)
say('7. A_P0(pi) = Phi+ O_P + s Phi+ O_P(-1): reality cd(A) ~ A (x) O(L) holds exactly for', sol7)
assert sol7 == [{sc: -3}] or [d for d in sol7 if sp.simplify(d[sc] + 3) == 0] == sol7
Mx = sp.Matrix.hstack(coord(cd(PhiP(X))), coord(mul(PhiP(X), ch_line(2, 1))))
mx = [sp.factor(sp.expand(Mx[i, 0] * Mx[j, 1] - Mx[j, 0] * Mx[i, 1])) for i in range(9) for j in range(i + 1, 9)]
gx = sp.gcd_list([m for m in mx if m != 0])
say('   without the jump: cd(Phi+ e^{xh}) ~ Phi+ e^{xh} (x) O(L), x = s + i t: gcd of the minors =', sp.factor(gx))
assert sp.simplify(gx / (2 * s + 3)).is_number
with open(os.path.join(HERE, 'output', 'h2_ktheory_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
