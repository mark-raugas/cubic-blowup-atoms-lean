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
"""The two-variable frame of the ambient quantum ring (Lemma lem:blpl-iso): in the Batyrev ring
R_sigma = Q[sigma][H, f]/(f^3 - E L, H^3 E - sigma L^2) (E = H - f, L = 2H + f), the nine elements L f^a H^b,
(a, b) in {(0,0),(1,0),(2,0),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3)} (the monomials of Lemma lem:blpl-H0(1)), form a basis
of L R_sigma for every sigma: they are the quantum products f^{*a} * H^{*b} in the ambient quantum ring, and a 9 x 9
minor of their coordinates (normal forms for a Groebner basis over Q[sigma]) is the constant 72.
Also the classical Gram matrix int_{X~} f^{a+a'} H^{b+b'} of the nine classes f^a H^b in H^*_amb (determinant 648), which
gives the basis property for every sigma by triangularity (quantum corrections lower the degree).
Writes output/h3_frame_plane.txt.  Run: python -I h3_frame_plane.py   (about 10 s)."""
import os, itertools
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []
def say(*a):
    m = ' '.join(str(x) for x in a); print(m, flush=True); LOG.append(m)
H, f, sg = sp.symbols('H f sigma')
E = H - f; L = 2*H + f
G = sp.groebner([sp.expand(f**3 - E*L), sp.expand(H**3*E - sg*L**2)], H, f, sg, order='grevlex')
lead = [sp.Poly(g, H, f, sg).monoms()[0] for g in G.exprs]
say('Groebner basis over Q in (H, f, sigma), grevlex:', len(G.exprs), 'elements')
def nf(p): return G.reduce(sp.expand(p))[1]
mons = set()
for a in range(7):
    for b in range(7):
        for m in sp.Poly(nf(H**a * f**b), H, f).monoms(): mons.add(m)
mons = sorted(mons)
say('normal-form monomials in (H, f):', len(mons), mons)
def vec(p):
    P = sp.Poly(nf(p), H, f); d = dict(zip(P.monoms(), P.coeffs())); return [sp.expand(d.get(m, 0)) for m in mons]
pairs = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
M = sp.Matrix([vec(f**a * H**b * L) for a, b in pairs])
assert all(sp.sympify(e).is_polynomial(H, f, sg) for e in M)
A = sp.Matrix([vec(H**i * f**j * L) for (i, j) in mons])
say('rank of L R_sigma over Q(sigma):', A.rank(), '; rank of the nine L f^a H^b:', M.rank())
for c in itertools.combinations(range(len(mons)), 9):
    d = sp.factor(M[:, list(c)].det())
    if d != 0:
        say('a 9 x 9 minor (columns %s): %s' % ([mons[i] for i in c], d)); break
assert d == 72
# classical Gram matrix on X~: int_{X~} a = int_Y L a, ring of Y = Q[H,f]/(f^3, H^3(H - f)), int H^3 f^2 = H^4 f = H^5 = 1
def intY(p):
    P = sp.Poly(sp.expand(p), H, f); tot = 0
    for (i, j), c in zip(P.monoms(), P.coeffs()):
        if i + j != 5 or j >= 3: continue
        tot += c          # H^5 = H^4 f = H^3 f^2 = 1, and f^3 = 0
    return tot
Gcl = sp.Matrix(9, 9, lambda r, c: intY(L * f**(pairs[r][0] + pairs[c][0]) * H**(pairs[r][1] + pairs[c][1])))
say('classical Gram matrix of the nine f^a H^b on X~: determinant', Gcl.det())
assert Gcl.det() == 648
with open(os.path.join(HERE, 'output', 'h3_frame_plane.txt'), 'w') as fh: fh.write('\n'.join(LOG) + '\n')
