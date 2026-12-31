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
"""Certificates for the D-module steps of the asymptotic-structure lemma of the point blow-up
(lem:blp-H0(1); appendix subsec:suppA-algebra), in D = Q[y, s]<th_y, th_s> (u = y, v = s in weyl_cert):

 1. normal forms: for each of the ten standard monomials th_y^a th_s^b (a <= 4, b <= 1) and each of th_y, th_s,
    d th o th_y^a th_s^b = sum_std c_m th^m + A1 o P1 + A2 o P2 (the columns of the connection matrices);
 2. stability of N = K n1 + K th_y n1: th_y^2 n1, th_s n1 and th_s th_y n1 lie in D n1 + D th_y n1 + D P1 + D P2,
    with coefficients in Q[y, s] on n1 and th_y n1 (so in K n1 + K th_y n1 modulo the ideal);
 3. the operator: d L_s = B0 o n1 + B1 o th_y n1 + A1 o P1 + A2 o P2, so L_s kills every function killed by
    P1, P2 and n1.
Every certificate is verified a second time through symbols (weyl_cert.verify_symbol). Writes
output/blp_cert.json (the certificates) and output/blp_cert.txt (log).
Run:  python -I blp_cert.py  (python-flint, sympy; seconds)."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import weyl_cert as W

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


y, s = W.U, W.V
one = W.ONE
c = lambda q: q * one


def lin(cy, cs, c0):
    """c0 + cy th_y + cs th_s (constant coefficients)."""
    return W.clean({(0, 0): c(c0), (1, 0): c(cy), (0, 1): c(cs)})


T = lambda a, b: {(a, b): one}
A_ = lin(1, 2, 1)                                     # th_y + 2 th_s + 1
P1 = W.add(T(5, 0), W.neg(W.scale(y, W.compose(A_, lin(1, -1, 0)))))
P2 = W.add(W.compose(T(0, 1), lin(-1, 1, 0)), W.neg(W.scale(s, W.compose(A_, lin(1, 2, 2)))))
n1 = W.add(W.scale(3 + 4 * s, T(4, 0)), W.scale(4 * s, T(3, 0)), W.scale(-2 * (1 - 4 * s), T(3, 1)),
           W.scale(-3 * y, lin(1, -1, 0)))
pk = [
    18 * s * (12 * s + 1)**3 * y**3 - 24 * s * (4 * s - 1) * (8 * s + 1)**2 * (10 * s + 1) * y**2,
    81 * s * (12 * s + 1)**3 * y**3 - 24 * s * (4 * s - 1) * (8 * s + 1) * (288 * s**2 + 69 * s + 4) * y**2,
    81 * s * (12 * s + 1)**3 * y**3 - 6 * s * (4 * s - 1) * (4608 * s**3 + 1872 * s**2 + 252 * s + 11) * y**2,
    12 * s * (12 * s - 1) * (12 * s + 1)**2 * y**2 + 12 * s * (4 * s - 1) * (8 * s + 1)**3 * y,
    (4 * s - 1) * (8 * s + 1)**3 * (60 * s + 1) * y,
    -3 * (12 * s + 1)**3 * (36 * s - 1) * y**2 + 2 * (4 * s - 1) * (50688 * s**4 + 7072 * s**3 - 720 * s**2 - 162 * s - 7) * y
    - 2 * (4 * s - 1)**3 * (8 * s + 1)**3,
    -6 * (4 * s - 1)**2 * (12 * s + 1)**2 * (34 * s + 3) * y + 6 * (4 * s - 1)**3 * (8 * s + 1)**3,
    12 * (4 * s - 1)**2 * (12 * s + 1)**3 * y - 6 * (4 * s - 1)**3 * (8 * s + 1)**3,
    -3 * (4 * s - 1)**2 * (12 * s + 1)**3 * y + 2 * (4 * s - 1)**3 * (8 * s + 1)**3,
]
Ls = W.clean({(k, 0): pk[k] for k in range(9)})

rels = [(P1, (5, 0)), (P2, (0, 2))]
assert P2[(0, 2)] == 1 - 4 * s and P1[(5, 0)] == one
reducible = lambda m: 1 if m[1] >= 2 else (0 if m[0] >= 5 else None)
std = [(a, b) for b in range(2) for a in range(5)]
gens = [P1, P2]
cert = {'variables': ['y', 's'], 'P1': P1, 'P2': P2, 'n1': n1, 'L': Ls, 'normal_forms': [], 'stability': [], 'operator': None}

# 1. normal forms
ok = True
for (a, b) in std:
    for var, name in ((0, 'th_y'), (1, 'th_s')):
        tgt = T(a + 1, b) if var == 0 else T(a, b + 1)
        d, R, C = W.reduce(tgt, rels, reducible)
        good = W.verify_symbol(d, tgt, C + [{(0, 0): one}], gens + [R])
        ok &= good
        cert['normal_forms'].append({'op': name, 'monomial': [a, b], 'd': d, 'R': R, 'A1': C[0], 'A2': C[1]})
say('1. normal forms of th_y, th_s on the 10 standard monomials th_y^a th_s^b (a <= 4, b <= 1):',
    'all 20 certificates d th th^m = R + A1 o P1 + A2 o P2 verified through symbols:', ok)
say('   denominators d:', sorted({str(x['d'].factor()) for x in cert['normal_forms']}))

# 2. stability of N
thn1 = W.th(0, n1)
for name, tgt in (('th_y^2 n1', W.th(0, thn1)), ('th_s n1', W.th(1, n1)), ('th_s th_y n1', W.th(1, thn1))):
    d, Bs, Cs = W.membership(tgt, rels, reducible, std, [n1, thn1])
    good = W.verify_symbol(d, tgt, Bs + Cs, [n1, thn1] + gens)
    cert['stability'].append({'target': name, 'd': d, 'B0': Bs[0], 'B1': Bs[1], 'A1': Cs[0], 'A2': Cs[1]})
    say('2. %s = (B0 n1 + B1 th_y n1 + A1 P1 + A2 P2)/d with d =' % name, d.factor(),
        '; verified through symbols:', good, '; sizes (terms) B0, B1, A1, A2:', [W.size(x) for x in Bs + Cs])

# 3. the operator L_s
d, Bs, Cs = W.membership(Ls, rels, reducible, std, [n1, thn1])
good = W.verify_symbol(d, Ls, Bs + Cs, [n1, thn1] + gens)
cert['operator'] = {'d': d, 'B0': Bs[0], 'B1': Bs[1], 'A1': Cs[0], 'A2': Cs[1]}
say('3. d L_s = B0 o n1 + B1 o th_y n1 + A1 o P1 + A2 o P2 with d =', d.factor(), '; verified through symbols:', good)
say('   sizes (terms): B0, B1, A1, A2 =', [W.size(x) for x in Bs + Cs],
    '; orders of A1, A2:', [max(a + b for (a, b) in x) for x in Cs])


def ser(o):
    if isinstance(o, dict):
        return {'%d,%d' % k: str(v) for k, v in o.items()}
    return str(o)


def walk(x):
    if isinstance(x, dict) and all(isinstance(k, tuple) for k in x):
        return ser(x)
    if isinstance(x, dict):
        return {k: walk(v) for k, v in x.items()}
    if isinstance(x, list):
        return [walk(v) for v in x]
    if isinstance(x, (str, int)):
        return x
    return str(x)


os.makedirs(OUT, exist_ok=True)
with open(os.path.join(OUT, 'blp_cert.json'), 'w') as fh:
    json.dump(walk(cert), fh, indent=1)
with open(os.path.join(OUT, 'blp_cert.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
