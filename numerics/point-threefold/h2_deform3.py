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
"""Exact check behind the satellite-line proposition for Y~ = Bl_p Y (deformation from s = 0):
injectivity of the leading part Lambda_0: H_amb -> functions of X, gamma |-> int_B L * I_0(X) * gamma, with
I_0 = sum_{d1} X^{d1 - x} c_{d1 e} the d2 = 0 part of the I-function.  Expanding X^{-x} = sum_i (-log X)^i x^i/i!,
the functions X^{d1} (log X)^i are independent, so injectivity is the statement that the functionals
gamma |-> int_B L x^i c_{d1 e} gamma (i <= 3, d1 <= 6) have rank 6 = dim L.H*(B) on H*(B).
Also: Ch(j_* O_E) is divisible by E, so H . Ch(j_*O_E) = 0 (the charge of j_*O_E is holomorphic at s = 0).
Run:  python -I h2_deform3.py   (output: output/h2_deform3.txt)"""
import os
import sympy as sp
x, E, eps = sp.symbols('x E eps')
H = x + E; L = 3*x + 2*E
def red(p):
    P = sp.Poly(sp.expand(p), x, E); out = 0
    for (a, b), c in P.terms():
        if b == 0:
            if a <= 3: out += c*x**a
        else:
            n = a + b - 1
            if n <= 3: out += c*(-1)**(b-1)*x**n*E
    return sp.expand(out)
def mul(a, b): return red(a*b)
def integ(p):
    p = red(p); return sp.Poly(p, x, E).coeff_monomial(x**3*E) if p != 0 else 0
def inv(u):
    c0 = sp.Poly(u, x, E).coeff_monomial(1); n = red((u - c0)/c0); out = 1; p = 1
    for _ in range(5): p = mul(p, -n); out = red(out + p)
    return red(out/c0)
basis = [x**a for a in range(4)] + [x**a*E for a in range(4)]
rows = []
for d1 in range(7):
    c = 1
    for k in range(1, d1 + 1): c = mul(c, L - k)
    for k in range(1, d1 + 1):
        ik = inv(x - k)
        for _ in range(4): c = mul(c, ik)
    for k in range(0, d1): c = mul(c, E + k)          # phi_E(-d1) = prod_{k=0}^{d1-1} (E + k)
    for i in range(4):
        rows.append([integ(mul(mul(L, x**i), mul(c, b))) for b in basis])
Mx = sp.Matrix(rows)
pair = sp.Matrix([[integ(mul(L, mul(a, b))) for b in basis] for a in basis])
out = ['functionals int_B L x^i c_{d1 e} gamma (i<=3, d1<=6) on H*(B): rank %d; rank of the pairing int_B L a b: %d'
       % (Mx.rank(), pair.rank()),
       'Ch(j_*O_E) = 1 - e^{-E} = E (1 - E/2 + ...): H . E = %s in H*(B)' % red(H*E)]
for l in out: print(l)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'h2_deform3.txt'), 'w').write('\n'.join(out) + '\n')
