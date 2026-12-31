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
"""The P-line equations in K(P^2) (x) C: for v = r + d h + c h^2 (ch-coordinates, h^3 = 0) and T = (x) O(-1),
chi(v, T v), chi(v, T^2 v) and chi(v, v) (Hirzebruch-Riemann-Roch, td = 1 + 3/2 h + h^2), and the solutions of
chi(v, Tv) = chi(v, T^2 v) = 0 (the conic d^2 = 2 r c, r != 0: the classes r e^{x h}, x in C, i.e. 'O_P(x)'; rank-0 classes are not solutions).
Output: output/pline_conic.txt
"""
import os
import sympy as sp
r, d, c, a = sp.symbols('r d c a')
def mul(u, v): return [u[0]*v[0], u[0]*v[1] + u[1]*v[0], u[0]*v[2] + u[1]*v[1] + u[2]*v[0]]
td = [1, sp.Rational(3, 2), 1]
dual = lambda u: [u[0], -u[1], u[2]]
chi = lambda u, v: sp.expand(mul(mul(dual(u), v), td)[2])
T = lambda u: mul(u, [1, -1, sp.Rational(1, 2)])
v = [r, d, c]
out = ['chi(v, T v) = %s' % sp.factor(chi(v, T(v))), 'chi(v, T^2 v) = %s' % sp.factor(chi(v, T(T(v)))),
       'chi(v, v) = %s' % sp.factor(chi(v, v)), 'solutions of both: %s' % sp.solve([chi(v, T(v)), chi(v, T(T(v)))], [d, c], dict=True)]
x = sp.symbols('x')
ex = [1, x, x**2 / 2]
out.append('e^{x h}: chi(e, T e) = %s, chi(e, T^2 e) = %s, chi(e, e) = %s' % (sp.simplify(chi(ex, T(ex))), sp.simplify(chi(ex, T(T(ex)))), sp.simplify(chi(ex, ex))))
ln = [0, 1, sp.Rational(-1, 2)]          # ch O_line: not a solution
out.append('ch O_line: chi(v, T v) = %s (rank-0 classes are not solutions)' % chi(ln, T(ln)))
print('\n'.join(out))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'pline_conic.txt'), 'w').write('\n'.join(out) + '\n')
