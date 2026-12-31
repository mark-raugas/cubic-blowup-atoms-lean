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
"""Numerical eigenvalues of c1* on the ambient part of Bl_P X at q = 1, Qp = sigma, named by continuation from
sigma -> 0: X0, Xp, Xm (the X triple, X_k ~ 9 sigma^(1/3) zeta^k), P0, Pp, Pm (the P triple,
P_k ~ -1 + 3 sigma^(1/3) zeta^k), Z = 0 (the K3 block). p = upper half plane, m = its conjugate."""
import numpy as np

def P6coeffs(s):
    return [1, 3, 3 - 48*s, 1 - 960*s, 768*s**2 - 2424*s, -13056*s**2 - 2268*s, -4096*s**3 + 3456*s**2 - 729*s]
def named(sigma, steps=4000):
    s0 = 1e-7
    c = s0 ** (1 / 3); z3 = np.exp(2j * np.pi / 3)
    cur = {'X0': 9*c, 'Xp': 9*c*z3, 'Xm': 9*c/z3, 'P0': -1 + 3*c, 'Pp': -1 + 3*c*z3, 'Pm': -1 + 3*c/z3}
    for s in np.geomspace(s0, sigma, steps)[1:] if sigma > s0 else []:
        r = list(np.roots(P6coeffs(s)))
        new = {}
        for k, v in sorted(cur.items(), key=lambda kv: 0):
            j = int(np.argmin([abs(x - v) for x in r])); new[k] = r.pop(j)
        cur = new
    cur['Z'] = 0j
    return cur
if __name__ == '__main__':
    for s in [1e-4, 1e-3, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45, 1, 2, 5]:
        n = named(s)
        print(s, '  '.join('%s=%.4f%+.4fi' % (k, n[k].real, n[k].imag) for k in ['X0', 'Xp', 'P0', 'Pp']))
