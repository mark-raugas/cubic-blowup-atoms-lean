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
"""Checks for the proof of the Gamma line (H1) for Y~ = Bl_p Y: the mirror oscillatory integral of O_{Y~}
for Y~ in |3H-E| on B = Bl_p P^4, nef partition I0 = {3,4}, I1 = {0,1,2,E}.

Exact part (sympy): toric relations, nef partition, smoothness of the mirror, the unique critical point of
W0 = t3 + t4 on Z_real = {W1 = 1}, W1 = s q/(t1 t2 t3 t4) + t1 + t2 + t1 t2 t3 t4/q, the AM-GM bound W0 >= T,
the identity T^2 = q V_+ (resultant), the bordered Hessian.
Numerical part (numpy + the arb engine): Z~_z(O) = c F(s)^{-1} int_{Z_real} e^{-W0/z} Omega at several z with
Re z > 0, a check of the normalising constant c = (2 pi)^(3/2).
Run:  python -I h1_mirror3.py   (output: output/h1_mirror3.txt)"""
import sys, os, math, cmath
import numpy as np, sympy as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
OUT = []
def pr(*a):
    t = ' '.join(str(v) for v in a); print(t, flush=True); OUT.append(t)
pr('=== A. toric data of B = Bl_p P^4 ===')
e = [sp.Matrix([1 if j == i else 0 for j in range(4)]) for i in range(4)]
rays = {'0': -(e[0]+e[1]+e[2]+e[3]), '1': e[0], '2': e[1], '3': e[2], '4': e[3], 'E': e[0]+e[1]+e[2]+e[3]}
cl = {'e': {'0': 0, '1': 1, '2': 1, '3': 1, '4': 1, 'E': -1}, 'lt': {'0': 1, '1': 0, '2': 0, '3': 0, '4': 0, 'E': 1}}
for c, rel in cl.items():
    pr('relation for', c, ':', list(sum((rel[r]*rays[r] for r in rays), sp.zeros(4, 1))), '(must be 0)')
for name, I in (('xi0', ['3', '4']), ('xi1', ['0', '1', '2', 'E']), ('c1(B)', list(rays))):
    pr('%-6s . e = %d, . lt = %d' % (name, sum(cl['e'][r] for r in I), sum(cl['lt'][r] for r in I)))
pr('xi1 = D0+D1+D2+DE = H + 2(H-E) + E = 3H - E = L (ample); xi0 = 2x = c1(Y~) (nef, xi0.lt = 0); c1(B) ample: B Fano')
pr('rays generate Z^4: no extended rays, Box = {0};  c1(Y~).beta = 2 d1 is never 1: c0 = 0')
t = sp.symbols('t1:5', positive=True); s, q, u, lam = sp.symbols('s q u lambda', positive=True)
P = t[0]*t[1]*t[2]*t[3]; W1 = s*q/P + t[0] + t[1] + P/q; W0 = t[2] + t[3]
th = lambda f, i: sp.expand(t[i]*sp.diff(f, t[i]))
pr('\n=== B. smoothness ===\nt1 dW1/dt1 - t3 dW1/dt3 =', sp.simplify(th(W1, 0) - th(W1, 2)), ': W1 has no critical point on (C*)^4')
pr('\n=== C. critical points of W0 on Z_real ===')
pr('Lagrange in log t_i: i=1,2: lambda(t_i + P/q - sq/P) = 0 => t1 = t2 = tau := sq/P - P/q; i=3,4: t_i = -lambda(sq/P - P/q) => t3 = t4')
pr('W1 = 1 with u = P/q:  2(s/u - u) + s/u + u = 1, i.e.', sp.factor(sp.expand(u*(2*(s/u - u) + s/u + u - 1))), '= 0')
uc = (sp.sqrt(1 + 12*s) - 1)/2
pr('  positive root u_c = (sqrt(1+12s)-1)/2; tau = (u_c - 2s)/u_c... check tau = s/u_c - u_c =', sp.simplify(s/uc - uc - (uc - 2*s)/uc) == 0)
pr('\n=== D. the bound W0 >= T ===')
g = 4*u**3/(u - u**2 - s)**2
pr('on Z_real: u in (u_-,u_+), t1 + t2 = R(u) = 1 - u - s/u, t3 t4 = q u/(t1 t2) >= 4 q u/R^2 = q g(u), g = 4u^3/(u-u^2-s)^2;')
pr('W0 >= 2 (t3 t4)^(1/2) >= 2 q^(1/2) g(u)^(1/2);  d log g/du =', sp.factor(sp.diff(sp.log(g), u)))
pr('=> min of g at u_c (same g as for the fourfold), g(u_c) = u_c^3/(u_c-2s)^2, T = 2 q^(1/2) u_c^(3/2)/(u_c - 2s)')
V = sp.symbols('V')
Q = (1 - 4*s)**2*V**2 + 4*(1 - 36*s)*V - 432*s
res = sp.factor(sp.resultant(u**2 + u - 3*s, V*(u - 2*s)**2 - 4*q*u**3, u))
pr('Res_u(u^2+u-3s, V(u-2s)^2 - 4 q u^3) =', res, ';  = s^2 q^2 Q_s(V/q):', sp.expand(res - s**2*q**2*Q.subs(V, V/q)) == 0)
pr('T^2/q is the positive root V_+ of Q_s, so T = q^(1/2) u_+.')
pr('\n=== E. bordered Hessian at the critical point (log coordinates) ===')
tau, kap = sp.symbols('tau kappa', positive=True)
HW1 = (s/u + u)*sp.ones(4, 4) + sp.diag(tau, tau, 0, 0)
HW0 = sp.diag(0, 0, kap, kap); gW1 = sp.Matrix([0, 0, -tau, -tau]); lv = -kap/tau
Bm = sp.zeros(5, 5); Bm[0, 1:] = gW1.T; Bm[1:, 0] = gW1; Bm[1:, 1:] = HW0 - lv*HW1
pr('gradient of W1 at the point: (t1 - tau, t2 - tau, -tau, -tau) with t1 = t2 = tau; multiplier lambda = -kappa/tau')
dB = sp.factor(Bm.det()); pr('det(bordered) =', dB)
pr('with tau = (u-2s)/u, s = (u^2+u)/3:', sp.factor(dB.subs(tau, (u - 2*s)/u).subs(s, (u**2 + u)/3)),
   ' < 0 since u_c < 1/2: non-degenerate minimum')
pr('\n=== F. spectral margin ===')
def spec(sv):
    a, b, c = (1 - 4*sv)**2, 4*(1 - 36*sv), -432*sv
    D = math.sqrt(b*b - 4*a*c); return math.sqrt((-b + D)/(2*a)), math.sqrt((b + D)/(2*a))
pr('Re of the eigenvalues: u_+, -u_+, 0 (eta = -+ i r_S), 0: xi0 = u_+ is the unique maximiser of Re u for every s.')
for sv in [1e-4, 1/1000, 1/50, 1/8, 0.24]:
    a, r = spec(sv); pr('  s=%-7g u_+=%.6f r_S=%.6f margin=%.6f' % (sv, a, r, a))
pr('\n=== G. numerical identity Z~_z(O) = c F(s)^{-1} int e^{-W0/z} Omega (q = 1) ===')
pr('Omega = dlog t1 dlog t3 dlog P / t2 on {W1 = 1}; coordinates u = P, sigma = t1/(t1+t2), a = log t3;')
pr('inner integral int exp(-(e^a + K e^-a)/z) da (= 2 K_0(2 sqrt(K)/z)), K = u/(sigma(1-sigma) R(u)^2)')
from qcc_engine3 import setup, Bcoeffs, objects, Ivec, Zvals, acb
def inner(K, z, h=0.02):
    l = 0.5*math.log(K); a = np.arange(l - 2*math.log(80.0) - 2, l + 2*math.log(80.0) + 2, h)
    f = np.exp(a) + K*np.exp(-a) - 2*math.sqrt(K)
    return np.exp(-f/z).sum()*h
def osc(sf, z, n_out=1400, n_tab=2500, span=12.0):
    """e^{T/z} * int_{Z_real} e^{-W0/z} Omega."""
    ucf = (math.sqrt(1 + 12*sf) - 1)/2; T = 2*ucf**1.5/(ucf - 2*sf)
    umf, upf = (1 - math.sqrt(1 - 4*sf))/2, (1 + math.sqrt(1 - 4*sf))/2
    Kmin = (T/2)**2; lk = np.linspace(math.log(Kmin) - 0.01, math.log(Kmin) + span, n_tab)
    Gt = np.array([inner(math.exp(l), z) for l in lk])
    w = np.linspace(-16, 16, n_out); hw = w[1] - w[0]; Wg, Vg = np.meshgrid(w, w, indexing='ij')
    lw = 1/(1 + np.exp(-Wg)); uu = umf + (upf - umf)*lw; du = (upf - umf)*lw*(1 - lw)
    sg = 1/(1 + np.exp(-Vg)); dsg = sg*(1 - sg)
    with np.errstate(all='ignore'):
        R = 1 - uu - sf/uu; K = uu/(R**2*sg*(1 - sg)); l = np.log(K)
        G = np.interp(l, lk, Gt.real, right=0.0) + 1j*np.interp(l, lk, Gt.imag, right=0.0)
        # dsigma/sigma * 1/t2 = dsigma/(sigma (1-sigma) R)
        f = (du/uu)*(dsg/(sg*(1 - sg)*R))*G*np.exp(-(2*np.sqrt(K) - T)/z)
    f = np.where(np.isfinite(f), f, 0)
    return f.sum()*hw*hw, T, ucf
for (sn, sd) in [(1, 200), (1, 20), (1, 8)]:
    sf = sn/sd; R_, x, E, H, L = setup(900); sa = acb(sn)/sd; Fs = (1 - 4*sa).rsqrt()
    rows = Bcoeffs(R_, x, E, H, L, sa, 260); Wd = objects(R_, x, E, H, L, {})
    pr('s = %d/%d:  (2 pi)^(3/2) F(s)^{-1} = %.9f' % (sn, sd, (2*math.pi)**1.5*math.sqrt(1 - 4*sf)))
    for z in [1.0, 0.5, 0.25, cmath.rect(0.5, 0.4), cmath.rect(0.25, -0.6), cmath.rect(0.3, 1.0)]:
        I, T, ucf = osc(sf, z)
        Zt = complex(Zvals(R_, Ivec(R_, x, H, rows, sa, acb(z), Fs), {'O': Wd['pi*O(0)']})['O'].mid())
        r = Zt/(I*cmath.exp(-T/z))/((2*math.pi)**1.5*math.sqrt(1 - 4*sf))
        pr('   z=%-18s Z~(O) / [(2pi)^(3/2) F^-1 int] = %.8f%+.2ei' % ('%.4f%+.4fi' % (complex(z).real, complex(z).imag), r.real, r.imag))
pr('\n=== H. random check of W0 >= T on Z_real (s = 1/20) ===')
rng = np.random.default_rng(1); sf = 1/20; ucf = (math.sqrt(1 + 12*sf) - 1)/2; T = 2*ucf**1.5/(ucf - 2*sf)
umf, upf = (1 - math.sqrt(1 - 4*sf))/2, (1 + math.sqrt(1 - 4*sf))/2
uu = rng.uniform(umf, upf, 10**6); R = 1 - uu - sf/uu; sg = rng.uniform(0, 1, 10**6); a3 = np.exp(rng.normal(0, 1.5, 10**6))
K = uu/(R**2*sg*(1 - sg)); pr('min over 10^6 random points of W0 - T = %.3e (>= 0)' % ((a3 + K/a3).min() - T))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'output', 'h1_mirror3.txt'), 'w').write('\n'.join(OUT) + '\n')
