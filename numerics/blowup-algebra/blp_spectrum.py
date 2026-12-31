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
"""Exact (sympy) spectrum of c1(X~)* on the ambient part for X~ = Bl_p X, symbolic in the mirror coordinate s
(q = 1): Batyrev ring with the hypersurface twist, characteristic polynomial, Jordan structure of the zero block,
discriminant, the loci rho = 1, rho = 1/2 or 2, and the angle identities used for the windows."""
import sympy as sp
x,E,lam,s,w,U,rho=sp.symbols('x E lam s w U rho')
L=3*x+2*E
G=sp.groebner([x**5-E*L,(x+E)*E-s*L**2],x,E,order='grevlex',domain='QQ(s)')
lead=[sp.Poly(g,x,E).monoms(order='grevlex')[0] for g in G.exprs]
basis=[x**i*E**j for i in range(12) for j in range(12) if not any(i>=p and j>=q for p,q in lead)]
n=len(basis)
def co(f):
    P=sp.Poly(G.reduce(sp.expand(f))[1],x,E); return [sp.together(P.coeff_monomial(b)) for b in basis]
M=sp.Matrix([co(L*b) for b in basis]).T
cols=[];cur=sp.zeros(n,0)
for k in range(n):
    tt=cur.row_join(M[:,k])
    if tt.rank(simplify=True)>cur.shape[1]: cur,cols=tt,cols+[k]
B=cur
C=sp.Matrix.hstack(*[(B.T*B).LUsolve(B.T*sp.Matrix(co(3*x*L*basis[k]))) for k in cols]).applyfunc(sp.simplify)
cp=sp.factor(C.charpoly(lam).as_expr())
print('dim R =',n,' dim L.R =',B.shape[1])
print('charpoly of c1 on L.R :',cp)
P=(1-4*s)**2*U**2+27*(1-36*s)*U-19683*s
print('equals lam^2 P(lam^3)/(1-4s)^2 :',sp.simplify(cp-lam**2*P.subs(U,lam**3)/(1-4*s)**2)==0)
print('rank c1, rank c1^2 on L.R :',C.rank(simplify=True),(C*C).rank(simplify=True),' (zero block = one Jordan block of size 2)')
quad=(1-4*s)*w**2+(1-12*s)*w-9*s
print('Res_w(quad, U-27w(3+2w)) =',sp.factor(sp.resultant(quad,U-27*w*(3+2*w),w)))
print('disc_U P =',sp.factor(sp.discriminant(P,U)))
print('Res_U(P(U),P(-U)) [rho=1] =',sp.factor(sp.resultant(P,P.subs(U,-U),U)))
r=sp.factor(sp.resultant(P,P.subs(U,-8*U),U)); print('Res_U(P(U),P(-8U)) [rho=1/2 or 2] =',r)
cub=21168*s**3-20952*s**2+1899*s-8
print('real roots of the cubic in (0,1/4):',[rt for rt in sp.Poly(cub,s).nroots() if rt.is_real and 0<rt<0.25])
a=sp.sqrt(3)*(1-rho)/(1+rho); b=sp.sqrt(3)*rho/(2-rho); c=sp.sqrt(3)*(rho-1)/(rho+1); d=sp.sqrt(3)/(2*rho-1)
print('tan t1 + tan t3 = sqrt3 (1 - tan t1 tan t3) :',sp.simplify(a+b-sp.sqrt(3)*(1-a*b))==0)
print('tan t2 + tan t4 = sqrt3 (1 - tan t2 tan t4) :',sp.simplify(c+d-sp.sqrt(3)*(1-c*d))==0)
import numpy as np, math
for sv in [sp.Rational(1,1000),sp.Rational(1,200),sp.Rational(1,50),sp.Rational(1,20)]:
    rts=[complex(r) for r in sp.Poly(P.subs(s,sv),U).nroots()]
    Up=max(r.real for r in rts); Um=min(r.real for r in rts); rr=(Up/-Um)**(1/3)
    t1=math.degrees(math.atan(math.sqrt(3)*(1-rr)/(1+rr))) if rr<1 else None
    t2=math.degrees(math.atan(math.sqrt(3)*(rr-1)/(rr+1))) if rr>1 else None
    t3=math.degrees(math.atan(math.sqrt(3)*rr/(2-rr))) if rr<2 else 90.0
    t4=math.degrees(math.atan(math.sqrt(3)/(2*rr-1))) if rr>0.5 else 90.0
    print('s=%s: u_+=%.4f r_S=%.4f rho=%.4f theta1=%s theta2=%s theta3=%.2f theta4=%.2f'%(sv,Up**(1/3),(-Um)**(1/3),rr,
          None if t1 is None else round(t1,2), None if t2 is None else round(t2,2), t3, t4))
