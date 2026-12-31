# SPDX-License-Identifier: BSD-3-Clause
"""Cubic-surface centre: an independent check of the exponents of the blocks with a Jordan block.

Written from the matrix of c_1* only (q_e = 1, basis 1, H, eta, H^2, H eta, H^3, H^2 eta, H^4), with the
Poincare pairing of Bl_S X computed directly (int H^a eta^b = coefficient of H^5 eta in 3H(H + eta) H^a eta^b).
Checks: c_1* self-adjoint and mu anti-self-adjoint for the pairing; characteristic polynomial; the space of
formal solutions exp(-u/z) z^rho sum v_k z^k without logarithms, from the recursion
(c_1* - u) v_k = (rho + k - 1 + mu) v_{k-1}, at three values of s and several rho (centre u = -1: exactly one
solution each for rho = -2/3, -1/3, none for integer rho; atom u = 0: rho in {-1, 0}); at s = 1/16 the atom
block has rank 3 (Jordan type (2, 1)) and its formal solutions are unramified with integer exponents.
Run:  python -I s1_independent.py > output/s1_independent.txt
"""
import sympy as sp
s, lam, rho = sp.symbols('s lambda rho')
A = sp.Matrix([
[0, 12*s, 0, 18*s, 18*s, 72*s**2, 0, 180*s**2],
[2, 0, 1, 30*s, 0, 45*s, 45*s, 0],
[1, 0, -1, 12*s, 12*s, 0, 0, 72*s**2],
[0, 2, 0, 0, 1, 12*s, 0, 18*s],
[0, 1, 2, 0, -1, 30*s, 30*s, 0],
[0, 0, 0, 2, 0, 0, 1, 0],
[0, 0, 0, 1, 2, 0, -1, 12*s],
[0, 0, 0, 0, 0, 3, 2, 0]])
mu = sp.diag(-2,-1,-1,0,0,1,1,2)
# Poincare pairing of Bl_S X on 1,H,e,H^2,He,H^3,H^2e,H^4, own computation:
# int_X~ H^a e^b = int_{P5xP1} H^a e^b * 3H(H+e) ; e^2=0, int H^5 e = 1
basis=[(0,0),(1,0),(0,1),(2,0),(1,1),(3,0),(2,1),(4,0)]
def I(a,b):
    # 3H(H+e) H^a e^b = 3H^{a+2}e^b + 3H^{a+1}e^{b+1}
    tot=0
    if b==1 and a+2==5: tot+=3
    if b+1==1 and a+1==5: tot+=3
    return tot
g = sp.Matrix(8,8,lambda i,j: I(basis[i][0]+basis[j][0], basis[i][1]+basis[j][1]))
print('det g', g.det())
print('c1* self-adjoint:', sp.simplify(g*A - A.T*g)==sp.zeros(8))
print('mu anti-self-adjoint:', g*mu + mu.T*g == sp.zeros(8))
cp = sp.factor((lam*sp.eye(8)-A).det()); print('charpoly', cp)
qs = lambda x: x**4 - 3*x**3 + (3-216*s)*x**2 - (540*s+1)*x + 11664*s**2 + 27*s
print('= supplement (1) after lambda->lambda-1:', sp.expand(cp.subs(lam, lam-1) - lam**2*(lam-1)**2*qs(lam))==0)
# Formal solutions e^{-u/z} z^r sum v_k z^k of dY/dz=(z^-2 A - z^-1 mu)Y: N v_k = (r+k-1+mu) v_{k-1}
def nsol(Am, u, r, K=10, keep=2):
    n=8; N=Am-u*sp.eye(n)
    blocks=[]
    for k in range(K+1):
        row=[sp.zeros(n,n) for _ in range(K+1)]
        row[k]=N
        if k>=1: row[k-1]=-((r+k-1)*sp.eye(n)+mu)
        blocks.append(sp.Matrix.hstack(*row))
    M=sp.Matrix.vstack(*blocks)
    ns=M.nullspace()
    if not ns: return 0
    return sp.Matrix.hstack(*[v[:keep*n,0] for v in ns]).rank()
for sv in (sp.Rational(1,5), sp.Rational(3,2), sp.Rational(1,20)):
    As=A.subs(s,sv)
    out=[]
    for r in (sp.Rational(-2,3),sp.Rational(-1,3),0,-1,1,sp.Rational(-1,2)):
        out.append((r, nsol(As,-1,r)))
    print('s=%s centre u=-1:'%sv, out, ' atom u=0:', [(r,nsol(As,0,r)) for r in (-1,0,sp.Rational(-1,3))])
# characteristic exponents of the centre block via own reduction: projector onto generalized eigenspace,
# indicial polynomial from the solvability determinant with symbolic rho at s=1/5
As=A.subs(s,sp.Rational(1,5))
N=As+sp.eye(8)
print('rank N, N^2, N^3 at u=-1:', N.rank(), (N**2).rank(), (N**3).rank())
# s = 1/16 : collision at the atom eigenvalue (0 in this frame)
A16=A.subs(s,sp.Rational(1,16)); N0=A16
print('s=1/16 atom u=0: ranks N,N^2,N^3,N^4:', [ (N0**k).rank() for k in (1,2,3,4)])
print("s=1/16 atom u=0, log-free solutions (projection to v_0..v_2):")
for r in (-2,-1,0,sp.Rational(-1,2),sp.Rational(-3,2)):
    print(r, nsol(A16,0,r,K=12,keep=3))
