# SPDX-License-Identifier: BSD-3-Clause
"""Cubic-surface centre: the ambient quantum connection of Bl_S X and the formal monodromy of its blocks.

X a cubic fourfold, S = X cap P^3, Bl_S X = (3,0) cap (1,1) in P = P^5 x P^1, c_1 = 2H + eta.
(1) The small quantum product on the ambient classes in the homogeneous basis
        b = (1, H, eta, H^2, H eta, H^3, H^2 eta, H^4)
    from the J-function: J = exp(-q_e/z) I (I = 1 + q_e/z + O(z^-2), the mirror map is the shift by
    q_e 1), and [z^0] exp(-tau/z) D^m J is the class of the quantum monomial m (D_a = z q_a d/dq_a).
    Novikov variables: q_e = 1 for the fibre line e of E -> S, q_H = s.  Checked: the characteristic
    polynomial of c_1* is lambda^2 (lambda-1)^2 q_s(lambda) up to a shift, the pairing is flat
    (H*, eta* commute and are self-adjoint), and the relations eta*eta = q_e (H - eta),
    H^6 = 27 s H^3 (H + eta + q_e) hold (the Batyrev relations after eta -> eta + q_e, the shift
    by the mirror map).  In this frame the atom's eigenvalue is 0 and the centre's is -1.
(3) Log-free formal solutions exp(-u/z) z^rho sum v_k z^k in the two blocks (dimension count).
(2) For the two eigenvalues with a Jordan block of size 2 (the atom's, 1, and the centre's, 0, after the
    shift), the formal reduction of  d/dz Y = (z^-2 A - z^-1 mu) Y  (flat sections of
    z d/dz - z^-1 c_1* + mu,  mu = deg/2 - 2) to the block: splitting lemma to order z^2, the shearing
    criterion (the (2,1) entry of the order-z term must vanish for the block to be regular singular
    after the twist by exp(-u/z)), and the residue after shearing, whose eigenvalues are the exponents
    of the regular part (vector frame; the scalar exponents of the supplement are these plus 2).  Exact rational arithmetic at several rational s, and symbolically in s.
Run:  python -I dp3_connection.py > output/dp3_connection.txt
"""
import sympy as sp

H, eta, z, qe, s, lam = sp.symbols('H eta z q_e s lambda')
DIMP = (6, 2)                       # H^6 = 0, eta^2 = 0 in H^*(P)


def trunc(expr):
    """reduce a polynomial in H, eta modulo H^6, eta^2"""
    p = sp.Poly(sp.expand(expr), H, eta)
    return sum(c * H**i * eta**j for (i, j), c in p.terms() if i < 6 and j < 2)


def inv_lin(D, k):
    """(D + k z)^(-1) as a polynomial in D/z, D nilpotent of order <= 6"""
    return sum((-D)**j / (k * z)**(j + 1) for j in range(6))


def c_d(dH, de):
    num = sp.Integer(1)
    for k in range(1, 3 * dH + 1): num *= (3 * H + k * z)
    for k in range(1, dH + de + 1): num *= (H + eta + k * z)
    den = sp.Integer(1)
    for k in range(1, dH + 1): den *= inv_lin(H, k)**6
    for k in range(1, de + 1): den *= inv_lin(eta, k)**2
    return trunc(sp.expand(num * den))


MAXDEG = 7
w = sp.Symbol('w')                  # w = 1/z
S1 = 0                              # S(1) = exp(-tau/z) J, J = exp(-q_e/z) I, truncated at w^MAXDEG
for dH in range(0, MAXDEG // 2 + 1):
    for de in range(0, MAXDEG - 2 * dH + 1):
        S1 += s**dH * qe**de * c_d(dH, de)
expq = sum((-qe * w)**k / sp.factorial(k) for k in range(MAXDEG + 1))
S1 = trunc(sp.expand(S1.subs(z, 1 / w)))


def wtrunc(e, kmax=MAXDEG):
    e = sp.expand(e)
    return sum(e.coeff(w, k) * w**k for k in range(0, kmax + 1))


S1 = wtrunc(sp.expand(S1 * expq))


def Dop(a, expr):
    """exp(-tau/z) z d/dt_a exp(tau/z) = phi_a + z theta_a, on an expression in H, eta, w = 1/z, s, q_e"""
    if a == 'H':
        out = H * expr + s * sp.diff(expr, s) / w
    else:
        out = eta * expr + qe * sp.diff(expr, qe) / w
    return trunc(sp.expand(out))


basis = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (2, 1), (4, 0)]
bcls = [H**i * eta**j for i, j in basis]
L = 3 * H * (H + eta)


def integral(expr):
    return sp.Poly(trunc(sp.expand(L * expr)), H, eta).coeff_monomial(H**5 * eta)


g = sp.Matrix(8, 8, lambda i, j: integral(bcls[i] * bcls[j]))
ginv = g.inv()


def coords(cls):
    return (ginv * sp.Matrix([integral(cls * b) for b in bcls])).applyfunc(sp.expand)


def z0(expr):
    return sp.expand(sp.expand(expr).coeff(w, 0))


# recursion over degree: S(b) for the classical basis classes b; parent (a, b') with b = phi_a b'
parent = {(1, 0): ('H', (0, 0)), (0, 1): ('eta', (0, 0)), (2, 0): ('H', (1, 0)), (1, 1): ('H', (0, 1)),
          (3, 0): ('H', (2, 0)), (2, 1): ('H', (1, 1)), (4, 0): ('H', (3, 0))}
Sb = {(0, 0): S1}
for m in basis[1:]:
    a, mp = parent[m]
    full = wtrunc(Dop(a, Sb[mp]), MAXDEG - sum(m))
    prod = coords(z0(full))                    # phi_a * b' in the basis b
    corr = full
    for k, mm in enumerate(basis):
        if mm == m:
            assert sp.simplify(prod[k] - 1) == 0
        elif prod[k] != 0:
            corr -= prod[k] * Sb[mm]
    Sb[m] = wtrunc(sp.expand(corr), MAXDEG - sum(m))


def qmat(a):
    cols = [coords(z0(Dop(a, Sb[m]))) for m in basis]
    return sp.Matrix.hstack(*cols).applyfunc(sp.expand)


MH = qmat('H')
Me = qmat('eta')
V = sp.eye(8)
A = (2 * MH + Me).subs(qe, 1).applyfunc(sp.expand)
mu = sp.diag(*[i + j - 2 for i, j in basis])

print('(1) pairing on b:', g.tolist())
print('    H* and eta* commute:', (MH * Me - Me * MH).applyfunc(sp.expand) == sp.zeros(8))
print('    H*, eta* self-adjoint for the pairing:',
      (g * MH - MH.T * g).applyfunc(sp.expand) == sp.zeros(8), (g * Me - Me.T * g).applyfunc(sp.expand) == sp.zeros(8))
one = sp.Matrix([1, 0, 0, 0, 0, 0, 0, 0])
rel1 = (Me * Me * one - qe * (MH * one - Me * one)).applyfunc(sp.expand)
H3 = MH * MH * MH * one
rel2 = (MH * MH * MH * H3 - 27 * s * MH * MH * MH * (MH * one + Me * one + qe * one)).applyfunc(sp.expand)
print('    eta*eta = q_e (H - eta) (Batyrev relation eta^2 = q_e (H + eta) after eta -> eta + q_e):', rel1 == sp.zeros(8, 1))
print('    H^6 = 27 s H^3 (H + eta + q_e) (the Batyrev relation after eta -> eta + q_e):', rel2.subs(qe, 1).applyfunc(sp.expand) == sp.zeros(8, 1))
cp = sp.factor((lam * sp.eye(8) - A).det())
print('    char. polynomial of c_1* (q_e = 1):', cp)
qs = lambda x: x**4 - 3 * x**3 + (3 - 216 * s) * x**2 - (540 * s + 1) * x + 11664 * s**2 + 27 * s
for sh in range(-3, 4):
    if sp.expand(cp.subs(lam, lam + sh) - lam**2 * (lam - 1)**2 * qs(lam)) == 0 or \
       sp.expand(cp.subs(lam, -lam + sh) - lam**2 * (lam - 1)**2 * qs(lam)) == 0:
        print('    = lambda^2 (lambda-1)^2 q_s(lambda) after lambda -> lambda + (%d)' % sh)
        SHIFT = sh
print('    A as a matrix over Q[s] (columns = c_1* b_j):')
for i in range(8):
    print('     ', [A[i, j] for j in range(8)])


def block_residue(Am, u):
    """formal reduction of dY/dz = (z^-2 Am - z^-1 mu) Y at the eigenvalue u (algebraic multiplicity 2)"""
    n = Am.shape[0]
    A0 = Am - u * sp.eye(n)
    A1 = -mu
    N = A0
    ker1 = N.nullspace()
    ker2 = (N * N).nullspace()
    assert len(ker1) == 1 and len(ker2) == 2, (len(ker1), len(ker2))
    v2 = [w for w in ker2 if (N * w).applyfunc(sp.simplify) != sp.zeros(n, 1)][0]
    v1 = N * v2
    # complement: image of N^2 (A0-invariant, spectrum without 0)
    Fc = (N * N).columnspace()
    Fb = sp.Matrix.hstack(*Fc)
    P = sp.Matrix.hstack(v1, v2, Fb)
    assert P.rank() == n
    Pi = P.inv()
    B0 = (Pi * A0 * P).applyfunc(sp.simplify)
    B1 = (Pi * A1 * P).applyfunc(sp.simplify)
    J = B0[:2, :2]; AF = B0[2:, 2:]
    assert J == sp.Matrix([[0, 1], [0, 0]]) and B0[:2, 2:] == sp.zeros(2, n - 2) and B0[2:, :2] == sp.zeros(n - 2, 2)
    # Sylvester: AF X - X J = -(B1)_{FE}
    X = sp.Matrix(n - 2, 2, lambda i, j: sp.Symbol('x_%d_%d' % (i, j)))
    sol = sp.solve(list(AF * X - X * J + B1[2:, :2]), list(X), dict=True)[0]
    X = X.subs(sol)
    b1 = B1[:2, :2]
    b2 = (B1[:2, 2:] * X).applyfunc(sp.simplify)
    crit = sp.simplify(b1[1, 0])
    R = sp.Matrix([[b1[0, 0], 1], [b2[1, 0], b1[1, 1] - 1]]).applyfunc(sp.simplify)
    return crit, R


print('\n(2) formal reduction at the two eigenvalues with a Jordan block (frame of (1): u_atom = 1 + shift, u_S = 0 + shift)')
x = sp.Symbol('x')
for sv in (sp.Rational(1, 100), sp.Rational(1, 7), sp.Rational(1, 3), sp.Integer(2), sp.Integer(5)):
    As = A.subs(s, sv)
    for name, u0 in (('atom', 1), ('centre S', 0)):
        u = u0 + SHIFT
        crit, R = block_residue(As, u)
        print('    s = %s, %s block, u = %s: shearing criterion (2,1)-entry of b_1 = %s; residue %s; char. poly %s; eigenvalues %s'
              % (sv, name, u, crit, R.tolist(), sp.factor(R.charpoly(x).as_expr()), list(R.eigenvals().keys())))


def formal_solutions(Am, u, rho, K, keep=3):
    """dimension of the space of formal solutions exp(-u/z) z^rho sum_k v_k z^k (no logarithms) of
    dY/dz = (z^-2 Am - z^-1 mu) Y, read off as the rank of the projection to (v_0, ..., v_{keep-1}) of
    the solutions of the recursion (Am - u) v_k = (rho + k - 1 + mu) v_{k-1}, k <= K"""
    n = Am.shape[0]
    N = Am - u * sp.eye(n)
    rows = []
    for k in range(K + 1):
        row = [sp.zeros(n, n)] * (K + 1)
        row = list(row)
        row[k] = N
        if k >= 1:
            row[k - 1] = -((rho + k - 1) * sp.eye(n) + mu)
        rows.append(sp.Matrix.hstack(*row))
    M = sp.Matrix.vstack(*rows)
    ns = M.nullspace()
    if not ns:
        return 0
    P = sp.Matrix.hstack(*[v[:keep * n, 0] for v in ns])
    return P.rank()


print('\n(3) log-free formal solutions exp(-u/z) z^rho sum v_k z^k of the 8x8 system (rank of the projection to v_0..v_2):')
As = A.subs(s, sp.Rational(1, 7))
for name, u, rhos in (('atom', SHIFT + 1, (-1, 0)), ('centre S', SHIFT, (sp.Rational(-2, 3), sp.Rational(-1, 3), 0))):
    for rho in rhos:
        dims = [formal_solutions(As, u, rho, K) for K in (8, 12)]
        print('    s = 1/7, %s block, rho = %s: K = 8, 12 -> %s' % (name, rho, dims))


print('\n(4) symbolically in s (generic s; the reduction uses only rational operations, valid where the blocks stay separated):')
for name, u in (('atom', SHIFT + 1), ('centre S', SHIFT)):
    crit, R = block_residue(A, u)
    print('    %s block: shearing criterion = %s; residue %s; char. poly %s'
          % (name, sp.simplify(crit), R.applyfunc(sp.simplify).tolist(), sp.factor(sp.simplify(R.charpoly(x).as_expr()))))
