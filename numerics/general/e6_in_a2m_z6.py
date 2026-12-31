# SPDX-License-Identifier: BSD-3-Clause
"""The E6 root lattice embeds isometrically in A2(-1) + Z^6.

Companion of dp3_review2.py (2), which shows by exhaustive search that E6 does not embed in
(Z^8, id).  Here the lattice of the sector of the eigenvalue 0 is the one it would be if the
image of pi^*A_X carried the eigenvalue 0 of the blow-up along a cubic surface: K_num(A_X) + Z^6
with K_num(A_X) = A2(-1) (Euler form, very general X).  A depth-first search over vectors of
norm 2 (coordinates in [-2, 2]) finds six vectors with the E6 Cartan matrix as Gram matrix, so the
lattice argument does not exclude this case.
Run:  python -I e6_in_a2m_z6.py > output/e6_in_a2m_z6.txt
"""
import itertools
import numpy as np

G = np.zeros((8, 8), dtype=int)
G[0, 0] = G[1, 1] = -2
G[0, 1] = G[1, 0] = 1
for i in range(2, 8):
    G[i, i] = 1
vecs = []
for a in itertools.product(range(-2, 3), repeat=2):
    na = -(2*a[0]**2 - 2*a[0]*a[1] + 2*a[1]**2)
    for b in itertools.product(range(-2, 3), repeat=6):
        if sum(x*x for x in b) == 2 - na:
            vecs.append(np.array(a + b))
V = np.array(vecs)
GV = V @ G
C = 2*np.eye(6, dtype=int)
for i, j in [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]:     # Bourbaki: 1-3-4-5-6, 2-4
    C[i, j] = C[j, i] = -1


def rec(chosen):
    k = len(chosen)
    if k == 6:
        return chosen
    for idx in range(len(V)):
        if all(GV[idx] @ V[chosen[j]] == C[k, j] for j in range(k)):
            r = rec(chosen + [idx])
            if r:
                return r
    return None


r = rec([])
print('norm-2 vectors searched:', len(V))
if r is None:
    print('E6 in A2(-1) + Z^6: NO')
else:
    W = V[r]
    print('E6 in A2(-1) + Z^6: YES; images of the simple roots (A2 coordinates, then Z^6):')
    print(W)
    print('Gram matrix equals the E6 Cartan matrix:', bool((W @ G @ W.T == C).all()))
