<!-- SPDX-License-Identifier: BSD-3-Clause -->
# Bl_l Y: scripts and outputs

Blow-up of a smooth cubic threefold along a line, case (n, k) = (3, 1) of the toric model.
Run each script with Python 3.12 and python-flint, SymPy, mpmath, NumPy as `python -I <script>`;
outputs go to `output/`. Each script is self-contained apart from `ringY.py`, which holds the exact
arithmetic in H^*(B) and is imported by the others.

| script | what it checks | output | used in |
|---|---|---|---|
| `ringY.py` | H^*(B) = Q[x,E]/(x^3, (x+E)^2 E), the I-function coefficients c_{d1,d2} (module) | — | Lemma 11.1 |
| `gkz_lineY.py` | GKZ operators annihilate I; n1 and the rank-6 quotient M6; L_s of order 6, its Newton polygon, the edge polynomial c^2 P_s(-c), indicial roots 2/3, 4/3, exponent nu = -3/2; Sigma; homogeneity s db/ds = -b/3 of the z^{2/3} coefficient; cyclicity | `gkz_lineY.txt`, `L6_lineY.txt` | Lemma 11.6, Lemma 11.4(2),(3) |
| `spectrum_lineY.py` | char. polynomial lambda^2 P_s, Jordan type, discriminant; complement beta = -2; regimes and the two thresholds (crossing at 1/128, A_2 cusp at s_c); midpoint events; windows theta_1(s) in ball arithmetic; large s; tau = 0 | `spectrum_lineY.txt` | Lemma 11.1, Proposition 11.3(3) and the windows |
| `mirror_lineY.py` | critical locus of the mirror Laurent polynomial on the real torus: unique critical point, critical value xi_0, bordered Hessian | `mirror_lineY.txt` | the Gamma line and the canonical point (§11) |
| `ktheory_lineY.py` | exact HRR on ambient classes; Euler matrices of Orlov's decomposition and of D^I, D^II, D^III_{pi/4}, D^III; the pairings of the transport steps | `ktheory_lineY.txt` | Lemma 11.2 |
| `loops_lineY.py` | certified root tracking (Smith discs, ball arithmetic): Galois loops, crossing loop at 1/128, cusp half circles at s_c, rows at s_c + 0.005 | `loops_lineY.txt` | Lemma 11.11 |
| `frame_lineY.py` | Gram matrix of the classical products x^a H^b (determinant -64); the cusp P_{s_c} = (lam - lam_c)^2 Q with Q(lam_c), disc Q nonzero; all row directions at s_c + 0.005 in ball arithmetic (only 90 deg in [45, 135]); the cut of the satellite plane on a grid of \|s\| <= 5e-4, numerically | `frame_lineY.txt` | Lemma 11.7, Lemma 11.1(4), Lemma 11.11(5), Proposition 11.10 |
| `meijer_lineY.py` | the satellite pair at s = 0 equals the Meijer G^{3,0}_{2,3} formula (80 digits) and decays like e^{-1/|z|} on arg z = pi | `meijer_lineY.txt` | Lemma 11.9 |
| `complex_lineY.py` | complex parameters: Sigma and the collision points; at s = -3/4 the cyclic determinant, Newton points, edge polynomial, nu = -3/2 with its resultant, indicial roots 2/3, 7/3 (other cyclic vectors for comparison); ranks of C and C^2, and the nilpotent part of C near s = -3/4 (a simple zero); rank of C + 27/32 at 1/128; no root of P_s on the imaginary axis for \|s - 1/128\| <= 1/500 (exact bound and Sturm); the chamber heights along vertical segments, numerically | `complex_lineY.txt` | Lemma 12.5, Corollary 12.6(4), Remark 12.8; the chamber heights: the supplement, §S.16 |

Lean: `CubicBlowupAtoms.BlowupLineThreefold` in the repository of the paper (spectral identities, thresholds, root
brackets, mirror identities, complement, HRR and the Euler matrices; the supplement, §S.1), and
`CubicBlowupAtoms.TransportLineThreefold` (Lemma 12.5(1), (2) and Corollaries 12.6, 12.7).
