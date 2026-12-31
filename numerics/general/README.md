# general/: general centres

BSD-3-Clause. Exact checks for the general-centres material: Table `gc:tab:blp-rays` of the paper
(point blow-up on the admissible rays in (0, π/3)), and, in the supplement, Proposition `gc:prop:dp3`
(cubic surface as centre) and the lattice argument after it, and constants of section `gc:sec:supp`.
Run from this directory (or from `s1/` for the scripts there) with a Python that has numpy and sympy:
`python -I <script> > output/<name>.txt`.

| Script | What it checks |
|---|---|
| `blp_all_rays.py` | The ten decompositions of the sixteen rows: Gram matrices, spans of the triples, each mutation at a tie (exact); slope order and non-admissible directions at sample values of s (floating point) |
| `blp_rays_review2.py` | Independent re-derivation of the sixteen rows from χ of line bundles on Bl_p X, following the ties with the mutation lemma from D^A, D^B; semiorthogonality against π*N(A_X) at 15 values of s; slope order at 25 points of each interval |
| `dp3_block_exponents.py` | Exponents in the block of 0 for the cubic-surface centre: (3a − 4)(3a − 5)(a − 2)² = 0 |
| `dp3_review2.py` | (1) discriminant and values of the quartic q_s, and which root meets 1 at s = 1/16; (2) exhaustive search: E₆ has no isometric embedding in (ℤ⁸, id) (A₅, D₅ do, as controls); (3) the atom-block exponents a ∈ {1, 2}; (4) constants of section `gc:sec:supp` of the supplement (κ = ±3, Mukai form, discriminant form) |
| `e6_in_a2m_z6.py` | E₆ does embed in A₂(−1) ⊕ ℤ⁶: the lattice argument does not exclude the case in which the image of π*A_X carries the eigenvalue 0 (that case is excluded by the formal monodromy, `s1/`) |
| `s1/dp3_connection.py` | The small quantum product of Bl_S X on the eight ambient classes from the J-function (commutativity, self-adjointness, the quantum relations, the characteristic polynomial); the formal reduction at the two eigenvalues with a Jordan block: the shearing criterion vanishes identically in s and the residues have eigenvalues {−1, 0} (atom) and {−1/3, −2/3} (centre), symbolically in s (exact, about 2.5 min) |
| `s1/s1_checks.py` | Certificates for `gc:prop:dp3`(3) and the text after it: kernel and left kernel of c₁⋆ − u at the centre, the identity a(ρ+μ)κ = −3s(3ρ+1)(3ρ+2), the atom analogue ρ(ρ+1), the block of −6 of the cubic surface itself, and the Serre-type operator of B₈ = O_S^⊥ (x² + x + 1) |
| `s1/s1_independent.py` | Independent check from the matrix of c₁⋆ alone: pairing, self-adjointness, characteristic polynomial, and the formal solutions without logarithms at three values of s (exponents −2/3, −1/3 at the centre, none integer; −1, 0 at the atom); the rank-3 atom block at s = 1/16 |

The outputs in `output/` are those of the runs behind the paper; the exact statements are also
checked in Lean (modules `CubicBlowupAtoms.GeneralCentres*`).
