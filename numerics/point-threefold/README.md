# point-threefold/: the point blow-up of a cubic threefold (n = 3)

BSD-3-Clause. Exact computations for the case n = 3 of Section 8 (the point blow-up of a smooth cubic
threefold Y). Python 3.12 with python-flint 0.9, SymPy 1.14, NumPy and mpmath (no SciPy). Run every
script with `python -I` from this folder; outputs go to `output/`.

| script | what it checks | results | output |
|---|---|---|---|
| `algebra3.py` | H*(Bl_p P⁴), c₁, Batyrev ring and spectrum, Q_s, discriminant, the ρ = 1 locus, V = 4U/27; Euler pairings, κ₁, κ₂, Ψ, the decompositions A and B, mutation classes, Stokes-orthogonality carriers; Stokes directions on 3300 values of s | Lemmas 7.1, 8.4, Proposition 8.14 (n = 3) | `algebra3.txt` |
| `h0_ode3.py` | GKZ operators, the quantum Lefschetz relation n₁, M₆, the stability of N, the cyclic vector and determinant, the order-6 operator and its coefficients p_k, Newton polygon, indicial and edge polynomials, ν = −3/2 | Lemma 8.6 (n = 3), Appendix S2 | `h0_ode3.txt` |
| `h1_mirror3.py` | toric data, nef partition, smoothness of the mirror, AM–GM bound, T = u₊ (resultant), bordered Hessian; numerical check of c = (2π)^{3/2} | Lemma 8.10 (n = 3) | `h1_mirror3.txt` |
| `h2_deform3.py` | rank of Λ₀ (= 6), H·E = 0 | Proposition 8.9 (n = 3) | `h2_deform3.txt` |
| `qcc_engine3.py` | ball-arithmetic engine for the charges (module, imported by `h1_mirror3.py`) | — | — |

For n = 4 the same steps are in `../blowup-algebra/`, which also has the certificates d T = Σ C_k ∘ G_k.
