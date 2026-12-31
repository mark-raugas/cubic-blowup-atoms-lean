# plane/: the blow-up of a cubic fourfold along a plane (Section 10, Appendices S9–S12, and the supplement, §S.6)

All scripts are BSD-3-Clause. They need Python 3.12 with python-flint ≥ 0.9, sympy ≥ 1.14 and numpy. Run them with
`python -I` from this folder; they find each other through their own directory.

Conventions:
- q = Q^e = 1, Q′ = Q^{ℓ′} = σ, w = 1/z (y₁ = w, y₂ = σw²).
- The mirror map is trivial.
- The charge is Z(F) = (2π)² ∫_Y L·I·Γ̂·Ch(F), with L = 2H + f.
- Ring of Y: ℚ[H,f]/(f³, H³(H−f)), with E = H − f.

Eigenvalue names (continuation from σ → 0):
- X0, Xp, Xm: the X triple, ≈ 9σ^{1/3}ζ^k;
- P0, Pp, Pm: the P triple, ≈ −1 + 3σ^{1/3}ζ^k;
- Z: the K3 block at 0.

Objects:
- O(aH+bE);
- jE(aH+mE) = j_*(p*O_P(a) ⊗ O_E(mE));
- piO_P(k) = π*O_P ⊗ O(kH);
- lam1, lam2, lam3 = π*λ_i.

| script | what it does | output (in `output/`) | time |
|---|---|---|---|
| `plane_spectrum.py` | exact (sympy): intersection numbers, absence of the z⁻¹ term, Batyrev ring, charpoly λ³P₆, P₆(0), P₆(−1), disc, Jordan ranks, Sturm counts | `plane_spectrum.txt` | ~2 min |
| `ringY.py` | exact ring of Y, Todd class, χ on X̃, Chern characters of line bundles and of j_*(p*O(a) ⊗ O_E(mE)) (module) | none | none |
| `ktheory_plane.py` | π*[P], ch O_P, Orlov Gram, integral K_num(X) and K_num(A_X) by HNF (flint), the basis λ₁, λ₂, λ₃, Mukai signature | `ktheory_plane.txt` | ~1 min |
| `series_plane.py` | exact fmpq coefficients of the I-series and the action of θ-operators (module) | none | none |
| `h0_plane.py [SIGMA]` | GKZ operators; the rank-3 sub-D-module N = D·n and its symbol; the rank-9 quotient = ambient part; Wronskian of the cyclic vector; order-9 operator and Newton polygon at z = 0. Superseded for generic σ by `gkz_plane.py`. A rational SIGMA specializes steps 4–5 (Cramer by exact evaluation + interpolation, flint) | `h0_plane_<SIGMA>.txt`, `h0_plane_ops_<SIGMA>.txt` (run: 1/100, 1/20, 2/5) | ~30 s at fixed σ |
| `gkz_plane.py` | exact over ℚ(y₁,y₂) and ℚ[σ]: GKZ module, N = D·n (det 72 complement), M9; L9 on the curve with p_k ∈ ℤ[σ][w]; Newton polygon at w = ∞ for generic σ (vertex coefficients, edges c³P₆(−c) and (a−1)(a−2)(a−3)), resonance obstructions (all zero: no logarithms), ν = −2 with its resultant; Jordan type of c₁⋆ at 0 from L²P₆(L), L³P₆(L) | `gkz_plane.txt`, `L9_plane.txt` | ~20 s |
| `stokes_exact_plane.py` | certification of the root conditions on all of (0, 27/64): exact event polynomials (disc_y and rotated-line resultants of the difference polynomials, discriminants of the pivot polynomial), 20 events, one rigorous evaluation per interval, Smith's theorem at each event; conditions (L), (W1)–(W3), (X), (P), (R) of the root-geometry lemma | `stokes_exact_plane.txt` | ~5 s |
| `loop_plane.py` | certified σ-loop at \|σ\| = 10⁻⁴ (2·10⁴ arcs, Smith discs): permutation X₀ → X₊ → X₋, P₀ → P₊ → P₋, and admissibility of ψ = φ/3 for the row of the X₀-track (margin 73.8°) | `loop_plane.txt` | ~1 s |
| `pline_conic.py` | exact: χ(v,Tv), χ(v,T²v), χ(v,v) on K(ℙ²)⊗ℂ; the P-line cone d² = 2rc = the classes r·e^{xh} | `pline_conic.txt` | 1 s |
| `mirror_plane.py` | GHV mirror (nef partition {0,1,3} / {2,4,5,E}): the critical point on the positive real locus, Res_a = −P₆(T), uniqueness, the midpoint resultant (X0 is the unique max Re) | `mirror_plane.txt` | ~1 min |
| `realmax_plane.py` | ball arithmetic (flint) with exact resultants and Sturm counts (sympy): at the two positive zeros σ ≈ 0.0025019, 1.18976 of the midpoint resultant, X0 is the only root of P₆ with positive real part (the others have Re ≤ −0.6438, resp. ≤ −0.137130), so X0 is the unique max Re for every σ > 0 | `realmax_plane.txt` | ~1 s |
| `qcc_plane.py` | arb engine (module): B-coefficients, Γ̂, I(z), charges, Chern characters | none | none |
| `spectrum_names.py` | numerical roots of P₆ named by continuation from σ = 10⁻⁷ (module) | none | none |
| `sector_scan_plane.py SIGMA T [PREC] [NMAX]` | 72-ray scan of the leading exponential rate of Z(F) for line bundles, jE objects, π*O_P(k), λ_i. Needs NMAX ≳ 3·max\|u\|·T | `scan_plane_<SIGMA>.txt/.json` | ~5 min (σ = 0.05, T = 8, NMAX = 200) |
| `zero_sector_plane.py SIGMA [THETA…]` | ϖ̃(λ_i) as the z-coefficient of Z(π*λ_i) (fit with log terms), the Mukai vector Ω, the 𝒫₀⁺ test (positive plane, BLMS orientation, (−2)-classes in the kernel of ϖ̃, the line (GRe Ω)×(GIm Ω)), and the rate of Z(j_*O_E(E)) (P-line test) | `zero_sector_<SIGMA>.txt` | ~3 min |
| `h2_ktheory_plane.py` | exact (sympy): pairings on Φ⁺K(P), the cone 2rc − d², twists by O(L) and duals, the window mutations O(−f), j_*O_E(E), O(f), the reality minors (gcd Re x); the line of P₀ at arg z = π: reality forces the jump coefficient μ = −3 (the Stokes number of Remark S11.9; `sc` in the code) | `h2_ktheory_plane.txt` | 2 s |
| `h2_meijer_plane.py` | the Meijer G^{3,0}_{2,3} identity of Lemma S11.5 (`lem:blpl-meijer`): residue sum, against the I-series; the Mellin convolution and shift relation, decay rates along arg z = π | `h2_meijer_plane.txt` | a few minutes |
| `h2_cert_plane.py` | ball arithmetic (Smith discs, ≈5·10⁶ intervals): Lemma S11.7 (`lem:blpl-H2geom`), i.e. row directions at σ = 10⁻⁴, the Galois loops of P₀, P₊, the path to the X₊/P₀ crossing σ_× and the loop around it, the zeros of Δ in the disc | `h2_cert_plane.txt` | ~10 min |
| `h3_frame_plane.py` | exact: Gröbner basis of R_σ, the nine ⋆-monomials f^aH^b as a basis of QH_amb (minor 72); classical Gram of the nine f^aH^b (det 648, the triangularity proof) | `h3_frame_plane.txt` | ~1 min |

Runs in `output/`:
- scans at σ = 0.01, 0.05, 0.3 (T = 8, NMAX = 200) and σ = 1 (T = 3, NMAX = 240);
- zero sector at σ = 0.01, 0.05, 0.2, 0.3, 0.4, 0.42, 1.

At σ = 1 > 27/64 the zero-sector fit is unstable for λ₂, λ₃: they acquire a P0 component (second regime).
