/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupPlaneKTheory
public import CubicBlowupAtoms.BlowupPlaneSpectrum
public import CubicBlowupAtoms.BlowupPlaneODE
public import CubicBlowupAtoms.BlowupPlaneRoots
public import CubicBlowupAtoms.BlowupPlaneH2
public import CubicBlowupAtoms.BlowupPlaneH3
public import CubicBlowupAtoms.BlowupPlaneSigmaODE

/-!
# The plane blow-up of a cubic fourfold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the blow-up
`X̃ = Bl_P X → X` of a cubic fourfold `X ∈ 𝒞₈` along a plane `P ⊂ X`, a case not treated in
arXiv:2608.12191. The exact, finite statements of the follow-on paper are split over seven modules:

* `CubicBlowupAtoms.BlowupPlaneKTheory`: the cohomology ring `ℚ[H, f]/(f³, H³(H − f))` of the toric
  ambient `Bl_P ℙ⁵` and its intersection numbers (`∫H⁴ = 3`, `∫c₁⁴ = 192`, `∫H²f² = 2`,
  `∫f⁴ = 0`, `∫E⁴ = 3`, Mori-cone numbers, `c₁ = 2H + f`, `c₁·β = 1` only for `β = e`), the HRR
  pairing with the master formula `χ(O(aH + bf)) = (a + 1)(a + 2b + 2)(a² + 2ab + 3a + 2b + 4)/8`,
  the Gram matrices of `prop:blpl-natural` and of Orlov's decomposition, the mutation, the `χ`-Gram
  matrix of `K_num(A_X)` (determinant `8`, `LDLᵀ`, signature `(2, 1)` for `−χ`) with its
  orthogonality to the six exceptional objects, the lattice `[[3, 1], [1, 3]]`, `Ann(L)`, the
  P-line conic of `thm:blpl-H2`, and the finite steps of the proof of (H2) (pairings on `Φ⁺K(P)`,
  twists, the final solve);
* `CubicBlowupAtoms.BlowupPlaneSpectrum`: the spectrum polynomial `P₆` (`P₆(0) = −σ(64σ − 27)²`, the
  discriminant `3¹⁸σ⁴(64σ + 1)³C²` via a Bézout identity, separability for `σ > 0`, a positive
  and a negative real root, `Δ ≠ 0` on `(0, σ_c)`), the annihilator `L³P₆(L) = 0` and the
  Jordan type (`L²P₆(L) ≠ 0` for `σ ≠ σ_c`, via `12 × 12` matrices), and the algebraic part of
  the mirror minimum (`P₆(σ(a), T(a)) = 0`, the critical point, monotonicity of `σ^{1/3}`),
  and the two-variable frame (a `9 × 9` minor of the `L·fᵃHᵇ` is `72`);
* `CubicBlowupAtoms.BlowupPlaneODE`: the Newton polygon of the order-9 operator `𝓛_σ` at `w = ∞`
  (vertex coefficients, the slope-1 edge `360Δc³P₆(−c)`, the indicial polynomial
  `∝ (a − 1)(a − 2)(a − 3)`, the vanishing resonance obstructions `χ₁₅(1) = χ₁₅(2) = χ₁₄(1) = 0`,
  `ν = −2` via the order-`w¹⁸` identity and a Bézout certificate for `Res_c(P₆(−c), ρ_σ)`);
* `CubicBlowupAtoms.BlowupPlaneRoots`: the `Q`-side of `lem:blpl-rootgeom`
  (`P₆(d)P₆(−d) = Q(σ, d²)`, `disc_y Q` and `R_Q` as Bézout identities, their zeros in `(0, σ_c)`:
  three of the twenty events), and the two real roots of `P₆` at `σ = 1/20`;
* `CubicBlowupAtoms.BlowupPlaneH2`: (H2), `lem:blpl-frame` (the Gram matrix `648` of the nine
  classical products and the triangularity step), the cone and reality steps, the Stokes number
  `μ = −3` of `rem:blpl-H2mech`, the analytic inputs as `PLinesInput`, and the crossing root of
  `C(σ)` (Rouché certificate);
* `CubicBlowupAtoms.BlowupPlaneH3`: (H3), the lattice data of `lem:blpl-h3lattice` by HRR (`Ψ`,
  duality, `E₃`, the `(−2)`-classes `±λ₃`, the vector `𝗎`), the four mutations of `lem:blpl-sigmac`
  giving `s_{λ₃}`, the monodromy checks `(λ + 1)³` with one Jordan block, the algebra of
  `thm:blpl-H3`(1)–(3) from the inputs `H3Input`, and the zeros of `Δ` near `0` and `σ_c`;
* `CubicBlowupAtoms.BlowupPlaneSigmaODE`: the `σ`-equation `𝒟a₁ = 0` of `lem:blpl-sigmaode` from the
  zero-block coefficient identities (`ZeroBlockCoeffs`), `𝒟` as the symmetric square of the
  Gauss operator, Clausen's identities `F₋F₊ = ₃F₂(½, ½, ½; ⅔, 4/3)`, `F∓² = ₃F₂` on `ℚ⟦x⟧`,
  the local exponents, Fuchs relations and `j = 4096σ`.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Conjecture `conj:selection-rule`, Lemma
  `lem:zero-sector`
-/

@[expose] public section
