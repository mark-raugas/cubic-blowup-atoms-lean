/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPlaneKTheory
public import CubicBlowupAtoms.BlowupPlaneSpectrum
public import CubicBlowupAtoms.ComplexRootCert

/-!
# The plane blow-up of a cubic fourfold: the exact parts of the proof of (H3)

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_P X`, `X ∈ 𝒞₈`: the lattice data of Lemma `lem:blpl-h3lattice`, the shape of the charge in
Lemma `lem:blpl-h3sym`, the mutation count of Lemma `lem:blpl-sigmac`, the checks of Remark
`rem:blpl-H3modular`, and the algebra of Theorem `thm:blpl-H3`(1)–(3). The `σ`-equation, Clausen's
identity and the hypergeometric data are in `CubicBlowupAtoms.BlowupPlaneSigmaODE`.

## Main results

* By HRR on `X̃` (`CubicBlowupAtoms.BlowupPlaneKTheory`; identities of classes are stated after
  multiplication by `L`, i.e. in `H^•_amb = H^•(Y)/Ann(L)`, `mul_LL_eq_zero_iff`): `Psi_lam`
  (`Ψ = L_O ∘ (− ⊗ O(1))`: `Ψλ₁ = λ₂`, `Ψλ₂ = −λ₁ − λ₂`, `Ψλ₃ = −λ₁ − λ₂ + λ₃`), `dual_lam`
  (`(π^*λ₁)^∨ = −π^*λ₁ − 6[O]`, `(π^*λ₂)^∨ = π^*(λ₁ + λ₂) + 3[O]`, `(π^*λ₃)^∨ = π^*λ₃`), `chi_E3`
  (`χ(E₃, π^*λᵢ) = −χ(λ₃, λᵢ)`, `χ(E₃, E₃) = 1`, `E₃ = j_*O_E(E)`), `twist_lam`
  (`v(−1) = Ψ⁻¹v + χ(O(3), v)[O(−1)]`);
* the lattice `K_num(A_X)` in the basis `λ₁, λ₂, λ₃` (`λ₁`, `λ₂` are the paper's `λ′₁`, `λ′₂`; Mukai
  form `(·,·) = −χ`): `PsiK_cube`, `PsiK_isometry`, `PsiK_xperp`, `mk_xperp`
  (`x_⊥ = λ₁ + 2λ₂ − 3λ₃`, `(x_⊥, x_⊥) = −24`, `(x_⊥, λ₃) = 8`), `iotaK_sq`, `iotaK_isometry`,
  `minus_two_sq` (`δ² = 2(a + c)(3a − c)` for `δ = aλ₁ + 2aλ₂ + cλ₃`), `minus_two_classes` (for such
  `δ`, `δ² = −2` forces `δ = ±λ₃`);
* the vector `𝗎` (`ζ = e^{2πi/3}`): `zeta_sq`, `mk_u` (`(𝗎, λ₁) = 1`, `(𝗎, λ₂) = ζ`,
  `(𝗎, λ₃) = i/√3`, `(𝗎, 𝗎) = 0`, `(𝗎, 𝗎̄) = 1`, `(𝗎, x_⊥) = 0`), `u_eigen` (the covectors
  `(𝗎, ·)`, `(x_⊥, ·)`, `(𝗎̄, ·)` are eigencovectors of `Ψ` for `ζ`, `1`, `ζ̄`);
* the four mutations of `lem:blpl-sigmac` in `ℤE₃ ⊕ π^*K_num(A_X)`: `flip_one`, `flip_three`
  (the two new lines), `flip_A` (the subspaces), `four_flips` (the tracked class ends at
  `s_{λ₃}G`), `reverse_flips` (the other order gives `s_{λ₃}` again);
* Remark `rem:blpl-H3modular`: `monodromy_charpoly` (`Ψ^{±1}s_{λ₃}`, `s_{λ₃}Ψ^{±1}` have
  characteristic polynomial `(λ + 1)³`), `monodromy_jordan` (a single Jordan block);
* Theorem `thm:blpl-H3`: `H3Input` (the analytic inputs), `H3Input.r_eq`, `H3Input.s_eq`,
  `H3Input.isotropy_coeff` (`3s'² + 16r = 0`), `H3Input.margin` (`|r|t₁² = (2 − √3)² < 1`),
  `H3Input.positive` (for `0 ≤ t < t₁`: `Re Ω ⊥ Im Ω`, equal squares `(1 + rt²)²/2 > 0`),
  `H3Input.pair_lam3` (`(Ω, λ₃) ∝ r(t − t₁)(t − t₂) ≠ 0`), `H3Input.no_minus_two`
  (no `(−2)`-class is orthogonal to `Ω_σ` on `(0, σ_c)`);
* the zero set of `Δ` near `0` and `σ_c`: `Dpl_eq_zero_near_zero` (`|σ| ≤ 4·10⁻⁴`),
  `Dpl_eq_zero_near_sigmac` (`|σ − 27/64| ≤ 10⁻³`), and the start of the loop of
  `lem:blpl-h3sym`(1): `Xplus_root` (a simple root `ξ₊` of `P₆` at `σ = 10⁻⁴` in the second
  quadrant, so `arg ξ₊ > π/2` and `Re(ξ₊e^{−5πi/6}) > 0`).

## Implementation notes

The analytic inputs (the uniform zero-block expansion via Sabbah's Thm 12.5, the transport of
`lem:blpl-deform` along the loops, the slope rule and pairing identity, the certified loop geometry
of the loops in `ψ` and around `σ_c`, Gauss's connection formula, and BLMNPS Thm 29.1) are not
formalized. Theorem `thm:blpl-H3` is stated in terms of the Schwarz ratio `t = y₊/y₋` and the
normalised constants `r = k₊/k₋`, `s' = k_⊥/k₋`: `H3Input` records Gauss's ratio
`t₂ = (2 + √3)²t₁` and the vanishing `g(t₁) = g(t₂) = 0` of `g(t) = rt² + √3s't − 1` that the
monodromy at `σ_c` gives, and the theorems derive the `𝒫₀⁺` conditions from them.
-/

@[expose] public section

namespace K3Atoms.BlowupPlane

open PLR Matrix

/-! ### HRR: `Ψ`, duality, `E₃` (`lem:blpl-h3lattice`) -/

/-- `Ψ = L_O ∘ (− ⊗ O(1))` on classes: `v ↦ v(1) − χ(O, v(1))[O]`. -/
def Psi (a : PLR) : PLR := a * chLB 1 0 - cst (chiB 1 (a * chLB 1 0))

/-- The coordinates of `π^*λ₁`, `π^*λ₂`, `π^*λ₃` and `E₃ = ch j_*O_E(E)` in `H^•(Y)`. -/
theorem lam1_eq : lam1 = ⟨-3, 0, 0, 2, 0, 0, 0, 0, 0, -1 / 3, 0, 11 / 60⟩ := by
  ext <;> simp [lam1, pv, Fin.sum_univ_five, BlowupPoint.v1, chLB_eq, cst] <;> norm_num
theorem lam2_eq : lam2 = ⟨0, 0, 0, -1, 0, 0, 1 / 2, 0, 0, 1 / 6, -1 / 8, 3 / 40⟩ := by
  ext <;> simp [lam2, pv, Fin.sum_univ_five, BlowupPoint.w1, chLB_eq, cst] <;> norm_num
theorem lam3_eq : lam3 = ⟨-1, 0, -1, 0, 2, 0, -1, 0, 0, 0, -1 / 12, 0⟩ := by
  ext <;> simp [lam3, chOP, classP, chLB_eq, cst, pow_succ, HH, ff] <;> norm_num
theorem E3_eq : Phi 0 = ⟨0, -1, 1 / 2, 1, -1, 1 / 2, 1 / 2, -1 / 2, 1 / 4, 1 / 6, -1 / 8, 1 / 20⟩ := by
  ext <;> simp [Phi, jE, chLB_eq] <;> norm_num

/-- **`Ψ` on `λ₁, λ₂, λ₃`** (`lem:blpl-h3lattice`): `Ψλ₁ = λ₂`, `Ψλ₂ = −λ₁ − λ₂`,
`Ψλ₃ = −λ₁ − λ₂ + λ₃`, by HRR. -/
theorem Psi_lam : LL * Psi lam1 = LL * lam2 ∧ LL * Psi lam2 = LL * (-lam1 - lam2) ∧
    LL * Psi lam3 = LL * (-lam1 - lam2 + lam3) := by
  rw [lam1_eq, lam2_eq, lam3_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    ext <;> simp [Psi, chiB, intY, tdL_eq, dual, chLB_eq, cst, LL, HH, ff] <;> norm_num

/-- **Duality** (`lem:blpl-h3lattice`): `(π^*λ₁)^∨ = −π^*λ₁ − 6[O]`,
`(π^*λ₂)^∨ = π^*(λ₁ + λ₂) + 3[O]`, `(π^*λ₃)^∨ = π^*λ₃`, with no components on the other five
exceptional objects; so `ι λ₁ = −λ₁`, `ι λ₂ = λ₁ + λ₂`, `ι λ₃ = λ₃`. -/
theorem dual_lam : LL * dual lam1 = LL * (-lam1 - cst 6) ∧
    LL * dual lam2 = LL * (lam1 + lam2 + cst 3) ∧ LL * dual lam3 = LL * lam3 := by
  rw [lam1_eq, lam2_eq, lam3_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [dual, cst, LL, HH, ff] <;> norm_num

/-- **`E₃ = j_*O_E(E)` and `π^*K_num(A_X)`** (`lem:blpl-h3lattice`): `χ(π^*λᵢ, E₃) = 0`,
`χ(E₃, π^*λᵢ) = −χ(λ₃, λᵢ)` (`= 0, 1, −2`), `χ(E₃, E₃) = 1`. -/
theorem chi_E3 : (∀ i, chiB (lams i) (Phi 0) = 0) ∧
    (∀ i, chiB (Phi 0) (lams i) = -chiB lam3 (lams i)) ∧ chiB (Phi 0) (Phi 0) = 1 := by
  refine ⟨fun i ↦ (lam_orth i 2).1, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp only [lams] <;> rw [lam1_eq, lam2_eq, lam3_eq, E3_eq] <;>
      norm_num [chiB, intY, tdL_eq, dual]
  · rw [E3_eq]; norm_num [chiB, intY, tdL_eq, dual]

/-- **The twist by `O(−1)`** (proof of `lem:blpl-h3sym`(1)): `v(−1) = Ψ⁻¹v + χ(O(3), v)[O(−1)]`,
with `Ψ⁻¹λ₁ = −λ₁ − λ₂`, `Ψ⁻¹λ₂ = λ₁`, `Ψ⁻¹λ₃ = −λ₂ + λ₃` and `χ(O(3), λᵢ) = −6, 3, 0`. -/
theorem twist_lam :
    LL * (lam1 * chLB (-1) 0) = LL * (-lam1 - lam2 + cst (chiB (chLB 3 0) lam1) * chLB (-1) 0) ∧
    LL * (lam2 * chLB (-1) 0) = LL * (lam1 + cst (chiB (chLB 3 0) lam2) * chLB (-1) 0) ∧
    LL * (lam3 * chLB (-1) 0) = LL * (-lam2 + lam3 + cst (chiB (chLB 3 0) lam3) * chLB (-1) 0) ∧
    chiB (chLB 3 0) lam1 = -6 ∧ chiB (chLB 3 0) lam2 = 3 ∧ chiB (chLB 3 0) lam3 = 0 := by
  rw [lam1_eq, lam2_eq, lam3_eq]
  have c1 : chiB (chLB 3 0) ⟨-3, 0, 0, 2, 0, 0, 0, 0, 0, -1 / 3, 0, 11 / 60⟩ = -6 := by
    norm_num [chiB, intY, tdL_eq, dual, chLB_eq]
  have c2 : chiB (chLB 3 0) ⟨0, 0, 0, -1, 0, 0, 1 / 2, 0, 0, 1 / 6, -1 / 8, 3 / 40⟩ = 3 := by
    norm_num [chiB, intY, tdL_eq, dual, chLB_eq]
  have c3 : chiB (chLB 3 0) ⟨-1, 0, -1, 0, 2, 0, -1, 0, 0, 0, -1 / 12, 0⟩ = 0 := by
    norm_num [chiB, intY, tdL_eq, dual, chLB_eq]
  rw [c1, c2, c3]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    ext <;> simp [chLB_eq, cst, LL, HH, ff] <;> norm_num

/-! ### The lattice `K_num(A_X)` in the basis `λ₁, λ₂, λ₃` -/

section Lattice

variable {R : Type*} [CommRing R]

/-- The `χ`-Gram matrix of `λ₁, λ₂, λ₃` (`lam_gram`). -/
def GK : Matrix (Fin 3) (Fin 3) R := !![-2, 1, 0; 1, -2, -1; 0, -1, 2]

/-- The Mukai pairing `(v, w) = −χ(v, w)` on coordinate vectors. -/
def mkv (v w : Fin 3 → R) : R := -(v ⬝ᵥ (GK *ᵥ w))

/-- The matrix of `Ψ` (columns: `Ψλ₁ = λ₂`, `Ψλ₂ = −λ₁ − λ₂`, `Ψλ₃ = −λ₁ − λ₂ + λ₃`). -/
def PsiK : Matrix (Fin 3) (Fin 3) R := !![0, -1, -1; 1, -1, -1; 0, 0, 1]

/-- The matrix of `ι` (`ιλ₁ = −λ₁`, `ιλ₂ = λ₁ + λ₂`, `ιλ₃ = λ₃`). -/
def iotaK : Matrix (Fin 3) (Fin 3) R := !![-1, 1, 0; 0, 1, 0; 0, 0, 1]

/-- `x_⊥ = λ₁ + 2λ₂ − 3λ₃`. -/
def xperp : Fin 3 → R := ![1, 2, -3]

/-- The basis vector `λ₃`. -/
def lam3v : Fin 3 → R := ![0, 0, 1]

/-- The matrix of the reflection `s_{λ₃} v = v + (v, λ₃)λ₃`. -/
def S3K : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; 0, 1, -1]

theorem GK_eq_lam_gram : (GK : Matrix (Fin 3) (Fin 3) ℚ) = euler lams := lam_gram.symm

/-- **`Ψ³ = 1`, and `Ψ` is an isometry** (`lem:blpl-h3lattice`). -/
theorem PsiK_cube : (PsiK : Matrix (Fin 3) (Fin 3) R) ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PsiK, Matrix.mul_apply, Fin.sum_univ_succ]

theorem PsiK_isometry : (PsiK : Matrix (Fin 3) (Fin 3) R).transpose * GK * PsiK = GK := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PsiK, GK, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- **`x_⊥` spans `A₂^⊥`**: `Ψx_⊥ = x_⊥`, `(x_⊥, λ₁) = (x_⊥, λ₂) = 0`, `(x_⊥, x_⊥) = −24`,
`(x_⊥, λ₃) = 8`. -/
theorem PsiK_xperp : (PsiK : Matrix (Fin 3) (Fin 3) R) *ᵥ xperp = xperp := by
  ext i; fin_cases i <;> simp [PsiK, xperp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem mk_xperp : mkv (xperp : Fin 3 → R) ![1, 0, 0] = 0 ∧ mkv (xperp : Fin 3 → R) ![0, 1, 0] = 0 ∧
    mkv (xperp : Fin 3 → R) xperp = -24 ∧ mkv (xperp : Fin 3 → R) lam3v = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mkv, xperp, lam3v, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **`ι` is an isometric involution.** -/
theorem iotaK_sq : (iotaK : Matrix (Fin 3) (Fin 3) R) * iotaK = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iotaK, Matrix.mul_apply, Fin.sum_univ_succ]

theorem iotaK_isometry : (iotaK : Matrix (Fin 3) (Fin 3) R).transpose * GK * iotaK = GK := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [iotaK, GK, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- `S3K` is the reflection in `λ₃`: `s_{λ₃} v = v + (v, λ₃)λ₃`. -/
theorem S3K_eq (v : Fin 3 → R) : (S3K : Matrix (Fin 3) (Fin 3) R) *ᵥ v = v + mkv v lam3v • lam3v := by
  ext i; fin_cases i <;>
    simp [S3K, mkv, lam3v, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **`δ² = 2(a + c)(3a − c)`** for `δ = aλ₁ + 2aλ₂ + cλ₃` (`lem:blpl-h3lattice`). -/
theorem minus_two_sq (a c : R) : mkv ![a, 2 * a, c] ![a, 2 * a, c] = 2 * (a + c) * (3 * a - c) := by
  simp [mkv, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

end Lattice

/-- **The `(−2)`-classes with `b = 2a`** (`thm:blpl-H3`(3)): `2(a + c)(3a − c) = −2` over `ℤ` forces
`a = 0`, `c = ±1`, i.e. `δ = ±λ₃`. -/
theorem minus_two_classes {a c : ℤ} (h : 2 * (a + c) * (3 * a - c) = -2) :
    a = 0 ∧ (c = 1 ∨ c = -1) := by
  have h' : (a + c) * (3 * a - c) = -1 := by linarith
  have hu : IsUnit (a + c) := IsUnit.of_mul_eq_one (-(3 * a - c)) (by linarith)
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] at h' <;> constructor <;> omega

/-! ### The local monodromies (`rem:blpl-H3modular`) -/

open Polynomial in
/-- **The characteristic polynomials** of `Ψs_{λ₃}`, `s_{λ₃}Ψ`, `Ψ⁻¹s_{λ₃}` and `s_{λ₃}Ψ⁻¹`
(`Ψ⁻¹ = Ψ²`) are `(λ + 1)³`, as the exponents `½, ½, ½` of `𝒟` at `x = ∞` require. -/
theorem monodromy_charpoly :
    ((PsiK : Matrix (Fin 3) (Fin 3) ℚ) * S3K).charpoly = (X + 1) ^ 3 ∧
    ((S3K : Matrix (Fin 3) (Fin 3) ℚ) * PsiK).charpoly = (X + 1) ^ 3 ∧
    ((PsiK : Matrix (Fin 3) (Fin 3) ℚ) ^ 2 * S3K).charpoly = (X + 1) ^ 3 ∧
    ((S3K : Matrix (Fin 3) (Fin 3) ℚ) * PsiK ^ 2).charpoly = (X + 1) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, PsiK, S3K, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_succ,
      pow_two, map_ofNat]
    ring

/-- **A single Jordan block**: for each of the four products `M`, `(M + 1)³ = 0` and
`(M + 1)² ≠ 0` (`rank(M + 1) = 2`). -/
theorem monodromy_jordan :
    ∀ M ∈ ({PsiK * S3K, S3K * PsiK, PsiK ^ 2 * S3K, S3K * PsiK ^ 2} :
      Set (Matrix (Fin 3) (Fin 3) ℚ)), (M + 1) ^ 3 = 0 ∧ (M + 1) ^ 2 ≠ 0 := by
  intro M hM
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl | rfl | rfl <;> refine ⟨?_, fun h ↦ ?_⟩ <;>
    rw [Matrix.one_fin_three] at *
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [PsiK, S3K, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num)
    | (have := congrFun (congrFun h 0) 0
       simp [PsiK, S3K, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
       try norm_num at this)

/-! ### The vector `𝗎` (`lem:blpl-h3sym`) -/

section U

open Complex

/-- `ζ = e^{2πi/3} = −1/2 + (√3/2) i`. -/
noncomputable def zeta : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **`ζ² + ζ + 1 = 0`, `ζ̄ = ζ² = −1 − ζ`, `1 + 2ζ = √3 i`.** -/
theorem zeta_sq : zeta ^ 2 + zeta + 1 = 0 ∧ (starRingEnd ℂ) zeta = -1 - zeta ∧
    1 + 2 * zeta = Real.sqrt 3 * I := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [zeta, pow_two] <;> nlinarith [sqrt3_sq]

/-- `𝗎 = ((2 + ζ)/3)λ₁ + ((1 + 2ζ)/3)λ₂ ∈ A₂ ⊗ ℂ`. -/
noncomputable def uvec : Fin 3 → ℂ := ![(2 + zeta) / 3, (1 + 2 * zeta) / 3, 0]

/-- `𝗎̄`. -/
noncomputable def ubar : Fin 3 → ℂ := fun i ↦ (starRingEnd ℂ) (uvec i)

theorem ubar_eq : ubar = ![(1 - zeta) / 3, (-1 - 2 * zeta) / 3, 0] := by
  have h := zeta_sq.2.1
  ext i; fin_cases i <;> simp [ubar, uvec, map_ofNat, h] <;> ring

/-- **The pairings of `𝗎`** (`lem:blpl-h3sym`): `(𝗎, λ₁) = 1`, `(𝗎, λ₂) = ζ`, `(𝗎, λ₃) = i/√3`,
`(𝗎, 𝗎) = 0`, `(𝗎, 𝗎̄) = 1`, `(𝗎, x_⊥) = 0`. -/
theorem mk_u : mkv uvec ![1, 0, 0] = 1 ∧ mkv uvec ![0, 1, 0] = zeta ∧
    mkv uvec lam3v = I / Real.sqrt 3 ∧ mkv uvec uvec = 0 ∧ mkv uvec ubar = 1 ∧
    mkv uvec xperp = 0 := by
  obtain ⟨h1, -, h3⟩ := zeta_sq
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hs2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
  rw [ubar_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mkv, uvec, xperp, lam3v, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ring
  · ring
  · field_simp
    linear_combination (Real.sqrt 3 : ℂ) * h3 + I * hs2
  · first
      | (linear_combination (4 / 3 : ℂ) * h1) | (linear_combination (2 / 3 : ℂ) * h1)
      | (linear_combination (-4 / 3 : ℂ) * h1) | (linear_combination (-2 / 3 : ℂ) * h1)
  · first
      | (linear_combination (4 / 3 : ℂ) * h1) | (linear_combination (2 / 3 : ℂ) * h1)
      | (linear_combination (-4 / 3 : ℂ) * h1) | (linear_combination (-2 / 3 : ℂ) * h1)
  · right; norm_num

/-- **The eigencovectors of `Ψ`** (`lem:blpl-h3sym`): `(𝗎, Ψv) = ζ(𝗎, v)`, `(x_⊥, Ψv) = (x_⊥, v)`,
`(𝗎̄, Ψv) = ζ̄(𝗎̄, v)`; `ζ, 1, ζ̄ = e^{−2πie}` for `e = −⅓, 0, ⅓`. -/
theorem u_eigen (v : Fin 3 → ℂ) : mkv uvec (PsiK *ᵥ v) = zeta * mkv uvec v ∧
    mkv xperp (PsiK *ᵥ v) = mkv xperp v ∧
    mkv ubar (PsiK *ᵥ v) = (starRingEnd ℂ) zeta * mkv ubar v := by
  obtain ⟨h1, h2, -⟩ := zeta_sq
  rw [ubar_eq, h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [mkv, uvec, xperp, PsiK, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · first
      | (linear_combination (-(3 * v 1 + 2 * v 2) / 3) * h1)
      | (linear_combination ((3 * v 1 + 2 * v 2) / 3) * h1)
  · ring
  · first
      | (linear_combination (-(3 * v 1 + 2 * v 2) / 3) * h1)
      | (linear_combination ((3 * v 1 + 2 * v 2) / 3) * h1)

end U

/-! ### The four mutations of `lem:blpl-sigmac` -/

section Mutations

/-- The Euler form on `ℤE₃ ⊕ π^*K_num(A_X)` in the basis `E₃, λ₁, λ₂, λ₃` (`chi_E3`,
`lam_gram`; first argument = row). -/
def M4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 1, -2; 0, -2, 1, 0; 0, 1, -2, -1; 0, 0, -1, 2]

/-- `χ(v, w)`. -/
def chi4 (v w : Fin 4 → ℚ) : ℚ := v ⬝ᵥ (M4 *ᵥ w)

/-- `E₃`, and the line after the first flip, `E₃ + λ₃`. -/
def e3v : Fin 4 → ℚ := ![1, 0, 0, 0]
def ell1 : Fin 4 → ℚ := ![1, 0, 0, 1]

/-- The projection along a line `ℓ` onto `{v : χ(v, ℓ) = 0}`. -/
def projAlong (ℓ G : Fin 4 → ℚ) : Fin 4 → ℚ := G - (chi4 G ℓ / chi4 ℓ ℓ) • ℓ

/-- `s_{λ₃}` on `π^*K_num(A_X)`: `G ↦ G − χ(G, λ₃)λ₃`. -/
def refl3 (G : Fin 4 → ℚ) : Fin 4 → ℚ := G - chi4 G ![0, 0, 0, 1] • ![0, 0, 0, 1]

theorem chi4_apply (v w : Fin 4 → ℚ) : chi4 v w =
    v 0 * (w 0 + w 2 - 2 * w 3) + v 1 * (-2 * w 1 + w 2) + v 2 * (w 1 - 2 * w 2 - w 3) +
      v 3 * (-w 2 + 2 * w 3) := by
  simp [chi4, M4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-- **First flip (first kind):** the new line is the left orthogonal of `A = π^*K_num(A_X)`:
`χ(v, a) = 0` for all `a ∈ A` iff `v ∈ ℚ(E₃ + λ₃)`. -/
theorem flip_one (v : Fin 4 → ℚ) : (∀ a : Fin 4 → ℚ, a 0 = 0 → chi4 v a = 0) ↔
    ∃ c : ℚ, v = c • ell1 := by
  constructor
  · intro h
    have h1 := h ![0, 1, 0, 0] rfl
    have h2 := h ![0, 0, 1, 0] rfl
    have h3 := h ![0, 0, 0, 1] rfl
    simp [chi4_apply] at h1 h2 h3
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [ell1] <;> linarith
  · rintro ⟨c, rfl⟩ a ha
    simp [chi4_apply, ell1, ha]; ring

/-- **Third flip (first kind):** the left orthogonal of `A' = {v : χ(v, E₃ + λ₃) = 0}` is `ℚE₃`:
the line returns. -/
theorem flip_three (v : Fin 4 → ℚ) : (∀ a : Fin 4 → ℚ, chi4 a ell1 = 0 → chi4 v a = 0) ↔
    ∃ c : ℚ, v = c • e3v := by
  constructor
  · intro h
    have h1 := h ![0, 1, 0, 0] (by simp [chi4_apply, ell1])
    have h2 := h ![-1, 0, 1, 0] (by simp [chi4_apply, ell1]; norm_num)
    have h3 := h ![2, 0, 0, 1] (by simp [chi4_apply, ell1]; norm_num)
    simp [chi4_apply] at h1 h2 h3
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [e3v] <;> linarith
  · rintro ⟨c, rfl⟩ a ha
    rw [chi4_apply] at ha
    simp [ell1] at ha
    simp [chi4_apply, e3v]; right; linarith

/-- **The subspaces** (second and fourth flips): `{v : χ(v, E₃) = 0} = A = π^*K_num(A_X)` (the
subspace returns), and `χ(ℓ, ℓ) = 1` for both lines. -/
theorem flip_A (v : Fin 4 → ℚ) : (chi4 v e3v = 0 ↔ v 0 = 0) ∧ chi4 e3v e3v = 1 ∧
    chi4 ell1 ell1 = 1 := by
  refine ⟨by simp [chi4_apply, e3v], by simp [chi4_apply, e3v], by norm_num [chi4_apply, ell1]⟩

/-- **The four mutations give `s_{λ₃}`** (`lem:blpl-sigmac`): a class `G ∈ π^*K_num(A_X)` is
unchanged by the flips of the first kind and projected along the line onto the new `𝒜₀` by those
of the second kind; after the flips first, second, first, second it is `s_{λ₃}G`. -/
theorem four_flips (G : Fin 4 → ℚ) (hG : G 0 = 0) :
    projAlong e3v (projAlong ell1 G) = refl3 G := by
  ext i; fin_cases i <;>
    simp [projAlong, refl3, chi4_apply, e3v, ell1, hG, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- **The other order** (`lem:blpl-sigmac`, the reverse loop): second, first, second, first, with
`𝒜₀` the right orthogonal of the line, gives `s_{λ₃}⁻¹ = s_{λ₃}` as well. -/
theorem reverse_flips (G : Fin 4 → ℚ) (hG : G 0 = 0) :
    let G1 := G - (chi4 e3v G / chi4 e3v e3v) • e3v
    G1 - (chi4 ell1 G1 / chi4 ell1 ell1) • ell1 = refl3 G ∧ refl3 (refl3 G) = G := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [refl3, chi4_apply, e3v, ell1, hG, Matrix.vecHead, Matrix.vecTail] <;> ring
  · ext i; fin_cases i <;> simp [refl3, chi4_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

end Mutations

/-! ### Theorem `thm:blpl-H3` -/

section H3

open Real

/-- The real vectors `p = Re 𝗎 = ½λ₁` and `q = Im 𝗎 = (√3/6)λ₁ + (√3/3)λ₂`. -/
noncomputable def pvec : Fin 3 → ℝ := ![1 / 2, 0, 0]
noncomputable def qvec : Fin 3 → ℝ := ![Real.sqrt 3 / 6, Real.sqrt 3 / 3, 0]

theorem mk_pq : mkv pvec pvec = 1 / 2 ∧ mkv qvec qvec = 1 / 2 ∧ mkv pvec qvec = 0 ∧
    mkv pvec xperp = 0 ∧ mkv qvec xperp = 0 ∧ mkv (xperp : Fin 3 → ℝ) xperp = -24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mkv, pvec, qvec, xperp, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    nlinarith [sqrt3_sq]

/-- `Re Ω/(k₋y₋²) = (rt² − 1)q + (s't/8)x_⊥`, `Im Ω/(k₋y₋²) = (1 + rt²)p`
(`Ω = ik₋y₋²𝗎 + (k_⊥/8)y₋y₊x_⊥ + ik₊y₊²𝗎̄`, `t = y₊/y₋`, `r = k₊/k₋`, `s' = k_⊥/k₋`). -/
noncomputable def reOm (r s t : ℝ) : Fin 3 → ℝ := (r * t ^ 2 - 1) • qvec + (s * t / 8) • xperp
noncomputable def imOm (r t : ℝ) : Fin 3 → ℝ := (1 + r * t ^ 2) • pvec

/-- **The analytic inputs of Theorem `thm:blpl-H3`(1)**, for the Schwarz ratio `t = y₊/y₋` with
limit `t₁ = t(σ_c^-)` and the normalised constants `r = k₊/k₋`, `s' = k_⊥/k₋`:

* Gauss's connection formula at `x = 1` (`t₁ = A₊/A₋`, `t₂ = B₊/B₋`) and Euler's reflection
  formula give `t₂ = (2 + √3)²t₁`, `t₁ > 0`;
* Lemma `lem:blpl-sigmac` (the monodromy `s_{λ₃}` at `σ_c`, from the four mutations
  `four_flips`) and Lemma `lem:blpl-h3sym` give `ϖ̃(λ₃) = (k₋/√3)y₋²g(t)` with
  `g(t) = rt² + √3s't − 1`, a multiple of `u₀u_{1/2}`; so the coefficients `(k₋/√3)A₋²g(t₁)`,
  `(k₋/√3)B₋²g(t₂)` of `u₀²`, `u_{1/2}²` vanish. -/
structure H3Input (r s t₁ t₂ : ℝ) : Prop where
  t₁_pos : 0 < t₁
  ratio : t₂ = (2 + Real.sqrt 3) ^ 2 * t₁
  g_one : r * t₁ ^ 2 + Real.sqrt 3 * s * t₁ - 1 = 0
  g_two : r * t₂ ^ 2 + Real.sqrt 3 * s * t₂ - 1 = 0

private theorem hq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
private theorem hq0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

namespace H3Input

variable {r s t₁ t₂ : ℝ} (h : H3Input r s t₁ t₂)
include h

theorem t₂_gt : t₁ < t₂ := by
  rw [h.ratio]
  have : 1 < (2 + Real.sqrt 3) ^ 2 := by nlinarith [hq0]
  nlinarith [h.t₁_pos]

theorem t₂_pos : 0 < t₂ := h.t₁_pos.trans h.t₂_gt

/-- `r(t₁ + t₂) + √3s' = 0` (Vieta for `g`). -/
theorem sum_eq : r * (t₁ + t₂) + Real.sqrt 3 * s = 0 := by
  have hne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr h.t₂_gt.ne
  have : (t₁ - t₂) * (r * (t₁ + t₂) + Real.sqrt 3 * s) = 0 := by
    linear_combination h.g_one - h.g_two
  exact (mul_eq_zero.mp this).resolve_left hne

/-- `r t₁t₂ = −1` (Vieta for `g`). -/
theorem prod_eq : r * (t₁ * t₂) = -1 := by
  linear_combination -h.g_one + t₁ * h.sum_eq

/-- **`r = −1/(t₁t₂)`** (`thm:blpl-H3`(1)). -/
theorem r_eq : r = -1 / (t₁ * t₂) := by
  have := mul_pos h.t₁_pos h.t₂_pos
  rw [eq_div_iff this.ne']; exact h.prod_eq

/-- **`√3 s' = (t₁ + t₂)/(t₁t₂)`** (`thm:blpl-H3`(1)). -/
theorem s_eq : Real.sqrt 3 * s = (t₁ + t₂) / (t₁ * t₂) := by
  have := mul_pos h.t₁_pos h.t₂_pos
  rw [eq_div_iff this.ne']
  linear_combination (t₁ * t₂) * h.sum_eq - (t₁ + t₂) * h.prod_eq

/-- `g(t) = rt² + √3s't − 1 = r(t − t₁)(t − t₂)`. -/
theorem g_factor (t : ℝ) : r * t ^ 2 + Real.sqrt 3 * s * t - 1 = r * (t - t₁) * (t - t₂) := by
  linear_combination t * h.sum_eq - h.prod_eq

/-- **Isotropy of the coefficients**: `3s'² + 16r = 0`, from `t₂/t₁ + t₁/t₂ = 14`. -/
theorem isotropy_coeff : 3 * s ^ 2 + 16 * r = 0 := by
  have hpos := mul_pos h.t₁_pos h.t₂_pos
  have hqs : Real.sqrt 3 * s * (t₁ * t₂) = t₁ + t₂ := by
    linear_combination (t₁ * t₂) * h.sum_eq - (t₁ + t₂) * h.prod_eq
  have e1 : 3 * s ^ 2 * (t₁ * t₂) ^ 2 = (t₁ + t₂) ^ 2 := by
    linear_combination (-(s ^ 2 * (t₁ * t₂) ^ 2)) * hq +
      (Real.sqrt 3 * s * (t₁ * t₂) + (t₁ + t₂)) * hqs
  have e2 : (t₁ + t₂) ^ 2 = 16 * (t₁ * t₂) := by
    rw [h.ratio]
    linear_combination t₁ ^ 2 * (Real.sqrt 3 ^ 2 + 8 * Real.sqrt 3 + 13) * hq
  have key : (3 * s ^ 2 + 16 * r) * (t₁ * t₂) ^ 2 = 0 := by
    linear_combination e1 + e2 + 16 * (t₁ * t₂) * h.prod_eq
  rcases mul_eq_zero.mp key with h0 | h0
  · exact h0
  · exact absurd h0 (pow_ne_zero 2 hpos.ne')

theorem r_neg : r < 0 := by
  rw [h.r_eq]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos h.t₁_pos h.t₂_pos)

/-- **The margin** (`thm:blpl-H3`(2)): `|r|t₁² = t₁/t₂ = (2 − √3)² < 1`. -/
theorem margin : |r| * t₁ ^ 2 = (2 - Real.sqrt 3) ^ 2 ∧ (2 - Real.sqrt 3) ^ 2 < 1 := by
  have h1 := h.t₁_pos
  have hq1 : 1 < Real.sqrt 3 := by nlinarith [hq, hq0]
  have hq2 : Real.sqrt 3 < 2 := by nlinarith [hq, hq0]
  refine ⟨?_, by nlinarith⟩
  rw [abs_of_neg h.r_neg]
  have hne : (2 + Real.sqrt 3) ^ 2 ≠ 0 := by positivity
  have e1 : (-r * t₁ ^ 2) * (2 + Real.sqrt 3) ^ 2 = 1 := by
    have := h.prod_eq
    rw [h.ratio] at this
    linear_combination -this
  have e2 : (2 - Real.sqrt 3) ^ 2 * (2 + Real.sqrt 3) ^ 2 = 1 := by
    linear_combination (Real.sqrt 3 ^ 2 - 5) * hq
  exact mul_right_cancel₀ hne (e1.trans e2.symm)

theorem one_add_pos {t : ℝ} (ht0 : 0 ≤ t) (ht : t < t₁) : 0 < 1 + r * t ^ 2 := by
  obtain ⟨hm, hlt⟩ := h.margin
  have hr := h.r_neg
  have : |r| * t ^ 2 < 1 := by
    calc |r| * t ^ 2 ≤ |r| * t₁ ^ 2 := by gcongr
      _ < 1 := by rw [hm]; exact hlt
  rw [abs_of_neg hr] at this
  linarith

/-- **`Ω_σ ∈ 𝒫₀⁺`** (`thm:blpl-H3`(2)): for `0 ≤ t < t₁` (this covers `0 < σ < σ_c`), `Re Ω ⊥ Im Ω`
and `(Re Ω)² = (Im Ω)² = (1 + rt²)²/2 > 0`, in units of `k₋y₋²`; in particular `(Ω, Ω) = 0`. -/
theorem positive {t : ℝ} (ht0 : 0 ≤ t) (ht : t < t₁) :
    mkv (reOm r s t) (imOm r t) = 0 ∧ mkv (imOm r t) (imOm r t) = (1 + r * t ^ 2) ^ 2 / 2 ∧
      mkv (reOm r s t) (reOm r s t) = (1 + r * t ^ 2) ^ 2 / 2 ∧
      0 < (1 + r * t ^ 2) ^ 2 / 2 := by
  have hi := h.isotropy_coeff
  have hp := h.one_add_pos ht0 ht
  refine ⟨?_, ?_, ?_, by positivity⟩ <;>
    simp [mkv, reOm, imOm, pvec, qvec, xperp, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ring
  · ring
  · linear_combination ((r * t ^ 2 - 1) ^ 2 / 6) * hq - (t ^ 2 / 8) * hi

/-- **`(Ω, λ₃)`** (`thm:blpl-H3`(1),(3)): `(Re Ω, λ₃) = r(t − t₁)(t − t₂)/√3` and
`(Im Ω, λ₃) = 0`; at `t = t₁` (`σ = σ_c`), `Ω` lies on the wall `λ₃^⊥`. -/
theorem pair_lam3 (t : ℝ) : mkv (reOm r s t) lam3v = r * (t - t₁) * (t - t₂) / Real.sqrt 3 ∧
    mkv (imOm r t) lam3v = 0 := by
  refine ⟨?_, by simp [mkv, imOm, pvec, lam3v, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]⟩
  rw [← h.g_factor, eq_div_iff hq0.ne']
  simp [mkv, reOm, qvec, xperp, lam3v, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linear_combination ((r * t ^ 2 - 1) / 3) * hq

theorem pair_lam3_ne {t : ℝ} (ht0 : 0 ≤ t) (ht : t < t₁) : mkv (reOm r s t) lam3v ≠ 0 := by
  rw [(h.pair_lam3 t).1]
  have h2 := h.t₂_gt
  have : r * (t - t₁) * (t - t₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h.r_neg.ne (by linarith)) (by linarith)
  exact div_ne_zero this hq0.ne'

/-- **No `(−2)`-class is orthogonal to `Ω_σ`** (`thm:blpl-H3`(3)): for `0 ≤ t < t₁` and
`δ = aλ₁ + bλ₂ + cλ₃` integral with `δ² = −2`, `(Re Ω, δ)` and `(Im Ω, δ)` do not both vanish. -/
theorem no_minus_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t < t₁) (a b c : ℤ)
    (hδ : mkv (![(a : ℝ), b, c]) ![(a : ℝ), b, c] = -2) :
    ¬ (mkv (reOm r s t) ![(a : ℝ), b, c] = 0 ∧ mkv (imOm r t) ![(a : ℝ), b, c] = 0) := by
  rintro ⟨hre, him⟩
  have hp := h.one_add_pos ht0 ht
  have hab : (b : ℝ) = 2 * a := by
    simp [mkv, imOm, pvec, GK, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at him
    rcases him with h0 | h0 <;> linarith
  have hb : b = 2 * a := by exact_mod_cast hab
  subst hb
  have hsq := minus_two_sq (a : ℝ) c
  push_cast at hδ
  rw [hδ] at hsq
  have hz : 2 * (a + c) * (3 * a - c) = -2 := by exact_mod_cast hsq.symm
  obtain ⟨ha, hc⟩ := minus_two_classes hz
  subst ha
  apply h.pair_lam3_ne ht0 ht
  have e : ∀ c' : ℝ, mkv (reOm r s t) ![0, 0, c'] = c' * mkv (reOm r s t) lam3v := by
    intro c'
    simp [mkv, lam3v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  push_cast at hre
  rw [e] at hre
  rcases hc with rfl | rfl
  · simpa using hre
  · simpa using hre

end H3Input

end H3

/-! ### Zeros of `Δ` near `0` and near `σ_c`, and the start of the loop -/

section Disc

open Complex Metric ComplexRootCert

/-- **The zero set of `Δ` near `0`**: `Δ(σ) = 0` and `|σ| ≤ 4·10⁻⁴` force `σ = 0`. In
particular the circle `|σ| = 10⁻⁴` of `lem:blpl-h3sym`(1) lies in `ℂ ∖ Σ`. -/
theorem Dpl_eq_zero_near_zero {z : ℂ} (hz : ‖z‖ ≤ 4 / 10 ^ 4) (h : Dpl z = 0) : z = 0 := by
  have hre : |z.re| ≤ 4 / 10 ^ 4 := (Complex.abs_re_le_norm z).trans hz
  rw [abs_le] at hre
  simp only [Dpl, mul_eq_zero] at h
  rcases h with ((((h | h) | h) | h) | h)
  · exact h
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · exfalso
    have hC : Ccub z = 27 + z * (48896 + z * (37289984 + z * 16777216)) := by unfold Ccub; ring
    have hb : ‖z * (48896 + z * (37289984 + z * 16777216))‖ < 27 := by
      have h1 : ‖37289984 + z * 16777216‖ ≤ 37289984 + 4 / 10 ^ 4 * 16777216 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; simp only [Complex.norm_ofNat]
        gcongr
      have h2 : ‖48896 + z * (37289984 + z * 16777216)‖ ≤
          48896 + 4 / 10 ^ 4 * (37289984 + 4 / 10 ^ 4 * 16777216) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; simp only [Complex.norm_ofNat]
        gcongr
      rw [norm_mul]
      calc ‖z‖ * ‖48896 + z * (37289984 + z * 16777216)‖
          ≤ 4 / 10 ^ 4 * (48896 + 4 / 10 ^ 4 * (37289984 + 4 / 10 ^ 4 * 16777216)) := by
            gcongr
        _ < 27 := by norm_num
    rw [hC] at h
    have : ‖(27 : ℂ)‖ = ‖-(z * (48896 + z * (37289984 + z * 16777216)))‖ := by
      rw [eq_neg_of_add_eq_zero_left h]
    rw [norm_neg, Complex.norm_ofNat] at this
    linarith

/-- **The zero set of `Δ` near `σ_c`** (`lem:blpl-sigmac`): `Δ(σ) = 0` and `|σ − 27/64| ≤ 10⁻³`
force `σ = σ_c = 27/64`. -/
theorem Dpl_eq_zero_near_sigmac {z : ℂ} (hz : ‖z - 27 / 64‖ ≤ 1 / 10 ^ 3) (h : Dpl z = 0) :
    z = 27 / 64 := by
  have hre : |(z - 27 / 64).re| ≤ 1 / 10 ^ 3 := (Complex.abs_re_le_norm _).trans hz
  rw [abs_le] at hre
  simp at hre
  simp only [Dpl, mul_eq_zero] at h
  rcases h with ((((h | h) | h) | h) | h)
  · exfalso; have := congrArg Complex.re h; simp at this; linarith
  · linear_combination h / 64
  · exfalso; have := congrArg Complex.re h; simp at this; linarith
  · exfalso; have := congrArg Complex.re h; simp at this; linarith
  · exfalso
    set w := z - 27 / 64 with hw
    have hC : Ccub z = 7917183 + w * (40470272 + w * (58523648 + w * 16777216)) := by
      rw [show z = w + 27 / 64 by rw [hw]; ring]; unfold Ccub; ring
    have hb : ‖w * (40470272 + w * (58523648 + w * 16777216))‖ < 7917183 := by
      have h1 : ‖58523648 + w * 16777216‖ ≤ 58523648 + 1 / 10 ^ 3 * 16777216 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; simp only [Complex.norm_ofNat]
        gcongr
      have h2 : ‖40470272 + w * (58523648 + w * 16777216)‖ ≤
          40470272 + 1 / 10 ^ 3 * (58523648 + 1 / 10 ^ 3 * 16777216) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; simp only [Complex.norm_ofNat]
        gcongr
      rw [norm_mul]
      calc ‖w‖ * ‖40470272 + w * (58523648 + w * 16777216)‖
          ≤ 1 / 10 ^ 3 * (40470272 + 1 / 10 ^ 3 * (58523648 + 1 / 10 ^ 3 * 16777216)) := by
            gcongr
        _ < 7917183 := by norm_num
    rw [hC] at h
    have : ‖(7917183 : ℂ)‖ = ‖-(w * (40470272 + w * (58523648 + w * 16777216)))‖ := by
      rw [eq_neg_of_add_eq_zero_left h]
    rw [norm_neg] at this
    rw [Complex.norm_ofNat] at this
    linarith

/-- The centre `−0.212309 + 0.356192 i` of the disc of `ξ₊` at `σ = 10⁻⁴`. -/
noncomputable def cXp : ℂ := ⟨-212309 / 10 ^ 6, 356192 / 10 ^ 6⟩

/-- **The root `ξ₊` at `σ = r₀ = 10⁻⁴`** (start of the loop of `lem:blpl-h3sym`(1)): `P₆(10⁻⁴, ·)`
has exactly one zero in the disc `|λ − c| < 10⁻⁵`, `c = −0.212309 + 0.356192 i`, it is simple, and
every point of the disc has `Re < 0 < Im`; so `arg ξ₊ > π/2` and
`Re(ξ₊e^{−5πi/6}) = −(√3/2)Re ξ₊ + ½Im ξ₊ > 0`. -/
theorem Xplus_root :
    ((∃! z, z ∈ ball cXp (1 / 10 ^ 5) ∧ P6 (1 / 10 ^ 4 : ℂ) z = 0) ∧
      ∀ z ∈ ball cXp (1 / 10 ^ 5), P6 (1 / 10 ^ 4 : ℂ) z = 0 →
        deriv (fun z ↦ P6 (1 / 10 ^ 4 : ℂ) z) z ≠ 0) ∧
      ∀ z ∈ ball cXp (1 / 10 ^ 5), z.re < 0 ∧ 0 < z.im := by
  refine ⟨(unique_simple_root (p := fun z ↦ P6 (1 / 10 ^ 4 : ℂ) z) (by unfold P6; fun_prop)
    (c := cXp) (R := 1 / 10 ^ 5) (by norm_num) 6 (by norm_num)
    (fun j ↦ [P6 (1 / 10 ^ 4 : ℂ) cXp, dP6 (1 / 10 ^ 4 : ℂ) cXp,
      15 * cXp ^ 4 + 30 * cXp ^ 3 + 6 * (3 - 48 / 10 ^ 4) * cXp ^ 2 + 3 * (1 - 960 / 10 ^ 4) * cXp
        + (768 / 10 ^ 8 - 2424 / 10 ^ 4),
      20 * cXp ^ 3 + 30 * cXp ^ 2 + 4 * (3 - 48 / 10 ^ 4) * cXp + (1 - 960 / 10 ^ 4),
      15 * cXp ^ 2 + 15 * cXp + (3 - 48 / 10 ^ 4), 6 * cXp + 3, 1].getD j 0)
    (fun w ↦ by simp [Finset.sum_range_succ, P6, dP6]; ring) ?_).1, ?_⟩
  · rw [show (Finset.range (6 + 1)).erase 1 = {0, 2, 3, 4, 5, 6} by decide]
    simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ) by decide),
      Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ) by decide),
      Finset.sum_insert (show (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ) by decide),
      Finset.sum_insert (show (4 : ℕ) ∉ ({5, 6} : Finset ℕ) by decide),
      Finset.sum_insert (show (5 : ℕ) ∉ ({6} : Finset ℕ) by decide), Finset.sum_singleton,
      List.getD_cons_zero, List.getD_cons_succ]
    have hσ : (1 / 10 ^ 4 : ℂ) = ((1 / 10 ^ 4 : ℝ) : ℂ) := by push_cast; ring
    have b0 : ‖P6 (1 / 10 ^ 4 : ℂ) cXp‖ ≤ 2 / 10 ^ 7 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        rw [hσ]; simp [P6, cXp, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
    have b1 : 24 / 100 ≤ ‖dP6 (1 / 10 ^ 4 : ℂ) cXp‖ := le_trans (by
        rw [hσ]; simp [dP6, cXp, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
      (Complex.abs_im_le_norm _)
    have b2 : ‖15 * cXp ^ 4 + 30 * cXp ^ 3 + 6 * (3 - 48 / 10 ^ 4) * cXp ^ 2 +
        3 * (1 - 960 / 10 ^ 4) * cXp + (768 / 10 ^ 8 - 2424 / 10 ^ 4)‖ ≤ 2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp [cXp, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
    have b3 : ‖20 * cXp ^ 3 + 30 * cXp ^ 2 + 4 * (3 - 48 / 10 ^ 4) * cXp + (1 - 960 / 10 ^ 4)‖
        ≤ 3 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp [cXp, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
    have b4 : ‖15 * cXp ^ 2 + 15 * cXp + (3 - 48 / 10 ^ 4)‖ ≤ 5 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp [cXp, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
    have b5 : ‖6 * cXp + 3‖ ≤ 4 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp [cXp]; norm_num [abs_of_neg, abs_of_pos])
    have b6 : ‖(1 : ℂ)‖ = 1 := norm_one
    rw [b6]
    norm_num at b0 b1 b2 b3 b4 b5 ⊢
    nlinarith [norm_nonneg (P6 (1 / 10 ^ 4 : ℂ) cXp)]
  · intro z hz
    have h := mem_ball.mp hz
    rw [dist_eq_norm] at h
    have h1 := (Complex.abs_re_le_norm (z - cXp)).trans h.le
    have h2 := (Complex.abs_im_le_norm (z - cXp)).trans h.le
    rw [abs_le] at h1 h2
    simp [cXp] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Disc

end K3Atoms.BlowupPlane
