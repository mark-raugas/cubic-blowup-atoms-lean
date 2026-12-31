/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The point blow-up of a cubic fourfold: the spectrum of `c₁⋆`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `X̃ = Bl_p X → X` of a cubic fourfold, a case left open in arXiv:2608.12191: the
exact polynomial statements of Lemma `lem:blp-spectrum` and of the mirror-map normalisation of
`lem:blp-mirror`.

With `q = 1` and the mirror coordinate `s`, the ambient quantum ring of `X̃` is
`L · R_s ≅ R_s/Ann(L)`, an ideal of the Batyrev ring `R_s = ℚ(s)[x, E]/(x⁵ − EL, (x + E)E − sL²)`,
`L = 3x + 2E`, and `c₁⋆ = 3x⋆`. On the points of `Spec R_s` with `x ≠ 0`, `E = wx` with
`(1 − 4s)w² + (1 − 12s)w − 9s = 0` and `(3x)³ = 27w(3 + 2w)`; eliminating `w` gives the spectrum
polynomial `P_s(U) = (1 − 4s)²U² + 27(1 − 36s)U − 19683s` of the nonzero eigenvalues `λ` (`U = λ³`).

## Main definitions

* `quadW`, `PU`, `cubS`: the polynomials `(1 − 4s)w² + (1 − 12s)w − 9s`, `P_s(U)`, and
  `21168s³ − 20952s² + 1899s − 8`;
* `quadPoly`, `gPoly`, `PPoly`: the same as elements of `R[X]` (for `Polynomial.resultant` and
  `Polynomial.discr`);
* `IsSpec s u r`: `u, r > 0` with `P_s(u³) = P_s(−r³) = 0`, i.e. `ξ_k = uζ^k`, `η_k = −rζ^k` are
  the nonzero eigenvalues; `ρ = u/r`;
* `cbs`: the coefficients `C(2d, d)` of the mirror normalisation `F(s)`.

## Main results

* `resultant_quad` (the resultant of two quadratics), `resultant_quad_g`
  (`Res_w(quad, U − 27w(3 + 2w)) = P_s(U)`), `elim_identity`, `PU_of_quadW`;
* `discr_PPoly`, `discrim_PU` (`disc_U P_s = 729(1 + 12s)³`);
* `resultant_rho_one` (`Res_U(P_s(U), P_s(−U)) = −57395628 s(4s − 1)²(36s − 1)²`),
  `PPoly_comp_neg`;
* `resultant_rho_two` (`Res_U(P_s(U), P_s(−8U)) = 3¹⁹ s(4s − 1)²(21168s³ − ⋯ − 8)`),
  `PPoly_comp_neg_eight`;
* `exists_spec`, `spec_unique`, `PU_eq_zero_iff` (for `0 < s < 1/4`, `P_s` has exactly one
  positive and one negative root), `vieta_sum`, `vieta_prod`;
* thresholds: `lt_iff_lt_inv36` (`ρ < 1 ⟺ s < 1/36`), `eq_iff_eq_inv36` (`ρ = 1 ⟺ s = 1/36`),
  `gt_iff_gt_inv36`, `half_or_two_iff` (`ρ ∈ {1/2, 2} ⟺ 21168s³ − 20952s² + 1899s − 8 = 0`),
  `cubS_roots` (exactly two roots in `(0, 1/4)`, in `(0.0044281, 0.0044282)` and
  `(0.0959599, 0.0959600)`), `PU_quarter`, `u_cube_gt` and `tendsto_bound` (the positive root
  escapes to `+∞` as `s → 1/4⁻`);
* in place of the characteristic polynomial: `batyrev_annihilator`
  (`L · (3x)² P_s((3x)³) = 0` in every ring with the Batyrev relations, so the eigenvalues of
  `c₁⋆` on `L · R_s` are roots of `λ² P_s(λ³)`), `batyrev_points`;
* `cbs_sq_mul` (`(1 − 4X) F(X)² = 1` for `F = Σ C(2d, d) X^d` in `ℚ⟦X⟧`), `cbs_conv`
  (`Σ_k C(2k, k) C(2n − 2k, n − k) = 4ⁿ`).

## Implementation notes

The characteristic polynomial of the explicit `8 × 8` matrix of `3x` on `L · R_s` over `ℚ(s)`
and the Jordan structure of its zero block (ranks `7`, `6`) are not formalized; the annihilator
identity is the polynomial half of that statement (it bounds the spectrum, not the
multiplicities).

## References

* arXiv:2608.12191v4, §`subsec:selection`, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupPoint

section Poly

open Polynomial

variable {R : Type*} [CommRing R]

/-- `(1 − 4s)w² + (1 − 12s)w − 9s`, from `(x + E)E = sL²` with `E = wx`. -/
def quadW (s w : R) : R := (1 - 4 * s) * w ^ 2 + (1 - 12 * s) * w - 9 * s

/-- The spectrum polynomial `P_s(U) = (1 − 4s)²U² + 27(1 − 36s)U − 19683s`. -/
def PU (s U : R) : R := (1 - 4 * s) ^ 2 * U ^ 2 + 27 * (1 - 36 * s) * U - 19683 * s

/-- `21168s³ − 20952s² + 1899s − 8`, the locus `ρ ∈ {1/2, 2}`. -/
def cubS (s : R) : R := 21168 * s ^ 3 - 20952 * s ^ 2 + 1899 * s - 8

/-- `quadW` as a polynomial in `w`. -/
noncomputable def quadPoly (s : R) : R[X] := C (1 - 4 * s) * X ^ 2 + C (1 - 12 * s) * X + C (-9 * s)
/-- `U − 27w(3 + 2w)` as a polynomial in `w`. -/
noncomputable def gPoly (U : R) : R[X] := C (-54) * X ^ 2 + C (-81) * X + C U
/-- `P_s` as a polynomial in `U`. -/
noncomputable def PPoly (s : R) : R[X] :=
  C ((1 - 4 * s) ^ 2) * X ^ 2 + C (27 * (1 - 36 * s)) * X + C (-19683 * s)

/-- **The resultant of two quadratics** (Sylvester determinant, `Polynomial.resultant` with
`m = n = 2`): `(ac' − a'c)² − (ab' − a'b)(bc' − b'c)`. -/
theorem resultant_quad (a b c a' b' c' : R) :
    resultant (C a * X ^ 2 + C b * X + C c) (C a' * X ^ 2 + C b' * X + C c') 2 2 =
      (a * c' - a' * c) ^ 2 - (a * b' - a' * b) * (b * c' - b' * c) := by
  have : sylvester (C a * X ^ 2 + C b * X + C c) (C a' * X ^ 2 + C b' * X + C c') 2 2 =
      !![c', 0, c, 0; b', c', b, c; a', b', a, b; 0, a', 0, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sylvester, Fin.addCases, coeff_X, coeff_C]
  rw [resultant, this, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

/-- **`Res_w(quad, U − 27w(3 + 2w)) = P_s(U)`**. -/
theorem resultant_quad_g (s U : R) : resultant (quadPoly s) (gPoly U) 2 2 = PU s U := by
  rw [quadPoly, gPoly, resultant_quad, PU]; ring

/-- **The elimination identity behind the resultant:**
`A · quad + B · (U − 27w(3 + 2w)) = P_s(U)` with `A, B` linear in `w`. -/
theorem elim_identity (s w U : R) :
    (-216 * U * s + 54 * U + 2187 + (17496 * s + 1458) * w) * quadW s w +
      (16 * U * s ^ 2 - 8 * U * s + U - 1944 * s ^ 2 - 486 * s + 27 +
        (-1296 * s ^ 2 + 216 * s + 27) * w) * (U - 27 * w * (3 + 2 * w)) = PU s U := by
  simp only [quadW, PU]; ring

theorem PU_of_quadW {s w : R} (h : quadW s w = 0) : PU s (27 * w * (3 + 2 * w)) = 0 := by
  rw [← elim_identity s w, h]; ring

/-- **`disc_U P_s = 729(1 + 12s)³`**, as `discrim`, and as `Polynomial.discr` when
`(1 − 4s)² ≠ 0` (`discr_PPoly`). -/
theorem discrim_PU (s : R) :
    discrim ((1 - 4 * s) ^ 2) (27 * (1 - 36 * s)) (-19683 * s) = 729 * (1 + 12 * s) ^ 3 := by
  simp only [discrim]; ring

theorem discr_quadratic {a b c : R} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).discr = b ^ 2 - 4 * a * c := by
  rw [discr_of_degree_eq_two (degree_quadratic ha)]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

theorem discr_PPoly (s : R) (hs : (1 - 4 * s) ^ 2 ≠ 0) :
    (PPoly s).discr = 729 * (1 + 12 * s) ^ 3 := by
  rw [PPoly, discr_quadratic hs, ← discrim_PU, discrim]

/-- `P_s(−U)`, `P_s(−8U)`. -/
theorem PPoly_comp_neg (s : R) : (PPoly s).comp (-X) =
    C ((1 - 4 * s) ^ 2) * X ^ 2 + C (-(27 * (1 - 36 * s))) * X + C (-19683 * s) := by
  simp [PPoly]

theorem PPoly_comp_neg_eight (s : R) : (PPoly s).comp (C (-8) * X) =
    C (64 * (1 - 4 * s) ^ 2) * X ^ 2 + C (-8 * (27 * (1 - 36 * s))) * X + C (-19683 * s) := by
  simp only [PPoly, add_comp, mul_comp, C_comp, X_pow_comp, X_comp]
  simp only [map_mul, map_neg, map_pow, map_sub, map_one, map_ofNat]
  ring

/-- **`Res_U(P_s(U), P_s(−U)) = −57395628 s(4s − 1)²(36s − 1)²`** (`ρ = 1`). -/
theorem resultant_rho_one (s : R) :
    resultant (PPoly s) ((PPoly s).comp (-X)) 2 2 =
      -57395628 * s * (4 * s - 1) ^ 2 * (36 * s - 1) ^ 2 := by
  rw [PPoly_comp_neg, PPoly, resultant_quad]; ring

/-- **`Res_U(P_s(U), P_s(−8U)) = 3¹⁹ s(4s − 1)²(21168s³ − 20952s² + 1899s − 8)`** (`ρ ∈ {1/2, 2}`). -/
theorem resultant_rho_two (s : R) :
    resultant (PPoly s) ((PPoly s).comp (C (-8) * X)) 2 2 =
      3 ^ 19 * s * (4 * s - 1) ^ 2 * cubS s := by
  rw [PPoly_comp_neg_eight, PPoly, resultant_quad, cubS]; ring

end Poly

/-! ### The Batyrev ring -/

/-- **`c₁⋆` on `L · R_s` is annihilated by `λ² P_s(λ³)`:** in any commutative ring with the
Batyrev relations `x⁵ = EL`, `(x + E)E = sL²` (`q = 1`, `L = 3x + 2E`),
`L · (3x)² · P_s((3x)³) = 0`.

This is the polynomial half of `lem:blp-spectrum`(2); the characteristic polynomial and the
Jordan block are not formalized. -/
theorem batyrev_annihilator {R : Type*} [CommRing R] (s x E : R)
    (h1 : x ^ 5 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * (3 * x) ^ 2 * PU s ((3 * x) ^ 3) = 0 := by
  simp only [PU]
  linear_combination (9 * 729 * (32 * E * s ^ 2 * x ^ 3 - 16 * E * s * x ^ 3 - 12 * E * s +
      2 * E * x ^ 3 + 3 * E + 48 * s ^ 2 * x ^ 4 - 24 * s * x ^ 4 - 36 * s * x + 3 * x ^ 4 +
      3 * x)) * h1 +
    (9 * 729 * (-16 * E * s * x ^ 3 + 4 * E * x ^ 3 + 6 * E + 8 * x ^ 4 + 9 * x)) * h2

/-- **The points of `Spec R_s`:** over a field of characteristic `0`, a solution `(x, E)` of the
Batyrev relations is `(0, 0)`, or has `x ≠ 0`, `w = E/x` a root of `quadW`, and
`P_s((3x)³) = 0`. -/
theorem batyrev_points {K : Type*} [Field K] [CharZero K] (s x E : K)
    (h1 : x ^ 5 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (x = 0 ∧ E = 0) ∨ (x ≠ 0 ∧ quadW s (E / x) = 0 ∧ PU s ((3 * x) ^ 3) = 0) := by
  by_cases hx : x = 0
  · left
    subst hx
    refine ⟨rfl, ?_⟩
    have : 2 * E ^ 2 = 0 := by linear_combination -h1
    simpa using this
  · right
    set w := E / x with hw
    have hE : E = w * x := by rw [hw]; field_simp
    have hq : quadW s w = 0 := by
      have : x ^ 2 * quadW s w = 0 := by
        rw [hE] at h2; simp only [quadW]; linear_combination h2
      simpa [hx] using this
    have hc : (3 * x) ^ 3 = 27 * w * (3 + 2 * w) := by
      have : x ^ 2 * (x ^ 3 - w * (3 + 2 * w)) = 0 := by
        rw [hE] at h1; linear_combination h1
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx)
      linear_combination 27 * this
    exact ⟨hx, hq, hc ▸ PU_of_quadW hq⟩

/-! ### The roots of `P_s` and the thresholds -/

/-- `u, r > 0` with `P_s(u³) = P_s(−r³) = 0`: the nonzero eigenvalues of `c₁⋆` are
`ξ_k = uζ^k` (`u = u₊`) and `η_k = −rζ^k` (`r = r_S`), and `ρ = u/r`. -/
structure IsSpec (s u r : ℝ) : Prop where
  u_pos : 0 < u
  r_pos : 0 < r
  hu : PU s (u ^ 3) = 0
  hr : PU s (-r ^ 3) = 0

theorem lead_pos {s : ℝ} (h1 : s < 1 / 4) : 0 < (1 - 4 * s) ^ 2 := by
  have : 0 < 1 - 4 * s := by linarith
  positivity

/-- **Vieta:** `u³ − r³ = −27(1 − 36s)/(1 − 4s)²` and `u³ r³ = 19683 s/(1 − 4s)²`. -/
theorem vieta_sum {s u r : ℝ} (h : IsSpec s u r) :
    (1 - 4 * s) ^ 2 * (u ^ 3 - r ^ 3) = -(27 * (1 - 36 * s)) := by
  have hne : u ^ 3 - -r ^ 3 ≠ 0 := by
    have := pow_pos h.u_pos 3; have := pow_pos h.r_pos 3; intro h'; linarith
  have : (u ^ 3 - -r ^ 3) * ((1 - 4 * s) ^ 2 * (u ^ 3 + -r ^ 3) + 27 * (1 - 36 * s)) = 0 := by
    have hu := h.hu; have hr := h.hr; simp only [PU] at hu hr; linear_combination hu - hr
  have := (mul_eq_zero.mp this).resolve_left hne
  linear_combination this

theorem vieta_prod {s u r : ℝ} (h : IsSpec s u r) :
    (1 - 4 * s) ^ 2 * (u ^ 3 * r ^ 3) = 19683 * s := by
  have hs := vieta_sum h
  have := h.hu
  simp only [PU] at this
  linear_combination this - u ^ 3 * hs

/-- **`P_s` has a positive and a negative root for `0 < s < 1/4`**, with cube roots
`u, r > 0`. -/
theorem exists_spec {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : ∃ u r, IsSpec s u r := by
  set a := (1 - 4 * s) ^ 2
  set b := 27 * (1 - 36 * s)
  set c := -19683 * s
  have ha : 0 < a := lead_pos h1
  have hc : c < 0 := by simp only [c]; linarith
  set D := b ^ 2 - 4 * a * c
  have hD : b ^ 2 < D := by simp only [D]; nlinarith
  have hsD : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (by nlinarith [sq_nonneg b])
  set Up := (-b + Real.sqrt D) / (2 * a)
  set Um := (-b - Real.sqrt D) / (2 * a)
  have hUp : 0 < Up := by
    apply div_pos _ (by linarith); linarith [le_abs_self b]
  have hUm : Um < 0 := by
    apply div_neg_of_neg_of_pos _ (by linarith); linarith [neg_le_abs b]
  have root : ∀ U, a * U ^ 2 + b * U + c = 0 ↔ U = Up ∨ U = Um := by
    intro U
    have := quadratic_eq_zero_iff (ne_of_gt ha) (s := Real.sqrt D) (by rw [discrim, hsq]) U
    rw [← this]; constructor <;> intro h <;> linear_combination h
  refine ⟨Up ^ ((3 : ℕ)⁻¹ : ℝ), (-Um) ^ ((3 : ℕ)⁻¹ : ℝ), ⟨Real.rpow_pos_of_pos hUp _,
    Real.rpow_pos_of_pos (by linarith) _, ?_, ?_⟩⟩
  · rw [Real.rpow_inv_natCast_pow hUp.le (by norm_num)]
    have := (root Up).mpr (Or.inl rfl)
    simp only [PU]; linear_combination this
  · rw [Real.rpow_inv_natCast_pow (by linarith) (by norm_num), neg_neg]
    have := (root Um).mpr (Or.inr rfl)
    simp only [PU]; linear_combination this

/-- **The roots are unique:** for `0 < s < 1/4`, `IsSpec s` determines `u` and `r`, and every
root of `P_s` is `u³` or `−r³`. -/
theorem PU_eq_zero_iff {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) (U : ℝ) :
    PU s U = 0 ↔ U = u ^ 3 ∨ U = -r ^ 3 := by
  have ha := lead_pos h1
  have hs := vieta_sum h
  have hp := vieta_prod h
  have key : PU s U = (1 - 4 * s) ^ 2 * ((U - u ^ 3) * (U - -r ^ 3)) := by
    simp only [PU]; linear_combination U * hs + hp
  rw [key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [ne_of_gt ha]

theorem spec_unique {s u r u' r' : ℝ} (h : IsSpec s u r) (h' : IsSpec s u' r') (h1 : s < 1 / 4) :
    u = u' ∧ r = r' := by
  have e1 := (PU_eq_zero_iff h h1 (u' ^ 3)).mp h'.hu
  have e2 := (PU_eq_zero_iff h h1 (-r' ^ 3)).mp h'.hr
  have hu3 := pow_pos h'.u_pos 3; have hr3 := pow_pos h.r_pos 3
  have hu3' := pow_pos h.u_pos 3; have hr3' := pow_pos h'.r_pos 3
  rcases e1 with e1 | e1
  · rcases e2 with e2 | e2
    · exfalso; linarith
    · refine ⟨((pow_left_inj₀ h'.u_pos.le h.u_pos.le (by norm_num)).mp e1).symm,
        ((pow_left_inj₀ h'.r_pos.le h.r_pos.le (by norm_num : (3 : ℕ) ≠ 0)).mp (by linarith)).symm⟩
  · exfalso; linarith

/-- **`ρ < 1 ⟺ s < 1/36`, `ρ = 1 ⟺ s = 1/36`, `ρ > 1 ⟺ s > 1/36`** (`ρ = u/r`): the threshold
of `lem:blp-spectrum`(4) and of the regimes `A`, `B`. -/
theorem lt_iff_lt_inv36 {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    u < r ↔ s < 1 / 36 := by
  have ha := lead_pos h1
  have hs := vieta_sum h
  rw [← pow_lt_pow_iff_left₀ h.u_pos.le h.r_pos.le (by norm_num : (3 : ℕ) ≠ 0)]
  constructor
  · intro hlt; nlinarith
  · intro hlt; nlinarith

theorem eq_iff_eq_inv36 {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    u = r ↔ s = 1 / 36 := by
  have ha := lead_pos h1
  have hs := vieta_sum h
  constructor
  · rintro rfl; linarith
  · intro hs'
    subst hs'
    have : u ^ 3 = r ^ 3 := by nlinarith
    exact (pow_left_inj₀ h.u_pos.le h.r_pos.le (by norm_num)).mp this

theorem gt_iff_gt_inv36 {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    r < u ↔ 1 / 36 < s := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, lt_iff_lt_inv36 h h1, ne_comm,
    Ne, eq_iff_eq_inv36 h h1, ne_comm, Ne]

/-- **`ρ ∈ {1/2, 2} ⟺ 21168s³ − 20952s² + 1899s − 8 = 0`.** -/
theorem half_or_two_iff {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    (u = 2 * r ∨ r = 2 * u) ↔ cubS s = 0 := by
  have ha := lead_pos h1
  have hs := vieta_sum h
  have hp := vieta_prod h
  have key : (1 - 4 * s) ^ 2 * ((1 - 4 * s) ^ 2 * ((u ^ 3 - 8 * r ^ 3) * (r ^ 3 - 8 * u ^ 3))) =
      729 * cubS s := by
    simp only [cubS]
    linear_combination 49 * (1 - 4 * s) ^ 2 * hp -
      8 * ((1 - 4 * s) ^ 2 * (u ^ 3 - r ^ 3) - 27 * (1 - 36 * s)) * hs
  have hpos : (1 - 4 * s) ^ 2 * (1 - 4 * s) ^ 2 ≠ 0 := by positivity
  have hiff : cubS s = 0 ↔ (u ^ 3 - 8 * r ^ 3) * (r ^ 3 - 8 * u ^ 3) = 0 := by
    constructor
    · intro hc; rw [hc, mul_zero, ← mul_assoc] at key
      exact (mul_eq_zero.mp key).resolve_left hpos
    · intro hz; rw [hz] at key; linarith
  rw [hiff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have e1 : u = 2 * r ↔ u ^ 3 = 8 * r ^ 3 := by
    rw [show (8 : ℝ) * r ^ 3 = (2 * r) ^ 3 by ring]
    exact (pow_left_inj₀ h.u_pos.le (by linarith [h.r_pos]) (by norm_num)).symm
  have e2 : r = 2 * u ↔ r ^ 3 = 8 * u ^ 3 := by
    rw [show (8 : ℝ) * u ^ 3 = (2 * u) ^ 3 by ring]
    exact (pow_left_inj₀ h.r_pos.le (by linarith [h.u_pos]) (by norm_num)).symm
  rw [e1, e2]

/-- **The roots of `21168s³ − 20952s² + 1899s − 8` in `(0, 1/4)`:** exactly two, one in
`(0.0044281, 0.0044282)` and one in `(0.0959599, 0.0959600)` (the third lies in
`(0.88, 0.9)`). -/
theorem cubS_roots : ∃ s₁ s₂ : ℝ, (44281 / 10 ^ 7 < s₁ ∧ s₁ < 44282 / 10 ^ 7) ∧
    (959599 / 10 ^ 7 < s₂ ∧ s₂ < 959600 / 10 ^ 7) ∧ cubS s₁ = 0 ∧ cubS s₂ = 0 ∧
    ∀ s, 0 < s → s < 1 / 4 → cubS s = 0 → s = s₁ ∨ s = s₂ := by
  have hcont : Continuous (fun s : ℝ ↦ cubS s) := by unfold cubS; fun_prop
  have ivt_up : ∀ a b : ℝ, a < b → cubS a < 0 → 0 < cubS b → ∃ s ∈ Set.Ioo a b, cubS s = 0 := by
    intro a b hab ha hb
    have := intermediate_value_Ioo hab.le hcont.continuousOn
    exact this ⟨ha, hb⟩
  have ivt_down : ∀ a b : ℝ, a < b → 0 < cubS a → cubS b < 0 → ∃ s ∈ Set.Ioo a b, cubS s = 0 := by
    intro a b hab ha hb
    have := intermediate_value_Ioo' hab.le hcont.continuousOn
    exact this ⟨hb, ha⟩
  obtain ⟨s₁, ⟨l1, r1⟩, e1⟩ := ivt_up (44281 / 10 ^ 7) (44282 / 10 ^ 7) (by norm_num)
    (by norm_num [cubS]) (by norm_num [cubS])
  obtain ⟨s₂, ⟨l2, r2⟩, e2⟩ := ivt_down (959599 / 10 ^ 7) (959600 / 10 ^ 7) (by norm_num)
    (by norm_num [cubS]) (by norm_num [cubS])
  refine ⟨s₁, s₂, ⟨l1, r1⟩, ⟨l2, r2⟩, e1, e2, fun s hs0 hs1 hs ↦ ?_⟩
  by_contra hne
  obtain ⟨n1, n2⟩ := not_or.mp hne
  -- divided differences: a third root sums with `s₁, s₂` to `20952/21168`
  have q1 : 21168 * (s ^ 2 + s * s₁ + s₁ ^ 2) - 20952 * (s + s₁) + 1899 = 0 := by
    have : (s - s₁) * (21168 * (s ^ 2 + s * s₁ + s₁ ^ 2) - 20952 * (s + s₁) + 1899) = 0 := by
      simp only [cubS] at hs e1; linear_combination hs - e1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr n1)
  have q2 : 21168 * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2) - 20952 * (s₂ + s₁) + 1899 = 0 := by
    have : (s₂ - s₁) * (21168 * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2) - 20952 * (s₂ + s₁) + 1899) = 0 := by
      simp only [cubS] at e2 e1; linear_combination e2 - e1
    exact (mul_eq_zero.mp this).resolve_left (by intro h; linarith)
  have q3 : 21168 * (s + s₂ + s₁) - 20952 = 0 := by
    have : (s - s₂) * (21168 * (s + s₂ + s₁) - 20952) = 0 := by linear_combination q1 - q2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr n2)
  linarith

/-- **`s = 1/4`:** the leading coefficient of `P_s` vanishes, and `P_{1/4}(U) = −216U − 19683/4`. -/
theorem PU_quarter (U : ℝ) : PU (1 / 4) U = -216 * U - 19683 / 4 := by
  simp only [PU]; ring

/-- **The positive root escapes as `s → 1/4⁻`:** `u³ > 27(36s − 1)/(1 − 4s)²`. -/
theorem u_cube_gt {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    27 * (36 * s - 1) / (1 - 4 * s) ^ 2 < u ^ 3 := by
  have ha := lead_pos h1
  have hs := vieta_sum h
  have hr := pow_pos h.r_pos 3
  rw [div_lt_iff₀ ha]; nlinarith

theorem tendsto_bound :
    Filter.Tendsto (fun s : ℝ ↦ 27 * (36 * s - 1) / (1 - 4 * s) ^ 2) (nhdsWithin (1 / 4) (Set.Iio (1 / 4)))
      Filter.atTop := by
  have hnum : Filter.Tendsto (fun s : ℝ ↦ 27 * (36 * s - 1)) (nhdsWithin (1 / 4) (Set.Iio (1 / 4)))
      (nhds 216) := by
    have : Filter.Tendsto (fun s : ℝ ↦ 27 * (36 * s - 1)) (nhds (1 / 4)) (nhds 216) := by
      have := (by fun_prop : Continuous fun s : ℝ ↦ 27 * (36 * s - 1)).tendsto (1 / 4 : ℝ)
      convert this using 2; norm_num
    exact this.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun s : ℝ ↦ (1 - 4 * s) ^ 2) (nhdsWithin (1 / 4) (Set.Iio (1 / 4)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun s : ℝ ↦ (1 - 4 * s) ^ 2) (nhds (1 / 4)) (nhds 0) := by
        have := (by fun_prop : Continuous fun s : ℝ ↦ (1 - 4 * s) ^ 2).tendsto (1 / 4 : ℝ)
        convert this using 2; norm_num
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : 0 < 1 - 4 * s := by simp only [Set.mem_Iio] at hs; linarith
      exact pow_pos this 2
  simp_rw [div_eq_mul_inv]
  exact Filter.Tendsto.pos_mul_atTop (by norm_num) hnum (tendsto_inv_nhdsGT_zero.comp hden)

/-! ### The mirror normalisation `F(s) = Σ C(2d, d) s^d = (1 − 4s)^{−1/2}` -/

/-- `F = Σ C(2d, d) X^d ∈ ℚ⟦X⟧`. -/
noncomputable def cbs : PowerSeries ℚ := PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)

open PowerSeries in
/-- **`(1 − 4X) F² = 1`**, i.e. `F = (1 − 4X)^{−1/2}` (the normalisation `F(s)` of the
`I`-function in `lem:blp-mirror`). -/
theorem cbs_sq_mul : (1 - C 4 * X) * cbs ^ 2 = 1 := by
  -- `(1 − 4X) F' = 2F`, from `(n + 1) C(2n + 2, n + 1) = 2(2n + 1) C(2n, n)`
  have hD : (1 - C 4 * X) * d⁄dX cbs = 2 * cbs := by
    ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, ← map_ofNat (C (R := ℚ)) 2,
      coeff_C_mul]
    rcases n with _ | n
    · simp [cbs, coeff_derivative, Nat.centralBinom, Nat.choose]
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
      simp only [cbs, coeff_mk]
      have := Nat.succ_mul_centralBinom_succ (n + 1)
      have h2 := Nat.succ_mul_centralBinom_succ n
      have e : ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1 + 1).centralBinom : ℚ) =
          2 * (2 * (n + 1 : ℕ) + 1) * ((n + 1).centralBinom : ℚ) := by exact_mod_cast this
      have e2 : ((n + 1 : ℕ) : ℚ) * ((n + 1).centralBinom : ℚ) =
          2 * (2 * (n : ℕ) + 1) * (n.centralBinom : ℚ) := by exact_mod_cast h2
      push_cast at e e2 ⊢
      linear_combination e
  apply derivative.ext
  · rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      derivative_C_mul_X, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    simp only [map_ofNat] at hD ⊢
    linear_combination (2 * cbs) * hD
  · simp [cbs]

/-- **`Σ_{k ≤ n} C(2k, k) C(2n − 2k, n − k) = 4ⁿ`** (the coefficients of `F² = (1 − 4X)^{−1}`). -/
theorem cbs_conv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k.centralBinom : ℚ) * (n - k).centralBinom = 4 ^ n := by
  have hinv : cbs ^ 2 = PowerSeries.mk fun n ↦ (4 : ℚ) ^ n := by
    have h := cbs_sq_mul
    have hu : (PowerSeries.mk fun n ↦ (4 : ℚ) ^ n) * (1 - PowerSeries.C 4 * PowerSeries.X) = 1 := by
      ext m
      rw [mul_sub, mul_one, map_sub, mul_comm (PowerSeries.C _), ← mul_assoc,
        PowerSeries.coeff_mul_C]
      rcases m with _ | m
      · simp
      · rw [PowerSeries.coeff_succ_mul_X]; simp [pow_succ]
    calc cbs ^ 2 = (PowerSeries.mk fun n ↦ (4 : ℚ) ^ n) * ((1 - PowerSeries.C 4 * PowerSeries.X) *
          cbs ^ 2) := by rw [← mul_assoc, hu, one_mul]
      _ = _ := by rw [h, mul_one]
  have := congrArg (PowerSeries.coeff n) hinv
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa [cbs] using this

end K3Atoms.BlowupPoint
