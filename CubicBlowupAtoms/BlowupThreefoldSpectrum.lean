/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointSpectrum

/-!
# The point blow-up of a cubic threefold: the spectrum of `c₁⋆`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold `Y`: the exact polynomial statements
of Lemma `lem:blp-spectrum` for `n = 3`; the fourfold case is in `CubicBlowupAtoms.BlowupPoint`.

With `q = 1` and the mirror coordinate `s`, the ambient quantum ring of `Ỹ` is the quotient
`L · R_s` of the Batyrev ring `R_s = ℚ(s)[x, E]/(x⁴ − EL, (x + E)E − sL²)`, `L = 3x + 2E`, and
`c₁⋆ = 2x⋆`. On the points with `x ≠ 0`, `E = wx` with the quadric `quadW` of the fourfold and
`(2x)² = 4w(3 + 2w)`; eliminating `w` gives the spectrum polynomial
`Q_s(V) = (1 − 4s)²V² + 4(1 − 36s)V − 432s` of the squares `V = λ²` of the nonzero eigenvalues.

## Main definitions

* `QV`, `QPoly`, `gPoly3`: `Q_s(V)`, the same as an element of `R[X]`, and `V − 4w(3 + 2w)`;
* `IsSpec3 s u r`: `u, r > 0` with `Q_s(u²) = Q_s(−r²) = 0`, i.e. the nonzero eigenvalues are
  `±u = ±u₊` and `±ir = ±ir_S`; `ρ = u/r` (the paper's `ϱ`);
* `Vp w = 18(w − 1)/(2 − w)²`, `Vm w = −18(w + 1)/(w + 2)²`, `rho2 w = Vp w/(−Vm w)`: the roots of
  `Q_s` and `ρ²` in the parameter `w = (1 + 12s)^{1/2}` (the paper's `ς`; not the `w = E/x` above).

## Main results

* `resultant_quad_g3` (`Res_w(quad, V − 4w(3 + 2w)) = Q_s(V)`), `elim_identity3`,
  `QV_of_quadW`;
* `discrim_QV`, `discr_QPoly` (`disc_V Q_s = 16(1 + 12s)³`);
* `QV_PU` (`(27/4)²Q_s(4U/27) = P_s(U)`, with `P_s = K3Atoms.BlowupPoint.PU`);
* `resultant_rho_one3` (`Res_V(Q_s(V), Q_s(−V)) = −27648 s(4s − 1)²(36s − 1)²`);
* in place of the characteristic polynomial: `batyrev_annihilator3`
  (`L · (2x)² Q_s((2x)²) = 0` in every ring with the Batyrev relations), `batyrev_points3`;
* `exists_spec3`, `QV_eq_zero_iff`, `spec3_unique`, `vieta3_prod` (one positive and one
  negative root for `0 < s < 1/4`);
* item (4) of `lem:blp-spectrum`: `QV_Vp`, `QV_Vm` (with `1 − 4s = (2 − w)(2 + w)/3`, `36s − 1 =
  3w² − 4`, `disc = 16w⁶`, the roots are `18(w − 1)/(2 − w)²` and `−18(w + 1)/(w + 2)²`),
  `spec3_w` (so `u₊² = Vp w`, `r_S² = −Vm w`, `ρ² = rho2 w`), `sqrt_mem` (`w ∈ (1, 2)`);
  `hasDerivAt_log_rho2` (`d/dw log ρ² = 6w²/((w − 1)(w + 1)(2 − w)(2 + w))`),
  `rho2_strictMonoOn`, `hasDerivAt_rS2` (`d/dw r_S² = −18w/(w + 2)³`), `rS2_strictAntiOn`,
  `rS2_one`, `rS2_two` (`r_S` decreases from `2` to `√(27/8)`), `rho2_one`,
  `tendsto_rho2` (`ρ² → ∞` as `w → 2⁻`); `rho2_eq_one_iff` (`ρ = 1 ⟺ w² = 4/3 ⟺ s = 1/36`),
  `rho_eq_one_iff` (in terms of `s`);
* `rho_sq_eq_cube` (`ρ² = ρ_fourfold³` at the same `s`).

## Implementation notes

The characteristic polynomial `λ²Q_s(λ²)/(1 − 4s)²` of the `6 × 6` matrix of `2x` on `L · R_s`
and the Jordan block of size `2` at `0` (ranks `5`, `4`) are not formalized; the annihilator
identity is the polynomial half (it bounds the spectrum, not the multiplicities). The
asymptotics `V₊ = 108s(1 + O(s))`, `V₋ = −4(1 + O(s))` are not formalized.

## References

* arXiv:2608.12191v4, Remark `rem:natural-sod-threefold`, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold

open K3Atoms.BlowupPoint

section Poly

open Polynomial

variable {R : Type*} [CommRing R]

/-- The spectrum polynomial `Q_s(V) = (1 − 4s)²V² + 4(1 − 36s)V − 432s`. -/
def QV (s V : R) : R := (1 - 4 * s) ^ 2 * V ^ 2 + 4 * (1 - 36 * s) * V - 432 * s

/-- `V − 4w(3 + 2w)` as a polynomial in `w`. -/
noncomputable def gPoly3 (V : R) : R[X] := C (-8) * X ^ 2 + C (-12) * X + C V

/-- `Q_s` as a polynomial in `V`. -/
noncomputable def QPoly (s : R) : R[X] :=
  C ((1 - 4 * s) ^ 2) * X ^ 2 + C (4 * (1 - 36 * s)) * X + C (-432 * s)

/-- **`Res_w(quad, V − 4w(3 + 2w)) = Q_s(V)`** (`lem:blp-spectrum`(2)). -/
theorem resultant_quad_g3 (s V : R) : resultant (quadPoly s) (gPoly3 V) 2 2 = QV s V := by
  rw [quadPoly, gPoly3, resultant_quad, QV]; ring

/-- **The elimination identity behind the resultant:**
`A · quad + B · (V − 4w(3 + 2w)) = Q_s(V)` with `A, B` linear in `w`. -/
theorem elim_identity3 (s w V : R) :
    (-32 * V * s + 8 * V + 48 + (384 * s + 32) * w) * quadW s w +
      (16 * V * s ^ 2 - 8 * V * s + V - 288 * s ^ 2 - 72 * s + 4 +
        (-192 * s ^ 2 + 32 * s + 4) * w) * (V - 4 * w * (3 + 2 * w)) = QV s V := by
  simp only [quadW, QV]; ring

theorem QV_of_quadW {s w : R} (h : quadW s w = 0) : QV s (4 * w * (3 + 2 * w)) = 0 := by
  rw [← elim_identity3 s w, h]; ring

/-- **`disc_V Q_s = 16(1 + 12s)³`**, as `discrim` and as `Polynomial.discr`. -/
theorem discrim_QV (s : R) :
    discrim ((1 - 4 * s) ^ 2) (4 * (1 - 36 * s)) (-432 * s) = 16 * (1 + 12 * s) ^ 3 := by
  simp only [discrim]; ring

theorem discr_QPoly (s : R) (hs : (1 - 4 * s) ^ 2 ≠ 0) :
    (QPoly s).discr = 16 * (1 + 12 * s) ^ 3 := by
  rw [QPoly, discr_quadratic hs, ← discrim_QV, discrim]

/-- `Q_s(−V)`. -/
theorem QPoly_comp_neg (s : R) : (QPoly s).comp (-X) =
    C ((1 - 4 * s) ^ 2) * X ^ 2 + C (-(4 * (1 - 36 * s))) * X + C (-432 * s) := by
  simp [QPoly]

/-- **`Res_V(Q_s(V), Q_s(−V)) = −27648 s(4s − 1)²(36s − 1)²`** (`ρ = 1`). -/
theorem resultant_rho_one3 (s : R) :
    resultant (QPoly s) ((QPoly s).comp (-X)) 2 2 =
      -27648 * s * (4 * s - 1) ^ 2 * (36 * s - 1) ^ 2 := by
  rw [QPoly_comp_neg, QPoly, resultant_quad]; ring

/-- **Relation to the fourfold:** `(27/4)² Q_s(4U/27) = P_s(U)`, i.e. `V = 4U/27`
(`lem:blp-spectrum`(5)). -/
theorem QV_PU {K : Type*} [Field K] [CharZero K] (s U : K) :
    (27 / 4) ^ 2 * QV s (4 * U / 27) = PU s U := by
  simp only [QV, PU]; ring

end Poly

/-! ### The Batyrev ring -/

/-- **`c₁⋆ = 2x` on `L · R_s` is annihilated by `λ² Q_s(λ²)`:** in any commutative ring with the
Batyrev relations `x⁴ = EL`, `(x + E)E = sL²` (`q = 1`, `L = 3x + 2E`),
`L · (2x)² · Q_s((2x)²) = 0`.

This is the polynomial half of `lem:blp-spectrum`(2); the characteristic polynomial and the
Jordan block are not formalized. -/
theorem batyrev_annihilator3 {R : Type*} [CommRing R] (s x E : R)
    (h1 : x ^ 4 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * (2 * x) ^ 2 * QV s ((2 * x) ^ 2) = 0 := by
  simp only [QV]
  linear_combination (64 * (32 * E * s ^ 2 * x ^ 2 - 16 * E * s * x ^ 2 - 12 * E * s +
      2 * E * x ^ 2 + 3 * E + 48 * s ^ 2 * x ^ 3 - 24 * s * x ^ 3 - 36 * s * x + 3 * x ^ 3 +
      3 * x)) * h1 +
    (64 * (-16 * E * s * x ^ 2 + 4 * E * x ^ 2 + 6 * E + 8 * x ^ 3 + 9 * x)) * h2

/-- **The points of `Spec R_s`:** over a field of characteristic `0`, a solution `(x, E)` of the
Batyrev relations is `(0, 0)`, or has `x ≠ 0`, `w = E/x` a root of `quadW` (the quadric of the
fourfold), and `Q_s((2x)²) = 0`. -/
theorem batyrev_points3 {K : Type*} [Field K] [CharZero K] (s x E : K)
    (h1 : x ^ 4 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (x = 0 ∧ E = 0) ∨ (x ≠ 0 ∧ quadW s (E / x) = 0 ∧ QV s ((2 * x) ^ 2) = 0) := by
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
    have hc : (2 * x) ^ 2 = 4 * w * (3 + 2 * w) := by
      have : x ^ 2 * (x ^ 2 - w * (3 + 2 * w)) = 0 := by
        rw [hE] at h1; linear_combination h1
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx)
      linear_combination 4 * this
    exact ⟨hx, hq, hc ▸ QV_of_quadW hq⟩

/-! ### The roots of `Q_s` -/

/-- `u, r > 0` with `Q_s(u²) = Q_s(−r²) = 0`: the nonzero eigenvalues of `c₁⋆` are
`ξ₀ = u`, `ξ₁ = −u`, `η₀ = −ir`, `η₁ = ir` (`u = u₊`, `r = r_S`), and `ρ = u/r`. -/
structure IsSpec3 (s u r : ℝ) : Prop where
  u_pos : 0 < u
  r_pos : 0 < r
  hu : QV s (u ^ 2) = 0
  hr : QV s (-r ^ 2) = 0

/-- **Vieta:** `(1 − 4s)²(u² − r²) = −4(1 − 36s)` and `(1 − 4s)²u²r² = 432s`; the product of
the roots is `−432s/(1 − 4s)² < 0`. -/
theorem vieta3_sum {s u r : ℝ} (h : IsSpec3 s u r) :
    (1 - 4 * s) ^ 2 * (u ^ 2 - r ^ 2) = -(4 * (1 - 36 * s)) := by
  have hne : u ^ 2 - -r ^ 2 ≠ 0 := by
    have := pow_pos h.u_pos 2; have := pow_pos h.r_pos 2; intro h'; linarith
  have : (u ^ 2 - -r ^ 2) * ((1 - 4 * s) ^ 2 * (u ^ 2 + -r ^ 2) + 4 * (1 - 36 * s)) = 0 := by
    have hu := h.hu; have hr := h.hr; simp only [QV] at hu hr; linear_combination hu - hr
  have := (mul_eq_zero.mp this).resolve_left hne
  linear_combination this

theorem vieta3_prod {s u r : ℝ} (h : IsSpec3 s u r) :
    (1 - 4 * s) ^ 2 * (u ^ 2 * r ^ 2) = 432 * s := by
  have hs := vieta3_sum h
  have := h.hu
  simp only [QV] at this
  linear_combination this - u ^ 2 * hs

/-- **`Q_s` has one positive and one negative root for `0 < s < 1/4`** (`lem:blp-spectrum`(3)). -/
theorem exists_spec3 {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : ∃ u r, IsSpec3 s u r := by
  set a := (1 - 4 * s) ^ 2
  set b := 4 * (1 - 36 * s)
  set c := -432 * s
  have ha : 0 < a := lead_pos h1
  have hc : c < 0 := by simp only [c]; linarith
  set D := b ^ 2 - 4 * a * c
  have hD : b ^ 2 < D := by simp only [D]; nlinarith
  have hsD : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (by nlinarith [sq_nonneg b])
  set Vp := (-b + Real.sqrt D) / (2 * a)
  set Vm := (-b - Real.sqrt D) / (2 * a)
  have hVp : 0 < Vp := by
    apply div_pos _ (by linarith); linarith [le_abs_self b]
  have hVm : Vm < 0 := by
    apply div_neg_of_neg_of_pos _ (by linarith); linarith [neg_le_abs b]
  have root : ∀ V, a * V ^ 2 + b * V + c = 0 ↔ V = Vp ∨ V = Vm := by
    intro V
    have := quadratic_eq_zero_iff (ne_of_gt ha) (s := Real.sqrt D) (by rw [discrim, hsq]) V
    rw [← this]; constructor <;> intro h <;> linear_combination h
  refine ⟨Real.sqrt Vp, Real.sqrt (-Vm), ⟨Real.sqrt_pos.mpr hVp, Real.sqrt_pos.mpr (by linarith),
    ?_, ?_⟩⟩
  · rw [Real.sq_sqrt hVp.le]
    have := (root Vp).mpr (Or.inl rfl)
    simp only [QV]; linear_combination this
  · rw [Real.sq_sqrt (by linarith), neg_neg]
    have := (root Vm).mpr (Or.inr rfl)
    simp only [QV]; linear_combination this

/-- **The roots are `u²` and `−r²`**, and `IsSpec3 s` determines `u`, `r`. -/
theorem QV_eq_zero_iff {s u r : ℝ} (h : IsSpec3 s u r) (h1 : s < 1 / 4) (V : ℝ) :
    QV s V = 0 ↔ V = u ^ 2 ∨ V = -r ^ 2 := by
  have ha := lead_pos h1
  have hs := vieta3_sum h
  have hp := vieta3_prod h
  have key : QV s V = (1 - 4 * s) ^ 2 * ((V - u ^ 2) * (V - -r ^ 2)) := by
    simp only [QV]; linear_combination V * hs + hp
  rw [key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [ne_of_gt ha]

theorem spec3_unique {s u r u' r' : ℝ} (h : IsSpec3 s u r) (h' : IsSpec3 s u' r')
    (h1 : s < 1 / 4) : u = u' ∧ r = r' := by
  have e1 := (QV_eq_zero_iff h h1 (u' ^ 2)).mp h'.hu
  have e2 := (QV_eq_zero_iff h h1 (-r' ^ 2)).mp h'.hr
  have hu2 := pow_pos h'.u_pos 2; have hr2 := pow_pos h.r_pos 2
  have hu2' := pow_pos h.u_pos 2; have hr2' := pow_pos h'.r_pos 2
  rcases e1 with e1 | e1
  · rcases e2 with e2 | e2
    · exfalso; linarith
    · exact ⟨((pow_left_inj₀ h'.u_pos.le h.u_pos.le (by norm_num)).mp e1).symm,
        ((pow_left_inj₀ h'.r_pos.le h.r_pos.le (by norm_num : (2 : ℕ) ≠ 0)).mp (by linarith)).symm⟩
  · exfalso; linarith

/-! ### Item (4): the parameter `w = (1 + 12s)^{1/2}` -/

/-- `V₊ = 18(w − 1)/(2 − w)²`. -/
noncomputable def Vp (w : ℝ) : ℝ := 18 * (w - 1) / (2 - w) ^ 2
/-- `V₋ = −18(w + 1)/(w + 2)²`. -/
noncomputable def Vm (w : ℝ) : ℝ := -(18 * (w + 1) / (w + 2) ^ 2)
/-- `ρ² = V₊/(−V₋) = (w − 1)(w + 2)²/((w + 1)(2 − w)²)`. -/
noncomputable def rho2 (w : ℝ) : ℝ := (w - 1) * (w + 2) ^ 2 / ((w + 1) * (2 - w) ^ 2)
/-- `r_S² = 18(w + 1)/(w + 2)²`. -/
noncomputable def rS2 (w : ℝ) : ℝ := 18 * (w + 1) / (w + 2) ^ 2

/-- **The substitution `s = (w² − 1)/12`:** `1 − 4s = (2 − w)(2 + w)/3`, `36s − 1 = 3w² − 4`,
`disc_V Q_s = 16w⁶`, and `w³ ± 3w² ∓ 4` factor as `(w − 1)(w + 2)²`, `(w + 1)(w − 2)²`. -/
theorem subst_w {K : Type*} [Field K] [CharZero K] (w : K) :
    1 - 4 * ((w ^ 2 - 1) / 12) = (2 - w) * (2 + w) / 3 ∧
      36 * ((w ^ 2 - 1) / 12) - 1 = 3 * w ^ 2 - 4 ∧
      16 * (1 + 12 * ((w ^ 2 - 1) / 12)) ^ 3 = 16 * w ^ 6 ∧
      w ^ 3 + 3 * w ^ 2 - 4 = (w - 1) * (w + 2) ^ 2 ∧ w ^ 3 - 3 * w ^ 2 + 4 = (w + 1) * (w - 2) ^ 2 := by
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by ring, by ring⟩

/-- **`Q_s(V₊) = Q_s(V₋) = 0`** when `w² = 1 + 12s`, `w ≠ ±2` (`lem:blp-spectrum`(4)). -/
theorem QV_Vp {s w : ℝ} (hw : w ^ 2 = 1 + 12 * s) (h2 : w ≠ 2) : QV s (Vp w) = 0 := by
  have : (2 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have hs : s = (w ^ 2 - 1) / 12 := by linarith
  subst hs
  simp only [QV, Vp]
  field_simp
  ring

theorem QV_Vm {s w : ℝ} (hw : w ^ 2 = 1 + 12 * s) (h2 : w ≠ -2) : QV s (Vm w) = 0 := by
  have : (w + 2) ≠ 0 := fun h ↦ h2 (by linarith)
  have hs : s = (w ^ 2 - 1) / 12 := by linarith
  subst hs
  simp only [QV, Vm]
  field_simp
  ring

/-- `w = √(1 + 12s) ∈ (1, 2)` for `0 < s < 1/4`. -/
theorem sqrt_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    1 < Real.sqrt (1 + 12 * s) ∧ Real.sqrt (1 + 12 * s) < 2 ∧
      Real.sqrt (1 + 12 * s) ^ 2 = 1 + 12 * s := by
  refine ⟨?_, ?_, Real.sq_sqrt (by linarith)⟩
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

/-- **`u₊² = 18(w − 1)/(2 − w)²`, `r_S² = 18(w + 1)/(w + 2)²`,
`ρ² = (w − 1)(w + 2)²/((w + 1)(2 − w)²)`** with `w = √(1 + 12s)` (`lem:blp-spectrum`(4)). -/
theorem spec3_w {s u r : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4) :
    u ^ 2 = Vp (Real.sqrt (1 + 12 * s)) ∧ r ^ 2 = rS2 (Real.sqrt (1 + 12 * s)) ∧
      (u / r) ^ 2 = rho2 (Real.sqrt (1 + 12 * s)) := by
  obtain ⟨w1, w2, hw⟩ := sqrt_mem h0 h1
  set w := Real.sqrt (1 + 12 * s)
  have hVp : 0 < Vp w := by
    unfold Vp; apply div_pos (by linarith); have : 0 < 2 - w := by linarith
    positivity
  have hVm : Vm w < 0 := by
    unfold Vm; have : 0 < 18 * (w + 1) / (w + 2) ^ 2 := by
      apply div_pos (by linarith); positivity
    linarith
  have eu : u ^ 2 = Vp w := by
    rcases (QV_eq_zero_iff h h1 _).mp (QV_Vp hw (by linarith)) with e | e
    · exact e.symm
    · have := pow_pos h.r_pos 2; linarith
  have er : r ^ 2 = rS2 w := by
    rcases (QV_eq_zero_iff h h1 _).mp (QV_Vm hw (by linarith)) with e | e
    · have := pow_pos h.u_pos 2; linarith
    · have : -r ^ 2 = Vm w := e.symm
      simp only [rS2]; simp only [Vm] at this; linarith
  refine ⟨eu, er, ?_⟩
  rw [div_pow, eu, er]
  simp only [Vp, rS2, rho2]
  have : (2 - w) ≠ 0 := by linarith
  have : (w + 2) ≠ 0 := by linarith
  have : (w + 1) ≠ 0 := by linarith
  field_simp

/-- **`d/dw log ρ² = 6w²/((w − 1)(w + 1)(2 − w)(2 + w)) > 0`** on `(1, 2)`
(`lem:blp-spectrum`, proof of (4)). -/
theorem hasDerivAt_log_rho2 {w : ℝ} (h1 : 1 < w) (h2 : w < 2) :
    HasDerivAt (fun w ↦ Real.log (rho2 w))
      (6 * w ^ 2 / ((w - 1) * (w + 1) * (2 - w) * (2 + w))) w := by
  have a : w - 1 ≠ 0 := by linarith
  have b : w + 2 ≠ 0 := by linarith
  have c : w + 1 ≠ 0 := by linarith
  have d : 2 - w ≠ 0 := by linarith
  have n1 : HasDerivAt (fun w : ℝ ↦ (w - 1) * (w + 2) ^ 2) ((w + 2) ^ 2 + (w - 1) * (2 * (w + 2))) w := by
    have := ((hasDerivAt_id' w).sub_const 1).mul (((hasDerivAt_id' w).add_const 2).fun_pow 2)
    convert this using 1; push_cast; ring
  have n2 : HasDerivAt (fun w : ℝ ↦ (w + 1) * (2 - w) ^ 2) ((2 - w) ^ 2 - (w + 1) * (2 * (2 - w))) w := by
    have := ((hasDerivAt_id' w).add_const 1).mul
      (((hasDerivAt_id' w).const_sub 2).fun_pow 2)
    convert this using 1; push_cast; ring
  have hD : (w + 1) * (2 - w) ^ 2 ≠ 0 := by positivity
  have hr : HasDerivAt rho2 ((((w + 2) ^ 2 + (w - 1) * (2 * (w + 2))) * ((w + 1) * (2 - w) ^ 2) -
      (w - 1) * (w + 2) ^ 2 * ((2 - w) ^ 2 - (w + 1) * (2 * (2 - w)))) / ((w + 1) * (2 - w) ^ 2) ^ 2) w :=
    n1.div n2 hD
  have hpos : rho2 w ≠ 0 := by unfold rho2; positivity
  convert hr.log hpos using 1
  simp only [rho2]
  field_simp
  ring

theorem rho2_pos {w : ℝ} (h1 : 1 < w) (h2 : w < 2) : 0 < rho2 w := by
  unfold rho2
  have : 0 < w - 1 := by linarith
  have : 0 < 2 - w := by linarith
  positivity

/-- **`ρ²` increases strictly on `(1, 2)`** (so `ρ` increases strictly in `s ∈ (0, 1/4)`). -/
theorem rho2_strictMonoOn : StrictMonoOn rho2 (Set.Ioo 1 2) := by
  have hlog : StrictMonoOn (fun w ↦ Real.log (rho2 w)) (Set.Ioo 1 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 1 2)
    · intro w hw
      exact (hasDerivAt_log_rho2 hw.1 hw.2).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Ioo] at hw
      rw [(hasDerivAt_log_rho2 hw.1 hw.2).deriv]
      have : 0 < w - 1 := by linarith [hw.1]
      have : 0 < 2 - w := by linarith [hw.2]
      have : 0 < w := by linarith [hw.1]
      positivity
  intro a ha b hb hab
  have := hlog ha hb hab
  exact (Real.log_lt_log_iff (rho2_pos ha.1 ha.2) (rho2_pos hb.1 hb.2)).mp this

/-- **`d/dw r_S² = −18w/(w + 2)³ < 0`.** -/
theorem hasDerivAt_rS2 {w : ℝ} (h : 0 < w) : HasDerivAt rS2 (-18 * w / (w + 2) ^ 3) w := by
  have b : w + 2 ≠ 0 := by linarith
  have n1 : HasDerivAt (fun w : ℝ ↦ 18 * (w + 1)) 18 w := by
    simpa using ((hasDerivAt_id w).add_const 1).const_mul (18 : ℝ)
  have n2 : HasDerivAt (fun w : ℝ ↦ (w + 2) ^ 2) (2 * (w + 2)) w := by
    simpa using ((hasDerivAt_id w).add_const 2).fun_pow 2
  have hr : HasDerivAt rS2 ((18 * (w + 2) ^ 2 - 18 * (w + 1) * (2 * (w + 2))) / ((w + 2) ^ 2) ^ 2) w :=
    n1.div n2 (by positivity)
  convert hr using 1
  field_simp
  ring

/-- **`r_S²` decreases strictly on `[1, 2]`, from `r_S²(1) = 4` to `r_S²(2) = 27/8`**
(`r_S` decreases from `2` to `√(27/8)`). -/
theorem rS2_strictAntiOn : StrictAntiOn rS2 (Set.Icc 1 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 1 2)
  · intro w hw
    exact (hasDerivAt_rS2 (by linarith [hw.1])).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(hasDerivAt_rS2 (by linarith [hw.1])).deriv]
    have : 0 < w := by linarith [hw.1]
    have : 0 < (w + 2) ^ 3 := by positivity
    apply div_neg_of_neg_of_pos (by linarith) this

theorem rS2_one : rS2 1 = 4 := by norm_num [rS2]
theorem rS2_two : rS2 2 = 27 / 8 := by norm_num [rS2]
theorem rho2_one : rho2 1 = 0 := by norm_num [rho2]

/-- **`ρ² → ∞` as `w → 2⁻`** (`s → 1/4⁻`); with `rho2_one`, `ρ` runs from `0` to `∞`. -/
theorem tendsto_rho2 :
    Filter.Tendsto rho2 (nhdsWithin 2 (Set.Iio 2)) Filter.atTop := by
  have hden : Filter.Tendsto (fun w : ℝ ↦ (2 - w) ^ 2) (nhdsWithin 2 (Set.Iio 2))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun w : ℝ ↦ (2 - w) ^ 2) (nhds 2) (nhds 0) := by
        have := (by fun_prop : Continuous fun w : ℝ ↦ (2 - w) ^ 2).tendsto (2 : ℝ)
        convert this using 2; norm_num
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : 0 < 2 - w := by simp only [Set.mem_Iio] at hw; linarith
      exact pow_pos this 2
  have hinv := tendsto_inv_nhdsGT_zero.comp hden
  have hlow : Filter.Tendsto (fun w : ℝ ↦ 2 * ((2 - w) ^ 2)⁻¹) (nhdsWithin 2 (Set.Iio 2))
      Filter.atTop := Filter.Tendsto.const_mul_atTop (by norm_num) hinv
  apply Filter.tendsto_atTop_mono' _ _ hlow
  have hmem : Set.Ioo (3 / 2 : ℝ) 2 ∈ nhdsWithin 2 (Set.Iio 2) :=
    Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with w hw
  obtain ⟨a, b⟩ := hw
  have hd : 0 < (2 - w) ^ 2 := by have : 0 < 2 - w := by linarith
                                  positivity
  rw [show rho2 w = ((w - 1) * (w + 2) ^ 2 / (w + 1)) * ((2 - w) ^ 2)⁻¹ by
    unfold rho2; have : w + 1 ≠ 0 := by linarith
    field_simp]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hd.le)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **`ρ = 1 ⟺ w² = 4/3`** on `(1, 2)`. -/
theorem rho2_eq_one_iff {w : ℝ} (h1 : 1 < w) (h2 : w < 2) : rho2 w = 1 ↔ w ^ 2 = 4 / 3 := by
  unfold rho2
  have : (w + 1) * (2 - w) ^ 2 ≠ 0 := by
    have : 0 < 2 - w := by linarith
    have : 0 < w + 1 := by linarith
    positivity
  rw [div_eq_one_iff_eq this]
  constructor
  · intro h; linear_combination h / 6
  · intro h; linear_combination 6 * h

/-- **`ρ = 1 ⟺ s = 1/36`** (`lem:blp-spectrum`(4)). -/
theorem rho_eq_one_iff {s u r : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4) :
    u = r ↔ s = 1 / 36 := by
  obtain ⟨w1, w2, hw⟩ := sqrt_mem h0 h1
  obtain ⟨-, -, e⟩ := spec3_w h h0 h1
  have hr := h.r_pos
  have key : u = r ↔ (u / r) ^ 2 = 1 := by
    constructor
    · rintro rfl; rw [div_self hr.ne']; norm_num
    · intro he
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne')] at he
      exact (pow_left_inj₀ h.u_pos.le hr.le (by norm_num)).mp he
  rw [key, e, rho2_eq_one_iff w1 w2, hw]
  constructor <;> intro h <;> linarith

/-- **`ρ² = ρ_fourfold³`:** if `IsSpec s u r` (the fourfold, `P_s(u³) = P_s(−r³) = 0`) and
`IsSpec3 s u' r'` at the same `s`, then `u'² = 4u³/27`, `r'² = 4r³/27`, and `(u'/r')² = (u/r)³`. -/
theorem rho_sq_eq_cube {s u r u' r' : ℝ} (h : IsSpec s u r) (h' : IsSpec3 s u' r')
    (h1 : s < 1 / 4) :
    u' ^ 2 = 4 * u ^ 3 / 27 ∧ r' ^ 2 = 4 * r ^ 3 / 27 ∧ (u' / r') ^ 2 = (u / r) ^ 3 := by
  have q1 : QV s (4 * u ^ 3 / 27) = 0 := by
    have := QV_PU s (u ^ 3); rw [h.hu] at this
    have : (27 / 4 : ℝ) ^ 2 ≠ 0 := by norm_num
    simpa [this] using ‹(27 / 4 : ℝ) ^ 2 * QV s (4 * u ^ 3 / 27) = 0›
  have q2 : QV s (4 * (-r ^ 3) / 27) = 0 := by
    have := QV_PU s (-r ^ 3); rw [h.hr] at this
    have : (27 / 4 : ℝ) ^ 2 ≠ 0 := by norm_num
    simpa [this] using ‹(27 / 4 : ℝ) ^ 2 * QV s (4 * (-r ^ 3) / 27) = 0›
  have hu3 := pow_pos h.u_pos 3; have hr3 := pow_pos h.r_pos 3
  have e1 : u' ^ 2 = 4 * u ^ 3 / 27 := by
    rcases (QV_eq_zero_iff h' h1 _).mp q1 with e | e
    · exact e.symm
    · have := pow_pos h'.r_pos 2; linarith
  have e2 : r' ^ 2 = 4 * r ^ 3 / 27 := by
    rcases (QV_eq_zero_iff h' h1 _).mp q2 with e | e
    · have := pow_pos h'.u_pos 2; linarith
    · linarith
  refine ⟨e1, e2, ?_⟩
  rw [div_pow, div_pow, e1, e2]
  have := h.r_pos.ne'
  field_simp

end K3Atoms.BlowupThreefold
