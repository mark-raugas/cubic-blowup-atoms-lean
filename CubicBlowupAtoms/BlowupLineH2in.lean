/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupLineKTheory
public import CubicBlowupAtoms.BlowupLineSpectrum
public import CubicBlowupAtoms.ComplexRootCert

/-!
# The line blow-up of a cubic fourfold: the exact parts of `(H2^in)`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_ℓ X`, a case not treated in arXiv:2608.12191: the finite statements behind Proposition
`prop:bll-plane`, Lemma `lem:bll-crossing` and Theorem `thm:bll-H2in` of the follow-on paper.

## Main results

* the loop lemma: `loop_mut` (on a plane with `χ(yᵢ, yᵢ) = 1`, `χ(y₁, y₂) = 0`,
  `χ(y₂, y₁) = a`, the two mutations of a loop give `[y₁ − ay₂]` and `[ay₁ + (1 − a²)y₂]`),
  `loop_first_iff`, `loop_second_iff` (each returns the original line iff `a = 0`);
* the final solve: `chi_w_pO` (`χ(aΦ₋₁(O) + bΦ₋₁(O(−1)), π^*O(−1)) = −b`),
  `H2inInput` (the analytic inputs), `H2inInput.b_eq_zero`, `H2inInput.a_ne_zero` (the line of
  `η^in_+` is `Φ₋₁(O)`);
* `H`-stability of the plane `Π`: `HH_mul_Phi` (`H ∪ ch Φ_m(O(k)) = ch Φ_m(O(k + 1)) −
  ch Φ_m(O(k))`, the identity `H ∪ Ch Φ₋₁(G) = (2πi)⁻¹ Ch Φ₋₁(G ⊗ (O(1) − O))` without the
  normalisation), `HH_sq_mul_Phi` (`H² ∪ j_*(·) = 0`);
* the crossing point: `q6_crossing_root` (`q₆` has exactly one zero in
  `|s − s_∘| < r_∘`, `s_∘ = −0.0096765 i`, `r_∘ = 0.0020765`, it is simple, and `q₆ ≠ 0` on the
  circle), `sigma_disc` (the closed disc meets `Σ = {s(s² − 16)q₄q₆ = 0}` in exactly one point,
  a simple zero of `q₆`, where `disc_λ P_s = 3¹⁵s⁴q₄³q₆²` vanishes to order two), `disc_zero_free`
  (the closed disc does not contain `0`).

## Implementation notes

The path certificate of `lem:bll-crossing`(1)–(3) (about `4.4·10⁵` Smith-disc enclosures) is not
formalized, nor the analytic inputs of `prop:bll-plane` (Shen–Shoemaker
Cor. 1.5, block reduction, dichotomy) and the slope rule. `H2inInput` records their consequences
used in the proof of `thm:bll-H2in`: the line `w` of `η^in_+` lies in the plane `Π` spanned by
`Φ₋₁(O)` and `Φ₋₁(O(−1))`, and the loop and slope rule give `χ(w, π^*O(−1)) = 0`.

## References

* arXiv:2608.12191v4, Conjecture `conj:selection-rule`
* [Shen–Shoemaker, *Quantum cohomology of blow-ups*, Cor. 1.5]
-/

@[expose] public section

namespace K3Atoms.BlowupLine

open BLR

/-! ### The loop lemma -/

section Loop

variable {K : Type*} [Field K]

/-- The form `χ` on the plane `Π = K y₁ ⊕ K y₂` with `χ(yᵢ, yᵢ) = 1`, `χ(y₁, y₂) = 0`,
`χ(y₂, y₁) = a`. -/
def chiPl (a : K) (v w : Fin 2 → K) : K := v 0 * w 0 + v 1 * w 1 + a * v 1 * w 0

/-- The first mutation `y₁ − χ(y₂, y₁)y₂` and the second `y₂ − χ(y₁', y₂)y₁'`. -/
def mut1 (a : K) : Fin 2 → K := ![1, 0] - chiPl a ![0, 1] ![1, 0] • ![0, 1]
def mut2 (a : K) : Fin 2 → K := ![0, 1] - chiPl a (mut1 a) ![0, 1] • mut1 a

/-- **The loop lemma** (`thm:bll-H2in`, `rem:bll-scope`): the two mutations replace the
lines by `[y₁ − ay₂]` and `[ay₁ + (1 − a²)y₂]`. -/
theorem loop_mut (a : K) : mut1 a = ![1, -a] ∧ mut2 a = ![a, 1 - a ^ 2] := by
  constructor <;> ext i <;> fin_cases i <;> simp [mut1, mut2, chiPl] <;> ring

/-- The first mutation returns the line `[y₁]` iff `a = 0` (the step used in `thm:bll-H2in`). -/
theorem loop_first_iff (a : K) : (∃ μ : K, mut1 a = μ • ![1, 0]) ↔ a = 0 := by
  rw [(loop_mut a).1]
  constructor
  · rintro ⟨μ, h⟩
    have := congrFun h 1
    simpa using this
  · rintro rfl; exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- The second mutation returns the line `[y₂]` iff `a = 0`. -/
theorem loop_second_iff (a : K) : (∃ μ : K, mut2 a = μ • ![0, 1]) ↔ a = 0 := by
  rw [(loop_mut a).2]
  constructor
  · rintro ⟨μ, h⟩
    have := congrFun h 0
    simpa using this
  · rintro rfl; exact ⟨1, by ext i; fin_cases i <;> simp⟩

end Loop

/-! ### The final solve -/

/-- **The final solve** (`thm:bll-H2in`, from `lem:bll-objects`(3),(4)):
`χ(aΦ₋₁(O) + bΦ₋₁(O(−1)), π^*O(−1)) = −b`. -/
theorem chi_w_pO (a b : ℚ) :
    chiB (cst a * Phi (-1) 0 + cst b * Phi (-1) (-1)) (pO (-1)) = -b := by
  obtain ⟨h1, h2, -⟩ := obj_chis
  rw [chiB_add_left, chiB_cst_mul_left, chiB_cst_mul_left, h1, h2]; ring

/-- **The analytic inputs of `thm:bll-H2in`**, stated through their consequences: the line
`w = aΦ₋₁(O) + bΦ₋₁(O(−1))`, `(a, b) ≠ 0`, of `η^in_+` lies in the plane `Π` of
`prop:bll-plane` (Shen–Shoemaker on one ray, block reduction, dichotomy), and the loop of
`lem:bll-crossing` (certified path) with the slope rule gives `χ(w, π^*O(−1)) = 0`. The
coefficients are complex; `χ` is extended `ℂ`-linearly. -/
structure H2inInput (a b : ℂ) : Prop where
  ne_zero : a ≠ 0 ∨ b ≠ 0
  pairing : a * (chiB (Phi (-1) 0) (pO (-1)) : ℂ) + b * (chiB (Phi (-1) (-1)) (pO (-1)) : ℂ) = 0

/-- **`(H2^in)`, the algebraic step** (`thm:bll-H2in`): `b = 0`. -/
theorem H2inInput.b_eq_zero {a b : ℂ} (h : H2inInput a b) : b = 0 := by
  have hp := h.pairing
  obtain ⟨h1, h2, -⟩ := obj_chis
  rw [h1, h2] at hp
  push_cast at hp
  linear_combination -hp

/-- **`(H2^in)`** (`thm:bll-H2in`): the line of `η^in_+` is `ℂΦ₋₁(O)`. -/
theorem H2inInput.a_ne_zero {a b : ℂ} (h : H2inInput a b) : a ≠ 0 :=
  h.ne_zero.resolve_right (not_not.mpr h.b_eq_zero)

/-! ### `H`-stability of the plane -/

/-- **`H ∪ ch Φ_m(O(k)) = ch Φ_m(O(k + 1)) − ch Φ_m(O(k))`** (`prop:bll-plane`):
`H(1 − e^{−E}) = (e^H − 1)(1 − e^{−E})` since `H²E = 0`. -/
theorem HH_mul_Phi (m k : ℚ) : HH * Phi m k = Phi m (k + 1) - Phi m k := by
  simp only [Phi, chLB_eq, HH, xx, EE]
  ext <;> simp <;> ring

/-- **`H² ∪ j_*(·) = 0`**: `H² ∪ ch Φ_m(O(k)) = 0`. -/
theorem HH_sq_mul_Phi (m k : ℚ) : HH ^ 2 * Phi m k = 0 := by
  simp only [Phi, chLB_eq, HH, xx, EE, pow_two]
  ext <;> simp <;> ring

/-! ### The crossing point (`lem:bll-crossing`) -/

section Crossing

open Complex Metric Finset ComplexRootCert

/-- The centre `s_∘ = −0.0096765 i` of the crossing disc. -/
noncomputable def cS : ℂ := ⟨0, -96765 / 10 ^ 7⟩

/-- The radius `r_∘ = 0.0020765`. -/
noncomputable def rhoC : ℝ := 20765 / 10 ^ 7

/-- **The crossing root** (`lem:bll-crossing`): `q₆(s) = 131072s⁶ − 4679563s⁴ +
43744384s² + 4096` has exactly one zero `s_c` in `|s − s_∘| < r_∘`, it is simple, and `q₆` does
not vanish on the circle (Rouché, `ComplexRootCert.unique_simple_root`). -/
theorem q6_crossing_root :
    ((∃! z, z ∈ ball cS rhoC ∧ q6 z = 0) ∧
      ∀ z ∈ ball cS rhoC, q6 z = 0 → deriv (fun z : ℂ ↦ q6 z) z ≠ 0) ∧
      ∀ z ∈ sphere cS rhoC, q6 z ≠ 0 := by
  refine unique_simple_root (p := fun z : ℂ ↦ q6 z) (by unfold q6; fun_prop)
    (c := cS) (R := rhoC) (by norm_num [rhoC]) 6 (by norm_num)
    (fun j ↦ [q6 cS, 6 * 131072 * cS ^ 5 - 4 * 4679563 * cS ^ 3 + 2 * 43744384 * cS,
      15 * 131072 * cS ^ 4 - 6 * 4679563 * cS ^ 2 + 43744384,
      20 * 131072 * cS ^ 3 - 4 * 4679563 * cS, 15 * 131072 * cS ^ 2 - 4679563,
      6 * 131072 * cS, 131072].getD j 0)
    (fun w ↦ by simp [Finset.sum_range_succ, q6]; ring) ?_
  rw [show (range (6 + 1)).erase 1 = {0, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton,
    List.getD_cons_zero, List.getD_cons_succ]
  have h0 : ‖q6 cS‖ ≤ 4 / 100 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp [q6, cS, pow_succ]
    norm_num [abs_of_neg, abs_of_pos])
  have h1 : 846000 ≤ ‖6 * 131072 * cS ^ 5 - 4 * 4679563 * cS ^ 3 + 2 * 43744384 * cS‖ :=
    le_trans (by simp [cS, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
      (Complex.abs_im_le_norm _)
  have h2 : ‖15 * 131072 * cS ^ 4 - 6 * 4679563 * cS ^ 2 + 43744384‖ ≤ 43750000 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp [cS, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
  have h3 : ‖20 * 131072 * cS ^ 3 - 4 * 4679563 * cS‖ ≤ 182000 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp [cS, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
  have h4 : ‖15 * 131072 * cS ^ 2 - 4679563‖ ≤ 4680000 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp [cS, pow_succ]; norm_num [abs_of_neg, abs_of_pos])
  have h5 : ‖6 * 131072 * cS‖ ≤ 7700 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp [cS]; norm_num [abs_of_neg, abs_of_pos])
  have h6 : ‖(131072 : ℂ)‖ = 131072 := by simp
  rw [h6]
  have hR : rhoC = 20765 / 10 ^ 7 := rfl
  rw [hR]
  norm_num at h0 h1 h2 h3 h4 h5 ⊢
  nlinarith

/-- The closed crossing disc lies in `Im s ≤ −0.0076`; in particular it does not contain `0`,
and `|s| ≤ 0.011753` on it (`thm:bll-H2in`: "the charges are single-valued on the disc"). -/
theorem disc_im {s : ℂ} (hs : s ∈ closedBall cS rhoC) : s.im ≤ -76 / 10 ^ 4 ∧ ‖s‖ ≤ 11753 / 10 ^ 6 := by
  have hd : ‖s - cS‖ ≤ 20765 / 10 ^ 7 := by simpa [dist_eq_norm, rhoC] using hs
  have him := (Complex.abs_im_le_norm (s - cS)).trans hd
  rw [abs_le] at him
  simp [cS] at him
  refine ⟨by linarith [him.2], ?_⟩
  calc ‖s‖ = ‖(s - cS) + cS‖ := by ring_nf
    _ ≤ ‖s - cS‖ + ‖cS‖ := norm_add_le _ _
    _ ≤ 20765 / 10 ^ 7 + 96765 / 10 ^ 7 := by
        gcongr
        simp [cS, Complex.norm_def, Complex.normSq_apply]
        rw [show (-96765 / 10 ^ 7 : ℝ) * (-96765 / 10 ^ 7) = (96765 / 10 ^ 7) ^ 2 by ring,
          Real.sqrt_sq (by norm_num)]
    _ = 11753 / 10 ^ 6 := by norm_num

theorem disc_zero_free : (0 : ℂ) ∉ closedBall cS rhoC := by
  intro h
  have := (disc_im h).1
  simp at this
  linarith

/-- **`Σ` near the crossing** (`lem:bll-crossing`, `rem:bll-crossing-branch`): the closed disc
`|s − s_∘| ≤ r_∘` meets `Σ = {s(s² − 16)q₄q₆ = 0}` in exactly one point, the simple zero `s_c` of
`q₆` (`q6_crossing_root`); there `disc_λ P_s = 3¹⁵s⁴q₄³q₆²` (`disc_bezout`) vanishes to order two. -/
theorem sigma_disc : ∃! z, z ∈ closedBall cS rhoC ∧ sigmaPoly z = 0 := by
  obtain ⟨⟨⟨z, ⟨hz, hq⟩, huniq⟩, -⟩, hsph⟩ := q6_crossing_root
  have hfac : ∀ w ∈ closedBall cS rhoC, sigmaPoly w = 0 → q6 w = 0 := by
    intro w hw h0
    obtain ⟨him, hn⟩ := disc_im hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at him; linarith
    have hσ : ‖w ^ 2‖ ≤ (11753 / 10 ^ 6) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hn 2
    set σ := w ^ 2 with hσdef
    have hσ0 : 0 ≤ ‖σ‖ := norm_nonneg _
    have e4 : q4 w = -256 + σ * (-256965 + 32768 * σ) := by simp only [q4, hσdef]; ring
    have b4 : ‖σ * (-256965 + 32768 * σ)‖ < 256 := by
      rw [norm_mul]
      have : ‖(-256965 : ℂ) + 32768 * σ‖ ≤ 256965 + 32768 * ‖σ‖ := by
        calc _ ≤ ‖(-256965 : ℂ)‖ + ‖32768 * σ‖ := norm_add_le _ _
          _ = _ := by simp
      calc ‖σ‖ * ‖(-256965 : ℂ) + 32768 * σ‖ ≤ ‖σ‖ * (256965 + 32768 * ‖σ‖) := by gcongr
        _ < 256 := by nlinarith
    have h4 : q4 w ≠ 0 := by
      intro e; rw [e4] at e
      have : σ * (-256965 + 32768 * σ) = 256 := by linear_combination e
      rw [this] at b4; norm_num at b4
    have h16 : w ^ 2 - 16 ≠ 0 := by
      intro e
      have : σ = 16 := by rw [hσdef]; linear_combination e
      rw [this] at hσ; norm_num at hσ
    simp only [sigmaPoly, mul_eq_zero] at h0
    rcases h0 with ((h | h) | h) | h
    · exact absurd h hw0
    · exact absurd h h16
    · exact absurd h h4
    · exact h
  refine ⟨z, ⟨ball_subset_closedBall hz, by simp [sigmaPoly, hq]⟩, fun w ⟨hw, h0⟩ ↦ ?_⟩
  have hqw := hfac w hw h0
  rcases (mem_closedBall.mp hw).lt_or_eq with hlt | heq
  · exact huniq w ⟨mem_ball.mpr hlt, hqw⟩
  · exact absurd hqw (hsph w (mem_sphere.mpr heq))

end Crossing

end K3Atoms.BlowupLine
