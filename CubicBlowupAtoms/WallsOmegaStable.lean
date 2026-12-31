/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.WallsBeforeEntry

/-!
# The decaying objects of the cubic threefold are stable before their walls

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`walls:lem:hearts`(3), (4) and Theorem `walls:thm:Y`(3), (4): along a natural glued path of a smooth
cubic threefold `Y`, glued from `⟨𝒪(-1), Ku(Y), 𝒪⟩` up to rotation (`g_a > 0`, `g_b > 0`,
`g_c > 2`), the object `Ω_{ℙ⁴}(1)|_Y` is `σ`-stable wherever `0 < g_b < 1`, and `T_{ℙ⁴}(-2)|_Y`
wherever `0 < g_a < 1`. No condition on `g_c - g_b` or `g_c - g_a` is needed. The gaps are
`g_a = a - α`, `g_b = β - b`, with `a`, `b` the phases of `𝒪`, `𝒪(-1)` and `α`, `β` those of
`B_a = i^!𝒪`, `B_b = i^*𝒪(-1)`, as in `CubicBlowupAtoms.WallsBeforeEntry`.

The phase and class arithmetic is proved outright. The categorical inputs enter as fields of
hypothesis structures: the mutation identities `Ω_{ℙ⁴}(1)|_Y[-2] = R_Ku 𝒪(-1)` and
`T_{ℙ⁴}(-2)|_Y[2] = L_Ku 𝒪` with their projection triangles, the exactness of the projections on
a glued heart, the simplicity of `𝒪(-1)[m]` and `𝒪` in their factor hearts, the
`τ`-semistability of `B_b` and `B_a`, and the vanishing of `Hom(Ω_{ℙ⁴}(1)|_Y, Ku(Y))` and of
`Hom(Ku(Y), T_{ℙ⁴}(-2)|_Y)`. From these the subobject criterion in the heart is derived.

## Main results

**Phase and class arithmetic.**
* `omega_window`, `tangent_window`: in a glued heart `P(ψ, ψ+1]` containing `𝒪` and `𝒪(-1)[m]`
  (the predicate of `WallsBeforeEntry.glued_iff`), `g_b < 1` gives
  `ψ < β + m - 1 < b + m ≤ ψ + 1`, and `g_a < 1` gives `ψ < a < α + 1 ≤ ψ + 1`: both outer terms
  of each projection triangle lie in the heart, the sub of smaller phase;
* `omega_window_exists`: at every glued time with `g_b < 1` such a heart exists;
* `omega_class`, `tangent_class`: `[Ω(1)|_Y[m-2]] = [B_b[m-1]] + [𝒪(-1)[m]]` and
  `[T(-2)|_Y[2]] = [𝒪] + [B_a[1]]` from `[Ω(1)|_Y] = [𝒪(-1)] - [B_b]`, `[T(-2)|_Y] = [𝒪] - [B_a]`;
* `heart_conditions_varpi`: for the charge `ϖ` (`α - β = 4/3`) the hearts `P(α, α+1]` and
  `P[β, β+1)` of `walls:lem:hearts`(1), (2) are glued iff `g_b ≥ 2/3`, resp. `g_a ≥ 2/3`.

**The phase of a sum.**
* `sum_phase_relation`: if `r₁ e^{iπφ₁} + r₂ e^{iπφ₂} = r e^{iπφ}`, then
  `r₁ sin π(φ₁ - φ) + r₂ sin π(φ₂ - φ) = 0`;
* `HeartModel.phase_between`, `HeartModel.phase_eq_of_eq`, `HeartModel.seesaw`: for an exact
  sequence `0 → A → X → Q → 0` in a heart with additive central charge, the phase of `X` lies
  strictly between those of `A` and `Q` when `φ(A) < φ(Q)`, equals them when they agree, and
  `φ(X) < φ(Q)` implies `φ(A) < φ(X)`.

**Stability.**
* `ThreeFactors`, `OmegaInputs`, `TangentInputs`: the categorical inputs;
* `omega_stable`, `tangent_stable`: every nonzero proper subobject of `Ω(1)|_Y[m-2]`, resp.
  `T(-2)|_Y[2]`, in the heart has smaller phase;
* `omega_stable_of_gap`, `tangent_stable_of_gap`: the same from `g_b < 1`, resp. `g_a < 1`;
* `omega_not_stable_at_wall`, `tangent_not_stable_at_wall`: at `g_b = 1`, resp. `g_a = 1`, the
  sub of the projection triangle has the phase of the object.

## Implementation notes

`StableIn M X` is the subobject criterion in the heart `𝓗 = P(ψ, ψ+1]`: every nonzero proper
subobject has phase less than `φ(X)`. That this makes `X` `σ`-stable (semistable by
[Bri07, Prop. 5.3], and a subobject in `P(φ(X))` is a subobject in `𝓗`) is not formalized.
The statements at the walls and beyond them (`walls:prop:binding`(1)) are not formalized beyond
`omega_not_stable_at_wall` and `tangent_not_stable_at_wall`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemmas
  `walls:lem:glued`, `walls:lem:two`, `walls:lem:stable`, `walls:lem:hearts`, Theorem `walls:thm:Y`
* T. Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007)
-/

@[expose] public section

namespace K3Atoms.WallsOmegaStable

open Complex

/-! ### Phase and class arithmetic -/

/-- `walls:lem:hearts`(4), the window. If `b + m - 1 ≤ ψ < β + m - 1` (the heart contains
`𝒪(-1)[m]` and the gluing condition of the pair `(𝒪(-1), Ku)` holds) and `g_b = β - b < 1`, then
`B_b[m-1]` and `𝒪(-1)[m]` lie in `P(ψ, ψ+1]`, with `φ(B_b[m-1]) < φ(𝒪(-1)[m])`. -/
theorem omega_window {b β ψ : ℝ} {m : ℤ} (h1 : b + m - 1 ≤ ψ) (h2 : ψ < β + m - 1)
    (hgb : β - b < 1) : ψ < β + m - 1 ∧ β + m - 1 < b + m ∧ b + m ≤ ψ + 1 :=
  ⟨h2, by linarith, by linarith⟩

/-- `walls:lem:hearts`(3), the window. If `α ≤ ψ < a` (the heart contains `𝒪` and the gluing
condition of the pair `(Ku, 𝒪)` holds) and `g_a = a - α < 1`, then `𝒪` and `B_a[1]` lie in
`P(ψ, ψ+1]`, with `φ(𝒪) < φ(B_a[1])`. -/
theorem tangent_window {a α ψ : ℝ} (h1 : α ≤ ψ) (h2 : ψ < a) (hga : a - α < 1) :
    ψ < a ∧ a < α + 1 ∧ α + 1 ≤ ψ + 1 :=
  ⟨h2, by linarith, by linarith⟩

/-- At every glued time (`g_a > 0`, `g_b > 0`, `g_c > 2`, `1 < α - β < 2`) a glued heart
`P(ψ, ψ+1]` containing `𝒪` and `𝒪(-1)[m]` exists (`WallsBeforeEntry.glued_iff`), and both
windows hold in it when the gaps are less than `1`. -/
theorem omega_window_exists {a b α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2)
    (ha : 0 < a - α) (hb : 0 < β - b) (hc : 2 < a - b) :
    ∃ (m : ℤ) (ψ : ℝ), 1 ≤ m ∧ α ≤ ψ ∧ a - 1 ≤ ψ ∧ ψ < a ∧ b + m - 1 ≤ ψ ∧ ψ < b + m ∧
      ψ < β + m - 1 ∧ (β - b < 1 → β + m - 1 < b + m ∧ b + m ≤ ψ + 1) ∧
      (a - α < 1 → a < α + 1 ∧ α + 1 ≤ ψ + 1) := by
  obtain ⟨m, ψ, h0, h1, h2, h3, h4, h5, h6⟩ :=
    (K3Atoms.WallsBeforeEntry.glued_iff hαβ1 hαβ2).2 ⟨ha, hb, hc⟩
  refine ⟨m, ψ, h0, h1, h2, h3, h4, h5, h6, fun hgb ↦ ?_, fun hga ↦ ?_⟩
  · exact (omega_window h4 h6 hgb).2
  · exact (tangent_window h1 h3 hga).2

/-- The classes of the projection triangle `B_b[m-1] → Ω(1)|_Y[m-2] → 𝒪(-1)[m]`, in any group of
classes on which the shift acts by `-1`: `[Ω(1)|_Y] = [𝒪(-1)] - [B_b]` (`walls:lem:stable`). -/
theorem omega_class {K : Type*} [AddCommGroup K] (O B : K) (m : ℤ) :
    ((-1 : ℤˣ) ^ (m - 2)) • (O - B) = ((-1 : ℤˣ) ^ (m - 1)) • B + ((-1 : ℤˣ) ^ m) • O := by
  have h2 : ((-1 : ℤˣ) ^ (m - 2)) = (-1 : ℤˣ) ^ m := by
    rw [zpow_sub, show ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 by decide, inv_one, mul_one]
  have h1 : ((-1 : ℤˣ) ^ (m - 1)) = -((-1 : ℤˣ) ^ m) := by
    rw [zpow_sub, zpow_one, show ((-1 : ℤˣ))⁻¹ = -1 by decide, mul_neg, mul_one]
  rw [h2, h1, smul_sub, Units.neg_smul]
  abel

/-- The classes of the projection triangle `𝒪 → T(-2)|_Y[2] → B_a[1]`:
`[T(-2)|_Y] = [𝒪] - [B_a]` (`walls:lem:stable`). -/
theorem tangent_class {K : Type*} [AddCommGroup K] (O B : K) :
    ((-1 : ℤˣ) ^ (2 : ℤ)) • (O - B) = O + ((-1 : ℤˣ) ^ (1 : ℤ)) • B := by
  rw [show ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 by decide, zpow_one, one_smul, Units.neg_smul, one_smul]
  abel

/-- For the charge `ϖ`, where `α - β = 4/3`, the conditions `α - b ≥ 2` and `a - β ≥ 2` of the
hearts `P(α, α+1]` and `P[β, β+1)` (`WallsBeforeEntry.heart_top_glued_iff`,
`heart_bottom_glued_iff`) are `g_b ≥ 2/3` and `g_a ≥ 2/3`. -/
theorem heart_conditions_varpi {a b α β : ℝ} (h : α - β = 4 / 3) :
    (2 ≤ α - b ↔ 2 / 3 ≤ β - b) ∧ (2 ≤ a - β ↔ 2 / 3 ≤ a - α) := by
  constructor <;> constructor <;> intro h' <;> linarith

/-! ### The phase of a sum -/

theorem sin_pi_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

theorem sin_pi_neg {x : ℝ} (h0 : -1 < x) (h1 : x < 0) : Real.sin (Real.pi * x) < 0 := by
  have := sin_pi_pos (x := -x) (by linarith) (by linarith)
  rw [mul_neg, Real.sin_neg] at this
  linarith

/-- If `r₁ e^{iπφ₁} + r₂ e^{iπφ₂} = r e^{iπφ}`, the imaginary part after rotation by `e^{-iπφ}`
vanishes. -/
theorem sum_phase_relation {r₁ r₂ r φ₁ φ₂ φ : ℝ}
    (h : (r₁ : ℂ) * cexp (↑(Real.pi * φ₁) * I) + (r₂ : ℂ) * cexp (↑(Real.pi * φ₂) * I) =
      (r : ℂ) * cexp (↑(Real.pi * φ) * I)) :
    r₁ * Real.sin (Real.pi * (φ₁ - φ)) + r₂ * Real.sin (Real.pi * (φ₂ - φ)) = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  rw [mul_sub, mul_sub, Real.sin_sub, Real.sin_sub]
  linear_combination Real.cos (Real.pi * φ) * him - Real.sin (Real.pi * φ) * hre

/-! ### A heart with additive central charge -/

universe u

/-- A heart `𝓗 = P(ψ, ψ+1]` of a stability condition, through what the arguments use: exact
sequences in `𝓗`, an additive central charge `Z`, and phases in `(ψ, ψ+1]` with
`Z(X) = |Z(X)| e^{iπφ(X)}` for nonzero `X ∈ 𝓗`. -/
structure HeartModel where
  /-- Objects (up to isomorphism). -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The heart is `P(ψ, ψ+1]`. -/
  ψ : ℝ
  /-- Membership in `𝓗`. -/
  InH : Obj → Prop
  /-- `Ses A X Q`: an exact sequence `0 → A → X → Q → 0` in `𝓗`. -/
  Ses : Obj → Obj → Obj → Prop
  /-- The central charge. -/
  Z : Obj → ℂ
  /-- The phase. -/
  phase : Obj → ℝ
  ses_mem : ∀ {A X Q : Obj}, Ses A X Q → InH A ∧ InH X ∧ InH Q
  /-- `Z` is additive on exact sequences. -/
  Z_add : ∀ {A X Q : Obj}, Ses A X Q → Z X = Z A + Z Q
  /-- Polar form of the charge of a nonzero object of `𝓗`. -/
  Z_polar : ∀ {X : Obj}, InH X → X ≠ zero →
    0 < ‖Z X‖ ∧ Z X = (‖Z X‖ : ℂ) * cexp (↑(Real.pi * phase X) * I)
  phase_window : ∀ {X : Obj}, InH X → X ≠ zero → ψ < phase X ∧ phase X ≤ ψ + 1

namespace HeartModel

variable (M : HeartModel.{u})

/-- The subobject criterion for stability in `𝓗`: every nonzero proper subobject has smaller
phase. -/
def StableIn (X : M.Obj) : Prop :=
  M.InH X ∧ X ≠ M.zero ∧
    ∀ A Q, M.Ses A X Q → A ≠ M.zero → Q ≠ M.zero → M.phase A < M.phase X

variable {M}

theorem phase_diff_lt {X Y : M.Obj} (hX : M.InH X) (hX0 : X ≠ M.zero) (hY : M.InH Y)
    (hY0 : Y ≠ M.zero) : -1 < M.phase X - M.phase Y ∧ M.phase X - M.phase Y < 1 := by
  have h1 := M.phase_window hX hX0
  have h2 := M.phase_window hY hY0
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The relation of `sum_phase_relation` for an exact sequence in `𝓗`. -/
theorem ses_relation {A X Q : M.Obj} (h : M.Ses A X Q) (hA : A ≠ M.zero) (hX : X ≠ M.zero)
    (hQ : Q ≠ M.zero) :
    ‖M.Z A‖ * Real.sin (Real.pi * (M.phase A - M.phase X)) +
      ‖M.Z Q‖ * Real.sin (Real.pi * (M.phase Q - M.phase X)) = 0 := by
  obtain ⟨hAH, hXH, hQH⟩ := M.ses_mem h
  apply sum_phase_relation
  rw [← (M.Z_polar hAH hA).2, ← (M.Z_polar hQH hQ).2, ← (M.Z_polar hXH hX).2, M.Z_add h]

/-- The phase of the middle term lies strictly between those of the outer terms when they
differ. -/
theorem phase_between {A X Q : M.Obj} (h : M.Ses A X Q) (hA : A ≠ M.zero) (hX : X ≠ M.zero)
    (hQ : Q ≠ M.zero) (hlt : M.phase A < M.phase Q) :
    M.phase A < M.phase X ∧ M.phase X < M.phase Q := by
  obtain ⟨hAH, hXH, hQH⟩ := M.ses_mem h
  have hrel := ses_relation h hA hX hQ
  have rA := (M.Z_polar hAH hA).1
  have rQ := (M.Z_polar hQH hQ).1
  have dA := phase_diff_lt hAH hA hXH hX
  have dQ := phase_diff_lt hQH hQ hXH hX
  constructor
  · by_contra hc
    have hc := not_lt.mp hc
    -- `φ(A) ≤ φ(X) < φ(Q)` would make both sines `≥ 0`, the second `> 0`
    have hQpos := sin_pi_pos (x := M.phase Q - M.phase X) (by linarith) dQ.2
    have hAnn : 0 ≤ Real.sin (Real.pi * (M.phase A - M.phase X)) := by
      rcases eq_or_lt_of_le hc with he | hlt'
      · rw [he, sub_self, mul_zero, Real.sin_zero]
      · exact (sin_pi_pos (by linarith) dA.2).le
    nlinarith [mul_pos rQ hQpos, mul_nonneg rA.le hAnn]
  · by_contra hc
    have hc := not_lt.mp hc
    have hAneg := sin_pi_neg (x := M.phase A - M.phase X) dA.1 (by linarith)
    have hQnp : Real.sin (Real.pi * (M.phase Q - M.phase X)) ≤ 0 := by
      rcases eq_or_lt_of_le hc with he | hlt'
      · rw [he, sub_self, mul_zero, Real.sin_zero]
      · exact (sin_pi_neg dQ.1 (by linarith)).le
    nlinarith [mul_neg_of_pos_of_neg rA hAneg, mul_nonpos_of_nonneg_of_nonpos rQ.le hQnp]

/-- If the outer terms have the same phase, so has the middle term. -/
theorem phase_eq_of_eq {A X Q : M.Obj} (h : M.Ses A X Q) (hA : A ≠ M.zero) (hX : X ≠ M.zero)
    (hQ : Q ≠ M.zero) (heq : M.phase A = M.phase Q) : M.phase X = M.phase A := by
  obtain ⟨hAH, hXH, hQH⟩ := M.ses_mem h
  have hrel := ses_relation h hA hX hQ
  rw [← heq] at hrel
  have rA := (M.Z_polar hAH hA).1
  have rQ := (M.Z_polar hQH hQ).1
  have dA := phase_diff_lt hAH hA hXH hX
  rcases lt_trichotomy (M.phase A - M.phase X) 0 with hn | hz | hp
  · have := sin_pi_neg dA.1 hn
    nlinarith
  · linarith
  · have := sin_pi_pos hp dA.2
    nlinarith

/-- The see-saw: if the quotient has larger phase than the middle term, the subobject has
smaller phase. -/
theorem seesaw {A X Q : M.Obj} (h : M.Ses A X Q) (hA : A ≠ M.zero) (hX : X ≠ M.zero)
    (hQ : Q ≠ M.zero) (hQX : M.phase X < M.phase Q) : M.phase A < M.phase X := by
  obtain ⟨hAH, hXH, hQH⟩ := M.ses_mem h
  have hrel := ses_relation h hA hX hQ
  have rA := (M.Z_polar hAH hA).1
  have rQ := (M.Z_polar hQH hQ).1
  have dA := phase_diff_lt hAH hA hXH hX
  have dQ := phase_diff_lt hQH hQ hXH hX
  have hQpos := sin_pi_pos (x := M.phase Q - M.phase X) (by linarith) dQ.2
  by_contra hc
  have hc := not_lt.mp hc
  have hAnn : 0 ≤ Real.sin (Real.pi * (M.phase A - M.phase X)) := by
    rcases eq_or_lt_of_le hc with he | hlt'
    · rw [← he, sub_self, mul_zero, Real.sin_zero]
    · exact (sin_pi_pos (by linarith) dA.2).le
  nlinarith [mul_pos rQ hQpos, mul_nonneg rA.le hAnn]

/-- A nonzero object with a nonzero proper subobject of its own phase is not stable in `𝓗`. -/
theorem not_stableIn_of_eq {A X Q : M.Obj} (h : M.Ses A X Q) (hA : A ≠ M.zero)
    (hX : X ≠ M.zero) (hQ : Q ≠ M.zero) (heq : M.phase A = M.phase Q) : ¬ M.StableIn X := by
  rintro ⟨-, -, hst⟩
  have := hst A Q h hA hQ
  rw [phase_eq_of_eq h hA hX hQ heq] at this
  exact lt_irrefl _ this

end HeartModel

/-! ### The glued heart of `⟨𝒪(-1), Ku(Y), 𝒪⟩` -/

open HeartModel

/-- The categorical inputs common to both objects: a heart `𝓗 = P(ψ, ψ+1]` with `ψ` in the set
`G` of `walls:lem:glued`, glued from the factor hearts of `⟨𝒪(-1), Ku(Y), 𝒪⟩`, with exact
projections (`walls:lem:glued`). The projections to `⟨𝒪(-1)⟩`, `Ku(Y)`, `⟨𝒪⟩` are `πL`, `πKu`,
`πR`, and `SesL`, `SesKu`, `SesR` are the exact sequences in the factor hearts (for `Ku(Y)`, in
`P_τ(ψ, ψ+1]`). -/
structure ThreeFactors (M : HeartModel.{u}) where
  /-- Membership in `Ku(Y)`. -/
  InKu : M.Obj → Prop
  /-- `HomZero X Y`: `Hom(X, Y) = 0`. -/
  HomZero : M.Obj → M.Obj → Prop
  πL : M.Obj → M.Obj
  πKu : M.Obj → M.Obj
  πR : M.Obj → M.Obj
  SesL : M.Obj → M.Obj → M.Obj → Prop
  SesKu : M.Obj → M.Obj → M.Obj → Prop
  SesR : M.Obj → M.Obj → M.Obj → Prop
  /-- The projections are exact on `𝓗`. -/
  exactL : ∀ {A X Q : M.Obj}, M.Ses A X Q → SesL (πL A) (πL X) (πL Q)
  exactKu : ∀ {A X Q : M.Obj}, M.Ses A X Q → SesKu (πKu A) (πKu X) (πKu Q)
  exactR : ∀ {A X Q : M.Obj}, M.Ses A X Q → SesR (πR A) (πR X) (πR Q)
  /-- An object of `𝓗` with vanishing outer components lies in `Ku(Y)`. -/
  mem_Ku : ∀ {A : M.Obj}, M.InH A → πL A = M.zero → πR A = M.zero → InKu A
  /-- An object of `Ku(Y)` is its own `Ku`-component. -/
  πKu_of_Ku : ∀ {A : M.Obj}, InKu A → πKu A = A
  /-- In a factor heart the only subobject and quotient of `0` are `0`. -/
  sesL_zero : ∀ {A Q : M.Obj}, SesL A M.zero Q → A = M.zero ∧ Q = M.zero
  sesR_zero : ∀ {A Q : M.Obj}, SesR A M.zero Q → A = M.zero ∧ Q = M.zero
  /-- A nonzero quotient map, resp. a nonzero inclusion, is a nonzero morphism. -/
  hom_epi : ∀ {A X Q : M.Obj}, M.Ses A X Q → Q ≠ M.zero → ¬ HomZero X Q
  hom_mono : ∀ {A X Q : M.Obj}, M.Ses A X Q → A ≠ M.zero → ¬ HomZero A X

/-- The inputs for `X = Ω_{ℙ⁴}(1)|_Y[m-2]`, with `S = B_b[m-1]` and `P = 𝒪(-1)[m]`. -/
structure OmegaInputs (M : HeartModel.{u}) (F : ThreeFactors M) (X S P : M.Obj) where
  /-- The mutation identity `Ω_{ℙ⁴}(1)|_Y[m-2] = R_Ku 𝒪(-1)[m]` and its projection triangle
  `B_b[m-1] → X → 𝒪(-1)[m]`, whose outer terms lie in `𝓗` (`omega_window`): an exact sequence in
  `𝓗`. -/
  ses : M.Ses S X P
  S_ne : S ≠ M.zero
  P_ne : P ≠ M.zero
  X_ne : X ≠ M.zero
  /-- The components of `X`: `𝒪(-1)[m]`, `B_b[m-1]` and `0`. -/
  compL : F.πL X = P
  compKu : F.πKu X = S
  compR : F.πR X = M.zero
  /-- `𝒪(-1)[m]` is simple in the heart of `⟨𝒪(-1)⟩`, which is equivalent to finite-dimensional
  vector spaces. -/
  simpleL : ∀ {A Q : M.Obj}, F.SesL A P Q → A = M.zero ∨ Q = M.zero
  /-- `Hom(R_Ku 𝒪(-1), Ku(Y)) = 0`. -/
  orth : ∀ {Q : M.Obj}, F.InKu Q → F.HomZero X Q
  /-- `B_b` is `τ`-semistable: a nonzero subobject of `B_b[m-1]` in `P_τ(ψ, ψ+1]` has phase at
  most `φ(B_b[m-1])`. -/
  semistable : ∀ {A Q : M.Obj}, F.SesKu A S Q → A ≠ M.zero → M.phase A ≤ M.phase S

/-- The inputs for `X = T_{ℙ⁴}(-2)|_Y[2]`, with `P = 𝒪` and `S = B_a[1]`. -/
structure TangentInputs (M : HeartModel.{u}) (F : ThreeFactors M) (X S P : M.Obj) where
  /-- The mutation identity `T_{ℙ⁴}(-2)|_Y[2] = L_Ku 𝒪` and its projection triangle
  `𝒪 → X → B_a[1]`, whose outer terms lie in `𝓗` (`tangent_window`). -/
  ses : M.Ses P X S
  S_ne : S ≠ M.zero
  P_ne : P ≠ M.zero
  X_ne : X ≠ M.zero
  /-- The components of `X`: `0`, `B_a[1]` and `𝒪`. -/
  compL : F.πL X = M.zero
  compKu : F.πKu X = S
  compR : F.πR X = P
  /-- `𝒪` is simple in the heart of `⟨𝒪⟩`. -/
  simpleR : ∀ {A Q : M.Obj}, F.SesR A P Q → A = M.zero ∨ Q = M.zero
  /-- `Hom(Ku(Y), L_Ku 𝒪) = 0`. -/
  orth : ∀ {A : M.Obj}, F.InKu A → F.HomZero A X
  /-- `B_a` is `τ`-semistable: a nonzero quotient of `B_a[1]` in `P_τ(ψ, ψ+1]` has phase at
  least `φ(B_a[1])`. -/
  semistable : ∀ {A Q : M.Obj}, F.SesKu A S Q → Q ≠ M.zero → M.phase S ≤ M.phase Q

variable {M : HeartModel.{u}} {F : ThreeFactors M} {X S P : M.Obj}

/-- **`walls:lem:hearts`(4), the subobject exclusion.** If `φ(B_b[m-1]) < φ(𝒪(-1)[m])`, every
nonzero proper subobject of `Ω_{ℙ⁴}(1)|_Y[m-2]` in `𝓗` has smaller phase: a subobject carrying
the component `𝒪(-1)[m]` has a quotient in `Ku(Y)`, which `Hom(X, Ku(Y)) = 0` excludes; any other
lies in `Ku(Y)`, is a subobject of `B_b[m-1]`, and has phase at most `φ(B_b[m-1]) < φ(X)`. -/
theorem omega_stable (D : OmegaInputs M F X S P) (hlt : M.phase S < M.phase P) :
    M.StableIn X := by
  refine ⟨(M.ses_mem D.ses).2.1, D.X_ne, ?_⟩
  intro A Q h hA hQ
  have hSX := (phase_between D.ses D.S_ne D.X_ne D.P_ne hlt).1
  have hL := F.exactL h
  rw [D.compL] at hL
  have hR := F.exactR h
  rw [D.compR] at hR
  obtain ⟨hRA, hRQ⟩ := F.sesR_zero hR
  obtain ⟨hAH, -, hQH⟩ := M.ses_mem h
  rcases D.simpleL hL with hLA | hLQ
  · have hAKu := F.mem_Ku hAH hLA hRA
    have hK := F.exactKu h
    rw [F.πKu_of_Ku hAKu, D.compKu] at hK
    exact lt_of_le_of_lt (D.semistable hK hA) hSX
  · exact absurd (D.orth (F.mem_Ku hQH hLQ hRQ)) (F.hom_epi h hQ)

/-- **`walls:lem:hearts`(3), the subobject exclusion.** If `φ(𝒪) < φ(B_a[1])`, every nonzero
proper subobject of `T_{ℙ⁴}(-2)|_Y[2]` in `𝓗` has smaller phase: a subobject in `Ku(Y)` is zero,
as `Hom(Ku(Y), X) = 0`; otherwise the quotient lies in `Ku(Y)`, is a quotient of `B_a[1]`, and has
phase at least `φ(B_a[1]) > φ(X)`. -/
theorem tangent_stable (D : TangentInputs M F X S P) (hlt : M.phase P < M.phase S) :
    M.StableIn X := by
  refine ⟨(M.ses_mem D.ses).2.1, D.X_ne, ?_⟩
  intro A Q h hA hQ
  have hXS := (phase_between D.ses D.P_ne D.X_ne D.S_ne hlt).2
  have hL := F.exactL h
  rw [D.compL] at hL
  obtain ⟨hLA, hLQ⟩ := F.sesL_zero hL
  have hR := F.exactR h
  rw [D.compR] at hR
  obtain ⟨hAH, -, hQH⟩ := M.ses_mem h
  rcases D.simpleR hR with hRA | hRQ
  · exact absurd (D.orth (F.mem_Ku hAH hLA hRA)) (F.hom_mono h hA)
  · have hQKu := F.mem_Ku hQH hLQ hRQ
    have hK := F.exactKu h
    rw [F.πKu_of_Ku hQKu, D.compKu] at hK
    exact seesaw h hA D.X_ne hQ (lt_of_lt_of_le hXS (D.semistable hK hQ))

/-- **`walls:lem:hearts`(4).** In a glued heart containing `𝒪(-1)[m]`, with
`φ(B_b[m-1]) = β + m - 1` and `φ(𝒪(-1)[m]) = b + m`, `Ω_{ℙ⁴}(1)|_Y[m-2]` is stable in `𝓗`
wherever `g_b = β - b < 1`. -/
theorem omega_stable_of_gap (D : OmegaInputs M F X S P) {b β : ℝ} {m : ℤ}
    (hS : M.phase S = β + m - 1) (hP : M.phase P = b + m) (hgb : β - b < 1) : M.StableIn X :=
  omega_stable D (by rw [hS, hP]; linarith)

/-- **`walls:lem:hearts`(3).** With `φ(𝒪) = a` and `φ(B_a[1]) = α + 1`,
`T_{ℙ⁴}(-2)|_Y[2]` is stable in `𝓗` wherever `g_a = a - α < 1`. -/
theorem tangent_stable_of_gap (D : TangentInputs M F X S P) {a α : ℝ}
    (hP : M.phase P = a) (hS : M.phase S = α + 1) (hga : a - α < 1) : M.StableIn X :=
  tangent_stable D (by rw [hS, hP]; linarith)

/-- At `g_b = 1` the sub `B_b[m-1]` of the projection triangle has the phase of
`Ω_{ℙ⁴}(1)|_Y[m-2]` (when both outer terms lie in `𝓗`), so the object is not stable. -/
theorem omega_not_stable_at_wall (D : OmegaInputs M F X S P) {b β : ℝ} {m : ℤ}
    (hS : M.phase S = β + m - 1) (hP : M.phase P = b + m) (hgb : β - b = 1) :
    ¬ M.StableIn X :=
  not_stableIn_of_eq D.ses D.S_ne D.X_ne D.P_ne (by rw [hS, hP]; linarith)

/-- At `g_a = 1` the sub `𝒪` of the projection triangle has the phase of `T_{ℙ⁴}(-2)|_Y[2]`. -/
theorem tangent_not_stable_at_wall (D : TangentInputs M F X S P) {a α : ℝ}
    (hP : M.phase P = a) (hS : M.phase S = α + 1) (hga : a - α = 1) : ¬ M.StableIn X :=
  not_stableIn_of_eq D.ses D.P_ne D.X_ne D.S_ne (by rw [hS, hP]; linarith)

end K3Atoms.WallsOmegaStable
