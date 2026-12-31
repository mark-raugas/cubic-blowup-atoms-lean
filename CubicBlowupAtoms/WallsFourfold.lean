/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.WallsBeforeEntry
public import CubicBlowupAtoms.G4OMinusOne
public import CubicBlowupAtoms.KrzPlane

/-!
# The natural paths of the cubic fourfold: projections, geometric conditions, the canonical path

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", the natural
paths of the cubic fourfold (labels `wallsX:`): Lemmas `wallsX:lem:signs`, `wallsX:lem:tau` and
`wallsX:lem:from-tstar`, Theorem `wallsX:thm:proj`, Propositions `wallsX:prop:geometric`,
`wallsX:prop:persist`, `wallsX:prop:direct`, `wallsX:prop:canonical`, Theorem `wallsX:thm:reach` and
Remark `wallsX:rem:lifts`. Points to note:

* in `wallsX:thm:proj`(3) the type `k = 3` is excluded because the quotient then has the real
  charge `9 − c`, which must be negative (`SubClass.q_zero`, `types_R`);
* `𝒪(−1)[4]` and the skyscrapers are stable by the weak form (i′) of `lem:glued-geometric`
  (`stable_F_of_K`, `stable_Ox_of_K`, through `G4OMinusOne.glued_geometric_weak`);
* the two gap inequalities of `wallsX:prop:persist` are frame-invariant (`gap_frame_invariant`),
  and the other three move to the lifted phases, where they persist from `t_*` on
  (`lower_persists`, `upper_persists`, `gap_persists`);
* only the sum of the integers modulo `3` is independent of the lift of the frame
  (`sum_shift`, `sum_mod_three`);
* no hypothesis on planes: the stability of `K^x` is `prop:Kx-stable` (`CubicBlowupAtoms.KrzPlane`),
  and it enters only as the phase bound of `stable_Ox_of_K`.

The class and phase arithmetic, the integer conditions, the irrationality of the slope ratio
(from Niven's theorem in Mathlib), the density of the forward orbits and the arithmetic of the
canonical path at `2°, 3°, 5°, 7°` are proved outright. The categorical inputs (the six-term
sequence of `Coh⁻¹`-cohomology, the sheaf facts of [BLMS] on `(ℙ³, 𝓑₀)`, the glued hearts of
[CP], the error bounds of the paper) enter as fields of hypothesis structures; the paper's
conclusions are derived from them.

## Main results

**Charges and types** (`wallsX:thm:proj`). The charge of a class is `Z_α = c + ik𝖸`.
* `zc`, `ph`, `zc_uhp`, `cross`, `arg_lt_iff`, `arg_le_iff`: `arg(c + ik𝖸) < arg(c' + ik'𝖸) ↔
  c'k < ck'` in `ℍ`; `Zku_int` (`c = 3x`, `k = 2y − x` for the class `xλ₁ + yλ₂`);
* `SubClass`: the class of a nonzero subobject with nonzero quotient in `𝒜_α`;
* `types_J0`, `types_iotaO`, `types_R`, `types_R'`: the destabilising types
  `{(1,−5), (1,−7), (2,−8)}`, `c = −1` with `k ∈ {1, 3, 5}`, and `{(1,1), (2,2), (2,4)}` once
  `(2, 0)` is excluded;
* `split_J0`, `split_iotaO`, `split_R`: for an `A₂`-split cubic (`c ∈ 3ℤ`) no subobject has larger
  phase (`wallsX:thm:proj`(4));
* `arg_re_pos`, `arg_re_neg`, `ph_m7`, `ph_m1`, `ph_m9`, `ph_p1`, `ph_p7`, `ph_p9`, `ph_half`: the
  phases `1 − ε′`, `1 − arctan(𝖸)/π = ½ + arctan(1/𝖸)/π`, `1 − ε`, `arctan(𝖸)/π`, `ε′`, `ε`, `½`;
* `window_J0`, `window_iotaO`, `window_R`: the two-sided Harder–Narasimhan windows, from the first
  and the last factor;
* `eps_bounds`, `s0_le`, `s0_split`: `s₀ ≤ 2 − ε′`, and `s₀ = 2 − ε` for `A₂`-split cubics.

**Sheaf arithmetic.** `SignData` with `sub_ge`, `quot_le`, `quot_neg`, `sub_nonneg`
(`wallsX:lem:signs`), `half_lt_ph_iff`; `NTInputs` with `ch1_N1`, `ch1_N2`, `ch1_NT`
(`ch₁(N_T) = 1`); `R20Inputs.false` (no subobject of `R` of type `(2, 0)`, every smooth `X`).

**The frame of `τ = Φ^*σ_α`.** `class_O2`, `class_Ox`, `class_Kx`, `Phi_lam`:
`[𝒪(2)] + 15[𝒪] = [𝒪(−1)] + 6[𝒪(1)] + 3λ₁`, `[𝒪_x] + 5[𝒪] = [𝒪(1)] + [𝒪(−1)] + 2λ₁ + λ₂`,
`[K^x] = λ₂ − λ₁`, `Φλ₁ = −λ₁ − λ₂`, `Φλ₂ = λ₁`; `Ztau_lam`, `W2_eq`, `Wx_eq`, `ZKx_eq`.

**Criterion (K)** (`wallsX:prop:geometric`). `KConds`, `KConds.phases`; `arg_combo_ge`;
`PhaseInputs`, `stable_of_phaseInputs`; `stable_F_of_K`, `stable_Ox_of_K`.

**Staying glued** (`wallsX:prop:persist`). `gpsi_of_persist`, `persist_redundant`;
`gap_frame_invariant`, `pside_lower`, `pside_upper`; `PhaseTrack`, `lower_persists`,
`upper_persists`, `gap_persists`.

**The integers.** `sum_c_zero`, `sum_u`, `sum_integers` (`Σn = 1`), `sum_shift`,
`sum_mod_three`, `not_shift_of_sum_one`.

**Existence of the times** (`wallsX:thm:reach`, `wallsX:rem:lifts`(iii)).
`sin_two_pi_div_three`, `cos_two_pi_div_three`, `c_ratio`, `ratio_rat_iff`,
`irrational_ratio_iff`, `tan_not_mem` (Niven), `irrational_of_rat_angle`; `step_up`,
`forward_orbit`, `flow_hits`, `reach_times`.

**Thin inequalities.** `im_conj_sub_real`, `arg_lt_of_im_pos`.

**`wallsX:prop:direct`.** `im_rot`, `phase_gt_of_im_pos`, `im_rot_pos`, `DirectQuotient`,
`DirectQuotient.im_pos`, `DirectQuotient.phase_gt`.

**The canonical path** (`wallsX:prop:canonical`). `CanonicalInputs`, `CanonicalInputs.gap_gt`,
`CanonicalInputs.no_join`; `rate_eq`, `rate_lower`, `rate_gt`, `rate_2`, `rate_3`, `rate_5`,
`rate_7`, `canonical_no_join` (`θ ∈ {2°, 3°, 5°, 7°}`).

## Implementation notes

Phases of the heart `𝒜_α` are arguments in `(0, π]` (`GluedGeometric.UHP`); `ph Y k c` is the
phase `arg(c + ik𝖸)/π`, the argument `Y` standing for the constant `𝖸 = 2α² + 7/8`. A
Harder–Narasimhan filtration enters through its first factor (the object itself or a subobject
of larger phase) and its last factor (the object or a quotient of smaller phase).
The frame phases `p_k = (f^τ_t)^{-1}(P_k − θ/π)` are modelled by a strictly
increasing `f` with `f(x + 1) = f(x) + 1` and a uniform bound `|f_t − f_∞| ≤ η(t)`. The
ball-arithmetic certificates (the values `ĝ(T′) < 0`, the error bounds at `t_*`) and the
asymptotic lemmas `lem:exc-error`, `lem:atom-error`, `lem:phase-error` are hypotheses. Not
formalized: the uniqueness of a condition glued up to rotation ([CP, Prop. 2.2(3)]), the
subobject part of `wallsX:prop:direct`, and the leading-order asymptotics of `wallsX:lem:frame`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", `subsec:G4`,
  `walls:subsec:X`; Lemmas `lem:G4-rank`, `lem:G4-sheaf`, `lem:G4-images`, `lem:G4-slopes`,
  `lem:glued-geometric`, Remark `rem:glued-geometric-weak`, Propositions `prop:G4-bounds`,
  `prop:G4-glue`, `prop:Kx-stable`, Corollary `cor:fourfold-natural`.
* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839: Rem. 8.4, Prop. 9.3, Prop. 9.10.
* [CP] Collins–Polishchuk, arXiv:0902.0323: Lemma 2.1, Prop. 2.2(3), Thm. 3.6.
* I. Niven, *Irrational numbers*, Carus Math. Monographs 11 (1956), Cor. 3.12
  (Mathlib `niven`).
-/

@[expose] public section

namespace K3Atoms.WallsFourfold

open ComplexConjugate Real

section Charges

open Complex

/-! ### Charges of the heart `𝒜_α` -/

/-- The charge `Z_α(E) = c + ik𝖸` of a class with `k = −rk Ξ(E)/4`, `c = ch₁(ΞE)`. -/
def zc (Y : ℝ) (k c : ℤ) : ℂ := ⟨c, k * Y⟩

/-- The phase `arg(c + ik𝖸)/π`. -/
noncomputable def ph (Y : ℝ) (k c : ℤ) : ℝ := (zc Y k c).arg / π

theorem zc_uhp {Y : ℝ} (hY : 0 < Y) {k c : ℤ} (hk : 0 ≤ k) (hk0 : k = 0 → c < 0) :
    GluedGeometric.UHP (zc Y k c) := by
  rcases hk.lt_or_eq with h | h
  · left
    have : (0 : ℝ) < k := by exact_mod_cast h
    simp only [zc]; positivity
  · right
    subst h
    exact ⟨by simp [zc], by simpa [zc] using hk0 rfl⟩

theorem cross (Y : ℝ) (k c k' c' : ℤ) :
    (conj (zc Y k c) * zc Y k' c').im = Y * (c * k' - c' * k) := by
  simp only [zc, mul_im, conj_re, conj_im]; ring

/-- **Comparison of phases**: `arg(c + ik𝖸) < arg(c' + ik'𝖸)` iff `c'k < ck'`. -/
theorem arg_lt_iff {Y : ℝ} (hY : 0 < Y) {k c k' c' : ℤ} (h1 : GluedGeometric.UHP (zc Y k c))
    (h2 : GluedGeometric.UHP (zc Y k' c')) :
    (zc Y k c).arg < (zc Y k' c').arg ↔ c' * k < c * k' := by
  rw [GluedGeometric.arg_lt_arg_iff h1 h2, cross]
  constructor
  · intro h
    have : (0 : ℝ) < c * k' - c' * k := pos_of_mul_pos_right h hY.le
    have : ((c' * k : ℤ) : ℝ) < ((c * k' : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((c' * k : ℤ) : ℝ) < ((c * k' : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    exact mul_pos hY (by linarith)

theorem arg_le_iff {Y : ℝ} (hY : 0 < Y) {k c k' c' : ℤ} (h1 : GluedGeometric.UHP (zc Y k c))
    (h2 : GluedGeometric.UHP (zc Y k' c')) :
    (zc Y k c).arg ≤ (zc Y k' c').arg ↔ c' * k ≤ c * k' := by
  rw [← not_lt, arg_lt_iff hY h2 h1, not_lt]

theorem ph_lt_iff_arg {Y : ℝ} {k c k' c' : ℤ} :
    ph Y k c < ph Y k' c' ↔ (zc Y k c).arg < (zc Y k' c').arg :=
  div_lt_div_iff_of_pos_right pi_pos

theorem ph_le_iff_arg {Y : ℝ} {k c k' c' : ℤ} :
    ph Y k c ≤ ph Y k' c' ↔ (zc Y k c).arg ≤ (zc Y k' c').arg :=
  div_le_div_iff_of_pos_right pi_pos

/-- In classes: `Z_α(xλ₁ + yλ₂) = 3x + i(2y − x)𝖸`, so `c = 3x` and `k = 2y − x`. -/
theorem Zku_int (α : ℝ) (x y : ℤ) :
    G4Classes.Zku α x y = zc (G4Classes.Yα α) (2 * y - x) (3 * x) := by
  simp only [G4Classes.Zku, zc]; push_cast; rfl

/-! ### The destabilising types (`wallsX:thm:proj`(1)–(3)) -/

/-- `(k, c)` is the class of a nonzero subobject, with nonzero quotient, of an object of class
`(kE, cE)` in `𝒜_α`: both classes lie in `ℍ` (phases in `(0, 1]`; `k ≥ 0`, and `c < 0` when
`k = 0`), and `c ≡ k (mod 2)` (`lem:G4-rank`(2)). -/
structure SubClass (kE cE k c : ℤ) : Prop where
  k_nonneg : 0 ≤ k
  k_zero : k = 0 → c < 0
  q_nonneg : 0 ≤ kE - k
  /-- a quotient with `k'' = 0` has real charge `cE − c`, which is negative. -/
  q_zero : kE - k = 0 → cE - c < 0
  parity : (c - k) % 2 = 0

theorem SubClass.uhp {kE cE k c : ℤ} {Y : ℝ} (hY : 0 < Y) (S : SubClass kE cE k c) :
    GluedGeometric.UHP (zc Y k c) := zc_uhp hY S.k_nonneg S.k_zero

theorem SubClass.uhp_quot {kE cE k c : ℤ} {Y : ℝ} (hY : 0 < Y) (S : SubClass kE cE k c) :
    GluedGeometric.UHP (zc Y (kE - k) (cE - c)) := zc_uhp hY S.q_nonneg S.q_zero

/-- **`wallsX:thm:proj`(1), the types.** For `J₀[1]` (`Z_α = −9 + 3i𝖸`): a subobject with
`k ≥ 1` (no subobject of phase `1`, `prop:G4-bounds`(a)) and `c > −9` (quotients have `c < 0`,
`wallsX:lem:signs`(2)) of larger phase (`c < −3k`) has type `(1, −5)`, `(1, −7)` or `(2, −8)`. -/
theorem types_J0 {k c : ℤ} (S : SubClass 3 (-9) k c) (hk : 1 ≤ k) (hc : -9 < c)
    (h : c * 3 < -9 * k) : (k = 1 ∧ c = -5) ∨ (k = 1 ∧ c = -7) ∨ (k = 2 ∧ c = -8) := by
  have := S.q_nonneg; have := S.parity; omega

/-- **`wallsX:thm:proj`(2), the types.** For `ι^!𝒪` (`Z_α = 6i𝖸`): a subobject with `c ≥ −1`
of phase larger than `½` has `c = −1` and `k ∈ {1, 3, 5}`. -/
theorem types_iotaO {k c : ℤ} (S : SubClass 6 0 k c) (hc : -1 ≤ c) (h : c * 6 < 0 * k) :
    c = -1 ∧ (k = 1 ∨ k = 3 ∨ k = 5) := by
  have := S.q_nonneg; have := S.parity; have := S.q_zero; have := S.k_nonneg; omega

/-- **`wallsX:thm:proj`(3), the types.** For `R = 𝖮ι^!𝒪[−1]` (`Z_α = 9 + 3i𝖸`): a subobject
with `c ≥ 0` of larger phase (`c < 3k`) has type `(1,1)`, `(2,0)`, `(2,2)` or `(2,4)`. The type
`k = 3` does not occur: its quotient has the real charge `9 − c < 0`, so `c > 9`. -/
theorem types_R {k c : ℤ} (S : SubClass 3 9 k c) (hc : 0 ≤ c) (h : c * 3 < 9 * k) :
    (k = 1 ∧ c = 1) ∨ (k = 2 ∧ c = 0) ∨ (k = 2 ∧ c = 2) ∨ (k = 2 ∧ c = 4) := by
  have := S.q_nonneg; have := S.parity; have := S.q_zero; have := S.k_zero; omega

/-- `types_R` with the type `(2, 0)` excluded (`R20Inputs.false`). -/
theorem types_R' {k c : ℤ} (S : SubClass 3 9 k c) (hc : 0 ≤ c) (h : c * 3 < 9 * k)
    (h20 : ¬ (k = 2 ∧ c = 0)) : (k = 1 ∧ c = 1) ∨ (k = 2 ∧ c = 2) ∨ (k = 2 ∧ c = 4) := by
  rcases types_R S hc h with h | h | h | h
  · exact Or.inl h
  · exact absurd h h20
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### `A₂`-split cubics (`wallsX:thm:proj`(4)) -/

/-- **`wallsX:thm:proj`(4) for `J₀[1]`.** If `c ∈ 3ℤ` (an `A₂`-split cubic), no subobject has
larger phase: `J₀[1]` is semistable. -/
theorem split_J0 {Y : ℝ} (hY : 0 < Y) {k c : ℤ} (S : SubClass 3 (-9) k c) (hk : 1 ≤ k)
    (hc : -9 < c) (h3 : 3 ∣ c) : (zc Y k c).arg ≤ (zc Y 3 (-9)).arg := by
  rw [arg_le_iff hY (S.uhp hY) (zc_uhp hY (by norm_num) (by norm_num))]
  by_contra hlt
  rcases types_J0 S hk hc (by omega) with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- **`wallsX:thm:proj`(4) for `ι^!𝒪`.** -/
theorem split_iotaO {Y : ℝ} (hY : 0 < Y) {k c : ℤ} (S : SubClass 6 0 k c) (hc : -1 ≤ c)
    (h3 : 3 ∣ c) : (zc Y k c).arg ≤ (zc Y 6 0).arg := by
  rw [arg_le_iff hY (S.uhp hY) (zc_uhp hY (by norm_num) (by norm_num))]
  by_contra hlt
  obtain ⟨rfl, -⟩ := types_iotaO S hc (by omega)
  omega

/-- **`wallsX:thm:proj`(4) for `R`**, using the exclusion of `(2, 0)`, which holds on every
smooth cubic fourfold. -/
theorem split_R {Y : ℝ} (hY : 0 < Y) {k c : ℤ} (S : SubClass 3 9 k c) (hc : 0 ≤ c)
    (h20 : ¬ (k = 2 ∧ c = 0)) (h3 : 3 ∣ c) : (zc Y k c).arg ≤ (zc Y 3 9).arg := by
  rw [arg_le_iff hY (S.uhp hY) (zc_uhp hY (by norm_num) (by norm_num))]
  by_contra hlt
  rcases types_R' S hc (by omega) h20 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-! ### Explicit phases -/

theorem arg_re_pos {a b : ℝ} (ha : 0 < a) : (⟨a, b⟩ : ℂ).arg = Real.arctan (b / a) := by
  have h := Complex.tan_arg (⟨a, b⟩ : ℂ)
  have hlt : |(⟨a, b⟩ : ℂ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  rw [abs_lt] at hlt
  rw [← h, Real.arctan_tan hlt.1 hlt.2]

theorem arg_re_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⟨-a, b⟩ : ℂ).arg = π - Real.arctan (b / a) := by
  have hw : (⟨-a, b⟩ : ℂ) = -conj (⟨a, b⟩ : ℂ) := by apply Complex.ext <;> simp
  have hc : (conj (⟨a, b⟩ : ℂ)).im < 0 := by simp [hb]
  have hne : (⟨a, b⟩ : ℂ).arg ≠ π := by
    rw [arg_re_pos ha]
    exact ((Real.arctan_lt_pi_div_two _).trans (by linarith [pi_pos])).ne
  rw [hw, Complex.arg_neg_eq_arg_add_pi_of_im_neg hc, Complex.arg_conj]
  simp only [hne, ↓reduceIte]
  rw [arg_re_pos ha]
  ring

theorem zc_eq (Y : ℝ) (k c : ℤ) : zc Y k c = ⟨(c : ℝ), (k : ℝ) * Y⟩ := rfl

/-- `φ(−7 + i𝖸) = 1 − ε′`, `ε′ = Real.arctan(𝖸/7)/π`. -/
theorem ph_m7 {Y : ℝ} (hY : 0 < Y) : ph Y 1 (-7) = 1 - Real.arctan (Y / 7) / π := by
  rw [ph, zc_eq, show ((-7 : ℤ) : ℝ) = -7 by norm_num, Int.cast_one, one_mul,
    arg_re_neg (by norm_num) hY]
  field_simp

/-- `φ(−1 + i𝖸) = 1 − Real.arctan(𝖸)/π = ½ + Real.arctan(1/𝖸)/π`. -/
theorem ph_m1 {Y : ℝ} (hY : 0 < Y) :
    ph Y 1 (-1) = 1 - Real.arctan Y / π ∧ ph Y 1 (-1) = 1 / 2 + Real.arctan (1 / Y) / π := by
  have h : ph Y 1 (-1) = 1 - Real.arctan Y / π := by
    rw [ph, zc_eq, show ((-1 : ℤ) : ℝ) = -1 by norm_num, Int.cast_one, one_mul,
      arg_re_neg (by norm_num) hY, div_one]
    field_simp
  refine ⟨h, ?_⟩
  rw [h, show (1 : ℝ) / Y = Y⁻¹ from one_div Y, Real.arctan_inv_of_pos hY]
  field_simp; ring

/-- `φ(−9 + 3i𝖸) = 1 − ε`, `ε = Real.arctan(𝖸/3)/π`: the phase of `J₀[1]`. -/
theorem ph_m9 {Y : ℝ} (hY : 0 < Y) : ph Y 3 (-9) = 1 - Real.arctan (Y / 3) / π := by
  rw [ph, zc_eq, show ((-9 : ℤ) : ℝ) = -9 by norm_num,
    arg_re_neg (by norm_num) (by positivity : (0 : ℝ) < ((3 : ℤ) : ℝ) * Y)]
  rw [show ((3 : ℤ) : ℝ) * Y / 9 = Y / 3 by push_cast; ring]
  field_simp

/-- `φ(1 + i𝖸) = Real.arctan(𝖸)/π = ½ − Real.arctan(1/𝖸)/π`. -/
theorem ph_p1 {Y : ℝ} (hY : 0 < Y) :
    ph Y 1 1 = Real.arctan Y / π ∧ ph Y 1 1 = 1 / 2 - Real.arctan (1 / Y) / π := by
  have h : ph Y 1 1 = Real.arctan Y / π := by
    rw [ph, zc_eq, Int.cast_one, one_mul, arg_re_pos one_pos, div_one]
  refine ⟨h, ?_⟩
  rw [h, show (1 : ℝ) / Y = Y⁻¹ from one_div Y, Real.arctan_inv_of_pos hY]
  field_simp; ring

/-- `φ(7 + i𝖸) = ε′`. -/
theorem ph_p7 {Y : ℝ} : ph Y 1 7 = Real.arctan (Y / 7) / π := by
  rw [ph, zc_eq, Int.cast_one, one_mul, show ((7 : ℤ) : ℝ) = 7 by norm_num,
    arg_re_pos (by norm_num)]

/-- `φ(9 + 3i𝖸) = ε`: the phase of `R`. -/
theorem ph_p9 {Y : ℝ} : ph Y 3 9 = Real.arctan (Y / 3) / π := by
  rw [ph, zc_eq, show ((9 : ℤ) : ℝ) = 9 by norm_num, arg_re_pos (by norm_num)]
  congr 2; push_cast; ring

/-- `φ(6i𝖸) = ½`: the phase of `ι^!𝒪`. -/
theorem ph_half {Y : ℝ} (hY : 0 < Y) : ph Y 6 0 = 1 / 2 := by
  rw [ph, zc_eq, Int.cast_zero]
  have : (⟨0, ((6 : ℤ) : ℝ) * Y⟩ : ℂ).arg = π / 2 := by
    rw [Complex.arg_eq_pi_div_two_iff]; simp; positivity
  rw [this]; field_simp

/-! ### The Harder–Narasimhan windows -/

/-- **`wallsX:thm:proj`(1), the window.** If the first Harder–Narasimhan factor of `J₀[1]` is
`J₀[1]` or a subobject of larger phase, and the last is `J₀[1]` or a quotient of smaller phase,
then `1 − Real.arctan(𝖸)/π ≤ φ⁻` and `φ⁺ ≤ 1 − ε′`. -/
theorem window_J0 {Y : ℝ} (hY : 0 < Y) {φp φm : ℝ}
    (htop : φp = ph Y 3 (-9) ∨ ∃ k c, SubClass 3 (-9) k c ∧ 1 ≤ k ∧ -9 < c ∧
      ph Y 3 (-9) < ph Y k c ∧ φp = ph Y k c)
    (hbot : φm = ph Y 3 (-9) ∨ ∃ k c, SubClass 3 (-9) k c ∧ 1 ≤ k ∧ -9 < c ∧
      ph Y (3 - k) (-9 - c) < ph Y 3 (-9) ∧ φm = ph Y (3 - k) (-9 - c)) :
    1 - Real.arctan Y / π ≤ φm ∧ φp ≤ 1 - Real.arctan (Y / 7) / π := by
  have hE := zc_uhp hY (k := 3) (c := -9) (by norm_num) (by norm_num)
  have h7 := zc_uhp hY (k := 1) (c := -7) (by norm_num) (by norm_num)
  have h1 := zc_uhp hY (k := 1) (c := -1) (by norm_num) (by norm_num)
  constructor
  · rw [← (ph_m1 hY).1]
    rcases hbot with rfl | ⟨k, c, S, hk, hc, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY h1 hE]; norm_num
    · rw [ph_le_iff_arg, arg_le_iff hY h1 (S.uhp_quot hY)]
      have := S.parity; have := S.q_nonneg; omega
  · rw [← ph_m7 hY]
    rcases htop with rfl | ⟨k, c, S, hk, hc, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY hE h7]; norm_num
    · rw [ph_lt_iff_arg, arg_lt_iff hY hE (S.uhp hY)] at hlt
      rw [ph_le_iff_arg, arg_le_iff hY (S.uhp hY) h7]
      rcases types_J0 S hk hc hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **`wallsX:thm:proj`(2), the window.** Subobjects of `ι^!𝒪` have `c ≥ −1` and quotients
`c ≤ 1` (`wallsX:lem:signs`(1) with `ch₁(N_T) = 1`); so `φ⁻ ≥ ½ − Real.arctan(1/𝖸)/π` and
`φ⁺ ≤ ½ + Real.arctan(1/𝖸)/π`. -/
theorem window_iotaO {Y : ℝ} (hY : 0 < Y) {φp φm : ℝ}
    (htop : φp = ph Y 6 0 ∨ ∃ k c, SubClass 6 0 k c ∧ -1 ≤ c ∧ ph Y 6 0 < ph Y k c ∧
      φp = ph Y k c)
    (hbot : φm = ph Y 6 0 ∨ ∃ k c, SubClass 6 0 k c ∧ -c ≤ 1 ∧ ph Y (6 - k) (0 - c) < ph Y 6 0 ∧
      φm = ph Y (6 - k) (0 - c)) :
    1 / 2 - Real.arctan (1 / Y) / π ≤ φm ∧ φp ≤ 1 / 2 + Real.arctan (1 / Y) / π := by
  have hE := zc_uhp hY (k := 6) (c := 0) (by norm_num) (by norm_num)
  have hm1 := zc_uhp hY (k := 1) (c := -1) (by norm_num) (by norm_num)
  have hp1 := zc_uhp hY (k := 1) (c := 1) (by norm_num) (by norm_num)
  constructor
  · rw [← (ph_p1 hY).2]
    rcases hbot with rfl | ⟨k, c, S, hc, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY hp1 hE]; norm_num
    · rw [ph_le_iff_arg, arg_le_iff hY hp1 (S.uhp_quot hY)]
      have := S.q_nonneg; have := S.q_zero; have := S.parity; omega
  · rw [← (ph_m1 hY).2]
    rcases htop with rfl | ⟨k, c, S, hc, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY hE hm1]; norm_num
    · rw [ph_lt_iff_arg, arg_lt_iff hY hE (S.uhp hY)] at hlt
      rw [ph_le_iff_arg, arg_le_iff hY (S.uhp hY) hm1]
      obtain ⟨hc1, hk⟩ := types_iotaO S hc hlt
      subst hc1
      rcases hk with rfl | rfl | rfl <;> norm_num

/-- **`wallsX:thm:proj`(3), the window.** With subobjects of `R` of `c ≥ 0` and no subobject of
type `(2, 0)`: `ε′ ≤ φ⁻` and `φ⁺ ≤ Real.arctan(𝖸)/π`. -/
theorem window_R {Y : ℝ} (hY : 0 < Y) {φp φm : ℝ}
    (htop : φp = ph Y 3 9 ∨ ∃ k c, SubClass 3 9 k c ∧ 0 ≤ c ∧ ¬ (k = 2 ∧ c = 0) ∧
      ph Y 3 9 < ph Y k c ∧ φp = ph Y k c)
    (hbot : φm = ph Y 3 9 ∨ ∃ k c, SubClass 3 9 k c ∧ 0 ≤ c ∧ ¬ (k = 2 ∧ c = 0) ∧
      ph Y (3 - k) (9 - c) < ph Y 3 9 ∧ φm = ph Y (3 - k) (9 - c)) :
    Real.arctan (Y / 7) / π ≤ φm ∧ φp ≤ Real.arctan Y / π := by
  have hE := zc_uhp hY (k := 3) (c := 9) (by norm_num) (by norm_num)
  have h7 := zc_uhp hY (k := 1) (c := 7) (by norm_num) (by norm_num)
  have h1 := zc_uhp hY (k := 1) (c := 1) (by norm_num) (by norm_num)
  constructor
  · rw [← ph_p7]
    rcases hbot with rfl | ⟨k, c, S, hc, h20, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY h7 hE]; norm_num
    · rw [ph_le_iff_arg, arg_le_iff hY h7 (S.uhp_quot hY)]
      have := S.q_nonneg; have := S.q_zero; have := S.parity; have := S.k_zero; omega
  · rw [← (ph_p1 hY).1]
    rcases htop with rfl | ⟨k, c, S, hc, h20, hlt, rfl⟩
    · rw [ph_le_iff_arg, arg_le_iff hY hE h1]; norm_num
    · rw [ph_lt_iff_arg, arg_lt_iff hY hE (S.uhp hY)] at hlt
      rw [ph_le_iff_arg, arg_le_iff hY (S.uhp hY) h1]
      rcases types_R' S hc hlt h20 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- `ε′ < ε < ½` and `Real.arctan(1/𝖸) + Real.arctan(𝖸/7) < π/2` for `𝖸 > 0`. -/
theorem eps_bounds {Y : ℝ} (hY : 0 < Y) :
    Real.arctan (Y / 7) < Real.arctan (Y / 3) ∧ Real.arctan (Y / 3) < π / 2 ∧
      Real.arctan (1 / Y) + Real.arctan (Y / 7) < π / 2 := by
  refine ⟨Real.arctan_strictMono (by linarith), Real.arctan_lt_pi_div_two _, ?_⟩
  rw [one_div, Real.arctan_inv_of_pos hY]
  have := Real.arctan_strictMono (show Y / 7 < Y by linarith)
  linarith

/-- **`s₀ ≤ 2 − ε′`** (`wallsX:thm:proj`, last statement): with `φ⁺(J₀) ≤ −ε′` and
`φ⁺(ι^!𝒪) ≤ ½ + Real.arctan(1/𝖸)/π`, `s₀ = max(2 + φ⁺(J₀), 1 + φ⁺(ι^!𝒪), 3/2) ≤ 2 − ε′`. -/
theorem s0_le {Y p₀ p₁ : ℝ} (hY : 0 < Y) (h0 : p₀ ≤ -(Real.arctan (Y / 7) / π))
    (h1 : p₁ ≤ 1 / 2 + Real.arctan (1 / Y) / π) : G4Holds.s0 p₀ p₁ ≤ 2 - Real.arctan (Y / 7) / π := by
  obtain ⟨-, h3, h4⟩ := eps_bounds hY
  have hπ := pi_pos
  have e1 : Real.arctan (1 / Y) / π + Real.arctan (Y / 7) / π < 1 / 2 := by
    rw [← add_div, div_lt_iff₀ hπ]; linarith
  have e2 : Real.arctan (Y / 7) / π < 1 / 2 := by
    rw [div_lt_iff₀ hπ]; linarith [Real.arctan_lt_pi_div_two (Y / 7)]
  unfold G4Holds.s0
  refine max_le (max_le (by linarith) (by linarith)) (by linarith)

/-- **`s₀ = 2 − ε`** for an `A₂`-split cubic: `J₀` and `ι^!𝒪` are semistable of phases `−ε` and
`½`. -/
theorem s0_split {Y : ℝ} (hY : 0 < Y) :
    G4Holds.s0 (-(Real.arctan (Y / 3) / π)) (1 / 2) = 2 - Real.arctan (Y / 3) / π := by
  have h := (eps_bounds hY).2.1
  have : Real.arctan (Y / 3) / π < 1 / 2 := by rw [div_lt_iff₀ pi_pos]; linarith
  unfold G4Holds.s0
  have a : (1 : ℝ) + 1 / 2 ≤ 2 + -(Real.arctan (Y / 3) / π) := by linarith
  rw [max_eq_left a, max_eq_left (by linarith : (3 : ℝ) / 2 ≤ 2 + -(Real.arctan (Y / 3) / π))]
  ring

end Charges

/-! ### `wallsX:lem:signs` -/

/-- **The inputs of `wallsX:lem:signs`.** For `0 → E′ → E → E″ → 0` in `𝒜_α`, the six-term
sequence `0 → H⁻¹(ΞE′) → g → H⁻¹(ΞE″) → H⁰(ΞE′) → t → H⁰(ΞE″) → 0` in `Coh⁻¹`, through the
values of `ch₁ = Im Z_{α,−1}`, which is additive and non-negative on `Coh⁻¹` ((F4)): `i₁`, `i₂`,
`i₃` are the values on the images of the three middle maps. -/
structure SignData where
  /-- `ch₁ H⁻¹(ΞE′)` -/
  a₁ : ℝ
  /-- `ch₁ g`, `g = H⁻¹(ΞE)` -/
  g : ℝ
  /-- `ch₁ H⁻¹(ΞE″)` -/
  a₂ : ℝ
  /-- `ch₁ H⁰(ΞE′)` -/
  b₁ : ℝ
  /-- `ch₁ t`, `t = H⁰(ΞE)` -/
  t : ℝ
  /-- `ch₁ H⁰(ΞE″)` -/
  b₂ : ℝ
  i₁ : ℝ
  i₂ : ℝ
  i₃ : ℝ
  a₁_nonneg : 0 ≤ a₁
  i₁_nonneg : 0 ≤ i₁
  i₂_nonneg : 0 ≤ i₂
  i₃_nonneg : 0 ≤ i₃
  b₂_nonneg : 0 ≤ b₂
  ex_g : g = a₁ + i₁
  ex_a₂ : a₂ = i₁ + i₂
  ex_b₁ : b₁ = i₂ + i₃
  ex_t : t = i₃ + b₂
  /-- assumed for `E″ ≠ 0`: if `ch₁ H⁰(ΞE″) = 0`, then `ch₁ H⁻¹(ΞE″) > 0`. In the paper's case
  `H⁰(ΞE″) = 0`, `ΞE″ = f[1]` with `0 ≠ f ∈ 𝓕_α`, whose `ν_α`-factors have finite slope, so
  `ch₁(f) > 0`. -/
  f_pos : b₂ = 0 → 0 < a₂

namespace SignData

variable (D : SignData)

/-- `c(E′) = ch₁ H⁰(ΞE′) − ch₁ H⁻¹(ΞE′)`. -/
def cSub : ℝ := D.b₁ - D.a₁

/-- `c(E″)`. -/
def cQuot : ℝ := D.b₂ - D.a₂

/-- **`wallsX:lem:signs`(1)**, subobjects: `c(E′) ≥ −ch₁(g)`. -/
theorem sub_ge : -D.g ≤ D.cSub := by
  have := D.ex_g; have := D.ex_b₁; have := D.i₁_nonneg; have := D.i₂_nonneg; have := D.i₃_nonneg
  unfold cSub; linarith

/-- **`wallsX:lem:signs`(1)**, quotients: `c(E″) ≤ ch₁(t)`. -/
theorem quot_le : D.cQuot ≤ D.t := by
  have := D.ex_a₂; have := D.ex_t; have := D.i₁_nonneg; have := D.i₂_nonneg
  have := D.i₃_nonneg; unfold cQuot; linarith

/-- **`wallsX:lem:signs`(2)**: if `t = 0`, then `c(E″) < 0`. -/
theorem quot_neg (ht : D.t = 0) : D.cQuot < 0 := by
  have := D.ex_t; have := D.i₃_nonneg; have := D.b₂_nonneg
  have hb : D.b₂ = 0 := by linarith
  have := D.f_pos hb; unfold cQuot; linarith

/-- **`wallsX:lem:signs`(3)**: if `g = 0`, then `c(E′) ≥ 0`. -/
theorem sub_nonneg (hg : D.g = 0) : 0 ≤ D.cSub := by have := D.sub_ge; linarith

end SignData

/-- A class `(k, c)` in `ℍ` has phase `> ½` iff `c < 0`, and `≤ ½` iff `c ≥ 0`. -/
theorem half_lt_ph_iff {Y : ℝ} (hY : 0 < Y) {k c : ℤ} (hk : 0 ≤ k) (hk0 : k = 0 → c < 0) :
    1 / 2 < ph Y k c ↔ c < 0 := by
  rw [← ph_half hY, ph_lt_iff_arg, arg_lt_iff hY (zc_uhp hY (by norm_num) (by norm_num))
    (zc_uhp hY hk hk0)]
  omega

/-! ### `ch₁(N_T) = 1` and the type `(2, 0)` -/

/-- **The sheaf inputs of `wallsX:thm:proj`(2)** on `(ℙ³, 𝓑₀)`: ranks (as `𝒪`-modules) and `c₁`
of `Q₁ = N′/N₁`, `N₁ = N_T ∩ N′` and `N₂ = N_T/N₁ ⊂ N″`, where `N′ = T(−h) ⊗ 𝓑₀` (rank `12`,
`c₁ = −11`) and `N″ = Ω(h) ⊗ 𝓑₁` (rank `12`, `c₁ = −13`). Ranks are multiples of `4`
([BLMS, Rem. 8.4]), `c₁ ≡ rk/4 (mod 2)` (`lem:G4-rank`(2)), and `ch₁ = c₁ + rk`. -/
structure NTInputs where
  rQ : ℤ
  cQ : ℤ
  r₁ : ℤ
  c₁ : ℤ
  r₂ : ℤ
  c₂ : ℤ
  split_r : r₁ + rQ = 12
  split_c : c₁ + cQ = -11
  rank_Q : rQ = 0 ∨ rQ = 4 ∨ rQ = 8 ∨ rQ = 12
  rank_2 : r₂ = 0 ∨ r₂ = 4 ∨ r₂ = 8 ∨ r₂ = 12
  /-- torsion-free sheaves of rank `0` vanish (`Q₁ ⊂ N/N_T` and `N₁`, `N₂` are torsion-free). -/
  zero_Q : rQ = 0 → cQ = 0
  zero_1 : r₁ = 0 → c₁ = 0
  zero_2 : r₂ = 0 → c₂ = 0
  par_Q : (4 * cQ - rQ) % 8 = 0
  par_1 : (4 * c₁ - r₁) % 8 = 0
  par_2 : (4 * c₂ - r₂) % 8 = 0
  /-- rank-`4` `Q₁`: stable, receives a nonzero map from `𝓑₀` (`N′` is a quotient of
  `𝓑₀^{⊕4}`), so `c₁ ≥ −5`. -/
  Q4_ge : rQ = 4 → -5 ≤ cQ
  /-- `c₁(Q₁) = −5` forces `Q₁ ≅ 𝓑₀`, against `Hom(N′, 𝓑₀) = H⁰(Ω(h) ⊗ Forg 𝓑₀) = 0`. -/
  Q4_ne : rQ = 4 → cQ ≠ -5
  /-- rank-`4` `N₁` (`rk Q₁ = 8`): stable, maps nontrivially to `𝓑₂` (`N′ ⊂ 𝓑₂^{⊕6}`). -/
  N4_le : rQ = 8 → c₁ ≤ -1
  /-- `c₁(N₁) = −1` gives `0 ≠ Hom(𝓑₂, N′) = H⁰(T(−h) ⊗ Forg 𝓑₋₂) = 0`
  (extension argument of `lem:G4-slopes`). -/
  N4_ne : rQ = 8 → c₁ ≠ -1
  /-- `N₂ ⊂ 𝓑₁^{⊕4}` (slope `−3/4`). -/
  N2_4_le : r₂ = 4 → c₂ ≤ -3
  /-- `c₁ = −3` gives `0 ≠ Hom(𝓑₁, N″) = H⁰(Ω(h) ⊗ Forg 𝓑₀) = 0`. -/
  N2_4_ne : r₂ = 4 → c₂ ≠ -3
  N2_8_le : r₂ = 8 → c₂ ≤ -6
  /-- `c₁ = −6`: a stable subsheaf of slope `−3/4` has rank `4` (excluded) or is `N₂`, which then
  has no nonzero map to `𝓑₁`. -/
  N2_8_ne : r₂ = 8 → c₂ ≠ -6
  N2_12_le : r₂ = 12 → c₂ ≤ -13
  /-- `N_T ≠ 0` (`μ(N′) = −11/12 > −1`) is torsion-free in `𝒯_μ`, so `ch₁(N_T) ≥ 1`. -/
  pos : 1 ≤ (c₁ + r₁) + (c₂ + r₂)

/-- `ch₁(N₁) ≤ 1`. -/
theorem NTInputs.ch1_N1 (D : NTInputs) : D.c₁ + D.r₁ ≤ 1 := by
  have := D.split_r; have := D.split_c
  rcases D.rank_Q with h | h | h | h
  · have := D.zero_Q h; omega
  · have := D.Q4_ge h; have := D.Q4_ne h; have := D.par_Q; omega
  · have := D.N4_le h; have := D.N4_ne h; have := D.par_1; omega
  · have := D.zero_1 (by omega); omega

/-- `ch₁(N₂) ≤ 0`. -/
theorem NTInputs.ch1_N2 (D : NTInputs) : D.c₂ + D.r₂ ≤ 0 := by
  rcases D.rank_2 with h | h | h | h
  · have := D.zero_2 h; omega
  · have := D.N2_4_le h; have := D.N2_4_ne h; have := D.par_2; omega
  · have := D.N2_8_le h; have := D.N2_8_ne h; have := D.par_2; omega
  · have := D.N2_12_le h; omega

/-- **`ch₁(N_T) = 1`** (proof of `wallsX:thm:proj`(2)). -/
theorem NTInputs.ch1_NT (D : NTInputs) : (D.c₁ + D.r₁) + (D.c₂ + D.r₂) = 1 := by
  have := D.ch1_N1; have := D.ch1_N2; have := D.pos; omega

/-- **The sheaf inputs of the exclusion of `(2, 0)`** (proof of `wallsX:thm:proj`(3)): a
subobject `E′` of `R` of type `(2, 0)` gives `F′ = H⁻¹(ΞE′) ⊂ N₄` of rank `8`, `c₁ = −8`, with
`0 → 𝓑₀ → N₄ → P₃ → 0`. -/
structure R20Inputs where
  /-- `F′ ∩ 𝓑₀ ≠ 0` -/
  A : Prop
  /-- `c₁(F′ ∩ 𝓑₀)` (rank `4`, inside `𝓑₀`) -/
  cA : ℤ
  /-- `c₁` of the image of `F′` in `P₃` (rank `4`) -/
  cI : ℤ
  /-- `c₁` of `P₃/F′^{sat}` (rank `4`) when `F′ ⊂ P₃` -/
  cQ : ℤ
  cA_le : A → cA ≤ -5
  split : A → cA + cI = -8
  /-- the image is stable and lies in `𝓑₁^{⊕6}` (slope `−3/4`). -/
  cI_le : A → cI ≤ -3
  /-- `c₁ = −3` gives `0 ≠ Hom(𝓑₁, P₃) = 0` (`lem:G4-slopes`). -/
  cI_ne : A → cI ≠ -3
  /-- `c₁(P₃) = −17` and the saturation of `F′` has `c₁ = −8` (`P₃ ∈ 𝓕_μ`). -/
  quot_c : ¬ A → cQ = -17 + 8
  /-- the quotient is a quotient of `𝓑₋₁^{⊕4}`, so `μ ≥ μ(𝓑₋₁) = −7/4`. -/
  quot_ge : ¬ A → -7 ≤ cQ

/-- **No subobject of `R` has type `(2, 0)`**, on every smooth cubic fourfold. -/
theorem R20Inputs.false (D : R20Inputs) : False := by
  by_cases h : D.A
  · have := D.cA_le h; have := D.split h; have := D.cI_le h; have := D.cI_ne h; omega
  · have := D.quot_c h; have := D.quot_ge h; omega

section Frame

open Complex

/-! ### Classes and charges in the frame of `τ = Φ^*σ_α` -/

open KrzPlane in
/-- `[𝒪(2)] + 15[𝒪] = [𝒪(−1)] + 6[𝒪(1)] + 3λ₁`. -/
theorem class_O2 : chO 2 + 15 • chO 0 = chO (-1) + 6 • chO 1 + 3 • lam1 := by
  rw [lam_eq.1]; funext i; fin_cases i <;> simp [chO, KrzPlane.mk] <;> norm_num

open KrzPlane in
/-- `[𝒪_x] + 5[𝒪] = [𝒪(1)] + [𝒪(−1)] + 2λ₁ + λ₂`. -/
theorem class_Ox : pt + 5 • chO 0 = chO 1 + chO (-1) + 2 • lam1 + lam2 := by
  rw [lam_eq.1, lam_eq.2]; funext i; fin_cases i <;> simp [chO, KrzPlane.mk, pt] <;> norm_num

open KrzPlane in
/-- `[K^x] = λ₂ − λ₁`. -/
theorem class_Kx : Kx + lam1 = lam2 := by
  rw [lam_eq.1, lam_eq.2]; funext i; fin_cases i <;>
    simp [Kx, istar, pt, lmut, chi, mul, dual, td, chO, KrzPlane.mk] <;> norm_num

open KrzPlane in
/-- `Φλ₁ = −λ₁ − λ₂`, `Φλ₂ = λ₁`, so `Z_τ(λ₁) = Z_α(Φλ₁)`, `Z_τ(λ₂) = Z_α(Φλ₂)`.

Follow-on paper: `wallsX:lem:tau`(2) -/
theorem Phi_lam : Phi lam1 + lam1 + lam2 = 0 ∧ Phi lam2 = lam1 := by
  rw [lam_eq.1, lam_eq.2]
  constructor <;> funext i <;> fin_cases i <;> simp [Phi, rmut, chi, mul, dual, td, chO, KrzPlane.mk] <;>
    norm_num

open KrzPlane in
/-- **`Z_τ(λ₁) = −3 − i𝖸`, `Z_τ(λ₂) = 3 − i𝖸`, `Z_τ(K^x) = 6`**, for `Z_τ = Z_α ∘ Φ` with
`Z_α(λ₁) = 3 − i𝖸`, `Z_α(λ₂) = 2i𝖸`.

Follow-on paper: `wallsX:lem:tau`(2) -/
theorem Ztau_lam (Zα : Cl →+ ℂ) {Y : ℝ} (h1 : Zα lam1 = 3 - Y * I) (h2 : Zα lam2 = 2 * Y * I) :
    Zα (Phi lam1) = -3 - Y * I ∧ Zα (Phi lam2) = 3 - Y * I ∧
      Zα (Phi lam2) - Zα (Phi lam1) = 6 := by
  have e := congrArg Zα Phi_lam.1
  rw [map_add, map_add, map_zero, h1, h2] at e
  have a : Zα (Phi lam1) = -3 - Y * I := by linear_combination e
  have b : Zα (Phi lam2) = 3 - Y * I := by rw [Phi_lam.2, h1]
  exact ⟨a, b, by rw [a, b]; ring⟩

open KrzPlane in
/-- **The charges of `𝒪(2)` and `𝒪_x` in the frame of `τ`**: for an additive charge `Z` with
`Z(λ₁) = −3 − i𝖸` and `W_k = Z(𝒪(k))`:
`W₂ = W₋₁ + 6W₁ − 15W₀ − (9 + 3i𝖸)`. -/
theorem W2_eq (Z : Cl →+ ℂ) {Y : ℝ} (h1 : Z lam1 = -3 - Y * I) :
    Z (chO 2) = Z (chO (-1)) + 6 * Z (chO 1) - 15 * Z (chO 0) - (9 + 3 * Y * I) := by
  have e := congrArg Z class_O2
  simp only [map_add, map_nsmul] at e
  rw [h1] at e
  simp only [nsmul_eq_mul] at e
  push_cast at e
  linear_combination e

open KrzPlane in
/-- `W_x = W₋₁ + W₁ − 5W₀ − (3 + 3i𝖸)`. -/
theorem Wx_eq (Z : Cl →+ ℂ) {Y : ℝ} (h1 : Z lam1 = -3 - Y * I) (h2 : Z lam2 = 3 - Y * I) :
    Z pt = Z (chO (-1)) + Z (chO 1) - 5 * Z (chO 0) - (3 + 3 * Y * I) := by
  have e := congrArg Z class_Ox
  simp only [map_add, map_nsmul] at e
  rw [h1, h2] at e
  simp only [nsmul_eq_mul] at e
  push_cast at e
  linear_combination e

open KrzPlane in
/-- `Z(K^x) = 6`.

Follow-on paper: `wallsX:lem:tau`(2) -/
theorem ZKx_eq (Z : Cl →+ ℂ) {Y : ℝ} (h1 : Z lam1 = -3 - Y * I) (h2 : Z lam2 = 3 - Y * I) :
    Z Kx = 6 := by
  have e := congrArg Z class_Kx
  rw [map_add, h1, h2] at e
  linear_combination e

end Frame

/-! ### Criterion (K) (`wallsX:prop:geometric`) -/

/-- **The conditions (K1)–(K4)** in the frame of `τ`, for the phases `p_k` of `𝒪(k)`, the phase
`b′` of `W₂` and the phase `φ` of `W_x`; `εs` is `ε′`, or `ε` for an `A₂`-split cubic. -/
structure KConds (εs s pm p₀ p₁ b' φ : ℝ) : Prop where
  k1_lo : 2 - εs ≤ s
  k1_hi : s < 2
  k2_0 : s < p₀ + 2 ∧ p₀ + 2 ≤ s + 1
  k2_1 : s < p₁ + 1 ∧ p₁ + 1 ≤ s + 1
  k2_b : s < b' ∧ b' ≤ s + 1
  k3_lo : s < pm + 4
  k3_hi : pm + 4 < min (min (p₀ + 2) (p₁ + 1)) (2 + εs)
  k4_lo : s < φ
  k4_hi : φ < min (min (p₀ + 2) (p₁ + 1)) 2

/-- **The phase inequalities behind `wallsX:prop:geometric`.** Under (K1)–(K4), with `s₀ ≤ 2 − εs`
(`s0_le`): `s ≥ s₀`; the `ν`-phases `c + 2 = p₀ + 2 − s`, `a + 1 = p₁ + 1 − s`, `b′ − s` lie in
`(0, 1]`; `ψ = p₋₁ + 4 − s`, the phase of `𝒪(−1)[4]`, lies in `(0, 1)`, below `a + 1`, `c + 2`
and `2 + εs − s ≤ φ⁻_{τ_s}(λ𝒪(−1)[4])`; and `φ − s`, the phase of `𝒪_x`, lies in `(0, 1)`,
below `a + 1`, `c + 2` and `2 − s`, the phase of `λ𝒪_x = K^x`. -/
theorem KConds.phases {εs s s₀ pm p₀ p₁ b' φ : ℝ} (K : KConds εs s pm p₀ p₁ b' φ)
    (hs₀ : s₀ ≤ 2 - εs) :
    s₀ ≤ s ∧
    (0 < p₀ + 2 - s ∧ p₀ + 2 - s ≤ 1) ∧ (0 < p₁ + 1 - s ∧ p₁ + 1 - s ≤ 1) ∧
    (0 < b' - s ∧ b' - s ≤ 1) ∧
    (0 < pm + 4 - s ∧ pm + 4 - s < 1 ∧ pm + 4 - s < p₁ + 1 - s ∧
      pm + 4 - s < p₀ + 2 - s ∧ pm + 4 - s < 2 + εs - s) ∧
    (0 < φ - s ∧ φ - s < 1 ∧ φ - s < p₁ + 1 - s ∧ φ - s < p₀ + 2 - s ∧ φ - s < 2 - s) := by
  obtain ⟨h1, h2⟩ := K.k2_0; obtain ⟨h3, h4⟩ := K.k2_1; obtain ⟨h5, h6⟩ := K.k2_b
  have k3 := K.k3_hi; have k4 := K.k4_hi
  simp only [lt_min_iff] at k3 k4
  have := K.k1_lo; have := K.k1_hi; have := K.k3_lo; have := K.k4_lo
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

section Stability

open Complex GluedGeometric GluedGeometric.TwoBlock

/-- The phases of extensions of two objects in `ℍ` are at least the smaller of their phases:
`arg(jw₁ + kw₀) ≥ min(arg w₁, arg w₀)` for `(j, k) ≠ 0`. -/
theorem arg_combo_ge {w₁ w₀ : ℂ} (h1 : UHP w₁) (h0 : UHP w₀) {j k : ℕ} (hjk : j ≠ 0 ∨ k ≠ 0) :
    UHP ((j : ℂ) * w₁ + (k : ℂ) * w₀) ∧
      min w₁.arg w₀.arg ≤ ((j : ℂ) * w₁ + (k : ℂ) * w₀).arg := by
  have smul_uhp : ∀ {w : ℂ} {n : ℕ}, UHP w → n ≠ 0 → UHP ((n : ℂ) * w) := by
    intro w n hw hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rcases hw with hw | ⟨hw0, hwr⟩
    · left; simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]; positivity
    · right; simp only [mul_im, mul_re, natCast_re, natCast_im, zero_mul, add_zero, sub_zero, hw0,
        mul_zero]
      exact ⟨trivial, by nlinarith⟩
  have hU : UHP ((j : ℂ) * w₁ + (k : ℂ) * w₀) := by
    by_cases hj : j = 0
    · have hk : k ≠ 0 := hjk.resolve_left (by simpa using hj)
      subst hj; simpa using smul_uhp h0 hk
    · by_cases hk : k = 0
      · subst hk; simpa using smul_uhp h1 hj
      · exact (smul_uhp h1 hj).add (smul_uhp h0 hk)
  refine ⟨hU, ?_⟩
  have hself : ∀ w : ℂ, (conj w * w).im = 0 := fun w ↦ by rw [Complex.conj_mul']; norm_cast
  rcases le_total w₁.arg w₀.arg with h | h
  · rw [min_eq_left h, arg_le_arg_iff h1 hU, mul_add]
    have h' := (arg_le_arg_iff h1 h0).mp h
    simp only [add_im, mul_left_comm (conj w₁), mul_im, natCast_re, natCast_im, zero_mul,
      hself, mul_zero]
    simp only [mul_im] at h'
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · rw [min_eq_right h, arg_le_arg_iff h0 hU, mul_add]
    have h' := (arg_le_arg_iff h0 h1).mp h
    simp only [add_im, mul_left_comm (conj w₀), mul_im, natCast_re, natCast_im, zero_mul,
      hself, mul_zero]
    simp only [mul_im] at h'
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-- **The inputs of the weak form of `lem:glued-geometric`, through phases.** `F` lies in the
glued heart with phase `ψ`; (i) the nonzero quotients of `λF` in `𝒜_𝒯` have phases `≥ lo` (the
Harder–Narasimhan phases of `λF` are `≥ φ⁻(λF) ≥ lo`); (ii) the two `Hom`-vanishings; (iii) the
nonzero proper quotients of `ρF` in `ℬ` have phases `≥ rlo`. -/
structure PhaseInputs (M : TwoBlock) (F : M.Obj) (ψ lo rlo : ℝ) : Prop where
  memA : M.InA F
  lam_ne : M.lam F ≠ M.zero
  phase : (M.Z F).arg = π * ψ
  lam_quot : ∀ G Q, M.Ses G (M.lam F) Q → M.InT G → M.InT Q → Q ≠ M.zero →
    π * lo ≤ (M.V Q).arg
  homT : ∀ X, M.InT X → M.HomZero X F
  homB : ∀ X, M.InB X → M.HomZero F X
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    π * rlo ≤ (M.W Q).arg

/-- If `ψ < lo` and `ψ < rlo`, then `F` is stable: (i′) of `rem:glued-geometric-weak`. -/
theorem stable_of_phaseInputs {M : TwoBlock} {F : M.Obj} {ψ lo rlo : ℝ}
    (P : PhaseInputs M F ψ lo rlo) (h1 : ψ < lo) (h2 : ψ < rlo) : M.Stable F := by
  have hπ := pi_pos
  refine G4OMinusOne.glued_geometric_weak
    { memA := P.memA, lam_ne := P.lam_ne, homT := P.homT, homB := P.homB,
      lam_quot := fun G Q hs hG hQ hQ0 ↦ ?_, rho_quot := fun G Q hs hG hQ hG0 hQ0 ↦ ?_ }
  · rw [P.phase]; have := P.lam_quot G Q hs hG hQ hQ0; nlinarith
  · rw [P.phase]; have := P.rho_quot G Q hs hG hQ hG0 hQ0; nlinarith

/-- **`𝒪(−1)[4]` is stable under (K)** (`wallsX:prop:geometric`): the phase of
`𝒪(−1)[4]` in `τ_s ∗ ν` is `ψ = p₋₁ + 4 − s`; the `τ_s`-phases of `λ𝒪(−1)[4] = J₀[3]` are
`≥ 2 + εs − s` (`wallsX:thm:proj`(3), (4)); the proper quotients of `ρ𝒪(−1)[4]` are extensions of
`𝒪(1)[1]` and `𝒪[2]`, of phases `≥ min(a + 1, c + 2)`. -/
theorem stable_F_of_K {εs s pm p₀ p₁ b' φ : ℝ} (K : KConds εs s pm p₀ p₁ b' φ)
    {M : TwoBlock} {F : M.Obj}
    (P : PhaseInputs M F (pm + 4 - s) (2 + εs - s) (min (p₁ + 1 - s) (p₀ + 2 - s))) :
    M.Stable F := by
  obtain ⟨-, -, -, -, ⟨-, -, h1, h2, h3⟩, -⟩ := K.phases (s₀ := 2 - εs) le_rfl
  exact stable_of_phaseInputs P h3 (lt_min h1 h2)

/-- **The skyscrapers are stable under (K)** (`wallsX:prop:geometric`): the phase
of `𝒪_x` is `φ − s`; `λ𝒪_x = K^x` is `τ_s`-stable of phase `2 − s` on every smooth cubic
fourfold (`prop:Kx-stable`), so its quotients have phases `≥ 2 − s`. -/
theorem stable_Ox_of_K {εs s pm p₀ p₁ b' φ : ℝ} (K : KConds εs s pm p₀ p₁ b' φ)
    {M : TwoBlock} {Ox : M.Obj}
    (P : PhaseInputs M Ox (φ - s) (2 - s) (min (p₁ + 1 - s) (p₀ + 2 - s))) :
    M.Stable Ox := by
  obtain ⟨-, -, -, -, -, ⟨-, -, h1, h2, h3⟩⟩ := K.phases (s₀ := 2 - εs) le_rfl
  exact stable_of_phaseInputs P h3 (lt_min h1 h2)

end Stability

/-! ### Staying glued (`wallsX:prop:persist`) -/

open WallsBeforeEntry in
/-- **`wallsX:prop:persist`, the arithmetic.** With `ε` the `ε_*` of the paper,
`e₀ ≤ −ε`, `e₁ ≤ ê₁`, `e₋₁ ≥ −2 + ε` (the
bounds of `wallsX:thm:proj`), `−ε ≤ ψ₋ ≤ ψ < ψ₊ ≤ ε` and the five inequalities
`p₁ ≥ ê₁ + 1`, `p₁ − p₀ ≥ 1`, `p₀ − p₋₁ ≥ 1`, `p₀ ≥ ψ₊`, `p₋₁ + 2 ≤ ψ₋`, the shifts
`k_j = shiftIn p_j ψ` satisfy `(G_ψ)`: `e₀ + k₀ ≤ ψ`, `e₁ + k₁ ≤ ψ`, `e₋₁ + k₋₁ > ψ + 1`,
`k₁ < k₀ < k₋₁`. The inequality `p₀ − p₋₁ ≥ 1` is not needed: it follows from
`p₀ ≥ ψ₊ > ψ₋ ≥ p₋₁ + 2` (`persist_redundant`). -/
theorem gpsi_of_persist {ε ê₁ ψm ψp ψ pm p₀ p₁ e₀ e₁ em : ℝ}
    (he₀ : e₀ ≤ -ε) (he₁ : e₁ ≤ ê₁) (hem : -2 + ε ≤ em)
    (hψm : -ε ≤ ψm) (hψp : ψp ≤ ε) (hψ1 : ψm ≤ ψ) (hψ2 : ψ < ψp)
    (h1 : ê₁ + 1 ≤ p₁) (h10 : 1 ≤ p₁ - p₀) (h0 : ψp ≤ p₀)
    (hm : pm + 2 ≤ ψm) :
    e₀ + shiftIn p₀ ψ ≤ ψ ∧ e₁ + shiftIn p₁ ψ ≤ ψ ∧ ψ + 1 < em + shiftIn pm ψ ∧
      shiftIn p₁ ψ < shiftIn p₀ ψ ∧ shiftIn p₀ ψ < shiftIn pm ψ := by
  obtain ⟨a0, b0⟩ := shiftIn_spec p₀ ψ
  obtain ⟨a1, b1⟩ := shiftIn_spec p₁ ψ
  obtain ⟨am, bm⟩ := shiftIn_spec pm ψ
  have k0 : shiftIn p₀ ψ ≤ 0 := by
    have : ((shiftIn p₀ ψ : ℤ) : ℝ) < 1 := by linarith
    have : shiftIn p₀ ψ < 1 := by exact_mod_cast this
    omega
  have km : 3 ≤ shiftIn pm ψ := by
    have : (2 : ℝ) < ((shiftIn pm ψ : ℤ) : ℝ) := by linarith
    have : (2 : ℤ) < shiftIn pm ψ := by exact_mod_cast this
    omega
  have k0' : ((shiftIn p₀ ψ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast k0
  have km' : (3 : ℝ) ≤ ((shiftIn pm ψ : ℤ) : ℝ) := by exact_mod_cast km
  have k10 : shiftIn p₁ ψ < shiftIn p₀ ψ := by
    have : ((shiftIn p₁ ψ : ℤ) : ℝ) < ((shiftIn p₀ ψ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have k0m : shiftIn p₀ ψ < shiftIn pm ψ := by
    have : ((shiftIn p₀ ψ : ℤ) : ℝ) < ((shiftIn pm ψ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨by linarith, by linarith, by linarith, k10, k0m⟩

/-- The third inequality of `wallsX:prop:persist` follows from the fourth and fifth:
`p₀ − p₋₁ ≥ ψ₊ − ψ₋ + 2 > 2`. -/
theorem persist_redundant {ψm ψp p₀ pm : ℝ} (hψ : ψm < ψp) (h0 : ψp ≤ p₀) (hm : pm + 2 ≤ ψm) :
    2 < p₀ - pm := by linarith

/-- **The gap inequalities are frame-invariant**: for a strictly increasing `f` with
`f(x + 1) = f(x) + 1` (a phase function of `G̃L₂⁺(ℝ)`), `x − y ≥ 1 ↔ f(x) − f(y) ≥ 1`. So
`p₁ − p₀ ≥ 1 ↔ P₁ − P₀ ≥ 1` and `p₀ − p₋₁ ≥ 1 ↔ P₀ − P₋₁ ≥ 1`. -/
theorem gap_frame_invariant {f : ℝ → ℝ} (hf : StrictMono f) (hper : ∀ x, f (x + 1) = f x + 1)
    (x y : ℝ) : 1 ≤ x - y ↔ 1 ≤ f x - f y := by
  rw [show (1 ≤ x - y) ↔ y + 1 ≤ x by constructor <;> intro h <;> linarith, ← hf.le_iff_le,
    hper]
  constructor <;> intro h <;> linarith

/-- **The lower inequalities on the side of the lifted phases.** If `f(p) = P` with `f`
increasing and `|f − g| ≤ η`, then `P ≥ g(b) + η` gives `p ≥ b`. -/
theorem pside_lower {f g : ℝ → ℝ} (hf : StrictMono f) {η b p P : ℝ}
    (hfg : ∀ x, |f x - g x| ≤ η) (hp : f p = P) (h : g b + η ≤ P) : b ≤ p := by
  have := (abs_le.mp (hfg b)).2
  exact hf.le_iff_le.mp (by linarith)

/-- The upper version: `P ≤ g(b) − η` gives `p ≤ b`. -/
theorem pside_upper {f g : ℝ → ℝ} (hf : StrictMono f) {η b p P : ℝ}
    (hfg : ∀ x, |f x - g x| ≤ η) (hp : f p = P) (h : P ≤ g b - η) : p ≤ b := by
  have := (abs_le.mp (hfg b)).1
  exact hf.le_iff_le.mp (by linarith)

/-- **The analytic inputs of `wallsX:prop:persist` for one exceptional object** (from
`wallsX:lem:frame`, `lem:exc-error`(2), `lem:atom-error`, `lem:phase-error`): the lifted phase
`P(t)` is within `sl(t)` of `ct + β`; the frame phase satisfies `f_t(p(t)) = P(t) − κ` with
`f_t` strictly increasing and within `η(t)` of `f_∞`; `sl` and `η` decrease on `[t_*, ∞)`.

Follow-on paper: `wallsX:lem:from-tstar` -/
structure PhaseTrack where
  P : ℝ → ℝ
  p : ℝ → ℝ
  f : ℝ → ℝ → ℝ
  finf : ℝ → ℝ
  sl : ℝ → ℝ
  η : ℝ → ℝ
  c : ℝ
  β : ℝ
  κ : ℝ
  tstar : ℝ
  lead : ∀ t, tstar ≤ t → |P t - (c * t + β)| ≤ sl t
  mono : ∀ t, tstar ≤ t → StrictMono (f t)
  frame : ∀ t, tstar ≤ t → f t (p t) = P t - κ
  close : ∀ t, tstar ≤ t → ∀ x, |f t x - finf x| ≤ η t
  sl_anti : ∀ s t, tstar ≤ s → s ≤ t → sl t ≤ sl s
  η_anti : ∀ s t, tstar ≤ s → s ≤ t → η t ≤ η s

/-- **A lower inequality at `t_*` persists**: if `c ≥ 0` and
`f_∞(b) + η(t_*) ≤ ct_* + β − sl(t_*) − κ`, then `p(t) ≥ b` for all `t ≥ t_*`.

Follow-on paper: `wallsX:lem:from-tstar` -/
theorem lower_persists (T : PhaseTrack) (hc : 0 ≤ T.c) {b : ℝ}
    (h : T.finf b + T.η T.tstar ≤ T.c * T.tstar + T.β - T.sl T.tstar - T.κ) :
    ∀ t, T.tstar ≤ t → b ≤ T.p t := by
  intro t ht
  have hl := (abs_le.mp (T.lead t ht)).1
  have := T.sl_anti _ _ le_rfl ht
  have := T.η_anti _ _ le_rfl ht
  have : T.c * T.tstar ≤ T.c * t := mul_le_mul_of_nonneg_left ht hc
  exact pside_lower (T.mono t ht) (T.close t ht) (T.frame t ht) (by linarith)

/-- **An upper inequality at `t_*` persists**: if `c ≤ 0` and
`ct_* + β + sl(t_*) − κ ≤ f_∞(b) − η(t_*)`, then `p(t) ≤ b` for all `t ≥ t_*`.

Follow-on paper: `wallsX:lem:from-tstar` -/
theorem upper_persists (T : PhaseTrack) (hc : T.c ≤ 0) {b : ℝ}
    (h : T.c * T.tstar + T.β + T.sl T.tstar - T.κ ≤ T.finf b - T.η T.tstar) :
    ∀ t, T.tstar ≤ t → T.p t ≤ b := by
  intro t ht
  have hl := (abs_le.mp (T.lead t ht)).2
  have := T.sl_anti _ _ le_rfl ht
  have := T.η_anti _ _ le_rfl ht
  have : T.c * t ≤ T.c * T.tstar := mul_le_mul_of_nonpos_left ht hc
  exact pside_upper (T.mono t ht) (T.close t ht) (T.frame t ht) (by linarith)

/-- **A gap inequality at `t_*` persists**: for two tracks with the same frame (`f`, `κ`, `t_*`)
and `c₁ ≥ c₀`, if `(c₁ − c₀)t_* + β₁ − β₀ − sl₁(t_*) − sl₀(t_*) ≥ 1`, then `p₁(t) − p₀(t) ≥ 1`
for all `t ≥ t_*`, provided each `f_t` commutes with `x ↦ x + 1`.

Follow-on paper: `wallsX:lem:from-tstar` -/
theorem gap_persists (T₁ T₀ : PhaseTrack) (hf : T₁.f = T₀.f) (hκ : T₁.κ = T₀.κ)
    (ht : T₁.tstar = T₀.tstar) (hper : ∀ t, T₀.tstar ≤ t → ∀ x, T₀.f t (x + 1) = T₀.f t x + 1)
    (hc : T₀.c ≤ T₁.c)
    (h : 1 ≤ (T₁.c - T₀.c) * T₀.tstar + T₁.β - T₀.β - T₁.sl T₀.tstar - T₀.sl T₀.tstar) :
    ∀ t, T₀.tstar ≤ t → 1 ≤ T₁.p t - T₀.p t := by
  intro t h0
  have h1 : T₁.tstar ≤ t := ht ▸ h0
  have l1 := (abs_le.mp (T₁.lead t h1)).1
  have l0 := (abs_le.mp (T₀.lead t h0)).2
  have := T₁.sl_anti _ _ (le_of_eq ht) h0
  have := T₀.sl_anti _ _ le_rfl h0
  have : (T₁.c - T₀.c) * T₀.tstar ≤ (T₁.c - T₀.c) * t :=
    mul_le_mul_of_nonneg_left h0 (by linarith)
  have hP : 1 ≤ T₁.P t - T₀.P t := by nlinarith
  have e1 := T₁.frame t h1
  have e0 := T₀.frame t h0
  rw [hf, hκ] at e1
  rw [gap_frame_invariant (T₀.mono t h0) (hper t h0), e1, e0]
  linarith

/-! ### The integers of the paths -/

/-- `Σ_k sin(θ + 2πk/3) = 0`, so `c₋₁ + c₀ + c₁ = 0`. -/
theorem sum_c_zero (θ : ℝ) :
    sin (θ - 2 * π / 3) + sin θ + sin (θ + 2 * π / 3) = 0 := by
  have hc : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  rw [sin_sub, sin_add, hc]; ring

/-- `u₋₁ + u₀ + u₁ = 3θ/π − 2` for `u_k = c_k t + θ/π + (4k − 2)/3`,
`c_k = (9/π) sin(θ + 2πk/3)`. -/
theorem sum_u (θ t : ℝ) :
    (9 / π * sin (θ - 2 * π / 3) * t + θ / π + (4 * (-1) - 2) / 3) +
      (9 / π * sin θ * t + θ / π + (4 * 0 - 2) / 3) +
      (9 / π * sin (θ + 2 * π / 3) * t + θ / π + (4 * 1 - 2) / 3) = 3 * θ / π - 2 := by
  have h := sum_c_zero θ
  have : 9 / π * sin (θ - 2 * π / 3) * t + 9 / π * sin θ * t + 9 / π * sin (θ + 2 * π / 3) * t
      = 0 := by rw [← add_mul, ← add_mul, ← mul_add, ← mul_add, h]; ring
  linear_combination this

/-- **The sum rule** (`wallsX:thm:reach`): in the target, `u₁ + 2n₁ ∈ (3/2, 2)`,
`u₋₁ + 2n₋₁ ∈ (−5/2, −3/2)`, `u₀ + 2n₀ ∈ (0, 1)`; with `Σu = x − 2`, `x = 3θ/π ∈ (0, ½)`, this
forces `n₋₁ + n₀ + n₁ = 1`. -/
theorem sum_integers {x um u₀ u₁ : ℝ} {nm n₀ n₁ : ℤ} (hx0 : 0 < x) (hx1 : x < 1 / 2)
    (hsum : um + u₀ + u₁ = x - 2)
    (h1 : 3 / 2 < u₁ + 2 * n₁ ∧ u₁ + 2 * n₁ < 2)
    (hm : -5 / 2 < um + 2 * nm ∧ um + 2 * nm < -3 / 2)
    (h0 : 0 < u₀ + 2 * n₀ ∧ u₀ + 2 * n₀ < 1) : nm + n₀ + n₁ = 1 := by
  have lo : (0 : ℝ) < ((nm + n₀ + n₁ : ℤ) : ℝ) := by push_cast; linarith
  have hi : ((nm + n₀ + n₁ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have lo' : 0 < nm + n₀ + n₁ := by exact_mod_cast lo
  have hi' : nm + n₀ + n₁ < 2 := by exact_mod_cast hi
  omega

/-- **Shifting the lift of the frame** by the central element `[2m]` of `G̃L₂⁺(ℝ)` moves every
frame phase by `2m` and every integer `n_k` by `m`: the sum changes by `3m`. -/
theorem sum_shift (nm n₀ n₁ m : ℤ) :
    (nm + m) + (n₀ + m) + (n₁ + m) = nm + n₀ + n₁ + 3 * m := by ring

/-- So only the sum modulo `3` is independent of the lift. -/
theorem sum_mod_three (nm n₀ n₁ m : ℤ) :
    ((nm + m) + (n₀ + m) + (n₁ + m)) % 3 = (nm + n₀ + n₁) % 3 := by
  rw [sum_shift]; omega

/-- **The comparison with a triple of sum `≡ 0 (mod 3)`**: a triple with `Σn = 1` is not a shift
of such a triple. Whether the canonical path, written in the frame of `τ`, has such a triple
depends on whether `Φ^*σ_α ∈ G̃L₂⁺(ℝ)·σ_α`, which is open; this is not formalized. -/
theorem not_shift_of_sum_one {nm n₀ n₁ cm c₀ c₁ : ℤ} (h : nm + n₀ + n₁ = 1)
    (hc : (cm + c₀ + c₁) % 3 = 0) :
    ¬ ∃ m : ℤ, nm = cm + m ∧ n₀ = c₀ + m ∧ n₁ = c₁ + m := by
  rintro ⟨m, rfl, rfl, rfl⟩
  omega

/-! ### Irrationality of the slope ratio (`wallsX:rem:lifts`(iii)) -/

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

/-- **The slope ratio**: `c₁/c₋₁ = sin(θ + 2π/3)/sin(θ − 2π/3) = −(√3 − tan θ)/(√3 + tan θ)`. -/
theorem c_ratio {θ : ℝ} (hc : cos θ ≠ 0) (h3 : √3 + tan θ ≠ 0) :
    sin (θ + 2 * π / 3) / sin (θ - 2 * π / 3) = -(√3 - tan θ) / (√3 + tan θ) := by
  rw [tan_eq_sin_div_cos] at h3 ⊢
  have h3' : √3 * cos θ + sin θ ≠ 0 := by
    intro h; apply h3; field_simp; linarith
  rw [sin_add, sin_sub, sin_two_pi_div_three, cos_two_pi_div_three]
  have hden : sin θ * -(1 / 2) - cos θ * (√3 / 2) ≠ 0 := by
    intro h; apply h3'; linarith
  rw [div_eq_div_iff hden h3]
  field_simp
  ring

/-- The Möbius map `T ↦ −(√3 − T)/(√3 + T)` takes rational values exactly on `√3·ℚ`. -/
theorem ratio_rat_iff {T : ℝ} (h : √3 + T ≠ 0) :
    (∃ q : ℚ, -(√3 - T) / (√3 + T) = q) ↔ ∃ r : ℚ, T = √3 * r := by
  have h3 : (0 : ℝ) < √3 := by positivity
  constructor
  · rintro ⟨q, hq⟩
    rw [div_eq_iff h] at hq
    have hq1 : (q : ℝ) ≠ 1 := by
      intro h1; rw [h1] at hq; linarith
    refine ⟨(1 + q) / (1 - q), ?_⟩
    push_cast
    have : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    field_simp
    linarith
  · rintro ⟨r, rfl⟩
    have hr : (1 : ℝ) + r ≠ 0 := by
      intro hr; apply h; rw [show (r : ℝ) = -1 by linarith]; ring
    refine ⟨(r - 1) / (r + 1), ?_⟩
    push_cast
    have : (r : ℝ) + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring

/-- **`c₁/c₋₁` is irrational iff `tan θ ∉ √3·ℚ`** (for `cos θ ≠ 0`, `√3 + tan θ ≠ 0`). -/
theorem irrational_ratio_iff {θ : ℝ} (hc : cos θ ≠ 0) (h3 : √3 + tan θ ≠ 0) :
    Irrational (sin (θ + 2 * π / 3) / sin (θ - 2 * π / 3)) ↔ ¬ ∃ r : ℚ, tan θ = √3 * r := by
  rw [c_ratio hc h3, ← ratio_rat_iff h3, Irrational]
  simp only [Set.mem_range, not_exists]
  exact forall_congr' fun q ↦ ⟨fun h e ↦ h e.symm, fun h e ↦ h e.symm⟩

/-- **No rational multiple of `π` in `(0, π/6)` has `tan θ ∈ √3·ℚ`** (`wallsX:rem:lifts`(iii)):
otherwise `cos 2θ = 2/(1 + tan²θ) − 1` is rational, so it is one of `0, ±½, ±1` (Niven), while
`½ < cos 2θ < 1`. -/
theorem tan_not_mem {q : ℚ} (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1 / 6) :
    ¬ ∃ r : ℚ, tan (q * π) = √3 * r := by
  rintro ⟨r, hr⟩
  have hπ := pi_pos
  set θ := (q : ℝ) * π with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < π / 6 := by rw [hθ]; nlinarith
  have hcos : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsq : tan θ ^ 2 = 3 * (r : ℝ) ^ 2 := by
    rw [hr, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h2 : cos (2 * θ) = ((2 / (1 + 3 * r ^ 2) - 1 : ℚ) : ℝ) := by
    rw [cos_two_mul, ← inv_one_add_tan_sq hcos, hsq]; push_cast; ring
  have hN := niven (θ := 2 * θ) ⟨2 * q, by rw [hθ]; push_cast; ring⟩ ⟨_, h2⟩
  have hlo : cos (π / 3) < cos (2 * θ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hhi : cos (2 * θ) < cos 0 :=
    cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  rw [cos_pi_div_three] at hlo
  rw [cos_zero] at hhi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
  rcases hN with h | h | h | h | h <;> linarith

/-- **For `θ = qπ ∈ (0, π/6)` the slope ratio is irrational**, so the hypothesis of
`wallsX:thm:reach` holds at every rational multiple of `π`. -/
theorem irrational_of_rat_angle {q : ℚ} (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1 / 6) :
    Irrational (sin (q * π + 2 * π / 3) / sin (q * π - 2 * π / 3)) := by
  have hπ := pi_pos
  have hθ0 : 0 < (q : ℝ) * π := by positivity
  have hθ1 : (q : ℝ) * π < π / 2 := by nlinarith
  have hcos : cos ((q : ℝ) * π) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩).ne'
  have htan : 0 < tan ((q : ℝ) * π) := tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have h3 : √3 + tan ((q : ℝ) * π) ≠ 0 := by positivity
  exact (irrational_ratio_iff hcos h3).mpr (tan_not_mem h0 h1)

/-! ### Density of the forward orbits (`wallsX:thm:reach`) -/

/-- A sequence with step `0 < g < b − a`, started at or below `a`, enters `(a, b)`. -/
theorem step_up {y g a b : ℝ} (hg : 0 < g) (hgab : g < b - a) (hy : y ≤ a) :
    ∃ k : ℕ, y + k * g ∈ Set.Ioo a b := by
  set x := (a - y) / g
  have hx : 0 ≤ x := div_nonneg (by linarith) hg.le
  refine ⟨⌊x⌋₊ + 1, ?_, ?_⟩
  · have h1 := Nat.lt_floor_add_one x
    have : a - y = x * g := by simp only [x]; field_simp
    push_cast
    nlinarith
  · have h2 := Nat.floor_le hx
    have : a - y = x * g := by simp only [x]; field_simp
    push_cast
    nlinarith

theorem forward_orbit_aux {ξ x₀ a b : ℝ} (N : ℕ) {m : ℕ} (hm : 0 < m) {n : ℤ}
    (hg : 0 < m * ξ + n) (hgab : m * ξ + n < b - a) :
    ∃ M : ℕ, N ≤ M ∧ ∃ j : ℤ, x₀ + M * ξ + j ∈ Set.Ioo a b := by
  set g := m * ξ + n
  set j' : ℤ := ⌊a - x₀ - N * g⌋
  obtain ⟨k, hk⟩ := step_up (y := x₀ + N * g + j') hg hgab
    (by have := Int.floor_le (a - x₀ - N * g); linarith)
  refine ⟨(N + k) * m, ?_, (N + k) * n + j', ?_⟩
  · calc N ≤ N + k := Nat.le_add_right N k
      _ ≤ (N + k) * m := Nat.le_mul_of_pos_right _ hm
  · convert hk using 1
    simp only [g]; push_cast; ring

/-- **Forward orbits of an irrational rotation are dense**: for `ξ` irrational, every `x₀`, every
open interval `(a, b)` and every `N` there are `m ≥ N` and `j ∈ ℤ` with `x₀ + mξ + j ∈ (a, b)`. -/
theorem forward_orbit {ξ : ℝ} (hξ : Irrational ξ) (x₀ : ℝ) {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ j : ℤ, x₀ + m * ξ + j ∈ Set.Ioo a b := by
  have hd : Dense (AddSubgroup.closure {ξ, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hξ)
  set δ := min (b - a) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  obtain ⟨g, hgG, hg0, hgδ⟩ := hd.exists_between hδ
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.mp hgG
  simp only [zsmul_eq_mul, mul_one] at hmn
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδab : δ ≤ b - a := min_le_left _ _
  rcases lt_trichotomy m 0 with hm | hm | hm
  · -- `g = (−m)(−ξ) + n`: the orbit of `−ξ` from `−x₀` in `(−b, −a)`
    obtain ⟨M, hM, j, hj⟩ := forward_orbit_aux (ξ := -ξ) (x₀ := -x₀) (a := -b) (b := -a) N
      (m := (-m).toNat) (by omega) (n := n)
      (by rw [show (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) by
            rw [show (((-m).toNat : ℕ) : ℝ) = (((-m).toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
              (by omega)]; push_cast; ring]; linarith)
      (by rw [show (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) by
            rw [show (((-m).toNat : ℕ) : ℝ) = (((-m).toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
              (by omega)]; push_cast; ring]; linarith)
    refine ⟨M, hM, -j, ?_⟩
    obtain ⟨h1, h2⟩ := hj
    constructor <;> push_cast <;> linarith
  · subst hm
    simp only [Int.cast_zero, zero_mul, zero_add] at hmn
    have h0 : (0 : ℝ) < n := by rw [hmn]; exact hg0
    have h1 : (n : ℝ) < 1 := by rw [hmn]; linarith
    have : (0 : ℤ) < n := by exact_mod_cast h0
    have : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  · exact forward_orbit_aux N (m := m.toNat) (by omega) (n := n)
      (by rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by
            rw [show ((m.toNat : ℕ) : ℝ) = ((m.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
              hm.le]]; linarith)
      (by rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by
            rw [show ((m.toNat : ℕ) : ℝ) = ((m.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
              hm.le]]; linarith)

/-- **The flow meets every slice of the target at arbitrarily large times** (`wallsX:thm:reach`,
"Such times exist"): for `u₁(t) = c₁t + A`, `u₋₁(t) = c₋₁t + B` with `c₁ > 0` and `c₋₁/c₁`
irrational, every value `v` of `u₁` modulo `2`, every open interval `(a, b)` and every `T`, there
is `t ≥ T` with `u₁(t) ≡ v` and `u₋₁(t) ∈ (a, b)` modulo `2`. -/
theorem flow_hits {c₁ cm A B v a b : ℝ} (T : ℝ) (hc₁ : 0 < c₁) (hirr : Irrational (cm / c₁))
    (hab : a < b) :
    ∃ t, T ≤ t ∧ (∃ j : ℤ, c₁ * t + A = v + 2 * j) ∧
      ∃ j : ℤ, cm * t + B + 2 * j ∈ Set.Ioo a b := by
  set x₀ := (cm * ((v - A) / c₁) + B) / 2
  obtain ⟨m, hm, j, hj⟩ := forward_orbit hirr x₀ (a := a / 2) (b := b / 2) (by linarith)
    ⌈c₁ * (T - (v - A) / c₁) / 2⌉₊
  have hm' : c₁ * (T - (v - A) / c₁) / 2 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm)
  refine ⟨(v + 2 * m - A) / c₁, ?_, ⟨m, ?_⟩, j, ?_⟩
  · rw [le_div_iff₀ hc₁]
    have : c₁ * (T - (v - A) / c₁) = c₁ * T - (v - A) := by field_simp
    linarith
  · field_simp; push_cast; ring
  · obtain ⟨h1, h2⟩ := hj
    have e : cm * ((v + 2 * m - A) / c₁) + B + 2 * j = 2 * (x₀ + m * (cm / c₁) + j) := by
      simp only [x₀]; field_simp; ring
    rw [e]; constructor <;> linarith

/-- **`wallsX:thm:reach`, the times, for `θ = qπ ∈ (0, π/6)`**: with `c_k = (9/π)sin(θ + 2πk/3)`,
`c₁ > 0`, and the flow `(u₁, u₋₁)` meets every slice `{v} × (a, b)` of the target modulo `2` at
arbitrarily large times. -/
theorem reach_times {q : ℚ} (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1 / 6) (A B v a b T : ℝ)
    (hab : a < b) :
    0 < 9 / π * sin (q * π + 2 * π / 3) ∧
    ∃ t, T ≤ t ∧ (∃ j : ℤ, 9 / π * sin (q * π + 2 * π / 3) * t + A = v + 2 * j) ∧
      ∃ j : ℤ, 9 / π * sin (q * π - 2 * π / 3) * t + B + 2 * j ∈ Set.Ioo a b := by
  have hπ := pi_pos
  have hs : 0 < sin (q * π + 2 * π / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hc₁ : 0 < 9 / π * sin (q * π + 2 * π / 3) := by positivity
  refine ⟨hc₁, flow_hits T hc₁ ?_ hab⟩
  have hs' : sin (q * π - 2 * π / 3) ≠ 0 :=
    (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)).ne
  have hirr := irrational_of_rat_angle h0 h1
  have e : 9 / π * sin (q * π - 2 * π / 3) / (9 / π * sin (q * π + 2 * π / 3)) =
      (sin (q * π + 2 * π / 3) / sin (q * π - 2 * π / 3))⁻¹ := by
    field_simp
  rw [e]
  exact hirr.inv

section Direct

open Complex

/-! ### Thin inequalities (`wallsX:thm:reach`, the table) -/

/-- `Im(W̄₁(W₂ − rW₁)) = Im(W̄₁W₂)` for real `r`: the certificate of `arg W₂ > arg W₁` uses the
class identity for `W₂ − 6W₁` and has no cancellation. -/
theorem im_conj_sub_real (W₁ W₂ : ℂ) (r : ℝ) :
    (conj W₁ * (W₂ - r * W₁)).im = (conj W₁ * W₂).im := by
  simp only [mul_sub, sub_im, mul_left_comm (conj W₁) (r : ℂ), Complex.conj_mul', mul_im,
    ofReal_re, ofReal_im]
  norm_cast; simp

/-- If `|arg w − arg z| < π` and `Im(z̄w) > 0`, then `arg z < arg w`. -/
theorem arg_lt_of_im_pos {z w : ℂ} (hd : |w.arg - z.arg| < π) (h : 0 < (conj z * w).im) :
    z.arg < w.arg := by
  rw [GluedGeometric.im_conj_mul] at h
  have hn : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  have hs : 0 < Real.sin (w.arg - z.arg) := pos_of_mul_pos_right h hn
  rw [abs_lt] at hd
  by_contra hle
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := w.arg - z.arg) (by linarith) (by linarith)
  linarith

/-! ### The final estimate of `wallsX:prop:direct` -/

/-- `Im(e^{−iπφ_x} · re^{iπφ}) = r Real.sin π(φ − φ_x)`. -/
theorem im_rot (r φ φx : ℝ) :
    (exp (↑(-(π * φx)) * I) * ((r : ℂ) * exp (↑(π * φ) * I))).im = r * Real.sin (π * (φ - φx)) := by
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← ofReal_add, im_ofReal_mul,
    exp_ofReal_mul_I_im]
  ring_nf

/-- **Positive `Im_x` means larger phase in the heart**: for `φ > ψ`, `φ_x ≤ ψ + 1` and `r > 0`,
`Im(e^{−iπφ_x}re^{iπφ}) > 0` gives `φ > φ_x`. -/
theorem phase_gt_of_im_pos {r φ φx ψ : ℝ} (hr : 0 < r) (h1 : ψ < φ) (h4 : φx ≤ ψ + 1)
    (h : 0 < (exp (↑(-(π * φx)) * I) * ((r : ℂ) * exp (↑(π * φ) * I))).im) : φx < φ := by
  rw [im_rot] at h
  have hs : 0 < Real.sin (π * (φ - φx)) := pos_of_mul_pos_right h hr.le
  by_contra hle
  have hπ := pi_pos
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := π * (φ - φx)) (by nlinarith) (by nlinarith)
  linarith

/-- (D2) gives `Im_x Z(𝒪(−1)[4]) > 0`: a charge `re^{iπφ_F}` with `φ_x < φ_F < φ_x + 1`. -/
theorem im_rot_pos {r φF φx : ℝ} (hr : 0 < r) (h1 : φx < φF) (h2 : φF < φx + 1) :
    0 < (exp (↑(-(π * φx)) * I) * ((r : ℂ) * exp (↑(π * φF) * I))).im := by
  rw [im_rot]
  have hπ := pi_pos
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))

/-- **The quotient analysis of `wallsX:prop:direct`, through the charge.** A nonzero proper
quotient `Q` of `𝒪_x` (a quotient of `I_x(1)[1]`) has charge
`Z(Q) = dim W″·Z(𝒪[1]) + Z(Q′_A) + Z(Q′_{−1})` with `dim W″ ≤ dim H⁰(I_x(1)) = 5`,
`Q′_{−1} ∈ {0, 𝒪(−1)[4]}`, and `W″ = 0` when `Q′_A = 0` (the injectivity of
`Hom(G, 𝒪[2]) → Hom(k_x, 𝒪[2])`); `Im_x(z) = Im(e^{−iπφ_x}z)`. -/
structure DirectQuotient (φx : ℝ) (zO zF : ℂ) where
  /-- `dim W″` -/
  d : ℕ
  /-- `Z(Q′_A)` -/
  zA : ℂ
  /-- `Z(Q′_{−1})` -/
  zm : ℂ
  d_le : d ≤ 5
  zm_cases : zm = 0 ∨ zm = zF
  /-- either `Q′_A = 0`, and then `W″ = 0`, or `Q′_A ≠ 0`, and then (D3) applies to it. -/
  A_cases : (zA = 0 ∧ d = 0) ∨
    5 * max 0 (-(exp (↑(-(π * φx)) * I) * zO).im) < (exp (↑(-(π * φx)) * I) * zA).im
  /-- `Q ≠ 0` -/
  ne_zero : (d : ℂ) * zO + zA + zm ≠ 0

/-- **`wallsX:prop:direct`, the final estimate**: with (D2) (`Im_x Z(𝒪(−1)[4]) > 0`), every such
quotient has `Im_x Z(Q) > 0`. -/
theorem DirectQuotient.im_pos {φx : ℝ} {zO zF : ℂ} (D : DirectQuotient φx zO zF)
    (hF : 0 < (exp (↑(-(π * φx)) * I) * zF).im) :
    0 < (exp (↑(-(π * φx)) * I) * ((D.d : ℂ) * zO + D.zA + D.zm)).im := by
  set u := exp (↑(-(π * φx)) * I)
  have hsplit : (u * ((D.d : ℂ) * zO + D.zA + D.zm)).im =
      D.d * (u * zO).im + (u * D.zA).im + (u * D.zm).im := by
    simp only [mul_add, add_im, mul_left_comm u (D.d : ℂ), mul_im, natCast_re, natCast_im,
      zero_mul]
    ring
  rw [hsplit]
  have hzm : 0 ≤ (u * D.zm).im := by
    rcases D.zm_cases with h | h <;> rw [h]
    · simp
    · exact hF.le
  rcases D.A_cases with ⟨hA, hd⟩ | hA
  · have hne := D.ne_zero
    rw [hA, hd] at hne ⊢
    simp only [Nat.cast_zero, zero_mul, zero_add, mul_zero, zero_im] at hne ⊢
    rcases D.zm_cases with h | h
    · exact absurd h hne
    · rw [h]; exact hF
  · have hd5 : (D.d : ℝ) ≤ 5 := by exact_mod_cast D.d_le
    have hd0 : (0 : ℝ) ≤ D.d := Nat.cast_nonneg _
    have hm1 : -(u * zO).im ≤ max 0 (-(u * zO).im) := le_max_right _ _
    have hm0 : 0 ≤ max 0 (-(u * zO).im) := le_max_left _ _
    nlinarith

/-- **`wallsX:prop:direct`**: every nonzero proper quotient of `𝒪_x` in the heart
`P(ψ, ψ + 1] ∋ 𝒪_x` has phase larger than `φ_x` (given the subobject analysis: every nonzero
subobject contains `𝒪(1)`, so the proper quotients are those of `I_x(1)[1]`). -/
theorem DirectQuotient.phase_gt {φx ψ rF φF r φ : ℝ} {zO : ℂ}
    (D : DirectQuotient φx zO ((rF : ℂ) * exp (↑(π * φF) * I)))
    (hrF : 0 < rF) (hD2 : φx < φF) (hF : φF ≤ ψ + 1) (hx : ψ < φx) (hr : 0 < r)
    (hQ : (D.d : ℂ) * zO + D.zA + D.zm = (r : ℂ) * exp (↑(π * φ) * I)) (h1 : ψ < φ) :
    φx < φ := by
  have hpos := D.im_pos (im_rot_pos hrF hD2 (by linarith))
  rw [hQ] at hpos
  exact phase_gt_of_im_pos hr h1 (by linarith) hpos

end Direct

/-! ### The canonical path (`wallsX:prop:canonical`) -/

/-- **The inputs of `wallsX:prop:canonical`** along the canonical natural path: the predicates
"glued from `𝔻_θ` up to rotation at `t`" and "some skyscraper is `σ_t`-semistable", the gaps
`g_{a,0}`, `g_{−1,0}` and the bound `ĝ`, with
* (1) glued ⇒ `g_{a,0} > 0`; glued and a semistable skyscraper ⇒ `g_{−1,0} ≤ 4`
  (`Hom(𝒪(k), 𝒪_x) ≠ 0 ≠ Hom(𝒪_x, 𝒪(k)[4])`, the `𝒪(k)` stable);
* (2) `g_{a,0} ≤ ĝ` (`φ⁺(ι^!𝒪) ≥ ½`, every smooth `X`);
* `g_{−1,0}(t) ≥ rt + 4/3 − e(t)` for `t ≥ T′` with `r = c₀ − c₋₁`,
  `e = (arcsin ε₀ + arcsin ε₋₁)/π` (`lem:exc-error`(2));
* `ĝ(T′) < 0` (certified in ball arithmetic, the lift fixed by `lem:phase-error`). -/
structure CanonicalInputs where
  Glued : ℝ → Prop
  SkySemistable : ℝ → Prop
  ga0 : ℝ → ℝ
  ghat : ℝ → ℝ
  gm10 : ℝ → ℝ
  ε₀ : ℝ → ℝ
  εm : ℝ → ℝ
  r : ℝ
  T' : ℝ
  glued_pos : ∀ t, Glued t → 0 < ga0 t
  sky_le : ∀ t, Glued t → SkySemistable t → gm10 t ≤ 4
  le_ghat : ∀ t, ga0 t ≤ ghat t
  lower : ∀ t, T' ≤ t → r * t + 4 / 3 - (arcsin (ε₀ t) + arcsin (εm t)) / π ≤ gm10 t
  ghat_neg : ghat T' < 0
  r_nonneg : 0 ≤ r

/-- `g_{−1,0}(t) > 4` for `t ≥ T′` once `rT′ > 11/3`: `e(t) ≤ 1` since `arcsin ≤ π/2`. -/
theorem CanonicalInputs.gap_gt (C : CanonicalInputs) (h : 11 / 3 < C.r * C.T') :
    ∀ t, C.T' ≤ t → 4 < C.gm10 t := by
  intro t ht
  have hπ := pi_pos
  have he : (arcsin (C.ε₀ t) + arcsin (C.εm t)) / π ≤ 1 := by
    rw [div_le_one hπ]; linarith [arcsin_le_pi_div_two (C.ε₀ t), arcsin_le_pi_div_two (C.εm t)]
  have := C.lower t ht
  have : C.r * C.T' ≤ C.r * t := mul_le_mul_of_nonneg_left ht C.r_nonneg
  linarith

/-- **`wallsX:prop:canonical`(2), the logic**: if `rT′ > 11/3`, the canonical path is not glued
at `T′`; at no glued time `t ≥ T′` is a skyscraper semistable; so no time `t_g` exists from which
the path is glued and at which a skyscraper is semistable (in particular, no geometric condition
is joined to the tail through glued conditions). -/
theorem CanonicalInputs.no_join (C : CanonicalInputs) (h : 11 / 3 < C.r * C.T') :
    ¬ C.Glued C.T' ∧ (∀ t, C.T' ≤ t → C.Glued t → ¬ C.SkySemistable t) ∧
      ¬ ∃ tg, (∀ t, tg ≤ t → C.Glued t) ∧ C.SkySemistable tg := by
  have notT : ¬ C.Glued C.T' := fun hg ↦ by
    have := C.glued_pos _ hg; have := C.le_ghat C.T'; have := C.ghat_neg; linarith
  have late : ∀ t, C.T' ≤ t → C.Glued t → ¬ C.SkySemistable t := fun t ht hg hs ↦ by
    have := C.sky_le t hg hs; have := C.gap_gt h t ht; linarith
  refine ⟨notT, late, ?_⟩
  rintro ⟨tg, hgl, hs⟩
  rcases le_or_gt C.T' tg with h1 | h1
  · exact late tg h1 (hgl tg le_rfl) hs
  · exact notT (hgl C.T' h1.le)

/-- **The rate**: `c₀ − c₋₁ = (9/π)((3/2) sin θ + (√3/2) cos θ)`. -/
theorem rate_eq (θ : ℝ) :
    9 / π * sin θ - 9 / π * sin (θ - 2 * π / 3) =
      9 / π * (3 / 2 * sin θ + √3 / 2 * cos θ) := by
  rw [sin_sub, sin_two_pi_div_three, cos_two_pi_div_three]; ring

/-- **A lower bound for the rate at `θ = xπ`**, `0 < x ≤ 1/18`, from `sin y > y − y³/6`,
`cos y ≥ 1 − y²/2`, `√3 > 1.732` and `3.1415 < π < 3.1416`. -/
theorem rate_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 18) :
    27 / 2 * (x - x ^ 3 * 3.1416 ^ 2 / 6) + 9 / 3.1416 * (1.732 / 2) * (1 - x ^ 2 * 3.1416 ^ 2 / 2)
      ≤ 9 / π * (3 / 2 * sin (x * π) + √3 / 2 * cos (x * π)) := by
  have hπ0 := pi_gt_d4
  have hπ1 := pi_lt_d4
  have hπ := pi_pos
  have hs := sin_gt_sub_cube (x := x * π) (by positivity)
  have hc := one_sub_sq_div_two_le_cos (x := x * π)
  have h3 : (1.732 : ℝ) < √3 := by
    rw [show (1.732 : ℝ) = √(1.732 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hπsq : π ^ 2 < 3.1416 ^ 2 := by nlinarith
  -- the sine term
  have t1 : 27 / 2 * (x - x ^ 3 * 3.1416 ^ 2 / 6) ≤ 9 / π * (3 / 2 * sin (x * π)) := by
    have : x * π - (x * π) ^ 3 / 6 = π * (x - x ^ 3 * π ^ 2 / 6) := by ring
    rw [this] at hs
    have h' : x - x ^ 3 * 3.1416 ^ 2 / 6 ≤ x - x ^ 3 * π ^ 2 / 6 := by
      have : x ^ 3 * π ^ 2 ≤ x ^ 3 * 3.1416 ^ 2 :=
        mul_le_mul_of_nonneg_left hπsq.le (by positivity)
      linarith
    rw [show 9 / π * (3 / 2 * sin (x * π)) = 27 / 2 * (sin (x * π) / π) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_div_iff₀ hπ]; nlinarith
  -- the cosine term
  have t2 : 9 / 3.1416 * (1.732 / 2) * (1 - x ^ 2 * 3.1416 ^ 2 / 2) ≤
      9 / π * (√3 / 2 * cos (x * π)) := by
    have hc' : 1 - x ^ 2 * 3.1416 ^ 2 / 2 ≤ cos (x * π) := by
      have : x ^ 2 * π ^ 2 ≤ x ^ 2 * 3.1416 ^ 2 :=
        mul_le_mul_of_nonneg_left hπsq.le (by positivity)
      have : (x * π) ^ 2 = x ^ 2 * π ^ 2 := by ring
      linarith
    have hpos : 0 ≤ 1 - x ^ 2 * 3.1416 ^ 2 / 2 := by nlinarith
    have hq : 9 / 3.1416 ≤ 9 / π := div_le_div_of_nonneg_left (by norm_num) hπ hπ1.le
    rw [show 9 / π * (√3 / 2 * cos (x * π)) = 9 / π * (√3 / 2) * cos (x * π) by ring]
    apply mul_le_mul _ hc' hpos (by positivity)
    exact mul_le_mul hq (by linarith) (by norm_num) (by positivity)
  rw [mul_add]
  linarith

/-- The rate bound at `θ = n°` gives `(c₀ − c₋₁)T′ > 11/3`. -/
theorem rate_gt {n T' : ℝ} (hn0 : 0 < n) (hn1 : n ≤ 10) (hT : 0 ≤ T')
    (h : 11 / 3 < T' * (27 / 2 * (n / 180 - (n / 180) ^ 3 * 3.1416 ^ 2 / 6) +
      9 / 3.1416 * (1.732 / 2) * (1 - (n / 180) ^ 2 * 3.1416 ^ 2 / 2))) :
    11 / 3 < (9 / π * sin (n / 180 * π) - 9 / π * sin (n / 180 * π - 2 * π / 3)) * T' := by
  rw [rate_eq]
  have := rate_lower (x := n / 180) (by positivity) (by linarith)
  nlinarith

/-- `θ = 2°`, `T′ = 4`. -/
theorem rate_2 : 11 / 3 < (9 / π * sin (2 / 180 * π) - 9 / π * sin (2 / 180 * π - 2 * π / 3)) * 4 :=
  rate_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `θ = 3°`, `T′ = 14/5`. -/
theorem rate_3 :
    11 / 3 < (9 / π * sin (3 / 180 * π) - 9 / π * sin (3 / 180 * π - 2 * π / 3)) * (14 / 5) :=
  rate_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `θ = 5°`, `T′ = 44/25`. -/
theorem rate_5 :
    11 / 3 < (9 / π * sin (5 / 180 * π) - 9 / π * sin (5 / 180 * π - 2 * π / 3)) * (44 / 25) :=
  rate_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `θ = 7°`, `T′ = 5/4`. -/
theorem rate_7 :
    11 / 3 < (9 / π * sin (7 / 180 * π) - 9 / π * sin (7 / 180 * π - 2 * π / 3)) * (5 / 4) :=
  rate_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`wallsX:prop:canonical` at `θ ∈ {2°, 3°, 5°, 7°}`**, on every smooth cubic fourfold: with
the rate `r = c₀ − c₋₁` at `θ = n°` and the certified `ĝ(T′) < 0` (fields of `C`), the canonical
path does not join a time with a semistable skyscraper to its tail through glued conditions. -/
theorem canonical_no_join {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7) (C : CanonicalInputs)
    (hr : C.r = 9 / π * sin ((n : ℝ) / 180 * π) - 9 / π * sin ((n : ℝ) / 180 * π - 2 * π / 3))
    (hT : C.T' = if n = 2 then 4 else if n = 3 then 14 / 5 else if n = 5 then 44 / 25 else 5 / 4) :
    ¬ ∃ tg, (∀ t, tg ≤ t → C.Glued t) ∧ C.SkySemistable tg := by
  refine (C.no_join ?_).2.2
  rw [hr, hT]
  rcases hn with rfl | rfl | rfl | rfl
  · simpa using rate_2
  · simpa using rate_3
  · simpa using rate_5
  · simpa using rate_7

end K3Atoms.WallsFourfold
