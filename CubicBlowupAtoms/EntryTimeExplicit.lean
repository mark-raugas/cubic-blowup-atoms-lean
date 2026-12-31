/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Explicit entry times: the elementary steps

Supports the explicit entry-time theorem `thm:entry-explicit` of the follow-on paper
"Atoms of cubic threefolds and fourfolds under blow-up" (cubic fourfold and cubic threefold, natural
glued paths), with Lemmas `lem:phase-error`, `lem:path-extension`, `lem:exc-error` and
`lem:atom-error`. The analytic inputs (certified constants for the Laplace and Mellin–Barnes
remainders) are computed in ball arithmetic outside Lean; here we prove the elementary steps that
turn them into an entry time.

## Main results

* `abs_arg_one_add_le`: for `‖η‖ < 1`, `|arg (1 + η)| ≤ arcsin ‖η‖` (phase error of a charge
  `L (1 + η)` against its leading term `L`), and `arg_mul_one_add_mod`;
* `lift_sub_lift_near` (with `exists_const_even_of_near`): the continuous-lift half of
  `lem:phase-error`: along continuous lifts on a preconnected set one integer `m` serves;
* `norm_eq_of_conj_equivariant`: an `ℝ`-linear map `f : ℂ → ℂ` with `f (ζ w) = conj ζ · f w` for
  a non-real `ζ` is `w ↦ conj w · f 1`; hence `‖f w‖ = ‖f 1‖ ‖w‖`. Applied to `f = c₂ ∘ ϖ⁻¹`,
  where `ϖ ∘ Ψ = ζ₃ ϖ` and `c₂ ∘ Ψ = ζ₃² c₂` on the `A₂` lattice, this is the statement that
  `|c₂(v)/ϖ(v)|` does not depend on `v` (Lemma `lem:atom-meijer`);
* `entry_of_lower_bound`, `gt_two_of_sInf_lt`, `all_gt_two_of_sup'_lt`: the certified entry
  times `T_g` of `thm:entry-explicit` and `t₀ = max_g T_g`; `not_gt_of_upper_bound`: the
  failure time `T⁻`;
* `glue_a`, `glue_b`, `glue_c`, `pos_of_ne_zero_of_pos`, `mul_one_add_ne_zero`: the steps of
  `lem:path-extension` (gaps `> 2` suffice for the gluing vanishings; `h_t ∈ GL⁺₂(ℝ)` when the
  atom error is `< 1`);
* `window_Y`, `window_X`, `atom_window`: the boundary-ray contours of `lem:exc-error` on the full
  windows `0 < θ < π/2` (`Y`) and `0 < θ < π/6` (`X`), and the range of `lem:atom-error`;
* `Zalpha_axes`, `iShriekO_coords`, `varpi_frame`, `phase_fn_half`, `betaX`: the fourfold
  intercepts of type (a), (b): `Z_α` is real on `ℝ(2λ₁ + λ₂)` and imaginary on `ℝλ₂`,
  `[i^!O] ↦ 3λ₂`, `h_∞` fixes the phases `1/2, 1, 3/2, −2` (given `0`), and
  `β_{a,0} = θ/π − 1`, `β_{a,1} = θ/π − 1/6`, `β_b = −θ/π − 2/3`.

Not formalized: the analytic lemmas (Laplace and Mellin–Barnes bounds), the ball-arithmetic
certificates, and the categorical inputs (the phase bounds of `prop:G4-bounds`, the gluing
theorems), which enter only through the statements above.

## References

* arXiv:2608.12191v4, Prop. `prop:entry-criterion`, `prop:natural-tail`; the follow-on paper,
  `prop:G4-bounds`, `thm:entry-explicit`, `lem:phase-error`, `lem:path-extension`,
  `lem:exc-error`, `lem:atom-error`, `lem:atom-meijer`.
-/

@[expose] public section

namespace K3Atoms.EntryTimeExplicit

open Complex

/-- `|Im w| ≤ ‖w‖ ‖w − 1‖`: the distance from `1` to the line `ℝ w` is at most `|w − 1|`. -/
theorem abs_im_le_norm_mul (w : ℂ) : |w.im| ≤ ‖w‖ * ‖w - 1‖ := by
  have h : (starRingEnd ℂ w * (w - 1)).im = w.im := by
    simp [mul_sub, Complex.mul_im]
    ring
  calc |w.im| = |(starRingEnd ℂ w * (w - 1)).im| := by rw [h]
    _ ≤ ‖starRingEnd ℂ w * (w - 1)‖ := Complex.abs_im_le_norm _
    _ = ‖w‖ * ‖w - 1‖ := by rw [norm_mul, Complex.norm_conj]

/-- Phase error of `1 + η`: `|arg (1 + η)| ≤ arcsin ‖η‖` for `‖η‖ < 1`. -/
theorem abs_arg_one_add_le {η : ℂ} (hη : ‖η‖ < 1) :
    |arg (1 + η)| ≤ Real.arcsin ‖η‖ := by
  set w : ℂ := 1 + η with hw
  have hre : 0 < w.re := by
    have := Complex.abs_re_le_norm η
    have : -‖η‖ ≤ η.re := by linarith [neg_abs_le η.re]
    simp only [hw, Complex.add_re, Complex.one_re]
    linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [Complex.arg_of_re_nonneg hre.le]
  have hq : |w.im / ‖w‖| ≤ ‖η‖ := by
    rw [abs_div, abs_of_pos hnorm, div_le_iff₀ hnorm]
    have := abs_im_le_norm_mul w
    have h1 : w - 1 = η := by simp [hw]
    rw [h1] at this
    linarith
  -- `|arcsin x| = arcsin |x|`, and `arcsin` is monotone
  have habs : |Real.arcsin (w.im / ‖w‖)| = Real.arcsin |w.im / ‖w‖| := by
    rcases le_total 0 (w.im / ‖w‖) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.mpr h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.mpr h), Real.arcsin_neg]
  rw [habs]
  exact Real.monotone_arcsin hq

/-- An `ℝ`-linear map `f : ℂ → ℂ` intertwining multiplication by a non-real `ζ` with
multiplication by `conj ζ` is `w ↦ conj w · f 1`. -/
theorem eq_conj_mul_of_conj_equivariant (f : ℂ →ₗ[ℝ] ℂ) {ζ : ℂ} (hζ : ζ.im ≠ 0)
    (hf : ∀ w, f (ζ * w) = starRingEnd ℂ ζ * f w) (w : ℂ) :
    f w = starRingEnd ℂ w * f 1 := by
  have hdec : ∀ u : ℂ, f u = u.re • f 1 + u.im • f I := by
    intro u
    conv_lhs => rw [← Complex.re_add_im u]
    have : (u.re : ℂ) + u.im * I = u.re • (1 : ℂ) + u.im • I := by
      simp [Complex.real_smul]
    rw [this, map_add, map_smul, map_smul]
  -- at `w = 1`: `f ζ = conj ζ · f 1` gives `f I = -I · f 1`
  have h1 := hf 1
  rw [mul_one, hdec ζ] at h1
  have hI : f I = -I * f 1 := by
    have hc : starRingEnd ℂ ζ = (ζ.re : ℂ) - ζ.im * I := by
      apply Complex.ext <;> simp
    rw [hc, Complex.real_smul, Complex.real_smul] at h1
    have hζ' : (ζ.im : ℂ) ≠ 0 := by exact_mod_cast hζ
    apply mul_left_cancel₀ hζ'
    linear_combination h1
  rw [hdec w, hI, Complex.real_smul, Complex.real_smul]
  have hc : starRingEnd ℂ w = (w.re : ℂ) - w.im * I := by
    apply Complex.ext <;> simp
  rw [hc]
  ring

/-- Hence `‖f w‖ = ‖f 1‖ ‖w‖`: the ratio `|f w| / |w|` is constant. -/
theorem norm_eq_of_conj_equivariant (f : ℂ →ₗ[ℝ] ℂ) {ζ : ℂ} (hζ : ζ.im ≠ 0)
    (hf : ∀ w, f (ζ * w) = starRingEnd ℂ ζ * f w) (w : ℂ) :
    ‖f w‖ = ‖f 1‖ * ‖w‖ := by
  rw [eq_conj_mul_of_conj_equivariant f hζ hf w, norm_mul, Complex.norm_conj, mul_comm]

/-- The certified entry time: a linear lower bound with antitone error that exceeds `2` at `T`
exceeds `2` for all later times. -/
theorem entry_of_lower_bound {g e : ℝ → ℝ} {r β T : ℝ} (hr : 0 < r)
    (he : AntitoneOn e (Set.Ici T)) (hg : ∀ t, T ≤ t → r * t + β - e t ≤ g t)
    (hT : 2 < r * T + β - e T) : ∀ t, T ≤ t → 2 < g t := by
  intro t ht
  have h1 : e t ≤ e T := he (Set.mem_Ici.mpr le_rfl) ht ht
  have h2 : r * T ≤ r * t := mul_le_mul_of_nonneg_left ht hr.le
  linarith [hg t ht]

/-- The certified failure time: an upper bound `≤ 2` shows that the inequality fails. -/
theorem not_gt_of_upper_bound {g : ℝ → ℝ} {e : ℝ → ℝ} {r β t : ℝ}
    (hg : g t ≤ r * t + β + e t) (ht : r * t + β + e t ≤ 2) : ¬ 2 < g t := by
  linarith

/-- The phase bound in the form used for the gaps: if `Z = L (1 + η)` with `‖η‖ < 1`, the
argument of `Z` differs from that of `L` by at most `arcsin ‖η‖` modulo `2π`. -/
theorem arg_mul_one_add_mod {L η : ℂ} (hL : L ≠ 0) (hη : ‖η‖ < 1) :
    ∃ k : ℤ, |arg (L * (1 + η)) - arg L - 2 * Real.pi * k| ≤ Real.arcsin ‖η‖ := by
  have h1 : (1 + η) ≠ 0 := by
    intro h
    have : η = -1 := by linear_combination h
    rw [this] at hη
    simp at hη
  obtain ⟨k, hk⟩ : ∃ k : ℤ, arg (L * (1 + η)) = arg L + arg (1 + η) + 2 * Real.pi * k := by
    have := Complex.arg_mul_coe_angle hL h1
    rw [← Real.Angle.coe_add] at this
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub).mp this
    exact ⟨k, by linarith⟩
  refine ⟨k, ?_⟩
  rw [hk]
  have : arg L + arg (1 + η) + 2 * Real.pi * k - arg L - 2 * Real.pi * k = arg (1 + η) := by ring
  rw [this]
  exact abs_arg_one_add_le hη

/-! ## The continuous-lift half of `lem:phase-error` -/

/-- For an integer `a`, `|2a + 1| ≥ 1` in `ℝ`: an odd integer is at distance `≥ 1` from `0`. -/
theorem one_le_abs_two_mul_add_one (a : ℤ) : 1 ≤ |(2 * (a : ℝ) + 1)| := by
  rcases le_or_gt 0 a with h | h
  · have : (0 : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]
    linarith

/-- A continuous function on a preconnected set whose values lie within `1/2` of even integers
stays within `1/2` of one even integer: the intervals `2m + [−1/2, 1/2]` are disjoint and closed. -/
theorem exists_const_even_of_near {I : Set ℝ} (hI : IsPreconnected I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) (h : ∀ t ∈ I, ∃ m : ℤ, |f t - 2 * m| ≤ 1 / 2) :
    ∃ m : ℤ, ∀ t ∈ I, |f t - 2 * m| ≤ 1 / 2 := by
  rcases I.eq_empty_or_nonempty with hE | ⟨t₀, ht₀⟩
  · exact ⟨0, by simp [hE]⟩
  obtain ⟨m, hm⟩ := h t₀ ht₀
  refine ⟨m, fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := h t ht
  have himg : IsPreconnected (f '' I) := hI.image f hf
  -- if `n ≠ m`, the odd integer between `2m` and `2n` is a value of `f` on `I`
  have key : ∀ y : ℝ, y ∈ f '' I → ∀ a : ℤ, y = 2 * (a : ℝ) + 1 → False := by
    rintro y ⟨s, hs, rfl⟩ a hy
    obtain ⟨k, hk⟩ := h s hs
    have h1 := one_le_abs_two_mul_add_one (a - k)
    have : (2 * ((a - k : ℤ) : ℝ) + 1) = f s - 2 * k := by push_cast; linarith
    rw [this] at h1
    linarith
  rcases lt_trichotomy n m with hnm | rfl | hnm
  · -- `f t ≤ 2n + 1/2 < 2n + 1 ≤ 2m - 1 < f t₀`
    have hn' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hy : 2 * (n : ℝ) + 1 ∈ f '' I := by
      apply himg.Icc_subset (Set.mem_image_of_mem f ht) (Set.mem_image_of_mem f ht₀)
      constructor
      · linarith [(abs_le.mp hn).2]
      · linarith [(abs_le.mp hm).1]
    exact (key _ hy n rfl).elim
  · exact hn
  · have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hnm
    have hy : 2 * (m : ℝ) + 1 ∈ f '' I := by
      apply himg.Icc_subset (Set.mem_image_of_mem f ht₀) (Set.mem_image_of_mem f ht)
      constructor
      · linarith [(abs_le.mp hm).2]
      · linarith [(abs_le.mp hn).1]
    exact (key _ hy m rfl).elim

/-- **Lemma `lem:phase-error`, continuous-lift half.** Let `φ`, `ψ` be continuous on a
preconnected set `I`, with `π φ t` a determination of `arg (L t (1 + η t))` and `π ψ t` one of
`arg (L t)`, where `L t ≠ 0` and `‖η t‖ < 1`. Then one integer `m` serves for all of `I`:
`|φ t − ψ t − 2m| ≤ arcsin ‖η t‖ / π`. -/
theorem lift_sub_lift_near {I : Set ℝ} (hI : IsPreconnected I) {L η : ℝ → ℂ} {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hψ : ContinuousOn ψ I) (hL : ∀ t ∈ I, L t ≠ 0)
    (hη : ∀ t ∈ I, ‖η t‖ < 1)
    (hφl : ∀ t ∈ I, ∃ k : ℤ, Real.pi * φ t = arg (L t * (1 + η t)) + 2 * Real.pi * k)
    (hψl : ∀ t ∈ I, ∃ k : ℤ, Real.pi * ψ t = arg (L t) + 2 * Real.pi * k) :
    ∃ m : ℤ, ∀ t ∈ I, |φ t - ψ t - 2 * m| ≤ Real.arcsin ‖η t‖ / Real.pi := by
  have hpi := Real.pi_pos
  -- pointwise integer with the sharp bound
  have hpt : ∀ t ∈ I, ∃ m : ℤ, |φ t - ψ t - 2 * m| ≤ Real.arcsin ‖η t‖ / Real.pi := by
    intro t ht
    obtain ⟨k, hk⟩ := arg_mul_one_add_mod (hL t ht) (hη t ht)
    obtain ⟨k₁, h₁⟩ := hφl t ht
    obtain ⟨k₂, h₂⟩ := hψl t ht
    refine ⟨k + k₁ - k₂, ?_⟩
    have e : φ t - ψ t - 2 * ((k + k₁ - k₂ : ℤ) : ℝ) =
        (arg (L t * (1 + η t)) - arg (L t) - 2 * Real.pi * k) / Real.pi := by
      field_simp
      push_cast
      linarith
    rw [e, abs_div, abs_of_pos hpi]
    exact div_le_div_of_nonneg_right hk hpi.le
  have hhalf : ∀ t ∈ I, Real.arcsin ‖η t‖ / Real.pi ≤ 1 / 2 := by
    intro t _
    rw [div_le_iff₀ hpi]
    linarith [Real.arcsin_le_pi_div_two ‖η t‖]
  obtain ⟨m, hm⟩ := exists_const_even_of_near hI (hφ.sub hψ) (fun t ht ↦ by
    obtain ⟨n, hn⟩ := hpt t ht
    exact ⟨n, hn.trans (hhalf t ht)⟩)
  refine ⟨m, fun t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ := hpt t ht
  -- `n = m`: both even integers are within `1/2` of `φ t − ψ t`
  have h1 := hm t ht
  simp only [Pi.sub_apply] at h1
  have h2 := hn.trans (hhalf t ht)
  have : n = m := by
    have hb : |(n : ℝ) - m| < 1 := by
      rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
        (abs_le.mp h2).1, (abs_le.mp h2).2]
    have : |n - m| < 1 := by exact_mod_cast hb
    have := abs_lt.mp this
    omega
  rw [← this]; exact hn

/-! ## Entry at `max_g T_g` (Lemma `lem:path-extension`, Theorem `thm:entry-explicit`) -/

/-- For `t` beyond the infimum `T_g` of the times `T > T₀` with `r T + β − e T > 2`, the gap
exceeds `2`, when `g ≥ r t + β − e t` on `(T₀, ∞)` and `e` is antitone there. -/
theorem gt_two_of_sInf_lt {g e : ℝ → ℝ} {r β T₀ t : ℝ} (hr : 0 ≤ r)
    (he : AntitoneOn e (Set.Ioi T₀)) (hg : ∀ s, T₀ < s → r * s + β - e s ≤ g s)
    (ht : sInf {T | T₀ < T ∧ 2 < r * T + β - e T} < t)
    (hne : {T | T₀ < T ∧ 2 < r * T + β - e T}.Nonempty) : 2 < g t := by
  obtain ⟨T, ⟨hT₀, hT⟩, hTt⟩ := exists_lt_of_csInf_lt hne ht
  have htT : T₀ < t := hT₀.trans hTt
  have h1 : e t ≤ e T := he hT₀ htT hTt.le
  have h2 : r * T ≤ r * t := mul_le_mul_of_nonneg_left hTt.le hr
  linarith [hg t htT]

/-- **`t₀ = max_g T_g`** for a finite family of gaps: past the largest entry time every gap
exceeds `2`. -/
theorem all_gt_two_of_sup'_lt {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {g : ι → ℝ → ℝ}
    {T : ι → ℝ} (h : ∀ i ∈ s, ∀ t, T i < t → 2 < g i t) {t : ℝ} (ht : s.sup' hs T < t) :
    ∀ i ∈ s, 2 < g i t :=
  fun i hi ↦ h i hi t (lt_of_le_of_lt (Finset.le_sup' T hi) ht)

/-- The gluing step of `prop:natural-tail` with gaps `> 2`, case (a): if
`−φ < k ≤ 1 − φ` and `φ − φ⁺ > 2`, the phases `φ⁺ + k + m` of `i^!E[k + m]` are negative for
`m ≤ 1`. -/
theorem glue_a {φ φp : ℝ} {k m : ℤ} (hk : (k : ℝ) ≤ 1 - φ) (hm : m ≤ 1) (hg : 2 < φ - φp) :
    φp + k + m < 0 := by
  have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  linarith

/-- Case (b): for `a ∈ P(0,1]`, the phases of `a[m − k]` are `≤ 1 + m − k`, which is below
`φ⁻(i^*E)` when `−φ < k`, `m ≤ 1` and `φ⁻ − φ > 2`. -/
theorem glue_b {φ φm : ℝ} {k m : ℤ} (hk : -φ < k) (hm : m ≤ 1) (hg : 2 < φm - φ) :
    1 + (m : ℝ) - k < φm := by
  have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  linarith

/-- Case (c): for shifts `−φᵢ < kᵢ ≤ 1 − φᵢ` and a gap `φ_k − φ_j > 2`, the degree
`m + k_k − k_j` is negative for `m ≤ 1`, so `Hom` between strong exceptional objects vanishes. -/
theorem glue_c {φj φk : ℝ} {kj kk m : ℤ} (hj : -φj < kj) (hk : (kk : ℝ) ≤ 1 - φk)
    (hm : m ≤ 1) (hg : 2 < φk - φj) : m + kk - kj < 0 := by
  have h : (1 : ℝ) < kj - kk := by linarith
  have h' : 1 < kj - kk := by exact_mod_cast h
  omega

/-- `h_t ∈ GL⁺₂(ℝ)` along the extended path: a continuous determinant without zeros on a
preconnected set, positive at one point, is positive throughout. -/
theorem pos_of_ne_zero_of_pos {I : Set ℝ} (hI : IsPreconnected I) {d : ℝ → ℝ}
    (hd : ContinuousOn d I) (h0 : ∀ t ∈ I, d t ≠ 0) {a : ℝ} (ha : a ∈ I) (hpos : 0 < d a) :
    ∀ t ∈ I, 0 < d t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  have hmem : (0 : ℝ) ∈ d '' I := by
    rcases le_total a t with hat | hta
    · exact (hI.image d hd).Icc_subset (Set.mem_image_of_mem d ht) (Set.mem_image_of_mem d ha)
        ⟨hneg, hpos.le⟩
    · exact (hI.image d hd).Icc_subset (Set.mem_image_of_mem d ht) (Set.mem_image_of_mem d ha)
        ⟨hneg, hpos.le⟩
  obtain ⟨s, hs, hs0⟩ := hmem
  exact h0 s hs hs0

/-- No kernel: if `h v = ϖ v (1 + η v)` with `ϖ v ≠ 0` and `‖η v‖ < 1`, then `h v ≠ 0`. -/
theorem mul_one_add_ne_zero {w η : ℂ} (hw : w ≠ 0) (hη : ‖η‖ < 1) : w * (1 + η) ≠ 0 := by
  refine mul_ne_zero hw fun h ↦ ?_
  have : η = -1 := by linear_combination h
  rw [this] at hη
  simp at hη

/-! ## The widened windows -/

/-- Threefold, `O(−1)` on the boundary ray `arg u = −π/2`: for `0 < θ < π/2` the contour
constant is `γ₋₁ = cos(π − θ − π/2) = sin θ > 0`, and the continuation condition
`|π − θ − π/2| < π/2` holds. -/
theorem window_Y {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ Real.cos (Real.pi - θ - Real.pi / 2) = Real.sin θ ∧
      |Real.pi - θ - Real.pi / 2| < Real.pi / 2 := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]), ?_, ?_⟩
  · rw [show Real.pi - θ - Real.pi / 2 = Real.pi / 2 - θ by ring, Real.cos_pi_div_two_sub]
  · rw [abs_lt]; constructor <;> linarith

/-- `cos y ≤ cos x` for `|x| ≤ y ≤ π`. -/
theorem cos_le_cos_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) (hy : y ≤ Real.pi) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy hxy

/-- Fourfold, `O(±1)` on the boundary rays `α = α₁ = ±π/3`: for `0 < θ < π/6`,
`c = cos(π/3 ± θ) > 0`, and on the ranges `[−θ − π/3, −θ]`, resp. `[−θ, π/3 − θ]`, of
`arg μ + α₁` the cosine is at least `c`, so `c′ ≥ c`. -/
theorem window_X {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    0 < Real.cos (Real.pi / 3 + θ) ∧ 0 < Real.cos (Real.pi / 3 - θ) ∧
    (∀ x ∈ Set.Icc (-θ - Real.pi / 3) (-θ), Real.cos (Real.pi / 3 + θ) ≤ Real.cos x) ∧
    (∀ x ∈ Set.Icc (-θ) (Real.pi / 3 - θ), Real.cos (Real.pi / 3 - θ) ≤ Real.cos x) := by
  have hpi := Real.pi_pos
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    exact cos_le_cos_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  · rintro x ⟨hx1, hx2⟩
    exact cos_le_cos_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)

/-- The condition `|π − rθ| < qπ/2` of `lem:atom-error` on the widened ranges:
`0 ≤ θ ≤ π` for `Y` (`r = 2`, `q = 4`) and `0 ≤ θ ≤ 2π/3` for `X` (`r = 3`, `q = 5`); in both
cases `|π − rθ| ≤ π`, so the constant `K(π)` bounds `K(π − rθ)`. -/
theorem atom_window {θ : ℝ} :
    ((0 ≤ θ ∧ θ ≤ Real.pi) → |Real.pi - 2 * θ| ≤ Real.pi ∧ |Real.pi - 2 * θ| < 4 * Real.pi / 2) ∧
    ((0 ≤ θ ∧ θ ≤ 2 * Real.pi / 3) →
      |Real.pi - 3 * θ| ≤ Real.pi ∧ |Real.pi - 3 * θ| < 5 * Real.pi / 2) := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h0, h1⟩
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-! ## The fourfold intercepts of type (a), (b) (Theorem `thm:entry-explicit`(2)) -/

/-- `Z_α(xλ₁ + yλ₂) = x(3 − ic) + y·2ic`, `c = 2α² + 7/8 > 0` (fact (F5)): it is real exactly
when `x = 2y` and imaginary exactly when `x = 0`, whatever `α`. -/
theorem Zalpha_axes (α x y : ℝ) :
    let c : ℝ := 2 * α ^ 2 + 7 / 8
    let Z : ℂ := x * (3 - c * I) + y * (2 * c * I)
    (Z.im = 0 ↔ x = 2 * y) ∧ (Z.re = 0 ↔ x = 0) ∧ (x = 2 * y → Z.re = 6 * y) := by
  intro c Z
  have hc : 0 < c := by positivity
  have hre : Z.re = 3 * x := by simp [Z]; ring
  have him : Z.im = c * (2 * y - x) := by simp [Z]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [him]; constructor
    · intro h; rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · intro h; rw [h]; ring
  · rw [hre]; constructor <;> intro h <;> linarith
  · intro h; rw [hre, h]; ring

/-- The class of `i^!O`: by `lem:G4-rank`, `rk Ξ = 4(x − 2y)` and `c₁ = 8y − x`; the values
`rk = −24`, `c₁ = 24` of `Ξ(i^!O) = N[1]` give `(x, y) = (0, 3)`, i.e. `[i^!O] ↦ 3λ₂`. -/
theorem iShriekO_coords {x y : ℝ} (hr : 4 * (x - 2 * y) = -24) (hc : 8 * y - x = 24) :
    x = 0 ∧ y = 3 := by
  constructor <;> linarith

/-- The frame of `h_∞ = ϖ ∘ Z_α⁻¹`: if `ϖ(λ₂) = i a` with `a > 0` and `ϖ(λ₁) = ζ̄₃ ϖ(λ₂)`
(`ϖ ∘ Ψ = ζ₃ ϖ`), then `ϖ(2λ₁ + λ₂) = √3 a > 0`. So `h_∞` maps `ℝ_{>0}` and `iℝ_{>0}` into
themselves. -/
theorem varpi_frame {a : ℝ} (ha : 0 < a) :
    let ζbar : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩
    2 * (ζbar * (a * I)) + a * I = (Real.sqrt 3 * a : ℝ) ∧ 0 < Real.sqrt 3 * a := by
  intro ζbar
  refine ⟨?_, mul_pos (Real.sqrt_pos.mpr (by norm_num)) ha⟩
  apply Complex.ext <;> simp [ζbar] <;> ring

/-- A phase function `f` (strictly increasing, `f (p + 1) = f p + 1`) with `f 0 = 0` and
`f (1/2) ≡ 1/2 mod 2` fixes `1/2`, `1`, `3/2` and `−2`. -/
theorem phase_fn_half {f : ℝ → ℝ} (hmono : StrictMono f) (hper : ∀ p, f (p + 1) = f p + 1)
    (h0 : f 0 = 0) (hhalf : ∃ k : ℤ, f (1 / 2) = 1 / 2 + 2 * k) :
    f (1 / 2) = 1 / 2 ∧ f 1 = 1 ∧ f (3 / 2) = 3 / 2 ∧ f (-2) = -2 := by
  have h1 : f 1 = 1 := by have := hper 0; rw [zero_add, h0] at this; linarith
  obtain ⟨k, hk⟩ := hhalf
  have hlo : f 0 < f (1 / 2) := hmono (by norm_num)
  have hhi : f (1 / 2) < f 1 := hmono (by norm_num)
  have hk0 : k = 0 := by
    have a : (-1 / 4 : ℝ) < k := by linarith
    have b : (k : ℝ) < 1 / 4 := by linarith
    have a' : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    have b' : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  have hh : f (1 / 2) = 1 / 2 := by rw [hk, hk0]; simp
  refine ⟨hh, h1, ?_, ?_⟩
  · have := hper (1 / 2); norm_num at this ⊢; linarith
  · have e1 := hper (-1); have e2 := hper (-2)
    norm_num at e1 e2
    rw [h0] at e1
    linarith

/-- The intercepts of `thm:entry-explicit`(2) from the leading phases
`c_k t + 2θ/π + 4k/3` of `O_X(k)` and the atom bounds `f(1) = 1`, `f(3/2) = 3/2`, `f(−2) = −2`
shifted by `θ/π`: `β_{a,0} = θ/π − 1`, `β_{a,1} = θ/π − 1/6`, `β_b = −θ/π − 2/3`. -/
theorem betaX (θ : ℝ) :
    (2 * θ / Real.pi + 4 * 0 / 3) - (1 + θ / Real.pi) = θ / Real.pi - 1 ∧
    (2 * θ / Real.pi + 4 * 1 / 3) - (3 / 2 + θ / Real.pi) = θ / Real.pi - 1 / 6 ∧
    (-2 + θ / Real.pi) - (2 * θ / Real.pi + 4 * (-1) / 3) = -θ / Real.pi - 2 / 3 := by
  refine ⟨by ring, by ring, by ring⟩

end K3Atoms.EntryTimeExplicit
