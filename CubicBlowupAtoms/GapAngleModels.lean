/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.GapAngle

/-!
# The solvable `ℙ¹` model: the hidden resonance, the wall as a function of the angle

Continuation of `CubicBlowupAtoms.GapAngle`, supporting the follow-on paper "Atoms of cubic
threefolds and fourfolds under blow-up", §`sec:models` and appendix `app:P1-angle`, and
arXiv:2608.12191v4, §`sec:P1`, §`sec:epsilon`. Notation: `F(w) = 1/(K₀(w) K₀(we^{−iπ}))`,
`ρ = 1 + iπI₀/K₀`, `g` the gap, `G = g − (2/π) Im w − 1/2` (the paper's `ĝ`), `τ₀(ψ)` the radius at
which `g = 1` on the ray of angle `ψ`, `ψ₁ = ψ + ε/2`, `ψ₂ = ψ`, `s₀ = min(sin ψ₁, sin ψ₂)` (the
paper's `s_min`).

## Main results, for `K₀ = Complex.besselK₀`, `I₀ = Complex.besselI 0`, without hypotheses

* `gapRho_neg_conj`: `ρ(−w̄) = 1/conj ρ(w)`; `hidden_resonance`: `g_B ≡ 0` on the ray
  `ψ₁ + ψ₂ = π` (Remark `rem:hidden-resonance`);
* `norm_gapRho_eq_one_iff`, `gapRho_div_gapRho_neg_conj`: the masses separate off `iℝ`;
* `analyticAt_gapΦ`, `analyticAt_wallRadius`: the gap and `τ₀` are real-analytic;
  `hasDerivAt_wallRadius`: `τ₀′ = τ₀ Im F/Re F`; `deriv_wallRadius_neg`,
  `tendsto_wallRadius_zero`, `wallRadius_min`; `hasDerivAt_deriv_wallRadius_pi_div_two`:
  `τ₀″(π/2) = τ₀ Re(w₀F′(w₀))/F(w₀)` (Theorem `thm:tau0-angle`);
* `hasDerivAt_height`: `(τ₀ sin ψ)′ = τ₀² Re(F/w₀)/Re F` (proof of Proposition `prop:P1-eta`);
* `abs_sub_le_of_deriv_le_inv_sin`, `lt_pi_of_eps_range`, `four_pi_div_bounds`
  (the crossover-time bound of arXiv:2608.12191v4, App. `app:eps`, and Proposition
  `prop:eps-range`);
* `integral_dPoisson`, `integral_abs_dPoisson` (eq. `eq:poisson-grad`).

## Hypothesis structures

* `ImagAxisBessel J Y`: the classical value of `K₀` on the imaginary axis
  (Proposition `prop:imag-axis`);
* `BesselPhase J Y M θ`: the modulus and phase of `J + iY` (Proposition `prop:imag-axis`);
* `GBounds`: the bounds of Lemma `lem:G-bounds`; the theorems `GBounds.height_bounds`,
  `GBounds.abs_gB_sub_le`, `GBounds.abs_gB_lt_one_of_le_wall`, `GBounds.gapΦ_lt_two_of_le_wall`,
  `GBounds.exists_crossover`, `GBounds.eta_mem`, `GBounds.tendsto_eta_zero` assume it;
* `DxGPos`: the positivity of Lemma `lem:dxg`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemmas
  `lem:G-bounds`, `lem:dxg`, Theorem `thm:tau0-angle`,
  Propositions `prop:imag-axis`, `prop:P1-eta`, `prop:eps-range`, Remark `rem:hidden-resonance`.
* arXiv:2608.12191v4, Lemma `lem:gap-monotone` and the crossover-time bound (App. `app:eps`).
-/

@[expose] public section

namespace K3Atoms.GapAngle

open Complex Set Filter Topology MeasureTheory K3Atoms.GapMonotone K3Atoms.BesselK0Input
  K3Atoms.BesselK0Gap K3Atoms.BesselK0Uniform
open scoped Real ComplexConjugate

-- keeps unification from unfolding the Bessel series behind `F`, `ρ` and the gap
attribute [local irreducible] Complex.besselK₀ Complex.besselI gapF gapRho gapΦ

/-! ### The hidden resonance -/

/-- **`ρ(−w̄) = 1/conj ρ(w)`** on the open upper half-plane (Remark `rem:hidden-resonance`). -/
theorem gapRho_neg_conj {w : ℂ} (hw : 0 < w.im) : gapRho (-(conj w)) = (conj (gapRho w))⁻¹ := by
  have hw' : 0 < (-(conj w)).im := by simpa using hw
  have e : -(conj w) = conj (-w) := by rw [map_neg]
  rw [gapRho_eq hw', gapRho_eq hw, neg_neg, map_div₀, inv_div]
  conv_lhs => rw [e]
  rw [besselK₀_conj (mem_slitPlane_of_im_pos hw),
    besselK₀_conj (neg_mem_slitPlane_of_im_pos hw)]

/-- `‖ρ(w)‖ · ‖ρ(−w̄)‖ = 1` (Remark `rem:hidden-resonance`). -/
theorem norm_gapRho_mul_norm_gapRho_neg_conj {w : ℂ} (hw : 0 < w.im) :
    ‖gapRho w‖ * ‖gapRho (-(conj w))‖ = 1 := by
  have h := gapRho_ne_zero (mem_slitPlane_of_im_pos hw) hw.le
  rw [gapRho_neg_conj hw, norm_inv, norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.2 h)]

/-- **The mass ratio** `ρ(w)/ρ(−w̄) = ‖ρ(w)‖²`: on the hidden ray, `w₂ = −w̄₁`, this is
`Z(O(1,0))/Z(O(0,1))` of eq. `eq:prodZ`. -/
theorem gapRho_div_gapRho_neg_conj {w : ℂ} (hw : 0 < w.im) :
    gapRho w / gapRho (-(conj w)) = ((‖gapRho w‖ ^ 2 : ℝ) : ℂ) := by
  rw [gapRho_neg_conj hw, div_inv_eq_mul, Complex.mul_conj']
  push_cast; rfl

/-- **Remark `rem:hidden-resonance`**, the phases: the gaps on two rays with `ψ₁ + ψ₂ = π` agree
at every radius, `g_B ≡ 0`. -/
theorem gapΦ_sub_eq_zero_of_add_eq_pi {ψ₁ ψ₂ τ : ℝ} (h₁ : ψ₁ ∈ Icc 0 π) (h : ψ₁ + ψ₂ = π)
    (hτ : 0 ≤ τ) : gapΦ ψ₁ τ - gapΦ ψ₂ τ = 0 := by
  have e : ψ₂ = π - ψ₁ := by linarith
  rw [e, gapΦ_reflect h₁.1 h₁.2 hτ, sub_self]

/-- **Remark `rem:hidden-resonance`** in the variables of
arXiv:2608.12191v4, §`sec:epsilon`: on the ray
`ψ = π/2 − ε/4` (`θ = −π/2 + ε/4`) the internal gap `g_B = g(ψ + ε/2) − g(ψ)` vanishes at every
radius, and the phase clock `sin(ψ + ε/2) − sin ψ` is zero. -/
theorem hidden_resonance {ε τ : ℝ} (hε : |ε| ≤ 2 * π) (hτ : 0 ≤ τ) :
    gapΦ (π / 2 - ε / 4 + ε / 2) τ - gapΦ (π / 2 - ε / 4) τ = 0 ∧
      Real.sin (π / 2 - ε / 4 + ε / 2) - Real.sin (π / 2 - ε / 4) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hε
  have hsum : π / 2 - ε / 4 + ε / 2 + (π / 2 - ε / 4) = π := by ring
  refine ⟨gapΦ_sub_eq_zero_of_add_eq_pi ⟨by linarith, by linarith⟩ hsum hτ, ?_⟩
  have e : π / 2 - ε / 4 + ε / 2 = π - (π / 2 - ε / 4) := by ring
  rw [e, Real.sin_pi_sub, sub_self]

/-! ### `Re F > 0`, the modulus of `ρ` along the angle -/

/-- `Re F > 0` on the open upper half-plane (arXiv:2608.12191v4, Lemma `lem:gap-monotone`). -/
theorem gapF_re_pos {w : ℂ} (hw : 0 < w.im) : 0 < (gapF w).re := by
  have h0 : 0 < arg w :=
    lt_of_le_of_ne (arg_nonneg_iff.2 hw.le) fun h ↦ hw.ne' (arg_eq_zero_iff.1 h.symm).2
  have hπ : arg w < π := arg_lt_pi_iff.2 (Or.inr hw.ne')
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hw
  have hr : ray (arg w) ‖w‖ = w := norm_mul_exp_arg_mul_I w
  obtain ⟨g, hl, hc, hz⟩ := exists_gap_lift h0 hπ
  have := (K0Input.ofBessel h0 hπ hl hc hz).toBesselGapInput.reF_pos hn
  change 0 < (gapF (ray (arg w) ‖w‖)).re at this
  rwa [hr] at this

/-- `∂_ψ ρ(τe^{iψ}) = −πF ρ`. -/
theorem hasDerivAt_gapRho_angle {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ) :
    HasDerivAt (fun a ↦ gapRho (ray a τ)) (-(π : ℂ) * gapF (ray ψ τ) * gapRho (ray ψ τ)) ψ := by
  have hw := ray_im_pos h0 hπ hτ
  have hs := mem_slitPlane_of_im_pos hw
  have hw0 := slitPlane_ne_zero hs
  have h := HasDerivAt.comp ψ (hasDerivAt_gapRho hs) (hasDerivAt_ray_angle τ ψ)
  refine h.congr_deriv ?_
  rw [gapRho_deriv_eq hs hw.le]
  field_simp
  rw [I_sq]; ring

/-- `|ρ(τe^{iψ})|` is strictly decreasing in `ψ ∈ (0, π)`: `∂_ψ log|ρ| = −π Re F < 0`. -/
theorem strictAntiOn_norm_gapRho {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (fun ψ ↦ ‖gapRho (ray ψ τ)‖ ^ 2) (Ioo 0 π) := by
  have hd : ∀ ψ ∈ Ioo (0 : ℝ) π, HasDerivAt (fun ψ ↦ ‖gapRho (ray ψ τ)‖ ^ 2)
      (-(2 * π * (gapF (ray ψ τ)).re * ‖gapRho (ray ψ τ)‖ ^ 2)) ψ := by
    intro ψ hψ
    refine (hasDerivAt_gapRho_angle hψ.1 hψ.2 hτ).norm_sq.congr_deriv ?_
    rw [Complex.inner, Complex.sq_norm, normSq_apply]
    simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv, neg_lt_zero]
  have hw := ray_im_pos hx.1 hx.2 hτ
  have h1 := gapF_re_pos hw
  have h2 := norm_pos_iff.2 (gapRho_ne_zero (mem_slitPlane_of_im_pos hw) hw.le)
  have := Real.pi_pos
  positivity

/-- **`|ρ| = 1` exactly on the imaginary axis**, so the two masses of the hidden resonance differ
off `iℝ` (Remark `rem:hidden-resonance`). -/
theorem norm_gapRho_eq_one_iff {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ) :
    ‖gapRho (ray ψ τ)‖ = 1 ↔ ψ = π / 2 := by
  have hpi := Real.pi_pos
  have hmid : π / 2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have h1 : ‖gapRho (ray (π / 2) τ)‖ = 1 := by
    have e : ray (π / 2) τ = τ * I := by
      rw [ray, show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    rw [e]; exact norm_gapRho_imagAxis hτ
  have hsq : ‖gapRho (ray ψ τ)‖ = 1 ↔
      ‖gapRho (ray ψ τ)‖ ^ 2 = ‖gapRho (ray (π / 2) τ)‖ ^ 2 := by
    rw [h1, sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  rw [hsq]
  exact (strictAntiOn_norm_gapRho hτ).injOn.eq_iff ⟨h0, hπ⟩ hmid

/-! ### Joint analyticity of the gap -/

/-- `Im F(τe^{iy})` with `y` clamped to `[0, π]` and `τ` to `[0, ∞)` is jointly continuous. -/
theorem continuous_im_gapF_ray_clamp :
    Continuous fun z : (ℝ × ℝ) × ℝ ↦
      (gapF (ray (projIcc 0 π Real.pi_pos.le z.2) (max z.1.2 0))).im := by
  have hr : Continuous fun z : (ℝ × ℝ) × ℝ ↦
      ray (projIcc 0 π Real.pi_pos.le z.2) (max z.1.2 0) := by
    have h1 : Continuous fun z : (ℝ × ℝ) × ℝ ↦ ((max z.1.2 0 : ℝ) : ℂ) :=
      continuous_ofReal.comp ((continuous_snd.comp continuous_fst).max continuous_const)
    have h2 : Continuous fun z : (ℝ × ℝ) × ℝ ↦
        (((projIcc 0 π Real.pi_pos.le z.2 : ℝ)) : ℂ) * I :=
      (continuous_ofReal.comp (continuous_subtypeVal.comp
        (continuous_projIcc.comp continuous_snd))).mul continuous_const
    exact h1.mul h2.cexp
  have hF : Continuous fun z : (ℝ × ℝ) × ℝ ↦
      gapF (ray (projIcc 0 π Real.pi_pos.le z.2) (max z.1.2 0)) :=
    continuousOn_gapF'.comp_continuous hr fun z ↦
      ray_angle_im_nonneg (le_max_right _ _) (projIcc 0 π Real.pi_pos.le z.2).2
  exact continuous_im.comp hF

/-- The gap is continuous in `(ψ, τ)` on `[0, π] × (0, ∞)`. -/
theorem continuousOn_gapΦ :
    ContinuousOn (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) (Icc 0 π ×ˢ Ioi 0) := by
  have hint : Continuous fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1,
      (gapF (ray (projIcc 0 π Real.pi_pos.le y) (max q.2 0))).im :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) (y : ℝ) ↦
        (gapF (ray (projIcc 0 π Real.pi_pos.le y) (max q.2 0))).im)
      continuous_im_gapF_ray_clamp continuous_fst
  have harg : ContinuousOn (fun q : ℝ × ℝ ↦ arg (gapRho q.2) / π) (Icc 0 π ×ˢ Ioi 0) := by
    intro q hq
    exact (ContinuousAt.comp (g := fun x : ℝ ↦ arg (gapRho x) / π) (f := Prod.snd)
      (hasDerivAt_arg_gapRho hq.2).continuousAt continuousAt_snd).continuousWithinAt
  have heq : ∀ q ∈ Icc 0 π ×ˢ Ioi (0 : ℝ), gapΦ q.1 q.2 = arg (gapRho q.2) / π -
      ∫ y in (0 : ℝ)..q.1, (gapF (ray (projIcc 0 π Real.pi_pos.le y) (max q.2 0))).im := by
    intro q hq
    obtain ⟨hq1, hq2 : 0 < q.2⟩ := hq
    have hI : (∫ y in (0 : ℝ)..q.1, (gapF (ray y q.2)).im) =
        ∫ y in (0 : ℝ)..q.1, (gapF (ray (projIcc 0 π Real.pi_pos.le y) (max q.2 0))).im := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy' : y ∈ Icc 0 π := uIcc_subset_Icc ⟨le_rfl, Real.pi_pos.le⟩ hq1 hy
      simp only [projIcc_of_mem Real.pi_pos.le hy', max_eq_left hq2.le]
    rw [gapΦ, hI]
  exact ContinuousOn.congr (harg.sub hint.continuousOn) heq

/-- `exp(iπg) = ρ/|ρ|`. -/
theorem norm_gapRho_mul_exp_gapΦ {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ) :
    (‖gapRho (ray ψ τ)‖ : ℂ) * exp ((π * gapΦ ψ τ : ℝ) * I) = gapRho (ray ψ τ) := by
  have h := (gapΦ_spec h0 hπ).1 τ hτ
  rw [← gapRho_eq (ray_im_pos h0 hπ hτ)] at h
  exact h.symm

/-- **The gap is real-analytic in `(ψ, τ)`**: locally `πg = πg(p) + Im log (ρ(w)/ρ(w_p))`. -/
theorem analyticAt_gapΦ {p : ℝ × ℝ} (h0 : 0 < p.1) (hπ : p.1 < π) (hτ : 0 < p.2) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) p := by
  have hpi := Real.pi_pos
  set W : ℝ × ℝ → ℂ := fun q ↦ ray q.1 q.2 with hW
  have hwim : 0 < (W p).im := ray_im_pos h0 hπ hτ
  have hs := mem_slitPlane_of_im_pos hwim
  have hWa : AnalyticAt ℝ W p := by
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p :=
      (ofRealCLM.analyticAt _).comp analyticAt_snd
    have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * I) p :=
      ((ofRealCLM.analyticAt _).comp analyticAt_fst).mul analyticAt_const
    exact h1.mul ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h2)
  have hρ0 : gapRho (W p) ≠ 0 := gapRho_ne_zero hs hwim.le
  set r : ℝ × ℝ → ℂ := fun q ↦ gapRho (W q) / gapRho (W p) with hr
  have hrp : r p = 1 := div_self hρ0
  have hra : AnalyticAt ℝ r p :=
    (((analyticAt_gapRho hs).restrictScalars (𝕜 := ℝ)).comp hWa).div analyticAt_const hρ0
  set H : ℝ × ℝ → ℝ := fun q ↦ gapΦ p.1 p.2 + (log (r q)).im / π with hH
  have hHa : AnalyticAt ℝ H p := by
    have hl : AnalyticAt ℝ (fun q ↦ log (r q)) p :=
      ((analyticAt_clog (by rw [hrp]; exact one_mem_slitPlane)).restrictScalars (𝕜 := ℝ)).comp hra
    exact analyticAt_const.add (((imCLM.analyticAt _).comp hl).div analyticAt_const hpi.ne')
  refine hHa.congr (EventuallyEq.symm ?_)
  set D : ℝ × ℝ → ℝ := fun q ↦ π * (gapΦ q.1 q.2 - H q) with hD
  have hU : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < π ∧ 0 < q.2} ∈ 𝓝 p := by
    refine IsOpen.mem_nhds ?_ ⟨h0, hπ, hτ⟩
    have o1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have o2 : IsOpen {q : ℝ × ℝ | q.1 < π} := isOpen_lt continuous_fst continuous_const
    have o3 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    exact o1.inter (o2.inter o3)
  have hDp : D p = 0 := by simp [hD, hH, hrp]
  have hDc : ContinuousAt D p := by
    have hg : ContinuousAt (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) p := by
      refine continuousOn_gapΦ.continuousAt (mem_of_superset hU fun q hq ↦ ?_)
      exact ⟨⟨hq.1.le, hq.2.1.le⟩, hq.2.2⟩
    exact continuousAt_const.mul (hg.sub hHa.continuousAt)
  have hsmall : ∀ᶠ q in 𝓝 p, |D q| < 2 * π := by
    have h : Tendsto (fun q ↦ |D q|) (𝓝 p) (𝓝 0) := by
      simpa [hDp] using hDc.tendsto.abs
    exact h.eventually (gt_mem_nhds (by positivity))
  have hr0 : ∀ᶠ q in 𝓝 p, r q ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hrp]; exact one_ne_zero)
  filter_upwards [hU, hsmall, hr0] with q hq hqs hqr
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hρq : gapRho (W q) ≠ 0 := by
    have hw := ray_im_pos hq1 hq2 hq3
    exact gapRho_ne_zero (mem_slitPlane_of_im_pos hw) hw.le
  have hexp : ∀ z : ℂ, z ≠ 0 → exp ((arg z : ℝ) * I) = z / (‖z‖ : ℂ) := by
    intro z hz
    have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    rw [eq_div_iff hn, mul_comm]
    exact norm_mul_exp_arg_mul_I z
  have hg : ∀ a b : ℝ, 0 < a → a < π → 0 < b →
      exp ((π * gapΦ a b : ℝ) * I) = gapRho (ray a b) / (‖gapRho (ray a b)‖ : ℂ) := by
    intro a b ha1 ha2 hb
    have hw := ray_im_pos ha1 ha2 hb
    have hne := gapRho_ne_zero (mem_slitPlane_of_im_pos hw) hw.le
    have hn : (‖gapRho (ray a b)‖ : ℂ) ≠ 0 := by simpa using hne
    rw [eq_div_iff hn, mul_comm]
    exact norm_gapRho_mul_exp_gapΦ ha1 ha2 hb
  have hHexp : exp ((π * H q : ℝ) * I) = gapRho (W q) / (‖gapRho (W q)‖ : ℂ) := by
    have e : ((π * H q : ℝ) : ℂ) * I =
        ((π * gapΦ p.1 p.2 : ℝ) : ℂ) * I + ((arg (r q) : ℝ) : ℂ) * I := by
      simp only [hH, log_im]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    rw [e, Complex.exp_add, hg p.1 p.2 h0 hπ hτ, hexp _ hqr]
    simp only [hr, hW, norm_div]
    have hn1 : (‖gapRho (ray p.1 p.2)‖ : ℂ) ≠ 0 := by simpa [hW] using hρ0
    have hn2 : (‖gapRho (ray q.1 q.2)‖ : ℂ) ≠ 0 := by simpa [hW] using hρq
    have hρ1 : gapRho (ray p.1 p.2) ≠ 0 := hρ0
    push_cast
    field_simp
  have h1 : exp ((D q : ℝ) * I) = 1 := by
    have e : ((D q : ℝ) : ℂ) * I =
        ((π * gapΦ q.1 q.2 : ℝ) : ℂ) * I - ((π * H q : ℝ) : ℂ) * I := by
      simp only [hD]; push_cast; ring
    rw [e, Complex.exp_sub, hg q.1 q.2 hq1 hq2 hq3, hHexp]
    refine div_self (div_ne_zero hρq ?_)
    simpa using hρq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hn' : D q = n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have hn0 : n = 0 := by
    rw [hn', abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hqs
    have h2 : |(n : ℝ)| < 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * π)
      linarith
    have h3 : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h3
  rw [hn0, Int.cast_zero, zero_mul] at hn'
  have := (mul_eq_zero.1 hn').resolve_left hpi.ne'
  linarith

/-- `∂_ψ g = −Im F` (eq. `eq:g-angle`). -/
theorem hasDerivAt_gapΦ_angle {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 ≤ τ) :
    HasDerivAt (fun a ↦ gapΦ a τ) (-(gapF (ray ψ τ)).im) ψ := by
  have hpi := Real.pi_pos
  have hc : ContinuousOn (fun y ↦ (gapF (ray y τ)).im) (Ioo 0 π) :=
    (continuousOn_arc_im hτ).mono Ioo_subset_Icc_self
  have h := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_arc_im hτ ⟨le_rfl, hpi.le⟩ ⟨h0.le, hπ.le⟩)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo ψ ⟨h0, hπ⟩)
    (hc.continuousAt (Ioo_mem_nhds h0 hπ))
  simp only [gapΦ]
  exact h.const_sub (arg (gapRho τ) / π)

/-- `∂_τ g = Re F/τ` (eq. `eq:g-angle`). -/
theorem hasDerivAt_gapΦ_radius {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ) :
    HasDerivAt (gapΦ ψ) ((gapF (ray ψ τ)).re / τ) τ := by
  obtain ⟨hl, hc, hz, -⟩ := gapΦ_spec h0 hπ
  exact (K0Input.ofBessel h0 hπ hl hc hz).hasDerivAt τ hτ

/-! ### The wall radius `τ₀(ψ)` -/

/-- `τ₀(ψ)`: the radius at which the gap on the ray of angle `ψ ∈ (0, π)` equals `1`
(`0` for other `ψ`). -/
noncomputable def wallRadius (ψ : ℝ) : ℝ :=
  if h : 0 < ψ ∧ ψ < π then Classical.choose (gapΦ_spec h.1 h.2).2.2.2.2.2.exists else 0

theorem wallRadius_spec {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    0 < wallRadius ψ ∧ gapΦ ψ (wallRadius ψ) = 1 := by
  rw [wallRadius, dite_eq_left ⟨h0, hπ⟩]
  exact Classical.choose_spec (gapΦ_spec h0 hπ).2.2.2.2.2.exists

theorem eq_wallRadius {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ) (h : gapΦ ψ τ = 1) :
    τ = wallRadius ψ :=
  (gapΦ_spec h0 hπ).2.2.2.2.2.unique ⟨hτ, h⟩ (wallRadius_spec h0 hπ)

attribute [local irreducible] wallRadius

theorem gapΦ_le_one_of_le_wallRadius {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 < τ)
    (h : τ ≤ wallRadius ψ) : gapΦ ψ τ ≤ 1 := by
  have hm : gapΦ ψ τ ≤ gapΦ ψ (wallRadius ψ) :=
    (gapΦ_spec h0 hπ).2.2.2.2.1.monotoneOn hτ (wallRadius_spec h0 hπ).1 h
  rwa [(wallRadius_spec h0 hπ).2] at hm

/-- `τ₀(π − ψ) = τ₀(ψ)` (Theorem `thm:tau0-angle`). -/
theorem wallRadius_reflect {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    wallRadius (π - ψ) = wallRadius ψ := by
  have h := wallRadius_spec h0 hπ
  refine (eq_wallRadius (by linarith) (by linarith) h.1 ?_).symm
  rw [gapΦ_reflect h0.le hπ.le h.1.le, h.2]

/-- `τ₀` is strictly decreasing on `(0, π/2]` (Theorem `thm:tau0-angle`). -/
theorem strictAntiOn_wallRadius : StrictAntiOn wallRadius (Ioc 0 (π / 2)) := by
  intro a ha b hb hab
  have hpi := Real.pi_pos
  have h1 := wallRadius_spec ha.1 (ha.2.trans_lt (by linarith))
  have h2 := wallRadius_spec hb.1 (hb.2.trans_lt (by linarith))
  exact crossing_lt ha.1 hab hb.2 h1.1 h1.2 h2.1 h2.2

/-- The minimum of `τ₀` is at `π/2` only (Theorem `thm:tau0-angle`). -/
theorem wallRadius_min {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hne : ψ ≠ π / 2) :
    wallRadius (π / 2) < wallRadius ψ := by
  have hpi := Real.pi_pos
  have hmid : π / 2 ∈ Ioc 0 (π / 2) := ⟨by linarith, le_rfl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictAntiOn_wallRadius ⟨h0, h.le⟩ hmid h
  · rw [← wallRadius_reflect h0 hπ]
    exact strictAntiOn_wallRadius ⟨by linarith, by linarith⟩ hmid (by linarith)

/-- **`τ₀(ψ) → ∞` as `ψ → 0⁺`** (Theorem `thm:tau0-angle`): at fixed radius the gap tends to the
gap on the positive axis, which is `< 1/2`. -/
theorem tendsto_wallRadius_zero : Tendsto wallRadius (𝓝[>] 0) atTop := by
  have hpi := Real.pi_pos
  refine tendsto_atTop.2 fun T ↦ ?_
  set S := max T 1 with hS
  have hS0 : 0 < S := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h0 : gapΦ 0 S < 1 := by
    have hre := gapRho_ofReal_re hS0
    have h := abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (gapRho S).re by rw [hre]; exact one_pos))
    have : arg (gapRho S) / π < 1 := by
      rw [div_lt_one hpi]; have := (abs_lt.1 h).2; linarith
    rwa [gapΦ, intervalIntegral.integral_same, sub_zero]
  have hcont : ContinuousOn (fun a ↦ gapΦ a S) (Icc 0 π) :=
    continuousOn_gapΦ.comp (continuousOn_id.prodMk continuousOn_const) fun a ha ↦ ⟨ha, hS0⟩
  have hev : ∀ᶠ a in 𝓝[>] 0, gapΦ a S < 1 := by
    have h := (hcont 0 ⟨le_rfl, hpi.le⟩).eventually (gt_mem_nhds h0)
    rw [← nhdsWithin_Ioo_eq_nhdsGT hpi]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self h
  have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < π :=
    nhdsWithin_le_nhds (gt_mem_nhds hpi)
  filter_upwards [hev, hlt, self_mem_nhdsWithin] with a ha haπ (ha0 : 0 < a)
  refine (le_max_left T 1).trans ?_
  by_contra hc; push Not at hc
  have h := wallRadius_spec ha0 haπ
  have hm : gapΦ a (wallRadius a) ≤ gapΦ a S :=
    (gapΦ_spec ha0 haπ).2.2.2.2.1.monotoneOn h.1 hS0 hc.le
  rw [h.2] at hm
  linarith

/-- **`τ₀` is real-analytic on `(0, π)`** (Theorem `thm:tau0-angle`): the implicit function
theorem for `g = 1`. -/
theorem analyticAt_wallRadius {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) : AnalyticAt ℝ wallRadius ψ := by
  obtain ⟨hτ, h1⟩ := wallRadius_spec h0 hπ
  set τ := wallRadius ψ with hτdef
  set p : ℝ × ℝ := (ψ, τ) with hp
  set G : ℝ × ℝ → ℝ := fun q ↦ gapΦ q.1 q.2 with hG
  have hGa : AnalyticAt ℝ G p := analyticAt_gapΦ h0 hπ hτ
  set L := fderiv ℝ G p with hL
  have hGd : HasFDerivAt G L p := hGa.differentiableAt.hasFDerivAt
  set α := L (1, 0)
  set β := L (0, 1)
  have hβ : β = (gapF (ray ψ τ)).re / τ := by
    have hc : HasDerivAt (fun t : ℝ ↦ (ψ, t)) ((0 : ℝ), (1 : ℝ)) τ :=
      (hasDerivAt_const τ ψ).prodMk (hasDerivAt_id τ)
    have h : HasDerivAt (gapΦ ψ) (L (0, 1)) τ :=
      HasFDerivAt.comp_hasDerivAt (l := G) τ hGd hc
    exact h.unique (hasDerivAt_gapΦ_radius h0 hπ hτ)
  have hβ0 : β ≠ 0 := by
    rw [hβ]; exact (div_pos (gapF_re_pos (ray_im_pos h0 hπ hτ)) hτ).ne'
  have hLv : ∀ v : ℝ × ℝ, L v = v.1 * α + v.2 * β := by
    intro v
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]; rfl
  set e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (β⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - α • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (by
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp) ?_
      simp [hLv]; field_simp; ring)
    (by
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp) ?_
      simp [hLv]; field_simp; ring) with he
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, G q) with hΦ
  have hΦa : AnalyticAt ℝ Φ p := analyticAt_fst.prod hGa
  have hfd : HasFDerivAt Φ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := (hasFDerivAt_fst).prodMk hGd
  have hs : HasStrictFDerivAt Φ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    have h := hΦa.hasStrictFDerivAt
    rwa [hfd.fderiv] at h
  set φ := hs.toOpenPartialHomeomorph Φ with hφ
  have hcoe : (φ : ℝ × ℝ → ℝ × ℝ) = Φ := hs.toOpenPartialHomeomorph_coe
  have hsrc : p ∈ φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hΦp : Φ p = (ψ, 1) := by simp [hΦ, hG, hp, h1]
  have htgt : (ψ, (1 : ℝ)) ∈ φ.target := by
    have := φ.map_source hsrc
    rwa [hcoe, hΦp] at this
  have hsymm : φ.symm (ψ, 1) = p := by
    have := φ.left_inv hsrc
    rwa [hcoe, hΦp] at this
  have han : AnalyticAt ℝ φ.symm (ψ, 1) :=
    φ.analyticAt_symm (i := e) htgt (by rw [hsymm, hcoe]; exact hΦa)
      (by rw [hsymm, hcoe]; exact hfd.fderiv)
  have hcurve : AnalyticAt ℝ (fun a : ℝ ↦ (a, (1 : ℝ))) ψ := analyticAt_id.prod analyticAt_const
  have hsol : AnalyticAt ℝ (fun a ↦ (φ.symm (a, 1)).2) ψ :=
    analyticAt_snd.comp (han.comp (f := fun a : ℝ ↦ (a, (1 : ℝ))) hcurve)
  refine hsol.congr ?_
  have hc : Tendsto (fun a : ℝ ↦ (a, (1 : ℝ))) (𝓝 ψ) (𝓝 (ψ, 1)) := hcurve.continuousAt
  have h2 : ∀ᶠ a in 𝓝 ψ, (a, (1 : ℝ)) ∈ φ.target := hc.eventually (φ.open_target.mem_nhds htgt)
  have h3 : ∀ᶠ a in 𝓝 ψ, 0 < (φ.symm (a, 1)).2 := by
    have hcs : ContinuousAt (fun a ↦ (φ.symm (a, 1)).2) ψ := hsol.continuousAt
    refine hcs.eventually (lt_mem_nhds ?_)
    change 0 < (φ.symm (ψ, 1)).2
    rw [hsymm]; exact hτ
  filter_upwards [h2, h3, Ioo_mem_nhds h0 hπ] with a ha hpos haI
  have hr : Φ (φ.symm (a, 1)) = (a, 1) := by
    have := φ.right_inv ha
    rwa [hcoe] at this
  have hr1 : (φ.symm (a, 1)).1 = a := congrArg Prod.fst hr
  have hr2 : G (φ.symm (a, 1)) = 1 := congrArg Prod.snd hr
  simp only [hG, hr1] at hr2
  exact eq_wallRadius haI.1 haI.2 hpos hr2

/-- **`τ₀′ = τ₀ Im F(w₀)/Re F(w₀)`**, `w₀ = τ₀e^{iψ}` (Theorem `thm:tau0-angle`). -/
theorem hasDerivAt_wallRadius {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    HasDerivAt wallRadius (wallRadius ψ * (gapF (ray ψ (wallRadius ψ))).im /
      (gapF (ray ψ (wallRadius ψ))).re) ψ := by
  obtain ⟨hτ, h1⟩ := wallRadius_spec h0 hπ
  have hd := (analyticAt_wallRadius h0 hπ).differentiableAt.hasDerivAt
  set d := deriv wallRadius ψ with hddef
  set τ := wallRadius ψ with hτdef
  have hGa : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) (ψ, τ) := analyticAt_gapΦ h0 hπ hτ
  set L := fderiv ℝ (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) (ψ, τ) with hL
  have hGd : HasFDerivAt (fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) L (ψ, τ) := hGa.differentiableAt.hasFDerivAt
  have hα : L (1, 0) = -(gapF (ray ψ τ)).im := by
    have hc : HasDerivAt (fun a : ℝ ↦ (a, τ)) ((1 : ℝ), (0 : ℝ)) ψ :=
      (hasDerivAt_id ψ).prodMk (hasDerivAt_const ψ τ)
    have h : HasDerivAt (fun a ↦ gapΦ a τ) (L (1, 0)) ψ :=
      HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) ψ hGd hc
    exact h.unique (hasDerivAt_gapΦ_angle h0 hπ hτ.le)
  have hβ : L (0, 1) = (gapF (ray ψ τ)).re / τ := by
    have hc : HasDerivAt (fun t : ℝ ↦ (ψ, t)) ((0 : ℝ), (1 : ℝ)) τ :=
      (hasDerivAt_const τ ψ).prodMk (hasDerivAt_id τ)
    have h : HasDerivAt (gapΦ ψ) (L (0, 1)) τ :=
      HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) τ hGd hc
    exact h.unique (hasDerivAt_gapΦ_radius h0 hπ hτ)
  have htot : HasDerivAt (fun a ↦ gapΦ a (wallRadius a)) (L (1, d)) ψ := by
    have hc : HasDerivAt (fun a : ℝ ↦ (a, wallRadius a)) ((1 : ℝ), d) ψ :=
      (hasDerivAt_id ψ).prodMk hd
    exact HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ ↦ gapΦ q.1 q.2) ψ hGd hc
  have hconst : HasDerivAt (fun a ↦ gapΦ a (wallRadius a)) 0 ψ := by
    refine (hasDerivAt_const ψ (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 hπ] with a ha
    exact (wallRadius_spec ha.1 ha.2).2
  have h := htot.unique hconst
  have e : ((1 : ℝ), d) = ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, hα, hβ, smul_eq_mul] at h
  have hre := gapF_re_pos (ray_im_pos h0 hπ hτ)
  refine hd.congr_deriv ?_
  rw [eq_div_iff hre.ne']
  field_simp at h
  linarith

/-- `τ₀′ < 0` on `(0, π/2)` (Theorem `thm:tau0-angle`). -/
theorem deriv_wallRadius_neg {ψ : ℝ} (h0 : 0 < ψ) (h2 : ψ < π / 2) : deriv wallRadius ψ < 0 := by
  have hpi := Real.pi_pos
  have hπ : ψ < π := by linarith
  have hτ := (wallRadius_spec h0 hπ).1
  rw [(hasDerivAt_wallRadius h0 hπ).deriv]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτ ?_)
    (gapF_re_pos (ray_im_pos h0 hπ hτ))
  refine gapF_im_neg ?_ (ray_im_pos h0 hπ hτ)
  rw [ray_re]; exact mul_pos hτ (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)

theorem ray_pi_div_two (τ : ℝ) : ray (π / 2) τ = τ * I := by
  rw [ray, show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]

/-- **`τ₀″(π/2) = τ₀ Re(w₀F′(w₀))/F(w₀)`**, `w₀ = iτ₀` (Theorem `thm:tau0-angle`); `F(w₀)` is
real. -/
theorem hasDerivAt_deriv_wallRadius_pi_div_two :
    HasDerivAt (deriv wallRadius) (wallRadius (π / 2) *
      ((wallRadius (π / 2) * I) * deriv gapF (wallRadius (π / 2) * I)).re /
        (gapF (wallRadius (π / 2) * I)).re) (π / 2) := by
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < π / 2 := by linarith
  have hπ : π / 2 < π := by linarith
  set τ := wallRadius (π / 2) with hτdef
  have hτ : 0 < τ := (wallRadius_spec h0 hπ).1
  have hw0 : ray (π / 2) τ = τ * I := ray_pi_div_two τ
  have him : 0 < ((τ : ℂ) * I).im := by simpa using hτ
  have hF0 : (gapF (τ * I)).im = 0 := gapF_imagAxis_im hτ
  have hre : 0 < (gapF (τ * I)).re := gapF_re_pos him
  have hd0 : HasDerivAt wallRadius 0 (π / 2) := by
    have h := hasDerivAt_wallRadius h0 hπ
    rwa [← hτdef, hw0, hF0, mul_zero, zero_div] at h
  have hw : HasDerivAt (fun a ↦ ray a (wallRadius a)) (I * (τ * I)) (π / 2) := by
    have he : HasDerivAt (fun a : ℝ ↦ exp (a * I))
        (exp ((π / 2 : ℝ) * I) * (1 * I)) (π / 2) :=
      (((hasDerivAt_id (π / 2)).ofReal_comp).mul_const I).cexp
    have h := hd0.ofReal_comp.mul he
    refine HasDerivAt.congr_deriv (f := fun a ↦ ray a (wallRadius a)) h ?_
    rw [← hτdef, show exp ((π / 2 : ℝ) * I) = I by
      rw [show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]]
    push_cast; ring
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hFd : HasDerivAt gapF (deriv gapF (τ * I)) (ray (π / 2) (wallRadius (π / 2))) := by
    rw [← hτdef, hw0]
    exact (differentiableOn_gapF.differentiableAt (hopen.mem_nhds him)).hasDerivAt
  have hFc : HasDerivAt (fun a ↦ gapF (ray a (wallRadius a)))
      (deriv gapF (τ * I) * (I * (τ * I))) (π / 2) :=
    HasDerivAt.comp (π / 2) hFd hw
  have hIm : HasDerivAt (fun a ↦ (gapF (ray a (wallRadius a))).im)
      (deriv gapF (τ * I) * (I * (τ * I))).im (π / 2) :=
    imCLM.hasFDerivAt.comp_hasDerivAt (π / 2) hFc
  have hRe : HasDerivAt (fun a ↦ (gapF (ray a (wallRadius a))).re)
      (deriv gapF (τ * I) * (I * (τ * I))).re (π / 2) :=
    reCLM.hasFDerivAt.comp_hasDerivAt (π / 2) hFc
  have hq := (hd0.mul hIm).div hRe (by rw [← hτdef, hw0]; exact hre.ne')
  have hq' : HasDerivAt (fun a ↦ wallRadius a * (gapF (ray a (wallRadius a))).im /
      (gapF (ray a (wallRadius a))).re)
      (τ * ((τ * I) * deriv gapF (τ * I)).re / (gapF (τ * I)).re) (π / 2) := by
    refine HasDerivAt.congr_deriv (f := fun a ↦ wallRadius a * (gapF (ray a (wallRadius a))).im /
      (gapF (ray a (wallRadius a))).re) hq ?_
    have e : (deriv gapF (τ * I) * (I * (τ * I))).im = ((τ * I) * deriv gapF (τ * I)).re := by
      have : deriv gapF (τ * I) * (I * (τ * I)) = I * ((τ * I) * deriv gapF (τ * I)) := by ring
      rw [this, I_mul_im]
    simp only [Pi.mul_apply, ← hτdef, hw0, hF0, e]
    field_simp
    ring
  refine hq'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 hπ] with a ha
  exact (hasDerivAt_wallRadius ha.1 ha.2).deriv

/-! ### The height `τ₀ sin ψ` and Lemma `lem:dxg` -/

/-- **`(τ₀ sin ψ)′ = τ₀² Re(F(w₀)/w₀)/Re F(w₀)`** (proof of Proposition `prop:P1-eta`). -/
theorem hasDerivAt_height {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    HasDerivAt (fun a ↦ wallRadius a * Real.sin a)
      (wallRadius ψ ^ 2 * (gapF (ray ψ (wallRadius ψ)) / ray ψ (wallRadius ψ)).re /
        (gapF (ray ψ (wallRadius ψ))).re) ψ := by
  have hτ := (wallRadius_spec h0 hπ).1
  have hre := gapF_re_pos (ray_im_pos h0 hπ hτ)
  refine ((hasDerivAt_wallRadius h0 hπ).mul (Real.hasDerivAt_sin ψ)).congr_deriv ?_
  set τ := wallRadius ψ
  set F := gapF (ray ψ τ)
  have hdiv : (F / ray ψ τ).re = (F.re * Real.cos ψ + F.im * Real.sin ψ) / τ := by
    have e : F / ray ψ τ = ((τ⁻¹ : ℝ) : ℂ) * (F * exp ((-ψ : ℝ) * I)) := by
      rw [ray, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
      push_cast
      rw [neg_mul]; ring
    rw [e, re_ofReal_mul, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring
  rw [hdiv]
  field_simp
  ring

/-- **Lemma `lem:dxg`** as a hypothesis: `∂ₓg = Re(F/w) > 0` on the open first quadrant. -/
structure DxGPos : Prop where
  re_pos : ∀ w : ℂ, 0 < w.re → 0 < w.im → 0 < (gapF w / w).re

/-- With Lemma `lem:dxg`, the height `τ₀ sin ψ` is strictly increasing on `(0, π/2]`. -/
theorem strictMonoOn_height (H : DxGPos) :
    StrictMonoOn (fun a ↦ wallRadius a * Real.sin a) (Ioc 0 (π / 2)) := by
  have hpi := Real.pi_pos
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_height hx.1 (hx.2.trans_lt (by linarith))).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    have hπ : x < π := hx.2.trans (by linarith)
    have hτ := (wallRadius_spec hx.1 hπ).1
    have him := ray_im_pos hx.1 hπ hτ
    rw [(hasDerivAt_height hx.1 hπ).deriv]
    refine div_pos (mul_pos (pow_pos hτ 2) (H.re_pos _ ?_ him)) (gapF_re_pos him)
    rw [ray_re]; exact mul_pos hτ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩)

/-! ### The imaginary axis (Proposition `prop:imag-axis`) -/

/-- The classical value of `K₀` on the imaginary axis, `K₀(iy) = −(π/2)(Y₀(y) + iJ₀(y))`
(Proposition `prop:imag-axis`), for real functions `J`, `Y`. -/
structure ImagAxisBessel (J Y : ℝ → ℝ) : Prop where
  K0_eq : ∀ y : ℝ, 0 < y → besselK₀ (y * I) = -((π : ℂ) / 2) * (Y y + I * J y)

namespace ImagAxisBessel

variable {J Y : ℝ → ℝ} (H : ImagAxisBessel J Y)
include H

theorem besselK0_neg {y : ℝ} (hy : 0 < y) :
    besselK₀ (-(y * I)) = -((π : ℂ) / 2) * (Y y - I * J y) := by
  have hs : (y : ℂ) * I ∈ slitPlane := mem_slitPlane_of_im_pos (by simpa using hy)
  have e : -((y : ℂ) * I) = conj ((y : ℂ) * I) := by simp [map_mul, conj_I]
  rw [e, besselK₀_conj hs, H.K0_eq y hy]
  simp [map_mul, map_add, conj_ofReal, conj_I, map_ofNat, sub_eq_add_neg]

theorem add_I_mul_ne_zero {y : ℝ} (hy : 0 < y) : (Y y : ℂ) + I * J y ≠ 0 := by
  have hs : (y : ℂ) * I ∈ slitPlane := mem_slitPlane_of_im_pos (by simpa using hy)
  have h := besselK₀_ne_zero hs
  rw [H.K0_eq y hy] at h
  exact right_ne_zero_of_mul h

theorem sq_add_sq_pos {y : ℝ} (hy : 0 < y) : 0 < J y ^ 2 + Y y ^ 2 := by
  have h := normSq_pos.2 (H.add_I_mul_ne_zero hy)
  have e : normSq ((Y y : ℂ) + I * J y) = J y ^ 2 + Y y ^ 2 := by
    rw [mul_comm, normSq_add_mul_I]; ring
  rwa [e] at h

/-- `ρ(iy) = (Y₀ − iJ₀)/(Y₀ + iJ₀)` (Proposition `prop:imag-axis`), given `ImagAxisBessel J Y`. -/
theorem gapRho_eq_div {y : ℝ} (hy : 0 < y) :
    gapRho (y * I) = ((Y y : ℂ) - I * J y) / (Y y + I * J y) := by
  have hw : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hπ : -((π : ℂ) / 2) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [gapRho_eq hw, H.besselK0_neg hy, H.K0_eq y hy, mul_div_mul_left _ _ hπ]

/-- `F(iy) = 4/(π²(J₀² + Y₀²))` (Proposition `prop:imag-axis`), given `ImagAxisBessel J Y`. -/
theorem gapF_eq_div {y : ℝ} (hy : 0 < y) :
    gapF (y * I) = ((4 / (π ^ 2 * (J y ^ 2 + Y y ^ 2)) : ℝ) : ℂ) := by
  have hw : 0 < ((y : ℂ) * I).im := by simpa using hy
  rw [gapF_eq hw, H.besselK0_neg hy, H.K0_eq y hy]
  have e : -((π : ℂ) / 2) * (Y y + I * J y) * (-((π : ℂ) / 2) * (Y y - I * J y)) =
      (π : ℂ) ^ 2 * (J y ^ 2 + Y y ^ 2) / 4 := by
    linear_combination (-(π : ℂ) ^ 2 * (J y : ℂ) ^ 2 / 4) * I_sq
  rw [e, one_div_div]
  push_cast; ring

end ImagAxisBessel

/-- The modulus and phase of `J₀ + iY₀ = M e^{iθ}`, with `θ` continuous on `(0, ∞)` and
`θ → −π/2` at `0⁺` (Proposition `prop:imag-axis`). -/
structure BesselPhase (J Y M θ : ℝ → ℝ) : Prop where
  modulus_pos : ∀ y, 0 < y → 0 < M y
  polar : ∀ y, 0 < y → (J y : ℂ) + I * Y y = M y * exp (θ y * I)
  continuousOn : ContinuousOn θ (Ioi 0)
  tendsto_zero : Tendsto θ (𝓝[>] 0) (𝓝 (-(π / 2)))

/-- `ρ(iy) = −e^{2iθ₀}` (Proposition `prop:imag-axis`). -/
theorem gapRho_imagAxis_eq_neg_exp {J Y M θ : ℝ → ℝ} (H : ImagAxisBessel J Y)
    (P : BesselPhase J Y M θ) {y : ℝ} (hy : 0 < y) :
    gapRho (y * I) = -exp ((2 * θ y : ℝ) * I) := by
  have h1 := P.polar y hy
  have h2 : (J y : ℂ) - I * Y y = M y * exp (-(θ y * I)) := by
    have := congrArg conj h1
    simpa [map_mul, map_add, conj_ofReal, conj_I, ← Complex.exp_conj, sub_eq_add_neg] using this
  have hm : (Y y : ℂ) - I * J y = -I * (M y * exp (θ y * I)) := by
    rw [← h1]; linear_combination (Y y : ℂ) * I_sq
  have hp : (Y y : ℂ) + I * J y = I * (M y * exp (-(θ y * I))) := by
    rw [← h2]; linear_combination (Y y : ℂ) * I_sq
  have hM : (M y : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.modulus_pos y hy).ne'
  have he : exp (-(θ y * I)) ≠ 0 := Complex.exp_ne_zero _
  have e2 : exp ((2 * θ y : ℝ) * I) = exp (θ y * I) * exp (θ y * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [H.gapRho_eq_div hy, hm, hp, e2, div_eq_iff (mul_ne_zero I_ne_zero (mul_ne_zero hM he))]
  have e1 : exp (θ y * I) * exp (-(θ y * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (I * (M y : ℂ) * exp (θ y * I)) * e1

/-- **`g(iy) = 1 + (2/π)θ₀(y)`** (Proposition `prop:imag-axis`). -/
theorem gapΦ_imagAxis_eq {J Y M θ : ℝ → ℝ} (H : ImagAxisBessel J Y) (P : BesselPhase J Y M θ)
    {y : ℝ} (hy : 0 < y) : gapΦ (π / 2) y = 1 + 2 / π * θ y := by
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < π / 2 := by linarith
  have hπ : π / 2 < π := by linarith
  obtain ⟨-, hc, hz, -⟩ := gapΦ_spec h0 hπ
  set k : ℝ → ℝ := fun x ↦ (gapΦ (π / 2) x - 1 - 2 / π * θ x) / 2 with hk
  have hkc : ContinuousOn k (Ioi 0) :=
    ((hc.sub continuousOn_const).sub (continuousOn_const.mul P.continuousOn)).div_const 2
  have hkint : ∀ x ∈ Ioi (0 : ℝ), ∃ n : ℤ, k x = n := by
    intro x (hx : 0 < x)
    have h1 := norm_gapRho_mul_exp_gapΦ h0 hπ hx
    rw [ray_pi_div_two, norm_gapRho_imagAxis hx, ofReal_one, one_mul,
      gapRho_imagAxis_eq_neg_exp H P hx, ← neg_one_mul, ← exp_pi_mul_I, ← Complex.exp_add] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h2 := congrArg im hn
    simp at h2
    simp only [hk]
    field_simp
    linarith
  have hklim : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have h := ((hz.sub_const 1).sub (P.tendsto_zero.const_mul (2 / π))).div_const 2
    have e : (0 - 1 - 2 / π * -(π / 2)) / 2 = (0 : ℝ) := by field_simp; ring
    rwa [e] at h
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), k x = 0 := by
    have h := hklim.abs
    rw [abs_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    obtain ⟨n, hn⟩ := hkint x hx0
    rw [hn] at hx ⊢
    have : |n| < 1 := by exact_mod_cast hx
    rw [Int.abs_lt_one_iff.1 this, Int.cast_zero]
  obtain ⟨x₀, hx₀, hx₀pos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hk0 : k y = 0 := by
    have hmaps : MapsTo k (Ioi 0) (range ((↑) : ℤ → ℝ)) := by
      intro x hx
      obtain ⟨n, hn⟩ := hkint x hx
      exact ⟨n, hn.symm⟩
    have hdis : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
    rw [← hx₀]
    exact isPreconnected_Ioi.constant_of_mapsTo hdis hkc hmaps hy hx₀pos
  simp only [hk] at hk0
  linarith

/-- **`τ₀(π/2)` is the first positive zero of `Y₀`**, where `J₀ > 0`
(Proposition `prop:imag-axis`). -/
theorem wallRadius_pi_div_two_zero {J Y M θ : ℝ → ℝ} (H : ImagAxisBessel J Y)
    (P : BesselPhase J Y M θ) :
    Y (wallRadius (π / 2)) = 0 ∧ 0 < J (wallRadius (π / 2)) ∧
      ∀ y, 0 < y → y < wallRadius (π / 2) → Y y < 0 := by
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < π / 2 := by linarith
  have hπ : π / 2 < π := by linarith
  obtain ⟨hτ, h1⟩ := wallRadius_spec h0 hπ
  set τ := wallRadius (π / 2)
  have hθ : θ τ = 0 := by
    rw [gapΦ_imagAxis_eq H P hτ] at h1
    have : 2 / π * θ τ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hp := P.polar τ hτ
  rw [hθ] at hp
  simp at hp
  refine ⟨?_, ?_, fun y hy hyτ ↦ ?_⟩
  · have := congrArg im hp; simpa using this
  · have := congrArg re hp; simp at this; rw [this]; exact P.modulus_pos τ hτ
  · obtain ⟨-, -, -, hpos, hmono, -⟩ := gapΦ_spec h0 hπ
    have hlt := hmono hy hτ hyτ
    rw [h1, gapΦ_imagAxis_eq H P hy] at hlt
    have hgp := hpos y hy
    rw [gapΦ_imagAxis_eq H P hy] at hgp
    have e : 2 / π * θ y = θ y / (π / 2) := by field_simp
    rw [e] at hlt hgp
    have hneg : θ y < 0 := by
      have : θ y / (π / 2) < 0 := by linarith
      rcases div_neg_iff.1 this with h | h
      · linarith [h.2]
      · exact h.1
    have hlow : -(π / 2) < θ y := by
      have : -1 < θ y / (π / 2) := by linarith
      rw [lt_div_iff₀ h0] at this; linarith
    have him := congrArg im (P.polar y hy)
    have h3 : Y y = M y * Real.sin (θ y) := by
      simpa [exp_ofReal_mul_I_im] using him
    rw [h3]
    exact mul_neg_of_pos_of_neg (P.modulus_pos y hy)
      (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith))

/-- `(log φ)′ = 2(J₀J₁ + Y₀Y₁)/(J₀² + Y₀²)` for `φ = 4/(π²(J₀² + Y₀²))`, given `J₀′ = −J₁`,
`Y₀′ = −Y₁` (proof of Theorem `thm:tau0-angle`). -/
theorem hasDerivAt_log_imagAxis {J Y : ℝ → ℝ} {J₁ Y₁ y : ℝ} (hJ : HasDerivAt J (-J₁) y)
    (hY : HasDerivAt Y (-Y₁) y) (h : 0 < J y ^ 2 + Y y ^ 2) :
    HasDerivAt (fun t ↦ Real.log (4 / (π ^ 2 * (J t ^ 2 + Y t ^ 2))))
      (2 * (J y * J₁ + Y y * Y₁) / (J y ^ 2 + Y y ^ 2)) y := by
  have hpi := Real.pi_pos
  have hS : HasDerivAt (fun t ↦ π ^ 2 * (J t ^ 2 + Y t ^ 2))
      (π ^ 2 * (2 * J y * (-J₁) + 2 * Y y * (-Y₁))) y := by
    refine (((hJ.pow 2).add (hY.pow 2)).const_mul (π ^ 2)).congr_deriv ?_
    push_cast; ring
  have hne : π ^ 2 * (J y ^ 2 + Y y ^ 2) ≠ 0 := by positivity
  have h1 := (hasDerivAt_const y (4 : ℝ)).div hS hne
  have h2 := h1.log (by simp only [Pi.div_apply]; exact div_ne_zero four_ne_zero hne)
  refine h2.congr_deriv ?_
  simp only [Pi.div_apply]
  have := h.ne'
  field_simp
  ring

/-- The value of `(log φ)′` at a zero of `Y₀`: `2J₁/J₀`. -/
theorem log_deriv_at_zero_of_Y {J₀ J₁ Y₁ : ℝ} (hJ : J₀ ≠ 0) :
    2 * (J₀ * J₁ + 0 * Y₁) / (J₀ ^ 2 + 0 ^ 2) = 2 * J₁ / J₀ := by
  field_simp
  ring

/-- **`τ₀″(π/2) = y²(log φ)′(y) = 2y²J₁(y)/J₀(y)`**, `y = τ₀(π/2)` (Theorem `thm:tau0-angle`),
given the classical facts on `J₀`, `Y₀` and their derivatives at `y`. -/
theorem hasDerivAt_deriv_wallRadius_bessel {J Y M θ : ℝ → ℝ} (H : ImagAxisBessel J Y)
    (P : BesselPhase J Y M θ) {J₁ Y₁ : ℝ} (hJ : HasDerivAt J (-J₁) (wallRadius (π / 2)))
    (hY : HasDerivAt Y (-Y₁) (wallRadius (π / 2))) :
    HasDerivAt (deriv wallRadius)
      (2 * wallRadius (π / 2) ^ 2 * J₁ / J (wallRadius (π / 2))) (π / 2) := by
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) < π / 2 := by linarith
  have hπ : π / 2 < π := by linarith
  have h := hasDerivAt_deriv_wallRadius_pi_div_two
  obtain ⟨hY0, hJ0, -⟩ := wallRadius_pi_div_two_zero H P
  have hτ := (wallRadius_spec h0 hπ).1
  set τ := wallRadius (π / 2)
  refine h.congr_deriv ?_
  have him : 0 < ((τ : ℂ) * I).im := by simpa using hτ
  set φ : ℝ → ℝ := fun t ↦ 4 / (π ^ 2 * (J t ^ 2 + Y t ^ 2)) with hφ
  have hS := H.sq_add_sq_pos hτ
  have hφpos : 0 < φ τ := by simp only [hφ]; positivity
  have hlog := hasDerivAt_log_imagAxis hJ hY hS
  have hφd : DifferentiableAt ℝ φ τ := by
    refine (differentiableAt_const _).div ((differentiableAt_const _).mul
      ((hJ.differentiableAt.pow 2).add (hY.differentiableAt.pow 2))) ?_
    exact mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) hS.ne'
  have hdφ : deriv φ τ = φ τ * (2 * J₁ / J τ) := by
    have h2 := (hφd.hasDerivAt.log hφpos.ne').unique hlog
    rw [hY0, log_deriv_at_zero_of_Y hJ0.ne', div_eq_iff hφpos.ne'] at h2
    rw [h2, mul_comm]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hF1 : HasDerivAt (fun t : ℝ ↦ gapF (t * I)) (deriv gapF (τ * I) * (1 * I)) τ :=
    HasDerivAt.comp τ (h₂ := gapF) (h := fun t : ℝ ↦ (t : ℂ) * I)
      (differentiableOn_gapF.differentiableAt (hopen.mem_nhds him)).hasDerivAt
      (((hasDerivAt_id τ).ofReal_comp).mul_const I)
  have hF2 : HasDerivAt (fun t : ℝ ↦ gapF (t * I)) ((deriv φ τ : ℝ) : ℂ) τ := by
    refine (hφd.hasDerivAt.ofReal_comp).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hτ] with t ht using H.gapF_eq_div ht
  have hu := hF1.unique hF2
  rw [one_mul] at hu
  have hw : (τ * I) * deriv gapF (τ * I) = ((τ * deriv φ τ : ℝ) : ℂ) := by
    push_cast; rw [← hu]; ring
  have hF : (gapF (τ * I)).re = φ τ := by rw [H.gapF_eq_div hτ, ofReal_re]
  rw [hw, ofReal_re, hF, hdφ]
  field_simp

/-! ### The bounds of Lemma `lem:G-bounds` and their consequences -/

/-- `G = g − (2/π) Im w − 1/2` at `w = τe^{iψ}`. -/
noncomputable def gapG (ψ τ : ℝ) : ℝ := gapΦ ψ τ - 2 / π * τ * Real.sin ψ - 1 / 2

theorem hasDerivAt_gapG_angle {ψ τ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) (hτ : 0 ≤ τ) :
    HasDerivAt (fun a ↦ gapG a τ) (-(gapF (ray ψ τ)).im - 2 / π * τ * Real.cos ψ) ψ :=
  ((hasDerivAt_gapΦ_angle h0 hπ hτ).sub
    ((Real.hasDerivAt_sin ψ).const_mul (2 / π * τ))).sub_const (1 / 2)

/-- **Lemma `lem:G-bounds`** as a hypothesis: `−1/2 < G < 0`, and `|∂_ψ G| ≤ 1/(2π sin ψ)` with
`∂_ψ G = −Im F − (2/π) τ cos ψ`. -/
structure GBounds : Prop where
  neg_half_lt : ∀ ψ τ : ℝ, 0 < ψ → ψ < π → 0 < τ → -1 / 2 < gapG ψ τ
  lt_zero : ∀ ψ τ : ℝ, 0 < ψ → ψ < π → 0 < τ → gapG ψ τ < 0
  abs_dpsi_le : ∀ ψ τ : ℝ, 0 < ψ → ψ < π → 0 < τ →
    |-(gapF (ray ψ τ)).im - 2 / π * τ * Real.cos ψ| ≤ 1 / (2 * π * Real.sin ψ)

/-- **The remainder bound** (proof of the crossover-time bound, arXiv:2608.12191v4, App. `app:eps`):
a function with `|G′(a)| ≤ 1/(2π sin a)` between `ψ₂` and `ψ₁` moves by at most `|ψ₁ − ψ₂|/(2π s₀)`,
as `sin ≥ s₀` there by concavity. -/
theorem abs_sub_le_of_deriv_le_inv_sin {G G' : ℝ → ℝ} {ψ₁ ψ₂ : ℝ} (h₁ : ψ₁ ∈ Ioo 0 π)
    (h₂ : ψ₂ ∈ Ioo 0 π) (hG : ∀ a ∈ uIcc ψ₂ ψ₁, HasDerivAt G (G' a) a)
    (hb : ∀ a ∈ uIcc ψ₂ ψ₁, |G' a| ≤ 1 / (2 * π * Real.sin a)) :
    |G ψ₁ - G ψ₂| ≤ |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂)) := by
  have hpi := Real.pi_pos
  set s₀ := min (Real.sin ψ₁) (Real.sin ψ₂) with hs
  have hs0 : 0 < s₀ := lt_min (Real.sin_pos_of_pos_of_lt_pi h₁.1 h₁.2)
    (Real.sin_pos_of_pos_of_lt_pi h₂.1 h₂.2)
  have hsub : uIcc ψ₂ ψ₁ ⊆ Ioo 0 π := by
    intro a ha
    rcases mem_uIcc.1 ha with h | h
    · exact ⟨h₂.1.trans_le h.1, h.2.trans_lt h₁.2⟩
    · exact ⟨h₁.1.trans_le h.1, h.2.trans_lt h₂.2⟩
  have hsin : ∀ a ∈ uIcc ψ₂ ψ₁, s₀ ≤ Real.sin a := by
    intro a ha
    have hcon := strictConcaveOn_sin_Icc.concaveOn
    have hm : ∀ x ∈ Ioo (0 : ℝ) π, x ∈ Icc 0 π := fun x hx ↦ Ioo_subset_Icc_self hx
    have h := hcon.ge_on_segment (hm _ h₂) (hm _ h₁) (by rwa [segment_eq_uIcc])
    rwa [min_comm] at h
  have h := (convex_uIcc ψ₂ ψ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := G') (C := 1 / (2 * π * s₀)) (fun a ha ↦ (hG a ha).hasDerivWithinAt)
    (fun a ha ↦ (hb a ha).trans (by
      have := hsin a ha
      gcongr)) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  ring

/-- **eq. `eq:eps-range` forces `ψ₁ ∈ (0, π)`**: with `ψ₂ ∈ (0, π)`, `s₀ > 0` and
`|ε| < 4πs₀/(2π + 1)`, `ψ₁ = ψ₂ + ε/2` lies in `(0, π)`. -/
theorem lt_pi_of_eps_range {ψ ε : ℝ} (hψ : ψ ∈ Ioo 0 π)
    (hs : 0 < min (Real.sin (ψ + ε / 2)) (Real.sin ψ))
    (hε : |ε| < 4 * π * min (Real.sin (ψ + ε / 2)) (Real.sin ψ) / (2 * π + 1)) :
    ψ + ε / 2 ∈ Ioo 0 π := by
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hs1 : min (Real.sin (ψ + ε / 2)) (Real.sin ψ) ≤ 1 :=
    (min_le_right _ _).trans (Real.sin_le_one _)
  have h2 : |ε| < 2 := by
    refine hε.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 4 * π)
    linarith
  obtain ⟨h4, h5⟩ := abs_lt.1 h2
  have hpos : 0 < Real.sin (ψ + ε / 2) := hs.trans_le (min_le_left _ _)
  refine ⟨?_, ?_⟩
  · by_contra hc; push Not at hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hc (by linarith [hψ.1])
    linarith
  · by_contra hc; push Not at hc
    have h6 : Real.sin (ψ + ε / 2 - 2 * π) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hψ.2]) (by linarith)
    rw [Real.sin_sub_two_pi] at h6
    linarith

/-- The example of Proposition `prop:eps-range`: `|ε| ≤ (4/5) sin ψ` gives
`eq:eps-range`. -/
theorem eps_range_of_le_four_fifths {ψ ε : ℝ} (hψ : ψ ∈ Ioo 0 π)
    (hε : |ε| ≤ 4 / 5 * Real.sin ψ) :
    |ε| < 4 * π * min (Real.sin (ψ + ε / 2)) (Real.sin ψ) / (2 * π + 1) := by
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hs := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have h1 : 3 / 5 * Real.sin ψ ≤ Real.sin (ψ + ε / 2) := by
    have h := abs_sin_sub_sin_le (ψ + ε / 2) ψ
    rw [add_sub_cancel_left, abs_div, abs_two] at h
    have := neg_le_of_abs_le h
    linarith
  have h2 : 3 / 5 * Real.sin ψ ≤ min (Real.sin (ψ + ε / 2)) (Real.sin ψ) :=
    le_min h1 (by linarith)
  rw [lt_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * π)
  have h5 := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ 2 * π + 1)
  have h6 : 0 < Real.sin ψ * (4 * π - 8) := mul_pos hs (by linarith)
  nlinarith

/-- `1.7253 < 4π/(2π + 1) < 1.7254`, the constant of `eq:eps-range`, and
`4/5 < (3/5) · 4π/(2π + 1)`. -/
theorem four_pi_div_bounds :
    (1.7253 : ℝ) < 4 * π / (2 * π + 1) ∧ 4 * π / (2 * π + 1) < 1.7254 ∧
      (0.8 : ℝ) < 0.6 * (4 * π / (2 * π + 1)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * π + 1 := by positivity
  have a : (1.7253 : ℝ) < 4 * π / (2 * π + 1) := by
    rw [lt_div_iff₀ hpos]; norm_num at h1 ⊢; linarith
  have b : 4 * π / (2 * π + 1) < 1.7254 := by
    rw [div_lt_iff₀ hpos]; norm_num at h2 ⊢; linarith
  refine ⟨a, b, ?_⟩
  norm_num at a ⊢
  linarith

/-- **The sharper constant** (after Proposition `prop:eps-range`): with `τ ≤ y/s₀` in place of
`τ < π/(2s₀)`, `|g_B| ≤ |ε|(4y + 1)/(4πs₀)`. -/
theorem abs_gB_le_sharp {ε s₀ τ y Δs ΔG : ℝ} (hs₀ : 0 < s₀) (hτ : 0 ≤ τ) (hτ' : τ ≤ y / s₀)
    (hΔs : |Δs| ≤ |ε| / 2) (hΔG : |ΔG| ≤ |ε| / (4 * π * s₀)) :
    |2 / π * τ * Δs + ΔG| ≤ |ε| * (4 * y + 1) / (4 * π * s₀) := by
  have hπ := Real.pi_pos
  have h1 : |2 / π * τ * Δs| ≤ 2 / π * (y / s₀) * (|ε| / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π * τ)]
    have hy : 0 ≤ y / s₀ := hτ.trans hτ'
    exact mul_le_mul (mul_le_mul_of_nonneg_left hτ' (by positivity)) hΔs (abs_nonneg _)
      (mul_nonneg (by positivity) hy)
  have h2 : 2 / π * (y / s₀) * (|ε| / 2) + |ε| / (4 * π * s₀) =
      |ε| * (4 * y + 1) / (4 * π * s₀) := by field_simp
  calc |2 / π * τ * Δs + ΔG| ≤ |2 / π * τ * Δs| + |ΔG| := abs_add_le _ _
    _ ≤ _ := by rw [← h2]; exact add_le_add h1 hΔG

/-- Hence `|g_B| < 1` once `|ε| < 4πs₀/(4y + 1)`. -/
theorem abs_gB_lt_one_sharp {ε s₀ τ y Δs ΔG : ℝ} (hs₀ : 0 < s₀) (hτ : 0 ≤ τ) (hτ' : τ ≤ y / s₀)
    (hε : |ε| < 4 * π * s₀ / (4 * y + 1)) (hΔs : |Δs| ≤ |ε| / 2)
    (hΔG : |ΔG| ≤ |ε| / (4 * π * s₀)) : |2 / π * τ * Δs + ΔG| < 1 := by
  have hπ := Real.pi_pos
  have hy : 0 ≤ y := by
    have := hτ.trans hτ'
    rcases div_nonneg_iff.1 this with h | h
    · exact h.1
    · linarith [h.2]
  refine (abs_gB_le_sharp hs₀ hτ hτ' hΔs hΔG).trans_lt ?_
  rw [div_lt_one (by positivity)]
  rwa [lt_div_iff₀ (by positivity)] at hε

namespace GBounds

variable (H : GBounds)
include H

/-- **`π/4 < τ₀ sin ψ < π/2`** (Proposition `prop:P1-eta`), given Lemma `lem:G-bounds`
(`GBounds`). -/
theorem height_bounds {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    π / 4 < wallRadius ψ * Real.sin ψ ∧ wallRadius ψ * Real.sin ψ < π / 2 := by
  obtain ⟨hτ, h1⟩ := wallRadius_spec h0 hπ
  refine crossing_mul_sin_bounds (G := gapG ψ (wallRadius ψ)) (H.neg_half_lt _ _ h0 hπ hτ)
    (H.lt_zero _ _ h0 hπ hτ) ?_
  simp only [gapG, h1]; ring

/-- **eq. `eq:gB-exact`**, given Lemma `lem:G-bounds` (`GBounds`):
`g_B = (2/π)τ(sin ψ₁ − sin ψ₂) + R` with `|R| ≤ |ψ₁ − ψ₂|/(2πs₀)` (the crossover-time bound,
arXiv:2608.12191v4, App. `app:eps`; `|ψ₁ − ψ₂| = |ε|/2`). -/
theorem abs_gB_sub_le {ψ₁ ψ₂ τ : ℝ} (h₁ : ψ₁ ∈ Ioo 0 π) (h₂ : ψ₂ ∈ Ioo 0 π) (hτ : 0 < τ) :
    |gapΦ ψ₁ τ - gapΦ ψ₂ τ - 2 / π * τ * (Real.sin ψ₁ - Real.sin ψ₂)| ≤
      |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂)) := by
  have hsub : ∀ a ∈ uIcc ψ₂ ψ₁, a ∈ Ioo 0 π := by
    intro a ha
    rcases mem_uIcc.1 ha with h | h
    · exact ⟨h₂.1.trans_le h.1, h.2.trans_lt h₁.2⟩
    · exact ⟨h₁.1.trans_le h.1, h.2.trans_lt h₂.2⟩
  have e : gapΦ ψ₁ τ - gapΦ ψ₂ τ - 2 / π * τ * (Real.sin ψ₁ - Real.sin ψ₂) =
      gapG ψ₁ τ - gapG ψ₂ τ := by simp only [gapG]; ring
  rw [e]
  exact abs_sub_le_of_deriv_le_inv_sin (G := fun a ↦ gapG a τ) h₁ h₂
    (fun a ha ↦ hasDerivAt_gapG_angle (hsub a ha).1 (hsub a ha).2 hτ.le)
    (fun a ha ↦ H.abs_dpsi_le _ _ (hsub a ha).1 (hsub a ha).2 hτ)

/-- **Proposition `prop:eps-range`**, given Lemma `lem:G-bounds` (`GBounds`): under `eq:eps-range`,
`|g_B| < 1` up to the later wall. -/
theorem abs_gB_lt_one_of_le_wall {ψ ε τ : ℝ} (hψ : ψ ∈ Ioo 0 π)
    (hs : 0 < min (Real.sin (ψ + ε / 2)) (Real.sin ψ))
    (hε : |ε| < 4 * π * min (Real.sin (ψ + ε / 2)) (Real.sin ψ) / (2 * π + 1)) (hτ : 0 < τ)
    (hτ' : τ ≤ max (wallRadius (ψ + ε / 2)) (wallRadius ψ)) :
    |gapΦ (ψ + ε / 2) τ - gapΦ ψ τ| < 1 := by
  have hpi := Real.pi_pos
  have h₁ := lt_pi_of_eps_range hψ hs hε
  set s₀ := min (Real.sin (ψ + ε / 2)) (Real.sin ψ) with hs₀
  have key : ∀ a ∈ Ioo (0 : ℝ) π, s₀ ≤ Real.sin a → τ ≤ wallRadius a → τ < π / (2 * s₀) := by
    intro a ha hsa hta
    have h1 := (H.height_bounds ha.1 ha.2).2
    have h2 : τ * s₀ ≤ wallRadius a * Real.sin a :=
      mul_le_mul hta hsa hs.le (wallRadius_spec ha.1 ha.2).1.le
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hτlt : τ < π / (2 * s₀) := by
    rcases le_max_iff.1 hτ' with h | h
    · exact key _ h₁ (min_le_left _ _) h
    · exact key _ hψ (min_le_right _ _) h
  have hΔs : |Real.sin (ψ + ε / 2) - Real.sin ψ| ≤ |ε| / 2 := by
    have h := abs_sin_sub_sin_le (ψ + ε / 2) ψ
    rwa [add_sub_cancel_left, abs_div, abs_two] at h
  have hΔG : |gapG (ψ + ε / 2) τ - gapG ψ τ| ≤ |ε| / (4 * π * s₀) := by
    have h := H.abs_gB_sub_le h₁ hψ hτ
    have e : gapΦ (ψ + ε / 2) τ - gapΦ ψ τ -
        2 / π * τ * (Real.sin (ψ + ε / 2) - Real.sin ψ) =
        gapG (ψ + ε / 2) τ - gapG ψ τ := by simp only [gapG]; ring
    rw [e, add_sub_cancel_left, abs_div, abs_two, ← hs₀] at h
    refine h.trans_eq ?_
    field_simp
    ring
  have h := abs_gB_lt_one hs hε hτ.le hτlt hΔs hΔG
  have e : 2 / π * τ * (Real.sin (ψ + ε / 2) - Real.sin ψ) + (gapG (ψ + ε / 2) τ - gapG ψ τ) =
      gapΦ (ψ + ε / 2) τ - gapΦ ψ τ := by simp only [gapG]; ring
  rwa [e] at h

/-- Given Lemma `lem:G-bounds` (`GBounds`), under `eq:eps-range` both gaps stay below `2` up to
the later wall
(Proposition `prop:eps-range`). -/
theorem gapΦ_lt_two_of_le_wall {ψ ε τ : ℝ} (hψ : ψ ∈ Ioo 0 π)
    (hs : 0 < min (Real.sin (ψ + ε / 2)) (Real.sin ψ))
    (hε : |ε| < 4 * π * min (Real.sin (ψ + ε / 2)) (Real.sin ψ) / (2 * π + 1)) (hτ : 0 < τ)
    (hτ' : τ ≤ max (wallRadius (ψ + ε / 2)) (wallRadius ψ)) :
    gapΦ (ψ + ε / 2) τ < 2 ∧ gapΦ ψ τ < 2 := by
  have h₁ := lt_pi_of_eps_range hψ hs hε
  obtain ⟨h1, h2⟩ := abs_lt.1 (H.abs_gB_lt_one_of_le_wall hψ hs hε hτ hτ')
  rcases le_max_iff.1 hτ' with h | h
  · have := gapΦ_le_one_of_le_wallRadius h₁.1 h₁.2 hτ h
    constructor <;> linarith
  · have := gapΦ_le_one_of_le_wallRadius hψ.1 hψ.2 hτ h
    constructor <;> linarith

/-- **The crossover-time bound** (arXiv:2608.12191v4, App. `app:eps`), given Lemma `lem:G-bounds`
(`GBounds`): with `τ = 2mt`, `s_f = (4m/π)|sin ψ₁ − sin ψ₂| > 0` and `δ = |ψ₁ − ψ₂|/(2πs₀) < 1`,
there is a first time `t₁ > 0` with `|g_B(t₁)| = 1`, and `(1 − δ)/s_f ≤ t₁ ≤ (1 + δ)/s_f`. -/
theorem exists_crossover {ψ₁ ψ₂ m : ℝ} (h₁ : ψ₁ ∈ Ioo 0 π) (h₂ : ψ₂ ∈ Ioo 0 π) (hm : 0 < m)
    (hne : Real.sin ψ₁ ≠ Real.sin ψ₂)
    (hδ : |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂)) < 1) :
    ∃ t₁, 0 < t₁ ∧
      (1 - |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂))) /
        (4 * m / π * |Real.sin ψ₁ - Real.sin ψ₂|) ≤ t₁ ∧
      t₁ ≤ (1 + |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂))) /
        (4 * m / π * |Real.sin ψ₁ - Real.sin ψ₂|) ∧
      |gapΦ ψ₁ (2 * m * t₁) - gapΦ ψ₂ (2 * m * t₁)| = 1 ∧
      ∀ t, 0 < t → t < t₁ → |gapΦ ψ₁ (2 * m * t) - gapΦ ψ₂ (2 * m * t)| < 1 := by
  have hpi := Real.pi_pos
  set δ := |ψ₁ - ψ₂| / (2 * π * min (Real.sin ψ₁) (Real.sin ψ₂)) with hδdef
  set Δ := Real.sin ψ₁ - Real.sin ψ₂ with hΔ
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.2 hne
  have hs0 : 0 < min (Real.sin ψ₁) (Real.sin ψ₂) :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi h₁.1 h₁.2) (Real.sin_pos_of_pos_of_lt_pi h₂.1 h₂.2)
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  set gB : ℝ → ℝ := fun t ↦
    if 0 < t then gapΦ ψ₁ (2 * m * t) - gapΦ ψ₂ (2 * m * t) else 0 with hgB
  have hmt : Tendsto (fun t : ℝ ↦ 2 * m * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ ↦ 2 * m * t) (𝓝 0) (𝓝 (2 * m * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos (mul_pos two_pos hm) ht
  have hcont : ContinuousOn gB (Ici 0) := by
    intro t (ht : 0 ≤ t)
    rcases ht.lt_or_eq with ht | ht
    · have hc : ∀ ψ ∈ Ioo 0 π, ContinuousAt (fun t ↦ gapΦ ψ (2 * m * t)) t := by
        intro ψ hψ
        have h := (gapΦ_spec hψ.1 hψ.2).2.1.continuousAt
          (Ioi_mem_nhds (mul_pos (mul_pos two_pos hm) ht))
        exact ContinuousAt.comp (g := gapΦ ψ) (f := fun t ↦ 2 * m * t) h
          (continuous_const.mul continuous_id).continuousAt
      refine (((hc _ h₁).sub (hc _ h₂)).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      simp only [hgB, ite_eq_left hs, Pi.sub_apply]
    · subst ht
      have h0 : Tendsto gB (𝓝[>] 0) (𝓝 0) := by
        have h := (((gapΦ_spec h₁.1 h₁.2).2.2.1).comp hmt).sub
          (((gapΦ_spec h₂.1 h₂.2).2.2.1).comp hmt)
        rw [sub_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simp only [hgB, ite_eq_left hs, Function.comp_apply]
      have e : gB 0 = 0 := by simp [hgB]
      rw [ContinuousWithinAt, e, ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
      exact ⟨by rw [tendsto_pure_left]; intro s hs; rw [e]; exact mem_of_mem_nhds hs, h0⟩
  set a := 4 * m / π * |Δ| with ha
  have ha0 : 0 < a := by
    have := abs_pos.2 hΔ0
    positivity
  set σ := Δ / |Δ| with hσ
  have hσ1 : |σ| = 1 := by
    rw [hσ, abs_div, abs_abs, div_self (abs_pos.2 hΔ0).ne']
  have hσa : ∀ t, σ * a * t = 2 / π * (2 * m * t) * Δ := by
    intro t
    have := (abs_pos.2 hΔ0).ne'
    rw [hσ, ha]; field_simp; ring
  have hR : ∀ t, 0 ≤ t → |gB t - σ * a * t| ≤ δ := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · rw [hσa]
      simp only [hgB, ite_eq_left ht]
      exact H.abs_gB_sub_le h₁ h₂ (mul_pos (mul_pos two_pos hm) ht)
    · subst ht; simpa [hgB] using hδ0
  obtain ⟨t₁, hlo, hhi, h1, hbelow⟩ := exists_first_crossing hσ1 ha0 hδ0 hδ hcont hR
  have ht₁ : 0 < t₁ := lt_of_lt_of_le (div_pos (by linarith) ha0) hlo
  refine ⟨t₁, ht₁, hlo, hhi, ?_, fun t ht htt ↦ ?_⟩
  · simpa only [hgB, ite_eq_left ht₁] using h1
  · simpa only [hgB, ite_eq_left ht] using hbelow t ht.le htt

end GBounds

/-! ### `η` (Proposition `prop:P1-eta`) -/

/-- `η(ψ) = (4/π) τ₀(ψ) sin ψ − 1`. -/
noncomputable def eta (ψ : ℝ) : ℝ := 4 / π * (wallRadius ψ * Real.sin ψ) - 1

/-- `η = −2G(w₀)`. -/
theorem eta_eq_neg_two_gapG {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    eta ψ = -2 * gapG ψ (wallRadius ψ) := by
  have hpi := Real.pi_pos
  simp only [eta, gapG, (wallRadius_spec h0 hπ).2]
  field_simp
  ring

/-- `η(π − ψ) = η(ψ)`. -/
theorem eta_reflect {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) : eta (π - ψ) = eta ψ := by
  rw [eta, eta, wallRadius_reflect h0 hπ, Real.sin_pi_sub]

/-- With Lemma `lem:dxg`, `η` is strictly increasing on `(0, π/2]`. -/
theorem strictMonoOn_eta (H : DxGPos) : StrictMonoOn eta (Ioc 0 (π / 2)) := by
  have hpi := Real.pi_pos
  intro a ha b hb hab
  have := mul_lt_mul_of_pos_left (strictMonoOn_height H ha hb hab) (by positivity : 0 < 4 / π)
  simp only [eta]
  linarith

/-- With Lemma `lem:dxg`, `η(ψ) ≤ η(π/2) = 4τ₀(π/2)/π − 1`, with equality only at `π/2`
(eq. `eq:eta-bounds`). -/
theorem eta_le (H : DxGPos) {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) :
    eta ψ ≤ 4 * wallRadius (π / 2) / π - 1 ∧
      (ψ ≠ π / 2 → eta ψ < 4 * wallRadius (π / 2) / π - 1) := by
  have hpi := Real.pi_pos
  have hmid : π / 2 ∈ Ioc 0 (π / 2) := ⟨by linarith, le_rfl⟩
  have e : eta (π / 2) = 4 * wallRadius (π / 2) / π - 1 := by
    rw [eta, Real.sin_pi_div_two, mul_one]; ring
  have key : ψ ≠ π / 2 → eta ψ < eta (π / 2) := by
    intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact strictMonoOn_eta H ⟨h0, h.le⟩ hmid h
    · rw [← eta_reflect h0 hπ]
      exact strictMonoOn_eta H ⟨by linarith, by linarith⟩ hmid (by linarith)
  rw [← e]
  refine ⟨?_, key⟩
  rcases eq_or_ne ψ (π / 2) with h | h
  · rw [h]
  · exact (key h).le

namespace GBounds

variable (H : GBounds)
include H

/-- `0 < η < 1` (Proposition `prop:P1-eta`), given Lemma `lem:G-bounds` (`GBounds`). -/
theorem eta_mem {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < π) : 0 < eta ψ ∧ eta ψ < 1 := by
  have hτ := (wallRadius_spec h0 hπ).1
  have h1 := H.neg_half_lt _ _ h0 hπ hτ
  have h2 := H.lt_zero _ _ h0 hπ hτ
  rw [eta_eq_neg_two_gapG h0 hπ]
  constructor <;> linarith

/-- **`η → 0` as `ψ → 0⁺`** (Proposition `prop:P1-eta`), given Lemma `lem:G-bounds` (`GBounds`):
`πG = arg S(w)` when `−1/2 < G < 0`,
`S → 1` uniformly, and `|w₀| = τ₀ → ∞`. -/
theorem tendsto_eta_zero : Tendsto eta (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨C, R₀, hR₀, hS⟩ := exists_norm_gapS_sub_one_le
  have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < π := nhdsWithin_le_nhds (gt_mem_nhds hpi)
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < π ∧ R₀ ≤ wallRadius a := by
    filter_upwards [self_mem_nhdsWithin, hlt,
      tendsto_wallRadius_zero.eventually_ge_atTop R₀] with a h1 h2 h3 using ⟨h1, h2, h3⟩
  have hSlim : Tendsto (fun a ↦ gapS (ray a (wallRadius a))) (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun a ↦ C / wallRadius a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_wallRadius_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
    filter_upwards [hev] with a ha
    obtain ⟨h1, h2, h3⟩ := ha
    have hτ := (wallRadius_spec h1 h2).1
    have hn : ‖ray a (wallRadius a)‖ = wallRadius a := by
      rw [ray, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hτ.le]
    have := hS _ (ray_im_pos h1 h2 hτ) (by rw [hn]; exact h3)
    rwa [hn] at this
  have harg : Tendsto (fun a ↦ arg (gapS (ray a (wallRadius a)))) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_arg (x := 1) one_mem_slitPlane).tendsto.comp hSlim
    rwa [arg_one] at h
  have hlim : Tendsto (fun a ↦ -(2 / π) * arg (gapS (ray a (wallRadius a)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using harg.const_mul (-(2 / π))
  refine hlim.congr' ?_
  filter_upwards [hev] with a ha
  obtain ⟨h1, h2, -⟩ := ha
  have hτ := (wallRadius_spec h1 h2).1
  set τ := wallRadius a with hτdef
  set w := ray a τ with hw
  set G := gapG a τ with hG
  have hG1 := H.neg_half_lt _ _ h1 h2 hτ
  have hG2 := H.lt_zero _ _ h1 h2 hτ
  have hwim : 0 < w.im := ray_im_pos h1 h2 hτ
  have hρ := norm_gapRho_mul_exp_gapΦ h1 h2 hτ
  have hρ0 : 0 < ‖gapRho w‖ :=
    norm_pos_iff.2 (gapRho_ne_zero (mem_slitPlane_of_im_pos hwim) hwim.le)
  have hSe : gapS w = ((‖gapRho w‖ * Real.exp (-2 * w.re) : ℝ) : ℂ) *
      exp ((π * G : ℝ) * I) := by
    have e1 : -I = exp (((-(π / 2) : ℝ) : ℂ) * I) := by
      rw [show ((-(π / 2) : ℝ) : ℂ) * I = -π / 2 * I by push_cast; ring, exp_neg_pi_div_two_mul_I]
    have e2 : -2 * w = ((-2 * w.re : ℝ) : ℂ) + ((-2 * w.im : ℝ) : ℂ) * I := by
      conv_lhs => rw [← re_add_im w]
      push_cast; ring
    have e3 : exp ((π * G : ℝ) * I) = exp (((-(π / 2) : ℝ) : ℂ) * I) *
        exp ((π * gapΦ a τ : ℝ) * I) * exp (((-2 * w.im : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have him : w.im = τ * Real.sin a := ray_im a τ
      have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      rw [him, hG, gapG]; push_cast; field_simp; ring
    rw [e3, gapS]
    conv_lhs => rw [← hρ, ← hw, e2, e1, Complex.exp_add]
    push_cast; ring
  have harg' : arg (gapS w) = π * G := by
    rw [hSe, arg_ofReal_mul (mul_pos hρ0 (Real.exp_pos _)), arg_exp_mul_I, toIocMod_eq_self]
    have h3 := mul_lt_mul_of_pos_left hG1 hpi
    have h4 := mul_lt_mul_of_pos_left hG2 hpi
    constructor <;> linarith
  rw [harg', eta_eq_neg_two_gapG h1 h2]
  change -(2 / π) * (π * G) = -2 * gapG a τ
  rw [← hG]
  field_simp

end GBounds

/-! ### The Poisson-kernel identities (eq. `eq:poisson-grad`) -/

/-- The Poisson kernel of the upper half-plane, `Im w/(π|t − w|²) = Im(1/(t − w))/π`. -/
theorem poisson_eq_im (w : ℂ) (t : ℝ) :
    w.im / (π * normSq (t - w)) = (1 / ((t : ℂ) - w)).im / π := by
  rw [one_div, inv_im, sub_im, ofReal_im, zero_sub, neg_neg, div_div, mul_comm]

/-- The derivative of the Poisson kernel `P_w(t) = Im(1/(t − w))/π` of the upper half-plane in the
direction `e`: `Im(e/(t − w)²)/π`. -/
noncomputable def dPoisson (w e : ℂ) (t : ℝ) : ℝ := (e / (t - w) ^ 2).im / π

theorem hasDerivAt_poisson {w e : ℂ} (hw : 0 < w.im) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((1 / (t - (w + s * e))).im) / π) (dPoisson w e t) 0 := by
  have hne : (t : ℂ) - w ≠ 0 := by
    intro h; have := congrArg im h; simp at this; linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ (t : ℂ) - (w + s * e)) (-(1 * e)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const e).const_add w).const_sub (t : ℂ)
  have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).div h1 (by simpa using hne)
  have h3 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  refine (h3.div_const π).congr_deriv ?_
  simp [dPoisson]

/-- The substitution `t = Re w + Im w · tan θ`. -/
theorem integral_eq_integral_tan {w : ℂ} (hw : 0 < w.im) (f : ℝ → ℝ) :
    ∫ t, f t = ∫ θ in Ioo (-(π / 2)) (π / 2),
      w.im / Real.cos θ ^ 2 * f (w.re + w.im * Real.tan θ) := by
  have himg : (fun θ ↦ w.re + w.im * Real.tan θ) '' Ioo (-(π / 2)) (π / 2) = univ := by
    refine eq_univ_of_forall fun t ↦
      ⟨Real.arctan ((t - w.re) / w.im), Real.arctan_mem_Ioo _, ?_⟩
    simp only [Real.tan_arctan]
    field_simp; ring
  have hd : ∀ θ ∈ Ioo (-(π / 2)) (π / 2), HasDerivWithinAt
      (fun θ ↦ w.re + w.im * Real.tan θ) (w.im / Real.cos θ ^ 2) (Ioo (-(π / 2)) (π / 2)) θ := by
    intro θ hθ
    have hc := (Real.cos_pos_of_mem_Ioo hθ).ne'
    refine (((Real.hasDerivAt_tan hc).const_mul w.im).const_add w.re).hasDerivWithinAt.congr_deriv ?_
    ring
  have hinj : InjOn (fun θ ↦ w.re + w.im * Real.tan θ) (Ioo (-(π / 2)) (π / 2)) := by
    intro a ha b hb h
    have h' : w.im * Real.tan a = w.im * Real.tan b := add_left_cancel h
    exact Real.injOn_tan ha hb (mul_left_cancel₀ hw.ne' h')
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj f
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hc := Real.cos_pos_of_mem_Ioo hθ
  simp only [smul_eq_mul]
  rw [abs_of_pos (div_pos hw (pow_pos hc 2))]

/-- In the variable `θ` the kernel derivative times `dt` is `Im(−e·e^{−2iθ})/(π Im w) dθ`. -/
theorem jacobian_mul_dPoisson {w e : ℂ} (hw : 0 < w.im) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    w.im / Real.cos θ ^ 2 * dPoisson w e (w.re + w.im * Real.tan θ) =
      (-e * exp ((-(2 * θ) : ℝ) * I)).im / (π * w.im) := by
  have hc := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  have hy : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have key : ((w.re + w.im * Real.tan θ : ℝ) : ℂ) - w =
      -I * w.im * exp (θ * I) / Real.cos θ := by
    have h1 : ((w.re + w.im * Real.tan θ : ℝ) : ℂ) - w =
        w.im * (Real.tan θ : ℂ) - w.im * I := by
      conv_lhs => rw [show w = (w.re : ℂ) + w.im * I from (re_add_im w).symm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      push_cast; ring
    rw [h1, exp_mul_I, ← ofReal_cos, ← ofReal_sin, eq_div_iff hcC, Real.tan_eq_sin_div_cos]
    push_cast
    rw [← ofReal_cos, ← ofReal_sin]
    field_simp
    linear_combination (Real.sin θ : ℂ) * I_sq
  have hsq : e / (((w.re + w.im * Real.tan θ : ℝ) : ℂ) - w) ^ 2 =
      ((Real.cos θ ^ 2 / w.im ^ 2 : ℝ) : ℂ) * (-e * exp ((-(2 * θ) : ℝ) * I)) := by
    have e2 : exp ((-(2 * θ) : ℝ) * I) = (exp (θ * I) ^ 2)⁻¹ := by
      rw [sq, ← Complex.exp_add, ← Complex.exp_neg]
      push_cast; ring_nf
    have hne : exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    have hden : (-I * w.im * exp (θ * I) / Real.cos θ) ^ 2 =
        -((w.im : ℂ) ^ 2 * exp (θ * I) ^ 2 / (Real.cos θ : ℂ) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, neg_sq, I_sq]; ring
    rw [key, e2, hden, ofReal_div, ofReal_pow, ofReal_pow]
    field_simp
  rw [dPoisson, hsq, im_ofReal_mul]
  field_simp

/-- **`∫ ∂_e P_w(t) dt = 0`** (eq. `eq:poisson-grad`). -/
theorem integral_dPoisson {w : ℂ} (hw : 0 < w.im) (e : ℂ) : ∫ t, dPoisson w e t = 0 := by
  have hpi := Real.pi_pos
  rw [integral_eq_integral_tan hw, setIntegral_congr_fun measurableSet_Ioo
    fun θ hθ ↦ jacobian_mul_dPoisson (e := e) hw hθ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ ↦ (-e * exp ((-(2 * θ) : ℝ) * I) / (-2 * I)).im / (π * w.im))
      ((-e * exp ((-(2 * θ) : ℝ) * I)).im / (π * w.im)) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ ↦ exp ((-(2 * θ) : ℝ) * I))
        (exp ((-(2 * θ) : ℝ) * I) * (((-(2 * 1) : ℝ) : ℂ) * I)) θ :=
      (((((hasDerivAt_id θ).const_mul 2).neg).ofReal_comp).mul_const I).cexp
    have h2 := (h1.const_mul (-e)).div_const (-2 * I)
    refine ((imCLM.hasFDerivAt.comp_hasDerivAt θ h2).div_const (π * w.im)).congr_deriv ?_
    simp only [imCLM_apply]
    congr 2
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_eq_zero]
  congr 3
  have : ((-(2 * (π / 2)) : ℝ) : ℂ) * I = ((-(2 * -(π / 2)) : ℝ) : ℂ) * I - 2 * π * I := by
    push_cast; ring
  rw [this, Complex.exp_sub, exp_two_pi_mul_I, div_one]

/-- **`∫ |∂_e P_w(t)| dt = 2/(π Im w)`** for `|e| = 1` (eq. `eq:poisson-grad`). -/
theorem integral_abs_dPoisson {w e : ℂ} (hw : 0 < w.im) (he : ‖e‖ = 1) :
    ∫ t, |dPoisson w e t| = 2 / (π * w.im) := by
  have hpi := Real.pi_pos
  set β := arg (-e) with hβ
  have hβe : -e = exp ((β : ℝ) * I) := by
    have := norm_mul_exp_arg_mul_I (-e)
    rw [norm_neg, he, ofReal_one, one_mul] at this
    exact this.symm
  rw [integral_eq_integral_tan hw]
  have h1 : ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      w.im / Real.cos θ ^ 2 * |dPoisson w e (w.re + w.im * Real.tan θ)| =
        |Real.sin (β - 2 * θ)| / (π * w.im) := by
    intro θ hθ
    have hc := Real.cos_pos_of_mem_Ioo hθ
    have hj : 0 ≤ w.im / Real.cos θ ^ 2 := (div_pos hw (pow_pos hc 2)).le
    have hexp : -e * exp ((-(2 * θ) : ℝ) * I) = exp (((β - 2 * θ : ℝ) : ℂ) * I) := by
      rw [hβe, ← Complex.exp_add]; push_cast; ring_nf
    rw [← abs_of_nonneg hj, ← abs_mul, jacobian_mul_dPoisson hw hθ, hexp, exp_ofReal_mul_I_im,
      abs_div, abs_of_pos (mul_pos hpi hw)]
  rw [setIntegral_congr_fun measurableSet_Ioo h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_div]
  have h2 : ∫ θ in -(π / 2)..π / 2, |Real.sin (β - 2 * θ)| = 2 := by
    rw [intervalIntegral.integral_comp_sub_mul (fun x ↦ |Real.sin x|) two_ne_zero]
    have hper : Function.Periodic (fun x ↦ |Real.sin x|) π := fun x ↦ by
      simp [Real.sin_add_pi]
    have e1 : β - 2 * -(π / 2) = β - π + π + π := by ring
    have e2 : β - 2 * (π / 2) = β - π := by ring
    have hsplit : ∫ x in β - π..β - π + π + π, |Real.sin x| = 2 + 2 := by
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ |Real.sin x|) volume a b :=
        fun a b ↦ Real.continuous_sin.abs.intervalIntegrable a b
      have hone : ∀ t : ℝ, ∫ x in t..t + π, |Real.sin x| = 2 := by
        intro t
        rw [hper.intervalIntegral_add_eq t 0, zero_add,
          intervalIntegral.integral_congr (g := Real.sin) fun x hx ↦ ?_, integral_sin]
        · rw [Real.cos_pi, Real.cos_zero]; norm_num
        · rw [uIcc_of_le hpi.le] at hx
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ (β - π + π)) (hint _ _),
        hone, hone]
    rw [e1, e2, hsplit, smul_eq_mul]
    norm_num
  rw [h2]

/-- The gradient bound of the proof of Lemma `lem:G-bounds`: for boundary data `h` with
`|h| ≤ 1/4`, `|∫ ∂_e P_w h| ≤ 1/(2π Im w)`. -/
theorem abs_integral_dPoisson_mul_le {w e : ℂ} (hw : 0 < w.im) (he : ‖e‖ = 1) {h : ℝ → ℝ}
    (hh : ∀ t, |h t| ≤ 1 / 4) : |∫ t, dPoisson w e t * h t| ≤ 1 / (2 * π * w.im) := by
  have hpi := Real.pi_pos
  have hint : Integrable fun t ↦ |dPoisson w e t| := by
    by_contra hc
    have h0 := integral_abs_dPoisson hw he
    rw [integral_undef hc] at h0
    have : 0 < 2 / (π * w.im) := by positivity
    linarith
  have h1 : ‖∫ t, dPoisson w e t * h t‖ ≤ ∫ t, |dPoisson w e t| * (1 / 4) := by
    refine norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hh t) (abs_nonneg _)
  rw [Real.norm_eq_abs, integral_mul_const, integral_abs_dPoisson hw he] at h1
  refine h1.trans_eq ?_
  have := hw.ne'
  field_simp
  ring

end K3Atoms.GapAngle
