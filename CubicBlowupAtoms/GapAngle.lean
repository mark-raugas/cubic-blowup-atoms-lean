/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.BesselK0Gap

/-!
# The `ℙ¹` gap as a function of the angle: wall positions and their splitting

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", §`sec:models`
and appendix `app:P1-angle`: Lemma `lem:imF`, Theorem `thm:tau0-angle` (the exact parts), Corollary
`cor:wall-split`, Lemma `lem:I0-zeros`, and the elementary steps of Propositions `prop:P1-eta` and
`prop:eps-range`; and arXiv:2608.12191v4, §`sec:P1`, §`sec:epsilon`, and the crossover-time bound of
App. `app:eps`.

Along the ray `w = τe^{iψ}`, the gap of Lemma `lem:gap-monotone` of arXiv:2608.12191v4 is the
continuous lift of `(1/π) arg ρ`, `ρ = 1 + iπ I₀/K₀`, normalised at `0⁺`
(`BesselK0Gap.exists_gap_lift`). Cauchy's theorem on an annular sector (`BesselK0Gap.rect_relation`)
expresses every such lift by one formula, `g(τ) = (1/π) arg ρ(τ) − ∫₀^ψ Im F(τe^{iy}) dy`
(`gap_eq_gapΦ`), which is how the gap depends on the angle: `∂_ψ g = −Im F`.

## Main definitions

* `gapΦ ψ τ`: the gap at the point `τe^{iψ}`, as the formula above.

## Main results

* `gapF_ofReal_im_neg`, `gapF_imagAxis_im`: `Im F < 0` on `(0, ∞)`, `Im F = 0` on `i(0, ∞)`;
  `norm_gapRho_imagAxis`: `|ρ| = 1` on `i(0, ∞)`;
* **`gapF_im_neg`**: `Im F < 0` on the open first quadrant (Phragmén–Lindelöf in the quadrant
  for `exp(−iF)`, then the strict maximum modulus principle) — Lemma `lem:imF`;
* `gap_eq_gapΦ`, `gapΦ_spec`: every lift equals `gapΦ ψ`; it is positive, strictly increasing,
  and crosses `1` exactly once;
* **`gapΦ_lt_gapΦ`**: for `0 < ψ₁ < ψ₂ ≤ π/2` the gap is strictly larger on the ray `ψ₂`;
* **`crossing_lt`**: hence the wall `τ₀(ψ)` is strictly decreasing on `(0, π/2]`;
  `gapΦ_reflect`: `gapΦ (π − ψ) = gapΦ ψ`;
* **`crossing_iff`**: for `ψ₁, ψ₂ ∈ (0, π)`, the two walls coincide iff `ψ₁ = ψ₂` or
  `ψ₁ + ψ₂ = π` — Corollary `cor:wall-split` (the non-vanishing of the wall separation for every
  `ε`, not only small `ε`);
* **`two_le_gapΦ_of_besselI_eq_zero`**: at a zero of `I₀` on the ray, the gap is a positive even
  integer, so the zero lies beyond the wall — Lemma `lem:I0-zeros`;
* elementary steps: `crossing_mul_sin_bounds` (`π/4 < τ₀ sin ψ < π/2` from `−1/2 < G < 0`),
  `sin_add_half_sub_sin` (the exact phase clock), `abs_gB_lt_one` (the explicit range of `ε`),
  `fract_lt_of_gap` (the gluing inequality between the walls), `abs_lt_one_of_lt_bracket` and
  `one_le_abs_at_bracket` and `exists_first_crossing` (the crossover bracket).

## Continuation

`CubicBlowupAtoms.GapAngleModels` treats the hidden resonance, the derivatives of the wall (`τ₀′`,
`τ₀″(π/2)`), Proposition `prop:imag-axis` and the consequences of Lemmas `lem:G-bounds` and
`lem:dxg`, which enter there as hypothesis structures (as does the value of `K₀` on the imaginary
axis: Mathlib has no `Y₀`).

## References

* arXiv:2608.12191v4, Lemma `lem:gap-monotone`, Prop. `prop:P1-entry`, Lemma `lem:prod-path`,
  Prop. `prop:not-a-wall`, §`sec:epsilon`, App. `app:eps`.
* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", §`sec:models`,
  appendix `app:P1-angle`.
-/

@[expose] public section

namespace K3Atoms.GapAngle

open Complex Set Filter Topology K3Atoms.GapMonotone K3Atoms.BesselK0Input K3Atoms.BesselK0Gap
  K3Atoms.BesselK0Uniform
open scoped Real ComplexConjugate

/-! ### `Im F` on the boundary of the quadrant -/

theorem ray_re (ψ τ : ℝ) : (ray ψ τ).re = τ * Real.cos ψ := by
  simp [ray, exp_re, exp_im, mul_comm]

/-- `F` is holomorphic on the open upper half-plane. -/
theorem differentiableOn_gapF : DifferentiableOn ℂ gapF {w | 0 < w.im} := by
  intro w (hw : 0 < w.im)
  have hK := besselK₀_ne_zero (mem_slitPlane_of_im_pos hw)
  have hKn := besselK₀_ne_zero (neg_mem_slitPlane_of_im_pos hw)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have h1 : DifferentiableAt ℂ besselK₀ w := differentiableOn_besselK₀.differentiableAt
    (isOpen_slitPlane.mem_nhds (mem_slitPlane_of_im_pos hw))
  have h2 : DifferentiableAt ℂ (fun z ↦ besselK₀ (-z)) w :=
    DifferentiableAt.comp (g := besselK₀) w (differentiableOn_besselK₀.differentiableAt
      (isOpen_slitPlane.mem_nhds (neg_mem_slitPlane_of_im_pos hw))) differentiableAt_id.neg
  have hd : DifferentiableAt ℂ (fun z ↦ (besselK₀ z * besselK₀ (-z))⁻¹) w :=
    (h1.mul h2).inv (mul_ne_zero hK hKn)
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hw] with z (hz : 0 < z.im)
  rw [gapF_eq hz, one_div]

/-- `F(−w̄) = conj F(w)` on the open upper half-plane (Schwarz reflection for `K₀`). -/
theorem gapF_neg_conj {w : ℂ} (hw : 0 < w.im) : gapF (-(conj w)) = conj (gapF w) := by
  have hw' : 0 < (-(conj w)).im := by simpa using hw
  rw [gapF_eq hw', gapF_eq hw, neg_neg, map_div₀, map_one, map_mul,
    ← besselK₀_conj (mem_slitPlane_of_im_pos hw),
    ← besselK₀_conj (neg_mem_slitPlane_of_im_pos hw), map_neg]
  ring_nf

/-- `|ρ| = 1` on the imaginary axis: `ρ(iy) = K₀(−iy)/K₀(iy) = conj K₀(iy)/K₀(iy)`
(Proposition `prop:imag-axis`). -/
theorem norm_gapRho_imagAxis {y : ℝ} (hy : 0 < y) : ‖gapRho (y * I)‖ = 1 := by
  have hw : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hs := mem_slitPlane_of_im_pos hw
  rw [gapRho_eq hw]
  have e : -((y : ℂ) * I) = conj ((y : ℂ) * I) := by simp [map_mul, conj_I]
  rw [e, besselK₀_conj hs, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.2 (besselK₀_ne_zero hs))]

/-- `F` is real on the imaginary axis. -/
theorem gapF_imagAxis_im {y : ℝ} (hy : 0 < y) : (gapF (y * I)).im = 0 := by
  have hw : 0 < ((y : ℂ) * I).im := by simpa using hy
  have h := gapF_neg_conj hw
  have e : -(conj ((y : ℂ) * I)) = y * I := by simp [map_mul, conj_I]
  rw [e] at h
  exact conj_eq_iff_im.mp h.symm

/-- `Im F(x) = −π I₀(x)/(K₀(x)|K₀(x) + iπI₀(x)|²) < 0` for `x > 0`. -/
theorem gapF_ofReal_im_neg {x : ℝ} (hx : 0 < x) : (gapF x).im < 0 := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hk : 0 < (besselK₀ x).re := besselK₀_ofReal_pos hx
  have hj : 1 ≤ (besselI 0 x).re := one_le_besselI_zero_ofReal_re x
  have hK := besselK₀_ofReal_eq hx
  have hI := besselI_zero_ofReal_eq x
  set k := (besselK₀ x).re
  set j := (besselI 0 x).re
  have hz : besselK₀ x * (besselK₀ x + π * I * besselI 0 x) = ((k * k : ℝ) : ℂ) +
      ((π * k * j : ℝ) : ℂ) * I := by
    rw [hK, hI]; push_cast; ring
  have him : (((k * k : ℝ) : ℂ) + ((π * k * j : ℝ) : ℂ) * I).im = π * k * j := by simp
  have hpos : 0 < π * k * j := by positivity
  have hne : ((k * k : ℝ) : ℂ) + ((π * k * j : ℝ) : ℂ) * I ≠ 0 := by
    intro h; have := congrArg im h; rw [him, zero_im] at this; linarith
  simp only [gapF, hx0, ite_false, hz]
  rw [inv_im, him]
  exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.2 hne)

/-! ### `Im F < 0` on the open quadrant -/

/-- `Im F` is bounded above on the closed first quadrant (asymptotics outside a disc,
compactness inside). -/
theorem gapF_im_bounded_above : ∃ C, ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → (gapF z).im ≤ C := by
  obtain ⟨C, R, hCR⟩ := gapF_asymp
  have hK : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_gapF'.mono inter_subset_left)
  refine ⟨max B |C|, fun z hre him ↦ ?_⟩
  by_cases hR : R ≤ ‖z‖
  · rcases him.lt_or_eq with hpos | hzero
    · have h1 := (abs_im_le_norm _).trans (hCR z hpos hR)
      have hsplit : (gapF z).im = (gapF z + 2 * I / π * z).im - 2 / π * z.re := by
        have : 2 * I / π * z = ((2 / π : ℝ) : ℂ) * (I * z) := by push_cast; ring
        rw [add_im, this, im_ofReal_mul, I_mul_im]; ring
      have h2 : 0 ≤ 2 / π * z.re := by positivity
      have h3 := le_of_abs_le h1
      have h4 := le_abs_self C
      have h5 := le_max_right B |C|
      linarith
    · have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hzero])
      rcases hre.lt_or_eq with hr | hr
      · rw [hz]; have := gapF_ofReal_im_neg hr
        have := abs_nonneg C; have := le_max_right B |C|; linarith
      · rw [hz, ← hr]; simp [gapF_zero]
  · have hz' : z ∈ {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R :=
      ⟨him, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
    have h1 := hB z hz'
    have h2 := le_of_abs_le ((abs_im_le_norm (gapF z)).trans h1)
    have h4 := le_max_left B |C|
    linarith

theorem norm_exp_neg_I_mul (u : ℂ) : ‖exp (-I * u)‖ = Real.exp u.im := by
  rw [norm_exp]; congr 1; simp [neg_mul]

/-- **Lemma `lem:imF`, weak form**: `Im F ≤ 0` on the closed first quadrant. -/
theorem gapF_im_nonpos {z : ℂ} (hre : 0 ≤ z.re) (him : 0 ≤ z.im) : (gapF z).im ≤ 0 := by
  obtain ⟨C, hC⟩ := gapF_im_bounded_above
  set f : ℂ → ℂ := fun w ↦ exp (-I * gapF w) with hf
  have hsub : closure (Ioi (0 : ℝ) ×ℂ Ioi 0) ⊆ {w : ℂ | 0 ≤ w.im} := by
    rw [closure_reProdIm, closure_Ioi]; exact fun w hw ↦ hw.2
  have hd : DiffContOnCl ℂ f (Ioi 0 ×ℂ Ioi 0) := by
    refine ⟨?_, ?_⟩
    · refine ((differentiableOn_gapF.const_mul (-I)).cexp).mono fun w hw ↦ ?_
      exact (show (0 : ℝ) < w.im from hw.2)
    · exact ((continuousOn_gapF'.mono hsub).const_smul (-I)).cexp
  have hB : ∃ c < (2 : ℝ), ∃ B, f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)]
      fun w ↦ Real.exp (B * ‖w‖ ^ c) := by
    refine ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound (Real.exp C) ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw ↦ ?_)
    simp only [hf, norm_exp_neg_I_mul, zero_mul, Real.exp_zero, norm_one, mul_one]
    exact Real.exp_le_exp.2 (hC w (le_of_lt hw.1) (le_of_lt hw.2))
  have hbre : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ 1 := by
    intro x hx
    simp only [hf, norm_exp_neg_I_mul]
    rw [Real.exp_le_one_iff]
    rcases hx.lt_or_eq with h | h
    · exact (gapF_ofReal_im_neg h).le
    · rw [← h]; simp [gapF_zero]
  have hbim : ∀ x : ℝ, 0 ≤ x → ‖f (x * I)‖ ≤ 1 := by
    intro x hx
    simp only [hf, norm_exp_neg_I_mul]
    rw [Real.exp_le_one_iff]
    rcases hx.lt_or_eq with h | h
    · exact (gapF_imagAxis_im h).le
    · rw [← h]; simp [gapF_zero]
  have := PhragmenLindelof.quadrant_I hd hB hbre hbim hre him
  simp only [hf, norm_exp_neg_I_mul] at this
  exact Real.exp_le_one_iff.1 this

/-- **Lemma `lem:imF`**: `Im F < 0` on the open first quadrant. -/
theorem gapF_im_neg {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) : (gapF z).im < 0 := by
  rcases (gapF_im_nonpos hre.le him.le).lt_or_eq with h | h
  · exact h
  exfalso
  set U : Set ℂ := Ioi 0 ×ℂ Ioi 0 with hU
  set f : ℂ → ℂ := fun w ↦ exp (-I * gapF w) with hf
  have hopen : IsOpen U := isOpen_Ioi.reProdIm isOpen_Ioi
  have hconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (0 : ℝ)).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have hdiff : DifferentiableOn ℂ f U :=
    ((differentiableOn_gapF.const_mul (-I)).cexp).mono fun w hw ↦
      (show (0 : ℝ) < w.im from hw.2)
  have hzU : z ∈ U := ⟨hre, him⟩
  have hmax : IsMaxOn (norm ∘ f) U z := by
    intro w hw
    simp only [mem_ofPred_eq, Function.comp_apply, hf, norm_exp_neg_I_mul, h, Real.exp_zero]
    exact Real.exp_le_one_iff.2 (gapF_im_nonpos (le_of_lt hw.1) (le_of_lt hw.2))
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hdiff hzU hmax
  -- `Im F ≡ 0` on `U`
  have hzero : EqOn (fun w ↦ (gapF w).im) (fun _ ↦ (0 : ℝ)) U := by
    intro w hw
    have := congrArg norm (heq hw)
    simp only [Function.const_apply, hf, norm_exp_neg_I_mul, h, Real.exp_zero,
      Real.exp_eq_one_iff] at this
    exact this
  have hcl : closure U = Ici 0 ×ℂ Ici 0 := by rw [hU, closure_reProdIm, closure_Ioi]
  have hcont : ContinuousOn (fun w ↦ (gapF w).im) (closure U) := by
    refine continuous_im.comp_continuousOn (continuousOn_gapF'.mono ?_)
    rw [hcl]; exact fun w hw ↦ hw.2
  have hext := hzero.of_subset_closure hcont continuousOn_const subset_closure le_rfl
  have h1 : ((1 : ℝ) : ℂ) ∈ closure U := by
    rw [hcl]; exact ⟨by simp, by simp⟩
  have := hext h1
  simp only at this
  exact (gapF_ofReal_im_neg one_pos).ne this

/-! ### The gap as a function of the angle -/

/-- The gap at `τe^{iψ}`: `(1/π) arg ρ(τ) − ∫₀^ψ Im F(τe^{iy}) dy`. -/
noncomputable def gapΦ (ψ τ : ℝ) : ℝ :=
  arg (gapRho τ) / π - ∫ y in (0 : ℝ)..ψ, (gapF (ray y τ)).im

theorem continuousOn_arc_im {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun y ↦ (gapF (ray y τ)).im) (Icc 0 π) :=
  continuous_im.comp_continuousOn (continuousOn_gapF'.comp (continuous_ray_angle τ).continuousOn
    fun _ hy ↦ ray_angle_im_nonneg hτ hy)

theorem intervalIntegrable_arc_im {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) :
    IntervalIntegrable (fun y ↦ (gapF (ray y τ)).im) MeasureTheory.volume a b :=
  ((continuousOn_arc_im hτ).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- **Every lift of the gap is `gapΦ ψ`** (Cauchy's theorem on an annular sector, then
`r → 0⁺`). -/
theorem gap_eq_gapΦ {g : ℝ → ℝ} {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π)
    (lift : ∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * g τ : ℝ) * I))
    (g_cont : ContinuousOn g (Ioi 0)) (g_zero : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ R, 0 < R → g R = gapΦ ψ R := by
  have hg : ∀ τ, 0 < τ → HasDerivAt g ((gapF (ray ψ τ)).re / τ) τ :=
    (K0Input.ofBessel hψ0 hψπ lift g_cont g_zero).hasDerivAt
  set A : ℝ → ℝ := fun ρ ↦ ∫ y in (0 : ℝ)..ψ, (gapF (ray y ρ)).im with hAdef
  set g₀ : ℝ → ℝ := fun x ↦ arg (gapRho x) / π with hg₀def
  have ftc1 : ∀ r R : ℝ, 0 < r → 0 < R →
      ∫ x in Real.log r..Real.log R, (gapF (ray ψ (Real.exp x))).re = g R - g r := by
    intro r R hr hR
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ g (Real.exp x))
      (f' := fun x ↦ (gapF (ray ψ (Real.exp x))).re) (a := Real.log r) (b := Real.log R)
      (fun x _ ↦ by
        have h := (hg (Real.exp x) (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
        refine HasDerivAt.congr_deriv (f := fun x ↦ g (Real.exp x)) h ?_
        have := Real.exp_pos x
        field_simp)
      ((continuous_re.comp (continuous_gapF_ray_exp hψ0.le hψπ)).intervalIntegrable _ _)
    rwa [Real.exp_log hr, Real.exp_log hR] at this
  have ftc0 : ∀ r R : ℝ, 0 < r → 0 < R →
      ∫ x in Real.log r..Real.log R, (gapF (Real.exp x)).re = g₀ R - g₀ r := by
    intro r R hr hR
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ g₀ (Real.exp x))
      (f' := fun x ↦ (gapF (Real.exp x)).re) (a := Real.log r) (b := Real.log R)
      (fun x _ ↦ by
        have h := (hasDerivAt_arg_gapRho (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
        refine HasDerivAt.congr_deriv (f := fun x ↦ g₀ (Real.exp x)) h ?_
        have := Real.exp_pos x
        field_simp)
      ((continuous_re.comp continuous_gapF_exp).intervalIntegrable _ _)
    rwa [Real.exp_log hr, Real.exp_log hR] at this
  intro R hR
  have hlim : Tendsto (fun r ↦ g r - g₀ r + A r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (g_zero.sub tendsto_arg_gapRho).add (tendsto_arc_zero hψ0)
  have hconst : ∀ᶠ r in 𝓝[>] 0, g R - g₀ R + A R = g r - g₀ r + A r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have := rect_relation hψ0 hψπ hr hR
    rw [ftc0 r R hr hR, ftc1 r R hr hR] at this
    simp only [hAdef]
    linarith
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hlim
  simp only [gapΦ, hg₀def, hAdef] at this ⊢
  linarith

/-- `gapΦ ψ` is the gap of Lemma `lem:gap-monotone` of arXiv:2608.12191v4: a lift of `(1/π) arg ρ`
along the ray, continuous, normalised at `0⁺`, positive and strictly increasing, with a unique
crossing of `1`. -/
theorem gapΦ_spec {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) :
    (∀ τ : ℝ, 0 < τ → besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ) =
      ‖besselK₀ (-ray ψ τ) / besselK₀ (ray ψ τ)‖ * exp ((π * gapΦ ψ τ : ℝ) * I)) ∧
      ContinuousOn (gapΦ ψ) (Ioi 0) ∧ Tendsto (gapΦ ψ) (𝓝[>] 0) (𝓝 0) ∧
      (∀ τ, 0 < τ → 0 < gapΦ ψ τ) ∧ StrictMonoOn (gapΦ ψ) (Ioi 0) ∧
      ∃! τ₀, 0 < τ₀ ∧ gapΦ ψ τ₀ = 1 := by
  obtain ⟨g, hl, hc, -, h0, hpos, hmono, ⟨τ₀, hτ₀, huniq⟩, -⟩ :=
    K0Input.gap_monotone_besselK₀' hψ0 hψπ
  have heq := gap_eq_gapΦ hψ0 hψπ hl hc h0
  have hEq : EqOn g (gapΦ ψ) (Ioi 0) := fun τ hτ ↦ heq τ hτ
  refine ⟨fun τ hτ ↦ by rw [← heq τ hτ]; exact hl τ hτ, hc.congr hEq.symm, ?_,
    fun τ hτ ↦ by rw [← heq τ hτ]; exact hpos τ hτ, ?_,
    ⟨τ₀, ⟨hτ₀.1, (by rw [← heq τ₀ hτ₀.1]; exact hτ₀.2.1)⟩, ?_⟩⟩
  · refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) using heq τ hτ
  · intro a ha b hb hab; rw [← heq a ha, ← heq b hb]; exact hmono ha hb hab
  · rintro τ ⟨hτ, h1⟩
    rw [← heq τ hτ] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hτ₀.2.2.1 τ hτ h; linarith
    · have := hτ₀.2.2.2.1 τ h; linarith

/-- **The gap increases with the angle on `(0, π/2]`**: `gapΦ ψ₂ τ − gapΦ ψ₁ τ =
−∫_{ψ₁}^{ψ₂} Im F(τe^{iy}) dy > 0`. -/
theorem gapΦ_lt_gapΦ {ψ₁ ψ₂ τ : ℝ} (h0 : 0 < ψ₁) (h12 : ψ₁ < ψ₂) (h2 : ψ₂ ≤ π / 2)
    (hτ : 0 < τ) : gapΦ ψ₁ τ < gapΦ ψ₂ τ := by
  have hπ := Real.pi_pos
  have hm1 : ψ₁ ∈ Icc 0 π := ⟨h0.le, by linarith⟩
  have hm2 : ψ₂ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have hm0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, hπ.le⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_arc_im hτ.le hm0 hm2) (intervalIntegrable_arc_im hτ.le hm0 hm1)
  have hpos : 0 < ∫ y in ψ₁..ψ₂, -(gapF (ray y τ)).im := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_arc_im hτ.le hm1 hm2).neg (fun y hy ↦ ?_) h12
    have hy0 : 0 < y := h0.trans hy.1
    have hyπ : y < π / 2 := hy.2.trans_le h2
    refine neg_pos.2 (gapF_im_neg ?_ ?_)
    · rw [ray_re]; exact mul_pos hτ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hyπ⟩)
    · exact ray_im_pos hy0 (by linarith) hτ
  rw [intervalIntegral.integral_neg] at hpos
  simp only [gapΦ]
  linarith

/-- **The wall `τ₀(ψ)` is strictly decreasing on `(0, π/2]`.** -/
theorem crossing_lt {ψ₁ ψ₂ τ₁ τ₂ : ℝ} (h0 : 0 < ψ₁) (h12 : ψ₁ < ψ₂) (h2 : ψ₂ ≤ π / 2)
    (hτ₁ : 0 < τ₁) (hg₁ : gapΦ ψ₁ τ₁ = 1) (hτ₂ : 0 < τ₂) (hg₂ : gapΦ ψ₂ τ₂ = 1) : τ₂ < τ₁ := by
  have hπ := Real.pi_pos
  by_contra h
  push Not at h
  have hmono := (gapΦ_spec (h0.trans h12) (by linarith)).2.2.2.2.1
  have h1 := gapΦ_lt_gapΦ h0 h12 h2 hτ₁
  have h3 := hmono.monotoneOn hτ₁ hτ₂ h
  linarith

/-- `Im F(τe^{i(π−u)}) = −Im F(τe^{iu})` on `[0, π]` (`F(−w̄) = conj F(w)`, extended to the axis by
continuity). -/
theorem arc_im_reflect {τ u : ℝ} (hτ : 0 ≤ τ) (hu : u ∈ Icc 0 π) :
    (gapF (ray (π - u) τ)).im = -(gapF (ray u τ)).im := by
  rcases hτ.lt_or_eq with hτ | hτ
  · have hπ := Real.pi_pos
    have hc1 : ContinuousOn (fun u ↦ (gapF (ray (π - u) τ)).im) (Icc 0 π) :=
      (continuousOn_arc_im hτ.le).comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hc2 : ContinuousOn (fun u ↦ -(gapF (ray u τ)).im) (Icc 0 π) :=
      (continuousOn_arc_im hτ.le).neg
    have hopen : EqOn (fun u ↦ (gapF (ray (π - u) τ)).im) (fun u ↦ -(gapF (ray u τ)).im)
        (Ioo 0 π) := by
      intro u hu
      simp only
      rw [ray_reflect, gapF_neg_conj (ray_im_pos hu.1 hu.2 hτ), conj_im]
    have hcl : Icc 0 π ⊆ closure (Ioo (0 : ℝ) π) := by rw [closure_Ioo hπ.ne]
    exact hopen.of_subset_closure hc1 hc2 Ioo_subset_Icc_self hcl hu
  · subst hτ
    have h0 : ∀ v : ℝ, ray v 0 = 0 := fun v ↦ by simp [ray]
    simp [h0, gapF_zero]

/-- **Reflection**: `gapΦ (π − ψ) = gapΦ ψ` for `ψ ∈ [0, π]`, `τ ≥ 0`. -/
theorem gapΦ_reflect {ψ τ : ℝ} (hψ0 : 0 ≤ ψ) (hψπ : ψ ≤ π) (hτ : 0 ≤ τ) :
    gapΦ (π - ψ) τ = gapΦ ψ τ := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun u ↦ (gapF (ray u τ)).im with hf
  have hrefl : ∀ a b : ℝ, a ∈ Icc 0 π → b ∈ Icc 0 π →
      (∫ x in a..b, f (π - x)) = -∫ x in a..b, f x := by
    intro a b ha hb
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact arc_im_reflect hτ (uIcc_subset_Icc ha hb hx)
  have h0π : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, hπ.le⟩
  have hππ : π ∈ Icc 0 π := ⟨hπ.le, le_rfl⟩
  have hψ : ψ ∈ Icc 0 π := ⟨hψ0, hψπ⟩
  have hψ' : π - ψ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  -- `∫₀^π f = 0`
  have hfull : (∫ x in (0 : ℝ)..π, f x) = 0 := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
    rw [sub_self, sub_zero, hrefl 0 π h0π hππ] at h1
    linarith
  -- `∫_{π−ψ}^π f = −∫₀^ψ f`
  have htail : (∫ x in (π - ψ)..π, f x) = -∫ x in (0 : ℝ)..ψ, f x := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := ψ) f π
    rw [sub_zero, hrefl 0 ψ h0π hψ] at h1
    exact h1.symm
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_arc_im hτ h0π hππ) (intervalIntegrable_arc_im hτ h0π hψ')
  simp only [gapΦ]
  change arg (gapRho τ) / π - (∫ x in (0 : ℝ)..(π - ψ), f x) =
    arg (gapRho τ) / π - ∫ x in (0 : ℝ)..ψ, f x
  have : (∫ x in (0 : ℝ)..(π - ψ), f x) = ∫ x in (0 : ℝ)..ψ, f x := by
    simp only [hf] at hsplit htail hfull ⊢
    linarith
  rw [this]

theorem gapΦ_fold {ψ τ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) (hτ : 0 < τ) :
    gapΦ (min ψ (π - ψ)) τ = gapΦ ψ τ := by
  rcases le_total ψ (π - ψ) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, gapΦ_reflect hψ0.le hψπ.le hτ.le]

/-- **Corollary `cor:wall-split`**: for `ψ₁, ψ₂ ∈ (0, π)` and the wall `τ` of the ray `ψ₁`, the
ray `ψ₂` has its wall at the same `τ` iff `ψ₁ = ψ₂` or `ψ₁ + ψ₂ = π`. -/
theorem crossing_iff {ψ₁ ψ₂ τ : ℝ} (h₁ : ψ₁ ∈ Ioo 0 π) (h₂ : ψ₂ ∈ Ioo 0 π) (hτ : 0 < τ)
    (hg₁ : gapΦ ψ₁ τ = 1) : gapΦ ψ₂ τ = 1 ↔ ψ₁ = ψ₂ ∨ ψ₁ + ψ₂ = π := by
  have hπ := Real.pi_pos
  constructor
  · intro hg₂
    set φ₁ := min ψ₁ (π - ψ₁) with hφ₁
    set φ₂ := min ψ₂ (π - ψ₂) with hφ₂
    have hf₁ : gapΦ φ₁ τ = 1 := by rw [gapΦ_fold h₁.1 h₁.2 hτ, hg₁]
    have hf₂ : gapΦ φ₂ τ = 1 := by rw [gapΦ_fold h₂.1 h₂.2 hτ, hg₂]
    have hp₁ : 0 < φ₁ := lt_min h₁.1 (by linarith [h₁.2])
    have hp₂ : 0 < φ₂ := lt_min h₂.1 (by linarith [h₂.2])
    have hq₁ : φ₁ ≤ π / 2 := by
      rcases le_total ψ₁ (π - ψ₁) with h | h
      · rw [hφ₁, min_eq_left h]; linarith
      · rw [hφ₁, min_eq_right h]; linarith
    have hq₂ : φ₂ ≤ π / 2 := by
      rcases le_total ψ₂ (π - ψ₂) with h | h
      · rw [hφ₂, min_eq_left h]; linarith
      · rw [hφ₂, min_eq_right h]; linarith
    have heq : φ₁ = φ₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt_irrefl τ (crossing_lt hp₁ h hq₂ hτ hf₁ hτ hf₂)
      · exact lt_irrefl τ (crossing_lt hp₂ h hq₁ hτ hf₂ hτ hf₁)
    rcases le_total ψ₁ (π - ψ₁) with ha | ha <;> rcases le_total ψ₂ (π - ψ₂) with hb | hb
    · left; rw [hφ₁, hφ₂, min_eq_left ha, min_eq_left hb] at heq; exact heq
    · right; rw [hφ₁, hφ₂, min_eq_left ha, min_eq_right hb] at heq; linarith
    · right; rw [hφ₁, hφ₂, min_eq_right ha, min_eq_left hb] at heq; linarith
    · left; rw [hφ₁, hφ₂, min_eq_right ha, min_eq_right hb] at heq; linarith
  · rintro (h | h)
    · rw [← h]; exact hg₁
    · have : ψ₂ = π - ψ₁ := by linarith
      rw [this, gapΦ_reflect h₁.1.le h₁.2.le hτ.le, hg₁]

/-! ### Zeros of `I₀` lie beyond the wall -/

/-- **Lemma `lem:I0-zeros`**: if `I₀(τe^{iψ}) = 0` then `ρ = 1` there, so the gap is a positive
even integer; in particular it is `≥ 2`, and the zero lies beyond the wall. -/
theorem two_le_gapΦ_of_besselI_eq_zero {ψ τ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < π) (hτ : 0 < τ)
    (h : besselI 0 (ray ψ τ) = 0) : ∃ k : ℕ, 1 ≤ k ∧ gapΦ ψ τ = 2 * k := by
  obtain ⟨hl, -, -, hpos, -⟩ := gapΦ_spec hψ0 hψπ
  have hw := ray_im_pos hψ0 hψπ hτ
  have hρ : gapRho (ray ψ τ) = 1 := by simp [gapRho, h]
  have h1 := hl τ hτ
  rw [← gapRho_eq hw, hρ, norm_one, ofReal_one, one_mul] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1.symm
  have hn' : gapΦ ψ τ = 2 * n := by
    have := congrArg im hn
    simp at this
    have hπ := Real.pi_pos
    field_simp at this
    linarith
  have hgp := hpos τ hτ
  have hn1 : (1 : ℤ) ≤ n := by
    by_contra hc; push Not at hc
    have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hc
    linarith
  refine ⟨n.toNat, by omega, ?_⟩
  rw [hn']
  have : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ n by omega); exact_mod_cast this
  rw [this]

/-! ### Elementary steps -/

/-- **`π/4 < τ₀ sin ψ < π/2`** (Prop. `prop:P1-eta`, `0 < η < 1`): if
`g = (2/π) τ s + 1/2 + G` with `−1/2 < G < 0` (`G` the paper's `ĝ`) and `g = 1`. -/
theorem crossing_mul_sin_bounds {τ s G : ℝ} (hG1 : -1 / 2 < G) (hG2 : G < 0)
    (h : 1 = 2 / π * τ * s + 1 / 2 + G) : π / 4 < τ * s ∧ τ * s < π / 2 := by
  have hπ := Real.pi_pos
  have e : 2 / π * τ * s = 2 * (τ * s) / π := by ring
  rw [e] at h
  constructor
  · by_contra hc; push Not at hc
    have : 2 * (τ * s) / π ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith
    linarith
  · by_contra hc; push Not at hc
    have : 1 ≤ 2 * (τ * s) / π := by rw [le_div_iff₀ hπ]; linarith
    linarith

/-- **The exact phase clock**: `sin(ψ + ε/2) − sin ψ = 2 sin(ε/4) cos(ψ + ε/4)`. -/
theorem sin_add_half_sub_sin (ψ ε : ℝ) :
    Real.sin (ψ + ε / 2) - Real.sin ψ = 2 * Real.sin (ε / 4) * Real.cos (ψ + ε / 4) := by
  rw [Real.sin_sub_sin]
  ring_nf

/-- `|sin a − sin b| ≤ |a − b|`. -/
theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have := Real.abs_sin_sub_sin_le a b
  exact this

/-- **The explicit range of `ε`** (Prop. `prop:eps-range`): with
`s₀ = s_min = min(sin ψ₁, sin ψ₂)`, `τ < π/(2s₀)`,
`|Δ sin| ≤ |ε|/2` and `|ΔG| ≤ |ε|/(4π s₀)`, the internal gap
`g_B = (2/π) τ Δsin + ΔG` satisfies `|g_B| < 1` once `|ε| < 4π s₀/(2π + 1)`. -/
theorem abs_gB_lt_one {ε s₀ τ Δs ΔG : ℝ} (hs₀ : 0 < s₀) (hε : |ε| < 4 * π * s₀ / (2 * π + 1))
    (hτ : 0 ≤ τ) (hτ' : τ < π / (2 * s₀)) (hΔs : |Δs| ≤ |ε| / 2)
    (hΔG : |ΔG| ≤ |ε| / (4 * π * s₀)) : |2 / π * τ * Δs + ΔG| < 1 := by
  have hπ := Real.pi_pos
  have h1 : |2 / π * τ * Δs| ≤ 2 / π * τ * (|ε| / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π * τ)]
    exact mul_le_mul_of_nonneg_left hΔs (by positivity)
  have h2 : 2 / π * τ * (|ε| / 2) ≤ 2 / π * (π / (2 * s₀)) * (|ε| / 2) := by
    gcongr
  have h3 : 2 / π * (π / (2 * s₀)) * (|ε| / 2) + |ε| / (4 * π * s₀) =
      |ε| * (2 * π + 1) / (4 * π * s₀) := by field_simp; ring
  have h4 : |ε| * (2 * π + 1) / (4 * π * s₀) < 1 := by
    rw [div_lt_one (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hε
    linarith
  calc |2 / π * τ * Δs + ΔG| ≤ |2 / π * τ * Δs| + |ΔG| := abs_add_le _ _
    _ ≤ 2 / π * (π / (2 * s₀)) * (|ε| / 2) + |ε| / (4 * π * s₀) := by linarith
    _ < 1 := by rw [h3]; exact h4

/-- **The gluing inequality between the walls** (Lemma `lem:prod-path`(3) of arXiv:2608.12191v4,
case `g_a ≥ 1 > g_b`): if `1 ≤ g_a`, `g_b < 1` and `g_a − g_b < 1`, then `{g_a} < g_b`. -/
theorem fract_lt_of_gap {ga gb : ℝ} (ha : 1 ≤ ga) (hb : gb < 1) (hab : ga - gb < 1) :
    Int.fract ga < gb := by
  have h2 : ga < 2 := by linarith
  have hfl : ⌊ga⌋ = 1 := by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]; push_cast; linarith

/-- **The crossover bracket, lower end**: if `|g_B(t) − σ a t| ≤ δ` with `|σ| = 1`, `a > 0`,
then `|g_B(t)| < 1` for `0 ≤ t < (1 − δ)/a`. -/
theorem abs_lt_one_of_lt_bracket {gB : ℝ → ℝ} {σ a δ t : ℝ} (hσ : |σ| = 1) (ha : 0 < a)
    (hR : |gB t - σ * a * t| ≤ δ) (ht : 0 ≤ t) (ht' : t < (1 - δ) / a) : |gB t| < 1 := by
  have h1 : |σ * a * t| = a * t := by
    rw [abs_mul, abs_mul, hσ, abs_of_pos ha, abs_of_nonneg ht, one_mul]
  have h2 : a * t < 1 - δ := by rwa [lt_div_iff₀ ha, mul_comm] at ht'
  calc |gB t| = |(gB t - σ * a * t) + σ * a * t| := by ring_nf
    _ ≤ |gB t - σ * a * t| + |σ * a * t| := abs_add_le _ _
    _ < 1 := by rw [h1]; linarith

/-- **The crossover bracket, upper end**: if `|σ| = 1`, `a > 0`, `δ ≥ 0` and `|g_B(t) − σat| ≤ δ`
at `t = (1 + δ)/a`, then `|g_B((1 + δ)/a)| ≥ 1`. -/
theorem one_le_abs_at_bracket {gB : ℝ → ℝ} {σ a δ : ℝ} (hσ : |σ| = 1) (ha : 0 < a)
    (hδ : 0 ≤ δ) (hR : |gB ((1 + δ) / a) - σ * a * ((1 + δ) / a)| ≤ δ) :
    1 ≤ |gB ((1 + δ) / a)| := by
  set t := (1 + δ) / a
  have h1 : |σ * a * t| = 1 + δ := by
    rw [abs_mul, abs_mul, hσ, abs_of_pos ha, abs_of_nonneg (by positivity : 0 ≤ t), one_mul]
    simp only [t]; field_simp
  have := abs_sub_abs_le_abs_sub (σ * a * t) (gB t)
  rw [abs_sub_comm] at this
  linarith

/-- **The crossover time exists in the bracket**: if `g_B` is continuous on `[0, ∞)` and
`|g_B(t) − σ a t| ≤ δ < 1` for all `t ≥ 0`, there is a first time `t₁` with `|g_B(t₁)| = 1`,
and `(1 − δ)/a ≤ t₁ ≤ (1 + δ)/a`. -/
theorem exists_first_crossing {gB : ℝ → ℝ} {σ a δ : ℝ} (hσ : |σ| = 1) (ha : 0 < a)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hc : ContinuousOn gB (Ici 0))
    (hR : ∀ t, 0 ≤ t → |gB t - σ * a * t| ≤ δ) :
    ∃ t₁, (1 - δ) / a ≤ t₁ ∧ t₁ ≤ (1 + δ) / a ∧ |gB t₁| = 1 ∧
      ∀ t, 0 ≤ t → t < t₁ → |gB t| < 1 := by
  set T := (1 + δ) / a with hT
  have hT0 : 0 ≤ T := by positivity
  set S : Set ℝ := Icc 0 T ∩ {t | 1 ≤ |gB t|} with hS
  have hTS : T ∈ S := ⟨⟨hT0, le_rfl⟩, one_le_abs_at_bracket hσ ha hδ (hR T hT0)⟩
  have hcl : IsClosed S := by
    have hc' : ContinuousOn (fun t ↦ |gB t|) (Icc 0 T) :=
      (hc.mono Icc_subset_Ici_self).abs
    exact hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hne : S.Nonempty := ⟨T, hTS⟩
  set t₁ := sInf S with ht₁
  have hmem : t₁ ∈ S := hcl.csInf_mem hne hbdd
  have hbelow : ∀ t, 0 ≤ t → t < t₁ → |gB t| < 1 := by
    intro t ht htt
    by_contra h; push Not at h
    have : t ∈ S := ⟨⟨ht, (htt.trans_le (csInf_le hbdd hTS)).le⟩, h⟩
    exact absurd (csInf_le hbdd this) (not_le.2 htt)
  have hlow : (1 - δ) / a ≤ t₁ := by
    by_contra h; push Not at h
    have := abs_lt_one_of_lt_bracket hσ ha (hR t₁ hmem.1.1) hmem.1.1 h
    exact absurd hmem.2 (not_le.2 this)
  have hδ' : 0 < 1 - δ := by linarith
  have hpos : 0 < t₁ := lt_of_lt_of_le (div_pos hδ' ha) hlow
  refine ⟨t₁, hlow, hmem.1.2, le_antisymm ?_ hmem.2, hbelow⟩
  -- `|g_B(t₁)| ≤ 1` by continuity from the left
  have hcw : ContinuousWithinAt (fun t ↦ |gB t|) (Ico 0 t₁) t₁ :=
    ((hc t₁ hmem.1.1).mono Ico_subset_Ici_self |>.abs)
  have hcl' : t₁ ∈ closure (Ico 0 t₁) := by
    rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl' hcw continuousWithinAt_const
    (fun t ht ↦ (hbelow t ht.1 ht.2).le)

end K3Atoms.GapAngle
