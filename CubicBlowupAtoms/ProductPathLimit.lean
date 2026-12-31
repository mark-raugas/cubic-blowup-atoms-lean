/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The limit of the product path on `ℙ¹ × ℙ¹`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Proposition
`prop:prod-qc`: the exact parts of the proof that the lifted path `σ_t` of the quantum central
charge of `ℙ¹ × ℙ¹` (arXiv:2608.12191v4, Lemma `lem:prod-path`) is quasi-convergent and converges in
the augmented stability space, and of the identification of its limit.

## Main results

* `tendsto_div_t`, `tendsto_div_one_add_norm`, `tendsto_ratio`: a function
  `f t = a t + b + o(1)` has `f t / t → a`, `f / (1 + ‖f‖) → a / ‖a‖` if `a ≠ 0`, and the
  quotient of two such functions tends to `a / c` if `c ≠ 0`. These are the limits in
  [HLJR, Def. 2.8(ii)] and [RobAug, Def. 5.19(1)].
* `exp_sub_exp`: `e^{iψ₁} − e^{iψ₂} = 2i sin(ε/4) e^{i(ψ + ε/4)}` for `ψ₁ = ψ + ε/2`,
  `ψ₂ = ψ` (eq. `eq:a32`), with `im_exp_sub_exp`, `re_exp_sub_exp`, and
  `exp_sub_exp_hidden`: on the ray `ψ + ε/4 = π/2` the difference is the real number
  `−2 sin(ε/4)`.
* `nodes`, `nodes_upper`: the four nodes `n_i = −u(E_i) e^{−iθ}`; in the order
  `(𝒪, 𝒪(0,1), 𝒪(1,0), 𝒪(1,1))` when `sin ψ₂ < sin ψ₁`, every forward difference lies in the
  open upper half-plane.
* `HLJRGluing`, `RobAugConvergence`: hypothesis structures for the cited inputs
  [HLJR, Thm. 3.15] and [RobAug, Prop. 5.21(2)]. `RobAugConvergence` records the form of the
  cited input and is not used by the theorems below.
* `hyp_of_linear`, `qc_of_nodes`: linear asymptotics with forward differences in the upper
  half-plane give the hypothesis of [HLJR, Thm. 3.15] (case (b) of `prop:prod-qc`).
* `ratio_limit`: the quotient limits in the hypothesis of [RobAug, Def. 5.19(1)].
* `not_upper_of_real`: on the exceptional ray the hypothesis fails in either order, as the
  normalised difference of the middle pair tends to a real point.

## Implementation notes

The categorical statements (the stability of the line bundles, the Harder–Narasimhan
filtrations, the gluing) are not formalized. The cited theorems enter as hypothesis
structures, whose conclusions are opaque propositions.

## References

* [HLJR] Halpern-Leistner, Jiang, Robotis, *Quasi-convergence of stability conditions*,
  arXiv:2401.00600.
* [RobAug] Halpern-Leistner, Robotis, *The space of augmented stability conditions*,
  arXiv:2501.00710.
-/

@[expose] public section

open Filter Topology Complex

namespace K3Atoms.ProductPathLimit

/-! ### Linear asymptotics -/

theorem tendsto_ofReal_inv_atTop :
    Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [Function.comp_def] using h

/-- If `f t − (a t + b) → 0` then `f t / t → a`. -/
theorem tendsto_div_t {f : ℝ → ℂ} {a b : ℂ}
    (hf : Tendsto (fun t => f t - (a * t + b)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => f t / (t : ℂ)) atTop (𝓝 a) := by
  have heq : ∀ᶠ t : ℝ in atTop,
      a + (b + (f t - (a * t + b))) * ((t : ℂ))⁻¹ = f t / (t : ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  refine Tendsto.congr' heq ?_
  have h := (tendsto_const_nhds (x := b)).add hf
  simp only [add_zero] at h
  have h2 := h.mul tendsto_ofReal_inv_atTop
  simp only [mul_zero] at h2
  simpa using (tendsto_const_nhds (x := a)).add h2

/-- If `f t = a t + b + o(1)` with `a ≠ 0`, then `f t / (1 + ‖f t‖) → a / ‖a‖`. -/
theorem tendsto_div_one_add_norm {f : ℝ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hf : Tendsto (fun t => f t - (a * t + b)) atTop (𝓝 0)) :
    Tendsto (fun t => f t / (1 + ‖f t‖)) atTop (𝓝 (a / ‖a‖)) := by
  have h1 := tendsto_div_t hf
  have h2 : Tendsto (fun t : ℝ => t⁻¹ + ‖f t / (t : ℂ)‖) atTop (𝓝 (0 + ‖a‖)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).add h1.norm
  rw [zero_add] at h2
  have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
  have hna : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have h4 := h1.div h3 hna
  refine Tendsto.congr' ?_ h4
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn : ‖f t / (t : ℂ)‖ = ‖f t‖ / t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  simp only [Pi.div_apply, Function.comp_apply, hn]
  have hpos : (1 + ‖f t‖ : ℝ) ≠ 0 := by positivity
  have hpos' : ((1 + ‖f t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
  push_cast
  field_simp

/-- The quotient of `a t + b + o(1)` by `c t + d + o(1)` tends to `a / c` if `c ≠ 0`. -/
theorem tendsto_ratio {f g : ℝ → ℂ} {a b c d : ℂ} (hc : c ≠ 0)
    (hf : Tendsto (fun t => f t - (a * t + b)) atTop (𝓝 0))
    (hg : Tendsto (fun t => g t - (c * t + d)) atTop (𝓝 0)) :
    Tendsto (fun t => f t / g t) atTop (𝓝 (a / c)) := by
  have h := (tendsto_div_t hf).div (tendsto_div_t hg) hc
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  by_cases hg0 : g t = 0
  · simp [hg0]
  · simp only [Pi.div_apply]
    field_simp

/-! ### The splitting of the middle pair -/

/-- `e^{i(ψ + ε/2)} − e^{iψ} = 2i sin(ε/4) e^{i(ψ + ε/4)}` (eq. `eq:a32`). -/
theorem exp_sub_exp (ψ ε : ℝ) :
    exp (((ψ + ε / 2 : ℝ) : ℂ) * I) - exp ((ψ : ℂ) * I) =
      2 * I * (Real.sin (ε / 4) : ℂ) * exp (((ψ + ε / 4 : ℝ) : ℂ) * I) := by
  have e1 : exp (((ψ + ε / 2 : ℝ) : ℂ) * I) =
      exp (((ψ + ε / 4 : ℝ) : ℂ) * I) * exp (((ε / 4 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : exp ((ψ : ℂ) * I) =
      exp (((ψ + ε / 4 : ℝ) : ℂ) * I) * exp (-(((ε / 4 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2, Complex.ofReal_sin, Complex.sin]
  have hI : I * I = -1 := Complex.I_mul_I
  have : exp (-((ε / 4 : ℝ) : ℂ) * I) = exp (-(((ε / 4 : ℝ) : ℂ) * I)) := by ring_nf
  rw [this]
  linear_combination (exp (((ψ + ε / 4 : ℝ) : ℂ) * I) *
    (exp (((ε / 4 : ℝ) : ℂ) * I) - exp (-(((ε / 4 : ℝ) : ℂ) * I)))) * hI

theorem im_exp_sub_exp (ψ ε : ℝ) :
    (exp (((ψ + ε / 2 : ℝ) : ℂ) * I) - exp ((ψ : ℂ) * I)).im =
      2 * Real.sin (ε / 4) * Real.cos (ψ + ε / 4) := by
  rw [exp_sub_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  generalize Real.sin (ε / 4) = s
  simp [Complex.mul_re, Complex.mul_im]

theorem re_exp_sub_exp (ψ ε : ℝ) :
    (exp (((ψ + ε / 2 : ℝ) : ℂ) * I) - exp ((ψ : ℂ) * I)).re =
      -(2 * Real.sin (ε / 4) * Real.sin (ψ + ε / 4)) := by
  rw [exp_sub_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  generalize Real.sin (ε / 4) = s
  simp [Complex.mul_re, Complex.mul_im]

/-- On the ray `ψ + ε/4 = π/2` the difference is the real number `−2 sin(ε/4)`. -/
theorem exp_sub_exp_hidden (ψ ε : ℝ) (h : ψ + ε / 4 = Real.pi / 2) :
    exp (((ψ + ε / 2 : ℝ) : ℂ) * I) - exp ((ψ : ℂ) * I) =
      ((-2 * Real.sin (ε / 4) : ℝ) : ℂ) := by
  rw [exp_sub_exp, h]
  have : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [Complex.exp_mul_I]
    simp
  rw [this]
  generalize Real.sin (ε / 4) = s
  push_cast
  linear_combination (2 * (s : ℂ)) * Complex.I_mul_I

/-! ### The nodes -/

/-- The nodes `n_i = −u(E_i) e^{−iθ}` of `𝒪, 𝒪(0,1), 𝒪(1,0), 𝒪(1,1)` (in this order), with
`e_j = e^{iψ_j}`: `u = 2m(s₁ e^{iε/2} + s₂)` gives `−2m(e₁ + e₂)`, `−2m(e₁ − e₂)`,
`2m(e₁ − e₂)`, `2m(e₁ + e₂)`. -/
noncomputable def nodes (m ψ₁ ψ₂ : ℝ) : Fin 4 → ℂ :=
  let e₁ := exp ((ψ₁ : ℂ) * I)
  let e₂ := exp ((ψ₂ : ℂ) * I)
  ![-2 * m * (e₁ + e₂), -2 * m * (e₁ - e₂), 2 * m * (e₁ - e₂), 2 * m * (e₁ + e₂)]

theorem im_exp_pos {ψ : ℝ} (h0 : 0 < ψ) (hπ : ψ < Real.pi) :
    0 < (exp ((ψ : ℂ) * I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h0 hπ

/-- In the order `(𝒪, 𝒪(0,1), 𝒪(1,0), 𝒪(1,1))`, if `sin ψ₂ < sin ψ₁` then every forward
difference of nodes lies in the open upper half-plane: the hypothesis of [HLJR, Thm. 3.15]
in case (b) of `prop:prod-qc`. -/
theorem nodes_upper {m ψ₁ ψ₂ : ℝ} (hm : 0 < m) (h1 : 0 < ψ₁) (h1' : ψ₁ < Real.pi)
    (h2 : 0 < ψ₂) (h2' : ψ₂ < Real.pi) (hs : Real.sin ψ₂ < Real.sin ψ₁) :
    ∀ i j : Fin 4, i < j → 0 < (nodes m ψ₁ ψ₂ j - nodes m ψ₁ ψ₂ i).im := by
  have p1 := im_exp_pos h1 h1'
  have p2 := im_exp_pos h2 h2'
  have s1 : (exp ((ψ₁ : ℂ) * I)).im = Real.sin ψ₁ := Complex.exp_ofReal_mul_I_im _
  have s2 : (exp ((ψ₂ : ℂ) * I)).im = Real.sin ψ₂ := Complex.exp_ofReal_mul_I_im _
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [nodes, Complex.mul_im, s1, s2] <;> nlinarith

/-! ### Cited inputs -/

/-- Hypothesis structure standing for [HLJR, Thm. 3.15]: for continuous node paths
`z : Fin n → ℝ → ℂ` whose normalised forward differences converge to points `e^{iθ}` with
`θ ∈ (0, π)`, the glued path is numerical and quasi-convergent, which is the proposition
`QC`. -/
structure HLJRGluing (n : ℕ) (z : Fin n → ℝ → ℂ) (QC : Prop) : Prop where
  glue : (∀ i j : Fin n, i < j → ∃ θ ∈ Set.Ioo 0 Real.pi,
    Tendsto (fun t => (z j t - z i t) / (1 + ‖z j t - z i t‖)) atTop
      (𝓝 (exp ((θ : ℂ) * I)))) → QC

/-- Hypothesis structure standing for [RobAug, Prop. 5.21(2)]: a numerical quasi-convergent
path with the support property that is strongly quasi-convergent converges in the augmented
stability space. -/
structure RobAugConvergence (QC Num Supp Strong Conv : Prop) : Prop where
  converge : QC → Num → Supp → Strong → Conv

/-- A nonzero complex number with positive imaginary part is `‖a‖ e^{iθ}`, `θ ∈ (0, π)`. -/
theorem div_norm_eq_exp {a : ℂ} (ha : 0 < a.im) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, a / ‖a‖ = exp ((θ : ℂ) * I) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  refine ⟨a.arg, ⟨?_, ?_⟩, ?_⟩
  · rcases (Complex.arg_nonneg_iff.mpr ha.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.mp h.symm).2 ha.ne'
  · rcases (Complex.arg_le_pi a).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_pi_iff.mp h).2 ha.ne'
  · have hn : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha0
    rw [div_eq_iff hn, mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I a).symm

/-- Linear asymptotics `z j − z i = a_{ij} t + b_{ij} + o(1)` with `Im a_{ij} > 0` for `i < j`
give the hypothesis of [HLJR, Thm. 3.15]. -/
theorem hyp_of_linear {n : ℕ} {z : Fin n → ℝ → ℂ} {a b : Fin n → Fin n → ℂ}
    (hz : ∀ i j, Tendsto (fun t => z j t - z i t - (a i j * t + b i j)) atTop (𝓝 0))
    (ha : ∀ i j : Fin n, i < j → 0 < (a i j).im) :
    ∀ i j : Fin n, i < j → ∃ θ ∈ Set.Ioo 0 Real.pi,
      Tendsto (fun t => (z j t - z i t) / (1 + ‖z j t - z i t‖)) atTop
        (𝓝 (exp ((θ : ℂ) * I))) := by
  intro i j hij
  obtain ⟨θ, hθ, he⟩ := div_norm_eq_exp (ha i j hij)
  have ha0 : a i j ≠ 0 := by intro h; have := ha i j hij; simp [h] at this
  exact ⟨θ, hθ, he ▸ tendsto_div_one_add_norm ha0 (hz i j)⟩

/-- Case (b) of `prop:prod-qc`, abstractly: node paths with the asymptotics of part (1),
in the order `(𝒪, 𝒪(0,1), 𝒪(1,0), 𝒪(1,1))` when `sin ψ₂ < sin ψ₁`, satisfy the hypothesis
of [HLJR, Thm. 3.15], so the cited theorem gives quasi-convergence. -/
theorem qc_of_nodes {m ψ₁ ψ₂ : ℝ} (hm : 0 < m) (h1 : 0 < ψ₁) (h1' : ψ₁ < Real.pi)
    (h2 : 0 < ψ₂) (h2' : ψ₂ < Real.pi) (hs : Real.sin ψ₂ < Real.sin ψ₁)
    {z : Fin 4 → ℝ → ℂ} {b : Fin 4 → Fin 4 → ℂ}
    (hz : ∀ i j, Tendsto (fun t => z j t - z i t -
      ((nodes m ψ₁ ψ₂ j - nodes m ψ₁ ψ₂ i) * t + b i j)) atTop (𝓝 0))
    {QC : Prop} (H : HLJRGluing 4 z QC) : QC :=
  H.glue (hyp_of_linear (a := fun i j => nodes m ψ₁ ψ₂ j - nodes m ψ₁ ψ₂ i) hz
    (nodes_upper hm h1 h1' h2 h2' hs))

/-- On the exceptional ray the normalised difference of the middle pair tends to a real
point, so it is not `e^{iθ}` with `θ ∈ (0, π)`, in either order: the hypothesis of
[HLJR, Thm. 3.15] fails, and `prop:prod-qc` verifies [HLJR, Def. 2.8] directly there. -/
theorem not_upper_of_real {a : ℂ} (ha : a.im = 0) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    a / ‖a‖ ≠ exp ((θ : ℂ) * I) ∧ -a / ‖-a‖ ≠ exp ((θ : ℂ) * I) := by
  have hs : 0 < (exp ((θ : ℂ) * I)).im := im_exp_pos hθ.1 hθ.2
  constructor <;> intro h <;> rw [← h] at hs <;>
    simp [Complex.div_ofReal_im, ha] at hs

/-- The ratio limits in the hypothesis of [RobAug, Def. 5.19(1)]: with linear asymptotics,
every quotient of differences tends to the quotient of the node differences, a finite
nonzero number when both are nonzero. That the limit then has a single level is
[RobAug, Lemma 5.20], which is not formalized here. -/
theorem ratio_limit {z : ℝ → ℂ} {w : ℝ → ℂ} {a b c d : ℂ} (hc : c ≠ 0)
    (hz : Tendsto (fun t => z t - (a * t + b)) atTop (𝓝 0))
    (hw : Tendsto (fun t => w t - (c * t + d)) atTop (𝓝 0)) :
    Tendsto (fun t => z t / w t) atTop (𝓝 (a / c)) :=
  tendsto_ratio hc hz hw

end K3Atoms.ProductPathLimit
