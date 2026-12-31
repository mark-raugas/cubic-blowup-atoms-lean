/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.KuzA2Lattice
public import CubicBlowupAtoms.BlowupPointSpectrum

/-!
# The point blow-up of a cubic fourfold: the angle `β_s` and the slope ties

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `X̃ = Bl_p X → X` of a cubic fourfold: the elementary trigonometry of the set-up
of §`subsec:blp-setup`: the slope ties of Lemma `lem:blp-ties` and the windows `Θ^A`, `Θ^B`.

The nonzero eigenvalues of `c₁⋆` are `ξ_k = uζ^k` and `η_k = −rζ^k` (`u = u₊`, `r = r_S`,
`ζ = e^{2πi/3}`, `ρ = u/r`), and `β = arg(r + uζ) = arg(ξ₁ − η₀)`. With the phase slope
`c_w(θ) = −Im(w e^{−iθ})/π` of `K3Atoms.NaturalSOD.slope`, each tie between two slopes is the
sign of `±‖r + uζ‖ sin(φ − θ)` for an explicit angle `φ ∈ {β, π/3 − β, β − π/3, 2π/3 − β}`.

## Main definitions

* `xi u k = uζ^k`, `eta r k = −rζ^k`, `beta u r = arg(r + uζ)`.

## Main results

* `norm_mul_cos_beta`, `norm_mul_sin_beta`, `beta_pos`, `beta_lt`: `β ∈ (0, 2π/3)`;
* `tan_beta`, `beta_eq_arctan` (`tan β = √3ρ/(2 − ρ)`), `beta_lt_pi_div_six_iff`,
  `beta_lt_pi_div_three_iff`, `beta_eq_pi_div_three_iff`, `pi_div_two_lt_beta_iff`
  (`β < π/6, = π/3, > π/2` according as `ρ < 1/2, = 1, > 2`);
* `ties` (`lem:blp-ties`(a)): for `0 < θ < π/6`, `c_{η₂} < c_{ξ₁} ⟺ θ < π/3 − β`,
  `c_{ξ₁} < c_{η₀} ⟺ θ < β`, `c_{ξ₂} < c_{η₁} ⟺ θ > β − π/3`,
  `c_{ξ₀} < c_{η₁} ⟺ θ < 2π/3 − β`; `slopes_always`:
  `c_{η₂} < c_{η₀} < 0 < c_{ξ₀} < c_{ξ₂}`, `c_{ξ₁} < 0 < c_{η₁}`;
* `rot_eta2_xi1`, `rot_eta1_xi2`, `rot_eta2_xi0`, `arg_eta2_sub_xi0` (`arg(η₂ − ξ₀) =
  β + π/3`);
* `tan_add_ab`, `arctan_add_ab`, `tan_add_cd`, `arctan_add_cd` (`θ₁ + θ₃ = π/3`,
  `θ₂ + θ₄ = π/3`);
* `slope_cmp_i`, `slope_cmp_ii`, `slope_cmp_iii` (the comparisons in `tan` form);
* windows (`subsec:blp-setup`): `windowA_iff` (`Θ^A ≠ ∅ ⟺ s < 1/36`), `windowB_iff`
  (`Θ^B ≠ ∅ ⟺ s > 1/36`), `window_nonempty` (`min(β, 2π/3 − β, π/6) > 0`).

## Implementation notes

The numerical window bounds of `sec:suppA-windows` (e.g. `Θ^A_{1/200} ⊃ (0°, 28.5°)`) and the
asymptotics `β_s ∼ (3√3/2)s^{1/3}` are not formalized; nor are the rays where two real parts
`Re(ue^{−iθ})` coincide, which belong to `Θ_s`.

## References

* arXiv:2608.12191v4, Proposition `prop:natural-sod` (the slopes `c_u`), Conjecture
  `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupPoint

open Complex Real

local notation "ζ₃" => NaturalSOD.zeta3

/-- `ξ_k = uζ^k`. -/
noncomputable def xi (u : ℝ) (k : ℕ) : ℂ := u * ζ₃ ^ k
/-- `η_k = −rζ^k`. -/
noncomputable def eta (r : ℝ) (k : ℕ) : ℂ := -r * ζ₃ ^ k
/-- `β = arg(r + uζ) = arg(ξ₁ − η₀)`. -/
noncomputable def beta (u r : ℝ) : ℝ := arg (r + u * ζ₃)

theorem xi_sub_eta (u r : ℝ) : xi u 1 - eta r 0 = r + u * ζ₃ := by
  simp [xi, eta]; ring

/-! ### `β` -/

theorem w_re (u r : ℝ) : ((r : ℂ) + u * ζ₃).re = r - u / 2 := by
  rw [KuzA2Lattice.zeta3_eq]; simp; ring
theorem w_im (u r : ℝ) : ((r : ℂ) + u * ζ₃).im = √3 / 2 * u := by
  rw [KuzA2Lattice.zeta3_eq]; simp; ring

theorem w_ne {u r : ℝ} (hu : 0 < u) : (r : ℂ) + u * ζ₃ ≠ 0 := by
  intro h
  have h0 := congrArg Complex.im h
  rw [w_im, Complex.zero_im] at h0
  have : 0 < √3 / 2 * u := by positivity
  linarith

theorem w_norm_sq (u r : ℝ) : ‖(r : ℂ) + u * ζ₃‖ ^ 2 = r ^ 2 - r * u + u ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, w_re, w_im]
  have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (u ^ 2 / 4) * this

/-- **`‖r + uζ‖ cos β = r − u/2`, `‖r + uζ‖ sin β = (√3/2)u`.** -/
theorem norm_mul_cos_beta {u r : ℝ} (hu : 0 < u) :
    ‖(r : ℂ) + u * ζ₃‖ * Real.cos (beta u r) = r - u / 2 := by
  rw [beta, Complex.cos_arg (w_ne hu), w_re, mul_div_cancel₀]
  exact (norm_pos_iff.mpr (w_ne hu)).ne'

theorem norm_mul_sin_beta {u r : ℝ} (hu : 0 < u) :
    ‖(r : ℂ) + u * ζ₃‖ * Real.sin (beta u r) = √3 / 2 * u := by
  rw [beta, Complex.sin_arg, w_im, mul_div_cancel₀]
  exact (norm_pos_iff.mpr (w_ne hu)).ne'

theorem norm_pos' {u r : ℝ} (hu : 0 < u) : 0 < ‖(r : ℂ) + u * ζ₃‖ :=
  norm_pos_iff.mpr (w_ne hu)

/-- `0 < sin x ⟺ 0 < x` on `(−π, π)`. -/
theorem sin_pos_iff_of_mem {x : ℝ} (h1 : -π < x) (h2 : x < π) : 0 < Real.sin x ↔ 0 < x := by
  constructor
  · intro h
    by_contra! hx
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hx h1.le]
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi h h2

/-- **`β ∈ (0, 2π/3)`.** -/
theorem beta_pos {u r : ℝ} (hu : 0 < u) : 0 < beta u r := by
  have hs := norm_mul_sin_beta (r := r) hu
  have hN := norm_pos' (r := r) hu
  have h3 : 0 < √3 := by positivity
  have : 0 < Real.sin (beta u r) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le h]
  exact (sin_pos_iff_of_mem (neg_pi_lt_arg _) (lt_of_le_of_ne (arg_le_pi _) (by
    intro he; rw [beta, he] at this; simp at this))).mp this

theorem beta_lt {u r : ℝ} (hu : 0 < u) (hr : 0 < r) : beta u r < 2 * π / 3 := by
  have hc := norm_mul_cos_beta (r := r) hu
  have hN := norm_pos' (r := r) hu
  have hN2 := w_norm_sq u r
  have hcos : -(1 / 2) < Real.cos (beta u r) := by
    -- `‖w‖ > u − 2r`
    have : u - 2 * r < ‖(r : ℂ) + u * ζ₃‖ := by
      by_contra! h
      have h0 : 0 ≤ u - 2 * r := le_trans hN.le h
      nlinarith
    by_contra! h
    nlinarith
  by_contra! h
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (arg_le_pi _) h
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
  rw [beta] at hcos
  linarith

/-- **`tan β = √3ρ/(2 − ρ)`** (`ρ = u/r ≠ 2`), and `β = arctan(√3ρ/(2 − ρ))` for `ρ < 2`. -/
theorem tan_beta {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (h2 : u ≠ 2 * r) :
    Real.tan (beta u r) = √3 * (u / r) / (2 - u / r) := by
  have hc := norm_mul_cos_beta (r := r) hu
  have hs := norm_mul_sin_beta (r := r) hu
  have hN := norm_pos' (r := r) hu
  have hcos : Real.cos (beta u r) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc; exact h2 (by linarith)
  have h2' : 2 * r - u ≠ 0 := by intro h; exact h2 (by linarith)
  have h2'' : r - u / 2 ≠ 0 := by intro h; exact h2 (by linarith)
  have hs' : Real.sin (beta u r) = √3 / 2 * u / ‖(r : ℂ) + u * ζ₃‖ := by
    rw [eq_div_iff hN.ne']; linarith
  have hc' : Real.cos (beta u r) = (r - u / 2) / ‖(r : ℂ) + u * ζ₃‖ := by
    rw [eq_div_iff hN.ne']; linarith
  have hr' : r ≠ 0 := hr.ne'
  rw [Real.tan_eq_sin_div_cos, hs', hc', div_div_div_cancel_right₀ hN.ne']
  field_simp

theorem beta_eq_arctan {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (h2 : u < 2 * r) :
    beta u r = Real.arctan (√3 * (u / r) / (2 - u / r)) := by
  rw [← tan_beta hu hr h2.ne]
  have hc := norm_mul_cos_beta (r := r) hu
  have hN := norm_pos' (r := r) hu
  have hcos : 0 < Real.cos (beta u r) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hN.le h]
  have hb := beta_pos (r := r) hu
  have : beta u r < π / 2 := by
    by_contra! h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [beta_lt hu hr, Real.pi_pos])
    linarith
  rw [Real.arctan_tan (by linarith) this]

/-- The angle `φ − β` for `φ = π/3`, `2π/3`: `‖w‖ sin(π/3 − β) = (√3/2)(r − u)`,
`‖w‖ cos(π/3 − β) = (r + u)/2`, `‖w‖ sin(2π/3 − β) = (√3/2) r`, `‖w‖ cos(2π/3 − β) = u − r/2`. -/
theorem norm_sin_cos_shift {u r : ℝ} (hu : 0 < u) :
    ‖(r : ℂ) + u * ζ₃‖ * Real.sin (π / 3 - beta u r) = √3 / 2 * (r - u) ∧
    ‖(r : ℂ) + u * ζ₃‖ * Real.cos (π / 3 - beta u r) = (r + u) / 2 ∧
    ‖(r : ℂ) + u * ζ₃‖ * Real.sin (2 * π / 3 - beta u r) = √3 / 2 * r ∧
    ‖(r : ℂ) + u * ζ₃‖ * Real.cos (2 * π / 3 - beta u r) = u - r / 2 := by
  have hc := norm_mul_cos_beta (r := r) hu
  have hs := norm_mul_sin_beta (r := r) hu
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s23 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have c23 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [Real.sin_sub, Real.cos_sub, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three,
    Real.cos_pi_div_three, s23, c23]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination √3 / 2 * hc - 1 / 2 * hs
  · linear_combination 1 / 2 * hc + √3 / 2 * hs + u / 4 * h3
  · linear_combination √3 / 2 * hc + 1 / 2 * hs
  · linear_combination -(1 / 2) * hc + √3 / 2 * hs + u / 4 * h3

/-- **`β < π/6 ⟺ ρ < 1/2`, `β < π/3 ⟺ ρ < 1`, `β = π/3 ⟺ ρ = 1`, `β > π/2 ⟺ ρ > 2`.** -/
theorem beta_lt_pi_div_three_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    beta u r < π / 3 ↔ u < r := by
  have hN := norm_pos' (r := r) hu
  have h := (norm_sin_cos_shift (r := r) hu).1
  have h3 : 0 < √3 := by positivity
  have hb0 := beta_pos (r := r) hu
  have hb1 := beta_lt hu hr
  rw [← sub_pos, ← sin_pos_iff_of_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    ← mul_pos_iff_of_pos_left hN, h]
  constructor
  · intro hp; nlinarith
  · intro hp; have : 0 < r - u := by linarith
    positivity

theorem beta_eq_pi_div_three_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    beta u r = π / 3 ↔ u = r := by
  have hN := norm_pos' (r := r) hu
  have h := (norm_sin_cos_shift (r := r) hu).1
  have h3 : 0 < √3 := by positivity
  constructor
  · intro hb
    rw [hb, sub_self, Real.sin_zero, mul_zero] at h
    have : r - u = 0 := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · linarith
      · exact h'
    linarith
  · intro hur
    have hl := (beta_lt_pi_div_three_iff hu hr).not
    have hl' := beta_lt_pi_div_three_iff (u := r) (r := u) hr hu
    subst hur
    have h1 : ¬ beta u u < π / 3 := fun h ↦ lt_irrefl u ((beta_lt_pi_div_three_iff hu hu).mp h)
    -- `sin(π/3 − β) = 0` with `π/3 − β ∈ (−π/3, π/3)`
    rw [sub_self, mul_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h hN.ne'
    · have hb0 := beta_pos (r := u) hu
      have hb1 := beta_lt hu hu
      have := Real.sin_eq_zero_iff_of_lt_of_lt (x := π / 3 - beta u u)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith [this.mp h]

theorem beta_lt_pi_div_six_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    beta u r < π / 6 ↔ 2 * u < r := by
  have hN := norm_pos' (r := r) hu
  have hc := norm_mul_cos_beta (r := r) hu
  have hs := norm_mul_sin_beta (r := r) hu
  have hb0 := beta_pos (r := r) hu
  have hb1 := beta_lt hu hr
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ‖(r : ℂ) + u * ζ₃‖ * Real.sin (π / 6 - beta u r) = (r - 2 * u) / 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
    linear_combination 1 / 2 * hc - √3 / 2 * hs - u / 4 * h3
  rw [← sub_pos, ← sin_pos_iff_of_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    ← mul_pos_iff_of_pos_left hN, key]
  constructor <;> intro h <;> linarith

theorem pi_div_two_lt_beta_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    π / 2 < beta u r ↔ 2 * r < u := by
  have hN := norm_pos' (r := r) hu
  have hc := norm_mul_cos_beta (r := r) hu
  have hb0 := beta_pos (r := r) hu
  have hb1 := beta_lt hu hr
  have key : 0 < -Real.cos (beta u r) ↔ π / 2 < beta u r := by
    rw [← Real.sin_sub_pi_div_two, sin_pos_iff_of_mem (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), sub_pos]
  rw [← key, ← mul_pos_iff_of_pos_left hN, mul_neg, hc]
  constructor <;> intro h <;> linarith

/-! ### The slopes -/

/-- `π c_w = Re(w) sin θ − Im(w) cos θ`. -/
theorem pi_mul_slope (θ : ℝ) (w : ℂ) :
    π * NaturalSOD.slope θ w = w.re * Real.sin θ - w.im * Real.cos θ := by
  rw [NaturalSOD.slope, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

theorem xi_eq (u : ℝ) : xi u 0 = ⟨u, 0⟩ ∧ xi u 1 = ⟨-(u / 2), √3 / 2 * u⟩ ∧
    xi u 2 = ⟨-(u / 2), -(√3 / 2 * u)⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [xi]
  · rw [xi, pow_one, KuzA2Lattice.zeta3_eq]; apply Complex.ext <;> simp <;> ring
  · rw [xi, KuzA2Lattice.zeta3_sq_eq]; apply Complex.ext <;> simp <;> ring

theorem eta_eq (r : ℝ) : eta r 0 = ⟨-r, 0⟩ ∧ eta r 1 = ⟨r / 2, -(√3 / 2 * r)⟩ ∧
    eta r 2 = ⟨r / 2, √3 / 2 * r⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [eta]
  · rw [eta, pow_one, KuzA2Lattice.zeta3_eq]; apply Complex.ext <;> simp <;> ring
  · rw [eta, KuzA2Lattice.zeta3_sq_eq]; apply Complex.ext <;> simp <;> ring

/-- `c_w < c_{w'} ⟺ π c_w < π c_{w'}`. -/
theorem slope_lt_iff (θ : ℝ) (w w' : ℂ) :
    NaturalSOD.slope θ w < NaturalSOD.slope θ w' ↔
      w.re * Real.sin θ - w.im * Real.cos θ < w'.re * Real.sin θ - w'.im * Real.cos θ := by
  rw [← pi_mul_slope, ← pi_mul_slope]
  exact (mul_lt_mul_iff_of_pos_left Real.pi_pos).symm

/-- **The slope ties (`lem:blp-ties`(a))**: for `0 < θ < π/6`,
`c_{η₂} < c_{ξ₁} ⟺ θ < π/3 − β`, `c_{ξ₁} < c_{η₀} ⟺ θ < β`,
`c_{ξ₂} < c_{η₁} ⟺ θ > β − π/3`, `c_{ξ₀} < c_{η₁} ⟺ θ < 2π/3 − β`. -/
theorem ties {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 6) :
    (NaturalSOD.slope θ (eta r 2) < NaturalSOD.slope θ (xi u 1) ↔ θ < π / 3 - beta u r) ∧
    (NaturalSOD.slope θ (xi u 1) < NaturalSOD.slope θ (eta r 0) ↔ θ < beta u r) ∧
    (NaturalSOD.slope θ (xi u 2) < NaturalSOD.slope θ (eta r 1) ↔ beta u r - π / 3 < θ) ∧
    (NaturalSOD.slope θ (xi u 0) < NaturalSOD.slope θ (eta r 1) ↔ θ < 2 * π / 3 - beta u r) := by
  obtain ⟨x0, x1, x2⟩ := xi_eq u
  obtain ⟨e0, e1, e2⟩ := eta_eq r
  obtain ⟨s1, c1, s2, c2⟩ := norm_sin_cos_shift (r := r) hu
  have hc := norm_mul_cos_beta (r := r) hu
  have hs := norm_mul_sin_beta (r := r) hu
  have hN := norm_pos' (r := r) hu
  have hb0 := beta_pos (r := r) hu
  have hb1 := beta_lt hu hr
  have hπ := Real.pi_pos
  set N := ‖(r : ℂ) + u * ζ₃‖
  set b := beta u r
  -- each tie is the sign of `N sin(φ − θ)`
  have tie : ∀ φ : ℝ, -π < φ - θ → φ - θ < π → ∀ A B : ℝ,
      N * Real.sin φ = A → N * Real.cos φ = B →
      (0 < A * Real.cos θ - B * Real.sin θ ↔ θ < φ) := by
    intro φ h1 h2 A B hA hB
    rw [← hA, ← hB, show N * Real.sin φ * Real.cos θ - N * Real.cos φ * Real.sin θ =
      N * Real.sin (φ - θ) by rw [Real.sin_sub]; ring, mul_pos_iff_of_pos_left hN,
      sin_pos_iff_of_mem h1 h2, sub_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [slope_lt_iff, e2, x1, ← tie (π / 3 - b) (by linarith) (by linarith) _ _ s1 c1]
    constructor <;> intro h <;> nlinarith
  · rw [slope_lt_iff, x1, e0, ← tie b (by linarith) (by linarith) _ _ hs hc]
    constructor <;> intro h <;> nlinarith
  · have h := tie (π / 3 - b + 2 * θ) (by linarith) (by linarith)
      (N * Real.sin (π / 3 - b + 2 * θ)) (N * Real.cos (π / 3 - b + 2 * θ)) rfl rfl
    rw [slope_lt_iff, x2, e1]
    have key : N * Real.sin (π / 3 - b + θ) = √3 / 2 * (r - u) * Real.cos θ + (r + u) / 2 *
        Real.sin θ := by
      rw [Real.sin_add, mul_add, ← mul_assoc, ← mul_assoc, s1, c1]
    have hsin : (0 < Real.sin (π / 3 - b + θ)) ↔ 0 < π / 3 - b + θ :=
      sin_pos_iff_of_mem (by linarith) (by linarith)
    rw [show beta u r - π / 3 < θ ↔ 0 < π / 3 - b + θ by constructor <;> intro <;> linarith,
      ← hsin, ← mul_pos_iff_of_pos_left hN, key]
    constructor <;> intro h <;> nlinarith
  · rw [slope_lt_iff, x0, e1, ← tie (2 * π / 3 - b) (by linarith) (by linarith) _ _ s2 c2]
    constructor <;> intro h <;> nlinarith

/-- **The ties that hold for all `0 < θ < π/6`:** `c_{η₂} < c_{η₀} < 0 < c_{ξ₀} < c_{ξ₂}` and
`c_{ξ₁} < 0 < c_{η₁}`. -/
theorem slopes_always {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 6) :
    NaturalSOD.slope θ (eta r 2) < NaturalSOD.slope θ (eta r 0) ∧
    NaturalSOD.slope θ (eta r 0) < 0 ∧ 0 < NaturalSOD.slope θ (xi u 0) ∧
    NaturalSOD.slope θ (xi u 0) < NaturalSOD.slope θ (xi u 2) ∧
    NaturalSOD.slope θ (xi u 1) < 0 ∧ 0 < NaturalSOD.slope θ (eta r 1) := by
  obtain ⟨x0, x1, x2⟩ := xi_eq u
  obtain ⟨e0, e1, e2⟩ := eta_eq r
  have hπ := Real.pi_pos
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `cos θ > √3 sin θ`, i.e. `sin(π/6 − θ) > 0`
  have h6 : 0 < 1 / 2 * Real.cos θ - √3 / 2 * Real.sin θ := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π / 6 - θ) (by linarith) (by linarith)
    rwa [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at this
  have h3 : 0 < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr6 := mul_pos (mul_pos hr h3) h6
  have hu6 := mul_pos (mul_pos hu h3) h6
  have er : r * Real.sin θ * (√3 * √3) = r * Real.sin θ * 3 := by rw [h33]
  have eu : u * Real.sin θ * (√3 * √3) = u * Real.sin θ * 3 := by rw [h33]
  have z : ∀ w : ℂ, NaturalSOD.slope θ w < 0 ↔ w.re * Real.sin θ - w.im * Real.cos θ < 0 := by
    intro w; rw [← pi_mul_slope]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have z' : ∀ w : ℂ, 0 < NaturalSOD.slope θ w ↔ 0 < w.re * Real.sin θ - w.im * Real.cos θ := by
    intro w; rw [← pi_mul_slope]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slope_lt_iff, e2, e0]; simp only; linarith
  · rw [z, e0]; simp only; nlinarith [mul_pos hr hsin]
  · rw [z', x0]; simp only; nlinarith [mul_pos hu hsin]
  · rw [slope_lt_iff, x0, x2]; simp only; linarith
  · rw [z, x1]; simp only; nlinarith [mul_pos hu hsin, mul_pos hu hcos]
  · rw [z', e1]; simp only; nlinarith [mul_pos hr hsin, mul_pos hr hcos]

/-! ### Rotation of differences -/

theorem conj_zeta3 : (starRingEnd ℂ) ζ₃ = ζ₃ ^ 2 := by
  rw [KuzA2Lattice.zeta3_sq_eq, KuzA2Lattice.zeta3_eq]; apply Complex.ext <;> simp

theorem zeta3_cube : ζ₃ ^ 3 = 1 := by
  have := KuzA2Lattice.zeta3_sq_add_zeta3_add_one
  linear_combination (ζ₃ - 1) * this

/-- **`η₂ − ξ₁ = ζ(η₁ − ξ₀)`, `η₁ − ξ₂ = conj(η₂ − ξ₁)`, `e^{−iπ/3}(η₂ − ξ₀) = r + uζ`.** -/
theorem rot_eta2_xi1 (u r : ℝ) : eta r 2 - xi u 1 = ζ₃ * (eta r 1 - xi u 0) := by
  simp only [eta, xi]; ring

theorem rot_eta1_xi2 (u r : ℝ) : eta r 1 - xi u 2 = (starRingEnd ℂ) (eta r 2 - xi u 1) := by
  simp only [eta, xi, map_sub, map_mul, map_neg, Complex.conj_ofReal, map_pow, conj_zeta3]
  linear_combination (r : ℂ) * ζ₃ * zeta3_cube

theorem exp_neg_pi_div_three : cexp (↑(-(π / 3)) * I) = -ζ₃ := by
  rw [KuzA2Lattice.zeta3_eq]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]; simp; norm_num
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]; simp

theorem rot_eta2_xi0 (u r : ℝ) : cexp (↑(-(π / 3)) * I) * (eta r 2 - xi u 0) = r + u * ζ₃ := by
  rw [exp_neg_pi_div_three]
  simp only [eta, xi]
  have := zeta3_cube
  linear_combination (r : ℂ) * this

/-- **`arg(η₂ − ξ₀) = β + π/3`.** -/
theorem arg_eta2_sub_xi0 {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    arg (eta r 2 - xi u 0) = beta u r + π / 3 := by
  have hb1 := beta_lt hu hr
  have hb0 := beta_pos (r := r) hu
  have hπ := Real.pi_pos
  have e : eta r 2 - xi u 0 = cexp (↑(π / 3) * I) * (r + u * ζ₃) := by
    rw [← rot_eta2_xi0 u r, ← mul_assoc, ← Complex.exp_add]
    simp
  have e2 : eta r 2 - xi u 0 = (‖(r : ℂ) + u * ζ₃‖ : ℂ) *
      (Complex.cos ↑(beta u r + π / 3) + Complex.sin ↑(beta u r + π / 3) * I) := by
    rw [e, ← Complex.exp_mul_I]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ((r : ℂ) + u * ζ₃)]
    rw [mul_left_comm, ← Complex.exp_add, beta]
    congr 2; push_cast; ring
  rw [e2]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos' hu) ⟨by linarith, by linarith⟩

/-! ### The angle identities and the comparisons -/

/-- **`a + b = √3(1 − ab)`** for `a = √3(1 − ρ)/(1 + ρ) = tan θ₁`, `b = √3ρ/(2 − ρ) = tan θ₃`;
hence `θ₁ + θ₃ = π/3` for `0 < ρ < 2`. -/
theorem tan_add_ab {ρ : ℝ} (h1 : ρ ≠ -1) (h2 : ρ ≠ 2) :
    √3 * (1 - ρ) / (1 + ρ) + √3 * ρ / (2 - ρ) =
      √3 * (1 - √3 * (1 - ρ) / (1 + ρ) * (√3 * ρ / (2 - ρ))) := by
  have h1' : 1 + ρ ≠ 0 := fun h ↦ h1 (by linarith)
  have h2' : 2 - ρ ≠ 0 := fun h ↦ h2 (by linarith)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : √3 * (1 - ρ) / (1 + ρ) * (√3 * ρ / (2 - ρ)) =
      3 * (1 - ρ) * ρ / ((1 + ρ) * (2 - ρ)) := by
    rw [div_mul_div_comm]; congr 1; linear_combination (1 - ρ) * ρ * h3
  rw [hp]
  field_simp
  ring

theorem arctan_sqrt_three : Real.arctan √3 = π / 3 := by
  rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]

theorem arctan_add_ab {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) :
    Real.arctan (√3 * (1 - ρ) / (1 + ρ)) + Real.arctan (√3 * ρ / (2 - ρ)) = π / 3 := by
  have hp : 0 < 1 + ρ := by linarith
  have hq : 0 < 2 - ρ := by linarith
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hab : √3 * (1 - ρ) / (1 + ρ) * (√3 * ρ / (2 - ρ)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (ρ - 1 / 2)]
  rw [Real.arctan_add hab, tan_add_ab (by linarith) h2.ne, mul_div_assoc,
    div_self (by linarith), mul_one, arctan_sqrt_three]

/-- **`c + d = √3(1 − cd)`** for `c = √3(ρ − 1)/(ρ + 1) = tan θ₂`, `d = √3/(2ρ − 1) = tan θ₄`;
hence `θ₂ + θ₄ = π/3` for `ρ > 1/2`. -/
theorem tan_add_cd {ρ : ℝ} (h1 : ρ ≠ -1) (h2 : 2 * ρ - 1 ≠ 0) :
    √3 * (ρ - 1) / (ρ + 1) + √3 / (2 * ρ - 1) =
      √3 * (1 - √3 * (ρ - 1) / (ρ + 1) * (√3 / (2 * ρ - 1))) := by
  have h1' : ρ + 1 ≠ 0 := fun h ↦ h1 (by linarith)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : √3 * (ρ - 1) / (ρ + 1) * (√3 / (2 * ρ - 1)) =
      3 * (ρ - 1) / ((ρ + 1) * (2 * ρ - 1)) := by
    rw [div_mul_div_comm]; congr 1; linear_combination (ρ - 1) * h3
  rw [hp, div_add_div _ _ h1' h2, one_sub_div (mul_ne_zero h1' h2), mul_div_assoc']
  congr 1; ring

theorem arctan_add_cd {ρ : ℝ} (h0 : 1 / 2 < ρ) :
    Real.arctan (√3 * (ρ - 1) / (ρ + 1)) + Real.arctan (√3 / (2 * ρ - 1)) = π / 3 := by
  have hp : 0 < ρ + 1 := by linarith
  have hq : 0 < 2 * ρ - 1 := by linarith
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hab : √3 * (ρ - 1) / (ρ + 1) * (√3 / (2 * ρ - 1)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (ρ - 1 / 2)]
  rw [Real.arctan_add hab, tan_add_cd (by linarith) hq.ne', mul_div_assoc,
    div_self (by linarith), mul_one, arctan_sqrt_three]

/-- **The slope comparisons in `tan` form**, for `0 < θ < π/2`:
(i) `ρ sin(π/3 + θ) > sin θ ⟺ tan θ < √3ρ/(2 − ρ)` (`0 < ρ < 2`);
(ii) `sin(π/3 − θ) > ρ sin(π/3 + θ) ⟺ tan θ < √3(1 − ρ)/(1 + ρ)` (`0 < ρ`);
(iii) `ρ sin(π/3 − θ) > sin(π/3 + θ) ⟺ tan θ < √3(ρ − 1)/(ρ + 1)` (`0 < ρ`). -/
theorem slope_cmp_i {ρ θ : ℝ} (h2 : ρ < 2) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    Real.sin θ < ρ * Real.sin (π / 3 + θ) ↔ Real.tan θ < √3 * ρ / (2 - ρ) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.tan_eq_sin_div_cos,
    div_lt_div_iff₀ hc (by linarith)]
  constructor <;> intro h <;> linarith

theorem slope_cmp_ii {ρ θ : ℝ} (h0 : 0 < ρ) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    ρ * Real.sin (π / 3 + θ) < Real.sin (π / 3 - θ) ↔ Real.tan θ < √3 * (1 - ρ) / (1 + ρ) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  rw [Real.sin_add, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hc (by linarith)]
  constructor <;> intro h <;> linarith

theorem slope_cmp_iii {ρ θ : ℝ} (h0 : 0 < ρ) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    Real.sin (π / 3 + θ) < ρ * Real.sin (π / 3 - θ) ↔ Real.tan θ < √3 * (ρ - 1) / (ρ + 1) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  rw [Real.sin_add, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hc (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### The windows (`subsec:blp-setup`) -/

/-- **`Θ^A_s = {θ < π/3 − β}` is nonempty exactly for `s < 1/36`, `Θ^B_s = {θ < β − π/3}`
exactly for `s > 1/36`**, and `min(β, 2π/3 − β, π/6) > 0`, so `Θ_s` is a nonempty interval
minus at most one point (`θ = |β − π/3|`). -/
theorem windowA_iff {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    (∃ θ, 0 < θ ∧ θ < π / 3 - beta u r) ↔ s < 1 / 36 := by
  rw [← lt_iff_lt_inv36 h h1, ← beta_lt_pi_div_three_iff h.u_pos h.r_pos]
  constructor
  · rintro ⟨θ, h0, h1⟩; linarith
  · intro hb; exact ⟨(π / 3 - beta u r) / 2, by linarith, by linarith⟩

theorem windowB_iff {s u r : ℝ} (h : IsSpec s u r) (h1 : s < 1 / 4) :
    (∃ θ, 0 < θ ∧ θ < beta u r - π / 3) ↔ 1 / 36 < s := by
  have hu := h.u_pos; have hr := h.r_pos
  rw [← gt_iff_gt_inv36 h h1]
  have e : π / 3 < beta u r ↔ r < u := by
    have a := beta_lt_pi_div_three_iff hu hr
    have b := beta_eq_pi_div_three_iff hu hr
    constructor
    · intro hb
      rcases lt_trichotomy r u with h' | h' | h'
      · exact h'
      · exact absurd (b.mpr h'.symm) hb.ne'
      · exact absurd (a.mpr h') (not_lt.mpr hb.le)
    · intro h'
      rcases lt_trichotomy (beta u r) (π / 3) with hb | hb | hb
      · exact absurd (a.mp hb) (not_lt.mpr h'.le)
      · exact absurd (b.mp hb) h'.ne'
      · exact hb
  rw [← e]
  constructor
  · rintro ⟨θ, h0, h1⟩; linarith
  · intro hb; exact ⟨(beta u r - π / 3) / 2, by linarith, by linarith⟩

theorem window_nonempty {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    0 < min (beta u r) (min (2 * π / 3 - beta u r) (π / 6)) := by
  have := beta_pos (r := r) hu
  have := beta_lt hu hr
  have := Real.pi_pos
  simp only [lt_min_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

end K3Atoms.BlowupPoint
