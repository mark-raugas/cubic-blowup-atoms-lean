/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointSlopes
public import CubicBlowupAtoms.BlowupThreefoldSpectrum

/-!
# The point blow-up of a cubic threefold: the angle `β_s`, the slopes and the Stokes table

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold: the elementary trigonometry of the
definition of `β` in `subsec:blp-setup`, the lemma `lem:blp-ties`, and the table of Stokes
directions and the free intervals `I^ξ_s`, `I^η_s` of `subsec:blp-asym`.

The nonzero eigenvalues of `c₁⋆` form the rhombus `ξ₀ = u`, `ξ₁ = −u`, `η₀ = −ir`, `η₁ = ir`
(`u = u₊`, `r = r_S`, `ρ = u/r`, the paper's `ϱ`), and `β = arg(u + ir)`. The phase slope is
`c_w(θ) = −Im(w e^{−iθ})/π` (`K3Atoms.NaturalSOD.slope`).

## Main definitions

* `xi0 u`, `xi1 u`, `eta0 r`, `eta1 r`, `beta3 u r = arg(u + ir)`.

## Main results

* `beta3_pos`, `beta3_lt`, `tan_beta3`, `beta3_eq_arctan` (`β = arctan(1/ρ) ∈ (0, π/2)`),
  `beta3_eq_pi_div_four` (`ρ = 1 ⟹ β = π/4`), `beta3_strictAnti` (`β` decreases strictly in
  `s`, by `rho2_strictMonoOn`);
* `sin_lt_cos_iff` (`u sin θ < r cos θ ⟺ θ < β` on `(0, π/2)`);
* `slopes` (`πc_{ξ₀} = u sin θ = −πc_{ξ₁}`, `πc_{η₀} = r cos θ = −πc_{η₁}`), `ties3`
  (`lem:blp-ties`: `c_{ξ₁}, c_{η₁} < 0 < c_{ξ₀}, c_{η₀}` and
  `c_{η₁} < c_{ξ₁} ⟺ θ < β ⟺ c_{ξ₀} < c_{η₀}`);
* `re_values`, `re_eq_iff` (`Re(ue^{−iθ})` over the five eigenvalues are pairwise distinct on
  `(0, π/2)` unless `u cos θ = r sin θ`, i.e. `θ = π/2 − β`);
* the Stokes table: `arg_eta1_sub_xi1` (`β`), `arg_eta0_sub_xi1` (`−β`),
  `arg_eta1_sub_xi0` (`π − β`), `arg_eta0_sub_xi0` (`−(π − β)`), `arg_xi0_sub_eta0` (`β`),
  `arg_xi1_sub_eta0` (`π − β`), `arg_xi0_sub_eta1` (`−β`), `arg_xi1_sub_eta1` (`β − π`),
  `arg_axes` (the directions `0, π, ±π/2` along the axes);
* `free_intervals` (`I^ξ_s = (β − π, π − β)`, `I^η_s = (−π − β, β)`: length `> π`, endpoints at
  distance `> π/2` from `0`, resp. `−π/2`), `windows_nonempty` (`Θ^A_s`, `Θ^B_s ≠ ∅`).

## Implementation notes

That the listed directions are all the Stokes directions, and that the free intervals are free
modulo `2π`, are read off the table; only the table entries are formalized.

## References

* arXiv:2608.12191v4, Proposition `prop:natural-sod` (the slopes `c_u`), Conjecture
  `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold

open Complex Real

/-- `ξ₀ = u`, `ξ₁ = −u`, `η₀ = −ir`, `η₁ = ir`. -/
noncomputable def xi0 (u : ℝ) : ℂ := u
noncomputable def xi1 (u : ℝ) : ℂ := -u
noncomputable def eta0 (r : ℝ) : ℂ := -(r * I)
noncomputable def eta1 (r : ℝ) : ℂ := r * I

/-- `β = arg(u + ir)`. -/
noncomputable def beta3 (u r : ℝ) : ℝ := arg (u + r * I)

theorem zw_re (u r : ℝ) : ((u : ℂ) + r * I).re = u := by simp
theorem zw_im (u r : ℝ) : ((u : ℂ) + r * I).im = r := by simp

/-! ### `β` -/

/-- **`β = arctan(r/u) = arctan(1/ρ)`**, so `tan β = 1/ρ`, and `β ∈ (0, π/2)` for `r > 0`
(`beta3_pos`, `beta3_lt`). -/
theorem beta3_eq_arctan {u r : ℝ} (hu : 0 < u) : beta3 u r = Real.arctan (r / u) := by
  have hb : |beta3 u r| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hu]))
  rw [abs_lt] at hb
  have ht : Real.tan (beta3 u r) = r / u := by rw [beta3, Complex.tan_arg]; simp
  rw [← ht, Real.arctan_tan hb.1 hb.2]

theorem beta3_pos {u r : ℝ} (hu : 0 < u) (hr : 0 < r) : 0 < beta3 u r := by
  rw [beta3_eq_arctan hu]; exact Real.arctan_pos.mpr (by positivity)

theorem beta3_lt {u r : ℝ} (hu : 0 < u) : beta3 u r < π / 2 := by
  rw [beta3_eq_arctan hu]; exact Real.arctan_lt_pi_div_two _

/-- **`tan β = r/u = 1/ρ`** (`subsec:blp-setup`). -/
theorem tan_beta3 {u r : ℝ} (hu : 0 < u) : Real.tan (beta3 u r) = r / u := by
  rw [beta3_eq_arctan hu, Real.tan_arctan]

/-- **`β_{1/36} = π/4`:** at `ρ = 1`. -/
theorem beta3_eq_pi_div_four {u : ℝ} (hu : 0 < u) : beta3 u u = π / 4 := by
  rw [beta3_eq_arctan hu, div_self hu.ne', Real.arctan_one]

/-- **`ρ` increases strictly in `s`, so `β` decreases strictly** (from `π/2` at `s → 0` to `0` at
`s → 1/4`, by `rho2_one`, `tendsto_rho2`; `subsec:blp-setup`). -/
theorem beta3_strictAnti {s s' u r u' r' : ℝ} (h : IsSpec3 s u r) (h' : IsSpec3 s' u' r')
    (h0 : 0 < s) (hss : s < s') (h1 : s' < 1 / 4) :
    u / r < u' / r' ∧ beta3 u' r' < beta3 u r := by
  obtain ⟨w1, w2, -⟩ := sqrt_mem h0 (by linarith : s < 1 / 4)
  obtain ⟨w1', w2', -⟩ := sqrt_mem (by linarith : 0 < s') h1
  obtain ⟨-, -, e⟩ := spec3_w h h0 (by linarith)
  obtain ⟨-, -, e'⟩ := spec3_w h' (by linarith) h1
  have hw : Real.sqrt (1 + 12 * s) < Real.sqrt (1 + 12 * s') :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hlt := rho2_strictMonoOn ⟨w1, w2⟩ ⟨w1', w2'⟩ hw
  rw [← e, ← e'] at hlt
  have hp : 0 < u / r := div_pos h.u_pos h.r_pos
  have hp' : 0 < u' / r' := div_pos h'.u_pos h'.r_pos
  have hρ : u / r < u' / r' := (pow_lt_pow_iff_left₀ hp.le hp'.le (by norm_num)).mp hlt
  refine ⟨hρ, ?_⟩
  rw [beta3_eq_arctan h.u_pos, beta3_eq_arctan h'.u_pos]
  apply Real.arctan_strictMono
  rw [show r' / u' = (u' / r')⁻¹ by rw [inv_div], show r / u = (u / r)⁻¹ by rw [inv_div]]
  exact inv_strictAnti₀ hp hρ

/-- **The comparison of slopes:** for `θ ∈ (0, π/2)`, `u sin θ < r cos θ ⟺ θ < β`. -/
theorem sin_lt_cos_iff {u r θ : ℝ} (hu : 0 < u) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    u * Real.sin θ < r * Real.cos θ ↔ θ < beta3 u r := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  rw [beta3_eq_arctan hu]
  have e : θ = Real.arctan (Real.tan θ) := (Real.arctan_tan (by linarith) hθ1).symm
  conv_rhs => rw [e]
  rw [Real.arctan_strictMono.lt_iff_lt, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hc hu]
  constructor <;> intro h <;> linarith

/-! ### The slopes (`lem:blp-ties`) -/

/-- **`πc_{ξ₀} = u sin θ = −πc_{ξ₁}`, `πc_{η₀} = r cos θ = −πc_{η₁}`.** -/
theorem slopes (u r θ : ℝ) :
    π * NaturalSOD.slope θ (xi0 u) = u * Real.sin θ ∧
      π * NaturalSOD.slope θ (xi1 u) = -(u * Real.sin θ) ∧
      π * NaturalSOD.slope θ (eta0 r) = r * Real.cos θ ∧
      π * NaturalSOD.slope θ (eta1 r) = -(r * Real.cos θ) := by
  simp only [BlowupPoint.pi_mul_slope, xi0, xi1, eta0, eta1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- **`lem:blp-ties`:** for `0 < θ < π/2`, `c_{ξ₁}, c_{η₁} < 0 < c_{ξ₀}, c_{η₀}`, and
`c_{η₁} < c_{ξ₁} ⟺ θ < β ⟺ c_{ξ₀} < c_{η₀}` (both pairs exchange their order at `θ = β`). -/
theorem ties3 {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    (NaturalSOD.slope θ (xi1 u) < 0 ∧ NaturalSOD.slope θ (eta1 r) < 0 ∧
      0 < NaturalSOD.slope θ (xi0 u) ∧ 0 < NaturalSOD.slope θ (eta0 r)) ∧
    (NaturalSOD.slope θ (eta1 r) < NaturalSOD.slope θ (xi1 u) ↔ θ < beta3 u r) ∧
    (NaturalSOD.slope θ (xi0 u) < NaturalSOD.slope θ (eta0 r) ↔ θ < beta3 u r) := by
  obtain ⟨a, b, c, d⟩ := slopes u r θ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hpi := Real.pi_pos
  have key := sin_lt_cos_iff (r := r) hu hθ0 hθ1
  have lt : ∀ x y : ℝ, x < y ↔ π * x < π * y := fun x y ↦ (mul_lt_mul_iff_of_pos_left hpi).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [lt _ 0, mul_zero, b]; nlinarith
  · rw [lt _ 0, mul_zero, d]; nlinarith
  · rw [lt 0, mul_zero, a]; positivity
  · rw [lt 0, mul_zero, c]; positivity
  · rw [lt, b, d, ← key]; constructor <;> intro h <;> linarith
  · rw [lt, a, c, ← key]

/-- **`Re(we^{−iθ})` for the five eigenvalues:** `u cos θ`, `−u cos θ`, `−r sin θ`, `r sin θ`,
`0`. -/
theorem re_values (u r θ : ℝ) :
    (xi0 u * cexp (↑(-θ) * I)).re = u * Real.cos θ ∧
      (xi1 u * cexp (↑(-θ) * I)).re = -(u * Real.cos θ) ∧
      (eta0 r * cexp (↑(-θ) * I)).re = -(r * Real.sin θ) ∧
      (eta1 r * cexp (↑(-θ) * I)).re = r * Real.sin θ := by
  simp only [xi0, xi1, eta0, eta1, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- **The values `Re(we^{−iθ})` are pairwise distinct on `(0, π/2)` unless `u cos θ = r sin θ`,
and that happens exactly at `θ = π/2 − β`** (`subsec:blp-setup`: `Θ_s` excludes `β` only; the tie at
`π/2 − β` lies in `Θ_s`). -/
theorem re_eq_iff {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    (u * Real.cos θ ≠ -(u * Real.cos θ) ∧ u * Real.cos θ ≠ -(r * Real.sin θ) ∧
      u * Real.cos θ ≠ 0 ∧ -(u * Real.cos θ) ≠ r * Real.sin θ ∧ -(u * Real.cos θ) ≠ 0 ∧
      -(r * Real.sin θ) ≠ r * Real.sin θ ∧ -(r * Real.sin θ) ≠ 0 ∧ r * Real.sin θ ≠ 0 ∧
      -(u * Real.cos θ) ≠ -(r * Real.sin θ) ↔ u * Real.cos θ ≠ r * Real.sin θ) ∧
    (u * Real.cos θ = r * Real.sin θ ↔ θ = π / 2 - beta3 u r) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have p1 : 0 < u * Real.cos θ := by positivity
  have p2 : 0 < r * Real.sin θ := by positivity
  refine ⟨⟨fun h ↦ fun e ↦ h.2.2.2.2.2.2.2.2 (by linarith), fun h ↦ ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> first | linarith | exact h (by linarith)
  · -- `u cos θ = r sin θ ⟺ tan θ = u/r ⟺ θ = arctan(u/r) = π/2 − arctan(r/u)`
    rw [beta3_eq_arctan hu]
    have harc : π / 2 - Real.arctan (r / u) = Real.arctan (u / r) := by
      rw [show u / r = (r / u)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (by positivity)]
    rw [harc]
    have e : θ = Real.arctan (Real.tan θ) := (Real.arctan_tan (by linarith) hθ1).symm
    constructor
    · intro h
      rw [e, Real.tan_eq_sin_div_cos]
      congr 1; field_simp; linarith
    · intro h
      have := congrArg Real.tan h
      rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hr.ne'] at this
      linarith

/-! ### The Stokes directions -/

section Table

variable {u r : ℝ}

theorem arg_conj_z (hu : 0 < u) : arg ((starRingEnd ℂ) ((u : ℂ) + r * I)) = -beta3 u r := by
  have := beta3_lt (r := r) hu
  rw [Complex.arg_conj, beta3]
  split_ifs with h
  · rw [beta3, h] at this; linarith [Real.pi_pos]
  · rfl

theorem conj_z (u r : ℝ) : (starRingEnd ℂ) ((u : ℂ) + r * I) = u - r * I := by
  simp [Complex.ext_iff]

/-- **`arg(η₁ − ξ₁) = β`, `arg(ξ₀ − η₀) = β`.** -/
theorem arg_eta1_sub_xi1 : arg (eta1 r - xi1 u) = beta3 u r := by
  rw [beta3]; congr 1; simp only [eta1, xi1]; ring

theorem arg_xi0_sub_eta0 : arg (xi0 u - eta0 r) = beta3 u r := by
  rw [beta3]; congr 1; simp [xi0, eta0]

/-- **`arg(η₀ − ξ₁) = −β`, `arg(ξ₀ − η₁) = −β`.** -/
theorem arg_eta0_sub_xi1 (hu : 0 < u) : arg (eta0 r - xi1 u) = -beta3 u r := by
  rw [← arg_conj_z hu, conj_z]; congr 1; simp only [eta0, xi1]; ring

theorem arg_xi0_sub_eta1 (hu : 0 < u) : arg (xi0 u - eta1 r) = -beta3 u r := by
  rw [← arg_conj_z hu, conj_z]; rfl

/-- **`arg(η₀ − ξ₀) = −(π − β)`, `arg(ξ₁ − η₁) = β − π`** (`−(u + ir)` has `Im < 0`). -/
theorem arg_eta0_sub_xi0 (hr : 0 < r) : arg (eta0 r - xi0 u) = -(π - beta3 u r) := by
  have : eta0 r - xi0 u = -((u : ℂ) + r * I) := by simp only [eta0, xi0]; ring
  rw [this, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [hr]), beta3]; ring

theorem arg_xi1_sub_eta1 (hr : 0 < r) : arg (xi1 u - eta1 r) = beta3 u r - π := by
  have : xi1 u - eta1 r = -((u : ℂ) + r * I) := by simp only [xi1, eta1]; ring
  rw [this, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [hr]), beta3]

/-- **`arg(η₁ − ξ₀) = π − β`, `arg(ξ₁ − η₀) = π − β`** (`−(u − ir)` has `Im > 0`). -/
theorem arg_eta1_sub_xi0 (hu : 0 < u) (hr : 0 < r) : arg (eta1 r - xi0 u) = π - beta3 u r := by
  have : eta1 r - xi0 u = -((u : ℂ) - r * I) := by simp only [eta1, xi0]; ring
  rw [this, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [hr]), ← conj_z,
    arg_conj_z hu]; ring

theorem arg_xi1_sub_eta0 (hu : 0 < u) (hr : 0 < r) : arg (xi1 u - eta0 r) = π - beta3 u r := by
  have : xi1 u - eta0 r = -((u : ℂ) - r * I) := by simp only [xi1, eta0]; ring
  rw [this, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [hr]), ← conj_z,
    arg_conj_z hu]; ring

/-- **The directions along the axes:** `arg(ξ₁ − ξ₀) = arg(0 − ξ₀) = π`,
`arg(ξ₀ − ξ₁) = arg(ξ₀ − 0) = 0`, `arg(η₁ − η₀) = arg(η₁ − 0) = π/2`,
`arg(η₀ − η₁) = arg(η₀ − 0) = −π/2`. -/
theorem arg_axes (hu : 0 < u) (hr : 0 < r) :
    arg (xi1 u - xi0 u) = π ∧ arg (0 - xi0 u) = π ∧ arg (xi0 u - xi1 u) = 0 ∧
      arg (xi0 u - 0) = 0 ∧ arg (eta1 r - eta0 r) = π / 2 ∧ arg (eta1 r - 0) = π / 2 ∧
      arg (eta0 r - eta1 r) = -(π / 2) ∧ arg (eta0 r - 0) = -(π / 2) := by
  have h2 : (0 : ℝ) < 2 * u := by linarith
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have hI : ∀ {a : ℝ}, 0 < a → arg ((a : ℂ) * I) = π / 2 := fun ha ↦ by
    rw [Complex.arg_ofReal_mul ha, Complex.arg_I]
  have hnI : ∀ {a : ℝ}, 0 < a → arg (-((a : ℂ) * I)) = -(π / 2) := fun ha ↦ by
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [ha]), hI ha]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show xi1 u - xi0 u = ((-(2 * u) : ℝ) : ℂ) by simp only [xi1, xi0]; push_cast; ring]
    exact Complex.arg_ofReal_of_neg (by linarith)
  · rw [show (0 : ℂ) - xi0 u = ((-u : ℝ) : ℂ) by simp only [xi0]; push_cast; ring]
    exact Complex.arg_ofReal_of_neg (by linarith)
  · rw [show xi0 u - xi1 u = ((2 * u : ℝ) : ℂ) by simp only [xi1, xi0]; push_cast; ring]
    exact Complex.arg_ofReal_of_nonneg h2.le
  · rw [sub_zero, xi0]; exact Complex.arg_ofReal_of_nonneg hu.le
  · rw [show eta1 r - eta0 r = ((2 * r : ℝ) : ℂ) * I by simp only [eta1, eta0]; push_cast; ring]
    exact hI h2r
  · rw [sub_zero, eta1]; exact hI hr
  · rw [show eta0 r - eta1 r = -(((2 * r : ℝ) : ℂ) * I) by
      simp only [eta1, eta0]; push_cast; ring]
    exact hnI h2r
  · rw [sub_zero, eta0]; exact hnI hr

end Table

/-- **The free intervals** `I^ξ_s = (β − π, π − β) ∋ 0` and `I^η_s = (−π − β, β) ∋ −π/2` have length
`> π`, and their endpoints are at distance `> π/2` from `0`, resp. `−π/2`, for `β ∈ (0, π/2)`. -/
theorem free_intervals {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    (β - π < 0 ∧ 0 < π - β ∧ π < (π - β) - (β - π) ∧ π / 2 < π - β) ∧
      (-π - β < -(π / 2) ∧ -(π / 2) < β ∧ π < β - (-π - β) ∧ π / 2 < β - -(π / 2) ∧
        π / 2 < -(π / 2) - (-π - β)) := by
  have := Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The windows `Θ^A_s = Θ_s ∩ (0, β)` and `Θ^B_s = Θ_s ∩ (β, π/2)` are nonempty**, with
`Θ_s = (0, π/2) ∖ {β}` (`subsec:blp-setup`); the points found also avoid the tie `π/2 − β`. -/
theorem windows_nonempty {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    (∃ θ, 0 < θ ∧ θ < β ∧ θ ≠ π / 2 - β) ∧ (∃ θ, β < θ ∧ θ < π / 2 ∧ θ ≠ π / 2 - β) := by
  constructor
  · by_cases h : β / 2 = π / 2 - β
    · exact ⟨β / 4, by linarith, by linarith, fun e ↦ by linarith⟩
    · exact ⟨β / 2, by linarith, by linarith, h⟩
  · by_cases h : (β + π / 2) / 2 = π / 2 - β
    · exact ⟨(3 * β + π / 2) / 4, by linarith, by linarith, fun e ↦ by linarith⟩
    · exact ⟨(β + π / 2) / 2, by linarith, by linarith, h⟩

end K3Atoms.BlowupThreefold
