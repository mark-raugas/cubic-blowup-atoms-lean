/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The parametrisation of `Z_ℝ` for the point blow-up of a cubic threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma
`lem:blp-osc`(1): the exact identities behind the parametrisation of
`Z_ℝ = {t ∈ ℝ⁴_{>0} : sq/P + t₁ + t₂ + P/q = 1}`, `P = t₁t₂t₃t₄`, by `(λ, σ, log t₃) ∈ (0, 1)² × ℝ`,
and the elementary inequalities of the dominating bound that extends the mirror identity to all
`0 < s < 1/4`.

With `v_∓ = (1 ∓ √(1 − 4s))/2`, `v = v₋ + (v₊ − v₋)λ`, `R(v) = 1 − v − s/v`,
`t₁ = σR`, `t₂ = (1 − σ)R`, `t₄ = qv/(t₁t₂t₃)`:

* `R_eq`, `gap_sq`: `R(v) = (v₊ − v₋)²λ(1 − λ)/v` and `(v₊ − v₋)² = 1 − 4s`;
* `P_eq`, `W1_eq`: `P = qv` and `W₁ = 1` on the image;
* `W0_eq`: `W₀ = t₃ + t₄ = t₃ + qv³/((1 − 4s)²λ²(1 − λ)²σ(1 − σ)t₃)`;
* `jac_sigma_T`, `omega_factor`: `d log t₁ ∧ d log t₂ = dσ ∧ dT/(σ(1 − σ)T)` (`T = t₁ + t₂`) and
  `(v₊ − v₋)/(σ(1 − σ)vR) = 1/((v₊ − v₋)λ(1 − λ)σ(1 − σ))`, so
  `Ω = dλ dσ d log t₃/(√(1 − 4s) λ(1 − λ)σ(1 − σ))`;
* `amgm_split`, `inv_mul_ge`, `mul_one_sub_le`: `t + a/t ≥ √a + (t + a₀/t)/2` for `a ≥ a₀ > 0`,
  `1/(xy) ≥ 1/(2x) + 1/(2y)` for `x + y ≤ 2`, and `λ(1 − λ) ≤ 1/4`.

## Implementation notes

The change of variables in the integral, holomorphy in `s` and dominated convergence are not
formalized; they are in the supplement.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma `lem:blp-osc`
  and Section `sec:suppA-iritani`
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold.Param

/-! ### The parametrisation -/

section Param

variable {s vm vp lam : ℝ}

/-- **`(v₊ − v₋)² = 1 − 4s`** for the roots `v_∓` of `v² − v + s`. -/
theorem gap_sq (hsum : vm + vp = 1) (hprod : vm * vp = s) : (vp - vm) ^ 2 = 1 - 4 * s := by
  have : (vp - vm) ^ 2 = (vm + vp) ^ 2 - 4 * (vm * vp) := by ring
  rw [this, hsum, hprod]; ring

/-- **`R(v) = 1 − v − s/v = (v₊ − v₋)²λ(1 − λ)/v`** for `v = v₋ + (v₊ − v₋)λ`. -/
theorem R_eq (hsum : vm + vp = 1) (hprod : vm * vp = s) (hv : vm + (vp - vm) * lam ≠ 0) :
    1 - (vm + (vp - vm) * lam) - s / (vm + (vp - vm) * lam) =
      (vp - vm) ^ 2 * lam * (1 - lam) / (vm + (vp - vm) * lam) := by
  rw [← hprod]
  have hvp : vp = 1 - vm := by linarith
  subst hvp
  field_simp
  ring

end Param

/-- **`P = qv` and `W₁ = 1`** for `t₁ = σR`, `t₂ = (1 − σ)R`, `t₄ = qv/(t₁t₂t₃)`, `R = 1 − v − s/v`. -/
theorem P_eq {q v σ R t₃ : ℝ} (hq : q ≠ 0) (hv : v ≠ 0) (hσ : σ ≠ 0) (hσ' : 1 - σ ≠ 0)
    (hR : R ≠ 0) (ht : t₃ ≠ 0) :
    σ * R * ((1 - σ) * R) * t₃ * (q * v / (σ * R * ((1 - σ) * R) * t₃)) = q * v := by
  field_simp

theorem W1_eq {s q v σ : ℝ} (hq : q ≠ 0) (hv : v ≠ 0) :
    s * q / (q * v) + σ * (1 - v - s / v) + (1 - σ) * (1 - v - s / v) + q * v / q = 1 := by
  field_simp
  ring

/-- **`W₀ = t₃ + qv³/((1 − 4s)²λ²(1 − λ)²σ(1 − σ)t₃)`** on the image, using `R_eq`. -/
theorem W0_eq {s q v lam σ t₃ g : ℝ} (hσ : σ ≠ 0) (hσ' : 1 - σ ≠ 0) (ht : t₃ ≠ 0)
    (hl : lam ≠ 0) (hl' : 1 - lam ≠ 0) (hg : g ≠ 0) (hgs : g = 1 - 4 * s) :
    t₃ + q * v / (σ * (g * lam * (1 - lam) / v) * ((1 - σ) * (g * lam * (1 - lam) / v)) * t₃) =
      t₃ + q * v ^ 3 / ((1 - 4 * s) ^ 2 * lam ^ 2 * (1 - lam) ^ 2 * (σ * (1 - σ)) * t₃) := by
  rw [← hgs]
  field_simp

/-! ### The volume form -/

/-- **`d log(σT) ∧ d log((1 − σ)T) = dσ ∧ dT/(σ(1 − σ)T)`**: the Jacobian determinant of
`(σ, T) ↦ (log σT, log (1 − σ)T)`. -/
theorem jac_sigma_T {σ T : ℝ} (hσ : σ ≠ 0) (hσ' : 1 - σ ≠ 0) (hT : T ≠ 0) :
    !![1 / σ, 1 / T; -1 / (1 - σ), 1 / T].det = 1 / (σ * (1 - σ) * T) := by
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

/-- `d log t₄ ≡ dv/v` modulo `d log t₁, d log t₂, d log t₃`, as `log t₄ = log q + log v − log t₁
− log t₂ − log t₃`; on `Z_ℝ` the residue of `dT ∧ dv` along `dW₁ = dT + (1 − s/v²)dv` is `dv`, so
`Ω = dσ dv d log t₃/(σ(1 − σ)vR)`. **With `dv = (v₊ − v₋)dλ` and `R_eq` this is
`dλ dσ d log t₃/((v₊ − v₋)λ(1 − λ)σ(1 − σ))`.** -/
theorem omega_factor {v lam σ d : ℝ} (hv : v ≠ 0) (hσ : σ ≠ 0) (hσ' : 1 - σ ≠ 0) (hl : lam ≠ 0)
    (hl' : 1 - lam ≠ 0) (hd : d ≠ 0) :
    d / (σ * (1 - σ) * v * (d ^ 2 * lam * (1 - lam) / v)) =
      1 / (d * lam * (1 - lam) * σ * (1 - σ)) := by
  field_simp

/-! ### The dominating bound -/

/-- **`t + a/t ≥ √a + (t + a₀/t)/2`** for `t > 0`, `a ≥ a₀ > 0` (arithmetic–geometric mean on
half of `t + a/t`, monotonicity in `a` on the other half). -/
theorem amgm_split {t a a₀ : ℝ} (ht : 0 < t) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    Real.sqrt a + (t + a₀ / t) / 2 ≤ t + a / t := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
  have h1 : 2 * Real.sqrt a ≤ t + a / t := by
    have h0 : 0 ≤ t ^ 2 - 2 * t * Real.sqrt a + a := by nlinarith [sq_nonneg (t - Real.sqrt a)]
    have e : t + a / t - 2 * Real.sqrt a = (t ^ 2 - 2 * t * Real.sqrt a + a) / t := by
      field_simp; ring
    have : 0 ≤ (t ^ 2 - 2 * t * Real.sqrt a + a) / t := div_nonneg h0 ht.le
    linarith
  have h2 : a₀ / t ≤ a / t := div_le_div_of_nonneg_right ha ht.le
  linarith

/-- **`1/(xy) ≥ 1/(2x) + 1/(2y)`** for `x, y > 0`, `x + y ≤ 2`: the bound
`exp(−c/(λ(1 − λ)(σ(1 − σ))^{1/2}))` factorises. -/
theorem inv_mul_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 2) :
    1 / (2 * x) + 1 / (2 * y) ≤ 1 / (x * y) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_pos hx hy]

/-- `λ(1 − λ) ≤ 1/4`. -/
theorem mul_one_sub_le (lam : ℝ) : lam * (1 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]

/-- **`λ²(1 − λ)²σ(1 − σ) ≤ 1/64`** on `(0, 1)²`, so `a = k₀/(λ²(1 − λ)²σ(1 − σ)) ≥ 64k₀`. -/
theorem D_le {lam σ : ℝ} (hl : 0 < lam) (hl' : lam < 1) (hσ : 0 < σ) (hσ' : σ < 1) :
    lam ^ 2 * (1 - lam) ^ 2 * (σ * (1 - σ)) ≤ 1 / 64 := by
  have h1 : 0 < lam * (1 - lam) := mul_pos hl (by linarith)
  have h2 : 0 < σ * (1 - σ) := mul_pos hσ (by linarith)
  have e1 := mul_one_sub_le lam
  have e2 := mul_one_sub_le σ
  have : lam ^ 2 * (1 - lam) ^ 2 = (lam * (1 - lam)) ^ 2 := by ring
  rw [this]
  have : (lam * (1 - lam)) ^ 2 ≤ 1 / 16 := by nlinarith
  calc (lam * (1 - lam)) ^ 2 * (σ * (1 - σ)) ≤ 1 / 16 * (1 / 4) := by
        apply mul_le_mul this e2 h2.le (by norm_num)
    _ = 1 / 64 := by norm_num

end K3Atoms.BlowupThreefold.Param
