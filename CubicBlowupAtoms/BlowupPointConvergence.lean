/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Point blow-ups of cubic threefolds and fourfolds: the mirror map in closed form

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`lem:blp-mirror`, Proposition `prop:blp-convergence` and Remark `rem:blp-scope`, for `Bl_p X` (`X` a
cubic fourfold) and `Bl_p Y` (`Y` a cubic threefold), which have the same mirror map.

The mirror map of Lemma `lem:blp-mirror` is
`log s_A = log s + 2√(1−4s) Σ_d a_d s^d`, `log q_A = log q + √(1−4s) Σ_d (a_d + 2b_d) s^d`,
with `a_d = C(2d,d)(H_{2d} − H_d)`, `b_d = C(2d,d)H_d`. In closed form, with `r = √(1−4s)`,
`s_A = (1−r)/(1+r)` and `q_A/q = (1+r)³/(8r⁴)`; inversely `s = s_A/(1+s_A)²`,
`q = q_A(1−s_A)⁴/(1+s_A)`.

## Main results

* `a_succ`, `b_succ`: the recurrences `(d+1)a_{d+1} = (4d+2)a_d + C(2d,d)/(d+1)` and
  `(d+1)b_{d+1} = (4d+2)b_d + C(2d+2,d+1)`, i.e. the generating series satisfy
  `(1−4s)G' − 2G = c(s)` (`c` the Catalan series) and `(1−4s)K' − 2K = (r⁻¹ − 1)/s`;
  `a_ode`, `b_ode`: the same as identities of formal power series;
* `hasDerivAt_logsA`, `hasDerivAt_logqA`: `s d/ds log s_A = 1/r` and
  `s d/ds log(q_A/q) = (1−r)(r+4)/(2r²)` for the closed forms, `0 < s < 1/4`;
* `inv_mirror_s`, `inv_mirror_q`: the inverse mirror map;
* `koebe_slit`: for `|w| < 1`, `s = w/(1+w)²` satisfies `1 − 4s = u²` with
  `u = (1−w)/(1+w)`, `Re u > 0`, hence `s ∉ [1/4, ∞)`;
* `batyrev_HH`: the `d₁ = 0` part `H⋆H = xH + s_A/(1−s_A)(6x² − 4xH)` satisfies the Batyrev
  relation `D_s(D_s − x) = s(x + 2D_s)²`, `D_s = J_q x + J_s H` (both components);
* `q0_pos`, `q0_lt_one`, `q0_strictMonoOn`, `kahler_iff`: the Kähler bound
  `q < q₀(s) = 8r⁴/(1+r)³ = (1−s_A)⁴/(1+s_A)`;
* `plane_kahler_iff`: for the plane blow-up, `q < 1 ∧ σq² < 1 ↔ q < 1` when `q > 0` and `σ < 1`;
* `batyrev_HH_unique`: `(A, B)` is the unique solution (Jacobian `(1−4s)J_s² = 1`);
* `koebe_converse`, `koebe_injOn`, `koebe_surj`: `Re r > 0 ⇒ |s_A| < 1`, and `w ↦ w/(1+w)²` is
  a bijection of the unit disc onto `ℂ ∖ [1/4, ∞)`;
* `sA_mem_Ioo`: `0 < s_A < 1` on `0 < s < 1/4`;
* `q0s_strictAntiOn`, `q0s_zero`, `q0s_quarter`, `q0s_mem_Ioo`: `q₀` decreases strictly in `s`,
  from `1` to `0`.

## Implementation notes

The identification of the power series `Σ a_d s^d`, `Σ b_d s^d` with the closed forms
`log(2/(1+r))/r`, `(2/r)log((1+r)/(2r))` (uniqueness for the first-order ODE, regular at
`s = 0`), the analytic continuation of the `I`-function, the Birkhoff factorisation and the
Gromov–Witten side are not formalized.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma
  `lem:blp-mirror`
* H. Iritani, arXiv:1101.4512, Cor. 4.8
-/

@[expose] public section

namespace K3Atoms.BlowupPointConvergence

open Nat

/-! ### The coefficients of the mirror map -/

/-- `a_d = C(2d,d)(H_{2d} − H_d)`. -/
def a (d : ℕ) : ℚ := (centralBinom d : ℚ) * (harmonic (2 * d) - harmonic d)

/-- `b_d = C(2d,d) H_d`. -/
def b (d : ℕ) : ℚ := (centralBinom d : ℚ) * harmonic d

theorem cb_succ (d : ℕ) :
    ((d : ℚ) + 1) * (centralBinom (d + 1) : ℚ) = 2 * (2 * d + 1) * centralBinom d := by
  exact_mod_cast succ_mul_centralBinom_succ d

theorem harmonic_two_succ (d : ℕ) :
    harmonic (2 * (d + 1)) = harmonic (2 * d) + 1 / (2 * d + 1) + 1 / (2 * d + 2) := by
  have h : 2 * (d + 1) = 2 * d + 1 + 1 := by ring
  rw [h, harmonic_succ, harmonic_succ]
  push_cast
  ring

/-- **The recurrence of `a_d`**: `(d+1)a_{d+1} = (4d+2)a_d + C(2d,d)/(d+1)`. -/
theorem a_succ (d : ℕ) :
    ((d : ℚ) + 1) * a (d + 1) = (4 * d + 2) * a d + centralBinom d / (d + 1) := by
  unfold a
  rw [harmonic_two_succ, harmonic_succ]
  have h := cb_succ d
  have hd : ((d : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (d : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (d : ℚ) + 2) ≠ 0 := by positivity
  calc ((d : ℚ) + 1) * ((centralBinom (d + 1) : ℚ) *
        (harmonic (2 * d) + 1 / (2 * d + 1) + 1 / (2 * d + 2) - (harmonic d + (↑(d + 1))⁻¹)))
      = (((d : ℚ) + 1) * (centralBinom (d + 1) : ℚ)) *
        (harmonic (2 * d) + 1 / (2 * d + 1) + 1 / (2 * d + 2) - (harmonic d + (↑(d + 1))⁻¹)) :=
        by ring
    _ = (4 * d + 2) * ((centralBinom d : ℚ) * (harmonic (2 * d) - harmonic d)) +
        centralBinom d / (d + 1) := by
        rw [h]; push_cast; field_simp; ring

/-- **The recurrence of `b_d`**: `(d+1)b_{d+1} = (4d+2)b_d + C(2d+2,d+1)`. -/
theorem b_succ (d : ℕ) :
    ((d : ℚ) + 1) * b (d + 1) = (4 * d + 2) * b d + centralBinom (d + 1) := by
  unfold b
  rw [harmonic_succ]
  have h := cb_succ d
  have hd : ((d : ℚ) + 1) ≠ 0 := by positivity
  calc ((d : ℚ) + 1) * ((centralBinom (d + 1) : ℚ) * (harmonic d + (↑(d + 1))⁻¹))
      = (((d : ℚ) + 1) * (centralBinom (d + 1) : ℚ)) * harmonic d +
        (centralBinom (d + 1) : ℚ) * (((d : ℚ) + 1) * (↑(d + 1))⁻¹) := by ring
    _ = (4 * d + 2) * ((centralBinom d : ℚ) * harmonic d) + centralBinom (d + 1) := by
        rw [h]; push_cast; rw [mul_inv_cancel₀ hd]; ring

theorem a_zero : a 0 = 0 := by simp [a]

theorem b_zero : b 0 = 0 := by simp [b]

open PowerSeries in
/-- **The ODE of `G = Σ a_d s^d`** as formal power series:
`(1 − 4s)G' − 2G = Σ C(2d,d)/(d+1) s^d`. -/
theorem a_ode :
    (1 - 4 * X) * d⁄dX (mk a) - 2 * mk a =
      mk (fun d => (centralBinom d : ℚ) / (d + 1)) := by
  have e : (1 - 4 * X) * d⁄dX (mk a) - 2 * mk a =
      d⁄dX (mk a) - C (4 : ℚ) * (X * d⁄dX (mk a)) - C (2 : ℚ) * mk a := by
    rw [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat C 4,
      show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2]
    ring
  rw [e]
  ext d
  rcases d with _ | d
  · have k := a_succ 0
    simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, coeff_mk, a_zero] at k ⊢
    push_cast at k ⊢
    linear_combination k
  · have k := a_succ (d + 1)
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_mk]
    push_cast at k ⊢
    linear_combination k

open PowerSeries in
/-- **The ODE of `K = Σ b_d s^d`**: `(1 − 4s)K' − 2K = Σ C(2d+2,d+1) s^d`. -/
theorem b_ode :
    (1 - 4 * X) * d⁄dX (mk b) - 2 * mk b =
      mk (fun d => (centralBinom (d + 1) : ℚ)) := by
  have e : (1 - 4 * X) * d⁄dX (mk b) - 2 * mk b =
      d⁄dX (mk b) - C (4 : ℚ) * (X * d⁄dX (mk b)) - C (2 : ℚ) * mk b := by
    rw [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat C 4,
      show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2]
    ring
  rw [e]
  ext d
  rcases d with _ | d
  · have k := b_succ 0
    simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, coeff_mk, b_zero] at k ⊢
    push_cast at k ⊢
    linear_combination k
  · have k := b_succ (d + 1)
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_mk]
    push_cast at k ⊢
    linear_combination k

/-! ### The closed forms: derivatives -/

section Deriv

open Real

/-- `s d/ds log s_A = 1/r` for `log s_A = log((1−r)/(1+r))`, `r = √(1−4s)`, `0 < s < 1/4`. -/
theorem hasDerivAt_logsA {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    HasDerivAt (fun t => Real.log ((1 - √(1 - 4 * t)) / (1 + √(1 - 4 * t))))
      (1 / (s * √(1 - 4 * s))) s := by
  have hpos : 0 < 1 - 4 * s := by linarith
  have hr : 0 < √(1 - 4 * s) := Real.sqrt_pos.mpr hpos
  have hr1 : √(1 - 4 * s) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hsq : √(1 - 4 * s) ^ 2 = 1 - 4 * s := Real.sq_sqrt hpos.le
  have hlin : HasDerivAt (fun t : ℝ => 1 - 4 * t) (-4) s := by
    simpa using (hasDerivAt_id s).const_mul 4 |>.const_sub 1
  have hsqrt : HasDerivAt (fun t => √(1 - 4 * t)) (-4 / (2 * √(1 - 4 * s))) s := by
    have := hlin.sqrt hpos.ne'
    simpa [div_eq_mul_inv, mul_comm] using this
  have hnum : HasDerivAt (fun t => 1 - √(1 - 4 * t)) (-(-4 / (2 * √(1 - 4 * s)))) s :=
    hsqrt.const_sub 1
  have hden : HasDerivAt (fun t => 1 + √(1 - 4 * t)) (-4 / (2 * √(1 - 4 * s))) s :=
    hsqrt.const_add 1
  have hdne : (1 + √(1 - 4 * s)) ≠ 0 := by positivity
  have hq := hnum.div hden hdne
  have hval : 0 < (1 - √(1 - 4 * s)) / (1 + √(1 - 4 * s)) := by
    apply _root_.div_pos <;> linarith
  have hl := hq.log hval.ne'
  simp only [Pi.div_apply] at hl
  convert hl using 1
  have hnne : (1 - √(1 - 4 * s)) ≠ 0 := by linarith
  generalize hR : √(1 - 4 * s) = r at *
  have hs : s = (1 - r ^ 2) / 4 := by linarith
  subst hs
  have hr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `s d/ds log(q_A/q) = (1−r)(r+4)/(2r²)` for `log(q_A/q) = 3 log(1+r) − 4 log r`. -/
theorem hasDerivAt_logqA {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    HasDerivAt (fun t => 3 * Real.log (1 + √(1 - 4 * t)) - 4 * Real.log (√(1 - 4 * t)))
      ((1 - √(1 - 4 * s)) * (√(1 - 4 * s) + 4) / (2 * √(1 - 4 * s) ^ 2) / s) s := by
  have hpos : 0 < 1 - 4 * s := by linarith
  have hr : 0 < √(1 - 4 * s) := Real.sqrt_pos.mpr hpos
  have hsq : √(1 - 4 * s) ^ 2 = 1 - 4 * s := Real.sq_sqrt hpos.le
  have hlin : HasDerivAt (fun t : ℝ => 1 - 4 * t) (-4) s := by
    simpa using (hasDerivAt_id s).const_mul 4 |>.const_sub 1
  have hsqrt : HasDerivAt (fun t => √(1 - 4 * t)) (-4 / (2 * √(1 - 4 * s))) s := by
    have := hlin.sqrt hpos.ne'
    simpa [div_eq_mul_inv, mul_comm] using this
  have hden : HasDerivAt (fun t => 1 + √(1 - 4 * t)) (-4 / (2 * √(1 - 4 * s))) s :=
    hsqrt.const_add 1
  have h1p : (1 + √(1 - 4 * s)) ≠ 0 := by positivity
  have hA := (hden.log h1p).const_mul 3
  have hB := (hsqrt.log hr.ne').const_mul 4
  convert hA.sub hB using 1
  have hsne : s ≠ 0 := h0.ne'
  generalize hR : √(1 - 4 * s) = r at *
  have hs : s = (1 - r ^ 2) / 4 := by linarith
  subst hs
  have hr1 : (1 - r ^ 2) ≠ 0 := by
    intro h; apply hsne; rw [h]; ring
  field_simp
  ring

end Deriv

/-! ### The inverse mirror map and the unit disc -/

/-- **Inverse mirror map, `s`**: with `s_A = (1−r)/(1+r)`, `s_A/(1+s_A)² = (1−r²)/4`. -/
theorem inv_mirror_s {K : Type*} [Field K] [CharZero K] (r : K) (h : 1 + r ≠ 0) :
    ((1 - r) / (1 + r)) / (1 + (1 - r) / (1 + r)) ^ 2 = (1 - r ^ 2) / 4 := by
  have h2 : (1 + r) + (1 - r) = (2 : K) := by ring
  field_simp
  rw [show (1 + r + (1 - r)) = (2 : K) by ring]
  ring

/-- **Inverse mirror map, `q`**: `(1−s_A)⁴/(1+s_A) = 8r⁴/(1+r)³`, so `q = q_A(1−s_A)⁴/(1+s_A)`. -/
theorem inv_mirror_q {K : Type*} [Field K] [CharZero K] (r : K) (h : 1 + r ≠ 0) :
    (1 - (1 - r) / (1 + r)) ^ 4 / (1 + (1 - r) / (1 + r)) = 8 * r ^ 4 / (1 + r) ^ 3 := by
  field_simp
  rw [show (1 + r - (1 - r)) = 2 * r by ring, show (1 + r + (1 - r)) = (2 : K) by ring]
  ring

/-- **The Koebe map on the unit disc.** For `|w| < 1` put `s = w/(1+w)²` and `u = (1−w)/(1+w)`.
Then `1 − 4s = u²` and `Re u > 0`; hence `s` is not a real number `≥ 1/4`. So the inverse
mirror map `s_A ↦ s` sends the unit disc into `ℂ ∖ [1/4, ∞)`, with `√(1−4s) = (1−s_A)/(1+s_A)`
(the root of positive real part). -/
theorem koebe_slit (w : ℂ) (hw : ‖w‖ < 1) :
    1 - 4 * (w / (1 + w) ^ 2) = ((1 - w) / (1 + w)) ^ 2 ∧ 0 < ((1 - w) / (1 + w)).re ∧
      ¬ ((w / (1 + w) ^ 2).im = 0 ∧ 1 / 4 ≤ (w / (1 + w) ^ 2).re) := by
  have h1w : 1 + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this] at hw; simp at hw
  have hid : 1 - 4 * (w / (1 + w) ^ 2) = ((1 - w) / (1 + w)) ^ 2 := by
    field_simp; ring
  have hre : 0 < ((1 - w) / (1 + w)).re := by
    rw [Complex.div_re]
    have hn : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr h1w
    have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by
      have h2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      linarith
    have : (1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im = 1 - (w.re ^ 2 + w.im ^ 2) := by
      simp; ring
    rw [← add_div, this]
    apply _root_.div_pos _ hn
    linarith
  refine ⟨hid, hre, ?_⟩
  rintro ⟨him, hge⟩
  set u := (1 - w) / (1 + w) with hu
  have hsq_im : (u ^ 2).im = 0 := by
    rw [← hid]; simp [him]
  have hsq_re : (u ^ 2).re ≤ 0 := by
    rw [← hid]; simp; linarith
  rw [sq, Complex.mul_im] at hsq_im
  rw [sq, Complex.mul_re] at hsq_re
  have him0 : u.im = 0 := by
    have : u.re * u.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  rw [him0] at hsq_re
  nlinarith

/-! ### The `d₁ = 0` part of the quantum product -/

/-- **The Batyrev relation determines `H⋆H` at `q_A⁰`.** In the basis `x², xH` of `H⁴_amb`,
with `x⋆x = x²`, `x⋆H = xH`, `H⋆H = A x² + (1+B) xH`, `D_s = J_q x + J_s H`,
`J_q = (1−r)(r+4)/(2r²)`, `J_s = 1/r`, `s = (1−r²)/4`, `s_A = (1−r)/(1+r)` and
`A = 6s_A/(1−s_A)`, `B = −4s_A/(1−s_A)`, both components of
`D_s⋆D_s − D_s⋆x − s(x + 2D_s)⋆(x + 2D_s)` vanish. -/
theorem batyrev_HH {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ≠ 0) (h1 : 1 + r ≠ 0) :
    let s := (1 - r ^ 2) / 4
    let sA := (1 - r) / (1 + r)
    let Jq := (1 - r) * (r + 4) / (2 * r ^ 2)
    let Js := 1 / r
    let A := 6 * sA / (1 - sA)
    let B := -4 * sA / (1 - sA)
    -- x² component
    (Jq ^ 2 + Js ^ 2 * A) - Jq - s * (1 + 4 * Jq + 4 * (Jq ^ 2 + Js ^ 2 * A)) = 0 ∧
    -- xH component
    (2 * Jq * Js + Js ^ 2 * (1 + B)) - Js - s * (4 * Js + 4 * (2 * Jq * Js + Js ^ 2 * (1 + B)))
      = 0 := by
  intro s sA Jq Js A B
  have h1s : 1 - sA = 2 * r / (1 + r) := by
    simp only [sA]; field_simp; ring
  have h1s' : 1 - sA ≠ 0 := by
    rw [h1s]; exact div_ne_zero (mul_ne_zero two_ne_zero hr) h1
  have hA : A = 3 * (1 - r) / r := by
    simp only [A]; rw [h1s]; simp only [sA]; field_simp; ring
  have hB : B = -2 * (1 - r) / r := by
    simp only [B]; rw [h1s]; simp only [sA]; field_simp; ring
  rw [hA, hB]
  simp only [s, Jq, Js]
  constructor <;> (field_simp; ring)

/-! ### The Kähler bound -/

/-- `q₀ = 8r⁴/(1+r)³`, `r = √(1−4s) ∈ (0, 1)`. -/
noncomputable def q0 (r : ℝ) : ℝ := 8 * r ^ 4 / (1 + r) ^ 3

theorem q0_pos {r : ℝ} (hr : 0 < r) : 0 < q0 r := by unfold q0; positivity

theorem q0_lt_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : q0 r < 1 := by
  unfold q0
  rw [div_lt_one (by positivity)]
  nlinarith [pow_pos hr 2, pow_pos hr 3, pow_pos hr 4, mul_pos hr hr]

/-- `q₀` increases with `r`, i.e. decreases with `s`, from `1` (`s → 0`) to `0` (`s → 1/4`). -/
theorem q0_strictMonoOn : StrictMonoOn q0 (Set.Ioi 0) := by
  intro r1 h1 r2 h2 h12
  simp only [Set.mem_Ioi] at h1 h2
  unfold q0
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- 8 r1⁴ (1+r2)³ < 8 r2⁴ (1+r1)³ : (r1/(1+r1))³ r1 < (r2/(1+r2))³ r2
  have hmono : r1 * (1 + r2) < r2 * (1 + r1) := by nlinarith
  have hpos1 : 0 < r1 * (1 + r2) := by positivity
  have e3 : (r1 * (1 + r2)) ^ 3 < (r2 * (1 + r1)) ^ 3 :=
    pow_lt_pow_left₀ hmono hpos1.le (by norm_num)
  nlinarith [pow_pos h1 3, pow_pos h2 3, pow_pos (add_pos one_pos h1) 3,
    pow_pos (add_pos one_pos h2) 3, mul_pos (pow_pos h1 3) (pow_pos (add_pos one_pos h2) 3)]

/-- **The Kähler condition**: `q_A = q(1+r)³/(8r⁴) < 1` iff `q < q₀`. -/
theorem kahler_iff {q r : ℝ} (hr : 0 < r) :
    q * ((1 + r) ^ 3 / (8 * r ^ 4)) < 1 ↔ q < q0 r := by
  unfold q0
  have hp : 0 < (1 + r) ^ 3 / (8 * r ^ 4) := by positivity
  rw [← lt_div_iff₀ hp, one_div_div]

/-- **The plane blow-up**: `−𝐭 = −f log q − H log(σq²)` is Kähler iff `q < 1` and `σq² < 1`;
for `σ < 1` and `q > 0` this is `q < 1`. -/
theorem plane_kahler_iff {q σ : ℝ} (hq : 0 < q) (hσ1 : σ < 1) :
    (q < 1 ∧ σ * q ^ 2 < 1) ↔ q < 1 := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have : q ^ 2 < 1 := by nlinarith
    nlinarith

/-! ### Uniqueness, the Koebe step and the Kähler bound -/

/-- **Uniqueness of `(A, B)`.** The two components of the Batyrev relation are affine in
`(A, B)`, each with coefficient `(1 − 4s)J_s² = 1`; so `A = 6s_A/(1−s_A)`, `B = −4s_A/(1−s_A)`
is the only solution. -/
theorem batyrev_HH_unique {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ≠ 0)
    (h1 : 1 + r ≠ 0) (A' B' : K)
    (hA' : ((1 - r) * (r + 4) / (2 * r ^ 2)) ^ 2 + (1 / r) ^ 2 * A' -
        (1 - r) * (r + 4) / (2 * r ^ 2) -
        (1 - r ^ 2) / 4 * (1 + 4 * ((1 - r) * (r + 4) / (2 * r ^ 2)) +
          4 * (((1 - r) * (r + 4) / (2 * r ^ 2)) ^ 2 + (1 / r) ^ 2 * A')) = 0)
    (hB' : (2 * ((1 - r) * (r + 4) / (2 * r ^ 2)) * (1 / r) + (1 / r) ^ 2 * (1 + B')) - 1 / r -
        (1 - r ^ 2) / 4 * (4 * (1 / r) + 4 * (2 * ((1 - r) * (r + 4) / (2 * r ^ 2)) * (1 / r) +
          (1 / r) ^ 2 * (1 + B'))) = 0) :
    A' = 6 * ((1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r)) ∧
      B' = -4 * ((1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r)) := by
  have e := batyrev_HH r hr h1
  dsimp only at e
  obtain ⟨e1, e2⟩ := e
  have hJ : (1 / r) ^ 2 - (1 - r ^ 2) / 4 * (4 * (1 / r) ^ 2) = 1 := by
    field_simp; ring
  constructor
  · linear_combination hA' - e1 - (A' - 6 * ((1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r))) * hJ
  · linear_combination hB' - e2 - (B' - -4 * ((1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r))) * hJ

/-- **Converse of `koebe_slit`.** If `Re r > 0` (the branch of `√(1−4s)` on
`ℂ ∖ [1/4, ∞)`), then `s_A = (1−r)/(1+r)` lies in the unit disc and `s_A/(1+s_A)² = (1−r²)/4`,
that is, `= s` when `r² = 1 − 4s`. -/
theorem koebe_converse (r : ℂ) (hr : 0 < r.re) :
    ‖(1 - r) / (1 + r)‖ < 1 ∧
      ((1 - r) / (1 + r)) / (1 + (1 - r) / (1 + r)) ^ 2 = (1 - r ^ 2) / 4 := by
  have h1 : 1 + r ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  refine ⟨?_, inv_mirror_s r h1⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr h1)]
  have hsq : ‖1 - r‖ ^ 2 < ‖1 + r‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Two square roots with positive real part coincide. -/
theorem eq_of_sq_eq_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (h : u ^ 2 = v ^ 2) :
    u = v := by
  have h0 : (u - v) * (u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h' | h'
  · exact sub_eq_zero.mp h'
  · exfalso
    have := congrArg Complex.re h'
    simp at this
    linarith

/-- **The Koebe map is injective on the unit disc.** -/
theorem koebe_injOn : Set.InjOn (fun w : ℂ => w / (1 + w) ^ 2) (Metric.ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  rw [mem_ball_zero_iff] at hw₁ hw₂
  obtain ⟨e₁, p₁, -⟩ := koebe_slit w₁ hw₁
  obtain ⟨e₂, p₂, -⟩ := koebe_slit w₂ hw₂
  simp only at h
  have hu : (1 - w₁) / (1 + w₁) = (1 - w₂) / (1 + w₂) :=
    eq_of_sq_eq_of_re_pos p₁ p₂ (by rw [← e₁, ← e₂, h])
  have n₁ : 1 + w₁ ≠ 0 := by
    intro h0; have : w₁ = -1 := by linear_combination h0
    rw [this] at hw₁; simp at hw₁
  have n₂ : 1 + w₂ ≠ 0 := by
    intro h0; have : w₂ = -1 := by linear_combination h0
    rw [this] at hw₂; simp at hw₂
  rw [div_eq_div_iff n₁ n₂] at hu
  linear_combination (-1 / 2 : ℂ) * hu

/-- **The Koebe map is onto `ℂ ∖ [1/4, ∞)`**: every `s` off the cut is `w/(1+w)²` for some
`|w| < 1`, namely `w = (1−u)/(1+u)` with `u = exp(log(1−4s)/2)`, the square root of `1 − 4s`
of positive real part. With `koebe_slit` and `koebe_injOn`, `s ↦ s_A` is a bijection of
`ℂ ∖ [1/4, ∞)` onto the unit disc. -/
theorem koebe_surj (s : ℂ) (hs : ¬ (s.im = 0 ∧ 1 / 4 ≤ s.re)) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ w / (1 + w) ^ 2 = s := by
  set z : ℂ := 1 - 4 * s with hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hs
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [hz] at hre him
    constructor <;> linarith
  have harg : Complex.arg z < Real.pi := by
    rw [Complex.arg_lt_pi_iff]
    by_contra hc
    simp only [not_or, not_le, ne_eq, not_not] at hc
    apply hs
    simp [hz] at hc
    constructor <;> linarith [hc.1, hc.2]
  set u : ℂ := Complex.exp (Complex.log z / 2) with hu
  have hu2 : u ^ 2 = z := by
    rw [hu, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz0]
  have hure : 0 < u.re := by
    rw [hu, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    have him : (Complex.log z / 2).im = Complex.arg z / 2 := by
      simp [Complex.log_im]
    rw [him]
    constructor <;> linarith [Complex.neg_pi_lt_arg z]
  obtain ⟨hw, he⟩ := koebe_converse u hure
  refine ⟨(1 - u) / (1 + u), hw, ?_⟩
  rw [he, hu2, hz]
  ring

/-- **`0 < s_A < 1`** on `0 < s < 1/4`. -/
theorem sA_mem_Ioo {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    0 < (1 - √(1 - 4 * s)) / (1 + √(1 - 4 * s)) ∧
      (1 - √(1 - 4 * s)) / (1 + √(1 - 4 * s)) < 1 := by
  have hpos : 0 < 1 - 4 * s := by linarith
  have hr : 0 < √(1 - 4 * s) := Real.sqrt_pos.mpr hpos
  have hr1 : √(1 - 4 * s) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  constructor
  · apply _root_.div_pos <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- `q₀` as a function of `s`: `q₀(s) = 8r⁴/(1+r)³`, `r = √(1−4s)`. -/
noncomputable def q0s (s : ℝ) : ℝ := q0 (√(1 - 4 * s))

/-- **`q₀` decreases strictly in `s`** on `s < 1/4`. -/
theorem q0s_strictAntiOn : StrictAntiOn q0s (Set.Iio (1 / 4)) := by
  intro s₁ h₁ s₂ h₂ h12
  simp only [Set.mem_Iio] at h₁ h₂
  unfold q0s
  apply q0_strictMonoOn
  · exact Real.sqrt_pos.mpr (by linarith)
  · exact Real.sqrt_pos.mpr (by linarith)
  · exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- The endpoint values: `q₀(0) = 1` and `q₀(1/4) = 0`; with `q0s_strictAntiOn`, `q₀` decreases
from `1` to `0` on `[0, 1/4]`, and `0 < q₀ < 1` on `(0, 1/4)`. -/
theorem q0s_zero : q0s 0 = 1 := by
  simp [q0s, q0]; norm_num

theorem q0s_quarter : q0s (1 / 4) = 0 := by
  simp [q0s, q0]

theorem q0s_mem_Ioo {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : 0 < q0s s ∧ q0s s < 1 := by
  have hpos : 0 < 1 - 4 * s := by linarith
  have hr : 0 < √(1 - 4 * s) := Real.sqrt_pos.mpr hpos
  have hr1 : √(1 - 4 * s) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  exact ⟨q0_pos hr, q0_lt_one hr hr1⟩

end K3Atoms.BlowupPointConvergence
