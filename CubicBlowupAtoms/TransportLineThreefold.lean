/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.Transport
public import CubicBlowupAtoms.BlowupLineThreefold

/-!
# Complex parameters for the line blow-up of a cubic threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up",
§`sec:blowup-complex`: Lemma `tr:lem:bly-complex`, Corollaries `tr:cor:complex-Y`, `tr:cor:tau0-Y`
and Remark `tr:rem:bly-complex`, the extension of `tr:cor:complex` to `Ỹ = Bl_ℓ Y`
(`CubicBlowupAtoms.BlowupLineThreefold`) through Theorem `tr:thm:transport` and Proposition
`tr:prop:rigid` (`CubicBlowupAtoms.Transport`).

## Main results

**The exceptional set (`tr:lem:bly-complex`(1)).** `sigmaYo s = s(s + 4)(128s − 1)(27s² + 92s − 3)`;
`sigmaY_eq` (`Σ_{ℓY} = Σ°_{ℓY} ∪ {−3/4}`), `sigmaYo_eq_zero_iff_disc` (`Σ°_{ℓY}` is the zero set of
`s · P_s(0) · disc_λ P_s`); `eigen_distinct_iff` and `nodup_roots_iff` (`0` and the four roots of
`P_s` are pairwise distinct if and only if `sigmaYo s ≠ 0`; `PSpoly` is `P_s` as a polynomial),
`eigen_distinct_three_quarters`, `three_quarters_mem`;
`q2_factor`, `collision_set` (over `ℂ`, `Σ°_{ℓY} = {0, −4, 1/128, s_c, s_c'}`), `sc'_bounds`,
`collision_nodup`.

**The point `s = −3/4` (`tr:lem:bly-complex`(2), the polynomial identities).** `PS_three_quarters`
(`16 P_{−3/4}`), `PS_three_quarters_zero`, `disc_three_quarters`; `newton_edges` (the Newton points
of the annihilator give an edge of slope `0` of length `2` and an edge of slope `1` of length `4`);
`res_cert`, `rho_ne_zero_at_root`, `nu_eq` (the next order on the slope-`1` edge forces
`ν = −3/2`); `indicialY_eq`, `indicialY_eq_zero_iff`, `exponent_gap` (exponents `2/3` and `7/3`, gap
`5/3 ∉ ℤ`).

**The coefficient `b₂` (`tr:rem:bly-complex`(1)).** `b2_partial_fractions`, `b2_residue`
(`∂_s log b₂` has residue `1` at `−3/4`); `b2_vanishes`, `b2_simple_zero` (a nonzero holomorphic
solution of `3s(4s + 3) f′ = 2(2s − 3) f` has a simple zero at `−3/4`); `eq_zero_of_punctured` (a
continuous function that vanishes off a point vanishes at it, the uniformity step of
`tr:lem:bly-complex`(3)).

**The period (`tr:cor:complex-Y`(2)).** `PsiR`, `zeta3`, `rigidRatio_PsiR` (`μ = 5 + ζ₃`);
`LineYPeriod` (the analytic inputs); `LineYPeriod.homog`, `LineYPeriod.ne_zero`,
`LineYPeriod.ratio`, `LineYPeriod.det_pos`, `LineYPeriod.cube_const` (`ρ Π(ρ)³` is constant),
`LineYPeriod.closed_form` (`Π(ρ) = (ρ₀/ρ)^{1/3} Π(ρ₀)` for the branch that is `1` at `ρ₀`).

**The corollary.** `cor_complex_lineY` (`tr:cor:complex-Y`(1), (2): the instance of
`Transport.cor_complex_line`; (E3) at the base point is derived, not assumed), `e3_everywhere`
(`P̃⁺ = P̃`); `lineY_rotate` (reduction to `q = 1`, weight `k = 1`); `lineY_kahler` (part (3));
`sigma_of_orthogonal`, `sigmaInv_of_orthogonal`, `sigma_sq_of_orthogonal`, `seqII_eq_swap`,
`orthogonal_pair` (part (4), on classes); `coords_inverse`, `cor_tau0_lineY`,
`cor_tau0_window_lineY`, `kahler_near_one` (`tr:cor:tau0-Y`).

## What stays a hypothesis

* Everything listed in `CubicBlowupAtoms.Transport` (facts (i)–(iv), `WallTransport`, `PeriodLimit`,
  `EntryInputs`, the model of `P̃_{ℓY}` by a preconnected open subset of `ℂ`).
* `lem:bly-zero`(2)–(4) near one real point: the fields `homogeneity`, `equivariance`, `base_ne`
  of `LineYPeriod`.
* The computer algebra of `tr:lem:bly-complex`(2) itself (the module `M₆`, the cyclic determinant,
  the annihilator and its coefficients, the rank of `c₁⋆ + 2s`): only the polynomial identities
  that the proof reads off are checked. The ODE for `b₂` is taken from that computation.
* The parametric Hukuhara–Turrittin step of `tr:lem:bly-complex`(3) and the side condition
  of `tr:cor:complex-Y`(4) (no root of `P_s` on the imaginary axis for `|s − 1/128| ≤ ρ_×`).
* The categorical statement that the transposition of a completely orthogonal pair is a mutation
  with identity functor; only its effect on classes is formalized.
-/

@[expose] public section

namespace K3Atoms.TransportLineThreefold

open K3Atoms.BlowupLineThreefold

/-! ### The exceptional set -/

section Collision

/-- `s(s + 4)(128s − 1)(27s² + 92s − 3)`, whose zeros form `Σ°_{ℓY}`. -/
def sigmaYo {R : Type*} [CommRing R] (s : R) : R := s * (s + 4) * (128 * s - 1) * q2 s

/-- **`Σ_{ℓY} = Σ°_{ℓY} ∪ {−3/4}`.**

Follow-on paper: tr:lem:bly-complex -/
theorem sigmaY_eq {R : Type*} [CommRing R] (s : R) : sigmaY s = (4 * s + 3) * sigmaYo s := by
  simp only [sigmaY, sigmaYo]; ring

variable {K : Type*} [Field K] [CharZero K]

/-- **`Σ°_{ℓY}` is the zero set of `s · P_s(0) · disc_λ P_s`.**

Follow-on paper: tr:lem:bly-complex(1) -/
theorem sigmaYo_eq_zero_iff_disc (s : K) : sigmaYo s = 0 ↔ s * PS s 0 * discY s = 0 := by
  have e : s * PS s 0 * discY s =
      6912 * (s ^ 4 * (s + 4) * (128 * s - 1) ^ 2 * q2 s ^ 3) := by
    simp only [PS, discY]; ring
  rw [e]
  simp [sigmaYo, mul_eq_zero, pow_eq_zero_iff, or_assoc]

/-- `λ P_s(λ)`: its roots, `0` and the roots of `P_s`, are the eigenvalues of `c₁⋆ + 2s` on
`H^•_amb`. -/
def eigY {R : Type*} [CommRing R] (s l : R) : R := l * PS s l

/-- `∂_λ (λ P_s(λ))`. -/
def dEigY {R : Type*} [CommRing R] (s l : R) : R := PS s l + l * dPS s l

/-- `dPS` vanishes at the double root of `P_{1/128}`. -/
theorem dPS_crossing : dPS (1 / 128 : K) (-27 / 32) = 0 := by norm_num [dPS]

/-- **The eigenvalues are pairwise distinct off `Σ°_{ℓY}`, and only there.** No `λ` is a common zero
of `λ P_s(λ)` and its derivative if and only if `s(s + 4)(128s − 1)(27s² + 92s − 3) ≠ 0`. At the
points of `Σ°_{ℓY}` the double zero is explicit: `λ = 0` at `s = 0, −4`, `λ = −27/32` at `1/128`,
`λ = −(s + 3)/2` at the roots of `27s² + 92s − 3`.

Follow-on paper: tr:lem:bly-complex(1) -/
theorem eigen_distinct_iff (s : K) :
    (∀ l : K, ¬ (eigY s l = 0 ∧ dEigY s l = 0)) ↔ sigmaYo s ≠ 0 := by
  constructor
  · intro h hs
    simp only [sigmaYo, mul_eq_zero] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · apply h 0; subst hs; simp [eigY, dEigY, PS]
    · apply h 0
      have : s = -4 := by linear_combination hs
      subst this; norm_num [eigY, dEigY, PS]
    · apply h (-27 / 32)
      have : s = 1 / 128 := by linear_combination hs / 128
      subst this
      have e := dPS_crossing (K := K)
      norm_num [eigY, dEigY, PS] at e ⊢
      norm_num [dPS] at e ⊢
    · apply h (-(s + 3) / 2)
      obtain ⟨h1, h2, -⟩ := cusp_PS hs
      exact ⟨by rw [eigY, h1, mul_zero], by rw [dEigY, h1, h2, mul_zero, add_zero]⟩
  · intro hs l ⟨h1, h2⟩
    simp only [sigmaYo, mul_ne_zero_iff] at hs
    obtain ⟨⟨⟨hs0, hs4⟩, h128⟩, hq⟩ := hs
    by_cases hl : l = 0
    · subst hl
      simp only [dEigY, zero_mul, add_zero, PS_at_zero] at h2
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs0) hs4 h2
    · have hP : PS s l = 0 := (mul_eq_zero.mp h1).resolve_left hl
      have hd : dPS s l = 0 := by
        simp only [dEigY, hP, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_left hl
      have hD : discY s ≠ 0 := by
        simp only [discY]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
          (pow_ne_zero 2 h128)) (pow_ne_zero 3 hq)
      exact simple_roots hD hP hd

open Polynomial in
/-- `P_s` as a polynomial in `λ`. -/
noncomputable def PSpoly (s : K) : K[X] :=
  X ^ 4 + C (2 - 12 * s) * X ^ 3 + C (48 * s ^ 2 - 142 * s + 1) * X ^ 2 -
    C (2 * s * (32 * s ^ 2 + 164 * s + 117)) * X - C (27 * s * (s + 4))

omit [CharZero K] in
open Polynomial in
theorem eval_PSpoly (s l : K) : (PSpoly s).eval l = PS s l := by
  simp [PSpoly, PS]

omit [CharZero K] in
open Polynomial in
theorem eval_X_mul_PSpoly (s l : K) : (X * PSpoly s).eval l = eigY s l := by
  simp [eigY, eval_PSpoly]

omit [CharZero K] in
open Polynomial in
theorem eval_derivative_X_mul_PSpoly (s l : K) :
    (derivative (X * PSpoly s)).eval l = dEigY s l := by
  simp [PSpoly, dEigY, PS, dPS, derivative_mul, derivative_pow]
  left; ring

open Polynomial in
theorem X_mul_PSpoly_ne_zero (s : K) : X * PSpoly s ≠ 0 := by
  intro h
  have h5 := congrArg (fun p : K[X] ↦ p.coeff (4 + 1)) h
  simp only [coeff_X_mul, coeff_zero, PSpoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at h5
  norm_num at h5

open Polynomial in
/-- **`tr:lem:bly-complex`(1), polynomial form:** the roots of `λ P_s(λ)`, counted with
multiplicity, are pairwise distinct if and only if `s ∉ Σ°_{ℓY}`. Over `ℂ` these are the five
eigenvalues of `c₁⋆ + 2s` on `H^•_amb`.

Follow-on paper: tr:lem:bly-complex(1) -/
theorem nodup_roots_iff (s : K) : (X * PSpoly s).roots.Nodup ↔ sigmaYo s ≠ 0 := by
  classical
  rw [← eigen_distinct_iff, Multiset.nodup_iff_count_le_one]
  refine forall_congr' fun l ↦ ?_
  rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot (X_mul_PSpoly_ne_zero s),
    IsRoot.def, IsRoot.def, eval_X_mul_PSpoly, eval_derivative_X_mul_PSpoly]

/-- **At `s = −3/4` the five eigenvalues are distinct.**

Follow-on paper: tr:lem:bly-complex(1), (2) -/
theorem eigen_distinct_three_quarters : sigmaYo (-3 / 4 : K) ≠ 0 := by
  norm_num [sigmaYo, q2]

/-- `−3/4 ∈ Σ_{ℓY} ∖ Σ°_{ℓY}`. -/
theorem three_quarters_mem : sigmaY (-3 / 4 : K) = 0 ∧ sigmaYo (-3 / 4 : K) ≠ 0 :=
  ⟨by norm_num [sigmaY], eigen_distinct_three_quarters⟩

/-- `s_c' = −(13√13 + 46)/27`, the negative root of `27s² + 92s − 3`. -/
noncomputable def sc' : ℝ := -(13 * Real.sqrt 13 + 46) / 27

/-- **`27s² + 92s − 3 = 27(s − s_c)(s − s_c')`.**

Follow-on paper: tr:lem:bly-complex -/
theorem q2_factor (s : ℂ) : q2 s = 27 * (s - (sc : ℂ)) * (s - (sc' : ℂ)) := by
  have h : ((Real.sqrt 13 : ℝ) : ℂ) ^ 2 = 13 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [q2, sc, sc']
  push_cast
  linear_combination (169 / 27 : ℂ) * h

/-- **`Σ°_{ℓY}` over `ℂ`:** `{0, −4, 1/128, s_c, s_c'}`.

Follow-on paper: tr:lem:bly-complex -/
theorem collision_set :
    {s : ℂ | sigmaYo s = 0} = {0, -4, 1 / 128, (sc : ℂ), (sc' : ℂ)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, sigmaYo, q2_factor,
    mul_eq_zero, sub_eq_zero, or_assoc]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h / 128)))
    · norm_num at h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h]; ring))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **Bounds for `s_c'`:** `−3.4397099 < s_c' < −3.4397098`.

Follow-on paper: tr:lem:bly-complex -/
theorem sc'_bounds : (-34397099 / 10000000 : ℝ) < sc' ∧ sc' < -34397098 / 10000000 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  constructor
  · simp only [sc']; nlinarith [h, h0]
  · simp only [sc']; nlinarith [h, h0]

/-- **The five points of `Σ°_{ℓY}` are distinct**, and `−3/4` is none of them.

Follow-on paper: tr:lem:bly-complex -/
theorem collision_nodup : [0, -4, 1 / 128, sc, sc', -3 / 4].Nodup := by
  obtain ⟨a1, a2⟩ := sc_bounds
  obtain ⟨b1, b2⟩ := sc'_bounds
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true]
  repeat' constructor
  all_goals intro h
  all_goals first | exact h.elim | linarith

end Collision

/-! ### The point `s = −3/4` -/

section ThreeQuarters

variable {K : Type*} [Field K] [CharZero K]

/-- **`16 P_{−3/4}(λ) = 16λ⁴ + 176λ³ + 2152λ² + 288λ + 1053`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem PS_three_quarters (l : K) :
    16 * PS (-3 / 4) l = 16 * l ^ 4 + 176 * l ^ 3 + 2152 * l ^ 2 + 288 * l + 1053 := by
  simp only [PS]; ring

/-- **`P_{−3/4}(0) = 1053/16 ≠ 0`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem PS_three_quarters_zero : PS (-3 / 4 : K) 0 = 1053 / 16 := by norm_num [PS]

/-- **`disc_λ P_{−3/4} = 63603003937149/256 ≠ 0`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem disc_three_quarters : discY (-3 / 4 : K) = 63603003937149 / 256 := by
  norm_num [discY, q2]

/-- The degrees `deg_w p_k` of the coefficients of the annihilator at `s = −3/4`. -/
def newtonY : Fin 7 → ℕ := ![7, 7, 7, 6, 5, 4, 3]

/-- **The Newton polygon at `s = −3/4`:** `deg p_k` is maximal (`= 7`) exactly for `k ≤ 2` (the
edge of slope `0`, of length `2`, the rank of the zero block) and `k + deg p_k` is maximal
(`= 9`) exactly for `k ≥ 2` (the edge of slope `1`, of length `4`, the number of roots of
`P_{−3/4}`): the edge polynomial of slope `1` is `c²` times a quartic.

Follow-on paper: tr:lem:bly-complex(2) -/
theorem newton_edges :
    (∀ k : Fin 7, newtonY k ≤ 7 ∧ (newtonY k = 7 ↔ k.val ≤ 2)) ∧
      ∀ k : Fin 7, k.val + newtonY k ≤ 9 ∧ (k.val + newtonY k = 9 ↔ 2 ≤ k.val) := by
  decide

/-- `ρ(c) = 2368c³ + 22808c² + 1044c + 11583`, the next order on the slope-`1` edge. -/
def rhoY (c : K) : K := 2368 * c ^ 3 + 22808 * c ^ 2 + 1044 * c + 11583

/-- Bézout cofactor of `P_{−3/4}(−c)`. -/
def resA (c : K) : K :=
  1186876586694574080 * c ^ 2 + 11275335384713501184 * c - 1584003404909081664

/-- Bézout cofactor of `ρ`. -/
def resB (c : K) : K :=
  -501214774786560 * c ^ 3 + 5579397657203832 * c ^ 2 - 67885912928332116 * c +
    15088561450239591

/-- **`Res_c(P_{−3/4}(−c), ρ) = 70523583192546245541 = 3¹⁶·13²·97²·101³`**, as a Bézout identity.

Follow-on paper: tr:lem:bly-complex(2) -/
theorem res_cert (c : K) :
    resA c * PS (-3 / 4) (-c) + resB c * rhoY c = 70523583192546245541 := by
  simp only [resA, resB, PS, rhoY]; ring

/-- **`ρ` does not vanish at the roots of `P_{−3/4}(−c)`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem rho_ne_zero_at_root {c : K} (hc : PS (-3 / 4) (-c) = 0) : rhoY c ≠ 0 := by
  intro h
  have := res_cert c
  rw [hc, h] at this
  norm_num at this

/-- **`ν = −3/2`:** `(2ν + 3) ρ(c) = 0` at a root `c` forces `ν = −3/2`, so the exponential
solutions are `e^{−u/z} z^{3/2}(1 + O(z))`.

Follow-on paper: tr:lem:bly-complex(2) -/
theorem nu_eq {c ν : K} (hc : PS (-3 / 4) (-c) = 0) (h : (2 * ν + 3) * rhoY c = 0) :
    ν = -3 / 2 := by
  have := (mul_eq_zero.mp h).resolve_right (rho_ne_zero_at_root hc)
  linear_combination this / 2

/-- The slope-`0` indicial polynomial `Σ_{k ≤ 2} lc(p_k) (−a)^k` from the leading coefficients
`6·47460439845`, `3·183061696545`, `183061696545`. -/
def indicialY (a : K) : K :=
  6 * 47460439845 + 3 * 183061696545 * (-a) + 183061696545 * (-a) ^ 2

omit [CharZero K] in
/-- **`indicialY a = 20340188505 (3a − 2)(3a − 7)`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem indicialY_eq (a : K) : indicialY a = 20340188505 * ((3 * a - 2) * (3 * a - 7)) := by
  simp only [indicialY]; ring

/-- **The exponents of the zero block at `s = −3/4` are `2/3` and `7/3`.**

Follow-on paper: tr:lem:bly-complex(2) -/
theorem indicialY_eq_zero_iff (a : K) : indicialY a = 0 ↔ a = 2 / 3 ∨ a = 7 / 3 := by
  rw [indicialY_eq]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro (h | h)
    · left; linear_combination h / 3
    · right; linear_combination h / 3
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring

/-- **No logarithm:** the exponents differ by `5/3 ∉ ℤ`.

Follow-on paper: tr:lem:bly-complex(2) -/
theorem exponent_gap : (7 / 3 : ℚ) - 2 / 3 = 5 / 3 ∧ ∀ n : ℤ, (n : ℚ) ≠ 5 / 3 := by
  refine ⟨by norm_num, fun n h ↦ ?_⟩
  have : (3 * n : ℚ) = 5 := by rw [h]; norm_num
  have : 3 * n = 5 := by exact_mod_cast this
  omega

end ThreeQuarters

/-! ### The coefficient `b₂` -/

section B2

open Complex Topology Filter Set

/-- **Partial fractions:** `2(2s − 3)/(3s(4s + 3)) = −2/(3s) + 1/(s + 3/4)`.

Follow-on paper: tr:rem:bly-complex(1) -/
theorem b2_partial_fractions {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ -3 / 4) :
    2 * (2 * s - 3) / (3 * s * (4 * s + 3)) = -2 / (3 * s) + 1 / (s + 3 / 4) := by
  have h1' : s + 3 / 4 ≠ 0 := fun h ↦ h1 (by linear_combination h)
  have h2 : 4 * s + 3 ≠ 0 := fun h ↦ h1 (by linear_combination h / 4)
  have h3 : 3 * s ≠ 0 := mul_ne_zero three_ne_zero h0
  rw [div_add_div _ _ h3 h1', div_eq_div_iff (mul_ne_zero h3 h2) (mul_ne_zero h3 h1')]
  ring

/-- **Residue `1`:** `(s + 3/4) · 2(2s − 3)/(3s(4s + 3)) → 1` as `s → −3/4`.

Follow-on paper: tr:rem:bly-complex(1) -/
theorem b2_residue :
    Tendsto (fun s : ℂ ↦ (s + 3 / 4) * (2 * (2 * s - 3) / (3 * s * (4 * s + 3))))
      (𝓝[≠] (-3 / 4)) (𝓝 1) := by
  have hn : ContinuousAt (fun s : ℂ ↦ -2 * (s + 3 / 4)) (-3 / 4) := by fun_prop
  have hd : ContinuousAt (fun s : ℂ ↦ 3 * s) (-3 / 4) := by fun_prop
  have hd0 : (3 : ℂ) * (-3 / 4) ≠ 0 := by norm_num
  have hc : ContinuousAt (fun s : ℂ ↦ -2 * (s + 3 / 4) / (3 * s) + 1) (-3 / 4) :=
    (hn.div hd hd0).add continuousAt_const
  have hv : (fun s : ℂ ↦ -2 * (s + 3 / 4) / (3 * s) + 1) (-3 / 4) = 1 := by norm_num
  have h : Tendsto (fun s : ℂ ↦ -2 * (s + 3 / 4) / (3 * s) + 1) (𝓝 (-3 / 4)) (𝓝 1) := by
    convert hc.tendsto using 2
    norm_num
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  have h0 : ∀ᶠ s in 𝓝[≠] (-3 / 4 : ℂ), s ≠ 0 :=
    nhdsWithin_le_nhds (eventually_ne_nhds (by norm_num))
  filter_upwards [h0, self_mem_nhdsWithin] with s hs0 hs1
  have hs1' : s ≠ -3 / 4 := hs1
  rw [b2_partial_fractions hs0 hs1']
  have h1' : s + 3 / 4 ≠ 0 := fun h ↦ hs1' (by linear_combination h)
  rw [show (s + 3 / 4) * (-2 / (3 * s) + 1 / (s + 3 / 4)) = (s + 3 / 4) * (-2 / (3 * s)) + 1 by
    rw [mul_add, mul_one_div_cancel h1']]
  ring

/-- **A function that vanishes off a point vanishes at it** (the uniformity step of
`tr:lem:bly-complex`(3)).

Follow-on paper: tr:lem:bly-complex(3) -/
theorem eq_zero_of_punctured {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {c : ℂ}
    (hf : ContinuousAt f c) (h : ∀ᶠ z in 𝓝[≠] c, f z = 0) : f c = 0 :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ hz ↦ hz.symm))

/-- **`b₂` vanishes at `−3/4`:** a solution of `3s(4s + 3) f′ = 2(2s − 3) f` at `s = −3/4`.

Follow-on paper: tr:rem:bly-complex(1) -/
theorem b2_vanishes {f : ℂ → ℂ}
    (h : 3 * (-3 / 4) * (4 * (-3 / 4) + 3) * deriv f (-3 / 4) = 2 * (2 * (-3 / 4) - 3) * f (-3 / 4)) :
    f (-3 / 4) = 0 := by
  have e1 : (2 * (2 * (-3 / 4 : ℂ) - 3)) = -9 := by norm_num
  have e2 : (3 * (-3 / 4 : ℂ) * (4 * (-3 / 4) + 3)) = 0 := by norm_num
  rw [e1, e2, zero_mul] at h
  linear_combination h / 9

/-- **`b₂` has a simple zero at `−3/4`.** On a preconnected open `U ∌ 0` containing `−3/4`, a
holomorphic solution of `3s(4s + 3) f′ = 2(2s − 3) f` that is not identically zero vanishes at
`−3/4` with `f′(−3/4) ≠ 0`. Proof: `f = (s + 3/4) g` with `g = dslope f (−3/4)`, `3s g′ = −2g`, so
`g` has no zero (`tr:prop:rigid`(3), first case).

Follow-on paper: tr:rem:bly-complex(1) -/
theorem b2_simple_zero {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (h0 : ∀ s ∈ U, s ≠ 0) (hc : (-3 / 4 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hode : ∀ s ∈ U, 3 * s * (4 * s + 3) * deriv f s = 2 * (2 * s - 3) * f s)
    (hne : ∃ s ∈ U, f s ≠ 0) :
    f (-3 / 4) = 0 ∧ deriv f (-3 / 4) ≠ 0 := by
  set c : ℂ := -3 / 4 with hcdef
  have hfc : f c = 0 := b2_vanishes (hode c hc)
  refine ⟨hfc, ?_⟩
  set g := dslope f c with hg
  have hgan : AnalyticOnNhd ℂ g U := analyticOnNhd_dslope.mpr hf
  have hfg : ∀ s, f s = (s - c) * g s := fun s ↦ by
    have := sub_smul_dslope f c s
    rw [smul_eq_mul, hfc, sub_zero] at this
    exact this.symm
  have hfeq : f = fun s ↦ (s - c) * g s := funext hfg
  -- `3 s g′ = −2 g` off `c`
  have hderf : ∀ s ∈ U, deriv f s = g s + (s - c) * deriv g s := fun s hs ↦ by
    have hgd := (hgan s hs).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ (s - c) * g s) (1 * g s + (s - c) * deriv g s) s :=
      ((hasDerivAt_id' s).sub_const c).fun_mul hgd
    rw [hfeq, h2.deriv]; ring
  have hoff : ∀ s ∈ U, s ≠ c → 3 * s * deriv g s + 2 * g s = 0 := fun s hs hsc ↦ by
    have e := hode s hs
    rw [hderf s hs, hfg s] at e
    have hsc' : s - c ≠ 0 := sub_ne_zero.mpr hsc
    have e4 : 4 * s + 3 = 4 * (s - c) := by rw [hcdef]; ring
    rw [e4] at e
    have : (s - c) * (4 * (s - c) * (3 * s * deriv g s + 2 * g s)) = 0 := by
      rw [hcdef] at e ⊢; linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hsc'
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (mul_ne_zero (by norm_num) hsc')
      · exact h
  have hF : AnalyticOnNhd ℂ (fun s ↦ 3 * s * deriv g s + 2 * g s) U := fun s hs ↦
    ((analyticAt_const.mul analyticAt_id).mul (hgan.deriv s hs)).add
      (analyticAt_const.mul (hgan s hs))
  have hfreq : ∃ᶠ s in 𝓝[≠] c, 3 * s * deriv g s + 2 * g s = 0 := by
    have hUc : ∀ᶠ s in 𝓝[≠] c, s ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hc)
    exact (hUc.and self_mem_nhdsWithin).frequently.mono fun s ⟨hs, hsc⟩ ↦ hoff s hs hsc
  have hall := K3Atoms.Transport.relation_of_frequently hF hU' hc hfreq
  -- `g` has no zero
  obtain ⟨s₀, hs₀, hfs₀⟩ := hne
  have hgs₀ : g s₀ ≠ 0 := fun h ↦ hfs₀ (by rw [hfg s₀, h, mul_zero])
  have hgne := K3Atoms.Transport.ne_zero_of_linear_ode hU hU' (f := g)
    (c := fun s ↦ -2 / (3 * s)) (fun s hs ↦ by
      have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (h0 s hs)
      exact ((differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
        this).differentiableWithinAt)
    (fun s hs ↦ by
      have hd := (hgan s hs).differentiableAt.hasDerivAt
      convert hd using 1
      have e := hall hs
      simp only [Pi.zero_apply] at e
      have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (h0 s hs)
      show -2 / (3 * s) * g s = deriv g s
      rw [div_mul_eq_mul_div, div_eq_iff this]
      linear_combination -e)
    hs₀ hgs₀
  have := hgne c hc
  rwa [hg, dslope_same] at this

end B2

/-! ### The period -/

section Period

open Complex Topology Filter Set
open K3Atoms.Transport K3Atoms.EntryOpenScope

/-- `ζ₃ = e^{2πi/3}`. -/
noncomputable def zeta3 : ℂ := exp ((2 * Real.pi / 3 : ℝ) * I)

/-- The matrix of `Ψ = L_O ∘ (− ⊗ O(1))` on `K_num(Ku(Y))` in the basis `λ₁^Y, λ₂^Y` (columns
`Ψλ₁ = −5λ₁ + λ₂`, `Ψλ₂ = −21λ₁ + 4λ₂`); the same integer matrix as `BlowupThreefold.PsiM`. -/
def PsiR : Matrix (Fin 2) (Fin 2) ℝ := !![-5, -21; 1, 4]

/-- `det Ψ = 1`, `tr Ψ = −1`: the eigenvalues are `ζ₃`, `ζ₃²`. -/
theorem PsiR_det_trace : PsiR.det = 1 ∧ PsiR.trace = -1 := by
  constructor
  · simp [PsiR, Matrix.det_fin_two]; norm_num
  · simp [PsiR, Matrix.trace, Fin.sum_univ_two]; norm_num

theorem zeta3_im_pos : 0 < zeta3.im := by
  rw [zeta3, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

theorem zeta3_im_ne_zero : zeta3.im ≠ 0 := zeta3_im_pos.ne'

/-- **`μ = 5 + ζ₃`:** the ratio forced by `Π ∘ Ψ = ζ₃ Π` (`lem:bly-zero`(3), (4)).

Follow-on paper: tr:cor:complex-Y(2), lem:bly-zero(4) -/
theorem rigidRatio_PsiR : rigidRatio PsiR zeta3 = 5 + zeta3 := by
  simp [rigidRatio, PsiR]
  ring

/-- `Π(λ₂) = (5 + ζ₃) Π(λ₁)` satisfies the equivariance. -/
theorem eigenRel_PsiR (a : ℂ) : EigenRel PsiR zeta3 a ((5 + zeta3) * a) := by
  have hz : zeta3 ^ 3 = 1 := by
    rw [zeta3, ← Complex.exp_natCast_mul]
    rw [show ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * I) = 2 * Real.pi * I by
      push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hz1 : zeta3 ≠ 1 := fun h ↦ by
    have := zeta3_im_pos; rw [h] at this; simp at this
  have hsum : 1 + zeta3 + zeta3 ^ 2 = 0 := by
    have : (zeta3 - 1) * (1 + zeta3 + zeta3 ^ 2) = 0 := by linear_combination hz
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz1)
  simp only [EigenRel, PsiR]
  simp
  constructor
  · ring
  · linear_combination (-a) * hsum

/-- **The analytic inputs of `tr:cor:complex-Y`(2).** `U` models `P̃_{ℓY}` (a preconnected open set
of parameters avoiding `0 ∈ Σ°_{ℓY}`), `a = Π(λ₁^Y)`, `b = Π(λ₂^Y)` (fact (iv): `PeriodData`), and
near the real base point `ρ₀`: `Π ∘ Ψ = ζ₃ Π` (`lem:bly-zero`(3)), `ϑ_ρ Π = −Π/3`
(`lem:bly-zero`(2)) and `Π(λ₁) ≠ 0` (`lem:bly-zero`(4)). -/
structure LineYPeriod (U : Set ℂ) (a b : ℂ → ℂ) (ρ₀ : ℂ) : Prop where
  data : PeriodData U a b
  avoid_zero : ∀ s ∈ U, s ≠ 0
  base_mem : ρ₀ ∈ U
  equivariance : ∃ᶠ z in 𝓝[≠] ρ₀, EigenRel PsiR zeta3 (a z) (b z)
  homogeneity : ∃ᶠ s in 𝓝[≠] ρ₀, s * deriv a s = -a s / 3
  base_ne : a ρ₀ ≠ 0

namespace LineYPeriod

variable {U : Set ℂ} {a b : ℂ → ℂ} {ρ₀ : ℂ}

/-- `ϑ_ρ Π = −Π/3` on all of `U` (`tr:prop:rigid`(1)). -/
theorem homog (HY : LineYPeriod U a b ρ₀) : ∀ s ∈ U, s * deriv a s = -a s / 3 :=
  homogeneity_of_frequently HY.data.analytic_a HY.data.isPreconnected HY.base_mem HY.homogeneity

theorem hasDerivAt (HY : LineYPeriod U a b ρ₀) {s : ℂ} (hs : s ∈ U) :
    HasDerivAt a (-(a s) / (3 * s)) s := by
  have hd := (HY.data.analytic_a s hs).differentiableAt.hasDerivAt
  convert hd using 1
  have e := HY.homog s hs
  have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (HY.avoid_zero s hs)
  rw [div_eq_iff this]
  linear_combination -3 * e

/-- **`Π(λ₁)` has no zero on `U`** (`tr:prop:rigid`(3), first case).

Follow-on paper: tr:cor:complex-Y(2) -/
theorem ne_zero (HY : LineYPeriod U a b ρ₀) : ∀ s ∈ U, a s ≠ 0 :=
  ne_zero_of_homogeneity HY.data.isOpen HY.data.isPreconnected HY.avoid_zero
    (fun _ hs ↦ HY.hasDerivAt hs) HY.base_mem HY.base_ne

/-- **`Π(λ₂) = (5 + ζ₃) Π(λ₁)` on `U`** (`tr:prop:rigid`(2)).

Follow-on paper: tr:cor:complex-Y(2) -/
theorem ratio (HY : LineYPeriod U a b ρ₀) : ∀ s ∈ U, b s = (5 + zeta3) * a s := fun s hs ↦ by
  rw [← rigidRatio_PsiR]
  exact (HY.data.rigid zeta3_im_ne_zero HY.base_mem HY.equivariance).1 s hs

/-- **`Π(ρ)` is an `ℝ`-isomorphism with the positive orientation at every `ρ ∈ U`.**

Follow-on paper: tr:cor:complex-Y(2), lem:bly-zero(4) -/
theorem det_pos (HY : LineYPeriod U a b ρ₀) : ∀ s ∈ U, 0 < det2 (a s) (b s) := fun s hs ↦ by
  rw [HY.ratio s hs]
  exact det2_five_add_zeta_pos (HY.ne_zero s hs)

/-- **`ρ Π(ρ)³` is constant on `U`.**

Follow-on paper: tr:cor:complex-Y(2) -/
theorem cube_const (HY : LineYPeriod U a b ρ₀) : ∀ s ∈ U, s * a s ^ 3 = ρ₀ * a ρ₀ ^ 3 := by
  have hd : ∀ s ∈ U, HasDerivAt (fun s ↦ s * a s ^ 3) 0 s := fun s hs ↦ by
    have h1 := (hasDerivAt_id' s).fun_mul ((HY.hasDerivAt hs).fun_pow 3)
    convert h1 using 1
    have : s ≠ 0 := HY.avoid_zero s hs
    field_simp
    push_cast
    ring
  intro s hs
  exact HY.data.isOpen.is_const_of_deriv_eq_zero HY.data.isPreconnected
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).deriv) hs HY.base_mem

/-- **The closed form `Π(ρ) = (ρ₀/ρ)^{1/3} Π(ρ₀)`.** For any holomorphic cube root `c` of `ρ₀/ρ`
on `U` with `c(ρ₀) = 1` (the branch that is `1` at `ρ₀`), `Π(ρ) = c(ρ) Π(ρ₀)` on both basis
classes.

Follow-on paper: tr:cor:complex-Y(2) -/
theorem closed_form (HY : LineYPeriod U a b ρ₀) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U)
    (hc3 : ∀ s ∈ U, s * c s ^ 3 = ρ₀) (hc1 : c ρ₀ = 1) :
    ∀ s ∈ U, a s = c s * a ρ₀ ∧ b s = c s * b ρ₀ := by
  have hU := HY.data.isOpen
  have hρ₀ : ρ₀ ≠ 0 := HY.avoid_zero ρ₀ HY.base_mem
  have hcne : ∀ s ∈ U, c s ≠ 0 := fun s hs h ↦ hρ₀ (by rw [← hc3 s hs, h]; ring)
  have hcd : ∀ s ∈ U, HasDerivAt c (deriv c s) s := fun s hs ↦
    (hc.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  -- `s c′ = −c/3`, from `s c³ = ρ₀`
  have hcder : ∀ s ∈ U, 3 * s * deriv c s * c s ^ 2 + c s ^ 3 = 0 := fun s hs ↦ by
    have hconst : (fun z ↦ z * c z ^ 3) =ᶠ[𝓝 s] fun _ ↦ ρ₀ := by
      filter_upwards [hU.mem_nhds hs] with z hz using hc3 z hz
    have h1 := (hasDerivAt_id' s).fun_mul ((hcd s hs).fun_pow 3)
    have h2 := (hasDerivAt_const s ρ₀).congr_of_eventuallyEq hconst
    have := h1.unique h2
    push_cast at this
    linear_combination this
  have hcder' : ∀ s ∈ U, 3 * s * deriv c s + c s = 0 := fun s hs ↦ by
    have : c s ^ 2 * (3 * s * deriv c s + c s) = 0 := by linear_combination hcder s hs
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (hcne s hs))
  have hd : ∀ s ∈ U, HasDerivAt (fun s ↦ s * a s * c s ^ 2) 0 s := fun s hs ↦ by
    have h1 := ((hasDerivAt_id' s).fun_mul (HY.hasDerivAt hs)).fun_mul ((hcd s hs).fun_pow 2)
    convert h1 using 1
    have hs0 : s ≠ 0 := HY.avoid_zero s hs
    have e := hcder' s hs
    have hcs := hcne s hs
    push_cast
    field_simp
    linear_combination (-(2 : ℂ) * a s * c s) * e
  have hconst : ∀ s ∈ U, s * a s * c s ^ 2 = ρ₀ * a ρ₀ := fun s hs ↦ by
    have := hU.is_const_of_deriv_eq_zero HY.data.isPreconnected
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hd z hz).deriv) hs HY.base_mem
    rw [this, hc1]; ring
  intro s hs
  have ha : a s = c s * a ρ₀ := by
    have e := hconst s hs
    have e3 := hc3 s hs
    have : ρ₀ * (a s - c s * a ρ₀) = 0 := by linear_combination c s * e - a s * e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hρ₀)
  refine ⟨ha, ?_⟩
  rw [HY.ratio s hs, HY.ratio ρ₀ HY.base_mem, ha]; ring

end LineYPeriod

/-- `𝒫` for `Ku(Y)`: the `ℝ`-isomorphisms `K_num(Ku(Y)) ⊗ ℝ → ℂ` with the positive orientation (that
of the Serre-invariant stability conditions, `lem:bly-zero`(4)), by their values on `λ₁^Y, λ₂^Y`. -/
def PosOriented : Set (ℂ × ℂ) := {p | 0 < det2 p.1 p.2}

theorem isOpen_posOriented : IsOpen PosOriented := by
  have hc : Continuous fun p : ℂ × ℂ ↦ det2 p.1 p.2 := by unfold det2; fun_prop
  exact isOpen_lt continuous_const hc

/-- `PosOriented` is `Oriented Z₀` for the base value `Z₀ = (1, 5 + ζ₃)`. -/
theorem posOriented_eq : PosOriented = Oriented (1, 5 + zeta3) := by
  have h : 0 < det2 1 (5 + zeta3) := by
    have := det2_five_add_zeta_pos (c := 1) one_ne_zero
    simpa [zeta3] using this
  ext p
  simp only [PosOriented, Oriented, Set.mem_ofPred_eq]
  constructor
  · intro hp; exact mul_pos h hp
  · intro hp; exact pos_of_mul_pos_right hp h.le

variable {X Λ : Type*} [TopologicalSpace X] {G : Set X} {Holds : Λ → X → Prop}
  {Mut : Λ → Λ → Prop} {E1 E2 Concl : Λ → X → Prop}

omit [TopologicalSpace X] in
/-- **`P̃_{ℓY}⁺ = P̃_{ℓY}`:** wherever `(Γ)` holds, (E3) holds.

Follow-on paper: tr:cor:complex-Y(2) -/
theorem e3_everywhere {U : Set ℂ} {a b : ℂ → ℂ} {ρ₀ : ℂ} (HY : LineYPeriod U a b ρ₀)
    {proj : X → ℂ} (hproj : ∀ x, proj x ∈ U) {charge : Λ → X → ℝ → ℂ × ℂ}
    (HP : PeriodLimit G Holds proj charge fun z ↦ (a z, b z)) {d : Λ} {x : X} (hx : x ∈ G)
    (hd : Holds d x) : E3Lim charge PosOriented d x :=
  (HP.e3_iff PosOriented hx hd).mpr (HY.det_pos _ (hproj x))

/-- **`tr:cor:complex-Y`(1), (2).** The instance of `tr:thm:transport` with `tr:prop:rigid` for the
line of the cubic threefold: from (Γ) at a real base point `x₀` (`prop:bly-natural`), the entry
theorem (`EntryInputs`, `thm:bly-entry`) and the analytic inputs `LineYPeriod`, the conclusions
hold at every point of the good locus joined to `x₀`, for the transported decomposition. (E3) is
not assumed anywhere, not even at `x₀`: it follows from `Π(λ₁) ≠ 0` and `μ = 5 + ζ₃`. The proof
goes through `Transport.cor_complex_line` with `g = Ψ`, `κ = ζ₃`.

Follow-on paper: tr:cor:complex-Y(1), (2) -/
theorem cor_complex_lineY {U : Set ℂ} {a b : ℂ → ℂ} {ρ₀ : ℂ} (HY : LineYPeriod U a b ρ₀)
    {proj : X → ℂ} (hproj : ∀ x, proj x ∈ U) (H : WallTransport G Holds Mut)
    {charge : Λ → X → ℝ → ℂ × ℂ} (HP : PeriodLimit G Holds proj charge fun z ↦ (a z, b z))
    (HE : EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge PosOriented p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ : X} (hx₀ : x₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ x₀) {x : X} (hx : x ∈ G) (γ : Path x₀ x) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  rw [posOriented_eq] at HE
  have hE3 : E3Lim charge (Oriented (1, 5 + zeta3)) d₀ x₀ := by
    rw [← posOriented_eq]; exact e3_everywhere HY hproj HP hx₀ h₀
  exact cor_complex_line HY.data HY.avoid_zero hproj zeta3_im_ne_zero HY.base_mem
    HY.equivariance HY.homogeneity H HP HE hΓ hx₀ h₀ hE3 hx γ

/-! ### Complex `q` and the Kähler condition -/

/-- **Reduction to `q = 1` (weight `k = 1`).** The charge at `q` on the ray `θ + arg q` at time
`t` is the charge at `q = 1` on the ray `θ` at time `|q| t`: `q/z = 1/z'`.

Follow-on paper: tr:cor:complex-Y, proof -/
theorem lineY_rotate (q : ℂ) (θ t : ℝ) :
    q / (exp (((θ + q.arg : ℝ) : ℂ) * I) / t) = 1 / (exp ((θ : ℂ) * I) / ((‖q‖ * t : ℝ) : ℂ)) := by
  have h := rotate_q q (θ + q.arg) t 1 one_ne_zero
  simp only [pow_one, Nat.cast_one, div_one, add_sub_cancel_right] at h
  rw [h, div_div_eq_mul_div, div_div_eq_mul_div]
  push_cast; ring

/-- **The Kähler condition (`tr:cor:complex-Y`(3)).** For any branches `L_q` of `log q` and `L_H`
of `log(ρq)` (the continuation along the path does not matter), `−𝐭(ρ, q)` has the real part
of its `H²`-part `−L_q x − L_H H` in the open cone spanned by `x` and `H` if and only if `|q| < 1`
and `|ρ||q| < 1`.

Follow-on paper: tr:cor:complex-Y(3) -/
theorem lineY_kahler {ρ q Lq LH : ℂ} (hq : exp Lq = q) (hH : exp LH = ρ * q) :
    (0 < (-Lq).re ∧ 0 < (-LH).re) ↔ (‖q‖ < 1 ∧ ‖ρ‖ * ‖q‖ < 1) := by
  have e1 : ‖q‖ = Real.exp Lq.re := by rw [← hq, Complex.norm_exp]
  have e2 : ‖ρ‖ * ‖q‖ = Real.exp LH.re := by rw [← norm_mul, ← hH, Complex.norm_exp]
  rw [e2, e1, Real.exp_lt_one_iff, Real.exp_lt_one_iff, Complex.neg_re, Complex.neg_re]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### The crossing loop on classes (`tr:cor:complex-Y`(4)) -/

section Crossing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {χ : M →ₗ[R] M →ₗ[R] R} {n : ℕ}

/-- **`σ_i` on a pair with `χ(d_i, d_{i+1}) = 0` is the transposition.**

Follow-on paper: tr:cor:complex-Y(4) -/
theorem sigma_of_orthogonal {i : Fin n} {d : Fin (n + 1) → M}
    (h : χ (d i.castSucc) (d i.succ) = 0) :
    Transport.sigma χ i d = d ∘ Equiv.swap i.castSucc i.succ := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  funext k
  simp only [Transport.sigma, Function.comp_apply, Function.update_apply, Equiv.swap_apply_def,
    Rays.lmut, h, zero_smul, sub_zero]
  by_cases h1 : k = i.succ
  · subst h1; simp [hne.symm]
  · by_cases h2 : k = i.castSucc
    · subst h2; simp [hne]
    · simp [h1, h2]

/-- **`σ_i⁻¹` on the same pair is the same transposition.**

Follow-on paper: tr:cor:complex-Y(4) -/
theorem sigmaInv_of_orthogonal {i : Fin n} {d : Fin (n + 1) → M}
    (h : χ (d i.castSucc) (d i.succ) = 0) :
    Transport.sigmaInv χ i d = d ∘ Equiv.swap i.castSucc i.succ := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  funext k
  simp only [Transport.sigmaInv, Function.comp_apply, Function.update_apply,
    Equiv.swap_apply_def, Rays.rmut, h, zero_smul, sub_zero]
  by_cases h1 : k = i.succ
  · subst h1; simp [hne.symm]
  · by_cases h2 : k = i.castSucc
    · subst h2; simp [hne]
    · simp [h1, h2]

/-- **The loop around `1/128` acts trivially:** for a completely orthogonal pair, `σ_i² = 1`.

Follow-on paper: tr:cor:complex-Y(4) -/
theorem sigma_sq_of_orthogonal {i : Fin n} {d : Fin (n + 1) → M}
    (h1 : χ (d i.castSucc) (d i.succ) = 0) (h2 : χ (d i.succ) (d i.castSucc) = 0) :
    Transport.sigma χ i (Transport.sigma χ i d) = d := by
  rw [sigma_of_orthogonal h1, sigma_of_orthogonal (by simpa using h2)]
  funext k
  simp

/-- **`D̃^II` is `D̃^I` with the pair `Φ₋₁(O), π^*O(−1)` transposed.**

Follow-on paper: tr:cor:complex-Y(4), lem:bly-objects(4) -/
theorem seqII_eq_swap : seqII = seqI ∘ Equiv.swap (1 : Fin 6) 2 := by
  funext k
  fin_cases k <;> rfl

/-- **The pair is completely orthogonal on classes** (`lem:bly-objects`(2)).

Follow-on paper: tr:cor:complex-Y(4), lem:bly-objects(2) -/
theorem orthogonal_pair : chiK (phi 0) (lb (-1) 0) = 0 ∧ chiK (lb (-1) 0) (phi 0) = 0 :=
  ⟨by simpa using chi_phi_H 0, chi_H_phi 0⟩

end Crossing

/-! ### A neighbourhood of the canonical point (`tr:cor:tau0-Y`) -/

/-- `s(𝐭) = e^{t_H − t_x}` for `𝐭 = t_x x + t_H H`, given as the pair `τ = (t_x, t_H)`. -/
noncomputable def sOf (τ : ℂ × ℂ) : ℂ := exp (τ.2 - τ.1)

/-- `q(𝐭) = e^{t_x}`. -/
noncomputable def qOf (τ : ℂ × ℂ) : ℂ := exp τ.1

/-- **`(s, q) ↦ x log q + H log(sq)` is inverted by `(sOf, qOf)` near `𝐭 = 0`**, with
`(sOf, qOf)(0) = (1, 1)`: a biholomorphism of a neighbourhood of `(1, 1)` onto one of `0`.

Follow-on paper: tr:cor:tau0-Y, proof -/
theorem coords_inverse :
    sOf 0 = 1 ∧ qOf 0 = 1 ∧
      ∀ᶠ τ in 𝓝 (0 : ℂ × ℂ), log (qOf τ) = τ.1 ∧ log (sOf τ * qOf τ) = τ.2 := by
  refine ⟨by simp [sOf], by simp [qOf], ?_⟩
  have hopen : IsOpen {τ : ℂ × ℂ | |τ.1.im| < Real.pi ∧ |τ.2.im| < Real.pi} :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
        continuous_const)
  have h0 : (0 : ℂ × ℂ) ∈ {τ : ℂ × ℂ | |τ.1.im| < Real.pi ∧ |τ.2.im| < Real.pi} := by
    simp [Real.pi_pos]
  filter_upwards [hopen.mem_nhds h0] with τ ⟨h1, h2⟩
  rw [abs_lt] at h1 h2
  refine ⟨Complex.log_exp h1.1 h1.2.le, ?_⟩
  rw [sOf, qOf, ← Complex.exp_add, sub_add_cancel]
  exact Complex.log_exp h2.1 h2.2.le

theorem continuous_sOf : Continuous sOf := by unfold sOf; fun_prop

/-- **`tr:cor:tau0-Y`, the coordinate change** (from the hypothesis that the conclusion holds on an
open `U ∋ 1` of the parameter, for instance a neighbourhood of `1` in `ℂ ∖ Σ°_{ℓY}`). It then holds
at `s(𝐭)` for
every `𝐭` near `0` (`τ` in the statement), where `𝐭 = x log q(𝐭) + H log(s(𝐭) q(𝐭))`.

Follow-on paper: tr:cor:tau0-Y -/
theorem cor_tau0_lineY {U : Set ℂ} (hU : IsOpen U) (h1 : (1 : ℂ) ∈ U) {Q : ℂ → Prop}
    (hQ : ∀ ρ ∈ U, Q ρ) :
    ∀ᶠ τ in 𝓝 (0 : ℂ × ℂ), Q (sOf τ) ∧ log (qOf τ) = τ.1 ∧ log (sOf τ * qOf τ) = τ.2 :=
  (cor_tau0 continuous_sOf.continuousAt coords_inverse.1 hU h1 hQ).and coords_inverse.2.2

/-- **`tr:cor:tau0-Y`, the window** (weight `k = 1`, so `φ = arg q`).

Follow-on paper: tr:cor:tau0-Y -/
theorem cor_tau0_window_lineY {C : Set (ℂ × ℝ)} (hC : IsOpen C) {θ₀ : ℝ}
    (hθ₀ : ((1 : ℂ), θ₀) ∈ C) :
    ∃ δ > 0, ∀ᶠ τ in 𝓝 (0 : ℂ × ℂ), ∀ θ : ℝ, |θ - θ₀ - (qOf τ).arg| < δ →
      (sOf τ, θ - (qOf τ).arg) ∈ C :=
  cor_tau0_window continuous_sOf.continuousAt coords_inverse.1 hC hθ₀

/-- **Kähler classes near `0`:** `s = 1`, `q = 1 − η`, `0 < η < 1`, satisfy `|q| < 1`, `|s||q| < 1`.

Follow-on paper: tr:cor:tau0-Y -/
theorem kahler_near_one {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ‖((1 - η : ℝ) : ℂ)‖ < 1 ∧ ‖(1 : ℂ)‖ * ‖((1 - η : ℝ) : ℂ)‖ < 1 := by
  have : ‖((1 - η : ℝ) : ℂ)‖ = 1 - η := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [this, norm_one, one_mul]
  constructor <;> linarith

end Period

end K3Atoms.TransportLineThreefold
