/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointH1H2
public import CubicBlowupAtoms.BlowupThreefoldSpectrum

/-!
# The point blow-up of a cubic threefold: the mirror integral of `O_Ỹ`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold: the exact statements of Lemma
`lem:blp-osc` for `n = 3`; the case `n = 4` is in `CubicBlowupAtoms.BlowupPointH1H2`, whose
one-variable minimum this module reuses.

## Main results

* `ray`, `relE`, `relL`, `rel_e`, `rel_l`, `nef_partition` (the toric data of `B = Bl_p ℙ⁴` and
  the nef partition `I₀ = {3, 4}`, `I₁ = {0, 1, 2, E}`: `c_{I₀} = 2x` nef, `c_{I₁} = L` ample, `B`
  Fano);
* `W1`, `mirror_smooth` (`t₁∂₁W₁ − t₃∂₃W₁ = t₁`);
* `crit_eq_iff` (`2(s/u − u) + s/u + u = 1 ⟺ u² + u − 3s = 0`, the Lagrange condition);
* `elim_crit3_QV`, `resultant_crit3` (`Res_u(u² + u − 3s, V(u − 2s)² − 4qu³) = s²q²Q_s(V/q)`),
  `critVal3_eq` (`4u_c³/(u_c − 2s)² = u₊²`: `T = q^{1/2}u₊`; `u_c`, in Lean `uc`, is the paper's
  `v_c`); in `crit_eq_iff`, `resultant_crit3`, `bordered_det3` and `bordered_det3_crit` the
  variable `u` is `P/q`, the paper's `v` (elsewhere in this module `u` is `u₊`);
* `W1_eq_iff`, `W0_sq_ge` (`(t₃ + t₄)² ≥ 4t₃t₄ ≥ qu₊²` on `{W₁ = 1}`), `W0_ge`
  (**`W₀ ≥ T = q^{1/2}u₊` on the real locus**), `W0_eq_imp` (equality only at `t₁ = t₂`,
  `t₃ = t₄`, `P = qu_c`), `W0_attained`;
* `bH3`, `bH3_det`, `bordered_det3` (`det = −2κ³τ(2s + τu + 2u²)/u`), `bordered_det3_crit`
  (`= (2/3)κ³(2u − 1)(2u + 1)` at the critical point), `bordered_det3_neg`.

## Implementation notes

Iritani's integral formula (`lem:blp-osc`(1)) and the constant `c = (2π)^{3/2}`, the scaling and
analytic-continuation arguments, the Laplace method and the bound (3) are not formalized. As
for the fourfold, the Lagrange equations of the critical point are replaced by the equality case
of the inequality (`W0_eq_imp`), which gives the same uniqueness; `crit_eq_iff` is the
constraint they reduce to. The lower bound uses the fourfold's one-variable inequality
`K3Atoms.BlowupPoint.crit_ineq_cube` (`g` is the same function) and the relation
`u₊² = 4u₄³/27` of `K3Atoms.BlowupThreefold.rho_sq_eq_cube` (`u₄` the `u₊` of the fourfold).

## References

* arXiv:2608.12191v4, Conjecture `conj:selection-rule`
* H. Iritani, arXiv:1101.4512, Thm 5.7
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold

/-! ### The toric data and the nef partition -/

section Toric

/-- The rays of `B = Bl_p ℙ⁴` in `ℤ⁴`, indexed `0, 1, …, 4, E` (`E` as `5`):
`b₀ = −Σ eᵢ`, `bᵢ = eᵢ`, `b_E = Σ eᵢ`. -/
def ray : Fin 6 → Fin 4 → ℤ :=
  ![![-1, -1, -1, -1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]]

/-- The class `e` (a line in `E_B`): `D_j · e` (relation `b₁ + ⋯ + b₄ − b_E = 0`). -/
def relE : Fin 6 → ℤ := ![0, 1, 1, 1, 1, -1]

/-- The class `ℓ'`: `D_j · ℓ'` (relation `b₀ + b_E = 0`). -/
def relL : Fin 6 → ℤ := ![1, 0, 0, 0, 0, 1]

/-- **The two relations** `b₁ + ⋯ + b₄ − b_E = 0`, `b₀ + b_E = 0`. -/
theorem rel_e : ∑ j, relE j • ray j = 0 := by
  funext i; fin_cases i <;> simp [Fin.sum_univ_succ, relE, ray]

theorem rel_l : ∑ j, relL j • ray j = 0 := by
  funext i; fin_cases i <;> simp [Fin.sum_univ_succ, relL, ray]

/-- `I₀ = {3, 4}`, `I₁ = {0, 1, 2, E}`. -/
def I0 : Finset (Fin 6) := {3, 4}
def I1 : Finset (Fin 6) := {0, 1, 2, 5}

/-- **The nef partition** (`lem:blp-osc`(1)): `I₀ ⊔ I₁` is the set of all rays,
`c_{I₀} = D₃ + D₄ = 2x` has `(c_{I₀} · e, c_{I₀} · ℓ') = (2, 0)` (nef, not ample),
`c_{I₁} = D₀ + D₁ + D₂ + D_E = L` has `(1, 2)` (ample), and `c₁(B)` has `(3, 2)` (`B` is Fano). -/
theorem nef_partition :
    Disjoint I0 I1 ∧ I0 ∪ I1 = Finset.univ ∧
      (∑ j ∈ I0, relE j, ∑ j ∈ I0, relL j) = (2, 0) ∧
      (∑ j ∈ I1, relE j, ∑ j ∈ I1, relL j) = (1, 2) ∧
      (∑ j, relE j, ∑ j, relL j) = (3, 2) := by
  decide

end Toric

/-! ### The mirror `W₀ = t₃ + t₄` on `{W₁ = 1}` -/

section Mirror

open K3Atoms.BlowupPoint

/-- `W₁ = sq/P + t₁ + t₂ + P/q`, `P = t₁t₂t₃t₄`. -/
noncomputable def W1 (s q t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  s * q / (t₁ * t₂ * t₃ * t₄) + t₁ + t₂ + t₁ * t₂ * t₃ * t₄ / q

/-- **The mirror is smooth:** `t₁∂₁W₁ − t₃∂₃W₁ = t₁ ≠ 0`, so `W₁` has no critical point on
`(ℂ^*)⁴` (real form; `lem:blp-osc`(1)). -/
theorem mirror_smooth {s q t₁ t₂ t₃ t₄ : ℝ} (hq : q ≠ 0) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (h₃ : t₃ ≠ 0) (h₄ : t₄ ≠ 0) :
    t₁ * deriv (fun x ↦ W1 s q x t₂ t₃ t₄) t₁ - t₃ * deriv (fun x ↦ W1 s q t₁ t₂ x t₄) t₃ = t₁ := by
  have h0 : t₁ * t₂ * t₃ * t₄ ≠ 0 := by simp [*]
  have hd1 : HasDerivAt (fun x ↦ W1 s q x t₂ t₃ t₄)
      (-(s * q * (t₂ * t₃ * t₄)) / (t₁ * t₂ * t₃ * t₄) ^ 2 + 1 + t₂ * t₃ * t₄ / q) t₁ := by
    have hP : HasDerivAt (fun x ↦ x * t₂ * t₃ * t₄) (t₂ * t₃ * t₄) t₁ := by
      simpa using (((hasDerivAt_id t₁).mul_const t₂).mul_const t₃).mul_const t₄
    have := ((((hasDerivAt_const t₁ (s * q)).div hP h0).add (hasDerivAt_id t₁)).add
      (hasDerivAt_const t₁ t₂)).add (hP.div_const q)
    convert this using 1
    · funext x; simp [W1]
    · ring
  have hd3 : HasDerivAt (fun x ↦ W1 s q t₁ t₂ x t₄)
      (-(s * q * (t₁ * t₂ * t₄)) / (t₁ * t₂ * t₃ * t₄) ^ 2 + t₁ * t₂ * t₄ / q) t₃ := by
    have hP : HasDerivAt (fun x ↦ t₁ * t₂ * x * t₄) (t₁ * t₂ * t₄) t₃ := by
      have := ((hasDerivAt_id t₃).const_mul (t₁ * t₂)).mul_const t₄
      convert this using 1 <;> simp [mul_assoc]
    have := ((((hasDerivAt_const t₃ (s * q)).div hP h0).add (hasDerivAt_const t₃ t₁)).add
      (hasDerivAt_const t₃ t₂)).add (hP.div_const q)
    convert this using 1
    · funext x; simp [W1]
    · ring
  rw [hd1.deriv, hd3.deriv]
  field_simp
  ring

/-- **The Lagrange constraint:** on `W₁ = 1` with `t₁ = t₂ = s/u − u`, `u = P/q`,
`2(s/u − u) + s/u + u = 1 ⟺ u² + u − 3s = 0` (`lem:blp-osc`(2)). -/
theorem crit_eq_iff {s u : ℝ} (hu : u ≠ 0) :
    2 * (s / u - u) + s / u + u = 1 ↔ u ^ 2 + u - 3 * s = 0 := by
  constructor
  · intro h; field_simp at h; linear_combination -h
  · intro h; field_simp; linear_combination -h

/-- **`Res_u(u² + u − 3s, V(u − 2s)² − 4qu³) = s²((1 − 4s)²V² + 4(1 − 36s)Vq − 432sq²)`**
(`= s²q²Q_s(V/q)`, `elim_crit3_QV`). -/
theorem resultant_crit3 {R : Type*} [CommRing R] (s q V : R) :
    Polynomial.resultant (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
        Polynomial.C (-3 * s))
      (Polynomial.C (-4 * q) * Polynomial.X ^ 3 + Polynomial.C V * Polynomial.X ^ 2 +
        Polynomial.C (-4 * s * V) * Polynomial.X + Polynomial.C (4 * s ^ 2 * V)) 2 3 =
      s ^ 2 * ((1 - 4 * s) ^ 2 * V ^ 2 + 4 * (1 - 36 * s) * V * q - 432 * s * q ^ 2) := by
  rw [resultant_two_three]; ring

theorem elim_crit3_QV {s q V : ℝ} (hq : q ≠ 0) :
    s ^ 2 * ((1 - 4 * s) ^ 2 * V ^ 2 + 4 * (1 - 36 * s) * V * q - 432 * s * q ^ 2) =
      s ^ 2 * q ^ 2 * QV s (V / q) := by
  simp only [QV]; field_simp

/-- **The critical value is `u₊²`:** for `0 < s < 1/4`, `4u_c³/(u_c − 2s)² = u₊²`, so
`T = 2q^{1/2}u_c^{3/2}/(u_c − 2s) = q^{1/2}u₊` (`lem:blp-osc`(2)). -/
theorem critVal3_eq {s u r : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4) :
    4 * uc s ^ 3 / (uc s - 2 * s) ^ 2 = u ^ 2 := by
  obtain ⟨u₄, r₄, h₄⟩ := exists_spec h0 h1
  obtain ⟨-, e⟩ := critVal_eq_cube h₄ h0 h1
  obtain ⟨e1, -, -⟩ := rho_sq_eq_cube h₄ h h1
  rw [e1, ← e]; ring

/-- `W₁ = 1` in the variable `v = P/q`: `(t₁ + t₂)v = v − v² − s`. -/
theorem W1_eq_iff {s q t₁ t₂ t₃ t₄ : ℝ} (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₄ : 0 < t₄) :
    W1 s q t₁ t₂ t₃ t₄ = 1 ↔
      (t₁ + t₂) * (t₁ * t₂ * t₃ * t₄ / q) =
        t₁ * t₂ * t₃ * t₄ / q - (t₁ * t₂ * t₃ * t₄ / q) ^ 2 - s := by
  have hP : 0 < t₁ * t₂ * t₃ * t₄ := by positivity
  have hid : t₁ * t₂ * t₃ * t₄ / q * (W1 s q t₁ t₂ t₃ t₄ - 1) =
      (t₁ + t₂) * (t₁ * t₂ * t₃ * t₄ / q) -
        (t₁ * t₂ * t₃ * t₄ / q - (t₁ * t₂ * t₃ * t₄ / q) ^ 2 - s) := by
    simp only [W1]; field_simp; ring
  have hv : t₁ * t₂ * t₃ * t₄ / q ≠ 0 := by positivity
  rw [← sub_eq_zero, ← sub_eq_zero (a := (t₁ + t₂) * _), ← hid, mul_eq_zero]
  simp [hv]

/-- **`W₀ ≥ T` on the real locus, squared:** for `0 < s < 1/4`, `q > 0`, `tᵢ > 0` with
`W₁ = 1`, `qu₊² ≤ 4t₃t₄ ≤ (t₃ + t₄)²` (`lem:blp-osc`(2), the AM–GM bound). -/
theorem W0_sq_ge {s q u r t₁ t₂ t₃ t₄ : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄)
    (hW : W1 s q t₁ t₂ t₃ t₄ = 1) :
    q * u ^ 2 ≤ 4 * (t₃ * t₄) ∧ 4 * (t₃ * t₄) ≤ (t₃ + t₄) ^ 2 := by
  refine ⟨?_, by nlinarith [sq_nonneg (t₃ - t₄)]⟩
  obtain ⟨u₄, r₄, hsp⟩ := exists_spec h0 h1
  obtain ⟨e1, -, -⟩ := rho_sq_eq_cube hsp h h1
  set v := t₁ * t₂ * t₃ * t₄ / q with hv
  have hW' := (W1_eq_iff hq h₁ h₂ h₃ h₄).mp hW
  rw [← hv] at hW'
  have hv0 : 0 < v := by positivity
  have hD : 0 < v - v ^ 2 - s := by rw [← hW']; positivity
  obtain ⟨c1, -⟩ := crit_ineq_cube hsp h0 h1 hD
  have hu3 : 0 < u₄ ^ 3 := pow_pos hsp.u_pos 3
  have hP : t₁ * t₂ * (t₃ * t₄) = q * v := by rw [hv]; field_simp
  have k1 : 4 * (q * u₄ ^ 3) * (t₁ * t₂) * v ^ 2 ≤ 108 * v ^ 2 * (t₁ * t₂ * (t₃ * t₄)) := by
    have a : 4 * (t₁ * t₂) ≤ (t₁ + t₂) ^ 2 := by nlinarith [sq_nonneg (t₁ - t₂)]
    have b : q * u₄ ^ 3 * (4 * (t₁ * t₂)) * v ^ 2 ≤ q * u₄ ^ 3 * (t₁ + t₂) ^ 2 * v ^ 2 := by
      have := mul_pos hq hu3; have := pow_pos hv0 2
      gcongr
    have c : q * u₄ ^ 3 * (t₁ + t₂) ^ 2 * v ^ 2 = q * (u₄ ^ 3 * (v - v ^ 2 - s) ^ 2) := by
      rw [← hW']; ring
    have d : q * (u₄ ^ 3 * (v - v ^ 2 - s) ^ 2) ≤ q * (108 * v ^ 3) := by gcongr
    rw [hP]; nlinarith
  have hpos : 0 < 4 * (t₁ * t₂) * v ^ 2 := by positivity
  have : q * u₄ ^ 3 ≤ 27 * (t₃ * t₄) := by nlinarith
  rw [e1]; linarith

/-- **`W₀ ≥ T = q^{1/2}u₊` on the real locus** (`lem:blp-osc`(2)). -/
theorem W0_ge {s q u r t₁ t₂ t₃ t₄ : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄)
    (hW : W1 s q t₁ t₂ t₃ t₄ = 1) :
    Real.sqrt q * u ≤ t₃ + t₄ := by
  obtain ⟨a, b⟩ := W0_sq_ge h h0 h1 hq h₁ h₂ h₃ h₄ hW
  have hT : 0 ≤ Real.sqrt q * u := mul_nonneg (Real.sqrt_nonneg _) h.u_pos.le
  rw [← pow_le_pow_iff_left₀ hT (by positivity) (by norm_num : (2 : ℕ) ≠ 0), mul_pow,
    Real.sq_sqrt hq.le]
  linarith

/-- **The minimum is attained only at `t₁ = t₂`, `t₃ = t₄`, `P = qu_c`** (the unique critical
point of `lem:blp-osc`(2)). -/
theorem W0_eq_imp {s q u r t₁ t₂ t₃ t₄ : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄)
    (hW : W1 s q t₁ t₂ t₃ t₄ = 1) (he : (t₃ + t₄) ^ 2 = q * u ^ 2) :
    t₁ = t₂ ∧ t₃ = t₄ ∧ t₁ * t₂ * t₃ * t₄ = q * uc s := by
  obtain ⟨a, b⟩ := W0_sq_ge h h0 h1 hq h₁ h₂ h₃ h₄ hW
  obtain ⟨u₄, r₄, hsp⟩ := exists_spec h0 h1
  obtain ⟨e1, -, -⟩ := rho_sq_eq_cube hsp h h1
  have eB : 27 * (t₃ * t₄) = q * u₄ ^ 3 := by rw [e1] at he a; nlinarith
  have e34 : t₃ = t₄ := by
    have : (t₃ - t₄) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  set v := t₁ * t₂ * t₃ * t₄ / q with hv
  have hW' := (W1_eq_iff hq h₁ h₂ h₃ h₄).mp hW
  rw [← hv] at hW'
  have hv0 : 0 < v := by positivity
  have hD : 0 < v - v ^ 2 - s := by rw [← hW']; positivity
  obtain ⟨c1, c2⟩ := crit_ineq_cube hsp h0 h1 hD
  have hu3 : 0 < u₄ ^ 3 := pow_pos hsp.u_pos 3
  have hP : t₁ * t₂ * (t₃ * t₄) = q * v := by rw [hv]; field_simp
  have key : 4 * (t₁ * t₂) * v ^ 2 * (27 * (t₃ * t₄) - q * u₄ ^ 3) =
      q * (108 * v ^ 3 - u₄ ^ 3 * (v - v ^ 2 - s) ^ 2) +
        v ^ 2 * (q * u₄ ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) := by
    rw [← hW']; linear_combination 108 * v ^ 2 * hP
  rw [eB, sub_self, mul_zero] at key
  have s2 : 0 ≤ (t₁ + t₂) ^ 2 - 4 * (t₁ * t₂) := by nlinarith [sq_nonneg (t₁ - t₂)]
  have s3 : 0 ≤ 108 * v ^ 3 - u₄ ^ 3 * (v - v ^ 2 - s) ^ 2 := by linarith
  have m2 : 0 ≤ v ^ 2 * (q * u₄ ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) := by positivity
  have m3 : 0 ≤ q * (108 * v ^ 3 - u₄ ^ 3 * (v - v ^ 2 - s) ^ 2) := by positivity
  have z3 : q * (108 * v ^ 3 - u₄ ^ 3 * (v - v ^ 2 - s) ^ 2) = 0 := by linarith
  have z2 : v ^ 2 * (q * u₄ ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) = 0 := by linarith
  have z2' : (t₁ + t₂) ^ 2 - 4 * (t₁ * t₂) = 0 :=
    (mul_eq_zero.mp z2).resolve_left (by positivity)
  have z3' : 108 * v ^ 3 - u₄ ^ 3 * (v - v ^ 2 - s) ^ 2 = 0 :=
    (mul_eq_zero.mp z3).resolve_left hq.ne'
  have hvc : v = uc s := c2 (by linarith)
  refine ⟨?_, e34, ?_⟩
  · have : (t₁ - t₂) ^ 2 = 0 := by linear_combination z2'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rw [← hvc, hv]; field_simp

/-- **The bound is attained:** at `t₁ = t₂ = (u_c − 2s)/u_c`,
`t₃ = t₄ = (qu_c³/(u_c − 2s)²)^{1/2}` one has `W₁ = 1` and `(t₃ + t₄)² = qu₊²`. -/
theorem W0_attained {s q u r : ℝ} (h : IsSpec3 s u r) (h0 : 0 < s) (h1 : s < 1 / 4) (hq : 0 < q) :
    ∃ t₁ t₂ t₃ t₄ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ 0 < t₄ ∧
      W1 s q t₁ t₂ t₃ t₄ = 1 ∧ (t₃ + t₄) ^ 2 = q * u ^ 2 := by
  set c := uc s
  have hc := uc_sq_add (s := s) (by linarith)
  have hlt := two_mul_lt_uc h0 h1
  have hc0 : 0 < c := by linarith
  have hm : 0 < c - 2 * s := by linarith
  have e := critVal3_eq h h0 h1
  set K := q * c ^ 3 / (c - 2 * s) ^ 2
  have hK : 0 < K := by positivity
  set κ := Real.sqrt K
  have hκ : 0 < κ := Real.sqrt_pos.mpr hK
  have hκ2 : κ ^ 2 = K := Real.sq_sqrt hK.le
  set τ := (c - 2 * s) / c
  have hτ : 0 < τ := by positivity
  refine ⟨τ, τ, κ, κ, hτ, hτ, hκ, hκ, ?_, ?_⟩
  · have hP : τ * τ * κ * κ = q * c := by
      rw [show τ * τ * κ * κ = τ ^ 2 * κ ^ 2 by ring, hκ2]
      simp only [τ, K]; field_simp
    simp only [W1]; rw [hP]
    simp only [τ]; field_simp
    linear_combination hc
  · rw [show (κ + κ) ^ 2 = 4 * κ ^ 2 by ring, hκ2, ← e]
    simp only [K]; ring

/-- The bordered Hessian `[[0, gᵀ], [g, κI + aJ]]` in log coordinates, `g = (0, 0, −τ, −τ)`. -/
def bH3 (κ a τ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, -τ, -τ;
     0, κ + a, a, a, a;
     0, a, κ + a, a, a;
     -τ, a, a, κ + a, a;
     -τ, a, a, a, κ + a]

/-- **The Hessian block is `diag(0, 0, κ, κ) + (κ/τ)((s/u + u)J + diag(τ, τ, 0, 0))`** with
`a = (κ/τ)(s/u + u)` (multiplier `λ = −κ/τ`, `t₁ = t₂ = τ`, `t₃ = t₄ = κ`, `q = 1`, `P = u`). -/
theorem bH3_block {s u κ τ : ℝ} (hτ : τ ≠ 0) :
    (bH3 κ (κ / τ * (s / u + u)) τ).submatrix Fin.succ Fin.succ =
      Matrix.diagonal ![0, 0, κ, κ] + (κ / τ) •
        ((s / u + u) • Matrix.of (fun _ _ ↦ (1 : ℝ)) + Matrix.diagonal ![τ, τ, 0, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bH3, Matrix.diagonal] <;> field_simp <;> ring

/-- **The determinant of the bordered Hessian:** `det = −2κ²τ²(κ + 2a)`. -/
theorem bH3_det (κ a τ : ℝ) : (bH3 κ a τ).det = -2 * κ ^ 2 * τ ^ 2 * (κ + 2 * a) := by
  rw [bH3, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

/-- **`det = −2κ³τ(2s + τu + 2u²)/u`** for `a = (κ/τ)(s/u + u)` (`lem:blp-osc`(2),
§E of `point-threefold/output/h1_mirror3.txt`). -/
theorem bordered_det3 {s u κ τ : ℝ} (hτ : τ ≠ 0) (hu : u ≠ 0) :
    (bH3 κ (κ / τ * (s / u + u)) τ).det = -2 * κ ^ 3 * τ * (2 * s + τ * u + 2 * u ^ 2) / u := by
  rw [bH3_det]; field_simp; ring

/-- **At the critical point** (`τ = (u − 2s)/u`, `s = (u² + u)/3`) **the determinant is
`(2/3)κ³(2u − 1)(2u + 1)`, negative for `0 < u < 1/2`, `κ > 0`**, so the critical point is
non-degenerate; that it is the minimum is `W0_ge`, `W0_eq_imp`. -/
theorem bordered_det3_crit {u κ : ℝ} (hu : 0 < u) (h2 : u < 1 / 2) :
    (bH3 κ (κ / ((u - 2 * ((u ^ 2 + u) / 3)) / u) * ((u ^ 2 + u) / 3 / u + u))
      ((u - 2 * ((u ^ 2 + u) / 3)) / u)).det = 2 / 3 * κ ^ 3 * (2 * u - 1) * (2 * u + 1) := by
  have hτ : (u - 2 * ((u ^ 2 + u) / 3)) / u ≠ 0 := by
    apply div_ne_zero _ hu.ne'; nlinarith
  rw [bordered_det3 hτ hu.ne']
  have : u - 2 * ((u ^ 2 + u) / 3) ≠ 0 := by nlinarith
  field_simp
  ring

theorem bordered_det3_neg {u κ : ℝ} (hu : 0 < u) (h2 : u < 1 / 2) (hκ : 0 < κ) :
    2 / 3 * κ ^ 3 * (2 * u - 1) * (2 * u + 1) < 0 := by
  have : 0 < κ ^ 3 := by positivity
  have : 2 * u - 1 < 0 := by linarith
  have : 0 < 2 * u + 1 := by linarith
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) ‹0 < κ ^ 3›) ‹0 < 2 * u + 1›]

end Mirror

end K3Atoms.BlowupThreefold
