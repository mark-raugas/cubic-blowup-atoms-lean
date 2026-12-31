/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory
public import CubicBlowupAtoms.BlowupPointSpectrum
public import CubicBlowupAtoms.BlowupPointSlopes
public import CubicBlowupAtoms.BlowupPointODE

/-!
# The point blow-up of a cubic fourfold: the exact parts of the proofs of (H1) and (H2)

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `X̃ = Bl_p X → X` of a cubic fourfold, a case left open in arXiv:2608.12191: the
finite, exact statements used in the proofs of `prop:blp-H2` (via `lem:blp-deform`) and of
`thm:blp-H1` (via `lem:blp-osc`, the mirror integral of Galkin–Iritani's method).

## Main results

For (H2):

* `cD` (the `d₂ = 0` coefficients `c_{d,0} = ∏_{k ≤ d}(L − k)(x − k)^{−5}(E + k − 1)` of the
  `I`-function in `H^•(B)`), `cD_one`; `lam0_ker_iff` (the `35` functionals
  `γ ↦ ∫_B L x^i c_{d,0} γ`, `i ≤ 4`, `d ≤ 6`, have common kernel `Ann(L)`), `annL_iff`
  (`Ann(L) = ⟨x³(x − 2E), x⁴E⟩` is `2`-dimensional, so the functionals have rank `8`: the
  injectivity of `Λ₀` on `H_amb = H^•(B)/Ann(L)`);
* `rho_two_event` (at a root of `21168s³ − 20952s² + 1899s − 8` with `s > 1/36`, `u₊ = 2r_S`
  and `η₁ = (ξ₀ + ξ₂)/2`);
* `free_interval_eta`, `free_interval_xi` (the free intervals `I^η_s ∋ −π/3`, `I^ξ_s ∋ 0` and the
  distance `≥ π/3` of their endpoints);
* `natDegree_pp_le`, `poincare_rank_one` (`k + 3 max_{j ≥ k} deg_X p_j ≤ 11` for every `s`),
  `poincare_rank_generic` (the values `9, 10, 11, 9, 10, 11, 9, 10, 11` over `ℚ[s]`, generic `s`),
  `p8_coeff_one`, `p8_natDegree_leadingCoeff` (degree `1` and leading coefficient
  `−3(1 − 4s)²(12s + 1)³` for real `−1/12 < s < 1/4`, including `s = 0`);
* `linF_zero`, `nu_eq_neg_two_at_zero` (`ν = −2` at `s = 0`).

For (H1):

* `ray`, `relE`, `relL`, `rel_e`, `rel_l`, `nef_partition` (the toric data of `B = Bl_p ℙ⁵`
  and the nef partition `I₀ = {3, 4, 5}`, `I₁ = {0, 1, 2, E}`);
* `W1`, `mirror_smooth` (`t₁∂₁W₁ − t₃∂₃W₁ = t₁`);
* `amgm3`, `amgm3_eq`, `mul_le_sq_div_four`;
* `hasDerivAt_log_g` (`d log g/dv = (3s − v − v²)/(v(v² − v + s))`), `uc`, `uc_sq_add`,
  `two_mul_lt_uc`, `uc_lt_half`;
* `elim_crit` and `resultant_crit` (`Res_u(u² + u − 3s, U(u − 2s)² − 27qu³) = s²q²P_s(U/q)`),
  `critVal_eq`, `PU_critVal`, `critVal_eq_cube` (`27u_c³/(u_c − 2s)² = u₊³`);
* `crit_ineq`, `crit_ineq_cube` (`108v³/(v − v² − s)² ≥ u₊³` on `(v₋, v₊)`, where
  `v − v² − s > 0`, with equality only at `v = u_c`),
  `W0_cube_ge`, `W0_ge` (**`W₀ ≥ T = q^{1/3}u₊` on the real locus**), `W0_eq_imp` (equality
  only at `t₁ = t₂`, `t₃ = t₄ = t₅`, `P = qu_c`), `W0_attained`;
* `bordered_det`, `bordered_det_crit`, `bordered_det_neg` (the bordered Hessian
  `κ⁴(4u_c² − 1) < 0`; `u_c`, in Lean `uc`, is the paper's `v_c`);
* `rho_gt_half_iff` (`ρ > 1/2 ⟺ s > s₁`, `s₁ ∈ (0.0044281, 0.0044282)` the smaller root of
  `21168s³ − 20952s² + 1899s − 8`), `re_lt_xi0_iff` (`ξ₀` is the unique maximiser of `Re`
  exactly when `ρ > 1/2`).

## Implementation notes

The analysis is not formalized: Iritani's integral formula with the normalisation
`(2π)^{n/2}F(s)^{−1}` of `lem:blp-osc`(1), the Laplace method, the properness estimate, the Stokes
filtrations and Sabbah's theorem, the passage from the Newton polygon to Poincaré rank, the
`O(s|log s|⁴)` bound of `Λ₀`, and the numerical grid checks (`I^η_s` is the free interval of the
Stokes directions of the `η₁`-row). What is proved is the exact sub-statement each step uses. For
`lem:blp-osc`(2) that is the whole real-locus inequality `W₀ ≥ T` with its equality case; the
Lagrange equations of the critical point are replaced by the equality case of the inequality, which
gives the same uniqueness.

## References

* arXiv:2608.12191v4, Lemma `lem:zero-sector`, Conjecture `conj:selection-rule`
* H. Iritani, arXiv:1101.4512, Thm 5.7; S. Galkin, H. Iritani, arXiv:1508.00719, §7
-/

@[expose] public section

namespace K3Atoms.BlowupPoint

open BR

/-! ### (H2): the leading part `Λ₀` -/

section Lambda0

/-- `(x − k)^{−1} = −Σ_{j ≤ 4} x^j / k^{j+1}` in `H^•(B)` (`x⁵ = 0`). -/
def xInv (k : ℚ) : BR := ⟨-1 / k, -1 / k ^ 2, -1 / k ^ 3, -1 / k ^ 4, -1 / k ^ 5, 0, 0, 0, 0, 0⟩

theorem xInv_mul {k : ℚ} (hk : k ≠ 0) : (xx - cst k) * xInv k = 1 := by
  ext <;> simp [xInv, xx, cst] <;> field_simp <;> ring

/-- The `d₂ = 0` coefficients `c_{d,0} = ∏_{k=1}^{d} (L − k)(x − k)^{−5}(E + k − 1)` of the
`I`-function, in `H^•(B)`. -/
def cD : ℕ → BR
  | 0 => 1
  | d + 1 => cD d * ((LL - cst (d + 1)) * xInv (d + 1) ^ 5 * (EE + cst d))

/-- **`c_{1,0} = (1 − x)^{−4}E = E(1 + 4x + 10x² + 20x³ + 35x⁴)`.** -/
theorem cD_one : cD 1 = ⟨0, 0, 0, 0, 0, 1, 4, 10, 20, 35⟩ := by
  simp only [cD, one_mul]
  ext <;> simp [xInv, LL, xx, EE, cst, pow_succ] <;> norm_num

/-- **`Ann(L) = ⟨x³(x − 2E), x⁴E⟩`**, of dimension `2`. -/
theorem annL_iff (γ : BR) : LL * γ = 0 ↔ ∃ a b : ℚ, γ = cst a * nn + cst b * (xx ^ 4 * EE) := by
  constructor
  · intro h
    have e := fun (f : BR → ℚ) ↦ congrArg f h
    have h1 := e BR.p1; have h2 := e BR.p2; have h3 := e BR.p3; have h4 := e BR.p4
    have h5 := e BR.q0; have h6 := e BR.q1; have h7 := e BR.q2; have h8 := e BR.q3
    have h9 := e BR.q4
    simp [LL, xx, EE, cst] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨γ.p4, γ.q4, ?_⟩
    ext <;> simp [nn, xx, EE, cst, pow_succ] <;> linarith
  · rintro ⟨a, b, rfl⟩
    ext <;> simp [LL, nn, xx, EE, cst, pow_succ]; ring

/-- **The injectivity of `Λ₀` on `H_amb`:** the common kernel of the `35` functionals
`γ ↦ ∫_B L x^i c_{d,0} γ` (`i ≤ 4`, `d ≤ 6`) is `Ann(L)`; already those with `d ≤ 1` cut it out.
With `annL_iff` (`dim Ann(L) = 2`), the functionals have rank `8 = dim H_amb`
(`prop:blp-H2`, proof, step (d)). -/
theorem lam0_ker_iff (γ : BR) :
    (∀ i ≤ 4, ∀ d ≤ 6, intY (LL * xx ^ i * cD d * γ) = 0) ↔ LL * γ = 0 := by
  constructor
  · intro h
    have c1 := cD_one
    have f := fun i hi d hd ↦ h i hi d hd
    have a0 := f 0 (by norm_num) 0 (by norm_num); have a1 := f 1 (by norm_num) 0 (by norm_num)
    have a2 := f 2 (by norm_num) 0 (by norm_num); have a3 := f 3 (by norm_num) 0 (by norm_num)
    have a4 := f 4 (by norm_num) 0 (by norm_num); have b0 := f 0 (by norm_num) 1 (by norm_num)
    have b1 := f 1 (by norm_num) 1 (by norm_num); have b2 := f 2 (by norm_num) 1 (by norm_num)
    rw [c1] at b0 b1 b2
    simp [cD, intY, LL, xx, EE, cst, pow_succ] at a0 a1 a2 a3 a4 b0 b1 b2
    ext <;> simp [LL, xx, EE, cst] <;> linarith
  · intro h i _ d _
    rw [show LL * xx ^ i * cD d * γ = xx ^ i * cD d * (LL * γ) by ring, h, mul_zero]
    rfl

end Lambda0

/-! ### (H2): the event `ρ = 2` and the free intervals -/

section Event

open Complex Real

local notation "ζ₃" => NaturalSOD.zeta3

/-- **The `ρ = 2` event:** at a root `1/36 < s < 1/4` of `21168s³ − 20952s² + 1899s − 8` (the root
`s₂ ∈ (0.0959599, 0.0959600)` of `cubS_roots`), `u₊ = 2r_S` and `η₁ = (ξ₀ + ξ₂)/2`: the
satellite `η₁` lies on the edge `[ξ₀, ξ₂]` of the `ξ`-triangle (`rem:blp-lines`).

Follow-on paper: `rem:blp-lines` -/
theorem rho_two_event {s u r : ℝ} (h : IsSpec s u r) (h36 : 1 / 36 < s) (h1 : s < 1 / 4)
    (hc : cubS s = 0) : u = 2 * r ∧ eta r 1 = (xi u 0 + xi u 2) / 2 := by
  have hu : u = 2 * r := by
    rcases (half_or_two_iff h h1).mpr hc with h2 | h2
    · exact h2
    · have := (gt_iff_gt_inv36 h h1).mpr h36
      linarith [h.u_pos]
  refine ⟨hu, ?_⟩
  have hz := KuzA2Lattice.zeta3_sq_add_zeta3_add_one
  simp only [eta, xi, hu]
  push_cast
  linear_combination (-(r : ℂ)) * hz

/-- **The free interval `I^η_s ∋ −π/3`:** for `0 < β < 2π/3`, `−π/3` lies in
`(max(β − 4π/3, −7π/6), min(2π/3 − β, π/2))`, at distance `≥ π/3` from both ends
(`lem:blp-deform`). -/
theorem free_interval_eta {β : ℝ} (h0 : 0 < β) (h1 : β < 2 * π / 3) :
    max (β - 4 * π / 3) (-(7 * π / 6)) + π / 3 ≤ -(π / 3) ∧
      -(π / 3) + π / 3 ≤ min (2 * π / 3 - β) (π / 2) := by
  have := Real.pi_pos
  constructor
  · have : max (β - 4 * π / 3) (-(7 * π / 6)) ≤ -(π / 3) - π / 3 :=
      max_le (by linarith) (by linarith)
    linarith
  · simp only [le_min_iff]; constructor <;> linarith

/-- **The free interval `I^ξ_s ∋ 0`:** `±min(β + π/3, 5π/6)` are at distance `≥ π/3` from `0`
for `β > 0`. -/
theorem free_interval_xi {β : ℝ} (h0 : 0 < β) :
    π / 3 ≤ min (β + π / 3) (5 * π / 6) ∧ -min (β + π / 3) (5 * π / 6) ≤ -(π / 3) := by
  have := Real.pi_pos
  have : π / 3 ≤ min (β + π / 3) (5 * π / 6) := by
    simp only [le_min_iff]; constructor <;> linarith
  exact ⟨this, by linarith⟩

end Event

/-! ### (H2): Poincaré rank `1` and `ν = −2` at `s = 0` -/

section Rank

open Polynomial

variable {R : Type*} [CommRing R]

/-- `p_k` by index. -/
noncomputable def pp (s : R) : ℕ → R[X]
  | 0 => p0 s
  | 1 => p1 s
  | 2 => p2 s
  | 3 => p3 s
  | 4 => p4 s
  | 5 => p5 s
  | 6 => p6 s
  | 7 => p7 s
  | _ => p8 s

/-- The generic degrees `deg_X p_k`. -/
def degList : List ℕ := [3, 3, 3, 2, 1, 2, 1, 1, 1]

/-- **`deg_X p_k ≤ 3, 3, 3, 2, 1, 2, 1, 1, 1`** for every `s` (including `s = 0`). -/
theorem natDegree_pp_le (s : R) : ∀ j ≤ 8, (pp s j).natDegree ≤ degList[j]! := by
  intro j hj
  interval_cases j <;> simp only [pp, degList] <;> norm_num
  · exact natDegree_cubic_le
  · exact natDegree_cubic_le
  · exact natDegree_cubic_le
  · exact natDegree_quadratic_le
  · exact natDegree_linear_le
  · exact natDegree_quadratic_le
  · exact natDegree_linear_le
  · exact natDegree_linear_le
  · exact natDegree_linear_le

/-- **Poincaré rank `1` in `t = 1/z`, uniformly in `s`:** `k + 3 deg_X p_j ≤ 11` for all
`k ≤ j ≤ 8`, i.e. `k + 3 max_{j ≥ k} deg_X p_j ≤ 11` (`prop:blp-H2`, proof, step (b)), over every
commutative ring, so at every `s`, `s = 0` included. -/
theorem poincare_rank_one (s : R) : ∀ k j, k ≤ j → j ≤ 8 → k + 3 * (pp s j).natDegree ≤ 11 := by
  intro k j hkj hj
  have := natDegree_pp_le s j hj
  interval_cases j <;> simp only [degList] at this <;> norm_num at this <;> omega

/-- **The values `k + 3 max_{j ≥ k} deg_X p_j = 9, 10, 11, 9, 10, 11, 9, 10, 11`** over `ℚ[s]`. -/
theorem poincare_rank_generic :
    (List.range 9).map (fun k ↦ k + 3 * (Finset.Icc k 8).sup (fun j ↦ (pp (X : ℚ[X]) j).natDegree)) =
      [9, 10, 11, 9, 10, 11, 9, 10, 11] := by
  have hv := newton_points_generic
  simp only [List.cons.injEq, and_true] at hv
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hv
  have hf : ∀ j ∈ Finset.Icc 0 8, (pp (X : ℚ[X]) j).natDegree = degList[j]! := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨-, hj⟩ := hj
    interval_cases j <;> simp [pp, degList, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  have hs : ∀ k ≤ 8, (Finset.Icc k 8).sup (fun j ↦ (pp (X : ℚ[X]) j).natDegree) =
      (Finset.Icc k 8).sup (fun j ↦ degList[j]!) := by
    intro k hk
    apply Finset.sup_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    exact hf j (by simp only [Finset.mem_Icc]; omega)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  rw [hs 0 (by norm_num), hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num),
    hs 4 (by norm_num), hs 5 (by norm_num), hs 6 (by norm_num), hs 7 (by norm_num),
    hs 8 (by norm_num)]
  decide

/-- **The `X`-coefficient of `p₈` is `−3(1 − 4s)²(12s + 1)³`.** -/
theorem p8_coeff_one (s : R) : (p8 s).coeff 1 = -3 * (1 - 4 * s) ^ 2 * (12 * s + 1) ^ 3 := by
  simp only [p8, coeff_add, coeff_C_mul_X, coeff_C]; norm_num; ring

/-- **`deg_X p₈ = 1` with leading coefficient `−3(1 − 4s)²(12s + 1)³ ≠ 0`** for real
`−1/12 < s < 1/4`, `s = 0` included: the edge `k = 8` is present for all these `s`. -/
theorem p8_natDegree_leadingCoeff {s : ℝ} (h0 : -(1 / 12) < s) (h1 : s < 1 / 4) :
    (p8 s).natDegree = 1 ∧ (p8 s).leadingCoeff = -3 * (1 - 4 * s) ^ 2 * (12 * s + 1) ^ 3 ∧
      -3 * (1 - 4 * s) ^ 2 * (12 * s + 1) ^ 3 ≠ 0 := by
  have hne : -3 * (1 - 4 * s) ^ 2 * (12 * s + 1) ^ 3 ≠ 0 := by
    have a : (1 - 4 * s) ≠ 0 := by linarith
    have b : (12 * s + 1) ≠ 0 := by linarith
    simp [a, b]
  have hl : lead 8 s ≠ 0 := by
    simp only [lead]; convert hne using 1; ring
  have hd := natDegree_p8 hl
  refine ⟨hd, ?_, hne⟩
  rw [leadingCoeff, hd, p8_coeff_one]

variable {K : Type*} [Field K]

/-- **The next-order coefficient at `s = 0`:**
`(12s + 1)³c(ν + 2)F(c)/27 = −c⁴(ν + 2)/27` at `s = 0` (`F = linF`). -/
theorem linF_zero (c ν : K) :
    (12 * 0 + 1) ^ 3 * c * (ν + 2) * linF 0 c / 27 = -(c ^ 4 * (ν + 2)) / 27 := by
  simp only [linF]; ring

/-- **`ν = −2` at `s = 0`:** with `c³ = 27` the coefficient vanishes only for `ν = −2`. -/
theorem nu_eq_neg_two_at_zero [CharZero K] {c ν : K} (hc : c ^ 3 = 27)
    (h : (12 * 0 + 1) ^ 3 * c * (ν + 2) * linF 0 c / 27 = 0) : ν = -2 := by
  rw [linF_zero] at h
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have : c ^ 4 * (ν + 2) = 0 := by
    have h27 : (27 : K) ≠ 0 := by norm_num
    field_simp at h; linear_combination -h
  rcases mul_eq_zero.mp this with h4 | h4
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h4) hc0
  · linear_combination h4

end Rank

/-! ### (H1): the toric data and the nef partition -/

section Toric

/-- The rays of `B = Bl_p ℙ⁵` in `ℤ⁵`, indexed `0, 1, …, 5, E` (`E` as `6`):
`b₀ = −Σ eᵢ`, `bᵢ = eᵢ`, `b_E = Σ eᵢ`. -/
def ray : Fin 7 → Fin 5 → ℤ :=
  ![![-1, -1, -1, -1, -1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1], ![1, 1, 1, 1, 1]]

/-- The class `e` (a line in `E`): `D_j · e` (relation `Σ_{i=1}^5 bᵢ − b_E = 0`). -/
def relE : Fin 7 → ℤ := ![0, 1, 1, 1, 1, 1, -1]

/-- The class `ℓ'` (the strict transform of a line through `p`): `D_j · ℓ'` (relation
`b₀ + b_E = 0`). -/
def relL : Fin 7 → ℤ := ![1, 0, 0, 0, 0, 0, 1]

/-- **The two relations** `Σ_{i=1}^5 bᵢ − b_E = 0`, `b₀ + b_E = 0`. -/
theorem rel_e : ∑ j, relE j • ray j = 0 := by
  funext i; fin_cases i <;> simp [Fin.sum_univ_succ, relE, ray]

theorem rel_l : ∑ j, relL j • ray j = 0 := by
  funext i; fin_cases i <;> simp [Fin.sum_univ_succ, relL, ray]

/-- `I₀ = {3, 4, 5}`, `I₁ = {0, 1, 2, E}`. -/
def I0 : Finset (Fin 7) := {3, 4, 5}
def I1 : Finset (Fin 7) := {0, 1, 2, 6}

/-- **The nef partition** (`lem:blp-osc`(1)): `I₀ ⊔ I₁` is the set of all rays,
`c_{I₀} = Σ_{I₀} D_j = 3x` has `(c_{I₀} · e, c_{I₀} · ℓ') = (3, 0)` (nef, not ample),
`c_{I₁} = Σ_{I₁} D_j = L` has `(1, 2)` (ample), and `c₁(B) = Σ_j D_j` has `(4, 2)` (`B` is Fano). -/
theorem nef_partition :
    Disjoint I0 I1 ∧ I0 ∪ I1 = Finset.univ ∧
      (∑ j ∈ I0, relE j, ∑ j ∈ I0, relL j) = (3, 0) ∧
      (∑ j ∈ I1, relE j, ∑ j ∈ I1, relL j) = (1, 2) ∧
      (∑ j, relE j, ∑ j, relL j) = (4, 2) := by
  decide

end Toric

/-! ### (H1): the mirror `W₀ = t₃ + t₄ + t₅` on `{W₁ = 1}` -/

section Mirror

/-- `W₁ = sq/P + t₁ + t₂ + P/q`, `P = t₁t₂t₃t₄t₅`. -/
noncomputable def W1 (s q t₁ t₂ t₃ t₄ t₅ : ℝ) : ℝ :=
  s * q / (t₁ * t₂ * t₃ * t₄ * t₅) + t₁ + t₂ + t₁ * t₂ * t₃ * t₄ * t₅ / q

/-- **The mirror is smooth:** `t₁∂₁W₁ − t₃∂₃W₁ = t₁ ≠ 0`, so `W₁` has no critical point on
`(ℂ^*)^5` (real form; `lem:blp-osc`(1)). -/
theorem mirror_smooth {s q t₁ t₂ t₃ t₄ t₅ : ℝ} (hq : q ≠ 0) (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (h₃ : t₃ ≠ 0) (h₄ : t₄ ≠ 0) (h₅ : t₅ ≠ 0) :
    t₁ * deriv (fun x ↦ W1 s q x t₂ t₃ t₄ t₅) t₁ - t₃ * deriv (fun x ↦ W1 s q t₁ t₂ x t₄ t₅) t₃ =
      t₁ := by
  have hd1 : HasDerivAt (fun x ↦ W1 s q x t₂ t₃ t₄ t₅)
      (-(s * q * (t₂ * t₃ * t₄ * t₅)) / (t₁ * t₂ * t₃ * t₄ * t₅) ^ 2 + 1 + t₂ * t₃ * t₄ * t₅ / q) t₁ := by
    have hP : HasDerivAt (fun x ↦ x * t₂ * t₃ * t₄ * t₅) (t₂ * t₃ * t₄ * t₅) t₁ := by
      simpa using ((((hasDerivAt_id t₁).mul_const t₂).mul_const t₃).mul_const t₄).mul_const t₅
    have h0 : t₁ * t₂ * t₃ * t₄ * t₅ ≠ 0 := by simp [*]
    have := ((((hasDerivAt_const t₁ (s * q)).div hP h0).add (hasDerivAt_id t₁)).add
      (hasDerivAt_const t₁ t₂)).add (hP.div_const q)
    convert this using 1
    · funext x; simp [W1]
    · ring
  have hd3 : HasDerivAt (fun x ↦ W1 s q t₁ t₂ x t₄ t₅)
      (-(s * q * (t₁ * t₂ * t₄ * t₅)) / (t₁ * t₂ * t₃ * t₄ * t₅) ^ 2 + t₁ * t₂ * t₄ * t₅ / q) t₃ := by
    have hP : HasDerivAt (fun x ↦ t₁ * t₂ * x * t₄ * t₅) (t₁ * t₂ * t₄ * t₅) t₃ := by
      have := (((hasDerivAt_id t₃).const_mul (t₁ * t₂)).mul_const t₄).mul_const t₅
      convert this using 1 <;> simp [mul_assoc]
    have h0 : t₁ * t₂ * t₃ * t₄ * t₅ ≠ 0 := by simp [*]
    have := ((((hasDerivAt_const t₃ (s * q)).div hP h0).add (hasDerivAt_const t₃ t₁)).add
      (hasDerivAt_const t₃ t₂)).add (hP.div_const q)
    convert this using 1
    · funext x; simp [W1]
    · ring
  rw [hd1.deriv, hd3.deriv]
  field_simp
  ring

/-- **AM–GM for three nonnegative reals, with the slack:**
`(a + b + c)³ − 27abc = (a + b + c)((a − b)² + (b − c)² + (c − a)²)/2
  + 3(a(b − c)² + b(c − a)² + c(a − b)²)`. -/
theorem amgm3_slack (a b c : ℝ) :
    (a + b + c) ^ 3 - 27 * (a * b * c) = (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring

theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have := amgm3_slack a b c
  have : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
  linarith

theorem amgm3_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (a + b + c) ^ 3 = 27 * (a * b * c)) : a = b ∧ b = c := by
  have hs := amgm3_slack a b c
  have h1 : 0 ≤ a * (b - c) ^ 2 := by positivity
  have h2 : 0 ≤ b * (c - a) ^ 2 := by positivity
  have h3 : 0 ≤ c * (a - b) ^ 2 := by positivity
  have h4 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  have e3 : c * (a - b) ^ 2 = 0 := by linarith
  have e1 : a * (b - c) ^ 2 = 0 := by linarith
  have := (mul_eq_zero.mp e3).resolve_left hc.ne'
  have := (mul_eq_zero.mp e1).resolve_left ha.ne'
  constructor <;> nlinarith

/-- **`t₁t₂ ≤ (t₁ + t₂)²/4`**, with slack `(t₁ − t₂)²/4`. -/
theorem mul_le_sq_div_four (a b : ℝ) : (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 := by ring

/-- `g(v) = 4v³/(v − v² − s)²` (`(t₃t₄t₅)/q ≥ g(P/q)` on `{W₁ = 1}`). -/
noncomputable def gfun (s v : ℝ) : ℝ := 4 * v ^ 3 / (v - v ^ 2 - s) ^ 2

/-- **`d log g/dv = (3s − v − v²)/(v(v² − v + s))`** on `{v > 0, v − v² − s ≠ 0}`
(`lem:blp-osc`(2)). -/
theorem hasDerivAt_log_g {s v : ℝ} (hv : 0 < v) (hD : v - v ^ 2 - s ≠ 0) :
    HasDerivAt (fun v ↦ Real.log (gfun s v)) ((3 * s - v - v ^ 2) / (v * (v ^ 2 - v + s))) v := by
  have hD2 : (v - v ^ 2 - s) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hn : HasDerivAt (fun v ↦ 4 * v ^ 3) (4 * (3 * v ^ 2)) v := by
    simpa using (hasDerivAt_pow 3 v).const_mul 4
  have hd : HasDerivAt (fun v ↦ (v - v ^ 2 - s) ^ 2) (2 * (v - v ^ 2 - s) * (1 - 2 * v)) v := by
    have h1 : HasDerivAt (fun v ↦ v - v ^ 2 - s) (1 - 2 * v) v := by
      simpa using ((hasDerivAt_id v).sub (hasDerivAt_pow 2 v)).sub_const s
    convert h1.pow 2 using 1; push_cast; ring
  have hg := hn.div hd hD2
  have hg0 : gfun s v ≠ 0 := by
    simp only [gfun]; exact div_ne_zero (by positivity) hD2
  have := hg.log hg0
  convert this using 1
  have h' : v ^ 2 - v + s ≠ 0 := by intro h; apply hD; linarith
  · funext y; simp only [gfun, Pi.div_apply]
  · have h3 : s - v + v ^ 2 ≠ 0 := by intro h; apply hD; linarith
    have h4 : -s + v - v ^ 2 ≠ 0 := by intro h; apply hD; linarith
    simp only [Pi.div_apply]
    field_simp
    have h5 : v * (v - 1) + s ≠ 0 := by intro h; apply hD; linarith
    have h6 : v * (1 - v) - s ≠ 0 := by intro h; apply hD; linarith
    rw [div_eq_div_iff h5 h6]
    ring

/-- `u_c = (√(1 + 12s) − 1)/2`, the positive root of `u² + u − 3s`. -/
noncomputable def uc (s : ℝ) : ℝ := (Real.sqrt (1 + 12 * s) - 1) / 2

/-- **`u_c² + u_c = 3s`.** -/
theorem uc_sq_add {s : ℝ} (hs : -(1 / 12) ≤ s) : uc s ^ 2 + uc s = 3 * s := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 12 * s by linarith)
  simp only [uc]; linear_combination this / 4

/-- **`2s < u_c < 1/2` for `0 < s < 1/4`**; in particular `u_c ∈ (v₋, v₊)`, the interval where
`v − v² − s > 0`, `u_c − u_c² − s = 2(u_c − 2s) > 0`. -/
theorem two_mul_lt_uc {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : 2 * s < uc s := by
  have hq : 1 + 4 * s < Real.sqrt (1 + 12 * s) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  simp only [uc]; linarith

theorem uc_lt_half {s : ℝ} (h1 : s < 1 / 4) : uc s < 1 / 2 := by
  have : Real.sqrt (1 + 12 * s) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  simp only [uc]; linarith

theorem uc_D {s : ℝ} (hs : -(1 / 12) ≤ s) : uc s - uc s ^ 2 - s = 2 * (uc s - 2 * s) := by
  have := uc_sq_add hs; linear_combination -this

/-- **The elimination identity:** `A · (u² + u − 3s) + B · (U(u − 2s)² − 27qu³) =
s²((1 − 4s)²U² + 27(1 − 36s)Uq − 19683sq²) = s²q²P_s(U/q)`, with `A` quadratic and `B` linear
in `u`; so `Res_u(u² + u − 3s, U(u − 2s)² − 27qu³) = s²q²P_s(U/q)` (`lem:blp-osc`(2)). -/
theorem elim_crit {R : Type*} [CommRing R] (s q U u : R) :
    ((12 * U ^ 2 * s ^ 2 + U ^ 2 * s + 540 * U * q * s ^ 2 + 27 * U * q * s + 6561 * q ^ 2 * s ^ 2) +
        (-4 * U ^ 2 * s - U ^ 2 + 108 * U * q * s ^ 2 - 27 * U * q + 2187 * q ^ 2 * s) * u +
        (108 * U * q * s + 27 * U * q + 2187 * q ^ 2 * s + 729 * q ^ 2) * u ^ 2) *
        (u ^ 2 + u - 3 * s) +
      ((4 * U * s ^ 2 + 7 * U * s + U + 162 * q * s + 27 * q) + (4 * U * s + U + 81 * q * s + 27 * q) * u) *
        (U * (u - 2 * s) ^ 2 - 27 * q * u ^ 3) =
      s ^ 2 * ((1 - 4 * s) ^ 2 * U ^ 2 + 27 * (1 - 36 * s) * U * q - 19683 * s * q ^ 2) := by ring

section Res

open Polynomial

/-- **The resultant of a quadratic and a cubic** (the `5 × 5` Sylvester determinant,
`Polynomial.resultant` with `m = 2`, `n = 3`). -/
theorem resultant_two_three {R : Type*} [CommRing R] (a b c d e f g : R) :
    resultant (C a * X ^ 2 + C b * X + C c) (C d * X ^ 3 + C e * X ^ 2 + C f * X + C g) 2 3 =
      a ^ 3 * g ^ 2 - a ^ 2 * b * f * g - 2 * a ^ 2 * c * e * g + a ^ 2 * c * f ^ 2 + a * b ^ 2 * e * g +
        3 * a * b * c * d * g - a * b * c * e * f - 2 * a * c ^ 2 * d * f + a * c ^ 2 * e ^ 2 -
        b ^ 3 * d * g + b ^ 2 * c * d * f - b * c ^ 2 * d * e + c ^ 3 * d ^ 2 := by
  rw [resultant, Matrix.det_succ_row_zero]
  simp [sylvester, Fin.addCases, coeff_X, coeff_C, Fin.sum_univ_succ, Matrix.det_succ_row_zero,
    Fin.succAbove, Matrix.submatrix, coeff_X_pow]
  ring

/-- **`Res_u(u² + u − 3s, U(u − 2s)² − 27qu³) = s²((1 − 4s)²U² + 27(1 − 36s)Uq − 19683sq²)`**. -/
theorem resultant_crit {R : Type*} [CommRing R] (s q U : R) :
    resultant (C 1 * X ^ 2 + C 1 * X + C (-3 * s))
      (C (-27 * q) * X ^ 3 + C U * X ^ 2 + C (-4 * s * U) * X + C (4 * s ^ 2 * U)) 2 3 =
      s ^ 2 * ((1 - 4 * s) ^ 2 * U ^ 2 + 27 * (1 - 36 * s) * U * q - 19683 * s * q ^ 2) := by
  rw [resultant_two_three]; ring

end Res

theorem elim_crit_PU {s q U : ℝ} (hq : q ≠ 0) :
    s ^ 2 * ((1 - 4 * s) ^ 2 * U ^ 2 + 27 * (1 - 36 * s) * U * q - 19683 * s * q ^ 2) =
      s ^ 2 * q ^ 2 * PU s (U / q) := by
  simp only [PU]; field_simp

/-- The critical value `243c/(1 − 2c)²` of `108v³/(v − v² − s)²`, `c = u_c`. -/
noncomputable def critVal (c : ℝ) : ℝ := 243 * c / (1 - 2 * c) ^ 2

/-- **`27u_c³/(u_c − 2s)² = 243u_c/(1 − 2u_c)²`** and **`P_s(243u_c/(1 − 2u_c)²) = 0`**
(the critical value is an eigenvalue cube). -/
theorem critVal_eq {s c : ℝ} (hc : c ^ 2 + c = 3 * s) (h0 : c ≠ 0) :
    27 * c ^ 3 / (c - 2 * s) ^ 2 = critVal c := by
  have e : c - 2 * s = c * (1 - 2 * c) / 3 := by linear_combination (2 / 3) * hc
  rw [e, critVal]; field_simp; ring

theorem PU_critVal {s c : ℝ} (hc : c ^ 2 + c = 3 * s) (h2 : 1 - 2 * c ≠ 0) :
    PU s (critVal c) = 0 := by
  have hX : critVal c * (1 - 2 * c) ^ 2 = 243 * c := by
    rw [critVal, div_mul_cancel₀ _ (pow_ne_zero 2 h2)]
  have key : PU s (critVal c) * ((1 - 2 * c) ^ 2) ^ 2 = 0 := by
    simp only [PU]
    linear_combination ((1 - 4 * s) ^ 2 * (critVal c * (1 - 2 * c) ^ 2 + 243 * c) +
      27 * (1 - 36 * s) * (1 - 2 * c) ^ 2) * hX - 6561 * (48 * c ^ 2 * s - 4 * c - 1) * hc
  exact (mul_eq_zero.mp key).resolve_right (by positivity)

/-- **The critical value is `u₊³`:** for `0 < s < 1/4`, `27u_c³/(u_c − 2s)² = u₊³`
(`T = q^{1/3}u₊`, GI's condition 7.2(d) for `ξ₀`). -/
theorem critVal_eq_cube {s u r : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4) :
    critVal (uc s) = u ^ 3 ∧ 27 * uc s ^ 3 / (uc s - 2 * s) ^ 2 = u ^ 3 := by
  have hc := uc_sq_add (s := s) (by linarith)
  have hlt := two_mul_lt_uc h0 h1
  have hhalf := uc_lt_half h1
  have h2 : 1 - 2 * uc s ≠ 0 := by linarith
  have hpos : 0 < critVal (uc s) := by
    simp only [critVal]; apply div_pos (by linarith) (by positivity)
  have e : critVal (uc s) = u ^ 3 := by
    rcases (PU_eq_zero_iff h h1 _).mp (PU_critVal hc h2) with e | e
    · exact e
    · have := pow_pos h.r_pos 3; linarith
  exact ⟨e, by rw [critVal_eq hc (by linarith), e]⟩

/-- **The one-variable minimum:** for `c² + c = 3s`,
`108v³(1 − 2c)² − 243c(v − v² − s)² = (v − c)²Q`. For `0 < c < 1/2` and `v − v² − s > 0`,
`Q > 0` (`crit_Q_pos`), so `108v³/(v − v² − s)² ≥ 243c/(1 − 2c)²` on `(v₋, v₊)`, with equality
only at `v = c` (`crit_ineq`). -/
theorem crit_factor (s c v : ℝ) (hc : c ^ 2 + c = 3 * s) :
    108 * v ^ 3 * (1 - 2 * c) ^ 2 - 243 * c * (v - v ^ 2 - s) ^ 2 =
      (v - c) ^ 2 * (243 * c * (v - v ^ 2 - s) + 27 * (1 - 2 * c) * ((c + 4) * v - 3 * s)) := by
  linear_combination 27 * (2 * c ^ 2 * v + 3 * c * s + 5 * c * v ^ 2 - 4 * c * v - v ^ 2) * hc

theorem crit_Q_pos {s c v : ℝ} (hc : c ^ 2 + c = 3 * s) (h0 : 0 < c) (h2 : c < 1 / 2)
    (hD : 0 < v - v ^ 2 - s) :
    0 < 243 * c * (v - v ^ 2 - s) + 27 * (1 - 2 * c) * ((c + 4) * v - 3 * s) := by
  have hs : 0 < s := by nlinarith
  have hv : s < v := by nlinarith [sq_nonneg v]
  have : 0 < (c + 4) * v - 3 * s := by nlinarith
  have : 0 < 1 - 2 * c := by linarith
  positivity

theorem crit_ineq {s c v : ℝ} (hc : c ^ 2 + c = 3 * s) (h0 : 0 < c) (h2 : c < 1 / 2)
    (hD : 0 < v - v ^ 2 - s) :
    243 * c * (v - v ^ 2 - s) ^ 2 ≤ 108 * v ^ 3 * (1 - 2 * c) ^ 2 ∧
      (243 * c * (v - v ^ 2 - s) ^ 2 = 108 * v ^ 3 * (1 - 2 * c) ^ 2 → v = c) := by
  have hf := crit_factor s c v hc
  have hQ := crit_Q_pos hc h0 h2 hD
  constructor
  · nlinarith [sq_nonneg (v - c)]
  · intro he
    have : (v - c) ^ 2 * (243 * c * (v - v ^ 2 - s) + 27 * (1 - 2 * c) * ((c + 4) * v - 3 * s)) = 0 := by
      linarith
    have := (mul_eq_zero.mp this).resolve_right hQ.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

/-- `u³ (v − v² − s)² ≤ 108v³` on `(v₋, v₊)` (`u = u₊`), with equality only at `v = u_c`. -/
theorem crit_ineq_cube {s u r v : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hD : 0 < v - v ^ 2 - s) :
    u ^ 3 * (v - v ^ 2 - s) ^ 2 ≤ 108 * v ^ 3 ∧
      (u ^ 3 * (v - v ^ 2 - s) ^ 2 = 108 * v ^ 3 → v = uc s) := by
  have hc := uc_sq_add (s := s) (by linarith)
  have hlt := two_mul_lt_uc h0 h1
  have hhalf := uc_lt_half h1
  have hc0 : 0 < uc s := by linarith
  have h2 : 0 < (1 - 2 * uc s) ^ 2 := by have : 0 < 1 - 2 * uc s := by linarith
                                         positivity
  obtain ⟨e, -⟩ := critVal_eq_cube h h0 h1
  have h2' : 1 - 2 * uc s ≠ 0 := by linarith
  have eu : u ^ 3 * (1 - 2 * uc s) ^ 2 = 243 * uc s := by
    rw [← e, critVal, div_mul_cancel₀ _ (pow_ne_zero 2 h2')]
  obtain ⟨i1, i2⟩ := crit_ineq hc hc0 hhalf hD
  constructor
  · have : u ^ 3 * (v - v ^ 2 - s) ^ 2 * (1 - 2 * uc s) ^ 2 ≤ 108 * v ^ 3 * (1 - 2 * uc s) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right this h2
  · intro he
    apply i2
    linear_combination (v - v ^ 2 - s) ^ 2 * eu.symm + (1 - 2 * uc s) ^ 2 * he

/-- **`W₁ = 1` in the variable `v = P/q`:** for `q > 0` and `tᵢ > 0`,
`W₁ = 1 ⟺ (t₁ + t₂)v = v − v² − s`, `P = t₁t₂t₃t₄t₅`. -/
theorem W1_eq_iff {s q t₁ t₂ t₃ t₄ t₅ : ℝ} (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h₄ : 0 < t₄) (h₅ : 0 < t₅) :
    W1 s q t₁ t₂ t₃ t₄ t₅ = 1 ↔
      (t₁ + t₂) * (t₁ * t₂ * t₃ * t₄ * t₅ / q) =
        t₁ * t₂ * t₃ * t₄ * t₅ / q - (t₁ * t₂ * t₃ * t₄ * t₅ / q) ^ 2 - s := by
  have hP : 0 < t₁ * t₂ * t₃ * t₄ * t₅ := by positivity
  have hid : t₁ * t₂ * t₃ * t₄ * t₅ / q * (W1 s q t₁ t₂ t₃ t₄ t₅ - 1) =
      (t₁ + t₂) * (t₁ * t₂ * t₃ * t₄ * t₅ / q) -
        (t₁ * t₂ * t₃ * t₄ * t₅ / q - (t₁ * t₂ * t₃ * t₄ * t₅ / q) ^ 2 - s) := by
    simp only [W1]; field_simp; ring
  have hv : t₁ * t₂ * t₃ * t₄ * t₅ / q ≠ 0 := by positivity
  rw [← sub_eq_zero, ← sub_eq_zero (a := (t₁ + t₂) * _), ← hid, mul_eq_zero]
  simp [hv]

/-- **`W₀ ≥ T` on the real locus, cubed:** for `0 < s < 1/4`, `q > 0`, `tᵢ > 0` with `W₁ = 1`,
`(t₃ + t₄ + t₅)³ ≥ qu₊³` (`lem:blp-osc`(2), the AM–GM bound). -/
theorem W0_cube_ge {s q u r t₁ t₂ t₃ t₄ t₅ : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄) (h₅ : 0 < t₅)
    (hW : W1 s q t₁ t₂ t₃ t₄ t₅ = 1) :
    q * u ^ 3 ≤ 27 * (t₃ * t₄ * t₅) ∧ 27 * (t₃ * t₄ * t₅) ≤ (t₃ + t₄ + t₅) ^ 3 := by
  refine ⟨?_, amgm3 h₃.le h₄.le h₅.le⟩
  set v := t₁ * t₂ * t₃ * t₄ * t₅ / q with hv
  have hW' := (W1_eq_iff hq h₁ h₂ h₃ h₄ h₅).mp hW
  rw [← hv] at hW'
  have hv0 : 0 < v := by positivity
  have hD : 0 < v - v ^ 2 - s := by rw [← hW']; positivity
  obtain ⟨c1, -⟩ := crit_ineq_cube h h0 h1 hD
  have hu3 : 0 < u ^ 3 := pow_pos h.u_pos 3
  have hP : t₁ * t₂ * (t₃ * t₄ * t₅) = q * v := by rw [hv]; field_simp
  have hsq := mul_le_sq_div_four t₁ t₂
  -- `4 q u³ t₁t₂ v² ≤ q u³ (t₁ + t₂)² v² = q u³ D² ≤ 108 q v³ = 108 v² t₁t₂ t₃t₄t₅`,
  -- `D = v − v² − s`
  have k1 : 4 * (q * u ^ 3) * (t₁ * t₂) * v ^ 2 ≤ 108 * v ^ 2 * (t₁ * t₂ * (t₃ * t₄ * t₅)) := by
    have a : 4 * (t₁ * t₂) ≤ (t₁ + t₂) ^ 2 := by nlinarith [sq_nonneg (t₁ - t₂)]
    have b : q * u ^ 3 * (4 * (t₁ * t₂)) * v ^ 2 ≤ q * u ^ 3 * (t₁ + t₂) ^ 2 * v ^ 2 := by
      have := mul_pos hq hu3; have := pow_pos hv0 2
      gcongr
    have c : q * u ^ 3 * (t₁ + t₂) ^ 2 * v ^ 2 = q * (u ^ 3 * (v - v ^ 2 - s) ^ 2) := by
      rw [← hW']; ring
    have d : q * (u ^ 3 * (v - v ^ 2 - s) ^ 2) ≤ q * (108 * v ^ 3) := by gcongr
    rw [hP]; nlinarith
  have hpos : 0 < 4 * (t₁ * t₂) * v ^ 2 := by positivity
  nlinarith

/-- **`W₀ ≥ T = q^{1/3}u₊` on the real locus** (`lem:blp-osc`(2)).

Follow-on paper: `lem:blp-osc`(2), `rem:blp-lines` -/
theorem W0_ge {s q u r t₁ t₂ t₃ t₄ t₅ : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄) (h₅ : 0 < t₅)
    (hW : W1 s q t₁ t₂ t₃ t₄ t₅ = 1) :
    q ^ ((3 : ℕ)⁻¹ : ℝ) * u ≤ t₃ + t₄ + t₅ := by
  obtain ⟨a, b⟩ := W0_cube_ge h h0 h1 hq h₁ h₂ h₃ h₄ h₅ hW
  have hq3 : (q ^ ((3 : ℕ)⁻¹ : ℝ)) ^ 3 = q := Real.rpow_inv_natCast_pow hq.le (by norm_num)
  have hT : 0 ≤ q ^ ((3 : ℕ)⁻¹ : ℝ) * u :=
    mul_nonneg (Real.rpow_nonneg hq.le _) h.u_pos.le
  rw [← pow_le_pow_iff_left₀ hT (by positivity) (by norm_num : (3 : ℕ) ≠ 0), mul_pow, hq3]
  linarith

/-- **The minimum is attained only at `t₁ = t₂`, `t₃ = t₄ = t₅`, `P = qu_c`** (the unique
critical point of `lem:blp-osc`(2); GI's condition 7.2(b)).

Follow-on paper: `lem:blp-osc`(2), `rem:blp-lines` -/
theorem W0_eq_imp {s q u r t₁ t₂ t₃ t₄ t₅ : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4)
    (hq : 0 < q) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h₄ : 0 < t₄) (h₅ : 0 < t₅)
    (hW : W1 s q t₁ t₂ t₃ t₄ t₅ = 1) (he : (t₃ + t₄ + t₅) ^ 3 = q * u ^ 3) :
    t₁ = t₂ ∧ t₃ = t₄ ∧ t₄ = t₅ ∧ t₁ * t₂ * t₃ * t₄ * t₅ = q * uc s := by
  obtain ⟨a, b⟩ := W0_cube_ge h h0 h1 hq h₁ h₂ h₃ h₄ h₅ hW
  have eB : 27 * (t₃ * t₄ * t₅) = q * u ^ 3 := by linarith
  obtain ⟨e34, e45⟩ := amgm3_eq h₃ h₄ h₅ (by linarith)
  set v := t₁ * t₂ * t₃ * t₄ * t₅ / q with hv
  have hW' := (W1_eq_iff hq h₁ h₂ h₃ h₄ h₅).mp hW
  rw [← hv] at hW'
  have hv0 : 0 < v := by positivity
  have hD : 0 < v - v ^ 2 - s := by rw [← hW']; positivity
  obtain ⟨c1, c2⟩ := crit_ineq_cube h h0 h1 hD
  have hu3 : 0 < u ^ 3 := pow_pos h.u_pos 3
  have hP : t₁ * t₂ * (t₃ * t₄ * t₅) = q * v := by rw [hv]; field_simp
  -- the identity of slacks
  have key : 4 * (t₁ * t₂) * v ^ 2 * (27 * (t₃ * t₄ * t₅) - q * u ^ 3) =
      q * (108 * v ^ 3 - u ^ 3 * (v - v ^ 2 - s) ^ 2) + v ^ 2 * (q * u ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) := by
    rw [← hW']; linear_combination 108 * v ^ 2 * hP
  rw [eB, sub_self, mul_zero] at key
  have s2 : 0 ≤ (t₁ + t₂) ^ 2 - 4 * (t₁ * t₂) := by nlinarith [sq_nonneg (t₁ - t₂)]
  have s3 : 0 ≤ 108 * v ^ 3 - u ^ 3 * (v - v ^ 2 - s) ^ 2 := by linarith
  have m2 : 0 ≤ v ^ 2 * (q * u ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) := by positivity
  have m3 : 0 ≤ q * (108 * v ^ 3 - u ^ 3 * (v - v ^ 2 - s) ^ 2) := by positivity
  have z3 : q * (108 * v ^ 3 - u ^ 3 * (v - v ^ 2 - s) ^ 2) = 0 := by linarith
  have z2 : v ^ 2 * (q * u ^ 3) * ((t₁ + t₂) ^ 2 - 4 * (t₁ * t₂)) = 0 := by linarith
  have z2' : (t₁ + t₂) ^ 2 - 4 * (t₁ * t₂) = 0 :=
    (mul_eq_zero.mp z2).resolve_left (by positivity)
  have z3' : 108 * v ^ 3 - u ^ 3 * (v - v ^ 2 - s) ^ 2 = 0 :=
    (mul_eq_zero.mp z3).resolve_left hq.ne'
  have hvc : v = uc s := c2 (by linarith)
  refine ⟨?_, e34, e45, ?_⟩
  · have : (t₁ - t₂) ^ 2 = 0 := by linear_combination z2'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · rw [← hvc, hv]; field_simp

/-- **The bound is attained:** at `t₁ = t₂ = (u_c − 2s)/u_c`,
`t₃ = t₄ = t₅ = (qu_c³/(u_c − 2s)²)^{1/3}` one has `W₁ = 1` and `(t₃ + t₄ + t₅)³ = qu₊³`. -/
theorem W0_attained {s q u r : ℝ} (h : IsSpec s u r) (h0 : 0 < s) (h1 : s < 1 / 4) (hq : 0 < q) :
    ∃ t₁ t₂ t₃ t₄ t₅ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ 0 < t₄ ∧ 0 < t₅ ∧
      W1 s q t₁ t₂ t₃ t₄ t₅ = 1 ∧ (t₃ + t₄ + t₅) ^ 3 = q * u ^ 3 := by
  set c := uc s
  have hc := uc_sq_add (s := s) (by linarith)
  have hlt := two_mul_lt_uc h0 h1
  have hc0 : 0 < c := by linarith
  have hm : 0 < c - 2 * s := by linarith
  obtain ⟨-, e⟩ := critVal_eq_cube h h0 h1
  set K := q * c ^ 3 / (c - 2 * s) ^ 2
  have hK : 0 < K := by positivity
  set κ := K ^ ((3 : ℕ)⁻¹ : ℝ)
  have hκ : 0 < κ := Real.rpow_pos_of_pos hK _
  have hκ3 : κ ^ 3 = K := Real.rpow_inv_natCast_pow hK.le (by norm_num)
  set τ := (c - 2 * s) / c
  have hτ : 0 < τ := by positivity
  refine ⟨τ, τ, κ, κ, κ, hτ, hτ, hκ, hκ, hκ, ?_, ?_⟩
  · have hP : τ * τ * κ * κ * κ = q * c := by
      rw [show τ * τ * κ * κ * κ = τ ^ 2 * κ ^ 3 by ring, hκ3]
      simp only [τ, K]; field_simp
    simp only [W1]; rw [hP]
    simp only [τ]; field_simp
    linear_combination hc
  · rw [show (κ + κ + κ) ^ 3 = 27 * κ ^ 3 by ring, hκ3, ← e]
    simp only [K]; ring

/-- The bordered Hessian `[[0, gᵀ], [g, κI + aJ]]`, `g = (0, 0, −τ, −τ, −τ)`. -/
def bH (κ a τ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, -τ, -τ, -τ;
     0, κ + a, a, a, a, a;
     0, a, κ + a, a, a, a;
     -τ, a, a, κ + a, a, a;
     -τ, a, a, a, κ + a, a;
     -τ, a, a, a, a, κ + a]

/-- **The Hessian block is `diag(0, 0, κ, κ, κ) + (κ/τ)((s/u + u)J + diag(τ, τ, 0, 0, 0))`**
with `a = (κ/τ)(s/u + u)`. -/
theorem bH_block {s u κ τ : ℝ} (hτ : τ ≠ 0) :
    (bH κ (κ / τ * (s / u + u)) τ).submatrix Fin.succ Fin.succ =
      Matrix.diagonal ![0, 0, κ, κ, κ] + (κ / τ) •
        ((s / u + u) • Matrix.of (fun _ _ ↦ (1 : ℝ)) + Matrix.diagonal ![τ, τ, 0, 0, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bH, Matrix.diagonal] <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
/-- **The determinant of the bordered Hessian:** `det = −3κ³τ²(κ + 2a)`, i.e.
`−3κ⁴τ(2s + τu + 2u²)/u` for `a = (κ/τ)(s/u + u)`. -/
theorem bH_det (κ a τ : ℝ) : (bH κ a τ).det = -3 * κ ^ 3 * τ ^ 2 * (κ + 2 * a) := by
  rw [bH, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

theorem bordered_det {s u κ τ : ℝ} (hτ : τ ≠ 0) (hu : u ≠ 0) :
    (bH κ (κ / τ * (s / u + u)) τ).det = -3 * κ ^ 4 * τ * (2 * s + τ * u + 2 * u ^ 2) / u := by
  rw [bH_det]; field_simp; ring

/-- **At the critical point** (`τ = (u − 2s)/u`, `s = (u² + u)/3`) **the determinant is
`κ⁴(4u² − 1)`, negative for `0 < u < 1/2`, `κ ≠ 0`**, so the critical point is non-degenerate (GI's
condition 7.2(c); `lem:blp-osc`(2)); that it is the minimum is `W0_ge`, `W0_eq_imp`.

Follow-on paper: `rem:blp-lines` -/
theorem bordered_det_crit {u κ : ℝ} (hu : 0 < u) (h2 : u < 1 / 2) :
    (bH κ (κ / ((u - 2 * ((u ^ 2 + u) / 3)) / u) * ((u ^ 2 + u) / 3 / u + u))
      ((u - 2 * ((u ^ 2 + u) / 3)) / u)).det = κ ^ 4 * (4 * u ^ 2 - 1) := by
  have hτ : (u - 2 * ((u ^ 2 + u) / 3)) / u ≠ 0 := by
    apply div_ne_zero _ hu.ne'; nlinarith
  rw [bordered_det hτ hu.ne']
  have : u - 2 * ((u ^ 2 + u) / 3) ≠ 0 := by nlinarith
  field_simp
  ring

theorem bordered_det_neg {u κ : ℝ} (hu : 0 < u) (h2 : u < 1 / 2) (hκ : κ ≠ 0) :
    κ ^ 4 * (4 * u ^ 2 - 1) < 0 := by
  have : 0 < κ ^ 4 := by positivity
  have : 4 * u ^ 2 - 1 < 0 := by nlinarith
  nlinarith

end Mirror

/-! ### (H1): the spectral margin `ρ > 1/2` -/

section Margin

open Complex

/-- **The threshold `ρ > 1/2 ⟺ s > s₁`**, `s₁ ∈ (0.0044281, 0.0044282)` the smaller root of
`21168s³ − 20952s² + 1899s − 8` (`thm:blp-H1`, Step 2). -/
theorem rho_gt_half_iff : ∃ s₁ : ℝ, (44281 / 10 ^ 7 < s₁ ∧ s₁ < 44282 / 10 ^ 7) ∧ cubS s₁ = 0 ∧
    ∀ {s u r : ℝ}, IsSpec s u r → 0 < s → s < 1 / 4 → (r < 2 * u ↔ s₁ < s) := by
  obtain ⟨s₁, -, ⟨l1, r1⟩, -, e1, -, -⟩ := cubS_roots
  refine ⟨s₁, ⟨l1, r1⟩, e1, fun {s u r} h h0 h1 ↦ ?_⟩
  have ha := lead_pos h1
  have hs := vieta_sum h
  have hp := vieta_prod h
  have key : (1 - 4 * s) ^ 2 * ((1 - 4 * s) ^ 2 * ((u ^ 3 - 8 * r ^ 3) * (r ^ 3 - 8 * u ^ 3))) =
      729 * cubS s := by
    simp only [cubS]
    linear_combination 49 * (1 - 4 * s) ^ 2 * hp -
      8 * ((1 - 4 * s) ^ 2 * (u ^ 3 - r ^ 3) - 27 * (1 - 36 * s)) * hs
  have hcube : r < 2 * u ↔ r ^ 3 < 8 * u ^ 3 := by
    rw [show (8 : ℝ) * u ^ 3 = (2 * u) ^ 3 by ring]
    exact (pow_lt_pow_iff_left₀ h.r_pos.le (by linarith [h.u_pos]) (by norm_num)).symm
  rcases lt_or_ge s (1 / 36) with hlt | hge
  · -- `u < r`, so `u³ − 8r³ < 0` and `r < 2u ⟺ cubS s > 0 ⟺ s > s₁` (`cubS` increases on `[0, 1/36]`)
    have hur := (lt_iff_lt_inv36 h h1).mpr hlt
    have hu3 : u ^ 3 < r ^ 3 := pow_lt_pow_left₀ hur h.u_pos.le (by norm_num)
    have hneg : u ^ 3 - 8 * r ^ 3 < 0 := by have := pow_pos h.r_pos 3; linarith
    have h4 : 0 < (1 - 4 * s) ^ 2 * (1 - 4 * s) ^ 2 := by positivity
    have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 36 → 0 ≤ b → b ≤ 1 / 36 →
        cubS a - cubS b = (a - b) * (21168 * (a ^ 2 + a * b + b ^ 2) - 20952 * (a + b) + 1899) ∧
          0 < 21168 * (a ^ 2 + a * b + b ^ 2) - 20952 * (a + b) + 1899 := by
      intro a b ha0 ha1 hb0 hb1
      refine ⟨by simp only [cubS]; ring, ?_⟩
      nlinarith [mul_nonneg ha0 hb0, sq_nonneg a, sq_nonneg b]
    have hs1 : s₁ ≤ 1 / 36 := by linarith
    obtain ⟨m1, m2⟩ := mono s s₁ h0.le hlt.le (by linarith) hs1
    rw [hcube]
    constructor
    · intro hr
      have : 0 < cubS s := by
        have : 0 < (u ^ 3 - 8 * r ^ 3) * (r ^ 3 - 8 * u ^ 3) := mul_pos_of_neg_of_neg hneg (by linarith)
        nlinarith
      rw [e1] at m1
      by_contra hle; push Not at hle
      nlinarith
    · intro hss
      have hc : 0 < cubS s := by rw [e1] at m1; nlinarith
      by_contra hle; push Not at hle
      have : (u ^ 3 - 8 * r ^ 3) * (r ^ 3 - 8 * u ^ 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith)
      nlinarith
  · have hru : r ≤ u := by
      rcases eq_or_lt_of_le hge with e | e
      · exact ((eq_iff_eq_inv36 h h1).mpr e.symm).symm.le
      · exact ((gt_iff_gt_inv36 h h1).mpr e).le
    constructor
    · intro _; linarith
    · intro _; linarith [h.u_pos]

/-- **`ξ₀` is the unique maximiser of `Re` exactly when `ρ > 1/2`:** the real parts of
`ξ₀, ξ₁, ξ₂, η₀, η₁, η₂, 0` are `u₊, −u₊/2, −u₊/2, −r_S, r_S/2, r_S/2, 0`.

Follow-on paper: `rem:blp-lines` -/
theorem re_lt_xi0_iff {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ((xi u 1).re < (xi u 0).re ∧ (xi u 2).re < (xi u 0).re ∧ (eta r 0).re < (xi u 0).re ∧
      (eta r 1).re < (xi u 0).re ∧ (eta r 2).re < (xi u 0).re ∧ (0 : ℂ).re < (xi u 0).re) ↔
      r < 2 * u := by
  obtain ⟨x0, x1, x2⟩ := xi_eq u
  obtain ⟨e0, e1, e2⟩ := eta_eq r
  rw [x0, x1, x2, e0, e1, e2]
  simp only [Complex.zero_re]
  constructor
  · rintro ⟨-, -, -, h, -⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Margin

end K3Atoms.BlowupPoint
