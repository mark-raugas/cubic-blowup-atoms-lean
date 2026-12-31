/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupThreefoldKTheory
public import CubicBlowupAtoms.BlowupThreefoldSlopes

/-!
# All admissible rays: the point blow-up of a cubic threefold on `(π/2, π)`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the exact
parts of `rays:cor:blp`, the decompositions of `Ỹ = Bl_p Y` attached to the admissible rays in
`(π/2, π)`, beyond arXiv:2608.12191.

Classes are taken in `H^•(Bl_p ℙ⁴)` with the pairing `BlowupThreefold.chiB`; `b = j_*O_E(−1)`,
`m = O(E − H)`, and `κ₁, κ₂` are the classes of `π^*Ku(Y)` of
`CubicBlowupAtoms.BlowupThreefoldKTheory`. The eigenvalues are `ξ₀ = u`, `ξ₁ = −u`, `η₀ = −ir`,
`η₁ = ir`, `0`, and `β = arg(u + ir)`.

## Main definitions

* `lmut Y X = [X] − χ(Y, X)[Y]`; `atom1 = [L_b κ₁]`, `atom2 = [L_b κ₂]`;
* `seqC`: `⟨m, O(2E − H) | b, O⟩` and `seqD`: `⟨j_*O_E(−2), m | O(E), b⟩`, with `atom1, atom2`
  in the positions `2, 3`;
* `NumEq`: equality for all Euler pairings.

## Main results

* `gramC_eq`, `gramD_eq`: the Euler matrices, block upper triangular with unit diagonal on the
  exceptional classes; `semiorth_C`, `semiorth_D`.
* `lmut_b_O` (`[L_b O] = [O(E)]`), `chain_blt`, `chain_blt_unique`
  (`[L_{⟨b, π^*Ku⟩} O(−E)] = +[O(2E − H)]`, the tie at `π/2`), `lmut_m`
  (`[L_m O(2E − H)] = +[j_*O_E(−2)]`, the tie at `π − β`).
* `rot_atom1`, `rot_atom2`: the rotation at `π`, `[L_m L_b κ] = Ψκ ⊗ O(E − H)`.
* `order_C`, `order_D`: the slope orders on `(π/2, π − β)` and `(π − β, π)`.

## What stays a hypothesis

That these are the classes of the objects, the categorical mutations, and the analytic statement
that a decomposition is the one attached to a ray are not formalized.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`; Remark `rem:natural-sod-threefold`
-/

@[expose] public section

namespace K3Atoms.Rays.BlowupThreefold

open K3Atoms.BlowupThreefold Finset
open K3Atoms.BlowupThreefold.BTR (cst xx EE)

/-! ### Classes -/

/-- `[L_Y X] = [X] − χ(Y, X)[Y]`. -/
def lmut (Y X : BTR) : BTR := X - cst (chiB Y X) * Y

/-- `b = j_*O_E(−1)`. -/
def b : BTR := jO (-1)
/-- `m = O(E − H)`. -/
def m : BTR := chLB (-1) 1
/-- `[L_b κ₁]`. -/
def atom1 : BTR := lmut b kap1
/-- `[L_b κ₂]`. -/
def atom2 : BTR := lmut b kap2

theorem chi_b_kap : chiB b kap1 = -6 ∧ chiB b kap2 = -27 := by
  constructor <;> norm_num [b, kap1, kap2, jO, pO, gchi, Pchi, binom3]

theorem atom1_eq : atom1 = kap1 + cst 6 * b := by
  rw [atom1, lmut, chi_b_kap.1]; ext <;> simp
theorem atom2_eq : atom2 = kap2 + cst 27 * b := by
  rw [atom2, lmut, chi_b_kap.2]; ext <;> simp

/-- Numerical equality: equal Euler pairings with every ambient class, on both sides. -/
def NumEq (x y : BTR) : Prop := ∀ z, chiB x z = chiB y z ∧ chiB z x = chiB z y

/-- Classes that differ by a multiple of the top class `x³E` of `Bl_p ℙ⁴` are numerically equal. -/
theorem numEq_of_top {x y : BTR} (q : ℚ) (h : x = y + cst q * (xx ^ 3 * EE)) : NumEq x y := by
  intro z
  rw [h]
  exact ⟨by rw [chiB_add_left, chiB_top_left, add_zero],
    by rw [chiB_add_right, chiB_top_right, add_zero]⟩

/-- Classes that differ by an element `p(x³ − 2x²E) + q x³E` of the annihilator of `[Ỹ]` in
`H^•(Bl_p ℙ⁴)` (`annL_iff`) are numerically equal. -/
theorem numEq_of_ann {x y : BTR} (p q : ℚ)
    (h : x = y + (cst p * (xx ^ 3 - cst 2 * (xx ^ 2 * EE)) + cst q * (xx ^ 3 * EE))) :
    NumEq x y := by
  intro z
  have h1 : chiB (xx ^ 3 - cst 2 * (xx ^ 2 * EE)) z = 0 := by
    simp [chiB, intB, tdL_eq, dual, pow_succ, xx, EE]; ring
  have h2 : chiB z (xx ^ 3 - cst 2 * (xx ^ 2 * EE)) = 0 := by
    simp [chiB, intB, tdL_eq, dual, pow_succ, xx, EE]; ring
  rw [h, chiB_add_left, chiB_add_left, chiB_add_right, chiB_add_right, chiB_top_left,
    chiB_top_right, chiB_cst_mul_left, chiB_cst_mul_right, h1, h2]
  constructor <;> ring

/-! ### The decompositions -/

/-- `⟨O(E − H), O(2E − H) | j_*O_E(−1), O⟩`, on `(π/2, π − β)`. -/
def seqC : Fin 6 → BTR := ![m, chLB (-1) 2, atom1, atom2, b, pO 0]
/-- `⟨j_*O_E(−2), O(E − H) | O(E), j_*O_E(−1)⟩`, on `(π − β, π)`. -/
def seqD : Fin 6 → BTR := ![jO (-2), m, atom1, atom2, chLB 0 1, b]

/-- **The Euler matrices `χ(E_i, E_j)` of the two decompositions:** block upper triangular, unit
diagonal on the four exceptional classes, the block of `π^*Ku(Y)` in the middle. -/
theorem gramC_eq : (Matrix.of fun i j ↦ chiB (seqC i) (seqC j)) =
    !![1, 1, 9, 45, 1, 4; 0, 1, 3, 18, 3, 1; 0, 0, -9, -36, 6, 3; 0, 0, -45, -189, 27, 9;
      0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seqC, atom1_eq, atom2_eq, m, b, kap1, kap2, jO, pO, chiB_chLB, gchi, Pchi, binom3]

theorem gramD_eq : (Matrix.of fun i j ↦ chiB (seqD i) (seqD j)) =
    !![1, -1, -6, -27, -1, 2; 0, 1, 9, 45, 5, 1; 0, 0, -9, -36, 9, 6; 0, 0, -45, -189, 36, 27;
      0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seqD, atom1_eq, atom2_eq, m, b, kap1, kap2, jO, pO, chiB_chLB, gchi, Pchi, binom3]

/-- Numerical semiorthogonality with the atom classes in the positions `2, 3`:
`χ(d_j, d_i) = 0` for `i < j` unless both are atom classes, and `χ(d_i, d_i) = 1` for the other
four. -/
def Semiorth (d : Fin 6 → BTR) : Prop :=
  (∀ i j : Fin 6, i < j → ¬(i = 2 ∧ j = 3) → chiB (d j) (d i) = 0) ∧
    ∀ i, i ≠ 2 → i ≠ 3 → chiB (d i) (d i) = 1

/-- **`⟨O(E − H), O(2E − H) | j_*O_E(−1), O⟩` and `⟨j_*O_E(−2), O(E − H) | O(E), j_*O_E(−1)⟩`, with
`L_b π^*Ku(Y)` at the bar, are numerically semiorthogonal**, and `χ(E, E) = 1`. -/
theorem semiorth_C : Semiorth seqC := by
  have h : ∀ i j, chiB (seqC i) (seqC j) = _ := fun i j ↦ congrFun (congrFun gramC_eq i) j
  refine ⟨fun i j h1 h2 ↦ ?_, fun i h1 h2 ↦ ?_⟩ <;> rw [h]
  · revert h1 h2; fin_cases i <;> fin_cases j <;> simp
  · revert h1 h2; fin_cases i <;> simp

theorem semiorth_D : Semiorth seqD := by
  have h : ∀ i j, chiB (seqD i) (seqD j) = _ := fun i j ↦ congrFun (congrFun gramD_eq i) j
  refine ⟨fun i j h1 h2 ↦ ?_, fun i h1 h2 ↦ ?_⟩ <;> rw [h]
  · revert h1 h2; fin_cases i <;> fin_cases j <;> simp
  · revert h1 h2; fin_cases i <;> simp

/-! ### The mutations at `π/2`, `π − β` and `π` -/

/-- **`[L_b O] = [O(E)]`.** -/
theorem lmut_b_O : lmut b (pO 0) = chLB 0 1 := by
  have h : chiB b (pO 0) = -1 := by norm_num [b, jO, pO, gchi, Pchi, binom3]
  rw [lmut, h]; simp only [b, jO, pO, chLB_eq]; ext <;> simp

/-- **`[L_m O(2E − H)] = +[j_*O_E(−2)]`.** -/
theorem lmut_m : lmut m (chLB (-1) 2) = jO (-2) := by
  have h : chiB m (chLB (-1) 2) = 1 := by norm_num [m, gchi, Pchi, binom3]
  rw [lmut, h]; simp only [m, jO, chLB_eq]; ext <;> simp <;> norm_num

/-- **The tie at `π/2`: `[L_{⟨b, π^*Ku⟩} O(−E)] = +[O(2E − H)]`.** Numerically
`[O(2E − H)] = [O(−E)] + 3[b] + 3κ₁ − (2/3)κ₂`, and `χ(b, −) = χ(κ₁, −) = χ(κ₂, −) = 0` on it. -/
theorem chain_blt : NumEq (chLB (-1) 2)
      (chLB 0 (-1) + cst 3 * b + cst 3 * kap1 - cst (2 / 3) * kap2) ∧
    chiB b (chLB (-1) 2) = 0 ∧ chiB kap1 (chLB (-1) 2) = 0 ∧ chiB kap2 (chLB (-1) 2) = 0 := by
  refine ⟨numEq_of_ann ((chLB (-1) 2).p3 -
    (chLB 0 (-1) + cst 3 * b + cst 3 * kap1 - cst (2 / 3) * kap2).p3) ((chLB (-1) 2).q3 -
    (chLB 0 (-1) + cst 3 * b + cst 3 * kap1 - cst (2 / 3) * kap2).q3) ?_, ?_, ?_, ?_⟩
  · simp only [b, kap1, kap2, jO, pO, chLB_eq]
    ext <;> simp [pow_succ, xx, EE] <;> norm_num
  all_goals norm_num [b, kap1, kap2, jO, pO, gchi, Pchi, binom3]

/-- **Uniqueness:** a class `[O(−E)] + s[b] + tκ₁ + t'κ₂` with
`χ(b, −) = χ(κ₁, −) = χ(κ₂, −) = 0` is numerically `[O(2E − H)]`. -/
theorem chain_blt_unique (s t t' : ℚ)
    (h0 : chiB b (chLB 0 (-1) + cst s * b + cst t * kap1 + cst t' * kap2) = 0)
    (h1 : chiB kap1 (chLB 0 (-1) + cst s * b + cst t * kap1 + cst t' * kap2) = 0)
    (h2 : chiB kap2 (chLB 0 (-1) + cst s * b + cst t * kap1 + cst t' * kap2) = 0) :
    NumEq (chLB (-1) 2) (chLB 0 (-1) + cst s * b + cst t * kap1 + cst t' * kap2) := by
  norm_num [b, kap1, kap2, jO, pO, gchi, Pchi, binom3] at h0 h1 h2
  have ht : t = 3 := by linarith
  have ht' : t' = -(2 / 3) := by linarith
  have hs : s = 3 := by linarith
  rw [ht, ht', hs, show chLB 0 (-1) + cst 3 * b + cst 3 * kap1 + cst (-(2 / 3)) * kap2 =
    chLB 0 (-1) + cst 3 * b + cst 3 * kap1 - cst (2 / 3) * kap2 by ext <;> simp <;> ring]
  exact chain_blt.1

/-- **The rotation at `π`:** numerically `[L_m L_b κ₁] = (−5κ₁ + κ₂) ⊗ O(E − H)` and
`[L_m L_b κ₂] = (−21κ₁ + 4κ₂) ⊗ O(E − H)`, the matrix of `Ψ` (`PsiM`, determinant `1`). -/
theorem rot_atom1 : NumEq (lmut m atom1) (chLB (-1) 1 * (cst (-5) * kap1 + kap2)) := by
  have h : chiB m atom1 = 9 := by
    norm_num [atom1_eq, m, b, kap1, jO, pO, gchi, Pchi, binom3]
  rw [lmut, h, atom1_eq]
  refine numEq_of_top ((kap1 + cst 6 * b - cst 9 * m).q3 -
    (chLB (-1) 1 * (cst (-5) * kap1 + kap2)).q3) ?_
  simp only [m, b, kap1, kap2, jO, pO, chLB_eq]
  ext <;> simp [pow_succ, xx, EE] <;> norm_num

theorem rot_atom2 : NumEq (lmut m atom2) (chLB (-1) 1 * (cst (-21) * kap1 + cst 4 * kap2)) := by
  have h : chiB m atom2 = 45 := by
    norm_num [atom2_eq, m, b, kap2, jO, pO, gchi, Pchi, binom3]
  rw [lmut, h, atom2_eq]
  refine numEq_of_top ((kap2 + cst 27 * b - cst 45 * m).q3 -
    (chLB (-1) 1 * (cst (-21) * kap1 + cst 4 * kap2)).q3) ?_
  simp only [m, b, kap1, kap2, jO, pO, chLB_eq]
  ext <;> simp [pow_succ, xx, EE] <;> norm_num

/-! ### The slopes on `(π/2, π)` -/

section Slopes

open Real

/-- `StrictMono` of five reals from the four consecutive inequalities. -/
theorem strictMono5 {f : Fin 5 → ℝ} (h0 : f 0 < f 1) (h1 : f 1 < f 2) (h2 : f 2 < f 3)
    (h3 : f 3 < f 4) : StrictMono f := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  exacts [h0, h1, h2, h3]

variable {u r θ : ℝ}

/-- `r cos θ < u sin θ ⟺ β < θ` for `0 < θ < π/2` (the companion of `sin_lt_cos_iff`). -/
theorem cos_lt_sin_iff (hu : 0 < u) (hr : 0 < r) (h0 : 0 < θ) (h1 : θ < π / 2) :
    r * Real.cos θ < u * Real.sin θ ↔ beta3 u r < θ := by
  have e : beta3 r u = π / 2 - beta3 u r := by
    rw [beta3_eq_arctan hu, beta3_eq_arctan hr, ← Real.arctan_inv_of_pos (by positivity), inv_div]
  have h := sin_lt_cos_iff (u := r) (r := u) hr (θ := π / 2 - θ) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, e] at h
  rw [h]; constructor <;> intro <;> linarith

/-- `x < y ⟺ πx < πy`. -/
theorem lt_iff_pi_mul {x y : ℝ} : x < y ↔ π * x < π * y :=
  (mul_lt_mul_iff_of_pos_left Real.pi_pos).symm

/-- **On `(π/2, π − β)`** the slopes of `ξ₁, η₀, 0, η₁, ξ₀` increase, in the order of
`⟨O(E − H), O(2E − H) | j_*O_E(−1), O⟩`. -/
theorem order_C (hu : 0 < u) (hr : 0 < r) (h0 : π / 2 < θ) (h1 : θ < π - beta3 u r) :
    StrictMono ![NaturalSOD.slope θ (xi1 u), NaturalSOD.slope θ (eta0 r), NaturalSOD.slope θ 0,
      NaturalSOD.slope θ (eta1 r), NaturalSOD.slope θ (xi0 u)] := by
  have hβ := beta3_pos hu hr
  have key := (cos_lt_sin_iff hu hr (θ := π - θ) (by linarith) (by linarith)).2 (by linarith)
  have hc : 0 < r * Real.cos (π - θ) :=
    mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  rw [Real.sin_pi_sub, Real.cos_pi_sub] at key
  rw [Real.cos_pi_sub] at hc
  obtain ⟨a1, a2, a3, a4⟩ := slopes u r θ
  apply strictMono5 <;> rw [lt_iff_pi_mul] <;> simp only [Matrix.cons_val, NaturalSOD.slope_zero,
    mul_zero, a1, a2, a3, a4] <;> linarith

/-- **On `(π − β, π)`** the slopes of `η₀, ξ₁, 0, ξ₀, η₁` increase, in the order of
`⟨j_*O_E(−2), O(E − H) | O(E), j_*O_E(−1)⟩`. -/
theorem order_D (hu : 0 < u) (h0 : π - beta3 u r < θ) (h1 : θ < π) :
    StrictMono ![NaturalSOD.slope θ (eta0 r), NaturalSOD.slope θ (xi1 u), NaturalSOD.slope θ 0,
      NaturalSOD.slope θ (xi0 u), NaturalSOD.slope θ (eta1 r)] := by
  have hβ := beta3_lt (r := r) hu
  have key := (sin_lt_cos_iff (r := r) hu (θ := π - θ) (by linarith) (by linarith)).2
    (by linarith)
  have hs : 0 < u * Real.sin (π - θ) :=
    mul_pos hu (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [Real.sin_pi_sub, Real.cos_pi_sub] at key
  rw [Real.sin_pi_sub] at hs
  obtain ⟨a1, a2, a3, a4⟩ := slopes u r θ
  apply strictMono5 <;> rw [lt_iff_pi_mul] <;> simp only [Matrix.cons_val, NaturalSOD.slope_zero,
    mul_zero, a1, a2, a3, a4] <;> linarith

end Slopes

end K3Atoms.Rays.BlowupThreefold
