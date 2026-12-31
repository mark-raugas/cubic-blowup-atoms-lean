/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.CubicKTheory
public import K3Atoms.NaturalSOD
public import CubicBlowupAtoms.RaysMutation

/-!
# All admissible rays: the cubic fourfold and the cubic threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the exact
parts of `rays:cor:X` and Table `rays:tab:X` (the decompositions attached to the admissible rays of
a cubic fourfold `X`, on `(0, 2π/3)`), `rays:prop:ties` and Remark `rays:rem:X-ties` (the limiting
gaps at the tie rays) and `rays:cor:Y` (the cubic threefold `Y`, on `(0, π)`), beyond
arXiv:2608.12191.

Classes are ambient classes with the Hirzebruch–Riemann–Roch pairings `CubicKTheory.chi4`
(fourfold) and `KrzSelection.chi` (threefold); `λ₁, λ₂` and `ξ₁, ξ₂` are the classes of
`CubicKTheory` in the atom. Eigenvalues: `9, 9ζ₃, 9ζ₃²` and `0` for `X`; `T, −T` and `0` for `Y`.

## Main definitions

* `lmut4`, `rmut4`, `lmut3`: `[L_Y X] = [X] − χ(Y, X)[Y]`, `[R_Y X] = [X] − χ(X, Y)[Y]`;
* `twist4 m`, `twist3 m`: `− ⊗ O(m)`;
* `M4 = [L_O O(1)]`, `N4 = [R_{O(−1)} O(−2)]`;
* `dX1, …, dX5`: the decompositions on `(0, π/6)`, `(π/6, π/3)`, `(π/3, π/2)`, `(π/2, 2π/3)`,
  `(2π/3, 5π/6)`; `dY1`, `dY2`: those on `(0, π)`, `(π, 2π)`;
* `Semiorth4 p d`, `Semiorth3 p d`: numerical semiorthogonality with `χ(E, E) = 1`, the atom
  classes in the positions `p`, `p + 1`.

## Main results

* Fourfold, classes: `M4_eq`, `N4_eq`, `N4_mutation` (`[L_𝒜 L_O O(1)] = +[R_{O(−1)} O(−2)]`),
  `N4_unique`, `lmut_N4` (`[L_{O(−1)} R_{O(−1)} O(−2)] = [O(−2)]`).
* Fourfold, decompositions: `semiorth_X1`, …, `semiorth_X5`, `dX5_eq_twist`; rotation:
  `rot4_lam1`, `rot4_lam2`, `rot4_span`.
* Fourfold, slopes: `order_X1`, …, `order_X4`.
* Ties: `tie_gap_gt_one_iff`, `tie_gap_pos_iff`, `tie_gap_neg`, `tie_lifts_partition`.
* Threefold: `semiorth_Y1`, `semiorth_Y2`, `slope_T`, `order_Y`, `chain_Y`
  (`[L_{⟨O(−1), Ku⟩} O] = −[O(−2)]`), `chain_Y_unique`, `rot3_xi1`, `rot3_xi2`, `rot3_span`.

## What stays a hypothesis

That these classes are the classes of the objects, the categorical mutations, and the analytic
statement that the decomposition is the one attached to the ray are not formalized.

## References

* arXiv:2608.12191v4, §`sec:cubic`: Proposition `prop:natural-sod`, Lemma `lem:zero-sector`,
  Remark `rem:natural-sod-threefold`
-/

@[expose] public section

namespace K3Atoms.Rays

open Finset KrzSelection CubicKTheory

/-! ### The fourfold: classes -/

/-- `[L_Y X] = [X] − χ(Y, X)[Y]` on the fourfold. -/
def lmut4 (Y X : ℕ → ℚ) : ℕ → ℚ := fun m ↦ X m - chi4 Y X * Y m
/-- `[R_Y X] = [X] − χ(X, Y)[Y]` on the fourfold. -/
def rmut4 (Y X : ℕ → ℚ) : ℕ → ℚ := fun m ↦ X m - chi4 X Y * Y m
/-- `− ⊗ O(k)` on the fourfold, truncated at `h⁴`. -/
def twist4 (k : ℚ) (v : ℕ → ℚ) : ℕ → ℚ :=
  cls5 (tmul v (chO4 k) 0) (tmul v (chO4 k) 1) (tmul v (chO4 k) 2) (tmul v (chO4 k) 3)
    (tmul v (chO4 k) 4)

/-- `[L_O O(1)]`. -/
def M4 : ℕ → ℚ := lmut4 (chO4 0) (chO4 1)
/-- `[R_{O(−1)} O(−2)]`. -/
def N4 : ℕ → ℚ := rmut4 (chO4 (-1)) (chO4 (-2))

/-- Proves an identity of classes on the fourfold, coefficient by coefficient. -/
macro "cls5_tac" : tactic => `(tactic| (
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [chO4, lam1_eq, lam2_eq, lmut4, rmut4, twist4, tmul, sum_range_succ, chi4_cls, cls5] <;>
    norm_num))

/-- **`[L_O O(1)] = [O(1)] − 6[O]`.** -/
theorem M4_eq : M4 = fun m ↦ chO4 1 m - 6 * chO4 0 m := by
  have h : chi4 (chO4 0) (chO4 1) = 6 := chi4_O_table.2.2.2.2.1
  funext m; rw [M4, lmut4, h]

/-- **`[R_{O(−1)} O(−2)] = [O(−2)] − 6[O(−1)]`.** -/
theorem N4_eq : N4 = fun m ↦ chO4 (-2) m - 6 * chO4 (-1) m := by
  have h : chi4 (chO4 (-2)) (chO4 (-1)) = 6 := by simp only [chO4, chi4_cls]; norm_num
  funext m; rw [N4, rmut4, h]

theorem M4_cls : M4 = cls5 (-5) 1 (1 / 2) (1 / 6) (1 / 24) := by
  rw [M4_eq]; cls5_tac

theorem N4_cls : N4 = cls5 (-5) 4 (-1) (-1 / 3) (5 / 12) := by
  rw [N4_eq]; cls5_tac

/-- **`[L_𝒜 L_O O(1)] = +[R_{O(−1)} O(−2)]`:** `[R_{O(−1)} O(−2)] = [L_O O(1)] + 3λ₁ + 3λ₂`, and it
satisfies `χ(λ₁, −) = χ(λ₂, −) = 0`.

Follow-on paper: `rays:tab:X` -/
theorem N4_mutation : N4 = (fun m ↦ M4 m + 3 * lam1 m + 3 * lam2 m) ∧
    chi4 lam1 N4 = 0 ∧ chi4 lam2 N4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_cls, M4_cls]; cls5_tac
  · rw [N4_cls, lam1_eq, chi4_cls]; norm_num
  · rw [N4_cls, lam2_eq, chi4_cls]; norm_num

/-- **Uniqueness:** `[L_O O(1)] + aλ₁ + bλ₂` with `χ(λ₁, −) = χ(λ₂, −) = 0` is
`[R_{O(−1)} O(−2)]`. -/
theorem N4_unique (a b : ℚ) (h1 : chi4 lam1 (fun m ↦ M4 m + a * lam1 m + b * lam2 m) = 0)
    (h2 : chi4 lam2 (fun m ↦ M4 m + a * lam1 m + b * lam2 m) = 0) :
    (fun m ↦ M4 m + a * lam1 m + b * lam2 m) = N4 := by
  have e : (fun m ↦ M4 m + a * lam1 m + b * lam2 m) = cls5 (-5 + 3 * a - 3 * b) (1 - a + 2 * b)
      (1 / 2 - a / 2) (1 / 6 + a / 6 - b / 3) (1 / 24 + a / 8) := by
    rw [M4_cls, lam1_eq, lam2_eq]
    funext m
    rcases m with _ | _ | _ | _ | _ | m <;> simp [cls5] <;> ring
  rw [e, lam1_eq, chi4_cls] at h1
  rw [e, lam2_eq, chi4_cls] at h2
  have ha : a = 3 := by linarith
  have hb : b = 3 := by linarith
  rw [N4_mutation.1, ha, hb]

/-- **`[L_{O(−1)} R_{O(−1)} O(−2)] = [O(−2)]`** (the tie at `π/2`). -/
theorem lmut_N4 : lmut4 (chO4 (-1)) N4 = chO4 (-2) := by
  rw [N4_cls]; cls5_tac

/-! ### The fourfold: the decompositions -/

/-- Numerical semiorthogonality of five classes, with the atom classes in the positions `p`,
`p + 1`: `χ(d_j, d_i) = 0` for `i < j` unless both are atom classes, and `χ(d_i, d_i) = 1` for the
other three. -/
def Semiorth4 (p : Fin 5) (d : Fin 5 → ℕ → ℚ) : Prop :=
  (∀ i j : Fin 5, i < j → ¬(i = p ∧ j = p + 1) → chi4 (d j) (d i) = 0) ∧
    ∀ i, i ≠ p → i ≠ p + 1 → chi4 (d i) (d i) = 1

/-- `⟨O(−1) | O, O(1)⟩`, on `(0, π/6)`; the bar marks the atom classes `λ₁, λ₂`. -/
def dX1 : Fin 5 → ℕ → ℚ := ![chO4 (-1), lam1, lam2, chO4 0, chO4 1]
/-- `⟨O(−1) | L_O O(1), O⟩`, on `(π/6, π/3)`. -/
def dX2 : Fin 5 → ℕ → ℚ := ![chO4 (-1), lam1, lam2, M4, chO4 0]
/-- `⟨O(−1), R_{O(−1)} O(−2) | O⟩`, on `(π/3, π/2)`. -/
def dX3 : Fin 5 → ℕ → ℚ := ![chO4 (-1), N4, lam1, lam2, chO4 0]
/-- `⟨O(−2), O(−1) | O⟩`, on `(π/2, 2π/3)`. -/
def dX4 : Fin 5 → ℕ → ℚ := ![chO4 (-2), chO4 (-1), lam1, lam2, chO4 0]
/-- `⟨O(−2) | O(−1), O⟩` with the atom classes `L_{O(−1)} λ₁, L_{O(−1)} λ₂`, on
`(2π/3, 5π/6)`. -/
def dX5 : Fin 5 → ℕ → ℚ :=
  ![chO4 (-2), lmut4 (chO4 (-1)) lam1, lmut4 (chO4 (-1)) lam2, chO4 (-1), chO4 0]

theorem lmut4_lam1_cls : lmut4 (chO4 (-1)) lam1 = cls5 (-3) 5 (-7 / 2) (7 / 6) (-1 / 8) := by
  cls5_tac

theorem lmut4_lam2_cls : lmut4 (chO4 (-1)) lam2 = cls5 0 (-1) (3 / 2) (-5 / 6) (1 / 8) := by
  cls5_tac

/-- Proves `Semiorth4 p d` for an explicit collection. -/
macro "sod4_tac" d:ident : tactic => `(tactic| (
  refine ⟨fun i j h1 h2 ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert h1; decide)
      | (exfalso; exact h2 ⟨rfl, rfl⟩)
      | (simp only [$d:ident, M4_cls, N4_cls, lmut4_lam1_cls, lmut4_lam2_cls]
         simp [chO4, lam1_eq, lam2_eq, chi4_cls] <;> norm_num)
  · fin_cases i <;>
      first
      | (exfalso; exact h1 rfl)
      | (exfalso; exact h2 rfl)
      | (simp only [$d:ident, M4_cls, N4_cls, lmut4_lam1_cls, lmut4_lam2_cls]
         simp [chO4, lam1_eq, lam2_eq, chi4_cls] <;> norm_num)))

/-- **The decompositions on the intervals of `(0, 5π/6)` are numerically semiorthogonal**, with
`χ(E, E) = 1` for the three exceptional classes: `⟨O(−1) | O, O(1)⟩`, `⟨O(−1) | L_O O(1), O⟩`,
`⟨O(−1), R_{O(−1)} O(−2) | O⟩`, `⟨O(−2), O(−1) | O⟩` and `⟨O(−2) | O(−1), O⟩` (atom
`L_{O(−1)} 𝒜`).

Follow-on paper: `rays:tab:X` -/
theorem semiorth_X1 : Semiorth4 1 dX1 := by sod4_tac dX1
theorem semiorth_X2 : Semiorth4 1 dX2 := by sod4_tac dX2
theorem semiorth_X3 : Semiorth4 2 dX3 := by sod4_tac dX3
theorem semiorth_X4 : Semiorth4 2 dX4 := by sod4_tac dX4
theorem semiorth_X5 : Semiorth4 1 dX5 := by sod4_tac dX5

/-! ### The fourfold: rotation at `2π/3` -/

/-- **`[L_{O(−1)} λ₁] = λ₂ ⊗ O(−1)`, `[L_{O(−1)} λ₂] = −(λ₁ + λ₂) ⊗ O(−1)`.**

Follow-on paper: `rays:tab:X` -/
theorem rot4_lam1 : lmut4 (chO4 (-1)) lam1 = twist4 (-1) lam2 := by cls5_tac

theorem rot4_lam2 : lmut4 (chO4 (-1)) lam2 = -twist4 (-1) lam1 - twist4 (-1) lam2 := by
  cls5_tac

/-- `span(b, −a − b) = span(a, b)`. -/
theorem span_rot {V : Type*} [AddCommGroup V] (a b : V) :
    Submodule.span ℤ {b, -a - b} = Submodule.span ℤ {a, b} := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl)
  · exact Submodule.subset_span (by simp)
  · exact sub_mem (neg_mem (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
  · have h1 : b ∈ Submodule.span ℤ {b, -x - b} := Submodule.subset_span (by simp)
    have h2 : -x - b ∈ Submodule.span ℤ {b, -x - b} := Submodule.subset_span (by simp)
    have h3 := neg_mem (add_mem h2 h1)
    simpa using h3
  · exact Submodule.subset_span (by simp)

/-- **Rotation:** the lattice spanned by `[L_{O(−1)} λ₁], [L_{O(−1)} λ₂]` is the lattice spanned by
`λ₁ ⊗ O(−1), λ₂ ⊗ O(−1)`.

Follow-on paper: `rays:tab:X` -/
theorem rot4_span : Submodule.span ℤ {lmut4 (chO4 (-1)) lam1, lmut4 (chO4 (-1)) lam2} =
    Submodule.span ℤ {twist4 (-1) lam1, twist4 (-1) lam2} := by
  rw [rot4_lam1, rot4_lam2, span_rot]

/-- `[O(k)] ⊗ O(m) = [O(k + m)]`. -/
theorem twist4_chO4 (m k : ℚ) : twist4 m (chO4 k) = chO4 (k + m) := by
  funext i
  rcases i with _ | _ | _ | _ | _ | i <;>
    simp [chO4, twist4, tmul, sum_range_succ, cls5] <;> ring

/-- **The decomposition on `(2π/3, 5π/6)` is the one on `(0, π/6)` tensored with `O(−1)`:** the
exceptional classes agree, and the atom classes span the same lattice (`rot4_span`).

Follow-on paper: `rays:tab:X` -/
theorem dX5_eq_twist : dX5 0 = twist4 (-1) (dX1 0) ∧ dX5 3 = twist4 (-1) (dX1 3) ∧
    dX5 4 = twist4 (-1) (dX1 4) ∧
    Submodule.span ℤ {dX5 1, dX5 2} =
      Submodule.span ℤ {twist4 (-1) (dX1 1), twist4 (-1) (dX1 2)} := by
  refine ⟨?_, ?_, ?_, rot4_span⟩
  · change chO4 (-2) = twist4 (-1) (chO4 (-1)); rw [twist4_chO4]; norm_num
  · change chO4 (-1) = twist4 (-1) (chO4 0); rw [twist4_chO4]; norm_num
  · change chO4 0 = twist4 (-1) (chO4 1); rw [twist4_chO4]; norm_num

/-! ### The fourfold: the slopes -/

section SlopesX

open Real NaturalSOD

variable {θ : ℝ}

/-- `c_9 = 9 sin θ/π`, `c_{9ζ₃} = −9 sin(2π/3 − θ)/π`, `c_{9ζ₃²} = 9 sin(π/3 − θ)/π`, `c_0 = 0`. -/
theorem slopes_X (θ : ℝ) : slope θ 9 = 9 / π * sin θ ∧
    slope θ (9 * zeta3) = 9 / π * -sin (2 * π / 3 - θ) ∧
    slope θ (9 * zeta3 ^ 2) = 9 / π * sin (π / 3 - θ) ∧ slope θ 0 = 9 / π * 0 := by
  rw [slope_9, slope_9z, slope_9z2, slope_zero]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The order of four slopes from the order of the four sines. -/
theorem order_of_sines {f g : Fin 4 → ℝ} (hf : ∀ i, f i = 9 / π * g i)
    (h0 : g 0 < g 1) (h1 : g 1 < g 2) (h2 : g 2 < g 3) : StrictMono f := by
  have hc : 0 < 9 / π := by positivity
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rw [hf, hf]
  refine mul_lt_mul_of_pos_left ?_ hc
  fin_cases i
  exacts [h0, h1, h2]

/-- **On `(0, π/6)`:** `−sin(2π/3 − θ) < 0 < sin θ < sin(π/3 − θ)`; the slopes of `9ζ₃, 0, 9, 9ζ₃²`
increase in the order of `⟨O(−1) | O, O(1)⟩`.

Follow-on paper: `rays:tab:X` -/
theorem order_X1 (h0 : 0 < θ) (h1 : θ < π / 6) :
    (-sin (2 * π / 3 - θ) < 0 ∧ 0 < sin θ ∧ sin θ < sin (π / 3 - θ)) ∧
      StrictMono ![slope θ (9 * zeta3), slope θ 0, slope θ 9, slope θ (9 * zeta3 ^ 2)] := by
  have hπ := pi_pos
  have a : -sin (2 * π / 3 - θ) < 0 :=
    neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have b : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c : sin θ < sin (π / 3 - θ) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  obtain ⟨e1, e2, e3, e4⟩ := slopes_X θ
  refine ⟨⟨a, b, c⟩, order_of_sines (g := ![-sin (2 * π / 3 - θ), 0, sin θ, sin (π / 3 - θ)])
    (fun i ↦ ?_) a b c⟩
  fin_cases i
  exacts [e2, e4, e1, e3]

/-- **On `(π/6, π/3)`:** `−sin(2π/3 − θ) < 0 < sin(π/3 − θ) < sin θ`; the slopes of
`9ζ₃, 0, 9ζ₃², 9` increase in the order of `⟨O(−1) | L_O O(1), O⟩`.

Follow-on paper: `rays:tab:X` -/
theorem order_X2 (h0 : π / 6 < θ) (h1 : θ < π / 3) :
    (-sin (2 * π / 3 - θ) < 0 ∧ 0 < sin (π / 3 - θ) ∧ sin (π / 3 - θ) < sin θ) ∧
      StrictMono ![slope θ (9 * zeta3), slope θ 0, slope θ (9 * zeta3 ^ 2), slope θ 9] := by
  have hπ := pi_pos
  have a : -sin (2 * π / 3 - θ) < 0 :=
    neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have b : 0 < sin (π / 3 - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c : sin (π / 3 - θ) < sin θ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  obtain ⟨e1, e2, e3, e4⟩ := slopes_X θ
  refine ⟨⟨a, b, c⟩, order_of_sines (g := ![-sin (2 * π / 3 - θ), 0, sin (π / 3 - θ), sin θ])
    (fun i ↦ ?_) a b c⟩
  fin_cases i
  exacts [e2, e4, e3, e1]

/-- **On `(π/3, π/2)`:** `−sin(2π/3 − θ) < sin(π/3 − θ) < 0 < sin θ`; the slopes of
`9ζ₃, 9ζ₃², 0, 9` increase in the order of `⟨O(−1), R_{O(−1)} O(−2) | O⟩`.

Follow-on paper: `rays:tab:X` -/
theorem order_X3 (h0 : π / 3 < θ) (h1 : θ < π / 2) :
    (-sin (2 * π / 3 - θ) < sin (π / 3 - θ) ∧ sin (π / 3 - θ) < 0 ∧ 0 < sin θ) ∧
      StrictMono ![slope θ (9 * zeta3), slope θ (9 * zeta3 ^ 2), slope θ 0, slope θ 9] := by
  have hπ := pi_pos
  have a : -sin (2 * π / 3 - θ) < sin (π / 3 - θ) := by
    rw [← sin_neg]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have b : sin (π / 3 - θ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have c : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨e1, e2, e3, e4⟩ := slopes_X θ
  refine ⟨⟨a, b, c⟩, order_of_sines (g := ![-sin (2 * π / 3 - θ), sin (π / 3 - θ), 0, sin θ])
    (fun i ↦ ?_) a b c⟩
  fin_cases i
  exacts [e2, e3, e4, e1]

/-- **On `(π/2, 2π/3)`:** `sin(π/3 − θ) < −sin(2π/3 − θ) < 0 < sin θ`; the slopes of
`9ζ₃², 9ζ₃, 0, 9` increase in the order of `⟨O(−2), O(−1) | O⟩`.

Follow-on paper: `rays:tab:X` -/
theorem order_X4 (h0 : π / 2 < θ) (h1 : θ < 2 * π / 3) :
    (sin (π / 3 - θ) < -sin (2 * π / 3 - θ) ∧ -sin (2 * π / 3 - θ) < 0 ∧ 0 < sin θ) ∧
      StrictMono ![slope θ (9 * zeta3 ^ 2), slope θ (9 * zeta3), slope θ 0, slope θ 9] := by
  have hπ := pi_pos
  have a : sin (π / 3 - θ) < -sin (2 * π / 3 - θ) := by
    rw [← sin_neg]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have b : -sin (2 * π / 3 - θ) < 0 :=
    neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have c : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨e1, e2, e3, e4⟩ := slopes_X θ
  refine ⟨⟨a, b, c⟩, order_of_sines (g := ![sin (π / 3 - θ), -sin (2 * π / 3 - θ), 0, sin θ])
    (fun i ↦ ?_) a b c⟩
  fin_cases i
  exacts [e3, e2, e4, e1]

end SlopesX

/-! ### Limiting gaps at the tie rays -/

/-- **`4/3 + 2k > 1 ⟺ k ≥ 0`** for `k ∈ ℤ`.

Follow-on paper: `rays:rem:X-ties` -/
theorem tie_gap_gt_one_iff (k : ℤ) : (1 : ℝ) < 4 / 3 + 2 * k ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith
  · intro h
    have : (0 : ℝ) ≤ k := by exact_mod_cast h
    linarith

/-- **`2/3 + 2k > 0 ⟺ k ≥ 0`** for `k ∈ ℤ`.

Follow-on paper: `rays:rem:X-ties` -/
theorem tie_gap_pos_iff (k : ℤ) : (0 : ℝ) < 2 / 3 + 2 * k ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith
  · intro h
    have : (0 : ℝ) ≤ k := by exact_mod_cast h
    linarith

/-- The gap `4/3 + 2k` of the pair in one order is minus the gap `2/3 + 2(−1 − k)` of the pair in
the other order.

Follow-on paper: `rays:rem:X-ties` -/
theorem tie_gap_neg (k : ℤ) : -(4 / 3 + 2 * (k : ℝ)) = 2 / 3 + 2 * ((-1 - k : ℤ) : ℝ) := by
  push_cast; ring

/-- **The two sets of lifts are disjoint and exhaust `ℤ`:** `{k | 4/3 + 2k > 1} = {k ≥ 0}`, and the
lifts with positive gap in the other order, `{k | −(4/3 + 2k) > 0} = {k ≤ −1}`, are its
complement.

Follow-on paper: `rays:rem:X-ties` -/
theorem tie_lifts_partition :
    Disjoint {k : ℤ | (1 : ℝ) < 4 / 3 + 2 * k} {k : ℤ | (0 : ℝ) < -(4 / 3 + 2 * k)} ∧
      {k : ℤ | (1 : ℝ) < 4 / 3 + 2 * k} ∪ {k : ℤ | (0 : ℝ) < -(4 / 3 + 2 * k)} = Set.univ := by
  have h : ∀ k : ℤ, (0 : ℝ) < -(4 / 3 + 2 * k) ↔ k < 0 := fun k ↦ by
    rw [tie_gap_neg, tie_gap_pos_iff]; omega
  constructor
  · rw [Set.disjoint_left]; intro k h1 h2
    simp only [Set.mem_ofPred_eq, tie_gap_gt_one_iff, h] at h1 h2
    omega
  · ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, tie_gap_gt_one_iff, h, Set.mem_univ, iff_true]
    omega

/-! ### The threefold -/

/-- `[L_Y X] = [X] − χ(Y, X)[Y]` on the threefold. -/
def lmut3 (Y X : ℕ → ℚ) : ℕ → ℚ := fun m ↦ X m - chi Y X * Y m
/-- `− ⊗ O(k)` on the threefold, truncated at `h³`. -/
def twist3 (k : ℚ) (v : ℕ → ℚ) : ℕ → ℚ :=
  cls (tmul v (chO k) 0) (tmul v (chO k) 1) (tmul v (chO k) 2) (tmul v (chO k) 3)

/-- Proves an identity of classes on the threefold, coefficient by coefficient. -/
macro "cls4_tac" : tactic => `(tactic| (
  funext m
  rcases m with _ | _ | _ | _ | m <;>
    simp [chO, xi1_eq, xi2_eq, lmut3, twist3, lc, tmul, sum_range_succ, chi_cls, cls] <;>
    norm_num))

/-- Numerical semiorthogonality of four classes on the threefold, with the atom classes in the
positions `p`, `p + 1` (as `Semiorth4`). -/
def Semiorth3 (p : Fin 4) (d : Fin 4 → ℕ → ℚ) : Prop :=
  (∀ i j : Fin 4, i < j → ¬(i = p ∧ j = p + 1) → chi (d j) (d i) = 0) ∧
    ∀ i, i ≠ p → i ≠ p + 1 → chi (d i) (d i) = 1

/-- `⟨O(−1) | O⟩`, on `(0, π)`; the bar marks the atom classes `ξ₁, ξ₂`. -/
def dY1 : Fin 4 → ℕ → ℚ := ![chO (-1), xi1, xi2, chO 0]
/-- `⟨O(−2) | O(−1)⟩` with the atom classes `L_{O(−1)} ξ₁, L_{O(−1)} ξ₂`, on `(π, 2π)`. -/
def dY2 : Fin 4 → ℕ → ℚ :=
  ![chO (-2), lmut3 (chO (-1)) xi1, lmut3 (chO (-1)) xi2, chO (-1)]

theorem lmut3_xi1_cls : lmut3 (chO (-1)) xi1 = cls (-3) 6 (-5) 2 := by cls4_tac

theorem lmut3_xi2_cls : lmut3 (chO (-1)) xi2 = cls (-18) 33 (-51 / 2) (19 / 2) := by cls4_tac

/-- Proves `Semiorth3 p d` for an explicit collection. -/
macro "sod3_tac" d:ident : tactic => `(tactic| (
  refine ⟨fun i j h1 h2 ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert h1; decide)
      | (exfalso; exact h2 ⟨rfl, rfl⟩)
      | (simp only [$d:ident, lmut3_xi1_cls, lmut3_xi2_cls]
         simp [chO, xi1_eq, xi2_eq, chi_cls] <;> norm_num)
  · fin_cases i <;>
      first
      | (exfalso; exact h1 rfl)
      | (exfalso; exact h2 rfl)
      | (simp only [$d:ident, lmut3_xi1_cls, lmut3_xi2_cls]
         simp [chO, xi1_eq, xi2_eq, chi_cls] <;> norm_num)))

/-- **`⟨O(−1) | O⟩` and `⟨O(−2) | O(−1)⟩` (atom `L_{O(−1)} Ku(Y)`) are numerically
semiorthogonal**, with `χ(E, E) = 1`. -/
theorem semiorth_Y1 : Semiorth3 1 dY1 := by sod3_tac dY1
theorem semiorth_Y2 : Semiorth3 1 dY2 := by sod3_tac dY2

/-- `c_T(θ) = T sin θ/π` for real `T`. -/
theorem slope_T (T θ : ℝ) : NaturalSOD.slope θ T = T * Real.sin θ / Real.pi := by
  rw [NaturalSOD.slope, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

/-- **On `(0, π)`:** `−T sin θ < 0 < T sin θ`; the slopes of `−T, 0, T` increase in the order of
`⟨O(−1) | O⟩`. -/
theorem order_Y {T θ : ℝ} (hT : 0 < T) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    (-(T * Real.sin θ) < 0 ∧ 0 < T * Real.sin θ) ∧
      NaturalSOD.slope θ ((-T : ℝ) : ℂ) < NaturalSOD.slope θ 0 ∧
      NaturalSOD.slope θ 0 < NaturalSOD.slope θ (T : ℂ) := by
  have h : 0 < T * Real.sin θ := mul_pos hT (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  have h' := div_pos h Real.pi_pos
  rw [NaturalSOD.slope_zero, slope_T, slope_T]
  refine ⟨⟨by linarith, h⟩, ?_, h'⟩
  rw [neg_mul, neg_div]; linarith

/-- **`[L_{⟨O(−1), Ku(Y)⟩} O] = −[O(−2)]`:** `−[O(−2)] = [O] − 5[O(−1)] + 5ξ₁ − ξ₂`, and it
satisfies `χ(O(−1), −) = χ(ξ₁, −) = χ(ξ₂, −) = 0`. -/
theorem chain_Y : -chO (-2) = (fun m ↦ chO 0 m - 5 * chO (-1) m + 5 * xi1 m - xi2 m) ∧
    chi (chO (-1)) (-chO (-2)) = 0 ∧ chi xi1 (-chO (-2)) = 0 ∧ chi xi2 (-chO (-2)) = 0 := by
  have e : -chO (-2) = cls (-1) 2 (-2) (4 / 3) := by cls4_tac
  refine ⟨by cls4_tac, ?_, ?_, ?_⟩
  · rw [e, chO, chi_cls]; norm_num
  · rw [e, xi1_eq, chi_cls]; norm_num
  · rw [e, xi2_eq, chi_cls]; norm_num

/-- **Uniqueness:** `[O] + a[O(−1)] + bξ₁ + cξ₂` with `χ(O(−1), −) = χ(ξ₁, −) = χ(ξ₂, −) = 0` is
`−[O(−2)]`. -/
theorem chain_Y_unique (a b c : ℚ)
    (h0 : chi (chO (-1)) (fun m ↦ chO 0 m + a * chO (-1) m + b * xi1 m + c * xi2 m) = 0)
    (h1 : chi xi1 (fun m ↦ chO 0 m + a * chO (-1) m + b * xi1 m + c * xi2 m) = 0)
    (h2 : chi xi2 (fun m ↦ chO 0 m + a * chO (-1) m + b * xi1 m + c * xi2 m) = 0) :
    (fun m ↦ chO 0 m + a * chO (-1) m + b * xi1 m + c * xi2 m) = -chO (-2) := by
  have e : (fun m ↦ chO 0 m + a * chO (-1) m + b * xi1 m + c * xi2 m) =
      cls (1 + a + 6 * b + 27 * c) (-a - 3 * b - 12 * c) (a / 2 - b / 2 - 3 * c)
        (-a / 6 + b / 2 + 2 * c) := by
    rw [xi1_eq, xi2_eq]
    funext m
    rcases m with _ | _ | _ | _ | m <;> simp [chO, cls] <;> ring
  rw [e, chO, chi_cls] at h0
  rw [e, xi1_eq, chi_cls] at h1
  rw [e, xi2_eq, chi_cls] at h2
  have ha : a = -5 := by linarith
  have hb : b = 5 := by linarith
  have hc : c = -1 := by linarith
  rw [chain_Y.1]
  funext m; rw [ha, hb, hc]; ring

/-- **`[L_{O(−1)} ξ₁] = (−5ξ₁ + ξ₂) ⊗ O(−1)`, `[L_{O(−1)} ξ₂] = (−21ξ₁ + 4ξ₂) ⊗ O(−1)`.** -/
theorem rot3_xi1 : lmut3 (chO (-1)) xi1 = (-5 : ℤ) • twist3 (-1) xi1 + twist3 (-1) xi2 := by
  cls4_tac

theorem rot3_xi2 : lmut3 (chO (-1)) xi2 =
    (-21 : ℤ) • twist3 (-1) xi1 + (4 : ℤ) • twist3 (-1) xi2 := by
  cls4_tac

/-- **Rotation:** the lattice spanned by `[L_{O(−1)} ξ₁], [L_{O(−1)} ξ₂]` is the lattice spanned by
`ξ₁ ⊗ O(−1), ξ₂ ⊗ O(−1)`. -/
theorem rot3_span : Submodule.span ℤ {lmut3 (chO (-1)) xi1, lmut3 (chO (-1)) xi2} =
    Submodule.span ℤ {twist3 (-1) xi1, twist3 (-1) xi2} := by
  rw [rot3_xi1, rot3_xi2]
  set a := twist3 (-1) xi1
  set b := twist3 (-1) xi2
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro x (rfl | rfl)
    · exact Submodule.mem_span_pair.2 ⟨-5, 1, by simp⟩
    · exact Submodule.mem_span_pair.2 ⟨-21, 4, rfl⟩
  · rintro x (rfl | rfl)
    · exact Submodule.mem_span_pair.2 ⟨4, -1, by module⟩
    · exact Submodule.mem_span_pair.2 ⟨21, -5, by module⟩

end K3Atoms.Rays
