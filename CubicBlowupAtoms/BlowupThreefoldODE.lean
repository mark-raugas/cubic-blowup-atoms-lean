/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupThreefoldKTheory
public import CubicBlowupAtoms.BlowupThreefoldSpectrum

/-!
# The point blow-up of a cubic threefold: the order-6 operator `𝓛_s` at `X = ∞`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold: the exact, finite statements behind
Lemma `lem:blp-H0` and step (b) of `prop:blp-H2`, whose proofs are exact computer-algebra
computations over `ℚ(X, s)`.

## Main definitions

* `nn3 = −x²(x − 2E)`, the symbol of the relation `n₁` at `X = s = 0`;
* `p0`, …, `p6`: the coefficients `p_k(X, s)` of `𝓛_s = Σ_k p_k ϑ^k`, as polynomials in `X`
  (the paper's `y = z^{-m}`)
  with coefficients in a commutative ring containing `s`; `pp s k` the same, indexed by `k`;
* `lead k s`: the leading `X`-coefficients (on the Newton polygon for `k ≠ 3, 5`);
* `chiA`, `edgeC`, `quartS`, `linF3`: the indicial polynomial of the slope-0 edge, the
  slope-1/2 edge polynomial, the quartic `Q_s(c²)` and the quadratic `(36s − 1)c² + 216s` of the
  exponent equation;
* `Xapp s = 2(4s − 1)(8s + 1)²/(3(12s + 1)²)`, the apparent singularity.

## Main results

* `mul_nn3_eq_zero_iff`, `ann_nn3_iff` (`Ann(x²(x − 2E)) = L · H^•(B)`), `annVec3_range`
  (an injective parametrisation by `ℚ⁶`), `LL_mul_nn3`;
* `p0_eval`, …, `p6_eval` (the operator of `h0_ode3.txt`), `p6_eval_factor`
  (`p₆ = (1 − 4s)²(2(4s − 1)(8s + 1)² − 3(12s + 1)²X)`);
* `natDegree_p0`, …, `newton_points`, `newton_points_generic` (`(k, deg_X p_k) =
  (0,3), (1,3), (2,3), (3,1), (4,2), (5,1), (6,1)` over `ℚ[s]`), `newton_points_real`
  (at real `0 < s < 1/4`, `s ≠ 1/36`), `p4_at_inv36` (at `s = 1/36` the point `(4, 2)` drops,
  interior to the edge), `newton_below_edges`;
* `chiA_eq` (`χ(a) = 9s(12s + 1)²(3a − 1)(3a − 2)`), `chiA_eq_zero_iff`;
* `edgeC_eq` (the slope-1/2 edge polynomial for `f = exp(cX^{1/2})` is
  `−(3/64)(12s + 1)²c²Q_s(c²)`);
* `bezout_QF` (`(36s − 1)²Q_s(V) − A·((36s − 1)V + 216s) = 432s(12s + 1)³`, so
  `Res_V = 432s(12s + 1)³` and `Res_c(Q_s(c²), (36s − 1)c² + 216s) = 2⁸3⁶s²(12s + 1)⁶`),
  `no_common_root3`, `quartS_simple`, `derivative_quartPoly`, `nu_eq_neg_three_halves`;
* `natDegree_pp_le`, `tdeg_le`, `tdeg_list` (in `t = X^{1/2}` the coefficient of `d^k/dt^k` has
  degree `≤ k + 2 max_{j ≥ k} deg_X p_j`, the values `6, 7, 8, 7, 8, 7, 8`), `top_coeff`
  (leading coefficient `−(3/64)(1 − 4s)²(12s + 1)²` of `d⁶/dt⁶`);
* `p6_Xapp`, `Xapp_mem` (`X₀ ∈ (−2/3, 0)`), `cyclicDet3_ne_zero` (the cyclic determinant
  vanishes only at `X ∈ {0, X₀}`, so not on `|X| ≥ 1`), `complDet3_ne_zero`.

## Implementation notes

The `D`-module computation itself (the connection matrices of `M = D/(P₁, P₂)`, the stability
of `N`, the cyclic determinant, and that `𝓛_s` annihilates the six charges) is not formalized;
nor is the passage from the Newton polygon to the formal fundamental system, nor the
coefficient of `t⁷` in `𝓛_s(e^{ct}t^ν)` (taken as the hypothesis of `nu_eq_neg_three_halves`).
`Res_c(Q_s(c²), F)` (a `6 × 6` Sylvester determinant) is replaced by the Bézout identity in
`V = c²`.

## References

* arXiv:2608.12191v4, Lemma `lem:zero-sector`, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold

/-! ### The quantum-Lefschetz symbol -/

section Symbol

open BTR

/-- `−x³ + 2x²E = −x²(x − 2E)`, the symbol of `n₁` at `X = s = 0`. -/
def nn3 : BTR := ⟨0, 0, 0, -1, 0, 0, 2, 0⟩

theorem nn3_eq : nn3 = -(xx ^ 2 * (xx - cst 2 * EE)) := by
  ext <;> simp [nn3, pow_succ, xx, EE, cst]

/-- **`a · x²(x − 2E) = 0` iff `a` has no constant term and its degree-1 part is a multiple
of `L = 3x + 2E`.** -/
theorem mul_nn3_eq_zero_iff (a : BTR) : a * nn3 = 0 ↔ a.p0 = 0 ∧ 3 * a.q0 = 2 * a.p1 := by
  constructor
  · intro h
    have h3 := congrArg BTR.p3 h
    have h7 := congrArg BTR.q3 h
    simp [nn3] at h3 h7
    exact ⟨h3, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext <;> simp [nn3, h0]; linarith

/-- **`Ann(x²(x − 2E)) = L · H^•(B)`** (`lem:blp-H0`, proof of (1)). -/
theorem ann_nn3_iff (a : BTR) : a * nn3 = 0 ↔ ∃ b, a = LL * b := by
  rw [mul_nn3_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨⟨a.p1 / 3, a.p2 / 3, a.p3 / 3, 0, a.q1 - 2 * a.p2 / 3, a.q2 - 2 * a.p3 / 3, a.q3, 0⟩, ?_⟩
    ext <;> simp [LL, cst, xx, EE, h0] <;> linarith
  · rintro ⟨b, rfl⟩
    simp [LL, cst, xx, EE]
    ring

/-- A parametrisation of `Ann(x²(x − 2E))` by `ℚ⁶`. -/
def annVec3 (v : Fin 6 → ℚ) : BTR := ⟨0, 3 * v 0, v 1, v 2, 2 * v 0, v 3, v 4, v 5⟩

theorem annVec3_injective : Function.Injective annVec3 := by
  intro v w h
  have h1 := congrArg BTR.p1 h; have h2 := congrArg BTR.p2 h; have h3 := congrArg BTR.p3 h
  have h5 := congrArg BTR.q1 h; have h6 := congrArg BTR.q2 h; have h7 := congrArg BTR.q3 h
  simp only [annVec3] at h1 h2 h3 h5 h6 h7
  funext i
  fin_cases i <;> simp <;> linarith

/-- **The annihilator has dimension `6`:** it is the image of the injective map
`annVec3 : ℚ⁶ → H^•(B)`. -/
theorem annVec3_range (a : BTR) : a * nn3 = 0 ↔ ∃ v, annVec3 v = a := by
  rw [mul_nn3_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨![a.p1 / 3, a.p2, a.p3, a.q1, a.q2, a.q3], ?_⟩
    ext <;> simp [annVec3, h0] <;> linarith
  · rintro ⟨v, rfl⟩
    simp [annVec3]; ring

/-- **`L · x²(x − 2E) = 0`**: the relation `x³ = 2x²E` of `H⁶(Ỹ)` that `n₁` deforms. -/
theorem LL_mul_nn3 : LL * nn3 = 0 := (ann_nn3_iff LL).2 ⟨1, (mul_one _).symm⟩

end Symbol

/-! ### The coefficients of `𝓛_s` -/

section Operator

open Polynomial

variable {R : Type*} [CommRing R]

/-- `p₀`. -/
noncomputable def p0 (s : R) : R[X] :=
  C (18 * s * (12 * s + 1) ^ 2) * X ^ 3 + C (-24 * s * (4 * s - 1) * (8 * s + 1) * (10 * s + 1)) *
    X ^ 2 + C 0 * X + C 0
/-- `p₁`. -/
noncomputable def p1 (s : R) : R[X] :=
  C (81 * s * (12 * s + 1) ^ 2) * X ^ 3 + C (-24 * s * (4 * s - 1) * (288 * s ^ 2 + 69 * s + 4)) *
    X ^ 2 + C 0 * X + C 0
/-- `p₂`. -/
noncomputable def p2 (s : R) : R[X] :=
  C (81 * s * (12 * s + 1) ^ 2) * X ^ 3 +
    C (-6 * s * (2304 * s ^ 3 + 288 * s ^ 2 - 108 * s - 11)) * X ^ 2 +
    C (-12 * s * (4 * s - 1) * (8 * s + 1) ^ 2) * X + C 0
/-- `p₃`. -/
noncomputable def p3 (s : R) : R[X] := C (-((4 * s - 1) * (8 * s + 1) ^ 2 * (60 * s + 1))) * X + C 0
/-- `p₄`. -/
noncomputable def p4 (s : R) : R[X] :=
  C (3 * (12 * s + 1) ^ 2 * (36 * s - 1)) * X ^ 2 +
    C (-((4 * s - 1) * (9216 * s ^ 3 + 688 * s ^ 2 - 128 * s - 11))) * X +
    C (2 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 2)
/-- `p₅`. -/
noncomputable def p5 (s : R) : R[X] :=
  C (9 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2) * X + C (-4 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 2)
/-- `p₆`. -/
noncomputable def p6 (s : R) : R[X] :=
  C (-3 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2) * X + C (2 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 2)

/-! The coefficients agree with the expanded forms of `h0_ode3.txt`. -/

theorem p0_eval (s x : R) : (p0 s).eval x = -6 * x ^ 2 * s * (-432 * x * s ^ 2 - 72 * x * s -
    3 * x + 1280 * s ^ 3 - 32 * s ^ 2 - 56 * s - 4) := by
  simp [p0]; ring

theorem p1_eval (s x : R) : (p1 s).eval x = -3 * x ^ 2 * s * (-3888 * x * s ^ 2 - 648 * x * s -
    27 * x + 9216 * s ^ 3 - 96 * s ^ 2 - 424 * s - 32) := by
  simp [p1]; ring

theorem p2_eval (s x : R) : (p2 s).eval x = -3 * x * s * (-3888 * x ^ 2 * s ^ 2 - 648 * x ^ 2 * s -
    27 * x ^ 2 + 4608 * x * s ^ 3 + 576 * x * s ^ 2 - 216 * x * s - 22 * x + 1024 * s ^ 3 -
    48 * s - 4) := by
  simp [p2]; ring

theorem p3_eval (s x : R) : (p3 s).eval x = -x * (4 * s - 1) * (8 * s + 1) ^ 2 * (60 * s + 1) := by
  simp [p3]; ring

theorem p4_eval (s x : R) : (p4 s).eval x = 15552 * x ^ 2 * s ^ 3 + 2160 * x ^ 2 * s ^ 2 +
    36 * x ^ 2 * s - 3 * x ^ 2 - 36864 * x * s ^ 4 + 6464 * x * s ^ 3 + 1200 * x * s ^ 2 -
    84 * x * s - 11 * x + 8192 * s ^ 5 - 4096 * s ^ 4 + 128 * s ^ 3 + 160 * s ^ 2 - 8 * s - 2 := by
  simp [p4]; ring

theorem p5_eval (s x : R) : (p5 s).eval x = -(4 * s - 1) ^ 2 * (-1296 * x * s ^ 2 - 216 * x * s -
    9 * x + 1024 * s ^ 3 - 48 * s - 4) := by
  simp [p5]; ring

theorem p6_eval (s x : R) : (p6 s).eval x = (4 * s - 1) ^ 2 * (-432 * x * s ^ 2 - 72 * x * s -
    3 * x + 512 * s ^ 3 - 24 * s - 2) := by
  simp [p6]; ring

/-- **`p₆ = (1 − 4s)²(2(4s − 1)(8s + 1)² − 3(12s + 1)²X)`** (`lem:blp-H0`(1)). -/
theorem p6_eval_factor (s x : R) :
    (p6 s).eval x = (1 - 4 * s) ^ 2 * (2 * (4 * s - 1) * (8 * s + 1) ^ 2 - 3 * (12 * s + 1) ^ 2 * x) := by
  simp [p6]; ring

/-- The leading `X`-coefficients of `p_k`, by `k`. -/
def lead (k : ℕ) (s : R) : R :=
  match k with
  | 0 => 18 * s * (12 * s + 1) ^ 2
  | 1 => 81 * s * (12 * s + 1) ^ 2
  | 2 => 81 * s * (12 * s + 1) ^ 2
  | 3 => -((4 * s - 1) * (8 * s + 1) ^ 2 * (60 * s + 1))
  | 4 => 3 * (12 * s + 1) ^ 2 * (36 * s - 1)
  | 5 => 9 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2
  | _ => -3 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2

section Degrees

variable {s : R}

theorem natDegree_p0 (h : lead 0 s ≠ 0) : (p0 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p1 (h : lead 1 s ≠ 0) : (p1 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p2 (h : lead 2 s ≠ 0) : (p2 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p3 (h : lead 3 s ≠ 0) : (p3 s).natDegree = 1 := natDegree_linear h
theorem natDegree_p4 (h : lead 4 s ≠ 0) : (p4 s).natDegree = 2 := natDegree_quadratic h
theorem natDegree_p5 (h : lead 5 s ≠ 0) : (p5 s).natDegree = 1 := natDegree_linear h
theorem natDegree_p6 (h : lead 6 s ≠ 0) : (p6 s).natDegree = 1 := natDegree_linear h

/-- The list of `deg_X p_k`, `k = 0, …, 6`, given that all leading coefficients are nonzero. -/
theorem newton_points (h : ∀ k ≤ 6, lead k s ≠ 0) :
    [(p0 s).natDegree, (p1 s).natDegree, (p2 s).natDegree, (p3 s).natDegree, (p4 s).natDegree,
      (p5 s).natDegree, (p6 s).natDegree] = [3, 3, 3, 1, 2, 1, 1] := by
  rw [natDegree_p0 (h 0 (by norm_num)), natDegree_p1 (h 1 (by norm_num)),
    natDegree_p2 (h 2 (by norm_num)), natDegree_p3 (h 3 (by norm_num)),
    natDegree_p4 (h 4 (by norm_num)), natDegree_p5 (h 5 (by norm_num)),
    natDegree_p6 (h 6 (by norm_num))]

end Degrees

/-- **The Newton points over `ℚ[s]`:** `(k, deg_X p_k) = (0,3), (1,3), (2,3), (3,1), (4,2),
(5,1), (6,1)` (`lem:blp-H0`, proof of (2)). -/
theorem newton_points_generic :
    [(p0 (X : ℚ[X])).natDegree, (p1 (X : ℚ[X])).natDegree, (p2 (X : ℚ[X])).natDegree,
      (p3 (X : ℚ[X])).natDegree, (p4 (X : ℚ[X])).natDegree, (p5 (X : ℚ[X])).natDegree,
      (p6 (X : ℚ[X])).natDegree] = [3, 3, 3, 1, 2, 1, 1] := by
  apply newton_points
  intro k hk h
  have := congrArg (eval 1) h
  interval_cases k <;> simp [lead] at this <;> norm_num at this

/-- **The Newton points at a real `s ∈ (0, 1/4)`, `s ≠ 1/36`.** -/
theorem newton_points_real {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) (h36 : s ≠ 1 / 36) :
    [(p0 s).natDegree, (p1 s).natDegree, (p2 s).natDegree, (p3 s).natDegree, (p4 s).natDegree,
      (p5 s).natDegree, (p6 s).natDegree] = [3, 3, 3, 1, 2, 1, 1] := by
  apply newton_points
  have a : 12 * s + 1 ≠ 0 := by linarith
  have b : 8 * s + 1 ≠ 0 := by linarith
  have c : 4 * s - 1 ≠ 0 := by linarith
  have d : 36 * s - 1 ≠ 0 := fun h ↦ h36 (by linarith)
  have f : 60 * s + 1 ≠ 0 := by linarith
  have hs : s ≠ 0 := h0.ne'
  intro k hk
  interval_cases k <;> simp [lead, a, b, c, d, f, hs]

/-- **At `s = 1/36` the top coefficient of `p₄` vanishes:** `(4, 2)` drops to `(4, 1)`, a point
interior to the edge region, so the Newton polygon is the same for all `s ∈ (0, 1/4)`. -/
theorem p4_at_inv36 : lead 4 (1 / 36 : ℚ) = 0 := by norm_num [lead]

/-- **All Newton points lie on or below the two edges** `deg = 3` (`k ≤ 2`) and
`2 deg = 8 − k` (`k ≥ 2`); `k = 0, 1, 2` lie on the first, `k = 2, 4, 6` on the second, and
`(3, 1)`, `(5, 1)` strictly below. -/
theorem newton_below_edges :
    (∀ k : Fin 7, ([3, 3, 3, 1, 2, 1, 1] : List ℕ)[k]! ≤ 3 ∧
        2 * ([3, 3, 3, 1, 2, 1, 1] : List ℕ)[k]! + k ≤ 8 ∨ (k : ℕ) < 2) ∧
      (∀ k : Fin 7, (k : ℕ) ∈ [2, 4, 6] → 2 * ([3, 3, 3, 1, 2, 1, 1] : List ℕ)[k]! + k = 8) ∧
      (∀ k : Fin 7, (k : ℕ) ∈ [3, 5] → 2 * ([3, 3, 3, 1, 2, 1, 1] : List ℕ)[k]! + k < 8) := by
  decide

/-- `p_k` indexed by `k`. -/
noncomputable def pp (s : R) : ℕ → R[X]
  | 0 => p0 s
  | 1 => p1 s
  | 2 => p2 s
  | 3 => p3 s
  | 4 => p4 s
  | 5 => p5 s
  | _ => p6 s

/-- The degree bounds `deg_X p_k ≤ 3, 3, 3, 1, 2, 1, 1`, for every `s`. -/
def degList : List ℕ := [3, 3, 3, 1, 2, 1, 1]

theorem natDegree_pp_le (s : R) : ∀ j ≤ 6, (pp s j).natDegree ≤ degList[j]! := by
  intro j hj
  interval_cases j <;> simp only [pp, degList] <;> norm_num
  · exact natDegree_cubic_le
  · exact natDegree_cubic_le
  · exact natDegree_cubic_le
  · exact natDegree_linear_le
  · exact natDegree_quadratic_le
  · exact natDegree_linear_le
  · exact natDegree_linear_le

/-- **In `t = 1/z = X^{1/2}`, the coefficient of `d^k/dt^k` has degree at most
`k + 2 max_{j ≥ k} deg_X p_j ≤ 8`** (for every `s`; `ϑ = (t/2) d/dt`, `X = t²`), and these
bounds are `6, 7, 8, 7, 8, 7, 8` (`prop:blp-H2`, proof of (b)). -/
theorem tdeg_le (s : R) : ∀ k j, k ≤ j → j ≤ 6 → k + 2 * (pp s j).natDegree ≤ 8 := by
  intro k j hkj hj
  have := natDegree_pp_le s j hj
  interval_cases j <;> simp only [degList] at this <;> norm_num at this <;> omega

theorem tdeg_list :
    (List.range 7).map (fun k ↦ k + 2 * ((List.range 7).filter (k ≤ ·)).foldr
      (fun j m ↦ max (degList[j]!) m) 0) = [6, 7, 8, 7, 8, 7, 8] := by
  decide

/-- **The coefficient of `d⁶/dt⁶` has degree `8` and leading coefficient
`−(3/64)(1 − 4s)²(12s + 1)²`** (`ϑ⁶ = (t/2)⁶ d⁶/dt⁶ + ⋯`, `p₆ = lead₆ · t² + ⋯`). -/
theorem top_coeff {K : Type*} [Field K] [CharZero K] (s : K) :
    lead 6 s / 2 ^ 6 = -(3 / 64) * (1 - 4 * s) ^ 2 * (12 * s + 1) ^ 2 := by
  simp only [lead]; ring

end Operator

/-! ### The edge polynomials -/

section Edges

variable {K : Type*} [Field K]

/-- The indicial polynomial of the slope-0 edge, `Σ_{k ≤ 2} lead_k (−a)^k` (`f = X^{−a}`). -/
def chiA (s a : K) : K := lead 0 s + lead 1 s * (-a) + lead 2 s * (-a) ^ 2

/-- **`χ(a) = 9s(12s + 1)²(3a − 1)(3a − 2)`** (`lem:blp-H0`, proof of (2)). -/
theorem chiA_eq (s a : K) : chiA s a = 9 * s * (12 * s + 1) ^ 2 * (3 * a - 1) * (3 * a - 2) := by
  simp only [chiA, lead]; ring

/-- **The indicial roots are `1/3` and `2/3`** when `s(12s + 1) ≠ 0` (they do not differ by an
integer: `K3Atoms.BlowupPoint.third_not_int`). -/
theorem chiA_eq_zero_iff [CharZero K] {s : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0) (a : K) :
    chiA s a = 0 ↔ a = 1 / 3 ∨ a = 2 / 3 := by
  rw [chiA_eq]
  have h9 : (9 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h9, hs, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    h12, false_or, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; field_simp; linear_combination h
    · right; field_simp; linear_combination h
  · rintro (h | h)
    · left; rw [h]; field_simp
    · right; rw [h]; field_simp

/-- The slope-1/2 edge polynomial, `Σ_{k ∈ {2, 4, 6}} lead_k (c/2)^k`
(`f = exp(cX^{1/2})`, `ϑf = (c/2)X^{1/2}f + ⋯`). -/
def edgeC (s c : K) : K := lead 2 s * (c / 2) ^ 2 + lead 4 s * (c / 2) ^ 4 + lead 6 s * (c / 2) ^ 6

/-- **The slope-1/2 edge polynomial is `−(3/64)(12s + 1)²c²Q_s(c²)`** (`lem:blp-H0`, proof of
(2); in `h0_ode3.txt` the edge polynomial is `−3(12s + 1)²w²Q_s(V)/16`, `w = c/2`, `V = 4w²`). -/
theorem edgeC_eq [CharZero K] (s c : K) :
    edgeC s c = -(3 / 64) * (12 * s + 1) ^ 2 * c ^ 2 * QV s (c ^ 2) := by
  simp only [edgeC, lead, QV]; ring

/-! ### The exponent equation -/

/-- The quartic `Q_s(c²)` (order `t⁸`, `t = X^{1/2}`). -/
def quartS (s c : K) : K := QV s (c ^ 2)

/-- `F(c) = (36s − 1)c² + 216s`. -/
def linF3 (s c : K) : K := (36 * s - 1) * c ^ 2 + 216 * s

/-- **Bézout identity for `Q_s`, `F`** (in `V = c²`; `Res_V = 432s(12s + 1)³`, whose square is
`Res_c(Q_s(c²), F) = 2⁸3⁶s²(12s + 1)⁶`). -/
theorem bezout_QF (s V : K) :
    (36 * s - 1) ^ 2 * QV s V - ((576 * s ^ 3 - 304 * s ^ 2 + 44 * s - 1) * V +
      (-3456 * s ^ 3 - 3456 * s ^ 2 + 72 * s - 4)) * ((36 * s - 1) * V + 216 * s) =
      432 * s * (12 * s + 1) ^ 3 := by
  simp only [QV]; ring

/-- `432 · 432 = 2⁸3⁶`. -/
theorem res_sq : (432 : ℤ) ^ 2 = 2 ^ 8 * 3 ^ 6 := by norm_num

theorem no_common_root3 [CharZero K] {s c : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0)
    (hS : quartS s c = 0) (hF : linF3 s c = 0) : False := by
  have := bezout_QF s (c ^ 2)
  rw [← quartS, hS, show (36 * s - 1) * c ^ 2 + 216 * s = linF3 s c from rfl, hF] at this
  have : 432 * s * (12 * s + 1) ^ 3 = 0 := by rw [← this]; ring
  simp [hs, h12] at this

/-- **Every root of `Q_s(c²)` is simple and nonzero** for `s(1 + 12s) ≠ 0`
(`disc_c = −2¹⁶3³s(4s − 1)²(12s + 1)⁶`): `c ≠ 0` and
`4(1 − 4s)²c³ + 8(1 − 36s)c ≠ 0`. -/
theorem quartS_simple [CharZero K] {s c : K} (hs : s ≠ 0) (h12 : 1 + 12 * s ≠ 0)
    (hS : quartS s c = 0) :
    c ≠ 0 ∧ 4 * (1 - 4 * s) ^ 2 * c ^ 3 + 8 * (1 - 36 * s) * c ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl; simp [quartS, QV, hs] at hS
  refine ⟨hc, fun hd ↦ ?_⟩
  have hq : 2 * (1 - 4 * s) ^ 2 * c ^ 2 + 4 * (1 - 36 * s) = 0 := by
    have : 2 * c * (2 * (1 - 4 * s) ^ 2 * c ^ 2 + 4 * (1 - 36 * s)) = 0 := by
      linear_combination hd
    simpa [hc] using this
  have key : 4 * (1 - 4 * s) ^ 2 * quartS s c - (2 * (1 - 4 * s) ^ 2 * c ^ 2 + 4 * (1 - 36 * s)) ^ 2 =
      -(16 * (1 + 12 * s) ^ 3) := by simp only [quartS, QV]; ring
  rw [hS, hq] at key
  have : 16 * (1 + 12 * s) ^ 3 = 0 := by linear_combination key
  simp [h12] at this

open Polynomial in
/-- `Q_s(c²)` as a polynomial in `c`. -/
noncomputable def quartPoly (s : K) : K[X] :=
  C ((1 - 4 * s) ^ 2) * X ^ 4 + C (4 * (1 - 36 * s)) * X ^ 2 + C (-432 * s)

open Polynomial in
theorem quartPoly_eval (s c : K) : (quartPoly s).eval c = quartS s c := by
  simp [quartPoly, quartS, QV]; ring

open Polynomial in
theorem derivative_quartPoly (s c : K) :
    (derivative (quartPoly s)).eval c = 4 * (1 - 4 * s) ^ 2 * c ^ 3 + 8 * (1 - 36 * s) * c := by
  simp only [quartPoly, derivative_add, derivative_C_mul_X_pow, derivative_C]
  simp; ring

/-- **The exponent equation forces `ν = −3/2`:** if `Q_s(c²) = 0` and
`−(3/16)c(2ν + 3)(12s + 1)²F(c) = 0` (order `t⁷`, modulo `Q_s(c²)`), then `ν = −3/2`
(`lem:blp-H0`(2): `e^{−u/z}z^{3/2}(1 + O(z))`). -/
theorem nu_eq_neg_three_halves [CharZero K] {s c ν : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0)
    (hS : quartS s c = 0) (h : -(3 / 16) * c * (2 * ν + 3) * (12 * s + 1) ^ 2 * linF3 s c = 0) :
    ν = -3 / 2 := by
  have h12' : 1 + 12 * s ≠ 0 := by rwa [add_comm]
  have hc := (quartS_simple hs h12' hS).1
  have hF : linF3 s c ≠ 0 := fun hF ↦ no_common_root3 hs h12 hS hF
  have h3 : (3 / 16 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, neg_eq_zero, h3, hc, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, h12, hF, false_or, or_false] at h
  linear_combination h / 2

end Edges

/-! ### The apparent singularity and the cyclic determinant -/

section Apparent

/-- `X₀ = 2(4s − 1)(8s + 1)²/(3(12s + 1)²)`, the zero of `p₆`. -/
noncomputable def Xapp (s : ℝ) : ℝ := 2 * (4 * s - 1) * (8 * s + 1) ^ 2 / (3 * (12 * s + 1) ^ 2)

/-- **`p₆(X₀) = 0`.** -/
theorem p6_Xapp {s : ℝ} (h0 : 0 < s) : (p6 s).eval (Xapp s) = 0 := by
  have : (12 * s + 1) ^ 2 ≠ 0 := by positivity
  rw [p6_eval_factor, Xapp]
  field_simp
  ring

/-- **`X₀ ∈ (−2/3, 0)`** for `0 < s < 1/4` (`(4s − 1)(8s + 1)² + (12s + 1)² = 4s(64s² + 36s + 3)`). -/
theorem Xapp_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : -(2 / 3) < Xapp s ∧ Xapp s < 0 := by
  have hd : 0 < 3 * (12 * s + 1) ^ 2 := by positivity
  have h8 : 0 < (8 * s + 1) ^ 2 := by positivity
  unfold Xapp
  constructor
  · rw [lt_div_iff₀ hd]
    have : 0 < 4 * s * (64 * s ^ 2 + 36 * s + 3) := by positivity
    nlinarith
  · apply div_neg_of_neg_of_pos _ hd
    nlinarith

/-- `2(4s − 1)(8s + 1)² − 3(12s + 1)²X = −3(12s + 1)²(X − X₀)`. -/
theorem D_eq {s : ℝ} (h0 : 0 < s) (x : ℂ) :
    2 * (4 * (s : ℂ) - 1) * (8 * s + 1) ^ 2 - 3 * (12 * s + 1) ^ 2 * x =
      -3 * (12 * (s : ℂ) + 1) ^ 2 * (x - (Xapp s : ℂ)) := by
  have e : ((Xapp s : ℝ) : ℂ) * (3 * (12 * (s : ℂ) + 1) ^ 2) =
      2 * (4 * (s : ℂ) - 1) * (8 * s + 1) ^ 2 := by
    have : Xapp s * (3 * (12 * s + 1) ^ 2) = 2 * (4 * s - 1) * (8 * s + 1) ^ 2 := by
      have : (12 * s + 1) ^ 2 ≠ 0 := by positivity
      unfold Xapp; field_simp
    exact_mod_cast this
  linear_combination -e

/-- **The cyclic determinant `−X²(2(4s − 1)(8s + 1)² − 3(12s + 1)²X)/((4s − 1)²(4s + 3))`
vanishes only at `X ∈ {0, X₀}`;** in particular it is nonzero on `|X| ≥ 1` (i.e. `0 < |z| ≤ 1`),
since `|X₀| < 2/3` (`lem:blp-H0`, proof of (1); `thm:blp-H1`). -/
theorem cyclicDet3_ne_zero {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) {x : ℂ} (hx : 1 ≤ ‖x‖) :
    -x ^ 2 * (2 * (4 * (s : ℂ) - 1) * (8 * s + 1) ^ 2 - 3 * (12 * s + 1) ^ 2 * x) /
      ((4 * s - 1) ^ 2 * (4 * s + 3)) ≠ 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  obtain ⟨a, b⟩ := Xapp_mem h0 h1
  have h12 : (12 * (s : ℂ) + 1) ≠ 0 := by
    have : (12 * s + 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hne : x - (Xapp s : ℂ) ≠ 0 := by
    intro h
    have : x = (Xapp s : ℂ) := sub_eq_zero.mp h
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg b] at hx
    linarith
  have h4 : (4 * (s : ℂ) - 1) ≠ 0 := by
    have : (4 * s - 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have h3 : (4 * (s : ℂ) + 3) ≠ 0 := by
    have : (4 * s + 3 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [D_eq h0]
  apply div_ne_zero
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx0))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h12)) hne)
  · exact mul_ne_zero (pow_ne_zero 2 h4) h3

/-- The complement determinant `−2(4s − 1)(4s + 3)` of `h0_ode3.txt` is nonzero on
`0 < s < 1/4`. -/
theorem complDet3_ne_zero {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    -2 * (4 * s - 1) * (4 * s + 3) ≠ 0 := by
  have : 0 < -2 * (4 * s - 1) * (4 * s + 3) := by nlinarith
  exact this.ne'

end Apparent

end K3Atoms.BlowupThreefold
