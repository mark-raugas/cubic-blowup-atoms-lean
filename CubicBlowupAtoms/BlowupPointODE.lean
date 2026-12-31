/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory
public import CubicBlowupAtoms.BlowupPointSpectrum

/-!
# The point blow-up of a cubic fourfold: the order-8 operator `𝓛_s` at `X = ∞`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `X̃ = Bl_p X → X` of a cubic fourfold, a case left open in arXiv:2608.12191: the
exact, finite statements behind Lemma `lem:blp-H0`, whose proof is an exact computer-algebra
computation over `ℚ(X, s)`.

## Main definitions

* `nn = x⁴ − 2x³E`, the symbol `3x⁴ − 2x³H = x³(x − 2E)` of the relation `n₁` at
  `X = s = 0`, and `annVec`, a parametrisation of its annihilator by `ℚ⁸`;
* `p0`, …, `p8`: the coefficients `p_k(X, s)` of `𝓛_s = Σ_k p_k ϑ^k`, as polynomials in `X`
  (the paper's `y = z^{-m}`)
  with coefficients in a commutative ring containing `s`;
* `lead k s`: the leading `X`-coefficients on the two edges of the Newton polygon;
* `chiA`, `edgeW`, `sexS`, `linF`: the indicial polynomial of the slope-0 edge, the slope-1/3
  edge polynomial, the sextic `S(c)` and the cubic `F(c)` of the exponent equation;
* `Xapp s = 2(4s − 1)(8s + 1)³ / (3(12s + 1)³)`, the apparent singularity.

## Main results

* `mul_nn_eq_zero_iff`, `ann_nn_iff` (`Ann(x³(x − 2E)) = L · H^•(B)`, `B = Bl_p ℙ⁵`),
  `annVec_injective`, `annVec_range` (that annihilator is the image of an injective `ℚ`-linear map
  from `ℚ⁸`), `LL_mul_nn` (`x⁴ = 2x³E` modulo `Ann(L)`);
* `p0_eval`, …, `p8_eval` (the operator `𝓛_s` of `lem:blp-H0`(1) for `n = 4`), `p8_eval_factor`;
* `natDegree_p0`, …, `natDegree_p8`, `newton_points_generic` (the Newton points `(k, deg_X p_k)`
  over `ℚ[s]`), `newton_points_real` (at real `0 < s < 1/4`, `s ≠ 1/36, 1/12`),
  `newton_below_edges`;
* `chiA_eq` (`χ(a) = 9s(12s + 1)³(3a − 1)(3a − 2)`), `chiA_eq_zero_iff`, `third_not_int`;
* `edge_eq`, `edge_PU` (the slope-1/3 edge polynomial is, up to the factor `w²`,
  `−(12s + 1)³P_s(u³)/243` at `w = −u/3`);
* `sexS_eq_PU`, `bezout_SF` (`(36s − 1)² S − A·F = 3⁹s(12s + 1)³`), `no_common_root`,
  `sexS_ne_zero_at_zero`, `sexS_simple` (every root of `S` is simple), `derivative_sexPoly`,
  `nu_eq_neg_two`, `nu_eq_neg_two_real`;
* `factor_8s`, `factor_12s`, `p8_Xapp`, `Xapp_neg`, `D_neg`, `cyclicDet_ne_zero`,
  `chi_lead_pos`.

## Implementation notes

The `D`-module computation itself (the connection matrices of `M = D/(P₁, P₂)` over
`ℚ(X, s)`, the stability of `N`, the cyclic determinant, and that `𝓛_s` annihilates the eight
charges) is not formalized; nor is the passage from the Newton polygon to the formal
fundamental system. `Res_c(S, F) = 3²⁷s³(12s + 1)⁹` and `disc_c S = 3⁴²s²(4s − 1)⁴(12s + 1)⁹`
(`9 × 9` and `11 × 11` Sylvester determinants) are replaced by the Bézout identity
`bezout_SF` in `V = c³` (`Res_V = 3⁹s(12s + 1)³`) and by `sexS_simple`, which give the
consequences used in the follow-on paper: `S` and `F` have no common root, and `S` has only simple,
nonzero roots, for `s(12s + 1) ≠ 0`.

## References

* arXiv:2608.12191v4, Lemma `lem:zero-sector`, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupPoint

/-! ### The quantum-Lefschetz symbol -/

section Symbol

open BR

/-- `x⁴ − 2x³E = x³(x − 2E) = 3x⁴ − 2x³H`, the symbol of `n₁` at `X = s = 0`. -/
def nn : BR := ⟨0, 0, 0, 0, 1, 0, 0, 0, -2, 0⟩

theorem nn_eq : nn = xx ^ 3 * (xx - cst 2 * EE) ∧ nn = cst 3 * xx ^ 4 - cst 2 * xx ^ 3 * HH := by
  constructor <;> ext <;> simp [nn, pow_succ, xx, EE, HH, cst]; norm_num

/-- **`a · x³(x − 2E) = 0` iff `a` has no constant term and its degree-1 part is a multiple
of `L = 3x + 2E`.** -/
theorem mul_nn_eq_zero_iff (a : BR) : a * nn = 0 ↔ a.p0 = 0 ∧ 3 * a.q0 = 2 * a.p1 := by
  constructor
  · intro h
    have h4 := congrArg BR.p4 h
    have h9 := congrArg BR.q4 h
    simp [nn] at h4 h9
    exact ⟨h4, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext <;> simp [nn, h0]; linarith

/-- **`Ann(x³(x − 2E)) = L · H^•(B)`** (`lem:blp-H0`, proof of (1)). -/
theorem ann_nn_iff (a : BR) : a * nn = 0 ↔ ∃ b, a = LL * b := by
  rw [mul_nn_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨⟨a.p1 / 3, a.p2 / 3, a.p3 / 3, a.p4 / 3, 0,
      a.q1 - 2 * a.p2 / 3, a.q2 - 2 * a.p3 / 3, a.q3 - 2 * a.p4 / 3, a.q4, 0⟩, ?_⟩
    ext <;> simp [LL, cst, xx, EE, h0] <;> linarith
  · rintro ⟨b, rfl⟩
    simp [LL, cst, xx, EE]
    ring

/-- A parametrisation of `Ann(x³(x − 2E))` by `ℚ⁸`. -/
def annVec (v : Fin 8 → ℚ) : BR :=
  ⟨0, 3 * v 0, v 1, v 2, v 3, 2 * v 0, v 4, v 5, v 6, v 7⟩

theorem annVec_injective : Function.Injective annVec := by
  intro v w h
  have h1 := congrArg BR.p1 h; have h2 := congrArg BR.p2 h; have h3 := congrArg BR.p3 h
  have h4 := congrArg BR.p4 h; have h6 := congrArg BR.q1 h; have h7 := congrArg BR.q2 h
  have h8 := congrArg BR.q3 h; have h9 := congrArg BR.q4 h
  simp only [annVec] at h1 h2 h3 h4 h6 h7 h8 h9
  funext i
  fin_cases i <;> simp <;> linarith

theorem annVec_add (v w : Fin 8 → ℚ) : annVec (v + w) = annVec v + annVec w := by
  ext <;> simp [annVec] <;> ring

theorem annVec_smul (c : ℚ) (v : Fin 8 → ℚ) : annVec (c • v) = cst c * annVec v := by
  ext <;> simp [annVec, cst] <;> ring

/-- **The annihilator has dimension `8`:** it is the image of the injective linear map
`annVec : ℚ⁸ → H^•(B)`. -/
theorem annVec_range (a : BR) : a * nn = 0 ↔ ∃ v, annVec v = a := by
  rw [mul_nn_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨![a.p1 / 3, a.p2, a.p3, a.p4, a.q1, a.q2, a.q3, a.q4], ?_⟩
    ext <;> simp [annVec, h0] <;> linarith
  · rintro ⟨v, rfl⟩
    simp [annVec]; ring

/-- **`L · (x⁴ − 2x³E) = 0`**: the relation `x⁴ = 2x³E` of `H⁸(X̃)` that `n₁` deforms. -/
theorem LL_mul_nn : LL * nn = 0 := (ann_nn_iff LL).2 ⟨1, (mul_one _).symm⟩

end Symbol

/-! ### The coefficients of `𝓛_s` -/

section Operator

open Polynomial

variable {R : Type*} [CommRing R]

/-- `p₀`. -/
noncomputable def p0 (s : R) : R[X] :=
  C (18 * s * (12 * s + 1) ^ 3) * X ^ 3 + C (-24 * s * (4 * s - 1) * (8 * s + 1) ^ 2 * (10 * s + 1)) *
    X ^ 2 + C 0 * X + C 0
/-- `p₁`. -/
noncomputable def p1 (s : R) : R[X] :=
  C (81 * s * (12 * s + 1) ^ 3) * X ^ 3 +
    C (-24 * s * (4 * s - 1) * (8 * s + 1) * (288 * s ^ 2 + 69 * s + 4)) * X ^ 2 + C 0 * X + C 0
/-- `p₂`. -/
noncomputable def p2 (s : R) : R[X] :=
  C (81 * s * (12 * s + 1) ^ 3) * X ^ 3 +
    C (-6 * s * (4 * s - 1) * (4608 * s ^ 3 + 1872 * s ^ 2 + 252 * s + 11)) * X ^ 2 + C 0 * X + C 0
/-- `p₃`. -/
noncomputable def p3 (s : R) : R[X] :=
  C (12 * s * (12 * s - 1) * (12 * s + 1) ^ 2) * X ^ 2 + C (12 * s * (4 * s - 1) * (8 * s + 1) ^ 3) * X +
    C 0
/-- `p₄`. -/
noncomputable def p4 (s : R) : R[X] := C ((4 * s - 1) * (8 * s + 1) ^ 3 * (60 * s + 1)) * X + C 0
/-- `p₅`. -/
noncomputable def p5 (s : R) : R[X] :=
  C (-3 * (12 * s + 1) ^ 3 * (36 * s - 1)) * X ^ 2 +
    C (2 * (4 * s - 1) * (50688 * s ^ 4 + 7072 * s ^ 3 - 720 * s ^ 2 - 162 * s - 7)) * X +
    C (-2 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 3)
/-- `p₆`. -/
noncomputable def p6 (s : R) : R[X] :=
  C (-6 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2 * (34 * s + 3)) * X + C (6 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 3)
/-- `p₇`. -/
noncomputable def p7 (s : R) : R[X] :=
  C (12 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 3) * X + C (-6 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 3)
/-- `p₈`. -/
noncomputable def p8 (s : R) : R[X] :=
  C (-3 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 3) * X + C (2 * (4 * s - 1) ^ 3 * (8 * s + 1) ^ 3)

/-! The coefficients in expanded form. -/

theorem p0_eval (s x : R) : (p0 s).eval x = -6 * x ^ 2 * s * (-5184 * x * s ^ 3 - 1296 * x * s ^ 2 -
    108 * x * s - 3 * x + 10240 * s ^ 4 + 1024 * s ^ 3 - 480 * s ^ 2 - 88 * s - 4) := by
  simp [p0]; ring

theorem p1_eval (s x : R) : (p1 s).eval x = -3 * x ^ 2 * s * (-46656 * x * s ^ 3 - 11664 * x * s ^ 2 -
    972 * x * s - 27 * x + 73728 * s ^ 4 + 8448 * s ^ 3 - 3488 * s ^ 2 - 680 * s - 32) := by
  simp [p1]; ring

theorem p2_eval (s x : R) : (p2 s).eval x = -3 * x ^ 2 * s * (-46656 * x * s ^ 3 - 11664 * x * s ^ 2 -
    972 * x * s - 27 * x + 36864 * s ^ 4 + 5760 * s ^ 3 - 1728 * s ^ 2 - 416 * s - 22) := by
  simp [p2]; ring

theorem p3_eval (s x : R) : (p3 s).eval x = 12 * x * s * (1728 * x * s ^ 3 + 144 * x * s ^ 2 -
    12 * x * s - x + 2048 * s ^ 4 + 256 * s ^ 3 - 96 * s ^ 2 - 20 * s - 1) := by
  simp [p3]; ring

theorem p4_eval (s x : R) : (p4 s).eval x = x * (4 * s - 1) * (8 * s + 1) ^ 3 * (60 * s + 1) := by
  simp [p4]; ring

theorem p5_eval (s x : R) : (p5 s).eval x = -186624 * x ^ 2 * s ^ 4 - 41472 * x ^ 2 * s ^ 3 -
    2592 * x ^ 2 * s ^ 2 + 3 * x ^ 2 + 405504 * x * s ^ 5 - 44800 * x * s ^ 4 - 19904 * x * s ^ 3 +
    144 * x * s ^ 2 + 268 * x * s + 14 * x - 65536 * s ^ 6 + 24576 * s ^ 5 + 3072 * s ^ 4 -
    1408 * s ^ 3 - 96 * s ^ 2 + 24 * s + 2 := by
  simp [p5]; ring

theorem p6_eval (s x : R) : (p6 s).eval x = 6 * (4 * s - 1) ^ 2 * (-4896 * x * s ^ 3 - 1248 * x * s ^ 2 -
    106 * x * s - 3 * x + 2048 * s ^ 4 + 256 * s ^ 3 - 96 * s ^ 2 - 20 * s - 1) := by
  simp [p6]; ring

theorem p7_eval (s x : R) : (p7 s).eval x = -6 * (4 * s - 1) ^ 2 * (-3456 * x * s ^ 3 - 864 * x * s ^ 2 -
    72 * x * s - 2 * x + 2048 * s ^ 4 + 256 * s ^ 3 - 96 * s ^ 2 - 20 * s - 1) := by
  simp [p7]; ring

theorem p8_eval (s x : R) : (p8 s).eval x = (4 * s - 1) ^ 2 * (-5184 * x * s ^ 3 - 1296 * x * s ^ 2 -
    108 * x * s - 3 * x + 4096 * s ^ 4 + 512 * s ^ 3 - 192 * s ^ 2 - 40 * s - 2) := by
  simp [p8]; ring

/-- **`p₈ = (1 − 4s)²(2(4s − 1)(8s + 1)³ − 3(12s + 1)³X)`** (`lem:blp-H0`(1)). -/
theorem p8_eval_factor (s x : R) :
    (p8 s).eval x = (1 - 4 * s) ^ 2 * (2 * (4 * s - 1) * (8 * s + 1) ^ 3 - 3 * (12 * s + 1) ^ 3 * x) := by
  simp [p8]; ring

/-- **The two factorisations** `2048s⁴ + 256s³ − 96s² − 20s − 1 = (4s − 1)(8s + 1)³`,
`5184s³ + 1296s² + 108s + 3 = 3(12s + 1)³`. -/
theorem factor_8s (s : R) :
    2048 * s ^ 4 + 256 * s ^ 3 - 96 * s ^ 2 - 20 * s - 1 = (4 * s - 1) * (8 * s + 1) ^ 3 := by ring

theorem factor_12s (s : R) : 5184 * s ^ 3 + 1296 * s ^ 2 + 108 * s + 3 = 3 * (12 * s + 1) ^ 3 := by
  ring

/-- The leading `X`-coefficients of `p_k` (on the Newton polygon), by `k`. -/
def lead (k : ℕ) (s : R) : R :=
  match k with
  | 0 => 18 * s * (12 * s + 1) ^ 3
  | 1 => 81 * s * (12 * s + 1) ^ 3
  | 2 => 81 * s * (12 * s + 1) ^ 3
  | 3 => 12 * s * (12 * s - 1) * (12 * s + 1) ^ 2
  | 4 => (4 * s - 1) * (8 * s + 1) ^ 3 * (60 * s + 1)
  | 5 => -3 * (12 * s + 1) ^ 3 * (36 * s - 1)
  | 6 => -6 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 2 * (34 * s + 3)
  | 7 => 12 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 3
  | _ => -3 * (4 * s - 1) ^ 2 * (12 * s + 1) ^ 3

section Degrees

variable {s : R}

theorem natDegree_p0 (h : lead 0 s ≠ 0) : (p0 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p1 (h : lead 1 s ≠ 0) : (p1 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p2 (h : lead 2 s ≠ 0) : (p2 s).natDegree = 3 := natDegree_cubic h
theorem natDegree_p3 (h : lead 3 s ≠ 0) : (p3 s).natDegree = 2 := natDegree_quadratic h
theorem natDegree_p4 (h : lead 4 s ≠ 0) : (p4 s).natDegree = 1 := natDegree_linear h
theorem natDegree_p5 (h : lead 5 s ≠ 0) : (p5 s).natDegree = 2 := natDegree_quadratic h
theorem natDegree_p6 (h : lead 6 s ≠ 0) : (p6 s).natDegree = 1 := natDegree_linear h
theorem natDegree_p7 (h : lead 7 s ≠ 0) : (p7 s).natDegree = 1 := natDegree_linear h
theorem natDegree_p8 (h : lead 8 s ≠ 0) : (p8 s).natDegree = 1 := natDegree_linear h

/-- The list of `deg_X p_k`, `k = 0, …, 8`, given that all leading coefficients are nonzero. -/
theorem newton_points (h : ∀ k ≤ 8, lead k s ≠ 0) :
    [(p0 s).natDegree, (p1 s).natDegree, (p2 s).natDegree, (p3 s).natDegree, (p4 s).natDegree,
      (p5 s).natDegree, (p6 s).natDegree, (p7 s).natDegree, (p8 s).natDegree] =
      [3, 3, 3, 2, 1, 2, 1, 1, 1] := by
  rw [natDegree_p0 (h 0 (by norm_num)), natDegree_p1 (h 1 (by norm_num)),
    natDegree_p2 (h 2 (by norm_num)), natDegree_p3 (h 3 (by norm_num)),
    natDegree_p4 (h 4 (by norm_num)), natDegree_p5 (h 5 (by norm_num)),
    natDegree_p6 (h 6 (by norm_num)), natDegree_p7 (h 7 (by norm_num)),
    natDegree_p8 (h 8 (by norm_num))]

end Degrees

/-- **The Newton points over `ℚ[s]`** (`s` the variable, i.e. over `ℚ(s)`): `(k, deg_X p_k) =
(0,3), (1,3), (2,3), (3,2), (4,1), (5,2), (6,1), (7,1), (8,1)` (`lem:blp-H0`, proof of (2)). -/
theorem newton_points_generic :
    [(p0 (X : ℚ[X])).natDegree, (p1 (X : ℚ[X])).natDegree, (p2 (X : ℚ[X])).natDegree,
      (p3 (X : ℚ[X])).natDegree, (p4 (X : ℚ[X])).natDegree, (p5 (X : ℚ[X])).natDegree,
      (p6 (X : ℚ[X])).natDegree, (p7 (X : ℚ[X])).natDegree, (p8 (X : ℚ[X])).natDegree] =
      [3, 3, 3, 2, 1, 2, 1, 1, 1] := by
  apply newton_points
  intro k hk h
  have := congrArg (eval 1) h
  interval_cases k <;> simp [lead] at this <;> norm_num at this

/-- **The Newton points at a real `s ∈ (0, 1/4)`, `s ≠ 1/36, 1/12`** (at `s = 1/36` the point
`(5, 2)` drops to `(5, 1)`, and at `s = 1/12` the point `(3, 2)` to `(3, 1)`; both stay below the
edges, so the Newton polygon is the same for all `s ∈ (0, 1/4)`). -/
theorem newton_points_real {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) (h36 : s ≠ 1 / 36)
    (h12' : s ≠ 1 / 12) :
    [(p0 s).natDegree, (p1 s).natDegree, (p2 s).natDegree, (p3 s).natDegree, (p4 s).natDegree,
      (p5 s).natDegree, (p6 s).natDegree, (p7 s).natDegree, (p8 s).natDegree] =
      [3, 3, 3, 2, 1, 2, 1, 1, 1] := by
  apply newton_points
  have a : 12 * s + 1 ≠ 0 := by linarith
  have b : 8 * s + 1 ≠ 0 := by linarith
  have c : 4 * s - 1 ≠ 0 := by linarith
  have d : 36 * s - 1 ≠ 0 := fun h ↦ h36 (by linarith)
  have e : 12 * s - 1 ≠ 0 := fun h ↦ h12' (by linarith)
  have f : 60 * s + 1 ≠ 0 := by linarith
  have g : 34 * s + 3 ≠ 0 := by linarith
  have hs : s ≠ 0 := h0.ne'
  intro k hk
  interval_cases k <;> simp [lead, a, b, c, d, e, f, g, hs]

/-- **All Newton points lie on or below the two edges** `deg = 3` (`k ≤ 2`) and
`3 deg = 11 − k` (`k ≥ 2`); `k = 0, 1, 2` lie on the first, `k = 2, 5, 8` on the second. -/
theorem newton_below_edges :
    (∀ k : Fin 9, ([3, 3, 3, 2, 1, 2, 1, 1, 1] : List ℕ)[k]! ≤ 3 ∧
        3 * ([3, 3, 3, 2, 1, 2, 1, 1, 1] : List ℕ)[k]! + k ≤ 11 ∨ (k : ℕ) < 2) ∧
      ∀ k : Fin 9, (k : ℕ) ∈ [2, 5, 8] →
        3 * ([3, 3, 3, 2, 1, 2, 1, 1, 1] : List ℕ)[k]! + k = 11 := by
  decide

end Operator

/-! ### The edge polynomials -/

section Edges

variable {K : Type*} [Field K]

/-- The indicial polynomial of the slope-0 edge, `Σ_{k ≤ 2} lead_k (−a)^k` (`f = X^{−a}`). -/
def chiA (s a : K) : K := lead 0 s + lead 1 s * (-a) + lead 2 s * (-a) ^ 2

/-- **`χ(a) = 9s(12s + 1)³(3a − 1)(3a − 2)`** (`lem:blp-H0`, proof of (2)). -/
theorem chiA_eq (s a : K) : chiA s a = 9 * s * (12 * s + 1) ^ 3 * (3 * a - 1) * (3 * a - 2) := by
  simp only [chiA, lead]; ring

theorem chi_quad (a : K) : 18 - 81 * a + 81 * a ^ 2 = 9 * (3 * a - 1) * (3 * a - 2) := by ring

/-- **The indicial roots are `1/3` and `2/3`** when `s(12s + 1) ≠ 0` (characteristic `0`). -/
theorem chiA_eq_zero_iff [CharZero K] {s : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0) (a : K) :
    chiA s a = 0 ↔ a = 1 / 3 ∨ a = 2 / 3 := by
  rw [chiA_eq]
  have h9 : (9 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h9, hs, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    h12, false_or, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; field_simp; linear_combination h
    · right; field_simp; linear_combination h
  · rintro (h | h)
    · left; rw [h]; field_simp
    · right; rw [h]; field_simp

/-- **The indicial roots `1/3, 2/3` differ by a non-integer.** -/
theorem third_not_int (n : ℤ) : (2 / 3 - 1 / 3 : ℚ) ≠ n := by
  intro h
  have h' : (1 : ℚ) = 3 * n := by linarith
  have : (1 : ℤ) = 3 * n := by exact_mod_cast h'
  omega

/-- **`9s(12s + 1)³ > 0` for `0 < s`** (so the indicial polynomial has degree `2`). -/
theorem chi_lead_pos {s : ℝ} (h0 : 0 < s) : 0 < 9 * s * (12 * s + 1) ^ 3 := by positivity

/-- The slope-1/3 edge polynomial, `Σ_{k ∈ {2, 5, 8}} lead_k w^k` (`f = exp(3wX^{1/3})`). -/
def edgeW (s w : K) : K := lead 2 s * w ^ 2 + lead 5 s * w ^ 5 + lead 8 s * w ^ 8

/-- **The slope-1/3 edge polynomial** `= −3w²(12s + 1)³((1 − 4s)²w⁶ + (36s − 1)w³ − 27s)`. -/
theorem edge_eq (s w : K) : edgeW s w =
    -3 * w ^ 2 * (12 * s + 1) ^ 3 * ((1 - 4 * s) ^ 2 * w ^ 6 + (36 * s - 1) * w ^ 3 - 27 * s) := by
  simp only [edgeW, lead]; ring

/-- **At `w = −u/3` the edge polynomial is `P_s(u³)`:**
`(1 − 4s)²w⁶ + (36s − 1)w³ − 27s = P_s(u³)/729`, and
`−3(12s + 1)³((1 − 4s)²w⁶ + (36s − 1)w³ − 27s) = −(12s + 1)³P_s(u³)/243`. -/
theorem edge_PU [CharZero K] (s u : K) :
    (1 - 4 * s) ^ 2 * (-u / 3) ^ 6 + (36 * s - 1) * (-u / 3) ^ 3 - 27 * s = PU s (u ^ 3) / 729 ∧
    -3 * (12 * s + 1) ^ 3 * ((1 - 4 * s) ^ 2 * (-u / 3) ^ 6 + (36 * s - 1) * (-u / 3) ^ 3 - 27 * s) =
      -(12 * s + 1) ^ 3 / 243 * PU s (u ^ 3) := by
  constructor <;> simp only [PU] <;> field_simp <;> ring

/-! ### The exponent equation -/

/-- The sextic `S(c) = (1 − 4s)²c⁶ + 27(36s − 1)c³ − 19683s` (order `t^{11}`, `t = X^{1/3}`). -/
def sexS (s c : K) : K := (1 - 4 * s) ^ 2 * c ^ 6 + 27 * (36 * s - 1) * c ^ 3 - 19683 * s

/-- `F(c) = (36s − 1)c³ − 1458s`. -/
def linF (s c : K) : K := (36 * s - 1) * c ^ 3 - 1458 * s

theorem sexS_eq_PU (s c : K) : sexS s c = PU s (-c ^ 3) := by simp only [sexS, PU]; ring

theorem sexS_expand (s c : K) : sexS s c = 16 * c ^ 6 * s ^ 2 - 8 * c ^ 6 * s + c ^ 6 +
    972 * c ^ 3 * s - 27 * c ^ 3 - 19683 * s := by simp only [sexS]; ring

/-- **Bézout identity for `S`, `F`** (in `V = c³`; `Res_V = 3⁹s(12s + 1)³`, whose cube is
`Res_c(S, F) = 3²⁷s³(12s + 1)⁹`). -/
theorem bezout_SF (s c : K) :
    (36 * s - 1) ^ 2 * sexS s c - ((576 * s ^ 3 - 304 * s ^ 2 + 44 * s - 1) * c ^ 3 +
      23328 * s ^ 3 + 23328 * s ^ 2 - 486 * s + 27) * linF s c = 19683 * s * (12 * s + 1) ^ 3 := by
  simp only [sexS, linF]; ring

theorem no_common_root [CharZero K] {s c : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0)
    (hS : sexS s c = 0) (hF : linF s c = 0) : False := by
  have := bezout_SF s c
  rw [hS, hF] at this
  have : 19683 * s * (12 * s + 1) ^ 3 = 0 := by rw [← this]; ring
  simp [hs, h12] at this

theorem sexS_ne_zero_at_zero [CharZero K] {s : K} (hs : s ≠ 0) : sexS s 0 ≠ 0 := by
  simp [sexS, hs]

/-- **Every root of `S` is simple** for `s(12s + 1) ≠ 0`: `S(c) = 0` forces `c ≠ 0` and
`S'(c) = 6(1 − 4s)²c⁵ + 81(36s − 1)c² ≠ 0`. -/
theorem sexS_simple [CharZero K] {s c : K} (hs : s ≠ 0) (h12 : 1 + 12 * s ≠ 0) (hS : sexS s c = 0) :
    c ≠ 0 ∧ 6 * (1 - 4 * s) ^ 2 * c ^ 5 + 81 * (36 * s - 1) * c ^ 2 ≠ 0 := by
  have hc : c ≠ 0 := by rintro rfl; exact sexS_ne_zero_at_zero hs hS
  refine ⟨hc, fun hd ↦ ?_⟩
  -- `S' = 3c²Q'(c³)` and `4aQ − Q'² = −disc Q = −729(1 + 12s)³`
  have hq : 2 * (1 - 4 * s) ^ 2 * c ^ 3 + 27 * (36 * s - 1) = 0 := by
    have : 3 * c ^ 2 * (2 * (1 - 4 * s) ^ 2 * c ^ 3 + 27 * (36 * s - 1)) = 0 := by
      linear_combination hd
    simpa [hc] using this
  have key : 4 * (1 - 4 * s) ^ 2 * sexS s c - (2 * (1 - 4 * s) ^ 2 * c ^ 3 + 27 * (36 * s - 1)) ^ 2 =
      -(729 * (1 + 12 * s) ^ 3) := by simp only [sexS]; ring
  rw [hS, hq] at key
  have : 729 * (1 + 12 * s) ^ 3 = 0 := by linear_combination key
  simp [h12] at this

open Polynomial in
/-- `S` as a polynomial in `c`, and its derivative. -/
noncomputable def sexPoly (s : K) : K[X] :=
  C ((1 - 4 * s) ^ 2) * X ^ 6 + C (27 * (36 * s - 1)) * X ^ 3 + C (-19683 * s)

open Polynomial in
theorem sexPoly_eval (s c : K) : (sexPoly s).eval c = sexS s c := by
  simp [sexPoly, sexS]; ring

open Polynomial in
theorem derivative_sexPoly (s c : K) :
    (derivative (sexPoly s)).eval c = 6 * (1 - 4 * s) ^ 2 * c ^ 5 + 81 * (36 * s - 1) * c ^ 2 := by
  simp only [sexPoly, derivative_add, derivative_C_mul_X_pow, derivative_C]
  simp; ring

/-- **The exponent equation forces `ν = −2`:** if `S(c) = 0` and
`c(ν + 2)(12s + 1)³F(c)/27 = 0` (order `t^{10}`, modulo `S`), then `ν = −2`
(`lem:blp-H0`(2): `e^{−u/z}z²(1 + O(z))`). -/
theorem nu_eq_neg_two [CharZero K] {s c ν : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0)
    (hS : sexS s c = 0) (h : c * (ν + 2) * (12 * s + 1) ^ 3 * linF s c / 27 = 0) : ν = -2 := by
  have hc : c ≠ 0 := by rintro rfl; exact sexS_ne_zero_at_zero hs hS
  have hF : linF s c ≠ 0 := fun hF ↦ no_common_root hs h12 hS hF
  have h27 : (27 : K) ≠ 0 := by norm_num
  simp only [div_eq_zero_iff, mul_eq_zero, hc, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, h12, hF, h27, false_or, or_false] at h
  linear_combination h

/-- `nu_eq_neg_two` at a real `s > 0`, for the complex roots `c` of `S`. -/
theorem nu_eq_neg_two_real {s : ℝ} (h0 : 0 < s) {c ν : ℂ} (hS : sexS (s : ℂ) c = 0)
    (h : c * (ν + 2) * (12 * (s : ℂ) + 1) ^ 3 * linF (s : ℂ) c / 27 = 0) : ν = -2 := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h12 : 12 * (s : ℂ) + 1 ≠ 0 := by
    have : (12 * s + 1 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  exact nu_eq_neg_two hs h12 hS h

end Edges

/-! ### The apparent singularity and the cyclic determinant -/

section Apparent

/-- `X_app = 2(4s − 1)(8s + 1)³ / (3(12s + 1)³)`, the zero of `p₈`. -/
noncomputable def Xapp (s : ℝ) : ℝ := 2 * (4 * s - 1) * (8 * s + 1) ^ 3 / (3 * (12 * s + 1) ^ 3)

/-- **`p₈(X_app) = 0`.** -/
theorem p8_Xapp {s : ℝ} (h0 : 0 < s) : (p8 s).eval (Xapp s) = 0 := by
  have : (12 * s + 1) ^ 3 ≠ 0 := by positivity
  rw [p8_eval_factor, Xapp]
  field_simp
  ring

/-- **The apparent singularity is at negative `X`** for `0 < s < 1/4`. -/
theorem Xapp_neg {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : Xapp s < 0 := by
  unfold Xapp
  apply div_neg_of_neg_of_pos
  · have : 0 < (8 * s + 1) ^ 3 := by positivity
    nlinarith
  · positivity

/-- `D = 2(4s − 1)(8s + 1)³ − 3(12s + 1)³X < 0` for `X ≥ 0`, `0 < s < 1/4`. -/
theorem D_neg {s x : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) (hx : 0 ≤ x) :
    2 * (4 * s - 1) * (8 * s + 1) ^ 3 - 3 * (12 * s + 1) ^ 3 * x < 0 := by
  have : 0 < (8 * s + 1) ^ 3 := by positivity
  have : 0 ≤ (12 * s + 1) ^ 3 * x := by positivity
  nlinarith

/-- **The cyclic determinant `X³D/((4s − 1)³(4s + 3))` is nonzero** for `X > 0`, `0 < s < 1/4`
(`lem:blp-H0`, proof of (1)). -/
theorem cyclicDet_ne_zero {s x : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) (hx : 0 < x) :
    x ^ 3 * (2 * (4 * s - 1) * (8 * s + 1) ^ 3 - 3 * (12 * s + 1) ^ 3 * x) /
      ((4 * s - 1) ^ 3 * (4 * s + 3)) ≠ 0 := by
  have hD := D_neg h0 h1 hx.le
  have h4 : (4 * s - 1) ≠ 0 := by linarith
  have h3 : (4 * s + 3) ≠ 0 := by linarith
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ hx.ne') hD.ne
  · exact mul_ne_zero (pow_ne_zero _ h4) h3

/-- The complement determinant `2(4s − 1)(4s + 3)` is nonzero on
`0 < s < 1/4`. -/
theorem complDet_ne_zero {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : 2 * (4 * s - 1) * (4 * s + 3) ≠ 0 := by
  have : 2 * (4 * s - 1) * (4 * s + 3) < 0 := by nlinarith
  exact this.ne

end Apparent

end K3Atoms.BlowupPoint
