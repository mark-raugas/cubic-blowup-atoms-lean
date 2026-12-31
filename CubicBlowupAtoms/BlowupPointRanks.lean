/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Point blow-ups: the ranks of `c₁⋆` at every `s` (cyclicity certificate)

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": proof of Lemma
`lem:blp-spectrum`(2) for the fourfold and the threefold: the ranks `7, 6` (fourfold) and `5, 4`
(threefold) of `c₁⋆` and `(c₁⋆)²` hold at every `s ∈ (0, 1/4)`, not only over `ℚ(s)`.

The Batyrev ring at `q = 1` is `R_s = K[x,E]/(xⁿ − EL, (x+E)E − sL²)`, `L = 3x + 2E`, with
`n = 5` for `Bl_p X` and `n = 4` for `Bl_p Y`. Its lexicographic Gröbner basis (`E > x`) has
the standard monomials `1, x, …, x^{2n−2}, E`, and leading coefficients and denominators
products of powers of `4s − 1` and `12s + 1`. We do not formalize the Gröbner basis. Instead we
give the multiplication operators `mulX`, `mulE` on `K^{2n}` (the standard monomials, `E` last)
explicitly, for any field `K` and any `s` with `(4s − 1)(12s + 1) ≠ 0`, and prove:

* `mulX_mulE_comm`: the two operators commute;
* `rel_one`, `rel_two`: they satisfy the Batyrev relations `xⁿ = EL` and `(x+E)E = sL²`;
* `mulX_pow_e0`: `xⁱ·1` is the `i`-th standard vector, and `E·1` the last one, so `K^{2n}` is
  cyclic over `K[x,E]` with generator `1`;
* `w_zero`, `w_succ`: the vectors `w_k = x^k L · 1`;
* `minor_det`: the minor of `(L, xL, …, x^{2n−3}L)` on the rows `x, …, x^{2n−2}` is
  `−243/((4s−1)³(12s+1))` for `n = 5` and `81/((4s−1)²(12s+1))` for `n = 4` (via an explicit
  `LU` factorisation);
* `minor_det_ne_zero`, `w_linearIndependent`: on `0 < s < 1/4` (indeed whenever
  `(4s−1)(12s+1) ≠ 0`) the minor does not vanish, and the `w_k` are linearly independent.

By the first three items, `p ↦ p(mulX, mulE)·1` is a surjective `K[x,E]`-module map
`R_s → K^{2n}` taking `x^k L` to `w_k`. So the classes of `L, xL, …, x^{2n−3}L` are linearly
independent in `R_s`, `L · R_s` has dimension at least `2n − 2` (that is `8`, resp. `6`), and, with
the upper bound `dim L · R_s ≤ 2n − 2` from the paper, `L` is a cyclic vector for `x` on `L · R_s`,
at every such `s`. With `P_s(0) = −19683s ≠ 0` (resp. `Q_s(0) = −432s ≠ 0`) this gives a single
Jordan block of size `2` for the eigenvalue `0` of `c₁⋆`, hence the ranks; that step, and the
identification of `L · R_s` with the ambient quantum ring, are in the paper.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma
  `lem:blp-spectrum`(2)
-/

@[expose] public section

namespace K3Atoms.BlowupPointRanks

variable {K : Type*} [Field K]

/-! ### The fourfold `Bl_p X` (`n = 5`, `R_s` of dimension `10`) -/

namespace Fourfold

/-- Multiplication by `x` on `K¹⁰`, basis `1, x, …, x⁸, E`:
`x·x⁸ = 27s/(4s−1)² x³ + (36s−1)/(4s−1)² x⁶` and `x·E = −18s/(12s+1) x² − (4s−1)/(12s+1) x⁵`. -/
def mulX (s : K) (v : Fin 10 → K) : Fin 10 → K :=
  ![0, v 0, v 1 + (-18 * s / (12 * s + 1)) * v 9, v 2 + 27 * s / (4 * s - 1) ^ 2 * v 8, v 3,
    v 4 + (-(4 * s - 1) / (12 * s + 1)) * v 9, v 5 + (36 * s - 1) / (4 * s - 1) ^ 2 * v 8, v 6,
    v 7, 0]

/-- Multiplication by `E` on `K¹⁰`, basis `1, x, …, x⁸, E` (the normal forms of `xʲE` and
`E²` for the lexicographic Gröbner basis). -/
def mulE (s : K) (v : Fin 10 → K) : Fin 10 → K :=
  ![0, 0,
    (-18 * s / (12 * s + 1)) * v 1 + 27 * s / (12 * s + 1) * v 9,
    (-18 * s / (12 * s + 1)) * v 2 + (-27 * s / ((4 * s - 1) * (12 * s + 1))) * v 5 +
      (-27 * s * (72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) ^ 3 * (12 * s + 1))) * v 8,
    (-18 * s / (12 * s + 1)) * v 3 + (-27 * s / ((4 * s - 1) * (12 * s + 1))) * v 6,
    (-(4 * s - 1) / (12 * s + 1)) * v 1 + (-18 * s / (12 * s + 1)) * v 4 +
      (-27 * s / ((4 * s - 1) * (12 * s + 1))) * v 7 + (12 * s - 1) / (12 * s + 1) * v 9,
    (-(4 * s - 1) / (12 * s + 1)) * v 2 +
      (-(72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) * (12 * s + 1))) * v 5 +
      (-(3024 * s ^ 3 + 360 * s ^ 2 - 27 * s + 1) / ((4 * s - 1) ^ 3 * (12 * s + 1))) * v 8,
    (-(4 * s - 1) / (12 * s + 1)) * v 3 +
      (-(72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) * (12 * s + 1))) * v 6,
    (-(4 * s - 1) / (12 * s + 1)) * v 4 +
      (-(72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) * (12 * s + 1))) * v 7,
    v 0]

/-- Multiplication by `L = 3x + 2E`. -/
def mulL (s : K) (v : Fin 10 → K) : Fin 10 → K := fun i => 3 * mulX s v i + 2 * mulE s v i

/-- The unit `1`. -/
def e0 : Fin 10 → K := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem mulX_mulE_comm (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 10 → K) :
    mulX s (mulE s v) = mulE s (mulX s v) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE] <;> field_simp <;> ring

/-- **First Batyrev relation** `x⁵ = EL` (at `q = 1`). -/
theorem rel_one (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 10 → K) :
    mulX s (mulX s (mulX s (mulX s (mulX s v)))) = mulE s (mulL s v) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE, mulL] <;> field_simp <;> ring

/-- **Second Batyrev relation** `(x+E)E = sL²`. -/
theorem rel_two (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 10 → K) :
    (fun i => mulX s (mulE s v) i + mulE s (mulE s v) i) = fun i => s * mulL s (mulL s v) i := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE, mulL] <;> field_simp <;> ring

/-- `K¹⁰` is cyclic with generator `1`: `xⁱ·1` is the `i`-th standard vector (`i ≤ 8`) and
`E·1` is the last one. -/
theorem mulX_pow_e0 (s : K) :
    mulX s (e0 (K := K)) = ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (mulX s)^[8] (e0 (K := K)) = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ∧
    mulE s (e0 (K := K)) = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [mulX, mulE, e0, Function.iterate_succ_apply']

/-- The vectors `w_k = x^k L · 1`, `k = 0, …, 7`. -/
def w (s : K) : Fin 8 → Fin 10 → K :=
  let p := 3 / (12 * s + 1)
  let q := -2 * (4 * s - 1) / (12 * s + 1)
  let f := -54 * s / ((4 * s - 1) * (12 * s + 1))
  let g := -(60 * s + 1) / ((4 * s - 1) * (12 * s + 1))
  ![![0, 3, 0, 0, 0, 0, 0, 0, 0, 2],
    ![0, 0, p, 0, 0, q, 0, 0, 0, 0],
    ![0, 0, 0, p, 0, 0, q, 0, 0, 0],
    ![0, 0, 0, 0, p, 0, 0, q, 0, 0],
    ![0, 0, 0, 0, 0, p, 0, 0, q, 0],
    ![0, 0, 0, f, 0, 0, g, 0, 0, 0],
    ![0, 0, 0, 0, f, 0, 0, g, 0, 0],
    ![0, 0, 0, 0, 0, f, 0, 0, g, 0]]

theorem w_zero (s : K) : w s 0 = mulL s e0 := by
  funext i
  fin_cases i <;> simp [w, mulL, mulX, mulE, e0]

theorem w_succ (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (k : Fin 7) :
    mulX s (w s k.castSucc) = w s k.succ := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases k <;> fin_cases i <;> simp [w, mulX] <;> field_simp <;> ring

/-- The minor of `(L, xL, …, x⁷L)` on the rows `x, …, x⁸`. -/
def minor (s : K) : Matrix (Fin 8) (Fin 8) K := Matrix.of fun i k => w s k i.succ.castSucc

/-- The lower factor of the `LU` factorisation of `minor`. -/
def lowerF (s : K) : Matrix (Fin 8) (Fin 8) K :=
  let l := -2 * (4 * s - 1) / 3
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, l, 0, 0, 1, 0, 0, 0;
     0, 0, l, 0, 0, 1, 0, 0;
     0, 0, 0, l, 0, 0, 1, 0;
     0, 0, 0, 0, l, 0, 0, 1]

/-- The upper factor of the `LU` factorisation of `minor`. -/
def upperF (s : K) : Matrix (Fin 8) (Fin 8) K :=
  let p := 3 / (12 * s + 1)
  let f := -54 * s / ((4 * s - 1) * (12 * s + 1))
  let u := -(12 * s + 1) / (4 * s - 1)
  !![3, 0, 0, 0, 0, 0, 0, 0;
     0, p, 0, 0, 0, 0, 0, 0;
     0, 0, p, 0, 0, f, 0, 0;
     0, 0, 0, p, 0, 0, f, 0;
     0, 0, 0, 0, p, 0, 0, f;
     0, 0, 0, 0, 0, u, 0, 0;
     0, 0, 0, 0, 0, 0, u, 0;
     0, 0, 0, 0, 0, 0, 0, u]

theorem minor_eq_mul [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    minor s = lowerF s * upperF s := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [minor, w, lowerF, upperF, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

/-- **The minor**: `det = −243/((4s−1)³(12s+1))`. -/
theorem minor_det [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    (minor s).det = -243 / ((4 * s - 1) ^ 3 * (12 * s + 1)) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  have hL : (lowerF s).IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [lowerF]
  have hU : (upperF s).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [upperF]
  rw [minor_eq_mul s h4 h12, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU]
  simp [Fin.prod_univ_succ, lowerF, upperF]
  field_simp
  ring

theorem minor_det_ne_zero [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    (minor s).det ≠ 0 := by
  rw [minor_det s h4 h12]
  exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ h4) h12)

/-- The `w_k` are linearly independent whenever `(4s−1)(12s+1) ≠ 0`. -/
theorem w_linearIndependent [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    LinearIndependent K (w s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : (minor s).mulVec c = 0 := by
    funext i
    have := congrFun hc i.succ.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, minor, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := Matrix.eq_zero_of_mulVec_eq_zero (minor_det_ne_zero s h4 h12) hm
  exact fun k => congrFun this k

end Fourfold

/-! ### The threefold `Bl_p Y` (`n = 4`, `R_s` of dimension `8`) -/

namespace Threefold

/-- Multiplication by `x` on `K⁸`, basis `1, x, …, x⁶, E`. -/
def mulX (s : K) (v : Fin 8 → K) : Fin 8 → K :=
  ![0, v 0, v 1 + (-18 * s / (12 * s + 1)) * v 7, v 2 + 27 * s / (4 * s - 1) ^ 2 * v 6,
    v 3 + (-(4 * s - 1) / (12 * s + 1)) * v 7, v 4 + (36 * s - 1) / (4 * s - 1) ^ 2 * v 6, v 5, 0]

/-- Multiplication by `E` on `K⁸`, basis `1, x, …, x⁶, E`. -/
def mulE (s : K) (v : Fin 8 → K) : Fin 8 → K :=
  ![0, 0,
    (-18 * s / (12 * s + 1)) * v 1 + 27 * s / (12 * s + 1) * v 7,
    (-18 * s / (12 * s + 1)) * v 2 + (-27 * s / ((4 * s - 1) * (12 * s + 1))) * v 4 +
      (-27 * s * (72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) ^ 3 * (12 * s + 1))) * v 6,
    (-(4 * s - 1) / (12 * s + 1)) * v 1 + (-18 * s / (12 * s + 1)) * v 3 +
      (-27 * s / ((4 * s - 1) * (12 * s + 1))) * v 5 + (12 * s - 1) / (12 * s + 1) * v 7,
    (-(4 * s - 1) / (12 * s + 1)) * v 2 +
      (-(72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) * (12 * s + 1))) * v 4 +
      (-(3024 * s ^ 3 + 360 * s ^ 2 - 27 * s + 1) / ((4 * s - 1) ^ 3 * (12 * s + 1))) * v 6,
    (-(4 * s - 1) / (12 * s + 1)) * v 3 +
      (-(72 * s ^ 2 + 18 * s - 1) / ((4 * s - 1) * (12 * s + 1))) * v 5,
    v 0]

/-- Multiplication by `L = 3x + 2E`. -/
def mulL (s : K) (v : Fin 8 → K) : Fin 8 → K := fun i => 3 * mulX s v i + 2 * mulE s v i

/-- The unit `1`. -/
def e0 : Fin 8 → K := ![1, 0, 0, 0, 0, 0, 0, 0]

theorem mulX_mulE_comm (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 8 → K) :
    mulX s (mulE s v) = mulE s (mulX s v) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE] <;> field_simp <;> ring

/-- **First Batyrev relation** `x⁴ = EL` (at `q = 1`). -/
theorem rel_one (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 8 → K) :
    mulX s (mulX s (mulX s (mulX s v))) = mulE s (mulL s v) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE, mulL] <;> field_simp <;> ring

/-- **Second Batyrev relation** `(x+E)E = sL²`. -/
theorem rel_two (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (v : Fin 8 → K) :
    (fun i => mulX s (mulE s v) i + mulE s (mulE s v) i) = fun i => s * mulL s (mulL s v) i := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases i <;> simp [mulX, mulE, mulL] <;> field_simp <;> ring

/-- `K⁸` is cyclic with generator `1`. -/
theorem mulX_pow_e0 (s : K) :
    mulX s (e0 (K := K)) = ![0, 1, 0, 0, 0, 0, 0, 0] ∧
    (mulX s)^[6] (e0 (K := K)) = ![0, 0, 0, 0, 0, 0, 1, 0] ∧
    mulE s (e0 (K := K)) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [mulX, mulE, e0, Function.iterate_succ_apply']

/-- The vectors `w_k = x^k L · 1`, `k = 0, …, 5`. -/
def w (s : K) : Fin 6 → Fin 8 → K :=
  let p := 3 / (12 * s + 1)
  let q := -2 * (4 * s - 1) / (12 * s + 1)
  let f := -54 * s / ((4 * s - 1) * (12 * s + 1))
  let g := -(60 * s + 1) / ((4 * s - 1) * (12 * s + 1))
  ![![0, 3, 0, 0, 0, 0, 0, 2],
    ![0, 0, p, 0, q, 0, 0, 0],
    ![0, 0, 0, p, 0, q, 0, 0],
    ![0, 0, 0, 0, p, 0, q, 0],
    ![0, 0, 0, f, 0, g, 0, 0],
    ![0, 0, 0, 0, f, 0, g, 0]]

theorem w_zero (s : K) : w s 0 = mulL s e0 := by
  funext i
  fin_cases i <;> simp [w, mulL, mulX, mulE, e0]

theorem w_succ (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) (k : Fin 5) :
    mulX s (w s k.castSucc) = w s k.succ := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  funext i
  fin_cases k <;> fin_cases i <;> simp [w, mulX] <;> field_simp <;> ring

/-- The minor of `(L, xL, …, x⁵L)` on the rows `x, …, x⁶`. -/
def minor (s : K) : Matrix (Fin 6) (Fin 6) K := Matrix.of fun i k => w s k i.succ.castSucc

/-- The lower factor of the `LU` factorisation of `minor`. -/
def lowerF (s : K) : Matrix (Fin 6) (Fin 6) K :=
  let l := -2 * (4 * s - 1) / 3
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, l, 0, 1, 0, 0;
     0, 0, l, 0, 1, 0;
     0, 0, 0, l, 0, 1]

/-- The upper factor of the `LU` factorisation of `minor`. -/
def upperF (s : K) : Matrix (Fin 6) (Fin 6) K :=
  let p := 3 / (12 * s + 1)
  let f := -54 * s / ((4 * s - 1) * (12 * s + 1))
  let u := -(12 * s + 1) / (4 * s - 1)
  !![3, 0, 0, 0, 0, 0;
     0, p, 0, 0, 0, 0;
     0, 0, p, 0, f, 0;
     0, 0, 0, p, 0, f;
     0, 0, 0, 0, u, 0;
     0, 0, 0, 0, 0, u]

theorem minor_eq_mul [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    minor s = lowerF s * upperF s := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [minor, w, lowerF, upperF, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

/-- **The minor for `Bl_p Y`**: `det = 81/((4s−1)²(12s+1))`. -/
theorem minor_det [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    (minor s).det = 81 / ((4 * s - 1) ^ 2 * (12 * s + 1)) := by
  have h4' : s * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have h12' : s * 12 + 1 ≠ 0 := by rwa [mul_comm]
  have h4'' : 1 - s * 4 ≠ 0 := by intro h; apply h4'; linear_combination -h
  have hL : (lowerF s).IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all [lowerF]
  have hU : (upperF s).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [upperF]
  rw [minor_eq_mul s h4 h12, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU]
  simp [Fin.prod_univ_succ, lowerF, upperF]
  field_simp
  ring

theorem minor_det_ne_zero [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    (minor s).det ≠ 0 := by
  rw [minor_det s h4 h12]
  exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ h4) h12)

/-- The `w_k` are linearly independent whenever `(4s−1)(12s+1) ≠ 0`. -/
theorem w_linearIndependent [CharZero K] (s : K) (h4 : 4 * s - 1 ≠ 0) (h12 : 12 * s + 1 ≠ 0) :
    LinearIndependent K (w s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : (minor s).mulVec c = 0 := by
    funext i
    have := congrFun hc i.succ.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, minor, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := Matrix.eq_zero_of_mulVec_eq_zero (minor_det_ne_zero s h4 h12) hm
  exact fun k => congrFun this k

end Threefold

/-- **Nonvanishing on `(0, 1/4)`** (`Bl_p X`): there `4s − 1 ≠ 0` and `12s + 1 ≠ 0`. -/
theorem fourfold_minor_ne_zero_of_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    (Fourfold.minor s).det ≠ 0 :=
  Fourfold.minor_det_ne_zero s (by linarith) (by linarith)

/-- **Nonvanishing on `(0, 1/4)`** (`Bl_p Y`). -/
theorem threefold_minor_ne_zero_of_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    (Threefold.minor s).det ≠ 0 :=
  Threefold.minor_det_ne_zero s (by linarith) (by linarith)

/-- The fourfold minor over `ℚ(s)`: the generic point `s = X` of `RatFunc ℚ`. -/
theorem fourfold_minor_det_ratFunc :
    (Fourfold.minor (RatFunc.X : RatFunc ℚ)).det =
      -243 / ((4 * RatFunc.X - 1) ^ 3 * (12 * RatFunc.X + 1)) := by
  apply Fourfold.minor_det
  · have e : (4 * RatFunc.X - 1 : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (4 * Polynomial.X - 1) := by
      rw [map_sub, map_mul, RatFunc.algebraMap_X, map_one, map_ofNat]
    rw [e, Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  · have e : (12 * RatFunc.X + 1 : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (12 * Polynomial.X + 1) := by
      rw [map_add, map_mul, RatFunc.algebraMap_X, map_one, map_ofNat]
    rw [e, Ne, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    intro h
    simpa using congrArg (Polynomial.eval 0) h

end K3Atoms.BlowupPointRanks
