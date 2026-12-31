/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The conifold point of the line blow-up mirror: Condition 7.2 of Galkin–Iritani

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`lem:bll-osc`(2) and the text after Corollary `cor:bll-tau0`: the exact part of the verification of
[GI, Condition 7.2] (arXiv:1508.00719) for `X̃ = Bl_ℓ X`, `X` a cubic fourfold.

The mirror is `Z = {W₁ = 1} ⊂ (ℂ^×)⁵`, `W₁ = s/P + t₅ + t₁`, `P = t₁⋯t₅`, with potential
`W₀ = t₂ + t₃ + t₄ + t₁t₂t₃t₄`. In logarithmic coordinates `xᵢ = log tᵢ` the gradient and
Hessian of a Laurent monomial `c·t^b` are `c·t^b·b` and `c·t^b·bbᵀ`, so with `p = s/P` and
`m = t₁t₂t₃t₄`:

* `∇W₀ = (m, a + m, a + m, a + m, 0)` at `t₂ = t₃ = t₄ = a`, `∇W₁ = (t₁ − p, −p, −p, −p, t₅ − p)`;
* `Hess W₀ = a(E₂₂ + E₃₃ + E₄₄) + m·uuᵀ`, `u = (1, 1, 1, 1, 0)`;
* `Hess W₁ = p·𝟙𝟙ᵀ + t₁E₁₁ + t₅E₅₅`.

## Main results

* `lagrange_iff`: the Lagrange equations `∇W₀ = μ∇W₁` with `t₂ = t₃ = t₄ = a` force `t₅ = p`,
  `μ = −(a + m)/p` and `ap = (a + m)t₁` (for unequal `t₂, t₃, t₄` the equations `t_j + m = −μp`
  force `t₂ = t₃ = t₄`; this step is not formalized);
* `crit_point`: at `t₁ = (1 − 2r²)/3`, `a = 3r/(1 − 2r²)`, `t₅ = (1 + r²)/3`, `s = s(r)` the point
  lies on `Z_ℝ` (`on_Z`), satisfies the Lagrange equations with `μ = −(a + m)/p`, and `W₀ = T(r)`
  (`value`);
* `crit_unique`: conversely every critical point of `W₀|Z_ℝ` with `t₂ = t₃ = t₄` is of this form
  for `r = ((1 − 3t₁)/2)^{1/2}` (the constraint `1 − 3t₁ = 2t₁²a²`);
* `bH_det`: the determinant of the generic bordered matrix of this shape;
* `bordered_det_crit`: at the critical point the bordered Hessian has determinant
  `−81r⁴(1 + r²)(1 + 3r² − 2r⁴)/(1 − 2r²)⁵`, and `bordered_det_crit_neg`: it is negative for
  `0 < r < 2^{−1/2}`, so the critical point is non-degenerate (that it is the minimum of `W₀`
  on `Z_ℝ` is in the paper).

## Implementation notes

The reduction of [GI, Condition 7.2(c)] to the bordered Hessian (non-degeneracy of a constrained
critical point) and the identification of `(Z, f₀)` with the mirror of [GI, §7] at `𝐭 = 0`
(`s = 1`, `f₀ = W₀ − 2`) are not formalized; they are in the paper.

## References

* S. Galkin, H. Iritani, *Gamma conjecture via mirror symmetry*, arXiv:1508.00719, §7,
  Condition 7.2 and Theorem 7.5
-/

@[expose] public section

namespace K3Atoms.BlowupLine.Conifold

/-! ### The Lagrange equations -/

/-- **The Lagrange equations at `t₂ = t₃ = t₄ = a`.** With `m = t₁a³` and `p = s/P`, the five
equations `∇W₀ = μ∇W₁` in log coordinates are `m = μ(t₁ − p)`, `a + m = −μp` (three times) and
`0 = μ(t₅ − p)`; for `m > 0`, `p > 0` they hold iff `t₅ = p`, `μ = −(a + m)/p` and
`ap = (a + m)t₁`. (For unequal `t₂, t₃, t₄` the middle equations `t_j + m = −μp` already force
`t₂ = t₃ = t₄`; this step is not formalized.) -/
theorem lagrange_iff {t₁ a t₅ p μ : ℝ} (hm : 0 < t₁ * a ^ 3) (hp : 0 < p) :
    (t₁ * a ^ 3 = μ * (t₁ - p) ∧ a + t₁ * a ^ 3 = -μ * p ∧ 0 = μ * (t₅ - p)) ↔
      (t₅ = p ∧ μ = -(a + t₁ * a ^ 3) / p ∧ a * p = (a + t₁ * a ^ 3) * t₁) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hμ : μ ≠ 0 := by
      rintro rfl; rw [zero_mul] at h1; linarith
    have ht5 : t₅ = p := by
      have := (mul_eq_zero.mp h3.symm).resolve_left hμ; linarith
    have hμ' : μ = -(a + t₁ * a ^ 3) / p := by
      field_simp; linarith
    refine ⟨ht5, hμ', ?_⟩
    rw [hμ'] at h1
    field_simp at h1
    nlinarith [h1]
  · rintro ⟨h5, hμ, h⟩
    subst h5
    refine ⟨?_, ?_, by ring⟩
    · rw [hμ]; field_simp; nlinarith [h]
    · rw [hμ]; field_simp

/-! ### The critical point in the parameter `r` -/

/-- `t₁ = (1 − 2r²)/3`. -/
noncomputable def t1c (r : ℝ) : ℝ := (1 - 2 * r ^ 2) / 3

/-- `t₂ = t₃ = t₄ = a = 3r/(1 − 2r²)`. -/
noncomputable def ac (r : ℝ) : ℝ := 3 * r / (1 - 2 * r ^ 2)

/-- `t₅ = (1 − t₁)/2 = (1 + r²)/3`. -/
noncomputable def t5c (r : ℝ) : ℝ := (1 + r ^ 2) / 3

/-- `s(r) = r³(1 + r²)²/(1 − 2r²)²`. -/
noncomputable def sOf (r : ℝ) : ℝ := r ^ 3 * (1 + r ^ 2) ^ 2 / (1 - 2 * r ^ 2) ^ 2

/-- `m = t₁a³`. -/
noncomputable def mc (r : ℝ) : ℝ := t1c r * ac r ^ 3

/-- `P = t₁a³t₅`. -/
noncomputable def Pc (r : ℝ) : ℝ := t1c r * ac r ^ 3 * t5c r

/-- The multiplier `μ = −(a + m)/p`, `p = t₅`. -/
noncomputable def muc (r : ℝ) : ℝ := -(ac r + mc r) / t5c r

section Crit

variable {r : ℝ} (hr : 0 < r) (hr2 : 2 * r ^ 2 < 1)
include hr hr2

omit hr in
theorem t1c_pos : 0 < t1c r := by unfold t1c; linarith
theorem ac_pos : 0 < ac r := by unfold ac; apply div_pos <;> linarith
omit hr2 in
theorem t5c_pos : 0 < t5c r := by unfold t5c; positivity

/-- **`p = s/P = t₅`** at the critical point. -/
theorem p_eq : sOf r / Pc r = t5c r := by
  have h1 : (1 - 2 * r ^ 2) ≠ 0 := by linarith
  have h0 : r ≠ 0 := hr.ne'
  have h5 : (1 + r ^ 2) ≠ 0 := by positivity
  have h1' : 1 - r ^ 2 * 2 ≠ 0 := by linarith
  unfold sOf Pc t1c ac t5c
  rw [div_eq_iff (by positivity)]
  field_simp

/-- **The critical point lies on `Z_ℝ`:** `s/P + t₅ + t₁ = 1`. -/
theorem on_Z : sOf r / Pc r + t5c r + t1c r = 1 := by
  rw [p_eq hr hr2]; unfold t5c t1c; ring

/-- **The Lagrange equations hold** with `μ = −(a + m)/p`. -/
theorem crit_point :
    mc r = muc r * (t1c r - sOf r / Pc r) ∧ ac r + mc r = -muc r * (sOf r / Pc r) ∧
      0 = muc r * (t5c r - sOf r / Pc r) := by
  have h1 : (1 - 2 * r ^ 2) ≠ 0 := by linarith
  have h5 : t5c r ≠ 0 := (t5c_pos hr).ne'
  rw [p_eq hr hr2]
  refine ⟨?_, ?_, by ring⟩
  · unfold muc mc t1c ac t5c; field_simp; ring
  · unfold muc; field_simp

/-- **The value:** `W₀ = 3a + t₁a³ = 9r(1 − r²)/(1 − 2r²)² = T(r)`. -/
theorem value : 3 * ac r + t1c r * ac r ^ 3 = 9 * r * (1 - r ^ 2) / (1 - 2 * r ^ 2) ^ 2 := by
  have h1 : (1 - 2 * r ^ 2) ≠ 0 := by linarith
  unfold ac t1c; field_simp; ring

end Crit

/-- **Every critical point with `t₂ = t₃ = t₄` is the one of `crit_point`.** If `t₁, a > 0`,
`t₅ = (1 − t₁)/2` (the constraint with `p = t₅`) and `ap = (a + t₁a³)t₁` (`lagrange_iff`), then
`1 − 3t₁ = 2t₁²a²`; so `t₁ < 1/3` and, with `r = ((1 − 3t₁)/2)^{1/2}`, `t₁ = t1c r`, `a = ac r`,
and `s = t₁a³t₅²` is `sOf r`. -/
theorem crit_unique {t₁ a s : ℝ} (ht : 0 < t₁) (ha : 0 < a)
    (h : a * ((1 - t₁) / 2) = (a + t₁ * a ^ 3) * t₁) (hs : s = t₁ * a ^ 3 * ((1 - t₁) / 2) ^ 2) :
    ∃ r, 0 < r ∧ 2 * r ^ 2 < 1 ∧ t₁ = t1c r ∧ a = ac r ∧ s = sOf r := by
  have key : 1 - 3 * t₁ = 2 * t₁ ^ 2 * a ^ 2 := by
    have : a * (1 - 3 * t₁ - 2 * t₁ ^ 2 * a ^ 2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left ha.ne'
    linarith
  have hpos : 0 < (1 - 3 * t₁) / 2 := by
    have : 0 < 2 * t₁ ^ 2 * a ^ 2 := by positivity
    linarith
  set r := Real.sqrt ((1 - 3 * t₁) / 2) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = (1 - 3 * t₁) / 2 := Real.sq_sqrt hpos.le
  have hra : r = t₁ * a := by
    have h' : r ^ 2 = (t₁ * a) ^ 2 := by rw [hr2]; nlinarith [key]
    have hta : 0 < t₁ * a := mul_pos ht ha
    nlinarith [sq_nonneg (r - t₁ * a), sq_nonneg (r + t₁ * a)]
  have hden : 1 - 2 * r ^ 2 = 3 * t₁ := by rw [hr2]; ring
  refine ⟨r, hr, by nlinarith, ?_, ?_, ?_⟩
  · unfold t1c; rw [hden]; ring
  · unfold ac; rw [hden, hra]; field_simp
  · unfold sOf; rw [hden, hs]
    have h1 : 1 + r ^ 2 = 3 * (1 - t₁) / 2 := by rw [hr2]; ring
    rw [h1, hra]; field_simp

/-! ### The bordered Hessian -/

/-- The bordered matrix `[[0, gᵀ], [g, H]]` of the shape at `t₂ = t₃ = t₄`: border
`g = (g₁, g₂, g₂, g₂, g₅)`, Hessian block `K·uuᵀ + a·diag(0, 1, 1, 1)` on the first four coordinates
with the extra `A₁` at `(1, 1)`, `M` in the last row and column and `M + B₅` at `(5, 5)`. -/
def bH (K A₁ a M B₅ g₁ g₂ g₅ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, g₁, g₂, g₂, g₂, g₅;
     g₁, K + A₁, K, K, K, M;
     g₂, K, K + a, K, K, M;
     g₂, K, K, K + a, K, M;
     g₂, K, K, K, K + a, M;
     g₅, M, M, M, M, M + B₅]

/-- `Hess L = Hess W₀ − μ Hess W₁` in log coordinates at `t₂ = t₃ = t₄ = a`, `m = t₁a³`:
`a·diag(0, 1, 1, 1, 0) + m·uuᵀ − μ(p·𝟙𝟙ᵀ + diag(t₁, 0, 0, 0, t₅))`, `u = (1, 1, 1, 1, 0)`. -/
noncomputable def hessL (t₁ a t₅ p μ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![0, a, a, a, 0] + (t₁ * a ^ 3) • Matrix.vecMulVec ![1, 1, 1, 1, 0] ![1, 1, 1, 1, 0]
    - μ • (p • Matrix.of (fun _ _ ↦ (1 : ℝ)) + Matrix.diagonal ![t₁, 0, 0, 0, t₅])

/-- `∇W₁ = (t₁ − p, −p, −p, −p, t₅ − p)` in log coordinates. -/
def gradW1 (t₁ t₅ p : ℝ) : Fin 5 → ℝ := ![t₁ - p, -p, -p, -p, t₅ - p]

/-- **The bordered Hessian of `L = W₀ − μW₁` has the shape `bH`**, with `K = m − μp`,
`A₁ = −μt₁`, `M = −μp`, `B₅ = −μt₅` and border `∇W₁`. -/
theorem bH_block (t₁ a t₅ p μ : ℝ) :
    (bH (t₁ * a ^ 3 - μ * p) (-μ * t₁) a (-μ * p) (-μ * t₅) (t₁ - p) (-p) (t₅ - p)).submatrix
        Fin.succ Fin.succ = hessL t₁ a t₅ p μ ∧
      (fun j ↦ bH (t₁ * a ^ 3 - μ * p) (-μ * t₁) a (-μ * p) (-μ * t₅) (t₁ - p) (-p) (t₅ - p)
        0 j.succ) = gradW1 t₁ t₅ p := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bH, hessL, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.of_apply] <;>
      simp <;> ring
  · funext j; fin_cases j <;> simp [bH, gradW1]

set_option maxHeartbeats 4000000 in
/-- **The determinant of the generic bordered matrix.** -/
theorem bH_det (K A₁ a M B₅ g₁ g₂ g₅ : ℝ) :
    (bH K A₁ a M B₅ g₁ g₂ g₅).det =
      -a ^ 2 * (3 * A₁ * B₅ * g₂ ^ 2 + 3 * A₁ * K * g₅ ^ 2 + 3 * A₁ * M * g₂ ^ 2
        - 6 * A₁ * M * g₂ * g₅ + A₁ * a * g₅ ^ 2 + 3 * B₅ * K * g₁ ^ 2 - 6 * B₅ * K * g₁ * g₂
        + 3 * B₅ * K * g₂ ^ 2 + B₅ * a * g₁ ^ 2 + 3 * K * M * g₁ ^ 2 - 6 * K * M * g₁ * g₂
        + 3 * K * M * g₂ ^ 2 + K * a * g₅ ^ 2 - 3 * M ^ 2 * g₁ ^ 2 + 6 * M ^ 2 * g₁ * g₂
        - 3 * M ^ 2 * g₂ ^ 2 + M * a * g₁ ^ 2 - 2 * M * a * g₁ * g₅) := by
  rw [bH, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

/-- **The bordered Hessian at the conifold point:**
`det = −81r⁴(1 + r²)(1 + 3r² − 2r⁴)/(1 − 2r²)⁵`. -/
theorem bordered_det_crit {r : ℝ} (hr : 0 < r) (hr2 : 2 * r ^ 2 < 1) :
    (bH (mc r - muc r * t5c r) (-muc r * t1c r) (ac r) (-muc r * t5c r) (-muc r * t5c r)
        (t1c r - t5c r) (-t5c r) (t5c r - t5c r)).det =
      -81 * r ^ 4 * (1 + r ^ 2) * (1 + 3 * r ^ 2 - 2 * r ^ 4) / (1 - 2 * r ^ 2) ^ 5 := by
  have h1 : (1 - 2 * r ^ 2) ≠ 0 := by linarith
  have h5 : (1 + r ^ 2) ≠ 0 := by positivity
  have h1' : 1 - r ^ 2 * 2 ≠ 0 := by linarith
  have h0 : r ≠ 0 := hr.ne'
  rw [bH_det]
  unfold muc mc t5c t1c ac
  field_simp
  ring

/-- **The determinant is negative** on `0 < r < 2^{−1/2}`: with one constraint the bordered
determinant is `−|∇W₁|²` times the determinant of the Hessian on `ker dW₁`, which is therefore
nonzero. -/
theorem bordered_det_crit_neg {r : ℝ} (hr : 0 < r) (hr2 : 2 * r ^ 2 < 1) :
    -81 * r ^ 4 * (1 + r ^ 2) * (1 + 3 * r ^ 2 - 2 * r ^ 4) / (1 - 2 * r ^ 2) ^ 5 < 0 := by
  have hd : 0 < (1 - 2 * r ^ 2) ^ 5 := by apply pow_pos; linarith
  have hq : 0 < 1 + 3 * r ^ 2 - 2 * r ^ 4 := by nlinarith [sq_nonneg r]
  have hn : 0 < 81 * r ^ 4 * (1 + r ^ 2) * (1 + 3 * r ^ 2 - 2 * r ^ 4) := by positivity
  rw [div_neg_iff]; right; constructor <;> linarith

end K3Atoms.BlowupLine.Conifold
