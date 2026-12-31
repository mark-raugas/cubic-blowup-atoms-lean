/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.KrzSelection

/-!
# The point blow-up of a cubic threefold: K-theory on ambient classes

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold `Y`: the exact Euler-characteristic
statements of Lemmas `lem:tf-toric` and `lem:blp-objects`, Proposition `prop:blp-natural`, Lemma
`lem:blp-zero` and step (d) of `prop:blp-H2`; the threefold companion of
`CubicBlowupAtoms.BlowupPointKTheory`.

All Euler pairings are computed by Hirzebruch–Riemann–Roch on ambient classes, in the
cohomology ring of the toric ambient `B = Bl_p ℙ⁴ ⊃ Ỹ`:
`R = H^•(B; ℚ) = ℚ[x, E]/(x⁴, (x + E)E)`, `x = H − E`, `∫_B x³E = 1`, `Ỹ ∈ |L|`, `L = 3x + 2E`.
For classes `α, β` restricted from `B`,
`χ_Ỹ(α, β) = ∫_B α^∨ β td(B) (1 − e^{−L})`, with the toric Todd class
`td(B) = (x/(1 − e^{−x}))⁴ · H/(1 − e^{−H}) · E/(1 − e^{−E})` (toric divisors `D₁, …, D₄ ∼ x`,
`D₀ ∼ H`, `D_E = E`).

## Main definitions

* `BTR`: the ring `R` (elements `p(x) + q(x)E`, `deg p, deg q ≤ 3`), with its `CommRing`
  structure; `BTR.xx`, `BTR.EE`, `BTR.HH`, `BTR.LL`, `BTR.cst`; `intB = ∫_B`, `intYt = ∫_Ỹ`;
* `ser`, `chLB a b = e^{aH + bE} = ch O(aH + bE)`, `tdB`, `tdL = td(B)(1 − e^{−L})`, `dual`;
* `chiB`: the HRR Euler pairing of `Ỹ` on ambient classes;
* `jO m = ch j_*O_E(m)`, `pO k = ch π^*O_Y(k)`, `pb`: `π^*` of a class of `Y`;
* `kap1 = κ₁ = 10[O] − 5[O(1)] + [O(2)]`, `kap2 = κ₂ = 41[O] − 15[O(1)] + [O(3)]` (pulled back;
  the paper's `λ^Y_1`, `λ^Y_2`),
  `PsiM`: the matrix of `Ψ = L_O ∘ (− ⊗ O(1))` in the basis `κ₁, κ₂`;
* `bas`, `gram`; `seqA`, `seqB`: the decompositions `D̃^A`, `D̃^B` of `lem:blp-objects`(4);
* `cD3 d`: the `d₂ = 0` coefficients of the `I`-function.

## Main results

* Ring and toric model (`lem:tf-toric`): `xx_pow_four`, `EE_sq`, `HH_mul_EE`, `intB_x3E`,
  `intB_H4`, `intB_E4`, `intYt_x3` (`∫_Ỹ x³ = 2`), `intB_mori`, `L_ample`, `c1B_sub_L`
  (`c₁(B) − L = 2x`), `c1_even` (`c₁(Ỹ)·β ∈ 2ℤ`);
* `chLB_eq`, `chLB_mul`, `dual_chLB`, `tdB_eq`, `tdL_eq`;
* `chiB_chLB` (the master formula `χ(O(aH + bE), O(a'H + b'E)) = P(a' − a) + C(b' − b, 3)`,
  `P(n) = χ_Y(O(n))`, `C(b, 3) = b(b − 1)(b − 2)/6`);
* `chi_kx`, `chi_kx_binom` (`χ(O(kx)) = (k + 1)(k² + 2k + 3)/3 = χ(ℙ³, O(k)) + χ(ℙ³, O(k − 2))`),
  `chi_kH_table` (`χ(π^*O(k)) = −1, 0, 1, 5, 15, 34` for `k = −2, …, 3`), `chi_jO_jO`,
  `chi_pO_jO`, `chi_jO_pO`;
* `gram_eq`, `gram_det` (`det = 81` on `π^*O(−1), π^*O, π^*O(1), π^*O(2), j_*O_E(−1), j_*O_E`);
* `kap_orth` (the Kuznetsov classes are orthogonal to `O, O(1), j_*O_E` from the left and to
  `j_*O_E(−1), π^*O(−1)` from the right), `kap_gram` (`[[−9, −36], [−45, −189]]`, det `81`);
* `pO_four` (`[O(4)] = 4[O(3)] − 6[O(2)] + 4[O(1)] − [O]` up to the point class, which `χ`
  ignores), `Psi_kap1`, `Psi_kap2` (`Ψκ₁ = −5κ₁ + κ₂`, `Ψκ₂ = −21κ₁ + 4κ₂`), `PsiM_det`,
  `PsiM_trace`, `PsiM_cube` (`Ψ³ = 1`);
* `gramA_eq`, `gramB_eq`, `gramA_det`, `gramB_det` (the Gram matrices of `D̃^A`, `D̃^B`, upper
  block triangular with unit diagonal on the exceptional part, det `81`);
* `chLB_E_sub_H` (`[O(E − H)] = [π^*O(−1)] + [j_*O_E(−1)]`), `chLB_neg_E`
  (`[O(−E)] = [O] − [j_*O_E]`), `twist_pb` (`[π^*G ⊗ O(H − E)] = [π^*(G(1))] − rk(G)[j_*O_E]`),
  `kap_rank` (`rk κ₁ = 6`, `rk κ₂ = 27`), `mutation_chis`, `xi1_step`, `eta0_step` (the
  orthogonality steps of `prop:blp-natural`);
* `annL_iff` (`Ann(L) = ⟨x³ − 2x²E, x³E⟩`, dimension `2`), `cD3_one`, `lam0_ker_iff` (the
  functionals `γ ↦ ∫_B L x^i c_{d,0} γ`, `i ≤ 3`, `d ≤ 6`, have common kernel `Ann(L)`, so rank
  `6`).

## Implementation notes

`BTR` stores `p₀, …, p₃, q₀, …, q₃`; the multiplication uses `E² = −xE` and `x⁴ = 0`. The
pairing `chiB` ignores the top (degree-4) part of either argument (`chiB_top_left`,
`chiB_top_right`), as `∫_Ỹ` does. Classes of objects enter through their defining sequences;
that these are the classes of the objects, and the semiorthogonality of the categories, are not
formalized: the Euler matrices are the numerical shadow of `lem:blp-objects`.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`; Remark `rem:natural-sod-threefold`;
  Lemma `lem:zero-sector`
-/

@[expose] public section

namespace K3Atoms.BlowupThreefold

open Finset

/-- An element `p(x) + q(x)E` of `H^•(Bl_p ℙ⁴; ℚ) = ℚ[x, E]/(x⁴, (x + E)E)`, `x = H − E`:
`p = p₀ + p₁x + p₂x² + p₃x³`, `q = q₀ + q₁x + q₂x² + q₃x³` (`xᵃE` has degree `a + 1`). -/
@[ext] structure BTR where
  p0 : ℚ
  p1 : ℚ
  p2 : ℚ
  p3 : ℚ
  q0 : ℚ
  q1 : ℚ
  q2 : ℚ
  q3 : ℚ

namespace BTR

instance : Zero BTR := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One BTR := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add BTR :=
  ⟨fun a b ↦ ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2, a.p3 + b.p3,
      a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩⟩
instance : Neg BTR := ⟨fun a ↦ ⟨-a.p0, -a.p1, -a.p2, -a.p3, -a.q0, -a.q1, -a.q2, -a.q3⟩⟩
instance : Sub BTR :=
  ⟨fun a b ↦ ⟨a.p0 - b.p0, a.p1 - b.p1, a.p2 - b.p2, a.p3 - b.p3,
      a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3⟩⟩
instance : NatCast BTR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast BTR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `(p + qE)(p' + q'E) = pp' + (pq' + qp' − x qq')E`, truncated at `x⁴`. -/
instance : Mul BTR := ⟨fun a b ↦
  { p0 := a.p0 * b.p0,
    p1 := a.p0 * b.p1 + a.p1 * b.p0,
    p2 := a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0,
    p3 := a.p0 * b.p3 + a.p1 * b.p2 + a.p2 * b.p1 + a.p3 * b.p0,
    q0 := a.p0 * b.q0 + a.q0 * b.p0,
    q1 := a.p0 * b.q1 + a.q0 * b.p1 + a.p1 * b.q0 + a.q1 * b.p0 -
      (a.q0 * b.q0),
    q2 := a.p0 * b.q2 + a.q0 * b.p2 + a.p1 * b.q1 + a.q1 * b.p1 + a.p2 * b.q0 + a.q2 * b.p0 -
      (a.q0 * b.q1 + a.q1 * b.q0),
    q3 := a.p0 * b.q3 + a.q0 * b.p3 + a.p1 * b.q2 + a.q1 * b.p2 + a.p2 * b.q1 + a.q2 * b.p1
      + a.p3 * b.q0 + a.q3 * b.p0 -
      (a.q0 * b.q2 + a.q1 * b.q1 + a.q2 * b.q0) }⟩

section Proj
variable (a b : BTR) (n : ℕ) (k : ℤ)

@[simp] theorem zero_p0 : (0 : BTR).p0 = 0 := rfl
@[simp] theorem one_p0 : (1 : BTR).p0 = 1 := rfl
@[simp] theorem add_p0 : (a + b).p0 = a.p0 + b.p0 := rfl
@[simp] theorem neg_p0 : (-a).p0 = -a.p0 := rfl
@[simp] theorem sub_p0 : (a - b).p0 = a.p0 - b.p0 := rfl
@[simp] theorem natCast_p0 : ((n : ℕ) : BTR).p0 = n := rfl
@[simp] theorem intCast_p0 : ((k : ℤ) : BTR).p0 = k := rfl
@[simp] theorem zero_p1 : (0 : BTR).p1 = 0 := rfl
@[simp] theorem one_p1 : (1 : BTR).p1 = 0 := rfl
@[simp] theorem add_p1 : (a + b).p1 = a.p1 + b.p1 := rfl
@[simp] theorem neg_p1 : (-a).p1 = -a.p1 := rfl
@[simp] theorem sub_p1 : (a - b).p1 = a.p1 - b.p1 := rfl
@[simp] theorem natCast_p1 : ((n : ℕ) : BTR).p1 = 0 := rfl
@[simp] theorem intCast_p1 : ((k : ℤ) : BTR).p1 = 0 := rfl
@[simp] theorem zero_p2 : (0 : BTR).p2 = 0 := rfl
@[simp] theorem one_p2 : (1 : BTR).p2 = 0 := rfl
@[simp] theorem add_p2 : (a + b).p2 = a.p2 + b.p2 := rfl
@[simp] theorem neg_p2 : (-a).p2 = -a.p2 := rfl
@[simp] theorem sub_p2 : (a - b).p2 = a.p2 - b.p2 := rfl
@[simp] theorem natCast_p2 : ((n : ℕ) : BTR).p2 = 0 := rfl
@[simp] theorem intCast_p2 : ((k : ℤ) : BTR).p2 = 0 := rfl
@[simp] theorem zero_p3 : (0 : BTR).p3 = 0 := rfl
@[simp] theorem one_p3 : (1 : BTR).p3 = 0 := rfl
@[simp] theorem add_p3 : (a + b).p3 = a.p3 + b.p3 := rfl
@[simp] theorem neg_p3 : (-a).p3 = -a.p3 := rfl
@[simp] theorem sub_p3 : (a - b).p3 = a.p3 - b.p3 := rfl
@[simp] theorem natCast_p3 : ((n : ℕ) : BTR).p3 = 0 := rfl
@[simp] theorem intCast_p3 : ((k : ℤ) : BTR).p3 = 0 := rfl
@[simp] theorem zero_q0 : (0 : BTR).q0 = 0 := rfl
@[simp] theorem one_q0 : (1 : BTR).q0 = 0 := rfl
@[simp] theorem add_q0 : (a + b).q0 = a.q0 + b.q0 := rfl
@[simp] theorem neg_q0 : (-a).q0 = -a.q0 := rfl
@[simp] theorem sub_q0 : (a - b).q0 = a.q0 - b.q0 := rfl
@[simp] theorem natCast_q0 : ((n : ℕ) : BTR).q0 = 0 := rfl
@[simp] theorem intCast_q0 : ((k : ℤ) : BTR).q0 = 0 := rfl
@[simp] theorem zero_q1 : (0 : BTR).q1 = 0 := rfl
@[simp] theorem one_q1 : (1 : BTR).q1 = 0 := rfl
@[simp] theorem add_q1 : (a + b).q1 = a.q1 + b.q1 := rfl
@[simp] theorem neg_q1 : (-a).q1 = -a.q1 := rfl
@[simp] theorem sub_q1 : (a - b).q1 = a.q1 - b.q1 := rfl
@[simp] theorem natCast_q1 : ((n : ℕ) : BTR).q1 = 0 := rfl
@[simp] theorem intCast_q1 : ((k : ℤ) : BTR).q1 = 0 := rfl
@[simp] theorem zero_q2 : (0 : BTR).q2 = 0 := rfl
@[simp] theorem one_q2 : (1 : BTR).q2 = 0 := rfl
@[simp] theorem add_q2 : (a + b).q2 = a.q2 + b.q2 := rfl
@[simp] theorem neg_q2 : (-a).q2 = -a.q2 := rfl
@[simp] theorem sub_q2 : (a - b).q2 = a.q2 - b.q2 := rfl
@[simp] theorem natCast_q2 : ((n : ℕ) : BTR).q2 = 0 := rfl
@[simp] theorem intCast_q2 : ((k : ℤ) : BTR).q2 = 0 := rfl
@[simp] theorem zero_q3 : (0 : BTR).q3 = 0 := rfl
@[simp] theorem one_q3 : (1 : BTR).q3 = 0 := rfl
@[simp] theorem add_q3 : (a + b).q3 = a.q3 + b.q3 := rfl
@[simp] theorem neg_q3 : (-a).q3 = -a.q3 := rfl
@[simp] theorem sub_q3 : (a - b).q3 = a.q3 - b.q3 := rfl
@[simp] theorem natCast_q3 : ((n : ℕ) : BTR).q3 = 0 := rfl
@[simp] theorem intCast_q3 : ((k : ℤ) : BTR).q3 = 0 := rfl
@[simp] theorem mul_p0 : (a * b).p0 =
    a.p0 * b.p0 := rfl
@[simp] theorem mul_p1 : (a * b).p1 =
    a.p0 * b.p1 + a.p1 * b.p0 := rfl
@[simp] theorem mul_p2 : (a * b).p2 =
    a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0 := rfl
@[simp] theorem mul_p3 : (a * b).p3 =
    a.p0 * b.p3 + a.p1 * b.p2 + a.p2 * b.p1 + a.p3 * b.p0 := rfl
@[simp] theorem mul_q0 : (a * b).q0 =
    a.p0 * b.q0 + a.q0 * b.p0 := rfl
@[simp] theorem mul_q1 : (a * b).q1 =
    a.p0 * b.q1 + a.q0 * b.p1 + a.p1 * b.q0 + a.q1 * b.p0 -
      (a.q0 * b.q0) := rfl
@[simp] theorem mul_q2 : (a * b).q2 =
    a.p0 * b.q2 + a.q0 * b.p2 + a.p1 * b.q1 + a.q1 * b.p1 + a.p2 * b.q0 + a.q2 * b.p0 -
      (a.q0 * b.q1 + a.q1 * b.q0) := rfl
@[simp] theorem mul_q3 : (a * b).q3 =
    a.p0 * b.q3 + a.q0 * b.p3 + a.p1 * b.q2 + a.q1 * b.p2 + a.p2 * b.q1 + a.q2 * b.p1
      + a.p3 * b.q0 + a.q3 * b.p0 -
      (a.q0 * b.q2 + a.q1 * b.q1 + a.q2 * b.q0) := rfl

end Proj

instance : CommRing BTR where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  npow := npowRec
  sub_eq_add_neg _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

/-- The constant `c`. -/
def cst (c : ℚ) : BTR := ⟨c, 0, 0, 0, 0, 0, 0, 0⟩
/-- `x = H − E`, the pull-back of the hyperplane class of `ℙ³` under the projection from `p`. -/
def xx : BTR := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
/-- The exceptional divisor `E`. -/
def EE : BTR := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
/-- The hyperplane class `H = x + E`. -/
def HH : BTR := xx + EE
/-- `L = 3H − E = 3x + 2E`, the class of `Ỹ ⊂ B`. -/
def LL : BTR := cst 3 * xx + cst 2 * EE

@[simp] theorem cst_p0 (c : ℚ) : (cst c).p0 = c := rfl
@[simp] theorem cst_p1 (c : ℚ) : (cst c).p1 = 0 := rfl
@[simp] theorem cst_p2 (c : ℚ) : (cst c).p2 = 0 := rfl
@[simp] theorem cst_p3 (c : ℚ) : (cst c).p3 = 0 := rfl
@[simp] theorem cst_q0 (c : ℚ) : (cst c).q0 = 0 := rfl
@[simp] theorem cst_q1 (c : ℚ) : (cst c).q1 = 0 := rfl
@[simp] theorem cst_q2 (c : ℚ) : (cst c).q2 = 0 := rfl
@[simp] theorem cst_q3 (c : ℚ) : (cst c).q3 = 0 := rfl
theorem cst_mul (c : ℚ) (a : BTR) :
    cst c * a = ⟨c * a.p0, c * a.p1, c * a.p2, c * a.p3, c * a.q0, c * a.q1, c * a.q2, c * a.q3⟩ := by
  ext <;> simp [cst]

end BTR

open BTR

/-- `∫_B`: the coefficient of the point class `x³E`. -/
def intB (a : BTR) : ℚ := a.q3

/-- `∫_Ỹ a = ∫_B L · a`. -/
def intYt (a : BTR) : ℚ := intB (LL * a)

/-! ### The ring and the toric model (`lem:tf-toric`) -/

/-- **`x⁴ = 0`, `E² = −xE`, `HE = 0` in `H^•(B)`.** -/
theorem xx_pow_four : xx ^ 4 = 0 := by ext <;> simp [pow_succ, xx]

theorem EE_sq : EE ^ 2 = -(xx * EE) := by ext <;> simp [pow_succ, xx, EE]

theorem HH_mul_EE : HH * EE = 0 := by ext <;> simp [HH, xx, EE]

/-- **`∫_B x³E = 1`, `∫_B H⁴ = 1`, `∫_B E⁴ = −1`, `∫_Ỹ x³ = 2`** (`x` is the pull-back of
`O_{ℙ³}(1)` under the degree-2 projection `f : Ỹ → ℙ³` from `p`). -/
theorem intB_x3E : intB (xx ^ 3 * EE) = 1 := by simp [intB, pow_succ, xx, EE]

theorem intB_H4 : intB (HH ^ 4) = 1 := by simp [intB, pow_succ, HH, xx, EE]

theorem intB_E4 : intB (EE ^ 4) = -1 := by simp [intB, pow_succ, EE]

theorem intYt_x3 : intYt (xx ^ 3) = 2 := by simp [intYt, intB, pow_succ, LL, xx, EE]

/-- The line class `e = x²E` of `E_B ≅ ℙ³` and the strict transform `ℓ' = x³` of a line
through `p`. -/
def curveE : BTR := xx ^ 2 * EE
def curveL : BTR := xx ^ 3

/-- **Mori-cone numbers:** `x·e = 1`, `x·ℓ' = 0`, `H·e = 0`, `H·ℓ' = 1`, `E·e = −1`,
`E·ℓ' = 1`. -/
theorem intB_mori :
    intB (xx * curveE) = 1 ∧ intB (xx * curveL) = 0 ∧ intB (HH * curveE) = 0 ∧
      intB (HH * curveL) = 1 ∧ intB (EE * curveE) = -1 ∧ intB (EE * curveL) = 1 := by
  simp [intB, curveE, curveL, pow_succ, HH, xx, EE]

/-- **`L` is ample on `B`:** `L·e = 1`, `L·ℓ' = 2`. -/
theorem L_ample : intB (LL * curveE) = 1 ∧ intB (LL * curveL) = 2 := by
  norm_num [intB, curveE, curveL, pow_succ, LL, xx, EE]

/-- **`c₁(B) − L = 2x` is nef:** `c₁(B) = 5H − 3E`, and `2x·e = 2`, `2x·ℓ' = 0`; by adjunction
`c₁(Ỹ) = 2x|_Ỹ`, with `c₁(Ỹ)·ℓ' = 0` (weak Fano, not Fano). -/
theorem c1B_sub_L : cst 5 * HH - cst 3 * EE - LL = cst 2 * xx ∧
    intB (cst 2 * xx * curveE) = 2 ∧ intB (cst 2 * xx * curveL) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [HH, LL, xx, EE] <;> norm_num
  · simp [intB, curveE, pow_succ, xx, EE]
  · simp [intB, curveL, pow_succ, xx]

/-- **`c₁(Ỹ)·β ∈ 2ℤ`** for `β = d₁e + d₂ℓ'` (the input of the `ℤ/2` symmetry `lem:blp-z3`). -/
theorem c1_even (d₁ d₂ : ℤ) :
    intB (cst 2 * xx * (cst d₁ * curveE + cst d₂ * curveL)) = 2 * d₁ := by
  simp [intB, curveE, curveL, pow_succ, xx, EE]

/-! ### Exponentials and Todd classes -/

/-- `f(D) = Σ_{k ≤ 4} f_k D^k` (enough: `D⁵ = 0` if `D` has no constant term). -/
def ser (f : ℕ → ℚ) (D : BTR) : BTR := ∑ k ∈ range 5, cst (f k) * D ^ k

/-- The coefficients `1/k!` of `e^t`. -/
def expS (k : ℕ) : ℚ := 1 / (k.factorial : ℚ)

/-- `ch O(aH + bE) = e^{aH + bE}`. -/
def chLB (a b : ℚ) : BTR := ser expS (cst a * HH + cst b * EE)

/-- **`e^{aH + bE}` in coordinates.** -/
theorem chLB_eq (a b : ℚ) : chLB a b = ⟨1, a, a ^ 2 / 2, a ^ 3 / 6,
    a + b, (a ^ 2 - b ^ 2) / 2, (a ^ 3 + b ^ 3) / 6, (a ^ 4 - b ^ 4) / 24⟩ := by
  ext <;> simp [chLB, ser, sum_range_succ, pow_succ, HH, xx, EE, expS, Nat.factorial] <;> ring

/-- **`e^D e^{D'} = e^{D + D'}`.** -/
theorem chLB_mul (a b a' b' : ℚ) : chLB a b * chLB a' b' = chLB (a + a') (b + b') := by
  simp only [chLB_eq]; ext <;> simp <;> ring

theorem chLB_zero : chLB 0 0 = 1 := by rw [chLB_eq]; ext <;> simp

/-- The toric Todd class `td(B) = (x/(1 − e^{−x}))⁴ · H/(1 − e^{−H}) · E/(1 − e^{−E})`. -/
def tdB : BTR :=
  ser KrzSelection.toddSeries xx ^ 4 * ser KrzSelection.toddSeries HH *
    ser KrzSelection.toddSeries EE

/-- `td(B) (1 − e^{−L})`: the integrand of HRR on `Ỹ`, pushed to `B`. -/
def tdL : BTR := tdB * (1 - ser expS (-LL))

/-- **The Todd class of `B`.** -/
theorem tdB_eq : tdB = ⟨1, 5 / 2, 35 / 12, 25 / 12, 1, 2, 11 / 6, 1⟩ := by
  ext <;> simp [tdB, ser, sum_range_succ, pow_succ, HH, xx, EE, KrzSelection.toddSeries] <;>
    norm_num

theorem tdL_eq : tdL = ⟨0, 3, 3, 2, 2, 2, 5 / 3, 1⟩ := by
  rw [tdL, tdB_eq]
  ext <;> simp [ser, sum_range_succ, pow_succ, LL, xx, EE, expS, Nat.factorial] <;> norm_num

/-- `ch(F^∨)`: `(−1)^{deg}` on each graded piece. -/
def dual (a : BTR) : BTR := ⟨a.p0, -a.p1, a.p2, -a.p3, -a.q0, a.q1, -a.q2, a.q3⟩

theorem dual_chLB (a b : ℚ) : dual (chLB a b) = chLB (-a) (-b) := by
  simp only [chLB_eq, dual]; ext <;> simp <;> ring

/-- HRR on `Ỹ`: `χ(α, β) = ∫_Ỹ α^∨ β td(Ỹ) = ∫_B α^∨ β td(B)(1 − e^{−L})`. -/
def chiB (a b : BTR) : ℚ := intB (dual a * b * tdL)

/-! ### Bilinearity -/

@[simp] theorem dual_add (a b : BTR) : dual (a + b) = dual a + dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_sub (a b : BTR) : dual (a - b) = dual a - dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_cst_mul (c : ℚ) (a : BTR) : dual (cst c * a) = cst c * dual a := by
  ext <;> simp [dual]

@[simp] theorem chiB_add_left (a b y : BTR) : chiB (a + b) y = chiB a y + chiB b y := by
  simp only [chiB, dual_add, add_mul, intB, add_q3]
@[simp] theorem chiB_add_right (a b y : BTR) : chiB y (a + b) = chiB y a + chiB y b := by
  simp only [chiB, mul_add, add_mul, intB, add_q3]
@[simp] theorem chiB_sub_left (a b y : BTR) : chiB (a - b) y = chiB a y - chiB b y := by
  simp only [chiB, dual_sub, sub_mul, intB, sub_q3]
@[simp] theorem chiB_sub_right (a b y : BTR) : chiB y (a - b) = chiB y a - chiB y b := by
  simp only [chiB, mul_sub, sub_mul, intB, sub_q3]
@[simp] theorem chiB_cst_mul_left (c : ℚ) (a y : BTR) : chiB (cst c * a) y = c * chiB a y := by
  simp only [chiB, dual_cst_mul, intB]
  rw [show cst c * dual a * y * tdL = cst c * (dual a * y * tdL) by ring, cst_mul]
@[simp] theorem chiB_cst_mul_right (c : ℚ) (a y : BTR) : chiB y (cst c * a) = c * chiB y a := by
  simp only [chiB, intB]
  rw [show dual y * (cst c * a) * tdL = cst c * (dual y * a * tdL) by ring, cst_mul]

/-- `χ` only sees the part of degree `≤ 3` of either argument, as `∫_Ỹ` does. -/
theorem chiB_top_left (c : ℚ) (y : BTR) : chiB (cst c * (xx ^ 3 * EE)) y = 0 := by
  simp [chiB, intB, tdL_eq, dual, pow_succ, xx, EE]
theorem chiB_top_right (c : ℚ) (y : BTR) : chiB y (cst c * (xx ^ 3 * EE)) = 0 := by
  simp [chiB, intB, tdL_eq, dual, pow_succ, xx, EE]

/-! ### The master formula -/

/-- `P(n) = χ_Y(O(n)) = C(n + 4, 4) − C(n + 1, 4)`, the Hilbert polynomial of the cubic
threefold. -/
def Pchi (n : ℚ) : ℚ := n ^ 3 / 2 + 3 * n ^ 2 / 2 + 2 * n + 1

/-- `C(b, 3) = b(b − 1)(b − 2)/6` as a polynomial. -/
def binom3 (b : ℚ) : ℚ := b * (b - 1) * (b - 2) / 6

/-- `χ_Ỹ(O(aH + bE)) = P(a) + C(b, 3)`. -/
def gchi (a b : ℚ) : ℚ := Pchi a + binom3 b

/-- **The master formula:** `χ_Ỹ(O(aH + bE), O(a'H + b'E)) = P(a' − a) + C(b' − b, 3)`, by HRR
on `B` (for `b' − b = −m ≤ 0` this is `χ_Y(O(a' − a)) − C(m + 2, 3)`, the correction by a point
of multiplicity `m`). -/
@[simp] theorem chiB_chLB (a b a' b' : ℚ) :
    chiB (chLB a b) (chLB a' b') = gchi (a' - a) (b' - b) := by
  simp only [chiB, intB, tdL_eq, chLB_eq, dual, gchi, Pchi, binom3]
  simp
  ring

/-- `P(n) = C(n + 4, 4) − C(n + 1, 4)`. -/
theorem Pchi_eq (n : ℚ) : Pchi n =
    (n + 4) * (n + 3) * (n + 2) * (n + 1) / 24 - (n + 1) * n * (n - 1) * (n - 2) / 24 := by
  simp only [Pchi]; ring

/-! ### Classes on `Ỹ` and the Euler table (`prop:blp-natural`, `lem:blp-objects`) -/

/-- `ch j_*O_E(m)`, from `0 → O(−(m + 1)E) → O(−mE) → j_*O_E(m) → 0` (`O(−E)|_E = O_E(1)`). -/
def jO (m : ℚ) : BTR := chLB 0 (-m) - chLB 0 (-m - 1)

/-- `ch π^*O_Y(k) = e^{kH}`. -/
def pO (k : ℚ) : BTR := chLB k 0

/-- `π^*(c₀ + c₁h + c₂h² + c₃h³) = c₀ + c₁H + c₂H² + c₃H³`. -/
def pb (c₀ c₁ c₂ c₃ : ℚ) : BTR := ⟨c₀, c₁, c₂, c₃, c₁, c₂, c₃, 0⟩

theorem pb_eq (c₀ c₁ c₂ c₃ : ℚ) :
    pb c₀ c₁ c₂ c₃ = cst c₀ + cst c₁ * HH + cst c₂ * HH ^ 2 + cst c₃ * HH ^ 3 := by
  ext <;> simp [pb, pow_succ, HH, xx, EE]

/-- **`χ(O, O) = 1`.** -/
theorem chi_O_O : chiB 1 1 = 1 := by
  rw [← chLB_zero, chiB_chLB]; norm_num [gchi, Pchi, binom3]

/-- **`χ(O(k(H − E))) = (k + 1)(k² + 2k + 3)/3`**, and this is
`C(k + 3, 3) + C(k + 1, 3) = χ(ℙ³, O(k)) + χ(ℙ³, O(k − 2))` (`f : Ỹ → ℙ³` is a double cover
branched along a quartic). -/
theorem chi_kx (k : ℚ) : chiB 1 (chLB k (-k)) = (k + 1) * (k ^ 2 + 2 * k + 3) / 3 := by
  rw [← chLB_zero, chiB_chLB]; simp only [gchi, Pchi, binom3]; ring

theorem chi_kx_binom (k : ℚ) : (k + 1) * (k ^ 2 + 2 * k + 3) / 3 =
    (k + 3) * (k + 2) * (k + 1) / 6 + (k + 1) * k * (k - 1) / 6 := by
  ring

/-- **`χ(π^*O_Y(k)) = −1, 0, 1, 5, 15, 34`** for `k = −2, …, 3` (as for the cubic threefold). -/
theorem chi_kH_table : (List.map (fun k : ℚ ↦ chiB 1 (pO k)) [-2, -1, 0, 1, 2, 3]) =
    [-1, 0, 1, 5, 15, 34] := by
  simp only [List.map, pO, ← chLB_zero, chiB_chLB]; norm_num [gchi, Pchi, binom3]

/-- **`χ(j_*O_E(a), j_*O_E(b)) = 1 + b − a`** (`= 1` for `a = b`, `2` for `b = a + 1`, `0` for
`b = a − 1`). -/
theorem chi_jO_jO (a b : ℚ) : chiB (jO a) (jO b) = 1 + b - a := by
  simp only [jO, chiB_sub_left, chiB_sub_right, chiB_chLB, gchi, Pchi, binom3]; ring

/-- **`χ(π^*O(k), j_*O_E(m)) = (m + 1)(m + 2)/2`, `χ(j_*O_E(m), π^*O(k)) = −m(m − 1)/2`**
(the second is `chi_jO_pO`). -/
theorem chi_pO_jO (k m : ℚ) : chiB (pO k) (jO m) = (m + 1) * (m + 2) / 2 := by
  simp only [pO, jO, chiB_sub_right, chiB_chLB, gchi, Pchi, binom3]; ring

theorem chi_jO_pO (m k : ℚ) : chiB (jO m) (pO k) = -(m * (m - 1) / 2) := by
  simp only [pO, jO, chiB_sub_left, chiB_chLB, gchi, Pchi, binom3]; ring

/-- The basis `π^*O(−1), π^*O, π^*O(1), π^*O(2), j_*O_E(−1), j_*O_E` of the ambient classes. -/
def bas : Fin 6 → BTR := ![pO (-1), pO 0, pO 1, pO 2, jO (-1), jO 0]

/-- The Euler matrix `χ(bᵢ, bⱼ)`. -/
def gram : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j ↦ chiB (bas i) (bas j)

/-- **The Euler matrix on the basis.** -/
theorem gram_eq : gram = !![1, 5, 15, 34, 0, 1; 0, 1, 5, 15, 0, 1; -1, 0, 1, 5, 0, 1;
    -5, -1, 0, 1, 0, 1; -1, -1, -1, -1, 1, 2; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, bas, jO, pO, gchi, Pchi, binom3] <;> norm_num

/-- The factors of `gram = gramL * gramU` (Gaussian elimination without pivoting). -/
def gramL : Matrix (Fin 6) (Fin 6) ℚ := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; -1, 5, 1, 0, 0, 0;
  -5, 24, 5, 1, 0, 0; -1, 4, 2 / 3, 1 / 3, 1, 0; 0, 0, 0, 0, 0, 1]
def gramU : Matrix (Fin 6) (Fin 6) ℚ := !![1, 5, 15, 34, 0, 1; 0, 1, 5, 15, 0, 1;
  0, 0, -9, -36, 0, -3; 0, 0, 0, -9, 0, -3; 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 0, 1]

theorem gram_LU : gram = gramL * gramU := by
  rw [gram_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gramL, gramU, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> norm_num

theorem gramL_tri : gramL.IsLowerTriangular := by
  intro i j h
  rw [OrderDual.toDual_lt_toDual] at h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | simp [gramL]

theorem gramU_tri : gramU.IsUpperTriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | simp [gramU]

/-- **`det χ = 81`** on the basis `π^*O(−1), π^*O, π^*O(1), π^*O(2), j_*O_E(−1), j_*O_E`, so it
spans `K_num(Ỹ)_amb ⊗ ℚ`. -/
theorem gram_det : gram.det = 81 := by
  rw [gram_LU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ gramL_tri,
    Matrix.det_of_isUpperTriangular gramU_tri]
  simp [Fin.prod_univ_succ, gramL, gramU]; norm_num

/-! ### The Kuznetsov classes and `Ψ` (`lem:blp-zero`) -/

/-- `κ₁ = 10[O] − 5[O(1)] + [O(2)]`, pulled back. -/
def kap1 : BTR := cst 10 * pO 0 - cst 5 * pO 1 + pO 2
/-- `κ₂ = 41[O] − 15[O(1)] + [O(3)]`, pulled back. -/
def kap2 : BTR := cst 41 * pO 0 - cst 15 * pO 1 + pO 3

/-- **`κ₁, κ₂` lie in `π^*Ku(Y)` numerically:** `χ(O, κ) = χ(O(1), κ) = χ(j_*O_E, κ) = 0` and
`χ(κ, j_*O_E(−1)) = χ(κ, π^*O(−1)) = 0`. -/
theorem kap_orth : ∀ κ ∈ [kap1, kap2],
    chiB (pO 0) κ = 0 ∧ chiB (pO 1) κ = 0 ∧ chiB (jO 0) κ = 0 ∧ chiB κ (jO (-1)) = 0 ∧
      chiB κ (pO (-1)) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro κ (rfl | rfl) <;>
    norm_num [kap1, kap2, jO, pO, chiB_chLB, gchi, Pchi, binom3]

/-- **The Euler form on `(κ₁, κ₂)` is `[[−9, −36], [−45, −189]]`, of determinant `81`.** -/
theorem kap_gram : chiB kap1 kap1 = -9 ∧ chiB kap1 kap2 = -36 ∧ chiB kap2 kap1 = -45 ∧
    chiB kap2 kap2 = -189 ∧ (-9 : ℚ) * -189 - -36 * -45 = 81 := by
  norm_num [kap1, kap2, pO, chiB_chLB, gchi, Pchi, binom3]

/-- **`[O(4)] = 4[O(3)] − 6[O(2)] + 4[O(1)] − [O]` up to the point class `H⁴ = x³E` of `B`**
(`(e^H − 1)⁴ = H⁴`), which `χ` ignores (`chiB_top_left`, `chiB_top_right`). -/
theorem pO_four : pO 4 = cst 4 * pO 3 - cst 6 * pO 2 + cst 4 * pO 1 - pO 0 + cst 1 * (xx ^ 3 * EE) := by
  simp only [pO, chLB_eq]; ext <;> simp [cst, pow_succ, xx, EE] <;> norm_num

/-- **`Ψκ₁ = −5κ₁ + κ₂`, `Ψκ₂ = −21κ₁ + 4κ₂`** for `Ψ = L_O ∘ (− ⊗ O(1))`, `[ΨG] = [G(1)] −
χ(O, G(1))[O]`: `χ(O, κ₁(1)) = 9`, `χ(O, κ₂(1)) = 45` (`κ₂(1)` up to the point class). -/
theorem Psi_kap1 : chiB (pO 0) (pO 1 * kap1) = 9 ∧
    pO 1 * kap1 - cst 9 * pO 0 = cst (-5) * kap1 + kap2 := by
  have e : pO 1 * kap1 = cst 10 * pO 1 - cst 5 * pO 2 + pO 3 := by
    simp only [kap1, pO, chLB_eq]; ext <;> simp [cst] <;> ring
  constructor
  · rw [e]; norm_num [pO, chiB_chLB, gchi, Pchi, binom3]
  · simp only [kap1, kap2, pO, chLB_eq]; ext <;> simp [cst] <;> norm_num

theorem Psi_kap2 : chiB (pO 0) (pO 1 * kap2) = 45 ∧
    pO 1 * kap2 - cst 45 * pO 0 = cst (-21) * kap1 + cst 4 * kap2 + cst 1 * (xx ^ 3 * EE) := by
  have e : pO 1 * kap2 = cst 41 * pO 1 - cst 15 * pO 2 + pO 4 := by
    simp only [kap2, pO, chLB_eq]; ext <;> simp [cst] <;> ring
  constructor
  · rw [e]; norm_num [pO, chiB_chLB, gchi, Pchi, binom3]
  · simp only [kap1, kap2, pO, chLB_eq]; ext <;> simp [cst, pow_succ, xx, EE] <;> norm_num

/-- The matrix of `Ψ` in the basis `κ₁, κ₂` (columns `Ψκ₁`, `Ψκ₂`). -/
def PsiM : Matrix (Fin 2) (Fin 2) ℤ := !![-5, -21; 1, 4]

/-- **`det Ψ = 1`, `tr Ψ = −1`, so `Ψ³ = 1`** (eigenvalues `ζ₃`, `ζ₃²`). -/
theorem PsiM_det : PsiM.det = 1 := by simp [PsiM, Matrix.det_fin_two]

theorem PsiM_trace : PsiM.trace = -1 := by simp [PsiM, Matrix.trace, Fin.sum_univ_two]

theorem PsiM_cube : PsiM ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PsiM, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The decompositions `D̃^A`, `D̃^B` (`lem:blp-objects`(4)) -/

/-- `D̃^A = ⟨j_*O_E(−1), π^*O(−1), π^*Ku(Y), O, j_*O_E⟩`, with `κ₁, κ₂` for `π^*Ku(Y)`. -/
def seqA : Fin 6 → BTR := ![jO (-1), pO (-1), kap1, kap2, pO 0, jO 0]
/-- `D̃^B = ⟨O(E − H), j_*O_E(−1), π^*Ku(Y), O(−E), O⟩`. -/
def seqB : Fin 6 → BTR := ![chLB (-1) 1, jO (-1), kap1, kap2, chLB 0 (-1), pO 0]

def gramA : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j ↦ chiB (seqA i) (seqA j)
def gramB : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j ↦ chiB (seqB i) (seqB j)

/-- **The Gram matrices of `D̃^A` and `D̃^B`** (`χ(Eᵢ, Eⱼ)`): upper block triangular, unit
diagonal on the four exceptional classes, the `κ` block in the middle. -/
theorem gramA_eq : gramA = !![1, -1, -6, -27, -1, 2; 0, 1, 9, 45, 5, 1; 0, 0, -9, -36, 9, 6;
    0, 0, -45, -189, 36, 27; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramA, seqA, kap1, kap2, jO, pO, chiB_chLB, gchi, Pchi, binom3]

theorem gramB_eq : gramB = !![1, 1, 3, 18, 1, 4; 0, 1, -6, -27, -3, -1; 0, 0, -9, -36, 3, 9;
    0, 0, -45, -189, 9, 36; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramB, seqB, kap1, kap2, jO, pO, chiB_chLB, gchi, Pchi, binom3]

/-- **Both Gram matrices have determinant `81`.** -/
theorem gramA_det : gramA.det = 81 := by
  rw [gramA_eq]
  simp [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  norm_num

theorem gramB_det : gramB.det = 81 := by
  rw [gramB_eq]
  simp [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  norm_num

/-! ### Mutations and the steps of `prop:blp-natural` -/

/-- **`[O(E − H)] = [π^*O(−1)] + [j_*O_E(−1)]`, `[O(−E)] = [O] − [j_*O_E]`** (exact in
`H^•(B)`): the mutations `L_{j_*O_E(−1)} π^*O(−1) ≅ O(E − H)` and
`L_O j_*O_E ≅ O(−E)[1]` of `lem:blp-objects`(2). -/
theorem chLB_E_sub_H : chLB (-1) 1 = pO (-1) + jO (-1) := by
  simp only [pO, jO, chLB_eq]; ext <;> simp <;> norm_num

theorem chLB_neg_E : chLB 0 (-1) = pO 0 - jO 0 := by
  simp only [pO, jO, chLB_eq]; ext <;> simp

/-- **The Euler characteristics of the mutations:** `χ(j_*O_E(−1), π^*O(−1)) = −1`,
`χ(O, j_*O_E) = 1`, `χ(j_*O_E, O) = 0`, `χ(π^*O(−1), j_*O_E(−1)) = 0`. -/
theorem mutation_chis : chiB (jO (-1)) (pO (-1)) = -1 ∧ chiB (pO 0) (jO 0) = 1 ∧
    chiB (jO 0) (pO 0) = 0 ∧ chiB (pO (-1)) (jO (-1)) = 0 := by
  simp only [chi_jO_pO, chi_pO_jO]; norm_num

/-- **The `ξ₁` step (regime `A`):** `χ(O(E − H), j_*O_E(−1)) = χ(j_*O_E(−1), j_*O_E(−1)) = 1`,
so the class in `⟨O(E − H), j_*O_E(−1)⟩` with `χ(−, j_*O_E(−1)) = 0` is a multiple of
`π^*O(−1)`. -/
theorem xi1_step (a c : ℚ) :
    chiB (chLB (-1) 1) (jO (-1)) = 1 ∧ chiB (jO (-1)) (jO (-1)) = 1 ∧
    (chiB (cst a * chLB (-1) 1 + cst c * jO (-1)) (jO (-1)) = 0 →
      cst a * chLB (-1) 1 + cst c * jO (-1) = cst a * pO (-1)) := by
  have h1 : chiB (chLB (-1) 1) (jO (-1)) = 1 := by
    simp only [jO, chiB_sub_right, chiB_chLB]; norm_num [gchi, Pchi, binom3]
  have h2 : chiB (jO (-1)) (jO (-1)) = 1 := by rw [chi_jO_jO]; norm_num
  refine ⟨h1, h2, fun h ↦ ?_⟩
  simp only [chiB_add_left, chiB_cst_mul_left, h1, h2] at h
  have hc : c = -a := by linarith
  subst hc
  rw [chLB_E_sub_H]; ext <;> simp <;> ring

/-- **The `η₀` step (regime `B`):** `χ(O, j_*O_E) = χ(O, O) = 1`, so the class in
`⟨j_*O_E, O⟩` with `χ(O, −) = 0` is a multiple of `[j_*O_E] − [O] = −[O(−E)]`. -/
theorem eta0_step (a c : ℚ) :
    chiB (pO 0) (jO 0) = 1 ∧ chiB (pO 0) (pO 0) = 1 ∧
    (chiB (pO 0) (cst a * jO 0 + cst c * pO 0) = 0 →
      cst a * jO 0 + cst c * pO 0 = cst (-a) * chLB 0 (-1)) := by
  have h1 : chiB (pO 0) (jO 0) = 1 := by rw [chi_pO_jO]; norm_num
  have h2 : chiB (pO 0) (pO 0) = 1 := by simp only [pO, chiB_chLB]; norm_num [gchi, Pchi, binom3]
  refine ⟨h1, h2, fun h ↦ ?_⟩
  simp only [chiB_add_right, chiB_cst_mul_right, h1, h2] at h
  have hc : c = -a := by linarith
  subst hc
  rw [chLB_neg_E]; ext <;> simp <;> ring

/-- **`[π^*G ⊗ O(H − E)] = [π^*(G(1))] − rk(G)[j_*O_E]`** for every class `G` of `Y` (exact in
`H^•(B)`; the class identity in the proof of `lem:blp-zero`). -/
theorem twist_pb (c₀ c₁ c₂ c₃ : ℚ) :
    chLB 1 (-1) * pb c₀ c₁ c₂ c₃ = pO 1 * pb c₀ c₁ c₂ c₃ - cst c₀ * jO 0 := by
  simp only [pO, jO, pb, chLB_eq]; ext <;> simp <;> ring

/-- **`rk κ₁ = 6`, `rk κ₂ = 27`**, and `κ₁, κ₂` are pull-backs (`pb`), so `twist_pb` applies. -/
theorem kap_rank : kap1.p0 = 6 ∧ kap2.p0 = 27 ∧
    kap1 = pb 6 (-3) (-1 / 2) (1 / 2) + cst (11 / 24) * (xx ^ 3 * EE) ∧
    kap2 = pb 27 (-12) (-3) 2 + cst (11 / 4) * (xx ^ 3 * EE) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kap1, pO, chLB_eq]; norm_num
  · simp [kap2, pO, chLB_eq]; norm_num
  · simp only [kap1, pO, chLB_eq, pb]; ext <;> simp [cst, pow_succ, xx, EE] <;> norm_num
  · simp only [kap2, pO, chLB_eq, pb]; ext <;> simp [cst, pow_succ, xx, EE] <;> norm_num

/-! ### Step (d) of `prop:blp-H2`: the leading part `Λ₀` -/

/-- `(x − k)^{−1} = −Σ_{j ≤ 3} x^j / k^{j+1}` in `H^•(B)` (`x⁴ = 0`). -/
def xInv (k : ℚ) : BTR := ⟨-1 / k, -1 / k ^ 2, -1 / k ^ 3, -1 / k ^ 4, 0, 0, 0, 0⟩

theorem xInv_mul {k : ℚ} (hk : k ≠ 0) : (xx - cst k) * xInv k = 1 := by
  ext <;> simp [xInv, xx, cst] <;> field_simp <;> ring

/-- The `d₂ = 0` coefficients `c_{d,0} = ∏_{k=1}^{d} (L − k)(x − k)^{−4}(E + k − 1)` of the
`I`-function (`lem:blp-mirror`), in `H^•(B)`. -/
def cD3 : ℕ → BTR
  | 0 => 1
  | d + 1 => cD3 d * ((LL - cst (d + 1)) * xInv (d + 1) ^ 4 * (EE + cst d))

/-- **`c_{1,0} = (L − 1)(1 − x)^{−4}E = −E(1 + 3x + 6x² + 10x³)`.** -/
theorem cD3_one : cD3 1 = ⟨0, 0, 0, 0, -1, -3, -6, -10⟩ := by
  simp only [cD3, one_mul]
  ext <;> simp [xInv, LL, xx, EE, cst, pow_succ] <;> norm_num

/-- **`Ann(L) = ⟨x³ − 2x²E, x³E⟩`**, of dimension `2` (the kernel of `H^•(B) → H^•(Ỹ)`,
`lem:tf-toric`(5)). -/
theorem annL_iff (γ : BTR) : LL * γ = 0 ↔
    ∃ a b : ℚ, γ = cst a * (xx ^ 3 - cst 2 * (xx ^ 2 * EE)) + cst b * (xx ^ 3 * EE) := by
  constructor
  · intro h
    have e := fun (f : BTR → ℚ) ↦ congrArg f h
    have h1 := e BTR.p1; have h2 := e BTR.p2; have h3 := e BTR.p3
    have h5 := e BTR.q0; have h6 := e BTR.q1; have h7 := e BTR.q2; have h8 := e BTR.q3
    simp [LL, xx, EE, cst] at h1 h2 h3 h5 h6 h7 h8
    refine ⟨γ.p3, γ.q3, ?_⟩
    ext <;> simp [xx, EE, cst, pow_succ] <;> linarith
  · rintro ⟨a, b, rfl⟩
    ext <;> simp [LL, xx, EE, cst, pow_succ]; ring

/-- **The injectivity of `Λ₀` on `H_amb`:** the common kernel of the functionals
`γ ↦ ∫_B L x^i c_{d,0} γ` (`i ≤ 3`, `d ≤ 6`) is `Ann(L)`; already those with `d ≤ 1` cut it out.
With `annL_iff` (`dim Ann(L) = 2`), the functionals have rank `6 = dim H_amb`, the rank of
`∫_B L ab` (`prop:blp-H2`, proof, step (d)). -/
theorem lam0_ker_iff (γ : BTR) :
    (∀ i ≤ 3, ∀ d ≤ 6, intB (LL * xx ^ i * cD3 d * γ) = 0) ↔ LL * γ = 0 := by
  constructor
  · intro h
    have c1 := cD3_one
    have f := fun i hi d hd ↦ h i hi d hd
    have a0 := f 0 (by norm_num) 0 (by norm_num); have a1 := f 1 (by norm_num) 0 (by norm_num)
    have a2 := f 2 (by norm_num) 0 (by norm_num); have a3 := f 3 (by norm_num) 0 (by norm_num)
    have b0 := f 0 (by norm_num) 1 (by norm_num); have b1 := f 1 (by norm_num) 1 (by norm_num)
    rw [c1] at b0 b1
    simp [cD3, intB, LL, xx, EE, cst, pow_succ] at a0 a1 a2 a3 b0 b1
    ext <;> simp [LL, xx, EE, cst] <;> linarith
  · intro h i _ d _
    rw [show LL * xx ^ i * cD3 d * γ = xx ^ i * cD3 d * (LL * γ) by ring, h, mul_zero]
    rfl

end K3Atoms.BlowupThreefold
