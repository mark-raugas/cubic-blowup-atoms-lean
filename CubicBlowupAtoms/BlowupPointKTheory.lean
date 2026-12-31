/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.CubicKTheory
public import K3Atoms.KuzA2Lattice

/-!
# The point blow-up of a cubic fourfold: K-theory on ambient classes

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", which treats
the point blow-up `X̃ = Bl_p X → X` of a cubic fourfold, a case left open in arXiv:2608.12191: the
exact Euler-characteristic statements of Lemmas `lem:tf-toric` and `lem:blp-objects`, Proposition
`prop:blp-natural` and Lemma `lem:blp-zero`.

All Euler pairings are computed by Hirzebruch–Riemann–Roch on ambient classes, in the
cohomology ring of the toric ambient `Y = Bl_p ℙ⁵ ⊃ X̃`:
`R = H^•(Y; ℚ) = ℚ[x, E]/(x⁵, (x + E)E)`, `x = H − E`, `∫_Y x⁴E = 1`, `X̃ ∈ |L|`, `L = 3x + 2E`.
For classes `α, β` restricted from `Y`,
`χ_X̃(α, β) = ∫_X̃ α^∨ β td(X̃) = ∫_Y α^∨ β td(Y) (1 − e^{−L})`, since
`td(X̃) = td(Y)|_X̃ · (1 − e^{−L})/L` and `∫_X̃ = ∫_Y L ·`; `td(Y)` is the toric Todd class
`(x/(1 − e^{−x}))⁵ · H/(1 − e^{−H}) · E/(1 − e^{−E})` (toric divisors `D₁, …, D₅ ∼ x`,
`D₀ ∼ H`, `D_E = E`).

## Main definitions

* `BR`: the ring `R` (elements `p(x) + q(x)E`, `deg p, deg q ≤ 4`), with its `CommRing`
  structure; `BR.xx`, `BR.EE`, `BR.HH`, `BR.LL`, `BR.cst`; `intY = ∫_Y`, `intXt = ∫_X̃`;
* `ser`, `chLB a b = e^{aH + bE} = ch O(aH + bE)`, `tdY`, `tdL = td(Y)(1 − e^{−L})`, `dual`;
* `chiB`: the HRR Euler pairing of `X̃` on ambient classes;
* `jO m = ch j_*O_E(m)`, `pO k = ch π^*O_X(k)`, `pb`: `π^*` of a class of `X`, `F0`;
* `chX`, `PsiX`: classes `Σ vₖ O(k)` on `X` and the rotation functor in these coordinates.

## Main results

* Ring and toric model: `xx_pow_five`, `EE_sq`, `HH_mul_EE`,
  `intY_x4E`, `intXt_x4`, `intY_E5`, `HH_pow_five`; Mori-cone numbers `intY_mori`,
  `L_ample`, `c1Y_sub_L`; `c1_dvd_three` (`c₁(X̃)·β ∈ 3ℤ`);
* `chLB_eq`, `chLB_mul`, `dual_chLB`: `e^{aH + bE}` in coordinates, `e^D e^{D'} = e^{D + D'}`;
  `tdY_eq`, `tdL_eq`: the Todd classes;
* `chiB_chLB` (the master formula): `χ(O(aH + bE), O(a'H + b'E)) = P(a' − a) − C(b' − b, 4)`
  with `P(n) = χ_X(O(n))`, `C(b, 4) = b(b − 1)(b − 2)(b − 3)/24`;
* `chi_O_O`, `chi_kH`, `chi_kx`, `chi_kx_binom`, `chi_kx_table`, `chi_jO_jO`,
  `chi_pO_jO`, `chi_jO_pO`, `chiB_pb` (`π^*` preserves `χ`);
* `gram_eq`, `gram_det` (`det = 243`);
* `F0_conds`, `chi_F0_F0`, `F0_kernel` (the seven orthogonality conditions cut out the
  line of `F₀`), `comb_f_numEq`, `F0_numEq_mutation` (`[F₀] = [L_B j_*O_E(1)]`), `F0_rmut`,
  `F0_rank_c1`;
* `semiorth_A`, `semiorth_B`, `semiorth_C`, `exc_diag`;
* `chi4_chO4`, `kerX`, `chX_PsiX`, `PsiX_v1`, `PsiX_v1_sq`, `PsiX_v1_cube`, `PsiX_v2`,
  `PsiX_v2_sq`, `PsiX_v2_cube`, `chX_v1`, `chX_v2`, `chX_w1` (`v₁ = 3λ₂`, `Ψv₁ = −3λ₁ − 3λ₂`,
  `v₂ = −3λ₁ + 15λ₂` in the classes of `K3Atoms.KuzA2Lattice`), `chiB_pv` (`π^*` preserves `χ`),
  `chiB_A2` (`χ = 9 · [[−2, 1], [1, −2]]` on `π^*v₁, π^*Ψv₁`);
* the steps of `prop:blp-natural`: `chLB_E_sub_H`, `pO_one_eq`, `mutation_chis`,
  `eta0_step`, `xi1_step`, `xi2_step`;
* `twist_jO`, `twist_chLB` (the `ℤ/3` rotation `− ⊗ O(−x)` on carriers), `twist_pb`
  (`[π^*G ⊗ O(H − E)] = [π^*(G(1))] − rk G [j_*O_E]`, the class identity of `lem:blp-zero`).

## Implementation notes

`BR` stores `p₀, …, p₄, q₀, …, q₄`; the multiplication uses `E² = −xE` and `x⁵ = 0`, so
`xᵃE = 0` for `a ≥ 5`. The pairing `chiB` ignores the top (degree-5) part of either argument
(`chiB_top_left`), as `∫_X̃` does. Classes of objects (`j_*O_E(m)`, `F₀`, the mutations) enter
through their defining triangles or exact sequences, as in `K3Atoms.CubicKTheory`; that these
are the classes of the objects is not formalized. The basis `π^*O(0), …, π^*O(4)`,
`j_*O_E, j_*O_E(1), j_*O_E(2)` spans `K_num(X̃)_amb ⊗ ℚ` (Gram determinant `243 = 9² · 3`;
`π^*v₁, π^*Ψv₁` span `3 π^*A₂`).

## References

* arXiv:2608.12191v4, §`subsec:selection`, eq. `eq:orlov`; Lemma `lem:zero-sector`
* [BLMS, Prop. and Def. 9.5]
-/

@[expose] public section

namespace K3Atoms.BlowupPoint

open Finset

/-- An element `p(x) + q(x)E` of `H^•(Bl_p ℙ⁵; ℚ) = ℚ[x, E]/(x⁵, (x + E)E)`, `x = H − E`:
`p = p₀ + p₁x + ⋯ + p₄x⁴`, `q = q₀ + q₁x + ⋯ + q₄x⁴` (`xᵃE` has degree `a + 1`). -/
@[ext] structure BR where
  p0 : ℚ
  p1 : ℚ
  p2 : ℚ
  p3 : ℚ
  p4 : ℚ
  q0 : ℚ
  q1 : ℚ
  q2 : ℚ
  q3 : ℚ
  q4 : ℚ

namespace BR

instance : Zero BR := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One BR := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add BR :=
  ⟨fun a b ↦ ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2, a.p3 + b.p3, a.p4 + b.p4,
      a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3, a.q4 + b.q4⟩⟩
instance : Neg BR := ⟨fun a ↦ ⟨-a.p0, -a.p1, -a.p2, -a.p3, -a.p4, -a.q0, -a.q1, -a.q2, -a.q3, -a.q4⟩⟩
instance : Sub BR :=
  ⟨fun a b ↦ ⟨a.p0 - b.p0, a.p1 - b.p1, a.p2 - b.p2, a.p3 - b.p3, a.p4 - b.p4,
      a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3, a.q4 - b.q4⟩⟩
instance : NatCast BR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast BR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `(p + qE)(p' + q'E) = pp' + (pq' + qp' − x qq')E`, truncated at `x⁵`. -/
instance : Mul BR := ⟨fun a b ↦
  { p0 := a.p0 * b.p0,
    p1 := a.p0 * b.p1 + a.p1 * b.p0,
    p2 := a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0,
    p3 := a.p0 * b.p3 + a.p1 * b.p2 + a.p2 * b.p1 + a.p3 * b.p0,
    p4 := a.p0 * b.p4 + a.p1 * b.p3 + a.p2 * b.p2 + a.p3 * b.p1 + a.p4 * b.p0,
    q0 := a.p0 * b.q0 + a.q0 * b.p0,
    q1 := a.p0 * b.q1 + a.q0 * b.p1 + a.p1 * b.q0 + a.q1 * b.p0 -
      (a.q0 * b.q0),
    q2 := a.p0 * b.q2 + a.q0 * b.p2 + a.p1 * b.q1 + a.q1 * b.p1
      + a.p2 * b.q0 + a.q2 * b.p0 -
      (a.q0 * b.q1 + a.q1 * b.q0),
    q3 := a.p0 * b.q3 + a.q0 * b.p3 + a.p1 * b.q2 + a.q1 * b.p2
      + a.p2 * b.q1 + a.q2 * b.p1 + a.p3 * b.q0 + a.q3 * b.p0 -
      (a.q0 * b.q2 + a.q1 * b.q1 + a.q2 * b.q0),
    q4 := a.p0 * b.q4 + a.q0 * b.p4 + a.p1 * b.q3 + a.q1 * b.p3
      + a.p2 * b.q2 + a.q2 * b.p2 + a.p3 * b.q1 + a.q3 * b.p1
      + a.p4 * b.q0 + a.q4 * b.p0 -
      (a.q0 * b.q3 + a.q1 * b.q2 + a.q2 * b.q1 + a.q3 * b.q0) }⟩

section Proj
variable (a b : BR) (n : ℕ) (k : ℤ)

@[simp] theorem zero_p0 : (0 : BR).p0 = 0 := rfl
@[simp] theorem one_p0 : (1 : BR).p0 = 1 := rfl
@[simp] theorem add_p0 : (a + b).p0 = a.p0 + b.p0 := rfl
@[simp] theorem neg_p0 : (-a).p0 = -a.p0 := rfl
@[simp] theorem sub_p0 : (a - b).p0 = a.p0 - b.p0 := rfl
@[simp] theorem natCast_p0 : ((n : ℕ) : BR).p0 = n := rfl
@[simp] theorem intCast_p0 : ((k : ℤ) : BR).p0 = k := rfl
@[simp] theorem zero_p1 : (0 : BR).p1 = 0 := rfl
@[simp] theorem one_p1 : (1 : BR).p1 = 0 := rfl
@[simp] theorem add_p1 : (a + b).p1 = a.p1 + b.p1 := rfl
@[simp] theorem neg_p1 : (-a).p1 = -a.p1 := rfl
@[simp] theorem sub_p1 : (a - b).p1 = a.p1 - b.p1 := rfl
@[simp] theorem natCast_p1 : ((n : ℕ) : BR).p1 = 0 := rfl
@[simp] theorem intCast_p1 : ((k : ℤ) : BR).p1 = 0 := rfl
@[simp] theorem zero_p2 : (0 : BR).p2 = 0 := rfl
@[simp] theorem one_p2 : (1 : BR).p2 = 0 := rfl
@[simp] theorem add_p2 : (a + b).p2 = a.p2 + b.p2 := rfl
@[simp] theorem neg_p2 : (-a).p2 = -a.p2 := rfl
@[simp] theorem sub_p2 : (a - b).p2 = a.p2 - b.p2 := rfl
@[simp] theorem natCast_p2 : ((n : ℕ) : BR).p2 = 0 := rfl
@[simp] theorem intCast_p2 : ((k : ℤ) : BR).p2 = 0 := rfl
@[simp] theorem zero_p3 : (0 : BR).p3 = 0 := rfl
@[simp] theorem one_p3 : (1 : BR).p3 = 0 := rfl
@[simp] theorem add_p3 : (a + b).p3 = a.p3 + b.p3 := rfl
@[simp] theorem neg_p3 : (-a).p3 = -a.p3 := rfl
@[simp] theorem sub_p3 : (a - b).p3 = a.p3 - b.p3 := rfl
@[simp] theorem natCast_p3 : ((n : ℕ) : BR).p3 = 0 := rfl
@[simp] theorem intCast_p3 : ((k : ℤ) : BR).p3 = 0 := rfl
@[simp] theorem zero_p4 : (0 : BR).p4 = 0 := rfl
@[simp] theorem one_p4 : (1 : BR).p4 = 0 := rfl
@[simp] theorem add_p4 : (a + b).p4 = a.p4 + b.p4 := rfl
@[simp] theorem neg_p4 : (-a).p4 = -a.p4 := rfl
@[simp] theorem sub_p4 : (a - b).p4 = a.p4 - b.p4 := rfl
@[simp] theorem natCast_p4 : ((n : ℕ) : BR).p4 = 0 := rfl
@[simp] theorem intCast_p4 : ((k : ℤ) : BR).p4 = 0 := rfl
@[simp] theorem zero_q0 : (0 : BR).q0 = 0 := rfl
@[simp] theorem one_q0 : (1 : BR).q0 = 0 := rfl
@[simp] theorem add_q0 : (a + b).q0 = a.q0 + b.q0 := rfl
@[simp] theorem neg_q0 : (-a).q0 = -a.q0 := rfl
@[simp] theorem sub_q0 : (a - b).q0 = a.q0 - b.q0 := rfl
@[simp] theorem natCast_q0 : ((n : ℕ) : BR).q0 = 0 := rfl
@[simp] theorem intCast_q0 : ((k : ℤ) : BR).q0 = 0 := rfl
@[simp] theorem zero_q1 : (0 : BR).q1 = 0 := rfl
@[simp] theorem one_q1 : (1 : BR).q1 = 0 := rfl
@[simp] theorem add_q1 : (a + b).q1 = a.q1 + b.q1 := rfl
@[simp] theorem neg_q1 : (-a).q1 = -a.q1 := rfl
@[simp] theorem sub_q1 : (a - b).q1 = a.q1 - b.q1 := rfl
@[simp] theorem natCast_q1 : ((n : ℕ) : BR).q1 = 0 := rfl
@[simp] theorem intCast_q1 : ((k : ℤ) : BR).q1 = 0 := rfl
@[simp] theorem zero_q2 : (0 : BR).q2 = 0 := rfl
@[simp] theorem one_q2 : (1 : BR).q2 = 0 := rfl
@[simp] theorem add_q2 : (a + b).q2 = a.q2 + b.q2 := rfl
@[simp] theorem neg_q2 : (-a).q2 = -a.q2 := rfl
@[simp] theorem sub_q2 : (a - b).q2 = a.q2 - b.q2 := rfl
@[simp] theorem natCast_q2 : ((n : ℕ) : BR).q2 = 0 := rfl
@[simp] theorem intCast_q2 : ((k : ℤ) : BR).q2 = 0 := rfl
@[simp] theorem zero_q3 : (0 : BR).q3 = 0 := rfl
@[simp] theorem one_q3 : (1 : BR).q3 = 0 := rfl
@[simp] theorem add_q3 : (a + b).q3 = a.q3 + b.q3 := rfl
@[simp] theorem neg_q3 : (-a).q3 = -a.q3 := rfl
@[simp] theorem sub_q3 : (a - b).q3 = a.q3 - b.q3 := rfl
@[simp] theorem natCast_q3 : ((n : ℕ) : BR).q3 = 0 := rfl
@[simp] theorem intCast_q3 : ((k : ℤ) : BR).q3 = 0 := rfl
@[simp] theorem zero_q4 : (0 : BR).q4 = 0 := rfl
@[simp] theorem one_q4 : (1 : BR).q4 = 0 := rfl
@[simp] theorem add_q4 : (a + b).q4 = a.q4 + b.q4 := rfl
@[simp] theorem neg_q4 : (-a).q4 = -a.q4 := rfl
@[simp] theorem sub_q4 : (a - b).q4 = a.q4 - b.q4 := rfl
@[simp] theorem natCast_q4 : ((n : ℕ) : BR).q4 = 0 := rfl
@[simp] theorem intCast_q4 : ((k : ℤ) : BR).q4 = 0 := rfl
@[simp] theorem mul_p0 : (a * b).p0 =
    a.p0 * b.p0 := rfl
@[simp] theorem mul_p1 : (a * b).p1 =
    a.p0 * b.p1 + a.p1 * b.p0 := rfl
@[simp] theorem mul_p2 : (a * b).p2 =
    a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0 := rfl
@[simp] theorem mul_p3 : (a * b).p3 =
    a.p0 * b.p3 + a.p1 * b.p2 + a.p2 * b.p1 + a.p3 * b.p0 := rfl
@[simp] theorem mul_p4 : (a * b).p4 =
    a.p0 * b.p4 + a.p1 * b.p3 + a.p2 * b.p2 + a.p3 * b.p1 + a.p4 * b.p0 := rfl
@[simp] theorem mul_q0 : (a * b).q0 =
    a.p0 * b.q0 + a.q0 * b.p0 := rfl
@[simp] theorem mul_q1 : (a * b).q1 =
    a.p0 * b.q1 + a.q0 * b.p1 + a.p1 * b.q0 + a.q1 * b.p0 -
      (a.q0 * b.q0) := rfl
@[simp] theorem mul_q2 : (a * b).q2 =
    a.p0 * b.q2 + a.q0 * b.p2 + a.p1 * b.q1 + a.q1 * b.p1
      + a.p2 * b.q0 + a.q2 * b.p0 -
      (a.q0 * b.q1 + a.q1 * b.q0) := rfl
@[simp] theorem mul_q3 : (a * b).q3 =
    a.p0 * b.q3 + a.q0 * b.p3 + a.p1 * b.q2 + a.q1 * b.p2
      + a.p2 * b.q1 + a.q2 * b.p1 + a.p3 * b.q0 + a.q3 * b.p0 -
      (a.q0 * b.q2 + a.q1 * b.q1 + a.q2 * b.q0) := rfl
@[simp] theorem mul_q4 : (a * b).q4 =
    a.p0 * b.q4 + a.q0 * b.p4 + a.p1 * b.q3 + a.q1 * b.p3
      + a.p2 * b.q2 + a.q2 * b.p2 + a.p3 * b.q1 + a.q3 * b.p1
      + a.p4 * b.q0 + a.q4 * b.p0 -
      (a.q0 * b.q3 + a.q1 * b.q2 + a.q2 * b.q1 + a.q3 * b.q0) := rfl

end Proj

instance : CommRing BR where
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
def cst (c : ℚ) : BR := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `x = H − E`, the pull-back of the hyperplane class of `ℙ⁴` under the projection from `p`. -/
def xx : BR := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The exceptional divisor `E`. -/
def EE : BR := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
/-- The hyperplane class `H = x + E`. -/
def HH : BR := xx + EE
/-- `L = 3H − E = 3x + 2E`, the class of `X̃ ⊂ Y`. -/
def LL : BR := cst 3 * xx + cst 2 * EE

@[simp] theorem cst_p0 (c : ℚ) : (cst c).p0 = c := rfl
@[simp] theorem cst_p1 (c : ℚ) : (cst c).p1 = 0 := rfl
@[simp] theorem cst_p2 (c : ℚ) : (cst c).p2 = 0 := rfl
@[simp] theorem cst_p3 (c : ℚ) : (cst c).p3 = 0 := rfl
@[simp] theorem cst_p4 (c : ℚ) : (cst c).p4 = 0 := rfl
@[simp] theorem cst_q0 (c : ℚ) : (cst c).q0 = 0 := rfl
@[simp] theorem cst_q1 (c : ℚ) : (cst c).q1 = 0 := rfl
@[simp] theorem cst_q2 (c : ℚ) : (cst c).q2 = 0 := rfl
@[simp] theorem cst_q3 (c : ℚ) : (cst c).q3 = 0 := rfl
@[simp] theorem cst_q4 (c : ℚ) : (cst c).q4 = 0 := rfl
theorem cst_mul (c : ℚ) (a : BR) :
    cst c * a = ⟨c * a.p0, c * a.p1, c * a.p2, c * a.p3, c * a.p4,
      c * a.q0, c * a.q1, c * a.q2, c * a.q3, c * a.q4⟩ := by
  ext <;> simp [cst]

end BR

open BR

/-- `∫_Y`: the coefficient of the point class `x⁴E`. -/
def intY (a : BR) : ℚ := a.q4

/-- `∫_X̃ a = ∫_Y L · a`. -/
def intXt (a : BR) : ℚ := intY (LL * a)

/-! ### The ring and the toric model (`lem:tf-toric`) -/

/-- **`x⁵ = 0`, `E² = −xE`, `HE = 0` in `H^•(Y)`.** -/
theorem xx_pow_five : xx ^ 5 = 0 := by ext <;> simp [pow_succ, xx]

theorem EE_sq : EE ^ 2 = -(xx * EE) := by ext <;> simp [pow_succ, xx, EE]

theorem HH_mul_EE : HH * EE = 0 := by ext <;> simp [HH, xx, EE]

/-- **`∫_Y x⁴E = 1`, `∫_Y E⁵ = 1`, `H⁵ = x⁴E`, `∫_X̃ x⁴ = 2`** (`x` is the pull-back of
`O_{ℙ⁴}(1)` under the degree-2 projection `f : X̃ → ℙ⁴`). -/
theorem intY_x4E : intY (xx ^ 4 * EE) = 1 := by simp [intY, pow_succ, xx, EE]

theorem intY_E5 : intY (EE ^ 5) = 1 := by simp [intY, pow_succ, EE]

theorem HH_pow_five : HH ^ 5 = xx ^ 4 * EE := by ext <;> simp [pow_succ, HH, xx, EE]

theorem intXt_x4 : intXt (xx ^ 4) = 2 := by simp [intXt, intY, pow_succ, LL, xx, EE]

/-- The line class `e = x³E` of `E_Y ≅ ℙ⁴` and the strict transform `ℓ' = x⁴` of a line
through `p`. -/
def curveE : BR := xx ^ 3 * EE
def curveL : BR := xx ^ 4

/-- **Mori-cone numbers:** `x·e = 1`, `x·ℓ' = 0`, `H·e = 0`, `H·ℓ' = 1`, `E·e = −1`,
`E·ℓ' = 1`. -/
theorem intY_mori :
    intY (xx * curveE) = 1 ∧ intY (xx * curveL) = 0 ∧ intY (HH * curveE) = 0 ∧
      intY (HH * curveL) = 1 ∧ intY (EE * curveE) = -1 ∧ intY (EE * curveL) = 1 := by
  simp [intY, curveE, curveL, pow_succ, HH, xx, EE]

/-- **`L` is ample on `Y`:** `L·e = 1`, `L·ℓ' = 2`. -/
theorem L_ample : intY (LL * curveE) = 1 ∧ intY (LL * curveL) = 2 := by
  norm_num [intY, curveE, curveL, pow_succ, LL, xx, EE]

/-- **`c₁(Y) − L = 3x` is nef:** `c₁(Y) = 6H − 4E`, and `3x·e = 3`, `3x·ℓ' = 0`; by adjunction
`c₁(X̃) = 3x|_X̃`, with `c₁(X̃)·ℓ' = 0` (weak Fano, not Fano). -/
theorem c1Y_sub_L : cst 6 * HH - cst 4 * EE - LL = cst 3 * xx ∧
    intY (cst 3 * xx * curveE) = 3 ∧ intY (cst 3 * xx * curveL) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [HH, LL, xx, EE] <;> norm_num
  · simp [intY, curveE, pow_succ, xx, EE]
  · simp [intY, curveL, pow_succ, xx]

/-- **`c₁(X̃)·β ∈ 3ℤ`** for `β = d₁e + d₂ℓ'` (the input of the `ℤ/3` symmetry). -/
theorem c1_dvd_three (d₁ d₂ : ℤ) :
    intY (cst 3 * xx * (cst d₁ * curveE + cst d₂ * curveL)) = 3 * d₁ := by
  simp [intY, curveE, curveL, pow_succ, xx, EE]

/-! ### Exponentials and Todd classes -/

/-- `f(D) = Σ_{k ≤ 5} f_k D^k` (enough: `D^6 = 0` if `D` has no constant term). -/
def ser (f : ℕ → ℚ) (D : BR) : BR := ∑ k ∈ range 6, cst (f k) * D ^ k

/-- The coefficients `1/k!` of `e^t`. -/
def expS (k : ℕ) : ℚ := 1 / (k.factorial : ℚ)

/-- `ch O(aH + bE) = e^{aH + bE}`. -/
def chLB (a b : ℚ) : BR := ser expS (cst a * HH + cst b * EE)

/-- **`e^{aH + bE}` in coordinates.** -/
theorem chLB_eq (a b : ℚ) : chLB a b = ⟨1, a, a ^ 2 / 2, a ^ 3 / 6, a ^ 4 / 24,
    a + b, (a ^ 2 - b ^ 2) / 2, (a ^ 3 + b ^ 3) / 6, (a ^ 4 - b ^ 4) / 24,
    (a ^ 5 + b ^ 5) / 120⟩ := by
  ext <;> simp [chLB, ser, sum_range_succ, pow_succ, HH, xx, EE, expS, Nat.factorial] <;> ring

/-- **`e^D e^{D'} = e^{D + D'}`.** -/
theorem chLB_mul (a b a' b' : ℚ) : chLB a b * chLB a' b' = chLB (a + a') (b + b') := by
  simp only [chLB_eq]; ext <;> simp <;> ring

theorem chLB_zero : chLB 0 0 = 1 := by rw [chLB_eq]; ext <;> simp

/-- The toric Todd class `td(Y) = (x/(1 − e^{−x}))⁵ · H/(1 − e^{−H}) · E/(1 − e^{−E})`. -/
def tdY : BR :=
  ser KrzSelection.toddSeries xx ^ 5 * ser KrzSelection.toddSeries HH *
    ser KrzSelection.toddSeries EE

/-- `td(Y) (1 − e^{−L})`: the integrand of HRR on `X̃`, pushed to `Y`. -/
def tdL : BR := tdY * (1 - ser expS (-LL))

/-- **The Todd class of `Y`.** -/
theorem tdY_eq : tdY = ⟨1, 3, 17 / 4, 15 / 4, 137 / 60, 1, 5 / 2, 35 / 12, 25 / 12, 1⟩ := by
  ext <;> simp [tdY, ser, sum_range_succ, pow_succ, HH, xx, EE, KrzSelection.toddSeries] <;>
    norm_num

theorem tdL_eq : tdL = ⟨0, 3, 9 / 2, 15 / 4, 9 / 4, 2, 3, 17 / 6, 2, 1⟩ := by
  rw [tdL, tdY_eq]
  ext <;> simp [ser, sum_range_succ, pow_succ, LL, xx, EE, expS, Nat.factorial] <;> norm_num

/-- `ch(F^∨)`: `(−1)^{deg}` on each graded piece. -/
def dual (a : BR) : BR := ⟨a.p0, -a.p1, a.p2, -a.p3, a.p4, -a.q0, a.q1, -a.q2, a.q3, -a.q4⟩

theorem dual_chLB (a b : ℚ) : dual (chLB a b) = chLB (-a) (-b) := by
  simp only [chLB_eq, dual]; ext <;> simp <;> ring

/-- HRR on `X̃`: `χ(α, β) = ∫_X̃ α^∨ β td(X̃) = ∫_Y α^∨ β td(Y)(1 − e^{−L})`. -/
def chiB (a b : BR) : ℚ := intY (dual a * b * tdL)

/-! ### Bilinearity -/

@[simp] theorem dual_add (a b : BR) : dual (a + b) = dual a + dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_sub (a b : BR) : dual (a - b) = dual a - dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_cst_mul (c : ℚ) (a : BR) : dual (cst c * a) = cst c * dual a := by
  ext <;> simp [dual]

@[simp] theorem chiB_add_left (a b y : BR) : chiB (a + b) y = chiB a y + chiB b y := by
  simp only [chiB, dual_add, add_mul, intY, add_q4]
@[simp] theorem chiB_add_right (a b y : BR) : chiB y (a + b) = chiB y a + chiB y b := by
  simp only [chiB, mul_add, add_mul, intY, add_q4]
@[simp] theorem chiB_sub_left (a b y : BR) : chiB (a - b) y = chiB a y - chiB b y := by
  simp only [chiB, dual_sub, sub_mul, intY, sub_q4]
@[simp] theorem chiB_sub_right (a b y : BR) : chiB y (a - b) = chiB y a - chiB y b := by
  simp only [chiB, mul_sub, sub_mul, intY, sub_q4]
@[simp] theorem chiB_cst_mul_left (c : ℚ) (a y : BR) : chiB (cst c * a) y = c * chiB a y := by
  simp only [chiB, dual_cst_mul, intY]
  rw [show cst c * dual a * y * tdL = cst c * (dual a * y * tdL) by ring, cst_mul]
@[simp] theorem chiB_cst_mul_right (c : ℚ) (a y : BR) : chiB y (cst c * a) = c * chiB y a := by
  simp only [chiB, intY]
  rw [show dual y * (cst c * a) * tdL = cst c * (dual y * a * tdL) by ring, cst_mul]
@[simp] theorem chiB_neg_left (a y : BR) : chiB (-a) y = -chiB a y := by
  rw [show -a = cst (-1) * a by ext <;> simp, chiB_cst_mul_left]; ring
@[simp] theorem chiB_neg_right (a y : BR) : chiB y (-a) = -chiB y a := by
  rw [show -a = cst (-1) * a by ext <;> simp, chiB_cst_mul_right]; ring

/-- `χ` only sees the part of degree `≤ 4` of either argument, as `∫_X̃` does. -/
theorem chiB_top_left (c : ℚ) (y : BR) : chiB (cst c * (xx ^ 4 * EE)) y = 0 := by
  simp [chiB, intY, tdL_eq, dual, pow_succ, xx, EE]
theorem chiB_top_right (c : ℚ) (y : BR) : chiB y (cst c * (xx ^ 4 * EE)) = 0 := by
  simp [chiB, intY, tdL_eq, dual, pow_succ, xx, EE]

/-! ### The master formula -/

/-- `P(n) = χ_X(O(n)) = C(n + 5, 5) − C(n + 2, 5)`, the Hilbert polynomial of the cubic
fourfold. -/
def Pchi (n : ℚ) : ℚ := n ^ 4 / 8 + 3 * n ^ 3 / 4 + 15 * n ^ 2 / 8 + 9 * n / 4 + 1

/-- `C(b, 4) = b(b − 1)(b − 2)(b − 3)/24` as a polynomial. -/
def binom4 (b : ℚ) : ℚ := b * (b - 1) * (b - 2) * (b - 3) / 24

/-- `χ_X̃(O(aH + bE)) = P(a) − C(b, 4)`. -/
def gchi (a b : ℚ) : ℚ := Pchi a - binom4 b

/-- **The master formula:** `χ_X̃(O(aH + bE), O(a'H + b'E)) = P(a' − a) − C(b' − b, 4)`, by
HRR on `Y` (for `b' − b = −m ≤ 0` this is `χ_X(O(a' − a)) − C(m + 3, 4)`, the familiar
correction by a point of multiplicity `m`). -/
@[simp] theorem chiB_chLB (a b a' b' : ℚ) :
    chiB (chLB a b) (chLB a' b') = gchi (a' - a) (b' - b) := by
  simp only [chiB, intY, tdL_eq, chLB_eq, dual, gchi, Pchi, binom4]
  simp
  ring

/-- `P` is `χ_X(O(n))` in the HRR model `K3Atoms.CubicKTheory.chi4`. -/
theorem chi4_chO4 (i j : ℚ) :
    CubicKTheory.chi4 (CubicKTheory.chO4 i) (CubicKTheory.chO4 j) = Pchi (j - i) := by
  simp only [CubicKTheory.chO4, CubicKTheory.chi4_cls, Pchi]; ring

/-! ### Classes on `X̃` and the Euler table -/

/-- `ch j_*O_E(m)`, from `0 → O(−(m + 1)E) → O(−mE) → j_*O_E(m) → 0` (`O(−E)|_E = O_E(1)`). -/
def jO (m : ℚ) : BR := chLB 0 (-m) - chLB 0 (-m - 1)

/-- `ch π^*O_X(k) = e^{kH}`. -/
def pO (k : ℚ) : BR := chLB k 0

/-- `π^*(c₀ + c₁h + ⋯ + c₄h⁴) = c₀ + c₁H + ⋯ + c₄H⁴`. -/
def pb (c₀ c₁ c₂ c₃ c₄ : ℚ) : BR := ⟨c₀, c₁, c₂, c₃, c₄, c₁, c₂, c₃, c₄, 0⟩

theorem pb_eq (c₀ c₁ c₂ c₃ c₄ : ℚ) :
    pb c₀ c₁ c₂ c₃ c₄ = cst c₀ + cst c₁ * HH + cst c₂ * HH ^ 2 + cst c₃ * HH ^ 3 +
      cst c₄ * HH ^ 4 := by
  ext <;> simp [pb, pow_succ, HH, xx, EE]

/-- `π^*O(k)` agrees with `π^* ch O_X(k)` up to the top class `H⁵ = x⁴E`, which `χ` ignores. -/
theorem pO_eq_pb (k : ℚ) :
    pO k = pb 1 k (k ^ 2 / 2) (k ^ 3 / 6) (k ^ 4 / 24) + cst (k ^ 5 / 120) * (xx ^ 4 * EE) := by
  rw [pO, chLB_eq]; ext <;> simp [pb, pow_succ, xx, EE]

/-- **`π^*` preserves `χ`:** `χ_X̃(π^*α, π^*β) = χ_X(α, β)` (HRR of `K3Atoms.CubicKTheory`). -/
theorem chiB_pb (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℚ) :
    chiB (pb a₀ a₁ a₂ a₃ a₄) (pb b₀ b₁ b₂ b₃ b₄) =
      CubicKTheory.chi4 (CubicKTheory.cls5 a₀ a₁ a₂ a₃ a₄) (CubicKTheory.cls5 b₀ b₁ b₂ b₃ b₄) := by
  rw [CubicKTheory.chi4_cls]; simp [chiB, intY, tdL_eq, dual, pb]; ring

/-- **`χ(O, O) = 1`.** -/
theorem chi_O_O : chiB 1 1 = 1 := by
  rw [← chLB_zero, chiB_chLB]; norm_num [gchi, Pchi, binom4]

/-- **`χ(O(kH)) = χ_X(O(k)) = C(k + 5, 5) − C(k + 2, 5)`**, and `1, 0, 0, 1, 6, 21, 55` for
`k = −3, …, 3`. -/
theorem chi_kH (k : ℚ) : chiB 1 (pO k) = Pchi k ∧
    chiB 1 (pO k) = CubicKTheory.chi4 (CubicKTheory.chO4 0) (CubicKTheory.chO4 k) := by
  rw [← chLB_zero, pO, chiB_chLB, chi4_chO4]; simp [gchi, binom4]

theorem chi_kH_table : (List.map (fun k : ℚ ↦ chiB 1 (pO k)) [-3, -2, -1, 0, 1, 2, 3]) =
    [1, 0, 0, 1, 6, 21, 55] := by
  simp only [List.map, fun k ↦ (chi_kH k).1]; norm_num [Pchi]

/-- **`χ(O(k(H − E))) = (k + 1)(k + 2)(k² + 3k + 6)/12`.** -/
theorem chi_kx (k : ℚ) : chiB 1 (chLB k (-k)) = (k + 1) * (k + 2) * (k ^ 2 + 3 * k + 6) / 12 := by
  rw [← chLB_zero, chiB_chLB]; simp only [gchi, Pchi, binom4]; ring

/-- `(k + 1)(k + 2)(k² + 3k + 6)/12 = C(k + 4, 4) + C(k + 2, 4) = χ(ℙ⁴, O(k)) + χ(ℙ⁴, O(k − 2))`
(`X̃ → ℙ⁴` is a double cover branched along a quartic). -/
theorem chi_kx_binom (k : ℚ) : (k + 1) * (k + 2) * (k ^ 2 + 3 * k + 6) / 12 =
    (k + 4) * (k + 3) * (k + 2) * (k + 1) / 24 + (k + 2) * (k + 1) * k * (k - 1) / 24 := by
  ring

theorem chi_kx_table : (List.map (fun k : ℚ ↦ chiB 1 (chLB k (-k))) [-3, -2, -1, 0, 1, 2, 3]) =
    [1, 0, 0, 1, 5, 16, 40] := by
  simp only [List.map, chi_kx]; norm_num

/-- **`χ(j_*O_E(a), j_*O_E(b)) = (a − b − 1)(a − b − 2)/2`** (`= 1` for `a = b`, `3` for
`a − b = −1`, `0` for `a − b = 1, 2`). -/
theorem chi_jO_jO (a b : ℚ) : chiB (jO a) (jO b) = (a - b - 1) * (a - b - 2) / 2 := by
  simp only [jO, chiB_sub_left, chiB_sub_right, chiB_chLB, gchi, Pchi, binom4]; ring

/-- **`χ(π^*O(k), j_*O_E(m)) = C(m + 3, 3)`, `χ(j_*O_E(m), π^*O(k)) = C(m, 3)`.** -/
theorem chi_pO_jO (k m : ℚ) : chiB (pO k) (jO m) = (m + 1) * (m + 2) * (m + 3) / 6 := by
  simp only [pO, jO, chiB_sub_right, chiB_chLB, gchi, Pchi, binom4]; ring

theorem chi_jO_pO (m k : ℚ) : chiB (jO m) (pO k) = m * (m - 1) * (m - 2) / 6 := by
  simp only [pO, jO, chiB_sub_left, chiB_chLB, gchi, Pchi, binom4]; ring

/-! ### Classes of `X` and the rotation functor -/

/-- `ch(Σ vₖ O(k))` on `X`, `k = 0, …, 4`. -/
def chX (v : Fin 5 → ℚ) : ℕ → ℚ := fun m ↦ ∑ k : Fin 5, v k * CubicKTheory.chO4 k m

theorem chX_eq (v : Fin 5 → ℚ) : chX v = CubicKTheory.cls5 (∑ k : Fin 5, v k)
    (∑ k : Fin 5, v k * k) (∑ k : Fin 5, v k * k ^ 2 / 2) (∑ k : Fin 5, v k * k ^ 3 / 6)
    (∑ k : Fin 5, v k * k ^ 4 / 24) := by
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [chX, CubicKTheory.chO4, CubicKTheory.cls5, Fin.sum_univ_five] <;> ring

/-- `π^*(Σ vₖ O(k))` on `X̃`. -/
def pv (v : Fin 5 → ℚ) : BR := ∑ k : Fin 5, cst (v k) * pO k

/-- **`π^*` preserves `χ` on `Σ vₖ O(k)`.** -/
theorem chiB_pv (v w : Fin 5 → ℚ) : chiB (pv v) (pv w) = CubicKTheory.chi4 (chX v) (chX w) := by
  rw [chX_eq, chX_eq, CubicKTheory.chi4_cls]
  simp only [pv, Fin.sum_univ_five, chiB_add_left, chiB_add_right, chiB_cst_mul_left,
    chiB_cst_mul_right, pO, chiB_chLB, gchi, Pchi, binom4]
  ring

/-- `v₁ = −19 O + 15 O(1) − 6 O(2) + O(3)`. -/
def v1 : Fin 5 → ℚ := ![-19, 15, -6, 1, 0]
/-- `v₂ = −105 O + 71 O(1) − 21 O(2) + O(4)`. -/
def v2 : Fin 5 → ℚ := ![-105, 71, -21, 0, 1]
/-- `Ψv₁ = 9 O − 19 O(1) + 15 O(2) − 6 O(3) + O(4)`. -/
def w1 : Fin 5 → ℚ := ![9, -19, 15, -6, 1]

/-- **The ambient classes of `Ku(X) = ⟨O, O(1), O(2)⟩^⊥`:** a class `Σ vₖ O(k)` with
`χ(O(j), −) = 0` for `j = 0, 1, 2` is `v₃ v₁ + v₄ v₂`; `v₁`, `v₂` satisfy the conditions. -/
theorem kerX (v : Fin 5 → ℚ) :
    (∀ j : Fin 3, CubicKTheory.chi4 (CubicKTheory.chO4 j) (chX v) = 0) ↔
      v = v 3 • v1 + v 4 • v2 := by
  simp only [chX_eq, CubicKTheory.chO4, CubicKTheory.chi4_cls, Fin.forall_fin_succ,
    Fin.sum_univ_five]
  constructor
  · rintro ⟨h0, h1, h2, -⟩
    norm_num at h0 h1 h2
    funext i
    fin_cases i <;> simp [v1, v2] <;> linarith
  · intro h
    rw [h]
    simp [v1, v2]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- The twist `− ⊗ O(1)` in the coordinates `Σ vₖ O(k)`, with `O(5)` reduced by
`O(5) = O − 5O(1) + 10O(2) − 10O(3) + 5O(4)` (from `(e^h − 1)⁵ = 0`). -/
def shX (v : Fin 5 → ℚ) : Fin 5 → ℚ :=
  ![v 4, v 0 - 5 * v 4, v 1 + 10 * v 4, v 2 - 10 * v 4, v 3 + 5 * v 4]

/-- `Ψ = L_O ∘ (− ⊗ O(1))`: `[ΨF] = [F(1)] − χ(O, F(1))[O]`. -/
def PsiX (v : Fin 5 → ℚ) : Fin 5 → ℚ :=
  shX v - (∑ k : Fin 5, shX v k * Pchi k) • ![1, 0, 0, 0, 0]

theorem chX_shX (v : Fin 5 → ℚ) : chX (shX v) = CubicKTheory.tw4 (chX v) := by
  rw [chX_eq, chX_eq]
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [CubicKTheory.tw4, CubicKTheory.cls5, CubicKTheory.chO4, KrzSelection.tmul,
      sum_range_succ, shX, Fin.sum_univ_five] <;> ring

/-- **`PsiX` is the rotation functor `Psi4` of `K3Atoms.CubicKTheory`.** -/
theorem chX_PsiX (v : Fin 5 → ℚ) : chX (PsiX v) = CubicKTheory.Psi4 (chX v) := by
  have h : CubicKTheory.chi4 (CubicKTheory.chO4 0) (chX (shX v)) =
      ∑ k : Fin 5, shX v k * Pchi k := by
    rw [chX_eq, CubicKTheory.chO4, CubicKTheory.chi4_cls]
    simp only [Fin.sum_univ_five, Pchi]; ring
  funext m
  rw [CubicKTheory.Psi4, ← chX_shX, h]
  simp only [chX, PsiX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  simp [CubicKTheory.chO4]
  ring

/-- **`Ψv₁ = 9 O − 19 O(1) + 15 O(2) − 6 O(3) + O(4)`, `Ψ²v₁ = (10, 4, −9, 5, −1)`,
`Ψ³v₁ = v₁`.** -/
theorem PsiX_v1 : PsiX v1 = w1 := by
  funext i; fin_cases i <;> simp [PsiX, shX, v1, w1, Fin.sum_univ_five, Pchi]; norm_num

theorem PsiX_v1_sq : PsiX (PsiX v1) = ![10, 4, -9, 5, -1] := by
  rw [PsiX_v1]
  funext i; fin_cases i <;> simp [PsiX, shX, w1, Fin.sum_univ_five, Pchi] <;> norm_num

theorem PsiX_v1_cube : PsiX (PsiX (PsiX v1)) = v1 := by
  rw [PsiX_v1_sq]
  funext i; fin_cases i <;> simp [PsiX, shX, v1, Fin.sum_univ_five, Pchi] <;> norm_num

/-- **`Ψv₂ = (64, −110, 81, −31, 5)`, `Ψ²v₂ = (41, 39, −60, 31, −6)`, `Ψ³v₂ = v₂`.** -/
theorem PsiX_v2 : PsiX v2 = ![64, -110, 81, -31, 5] := by
  funext i; fin_cases i <;> simp [PsiX, shX, v2, Fin.sum_univ_five, Pchi] <;> norm_num

theorem PsiX_v2_sq : PsiX (PsiX v2) = ![41, 39, -60, 31, -6] := by
  rw [PsiX_v2]
  funext i; fin_cases i <;> simp [PsiX, shX, Fin.sum_univ_five, Pchi] <;> norm_num

theorem PsiX_v2_cube : PsiX (PsiX (PsiX v2)) = v2 := by
  rw [PsiX_v2_sq]
  funext i; fin_cases i <;> simp [PsiX, shX, v2, Fin.sum_univ_five, Pchi] <;> norm_num

/-- **`v₁ = 3λ₂`, `Ψv₁ = −3λ₁ − 3λ₂`, `v₂ = −3λ₁ + 15λ₂`** (`K3Atoms.KuzA2Lattice.emb`); so
`π^*v₁, π^*Ψv₁` span `3 π^*A₂`, and `Ψ³ = 1` on them is `KuzA2Lattice.Psi_cube`. -/
theorem chX_v1 : chX v1 = KuzA2Lattice.emb (0, 3) := by
  rw [chX_eq, KuzA2Lattice.emb_eq]; simp [v1, Fin.sum_univ_five]; norm_num

theorem chX_w1 : chX w1 = KuzA2Lattice.emb (-3, -3) := by
  rw [chX_eq, KuzA2Lattice.emb_eq]; simp [w1, Fin.sum_univ_five]; norm_num

theorem chX_v2 : chX v2 = KuzA2Lattice.emb (-3, 15) := by
  rw [chX_eq, KuzA2Lattice.emb_eq]; simp [v2, Fin.sum_univ_five]; norm_num

/-- **The `A₂` form on `π^*v₁, π^*Ψv₁`:** `χ = 9 · [[−2, 1], [1, −2]]`. -/
theorem chiB_A2 : chiB (pv v1) (pv v1) = -18 ∧ chiB (pv v1) (pv w1) = 9 ∧
    chiB (pv w1) (pv v1) = 9 ∧ chiB (pv w1) (pv w1) = -18 := by
  simp only [chiB_pv, chX_v1, chX_w1, KuzA2Lattice.chi4_emb, KuzA2Lattice.chi]
  norm_num

/-! ### The Gram matrix -/

/-- The basis `π^*O(0), …, π^*O(4), j_*O_E, j_*O_E(1), j_*O_E(2)` of the ambient classes. -/
def bas : Fin 8 → BR := ![pO 0, pO 1, pO 2, pO 3, pO 4, jO 0, jO 1, jO 2]

/-- The Euler matrix `χ(bᵢ, bⱼ)`. -/
def gram : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j ↦ chiB (bas i) (bas j)

/-- **The Euler matrix on the basis** (upper block triangular: `χ(j_*O_E(m), π^*O(k)) = 0`
for `m = 0, 1, 2`). -/
theorem gram_eq : gram = !![1, 6, 21, 55, 120, 1, 4, 10; 0, 1, 6, 21, 55, 1, 4, 10;
    0, 0, 1, 6, 21, 1, 4, 10; 1, 0, 0, 1, 6, 1, 4, 10; 6, 1, 0, 0, 1, 1, 4, 10;
    0, 0, 0, 0, 0, 1, 3, 6; 0, 0, 0, 0, 0, 0, 1, 3; 0, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, bas, jO, pO, gchi, Pchi, binom4] <;> norm_num

/-- The factors of `gram = gramL * gramU` (Gaussian elimination without pivoting). -/
def gramL : Matrix (Fin 8) (Fin 8) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0; 1, -6, 15, 1, 0, 0, 0, 0; 6, -35, 84, 11 / 2, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]
def gramU : Matrix (Fin 8) (Fin 8) ℚ := !![1, 6, 21, 55, 120, 1, 4, 10; 0, 1, 6, 21, 55, 1, 4, 10;
  0, 0, 1, 6, 21, 1, 4, 10; 0, 0, 0, -18, -99, -9, -36, -90; 0, 0, 0, 0, -27 / 2, -9 / 2, -18, -45;
  0, 0, 0, 0, 0, 1, 3, 6; 0, 0, 0, 0, 0, 0, 1, 3; 0, 0, 0, 0, 0, 0, 0, 1]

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

/-- **`det χ = 243 = 9² · 3`** on the basis, so the basis spans `K_num(X̃)_amb ⊗ ℚ`
(`243 = 9² det A₂`: by `chX_v1` the basis meets `π^*A₂` in `3π^*A₂`). -/
theorem gram_det : gram.det = 243 := by
  rw [gram_LU, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ gramL_tri,
    Matrix.det_of_isUpperTriangular gramU_tri]
  simp [Fin.prod_univ_succ, gramL, gramU]; norm_num

/-! ### The carrier `F₀` of the satellite `η₀` -/

/-- `[F₀] = [j_*O_E(−2)] + [π^*O(−1)] − 3[j_*O_E(−1)]`. -/
def F0 : BR := jO (-2) + pO (-1) - cst 3 * jO (-1)

/-- Numerical equality: equal Euler pairings with every ambient class, on both sides. -/
def NumEq (a b : BR) : Prop := ∀ y, chiB a y = chiB b y ∧ chiB y a = chiB y b

/-- The seven orthogonality conditions on the carrier of `η₀`: `χ(−, j_*O_E(−1))`,
`χ(−, π^*O(−1))`, `χ(π^*v₁, −)`, `χ(π^*Ψv₁, −)`, `χ(O, −)`, `χ(π^*O(1), −)`,
`χ(j_*O_E, −)`. -/
def conds : Fin 7 → BR → ℚ :=
  ![fun y ↦ chiB y (jO (-1)), fun y ↦ chiB y (pO (-1)), fun y ↦ chiB (pv v1) y,
    fun y ↦ chiB (pv w1) y, fun y ↦ chiB (pO 0) y, fun y ↦ chiB (pO 1) y, fun y ↦ chiB (jO 0) y]

/-- `Σ vᵢ bᵢ`. -/
def comb (v : Fin 8 → ℚ) : BR := ∑ i : Fin 8, cst (v i) * bas i

/-- The coordinates of `F₀` in the basis `bas` (modulo numerical equivalence). -/
def fF0 : Fin 8 → ℚ := ![14 / 3, -26 / 3, 8, -11 / 3, 2 / 3, -3, 1, 0]

/-- **`F₀` satisfies the seven conditions**, and **`χ(F₀, F₀) = 1`**. -/
theorem F0_conds : ∀ k, conds k F0 = 0 := by
  intro k
  fin_cases k <;>
    simp [conds, F0, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4] <;> norm_num

theorem chi_F0_F0 : chiB F0 F0 = 1 := by
  simp [F0, jO, pO, gchi, Pchi, binom4]; norm_num

/-- **The seven conditions cut out the line of `F₀`** in the span of the basis (rank `7`). -/
theorem F0_kernel (v : Fin 8 → ℚ) : (∀ k, conds k (comb v) = 0) ↔ v = v 6 • fF0 := by
  have e : ∀ k, conds k (comb v) = ∑ i : Fin 8, v i * conds k (bas i) := by
    intro k
    fin_cases k <;> simp [conds, comb, Fin.sum_univ_succ]
  simp only [e]
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, IsEmpty.forall_iff, and_true]
  simp [conds, bas, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    funext i
    fin_cases i <;> simp [fF0] <;> linarith
  · intro h
    rw [h]
    simp [fF0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **`Σ (fF0)ᵢ bᵢ` is numerically `F₀`.** -/
theorem comb_f_numEq : NumEq (comb fF0) F0 := by
  intro y
  simp only [comb, fF0, bas, F0, jO, pO, Fin.sum_univ_succ, chLB_eq]
  constructor <;> simp [chiB, intY, tdL_eq, dual] <;> ring

/-- `[R_E G] = [G] − χ(G, E)[E]`, the class of the right mutation through an exceptional `E`. -/
def rmut (G E : BR) : BR := G - cst (chiB G E) * E

/-- **`F₀ = R_{π^*O(−1)} R_{j_*O_E(−1)} j_*O_E(−2)`** (classes): `χ(j_*O_E(−2), j_*O_E(−1)) = 3`,
`χ(j_*O_E(−2) − 3j_*O_E(−1), π^*O(−1)) = −1`; and `F₀` has rank `1`, `c₁(F₀) = −H − 2E`. -/
theorem F0_rmut : F0 = rmut (rmut (jO (-2)) (jO (-1))) (pO (-1)) := by
  have h1 : chiB (jO (-2)) (jO (-1)) = 3 := by rw [chi_jO_jO]; norm_num
  have h2 : chiB (jO (-2) - cst 3 * jO (-1)) (pO (-1)) = -1 := by
    rw [chiB_sub_left, chiB_cst_mul_left, chi_jO_pO, chi_jO_pO]; norm_num
  simp only [rmut]
  rw [h1, h2, F0]
  ext <;> simp [jO, pO, chLB_eq] <;> ring

theorem F0_rank_c1 : F0.p0 = 1 ∧
    (⟨0, F0.p1, 0, 0, 0, F0.q0, 0, 0, 0, 0⟩ : BR) = -HH - cst 2 * EE := by
  refine ⟨?_, ?_⟩
  · simp [F0, jO, pO, chLB_eq]
  · ext <;> simp [F0, jO, pO, chLB_eq, HH, xx, EE]; norm_num

/-- **`F₀` is numerically the left mutation of `j_*O_E(1)` through
`B = ⟨π^*v₁, π^*Ψv₁, O, π^*O(1), j_*O_E⟩`:** `[F₀] = [j_*O_E(1)] − Σ cⱼ[Bⱼ]` with
`c = (−1/3, −2/3, −5, 1, 3)`, and `χ(Bⱼ, F₀) = 0`. -/
theorem F0_numEq_mutation :
    NumEq F0 (jO 1 - (cst (-1 / 3) * pv v1 + cst (-2 / 3) * pv w1 + cst (-5) * pO 0 +
      cst 1 * pO 1 + cst 3 * jO 0)) ∧
    chiB (pv v1) F0 = 0 ∧ chiB (pv w1) F0 = 0 ∧ chiB (pO 0) F0 = 0 ∧ chiB (pO 1) F0 = 0 ∧
      chiB (jO 0) F0 = 0 := by
  refine ⟨?_, F0_conds 2, F0_conds 3, F0_conds 4, F0_conds 5, F0_conds 6⟩
  intro y
  simp only [F0, jO, pO, pv, v1, w1, Fin.sum_univ_five, chLB_eq]
  constructor <;> simp [chiB, intY, tdL_eq, dual] <;> ring

/-! ### Semiorthogonality of the natural decompositions -/

/-- Decomposition `A`: `j_*O_E(−1), π^*O(−1), F₀, π^*A_X (π^*v₁, π^*Ψv₁), O, π^*O(1), j_*O_E`. -/
def seqA : Fin 8 → BR := ![jO (-1), pO (-1), F0, pv v1, pv w1, pO 0, pO 1, jO 0]
/-- Decomposition `C`: `O(E − H), j_*O_E(−1), F₀, π^*A_X, O, π^*O(1), j_*O_E`. -/
def seqC : Fin 8 → BR := ![chLB (-1) 1, jO (-1), F0, pv v1, pv w1, pO 0, pO 1, jO 0]
/-- Decomposition `B`: `O(E − H), j_*O_E(−1), F₀, π^*A_X, O, j_*O_E, O(H − E)`. -/
def seqB : Fin 8 → BR := ![chLB (-1) 1, jO (-1), F0, pv v1, pv w1, pO 0, jO 0, chLB 1 (-1)]

/-- **Semiorthogonality at the numerical level:** `χ(Eⱼ, Eᵢ) = 0` for `i < j` outside the
`A₂` block (positions `3, 4`), for each of the decompositions `A`, `B`, `C`; and the six
exceptional classes have `χ(E, E) = 1`. So the Euler matrix in each ordering is block upper
unitriangular, and the six functionals of `prop:blp-natural`(2) are independent. -/
theorem semiorth_A : ∀ i j : Fin 8, i < j → ¬(i = 3 ∧ j = 4) → chiB (seqA j) (seqA i) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h1 h2 <;>
    first
    | (exfalso; revert h1; decide)
    | (exfalso; exact h2 ⟨rfl, rfl⟩)
    | (norm_num [seqA, F0, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4])

theorem semiorth_C : ∀ i j : Fin 8, i < j → ¬(i = 3 ∧ j = 4) → chiB (seqC j) (seqC i) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h1 h2 <;>
    first
    | (exfalso; revert h1; decide)
    | (exfalso; exact h2 ⟨rfl, rfl⟩)
    | (norm_num [seqC, F0, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4])

theorem semiorth_B : ∀ i j : Fin 8, i < j → ¬(i = 3 ∧ j = 4) → chiB (seqB j) (seqB i) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro h1 h2 <;>
    first
    | (exfalso; revert h1; decide)
    | (exfalso; exact h2 ⟨rfl, rfl⟩)
    | (norm_num [seqB, F0, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4])

theorem exc_diag : ∀ i : Fin 8, i ≠ 3 → i ≠ 4 →
    chiB (seqA i) (seqA i) = 1 ∧ chiB (seqB i) (seqB i) = 1 ∧ chiB (seqC i) (seqC i) = 1 := by
  intro i
  fin_cases i <;> intro h1 h2 <;>
    first
    | (exfalso; exact h1 rfl)
    | (exfalso; exact h2 rfl)
    | (norm_num [seqA, seqB, seqC, F0, jO, pO, gchi, Pchi, binom4])

/-! ### Mutations and the steps of `prop:blp-natural` -/

/-- **`[O(E − H)] = [π^*O(−1)] + [j_*O_E(−1)]`, `[π^*O(1)] = [O(H − E)] + [j_*O_E]`** (exact
in `H^•(Y)`, from the restriction sequences along `E`); these are the mutations
`L_{j_*O_E(−1)} π^*O(−1) ≅ O(E − H)`, `R_{j_*O_E} π^*O(1) ≅ O(H − E)` of `lem:blp-objects`(2). -/
theorem chLB_E_sub_H : chLB (-1) 1 = pO (-1) + jO (-1) := by
  simp only [pO, jO, chLB_eq]; ext <;> simp <;> norm_num

theorem pO_one_eq : pO 1 = chLB 1 (-1) + jO 0 := by
  simp only [pO, jO, chLB_eq]; ext <;> simp <;> norm_num

/-- **The Euler characteristics of the mutations:** `χ(j_*O_E(−1), π^*O(−1)) = −1`,
`χ(π^*O(1), j_*O_E) = 1`, `χ(j_*O_E(−2), j_*O_E(−1)) = 3`,
`χ(j_*O_E(−2) − 3j_*O_E(−1), π^*O(−1)) = −1`. -/
theorem mutation_chis : chiB (jO (-1)) (pO (-1)) = -1 ∧ chiB (pO 1) (jO 0) = 1 ∧
    chiB (jO (-2)) (jO (-1)) = 3 ∧ chiB (jO (-2) - cst 3 * jO (-1)) (pO (-1)) = -1 := by
  simp only [chiB_sub_left, chiB_cst_mul_left, chi_jO_pO, chi_pO_jO, chi_jO_jO]; norm_num

/-- **The `η₀` step:** on `a j_*O_E(−2) + b π^*O(−1) + c j_*O_E(−1)` the conditions
`χ(−, j_*O_E(−1)) = 0`, `χ(−, π^*O(−1)) = 0` read `3a + c = 0`, `−4a + b − c = 0`, whose
solutions are the multiples of `F₀`. -/
theorem eta0_step (a b c : ℚ) :
    chiB (cst a * jO (-2) + cst b * pO (-1) + cst c * jO (-1)) (jO (-1)) = 3 * a + c ∧
    chiB (cst a * jO (-2) + cst b * pO (-1) + cst c * jO (-1)) (pO (-1)) = -4 * a + b - c ∧
    (3 * a + c = 0 ∧ -4 * a + b - c = 0 ↔
      cst a * jO (-2) + cst b * pO (-1) + cst c * jO (-1) = cst a * F0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [chiB_add_left, chiB_cst_mul_left, chi_jO_jO, pO]
    simp only [chiB_chLB, jO, chiB_sub_right]; simp [gchi, Pchi, binom4]; ring
  · simp only [chiB_add_left, chiB_cst_mul_left, chi_jO_pO]
    simp only [pO, chiB_chLB]; simp [gchi, Pchi, binom4]; ring
  · constructor
    · rintro ⟨h1, h2⟩
      have hc : c = -3 * a := by linarith
      have hb : b = a := by linarith
      subst hc hb
      simp only [F0]; ext <;> simp [jO, pO, chLB_eq] <;> ring
    · intro h
      have hp0 := congrArg BR.p0 h
      have hq0 := congrArg BR.q0 h
      have hp1 := congrArg BR.p1 h
      simp [F0, jO, pO, chLB_eq] at hp0 hq0 hp1
      constructor <;> linarith

/-- **The `ξ₁` and `ξ₂` steps:** `χ(O(E − H), j_*O_E(−1)) = χ(j_*O_E(−1), j_*O_E(−1)) = 1`, so the
class in `⟨O(E − H), j_*O_E(−1)⟩` orthogonal to `j_*O_E(−1)` on the right is `π^*O(−1)`; and
`χ(j_*O_E, O(H − E)) = −1`, `χ(j_*O_E, π^*O(1)) = 0`, so the class in
`⟨O(H − E), j_*O_E⟩` orthogonal to `j_*O_E` on the left is `π^*O(1)`. -/
theorem xi1_step (a c : ℚ) :
    chiB (chLB (-1) 1) (jO (-1)) = 1 ∧ chiB (jO (-1)) (jO (-1)) = 1 ∧
    (chiB (cst a * chLB (-1) 1 + cst c * jO (-1)) (jO (-1)) = 0 →
      cst a * chLB (-1) 1 + cst c * jO (-1) = cst a * pO (-1)) := by
  have h1 : chiB (chLB (-1) 1) (jO (-1)) = 1 := by
    simp only [jO, chiB_sub_right, chiB_chLB]; norm_num [gchi, Pchi, binom4]
  have h2 : chiB (jO (-1)) (jO (-1)) = 1 := by rw [chi_jO_jO]; norm_num
  refine ⟨h1, h2, fun h ↦ ?_⟩
  simp only [chiB_add_left, chiB_cst_mul_left, h1, h2] at h
  have hc : c = -a := by linarith
  subst hc
  rw [chLB_E_sub_H]; ext <;> simp <;> ring

theorem xi2_step (a c : ℚ) :
    chiB (jO 0) (chLB 1 (-1)) = -1 ∧ chiB (jO 0) (pO 1) = 0 ∧
    (chiB (jO 0) (cst a * chLB 1 (-1) + cst c * jO 0) = 0 →
      cst a * chLB 1 (-1) + cst c * jO 0 = cst a * pO 1) := by
  have h1 : chiB (jO 0) (chLB 1 (-1)) = -1 := by
    simp only [jO, chiB_sub_left, chiB_chLB]; norm_num [gchi, Pchi, binom4]
  have h2 : chiB (jO 0) (jO 0) = 1 := by rw [chi_jO_jO]; norm_num
  have h3 : chiB (jO 0) (pO 1) = 0 := by rw [chi_jO_pO]; norm_num
  refine ⟨h1, h3, fun h ↦ ?_⟩
  simp only [chiB_add_right, chiB_cst_mul_right, h1, h2] at h
  have hc : c = a := by linarith
  subst hc
  rw [pO_one_eq]; ext <;> simp <;> ring

/-! ### The rotation symmetry on classes (`lem:blp-z3`, `lem:blp-zero`) -/

/-- **`− ⊗ O(−x)` rotates the carriers:** `j_*O_E(m) ↦ j_*O_E(m − 1)` and
`O(aH + bE) ↦ O((a − 1)H + (b + 1)E)` (so `O(H − E) ↦ O ↦ O(E − H)` and
`j_*O_E ↦ j_*O_E(−1) ↦ j_*O_E(−2)`, the orbits `ξ₂ → ξ₀ → ξ₁`, `η₁ → η₂ → η₀`). -/
theorem twist_jO (m : ℚ) : chLB (-1) 1 * jO m = jO (m - 1) := by
  simp only [jO, chLB_eq]; ext <;> simp <;> ring

theorem twist_chLB (a b : ℚ) : chLB (-1) 1 * chLB a b = chLB (a - 1) (b + 1) := by
  rw [chLB_mul]; congr 1 <;> ring

/-- **`[π^*G ⊗ O(H − E)] = [π^*(G(1))] − rk(G)[j_*O_E]`** for every class `G` of `X`
(the class identity in the proof of `lem:blp-zero`). -/
theorem twist_pb (c₀ c₁ c₂ c₃ c₄ : ℚ) :
    chLB 1 (-1) * pb c₀ c₁ c₂ c₃ c₄ = pO 1 * pb c₀ c₁ c₂ c₃ c₄ - cst c₀ * jO 0 := by
  simp only [pO, jO, pb, chLB_eq]; ext <;> simp <;> ring

end K3Atoms.BlowupPoint
