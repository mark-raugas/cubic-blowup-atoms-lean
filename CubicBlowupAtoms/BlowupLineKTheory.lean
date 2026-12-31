/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory

/-!
# The line blow-up of a cubic fourfold: K-theory on ambient classes

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the blow-up
`X̃ = Bl_ℓ X → X` of a cubic fourfold `X` along a line `ℓ ⊂ X`, a case not treated in
arXiv:2608.12191: the exact statements of Lemmas `lem:tf-toric` and `lem:bll-objects`, Propositions
`prop:bll-galois` and `prop:bll-natural`, and the symbol part of `lem:bll-H0`.

All Euler pairings are computed by Hirzebruch–Riemann–Roch on ambient classes, in the
cohomology ring of the toric ambient `Y = Bl_ℓ ℙ⁵ ⊃ X̃`, a `ℙ²`-bundle over `ℙ³`:
`R = H^•(Y; ℚ) = ℚ[x, E]/(x⁴, (x + E)²E)`, `x = H − E`, `∫_Y x³E² = 1`, `X̃ ∈ |L|`,
`L = 3x + 2E`. For classes `α, β` restricted from `Y`,
`χ_X̃(α, β) = ∫_Y α^∨ β td(Y) (1 − e^{−L})`, since `td(X̃) = td(Y)|_X̃ · (1 − e^{−L})/L` and
`∫_X̃ = ∫_Y L ·`; `td(Y) = (H/(1 − e^{−H}))² (x/(1 − e^{−x}))⁴ E/(1 − e^{−E})` (toric divisors
`D₀, D₀' ∼ H`, `D₁, …, D₄ ∼ x`, `D_E = E`).

## Main definitions

* `BLR`: the ring `R` (elements `A₀(x) + A₁(x)E + A₂(x)E²`, `deg Aᵢ ≤ 3`), with its `CommRing`
  structure; `BLR.xx`, `BLR.EE`, `BLR.HH`, `BLR.LL`, `BLR.CC` (`c₁ = 3x + E`), `BLR.cst`;
  `intY = ∫_Y`, `intXt = ∫_X̃`; the curve classes `curveE = e`, `curveL = ℓ'`;
* `ser`, `chLB a b = e^{aH + bE}`, `tdY`, `tdL`, `dual`, `chiB` (the HRR pairing of `X̃`);
* `pO k = ch π^*O(k)`, `Phi m k = ch Φ_m(O_ℓ(k))`, `Φ_m(G) = j_*(p^*G ⊗ O_E(m))`;
* `euler`, `UnitUpper`; the collections `orlov`, `phis`, `collA`, `collC`, `collB`, `collB'`;
  `OEH = ch O(E − H)`, `OHE = ch O(H − E)`; `pv` (`π^*` of a class `Σ vₖ O(k)` of `X`; `v₁ = 3λ₂`
  (BLMS `λ₂`) and `Ψv₁` are `K3Atoms.BlowupPoint.v1`, `K3Atoms.BlowupPoint.w1`), `v1twist = v₁(1)`;
* `symb`, `annL0`, `annL1`, `annL2`: the symbols of `n₁`, `ϑ₁n₁`, `ϑ₁²n₁` at `Q = 0`.

## Main results

* Ring and toric model (`lem:tf-toric`): `xx_pow_four`, `HH_sq_mul_EE`, `EE_cube`,
  `EE_pow_five`, `intY_x3E2`, `intY_E5`, `intXt_numbers` (`∫H⁴ = 3`, `∫c₁⁴ = 163`, `∫E⁴ = 1`),
  `intY_mori`,
  `L_mori`, `c1_mori` (`c₁·e = 2`, `c₁·ℓ' = 1`), `c1Y_eq`, `c1_pairing`, `c1_not_three_dvd`
  (no `ℤ/3` grading, unlike `K3Atoms.BlowupPoint.c1_dvd_three`);
* `chLB_eq`, `chLB_mul`, `dual_chLB`, `tdY_eq`, `tdL_eq`;
* `chiB_chLB` (the master formula: `χ(O(aH + bE), O(a'H + b'E))` depends only on
  `(a' − a, b' − b)`), `chi_line` (`χ(O(aH + bE)) = χ_X(O(a)) + b(b − 1)(b − 2)(4a + b + 5)/24`),
  `chi_small`, `chi_vanish` (the correction vanishes for `b ∈ {0, 1, 2}`);
* `orlov_gram`, `orlov_unitUpper`, `phi_table`, `phi_ff` (`Φ_m` is numerically fully faithful
  and `χ(Φ_{m+1}(−), Φ_m(−)) = 0`);
* `gramA`, `gramC`, `gramB`, `gramB'`, `collections_unitUpper` (the four collections of
  `lem:bll-objects`(5) are numerically exceptional);
* `obj_chis` (`lem:bll-objects`(3),(4)), `mut_classes` (`[O(E − H)] = [π^*O(−1)] + [Φ₋₁(O(−1))]`,
  `[O(H − E)] = [π^*O(1)] − [Φ₀(O(1))]`), `phi_twist` (`[Φ_m(O(−1))] + [Φ_m(O(1))] = 2[Φ_m(O)]`),
  `carriers`, `dual_Phi` (`Φ₋₁(O(k))^∨ = −Φ₀(O(−k))` in `K`);
* the linear steps of `prop:bll-galois`(3) (`galois_step`: `b = 0`, `c = a`) and of
  `prop:bll-natural` (`xplus_stepA`, `xplus_stepC`, `sout_stepB'`);
* `chiB_pv` (`π^*` preserves `χ`), `A2_orth` (`π^*v₁`, `π^*Ψv₁` are orthogonal to the seven
  Orlov objects), `chiB_A2` (`χ = −9 · [[2, −1], [−1, 2]]`), `chi_O_lam1_twist`
  (`χ(O_X, v₁(1)) = −9`; cf. `lem:bll-zero`(4), which gives `χ(O_X, λ₁(1)) = 6` for the BLMS `λ₁`);
* the symbol of `n₁` (`lem:bll-H0`(1)): `symb_n1`, `LL_mul_annL` (`−x(x² + 2xE + 4E²)`,
  `2x²E(x + 2E)`, `−4x³E²` annihilate `L`), `mul_LL_eq_zero_iff` (`L·a = 0` iff `a` is in their
  span: `Ann(L)` has dimension `3`).

## Implementation notes

`BLR` stores `a₀, …, a₃, b₀, …, b₃, c₀, …, c₃` for `Σ aᵢxⁱ + Σ bᵢxⁱE + Σ cᵢxⁱE²`; the
multiplication uses `x⁴ = 0` and `E³ = −2xE² − x²E` (from `H²E = 0`), hence `E⁴ = 3x²E² + 2x³E`.
`chiB` ignores the top (degree-5) part of either argument (`chiB_top_left`, `chiB_top_right`).
Classes of objects enter through their defining sequences
(`ch j_*(F|_E) = ch F · (1 − e^{−E})`); that these are the classes of the objects, and the
semiorthogonality of the categories, are not formalized: the Euler matrices are the numerical
shadow of `lem:bll-objects`(5).

## References

* arXiv:2608.12191v4, §`subsec:selection`, eq. `eq:orlov`; Prop. `prop:natural-sod`;
  Lemma `lem:zero-sector`
* [Orlov, *Projective bundles, monoidal transformations, and derived categories of coherent
  sheaves*]
-/

@[expose] public section

namespace K3Atoms.BlowupLine

open Finset

/-- An element `A₀(x) + A₁(x)E + A₂(x)E²` of `H^•(Bl_ℓ ℙ⁵; ℚ) = ℚ[x, E]/(x⁴, (x + E)²E)`,
`x = H − E`: `A₀ = a₀ + a₁x + a₂x² + a₃x³`, `A₁ = b₀ + ⋯ + b₃x³`, `A₂ = c₀ + ⋯ + c₃x³`
(`xⁱEʲ` has degree `i + j`; the point class is `x³E²`). -/
@[ext] structure BLR where
  a0 : ℚ
  a1 : ℚ
  a2 : ℚ
  a3 : ℚ
  b0 : ℚ
  b1 : ℚ
  b2 : ℚ
  b3 : ℚ
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ

namespace BLR

instance : Zero BLR := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One BLR := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add BLR :=
  ⟨fun a b ↦ ⟨a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3, a.b0 + b.b0, a.b1 + b.b1, a.b2 +
      b.b2, a.b3 + b.b3, a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg BLR := ⟨fun a ↦ ⟨-a.a0, -a.a1, -a.a2, -a.a3, -a.b0, -a.b1, -a.b2, -a.b3, -a.c0,
      -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub BLR :=
  ⟨fun a b ↦ ⟨a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3, a.b0 - b.b0, a.b1 - b.b1, a.b2 -
      b.b2, a.b3 - b.b3, a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
instance : NatCast BLR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast BLR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `(A₀ + A₁E + A₂E²)(B₀ + B₁E + B₂E²)` with `E³ = −2xE² − x²E`, `E⁴ = 3x²E² + 2x³E`,
truncated at `x⁴`. -/
instance : Mul BLR := ⟨fun a b ↦
  { a0 := a.a0 * b.a0,
    a1 := a.a0 * b.a1 + a.a1 * b.a0,
    a2 := a.a0 * b.a2 + a.a1 * b.a1 + a.a2 * b.a0,
    a3 := a.a0 * b.a3 + a.a1 * b.a2 + a.a2 * b.a1 + a.a3 * b.a0,
    b0 := a.a0 * b.b0 + a.b0 * b.a0,
    b1 := a.a0 * b.b1 + a.a1 * b.b0 + a.b0 * b.a1 + a.b1 * b.a0,
    b2 := a.a0 * b.b2 + a.a1 * b.b1 + a.a2 * b.b0 + a.b0 * b.a2 + a.b1 * b.a1 + a.b2 * b.a0 -
      (a.b0 * b.c0 + a.c0 * b.b0),
    b3 := a.a0 * b.b3 + a.a1 * b.b2 + a.a2 * b.b1 + a.a3 * b.b0 + a.b0 * b.a3 + a.b1 * b.a2 +
      a.b2 * b.a1 + a.b3 * b.a0 + 2 * (a.c0 * b.c0) -
      (a.b0 * b.c1 + a.b1 * b.c0 + a.c0 * b.b1 + a.c1 * b.b0),
    c0 := a.a0 * b.c0 + a.b0 * b.b0 + a.c0 * b.a0,
    c1 := a.a0 * b.c1 + a.a1 * b.c0 + a.b0 * b.b1 + a.b1 * b.b0 + a.c0 * b.a1 + a.c1 * b.a0 -
      (2 * (a.b0 * b.c0) + 2 * (a.c0 * b.b0)),
    c2 := a.a0 * b.c2 + a.a1 * b.c1 + a.a2 * b.c0 + a.b0 * b.b2 + a.b1 * b.b1 + a.b2 * b.b0 +
      a.c0 * b.a2 + a.c1 * b.a1 + a.c2 * b.a0 + 3 * (a.c0 * b.c0) -
      (2 * (a.b0 * b.c1) + 2 * (a.b1 * b.c0) + 2 * (a.c0 * b.b1) + 2 * (a.c1 * b.b0)),
    c3 := a.a0 * b.c3 + a.a1 * b.c2 + a.a2 * b.c1 + a.a3 * b.c0 + a.b0 * b.b3 + a.b1 * b.b2 +
      a.b2 * b.b1 + a.b3 * b.b0 + a.c0 * b.a3 + a.c1 * b.a2 + a.c2 * b.a1 + a.c3 * b.a0 +
      3 * (a.c0 * b.c1) + 3 * (a.c1 * b.c0) -
      (2 * (a.b0 * b.c2) + 2 * (a.b1 * b.c1) + 2 * (a.b2 * b.c0) + 2 * (a.c0 * b.b2) +
      2 * (a.c1 * b.b1) + 2 * (a.c2 * b.b0)) }⟩

section Proj
variable (a b : BLR) (n : ℕ) (k : ℤ)

@[simp] theorem zero_a0 : (0 : BLR).a0 = 0 := rfl
@[simp] theorem one_a0 : (1 : BLR).a0 = 1 := rfl
@[simp] theorem add_a0 : (a + b).a0 = a.a0 + b.a0 := rfl
@[simp] theorem neg_a0 : (-a).a0 = -a.a0 := rfl
@[simp] theorem sub_a0 : (a - b).a0 = a.a0 - b.a0 := rfl
@[simp] theorem natCast_a0 : ((n : ℕ) : BLR).a0 = n := rfl
@[simp] theorem intCast_a0 : ((k : ℤ) : BLR).a0 = k := rfl
@[simp] theorem zero_a1 : (0 : BLR).a1 = 0 := rfl
@[simp] theorem one_a1 : (1 : BLR).a1 = 0 := rfl
@[simp] theorem add_a1 : (a + b).a1 = a.a1 + b.a1 := rfl
@[simp] theorem neg_a1 : (-a).a1 = -a.a1 := rfl
@[simp] theorem sub_a1 : (a - b).a1 = a.a1 - b.a1 := rfl
@[simp] theorem natCast_a1 : ((n : ℕ) : BLR).a1 = 0 := rfl
@[simp] theorem intCast_a1 : ((k : ℤ) : BLR).a1 = 0 := rfl
@[simp] theorem zero_a2 : (0 : BLR).a2 = 0 := rfl
@[simp] theorem one_a2 : (1 : BLR).a2 = 0 := rfl
@[simp] theorem add_a2 : (a + b).a2 = a.a2 + b.a2 := rfl
@[simp] theorem neg_a2 : (-a).a2 = -a.a2 := rfl
@[simp] theorem sub_a2 : (a - b).a2 = a.a2 - b.a2 := rfl
@[simp] theorem natCast_a2 : ((n : ℕ) : BLR).a2 = 0 := rfl
@[simp] theorem intCast_a2 : ((k : ℤ) : BLR).a2 = 0 := rfl
@[simp] theorem zero_a3 : (0 : BLR).a3 = 0 := rfl
@[simp] theorem one_a3 : (1 : BLR).a3 = 0 := rfl
@[simp] theorem add_a3 : (a + b).a3 = a.a3 + b.a3 := rfl
@[simp] theorem neg_a3 : (-a).a3 = -a.a3 := rfl
@[simp] theorem sub_a3 : (a - b).a3 = a.a3 - b.a3 := rfl
@[simp] theorem natCast_a3 : ((n : ℕ) : BLR).a3 = 0 := rfl
@[simp] theorem intCast_a3 : ((k : ℤ) : BLR).a3 = 0 := rfl
@[simp] theorem zero_b0 : (0 : BLR).b0 = 0 := rfl
@[simp] theorem one_b0 : (1 : BLR).b0 = 0 := rfl
@[simp] theorem add_b0 : (a + b).b0 = a.b0 + b.b0 := rfl
@[simp] theorem neg_b0 : (-a).b0 = -a.b0 := rfl
@[simp] theorem sub_b0 : (a - b).b0 = a.b0 - b.b0 := rfl
@[simp] theorem natCast_b0 : ((n : ℕ) : BLR).b0 = 0 := rfl
@[simp] theorem intCast_b0 : ((k : ℤ) : BLR).b0 = 0 := rfl
@[simp] theorem zero_b1 : (0 : BLR).b1 = 0 := rfl
@[simp] theorem one_b1 : (1 : BLR).b1 = 0 := rfl
@[simp] theorem add_b1 : (a + b).b1 = a.b1 + b.b1 := rfl
@[simp] theorem neg_b1 : (-a).b1 = -a.b1 := rfl
@[simp] theorem sub_b1 : (a - b).b1 = a.b1 - b.b1 := rfl
@[simp] theorem natCast_b1 : ((n : ℕ) : BLR).b1 = 0 := rfl
@[simp] theorem intCast_b1 : ((k : ℤ) : BLR).b1 = 0 := rfl
@[simp] theorem zero_b2 : (0 : BLR).b2 = 0 := rfl
@[simp] theorem one_b2 : (1 : BLR).b2 = 0 := rfl
@[simp] theorem add_b2 : (a + b).b2 = a.b2 + b.b2 := rfl
@[simp] theorem neg_b2 : (-a).b2 = -a.b2 := rfl
@[simp] theorem sub_b2 : (a - b).b2 = a.b2 - b.b2 := rfl
@[simp] theorem natCast_b2 : ((n : ℕ) : BLR).b2 = 0 := rfl
@[simp] theorem intCast_b2 : ((k : ℤ) : BLR).b2 = 0 := rfl
@[simp] theorem zero_b3 : (0 : BLR).b3 = 0 := rfl
@[simp] theorem one_b3 : (1 : BLR).b3 = 0 := rfl
@[simp] theorem add_b3 : (a + b).b3 = a.b3 + b.b3 := rfl
@[simp] theorem neg_b3 : (-a).b3 = -a.b3 := rfl
@[simp] theorem sub_b3 : (a - b).b3 = a.b3 - b.b3 := rfl
@[simp] theorem natCast_b3 : ((n : ℕ) : BLR).b3 = 0 := rfl
@[simp] theorem intCast_b3 : ((k : ℤ) : BLR).b3 = 0 := rfl
@[simp] theorem zero_c0 : (0 : BLR).c0 = 0 := rfl
@[simp] theorem one_c0 : (1 : BLR).c0 = 0 := rfl
@[simp] theorem add_c0 : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem neg_c0 : (-a).c0 = -a.c0 := rfl
@[simp] theorem sub_c0 : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem natCast_c0 : ((n : ℕ) : BLR).c0 = 0 := rfl
@[simp] theorem intCast_c0 : ((k : ℤ) : BLR).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : BLR).c1 = 0 := rfl
@[simp] theorem one_c1 : (1 : BLR).c1 = 0 := rfl
@[simp] theorem add_c1 : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem neg_c1 : (-a).c1 = -a.c1 := rfl
@[simp] theorem sub_c1 : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem natCast_c1 : ((n : ℕ) : BLR).c1 = 0 := rfl
@[simp] theorem intCast_c1 : ((k : ℤ) : BLR).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : BLR).c2 = 0 := rfl
@[simp] theorem one_c2 : (1 : BLR).c2 = 0 := rfl
@[simp] theorem add_c2 : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem neg_c2 : (-a).c2 = -a.c2 := rfl
@[simp] theorem sub_c2 : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem natCast_c2 : ((n : ℕ) : BLR).c2 = 0 := rfl
@[simp] theorem intCast_c2 : ((k : ℤ) : BLR).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : BLR).c3 = 0 := rfl
@[simp] theorem one_c3 : (1 : BLR).c3 = 0 := rfl
@[simp] theorem add_c3 : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem neg_c3 : (-a).c3 = -a.c3 := rfl
@[simp] theorem sub_c3 : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem natCast_c3 : ((n : ℕ) : BLR).c3 = 0 := rfl
@[simp] theorem intCast_c3 : ((k : ℤ) : BLR).c3 = 0 := rfl
@[simp] theorem mul_a0 : (a * b).a0 =
    a.a0 * b.a0 := rfl
@[simp] theorem mul_a1 : (a * b).a1 =
    a.a0 * b.a1 + a.a1 * b.a0 := rfl
@[simp] theorem mul_a2 : (a * b).a2 =
    a.a0 * b.a2 + a.a1 * b.a1 + a.a2 * b.a0 := rfl
@[simp] theorem mul_a3 : (a * b).a3 =
    a.a0 * b.a3 + a.a1 * b.a2 + a.a2 * b.a1 + a.a3 * b.a0 := rfl
@[simp] theorem mul_b0 : (a * b).b0 =
    a.a0 * b.b0 + a.b0 * b.a0 := rfl
@[simp] theorem mul_b1 : (a * b).b1 =
    a.a0 * b.b1 + a.a1 * b.b0 + a.b0 * b.a1 + a.b1 * b.a0 := rfl
@[simp] theorem mul_b2 : (a * b).b2 =
    a.a0 * b.b2 + a.a1 * b.b1 + a.a2 * b.b0 + a.b0 * b.a2 + a.b1 * b.a1 + a.b2 * b.a0 -
      (a.b0 * b.c0 + a.c0 * b.b0) := rfl
@[simp] theorem mul_b3 : (a * b).b3 =
    a.a0 * b.b3 + a.a1 * b.b2 + a.a2 * b.b1 + a.a3 * b.b0 + a.b0 * b.a3 + a.b1 * b.a2 +
      a.b2 * b.a1 + a.b3 * b.a0 + 2 * (a.c0 * b.c0) -
      (a.b0 * b.c1 + a.b1 * b.c0 + a.c0 * b.b1 + a.c1 * b.b0) := rfl
@[simp] theorem mul_c0 : (a * b).c0 =
    a.a0 * b.c0 + a.b0 * b.b0 + a.c0 * b.a0 := rfl
@[simp] theorem mul_c1 : (a * b).c1 =
    a.a0 * b.c1 + a.a1 * b.c0 + a.b0 * b.b1 + a.b1 * b.b0 + a.c0 * b.a1 + a.c1 * b.a0 -
      (2 * (a.b0 * b.c0) + 2 * (a.c0 * b.b0)) := rfl
@[simp] theorem mul_c2 : (a * b).c2 =
    a.a0 * b.c2 + a.a1 * b.c1 + a.a2 * b.c0 + a.b0 * b.b2 + a.b1 * b.b1 + a.b2 * b.b0 +
      a.c0 * b.a2 + a.c1 * b.a1 + a.c2 * b.a0 + 3 * (a.c0 * b.c0) -
      (2 * (a.b0 * b.c1) + 2 * (a.b1 * b.c0) + 2 * (a.c0 * b.b1) + 2 * (a.c1 * b.b0)) := rfl
@[simp] theorem mul_c3 : (a * b).c3 =
    a.a0 * b.c3 + a.a1 * b.c2 + a.a2 * b.c1 + a.a3 * b.c0 + a.b0 * b.b3 + a.b1 * b.b2 +
      a.b2 * b.b1 + a.b3 * b.b0 + a.c0 * b.a3 + a.c1 * b.a2 + a.c2 * b.a1 + a.c3 * b.a0 +
      3 * (a.c0 * b.c1) + 3 * (a.c1 * b.c0) -
      (2 * (a.b0 * b.c2) + 2 * (a.b1 * b.c1) + 2 * (a.b2 * b.c0) + 2 * (a.c0 * b.b2) +
      2 * (a.c1 * b.b1) + 2 * (a.c2 * b.b0)) := rfl

end Proj


protected theorem add_assoc' (a b c : BLR) : a + b + c = a + (b + c) := by
  ext <;> simp <;> ring
protected theorem add_comm' (a b : BLR) : a + b = b + a := by ext <;> simp <;> ring
set_option maxHeartbeats 1000000 in
protected theorem mul_assoc' (a b c : BLR) : a * b * c = a * (b * c) := by
  ext <;> simp <;> ring
protected theorem left_distrib' (a b c : BLR) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> ring
protected theorem right_distrib' (a b c : BLR) : (a + b) * c = a * c + b * c := by
  ext <;> simp <;> ring
protected theorem mul_comm' (a b : BLR) : a * b = b * a := by ext <;> simp <;> ring
protected theorem one_mul' (a : BLR) : 1 * a = a := by ext <;> simp
protected theorem mul_one' (a : BLR) : a * 1 = a := by ext <;> simp
protected theorem zero_mul' (a : BLR) : 0 * a = 0 := by ext <;> simp
protected theorem mul_zero' (a : BLR) : a * 0 = 0 := by ext <;> simp
protected theorem sub_eq_add_neg' (a b : BLR) : a - b = a + -b := by ext <;> simp <;> ring

instance : CommRing BLR where
  add_assoc := BLR.add_assoc'
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm := BLR.add_comm'
  mul_assoc := BLR.mul_assoc'
  one_mul := BLR.one_mul'
  mul_one := BLR.mul_one'
  zero_mul := BLR.zero_mul'
  mul_zero := BLR.mul_zero'
  left_distrib := BLR.left_distrib'
  right_distrib := BLR.right_distrib'
  mul_comm := BLR.mul_comm'
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  npow := npowRec
  sub_eq_add_neg := BLR.sub_eq_add_neg'
  neg_add_cancel _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

/-- The constant `c`. -/
def cst (c : ℚ) : BLR := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `x = H − E`, the pull-back of the hyperplane class of `ℙ³` under the projection from `ℓ`. -/
def xx : BLR := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The exceptional divisor `E`. -/
def EE : BLR := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
/-- The hyperplane class `H = x + E`. -/
def HH : BLR := xx + EE
/-- `L = 3H − E = 3x + 2E`, the class of `X̃ ⊂ Y`. -/
def LL : BLR := cst 3 * xx + cst 2 * EE
/-- `3x + E = 3H − 2E`, whose restriction to `X̃` is `c₁(X̃)`. -/
def CC : BLR := cst 3 * xx + EE

@[simp] theorem cst_a0 (c : ℚ) : (cst c).a0 = c := rfl
@[simp] theorem cst_a1 (c : ℚ) : (cst c).a1 = 0 := rfl
@[simp] theorem cst_a2 (c : ℚ) : (cst c).a2 = 0 := rfl
@[simp] theorem cst_a3 (c : ℚ) : (cst c).a3 = 0 := rfl
@[simp] theorem cst_b0 (c : ℚ) : (cst c).b0 = 0 := rfl
@[simp] theorem cst_b1 (c : ℚ) : (cst c).b1 = 0 := rfl
@[simp] theorem cst_b2 (c : ℚ) : (cst c).b2 = 0 := rfl
@[simp] theorem cst_b3 (c : ℚ) : (cst c).b3 = 0 := rfl
@[simp] theorem cst_c0 (c : ℚ) : (cst c).c0 = 0 := rfl
@[simp] theorem cst_c1 (c : ℚ) : (cst c).c1 = 0 := rfl
@[simp] theorem cst_c2 (c : ℚ) : (cst c).c2 = 0 := rfl
@[simp] theorem cst_c3 (c : ℚ) : (cst c).c3 = 0 := rfl
theorem cst_mul (c : ℚ) (a : BLR) :
    cst c * a = ⟨c * a.a0, c * a.a1, c * a.a2, c * a.a3, c * a.b0, c * a.b1, c * a.b2, c * a.b3,
      c * a.c0, c * a.c1, c * a.c2, c * a.c3⟩ := by
  ext <;> simp [cst]

end BLR

open BLR

/-- `∫_Y`: the coefficient of the point class `x³E²`. -/
def intY (a : BLR) : ℚ := a.c3

/-- `∫_X̃ a = ∫_Y L · a`. -/
def intXt (a : BLR) : ℚ := intY (LL * a)

/-! ### The ring and the toric model (`lem:tf-toric`) -/

/-- **`x⁴ = 0`, `H²E = 0`, `E³ = −2xE² − x²E` in `H^•(Y)`.** -/
theorem xx_pow_four : xx ^ 4 = 0 := by ext <;> simp [pow_succ, xx]

theorem HH_sq_mul_EE : HH ^ 2 * EE = 0 := by ext <;> norm_num [pow_succ, HH, xx, EE]

theorem EE_cube : EE ^ 3 = -(cst 2 * xx * EE ^ 2) - xx ^ 2 * EE := by
  ext <;> simp [pow_succ, xx, EE]

/-- **`E⁵ = −4x³E²`:** so `x³E² = −E⁵/4`. -/
theorem EE_pow_five : EE ^ 5 = cst (-4) * (xx ^ 3 * EE ^ 2) := by
  ext <;> norm_num [pow_succ, xx, EE]

/-- **`∫_Y x³E² = 1`, `∫_Y H⁵ = 1`, `∫_Y E⁵ = −4`.** -/
theorem intY_x3E2 : intY (xx ^ 3 * EE ^ 2) = 1 ∧ intY (HH ^ 5) = 1 := by
  constructor <;> norm_num [intY, pow_succ, HH, xx, EE]

theorem intY_E5 : intY (EE ^ 5) = -4 := by norm_num [intY, pow_succ, EE]

/-- **`∫_X̃ H⁴ = 3`, `∫_X̃ c₁⁴ = 163`, `∫_X̃ E⁴ = 1`.** -/
theorem intXt_numbers : intXt (HH ^ 4) = 3 ∧ intXt (CC ^ 4) = 163 ∧ intXt (EE ^ 4) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [intXt, intY, pow_succ, HH, LL, CC, xx, EE]

/-- The class `e = x²EH` of a fibre line of `E_Y → ℓ` and the class `ℓ' = x³E` of the strict
transform of a line meeting `ℓ`. -/
def curveE : BLR := xx ^ 2 * EE * HH
def curveL : BLR := xx ^ 3 * EE

/-- **Mori-cone numbers:** `x·e = 1`, `x·ℓ' = 0`, `H·e = 0`, `H·ℓ' = 1`, `E·e = −1`,
`E·ℓ' = 1`. -/
theorem intY_mori :
    intY (xx * curveE) = 1 ∧ intY (xx * curveL) = 0 ∧ intY (HH * curveE) = 0 ∧
      intY (HH * curveL) = 1 ∧ intY (EE * curveE) = -1 ∧ intY (EE * curveL) = 1 := by
  norm_num [intY, curveE, curveL, pow_succ, HH, xx, EE]

/-- **`L` is ample on `Y`:** `L·e = 1`, `L·ℓ' = 2`. -/
theorem L_mori : intY (LL * curveE) = 1 ∧ intY (LL * curveL) = 2 := by
  norm_num [intY, curveE, curveL, pow_succ, LL, HH, xx, EE]

/-- **`c₁(Y) = 2H + 4x + E = 6H − 3E`, `c₁(Y) − L = 3x + E`, and `c₁(X̃) = (3x + E)|_X̃` has
`c₁·e = 2`, `c₁·ℓ' = 1`** (`X̃` is Fano of index `1`; `c₁(Y)·e = c₁(Y)·ℓ' = 3`). -/
theorem c1Y_eq : cst 2 * HH + cst 4 * xx + EE = cst 6 * HH - cst 3 * EE ∧
    cst 6 * HH - cst 3 * EE - LL = CC := by
  constructor <;> ext <;> simp [HH, LL, CC, xx, EE] <;> norm_num

theorem c1_mori : intY (CC * curveE) = 2 ∧ intY (CC * curveL) = 1 ∧
    intY ((cst 6 * HH - cst 3 * EE) * curveE) = 3 ∧
    intY ((cst 6 * HH - cst 3 * EE) * curveL) = 3 := by
  norm_num [intY, curveE, curveL, pow_succ, CC, HH, xx, EE]

/-- **`c₁(X̃)·(d₁e + d₂ℓ') = 2d₁ + d₂`.** -/
theorem c1_pairing (d₁ d₂ : ℚ) :
    intY (CC * (cst d₁ * curveE + cst d₂ * curveL)) = 2 * d₁ + d₂ := by
  simp [intY, curveE, curveL, pow_succ, CC, HH, xx, EE]; ring

/-- **No `ℤ/3` grading:** `gcd(c₁·e, c₁·ℓ') = gcd(2, 1) = 1`, so `c₁·β` takes every positive integer
value on effective classes `β ≠ 0`; the point case's `c₁·β ∈ 3ℤ`
(`K3Atoms.BlowupPoint.c1_dvd_three`) has no analogue. -/
theorem c1_not_three_dvd : Int.gcd 2 1 = 1 ∧ ¬ (3 : ℤ) ∣ 1 := by decide

/-! ### Exponentials and Todd classes -/

/-- `f(D) = Σ_{k ≤ 5} f_k D^k` (enough: `D^6 = 0` if `D` has no constant term). -/
def ser (f : ℕ → ℚ) (D : BLR) : BLR := ∑ k ∈ range 6, cst (f k) * D ^ k

/-- `ch O(aH + bE) = e^{aH + bE}`. -/
def chLB (a b : ℚ) : BLR := ser BlowupPoint.expS (cst a * HH + cst b * EE)

/-- **`e^{aH + bE}` in coordinates.** -/
theorem chLB_eq (a b : ℚ) : chLB a b = ⟨1, a, a ^ 2 / 2, a ^ 3 / 6,
    a + b, a * (a + b), (a + b) * (2 * a ^ 2 - 2 * a * b - b ^ 2) / 6,
    (a + b) * (a ^ 3 - a ^ 2 * b + a * b ^ 2 + b ^ 3) / 12,
    (a + b) ^ 2 / 2, (a - 2 * b) * (a + b) ^ 2 / 6,
    (a + b) ^ 2 * (a ^ 2 - 2 * a * b + 3 * b ^ 2) / 24,
    (a + b) ^ 2 * (a ^ 3 - 2 * a ^ 2 * b + 3 * a * b ^ 2 - 4 * b ^ 3) / 120⟩ := by
  ext <;> simp [chLB, ser, sum_range_succ, pow_succ, HH, xx, EE, BlowupPoint.expS,
    Nat.factorial] <;> ring

/-- **`e^D e^{D'} = e^{D + D'}`.** -/
theorem chLB_mul (a b a' b' : ℚ) : chLB a b * chLB a' b' = chLB (a + a') (b + b') := by
  simp only [chLB_eq]; ext <;> simp <;> ring

theorem chLB_zero : chLB 0 0 = 1 := by rw [chLB_eq]; ext <;> simp

/-- The toric Todd class `td(Y) = (H/(1 − e^{−H}))² (x/(1 − e^{−x}))⁴ E/(1 − e^{−E})`. -/
def tdY : BLR :=
  ser KrzSelection.toddSeries HH ^ 2 * ser KrzSelection.toddSeries xx ^ 4 *
    ser KrzSelection.toddSeries EE

/-- `td(Y) (1 − e^{−L})`: the integrand of HRR on `X̃`, pushed to `Y`. -/
def tdL : BLR := tdY * (1 - ser BlowupPoint.expS (-LL))

theorem todd_HH : ser KrzSelection.toddSeries HH =
    ⟨1, 1 / 2, 1 / 12, 0, 1 / 2, 1 / 6, 0, -1 / 360, 1 / 12, 0, -1 / 720, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, HH, xx, EE, KrzSelection.toddSeries] <;> norm_num

theorem todd_xx : ser KrzSelection.toddSeries xx =
    ⟨1, 1 / 2, 1 / 12, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, xx, KrzSelection.toddSeries]

theorem todd_EE : ser KrzSelection.toddSeries EE =
    ⟨1, 0, 0, 0, 1 / 2, 0, 0, -1 / 360, 1 / 12, 0, -1 / 240, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, EE, KrzSelection.toddSeries] <;> norm_num

theorem exp_negLL : ser BlowupPoint.expS (-LL) =
    ⟨1, -3, 9 / 2, -9 / 2, -2, 6, -23 / 3, 19 / 3, 2, -10 / 3, 3, -29 / 15⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, LL, xx, EE, BlowupPoint.expS,
    Nat.factorial] <;> norm_num

/-- **The Todd class of `Y`.** -/
theorem tdY_eq :
    tdY = ⟨1, 3, 17 / 4, 15 / 4, 3 / 2, 13 / 3, 11 / 2, 247 / 60, 1, 2, 11 / 6, 1⟩ := by
  rw [tdY, todd_HH, todd_xx, todd_EE]
  ext <;> simp [pow_succ] <;> norm_num

theorem tdL_eq : tdL = ⟨0, 3, 9 / 2, 15 / 4, 2, 9 / 2, 65 / 12, 49 / 12, 1, 2, 11 / 6, 1⟩ := by
  rw [tdL, tdY_eq, exp_negLL]
  ext <;> simp <;> norm_num

/-- `ch(F^∨)`: `(−1)^{deg}` on each graded piece. -/
def dual (a : BLR) : BLR :=
  ⟨a.a0, -a.a1, a.a2, -a.a3, -a.b0, a.b1, -a.b2, a.b3, a.c0, -a.c1, a.c2, -a.c3⟩

theorem dual_chLB (a b : ℚ) : dual (chLB a b) = chLB (-a) (-b) := by
  simp only [chLB_eq, dual]; ext <;> simp only <;> ring

/-- HRR on `X̃`: `χ(α, β) = ∫_X̃ α^∨ β td(X̃) = ∫_Y α^∨ β td(Y)(1 − e^{−L})`. -/
def chiB (a b : BLR) : ℚ := intY (dual a * b * tdL)

/-! ### Bilinearity -/

@[simp] theorem dual_add (a b : BLR) : dual (a + b) = dual a + dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_sub (a b : BLR) : dual (a - b) = dual a - dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_cst_mul (c : ℚ) (a : BLR) : dual (cst c * a) = cst c * dual a := by
  ext <;> simp [dual]

@[simp] theorem chiB_add_left (a b y : BLR) : chiB (a + b) y = chiB a y + chiB b y := by
  simp only [chiB, dual_add, add_mul, intY, add_c3]
@[simp] theorem chiB_add_right (a b y : BLR) : chiB y (a + b) = chiB y a + chiB y b := by
  simp only [chiB, mul_add, add_mul, intY, add_c3]
@[simp] theorem chiB_sub_left (a b y : BLR) : chiB (a - b) y = chiB a y - chiB b y := by
  simp only [chiB, dual_sub, sub_mul, intY, sub_c3]
@[simp] theorem chiB_sub_right (a b y : BLR) : chiB y (a - b) = chiB y a - chiB y b := by
  simp only [chiB, mul_sub, sub_mul, intY, sub_c3]
@[simp] theorem chiB_cst_mul_left (c : ℚ) (a y : BLR) : chiB (cst c * a) y = c * chiB a y := by
  simp only [chiB, dual_cst_mul, intY]
  rw [show cst c * dual a * y * tdL = cst c * (dual a * y * tdL) by ring, cst_mul]
@[simp] theorem chiB_cst_mul_right (c : ℚ) (a y : BLR) : chiB y (cst c * a) = c * chiB y a := by
  simp only [chiB, intY]
  rw [show dual y * (cst c * a) * tdL = cst c * (dual y * a * tdL) by ring, cst_mul]
@[simp] theorem chiB_neg_left (a y : BLR) : chiB (-a) y = -chiB a y := by
  rw [show -a = cst (-1) * a by ext <;> simp, chiB_cst_mul_left]; ring
@[simp] theorem chiB_neg_right (a y : BLR) : chiB y (-a) = -chiB y a := by
  rw [show -a = cst (-1) * a by ext <;> simp, chiB_cst_mul_right]; ring

/-- `χ` only sees the part of degree `≤ 4` of either argument, as `∫_X̃` does. -/
theorem chiB_top_left (c : ℚ) (y : BLR) : chiB (cst c * (xx ^ 3 * EE ^ 2)) y = 0 := by
  simp [chiB, intY, tdL_eq, dual, pow_succ, xx, EE]
theorem chiB_top_right (c : ℚ) (y : BLR) : chiB y (cst c * (xx ^ 3 * EE ^ 2)) = 0 := by
  simp [chiB, intY, tdL_eq, dual, pow_succ, xx, EE]

/-! ### The master formula -/

/-- The correction `b(b − 1)(b − 2)(4a + b + 5)/24` of `χ_X̃(O(aH + bE))` against
`χ_X(O(a))`. -/
def corr (a b : ℚ) : ℚ := b * (b - 1) * (b - 2) * (4 * a + b + 5) / 24

/-- `χ_X̃(O(aH + bE)) = χ_X(O(a)) + b(b − 1)(b − 2)(4a + b + 5)/24`, with
`χ_X(O(n)) = K3Atoms.BlowupPoint.Pchi n = C(n + 5, 5) − C(n + 2, 5)`. -/
def gchi (a b : ℚ) : ℚ := BlowupPoint.Pchi a + corr a b

/-- **The master formula:** `χ_X̃(O(aH + bE), O(a'H + b'E)) = gchi (a' − a) (b' − b)`, by HRR on
`Y`. -/
@[simp] theorem chiB_chLB (a b a' b' : ℚ) :
    chiB (chLB a b) (chLB a' b') = gchi (a' - a) (b' - b) := by
  simp only [chiB, intY, tdL_eq, chLB_eq, dual, gchi, BlowupPoint.Pchi, corr]
  simp
  ring

/-- **`χ_X̃(O(aH + bE)) = χ_X(O(a)) + b(b − 1)(b − 2)(4a + b + 5)/24`**, `χ(O) = 1`,
`χ(O(H)) = 6`, `χ(O(−E)) = 0`. -/
theorem chi_line (a b : ℚ) : chiB 1 (chLB a b) = BlowupPoint.Pchi a + corr a b := by
  rw [← chLB_zero, chiB_chLB]; simp [gchi]

theorem chi_small : chiB 1 1 = 1 ∧ chiB 1 (chLB 1 0) = 6 ∧ chiB 1 (chLB 0 (-1)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← chLB_zero, chiB_chLB]; norm_num [gchi, BlowupPoint.Pchi, corr]
  · rw [chi_line]; norm_num [BlowupPoint.Pchi, corr]
  · rw [chi_line]; norm_num [BlowupPoint.Pchi, corr]

/-- **The correction vanishes for `b ∈ {0, 1, 2}`**, consistent with `π_*O(kE) = O` for
`0 ≤ k ≤ 2` (the codimension of `ℓ` is `3`). -/
theorem chi_vanish (a : ℚ) : ∀ b ∈ ({0, 1, 2} : Finset ℚ),
    chiB 1 (chLB a b) = BlowupPoint.Pchi a := by
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rw [chi_line]
  rcases hb with rfl | rfl | rfl <;> simp [corr]

/-! ### Classes on `X̃` -/

/-- `ch π^*O_X(k) = e^{kH}`. -/
def pO (k : ℚ) : BLR := chLB k 0

/-- `ch Φ_m(O_ℓ(k)) = e^{kH}(e^{−mE} − e^{−(m+1)E})`, from
`0 → O(kH − (m + 1)E) → O(kH − mE) → j_*(p^*O(k) ⊗ O_E(m)) → 0` (`O_E(1) = O(−E)|_E`,
`H|_E = p^*O_ℓ(1)`). -/
def Phi (m k : ℚ) : BLR := chLB k (-m) - chLB k (-m - 1)

/-- **`Φ_m` is numerically fully faithful:** `χ(Φ_m(O(k)), Φ_m(O(k'))) = k' − k + 1 =
χ_{ℙ¹}(O(k), O(k'))`; and `χ(Φ_{m+1}(O(k)), Φ_m(O(k'))) = 0`. -/
theorem phi_ff (m k k' : ℚ) : chiB (Phi m k) (Phi m k') = k' - k + 1 ∧
    chiB (Phi (m + 1) k) (Phi m k') = 0 := by
  constructor <;>
  · simp only [Phi, chiB_sub_left, chiB_sub_right, chiB_chLB, gchi, corr]
    ring

/-! ### The Orlov collection and the `Φ`-table (`lem:bll-objects`(1)) -/

/-- **`Φ_m(O(k))` is linear in `k`:** `[Φ_m(O(−1))] + [Φ_m(O(1))] = 2[Φ_m(O)]` (`H²E = 0`). -/
theorem phi_twist (m : ℚ) : Phi m (-1) + Phi m 1 = cst 2 * Phi m 0 := by
  simp only [Phi, chLB_eq]; ext <;> simp [cst] <;> ring

/-- The upper unitriangular `n × n` matrices. -/
def UnitUpper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0

/-- The Euler matrix `(χ(Eᵢ, Eⱼ))ᵢⱼ` of a sequence of classes. -/
def euler {n : ℕ} (c : Fin n → BLR) : Matrix (Fin n) (Fin n) ℚ := fun i j ↦ chiB (c i) (c j)

/-- Orlov's collection `O, π^*O(1), π^*O(2), Φ₀(O), Φ₀(O(1)), Φ₁(O), Φ₁(O(1))`. -/
def orlov : Fin 7 → BLR := ![pO 0, pO 1, pO 2, Phi 0 0, Phi 0 1, Phi 1 0, Phi 1 1]

/-- **The Orlov Gram matrix.** -/
theorem orlov_gram : euler orlov = !![1, 6, 21, 1, 2, 2, 5; 0, 1, 6, 0, 1, -1, 2;
    0, 0, 1, -1, 0, -4, -1; 0, 0, 0, 1, 2, 1, 3; 0, 0, 0, 0, 1, -1, 1; 0, 0, 0, 0, 0, 1, 2;
    0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, orlov, pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

theorem unitUpper_of {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℚ} (h : M = N) (hN : UnitUpper N) :
    UnitUpper M := h ▸ hN

/-- **The Orlov collection is numerically exceptional.** -/
theorem orlov_unitUpper : UnitUpper (euler orlov) := by
  refine unitUpper_of orlov_gram ⟨?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

/-- `Φ₋₁(O(−1)), Φ₋₁(O), Φ₋₁(O(1)), Φ₀(O(−1)), Φ₀(O), Φ₀(O(1))`. -/
def phis : Fin 6 → BLR := ![Phi (-1) (-1), Phi (-1) 0, Phi (-1) 1, Phi 0 (-1), Phi 0 0, Phi 0 1]

/-- **The `Φ`-table**; in particular `χ(Φ₋₁(O(−1)), Φ₋₁(O)) = 2` (the Stokes multiplier of
regime `B'`) and `χ(Φ₋₁(O), Φ₋₁(O(−1))) = 0`. -/
theorem phi_table : euler phis = !![1, 2, 3, 1, 3, 5; 0, 1, 2, -1, 1, 3; -1, 0, 1, -3, -1, 1;
    0, 0, 0, 1, 2, 3; 0, 0, 0, 0, 1, 2; 0, 0, 0, -1, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, phis, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-! ### The four natural collections (`lem:bll-objects`(5)) -/

/-- `ch O(E − H)` and `ch O(H − E)`. -/
def OEH : BLR := chLB (-1) 1
def OHE : BLR := chLB 1 (-1)

/-- The exceptional objects of `𝔻^A = ⟨Φ₋₁(−1), Φ₋₁(0), π^*O(−1), π^*A_X, O, π^*O(1), Φ₀(0),
Φ₀(1)⟩`, read from the left. -/
def collA : Fin 7 → BLR :=
  ![Phi (-1) (-1), Phi (-1) 0, pO (-1), pO 0, pO 1, Phi 0 0, Phi 0 1]
/-- `𝔻^C = ⟨Φ₋₁(−1), π^*O(−1), Φ₋₁(0), π^*A_X, O, Φ₀(0), π^*O(1), Φ₀(1)⟩`. -/
def collC : Fin 7 → BLR :=
  ![Phi (-1) (-1), pO (-1), Phi (-1) 0, pO 0, Phi 0 0, pO 1, Phi 0 1]
/-- `𝔻^B = ⟨O(E − H), Φ₋₁(−1), Φ₋₁(0), π^*A_X, O, Φ₀(0), Φ₀(1), O(H − E)⟩`. -/
def collB : Fin 7 → BLR := ![OEH, Phi (-1) (-1), Phi (-1) 0, pO 0, Phi 0 0, Phi 0 1, OHE]
/-- `𝔻^{B'} = ⟨O(E − H), Φ₋₁(0), Φ₋₁(1), π^*A_X, O, Φ₀(−1), Φ₀(0), O(H − E)⟩`. -/
def collB' : Fin 7 → BLR := ![OEH, Phi (-1) 0, Phi (-1) 1, pO 0, Phi 0 (-1), Phi 0 0, OHE]

/-- **The Euler matrix of `𝔻^A`.** -/
theorem gramA : euler collA = !![1, 2, -1, -2, -3, 3, 5; 0, 1, 0, -1, -2, 1, 3;
    0, 0, 1, 6, 21, 2, 3; 0, 0, 0, 1, 6, 1, 2; 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 1, 2;
    0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, collA, pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-- **The Euler matrix of `𝔻^C`.** -/
theorem gramC : euler collC = !![1, -1, 2, -2, 3, -3, 5; 0, 1, 0, 6, 2, 21, 3;
    0, 0, 1, -1, 1, -2, 3; 0, 0, 0, 1, 1, 6, 2; 0, 0, 0, 0, 1, 0, 2; 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, collC, pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-- **The Euler matrix of `𝔻^B`.** -/
theorem gramB : euler collB = !![1, 1, 2, 4, 5, 8, 10; 0, 1, 2, -2, 3, 5, -8;
    0, 0, 1, -1, 1, 3, -5; 0, 0, 0, 1, 1, 2, 4; 0, 0, 0, 0, 1, 2, -2; 0, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, collB, OEH, OHE, pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-- **The Euler matrix of `𝔻^{B'}`.** -/
theorem gramB' : euler collB' = !![1, 2, 3, 4, 2, 5, 10; 0, 1, 2, -1, -1, 1, -5;
    0, 0, 1, 0, -3, -1, -2; 0, 0, 0, 1, 0, 1, 4; 0, 0, 0, 0, 1, 2, -3; 0, 0, 0, 0, 0, 1, -2;
    0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, collB', OEH, OHE, pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-- **The four collections are numerically exceptional:** their Euler matrices are upper
unitriangular. -/
theorem collections_unitUpper : UnitUpper (euler collA) ∧ UnitUpper (euler collC) ∧
    UnitUpper (euler collB) ∧ UnitUpper (euler collB') := by
  refine ⟨unitUpper_of gramA ⟨?_, ?_⟩, unitUpper_of gramC ⟨?_, ?_⟩,
    unitUpper_of gramB ⟨?_, ?_⟩, unitUpper_of gramB' ⟨?_, ?_⟩⟩ <;>
  first
  | (intro i; fin_cases i <;> rfl)
  | (intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide))

/-! ### Mutations and duality (`lem:bll-objects`(2)–(4), `lem:bll-duality`) -/

/-- **The `χ`-values behind `lem:bll-objects`(3),(4):** `χ(Φ₋₁(O(−1)), π^*O(−1)) = −1`
(`RHom = ℂ[−1]`), `χ(Φ₋₁(O), π^*O(−1)) = 0`, `χ(π^*O(1), Φ₀(O)) = 0`, and the Serre-duality
check `χ(Φ₁(O), O) = χ(O, Φ₋₁(O(−3))) = 0`. -/
theorem obj_chis : chiB (Phi (-1) (-1)) (pO (-1)) = -1 ∧ chiB (Phi (-1) 0) (pO (-1)) = 0 ∧
    chiB (pO 1) (Phi 0 0) = 0 ∧ chiB (Phi 1 0) (pO 0) = 0 ∧ chiB (pO 0) (Phi (-1) (-3)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pO, Phi, gchi, BlowupPoint.Pchi, corr] <;> norm_num

/-- **The classes of the mutations:** `[O(E − H)] = [π^*O(−1)] + [Φ₋₁(O(−1))]`,
`[O(H − E)] = [π^*O(1)] − [Φ₀(O(1))]` (exactly, in `H^•(Y)`). -/
theorem mut_classes : OEH = pO (-1) + Phi (-1) (-1) ∧ OHE = pO 1 - Phi 0 1 := by
  constructor <;> simp only [OEH, OHE, pO, Phi, chLB_eq] <;> ext <;> simp

/-- **The derived carriers:** `[O(E − H)] − [Φ₋₁(O(−1))] = [π^*O(−1)]` (regimes `A`, `C`) and
`[Φ₋₁(O(−1))] − 2[Φ₋₁(O)] = −[Φ₋₁(O(1))]` (regime `B'`). -/
theorem carriers : OEH - Phi (-1) (-1) = pO (-1) ∧
    Phi (-1) (-1) - cst 2 * Phi (-1) 0 = -Phi (-1) 1 := by
  constructor
  · rw [mut_classes.1]; ring
  · have h := phi_twist (-1); linear_combination h

/-- **Duality:** `ch(Φ₋₁(O(k))^∨) = −ch Φ₀(O(−k))` (Grothendieck duality
`Φ₋₁(O(k))^∨ ≅ Φ₀(O(−k))[−1]`), `ch(π^*O(k)^∨) = ch π^*O(−k)`, `ch(O(E − H)^∨) = ch O(H − E)`. -/
theorem dual_Phi (k : ℚ) : dual (Phi (-1) k) = -Phi 0 (-k) ∧ dual (pO k) = pO (-k) ∧
    dual OEH = OHE := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Phi, dual_sub, dual_chLB]; norm_num
  · simp only [pO, dual_chLB, neg_zero]
  · simp only [OEH, OHE, dual_chLB]; norm_num

/-! ### The linear steps of `prop:bll-galois`(3) and `prop:bll-natural` -/

/-- **`prop:bll-galois`(3):** on `w = a π^*O(−1) + b Φ₋₁(O) + c Φ₋₁(O(−1))`,
`χ(Φ₋₁(O), w) = b` and `χ(Φ₋₁(O(−1)), w) = −a + 2b + c`; both vanish iff `b = 0`, `c = a`, and
then `w = a [O(E − H)]`. -/
theorem galois_step (a b c : ℚ) :
    chiB (Phi (-1) 0) (cst a * pO (-1) + cst b * Phi (-1) 0 + cst c * Phi (-1) (-1)) = b ∧
    chiB (Phi (-1) (-1)) (cst a * pO (-1) + cst b * Phi (-1) 0 + cst c * Phi (-1) (-1)) =
      -a + 2 * b + c ∧
    (b = 0 ∧ -a + 2 * b + c = 0 ↔ b = 0 ∧ c = a) ∧
    cst a * pO (-1) + cst 0 * Phi (-1) 0 + cst a * Phi (-1) (-1) = cst a * OEH := by
  refine ⟨?_, ?_, ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩, ?_⟩
  · simp [pO, Phi, gchi, BlowupPoint.Pchi, corr]; ring
  · simp [pO, Phi, gchi, BlowupPoint.Pchi, corr]; ring
  · rw [mut_classes.1]; ext <;> simp [cst] <;> ring

/-- **`ξ₊` in regime `A`:** on `w = a O(E − H) + b Φ₋₁(O(−1)) + c Φ₋₁(O)` the conditions
`χ(w, Φ₋₁(O(−1))) = χ(w, Φ₋₁(O)) = 0` read `a + b = 0`, `2a + 2b + c = 0`, with solution line
`(1, −1, 0)`, i.e. `w = a [π^*O(−1)]`. -/
theorem xplus_stepA (a b c : ℚ) :
    chiB (cst a * OEH + cst b * Phi (-1) (-1) + cst c * Phi (-1) 0) (Phi (-1) (-1)) = a + b ∧
    chiB (cst a * OEH + cst b * Phi (-1) (-1) + cst c * Phi (-1) 0) (Phi (-1) 0) =
      2 * a + 2 * b + c ∧
    (a + b = 0 ∧ 2 * a + 2 * b + c = 0 ↔ b = -a ∧ c = 0) ∧
    cst a * OEH + cst (-a) * Phi (-1) (-1) + cst 0 * Phi (-1) 0 = cst a * pO (-1) := by
  refine ⟨?_, ?_, ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩, ?_⟩
  · simp [OEH, Phi, gchi, BlowupPoint.Pchi, corr]; ring
  · simp [OEH, Phi, gchi, BlowupPoint.Pchi, corr]; ring
  · rw [← carriers.1]; ext <;> simp [cst] <;> ring

/-- **`ξ₊` in regime `C`:** `χ(O(E − H) + b Φ₋₁(O(−1)), Φ₋₁(O(−1))) = 1 + b`, so `b = −1` and
the line is `π^*O(−1)`. -/
theorem xplus_stepC (b : ℚ) : chiB (OEH + cst b * Phi (-1) (-1)) (Phi (-1) (-1)) = 1 + b := by
  simp [OEH, Phi, gchi, BlowupPoint.Pchi, corr]; ring

/-- **`η^out_+` in regime `B'`:** `χ(Φ₋₁(O(−1)) + b Φ₋₁(O), Φ₋₁(O)) = 2 + b`, so `b = −2` and the
line is `[Φ₋₁(O(−1)) − 2Φ₋₁(O)] = −[Φ₋₁(O(1))]`; similarly `χ(O(E − H), Φ₋₁(O(−1))) = 1`,
`χ(O(E − H), Φ₋₁(O)) = 2`. -/
theorem sout_stepB' (b : ℚ) : chiB (Phi (-1) (-1) + cst b * Phi (-1) 0) (Phi (-1) 0) = 2 + b ∧
    chiB OEH (Phi (-1) (-1)) = 1 ∧ chiB OEH (Phi (-1) 0) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [OEH, Phi, gchi, BlowupPoint.Pchi, corr] <;> ring_nf

/-! ### The `A₂` block -/

/-- `π^*(Σ vₖ O(k))` on `X̃`. -/
def pv (v : Fin 5 → ℚ) : BLR := ∑ k : Fin 5, cst (v k) * pO k

/-- **`π^*` preserves `χ`:** the pairing of `π^*`-classes on `Bl_ℓ X` agrees with that on
`Bl_p X` (`K3Atoms.BlowupPoint.chiB`), both being `χ_X`. -/
theorem chiB_pv (v w : Fin 5 → ℚ) :
    chiB (pv v) (pv w) = BlowupPoint.chiB (BlowupPoint.pv v) (BlowupPoint.pv w) := by
  simp only [pv, BlowupPoint.pv, Fin.sum_univ_five, chiB_add_left, chiB_add_right,
    chiB_cst_mul_left, chiB_cst_mul_right, BlowupPoint.chiB_add_left,
    BlowupPoint.chiB_add_right, BlowupPoint.chiB_cst_mul_left, BlowupPoint.chiB_cst_mul_right,
    pO, BlowupPoint.pO, chiB_chLB, BlowupPoint.chiB_chLB, gchi, BlowupPoint.gchi, corr,
    BlowupPoint.binom4]
  ring

/-- **`π^*v₁`, `π^*Ψv₁` (`v₁ = 3λ₂ = −19O + 15O(1) − 6O(2) + O(3)`, `Ψv₁ = 9O − 19O(1) +
15O(2) − 6O(3) + O(4)`) are right-orthogonal to the seven Orlov objects.** -/
theorem A2_orth (i : Fin 7) :
    chiB (orlov i) (pv BlowupPoint.v1) = 0 ∧ chiB (orlov i) (pv BlowupPoint.w1) = 0 := by
  fin_cases i <;> constructor <;>
    simp [orlov, pv, BlowupPoint.v1, BlowupPoint.w1, Fin.sum_univ_five, pO, Phi, gchi,
      BlowupPoint.Pchi, corr] <;> norm_num

/-- **The `A₂` form:** `χ` on `(π^*v₁, π^*Ψv₁)` is `−9 · [[2, −1], [−1, 2]]`. -/
theorem chiB_A2 : chiB (pv BlowupPoint.v1) (pv BlowupPoint.v1) = -18 ∧
    chiB (pv BlowupPoint.v1) (pv BlowupPoint.w1) = 9 ∧
    chiB (pv BlowupPoint.w1) (pv BlowupPoint.v1) = 9 ∧
    chiB (pv BlowupPoint.w1) (pv BlowupPoint.w1) = -18 := by
  simp only [chiB_pv]; exact BlowupPoint.chiB_A2

/-- `v₁(1) = −19O(1) + 15O(2) − 6O(3) + O(4)`, for `v₁ = 3λ₂` (BLMS `λ₂`). -/
def v1twist : Fin 5 → ℚ := ![0, -19, 15, -6, 1]

/-- **`χ(O_X, v₁(1)) = −9` and `[v₁(1)] = [Ψv₁] + χ(O_X, v₁(1))[O_X]`**, for `v₁ = 3λ₂` (BLMS
`λ₂`), the class `K3Atoms.BlowupPoint.v1`, and `Ψ = L_O ∘ (− ⊗ O(1))` (cf. `lem:bll-zero`(4),
which gives `χ(O_X, λ₁(1)) = 6` for the BLMS `λ₁`). -/
theorem chi_O_lam1_twist : chiB 1 (pv v1twist) = -9 ∧
    pv v1twist = pv BlowupPoint.w1 + cst (chiB 1 (pv v1twist)) * pO 0 := by
  have h : chiB 1 (pv v1twist) = -9 := by
    rw [← chLB_zero]
    simp [pv, v1twist, Fin.sum_univ_five, pO, gchi, BlowupPoint.Pchi, corr]; norm_num
  refine ⟨h, ?_⟩
  rw [h]
  simp only [pv, v1twist, BlowupPoint.w1, Fin.sum_univ_five]
  ext <;> simp [cst] <;> ring

/-! ### The symbol of `n₁` and `Ann(L)` (`lem:bll-H0`(1)) -/

/-- The value of `3T₁³ − 6T₁²T₂ + 4T₁T₂²` (the part of `n₁` at `Q = 0`) at `T₁ = −x`,
`T₂ = −H`. -/
def symb : BLR := cst 3 * (-xx) ^ 3 - cst 6 * (-xx) ^ 2 * (-HH) + cst 4 * (-xx) * (-HH) ^ 2

/-- The three symbols `−x(x² + 2xE + 4E²)`, `2x²E(x + 2E)`, `−4x³E²`. -/
def annL0 : BLR := -(xx * (xx ^ 2 + cst 2 * xx * EE + cst 4 * EE ^ 2))
def annL1 : BLR := cst 2 * xx ^ 2 * EE * (xx + cst 2 * EE)
def annL2 : BLR := cst (-4) * (xx ^ 3 * EE ^ 2)

/-- **The symbols of `n₁`, `ϑ₁n₁`, `ϑ₁²n₁` at `Q = 0`** are `annL0`, `annL1`, `annL2`. -/
theorem symb_n1 : symb = annL0 ∧ -xx * symb = annL1 ∧ (-xx) ^ 2 * symb = annL2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [symb, annL0, annL1, annL2, pow_succ, HH, xx, EE] <;>
    norm_num

/-- **`L · a = 0` iff `a ∈ span(annL0, annL1, annL2)`:** `Ann(L) ⊂ H^•(Y)` has dimension `3`
(`dim L · H^•(Y) = 9`), spanned by the symbols of `n₁`, `ϑ₁n₁`, `ϑ₁²n₁`. -/
theorem mul_LL_eq_zero_iff (a : BLR) :
    LL * a = 0 ↔ ∃ u v w : ℚ, a = cst u * annL0 + cst v * annL1 + cst w * annL2 := by
  constructor
  · intro h
    have e := fun (f : BLR → ℚ) ↦ congrArg f h
    have h1 := e BLR.a1; have h2 := e BLR.a2; have h3 := e BLR.a3; have h4 := e BLR.b0
    have h5 := e BLR.b1; have h6 := e BLR.b2; have h7 := e BLR.b3; have h8 := e BLR.c0
    have h9 := e BLR.c1; have h10 := e BLR.c2; have h11 := e BLR.c3
    simp [LL, cst, xx, EE] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨-a.c1 / 4, a.c2 / 4, -a.c3 / 4, ?_⟩
    ext <;> simp [annL0, annL1, annL2, cst, pow_succ, xx, EE] <;> linarith
  · rintro ⟨u, v, w, rfl⟩
    ext <;> simp [annL0, annL1, annL2, LL, cst, pow_succ, xx, EE] <;> ring

theorem LL_mul_annL : LL * annL0 = 0 ∧ LL * annL1 = 0 ∧ LL * annL2 = 0 :=
  ⟨(mul_LL_eq_zero_iff _).2 ⟨1, 0, 0, by ext <;> simp [cst]⟩,
    (mul_LL_eq_zero_iff _).2 ⟨0, 1, 0, by ext <;> simp [cst]⟩,
    (mul_LL_eq_zero_iff _).2 ⟨0, 0, 1, by ext <;> simp [cst]⟩⟩

end K3Atoms.BlowupLine
