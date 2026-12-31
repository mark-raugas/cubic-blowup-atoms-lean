/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupLineGKZ
public import CubicBlowupAtoms.BlowupLineSpectrum
public import CubicBlowupAtoms.BlowupPlaneSpectrum
public import CubicBlowupAtoms.BlowupPointSpectrum
public import CubicBlowupAtoms.BlowupThreefoldSpectrum
public import CubicBlowupAtoms.BlowupAlgebraCertPoint
public import CubicBlowupAtoms.BlowupAlgebraCertLine

/-!
# Blow-ups of cubics along linear subspaces: one toric family

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", §`sec:tf`: the
unified set-up of the blow-ups `Ṽ = Bl_{ℙᵏ} V` of a smooth cubic `n`-fold `V ⊂ ℙⁿ⁺¹` along a linear
subspace `ℙᵏ ⊂ V`. The ambient space is the toric variety `B = Bl_{ℙᵏ} ℙⁿ⁺¹`, a `ℙᵏ⁺¹`-bundle over
`ℙⁿ⁻ᵏ`, and `Ṽ ∈ |L|`, `L = 3H − E`.

The family is indexed by the two degrees of `c₁(Ṽ)`: `a = c₁·e = n − 1 − k` and `k = c₁·ℓ'`, where
`e` is a line in a fibre of `E → ℙᵏ` and `ℓ'` the strict transform of a line meeting `ℙᵏ`; so
`n = a + k + 1` and no subtraction of natural numbers occurs. The follow-on paper also treats one by
one the five cases with `n ≤ 4`: `(a, k) = (3, 0)` (point of a cubic fourfold), `(2, 1)` (line),
`(1, 2)` (plane), `(2, 0)` (point of a cubic threefold) and `(1, 1)` (line of a cubic threefold).

In the basis `x = H − E`, `E` of `H²(B)`: `H^•(B) = ℚ[x, E]/(x^{a+2}, (x + E)^{k+1}E)`,
`L = 3x + 2E`, `c₁(Ṽ) = (a + k)x + kE`, and the Batyrev relations of the `I`-function are
`x^{a+2} = qEL` and `(x + E)^{k+1}E = sL²`, with `q = Q^e`, `s = Q^{ℓ'}`. The coefficients of the
`I`-function are
`c_{d₁,d₂} = ∏_{j=1}^{d₁+2d₂}(L − j) · ∏_{j=1}^{d₁}(x − j)^{−(a+2)} · ∏_{j=1}^{d₂}(H − j)^{−(k+1)} · φ_E(d₂ − d₁)`.

## Main definitions

* `Allowed a k`; `Div a k`, `chE`, `chL`, `I1` (the toric divisors, their degrees on `e`, `ℓ'`, and
  one part of the nef partition); the classes `clsX`, `clsE`, `clsH`, `clsL`, `c1V`, `c1B` as pairs
  of coordinates in the basis `x, E`, and their degrees `degE`, `degL` on `e`, `ℓ'`;
  `cdeg a k d₁ d₂ = c₁ · d`;
* `dimHB`, `nExc`, `dimAmb`: `dim H^•(B)`, the number of nonzero eigenvalues of `c₁⋆`
  (of `c₁⋆ + 2s` for `k = 1`) and the dimension of the ambient part;
* `L`, `H`, `c1`, `rel1`, `rel2` (the Batyrev relations), `prin1`, `prin2` (the principal symbols
  of the GKZ operators), `P1ops`, `P2ops` (the GKZ operators in the symbol calculus of
  `CubicBlowupAtoms.BlowupAlgebraCert`);
* `Lfac`, `xinv`, `Hinv`, `phiE`, `cI`: the coefficients `c_{d₁,d₂}` in any commutative ring, given
  inverses of `x − j`, `H − j`, `E − j`.

## Main results

* `allowed_le_four_iff` (the five allowed cases with `n ≤ 4`), `Allowed.one_le` (`a ≥ 1`);
* `sum_charges`, `nef_partition` (the toric divisors, `B` Fano, and the nef partition
  `L + c₁(Ṽ) = c₁(B)` behind the mirror);
* `adjunction`, `c1B_toric`, `c1B_eq`, `c1V_eq`, `degrees`, `ample_L`, `fano_iff` (`Ṽ` is Fano iff
  `k ≥ 1`, weak Fano and not Fano iff `k = 0`);
* `cdeg_eq_zero_iff`, `cdeg_eq_one_iff` (the `z`-degree count: which classes reach `z⁰`, `z⁻¹`);
* `index_dvd`, `index_attained`, `index_eq`, `index_cases` (`c₁ · H₂(Ṽ; ℤ) = gcd(a, k)ℤ`, so a
  rotation symmetry exists in the five cases iff `k = 0`);
* `dimHB_blowup`, `zero_mult`, `nExc_cases`, `dimAmb_cases`;
* `points` (the points of `Spec` of the Batyrev ring: `x = E = 0`, or `E = wx` with
  `x^a = qw(3 + 2w)`, `x^k w(1 + w)^{k+1} = s(3 + 2w)²`), `c1_eq`;
* `prin1_eq`, `prin2_eq` (the principal symbols at `θ₁ ↦ −x`, `θ₂ ↦ −H` are `±` the relations);
* `gkz_P1`, `gkz_P2`, `gkz_boundary` (the recursions behind the GKZ operators, for every `(a, k)`),
  `cI_zero`, `const_e`, `const_ell` (the constant terms: the `z⁻¹` coefficient of the `I`-function);
* **specialisations:** `points_quadW` (for `k = 0` the second equation is the quadric `quadW` of
  the point blow-ups), `plane_eigen` and `line_eigen` (at a point of `Spec` with `L ≠ 0`, and
  `f ≠ 0`, resp. `s, x ≠ 0`, the class `c₁` (shifted by `2s` for the line) is a root of the
  spectral polynomial `P₆`, resp. `P_s`),
  `point_P1ops`, `point_P2ops`, `line_P1ops`, `line_P2ops` (the operators of
  `CubicBlowupAtoms.BlowupAlgebraCertPoint` and `CubicBlowupAtoms.BlowupAlgebraCertLine` are the
  family operators), `line_cI` and `line_gkz_P1`, `line_gkz_P2`, `line_gkz_boundary`,
  `line_cI_ell_const` (the statements of `CubicBlowupAtoms.BlowupLineGKZ`, derived from the family).

## Implementation notes

The dimensions `dimHB`, `nExc` and `dimAmb` are bookkeeping: that they are the dimension of
`H^•(B)`, the number of nonzero eigenvalues and the dimension of `L · R` is checked by exact
computer algebra for the five cases, not here. The toric divisors enter through their degrees on
`e` and `ℓ'` only. Not formalized: the fan itself and the Mori cone of `B`, the mirror theorem,
convergence, the characteristic polynomials and Jordan types, and the asymptotics of the spectrum.
The point blow-ups for `n ∈ {3, 4}` (`k = 0`) have their own family statements; this module does not
repeat them.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemmas
  `lem:tf-toric`, `lem:tf-mirror`, Proposition `prop:tf-spectrum`, Remark `rem:tf-scope`; for the
  individual cases Lemmas `lem:blp-mirror`, `lem:bll-mirror`, `lem:blpl-toric`, `lem:blpl-mirror`
  and the spectrum lemmas `lem:blp-spectrum`, `lem:bll-spectrum`, `lem:blpl-spectrum`
-/

@[expose] public section

namespace K3Atoms.BlowupToricFamily

/-! ### The allowed cases and the numerical data -/

section Numerics

/-- `(n, k) = (a + k + 1, k)` is allowed: `n ≥ 3` and `2k ≤ n` (a smooth cubic `n`-fold contains a
linear `ℙᵏ` only if `2k ≤ n`). -/
def Allowed (a k : ℕ) : Prop := 3 ≤ a + k + 1 ∧ 2 * k ≤ a + k + 1

/-- **In the allowed range `a = c₁ · e ≥ 1`**, so `ℓ'` is the only class that can have `c₁`-degree
`0`. -/
theorem Allowed.one_le {a k : ℕ} (h : Allowed a k) : 1 ≤ a := by
  obtain ⟨h1, h2⟩ := h; omega

/-- **The allowed cases with `n ≤ 4`:** the point, the line and the plane of a cubic fourfold,
and the point and the line of a cubic threefold. -/
theorem allowed_le_four_iff (a k : ℕ) :
    (Allowed a k ∧ a + k + 1 ≤ 4) ↔
      (a, k) = (3, 0) ∨ (a, k) = (2, 1) ∨ (a, k) = (1, 2) ∨ (a, k) = (2, 0) ∨ (a, k) = (1, 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have ha : a ≤ 3 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases a <;> interval_cases k <;> simp_all
  · rintro (h | h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The degree on `e` of the class `u.1 · x + u.2 · E` (`x · e = 1`, `E · e = −1`). -/
def degE (u : ℤ × ℤ) : ℤ := u.1 - u.2

/-- The degree on `ℓ'` of the class `u.1 · x + u.2 · E` (`x · ℓ' = 0`, `E · ℓ' = 1`). -/
def degL (u : ℤ × ℤ) : ℤ := u.2

/-- `x = H − E`. -/
def clsX : ℤ × ℤ := (1, 0)
/-- `E`. -/
def clsE : ℤ × ℤ := (0, 1)
/-- `H = x + E`. -/
def clsH : ℤ × ℤ := (1, 1)
/-- `L = 3H − E = 3x + 2E`. -/
def clsL : ℤ × ℤ := (3, 2)
/-- `c₁(Ṽ) = (n − 1)x + kE`. -/
def c1V (a k : ℕ) : ℤ × ℤ := ((a : ℤ) + k, k)
/-- `c₁(B) = (n + 2)x + (k + 2)E`. -/
def c1B (a k : ℕ) : ℤ × ℤ := ((a : ℤ) + k + 3, (k : ℤ) + 2)

/-- **`c₁(B)` is the sum of the toric divisors:** `k + 1` divisors `∼ H`, `a + 2 = n + 1 − k`
divisors `∼ x` and `E`.

Follow-on paper: lem:tf-toric(1) -/
theorem c1B_toric (a k : ℕ) :
    c1B a k = ((k : ℤ) + 1) • clsH + ((a : ℤ) + 2) • clsX + clsE := by
  ext <;> simp [c1B, clsH, clsX, clsE] <;> ring

/-- **`c₁(B) = (n + 2)H − (n − k)E`.** -/
theorem c1B_eq (a k : ℕ) :
    c1B a k = ((a : ℤ) + k + 3) • clsH - ((a : ℤ) + 1) • clsE := by
  ext <;> simp [c1B, clsH, clsE]; ring

/-- **Adjunction:** `c₁(Ṽ) = c₁(B) − L`. -/
theorem adjunction (a k : ℕ) : c1B a k - clsL = c1V a k := by
  ext <;> simp [c1B, clsL, c1V]

/-- **`c₁(Ṽ) = (n − 1)H − (n − k − 1)E`.** -/
theorem c1V_eq (a k : ℕ) : c1V a k = ((a : ℤ) + k) • clsH - (a : ℤ) • clsE := by
  ext <;> simp [c1V, clsH, clsE]

/-- **The degrees on `e` and `ℓ'`:** `x ↦ (1, 0)`, `H ↦ (0, 1)`, `E ↦ (−1, 1)`, `L ↦ (1, 2)`,
`c₁(Ṽ) ↦ (a, k)`, `c₁(B) ↦ (a + 1, k + 2)`. -/
theorem degrees (a k : ℕ) :
    (degE clsX, degL clsX) = (1, 0) ∧ (degE clsH, degL clsH) = (0, 1) ∧
      (degE clsE, degL clsE) = (-1, 1) ∧ (degE clsL, degL clsL) = (1, 2) ∧
      (degE (c1V a k), degL (c1V a k)) = ((a : ℤ), (k : ℤ)) ∧
      (degE (c1B a k), degL (c1B a k)) = ((a : ℤ) + 1, (k : ℤ) + 2) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> ext <;> simp only [degE, degL, c1V, c1B] <;> ring

/-- **`L` and `c₁(B)` are ample** (positive on `e` and `ℓ'`), and `c₁(Ṽ) = c₁(B) − L` is nef. -/
theorem ample_L (a k : ℕ) :
    (0 < degE clsL ∧ 0 < degL clsL) ∧ (0 < degE (c1B a k) ∧ 0 < degL (c1B a k)) ∧
      (0 ≤ degE (c1V a k) ∧ 0 ≤ degL (c1V a k)) := by
  simp only [degE, degL, clsL, c1B, c1V]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **`Ṽ` is Fano iff `k ≥ 1`;** for `k = 0` it is weak Fano and not Fano (`c₁ · ℓ' = 0`). -/
theorem fano_iff {a k : ℕ} (ha : 1 ≤ a) :
    (0 < degE (c1V a k) ∧ 0 < degL (c1V a k)) ↔ 0 < k := by
  simp only [degE, degL, c1V]
  constructor
  · rintro ⟨-, h⟩; exact_mod_cast h
  · intro h; exact ⟨by omega, by exact_mod_cast h⟩

/-- `c₁(Ṽ) · (d₁e + d₂ℓ') = ad₁ + kd₂`, the `z`-degree of the `d`-term of the `I`-function. -/
def cdeg (a k d₁ d₂ : ℕ) : ℕ := a * d₁ + k * d₂

/-- **The `z⁰` terms:** `c₁ · d = 0` iff `d₁ = 0` and `kd₂ = 0`; for `k ≥ 1` only `d = 0`, for
`k = 0` the whole line `d₁ = 0` (the factor `F(s)` and the mirror map). -/
theorem cdeg_eq_zero_iff {a k : ℕ} (ha : 1 ≤ a) (d₁ d₂ : ℕ) :
    cdeg a k d₁ d₂ = 0 ↔ d₁ = 0 ∧ k * d₂ = 0 := by
  simp only [cdeg, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  constructor
  · rintro ⟨h | h, h'⟩
    · omega
    · exact ⟨h, by simpa [Nat.mul_eq_zero] using h'⟩
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, by simpa [Nat.mul_eq_zero] using h'⟩

/-- **The `z⁻¹` terms:** `c₁ · d = 1` iff `d = e` with `a = 1` (and `kd₂ = 0`), or `d = ℓ'` with
`k = 1`. -/
theorem cdeg_eq_one_iff {a k : ℕ} (d₁ d₂ : ℕ) :
    cdeg a k d₁ d₂ = 1 ↔ (a = 1 ∧ d₁ = 1 ∧ k * d₂ = 0) ∨ (a * d₁ = 0 ∧ k = 1 ∧ d₂ = 1) := by
  simp only [cdeg, Nat.add_eq_one_iff, mul_eq_one]
  constructor
  · rintro (⟨h1, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, h2⟩)
    · exact Or.inr ⟨h1, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, h2⟩
  · rintro (⟨rfl, rfl, h⟩ | ⟨h, rfl, rfl⟩)
    · exact Or.inr ⟨⟨rfl, rfl⟩, h⟩
    · exact Or.inl ⟨h, rfl, rfl⟩

/-- **`c₁ · H₂(Ṽ; ℤ) ⊆ gcd(a, k)ℤ`** (`H₂` has the basis `e, ℓ'`, dual to `x, H`). -/
theorem index_dvd (a k : ℕ) (d₁ d₂ : ℤ) : ((Nat.gcd a k : ℕ) : ℤ) ∣ (a : ℤ) * d₁ + k * d₂ := by
  have h1 : ((Nat.gcd a k : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a k)
  have h2 : ((Nat.gcd a k : ℕ) : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a k)
  exact dvd_add (h1.mul_right _) (h2.mul_right _)

/-- **… with equality:** some class has `c₁`-degree `gcd(a, k)`; so the Fano index of `Ṽ` is
`gcd(a, k) = gcd(n − 1, k)`. -/
theorem index_attained (a k : ℕ) : ∃ d₁ d₂ : ℤ, (a : ℤ) * d₁ + k * d₂ = Nat.gcd a k :=
  ⟨Nat.gcdA a k, Nat.gcdB a k, (Nat.gcd_eq_gcd_ab a k).symm⟩

theorem index_eq (a k : ℕ) : Nat.gcd a k = Nat.gcd (a + k) k := by
  rw [Nat.gcd_comm (a + k) k, Nat.gcd_comm a k, Nat.gcd_add_self_right]

/-- **The index in the five cases:** `3`, `2` for the points (`k = 0`), `1` otherwise; so the
rotation `z ↦ e^{2πi/gcd} z` exists exactly for the points. -/
theorem index_cases :
    Nat.gcd 3 0 = 3 ∧ Nat.gcd 2 0 = 2 ∧ Nat.gcd 2 1 = 1 ∧ Nat.gcd 1 2 = 1 ∧ Nat.gcd 1 1 = 1 := by
  decide

/-- `dim H^•(B) = (n − k + 1)(k + 2)`, `B` a `ℙᵏ⁺¹`-bundle over `ℙⁿ⁻ᵏ`. -/
def dimHB (a k : ℕ) : ℕ := (a + 2) * (k + 2)

/-- **The blow-up formula:** `(n + 2) + (n − k)(k + 1) = dim H^•(B)`. -/
theorem dimHB_blowup (a k : ℕ) : (a + k + 3) + (a + 1) * (k + 1) = dimHB a k := by
  simp only [dimHB]; ring

/-- The number `(n − 1) + (n − k − 1)(k + 1)` of exceptional objects of Orlov's decomposition
(`O, …, O(n − 2)` and `n − k − 1` copies of a full collection of `ℙᵏ`); it is the number of
nonzero eigenvalues of `c₁⋆` (shifted by `2s` for `k = 1`). -/
def nExc (a k : ℕ) : ℕ := (a + k) + a * (k + 1)

/-- The dimension of the ambient part: `nExc` plus the zero block, of size `2`, or `3` when
`2k = n` (then `[ℙᵏ]` is a new middle class). -/
def dimAmb (a k : ℕ) : ℕ := nExc a k + 2 + if k = a + 1 then 1 else 0

theorem nExc_cases :
    nExc 3 0 = 6 ∧ nExc 2 1 = 7 ∧ nExc 1 2 = 6 ∧ nExc 2 0 = 4 ∧ nExc 1 1 = 4 := by decide

theorem dimAmb_cases :
    dimAmb 3 0 = 8 ∧ dimAmb 2 1 = 9 ∧ dimAmb 1 2 = 9 ∧ dimAmb 2 0 = 6 ∧ dimAmb 1 1 = 6 := by
  decide

/-- **The zero multiplicity does not depend on the centre:** with
`b(Ṽ) = b(V) + (n − k − 1)(k + 1)`, `b(Ṽ) − nExc = b(V) − (n − 1)` (`24` for a cubic fourfold, `12`
for a cubic threefold). -/
theorem zero_mult (a k bV : ℕ) (h : a + k ≤ bV) : bV + a * (k + 1) - nExc a k = bV - (a + k) := by
  simp only [nExc]
  generalize a * (k + 1) = m
  omega

end Numerics

/-! ### The toric divisors and the nef partition -/

section Toric

open Finset

/-- The toric divisors of `B = Bl_{ℙᵏ} ℙⁿ⁺¹`: `a + 2 = n + 1 − k` divisors `∼ x` (the coordinate
hyperplanes containing `ℙᵏ`), `k + 1` divisors `∼ H` (the other coordinate hyperplanes) and `E`. -/
abbrev Div (a k : ℕ) := Fin (a + 2) ⊕ Fin (k + 1) ⊕ Unit

/-- `D · e` (the relation `Σ_{D ∼ x} u_D − u_E = 0` of the rays). -/
def chE {a k : ℕ} : Div a k → ℤ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => -1

/-- `D · ℓ'` (the relation `Σ_{D ∼ H} u_D + u_E = 0`). -/
def chL {a k : ℕ} : Div a k → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 1

/-- **`c₁(B) = Σ D` has degrees `(a + 1, k + 2)` on `(e, ℓ')`**: `B` is Fano. -/
theorem sum_charges (a k : ℕ) :
    (∑ j : Div a k, chE j, ∑ j : Div a k, chL j) = ((a : ℤ) + 1, (k : ℤ) + 2) := by
  simp only [Fintype.sum_sum_type, chE, chL, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_unit, nsmul_eq_mul, mul_one, mul_zero, Prod.mk.injEq]
  push_cast; constructor <;> ring

/-- The part `I₁` of the nef partition: two divisors `∼ x`, one `∼ H`, and `E`; its sum is `L`. -/
def I1 (a k : ℕ) : Finset (Div a k) :=
  {Sum.inl 0, Sum.inl 1, Sum.inr (Sum.inl 0), Sum.inr (Sum.inr ())}

/-- **The nef partition:** `Σ_{I₁} D = L`, of degrees `(1, 2)` (ample), and the complement
`I₀` (`a` divisors `∼ x`, `k` divisors `∼ H`) sums to `c₁(Ṽ)`, of degrees `(a, k)` (nef). This is
the partition of the mirror of Givental and Hori–Vafa used in the oscillatory integrals.

Follow-on paper: rem:tf-scope -/
theorem nef_partition (a k : ℕ) :
    (∑ j ∈ I1 a k, chE j, ∑ j ∈ I1 a k, chL j) = (1, 2) ∧
      (∑ j ∈ (I1 a k)ᶜ, chE j, ∑ j ∈ (I1 a k)ᶜ, chL j) = ((a : ℤ), (k : ℤ)) := by
  have h01 : (0 : Fin (a + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hI : (∑ j ∈ I1 a k, chE j, ∑ j ∈ I1 a k, chL j) = (1, 2) := by
    simp only [I1]
    rw [sum_insert (by simp [h01]), sum_insert (by simp), sum_insert (by simp), sum_singleton,
      sum_insert (by simp [h01]), sum_insert (by simp), sum_insert (by simp), sum_singleton]
    simp [chE, chL]
  refine ⟨hI, ?_⟩
  have hc1 := sum_compl_add_sum (I1 a k) (fun j => chE j)
  have hc2 := sum_compl_add_sum (I1 a k) (fun j => chL j)
  have ht := sum_charges a k
  simp only [Prod.mk.injEq] at hI ht ⊢
  constructor <;> linarith [hI.1, hI.2, ht.1, ht.2]

end Toric

/-! ### The Batyrev ring and its points -/

section Batyrev

variable {R : Type*} [CommRing R]

/-- `L = 3x + 2E`. -/
def L (x E : R) : R := 3 * x + 2 * E

/-- `H = x + E`. -/
def H (x E : R) : R := x + E

/-- `c₁(Ṽ) = (a + k)x + kE`. -/
def c1 (a k : ℕ) (x E : R) : R := ((a : R) + k) * x + (k : R) * E

/-- The Batyrev relation of `e`: `x^{a+2} − qEL`. -/
def rel1 (a : ℕ) (q x E : R) : R := x ^ (a + 2) - q * E * L x E

/-- The Batyrev relation of `ℓ'`: `H^{k+1}E − sL²`. -/
def rel2 (k : ℕ) (s x E : R) : R := H x E ^ (k + 1) * E - s * L x E ^ 2

/-- **`c₁ = (a + k + kw)x` on the locus `E = wx`.** -/
theorem c1_eq (a k : ℕ) (x w : R) : c1 a k x (w * x) = ((a : R) + k + k * w) * x := by
  simp only [c1]; ring

/-- **The points of the Batyrev scheme:** over a field of characteristic `0`, with `q ≠ 0`, a
solution of `x^{a+2} = qEL`, `(x + E)^{k+1}E = sL²` is `x = E = 0`, or has `x ≠ 0` and `w = E/x`
with `x^a = qw(3 + 2w)` and `x^k w(1 + w)^{k+1} = s(3 + 2w)²`.

Follow-on paper: prop:tf-spectrum(1) -/
theorem points {K : Type*} [Field K] [CharZero K] (a k : ℕ) {q s x E : K} (hq : q ≠ 0)
    (h1 : rel1 a q x E = 0) (h2 : rel2 k s x E = 0) :
    (x = 0 ∧ E = 0) ∨
      (x ≠ 0 ∧ x ^ a = q * (E / x) * (3 + 2 * (E / x)) ∧
        x ^ k * (E / x) * (1 + E / x) ^ (k + 1) = s * (3 + 2 * (E / x)) ^ 2) := by
  simp only [rel1, rel2, L, H] at h1 h2
  by_cases hx : x = 0
  · left
    subst hx
    refine ⟨rfl, ?_⟩
    have : q * (2 * E ^ 2) = 0 := by rw [zero_pow (by omega)] at h1; linear_combination -h1
    have hE2 : E ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hq
      · exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hE2
  · right
    set w := E / x with hw
    have hE : E = w * x := by rw [hw]; field_simp
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    refine ⟨hx, ?_, ?_⟩
    · have : x ^ 2 * (x ^ a - q * w * (3 + 2 * w)) = 0 := by
        rw [hE] at h1; linear_combination (exp := 1) h1 + 0 * hE
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx2)
    · have hp : (x + w * x) ^ (k + 1) = x ^ (k + 1) * (1 + w) ^ (k + 1) := by
        rw [← mul_pow]; ring
      have : x ^ 2 * (x ^ k * w * (1 + w) ^ (k + 1) - s * (3 + 2 * w) ^ 2) = 0 := by
        rw [hE, hp] at h2; linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx2)

/-- The principal symbol of `P₁`: `θ₁^{a+2} + (−1)^a q(θ₁ + 2θ₂)(θ₁ − θ₂)`. -/
def prin1 (a : ℕ) (q t₁ t₂ : R) : R := t₁ ^ (a + 2) + (-1) ^ a * q * ((t₁ + 2 * t₂) * (t₁ - t₂))

/-- The principal symbol of `P₂`: `θ₂^{k+1}(θ₂ − θ₁) − (−1)^k s(θ₁ + 2θ₂)²`. -/
def prin2 (k : ℕ) (s t₁ t₂ : R) : R := t₂ ^ (k + 1) * (t₂ - t₁) - (-1) ^ k * s * (t₁ + 2 * t₂) ^ 2

/-- **The principal symbols at `θ₁ ↦ −x`, `θ₂ ↦ −H` are the Batyrev relations**, up to the sign
`(−1)^{c₁·e}`, resp. `(−1)^{c₁·ℓ'}` of the convention `z ↦ −z`.

Follow-on paper: lem:tf-mirror(1) -/
theorem prin1_eq (a : ℕ) (q x E : R) : prin1 a q (-x) (-H x E) = (-1) ^ a * rel1 a q x E := by
  simp only [prin1, rel1, L, H, neg_pow x, pow_add]; ring

theorem prin2_eq (k : ℕ) (s x E : R) : prin2 k s (-x) (-H x E) = (-1) ^ k * rel2 k s x E := by
  simp only [prin2, rel2, L, H, neg_pow (x + E), pow_succ]; ring

end Batyrev

/-! ### The specialisations of `points` -/

section Points

variable {K : Type*} [Field K]

/-- **For `k = 0` the `ℓ'`-equation of `points` is `quadW`:** `w(1 + w) = s(3 + 2w)²` is
`(1 − 4s)w² + (1 − 12s)w − 9s = 0`, the quadric of `K3Atoms.BlowupPoint.quadW`, for every `n`; the
point blow-ups as a family in `n` are treated in their own module.

Follow-on paper: prop:tf-spectrum -/
theorem points_quadW (s x w : K) :
    (x ^ 0 * w * (1 + w) ^ (0 + 1) = s * (3 + 2 * w) ^ 2) ↔ K3Atoms.BlowupPoint.quadW s w = 0 := by
  simp only [K3Atoms.BlowupPoint.quadW, pow_zero, one_mul, zero_add, pow_one]
  constructor <;> intro h <;> linear_combination h

/-- The cofactor of `w³(1 + w)³ − σ` in `P₆(σ, w(3 + 2w)²)`. -/
def planeQ (w s : K) : K :=
  4096 * w ^ 12 + 61440 * w ^ 11 + 411648 * w ^ 10 + 1620992 * w ^ 9 + 4151040 * w ^ 8 +
    7217664 * w ^ 7 - 8192 * w ^ 6 * s + 8627968 * w ^ 6 - 61440 * w ^ 5 * s + 7014528 * w ^ 5 -
    153600 * w ^ 4 * s + 3745008 * w ^ 4 - 109568 * w ^ 3 * s + 1229040 * w ^ 3 + 94464 * w ^ 2
    * s + 223560 * w ^ 2 + 117504 * w * s + 20412 * w + 4096 * s ^ 2 - 3456 * s + 729

/-- **`P₆(σ, w(3 + 2w)²) = (w³(1 + w)³ − σ) · Q`**: on the spectral curve of the plane the
eigenvalue `λ = w(3 + 2w)²` is a root of `P₆`. -/
theorem plane_curve (w s : K) :
    K3Atoms.BlowupPlane.P6 s (w * (3 + 2 * w) ^ 2) = (w ^ 3 * (1 + w) ^ 3 - s) * planeQ w s := by
  simp only [K3Atoms.BlowupPlane.P6, planeQ]; ring

/-- **The plane of a cubic fourfold, `(a, k) = (1, 2)`:** at a point of the Batyrev scheme
(`rel1 H f = rel2 σ H f = 0`, `x = f`, `E = H − f`) with `f ≠ 0` and `L = 2H + f ≠ 0`, `c₁ = L` is a
root of `P₆`; derived from `points` (compare `K3Atoms.BlowupPlane.batyrev_annihilator`).

Follow-on paper: prop:tf-spectrum -/
theorem plane_eigen [CharZero K] (σ Hh f : K) (h1 : K3Atoms.BlowupPlane.rel1 Hh f = 0)
    (h2 : K3Atoms.BlowupPlane.rel2 σ Hh f = 0) (hf : f ≠ 0) (hL : 2 * Hh + f ≠ 0) :
    K3Atoms.BlowupPlane.P6 σ (2 * Hh + f) = 0 := by
  have r1 : rel1 1 1 f (Hh - f) = 0 := by
    simp only [rel1, L]; simp only [K3Atoms.BlowupPlane.rel1] at h1; linear_combination h1
  have r2 : rel2 2 σ f (Hh - f) = 0 := by
    simp only [rel2, L, H]; simp only [K3Atoms.BlowupPlane.rel2] at h2; linear_combination h2
  rcases points 1 2 one_ne_zero r1 r2 with ⟨h, -⟩ | ⟨-, c1, c2⟩
  · exact absurd h hf
  · set w := (Hh - f) / f with hw
    have hE : Hh - f = w * f := by rw [hw]; field_simp
    have hf' : f = w * (3 + 2 * w) := by simpa using c1
    have hLw : 2 * Hh + f = w * (3 + 2 * w) ^ 2 := by
      have : 2 * Hh + f = (3 + 2 * w) * f := by linear_combination 2 * hE
      rw [this, hf']; ring
    have h32 : 3 + 2 * w ≠ 0 := by
      intro h0; apply hL; rw [hLw, h0]; ring
    have hc : w ^ 3 * (1 + w) ^ 3 = σ := by
      rw [hf'] at c2
      have : (3 + 2 * w) ^ 2 * (w ^ 3 * (1 + w) ^ 3 - σ) = 0 := by linear_combination c2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 h32))
    rw [hLw, plane_curve, hc, sub_self, zero_mul]

/-- The cofactor of `w³(1 + w)⁴ − s²(3 + 2w)³` in `D⁷P_s((3 + w)x)`, `D = w(1 + w)²`,
`xD = s(3 + 2w)²`. -/
def lineQ (w s : K) : K :=
  -524288 * w ^ 14 * s ^ 5 - 102359 * w ^ 14 * s ^ 3 - 11664 * w ^ 14 * s - 12451840 * w ^ 13
    * s ^ 5 - 1828646 * w ^ 13 * s ^ 3 - 116640 * w ^ 13 * s - 135671808 * w ^ 12 * s ^ 5 -
    14663991 * w ^ 12 * s ^ 3 - 524880 * w ^ 12 * s - 899619328 * w ^ 11 * s ^ 5 - 69914348 * w
    ^ 11 * s ^ 3 - 1399680 * w ^ 11 * s - 4059234824 * w ^ 10 * s ^ 5 - 221105414 * w ^ 10 * s ^
    3 - 2449440 * w ^ 10 * s - 13196211660 * w ^ 9 * s ^ 5 - 489409812 * w ^ 9 * s ^ 3 - 2939328
    * w ^ 9 * s - 31901170194 * w ^ 8 * s ^ 5 - 778564278 * w ^ 8 * s ^ 3 - 2449440 * w ^ 8 * s
    - 58305064005 * w ^ 7 * s ^ 5 - 898036416 * w ^ 7 * s ^ 3 - 1399680 * w ^ 7 * s -
    81020012913 * w ^ 6 * s ^ 5 - 746237691 * w ^ 6 * s ^ 3 - 524880 * w ^ 6 * s - 85242134025 *
    w ^ 5 * s ^ 5 - 436098006 * w ^ 5 * s ^ 3 - 116640 * w ^ 5 * s - 66885861537 * w ^ 4 * s ^ 5
    - 170279091 * w ^ 4 * s ^ 3 - 11664 * w ^ 4 * s - 37977580863 * w ^ 3 * s ^ 5 - 39917124 * w
    ^ 3 * s ^ 3 - 14758648011 * w ^ 2 * s ^ 5 - 4251528 * w ^ 2 * s ^ 3 - 3515482215 * w * s ^ 5
    - 387420489 * s ^ 5

/-- **The line's spectral curve:** with `y = xD = s(3 + 2w)²`, `D = w(1 + w)²`,
`D⁷P_s((3 + w)x) = (w³(1 + w)⁴ − s²(3 + 2w)³) · Q`. -/
theorem line_curve (w s x : K) (hy : x * (w * (1 + w) ^ 2) = s * (3 + 2 * w) ^ 2) :
    (w * (1 + w) ^ 2) ^ 7 * K3Atoms.BlowupLine.PS s ((3 + w) * x) =
      (w ^ 3 * (1 + w) ^ 4 - s ^ 2 * (3 + 2 * w) ^ 3) * lineQ w s := by
  have e : (w * (1 + w) ^ 2) ^ 7 * K3Atoms.BlowupLine.PS s ((3 + w) * x) =
      K3Atoms.BlowupLine.PS s ((3 + w) * (x * (w * (1 + w) ^ 2))) * 1 +
        (w * (1 + w) ^ 2) ^ 7 * K3Atoms.BlowupLine.PS s ((3 + w) * x) -
        K3Atoms.BlowupLine.PS s ((3 + w) * (x * (w * (1 + w) ^ 2))) := by ring
  -- homogenise: `D⁷P_s(λ) = Σ c_j (λD)^j D^{7−j}`
  have hom : (w * (1 + w) ^ 2) ^ 7 * K3Atoms.BlowupLine.PS s ((3 + w) * x) =
      ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 7 -
        16 * s * ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 6 * (w * (1 + w) ^ 2) +
        (96 * s ^ 2 + 8) * ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 5 * (w * (1 + w) ^ 2) ^ 2 -
        (256 * s ^ 3 + 933 * s) * ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 4 * (w * (1 + w) ^ 2) ^ 3 +
        (256 * s ^ 4 - 4696 * s ^ 2 + 16) * ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 3 *
          (w * (1 + w) ^ 2) ^ 4 +
        (432 * s ^ 3 - 6264 * s) * ((3 + w) * (x * (w * (1 + w) ^ 2))) ^ 2 * (w * (1 + w) ^ 2) ^ 5 -
        972 * s ^ 2 * ((3 + w) * (x * (w * (1 + w) ^ 2))) * (w * (1 + w) ^ 2) ^ 6 +
        (729 * s ^ 3 - 11664 * s) * (w * (1 + w) ^ 2) ^ 7 := by
    simp only [K3Atoms.BlowupLine.PS]; ring
  clear e
  rw [hom, hy, lineQ]; ring

/-- **The line of a cubic fourfold, `(a, k) = (2, 1)`:** at a point of the Batyrev scheme
(`x⁴ = EL`, `H²E = sL²`) with `s ≠ 0`, `x ≠ 0` and `L ≠ 0`, `3x + E`, by which `c₁⋆ + 2s` acts,
is a root of `P_s`; derived from `points` (compare `K3Atoms.BlowupLine.batyrev_annihilator`).

Follow-on paper: prop:tf-spectrum -/
theorem line_eigen [CharZero K] (s x E : K) (h1 : x ^ 4 = E * (3 * x + 2 * E))
    (h2 : (x + E) ^ 2 * E = s * (3 * x + 2 * E) ^ 2) (hs : s ≠ 0) (hx : x ≠ 0)
    (hL : 3 * x + 2 * E ≠ 0) :
    K3Atoms.BlowupLine.PS s (3 * x + E) = 0 := by
  have r1 : rel1 2 1 x E = 0 := by simp only [rel1, L]; linear_combination h1
  have r2 : rel2 1 s x E = 0 := by simp only [rel2, L, H]; linear_combination h2
  rcases points 2 1 one_ne_zero r1 r2 with ⟨h, -⟩ | ⟨-, c1, c2⟩
  · exact absurd h hx
  · set w := E / x with hw
    have hE : E = w * x := by rw [hw]; field_simp
    have h32 : 3 + 2 * w ≠ 0 := by
      intro h0; apply hL; rw [hE]; linear_combination x * h0
    have hD : w * (1 + w) ^ 2 ≠ 0 := by
      intro h0
      have : s * (3 + 2 * w) ^ 2 = 0 := by rw [← c2]; simp only [pow_one] ; linear_combination x * h0
      rcases mul_eq_zero.mp this with h | h
      · exact hs h
      · exact h32 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)
    have hy : x * (w * (1 + w) ^ 2) = s * (3 + 2 * w) ^ 2 := by
      simp only [pow_one] at c2; linear_combination c2
    have hc : w ^ 3 * (1 + w) ^ 4 - s ^ 2 * (3 + 2 * w) ^ 3 = 0 := by
      have hx2 : x ^ 2 = w * (3 + 2 * w) := by simpa using c1
      have : (3 + 2 * w) * (w ^ 3 * (1 + w) ^ 4 - s ^ 2 * (3 + 2 * w) ^ 3) = 0 := by
        have e2 : (x * (w * (1 + w) ^ 2)) ^ 2 = (s * (3 + 2 * w) ^ 2) ^ 2 := by rw [hy]
        linear_combination e2 - (w * (1 + w) ^ 2) ^ 2 * hx2
      exact (mul_eq_zero.mp this).resolve_left h32
    have hC : 3 * x + E = (3 + w) * x := by rw [hE]; ring
    have := line_curve w s x hy
    rw [hc, zero_mul] at this
    rw [hC]
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 7 hD)

end Points

/-! ### The GKZ operators in the symbol calculus -/

section Ops

open K3Atoms.BlowupAlgebraCert

variable {R : Type*} [CommRing R]

/-- `P₁ = θ₁^{a+2} + (−1)^a Q₁(θ₁ + 2θ₂ + 1)(θ₁ − θ₂)`. -/
def P1ops (a : ℕ) : ShiftOp R :=
  [(0, 0, fun A _B => A ^ (a + 2)), (1, 0, fun A B => (-1) ^ a * ((A + 2 * B + 1) * (A - B)))]

/-- `P₂ = θ₂^{k+1}(θ₂ − θ₁) − (−1)^k Q₂(θ₁ + 2θ₂ + 1)(θ₁ + 2θ₂ + 2)`. -/
def P2ops (k : ℕ) : ShiftOp R :=
  [(0, 0, fun A B => B ^ (k + 1) * (B - A)),
   (0, 1, fun A B => -(-1) ^ k * ((A + 2 * B + 1) * (A + 2 * B + 2)))]

/-- **The operators of the point are the family's at `(a, k) = (3, 0)`.**

Follow-on paper: lem:tf-mirror(1) -/
theorem point_P1ops : (K3Atoms.BlowupAlgebraCertPoint.P1ops : ShiftOp R) = P1ops 3 := by
  simp only [K3Atoms.BlowupAlgebraCertPoint.P1ops, P1ops, List.cons.injEq, Prod.mk.injEq,
    true_and, and_true]
  funext A B; ring

theorem point_P2ops : (K3Atoms.BlowupAlgebraCertPoint.P2ops : ShiftOp R) = P2ops 0 := by
  simp only [K3Atoms.BlowupAlgebraCertPoint.P2ops, P2ops, List.cons.injEq, Prod.mk.injEq,
    true_and, and_true]
  constructor <;> funext A B <;> ring

/-- **The operators of the line are the family's at `(a, k) = (2, 1)`.**

Follow-on paper: lem:tf-mirror(1) -/
theorem line_P1ops : (K3Atoms.BlowupAlgebraCertLine.P1ops : ShiftOp R) = P1ops 2 := by
  simp only [K3Atoms.BlowupAlgebraCertLine.P1ops, P1ops, List.cons.injEq, Prod.mk.injEq,
    true_and, and_true]
  funext A B; ring

theorem line_P2ops : (K3Atoms.BlowupAlgebraCertLine.P2ops : ShiftOp R) = P2ops 1 := by
  simp only [K3Atoms.BlowupAlgebraCertLine.P2ops, P2ops, List.cons.injEq, Prod.mk.injEq,
    true_and, and_true]
  constructor <;> funext A B <;> ring

end Ops

/-! ### The coefficients of the `I`-function -/

section Coefficients

open Finset

variable {R : Type*} [CommRing R] (a k : ℕ) (x E : R) (ix iH iE : ℕ → R)

/-- `∏_{j=1}^{m}(L − j)`. -/
def Lfac (m : ℕ) : R := ∏ j ∈ range m, (L x E - ((j : R) + 1))

/-- `∏_{j=1}^{d}(x − j)^{−(a+2)}`, with `ix j = (x − (j + 1))⁻¹`. -/
def xinv (d : ℕ) : R := ∏ j ∈ range d, ix j ^ (a + 2)

/-- `∏_{j=1}^{d}(H − j)^{−(k+1)}`, with `iH j = (H − (j + 1))⁻¹`. -/
def Hinv (d : ℕ) : R := ∏ j ∈ range d, iH j ^ (k + 1)

/-- `φ_E(m)`: `∏_{j=1}^{m}(E − j)^{−1}` for `m ≥ 0` (`iE j = (E − (j + 1))⁻¹`),
`∏_{j=0}^{−m−1}(E + j)` for `m < 0`. -/
def phiE : ℤ → R
  | (m : ℕ) => ∏ j ∈ range m, iE j
  | Int.negSucc m => ∏ j ∈ range (m + 1), (E + (j : R))

/-- `c_{d₁e + d₂ℓ'} = ∏_{j=1}^{d₁+2d₂}(L − j) ∏_{j=1}^{d₁}(x − j)^{−(a+2)}
∏_{j=1}^{d₂}(H − j)^{−(k+1)} φ_E(d₂ − d₁)`. -/
def cI (d₁ d₂ : ℕ) : R :=
  Lfac x E (d₁ + 2 * d₂) * xinv a ix d₁ * Hinv k iH d₂ * phiE E iE ((d₂ : ℤ) - d₁)

theorem Lfac_succ (m : ℕ) : Lfac x E (m + 1) = Lfac x E m * (L x E - ((m : R) + 1)) := by
  simp [Lfac, prod_range_succ]

theorem xinv_succ (d : ℕ) : xinv a ix (d + 1) = xinv a ix d * ix d ^ (a + 2) := by
  simp [xinv, prod_range_succ]

theorem Hinv_succ (d : ℕ) : Hinv k iH (d + 1) = Hinv k iH d * iH d ^ (k + 1) := by
  simp [Hinv, prod_range_succ]

variable {x E ix iH iE}

/-- **`φ_E(m − 1) = (E − m)φ_E(m)`** for every integer `m`.

Follow-on paper: lem:tf-mirror(1) -/
theorem phiE_pred (hE : ∀ j : ℕ, (E - ((j : R) + 1)) * iE j = 1) (m : ℤ) :
    phiE E iE (m - 1) = (E - (m : R)) * phiE E iE m := by
  rcases m with (_ | m) | m
  · show phiE E iE (Int.negSucc 0) = (E - (((0 : ℕ) : ℤ) : R)) * phiE E iE ((0 : ℕ) : ℤ)
    simp [phiE]
  · have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
    simp only [Int.ofNat_eq_natCast, e, phiE, prod_range_succ]
    push_cast
    linear_combination -(∏ j ∈ range m, iE j) * hE m
  · have e : Int.negSucc m - 1 = Int.negSucc (m + 1) := by simp [Int.negSucc_eq]; ring
    rw [e]
    simp only [phiE, prod_range_succ (n := m + 1), Int.cast_negSucc]
    push_cast
    ring

/-- **The recursion behind `P₁`:**
`(x − d₁ − 1)^{a+2} c_{d+e} = (L − (d₁ + 2d₂ + 1))(E − (d₂ − d₁)) c_d`.

Follow-on paper: lem:tf-mirror(1) -/
theorem gkz_P1 (hx : ∀ j : ℕ, (x - ((j : R) + 1)) * ix j = 1)
    (hE : ∀ j : ℕ, (E - ((j : R) + 1)) * iE j = 1) (d₁ d₂ : ℕ) :
    (x - ((d₁ : R) + 1)) ^ (a + 2) * cI a k x E ix iH iE (d₁ + 1) d₂ =
      (L x E - ((d₁ : R) + 2 * d₂ + 1)) * (E - ((d₂ : R) - d₁)) * cI a k x E ix iH iE d₁ d₂ := by
  have e1 : d₁ + 1 + 2 * d₂ = (d₁ + 2 * d₂) + 1 := by ring
  have e2 : ((d₂ : ℤ) - ((d₁ + 1 : ℕ) : ℤ)) = ((d₂ : ℤ) - d₁) - 1 := by push_cast; ring
  have hi : (x - ((d₁ : R) + 1)) ^ (a + 2) * ix d₁ ^ (a + 2) = 1 := by
    rw [← mul_pow, hx, one_pow]
  simp only [cI, e1, e2, Lfac_succ, xinv_succ, phiE_pred hE]
  push_cast
  linear_combination ((L x E - ((d₁ : R) + 2 * d₂ + 1)) * (E - ((d₂ : R) - d₁)) *
    Lfac x E (d₁ + 2 * d₂) * xinv a ix d₁ * Hinv k iH d₂ * phiE E iE ((d₂ : ℤ) - d₁)) * hi

/-- **The recursion behind `P₂`:** `(H − d₂ − 1)^{k+1}(E − (d₂ − d₁ + 1)) c_{d+ℓ'} =
(L − (d₁ + 2d₂ + 1))(L − (d₁ + 2d₂ + 2)) c_d`.

Follow-on paper: lem:tf-mirror(1) -/
theorem gkz_P2 (hH : ∀ j : ℕ, (H x E - ((j : R) + 1)) * iH j = 1)
    (hE : ∀ j : ℕ, (E - ((j : R) + 1)) * iE j = 1) (d₁ d₂ : ℕ) :
    (H x E - ((d₂ : R) + 1)) ^ (k + 1) * (E - ((d₂ : R) - d₁ + 1)) *
        cI a k x E ix iH iE d₁ (d₂ + 1) =
      (L x E - ((d₁ : R) + 2 * d₂ + 1)) * (L x E - ((d₁ : R) + 2 * d₂ + 2)) *
        cI a k x E ix iH iE d₁ d₂ := by
  have e1 : d₁ + 2 * (d₂ + 1) = (d₁ + 2 * d₂ + 1) + 1 := by ring
  have e2 : (((d₂ + 1 : ℕ) : ℤ) - d₁) = (d₂ : ℤ) - d₁ + 1 := by push_cast; ring
  have hφ := phiE_pred hE ((d₂ : ℤ) - d₁ + 1)
  have e3 : (d₂ : ℤ) - d₁ + 1 - 1 = (d₂ : ℤ) - d₁ := by ring
  rw [e3] at hφ
  have hi : (H x E - ((d₂ : R) + 1)) ^ (k + 1) * iH d₂ ^ (k + 1) = 1 := by
    rw [← mul_pow, hH, one_pow]
  simp only [cI, e1, e2, Lfac_succ, Hinv_succ]
  push_cast at hφ ⊢
  linear_combination ((L x E - ((d₁ : R) + 2 * d₂ + 1)) * (L x E - ((d₁ : R) + 2 * d₂ + 2)) *
      Lfac x E (d₁ + 2 * d₂) * xinv a ix d₁ * Hinv k iH d₂ * (E - ((d₂ : R) - d₁ + 1)) *
      phiE E iE ((d₂ : ℤ) - d₁ + 1)) * hi -
    ((L x E - ((d₁ : R) + 2 * d₂ + 1)) * (L x E - ((d₁ : R) + 2 * d₂ + 2)) *
      Lfac x E (d₁ + 2 * d₂) * xinv a ix d₁ * Hinv k iH d₂) * hφ

/-- **The boundary terms vanish:** `x^{a+2}c_{d₂ℓ'} = 0` and `H^{k+1}(E + d₁)c_{d₁e} = 0`, in a ring
with `x^{a+2} = 0` and `H^{k+1}E = 0` (`φ_E(−d₁)` contains the factor `E` for `d₁ ≥ 1`).

Follow-on paper: lem:tf-mirror(1) -/
theorem gkz_boundary (hx0 : x ^ (a + 2) = 0) (hHE : H x E ^ (k + 1) * E = 0) (d₁ d₂ : ℕ) :
    x ^ (a + 2) * cI a k x E ix iH iE 0 d₂ = 0 ∧
      H x E ^ (k + 1) * (E + (d₁ : R)) * cI a k x E ix iH iE d₁ 0 = 0 := by
  refine ⟨by rw [hx0, zero_mul], ?_⟩
  rcases d₁ with _ | m
  · simp only [cI, Lfac, xinv, Hinv, phiE, Nat.cast_zero, add_zero, mul_zero, sub_zero,
      range_zero, prod_empty, mul_one]
    exact hHE
  · have e : ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = Int.negSucc m := by simp [Int.negSucc_eq]
    have hc : cI a k x E ix iH iE (m + 1) 0 =
        Lfac x E (m + 1) * xinv a ix (m + 1) * Hinv k iH 0 * phiE E iE (Int.negSucc m) := by
      unfold cI; rw [e]
    rw [hc]
    simp only [phiE, prod_range_succ', Nat.cast_zero, add_zero]
    linear_combination ((E + ((m + 1 : ℕ) : R)) * Lfac x E (m + 1) * xinv a ix (m + 1) *
      Hinv k iH 0 * ∏ j ∈ range m, (E + ((j + 1 : ℕ) : R))) * hHE

/-- **`c₀ = 1`.** -/
theorem cI_zero : cI a k x E ix iH iE 0 0 = 1 := by simp [cI, Lfac, xinv, Hinv, phiE]

variable {K : Type*} [Field K]

/-- **The constant term of `c_d` vanishes for `d₁ > d₂`** (the factor `E` of `φ_E(d₂ − d₁)`); in
particular the class `e` never contributes to the `z⁻¹` coefficient. -/
theorem const_e (φ : R →+* K) (hE0 : φ E = 0) {d₁ d₂ : ℕ} (h : d₂ < d₁) :
    φ (cI a k x E ix iH iE d₁ d₂) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (d₂ : ℤ) - d₁ = Int.negSucc m :=
    ⟨d₁ - d₂ - 1, by rw [Int.negSucc_eq]; push_cast [Nat.sub_sub, Nat.cast_sub (by omega : d₂ + 1 ≤ d₁)]; ring⟩
  simp only [cI, hm, phiE, prod_range_succ', map_mul, map_prod, map_add, hE0, Nat.cast_zero,
    add_zero, mul_zero]

/-- **The constant term of `c_{ℓ'}` is `2(−1)^k`:** `(L − 1)(L − 2)(H − 1)^{−(k+1)}(E − 1)^{−1}`
at `x = E = 0`. For `k = 1` it is `−2`, the `z⁻¹` coefficient `2s · 1` of the `I`-function up to the
sign of the convention `z ↦ −z`.

Follow-on paper: lem:tf-mirror(2b) -/
theorem const_ell (φ : R →+* K) (hx0 : φ x = 0) (hE0 : φ E = 0)
    (hH : ∀ j : ℕ, (H x E - ((j : R) + 1)) * iH j = 1)
    (hE : ∀ j : ℕ, (E - ((j : R) + 1)) * iE j = 1) :
    φ (cI a k x E ix iH iE 0 1) = 2 * (-1) ^ k := by
  have h1 := congrArg φ (hH 0)
  have h2 := congrArg φ (hE 0)
  simp only [map_mul, map_sub, map_one, map_add, H, hx0, hE0, Nat.cast_zero, zero_add,
    zero_sub] at h1 h2
  have i1 : φ (iH 0) = -1 := by linear_combination -h1
  have i2 : φ (iE 0) = -1 := by linear_combination -h2
  simp only [cI, Lfac, xinv, Hinv, phiE, L, prod_range_succ, range_zero, prod_empty]
  norm_num [map_mul, map_sub, map_add, map_pow, map_ofNat, hx0, hE0, i1, i2, pow_succ]

end Coefficients

/-! ### The line of a cubic fourfold: the statements of `CubicBlowupAtoms.BlowupLineGKZ` -/

section Line

open K3Atoms.BlowupLine BLR

theorem cst_natCast (j : ℕ) : cst (j : ℚ) = (j : BLR) := by ext <;> simp [cst]

theorem cst_natCast_succ (j : ℕ) : cst ((j : ℚ) + 1) = (j : BLR) + 1 := by ext <;> simp [cst]

theorem LL_eq : LL = L xx EE := by
  simp only [LL, L]
  congr 1

theorem HH_eq : HH = H xx EE := rfl

/-- The inverses `(x − (j + 1))⁻¹`, `(H − (j + 1))⁻¹`, `(E − (j + 1))⁻¹` of
`CubicBlowupAtoms.BlowupLineGKZ`. -/
def ixL (j : ℕ) : BLR := invSub xx ((j : ℚ) + 1)
def iHL (j : ℕ) : BLR := invSub HH ((j : ℚ) + 1)
def iEL (j : ℕ) : BLR := invSub EE ((j : ℚ) + 1)

theorem hxL (j : ℕ) : (xx - ((j : BLR) + 1)) * ixL j = 1 := by
  rw [← cst_natCast_succ]; exact invSub_xx (by positivity)

theorem hHL (j : ℕ) : (H xx EE - ((j : BLR) + 1)) * iHL j = 1 := by
  rw [← cst_natCast_succ, ← HH_eq]; exact invSub_HH (by positivity)

theorem hEL (j : ℕ) : (EE - ((j : BLR) + 1)) * iEL j = 1 := by
  rw [← cst_natCast_succ]; exact invSub_EE (by positivity)

theorem line_phiE (m : ℤ) : K3Atoms.BlowupLine.phiE m = phiE EE iEL m := by
  rcases m with m | m <;> simp [K3Atoms.BlowupLine.phiE, phiE, iEL, cst_natCast]

/-- **The coefficients `K3Atoms.BlowupLine.cI` are the family's at `(a, k) = (2, 1)`.**

Follow-on paper: lem:tf-mirror(1) -/
theorem line_cI (d₁ d₂ : ℕ) : K3Atoms.BlowupLine.cI d₁ d₂ = cI 2 1 xx EE ixL iHL iEL d₁ d₂ := by
  simp only [K3Atoms.BlowupLine.cI, cI, K3Atoms.BlowupLine.Lfac, Lfac, K3Atoms.BlowupLine.xinv,
    xinv, K3Atoms.BlowupLine.Hinv, Hinv, line_phiE, LL_eq, cst_natCast_succ, ixL, iHL]

theorem cst_rat (c : ℚ) (n : ℤ) (h : c = n) : cst c = (n : BLR) := by
  rw [h]; exact cst_intCast n

/-- **`K3Atoms.BlowupLine.gkz_P1`, derived from `gkz_P1`.** -/
theorem line_gkz_P1 (d₁ d₂ : ℕ) :
    (xx - cst ((d₁ : ℚ) + 1)) ^ 4 * K3Atoms.BlowupLine.cI (d₁ + 1) d₂ =
      (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (EE - cst ((d₂ : ℚ) - d₁)) *
        K3Atoms.BlowupLine.cI d₁ d₂ := by
  rw [cst_rat _ ((d₁ : ℤ) + 1) (by push_cast; ring), cst_rat _ ((d₁ : ℤ) + 2 * d₂ + 1)
    (by push_cast; ring), cst_rat _ ((d₂ : ℤ) - d₁) (by push_cast; ring), line_cI, line_cI, LL_eq]
  push_cast
  exact gkz_P1 2 1 hxL hEL d₁ d₂

/-- **`K3Atoms.BlowupLine.gkz_P2`, derived from `gkz_P2`.** -/
theorem line_gkz_P2 (d₁ d₂ : ℕ) :
    (HH - cst ((d₂ : ℚ) + 1)) ^ 2 * (EE - cst ((d₂ : ℚ) - d₁ + 1)) *
        K3Atoms.BlowupLine.cI d₁ (d₂ + 1) =
      (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (LL - cst ((d₁ : ℚ) + 2 * d₂ + 2)) *
        K3Atoms.BlowupLine.cI d₁ d₂ := by
  rw [cst_rat _ ((d₂ : ℤ) + 1) (by push_cast; ring), cst_rat _ ((d₂ : ℤ) - d₁ + 1)
    (by push_cast; ring), cst_rat _ ((d₁ : ℤ) + 2 * d₂ + 1) (by push_cast; ring),
    cst_rat _ ((d₁ : ℤ) + 2 * d₂ + 2) (by push_cast; ring), line_cI, line_cI, LL_eq, HH_eq]
  push_cast
  exact gkz_P2 2 1 hHL hEL d₁ d₂

/-- **`K3Atoms.BlowupLine.gkz_boundary`, derived from `gkz_boundary`.** -/
theorem line_gkz_boundary (d₁ d₂ : ℕ) :
    xx ^ 4 * K3Atoms.BlowupLine.cI 0 d₂ = 0 ∧
      HH ^ 2 * (EE + cst (d₁ : ℚ)) * K3Atoms.BlowupLine.cI d₁ 0 = 0 := by
  have hHE : HH ^ 2 * EE = 0 := by ext <;> norm_num [pow_succ, HH, xx, EE]
  have hx : xx ^ 4 = 0 := by ext <;> simp [pow_succ, xx]
  rw [line_cI, line_cI, cst_natCast, HH_eq]
  rw [HH_eq] at hHE
  exact gkz_boundary 2 1 hx hHE d₁ d₂

/-- The constant term `a0` as a ring homomorphism `H^•(B) → ℚ`. -/
def evalA0 : BLR →+* ℚ where
  toFun a := a.a0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **`K3Atoms.BlowupLine.cI_ell_const`, derived from `const_ell`:** the constant term of
`c_{ℓ'}` is `−2`. -/
theorem line_cI_ell_const : (K3Atoms.BlowupLine.cI 0 1).a0 = -2 := by
  rw [line_cI]
  have := const_ell 2 1 evalA0 (x := xx) (E := EE) (ix := ixL) rfl rfl hHL hEL
  simpa [evalA0] using this

end Line

end K3Atoms.BlowupToricFamily
