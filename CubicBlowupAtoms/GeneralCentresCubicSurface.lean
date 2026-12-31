/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# General centres: a cubic surface as centre, the exact parts

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Proposition
`gc:prop:dp3` (a cubic surface as centre: the blow-up `X̃ = Bl_S X` of a cubic fourfold along a
cubic surface `S = X ∩ ℙ³`), beyond arXiv:2608.12191: the count of six blocks of the quantum
connection, and the exponents of the blocks of the eigenvalues `0` and `1`.

On the ambient classes the characteristic polynomial of `c₁⋆` is, up to a shift,
`λ²(λ − 1)² q(λ, s)` with the quartic
`q = λ⁴ − 3λ³ + (3 − 216s)λ² − (540s + 1)λ + 11664s² + 27s`; that characteristic polynomial
is an exact computation in a Batyrev ring and is not reproduced here. What is checked is listed
below.

## Main results

* `disc4`: the discriminant of `aλ⁴ + bλ³ + cλ² + dλ + e` as an explicit polynomial;
  `disc4_roots`: for a monic quartic `∏(λ − rᵢ)` it is `∏_{i<j}(rᵢ − rⱼ)²`;
* `disc4_q`: the discriminant of `q` is `−3¹⁵ s²(256s + 1)³`; `q_zero`, `q_one`:
  `q(0) = 27s(432s + 1)`, `q(1) = 729s(16s − 1)`;
* `bezout_q`: an explicit identity `A q + B q′ = −3¹⁵ s(256s + 1)³` in `ℂ[λ]`, so
  `separable_qC`: `q` is separable for `s ≠ 0, −1/256`;
* `card_roots_qC`: `q` has four distinct complex roots; `six_eigenvalues`: for real
  `s > 0`, `s ≠ 1/16`, the roots of `λ²(λ − 1)² q` are `0`, `1` and four simple roots of `q`
  different from `0, 1`: six distinct eigenvalues;
* `dims`: `36 = 27 + 9 = 24 + 1 + 1 + 1 + 1 + 8`, `24 = 22 + 2`, `8 = 6 + 2` and
  `8 = 2 + 2 + 1 + 1 + 1 + 1` (the ambient classes);
* `exponent_zero_block`: `(3η + 1)(3η + 2)(a + 2η)²` at `η = 1 − a` is
  `(3a − 4)(3a − 5)(a − 2)²`, vanishing exactly for `a ∈ {4/3, 5/3, 2}` (the exponents are `4/3`,
  `5/3`: `a = 2` is excluded in the paper);
  `exponent_atom_block`: `(3η + 1)(3η + 2)` at `η = −a/3` is `(a − 1)(a − 2)`, vanishing exactly
  for `a ∈ {1, 2}`.

## Implementation notes

The exponents are the substitutions in the three lowest equations of the hypergeometric system,
as in the proof of Proposition `gc:prop:dp3`(3); the system itself is not formalized.
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.CubicSurface

open Polynomial

/-- The quartic factor `q(λ, s)`. -/
def q {R : Type*} [CommRing R] (s l : R) : R :=
  l ^ 4 - 3 * l ^ 3 + (3 - 216 * s) * l ^ 2 - (540 * s + 1) * l + (11664 * s ^ 2 + 27 * s)

/-- The discriminant of `aλ⁴ + bλ³ + cλ² + dλ + e`. -/
def disc4 {R : Type*} [CommRing R] (a b c d e : R) : R :=
  256 * a ^ 3 * e ^ 3 - 192 * a ^ 2 * b * d * e ^ 2 - 128 * a ^ 2 * c ^ 2 * e ^ 2
    + 144 * a ^ 2 * c * d ^ 2 * e - 27 * a ^ 2 * d ^ 4 + 144 * a * b ^ 2 * c * e ^ 2
    - 6 * a * b ^ 2 * d ^ 2 * e - 80 * a * b * c ^ 2 * d * e + 18 * a * b * c * d ^ 3
    + 16 * a * c ^ 4 * e - 4 * a * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 + 18 * b ^ 3 * c * d * e
    - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

/-- **`disc4` is the discriminant:** for `∏(λ − rᵢ) = λ⁴ − e₁λ³ + e₂λ² − e₃λ + e₄`,
`disc4 = ∏_{i<j}(rᵢ − rⱼ)²`. -/
theorem disc4_roots {R : Type*} [CommRing R] (r₁ r₂ r₃ r₄ : R) :
    disc4 1 (-(r₁ + r₂ + r₃ + r₄)) (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
      (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)) (r₁ * r₂ * r₃ * r₄) =
    ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by
  unfold disc4; ring

/-- **The discriminant of `q` is `−3¹⁵ s²(256s + 1)³`.**

Follow-on paper: `gc:prop:dp3`(1) -/
theorem disc4_q {R : Type*} [CommRing R] (s : R) :
    disc4 1 (-3) (3 - 216 * s) (-(540 * s + 1)) (11664 * s ^ 2 + 27 * s) =
      -(3 ^ 15) * s ^ 2 * (256 * s + 1) ^ 3 := by
  unfold disc4; ring

/-- **`q(0) = 27s(432s + 1)`, `q(1) = 729s(16s − 1)`.**

Follow-on paper: `gc:prop:dp3`(1) -/
theorem q_zero {R : Type*} [CommRing R] (s : R) : q s 0 = 27 * s * (432 * s + 1) := by
  unfold q; ring

theorem q_one {R : Type*} [CommRing R] (s : R) : q s 1 = 729 * s * (16 * s - 1) := by
  unfold q; ring

/-- `q` as a polynomial in `λ` over `ℂ`. -/
noncomputable def qC (s : ℂ) : ℂ[X] :=
  X ^ 4 - C 3 * X ^ 3 + C (3 - 216 * s) * X ^ 2 - C (540 * s + 1) * X + C (11664 * s ^ 2 + 27 * s)

theorem eval_qC (s z : ℂ) : (qC s).eval z = q s z := by
  simp [qC, q]

theorem derivative_qC (s : ℂ) :
    derivative (qC s) = C 4 * X ^ 3 - C 9 * X ^ 2 + C (2 * (3 - 216 * s)) * X - C (540 * s + 1) := by
  simp only [qC, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X_pow,
    derivative_C_mul_X, derivative_C]
  simp only [map_mul, map_sub, map_add, map_ofNat, map_natCast]
  norm_num
  ring

/-- **A Bézout identity for `q, q′`:** `A q + B q′ = −3¹⁵ s(256s + 1)³` with
`A = (−17414258688s² + 165068928s − 21141) + (2579890176s² − 219843072s + 99144)λ
+ (92565504s − 58320)λ²`, `B = (69657034752s³ + 7790059008s² + 13778100s)
+ (7336562688s² − 79723440s + 21141)λ + (−644972544s² + 72316800s − 35721)λ²
+ (−23141376s + 14580)λ³`. -/
theorem bezout_q (s : ℂ) :
    (C (-17414258688 * s ^ 2 + 165068928 * s - 21141) +
        C (2579890176 * s ^ 2 - 219843072 * s + 99144) * X + C (92565504 * s - 58320) * X ^ 2) *
        qC s +
      (C (69657034752 * s ^ 3 + 7790059008 * s ^ 2 + 13778100 * s) +
        C (7336562688 * s ^ 2 - 79723440 * s + 21141) * X +
        C (-644972544 * s ^ 2 + 72316800 * s - 35721) * X ^ 2 + C (-23141376 * s + 14580) * X ^ 3) *
        derivative (qC s) =
      C (-(3 ^ 15) * s * (256 * s + 1) ^ 3) := by
  rw [derivative_qC, qC]
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one]
  ring

/-- **`q` is separable for `s ≠ 0`, `256s + 1 ≠ 0`.**

Follow-on paper: `gc:prop:dp3`(2) -/
theorem separable_qC {s : ℂ} (hs : s ≠ 0) (hs' : 256 * s + 1 ≠ 0) : (qC s).Separable := by
  have hc : -(3 ^ 15) * s * (256 * s + 1) ^ 3 ≠ 0 := by
    have : (3 : ℂ) ^ 15 ≠ 0 := by norm_num
    simp [hs, hs', this]
  rw [Polynomial.separable_def]
  refine ⟨C (-(3 ^ 15) * s * (256 * s + 1) ^ 3)⁻¹ * (C (-17414258688 * s ^ 2 + 165068928 * s - 21141) +
        C (2579890176 * s ^ 2 - 219843072 * s + 99144) * X + C (92565504 * s - 58320) * X ^ 2),
    C (-(3 ^ 15) * s * (256 * s + 1) ^ 3)⁻¹ *
      (C (69657034752 * s ^ 3 + 7790059008 * s ^ 2 + 13778100 * s) +
        C (7336562688 * s ^ 2 - 79723440 * s + 21141) * X +
        C (-644972544 * s ^ 2 + 72316800 * s - 35721) * X ^ 2 + C (-23141376 * s + 14580) * X ^ 3),
    ?_⟩
  have hC : C (-(3 ^ 15) * s * (256 * s + 1) ^ 3)⁻¹ * C (-(3 ^ 15) * s * (256 * s + 1) ^ 3) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  linear_combination C (-(3 ^ 15) * s * (256 * s + 1) ^ 3)⁻¹ * bezout_q s + hC

theorem natDegree_qC (s : ℂ) : (qC s).natDegree = 4 := by
  unfold qC; compute_degree!

theorem qC_ne_zero (s : ℂ) : qC s ≠ 0 := by
  intro h; have := natDegree_qC s; rw [h, natDegree_zero] at this; exact absurd this (by norm_num)

/-- **`q` has four distinct complex roots** for `s ≠ 0, −1/256`.

Follow-on paper: `gc:prop:dp3`(2) -/
theorem card_roots_qC {s : ℂ} (hs : s ≠ 0) (hs' : 256 * s + 1 ≠ 0) :
    (qC s).roots.toFinset.card = 4 := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (separable_qC hs hs')),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_qC]

/-- The characteristic polynomial `λ²(λ − 1)² q` of `c₁⋆` on the ambient classes (up to shift). -/
noncomputable def charPoly (s : ℂ) : ℂ[X] := X ^ 2 * (X - C 1) ^ 2 * qC s

/-- **Six distinct eigenvalues:** for real `s > 0`, `s ≠ 1/16`, the roots of `λ²(λ − 1)² q` are
`0`, `1` and the four roots of `q`, which are simple and different from `0` and `1`; there are
six of them.

Follow-on paper: `gc:prop:dp3`(2) -/
theorem six_eigenvalues {s : ℝ} (hs : 0 < s) (h16 : s ≠ 1 / 16) :
    (qC s).roots.toFinset.card = 4 ∧ (0 : ℂ) ∉ (qC s).roots ∧ (1 : ℂ) ∉ (qC s).roots ∧
    (charPoly s).roots.toFinset = insert 0 (insert 1 (qC s).roots.toFinset) ∧
    (charPoly s).roots.toFinset.card = 6 := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hs1 : 256 * (s : ℂ) + 1 ≠ 0 := by
    have : (256 * s + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h4 := card_roots_qC hs0 hs1
  have r0 : (0 : ℂ) ∉ (qC s).roots := by
    rw [mem_roots (qC_ne_zero _), IsRoot, eval_qC, q_zero]
    have : (27 * s * (432 * s + 1) : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have r1 : (1 : ℂ) ∉ (qC s).roots := by
    rw [mem_roots (qC_ne_zero _), IsRoot, eval_qC, q_one]
    have : (729 * s * (16 * s - 1) : ℝ) ≠ 0 := by
      refine mul_ne_zero (by positivity) fun h ↦ h16 ?_
      linarith
    exact_mod_cast this
  have hX : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hX1 : ((X - C 1) ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)
  have e : (charPoly s).roots.toFinset = insert 0 (insert 1 (qC s).roots.toFinset) := by
    rw [charPoly, roots_mul (mul_ne_zero (mul_ne_zero hX hX1) (qC_ne_zero _)),
      roots_mul (mul_ne_zero hX hX1), roots_X_pow, roots_pow, roots_X_sub_C]
    ext z
    simp only [Multiset.toFinset_add, Finset.mem_union, Multiset.mem_toFinset, Finset.mem_insert,
      Multiset.mem_nsmul, Multiset.mem_singleton]
    tauto
  refine ⟨h4, r0, r1, e, ?_⟩
  rw [e, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, h4]
  · rwa [Multiset.mem_toFinset]
  · rw [Finset.mem_insert, Multiset.mem_toFinset]
    rintro (h | h)
    · exact absurd h (by norm_num)
    · exact r0 h

/-- **The dimension bookkeeping of the six blocks:** `dim H^ev(X̃) = 36 = 27 + 9`
(`H^ev(X)` and one copy of `H^•(S)`); `36 = 24 + 1 + 1 + 1 + 1 + 8` (the atom, four simple
eigenvalues, the block of rank `8`); `24 = 22 + 2` (`π^*H⁴_prim(X)` and the non-semisimple ambient
part) and `8 = 6 + 2` (the classes `j_*p^*α`, `α ∈ c₁(S)^⊥ ≅ E₆`, and the ambient part); and
`8 = 2 + 2 + 1 + 1 + 1 + 1` (the ambient classes: a Jordan block of size `2` at each of `0` and
`1`, and the four simple eigenvalues).

Follow-on paper: `gc:prop:dp3`(2) -/
theorem dims : (36 : ℕ) = 27 + 9 ∧ (36 : ℕ) = 24 + 1 + 1 + 1 + 1 + 8 ∧ (24 : ℕ) = 22 + 2 ∧
    (8 : ℕ) = 6 + 2 ∧ (8 : ℕ) = 2 + 2 + 1 + 1 + 1 + 1 := by norm_num

/-- **The exponent equation of the block of `0`:** the three lowest equations give `η = 1 − a` on
`c₀ = s^{1−a}`, and `(3η + 1)(3η + 2)(a + 2η)²` at `η = 1 − a` is `(3a − 4)(3a − 5)(a − 2)²`,
which vanishes exactly for `a ∈ {4/3, 5/3, 2}`. The root `a = 2` is not the exponent of a charge
(by the formal reduction in the proof of `gc:prop:dp3`(3)), so the exponents are `4/3`, `5/3`.

Follow-on paper: `gc:prop:dp3`(3) -/
theorem exponent_zero_block (a : ℚ) :
    (3 * (1 - a) + 1) * (3 * (1 - a) + 2) * (a + 2 * (1 - a)) ^ 2 =
      (3 * a - 4) * (3 * a - 5) * (a - 2) ^ 2 ∧
    ((3 * a - 4) * (3 * a - 5) * (a - 2) ^ 2 = 0 ↔ a = 4 / 3 ∨ a = 5 / 3 ∨ a = 2) := by
  refine ⟨by ring, ?_⟩
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linarith
      · right; left; linarith
    · right; right; nlinarith [pow_eq_zero_iff (n := 2) (a := a - 2) two_ne_zero |>.mp h]
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- **The exponents of the atom block:** on `c₀ = s^{−a/3}`, `(3η + 1)(3η + 2)` at `η = −a/3` is
`(a − 1)(a − 2)`, which vanishes exactly for `a ∈ {1, 2}`.

Follow-on paper: `gc:prop:dp3`(3) -/
theorem exponent_atom_block (a : ℚ) :
    (3 * (-a / 3) + 1) * (3 * (-a / 3) + 2) = (a - 1) * (a - 2) ∧
    ((a - 1) * (a - 2) = 0 ↔ a = 1 ∨ a = 2) := by
  refine ⟨by ring, ?_⟩
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

end K3Atoms.GeneralCentres.CubicSurface
