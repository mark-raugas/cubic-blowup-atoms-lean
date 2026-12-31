/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# General centres: `E₆` is not a sublattice of a standard lattice `ℤⁿ`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Proposition
`gc:prop:dp3` (a cubic surface as centre) and the lattice argument after its proof, beyond
arXiv:2608.12191: the Euler form on the classes `Φ(x)`, `ch(x) = (0, α, 0)`, `α ∈ c₁(S)^⊥`, of the
blow-up along a cubic surface is the `E₆` Cartan form, and eight completely orthogonal exceptional
objects would embed it isometrically in `(ℤ⁸, id)`. This is impossible: there are no six vectors in
`ℤⁿ` (any `n`, in particular `n = 8`) whose Gram matrix under the standard form is the `E₆` Cartan
matrix. As controls, `A₅` and `D₅` do embed in `ℤ⁸`.

## Main definitions

* `oddSupp x`: the set of coordinates of `x ∈ ℤⁿ` that are odd;
* `cartanE6`, `cartanA5`, `cartanD5`: the Cartan matrices (`E₆`: chain `0 − 1 − 2 − 3 − 4`,
  node `5` attached to `2`; `D₅`: chain `0 − 1 − 2 − 3`, node `4` attached to `2`).

## Main results

* `dotProduct_cast_zmod_two`: `x · y ≡ #(oddSupp x ∩ oddSupp y) (mod 2)`;
* `card_oddSupp_of_norm_two`: a vector of norm `2` has exactly two odd coordinates;
* `two_of_three_eq`: three `2`-sets each meeting a `2`-set `A` in an odd number of points, and
  pairwise meeting in an even number, have two members equal;
* `not_E6_embedding`: no `v : Fin 6 → ℤⁿ` with `vᵢ · vⱼ = (E₆)ᵢⱼ`; `not_E6_embedding_eight`
  (`n = 8`);
* `A5_embedding`, `D5_embedding`: explicit vectors of `ℤ⁸` with the Cartan matrices of `A₅`, `D₅`.

## Implementation notes

The proof is a parity argument instead of a search: the branch node `a` and its three
neighbours `b, c, d` have norm `2`, so each has two odd coordinates, and the inner products
`a·b, a·c, a·d = −1`, `b·c, b·d, c·d = 0` force two of `b, c, d` to agree modulo `2`; if
`b ≡ c (mod 2)`, the end node `y` next to `b` has `y·b + y·c` even, but it is `−1 + 0`.

## References

* Bourbaki, *Groupes et algèbres de Lie*, Ch. VI, Planches (Cartan matrices).
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.E6

open Finset Matrix

variable {n : ℕ}

/-- The odd coordinates of `x ∈ ℤⁿ`. -/
def oddSupp (x : Fin n → ℤ) : Finset (Fin n) := univ.filter fun i ↦ Odd (x i)

/-- `(k : ZMod 2) = 1` for odd `k`, `0` for even `k`. -/
theorem intCast_zmod_two (k : ℤ) : ((k : ℤ) : ZMod 2) = if Odd k then 1 else 0 := by
  split_ifs with h
  · exact ZMod.intCast_eq_one_iff_odd.mpr h
  · exact ZMod.intCast_eq_zero_iff_even.mpr (Int.not_odd_iff_even.mp h)

/-- **`x · y ≡ #(oddSupp x ∩ oddSupp y) (mod 2)`.** -/
theorem dotProduct_cast_zmod_two (x y : Fin n → ℤ) :
    ((x ⬝ᵥ y : ℤ) : ZMod 2) = ((oddSupp x ∩ oddSupp y).card : ZMod 2) := by
  rw [dotProduct, Int.cast_sum, oddSupp, oddSupp, ← filter_and, card_eq_sum_ones, Nat.cast_sum,
    sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, intCast_zmod_two, intCast_zmod_two]
  by_cases hx : Odd (x i) <;> by_cases hy : Odd (y i) <;> simp [hx, hy]

/-- **A vector of norm `2` has exactly two odd coordinates.** -/
theorem card_oddSupp_of_norm_two {x : Fin n → ℤ} (h : x ⬝ᵥ x = 2) : (oddSupp x).card = 2 := by
  -- at most two: each odd coordinate contributes at least `1`
  have hle : ((oddSupp x).card : ℤ) ≤ 2 := by
    rw [← h, dotProduct, card_eq_sum_ones, Nat.cast_sum]
    calc ∑ i ∈ oddSupp x, ((1 : ℕ) : ℤ) ≤ ∑ i ∈ oddSupp x, x i * x i := by
          refine sum_le_sum fun i hi ↦ ?_
          have ho : Odd (x i) := (mem_filter.mp hi).2
          have h0 : x i ≠ 0 := fun h0 ↦ by rw [h0] at ho; exact Int.not_odd_zero ho
          push_cast
          nlinarith [Int.one_le_abs h0, abs_mul_abs_self (x i)]
      _ ≤ ∑ i, x i * x i :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ mul_self_nonneg _
  -- even
  have hev : ((oddSupp x).card : ZMod 2) = 0 := by
    have := dotProduct_cast_zmod_two x x
    rw [h, inter_self] at this
    rw [← this]; rfl
  -- not zero: otherwise every coordinate is even and `4 ∣ x · x`
  have hne : (oddSupp x).card ≠ 0 := by
    intro h0
    have hall : ∀ i, Even (x i) := fun i ↦ by
      by_contra hi
      have : i ∈ oddSupp x := mem_filter.mpr ⟨mem_univ _, Int.not_even_iff_odd.mp hi⟩
      rw [card_eq_zero.mp h0] at this
      exact absurd this (notMem_empty i)
    have h4 : (4 : ℤ) ∣ x ⬝ᵥ x := by
      refine dvd_sum fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := hall i
      exact ⟨m * m, by rw [hm]; ring⟩
    rw [h] at h4
    norm_num at h4
  have hle' : (oddSupp x).card ≤ 2 := by exact_mod_cast hle
  interval_cases hc : (oddSupp x).card
  · exact absurd rfl hne
  · exact absurd hev (by decide)
  · rfl

/-- Two `2`-sets with an even, nonzero number of common points are equal. -/
theorem eq_of_card_inter {X Y : Finset (Fin n)} (hX : X.card = 2) (hY : Y.card = 2)
    (hne : (X ∩ Y).Nonempty) (hev : Even (X ∩ Y).card) : X = Y := by
  have h1 : 1 ≤ (X ∩ Y).card := hne.card_pos
  have h2 : (X ∩ Y).card ≤ 2 := hX ▸ card_le_card inter_subset_left
  have h3 : (X ∩ Y).card = 2 := by
    interval_cases hc : (X ∩ Y).card
    · exact absurd hev (by decide)
    · rfl
  have eX : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by rw [hX, h3])
  have eY : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by rw [hY, h3])
  rw [← eX, eY]

/-- A `2`-set meeting `{i, j}` in an odd number of points meets it in `i` or in `j`. -/
theorem inter_pair {X : Finset (Fin n)} {i j : Fin n} (hij : i ≠ j) (hX : X.card = 2)
    (hodd : Odd (X ∩ {i, j}).card) : (i ∈ X ∧ j ∉ X) ∨ (j ∈ X ∧ i ∉ X) := by
  have hle : (X ∩ {i, j}).card ≤ 2 := hX ▸ card_le_card inter_subset_left
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · exfalso
    have : X ∩ {i, j} = {i, j} := by
      ext k; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, card_pair hij] at hodd
    exact absurd hodd (by decide)
  · exact Or.inl ⟨hi, hj⟩
  · exact Or.inr ⟨hj, hi⟩
  · exfalso
    have : X ∩ {i, j} = ∅ := by
      ext k; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hk, rfl | rfl⟩ <;> contradiction
    rw [this] at hodd
    simp at hodd

/-- **Two of three `2`-sets agree** if each meets the `2`-set `A` in an odd number of points
and any two of them meet in an even number of points. -/
theorem two_of_three_eq {A B C D : Finset (Fin n)} (hA : A.card = 2) (hB : B.card = 2)
    (hC : C.card = 2) (hD : D.card = 2) (hAB : Odd (B ∩ A).card) (hAC : Odd (C ∩ A).card)
    (hAD : Odd (D ∩ A).card) (hBC : Even (B ∩ C).card) (hBD : Even (B ∩ D).card)
    (hCD : Even (C ∩ D).card) : B = C ∨ B = D ∨ C = D := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hA
  have key : ∀ {X Y : Finset (Fin n)}, X.card = 2 → Y.card = 2 → Even (X ∩ Y).card →
      ∀ k, k ∈ X → k ∈ Y → X = Y := fun hX hY hev k hkX hkY ↦
    eq_of_card_inter hX hY ⟨k, mem_inter.mpr ⟨hkX, hkY⟩⟩ hev
  rcases inter_pair hij hB hAB with ⟨b1, -⟩ | ⟨b1, -⟩ <;>
    rcases inter_pair hij hC hAC with ⟨c1, -⟩ | ⟨c1, -⟩ <;>
    rcases inter_pair hij hD hAD with ⟨d1, -⟩ | ⟨d1, -⟩
  all_goals first
    | exact Or.inl (key hB hC hBC _ b1 c1)
    | exact Or.inr (Or.inl (key hB hD hBD _ b1 d1))
    | exact Or.inr (Or.inr (key hC hD hCD _ c1 d1))

/-- The Cartan matrix of `E₆`: chain `0 − 1 − 2 − 3 − 4`, node `5` attached to `2`. -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0; 0, -1, 2, -1, 0, -1; 0, 0, -1, 2, -1, 0;
    0, 0, 0, -1, 2, 0; 0, 0, -1, 0, 0, 2]

/-- The parity of an inner product. -/
theorem odd_card_of_dot {x y : Fin n → ℤ} {k : ℤ} (h : x ⬝ᵥ y = k) (hk : Odd k) :
    Odd (oddSupp x ∩ oddSupp y).card := by
  have e := dotProduct_cast_zmod_two x y
  rw [h, ZMod.intCast_eq_one_iff_odd.mpr hk] at e
  exact ZMod.natCast_eq_one_iff_odd.mp e.symm

theorem even_card_of_dot {x y : Fin n → ℤ} (h : x ⬝ᵥ y = 0) :
    Even (oddSupp x ∩ oddSupp y).card := by
  have e := dotProduct_cast_zmod_two x y
  rw [h, Int.cast_zero] at e
  exact ZMod.natCast_eq_zero_iff_even.mp e.symm

/-- If `oddSupp b = oddSupp c`, then `y · b + y · c` is even. -/
theorem dot_add_even {y b c : Fin n → ℤ} (h : oddSupp b = oddSupp c) :
    (((y ⬝ᵥ b + y ⬝ᵥ c : ℤ)) : ZMod 2) = 0 := by
  rw [Int.cast_add, dotProduct_cast_zmod_two, dotProduct_cast_zmod_two, h]
  generalize ((oddSupp y ∩ oddSupp c).card : ZMod 2) = t
  revert t; decide

/-- **`E₆` is not a sublattice of `(ℤⁿ, id)`:** there are no six vectors of `ℤⁿ` whose Gram
matrix under the standard form is the Cartan matrix of `E₆`.

Follow-on paper: `gc:prop:dp3` (the lattice argument after the proof) -/
theorem not_E6_embedding (v : Fin 6 → Fin n → ℤ) : ¬ ∀ i j, v i ⬝ᵥ v j = cartanE6 i j := by
  intro h
  have g : ∀ i j, v i ⬝ᵥ v j = cartanE6 i j := h
  simp only [cartanE6] at g
  -- branch node `a = v 2`, neighbours `b = v 1`, `c = v 3`, `d = v 5`, ends `y = v 0`, `z = v 4`
  have nA := card_oddSupp_of_norm_two (by simpa using g 2 2)
  have nB := card_oddSupp_of_norm_two (by simpa using g 1 1)
  have nC := card_oddSupp_of_norm_two (by simpa using g 3 3)
  have nD := card_oddSupp_of_norm_two (by simpa using g 5 5)
  have oAB := odd_card_of_dot (k := -1) (by simpa using g 1 2) (by decide)
  have oAC := odd_card_of_dot (k := -1) (by simpa using g 3 2) (by decide)
  have oAD := odd_card_of_dot (k := -1) (by simpa using g 5 2) (by decide)
  have eBC := even_card_of_dot (by simpa using g 1 3)
  have eBD := even_card_of_dot (by simpa using g 1 5)
  have eCD := even_card_of_dot (by simpa using g 3 5)
  have hm1 : (((-1 + 0 : ℤ)) : ZMod 2) ≠ 0 := by decide
  rcases two_of_three_eq nA nB nC nD oAB oAC oAD eBC eBD eCD with e | e | e
  · have := dot_add_even (y := v 0) e
    rw [show v 0 ⬝ᵥ v 1 = -1 by simpa using g 0 1, show v 0 ⬝ᵥ v 3 = 0 by simpa using g 0 3]
      at this
    exact hm1 this
  · have := dot_add_even (y := v 0) e
    rw [show v 0 ⬝ᵥ v 1 = -1 by simpa using g 0 1, show v 0 ⬝ᵥ v 5 = 0 by simpa using g 0 5]
      at this
    exact hm1 this
  · have := dot_add_even (y := v 4) e
    rw [show v 4 ⬝ᵥ v 3 = -1 by simpa using g 4 3, show v 4 ⬝ᵥ v 5 = 0 by simpa using g 4 5]
      at this
    exact hm1 this

/-- **No six vectors in `ℤ⁸` with the `E₆` Cartan matrix as Gram matrix.**

Follow-on paper: `gc:prop:dp3` (the lattice argument after the proof) -/
theorem not_E6_embedding_eight : ¬ ∃ v : Fin 6 → Fin 8 → ℤ, ∀ i j, v i ⬝ᵥ v j = cartanE6 i j :=
  fun ⟨v, h⟩ ↦ not_E6_embedding v h

/-- The Cartan matrix of `A₅`. -/
def cartanA5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 2, -1; 0, 0, 0, -1, 2]

/-- The Cartan matrix of `D₅`: chain `0 − 1 − 2 − 3`, node `4` attached to `2`. -/
def cartanD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, -1; 0, 0, -1, 2, 0; 0, 0, -1, 0, 2]

/-- `e₀ − e₁, …, e₄ − e₅` in `ℤ⁸`. -/
def vA5 : Fin 5 → Fin 8 → ℤ :=
  ![![1, -1, 0, 0, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0]]

/-- `e₀ − e₁, e₁ − e₂, e₂ − e₃, e₃ − e₄, e₃ + e₄` in `ℤ⁸`. -/
def vD5 : Fin 5 → Fin 8 → ℤ :=
  ![![1, -1, 0, 0, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0]]

/-- **`A₅` and `D₅` embed in `(ℤ⁸, id)`** (controls for `not_E6_embedding_eight`).

Follow-on paper: `gc:prop:dp3` (the lattice argument after the proof) -/
theorem A5_embedding : ∀ i j, vA5 i ⬝ᵥ vA5 j = cartanA5 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem D5_embedding : ∀ i j, vD5 i ⬝ᵥ vD5 j = cartanD5 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

end K3Atoms.GeneralCentres.E6
