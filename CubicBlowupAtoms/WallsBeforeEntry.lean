/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Walls before entry: the sharp criterion and the cubic threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the sharp form
of the entry criterion `prop:entry-criterion` (thresholds `1 - d` in place of `2 - d`), the two
inequalities of the cubic threefold, the shape of the glued region, and the elementary steps behind
the sharp entry time. The categorical and analytic inputs (gluing of hearts, stability of the
projections, error bounds for the central charges) are not formalized; they enter as hypotheses.

## Conventions

A heart `P(ψ, ψ+1]` contains exactly one shift `E[k]` of a stable object `E` of phase `φ`, the one
with `ψ < φ + k ≤ ψ + 1`; `shiftIn φ ψ` is this `k`. The gluing conditions for the heart
`P(ψ, ψ+1]` are

* atom to exceptional (`B = i^! E` semistable of phase `α`, `E` of phase `a`):
  `α + shiftIn a ψ ≤ ψ`;
* exceptional to atom (`B = i^* E` semistable of phase `β`, `E` of phase `b`):
  `ψ + 1 < β + shiftIn b ψ`;
* exceptional `E_i` to exceptional `E_j` with `Hom^k(E_i, E_j) = 0` for `k < d`:
  `shiftIn φ_j ψ - shiftIn φ_i ψ < d`.

## Main results

* `shiftIn_spec`, `shiftIn_unique`: the shift in the heart;
* `atom_exc_all_hearts_iff`, `exc_atom_all_hearts_iff`, `exc_exc_all_hearts_iff`: each gluing
  condition holds in every heart iff the corresponding gap is at least `1` (resp. `1 - d`): the
  sharp criterion (`walls:prop:sharp`);
* `gap_c_gt_three`: for the threefold, `g_c = g_a + g_b + (α - β)` with `α - β > 1`, so the third
  inequality follows from the other two (`walls:lem:two`(1));
* `glued_iff`: for `1 < α - β < 2`, a glued heart exists iff `g_a > 0`, `g_b > 0` and `g_c > 2`
  (`walls:lem:two`(2), all cases); `glued_both_small_iff` is the reduced form used when both gaps
  are less than `1`;
* `heart_top_glued_iff`, `heart_bottom_glued_iff`: the heart `P(α, α+1]` is glued iff `g_a > 0`
  and `α - b ≥ 2`, the heart `P[β, β+1)` iff `g_b > 0` and `a - β ≥ 2` (`walls:lem:hearts`);
  `wall_b_heart_iff`: on the wall `g_b = 1` the second condition is `g_c ≥ 3`;
* `twisted_window`, `twisted_third_inequality`, `twisted_heart`: for the decomposition
  `⟨Ku, 𝒪, 𝒪(1)⟩` the inequality of the pair `(Ku, 𝒪(1))` follows from the other two
  (`walls:prop:twisted`);
* `sector_norm_le`, `support_of_sector`: vectors in a sector of opening less than `π` do not
  cancel; the support property of a glued condition (`walls:lem:glued`(2));
* `serre_phase_lt_two`, `serre_phase_gt_one`: a phase function with `f³ = (· + 5)` satisfies
  `φ + 1 < f φ < φ + 2` (used for `Hom^{≥2} = 0` between stable objects of `Ku(Y)`);
* `chiKu`, `norm_nine_div_three`, `chiKu_Ba_shift`: the Euler form of `Ku(Y)` in the basis
  `v = [I_ℓ]`, `w = [i^!𝒪]/3`; a class of norm `9` is `3` times a class of norm `1`;
  `χ(x, [B_a[1]]) = 3b`;
* `GapBound`, `GapBound.gt_one`, `GapBound.root_scaling`: an explicit bound
  `|g(t) - (r t + β)| ≤ e(t)` with `e` antitone gives `g > 1` after an explicit time, and at a
  time with `g = 1` it gives `|r t - (1 - β)| ≤ e(t)`; `threefold_intercept_range`,
  `threefold_order_of_walls`: the constants of the threefold (leading order);
* `geometric_window_leading`: at leading order the canonical path meets the geometric window iff
  `θ > π/10`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Proposition
  `prop:entry-criterion`, Theorem `thm:entry-explicit`; `walls:prop:sharp`, `walls:lem:glued`,
  `walls:lem:two`, `walls:lem:hearts`, `walls:prop:twisted`, `walls:prop:dense`,
  `walls:thm:Y-entry`, `walls:rem:picture`
* arXiv:2608.12191v4, Conjectures `conj:threefold`, `conj:chamber`
* J. Collins, A. Polishchuk, *Gluing stability conditions*, Adv. Theor. Math. Phys. 14 (2010)
-/

@[expose] public section

namespace K3Atoms.WallsBeforeEntry

/-! ### The shift in a heart -/

/-- The shift `k` with `ψ < φ + k ≤ ψ + 1`. -/
noncomputable def shiftIn (φ ψ : ℝ) : ℤ := ⌊ψ + 1 - φ⌋

theorem shiftIn_spec (φ ψ : ℝ) : ψ < φ + shiftIn φ ψ ∧ φ + shiftIn φ ψ ≤ ψ + 1 := by
  unfold shiftIn
  have h1 := Int.floor_le (ψ + 1 - φ)
  have h2 := Int.lt_floor_add_one (ψ + 1 - φ)
  constructor <;> linarith

theorem shiftIn_unique {φ ψ : ℝ} {k : ℤ} (h1 : ψ < φ + k) (h2 : φ + k ≤ ψ + 1) :
    k = shiftIn φ ψ := by
  unfold shiftIn
  symm
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-! ### The sharp criterion: a gluing condition in every heart -/

/-- Atom to exceptional: `Hom^{≤0}(P_τ(ψ,ψ+1], E[k]) = 0` in every heart iff the gap
`φ(E) - φ(i^!E)` is at least `1`. -/
theorem atom_exc_all_hearts_iff (a α : ℝ) :
    (∀ ψ : ℝ, α + shiftIn a ψ ≤ ψ) ↔ 1 ≤ a - α := by
  constructor
  · intro h
    have h0 := h (a - 1)
    have hk : shiftIn a (a - 1) = 0 := by
      symm
      apply shiftIn_unique <;> norm_num
    rw [hk] at h0
    simp only [Int.cast_zero, add_zero] at h0
    linarith
  · intro h ψ
    have := (shiftIn_spec a ψ).2
    linarith

/-- Exceptional to atom: `Hom^{≤0}(E[k], P_τ(ψ,ψ+1]) = 0` in every heart iff the gap
`φ(i^*E) - φ(E)` is at least `1`. -/
theorem exc_atom_all_hearts_iff (b β : ℝ) :
    (∀ ψ : ℝ, ψ + 1 < β + shiftIn b ψ) ↔ 1 ≤ β - b := by
  constructor
  · intro h
    by_contra hlt
    have hlt := not_le.mp hlt
    -- choose `ψ = b - ε` with `0 < ε ≤ 1` and `ε ≤ (b + 1 - β)/2`
    set ε : ℝ := min 1 ((b + 1 - β) / 2) with hε
    have hε0 : 0 < ε := by
      rw [hε]; exact lt_min one_pos (by linarith)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (b + 1 - β) / 2 := min_le_right _ _
    have h0 := h (b - ε)
    have hk : shiftIn b (b - ε) = 0 := by
      symm
      apply shiftIn_unique
      · simp only [Int.cast_zero, add_zero]; linarith
      · simp only [Int.cast_zero, add_zero]; linarith
    rw [hk] at h0
    simp only [Int.cast_zero, add_zero] at h0
    linarith
  · intro h ψ
    have := (shiftIn_spec b ψ).1
    linarith

/-- Exceptional to exceptional, with `Hom^k(E_i, E_j) = 0` for `k < d`:
`Hom^{≤0}(E_i[k_i], E_j[k_j]) = 0` in every heart iff `φ(E_j) - φ(E_i) ≥ 1 - d`. -/
theorem exc_exc_all_hearts_iff (φi φj : ℝ) (d : ℤ) :
    (∀ ψ : ℝ, shiftIn φj ψ - shiftIn φi ψ < d) ↔ (1 : ℝ) - d ≤ φj - φi := by
  constructor
  · intro h
    have h0 := h (φj - 1)
    have hk : shiftIn φj (φj - 1) = 0 := by
      symm
      apply shiftIn_unique <;> norm_num
    rw [hk] at h0
    have hs := (shiftIn_spec φi (φj - 1)).2
    have h1 : -shiftIn φi (φj - 1) + 1 ≤ d := by omega
    have h2 : (-(shiftIn φi (φj - 1) : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h1
    linarith
  · intro h ψ
    -- `k_j ≤ ψ + 1 - φj` and `k_i > ψ - φi`, so `k_j - k_i < 1 - (φj - φi) ≤ d`
    have hj := (shiftIn_spec φj ψ).2
    have hi := (shiftIn_spec φi ψ).1
    have h4 : ((shiftIn φj ψ - shiftIn φi ψ : ℤ) : ℝ) < (d : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h4

/-! ### The cubic threefold: two inequalities and the glued region -/

/-- With `g_a = a - α`, `g_b = β - b` and `α - β > 1` (the projections `i^!𝒪` and `i^*𝒪(-1)`
differ by `Ψ` and a shift by `-2`), the gap `g_c = a - b` exceeds `3` once `g_a, g_b ≥ 1`. -/
theorem gap_c_gt_three {a b α β : ℝ} (hαβ : 1 < α - β) (ha : 1 ≤ a - α) (hb : 1 ≤ β - b) :
    3 < a - b := by linarith

/-- The same identity gives `g_c > 2` as soon as one of the two gaps is at least `1` and the
other is positive. -/
theorem gap_c_gt_two {a b α β : ℝ} (hαβ : 1 < α - β) (ha : 0 < a - α) (hb : 1 ≤ β - b) :
    2 < a - b := by linarith

/-- Reduced form of `glued_iff`. The predicate keeps the three gluing conditions `α ≤ ψ < a`,
`b + m - 1 ≤ ψ < β + m - 1`, `1 ≤ m` and omits the two membership constraints `a - 1 ≤ ψ` and
`ψ < b + m` of a heart `P(ψ, ψ+1]` containing `𝒪` and `𝒪(-1)[m]`. For positive gaps and
`1 < α - β < 2` it holds iff `a - b > 2`. When both gaps are less than `1` the omitted
constraints hold for the witness `ψ = max α (b + 2)`, `m = 3`, so the predicate then agrees with
that of `glued_iff`. -/
theorem glued_both_small_iff {a b α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2)
    (ha0 : 0 < a - α) (hb0 : 0 < β - b) :
    (∃ (m : ℤ) (ψ : ℝ), 1 ≤ m ∧ α ≤ ψ ∧ ψ < a ∧ b + m - 1 ≤ ψ ∧ ψ < β + m - 1) ↔ 2 < a - b := by
  constructor
  · rintro ⟨m, ψ, _, h1, h2, h3, h4⟩
    have hm : (2 : ℝ) < m := by linarith
    have hm' : (3 : ℤ) ≤ m := by
      have : (2 : ℤ) < m := by exact_mod_cast hm
      omega
    have hm'' : (3 : ℝ) ≤ m := by exact_mod_cast hm'
    linarith
  · intro h
    refine ⟨3, max α (b + 2), by norm_num, le_max_left _ _, ?_, ?_, ?_⟩
    · exact max_lt (by linarith) (by linarith)
    · have := le_max_right α (b + 2)
      push_cast; linarith
    · push_cast
      exact max_lt (by linarith) (by linarith)

/-- `walls:lem:two`(2), all cases. A heart `P(ψ, ψ+1]` containing `𝒪` and `𝒪(-1)[m]`
(`a - 1 ≤ ψ < a`, `b + m - 1 ≤ ψ < b + m`) is glued along `⟨𝒪(-1), Ku, 𝒪⟩` iff `α ≤ ψ`,
`ψ < β + m - 1` and `1 ≤ m`. For `1 < α - β < 2` such `m`, `ψ` exist iff `g_a > 0`, `g_b > 0`
and `g_c > 2`. -/
theorem glued_iff {a b α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2) :
    (∃ (m : ℤ) (ψ : ℝ), 1 ≤ m ∧ α ≤ ψ ∧ a - 1 ≤ ψ ∧ ψ < a ∧ b + m - 1 ≤ ψ ∧ ψ < b + m ∧
        ψ < β + m - 1) ↔ 0 < a - α ∧ 0 < β - b ∧ 2 < a - b := by
  constructor
  · rintro ⟨m, ψ, _, h1, _, h2, h3, _, h4⟩
    have hm : (2 : ℝ) < m := by linarith
    have hm' : (3 : ℤ) ≤ m := by
      have : (2 : ℤ) < m := by exact_mod_cast hm
      omega
    have hm'' : (3 : ℝ) ≤ m := by exact_mod_cast hm'
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    -- an integer `m` with `max (α - β + 1) (g_c - min g_a g_b 1) < m < g_c + 1`
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ : ∃ m : ℤ, α - β + 1 < (m : ℝ) ∧ a - b - 1 < (m : ℝ) ∧
        α - b < (m : ℝ) ∧ a - β < (m : ℝ) ∧ (m : ℝ) < a - b + 1 := by
      set μ : ℝ := min (a - α) (min (β - b) 1) with hμ
      have hμ0 : 0 < μ := lt_min ha (lt_min hb one_pos)
      have hμa : μ ≤ a - α := min_le_left _ _
      have hμb : μ ≤ β - b := (min_le_right _ _).trans (min_le_left _ _)
      have hμ1 : μ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      by_cases hcase : a - b - μ < α - β + 1
      · refine ⟨3, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
      · have hcase := not_lt.mp hcase
        have h1 := Int.floor_le (a - b - μ)
        have h2 := Int.lt_floor_add_one (a - b - μ)
        refine ⟨⌊a - b - μ⌋ + 1, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
    have hm0 : (1 : ℤ) ≤ m := by
      have : (2 : ℝ) < m := by linarith
      have : (2 : ℤ) < m := by exact_mod_cast this
      omega
    refine ⟨m, max α (max (a - 1) (b + m - 1)), hm0, le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    · exact max_lt (by linarith) (max_lt (by linarith) (by linarith))

/-! ### Two hearts of the cubic threefold (`walls:lem:hearts`) -/

/-- The shift `k` with `ψ ≤ φ + k < ψ + 1`, for the hearts `P[ψ, ψ+1)`. -/
noncomputable def shiftInL (φ ψ : ℝ) : ℤ := ⌈ψ - φ⌉

theorem shiftInL_spec (φ ψ : ℝ) : ψ ≤ φ + shiftInL φ ψ ∧ φ + shiftInL φ ψ < ψ + 1 := by
  unfold shiftInL
  have h1 := Int.le_ceil (ψ - φ)
  have h2 := Int.ceil_lt_add_one (ψ - φ)
  constructor <;> linarith

/-- The heart `P(α, α+1]`, in which `B_a[1]` has the largest phase. With `n`, `m` the shifts of
`𝒪` and `𝒪(-1)` in it, the gluing conditions are `α + n ≤ α` (atom to `𝒪`), `α + 1 < β + m`
(`𝒪(-1)` to atom) and `n < m` (`𝒪(-1)` to `𝒪`, the morphisms being in degree `0`). For
`1 < α - β < 2` they hold iff `g_a > 0` and `α - b ≥ 2`. -/
theorem heart_top_glued_iff {a b α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2) :
    (α + shiftIn a α ≤ α ∧ α + 1 < β + shiftIn b α ∧ shiftIn a α < shiftIn b α) ↔
      0 < a - α ∧ 2 ≤ α - b := by
  have ha := shiftIn_spec a α
  have hb := shiftIn_spec b α
  constructor
  · rintro ⟨h1, h2, _⟩
    have hm : (2 : ℝ) < shiftIn b α := by linarith
    have hm' : (3 : ℤ) ≤ shiftIn b α := by
      have : (2 : ℤ) < shiftIn b α := by exact_mod_cast hm
      omega
    have hm'' : (3 : ℝ) ≤ shiftIn b α := by exact_mod_cast hm'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hn : shiftIn a α ≤ 0 := by
      have : (shiftIn a α : ℝ) < 1 := by linarith
      have : shiftIn a α < 1 := by exact_mod_cast this
      omega
    have hm : (3 : ℤ) ≤ shiftIn b α := by
      by_contra h
      have h' : shiftIn b α ≤ 2 := by omega
      have h'' : (shiftIn b α : ℝ) ≤ 2 := by exact_mod_cast h'
      linarith
    have hn' : (shiftIn a α : ℝ) ≤ 0 := by exact_mod_cast hn
    have hm' : (3 : ℝ) ≤ shiftIn b α := by exact_mod_cast hm
    exact ⟨by linarith, by linarith, by omega⟩

/-- The heart `P[β, β+1)`, in which `B_b` has the smallest phase. With `n`, `m` the shifts of
`𝒪` and `𝒪(-1)` in it, the gluing conditions are `α + n < β` (atom to `𝒪`), `β + 1 ≤ β + m`
(`𝒪(-1)` to atom) and `n < m`. For `1 < α - β < 2` they hold iff `g_b > 0` and `a - β ≥ 2`. -/
theorem heart_bottom_glued_iff {a b α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2) :
    (α + shiftInL a β < β ∧ β + 1 ≤ β + shiftInL b β ∧ shiftInL a β < shiftInL b β) ↔
      0 < β - b ∧ 2 ≤ a - β := by
  have ha := shiftInL_spec a β
  have hb := shiftInL_spec b β
  constructor
  · rintro ⟨h1, h2, _⟩
    have hn : (shiftInL a β : ℝ) < -1 := by linarith
    have hn' : shiftInL a β ≤ -2 := by
      have : shiftInL a β < -1 := by exact_mod_cast hn
      omega
    have hn'' : (shiftInL a β : ℝ) ≤ -2 := by exact_mod_cast hn'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hm : (1 : ℤ) ≤ shiftInL b β := by
      have : (0 : ℝ) < shiftInL b β := by linarith
      have : (0 : ℤ) < shiftInL b β := by exact_mod_cast this
      omega
    have hn : shiftInL a β ≤ -2 := by
      have : (shiftInL a β : ℝ) < -1 := by linarith
      have : shiftInL a β < -1 := by exact_mod_cast this
      omega
    have hm' : (1 : ℝ) ≤ shiftInL b β := by exact_mod_cast hm
    have hn' : (shiftInL a β : ℝ) ≤ -2 := by exact_mod_cast hn
    exact ⟨by linarith, by linarith, by omega⟩

/-- In terms of the gaps: `α - b ≥ 2` is `g_c ≥ g_a + 2`, and `a - β ≥ 2` is `g_c ≥ g_b + 2`. -/
theorem heart_conditions_gaps (a b α β : ℝ) :
    (2 ≤ α - b ↔ (a - α) + 2 ≤ a - b) ∧ (2 ≤ a - β ↔ (β - b) + 2 ≤ a - b) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- On the wall `g_b = 1` the heart `P[β, β+1)` is glued iff `g_c ≥ 3`. -/
theorem wall_b_heart_iff {a b β : ℝ} (h : β - b = 1) : 2 ≤ a - β ↔ 3 ≤ a - b := by
  constructor <;> intro h' <;> linarith

/-- If one of the two gaps is at least `1`, the heart of the other projection is glued:
`g_b ≥ 1` gives `α - b ≥ 2`, and `g_a ≥ 1` gives `a - β ≥ 2`. -/
theorem heart_of_other_gap {a b α β : ℝ} (hαβ1 : 1 < α - β) :
    (1 ≤ β - b → 2 ≤ α - b) ∧ (1 ≤ a - α → 2 ≤ a - β) := by
  constructor <;> intro h <;> linarith

/-! ### The decomposition `⟨Ku, 𝒪, 𝒪(1)⟩` (`walls:prop:twisted`) -/

/-- `i^!𝒪(1)` is an extension of `B_b[2]` by `B_a^5`: its Harder–Narasimhan phases lie in
`[α, β + 2]`, an interval of positive length less than `1`. -/
theorem twisted_window {α β : ℝ} (hαβ1 : 1 < α - β) (hαβ2 : α - β < 2) :
    0 < (β + 2) - α ∧ (β + 2) - α < 1 := by
  constructor <;> linarith

/-- With `g_0 = a - α ≥ 1`, `g_01 = c - a ≥ 1` and `φ⁺(i^!𝒪(1)) ≤ β + 2`, the inequality of the
pair `(Ku, 𝒪(1))` holds strictly: `c - φ⁺(i^!𝒪(1)) > 1`. -/
theorem twisted_third_inequality {a c α β φp : ℝ} (hαβ1 : 1 < α - β) (h0 : 1 ≤ a - α)
    (h01 : 1 ≤ c - a) (hφ : φp ≤ β + 2) : 1 < c - φp := by linarith

/-- For `0 < g_0 < 1` the heart `P(α, α+1]` contains `𝒪`, and the gluing conditions for the
pairs `(𝒪, 𝒪(1))` and `(Ku, 𝒪(1))` in it both hold once `g_0 + g_01 > 1`, that is, once the
phase `c` of `𝒪(1)` exceeds `α + 1`: the shift `m` of `𝒪(1)` is negative, and
`φ⁺(i^!𝒪(1)) + m ≤ α`. -/
theorem twisted_heart {c α β φp : ℝ} (hαβ1 : 1 < α - β) (hc : 1 < c - α) (hφ : φp ≤ β + 2) :
    shiftIn c α < 0 ∧ φp + shiftIn c α ≤ α := by
  have hs := shiftIn_spec c α
  have hm : shiftIn c α < 0 := by
    have : (shiftIn c α : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hm' : (shiftIn c α : ℝ) ≤ -1 := by
    have : shiftIn c α ≤ -1 := by omega
    exact_mod_cast this
  exact ⟨hm, by linarith⟩

/-! ### No cancellation in a sector: the support property of a glued condition -/

/-- If `Re(z k · w) ≥ c ‖z k‖` for every `k`, with `w` a unit vector (the `z k` lie in a sector
about `w̄` of half-opening `arccos c`), then `c ∑ ‖z k‖ ≤ ‖∑ z k‖`. -/
theorem sector_norm_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ℂ) (hw : ‖w‖ = 1) (c : ℝ)
    (h : ∀ k ∈ s, c * ‖z k‖ ≤ (z k * w).re) : c * ∑ k ∈ s, ‖z k‖ ≤ ‖∑ k ∈ s, z k‖ := by
  have h1 : ((∑ k ∈ s, z k) * w).re ≤ ‖(∑ k ∈ s, z k) * w‖ := Complex.re_le_norm _
  rw [norm_mul, hw, mul_one] at h1
  have h2 : ((∑ k ∈ s, z k) * w).re = ∑ k ∈ s, (z k * w).re := by
    rw [Finset.sum_mul, Complex.re_sum]
  rw [h2] at h1
  have h3 : c * ∑ k ∈ s, ‖z k‖ ≤ ∑ k ∈ s, (z k * w).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h
  linarith

/-- The support property passes to a sum of classes whose charges lie in one sector: if
`‖v k‖ ≤ C ‖Z (v k)‖` for each `k` and `Re(Z (v k) · w) ≥ c ‖Z (v k)‖` for a unit vector `w`,
with `c > 0`, then `‖∑ v k‖ ≤ (C / c) ‖Z (∑ v k)‖`.
In the application the `v k` are the classes of the Harder–Narasimhan factors of the components
of a semistable object of a glued stability condition, and `c = sin (π δ / 4)`. -/
theorem support_of_sector {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (v : ι → E) (Z : E →ₗ[ℝ] ℂ) (w : ℂ) (hw : ‖w‖ = 1) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hsupp : ∀ k ∈ s, ‖v k‖ ≤ C * ‖Z (v k)‖)
    (hsec : ∀ k ∈ s, c * ‖Z (v k)‖ ≤ (Z (v k) * w).re) :
    ‖∑ k ∈ s, v k‖ ≤ C / c * ‖Z (∑ k ∈ s, v k)‖ := by
  have h1 : ‖∑ k ∈ s, v k‖ ≤ ∑ k ∈ s, ‖v k‖ := norm_sum_le _ _
  have h2 : ∑ k ∈ s, ‖v k‖ ≤ C * ∑ k ∈ s, ‖Z (v k)‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hsupp
  have h3 := sector_norm_le s (fun k => Z (v k)) w hw c hsec
  rw [map_sum]
  have h4 : ∑ k ∈ s, ‖Z (v k)‖ ≤ ‖∑ k ∈ s, Z (v k)‖ / c := by
    rw [le_div_iff₀ hc]
    linarith
  calc ‖∑ k ∈ s, v k‖ ≤ C * ∑ k ∈ s, ‖Z (v k)‖ := h1.trans h2
    _ ≤ C * (‖∑ k ∈ s, Z (v k)‖ / c) := mul_le_mul_of_nonneg_left h4 hC
    _ = C / c * ‖∑ k ∈ s, Z (v k)‖ := by ring

/-- Two gluing rotations `ψ₁`, `ψ₂`: a phase in both windows `(ψ₁, ψ₁+1]` and `(ψ₂, ψ₂+1]` lies
in `(ψ₂, ψ₁ + 1]`, a window of length `1 - (ψ₂ - ψ₁)`. -/
theorem two_hearts_window {φ ψ₁ ψ₂ : ℝ} (h1 : ψ₁ < φ ∧ φ ≤ ψ₁ + 1) (h2 : ψ₂ < φ ∧ φ ≤ ψ₂ + 1) :
    ψ₂ < φ ∧ φ ≤ ψ₁ + 1 := ⟨h2.1, h1.2⟩

/-! ### The Serre functor on phases -/

/-- A phase function `f` (increasing, `f (φ + 1) = f φ + 1`) with `f³ = (· + 5)`, as for the
Serre functor of `Ku(Y)` acting on a Serre-invariant stability condition (`𝖲³ = [5]`), satisfies
`f φ < φ + 2`. -/
theorem serre_phase_lt_two {f : ℝ → ℝ} (hmono : Monotone f) (hper : ∀ x, f (x + 1) = f x + 1)
    (h3 : ∀ x, f (f (f x)) = x + 5) (x : ℝ) : f x < x + 2 := by
  by_contra h
  have h := not_lt.mp h
  have hper2 : ∀ y, f (y + 2) = f y + 2 := by
    intro y
    have : y + 2 = (y + 1) + 1 := by ring
    rw [this, hper, hper]; ring
  have h1 : f (x + 2) ≤ f (f x) := hmono h
  rw [hper2] at h1
  have h2 : x + 4 ≤ f (f x) := by linarith
  have h3' : f (x + 4) ≤ f (f (f x)) := hmono h2
  have hper4 : f (x + 4) = f x + 4 := by
    have : x + 4 = (x + 2) + 2 := by ring
    rw [this, hper2, hper2]; ring
  rw [hper4, h3] at h3'
  linarith

/-- The same function satisfies `φ + 1 < f φ`. -/
theorem serre_phase_gt_one {f : ℝ → ℝ} (hmono : Monotone f) (hper : ∀ x, f (x + 1) = f x + 1)
    (h3 : ∀ x, f (f (f x)) = x + 5) (x : ℝ) : x + 1 < f x := by
  by_contra h
  have h := not_lt.mp h
  have h1 : f (f x) ≤ f (x + 1) := hmono h
  rw [hper] at h1
  have h2 : f (f x) ≤ x + 2 := by linarith
  have h3' : f (f (f x)) ≤ f (x + 2) := hmono h2
  have hper2 : f (x + 2) = f x + 2 := by
    have : x + 2 = (x + 1) + 1 := by ring
    rw [this, hper, hper]; ring
  rw [hper2, h3] at h3'
  linarith

/-! ### The lattice of `Ku(Y)` in the basis `v = [I_ℓ]`, `w = [i^!𝒪]/3` -/

/-- The Euler form of `Ku(Y)` on `x = a v + b w`, `y = a' v + b' w`:
`χ(v,v) = χ(w,w) = χ(w,v) = -1`, `χ(v,w) = 0`. -/
def chiKu (x y : ℤ × ℤ) : ℤ := -(x.1 * y.1 + x.2 * y.2 + x.2 * y.1)

/-- `[i^!𝒪] = 3w` has `χ = -9`, and so does `[i^*𝒪(-1)] = -3v`. -/
theorem chiKu_projections : chiKu (0, 3) (0, 3) = -9 ∧ chiKu (-3, 0) (-3, 0) = -9 := by
  constructor <;> rfl

/-- A class of norm `9` is three times a class (of norm `1`): the only way a semistable object of
class `[i^!𝒪]` can fail to be stable is through Jordan–Hölder factors of norm-one classes. -/
theorem norm_nine_div_three {a b : ℤ} (h : chiKu (a, b) (a, b) = -9) : 3 ∣ a ∧ 3 ∣ b := by
  simp only [chiKu] at h
  have hb : b ^ 2 ≤ 12 := by nlinarith [sq_nonneg (2 * a + b)]
  have ha : a ^ 2 ≤ 12 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb1 : -3 ≤ b := by nlinarith
  have hb2 : b ≤ 3 := by nlinarith
  have ha1 : -3 ≤ a := by nlinarith
  have ha2 : a ≤ 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> simp_all

/-- `χ(x, [B_a[1]]) = 3b` for `x = a v + b w`: the Euler characteristic that forces a morphism
from a stable object of class `x` to `B_a[1]` is the coordinate `b`. -/
theorem chiKu_Ba_shift (a b : ℤ) : chiKu (a, b) (0, -3) = 3 * b := by
  simp only [chiKu]; ring

/-- Arithmetic on supplied values: given `χ(𝒪,𝒪) = 1`, `χ(B,B) = χ(B,𝒪) = -9` and
`χ(𝒪,B) = 0`, the class `[𝒪] - [i^!𝒪]` pairs to `1 - 0 + 9 - 9 = 1` with itself, as the class of
an exceptional object must (`T_{ℙ⁴}(-2)|_Y`). The four values are hypotheses here. -/
theorem binding_class_norm (cOO cOB cBO cBB : ℤ) (h1 : cOO = 1) (h2 : cOB = 0) (h3 : cBO = -9)
    (h4 : cBB = -9) : cOO - cOB - cBO + cBB = 1 := by
  subst h1 h2 h3 h4; rfl

/-! ### Explicit bounds for a gap -/

/-- An explicit two-sided bound for a gap along a path: `|g t - (r t + β)| ≤ e t` for `t ≥ t₀`,
with `e` antitone there and `r ≥ 0`. The bound itself is an analytic input (Lemmas
`lem:exc-error`, `lem:atom-error` and `lem:phase-error` of the follow-on paper). -/
structure GapBound where
  /-- the gap as a function of the time -/
  g : ℝ → ℝ
  /-- the rate -/
  r : ℝ
  /-- the intercept -/
  β : ℝ
  /-- the error bound -/
  e : ℝ → ℝ
  /-- the time after which the bound holds -/
  t₀ : ℝ
  r_nonneg : 0 ≤ r
  bound : ∀ t, t₀ ≤ t → |g t - (r * t + β)| ≤ e t
  anti : ∀ s t, t₀ ≤ s → s ≤ t → e t ≤ e s

/-- If `r T + β - e T > c` at a time `T ≥ t₀`, then `g > c` at every later time. -/
theorem GapBound.gt_of (G : GapBound) {T c : ℝ} (hT : G.t₀ ≤ T) (h : c < G.r * T + G.β - G.e T)
    {t : ℝ} (ht : T ≤ t) : c < G.g t := by
  have hb := G.bound t (hT.trans ht)
  have ha := G.anti T t hT ht
  have hr : G.r * T ≤ G.r * t := mul_le_mul_of_nonneg_left ht G.r_nonneg
  have := (abs_le.mp hb).1
  linarith

/-- The sharp threshold `1`. -/
theorem GapBound.gt_one (G : GapBound) {T : ℝ} (hT : G.t₀ ≤ T) (h : 1 < G.r * T + G.β - G.e T)
    {t : ℝ} (ht : T ≤ t) : 1 < G.g t := G.gt_of hT h ht

/-- If `r T + β + e T ≤ c` at a time `T ≥ t₀`, then `g T ≤ c`: the inequality `g > c` fails
at `T`. -/
theorem GapBound.le_of (G : GapBound) {T c : ℝ} (hT : G.t₀ ≤ T) (h : G.r * T + G.β + G.e T ≤ c) :
    G.g T ≤ c := by
  have := (abs_le.mp (G.bound T hT)).2
  linarith

/-- At a time with `g = 1`, `|r t - (1 - β)| ≤ e t`: the scaling of the entry time with explicit
constants. -/
theorem GapBound.root_scaling (G : GapBound) {t : ℝ} (ht : G.t₀ ≤ t) (h : G.g t = 1) :
    |G.r * t - (1 - G.β)| ≤ G.e t := by
  have hb := G.bound t ht
  rw [h] at hb
  have : G.r * t - (1 - G.β) = -(1 - (G.r * t + G.β)) := by ring
  rw [this, abs_neg]
  exact hb

/-- For the threefold path with `n_a = 0`, `β_a = 5θ/(6π) - 1/3`, so `1 - β_a = 4/3 - 5θ/(6π)`
lies in `(11/12, 4/3)` for `0 < θ < π/2`. -/
theorem threefold_intercept_range {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    11 / 12 < 1 - (5 * θ / (6 * Real.pi) - 1 / 3) ∧ 1 - (5 * θ / (6 * Real.pi) - 1 / 3) < 4 / 3 := by
  have hpi := Real.pi_pos
  have h2 : 5 * θ / (6 * Real.pi) < 5 / 12 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 : 0 < 5 * θ / (6 * Real.pi) := by positivity
  constructor <;> linarith

/-- The order of the two walls at leading order only: the difference of the intercepts,
`β_b - β_a = 5/6 - 5θ/(3π)`, is positive for `θ < π/2`. So the linear parts of the gaps satisfy
`g_a < g_b`, and at leading order the wall `g_a = 1` comes after the wall `g_b = 1`. The error
terms are not included; along the canonical path the order is certified numerically at the
angles of the table in `walls:thm:Y-entry`(3). -/
theorem threefold_order_of_walls {θ : ℝ} (h1 : θ < Real.pi / 2) :
    0 < (1 / 2 - 5 * θ / (6 * Real.pi)) - (5 * θ / (6 * Real.pi) - 1 / 3) := by
  have hpi := Real.pi_pos
  have h2 : 5 * θ / (6 * Real.pi) < 5 / 12 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Leading order of the geometric window. At the time where `𝒪(-1)[3]` and the middle piece of
a skyscraper have the same phase, `g_b = 5/6` and `g_a = 5θ/(3π)` at leading order; the heart
condition `g_a > 1/6` then reads `θ > π/10`. -/
theorem geometric_window_leading {θ : ℝ} :
    1 / 6 < 5 * θ / (3 * Real.pi) ↔ Real.pi / 10 < θ := by
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end K3Atoms.WallsBeforeEntry
