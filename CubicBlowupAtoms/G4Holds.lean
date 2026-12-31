/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.G4Clifford
public import K3Atoms.GluedGeometric
public import CubicBlowupAtoms.G3Holds

/-!
# Hypothesis (G₄) for cubic fourfolds: the derivations

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the proof of
Hypothesis (G₄): Lemmas `lem:G4-rank`, `lem:G4-sheaf`, `lem:G4-slopes`, Proposition
`prop:G4-bounds`, Theorem `thm:G4`, and the comparison with Prop. `prop:fourfold-obstruction` and
Question `ques:G4` of arXiv:2608.12191v4. The classes are in `G4Classes` (on `X`) and `G4Clifford`
(on `(ℙ³, 𝓑₀)`); here every exact step of the proofs is proved from them, and the categorical steps
enter through documented hypothesis structures.

Notation: `σ_α = (𝒜_α, Z_α)` on `Ku(X)`, `0 < α < 1/4` [BLMS]; `τ = Φ^*σ_α`; `v = ch⁻¹(ΞE)`;
`r_α = ch₂⁻¹ − (α²/2)ch₀⁻¹`, `Z_α = ch₁⁻¹ + i r_α`; `𝒞_α = ⟨𝓕_α[1], 𝓣_α⟩` the tilt of `Coh⁻¹`.

## Main results

**The rank-sign lemma** (`lem:G4-rank`(1)): `rank_sign_heart`: on `𝒜_α` (`Z ∈ ℍ`),
`rk Ξ ≤ 0`, and `rk Ξ = 0` forces `ch⁻¹ = (0, v₁, 0)` with `v₁ < 0`.

**The sheaf criterion** (`lem:G4-sheaf`): `sheaf_rank_zero` (the `t₁`, `f₂` steps),
`ch1_zero_of_T` and `phase_one_split` (the phase-`1` step: `r_α(t′) = 0`, `ch₁(t′) = 0`,
`rk t′ = 0`, so `g` has rank `0` and `ch₁ = n > 0`).

**`lem:G4-slopes`**: `A_cases`, `P3_cases` (the integer case analysis), `slope_table`.

**`prop:G4-bounds`**: (a) `bound_a_ranks`, `bound_a_rank_neg`, `nu_Bm1`, `branch_torsion`,
`branch_sheaf`; (c) `phase_first_quadrant`; the consequences `s0_bounds` (`s₀ ∈ [3/2, 2)`,
`J_k[2 − k] ∈ P(≤ s₀)`, and the three bounds `φ⁺_τ(ι^!O(k)) < k` of `ques:G4`).

**`prop:G4-glue`**: `sector_sum` and `support_bound` (the support property through a sector of
opening `< π`), `heart_window`. **`thm:G4`**: `arg_phase`, `phiT_range`, `W_test` (a threshold
for `|W(O(2))|`), `nu_phases_exist` (eq. `eq:nu-phases` for every `0 < θ < π/6`), and
`stable_Ox`: `O_x` is stable in the glued heart, from `GluedGeometric.TwoBlock`.

**The phase of `K^x`**: `phase_even` (`Z(ΦK^x) = +6` forces an even phase), `phase_PL`,
`window_PL` (`Ext^4(O_x, F_L) ≠ 0`, `ΦF_L = P_L[−1]` and Serre duality give `(1, 7/2)`),
`window_J0` (`Hom^{3,4}(K^x, O) ≠ 0` and `J₀[1] ∈ 𝒜_α` give `(1, 3)`), `phase_two`.

**`prop:fourfold-obstruction`**: `FL2_window` (`F_L[2] ∈ P_τ(1, 2]`), `s0_ge_FL2`
(`s₀ ≥ φ_τ(F_L[2])`), `heart_compare` (`P_τ(s, s + 1]`, `s₀ ≤ s < 2`, contains `K^x` and not
`F_L[2]`).

## Implementation notes

The cited inputs and the follow-on paper's own categorical steps are the structures `G4Cited` and
`G4Own` (for the stability of `O_x`), and `G4Bounds` (for the phase bounds). The categorical model
is `GluedGeometric.TwoBlock`; the existence of the glued stability condition (CP Thm. 3.6) is not
modelled.

## References

* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839: Prop. 5.1, 7.7, 9.3, 9.10, Rem. 8.4, 9.4,
  Thm. 8.3.
* [LPZ] Li–Pertusi–Zhao, arXiv:1802.01134: §2.2, Thm. 1.1, Prop. 3.5, Thm. 3.8, Prop. 5.7.
* [CP] Collins–Polishchuk, arXiv:0902.0323: Thm. 3.6.
* A. Kuznetsov, Adv. Math. 218 (2008), arXiv:math/0510670: Lemma 3.8, Cor. 3.9.
-/

@[expose] public section

namespace K3Atoms.G4Holds

open Complex ComplexConjugate G4Classes G4Clifford

/-! ### The rank-sign lemma on the heart -/

/-- **`lem:G4-rank`(1) on the heart.** If `Z_α(E) ∈ ℍ` (as for `0 ≠ E ∈ 𝒜_α`) and
`ch⁻¹(ΞE) = x(4, 3, −7/8) + y(−8, 0, 7/4)`, then `rk ΞE ≤ 0`; if `rk ΞE = 0` then `ch₂⁻¹ = 0` and
`Z_α(E) = ch₁⁻¹ < 0`.

Follow-on paper: lem:G4-rank(1) -/
theorem rank_sign_heart (α : ℝ) (x y : ℚ) (hZ : GluedGeometric.UHP (ZB α (xiA x y))) :
    (xiA x y).1 ≤ 0 ∧ ((xiA x y).1 = 0 → (xiA x y).2.2 = 0 ∧ (xiA x y).2.1 < 0) := by
  have hk : 0 < 7 / 32 + α ^ 2 / 2 := by positivity
  have him := (ku_plane α x y).2
  have h2 := (ku_plane α x y).1
  have hre : (ZB α (xiA x y)).re = ((xiA x y).2.1 : ℝ) := rfl
  refine ⟨?_, fun h0 ↦ ⟨by rw [h2, h0]; ring, ?_⟩⟩
  · have : (0 : ℝ) ≤ (ZB α (xiA x y)).im := by
      rcases hZ with h | ⟨h, _⟩ <;> linarith
    rw [him] at this
    have : ((xiA x y).1 : ℝ) ≤ 0 := by nlinarith
    exact_mod_cast this
  · rcases hZ with h | ⟨_, h⟩
    · rw [him, h0] at h; simp at h
    · rw [hre] at h; exact_mod_cast h

/-- **A phase-`1` object of `𝒜_α`** (`Z_α(E′) ∈ ℝ_{<0}`) has `ch⁻¹(ΞE′) = (0, −n, 0)`, `n > 0`.

Follow-on paper: lem:G4-sheaf -/
theorem phase_one_class (α : ℝ) (x y : ℚ) (him : (ZB α (xiA x y)).im = 0)
    (hre : (ZB α (xiA x y)).re < 0) :
    (xiA x y).1 = 0 ∧ (xiA x y).2.2 = 0 ∧ 0 < -(xiA x y).2.1 := by
  have hk : 0 < 7 / 32 + α ^ 2 / 2 := by positivity
  rw [(ku_plane α x y).2] at him
  have h0 : ((xiA x y).1 : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · linarith
    · exact h
  have h0' : (xiA x y).1 = 0 := by exact_mod_cast h0
  refine ⟨h0', by rw [(ku_plane α x y).1, h0']; ring, ?_⟩
  have : ((xiA x y).2.1 : ℝ) < 0 := hre
  have : (xiA x y).2.1 < 0 := by exact_mod_cast this
  linarith

/-! ### The sheaf criterion (`lem:G4-sheaf`) -/

/-- **The `t₁` and `f₂` steps:** a sheaf (rank `≥ 0`) whose image lies in `Ξ(𝒜_α)` has rank `≤ 0`
by `rank_sign_heart`, hence rank `0`; a torsion-free sheaf of rank `0` is zero. -/
theorem sheaf_rank_zero (r : ℚ) (hsheaf : 0 ≤ r) (hheart : r ≤ 0) : r = 0 := le_antisymm hheart hsheaf

/-- An object of `𝓣_α` (`ch₁ ≥ 0`, and slope `r_α/ch₁ > 0` when `ch₁ > 0`) with `r_α = 0` has
`ch₁ = 0`. -/
theorem ch1_zero_of_T (c₁ r : ℝ) (h1 : 0 ≤ c₁) (hT : 0 < c₁ → 0 < r / c₁) (hr : r = 0) :
    c₁ = 0 := by
  rcases h1.lt_or_eq with h | h
  · have := hT h; rw [hr, zero_div] at this; exact absurd this (lt_irrefl 0)
  · exact h.symm

/-- **The phase-`1` step of `lem:G4-sheaf`.** Let `ΞE′` have `ch⁻¹ = (0, −n, 0)` and let
`g[1] → ΞE′ → t′` be its `(𝓕_α, 𝓣_α)`-decomposition, so `ch⁻¹(ΞE′) = ch⁻¹(t′) − ch⁻¹(g)`,
`r_α(g) ≤ 0`, `r_α(t′) ≥ 0`. With `ch₁(t′) = 0`, `t′` is an extension of a sheaf `T` supported in
codimension `≥ 2` (`ch⁻¹ = (0, 0, τ₂)`, `τ₂ ≥ 0`) by `F′[1]`, `F′` slope-semistable of slope `−1`
with `ch⁻¹(F′) = (r′, 0, c′)`, `r′ ≥ 0`, and the Bogomolov inequality `−2r′c′ ≥ 0` (BLMS
Thm. 8.3) gives `c′ ≤ 0` when `r′ > 0`. Then `r_α(t′) = τ₂ − c′ + (α²/2) r′ = 0`, so `r′ = 0`:
`g` has rank `0` and `ch₁(g) = n`.

Follow-on paper: lem:G4-sheaf -/
theorem phase_one_split (α n τ₂ r' c' g₀ g₁ g₂ : ℝ) (hα : 0 < α) (hτ : 0 ≤ τ₂) (hr' : 0 ≤ r')
    (hc' : r' = 0 → c' = 0) (hBG : 0 ≤ -2 * r' * c')
    (h0 : 0 = -r' - g₀) (h1 : -n = 0 - g₁) (h2 : 0 = (τ₂ - c') - g₂)
    (hg : g₂ - α ^ 2 / 2 * g₀ ≤ 0) (ht : 0 ≤ (τ₂ - c') - α ^ 2 / 2 * (-r')) :
    (τ₂ - c') - α ^ 2 / 2 * (-r') = 0 ∧ r' = 0 ∧ g₀ = 0 ∧ g₁ = n := by
  have hc : c' ≤ 0 := by
    rcases hr'.lt_or_eq with h | h
    · nlinarith
    · exact (hc' h.symm).le
  have hrt : (τ₂ - c') - α ^ 2 / 2 * (-r') = 0 := by nlinarith
  have hα2 : 0 < α ^ 2 / 2 := by positivity
  have hr0 : r' = 0 := by nlinarith
  exact ⟨hrt, hr0, by linarith, by linarith⟩

/-! ### `lem:G4-slopes`: the integer case analysis -/

/-- **`A ∈ 𝓣_μ`, the cases.** `A` has rank `12`, `c₁ = −7`. A slope-stable torsion-free quotient
`Q` (rank `r_Q ∈ {4, 8, 12}`, `μ(Q) ≤ −1`, `c₁ ≡ rk/4 mod 2` by `parity_gen`) with kernel `S`:
rank `12` is impossible (`μ(A) = −7/12`); rank `8` gives `c₁(S) ≥ 1`, so `μ(S) ≥ 1/4 > −1/4`;
rank `4` gives `c₁(Q) ≤ −5`, so `c₁(S) ≥ −2` and `μ(S) ≥ −1/4` (`rk S = 8`).

Follow-on paper: lem:G4-slopes -/
theorem A_cases (rQ cQ : ℤ) (hμ : cQ ≤ -rQ) (h12 : rQ = 12 → cQ = -7)
    (hpar : rQ = 4 → Odd cQ) :
    rQ ≠ 12 ∧ (rQ = 8 → 1 ≤ -7 - cQ) ∧ (rQ = 4 → cQ ≤ -5 ∧ -2 ≤ -7 - cQ) := by
  refine ⟨fun h ↦ by have := h12 h; subst h; omega, fun h ↦ by subst h; omega, fun h ↦ ?_⟩
  subst h
  obtain ⟨k, hk⟩ := hpar rfl
  omega

/-- **`P₃ ∈ 𝓕_μ`, the cases.** `P₃` has rank `12`, `c₁ = −17`. A slope-stable subsheaf `S′` with
`μ(S′) > −1` maps nontrivially to `𝓑₁` (`μ = −3/4`), so `μ(S′) ≤ −3/4`: rank `12` is
impossible (`μ = −17/12`); rank `8` (`c₁` even) gives `c₁ = −6`, `μ = −3/4`; rank `4` gives
`c₁ = −3`.

Follow-on paper: lem:G4-slopes -/
theorem P3_cases (r c : ℤ) (hlo : -r < c) (hhi : 4 * c ≤ -3 * r)
    (h12 : r = 12 → c = -17) (hpar : r = 8 → Even c) :
    r ≠ 12 ∧ (r = 8 → c = -6) ∧ (r = 4 → c = -3) := by
  refine ⟨fun h ↦ by have := h12 h; subst h; omega, fun h ↦ ?_, fun h ↦ by subst h; omega⟩
  subst h
  obtain ⟨k, hk⟩ := hpar rfl
  omega

/-- **The slopes:** `μ(𝓑_j) = (2j − 5)/4` (`μ(𝓑₀) = −5/4 ≤ −1`, `μ(𝓑₁) = −3/4 > −1`,
`μ(𝓑₂) = −1/4`), `μ(A) = −7/12 > −1`, `μ(P₃) = −17/12 < −1`. So `K` (an extension of `𝓑₁` by
`A`) lies in `𝓣_μ` and `N₄` (of `P₃` by `𝓑₀`) in `𝓕_μ` once `A ∈ 𝓣_μ`, `P₃ ∈ 𝓕_μ`.

Follow-on paper: lem:G4-slopes -/
theorem slope_table :
    Bj 0 1 / Bj 0 0 = -5 / 4 ∧ Bj 1 1 / Bj 1 0 = -3 / 4 ∧ Bj 2 1 / Bj 2 0 = -1 / 4 ∧
      Amod 1 / Amod 0 = -7 / 12 ∧ P3mod 1 / P3mod 0 = -17 / 12 ∧
      (-1 : ℚ) < -7 / 12 ∧ (-17 / 12 : ℚ) < -1 ∧ (-1 : ℚ) < -3 / 4 ∧ (-5 / 4 : ℚ) ≤ -1 := by
  obtain ⟨-, -, a0, a1⟩ := chm1_Bj 0
  obtain ⟨-, -, b0, b1⟩ := chm1_Bj 1
  obtain ⟨-, -, c0, c1⟩ := chm1_Bj 2
  obtain ⟨hA, -, -, -, hP, -⟩ := modules_eq
  rw [a0, a1, b0, b1, c0, c1, hA, hP]; simp only [KrzSelection.cls]; norm_num

/-! ### `prop:G4-bounds`(a) -/

/-- **The ranks in `eq:G4-les`.** With `h₋₁ = rk 𝓗⁻¹t ≤ rk 𝓑₋₁ = 4`, `h₀ = rk 𝓗⁰t`, ranks of
`𝓑₀`-modules in `4ℤ_{≥0}` (BLMS Rem. 8.4), `rk t = h₀ − h₋₁ < 0` forces `h₋₁ = 4`, `h₀ = 0`.

Follow-on paper: prop:G4-bounds(a) -/
theorem bound_a_ranks (h₁ h₀ : ℤ) (h1 : 0 ≤ h₁) (h4 : h₁ ≤ 4) (h0 : 0 ≤ h₀) (d1 : 4 ∣ h₁)
    (d0 : 4 ∣ h₀) (hneg : h₀ - h₁ < 0) : h₁ = 4 ∧ h₀ = 0 := by
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d0
  omega

/-- **`rk t < 0`**: `rk t ≤ 0` (`rank_sign_heart`), and `rk t = 0` would give
`Z_α(U) = ch₁(t) < 0`, against `ch₁ ≥ 0` on `Coh⁻¹`. -/
theorem bound_a_rank_neg (rk c₁ : ℚ) (hle : rk ≤ 0) (h0 : rk = 0 → c₁ < 0) (hc : 0 ≤ c₁) :
    rk < 0 := by
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (h0 h) (not_lt.mpr hc)

/-- **`ν_α(𝓑₋₁[1]) = (2/3)α² − 3/8 < 0`** for `0 < α < 1/4` (`ch⁻¹(𝓑₋₁[1]) = (−4, 3, −9/8)`), so
`𝓑₋₁[1] ∉ 𝓣_α`.

Follow-on paper: prop:G4-bounds(a) -/
theorem nu_Bm1 {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 4) :
    chm1 (Bj (-1)) = (4, -3, 9 / 8) ∧
      ((-(9 / 8 : ℚ) : ℝ) - α ^ 2 / 2 * (-4 : ℝ)) / (3 : ℝ) = 2 / 3 * α ^ 2 - 3 / 8 ∧
      2 / 3 * α ^ 2 - 3 / 8 < 0 := by
  refine ⟨?_, by push_cast; ring, by nlinarith⟩
  rw [(chm1_Bj (-1)).1]; norm_num

/-- `ch⁻¹ = ch⁻¹(𝓑₋₁) + (0, n, 0) = (4, n − 3, 9/8)`, and `Δ = (n − 3)² − 9`. -/
theorem disc_n (n : ℚ) :
    chm1 (Bj (-1)) + (0, n, 0) = (4, n - 3, 9 / 8) ∧ disc (4, n - 3, 9 / 8) = (n - 3) ^ 2 - 9 := by
  rw [(nu_Bm1 (α := 1 / 8) (by norm_num) (by norm_num)).1]
  refine ⟨?_, by simp only [disc]; ring⟩
  simp only [Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨by norm_num, by ring, by norm_num⟩

/-- **The torsion branch:** `B″ ∈ 𝓕_μ` with `ch⁻¹ = (4, n − 3, 9/8)` (slope `≤ −1` means
`ch₁⁻¹ ≤ 0`, i.e. `n ≤ 3`) and `n > 0` has `Δ < 0`, against the Bogomolov inequality.

Follow-on paper: prop:G4-bounds(a) -/
theorem branch_torsion (n : ℤ) (hn : 0 < n) (hF : (n : ℚ) - 3 ≤ 0) :
    disc (4, (n : ℚ) - 3, 9 / 8) < 0 := by
  rw [(disc_n n).2]
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- **The sheaf branch:** `E″ ⊂ K` stable with `ch⁻¹ = (4, n − 3, 9/8)`, `n > 0`: `Δ ≥ 0` gives
`n ≥ 6`, so `μ(E″) = (n − 7)/4 ≥ −1/4 > μ(𝓑₁)`; `E″ ⊂ A ⊂ 𝓑₂^{⊕4}` forces `μ(E″) ≤ −1/4`, so
`n = 6` and `ch⁻¹(E″) = ch⁻¹(𝓑₂)`.

Follow-on paper: prop:G4-bounds(a) -/
theorem branch_sheaf (n : ℤ) (hn : 0 < n) (hΔ : 0 ≤ disc (4, (n : ℚ) - 3, 9 / 8)) :
    6 ≤ n ∧ (-1 / 4 : ℚ) ≤ ((n : ℚ) - 7) / 4 ∧ (-3 / 4 : ℚ) < ((n : ℚ) - 7) / 4 ∧
      ((((n : ℚ) - 7) / 4 ≤ -1 / 4) → n = 6 ∧ chm1 (Bj 2) = (4, (n : ℚ) - 3, 9 / 8)) := by
  rw [(disc_n n).2] at hΔ
  have h6 : 6 ≤ n := by
    by_contra h
    push Not at h
    have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h5 : (n : ℚ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    nlinarith
  have h6' : (6 : ℚ) ≤ n := by exact_mod_cast h6
  refine ⟨h6, by linarith, by linarith, fun h ↦ ?_⟩
  have hn6 : n = 6 := by
    have : (n : ℚ) ≤ 6 := by linarith
    have : n ≤ 6 := by exact_mod_cast this
    omega
  refine ⟨hn6, ?_⟩
  rw [(chm1_Bj 2).1, hn6]; norm_num

/-! ### `prop:G4-bounds`(c) -/

/-- **Phases in `𝓣_α`:** `Z_α = ch₁ + i r_α` with `ch₁ ≥ 0`, `r_α ≥ 0` and `Z ∈ ℍ` has phase in
`(0, 1/2]`.

Follow-on paper: prop:G4-bounds(c) -/
theorem phase_first_quadrant {z : ℂ} (hre : 0 ≤ z.re) (_him : 0 ≤ z.im)
    (hz : GluedGeometric.UHP z) : 0 < z.arg ∧ z.arg ≤ Real.pi / 2 :=
  ⟨hz.arg_pos, Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)⟩

/-! ### The phase bounds and `s₀` -/

/-- **The phase bounds of `prop:G4-bounds`**, as real numbers: `p₀ = φ⁺(J₀)`, `p₁ = φ⁺(ι^!O)`,
`p₂ = φ⁺(𝖮 ι^!O)`, `q₁ = φ⁺(J₁)`, `q₂′ = φ⁺(ι^!O(1))`, `q₂ = φ⁺(J₂)` for `σ_α`. -/
structure G4Bounds (p₀ p₁ p₂ q₁ q₂' q₂ : ℝ) : Prop where
  /-- (a) `J₀[1] ∈ 𝒜_α` and `φ⁺(J₀) < 0` (the proof in the follow-on paper, from `lem:G4-images`,
  `lem:G4-slopes`, BLMS Rem. 9.4 and Thm. 8.3; its exact steps are `bound_a_ranks`,
  `bound_a_rank_neg`, `nu_Bm1`, `branch_torsion`, `branch_sheaf`). -/
  a : p₀ < 0
  /-- (b) `ι^!O ∈ 𝒜_α` and `φ⁺(ι^!O) < 1` (the sheaf criterion applied to `Ξ(ι^!O) = N[1]`). -/
  b : p₁ < 1
  /-- (c) `𝖮 ι^!O ∈ P(1, 3/2]`; only the upper bound `φ⁺(𝖮 ι^!O) ≤ 3/2` is used here, from
  `phase_first_quadrant` and `N₄ ∈ 𝓕_μ` (the lower bound is the case analysis in
  `G4OMinusOne`). -/
  c : p₂ ≤ 3 / 2
  /-- `P(≤ t)` is extension-closed (Bridgeland), applied to the triangle
  `J₀ ⊗ V^* → J₁ → ι^!O` (`lem:G4-images`(2)). -/
  ext₁ : q₁ ≤ max p₀ p₁
  /-- The same for `ι^!O ⊗ V^* → ι^!O(1) → 𝖮 ι^!O`. -/
  ext₂' : q₂' ≤ max p₁ p₂
  /-- The same for `J₀ ⊗ S²V^* → J₂ → ι^!O(1)`. -/
  ext₂ : q₂ ≤ max p₀ q₂'

/-- `s₀ = max(2 + φ⁺(J₀), 1 + φ⁺(ι^!O), 3/2)`. -/
noncomputable def s0 (p₀ p₁ : ℝ) : ℝ := max (max (2 + p₀) (1 + p₁)) (3 / 2)

/-- **The consequences of `prop:G4-bounds`:** `s₀ ∈ [3/2, 2)`, `J_k[2 − k] ∈ P_{σ_α}(≤ s₀)`
(`J₀[2]`, `J₁[1]`, `J₂`), and, for `τ = Φ^*σ_α` (so `φ⁺_τ(ι^!O(k)) = φ⁺_{σ_α}(J_k)`),
`φ⁺_τ(ι^!O(k)) ≤ s₀ − 2 + k < k` for `k = 0, 1, 2`: the three bounds of `ques:G4`.

Follow-on paper: prop:G4-bounds -/
theorem s0_bounds {p₀ p₁ p₂ q₁ q₂' q₂ : ℝ} (H : G4Bounds p₀ p₁ p₂ q₁ q₂' q₂) :
    3 / 2 ≤ s0 p₀ p₁ ∧ s0 p₀ p₁ < 2 ∧
      p₀ + 2 ≤ s0 p₀ p₁ ∧ q₁ + 1 ≤ s0 p₀ p₁ ∧ q₂ ≤ s0 p₀ p₁ ∧
      p₀ ≤ s0 p₀ p₁ - 2 + 0 ∧ q₁ ≤ s0 p₀ p₁ - 2 + 1 ∧ q₂ ≤ s0 p₀ p₁ - 2 + 2 ∧
      p₀ < 0 ∧ q₁ < 1 ∧ q₂ < 2 := by
  have ha := H.a; have hb := H.b; have hc := H.c
  have e1 := H.ext₁; have e2 := H.ext₂'; have e3 := H.ext₂
  have hs1 : 2 + p₀ ≤ s0 p₀ p₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs2 : 1 + p₁ ≤ s0 p₀ p₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs3 : 3 / 2 ≤ s0 p₀ p₁ := le_max_right _ _
  have hlt : s0 p₀ p₁ < 2 := by
    unfold s0; refine max_lt (max_lt (by linarith) (by linarith)) (by norm_num)
  have hq1 : q₁ + 1 ≤ s0 p₀ p₁ := by
    rcases le_total p₀ p₁ with h | h
    · rw [max_eq_right h] at e1; linarith
    · rw [max_eq_left h] at e1; linarith
  have hq2' : q₂' ≤ s0 p₀ p₁ := by
    rcases le_total p₁ p₂ with h | h
    · rw [max_eq_right h] at e2; linarith
    · rw [max_eq_left h] at e2; linarith
  have hq2 : q₂ ≤ s0 p₀ p₁ := by
    rcases le_total p₀ q₂' with h | h
    · rw [max_eq_right h] at e3; linarith
    · rw [max_eq_left h] at e3; linarith
  refine ⟨hs3, hlt, by linarith, hq1, hq2, by linarith, by linarith, by linarith, ha,
    by linarith, by linarith⟩

/-! ### `prop:G4-glue`: the support property -/

/-- `Re(e^{−iθ} z) = ‖z‖ cos(arg z − θ)`. -/
theorem re_rot (z : ℂ) (θ : ℝ) :
    z.re * Real.cos θ + z.im * Real.sin θ = ‖z‖ * Real.cos (z.arg - θ) := by
  rw [Real.cos_sub, ← norm_mul_cos_arg, ← norm_mul_sin_arg]; ring

/-- **The sector estimate:** if all `z_i` have arguments in `[θ₁, θ₂]`, `θ₂ − θ₁ < π`, then
`‖Σ z_i‖ ≥ cos((θ₂ − θ₁)/2) Σ ‖z_i‖`, and `cos((θ₂ − θ₁)/2) > 0`.

Follow-on paper: prop:G4-glue -/
theorem sector_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) {θ₁ θ₂ : ℝ} (hθ : θ₂ - θ₁ < Real.pi)
    (h12 : θ₁ ≤ θ₂) (hz : ∀ i ∈ s, θ₁ ≤ (z i).arg ∧ (z i).arg ≤ θ₂) :
    0 < Real.cos ((θ₂ - θ₁) / 2) ∧
      Real.cos ((θ₂ - θ₁) / 2) * ∑ i ∈ s, ‖z i‖ ≤ ‖∑ i ∈ s, z i‖ := by
  set θ := (θ₁ + θ₂) / 2 with hθdef
  set c := Real.cos ((θ₂ - θ₁) / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨hc, ?_⟩
  have hterm : ∀ i ∈ s, c * ‖z i‖ ≤ (z i).re * Real.cos θ + (z i).im * Real.sin θ := by
    intro i hi
    rw [re_rot]
    obtain ⟨h1, h2⟩ := hz i hi
    have hab : |(z i).arg - θ| ≤ (θ₂ - θ₁) / 2 := by
      rw [abs_le, hθdef]; constructor <;> linarith
    have : c ≤ Real.cos ((z i).arg - θ) := by
      rw [← Real.cos_abs ((z i).arg - θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hab
    nlinarith [norm_nonneg (z i)]
  have hsum : c * ∑ i ∈ s, ‖z i‖ ≤
      (∑ i ∈ s, z i).re * Real.cos θ + (∑ i ∈ s, z i).im * Real.sin θ := by
    rw [Finset.mul_sum, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  calc c * ∑ i ∈ s, ‖z i‖ ≤ _ := hsum
    _ = ‖∑ i ∈ s, z i‖ * Real.cos ((∑ i ∈ s, z i).arg - θ) := re_rot _ _
    _ ≤ ‖∑ i ∈ s, z i‖ * 1 := by gcongr; exact Real.cos_le_one _
    _ = _ := mul_one _

/-- **The support property of `τ_s * ν`.** Let `E` be `σ`-semistable with HN factors (for `τ_s`
and `ν`) of charges `z_i` and classes `v_i`, all arguments in one interval `[θ₁, θ₂]` of length
`δ = θ₂ − θ₁ < π` (phases in an interval of length `< 1`)
(the torsion pair `(P(a′, 1], P(0, a′])` in the proof of CP Thm. 3.6). If `‖v_i‖ ≤ C|z_i|`
(the support property of `τ` [BLMS, Prop. 9.10] and of `ν`) and `‖v(E)‖ ≤ Σ‖v_i‖`, then
`‖v(E)‖ ≤ (C / cos(δ/2)) |Z(E)|`, `Z(E) = Σ z_i`. No injectivity of the central charges is used.

Follow-on paper: prop:G4-glue -/
theorem support_bound {ι : Type*} (s : Finset ι) (z : ι → ℂ) (nv : ι → ℝ) (nE C : ℝ) {θ₁ θ₂ : ℝ}
    (hθ : θ₂ - θ₁ < Real.pi) (h12 : θ₁ ≤ θ₂) (hz : ∀ i ∈ s, θ₁ ≤ (z i).arg ∧ (z i).arg ≤ θ₂)
    (hC : 0 ≤ C) (hv : ∀ i ∈ s, nv i ≤ C * ‖z i‖) (hE : nE ≤ ∑ i ∈ s, nv i) :
    nE ≤ C / Real.cos ((θ₂ - θ₁) / 2) * ‖∑ i ∈ s, z i‖ := by
  obtain ⟨hc, hsec⟩ := sector_sum s z hθ h12 hz
  have h1 : ∑ i ∈ s, nv i ≤ C * ∑ i ∈ s, ‖z i‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- **The heart of `ν`:** if the simple objects `O(2)`, `O(1)[1]`, `O[2]` have phases
`b`, `a + 1`, `c + 2` with `b ≤ a + 1 ≤ 1` and `b ≤ c + 2 ≤ 1`, and `0 < a′ < b`, they lie in
`P_ν(a′, a′ + 1]`, so `P_ν(a′, a′ + 1] = ℬ` (condition (2) of CP Thm. 3.6).

Follow-on paper: prop:G4-glue -/
theorem heart_window {a' b a1 c2 : ℝ} (h0 : 0 < a') (hab : a' < b) (h1 : b ≤ a1) (h2 : b ≤ c2)
    (h3 : a1 ≤ 1) (h4 : c2 ≤ 1) :
    (a' < b ∧ b ≤ a' + 1) ∧ (a' < a1 ∧ a1 ≤ a' + 1) ∧ (a' < c2 ∧ c2 ≤ a' + 1) := by
  refine ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### `thm:G4`: the glued condition is geometric -/

/-- `arg(r e^{iθ}) = θ` for `r > 0`, `θ ∈ (−π, π]`. -/
theorem arg_phase {r θ : ℝ} (hr : 0 < r) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    ((r : ℂ) * exp (θ * I)).arg = θ := by
  rw [arg_ofReal_mul hr, exp_mul_I, arg_cos_add_sin_mul_I ⟨h1, h2⟩]

/-- **`φ_T = 2 − s ∈ (0, 1/2]`** for `s ∈ [3/2, 2)`: `K^x` (phase `2`) lies in `P_τ(s, s + 1]`, and
`V(K^x) = e^{−iπs} Z_τ(K^x) = 6e^{iπ(2−s)}` has argument `π(2 − s)`.

Follow-on paper: thm:G4 -/
theorem phiT_range {s : ℝ} (h1 : 3 / 2 ≤ s) (h2 : s < 2) :
    (s < 2 ∧ 2 ≤ s + 1) ∧ 0 < 2 - s ∧ 2 - s ≤ 1 / 2 ∧
      ((6 : ℝ) * exp (↑(Real.pi * (2 - s)) * I) : ℂ).arg = Real.pi * (2 - s) := by
  have hπ := Real.pi_pos
  refine ⟨⟨h2, by linarith⟩, by linarith, by linarith, ?_⟩
  exact_mod_cast arg_phase (by norm_num) (by nlinarith) (by nlinarith)

/-- `Im(conj(t u + c) w) = t Im(conj u w) + Im(conj c w)` for real `t`. -/
theorem im_conj_lin (t : ℝ) (u c w : ℂ) :
    (conj ((t : ℂ) * u + c) * w).im = t * (conj u * w).im + (conj c * w).im := by
  simp only [map_add, map_mul, conj_ofReal, add_mul, add_im, mul_im, mul_re, ofReal_re,
    ofReal_im, conj_re, conj_im]; ring

/-- **The `W`-tests of `thm:G4`, with a threshold.** Let `u = W(O(2))/|W(O(2))|`,
`w₁ = W(O(1)[1])`, `w₀ = W(O[2])`, `V = V(K^x)`, with `arg u < arg w₁, arg w₀, arg V` (that is,
`b < min(a + 1, c + 2, 2 − s)`). There is `R₀` such that for `R > R₀` and `W(O(2)) = Ru`:
`W(N_x) = Ru + 5w₁ + 10w₀` has argument `< arg V` (`φ_N < φ_T`), and every
`jw₁ + kw₀`, `(j, k) ≠ 0` (the charge of a proper quotient of `N_x`) has argument larger than that
of `Z(O_x) = V + W(N_x)`.

Follow-on paper: thm:G4 -/
theorem W_test (u w₁ w₀ V : ℂ) (hu : 0 < u.im) (h1 : GluedGeometric.UHP w₁)
    (h0 : GluedGeometric.UHP w₀) (hV : 0 < V.im) (hu1 : u.arg < w₁.arg) (hu0 : u.arg < w₀.arg)
    (huV : u.arg < V.arg) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R : ℝ, R₀ < R →
      0 < ((R : ℂ) * u + 5 * w₁ + 10 * w₀).im ∧
      ((R : ℂ) * u + 5 * w₁ + 10 * w₀).arg < V.arg ∧
      ∀ j k : ℕ, (j ≠ 0 ∨ k ≠ 0) →
        0 < (conj (V + ((R : ℂ) * u + 5 * w₁ + 10 * w₀)) * ((j : ℂ) * w₁ + (k : ℂ) * w₀)).im := by
  have huU : GluedGeometric.UHP u := Or.inl hu
  have hVU : GluedGeometric.UHP V := Or.inl hV
  have s1 := (GluedGeometric.arg_lt_arg_iff huU h1).mp hu1
  have s0 := (GluedGeometric.arg_lt_arg_iff huU h0).mp hu0
  have sV := (GluedGeometric.arg_lt_arg_iff huU hVU).mp huV
  set c := V + (5 * w₁ + 10 * w₀)
  set d := 5 * w₁ + 10 * w₀
  set t1 := (conj c * w₁).im
  set t0 := (conj c * w₀).im
  set tV := (conj d * V).im
  refine ⟨max (max (-t1 / (conj u * w₁).im) (-t0 / (conj u * w₀).im))
    (max (-tV / (conj u * V).im) 0), le_max_of_le_right (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR1 : -t1 / (conj u * w₁).im < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR0 : -t0 / (conj u * w₀).im < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRV : -tV / (conj u * V).im < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hRp : 0 < R := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  rw [div_lt_iff₀ s1] at hR1
  rw [div_lt_iff₀ s0] at hR0
  rw [div_lt_iff₀ sV] at hRV
  have him1 : 0 ≤ w₁.im := by rcases h1 with h | ⟨h, _⟩ <;> linarith
  have him0 : 0 ≤ w₀.im := by rcases h0 with h | ⟨h, _⟩ <;> linarith
  have hWim : 0 < ((R : ℂ) * u + 5 * w₁ + 10 * w₀).im := by
    simp only [add_im, mul_im, ofReal_re, ofReal_im]; norm_num; nlinarith
  refine ⟨hWim, ?_, fun j k hjk ↦ ?_⟩
  · rw [GluedGeometric.arg_lt_arg_iff (Or.inl hWim) hVU, add_assoc, im_conj_lin]
    linarith
  · have e : V + ((R : ℂ) * u + 5 * w₁ + 10 * w₀) = (R : ℂ) * u + c := by simp only [c]; ring
    rw [e, mul_add, add_im]
    have ej : (conj ((R : ℂ) * u + c) * ((j : ℂ) * w₁)).im = (j : ℝ) * (R * (conj u * w₁).im + t1) := by
      rw [mul_left_comm, show ((j : ℂ)) = ((j : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
        im_conj_lin]
    have ek : (conj ((R : ℂ) * u + c) * ((k : ℂ) * w₀)).im = (k : ℝ) * (R * (conj u * w₀).im + t0) := by
      rw [mul_left_comm, show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
        im_conj_lin]
    rw [ej, ek]
    have a1 : 0 < R * (conj u * w₁).im + t1 := by linarith
    have a0 : 0 < R * (conj u * w₀).im + t0 := by linarith
    rcases hjk with hj | hk
    · have : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith

/-- `R = sin(π/3 − θ)/sin θ > 1` for `0 < θ < π/6`. -/
theorem R_gt_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    1 < Real.sin (Real.pi / 3 - θ) / Real.sin θ := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [one_lt_div hs]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **`0 < b < 1` and `R > 1` give `b < 1 − (1 − b)/R`**, so the interval for `a + 1` is nonempty. -/
theorem nu_interval {R b : ℝ} (hR : 1 < R) (h0 : 0 < b) (h1 : b < 1) : b < 1 - (1 - b) / R := by
  have hR0 : 0 < R := by linarith
  have : (1 - b) / R < 1 - b := by rw [div_lt_iff₀ hR0]; nlinarith
  linarith

/-- **eq. `eq:nu-phases` can be met for every `0 < θ < π/6` and every `s ∈ (1, 2)`:** there are
`0 < b < a + 1 < c + 2 < 1` with `b < 2 − s` and `1 − b < R(1 − (a + 1))`.

Follow-on paper: thm:G4 -/
theorem nu_phases_exist {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ b a1 c2 : ℝ, 0 < b ∧ b < a1 ∧ a1 < c2 ∧ c2 < 1 ∧ b < 2 - s ∧
      1 - b < Real.sin (Real.pi / 3 - θ) / Real.sin θ * (1 - a1) := by
  set R := Real.sin (Real.pi / 3 - θ) / Real.sin θ
  have hR : 1 < R := R_gt_one h0 h1
  set b := (2 - s) / 2
  have hb0 : 0 < b := by simp only [b]; linarith
  have hb1 : b < 1 := by simp only [b]; linarith
  have hI := nu_interval hR hb0 hb1
  set a1 := (b + (1 - (1 - b) / R)) / 2
  have hR0 : 0 < R := by linarith
  have hq : 0 < (1 - b) / R := div_pos (by linarith) hR0
  refine ⟨b, a1, (a1 + 1) / 2, hb0, by simp only [a1]; linarith, by simp only [a1]; linarith,
    by simp only [a1]; linarith, by simp only [b]; linarith, ?_⟩
  have : (1 - b) / R < 1 - a1 := by simp only [a1]; linarith
  rwa [div_lt_iff₀ hR0, mul_comm] at this

/-! ### The phase of `K^x` -/

/-- **Phase parity:** if a semistable object has charge `Z = |Z| e^{iπφ}` with `Z = +6`, then
`φ ∈ 2ℤ`.

Follow-on paper: thm:G4 -/
theorem phase_even {r φ : ℝ} (hr : 0 < r) (h : (r : ℂ) * exp (↑(Real.pi * φ) * I) = 6) :
    ∃ n : ℤ, φ = 2 * n := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] at hre him
  norm_num at hre him
  have hs : Real.sin (Real.pi * φ) = 0 := by
    rcases him with h | h
    · exact absurd h hr.ne'
    · exact h
  have hc : Real.cos (Real.pi * φ) = 1 := by
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * φ)
    rw [hs] at h2
    have hpos : 0 < Real.cos (Real.pi * φ) := by
      by_contra hn; push Not at hn; nlinarith
    nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
  refine ⟨n, ?_⟩
  have hπ := Real.pi_pos
  have : Real.pi * (2 * n) = Real.pi * φ := by linarith
  exact (mul_left_cancel₀ hπ.ne' this).symm

/-- **An even phase in `(1, 4)` is `2`.** -/
theorem phase_two {φ : ℝ} (heven : ∃ n : ℤ, φ = 2 * n) (h1 : 1 < φ) (h4 : φ < 4) : φ = 2 := by
  obtain ⟨n, rfl⟩ := heven
  have : (1 : ℝ) < 2 * n := h1
  have : (2 * n : ℝ) < 4 := h4
  have hn1 : 0 < n := by
    by_contra h; push Not at h
    have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  have hn2 : n < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have : n = 1 := by omega
  subst this; norm_num

/-- **`φ(P_L) ∈ (0, 1/2)`:** `Z_α(P_L) = 3 + i𝖸` (`Z_values`) lies in the open first quadrant. -/
theorem phase_PL (α : ℝ) :
    0 < (Zku α 1 1).arg ∧ (Zku α 1 1).arg < Real.pi / 2 := by
  have hY : 0 < Yα α := by unfold Yα; positivity
  rw [(Z_values α).2.2.2.2]
  have him : 0 < (⟨3, Yα α⟩ : ℂ).im := hY
  exact ⟨GluedGeometric.UHP.arg_pos (Or.inl him),
    G3Holds.arg_lt_pi_div_two_of_re_pos (by norm_num) him⟩

/-- **The window from `P_L`.** For `x ∉ L`, `Hom^j(K^x, F_L) = Ext^j(O_x, F_L)` is nonzero only
for `j = 4` (`F_L` is locally free of rank `3` off `L`; class check `chi_Kx_FL`), and
`ΦF_L = P_L[−1]` (`Phi_FL`), so `Hom(ΦK^x, P_L[4 − 1]) ≠ 0`; Serre duality on `Ku(X)` (`𝖲 = [2]`)
gives `Hom(P_L[4 − 1 − 2], ΦK^x) ≠ 0`. With `P_L` and `ΦK^x` semistable,
`φ(P_L) + 1 ≤ φ(ΦK^x) ≤ φ(P_L) + 3`, and `φ(P_L) ∈ (0, 1/2)` (`phase_PL`) gives `(1, 7/2)`.

Follow-on paper: thm:G4 -/
theorem window_PL {φPL φ : ℝ} (h0 : 0 < φPL) (h1 : φPL < 1 / 2)
    (hlo : φPL + ((4 - 1 - 2 : ℤ) : ℝ) ≤ φ) (hhi : φ ≤ φPL + ((4 - 1 : ℤ) : ℝ)) :
    1 < φ ∧ φ < 7 / 2 := by
  push_cast at hlo hhi; constructor <;> linarith

/-- **The window from `J₀`.** `Hom^j(K^x, O) ≠ 0` for `j = 3, 4` (`chi_Kx_O`), and
`Hom(K^x, O[j]) = Hom(ΦK^x, J₀[j])`. For `j = 3`: `φ(ΦK^x) ≤ φ⁺(J₀[3]) = φ⁺(J₀[1]) + 2`; for
`j = 4`, Serre duality gives `Hom(J₀[4 − 2], ΦK^x) ≠ 0`, so `φ⁻(J₀[1]) + 1 ≤ φ(ΦK^x)`. As
`J₀[1] ∈ 𝒜_α` with `φ⁺(J₀) < 0` (`prop:G4-bounds`(a)), `0 < φ⁻(J₀[1]) ≤ φ⁺(J₀[1]) < 1`: the window
is `(1, 3)`.

Follow-on paper: thm:G4 -/
theorem window_J0 {m M φ : ℝ} (hm : 0 < m) (hM : M < 1)
    (hlo : m + ((4 - 2 - 1 : ℤ) : ℝ) ≤ φ) (hhi : φ ≤ M + ((3 - 1 : ℤ) : ℝ)) : 1 < φ ∧ φ < 3 := by
  push_cast at hlo hhi; constructor <;> linarith

/-- **`K^x` has `τ`-phase `2`.** `Z_τ(K^x) = Z_{σ_α}(ΦK^x) = +6` (`Z_values`, `Kx4_eq`) forces an
even phase (`phase_even`); either window (`window_PL` or `window_J0`) then gives `2`.

Follow-on paper: thm:G4 -/
theorem Kx_phase_two {r φ : ℝ} (hr : 0 < r) (hZ : (r : ℂ) * exp (↑(Real.pi * φ) * I) = 6)
    (hwin : 1 < φ ∧ φ < 7 / 2) : φ = 2 :=
  phase_two (phase_even hr hZ) hwin.1 (by linarith [hwin.2])

/-! ### Comparison with `prop:fourfold-obstruction` -/

/-- **`F_L[2]` has `τ`-phase `φ(P_L) + 1 ∈ (1, 3/2)`** (`ΦF_L = P_L[−1]`), so with
`s = φ_τ(K^x) = 2` it lies in `P_τ(s − 1, s] = P_τ(1, 2]`, as does `K^x`. -/
theorem FL2_window {φPL : ℝ} (h0 : 0 < φPL) (h1 : φPL < 1 / 2) :
    (1 < φPL - 1 + 2 ∧ φPL - 1 + 2 < 3 / 2) ∧ ((2 : ℝ) - 1 < φPL + 1 ∧ φPL + 1 ≤ 2) ∧
      ((2 : ℝ) - 1 < 2 ∧ (2 : ℝ) ≤ 2) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`s₀ ≥ φ_τ(F_L[2])` is forced:** `Hom(P_L[−1], J₀) ≠ 0` gives `φ(P_L) − 1 ≤ φ⁺(J₀)`, so
`s₀ ≥ 2 + φ⁺(J₀) ≥ φ(P_L) + 1`. Independently `s₀ ≥ 3/2` by definition.

Follow-on paper: rem:G4-plane(i) -/
theorem s0_ge_FL2 {φPL p₀ p₁ : ℝ} (h : φPL - 1 ≤ p₀) : φPL + 1 ≤ s0 p₀ p₁ ∧ 3 / 2 ≤ s0 p₀ p₁ :=
  ⟨by
    have : 2 + p₀ ≤ s0 p₀ p₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith, le_max_right _ _⟩

/-- **The hearts compared.** For `s ∈ [s₀, 2)`, the heart `P_τ(s, s + 1]` contains `K^x`
(phase `2`) and not `F_L[2]` (phase `φ(P_L) + 1 ≤ s₀ ≤ s`), so the obstruction of
`prop:fourfold-obstruction` (a morphism `F_L[2] → O[2]` from the heart to `ℬ`) does not
arise; the heart `P_τ(1, 2]` (`s = 1`) contains both `K^x` and `F_L[2]`.

Follow-on paper: rem:G4-plane(i) -/
theorem heart_compare {φPL s₀ s : ℝ} (h0 : 0 < φPL) (h1 : φPL < 1 / 2) (hs₀ : φPL + 1 ≤ s₀)
    (hs : s₀ ≤ s) (hs2 : s < 2) :
    (s < 2 ∧ 2 ≤ s + 1) ∧ ¬ (s < φPL + 1) ∧ (1 < φPL + 1 ∧ φPL + 1 ≤ 2) ∧ (1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2) := by
  refine ⟨⟨hs2, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩, by norm_num⟩

/-! ### The stability of `O_x` in the glued heart (`thm:G4`) -/

/-- **The cited inputs** for `F = O_x` in the glued heart of `thm:G4`: `σ_𝒯 = τ_s` with heart
`P_τ(s, s + 1]` and charge `V = e^{−iπs}Z_τ`, `σ_𝒩 = ν` with heart `ℬ = ⟨O[2], O(1)[1], O(2)⟩`.
The existence of the glued condition (CP Thm. 3.6, whose conditions the follow-on paper verifies
from `prop:G4-bounds`; see `s0_bounds`) is not modelled: `M` is assumed to be a glued heart. -/
structure G4Cited (M : GluedGeometric.TwoBlock) (F : M.Obj) : Prop where
  /-- `λO_x = K^x` is `τ`-semistable, since it is `τ`-stable on every smooth cubic fourfold
  (follow-on paper, Prop. `prop:Kx-stable`, whose wall-crossing is `KrzPlane.KxCrossing`; for `X`
  containing no plane also LPZ Prop. 5.7 and Thm. 3.8). -/
  Kx_semistable : G3Holds.LamSemistable M F
  /-- (ii) `Hom(O_x, ℬ) = 0`: `Ext^{≤3}(O_x, O(k)) = 0` on a fourfold (Serre duality). -/
  homB : ∀ X, M.InB X → M.HomZero F X

/-- **The follow-on paper's own categorical steps** for `F = O_x`, not formalized. Their exact parts
are proved above: the classes (`Kx4_eq`, `Z_values`, `Nx_heart_parity`), the phase `2` of `K^x`
(`Kx_phase_two`), the range of `s` (`s0_bounds`, `phiT_range`).

Follow-on paper: thm:G4 -/
structure G4Own (M : GluedGeometric.TwoBlock) (F : M.Obj) (α s : ℝ) (u w₁ w₀ : ℂ) (R : ℝ) :
    Prop where
  /-- `O_x` lies in the glued heart: `K^x ∈ P_τ(s, s + 1]` (phase `2`) and `N_x ∈ ℬ`. -/
  memA : M.InA F
  lam_ne : M.lam F ≠ M.zero
  rho_ne : M.rho F ≠ M.zero
  /-- `V(λO_x) = e^{−iπs} Z_τ(K^x)`, with `Z_τ(K^x) = Z_{σ_α}(ΦK^x)` of class `2λ₁ + λ₂`. -/
  V_cls : M.V (M.lam F) = exp (↑(-(Real.pi * s)) * I) * Zku α 2 1
  /-- `W(N_x) = W(O(2)) + 5W(O(1)[1]) + 10W(O[2])` (`[N_x] = [O(2)] + 5[O(1)[1]] + 10[O[2]]`),
  with `W(O(2)) = Ru`. -/
  W_cls : M.W (M.rho F) = (R : ℂ) * u + 5 * w₁ + 10 * w₀
  /-- (ii) `Hom(P_τ(s, s + 1], O_x) = 0`: `ι^!O_x = ι^*O_x[−2] = K^x[−2]` has phase `0 ≤ s`. -/
  homT : ∀ X, M.InT X → M.HomZero X F
  /-- (iii) the nonzero proper quotients of `N_x` in `ℬ` are extensions of copies of `O(1)[1]`
  and `O[2]` (`Hom(O(k)[2 − k], N_x) = Hom(O(k)[2 − k], O_x) ≠ 0` only for `k = 2`). -/
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    ∃ j k : ℕ, (j ≠ 0 ∨ k ≠ 0) ∧ M.W Q = (j : ℂ) * w₁ + (k : ℂ) * w₀

/-- **The phases of `ν`:** `b = φ_ν(O(2))`, `a + 1`, `c + 2` with `b < min(a + 1, c + 2, 2 − s)`,
and `s ∈ [3/2, 2)` (`s ≥ s₀ ≥ 3/2`, `s0_bounds`). -/
structure G4Phases (s : ℝ) (u w₁ w₀ : ℂ) : Prop where
  s_lo : 3 / 2 ≤ s
  s_hi : s < 2
  u_im : 0 < u.im
  w₁_uhp : GluedGeometric.UHP w₁
  w₀_uhp : GluedGeometric.UHP w₀
  b_lt_a : u.arg < w₁.arg
  b_lt_c : u.arg < w₀.arg
  b_lt_T : u.arg < Real.pi * (2 - s)

/-- `e^{−iπs} · 6 = 6e^{iπ(2 − s)}`. -/
theorem V_eq (α s : ℝ) :
    exp (↑(-(Real.pi * s)) * I) * Zku α 2 1 = ((6 : ℝ) : ℂ) * exp (↑(Real.pi * (2 - s)) * I) := by
  rw [(Z_values α).2.2.2.1]
  have : (↑(Real.pi * (2 - s)) * I : ℂ) = ↑(-(Real.pi * s)) * I + 2 * Real.pi * I := by
    push_cast; ring
  rw [this, exp_add, exp_two_pi_mul_I]; push_cast; ring

/-- **`thm:G4`: `O_x` is stable in the glued heart** once `|W(O(2))|` is large: there is `R₀`
such that for `R > R₀` the hypotheses of `lem:glued-geometric` hold, with `φ_T = 2 − s` and
`φ_N = arg W(N_x)/π`, and `GluedGeometric.TwoBlock.glued_geometric` applies.

Follow-on paper: thm:G4 -/
theorem stable_Ox {α s : ℝ} {u w₁ w₀ : ℂ} (P : G4Phases s u w₁ w₀) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → ∀ (M : GluedGeometric.TwoBlock) (F : M.Obj),
      G4Cited M F → G4Own M F α s u w₁ w₀ R → M.Stable F := by
  have hπ := Real.pi_pos
  set Vx : ℂ := ((6 : ℝ) : ℂ) * exp (↑(Real.pi * (2 - s)) * I)
  obtain ⟨-, hT0, hT1, hargV⟩ := phiT_range P.s_lo P.s_hi
  have hVim : 0 < Vx.im := by
    simp only [Vx, exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_im, add_im, ofReal_re, ofReal_im,
      mul_re, add_re, I_re, I_im]
    norm_num
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hargV' : Vx.arg = Real.pi * (2 - s) := hargV
  obtain ⟨R₀, -, hR⟩ := W_test u w₁ w₀ Vx P.u_im P.w₁_uhp P.w₀_uhp hVim P.b_lt_a P.b_lt_c
    (by rw [hargV']; exact P.b_lt_T)
  refine ⟨R₀, fun R hR₀ M F C O ↦ ?_⟩
  obtain ⟨hWim, hWarg, hquot⟩ := hR R hR₀
  have hV : M.V (M.lam F) = Vx := by rw [O.V_cls, V_eq]
  have hW := O.W_cls
  have hVU : GluedGeometric.UHP (M.V (M.lam F)) := by rw [hV]; exact Or.inl hVim
  have hWU : GluedGeometric.UHP (M.W (M.rho F)) := by rw [hW]; exact Or.inl hWim
  have hlam : (M.V (M.lam F)).arg = Real.pi * (2 - s) := by rw [hV, hargV']
  have H : M.Hyp F (2 - s) ((M.W (M.rho F)).arg / Real.pi) :=
    { memA := O.memA, lam_ne := O.lam_ne, rho_ne := O.rho_ne, homT := O.homT, homB := C.homB
      lam_phase := hlam
      lam_semistable := fun G Q hs hG hQ hQ0 ↦ by
        rw [← hlam]; exact C.Kx_semistable G Q hs hG hQ hQ0
      rho_phase := by field_simp
      lt := by
        rw [div_lt_iff₀ hπ, mul_comm]
        rw [hW]; exact lt_of_lt_of_eq hWarg hargV'
      rho_quot := fun G Q hs hG hQ hG0 hQ0 ↦ by
        obtain ⟨j, k, hjk, hWQ⟩ := O.rho_quot G Q hs hG hQ hG0 hQ0
        have hQU := M.W_uhp hQ hQ0
        have hZ : M.Z F = Vx + ((R : ℂ) * u + 5 * w₁ + 10 * w₀) := by
          simp only [GluedGeometric.TwoBlock.Z, hV, hW]
        have hZU : GluedGeometric.UHP (M.Z F) := by
          rw [hZ]; exact Or.inl (by rw [add_im]; linarith)
        rw [GluedGeometric.arg_lt_arg_iff hZU hQU, hZ, hWQ]
        exact hquot j k hjk }
  exact GluedGeometric.TwoBlock.glued_geometric H

end K3Atoms.G4Holds
