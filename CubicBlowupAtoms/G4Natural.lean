/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.Reduction
public import CubicBlowupAtoms.G4OMinusOne

/-!
# Geometric conditions in the natural ordering of the cubic fourfold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up":
Corollary `cor:fourfold-natural`, the fourfold analogue of
`cor:threefold-natural`. For the conditions `σ = τ_s ∗ ν` of `prop:G4-glue` in the range of
`thm:G4` and `prop:G4-Om1`, the rotation of `σ` with heart `P_σ(ψ − 1, ψ]`,
`ψ = φ_σ(O(−1)[4])`, lies in the glued region of the natural decomposition
`𝔻_θ = ⟨O(−1), 𝒜_X, O, O(1)⟩` itself, not only of its coarsening
`⟨O(−1), ⟨𝒜_X, O, O(1)⟩⟩` (`cor:fourfold-reduction` of arXiv:2608.12191v4). It is geometric
(`thm:G4`, on every smooth cubic fourfold), which answers `ques:krz`.

## Main results

* Window arithmetic (`NatPhases`): `t_range` (`t = ψ − 1 ∈ (−1, 1 − s)`), `aprime_exists`
  (an `a′` for condition (2) of [CP, Thm. 3.6]), `windows` (for every `0 ≤ a′ < a′_max`: in the
  window `(t + a′, t + a′ + 1]` the only shift of `O(−1)[4]` is itself, of `O` is `O[1]`, of
  `O(1)` is `O(1)`; `λ(O(−1)[4])` lies above the window; `ι^!O[1]`, `ι^!O(1)` lie below it),
  `natPhases_of_G4` (the phase data of `thm:G4`/`prop:G4-Om1` satisfy `NatPhases` once
  `|W(O(2))|` is large).
* Hom-vanishing patterns on `X` (`hOX`, the table `h^i(O_X(m))`): `hom_O0_O1_pattern`
  (`Hom^{≤0}(O[1], O(1)) = 0`), `ext1_O0_O1` (`Ext¹(O[1], O(1)) = H⁰(O(1)) = ℂ⁶ ≠ 0`, so the
  conditions lie outside the selection region), `hom_S_O0_pattern`, `hom_S_O1_pattern`
  (`Hom^{≤0}(O(−1)[4], O[1]) = Hom^{≤0}(O(−1)[4], O(1)) = 0`).
* On Tau Ceti's stability conditions (model of `K3Atoms.Reduction`): `gluedAt_natural` (the
  heart `P_σ(r, r + 1]` is glued from `𝔻_θ` for every `r` satisfying the window conditions) and
  `fourfold_natural` (**`cor:fourfold-natural`**: the rotation `(ψ − 1) +ᵥ σ` is geometric if
  `σ` is, lies in the glued region of `𝔻_θ`, and satisfies condition (2) of [CP, Thm. 3.6] at
  some `0 < a′ < 1`).

## Implementation notes

"Glued at `r`" is `K3Atoms.Reduction.GluedAt` (restriction to every factor plus the
Collins–Polishchuk vanishing `Hom^{≤0}` between the factor slabs, for `i < j`); condition (2) of
[CP, Thm. 3.6] for the rotated factor conditions is `GluedAt` at `r = t + a′`. The cited inputs
(adjunctions, the sheaf cohomology of `O_X(m)` as Hom groups, the description of the slabs of the
exceptional factors, the phase bounds of `prop:G4-bounds` and `prop:G4-Om1` read on `σ`) are the
fields of `NaturalInputs`. All phase arithmetic and every Hom vanishing between the slabs is
proved here, from Tau Ceti's `hom_eq_zero_of_interval`.

## References

* [CP] Collins–Polishchuk, arXiv:0902.0323: Lemma 2.1, Prop. 2.2, Thm. 3.6.
* A. Kuznetsov, *Calabi–Yau and fractional Calabi–Yau categories*, arXiv:1509.07657
  (`𝖮³ ≅ [2]`, used in `prop:G4-Om1`).
-/

@[expose] public section

namespace K3Atoms.G4Natural

open Set

/-! ### Window arithmetic -/

/-- **The phase data of `cor:fourfold-natural`.** `s ∈ [s₀, 2)`, `s₀ ≥ 3/2`; `b`, `a + 1`,
`c + 2 ∈ (0, 1]` are the `ν`-phases of `O(2)`, `O(1)[1]`, `O[2]` (only `a`, `c` enter);
`ψ = φ_σ(O(−1)[4])`; `φlo = φ⁻_{τ_s}(λ(O(−1)[4]))`; `p₀`, `p₁` are upper bounds for the
`τ`-phases of `ι^!O`, `ι^!O(1)` (so `p₀ − s`, `p₁ − s` for their `τ_s`-phases). -/
structure NatPhases (s s₀ a c ψ φlo p₀ p₁ : ℝ) : Prop where
  s₀_lo : 3 / 2 ≤ s₀
  s_lo : s₀ ≤ s
  s_hi : s < 2
  a_lo : 0 < a + 1
  a_hi : a + 1 ≤ 1
  c_lo : 0 < c + 2
  c_hi : c + 2 ≤ 1
  /-- `O(−1)[4]` lies in the heart of `σ`. -/
  ψ_pos : 0 < ψ
  /-- `prop:G4-Om1`: `φ_σ(O(−1)[4]) < min(a + 1, c + 2, 2 − s)` for `|W(O(2))|` large. -/
  ψ_a : ψ < a + 1
  ψ_c : ψ < c + 2
  ψ_T : ψ < 2 - s
  /-- `lamF_window`: `φ⁻_{τ_s}(λF) > 2 − s` (`prop:G4-bounds`(c), `𝖮³ ≅ [2]`). -/
  lam : 2 - s < φlo
  /-- `prop:G4-bounds`, last clause: `φ⁺_τ(ι^!O) ≤ s₀ − 2`. -/
  ι₀ : p₀ ≤ s₀ - 2
  /-- `prop:G4-bounds`, last clause: `φ⁺_τ(ι^!O(1)) ≤ s₀ − 1`. -/
  ι₁ : p₁ ≤ s₀ - 1

namespace NatPhases

variable {s s₀ a c ψ φlo p₀ p₁ : ℝ}

/-- **The rotation**: `t = ψ − 1 ∈ (−1, 1 − s) ⊂ (−1, −1/2]`.

Follow-on paper: cor:fourfold-natural -/
theorem t_range (P : NatPhases s s₀ a c ψ φlo p₀ p₁) :
    -1 < ψ - 1 ∧ ψ - 1 < 1 - s ∧ 1 - s ≤ -1 / 2 := by
  have := P.ψ_pos; have := P.ψ_T; have := P.s₀_lo; have := P.s_lo
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **An `a′` for condition (2) of [CP, Thm. 3.6]**: `0 < a′ < 1` with
`a′ < min(c + 2 − ψ, a + 1 − ψ, 2 − s − ψ)`.

Follow-on paper: cor:fourfold-natural -/
theorem aprime_exists (P : NatPhases s s₀ a c ψ φlo p₀ p₁) :
    ∃ a' : ℝ, 0 < a' ∧ a' < 1 ∧ a' < c + 2 - ψ ∧ a' < a + 1 - ψ ∧ a' < 2 - s - ψ := by
  have := P.ψ_a; have := P.ψ_c; have := P.ψ_T; have := P.a_hi; have := P.ψ_pos
  set m := min (min (c + 2 - ψ) (a + 1 - ψ)) (2 - s - ψ)
  have hm : 0 < m := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have h1 : m ≤ c + 2 - ψ := le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : m ≤ a + 1 - ψ := le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : m ≤ 2 - s - ψ := min_le_right _ _
  exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- An integer `m` with `−1 < m < 1` is `0`. -/
theorem int_eq_zero {m : ℤ} (h1 : (-1 : ℝ) < m) (h2 : (m : ℝ) < 1) : m = 0 := by
  have : -1 < m := by exact_mod_cast h1
  have : m < 1 := by exact_mod_cast h2
  omega

/-- An integer `m` with `0 < m < 2` is `1`. -/
theorem int_eq_one {m : ℤ} (h1 : (0 : ℝ) < m) (h2 : (m : ℝ) < 2) : m = 1 := by
  have : 0 < m := by exact_mod_cast h1
  have : m < 2 := by exact_mod_cast h2
  omega

/-- **The windows of `cor:fourfold-natural`.** Let `r = ψ − 1 + a′` with
`0 ≤ a′ < min(c + 2 − ψ, a + 1 − ψ, 2 − s − ψ)` (this forces `a′ < 1/2`; `a′ = 0`: the heart;
`a′ > 0`: condition (2) of [CP, Thm. 3.6]). In `(r, r + 1]`:
* (1) the only shift `O(−1)[4 + m]` (phase `ψ + m`) is `m = 0`;
* (2) the only shift `O[m]` (phase `c + m`) is `m = 1`, and `c + 1` lies there;
* (3) the only shift `O(1)[m]` (phase `a + m`) is `m = 0`, and `a` lies there;
* (4) `r + 1 < φlo`: `λ(O(−1)[4])` lies above the window;
* (5) `(p₀ − s) + 1 ≤ r` and (6) `p₁ − s ≤ r`: `ι^!O[1]` and `ι^!O(1)` lie below it.

Follow-on paper: cor:fourfold-natural -/
theorem windows (P : NatPhases s s₀ a c ψ φlo p₀ p₁) {a' : ℝ} (h0 : 0 ≤ a')
    (hc : a' < c + 2 - ψ) (ha : a' < a + 1 - ψ) (hT : a' < 2 - s - ψ) :
    (∀ m : ℤ, ψ + m ∈ Ioc (ψ - 1 + a') (ψ - 1 + a' + 1) → m = 0) ∧
    (c + 1 ∈ Ioc (ψ - 1 + a') (ψ - 1 + a' + 1) ∧
      ∀ m : ℤ, c + m ∈ Ioc (ψ - 1 + a') (ψ - 1 + a' + 1) → m = 1) ∧
    (a ∈ Ioc (ψ - 1 + a') (ψ - 1 + a' + 1) ∧
      ∀ m : ℤ, a + m ∈ Ioc (ψ - 1 + a') (ψ - 1 + a' + 1) → m = 0) ∧
    ψ - 1 + a' + 1 < φlo ∧ p₀ - s + 1 ≤ ψ - 1 + a' ∧ p₁ - s ≤ ψ - 1 + a' := by
  have := P.ψ_pos; have := P.c_hi; have := P.a_hi; have := P.lam; have := P.ι₀; have := P.ι₁
  have := P.s_lo; have := P.s₀_lo
  refine ⟨fun m hm ↦ ?_, ⟨⟨by linarith, by linarith⟩, fun m hm ↦ ?_⟩,
    ⟨⟨by linarith, by linarith⟩, fun m hm ↦ ?_⟩, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm1, hm2⟩ := hm
    exact int_eq_zero (by linarith) (by linarith)
  · obtain ⟨hm1, hm2⟩ := hm
    exact int_eq_one (by linarith) (by linarith)
  · obtain ⟨hm1, hm2⟩ := hm
    exact int_eq_zero (by linarith) (by linarith)

end NatPhases

/-- **The phase data of `thm:G4` and `prop:G4-Om1` satisfy `NatPhases`** once `|W(O(2))| = R` is
large (`arg W(O(2)) = arg u` fixed). Here `a + 1 = arg W(O(1)[1])/π`, `c + 2 = arg W(O[2])/π`
and `ψ = arg Z(O(−1)[4])/π`, `Z(O(−1)[4]) = V(λF) + Ru + 6w₁ + 15w₀`, for any value `V(λF)`.

Follow-on paper: cor:fourfold-natural (hypotheses) -/
theorem natPhases_of_G4 {s s₀ φlo p₀ p₁ : ℝ} {u w₁ w₀ : ℂ} (P : G4Holds.G4Phases s u w₁ w₀)
    (Vlam : ℂ) (hs₀ : 3 / 2 ≤ s₀) (hs : s₀ ≤ s) (hlam : 2 - s < φlo) (h₀ : p₀ ≤ s₀ - 2)
    (h₁ : p₁ ≤ s₀ - 1) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      NatPhases s s₀ (w₁.arg / Real.pi - 1) (w₀.arg / Real.pi - 2)
        ((Vlam + ((R : ℂ) * u + 6 * w₁ + 15 * w₀)).arg / Real.pi) φlo p₀ p₁ := by
  set e : ℂ := ((6 : ℝ) : ℂ) * Complex.exp (↑(Real.pi * (2 - s)) * Complex.I)
  obtain ⟨-, -, -, hargE⟩ := G4Holds.phiT_range P.s_lo P.s_hi
  have hπ := Real.pi_pos
  have heim : 0 < e.im := by
    simp only [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.add_re,
      Complex.I_re, Complex.I_im]
    norm_num
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [P.s_hi]) (by nlinarith [P.s_lo])
  obtain ⟨R₀, hR⟩ := G4OMinusOne.W_test_gen 6 15 u w₁ w₀ Vlam e P.u_im P.w₁_uhp P.w₀_uhp heim
    P.b_lt_a P.b_lt_c (by rw [hargE]; exact P.b_lt_T)
  refine ⟨R₀, fun R hR₀ ↦ ?_⟩
  obtain ⟨hZim, hZarg, hq⟩ := hR R hR₀
  have e6 : ((6 : ℕ) : ℂ) = 6 := by norm_num
  have e15 : ((15 : ℕ) : ℂ) = 15 := by norm_num
  rw [e6, e15] at hZim hZarg hq
  set Z := Vlam + ((R : ℂ) * u + 6 * w₁ + 15 * w₀)
  have hZU : GluedGeometric.UHP Z := Or.inl hZim
  have hZ1 : Z.arg < w₁.arg := by
    rw [GluedGeometric.arg_lt_arg_iff hZU P.w₁_uhp]
    simpa using hq 1 0 (Or.inl one_ne_zero)
  have hZ0 : Z.arg < w₀.arg := by
    rw [GluedGeometric.arg_lt_arg_iff hZU P.w₀_uhp]
    simpa using hq 0 1 (Or.inr one_ne_zero)
  have hZT : Z.arg < Real.pi * (2 - s) := by rw [← hargE]; exact hZarg
  have hZp := hZU.arg_pos
  have h1p := P.w₁_uhp.arg_pos
  have h0p := P.w₀_uhp.arg_pos
  have h1π := Complex.arg_le_pi w₁
  have h0π := Complex.arg_le_pi w₀
  refine
    { s₀_lo := hs₀, s_lo := hs, s_hi := P.s_hi, lam := hlam, ι₀ := h₀, ι₁ := h₁
      a_lo := by rw [sub_add_cancel]; positivity
      a_hi := by rw [sub_add_cancel, div_le_one hπ]; exact h1π
      c_lo := by rw [sub_add_cancel]; positivity
      c_hi := by rw [sub_add_cancel, div_le_one hπ]; exact h0π
      ψ_pos := by positivity
      ψ_a := by rw [sub_add_cancel]; exact div_lt_div_of_pos_right hZ1 hπ
      ψ_c := by rw [sub_add_cancel]; exact div_lt_div_of_pos_right hZ0 hπ
      ψ_T := by rw [div_lt_iff₀ hπ]; linarith }

/-! ### Hom-vanishing patterns on `X` -/

/-- `h⁰(O_{ℙ⁵}(d)) = binom(d + 5, 5)` for `d ≥ 0`, else `0`. -/
def h0P5 (d : ℤ) : ℕ := if 0 ≤ d then (d + 5).toNat.choose 5 else 0

/-- **`h^i(O_X(m))` on a smooth cubic fourfold `X ⊂ ℙ⁵`** (from `0 → O(m − 3) → O(m) → O_X(m) → 0`
and the cohomology of `ℙ⁵`): `h⁰ = h⁰(O_{ℙ⁵}(m)) − h⁰(O_{ℙ⁵}(m − 3))`,
`h⁴(O_X(m)) = h⁰(O_X(−3 − m))` (Serre duality, `ω_X = O(−3)`), and `0` in all other degrees. -/
def hOX (i m : ℤ) : ℕ :=
  if i = 0 then h0P5 m - h0P5 (m - 3)
  else if i = 4 then h0P5 (-3 - m) - h0P5 (-6 - m) else 0

theorem hOX_neg {i : ℤ} (hi : i < 0) (m : ℤ) : hOX i m = 0 := by
  unfold hOX; split_ifs <;> omega

/-- The values used: `h⁰(O_X) = 1`, `h⁰(O_X(1)) = 6`, `h⁰(O_X(2)) = 21`, `h⁴(O_X(−3)) = 1`,
and `h⁴(O_X(m)) = 0` for `m = 1, 2`. -/
theorem hOX_values : hOX 0 0 = 1 ∧ hOX 0 1 = 6 ∧ hOX 0 2 = 21 ∧ hOX 4 (-3) = 1 ∧
    hOX 4 1 = 0 ∧ hOX 4 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`Hom^{≤0}(O[1], O(1)) = 0`**: `Hom(O[1], O(1)[k]) = H^{k−1}(O_X(1))`, `k ≤ 0`. More generally,
`Hom(O[m], O(1)[m′ + k]) = H^{m′+k−m}(O_X(1))` vanishes for `m = 1`, `m′ = 0`, `k ≤ 0`.

Follow-on paper: cor:fourfold-natural (proof: the rotated factor hearts) -/
theorem hom_O0_O1_pattern (k : ℤ) (hk : k ≤ 0) : hOX (0 + k - 1) 1 = 0 := hOX_neg (by omega) 1

/-- **`Ext¹(O[1], O(1)) = H⁰(O_X(1)) = ℂ⁶ ≠ 0`**: there are extensions between the factor hearts
`⟨O[1]⟩` and `⟨O(1)⟩` of the rotated condition, which therefore lies outside the selection region
(arXiv:2608.12191v4, `prop:krz-selection`).

Follow-on paper: cor:fourfold-natural, the paragraph after it -/
theorem ext1_O0_O1 : hOX (0 + 1 - 1) 1 = 6 ∧ hOX (0 + 1 - 1) 1 ≠ 0 := by
  refine ⟨by decide, by decide⟩

/-- **`Hom^{≤0}(O(−1)[4], O[1]) = 0`**: `Hom(O(−1)[4 + m], O[m′ + k]) = H^{m′+k−m−4}(O_X(1))`
vanishes for `m = 0`, `m′ = 1`, `k ≤ 0`.

Follow-on paper: cor:fourfold-natural (proof: condition (2) of [CP, Thm. 3.6]) -/
theorem hom_S_O0_pattern (k : ℤ) (hk : k ≤ 0) : hOX (1 + k - 0 - 4) 1 = 0 :=
  hOX_neg (by omega) 1

/-- **`Hom^{≤0}(O(−1)[4], O(1)) = 0`**: `Hom(O(−1)[4 + m], O(1)[m′ + k]) = H^{m′+k−m−4}(O_X(2))`
vanishes for `m = m′ = 0`, `k ≤ 0`.

Follow-on paper: cor:fourfold-natural (proof: condition (2) of [CP, Thm. 3.6]) -/
theorem hom_S_O1_pattern (k : ℤ) (hk : k ≤ 0) : hOX (0 + k - 0 - 4) 2 = 0 :=
  hOX_neg (by omega) 2

/-! ### The gluing along `𝔻_θ`, on Tau Ceti -/

section Stab

open CategoryTheory Limits Pretriangulated TauCeti Reduction

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Shifting moves an interval subcategory: `E ∈ P(I)`, `x + n ∈ J` for `x ∈ I` ⇒ `E[n] ∈ P(J)`. -/
theorem interval_shift_of {s : Slicing C} {I J : Set ℝ} {E : C} (h : s.interval I E) (n : ℤ)
    (hIJ : ∀ x ∈ I, x + n ∈ J) : s.interval J (E⟦n⟧) := by
  rw [Slicing.interval_shift_iff]
  exact s.interval_mono (fun x hx ↦ hIJ x hx) _ h

/-- **Hom vanishing from phases**: if every phase of `X` exceeds `q` and `Y ∈ P(≤ q)`, then
`Hom^{≤0}(X, Y) = 0`. -/
theorem homLeZero_of_phases {s : Slicing C} {I : Set ℝ} {X Y : C} {q : ℝ} (hX : s.interval I X)
    (hY : s.interval (Iic q) Y) (hq : ∀ x ∈ I, q < x) : HomLeZero X Y := by
  intro k hk f
  have hY' : s.interval (Iic (q + k)) (Y⟦k⟧) :=
    interval_shift_of hY k (fun x hx ↦ by simp only [mem_Iic] at hx ⊢; linarith)
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  exact s.hom_eq_zero_of_interval (fun x hx y hy ↦ by
    simp only [mem_Iic] at hy; linarith [hq x hx]) hX hY' f

variable [EssentiallySmall.{w} C] {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- **The inputs of `cor:fourfold-natural`** (cited facts and steps proved elsewhere in the paper),
for `σ = τ_s ∗ ν` glued from `eq:kuzSOD`, and the factors `gen = ⟨O(−1)⟩`, `𝒜_X`, `⟨O⟩`, `⟨O(1)⟩`
of `𝔻_θ`. Objects: `S = 𝖲(O(2)) ≅ O(−1)[4]`, `EO = O`, `EO1 = O(1)`, `IO0 = ι^!O`,
`IO1 = ι^!O(1)`, `LF = λ(O(−1)[4]) = ι^*O(−1)[4]`. On `𝒜_X` the `σ`-phases are the
`τ_s`-phases ([CP, Prop. 2.2(3)]). -/
structure NaturalInputs (σ : StabilityCondition v) (AX O₀ O₁ gen : ObjectProperty C)
    (S EO EO1 IO0 IO1 LF : C) (ψ a c φlo q₀ q₁ : ℝ) : Prop where
  /-- `σ` restricts to `⟨O(−1)⟩ ≃ D^b(pt)` (`O(−1)[4]` is `σ`-stable, `prop:G4-Om1`). -/
  restricts_gen : Restricts σ.slicing gen
  /-- `φ⁺(ι^!O) ≤ q₀` (`prop:G4-bounds`, in `τ_s`-normalisation). -/
  IO0_le : σ.slicing.interval (Iic q₀) IO0
  /-- `φ⁺(ι^!O(1)) ≤ q₁` (`prop:G4-bounds`, in `τ_s`-normalisation). -/
  IO1_le : σ.slicing.interval (Iic q₁) IO1
  /-- `φ⁻(λ(O(−1)[4])) ≥ φlo` (`lamF_window`). -/
  LF_ge : σ.slicing.interval (Ici φlo) LF
  /-- `⟨O(−1)⟩ ≃ D^b(pt)`, with `O(−1)[4]` stable of phase `ψ`: an object of `gen` with phases in
  `I` is a sum of shifts `O(−1)[4 + m]` with `ψ + m ∈ I`, so `Hom^{≤0}` out of it vanishes when it
  vanishes out of each of these shifts. -/
  gen_src : ∀ (I : Set ℝ) (X Y : C), gen X → σ.slicing.interval I X →
    (∀ m : ℤ, ψ + m ∈ I → HomLeZero (S⟦m⟧) Y) → HomLeZero X Y
  /-- `⟨O⟩ ≃ D^b(pt)`, with `O` stable of phase `c` (`O[2]` simple of phase `c + 2` in `ℬ`):
  `Hom^{≤0}` out of an object of `⟨O⟩` with phases in `I` vanishes if it vanishes out of the
  shifts `O[m]`, `c + m ∈ I`. -/
  O0_src : ∀ (I : Set ℝ) (X Y : C), O₀ X → σ.slicing.interval I X →
    (∀ m : ℤ, c + m ∈ I → HomLeZero (EO⟦m⟧) Y) → HomLeZero X Y
  /-- As `O0_src`, for `Hom^{≤0}` into an object of `⟨O⟩`. -/
  O0_tgt : ∀ (I : Set ℝ) (X Y : C), O₀ Y → σ.slicing.interval I Y →
    (∀ m : ℤ, c + m ∈ I → HomLeZero X (EO⟦m⟧)) → HomLeZero X Y
  /-- As `O0_tgt`, for `⟨O(1)⟩`, with `O(1)` stable of phase `a` (`O(1)[1]` of phase `a + 1`). -/
  O1_tgt : ∀ (I : Set ℝ) (X Y : C), O₁ Y → σ.slicing.interval I Y →
    (∀ m : ℤ, a + m ∈ I → HomLeZero X (EO1⟦m⟧)) → HomLeZero X Y
  /-- Adjunction `ι ⊣ ι^!`: `Hom(X, O[m][k]) = Hom(X, ι^!O[m][k])` for `X ∈ 𝒜_X`. -/
  adj0 : ∀ X, AX X → ∀ m k : ℤ, HomZero X (IO0⟦m⟧) k → HomZero X (EO⟦m⟧) k
  /-- Adjunction `ι ⊣ ι^!`: `Hom(X, O(1)[m][k]) = Hom(X, ι^!O(1)[m][k])` for `X ∈ 𝒜_X`. -/
  adj1 : ∀ X, AX X → ∀ m k : ℤ, HomZero X (IO1⟦m⟧) k → HomZero X (EO1⟦m⟧) k
  /-- Adjunction `ι^* ⊣ ι`: `Hom(O(−1)[4 + m], Y[k]) = Hom(λ(O(−1)[4])[m], Y[k])` for
  `Y ∈ 𝒜_X`. -/
  adjS : ∀ Y, AX Y → ∀ m k : ℤ, HomZero (LF⟦m⟧) Y k → HomZero (S⟦m⟧) Y k
  /-- `Hom(O[m], O(1)[m′][k]) = H^{m′+k−m}(O_X(1))`. -/
  hom_O0_O1 : ∀ m m' k : ℤ, hOX (m' + k - m) 1 = 0 → HomZero (EO⟦m⟧) (EO1⟦m'⟧) k
  /-- `Hom(O(−1)[4 + m], O[m′][k]) = H^{m′+k−m−4}(O_X(1))`. -/
  hom_S_O0 : ∀ m m' k : ℤ, hOX (m' + k - m - 4) 1 = 0 → HomZero (S⟦m⟧) (EO⟦m'⟧) k
  /-- `Hom(O(−1)[4 + m], O(1)[m′][k]) = H^{m′+k−m−4}(O_X(2))`. -/
  hom_S_O1 : ∀ m m' k : ℤ, hOX (m' + k - m - 4) 2 = 0 → HomZero (S⟦m⟧) (EO1⟦m'⟧) k

/-- **The heart `P_σ(r, r + 1]` is glued from `𝔻_θ = ⟨O(−1), 𝒜_X, O, O(1)⟩`** for every `r` at
which (1) the only shift of `O(−1)[4]` in the window is itself, (2) the only shift of `O` is
`O[1]`, (3) the only shift of `O(1)` is `O(1)`, (4) `λ(O(−1)[4])` lies above the window, and
(5), (6) `ι^!O[1]`, `ι^!O(1)` lie below it. The six vanishings `Hom^{≤0}` between the factor
slabs are proved from phases and the Hom patterns.

Follow-on paper: cor:fourfold-natural (proof: the rotated factor hearts and condition (2) of
[CP, Thm. 3.6]) -/
theorem gluedAt_natural {σ : StabilityCondition v} {AX O₀ O₁ O₂ gen : ObjectProperty C}
    {S EO EO1 IO0 IO1 LF : C} {ψ a c φlo q₀ q₁ r : ℝ}
    (hglued : Glued ![AX, O₀, O₁, O₂] σ)
    (N : NaturalInputs σ AX O₀ O₁ gen S EO EO1 IO0 IO1 LF ψ a c φlo q₀ q₁)
    (h1 : ∀ m : ℤ, ψ + m ∈ Ioc r (r + 1) → m = 0)
    (h2 : ∀ m : ℤ, c + m ∈ Ioc r (r + 1) → m = 1)
    (h3 : ∀ m : ℤ, a + m ∈ Ioc r (r + 1) → m = 0)
    (h4 : r + 1 < φlo) (h5 : q₀ + 1 ≤ r) (h6 : q₁ ≤ r) :
    GluedAt ![gen, AX, O₀, O₁] σ.slicing r := by
  -- the slab of `𝒜_X` lies in `P(≤ r + 1)`
  have slab_le : ∀ {Y : C}, σ.slicing.interval (Ioc r (r + 1)) Y →
      σ.slicing.interval (Iic (r + 1)) Y :=
    fun hY ↦ σ.slicing.interval_mono Ioc_subset_Iic_self _ hY
  -- `Hom^{≤0}(O(−1)[4], Y) = 0` for `Y ∈ 𝒜_X` in the slab (window condition (4))
  have genAX : ∀ {Y : C}, AX Y → σ.slicing.interval (Ioc r (r + 1)) Y →
      HomLeZero (S⟦(0 : ℤ)⟧) Y := by
    intro Y hY hYs k hk
    refine N.adjS Y hY 0 k ?_
    have hL : σ.slicing.interval (Ici (φlo + ((0 : ℤ) : ℝ))) (LF⟦(0 : ℤ)⟧) :=
      interval_shift_of N.LF_ge 0 (fun x hx ↦ by simp only [mem_Ici] at hx ⊢; linarith)
    exact homLeZero_of_phases hL (slab_le hYs) (fun x hx ↦ by
      simp only [mem_Ici, Int.cast_zero, add_zero] at hx; linarith) k hk
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact N.restricts_gen
    · exact hglued.1 0
    · exact hglued.1 1
    · exact hglued.1 2
  intro i j hij X Y hX hXs hY hYs
  fin_cases i <;> fin_cases j <;> simp at hij
  · -- (O(−1), 𝒜_X)
    exact N.gen_src _ X Y hX hXs (fun m hm ↦ by obtain rfl := h1 m hm; exact genAX hY hYs)
  · -- (O(−1), O)
    refine N.gen_src _ X Y hX hXs (fun m hm ↦ ?_)
    obtain rfl := h1 m hm
    refine N.O0_tgt _ _ Y hY hYs (fun m' hm' ↦ ?_)
    obtain rfl := h2 m' hm'
    intro k hk
    exact N.hom_S_O0 0 1 k (hom_S_O0_pattern k hk)
  · -- (O(−1), O(1))
    refine N.gen_src _ X Y hX hXs (fun m hm ↦ ?_)
    obtain rfl := h1 m hm
    refine N.O1_tgt _ _ Y hY hYs (fun m' hm' ↦ ?_)
    obtain rfl := h3 m' hm'
    intro k hk
    exact N.hom_S_O1 0 0 k (hom_S_O1_pattern k hk)
  · -- (𝒜_X, O)
    refine N.O0_tgt _ X Y hY hYs (fun m' hm' ↦ ?_)
    obtain rfl := h2 m' hm'
    intro k hk
    refine N.adj0 X hX 1 k ?_
    have hI : σ.slicing.interval (Iic (q₀ + ((1 : ℤ) : ℝ))) (IO0⟦(1 : ℤ)⟧) :=
      interval_shift_of N.IO0_le 1 (fun x hx ↦ by simp only [mem_Iic] at hx ⊢; linarith)
    exact homLeZero_of_phases hXs hI (fun x hx ↦ by
      simp only [Int.cast_one]; linarith [hx.1]) k hk
  · -- (𝒜_X, O(1))
    refine N.O1_tgt _ X Y hY hYs (fun m' hm' ↦ ?_)
    obtain rfl := h3 m' hm'
    intro k hk
    refine N.adj1 X hX 0 k ?_
    have hI : σ.slicing.interval (Iic (q₁ + ((0 : ℤ) : ℝ))) (IO1⟦(0 : ℤ)⟧) :=
      interval_shift_of N.IO1_le 0 (fun x hx ↦ by simp only [mem_Iic] at hx ⊢; linarith)
    exact homLeZero_of_phases hXs hI (fun x hx ↦ by
      simp only [Int.cast_zero, add_zero]; linarith [hx.1]) k hk
  · -- (O, O(1))
    refine N.O0_src _ X Y hX hXs (fun m hm ↦ ?_)
    obtain rfl := h2 m hm
    refine N.O1_tgt _ _ Y hY hYs (fun m' hm' ↦ ?_)
    obtain rfl := h3 m' hm'
    intro k hk
    exact N.hom_O0_O1 1 0 k (hom_O0_O1_pattern k hk)

/-- **Cor. `cor:fourfold-natural`.** Let `σ = τ_s ∗ ν` be glued from `eq:kuzSOD`, with the phase
data `NatPhases` (the range of `thm:G4` and `prop:G4-Om1`; `ψ = φ_σ(O(−1)[4])`) and the inputs
`NaturalInputs`. Then the rotation `(ψ − 1) +ᵥ σ`, with heart `P_σ(ψ − 1, ψ]`,
* is geometric if `σ` is (by `thm:G4`, on every smooth cubic fourfold);
* lies in the glued region of the natural decomposition `𝔻_θ = ⟨O(−1), 𝒜_X, O, O(1)⟩`;
* and is glued in the sense of [CP, Thm. 3.6] itself: there is `0 < a′ < 1` at which the rotated
  factor conditions satisfy condition (2) (`GluedAt` at `a′`).

Follow-on paper: cor:fourfold-natural -/
theorem fourfold_natural {Pt : Type*} (pt : Pt → C) {σ : StabilityCondition v}
    {AX O₀ O₁ O₂ gen : ObjectProperty C} {S EO EO1 IO0 IO1 LF : C}
    {s s₀ a c ψ φlo p₀ p₁ : ℝ}
    (hglued : Glued ![AX, O₀, O₁, O₂] σ) (P : NatPhases s s₀ a c ψ φlo p₀ p₁)
    (N : NaturalInputs σ AX O₀ O₁ gen S EO EO1 IO0 IO1 LF ψ a c φlo (p₀ - s) (p₁ - s)) :
    (Geometric pt σ.slicing → Geometric pt ((((ψ - 1 : ℝ) : ℂ) +ᵥ σ).slicing)) ∧
      Glued ![gen, AX, O₀, O₁] (((ψ - 1 : ℝ) : ℂ) +ᵥ σ) ∧
      ∃ a' : ℝ, 0 < a' ∧ a' < 1 ∧
        GluedAt ![gen, AX, O₀, O₁] ((((ψ - 1 : ℝ) : ℂ) +ᵥ σ).slicing) a' := by
  have key : ∀ a' : ℝ, 0 ≤ a' → a' < 1 → a' < c + 2 - ψ → a' < a + 1 - ψ → a' < 2 - s - ψ →
      GluedAt ![gen, AX, O₀, O₁] σ.slicing (ψ - 1 + a') := by
    intro a' h0 h1 hc ha hT
    obtain ⟨w1, ⟨-, w2⟩, ⟨-, w3⟩, w4, w5, w6⟩ := P.windows h0 hc ha hT
    exact gluedAt_natural hglued N w1 w2 w3 w4 w5 w6
  have hψ := P.ψ_pos
  refine ⟨fun hg ↦ (geometric_vadd_iff pt σ _).2 hg, ?_, ?_⟩
  · rw [glued_vadd_iff]
    have := key 0 le_rfl one_pos (by linarith [P.ψ_c]) (by linarith [P.ψ_a])
      (by linarith [P.ψ_T])
    rwa [add_zero] at this
  · obtain ⟨a', h0, h1, hc, ha, hT⟩ := P.aprime_exists
    refine ⟨a', h0, h1, ?_⟩
    rw [StabilityCondition.slicing_vadd, gluedAt_shift_iff, Complex.ofReal_re]
    have := key a' h0.le h1 hc ha hT
    rwa [show a' + (ψ - 1) = ψ - 1 + a' by ring]

end Stab

end K3Atoms.G4Natural
