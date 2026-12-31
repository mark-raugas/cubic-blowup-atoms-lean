/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.G3Inequalities
public import CubicBlowupAtoms.G3Holds
public import CubicBlowupAtoms.G4Holds

/-!
# Which windows of the Kuznetsov heart glue with the exceptional hearts

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the footnote
on the gluing theorems of Karube–Robotis–Zuliani [KRZ, Thms 2.55, 2.72] in its introduction, the
sentence of Remark `rem:G3-choices` on the window with `K_y[2]` at phase one, and the sentence after
Proposition `prop:G4-glue` (the gluing holds for every `s ≥ s₀`). The theorem numbers of [KRZ] are
those of arXiv:2601.20739v2.

The exceptional hearts are `ℬ = ⟨O(1), O[1]⟩` on a cubic threefold `Y` and
`ℬ = ⟨O[2], O(1)[1], O(2)⟩` on a cubic fourfold `X`. A heart `𝒜` of `Ku` glues with `ℬ` only if
`Hom^{≤0}(𝒜, ℬ) = 0` (condition (1) of [CP, Thm. 3.6]; it is part of the definition of a glued
stability condition in [KRZ, Def. 2.9]). Each statement below exhibits, or rules out, a nonzero
morphism of degree `≤ 0`.

Notation. For the threefold, the object `K^x` of [KRZ] is `K_y = L_O L_{O(1)}(O_y)[−2]` of the
follow-on paper. For the fourfold, the object `K^x` of [KRZ] is `L_O L_{O(1)} L_{O(2)}(O_x)[−3]`,
which is `ι^*O_x[−3]`, the shift by `[−3]` of the object `K^x` of Proposition `prop:Kx-stable`.
Here `K^x` always means the object of [KRZ]. The charge on `Ku(Y)` is the charge `Z⁰` of
[BLMS, Thm. 6.8], which [KRZ] cite; these conditions are Serre-invariant
[FP, Thm. 4.2].

## Main results

**Numerical facts on the regions of [KRZ]** (outright, polynomial inequalities of degree `≤ 2`):
`RegionV`, `RegionVplus` (the regions `V` and `V⁺` of [KRZ, Thm 2.52, before Thm 2.55]),
`nu_O_pos_V`, `nu_OH_pos_V` (`ν_{α,β}(O) > 0` and `ν_{α,β}(O(1)) > 0` on `V`), `imZ_Kx_neg_V`
(`Im Z⁰(K^x) < 0` on `V`), `imZ_Il_neg_Vplus`, `Kx1_quadrant_Vplus`, `Il1_quadrant_Vplus`,
`orient_Kx1_Il1`; on `β = −1/2`, in the classes `v = [I_ℓ]`, `w` of the follow-on paper,
`Il1_phase_order` (`1/2 < φ(K_y[1]) < φ(I_ℓ[1]) < 1`).

**The abstract model** `KuSlicing`: a slicing with compatible central charge on `Ku`, inside an
ambient category with shifts and a Hom-vanishing relation. `Window`, `GlueVanish`,
`not_glueVanish` (a semistable object of the window with a nonzero morphism to an object of `ℬ`
rules out `Hom^{≤0}(𝒜, ℬ) = 0`), `shift_one_of_imZ_neg` (which shift of a sheaf lies in the
heart), `orbit_window` (invariance under `GL₂⁺~`).

**Threefold**: `krz_threefold_not_glued`: at every `(α, β) ∈ V⁺`, the window of `σ(α, β)` with
`K^x[2]` at phase one contains `I_ℓ[1]`, and `Hom(I_ℓ[1], O[1]) ≠ 0`, so it glues with no heart
containing `O[1]`. `window_Ky2_not_glued`: the same for every Serre-invariant condition, in the
normalisation of Remark `rem:G3-choices`.

**Fourfold**: `krz_Kx_phase` (`K^x` has `τ`-phase `−1` for `τ = Φ^*σ_α`, so `K^x[2]` is the
object of the heart of phase one), `krz_Kx3_phase` (in the conditions `τ_{α,w}` of
[KRZ, Thm 2.72], `K^x[3]` has phase `−1 − Im w/π`), `Ox_not_semistable` (the skyscraper sheaves
are not semistable in a glued condition in which `K^x[3]` has phase `≤ 0`, as in every `σ_{α,w}`,
`Im w ≥ 0`, of [KRZ, Thm 2.72]),
`phase_one_window_not_glued` (the window with `K^x[3]` at phase one glues with no heart containing
`O[2]`: Prop. `prop:fourfold-obstruction` of arXiv:2608.12191v4), `krz_literal_window` (the
heart `A^α[3]` rotated by `w` lies in `P_τ(> s₀)`; that the proof of Proposition `prop:G4-glue`
then applies, as it uses only `s ≥ s₀`, is the paper's argument and is not formalised).

**Consistency**: `toyThreefold`, `toyThreefoldA`, `toyFourfold`, `toyGlued` satisfy the
hypotheses of each theorem above (`toy_threefold_inputs`, `toy_window_inputs`,
`toy_fourfold_inputs`, `toy_glued_inputs`), so none of them holds vacuously.

## Implementation notes

The categorical inputs enter as fields of the hypothesis structures `KrzThreefoldInputs`,
`ThreefoldWindowInputs`, `KrzFourfoldInputs` and `GluedSlicing`, named in their docstrings: the
stability of `K^x`, `I_ℓ`, `F_L`, Serre duality `𝖲_Ku = [2]` on `Ku(X)` (for objects of `Ku(X)`
only), the Hom computations, the cohomological range of `Coh⁰_{α,β}`. Which shift of `K^x` lies
in the heart is proved from them. The existence of a glued stability condition (CP Thm. 3.6) is
not modelled.

## References

* [KRZ] Karube–Robotis–Zuliani, arXiv:2601.20739v2: Def. 2.9, Prop. 2.50, 2.51, Thm. 2.52,
  Lemma 2.53, Thm. 2.55, (2.13), Thm. 2.72.
* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839: Thm. 6.8, Prop. 9.10.
* [FP] Feyzbakhsh–Pertusi, arXiv:2109.13549: Thm. 3.2, Cor. 4.3, Thm. 4.2, Lemma 4.6.
* [LPZ] Li–Pertusi–Zhao, arXiv:1802.01134: Thm. 1.1, Thm. 3.8, Prop. 5.7.
* [CP] Collins–Polishchuk, arXiv:0902.0323: Thm. 3.6.
-/

@[expose] public section

namespace K3Atoms.GluingWindows

open G3Inequalities Complex ComplexConjugate Set

/-! ### Numerical facts over the regions of [KRZ] -/

/-- The region `V` of [BLMS, Thm 6.8] as quoted in [KRZ, Thm 2.52]. -/
def RegionV (α β : ℝ) : Prop :=
  0 < α ∧ ((-1 / 2 ≤ β ∧ β < 0 ∧ α < -β) ∨ (-1 < β ∧ β < -1 / 2 ∧ α ≤ 1 + β))

/-- `V⁺ = {(α, β) ∈ V : β ≥ −1/3}` ([KRZ], before Thm 2.55). -/
def RegionVplus (α β : ℝ) : Prop := RegionV α β ∧ -1 / 3 ≤ β

theorem RegionVplus_iff {α β : ℝ} :
    RegionVplus α β ↔ -1 / 3 ≤ β ∧ β < 0 ∧ 0 < α ∧ α < -β := by
  constructor
  · rintro ⟨⟨h0, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩, h4⟩
    · exact ⟨h4, h2, h0, h3⟩
    · exact absurd h4 (by linarith)
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h3, Or.inl ⟨by linarith, h2, h4⟩⟩, h1⟩

theorem RegionV_basic {α β : ℝ} (h : RegionV α β) : 0 < α ∧ -1 < β ∧ β < 0 ∧ α < -β := by
  obtain ⟨h0, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · exact ⟨h0, by linarith, h2, h3⟩
  · exact ⟨h0, h1, by linarith, by linarith⟩

/-- **`ν_{α,β}(O) = (α² − β²)/(2β) > 0` on all of `V`**, since `α < −β` there. So `O` lies in
the tilted heart and `O[1]` does not (the membership step, tilt stability of line bundles, is not
modelled). [KRZ, proof of Lemma 2.53] has the sign `< 0`. -/
theorem nu_O_pos_V {α β : ℝ} (h : RegionV α β) : 0 < nu α β 1 0 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := RegionV_basic h
  rw [G3Inequalities.nu_O α β h2.ne]
  apply div_pos_of_neg_of_neg
  · nlinarith
  · linarith

/-- **`ν_{α,β}(O(1)) > 0` on all of `V`** (`(R, C, D) = (1, 1, 1/2)`). -/
theorem nu_OH_pos_V {α β : ℝ} (h : RegionV α β) : 0 < nu α β 1 1 (1 / 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := RegionV_basic h
  unfold nu ch2b ch1b
  apply div_pos _ (by linarith)
  nlinarith

/-- **`Im Z⁰(K^x) < 0` on all of `V`**, with `ch K^x = (3, −H, −H²/2, ·)` ([KRZ, Prop 2.50]). So
no even shift of `K^x` lies in the heart `𝒜(α, β)`; with `shift_one_of_imZ_neg`, the shift in the
heart is `K^x[1]`. -/
theorem imZ_Kx_neg_V {α β : ℝ} (h : RegionV α β) : (ZFP α β 3 (-1) (-1 / 2)).im < 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := RegionV_basic h
  simp only [ZFP, ch2b]
  nlinarith

/-- **`Im Z⁰(I_ℓ) < 0` on `V⁺`**, `ch I_ℓ = (1, 0, −H²/3, ·)`. -/
theorem imZ_Il_neg_Vplus {α β : ℝ} (h : RegionVplus α β) : (ZFP α β 1 0 (-1 / 3)).im < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := RegionVplus_iff.mp h
  simp only [ZFP, ch2b]
  nlinarith

/-- **`Z⁰(K^x[1])` in the closed-right upper quadrant on `V⁺`**: `Im > 0`, `Re ≥ 0`. -/
theorem Kx1_quadrant_Vplus {α β : ℝ} (h : RegionVplus α β) :
    0 < (ZFP α β (-3) 1 (1 / 2)).im ∧ 0 ≤ (ZFP α β (-3) 1 (1 / 2)).re := by
  obtain ⟨h1, h2, h3, h4⟩ := RegionVplus_iff.mp h
  simp only [ZFP, ch2b, ch1b]
  constructor <;> nlinarith

/-- **`Z⁰(I_ℓ[1])` in the open second quadrant on `V⁺`.** -/
theorem Il1_quadrant_Vplus {α β : ℝ} (h : RegionVplus α β) :
    0 < (ZFP α β (-1) 0 (1 / 3)).im ∧ (ZFP α β (-1) 0 (1 / 3)).re < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := RegionVplus_iff.mp h
  simp only [ZFP, ch2b, ch1b]
  constructor <;> nlinarith

/-- **Orientation**, for all real `α, β`:
`Im(conj Z⁰(K^x[1]) · Z⁰(I_ℓ[1])) = (3/2)(3α² + 3β² + 3β + 2) > 0`. -/
theorem orient_Kx1_Il1 (α β : ℝ) :
    (conj (ZFP α β (-3) 1 (1 / 2)) * ZFP α β (-1) 0 (1 / 3)).im =
      3 / 2 * (3 * α ^ 2 + 3 * β ^ 2 + 3 * β + 2) := by
  simp [ZFP, ch1b, ch2b, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **`1/2 < φ(K_y[1]) < φ(I_ℓ[1]) < 1` on `β = −1/2`**, in the normalisation `eq:g3-Z` of the
follow-on paper: `Z(K_y[1]) = Z(−2v + w) = H³(−1/2 + i𝗁)` and `Z(I_ℓ[1]) = Z(−v) =
H³(−1/2 + i𝗁/3)`, with `Im(conj Z(K_y[1]) · Z(I_ℓ[1])) = (H³)² 𝗁/3 > 0`.

Follow-on paper: rem:G3-choices -/
theorem Il1_phase_order {x : ℝ} (h0 : 0 ≤ x) :
    Real.pi / 2 < (G3Holds.Zc x G3Holds.Ky1).arg ∧
      (G3Holds.Zc x G3Holds.Ky1).arg < (G3Holds.Zc x (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)).arg ∧
      (G3Holds.Zc x (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)).arg < Real.pi := by
  have hc : 0 < G3Holds.cc x := by unfold G3Holds.cc; linarith
  obtain ⟨r1, i1⟩ := G3Holds.Z_lc x (-1) 0
  obtain ⟨r2, i2⟩ := G3Holds.Z_lc x (-2) 1
  rw [← G3Holds.Ky1_eq] at r2 i2
  have e1 : G3Holds.Zc x (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w) = ⟨-1 / 2, G3Holds.cc x⟩ := by
    apply Complex.ext <;> simp only [G3Holds.Zc, r1, i1] <;> push_cast <;> ring
  have e2 : G3Holds.Zc x G3Holds.Ky1 = ⟨-1 / 2, 3 * G3Holds.cc x⟩ := by
    apply Complex.ext <;> simp only [G3Holds.Zc, r2, i2] <;> push_cast <;> ring
  rw [e1, e2]
  refine ⟨G3Holds.pi_div_two_lt_arg_of_re_neg (by norm_num) (by simp; linarith), ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr (by simp; linarith))⟩
  rw [GluedGeometric.arg_lt_arg_iff (Or.inl (by simp; linarith)) (Or.inl (by simp; linarith))]
  simp only [mul_im, conj_re, conj_im]; nlinarith

/-! ### Phases from central charges -/

/-- If `Z = m e^{iπφ}` with `m > 0`, `φ ∈ (−1, 1]` and `Im Z > 0`, then `φ ∈ (0, 1)`, and
`φ ≤ 1/2` iff `Re Z ≥ 0`. -/
theorem phase_of_charge {m φ : ℝ} {z : ℂ} (hm : 0 < m) (hz : z = m * exp (↑(Real.pi * φ) * I))
    (h1 : -1 < φ) (h2 : φ ≤ 1) (him : 0 < z.im) :
    0 < φ ∧ φ < 1 ∧ (0 ≤ z.re → φ ≤ 1 / 2) ∧ (z.re < 0 → 1 / 2 < φ) := by
  have hπ := Real.pi_pos
  have harg : z.arg = Real.pi * φ := by
    rw [hz]; exact G4Holds.arg_phase hm (by nlinarith) (by nlinarith)
  have hpos : 0 < z.arg := GluedGeometric.UHP.arg_pos (Or.inl him)
  have hlt : z.arg < Real.pi := by
    rcases (Complex.arg_le_pi z).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_pi_iff.mp h).2 him.ne'
  rw [harg] at hpos hlt
  refine ⟨by nlinarith, by nlinarith, fun hre ↦ ?_, fun hre ↦ ?_⟩
  · have := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)
    rw [harg] at this; nlinarith
  · have := G3Holds.pi_div_two_lt_arg_of_re_neg hre him
    rw [harg] at this; nlinarith

/-- An odd integer in `(−2, 1)` is `−1`. -/
theorem odd_eq_neg_one {φ : ℝ} (hodd : ∃ n : ℤ, φ = 2 * n + 1) (h1 : -2 < φ) (h2 : φ < 1) :
    φ = -1 := by
  obtain ⟨n, rfl⟩ := hodd
  have : (-2 : ℝ) < 2 * n + 1 := h1
  have : (2 * n + 1 : ℝ) < 1 := h2
  have hn1 : -2 < n := by
    by_contra h; push Not at h
    have : (n : ℝ) ≤ -2 := by exact_mod_cast h
    linarith
  have hn2 : n < 0 := by
    by_contra h; push Not at h
    have : (0 : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have : n = -1 := by omega
  subst this; norm_num

/-- Phase parity: `m e^{iπφ} = −6` with `m > 0` forces `φ` odd (from `G4Holds.phase_even`). -/
theorem phase_odd {r φ : ℝ} (hr : 0 < r) (h : (r : ℂ) * exp (↑(Real.pi * φ) * I) = -6) :
    ∃ n : ℤ, φ = 2 * n + 1 := by
  have h' : (r : ℂ) * exp (↑(Real.pi * (φ - 1)) * I) = 6 := by
    have : (↑(Real.pi * (φ - 1)) * I : ℂ) = ↑(Real.pi * φ) * I + (-(Real.pi : ℂ) * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, ← mul_assoc, h]
    rw [show (-(Real.pi : ℂ) * I) = (-Real.pi : ℝ) * I by push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  obtain ⟨n, hn⟩ := G4Holds.phase_even hr h'
  exact ⟨n, by linarith⟩

/-- **Invariance under `GL₂⁺~`.** An increasing `f` with `f(φ + 1) = f(φ) + 1` preserves
"`φ' ∈ (φ − 1, φ]`" ([FP, Thm 3.2, Cor 4.3]: the Serre-invariant conditions form one orbit, and
`φ_τ = f⁻¹ ∘ φ_σ` on the common semistable objects). -/
theorem orbit_window {f : ℝ → ℝ} (hf : StrictMono f) (h1 : ∀ x, f (x + 1) = f x + 1)
    {φ φ' : ℝ} : (f φ - 1 < f φ' ∧ f φ' ≤ f φ) ↔ (φ - 1 < φ' ∧ φ' ≤ φ) := by
  have h1' : ∀ x, f (x - 1) = f x - 1 := fun x ↦ by have := h1 (x - 1); simp at this; linarith
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, hf.le_iff_le.mp hb⟩
    rw [← h1'] at ha; exact hf.lt_iff_lt.mp ha
  · rintro ⟨ha, hb⟩
    refine ⟨?_, hf.monotone hb⟩
    rw [← h1']; exact hf ha

/-! ### The abstract model -/

universe u

/-- A slicing with compatible central charge on `𝒯 = Ku`, inside an ambient category with shifts
and a Hom-vanishing relation (`HomZero A B`: `Hom(A, B) = 0`). Only the axioms used below; the
relation is ambient because the objects of `ℬ` are not in `Ku`. -/
structure KuSlicing where
  Obj : Type u
  zero : Obj
  shift : ℤ → Obj → Obj
  HomZero : Obj → Obj → Prop
  P : ℝ → Obj → Prop
  Z : Obj → ℂ
  shift_zero : ∀ E, shift 0 E = E
  shift_add : ∀ (m k : ℤ) E, shift m (shift k E) = shift (m + k) E
  shift_zero_obj : ∀ k : ℤ, shift k zero = zero
  shift_hom : ∀ (k : ℤ) A B, HomZero (shift k A) (shift k B) ↔ HomZero A B
  /-- `Hom(E, E) ∋ id ≠ 0` for `E ≠ 0`. -/
  id_ne : ∀ E, E ≠ zero → ¬ HomZero E E
  /-- `𝒫(φ + k) = 𝒫(φ)[k]`. -/
  P_shift : ∀ (φ : ℝ) (k : ℤ) E, P φ E ↔ P (φ + k) (shift k E)
  /-- `Hom(𝒫(φ₁), 𝒫(φ₂)) = 0` for `φ₁ > φ₂`. -/
  hom_vanish : ∀ (φ₁ φ₂ : ℝ) A B, φ₂ < φ₁ → P φ₁ A → P φ₂ B → HomZero A B
  /-- `Z(E) ∈ ℝ_{>0} e^{iπφ}` for `0 ≠ E ∈ 𝒫(φ)`. -/
  Z_mem : ∀ (φ : ℝ) E, P φ E → E ≠ zero → ∃ m : ℝ, 0 < m ∧ Z E = m * exp (↑(Real.pi * φ) * I)
  /-- `Z(E[k]) = (−1)^k Z(E)`. -/
  Z_shift : ∀ (k : ℤ) E, Z (shift k E) = (-1 : ℂ) ^ k * Z E

namespace KuSlicing

variable (S : KuSlicing.{u})

theorem shift_ne_zero {E : S.Obj} (h : E ≠ S.zero) (k : ℤ) : S.shift k E ≠ S.zero := by
  intro h0
  have := congrArg (S.shift (-k)) h0
  rw [S.shift_add, neg_add_cancel, S.shift_zero, S.shift_zero_obj] at this
  exact h this

theorem phase_unique {φ φ' : ℝ} {E : S.Obj} (h : S.P φ E) (h' : S.P φ' E) (h0 : E ≠ S.zero) :
    φ = φ' := by
  rcases lt_trichotomy φ φ' with hl | he | hg
  · exact absurd (S.hom_vanish φ' φ E E hl h' h) (S.id_ne E h0)
  · exact he
  · exact absurd (S.hom_vanish φ φ' E E hg h h') (S.id_ne E h0)

/-- `𝒫(φ)[k] ⊂ 𝒫(φ + k)`, in the direction used below. -/
theorem P_shift' {φ : ℝ} {E : S.Obj} (h : S.P φ E) (k : ℤ) : S.P (φ + k) (S.shift k E) :=
  (S.P_shift φ k E).mp h

/-- The predicate `A` contains the semistable objects of the window `𝒫(s, s + 1]`. -/
def Window (s : ℝ) (A : S.Obj → Prop) : Prop :=
  ∀ φ E, S.P φ E → s < φ → φ ≤ s + 1 → A E

/-- Condition (1) of [CP, Thm 3.6], part of [KRZ, Def. 2.9]: `Hom^{≤0}(𝒜, ℬ) = 0`. -/
def GlueVanish (A B : S.Obj → Prop) : Prop :=
  ∀ X Y (k : ℤ), A X → B Y → k ≤ 0 → S.HomZero X (S.shift k Y)

/-- **The obstruction.** A semistable object of the window with a nonzero morphism to an object
of `ℬ` rules out `Hom^{≤0}(𝒜, ℬ) = 0`. -/
theorem not_glueVanish {s φ : ℝ} {A B : S.Obj → Prop} (hA : S.Window s A) {E Y : S.Obj}
    (hE : S.P φ E) (h1 : s < φ) (h2 : φ ≤ s + 1) (hY : B Y) (hH : ¬ S.HomZero E Y) :
    ¬ S.GlueVanish A B := by
  intro hG
  have := hG E Y 0 (hA φ E hE h1 h2) hY le_rfl
  rw [S.shift_zero] at this
  exact hH this

/-- **Which shift lies in the heart.** If `E ≠ 0`, `E[k] ∈ 𝒫(0, 1]` for some `k ∈ {0, 1, 2}`
(the objects of `Coh⁰_{α,β}` have cohomology in degrees `−2, −1, 0`, and `E` is a sheaf), and
`Im Z(E) < 0`, then `k = 1`, and `E[1]` has phase `φ ∈ (0, 1)`. -/
theorem shift_one_of_imZ_neg {E : S.Obj} (h0 : E ≠ S.zero)
    (hk : ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ ∃ φ, 0 < φ ∧ φ ≤ 1 ∧ S.P φ (S.shift k E))
    (him : (S.Z E).im < 0) :
    ∃ φ, 0 < φ ∧ φ < 1 ∧ S.P φ (S.shift 1 E) := by
  obtain ⟨k, hk0, hk2, φ, hφ0, hφ1, hP⟩ := hk
  obtain ⟨m, hm, hZ⟩ := S.Z_mem φ _ hP (S.shift_ne_zero h0 k)
  have hπ := Real.pi_pos
  have hsin : 0 ≤ Real.sin (Real.pi * φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have himk : 0 ≤ (S.Z (S.shift k E)).im := by
    rw [hZ, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, I_re, I_im]
    simp; exact mul_nonneg hm.le hsin
  rw [S.Z_shift] at himk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simp at himk; linarith
  · refine ⟨φ, hφ0, lt_of_le_of_ne hφ1 ?_, hP⟩
    rintro rfl
    have : (S.Z (S.shift 1 E)).im = 0 := by
      rw [hZ]; simp [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.sin_pi]
    rw [S.Z_shift] at this; simp at this; linarith
  · simp at himk; linarith

end KuSlicing

/-! ### The threefold: [KRZ, Thm 2.55] -/

/-- The cited inputs at a point `(α, β)` for the condition `σ(α, β) = (Z⁰, 𝒜(α, β))` on `Ku(Y)`
([BLMS, Thm. 6.8], [FP, Thm. 4.2]; [KRZ, Thm 2.52] with the charge of [BLMS, FP]), and a heart
`ℬ` on `𝒩_Y` containing `O[1]`. -/
structure KrzThreefoldInputs (S : KuSlicing.{u}) (α β : ℝ) (Kx Il O : S.Obj)
    (B : S.Obj → Prop) : Prop where
  Kx_ne : Kx ≠ S.zero
  /-- `K^x` is `σ(α, β)`-stable ([BBFHMRS], as cited in [KRZ]), so one shift lies in
  `𝒜(α, β) ⊂ Coh⁰_{α,β}(Y)`, whose objects have cohomology in degrees `−2, −1, 0`. -/
  Kx_heart : ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ ∃ φ, 0 < φ ∧ φ ≤ 1 ∧ S.P φ (S.shift k Kx)
  /-- `Z⁰(K^x)` from `ch K^x = (3, −H, −H²/2, ·)` ([KRZ, Prop 2.50]). -/
  Kx_Z : S.Z Kx = ZFP α β 3 (-1) (-1 / 2)
  Il_ne : Il ≠ S.zero
  /-- `I_ℓ ∈ Ku(Y)` ([KRZ, Prop 2.51]) is stable for every Serre-invariant condition
  ([FP, Lemma 4.6]); same cohomological range. -/
  Il_heart : ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2 ∧ ∃ φ, 0 < φ ∧ φ ≤ 1 ∧ S.P φ (S.shift k Il)
  /-- `Z⁰(I_ℓ)` from `ch I_ℓ = (1, 0, −H²/3, ·)`. -/
  Il_Z : S.Z Il = ZFP α β 1 0 (-1 / 3)
  /-- `O[1] ∈ ℬ` (for `ℬ = ⟨O(1), O[1]⟩` by definition). -/
  O1_mem : B (S.shift 1 O)
  /-- `Hom(I_ℓ, O) ≅ ℂ`, spanned by the inclusion. -/
  hom_Il_O : ¬ S.HomZero Il O

/-- **[KRZ, Thm 2.55], the window with `K^x[2]` at phase one, does not glue, on all of `V⁺`.**
For `(α, β) ∈ V⁺`, the rotation `z · σ(α, β)` with `K^x[2]` of phase one has slicing
`P_z(φ) = P(φ + I)` for a real `I`, so its heart is `P(I, I + 1]`. It contains `I_ℓ[1]`, and
`Hom(I_ℓ[1], O[1]) ≠ 0`, so condition (1) of [CP, Thm 3.6] (part of [KRZ, Def. 2.9]) does not
hold for any heart `ℬ ∋ O[1]`. Proved in the abstract model from `KrzThreefoldInputs`.

Follow-on paper: rem:G3-choices -/
theorem krz_threefold_not_glued {S : KuSlicing.{u}} {α β : ℝ} (hV : RegionVplus α β)
    {Kx Il O : S.Obj} {A B : S.Obj → Prop} (H : KrzThreefoldInputs S α β Kx Il O B) {I : ℝ}
    (hnorm : S.P (1 + I) (S.shift 2 Kx)) (hA : S.Window I A) : ¬ S.GlueVanish A B := by
  obtain ⟨ψ, hψ0, hψ1, hPK⟩ :=
    S.shift_one_of_imZ_neg H.Kx_ne H.Kx_heart (by rw [H.Kx_Z]; exact imZ_Kx_neg_V hV.1)
  obtain ⟨m, hm, hZK⟩ := S.Z_mem ψ _ hPK (S.shift_ne_zero H.Kx_ne 1)
  have hK1 := Kx1_quadrant_Vplus hV
  have hZK1 : S.Z (S.shift 1 Kx) = ZFP α β (-3) 1 (1 / 2) := by
    rw [S.Z_shift, H.Kx_Z]; apply Complex.ext <;> simp [ZFP, ch1b, ch2b] <;> ring
  have hψ := phase_of_charge hm hZK (by linarith) hψ1.le (by rw [hZK1]; exact hK1.1)
  have hψh : ψ ≤ 1 / 2 := hψ.2.2.1 (by rw [hZK1]; exact hK1.2)
  have hPK2 : S.P (ψ + 1) (S.shift 2 Kx) := by
    have := S.P_shift' hPK 1
    rw [S.shift_add] at this; exact_mod_cast this
  have hI : 1 + I = ψ + 1 := S.phase_unique hnorm hPK2 (S.shift_ne_zero H.Kx_ne 2)
  obtain ⟨φl, hl0, hl1, hPl⟩ :=
    S.shift_one_of_imZ_neg H.Il_ne H.Il_heart (by rw [H.Il_Z]; exact imZ_Il_neg_Vplus hV)
  obtain ⟨m', hm', hZl⟩ := S.Z_mem φl _ hPl (S.shift_ne_zero H.Il_ne 1)
  have hl := Il1_quadrant_Vplus hV
  have hZl1 : S.Z (S.shift 1 Il) = ZFP α β (-1) 0 (1 / 3) := by
    rw [S.Z_shift, H.Il_Z]
    apply Complex.ext
    · simp [ZFP, ch1b, ch2b]
    · simp [ZFP, ch1b, ch2b]; ring
  have hφl := phase_of_charge hm' hZl (by linarith) hl1.le (by rw [hZl1]; exact hl.1)
  have hφlh : 1 / 2 < φl := hφl.2.2.2 (by rw [hZl1]; exact hl.2)
  refine S.not_glueVanish hA hPl (by linarith) (by linarith) H.O1_mem ?_
  rw [S.shift_hom]; exact H.hom_Il_O

/-- The inputs for a Serre-invariant condition `τ` on `Ku(Y)`, in the normalisation of
Proposition `prop:g3-semistable` (`σ = σ(α, −1/2)`, `x = α²`, charge `eq:g3-Z`): `K_y[1]` and
`I_ℓ[1]` lie in `𝒜(α, −1/2)` with `Z(K_y[1]) = Z(−2v + w)` and `Z(I_ℓ[1]) = Z(−v)`, and
`τ = σ · g̃` with `φ_τ = g ∘ φ_σ` on the common semistable objects ([FP, Thm 3.2, Cor 4.3]). -/
structure ThreefoldWindowInputs (S : KuSlicing.{u}) (x : ℝ) (g : ℝ → ℝ) (Ky Il O : S.Obj)
    (B : S.Obj → Prop) : Prop where
  Ky_ne : Ky ≠ S.zero
  /-- `K_y[1]` is `σ`-semistable of phase `arg Z(−2v + w)/π` (Proposition
  `prop:g3-semistable`), hence `τ`-semistable of phase `g` of it. -/
  Ky_P : S.P (g ((G3Holds.Zc x G3Holds.Ky1).arg / Real.pi)) (S.shift 1 Ky)
  /-- `I_ℓ` is stable for every Serre-invariant condition ([FP, Lemma 4.6]); `I_ℓ[1] ∈ 𝒜` as
  for `K_y[1]` (a sheaf with `Im Z(I_ℓ) < 0`), of `σ`-phase `arg Z(−v)/π`. Taken as a premise:
  the step "as for `K_y[1]`" is the argument of `shift_one_of_imZ_neg`, applied to `σ(α, β)` in
  `krz_threefold_not_glued`; `σ` itself is not modelled here. -/
  Il_P : S.P (g ((G3Holds.Zc x (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)).arg / Real.pi)) (S.shift 1 Il)
  /-- The orbit: `g` increasing with `g(φ + 1) = g(φ) + 1`. -/
  g_mono : StrictMono g
  g_add : ∀ t, g (t + 1) = g t + 1
  /-- `O[1] ∈ ℬ`. -/
  O1_mem : B (S.shift 1 O)
  /-- `Hom(I_ℓ, O) ≅ ℂ`. -/
  hom_Il_O : ¬ S.HomZero Il O

/-- **The window with `K_y[2]` at phase one does not glue, for every Serre-invariant `τ`.** Its
heart is `P_τ(s, s + 1]` with `s = φ_τ(K_y[1])`; it contains `I_ℓ[1]`, since
`φ_τ(K_y[1]) < φ_τ(I_ℓ[1]) < φ_τ(K_y[1]) + 1` (`Il1_phase_order` and the orbit), and
`Hom(I_ℓ[1], O[1]) ≠ 0`. Proved in the abstract model from `ThreefoldWindowInputs`.

Follow-on paper: rem:G3-choices -/
theorem window_Ky2_not_glued {S : KuSlicing.{u}} {x : ℝ} (hx : 0 ≤ x) {g : ℝ → ℝ}
    {Ky Il O : S.Obj} {A B : S.Obj → Prop} (H : ThreefoldWindowInputs S x g Ky Il O B) {s : ℝ}
    (hnorm : S.P (s + 1) (S.shift 2 Ky)) (hA : S.Window s A) : ¬ S.GlueVanish A B := by
  obtain ⟨h1, h2, h3⟩ := Il1_phase_order hx
  have hπ := Real.pi_pos
  set ψ := (G3Holds.Zc x G3Holds.Ky1).arg / Real.pi
  set φl := (G3Holds.Zc x (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)).arg / Real.pi
  have hψ : 1 / 2 < ψ := by rw [lt_div_iff₀ hπ]; linarith
  have hψφ : ψ < φl := div_lt_div_of_pos_right h2 hπ
  have hφ1 : φl < 1 := by rw [div_lt_one hπ]; exact h3
  have hPK2 : S.P (g ψ + 1) (S.shift 2 Ky) := by
    have := S.P_shift' H.Ky_P 1
    rw [S.shift_add] at this; exact_mod_cast this
  have hs : s + 1 = g ψ + 1 := S.phase_unique hnorm hPK2 (S.shift_ne_zero H.Ky_ne 2)
  have hlo : g ψ < g φl := H.g_mono hψφ
  have hhi : g φl ≤ g ψ + 1 := by
    rw [← H.g_add]; exact H.g_mono.monotone (by linarith)
  refine S.not_glueVanish hA H.Il_P (by linarith) (by linarith) H.O1_mem ?_
  rw [S.shift_hom]; exact H.hom_Il_O

/-! ### The fourfold: [KRZ, Thm 2.72] -/

/-- Inputs for the phase of `K^x` (the object of [KRZ], `K^x = ι^*O_x[−3]`) for
`τ = (Z^α, 𝒜^α) = Φ^*σ_α` ([KRZ, (2.13)]; Proposition `prop:Kx-stable`), with `𝖲_Ku = [2]`. -/
structure KrzFourfoldInputs (S : KuSlicing.{u}) (InKu : S.Obj → Prop) (Kx FL : S.Obj) :
    Prop where
  /-- Serre duality on `Ku(X)`, `𝖲 = [2]` [Kuz04], for objects of `Ku(X)` only. -/
  serre : ∀ X Y, InKu X → InKu Y → (S.HomZero X Y ↔ S.HomZero Y (S.shift 2 X))
  Kx_ku : InKu Kx
  FL1_ku : InKu (S.shift 1 FL)
  Kx_ne : Kx ≠ S.zero
  /-- `K^x` is `τ`-semistable ([LPZ, Thm 3.8, Prop 5.7]; Proposition `prop:Kx-stable`). -/
  Kx_ss : ∃ φ, S.P φ Kx
  /-- `Z^α(K^x) = −6` ([KRZ], proof of Thm 2.72; `G4Classes.Z_values`). -/
  Kx_Z : S.Z Kx = -6
  FL_ne : FL ≠ S.zero
  /-- `F_L[1] ∈ 𝒜^α` is semistable: `Φ(F_L) ≅ P_L[−1]` and `P_L ∈ 𝒜_α` is stable [LPZ, Thm 1.1]
  (Prop. `prop:fourfold-obstruction` of arXiv:2608.12191v4, proof). Only `φ(F_L[1]) ∈ (0, 1)`
  is used. -/
  FL_heart : ∃ θ, 0 < θ ∧ θ < 1 ∧ S.P θ (S.shift 1 FL)
  /-- `Hom(K^x, F_L[1]) ≠ 0`: it is `Ext⁴(O_x, F_L) ≅ ℂ³` for `x ∉ L` (adjunction;
  `G4Classes.chi_Kx_FL`). -/
  hom_Kx_FL : ¬ S.HomZero Kx (S.shift 1 FL)

/-- **`K^x` has `τ`-phase `−1`**, so `K^x[2] ∈ 𝒜^α` is the object of the heart of phase one, and
`K^x ∉ 𝒜^α`; equivalently `ι^*O_x = K^x[3]` has phase `2` (Proposition `prop:Kx-stable`). The
argument does not use the identifications of [LPZ, §3]: `Hom(K^x, F_L[1]) ≠ 0` and Serre duality
put the phase in `[θ − 2, θ]`, and `Z = −6` makes it odd. Proved in the abstract model from
`KrzFourfoldInputs`.

Follow-on paper: prop:Kx-stable -/
theorem krz_Kx_phase {S : KuSlicing.{u}} {InKu : S.Obj → Prop} {Kx FL : S.Obj}
    (H : KrzFourfoldInputs S InKu Kx FL) : S.P (-1) Kx := by
  obtain ⟨φ, hP⟩ := H.Kx_ss
  obtain ⟨θ, hθ0, hθ1, hF⟩ := H.FL_heart
  have hup : φ ≤ θ := by
    by_contra h; push Not at h
    exact H.hom_Kx_FL (S.hom_vanish φ θ _ _ h hP hF)
  have hS : ¬ S.HomZero (S.shift 1 FL) (S.shift 2 Kx) :=
    fun h ↦ H.hom_Kx_FL ((H.serre _ _ H.Kx_ku H.FL1_ku).mpr h)
  have hP2 : S.P (φ + 2) (S.shift 2 Kx) := by exact_mod_cast S.P_shift' hP 2
  have hlo : θ ≤ φ + 2 := by
    by_contra h; push Not at h
    exact hS (S.hom_vanish θ (φ + 2) _ _ h hF hP2)
  obtain ⟨m, hm, hZ⟩ := S.Z_mem φ Kx hP H.Kx_ne
  have hodd := phase_odd hm (by rw [← hZ, H.Kx_Z])
  have : φ = -1 := odd_eq_neg_one hodd (by linarith) (by linarith)
  rwa [this] at hP

/-- **The phase of `K^x[3]` in the conditions `τ_{α,w}` of [KRZ, Thm 2.72].** There
`τ_α = (−Z^α/6, 𝒜^α[3])` has slicing `P_τ(φ + 3)`, and the action of `w` gives
`P_{α,w}(φ) = P_τ(φ + 3 + t)`, `t = Im w/π`. In it `K^x[3]` has phase `−1 − t`, and not
`1 − t` (the phase in [KRZ, Thm 2.72(1)]). Proved in the abstract model from `KrzFourfoldInputs`.

Follow-on paper: prop:Kx-stable -/
theorem krz_Kx3_phase {S : KuSlicing.{u}} {InKu : S.Obj → Prop} {Kx FL : S.Obj}
    (H : KrzFourfoldInputs S InKu Kx FL) (t : ℝ) :
    S.P ((-1 - t) + 3 + t) (S.shift 3 Kx) ∧ ¬ S.P ((1 - t) + 3 + t) (S.shift 3 Kx) := by
  have h3 : S.P 2 (S.shift 3 Kx) := by
    have := S.P_shift' (krz_Kx_phase H) 3; norm_num at this; exact this
  refine ⟨by ring_nf; exact h3, fun h ↦ ?_⟩
  have := S.phase_unique h h3 (S.shift_ne_zero H.Kx_ne 3)
  linarith

/-- A glued slicing, with the vanishing `Hom(𝒫(0, 1], 𝒫(φ)) = 0` for `φ ≤ 0` of the heart
`𝒫(0, 1]` [Bri07]. -/
structure GluedSlicing extends KuSlicing.{u} where
  InHeart : Obj → Prop
  heart_vanish : ∀ (φ : ℝ) A B, InHeart A → φ ≤ 0 → P φ B → HomZero A B

/-- **The skyscraper sheaves are not semistable when `K^x[3]` has phase `ψ ≤ 0`.** If
`N_x ∈ 𝒫(0, 1]` (`N_x ∈ ℬ`, contained in the glued heart), `K^x[3] ∈ 𝒫(ψ)` with `ψ ≤ 0`, and both
maps of the triangle `N_x → O_x → K^x[3]` are nonzero (`Hom(N_x, O_x) = Hom(N_x, N_x)` and
`Hom(O_x, K^x[3]) = Hom(K^x[3], K^x[3])` by adjunction), then `O_x` is not semistable.

This covers every glued condition `σ_{α,w}`, `Im w ≥ 0`, of [KRZ, Thm 2.72]. In `τ_{α,w}`,
`K^x[3]` has phase `ψ = −1 − Im w/π ≤ −1` (`krz_Kx3_phase`). A `τ_{α,w}`-semistable object keeps
its phase in the glued condition: a subobject, in the glued heart, of an object of the Kuznetsov
heart lies in that heart, because `Hom(𝒩, Ku) = 0`, and the glued charge restricts to the charge
on `Ku`. Proved in the abstract model `GluedSlicing`, the inputs taken as hypotheses.

Follow-on paper: fn:krz, thm:G4 -/
theorem Ox_not_semistable (G : GluedSlicing.{u}) {Nx Ox K3 : G.Obj} {ψ : ℝ} (hψ : ψ ≤ 0)
    (hN : G.InHeart Nx) (hK : G.P ψ K3) (h1 : ¬ G.HomZero Nx Ox) (h2 : ¬ G.HomZero Ox K3)
    (φ : ℝ) : ¬ G.P φ Ox := by
  intro hO
  rcases le_or_gt φ 0 with h | h
  · exact h1 (G.heart_vanish φ Nx Ox hN h hO)
  · exact h2 (G.hom_vanish φ ψ Ox K3 (by linarith) hO hK)

/-- **The window with `K^x[3]` at phase one does not glue.** As `K^x[3]` has `τ`-phase `2`
(`krz_Kx_phase`), this window is `𝒫_τ(1, 2]`; it contains `F_L[2]` (phase `θ + 1 ∈ (1, 2)`), and
`Hom(F_L[2], O[2]) = Hom(F_L, O) ≅ ℂ⁴`, so no heart containing `O[2]` glues with it
(Prop. `prop:fourfold-obstruction` of arXiv:2608.12191v4, and the opening of
Section `subsec:G4`). Proved in the abstract model from `KrzFourfoldInputs`, the Hom taken as a
hypothesis.

Follow-on paper: subsec:G4 -/
theorem phase_one_window_not_glued {S : KuSlicing.{u}} {InKu : S.Obj → Prop} {Kx FL O : S.Obj}
    (H : KrzFourfoldInputs S InKu Kx FL) {A B : S.Obj → Prop} {s : ℝ}
    (hnorm : S.P (s + 1) (S.shift 3 Kx)) (hA : S.Window s A)
    (hO : B (S.shift 2 O)) (hFO : ¬ S.HomZero FL O) : ¬ S.GlueVanish A B := by
  have h3 : S.P 2 (S.shift 3 Kx) := by
    have := S.P_shift' (krz_Kx_phase H) 3; norm_num at this; exact this
  have hs : s + 1 = 2 := S.phase_unique hnorm h3 (S.shift_ne_zero H.Kx_ne 3)
  obtain ⟨θ, hθ0, hθ1, hF⟩ := H.FL_heart
  have hF2 : S.P (θ + 1) (S.shift 2 FL) := by
    have := S.P_shift' hF 1; rw [S.shift_add] at this; exact_mod_cast this
  refine S.not_glueVanish hA hF2 (by linarith) (by linarith) hO ?_
  rw [S.shift_hom]; exact hFO

/-- **The heart of [KRZ, Thm 2.72] lies above `s₀`.** It is `𝒫_τ(3 + t, 4 + t]`, `t = Im w/π ≥ 0`
([KRZ, (2.13), Thm 2.72]: heart `𝒜^α[3] = 𝒫_τ(3, 4]`, rotated by `t`), and `s₀ < 2`
(`G4Holds.s0_bounds`, from Proposition `prop:G4-bounds`). Only `𝒫_τ(3 + t, 4 + t] ⊂ 𝒫_τ(> s₀)`
is checked. That the proof of Proposition `prop:G4-glue` needs only `s ≥ s₀` is the paper's
argument and is not formalised. Conditional on the bounds `G4Holds.G4Bounds`, taken as
hypotheses.

Follow-on paper: prop:G4-glue -/
theorem krz_literal_window {p₀ p₁ p₂ q₁ q₂' q₂ : ℝ} (H : G4Holds.G4Bounds p₀ p₁ p₂ q₁ q₂' q₂)
    {t φ : ℝ} (ht : 0 ≤ t) (h : 3 + t < φ) : G4Holds.s0 p₀ p₁ < φ := by
  have := (G4Holds.s0_bounds H).2.1
  linarith

/-! ### Consistency: toy models -/

/-- `(−1)^n z = ‖z‖ e^{iπ(arg z/π + n)}`. -/
theorem polar_shift (z : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n * z = (‖z‖ : ℂ) * exp (↑(Real.pi * (z.arg / Real.pi + n)) * I) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : (↑(Real.pi * (z.arg / Real.pi + n)) * I : ℂ) = z.arg * I + n * (Real.pi * I) := by
    push_cast; field_simp
  rw [e, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  ring

/-- The objects of a toy model: `0` (`none`) and the shifts `(i, n)` of finitely many objects. -/
abbrev ToyObj (ι : Type) := Option (ι × ℤ)

/-- Shift of a toy object. -/
def toyShift {ι : Type} (k : ℤ) : ToyObj ι → ToyObj ι
  | none => none
  | some (i, n) => some (i, n + k)

/-- `Hom((i, n), (j, m)) ≠ 0` exactly when `hom i j (m − n)`. -/
def toyHomZero {ι : Type} (hom : ι → ι → ℤ → Prop) : ToyObj ι → ToyObj ι → Prop
  | some (i, n), some (j, m) => ¬ hom i j (m - n)
  | _, _ => True

/-- `(i, n)` is semistable of phase `p + n` when `ph i = some p`; `0` lies in every `𝒫(φ)`. -/
def toyP {ι : Type} (ph : ι → Option ℝ) (φ : ℝ) : ToyObj ι → Prop
  | none => True
  | some (i, n) => ∃ p, ph i = some p ∧ φ = p + n

/-- `Z(i, n) = (−1)^n z_i`. -/
noncomputable def toyZ {ι : Type} (z : ι → ℂ) : ToyObj ι → ℂ
  | none => 0
  | some (i, n) => (-1 : ℂ) ^ n * z i

/-- A toy slicing from phases `ph`, charges `z` and a degree-wise Hom pattern `hom`. -/
noncomputable def toySlicing {ι : Type} (ph : ι → Option ℝ) (z : ι → ℂ)
    (hom : ι → ι → ℤ → Prop) (hid : ∀ i, hom i i 0)
    (hvan : ∀ i j d p q, hom i j d → ph i = some p → ph j = some q → p ≤ q + d)
    (hz : ∀ i p, ph i = some p → ∃ m : ℝ, 0 < m ∧ z i = m * exp (↑(Real.pi * p) * I)) :
    KuSlicing.{0} where
  Obj := ToyObj ι
  zero := none
  shift := toyShift
  HomZero := toyHomZero hom
  P := toyP ph
  Z := toyZ z
  shift_zero E := by rcases E with _ | ⟨i, n⟩ <;> simp [toyShift]
  shift_add m k E := by rcases E with _ | ⟨i, n⟩ <;> simp [toyShift]; ring
  shift_zero_obj _ := rfl
  shift_hom k A B := by
    rcases A with _ | ⟨i, n⟩ <;> rcases B with _ | ⟨j, m⟩ <;> simp [toyShift, toyHomZero]
  id_ne E hE := by
    rcases E with _ | ⟨i, n⟩
    · exact absurd rfl hE
    · simp [toyHomZero, hid]
  P_shift φ k E := by
    rcases E with _ | ⟨i, n⟩
    · simp [toyP, toyShift]
    · simp only [toyP, toyShift]; push_cast
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by ring⟩
      · rintro ⟨p, hp, h⟩; exact ⟨p, hp, by linarith⟩
  hom_vanish φ₁ φ₂ A B h hA hB := by
    rcases A with _ | ⟨i, n⟩ <;> rcases B with _ | ⟨j, m⟩ <;> simp only [toyHomZero]
    obtain ⟨p, hp, rfl⟩ := hA
    obtain ⟨q, hq, rfl⟩ := hB
    intro hh
    have := hvan i j (m - n) p q hh hp hq
    push_cast at this
    linarith
  Z_mem φ E hP hE := by
    rcases E with _ | ⟨i, n⟩
    · exact absurd rfl hE
    · obtain ⟨p, hp, rfl⟩ := hP
      obtain ⟨m, hm, hzm⟩ := hz i p hp
      refine ⟨m, hm, ?_⟩
      simp only [toyZ, hzm]
      have e : (↑(Real.pi * (p + n)) * I : ℂ) = ↑(Real.pi * p) * I + n * (Real.pi * I) := by
        push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      ring
  Z_shift k E := by
    rcases E with _ | ⟨i, n⟩
    · simp [toyZ, toyShift]
    · simp only [toyZ, toyShift]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring

/-! #### The threefold at `(α, β) = (1/10, −1/5) ∈ V⁺` -/

/-- The objects `K^x`, `I_ℓ`, `O` of the threefold toy. -/
inductive T3 | K | L | O
  deriving DecidableEq

/-- Nonzero morphisms of the threefold toy: identities and `I_ℓ → O` in degree `0`. -/
def homT3 : T3 → T3 → ℤ → Prop
  | T3.K, T3.K, d => d = 0
  | T3.L, T3.L, d => d = 0
  | T3.O, T3.O, d => d = 0
  | T3.L, T3.O, d => d = 0
  | _, _, _ => False

/-- The charges `Z⁰(K^x)`, `Z⁰(I_ℓ)` at `(1/10, −1/5)`; `O ∉ Ku` gets `0`. -/
noncomputable def zT3 : T3 → ℂ
  | T3.K => ZFP (1 / 10) (-1 / 5) 3 (-1) (-1 / 2)
  | T3.L => ZFP (1 / 10) (-1 / 5) 1 0 (-1 / 3)
  | T3.O => 0

/-- The phases `arg Z/π ∈ (−1, 0)`; `O` has none. -/
noncomputable def phT3 : T3 → Option ℝ
  | T3.K => some ((zT3 T3.K).arg / Real.pi)
  | T3.L => some ((zT3 T3.L).arg / Real.pi)
  | T3.O => none

theorem regionVplus_toy : RegionVplus (1 / 10) (-1 / 5) := by
  rw [RegionVplus_iff]; norm_num

theorem zT3_im_neg (i : T3) (h : i ≠ T3.O) : (zT3 i).im < 0 := by
  cases i
  · exact imZ_Kx_neg_V regionVplus_toy.1
  · exact imZ_Il_neg_Vplus regionVplus_toy
  · exact absurd rfl h

/-- The phase of a charge in the lower half-plane lies in `(−1, 0)`. -/
theorem arg_div_pi_mem {z : ℂ} (h : z.im < 0) : -1 < z.arg / Real.pi ∧ z.arg / Real.pi < 0 := by
  have hπ := Real.pi_pos
  have h1 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have h2 : z.arg < 0 := Complex.arg_neg_iff.mpr h
  constructor
  · rw [lt_div_iff₀ hπ]; linarith
  · exact div_neg_of_neg_of_pos h2 hπ

/-- The threefold toy slicing. -/
noncomputable def toyThreefold : KuSlicing.{0} :=
  toySlicing phT3 zT3 homT3 (fun i ↦ by cases i <;> simp [homT3])
    (fun i j d p q hh hp hq ↦ by
      cases i <;> cases j <;> simp_all [homT3, phT3])
    (fun i p hp ↦ by
      cases i <;> simp only [phT3, Option.some.injEq, reduceCtorEq] at hp
      · subst hp
        refine ⟨‖zT3 T3.K‖, norm_pos_iff.mpr ?_, ?_⟩
        · intro h0; have := zT3_im_neg T3.K (by decide); rw [h0] at this; simp at this
        · have := polar_shift (zT3 T3.K) 0; simpa using this
      · subst hp
        refine ⟨‖zT3 T3.L‖, norm_pos_iff.mpr ?_, ?_⟩
        · intro h0; have := zT3_im_neg T3.L (by decide); rw [h0] at this; simp at this
        · have := polar_shift (zT3 T3.L) 0; simpa using this)

/-- **The hypotheses of `krz_threefold_not_glued` hold in a model.** In `toyThreefold`, with
`ℬ = {O[1]}` and `𝒜` the window, `KrzThreefoldInputs`, the normalisation `K^x[2] ∈ P(1 + I)` and
`Window I 𝒜` all hold (and `Hom^{≤0}(𝒜, ℬ) = 0` does not). -/
theorem toy_threefold_inputs :
    let S := toyThreefold
    let I := (zT3 T3.K).arg / Real.pi + 1
    let A : S.Obj → Prop := fun E ↦ ∃ φ, S.P φ E ∧ I < φ ∧ φ ≤ I + 1
    KrzThreefoldInputs S (1 / 10) (-1 / 5) (some (T3.K, 0)) (some (T3.L, 0)) (some (T3.O, 0))
        (fun Y ↦ Y = some (T3.O, 1)) ∧
      S.P (1 + I) (S.shift 2 (some (T3.K, 0))) ∧ S.Window I A ∧ ¬ S.GlueVanish A
        (fun Y ↦ Y = some (T3.O, 1)) := by
  intro S I A
  have hK := arg_div_pi_mem (zT3_im_neg T3.K (by decide))
  have hL := arg_div_pi_mem (zT3_im_neg T3.L (by decide))
  have H : KrzThreefoldInputs S (1 / 10) (-1 / 5) (some (T3.K, 0)) (some (T3.L, 0))
      (some (T3.O, 0)) (fun Y ↦ Y = some (T3.O, 1)) :=
    { Kx_ne := by simp [S, toyThreefold, toySlicing]
      Kx_heart := ⟨1, by norm_num, by norm_num, (zT3 T3.K).arg / Real.pi + 1, by linarith,
        by linarith, ⟨_, rfl, by simp⟩⟩
      Kx_Z := by simp [S, toyThreefold, toySlicing, toyZ, zT3]
      Il_ne := by simp [S, toyThreefold, toySlicing]
      Il_heart := ⟨1, by norm_num, by norm_num, (zT3 T3.L).arg / Real.pi + 1, by linarith,
        by linarith, ⟨_, rfl, by simp⟩⟩
      Il_Z := by simp [S, toyThreefold, toySlicing, toyZ, zT3]
      O1_mem := rfl
      hom_Il_O := by simp [S, toyThreefold, toySlicing, toyHomZero, homT3] }
  have hn : S.P (1 + I) (S.shift 2 (some (T3.K, 0))) :=
    ⟨_, rfl, by simp only [I]; push_cast; ring⟩
  have hW : S.Window I A := fun φ E hP h1 h2 ↦ ⟨φ, hP, h1, h2⟩
  exact ⟨H, hn, hW, krz_threefold_not_glued regionVplus_toy H hn hW⟩

/-! #### The threefold in the normalisation of `rem:G3-choices`, at `x = α² = 1/16` -/

/-- The charges `Z(K_y) = −Z(−2v + w)` and `Z(I_ℓ) = −Z(−v)` at `x = 1/16`; `O` gets `0`. -/
noncomputable def zT3A : T3 → ℂ
  | T3.K => -G3Holds.Zc (1 / 16) G3Holds.Ky1
  | T3.L => -G3Holds.Zc (1 / 16) (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)
  | T3.O => 0

/-- The phases of `K_y`, `I_ℓ`: `arg Z(K_y[1])/π − 1`, `arg Z(I_ℓ[1])/π − 1`. -/
noncomputable def phT3A : T3 → Option ℝ
  | T3.K => some ((G3Holds.Zc (1 / 16) G3Holds.Ky1).arg / Real.pi - 1)
  | T3.L => some ((G3Holds.Zc (1 / 16) (KrzSelection.lc (-1) 0 G3Holds.v G3Holds.w)).arg / Real.pi - 1)
  | T3.O => none

theorem polar_neg (z : ℂ) (hz : z ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ -z = m * exp (↑(Real.pi * (z.arg / Real.pi - 1)) * I) := by
  refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
  have := polar_shift z (-1)
  simp only [zpow_neg, zpow_one, Int.cast_neg, Int.cast_one] at this
  rw [show z.arg / Real.pi - 1 = z.arg / Real.pi + -1 by ring, ← this]
  simp

/-- The threefold toy in the normalisation of `rem:G3-choices` (`τ = σ`, `g = id`). -/
noncomputable def toyThreefoldA : KuSlicing.{0} :=
  toySlicing phT3A zT3A homT3 (fun i ↦ by cases i <;> simp [homT3])
    (fun i j d p q hh hp hq ↦ by
      cases i <;> cases j <;> simp_all [homT3, phT3A])
    (fun i p hp ↦ by
      have h0 := (Il1_phase_order (x := 1 / 16) (by norm_num))
      cases i <;> simp only [phT3A, Option.some.injEq, reduceCtorEq] at hp
      · subst hp
        refine polar_neg _ fun h ↦ ?_
        have := h0.1; rw [h, Complex.arg_zero] at this; linarith [Real.pi_pos]
      · subst hp
        refine polar_neg _ fun h ↦ ?_
        have := h0.2.1; rw [h, Complex.arg_zero] at this; linarith [h0.1, Real.pi_pos])

/-- **The hypotheses of `window_Ky2_not_glued` hold in a model.** -/
theorem toy_window_inputs :
    let S := toyThreefoldA
    let s := (G3Holds.Zc (1 / 16) G3Holds.Ky1).arg / Real.pi
    let A : S.Obj → Prop := fun E ↦ ∃ φ, S.P φ E ∧ s < φ ∧ φ ≤ s + 1
    ThreefoldWindowInputs S (1 / 16) id (some (T3.K, 0)) (some (T3.L, 0)) (some (T3.O, 0))
        (fun Y ↦ Y = some (T3.O, 1)) ∧
      S.P (s + 1) (S.shift 2 (some (T3.K, 0))) ∧ S.Window s A ∧
      ¬ S.GlueVanish A (fun Y ↦ Y = some (T3.O, 1)) := by
  intro S s A
  have H : ThreefoldWindowInputs S (1 / 16) id (some (T3.K, 0)) (some (T3.L, 0))
      (some (T3.O, 0)) (fun Y ↦ Y = some (T3.O, 1)) :=
    { Ky_ne := by simp [S, toyThreefoldA, toySlicing]
      Ky_P := ⟨_, rfl, by simp⟩
      Il_P := ⟨_, rfl, by simp⟩
      g_mono := strictMono_id
      g_add := fun _ ↦ rfl
      O1_mem := rfl
      hom_Il_O := by simp [S, toyThreefoldA, toySlicing, toyHomZero, homT3] }
  have hn : S.P (s + 1) (S.shift 2 (some (T3.K, 0))) :=
    ⟨_, rfl, by simp only [s]; push_cast; ring⟩
  have hW : S.Window s A := fun φ E hP h1 h2 ↦ ⟨φ, hP, h1, h2⟩
  exact ⟨H, hn, hW, window_Ky2_not_glued (by norm_num) H hn hW⟩

/-! #### The fourfold: `K^x` of phase `−1`, `F_L[1]` of phase `1/2`, and `O` -/

/-- The objects `K^x`, `F_L`, `O` of the fourfold toy. -/
inductive T4 | K | F | O
  deriving DecidableEq

/-- Nonzero morphisms of the fourfold toy: identities and their Serre duals in degree `2`,
`K^x → F_L[1]` and its Serre dual `F_L → K^x[1]`, and `F_L → O` in degree `0`. -/
def homT4 : T4 → T4 → ℤ → Prop
  | T4.K, T4.K, d => d = 0 ∨ d = 2
  | T4.F, T4.F, d => d = 0 ∨ d = 2
  | T4.O, T4.O, d => d = 0
  | T4.K, T4.F, d => d = 1
  | T4.F, T4.K, d => d = 1
  | T4.F, T4.O, d => d = 0
  | _, _, _ => False

/-- `Z(K^x) = −6` (phase `−1`), `Z(F_L) = −i` (phase `−1/2`); `O ∉ Ku` gets `0`. -/
noncomputable def zT4 : T4 → ℂ
  | T4.K => -6
  | T4.F => -I
  | T4.O => 0

/-- The phases `−1`, `−1/2`; `O` has none. -/
noncomputable def phT4 : T4 → Option ℝ
  | T4.K => some (-1)
  | T4.F => some (-1 / 2)
  | T4.O => none

/-- The objects of `Ku` in the fourfold toy: all but the shifts of `O`. -/
def inKuT4 : ToyObj T4 → Prop
  | some (T4.O, _) => False
  | _ => True

/-- The fourfold toy slicing. -/
noncomputable def toyFourfold : KuSlicing.{0} :=
  toySlicing phT4 zT4 homT4 (fun i ↦ by cases i <;> simp [homT4])
    (fun i j d p q hh hp hq ↦ by
      cases i <;> cases j <;> simp only [homT4, phT4, Option.some.injEq, reduceCtorEq] at hh hp hq
        <;> subst hp hq <;> rcases hh with rfl | rfl <;> norm_num)
    (fun i p hp ↦ by
      cases i <;> simp only [phT4, Option.some.injEq, reduceCtorEq] at hp <;> subst hp
      · refine ⟨6, by norm_num, ?_⟩
        rw [show (↑(Real.pi * -1) * I : ℂ) = -(Real.pi * I) by push_cast; ring, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        simp [zT4]
      · refine ⟨1, by norm_num, ?_⟩
        rw [show (↑(Real.pi * (-1 / 2)) * I : ℂ) = ↑(-(Real.pi / 2)) * I by push_cast; ring,
          exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        simp [zT4])

/-- **The hypotheses of `krz_Kx_phase`, `krz_Kx3_phase` and `phase_one_window_not_glued` hold in
a model** (with `Ku = {K^x[n], F_L[n]}`, `ℬ = {O[2]}` and `𝒜` the window `𝒫(1, 2]`). -/
theorem toy_fourfold_inputs :
    let S := toyFourfold
    let A : S.Obj → Prop := fun E ↦ ∃ φ, S.P φ E ∧ 1 < φ ∧ φ ≤ 1 + 1
    KrzFourfoldInputs S inKuT4 (some (T4.K, 0)) (some (T4.F, 0)) ∧
      S.P (1 + 1) (S.shift 3 (some (T4.K, 0))) ∧ S.Window 1 A ∧
      (fun Y ↦ Y = some (T4.O, 2)) (S.shift 2 (some (T4.O, 0))) ∧
      ¬ S.HomZero (some (T4.F, 0)) (some (T4.O, 0)) ∧
      ¬ S.GlueVanish A (fun Y ↦ Y = some (T4.O, 2)) := by
  intro S A
  have H : KrzFourfoldInputs S inKuT4 (some (T4.K, 0)) (some (T4.F, 0)) :=
    { serre := by
        rintro (_ | ⟨i, n⟩) (_ | ⟨j, m⟩) hX hY <;>
          simp only [S, toyFourfold, toySlicing, toyHomZero, toyShift]
        cases i <;> cases j <;> simp only [inKuT4] at hX hY <;> simp only [homT4] <;> omega
      Kx_ku := trivial
      FL1_ku := trivial
      Kx_ne := by simp [S, toyFourfold, toySlicing]
      Kx_ss := ⟨-1, -1, rfl, by simp⟩
      Kx_Z := by simp [S, toyFourfold, toySlicing, toyZ, zT4]
      FL_ne := by simp [S, toyFourfold, toySlicing]
      FL_heart := ⟨1 / 2, by norm_num, by norm_num, -1 / 2, rfl, by norm_num⟩
      hom_Kx_FL := by simp [S, toyFourfold, toySlicing, toyHomZero, toyShift, homT4] }
  have hn : S.P (1 + 1) (S.shift 3 (some (T4.K, 0))) := ⟨-1, rfl, by norm_num⟩
  have hW : S.Window 1 A := fun φ E hP h1 h2 ↦ ⟨φ, hP, h1, h2⟩
  have hO : (fun Y ↦ Y = some (T4.O, 2)) (S.shift 2 (some (T4.O, 0))) := rfl
  have hFO : ¬ S.HomZero (some (T4.F, 0)) (some (T4.O, 0)) := by
    simp [S, toyFourfold, toySlicing, toyHomZero, homT4]
  exact ⟨H, hn, hW, hO, hFO, phase_one_window_not_glued H hn hW hO hFO⟩

/-! #### A glued toy: `N_x` of phase `1/2`, `K^x[3]` of phase `−1`, `O_x` not semistable -/

/-- The objects `N_x`, `O_x`, `K^x[3]` of the glued toy. -/
inductive TG | N | X | K
  deriving DecidableEq

/-- Nonzero morphisms: identities, `N_x → O_x`, `O_x → K^x[3]`, all in degree `0`. -/
def homTG : TG → TG → ℤ → Prop
  | TG.N, TG.N, d => d = 0
  | TG.X, TG.X, d => d = 0
  | TG.K, TG.K, d => d = 0
  | TG.N, TG.X, d => d = 0
  | TG.X, TG.K, d => d = 0
  | _, _, _ => False

/-- `Z(N_x) = i` (phase `1/2`), `Z(K^x[3]) = −1` (phase `−1`), `Z(O_x) = i − 1` (unused). -/
noncomputable def zTG : TG → ℂ
  | TG.N => I
  | TG.X => I - 1
  | TG.K => -1

/-- The phases `1/2`, `−1`; `O_x` has none. -/
noncomputable def phTG : TG → Option ℝ
  | TG.N => some (1 / 2)
  | TG.X => none
  | TG.K => some (-1)

/-- The glued toy slicing, with heart objects `0` and `N_x`. -/
noncomputable def toyGlued : GluedSlicing.{0} :=
  { toKuSlicing := toySlicing phTG zTG homTG (fun i ↦ by cases i <;> simp [homTG])
      (fun i j d p q hh hp hq ↦ by
        cases i <;> cases j <;> simp only [homTG, phTG, Option.some.injEq, reduceCtorEq]
          at hh hp hq <;> subst hp hq <;> subst hh <;> norm_num)
      (fun i p hp ↦ by
        cases i <;> simp only [phTG, Option.some.injEq, reduceCtorEq] at hp <;> subst hp
        · refine ⟨1, by norm_num, ?_⟩
          rw [show (↑(Real.pi * (1 / 2)) * I : ℂ) = ↑(Real.pi / 2) * I by push_cast; ring,
            exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
          simp [zTG]
        · refine ⟨1, by norm_num, ?_⟩
          rw [show (↑(Real.pi * -1) * I : ℂ) = -(Real.pi * I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_mul_I]
          simp [zTG])
    InHeart := fun E ↦ E = none ∨ E = some (TG.N, 0)
    heart_vanish := by
      rintro φ A (_ | ⟨j, m⟩) (rfl | rfl) hφ hB
      · trivial
      · trivial
      · trivial
      · obtain ⟨q, hq, rfl⟩ := hB
        cases j <;> simp only [phTG, Option.some.injEq, reduceCtorEq] at hq <;> subst hq
        · show ¬ homTG TG.N TG.N (m - 0)
          have : (m : ℝ) < 0 := by linarith
          have : m < 0 := by exact_mod_cast this
          simp only [homTG]; omega
        · show ¬ homTG TG.N TG.K (m - 0)
          simp [homTG] }

/-- **The hypotheses of `Ox_not_semistable` hold in a model.** -/
theorem toy_glued_inputs :
    toyGlued.InHeart (some (TG.N, 0)) ∧ toyGlued.P (-1) (some (TG.K, 0)) ∧
      ¬ toyGlued.HomZero (some (TG.N, 0)) (some (TG.X, 0)) ∧
      ¬ toyGlued.HomZero (some (TG.X, 0)) (some (TG.K, 0)) ∧
      ∀ φ, ¬ toyGlued.P φ (some (TG.X, 0)) := by
  have h1 : toyGlued.InHeart (some (TG.N, 0)) := Or.inr rfl
  have h2 : toyGlued.P (-1) (some (TG.K, 0)) := ⟨-1, rfl, by simp⟩
  have h3 : ¬ toyGlued.HomZero (some (TG.N, 0)) (some (TG.X, 0)) := by
    simp [toyGlued, toySlicing, toyHomZero, homTG]
  have h4 : ¬ toyGlued.HomZero (some (TG.X, 0)) (some (TG.K, 0)) := by
    simp [toyGlued, toySlicing, toyHomZero, homTG]
  exact ⟨h1, h2, h3, h4, Ox_not_semistable toyGlued (by norm_num) h1 h2 h3 h4⟩

end K3Atoms.GluingWindows
