/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.GeneralCentresBlowupPoint

/-!
# All admissible rays: the point blow-up of a cubic fourfold on `(π/3, 2π/3)`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the exact
parts of `rays:cor:blp`, the extension of the table of decompositions of `X̃ = Bl_p X` from the rays
in `(0, π/3)` (`CubicBlowupAtoms.GeneralCentresBlowupPoint`) to those in `(π/3, 2π/3)`, beyond
arXiv:2608.12191.

The rays in `(π/3, 2π/3)` are the images of those in `(0, π/3)` under `θ ↦ 2π/3 − θ`, and the
decompositions are the images of the ten collections of the table under the contravariant
operation `X^⋆ = X^∨ ⊗ O(E − H)`, in reversed order. Notation as in
`CubicBlowupAtoms.GeneralCentresBlowupPoint`: `a = j_*O_E(−2)`, `b = j_*O_E(−1)`, `c = j_*O_E`,
`p_k = π^*O_X(k)`, `m = O(E − H)`, `n = O(H − E)`, `F₁ = R_b a`, `G = R_m a`, `Λ = L_O p₁`
(`G`, `Λ` are the paper's `g`, `l`),
`n' = L_O n`. Classes are taken in `H^•(Bl_p ℙ⁵)`; `NumEq` is equality for all Euler pairings.

## Main definitions

* `star X = X^∨ · ch O(E − H)`; `refl d`: the collection `d` reversed and starred;
* `LamS = [R_m O(E − 2H)]`, `nnS = [R_m O(2E − 2H)]`, `F1R = [L_b c]`, `F0R = [L_{O(E)} L_b c]`;
* `rA`, `rA1`, `rA2`, `rMinus`, `rC`, `rC'`, `rB`, `rB1`, `rB2`, `rPlus`: the ten reflected
  collections (left triple | right triple);
* `Bar v d`: `χ(v, −) = 0` on the left triple and `χ(−, v) = 0` on the right triple;
* `atomV = [L_b π^*v₁]`, `atomW = [L_b π^*Ψv₁]`: the atom classes after the tie at `π/3`;
* `reflLine L`: the eigenvalues `ζ₃·conj w` in reversed order.

## Main results

* `star_star`, `chiB_star` (`χ(X^⋆, Y^⋆) = χ(Y, X)`), `star_table` (all classes), `G_eq_line`
  (`[G] = [O(2E − H)]`), `omE_star`, `G_star`.
* `refl_A`, …, `refl_Plus`: the reflected collections are `rA`, …, `rPlus` up to signs;
  `unitri_rA`, …, `unitri_rPlus`; `bar_rA`, …, `bar_rPlus`.
* The tie at `π/3`: `tie_pi_div_three`, `tie_unique`, `tie_Minus`, `tie_Plus`;
  `atomV_numEq`, `atomW_numEq`, `star_v1_numEq`, `star_w1_numEq` (the spans agree).
* The rotation at `2π/3`: `rot_atomV`, `rot_atomW`, `rot_v1`, `rot_w1`.
* Slopes: `slope_reflect` (`c_{ζ₃·conj w}(2π/3 − θ) = −c_w(θ)`), `strictMono_reflect`,
  `reflLine_*`.

## What stays a hypothesis

That these are the classes of the objects, the categorical mutations, and the analytic statement
that a decomposition is the one attached to a ray are not formalized.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.Rays.BlowupPoint

open K3Atoms.BlowupPoint K3Atoms.GeneralCentres.BlowupPointRays Finset
open K3Atoms.BlowupPoint.BR (cst xx EE)

/-! ### The operation `X^⋆ = X^∨ ⊗ O(E − H)` -/

/-- `X^⋆ = X^∨ · ch O(E − H)`. -/
def star (X : BR) : BR := dual X * chLB (-1) 1

theorem dual_mul (a b : BR) : dual (a * b) = dual a * dual b := by
  ext <;> simp [dual] <;> ring

theorem dual_dual (a : BR) : dual (dual a) = a := by ext <;> simp [dual]

theorem chLB_mul_inv : chLB 1 (-1) * chLB (-1) 1 = 1 := by
  rw [chLB_mul]; norm_num [chLB_zero]

@[simp] theorem star_add (a b : BR) : star (a + b) = star a + star b := by
  simp only [star, dual_add]; ring
@[simp] theorem star_sub (a b : BR) : star (a - b) = star a - star b := by
  simp only [star, dual_sub]; ring
@[simp] theorem star_cst_mul (q : ℚ) (a : BR) : star (cst q * a) = cst q * star a := by
  simp only [star, dual_cst_mul]; ring

/-- `O(aH + bE)^⋆ = O((−1 − a)H + (1 − b)E)`. -/
@[simp] theorem star_chLB (a b : ℚ) : star (chLB a b) = chLB (-1 - a) (1 - b) := by
  rw [star, dual_chLB, chLB_mul]; congr 1 <;> ring

/-- **`X^{⋆⋆} = X`.** -/
theorem star_star (X : BR) : star (star X) = X := by
  rw [star, star, dual_mul, dual_dual, dual_chLB]
  norm_num
  rw [mul_assoc, chLB_mul_inv, mul_one]

/-- **`χ(X^⋆, Y^⋆) = χ(Y, X)`.** -/
theorem chiB_star (X Y : BR) : chiB (star X) (star Y) = chiB Y X := by
  simp only [chiB, star, dual_mul, dual_dual, dual_chLB]
  norm_num
  rw [show X * chLB 1 (-1) * (dual Y * chLB (-1) 1) * tdL =
    dual Y * X * tdL * (chLB 1 (-1) * chLB (-1) 1) by ring, chLB_mul_inv, mul_one]

/-- **`[G] = [O(2E − H)]`.** -/
theorem G_eq_line : G = chLB (-1) 2 := by
  rw [G_eq]; simp only [ca, cm, jO, chLB_eq]; ext <;> simp <;> norm_num

/-- `[R_m O(E − 2H)]`. -/
def LamS : BR := rmut (chLB (-2) 1) cm
/-- `[R_m O(2E − 2H)]`. -/
def nnS : BR := rmut (chLB (-2) 2) cm
/-- `[L_b c]`. -/
def F1R : BR := lmut cb cc
/-- `[L_{O(E)} L_b c]`. -/
def F0R : BR := lmut (chLB 0 1) F1R

theorem LamS_eq : LamS = chLB (-2) 1 - cst 6 * cm := by
  have h : chiB (chLB (-2) 1) cm = 6 := by norm_num [cm, gchi, Pchi, binom4]
  rw [LamS, rmut, h]

theorem nnS_eq : nnS = chLB (-2) 2 - cst 5 * cm := by
  have h : chiB (chLB (-2) 2) cm = 5 := by norm_num [cm, gchi, Pchi, binom4]
  rw [nnS, rmut, h]

theorem F1R_eq : F1R = cc - cst 3 * cb := by
  have h : chiB cb cc = 3 := by norm_num [cb, cc, jO, gchi, Pchi, binom4]
  rw [F1R, lmut, h]

theorem F0R_eq : F0R = cc - cst 3 * cb - chLB 0 1 := by
  have h : chiB (chLB 0 1) (cc - cst 3 * cb) = 1 := by
    norm_num [cb, cc, jO, gchi, Pchi, binom4]
  rw [F0R, F1R_eq, lmut, h]; congr 1; ext <;> simp

theorem star_ca : star ca = -cc := by
  simp only [ca, cc, jO, star_sub, star_chLB]; simp only [chLB_eq]; ext <;> simp <;> norm_num
theorem star_cb : star cb = -cb := by
  simp only [cb, jO, star_sub, star_chLB]; simp only [chLB_eq]; ext <;> simp <;> norm_num
theorem star_cc : star cc = -ca := by
  simp only [ca, cc, jO, star_sub, star_chLB]; simp only [chLB_eq]; ext <;> simp <;> norm_num
theorem star_pm : star pm = chLB 0 1 := by rw [pm, pO, star_chLB]; norm_num
theorem star_p0 : star p0 = cm := by rw [p0, pO, cm, star_chLB]; norm_num
theorem star_p1 : star p1 = chLB (-2) 1 := by rw [p1, pO, star_chLB]; norm_num
theorem star_cm : star cm = p0 := by rw [p0, pO, cm, star_chLB]; norm_num
theorem star_cn : star cn = chLB (-2) 2 := by rw [cn, star_chLB]; norm_num
theorem star_omE : star omE = chLB (-1) 2 := by rw [omE, star_chLB]; norm_num

/-- **`[O(−E)]^⋆ = [G]` and `[G]^⋆ = [O(−E)]`.** -/
theorem omE_star : star omE = G := by rw [star_omE, G_eq_line]
theorem G_star : star G = omE := by rw [← omE_star, star_star]

theorem star_Lam : star Lam = LamS := by
  rw [Lam_eq, LamS_eq, star_sub, star_cst_mul, star_p1, star_p0]
theorem star_nn : star nn = nnS := by
  rw [nn_eq, nnS_eq, star_sub, star_cst_mul, star_cn, star_p0]
theorem star_F1 : star F1 = -F1R := by
  rw [F1_eq, F1R_eq, star_sub, star_cst_mul, star_ca, star_cb]; ring
theorem star_F0 : star F0 = -F0R := by
  rw [class_identities.2.2.2.2.2.2.2.2.2, F0R_eq, star_add, star_sub, star_cst_mul, star_ca,
    star_cb, star_pm]
  ring

/-- **The classes under `X^⋆ = X^∨ ⊗ O(E − H)`:** `b^⋆ = −b`, `a^⋆ = −c`, `c^⋆ = −a`,
`O^⋆ = m`, `m^⋆ = O`, `p₋₁^⋆ = O(E)`, `p₁^⋆ = O(E − 2H)`, `n^⋆ = O(2E − 2H)`,
`O(−E)^⋆ = O(2E − H) = G`, `G^⋆ = O(−E)`, `Λ^⋆ = R_m O(E − 2H)`, `n'^⋆ = R_m O(2E − 2H)`,
`F₁^⋆ = −L_b c`, `F₀^⋆ = −L_{O(E)} L_b c`. -/
theorem star_table : star cb = -cb ∧ star ca = -cc ∧ star cc = -ca ∧ star p0 = cm ∧
    star cm = p0 ∧ star pm = chLB 0 1 ∧ star p1 = chLB (-2) 1 ∧ star cn = chLB (-2) 2 ∧
    star omE = chLB (-1) 2 ∧ G = chLB (-1) 2 ∧ star G = omE ∧ star Lam = LamS ∧ star nn = nnS ∧
    star F1 = -F1R ∧ star F0 = -F0R :=
  ⟨star_cb, star_ca, star_cc, star_p0, star_cm, star_pm, star_p1, star_cn, star_omE, G_eq_line,
    G_star, star_Lam, star_nn, star_F1, star_F0⟩

/-! ### Numerical equality -/

/-- Classes that differ by a multiple of the top class `x⁴E` of `Bl_p ℙ⁵` are numerically equal. -/
theorem numEq_of_top {a b : BR} (q : ℚ) (h : a = b + cst q * (xx ^ 4 * EE)) : NumEq a b := by
  intro y
  rw [h]
  exact ⟨by rw [chiB_add_left, chiB_top_left, add_zero],
    by rw [chiB_add_right, chiB_top_right, add_zero]⟩

/-! ### Reflected collections -/

/-- The collection `d` reversed and starred. -/
def refl (d : Fin 6 → BR) : Fin 6 → BR := fun i ↦ star (d i.rev)

/-- `χ(v, −) = 0` on the left triple and `χ(−, v) = 0` on the right triple: `v` may stand at the
bar. -/
def Bar (v : BR) (d : Fin 6 → BR) : Prop :=
  (∀ i : Fin 6, i < 3 → chiB v (d i) = 0) ∧ ∀ i : Fin 6, 3 ≤ i → chiB (d i) v = 0

/-- `SemiorthAX` contains `Bar` for the atom classes `π^*v₁`, `π^*Ψv₁`. -/
theorem bar_of_semiorthAX {d : Fin 6 → BR} (h : SemiorthAX d) : Bar (pv v1) d ∧ Bar (pv w1) d := by
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩ <;> fin_cases i <;>
    first
    | (exfalso; revert hi; decide)
    | exact h 0 3 (by decide) (by decide)
    | exact h 1 3 (by decide) (by decide)
    | exact h 2 3 (by decide) (by decide)
    | exact h 3 5 (by decide) (by decide)
    | exact h 3 6 (by decide) (by decide)
    | exact h 3 7 (by decide) (by decide)
    | exact h 0 4 (by decide) (by decide)
    | exact h 1 4 (by decide) (by decide)
    | exact h 2 4 (by decide) (by decide)
    | exact h 4 5 (by decide) (by decide)
    | exact h 4 6 (by decide) (by decide)
    | exact h 4 7 (by decide) (by decide)

/-- **Reflection preserves numerical exceptional collections.** -/
theorem unitri_refl {d : Fin 6 → BR} (h : Unitri d) : Unitri (refl d) :=
  ⟨fun i j hij ↦ by rw [refl, refl, chiB_star]; exact h.1 _ _ (Fin.rev_lt_rev.2 hij),
    fun i ↦ by rw [refl, chiB_star]; exact h.2 _⟩

/-- **Reflection preserves the condition at the bar.** -/
theorem bar_refl {v : BR} {d : Fin 6 → BR} (h : Bar v d) : Bar (star v) (refl d) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [refl, chiB_star]
  · exact h.2 _ (by rw [Fin.le_def, Fin.val_rev]; rw [Fin.lt_def] at hi; simp at hi ⊢; omega)
  · exact h.1 _ (by rw [Fin.lt_def, Fin.val_rev]; rw [Fin.le_def] at hi; simp at hi ⊢; omega)

theorem Bar.add {v w : BR} {d : Fin 6 → BR} (h : Bar v d) (h' : Bar w d) : Bar (v + w) d :=
  ⟨fun i hi ↦ by rw [chiB_add_left, h.1 i hi, h'.1 i hi, add_zero],
    fun i hi ↦ by rw [chiB_add_right, h.2 i hi, h'.2 i hi, add_zero]⟩

theorem Bar.neg {v : BR} {d : Fin 6 → BR} (h : Bar v d) : Bar (-v) d :=
  ⟨fun i hi ↦ by rw [chiB_neg_left, h.1 i hi, neg_zero],
    fun i hi ↦ by rw [chiB_neg_right, h.2 i hi, neg_zero]⟩

theorem Bar.congr {v w : BR} {d : Fin 6 → BR} (h : Bar v d) (e : NumEq w v) : Bar w d :=
  ⟨fun i hi ↦ by rw [(e _).1, h.1 i hi], fun i hi ↦ by rw [(e _).2, h.2 i hi]⟩

/-- Equality up to signs (objects up to shift). -/
def SgnEq (d e : Fin 6 → BR) : Prop := ∀ i, d i = e i ∨ d i = -e i

theorem SgnEq.unitri {d e : Fin 6 → BR} (h : SgnEq d e) (hd : Unitri d) : Unitri e := by
  constructor
  · intro i j hij
    have := hd.1 i j hij
    rcases h i with h1 | h1 <;> rcases h j with h2 | h2 <;> rw [h1, h2] at this <;> simpa using this
  · intro i
    have := hd.2 i
    rcases h i with h1 | h1 <;> rw [h1] at this <;> simpa using this

theorem SgnEq.bar {v : BR} {d e : Fin 6 → BR} (h : SgnEq d e) (hd : Bar v d) : Bar v e := by
  constructor <;> intro i hi
  · have := hd.1 i hi
    rcases h i with h1 | h1 <;> rw [h1] at this <;> simpa using this
  · have := hd.2 i hi
    rcases h i with h1 | h1 <;> rw [h1] at this <;> simpa using this

/-- `⟨a, O(E − 2H), m | L_{O(E)} L_b c, O(E), b⟩`. -/
def rA : Fin 6 → BR := ![ca, chLB (-2) 1, cm, F0R, chLB 0 1, cb]
/-- `⟨a, O(E − 2H), m | O(E), L_b c, b⟩`. -/
def rA1 : Fin 6 → BR := ![ca, chLB (-2) 1, cm, chLB 0 1, F1R, cb]
/-- `⟨a, m, R_m O(E − 2H) | O(E), b, c⟩`. -/
def rA2 : Fin 6 → BR := ![ca, cm, LamS, chLB 0 1, cb, cc]
/-- `⟨a, m, R_m O(E − 2H) | b, O, c⟩`. -/
def rMinus : Fin 6 → BR := ![ca, cm, LamS, cb, p0, cc]
/-- `⟨a, O(E − 2H), m | L_{O(E)} L_b c, b, O⟩`. -/
def rC : Fin 6 → BR := ![ca, chLB (-2) 1, cm, F0R, cb, p0]
/-- `⟨a, m, R_m O(E − 2H) | b, O(−E), O⟩`. -/
def rC' : Fin 6 → BR := ![ca, cm, LamS, cb, omE, p0]
/-- `⟨O(2E − 2H), a, m | L_{O(E)} L_b c, b, O⟩`. -/
def rB : Fin 6 → BR := ![chLB (-2) 2, ca, cm, F0R, cb, p0]
/-- `⟨O(2E − 2H), m, G | L_{O(E)} L_b c, b, O⟩`. -/
def rB1 : Fin 6 → BR := ![chLB (-2) 2, cm, G, F0R, cb, p0]
/-- `⟨m, R_m O(2E − 2H), G | b, O(−E), O⟩`. -/
def rB2 : Fin 6 → BR := ![cm, nnS, G, cb, omE, p0]
/-- `⟨m, G, R_m O(E − 2H) | b, O(−E), O⟩`. -/
def rPlus : Fin 6 → BR := ![cm, G, LamS, cb, omE, p0]

/-- Proves `SgnEq (refl d) e` for explicit collections. -/
macro "refl_tac" : tactic => `(tactic| (
  intro i; fin_cases i <;>
    first
    | exact Or.inl star_pm | exact Or.inl star_p0 | exact Or.inl star_p1 | exact Or.inl star_cm
    | exact Or.inl star_cn | exact Or.inl omE_star | exact Or.inl G_star
    | exact Or.inl star_Lam | exact Or.inl star_nn | exact Or.inr star_ca | exact Or.inr star_cb
    | exact Or.inr star_cc | exact Or.inr star_F1 | exact Or.inr star_F0))

/-- **The ten collections of the table on `(0, π/3)`, reversed and starred**, up to signs. -/
theorem refl_A : SgnEq (refl dA) rA := by refl_tac
theorem refl_A1 : SgnEq (refl dA1) rA1 := by refl_tac
theorem refl_A2 : SgnEq (refl dA2) rA2 := by refl_tac
theorem refl_Minus : SgnEq (refl dMinus) rMinus := by refl_tac
theorem refl_C : SgnEq (refl dC) rC := by refl_tac
theorem refl_C' : SgnEq (refl dC') rC' := by refl_tac
theorem refl_B : SgnEq (refl dB) rB := by refl_tac
theorem refl_B1 : SgnEq (refl dB1) rB1 := by refl_tac
theorem refl_B2 : SgnEq (refl dB2) rB2 := by refl_tac
theorem refl_Plus : SgnEq (refl dPlus) rPlus := by refl_tac

/-- **Upper unitriangular Gram matrices** of the ten reflected collections. -/
theorem unitri_rA : Unitri rA := refl_A.unitri (unitri_refl unitri_A)
theorem unitri_rA1 : Unitri rA1 := refl_A1.unitri (unitri_refl unitri_A1)
theorem unitri_rA2 : Unitri rA2 := refl_A2.unitri (unitri_refl unitri_A2)
theorem unitri_rMinus : Unitri rMinus := refl_Minus.unitri (unitri_refl unitri_Minus)
theorem unitri_rC : Unitri rC := refl_C.unitri (unitri_refl unitri_C)
theorem unitri_rC' : Unitri rC' := refl_C'.unitri (unitri_refl unitri_C')
theorem unitri_rB : Unitri rB := refl_B.unitri (unitri_refl unitri_B)
theorem unitri_rB1 : Unitri rB1 := refl_B1.unitri (unitri_refl unitri_B1)
theorem unitri_rB2 : Unitri rB2 := refl_B2.unitri (unitri_refl unitri_B2)
theorem unitri_rPlus : Unitri rPlus := refl_Plus.unitri (unitri_refl unitri_Plus)

/-! ### The atom classes and the tie at `π/3` -/

/-- `[L_b π^*v₁]`. -/
def atomV : BR := lmut cb (pv v1)
/-- `[L_b π^*Ψv₁]`. -/
def atomW : BR := lmut cb (pv w1)

theorem chi_cb_atom : chiB cb (pv v1) = 9 ∧ chiB cb (pv w1) = 0 := by
  constructor <;>
    norm_num [cb, jO, pO, pv, v1, w1, Fin.sum_univ_five, gchi, Pchi, binom4]

theorem atomV_eq : atomV = pv v1 - cst 9 * cb := by rw [atomV, lmut, chi_cb_atom.1]
theorem atomW_eq : atomW = pv w1 := by
  rw [atomW, lmut, chi_cb_atom.2]; ext <;> simp

theorem star_v1_line : star (pv v1) = cst (-19) * chLB (-1) 1 + cst 15 * chLB (-2) 1 -
    cst 6 * chLB (-3) 1 + chLB (-4) 1 := by
  simp only [pv, v1, Fin.sum_univ_five, pO, star_add, star_cst_mul, star_chLB]
  simp only [chLB_eq]
  ext <;> simp <;> norm_num

theorem star_w1_line : star (pv w1) = cst 9 * chLB (-1) 1 - cst 19 * chLB (-2) 1 +
    cst 15 * chLB (-3) 1 - cst 6 * chLB (-4) 1 + chLB (-5) 1 := by
  simp only [pv, w1, Fin.sum_univ_five, pO, star_add, star_cst_mul, star_chLB]
  simp only [chLB_eq]
  ext <;> simp <;> norm_num

theorem twist_v1_line : chLB (-1) 1 * pv v1 = cst (-19) * chLB (-1) 1 + cst 15 * chLB 0 1 -
    cst 6 * chLB 1 1 + chLB 2 1 := by
  simp only [pv, v1, Fin.sum_univ_five, pO, chLB_eq]
  ext <;> simp <;> norm_num

theorem twist_w1_line : chLB (-1) 1 * pv w1 = cst 9 * chLB (-1) 1 - cst 19 * chLB 0 1 +
    cst 15 * chLB 1 1 - cst 6 * chLB 2 1 + chLB 3 1 := by
  simp only [pv, w1, Fin.sum_univ_five, pO, chLB_eq]
  ext <;> simp <;> norm_num

/-- Compares coordinates of classes built from line bundles. -/
macro "coord_tac" : tactic => `(tactic| (
  simp only [star_v1_line, star_w1_line, twist_v1_line, twist_w1_line, atomV_eq, atomW_eq,
    LamS_eq, Lam_eq]
  simp only [pv, v1, w1, Fin.sum_univ_five, cb, cm, jO, pO, chLB_eq, p1, p0]
  ext <;> simp [pow_succ, xx, EE] <;> norm_num))

/-- **The atom after the tie at `π/3`:** numerically `[L_b π^*v₁] = (π^*v₁)^⋆ + (π^*Ψv₁)^⋆` and
`[L_b π^*Ψv₁] = −(π^*Ψv₁)^⋆`. -/
theorem atomV_numEq : NumEq atomV (star (pv v1) + star (pv w1)) :=
  numEq_of_top (atomV.q4 - (star (pv v1) + star (pv w1)).q4) (by coord_tac)

theorem atomW_numEq : NumEq atomW (-star (pv w1)) :=
  numEq_of_top (atomW.q4 - (-star (pv w1)).q4) (by coord_tac)

theorem numEq_neg {a b : BR} (h : NumEq a b) : NumEq (-a) (-b) := fun y ↦
  ⟨by rw [chiB_neg_left, chiB_neg_left, (h y).1], by rw [chiB_neg_right, chiB_neg_right, (h y).2]⟩

/-- **The converse:** numerically `(π^*v₁)^⋆ = [L_b π^*v₁] + [L_b π^*Ψv₁]` and
`(π^*Ψv₁)^⋆ = −[L_b π^*Ψv₁]`; so the two pairs span the same lattice modulo numerical
equivalence. -/
theorem star_v1_numEq : NumEq (star (pv v1)) (atomV + atomW) := fun y ↦ by
  rw [chiB_add_left, chiB_add_right, (atomV_numEq y).1, (atomV_numEq y).2, (atomW_numEq y).1,
    (atomW_numEq y).2, chiB_add_left, chiB_add_right, chiB_neg_left, chiB_neg_right]
  constructor <;> ring

theorem star_w1_numEq : NumEq (star (pv w1)) (-atomW) := fun y ↦ by
  rw [chiB_neg_left, chiB_neg_right, (atomW_numEq y).1, (atomW_numEq y).2, chiB_neg_left,
    chiB_neg_right]
  constructor <;> ring

/-- If `d` has `π^*v₁, π^*Ψv₁` at the bar, then `refl d`, up to signs, has
`L_b π^*v₁, L_b π^*Ψv₁` at the bar. -/
theorem bar_atom {d e : Fin 6 → BR} (hd : SemiorthAX d) (h : SgnEq (refl d) e) :
    Bar atomV e ∧ Bar atomW e := by
  obtain ⟨h1, h2⟩ := bar_of_semiorthAX hd
  have h1 := h.bar (bar_refl h1)
  have h2 := h.bar (bar_refl h2)
  exact ⟨(h1.add h2).congr atomV_numEq, h2.neg.congr atomW_numEq⟩

/-- **The atom classes `L_b π^*v₁`, `L_b π^*Ψv₁` at the bar** of the ten reflected collections:
`χ(atom, left) = 0` and `χ(right, atom) = 0`. -/
theorem bar_rA : Bar atomV rA ∧ Bar atomW rA :=
  bar_atom GeneralCentres.BlowupPointRays.semiorth_A refl_A
theorem bar_rA1 : Bar atomV rA1 ∧ Bar atomW rA1 := bar_atom semiorth_A1 refl_A1
theorem bar_rA2 : Bar atomV rA2 ∧ Bar atomW rA2 := bar_atom semiorth_A2 refl_A2
theorem bar_rMinus : Bar atomV rMinus ∧ Bar atomW rMinus := bar_atom semiorth_Minus refl_Minus
theorem bar_rC : Bar atomV rC ∧ Bar atomW rC :=
  bar_atom GeneralCentres.BlowupPointRays.semiorth_C refl_C
theorem bar_rC' : Bar atomV rC' ∧ Bar atomW rC' := bar_atom semiorth_C' refl_C'
theorem bar_rB : Bar atomV rB ∧ Bar atomW rB :=
  bar_atom GeneralCentres.BlowupPointRays.semiorth_B refl_B
theorem bar_rB1 : Bar atomV rB1 ∧ Bar atomW rB1 := bar_atom semiorth_B1 refl_B1
theorem bar_rB2 : Bar atomV rB2 ∧ Bar atomW rB2 := bar_atom semiorth_B2 refl_B2
theorem bar_rPlus : Bar atomV rPlus ∧ Bar atomW rPlus := bar_atom semiorth_Plus refl_Plus

/-- **The tie at `π/3`: `[L_{⟨b, 𝒜⟩} Λ] = +Λ^⋆`.** Numerically
`Λ^⋆ = [Λ] − 5[b] − [π^*Ψv₁]`, and `χ(b, Λ^⋆) = χ(π^*v₁, Λ^⋆) = χ(π^*Ψv₁, Λ^⋆) = 0`. -/
theorem tie_pi_div_three : NumEq LamS (Lam - cst 5 * cb - pv w1) ∧
    chiB cb LamS = 0 ∧ chiB (pv v1) LamS = 0 ∧ chiB (pv w1) LamS = 0 := by
  refine ⟨numEq_of_top (LamS.q4 - (Lam - cst 5 * cb - pv w1).q4) (by coord_tac), ?_, ?_, ?_⟩ <;>
    norm_num [LamS_eq, cm, cb, jO, pO, pv, v1, w1, Fin.sum_univ_five, gchi, Pchi, binom4]

/-- **Uniqueness:** a class `[Λ] + s[b] + t[π^*v₁] + t'[π^*Ψv₁]` with `χ(b, −) = 0`,
`χ(π^*v₁, −) = 0`, `χ(π^*Ψv₁, −) = 0` is numerically `Λ^⋆`. -/
theorem tie_unique (s t t' : ℚ)
    (h0 : chiB cb (Lam + cst s * cb + cst t * pv v1 + cst t' * pv w1) = 0)
    (h1 : chiB (pv v1) (Lam + cst s * cb + cst t * pv v1 + cst t' * pv w1) = 0)
    (h2 : chiB (pv w1) (Lam + cst s * cb + cst t * pv v1 + cst t' * pv w1) = 0) :
    NumEq LamS (Lam + cst s * cb + cst t * pv v1 + cst t' * pv w1) := by
  have hb : chiB cb cb = 1 := unitri_Minus.2 2
  have hbL : chiB cb Lam = 5 := by
    norm_num [Lam_eq, cb, p0, p1, jO, pO, gchi, Pchi, binom4]
  have hvL : chiB (pv v1) Lam = -9 + 18 := by
    norm_num [Lam_eq, p0, p1, pO, pv, v1, Fin.sum_univ_five, gchi, Pchi, binom4]
  have hwL : chiB (pv w1) Lam = -18 := by
    norm_num [Lam_eq, p0, p1, pO, pv, w1, Fin.sum_univ_five, gchi, Pchi, binom4]
  have hvb : chiB (pv v1) cb = 0 := semiorth_Minus 2 3 (by decide) (by decide)
  have hwb : chiB (pv w1) cb = 0 := semiorth_Minus 2 4 (by decide) (by decide)
  obtain ⟨a1, a2, a3, a4⟩ := chiB_A2
  simp only [chiB_add_right, chiB_cst_mul_right, hb, hbL, hvL, hwL, hvb, hwb, a1, a2, a3, a4,
    chi_cb_atom.1, chi_cb_atom.2] at h0 h1 h2
  have ht : t = 0 := by linarith
  have ht' : t' = -1 := by linarith
  have hs : s = -5 := by rw [ht, ht'] at h0; linarith
  rw [ht, ht', hs, show Lam + cst (-5) * cb + cst 0 * pv v1 + cst (-1) * pv w1 =
    Lam - cst 5 * cb - pv w1 by ext <;> simp <;> ring]
  exact tie_pi_div_three.1

/-- **The collections next to `π/3`:** `⟨a, m, b | Λ, O, c⟩` becomes `⟨a, m, Λ^⋆ | b, O, c⟩` and
`⟨m, G, b | Λ, O(−E), O⟩` becomes `⟨m, G, Λ^⋆ | b, O(−E), O⟩`: the first two and the last two
components are unchanged, `b` moves to the right of the bar and `Λ` is replaced by `Λ^⋆` on the
left. -/
theorem tie_Minus : rMinus = ![dMinus 0, dMinus 1, LamS, dMinus 2, dMinus 4, dMinus 5] := rfl
theorem tie_Plus : rPlus = ![dPlus 0, dPlus 1, LamS, dPlus 2, dPlus 4, dPlus 5] := rfl

/-! ### The rotation at `2π/3` -/

theorem chi_cm_atom : chiB cm atomV = -9 ∧ chiB cm atomW = -9 := by
  rw [atomV_eq, atomW_eq]
  constructor <;>
    norm_num [cm, cb, jO, pO, pv, v1, w1, Fin.sum_univ_five, gchi, Pchi, binom4]

/-- **The rotation at `2π/3`:** numerically `[L_m L_b π^*v₁] = π^*Ψv₁ ⊗ O(E − H)` and
`[L_m L_b π^*Ψv₁] = −(π^*v₁ + π^*Ψv₁) ⊗ O(E − H)`. -/
theorem rot_atomV : NumEq (lmut cm atomV) (chLB (-1) 1 * pv w1) := by
  rw [lmut, chi_cm_atom.1]
  exact numEq_of_top ((atomV - cst (-9) * cm).q4 - (chLB (-1) 1 * pv w1).q4) (by coord_tac)

theorem rot_atomW : NumEq (lmut cm atomW) (-(chLB (-1) 1 * pv v1) - chLB (-1) 1 * pv w1) := by
  rw [lmut, chi_cm_atom.2]
  exact numEq_of_top ((atomW - cst (-9) * cm).q4 -
    (-(chLB (-1) 1 * pv v1) - chLB (-1) 1 * pv w1).q4) (by coord_tac)

/-- **The converse:** `π^*Ψv₁ ⊗ O(E − H)` and `π^*v₁ ⊗ O(E − H)` are numerically `[L_m L_b π^*v₁]`
and `−[L_m L_b π^*v₁] − [L_m L_b π^*Ψv₁]`; so the two pairs span the same lattice modulo numerical
equivalence. -/
theorem rot_w1 : NumEq (chLB (-1) 1 * pv w1) (lmut cm atomV) :=
  fun y ↦ ⟨(rot_atomV y).1.symm, (rot_atomV y).2.symm⟩

theorem rot_v1 : NumEq (chLB (-1) 1 * pv v1) (-lmut cm atomV - lmut cm atomW) := fun y ↦ by
  rw [chiB_sub_left, chiB_sub_right, chiB_neg_left, chiB_neg_right, (rot_atomV y).1,
    (rot_atomV y).2, (rot_atomW y).1, (rot_atomW y).2, chiB_sub_left, chiB_sub_right,
    chiB_neg_left, chiB_neg_right]
  constructor <;> ring

/-! ### The slopes on `(π/3, 2π/3)` -/

section Slopes

open Real

local notation "ζ₃" => NaturalSOD.zeta3

/-- **`c_{ζ₃·conj w}(2π/3 − θ) = −c_w(θ)`.** -/
theorem slope_reflect (w : ℂ) (θ : ℝ) :
    NaturalSOD.slope (2 * π / 3 - θ) (ζ₃ * (starRingEnd ℂ) w) = -NaturalSOD.slope θ w := by
  have e : ζ₃ * (starRingEnd ℂ) w * Complex.exp (↑(-(2 * π / 3 - θ)) * Complex.I) =
      (starRingEnd ℂ) (w * Complex.exp (↑(-θ) * Complex.I)) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      NaturalSOD.zeta3, mul_comm (Complex.exp _) ((starRingEnd ℂ) w), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [NaturalSOD.slope, e, Complex.conj_im, NaturalSOD.slope]; ring

/-- The eigenvalues `ζ₃·conj w` in reversed order. -/
noncomputable def reflLine (L : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i ↦ ζ₃ * (starRingEnd ℂ) (L i.rev)

/-- **The slope order on `(0, π/3)` carries over to `(π/3, 2π/3)`:** if the slopes of `L`, with `0`
between the triples, increase at `θ`, then those of `reflLine L` increase at `2π/3 − θ`. -/
theorem strictMono_reflect {L : Fin 6 → ℂ} {θ : ℝ} (h : StrictMono (slopes7 L θ)) :
    StrictMono (slopes7 (reflLine L) (2 * π / 3 - θ)) := by
  have e : ∀ i, slopes7 (reflLine L) (2 * π / 3 - θ) i = -slopes7 L θ i.rev := by
    intro i
    fin_cases i
    · exact slope_reflect (L 5) θ
    · exact slope_reflect (L 4) θ
    · exact slope_reflect (L 3) θ
    · change NaturalSOD.slope _ 0 = -NaturalSOD.slope θ 0
      rw [NaturalSOD.slope_zero, NaturalSOD.slope_zero, neg_zero]
    · exact slope_reflect (L 2) θ
    · exact slope_reflect (L 1) θ
    · exact slope_reflect (L 0) θ
  intro i j hij
  rw [e, e, neg_lt_neg_iff]
  exact h (Fin.rev_lt_rev.2 hij)

/-- **`w ↦ ζ₃·conj w` on the eigenvalues:** `ξ₀ ↔ ξ₁`, `ξ₂ ↦ ξ₂`, `η₀ ↔ η₁`, `η₂ ↦ η₂`. -/
theorem reflect_eigenvalues (u r : ℝ) :
    ζ₃ * (starRingEnd ℂ) (xi u 0) = xi u 1 ∧ ζ₃ * (starRingEnd ℂ) (xi u 1) = xi u 0 ∧
    ζ₃ * (starRingEnd ℂ) (xi u 2) = xi u 2 ∧ ζ₃ * (starRingEnd ℂ) (eta r 0) = eta r 1 ∧
    ζ₃ * (starRingEnd ℂ) (eta r 1) = eta r 0 ∧ ζ₃ * (starRingEnd ℂ) (eta r 2) = eta r 2 := by
  have h3 := zeta3_cube
  simp only [xi, eta, map_mul, map_neg, map_pow, Complex.conj_ofReal, conj_zeta3]
  refine ⟨by ring, ?_, ?_, by ring, ?_, ?_⟩
  · linear_combination (u : ℂ) * h3
  · linear_combination (u : ℂ) * ζ₃ ^ 2 * h3
  · linear_combination (-r : ℂ) * h3
  · linear_combination (-r : ℂ) * ζ₃ ^ 2 * h3

/-- Computes `reflLine` of one of the lines of the table. -/
macro "line_tac" u:ident r:ident : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := reflect_eigenvalues $u $r
  funext i; fin_cases i <;> first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6))

/-- **The eigenvalues carried by the reflected collections**, in the order of `rA`, …, `rPlus`. -/
theorem reflLine_A (u r : ℝ) : reflLine (lnA u r) =
    ![eta r 0, xi u 2, xi u 1, eta r 1, xi u 0, eta r 2] := by line_tac u r
theorem reflLine_A1 (u r : ℝ) : reflLine (lnA1 u r) =
    ![eta r 0, xi u 2, xi u 1, xi u 0, eta r 1, eta r 2] := by line_tac u r
theorem reflLine_A2 (u r : ℝ) : reflLine (lnA2 u r) =
    ![eta r 0, xi u 1, xi u 2, xi u 0, eta r 2, eta r 1] := by line_tac u r
theorem reflLine_Minus (u r : ℝ) : reflLine (lnMinus u r) =
    ![eta r 0, xi u 1, xi u 2, eta r 2, xi u 0, eta r 1] := by line_tac u r
theorem reflLine_C (u r : ℝ) : reflLine (lnC u r) =
    ![eta r 0, xi u 2, xi u 1, eta r 1, eta r 2, xi u 0] := by line_tac u r
theorem reflLine_C' (u r : ℝ) : reflLine (lnC' u r) =
    ![eta r 0, xi u 1, xi u 2, eta r 2, eta r 1, xi u 0] := by line_tac u r
theorem reflLine_B (u r : ℝ) : reflLine (lnB u r) =
    ![xi u 2, eta r 0, xi u 1, eta r 1, eta r 2, xi u 0] := by line_tac u r
theorem reflLine_B1 (u r : ℝ) : reflLine (lnB1 u r) =
    ![xi u 2, xi u 1, eta r 0, eta r 1, eta r 2, xi u 0] := by line_tac u r
theorem reflLine_B2 (u r : ℝ) : reflLine (lnB2 u r) =
    ![xi u 1, xi u 2, eta r 0, eta r 2, eta r 1, xi u 0] := by line_tac u r
theorem reflLine_Plus (u r : ℝ) : reflLine (lnPlus u r) =
    ![xi u 1, eta r 0, xi u 2, eta r 2, eta r 1, xi u 0] := by line_tac u r

end Slopes

end K3Atoms.Rays.BlowupPoint
