/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory
public import CubicBlowupAtoms.BlowupPointSlopes

/-!
# General centres: the point blow-up on all admissible rays in `(0, π/3)`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Table
`gc:tab:blp-rays` (the decompositions of the point blow-up on admissible rays in `(0, π/3)`) and
Corollary `gc:cor:blp` (the point blow-up on all admissible rays in `(0, π/3)`), beyond
arXiv:2608.12191. The table has sixteen rows (four ranges of `β`, four intervals of `θ` each) and
ten distinct decompositions of six exceptional objects around `π^*A_X`.

All classes are ambient classes of `X̃ = Bl_p X`, with the Hirzebruch–Riemann–Roch Euler
pairing `K3Atoms.BlowupPoint.chiB` (the pairing `χ(a, b) = ∫ (3H − E) a^∨ b td` of
`H^•(Bl_p ℙ⁵)`). Notation: `a = j_*O_E(−2)`, `b = j_*O_E(−1)`, `c = j_*O_E`,
`p_k = π^*O_X(k)`, `m = O(E − H)`, `n = O(H − E)`, `F₁ = R_b a`, `G = R_m a`,
`Λ = L_O p₁` (`G`, `Λ` are the paper's `g`, `l`), `n' = L_O n`,
`F₀ = R_{p₋₁} F₁` (`K3Atoms.BlowupPoint.F0`).
The eigenvalues are `ξ_k = uζ^k`, `η_k = −rζ^k` (`u, r > 0`; the paper's `u_+`, `r_S`),
`β = arg(r + uζ)`, and the phase slope is `c_w(θ) = −Im(w e^{−iθ})/π` (`K3Atoms.NaturalSOD.slope`).

## Main definitions

* `lmut`: `[L_Y X] = [X] − χ(Y, X)[Y]`; `mutAt d k ε`: the segment `⟨d k, d (k+1)⟩` of a
  collection replaced by `⟨ε[L_{d k} d (k+1)], d k⟩` (`ε = ±1`, objects up to shift);
* the classes `ca`, `cb`, `cc`, `pm`, `p0`, `p1`, `cm`, `cn`, `omE`, `F1`, `G`, `Lam`, `nn`;
* the ten collections `dA`, `dA1`, `dA2`, `dMinus`, `dC`, `dC'`, `dB`, `dB1`, `dB2`, `dPlus`
  (left triple | right triple), and `withAX d` (the eight classes with `π^*v₁, π^*Ψv₁` of
  `π^*N(A_X)` between the triples);
* the lines `lnA`, …, `lnPlus` (the eigenvalues carried) and `slopes7 L θ` (the six slopes, with
  the slope `c₀ = 0` of the atom between the triples).

## Main results

* Class identities: `F1_eq` (`[F₁] = [a] − 3[b]`), `G_eq` (`[G] = [a] + [m]`), `Lam_eq`
  (`[Λ] = [p₁] − 6[O]`), `nn_eq` (`[n'] = [n] − 5[O]`), `omE_eq`, `cn_eq`, `cm_eq`;
  `class_identities`: `[L_b p₋₁] = [m]`, `[R_c p₁] = [n]`, `[L_c n] = [p₁]`, `[L_O c] = −[O(−E)]`,
  `[L_b F₀] = [R_m a]`, `[L_{p₋₁} F₀] = [R_b a]`, `[L_b F₁] = [a]`, `[L_m G] = [a]`,
  `[L_{O(−E)} L_O n] = +[L_O p₁]`, `[F₀] = [a] − 3[b] + [p₋₁]`.
* `unitri_*`: each of the ten collections has upper unitriangular Gram matrix
  `χ(Eᵢ, Eⱼ)` (`χ(Eⱼ, Eᵢ) = 0` for `i < j`, `χ(Eᵢ, Eᵢ) = 1`); `semiorth_*`: with
  `π^*v₁, π^*Ψv₁` (which span `3π^*A₂`, of finite index in `π^*N(A_X)`) between the triples,
  the eight classes are block upper triangular (`χ(π^*A_X, left) = 0`, `χ(right, π^*A_X) = 0`).
* `span_left_*`, `span_right_*`, `spans_det`: the left triples are unimodular integral
  recombinations of `(a, b, p₋₁)`, the right triples of `(O, p₁, c)`.
* `mut_*`: each row of the table arises from the previous one by the mutation at the tie
  (`[B′_{u₁}] = ±([B_{u₁}] − χ(B_{u₂}, B_{u₁})[B_{u₂}])`).
* Slopes: `pi_mul_slope_diff` (the six slope differences as `N sin(φ − θ)`), `tie_lt` (the
  strict comparisons on `(0, π/3)`), `signs` (`0` between the triples), `strictMono_*` (the
  strict order of the six slopes for each decomposition, under the inequalities on `θ` that
  define its interval), `table_range1` … `table_range4` (the sixteen rows).

## Implementation notes

As in `CubicBlowupAtoms.BlowupPointKTheory`, classes of objects enter through their defining
triangles (as identities of Chern characters); that the classes are those of the objects, and the
categorical mutation lemma, are not formalized. The objects are given up to shift, so a mutation may
change the sign of a class (`ε = −1` only for `L_O c = O(−E)[1]`).

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Conjecture `conj:selection-rule`.
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.BlowupPointRays

open K3Atoms.BlowupPoint K3Atoms.BlowupPoint.BR Finset Real

/-! ### Classes -/

/-- `[L_Y X] = [X] − χ(Y, X)[Y]`, the class of the left mutation through an exceptional `Y`. -/
def lmut (Y X : BR) : BR := X - cst (chiB Y X) * Y

/-- `a = j_*O_E(−2)`. -/
def ca : BR := jO (-2)
/-- `b = j_*O_E(−1)`. -/
def cb : BR := jO (-1)
/-- `c = j_*O_E`. -/
def cc : BR := jO 0
/-- `p₋₁ = π^*O(−1)`. -/
def pm : BR := pO (-1)
/-- `O = p₀`. -/
def p0 : BR := pO 0
/-- `p₁ = π^*O(1)`. -/
def p1 : BR := pO 1
/-- `m = O(E − H)`. -/
def cm : BR := chLB (-1) 1
/-- `n = O(H − E)`. -/
def cn : BR := chLB 1 (-1)
/-- `O(−E)`. -/
def omE : BR := chLB 0 (-1)
/-- `F₁ = R_b a`. -/
def F1 : BR := rmut ca cb
/-- `G = R_m a`. -/
def G : BR := rmut ca cm
/-- `Λ = L_O p₁ = π^*L_O O_X(1)`. -/
def Lam : BR := lmut p0 p1
/-- `n' = L_O n`. -/
def nn : BR := lmut p0 cn

/-- The simp set evaluating `χ` on combinations of line bundles. -/
theorem chi_line (a b a' b' : ℚ) :
    chiB (chLB a b) (chLB a' b') = Pchi (a' - a) - binom4 (b' - b) := by
  rw [chiB_chLB, gchi]

/-- **`χ(b, a) = 0`, `χ(a, b) = 3`, `χ(a, m) = −1`, `χ(O, p₁) = 6`, `χ(O, n) = 5`,
`χ(O, c) = 1`.** -/
theorem chi_values : chiB ca cb = 3 ∧ chiB ca cm = -1 ∧ chiB p0 p1 = 6 ∧ chiB p0 cn = 5 ∧
    chiB p0 cc = 1 ∧ chiB cb ca = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ca, cb, cc, cm, cn, p0, p1, jO, pO, gchi, Pchi, binom4]

/-- **`[F₁] = [a] − 3[b]`.** With the next six theorems: `[G] = [a] + [m] = [a] + [b] + [p₋₁]`,
`[Λ] = [p₁] − 6[O]`, `[n'] = [n] − 5[O]`, `[O(−E)] = [O] − [c]`, `[n] = [p₁] − [c]`,
`[m] = [p₋₁] + [b]`. -/
theorem F1_eq : F1 = ca - cst 3 * cb := by
  rw [F1, rmut, chi_values.1]

theorem G_eq : G = ca + cm := by
  rw [G, rmut, chi_values.2.1]; ext <;> simp [cst]

theorem Lam_eq : Lam = p1 - cst 6 * p0 := by
  rw [Lam, lmut, chi_values.2.2.1]

theorem nn_eq : nn = cn - cst 5 * p0 := by
  rw [nn, lmut, chi_values.2.2.2.1]

theorem omE_eq : omE = p0 - cc := by
  simp only [omE, p0, cc, pO, jO, chLB_eq]; ext <;> simp

theorem cn_eq : cn = p1 - cc := by
  rw [p1, cc, pO_one_eq, cn]; ring

theorem cm_eq : cm = pm + cb := chLB_E_sub_H

theorem G_eq' : G = ca + cb + pm := by rw [G_eq, cm_eq]; ring

/-- `χ` on the auxiliary classes, in closed form. -/
theorem chi_simps :
    chiB cb pm = -1 ∧ chiB cc cn = -1 ∧ chiB p1 cc = 1 ∧ chiB pm F0 = 1 ∧ chiB cb F1 = -3 ∧
    chiB cm G = 1 ∧ chiB cb F0 = -4 ∧ chiB omE nn = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [F1_eq, G_eq, nn_eq, F0, ca, cb, cc, cm, cn, p0, p1, pm, omE, jO, pO, gchi,
      Pchi, binom4]

/-- **The class identities of the mutations in the Corollary** (with
`[L_Y X] = [X] − χ(Y, X)[Y]`, `[R_Y X] = [X] − χ(X, Y)[Y]`): `[L_b p₋₁] = [m]`, `[R_c p₁] = [n]`,
`[L_c n] = [p₁]`, `[L_O c] = −[O(−E)]`, `[L_b F₀] = [R_m a] = [G]`, `[L_{p₋₁} F₀] = [R_b a] = [F₁]`,
`[L_b F₁] = [a]`, `[L_m G] = [a]`, `[L_{O(−E)} L_O n] = +[L_O p₁] = [Λ]` (sign `+`), and
`[F₀] = [a] − 3[b] + [p₋₁]`.

Follow-on paper: `gc:cor:blp` (proof) -/
theorem class_identities :
    lmut cb pm = cm ∧ rmut p1 cc = cn ∧ lmut cc cn = p1 ∧ lmut p0 cc = -omE ∧
    lmut cb F0 = G ∧ lmut pm F0 = F1 ∧ lmut cb F1 = ca ∧ lmut cm G = ca ∧ lmut omE nn = Lam ∧
    F0 = ca - cst 3 * cb + pm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := chi_simps
  have h9 := chi_values.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lmut, h1, cm_eq]; ext <;> simp [cst]
  · rw [rmut, h3, cn_eq]; ext <;> simp [cst]
  · rw [lmut, h2, cn_eq]; ext <;> simp [cst]
  · rw [lmut, h9, omE_eq]; ext <;> simp [cst]
  · rw [lmut, h7, G_eq', F0]; simp only [ca, cb, pm]; ext <;> simp [cst] <;> ring
  · rw [lmut, h4, F1_eq, F0]; simp only [ca, cb, pm]; ext <;> simp [cst] <;> ring
  · rw [lmut, h5, F1_eq]; ext <;> simp [cst]
  · rw [lmut, h6, G_eq]; ext <;> simp [cst]
  · rw [lmut, h8, nn_eq, Lam_eq, omE_eq, cn_eq]; ext <;> simp [cst] <;> ring
  · rw [F0]; simp only [ca, cb, pm]; ring

/-! ### The ten collections -/

/-- `D^A = ⟨b, p₋₁, F₀ | O, p₁, c⟩`. -/
def dA : Fin 6 → BR := ![cb, pm, F0, p0, p1, cc]
/-- `⟨b, F₁, p₋₁ | O, p₁, c⟩`. -/
def dA1 : Fin 6 → BR := ![cb, F1, pm, p0, p1, cc]
/-- `⟨a, b, p₋₁ | Λ, O, c⟩`. -/
def dA2 : Fin 6 → BR := ![ca, cb, pm, Lam, p0, cc]
/-- `D^− = ⟨a, m, b | Λ, O, c⟩`. -/
def dMinus : Fin 6 → BR := ![ca, cm, cb, Lam, p0, cc]
/-- `D^C = ⟨m, b, F₀ | O, p₁, c⟩`. -/
def dC : Fin 6 → BR := ![cm, cb, F0, p0, p1, cc]
/-- `D^{C'} = ⟨m, G, b | Λ, O, c⟩`. -/
def dC' : Fin 6 → BR := ![cm, G, cb, Lam, p0, cc]
/-- `D^B = ⟨m, b, F₀ | O, c, n⟩`. -/
def dB : Fin 6 → BR := ![cm, cb, F0, p0, cc, cn]
/-- `⟨m, b, F₀ | O(−E), O, n⟩`. -/
def dB1 : Fin 6 → BR := ![cm, cb, F0, omE, p0, cn]
/-- `⟨m, G, b | O(−E), n', O⟩`. -/
def dB2 : Fin 6 → BR := ![cm, G, cb, omE, nn, p0]
/-- `D^+ = ⟨m, G, b | Λ, O(−E), O⟩`. -/
def dPlus : Fin 6 → BR := ![cm, G, cb, Lam, omE, p0]

/-- Upper unitriangular Gram matrix `χ(Eᵢ, Eⱼ)`: `χ(Eⱼ, Eᵢ) = 0` for `i < j` and `χ(Eᵢ, Eᵢ) = 1`. -/
def Unitri (d : Fin 6 → BR) : Prop :=
  (∀ i j : Fin 6, i < j → chiB (d j) (d i) = 0) ∧ ∀ i, chiB (d i) (d i) = 1

/-- The eight classes `left triple, π^*v₁, π^*Ψv₁, right triple`. -/
def withAX (d : Fin 6 → BR) : Fin 8 → BR := ![d 0, d 1, d 2, pv v1, pv w1, d 3, d 4, d 5]

/-- Block upper triangular with `π^*N(A_X)` (positions `3, 4`) between the triples. -/
def SemiorthAX (d : Fin 6 → BR) : Prop :=
  ∀ i j : Fin 8, i < j → ¬(i = 3 ∧ j = 4) → chiB (withAX d j) (withAX d i) = 0

/-- Rewrites the auxiliary classes to combinations of line bundles. -/
theorem aux_closed : F1 = ca - cst 3 * cb ∧ G = ca + cm ∧ Lam = p1 - cst 6 * p0 ∧
    nn = cn - cst 5 * p0 := ⟨F1_eq, G_eq, Lam_eq, nn_eq⟩

section Gram
open Lean Elab Tactic in
/-- Evaluates a `χ` entry of one of the collections. -/
macro "chi_eval" : tactic => `(tactic|
  norm_num [F1_eq, G_eq, Lam_eq, nn_eq, F0, ca, cb, cc, cm, cn, p0, p1, pm, omE, jO, pO, pv, v1,
    w1, Fin.sum_univ_five, gchi, Pchi, binom4])

/-- Proves `Unitri d` for an explicit collection. -/
macro "unitri_tac" d:ident : tactic => `(tactic| (
  refine ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert h; decide) | (simp only [$d:ident]; chi_eval)
  · fin_cases i <;> (simp only [$d:ident]; chi_eval)))

/-- Proves `SemiorthAX d` for an explicit collection. -/
macro "semiorth_tac" d:ident : tactic => `(tactic| (
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert h1; decide)
    | (exfalso; exact h2 ⟨rfl, rfl⟩)
    | (simp only [withAX, $d:ident]; chi_eval)))

/-- **Upper unitriangular Gram matrices** of the ten collections of the table.

Follow-on paper: `gc:tab:blp-rays` -/
theorem unitri_A : Unitri dA := by unitri_tac dA
theorem unitri_A1 : Unitri dA1 := by unitri_tac dA1
theorem unitri_A2 : Unitri dA2 := by unitri_tac dA2
theorem unitri_Minus : Unitri dMinus := by unitri_tac dMinus
theorem unitri_C : Unitri dC := by unitri_tac dC
theorem unitri_C' : Unitri dC' := by unitri_tac dC'
theorem unitri_B : Unitri dB := by unitri_tac dB
theorem unitri_B1 : Unitri dB1 := by unitri_tac dB1
theorem unitri_B2 : Unitri dB2 := by unitri_tac dB2
theorem unitri_Plus : Unitri dPlus := by unitri_tac dPlus

/-- **Semiorthogonality with `π^*N(A_X)` between the triples**, for the ten collections:
`χ(π^*v, Eᵢ) = 0` for the left triple and `χ(Eᵢ, π^*v) = 0` for the right triple,
`v ∈ {v₁, Ψv₁}`, besides the unitriangularity.

Follow-on paper: `gc:tab:blp-rays` -/
theorem semiorth_A : SemiorthAX dA := by semiorth_tac dA
theorem semiorth_A1 : SemiorthAX dA1 := by semiorth_tac dA1
theorem semiorth_A2 : SemiorthAX dA2 := by semiorth_tac dA2
theorem semiorth_Minus : SemiorthAX dMinus := by semiorth_tac dMinus
theorem semiorth_C : SemiorthAX dC := by semiorth_tac dC
theorem semiorth_C' : SemiorthAX dC' := by semiorth_tac dC'
theorem semiorth_B : SemiorthAX dB := by semiorth_tac dB
theorem semiorth_B1 : SemiorthAX dB1 := by semiorth_tac dB1
theorem semiorth_B2 : SemiorthAX dB2 := by semiorth_tac dB2
theorem semiorth_Plus : SemiorthAX dPlus := by semiorth_tac dPlus

end Gram

/-! ### The spans of the triples -/

/-- `ℓ i = Σⱼ Mᵢⱼ eⱼ` with an integer matrix `M`. -/
def IntComb (ℓ e : Fin 3 → BR) (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ i, ℓ i = ∑ j, cst (M i j) * e j

/-- `(a, b, p₋₁)`. -/
def leftStd : Fin 3 → BR := ![ca, cb, pm]
/-- `(O, p₁, c)`. -/
def rightStd : Fin 3 → BR := ![p0, p1, cc]

/-- The left triple of a collection. -/
def leftOf (d : Fin 6 → BR) : Fin 3 → BR := ![d 0, d 1, d 2]
/-- The right triple of a collection. -/
def rightOf (d : Fin 6 → BR) : Fin 3 → BR := ![d 3, d 4, d 5]

open Lean Elab Tactic in
/-- Checks one `IntComb` statement. -/
macro "span_tac" : tactic => `(tactic| (
  have hF0 := class_identities.2.2.2.2.2.2.2.2.2
  intro i; fin_cases i <;>
    simp [leftOf, rightOf, leftStd, rightStd, dA, dA1, dA2, dMinus, dC, dC', dB, dB1, dB2,
      dPlus, Fin.sum_univ_three, F1_eq, G_eq', Lam_eq, nn_eq, omE_eq, cn_eq, cm_eq, hF0] <;>
    ext <;> simp [cst] <;> ring))

/-- **The triples span the lattices of `(a, b, p₋₁)` and `(O, p₁, c)`:** each left triple is
`M · (a, b, p₋₁)` and each right triple `M' · (O, p₁, c)` with `det M, det M' = ±1`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem span_left_A : IntComb (leftOf dA) leftStd
    !![0, 1, 0; 0, 0, 1; 1, -3, 1] := by span_tac
theorem span_left_A1 : IntComb (leftOf dA1) leftStd
    !![0, 1, 0; 1, -3, 0; 0, 0, 1] := by span_tac
theorem span_left_A2 : IntComb (leftOf dA2) leftStd
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by span_tac
theorem span_left_Minus : IntComb (leftOf dMinus) leftStd
    !![1, 0, 0; 0, 1, 1; 0, 1, 0] := by span_tac
theorem span_left_C : IntComb (leftOf dC) leftStd
    !![0, 1, 1; 0, 1, 0; 1, -3, 1] := by span_tac
theorem span_left_C' : IntComb (leftOf dC') leftStd
    !![0, 1, 1; 1, 1, 1; 0, 1, 0] := by span_tac
theorem span_left_B : IntComb (leftOf dB) leftStd
    !![0, 1, 1; 0, 1, 0; 1, -3, 1] := by span_tac
theorem span_left_B1 : IntComb (leftOf dB1) leftStd
    !![0, 1, 1; 0, 1, 0; 1, -3, 1] := by span_tac
theorem span_left_B2 : IntComb (leftOf dB2) leftStd
    !![0, 1, 1; 1, 1, 1; 0, 1, 0] := by span_tac
theorem span_left_Plus : IntComb (leftOf dPlus) leftStd
    !![0, 1, 1; 1, 1, 1; 0, 1, 0] := by span_tac
theorem span_right_A : IntComb (rightOf dA) rightStd
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by span_tac
theorem span_right_A1 : IntComb (rightOf dA1) rightStd
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by span_tac
theorem span_right_A2 : IntComb (rightOf dA2) rightStd
    !![-6, 1, 0; 1, 0, 0; 0, 0, 1] := by span_tac
theorem span_right_Minus : IntComb (rightOf dMinus) rightStd
    !![-6, 1, 0; 1, 0, 0; 0, 0, 1] := by span_tac
theorem span_right_C : IntComb (rightOf dC) rightStd
    !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by span_tac
theorem span_right_C' : IntComb (rightOf dC') rightStd
    !![-6, 1, 0; 1, 0, 0; 0, 0, 1] := by span_tac
theorem span_right_B : IntComb (rightOf dB) rightStd
    !![1, 0, 0; 0, 0, 1; 0, 1, -1] := by span_tac
theorem span_right_B1 : IntComb (rightOf dB1) rightStd
    !![1, 0, -1; 1, 0, 0; 0, 1, -1] := by span_tac
theorem span_right_B2 : IntComb (rightOf dB2) rightStd
    !![1, 0, -1; -5, 1, -1; 1, 0, 0] := by span_tac
theorem span_right_Plus : IntComb (rightOf dPlus) rightStd
    !![-6, 1, 0; 1, 0, -1; 1, 0, 0] := by span_tac

/-- The determinants of the matrices in `span_left_*`, `span_right_*` are `±1`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem spans_det :
    (!![0, 1, 0; 0, 0, 1; 1, -3, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
    (!![0, 1, 0; 1, -3, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![1, 0, 0; 0, 1, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![0, 1, 1; 0, 1, 0; 1, -3, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![0, 1, 1; 1, 1, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
    (!![-6, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![1, 0, 0; 0, 0, 1; 0, 1, -1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![1, 0, -1; 1, 0, 0; 0, 1, -1] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 ∧
    (!![1, 0, -1; -5, 1, -1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
    (!![-6, 1, 0; 1, 0, -1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = -1 := by
  simp only [Matrix.det_fin_three]; decide

/-! ### The rows of the table as mutations -/

/-- The segment `⟨d k, d (k+1)⟩` replaced by `⟨ε[L_{d k} d (k+1)], d k⟩` (`k ≤ 4`). -/
def mutAt (d : Fin 6 → BR) (k : Fin 6) (ε : ℚ) : Fin 6 → BR :=
  Function.update (Function.update d k (cst ε * lmut (d k) (d (k + 1)))) (k + 1) (d k)

section Mut

theorem one_mul' (x : BR) : cst 1 * x = x := by ext <;> simp [cst]
theorem neg_one_mul' (x : BR) : cst (-1) * x = -x := by ext <;> simp [cst]

open Lean Elab Tactic in
/-- Compares two explicit collections entrywise after the mutations. -/
macro "mut_tac" : tactic => `(tactic| (
  obtain ⟨i1, -, i3, i4, i5, i6, i7, i8, i9, -⟩ := class_identities
  have l1 : lmut p0 p1 = Lam := rfl
  have l2 : lmut p0 cn = nn := rfl
  funext i; fin_cases i <;>
    simp [mutAt, Function.update, dA, dA1, dA2, dMinus, dC, dC', dB, dB1, dB2, dPlus,
      one_mul', neg_one_mul', i1, i3, i4, i5, i6, i7, i8, i9, l1, l2]))

/-- **Each row of the table from the previous one** (ties in increasing `θ`; positions `k, k+1`
carry `u₂, u₁` before the tie): `D^A → ⟨b, F₁, p₋₁ | …⟩` at `β` (pair `(η₀, ξ₁)`);
`→ ⟨a, b, p₋₁ | Λ, O, c⟩` at `π/6` (pairs `(η₀, η₂)`, `(ξ₂, ξ₀)`); `→ D^−` at `π/3 − β`
(pair `(ξ₁, η₂)`); `D^A → D^C` at `π/3 − β`; `D^C → D^{C'}` at `π/6`; `D^{C'} → D^−` at `β`;
`D^B → D^C` at `β − π/3` (pair `(ξ₂, η₁)`); `D^{C'} → D^+` at `2π/3 − β` (pair `(η₁, ξ₀)`,
`ε = −1`); `D^B → ⟨m, b, F₀ | O(−E), O, n⟩` at `2π/3 − β` (`ε = −1`);
`→ ⟨m, G, b | O(−E), n', O⟩` at `π/6`; `→ D^+` at `β − π/3`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem mut_A_A1 : mutAt dA 1 1 = dA1 := by mut_tac
theorem mut_A1_A2 : mutAt (mutAt dA1 0 1) 3 1 = dA2 := by mut_tac
theorem mut_A2_Minus : mutAt dA2 1 1 = dMinus := by mut_tac
theorem mut_A_C : mutAt dA 0 1 = dC := by mut_tac
theorem mut_C_C' : mutAt (mutAt dC 1 1) 3 1 = dC' := by mut_tac
theorem mut_C'_Minus : mutAt dC' 0 1 = dMinus := by mut_tac
theorem mut_B_C : mutAt dB 4 1 = dC := by mut_tac
theorem mut_C'_Plus : mutAt dC' 4 (-1) = dPlus := by mut_tac
theorem mut_B_B1 : mutAt dB 3 (-1) = dB1 := by mut_tac
theorem mut_B1_B2 : mutAt (mutAt dB1 1 1) 4 1 = dB2 := by mut_tac
theorem mut_B2_Plus : mutAt dB2 3 1 = dPlus := by mut_tac

end Mut

/-! ### The slopes -/

local notation "ζ₃" => NaturalSOD.zeta3

/-- The lines carried by a collection, in its order (left triple | right triple). -/
noncomputable def lnA (u r : ℝ) : Fin 6 → ℂ := ![eta r 2, xi u 1, eta r 0, xi u 0, xi u 2, eta r 1]
noncomputable def lnA1 (u r : ℝ) : Fin 6 → ℂ :=
  ![eta r 2, eta r 0, xi u 1, xi u 0, xi u 2, eta r 1]
noncomputable def lnA2 (u r : ℝ) : Fin 6 → ℂ :=
  ![eta r 0, eta r 2, xi u 1, xi u 2, xi u 0, eta r 1]
noncomputable def lnMinus (u r : ℝ) : Fin 6 → ℂ :=
  ![eta r 0, xi u 1, eta r 2, xi u 2, xi u 0, eta r 1]
noncomputable def lnC (u r : ℝ) : Fin 6 → ℂ := ![xi u 1, eta r 2, eta r 0, xi u 0, xi u 2, eta r 1]
noncomputable def lnC' (u r : ℝ) : Fin 6 → ℂ :=
  ![xi u 1, eta r 0, eta r 2, xi u 2, xi u 0, eta r 1]
noncomputable def lnB (u r : ℝ) : Fin 6 → ℂ := ![xi u 1, eta r 2, eta r 0, xi u 0, eta r 1, xi u 2]
noncomputable def lnB1 (u r : ℝ) : Fin 6 → ℂ :=
  ![xi u 1, eta r 2, eta r 0, eta r 1, xi u 0, xi u 2]
noncomputable def lnB2 (u r : ℝ) : Fin 6 → ℂ :=
  ![xi u 1, eta r 0, eta r 2, eta r 1, xi u 2, xi u 0]
noncomputable def lnPlus (u r : ℝ) : Fin 6 → ℂ :=
  ![xi u 1, eta r 0, eta r 2, xi u 2, eta r 1, xi u 0]

/-- The seven slopes `c_{L₀}, c_{L₁}, c_{L₂}, c₀ = 0, c_{L₃}, c_{L₄}, c_{L₅}` at `θ`. -/
noncomputable def slopes7 (L : Fin 6 → ℂ) (θ : ℝ) : Fin 7 → ℝ :=
  ![NaturalSOD.slope θ (L 0), NaturalSOD.slope θ (L 1), NaturalSOD.slope θ (L 2),
    NaturalSOD.slope θ 0, NaturalSOD.slope θ (L 3), NaturalSOD.slope θ (L 4),
    NaturalSOD.slope θ (L 5)]

/-- **The slope differences** (`N = ‖r + uζ‖`): `π(c_{ξ₁} − c_{η₂}) = N sin(π/3 − β − θ)`,
`π(c_{η₀} − c_{ξ₁}) = N sin(β − θ)`, `π(c_{η₁} − c_{ξ₂}) = N sin(θ − (β − π/3))`,
`π(c_{η₁} − c_{ξ₀}) = N sin(2π/3 − β − θ)`, `π(c_{η₀} − c_{η₂}) = √3 r sin(π/6 − θ)`,
`π(c_{ξ₂} − c_{ξ₀}) = √3 u sin(π/6 − θ)`; and `πc_{η₀} = −r sin θ`, `πc_{ξ₁} = −u sin(θ + π/3)`,
`πc_{η₂} = −r sin(π/3 − θ)`, `πc_{ξ₀} = u sin θ`, `πc_{ξ₂} = u sin(π/3 − θ)`,
`πc_{η₁} = r sin(θ + π/3)`. -/
theorem pi_mul_slope_diff {u r : ℝ} (hu : 0 < u) (θ : ℝ) :
    π * NaturalSOD.slope θ (xi u 1) - π * NaturalSOD.slope θ (eta r 2) =
      ‖(r : ℂ) + u * ζ₃‖ * Real.sin (π / 3 - beta u r - θ) ∧
    π * NaturalSOD.slope θ (eta r 0) - π * NaturalSOD.slope θ (xi u 1) =
      ‖(r : ℂ) + u * ζ₃‖ * Real.sin (beta u r - θ) ∧
    π * NaturalSOD.slope θ (eta r 1) - π * NaturalSOD.slope θ (xi u 2) =
      ‖(r : ℂ) + u * ζ₃‖ * Real.sin (θ - (beta u r - π / 3)) ∧
    π * NaturalSOD.slope θ (eta r 1) - π * NaturalSOD.slope θ (xi u 0) =
      ‖(r : ℂ) + u * ζ₃‖ * Real.sin (2 * π / 3 - beta u r - θ) ∧
    π * NaturalSOD.slope θ (eta r 0) - π * NaturalSOD.slope θ (eta r 2) =
      √3 * r * Real.sin (π / 6 - θ) ∧
    π * NaturalSOD.slope θ (xi u 2) - π * NaturalSOD.slope θ (xi u 0) =
      √3 * u * Real.sin (π / 6 - θ) ∧
    π * NaturalSOD.slope θ (eta r 0) = -r * Real.sin θ ∧
    π * NaturalSOD.slope θ (xi u 1) = -u * Real.sin (θ + π / 3) ∧
    π * NaturalSOD.slope θ (eta r 2) = -r * Real.sin (π / 3 - θ) ∧
    π * NaturalSOD.slope θ (xi u 0) = u * Real.sin θ ∧
    π * NaturalSOD.slope θ (xi u 2) = u * Real.sin (π / 3 - θ) ∧
    π * NaturalSOD.slope θ (eta r 1) = r * Real.sin (θ + π / 3) := by
  set N := ‖(r : ℂ) + u * ζ₃‖
  set b := beta u r
  obtain ⟨x0, x1, x2⟩ := xi_eq u
  obtain ⟨e0, e1, e2⟩ := eta_eq r
  obtain ⟨s1, c1, s2, c2⟩ := norm_sin_cos_shift (r := r) hu
  have hc := norm_mul_cos_beta (r := r) hu
  have hs := norm_mul_sin_beta (r := r) hu
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [pi_mul_slope, x0, x1, x2, e0, e1, e2]
  have e6 : Real.sin (π / 6 - θ) = 1 / 2 * Real.cos θ - √3 / 2 * Real.sin θ := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have e3 : Real.sin (π / 3 - θ) = √3 / 2 * Real.cos θ - 1 / 2 * Real.sin θ := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have e3' : Real.sin (θ + π / 3) = 1 / 2 * Real.sin θ + √3 / 2 * Real.cos θ := by
    rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show π / 3 - b - θ = (π / 3 - b) - θ by ring, Real.sin_sub, mul_sub, ← mul_assoc,
      ← mul_assoc, s1, c1]; ring
  · rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, hs, hc]; ring
  · rw [show θ - (b - π / 3) = (π / 3 - b) + θ by ring, Real.sin_add, mul_add, ← mul_assoc,
      ← mul_assoc, s1, c1]; ring
  · rw [show 2 * π / 3 - b - θ = (2 * π / 3 - b) - θ by ring, Real.sin_sub, mul_sub,
      ← mul_assoc, ← mul_assoc, s2, c2]; ring
  · rw [e6]; linear_combination (r * Real.sin θ / 2) * h3
  · rw [e6]; linear_combination (u * Real.sin θ / 2) * h3
  · ring
  · rw [e3']; ring
  · rw [e3]; ring
  · ring
  · rw [e3]; ring
  · rw [e3']; ring

/-- `x < y ⟺ π x < π y`. -/
theorem lt_iff_pi_mul {x y : ℝ} : x < y ↔ π * x < π * y :=
  (mul_lt_mul_iff_of_pos_left Real.pi_pos).symm

/-- `N sin(φ − θ)` has the sign of `φ − θ` on `(−π, π)`. -/
theorem sin_sign {N x : ℝ} (hN : 0 < N) (h1 : -π < x) (h2 : x < π) :
    (0 < N * Real.sin x ↔ 0 < x) ∧ (N * Real.sin x < 0 ↔ x < 0) := by
  constructor
  · rw [mul_pos_iff_of_pos_left hN]; exact sin_pos_iff_of_mem h1 h2
  · constructor
    · intro h
      by_contra hx
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp hx) h2.le
      nlinarith [mul_nonneg hN.le this]
    · intro hx
      exact mul_neg_of_pos_of_neg hN (Real.sin_neg_of_neg_of_neg_pi_lt hx h1)

/-- **The strict slope comparisons on `0 < θ < π/3`**, one for each tie in `(0, π/3)`:
`c_{η₂} < c_{ξ₁} ⟺ θ < π/3 − β`, `c_{ξ₁} < c_{η₂} ⟺ θ > π/3 − β`; `c_{ξ₁} < c_{η₀} ⟺ θ < β`,
`c_{η₀} < c_{ξ₁} ⟺ θ > β`; `c_{ξ₂} < c_{η₁} ⟺ θ > β − π/3`, `c_{η₁} < c_{ξ₂} ⟺ θ < β − π/3`;
`c_{ξ₀} < c_{η₁} ⟺ θ < 2π/3 − β`, `c_{η₁} < c_{ξ₀} ⟺ θ > 2π/3 − β`;
`c_{η₂} < c_{η₀} ⟺ θ < π/6`, `c_{η₀} < c_{η₂} ⟺ θ > π/6`; `c_{ξ₀} < c_{ξ₂} ⟺ θ < π/6`,
`c_{ξ₂} < c_{ξ₀} ⟺ θ > π/6`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem tie_lt {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 3) :
    (NaturalSOD.slope θ (eta r 2) < NaturalSOD.slope θ (xi u 1) ↔ θ < π / 3 - beta u r) ∧
    (NaturalSOD.slope θ (xi u 1) < NaturalSOD.slope θ (eta r 2) ↔ π / 3 - beta u r < θ) ∧
    (NaturalSOD.slope θ (xi u 1) < NaturalSOD.slope θ (eta r 0) ↔ θ < beta u r) ∧
    (NaturalSOD.slope θ (eta r 0) < NaturalSOD.slope θ (xi u 1) ↔ beta u r < θ) ∧
    (NaturalSOD.slope θ (xi u 2) < NaturalSOD.slope θ (eta r 1) ↔ beta u r - π / 3 < θ) ∧
    (NaturalSOD.slope θ (eta r 1) < NaturalSOD.slope θ (xi u 2) ↔ θ < beta u r - π / 3) ∧
    (NaturalSOD.slope θ (xi u 0) < NaturalSOD.slope θ (eta r 1) ↔ θ < 2 * π / 3 - beta u r) ∧
    (NaturalSOD.slope θ (eta r 1) < NaturalSOD.slope θ (xi u 0) ↔ 2 * π / 3 - beta u r < θ) ∧
    (NaturalSOD.slope θ (eta r 2) < NaturalSOD.slope θ (eta r 0) ↔ θ < π / 6) ∧ (NaturalSOD.slope θ (eta r 0) < NaturalSOD.slope θ (eta r 2) ↔ π / 6 < θ) ∧
    (NaturalSOD.slope θ (xi u 0) < NaturalSOD.slope θ (xi u 2) ↔ θ < π / 6) ∧ (NaturalSOD.slope θ (xi u 2) < NaturalSOD.slope θ (xi u 0) ↔ π / 6 < θ) := by
  set b := beta u r
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := pi_mul_slope_diff (r := r) hu θ
  have hN := norm_pos' (r := r) hu
  have hb0 := beta_pos (r := r) hu
  have hb1 := beta_lt hu hr
  have hπ := Real.pi_pos
  have h3 : 0 < √3 * r := by positivity
  have h3' : 0 < √3 * u := by positivity
  set N := ‖(r : ℂ) + u * ζ₃‖
  have key : ∀ x y : ℂ, ∀ M φ : ℝ, 0 < M → -π < φ → φ < π →
      π * NaturalSOD.slope θ y - π * NaturalSOD.slope θ x = M * Real.sin φ →
      (NaturalSOD.slope θ x < NaturalSOD.slope θ y ↔ 0 < φ) ∧ (NaturalSOD.slope θ y < NaturalSOD.slope θ x ↔ φ < 0) := by
    intro x y M φ hM h1 h2 h
    obtain ⟨s1, s2⟩ := sin_sign hM h1 h2
    have e1 : NaturalSOD.slope θ x < NaturalSOD.slope θ y ↔
        π * NaturalSOD.slope θ x < π * NaturalSOD.slope θ y := lt_iff_pi_mul
    have e2 : NaturalSOD.slope θ y < NaturalSOD.slope θ x ↔
        π * NaturalSOD.slope θ y < π * NaturalSOD.slope θ x := lt_iff_pi_mul
    rw [e1, e2, ← s1, ← s2, ← h]
    constructor <;> constructor <;> intro <;> linarith
  obtain ⟨k1, k2⟩ := key _ _ N (π / 3 - b - θ) hN (by linarith) (by linarith) d1
  obtain ⟨k3, k4⟩ := key _ _ N (b - θ) hN (by linarith) (by linarith) d2
  obtain ⟨k5, k6⟩ := key _ _ N (θ - (b - π / 3)) hN (by linarith) (by linarith) d3
  obtain ⟨k7, k8⟩ := key _ _ N (2 * π / 3 - b - θ) hN (by linarith) (by linarith) d4
  obtain ⟨k9, k10⟩ := key _ _ _ (π / 6 - θ) h3 (by linarith) (by linarith) d5
  obtain ⟨k11, k12⟩ := key _ _ _ (π / 6 - θ) h3' (by linarith) (by linarith) d6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k1]; constructor <;> intro <;> linarith
  · rw [k2]; constructor <;> intro <;> linarith
  · rw [k3]; constructor <;> intro <;> linarith
  · rw [k4]; constructor <;> intro <;> linarith
  · rw [k5]; constructor <;> intro <;> linarith
  · rw [k6]; constructor <;> intro <;> linarith
  · rw [k7]; constructor <;> intro <;> linarith
  · rw [k8]; constructor <;> intro <;> linarith
  · rw [k9]; constructor <;> intro <;> linarith
  · rw [k10]; constructor <;> intro <;> linarith
  · rw [k11]; constructor <;> intro <;> linarith
  · rw [k12]; constructor <;> intro <;> linarith

/-- **The atom sits between the triples on `0 < θ < π/3`:** `c_{η₀}, c_{ξ₁}, c_{η₂} < 0 = c₀ <
c_{ξ₀}, c_{ξ₂}, c_{η₁}`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem signs {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 3) :
    NaturalSOD.slope θ (eta r 0) < NaturalSOD.slope θ 0 ∧ NaturalSOD.slope θ (xi u 1) < NaturalSOD.slope θ 0 ∧ NaturalSOD.slope θ (eta r 2) < NaturalSOD.slope θ 0 ∧
    NaturalSOD.slope θ 0 < NaturalSOD.slope θ (xi u 0) ∧ NaturalSOD.slope θ 0 < NaturalSOD.slope θ (xi u 2) ∧ NaturalSOD.slope θ 0 < NaturalSOD.slope θ (eta r 1) := by
  obtain ⟨-, -, -, -, -, -, f1, f2, f3, f4, f5, f6⟩ := pi_mul_slope_diff (r := r) hu θ
  have hπ := Real.pi_pos
  have p1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have p2 : 0 < Real.sin (θ + π / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 < Real.sin (π / 3 - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  simp only [NaturalSOD.slope_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [lt_iff_pi_mul, mul_zero]
  · rw [f1]; nlinarith [mul_pos hr p1]
  · rw [f2]; nlinarith [mul_pos hu p2]
  · rw [f3]; nlinarith [mul_pos hr p3]
  · rw [f4]; nlinarith [mul_pos hu p1]
  · rw [f5]; nlinarith [mul_pos hu p3]
  · rw [f6]; nlinarith [mul_pos hr p2]

/-- `StrictMono` of seven reals from the six consecutive inequalities. -/
theorem strictMono7 {f : Fin 7 → ℝ} (h0 : f 0 < f 1) (h1 : f 1 < f 2) (h2 : f 2 < f 3)
    (h3 : f 3 < f 4) (h4 : f 4 < f 5) (h5 : f 5 < f 6) : StrictMono f := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

section Rows
variable {u r θ : ℝ} (hu : 0 < u) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ < π / 3)
include hu hr hθ0 hθ1

open Lean Elab Tactic in
/-- Proves the strict order of the slopes of one collection. -/
macro "row_tac" ln:ident : tactic => `(tactic| (
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := tie_lt hu hr hθ0 hθ1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := signs hu hr hθ0 hθ1
  apply strictMono7 <;> simp only [slopes7, $ln:ident] <;>
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
  first
  | assumption
  | exact t1.2 (by linarith) | exact t2.2 (by linarith) | exact t3.2 (by linarith)
  | exact t4.2 (by linarith) | exact t5.2 (by linarith) | exact t6.2 (by linarith)
  | exact t7.2 (by linarith) | exact t8.2 (by linarith) | exact t9.2 (by linarith)
  | exact t10.2 (by linarith) | exact t11.2 (by linarith) | exact t12.2 (by linarith)))

/-- **The strict order of the six slopes, with `0` between the triples**, for each of the ten
collections, under the inequalities on `θ ∈ (0, π/3)` that define its interval.

Follow-on paper: `gc:tab:blp-rays` -/
theorem strictMono_A (h1 : θ < π / 3 - beta u r) (h2 : θ < beta u r) :
    StrictMono (slopes7 (lnA u r) θ) := by row_tac lnA
theorem strictMono_A1 (h1 : θ < π / 6) (h2 : beta u r < θ) :
    StrictMono (slopes7 (lnA1 u r) θ) := by row_tac lnA1
theorem strictMono_A2 (h1 : π / 6 < θ) (h2 : θ < π / 3 - beta u r) :
    StrictMono (slopes7 (lnA2 u r) θ) := by row_tac lnA2
theorem strictMono_Minus (h1 : beta u r < θ) (h2 : π / 3 - beta u r < θ) :
    StrictMono (slopes7 (lnMinus u r) θ) := by row_tac lnMinus
theorem strictMono_C (h1 : π / 3 - beta u r < θ) (h2 : θ < π / 6)
    (h3 : beta u r - π / 3 < θ) : StrictMono (slopes7 (lnC u r) θ) := by row_tac lnC
theorem strictMono_C' (h1 : θ < beta u r) (h2 : π / 6 < θ) (h3 : θ < 2 * π / 3 - beta u r) :
    StrictMono (slopes7 (lnC' u r) θ) := by row_tac lnC'
theorem strictMono_B (h1 : θ < 2 * π / 3 - beta u r) (h2 : θ < beta u r - π / 3) :
    StrictMono (slopes7 (lnB u r) θ) := by row_tac lnB
theorem strictMono_B1 (h1 : θ < π / 6) (h2 : 2 * π / 3 - beta u r < θ) :
    StrictMono (slopes7 (lnB1 u r) θ) := by row_tac lnB1
theorem strictMono_B2 (h1 : π / 6 < θ) (h2 : θ < beta u r - π / 3) :
    StrictMono (slopes7 (lnB2 u r) θ) := by row_tac lnB2
theorem strictMono_Plus (h1 : θ < beta u r) (h2 : π / 6 < θ) (h3 : beta u r - π / 3 < θ)
    (h4 : 2 * π / 3 - beta u r < θ) : StrictMono (slopes7 (lnPlus u r) θ) := by row_tac lnPlus

end Rows

/-- **The table, range `β < π/6`:** on `(0, β)`, `(β, π/6)`, `(π/6, π/3 − β)`, `(π/3 − β, π/3)` the
slopes of `D^A`, `⟨b, F₁, p₋₁ | O, p₁, c⟩`, `⟨a, b, p₋₁ | Λ, O, c⟩`, `D^−` are strictly increasing,
with `0` between the triples.

Follow-on paper: `gc:tab:blp-rays` -/
theorem table_range1 {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (hβ : beta u r < π / 6) :
    (∀ θ, 0 < θ → θ < beta u r → StrictMono (slopes7 (lnA u r) θ)) ∧
    (∀ θ, beta u r < θ → θ < π / 6 → StrictMono (slopes7 (lnA1 u r) θ)) ∧
    (∀ θ, π / 6 < θ → θ < π / 3 - beta u r → StrictMono (slopes7 (lnA2 u r) θ)) ∧
    (∀ θ, π / 3 - beta u r < θ → θ < π / 3 → StrictMono (slopes7 (lnMinus u r) θ)) := by
  have hb := beta_pos (r := r) hu
  have hπ := Real.pi_pos
  refine ⟨fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_⟩
  · exact strictMono_A hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_A1 hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_A2 hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_Minus hu hr (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The table, range `π/6 < β < π/3`:** on `(0, π/3 − β)`, `(π/3 − β, π/6)`, `(π/6, β)`,
`(β, π/3)`: `D^A`, `D^C`, `D^{C'}`, `D^−`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem table_range2 {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (hβ0 : π / 6 < beta u r)
    (hβ1 : beta u r < π / 3) :
    (∀ θ, 0 < θ → θ < π / 3 - beta u r → StrictMono (slopes7 (lnA u r) θ)) ∧
    (∀ θ, π / 3 - beta u r < θ → θ < π / 6 → StrictMono (slopes7 (lnC u r) θ)) ∧
    (∀ θ, π / 6 < θ → θ < beta u r → StrictMono (slopes7 (lnC' u r) θ)) ∧
    (∀ θ, beta u r < θ → θ < π / 3 → StrictMono (slopes7 (lnMinus u r) θ)) := by
  have hπ := Real.pi_pos
  refine ⟨fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_⟩
  · exact strictMono_A hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_C hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_C' hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_Minus hu hr (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The table, range `π/3 < β < π/2`:** on `(0, β − π/3)`, `(β − π/3, π/6)`, `(π/6, 2π/3 − β)`,
`(2π/3 − β, π/3)`: `D^B`, `D^C`, `D^{C'}`, `D^+`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem table_range3 {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (hβ0 : π / 3 < beta u r)
    (hβ1 : beta u r < π / 2) :
    (∀ θ, 0 < θ → θ < beta u r - π / 3 → StrictMono (slopes7 (lnB u r) θ)) ∧
    (∀ θ, beta u r - π / 3 < θ → θ < π / 6 → StrictMono (slopes7 (lnC u r) θ)) ∧
    (∀ θ, π / 6 < θ → θ < 2 * π / 3 - beta u r → StrictMono (slopes7 (lnC' u r) θ)) ∧
    (∀ θ, 2 * π / 3 - beta u r < θ → θ < π / 3 → StrictMono (slopes7 (lnPlus u r) θ)) := by
  have hπ := Real.pi_pos
  refine ⟨fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_⟩
  · exact strictMono_B hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_C hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_C' hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_Plus hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The table, range `β > π/2`** (`β < 2π/3` always): on `(0, 2π/3 − β)`, `(2π/3 − β, π/6)`,
`(π/6, β − π/3)`, `(β − π/3, π/3)`: `D^B`, `⟨m, b, F₀ | O(−E), O, n⟩`, `⟨m, G, b | O(−E), n', O⟩`,
`D^+`.

Follow-on paper: `gc:tab:blp-rays` -/
theorem table_range4 {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (hβ : π / 2 < beta u r) :
    (∀ θ, 0 < θ → θ < 2 * π / 3 - beta u r → StrictMono (slopes7 (lnB u r) θ)) ∧
    (∀ θ, 2 * π / 3 - beta u r < θ → θ < π / 6 → StrictMono (slopes7 (lnB1 u r) θ)) ∧
    (∀ θ, π / 6 < θ → θ < beta u r - π / 3 → StrictMono (slopes7 (lnB2 u r) θ)) ∧
    (∀ θ, beta u r - π / 3 < θ → θ < π / 3 → StrictMono (slopes7 (lnPlus u r) θ)) := by
  have hπ := Real.pi_pos
  have hb1 := beta_lt hu hr
  refine ⟨fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_, fun θ h1 h2 ↦ ?_⟩
  · exact strictMono_B hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_B1 hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_B2 hu hr (by linarith) (by linarith) (by linarith) (by linarith)
  · exact strictMono_Plus hu hr (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end K3Atoms.GeneralCentres.BlowupPointRays
