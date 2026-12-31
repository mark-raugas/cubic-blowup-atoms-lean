/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.CubicKTheory

/-!
# Hypothesis (G₄) for cubic fourfolds: the classes on `X`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the proof of
Hypothesis (G₄) for smooth cubic fourfolds (Lemma `lem:G4-images`, Proposition `prop:G4-bounds`,
Theorem `thm:G4`), and the class-level part of Prop. `prop:fourfold-obstruction` of
arXiv:2608.12191v4. The class statements are identities between ambient classes
`c₀ + c₁H + ⋯ + c₄H⁴` of the cubic fourfold `X ⊂ ℙ⁵` (`CubicKTheory.cls5`, `∫_X H⁴ = 3`), with the
HRR pairing `CubicKTheory.chi4`.

## Main definitions

* `lmut`, `rmut`: the classes of the mutations `L_E a = a − χ(E, a)E`, `R_E a = a − χ(a, E)E`.
* `istar`, `ishr`: `ι^* = L_O L_{O(1)} L_{O(2)}`, `ι^! = R_{O(−1)} R_{O(−2)} R_{O(−3)}`.
* `twk`: twist by `O(k)`; `Phi = ι^! ∘ (− ⊗ O(−1))`. The degree shift `𝖮 = L_O ∘ (− ⊗ O(1))` is
  `CubicKTheory.Psi4`; `Phi` inverts it on `K(Ku(X))` (`Phi_Psi4_lam1`, `Phi_Psi4_lam2`).
* `Jk k` (`J_k = Φ ι^!O(k)`), `shO k = [ι^!O(k)]`, `Kx4 = [K^x] = [ι^*O_x]`,
  `Nx4 = [N_x]`, `PiC` (`Π = R_{O(−1)} L_O L_{O(1)}`), `OC`, `ICX2`, `ICS2`.
* `Zku α x y`: the charge `Z_α(xλ₁ + yλ₂) = x(3 − i𝖸) + y(2i𝖸)`, `𝖸 = 2α² + 7/8`.

## Main results

* `istar_OL1`, `istar_OL2`: `ι^*[O_L(1)] = λ₁`, `ι^*[O_L(2)] = λ₂`.
* `shO0_eq`, `J0_eq`, `OAshO_eq`: `[ι^!O] = 3λ₂ = [O] − [Ω³(3)]`,
  `[J₀] = 3λ₁ = −[ι^*O(−1)] = [Ω²(2)] − [O(−1)]`, `[𝖮 ι^!O] = −3λ₁ − 3λ₂ = [Ω⁴(4)] − [Ω¹(1)]`
  (`lem:G4-images`(1)); `shO0_eq_istar_O3`: `[ι^!O] = [ι^*O(3)]`.
* `triangles`: `[ι^!O(1)] = 6[ι^!O] + [𝖮 ι^!O]`, `[ι^!O(2)] = 21[ι^!O] + [𝖮 ι^!O(1)]`,
  `[J₁] = 6[J₀] + [ι^!O]`, `[J₂] = 21[J₀] + [ι^!O(1)]` (`lem:G4-images`(2); the second is `𝖮`
  applied to its triangle `J₀ ⊗ S²V^* → J₂ → ι^!O(1)`).
* `Kx4_eq`, `Phi_FL`: `[K^x] = [O_x] − [N_x] = −λ₁ + λ₂`, `[ΦK^x] = 2λ₁ + λ₂`,
  `[ΦF_L] = −λ₁ − λ₂ = −[P_L]`.
* `Z_values`: `Z(J₀) = 9 − 3i𝖸`, `Z(ι^!O) = 6i𝖸`, `Z(𝖮 ι^!O) = −9 − 3i𝖸`, `Z(ΦK^x) = 6`,
  `Z(P_L) = 3 + i𝖸`.
* The phase of `K^x`, class level: `PiC_pt` (`[Π O_x] = [ΦK^x]`, `Z = +6`), `chi_Kx_O`
  (`χ(K^x, O) = χ(O_x, O) − χ(N_x, O) = 1 − 10 = −9`), `chi_Kx_FL` (`χ(K^x, F_L) = χ(O_x, F_L) = 3`,
  the rank of `F_L`), `PiC_ICS2` (`[Π I_{C/S}(2)] = [Π I_{C/X}(2)] = −[Π O_x]`, of
  charge `−6`).

## Implementation notes

Not formalized: that these are the classes of the objects (the triangles of
`lem:G4-images` are categorical). Only the ambient part of `K_num(X)` occurs.

## References

* arXiv:2608.12191v4, §`sec:cubic`.
* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839, Prop. and Def. 9.5 (`λ₁`, `λ₂`).
-/

@[expose] public section

namespace K3Atoms.G4Classes

open CubicKTheory KrzSelection Finset Complex

/-! ### Mutations and twists on ambient classes -/

/-- `[L_E a] = a − χ(E, a)E`. -/
def lmut (e a : ℕ → ℚ) : ℕ → ℚ := fun m ↦ a m - chi4 e a * e m

/-- `[R_E a] = a − χ(a, E)E`. -/
def rmut (e a : ℕ → ℚ) : ℕ → ℚ := fun m ↦ a m - chi4 a e * e m

/-- Twist by `O(k)`: `ch(E(k)) = ch(E) e^{kH}` mod `H⁵`. -/
def twk (k : ℚ) (a : ℕ → ℚ) : ℕ → ℚ :=
  cls5 (a 0) (a 1 + k * a 0) (a 2 + k * a 1 + k ^ 2 / 2 * a 0)
    (a 3 + k * a 2 + k ^ 2 / 2 * a 1 + k ^ 3 / 6 * a 0)
    (a 4 + k * a 3 + k ^ 2 / 2 * a 2 + k ^ 3 / 6 * a 1 + k ^ 4 / 24 * a 0)

theorem lmut_cls5 (e₀ e₁ e₂ e₃ e₄ a₀ a₁ a₂ a₃ a₄ : ℚ) :
    lmut (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) =
      cls5 (a₀ - chi4 (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) * e₀)
        (a₁ - chi4 (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) * e₁)
        (a₂ - chi4 (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) * e₂)
        (a₃ - chi4 (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) * e₃)
        (a₄ - chi4 (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) * e₄) := by
  funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [lmut, cls5]

theorem rmut_cls5 (e₀ e₁ e₂ e₃ e₄ a₀ a₁ a₂ a₃ a₄ : ℚ) :
    rmut (cls5 e₀ e₁ e₂ e₃ e₄) (cls5 a₀ a₁ a₂ a₃ a₄) =
      cls5 (a₀ - chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 e₀ e₁ e₂ e₃ e₄) * e₀)
        (a₁ - chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 e₀ e₁ e₂ e₃ e₄) * e₁)
        (a₂ - chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 e₀ e₁ e₂ e₃ e₄) * e₂)
        (a₃ - chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 e₀ e₁ e₂ e₃ e₄) * e₃)
        (a₄ - chi4 (cls5 a₀ a₁ a₂ a₃ a₄) (cls5 e₀ e₁ e₂ e₃ e₄) * e₄) := by
  funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [rmut, cls5]

theorem twk_cls5 (k a₀ a₁ a₂ a₃ a₄ : ℚ) :
    twk k (cls5 a₀ a₁ a₂ a₃ a₄) =
      cls5 a₀ (a₁ + k * a₀) (a₂ + k * a₁ + k ^ 2 / 2 * a₀)
        (a₃ + k * a₂ + k ^ 2 / 2 * a₁ + k ^ 3 / 6 * a₀)
        (a₄ + k * a₃ + k ^ 2 / 2 * a₂ + k ^ 3 / 6 * a₁ + k ^ 4 / 24 * a₀) := by
  simp [twk, cls5]

/-- `twk 1` is the twist `tw4` of `CubicKTheory` (used in the degree shift `Psi4`). -/
theorem tw4_eq_twk (a : ℕ → ℚ) : tw4 a = twk 1 a := by
  simp only [tw4, twk, tmul, sum_range_succ, sum_range_zero, chO4, cls5]
  congr 1 <;> norm_num <;> ring

/-- The degree shift `𝖮 = L_O ∘ (− ⊗ O(1))` (`CubicKTheory.Psi4`) as a mutation. -/
theorem Psi4_eq (a : ℕ → ℚ) : Psi4 a = lmut (chO4 0) (twk 1 a) := by
  rw [← tw4_eq_twk]; rfl

/-- `ι^* = L_O L_{O(1)} L_{O(2)}`, the left adjoint of `Ku(X) ⊂ D^b(X)`, on classes. -/
def istar (a : ℕ → ℚ) : ℕ → ℚ := lmut (chO4 0) (lmut (chO4 1) (lmut (chO4 2) a))

/-- `ι^! = R_{O(−1)} R_{O(−2)} R_{O(−3)}`, the right adjoint, on classes. -/
def ishr (a : ℕ → ℚ) : ℕ → ℚ := rmut (chO4 (-1)) (rmut (chO4 (-2)) (rmut (chO4 (-3)) a))

/-- `Φ = ι^! ∘ (− ⊗ O(−1))`, the inverse of the degree shift on `Ku(X)`. -/
def Phi (a : ℕ → ℚ) : ℕ → ℚ := ishr (twk (-1) a)

/-- `Π = R_{O(−1)} L_O L_{O(1)}` (the functor of the proof of Prop. `prop:fourfold-obstruction`). -/
def PiC (a : ℕ → ℚ) : ℕ → ℚ := rmut (chO4 (-1)) (lmut (chO4 0) (lmut (chO4 1) a))

/-- The class of a point, `H⁴/3`. -/
def pt4 : ℕ → ℚ := cls5 0 0 0 0 (1 / 3)

/-- `[Ω^p_{ℙ⁵}(p)|_X] = Σ_j (−1)^j C(6, p − j)[O(j)]` (Koszul), `p = 1, …, 4`. -/
def OmP : ℕ → ℕ → ℚ
  | 1 => fun m ↦ 6 * chO4 0 m - chO4 1 m
  | 2 => fun m ↦ 15 * chO4 0 m - 6 * chO4 1 m + chO4 2 m
  | 3 => fun m ↦ 20 * chO4 0 m - 15 * chO4 1 m + 6 * chO4 2 m - chO4 3 m
  | 4 => fun m ↦ 15 * chO4 0 m - 20 * chO4 1 m + 15 * chO4 2 m - 6 * chO4 3 m + chO4 4 m
  | _ => fun _ ↦ 0

theorem OmP_eq :
    OmP 1 = cls5 5 (-1) (-1 / 2) (-1 / 6) (-1 / 24) ∧
      OmP 2 = cls5 10 (-4) (-1) (1 / 3) (5 / 12) ∧ OmP 3 = cls5 10 (-6) 0 1 0 ∧
      OmP 4 = cls5 5 (-4) 1 (1 / 3) (-5 / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [OmP, chO4, cls5] <;> norm_num

/-! ### `λ₁`, `λ₂` and the degree shift -/

/-- **`ι^*[O_L(1)] = λ₁`.** -/
theorem istar_OL1 : istar (chOL 1) = lam1 := by
  rw [lam1_eq]; norm_num [istar, chOL, chO4, lmut_cls5, chi4_cls]

/-- **`ι^*[O_L(2)] = λ₂`.** -/
theorem istar_OL2 : istar (chOL 2) = lam2 := by
  rw [lam2_eq]; norm_num [istar, chOL, chO4, lmut_cls5, chi4_cls]

/-- `ch(−λ₁ − λ₂)`. -/
theorem neg_lam_sum : (fun m ↦ -lam1 m - lam2 m) = cls5 0 (-1) (1 / 2) (1 / 6) (-1 / 8) := by
  rw [lam1_eq, lam2_eq]; funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [cls5] <;> norm_num

/-- **`Φ` inverts the degree shift on `λ₁`:** `Φ 𝖮 λ₁ = Φ λ₂ = λ₁`. -/
theorem Phi_Psi4_lam1 : Phi (Psi4 lam1) = lam1 := by
  rw [Psi4_lam1, lam2_eq, lam1_eq]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

/-- **`Φ 𝖮 λ₂ = Φ(−λ₁ − λ₂) = λ₂`.** -/
theorem Phi_Psi4_lam2 : Phi (Psi4 lam2) = lam2 := by
  rw [Psi4_lam2, neg_lam_sum, lam2_eq]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

/-! ### `ι^!O(k)` and `J_k` -/

/-- `[ι^!O(k)]`. -/
def shO (k : ℚ) : ℕ → ℚ := ishr (chO4 k)

/-- `J_k = Φ ι^!O(k)`. -/
def Jk (k : ℚ) : ℕ → ℚ := Phi (shO k)

theorem shO0_cls : shO 0 = cls5 (-9) 6 0 (-1) 0 := by
  norm_num [shO, ishr, chO4, rmut_cls5, chi4_cls]

theorem shO1_cls : shO 1 = cls5 (-54) 33 (3 / 2) (-11 / 2) (-3 / 8) := by
  norm_num [shO, ishr, chO4, rmut_cls5, chi4_cls]

theorem shO2_cls : shO 2 = cls5 (-180) 105 (15 / 2) (-35 / 2) (-15 / 8) := by
  norm_num [shO, ishr, chO4, rmut_cls5, chi4_cls]

theorem J0_cls : Jk 0 = cls5 9 (-3) (-3 / 2) (1 / 2) (3 / 8) := by
  rw [Jk, shO0_cls]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

theorem J1_cls : Jk 1 = cls5 45 (-12) (-9) 2 (9 / 4) := by
  rw [Jk, shO1_cls]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

theorem J2_cls : Jk 2 = cls5 135 (-30) (-30) 5 (15 / 2) := by
  rw [Jk, shO2_cls]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

theorem OAshO_cls : Psi4 (shO 0) = cls5 0 (-3) (3 / 2) (1 / 2) (-3 / 8) := by
  rw [shO0_cls]; norm_num [Psi4_eq, twk_cls5, chO4, lmut_cls5, chi4_cls]

theorem OAshO1_cls : Psi4 (shO 1) = cls5 9 (-21) (15 / 2) (7 / 2) (-15 / 8) := by
  rw [shO1_cls]; norm_num [Psi4_eq, twk_cls5, chO4, lmut_cls5, chi4_cls]

/-- **`[ι^!O] = 3λ₂ = [O] − [Ω³(3)|_X]`**, and `[ι^!O] = [ι^*O(3)]` (`ι^!O = ι^*O(3)[−2]`,
`shO0_eq_istar_O3`).

Follow-on paper: lem:G4-images(1) -/
theorem shO0_eq : shO 0 = lc 0 3 lam1 lam2 ∧ shO 0 = (fun m ↦ chO4 0 m - OmP 3 m) := by
  rw [shO0_cls, lam1_eq, lam2_eq]
  refine ⟨?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [lc, OmP, chO4, cls5] <;> norm_num

theorem shO0_eq_istar_O3 : shO 0 = istar (chO4 3) := by
  rw [shO0_cls]; norm_num [istar, chO4, lmut_cls5, chi4_cls]

/-- **`[J₀] = 3λ₁ = −[ι^*O(−1)] = [Ω²(2)|_X] − [O(−1)]`** (`J₀ ≅ ι^*O(−1)[1]`, and the triangle
`O(−1)[1] → J₀ → Ω²(2)|_X`).

Follow-on paper: lem:G4-images(1) -/
theorem J0_eq : Jk 0 = lc 3 0 lam1 lam2 ∧ Jk 0 = (fun m ↦ -istar (chO4 (-1)) m) ∧
    Jk 0 = (fun m ↦ OmP 2 m - chO4 (-1) m) := by
  have hi : istar (chO4 (-1)) = cls5 (-9) 3 (3 / 2) (-1 / 2) (-3 / 8) := by
    norm_num [istar, chO4, lmut_cls5, chi4_cls]
  rw [J0_cls, hi, lam1_eq, lam2_eq]
  refine ⟨?_, ?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [lc, OmP, chO4, cls5] <;> norm_num

/-- **`[𝖮 ι^!O] = −3λ₁ − 3λ₂ = [Ω⁴(4)|_X] − [Ω¹(1)|_X]`** (the triangle
`Ω⁴(4)|_X[2] → 𝖮 ι^!O → Ω¹(1)|_X[1]`).

Follow-on paper: lem:G4-images(1) -/
theorem OAshO_eq : Psi4 (shO 0) = lc (-3) (-3) lam1 lam2 ∧
    Psi4 (shO 0) = (fun m ↦ OmP 4 m - OmP 1 m) := by
  rw [OAshO_cls, lam1_eq, lam2_eq]
  refine ⟨?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [lc, OmP, chO4, cls5] <;> norm_num

/-- **The triangles of `lem:G4-images`(2) on classes:** `ι^!O ⊗ V^* → ι^!O(1) → 𝖮 ι^!O`,
`ι^!O ⊗ S²V^* → ι^!O(2) → 𝖮 ι^!O(1)` (`𝖮` applied to the last), `J₀ ⊗ V^* → J₁ → ι^!O`,
`J₀ ⊗ S²V^* → J₂ → ι^!O(1)` (`dim V^* = 6`, `dim S²V^* = 21`).

Follow-on paper: lem:G4-images(2) -/
theorem triangles :
    shO 1 = (fun m ↦ 6 * shO 0 m + Psi4 (shO 0) m) ∧
      shO 2 = (fun m ↦ 21 * shO 0 m + Psi4 (shO 1) m) ∧
      Jk 1 = (fun m ↦ 6 * Jk 0 m + shO 0 m) ∧ Jk 2 = (fun m ↦ 21 * Jk 0 m + shO 1 m) := by
  rw [OAshO_cls, OAshO1_cls, shO0_cls, shO1_cls, shO2_cls, J0_cls, J1_cls, J2_cls]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [cls5] <;> norm_num

/-! ### `K^x`, `F_L`, `P_L` -/

/-- `[N_x] = 10[O] − 5[O(1)] + [O(2)]`, the class of `N_x = [O^{10} → O(1)^5 → O(2)]` (Koszul
complex of the five linear forms vanishing at `x`). -/
def Nx4 : ℕ → ℚ := fun m ↦ 10 * chO4 0 m - 5 * chO4 1 m + chO4 2 m

/-- `[K^x] = [ι^*O_x]`. -/
def Kx4 : ℕ → ℚ := istar pt4

theorem Kx4_cls : Kx4 = cls5 (-6) 3 (1 / 2) (-1 / 2) (-1 / 8) := by
  norm_num [Kx4, istar, pt4, chO4, lmut_cls5, chi4_cls]

theorem PhiKx4_cls : Phi Kx4 = cls5 3 0 (-1) 0 (1 / 4) := by
  rw [Kx4_cls]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

/-- **`[K^x] = [O_x] − [N_x] = −λ₁ + λ₂`, `[ΦK^x] = 2λ₁ + λ₂`.**

Follow-on paper: thm:G4 -/
theorem Kx4_eq : Kx4 = (fun m ↦ pt4 m - Nx4 m) ∧ Kx4 = lc (-1) 1 lam1 lam2 ∧
    Phi Kx4 = lc 2 1 lam1 lam2 := by
  rw [PhiKx4_cls, Kx4_cls, lam1_eq, lam2_eq]
  refine ⟨?_, ?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [lc, Nx4, pt4, chO4, cls5] <;> norm_num

/-- **`[ΦF_L] = −λ₁ − λ₂ = −[P_L]`**, consistent with `Φ(F_L) ≅ P_L[−1]`. -/
theorem Phi_FL : Phi FL = lc (-1) (-1) lam1 lam2 ∧ Phi FL = (fun m ↦ -PL m) := by
  have h : Phi FL = cls5 0 (-1) (1 / 2) (1 / 6) (-1 / 8) := by
    rw [FL_eq, lam1_eq]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]
  rw [h, PL_eq, lam1_eq, lam2_eq]
  refine ⟨?_, ?_⟩ <;> funext m <;> rcases m with _ | _ | _ | _ | _ | m <;>
    simp [lc, cls5] <;> norm_num

/-! ### Central charges -/

/-- `𝖸 = 2α² + 7/8`. -/
noncomputable def Yα (α : ℝ) : ℝ := 2 * α ^ 2 + 7 / 8

/-- `Z_α(xλ₁ + yλ₂) = x Z_α(λ₁) + y Z_α(λ₂)` with `Z_α(λ₁) = 3 − i𝖸`, `Z_α(λ₂) = 2i𝖸`
([BLMS, proof of Prop. 9.10]; `CubicKTheory.charge_PL`). -/
noncomputable def Zku (α : ℝ) (x y : ℚ) : ℂ := ⟨3 * x, ((2 * y - x : ℚ) : ℝ) * Yα α⟩

/-- **The charges:** `Z(J₀) = 9 − 3i𝖸`, `Z(ι^!O) = 6i𝖸`, `Z(𝖮 ι^!O) = −9 − 3i𝖸`, `Z(ΦK^x) = 6`,
`Z(P_L) = 3 + i𝖸`; in coordinates `(3, 0)`, `(0, 3)`, `(−3, −3)`, `(2, 1)`, `(1, 1)`.

Follow-on paper: thm:G4 -/
theorem Z_values (α : ℝ) :
    Zku α 3 0 = ⟨9, -3 * Yα α⟩ ∧ Zku α 0 3 = ⟨0, 6 * Yα α⟩ ∧
      Zku α (-3) (-3) = ⟨-9, -3 * Yα α⟩ ∧ Zku α 2 1 = 6 ∧ Zku α 1 1 = ⟨3, Yα α⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [Zku] <;> norm_num

/-! ### The phase of `K^x`: class-level checks -/

/-- **`[ΠO_x] = [ΦK^x]`**: `Π = Φ ∘ ι^* ∘ (− ⊗ O(1))` on classes, and `O_x(1) ≅ O_x`. With
`Z_values`, `Z(ΠO_x) = Z(ΦK^x) = +6`. -/
theorem PiC_pt : PiC pt4 = Phi Kx4 := by
  rw [PhiKx4_cls]; norm_num [PiC, pt4, chO4, lmut_cls5, rmut_cls5, chi4_cls]

/-- **`χ(K^x, O) = χ(O_x, O) − χ(N_x, O) = 1 − 10 = −9`.** Consistent with `Hom^j(K^x, O)` being
`ℂ^{10}` for `j = 3`, `ℂ` for `j = 4` and `0` otherwise (from `RHom(O_x, O) = ℂ[−4]` and
`RHom(N_x, O) = ℂ^{10}[−2]`, as `RΓ(O(−1)) = RΓ(O(−2)) = 0`): `−10 + 1 = −9`. -/
theorem chi_Kx_O : chi4 pt4 (chO4 0) = 1 ∧ chi4 Nx4 (chO4 0) = 10 ∧
    chi4 (chO4 1) (chO4 0) = 0 ∧ chi4 (chO4 2) (chO4 0) = 0 ∧ chi4 Kx4 (chO4 0) = -9 ∧
    (-1 : ℤ) ^ 3 * 10 + (-1) ^ 4 * 1 = -9 := by
  have hN : Nx4 = cls5 6 (-3) (-1 / 2) (1 / 2) (11 / 24) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [Nx4, chO4, cls5] <;> norm_num
  rw [hN, Kx4_cls]
  simp only [pt4, chO4, chi4_cls]; norm_num

/-- **`χ(K^x, F_L) = χ(O_x, F_L) = 3`**, the rank of `F_L`: for `x ∉ L`,
`Ext^j(O_x, F_L) = ℂ³` for `j = 4` and `0` otherwise (`F_L` is locally free of rank `3` off `L`),
and `Hom^j(K^x, F_L) = Ext^j(O_x, F_L)` by adjunction, `F_L ∈ Ku(X)`. -/
theorem chi_Kx_FL : chi4 Kx4 FL = 3 ∧ chi4 pt4 FL = 3 ∧ FL 0 = 3 := by
  rw [Kx4_cls, FL_eq, lam1_eq]; simp only [pt4, chi4_cls]; norm_num [cls5]

/-- `[O_C]` for a twisted cubic `C ⊂ X`: `[C] = H³` (degree `3`), and
`χ(O_C(k)) = 1 + 3k` forces `ch₄ = −7/6`. -/
def OC : ℕ → ℚ := cls5 0 0 0 1 (-7 / 6)

theorem chi_OC (k : ℚ) : chi4 (chO4 (-k)) OC = 1 + 3 * k := by
  simp only [OC, chO4, chi4_cls]; ring

/-- `[I_{C/X}(2)] = [O(2)] − [O_C(2)]`. -/
def ICX2 : ℕ → ℚ := fun m ↦ chO4 2 m - twk 2 OC m

/-- `[I_{C/S}(2)] = [O_S(2)] − [O_C(2)]`, `S = X ∩ ℙ³`, `[O_S] = (1 − e^{−H})²`. -/
def ICS2 : ℕ → ℚ := fun m ↦ chO4 2 m - 2 * chO4 1 m + chO4 0 m - twk 2 OC m

/-- **`[Π I_{C/S}(2)] = [Π I_{C/X}(2)] = −[ΦK^x] = −2λ₁ − λ₂`**, of charge `Z = −6`: the class
form of `Π(O_x) ≅ Π(I_{C/S}(2))[1]`. -/
theorem PiC_ICS2 : PiC ICS2 = PiC ICX2 ∧ PiC ICX2 = (fun m ↦ -Phi Kx4 m) ∧
    PiC ICX2 = lc (-2) (-1) lam1 lam2 ∧ Zku 0 (-2) (-1) = -6 := by
  have h1 : ICS2 = cls5 0 0 1 0 (-1 / 4) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;>
      simp [ICS2, OC, twk, chO4, cls5] <;> norm_num
  have h2 : ICX2 = cls5 1 2 2 (1 / 3) (-1 / 6) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;>
      simp [ICX2, OC, twk, chO4, cls5] <;> norm_num
  have h3 : PiC ICX2 = cls5 (-3) 0 1 0 (-1 / 4) := by
    rw [h2]; norm_num [PiC, chO4, lmut_cls5, rmut_cls5, chi4_cls]
  have h4 : PiC ICS2 = cls5 (-3) 0 1 0 (-1 / 4) := by
    rw [h1]; norm_num [PiC, chO4, lmut_cls5, rmut_cls5, chi4_cls]
  refine ⟨by rw [h3, h4], ?_, ?_, ?_⟩
  · rw [h3, PhiKx4_cls]; funext m; rcases m with _ | _ | _ | _ | _ | m <;> norm_num [cls5]
  · rw [h3, lam1_eq, lam2_eq]; funext m; rcases m with _ | _ | _ | _ | _ | m <;>
      simp [lc, cls5] <;> norm_num
  · apply Complex.ext <;> norm_num [Zku]

/-- **`[N_x]` in the heart `⟨O[2], O(1)[1], O(2)⟩`:** `[N_x] = 10[O[2]] + 5[O(1)[1]] + [O(2)]`
with nonnegative coefficients; for shifts `O[a], O(1)[b], O(2)[c]` the coefficients
`10(−1)^a`, `−5(−1)^b`, `(−1)^c` are all nonnegative only if `a`, `c` are even and `b` is odd. -/
theorem Nx_heart_parity (a b c : ℕ) (ha : 0 ≤ 10 * (-1 : ℤ) ^ a) (hb : 0 ≤ -5 * (-1 : ℤ) ^ b)
    (hc : 0 ≤ (-1 : ℤ) ^ c) : Even a ∧ Odd b ∧ Even c := by
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.even_or_odd a with h | h
    · exact h
    · rw [h.neg_one_pow] at ha; norm_num at ha
  · rcases Nat.even_or_odd b with h | h
    · rw [h.neg_one_pow] at hb; norm_num at hb
    · exact h
  · rcases Nat.even_or_odd c with h | h
    · exact h
    · rw [h.neg_one_pow] at hc; norm_num at hc

end K3Atoms.G4Classes
