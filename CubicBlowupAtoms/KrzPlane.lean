/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.G4Holds

/-!
# The projections of the skyscraper sheaves on every smooth cubic fourfold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`lem:nonCM-integral` and Proposition `prop:Kx-stable`: on every smooth cubic fourfold `X`, including
those containing a plane, and for every `x ∈ X`, the projection `K^x` of the skyscraper sheaf `O_x`
to `Ku(X)` is `Φ^*σ_α`-stable of phase `2` for the stability conditions `σ_α` (`0 < α < 1/4`) of
Li–Pertusi–Zhao [LPZ, §2.2], constructed by Bayer–Lahoz–Macrì–Stellari [BLMS]. With it, Theorem
`thm:G4` and Corollary `cor:fourfold-natural` hold on every smooth cubic fourfold.

This file contains the elementary and numerical part of these statements. The categorical inputs
(the steps of [LPZ, §3] for one curve, the second tilt, the facts of [BLMS]) enter as hypotheses,
named in the docstrings.

## Main results

**Classes on a cubic fourfold containing a plane** (Riemann–Roch on the algebraic classes
`1, h, h², P, l, pt`): `chi_O_O`, `chi_O_OP`, `chi_O_OL` (the Hilbert polynomials of `O_X`, `O_P`,
`O_L`), `lam_mem`, `gram` (`λ₁, λ₂ ∈ Ku(X)`, Gram matrix `[[2, −1], [−1, 2]]`), `emb_lam`
(agreement with `CubicKTheory.lam1`, `lam2`), `v_eq` (`[Π O_x] = [ΦK^x] = 2λ₁ + λ₂`, square `6`),
`IP_mem`, `istar_OP1` (`I_P ∈ Ku(X)`, `[ι^*O_P(1)] = [F_P]`, `[ΦF_P] = −[I_P]`), `w_pair`
(`w = [I_P]`: `w² = −2`, `(w, v) = 2`, `(w, λ₁) = 1`, `(w, λ₂) = 0`), `kappa_pair`
(`κ = 3w − v ⊥ λ₁, λ₂`, `κ² = −24`), `gram_det` (the lattice `⟨λ₁, λ₂, w⟩` has discriminant `8`),
`chi_Kx_FP` (`χ(K^x, F_P) = χ(F_P, K^x) = 2 = rk F_P`).

**The numerical wall along `𝒞₈`**: `charge_third` (if the charge vanishes on `κ`, as it does on
`A₂^⊥` [BLMS, Prop. 9.10], then `Z(w) = Z(v)/3`), `Zku_third`, `ray_split`, `ray_classes`
(the only splitting of `v` on its ray into classes of square `≥ −2` is `v = w + (v − w)`, with
`(v − w)² = 0` and `(w, v − w) = 4`).

**The character lattice and the walls of `(0, 6, 0)`** on `(ℙ³, 𝓑₀)`: `InL_iff` (the lattice
`{(4a, b, c/8) : b ≡ a (2), c ≡ a (8)}` is spanned by `𝓑₁`, `𝓑₂ − 𝓑₁`, `𝓑₃ − 2𝓑₂ + 𝓑₁`),
`Bj_InL`, `xiA_dual` (it contains the image of `A₂^*`, which is spanned by `(0, 2, 0)` and
`(−4, 1, 7/8)`), `disc_xiA`, `disc_xiA_pos` (`Δ = 9x² + 7(x − 2y)² > 0` off `0`), `not_InL_zero_odd`
(no class `(0, b, ∗)` with `b` odd, in particular none `(0, 3, ∗)`), `walls_060`, `isNumWall_iff`
(the numerical walls of `(0, 6, 0)` on `β = −1` are `α = 3/4, 1/4, 1/12`, with the list of
[LPZ, Prop. 3.1]), `flat_060`, `walls_020`.

**The wall `α = 3/4`**: `wall34_ab`, `slope_zero_class`, `flat_not_slope_zero`, `r_below34`,
`disc_Bm1`.

**The algebra of `lem:nonCM-integral`**: `sub_map_mem_of_mem_sq` (an endomorphism `φ` with
`a − φa ∈ (t)` and `φ(𝔪) ⊆ 𝔪` satisfies `f − φf ∈ (t)𝔪` on `𝔪²`), and for
`MvPolynomial (Fin 4) K` with `φ = (y₁ ↦ 0)`, `t = y₁`, `𝔪 = (y₁, y₂, y₃)`: `f_mem_IC`,
`g_mem_IC_f` (`f ∈ y₁𝔪 + (g)` and `g ∈ y₁𝔪 + (f)` for `f ∈ 𝔪²`, `g = f(y₀, 0, y₂, y₃)`);
`chi_counts` (Euler characteristics of `O_S(t)`, `O_{C₀}(t)`, `O_C(t)`, `I_{C/S}(t)`).

**The wall-crossing and the consequences**: `KxCrossing.stable_below` (from the crossing of the
walls `3/4` and `1/4` and the lemma below `1/4`, taken as hypotheses, the object is stable for
every `0 < α < 1/4`; the absence of walls in `(1/4, 3/4)` is `isNumWall_iff`);
`g4Cited_of_crossing`, `stable_Ox_every_cubic` (the stability of `O_x` in the glued heart of
`thm:G4`, `G4Holds.stable_Ox`, with the stability of `K^x` supplied by these hypotheses and no
hypothesis on planes).

## Implementation notes

Classes are vectors in `ℚ⁶` on the basis `1, h, h², P, l, pt` with the products of a cubic
fourfold containing a plane `P` (`h⁴ = 3`, `h²P = 1`, `P² = 3`). Characters on `(ℙ³, 𝓑₀)` are
`(ch₀, ch₁, ch₂)` of `ch⁻¹` (`G4Clifford.chm1`); the class `(4a, b, c/8)` is `chr a b c`. Not
formalized: that these are the classes of the objects; the sheaf theory of
`lem:nonCM-integral`(1), (3), (4); tilt stability on `D^b(ℙ³, 𝓑₀)`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma
  `lem:nonCM-integral`, Proposition `prop:Kx-stable`, Theorem `thm:G4`, Corollary
  `cor:fourfold-natural`.
* [LPZ] Li–Pertusi–Zhao, arXiv:1802.01134: §2.2, Prop. 2.6, §2.3, Prop. 3.1, Lemma 3.2,
  Props. 3.3, 3.4, Lemmas 3.6, 3.7, Thm. 3.8, Prop. 5.7.
* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839: Prop. 9.3, Prop. 9.10.
* [BLMNPS] Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, arXiv:1902.08184 (numbering of v4): §30,
  Ex. 30.2.
-/

@[expose] public section

namespace K3Atoms.KrzPlane

open Finset G4Clifford

/-! ### Classes on a cubic fourfold containing a plane -/

/-- Algebraic classes on a cubic fourfold containing a plane `P`, in the basis
`1, h, h², P, l, pt` (`l` the class of a line, `pt` that of a point). -/
abbrev Cl := Fin 6 → ℚ

/-- The class `o + h·h + h2·h² + p·P + l·l + q·pt`. -/
def mk (o h h2 p l q : ℚ) : Cl := ![o, h, h2, p, l, q]

/-- The product: `h·h = h²`, `h·h² = 3l`, `h·P = l`, `h·l = pt`, `h²·h² = 3pt`, `h²·P = pt`,
`P·P = 3pt`. -/
def mul (a b : Cl) : Cl :=
  mk (a 0 * b 0) (a 0 * b 1 + a 1 * b 0) (a 0 * b 2 + a 1 * b 1 + a 2 * b 0)
    (a 0 * b 3 + a 3 * b 0)
    (a 0 * b 4 + a 4 * b 0 + 3 * (a 1 * b 2 + a 2 * b 1) + a 1 * b 3 + a 3 * b 1)
    (a 0 * b 5 + a 5 * b 0 + a 1 * b 4 + a 4 * b 1 + 3 * a 2 * b 2 + a 2 * b 3 + a 3 * b 2 +
      3 * a 3 * b 3)

/-- The Chern character of the dual: the sign `(−1)^deg`. -/
def dual (a : Cl) : Cl := mk (a 0) (-a 1) (a 2) (a 3) (-a 4) (a 5)

/-- The Todd class of `X`: `c(T_X) = (1 + h)⁶/(1 + 3h)` gives `1 + (3/2)h + (5/4)h² + (3/4)h³ + pt`,
and `h³ = 3l`. -/
def td : Cl := mk 1 (3 / 2) (5 / 4) 0 (9 / 4) 1

/-- The Euler pairing `χ(a, b) = ∫ ch(a)^∨ ch(b) td_X`. -/
def chi (a b : Cl) : ℚ := mul (mul (dual a) b) td 5

/-- The Mukai pairing `(a, b) = −χ(a, b)` (symmetric on `Ku(X)`). -/
def mukai (a b : Cl) : ℚ := -chi a b

/-- `ch O(k) = e^{kh}`. -/
def chO (k : ℚ) : Cl := mk 1 k (k ^ 2 / 2) 0 (k ^ 3 / 2) (k ^ 4 / 8)

/-- `ch O_P(k) = P + kl + (k²/2 − 1/4)pt` (`c₁(N_{P/X}) = 0`, `c₂(N_{P/X}) = 3`). -/
def chOP (k : ℚ) : Cl := mk 0 0 0 1 k (k ^ 2 / 2 - 1 / 4)

/-- `ch O_L(k) = l + (k − 1/2)pt` for a line `L` (`c₁(N_{L/X}) = 1`). -/
def chOL (k : ℚ) : Cl := mk 0 0 0 0 1 (k - 1 / 2)

/-- The class of a point. -/
def pt : Cl := mk 0 0 0 0 0 1

/-- `[L_E a] = a − χ(E, a)E`. -/
def lmut (e a : Cl) : Cl := a - chi e a • e

/-- `[R_E a] = a − χ(a, E)E`. -/
def rmut (e a : Cl) : Cl := a - chi a e • e

/-- `ι^* = L_O L_{O(1)} L_{O(2)}`. -/
def istar (a : Cl) : Cl := lmut (chO 0) (lmut (chO 1) (lmut (chO 2) a))

/-- `Π = R_{O(−1)} L_O L_{O(1)}`, the projection for `⟨O(−1), Ku(X), O, O(1)⟩`. -/
def PiC (a : Cl) : Cl := rmut (chO (-1)) (lmut (chO 0) (lmut (chO 1) a))

/-- `Φ = (− ⊗ O(−1)) ∘ R_O`. -/
def Phi (a : Cl) : Cl := mul (rmut (chO 0) a) (chO (-1))

/-- `λ₁ = [ι^*O_L(1)]`. -/
def lam1 : Cl := istar (chOL 1)

/-- `λ₂ = [ι^*O_L(2)]`. -/
def lam2 : Cl := istar (chOL 2)

/-- `[K^x] = [ι^*O_x]`. -/
def Kx : Cl := istar pt

/-- `v = [Π O_x]`. -/
def v : Cl := PiC pt

/-- `w = [I_P] = [O] − [O_P]`. -/
def IP : Cl := chO 0 - chOP 0

/-- `[F_P] = 3[O] − [I_P(1)]`, for `F_P = ker(O³ → I_P(1))`. -/
def FP : Cl := (3 : ℚ) • chO 0 - chO 1 + chOP 1

/-- `κ = 3w − v`. -/
def kappa : Cl := (3 : ℚ) • IP - v

/-- **Hilbert polynomials:** `χ(O_X(k)) = C(k + 5, 5) − C(k + 2, 5)`, `χ(O_P(k)) = C(k + 2, 2)`,
`χ(O_L(k)) = k + 1`, and `χ(O_P, O_P) = 3`, `χ(O_x, O) = 1`. -/
theorem chi_O_O (k : ℚ) :
    chi (chO 0) (chO k) = (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) / 120 -
      (k - 2) * (k - 1) * k * (k + 1) * (k + 2) / 120 := by
  simp [chi, mul, dual, td, chO, mk]; ring

theorem chi_O_OP (k : ℚ) : chi (chO 0) (chOP k) = (k + 1) * (k + 2) / 2 := by
  simp [chi, mul, dual, td, chO, chOP, mk]; ring

theorem chi_O_OL (k : ℚ) : chi (chO 0) (chOL k) = k + 1 := by
  simp [chi, mul, dual, td, chO, chOL, mk]; ring

theorem chi_OP_OP : chi (chOP 0) (chOP 0) = 3 ∧ chi pt (chO 0) = 1 := by
  constructor <;> simp [chi, mul, dual, td, chO, chOP, pt, mk]

/-- Explicit coordinates of `λ₁`, `λ₂`. -/
theorem lam_eq : lam1 = mk 3 (-1) (-1 / 2) 0 (1 / 2) (3 / 8) ∧ lam2 = mk (-3) 2 0 0 (-1) 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [lam1, lam2, istar, lmut, chi, mul, dual, td, chO, chOL, mk] <;> norm_num

/-- **`λ₁, λ₂ ∈ Ku(X) = ⟨O, O(1), O(2)⟩^⊥`.** -/
theorem lam_mem :
    chi (chO 0) lam1 = 0 ∧ chi (chO 1) lam1 = 0 ∧ chi (chO 2) lam1 = 0 ∧
      chi (chO 0) lam2 = 0 ∧ chi (chO 1) lam2 = 0 ∧ chi (chO 2) lam2 = 0 := by
  obtain ⟨h1, h2⟩ := lam_eq
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [chi, mul, dual, td, chO, mk] <;> norm_num

/-- **The Gram matrix of `λ₁, λ₂`:** `[[2, −1], [−1, 2]]`. -/
theorem gram :
    mukai lam1 lam1 = 2 ∧ mukai lam1 lam2 = -1 ∧ mukai lam2 lam1 = -1 ∧ mukai lam2 lam2 = 2 := by
  obtain ⟨h1, h2⟩ := lam_eq
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mukai, chi, mul, dual, td, mk] <;> norm_num

/-- The ambient classes `c₀ + c₁H + ⋯ + c₄H⁴` of `CubicKTheory` (`H³ = 3l`, `H⁴ = 3pt`). -/
def emb (a : ℕ → ℚ) : Cl := mk (a 0) (a 1) (a 2) 0 (3 * a 3) (3 * a 4)

/-- **Agreement with `CubicKTheory`:** the classes `λ₁`, `λ₂` used for every cubic fourfold
(`CubicKTheory.lam1`, `lam2`) are the ones defined here. -/
theorem emb_lam : emb CubicKTheory.lam1 = lam1 ∧ emb CubicKTheory.lam2 = lam2 := by
  rw [CubicKTheory.lam1_eq, CubicKTheory.lam2_eq, lam_eq.1, lam_eq.2]
  constructor <;> funext i <;> fin_cases i <;> simp [emb, CubicKTheory.cls5, mk] <;> norm_num

/-- **`[Π O_x] = [ΦK^x] = 2λ₁ + λ₂`**, of square `6`. -/
theorem v_eq : v = (2 : ℚ) • lam1 + lam2 ∧ Phi Kx = v ∧ mukai v v = 6 := by
  have hv : v = mk 3 0 (-1) 0 0 (3 / 4) := by
    funext i; fin_cases i <;> simp [v, PiC, pt, lmut, rmut, chi, mul, dual, td, chO, mk] <;>
      norm_num
  have hK : Phi Kx = mk 3 0 (-1) 0 0 (3 / 4) := by
    funext i; fin_cases i <;>
      simp [Phi, Kx, istar, pt, lmut, rmut, chi, mul, dual, td, chO, mk] <;> norm_num
  refine ⟨?_, by rw [hK, hv], ?_⟩
  · rw [hv, lam_eq.1, lam_eq.2]; funext i; fin_cases i <;> simp [mk] <;> norm_num
  · rw [hv]; simp [mukai, chi, mul, dual, td, mk]; norm_num

/-- **`I_P ∈ Ku(X)`**: `χ(O(k), I_P) = 0` for `k = 0, 1, 2`. -/
theorem IP_mem : chi (chO 0) IP = 0 ∧ chi (chO 1) IP = 0 ∧ chi (chO 2) IP = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IP, chi, mul, dual, td, chO, chOP, mk] <;> norm_num

/-- **`[ι^*O_P(1)] = [F_P]` and `[ΦF_P] = −[I_P]`** (`ι^*O_P(1) = F_P[2]`, `ΦF_P = I_P[−1]`). -/
theorem istar_OP1 : istar (chOP 1) = FP ∧ Phi FP = -IP := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [istar, Phi, FP, IP, lmut, rmut, chi, mul, dual, td, chO, chOP, mk] <;> norm_num

/-- Explicit coordinates of `w = [I_P]`. -/
theorem IP_eq : IP = mk 1 0 0 (-1) 0 (1 / 4) := by
  funext i; fin_cases i <;> simp [IP, chO, chOP, mk]

/-- **The class `w = [I_P]`:** `w² = −2`, `(w, v) = 2`, `(w, λ₁) = 1`, `(w, λ₂) = 0`, so its
projection to `A₂ ⊗ ℚ` is `(2/3)λ₁ + (1/3)λ₂ = v/3`. Also `χ(I_P, v) = χ(v, I_P) = −2`. -/
theorem w_pair :
    mukai IP IP = -2 ∧ mukai IP v = 2 ∧ mukai IP lam1 = 1 ∧ mukai IP lam2 = 0 ∧
      chi IP v = -2 ∧ chi v IP = -2 := by
  obtain ⟨hv, -, -⟩ := v_eq
  rw [hv, IP_eq, lam_eq.1, lam_eq.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mukai, chi, mul, dual, td, mk] <;> norm_num

/-- **`κ = 3w − v` is orthogonal to `λ₁, λ₂`, with `κ² = −24`.** -/
theorem kappa_pair : mukai kappa lam1 = 0 ∧ mukai kappa lam2 = 0 ∧ mukai kappa kappa = -24 := by
  obtain ⟨hv, -, -⟩ := v_eq
  rw [kappa, hv, IP_eq, lam_eq.1, lam_eq.2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [mukai, chi, mul, dual, td, mk] <;> norm_num

/-- **The discriminant of `⟨λ₁, λ₂, w⟩` is `8`**: its Gram determinant is `−8`. -/
theorem gram_det :
    Matrix.det !![mukai lam1 lam1, mukai lam1 lam2, mukai lam1 IP;
      mukai lam2 lam1, mukai lam2 lam2, mukai lam2 IP;
      mukai IP lam1, mukai IP lam2, mukai IP IP] = -8 := by
  rw [IP_eq, lam_eq.1, lam_eq.2]
  simp [Matrix.det_fin_three, mukai, chi, mul, dual, td, mk]; norm_num

/-- **`χ(K^x, F_P) = χ(F_P, K^x) = χ(O_x, F_P) = 2`**, the rank of `F_P` (class level of
`RHom(K^x, F_P[2]) = ℂ²[−2]`, `RHom(F_P[2], K^x) = ℂ²`). -/
theorem chi_Kx_FP : chi Kx FP = 2 ∧ chi FP Kx = 2 ∧ chi pt FP = 2 := by
  have hK : Kx = mk (-6) 3 (1 / 2) 0 (-3 / 2) (-3 / 8) := by
    funext i; fin_cases i <;> simp [Kx, istar, pt, lmut, chi, mul, dual, td, chO, mk] <;> norm_num
  have hF : FP = mk 2 (-1) (-1 / 2) 1 (1 / 2) (1 / 8) := by
    funext i; fin_cases i <;> simp [FP, chO, chOP, mk] <;> norm_num
  rw [hK, hF]
  refine ⟨?_, ?_, ?_⟩ <;> simp [chi, pt, mul, dual, td, mk] <;> norm_num

/-! ### The numerical wall along `𝒞₈` -/

/-- **`Z(w) = Z(v)/3`** for any additive charge vanishing on `κ`; for the charge of `σ_α` this
holds because `Z_α` vanishes on `A₂^⊥` [BLMS, Prop. 9.10] (fact (F5)). So `[F_P[3]]` and `[K^x]`
have charges on one ray. -/
theorem charge_third (Z : Cl →+ ℂ) (hκ : Z kappa = 0) : 3 * Z IP = Z v := by
  have h : (3 : ℚ) • IP = v + kappa := by simp [kappa]
  have h3 : Z ((3 : ℚ) • IP) = 3 * Z IP := by
    rw [show ((3 : ℚ) • IP) = IP + IP + IP by funext i; simp; ring]
    simp only [map_add]; ring
  rw [← h3, h, map_add, hκ, add_zero]

/-- **The same with the charge of `σ_α` in coordinates:** `Z_α((2/3)λ₁ + (1/3)λ₂) = Z_α(v)/3`. -/
theorem Zku_third (α : ℝ) : 3 * G4Classes.Zku α (2 / 3) (1 / 3) = G4Classes.Zku α 2 1 := by
  apply Complex.ext
  · simp [G4Classes.Zku]; ring
  · simp [G4Classes.Zku]; ring_nf; simp

/-- **The splittings on the ray of `v`.** For `X` very general in `𝒞₈`, `K_num(Ku(X))` is spanned
by `λ₁, λ₂, w`, and the classes whose `A₂`-projection lies on the open segment `(0, v)` are
`u = (cv + jκ)/3`, `0 < c < 3`, `c ≡ j (mod 3)`, of square `(6c² − 24j²)/9`. Those of square
`≥ −2` are `(c, j) = (1, 1)` and `(2, −1)`. -/
theorem ray_split (c j : ℤ) (hc0 : 0 < c) (hc3 : c < 3) (hcj : (c - j) % 3 = 0)
    (hsq : -18 ≤ 6 * c ^ 2 - 24 * j ^ 2) : (c = 1 ∧ j = 1) ∨ (c = 2 ∧ j = -1) := by
  have hj : j ^ 2 ≤ 1 := by nlinarith
  have hj1 : -1 ≤ j := by nlinarith
  have hj2 : j ≤ 1 := by nlinarith
  interval_cases c <;> interval_cases j <;> omega

/-- **The two classes of `ray_split`** are `w = (v + κ)/3` and `v − w = (2v − κ)/3`, with
`(v − w)² = 0` and `(w, v − w) = 4`. -/
theorem ray_classes :
    (1 / 3 : ℚ) • (v + kappa) = IP ∧ (1 / 3 : ℚ) • ((2 : ℚ) • v - kappa) = v - IP ∧
      mukai (v - IP) (v - IP) = 0 ∧ mukai IP (v - IP) = 4 := by
  obtain ⟨hv, -, -⟩ := v_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; simp [kappa]
  · funext i; simp [kappa]; ring
  · rw [hv, IP_eq, lam_eq.1, lam_eq.2]; simp [mukai, chi, mul, dual, td, mk]; norm_num
  · rw [hv, IP_eq, lam_eq.1, lam_eq.2]; simp [mukai, chi, mul, dual, td, mk]; norm_num

/-! ### The character lattice and the walls of `(0, 6, 0)` -/

/-- The truncated character `(4a, b, c/8)`. -/
def chr (a b c : ℤ) : ℚ × ℚ × ℚ := (4 * a, b, c / 8)

/-- The lattice condition `b ≡ a (mod 2)`, `c ≡ a (mod 8)` on `(4a, b, c/8)`. -/
def InL (a b c : ℤ) : Prop := (b - a) % 2 = 0 ∧ (c - a) % 8 = 0

instance (a b c : ℤ) : Decidable (InL a b c) := by unfold InL; infer_instance

/-- **The lattice is spanned by `𝓑₁ = (1, 1, 1)`, `𝓑₂ − 𝓑₁ = (0, 2, 8)`,
`𝓑₃ − 2𝓑₂ + 𝓑₁ = (0, 0, 8)`** (in the coordinates `(a, b, c)`). -/
theorem InL_iff (a b c : ℤ) :
    InL a b c ↔ ∃ n₁ n₂ n₃ : ℤ, a = n₁ ∧ b = n₁ + 2 * n₂ ∧ c = n₁ + 8 * n₂ + 8 * n₃ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨a, (b - a) / 2, (c - a - 4 * (b - a)) / 8, rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨n₁, n₂, n₃, rfl, rfl, rfl⟩
    constructor <;> omega

/-- **`ch⁻¹(𝓑_j) = (4, 2j − 1, (2j − 1)²/8)` lies in the lattice for every `j`.** -/
theorem Bj_InL (j : ℤ) : chm1 (Bj j) = chr 1 (2 * j - 1) ((2 * j - 1) ^ 2) ∧
    InL 1 (2 * j - 1) ((2 * j - 1) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [(chm1_Bj j).1]; simp [chr]
  · constructor
    · omega
    · have : (2 * j - 1) ^ 2 - 1 = 8 * (j * (j - 1) / 2) := by
        have h2 : j * (j - 1) % 2 = 0 := by
          rcases Int.emod_two_eq_zero_or_one j with h | h <;>
            simp [Int.mul_emod, Int.sub_emod, h]
        have : j * (j - 1) = 2 * (j * (j - 1) / 2) := by omega
        nlinarith
      omega

/-- **The image of `A₂^*`.** For `(x, y) = ((2a + b)/3, (a + 2b)/3)`, the general point of
`A₂^*` (`a = (·, λ₁)`, `b = (·, λ₂)` integral), `ch⁻¹(Ξ(xλ₁ + yλ₂)) = (−4b, 2a + b, 7b/8)`, which is
`a(0, 2, 0) + b(−4, 1, 7/8)` and lies in the lattice. -/
theorem xiA_dual (a b : ℤ) :
    xiA ((2 * a + b) / 3) ((a + 2 * b) / 3) = chr (-b) (2 * a + b) (7 * b) ∧
      chr (-b) (2 * a + b) (7 * b) = (a : ℚ) • chr 0 2 0 + (b : ℚ) • chr (-1) 1 7 ∧
      InL (-b) (2 * a + b) (7 * b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [xiA, chr, Prod.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp only [chr, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]; push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · constructor <;> omega

/-- `ch⁻¹(ΞI_P) = (0, 2, 0)`: the image of `(2/3)λ₁ + (1/3)λ₂`. -/
theorem xiA_IP : xiA (2 / 3) (1 / 3) = (0, 2, 0) := by
  simp only [xiA, Prod.mk.injEq]; norm_num

/-- **`Δ = 9x² + 7(x − 2y)²` on the image of `A₂ ⊗ ℚ`.** -/
theorem disc_xiA (x y : ℚ) : disc (xiA x y) = 9 * x ^ 2 + 7 * (x - 2 * y) ^ 2 := by
  simp only [disc, xiA]; ring

/-- **`Δ > 0` off `0`**; a class of the image with nonzero rank `4(x − 2y)` has `Δ > 0`. -/
theorem disc_xiA_pos (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < disc (xiA x y) := by
  rw [disc_xiA]
  rcases h with hx | hy
  · have : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg (x - 2 * y)]
  · by_cases hx : x = 0
    · subst hx
      have : 0 < y ^ 2 := by positivity
      nlinarith
    · have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg (x - 2 * y)]

/-- **No class `(0, b, ∗)` with `b` odd**, in particular no class `(0, 3, ∗)`: a subsheaf of rank
one on the cubic surface `S′` cannot exist. -/
theorem not_InL_zero_odd (b c : ℤ) (hb : b % 2 = 1) : ¬ InL 0 b c := by
  rintro ⟨h, -⟩; omega

/-- The solutions of `walls_060`: the list of [LPZ, Prop. 3.1], with complements. -/
def walls060 : Finset (ℤ × ℤ × ℤ) :=
  {(-9, 3, -1), (-3, 3, -3), (-2, 2, -2), (-2, 4, -2), (-1, 1, -1), (-1, 3, -9), (-1, 3, -1),
    (-1, 5, -1), (1, 1, 1), (1, 3, 1), (1, 3, 9), (1, 5, 1), (2, 2, 2), (2, 4, 2), (3, 3, 3),
    (9, 3, 1)}

theorem walls060_box : ∀ a ∈ Icc (-9 : ℤ) 9, ∀ b ∈ Icc (1 : ℤ) 5, ∀ c ∈ Icc (-9 : ℤ) 9,
    InL a b c → a * c ≤ b ^ 2 → a * c ≤ (6 - b) ^ 2 → 0 < a * c → (a, b, c) ∈ walls060 := by
  decide

/-- **The subobject classes with `Δ ≥ 0` on both sides and a wall at some `α > 0`.** If
`(4a, b, c/8)` lies in the lattice, `1 ≤ b ≤ 5`, both it and `(0, 6, 0) − (4a, b, c/8)` have
`Δ ≥ 0` (`b² ≥ ac`, `(6 − b)² ≥ ac`), and `ν_α = 0` for some `α > 0` with `a ≠ 0` (so `ac > 0`),
then `(a, b, c)` is in `walls060`. -/
theorem walls_060 (a b c : ℤ) (hL : InL a b c) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) (h1 : a * c ≤ b ^ 2)
    (h2 : a * c ≤ (6 - b) ^ 2) (h0 : 0 < a * c) : (a, b, c) ∈ walls060 := by
  have hac : a * c ≤ 9 := by
    rcases le_or_gt b 3 with h | h
    · nlinarith
    · nlinarith
  have ha : -9 ≤ a ∧ a ≤ 9 := by
    rcases lt_trichotomy a 0 with h | h | h
    · have : c < 0 := by nlinarith
      constructor <;> nlinarith
    · subst h; simp at h0
    · have : 0 < c := by nlinarith
      constructor <;> nlinarith
  have hc : -9 ≤ c ∧ c ≤ 9 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : a < 0 := by nlinarith
      constructor <;> nlinarith
    · subst h; simp at h0
    · have : 0 < a := by nlinarith
      constructor <;> nlinarith
  exact walls060_box a (mem_Icc.2 ha) b (mem_Icc.2 ⟨hb1, hb5⟩) c (mem_Icc.2 hc) hL h1 h2 h0

/-- `α > 0` is a **numerical wall** of `(0, 6, 0)` on the line `β = −1` if a lattice class
`(4a, b, c/8)`, `1 ≤ b ≤ 5`, `a ≠ 0`, with `Δ ≥ 0` on both sides, has `ν_α = 0`, that is,
`c = 16aα²`. -/
def IsNumWall (α : ℝ) : Prop :=
  ∃ a b c : ℤ, InL a b c ∧ 1 ≤ b ∧ b ≤ 5 ∧ a * c ≤ b ^ 2 ∧ a * c ≤ (6 - b) ^ 2 ∧ a ≠ 0 ∧
    (16 * a : ℝ) * α ^ 2 = c

/-- **The numerical walls of `(0, 6, 0)` are `α = 3/4, 1/4, 1/12`** [LPZ, Prop. 3.1], on every
smooth cubic fourfold (the lattice does not depend on `X`). -/
theorem isNumWall_iff {α : ℝ} (hα : 0 < α) :
    IsNumWall α ↔ α = 3 / 4 ∨ α = 1 / 4 ∨ α = 1 / 12 := by
  constructor
  · rintro ⟨a, b, c, hL, hb1, hb5, h1, h2, ha, hw⟩
    have hac : 0 < a * c := by
      have : ((a * c : ℤ) : ℝ) = 16 * (a : ℝ) ^ 2 * α ^ 2 := by push_cast; rw [← hw]; ring
      have hpos : (0 : ℝ) < 16 * (a : ℝ) ^ 2 * α ^ 2 := by
        have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        positivity
      exact_mod_cast this ▸ hpos
    have hm := walls_060 a b c hL hb1 hb5 h1 h2 hac
    have key : ∀ q : ℝ, 0 < q → α ^ 2 = q ^ 2 → α = q := fun q hq h ↦ by
      have := (sq_eq_sq₀ hα.le hq.le).1 h; exact this
    simp only [walls060, mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> push_cast at hw
    all_goals first
      | (right; right; exact key _ (by norm_num) (by linarith))
      | (right; left; exact key _ (by norm_num) (by linarith))
      | (left; exact key _ (by norm_num) (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 3, 9, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num⟩
    · exact ⟨1, 1, 1, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num⟩
    · exact ⟨9, 3, 1, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num⟩

/-- **The flat splittings:** a lattice class `(0, b, 0)` with `1 ≤ b ≤ 5` has `b = 2` or `4`; it
has `ν_α = 0` for every `α`. -/
theorem flat_060 (b : ℤ) (hL : InL 0 b 0) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) : b = 2 ∨ b = 4 := by
  obtain ⟨h, -⟩ := hL; omega

/-- **The walls of `(0, 2, 0)`** (the class of `ΞI_P`): only `(±1, 1, ±1)`, at `α = 1/4`. -/
theorem walls_020 (a b c : ℤ) (hL : InL a b c) (hb1 : 1 ≤ b) (hb : b ≤ 1) (h1 : a * c ≤ b ^ 2)
    (h0 : 0 < a * c) : (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = -1 ∧ b = 1 ∧ c = -1) := by
  have hb' : b = 1 := le_antisymm hb hb1
  subst hb'
  have hac : a * c = 1 := by nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hac with h | h <;> subst h <;> omega

/-! ### The wall `α = 3/4` -/

/-- `r_α = ch₂ − (α²/2)ch₀`, the numerator of `ν_α = r_α / ch₁`. -/
noncomputable def rα (α : ℝ) (w : ℚ × ℚ × ℚ) : ℝ := (w.2.2 : ℝ) - α ^ 2 / 2 * (w.1 : ℝ)

/-- `ch⁻¹(𝓑₋₁[1]) = (−4, 3, −9/8)`. -/
def chBm1 : ℚ × ℚ × ℚ := (-4, 3, -9 / 8)

/-- `ch⁻¹(M_C) = (4, 3, 9/8)`. -/
def chM : ℚ × ℚ × ℚ := (4, 3, 9 / 8)

/-- `chBm1` is `−ch⁻¹(𝓑₋₁)`, of discriminant `0` and rank `−4`, and `chBm1 + chM = (0, 6, 0)`. -/
theorem disc_Bm1 : chBm1 = -chm1 (Bj (-1)) ∧ disc chBm1 = 0 ∧ chBm1 + chM = (0, 6, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(chm1_Bj (-1)).1]; simp only [chBm1, Prod.neg_mk, Prod.mk.injEq]; norm_num
  · simp only [disc, chBm1]; norm_num
  · simp only [chBm1, chM, Prod.mk_add_mk, Prod.mk.injEq]; norm_num

/-- **The classes of `ν_{3/4}`-slope `0`:** `(4a, b, 9a/8)`; with `0 ≤ b ≤ 3`, `Δ ≥ 0`
(`b² ≥ 9a²`) and `Δ ≥ 0` for the quotient in `M_C` (`(3 − b)² ≥ 9(1 − a)²`), `(a, b)` is `(0, 0)`
or `(1, 3)`. -/
theorem wall34_ab (a b : ℤ) (h0 : 0 ≤ b) (h3 : b ≤ 3) (h1 : 9 * a ^ 2 ≤ b ^ 2)
    (h2 : 9 * (1 - a) ^ 2 ≤ (3 - b) ^ 2) : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 3) := by
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> simp_all

/-- **The slope-zero subobjects of `E'_C` at `α = 3/4`:** a class `c′ + (4a, b, 9a/8)` with
`c′ ∈ {0, ch⁻¹(𝓑₋₁[1])}` and `(a, b)` as in `wall34_ab` is `0`, `ch⁻¹(𝓑₋₁[1])`, `ch⁻¹(M_C)` or
`(0, 6, 0)`. -/
theorem slope_zero_class (c' : ℚ × ℚ × ℚ) (hc' : c' = 0 ∨ c' = chBm1) (a b : ℤ) (h0 : 0 ≤ b)
    (h3 : b ≤ 3) (h1 : 9 * a ^ 2 ≤ b ^ 2) (h2 : 9 * (1 - a) ^ 2 ≤ (3 - b) ^ 2) :
    let F := c' + ((4 * a : ℚ), (b : ℚ), (9 * a / 8 : ℚ))
    F = 0 ∨ F = chBm1 ∨ F = chM ∨ F = (0, 6, 0) := by
  intro F
  rcases wall34_ab a b h0 h3 h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc' with rfl | rfl
  · left; simp [F]
  · right; left; simp [F]
  · right; right; left; simp [F, chM]
  · right; right; right; simp [F, chBm1]; norm_num

/-- **Flat classes are not slope-zero subobject classes at `3/4`:** `(0, n, 0)`, `0 < n < 6`, is
none of `0`, `ch⁻¹(𝓑₋₁[1])`, `ch⁻¹(M_C)`, `(0, 6, 0)`. -/
theorem flat_not_slope_zero (n : ℚ) (h0 : 0 < n) (h6 : n < 6) :
    ((0 : ℚ), n, (0 : ℚ)) ≠ 0 ∧ ((0 : ℚ), n, (0 : ℚ)) ≠ chBm1 ∧ ((0 : ℚ), n, (0 : ℚ)) ≠ chM ∧
      ((0 : ℚ), n, (0 : ℚ)) ≠ (0, 6, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp only [chBm1, chM, Prod.mk.injEq, Prod.mk_eq_zero] at h <;> norm_num at h <;> linarith

/-- **The signs below `3/4`:** at `α = 3/4` both `𝓑₋₁[1]` and `M_C` have `ν = 0`; for
`0 < α < 3/4`, `𝓑₋₁[1]` has `ν_α < 0` and `M_C` has `ν_α > 0` (both have `ch₁ = 3 > 0`). -/
theorem r_below34 :
    rα (3 / 4) chBm1 = 0 ∧ rα (3 / 4) chM = 0 ∧
      ∀ α : ℝ, 0 < α → α < 3 / 4 → rα α chBm1 < 0 ∧ 0 < rα α chM := by
  refine ⟨?_, ?_, fun α h0 h1 ↦ ⟨?_, ?_⟩⟩ <;> simp only [rα, chBm1, chM] <;> push_cast <;>
    nlinarith

/-! ### The algebra of the curve `C` -/

/-- **`f − φf ∈ (t)𝔪` on `𝔪²`.** Let `φ` be a ring endomorphism with `a − φa ∈ (t)` for all `a`
and `φ(𝔪) ⊆ 𝔪`. Then `f − φf ∈ (t)·𝔪` for every `f ∈ 𝔪²`. (For the substitution `y₁ ↦ 0`, with
`f ∈ 𝔪²` the equation of `S`: `f = g + y₁q` with `q ∈ 𝔪`.) -/
theorem sub_map_mem_of_mem_sq {R : Type*} [CommRing R] (φ : R →+* R) (t : R) (m : Ideal R)
    (hφ : ∀ a, a - φ a ∈ Ideal.span {t}) (hm : ∀ a ∈ m, φ a ∈ m) :
    ∀ f ∈ m ^ 2, f - φ f ∈ Ideal.span {t} * m := by
  intro f hf
  rw [pow_two] at hf
  refine Submodule.mul_induction_on (C := fun f ↦ f - φ f ∈ Ideal.span {t} * m) hf ?_ ?_
  · intro x hx y hy
    have e : x * y - φ (x * y) = (x - φ x) * y + (y - φ y) * φ x := by rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (hφ x) hy) (Ideal.mul_mem_mul (hφ y) (hm x hx))
  · intro x y hx hy
    rw [map_add, show x + y - (φ x + φ y) = (x - φ x) + (y - φ y) by ring]
    exact Ideal.add_mem _ hx hy

section Poly

open MvPolynomial

variable {K : Type*} [Field K]

/-- The substitution `y₁ ↦ 0` on `K[y₀, y₁, y₂, y₃]`. -/
noncomputable def subst1 : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
  (aeval fun i : Fin 4 ↦ if i = 1 then (0 : MvPolynomial (Fin 4) K) else X i).toRingHom

/-- `𝔪 = (y₁, y₂, y₃)`, the ideal of the point `x = (1 : 0 : 0 : 0)`. -/
noncomputable def mx : Ideal (MvPolynomial (Fin 4) K) := Ideal.span {X 1, X 2, X 3}

theorem sub_subst1_mem (a : MvPolynomial (Fin 4) K) :
    a - subst1 a ∈ Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [subst1]
  | add p q hp hq =>
    rw [map_add, show p + q - (subst1 p + subst1 q) = (p - subst1 p) + (q - subst1 q) by ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have hX : (X n : MvPolynomial (Fin 4) K) - subst1 (X n) ∈
        Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} := by
      by_cases h : n = 1
      · subst h; simp [subst1]
      · simp [subst1, h]
    rw [map_mul, show p * X n - subst1 p * subst1 (X n) =
      (p - subst1 p) * X n + subst1 p * (X n - subst1 (X n)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hX)

theorem subst1_mx (a : MvPolynomial (Fin 4) K) (ha : a ∈ (mx : Ideal (MvPolynomial (Fin 4) K))) :
    subst1 a ∈ (mx : Ideal (MvPolynomial (Fin 4) K)) := by
  have hle : Ideal.map (subst1 (K := K)) mx ≤ mx := by
    rw [mx, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp [subst1]
    · simp only [subst1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact Ideal.subset_span (by simp)
    · simp only [subst1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact Ideal.subset_span (by simp)
  exact hle (Ideal.mem_map_of_mem _ ha)

/-- **The curve `C` lies on `S`:** for `f ∈ 𝔪²` (the equation of `S`, singular at `x`) and
`g = f(y₀, 0, y₂, y₃)` (the equation of `C₀` in the plane `y₁ = 0`), `f ∈ I_C = y₁𝔪 + (g)`. -/
theorem f_mem_IC (f : MvPolynomial (Fin 4) K) (hf : f ∈ (mx : Ideal (MvPolynomial (Fin 4) K)) ^ 2) :
    f ∈ Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} * mx ⊔ Ideal.span {subst1 f} := by
  have h := sub_map_mem_of_mem_sq subst1 (X 1) mx sub_subst1_mem subst1_mx f hf
  have key := Ideal.add_mem _ (Ideal.mem_sup_left (T := Ideal.span {subst1 f}) h)
    (Ideal.mem_sup_right (S := Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} * mx)
      (Ideal.mem_span_singleton_self (subst1 f)))
  rwa [sub_add_cancel] at key

/-- **Modulo `f`, `g` lies in `y₁𝔪 = (y₁², y₁y₂, y₁y₃)`:** `g ∈ y₁𝔪 + (f)`; so the images of the
three quadrics generate `I_{C/S}`. -/
theorem g_mem_IC_f (f : MvPolynomial (Fin 4) K)
    (hf : f ∈ (mx : Ideal (MvPolynomial (Fin 4) K)) ^ 2) :
    subst1 f ∈ Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} * mx ⊔ Ideal.span {f} := by
  have h := sub_map_mem_of_mem_sq subst1 (X 1) mx sub_subst1_mem subst1_mx f hf
  have key := Ideal.sub_mem _
    (Ideal.mem_sup_right (S := Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} * mx)
      (Ideal.mem_span_singleton_self f))
    (Ideal.mem_sup_left (T := Ideal.span {f}) h)
  rwa [sub_sub_cancel] at key

/-- `y₁𝔪 = (y₁², y₁y₂, y₁y₃)`. -/
theorem y1_mx : Ideal.span {(X 1 : MvPolynomial (Fin 4) K)} * mx =
    Ideal.span {X 1 * X 1, X 1 * X 2, X 1 * X 3} := by
  rw [mx, Ideal.span_mul_span]
  congr 1
  ext p; simp

end Poly

/-- **The Euler characteristics in `lem:nonCM-integral`(3):** `χ(O_S(t)) = (3t² + 3t + 2)/2`
(a cubic surface in `ℙ³`), `χ(O_{C₀}(t)) = 3t` (a plane cubic), `χ(O_C(t)) = 3t + 1`
(`0 → O_x → O_C → O_{C₀} → 0`), `χ(I_{C/S}(t)) = 3t(t − 1)/2`, which is `0, 0, 3` at
`t = 0, 1, 2`, as for `ℂ[−1] ⊕ ℂ[−2]`, `0` and `ℂ³`; and `h⁰(O_S(2)) − h⁰(O_C(2)) = 10 − 7 = 3`,
`h⁰(O_S(1)) − h⁰(O_C(1)) = 4 − 4 = 0`. -/
theorem chi_counts (t : ℚ) :
    (t + 1) * (t + 2) * (t + 3) / 6 - t * (t - 1) * (t - 2) / 6 = (3 * t ^ 2 + 3 * t + 2) / 2 ∧
      (t + 2) * (t + 1) / 2 - (t - 1) * (t - 2) / 2 = 3 * t ∧
      (3 * t ^ 2 + 3 * t + 2) / 2 - (3 * t + 1) = 3 * t * (t - 1) / 2 ∧
      (3 * (0 : ℚ) * (0 - 1) / 2 = 0 ∧ 3 * (1 : ℚ) * (1 - 1) / 2 = 0 ∧
        3 * (2 : ℚ) * (2 - 1) / 2 = 3) ∧
      ((-1 : ℚ) + 1 = 0) ∧ ((3 * 2 ^ 2 + 3 * 2 + 2) / 2 - (3 * 2 + 1) = (3 : ℚ)) ∧
      ((3 * 1 ^ 2 + 3 * 1 + 2) / 2 - (3 * 1 + 1) = (0 : ℚ)) := by
  refine ⟨by ring, by ring, by ring, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
    by norm_num, by norm_num⟩

/-! ### The wall-crossing and the consequences -/

/-- **The steps of [LPZ, §3] for the curve of `lem:nonCM-integral`, as hypotheses.** `st α` is
the `ν_α`-stability of `E'_C = Ξ(F'_C)` (of character `(0, 6, 0)`, `chm1_PhiKx`). The fields are
categorical and not formalized:
* `below_first`: `E'_C` is stable just below `α = 3/4` (`E_C` is slope-stable on the integral
  surface `S′` [LPZ, Prop. 3.3], using `not_InL_zero_odd`; stable above `3/4`; at `3/4` the
  slope-zero subobjects have the classes of `slope_zero_class`, and none has the class of `M_C`
  since `Hom(E'_C, 𝓑₋₁[1]) = 0` [LPZ, Lemma 3.2, Prop. 3.4]);
* `chamber`: stability at `b` passes down to `a ≤ b` when `[a, b]` has no numerical wall
  (`IsNumWall`), in the heart `Coh⁻¹`, which does not depend on `α` (so the flat classes of
  `flat_060` are excluded at every `α` by `flat_not_slope_zero`);
* `second_wall`: [LPZ, Lemma 3.6]; `below_second`: [LPZ, Lemma 3.7]. -/
structure KxCrossing (st : ℝ → Prop) : Prop where
  below_first : ∃ ε > 0, ∀ α : ℝ, 3 / 4 - ε < α → α < 3 / 4 → st α
  chamber : ∀ a b : ℝ, 0 < a → a ≤ b → (∀ α : ℝ, a ≤ α → α ≤ b → ¬ IsNumWall α) → st b → st a
  second_wall : (∀ α : ℝ, 1 / 4 < α → α < 3 / 4 → st α) →
    ∃ ε > 0, ∀ α : ℝ, 1 / 4 - ε < α → α < 1 / 4 → st α
  below_second : ∀ α₀ : ℝ, 0 < α₀ → α₀ < 1 / 4 → st α₀ → ∀ α : ℝ, 0 < α → α ≤ α₀ → st α

/-- **`E'_C` is `ν_α`-stable for `1/4 < α < 3/4`**: there is no numerical wall in between. -/
theorem KxCrossing.stable_middle {st : ℝ → Prop} (C : KxCrossing st) :
    ∀ α : ℝ, 1 / 4 < α → α < 3 / 4 → st α := by
  intro α h1 h2
  obtain ⟨ε, hε, hst⟩ := C.below_first
  set α₁ := max α (3 / 4 - ε / 2) with hα₁
  have hα₁lo : 3 / 4 - ε < α₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hα₁hi : α₁ < 3 / 4 := max_lt h2 (by linarith)
  refine C.chamber α α₁ (by linarith) (le_max_left _ _) (fun β hβ1 hβ2 hw ↦ ?_)
    (hst α₁ hα₁lo hα₁hi)
  rcases (isNumWall_iff (by linarith)).1 hw with h | h | h <;> linarith

/-- **`E'_C` is `ν_α`-stable for every `0 < α < 1/4`** (step (c) of the proof of
`prop:Kx-stable`). -/
theorem KxCrossing.stable_below {st : ℝ → Prop} (C : KxCrossing st) :
    ∀ α : ℝ, 0 < α → α < 1 / 4 → st α := by
  intro α h0 h1
  obtain ⟨ε, hε, hst⟩ := C.second_wall C.stable_middle
  set α₀ := max α (1 / 4 - ε / 2)
  have hlo : 1 / 4 - ε < α₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hhi : α₀ < 1 / 4 := max_lt h1 (by linarith)
  exact C.below_second α₀ (lt_of_lt_of_le h0 (le_max_left _ _)) hhi (hst α₀ hlo hhi) α h0
    (le_max_left _ _)

/-- **The second tilt and the identification `Φ(K^x) = F'_C[2]`, as a hypothesis** (step (d) and the
paragraph "The object" of the proof of `prop:Kx-stable`): if `E'_C` is `ν_α`-stable for
`0 < α < 1/4`, then `F'_C[1]` is `σ_α`-stable of phase `1`, so `λO_x = K^x` is `τ`-semistable in the
glued model of `thm:G4`. -/
structure KxSecondTilt (st : ℝ → Prop) (M : GluedGeometric.TwoBlock) (F : M.Obj) : Prop where
  tilt : (∀ α : ℝ, 0 < α → α < 1 / 4 → st α) → G3Holds.LamSemistable M F

/-- **The cited inputs of `thm:G4` from the wall-crossing**, on every smooth cubic fourfold: the
stability of `K^x` comes from `KxCrossing` and `KxSecondTilt`, with no hypothesis on planes. -/
theorem g4Cited_of_crossing {st : ℝ → Prop} {M : GluedGeometric.TwoBlock} {F : M.Obj}
    (C : KxCrossing st) (T : KxSecondTilt st M F) (homB : ∀ X, M.InB X → M.HomZero F X) :
    G4Holds.G4Cited M F :=
  ⟨T.tilt C.stable_below, homB⟩

/-- **`thm:G4` on every smooth cubic fourfold:** `O_x` is stable in the glued heart once
`|W(O(2))|` is large (`G4Holds.stable_Ox`), with the stability of `K^x` from `KxCrossing` and
`KxSecondTilt`. With `G4Natural.fourfold_natural` (geometric if `σ` is), the rotations of these
conditions are geometric and lie in the glued region of the natural decomposition. -/
theorem stable_Ox_every_cubic {α s : ℝ} {u w₁ w₀ : ℂ} (P : G4Holds.G4Phases s u w₁ w₀) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → ∀ (M : GluedGeometric.TwoBlock) (F : M.Obj) (st : ℝ → Prop),
      KxCrossing st → KxSecondTilt st M F → (∀ X, M.InB X → M.HomZero F X) →
        G4Holds.G4Own M F α s u w₁ w₀ R → M.Stable F := by
  obtain ⟨R₀, hR⟩ := G4Holds.stable_Ox (α := α) P
  exact ⟨R₀, fun R hR₀ M F st C T hB O ↦ hR R hR₀ M F (g4Cited_of_crossing C T hB) O⟩

end K3Atoms.KrzPlane
