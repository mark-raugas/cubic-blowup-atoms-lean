/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory

/-!
# The point blow-up: the `A₂` caustic at `s = −1/12` and the anticanonical Calabi–Yau threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Remark
`rem:blp-A2` (the `A₂` structure of the point blow-up `X̃ = Bl_p X` of a cubic fourfold), with the
lattice computations behind it. Notation as in `CubicBlowupAtoms.BlowupPointRanks` and
`CubicBlowupAtoms.BlowupPointKTheory`: the Batyrev ring at `q = 1` is
`R_s = ℚ[x, E]/(x⁵ − EL, (x + E)E − sL²)`, `L = 3x + 2E`, `c₁⋆ = 3x`, the ambient quantum ring is
`L · R_s` (dimension `8`), and `ξ_k³ = U₊(s)`, `η_k³ = U₋(s)` are the roots of
`P_s(U) = (1 − 4s)²U² + 27(1 − 36s)U − 19683s`.

## The discriminant curve (any field of characteristic zero)

* the discriminant `disc_U P_s = 729(1 + 12s)³` is `BlowupPoint.discrim_PU`
  (`CubicBlowupAtoms.BlowupPointSpectrum`);
* `four_a_P`: `4(1 − 4s)² P_s(U) = (∂_U P)² − 729(1 + 12s)³`;
* `hasDerivAt_P_U`, `hasDerivAt_P_s`: the partial derivatives `PU`, `Ps`;
* `double_root_iff`, `singular_iff`: the curve `{P_s(U) = 0}` has exactly one singular point,
  `(s, U) = (−1/12, −243/8)` (indeed `P = ∂_U P = 0` already forces it);
* `hessian_at_cusp`, `cusp_normal_form`, `cusp_coords_jacobian`, `cusp_unit`, `umid_form`:
  the Hessian there has rank one, and in the local coordinates `α = 1 + 12s`,
  `β = ∂_U P/27` (Jacobian `(8/9)(1 − 4s)² ≠ 0`) one has
  `4(1 − 4s)² P = 729(β² − α³)` with `4(1 − 4s)²` a unit: an ordinary cusp. Equivalently
  `b² = 729(1 + 12s)³/(4(1 − 4s)⁴)` with `b = U − U_mid(s)`.

## The ring at the caustic (exact rational matrices)

For `s ∈ {−1/12, −1/13, 1/20}` (namespaces `Caustic`, `GenericA`, `GenericB`): explicit
matrices `MX`, `ME` of `x`, `E` on `R_s ≅ ℚ¹⁰` (`ring_model`: they commute, satisfy both Batyrev
relations, and `1` is cyclic with the standard monomials as images), the inclusion `J` of
`L · R_s` with a left inverse and the restricted operators `AX`, `AE` (`ambient_model`), the
trace form of the ring acting on `L · R_s` on the spanning set of the ten monomials
(`traceForm_eq`) and its rank (`traceForm_rank`, by explicit factorisation and section
certificates, `rank_eq_of_cert`):
* `Caustic.traceForm_rank`: rank `4` at `s = −1/12`;
* `GenericA.traceForm_rank`, `GenericB.traceForm_rank`: rank `7` at `s = −1/13` and `s = 1/20`.
The rank of the trace form of a finite commutative `ℚ`-algebra is the dimension of its reduced
quotient, i.e. the number of geometric points: seven (the zero block and six simple points)
generically, four (the zero block and three double points) at the caustic.
`Caustic.c1_semisimple_part`: `((c₁⋆)³ + 243/8)(c₁⋆)² = 0` on `L · R_{−1/12}`, so `c₁⋆` is
semisimple, with `(c₁⋆)³ = −243/8`, on the six-dimensional part: the Euler field is a scalar
on each double point, as on the caustic of the `A₂` Frobenius manifold.

## Euler-form data (on the ambient classes of `CubicBlowupAtoms.BlowupPointKTheory`)

* `gramA_eq`: the integer Euler matrix of the regime-A basis `seqA`;
* `merging_upper`, `merging_lower`: the classes carrying the eigenvalue pairs that merge at
  `s = −1/12` along paths through `Im s > 0` and `Im s < 0` (by numerical path tracking) are
  exceptional and have Euler pairings `±1` in one order and `0` in the other;
* `serre`: Serre duality `χ(a, b ⊗ ω_X̃) = χ(b, a)` on ambient classes, `ω_X̃ = O(−3x)`;
* `chiD`, `chiD_eq`: for a smooth `D ∈ |−K_X̃| = |3x|`, `χ_D(i^*a, i^*b) = χ(a, b) − χ(b, a)`
  (from `χ_D(i^*a, i^*b) = χ_X̃(a, i_*i^*b)` and `ch(i_*i^*b) = ch(b)(1 − e^{−3x})`);
* `chiD_antisymm`, `chiD_self`, `chiD_exc_pair`: `χ_D` is antisymmetric, `χ_D(i^*G, i^*G) = 0`
  (the value for a spherical object of a Calabi–Yau threefold), and `χ_D(i^*G₁, i^*G₂) =
  χ(G₁, G₂)` for a pair with `χ(G₂, G₁) = 0`;
* `chiD_pair`: `χ_D(O_D(H), O_S) = 1`, `χ_D(O_S, O_D(H)) = −1`, `χ_D(O_D(H), O_S(1)) = 4`
  (`S = D ∩ E`), the Euler-characteristic shadow of `RHom_D(O_D(H), O_S) = ℂ` in degree `0`;
* `twist_class`: the spherical twist of `O_S` by `O_D(H)` has the class `−[O_D(H − E)]`, the
  restriction of the left mutation, so the helix `π^*O(1), j_*O_E, O(H − E)` restricts as in
  `rem:blp-A2`;
* `transvection_braid`: for an alternating form with `ω(a, b) = 1`, the transvections
  `t_v(y) = y − ω(v, y)v` satisfy the braid relation `t_a t_b t_a = t_b t_a t_b` (the class-level
  action of the spherical twists, `Br₃ → SL₂(ℤ)` on the rank-two lattice).

What is not here: the categorical statements (sphericity of `i^*G` [Seidel–Thomas, Prop. 3.13],
formality, the equivalence with `D₃(A₂)`), the identification of `R_s` with `ℚ¹⁰` (it needs the
dimension count of the Gröbner basis, as in `BlowupPointRanks`), and the numerical path tracking
(only its exact lattice output is checked).
-/

@[expose] public section

namespace K3Atoms.BlowupPointA2

/-! ### The discriminant curve -/

section Curve

variable {K : Type*} [Field K]

/-- `P_s(U) = (1 − 4s)²U² + 27(1 − 36s)U − 19683s` (follow-on paper, Lemma `lem:blp-spectrum`). -/
def P (s U : K) : K := (1 - 4 * s) ^ 2 * U ^ 2 + 27 * (1 - 36 * s) * U - 19683 * s

/-- `∂P/∂U`. -/
def PU (s U : K) : K := 2 * (1 - 4 * s) ^ 2 * U + 27 * (1 - 36 * s)

/-- `∂P/∂s`. -/
def Ps (s U : K) : K := -8 * (1 - 4 * s) * U ^ 2 - 972 * U - 19683

/-- `4(1 − 4s)² P = (∂_U P)² − 729(1 + 12s)³`. -/
theorem four_a_P (s U : K) : 4 * (1 - 4 * s) ^ 2 * P s U = PU s U ^ 2 - 729 * (1 + 12 * s) ^ 3 := by
  unfold P PU; ring

/-- `PU` is the derivative of `P` in `U`. -/
theorem hasDerivAt_P_U {𝕜 : Type*} [NontriviallyNormedField 𝕜] (s U : 𝕜) :
    HasDerivAt (fun U => P s U) (PU s U) U := by
  have h := (((hasDerivAt_id U).pow 2).const_mul ((1 - 4 * s) ^ 2)).add
    ((hasDerivAt_id U).const_mul (27 * (1 - 36 * s)))
  have h' := h.sub_const (19683 * s)
  convert h' using 1
  · funext U; simp [P]
  · simp [PU]; ring

/-- `Ps` is the derivative of `P` in `s`. -/
theorem hasDerivAt_P_s {𝕜 : Type*} [NontriviallyNormedField 𝕜] (s U : 𝕜) :
    HasDerivAt (fun s => P s U) (Ps s U) s := by
  have h1 := ((((hasDerivAt_id s).const_mul 4).const_sub 1).pow 2).mul_const (U ^ 2)
  have h2 := (((hasDerivAt_id s).const_mul 36).const_sub 1).const_mul 27 |>.mul_const U
  have h3 := (hasDerivAt_id s).const_mul (19683 : 𝕜)
  have h := (h1.add h2).sub h3
  convert h using 1
  · funext s; simp [P]
  · simp [Ps]; ring

/-- **`P = ∂_U P = 0` only at `(s, U) = (−1/12, −243/8)`**: `U` is a double root of `P_s`
exactly at the caustic. -/
theorem double_root_iff [CharZero K] (s U : K) :
    P s U = 0 ∧ PU s U = 0 ↔ s = -1 / 12 ∧ U = -243 / 8 := by
  constructor
  · rintro ⟨h0, h1⟩
    have h := four_a_P s U
    rw [h0, h1] at h
    have ha : (1 + 12 * s) ^ 3 = 0 := by
      have : (729 : K) * (1 + 12 * s) ^ 3 = 0 := by linear_combination h
      simpa using this
    have hs : s = -1 / 12 := by
      have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ha
      linear_combination this / 12
    refine ⟨hs, ?_⟩
    subst hs
    unfold PU at h1
    linear_combination (9 / 32) * h1
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num [P, PU]

/-- **The curve `{P_s(U) = 0}` has exactly one singular point**, `(−1/12, −243/8)`. -/
theorem singular_iff [CharZero K] (s U : K) :
    P s U = 0 ∧ PU s U = 0 ∧ Ps s U = 0 ↔ s = -1 / 12 ∧ U = -243 / 8 := by
  constructor
  · rintro ⟨h0, h1, -⟩
    exact (double_root_iff s U).mp ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [P, PU, Ps]

/-- **The Hessian at the singular point** `(P_ss, P_sU; P_Us, P_UU) = (59049/2, −324; −324, 32/9)`
(second derivatives `P_ss = 32U²`, `P_sU = −16(1 − 4s)U − 972`, `P_UU = 2(1 − 4s)²`): rank one,
determinant zero, so the point is not a node. -/
theorem hessian_at_cusp [CharZero K] :
    let s : K := -1 / 12
    let U : K := -243 / 8
    32 * U ^ 2 = 59049 / 2 ∧ -16 * (1 - 4 * s) * U - 972 = -324 ∧ 2 * (1 - 4 * s) ^ 2 = 32 / 9 ∧
      (59049 / 2 : K) * (32 / 9) - (-324) ^ 2 = 0 := by
  norm_num

/-- **Cusp normal form:** `4(1 − 4s)² P = 729(β² − α³)` with `α = 1 + 12s`, `β = ∂_U P/27`. -/
theorem cusp_normal_form [CharZero K] (s U : K) :
    4 * (1 - 4 * s) ^ 2 * P s U = 729 * ((PU s U / 27) ^ 2 - (1 + 12 * s) ^ 3) := by
  unfold P PU; field_simp; ring

/-- The coordinates `(α, β) = (1 + 12s, ∂_U P/27)` have Jacobian determinant
`12 · 2(1 − 4s)²/27 = (8/9)(1 − 4s)²`, which is `128/81 ≠ 0` at the cusp. -/
theorem cusp_coords_jacobian [CharZero K] (s : K) :
    12 * (2 * (1 - 4 * s) ^ 2 / 27) = 8 / 9 * (1 - 4 * s) ^ 2 ∧
      (8 / 9 : K) * (1 - 4 * (-1 / 12)) ^ 2 = 128 / 81 ∧ (128 / 81 : K) ≠ 0 := by
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- The factor `4(1 − 4s)²` is a unit near the cusp (it is `64/9` there). -/
theorem cusp_unit [CharZero K] : (4 : K) * (1 - 4 * (-1 / 12)) ^ 2 = 64 / 9 ∧ (64 / 9 : K) ≠ 0 := by
  norm_num

/-- `U_mid(s) = −27(1 − 36s)/(2(1 − 4s)²)`, the midpoint of the two roots. -/
def Umid (s : K) : K := -27 * (1 - 36 * s) / (2 * (1 - 4 * s) ^ 2)

/-- **`b² = 729(1 + 12s)³/(4(1 − 4s)⁴)` on the curve**, `b = U − U_mid(s)`: for `s ≠ 1/4`,
`(1 − 4s)² P_s(U) = (1 − 4s)⁴ b² − (729/4)(1 + 12s)³`. -/
theorem umid_form [CharZero K] (s U : K) (hs : 1 - 4 * s ≠ 0) :
    (1 - 4 * s) ^ 2 * P s U = (1 - 4 * s) ^ 4 * (U - Umid s) ^ 2 - 729 / 4 * (1 + 12 * s) ^ 3 := by
  unfold P Umid
  field_simp
  ring

end Curve

/-! ### Rank certificates -/

/-- `rank T = r` from `T = C D` (`C` with `r` columns) and `L T R = 1_r`. -/
theorem rank_eq_of_cert {m : Type} [Fintype m] [DecidableEq m] {r : ℕ}
    {T : Matrix m m ℚ} {C : Matrix m (Fin r) ℚ} {D : Matrix (Fin r) m ℚ}
    {Lm : Matrix (Fin r) m ℚ} {Rm : Matrix m (Fin r) ℚ}
    (h1 : T = C * D) (h2 : Lm * T * Rm = 1) : T.rank = r := by
  apply le_antisymm
  · calc T.rank = (C * D).rank := by rw [h1]
      _ ≤ C.rank := Matrix.rank_mul_le_left C D
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width C
      _ = r := Fintype.card_fin r
  · calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (1 : Matrix (Fin r) (Fin r) ℚ).rank := (Matrix.rank_one).symm
      _ = (Lm * T * Rm).rank := by rw [h2]
      _ ≤ (Lm * T).rank := Matrix.rank_mul_le_left _ _
      _ ≤ T.rank := Matrix.rank_mul_le_right _ _

/-! ### The ring at the caustic `s = −1/12` and at two generic values -/

namespace Caustic

/-- The value `s = -1/12`. -/
def sv : ℚ := -1/12

/-- Multiplication by `x` on `R_s ≅ ℚ¹⁰`, basis `1, x, E, xE, E², xE², E³, xE³, E⁴, E⁵`
(the grevlex standard monomials; the matrix acts on coordinate columns). -/
def MX : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, -8/3, 1, 0, 0, 0, 0, -81/160, 243/1280, 0;
      0, -16/9, 0, 0, 0, 0, 0, -27/80, 81/640, 0;
      0, 0, 0, -8/3, 1, 0, 0, 0, 0, -243/256;
      0, 0, 0, -16/9, 0, 0, 0, 0, 0, -243/128;
      0, 0, 0, 0, 0, -8/3, 1, 0, 0, 0;
      0, 0, 0, 0, 0, -16/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 16/15, -16/15, 0]

/-- Multiplication by `E` on `R_s ≅ ℚ¹⁰`. -/
def ME : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 243/1280, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 81/640, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, 2187/2048;
      0, 0, 0, 0, 1, 0, 0, 0, 0, 243/128;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, -16/15, 1, 0]

/-- The ten basis monomials, as operators on `R_s`. -/
def monoR : Fin 10 → Matrix (Fin 10) (Fin 10) ℚ :=
  ![1, MX, ME, ME * MX, ME * ME, ME * ME * MX, ME * ME * ME, ME * ME * ME * MX,
    ME * ME * ME * ME, ME * ME * ME * ME * ME]

/-- The columns `L·bₖ` (`k < 8`) spanning `L · R_s`, in the basis of `R_s`. -/
def J : Matrix (Fin 10) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      3, 0, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0;
      0, -6, 3, 0, 0, 0, 0, -729/640;
      0, -16/3, 2, 0, 0, 0, 0, -243/320;
      0, 0, 0, -6, 3, 0, 0, 0;
      0, 0, 0, -16/3, 2, 0, 0, 0;
      0, 0, 0, 0, 0, -6, 3, 0;
      0, 0, 0, 0, 0, -16/3, 2, 0;
      0, 0, 0, 0, 0, 0, 0, 16/15]

/-- A left inverse of `J`. -/
def Jl : Matrix (Fin 8) (Fin 10) ℚ :=
  !![0, 3/13, 2/13, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 1/2, -3/4, 0, 0, 0, 0, 0;
      0, 0, 0, 4/3, -3/2, 0, 0, 0, 0, 729/2048;
      0, 0, 0, 0, 0, 1/2, -3/4, 0, 0, 0;
      0, 0, 0, 0, 0, 4/3, -3/2, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1/2, -3/4, 0;
      0, 0, 0, 0, 0, 0, 0, 4/3, -3/2, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 15/16]

/-- Multiplication by `x` on the ambient ring `L · R_s ≅ ℚ⁸` (basis `L·bₖ`, `k < 8`). -/
def AX : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 27/64, 0, 0;
      0, -8/3, 1, 0, 0, 0, 0, 81/128;
      0, -16/9, 0, 0, 0, 0, 0, 27/16;
      0, 0, 0, -8/3, 1, 0, 0, 0;
      0, 0, 0, -16/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, -2/3, 1, 0]

/-- Multiplication by `E` on `L · R_s`. -/
def AE : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, -243/1024, 0;
      0, 1, 0, 0, 0, 0, 0, -243/256;
      0, 0, 1, 0, 0, 0, 0, -243/128;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, -9/8, 0]

/-- The ten monomials, as operators on `L · R_s`; they span the ring acting on `L · R_s`. -/
def monoA : Fin 10 → Matrix (Fin 8) (Fin 8) ℚ :=
  ![1, AX, AE, AE * AX, AE * AE, AE * AE * AX, AE * AE * AE, AE * AE * AE * AX,
    AE * AE * AE * AE, AE * AE * AE * AE * AE]

/-- **The model of `R_s`** at `s = -1/12`: `MX`, `ME` commute, satisfy the Batyrev relations
`x⁵ = EL` and `(x + E)E = sL²`, and `1` is a cyclic vector whose monomial images are the
standard basis. -/
theorem ring_model :
    MX * ME = ME * MX ∧
    MX * MX * MX * MX * MX = ME * (3 * MX + 2 * ME) ∧
    (MX + ME) * ME = sv • ((3 * MX + 2 * ME) * (3 * MX + 2 * ME)) ∧
    Matrix.of (fun i k => monoR k i 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`L · R_s` and the ambient operators**: the columns of `J` are `L·bₖ`, `J` is injective
(left inverse `Jl`), and `MX J = J AX`, `ME J = J AE`. So `AX`, `AE` are the matrices of `x`, `E`
on the eight-dimensional ambient ring `L · R_s`. -/
theorem ambient_model :
    J = Matrix.of (fun i k =>
      ((3 * MX + 2 * ME) * monoR (Fin.castLE (by decide) k) : Matrix (Fin 10) (Fin 10) ℚ) i 0) ∧
    Jl * J = 1 ∧ MX * J = J * AX ∧ ME * J = J * AE := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The trace form `(a, b) ↦ tr(ab)` of the ring acting on `L · R_s`, on the spanning set
`monoA`. -/
def traceForm : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of fun i j => (monoA i * monoA j).trace

/-- The trace form, explicitly. -/
theorem traceForm_eq : traceForm =
  !![8, 0, 0, 0, 0, -243/64, 729/256, 0, 0, 0;
      0, 0, 0, 81/16, -243/64, 0, 0, 0, 0, -59049/32768;
      0, 0, 0, -243/64, 729/256, 0, 0, 0, 0, 177147/131072;
      0, 81/16, -243/64, 0, 0, 0, 0, 19683/8192, -59049/32768, 0;
      0, -243/64, 729/256, 0, 0, 0, 0, -59049/32768, 177147/131072, 0;
      -243/64, 0, 0, 0, 0, 19683/8192, -59049/32768, 0, 0, 0;
      729/256, 0, 0, 0, 0, -59049/32768, 177147/131072, 0, 0, 0;
      0, 0, 0, 19683/8192, -59049/32768, 0, 0, 0, 0, -14348907/16777216;
      0, 0, 0, -59049/32768, 177147/131072, 0, 0, 0, 0, 43046721/67108864;
      0, -59049/32768, 177147/131072, 0, 0, 0, 0, -14348907/16777216, 43046721/67108864, 0] := by
  decide +kernel

/-- Rank certificate: `traceForm = C * D`. -/
def rkC : Matrix (Fin 10) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
      0, 1, 0, 0;
      0, -3/4, 0, 0;
      0, 0, 1, 0;
      0, 0, -3/4, 0;
      0, 0, 0, 1;
      0, 0, 0, -3/4;
      0, 243/512, 0, 0;
      0, -729/2048, 0, 0;
      0, 0, -729/2048, 0]

/-- Rank certificate: `traceForm = C * D`. -/
def rkD : Matrix (Fin 4) (Fin 10) ℚ :=
  !![8, 0, 0, 0, 0, -243/64, 729/256, 0, 0, 0;
      0, 0, 0, 81/16, -243/64, 0, 0, 0, 0, -59049/32768;
      0, 81/16, -243/64, 0, 0, 0, 0, 19683/8192, -59049/32768, 0;
      -243/64, 0, 0, 0, 0, 19683/8192, -59049/32768, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkL : Matrix (Fin 4) (Fin 10) ℚ :=
  !![1/2, 0, 0, 0, 0, 64/81, 0, 0, 0, 0;
      0, 0, 0, 16/81, 0, 0, 0, 0, 0, 0;
      0, 16/81, 0, 0, 0, 0, 0, 0, 0, 0;
      64/81, 0, 0, 0, 0, 32768/19683, 0, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkR : Matrix (Fin 10) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
      0, 1, 0, 0;
      0, 0, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 0;
      0, 0, 0, 1;
      0, 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0]

theorem traceForm_factor : traceForm = rkC * rkD := by
  rw [traceForm_eq]; decide +kernel

theorem traceForm_section : rkL * traceForm * rkR = 1 := by
  rw [traceForm_eq]; decide +kernel

/-- **At the caustic `s = −1/12` the trace form of the ambient ring has rank `4`** -/
theorem traceForm_rank : traceForm.rank = 4 :=
  rank_eq_of_cert traceForm_factor traceForm_section

end Caustic


namespace Caustic

/-- **`c₁⋆` on `L · R_{−1/12}`:** `((c₁⋆)³ + 243/8)(c₁⋆)² = 0`, `c₁⋆ = 3x`. With the
characteristic polynomial `λ²(λ³ + 243/8)²` this says that `c₁⋆` is semisimple on the
six-dimensional part, with `(c₁⋆)³ = −243/8 = U₊(−1/12) = U₋(−1/12)` there. -/
theorem c1_semisimple_part :
    ((3 * AX) * (3 * AX) * (3 * AX) + (243 / 8 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) *
      ((3 * AX) * (3 * AX)) = 0 ∧ (3 * AX) * (3 * AX) ≠ 0 := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  have := congrFun (congrFun h 3) 0
  revert this
  decide +kernel

end Caustic

namespace GenericA

/-- The value `s = -1/13`. -/
def sv : ℚ := -1/13

/-- Multiplication by `x` on `R_s ≅ ℚ¹⁰`, basis `1, x, E, xE, E², xE², E³, xE³, E⁴, E⁵`
(the grevlex standard monomials; the matrix acts on coordinate columns). -/
def MX : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, -25/9, 1, 0, 0, 0, 0, -54675/127159, 19683/127159, 0;
      0, -17/9, 0, 0, 0, 0, 0, -36450/127159, 13122/127159, 0;
      0, 0, 0, -25/9, 1, 0, 0, 0, 0, -73098/83521;
      0, 0, 0, -17/9, 0, 0, 0, 0, 0, -152407/83521;
      0, 0, 0, 0, 0, -25/9, 1, 0, 0, 0;
      0, 0, 0, 0, 0, -17/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 136408/127159, -135575/127159, 0]

/-- Multiplication by `E` on `R_s ≅ ℚ¹⁰`. -/
def ME : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 19683/127159, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 13122/127159, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, 1371663/1419857;
      0, 0, 0, 0, 1, 0, 0, 0, 0, 2567509/1419857;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, -135575/127159, 1, 0]

/-- The ten basis monomials, as operators on `R_s`. -/
def monoR : Fin 10 → Matrix (Fin 10) (Fin 10) ℚ :=
  ![1, MX, ME, ME * MX, ME * ME, ME * ME * MX, ME * ME * ME, ME * ME * ME * MX,
    ME * ME * ME * ME, ME * ME * ME * ME * ME]

/-- The columns `L·bₖ` (`k < 8`) spanning `L · R_s`, in the basis of `R_s`. -/
def J : Matrix (Fin 10) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      3, 0, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0;
      0, -19/3, 3, 0, 0, 0, 0, -124659/127159;
      0, -17/3, 2, 0, 0, 0, 0, -83106/127159;
      0, 0, 0, -19/3, 3, 0, 0, 0;
      0, 0, 0, -17/3, 2, 0, 0, 0;
      0, 0, 0, 0, 0, -19/3, 3, 0;
      0, 0, 0, 0, 0, -17/3, 2, 0;
      0, 0, 0, 0, 0, 0, 0, 138074/127159]

/-- A left inverse of `J`. -/
def Jl : Matrix (Fin 8) (Fin 10) ℚ :=
  !![0, 3/13, 2/13, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 6/13, -9/13, 0, 0, 0, 0, 0;
      0, 0, 0, 17/13, -19/13, 0, 0, 0, 0, 41553/138074;
      0, 0, 0, 0, 0, 6/13, -9/13, 0, 0, 0;
      0, 0, 0, 0, 0, 17/13, -19/13, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 6/13, -9/13, 0;
      0, 0, 0, 0, 0, 0, 0, 17/13, -19/13, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 127159/138074]

/-- Multiplication by `x` on the ambient ring `L · R_s ≅ ℚ⁸` (basis `L·bₖ`, `k < 8`). -/
def AX : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 3159/8122, 0, 0;
      0, -25/9, 1, 0, 0, 0, 0, 2979/4913;
      0, -17/9, 0, 0, 0, 0, 0, 8122/4913;
      0, 0, 0, -25/9, 1, 0, 0, 0;
      0, 0, 0, -17/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, -5627/8122, 1, 0]

/-- Multiplication by `E` on `L · R_s`. -/
def AE : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, -28431/138074, 0;
      0, 1, 0, 0, 0, 0, 0, -73098/83521;
      0, 0, 1, 0, 0, 0, 0, -152407/83521;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, -152407/138074, 0]

/-- The ten monomials, as operators on `L · R_s`; they span the ring acting on `L · R_s`. -/
def monoA : Fin 10 → Matrix (Fin 8) (Fin 8) ℚ :=
  ![1, AX, AE, AE * AX, AE * AE, AE * AE * AX, AE * AE * AE, AE * AE * AE * AX,
    AE * AE * AE * AE, AE * AE * AE * AE * AE]

/-- **The model of `R_s`** at `s = -1/13`: `MX`, `ME` commute, satisfy the Batyrev relations
`x⁵ = EL` and `(x + E)E = sL²`, and `1` is a cyclic vector whose monomial images are the
standard basis. -/
theorem ring_model :
    MX * ME = ME * MX ∧
    MX * MX * MX * MX * MX = ME * (3 * MX + 2 * ME) ∧
    (MX + ME) * ME = sv • ((3 * MX + 2 * ME) * (3 * MX + 2 * ME)) ∧
    Matrix.of (fun i k => monoR k i 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`L · R_s` and the ambient operators**: the columns of `J` are `L·bₖ`, `J` is injective
(left inverse `Jl`), and `MX J = J AX`, `ME J = J AE`. So `AX`, `AE` are the matrices of `x`, `E`
on the eight-dimensional ambient ring `L · R_s`. -/
theorem ambient_model :
    J = Matrix.of (fun i k =>
      ((3 * MX + 2 * ME) * monoR (Fin.castLE (by decide) k) : Matrix (Fin 10) (Fin 10) ℚ) i 0) ∧
    Jl * J = 1 ∧ MX * J = J * AX ∧ ME * J = J * AE := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The trace form `(a, b) ↦ tr(ab)` of the ring acting on `L · R_s`, on the spanning set
`monoA`. -/
def traceForm : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of fun i j => (monoA i * monoA j).trace

/-- The trace form, explicitly. -/
theorem traceForm_eq : traceForm =
  !![8, 0, 0, 0, 0, -305292/83521, 3974529/1419857, 0, 0, 0;
      0, 0, 0, 23907/4913, -305292/83521, 0, 0, 0, 0, -226370052831/118587876497;
      0, 0, 0, -305292/83521, 3974529/1419857, 0, 0, 0, 0, 3085757388129/2015993900449;
      0, 23907/4913, -305292/83521, 0, 0, 0, 0, 16820221782/6975757441, -226370052831/118587876497, 0;
      0, -305292/83521, 3974529/1419857, 0, 0, 0, 0, -226370052831/118587876497, 3085757388129/2015993900449, 0;
      -305292/83521, 0, 0, 0, 0, 16820221782/6975757441, -226370052831/118587876497, 0, 0, 0;
      3974529/1419857, 0, 0, 0, 0, -226370052831/118587876497, 3085757388129/2015993900449, 0, 0, 0;
      0, 0, 0, 16820221782/6975757441, -226370052831/118587876497, 0, 0, 0, 0, -188988658181289057/168377826559400929;
      0, 0, 0, -226370052831/118587876497, 3085757388129/2015993900449, 0, 0, 0, 0, 2644151627640125460/2862423051509815793;
      0, -226370052831/118587876497, 3085757388129/2015993900449, 0, 0, 0, 0, -188988658181289057/168377826559400929, 2644151627640125460/2862423051509815793, 0] := by
  decide +kernel

/-- Rank certificate: `traceForm = C * D`. -/
def rkC : Matrix (Fin 10) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, -73098/83521, -152407/83521, 0, 0, 0, 0;
      0, 1371663/1419857, 2567509/1419857, 0, 0, 0, 0;
      0, 0, 0, 1371663/1419857, 2567509/1419857, 0, 0]

/-- Rank certificate: `traceForm = C * D`. -/
def rkD : Matrix (Fin 7) (Fin 10) ℚ :=
  !![8, 0, 0, 0, 0, -305292/83521, 3974529/1419857, 0, 0, 0;
      0, 0, 0, 23907/4913, -305292/83521, 0, 0, 0, 0, -226370052831/118587876497;
      0, 0, 0, -305292/83521, 3974529/1419857, 0, 0, 0, 0, 3085757388129/2015993900449;
      0, 23907/4913, -305292/83521, 0, 0, 0, 0, 16820221782/6975757441, -226370052831/118587876497, 0;
      0, -305292/83521, 3974529/1419857, 0, 0, 0, 0, -226370052831/118587876497, 3085757388129/2015993900449, 0;
      -305292/83521, 0, 0, 0, 0, 16820221782/6975757441, -226370052831/118587876497, 0, 0, 0;
      3974529/1419857, 0, 0, 0, 0, -226370052831/118587876497, 3085757388129/2015993900449, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkL : Matrix (Fin 7) (Fin 10) ℚ :=
  !![1/2, 0, 0, 0, 0, 152407/56862, 69037/28431, 0, 0, 0;
      0, 0, 0, 101911/9477, 133076/9477, 0, 0, 0, 0, 0;
      0, 0, 0, 133076/9477, 177157/9477, 0, 0, 0, 0, 0;
      0, 101911/9477, 133076/9477, 0, 0, 0, 0, 0, 0, 0;
      0, 133076/9477, 177157/9477, 0, 0, 0, 0, 0, 0, 0;
      152407/56862, 0, 0, 0, 0, 227927649569/4849930566, 130239291770/2424965283, 0, 0, 0;
      69037/28431, 0, 0, 0, 0, 130239291770/2424965283, 153238800496/2424965283, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkR : Matrix (Fin 10) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0]

theorem traceForm_factor : traceForm = rkC * rkD := by
  rw [traceForm_eq]; decide +kernel

theorem traceForm_section : rkL * traceForm * rkR = 1 := by
  rw [traceForm_eq]; decide +kernel

/-- **At `s = −1/13` the trace form of the ambient ring has rank `7`** -/
theorem traceForm_rank : traceForm.rank = 7 :=
  rank_eq_of_cert traceForm_factor traceForm_section

end GenericA


namespace GenericB

/-- The value `s = 1/20`. -/
def sv : ℚ := 1/20

/-- Multiplication by `x` on `R_s ≅ ℚ¹⁰`, basis `1, x, E, xE, E², xE², E³, xE³, E⁴, E⁵`
(the grevlex standard monomials; the matrix acts on coordinate columns). -/
def MX : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 8/9, 1, 0, 0, 0, 0, 2187/6560, 19683/52480, 0;
      0, 16/9, 0, 0, 0, 0, 0, 729/3280, 6561/26240, 0;
      0, 0, 0, 8/9, 1, 0, 0, 0, 0, 153/256;
      0, 0, 0, 16/9, 0, 0, 0, 0, 0, -59/128;
      0, 0, 0, 0, 0, 8/9, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 16/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 208/205, -176/205, 0]

/-- Multiplication by `E` on `R_s ≅ ℚ¹⁰`. -/
def ME : Matrix (Fin 10) (Fin 10) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 19683/52480, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 6561/26240, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0, -531/2048;
      0, 0, 0, 0, 1, 0, 0, 0, 0, 53/64;
      0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, -176/205, 1, 0]

/-- The ten basis monomials, as operators on `R_s`. -/
def monoR : Fin 10 → Matrix (Fin 10) (Fin 10) ℚ :=
  ![1, MX, ME, ME * MX, ME * ME, ME * ME * MX, ME * ME * ME, ME * ME * ME * MX,
    ME * ME * ME * ME, ME * ME * ME * ME * ME]

/-- The columns `L·bₖ` (`k < 8`) spanning `L · R_s`, in the basis of `R_s`. -/
def J : Matrix (Fin 10) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      3, 0, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0;
      0, 14/3, 3, 0, 0, 0, 0, 45927/26240;
      0, 16/3, 2, 0, 0, 0, 0, 15309/13120;
      0, 0, 0, 14/3, 3, 0, 0, 0;
      0, 0, 0, 16/3, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 14/3, 3, 0;
      0, 0, 0, 0, 0, 16/3, 2, 0;
      0, 0, 0, 0, 0, 0, 0, 272/205]

/-- A left inverse of `J`. -/
def Jl : Matrix (Fin 8) (Fin 10) ℚ :=
  !![0, 3/13, 2/13, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, -3/10, 9/20, 0, 0, 0, 0, 0;
      0, 0, 0, 4/5, -7/10, 0, 0, 0, 0, -15309/34816;
      0, 0, 0, 0, 0, -3/10, 9/20, 0, 0, 0;
      0, 0, 0, 0, 0, 4/5, -7/10, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, -3/10, 9/20, 0;
      0, 0, 0, 0, 0, 0, 0, 4/5, -7/10, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 205/272]

/-- Multiplication by `x` on the ambient ring `L · R_s ≅ ℚ⁸` (basis `L·bₖ`, `k < 8`). -/
def AX : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1215/1088, 0, 0;
      0, 8/9, 1, 0, 0, 0, 0, 9/128;
      0, 16/9, 0, 0, 0, 0, 0, 17/16;
      0, 0, 0, 8/9, 1, 0, 0, 0;
      0, 0, 0, 16/9, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 2/17, 1, 0]

/-- Multiplication by `E` on `L · R_s`. -/
def AE : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 10935/17408, 0;
      0, 1, 0, 0, 0, 0, 0, 153/256;
      0, 0, 1, 0, 0, 0, 0, -59/128;
      0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 1, -59/136, 0]

/-- The ten monomials, as operators on `L · R_s`; they span the ring acting on `L · R_s`. -/
def monoA : Fin 10 → Matrix (Fin 8) (Fin 8) ℚ :=
  ![1, AX, AE, AE * AX, AE * AE, AE * AE * AX, AE * AE * AE, AE * AE * AE * AX,
    AE * AE * AE * AE, AE * AE * AE * AE * AE]

/-- **The model of `R_s`** at `s = 1/20`: `MX`, `ME` commute, satisfy the Batyrev relations
`x⁵ = EL` and `(x + E)E = sL²`, and `1` is a cyclic vector whose monomial images are the
standard basis. -/
theorem ring_model :
    MX * ME = ME * MX ∧
    MX * MX * MX * MX * MX = ME * (3 * MX + 2 * ME) ∧
    (MX + ME) * ME = sv • ((3 * MX + 2 * ME) * (3 * MX + 2 * ME)) ∧
    Matrix.of (fun i k => monoR k i 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`L · R_s` and the ambient operators**: the columns of `J` are `L·bₖ`, `J` is injective
(left inverse `Jl`), and `MX J = J AX`, `ME J = J AE`. So `AX`, `AE` are the matrices of `x`, `E`
on the eight-dimensional ambient ring `L · R_s`. -/
theorem ambient_model :
    J = Matrix.of (fun i k =>
      ((3 * MX + 2 * ME) * monoR (Fin.castLE (by decide) k) : Matrix (Fin 10) (Fin 10) ℚ) i 0) ∧
    Jl * J = 1 ∧ MX * J = J * AX ∧ ME * J = J * AE := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The trace form `(a, b) ↦ tr(ab)` of the ring acting on `L · R_s`, on the spanning set
`monoA`. -/
def traceForm : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of fun i j => (monoA i * monoA j).trace

/-- The trace form, explicitly. -/
theorem traceForm_eq : traceForm =
  !![8, 0, 0, 0, 0, -75/64, 1095/256, 0, 0, 0;
      0, 0, 0, 105/16, -75/64, 0, 0, 0, 0, -87555/32768;
      0, 0, 0, -75/64, 1095/256, 0, 0, 0, 0, 504105/131072;
      0, 105/16, -75/64, 0, 0, 0, 0, 36555/8192, -87555/32768, 0;
      0, -75/64, 1095/256, 0, 0, 0, 0, -87555/32768, 504105/131072, 0;
      -75/64, 0, 0, 0, 0, 36555/8192, -87555/32768, 0, 0, 0;
      1095/256, 0, 0, 0, 0, -87555/32768, 504105/131072, 0, 0, 0;
      0, 0, 0, 36555/8192, -87555/32768, 0, 0, 0, 0, -56534025/16777216;
      0, 0, 0, -87555/32768, 504105/131072, 0, 0, 0, 0, 260232225/67108864;
      0, -87555/32768, 504105/131072, 0, 0, 0, 0, -56534025/16777216, 260232225/67108864, 0] := by
  decide +kernel

/-- Rank certificate: `traceForm = C * D`. -/
def rkC : Matrix (Fin 10) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 153/256, -59/128, 0, 0, 0, 0;
      0, -531/2048, 53/64, 0, 0, 0, 0;
      0, 0, 0, -531/2048, 53/64, 0, 0]

/-- Rank certificate: `traceForm = C * D`. -/
def rkD : Matrix (Fin 7) (Fin 10) ℚ :=
  !![8, 0, 0, 0, 0, -75/64, 1095/256, 0, 0, 0;
      0, 0, 0, 105/16, -75/64, 0, 0, 0, 0, -87555/32768;
      0, 0, 0, -75/64, 1095/256, 0, 0, 0, 0, 504105/131072;
      0, 105/16, -75/64, 0, 0, 0, 0, 36555/8192, -87555/32768, 0;
      0, -75/64, 1095/256, 0, 0, 0, 0, -87555/32768, 504105/131072, 0;
      -75/64, 0, 0, 0, 0, 36555/8192, -87555/32768, 0, 0, 0;
      1095/256, 0, 0, 0, 0, -87555/32768, 504105/131072, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkL : Matrix (Fin 7) (Fin 10) ℚ :=
  !![1/2, 0, 0, 0, 0, -3776/10935, -8704/10935, 0, 0, 0;
      0, 0, 0, 584/3645, 32/729, 0, 0, 0, 0, 0;
      0, 0, 0, 32/729, 896/3645, 0, 0, 0, 0, 0;
      0, 584/3645, 32/729, 0, 0, 0, 0, 0, 0, 0;
      0, 32/729, 896/3645, 0, 0, 0, 0, 0, 0, 0;
      -3776/10935, 0, 0, 0, 0, 223203328/358722675, 292831232/358722675, 0, 0, 0;
      -8704/10935, 0, 0, 0, 0, 292831232/358722675, 614268928/358722675, 0, 0, 0]

/-- Rank certificate: `Lm * traceForm * Rm = 1`. -/
def rkR : Matrix (Fin 10) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0]

theorem traceForm_factor : traceForm = rkC * rkD := by
  rw [traceForm_eq]; decide +kernel

theorem traceForm_section : rkL * traceForm * rkR = 1 := by
  rw [traceForm_eq]; decide +kernel

/-- **At `s = 1/20` the trace form of the ambient ring has rank `7`** -/
theorem traceForm_rank : traceForm.rank = 7 :=
  rank_eq_of_cert traceForm_factor traceForm_section

end GenericB


/-! ### Euler-form data of the merging pairs -/

open BlowupPoint

/-- The Euler matrix `χ(Gᵢ, Gⱼ)` of the regime-A basis
`j_*O_E(−1), π^*O(−1), F₀, π^*v₁, π^*Ψv₁, O, π^*O(1), j_*O_E`. -/
def gramA : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j ↦ chiB (seqA i) (seqA j)

/-- **The Euler matrix of the regime-A basis** (the integer matrix of the path tracking). -/
theorem gramA_eq : gramA = !![1, -1, -4, 9, 0, -1, -1, 3; 0, 1, 1, -9, -9, 6, 21, 1;
    0, 0, 1, 0, -9, 5, 20, -2; 0, 0, 0, -18, 9, -18, -99, -9; 0, 0, 0, 9, -18, 9, 36, 0;
    0, 0, 0, 0, 0, 1, 6, 1; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gramA, seqA, F0, pv, v1, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4]

/-- The mutated class `π^*O(−1) − 6·O` (upper path, carries `ξ₁`). -/
def mU1 : BR := pO (-1) - BR.cst 6 * pO 0
/-- The mutated class `F₀ − 5·O` (upper path, carries `η₀`). -/
def mU2 : BR := F0 - BR.cst 5 * pO 0
/-- The mutated class `π^*O(1) − π^*Ψv₁ − 6·O` (lower path, carries `ξ₂`). -/
def mL : BR := pO 1 - pv w1 - BR.cst 6 * pO 0

/-- **The merging pairs through `Im s > 0`** (from the path tracking):
`(ξ₂, η₁) ↦ (π^*O(1), j_*O_E)`, `χ = 1`; `(η₂, ξ₀) ↦ (j_*O_E(−1), O)`, `χ = −1`;
`(ξ₁, η₀) ↦ (π^*O(−1) − 6O, F₀ − 5O)`, `χ = 1`; reverse pairings `0`; the mutated classes are
exceptional (`χ = 1`). -/
theorem merging_upper :
    chiB (pO 1) (jO 0) = 1 ∧ chiB (jO 0) (pO 1) = 0 ∧
    chiB (jO (-1)) (pO 0) = -1 ∧ chiB (pO 0) (jO (-1)) = 0 ∧
    chiB mU1 mU2 = 1 ∧ chiB mU2 mU1 = 0 ∧ chiB mU1 mU1 = 1 ∧ chiB mU2 mU2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [mU1, mU2, F0, jO, pO, gchi, Pchi, binom4]

/-- **The merging pairs through `Im s < 0`**: `(ξ₀, η₁) ↦ (O, j_*O_E)`, `χ = 1`;
`(η₂, ξ₁) ↦ (j_*O_E(−1), π^*O(−1))`, `χ = −1`; `(η₀, ξ₂) ↦ (F₀, π^*O(1) − π^*Ψv₁ − 6O)`,
`χ = −1`; reverse pairings `0`; the mutated class is exceptional. -/
theorem merging_lower :
    chiB (pO 0) (jO 0) = 1 ∧ chiB (jO 0) (pO 0) = 0 ∧
    chiB (jO (-1)) (pO (-1)) = -1 ∧ chiB (pO (-1)) (jO (-1)) = 0 ∧
    chiB F0 mL = -1 ∧ chiB mL F0 = 0 ∧ chiB mL mL = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [mL, F0, pv, w1, jO, pO, Fin.sum_univ_five, gchi, Pchi, binom4]

/-! ### The anticanonical divisor `D ∈ |−K_X̃| = |3x|` -/

/-- `ch ω_X̃ = e^{−3x} = ch O(−3H + 3E)`. -/
def omega : BR := chLB (-3) 3

/-- **Serre duality on ambient classes:** `χ(a, b ⊗ ω_X̃) = χ(b, a)` (`dim X̃ = 4`). -/
theorem serre (a b : BR) : chiB a (omega * b) = chiB b a := by
  simp only [omega, chiB, intY, tdL_eq, chLB_eq, dual]
  simp
  ring

/-- `χ_D(i^*a, i^*b) := χ_X̃(a, i_*i^*b)` (adjunction), with `ch(i_*i^*b) = ch(b)(1 − e^{−3x})`
for `D ∈ |3x|` (from the triangle `b ⊗ ω_X̃ → b → i_*i^*b`). -/
def chiD (a b : BR) : ℚ := chiB a (b * (1 - omega))

/-- **`χ_D(i^*a, i^*b) = χ(a, b) − χ(b, a)`** (`rem:blp-A2`). -/
theorem chiD_eq (a b : BR) : chiD a b = chiB a b - chiB b a := by
  rw [chiD, mul_sub, mul_one, chiB_sub_right, mul_comm b omega, serre]

/-- `χ_D` is antisymmetric. -/
theorem chiD_antisymm (a b : BR) : chiD a b = -chiD b a := by
  rw [chiD_eq, chiD_eq]; ring

/-- `χ_D(i^*G, i^*G) = 0`, the Euler characteristic `1 − 0 + 0 − 1` of a spherical object of a
Calabi–Yau threefold. -/
theorem chiD_self (a : BR) : chiD a a = 0 := by
  rw [chiD_eq]; ring

/-- For a pair with `χ(G₂, G₁) = 0` (an exceptional pair), `χ_D(i^*G₁, i^*G₂) = χ(G₁, G₂)`. -/
theorem chiD_exc_pair {a b : BR} (h : chiB b a = 0) : chiD a b = chiB a b := by
  rw [chiD_eq, h, sub_zero]

/-- **`χ_D(O_D(H), O_S) = 1`, `χ_D(O_S, O_D(H)) = −1`, `χ_D(O_D(H), O_S(1)) = 4`**
(`O_S = i^*j_*O_E`, `S = D ∩ E`): the Euler-characteristic form of
`RHom_D(O_D(H), O_S) = ℂ` in degree `0` (`rem:blp-A2`), and the pairing that shows that the
rank-two lattice is not an orthogonal summand. -/
theorem chiD_pair : chiD (pO 1) (jO 0) = 1 ∧ chiD (jO 0) (pO 1) = -1 ∧ chiD (pO 1) (jO 1) = 4 := by
  simp only [chiD_eq, chi_pO_jO, chi_jO_pO]; norm_num

/-- **Twist = mutation on classes:** `[O_S] − χ_D(O_D(H), O_S)[O_D(H)] = −[O(H − E)]`, the class
of the restriction of the left mutation `L_{π^*O(1)} j_*O_E = O(H − E)[1]` (`rem:blp-A2`). -/
theorem twist_class : jO 0 - BR.cst (chiD (pO 1) (jO 0)) * pO 1 = -chLB 1 (-1) := by
  rw [(chiD_pair).1, pO_one_eq]
  ext <;> simp [BR.cst]

/-- **Braid relation for transvections.** For an alternating bilinear form `ω` with
`ω a b = 1`, `t_v y = y − ω v y • v` satisfies `t_a (t_b (t_a y)) = t_b (t_a (t_b y))`. -/
theorem transvection_braid {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ω : M →ₗ[R] M →ₗ[R] R) (halt : ∀ v, ω v v = 0) (a b : M) (hab : ω a b = 1) (y : M) :
    let t : M → M → M := fun v y => y - ω v y • v
    t a (t b (t a y)) = t b (t a (t b y)) := by
  intro t
  have hba : ω b a = -1 := by
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    linear_combination h - hab
  simp only [t, map_sub, map_smul, smul_eq_mul, halt, hab, hba]
  module

end K3Atoms.BlowupPointA2
