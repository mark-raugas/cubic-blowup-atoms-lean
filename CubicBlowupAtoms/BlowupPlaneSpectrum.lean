/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.PolyRootCert

/-!
# The plane blow-up of a cubic fourfold: the spectrum of `c₁⋆`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the blow-up
`X̃ = Bl_P X` of a cubic fourfold `X ∈ 𝒞₈` along a plane `P ⊂ X`, a case not treated in
arXiv:2608.12191: the exact statements of Lemma `lem:blpl-spectrum` and the algebraic part of the
mirror minimum in `lem:blpl-H1`, and the frame minor of `lem:blpl-frame`.

With `q = 1`, `Q' = σ` the Batyrev ring is `R_σ = ℚ[σ][H, f]/(f³ − EL, H³E − σL²)`,
`E = H − f`, `L = 2H + f`, and `c₁⋆` acts on the ambient quantum ring `L·R_σ` as multiplication
by `L`, with characteristic polynomial `λ³P₆(λ)`,
`P₆ = λ⁶ + 3λ⁵ + (3 − 48σ)λ⁴ + (1 − 960σ)λ³ + (768σ² − 2424σ)λ² − (13056σ² + 2268σ)λ
  − 4096σ³ + 3456σ² − 729σ`.

## Main definitions

* `P6`, `dP6` (`∂_λP₆`), `Ccub` (the cubic factor of the discriminant), `Dpl` (`Δ(σ)` of
  `lem:blpl-H0`), `P6L` (`P₆` as a coefficient list), `P6poly σ ∈ K[X]`;
* `rel1`, `rel2` (the Batyrev relations), `MH`, `Mf`, `ML` (multiplication by `H`, `f`, `L` on
  `R_σ` in the monomial basis `Hⁱfʲ`, `i ≤ 3`, `j ≤ 2`), the commutative subalgebra
  `Algebra.adjoin ℚ {MH σ, Mf σ}` of `12 × 12` matrices they generate (formed in
  `jordan_witness`), `e0`, `hw1`–`hw8` (Horner vectors);
* `sOf a = a³(3a − 1)³/(1 − 2a)⁶`, `TOf a = (3a − 1)/(1 − 2a)³`, `gOf a = a(3a − 1)/(1 − 2a)²`,
  `W0P`, `W1P` (the mirror Laurent polynomials on the positive real locus);
* `frameCols σ` (the coordinates of the nine `L·fᵃHᵇ` of `lem:blpl-frame`), `frameRows`,
  `frameMinor σ` (a `9 × 9` minor).

## Main results

* `P6_at_zero` (`P₆(0) = −σ(64σ − 27)²`), `P6_at_neg_one`, `P6_sigma_zero`
  (`P₆ = λ³(λ + 1)³` at `σ = 0`), `disc_bezout`
  (`𝒜·P₆ + ℬ·∂_λP₆ = −3¹⁸σ⁴(64σ + 1)³C(σ)²`, the resultant `−disc_λ P₆`), `Ccub_pos`, `disc_pos`,
  `P6poly_separable`, `P6_simple_roots` (for `σ > 0` the roots are simple), `P6_zero_iff`
  (`0` is a root only at `σ ∈ {0, σ_c}`, `σ_c = 27/64`), `P6_at_zero_nonpos`, `dP6_at_zero_neg`,
  `exists_pos_root`, `exists_neg_root` (two real roots of opposite signs for `σ > 0`, `σ ≠ σ_c`),
  `Dpl_ne_zero` (`Δ ≠ 0` on `(0, σ_c)`);
* `batyrev_annihilator` (`L³P₆(L) = 0` in every commutative ring with the Batyrev relations),
  `annihilator_mem`, `MH_mul_Mf`, `rel1_mats`, `rel2_mats`, `horner_vec`
  (`L²P₆(L)·1 = 9(64σ − 27)(σf² + 10σHf + 4σHf² + 16σH² − H³f²)` in `R_σ`),
  `jordan_witness`, `jordan_not_mem` (`L²P₆(L) ∉ (f³ − EL, H³E − σL²)` for `σ ≠ σ_c`; with
  the characteristic polynomial, for `0 < σ < σ_c` the minimal polynomial of `L` on `L·R_σ` is
  `λ²P₆(λ)`);
* `P6_sOf_TOf` (`P₆(σ(a), T(a)) = 0`), `crit_point` (the critical point of `W₀` on
  `{W₁ = 1}` and its value `T(a)`), `sOf_eq`, `hasDerivAt_gOf`, `gOf_strictMonoOn`
  (`σ^{1/3} = g(a)` increases on `(1/3, 1/2)`), `TOf_pos`;
* `frame_steps`, `frameMinor_eq`, `frame_det` (the minor is the constant `72`),
  `frame_linearIndependent` (the nine `L·fᵃHᵇ` are linearly independent for every rational
  `σ`: the check in the proof of `lem:blpl-frame`).

## Implementation notes

That the twelve monomials `Hⁱfʲ` are a basis of `R_σ` (the Gröbner basis `{f³ − EL, H³E − σL²}`,
whose leading monomials `f³`, `H⁴` are coprime) is used only to build the matrices `M_H`, `M_f`;
the statements about them (commutation, relations, the Horner vectors) are checked directly, and
`jordan_not_mem` needs only that they give a commutative ring in which the relations hold. Not
formalized: the characteristic polynomial `λ³P₆` of `L` on `L·R_σ` (`dim = 9`), the count of
exactly two real roots for every `σ > 0` (continuity of the roots in `σ`; the count at
`σ = 1/20` is `K3Atoms.BlowupPlane.P6_twenty_roots`), the Puiseux expansions as `σ → 0`, the
resultant `Res_a = −P₆(T)` and the uniqueness of the positive root, and the maximal real part
(item (3) of `lem:blpl-spectrum`).

## References

* arXiv:2608.12191v4, Conjecture `conj:selection-rule`
* [Hassett, *Special cubic fourfolds*], [Kuznetsov, *Derived categories of cubic fourfolds*]
-/

@[expose] public section

namespace K3Atoms.BlowupPlane

open PolyRootCert

section Poly

variable {R : Type*} [CommRing R]

/-- The spectrum polynomial `P₆(σ, λ)` of `c₁⋆` on `H^•_amb(X̃)` (the characteristic
polynomial is `λ³P₆(λ)`). -/
def P6 (σ l : R) : R :=
  l ^ 6 + 3 * l ^ 5 + (3 - 48 * σ) * l ^ 4 + (1 - 960 * σ) * l ^ 3 +
    (768 * σ ^ 2 - 2424 * σ) * l ^ 2 - (13056 * σ ^ 2 + 2268 * σ) * l -
    4096 * σ ^ 3 + 3456 * σ ^ 2 - 729 * σ

/-- `∂_λ P₆`. -/
def dP6 (σ l : R) : R :=
  6 * l ^ 5 + 15 * l ^ 4 + 4 * (3 - 48 * σ) * l ^ 3 + 3 * (1 - 960 * σ) * l ^ 2 +
    2 * (768 * σ ^ 2 - 2424 * σ) * l - (13056 * σ ^ 2 + 2268 * σ)

/-- The cubic factor `C(σ) = 16777216σ³ + 37289984σ² + 48896σ + 27` of the discriminant. -/
def Ccub (σ : R) : R := 16777216 * σ ^ 3 + 37289984 * σ ^ 2 + 48896 * σ + 27

/-- `Δ(σ) = σ(64σ − 27)(64σ + 1)(128σ + 63)C(σ)` (`lem:blpl-H0`). -/
def Dpl (σ : R) : R := σ * (64 * σ - 27) * (64 * σ + 1) * (128 * σ + 63) * Ccub σ

/-- **`P₆(0) = −σ(64σ − 27)²`:** a nonzero eigenvalue reaches the `K3` block only at `σ = 0`
and `σ_c = 27/64`. -/
theorem P6_at_zero (σ : R) : P6 σ 0 = -σ * (64 * σ - 27) ^ 2 := by simp only [P6]; ring

/-- **`P₆(−1) = −σ(4096σ² − 17280σ − 27)`.** -/
theorem P6_at_neg_one (σ : R) : P6 σ (-1) = -σ * (4096 * σ ^ 2 - 17280 * σ - 27) := by
  simp only [P6]; ring

/-- **`P₆ = λ³(λ + 1)³` at `σ = 0`:** the `ξ`-triple tends to `0`, the `η`-triple to `−1`. -/
theorem P6_sigma_zero (l : R) : P6 0 l = l ^ 3 * (l + 1) ^ 3 := by simp only [P6]; ring

/-! ### The discriminant -/

/-- `P₆(σ, λ)` as a coefficient list (coefficients in `λ` of polynomials in `σ`). -/
def P6L : List (List ℤ) := [
  [0, -729, 3456, -4096],
  [0, -2268, -13056],
  [0, -2424, 768],
  [1, -960],
  [3, -48],
  [3],
  [1]]

/-- The Bézout cofactor of `P₆` in `disc_bezout`. -/
def discA : List (List ℤ) := [
  [0, 0, 0, 387420489, -52865505873216, -186148194497740800, -76859816641548779520,
    -17588624373545416261632, -683761809722944927039488, -13000706107721882303201280,
    5789030177895995355955200],
  [0, 0, 0, -803538792, -67578683792256, -174006686005198848, -47355700082618400768,
    -15763402674546589827072, -241407896232244260372480, -5641359422631351869767680,
    140013753139810120237056],
  [0, 0, 0, 72720260676, 255649616522496, 98899179840700416, 17807026286896349184,
    -1938151957344383139840, 30709521914810742079488, -375613818519298303328256],
  [0, 0, 0, 219136507704, 674262410042880, 235699187646431232, 62125845438070259712,
    2663031779733238972416, 37217447827916023922688, -4712001307589763661824],
  [0, 0, 0, 134764934544, 380154355550208, 115617860793925632, 40187931858843992064,
    156781851542990880768, 10728217262815979765760]]

/-- The Bézout cofactor of `∂_λP₆` in `disc_bezout`. -/
def discB : List (List ℤ) := [
  [0, 0, 0, 0, 17468015008032, 60492736493402112, 24846258369668382720, 5760480334320960012288,
    213684320150457226887168, 5065213837154564349886464, 15381991697104812776620032,
    373370008372826987298816],
  [0, 0, 0, -129140163, 37245477031776, 112770462974588928, 39169116017894227968,
    10503975767308662472704, 325342802476357128290304, 5855376839164469081800704,
    -2311124450865455510323200],
  [0, 0, 0, 396986427, 20241116661312, 56833884285198336, 16958886132549943296,
    5902055916978032345088, 57183413933987642474496, 1828705269374122563993600,
    -35900962343541056471040],
  [0, 0, 0, -24766213482, -82597665617280, -30293639796105216, -6162180044752945152,
    214806406684169207808, -7354613648062817501184, 91603549229691476901888],
  [0, 0, 0, -47753162496, -144056597969664, -48918019673899008, -13703301894582042624,
    -456903784250789068800, -7096926076554002300928, 785333551264960610304],
  [0, 0, 0, -22460822424, -63359059258368, -19269643465654272, -6697988643140665344,
    -26130308590498480128, -1788036210469329960960]]

theorem ev2_P6L (σ l : R) : ev2 P6L σ l = P6 σ l := by
  simp only [P6L, ev2_cons, ev2_nil, ev_cons, ev_nil, P6]; push_cast; ring

theorem ev2_dP6L (σ l : R) : ev2 (derivY P6L) σ l = dP6 σ l := by
  have : derivY P6L =
      [[0, -2268, -13056], [0, -4848, 1536], [3, -2880], [12, -192], [15], [6], []] := by
    decide
  rw [this]; simp only [ev2_cons, ev2_nil, ev_cons, ev_nil, dP6]; push_cast; ring

/-- **The discriminant as a Bézout identity:** `𝒜·P₆ + ℬ·∂_λP₆ = −3¹⁸σ⁴(64σ + 1)³C(σ)²`
(`disc_λ P₆ = 3¹⁸σ⁴(64σ + 1)³C(σ)²`). -/
theorem disc_bezout (σ l : R) :
    ev2 discA σ l * P6 σ l + ev2 discB σ l * dP6 σ l =
      -(3 ^ 18 * σ ^ 4 * (64 * σ + 1) ^ 3 * Ccub σ ^ 2) := by
  have h : bez2 discA P6L discB (derivY P6L)
      [mul1 [-387420489] (mul1 (pow1 [0, 1] 4) (mul1 (pow1 [1, 64] 3)
        (pow1 [27, 48896, 37289984, 16777216] 2)))] = true := by decide +kernel
  rw [← ev2_P6L, ← ev2_dP6L, ev2_of_bez2 h σ l]
  simp only [ev2_cons, ev2_nil, mul_zero, add_zero, ev_mul1, ev_pow1, ev_cons, ev_nil, Ccub]
  push_cast; ring

/-! ### The annihilator -/

/-- The Batyrev relation `f³ − EL` (`E = H − f`, `L = 2H + f`). -/
def rel1 (H f : R) : R := f ^ 3 - (H - f) * (2 * H + f)
/-- The Batyrev relation `H³E − σL²`. -/
def rel2 (σ H f : R) : R := H ^ 3 * (H - f) - σ * (2 * H + f) ^ 2

/-- **The annihilator of `L` on `L·R_σ`:** in every commutative ring with the Batyrev relations,
`L³P₆(L) = 0`; so `λ²P₆(λ)` annihilates `L·R_σ` and its eigenvalues are roots of `λP₆(λ)`. -/
theorem batyrev_annihilator (σ H f : R) (h1 : rel1 H f = 0) (h2 : rel2 σ H f = 0) :
    (2 * H + f) ^ 3 * P6 σ (2 * H + f) = 0 := by
  simp only [rel1, rel2] at h1 h2
  simp only [P6]
  linear_combination (12800*H^6 + 4032*H^5*f + 17952*H^5 + 2016*H^4*f^2 + 960*H^4*f + 2560*H^4*σ +
      6340*H^4 + 672*H^3*f^3 + 564*H^3*f^2 - 6016*H^3*f*σ + 158*H^3*f - 37248*H^3*σ + 729*H^3 +
      144*H^2*f^4 + 176*H^2*f^3 - 4032*H^2*f^2*σ + 51*H^2*f^2 - 35712*H^2*f*σ + 6144*H^2*σ^2 -
      7344*H^2*σ + 18*H*f^5 + 29*H*f^4 - 672*H*f^3*σ + 11*H*f^3 - 10800*H*f^2*σ + 4608*H*f*σ^2 -
      6696*H*f*σ + f^6 + 2*f^5 - 48*f^4*σ + f^4 - 912*f^3*σ + 768*f^2*σ^2 - 1512*f^2*σ) * h1 +
      (512*H^5 + 2816*H^4*f + 26368*H^4 + 7424*H^3*f^2 + 24704*H^3*f - 4096*H^3*σ + 36288*H^3 +
      17280*H^2*f^2 - 12288*H^2*f*σ + 21600*H^2*f + 49152*H^2*σ + 12744*H^2 - 3072*H*f^2*σ +
      5832*H*f^2 + 54528*H*f*σ + 6912*H*f + 8192*H*σ^2 - 6912*H*σ + 1458*H + 13824*f^2*σ + 756*f^2 +
      4096*f*σ^2 - 3456*f*σ + 729*f) * h2

end Poly

/-! ### Real facts -/

/-- **`C(σ) > 0` for `σ ≥ 0`** (all coefficients positive). -/
theorem Ccub_pos {σ : ℝ} (h : 0 ≤ σ) : 0 < Ccub σ := by unfold Ccub; positivity

/-- **The discriminant is positive for `σ > 0`.** -/
theorem disc_pos {σ : ℝ} (h : 0 < σ) : 0 < 3 ^ 18 * σ ^ 4 * (64 * σ + 1) ^ 3 * Ccub σ ^ 2 := by
  have := Ccub_pos h.le
  positivity

/-- **`Δ(σ) ≠ 0` on `(0, σ_c)`:** each factor has a sign there. -/
theorem Dpl_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 27 / 64) : Dpl σ ≠ 0 := by
  have hC := Ccub_pos h0.le
  have : 64 * σ - 27 < 0 := by linarith
  unfold Dpl
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0.ne' this.ne) (by linarith))
    (by linarith)) hC.ne'

section Separable

open Polynomial

variable {K : Type*} [Field K]

/-- `P₆ ∈ K[X]`. -/
noncomputable def P6poly (σ : K) : K[X] := P6 (C σ) X

theorem derivative_P6poly (σ : K) : derivative (P6poly σ) = dP6 (C σ) X := by
  simp only [P6poly, P6, dP6]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
    derivative_X, derivative_ofNat, derivative_pow, map_natCast]
  simp
  ring

/-- **The roots of `P₆` are simple off the zeros of the discriminant.** -/
theorem P6poly_separable {σ : K} (h : -(3 ^ 18 * σ ^ 4 * (64 * σ + 1) ^ 3 * Ccub σ ^ 2) ≠ 0) :
    (P6poly σ).Separable := by
  set d := -(3 ^ 18 * σ ^ 4 * (64 * σ + 1) ^ 3 * Ccub σ ^ 2) with hd
  refine ⟨C d⁻¹ * ev2 discA (C σ) X, C d⁻¹ * ev2 discB (C σ) X, ?_⟩
  rw [derivative_P6poly, P6poly, mul_assoc, mul_assoc, ← mul_add, disc_bezout]
  have : -(3 ^ 18 * C σ ^ 4 * (64 * C σ + 1) ^ 3 * Ccub (C σ) ^ 2) = C d := by
    simp [hd, Ccub, map_add, map_mul, map_pow, map_ofNat]
  rw [this, ← C_mul, inv_mul_cancel₀ h, C_1]

/-- **For `σ > 0` the six roots of `P₆` are simple**. -/
theorem P6_simple_roots {σ : ℝ} (h : 0 < σ) : (P6poly σ).Separable :=
  P6poly_separable (neg_ne_zero.mpr (disc_pos h).ne')

end Separable

/-- **`0` is a root of `P₆` only at `σ = 0` and `σ_c = 27/64`.** -/
theorem P6_zero_iff {σ : ℝ} : P6 σ 0 = 0 ↔ σ = 0 ∨ σ = 27 / 64 := by
  rw [P6_at_zero]
  constructor
  · intro h
    have : σ * (64 * σ - 27) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- **`P₆(0) ≤ 0` for `σ ≥ 0`**, with equality only at `0` and `σ_c`: the real root `η₀ ≤ 0`
touches `0` at `σ_c` and returns. -/
theorem P6_at_zero_nonpos {σ : ℝ} (h : 0 ≤ σ) : P6 σ 0 ≤ 0 := by
  rw [P6_at_zero]; nlinarith [sq_nonneg (64 * σ - 27), mul_nonneg h (sq_nonneg (64 * σ - 27))]

/-- **`∂_λP₆(σ, 0) = −(13056σ² + 2268σ) < 0` for `σ > 0`:** at `σ_c` the root `0` is simple. -/
theorem dP6_at_zero_neg {σ : ℝ} (h : 0 < σ) : dP6 σ 0 < 0 := by
  simp only [dP6]; nlinarith [sq_nonneg σ]

theorem continuous_P6 (σ : ℝ) : Continuous (fun l : ℝ ↦ P6 σ l) := by unfold P6; fun_prop

theorem P6_ge_pos {σ l : ℝ} (hσ : 0 ≤ σ) (hl : 1 ≤ l) :
    l ^ 5 * (l - (6429 * σ + 13056 * σ ^ 2 + 4096 * σ ^ 3)) ≤ P6 σ l := by
  have h0 : (0 : ℝ) ≤ l := by linarith
  have p1 : l ≤ l ^ 5 := by nlinarith [pow_le_pow_right₀ hl (show 1 ≤ 5 by norm_num)]
  have p2 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p3 : l ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p4 : l ^ 4 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p0 : 1 ≤ l ^ 5 := one_le_pow₀ hl
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hσ3 : 0 ≤ σ ^ 3 := pow_nonneg hσ 3
  simp only [P6]
  nlinarith [mul_nonneg hσ (sub_nonneg.mpr p4), mul_nonneg hσ (sub_nonneg.mpr p3),
    mul_nonneg hσ (sub_nonneg.mpr p2), mul_nonneg hσ (sub_nonneg.mpr p1),
    mul_nonneg hσ (sub_nonneg.mpr p0), mul_nonneg hσ2 (sub_nonneg.mpr p1),
    mul_nonneg hσ3 (sub_nonneg.mpr p0), mul_nonneg hσ2 (sq_nonneg l), pow_nonneg h0 3,
    pow_nonneg h0 4, pow_nonneg h0 5]

theorem P6_ge_neg {σ l : ℝ} (hσ : 0 ≤ σ) (hl : 1 ≤ l) :
    l ^ 5 * (l - (4 + 3201 * σ + 4096 * σ ^ 3)) ≤ P6 σ (-l) := by
  have h0 : (0 : ℝ) ≤ l := by linarith
  have p2 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p3 : l ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p4 : l ^ 4 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
  have p0 : 1 ≤ l ^ 5 := one_le_pow₀ hl
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hσ3 : 0 ≤ σ ^ 3 := pow_nonneg hσ 3
  simp only [P6]
  nlinarith [mul_nonneg hσ (sub_nonneg.mpr p4), mul_nonneg hσ (sub_nonneg.mpr p2),
    mul_nonneg hσ (sub_nonneg.mpr p0), mul_nonneg hσ3 (sub_nonneg.mpr p0), mul_nonneg hσ h0,
    mul_nonneg hσ2 h0, mul_nonneg hσ (pow_nonneg h0 3), mul_nonneg hσ2 (sq_nonneg l),
    pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]

theorem P6_at_zero_neg {σ : ℝ} (h0 : 0 < σ) (hc : σ ≠ 27 / 64) : P6 σ 0 < 0 := by
  refine lt_of_le_of_ne (P6_at_zero_nonpos h0.le) fun h ↦ ?_
  rcases P6_zero_iff.mp h with h | h
  · exact h0.ne' h
  · exact hc h

/-- **A positive root:** for `σ > 0`, `σ ≠ σ_c`, `P₆` has a root in `(0, ∞)` (`ξ₀`). -/
theorem exists_pos_root {σ : ℝ} (h0 : 0 < σ) (hc : σ ≠ 27 / 64) :
    ∃ x : ℝ, 0 < x ∧ P6 σ x = 0 := by
  set M : ℝ := 6429 * σ + 13056 * σ ^ 2 + 4096 * σ ^ 3 + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ 6429 * σ + 13056 * σ ^ 2 + 4096 * σ ^ 3 := by positivity
    simp only [M]; linarith
  have hpos : 0 < P6 σ M := by
    have := P6_ge_pos h0.le hM
    have : M - (6429 * σ + 13056 * σ ^ 2 + 4096 * σ ^ 3) = 1 := by simp only [M]; ring
    nlinarith [one_le_pow₀ (n := 5) hM]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ M)
    (continuous_P6 σ).continuousOn ⟨P6_at_zero_neg h0 hc, hpos⟩
  exact ⟨x, hx.1, hx0⟩

/-- **A negative root:** for `σ > 0`, `σ ≠ σ_c`, `P₆` has a root in `(−∞, 0)` (`η₀`). -/
theorem exists_neg_root {σ : ℝ} (h0 : 0 < σ) (hc : σ ≠ 27 / 64) :
    ∃ x : ℝ, x < 0 ∧ P6 σ x = 0 := by
  set M : ℝ := 4 + 3201 * σ + 4096 * σ ^ 3 + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ 3201 * σ + 4096 * σ ^ 3 := by positivity
    simp only [M]; linarith
  have hpos : 0 < P6 σ (-M) := by
    have := P6_ge_neg h0.le hM
    have : M - (4 + 3201 * σ + 4096 * σ ^ 3) = 1 := by simp only [M]; ring
    nlinarith [one_le_pow₀ (n := 5) hM]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by linarith : -M ≤ (0 : ℝ))
    (continuous_P6 σ).continuousOn ⟨P6_at_zero_neg h0 hc, hpos⟩
  exact ⟨x, hx.2, hx0⟩

/-! ### The mirror minimum (`lem:blpl-H1`) -/

section Mirror

variable {K : Type*} [Field K]

/-- `σ(a) = a³(3a − 1)³/(1 − 2a)⁶`. -/
def sOf (a : K) : K := a ^ 3 * (3 * a - 1) ^ 3 / (1 - 2 * a) ^ 6
/-- `T(a) = (3a − 1)/(1 − 2a)³`, the critical value. -/
def TOf (a : K) : K := (3 * a - 1) / (1 - 2 * a) ^ 3
/-- `g(a) = a(3a − 1)/(1 − 2a)²`, so that `σ(a) = g(a)³`. -/
def gOf (a : K) : K := a * (3 * a - 1) / (1 - 2 * a) ^ 2

/-- **`P₆(σ(a), T(a)) = 0`** for `a ≠ 1/2`. -/
theorem P6_sOf_TOf {a : K} (h : 1 - 2 * a ≠ 0) : P6 (sOf a) (TOf a) = 0 := by
  have h' : 1 - a * 2 ≠ 0 := by rwa [mul_comm] at h
  simp only [P6, sOf, TOf]
  field_simp
  ring

/-- **`σ(a) = g(a)³`.** -/
theorem sOf_eq (a : K) : sOf a = gOf a ^ 3 := by
  simp only [sOf, gOf]; rw [div_pow]; ring

end Mirror

/-- `W₀ = t₂ + t₄ + t₅ + t₃t₄t₅` on the mirror. -/
def W0P (t₂ t₃ t₄ t₅ : ℝ) : ℝ := t₂ + t₄ + t₅ + t₃ * t₄ * t₅
/-- `W₁ = σ/(t₁⋯t₅) + t₁ + t₃` on the mirror. -/
noncomputable def W1P (σ t₁ t₂ t₃ t₄ t₅ : ℝ) : ℝ := σ / (t₁ * t₂ * t₃ * t₄ * t₅) + t₁ + t₃

/-- **The critical point of `W₀` on `Z_ℝ = {W₁ = 1}`:** for `a ∈ (1/3, 1/2)` put
`τ = (3a − 1)/(1 − 2a)²`, `t₁ = a`, `t₂ = aτ/(1 − 2a)`, `t₃ = 1 − 2a`, `t₄ = t₅ = τ`. These are
positive, lie on
`W₁ = 1` at `σ = σ(a)`, satisfy the Lagrange equations `tᵢ∂ᵢW₀ = μ tᵢ∂ᵢW₁` with `μ = −t₂/t₁`
(`σ/(t₁⋯t₅) = t₁`), and `W₀ = T(a)`. -/
theorem crit_point {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1 / 2) :
    let τ := (3 * a - 1) / (1 - 2 * a) ^ 2
    let t₁ := a; let t₂ := a * τ / (1 - 2 * a); let t₃ := 1 - 2 * a; let t₄ := τ; let t₅ := τ
    (0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ 0 < t₄) ∧
      sOf a / (t₁ * t₂ * t₃ * t₄ * t₅) = t₁ ∧ W1P (sOf a) t₁ t₂ t₃ t₄ t₅ = 1 ∧
      t₂ = -(-t₂ / t₁) * t₁ ∧ t₃ * t₄ * t₅ = (-t₂ / t₁) * (t₃ - t₁) ∧
      t₄ + t₃ * t₄ * t₅ = -(-t₂ / t₁) * t₁ ∧ W0P t₂ t₃ t₄ t₅ = TOf a := by
  intro τ t₁ t₂ t₃ t₄ t₅
  have hb : 0 < 1 - 2 * a := by linarith
  have hc : 0 < 3 * a - 1 := by linarith
  have ha : 0 < a := by linarith
  have hτ : 0 < τ := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have hb' : 1 - a * 2 ≠ 0 := by linarith
  have hc' : 3 * a - 1 ≠ 0 := hc.ne'
  have hc'' : a * 3 - 1 ≠ 0 := by linarith
  have hc''' : -1 + a * 3 ≠ 0 := by linarith
  have ha' : a ≠ 0 := ha.ne'
  have hrat : sOf a / (t₁ * t₂ * t₃ * t₄ * t₅) = t₁ := by
    simp only [sOf, t₁, t₂, t₃, t₄, t₅, τ]
    field_simp
  refine ⟨⟨ha, ht₂, hb, hτ⟩, hrat, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [W1P, hrat, t₁, t₃]; ring
  · field_simp [t₁]
  · simp only [t₁, t₂, t₃, t₄, t₅, τ]; field_simp; ring_nf
  · simp only [t₁, t₂, t₃, t₄, t₅, τ]; field_simp; ring_nf
  · simp only [W0P, TOf, t₂, t₃, t₄, t₅, τ]; field_simp; ring_nf

/-- **`T(a) > 0` on `(1/3, 1/2)`:** the critical value is a positive root of `P₆`. -/
theorem TOf_pos {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1 / 2) : 0 < TOf a := by
  have hb : 0 < 1 - 2 * a := by linarith
  have hc : 0 < 3 * a - 1 := by linarith
  unfold TOf; positivity

/-- **`g'(a) = (4a − 1)/(1 − 2a)³`.** -/
theorem hasDerivAt_gOf {a : ℝ} (h : 1 - 2 * a ≠ 0) :
    HasDerivAt gOf ((4 * a - 1) / (1 - 2 * a) ^ 3) a := by
  have h' : 1 - a * 2 ≠ 0 := by rwa [mul_comm] at h
  have hn : HasDerivAt (fun x : ℝ ↦ x * (3 * x - 1)) (1 * (3 * a - 1) + a * (3 * 1)) a :=
    (hasDerivAt_id' a).mul (((hasDerivAt_id' a).const_mul 3).sub_const 1)
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) ^ 2)
      ((2 : ℕ) * (1 - 2 * a) ^ (2 - 1) * (0 - 2 * 1)) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id' a).const_mul 2)).pow 2
  have hne : (1 - 2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 h
  refine (hn.div hd hne).congr_deriv ?_
  field_simp
  ring

/-- **`σ^{1/3} = g(a)` increases on `(1/3, 1/2)`**, so `a ↦ σ(a)` is injective there. -/
theorem gOf_strictMonoOn : StrictMonoOn gOf (Set.Ioo (1 / 3 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ fun x hx ↦ ?_
  · intro x hx
    have : 1 - 2 * x ≠ 0 := by linarith [hx.2]
    exact (hasDerivAt_gOf this).continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    have hb : 0 < 1 - 2 * x := by linarith [hx.2]
    have h4 : 0 < 4 * x - 1 := by linarith [hx.1]
    rw [(hasDerivAt_gOf hb.ne').deriv]
    positivity

/-! ### The Jordan type at `0` (`lem:blpl-spectrum`(3))

The Batyrev ring `R_σ` is realised by its regular representation on the monomial basis
`Hⁱfʲ` (`i ≤ 3`, `j ≤ 2`, in the order `(0,0), (0,1), (0,2), (1,0), …, (3,2)`): the matrices
`M_H`, `M_f` commute and satisfy the Batyrev relations, so they generate a commutative ring in
which the relations hold, and there `L²P₆(L) · 1 = 9(64σ − 27) · w` with `w ≠ 0`. -/

section Witness

open Matrix

/-- Multiplication by `H` on `R_σ` in the basis `Hⁱfʲ` (`i ≤ 3`, `j ≤ 2`, ordered
`(0,0), (0,1), (0,2), (1,0), …`). -/
def MH (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, σ, -σ, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 4*σ, -σ, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4*σ, σ;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 4*σ, 2*σ, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4*σ, 10*σ;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4*σ;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 16*σ;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]

/-- Multiplication by `f` on `R_σ`. -/
def Mf (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -1, 0, 0, 0, 0, 0, 2*σ, 0, 0, -σ;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 1, 0, 0, 0, 0, 8*σ, 0, 0, -σ;
    0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 6*σ;
    0, 0, 2, 0, 0, 0, 0, 0, 8*σ, 0, 0, 2*σ;
    0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 12*σ;
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8*σ;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- `M_H M_f = M_f M_H`. -/
def MHf (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2*σ, 0, 0, -σ, -σ, 0, 8*σ^2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 8*σ, 0, 0, -σ, -σ, 0, 32*σ^2;
    0, 1, -1, 0, 0, 0, 0, 0, 6*σ, 4*σ, σ, -σ;
    0, 0, 0, 0, 0, 8*σ, 0, 0, 2*σ, 2*σ, 0, 32*σ^2;
    0, 0, -1, 1, 0, 0, 0, 0, 12*σ, 4*σ, 10*σ, -σ;
    0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 4*σ, 6*σ;
    0, 0, 2, 0, 0, 0, 0, 0, 8*σ, 0, 16*σ, 2*σ;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 20*σ;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]

/-- `M_f²`. -/
def Mf2 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, 1, 0, 0, 0, 0, 2*σ, -4*σ, 0, -σ, σ;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 1, 0, 0, 0, 0, 8*σ, -10*σ, 0, -σ, σ;
    0, 0, -1, 1, -1, 1, 0, 0, 8*σ, 0, 6*σ, -7*σ;
    0, 2, -2, 0, 0, 0, 0, 8*σ, -4*σ, 0, 2*σ, -2*σ;
    0, 0, 2, 0, -1, 1, 0, 0, 8*σ, 0, 12*σ, -4*σ;
    0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 12*σ;
    0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 8*σ, 12*σ;
    0, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 8*σ;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]

/-- `M_f³`. -/
def Mf3 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, -1, 0, 0, -2*σ, 2*σ, -4*σ, 5*σ, -σ, σ, 24*σ^2 - σ;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, -1, 0, 0, -8*σ, 8*σ, -10*σ, 11*σ, -σ, σ, 96*σ^2 - σ;
    0, -1, 2, -1, 1, -1, 0, 8*σ, -12*σ, 6*σ, -7*σ, 8*σ;
    2, -2, 2, 0, 0, -8*σ, 8*σ, -4*σ, 2*σ, 2*σ, -2*σ, 96*σ^2 + 2*σ;
    0, 2, -1, -1, 1, -1, 0, 8*σ, 0, 12*σ, -4*σ, 5*σ;
    0, 0, 2, 0, -1, 2, -1, 1, 8*σ - 1, 0, 12*σ, -16*σ;
    0, 0, -2, 2, -2, 2, 0, 0, 24*σ, 8*σ, 12*σ, -14*σ;
    0, 0, 0, 0, 2, -3, 1, -1, 1, 0, 8*σ, 24*σ;
    0, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 8*σ]

/-- `M_H²`. -/
def MH2 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, σ, -σ, 0, -σ, 0, 16*σ^2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4*σ, -σ, 0, -σ, 0, 64*σ^2;
    0, 0, 0, 0, 0, 0, 0, 4*σ, σ, 5*σ, 0, 0;
    1, 0, 0, 0, 0, 0, 4*σ, 2*σ, 0, 2*σ, 0, 64*σ^2;
    0, 1, 0, 0, 0, 0, 0, 4*σ, 10*σ, 8*σ, 9*σ, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 4*σ, 0, 8*σ, σ;
    0, 0, 0, 1, 0, 0, 0, 0, 16*σ, 4*σ, 18*σ, 0;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4*σ, 26*σ;
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4*σ]

/-- `M_H³`. -/
def MH3 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, σ, -σ, 0, -σ, 0, 16*σ^2, 4*σ^2, 14*σ^2, -26*σ^2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 4*σ, -σ, 0, -σ, 0, 64*σ^2, 16*σ^2, 68*σ^2, -26*σ^2;
    0, 0, 0, 0, 4*σ, σ, 5*σ, 0, 0, 0, 16*σ^2, 124*σ^2;
    0, 0, 0, 4*σ, 2*σ, 0, 2*σ, 0, 64*σ^2, 16*σ^2, 80*σ^2, 52*σ^2;
    0, 0, 0, 0, 4*σ, 10*σ, 8*σ, 9*σ, 0, 9*σ, 16*σ^2, 208*σ^2;
    0, 0, 0, 0, 0, 4*σ, 0, 8*σ, σ, 9*σ, 0, 16*σ^2;
    1, 0, 0, 0, 0, 16*σ, 4*σ, 18*σ, 0, 18*σ, 0, 128*σ^2;
    0, 1, 0, 1, 0, 0, 0, 4*σ, 26*σ, 12*σ, 27*σ, 0;
    0, 0, 1, 0, 1, 0, 1, 0, 4*σ, 0, 12*σ, 27*σ]

/-- `M_H³(M_H − M_f)`. -/
def MG4 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    σ, -σ, σ, 0, 0, 8*σ^2, 4*σ^2, -2*σ^2, -8*σ^2, -8*σ^2, -σ^2, 96*σ^3 + σ^2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4*σ, -σ, σ, 0, 0, 32*σ^2, 16*σ^2, 4*σ^2, -14*σ^2, -8*σ^2, -σ^2, 384*σ^3 + σ^2;
    0, 4*σ, -5*σ, σ, -σ, σ, 0, 16*σ^2, 36*σ^2, 36*σ^2, 10*σ^2, -11*σ^2;
    4*σ, 2*σ, -2*σ, 0, 0, 32*σ^2, 16*σ^2, 16*σ^2, 4*σ^2, 16*σ^2, 2*σ^2, 384*σ^3 - 2*σ^2;
    0, 4*σ, -2*σ, 4*σ, -σ, σ, 0, 16*σ^2, 96*σ^2, 48*σ^2, 88*σ^2, -8*σ^2;
    0, 0, 4*σ, 0, 4*σ, -5*σ, σ, -σ, 16*σ^2 + σ, 0, 48*σ^2, 40*σ^2;
    0, 0, 8*σ, 4*σ, 2*σ, -2*σ, 0, 0, 96*σ^2, 16*σ^2, 144*σ^2, 20*σ^2;
    0, 0, 0, 0, 4*σ, 6*σ, 8*σ, σ, -σ, 0, 16*σ^2, 192*σ^2;
    0, 0, 0, 0, 0, 4*σ, 0, 8*σ, σ, 9*σ, 0, 16*σ^2]

/-- Multiplication by `L = 2H + f`. -/
def ML (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, -1, 0, 0, 0, 0, 0, 2*σ, 2*σ, -2*σ, -σ;
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 2, -1, 1, 0, 0, 0, 0, 8*σ, 8*σ, -2*σ, -σ;
    0, 0, 2, 0, 1, -1, 0, 0, 0, 0, 8*σ, 8*σ;
    0, 0, 2, 2, 0, 0, 0, 0, 8*σ, 8*σ, 4*σ, 2*σ;
    0, 0, 0, 0, 2, -1, 1, 0, 0, 0, 8*σ, 32*σ;
    0, 0, 0, 0, 0, 2, 0, 1, -1, 0, 0, 8*σ;
    0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 40*σ;
    0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0]

/-- `M_L²`. -/
def ML2 (σ : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, 1, 0, 0, 8*σ, 4*σ, -2*σ, -8*σ, -8*σ, -σ, 96*σ^2 + σ;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    4, -1, 1, 0, 0, 32*σ, 16*σ, 4*σ, -14*σ, -8*σ, -σ, 384*σ^2 + σ;
    0, 4, -5, 1, -1, 1, 0, 16*σ, 36*σ, 36*σ, 10*σ, -11*σ;
    4, 2, -2, 0, 0, 32*σ, 16*σ, 16*σ, 4*σ, 16*σ, 2*σ, 384*σ^2 - 2*σ;
    0, 4, -2, 4, -1, 1, 0, 16*σ, 96*σ, 48*σ, 88*σ, -8*σ;
    0, 0, 4, 0, 4, -5, 1, -1, 16*σ + 1, 0, 48*σ, 40*σ;
    0, 0, 8, 4, 2, -2, 0, 0, 96*σ, 16*σ, 144*σ, 20*σ;
    0, 0, 0, 0, 4, 6, 8, 1, -1, 0, 16*σ, 192*σ;
    0, 0, 0, 0, 0, 4, 0, 8, 1, 9, 0, 16*σ]

/-- The Horner vector `w_1`. -/
def hw1 (_σ : ℚ) : Fin 12 → ℚ :=
  ![3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The Horner vector `w_2`. -/
def hw2 (σ : ℚ) : Fin 12 → ℚ :=
  ![3 - 48*σ, 3, 1, 6, 4, 0, 4, 0, 0, 0, 0, 0]

/-- The Horner vector `w_3`. -/
def hw3 (σ : ℚ) : Fin 12 → ℚ :=
  ![1 - 960*σ, 3 - 48*σ, 2, 6 - 96*σ, 11, 6, 14, 12, 0, 8, 0, 0]

/-- The Horner vector `w_4`. -/
def hw4 (σ : ℚ) : Fin 12 → ℚ :=
  ![768*σ^2 - 2424*σ, 1 - 960*σ, 1 - 32*σ, 2 - 1920*σ, 10 - 128*σ, 9, 16 - 128*σ, 30, 24, 40, 48, 0]

/-- The Horner vector `w_5`. -/
def hw5 (σ : ℚ) : Fin 12 → ℚ :=
  ![-13056*σ^2 - 2268*σ, 768*σ^2 - 2424*σ, -896*σ, 1536*σ^2 - 4848*σ, 3 - 3392*σ, 192*σ + 3,
  6 - 3200*σ, 27, 24, 50 - 256*σ, 204, 192]

/-- The Horner vector `w_6`. -/
def hw6 (σ : ℚ) : Fin 12 → ℚ :=
  ![-4096*σ^3 + 3456*σ^2 - 729*σ, -13056*σ^2 - 2268*σ, 256*σ^2 - 1980*σ, -26112*σ^2 - 4536*σ,
  1024*σ^2 - 8808*σ, -2208*σ, 1024*σ^2 - 9696*σ, 9 - 2400*σ, 1920*σ + 9, 1664*σ + 18, 228 - 768*σ,
  660]

/-- The Horner vector `w_7`. -/
def hw7 (σ : ℚ) : Fin 12 → ℚ :=
  ![0, -4096*σ^3 + 3456*σ^2 - 729*σ, -4608*σ^2 - 1350*σ, -8192*σ^3 + 6912*σ^2 - 1458*σ,
  -22272*σ^2 - 7992*σ, -4608*σ^2 - 3456*σ, -26112*σ^2 - 10584*σ, -3072*σ^2 - 2160*σ, -3456*σ,
  2048*σ^2 + 2592*σ, 2112*σ + 81, 1536*σ + 702]

/-- The Horner vector `w_8`. -/
def hw8 (σ : ℚ) : Fin 12 → ℚ :=
  ![0, 0, 576*σ^2 - 243*σ, 0, 5760*σ^2 - 2430*σ, 2304*σ^2 - 972*σ, 9216*σ^2 - 3888*σ, 0, 0, 0, 0,
  243 - 576*σ]

/-- The unit `1 = H⁰f⁰` of `R_σ`. -/
def e0 : Fin 12 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

section MatId

set_option maxHeartbeats 4000000

theorem MH_mul_Mf (σ : ℚ) : MH σ * Mf σ = MHf σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, Mf, MHf, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem Mf_mul_MH (σ : ℚ) : Mf σ * MH σ = MHf σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, Mf, MHf, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem Mf_mul_Mf (σ : ℚ) : Mf σ * Mf σ = Mf2 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mf, Mf2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem Mf2_mul_Mf (σ : ℚ) : Mf2 σ * Mf σ = Mf3 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mf, Mf2, Mf3, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem EL_mats (σ : ℚ) : (MH σ - Mf σ) * ML σ = Mf3 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, Mf, ML, Mf3, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem ML_eq (σ : ℚ) : 2 • MH σ + Mf σ = ML σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MH, Mf, ML] <;> ring
theorem MH_mul_MH (σ : ℚ) : MH σ * MH σ = MH2 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, MH2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem MH2_mul_MH (σ : ℚ) : MH2 σ * MH σ = MH3 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, MH2, MH3, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem MH3_mul (σ : ℚ) : MH3 σ * (MH σ - Mf σ) = MG4 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [MH, Mf, MH3, MG4, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem ML_mul_ML (σ : ℚ) : ML σ * ML σ = ML2 σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ML, ML2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
theorem MG4_eq (σ : ℚ) : MG4 σ = σ • ML2 σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MG4, ML2] <;> ring

end MatId

/-- **The Batyrev relation `f³ = EL` for the matrices.** -/
theorem rel1_mats (σ : ℚ) : Mf σ ^ 3 - (MH σ - Mf σ) * (2 * MH σ + Mf σ) = 0 := by
  simp only [pow_succ, pow_zero, one_mul, Mf_mul_Mf, Mf2_mul_Mf, two_mul]
  rw [show MH σ + MH σ + Mf σ = ML σ by rw [← ML_eq, two_smul], EL_mats, sub_self]

/-- **The Batyrev relation `H³E = σL²` for the matrices.** -/
theorem rel2_mats (σ : ℚ) :
    MH σ ^ 3 * (MH σ - Mf σ) - (algebraMap ℚ (Matrix (Fin 12) (Fin 12) ℚ) σ) *
      (2 * MH σ + Mf σ) ^ 2 = 0 := by
  simp only [pow_succ, pow_zero, one_mul, MH_mul_MH, MH2_mul_MH, MH3_mul, two_mul]
  rw [show MH σ + MH σ + Mf σ = ML σ by rw [← ML_eq, two_smul], ML_mul_ML, MG4_eq,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_self]

/-- The Horner vectors: `w₁ = (L + 3)·1`, `w_{k+1} = L·w_k + c_k·1` with the coefficients of
`P₆`, `w₇ = L·w₆`, `w₈ = L·w₇ = L²P₆(L)·1`. -/
theorem horner_steps (σ : ℚ) :
    ML σ *ᵥ e0 + (3 : ℚ) • e0 = hw1 σ ∧ ML σ *ᵥ hw1 σ + (3 - 48 * σ) • e0 = hw2 σ ∧
      ML σ *ᵥ hw2 σ + (1 - 960 * σ) • e0 = hw3 σ ∧
      ML σ *ᵥ hw3 σ + (768 * σ ^ 2 - 2424 * σ) • e0 = hw4 σ ∧
      ML σ *ᵥ hw4 σ + (-(13056 * σ ^ 2 + 2268 * σ)) • e0 = hw5 σ ∧
      ML σ *ᵥ hw5 σ + (-4096 * σ ^ 3 + 3456 * σ ^ 2 - 729 * σ) • e0 = hw6 σ ∧
      ML σ *ᵥ hw6 σ = hw7 σ ∧ ML σ *ᵥ hw7 σ = hw8 σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [ML, e0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] <;> ring

/-- **`L²P₆(L) · 1 = 9(64σ − 27)(σf² + 10σHf + 4σHf² + 16σH² − H³f²)`** in `R_σ`: the
coordinates have greatest common divisor `9(64σ − 27)` (the coordinate of `H³f²` is
`−9(64σ − 27)`). -/
theorem horner_vec (σ : ℚ) :
    hw8 σ = (9 * (64 * σ - 27)) • ![0, 0, σ, 0, 10 * σ, 4 * σ, 16 * σ, 0, 0, 0, 0, -1] := by
  ext i; fin_cases i <;> simp [hw8] <;> ring

open scoped IsMulCommutative in
/-- **The Jordan type `(2, 1)`:** for `σ ≠ σ_c` there is a commutative `ℚ`-algebra with elements
`H`, `f` satisfying the Batyrev relations in which `L²P₆(L) ≠ 0` (`L = 2H + f`). With
`batyrev_annihilator` and the characteristic polynomial `λ³P₆` of the paper, for `0 < σ < σ_c` the
minimal polynomial of `L` on `L · R_σ` is `λ²P₆(λ)`, so the eigenvalue `0` (multiplicity `3`) has
Jordan type `(2, 1)` and `c₁⋆` has no cyclic vector on `H^•_amb`. -/
theorem jordan_witness (σ : ℚ) (hσ : σ ≠ 27 / 64) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (H f : A), rel1 H f = 0 ∧
      rel2 (algebraMap ℚ A σ) H f = 0 ∧
      (2 * H + f) ^ 2 * P6 (algebraMap ℚ A σ) (2 * H + f) ≠ 0 := by
  set S : Set (Matrix (Fin 12) (Fin 12) ℚ) := {MH σ, Mf σ}
  have hcomm : S.Pairwise Commute := by
    intro a ha b hb _
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Commute, SemiconjBy, MH_mul_Mf, Mf_mul_MH]
  have : IsMulCommutative (Algebra.adjoin ℚ S) := Algebra.isMulCommutative_adjoin ℚ hcomm
  let h : Algebra.adjoin ℚ S := ⟨MH σ, Algebra.subset_adjoin (by simp [S])⟩
  let g : Algebra.adjoin ℚ S := ⟨Mf σ, Algebra.subset_adjoin (by simp [S])⟩
  refine ⟨Algebra.adjoin ℚ S, inferInstance, inferInstance, h, g, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have := rel1_mats σ
    simp only [rel1, two_mul] at this ⊢
    push_cast
    exact this
  · apply Subtype.ext
    have := rel2_mats σ
    simp only [rel2, two_mul] at this ⊢
    push_cast
    exact this
  · intro h0
    -- apply the matrix of `L²P₆(L)` to `1`
    have key : (((2 * h + g) ^ 2 * P6 (algebraMap ℚ _ σ) (2 * h + g) : Algebra.adjoin ℚ S) :
        Matrix (Fin 12) (Fin 12) ℚ) *ᵥ e0 = hw8 σ := by
      have hL : ((2 * h + g : Algebra.adjoin ℚ S) : Matrix (Fin 12) (Fin 12) ℚ) = ML σ := by
        rw [← ML_eq, two_smul, two_mul]; push_cast; rfl
      have hx : (2 * h + g) ^ 2 * P6 (algebraMap ℚ _ σ) (2 * h + g) =
          (2 * h + g) * ((2 * h + g) * ((2 * h + g) * ((2 * h + g) * ((2 * h + g) * ((2 * h + g) *
            ((2 * h + g) * ((2 * h + g) + algebraMap ℚ _ 3) + algebraMap ℚ _ (3 - 48 * σ)) +
            algebraMap ℚ _ (1 - 960 * σ)) + algebraMap ℚ _ (768 * σ ^ 2 - 2424 * σ)) +
            algebraMap ℚ _ (-(13056 * σ ^ 2 + 2268 * σ))) +
            algebraMap ℚ _ (-4096 * σ ^ 3 + 3456 * σ ^ 2 - 729 * σ))) := by
        simp only [P6, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
        ring
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := horner_steps σ
      rw [hx]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_algebraMap, hL]
      simp only [Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    rw [h0] at key
    have := congrFun key 11
    rw [horner_vec] at this
    simp at this
    exact hσ (by linarith)

end Witness

/-! ### The two-variable frame (`lem:blpl-frame`) -/

section Frame

open Matrix

/-- The coordinates of `H` in `R_σ`. -/
def uH : Fin 12 → ℚ :=
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of `H²` in `R_σ`. -/
def uH2 : Fin 12 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- The coordinates of `H³` in `R_σ`. -/
def uH3 : Fin 12 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- The coordinates of `f` in `R_σ`. -/
def uf : Fin 12 → ℚ :=
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of `f²` in `R_σ`. -/
def uf2 : Fin 12 → ℚ :=
  ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of `fH` in `R_σ`. -/
def ufH : Fin 12 → ℚ :=
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of `fH²` in `R_σ`. -/
def ufH2 : Fin 12 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- The coordinates of `fH³` in `R_σ`. -/
def ufH3 : Fin 12 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- **The monomials `H^b`, `f^aH^b` of the frame are the products `M_f^a M_H^b · 1`.** -/
theorem frame_steps (σ : ℚ) : MH σ *ᵥ e0 = uH ∧ MH σ *ᵥ uH = uH2 ∧ MH σ *ᵥ uH2 = uH3 ∧
    Mf σ *ᵥ e0 = uf ∧ Mf σ *ᵥ uf = uf2 ∧ Mf σ *ᵥ uH = ufH ∧ Mf σ *ᵥ uH2 = ufH2 ∧
    Mf σ *ᵥ uH3 = ufH3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [MH, Mf, e0, uH, uH2, uH3, uf, uf2, ufH, ufH2, ufH3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]

/-- The coordinates of the nine elements `L·f^aH^b`, `(a, b) = (0, 0), (0, 1), (1, 0), (2, 0),
(1, 1), (0, 2), (0, 3), (1, 2), (1, 3)`, of the ambient quantum ring `L·R_σ`. -/
def frameCols (σ : ℚ) : Fin 9 → Fin 12 → ℚ :=
  ![ML σ *ᵥ e0, ML σ *ᵥ uH, ML σ *ᵥ uf, ML σ *ᵥ uf2, ML σ *ᵥ ufH, ML σ *ᵥ uH2, ML σ *ᵥ uH3,
    ML σ *ᵥ ufH2, ML σ *ᵥ ufH3]

/-- The nine monomials `f, Hf, f², Hf², H²f, H³, H³f, H²f², H³f²` of the minor. -/
def frameRows : Fin 9 → Fin 12 := ![1, 4, 2, 5, 7, 9, 10, 8, 11]

/-- The `9 × 9` minor of the coordinates of the `L·f^aH^b` on the rows `frameRows`. -/
def frameMinor (σ : ℚ) : Matrix (Fin 9) (Fin 9) ℚ := Matrix.of fun i j ↦ frameCols σ j (frameRows i)

theorem frameMinor_eq (σ : ℚ) : frameMinor σ =
    !![1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 2, -1, 0, 0, 8 * σ, 0, -2 * σ;
    0, 0, 1, -1, 0, 0, 2 * σ, 0, -2 * σ;
    0, 0, 0, 2, 1, 0, 0, 0, 8 * σ;
    0, 0, 0, 0, 2, 1, 0, 0, 8 * σ;
    0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 3, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMinor, frameCols, frameRows, ML, e0, uH, uH2, uH3, uf, uf2, ufH, ufH2, ufH3]

/-- **The frame minor is the constant `72`**: the minor is upper triangular with
diagonal `1, 1, 1, 2, 2, 2, 3, 1, 3`. -/
theorem frame_det (σ : ℚ) : (frameMinor σ).det = 72 := by
  rw [frameMinor_eq, Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_succ]; norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

/-- **The nine products `L·f^aH^b` are linearly independent** in `R_σ` for every rational `σ`: the
check in the proof of `lem:blpl-frame` (with `dim L·R_σ = 9`, not formalized here, they are a
basis). -/
theorem frame_linearIndependent (σ : ℚ) : LinearIndependent ℚ (frameCols σ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : frameMinor σ *ᵥ g = 0 := by
    ext i
    have := congrFun hg (frameRows i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [frameMinor, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hd : (frameMinor σ).det ≠ 0 := by rw [frame_det]; norm_num
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd h0)

end Frame

/-- **The annihilator in the polynomial ring:** `L³P₆(L) ∈ (f³ − EL, H³E − σL²)` in
`ℚ[H, f]`. -/
theorem annihilator_mem (σ : ℚ) :
    (2 * MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3 *
        P6 (MvPolynomial.C σ) (2 * MvPolynomial.X 0 + MvPolynomial.X 1) ∈
      Ideal.span {rel1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1),
        rel2 (MvPolynomial.C σ) (MvPolynomial.X 0) (MvPolynomial.X 1)} := by
  rw [Ideal.mem_span_pair]
  set H : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  set f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  set s : MvPolynomial (Fin 2) ℚ := MvPolynomial.C σ
  refine ⟨(12800*H^6 + 4032*H^5*f + 17952*H^5 + 2016*H^4*f^2 + 960*H^4*f + 2560*H^4*s + 6340*H^4 +
      672*H^3*f^3 + 564*H^3*f^2 - 6016*H^3*f*s + 158*H^3*f - 37248*H^3*s + 729*H^3 + 144*H^2*f^4 +
      176*H^2*f^3 - 4032*H^2*f^2*s + 51*H^2*f^2 - 35712*H^2*f*s + 6144*H^2*s^2 - 7344*H^2*s +
      18*H*f^5 + 29*H*f^4 - 672*H*f^3*s + 11*H*f^3 - 10800*H*f^2*s + 4608*H*f*s^2 - 6696*H*f*s +
      f^6 +
      2*f^5 - 48*f^4*s + f^4 - 912*f^3*s + 768*f^2*s^2 - 1512*f^2*s), (512*H^5 + 2816*H^4*f +
      26368*H^4 + 7424*H^3*f^2 + 24704*H^3*f - 4096*H^3*s + 36288*H^3 + 17280*H^2*f^2 -
      12288*H^2*f*s + 21600*H^2*f + 49152*H^2*s + 12744*H^2 - 3072*H*f^2*s + 5832*H*f^2 +
      54528*H*f*s + 6912*H*f + 8192*H*s^2 - 6912*H*s + 1458*H + 13824*f^2*s + 756*f^2 + 4096*f*s^2 -
      3456*f*s + 729*f), ?_⟩
  simp only [rel1, rel2, P6]
  ring

/-- **The Jordan type in the polynomial ring:** for `σ ≠ σ_c`,
`L²P₆(L) ∉ (f³ − EL, H³E − σL²)` in `ℚ[H, f]`. -/
theorem jordan_not_mem (σ : ℚ) (hσ : σ ≠ 27 / 64) :
    (2 * MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 *
        P6 (MvPolynomial.C σ) (2 * MvPolynomial.X 0 + MvPolynomial.X 1) ∉
      Ideal.span {rel1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1),
        rel2 (MvPolynomial.C σ) (MvPolynomial.X 0) (MvPolynomial.X 1)} := by
  obtain ⟨A, _, _, H, f, h1, h2, h3⟩ := jordan_witness σ hσ
  intro hmem
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A := MvPolynomial.aeval ![H, f]
  have hle : Ideal.span {rel1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1),
      rel2 (MvPolynomial.C σ) (MvPolynomial.X 0) (MvPolynomial.X 1)} ≤
        RingHom.ker (φ : MvPolynomial (Fin 2) ℚ →+* A) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl) <;> simp only [SetLike.mem_coe, RingHom.mem_ker]
    · simpa [φ, rel1] using h1
    · simpa [φ, rel2, MvPolynomial.aeval_C] using h2
  have := hle hmem
  rw [RingHom.mem_ker] at this
  apply h3
  simpa [φ, P6, MvPolynomial.aeval_C] using this
end K3Atoms.BlowupPlane
