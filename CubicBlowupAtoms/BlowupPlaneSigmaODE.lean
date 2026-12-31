/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The plane blow-up of a cubic fourfold: the `σ`-equation and Clausen's identity

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_P X`, `X ∈ 𝒞₈`: the exact parts of Lemma `lem:blpl-sigmaode` and Remark
`rem:blpl-H3modular`.

Write `ϑ = σ d/dσ`, `x = 64σ/27`. The follow-on paper shows that `a₁(σ) = ϖ̃_σ(v)` satisfies
`𝒟 a₁ = 0`, `𝒟 = 27ϑ(ϑ² − 1/9) − 64σ(ϑ + 1/2)³`, `27` times the hypergeometric operator
`𝒟_x = ϑ(ϑ − 1/3)(ϑ + 1/3) − x(ϑ + 1/2)³`, and that `𝒟` is the symmetric square of the Gauss
operator `ϑ² − 1/36 − x(ϑ + 1/4)²`, with the Frobenius solutions `f₋ = y₋²`, `f₀ = y₋y₊`,
`f₊ = y₊²`, `y_∓ = x^{∓1/6} ₂F₁`.

## Main results

* `sigma_equation`: from the coefficient identities of the zero block (`n`: `8σa₂ =
  −3ϑ(1 + 3ϑ)a₁`; `P₁`: `(1 + 2ϑ)³a₁ + (2 + 3ϑ)a₂ = 0`) and `ϑσ = σ`, `𝒟 a₁ = 0`, for any additive
  `ϑ` in any commutative ring; `ZeroBlockCoeffs` (the analytic input), `ZeroBlockCoeffs.D_eq`;
  `sigmaOp_eq_x` (`𝒟 = 27𝒟_x` for `σ = 27x/64`);
* `sym_sq_jets`: the symmetric-square identity on jets (`72𝒟_x(yz)` is an explicit combination
  of the Gauss operator applied to `y`, `z` and of its `ϑ`-derivative), for arbitrary jets;
* on `ℚ⟦x⟧`, with `thE e = ϑ + e` (so `thE e f` is `x^{−e}ϑ(x^e f)`): `thE_mul` (Leibniz),
  `gaussOp`, `DOp`, `sym_sq` (`gaussOp e₁ F = gaussOp e₂ G = 0 → DOp (e₁ + e₂) (FG) = 0`);
* `gaussOp_Fm`, `gaussOp_Fp`: `F₋ = ₂F₁(1/12, 1/12; 2/3; x)` and `F₊ = ₂F₁(5/12, 5/12; 4/3; x)`
  solve the Gauss equation twisted by `∓1/6` (i.e. `y∓ = x^{∓1/6}F∓` solve it);
  `DOp_eq_zero_iff_coeff` and `eq_hyp3_of_DOp` (uniqueness of the Frobenius solution);
* Clausen: `clausen_zero` (`F₋F₊ = ₃F₂(1/2, 1/2, 1/2; 2/3, 4/3; x)`, i.e. `y₋y₊ = f₀`),
  `clausen_minus` (`F₋² = ₃F₂(1/6, 1/6, 1/6; 1/3, 2/3; x)`), `clausen_plus`
  (`F₊² = ₃F₂(5/6, 5/6, 5/6; 4/3, 5/3; x)`);
* local exponents: `DOp_dform`, `gauss_dform` (the operators in `d/dx`), `indicial_D_zero`,
  `indicial_D_one`, `indicial_D_infty` (`−1/3, 0, 1/3 | 0, 1/2, 1 | 1/2, 1/2, 1/2`),
  `indicial_G` (`−1/6, 1/6 | 0, 1/2 | 1/4, 1/4`: exponent differences `1/3, 1/2, 0`),
  `fuchs_relations`;
* the modular parameter: `sigma_c_iff` (`x = 1 ↔ σ = 27/64`), `j_eq` (`j = 1728x = 4096σ`).

## Implementation notes

The analytic inputs are not formalized: real analyticity of `σ ↦ ϖ̃_σ(v)` and the coefficient
identities of the uniform zero-block expansion (Hukuhara–Turrittin with a good holomorphic
parameter, Sabbah Thm 12.5) are the fields of `ZeroBlockCoeffs`; the Schwarz map of the Gauss
equation and `x = J(τ)` are classical and not used by the exact statements. The twisted operators
on formal power series replace the multivalued factors `x^{∓1/6}`: `ϑ(x^e f) = x^e (ϑ + e)f`.

## References

* arXiv:2608.12191v4, Conjecture `conj:selection-rule`
* [Clausen, *Ueber die Fälle, wenn die Reihe von der Form … ein Quadrat …*, J. reine angew.
  Math. 3 (1828)]; [DLMF §16.12]
-/

@[expose] public section

namespace K3Atoms.BlowupPlane

/-! ### The `σ`-equation (`lem:blpl-sigmaode`) -/

section SigmaEq

variable {R : Type*} [CommRing R]

/-- `ϑ` of a natural-number multiple. -/
theorem addHom_natCast_mul (θ : R →+ R) (n : ℕ) (y : R) : θ (n * y) = n * θ y := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- **The `σ`-equation** (`lem:blpl-sigmaode`, the step "inserting the first into the second"):
if `8σa₂ + 3ϑ(1 + 3ϑ)a₁ = 0` and `(1 + 2ϑ)³a₁ + (2 + 3ϑ)a₂ = 0`, with `ϑ` additive and
`ϑ(σy) = σy + σϑy`, then `27ϑ³a₁ − 3ϑa₁ − 8σ(1 + 2ϑ)³a₁ = 0`, i.e. `𝒟a₁ = 0` with
`𝒟 = 27ϑ(ϑ² − 1/9) − 64σ(ϑ + 1/2)³`. -/
theorem sigma_equation (θ : R →+ R) (σ a₁ a₂ : R) (hσ : ∀ y, θ (σ * y) = σ * y + σ * θ y)
    (hn : 8 * σ * a₂ + 3 * (θ a₁ + 3 * θ (θ a₁)) = 0)
    (hP : a₁ + 6 * θ a₁ + 12 * θ (θ a₁) + 8 * θ (θ (θ a₁)) + 2 * a₂ + 3 * θ a₂ = 0) :
    27 * θ (θ (θ a₁)) - 3 * θ a₁ -
      8 * σ * (a₁ + 6 * θ a₁ + 12 * θ (θ a₁) + 8 * θ (θ (θ a₁))) = 0 := by
  have hT : 8 * θ (σ * a₂) + 3 * θ (θ a₁) + 9 * θ (θ (θ a₁)) = 0 := by
    have := congrArg θ hn
    rw [map_zero, map_add, mul_assoc, show (8 : R) = ((8 : ℕ) : R) by norm_num,
      addHom_natCast_mul, show (3 : R) = ((3 : ℕ) : R) by norm_num, addHom_natCast_mul,
      map_add, addHom_natCast_mul] at this
    push_cast at this
    linear_combination this
  linear_combination (-8 * σ) * hP + 3 * hT - hn - 24 * hσ a₂

/-- **The analytic input of `lem:blpl-sigmaode`**: the coefficients `a₁, a₂, a₃` of the uniform
zero-block expansion `Z̃_{1/w}(π^*v) = Σ a_k(σ)w^{−k}` (Hukuhara–Turrittin with a good holomorphic
parameter, Sabbah Thm 12.5; `lem:blpl-H0`, `lem:blpl-deform`), with `ϑ = σ d/dσ`, satisfy the
coefficient identities of `n f`, `P₁ f`, `P₂ f`. -/
structure ZeroBlockCoeffs (θ : R →+ R) (σ a₁ a₂ a₃ : R) : Prop where
  theta_mul : ∀ y, θ (σ * y) = σ * y + σ * θ y
  coeff_n : 8 * σ * a₂ + 3 * (θ a₁ + 3 * θ (θ a₁)) = 0
  coeff_P1 : a₁ + 6 * θ a₁ + 12 * θ (θ a₁) + 8 * θ (θ (θ a₁)) + 2 * a₂ + 3 * θ a₂ = 0
  coeff_P2 : θ (θ (θ a₁)) + 3 * θ (θ (θ (θ a₁))) - 2 * σ * a₃ = 0

/-- `𝒟 a₁ = 0` from the analytic input (`lem:blpl-sigmaode`). -/
theorem ZeroBlockCoeffs.D_eq {θ : R →+ R} {σ a₁ a₂ a₃ : R} (h : ZeroBlockCoeffs θ σ a₁ a₂ a₃) :
    27 * θ (θ (θ a₁)) - 3 * θ a₁ -
      8 * σ * (a₁ + 6 * θ a₁ + 12 * θ (θ a₁) + 8 * θ (θ (θ a₁))) = 0 :=
  sigma_equation θ σ a₁ a₂ h.theta_mul h.coeff_n h.coeff_P1

/-- **`𝒟` in the variable `x = 64σ/27`** (`lem:blpl-sigmaode`): on jets `(b₀, …, b₃)` of `ϑ`,
`27ϑ(ϑ² − 1/9) − 64σ(ϑ + 1/2)³ = 27(ϑ(ϑ − 1/3)(ϑ + 1/3) − x(ϑ + 1/2)³)`. -/
theorem sigmaOp_eq_x {K : Type*} [Field K] [CharZero K] (x b₀ b₁ b₂ b₃ : K) :
    27 * b₃ - 3 * b₁ - 8 * (27 * x / 64) * (b₀ + 6 * b₁ + 12 * b₂ + 8 * b₃) =
      27 * (b₃ - b₁ / 9 - x * (b₃ + 3 / 2 * b₂ + 3 / 4 * b₁ + 1 / 8 * b₀)) := by
  ring

end SigmaEq

/-! ### The symmetric square on jets -/

section Jets

variable {R : Type*} [CommRing R]

/-- `144 ×` the Gauss operator `ϑ² − 1/36 − x(ϑ + 1/4)²` on the jet `(u₀, u₁, u₂)`. -/
def gJ (x u₀ u₁ u₂ : R) : R := 144 * u₂ - 4 * u₀ - x * (144 * u₂ + 72 * u₁ + 9 * u₀)

/-- `ϑ` of `gJ`, using `ϑx = x`, on the jet `(u₀, …, u₃)`. -/
def gJ' (x u₀ u₁ u₂ u₃ : R) : R :=
  144 * u₃ - 4 * u₁ - x * (144 * u₂ + 72 * u₁ + 9 * u₀) - x * (144 * u₃ + 72 * u₂ + 9 * u₁)

/-- `72 ×` the operator `ϑ(ϑ − 1/3)(ϑ + 1/3) − x(ϑ + 1/2)³` on the jet `(w₀, …, w₃)`. -/
def DJ (x w₀ w₁ w₂ w₃ : R) : R := 72 * w₃ - 8 * w₁ - x * (72 * w₃ + 108 * w₂ + 54 * w₁ + 9 * w₀)

/-- **Symmetric square on jets** (`lem:blpl-sigmaode`: "the third-order operator annihilating
the products of two of its solutions is `𝒟`"): for the jets of a product (Leibniz),
`2·72𝒟_x(yz) = z·ϑG(y) + y·ϑG(z) + 3ϑz·G(y) + 3ϑy·G(z)`, with `G = 144 × Gauss`. -/
theorem sym_sq_jets (x u₀ u₁ u₂ u₃ z₀ z₁ z₂ z₃ : R) :
    2 * DJ x (u₀ * z₀) (u₁ * z₀ + u₀ * z₁) (u₂ * z₀ + 2 * u₁ * z₁ + u₀ * z₂)
        (u₃ * z₀ + 3 * u₂ * z₁ + 3 * u₁ * z₂ + u₀ * z₃) =
      z₀ * gJ' x u₀ u₁ u₂ u₃ + u₀ * gJ' x z₀ z₁ z₂ z₃ + 3 * z₁ * gJ x u₀ u₁ u₂ +
        3 * u₁ * gJ x z₀ z₁ z₂ := by
  simp only [DJ, gJ, gJ']; ring

end Jets

/-! ### Twisted Euler operators on `ℚ⟦x⟧` -/

section PS

open PowerSeries

/-- The twisted Euler operator `ϑ + e` on `ℚ⟦x⟧`: `x^n ↦ (n + e)x^n`; it is
`f ↦ x^{−e}ϑ(x^e f)`. -/
noncomputable def thE (e : ℚ) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧ where
  toFun f := mk fun n ↦ ((n : ℚ) + e) * coeff n f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp; ring

@[simp] theorem coeff_thE (e : ℚ) (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (thE e f) = ((n : ℚ) + e) * coeff n f := by
  simp [thE]

/-- **Leibniz** for the twisted operators: `(ϑ + e₁ + e₂)(fg) = ((ϑ + e₁)f)g + f(ϑ + e₂)g`. -/
theorem thE_mul (e₁ e₂ : ℚ) (f g : ℚ⟦X⟧) :
    thE (e₁ + e₂) (f * g) = thE e₁ f * g + f * thE e₂ g := by
  ext n
  simp only [coeff_thE, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]; push_cast; ring

/-- `(ϑ + e)(xf) = xf + x(ϑ + e)f` (`ϑx = x`). -/
theorem thE_X_mul (e : ℚ) (f : ℚ⟦X⟧) : thE e (X * f) = X * f + X * thE e f := by
  ext n
  rcases n with _ | n
  · simp
  · simp only [coeff_thE, map_add, coeff_succ_X_mul]; push_cast; ring

theorem thE_ofNat_mul (e : ℚ) (a : ℕ) [a.AtLeastTwo] (f : ℚ⟦X⟧) :
    thE e ((ofNat(a) : ℚ⟦X⟧) * f) = (ofNat(a) : ℚ⟦X⟧) * thE e f := by
  ext n; simp; ring

/-- `144 ×` the Gauss operator `(ϑ + e)² − 1/36 − x(ϑ + e + 1/4)²` on `ℚ⟦x⟧`. -/
noncomputable def gaussOp (e : ℚ) (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  144 * thE e (thE e f) - 4 * f - X * (144 * thE e (thE e f) + 72 * thE e f + 9 * f)

/-- `72 ×` the operator `(ϑ + e)(ϑ + e − 1/3)(ϑ + e + 1/3) − x(ϑ + e + 1/2)³` on `ℚ⟦x⟧`; for
`e = 0` it is `72𝒟_x` (`lem:blpl-sigmaode`). -/
noncomputable def DOp (e : ℚ) (w : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  72 * thE e (thE e (thE e w)) - 8 * thE e w -
    X * (72 * thE e (thE e (thE e w)) + 108 * thE e (thE e w) + 54 * thE e w + 9 * w)

theorem gaussOp_eq (e : ℚ) (f : ℚ⟦X⟧) :
    gaussOp e f = gJ X f (thE e f) (thE e (thE e f)) := rfl

theorem thE_gaussOp (e : ℚ) (f : ℚ⟦X⟧) :
    thE e (gaussOp e f) = gJ' X f (thE e f) (thE e (thE e f)) (thE e (thE e (thE e f))) := by
  simp only [gaussOp, gJ', map_sub, map_add, thE_ofNat_mul, thE_X_mul]
  ring

/-- **`𝒟` is the symmetric square of the Gauss operator** (`lem:blpl-sigmaode`): if
`(ϑ + e₁)`-Gauss annihilates `F` and `(ϑ + e₂)`-Gauss annihilates `G`, then the twisted `𝒟` with
twist `e₁ + e₂` annihilates `FG` (so `x^{e₁}F · x^{e₂}G` solves `𝒟`). -/
theorem sym_sq (e₁ e₂ : ℚ) {F G : ℚ⟦X⟧} (hF : gaussOp e₁ F = 0) (hG : gaussOp e₂ G = 0) :
    DOp (e₁ + e₂) (F * G) = 0 := by
  have hF' := thE_gaussOp e₁ F
  have hG' := thE_gaussOp e₂ G
  rw [hF, map_zero] at hF'
  rw [hG, map_zero] at hG'
  rw [gaussOp_eq] at hF hG
  have h1 := thE_mul e₁ e₂ F G
  have h2 := thE_mul e₁ e₂ (thE e₁ F) G
  have h3 := thE_mul e₁ e₂ F (thE e₂ G)
  have h4 := thE_mul e₁ e₂ (thE e₁ (thE e₁ F)) G
  have h5 := thE_mul e₁ e₂ (thE e₁ F) (thE e₂ G)
  have h6 := thE_mul e₁ e₂ F (thE e₂ (thE e₂ G))
  have key := sym_sq_jets (X : ℚ⟦X⟧) F (thE e₁ F) (thE e₁ (thE e₁ F))
    (thE e₁ (thE e₁ (thE e₁ F))) G (thE e₂ G) (thE e₂ (thE e₂ G)) (thE e₂ (thE e₂ (thE e₂ G)))
  rw [← hF', ← hG', hF, hG] at key
  have e2 : thE (e₁ + e₂) (thE (e₁ + e₂) (F * G)) =
      thE e₁ (thE e₁ F) * G + 2 * thE e₁ F * thE e₂ G + F * thE e₂ (thE e₂ G) := by
    rw [h1, map_add, h2, h3]; ring
  have e3 : thE (e₁ + e₂) (thE (e₁ + e₂) (thE (e₁ + e₂) (F * G))) =
      thE e₁ (thE e₁ (thE e₁ F)) * G + 3 * thE e₁ (thE e₁ F) * thE e₂ G +
        3 * thE e₁ F * thE e₂ (thE e₂ G) + F * thE e₂ (thE e₂ (thE e₂ G)) := by
    rw [e2, map_add, map_add, h4, mul_assoc, thE_ofNat_mul, h5, h6]
    ring
  have hD : DOp (e₁ + e₂) (F * G) = DJ X (F * G) (thE e₁ F * G + F * thE e₂ G)
      (thE e₁ (thE e₁ F) * G + 2 * thE e₁ F * thE e₂ G + F * thE e₂ (thE e₂ G))
      (thE e₁ (thE e₁ (thE e₁ F)) * G + 3 * thE e₁ (thE e₁ F) * thE e₂ G +
        3 * thE e₁ F * thE e₂ (thE e₂ G) + F * thE e₂ (thE e₂ (thE e₂ G))) := by
    rw [DOp, e3, e2, h1]; simp only [DJ]
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h0; have := congrArg (coeff 0) h0; simp at this; rw [map_ofNat] at this; norm_num at this
  rw [hD]
  have : 2 * DJ X (F * G) (thE e₁ F * G + F * thE e₂ G)
      (thE e₁ (thE e₁ F) * G + 2 * thE e₁ F * thE e₂ G + F * thE e₂ (thE e₂ G))
      (thE e₁ (thE e₁ (thE e₁ F)) * G + 3 * thE e₁ (thE e₁ F) * thE e₂ G +
        3 * thE e₁ F * thE e₂ (thE e₂ G) + F * thE e₂ (thE e₂ (thE e₂ G))) = 0 := by
    rw [key]; ring
  exact (mul_eq_zero.mp this).resolve_left h2ne

/-- The coefficients of the Gauss operator: `[xⁿ](gaussOp e f) = (144(n + e)² − 4)fₙ −
9(4(n − 1 + e) + 1)²f_{n−1}`. -/
theorem coeff_gaussOp (e : ℚ) (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (gaussOp e f) = (144 * ((n + 1 : ℚ) + e) ^ 2 - 4) * coeff (n + 1) f -
      9 * (4 * ((n : ℚ) + e) + 1) ^ 2 * coeff n f := by
  simp only [gaussOp, map_sub, map_add, coeff_ofNat_mul, coeff_succ_X_mul, coeff_thE]
  push_cast; ring

theorem coeff_zero_gaussOp (e : ℚ) (f : ℚ⟦X⟧) :
    coeff 0 (gaussOp e f) = (144 * e ^ 2 - 4) * coeff 0 f := by
  simp only [gaussOp, map_sub, coeff_ofNat_mul, coeff_zero_X_mul, coeff_thE]
  push_cast; ring

/-- The coefficients of `DOp`: `[xⁿ](DOp e w) = 8(n + e)(9(n + e)² − 1)wₙ −
9(2(n − 1 + e) + 1)³w_{n−1}`. -/
theorem coeff_DOp (e : ℚ) (w : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (DOp e w) = 8 * ((n + 1 : ℚ) + e) * (9 * ((n + 1 : ℚ) + e) ^ 2 - 1) *
      coeff (n + 1) w - 9 * (2 * ((n : ℚ) + e) + 1) ^ 3 * coeff n w := by
  simp only [DOp, map_sub, map_add, coeff_ofNat_mul, coeff_succ_X_mul, coeff_thE]
  push_cast; ring

theorem coeff_zero_DOp (e : ℚ) (w : ℚ⟦X⟧) :
    coeff 0 (DOp e w) = 8 * e * (9 * e ^ 2 - 1) * coeff 0 w := by
  simp only [DOp, map_sub, coeff_ofNat_mul, coeff_zero_X_mul, coeff_thE]
  push_cast; ring

/-- The coefficients of `₂F₁(a, a; c; x)`. -/
def hyp2 (a c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (n + a) ^ 2 / ((n + 1) * (n + c)) * hyp2 a c n

/-- The coefficients of `₃F₂(a, a, a; b, c; x)`. -/
def hyp3 (a b c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (n + a) ^ 3 / ((n + 1) * (n + b) * (n + c)) * hyp3 a b c n

/-- `F₋ = ₂F₁(1/12, 1/12; 2/3; x)`. -/
noncomputable def Fm : ℚ⟦X⟧ := mk (hyp2 (1 / 12) (2 / 3))
/-- `F₊ = ₂F₁(5/12, 5/12; 4/3; x)`. -/
noncomputable def Fp : ℚ⟦X⟧ := mk (hyp2 (5 / 12) (4 / 3))

/-- **`y₋ = x^{−1/6}F₋` solves the Gauss equation** (`lem:blpl-sigmaode`). -/
theorem gaussOp_Fm : gaussOp (-1 / 6) Fm = 0 := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_gaussOp]; norm_num
  · rw [coeff_gaussOp]
    simp only [Fm, coeff_mk, hyp2, map_zero]
    field_simp
    ring

/-- **`y₊ = x^{1/6}F₊` solves the Gauss equation** (`lem:blpl-sigmaode`). -/
theorem gaussOp_Fp : gaussOp (1 / 6) Fp = 0 := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_gaussOp]; norm_num
  · rw [coeff_gaussOp]
    simp only [Fp, coeff_mk, hyp2, map_zero]
    field_simp
    ring

/-- `DOp e w = 0` as a recurrence, for `e(9e² − 1) = 0`. -/
theorem DOp_eq_zero_iff_coeff {e : ℚ} (he : e * (9 * e ^ 2 - 1) = 0) (w : ℚ⟦X⟧) :
    DOp e w = 0 ↔ ∀ n : ℕ, 8 * ((n + 1 : ℚ) + e) * (9 * ((n + 1 : ℚ) + e) ^ 2 - 1) *
      coeff (n + 1) w = 9 * (2 * ((n : ℚ) + e) + 1) ^ 3 * coeff n w := by
  constructor
  · intro h n
    have := coeff_DOp e w n
    rw [h, map_zero] at this
    linear_combination -this
  · intro h
    ext n
    rcases n with _ | n
    · rw [coeff_zero_DOp, map_zero]; linear_combination (8 * coeff 0 w) * he
    · rw [coeff_DOp, map_zero, h n]; ring

/-- **Uniqueness of the Frobenius solution**: a solution `w` of `DOp e w = 0` with `w(0) = 1` is
`₃F₂`, when the recurrence is nondegenerate. -/
theorem eq_hyp3_of_DOp {e a b c : ℚ} (he : e * (9 * e ^ 2 - 1) = 0) {w : ℚ⟦X⟧}
    (hw : DOp e w = 0) (h0 : coeff 0 w = 1)
    (hne : ∀ n : ℕ, 8 * ((n + 1 : ℚ) + e) * (9 * ((n + 1 : ℚ) + e) ^ 2 - 1) ≠ 0)
    (hrat : ∀ n : ℕ, 9 * (2 * ((n : ℚ) + e) + 1) ^ 3 /
      (8 * ((n + 1 : ℚ) + e) * (9 * ((n + 1 : ℚ) + e) ^ 2 - 1)) =
        (n + a) ^ 3 / ((n + 1) * (n + b) * (n + c))) :
    w = mk (hyp3 a b c) := by
  rw [DOp_eq_zero_iff_coeff he] at hw
  ext n
  rw [coeff_mk]
  induction n with
  | zero => simpa [hyp3] using h0
  | succ n ih =>
    rw [hyp3, ← hrat n, ← ih, div_mul_eq_mul_div, eq_div_iff (hne n)]
    linear_combination hw n

theorem coeff_zero_mul_one {F G : ℚ⟦X⟧} (hF : coeff 0 F = 1) (hG : coeff 0 G = 1) :
    coeff 0 (F * G) = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply, map_mul] at *
  rw [hF, hG, one_mul]

theorem coeff_zero_Fm : coeff 0 Fm = 1 := by simp [Fm, hyp2]
theorem coeff_zero_Fp : coeff 0 Fp = 1 := by simp [Fp, hyp2]

/-- **Clausen, `f₀ = y₋y₊`** (`lem:blpl-sigmaode`): `F₋F₊ = ₃F₂(1/2, 1/2, 1/2; 2/3, 4/3; x)`. -/
theorem clausen_zero : Fm * Fp = mk (hyp3 (1 / 2) (2 / 3) (4 / 3)) := by
  have h := sym_sq (-1 / 6) (1 / 6) gaussOp_Fm gaussOp_Fp
  rw [show (-1 / 6 : ℚ) + 1 / 6 = 0 by norm_num] at h
  have hne : ∀ n : ℕ, 8 * ((n + 1 : ℚ) + 0) * (9 * ((n + 1 : ℚ) + 0) ^ 2 - 1) ≠ 0 := by
    intro n
    have : 8 * ((n + 1 : ℚ) + 0) * (9 * ((n + 1 : ℚ) + 0) ^ 2 - 1)
        = 8 * (n + 1) * ((3 * n + 2) * (3 * n + 4)) := by ring
    rw [this]; positivity
  refine eq_hyp3_of_DOp (by norm_num) h (coeff_zero_mul_one coeff_zero_Fm coeff_zero_Fp)
    hne (fun n ↦ ?_)
  rw [div_eq_div_iff (hne n) (by positivity)]
  ring

/-- **Clausen, `f₋ = y₋²`** (`lem:blpl-sigmaode`): `F₋² = ₃F₂(1/6, 1/6, 1/6; 1/3, 2/3; x)`. -/
theorem clausen_minus : Fm * Fm = mk (hyp3 (1 / 6) (1 / 3) (2 / 3)) := by
  have h := sym_sq (-1 / 6) (-1 / 6) gaussOp_Fm gaussOp_Fm
  have hne : ∀ n : ℕ, 8 * ((n + 1 : ℚ) + (-1 / 6 + -1 / 6)) *
      (9 * ((n + 1 : ℚ) + (-1 / 6 + -1 / 6)) ^ 2 - 1) ≠ 0 := by
    intro n
    have : 8 * ((n + 1 : ℚ) + (-1 / 6 + -1 / 6)) * (9 * ((n + 1 : ℚ) + (-1 / 6 + -1 / 6)) ^ 2 - 1)
        = 8 * (n + 2 / 3) * ((3 * n + 1) * (3 * n + 3)) := by ring
    rw [this]; positivity
  refine eq_hyp3_of_DOp (by norm_num) h (coeff_zero_mul_one coeff_zero_Fm coeff_zero_Fm)
    hne (fun n ↦ ?_)
  rw [div_eq_div_iff (hne n) (by positivity)]
  ring

/-- **Clausen, `f₊ = y₊²`** (`lem:blpl-sigmaode`): `F₊² = ₃F₂(5/6, 5/6, 5/6; 4/3, 5/3; x)`. -/
theorem clausen_plus : Fp * Fp = mk (hyp3 (5 / 6) (4 / 3) (5 / 3)) := by
  have h := sym_sq (1 / 6) (1 / 6) gaussOp_Fp gaussOp_Fp
  have hne : ∀ n : ℕ, 8 * ((n + 1 : ℚ) + (1 / 6 + 1 / 6)) *
      (9 * ((n + 1 : ℚ) + (1 / 6 + 1 / 6)) ^ 2 - 1) ≠ 0 := by
    intro n
    have : 8 * ((n + 1 : ℚ) + (1 / 6 + 1 / 6)) * (9 * ((n + 1 : ℚ) + (1 / 6 + 1 / 6)) ^ 2 - 1)
        = 8 * (n + 4 / 3) * ((3 * n + 3) * (3 * n + 5)) := by ring
    rw [this]; positivity
  refine eq_hyp3_of_DOp (by norm_num) h (coeff_zero_mul_one coeff_zero_Fp coeff_zero_Fp)
    hne (fun n ↦ ?_)
  rw [div_eq_div_iff (hne n) (by positivity)]
  ring

end PS

/-! ### Local exponents and the modular parameter -/

section Exponents

variable {K : Type*} [Field K]

/-- **`72𝒟_x` in `d = d/dx`** (`lem:blpl-sigmaode`): with `ϑ = xd`, on the jet `(v, v', v'', v''')`,
`72𝒟_x = −72x³(x − 1)d³ − 108x²(3x − 2)d² − 2x(117x − 32)d − 9x`. -/
theorem DOp_dform (x v₀ v₁ v₂ v₃ : K) :
    DJ x v₀ (x * v₁) (x ^ 2 * v₂ + x * v₁) (x ^ 3 * v₃ + 3 * x ^ 2 * v₂ + x * v₁) =
      -72 * x ^ 3 * (x - 1) * v₃ - 108 * x ^ 2 * (3 * x - 2) * v₂ - 2 * x * (117 * x - 32) * v₁ -
        9 * x * v₀ := by
  simp only [DJ]; ring

/-- **The Gauss operator in `d = d/dx`**: `144 × Gauss = −144x²(x − 1)d² − 72x(3x − 2)d − 9x − 4`. -/
theorem gauss_dform (x v₀ v₁ v₂ : K) :
    gJ x v₀ (x * v₁) (x ^ 2 * v₂ + x * v₁) =
      -144 * x ^ 2 * (x - 1) * v₂ - 72 * x * (3 * x - 2) * v₁ - (9 * x + 4) * v₀ := by
  simp only [gJ]; ring

/-- **Exponents of `𝒟` at `x = 0`**: `ϑ(ϑ − 1/3)(ϑ + 1/3)`, roots `−1/3, 0, 1/3`. -/
theorem indicial_D_zero [CharZero K] (ρ : K) :
    72 * ρ ^ 3 - 8 * ρ = 0 ↔ ρ = -1 / 3 ∨ ρ = 0 ∨ ρ = 1 / 3 := by
  have : 72 * ρ ^ 3 - 8 * ρ = 72 * (ρ + 1 / 3) * ρ * (ρ - 1 / 3) := by ring
  rw [this]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · left; linear_combination h
      · right; left; exact h
    · right; right; linear_combination h
  · rintro (h | h | h) <;> rw [h] <;> ring

/-- **Exponents of `𝒟` at `x = 1`**: from `DOp_dform`, the leading terms at `x = 1` are
`−72(x − 1)d³ − 108d²`, with indicial polynomial `−72ρ(ρ − 1)(ρ − 2) − 108ρ(ρ − 1) =
−36ρ(ρ − 1)(2ρ − 1)`: exponents `0, 1/2, 1`. -/
theorem indicial_D_one (ρ : K) :
    -72 * ρ * (ρ - 1) * (ρ - 2) - 108 * ρ * (ρ - 1) = -36 * ρ * (ρ - 1) * (2 * ρ - 1) ∧
      (-72 : K) * 1 ^ 3 = -72 ∧ (-108 : K) * 1 ^ 2 * (3 * 1 - 2) = -108 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Exponents of `𝒟` at `x = ∞`**: the top `x`-coefficient of `72𝒟_x` is `−9(2ϑ + 1)³`; on
`x^{−ρ}` it is `−9(1 − 2ρ)³`: the triple exponent `1/2`. -/
theorem indicial_D_infty (b₀ b₁ b₂ b₃ ρ : K) :
    72 * b₃ + 108 * b₂ + 54 * b₁ + 9 * b₀ = 9 * (8 * b₃ + 12 * b₂ + 6 * b₁ + b₀) ∧
      72 * (-ρ) ^ 3 + 108 * (-ρ) ^ 2 + 54 * (-ρ) + 9 = 9 * (1 - 2 * ρ) ^ 3 := by
  constructor <;> ring

/-- **Exponents of the Gauss operator** at `0`, `1`, `∞`: `144ρ² − 4 = 144(ρ + 1/6)(ρ − 1/6)`;
`−144ρ(ρ − 1) − 72ρ = −72ρ(2ρ − 1)`; `144ρ² − 72ρ + 9 = 9(4ρ − 1)²` on `x^{−ρ}`. Exponents
`∓1/6 | 0, 1/2 | 1/4, 1/4`, differences `1/3, 1/2, 0` (the `(2, 3, ∞)` triangle). -/
theorem indicial_G [CharZero K] (ρ : K) :
    144 * ρ ^ 2 - 4 = 144 * (ρ + 1 / 6) * (ρ - 1 / 6) ∧
      -144 * ρ * (ρ - 1) - 72 * ρ = -72 * ρ * (2 * ρ - 1) ∧
      144 * (-ρ) ^ 2 + 72 * (-ρ) + 9 = 9 * (4 * ρ - 1) ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Fuchs relations**: the exponents of the Gauss operator sum to `1` and those of `𝒟` to `3`
(three singular points, orders `2` and `3`), and the exponent differences are `1/3, 1/2, 0`. -/
theorem fuchs_relations :
    ((-1 / 6 : ℚ) + 1 / 6) + (0 + 1 / 2) + (1 / 4 + 1 / 4) = 1 ∧
      ((-1 / 3 : ℚ) + 0 + 1 / 3) + (0 + 1 / 2 + 1) + (1 / 2 + 1 / 2 + 1 / 2) = 3 ∧
      (1 / 6 : ℚ) - (-1 / 6) = 1 / 3 ∧ (1 / 2 : ℚ) - 0 = 1 / 2 ∧ (1 / 4 : ℚ) - 1 / 4 = 0 := by
  norm_num

/-- **`σ_c`** (`rem:blpl-H3modular`): `x = 64σ/27 = 1` iff `σ = σ_c = 27/64`. -/
theorem sigma_c_iff [CharZero K] (σ : K) : 64 * σ / 27 = 1 ↔ σ = 27 / 64 := by
  constructor <;> intro h
  · field_simp at h; linear_combination h / 64
  · rw [h]; norm_num

/-- **The modular parameter** (`rem:blpl-H3modular`): with `x = J(τ) = j(τ)/1728`, `j = 4096σ`;
`σ = 0` is `j = 0` (`τ = e^{2πi/3}`) and `σ = σ_c` is `j = 1728` (`τ = i`). -/
theorem j_eq [CharZero K] (σ : K) :
    1728 * (64 * σ / 27) = 4096 * σ ∧ (4096 : K) * (27 / 64) = 1728 := by
  constructor
  · field_simp; ring
  · norm_num

end Exponents

end K3Atoms.BlowupPlane
