/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.NaturalSOD

/-!
# All admissible rays: the algebra of a mutation at a slope tie

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the exact
parts of the extension of the entry theorems for blow-ups to all admissible rays, beyond
arXiv:2608.12191: the class-level algebra in the proof of `tr:cor:rays`, the conclusion of
`rays:lem:zero-transport` from its analytic inputs, and the elementary statement that ordered slopes
force every gap of phases to grow.

`M` is a module over a commutative ring `R` with a bilinear form `χ` (the Euler form). A
decomposition `⟨B₁, …, B_m⟩` has `χ(B_j, B_i) = 0` for `j > i`.

## Main definitions

* `lmut χ e x = x − χ(e, x) e`, `rmut χ e x = x − χ(x, e) e`;
* `mutSpan χ a x`: the class `x + Σ c_i a_i`, `c = −G⁻¹ (χ(a_i, x))`, `G = (χ(a_i, a_j))`;
* `lmutEquiv`: `L_e` as an equivalence `{x | χ(x, e) = 0} ≃ {y | χ(e, y) = 0}`;
* `ZeroTransport`: the inputs of `rays:lem:zero-transport`, as hypotheses.

## Main results

* Thin through thin: `chi_lmut`, `chi_lmut_self`, `chi_lmut_right`, `chi_lmut_left`,
  `lmut_unique`, `rmut_lmut`, `lmut_rmut`.
* The atom through a thin component: `chi_lmut_lmut` (isometry), `lmutEquiv`,
  `chi_lmutEquiv`.
* A thin component through the atom (any rank): `chi_mutSpan`, `mutSpan_unique`,
  `chi_mutSpan_self`, `chi_mutSpan_of_right`; in rank two `mutSpan_two` (Cramer's rule).
* Three components with the atom in the middle: `chain_three`, `chain_three_unique`.
* Slope differences: `slope_sub`, `slope_lt_iff_sin`, `slope_order_before`, `slope_order_after`,
  `slope_eq_iff`.
* `ZeroTransport.tendsto_plus`: the limit is the same on both sides of the tie.
* `gaps_eventually`: strictly increasing slopes and bounded remainders give arbitrarily large gaps.

## What stays a hypothesis

The spaces `𝒜_u(θ)`, the containment of the Stokes factors, the slope rule and the limit of the
charge on the atom are not formalized: they are inputs of the paper's theorem. The fields of
`ZeroTransport` are hypotheses.

## References

* arXiv:2608.12191v4, Proposition `prop:natural-sod`; Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.Rays

open Matrix

section Algebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (χ : M →ₗ[R] M →ₗ[R] R)

/-- `L_e x = x − χ(e, x) e`. -/
def lmut (e x : M) : M := x - χ e x • e

/-- `R_e x = x − χ(x, e) e`. -/
def rmut (e x : M) : M := x - χ x e • e

/-! ### Thin through thin -/

variable {χ}

/-- **`χ(e, L_e x) = 0`** if `χ(e, e) = 1`. -/
theorem chi_lmut {e : M} (he : χ e e = 1) (x : M) : χ e (lmut χ e x) = 0 := by
  simp [lmut, he]

/-- **`χ(R_e x, e) = 0`** if `χ(e, e) = 1`. -/
theorem chi_rmut {e : M} (he : χ e e = 1) (x : M) : χ (rmut χ e x) e = 0 := by
  simp [rmut, he]

/-- **`L_e` is an isometry on `{a | χ(a, e) = 0}`:** `χ(L_e a, L_e a') = χ(a, a')`. -/
theorem chi_lmut_lmut {e a : M} (he : χ e e = 1) (ha : χ a e = 0) (a' : M) :
    χ (lmut χ e a) (lmut χ e a') = χ a a' := by
  simp [lmut, he, ha]

/-- **`χ(L_e x, L_e x) = χ(x, x)`** if `χ(e, e) = 1` and `χ(x, e) = 0`. -/
theorem chi_lmut_self {e x : M} (he : χ e e = 1) (hx : χ x e = 0) :
    χ (lmut χ e x) (lmut χ e x) = χ x x :=
  chi_lmut_lmut he hx x

/-- **Components to the right stay semiorthogonal:** `χ(f, e) = χ(f, x) = 0` implies
`χ(f, L_e x) = 0`. -/
theorem chi_lmut_right {e x f : M} (h1 : χ f e = 0) (h2 : χ f x = 0) : χ f (lmut χ e x) = 0 := by
  simp [lmut, h1, h2]

/-- **Components to the left stay semiorthogonal:** `χ(e, g) = χ(x, g) = 0` implies
`χ(L_e x, g) = 0`. -/
theorem chi_lmut_left {e x g : M} (h1 : χ e g = 0) (h2 : χ x g = 0) : χ (lmut χ e x) g = 0 := by
  simp [lmut, h1, h2]

/-- **Uniqueness:** the only class `x + c e` with `χ(e, −) = 0` is `L_e x`. -/
theorem lmut_unique {e x y : M} (he : χ e e = 1) (c : R) (hy : y = x + c • e) (h : χ e y = 0) :
    y = lmut χ e x := by
  subst hy
  simp only [map_add, map_smul, smul_eq_mul, he, mul_one] at h
  rw [lmut, eq_neg_of_add_eq_zero_right h, neg_smul, sub_eq_add_neg]

/-- **Crossing the tie in the other direction:** `R_e (L_e x) = x` if `χ(x, e) = 0`. -/
theorem rmut_lmut {e x : M} (he : χ e e = 1) (hx : χ x e = 0) : rmut χ e (lmut χ e x) = x := by
  simp [rmut, lmut, he, hx]

/-- `L_e (R_e y) = y` if `χ(e, y) = 0`. -/
theorem lmut_rmut {e y : M} (he : χ e e = 1) (hy : χ e y = 0) : lmut χ e (rmut χ e y) = y := by
  simp [rmut, lmut, he, hy]

/-! ### The atom through a thin component -/

variable (χ) in
/-- **`L_e : {x | χ(x, e) = 0} ≃ {y | χ(e, y) = 0}`**, with inverse `R_e`. -/
def lmutEquiv {e : M} (he : χ e e = 1) :
    LinearMap.ker (χ.flip e) ≃ₗ[R] LinearMap.ker (χ e) where
  toFun x := ⟨lmut χ e x, chi_lmut he x⟩
  invFun y := ⟨rmut χ e y, chi_rmut he y⟩
  map_add' x y := by ext; simp only [lmut, Submodule.coe_add, map_add, add_smul]; abel
  map_smul' c x := by
    ext; simp only [lmut, Submodule.coe_smul, map_smul, RingHom.id_apply, smul_sub, smul_assoc]
  left_inv x := Subtype.ext (rmut_lmut he x.2)
  right_inv y := Subtype.ext (lmut_rmut he y.2)

/-- **`lmutEquiv` is an isometry for `χ`.** -/
theorem chi_lmutEquiv {e : M} (he : χ e e = 1) (a a' : LinearMap.ker (χ.flip e)) :
    χ (lmutEquiv χ he a : M) (lmutEquiv χ he a' : M) = χ (a : M) (a' : M) :=
  chi_lmut_lmut he a.2 _

/-! ### A thin component through the atom -/

section Span

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (χ) in
/-- The Gram matrix `G = (χ(a_i, a_j))`. -/
def gram (a : ι → M) : Matrix ι ι R := Matrix.of fun i j ↦ χ (a i) (a j)

variable (χ) in
/-- `L_𝒜 x = x + Σ c_i a_i` with `c = −G⁻¹ (χ(a_i, x))_i`. -/
noncomputable def mutSpan (a : ι → M) (x : M) : M :=
  x + ∑ i, (-((gram χ a)⁻¹ *ᵥ fun i ↦ χ (a i) x)) i • a i

omit [DecidableEq ι] in
/-- `χ(a_i, x + Σ c_j a_j) = χ(a_i, x) + (G c)_i`. -/
theorem chi_add_comb (a : ι → M) (x : M) (c : ι → R) (i : ι) :
    χ (a i) (x + ∑ j, c j • a j) = χ (a i) x + (gram χ a *ᵥ c) i := by
  simp [gram, Matrix.mulVec, dotProduct, mul_comm]

/-- **`χ(a_i, L_𝒜 x) = 0`** if the Gram matrix is invertible. -/
theorem chi_mutSpan {a : ι → M} (hG : IsUnit (gram χ a).det) (x : M) (i : ι) :
    χ (a i) (mutSpan χ a x) = 0 := by
  rw [mutSpan, chi_add_comb, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
    Matrix.one_mulVec]
  simp

/-- **Uniqueness:** `L_𝒜 x` is the only class `x + Σ c_i a_i` with `χ(a_i, −) = 0` for all `i`. -/
theorem mutSpan_unique {a : ι → M} (hG : IsUnit (gram χ a).det) {x y : M} (c : ι → R)
    (hy : y = x + ∑ i, c i • a i) (h : ∀ i, χ (a i) y = 0) : y = mutSpan χ a x := by
  have h1 : gram χ a *ᵥ c = -fun i ↦ χ (a i) x := by
    funext i
    have := h i
    rw [hy, chi_add_comb] at this
    exact eq_neg_of_add_eq_zero_right this
  have h2 : c = -((gram χ a)⁻¹ *ᵥ fun i ↦ χ (a i) x) := by
    rw [← Matrix.mulVec_neg, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG,
      Matrix.one_mulVec]
  rw [hy, mutSpan, ← h2]

/-- `χ(L_𝒜 x, z) = χ(x, z)` if `χ(a_i, z) = 0` for all `i`. -/
theorem chi_mutSpan_of_right {a : ι → M} (x : M) {z : M} (h : ∀ i, χ (a i) z = 0) :
    χ (mutSpan χ a x) z = χ x z := by
  simp [mutSpan, h]

/-- `χ(z, L_𝒜 x) = χ(z, x)` if `χ(z, a_i) = 0` for all `i`. -/
theorem chi_mutSpan_of_left {a : ι → M} (x : M) {z : M} (h : ∀ i, χ z (a i) = 0) :
    χ z (mutSpan χ a x) = χ z x := by
  simp [mutSpan, h]

/-- **`χ(L_𝒜 x, L_𝒜 x) = χ(x, x)`** if `χ(x, a_i) = 0` for all `i`. -/
theorem chi_mutSpan_self {a : ι → M} (hG : IsUnit (gram χ a).det) {x : M}
    (hx : ∀ i, χ x (a i) = 0) : χ (mutSpan χ a x) (mutSpan χ a x) = χ x x := by
  rw [chi_mutSpan_of_right _ (chi_mutSpan hG x), chi_mutSpan_of_left _ hx]

/-! ### Three components with the atom in the middle -/

/-- **`⟨e, 𝒜, x⟩` becomes `⟨L_e L_𝒜 x, L_e 𝒜, e⟩`:** if `⟨e, a_1, …, a_n, x⟩` satisfies
`χ(e, e) = 1`, `χ(a_i, e) = χ(x, e) = χ(x, a_i) = 0` and the Gram matrix of the `a_i` is
invertible, then with `y = L_e (L_𝒜 x)` the new components are semiorthogonal
(`χ(e, y) = χ(L_e a_i, y) = χ(e, L_e a_i) = 0`), `χ(y, y) = χ(x, x)`, and
`χ(L_e a_i, L_e a_j) = χ(a_i, a_j)`; moreover `χ(a_i, y) = 0`. -/
theorem chain_three {a : ι → M} (hG : IsUnit (gram χ a).det) {e x : M} (he : χ e e = 1)
    (hae : ∀ i, χ (a i) e = 0) (hxe : χ x e = 0) (hxa : ∀ i, χ x (a i) = 0) :
    let y := lmut χ e (mutSpan χ a x)
    χ e y = 0 ∧ (∀ i, χ (lmut χ e (a i)) y = 0) ∧ (∀ i, χ e (lmut χ e (a i)) = 0) ∧
      χ y y = χ x x ∧ (∀ i j, χ (lmut χ e (a i)) (lmut χ e (a j)) = χ (a i) (a j)) ∧
      ∀ i, χ (a i) y = 0 := by
  have h1 : χ (mutSpan χ a x) e = 0 := by rw [chi_mutSpan_of_right x hae, hxe]
  refine ⟨chi_lmut he _, fun i ↦ ?_, fun i ↦ chi_lmut he _, ?_,
    fun i j ↦ chi_lmut_lmut he (hae i) _, fun i ↦ chi_lmut_right (hae i) (chi_mutSpan hG x i)⟩
  · rw [chi_lmut_lmut he (hae i), chi_mutSpan hG]
  · rw [chi_lmut_self he h1, chi_mutSpan_self hG hxa]

/-- **Uniqueness in `chain_three`:** a class `z = x + c e + Σ c_i a_i` with
`χ(e, z) = χ(a_i, z) = 0` is `L_e (L_𝒜 x)`. -/
theorem chain_three_unique {a : ι → M} (hG : IsUnit (gram χ a).det) {e x z : M} (he : χ e e = 1)
    (hae : ∀ i, χ (a i) e = 0) (c₀ : R) (c : ι → R) (hz : z = x + c₀ • e + ∑ i, c i • a i)
    (h0 : χ e z = 0) (h : ∀ i, χ (a i) z = 0) : z = lmut χ e (mutSpan χ a x) := by
  have h1 : z - c₀ • e = mutSpan χ a x := by
    refine mutSpan_unique hG c (by rw [hz]; abel) fun i ↦ ?_
    simp [h i, hae i]
  exact lmut_unique he c₀ (by rw [← h1]; abel) h0

end Span

/-- **Cramer's rule in rank two:** with `G = (χ(a_i, a_j))`, `D = det G` invertible and
`b_i = χ(a_i, x)`, the coefficients of `L_𝒜 x = x + c_1 a_1 + c_2 a_2` satisfy
`D c_1 = G_{12} b_2 − G_{22} b_1`, `D c_2 = G_{21} b_1 − G_{11} b_2`. -/
theorem mutSpan_two (a₁ a₂ x : M) {d : R}
    (hd : d * (χ a₁ a₁ * χ a₂ a₂ - χ a₁ a₂ * χ a₂ a₁) = 1) :
    mutSpan χ ![a₁, a₂] x = x + (d * (χ a₁ a₂ * χ a₂ x - χ a₂ a₂ * χ a₁ x)) • a₁ +
      (d * (χ a₂ a₁ * χ a₁ x - χ a₁ a₁ * χ a₂ x)) • a₂ := by
  have hdet : (gram χ ![a₁, a₂]).det = χ a₁ a₁ * χ a₂ a₂ - χ a₁ a₂ * χ a₂ a₁ := by
    simp [gram, Matrix.det_fin_two]
  have hG : IsUnit (gram χ ![a₁, a₂]).det := by
    rw [hdet]; exact IsUnit.of_mul_eq_one d (by rw [mul_comm]; exact hd)
  symm
  refine mutSpan_unique hG ![d * (χ a₁ a₂ * χ a₂ x - χ a₂ a₂ * χ a₁ x),
    d * (χ a₂ a₁ * χ a₁ x - χ a₁ a₁ * χ a₂ x)] (by simp [Fin.sum_univ_two, add_assoc]) fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_add, map_smul, smul_eq_mul]
    linear_combination (-χ a₁ x) * hd
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_smul,
      smul_eq_mul]
    linear_combination (-χ a₂ x) * hd

end Algebra

/-! ### Slope differences -/

section Slopes

open Complex

/-- **`c_{u'}(θ) − c_u(θ) = −ρ sin(ψ − θ)/π`** if `u' − u = ρ e^{iψ}`. -/
theorem slope_sub {u u' : ℂ} {ρ ψ : ℝ} (h : u' - u = ρ * cexp (ψ * I)) (θ : ℝ) :
    NaturalSOD.slope θ u' - NaturalSOD.slope θ u = -(ρ * Real.sin (ψ - θ)) / Real.pi := by
  have e : u' = u + ρ * cexp (ψ * I) := by rw [← h]; ring
  have e2 : (ρ : ℂ) * cexp (ψ * I) * cexp (↑(-θ) * I) = ρ * cexp (↑(ψ - θ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have e3 : ((ρ : ℂ) * cexp (↑(ψ - θ) * I)).im = ρ * Real.sin (ψ - θ) := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [NaturalSOD.slope, NaturalSOD.slope, e, add_mul, Complex.add_im, e2, e3]
  ring

variable {u u' : ℂ} {ρ ψ θ : ℝ}

/-- `c_{u'}(θ) < c_u(θ) ⟺ sin(ψ − θ) > 0`, and `c_u(θ) < c_{u'}(θ) ⟺ sin(ψ − θ) < 0`. -/
theorem slope_lt_iff_sin (hρ : 0 < ρ) (h : u' - u = ρ * cexp (ψ * I)) :
    (NaturalSOD.slope θ u' < NaturalSOD.slope θ u ↔ 0 < Real.sin (ψ - θ)) ∧
      (NaturalSOD.slope θ u < NaturalSOD.slope θ u' ↔ Real.sin (ψ - θ) < 0) := by
  have e := slope_sub h θ
  have hπ := Real.pi_pos
  constructor
  · rw [← sub_neg, e, neg_div, neg_lt_zero, div_pos_iff_of_pos_right hπ,
      mul_pos_iff_of_pos_left hρ]
  · rw [← sub_pos, e, neg_div, neg_pos, div_neg_iff]
    simp only [hπ.not_gt, and_false, false_or, hπ, and_true]
    exact ⟨fun h ↦ by by_contra hc; nlinarith [mul_nonneg hρ.le (not_lt.mp hc)],
      fun h ↦ mul_neg_of_pos_of_neg hρ h⟩

/-- **Before the tie:** `c_{u'}(θ) < c_u(θ)` for `ψ − π < θ < ψ`. -/
theorem slope_order_before (hρ : 0 < ρ) (h : u' - u = ρ * cexp (ψ * I)) (h1 : ψ - Real.pi < θ)
    (h2 : θ < ψ) : NaturalSOD.slope θ u' < NaturalSOD.slope θ u :=
  (slope_lt_iff_sin hρ h).1.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **After the tie:** `c_u(θ) < c_{u'}(θ)` for `ψ < θ < ψ + π`. -/
theorem slope_order_after (hρ : 0 < ρ) (h : u' - u = ρ * cexp (ψ * I)) (h1 : ψ < θ)
    (h2 : θ < ψ + Real.pi) : NaturalSOD.slope θ u < NaturalSOD.slope θ u' :=
  (slope_lt_iff_sin hρ h).2.2 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- **The ties are the Stokes directions:** `c_u(θ) = c_{u'}(θ) ⟺ θ ∈ ψ + πℤ`. -/
theorem slope_eq_iff (hρ : 0 < ρ) (h : u' - u = ρ * cexp (ψ * I)) :
    NaturalSOD.slope θ u = NaturalSOD.slope θ u' ↔ ∃ n : ℤ, θ = ψ + n * Real.pi := by
  have e := slope_sub h θ
  rw [eq_comm, ← sub_eq_zero, e, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
  simp only [hρ.ne', Real.pi_ne_zero, false_or, or_false, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩

end Slopes

/-! ### Transport of the limit on the zero sector -/

open Filter Topology

/-- The inputs of `rays:lem:zero-transport`: functions `f₋, f₊, g` of `t` and constants with
`f₊ = f₋ + c·g` for `t ≥ t₀`, `f₋(t) → ϖ`, and `g` exponentially small. In the application `f₋`
and `f₊` are the normalised charge pairings on the atom on the two sides of a tie, `c` is a value
of the Euler form and `g` is the normalised contribution of the thin component crossed. -/
structure ZeroTransport where
  /-- The function before the tie. -/
  fMinus : ℝ → ℂ
  /-- The function after the tie. -/
  fPlus : ℝ → ℂ
  /-- The difference, up to the constant `c`. -/
  g : ℝ → ℂ
  /-- The coefficient of `g`. -/
  c : ℂ
  /-- The limit of `fMinus`. -/
  ϖ : ℂ
  /-- The constant in the bound on `g`. -/
  C : ℝ
  /-- The exponential rate of `g`. -/
  m : ℝ
  /-- The point from which the relations hold. -/
  t₀ : ℝ
  m_pos : 0 < m
  /-- `f₊(t) = f₋(t) + c g(t)` for `t ≥ t₀`. -/
  jump : ∀ t, t₀ ≤ t → fPlus t = fMinus t + c * g t
  /-- `f₋(t) → ϖ`. -/
  tendsto_minus : Tendsto fMinus atTop (𝓝 ϖ)
  /-- `‖g(t)‖ ≤ C e^{−mt}` for `t ≥ t₀`. -/
  decay : ∀ t, t₀ ≤ t → ‖g t‖ ≤ C * Real.exp (-(m * t))

namespace ZeroTransport

/-- `g(t) → 0`. -/
theorem tendsto_g (Z : ZeroTransport) : Tendsto Z.g atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_ge_atTop Z.t₀).mono Z.decay) ?_
  have : Tendsto (fun t ↦ Real.exp (-(Z.m * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Z.m_pos)
  simpa using this.const_mul Z.C

/-- **`f₊(t) → ϖ`:** the limit is the same on both sides of the tie. -/
theorem tendsto_plus (Z : ZeroTransport) : Tendsto Z.fPlus atTop (𝓝 Z.ϖ) := by
  have h : Tendsto (fun t ↦ Z.fMinus t + Z.c * Z.g t) atTop (𝓝 Z.ϖ) := by
    simpa using Z.tendsto_minus.add (Z.tendsto_g.const_mul Z.c)
  exact h.congr' ((eventually_ge_atTop Z.t₀).mono fun t ht ↦ (Z.jump t ht).symm)

/-- The structure is inhabited with a nonzero difference: `f₋ = 1`, `g = e^{−t}`, `c = 1`. -/
noncomputable def example₁ : ZeroTransport where
  fMinus _ := 1
  fPlus t := 1 + 1 * (Real.exp (-t) : ℂ)
  g t := (Real.exp (-t) : ℂ)
  c := 1
  ϖ := 1
  C := 1
  m := 1
  t₀ := 0
  m_pos := one_pos
  jump _ _ := rfl
  tendsto_minus := tendsto_const_nhds
  decay t _ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, one_mul]

end ZeroTransport

/-- **Entry on a ray from slopes:** if `φ_j(t) = c_j t + β_j(t)` for `t ≥ t₀` with `c` strictly
increasing and `|β_j| ≤ B_j` there, then for every `N` all gaps `φ_k(t) − φ_j(t)`, `j < k`, exceed
`N` for `t` large, simultaneously. -/
theorem gaps_eventually {ι : Type*} [Finite ι] [Preorder ι] {c : ι → ℝ} (hc : StrictMono c)
    {φ β : ι → ℝ → ℝ} {B : ι → ℝ} {t₀ : ℝ} (hφ : ∀ j t, t₀ ≤ t → φ j t = c j * t + β j t)
    (hβ : ∀ j t, t₀ ≤ t → |β j t| ≤ B j) (N : ℝ) :
    ∀ᶠ t in atTop, ∀ j k, j < k → N < φ k t - φ j t := by
  rw [eventually_all]; intro j
  rw [eventually_all]; intro k
  by_cases hjk : j < k
  · have h1 : Tendsto (fun t ↦ (c k - c j) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.2 (hc hjk))
    filter_upwards [h1.eventually_gt_atTop (N + B j + B k), eventually_ge_atTop t₀] with t h2 h3 _
    have h4 := abs_le.1 (hβ j t h3)
    have h5 := abs_le.1 (hβ k t h3)
    rw [hφ j t h3, hφ k t h3]
    linarith [h4.2, h5.1]
  · exact Eventually.of_forall fun t h ↦ absurd h hjk

end K3Atoms.Rays
