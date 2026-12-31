/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The entry theorems for blow-ups at complex parameters

Supports Corollaries `tr:cor:complex`, `tr:cor:tau0` and `tr:cor:complex-Y` of the follow-on
paper "Atoms of cubic threefolds and fourfolds under blow-up": the exact and structural parts of the
extension of the entry theorems for the blow-ups of a point, a line, a plane of a cubic fourfold and
of a point and a line of a cubic threefold from real parameters to an open neighbourhood of the real
locus.

## Main results

* `slope`, `slope_lt_iff`: `c_j < c_{j+1}` if and only if `Im((u_j − u_{j+1}) e^{−iθ}) > 0`,
  the form of hypothesis (E2) used in `eq:complex-order`.
* `im_mul_exp_neg`: `Im(d e^{−iθ}) = |d| sin(arg d − θ)`, so each condition is an open
  half-circle in `θ`.
* `admissible_of_strictMono`: strictly ordered slopes give an admissible direction.
* `isOpen_setOf_forall_pos`: a finite family of strict inequalities between continuous
  functions cuts out an open set.
* `SectorTransport`, `transport_joinedIn`: a property that is locally constant on a set
  (here, that an exceptional object spans a sector, by the parametric Hukuhara–Turrittin
  theorem) is constant along paths in it.
* `EntryInputs`, `entry_of_joinedIn`, `isOpen_entry_set`: the abstract form of
  `tr:cor:complex` and the openness of the set of endpoints.
* `rotate_q`: `q / z_t^k = |q| / (e^{i(θ − arg q / k)} / t)^k`, the reduction of complex `q`
  to the ray `θ − arg q / k`.
* `det2`, `det2_mul_left`, `det2_smul`, `det2_zeta_pos`, `det2_five_add_zeta_pos`: the
  orientation of `ϖ` with `ϖ(λ₂) = μ ϖ(λ₁)` is the sign of `Im μ`, and complex scaling
  preserves it.
* `q0_identity`, `norm_sA_lt_one_iff`: `8r⁴/(1+r)³ = (1−s_A)⁴/(1+s_A)` for
  `s_A = (1−r)/(1+r)`, and `|s_A| < 1 ↔ 0 < Re r`.

## Implementation notes

The analytic inputs (the deformation lemmas, the zero-sector lemmas, the entry theorem
itself) enter through the hypothesis structures `SectorTransport` and `EntryInputs`.
-/

@[expose] public section

open Filter Topology Complex Set

namespace K3Atoms.EntryOpenScope

/-! ### Slopes and half-circles -/

/-- The phase slope `c_u = −Im((u − u₀) e^{−iθ}) / π` of hypothesis (E2). -/
noncomputable def slope (u u₀ : ℂ) (θ : ℝ) : ℝ :=
  -((u - u₀) * exp (-((θ : ℂ) * I))).im / Real.pi

theorem slope_lt_iff (u v u₀ : ℂ) (θ : ℝ) :
    slope u u₀ θ < slope v u₀ θ ↔ 0 < ((u - v) * exp (-((θ : ℂ) * I))).im := by
  unfold slope
  rw [div_lt_div_iff_of_pos_right Real.pi_pos]
  have : ((u - v) * exp (-((θ : ℂ) * I))).im =
      ((u - u₀) * exp (-((θ : ℂ) * I))).im - ((v - u₀) * exp (-((θ : ℂ) * I))).im := by
    rw [← Complex.sub_im]; ring_nf
  rw [this]; constructor <;> intro h <;> linarith

theorem slope_neg_iff (u u₀ : ℂ) (θ : ℝ) :
    slope u u₀ θ < 0 ↔ 0 < ((u - u₀) * exp (-((θ : ℂ) * I))).im := by
  unfold slope
  rw [div_neg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith [Real.pi_pos]
    · linarith
  · intro h; right; exact ⟨by linarith, Real.pi_pos⟩

/-- `Im(d e^{−iθ}) = |d| sin(arg d − θ)`: each condition of `eq:complex-order` says that `θ`
lies in the open half-circle `(arg d − π, arg d)`. -/
theorem im_mul_exp_neg (d : ℂ) (θ : ℝ) :
    (d * exp (-((θ : ℂ) * I))).im = ‖d‖ * Real.sin (d.arg - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I d]
  rw [mul_assoc, ← Complex.exp_add]
  have : (d.arg : ℂ) * I + -((θ : ℂ) * I) = ((d.arg - θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Strictly increasing `Im(u_j e^{−iθ})` (equivalently, strictly ordered slopes) give
`(u_i − u_j) e^{−iθ} ∉ ℝ` for `i ≠ j`: the direction `θ` is admissible for every row. -/
theorem admissible_of_strictMono {n : ℕ} (u : Fin n → ℂ) (θ : ℝ)
    (h : StrictMono fun j => (u j * exp (-((θ : ℂ) * I))).im) :
    ∀ i j, i ≠ j → ((u i - u j) * exp (-((θ : ℂ) * I))).im ≠ 0 := by
  intro i j hij
  rw [sub_mul, Complex.sub_im, sub_ne_zero]
  exact fun e => hij (h.injective e)

/-! ### Openness -/

/-- Finitely many strict inequalities between continuous functions cut out an open set. -/
theorem isOpen_setOf_forall_pos {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f : ι → X → ℝ} (hf : ∀ j, Continuous (f j)) :
    IsOpen {x | ∀ j, 0 < f j x} := by
  have : {x | ∀ j, 0 < f j x} = ⋂ j, {x | 0 < f j x} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hf j)

/-- The conditions `Im(d_j(ρ) e^{−iθ}) > 0`, `d_j` continuous, cut out an open set of
`(ρ, θ)`. -/
theorem isOpen_order {X : Type*} [TopologicalSpace X] {m : ℕ} {d : Fin m → X → ℂ}
    (hd : ∀ j, Continuous (d j)) :
    IsOpen {p : X × ℝ | ∀ j, 0 < (d j p.1 * exp (-((p.2 : ℂ) * I))).im} := by
  have he : Continuous fun p : X × ℝ => exp (-((p.2 : ℂ) * I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).neg
  have hc : ∀ j, Continuous fun p : X × ℝ => (d j p.1 * exp (-((p.2 : ℂ) * I))).im :=
    fun j => Complex.continuous_im.comp (((hd j).comp continuous_fst).mul he)
  exact isOpen_setOf_forall_pos hc

/-! ### Transport along paths -/

/-- Hypothesis structure standing for the deformation lemmas (`lem:blp-deform`, `lem:bll-deform`(1),
`lem:blpl-deform`, `lem:bly-deform`, via the parametric Hukuhara–Turrittin theorem): the property
`Spans` is locally constant on the set `S` of admissible parameters. -/
structure SectorTransport {P : Type*} [TopologicalSpace P] (S : Set P) (Spans : P → Prop) :
    Prop where
  locally_constant : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → (Spans y ↔ Spans x)

/-- A property locally constant on `S` is constant along paths in `S`. -/
theorem transport_joinedIn {P : Type*} [TopologicalSpace P] {S : Set P} {Spans : P → Prop}
    (H : SectorTransport S Spans) {x y : P} (hxy : JoinedIn S x y) (hx : Spans x) :
    Spans y := by
  let γ := hxy.somePath
  have hγ : ∀ a, γ a ∈ S := hxy.somePath_mem
  have hlc : IsLocallyConstant fun a => Spans (γ a) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have h1 := H.locally_constant (γ a) (hγ a)
    have h2 := (γ.continuous.tendsto a).eventually h1
    filter_upwards [h2] with b hb
    exact propext (hb (hγ b))
  have := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)
  simp only [Path.source, Path.target, γ] at this
  rwa [← this]

/-- Hypothesis structure standing for the entry theorem (`thm:blowup-entry`, with
`rem:blowup-E3prime` for the plane): (E1), (E2) and (E3) at a parameter give its
conclusions. -/
structure EntryInputs {P : Type*} (E1 E2 E3 Concl : P → Prop) : Prop where
  entry : ∀ x, E1 x → E2 x → E3 x → Concl x

/-- The abstract form of `tr:cor:complex`. `S` is the set where the slopes are ordered
as in the decomposition (so (E2) holds on `S`); the spanning property (E1) holds at the real
starting point `x₀` and is transported along paths in `S`; (E3) is checked at the endpoint. -/
theorem entry_of_joinedIn {P : Type*} [TopologicalSpace P] {S : Set P}
    {E1 E2 E3 Concl : P → Prop} (HT : SectorTransport S E1) (HE : EntryInputs E1 E2 E3 Concl)
    (hS : ∀ x ∈ S, E2 x) {x₀ x₁ : P} (h₀ : E1 x₀) (hj : JoinedIn S x₀ x₁) (h₃ : E3 x₁) :
    Concl x₁ :=
  HE.entry x₁ (transport_joinedIn HT hj h₀) (hS x₁ (hj.mem.2)) h₃

/-- The set of endpoints is open when `S` and the (E3) locus are open, in a locally path
connected space such as `ℂ × ℝ`. -/
theorem isOpen_entry_set {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P]
    {S T : Set P} (hS : IsOpen S) (hT : IsOpen T) (x₀ : P) :
    IsOpen (pathComponentIn S x₀ ∩ T) :=
  (hS.pathComponentIn x₀).inter hT

/-! ### Complex `q` -/

/-- `q / z_t^k = |q| / (e^{i(θ − arg q / k)} / t)^k` for `z_t = e^{iθ}/t`: the charge at
complex `q` on the ray `θ` is the charge at `|q|` on the ray `θ − arg q / k`. -/
theorem rotate_q (q : ℂ) (θ t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    q / (exp ((θ : ℂ) * I) / t) ^ k =
      (‖q‖ : ℂ) / (exp (((θ - q.arg / k : ℝ) : ℂ) * I) / t) ^ k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have e1 : exp (((θ - q.arg / k : ℝ) : ℂ) * I) ^ k =
      exp ((θ : ℂ) * I) ^ k * (exp ((q.arg : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [div_pow, div_pow, e1]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q]
  have hne : exp ((q.arg : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : exp ((θ : ℂ) * I) ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  by_cases ht : (t : ℂ) = 0
  · simp [ht, hk]
  · have htk : (t : ℂ) ^ k ≠ 0 := pow_ne_zero _ ht
    field_simp

/-! ### Orientation -/

/-- The determinant of the `ℝ`-linear map `ℝ² → ℂ` sending the basis to `a, b`, in the basis
`(1, i)` of `ℂ`: `Im(ā b)`. -/
noncomputable def det2 (a b : ℂ) : ℝ := (starRingEnd ℂ a * b).im

/-- `ϖ(λ₂) = μ ϖ(λ₁)` gives determinant `|ϖ(λ₁)|² Im μ`. -/
theorem det2_mul_left (c μ : ℂ) : det2 c (μ * c) = Complex.normSq c * μ.im := by
  unfold det2
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- Multiplying `ϖ` by `κ ∈ ℂ^×` multiplies the determinant by `|κ|²`. -/
theorem det2_smul (κ a b : ℂ) : det2 (κ * a) (κ * b) = Complex.normSq κ * det2 a b := by
  unfold det2
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- For `μ = ζ₃ = e^{2πi/3}` (the point of `X`) the orientation is positive when
`ϖ(λ₁) ≠ 0`. -/
theorem det2_zeta_pos {c : ℂ} (hc : c ≠ 0) :
    0 < det2 c (exp ((2 * Real.pi / 3 : ℝ) * I) * c) := by
  rw [det2_mul_left, Complex.exp_ofReal_mul_I_im]
  apply mul_pos (Complex.normSq_pos.mpr hc)
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

/-- For `μ = 5 + ζ₃` (the point of `Y`) the orientation is positive when `ϖ(λ₁) ≠ 0`. -/
theorem det2_five_add_zeta_pos {c : ℂ} (hc : c ≠ 0) :
    0 < det2 c ((5 + exp ((2 * Real.pi / 3 : ℝ) * I)) * c) := by
  rw [det2_mul_left]
  apply mul_pos (Complex.normSq_pos.mpr hc)
  rw [Complex.add_im, Complex.exp_ofReal_mul_I_im]
  have : 0 < Real.sin (2 * Real.pi / 3) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]
  simpa using this

/-! ### The Kähler bound for the points -/

/-- `8r⁴/(1+r)³ = (1 − s_A)⁴/(1 + s_A)` for `s_A = (1 − r)/(1 + r)`. -/
theorem q0_identity (r : ℂ) (hr : 1 + r ≠ 0) :
    8 * r ^ 4 / (1 + r) ^ 3 =
      (1 - (1 - r) / (1 + r)) ^ 4 / (1 + (1 - r) / (1 + r)) := by
  have h2 : (1 : ℂ) + (1 - r) / (1 + r) = 2 / (1 + r) := by field_simp; ring
  have h3 : (1 : ℂ) - (1 - r) / (1 + r) = 2 * r / (1 + r) := by field_simp; ring
  rw [h2, h3]
  field_simp
  ring

/-- `|s_A| < 1` if and only if `Re r > 0`, for `s_A = (1 − r)/(1 + r)`. -/
theorem norm_sA_lt_one_iff (r : ℂ) (hr : 1 + r ≠ 0) :
    ‖(1 - r) / (1 + r)‖ < 1 ↔ 0 < r.re := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hr)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
    Complex.add_im]
  constructor <;> intro h <;> nlinarith

end K3Atoms.EntryOpenScope
