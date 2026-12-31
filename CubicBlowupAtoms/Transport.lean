/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.EntryOpenScope
public import CubicBlowupAtoms.RaysMutation
public import K3Atoms.KuzA2Lattice

/-!
# One transport theorem over (parameter, direction)

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", §`tr:subsec`,
which joins the transport of `(Γ)` (`tr:thm:transport`), the entry theorem on all admissible rays
(`tr:cor:rays`) and its extension to complex parameters (`tr:cor:complex`): Lemma `tr:lem:braid`,
Theorem `tr:thm:transport`(1)–(4), Proposition `tr:prop:rigid` and Corollaries `tr:cor:rays`,
`tr:cor:complex`, `tr:cor:tau0`.

Classes live in a module `M` over a commutative ring with a bilinear form `χ` (the Euler form on
the ambient classes `H_amb`); the mutations are `Rays.lmut`, `Rays.rmut`, `Rays.mutSpan`.

## Main results

**Braids (`tr:lem:braid`).** `lmut_braid`, `mutSpan_braid` (class-level
`L_{L_𝒜ℬ} ∘ L_𝒜 = L_𝒜 ∘ L_ℬ`, components of any rank), `chi_lmutSpan_lmutSpan`, `gram_mutSpan`;
the exchanges `sigma`, `sigmaInv` on exceptional collections with `sigmaInv_sigma`,
`sigma_sigmaInv`, `sigma_comm`, `sigma_braid`; `braidAction`, an action of the braid group
(Artin presentation, `Braid`) on exceptional collections of classes; `act_eq_of_braid_eq`, the
single-valuedness of the classes.

**Transport (`tr:thm:transport`(1), (3), (4)).** `WallTransport`, `WallTransport.transport`
(local transport at walls gives transport along every path); `const_of_locally` (the period does
not depend on the direction); `PeriodLimit`, `PeriodLimit.e3_iff` (`(E3) ⇔ Π(𝐭) ∈ 𝒫`),
`entry_everywhere`, `entry_of_period`, `isOpen_period_locus`; `UniformLimits.differentiableOn`
(the period is holomorphic, from fact (iv)).

**Rigid periods (`tr:prop:rigid`).** (1) `relation_of_frequently`, `relation_of_eventually`,
`linear_relation`, `diff_relation`; (2) `eigenRel_eq`, `injective_of_eigenRel`, `PeriodData.rigid`,
`PeriodData.oriented_iff`, `isOpen_oriented`; (3) `ne_zero_of_linear_ode`,
`ne_zero_of_homogeneity`, `ne_zero_of_joint_injective`.

**The plane (`tr:lem:plane-roots`).** `plane_norm_coords`, `sL3_isometry`, `PsiM_isometry`,
`mukai_square`, `PsiM_cube`, `sL3_sq`; `plane_root_orbit` (every `(−2)`-class lies in
`⟨Ψ, s_{λ₃}⟩ · λ₃`, by reduction of `b² + np = −1` in the coordinates `n = a − b + c`, `p = a − c`);
`plane_period_norm`, `plane_period_norm_pos`, `plane_mobius_norm`, `plane_mobius_disc`;
`PlaneSchwarz.no_root_orthogonal`.

**Corollaries.** `entry_everywhere_univ` (`Ppos = univ`); `cor_rays`; `cor_complex_rigid`,
`cor_complex_line`, `cor_complex_points`, `cor_complex_plane`; `cor_tau0`, `cor_tau0_window`.

## What stays a hypothesis

* The categorical braid lemma (decompositions of a triangulated category, mutation functors up
  to isomorphism) and the identification of the braid of a path of configurations with an element
  of the braid group: only the class-level action is formalized.
* The sector spaces, Stokes containment, slope rule and constancy (facts (i)–(iii)) and
  `gc:lem:mutation`: the field `WallTransport.locally`.
* Fact (iv) (uniform limits, from the parametric Hukuhara–Turrittin theorem): `UniformLimits`;
  the limit on the two sides of a tie: `Rays.ZeroTransport`; the value of the limit:
  `PeriodLimit`.
* `thm:blowup-entry` itself: `EntryOpenScope.EntryInputs`.
* The equivariance `Π ∘ Ψ_* = ζ₃ Π` on a real interval, `ϑ_ρ Π = −Π/3` for the line, and for the
  points the joint nondegeneracy of the two leading coefficients (cyclicity of `1`, exactly two
  formal solutions on the block).
* `P̃` is modelled by a preconnected open subset of `ℂ` (or of a normed space for
  `tr:prop:rigid`(1)); `P̃ × ℝ` by a topological space with a projection to it. Single-valuedness on
  `P̃ × ℝ` uses that it is simply connected; loops in `P` itself are not treated.
* For the plane: the Schwarz map with values in `D⁺ ∖ Γ · t₁` and the Möbius action of `Γ` on
  `D⁺` (`PlaneSchwarz`).
* Part (5) of `tr:thm:transport` (turns) is not formalized here.
-/

@[expose] public section

/-- Closes goals about the positions `i`, `i + 1` of a collection by `omega` on the values. -/
macro "fin_omega" : tactic =>
  `(tactic| (simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
    ne_eq] at *; omega))

namespace K3Atoms.Transport

open K3Atoms.Rays Matrix

section Braid

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {χ : M →ₗ[R] M →ₗ[R] R}

/-- **Braid relation on classes (`tr:lem:braid`, rank one).** For `χ(a, a) = 1` and `χ(b, a) = 0`,
`L_{L_a b}(L_a c) = L_a(L_b c)`: the first components of `σ₁σ₂σ₁` and `σ₂σ₁σ₂` applied to `⟨a, b,
c⟩` agree. -/
theorem lmut_braid {a b : M} (ha : χ a a = 1) (hba : χ b a = 0) (c : M) :
    lmut χ (lmut χ a b) (lmut χ a c) = lmut χ a (lmut χ b c) := by
  simp only [lmut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    ha, hba]
  module

section Span

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `L_𝒜 x − x` lies in the span of the classes of `𝒜`. -/
theorem mutSpan_sub_mem (a : ι → M) (x : M) :
    mutSpan χ a x - x ∈ Submodule.span R (Set.range a) := by
  rw [mutSpan, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- `χ(s, z) = 0` for `s` in the span of the `a_i` if `χ(a_i, z) = 0` for all `i`. -/
theorem chi_span_eq_zero {a : ι → M} {z : M} (h : ∀ i, χ (a i) z = 0) {s : M}
    (hs : s ∈ Submodule.span R (Set.range a)) : χ s z = 0 := by
  have : Submodule.span R (Set.range a) ≤ LinearMap.ker (χ.flip z) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using h i
  simpa using this hs

omit [Fintype ι] [DecidableEq ι] in
/-- `χ(z, s) = 0` for `s` in the span of the `a_i` if `χ(z, a_i) = 0` for all `i`. -/
theorem chi_eq_zero_span {a : ι → M} {z : M} (h : ∀ i, χ z (a i) = 0) {s : M}
    (hs : s ∈ Submodule.span R (Set.range a)) : χ z s = 0 := by
  have : Submodule.span R (Set.range a) ≤ LinearMap.ker (χ z) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using h i
  simpa using this hs

/-- An invertible Gram matrix has trivial kernel. -/
theorem eq_zero_of_gram_mulVec {G : Matrix ι ι R} (hG : IsUnit G.det) {v : ι → R}
    (h : G *ᵥ v = 0) : v = 0 := by
  have : (G⁻¹ * G) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rwa [Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec] at this

/-- **The mutation is an isometry (`tr:thm:transport`(2)).** `χ(L_𝒜 x, L_𝒜 x') = χ(x, x')` if
`χ(x, a_i) = 0` for all `i`, that is, for `x` a class of a component to the right of `𝒜`. -/
theorem chi_lmutSpan_lmutSpan {a : ι → M} (hG : IsUnit (Rays.gram χ a).det) {x : M}
    (hx : ∀ i, χ x (a i) = 0) (x' : M) :
    χ (mutSpan χ a x) (mutSpan χ a x') = χ x x' := by
  rw [chi_mutSpan_of_right _ (chi_mutSpan hG x')]
  have h := mutSpan_sub_mem (χ := χ) a x'
  have := chi_eq_zero_span (χ := χ) hx h
  rw [map_sub, sub_eq_zero] at this
  exact this

omit [Fintype κ] [DecidableEq κ] in
/-- The Gram matrix of `L_𝒜 ℬ` is that of `ℬ` when `χ(ℬ, 𝒜) = 0`. -/
theorem gram_mutSpan {a : ι → M} (hG : IsUnit (Rays.gram χ a).det) {b : κ → M}
    (hba : ∀ j i, χ (b j) (a i) = 0) :
    Rays.gram χ (fun j ↦ mutSpan χ a (b j)) = Rays.gram χ b := by
  ext j k
  simp only [Rays.gram, Matrix.of_apply]
  exact chi_lmutSpan_lmutSpan hG (hba j) _

/-- **Uniqueness for two components.** A class in `span 𝒜 + span ℬ` that is right orthogonal to
`𝒜` and to `ℬ` is zero, when `χ(ℬ, 𝒜) = 0` and both Gram matrices are invertible. -/
theorem eq_zero_of_sup {a : ι → M} {b : κ → M} (hGa : IsUnit (Rays.gram χ a).det)
    (hGb : IsUnit (Rays.gram χ b).det) (hba : ∀ j i, χ (b j) (a i) = 0) {w : M}
    (hw : w ∈ Submodule.span R (Set.range a) ⊔ Submodule.span R (Set.range b))
    (ha : ∀ i, χ (a i) w = 0) (hb : ∀ j, χ (b j) w = 0) : w = 0 := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hs
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ht
  have hβ : β = 0 := by
    refine eq_zero_of_gram_mulVec hGb ?_
    funext j
    have h1 := hb j
    have h2 := chi_add_comb (χ := χ) b 0 β j
    have h3 : χ (b j) (∑ i, α i • a i) = 0 := by
      simp [map_sum, map_smul, hba]
    simp only [map_zero, zero_add] at h2
    rw [map_add, h3, zero_add, h2] at h1
    simpa using h1
  subst hβ
  have hα : α = 0 := by
    refine eq_zero_of_gram_mulVec hGa ?_
    funext i
    have h1 := ha i
    have h2 := chi_add_comb (χ := χ) a 0 α i
    simp only [map_zero, zero_add] at h2
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h1
    rw [h2] at h1
    simpa using h1
  subst hα
  simp

/-- **Braid relation on classes (`tr:lem:braid`, components of any rank).** For components `𝒜`, `ℬ`
with invertible Gram matrices and `χ(ℬ, 𝒜) = 0`, `L_{L_𝒜 ℬ} ∘ L_𝒜 = L_𝒜 ∘ L_ℬ` on classes: the
class-level shadow of `L_𝒜 ∘ L_ℬ ≅ L_{⟨𝒜, ℬ⟩} ≅ L_{L_𝒜 ℬ} ∘ L_𝒜`. It applies to the copy of `𝒜_V`
(rank two) as well as to exceptional objects. -/
theorem mutSpan_braid {a : ι → M} {b : κ → M} (hGa : IsUnit (Rays.gram χ a).det)
    (hGb : IsUnit (Rays.gram χ b).det) (hba : ∀ j i, χ (b j) (a i) = 0) (c : M) :
    mutSpan χ (fun j ↦ mutSpan χ a (b j)) (mutSpan χ a c) = mutSpan χ a (mutSpan χ b c) := by
  set b' : κ → M := fun j ↦ mutSpan χ a (b j)
  have hGb' : IsUnit (Rays.gram χ b').det := by rw [gram_mutSpan hGa hba]; exact hGb
  set A := Submodule.span R (Set.range a)
  set B := Submodule.span R (Set.range b)
  have hb'_mem : ∀ j, b' j ∈ A ⊔ B := fun j ↦ by
    have : b' j = (b' j - b j) + b j := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mutSpan_sub_mem a _))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  have hB' : Submodule.span R (Set.range b') ≤ A ⊔ B := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hb'_mem j
  set z₁ := mutSpan χ b' (mutSpan χ a c)
  set z₂ := mutSpan χ a (mutSpan χ b c)
  have m₁ : z₁ - c ∈ A ⊔ B := by
    have : z₁ - c = (z₁ - mutSpan χ a c) + (mutSpan χ a c - c) := by abel
    rw [this]
    exact Submodule.add_mem _ (hB' (mutSpan_sub_mem b' _))
      (Submodule.mem_sup_left (mutSpan_sub_mem a c))
  have m₂ : z₂ - c ∈ A ⊔ B := by
    have : z₂ - c = (z₂ - mutSpan χ b c) + (mutSpan χ b c - c) := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mutSpan_sub_mem a _))
      (Submodule.mem_sup_right (mutSpan_sub_mem b c))
  have ha₁ : ∀ i, χ (a i) z₁ = 0 := fun i ↦ by
    rw [chi_mutSpan_of_left _ (fun j ↦ chi_mutSpan hGa (b j) i), chi_mutSpan hGa]
  have hb₁ : ∀ j, χ (b j) z₁ = 0 := fun j ↦ by
    have h1 : χ (b' j) z₁ = 0 := chi_mutSpan hGb' _ j
    have h2 : χ (b' j - b j) z₁ = 0 := chi_span_eq_zero ha₁ (mutSpan_sub_mem a _)
    rw [map_sub, LinearMap.sub_apply, h1, zero_sub, neg_eq_zero] at h2
    exact h2
  have ha₂ : ∀ i, χ (a i) z₂ = 0 := fun i ↦ chi_mutSpan hGa _ i
  have hb₂ : ∀ j, χ (b j) z₂ = 0 := fun j ↦ by
    rw [chi_mutSpan_of_left _ (hba j), chi_mutSpan hGb]
  have : z₁ - z₂ = 0 := by
    refine eq_zero_of_sup hGa hGb hba ?_ (fun i ↦ ?_) (fun j ↦ ?_)
    · have : z₁ - z₂ = (z₁ - c) - (z₂ - c) := by abel
      rw [this]; exact Submodule.sub_mem _ m₁ m₂
    · rw [map_sub, ha₁, ha₂, sub_zero]
    · rw [map_sub, hb₁, hb₂, sub_zero]
  exact sub_eq_zero.mp this

end Span

section Collections

variable (χ) {n : ℕ}

/-- An exceptional collection of classes, ordered as a decomposition: `χ(d_i, d_i) = 1` and
`χ(d_j, d_i) = 0` for `i < j`. -/
def IsExc (d : Fin (n + 1) → M) : Prop :=
  (∀ i, χ (d i) (d i) = 1) ∧ ∀ i j, i < j → χ (d j) (d i) = 0

/-- `σ_i`: the segment `⟨d_i, d_{i+1}⟩` replaced by `⟨L_{d_i} d_{i+1}, d_i⟩` (the passage in which
the lower point has the smaller real part; `GeneralCentres.BlowupPointRays.mutAt` with `ε = 1`). -/
def sigma (i : Fin n) (d : Fin (n + 1) → M) : Fin (n + 1) → M :=
  Function.update (Function.update d i.castSucc (lmut χ (d i.castSucc) (d i.succ))) i.succ
    (d i.castSucc)

/-- `σ_i⁻¹`: the segment `⟨d_i, d_{i+1}⟩` replaced by `⟨d_{i+1}, R_{d_{i+1}} d_i⟩`. -/
def sigmaInv (i : Fin n) (d : Fin (n + 1) → M) : Fin (n + 1) → M :=
  Function.update (Function.update d i.castSucc (d i.succ)) i.succ
    (rmut χ (d i.succ) (d i.castSucc))

variable {χ}

/-- `χ(R_e x, R_e x) = χ(x, x)` if `χ(e, e) = 1` and `χ(e, x) = 0`. -/
theorem chi_rmut_self {e x : M} (he : χ e e = 1) (hx : χ e x = 0) :
    χ (rmut χ e x) (rmut χ e x) = χ x x := by
  simp only [rmut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    he, hx]
  ring

/-- `χ(f, R_e x) = 0` if `χ(f, e) = χ(f, x) = 0`. -/
theorem chi_rmut_right {e x f : M} (h1 : χ f e = 0) (h2 : χ f x = 0) :
    χ f (rmut χ e x) = 0 := by
  simp [rmut, h1, h2]

/-- `χ(R_e x, g) = 0` if `χ(e, g) = χ(x, g) = 0`. -/
theorem chi_rmut_left {e x g : M} (h1 : χ e g = 0) (h2 : χ x g = 0) :
    χ (rmut χ e x) g = 0 := by
  simp [rmut, h1, h2]

/-- `σ_i` maps exceptional collections to exceptional collections. -/
theorem isExc_sigma {i : Fin n} {d : Fin (n + 1) → M} (hd : IsExc χ d) :
    IsExc χ (sigma χ i d) := by
  obtain ⟨h1, h2⟩ := hd
  have hpq : i.castSucc < i.succ := by fin_omega
  constructor
  · intro k
    simp only [sigma, Function.update_apply]
    split_ifs
    · exact h1 _
    · rw [chi_lmut_self (h1 _) (h2 _ _ hpq)]; exact h1 _
    · exact h1 _
  · intro k l hkl
    simp only [sigma, Function.update_apply]
    split_ifs <;> subst_vars <;>
    first
      | (exfalso; fin_omega)
      | exact chi_lmut (h1 _) _
      | exact h2 _ _ (by fin_omega)
      | exact chi_lmut_right (h2 _ _ (by fin_omega)) (h2 _ _ (by fin_omega))
      | exact chi_lmut_left (h2 _ _ (by fin_omega)) (h2 _ _ (by fin_omega))

/-- `σ_i⁻¹` maps exceptional collections to exceptional collections. -/
theorem isExc_sigmaInv {i : Fin n} {d : Fin (n + 1) → M} (hd : IsExc χ d) :
    IsExc χ (sigmaInv χ i d) := by
  obtain ⟨h1, h2⟩ := hd
  have hpq : i.castSucc < i.succ := by fin_omega
  constructor
  · intro k
    simp only [sigmaInv, Function.update_apply]
    split_ifs
    · rw [chi_rmut_self (h1 _) (h2 _ _ hpq)]; exact h1 _
    · exact h1 _
    · exact h1 _
  · intro k l hkl
    simp only [sigmaInv, Function.update_apply]
    split_ifs <;> subst_vars <;>
    first
      | (exfalso; fin_omega)
      | exact chi_rmut (h1 _) _
      | exact h2 _ _ (by fin_omega)
      | exact chi_rmut_right (h2 _ _ (by fin_omega)) (h2 _ _ (by fin_omega))
      | exact chi_rmut_left (h2 _ _ (by fin_omega)) (h2 _ _ (by fin_omega))

/-- **`R ∘ L = id`:** `σ_i⁻¹ σ_i = id` on exceptional collections. -/
theorem sigmaInv_sigma {i : Fin n} {d : Fin (n + 1) → M} (hd : IsExc χ d) :
    sigmaInv χ i (sigma χ i d) = d := by
  have hpq : i.castSucc < i.succ := by fin_omega
  have hne : i.castSucc ≠ i.succ := hpq.ne
  funext k
  by_cases hq : k = i.succ
  · subst hq
    simp only [sigmaInv, sigma, Function.update_apply, hne, ↓reduceIte]
    exact rmut_lmut (hd.1 _) (hd.2 _ _ hpq)
  by_cases hp : k = i.castSucc
  · subst hp
    simp [sigmaInv, sigma, hne]
  · simp [sigmaInv, sigma, Function.update_apply, hp, hq]

/-- `σ_i σ_i⁻¹ = id` on exceptional collections. -/
theorem sigma_sigmaInv {i : Fin n} {d : Fin (n + 1) → M} (hd : IsExc χ d) :
    sigma χ i (sigmaInv χ i d) = d := by
  have hpq : i.castSucc < i.succ := by fin_omega
  have hne : i.castSucc ≠ i.succ := hpq.ne
  funext k
  by_cases hq : k = i.succ
  · subst hq
    simp [sigmaInv, sigma, hne]
  by_cases hp : k = i.castSucc
  · subst hp
    simp only [sigmaInv, sigma, Function.update_apply, hne, ↓reduceIte]
    exact lmut_rmut (hd.1 _) (hd.2 _ _ hpq)
  · simp [sigmaInv, sigma, Function.update_apply, hp, hq]

/-- **Far commutation:** `σ_i σ_j = σ_j σ_i` for `|i − j| ≥ 2`. -/
theorem sigma_comm {i j : Fin n} (hij : i.val + 2 ≤ j.val) (d : Fin (n + 1) → M) :
    sigma χ i (sigma χ j d) = sigma χ j (sigma χ i d) := by
  have h1 : j.castSucc ≠ i.castSucc := by fin_omega
  have h2 : j.castSucc ≠ i.succ := by fin_omega
  have h3 : j.succ ≠ i.castSucc := by fin_omega
  have h4 : j.succ ≠ i.succ := by fin_omega
  funext k
  simp only [sigma, Function.update_apply, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm,
    ↓reduceIte]
  split_ifs <;> first | rfl | (subst_vars; exfalso; fin_omega)

/-- **Braid relation:** `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` on exceptional collections. -/
theorem sigma_braid {i j : Fin n} (hij : i.val + 1 = j.val) {d : Fin (n + 1) → M}
    (hd : IsExc χ d) :
    sigma χ i (sigma χ j (sigma χ i d)) = sigma χ j (sigma χ i (sigma χ j d)) := by
  have hq : j.castSucc = i.succ := by fin_omega
  have h1 : i.castSucc ≠ i.succ := by fin_omega
  have h2 : j.succ ≠ i.succ := by fin_omega
  have h3 : j.succ ≠ i.castSucc := by fin_omega
  have hA : χ (d i.castSucc) (d i.castSucc) = 1 := hd.1 _
  have hBA : χ (d i.succ) (d i.castSucc) = 0 := hd.2 _ _ (by fin_omega)
  funext k
  by_cases kq : k = i.succ
  · subst kq; simp [sigma, Function.update_apply, hq, h1, h2, h2.symm, h3, h3.symm]
  by_cases kp : k = i.castSucc
  · subst kp
    simp only [sigma, Function.update_apply, hq, h1, h2, h2.symm, h3, h3.symm,
      ↓reduceIte]
    exact lmut_braid hA hBA _
  by_cases kr : k = j.succ
  · subst kr; simp [sigma, Function.update_apply, hq, h1, h2, h2.symm, h3, h3.symm]
  · simp [sigma, Function.update_apply, hq, kq, kp, kr]

/-- Exceptional collections of `n + 1` classes. -/
def ExcColl (n : ℕ) := {d : Fin (n + 1) → M // IsExc χ d}

variable (χ) in
/-- `σ_i` as a permutation of the exceptional collections. -/
def sigmaPerm (i : Fin n) : Equiv.Perm (ExcColl (χ := χ) n) where
  toFun d := ⟨sigma χ i d.1, isExc_sigma d.2⟩
  invFun d := ⟨sigmaInv χ i d.1, isExc_sigmaInv d.2⟩
  left_inv d := Subtype.ext (sigmaInv_sigma d.2)
  right_inv d := Subtype.ext (sigma_sigmaInv d.2)

@[simp]
theorem sigmaPerm_apply (i : Fin n) (d : ExcColl (χ := χ) n) :
    (sigmaPerm χ i d).1 = sigma χ i d.1 := rfl

/-- The relations of the Artin presentation of the braid group on `n + 1` strands. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {r | ∃ i j : Fin n,
    (i.val + 1 = j.val ∧ r = .of i * .of j * .of i * (.of j * .of i * .of j)⁻¹) ∨
      (i.val + 2 ≤ j.val ∧ r = .of i * .of j * (.of j * .of i)⁻¹)}

/-- The braid group on `n + 1` strands, generators `σ_0, …, σ_{n−1}`. -/
abbrev Braid (n : ℕ) := PresentedGroup (braidRels n)

/-- The `σ_i` satisfy the braid relations. -/
theorem sigmaPerm_rels : ∀ r ∈ braidRels n, FreeGroup.lift (sigmaPerm χ) r = 1 := by
  rintro r ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext d : 1
    apply Subtype.ext
    simp only [Equiv.Perm.mul_apply, sigmaPerm_apply]
    exact sigma_braid hij d.2
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext d : 1
    apply Subtype.ext
    simp only [Equiv.Perm.mul_apply, sigmaPerm_apply]
    exact sigma_comm hij d.1

variable (χ) in
/-- **The braid group acts on exceptional collections of classes (`tr:lem:braid`).** -/
def braidAction (n : ℕ) : Braid n →* Equiv.Perm (ExcColl (χ := χ) n) :=
  PresentedGroup.toGroup sigmaPerm_rels

/-- The generator `σ_i` acts by `sigma`. -/
theorem braidAction_of (i : Fin n) (d : ExcColl (χ := χ) n) :
    (braidAction χ n (PresentedGroup.of i) d).1 = sigma χ i d.1 := by
  simp [braidAction]

/-- **Single-valuedness (`tr:thm:transport`(1)).** Two words in the exchanges that define the same
braid act identically: the classes of the decomposition reached along a path depend only on the
braid of the path. On `P̃ × ℝ` that braid depends only on the end points, since the space is simply
connected; this topological step stays outside the formalization. -/
theorem act_eq_of_braid_eq {w w' : FreeGroup (Fin n)}
    (h : PresentedGroup.mk (braidRels n) w = PresentedGroup.mk (braidRels n) w') :
    FreeGroup.lift (sigmaPerm χ) w = FreeGroup.lift (sigmaPerm χ) w' := by
  have e : ∀ v, FreeGroup.lift (sigmaPerm χ) v =
      braidAction χ n (PresentedGroup.mk (braidRels n) v) := fun _ ↦ rfl
  rw [e, e, h]

end Collections

end Braid

/-! ### Transport through walls -/

section Walls

open Topology Filter Set

/-- **The local input of `tr:thm:transport`(1)** (`gc:lem:mutation` with fact (iii)). `G` is the
good locus, `Holds d x` says that `(Γ)` holds at `x` for the decomposition `d`, and `Mut` is one
mutation. Every point of `X` (also on a wall) has a neighbourhood `N` such that `(Γ)` at one point
of `N ∩ G` gives `(Γ)` at every other point of `N ∩ G` for an iterated mutation. -/
structure WallTransport {X Λ : Type*} [TopologicalSpace X] (G : Set X) (Holds : Λ → X → Prop)
    (Mut : Λ → Λ → Prop) : Prop where
  dense : Dense G
  locally : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ y ∈ N ∩ G, ∀ y' ∈ N ∩ G, ∀ d, Holds d y →
    ∃ d', Relation.ReflTransGen Mut d d' ∧ Holds d' y'

variable {X Λ : Type*} [TopologicalSpace X] {G : Set X} {Holds : Λ → X → Prop}
  {Mut : Λ → Λ → Prop}

/-- **Transport through walls (`tr:thm:transport`(1), existence).** If `(Γ)` holds at `x ∈ G` for
`d` and `y ∈ G` is joined to `x` by a path in `X`, then `(Γ)` holds at `y` for an iterated mutation
of `d`. Proof by connectedness of `[0, 1]` and density of `G`. `EntryOpenScope.transport_joinedIn`
is the case without walls. -/
theorem WallTransport.transport (H : WallTransport G Holds Mut) {x y : X} (hx : x ∈ G)
    (hy : y ∈ G) (γ : Path x y) {d : Λ} (hd : Holds d x) :
    ∃ d', Relation.ReflTransGen Mut d d' ∧ Holds d' y := by
  classical
  -- `S`: the parameters `t` near whose image every point of `G` is reached from `d`.
  let Reach : X → Prop := fun z ↦ ∃ d', Relation.ReflTransGen Mut d d' ∧ Holds d' z
  let S : Set unitInterval := {t | ∃ W ∈ 𝓝 (γ t), ∀ z ∈ W ∩ G, Reach z}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨W, hW, hWz⟩
    have : ∀ᶠ t' in 𝓝 t, γ t' ∈ interior W :=
      (γ.continuous.tendsto t).eventually (interior_mem_nhds.mpr hW)
    filter_upwards [this] with t' ht'
    exact ⟨W, mem_of_superset (isOpen_interior.mem_nhds ht') interior_subset, hWz⟩
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht ↦ ?_
    obtain ⟨N, hN, hNloc⟩ := H.locally (γ t)
    have hV : γ ⁻¹' interior N ∈ 𝓝 t :=
      γ.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hN)
    obtain ⟨t', ht'V, W, hW, hWz⟩ := mem_closure_iff_nhds.mp ht _ hV
    have hint : W ∩ interior N ∈ 𝓝 (γ t') := inter_mem hW (isOpen_interior.mem_nhds ht'V)
    obtain ⟨z₀, hz₀, hz₀G⟩ := H.dense.inter_open_nonempty (interior (W ∩ interior N))
      isOpen_interior ⟨γ t', mem_interior_iff_mem_nhds.mpr hint⟩
    have hz₀' := interior_subset hz₀
    obtain ⟨d₀, h₁, h₂⟩ := hWz z₀ ⟨hz₀'.1, hz₀G⟩
    refine ⟨N, hN, fun z hz ↦ ?_⟩
    obtain ⟨d'', h₃, h₄⟩ := hNloc z₀ ⟨interior_subset hz₀'.2, hz₀G⟩ z hz d₀ h₂
    exact ⟨d'', h₁.trans h₃, h₄⟩
  have h0 : (0 : unitInterval) ∈ S := by
    obtain ⟨N, hN, hNloc⟩ := H.locally x
    refine ⟨N, by simpa using hN, fun z hz ↦ ?_⟩
    exact hNloc x ⟨mem_of_mem_nhds hN, hx⟩ z hz d hd
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  obtain ⟨W, hW, hWz⟩ : (1 : unitInterval) ∈ S := hS ▸ mem_univ _
  rw [γ.target] at hW
  exact hWz y ⟨mem_of_mem_nhds hW, hy⟩

/-- The reflexive transitive closure of equality is equality. -/
theorem eq_of_reflTransGen_eq {α : Type*} {a b : α} (h : Relation.ReflTransGen Eq a b) :
    a = b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc

/-- **Independence of the direction (`tr:thm:transport`(3)).** A function on `G` that is constant on
`N ∩ G` for a neighbourhood `N` of every point of `X` (inside a chamber by
`rays:lem:zero-transport`(1), across a tie by `rays:lem:zero-transport`(2)) is constant along paths.
-/
theorem const_of_locally {V : Type*} {f : X → V} (hG : Dense G)
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, ∀ y ∈ N ∩ G, ∀ y' ∈ N ∩ G, f y = f y') {x y : X} (hx : x ∈ G)
    (hy : y ∈ G) (γ : Path x y) : f x = f y := by
  have H : WallTransport G (fun (w : V) z ↦ f z = w) Eq :=
    ⟨hG, fun x ↦ by
      obtain ⟨N, hN, h⟩ := hloc x
      exact ⟨N, hN, fun y hy y' hy' w hw ↦ ⟨w, .refl, (h y' hy' y hy).trans hw⟩⟩⟩
  obtain ⟨d', h₁, h₂⟩ := H.transport hx hy γ (d := f x) rfl
  exact (eq_of_reflTransGen_eq h₁).trans h₂.symm

/-- `const_of_locally` on the line of directions at one parameter. -/
theorem const_of_locally_real {V : Type*} {G : Set ℝ} {f : ℝ → V} (hG : Dense G)
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, ∀ y ∈ N ∩ G, ∀ y' ∈ N ∩ G, f y = f y') {x y : ℝ} (hx : x ∈ G)
    (hy : y ∈ G) : f x = f y :=
  const_of_locally hG hloc hx hy (PathConnectedSpace.somePath x y)

/-- The limit after a tie is the limit before it (`rays:lem:zero-transport`(2)). -/
theorem _root_.K3Atoms.Rays.ZeroTransport.limit_eq (Z : ZeroTransport) {L : ℂ}
    (h : Tendsto Z.fPlus atTop (𝓝 L)) : L = Z.ϖ :=
  tendsto_nhds_unique h Z.tendsto_plus

/-- **Entry along transported decompositions (`tr:thm:transport`(4)).** From the local transport,
the entry theorem (`EntryInputs`), `(Γ) ⇒ (E1), (E2)` on `G`, and `(E3)` on a set `Ppos`, the
conclusions hold at every point of `G ∩ Ppos` joined to the base point, for the transported
decomposition. -/
theorem entry_everywhere (H : WallTransport G Holds Mut) {E1 E2 E3 Concl : Λ → X → Prop}
    (HE : EntryOpenScope.EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3 p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {Ppos : Set X}
    (hE3 : ∀ d x, x ∈ G → x ∈ Ppos → Holds d x → E3 d x) {x₀ x : X} (hx₀ : x₀ ∈ G)
    (hx : x ∈ G) (hPx : x ∈ Ppos) (γ : Path x₀ x) {d₀ : Λ} (h₀ : Holds d₀ x₀) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  obtain ⟨d, hd, hH⟩ := H.transport hx₀ hx γ h₀
  obtain ⟨h1, h2⟩ := hΓ d x hx hH
  exact ⟨d, hd, hH, h1, h2, HE.entry (d, x) h1 h2 (hE3 d x hx hPx hH)⟩

/-- **`tr:thm:transport`(4) with `Ppos = univ`**, the case of all five blow-ups of the paper:
(E3) holds wherever `(Γ)` holds. -/
theorem entry_everywhere_univ (H : WallTransport G Holds Mut) {E1 E2 E3 Concl : Λ → X → Prop}
    (HE : EntryOpenScope.EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3 p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x)
    (hE3 : ∀ d x, x ∈ G → Holds d x → E3 d x) {x₀ x : X} (hx₀ : x₀ ∈ G) (hx : x ∈ G)
    (γ : Path x₀ x) {d₀ : Λ} (h₀ : Holds d₀ x₀) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x :=
  entry_everywhere H HE hΓ (Ppos := Set.univ) (fun d x hx _ hd ↦ hE3 d x hx hd) hx₀ hx
    (Set.mem_univ x) γ h₀

/-- Hypothesis (E3) at `(d, x)`: the normalised charge on the copy has a limit in `Adm`. -/
def E3Lim {N : Type*} [TopologicalSpace N] (charge : Λ → X → ℝ → N) (Adm : Set N) (d : Λ)
    (x : X) : Prop :=
  ∃ ϖ ∈ Adm, Tendsto (charge d x) atTop (𝓝 ϖ)

/-- **The period (`tr:thm:transport`(3)).** Wherever `(Γ)` holds, the normalised charge on the copy
tends to `per (proj x)`, a function of the parameter alone. -/
structure PeriodLimit {P N : Type*} [TopologicalSpace N] (G : Set X) (Holds : Λ → X → Prop)
    (proj : X → P) (charge : Λ → X → ℝ → N) (per : P → N) : Prop where
  tendsto : ∀ d x, x ∈ G → Holds d x → Tendsto (charge d x) atTop (𝓝 (per (proj x)))

variable {P N : Type*} [TopologicalSpace N] {proj : X → P} {charge : Λ → X → ℝ → N} {per : P → N}

omit [TopologicalSpace X] in
/-- **`(E3) ⇔ Π(𝐭) ∈ 𝒫` (`tr:thm:transport`(4)).** -/
theorem PeriodLimit.e3_iff [T2Space N] (HP : PeriodLimit G Holds proj charge per) (Adm : Set N)
    {d : Λ} {x : X} (hx : x ∈ G) (hd : Holds d x) :
    E3Lim charge Adm d x ↔ per (proj x) ∈ Adm := by
  constructor
  · rintro ⟨ϖ, hϖ, h⟩
    rwa [tendsto_nhds_unique (HP.tendsto d x hx hd) h]
  · exact fun h ↦ ⟨_, h, HP.tendsto d x hx hd⟩

/-- **`tr:thm:transport`(4) in the period form.** The conclusions of the entry theorem hold at every
point of `G` joined to the base point whose period lies in `Adm`. -/
theorem entry_of_period [T2Space N] (H : WallTransport G Holds Mut)
    (HP : PeriodLimit G Holds proj charge per) {Adm : Set N} {E1 E2 Concl : Λ → X → Prop}
    (HE : EntryOpenScope.EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge Adm p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ x : X} (hx₀ : x₀ ∈ G) (hx : x ∈ G)
    (hPx : per (proj x) ∈ Adm) (γ : Path x₀ x) {d₀ : Λ} (h₀ : Holds d₀ x₀) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x :=
  entry_everywhere H HE hΓ (Ppos := proj ⁻¹' (per ⁻¹' Adm))
    (fun _ _ hx hP hd ↦ (HP.e3_iff Adm hx hd).mpr hP) hx₀ hx hPx γ h₀

/-- `P̃⁺ = Π⁻¹(𝒫)` meets `G` in an open set (`tr:thm:transport`(4)). -/
theorem isOpen_period_locus [TopologicalSpace P] (hG : IsOpen G) (hproj : Continuous proj)
    (hper : Continuous per) {Adm : Set N} (hAdm : IsOpen Adm) :
    IsOpen (G ∩ proj ⁻¹' (per ⁻¹' Adm)) :=
  hG.inter ((hAdm.preimage hper).preimage hproj)

end Walls

/-! ### Periods -/

section Periods

open Complex Topology Filter Set Metric
open K3Atoms.EntryOpenScope (det2 det2_mul_left)

/-- **Fact (iv), in one variable.** Near every parameter the normalised charge on a fixed class,
along a fixed admissible ray, is holomorphic for each `t` and converges locally uniformly to the
period. -/
structure UniformLimits (U : Set ℂ) (per : ℂ → ℂ) : Prop where
  locally : ∀ τ ∈ U, ∃ V, IsOpen V ∧ τ ∈ V ∧ ∃ F : ℝ → ℂ → ℂ,
    (∀ t, DifferentiableOn ℂ (F t) V) ∧ TendstoLocallyUniformlyOn F per atTop V

/-- **The period is holomorphic (`tr:thm:transport`(3)).** A locally uniform limit of holomorphic
functions is holomorphic. -/
theorem UniformLimits.differentiableOn {U : Set ℂ} {per : ℂ → ℂ} (H : UniformLimits U per) :
    DifferentiableOn ℂ per U :=
  differentiableOn_of_locally_differentiableOn fun τ hτ ↦ by
    obtain ⟨V, hV, hτV, F, hF, hlim⟩ := H.locally τ hτ
    exact ⟨V, hV, hτV,
      (hlim.differentiableOn (Eventually.of_forall hF) hV).mono inter_subset_right⟩

/-- **Part (3), as data.** The two values `a = Π(λ₁)`, `b = Π(λ₂)` of the period on a basis of `N`,
analytic on a preconnected open `U ⊂ ℂ`, which stands for `P̃` (for one-dimensional `P` the
universal cover is biholomorphic to the disc or the plane). Fact (iv) is used only on the lattice
classes `Γ̂ Ch ι_x N` of the zero sector. -/
structure PeriodData (U : Set ℂ) (a b : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  isPreconnected : IsPreconnected U
  analytic_a : AnalyticOnNhd ℂ a U
  analytic_b : AnalyticOnNhd ℂ b U

/-- Fact (iv) gives `PeriodData`. -/
theorem PeriodData.of_uniformLimits {U : Set ℂ} {a b : ℂ → ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (ha : UniformLimits U a) (hb : UniformLimits U b) :
    PeriodData U a b :=
  ⟨hU, hU', ha.differentiableOn.analyticOnNhd hU, hb.differentiableOn.analyticOnNhd hU⟩

/-- **`tr:prop:rigid`(1), dimension one:** a relation on a set with a limit point holds on `U`. -/
theorem relation_of_frequently {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsPreconnected U) {z₀ : ℂ} (h₀ : z₀ ∈ U) (h : ∃ᶠ z in 𝓝[≠] z₀, f z = 0) :
    EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU h₀ h

/-- **`tr:prop:rigid`(1), any dimension:** a relation on a nonempty open set holds on `U`. -/
theorem relation_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) {z₀ : E}
    (h₀ : z₀ ∈ U) (h : f =ᶠ[𝓝 z₀] 0) : EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h₀ h

/-- **`tr:prop:rigid`(1), linear relations** `Σ cᵢ Π(vᵢ) = 0` with constant coefficients. -/
theorem linear_relation {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {U : Set E} {p : ι → E → ℂ} (hp : ∀ i, AnalyticOnNhd ℂ (p i) U) (hU : IsPreconnected U)
    (c : ι → ℂ) {z₀ : E} (h₀ : z₀ ∈ U) (h : ∀ᶠ z in 𝓝 z₀, ∑ i, c i * p i z = 0) :
    ∀ z ∈ U, ∑ i, c i * p i z = 0 := by
  have hf : AnalyticOnNhd ℂ (fun z ↦ ∑ i, c i * p i z) U := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hp i z hz)
  exact fun z hz ↦ relation_of_eventually hf hU h₀ h hz

/-- **`tr:prop:rigid`(1), linear differential relations** with analytic coefficients. -/
theorem diff_relation {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    {m : ℕ} {c : Fin (m + 1) → ℂ → ℂ} (hc : ∀ k, AnalyticOnNhd ℂ (c k) U) {z₀ : ℂ} (h₀ : z₀ ∈ U)
    (h : ∃ᶠ z in 𝓝[≠] z₀, ∑ k, c k z * deriv^[k] f z = 0) :
    ∀ z ∈ U, ∑ k, c k z * deriv^[k] f z = 0 := by
  have hF : AnalyticOnNhd ℂ (fun z ↦ ∑ k, c k z * deriv^[k] f z) U := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun k _ ↦ (hc k z hz).mul (hf.iterated_deriv k z hz)
  exact fun z hz ↦ relation_of_frequently hF hU h₀ h hz

/-- `Π ∘ g = κ Π` in the basis `λ₁, λ₂`, with `g` a real `2 × 2` matrix acting on columns. -/
def EigenRel (g : Matrix (Fin 2) (Fin 2) ℝ) (κ a b : ℂ) : Prop :=
  (g 0 0 : ℂ) * a + (g 1 0 : ℂ) * b = κ * a ∧ (g 0 1 : ℂ) * a + (g 1 1 : ℂ) * b = κ * b

/-- The `ℝ`-linear map `N ⊗ ℝ → ℂ` with values `a, b` on the basis. -/
def perR (a b : ℂ) (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) * a + (v 1 : ℂ) * b

/-- `EigenRel` is `Π(g v) = κ Π(v)` for every real `v`. -/
theorem eigenRel_iff (g : Matrix (Fin 2) (Fin 2) ℝ) (κ a b : ℂ) :
    EigenRel g κ a b ↔ ∀ v : Fin 2 → ℝ, perR a b (g *ᵥ v) = κ * perR a b v := by
  constructor
  · rintro ⟨h1, h2⟩ v
    simp only [perR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    linear_combination (v 0 : ℂ) * h1 + (v 1 : ℂ) * h2
  · intro h
    have h1 := h ![1, 0]
    have h2 := h ![0, 1]
    simp only [perR, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    simp at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- The ratio `μ = Π(λ₂)/Π(λ₁)` forced by `Π ∘ g = κ Π`: `(κ − g₀₀)/g₁₀` (any value if `g₁₀ = 0`,
when `Π = 0`). -/
noncomputable def rigidRatio (g : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℂ) : ℂ :=
  if g 1 0 = 0 then I else (κ - g 0 0) / g 1 0

/-- `μ ∉ ℝ` when `κ ∉ ℝ`. -/
theorem rigidRatio_im_ne_zero (g : Matrix (Fin 2) (Fin 2) ℝ) {κ : ℂ} (hκ : κ.im ≠ 0) :
    (rigidRatio g κ).im ≠ 0 := by
  unfold rigidRatio
  split_ifs with h
  · simp
  · rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_ne_zero hκ h

/-- **`tr:prop:rigid`(2), the fixed kernel.** `Π ∘ g = κ Π` with `κ ∉ ℝ` forces `Π(λ₂) = μ Π(λ₁)`
for a `μ` that depends only on `g` and `κ`: `Π(𝐭)` is a multiple of a fixed form. -/
theorem eigenRel_eq {g : Matrix (Fin 2) (Fin 2) ℝ} {κ a b : ℂ} (hκ : κ.im ≠ 0)
    (h : EigenRel g κ a b) : b = rigidRatio g κ * a := by
  obtain ⟨h1, h2⟩ := h
  have hne : ∀ r : ℝ, (r : ℂ) - κ ≠ 0 := fun r e ↦ by
    have := congrArg Complex.im e
    simp at this
    exact hκ (by linarith)
  unfold rigidRatio
  split_ifs with h0
  · simp only [h0, Complex.ofReal_zero, zero_mul, add_zero] at h1
    have ha : a = 0 := by
      have : ((g 0 0 : ℂ) - κ) * a = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (hne _)
    subst ha
    have : ((g 1 1 : ℂ) - κ) * b = 0 := by linear_combination h2
    simp [(mul_eq_zero.mp this).resolve_left (hne _)]
  · have h0' : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast h0
    field_simp
    linear_combination h1

/-- **`tr:prop:rigid`(2), injectivity.** A nonzero `Π` with `Π ∘ g = κ Π`, `κ ∉ ℝ`, is injective on
`N ⊗ ℝ`: its kernel is not real. -/
theorem injective_of_eigenRel {g : Matrix (Fin 2) (Fin 2) ℝ} {κ a b : ℂ} (hκ : κ.im ≠ 0)
    (h : EigenRel g κ a b) (hab : a ≠ 0 ∨ b ≠ 0) {v : Fin 2 → ℝ} (hv : perR a b v = 0) :
    v = 0 := by
  have hb := eigenRel_eq hκ h
  have ha : a ≠ 0 := by
    rcases hab with ha | hb'
    · exact ha
    · intro ha; exact hb' (by rw [hb, ha, mul_zero])
  set μ := rigidRatio g κ
  have hμ : μ.im ≠ 0 := rigidRatio_im_ne_zero g hκ
  rw [perR, hb] at hv
  have hv' : ((v 0 : ℂ) + v 1 * μ) * a = 0 := by linear_combination hv
  have hc := (mul_eq_zero.mp hv').resolve_right ha
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp at him hre
  have h1 : v 1 = 0 := him.resolve_right hμ
  rw [h1] at hre
  simp at hre
  funext i; fin_cases i
  · simpa using hre
  · simpa using h1

/-- The orientation of `Π`: `det = |Π(λ₁)|² Im μ`. -/
theorem det2_eigenRel {g : Matrix (Fin 2) (Fin 2) ℝ} {κ a b : ℂ} (hκ : κ.im ≠ 0)
    (h : EigenRel g κ a b) : det2 a b = Complex.normSq a * (rigidRatio g κ).im := by
  rw [eigenRel_eq hκ h, det2_mul_left]

/-- The equivariance on a set with a limit point holds on `U` (`tr:prop:rigid`(1)). -/
theorem PeriodData.eigenRel_on {U : Set ℂ} {a b : ℂ → ℂ} (HP : PeriodData U a b)
    {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ} {z₀ : ℂ} (h₀ : z₀ ∈ U)
    (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z)) :
    ∀ z ∈ U, EigenRel g κ (a z) (b z) := by
  have an1 : AnalyticOnNhd ℂ (fun z ↦ (g 0 0 : ℂ) * a z + (g 1 0 : ℂ) * b z - κ * a z) U :=
    fun z hz ↦ ((analyticAt_const.mul (HP.analytic_a z hz)).add
      (analyticAt_const.mul (HP.analytic_b z hz))).sub (analyticAt_const.mul (HP.analytic_a z hz))
  have an2 : AnalyticOnNhd ℂ (fun z ↦ (g 0 1 : ℂ) * a z + (g 1 1 : ℂ) * b z - κ * b z) U :=
    fun z hz ↦ ((analyticAt_const.mul (HP.analytic_a z hz)).add
      (analyticAt_const.mul (HP.analytic_b z hz))).sub (analyticAt_const.mul (HP.analytic_b z hz))
  have e1 := relation_of_frequently an1 HP.isPreconnected h₀
    (hrel.mono fun z hz ↦ sub_eq_zero.mpr hz.1)
  have e2 := relation_of_frequently an2 HP.isPreconnected h₀
    (hrel.mono fun z hz ↦ sub_eq_zero.mpr hz.2)
  exact fun z hz ↦ ⟨sub_eq_zero.mp (e1 hz), sub_eq_zero.mp (e2 hz)⟩

/-- **`tr:prop:rigid`(2).** From `Π ∘ g = κ Π` near a point, `κ ∉ ℝ`: on all of `U`, `Π(λ₂) = μ
Π(λ₁)`, `Π ≠ 0 ⇔ Π(λ₁) ≠ 0`, and the orientation is the same wherever `Π ≠ 0`. -/
theorem PeriodData.rigid {U : Set ℂ} {a b : ℂ → ℂ} (HP : PeriodData U a b)
    {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ} (hκ : κ.im ≠ 0) {z₀ : ℂ} (h₀ : z₀ ∈ U)
    (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z)) :
    (∀ z ∈ U, b z = rigidRatio g κ * a z) ∧
      (∀ z ∈ U, (a z ≠ 0 ∨ b z ≠ 0) ↔ a z ≠ 0) ∧
      ∀ z ∈ U, ∀ z' ∈ U, a z ≠ 0 → a z' ≠ 0 →
        (0 < det2 (a z) (b z) ↔ 0 < det2 (a z') (b z')) := by
  have hE := HP.eigenRel_on h₀ hrel
  have hb : ∀ z ∈ U, b z = rigidRatio g κ * a z := fun z hz ↦ eigenRel_eq hκ (hE z hz)
  refine ⟨hb, fun z hz ↦ ⟨fun h ↦ ?_, Or.inl⟩, fun z hz z' hz' ha ha' ↦ ?_⟩
  · rcases h with h | h
    · exact h
    · intro ha; exact h (by rw [hb z hz, ha, mul_zero])
  · rw [det2_eigenRel hκ (hE z hz), det2_eigenRel hκ (hE z' hz')]
    have p1 := Complex.normSq_pos.mpr ha
    have p2 := Complex.normSq_pos.mpr ha'
    constructor <;> intro h
    · have : 0 < (rigidRatio g κ).im := pos_of_mul_pos_right h p1.le
      positivity
    · have : 0 < (rigidRatio g κ).im := pos_of_mul_pos_right h p2.le
      positivity

/-- `𝒫`: the `ℝ`-isomorphisms `N ⊗ ℝ → ℂ` with the orientation of `Z₀ = Z_{τ₀}`, by their values on
the basis. -/
def Oriented (Z₀ : ℂ × ℂ) : Set (ℂ × ℂ) := {p | 0 < det2 Z₀.1 Z₀.2 * det2 p.1 p.2}

/-- `𝒫` is open. -/
theorem isOpen_oriented (Z₀ : ℂ × ℂ) : IsOpen (Oriented Z₀) := by
  have hc : Continuous fun p : ℂ × ℂ ↦ det2 Z₀.1 Z₀.2 * det2 p.1 p.2 := by
    unfold det2
    fun_prop
  exact isOpen_lt continuous_const hc

/-- **`tr:prop:rigid`(2), last sentence.** If (E3) holds at one parameter, then `P̃⁺ = {Π ≠ 0}`. -/
theorem PeriodData.oriented_iff {U : Set ℂ} {a b : ℂ → ℂ} (HP : PeriodData U a b)
    {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ} (hκ : κ.im ≠ 0) {z₀ : ℂ} (h₀ : z₀ ∈ U)
    (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z)) {Z₀ : ℂ × ℂ} {z₁ : ℂ} (h₁ : z₁ ∈ U)
    (hE3 : (a z₁, b z₁) ∈ Oriented Z₀) :
    ∀ z ∈ U, (a z, b z) ∈ Oriented Z₀ ↔ a z ≠ 0 := by
  have hE := HP.eigenRel_on h₀ hrel
  have key : ∀ z ∈ U, det2 (a z) (b z) = Complex.normSq (a z) * (rigidRatio g κ).im :=
    fun z hz ↦ det2_eigenRel hκ (hE z hz)
  have hpos : 0 < det2 Z₀.1 Z₀.2 * (rigidRatio g κ).im := by
    have h := hE3
    simp only [Oriented, mem_ofPred_eq, key z₁ h₁] at h
    have : 0 < Complex.normSq (a z₁) := by
      rcases (Complex.normSq_nonneg (a z₁)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h
    have h' : 0 < Complex.normSq (a z₁) * (det2 Z₀.1 Z₀.2 * (rigidRatio g κ).im) := by
      linarith [h, show det2 Z₀.1 Z₀.2 * (Complex.normSq (a z₁) * (rigidRatio g κ).im) =
        Complex.normSq (a z₁) * (det2 Z₀.1 Z₀.2 * (rigidRatio g κ).im) by ring]
    exact pos_of_mul_pos_right h' this.le
  intro z hz
  simp only [Oriented, mem_ofPred_eq, key z hz]
  constructor
  · intro h ha
    rw [ha] at h; simp at h
  · intro ha
    have := Complex.normSq_pos.mpr ha
    have e : det2 Z₀.1 Z₀.2 * (Complex.normSq (a z) * (rigidRatio g κ).im) =
        Complex.normSq (a z) * (det2 Z₀.1 Z₀.2 * (rigidRatio g κ).im) := by ring
    rw [e]; exact mul_pos this hpos

/-- **`tr:prop:rigid`(3), first case.** A solution of `f′ = c f` on a preconnected open set that is
nonzero at one point is nowhere zero. Simple connectivity is not needed: a zero would make `f`
vanish on a disc (local primitive of `c`), hence everywhere. -/
theorem ne_zero_of_linear_ode {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    {f c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hf : ∀ z ∈ U, HasDerivAt f (c z * f z) z)
    {z₀ : ℂ} (h₀ : z₀ ∈ U) (hf₀ : f z₀ ≠ 0) : ∀ z ∈ U, f z ≠ 0 := by
  intro z₁ h₁ hz₁
  have hfd : DifferentiableOn ℂ f U := fun z hz ↦
    (hf z hz).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₁ h₁
  obtain ⟨A, hA⟩ := (hc.mono hball).isExactOn_ball
  let h : ℂ → ℂ := fun z ↦ Complex.exp (-A z) * f z
  have hh : ∀ z ∈ ball z₁ r, HasDerivAt h 0 z := fun z hz ↦ by
    have e1 : HasDerivAt (fun z ↦ Complex.exp (-A z)) (Complex.exp (-A z) * -c z) z :=
      (hA z hz).neg.cexp
    have := e1.mul (hf z (hball hz))
    convert this using 1
    ring
  have hconst : ∀ z ∈ ball z₁ r, h z = h z₁ := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₁ r).isPreconnected
      (fun w hw ↦ (hh w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hh w hw).deriv) hz (mem_ball_self hr)
  have hzero : f =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have := hconst z hz
    simp only [h, hz₁, mul_zero] at this
    simpa [Complex.exp_ne_zero] using this
  exact hf₀ (relation_of_eventually han hU' h₁ hzero h₀)

/-- **The line (`tr:cor:complex`(2)).** `s f′(s) = −f(s)/3` on a preconnected open set avoiding `0`,
and `f(s₀) ≠ 0`, give `f ≠ 0` everywhere. -/
theorem ne_zero_of_homogeneity {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (h0 : ∀ s ∈ U, s ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ s ∈ U, HasDerivAt f (-(f s) / (3 * s)) s) {s₀ : ℂ} (h₀ : s₀ ∈ U)
    (hf₀ : f s₀ ≠ 0) : ∀ s ∈ U, f s ≠ 0 := by
  refine ne_zero_of_linear_ode hU hU' (c := fun s ↦ -1 / (3 * s)) ?_ (fun s hs ↦ ?_) h₀ hf₀
  · intro s hs
    have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (h0 s hs)
    exact ((differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
      this).differentiableWithinAt
  · have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (h0 s hs)
    convert hf s hs using 1
    field_simp

/-- `ϑ_ρ Π = −Π/3` on a real interval holds on `U` (`tr:prop:rigid`(1)). -/
theorem homogeneity_of_frequently {U : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsPreconnected U) {s₀ : ℂ} (h₀ : s₀ ∈ U)
    (h : ∃ᶠ s in 𝓝[≠] s₀, s * deriv f s = -f s / 3) :
    ∀ s ∈ U, s * deriv f s = -f s / 3 := by
  have hF : AnalyticOnNhd ℂ (fun s ↦ s * deriv f s + f s / 3) U := fun s hs ↦
    (analyticAt_id.mul (hf.deriv s hs)).add ((hf s hs).div_const)
  have H := relation_of_frequently hF hU h₀ (h.mono fun s hs ↦ by
    simp only [hs]; ring)
  intro s hs
  have := H hs
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- **`tr:prop:rigid`(3), second case, linear algebra.** If the two leading coefficients `b₁ =
Π(𝐭)`, `b₂` vanish together only at `0` on the two-dimensional `N ⊗ ℂ`, then `b₁ ≠ 0`. That they
vanish together only at `0` is the analytic input (cyclicity of `1` and exactly the two formal
solutions `z^e(1 + O(z))`, `z^{2e}(1 + O(z))` on the block); it is a hypothesis here. -/
theorem ne_zero_of_joint_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = 2) (b₁ b₂ : V →ₗ[ℂ] ℂ)
    (h : ∀ v, b₁ v = 0 → b₂ v = 0 → v = 0) : b₁ ≠ 0 := by
  intro hb
  have hinj : Function.Injective b₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact h v (by simp [hb]) hv
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hV, Module.finrank_self] at this
  omega

end Periods

/-! ### The plane: `tr:lem:plane-roots` -/

section Plane

open Matrix Complex ComplexConjugate

local notation "ε" => K3Atoms.NaturalSOD.zeta3

/-- The reflection `s_{λ₃}` in the basis `λ′₁, λ′₂, λ₃` (columns the images). -/
def sL3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 1, -1]
/-- `Ψ` in the basis `λ′₁, λ′₂, λ₃` (columns the images). -/
def PsiM : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, -1; 1, -1, -1; 0, 0, 1]

/-- Half the Mukai square: `(δ, δ) = 2 rootQ δ`; the `(−2)`-classes are `rootQ δ = −1`. -/
def rootQ (v : Fin 3 → ℤ) : ℤ := v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2 + v 1 * v 2 - v 2 ^ 2
/-- The coordinate `n = a − b + c`. -/
def nC (v : Fin 3 → ℤ) : ℤ := v 0 - v 1 + v 2
/-- The coordinate `p = a − c`. -/
def pC (v : Fin 3 → ℤ) : ℤ := v 0 - v 2
/-- `λ₃`. -/
def lam3 : Fin 3 → ℤ := ![0, 0, 1]

/-- The Gram matrix of the Mukai pairing on `⟨λ′₁, λ′₂, λ₃⟩`. -/
def mukai : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, 1; 0, 1, -2]

/-- **`tr:lem:plane-roots`(1).** `a² − ab + b² + bc − c² = b² + np` with `n = a − b + c`,
`p = a − c`. -/
theorem plane_norm_coords (a b c : ℤ) :
    a ^ 2 - a * b + b ^ 2 + b * c - c ^ 2 = b ^ 2 + (a - b + c) * (a - c) := by ring

/-- `s_{λ₃}` preserves the Mukai pairing. -/
theorem sL3_isometry : sL3.transpose * mukai * sL3 = mukai := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `Ψ` preserves the Mukai pairing. -/
theorem PsiM_isometry : PsiM.transpose * mukai * PsiM = mukai := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The Mukai square of `aλ′₁ + bλ′₂ + cλ₃` is `2 rootQ`. -/
theorem mukai_square (v : Fin 3 → ℤ) : v ⬝ᵥ (mukai *ᵥ v) = 2 * rootQ v := by
  simp [mukai, rootQ, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring


/-- `Γ = ⟨Ψ, s_{λ₃}⟩` (the paper's `G_pl`), as the monoid generated (both generators have finite
order). -/
abbrev PlaneGamma : Submonoid (Matrix (Fin 3) (Fin 3) ℤ) := Submonoid.closure {sL3, PsiM}

/-- `s_{λ₃} ∈ Γ`. -/
theorem sL3_mem : sL3 ∈ PlaneGamma := Submonoid.subset_closure (by simp)
/-- `Ψ ∈ Γ`. -/
theorem PsiM_mem : PsiM ∈ PlaneGamma := Submonoid.subset_closure (by simp)

/-- `rootQ δ = b² + np`. -/
theorem rootQ_eq (v : Fin 3 → ℤ) : rootQ v = v 1 ^ 2 + nC v * pC v := by
  unfold rootQ nC pC; ring

/-- `Ψ s_{λ₃}`: `(n, b, p) ↦ (−n, n − b, n − 2b − p)`, the translation `b ↦ b − n` up to sign. -/
def planeT : Matrix (Fin 3) (Fin 3) ℤ := PsiM * sL3
/-- `(Ψ s_{λ₃})⁻¹ = s_{λ₃} Ψ²`. -/
def planeTinv : Matrix (Fin 3) (Fin 3) ℤ := sL3 * PsiM * PsiM

/-- `Ψ s_{λ₃} ∈ Γ`. -/
theorem planeT_mem : planeT ∈ PlaneGamma := Submonoid.mul_mem _ PsiM_mem sL3_mem
/-- `s_{λ₃} Ψ² ∈ Γ`. -/
theorem planeTinv_mem : planeTinv ∈ PlaneGamma :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ sL3_mem PsiM_mem) PsiM_mem

/-- A `3 × 3` matrix times a vector, entrywise. -/
theorem mulVec_three (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) (i : Fin 3) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `s_{λ₃}`: `(n, b, p) ↦ (p, b, n)`. -/
theorem sL3_coords (v : Fin 3 → ℤ) :
    nC (sL3 *ᵥ v) = pC v ∧ (sL3 *ᵥ v) 1 = v 1 ∧ rootQ (sL3 *ᵥ v) = rootQ v := by
  simp only [nC, rootQ, mulVec_three]; simp [sL3, pC]; refine ⟨by ring, by ring⟩

/-- `Ψ s_{λ₃}` in the coordinates `(n, b)`. -/
theorem planeT_coords (v : Fin 3 → ℤ) :
    nC (planeT *ᵥ v) = -nC v ∧ (planeT *ᵥ v) 1 = nC v - v 1 ∧ rootQ (planeT *ᵥ v) = rootQ v := by
  have : planeT = !![0, -2, 1; 1, -2, 1; 0, 1, -1] := by
    unfold planeT PsiM sL3; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp only [nC, rootQ, mulVec_three]; simp; refine ⟨by ring, by ring, by ring⟩

/-- `s_{λ₃} Ψ²` in the coordinates `(n, b)`. -/
theorem planeTinv_coords (v : Fin 3 → ℤ) :
    nC (planeTinv *ᵥ v) = -nC v ∧ (planeTinv *ᵥ v) 1 = -nC v - v 1 ∧
      rootQ (planeTinv *ᵥ v) = rootQ v := by
  have : planeTinv = !![-1, 1, 0; -1, 0, -1; -1, 0, -2] := by
    unfold planeTinv PsiM sL3; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this]; simp only [nC, rootQ, mulVec_three]; simp; refine ⟨by ring, by ring, by ring⟩

/-- `δ` reduces to `±λ₃` under `Γ`. -/
def PlaneRed (v : Fin 3 → ℤ) : Prop := ∃ g ∈ PlaneGamma, g *ᵥ v = lam3 ∨ g *ᵥ v = -lam3

/-- Reduction is invariant under `Γ`. -/
theorem PlaneRed.of_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A ∈ PlaneGamma) {v : Fin 3 → ℤ}
    (h : PlaneRed (A *ᵥ v)) : PlaneRed v := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g * A, Submonoid.mul_mem _ hg hA, by rwa [← Matrix.mulVec_mulVec]⟩

/-- **The reduction of `tr:lem:plane-roots`(2).** By induction on `|n|`, then on `|b|`: translations
make `|2b| ≤ |n|`; then `|p| < |n|` (swap by `s_{λ₃}`) or `n = ±1, b = 0, p = ∓1`. -/
theorem planeRed_all :
    ∀ N : ℕ, ∀ v : Fin 3 → ℤ, (nC v).natAbs = N → rootQ v = -1 → PlaneRed v := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro v
  -- inner induction on |b|
  suffices H : ∀ B : ℕ, ∀ v : Fin 3 → ℤ, (nC v).natAbs = N → (v 1).natAbs = B →
      rootQ v = -1 → PlaneRed v from fun hN hQ ↦ H _ v hN rfl hQ
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ihB =>
  intro v hN hB hQ
  have hQ' := rootQ_eq v
  rw [hQ] at hQ'
  set n := nC v with hn
  set p := pC v with hp
  set b := v 1 with hb
  by_cases h1 : n ^ 2 < 2 * b * n
  · -- apply planeT
    obtain ⟨c1, c2, c3⟩ := planeT_coords v
    refine PlaneRed.of_mul planeT_mem
      (ihB _ ?_ _ (by rw [c1, Int.natAbs_neg]; exact hN) rfl (by rw [c3, hQ]))
    rw [← hB, c2]
    have : n ≠ 0 := by rintro h0; rw [h0] at h1; simp at h1
    rw [Int.natAbs_lt_iff_sq_lt]
    nlinarith
  · by_cases h2 : 2 * b * n < -n ^ 2
    · obtain ⟨c1, c2, c3⟩ := planeTinv_coords v
      refine PlaneRed.of_mul planeTinv_mem (ihB _ ?_ _ (by rw [c1, Int.natAbs_neg]; exact hN) rfl
        (by rw [c3, hQ]))
      rw [← hB, c2]
      rw [Int.natAbs_lt_iff_sq_lt]
      nlinarith
    · push Not at h1 h2
      by_cases h3 : p ^ 2 < n ^ 2
      · obtain ⟨c1, c2, c3⟩ := sL3_coords v
        refine PlaneRed.of_mul sL3_mem (ihN _ ?_ _ rfl (by rw [c3, hQ]))
        rw [c1, ← hN]
        rw [Int.natAbs_lt_iff_sq_lt]; exact h3
      · push Not at h3
        -- base: n = ±1, b = 0, p = ∓1
        have hnp : n * p = -(b ^ 2 + 1) := by linarith
        have hn0 : n ≠ 0 := by rintro h0; rw [h0] at hnp; nlinarith [sq_nonneg b]
        have hb2 : 4 * b ^ 2 ≤ n ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℤ) ≤ n ^ 2 + 2 * b * n),
            pow_pos (sq_pos_of_ne_zero hn0) 1]
        have hsq : n ^ 2 * p ^ 2 = (b ^ 2 + 1) ^ 2 := by rw [← mul_pow, hnp]; ring
        have hx : n ^ 2 ≤ b ^ 2 + 1 := by
          by_contra hc
          push Not at hc
          nlinarith [sq_nonneg n, sq_nonneg b, sq_nonneg p]
        have hn1 : n ^ 2 ≤ 1 := by nlinarith
        have hb0 : b = 0 := by
          have : b ^ 2 = 0 := by nlinarith [sq_nonneg b]
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        have hr : -1 ≤ n ∧ n ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        refine ⟨1, Submonoid.one_mem _, ?_⟩
        rw [Matrix.one_mulVec]
        simp only [nC, pC] at hn hp
        rw [hb0] at hnp
        rcases (show n = 1 ∨ n = -1 by omega) with h | h
        · left
          have hp1 : p = -1 := by rw [h] at hnp; linarith
          funext i; fin_cases i <;> simp [lam3] <;> omega
        · right
          have hp1 : p = 1 := by rw [h] at hnp; linarith
          funext i; fin_cases i <;> simp [lam3] <;> omega


/-- `s_{λ₃}² = 1`. -/
theorem sL3_sq : sL3 * sL3 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `Ψ³ = 1`. -/
theorem PsiM_cube : PsiM * PsiM * PsiM = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `s_{λ₃}(−λ₃) = λ₃`. -/
theorem sL3_lam3 : sL3 *ᵥ (-lam3) = lam3 := by
  funext i; fin_cases i <;> simp [sL3, lam3, mulVec_three]

/-- Every element of `Γ` has an inverse in `Γ`. -/
theorem planeGamma_exists_inv {g : Matrix (Fin 3) (Fin 3) ℤ} (hg : g ∈ PlaneGamma) :
    ∃ h ∈ PlaneGamma, h * g = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨sL3, sL3_mem, sL3_sq⟩
    · exact ⟨PsiM * PsiM, Submonoid.mul_mem _ PsiM_mem PsiM_mem, PsiM_cube⟩
  | one => exact ⟨1, Submonoid.one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hx', hxm, hxe⟩ := hx
    obtain ⟨hy', hym, hye⟩ := hy
    refine ⟨hy' * hx', Submonoid.mul_mem _ hym hxm, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc hx', hxe, Matrix.one_mul, hye]

/-- **`tr:lem:plane-roots`(2): every `(−2)`-class lies in `Γ · λ₃`.** -/
theorem plane_root_orbit {v : Fin 3 → ℤ} (hv : rootQ v = -1) :
    ∃ g ∈ PlaneGamma, v = g *ᵥ lam3 := by
  obtain ⟨g, hg, h⟩ := planeRed_all _ v rfl hv
  obtain ⟨g', hg', h'⟩ : ∃ g' ∈ PlaneGamma, g' *ᵥ v = lam3 := by
    rcases h with h | h
    · exact ⟨g, hg, h⟩
    · exact ⟨sL3 * g, Submonoid.mul_mem _ sL3_mem hg, by rw [← Matrix.mulVec_mulVec, h, sL3_lam3]⟩
  obtain ⟨k, hk, hke⟩ := planeGamma_exists_inv hg'
  exact ⟨k, hk, by rw [← h', Matrix.mulVec_mulVec, hke, Matrix.one_mulVec]⟩

/-- **`tr:lem:plane-roots`(3), the norm:** `1 − (3/8)s′²|t|² + r²|t|⁴ = (1 + r|t|²)²` when `3s′² +
16r = 0`. -/
theorem plane_period_norm {r s' : ℝ} (h : 3 * s' ^ 2 + 16 * r = 0) (t : ℂ) :
    1 - 3 / 8 * s' ^ 2 * ‖t‖ ^ 2 + r ^ 2 * ‖t‖ ^ 4 = (1 + r * ‖t‖ ^ 2) ^ 2 := by
  have : s' ^ 2 = -16 / 3 * r := by linarith
  rw [this]; ring

/-- `1 + r|t|² > 0` on `D⁺ = {|t|² < t₁t₂}` for `r = −1/(t₁t₂)`. -/
theorem plane_period_norm_pos {t₁ t₂ : ℝ} (h : 0 < t₁ * t₂) {t : ℂ} (ht : ‖t‖ ^ 2 < t₁ * t₂) :
    0 < 1 + (-1 / (t₁ * t₂)) * ‖t‖ ^ 2 := by
  have : ‖t‖ ^ 2 / (t₁ * t₂) < 1 := (div_lt_one h).mpr ht
  have e : (-1 / (t₁ * t₂)) * ‖t‖ ^ 2 = -(‖t‖ ^ 2 / (t₁ * t₂)) := by ring
  linarith


/-- `|i − ζ₃|² = 2 − √3`. -/
theorem normSq_I_sub_zeta3 : Complex.normSq (I - ε) = 2 - Real.sqrt 3 := by
  rw [K3Atoms.KuzA2Lattice.zeta3_eq, Complex.normSq_apply]
  simp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- `|i − ζ̄₃|² = 2 + √3`. -/
theorem normSq_I_sub_conj_zeta3 : Complex.normSq (I - conj ε) = 2 + Real.sqrt 3 := by
  rw [K3Atoms.KuzA2Lattice.zeta3_eq, Complex.normSq_apply]
  simp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- `|(i − ζ₃)/(i − ζ̄₃)| = 2 − √3`. -/
theorem plane_mobius_norm : ‖(I - ε) / (I - conj ε)‖ = 2 - Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hpos : 0 ≤ 2 - Real.sqrt 3 := by linarith
  have hsq : ‖(I - ε) / (I - conj ε)‖ ^ 2 = (2 - Real.sqrt 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_div, normSq_I_sub_zeta3, normSq_I_sub_conj_zeta3]
    have : (2 + Real.sqrt 3) ≠ 0 := by positivity
    field_simp
    nlinarith [h3]
  exact (pow_left_inj₀ (norm_nonneg _) hpos two_ne_zero).mp hsq

/-- **The Möbius map onto the upper half plane.** If `(w − ζ₃)/(w − ζ̄₃) = ((i − ζ₃)/(i − ζ̄₃))
t/t₁` and `|t|² < t₁t₂` with `t₂ = (2 + √3)²t₁`, then `Im w > 0`. -/
theorem plane_mobius_disc {t₁ : ℝ} (ht₁ : 0 < t₁) {t w : ℂ} (hw : w ≠ conj ε)
    (hM : (w - ε) / (w - conj ε) = (I - ε) / (I - conj ε) * t / t₁)
    (ht : ‖t‖ ^ 2 < t₁ * ((2 + Real.sqrt 3) ^ 2 * t₁)) : 0 < w.im := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hne : w - conj ε ≠ 0 := sub_ne_zero.mpr hw
  have hnt : ‖t‖ < (2 + Real.sqrt 3) * t₁ := by
    have : ‖t‖ ^ 2 < ((2 + Real.sqrt 3) * t₁) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have hk : (2 - Real.sqrt 3) * ‖t‖ / t₁ < 1 := by
    rw [div_lt_one ht₁]
    have hs2 : 0 < 2 - Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    have : (2 - Real.sqrt 3) * ‖t‖ < (2 - Real.sqrt 3) * ((2 + Real.sqrt 3) * t₁) :=
      mul_lt_mul_of_pos_left hnt hs2
    nlinarith
  have hwe : w - ε = (I - ε) / (I - conj ε) * t / t₁ * (w - conj ε) := by
    rw [← hM]; field_simp
  have hn : ‖w - ε‖ < ‖w - conj ε‖ := by
    rw [hwe, norm_mul, norm_div, norm_mul, plane_mobius_norm, Complex.norm_real,
      Real.norm_of_nonneg ht₁.le]
    have : 0 < ‖w - conj ε‖ := norm_pos_iff.mpr hne
    calc (2 - Real.sqrt 3) * ‖t‖ / t₁ * ‖w - conj ε‖ < 1 * ‖w - conj ε‖ :=
          mul_lt_mul_of_pos_right hk this
      _ = ‖w - conj ε‖ := one_mul _
  have hn2 : Complex.normSq (w - ε) < Complex.normSq (w - conj ε) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
  rw [K3Atoms.KuzA2Lattice.zeta3_eq, Complex.normSq_apply, Complex.normSq_apply] at hn2
  simp at hn2
  nlinarith


/-- **The Schwarz map of the plane, as a hypothesis (`tr:lem:plane-roots`(4)).** `tt` is the map `𝗍`
on the cover with values in `D⁺` avoiding `Γ · t₁`; `act` the Möbius action of `Γ` on `D⁺`; `zero δ`
the unique zero in `D⁺` of `t ↦ (Ω̂(t), δ)` (`pair`), equivariant, with `zero λ₃ = t₁`. -/
structure PlaneSchwarz (Pt : Type*) (t₁ t₂ : ℝ) where
  tt : Pt → ℂ
  act : Matrix (Fin 3) (Fin 3) ℤ → ℂ → ℂ
  zero : (Fin 3 → ℤ) → ℂ
  pair : ℂ → (Fin 3 → ℤ) → ℂ
  mem_disc : ∀ ρ, ‖tt ρ‖ ^ 2 < t₁ * t₂
  avoids : ∀ ρ, ∀ g ∈ PlaneGamma, tt ρ ≠ act g t₁
  zero_iff : ∀ t, ‖t‖ ^ 2 < t₁ * t₂ → ∀ δ, rootQ δ = -1 → (pair t δ = 0 ↔ t = zero δ)
  equivariant : ∀ g ∈ PlaneGamma, zero (g *ᵥ lam3) = act g (zero lam3)
  zero_lam3 : zero lam3 = t₁

/-- `λ₃` is a `(−2)`-class. -/
theorem rootQ_lam3 : rootQ lam3 = -1 := by simp [rootQ, lam3]

/-- **No `(−2)`-class is orthogonal to the period of the plane, at any point of the cover** (from
`plane_root_orbit`): with the positivity of `plane_period_norm`, `Ω_ρ ∈ 𝒫₀⁺` everywhere, the case
`Ppos = univ` of `entry_everywhere`. -/
theorem PlaneSchwarz.no_root_orthogonal {Pt : Type*} {t₁ t₂ : ℝ} (S : PlaneSchwarz Pt t₁ t₂)
    (ρ : Pt) {δ : Fin 3 → ℤ} (hδ : rootQ δ = -1) : S.pair (S.tt ρ) δ ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := plane_root_orbit hδ
  intro h0
  have h1 := (S.zero_iff _ (S.mem_disc ρ) _ hδ).mp h0
  rw [S.equivariant g hg, S.zero_lam3] at h1
  exact S.avoids ρ g hg h1

end Plane

/-! ### The corollaries -/

section Corollaries

open Complex Topology Filter Set Metric
open K3Atoms.EntryOpenScope (det2 EntryInputs)

variable {X Λ N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space N] {G : Set X}
  {Holds : Λ → X → Prop} {Mut : Λ → Λ → Prop} {charge : Λ → X → ℝ → N}
  {E1 E2 Concl : Λ → X → Prop}

/-- **`tr:cor:rays`.** At one parameter the period is a constant `ϖ`; (E3) at one admissible
direction gives the conclusions at every admissible direction, for the transported decompositions.
-/
theorem cor_rays {G : Set ℝ} {Holds : Λ → ℝ → Prop} {charge : Λ → ℝ → ℝ → N}
    {E1 E2 Concl : Λ → ℝ → Prop} (H : WallTransport G Holds Mut) {ϖ : N}
    (HP : PeriodLimit G Holds (fun _ ↦ ()) charge (fun _ ↦ ϖ)) {Adm : Set N}
    (HE : EntryInputs (fun p : Λ × ℝ ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge Adm p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d θ, θ ∈ G → Holds d θ → E1 d θ ∧ E2 d θ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ θ₀) (hE3 : E3Lim charge Adm d₀ θ₀) :
    ∀ θ ∈ G, ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d θ ∧ E1 d θ ∧ E2 d θ ∧ Concl d θ := by
  have hϖ : ϖ ∈ Adm := (HP.e3_iff Adm hθ₀ h₀).mp hE3
  exact fun θ hθ ↦
    entry_of_period H HP HE hΓ hθ₀ hθ hϖ (PathConnectedSpace.somePath θ₀ θ) h₀

/-- **`tr:cor:complex`(2), common part.** Equivariance with `κ ∉ ℝ` near one point, a nowhere-zero
`Π(λ₁)`, and (E3) at the base point give the conclusions at every point of `G` joined to the base
point. -/
theorem cor_complex_rigid {U : Set ℂ} {a b : ℂ → ℂ} (HD : PeriodData U a b) {proj : X → ℂ}
    (hproj : ∀ x, proj x ∈ U) {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ} (hκ : κ.im ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z))
    (hne : ∀ z ∈ U, a z ≠ 0) (H : WallTransport G Holds Mut)
    {charge : Λ → X → ℝ → ℂ × ℂ} (HP : PeriodLimit G Holds proj charge fun z ↦ (a z, b z))
    {Z₀ : ℂ × ℂ}
    (HE : EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge (Oriented Z₀) p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ : X} (hx₀ : x₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ x₀) (hE3 : E3Lim charge (Oriented Z₀) d₀ x₀) {x : X} (hx : x ∈ G)
    (γ : Path x₀ x) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  have h1 : (a (proj x₀), b (proj x₀)) ∈ Oriented Z₀ := (HP.e3_iff _ hx₀ h₀).mp hE3
  have hall := HD.oriented_iff hκ hz₀ hrel (hproj x₀) h1
  exact entry_of_period H HP HE hΓ hx₀ hx ((hall _ (hproj x)).mpr (hne _ (hproj x))) γ h₀

/-- **`tr:cor:complex`(2) for the line.** The equivariance and `ϑ_ρ Π = −Π/3` near a real point. -/
theorem cor_complex_line {U : Set ℂ} {a b : ℂ → ℂ} (HD : PeriodData U a b) (h0 : ∀ s ∈ U, s ≠ 0)
    {proj : X → ℂ} (hproj : ∀ x, proj x ∈ U) {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ}
    (hκ : κ.im ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z))
    (hhom : ∃ᶠ s in 𝓝[≠] z₀, s * deriv a s = -a s / 3) (H : WallTransport G Holds Mut)
    {charge : Λ → X → ℝ → ℂ × ℂ} (HP : PeriodLimit G Holds proj charge fun z ↦ (a z, b z))
    {Z₀ : ℂ × ℂ}
    (HE : EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge (Oriented Z₀) p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ : X} (hx₀ : x₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ x₀) (hE3 : E3Lim charge (Oriented Z₀) d₀ x₀) {x : X} (hx : x ∈ G)
    (γ : Path x₀ x) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  have h1 : (a (proj x₀), b (proj x₀)) ∈ Oriented Z₀ := (HP.e3_iff _ hx₀ h₀).mp hE3
  have ha₀ : a (proj x₀) ≠ 0 :=
    ((HD.oriented_iff hκ hz₀ hrel (hproj x₀) h1) _ (hproj x₀)).mp h1
  have hom := homogeneity_of_frequently HD.analytic_a HD.isPreconnected hz₀ hhom
  have hne : ∀ s ∈ U, a s ≠ 0 := by
    refine ne_zero_of_homogeneity HD.isOpen HD.isPreconnected h0 (fun s hs ↦ ?_) (hproj x₀) ha₀
    have hd := (HD.analytic_a s hs).differentiableAt.hasDerivAt
    convert hd using 1
    have e := hom s hs
    have : (3 : ℂ) * s ≠ 0 := mul_ne_zero three_ne_zero (h0 s hs)
    rw [div_eq_iff this]
    linear_combination -3 * e
  exact cor_complex_rigid HD hproj hκ hz₀ hrel hne H HP HE hΓ hx₀ h₀ hE3 hx γ

/-- The `ℂ`-linear extension of the period to `N ⊗ ℂ`. -/
def perC (a b : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 * a + v 1 * b
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **`tr:cor:complex`(2) for the two points.** The equivariance near a real point and, at every
parameter, a second coefficient vanishing together with `Π` only at `0`. -/
theorem cor_complex_points {U : Set ℂ} {a b : ℂ → ℂ} (HD : PeriodData U a b) {proj : X → ℂ}
    (hproj : ∀ x, proj x ∈ U) {g : Matrix (Fin 2) (Fin 2) ℝ} {κ : ℂ} (hκ : κ.im ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hrel : ∃ᶠ z in 𝓝[≠] z₀, EigenRel g κ (a z) (b z))
    (hblock : ∀ z ∈ U, ∃ b₂ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      ∀ v, perC (a z) (b z) v = 0 → b₂ v = 0 → v = 0)
    (H : WallTransport G Holds Mut)
    {charge : Λ → X → ℝ → ℂ × ℂ} (HP : PeriodLimit G Holds proj charge fun z ↦ (a z, b z))
    {Z₀ : ℂ × ℂ}
    (HE : EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge (Oriented Z₀) p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ : X} (hx₀ : x₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ x₀) (hE3 : E3Lim charge (Oriented Z₀) d₀ x₀) {x : X} (hx : x ∈ G)
    (γ : Path x₀ x) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  have hne : ∀ z ∈ U, a z ≠ 0 := by
    intro z hz
    obtain ⟨b₂, hb₂⟩ := hblock z hz
    have hP := ne_zero_of_joint_injective (by simp) (perC (a z) (b z)) b₂ hb₂
    have hab : a z ≠ 0 ∨ b z ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hP
      ext v
      simp [perC, hc.1, hc.2]
    exact ((HD.rigid hκ hz₀ hrel).2.1 z hz).mp hab
  exact cor_complex_rigid HD hproj hκ hz₀ hrel hne H HP HE hΓ hx₀ h₀ hE3 hx γ

/-- **`tr:cor:complex`(3) for the plane.** `Π = (Ω_ρ, ·)` on `U` by agreement near a real point; the
conclusions hold at every point of `G` joined to the base point at which `(Ω_ρ, ·)` lies in `Adm`
(here `𝒫₀⁺`). By `tr:lem:plane-roots`
(`plane_root_orbit`, `plane_period_norm`, `PlaneSchwarz.no_root_orthogonal`) this is every point of
the cover. -/
theorem cor_complex_plane {ι : Type*} {U : Set ℂ} (hU : IsPreconnected U) {per Ω : ℂ → ι → ℂ}
    (hper : ∀ i, AnalyticOnNhd ℂ (fun z ↦ per z i) U)
    (hΩ : ∀ i, AnalyticOnNhd ℂ (fun z ↦ Ω z i) U) {ρ₀ : ℂ} (hρ₀ : ρ₀ ∈ U)
    (hagree : ∀ i, ∃ᶠ z in 𝓝[≠] ρ₀, per z i = Ω z i) {proj : X → ℂ} (hproj : ∀ x, proj x ∈ U)
    (H : WallTransport G Holds Mut) {charge : Λ → X → ℝ → (ι → ℂ)}
    (HP : PeriodLimit G Holds proj charge per) {Adm : Set (ι → ℂ)}
    (HE : EntryInputs (fun p : Λ × X ↦ E1 p.1 p.2) (fun p ↦ E2 p.1 p.2)
      (fun p ↦ E3Lim charge Adm p.1 p.2) (fun p ↦ Concl p.1 p.2))
    (hΓ : ∀ d x, x ∈ G → Holds d x → E1 d x ∧ E2 d x) {x₀ : X} (hx₀ : x₀ ∈ G) {d₀ : Λ}
    (h₀ : Holds d₀ x₀) {x : X} (hx : x ∈ G) (hΩx : Ω (proj x) ∈ Adm) (γ : Path x₀ x) :
    ∃ d, Relation.ReflTransGen Mut d₀ d ∧ Holds d x ∧ E1 d x ∧ E2 d x ∧ Concl d x := by
  have heq : per (proj x) = Ω (proj x) := funext fun i ↦
    (hper i).eqOn_of_preconnected_of_frequently_eq (hΩ i) hU hρ₀ (hagree i) (hproj x)
  exact entry_of_period H HP HE hΓ hx₀ hx (heq ▸ hΩx) γ h₀

/-- **`tr:cor:tau0`, the coordinate change** (from the hypothesis that the conclusion holds on an
open `U ∋ 1` of the parameter `s`). The conclusion then holds for every Kähler parameter `𝐭` near
the canonical point (`τ` in the statement). -/
theorem cor_tau0 {E : Type*} [TopologicalSpace E] {s : E → ℂ} {e₀ : E} (hs : ContinuousAt s e₀)
    (hs₀ : s e₀ = 1) {U : Set ℂ} (hU : IsOpen U) (h1 : (1 : ℂ) ∈ U) {Q : ℂ → Prop}
    (hQ : ∀ ρ ∈ U, Q ρ) : ∀ᶠ τ in 𝓝 e₀, Q (s τ) := by
  have : U ∈ 𝓝 (s e₀) := hs₀ ▸ hU.mem_nhds h1
  filter_upwards [hs this] with τ hτ
  exact hQ _ hτ

/-- **`tr:cor:tau0`, the window.** The chamber of `(1, θ₀)` is open, so for `𝐭` near the canonical
point and `|θ − θ₀ − φ(𝐭)| < δ` (`φ = ½ arg q`; `𝐭` is `τ` in the statement) the reduced pair
lies in it. -/
theorem cor_tau0_window {E : Type*} [TopologicalSpace E] {s : E → ℂ} {φ : E → ℝ} {e₀ : E}
    (hs : ContinuousAt s e₀) (hs₀ : s e₀ = 1) {C : Set (ℂ × ℝ)} (hC : IsOpen C) {θ₀ : ℝ}
    (hθ₀ : ((1 : ℂ), θ₀) ∈ C) :
    ∃ δ > 0, ∀ᶠ τ in 𝓝 e₀, ∀ θ : ℝ, |θ - θ₀ - φ τ| < δ → (s τ, θ - φ τ) ∈ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC _ hθ₀
  refine ⟨ε, hε, ?_⟩
  have : ball (1 : ℂ) ε ∈ 𝓝 (s e₀) := hs₀ ▸ ball_mem_nhds _ hε
  filter_upwards [hs this] with τ hτ θ hθ
  apply hball
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hτ, by rw [Real.dist_eq]; convert hθ using 2; ring⟩

end Corollaries

end K3Atoms.Transport
