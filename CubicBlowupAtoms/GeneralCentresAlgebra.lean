/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# General centres: the linear algebra of the vanishing classes and of the mutation lemma

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`gc:lem:vanishing` (vanishing classes) and Definition `gc:def:gamma` (kernels of the Euler form on a
block triangular splitting), beyond arXiv:2608.12191.

## Vanishing classes, representation-free form

`H` is a commutative algebra over a field `k` with a Frobenius pairing `β`
(`β(ab, c) = β(a, bc)`), `A ⊂ H` a subalgebra on which `β` is nondegenerate, `V ⊂ H` a
subspace, `χ` a linear form (the paper's `κ`), multiplicative on `A` with `χ(1) = 1`,
such that (i) `aφ = χ(a)φ`
for `a ∈ A`, `φ ∈ V`, and (ii) `φφ' ∈ A` for `φ, φ' ∈ V` (`VanishingData`). In the Lemma these
hold by the monodromy argument (irreducibility, no invariant cubic form), which is not
formalized. Choosing `φ₀, φ₀' ∈ V` with `β(φ₀, φ₀') = 1` and `ω = φ₀φ₀'`:

* `VanishingData.pair_omega`: `β(ω, a) = χ(a)` for `a ∈ A`;
* `VanishingData.mul_eq`: `φφ' = β(φ, φ')ω`;
* `VanishingData.omega_ne_zero`, `VanishingData.mul_omega` (`aω = χ(a)ω`),
  `VanishingData.omega_sq` (`ω² = χ(ω)ω`);
* `VanishingData.chi_omega`: `χ(ω) = 0` if `V` contains a vector not proportional to `φ₀`
  (one use of associativity with three vectors), hence `omega_sq_eq_zero`: `ω² = 0`;
* `VanishingData.idempotent_mem`: if `A ∩ V = 0` and `χ(ω) = 0`, every idempotent
  `e = a + v` (`a ∈ A`, `v ∈ V`) has `v = 0`.

## Kernels on a splitting

* `rightKer_sub`: if `K = K_i + L` with `χ(L, K_i) = 0`, the right kernel of `χ|_{K_i}` lies in
  the right kernel of `χ` on `K`;
* `leftKer_sub_rightKer`, `rightKer_sub_leftKer`: if `χ(x, y) = χ(y, Sx)` for a linear `S`,
  the left kernel lies in the right kernel, and conversely when `S` is surjective;
* `left_kernel_counterexample`: the version with left kernels fails (`K = ℚ²`,
  `χ(e₁, e₂) = 1`, all other values `0`, `K₁ = ℚe₁`, `K₂ = ℚe₂`).
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.Algebra

/-! ### Vanishing classes -/

/-- The data of the representation-free vanishing-classes lemma.

Follow-on paper: `gc:lem:vanishing` -/
structure VanishingData (k H : Type*) [Field k] [CommRing H] [Algebra k H] where
  /-- The Frobenius pairing. -/
  β : H →ₗ[k] H →ₗ[k] k
  frob : ∀ a b c, β (a * b) c = β a (b * c)
  /-- The invariant subalgebra. -/
  A : Subalgebra k H
  /-- The vanishing classes. -/
  V : Submodule k H
  nondegA : ∀ x ∈ A, (∀ a ∈ A, β x a = 0) → x = 0
  /-- The character. -/
  χ : H →ₗ[k] k
  chi_one : χ 1 = 1
  chi_mul : ∀ a ∈ A, ∀ b ∈ A, χ (a * b) = χ a * χ b
  smul_V : ∀ a ∈ A, ∀ φ ∈ V, a * φ = χ a • φ
  mul_V : ∀ φ ∈ V, ∀ φ' ∈ V, φ * φ' ∈ A
  /-- Two vectors of `V` with pairing `1`. -/
  φ₀ : H
  φ₀' : H
  mem₀ : φ₀ ∈ V
  mem₀' : φ₀' ∈ V
  pair₀ : β φ₀ φ₀' = 1

namespace VanishingData

variable {k H : Type*} [Field k] [CommRing H] [Algebra k H] (D : VanishingData k H)

/-- `ω = φ₀φ₀'`. -/
def ω : H := D.φ₀ * D.φ₀'

theorem omega_mem : D.ω ∈ D.A := D.mul_V _ D.mem₀ _ D.mem₀'

/-- `β(φφ', a) = χ(a)β(φ, φ')` for `φ, φ' ∈ V`, `a ∈ A`. -/
theorem pair_mul {φ φ' a : H} (hφ' : φ' ∈ D.V) (ha : a ∈ D.A) :
    D.β (φ * φ') a = D.χ a * D.β φ φ' := by
  rw [D.frob, mul_comm φ' a, D.smul_V a ha φ' hφ', map_smul, smul_eq_mul]

/-- **`β(ω, a) = χ(a)`** for `a ∈ A`.

Follow-on paper: `gc:lem:vanishing` -/
theorem pair_omega {a : H} (ha : a ∈ D.A) : D.β D.ω a = D.χ a := by
  rw [ω, D.pair_mul D.mem₀' ha, D.pair₀, mul_one]

/-- **`φφ' = β(φ, φ')ω`** for `φ, φ' ∈ V`.

Follow-on paper: `gc:lem:vanishing` -/
theorem mul_eq {φ φ' : H} (hφ : φ ∈ D.V) (hφ' : φ' ∈ D.V) : φ * φ' = D.β φ φ' • D.ω := by
  have hmem : φ * φ' - D.β φ φ' • D.ω ∈ D.A :=
    D.A.sub_mem (D.mul_V _ hφ _ hφ') (D.A.smul_mem D.omega_mem _)
  have := D.nondegA _ hmem fun a ha ↦ by
    rw [map_sub, LinearMap.sub_apply, D.pair_mul hφ' ha, map_smul, LinearMap.smul_apply,
      D.pair_omega ha, smul_eq_mul]
    ring
  exact sub_eq_zero.mp this

/-- **`ω ≠ 0`** (`β(ω, 1) = χ(1) = 1`).

Follow-on paper: `gc:lem:vanishing` -/
theorem omega_ne_zero : D.ω ≠ 0 := by
  intro h
  have := D.pair_omega D.A.one_mem
  rw [h, map_zero, LinearMap.zero_apply, D.chi_one] at this
  exact zero_ne_one this

/-- **`aω = χ(a)ω`** for `a ∈ A`.

Follow-on paper: `gc:lem:vanishing` -/
theorem mul_omega {a : H} (ha : a ∈ D.A) : a * D.ω = D.χ a • D.ω := by
  rw [ω, ← mul_assoc, D.smul_V a ha _ D.mem₀, smul_mul_assoc]

/-- **`ω² = χ(ω)ω`.**

Follow-on paper: `gc:lem:vanishing` -/
theorem omega_sq : D.ω * D.ω = D.χ D.ω • D.ω := D.mul_omega D.omega_mem

/-- **`χ(ω) = 0`** as soon as `V` contains a vector `φ''` not proportional to `φ₀`: by
associativity, `χ(ω)φ'' = ωφ'' = φ₀(φ₀'φ'') = β(φ₀', φ'')χ(ω)φ₀`.

Follow-on paper: `gc:lem:vanishing` -/
theorem chi_omega {φ'' : H} (h'' : φ'' ∈ D.V) (hind : ∀ c : k, φ'' ≠ c • D.φ₀) :
    D.χ D.ω = 0 := by
  by_contra hne
  have e1 : D.ω * φ'' = D.χ D.ω • φ'' := D.smul_V _ D.omega_mem _ h''
  have e2 : D.ω * φ'' = (D.β D.φ₀' φ'' * D.χ D.ω) • D.φ₀ := by
    rw [ω, mul_assoc, D.mul_eq D.mem₀' h'', mul_smul_comm, mul_comm D.φ₀ D.ω,
      D.smul_V _ D.omega_mem _ D.mem₀, smul_smul]
    rfl
  apply hind ((D.χ D.ω)⁻¹ * (D.β D.φ₀' φ'' * D.χ D.ω))
  rw [← smul_smul, ← e2, e1, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **`ω² = 0`** under the hypothesis of `chi_omega`.

Follow-on paper: `gc:lem:vanishing` -/
theorem omega_sq_eq_zero {φ'' : H} (h'' : φ'' ∈ D.V) (hind : ∀ c : k, φ'' ≠ c • D.φ₀) :
    D.ω * D.ω = 0 := by
  rw [D.omega_sq, D.chi_omega h'' hind, zero_smul]

/-- **Idempotents lie in `A`:** if `A ∩ V = 0` and `χ(ω) = 0`, an idempotent
`e = a + v` with `a ∈ A`, `v ∈ V` has `v = 0` (the `V`-part of `e² = e` is `2χ(a)v = v`, and
`χ` of the `A`-part gives `χ(a)² = χ(a)`).

Follow-on paper: `gc:lem:vanishing`(3) -/
theorem idempotent_mem (hAV : ∀ x, x ∈ D.A → x ∈ D.V → x = 0)
    (hω : D.χ D.ω = 0) {a v : H} (ha : a ∈ D.A) (hv : v ∈ D.V)
    (he : (a + v) * (a + v) = a + v) : v = 0 := by
  -- `(a + v)² = (a² + β(v, v)ω) + 2χ(a)v`
  have hsq : (a + v) * (a + v) = (a * a + D.β v v • D.ω) + (2 * D.χ a) • v := by
    have e1 : a * v = D.χ a • v := D.smul_V a ha v hv
    have e2 : v * v = D.β v v • D.ω := D.mul_eq hv hv
    have : (a + v) * (a + v) = a * a + 2 • (a * v) + v * v := by ring
    rw [this, e1, e2, two_smul, two_mul, add_smul]
    abel
  rw [hsq] at he
  -- split along `A ⊕ V`
  have hA : a * a + D.β v v • D.ω - a ∈ D.A :=
    D.A.sub_mem (D.A.add_mem (D.A.mul_mem ha ha) (D.A.smul_mem D.omega_mem _)) ha
  have hV : v - (2 * D.χ a) • v ∈ D.V := D.V.sub_mem hv (D.V.smul_mem _ hv)
  have hsplit : a * a + D.β v v • D.ω - a = v - (2 * D.χ a) • v := by
    linear_combination (norm := abel_nf) he
  have hA0 : a * a + D.β v v • D.ω - a = 0 := hAV _ hA (hsplit ▸ hV)
  have hV0 : v - (2 * D.χ a) • v = 0 := hsplit ▸ hA0
  -- `χ(a)² = χ(a)`
  have hchi : D.χ a * D.χ a = D.χ a := by
    have := congrArg D.χ hA0
    rw [map_sub, map_add, map_smul, hω, smul_zero, add_zero, D.chi_mul a ha a ha, map_zero] at this
    exact sub_eq_zero.mp this
  have hc : D.χ a = 0 ∨ D.χ a = 1 := by
    have : D.χ a * (D.χ a - 1) = 0 := by rw [mul_sub, hchi, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rw [← one_smul k v, smul_smul, ← sub_smul] at hV0
  rcases smul_eq_zero.mp hV0 with h | h
  · exfalso
    rcases hc with hc | hc <;> rw [hc] at h <;> norm_num at h
  · exact h

end VanishingData

/-! ### Kernels on a block triangular splitting -/

section Kernels

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The right kernel of `χ|_{K_i}` lies in the right kernel on `K`** when `K = K_i + L` and
`χ(L, K_i) = 0`.

Follow-on paper: `gc:def:gamma` -/
theorem rightKer_sub (χ : M →ₗ[R] M →ₗ[R] R) (Ki L : Submodule R M) (hsum : Ki ⊔ L = ⊤)
    (horth : ∀ l ∈ L, ∀ x ∈ Ki, χ l x = 0) {y : M} (hy : y ∈ Ki)
    (hker : ∀ x ∈ Ki, χ x y = 0) (z : M) : χ z y = 0 := by
  have hz : z ∈ Ki ⊔ L := hsum ▸ Submodule.mem_top
  obtain ⟨x, hx, l, hl, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, LinearMap.add_apply, hker x hx, horth l hl y hy, add_zero]

/-- **Left kernel ⊆ right kernel** when `χ(x, y) = χ(y, Sx)` for a linear `S`.

Follow-on paper: `gc:def:gamma` -/
theorem leftKer_sub_rightKer (χ : M →ₗ[R] M →ₗ[R] R) (S : M →ₗ[R] M)
    (hS : ∀ x y, χ x y = χ y (S x)) {x : M} (hx : ∀ y, χ x y = 0) (w : M) : χ w x = 0 := by
  rw [hS, hx]

/-- **Right kernel ⊆ left kernel** when moreover `S` is surjective.

Follow-on paper: `gc:def:gamma` -/
theorem rightKer_sub_leftKer (χ : M →ₗ[R] M →ₗ[R] R) (S : M →ₗ[R] M)
    (hS : ∀ x y, χ x y = χ y (S x)) (hsurj : Function.Surjective S) {y : M}
    (hy : ∀ x, χ x y = 0) (z : M) : χ y z = 0 := by
  obtain ⟨x, rfl⟩ := hsurj z
  rw [← hS, hy]

end Kernels

/-- **The left-kernel version fails:** on `ℚ²` with `χ(x, y) = x₁y₂` (`χ(e₁, e₂) = 1`, all other
values `0`) and the splitting `K₁ = ℚe₁`, `K₂ = ℚe₂`, which is block triangular
(`χ(K₂, K₁) = 0`), `e₁` lies in the left kernel of `χ|_{K₁}` but `χ(e₁, e₂) = 1`.

Follow-on paper: `gc:def:gamma` -/
theorem left_kernel_counterexample :
    let χ : (Fin 2 → ℚ) → (Fin 2 → ℚ) → ℚ := fun x y ↦ x 0 * y 1
    let e₁ : Fin 2 → ℚ := ![1, 0]
    let e₂ : Fin 2 → ℚ := ![0, 1]
    (∀ a b : ℚ, χ (b • e₂) (a • e₁) = 0) ∧ (∀ a : ℚ, χ e₁ (a • e₁) = 0) ∧ χ e₁ e₂ = 1 := by
  intro χ e₁ e₂
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, ?_⟩ <;> simp [χ, e₁, e₂]

end K3Atoms.GeneralCentres.Algebra
