/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Symbols of differential operators in two Euler operators

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemmas
`lem:blp-H0`(1) and `lem:bll-H0`(1) and the paper's computer-algebra appendices: the framework in
which the ideal-membership certificates of `CubicBlowupAtoms.BlowupAlgebraCertPoint` and
`CubicBlowupAtoms.BlowupAlgebraCertLine` are stated.

Let `D = ℚ[u, v]⟨θ_u, θ_v⟩`, `θ_u = u ∂_u`, `θ_v = v ∂_v`, so that `θ_u u = u (θ_u + 1)`. Every
`A ∈ D` is a finite sum `Σ u^i v^j φ_{ij}(θ_u, θ_v)`, and on a monomial `u^α v^β` with arbitrary
exponents it acts by multiplication by its *symbol*
`σ_A(u, v, α, β) = Σ φ_{ij}(α, β) u^i v^j`. Two operators are equal iff their symbols are equal
as polynomials in `(u, v, α, β)`, and
`σ_{A ∘ G}(u, v, α, β) = Σ_{(i, j)} G_{ij}(α, β) u^i v^j σ_A(u, v, α + i, β + j)`
for `G = Σ u^i v^j G_{ij}(θ)`, since `G(u^α v^β) = Σ G_{ij}(α, β) u^{α+i} v^{β+j}`. An identity
`d · T = Σ_k A_k ∘ G_k` in `D` is therefore an identity of polynomials in four commuting
variables, which `ring` checks.

## Main definitions

* `ShiftOp R`: an operator given by its terms `(i, j, φ_{ij})`;
* `comp σA G`: the symbol of `A ∘ G` from the symbol `σA` of `A`; `sym G = comp 1 G`;
* `mul G H`: the terms of `G ∘ H`.

## Main results

* `comp_comp`: `comp (comp σA G) H = comp σA (mul G H)`, the associativity that makes `comp` the
  composition of operators;
* `sym_mul`: the symbol of `G ∘ H` is `comp (sym G) H`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemmas `lem:blp-H0`,
  `lem:bll-H0`
-/

@[expose] public section

namespace K3Atoms.BlowupAlgebraCert

variable {R : Type*} [CommRing R]

/-- An operator `Σ u^i v^j φ_{ij}(θ_u, θ_v)` with polynomial coefficients, given by the list of its
terms `(i, j, φ_{ij})`; on `u^α v^β` it acts by `Σ φ_{ij}(α, β) u^{α+i} v^{β+j}`. -/
abbrev ShiftOp (R : Type*) := List (ℕ × ℕ × (R → R → R))

/-- **The symbol of `A ∘ G`.** If `A` acts on `u^α v^β` by multiplication by `σA u v α β`, then
`A ∘ G` acts by multiplication by `comp σA G u v α β`. -/
def comp (σA : R → R → R → R → R) (G : ShiftOp R) : R → R → R → R → R :=
  fun u v a b => (G.map fun g => g.2.2 a b * u ^ g.1 * v ^ g.2.1 * σA u v (a + g.1) (b + g.2.1)).sum

/-- The symbol of an operator given by its terms. -/
def sym (G : ShiftOp R) : R → R → R → R → R := comp (fun _ _ _ _ => 1) G

/-- The terms of the composite `G ∘ H`: `u^i v^j φ(θ) ∘ u^k v^l ψ(θ) =
u^{i+k} v^{j+l} φ(θ_u + k, θ_v + l) ψ(θ)`. -/
def mul (G H : ShiftOp R) : ShiftOp R :=
  H.flatMap fun h => G.map fun g =>
    (g.1 + h.1, g.2.1 + h.2.1, fun a b => g.2.2 (a + h.1) (b + h.2.1) * h.2.2 a b)

/-- **Associativity of the symbol calculus:** composing with `G` and then with `H` is composing
with `G ∘ H`. -/
theorem comp_comp (σA : R → R → R → R → R) (G H : ShiftOp R) (u v a b : R) :
    comp (comp σA G) H u v a b = comp σA (mul G H) u v a b := by
  induction H with
  | nil => simp [comp, mul]
  | cons h H ih =>
    simp only [comp, mul, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [← ih]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp only [Function.comp, Nat.cast_add]
    rw [show a + ((g.1 : R) + h.1) = a + h.1 + g.1 by ring,
      show b + ((g.2.1 : R) + h.2.1) = b + h.2.1 + g.2.1 by ring]
    ring

/-- The symbol of `G ∘ H`. -/
theorem sym_mul (G H : ShiftOp R) (u v a b : R) :
    sym (mul G H) u v a b = comp (sym G) H u v a b := by
  simp only [sym]; rw [comp_comp]

end K3Atoms.BlowupAlgebraCert
