/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointKTheory

/-!
# The plane blow-up of a cubic fourfold: K-theory on ambient classes

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the blow-up
`X̃ = Bl_P X → X` of a cubic fourfold `X ∈ 𝒞₈` along a plane `P ⊂ X`, a case not treated in
arXiv:2608.12191: the exact statements of Lemmas `lem:blpl-toric`, `lem:blpl-alg`, the Euler
matrices of `prop:blpl-natural`, the symbols of `lem:blpl-H0`(1), the conic and the K-theoretic
steps of `thm:blpl-H2`.

All Euler pairings are computed by Hirzebruch–Riemann–Roch on ambient classes, in the cohomology
ring of the toric ambient `Y = Bl_P ℙ⁵ ⊃ X̃`, a `ℙ³`-bundle over `ℙ²`:
`R = H^•(Y; ℚ) = ℚ[H, f]/(f³, H³(H − f))`, `f = H − E`, `∫_Y H³f² = 1`, `X̃ ∈ |L|`,
`L = 2H + f`. For classes `α, β` restricted from `Y`,
`χ_X̃(α, β) = ∫_Y α^∨ β td(Y) (1 − e^{−L})`;
`td(Y) = (H/(1 − e^{−H}))³ (f/(1 − e^{−f}))³ E/(1 − e^{−E})` (toric divisors `D₀, D₁, D₂ ∼ H`,
`D₃, D₄, D₅ ∼ f`, `D_E = E`).

## Main definitions

* `PLR`: the ring `R` (elements `Σ c_{ij} Hⁱfʲ`, `i ≤ 3`, `j ≤ 2`), with its `CommRing`
  structure; `PLR.HH`, `PLR.ff`, `PLR.EE`, `PLR.LL` (`= c₁`), `PLR.cst`; `intY = ∫_Y`,
  `intXt = ∫_X̃`; the curve classes `curveE = e`, `curveL = ℓ'`;
* `ser`, `chLB a b = e^{aH + bf}`, `tdY`, `tdL`, `dual`, `chiB` (the HRR pairing of `X̃`),
  `gchi`;
* `jE p q = ch j_*O_E(pH + qf)`, `Phi k = ch Φ(O_P(k))`, `Φ(F) = j_*(p^*F ⊗ O_E(E))`;
  `window`, `orlov` (the six exceptional objects of `prop:blpl-natural` and of Orlov's
  decomposition), `euler`;
* `pv` (`π^*` of `Σ vₖ O(k)`), `lam1`, `lam2`, `lam3` (`π^*` of the basis of
  `K_num(A_X)`, the paper's `λ′₁`, `λ′₂`, `λ₃`), `classP = π^*[P]`, `chOP = ch π^*O_P`;
* `annL0`, `annL1`, `annL2` (the symbols of `n`, `ϑ₁n`, `ϑ₁²n` at `y = 0`);
* `chiP`, `Ttw` (the pairing and the twist `− ⊗ O(−1)` on `K(ℙ²)`, `thm:blpl-H2`);
* `PhiP x = ch Φ⁺(e^{xh})`, `PhiM y = ch Φ⁻(e^{yh})` (`Φ⁺(G) = j_*(p^*G ⊗ O_E(E))`,
  `Φ⁻(G) = j_*p^*G`, `thm:blpl-H2`).

## Main results

* Ring and toric model (`lem:blpl-toric`): `toric_relations`, `intY_numbers`,
  `intXt_numbers` (`∫H⁴ = 3`, `∫c₁⁴ = 192`, `∫H²f² = 2`, `∫f⁴ = 0`, `∫E⁴ = 3`), `mori`,
  `c1Y_eq` (`c₁(Y) = 4H + 2f`, `c₁(Y) − L = L`: `X̃` is Fano of index one, `2H + f` nef),
  `omega_mori`, `c1_eq_one` (`a + 2b = 1` only for `(a, b) = (1, 0)`: `c₁·β = 1` only for
  `β = e`);
* `chLB_eq`, `chLB_mul`, `dual_chLB`, `tdY_eq`, `tdL_eq`, `chiB_chLB` (the master formula
  `χ(O(aH + bf), O(a'H + b'f)) = gchi (a' − a) (b' − b)`,
  `gchi a b = (a + 1)(a + 2b + 2)(a² + 2ab + 3a + 2b + 4)/8`), `gchi_zero`
  (`= χ_X(O(a))`);
* `window_gram`, `window_det`, `orlov_gram`, `serre_twist`, `mutation` (the left
  mutation of `prop:blpl-natural`: `χ(O(−f), ΦO_P(−1)) = 1` and `[ΦO_P(−1)] − [O(−f)] = −[O(−H)]`);
* `lam_gram` (`χ = [[−2, 1, 0], [1, −2, −1], [0, −1, 2]]`), `lam_gram_det` (`det = 8`),
  `lam_gram_ldl` (`G = Lᵀ diag(−2, −3/2, 8/3) L`: `−χ` has signature `(2, 1)`),
  `chi_OP` (`χ(O_P, O_P) = 3`, `χ(O, O_P) = 1`), `lam_orth` (`χ(π^*λᵢ, Eⱼ) = 0` for `j ≤ 3`,
  `χ(Eⱼ, π^*λᵢ) = 0` for `j ≥ 4`), `hassett` (`[[3, 1], [1, 3]]`, `det = 8`);
* `mul_LL_eq_zero_iff` (`Ann(L)` is spanned by `H(4H² − 6Hf + 3f²)`, `2H²f(3f − 2H)`,
  `4H³f²`; `lem:blpl-H0`(1));
* `pline_conic` (`χ(v, Tv) = χ(v, T²v) = 2rc − d²`, `χ(v, v) = 2rc − d² + r²`),
  `pline_exp` (`e^{xh}` lies on the cone);
* the exact inputs of `thm:blpl-H2`: `chi_PhiP` (`χ(Φ⁺e^{ah}, Φ⁺e^{bh}) = (a − b − 2)(a − b − 1)/2`,
  `χ(O(kH), Φ⁺e^{xh}) = 0`, `χ(Φ⁺e^{xh}, O(kH)) = −(x − k − 1)(x − k − 2)/2`),
  `step_chis`, `PhiP_twist` (`Φ⁺(G) ⊗ O(L) = Φ⁻(G(3))`, `Φ⁺(e^{xh})^∨ = −Φ⁻(e^{−xh})`),
  `pline_solve` (`x + x̄ = 0`, `x(x − 1) = 0 ⇒ x = 0`).

## Implementation notes

`PLR` stores the twelve coefficients `c_{ij}` of `Hⁱfʲ`; the multiplication uses `f³ = 0`,
`H⁴ = H³f`, hence `H⁵ = H³f²`, `H⁶ = 0`. Classes of objects enter through their defining
sequences (`ch j_*O_E(D) = ch O(D) − ch O(D − E)`); `ch O_P = [P] − pt/4` on `X` and
`pt_X = H⁴/3`. That these are the classes of the objects, the semiorthogonality of the
decomposition, and the identification of `K_num(A_X)` (Hermite normal form) are not formalized:
the Euler matrices are the numerical shadow of `prop:blpl-natural` and `lem:blpl-alg`. In
`thm:blpl-H2` only the finite identities are formalized (for rational `x`; the classes are
polynomial in `x`): the cone, transport, Stokes and reality arguments are analytic.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`; Conjecture `conj:selection-rule`
* [Orlov, *Projective bundles, monoidal transformations, and derived categories of coherent
  sheaves*]
* [Kuznetsov, *Derived categories of cubic fourfolds*]
-/

@[expose] public section

namespace K3Atoms.BlowupPlane

open Finset

/-- An element `Σ_{i ≤ 3, j ≤ 2} c_{ij} Hⁱfʲ` of `H^•(Bl_P ℙ⁵; ℚ) = ℚ[H, f]/(f³, H³(H − f))`
(`Hⁱfʲ` has degree `i + j`; `H⁴ = H³f`, `H⁵ = H³f²`; the point class is `H³f²`). -/
@[ext] structure PLR where
  c00 : ℚ
  c01 : ℚ
  c02 : ℚ
  c10 : ℚ
  c11 : ℚ
  c12 : ℚ
  c20 : ℚ
  c21 : ℚ
  c22 : ℚ
  c30 : ℚ
  c31 : ℚ
  c32 : ℚ

namespace PLR

instance : Zero PLR := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One PLR := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add PLR := ⟨fun a b ↦ ⟨a.c00 + b.c00, a.c01 + b.c01, a.c02 + b.c02, a.c10 + b.c10,
    a.c11 + b.c11, a.c12 + b.c12, a.c20 + b.c20, a.c21 + b.c21, a.c22 + b.c22, a.c30 + b.c30,
    a.c31 + b.c31, a.c32 + b.c32⟩⟩
instance : Neg PLR := ⟨fun a ↦ ⟨-a.c00, -a.c01, -a.c02, -a.c10, -a.c11, -a.c12, -a.c20, -a.c21,
    -a.c22, -a.c30, -a.c31, -a.c32⟩⟩
instance : Sub PLR := ⟨fun a b ↦ ⟨a.c00 - b.c00, a.c01 - b.c01, a.c02 - b.c02, a.c10 - b.c10,
    a.c11 - b.c11, a.c12 - b.c12, a.c20 - b.c20, a.c21 - b.c21, a.c22 - b.c22, a.c30 - b.c30,
    a.c31 - b.c31, a.c32 - b.c32⟩⟩
instance : NatCast PLR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast PLR := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The product, with `f³ = 0`, `H⁴ = H³f`, `H⁵ = H³f²`, `H⁶ = 0`. -/
instance : Mul PLR := ⟨fun a b ↦
  { c00 := a.c00 * b.c00,
    c01 := a.c00 * b.c01 + a.c01 * b.c00,
    c02 := a.c00 * b.c02 + a.c01 * b.c01 + a.c02 * b.c00,
    c10 := a.c00 * b.c10 + a.c10 * b.c00,
    c11 := a.c00 * b.c11 + a.c01 * b.c10 + a.c10 * b.c01 + a.c11 * b.c00,
    c12 := a.c00 * b.c12 + a.c01 * b.c11 + a.c02 * b.c10 + a.c10 * b.c02 + a.c11 * b.c01 + a.c12 *
      b.c00,
    c20 := a.c00 * b.c20 + a.c10 * b.c10 + a.c20 * b.c00,
    c21 := a.c00 * b.c21 + a.c01 * b.c20 + a.c10 * b.c11 + a.c11 * b.c10 + a.c20 * b.c01 + a.c21 *
      b.c00,
    c22 := a.c00 * b.c22 + a.c01 * b.c21 + a.c02 * b.c20 + a.c10 * b.c12 + a.c11 * b.c11 + a.c12 *
      b.c10 + a.c20 * b.c02 + a.c21 * b.c01 + a.c22 * b.c00,
    c30 := a.c00 * b.c30 + a.c10 * b.c20 + a.c20 * b.c10 + a.c30 * b.c00,
    c31 := a.c00 * b.c31 + a.c01 * b.c30 + a.c10 * b.c21 + a.c10 * b.c30 + a.c11 * b.c20 + a.c20 *
      b.c11 + a.c20 * b.c20 + a.c21 * b.c10 + a.c30 * b.c01 + a.c30 * b.c10 + a.c31 * b.c00,
    c32 := a.c00 * b.c32 + a.c01 * b.c31 + a.c02 * b.c30 + a.c10 * b.c22 + a.c10 * b.c31 + a.c11 *
      b.c21 + a.c11 * b.c30 + a.c12 * b.c20 + a.c20 * b.c12 + a.c20 * b.c21 + a.c20 * b.c30 +
      a.c21 * b.c11 + a.c21 * b.c20 + a.c22 * b.c10 + a.c30 * b.c02 + a.c30 * b.c11 + a.c30 *
      b.c20 + a.c31 * b.c01 + a.c31 * b.c10 + a.c32 * b.c00 }⟩

section Proj
variable (a b : PLR) (n : ℕ) (k : ℤ)

@[simp] theorem zero_c00 : (0 : PLR).c00 = 0 := rfl
@[simp] theorem one_c00 : (1 : PLR).c00 = 1 := rfl
@[simp] theorem add_c00 : (a + b).c00 = a.c00 + b.c00 := rfl
@[simp] theorem neg_c00 : (-a).c00 = -a.c00 := rfl
@[simp] theorem sub_c00 : (a - b).c00 = a.c00 - b.c00 := rfl
@[simp] theorem natCast_c00 : ((n : ℕ) : PLR).c00 = n := rfl
@[simp] theorem intCast_c00 : ((k : ℤ) : PLR).c00 = k := rfl
@[simp] theorem zero_c01 : (0 : PLR).c01 = 0 := rfl
@[simp] theorem one_c01 : (1 : PLR).c01 = 0 := rfl
@[simp] theorem add_c01 : (a + b).c01 = a.c01 + b.c01 := rfl
@[simp] theorem neg_c01 : (-a).c01 = -a.c01 := rfl
@[simp] theorem sub_c01 : (a - b).c01 = a.c01 - b.c01 := rfl
@[simp] theorem natCast_c01 : ((n : ℕ) : PLR).c01 = 0 := rfl
@[simp] theorem intCast_c01 : ((k : ℤ) : PLR).c01 = 0 := rfl
@[simp] theorem zero_c02 : (0 : PLR).c02 = 0 := rfl
@[simp] theorem one_c02 : (1 : PLR).c02 = 0 := rfl
@[simp] theorem add_c02 : (a + b).c02 = a.c02 + b.c02 := rfl
@[simp] theorem neg_c02 : (-a).c02 = -a.c02 := rfl
@[simp] theorem sub_c02 : (a - b).c02 = a.c02 - b.c02 := rfl
@[simp] theorem natCast_c02 : ((n : ℕ) : PLR).c02 = 0 := rfl
@[simp] theorem intCast_c02 : ((k : ℤ) : PLR).c02 = 0 := rfl
@[simp] theorem zero_c10 : (0 : PLR).c10 = 0 := rfl
@[simp] theorem one_c10 : (1 : PLR).c10 = 0 := rfl
@[simp] theorem add_c10 : (a + b).c10 = a.c10 + b.c10 := rfl
@[simp] theorem neg_c10 : (-a).c10 = -a.c10 := rfl
@[simp] theorem sub_c10 : (a - b).c10 = a.c10 - b.c10 := rfl
@[simp] theorem natCast_c10 : ((n : ℕ) : PLR).c10 = 0 := rfl
@[simp] theorem intCast_c10 : ((k : ℤ) : PLR).c10 = 0 := rfl
@[simp] theorem zero_c11 : (0 : PLR).c11 = 0 := rfl
@[simp] theorem one_c11 : (1 : PLR).c11 = 0 := rfl
@[simp] theorem add_c11 : (a + b).c11 = a.c11 + b.c11 := rfl
@[simp] theorem neg_c11 : (-a).c11 = -a.c11 := rfl
@[simp] theorem sub_c11 : (a - b).c11 = a.c11 - b.c11 := rfl
@[simp] theorem natCast_c11 : ((n : ℕ) : PLR).c11 = 0 := rfl
@[simp] theorem intCast_c11 : ((k : ℤ) : PLR).c11 = 0 := rfl
@[simp] theorem zero_c12 : (0 : PLR).c12 = 0 := rfl
@[simp] theorem one_c12 : (1 : PLR).c12 = 0 := rfl
@[simp] theorem add_c12 : (a + b).c12 = a.c12 + b.c12 := rfl
@[simp] theorem neg_c12 : (-a).c12 = -a.c12 := rfl
@[simp] theorem sub_c12 : (a - b).c12 = a.c12 - b.c12 := rfl
@[simp] theorem natCast_c12 : ((n : ℕ) : PLR).c12 = 0 := rfl
@[simp] theorem intCast_c12 : ((k : ℤ) : PLR).c12 = 0 := rfl
@[simp] theorem zero_c20 : (0 : PLR).c20 = 0 := rfl
@[simp] theorem one_c20 : (1 : PLR).c20 = 0 := rfl
@[simp] theorem add_c20 : (a + b).c20 = a.c20 + b.c20 := rfl
@[simp] theorem neg_c20 : (-a).c20 = -a.c20 := rfl
@[simp] theorem sub_c20 : (a - b).c20 = a.c20 - b.c20 := rfl
@[simp] theorem natCast_c20 : ((n : ℕ) : PLR).c20 = 0 := rfl
@[simp] theorem intCast_c20 : ((k : ℤ) : PLR).c20 = 0 := rfl
@[simp] theorem zero_c21 : (0 : PLR).c21 = 0 := rfl
@[simp] theorem one_c21 : (1 : PLR).c21 = 0 := rfl
@[simp] theorem add_c21 : (a + b).c21 = a.c21 + b.c21 := rfl
@[simp] theorem neg_c21 : (-a).c21 = -a.c21 := rfl
@[simp] theorem sub_c21 : (a - b).c21 = a.c21 - b.c21 := rfl
@[simp] theorem natCast_c21 : ((n : ℕ) : PLR).c21 = 0 := rfl
@[simp] theorem intCast_c21 : ((k : ℤ) : PLR).c21 = 0 := rfl
@[simp] theorem zero_c22 : (0 : PLR).c22 = 0 := rfl
@[simp] theorem one_c22 : (1 : PLR).c22 = 0 := rfl
@[simp] theorem add_c22 : (a + b).c22 = a.c22 + b.c22 := rfl
@[simp] theorem neg_c22 : (-a).c22 = -a.c22 := rfl
@[simp] theorem sub_c22 : (a - b).c22 = a.c22 - b.c22 := rfl
@[simp] theorem natCast_c22 : ((n : ℕ) : PLR).c22 = 0 := rfl
@[simp] theorem intCast_c22 : ((k : ℤ) : PLR).c22 = 0 := rfl
@[simp] theorem zero_c30 : (0 : PLR).c30 = 0 := rfl
@[simp] theorem one_c30 : (1 : PLR).c30 = 0 := rfl
@[simp] theorem add_c30 : (a + b).c30 = a.c30 + b.c30 := rfl
@[simp] theorem neg_c30 : (-a).c30 = -a.c30 := rfl
@[simp] theorem sub_c30 : (a - b).c30 = a.c30 - b.c30 := rfl
@[simp] theorem natCast_c30 : ((n : ℕ) : PLR).c30 = 0 := rfl
@[simp] theorem intCast_c30 : ((k : ℤ) : PLR).c30 = 0 := rfl
@[simp] theorem zero_c31 : (0 : PLR).c31 = 0 := rfl
@[simp] theorem one_c31 : (1 : PLR).c31 = 0 := rfl
@[simp] theorem add_c31 : (a + b).c31 = a.c31 + b.c31 := rfl
@[simp] theorem neg_c31 : (-a).c31 = -a.c31 := rfl
@[simp] theorem sub_c31 : (a - b).c31 = a.c31 - b.c31 := rfl
@[simp] theorem natCast_c31 : ((n : ℕ) : PLR).c31 = 0 := rfl
@[simp] theorem intCast_c31 : ((k : ℤ) : PLR).c31 = 0 := rfl
@[simp] theorem zero_c32 : (0 : PLR).c32 = 0 := rfl
@[simp] theorem one_c32 : (1 : PLR).c32 = 0 := rfl
@[simp] theorem add_c32 : (a + b).c32 = a.c32 + b.c32 := rfl
@[simp] theorem neg_c32 : (-a).c32 = -a.c32 := rfl
@[simp] theorem sub_c32 : (a - b).c32 = a.c32 - b.c32 := rfl
@[simp] theorem natCast_c32 : ((n : ℕ) : PLR).c32 = 0 := rfl
@[simp] theorem intCast_c32 : ((k : ℤ) : PLR).c32 = 0 := rfl
@[simp] theorem mul_c00 : (a * b).c00 =
    a.c00 * b.c00 := rfl
@[simp] theorem mul_c01 : (a * b).c01 =
    a.c00 * b.c01 + a.c01 * b.c00 := rfl
@[simp] theorem mul_c02 : (a * b).c02 =
    a.c00 * b.c02 + a.c01 * b.c01 + a.c02 * b.c00 := rfl
@[simp] theorem mul_c10 : (a * b).c10 =
    a.c00 * b.c10 + a.c10 * b.c00 := rfl
@[simp] theorem mul_c11 : (a * b).c11 =
    a.c00 * b.c11 + a.c01 * b.c10 + a.c10 * b.c01 + a.c11 * b.c00 := rfl
@[simp] theorem mul_c12 : (a * b).c12 =
    a.c00 * b.c12 + a.c01 * b.c11 + a.c02 * b.c10 + a.c10 * b.c02 + a.c11 * b.c01 + a.c12 * b.c00
      := rfl
@[simp] theorem mul_c20 : (a * b).c20 =
    a.c00 * b.c20 + a.c10 * b.c10 + a.c20 * b.c00 := rfl
@[simp] theorem mul_c21 : (a * b).c21 =
    a.c00 * b.c21 + a.c01 * b.c20 + a.c10 * b.c11 + a.c11 * b.c10 + a.c20 * b.c01 + a.c21 * b.c00
      := rfl
@[simp] theorem mul_c22 : (a * b).c22 =
    a.c00 * b.c22 + a.c01 * b.c21 + a.c02 * b.c20 + a.c10 * b.c12 + a.c11 * b.c11 + a.c12 * b.c10
      + a.c20 * b.c02 + a.c21 * b.c01 + a.c22 * b.c00 := rfl
@[simp] theorem mul_c30 : (a * b).c30 =
    a.c00 * b.c30 + a.c10 * b.c20 + a.c20 * b.c10 + a.c30 * b.c00 := rfl
@[simp] theorem mul_c31 : (a * b).c31 =
    a.c00 * b.c31 + a.c01 * b.c30 + a.c10 * b.c21 + a.c10 * b.c30 + a.c11 * b.c20 + a.c20 * b.c11
      + a.c20 * b.c20 + a.c21 * b.c10 + a.c30 * b.c01 + a.c30 * b.c10 + a.c31 * b.c00 := rfl
@[simp] theorem mul_c32 : (a * b).c32 =
    a.c00 * b.c32 + a.c01 * b.c31 + a.c02 * b.c30 + a.c10 * b.c22 + a.c10 * b.c31 + a.c11 * b.c21
      + a.c11 * b.c30 + a.c12 * b.c20 + a.c20 * b.c12 + a.c20 * b.c21 + a.c20 * b.c30 + a.c21 *
      b.c11 + a.c21 * b.c20 + a.c22 * b.c10 + a.c30 * b.c02 + a.c30 * b.c11 + a.c30 * b.c20 +
      a.c31 * b.c01 + a.c31 * b.c10 + a.c32 * b.c00 := rfl

end Proj

protected theorem add_assoc' (a b c : PLR) : a + b + c = a + (b + c) := by
  ext <;> simp <;> ring
protected theorem add_comm' (a b : PLR) : a + b = b + a := by ext <;> simp <;> ring
set_option maxHeartbeats 1000000 in
protected theorem mul_assoc' (a b c : PLR) : a * b * c = a * (b * c) := by
  ext <;> simp <;> ring
protected theorem left_distrib' (a b c : PLR) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> ring
protected theorem right_distrib' (a b c : PLR) : (a + b) * c = a * c + b * c := by
  ext <;> simp <;> ring
protected theorem mul_comm' (a b : PLR) : a * b = b * a := by ext <;> simp <;> ring
protected theorem one_mul' (a : PLR) : 1 * a = a := by ext <;> simp
protected theorem mul_one' (a : PLR) : a * 1 = a := by ext <;> simp
protected theorem zero_mul' (a : PLR) : 0 * a = 0 := by ext <;> simp
protected theorem mul_zero' (a : PLR) : a * 0 = 0 := by ext <;> simp
protected theorem sub_eq_add_neg' (a b : PLR) : a - b = a + -b := by ext <;> simp <;> ring

instance : CommRing PLR where
  add_assoc := PLR.add_assoc'
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm := PLR.add_comm'
  mul_assoc := PLR.mul_assoc'
  one_mul := PLR.one_mul'
  mul_one := PLR.mul_one'
  zero_mul := PLR.zero_mul'
  mul_zero := PLR.mul_zero'
  left_distrib := PLR.left_distrib'
  right_distrib := PLR.right_distrib'
  mul_comm := PLR.mul_comm'
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  npow := npowRec
  sub_eq_add_neg := PLR.sub_eq_add_neg'
  neg_add_cancel _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

/-- The constant `c`. -/
def cst (c : ℚ) : PLR := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The hyperplane class `H`. -/
def HH : PLR := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- `f = H − E`, the pull-back of `O_{ℙ²}(1)` under the projection from `P`. -/
def ff : PLR := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The exceptional divisor `E = H − f`. -/
def EE : PLR := HH - ff
/-- `L = 3H − E = 2H + f`, the class of `X̃ ⊂ Y`; also `c₁(X̃) = L|_X̃`. -/
def LL : PLR := cst 2 * HH + ff

@[simp] theorem cst_c00 (c : ℚ) : (cst c).c00 = c := rfl
@[simp] theorem cst_c01 (c : ℚ) : (cst c).c01 = 0 := rfl
@[simp] theorem cst_c02 (c : ℚ) : (cst c).c02 = 0 := rfl
@[simp] theorem cst_c10 (c : ℚ) : (cst c).c10 = 0 := rfl
@[simp] theorem cst_c11 (c : ℚ) : (cst c).c11 = 0 := rfl
@[simp] theorem cst_c12 (c : ℚ) : (cst c).c12 = 0 := rfl
@[simp] theorem cst_c20 (c : ℚ) : (cst c).c20 = 0 := rfl
@[simp] theorem cst_c21 (c : ℚ) : (cst c).c21 = 0 := rfl
@[simp] theorem cst_c22 (c : ℚ) : (cst c).c22 = 0 := rfl
@[simp] theorem cst_c30 (c : ℚ) : (cst c).c30 = 0 := rfl
@[simp] theorem cst_c31 (c : ℚ) : (cst c).c31 = 0 := rfl
@[simp] theorem cst_c32 (c : ℚ) : (cst c).c32 = 0 := rfl
theorem cst_mul (c : ℚ) (a : PLR) :
    cst c * a = ⟨c * a.c00, c * a.c01, c * a.c02, c * a.c10, c * a.c11, c * a.c12, c * a.c20, c *
      a.c21, c * a.c22, c * a.c30, c * a.c31, c * a.c32⟩ := by
  ext <;> simp [cst]

end PLR


open PLR

/-- `∫_Y`: the coefficient of the point class `H³f²`. -/
def intY (a : PLR) : ℚ := a.c32

/-- `∫_X̃ a = ∫_Y L · a`. -/
def intXt (a : PLR) : ℚ := intY (LL * a)

/-! ### The ring and the toric model (`lem:blpl-toric`) -/

/-- **`f³ = 0` and `H³(H − f) = 0` in `H^•(Y)`.** -/
theorem toric_relations : ff ^ 3 = 0 ∧ HH ^ 3 * (HH - ff) = 0 := by
  constructor <;> ext <;> simp [pow_succ, HH, ff]

/-- **`∫_Y H³f² = ∫_Y H⁴f = ∫_Y H⁵ = 1`.** -/
theorem intY_numbers :
    intY (HH ^ 3 * ff ^ 2) = 1 ∧ intY (HH ^ 4 * ff) = 1 ∧ intY (HH ^ 5) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [intY, pow_succ, HH, ff]

/-- **`∫_X̃ H⁴ = 3`, `∫_X̃ c₁⁴ = 192`, `∫_X̃ H²f² = 2`, `∫_X̃ f⁴ = 0`, `∫_X̃ E⁴ = 3`**. -/
theorem intXt_numbers : intXt (HH ^ 4) = 3 ∧ intXt (LL ^ 4) = 192 ∧
    intXt (HH ^ 2 * ff ^ 2) = 2 ∧ intXt (ff ^ 4) = 0 ∧ intXt (EE ^ 4) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [intXt, intY, pow_succ, LL, EE, HH, ff, cst]

/-- The class `e = H³f − H²f²` of a fibre of `E ∩ X̃ → P` (a line in a fibre `ℙ²` of `E → P`) and
the class `ℓ' = H²f²` of a line in a fibre `ℙ³` of `Y → ℙ²`. -/
def curveE : PLR := HH ^ 3 * ff - HH ^ 2 * ff ^ 2
def curveL : PLR := HH ^ 2 * ff ^ 2

/-- **Mori-cone numbers:** `(H, f, E, c₁)·e = (0, 1, −1, 1)` and
`(H, f, E, c₁)·ℓ' = (1, 0, 1, 2)`. -/
theorem mori :
    (intY (HH * curveE), intY (ff * curveE), intY (EE * curveE), intY (LL * curveE)) =
      (0, 1, -1, 1) ∧
    (intY (HH * curveL), intY (ff * curveL), intY (EE * curveL), intY (LL * curveL)) =
      (1, 0, 1, 2) := by
  constructor <;> norm_num [intY, curveE, curveL, pow_succ, LL, EE, HH, ff, cst]

/-- **`c₁(Y) = 3H + 3f + E = 4H + 2f` and `c₁(Y) − L = 2H + f = L`:** `c₁(X̃) = L|_X̃`, and
`c₁(Y) − L` is nef (`L·e = 1`, `L·ℓ' = 2` by `mori`). -/
theorem c1Y_eq : cst 3 * HH + cst 3 * ff + EE = cst 4 * HH + cst 2 * ff ∧
    cst 4 * HH + cst 2 * ff - LL = LL := by
  constructor <;> ext <;> simp [HH, ff, EE, LL, cst] <;> norm_num

/-- **`ω = H − sE` has `ω·e = s`, `ω·ℓ' = 1 − s`.** -/
theorem omega_mori (s : ℚ) :
    intY ((HH - cst s * EE) * curveE) = s ∧ intY ((HH - cst s * EE) * curveL) = 1 - s := by
  constructor
  · simp [intY, curveE, pow_succ, EE, HH, ff, cst]; ring
  · simp [intY, curveL, pow_succ, EE, HH, ff, cst]

/-- **`c₁·(ae + bℓ') = a + 2b = 1` only for `(a, b) = (1, 0)`**. -/
theorem c1_eq_one (a b : ℕ) (h : a + 2 * b = 1) : a = 1 ∧ b = 0 := by omega

/-! ### Exponentials and Todd classes -/

/-- `f(D) = Σ_{k ≤ 5} f_k D^k` (enough: `D^6 = 0` if `D` has no constant term). -/
def ser (f : ℕ → ℚ) (D : PLR) : PLR := ∑ k ∈ range 6, cst (f k) * D ^ k

/-- `ch O(aH + bf) = e^{aH + bf}`. -/
def chLB (a b : ℚ) : PLR := ser BlowupPoint.expS (cst a * HH + cst b * ff)

/-- **`e^{aH + bf}` in coordinates.** -/
theorem chLB_eq (a b : ℚ) : chLB a b = ⟨1, b, b ^ 2 / 2, a, a * b, a * b ^ 2 / 2, a ^ 2 / 2,
    a ^ 2 * b / 2, a ^ 2 * b ^ 2 / 4, a ^ 3 / 6, a ^ 3 * (a + 4 * b) / 24,
    a ^ 3 * (a ^ 2 + 5 * a * b + 10 * b ^ 2) / 120⟩ := by
  ext <;> simp [chLB, ser, sum_range_succ, pow_succ, HH, ff, cst, BlowupPoint.expS,
    Nat.factorial] <;> ring

/-- **`e^D e^{D'} = e^{D + D'}`.** -/
theorem chLB_mul (a b a' b' : ℚ) : chLB a b * chLB a' b' = chLB (a + a') (b + b') := by
  simp only [chLB_eq]; ext <;> simp <;> ring

theorem chLB_zero : chLB 0 0 = 1 := by rw [chLB_eq]; ext <;> simp

/-- The toric Todd class `td(Y) = (H/(1 − e^{−H}))³ (f/(1 − e^{−f}))³ E/(1 − e^{−E})`. -/
def tdY : PLR :=
  ser KrzSelection.toddSeries HH ^ 3 * ser KrzSelection.toddSeries ff ^ 3 *
    ser KrzSelection.toddSeries EE

/-- `td(Y) (1 − e^{−L})`: the integrand of HRR on `X̃`, pushed to `Y`. -/
def tdL : PLR := tdY * (1 - ser BlowupPoint.expS (-LL))

theorem todd_HH : ser KrzSelection.toddSeries HH =
    ⟨1, 0, 0, 1 / 2, 0, 0, 1 / 12, 0, 0, 0, -1 / 720, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, HH, cst, KrzSelection.toddSeries]

theorem todd_ff : ser KrzSelection.toddSeries ff =
    ⟨1, 1 / 2, 1 / 12, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, ff, cst, KrzSelection.toddSeries]

theorem todd_EE : ser KrzSelection.toddSeries EE =
    ⟨1, -1 / 2, 1 / 12, 1 / 2, -1 / 6, 0, 1 / 12, 0, -1 / 120, 0, 1 / 240, 0⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, EE, HH, ff, cst, KrzSelection.toddSeries] <;>
    norm_num

theorem exp_negLL : ser BlowupPoint.expS (-LL) =
    ⟨1, -1, 1 / 2, -2, 2, -1, 2, -2, 1, -4 / 3, 2, -8 / 5⟩ := by
  ext <;> simp [ser, sum_range_succ, pow_succ, LL, HH, ff, cst, BlowupPoint.expS,
    Nat.factorial] <;> norm_num

/-- **The Todd class of `Y`** (`∫_Y td(Y) = 1`). -/
theorem tdY_eq :
    tdY = ⟨1, 1, 1 / 3, 2, 25 / 12, 3 / 4, 11 / 6, 2, 47 / 60, 1, 3 / 2, 1⟩ := by
  rw [tdY, todd_HH, todd_ff, todd_EE]
  ext <;> simp [pow_succ] <;> norm_num

theorem tdL_eq : tdL = ⟨0, 1, 1 / 2, 2, 2, 3 / 4, 2, 2, 3 / 4, 1, 3 / 2, 1⟩ := by
  rw [tdL, tdY_eq, exp_negLL]
  ext <;> simp <;> norm_num

/-- `ch(F^∨)`: `(−1)^{deg}` on each graded piece. -/
def dual (a : PLR) : PLR :=
  ⟨a.c00, -a.c01, a.c02, -a.c10, a.c11, -a.c12, a.c20, -a.c21, a.c22, -a.c30, a.c31, -a.c32⟩

theorem dual_chLB (a b : ℚ) : dual (chLB a b) = chLB (-a) (-b) := by
  simp only [chLB_eq, dual]; ext <;> simp only <;> ring

/-- HRR on `X̃`: `χ(α, β) = ∫_X̃ α^∨ β td(X̃) = ∫_Y α^∨ β td(Y)(1 − e^{−L})`. -/
def chiB (a b : PLR) : ℚ := intY (dual a * b * tdL)

/-! ### Bilinearity -/

@[simp] theorem dual_add (a b : PLR) : dual (a + b) = dual a + dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_sub (a b : PLR) : dual (a - b) = dual a - dual b := by
  ext <;> simp [dual] <;> ring
@[simp] theorem dual_cst_mul (c : ℚ) (a : PLR) : dual (cst c * a) = cst c * dual a := by
  ext <;> simp [dual]

@[simp] theorem chiB_add_left (a b y : PLR) : chiB (a + b) y = chiB a y + chiB b y := by
  simp only [chiB, dual_add, add_mul, intY, add_c32]
@[simp] theorem chiB_add_right (a b y : PLR) : chiB y (a + b) = chiB y a + chiB y b := by
  simp only [chiB, mul_add, add_mul, intY, add_c32]
@[simp] theorem chiB_sub_left (a b y : PLR) : chiB (a - b) y = chiB a y - chiB b y := by
  simp only [chiB, dual_sub, sub_mul, intY, sub_c32]
@[simp] theorem chiB_sub_right (a b y : PLR) : chiB y (a - b) = chiB y a - chiB y b := by
  simp only [chiB, mul_sub, sub_mul, intY, sub_c32]
@[simp] theorem chiB_cst_mul_left (c : ℚ) (a y : PLR) : chiB (cst c * a) y = c * chiB a y := by
  simp only [chiB, dual_cst_mul, intY]
  rw [show cst c * dual a * y * tdL = cst c * (dual a * y * tdL) by ring, cst_mul]
@[simp] theorem chiB_cst_mul_right (c : ℚ) (a y : PLR) : chiB y (cst c * a) = c * chiB y a := by
  simp only [chiB, intY]
  rw [show dual y * (cst c * a) * tdL = cst c * (dual y * a * tdL) by ring, cst_mul]

/-! ### The master formula -/

/-- `χ_X̃(O(aH + bf)) = (a + 1)(a + 2b + 2)(a² + 2ab + 3a + 2b + 4)/8`. -/
def gchi (a b : ℚ) : ℚ := (a + 1) * (a + 2 * b + 2) * (a ^ 2 + 2 * a * b + 3 * a + 2 * b + 4) / 8

/-- **The master formula:** `χ_X̃(O(aH + bf), O(a'H + b'f)) = gchi (a' − a) (b' − b)`, by HRR
on `Y`. -/
@[simp] theorem chiB_chLB (a b a' b' : ℚ) :
    chiB (chLB a b) (chLB a' b') = gchi (a' - a) (b' - b) := by
  simp only [chiB, intY, tdL_eq, chLB_eq, dual, gchi]
  simp
  ring

/-- **`χ_X̃(O(aH)) = χ_X(O(a))`** (`K3Atoms.BlowupPoint.Pchi`), and `χ(O) = 1`. -/
theorem gchi_zero (a : ℚ) : gchi a 0 = BlowupPoint.Pchi a ∧ chiB 1 1 = 1 := by
  refine ⟨by simp only [gchi, BlowupPoint.Pchi]; ring, ?_⟩
  rw [← chLB_zero, chiB_chLB]; norm_num [gchi]

/-! ### The exceptional collections (`prop:blpl-natural`) -/

/-- `ch j_*O_E(pH + qf) = e^{pH + qf} − e^{(p − 1)H + (q + 1)f}`, from
`0 → O(D − E) → O(D) → j_*O_E(D) → 0` (`E = H − f`). -/
def jE (p q : ℚ) : PLR := chLB p q - chLB (p - 1) (q + 1)

/-- `ch Φ(O_P(k)) = ch j_*(p^*O_P(k) ⊗ O_E(E)) = ch j_*O_E((k + 1)H − f)`. -/
def Phi (k : ℚ) : PLR := jE (k + 1) (-1)

/-- The Euler matrix `(χ(Eᵢ, Eⱼ))ᵢⱼ` of a sequence of classes. -/
def euler {n : ℕ} (c : Fin n → PLR) : Matrix (Fin n) (Fin n) ℚ := fun i j ↦ chiB (c i) (c j)

/-- The six exceptional objects of `prop:blpl-natural`:
`O(−H), O(−f), j_*O_E(E), O, O(f), O(H)`. -/
def window : Fin 6 → PLR := ![chLB (-1) 0, chLB 0 (-1), Phi 0, chLB 0 0, chLB 0 1, chLB 1 0]

/-- **The Gram matrix of `prop:blpl-natural`.** -/
theorem window_gram : euler window = !![1, 1, 0, 6, 15, 21; 0, 1, 3, 3, 6, 15;
    0, 0, 1, -1, -3, -3; 0, 0, 0, 1, 3, 6; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [euler, window, Phi, jE, gchi] <;> norm_num

/-- **The Gram matrix is upper unitriangular, of determinant `1`**. -/
theorem window_det : (euler window).det = 1 := by
  rw [window_gram, Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_succ]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

/-- Orlov's collection `ΦO_P(−1), ΦO_P, ΦO_P(1), O, O(H), O(2H)`. -/
def orlov : Fin 6 → PLR := ![Phi (-1), Phi 0, Phi 1, chLB 0 0, chLB 1 0, chLB 2 0]

/-- **The Orlov Gram matrix.** -/
theorem orlov_gram : euler orlov = !![1, 3, 6, -3, -6, -10; 0, 1, 3, -1, -3, -6;
    0, 0, 1, 0, -1, -3; 0, 0, 0, 1, 6, 21; 0, 0, 0, 0, 1, 6; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [euler, orlov, Phi, jE, gchi] <;> norm_num

/-- **`O(2H) ⊗ ω_X̃ = O(−f)`**, `ω_X̃ = O(−2H − f)`. -/
theorem serre_twist : chLB 2 0 * chLB (-2) (-1) = chLB 0 (-1) := by
  rw [chLB_mul]; norm_num

/-- **The mutation of `prop:blpl-natural`:** `χ(O(−f), ΦO_P(−1)) = 1` and
`[ΦO_P(−1)] − [O(−f)] = −[O(−H)]`, the class of `L_{O(−f)}ΦO_P(−1) = O(−H)[1]`. -/
theorem mutation : chiB (chLB 0 (-1)) (Phi (-1)) = 1 ∧
    Phi (-1) - chLB 0 (-1) = -chLB (-1) 0 := by
  constructor
  · simp [Phi, jE, gchi]; norm_num
  · simp only [Phi, jE]; norm_num

/-! ### `K_num(A_X)` (`lem:blpl-alg`) -/

/-- `π^*` of the class `Σ vₖ O(k)` of `X`. -/
def pv (v : Fin 5 → ℚ) : PLR := ∑ k : Fin 5, cst (v k) * chLB k 0

/-- `π^*[P] = −H² + 2Hf − f²` in `H⁴_amb`. -/
def classP : PLR := -HH ^ 2 + cst 2 * HH * ff - ff ^ 2

/-- `ch π^*O_P = π^*[P] − pt/4`, with `pt_X = H⁴/3`. -/
def chOP : PLR := classP - cst (1 / 4) * (cst (1 / 3) * HH ^ 4)

/-- `λ₁ = −19/3 O + 5 O(1) − 2 O(2) + 1/3 O(3)` (`= v₁/3`): the paper's `λ′₁`, which is the
BLMS `λ₂`. -/
def lam1 : PLR := cst (1 / 3) * pv BlowupPoint.v1
/-- `λ₂ = Ψλ₁ = 3 O − 19/3 O(1) + 5 O(2) − 2 O(3) + 1/3 O(4)` (`= Ψv₁/3`): the paper's `λ′₂`,
which is `−λ₁ − λ₂` in the BLMS basis. -/
def lam2 : PLR := cst (1 / 3) * pv BlowupPoint.w1
/-- `λ₃ = [O_P] − [O] = −[I_P]`. -/
def lam3 : PLR := chOP - chLB 0 0

/-- **`χ(O_P, O_P) = 3`, `χ(O, O_P) = 1`.** -/
theorem chi_OP : chiB chOP chOP = 3 ∧ chiB 1 chOP = 1 := by
  constructor <;> norm_num [chiB, intY, tdL_eq, dual, chOP, classP, pow_succ, HH, ff, cst]

/-- **`χ(O(aH + bf), O_P) = (a² + 2ab − 3a − 2b² + 2)/2`.** -/
@[simp] theorem chiB_chLB_OP (a b : ℚ) :
    chiB (chLB a b) chOP = (a ^ 2 + 2 * a * b - 3 * a - 2 * b ^ 2 + 2) / 2 := by
  simp [chiB, intY, tdL_eq, dual, chOP, classP, chLB_eq, pow_succ, HH, ff, cst]; ring

/-- **`χ(O_P, O(aH + bf)) = (a² + 2ab + 3a − 2b² + 2)/2`.** -/
@[simp] theorem chiB_OP_chLB (a b : ℚ) :
    chiB chOP (chLB a b) = (a ^ 2 + 2 * a * b + 3 * a - 2 * b ^ 2 + 2) / 2 := by
  simp [chiB, intY, tdL_eq, dual, chOP, classP, chLB_eq, pow_succ, HH, ff, cst]; ring

/-- The three classes `π^*λᵢ`. -/
def lams : Fin 3 → PLR := ![lam1, lam2, lam3]

/-- **The `χ`-Gram matrix of `K_num(A_X)`** (`lem:blpl-alg`). -/
theorem lam_gram : euler lams = !![-2, 1, 0; 1, -2, -1; 0, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euler, lams, lam1, lam2, lam3, pv, BlowupPoint.v1, BlowupPoint.w1, Fin.sum_univ_five,
      chi_OP, gchi] <;> norm_num

/-- **`det = 8`**. -/
theorem lam_gram_det : (euler lams).det = 8 := by
  rw [lam_gram, Matrix.det_fin_three]; norm_num

/-- **`G = Lᵀ D L`** with `L` unit upper triangular and `D = diag(−2, −3/2, 8/3)`: `χ` has
inertia `(1, 2)` and the Mukai form `−χ` signature `(2, 1)`. -/
theorem lam_gram_ldl :
    euler lams = (!![1, -1 / 2, 0; 0, 1, 2 / 3; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ).transpose *
      Matrix.diagonal ![-2, -3 / 2, 8 / 3] * !![1, -1 / 2, 0; 0, 1, 2 / 3; 0, 0, 1] := by
  rw [lam_gram]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> norm_num

/-- **The classes `π^*λᵢ` lie in `π^*A_X`:** `χ(π^*λᵢ, Eⱼ) = 0` for the three objects left of
`π^*A_X` in `prop:blpl-natural`, and `χ(Eⱼ, π^*λᵢ) = 0` for the three on its right. -/
theorem lam_orth (i : Fin 3) (j : Fin 3) :
    chiB (lams i) (window (Fin.castAdd 3 j)) = 0 ∧
      chiB (window (Fin.natAdd 3 j)) (lams i) = 0 := by
  fin_cases i <;> fin_cases j <;> constructor <;>
    simp [lams, window, lam1, lam2, lam3, Phi, jE, pv, BlowupPoint.v1, BlowupPoint.w1,
      Fin.sum_univ_five, gchi] <;> norm_num

/-- **The lattice `⟨h², [P]⟩`:** `∫_X̃ (π^*h²)² = 3`, `∫_X̃ π^*h²·π^*[P] = 1`,
`∫_X̃ (π^*[P])² = 3`; the Gram matrix `[[3, 1], [1, 3]]` has determinant `8`. -/
theorem hassett : intXt (HH ^ 2 * HH ^ 2) = 3 ∧ intXt (HH ^ 2 * classP) = 1 ∧
    intXt (classP * classP) = 3 ∧ (!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ).det = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [intXt, intY, pow_succ, LL, HH, ff, cst]
  · norm_num [intXt, intY, classP, pow_succ, LL, HH, ff, cst]
  · norm_num [intXt, intY, classP, pow_succ, LL, HH, ff, cst]
  · rw [Matrix.det_fin_two_of]; norm_num

/-! ### `Ann(L)` (`lem:blpl-H0`(1)) -/

/-- The symbols at `y = 0` of `n`, `ϑ₁n`, `ϑ₁²n`: `H(4H² − 6Hf + 3f²)`, `2H²f(3f − 2H)`,
`4H³f²`. -/
def annL0 : PLR := HH * (cst 4 * HH ^ 2 - cst 6 * HH * ff + cst 3 * ff ^ 2)
def annL1 : PLR := cst 2 * HH ^ 2 * ff * (cst 3 * ff - cst 2 * HH)
def annL2 : PLR := cst 4 * (HH ^ 3 * ff ^ 2)

/-- **`L · a = 0` iff `a ∈ span(annL0, annL1, annL2)`:** `Ann(L) ⊂ H^•(Y)` has dimension `3`
(`dim L · H^•(Y) = 9`). -/
theorem mul_LL_eq_zero_iff (a : PLR) :
    LL * a = 0 ↔ ∃ u v w : ℚ, a = cst u * annL0 + cst v * annL1 + cst w * annL2 := by
  constructor
  · intro h
    have e := fun (g : PLR → ℚ) ↦ congrArg g h
    have h1 := e PLR.c00; have h2 := e PLR.c01; have h3 := e PLR.c02; have h4 := e PLR.c10
    have h5 := e PLR.c11; have h6 := e PLR.c12; have h7 := e PLR.c20; have h8 := e PLR.c21
    have h9 := e PLR.c22; have h10 := e PLR.c30; have h11 := e PLR.c31; have h12 := e PLR.c32
    simp [LL, cst, HH, ff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    refine ⟨a.c30 / 4, -a.c31 / 4, a.c32 / 4, ?_⟩
    ext <;> simp [annL0, annL1, annL2, cst, pow_succ, HH, ff] <;> linarith
  · rintro ⟨u, v, w, rfl⟩
    ext <;> simp [annL0, annL1, annL2, LL, cst, pow_succ, HH, ff] <;> ring

/-! ### The P-lines in `K(ℙ²)` (`thm:blpl-H2`) -/

/-- `χ_{ℙ²}(v, w)` for `v = r + dh + ch²` (`ch` coordinates, `h³ = 0`):
the `h²`-coefficient of `v^∨ w (1 + 3h/2 + h²)`. -/
def chiP (v w : ℚ × ℚ × ℚ) : ℚ :=
  v.1 * w.1 + 3 / 2 * (v.1 * w.2.1 - v.2.1 * w.1) + (v.1 * w.2.2 - v.2.1 * w.2.1 + v.2.2 * w.1)

/-- `T v = v · e^{−h}`. -/
def Ttw (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := (v.1, v.2.1 - v.1, v.2.2 - v.2.1 + v.1 / 2)

/-- **The P-line conic**: `χ(v, Tv) = χ(v, T²v) = 2rc − d²` and
`χ(v, v) = 2rc − d² + r²`. -/
theorem pline_conic (r d c : ℚ) :
    chiP (r, d, c) (Ttw (r, d, c)) = 2 * r * c - d ^ 2 ∧
    chiP (r, d, c) (Ttw (Ttw (r, d, c))) = 2 * r * c - d ^ 2 ∧
    chiP (r, d, c) (r, d, c) = 2 * r * c - d ^ 2 + r ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [chiP, Ttw] <;> ring

/-- **`e^{xh} = (1, x, x²/2)` lies on the cone `d² = 2rc`.** -/
theorem pline_exp (x : ℚ) : 2 * 1 * (x ^ 2 / 2) - x ^ 2 = 0 := by ring

/-! ### `Φ⁺K(P)` and the proof of (H2) (`thm:blpl-H2`) -/

/-- `ch Φ⁺(G)` for `ch G = e^{xh}`, `Φ⁺(G) = j_*(p^*G ⊗ O_E(E))`:
`e^{xH}(e^E − 1) = e^{(x+1)H − f} − e^{xH}` (`H|_E = p^*h`). -/
def PhiP (x : ℚ) : PLR := chLB (x + 1) (-1) - chLB x 0

/-- `ch Φ⁻(G)` for `ch G = e^{yh}`, `Φ⁻(G) = j_*p^*G`:
`e^{yH}(1 − e^{−E}) = e^{yH} − e^{(y−1)H + f}`. -/
def PhiM (y : ℚ) : PLR := chLB y 0 - chLB (y - 1) 1

theorem PhiP_eq_Phi (k : ℚ) : PhiP k = Phi k := by simp [PhiP, Phi, jE]

/-- **Pairings on `Φ⁺K(P)`**: `χ(Φ⁺e^{ah}, Φ⁺e^{bh}) = (a − b − 2)(a − b − 1)/2`
(`= χ_P(e^{ah}, e^{bh})`), `χ(O(kH), Φ⁺e^{xh}) = 0`,
`χ(Φ⁺e^{xh}, O(kH)) = −(x − k − 1)(x − k − 2)/2`. -/
theorem chi_PhiP (a b k x : ℚ) :
    chiB (PhiP a) (PhiP b) = (a - b - 2) * (a - b - 1) / 2 ∧ chiB (chLB k 0) (PhiP x) = 0 ∧
      chiB (PhiP x) (chLB k 0) = -((x - k - 1) * (x - k - 2)) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PhiP, chiB_sub_left, chiB_sub_right, chiB_chLB, gchi] <;> ring

/-- **The inputs of Steps 3 and 4:** `χ(Φ⁺e^{xh}, O(−H)) = −x(x − 1)/2`, so it vanishes iff
`x(x − 1) = 0`; `χ(Φ⁺O_P, O(−H)) = 0`, `χ(Φ⁺O_P(−1), O(−H)) = −1`, `χ(O(−H), O(−H)) = 1`. -/
theorem step_chis (x : ℚ) : chiB (PhiP x) (chLB (-1) 0) = -(x * (x - 1)) / 2 ∧
    chiB (PhiP 0) (chLB (-1) 0) = 0 ∧ chiB (PhiP (-1)) (chLB (-1) 0) = -1 ∧
    chiB (chLB (-1) 0) (chLB (-1) 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PhiP, chiB_sub_left, chiB_chLB, gchi] <;> ring

/-- **Twists**: `Φ⁺(G) ⊗ O(L) = Φ⁻(G(3))` (`(E + L)|_E = 3h`) and
`Φ⁺(e^{xh})^∨ = −Φ⁻(e^{−xh})`, as classes (polynomial in `x`). -/
theorem PhiP_twist (x : ℚ) : PhiP x * chLB 2 1 = PhiM (x + 3) ∧ dual (PhiP x) = -PhiM (-x) := by
  constructor
  · simp only [PhiP, PhiM, sub_mul, chLB_mul]; ring_nf
  · simp only [PhiP, PhiM, dual_sub, dual_chLB]; ring_nf

/-- **The final solve**: `x + x̄ = 0` and `x(x − 1) = 0` force `x = 0`. -/
theorem pline_solve {x : ℂ} (h1 : x + (starRingEnd ℂ) x = 0) (h2 : x * (x - 1) = 0) : x = 0 := by
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · have hx : x = 1 := by linear_combination h
    rw [hx, map_one] at h1
    norm_num at h1

end K3Atoms.BlowupPlane
