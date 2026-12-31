/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupAlgebraCert
public import CubicBlowupAtoms.BlowupPointODE

/-!
# The point blow-up of a cubic fourfold: certificates for the `𝒟`-module of `𝓛_s`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`lem:blp-H0`(1), and Appendix `subsec:suppA-algebra`: the exact identities in the ring of
differential operators `D = ℚ[y, s]⟨θ_y, θ_s⟩` on which the construction of the order-`8` operator
`𝓛_s = Σ_k p_k(y, s) θ_y^k` rests, as identities of symbols (`CubicBlowupAtoms.BlowupAlgebraCert`):
on a monomial `y^a s^b` an operator acts by multiplication by its symbol, and a certificate
`d · T = Σ_k C_k ∘ G_k` is an identity of polynomials in `(y, s, a, b)`.

The GKZ operators are `P₁ = θ_y⁵ − y(θ_y + 2θ_s + 1)(θ_y − θ_s)` and
`P₂ = θ_s(θ_s − θ_y) − s(θ_y + 2θ_s + 1)(θ_y + 2θ_s + 2)`, and
`n₁ = (3 + 4s)θ_y⁴ + 4sθ_y³ − 2(1 − 4s)θ_y³θ_s − 3y(θ_y − θ_s)`; `M = D/(DP₁ + DP₂)` and
`N = Kn₁ + Kθ_y n₁`, `K = ℚ(y, s)`.

## Main definitions

* `P1ops`, `P2ops`, `n1ops`, `thn1ops`: the terms of `P₁`, `P₂`, `n₁`, `θ_y n₁`.

## Main results

* `sym_P1`, `sym_P2`, `sym_n1`, `thn1_eq`: the symbols of `P₁`, `P₂`, `n₁` in the form of the paper,
  and `thn1ops` is `θ_y ∘ n₁`;
* `nf_y_4_0`, `nf_y_4_1`, `nf_s_0_1`, …, `nf_s_4_1`: the normal forms modulo `DP₁ + DP₂` of the
  products `θ ∘ θ_y^a θ_s^b` that leave the ten standard monomials `θ_y^a θ_s^b` (`a ≤ 4`, `b ≤ 1`),
  that is, the nontrivial columns of the connection matrices of `M`, with their denominators, the
  powers of `1 − 4s`;
* `stab_yy`, `stab_s`, `stab_sy`: `θ_y² n₁`, `θ_s n₁` and `θ_s θ_y n₁` lie in
  `ℚ[y, s] n₁ + ℚ[y, s] θ_y n₁ + DP₁ + DP₂` (up to the factor `−1`, `2(4s − 1)`, `−1`), so `N` is
  stable under `θ_y` and `θ_s`;
* `Ls_mem`: `2(4s − 1) 𝓛_s ∈ D n₁ + D θ_y n₁ + DP₁ + DP₂`, with explicit cofactors; with
  `Ls_eq_pk`, which identifies the operator with the coefficients `p_k` of
  `K3Atoms.BlowupPoint.p0`, …, `p8`. So `𝓛_s` kills every function killed by `P₁`, `P₂` and `n₁`,
  in particular the eight charges.

## Implementation notes

The certificates were produced by fraction-free reduction and checked a second time through
symbols by the scripts accompanying the paper; here `ring` checks them. Not formalized: that the
ten standard monomials are independent in `M` (the integrability of the connection, a Gröbner
condition), hence that `M/N` has rank `8` and that its solutions are the eight charges; the cyclic
determinant, which shows that `𝓛_s` has order exactly `8` and that the charges stay independent;
and the symbol identity as a statement about the action on the series `𝓘`.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma `lem:blp-H0`;
  Appendix `subsec:suppA-algebra`
-/

@[expose] public section

namespace K3Atoms.BlowupAlgebraCertPoint

open K3Atoms.BlowupAlgebraCert

variable {R : Type*} [CommRing R]

/-- The terms of `P₁`. -/
def P1ops : ShiftOp R :=
  [(0, 0, fun a _b => a ^ 5),
   (1, 0, fun a b => -a ^ 2 - a * b - a + 2 * b ^ 2 + b)]

/-- The terms of `P₂`. -/
def P2ops : ShiftOp R :=
  [(0, 0, fun a b => -a * b + b ^ 2),
   (0, 1, fun a b => -a ^ 2 - 4 * a * b - 3 * a - 4 * b ^ 2 - 6 * b - 2)]

/-- The terms of `n₁`. -/
def n1ops : ShiftOp R :=
  [(0, 0, fun a b => 3 * a ^ 4 - 2 * a ^ 3 * b),
   (0, 1, fun a b => 4 * a ^ 4 + 8 * a ^ 3 * b + 4 * a ^ 3),
   (1, 0, fun a b => -3 * a + 3 * b)]

/-- The terms of `θ_y n₁`. -/
def thn1ops : ShiftOp R :=
  [(0, 0, fun a b => 3 * a ^ 5 - 2 * a ^ 4 * b),
   (0, 1, fun a b => 4 * a ^ 5 + 8 * a ^ 4 * b + 4 * a ^ 4),
   (1, 0, fun a b => -3 * a ^ 2 + 3 * a * b - 3 * a + 3 * b)]

/-- Normal form of `θ_y ∘ θ_y^4` modulo `P₁`, `P₂`. -/
theorem nf_y_4_0 (y s a b : R) :
    (-4 * s + 1) * (a ^ 5) =
      (-6 * y * s * a ^ 2 - 12 * y * s * a * b - 10 * y * s * a - 8 * y * s * b - 4 * y * s
      + y * a ^ 2 - y * a * b + y * a - y * b)
      + comp (fun _y s _a _b => -4 * s + 1) P1ops y s a b
      + comp (fun y _s _a _b => -2 * y) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ_s ∘ θ_s` modulo `P₁`, `P₂`. -/
theorem nf_s_0_1 (y s a b : R) :
    (-4 * s + 1) * (b ^ 2) =
      (s * a ^ 2 + 4 * s * a * b + 3 * s * a + 6 * s * b + 2 * s + a * b)
      + comp (fun _y _s _a _b => 1) P2ops y s a b := by
  simp only [comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ_s ∘ θ_y θ_s` modulo `P₁`, `P₂`. -/
theorem nf_s_1_1 (y s a b : R) :
    (-4 * s + 1) * (a * b ^ 2) =
      (s * a ^ 3 + 4 * s * a ^ 2 * b + 3 * s * a ^ 2 + 6 * s * a * b + 2 * s * a + a ^ 2 * b)
      + comp (fun _y _s a _b => a) P2ops y s a b := by
  simp only [comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ_s ∘ θ_y^2 θ_s` modulo `P₁`, `P₂`. -/
theorem nf_s_2_1 (y s a b : R) :
    (-4 * s + 1) * (a ^ 2 * b ^ 2) =
      (s * a ^ 4 + 4 * s * a ^ 3 * b + 3 * s * a ^ 3 + 6 * s * a ^ 2 * b + 2 * s * a ^ 2
      + a ^ 3 * b)
      + comp (fun _y _s a _b => a ^ 2) P2ops y s a b := by
  simp only [comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ_s ∘ θ_y^3 θ_s` modulo `P₁`, `P₂`. -/
theorem nf_s_3_1 (y s a b : R) :
    (16 * s ^ 2 - 8 * s + 1) * (a ^ 3 * b ^ 2) =
      (-6 * y * s ^ 2 * a ^ 2 - 12 * y * s ^ 2 * a * b - 10 * y * s ^ 2 * a - 8 * y * s ^ 2 * b
      - 4 * y * s ^ 2 + y * s * a ^ 2 - y * s * a * b + y * s * a - y * s * b
      - 16 * s ^ 2 * a ^ 4 * b - 12 * s ^ 2 * a ^ 4 - 24 * s ^ 2 * a ^ 3 * b - 8 * s ^ 2 * a ^ 3
      + 3 * s * a ^ 4 + 6 * s * a ^ 3 * b + 2 * s * a ^ 3 + a ^ 4 * b)
      + comp (fun _y s _a _b => -4 * s ^ 2 + s) P1ops y s a b
      + comp (fun y s a _b => -2 * y * s - 4 * s * a ^ 3 + a ^ 3) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ_y ∘ θ_y^4 θ_s` modulo `P₁`, `P₂`. -/
theorem nf_y_4_1 (y s a b : R) :
    (16 * s ^ 2 - 8 * s + 1) * (a ^ 5 * b) =
      (-12 * y * s ^ 2 * a ^ 3 - 24 * y * s ^ 2 * a ^ 2 * b - 44 * y * s ^ 2 * a ^ 2
      - 64 * y * s ^ 2 * a * b - 48 * y * s ^ 2 * a - 32 * y * s ^ 2 * b - 16 * y * s ^ 2
      - y * s * a ^ 3 - 26 * y * s * a ^ 2 * b - 6 * y * s * a ^ 2 - 48 * y * s * a * b
      - 11 * y * s * a - 22 * y * s * b - 6 * y * s)
      + comp (fun _y s _a b => 16 * s ^ 2 * b - 8 * s * b + b) P1ops y s a b
      + comp (fun y s a b => -12 * y * s * a + 8 * y * s * b - 16 * y * s - y * a - 2 * y * b - y) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- A cofactor of `nf_s_4_1`. -/
def nf_s_4_1_0 (_y s a b : R) : R :=
    16 * s ^ 3 * a + 64 * s ^ 3 * b + 48 * s ^ 3 - 8 * s ^ 2 * a - 16 * s ^ 2 * b - 24 * s ^ 2
    + s * a - 4 * s * b + 3 * s + b

/-- A cofactor of `nf_s_4_1`. -/
def nf_s_4_1_1 (y s a b : R) : R :=
    -40 * y * s ^ 2 * a + 32 * y * s ^ 2 * b - 32 * y * s ^ 2 - 18 * y * s * a - 28 * y * s
    - y * a - 2 * y * b - y + 16 * s ^ 2 * a ^ 4 - 8 * s * a ^ 4 + a ^ 4

/-- Normal form of `θ_s ∘ θ_y^4 θ_s` modulo `P₁`, `P₂`. -/
theorem nf_s_4_1 (y s a b : R) :
    (-64 * s ^ 3 + 48 * s ^ 2 - 12 * s + 1) * (a ^ 4 * b ^ 2) =
      (-24 * y * s ^ 3 * a ^ 3 - 48 * y * s ^ 3 * a ^ 2 * b - 40 * y * s ^ 3 * a ^ 2
      - 32 * y * s ^ 3 * a * b - 16 * y * s ^ 3 * a - 26 * y * s ^ 2 * a ^ 3
      - 136 * y * s ^ 2 * a ^ 2 * b - 122 * y * s ^ 2 * a ^ 2 - 292 * y * s ^ 2 * a * b
      - 152 * y * s ^ 2 * a - 136 * y * s ^ 2 * b - 56 * y * s ^ 2 - 27 * y * s * a ^ 2 * b
      - y * s * a ^ 2 - 53 * y * s * a * b - 7 * y * s * a - 26 * y * s * b - 6 * y * s
      + 96 * s ^ 3 * a ^ 4 * b + 32 * s ^ 3 * a ^ 4 - 48 * s ^ 2 * a ^ 4 * b
      - 16 * s ^ 2 * a ^ 4 + 6 * s * a ^ 4 * b + 2 * s * a ^ 4)
      + comp nf_s_4_1_0 P1ops y s a b
      + comp nf_s_4_1_1 P2ops y s a b := by
  simp only [comp, P1ops, P2ops, nf_s_4_1_0, nf_s_4_1_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ_y^2 n₁` lies in `K n₁ + K θ_y n₁` modulo `P₁`, `P₂`. -/
theorem stab_yy (y s a b : R) :
    (-1) * (comp (fun _ _ a _ => a) thn1ops y s a b) =
      comp (fun _y s a b => -4 * s * a - 8 * s * b - 4 * s - 3 * a + 2 * b) P1ops y s a b
      + comp (fun y _s a b => 4 * y * a - 4 * y * b + 4 * y) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ_s n₁` lies in `K n₁ + K θ_y n₁` modulo `P₁`, `P₂`. -/
theorem stab_s (y s a b : R) :
    (8 * s - 2) * (comp (fun _ _ _ b => b) n1ops y s a b) =
      comp (fun _y s _a _b => -4 * s + 1) thn1ops y s a b
      + comp (fun _y s _a _b => 12 * s - 3) P1ops y s a b
      + comp (fun _y s a _b => -16 * s * a ^ 3 + 4 * a ^ 3) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, n1ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ_s θ_y n₁` lies in `K n₁ + K θ_y n₁` modulo `P₁`, `P₂`. -/
theorem stab_sy (y s a b : R) :
    (-1) * (comp (fun _ _ _ b => b) thn1ops y s a b) =
      comp (fun _y s a b => 2 * s * a + 4 * s * b + 2 * s - b) P1ops y s a b
      + comp (fun y _s a b => -2 * y * a + 2 * y * b - 2 * y + 2 * a ^ 4) P2ops y s a b := by
  simp only [comp, P1ops, P2ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The operator of `Ls_mem`. -/
def Ls_mem_T (y s a _b : R) : R :=
    139968 * y ^ 3 * s ^ 4 * a ^ 2 + 139968 * y ^ 3 * s ^ 4 * a + 31104 * y ^ 3 * s ^ 4
    + 34992 * y ^ 3 * s ^ 3 * a ^ 2 + 34992 * y ^ 3 * s ^ 3 * a + 7776 * y ^ 3 * s ^ 3
    + 2916 * y ^ 3 * s ^ 2 * a ^ 2 + 2916 * y ^ 3 * s ^ 2 * a + 648 * y ^ 3 * s ^ 2
    + 81 * y ^ 3 * s * a ^ 2 + 81 * y ^ 3 * s * a + 18 * y ^ 3 * s
    - 110592 * y ^ 2 * s ^ 5 * a ^ 2 - 221184 * y ^ 2 * s ^ 5 * a - 61440 * y ^ 2 * s ^ 5
    - 186624 * y ^ 2 * s ^ 4 * a ^ 5 + 20736 * y ^ 2 * s ^ 4 * a ^ 3
    - 17280 * y ^ 2 * s ^ 4 * a ^ 2 - 25344 * y ^ 2 * s ^ 4 * a - 6144 * y ^ 2 * s ^ 4
    - 41472 * y ^ 2 * s ^ 3 * a ^ 5 + 1728 * y ^ 2 * s ^ 3 * a ^ 3
    + 5184 * y ^ 2 * s ^ 3 * a ^ 2 + 10464 * y ^ 2 * s ^ 3 * a + 2880 * y ^ 2 * s ^ 3
    - 2592 * y ^ 2 * s ^ 2 * a ^ 5 - 144 * y ^ 2 * s ^ 2 * a ^ 3 + 1248 * y ^ 2 * s ^ 2 * a ^ 2
    + 2040 * y ^ 2 * s ^ 2 * a + 528 * y ^ 2 * s ^ 2 - 12 * y ^ 2 * s * a ^ 3
    + 66 * y ^ 2 * s * a ^ 2 + 96 * y ^ 2 * s * a + 24 * y ^ 2 * s + 3 * y ^ 2 * a ^ 5
    - 82944 * y * s ^ 5 * a ^ 8 + 331776 * y * s ^ 5 * a ^ 7 - 470016 * y * s ^ 5 * a ^ 6
    + 405504 * y * s ^ 5 * a ^ 5 + 122880 * y * s ^ 5 * a ^ 4 + 24576 * y * s ^ 5 * a ^ 3
    + 20736 * y * s ^ 4 * a ^ 8 - 82944 * y * s ^ 4 * a ^ 7 + 115200 * y * s ^ 4 * a ^ 6
    - 44800 * y * s ^ 4 * a ^ 5 + 17408 * y * s ^ 4 * a ^ 4 + 3072 * y * s ^ 4 * a ^ 3
    + 3456 * y * s ^ 3 * a ^ 8 - 13824 * y * s ^ 3 * a ^ 7 + 20352 * y * s ^ 3 * a ^ 6
    - 19904 * y * s ^ 3 * a ^ 5 - 5504 * y * s ^ 3 * a ^ 4 - 1152 * y * s ^ 3 * a ^ 3
    - 480 * y * s ^ 2 * a ^ 8 + 1920 * y * s ^ 2 * a ^ 7 - 2688 * y * s ^ 2 * a ^ 6
    + 144 * y * s ^ 2 * a ^ 5 - 1296 * y * s ^ 2 * a ^ 4 - 240 * y * s ^ 2 * a ^ 3
    - 84 * y * s * a ^ 8 + 336 * y * s * a ^ 7 - 492 * y * s * a ^ 6 + 268 * y * s * a ^ 5
    - 80 * y * s * a ^ 4 - 12 * y * s * a ^ 3 - 3 * y * a ^ 8 + 12 * y * a ^ 7 - 18 * y * a ^ 6
    + 14 * y * a ^ 5 - y * a ^ 4 + 65536 * s ^ 6 * a ^ 8 - 196608 * s ^ 6 * a ^ 7
    + 196608 * s ^ 6 * a ^ 6 - 65536 * s ^ 6 * a ^ 5 - 24576 * s ^ 5 * a ^ 8
    + 73728 * s ^ 5 * a ^ 7 - 73728 * s ^ 5 * a ^ 6 + 24576 * s ^ 5 * a ^ 5
    - 3072 * s ^ 4 * a ^ 8 + 9216 * s ^ 4 * a ^ 7 - 9216 * s ^ 4 * a ^ 6 + 3072 * s ^ 4 * a ^ 5
    + 1408 * s ^ 3 * a ^ 8 - 4224 * s ^ 3 * a ^ 7 + 4224 * s ^ 3 * a ^ 6 - 1408 * s ^ 3 * a ^ 5
    + 96 * s ^ 2 * a ^ 8 - 288 * s ^ 2 * a ^ 7 + 288 * s ^ 2 * a ^ 6 - 96 * s ^ 2 * a ^ 5
    - 24 * s * a ^ 8 + 72 * s * a ^ 7 - 72 * s * a ^ 6 + 24 * s * a ^ 5 - 2 * a ^ 8 + 6 * a ^ 7
    - 6 * a ^ 6 + 2 * a ^ 5

/-- A cofactor of `Ls_mem`. -/
def Ls_cof_0 (y s _a _b : R) : R :=
    82944 * y ^ 2 * s ^ 5 - 3456 * y ^ 2 * s ^ 3 - 384 * y ^ 2 * s ^ 2 - 12 * y ^ 2 * s
    + 131072 * y * s ^ 6 - 12288 * y * s ^ 4 - 1024 * y * s ^ 3 + 288 * y * s ^ 2 + 48 * y * s
    + 2 * y

/-- A cofactor of `Ls_mem`. -/
def Ls_cof_1 (y s _a _b : R) : R :=
    -248832 * y ^ 2 * s ^ 5 - 20736 * y ^ 2 * s ^ 4 + 10368 * y ^ 2 * s ^ 3
    + 2016 * y ^ 2 * s ^ 2 + 132 * y ^ 2 * s + 3 * y ^ 2 + 196608 * y * s ^ 6 - 8192 * y * s ^ 5
    - 17408 * y * s ^ 4 - 896 * y * s ^ 3 + 416 * y * s ^ 2 + 56 * y * s + 2 * y

/-- A cofactor of `Ls_mem`. -/
def Ls_cof_2 (y s a _b : R) : R :=
    -248832 * y ^ 2 * s ^ 5 + 62208 * y ^ 2 * s ^ 4 + 10368 * y ^ 2 * s ^ 3
    - 1440 * y ^ 2 * s ^ 2 - 252 * y ^ 2 * s - 9 * y ^ 2 - 663552 * y * s ^ 6 * a ^ 3
    + 2654208 * y * s ^ 6 * a ^ 2 - 3760128 * y * s ^ 6 * a + 2260992 * y * s ^ 6
    + 331776 * y * s ^ 5 * a ^ 3 - 1327104 * y * s ^ 5 * a ^ 2 + 1861632 * y * s ^ 5 * a
    - 1062912 * y * s ^ 5 - 13824 * y * s ^ 4 * a ^ 3 + 55296 * y * s ^ 4 * a ^ 2
    - 67584 * y * s ^ 4 * a + 9216 * y * s ^ 4 - 10752 * y * s ^ 3 * a ^ 3
    + 43008 * y * s ^ 3 * a ^ 2 - 62208 * y * s ^ 3 * a + 40320 * y * s ^ 3
    + 288 * y * s ^ 2 * a ^ 3 - 1152 * y * s ^ 2 * a ^ 2 + 1440 * y * s ^ 2 * a - 96 * y * s ^ 2
    + 144 * y * s * a ^ 3 - 576 * y * s * a ^ 2 + 840 * y * s * a - 576 * y * s + 6 * y * a ^ 3
    - 24 * y * a ^ 2 + 36 * y * a - 30 * y + 524288 * s ^ 7 * a ^ 3 - 1572864 * s ^ 7 * a ^ 2
    + 1572864 * s ^ 7 * a - 524288 * s ^ 7 - 327680 * s ^ 6 * a ^ 3 + 983040 * s ^ 6 * a ^ 2
    - 983040 * s ^ 6 * a + 327680 * s ^ 6 + 24576 * s ^ 5 * a ^ 3 - 73728 * s ^ 5 * a ^ 2
    + 73728 * s ^ 5 * a - 24576 * s ^ 5 + 17408 * s ^ 4 * a ^ 3 - 52224 * s ^ 4 * a ^ 2
    + 52224 * s ^ 4 * a - 17408 * s ^ 4 - 2048 * s ^ 3 * a ^ 3 + 6144 * s ^ 3 * a ^ 2
    - 6144 * s ^ 3 * a + 2048 * s ^ 3 - 384 * s ^ 2 * a ^ 3 + 1152 * s ^ 2 * a ^ 2
    - 1152 * s ^ 2 * a + 384 * s ^ 2 + 32 * s * a ^ 3 - 96 * s * a ^ 2 + 96 * s * a - 32 * s
    + 4 * a ^ 3 - 12 * a ^ 2 + 12 * a - 4

/-- A cofactor of `Ls_mem`. -/
def Ls_cof_3 (y s a _b : R) : R :=
    -124416 * y ^ 3 * s ^ 4 + 5184 * y ^ 3 * s ^ 2 + 576 * y ^ 3 * s + 18 * y ^ 3
    - 331776 * y ^ 2 * s ^ 5 * a ^ 3 + 331776 * y ^ 2 * s ^ 5 * a ^ 2
    - 221184 * y ^ 2 * s ^ 5 * a + 245760 * y ^ 2 * s ^ 5 + 82944 * y ^ 2 * s ^ 4 * a ^ 3
    - 82944 * y ^ 2 * s ^ 4 * a ^ 2 + 46080 * y ^ 2 * s ^ 4 * a - 36864 * y ^ 2 * s ^ 4
    + 13824 * y ^ 2 * s ^ 3 * a ^ 3 - 13824 * y ^ 2 * s ^ 3 * a ^ 2 + 12288 * y ^ 2 * s ^ 3 * a
    - 17664 * y ^ 2 * s ^ 3 - 1920 * y ^ 2 * s ^ 2 * a ^ 3 + 1920 * y ^ 2 * s ^ 2 * a ^ 2
    - 1152 * y ^ 2 * s ^ 2 * a + 768 * y ^ 2 * s ^ 2 - 336 * y ^ 2 * s * a ^ 3
    + 336 * y ^ 2 * s * a ^ 2 - 288 * y ^ 2 * s * a + 432 * y ^ 2 * s - 12 * y ^ 2 * a ^ 3
    + 12 * y ^ 2 * a ^ 2 - 12 * y ^ 2 * a + 24 * y ^ 2 + 262144 * y * s ^ 6 * a ^ 3
    - 98304 * y * s ^ 5 * a ^ 3 - 12288 * y * s ^ 4 * a ^ 3 + 5632 * y * s ^ 3 * a ^ 3
    + 384 * y * s ^ 2 * a ^ 3 - 96 * y * s * a ^ 3 - 8 * y * a ^ 3

/-- **`2(4s − 1)𝓛_s` lies in the left ideal of `P₁`, `P₂`, `n₁`.** -/
theorem Ls_mem (y s a b : R) :
    (8 * s - 2) * (Ls_mem_T y s a b) =
      comp Ls_cof_0 n1ops y s a b
      + comp Ls_cof_1 thn1ops y s a b
      + comp Ls_cof_2 P1ops y s a b
      + comp Ls_cof_3 P2ops y s a b := by
  simp only [comp, Ls_cof_0, Ls_cof_1, Ls_cof_2, Ls_cof_3, Ls_mem_T, P1ops, P2ops, n1ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring


/-! ### The operators in the form of the paper -/

theorem sym_P1 (y s a b : R) :
    sym P1ops y s a b = a ^ 5 - y * ((a + 2 * b + 1) * (a - b)) := by
  simp only [sym, comp, P1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

theorem sym_P2 (y s a b : R) :
    sym P2ops y s a b = b * (b - a) - s * ((a + 2 * b + 1) * (a + 2 * b + 2)) := by
  simp only [sym, comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

theorem sym_n1 (y s a b : R) :
    sym n1ops y s a b = (3 + 4 * s) * a ^ 4 + 4 * s * a ^ 3 - 2 * (1 - 4 * s) * a ^ 3 * b -
      3 * y * (a - b) := by
  simp only [sym, comp, n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- `thn1ops` is `θ_y ∘ n₁`: its symbol is that of `n₁` composed with `θ_y`, whose symbol is `a`. -/
theorem thn1_eq (y s a b : R) :
    sym thn1ops y s a b = comp (fun _ _ a _ => a) n1ops y s a b := by
  simp only [sym, comp, thn1ops, n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

open BlowupPoint in
/-- The operator of `Ls_mem` is `𝓛_s = Σ_k p_k(y, s) θ_y^k`. -/
theorem Ls_eq_pk (y s a b : R) :
    Ls_mem_T y s a b = (p0 s).eval y + (p1 s).eval y * a + (p2 s).eval y * a ^ 2 +
      (p3 s).eval y * a ^ 3 + (p4 s).eval y * a ^ 4 + (p5 s).eval y * a ^ 5 +
      (p6 s).eval y * a ^ 6 + (p7 s).eval y * a ^ 7 + (p8 s).eval y * a ^ 8 := by
  simp only [Ls_mem_T, p0_eval, p1_eval, p2_eval, p3_eval, p4_eval, p5_eval, p6_eval, p7_eval,
    p8_eval]
  ring

end K3Atoms.BlowupAlgebraCertPoint
