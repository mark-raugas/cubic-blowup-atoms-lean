/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupAlgebraCert

/-!
# The line blow-up of a cubic fourfold: certificates for the GKZ module and its quotient `M₉`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`lem:bll-H0`(1), and Appendix `sec:suppA-line-algebra`, (1) and (2): the exact identities in
`D = ℚ[Q₁, Q₂]⟨θ₁, θ₂⟩` behind the normal forms in `M = D/(DP₁ + DP₂)` and the stability of the
quantum-Lefschetz submodule `N`, as identities of symbols (`CubicBlowupAtoms.BlowupAlgebraCert`).

Here `P₁ = θ₁⁴ − Q₁(θ₁ + 2θ₂ + 1)(θ₂ − θ₁)`,
`P₂ = θ₂²(θ₂ − θ₁) + Q₂(θ₁ + 2θ₂ + 1)(θ₁ + 2θ₂ + 2)`,
`n₁ = 3θ₁³ − 6θ₁²θ₂ + 4θ₁θ₂² + 3Q₁(θ₁ − θ₂) + 8Q₂θ₁(θ₁ + 2θ₂ + 1)` and
`N = Kn₁ + Kθ₁n₁ + Kθ₁²n₁`, `K = ℚ(Q₁, Q₂)`.

## Main definitions

* `P1ops`, `P2ops`, `n1ops`, `thn1ops`, `th2n1ops`: the terms of `P₁`, `P₂`, `n₁`, `θ₁n₁`, `θ₁²n₁`.

## Main results

* `sym_P1`, `sym_P2`, `sym_n1`, `thn1_eq`, `th2n1_eq`: the symbols in the form of the paper;
* `nf_1_3_0`, `nf_1_3_1`, `nf_1_3_2` and `nf_2_0_2`, …, `nf_2_3_2`: the normal forms modulo
  `DP₁ + DP₂` of the products `θ ∘ θ₁^a θ₂^b` that leave the twelve standard monomials `θ₁^a θ₂^b`
  (`a ≤ 3`, `b ≤ 2`), with polynomial coefficients and no denominator: the nontrivial columns of the
  connection matrices of `M`;
* `stab_111`, `stab_2`, `stab_21`, `stab_211`: `θ₁³n₁`, `θ₂n₁`, `θ₂θ₁n₁` and `θ₂θ₁²n₁` lie in
  `ℚ[Q] n₁ + ℚ[Q] θ₁n₁ + ℚ[Q] θ₁²n₁ + DP₁ + DP₂` (with the factor `2` for `θ₂n₁`, `θ₂θ₁n₁`), so
  `N` is stable under `θ₁` and `θ₂`, and `θ₂n₁ ∈ N`.

## Implementation notes

The certificates were produced by reduction and checked a second time through symbols by the
scripts accompanying the paper; here `ring` checks them. Not formalized: the independence of the
twelve standard monomials in `M` (the integrability of the connection), the determinant `72` of
the basis `θ₁^a θ₂^b` (`a, b ≤ 2`), `n₁`, `θ₁n₁`, `θ₁²n₁`, hence the rank `9` of `M₉ = M/N` and the
identification of its solutions with the nine charges, and the cyclic determinant on the Euler
line. The membership of `𝓛_s` in `D n₁ + D θ₁n₁ + D θ₁²n₁ + DP₁ + DP₂` is not formalized: its
certificate (`blowup-algebra/output/bll_cert.json` in the ancillary files) is too large for
`ring`, and is checked there by two independent computations.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Lemma `lem:bll-H0`;
  Appendix `sec:suppA-line-algebra`
-/

@[expose] public section

namespace K3Atoms.BlowupAlgebraCertLine

open K3Atoms.BlowupAlgebraCert

variable {R : Type*} [CommRing R]

/-- The terms of `P₁`. -/
def P1ops : ShiftOp R :=
  [(0, 0, fun a _b => a ^ 4),
   (1, 0, fun a b => a ^ 2 + a * b + a - 2 * b ^ 2 - b)]

/-- The terms of `P₂`. -/
def P2ops : ShiftOp R :=
  [(0, 0, fun a b => -a * b ^ 2 + b ^ 3),
   (0, 1, fun a b => a ^ 2 + 4 * a * b + 3 * a + 4 * b ^ 2 + 6 * b + 2)]

/-- The terms of `n₁`. -/
def n1ops : ShiftOp R :=
  [(0, 0, fun a b => 3 * a ^ 3 - 6 * a ^ 2 * b + 4 * a * b ^ 2),
   (0, 1, fun a b => 8 * a ^ 2 + 16 * a * b + 8 * a),
   (1, 0, fun a b => 3 * a - 3 * b)]

/-- The terms of `θ₁n₁`. -/
def thn1ops : ShiftOp R :=
  [(0, 0, fun a b => 3 * a ^ 4 - 6 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2),
   (0, 1, fun a b => 8 * a ^ 3 + 16 * a ^ 2 * b + 8 * a ^ 2),
   (1, 0, fun a b => 3 * a ^ 2 - 3 * a * b + 3 * a - 3 * b)]

/-- The terms of `θ₁²n₁`. -/
def th2n1ops : ShiftOp R :=
  [(0, 0, fun a b => 3 * a ^ 5 - 6 * a ^ 4 * b + 4 * a ^ 3 * b ^ 2),
   (0, 1, fun a b => 8 * a ^ 4 + 16 * a ^ 3 * b + 8 * a ^ 3),
   (1, 0, fun a b => 3 * a ^ 3 - 3 * a ^ 2 * b + 6 * a ^ 2 - 6 * a * b + 3 * a - 3 * b)]

/-- Normal form of `θ₁ ∘ θ₁^3` modulo `P₁`, `P₂`. -/
theorem nf_1_3_0 (q1 q2 a b : R) :
    a ^ 4 =
      (-q1 * a ^ 2 - q1 * a * b - q1 * a + 2 * q1 * b ^ 2 + q1 * b)
      + comp (fun _q1 _q2 _a _b => 1) P1ops q1 q2 a b := by
  simp only [comp, P1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₁ ∘ θ₁^3 θ₂` modulo `P₁`, `P₂`. -/
theorem nf_1_3_1 (q1 q2 a b : R) :
    a ^ 4 * b =
      (-2 * q1 * q2 * a ^ 2 - 8 * q1 * q2 * a * b - 6 * q1 * q2 * a - 8 * q1 * q2 * b ^ 2
      - 12 * q1 * q2 * b - 4 * q1 * q2 - q1 * a ^ 2 * b + q1 * a * b ^ 2 - q1 * a * b
      + q1 * b ^ 2)
      + comp (fun _q1 _q2 _a b => b) P1ops q1 q2 a b
      + comp (fun q1 _q2 _a _b => 2 * q1) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₂ ∘ θ₂^2` modulo `P₁`, `P₂`. -/
theorem nf_2_0_2 (q1 q2 a b : R) :
    b ^ 3 =
      (-q2 * a ^ 2 - 4 * q2 * a * b - 3 * q2 * a - 4 * q2 * b ^ 2 - 6 * q2 * b - 2 * q2
      + a * b ^ 2)
      + comp (fun _q1 _q2 _a _b => 1) P2ops q1 q2 a b := by
  simp only [comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₂ ∘ θ₁ θ₂^2` modulo `P₁`, `P₂`. -/
theorem nf_2_1_2 (q1 q2 a b : R) :
    a * b ^ 3 =
      (-q2 * a ^ 3 - 4 * q2 * a ^ 2 * b - 3 * q2 * a ^ 2 - 4 * q2 * a * b ^ 2 - 6 * q2 * a * b
      - 2 * q2 * a + a ^ 2 * b ^ 2)
      + comp (fun _q1 _q2 a _b => a) P2ops q1 q2 a b := by
  simp only [comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₂ ∘ θ₁^2 θ₂^2` modulo `P₁`, `P₂`. -/
theorem nf_2_2_2 (q1 q2 a b : R) :
    a ^ 2 * b ^ 3 =
      (q1 * q2 * a ^ 2 + q1 * q2 * a * b + q1 * q2 * a - 2 * q1 * q2 * b ^ 2 - q1 * q2 * b
      - 4 * q2 * a ^ 3 * b - 3 * q2 * a ^ 3 - 4 * q2 * a ^ 2 * b ^ 2 - 6 * q2 * a ^ 2 * b
      - 2 * q2 * a ^ 2 + a ^ 3 * b ^ 2)
      + comp (fun _q1 q2 _a _b => -q2) P1ops q1 q2 a b
      + comp (fun _q1 _q2 a _b => a ^ 2) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₁ ∘ θ₁^3 θ₂^2` modulo `P₁`, `P₂`. -/
theorem nf_1_3_2 (q1 q2 a b : R) :
    a ^ 4 * b ^ 2 =
      (8 * q1 * q2 ^ 2 * a ^ 2 + 32 * q1 * q2 ^ 2 * a * b + 24 * q1 * q2 ^ 2 * a
      + 32 * q1 * q2 ^ 2 * b ^ 2 + 48 * q1 * q2 ^ 2 * b + 16 * q1 * q2 ^ 2 - q1 * q2 * a ^ 3
      - 6 * q1 * q2 * a ^ 2 * b - 6 * q1 * q2 * a ^ 2 - 20 * q1 * q2 * a * b ^ 2
      - 24 * q1 * q2 * a * b - 11 * q1 * q2 * a - 24 * q1 * q2 * b ^ 2 - 22 * q1 * q2 * b
      - 6 * q1 * q2)
      + comp (fun _q1 _q2 _a b => b ^ 2) P1ops q1 q2 a b
      + comp (fun q1 q2 a b => -8 * q1 * q2 + q1 * a + 2 * q1 * b + q1) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Normal form of `θ₂ ∘ θ₁^3 θ₂^2` modulo `P₁`, `P₂`. -/
theorem nf_2_3_2 (q1 q2 a b : R) :
    a ^ 3 * b ^ 3 =
      (16 * q1 * q2 ^ 2 * a ^ 2 + 64 * q1 * q2 ^ 2 * a * b + 48 * q1 * q2 ^ 2 * a
      + 64 * q1 * q2 ^ 2 * b ^ 2 + 96 * q1 * q2 ^ 2 * b + 32 * q1 * q2 ^ 2 - q1 * q2 * a ^ 2 * b
      - q1 * q2 * a ^ 2 - 26 * q1 * q2 * a * b ^ 2 - 17 * q1 * q2 * a * b - 7 * q1 * q2 * a
      - 36 * q1 * q2 * b ^ 2 - 26 * q1 * q2 * b - 6 * q1 * q2 - 4 * q2 * a ^ 3 * b ^ 2
      - 6 * q2 * a ^ 3 * b - 2 * q2 * a ^ 3)
      + comp (fun _q1 q2 a b => -q2 * a - 4 * q2 * b - 3 * q2 + b ^ 2) P1ops q1 q2 a b
      + comp (fun q1 q2 a b => -16 * q1 * q2 + q1 * a + 2 * q1 * b + q1 + a ^ 3) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ₁³ n₁` lies in `K n₁ + K θ₁ n₁ + K θ₁² n₁` modulo `P₁`, `P₂`. -/
theorem stab_111 (q1 q2 a b : R) :
    comp (fun _ _ a _ => a) th2n1ops q1 q2 a b =
      comp (fun _q1 q2 a b => 8 * q2 * a + 16 * q2 * b + 8 * q2 + 3 * a ^ 2 - 6 * a * b + 4 * b ^ 2) P1ops q1 q2 a b
      + comp (fun q1 _q2 a b => -8 * q1 * a + 8 * q1 * b - 8 * q1) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, th2n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ₂ n₁` lies in `K n₁ + K θ₁ n₁ + K θ₁² n₁` modulo `P₁`, `P₂`. -/
theorem stab_2 (q1 q2 a b : R) :
    (2) * (comp (fun _ _ _ b => b) n1ops q1 q2 a b) =
      comp (fun _q1 _q2 _a _b => -1) thn1ops q1 q2 a b
      + comp (fun _q1 _q2 _a _b => 3) P1ops q1 q2 a b
      + comp (fun _q1 _q2 a _b => 8 * a) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, n1ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ₂ θ₁ n₁` lies in `K n₁ + K θ₁ n₁ + K θ₁² n₁` modulo `P₁`, `P₂`. -/
theorem stab_21 (q1 q2 a b : R) :
    (2) * (comp (fun _ _ _ b => b) thn1ops q1 q2 a b) =
      comp (fun _q1 _q2 _a _b => -1) th2n1ops q1 q2 a b
      + comp (fun _q1 _q2 a _b => 3 * a) P1ops q1 q2 a b
      + comp (fun _q1 _q2 a _b => 8 * a ^ 2) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, th2n1ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Stability of `N`: `θ₂ θ₁² n₁` lies in `K n₁ + K θ₁ n₁ + K θ₁² n₁` modulo `P₁`, `P₂`. -/
theorem stab_211 (q1 q2 a b : R) :
    comp (fun _ _ _ b => b) th2n1ops q1 q2 a b =
      comp (fun _q1 q2 a b => -4 * q2 * a - 8 * q2 * b - 4 * q2 + 3 * a * b - 2 * b ^ 2) P1ops q1 q2 a b
      + comp (fun q1 _q2 a b => 4 * q1 * a - 4 * q1 * b + 4 * q1 + 4 * a ^ 3) P2ops q1 q2 a b := by
  simp only [comp, P1ops, P2ops, th2n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring


/-! ### The operators in the form of the paper -/

theorem sym_P1 (q1 q2 a b : R) :
    sym P1ops q1 q2 a b = a ^ 4 - q1 * ((a + 2 * b + 1) * (b - a)) := by
  simp only [sym, comp, P1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

theorem sym_P2 (q1 q2 a b : R) :
    sym P2ops q1 q2 a b = b ^ 2 * (b - a) + q2 * ((a + 2 * b + 1) * (a + 2 * b + 2)) := by
  simp only [sym, comp, P2ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

theorem sym_n1 (q1 q2 a b : R) :
    sym n1ops q1 q2 a b = 3 * a ^ 3 - 6 * a ^ 2 * b + 4 * a * b ^ 2 + 3 * q1 * (a - b) +
      8 * q2 * (a * (a + 2 * b + 1)) := by
  simp only [sym, comp, n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- `thn1ops` is `θ₁ ∘ n₁`. -/
theorem thn1_eq (q1 q2 a b : R) :
    sym thn1ops q1 q2 a b = comp (fun _ _ a _ => a) n1ops q1 q2 a b := by
  simp only [sym, comp, thn1ops, n1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- `th2n1ops` is `θ₁ ∘ θ₁ ∘ n₁`. -/
theorem th2n1_eq (q1 q2 a b : R) :
    sym th2n1ops q1 q2 a b = comp (fun _ _ a _ => a) thn1ops q1 q2 a b := by
  simp only [sym, comp, th2n1ops, thn1ops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

end K3Atoms.BlowupAlgebraCertLine
