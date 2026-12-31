/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupThreefoldKTheory
public import CubicBlowupAtoms.BlowupThreefoldSpectrum
public import CubicBlowupAtoms.BlowupThreefoldSlopes
public import CubicBlowupAtoms.BlowupThreefoldODE
public import CubicBlowupAtoms.BlowupThreefoldMirror

/-!
# The point blow-up of a cubic threefold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the point
blow-up `Ỹ = Bl_p Y → Y` of a smooth cubic threefold `Y`, the companion of the fourfold case
`CubicBlowupAtoms.BlowupPoint`. The exact, finite statements are split over six modules:

* `CubicBlowupAtoms.BlowupThreefoldKTheory`: the cohomology ring of the toric ambient `B = Bl_p ℙ⁴`,
  the Hirzebruch–Riemann–Roch Euler pairing of `Ỹ` on ambient classes (master formula
  `P(a' − a) + C(b' − b, 3)`), the Euler tables, the Gram determinant `81`, the Kuznetsov classes
  `κ₁, κ₂` (the paper's `λ^Y_1`, `λ^Y_2`; Gram `[[−9, −36], [−45, −189]]`) and
  `Ψ = [[−5, −21], [1, 4]]` (`Ψ³ = 1`), the Gram matrices of `D̃^A`, `D̃^B`, the mutation classes
  and steps, and the injectivity of `Λ₀` (`Ann(L)` of dimension `2`);
* `CubicBlowupAtoms.BlowupThreefoldSpectrum`: the spectrum polynomial
  `Q_s(V) = (1 − 4s)²V² + 4(1 − 36s)V − 432s` (`V = λ²`), its discriminant `16(1 + 12s)³`, the
  relation `(27/4)²Q_s(4U/27) = P_s(U)` with the fourfold, the resultant for `ρ = 1`, an
  annihilator of `c₁ = 2x`, the roots `u₊² = 18(w − 1)/(2 − w)²`, `r_S² = 18(w + 1)/(w + 2)²`
  in `w = (1 + 12s)^{1/2}` (the paper's `ς`), the strict monotonicity of `ρ` and `r_S`,
  `ρ = 1 ⟺ s = 1/36`, and `ρ² = ρ_fourfold³`;
* `CubicBlowupAtoms.BlowupThreefoldSlopes`: `β = arg(u₊ + ir_S) = arctan(1/ρ)`, the slope ties, the
  distinctness of `Re(ue^{−iθ})` off `θ = π/2 − β`, the table of Stokes directions, the free
  intervals and the windows;
* `CubicBlowupAtoms.BlowupThreefoldODE`: the finite part of `lem:blp-H0`: the annihilator
  `L · H^•(B)` of the symbol `−x²(x − 2E)` of `n₁`, the coefficients of the order-6 operator `𝓛_s`,
  its Newton polygon at `X = ∞`, the indicial polynomial `9s(12s + 1)²(3a − 1)(3a − 2)`, the
  slope-1/2 edge polynomial `−(3/64)(12s + 1)²c²Q_s(c²)`, the exponent `ν = −3/2`, the degrees in
  `t = 1/z` (`6, 7, 8, 7, 8, 7, 8`, top coefficient `−(3/64)(1 − 4s)²(12s + 1)²`), and the apparent
  singularity `X₀ ∈ (−2/3, 0)`;
* `CubicBlowupAtoms.BlowupThreefoldMirror`: the toric data and nef partition of `B`, smoothness of
  the mirror, the Lagrange constraint `u² + u − 3s = 0`, the resultant `s²q²Q_s(V/q)`, the bound
  `W₀ ≥ T = q^{1/2}u₊` on the real locus with its unique equality point, and the bordered Hessian
  `(2/3)κ³(2u_c − 1)(2u_c + 1) < 0` for `κ > 0`;
* `CubicBlowupAtoms.BlowupThreefoldParam`: the parametrisation of `Z_ℝ` in `lem:blp-osc`(1) and the
  inequalities of its dominating bound.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Remark `rem:natural-sod-threefold`,
  Lemma `lem:zero-sector`, Conjecture `conj:selection-rule`
-/

@[expose] public section
