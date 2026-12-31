/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupPointKTheory
public import CubicBlowupAtoms.BlowupPointSpectrum
public import CubicBlowupAtoms.BlowupPointSlopes
public import CubicBlowupAtoms.BlowupPointODE
public import CubicBlowupAtoms.BlowupPointH1H2
public import CubicBlowupAtoms.BlowupPointConvergence
public import CubicBlowupAtoms.BlowupPointRanks
public import CubicBlowupAtoms.BlowupPointA2

/-!
# The point blow-up of a cubic fourfold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the point
blow-up `X̃ = Bl_p X → X` of a cubic fourfold `X`, a case not treated in arXiv:2608.12191. The
exact, finite statements are split over eight modules:

* `CubicBlowupAtoms.BlowupPointKTheory`: the cohomology ring of the toric ambient `Bl_p ℙ⁵`, the
  Hirzebruch–Riemann–Roch Euler pairing of `X̃` on ambient classes, the Euler tables of
  `π^*O(k)` and `j_*O_E(m)`, the Gram determinant, the carrier `F₀`, the semiorthogonality of
  the natural decompositions, the mutation steps, and the rotation `Ψ` on `π^*A₂`;
* `CubicBlowupAtoms.BlowupPointSpectrum`: the spectrum polynomial
  `P_s(U) = (1 − 4s)²U² + 27(1 − 36s)U − 19683s` of `c₁⋆`, its discriminant `729(1 + 12s)³`,
  the resultants for `ρ = 1` and `ρ ∈ {1/2, 2}`, the thresholds `s = 1/36` and `s = 1/4`, an
  annihilator of `c₁` in the Batyrev ring, and the mirror normalisation `(1 − 4s)^{−1/2}`;
* `CubicBlowupAtoms.BlowupPointSlopes`: the angle `β = arg(r + uζ)`, the slope ties, the rotation of
  eigenvalue differences, and the windows `Θ^A`, `Θ^B`;
* `CubicBlowupAtoms.BlowupPointODE`: the finite part of the asymptotic lemma `lem:blp-H0`: the
  annihilator `L · H^•(Bl_p ℙ⁵)` of the symbol `x³(x − 2E)` of `n₁`, the coefficients of the order-8
  operator `𝓛_s` and their Newton polygon at `X = ∞`, the indicial polynomial
  `9s(12s + 1)³(3a − 1)(3a − 2)`, the slope-1/3 edge polynomial `∝ P_s(u³)`, the exponent `ν = −2`,
  and the apparent singularity;
* `CubicBlowupAtoms.BlowupPointH1H2`: the exact parts of the proofs of (H2) and (H1): the
  injectivity of the leading part `Λ₀` (kernel `Ann(L)`, rank `8`), the `ρ = 2` event, the free
  intervals, Poincaré rank `1` uniformly in `s` and `ν = −2` at `s = 0`; the nef partition of
  `Bl_p ℙ⁵`, smoothness of the mirror, the AM–GM bound `W₀ ≥ T = q^{1/3}u₊` on the real locus with
  its unique equality point, the resultant `s²q²P_s(U/q)`, the bordered Hessian `κ⁴(4u_c² − 1) < 0`,
  and the threshold `ρ > 1/2 ⟺ s > s₁ ≈ 0.0044281`;
* `CubicBlowupAtoms.BlowupPointConvergence`: the mirror map in closed form (`s_A = (1−r)/(1+r)`,
  `q_A/q = (1+r)³/(8r⁴)`, `r = √(1−4s)`, via the coefficient recurrences and the derivatives of
  the closed forms), the inverse mirror map and the Koebe map of the unit disc into
  `ℂ ∖ [1/4, ∞)`, the `d₁ = 0` part `H⋆H = xH + s_A/(1−s_A)(6x² − 4xH)` from the Batyrev
  relation, and the Kähler bound `q < q₀(s) = 8r⁴/(1+r)³` (also used for `Bl_p Y`); and the
  uniqueness of `(A, B)`, the converse of the Koebe step and the bijection
  of the unit disc onto `ℂ ∖ [1/4, ∞)`, `0 < s_A < 1` on `(0, 1/4)`, and `q₀` strictly
  decreasing in `s`;
* `CubicBlowupAtoms.BlowupPointRanks`: the cyclicity certificate behind the ranks of `c₁⋆` at every
  `s ∈ (0, 1/4)`: explicit multiplication operators on the standard monomials of the Batyrev
  ring (commuting, satisfying both relations, cyclic), and the minor of `(L, xL, …)` on the rows
  `x, …`, `−243/((4s−1)³(12s+1))` for `Bl_p X` and `81/((4s−1)²(12s+1))` for `Bl_p Y`, over any
  field of characteristic `0` and over `ℚ(s)`;
* `CubicBlowupAtoms.BlowupPointA2`: the `A₂` structure (follow-on paper, `rem:blp-A2`): the curve
  `P_s(U) = 0` has a single singular point, an ordinary cusp at `(−1/12, −243/8)`; the trace form of
  the ambient ring has rank `4` at `s = −1/12` and `7` at `s = −1/13, 1/20` (exact matrix models
  with rank certificates); the Euler data of the merging pairs; Serre duality on ambient classes and
  `χ_D(i^*a, i^*b) = χ(a, b) − χ(b, a)` for the anticanonical Calabi–Yau threefold `D`, with
  `χ_D(O_D(H), O_S) = 1`; the braid relation of the class-level twists.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Conjecture `conj:selection-rule`,
  Proposition `prop:natural-sod`, Lemma `lem:zero-sector`
-/

@[expose] public section
