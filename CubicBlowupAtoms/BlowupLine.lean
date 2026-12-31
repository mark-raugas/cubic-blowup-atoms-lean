/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CubicBlowupAtoms.BlowupLineKTheory
public import CubicBlowupAtoms.BlowupLineSpectrum
public import CubicBlowupAtoms.BlowupLineODE
public import CubicBlowupAtoms.BlowupLineGKZ
public import CubicBlowupAtoms.BlowupLineRoots
public import CubicBlowupAtoms.BlowupLineH2in
public import CubicBlowupAtoms.BlowupLinePropO

/-!
# The line blow-up of a cubic fourfold

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on the blow-up
`X̃ = Bl_ℓ X → X` of a cubic fourfold `X` along a line `ℓ ⊂ X`, a case not treated in
arXiv:2608.12191. The exact, finite statements of the follow-on paper are split over eight modules:

* `CubicBlowupAtoms.BlowupLineKTheory`: the cohomology ring `ℚ[x, E]/(x⁴, (x + E)²E)` of the toric
  ambient `Bl_ℓ ℙ⁵` and its intersection numbers (`∫H⁴ = 3`, `∫c₁⁴ = 163`, `∫E⁴ = 1`, Mori-cone
  numbers, no `ℤ/3` grading), the HRR pairing with the master formula
  `χ(O(aH + bE)) = χ_X(O(a)) + b(b − 1)(b − 2)(4a + b + 5)/24`, the Orlov Gram matrix, the
  `Φ`-table, the Euler matrices of the four natural collections `A`, `C`, `B`, `B'`, the mutation
  classes and duality, the linear steps of `prop:bll-galois`(3) and `prop:bll-natural`, the `A₂`
  block, and the symbol of `n₁` with `Ann(L)` of dimension `3`;
* `CubicBlowupAtoms.BlowupLineSpectrum`: `κ = −2` (Batyrev character, WDVV, Schubert calculus on
  `F ⊂ G(2, 6)` and the Fujiki step), the spectrum polynomial `P_s` (`P_s(0)`, `P₀`, the
  discriminant `3¹⁵s⁴q₄³q₆²` as a Bézout identity, separability off `Σ`), the annihilator
  `L · C² · P_s(C) = 0`, the exceptional set `Σ` on `(0, s₊)` and on small circles, and the
  algebraic part of `lem:bll-osc`(2) (the AM–GM steps, the rational parametrisation `s(r)`,
  `T(r)` with `P_{s(r)}(T(r)) = 0`, `ds/dr > 0`, the point where the minimum is attained);
* `CubicBlowupAtoms.BlowupLineODE`: the Newton polygon of the order-9 operator `𝓛_s` at `w = ∞`
  (vertex coefficients, the slope-1 edge `−3¹¹Dc²P_s(−c)`, the indicial polynomial
  `∝ (a − 1)(a − 2)` without logarithm, `ν = −2` via the order-`w²¹` identity and a Bézout
  certificate for `Res_c(P_s(−c), S₆)`), the weights of `ϑ_w^k(e^{cw}w^ν)`, and the
  homogeneity step `s a₁' = −a₁/3 ⇒ s^{1/3}a₁` constant of `lem:bll-zero`(3);
* `CubicBlowupAtoms.BlowupLineGKZ`: the coefficients `c_β` of the `I`-function (`lem:bll-mirror`)
  and the coefficientwise form of `P₁𝓘 = P₂𝓘 = 0` for the GKZ operators of `lem:bll-H0`(1);
* `CubicBlowupAtoms.BlowupLineRoots`: the exact parts of the root-geometry certification
  (`lem:bll-rootgeom`): `P_s(d)P_s(−d) = Q(s, d²)`, `disc_y Q` and `R_Q` as Bézout identities,
  the root `s₊` of `q₄` in `(2.8005, 2.8006)`, and certified real-root counts on `(0, s₊)` of
  the event factors `G₁₄`, `F₃₂`, `F₇₆`, `F₉₀`, `F₁₈₂`, `F₁₈₆` (root isolation by
  `CubicBlowupAtoms.PolyRootCert`);
* `CubicBlowupAtoms.BlowupLineH2in`: the exact parts of `(H2^in)` (`thm:bll-H2in`): the loop lemma,
  the final solve `χ(w, π^*O(−1)) = −b` from the inputs `H2inInput`, the `H`-stability of the plane
  `Π`, and the crossing root `s_c` of `q₆` with `Σ` in the disc `|s − s_∘| ≤ r_∘` (Rouché
  certificate, `lem:bll-crossing`);
* `CubicBlowupAtoms.BlowupLineConifold`: the critical point of the constrained mirror potential and
  the sign of its bordered Hessian (`lem:bll-osc`(2), [GI, Condition 7.2]);
* `CubicBlowupAtoms.BlowupLinePropO`: the switch point of Property `𝒪` (follow-on paper, after
  `thm:bll-H1`): `P_s(2s)`, `P_s(4s)` in closed form with their signs, and the two roots of the
  modulus-tie factor `F₁₆₈` in `(0, s₊)`, the larger one `s_𝒪 ∈ (0.01234156904, 0.01234156905)`.

## References

* arXiv:2608.12191v4, eq. `eq:orlov`, Conjecture `conj:selection-rule`,
  Proposition `prop:natural-sod`, Lemma `lem:zero-sector`
-/

@[expose] public section
