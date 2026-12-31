/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPointSpectrum
public import CubicBlowupAtoms.BlowupThreefoldSpectrum
public import CubicBlowupAtoms.BlowupPointODE
public import CubicBlowupAtoms.BlowupThreefoldODE
public import CubicBlowupAtoms.BlowupPointH1H2

/-!
# The point blow-ups of the cubic threefold and fourfold as one family

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Section
`sec:blowup`: the unified treatment of the point blow-up `Ṽ = Bl_p V` of a smooth cubic
`V ⊂ ℙ^{n+1}` of dimension `n ∈ {3, 4}`, with `m = n − 1` the index of `V`, `c₁(Ṽ) = m·x`,
`x = H − E`.

With `q = 1` and the mirror coordinate `s`, the ambient quantum ring of `Ṽ` is the quotient
`L · R_s` of the Batyrev ring `R_s = ℚ(s)[x, E]/(x^{m+2} − EL, (x + E)E − sL²)`, `L = 3x + 2E`.
On the points with `x ≠ 0`, `E = wx` with the quadric `quadW s w = 0`, which does not depend on
`m`, and `x^m = w(3 + 2w)`. So `T = x^m` is a root of the single polynomial

  `R_s(T) = (1 − 4s)²T² + (1 − 36s)T − 27s`,

and the nonzero eigenvalues `λ` of `c₁⋆` satisfy `(λ/m)^m ∈ {T₊, T₋}`, the roots of `R_s`. In the
variable `U = λ^m = m^m T` this is `P^{(m)}_s(U) = (1 − 4s)²U² + m^m(1 − 36s)U − 27m^{2m}s`, which
is `P_s` (`K3Atoms.BlowupPoint.PU`) for `m = 3` and `Q_s` (`K3Atoms.BlowupThreefold.QV`) for
`m = 2`. Every threshold of the spectrum is a statement about `T₊/T₋` and so is the same for
every `m`; the ratio `ρ = u₊/r_S` of the two radii satisfies `ρ^m = T₊/|T₋|`.

## Main definitions

* `RT s T`: the universal spectral polynomial `R_s(T)`; `gPolyT`, `gPolyM`: `T − w(3 + 2w)` and
  `U − m^m w(3 + 2w)` as polynomials in `w`;
* `Pm m s U`, `PmPoly m s`: `P^{(m)}_s(U)`, as a function and as an element of `R[X]`;
* `ratioPoly c s = c(1 − 36s)² − 27s(1 − 4s)²(1 − c)²`: the locus `T₊/|T₋| ∈ {c, 1/c}`;
* `IsRootsT s Tp Tm`: `Tp > 0 > Tm` are the roots of `R_s`;
* `IsSpecFam m s u r`: `u, r > 0` with `P^{(m)}_s(u^m) = P^{(m)}_s(−r^m) = 0`, so that the nonzero
  eigenvalues of `c₁⋆` are `u ζ_m^k` and `r e^{iπ/m} ζ_m^k`, `ζ_m = e^{2πi/m}`;
* `linT s T = (36s − 1)T + 54s`: the factor of the exponent equation of the Newton polygon.

## Main results

**Algebra, every `m`.**
* `resultant_quad_gT` (`Res_w(quad, T − w(3 + 2w)) = R_s(T)`), `elim_identityT`,
  `RT_of_quadW`, `discrim_RT` (`disc_T R_s = (1 + 12s)³`);
* `Pm_scale`, `Pm_mul_pow` (`P^{(m)}_s((mx)^m) = m^{2m} R_s(x^m)`), `resultant_quad_gm`,
  `discrim_Pm` (`= m^{2m}(1 + 12s)³`);
* `resultant_ratio` (`Res_U(P^{(m)}_s(U), P^{(m)}_s(−cU)) = −27m^{4m}s(1 − 4s)²(1 + c)² ·
  ratioPoly c s`), `ratioPoly_one`, `resultant_rho_one_fam`;
* `batyrev_annihilatorT`, `batyrev_annihilator_fam` (`L · (mx)² · P^{(m)}_s((mx)^m) = 0` in every
  ring with `x^{m+2} = EL`, `(x + E)E = sL²`; one certificate for all `m`),
  `batyrev_points_fam`;
* `bezoutT`, `no_common_rootT` (the exponent equation: `R_s` and `linT` have no common root,
  `(36s − 1)²R_s − (⋯)linT = 27s(1 + 12s)³`);
* `elim_critT`, `RT_crit` (the critical value of the mirror integral: if `v² + v = 3s`, then
  `v³/(v − 2s)²` is a root of `R_s`).

**Roots and thresholds, every `m ≥ 1`.**
* `existsT`, `RT_eq_zero_iff`, `rootsT_unique`, `vietaT_sum`, `vietaT_prod`;
* `Tp_lt_iff`, `Tp_eq_iff`, `Tp_gt_iff` (`T₊ ⋚ |T₋| ⟺ s ⋚ 1/36`), `ratio_iff`;
* `IsSpecFam.roots`, `isSpecFam_of_roots`, `exists_spec_fam`, `spec_fam_unique`;
* `fam_lt_iff`, `fam_eq_iff`, `fam_gt_iff` (`ρ ⋚ 1 ⟺ s ⋚ 1/36`, for every `m`), `fam_ratio_iff`
  (`ρ ∈ {k, 1/k} ⟺ ratioPoly (k^m) s = 0`);
* `fam_bridge` (`(u/m)^m`, `(r/m)^m` and `(u/r)^m` do not depend on `m`);
* `rootsT_sigma`, `fam_sigma` (closed forms in `ς = (1 + 12s)^{1/2}`: `T₊ = 9(ς − 1)/(2(2 − ς)²)`,
  `T₋ = −9(ς + 1)/(2(ς + 2)²)`, `ρ^m = (ς − 1)(ς + 2)²/((ς + 1)(2 − ς)²)`);
* `fam_rho_strictMono`, `fam_r_strictAnti`, `fam_rho_eq_unique` (`ρ` increases and `r_S`
  decreases strictly in `s`, for every `m`, so each level of `ρ` is reached at most once);
* `fam_critVal` (the minimum of the mirror integral: `(u₊/m)^m = v_c³/(v_c − 2s)²`).

**The cubic fourfold (`m = 3`) and the cubic threefold (`m = 2`).** The statements of
`CubicBlowupAtoms.BlowupPoint` and `CubicBlowupAtoms.BlowupThreefold` recovered from the family:
`Pm_three`, `Pm_two`, `isSpec_iff_fam`, `isSpec3_iff_fam`, `fourfold_resultant_quad_g`,
`threefold_resultant_quad_g3`, `fourfold_discrim`, `threefold_discrim`,
`fourfold_resultant_rho_one`, `fourfold_resultant_rho_two`, `threefold_resultant_rho_one3`,
`fourfold_batyrev_annihilator`, `threefold_batyrev_annihilator3`, `fourfold_batyrev_points`,
`threefold_batyrev_points3`, `fourfold_exists_spec`, `threefold_exists_spec`,
`fourfold_spec_unique`, `threefold_spec_unique`, `fourfold_lt_iff_lt_inv36`,
`fourfold_eq_iff_eq_inv36`, `fourfold_gt_iff_gt_inv36`, `fourfold_half_or_two_iff`,
`threefold_rho_eq_one_iff`, `rho_sq_eq_cube_fam`,
`fourfold_no_common_root`, `threefold_no_common_root`, `fourfold_critVal_eq_cube`,
`threefold_critVal_eq_sq`; and three new statements, `fourfold_rho_strictMono` and
`fourfold_r_strictAnti` for the fourfold and `threefold_rho_lt_one_iff` for the threefold.

## Implementation notes

`m` is a natural number and the statements on roots assume `m ≠ 0`; only `m ∈ {2, 3}` comes from
geometry. The window geometry (the directions `arg(u − u')` and the ordering of the slopes)
depends on `m` through the `m`-gon of the spectrum and is not unified here; it stays in
`CubicBlowupAtoms.BlowupPointSlopes` and `CubicBlowupAtoms.BlowupThreefoldSlopes`. The
characteristic polynomials and the Jordan block at `0` are not formalized (as in the two source
modules).

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Section `sec:blowup`
* arXiv:2608.12191v4, Lemma `lem:z3-symmetry`, which treats the cubic itself for `n ∈ {3, 4}` in
  the same way
-/

@[expose] public section

namespace K3Atoms.BlowupPointFamily

open Polynomial

/-! ### The universal polynomial -/

section Poly

variable {R : Type*} [CommRing R]

/-- The universal spectral polynomial `R_s(T) = (1 − 4s)²T² + (1 − 36s)T − 27s`, `T = (λ/m)^m`. -/
def RT (s T : R) : R := (1 - 4 * s) ^ 2 * T ^ 2 + (1 - 36 * s) * T - 27 * s

/-- `T − w(3 + 2w)` as a polynomial in `w`. -/
noncomputable def gPolyT (T : R) : R[X] := C (-2) * X ^ 2 + C (-3) * X + C T

/-- `P^{(m)}_s(U) = (1 − 4s)²U² + m^m(1 − 36s)U − 27m^{2m}s`, `U = λ^m`. -/
def Pm (m : ℕ) (s U : R) : R :=
  (1 - 4 * s) ^ 2 * U ^ 2 + (m : R) ^ m * (1 - 36 * s) * U - 27 * ((m : R) ^ m) ^ 2 * s

/-- `P^{(m)}_s` as a polynomial in `U`. -/
noncomputable def PmPoly (m : ℕ) (s : R) : R[X] :=
  C ((1 - 4 * s) ^ 2) * X ^ 2 + C ((m : R) ^ m * (1 - 36 * s)) * X + C (-27 * ((m : R) ^ m) ^ 2 * s)

/-- `U − m^m w(3 + 2w)` as a polynomial in `w`. -/
noncomputable def gPolyM (m : ℕ) (U : R) : R[X] :=
  C (-2 * (m : R) ^ m) * X ^ 2 + C (-3 * (m : R) ^ m) * X + C U

/-- `c(1 − 36s)² − 27s(1 − 4s)²(1 − c)²`: its zeros are the `s` with `T₊/|T₋| ∈ {c, 1/c}`. -/
def ratioPoly (c s : R) : R := c * (1 - 36 * s) ^ 2 - 27 * s * (1 - 4 * s) ^ 2 * (1 - c) ^ 2

/-- `(36s − 1)T + 54s`, the factor of the exponent equation on the Newton polygon. -/
def linT (s T : R) : R := (36 * s - 1) * T + 54 * s

/-- **`P^{(m)}_s(m^m T) = m^{2m} R_s(T)`.** -/
theorem Pm_scale (m : ℕ) (s T : R) : Pm m s ((m : R) ^ m * T) = ((m : R) ^ m) ^ 2 * RT s T := by
  simp only [Pm, RT]; ring

/-- **`P^{(m)}_s((mx)^m) = m^{2m} R_s(x^m)`.** -/
theorem Pm_mul_pow (m : ℕ) (s x : R) :
    Pm m s (((m : R) * x) ^ m) = ((m : R) ^ m) ^ 2 * RT s (x ^ m) := by
  rw [mul_pow, Pm_scale]

/-- **`Res_w(quad, T − w(3 + 2w)) = R_s(T)`**: the spectral polynomial is the resultant of the
`m`-independent quadric of `(x + E)E = sL²` and the relation `x^m = w(3 + 2w)`. -/
theorem resultant_quad_gT (s T : R) :
    resultant (BlowupPoint.quadPoly s) (gPolyT T) 2 2 = RT s T := by
  rw [BlowupPoint.quadPoly, gPolyT, BlowupPoint.resultant_quad, RT]; ring

/-- **`Res_w(quad, U − m^m w(3 + 2w)) = P^{(m)}_s(U)`.** -/
theorem resultant_quad_gm (m : ℕ) (s U : R) :
    resultant (BlowupPoint.quadPoly s) (gPolyM m U) 2 2 = Pm m s U := by
  rw [BlowupPoint.quadPoly, gPolyM, BlowupPoint.resultant_quad, Pm]; ring

/-- **The elimination identity behind the resultant:**
`A · quad + B · (T − w(3 + 2w)) = R_s(T)` with `A, B` linear in `w`. -/
theorem elim_identityT (s w T : R) :
    (-8 * T * s + 2 * T + 3 + (24 * s + 2) * w) * BlowupPoint.quadW s w +
      (16 * T * s ^ 2 - 8 * T * s + T - 72 * s ^ 2 - 18 * s + 1 +
        (-48 * s ^ 2 + 8 * s + 1) * w) * (T - w * (3 + 2 * w)) = RT s T := by
  simp only [BlowupPoint.quadW, RT]; ring

/-- **`T = w(3 + 2w)` is a root of `R_s` when `w` is a root of the quadric.** -/
theorem RT_of_quadW {s w : R} (h : BlowupPoint.quadW s w = 0) : RT s (w * (3 + 2 * w)) = 0 := by
  rw [← elim_identityT s w, h]; ring

/-- **`disc_T R_s = (1 + 12s)³`.** -/
theorem discrim_RT (s : R) :
    discrim ((1 - 4 * s) ^ 2) (1 - 36 * s) (-27 * s) = (1 + 12 * s) ^ 3 := by
  simp only [discrim]; ring

/-- **`disc_U P^{(m)}_s = m^{2m}(1 + 12s)³`.** -/
theorem discrim_Pm (m : ℕ) (s : R) :
    discrim ((1 - 4 * s) ^ 2) ((m : R) ^ m * (1 - 36 * s)) (-27 * ((m : R) ^ m) ^ 2 * s) =
      ((m : R) ^ m) ^ 2 * (1 + 12 * s) ^ 3 := by
  simp only [discrim]; ring

/-- `P^{(m)}_s(−cU)`. -/
theorem PmPoly_comp (m : ℕ) (s c : R) : (PmPoly m s).comp (C (-c) * X) =
    C (c ^ 2 * (1 - 4 * s) ^ 2) * X ^ 2 + C (-c * ((m : R) ^ m * (1 - 36 * s))) * X +
      C (-27 * ((m : R) ^ m) ^ 2 * s) := by
  simp only [PmPoly, add_comp, mul_comp, C_comp, X_pow_comp, X_comp, mul_pow]
  simp only [map_mul, map_neg, map_pow, map_sub, map_one, map_ofNat, map_natCast]
  ring

/-- **`Res_U(P^{(m)}_s(U), P^{(m)}_s(−cU)) = −27m^{4m}s(1 − 4s)²(1 + c)² ratioPoly c s`.** -/
theorem resultant_ratio (m : ℕ) (s c : R) :
    resultant (PmPoly m s) ((PmPoly m s).comp (C (-c) * X)) 2 2 =
      -27 * ((m : R) ^ m) ^ 4 * s * (1 - 4 * s) ^ 2 * (1 + c) ^ 2 * ratioPoly c s := by
  rw [PmPoly_comp, PmPoly, BlowupPoint.resultant_quad, ratioPoly]; ring

theorem ratioPoly_one (s : R) : ratioPoly 1 s = (1 - 36 * s) ^ 2 := by
  simp only [ratioPoly]; ring

/-- **`Res_U(P^{(m)}_s(U), P^{(m)}_s(−U)) = −108m^{4m}s(1 − 4s)²(1 − 36s)²`** (`ρ = 1`). -/
theorem resultant_rho_one_fam (m : ℕ) (s : R) :
    resultant (PmPoly m s) ((PmPoly m s).comp (C (-1) * X)) 2 2 =
      -108 * ((m : R) ^ m) ^ 4 * s * (1 - 4 * s) ^ 2 * (1 - 36 * s) ^ 2 := by
  rw [resultant_ratio, ratioPoly_one]; ring

end Poly

/-! ### The Batyrev ring, every `m` -/

/-- **`L · x² · R_s(X) = 0`** in any commutative ring with `x²X = EL` and `(x + E)E = sL²`
(`L = 3x + 2E`): one certificate, in which `X` stands for `x^m`. -/
theorem batyrev_annihilatorT {R : Type*} [CommRing R] (s x E X : R)
    (h1 : x ^ 2 * X = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * x ^ 2 * RT s X = 0 := by
  simp only [RT]
  linear_combination (32 * E * X * s ^ 2 - 16 * E * X * s + 2 * E * X - 12 * E * s + 3 * E +
      48 * X * s ^ 2 * x - 24 * X * s * x + 3 * X * x - 36 * s * x + 3 * x) * h1 +
    (-16 * E * X * s + 4 * E * X + 6 * E + 8 * X * x + 9 * x) * h2

/-- **`c₁⋆ = m x⋆` on `L · R_s` is annihilated by `λ² P^{(m)}_s(λ^m)`:** in any commutative ring
with the Batyrev relations `x^{m+2} = EL`, `(x + E)E = sL²` (`q = 1`, `L = 3x + 2E`),
`L · (mx)² · P^{(m)}_s((mx)^m) = 0`.

This is the polynomial half of the spectrum lemma, for every `m`; the characteristic polynomial
and the Jordan block are not formalized. -/
theorem batyrev_annihilator_fam {R : Type*} [CommRing R] (m : ℕ) (s x E : R)
    (h1 : x ^ (m + 2) = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * ((m : R) * x) ^ 2 * Pm m s (((m : R) * x) ^ m) = 0 := by
  have h1' : x ^ 2 * x ^ m = E * (3 * x + 2 * E) := by rw [← h1]; ring
  have key := batyrev_annihilatorT s x E (x ^ m) h1' h2
  rw [Pm_mul_pow]
  linear_combination ((m : R) ^ 2 * ((m : R) ^ m) ^ 2) * key

/-- **The points of `Spec R_s`, every `m`:** over a field of characteristic `0`, a solution
`(x, E)` of the Batyrev relations is `(0, 0)`, or has `x ≠ 0`, `w = E/x` a root of the
`m`-independent quadric `quadW`, `x^m = w(3 + 2w)`, and `R_s(x^m) = 0`. -/
theorem batyrev_points_fam {K : Type*} [Field K] [CharZero K] (m : ℕ) (s x E : K)
    (h1 : x ^ (m + 2) = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (x = 0 ∧ E = 0) ∨ (x ≠ 0 ∧ BlowupPoint.quadW s (E / x) = 0 ∧
      x ^ m = E / x * (3 + 2 * (E / x)) ∧ RT s (x ^ m) = 0) := by
  by_cases hx : x = 0
  · left
    subst hx
    refine ⟨rfl, ?_⟩
    have h0 : (0 : K) ^ (m + 2) = 0 := zero_pow (by omega)
    have : 2 * E ^ 2 = 0 := by rw [h0] at h1; linear_combination -h1
    simpa using this
  · right
    set w := E / x with hw
    have hE : E = w * x := by rw [hw]; field_simp
    have hq : BlowupPoint.quadW s w = 0 := by
      have : x ^ 2 * BlowupPoint.quadW s w = 0 := by
        rw [hE] at h2; simp only [BlowupPoint.quadW]; linear_combination h2
      simpa [hx] using this
    have hc : x ^ m = w * (3 + 2 * w) := by
      have : x ^ 2 * (x ^ m - w * (3 + 2 * w)) = 0 := by
        rw [hE] at h1; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx))
    exact ⟨hx, hq, hc, hc ▸ RT_of_quadW hq⟩

/-! ### The exponent equation and the critical value -/

section Field

variable {K : Type*} [Field K]

/-- **Bézout identity for `R_s` and `linT`:**
`(36s − 1)²R_s(T) − ((4s − 1)²(36s − 1)T − 864s³ − 864s² + 18s − 1) · linT(T) = 27s(1 + 12s)³`.
It gives the exponent `ν = −n/2` of the exponential solutions for every `m`. -/
theorem bezoutT (s T : K) :
    (36 * s - 1) ^ 2 * RT s T - ((4 * s - 1) ^ 2 * (36 * s - 1) * T +
      (-864 * s ^ 3 - 864 * s ^ 2 + 18 * s - 1)) * linT s T = 27 * s * (12 * s + 1) ^ 3 := by
  simp only [RT, linT]; ring

theorem no_common_rootT [CharZero K] {s T : K} (hs : s ≠ 0) (h12 : 12 * s + 1 ≠ 0)
    (hR : RT s T = 0) (hF : linT s T = 0) : False := by
  have := bezoutT s T
  rw [hR, hF] at this
  have : 27 * s * (12 * s + 1) ^ 3 = 0 := by rw [← this]; ring
  simp [hs, h12] at this

/-- **The elimination identity of the critical value:**
`A · (v² + v − 3s) + B · (T(v − 2s)² − v³) = s² R_s(T)`. -/
theorem elim_critT (s T v : K) :
    ((12 * T ^ 2 * s ^ 2 + T ^ 2 * s + 20 * T * s ^ 2 + T * s + 9 * s ^ 2) +
        (-4 * T ^ 2 * s - T ^ 2 + 4 * T * s ^ 2 - T + 3 * s) * v +
        (4 * T * s + T + 3 * s + 1) * v ^ 2) * (v ^ 2 + v - 3 * s) +
      ((4 * T * s ^ 2 + 7 * T * s + T + 6 * s + 1) + (4 * T * s + T + 3 * s + 1) * v) *
        (T * (v - 2 * s) ^ 2 - v ^ 3) = s ^ 2 * RT s T := by
  simp only [RT]; ring

/-- **The critical value is a root of `R_s`:** if `v² + v = 3s`, `s ≠ 0` and `v ≠ 2s`, then
`R_s(v³/(v − 2s)²) = 0`. -/
theorem RT_crit {s v : K} (hv : v ^ 2 + v = 3 * s) (hs : s ≠ 0) (h2 : v - 2 * s ≠ 0) :
    RT s (v ^ 3 / (v - 2 * s) ^ 2) = 0 := by
  have e := elim_critT s (v ^ 3 / (v - 2 * s) ^ 2) v
  have h3 : v ^ 3 / (v - 2 * s) ^ 2 * (v - 2 * s) ^ 2 - v ^ 3 = 0 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h2)]; ring
  have hq : v ^ 2 + v - 3 * s = 0 := by rw [hv]; ring
  rw [hq, h3] at e
  have : s ^ 2 * RT s (v ^ 3 / (v - 2 * s) ^ 2) = 0 := by rw [← e]; ring
  simpa [hs] using this

end Field

/-! ### Real roots and thresholds -/

/-- `Tp > 0 > Tm` are the two roots of `R_s`. -/
structure IsRootsT (s Tp Tm : ℝ) : Prop where
  Tp_pos : 0 < Tp
  Tm_neg : Tm < 0
  hp : RT s Tp = 0
  hm : RT s Tm = 0

/-- **Vieta:** `(1 − 4s)²(T₊ + T₋) = −(1 − 36s)`. -/
theorem vietaT_sum {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) :
    (1 - 4 * s) ^ 2 * (Tp + Tm) = -(1 - 36 * s) := by
  have hne : Tp - Tm ≠ 0 := by have := h.Tp_pos; have := h.Tm_neg; intro h'; linarith
  have : (Tp - Tm) * ((1 - 4 * s) ^ 2 * (Tp + Tm) + (1 - 36 * s)) = 0 := by
    have hp := h.hp; have hm := h.hm; simp only [RT] at hp hm; linear_combination hp - hm
  have := (mul_eq_zero.mp this).resolve_left hne
  linear_combination this

/-- **Vieta:** `(1 − 4s)² T₊T₋ = −27s`. -/
theorem vietaT_prod {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) :
    (1 - 4 * s) ^ 2 * (Tp * Tm) = -(27 * s) := by
  have hs := vietaT_sum h
  have := h.hp
  simp only [RT] at this
  linear_combination Tp * hs - this

/-- **`R_s` has a positive and a negative root for `0 < s < 1/4`.** -/
theorem existsT {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) : ∃ Tp Tm, IsRootsT s Tp Tm := by
  set a := (1 - 4 * s) ^ 2
  set b := 1 - 36 * s
  set c := -27 * s
  have ha : 0 < a := BlowupPoint.lead_pos h1
  have hc : c < 0 := by simp only [c]; linarith
  set D := b ^ 2 - 4 * a * c
  have hD : b ^ 2 < D := by simp only [D]; nlinarith
  have hsD : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (by nlinarith [sq_nonneg b])
  set Tp := (-b + Real.sqrt D) / (2 * a)
  set Tm := (-b - Real.sqrt D) / (2 * a)
  have hTp : 0 < Tp := by
    apply div_pos _ (by linarith); linarith [le_abs_self b]
  have hTm : Tm < 0 := by
    apply div_neg_of_neg_of_pos _ (by linarith); linarith [neg_le_abs b]
  have root : ∀ T, a * T ^ 2 + b * T + c = 0 ↔ T = Tp ∨ T = Tm := by
    intro T
    have := quadratic_eq_zero_iff (ne_of_gt ha) (s := Real.sqrt D) (by rw [discrim, hsq]) T
    rw [← this]; constructor <;> intro h <;> linear_combination h
  refine ⟨Tp, Tm, hTp, hTm, ?_, ?_⟩
  · have := (root Tp).mpr (Or.inl rfl)
    simp only [RT]; linear_combination this
  · have := (root Tm).mpr (Or.inr rfl)
    simp only [RT]; linear_combination this

/-- **The roots of `R_s` are `T₊` and `T₋`.** -/
theorem RT_eq_zero_iff {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (h1 : s < 1 / 4) (T : ℝ) :
    RT s T = 0 ↔ T = Tp ∨ T = Tm := by
  have ha := BlowupPoint.lead_pos h1
  have hs := vietaT_sum h
  have hp := vietaT_prod h
  have key : RT s T = (1 - 4 * s) ^ 2 * ((T - Tp) * (T - Tm)) := by
    simp only [RT]; linear_combination T * hs - hp
  rw [key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [ne_of_gt ha]

theorem rootsT_unique {s Tp Tm Tp' Tm' : ℝ} (h : IsRootsT s Tp Tm) (h' : IsRootsT s Tp' Tm')
    (h1 : s < 1 / 4) : Tp = Tp' ∧ Tm = Tm' := by
  have e1 := (RT_eq_zero_iff h h1 Tp').mp h'.hp
  have e2 := (RT_eq_zero_iff h h1 Tm').mp h'.hm
  have := h.Tp_pos; have := h.Tm_neg; have := h'.Tp_pos; have := h'.Tm_neg
  rcases e1 with e1 | e1
  · rcases e2 with e2 | e2
    · exfalso; linarith
    · exact ⟨e1.symm, e2.symm⟩
  · exfalso; linarith

/-- **`T₊ < |T₋| ⟺ s < 1/36`.** -/
theorem Tp_lt_iff {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (h1 : s < 1 / 4) :
    Tp < -Tm ↔ s < 1 / 36 := by
  have ha := BlowupPoint.lead_pos h1
  have hs := vietaT_sum h
  constructor
  · intro hlt; nlinarith
  · intro hlt; nlinarith

theorem Tp_eq_iff {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (h1 : s < 1 / 4) :
    Tp = -Tm ↔ s = 1 / 36 := by
  have ha := BlowupPoint.lead_pos h1
  have hs := vietaT_sum h
  constructor
  · intro he
    have : Tp + Tm = 0 := by linarith
    rw [this, mul_zero] at hs; linarith
  · intro hs'
    subst hs'
    have : Tp + Tm = 0 := by
      have h0 : (1 - 4 * (1 / 36 : ℝ)) ^ 2 * (Tp + Tm) = 0 := by rw [hs]; norm_num
      have h36 : (1 - 4 * (1 / 36 : ℝ)) ^ 2 ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h36
    linarith

theorem Tp_gt_iff {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (h1 : s < 1 / 4) :
    -Tm < Tp ↔ 1 / 36 < s := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, Tp_lt_iff h h1, ne_comm, Ne,
    Tp_eq_iff h h1, ne_comm, Ne]

/-- **`T₊/|T₋| ∈ {c, 1/c} ⟺ ratioPoly c s = 0`**: `(1 − 4s)⁴(T₊ + cT₋)(T₋ + cT₊) = ratioPoly c s`. -/
theorem ratio_iff {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (h1 : s < 1 / 4) (c : ℝ) :
    (Tp = c * -Tm ∨ -Tm = c * Tp) ↔ ratioPoly c s = 0 := by
  have ha := BlowupPoint.lead_pos h1
  have hs := vietaT_sum h
  have hp := vietaT_prod h
  have key : ((1 - 4 * s) ^ 2) ^ 2 * ((Tp + c * Tm) * (Tm + c * Tp)) = ratioPoly c s := by
    have e : ((1 - 4 * s) ^ 2) ^ 2 * ((Tp + c * Tm) * (Tm + c * Tp)) =
        c * ((1 - 4 * s) ^ 2 * (Tp + Tm)) ^ 2 +
          (1 - c) ^ 2 * (1 - 4 * s) ^ 2 * ((1 - 4 * s) ^ 2 * (Tp * Tm)) := by ring
    rw [e, hs, hp, ratioPoly]; ring
  have hne : ((1 - 4 * s) ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← key, mul_eq_zero, or_iff_right hne, mul_eq_zero]
  constructor
  · rintro (e | e)
    · left; linear_combination e
    · right; linear_combination -e
  · rintro (e | e)
    · left; linear_combination e
    · right; linear_combination -e

/-! ### The spectra of the family -/

/-- `u, r > 0` with `P^{(m)}_s(u^m) = P^{(m)}_s(−r^m) = 0`: the nonzero eigenvalues of `c₁⋆` on
`Bl_p V`, `dim V = m + 1`, are `ξ_k = uζ_m^k` (`u = u₊`) and `η_k = re^{iπ/m}ζ_m^{k+1}`
(`r = r_S`), and `ρ = u/r`. -/
structure IsSpecFam (m : ℕ) (s u r : ℝ) : Prop where
  u_pos : 0 < u
  r_pos : 0 < r
  hu : Pm m s (u ^ m) = 0
  hr : Pm m s (-r ^ m) = 0

/-- **The spectrum determines the roots of `R_s`:** `T₊ = (u/m)^m`, `T₋ = −(r/m)^m`. -/
theorem IsSpecFam.roots {m : ℕ} {s u r : ℝ} (h : IsSpecFam m s u r) (hm : m ≠ 0) :
    IsRootsT s ((u / m) ^ m) (-(r / m) ^ m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hM : ((m : ℝ) ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hm')
  have eu : u ^ m = (m : ℝ) ^ m * (u / m) ^ m := by rw [div_pow]; field_simp
  have er : -r ^ m = (m : ℝ) ^ m * (-(r / m) ^ m) := by rw [div_pow]; field_simp
  refine ⟨pow_pos (div_pos h.u_pos (by positivity)) _, ?_, ?_, ?_⟩
  · have := pow_pos (div_pos h.r_pos (show (0 : ℝ) < m by positivity)) m; linarith
  · have := h.hu; rw [eu, Pm_scale] at this; exact (mul_eq_zero.mp this).resolve_left hM
  · have := h.hr; rw [er, Pm_scale] at this; exact (mul_eq_zero.mp this).resolve_left hM

/-- **The roots of `R_s` give a spectrum for every `m ≥ 1`:** `u = mT₊^{1/m}`, `r = m|T₋|^{1/m}`. -/
theorem isSpecFam_of_roots {m : ℕ} {s Tp Tm : ℝ} (h : IsRootsT s Tp Tm) (hm : m ≠ 0) :
    IsSpecFam m s (m * Tp ^ ((m : ℝ)⁻¹)) (m * (-Tm) ^ ((m : ℝ)⁻¹)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hp := h.Tp_pos
  have hn : 0 < -Tm := by linarith [h.Tm_neg]
  refine ⟨mul_pos hm0 (Real.rpow_pos_of_pos hp _), mul_pos hm0 (Real.rpow_pos_of_pos hn _), ?_, ?_⟩
  · rw [Pm_mul_pow, Real.rpow_inv_natCast_pow hp.le hm, h.hp, mul_zero]
  · have e : -((m : ℝ) * (-Tm) ^ ((m : ℝ)⁻¹)) ^ m = (m : ℝ) ^ m * Tm := by
      rw [mul_pow, Real.rpow_inv_natCast_pow hn.le hm]; ring
    rw [e, Pm_scale, h.hm, mul_zero]

/-- **Existence of the spectrum, every `m ≥ 1`.** -/
theorem exists_spec_fam {m : ℕ} (hm : m ≠ 0) {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    ∃ u r, IsSpecFam m s u r := by
  obtain ⟨Tp, Tm, h⟩ := existsT h0 h1
  exact ⟨_, _, isSpecFam_of_roots h hm⟩

theorem div_pow_inj {m : ℕ} (hm : m ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a / m) ^ m = (b / m) ^ m) : a = b := by
  have hm0 : (0 : ℝ) < m := by positivity
  have := (pow_left_inj₀ (div_pos ha hm0).le (div_pos hb hm0).le hm).mp h
  field_simp at this; linarith

/-- **Uniqueness of the spectrum, every `m ≥ 1`.** -/
theorem spec_fam_unique {m : ℕ} (hm : m ≠ 0) {s u r u' r' : ℝ} (h : IsSpecFam m s u r)
    (h' : IsSpecFam m s u' r') (h1 : s < 1 / 4) : u = u' ∧ r = r' := by
  obtain ⟨e1, e2⟩ := rootsT_unique (h.roots hm) (h'.roots hm) h1
  exact ⟨div_pow_inj hm h.u_pos h'.u_pos e1, div_pow_inj hm h.r_pos h'.r_pos (by linarith)⟩

theorem lt_iff_div_pow {m : ℕ} (hm : m ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a < b ↔ (a / m) ^ m < (b / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by positivity
  rw [pow_lt_pow_iff_left₀ (div_pos ha hm0).le (div_pos hb hm0).le hm, div_lt_div_iff_of_pos_right hm0]

/-- **`ρ < 1 ⟺ s < 1/36`, for every `m ≥ 1`.** -/
theorem fam_lt_iff {m : ℕ} (hm : m ≠ 0) {s u r : ℝ} (h : IsSpecFam m s u r) (h1 : s < 1 / 4) :
    u < r ↔ s < 1 / 36 := by
  rw [lt_iff_div_pow hm h.u_pos h.r_pos, ← Tp_lt_iff (h.roots hm) h1, neg_neg]

/-- **`ρ = 1 ⟺ s = 1/36`, for every `m ≥ 1`.** -/
theorem fam_eq_iff {m : ℕ} (hm : m ≠ 0) {s u r : ℝ} (h : IsSpecFam m s u r) (h1 : s < 1 / 4) :
    u = r ↔ s = 1 / 36 := by
  rw [← Tp_eq_iff (h.roots hm) h1, neg_neg]
  constructor
  · rintro rfl; rfl
  · exact div_pow_inj hm h.u_pos h.r_pos

/-- **`ρ > 1 ⟺ s > 1/36`, for every `m ≥ 1`.** -/
theorem fam_gt_iff {m : ℕ} (hm : m ≠ 0) {s u r : ℝ} (h : IsSpecFam m s u r) (h1 : s < 1 / 4) :
    r < u ↔ 1 / 36 < s := by
  rw [lt_iff_div_pow hm h.r_pos h.u_pos, ← Tp_gt_iff (h.roots hm) h1, neg_neg]

/-- **`ρ ∈ {k, 1/k} ⟺ ratioPoly (k^m) s = 0`, for every `m ≥ 1` and `k > 0`.** -/
theorem fam_ratio_iff {m : ℕ} (hm : m ≠ 0) {s u r k : ℝ} (h : IsSpecFam m s u r) (h1 : s < 1 / 4)
    (hk : 0 < k) : (u = k * r ∨ r = k * u) ↔ ratioPoly (k ^ m) s = 0 := by
  have hm0 : (0 : ℝ) < m := by positivity
  rw [← ratio_iff (h.roots hm) h1, neg_neg]
  have e1 : (u / m) ^ m = k ^ m * (r / m) ^ m ↔ u = k * r := by
    rw [← mul_pow]
    constructor
    · intro e
      have := (pow_left_inj₀ (div_pos h.u_pos hm0).le
        (mul_pos hk (div_pos h.r_pos hm0)).le hm).mp e
      field_simp at this; linarith
    · rintro rfl; congr 1; ring
  have e2 : (r / m) ^ m = k ^ m * (u / m) ^ m ↔ r = k * u := by
    rw [← mul_pow]
    constructor
    · intro e
      have := (pow_left_inj₀ (div_pos h.r_pos hm0).le
        (mul_pos hk (div_pos h.u_pos hm0)).le hm).mp e
      field_simp at this; linarith
    · rintro rfl; congr 1; ring
  rw [e1, e2]

/-- **The bridge between the members of the family:** at the same `s`, `(u/m)^m`, `(r/m)^m` and
`ρ^m = (u/r)^m` do not depend on `m`. -/
theorem fam_bridge {m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) {s u r u' r' : ℝ}
    (h : IsSpecFam m s u r) (h' : IsSpecFam m' s u' r') (h1 : s < 1 / 4) :
    (u / m) ^ m = (u' / m') ^ m' ∧ (r / m) ^ m = (r' / m') ^ m' ∧ (u / r) ^ m = (u' / r') ^ m' := by
  obtain ⟨e1, e2⟩ := rootsT_unique (h.roots hm) (h'.roots hm') h1
  have e2' : (r / m) ^ m = (r' / m') ^ m' := by linarith
  refine ⟨e1, e2', ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hm0' : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm'
  have q : ∀ (n : ℕ) (a b : ℝ), (n : ℝ) ≠ 0 → b ≠ 0 → (a / b) ^ n = (a / n) ^ n / (b / n) ^ n :=
    fun n a b hn hb ↦ by rw [div_pow, div_pow, div_pow]; field_simp
  rw [q m u r hm0 h.r_pos.ne', q m' u' r' hm0' h'.r_pos.ne', e1, e2']

/-! ### Closed forms in `ς = (1 + 12s)^{1/2}` and monotonicity -/

/-- **The roots in `ς`:** with `ς² = 1 + 12s`, `1 < ς < 2`, `T₊ = 9(ς − 1)/(2(2 − ς)²)` and
`T₋ = −9(ς + 1)/(2(ς + 2)²)`. -/
theorem rootsT_sigma {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    IsRootsT s (9 * (Real.sqrt (1 + 12 * s) - 1) / (2 * (2 - Real.sqrt (1 + 12 * s)) ^ 2))
      (-(9 * (Real.sqrt (1 + 12 * s) + 1) / (2 * (Real.sqrt (1 + 12 * s) + 2) ^ 2))) := by
  obtain ⟨w1, w2, hw⟩ := BlowupThreefold.sqrt_mem h0 h1
  set w := Real.sqrt (1 + 12 * s)
  have hs : s = (w ^ 2 - 1) / 12 := by linarith
  have d1 : 2 - w ≠ 0 := by linarith
  have d2 : w + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_pos (by linarith); have : 0 < 2 - w := by linarith
    positivity
  · have : 0 < 9 * (w + 1) / (2 * (w + 2) ^ 2) := by
      apply div_pos (by linarith); positivity
    linarith
  · rw [hs]; simp only [RT]; field_simp; ring
  · rw [hs]; simp only [RT]; field_simp; ring

/-- **`(r/m)^m` and `ρ^m` in `ς`, every `m ≥ 1`:** `(r/m)^m = 9(ς + 1)/(2(ς + 2)²)` (the value
`rS2 ς / 4` of the function `K3Atoms.BlowupThreefold.rS2`) and
`(u/r)^m = ρ^m = (ς − 1)(ς + 2)²/((ς + 1)(2 − ς)²)`, the function
`K3Atoms.BlowupThreefold.rho2`. The companion value `(u/m)^m = 9(ς − 1)/(2(2 − ς)²)` is
`rootsT_sigma`. -/
theorem fam_sigma {m : ℕ} (hm : m ≠ 0) {s u r : ℝ} (h : IsSpecFam m s u r) (h0 : 0 < s)
    (h1 : s < 1 / 4) :
    (r / m) ^ m = BlowupThreefold.rS2 (Real.sqrt (1 + 12 * s)) / 4 ∧
      (u / r) ^ m = BlowupThreefold.rho2 (Real.sqrt (1 + 12 * s)) := by
  obtain ⟨w1, w2, -⟩ := BlowupThreefold.sqrt_mem h0 h1
  obtain ⟨e1, e2⟩ := rootsT_unique (h.roots hm) (rootsT_sigma h0 h1) h1
  set w := Real.sqrt (1 + 12 * s)
  have er : (r / m) ^ m = 9 * (w + 1) / (2 * (w + 2) ^ 2) := by linarith
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have d1 : 2 - w ≠ 0 := by linarith
  have d2 : w + 2 ≠ 0 := by linarith
  have d3 : w + 1 ≠ 0 := by linarith
  refine ⟨by rw [er, BlowupThreefold.rS2]; field_simp; norm_num, ?_⟩
  have q : (u / r) ^ m = (u / m) ^ m / (r / m) ^ m := by
    rw [div_pow, div_pow, div_pow]; field_simp
  rw [q, e1, er, BlowupThreefold.rho2]; field_simp

/-- **`ρ` increases strictly in `s`, for every `m ≥ 1`.** -/
theorem fam_rho_strictMono {m : ℕ} (hm : m ≠ 0) {s s' u r u' r' : ℝ} (h : IsSpecFam m s u r)
    (h' : IsSpecFam m s' u' r') (h0 : 0 < s) (hss : s < s') (h1 : s' < 1 / 4) :
    u / r < u' / r' := by
  obtain ⟨-, e⟩ := fam_sigma hm h h0 (by linarith)
  obtain ⟨-, e'⟩ := fam_sigma hm h' (by linarith) h1
  obtain ⟨a1, a2, -⟩ := BlowupThreefold.sqrt_mem h0 (by linarith : s < 1 / 4)
  obtain ⟨b1, b2, -⟩ := BlowupThreefold.sqrt_mem (by linarith : 0 < s') h1
  have hw : Real.sqrt (1 + 12 * s) < Real.sqrt (1 + 12 * s') :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hlt := BlowupThreefold.rho2_strictMonoOn ⟨a1, a2⟩ ⟨b1, b2⟩ hw
  rw [← e, ← e'] at hlt
  exact (pow_lt_pow_iff_left₀ (div_pos h.u_pos h.r_pos).le (div_pos h'.u_pos h'.r_pos).le hm).mp hlt

/-- **`r_S` decreases strictly in `s`, for every `m ≥ 1`.** -/
theorem fam_r_strictAnti {m : ℕ} (hm : m ≠ 0) {s s' u r u' r' : ℝ} (h : IsSpecFam m s u r)
    (h' : IsSpecFam m s' u' r') (h0 : 0 < s) (hss : s < s') (h1 : s' < 1 / 4) : r' < r := by
  obtain ⟨e, -⟩ := fam_sigma hm h h0 (by linarith)
  obtain ⟨e', -⟩ := fam_sigma hm h' (by linarith) h1
  obtain ⟨a1, a2, -⟩ := BlowupThreefold.sqrt_mem h0 (by linarith : s < 1 / 4)
  obtain ⟨b1, b2, -⟩ := BlowupThreefold.sqrt_mem (by linarith : 0 < s') h1
  have hw : Real.sqrt (1 + 12 * s) < Real.sqrt (1 + 12 * s') :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hlt := BlowupThreefold.rS2_strictAntiOn ⟨a1.le, a2.le⟩ ⟨b1.le, b2.le⟩ hw
  have : (r' / m) ^ m < (r / m) ^ m := by rw [e, e']; linarith
  exact (lt_iff_div_pow hm h'.r_pos h.r_pos).mpr this

/-- **Each level of `ρ` is reached at most once:** for every `m ≥ 1`, two `s` in `(0, 1/4)` with
the same `ρ` coincide. So the loci `ρ = k` are single points, as `s = 1/36` is for `k = 1`. -/
theorem fam_rho_eq_unique {m : ℕ} (hm : m ≠ 0) {s s' u r u' r' : ℝ} (h : IsSpecFam m s u r)
    (h' : IsSpecFam m s' u' r') (h0 : 0 < s) (h0' : 0 < s') (h1 : s < 1 / 4) (h1' : s' < 1 / 4)
    (he : u / r = u' / r') : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd he (fam_rho_strictMono hm h h' h0 hlt h1').ne
  · exact heq
  · exact absurd he.symm (fam_rho_strictMono hm h' h h0' hgt h1).ne

/-- **The minimum of the mirror integral, every `m ≥ 1`:** `(u₊/m)^m = v_c³/(v_c − 2s)²`,
`v_c = ((1 + 12s)^{1/2} − 1)/2` (the function `K3Atoms.BlowupPoint.uc`), so
`min W₀ = m (q v_c³/(v_c − 2s)²)^{1/m} = q^{1/m} u₊`. -/
theorem fam_critVal {m : ℕ} (hm : m ≠ 0) {s u r : ℝ} (h : IsSpecFam m s u r) (h0 : 0 < s)
    (h1 : s < 1 / 4) :
    (u / m) ^ m = BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2 := by
  have hc := BlowupPoint.uc_sq_add (s := s) (by linarith)
  have hlt := BlowupPoint.two_mul_lt_uc h0 h1
  have hpos : 0 < BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2 := by
    have : 0 < BlowupPoint.uc s := by linarith
    have : 0 < BlowupPoint.uc s - 2 * s := by linarith
    positivity
  have hR := RT_crit hc h0.ne' (by linarith)
  rcases (RT_eq_zero_iff (h.roots hm) h1 _).mp hR with e | e
  · exact e.symm
  · have := (h.roots hm).Tm_neg; linarith

/-! ### The fourfold (`m = 3`) and the threefold (`m = 2`) -/

section Members

variable {R : Type*} [CommRing R]

/-- **`P^{(3)}_s = P_s`**, the spectral polynomial of `Bl_p X`. -/
theorem Pm_three (s U : R) : Pm 3 s U = BlowupPoint.PU s U := by
  simp only [Pm, BlowupPoint.PU]; push_cast; ring

/-- **`P^{(2)}_s = Q_s`**, the spectral polynomial of `Bl_p Y`. -/
theorem Pm_two (s V : R) : Pm 2 s V = BlowupThreefold.QV s V := by
  simp only [Pm, BlowupThreefold.QV]; push_cast; ring

theorem PmPoly_three (s : R) : PmPoly 3 s = BlowupPoint.PPoly s := by
  unfold PmPoly BlowupPoint.PPoly
  rw [show ((3 : ℕ) : R) ^ 3 * (1 - 36 * s) = 27 * (1 - 36 * s) by push_cast; ring,
    show -27 * (((3 : ℕ) : R) ^ 3) ^ 2 * s = -19683 * s by push_cast; ring]

theorem PmPoly_two (s : R) : PmPoly 2 s = BlowupThreefold.QPoly s := by
  unfold PmPoly BlowupThreefold.QPoly
  rw [show ((2 : ℕ) : R) ^ 2 * (1 - 36 * s) = 4 * (1 - 36 * s) by push_cast; ring,
    show -27 * (((2 : ℕ) : R) ^ 2) ^ 2 * s = -432 * s by push_cast; ring]

/-- `Res_w(quad, U − 27w(3 + 2w)) = P_s(U)` (`K3Atoms.BlowupPoint.resultant_quad_g`), from the
family. -/
theorem fourfold_resultant_quad_g (s U : R) :
    resultant (BlowupPoint.quadPoly s) (BlowupPoint.gPoly U) 2 2 = BlowupPoint.PU s U := by
  have e : gPolyM 3 U = BlowupPoint.gPoly U := by
    unfold gPolyM BlowupPoint.gPoly
    rw [show -2 * ((3 : ℕ) : R) ^ 3 = -54 by push_cast; ring,
      show -3 * ((3 : ℕ) : R) ^ 3 = -81 by push_cast; ring]
  rw [← e, resultant_quad_gm, Pm_three]

/-- `Res_w(quad, V − 4w(3 + 2w)) = Q_s(V)` (`K3Atoms.BlowupThreefold.resultant_quad_g3`), from
the family. -/
theorem threefold_resultant_quad_g3 (s V : R) :
    resultant (BlowupPoint.quadPoly s) (BlowupThreefold.gPoly3 V) 2 2 = BlowupThreefold.QV s V := by
  have e : gPolyM 2 V = BlowupThreefold.gPoly3 V := by
    unfold gPolyM BlowupThreefold.gPoly3
    rw [show -2 * ((2 : ℕ) : R) ^ 2 = -8 by push_cast; ring,
      show -3 * ((2 : ℕ) : R) ^ 2 = -12 by push_cast; ring]
  rw [← e, resultant_quad_gm, Pm_two]

/-- `disc_U P_s = 729(1 + 12s)³`, from the family. -/
theorem fourfold_discrim (s : R) :
    discrim ((1 - 4 * s) ^ 2) (27 * (1 - 36 * s)) (-19683 * s) = 729 * (1 + 12 * s) ^ 3 := by
  have h := discrim_Pm (R := R) 3 s
  push_cast at h
  convert h using 2 <;> ring

/-- `disc_V Q_s = 16(1 + 12s)³`, from the family. -/
theorem threefold_discrim (s : R) :
    discrim ((1 - 4 * s) ^ 2) (4 * (1 - 36 * s)) (-432 * s) = 16 * (1 + 12 * s) ^ 3 := by
  have h := discrim_Pm (R := R) 2 s
  push_cast at h
  convert h using 2 <;> ring

/-- `Res_U(P_s(U), P_s(−U)) = −57395628 s(4s − 1)²(36s − 1)²`, from the family. -/
theorem fourfold_resultant_rho_one (s : R) :
    resultant (BlowupPoint.PPoly s) ((BlowupPoint.PPoly s).comp (-X)) 2 2 =
      -57395628 * s * (4 * s - 1) ^ 2 * (36 * s - 1) ^ 2 := by
  have e : (-X : R[X]) = C (-1) * X := by simp
  rw [e, ← PmPoly_three, resultant_rho_one_fam]; push_cast; ring

/-- `Res_U(P_s(U), P_s(−8U)) = 3¹⁹ s(4s − 1)² cubS(s)`, from the family (`c = 8`,
`ratioPoly 8 s = −cubS s`). -/
theorem fourfold_resultant_rho_two (s : R) :
    resultant (BlowupPoint.PPoly s) ((BlowupPoint.PPoly s).comp (C (-8) * X)) 2 2 =
      3 ^ 19 * s * (4 * s - 1) ^ 2 * BlowupPoint.cubS s := by
  rw [← PmPoly_three, resultant_ratio, ratioPoly, BlowupPoint.cubS]; push_cast; ring

/-- `Res_V(Q_s(V), Q_s(−V)) = −27648 s(4s − 1)²(36s − 1)²`, from the family. -/
theorem threefold_resultant_rho_one3 (s : R) :
    resultant (BlowupThreefold.QPoly s) ((BlowupThreefold.QPoly s).comp (-X)) 2 2 =
      -27648 * s * (4 * s - 1) ^ 2 * (36 * s - 1) ^ 2 := by
  have e : (-X : R[X]) = C (-1) * X := by simp
  rw [e, ← PmPoly_two, resultant_rho_one_fam]; push_cast; ring

/-- `L · (3x)² · P_s((3x)³) = 0` (`K3Atoms.BlowupPoint.batyrev_annihilator`), from the family. -/
theorem fourfold_batyrev_annihilator (s x E : R)
    (h1 : x ^ 5 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * (3 * x) ^ 2 * BlowupPoint.PU s ((3 * x) ^ 3) = 0 := by
  have := batyrev_annihilator_fam 3 s x E h1 h2
  rw [Pm_three] at this; push_cast at this; exact this

/-- `L · (2x)² · Q_s((2x)²) = 0` (`K3Atoms.BlowupThreefold.batyrev_annihilator3`), from the family. -/
theorem threefold_batyrev_annihilator3 (s x E : R)
    (h1 : x ^ 4 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * (2 * x) ^ 2 * BlowupThreefold.QV s ((2 * x) ^ 2) = 0 := by
  have := batyrev_annihilator_fam 2 s x E h1 h2
  rw [Pm_two] at this; push_cast at this; exact this

end Members

/-- The points of `Spec R_s` for the fourfold (`K3Atoms.BlowupPoint.batyrev_points`), from the
family. -/
theorem fourfold_batyrev_points {K : Type*} [Field K] [CharZero K] (s x E : K)
    (h1 : x ^ 5 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (x = 0 ∧ E = 0) ∨ (x ≠ 0 ∧ BlowupPoint.quadW s (E / x) = 0 ∧
      BlowupPoint.PU s ((3 * x) ^ 3) = 0) := by
  rcases batyrev_points_fam 3 s x E h1 h2 with h | ⟨hx, hq, -, hR⟩
  · exact Or.inl h
  · refine Or.inr ⟨hx, hq, ?_⟩
    have := Pm_mul_pow (R := K) 3 s x
    rw [Pm_three, hR, mul_zero] at this; push_cast at this; exact this

/-- The points of `Spec R_s` for the threefold (`K3Atoms.BlowupThreefold.batyrev_points3`), from
the family. -/
theorem threefold_batyrev_points3 {K : Type*} [Field K] [CharZero K] (s x E : K)
    (h1 : x ^ 4 = E * (3 * x + 2 * E)) (h2 : (x + E) * E = s * (3 * x + 2 * E) ^ 2) :
    (x = 0 ∧ E = 0) ∨ (x ≠ 0 ∧ BlowupPoint.quadW s (E / x) = 0 ∧
      BlowupThreefold.QV s ((2 * x) ^ 2) = 0) := by
  rcases batyrev_points_fam 2 s x E h1 h2 with h | ⟨hx, hq, -, hR⟩
  · exact Or.inl h
  · refine Or.inr ⟨hx, hq, ?_⟩
    have := Pm_mul_pow (R := K) 2 s x
    rw [Pm_two, hR, mul_zero] at this; push_cast at this; exact this

/-- **`IsSpec` is the `m = 3` member of the family.** -/
theorem isSpec_iff_fam {s u r : ℝ} : BlowupPoint.IsSpec s u r ↔ IsSpecFam 3 s u r := by
  constructor
  · intro h; exact ⟨h.u_pos, h.r_pos, by rw [Pm_three]; exact h.hu, by rw [Pm_three]; exact h.hr⟩
  · intro h; exact ⟨h.u_pos, h.r_pos, by rw [← Pm_three]; exact h.hu, by rw [← Pm_three]; exact h.hr⟩

/-- **`IsSpec3` is the `m = 2` member of the family.** -/
theorem isSpec3_iff_fam {s u r : ℝ} : BlowupThreefold.IsSpec3 s u r ↔ IsSpecFam 2 s u r := by
  constructor
  · intro h; exact ⟨h.u_pos, h.r_pos, by rw [Pm_two]; exact h.hu, by rw [Pm_two]; exact h.hr⟩
  · intro h; exact ⟨h.u_pos, h.r_pos, by rw [← Pm_two]; exact h.hu, by rw [← Pm_two]; exact h.hr⟩

/-- `K3Atoms.BlowupPoint.exists_spec`, from the family. -/
theorem fourfold_exists_spec {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    ∃ u r, BlowupPoint.IsSpec s u r := by
  obtain ⟨u, r, h⟩ := exists_spec_fam (by norm_num : (3 : ℕ) ≠ 0) h0 h1
  exact ⟨u, r, isSpec_iff_fam.mpr h⟩

/-- `K3Atoms.BlowupThreefold.exists_spec3`, from the family. -/
theorem threefold_exists_spec {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 4) :
    ∃ u r, BlowupThreefold.IsSpec3 s u r := by
  obtain ⟨u, r, h⟩ := exists_spec_fam (by norm_num : (2 : ℕ) ≠ 0) h0 h1
  exact ⟨u, r, isSpec3_iff_fam.mpr h⟩

/-- `K3Atoms.BlowupPoint.spec_unique`, from the family. -/
theorem fourfold_spec_unique {s u r u' r' : ℝ} (h : BlowupPoint.IsSpec s u r)
    (h' : BlowupPoint.IsSpec s u' r') (h1 : s < 1 / 4) : u = u' ∧ r = r' :=
  spec_fam_unique (by norm_num) (isSpec_iff_fam.mp h) (isSpec_iff_fam.mp h') h1

/-- `K3Atoms.BlowupThreefold.spec3_unique`, from the family. -/
theorem threefold_spec_unique {s u r u' r' : ℝ} (h : BlowupThreefold.IsSpec3 s u r)
    (h' : BlowupThreefold.IsSpec3 s u' r') (h1 : s < 1 / 4) : u = u' ∧ r = r' :=
  spec_fam_unique (by norm_num) (isSpec3_iff_fam.mp h) (isSpec3_iff_fam.mp h') h1

/-- `K3Atoms.BlowupPoint.lt_iff_lt_inv36`, from the family. -/
theorem fourfold_lt_iff_lt_inv36 {s u r : ℝ} (h : BlowupPoint.IsSpec s u r) (h1 : s < 1 / 4) :
    u < r ↔ s < 1 / 36 :=
  fam_lt_iff (by norm_num) (isSpec_iff_fam.mp h) h1

/-- `K3Atoms.BlowupPoint.eq_iff_eq_inv36`, from the family. -/
theorem fourfold_eq_iff_eq_inv36 {s u r : ℝ} (h : BlowupPoint.IsSpec s u r) (h1 : s < 1 / 4) :
    u = r ↔ s = 1 / 36 :=
  fam_eq_iff (by norm_num) (isSpec_iff_fam.mp h) h1

/-- `K3Atoms.BlowupPoint.gt_iff_gt_inv36`, from the family. -/
theorem fourfold_gt_iff_gt_inv36 {s u r : ℝ} (h : BlowupPoint.IsSpec s u r) (h1 : s < 1 / 4) :
    r < u ↔ 1 / 36 < s :=
  fam_gt_iff (by norm_num) (isSpec_iff_fam.mp h) h1

/-- `K3Atoms.BlowupPoint.half_or_two_iff` (`ρ ∈ {1/2, 2} ⟺ cubS(s) = 0`), from the family:
`k = 2`, `ratioPoly 8 s = −cubS s`. -/
theorem fourfold_half_or_two_iff {s u r : ℝ} (h : BlowupPoint.IsSpec s u r) (h1 : s < 1 / 4) :
    (u = 2 * r ∨ r = 2 * u) ↔ BlowupPoint.cubS s = 0 := by
  rw [fam_ratio_iff (by norm_num) (isSpec_iff_fam.mp h) h1 (by norm_num : (0 : ℝ) < 2)]
  have e : ratioPoly ((2 : ℝ) ^ 3) s = -BlowupPoint.cubS s := by
    simp only [ratioPoly, BlowupPoint.cubS]; ring
  rw [e, neg_eq_zero]

/-- `K3Atoms.BlowupThreefold.rho_eq_one_iff`, from the family. -/
theorem threefold_rho_eq_one_iff {s u r : ℝ} (h : BlowupThreefold.IsSpec3 s u r) (h1 : s < 1 / 4) :
    u = r ↔ s = 1 / 36 :=
  fam_eq_iff (by norm_num) (isSpec3_iff_fam.mp h) h1

/-- **`ρ < 1 ⟺ s < 1/36` for the threefold**, from the family. -/
theorem threefold_rho_lt_one_iff {s u r : ℝ} (h : BlowupThreefold.IsSpec3 s u r) (h1 : s < 1 / 4) :
    u < r ↔ s < 1 / 36 :=
  fam_lt_iff (by norm_num) (isSpec3_iff_fam.mp h) h1

/-- **`ρ_Y² = ρ_X³`** (`K3Atoms.BlowupThreefold.rho_sq_eq_cube`), from the family bridge. -/
theorem rho_sq_eq_cube_fam {s u r u' r' : ℝ} (h : BlowupPoint.IsSpec s u r)
    (h' : BlowupThreefold.IsSpec3 s u' r') (h1 : s < 1 / 4) :
    u' ^ 2 = 4 * u ^ 3 / 27 ∧ r' ^ 2 = 4 * r ^ 3 / 27 ∧ (u' / r') ^ 2 = (u / r) ^ 3 := by
  obtain ⟨e1, e2, e3⟩ := fam_bridge (by norm_num) (by norm_num) (isSpec_iff_fam.mp h)
    (isSpec3_iff_fam.mp h') h1
  push_cast at e1 e2 e3
  refine ⟨?_, ?_, e3.symm⟩
  · rw [div_pow, div_pow] at e1; field_simp at e1; linarith
  · rw [div_pow, div_pow] at e2; field_simp at e2; linarith

/-- **`ρ_X` increases strictly in `s`** (new for the fourfold, for which the separate treatment
gives only the limits `ρ → 0`, `∞`). -/
theorem fourfold_rho_strictMono {s s' u r u' r' : ℝ} (h : BlowupPoint.IsSpec s u r)
    (h' : BlowupPoint.IsSpec s' u' r') (h0 : 0 < s) (hss : s < s') (h1 : s' < 1 / 4) :
    u / r < u' / r' :=
  fam_rho_strictMono (by norm_num) (isSpec_iff_fam.mp h) (isSpec_iff_fam.mp h') h0 hss h1

/-- **`r_S` decreases strictly in `s` for the fourfold** (new for the fourfold). -/
theorem fourfold_r_strictAnti {s s' u r u' r' : ℝ} (h : BlowupPoint.IsSpec s u r)
    (h' : BlowupPoint.IsSpec s' u' r') (h0 : 0 < s) (hss : s < s') (h1 : s' < 1 / 4) : r' < r :=
  fam_r_strictAnti (by norm_num) (isSpec_iff_fam.mp h) (isSpec_iff_fam.mp h') h0 hss h1

/-- The exponent equation of the fourfold (`K3Atoms.BlowupPoint.no_common_root`), from the
family: `sexS s c = 729 R_s(−c³/27)` and `linF s c = −27 linT(−c³/27)`. -/
theorem fourfold_no_common_root {K : Type*} [Field K] [CharZero K] {s c : K} (hs : s ≠ 0)
    (h12 : 12 * s + 1 ≠ 0) (hS : BlowupPoint.sexS s c = 0) (hF : BlowupPoint.linF s c = 0) :
    False := by
  refine no_common_rootT (T := -c ^ 3 / 27) hs h12 ?_ ?_
  · have e : BlowupPoint.sexS s c = 729 * RT s (-c ^ 3 / 27) := by
      simp only [BlowupPoint.sexS, RT]; ring
    rw [e] at hS; simpa using hS
  · have e : BlowupPoint.linF s c = -27 * linT s (-c ^ 3 / 27) := by
      simp only [BlowupPoint.linF, linT]; ring
    rw [e] at hF; simpa using hF

/-- The exponent equation of the threefold (`K3Atoms.BlowupThreefold.no_common_root3`), from the
family: `quartS s c = 16 R_s(c²/4)` and `linF3 s c = 4 linT(c²/4)`. -/
theorem threefold_no_common_root {K : Type*} [Field K] [CharZero K] {s c : K} (hs : s ≠ 0)
    (h12 : 12 * s + 1 ≠ 0) (hS : BlowupThreefold.quartS s c = 0)
    (hF : BlowupThreefold.linF3 s c = 0) : False := by
  refine no_common_rootT (T := c ^ 2 / 4) hs h12 ?_ ?_
  · have e : BlowupThreefold.quartS s c = 16 * RT s (c ^ 2 / 4) := by
      simp only [BlowupThreefold.quartS, BlowupThreefold.QV, RT]; ring
    rw [e] at hS; simpa using hS
  · have e : BlowupThreefold.linF3 s c = 4 * linT s (c ^ 2 / 4) := by
      simp only [BlowupThreefold.linF3, linT]; ring
    rw [e] at hF; simpa using hF

/-- The critical value of the fourfold mirror (`27u_c³/(u_c − 2s)² = u₊³`,
`K3Atoms.BlowupPoint.critVal_eq_cube`), from the family. -/
theorem fourfold_critVal_eq_cube {s u r : ℝ} (h : BlowupPoint.IsSpec s u r) (h0 : 0 < s)
    (h1 : s < 1 / 4) :
    27 * BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2 = u ^ 3 := by
  have e := fam_critVal (by norm_num) (isSpec_iff_fam.mp h) h0 h1
  push_cast at e
  rw [div_pow] at e
  have : u ^ 3 = 27 * (BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2) := by
    rw [← e]; norm_num; field_simp
  rw [this]; ring

/-- The critical value of the threefold mirror (`4u_c³/(u_c − 2s)² = u₊²`,
`K3Atoms.BlowupThreefold.critVal3_eq`), from the family. -/
theorem threefold_critVal_eq_sq {s u r : ℝ} (h : BlowupThreefold.IsSpec3 s u r) (h0 : 0 < s)
    (h1 : s < 1 / 4) :
    4 * BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2 = u ^ 2 := by
  have e := fam_critVal (by norm_num) (isSpec3_iff_fam.mp h) h0 h1
  push_cast at e
  rw [div_pow] at e
  have : u ^ 2 = 4 * (BlowupPoint.uc s ^ 3 / (BlowupPoint.uc s - 2 * s) ^ 2) := by
    rw [← e]; norm_num; field_simp
  rw [this]; ring

end K3Atoms.BlowupPointFamily
