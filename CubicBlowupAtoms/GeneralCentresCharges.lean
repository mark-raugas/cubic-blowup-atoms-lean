/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# General centres: the charges on a plane cubic and on a K3 surface of degree 6

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the section on
two centres with trivial canonical bundle, beyond arXiv:2608.12191: Proposition
`gc:prop:cubicE-charge` (the charge on the copies of `D^b(C)` for a plane cubic `C`, the constant
`κ = ±3`), Lemmas `gc:lem:cubicE-slice` and `gc:lem:k3-slice` (the slices `s → 0`), Proposition
`gc:prop:k3-charge` (the charge on `Φ₀D^b(S)` for a K3 surface `S` of degree `6`, the Mukai form),
the paragraph after it that the Euler pairing forces the constant `1/3`, and Corollary `gc:cor:k3-S`
(the K3 component: the `(−2)`-classes on `Re τ_S = 1/2`).

The analytic inputs stay hypotheses: Hypothesis (E) and the parametric asymptotic expansion
enter only through their conclusions used in the proofs, collected in `CopyChargeData`
(leading coefficients `c^pt = A F`, `c^{O_C} = −A F (3τ_H + κ)`, the expansion
`τ_H(x) = log(x/27)/(2πi) + o(1)` at `x = −27εis`, and the limit of the slice Lemma).

## Main results

* `log_neg_I_mul`, `log_I_mul`: `log(∓is) = log s ∓ iπ/2` for `s > 0`;
* `CopyChargeData.kappa_eq`: `κ = 3ε`; `kappa_copy_zero` (`κ = 3`, the copy `Φ₀`, `x = −27is`),
  `kappa_copy_one` (`κ = −3`, the copy `Φ₁`, `x = +27is`); `CopyChargeData.coeff_eq`: the leading
  coefficient of a class of rank `rk` and degree `deg` is `A F (deg − τ_C rk)`,
  `τ_C = 3τ_H + κ`;
* `chiP2`, `chiP2_values` (`χ(ℙ², O(k)) = 1, 0, 0, 1` for `k = 0, −1, −2, −3`),
  `slice_euler`: the Euler characteristics of the slice Lemma are `(−e^{−2πih}, 0)` for `m = 0`
  and `(0, e^{2πih})` for `m = 1`; `slice_ratio`, `kappa_arith`;
* `mukai`, `mukai_exp` (`(e^{th}, v(O_S(b))) = −3(t − b)² − 1`, `h² = 6`), `chi_OS`
  (`χ(O_S(a), O_S(b)) = 2 + 3(a − b)²`), `k3_charge_mukai`, `k3_charge_of_slice`;
* `mukai_from_gamma` (the coefficient of `h²` in `s^{−h}Γ̂_S e^{2πibh}`, and the coefficient
  arithmetic behind `Γ(1 + h)⁵/(Γ(1 + 2h)Γ(1 + 3h)) = 1 − 4ζ(2)h²` mod `h³`);
* `fibre_integral` (`(g(h, h) − g(h, 0))/h` is the coefficient of `ξ` modulo `ξ(ξ − h)`),
  `fibre_exp`, `fibre_chern` (the fibre integral of the Chern character of `G^{(m)}_a`);
* `polar_disc` (`B(p_a, p_b) = −2A²((a − b)² + 2κ)`), `kappa_of_euler` (`κ = 1/3`);
* `minus_two_classes` (`Im(e^{τ_S h}, δ) = 3y(2d − r)` on `τ_S = 1/2 + iy`; the only `(−2)`-classes
  with vanishing imaginary part are `±(2, h, 2)` (for `y ≠ 0`), with value `±(6y² − 1/2)`),
  `no_zero_on_line`.

## References

* [Bri08] T. Bridgeland, *Stability conditions on K3 surfaces*, Duke Math. J. 141 (2008).
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.Charges

open Complex Filter Topology
open scoped Real

/-! ### The plane cubic: `κ = ±3` -/

/-- **`log(−is) = log s − iπ/2`** for `s > 0`. -/
theorem log_neg_I_mul {s : ℝ} (hs : 0 < s) :
    Complex.log (-I * s) = Real.log s - π / 2 * I := by
  have e : -I * (s : ℂ) = (s : ℂ) * (-I) := by ring
  apply Complex.ext
  · rw [Complex.log_re, e, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    simp
  · rw [Complex.log_im, e, arg_ofReal_mul hs, arg_neg_I]
    simp

/-- **`log(is) = log s + iπ/2`** for `s > 0`. -/
theorem log_I_mul {s : ℝ} (hs : 0 < s) : Complex.log (I * s) = Real.log s + π / 2 * I := by
  have e : I * (s : ℂ) = (s : ℂ) * I := by ring
  apply Complex.ext
  · rw [Complex.log_re, e, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    simp
  · rw [Complex.log_im, e, arg_ofReal_mul hs, arg_I]
    simp

/-- The conclusions of Hypothesis (E) used for the copy `Φ_m D^b(C)` of a plane cubic `C`
(`ε = 1` for `m = 0`, `x = −27is`; `ε = −1` for `m = 1`, `x = +27is`), as functions of
`s ∈ (0, ε₀)`: the leading coefficients `c^pt = A F` and `c^{O_C} = −A F (3τ_H + κ)` (from the
monodromy `τ_H ↦ τ_H + 1` and `[O_C] ↦ [O_C] − 3[pt]`), the expansion of the Schwarz map
`τ_H(x) = log(x/27)/(2πi) + o(1)`, and the slice limit
`−c^{O_C}/c^pt → 3 log s/(2πi) + 9ε/4`.

Follow-on paper: `gc:prop:cubicE-charge` -/
structure CopyChargeData (ε : ℝ) where
  /-- The constant `A`. -/
  A : ℂ
  /-- The constant `κ`. -/
  κ : ℂ
  /-- `F(x(s))`. -/
  F : ℝ → ℂ
  /-- `τ_H(x(s))`. -/
  τ : ℝ → ℂ
  /-- The leading coefficient of the point class. -/
  cpt : ℝ → ℂ
  /-- The leading coefficient of `[O_C]`. -/
  cOC : ℝ → ℂ
  hA : A ≠ 0
  hF : ∀ s : ℝ, 0 < s → F s ≠ 0
  cpt_eq : ∀ s : ℝ, 0 < s → cpt s = A * F s
  cOC_eq : ∀ s : ℝ, 0 < s → cOC s = -(A * F s) * (3 * τ s + κ)
  tau_asymp : Tendsto (fun s : ℝ ↦ τ s - Complex.log (-(ε : ℂ) * I * s) / (2 * π * I))
    (𝓝[>] 0) (𝓝 0)
  slice : Tendsto (fun s : ℝ ↦ -cOC s / cpt s - (3 * Real.log s / (2 * π * I) + ε * 9 / 4))
    (𝓝[>] 0) (𝓝 0)

namespace CopyChargeData

variable {ε : ℝ}

/-- **`κ = 3ε`**: the slice limit and the expansion of `τ_H` at `x = −27εis` fix the constant.

Follow-on paper: `gc:prop:cubicE-charge` -/
theorem kappa_eq (D : CopyChargeData ε) (hε : ε = 1 ∨ ε = -1) : D.κ = 3 * ε := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    simp [I_ne_zero, Real.pi_ne_zero]
  -- `log(x/27)/(2πi) = log s/(2πi) − ε/4` for `s > 0`
  have hlog : ∀ s : ℝ, 0 < s →
      Complex.log (-(ε : ℂ) * I * s) / (2 * π * I) = Real.log s / (2 * π * I) - ε / 4 := by
    intro s hs
    rcases hε with rfl | rfl
    · rw [show -((1 : ℝ) : ℂ) * I * s = -I * s by push_cast; ring, log_neg_I_mul hs]
      field_simp; push_cast; ring_nf
    · rw [show -((-1 : ℝ) : ℂ) * I * s = I * s by push_cast; ring, log_I_mul hs]
      field_simp; push_cast; ring_nf
  -- on `s > 0` the slice expression is `3(τ − log(x/27)/(2πi)) + κ − 3ε`
  have key : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      -D.cOC s / D.cpt s - (3 * Real.log s / (2 * π * I) + ε * 9 / 4) =
        3 * (D.τ s - Complex.log (-(ε : ℂ) * I * s) / (2 * π * I)) + (D.κ - 3 * ε) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hA := D.hA
    have hF := D.hF s hs
    rw [D.cOC_eq s hs, D.cpt_eq s hs, hlog s hs]
    field_simp
    ring
  have h2 : Tendsto (fun s : ℝ ↦
      3 * (D.τ s - Complex.log (-(ε : ℂ) * I * s) / (2 * π * I)) + (D.κ - 3 * ε))
      (𝓝[>] 0) (𝓝 (3 * 0 + (D.κ - 3 * ε))) :=
    (D.tau_asymp.const_mul 3).add tendsto_const_nhds
  have h1 := D.slice.congr' key
  have := tendsto_nhds_unique h1 h2
  simp only [mul_zero, zero_add] at this
  linear_combination -this

/-- **The leading coefficient of a class of `D^b(C)`** of rank `rk` and degree `deg`
(`[G] = rk[O_C] + deg[pt]`) is `A F (deg − τ_C rk)`, `τ_C = 3τ_H + κ`.

Follow-on paper: `gc:prop:cubicE-charge` -/
theorem coeff_eq (D : CopyChargeData ε) {s : ℝ} (hs : 0 < s) (rk deg : ℂ) :
    rk * D.cOC s + deg * D.cpt s = D.A * D.F s * (deg - (3 * D.τ s + D.κ) * rk) := by
  rw [D.cOC_eq s hs, D.cpt_eq s hs]; ring

end CopyChargeData

/-- **`κ = 3` for the copy `Φ₀ D^b(C)`** (`x = −27is`, `τ_C = 3τ_H + 3`).

Follow-on paper: `gc:prop:cubicE-charge` -/
theorem kappa_copy_zero (D : CopyChargeData 1) : D.κ = 3 := by
  simpa using D.kappa_eq (Or.inl rfl)

/-- **`κ = −3` for the copy `Φ₁ D^b(C)`** (`x = +27is`, `τ_C = 3τ_H − 3`).

Follow-on paper: `gc:prop:cubicE-charge` -/
theorem kappa_copy_one (D : CopyChargeData (-1)) : D.κ = -3 := by
  simpa using D.kappa_eq (Or.inr rfl)

/-- `χ(ℙ², O(k)) = (k + 1)(k + 2)/2`. -/
def chiP2 (k : ℚ) : ℚ := (k + 1) * (k + 2) / 2

/-- **`χ(ℙ², O) = 1`, `χ(ℙ², O(−1)) = χ(ℙ², O(−2)) = 0`, `χ(ℙ², O(−3)) = 1`.**

Follow-on paper: `gc:lem:cubicE-slice` -/
theorem chiP2_values : chiP2 0 = 1 ∧ chiP2 (-1) = 0 ∧ chiP2 (-2) = 0 ∧ chiP2 (-3) = 1 := by
  norm_num [chiP2]

/-- **The Euler characteristics of the slice Lemma for the plane cubic:** with
`w = e^{−2πih}`, the term of `e^{2i/z}` is `χ(O(−1−m)) − w χ(O(−m))` and that of `e^{−2i/z}` is
`w^{−m}(χ(O(−2−m)) − w χ(O(−1−m)))`: `(−w, 0)` for `m = 0`, `(0, w^{−1})` for `m = 1`.

Follow-on paper: `gc:lem:cubicE-slice` -/
theorem slice_euler (w : ℂ) :
    ((chiP2 (-1) : ℂ) - w * chiP2 0 = -w ∧ (chiP2 (-2) : ℂ) - w * chiP2 (-1) = 0) ∧
    ((chiP2 (-2) : ℂ) - w * chiP2 (-1) = 0 ∧
      w⁻¹ * ((chiP2 (-3) : ℂ) - w * chiP2 (-2)) = w⁻¹) := by
  obtain ⟨h0, h1, h2, h3⟩ := chiP2_values
  simp only [h0, h1, h2, h3]
  push_cast
  refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- **The slice ratio:** with `∫_C h = 3`, `∫_C (1 − h log s)(1 ∓ (3πi/2)h) = −3 log s ∓ 9πi/2`,
and `−(−3 log s ∓ 9πi/2)/(2πi) = 3 log s/(2πi) ± 9/4`.

Follow-on paper: `gc:lem:cubicE-slice` -/
theorem slice_ratio (L : ℂ) (σ : ℂ) :
    -(-3 * L - σ * 9 * π * I / 2) / (2 * π * I) = 3 * L / (2 * π * I) + σ * 9 / 4 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- **`3 log s/(2πi) ± 9/4 = 3(log s/(2πi) ∓ 1/4) ± 3`**, i.e. `κ = ±3`.

Follow-on paper: `gc:prop:cubicE-charge` -/
theorem kappa_arith (L σ : ℂ) : 3 * L + σ * 9 / 4 = 3 * (L - σ / 4) + 3 * σ := by ring

/-! ### The K3 surface of degree 6: the Mukai form -/

/-- The Mukai pairing `((r, d, e), (r', d', e')) = 6dd' − re' − r'e` on `(r, dh, e)`,
`h² = 6`. -/
def mukai {R : Type*} [CommRing R] (v w : R × R × R) : R :=
  6 * v.2.1 * w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

/-- `e^{th} = (1, t, 3t²)`. -/
def expH {R : Type*} [CommRing R] (t : R) : R × R × R := (1, t, 3 * t ^ 2)

/-- `v(O_S(b)) = (1, b, 3b² + 1)`. -/
def vOS {R : Type*} [CommRing R] (b : R) : R × R × R := (1, b, 3 * b ^ 2 + 1)

/-- **`(e^{th}, v(O_S(b))) = −3(t − b)² − 1`.**

Follow-on paper: `gc:prop:k3-charge` -/
theorem mukai_exp {R : Type*} [CommRing R] (t b : R) : mukai (expH t) (vOS b) = -3 * (t - b) ^ 2 - 1 := by
  simp only [mukai, expH, vOS]; ring

/-- **`χ(O_S(a), O_S(b)) = −(v(O_S(a)), v(O_S(b))) = 2 + 3(a − b)²`.**

Follow-on paper: `gc:prop:k3-charge` (the paragraph after it) -/
theorem chi_OS {R : Type*} [CommRing R] (a b : R) : -mukai (vOS a) (vOS b) = 2 + 3 * (a - b) ^ 2 := by
  simp only [mukai, vOS]; ring

/-- **The two forms of the charge on `Φ₀D^b(S)`:**
`96π⁵i((t + 1 − 3m − a)² + 1/3) = −32π⁵i (e^{t_m h}, v(O_S(a)))`, `t_m = t + 1 − 3m`.

Follow-on paper: `gc:prop:k3-charge` -/
theorem k3_charge_mukai (t m a : ℂ) :
    96 * π ^ 5 * I * ((t + 1 - 3 * m - a) ^ 2 + 1 / 3) =
      -32 * π ^ 5 * I * mukai (expH (t + 1 - 3 * m)) (vOS a) := by
  rw [mukai_exp]; ring

/-- **The polynomial `p^G` from the slice:** if a polynomial `p` of degree `≤ 2` satisfies
`p(L + 1/2) = 96π⁵i((L + 3/2 − 3m − a)² + 1/3)` for all `L` (the coefficients of
`p(log s/(2πi) + 1/2)` are those of the slice Lemma, `T_m = L + 3/2 − 3m`), then
`p(t) = 96π⁵i((t + 1 − 3m − a)² + 1/3) = −32π⁵i(e^{t_m h}, v(O_S(a)))`.

Follow-on paper: `gc:prop:k3-charge` -/
theorem k3_charge_of_slice (p₀ p₁ p₂ m a : ℂ)
    (hp : ∀ L : ℂ, p₀ + p₁ * (L + 1 / 2) + p₂ * (L + 1 / 2) ^ 2 =
      96 * π ^ 5 * I * ((L + 3 / 2 - 3 * m - a) ^ 2 + 1 / 3)) (t : ℂ) :
    p₀ + p₁ * t + p₂ * t ^ 2 = -32 * π ^ 5 * I * mukai (expH (t + 1 - 3 * m)) (vOS a) := by
  have := hp (t - 1 / 2)
  rw [show t - 1 / 2 + 1 / 2 = t by ring] at this
  rw [this, ← k3_charge_mukai]; ring

/-- **The Mukai form from the Gamma class (coefficients):** the coefficient of `h²` in
`e^{−hL}(1 − (2π²/3)h²)e^{2πibh}` (`L = log s`) is `(2πib − L)²/2 − 2π²/3`, which equals
`−2π²((b − L/(2πi))² + 1/3)`; and with `log Γ(1 + h) = −γh + (ζ(2)/2)h² + O(h³)`, the combination
`5 log Γ(1 + h) − log Γ(1 + 2h) − log Γ(1 + 3h)` has `h`-coefficient `0` and `h²`-coefficient
`−4ζ(2) = −2π²/3` (`ζ(2) = π²/6`), whence `Γ(1 + h)⁵/(Γ(1 + 2h)Γ(1 + 3h)) = 1 − 4ζ(2)h²` mod `h³`.
Only this coefficient arithmetic is checked here; the expansion of `log Γ` and the passage to the
quotient of Gamma functions are not formalized.

Follow-on paper: `gc:lem:k3-slice` -/
theorem mukai_from_gamma (b L γ : ℂ) :
    (2 * π * I * b - L) ^ 2 / 2 - 2 * π ^ 2 / 3 =
        -2 * π ^ 2 * ((b - L / (2 * π * I)) ^ 2 + 1 / 3) ∧
    5 * (-γ) - 2 * (-γ) - 3 * (-γ) = 0 ∧
    5 * ((π ^ 2 / 6) / 2) - 2 ^ 2 * ((π ^ 2 / 6) / 2) - 3 ^ 2 * ((π ^ 2 / 6) / 2) =
      -4 * (π ^ 2 / 6 : ℂ) ∧
    -4 * (π ^ 2 / 6 : ℂ) = -2 * π ^ 2 / 3 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, by ring, by ring, by ring⟩
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  field_simp
  ring_nf
  simp only [h3, h4, I_sq]
  ring

/-- **The fibre integral on `ξ(ξ − h) = 0`:** if `g(h, ξ) = A(h) + ξB(h) + ξ(ξ − h)C(h, ξ)`, then
`g(h, h) − g(h, 0) = hB(h)`, so `(g(h, h) − g(h, 0))/h` is the fibre integral `B`.

Follow-on paper: `gc:lem:k3-slice` -/
theorem fibre_integral {R : Type*} [CommRing R] (A B : R → R) (C g : R → R → R)
    (hg : ∀ h ξ, g h ξ = A h + ξ * B h + ξ * (ξ - h) * C h ξ) (h : R) :
    g h h - g h 0 = h * B h := by
  rw [hg, hg]; ring

/-- **`e^{iπ(2m−1)h} − e^{iπ(4m−1)h} − e^{iπ(4m−3)h} = −e^{∓3πih}`** for `m = 0, 1`.

Follow-on paper: `gc:lem:k3-slice` -/
theorem fibre_exp (h : ℂ) :
    cexp (I * π * (2 * 0 - 1) * h) - cexp (I * π * (4 * 0 - 1) * h) -
        cexp (I * π * (4 * 0 - 3) * h) = -cexp (-3 * π * I * h) ∧
    cexp (I * π * (2 * 1 - 1) * h) - cexp (I * π * (4 * 1 - 1) * h) -
        cexp (I * π * (4 * 1 - 3) * h) = -cexp (3 * π * I * h) := by
  constructor
  · rw [show I * π * (4 * 0 - 1) * h = I * π * (2 * 0 - 1) * h by ring,
      show I * π * (4 * 0 - 3) * h = -3 * π * I * h by ring]; ring
  · rw [show I * π * (4 * 1 - 3) * h = I * π * (2 * 1 - 1) * h by ring,
      show I * π * (4 * 1 - 1) * h = 3 * π * I * h by ring]; ring

/-- **The fibre integral of the Chern character of `G^{(m)}_a`** (without `e^{2πiah}`), in
`w = e^{iπh}`, `sin πh = (w − w⁻¹)/(2i)`: for `g(h, ξ) = (πξ/sin πξ)(π(ξ − h)/sin π(ξ − h))
e^{2πim(2h − ξ)}(1 − e^{−2πi(2h − ξ)})`,
`(g(h, h) − g(h, 0))/h = (π/sin πh)(w^{2m}(1 − w^{−2}) − w^{4m}(1 − w^{−4}))
= 2πi(w^{2m−1} − w^{4m−1} − w^{4m−3})`; this is `−2πi w^{−3}` for `m = 0` and `−2πi w³` for
`m = 1`.

Follow-on paper: `gc:lem:k3-slice` -/
theorem fibre_chern (w : ℂ) (hw : w ≠ 0) (hw2 : w ^ 2 ≠ 1) :
    π / ((w - w⁻¹) / (2 * I)) * ((1 - w⁻¹ ^ 2) - (1 - w⁻¹ ^ 4)) =
        2 * π * I * (w⁻¹ - w⁻¹ - w⁻¹ ^ 3) ∧
      2 * π * I * (w⁻¹ - w⁻¹ - w⁻¹ ^ 3) = -2 * π * I * w⁻¹ ^ 3 ∧
    π / ((w - w⁻¹) / (2 * I)) * (w ^ 2 * (1 - w⁻¹ ^ 2) - w ^ 4 * (1 - w⁻¹ ^ 4)) =
        2 * π * I * (w - w ^ 3 - w) ∧
      2 * π * I * (w - w ^ 3 - w) = -2 * π * I * w ^ 3 := by
  have hw' : w ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hw2
  have hd : w - w⁻¹ ≠ 0 := by
    intro h
    apply hw'
    have : w * (w - w⁻¹) = w ^ 2 - 1 := by field_simp [hw]
    rw [← this, h, mul_zero]
  refine ⟨?_, by ring, ?_, by ring⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **The polarised discriminant:** for `p_a(t) = A((t + β − a)² + κ)` with coefficients
`(A((β − a)² + κ), 2A(β − a), A)` and `B(P, Q) = P₁Q₁ − 2(P₀Q₂ + P₂Q₀)` (so `B(p, p)` is the
discriminant), `B(p_a, p_b) = −2A²((a − b)² + 2κ)`.

Follow-on paper: `gc:prop:k3-charge` (the paragraph after it) -/
theorem polar_disc {R : Type*} [CommRing R] (A β κ a b : R) :
    (2 * A * (β - a)) * (2 * A * (β - b)) -
        2 * (A * ((β - a) ^ 2 + κ) * A + A * (A * ((β - b) ^ 2 + κ))) =
      -2 * A ^ 2 * ((a - b) ^ 2 + 2 * κ) := by ring

/-- **The Euler pairing forces `κ = 1/3`:** if `−2A²((a − b)² + 2κ) = λ(2 + 3(a − b)²)` for all
`a, b` (the invariant form is proportional to `χ(G_a, G_b)`), with `A ≠ 0`, then `κ = 1/3` (stated
over `ℚ`; the same argument works over `ℂ`, where the paper's `A` lives).

Follow-on paper: `gc:prop:k3-charge` (the paragraph after it) -/
theorem kappa_of_euler {A κ lam : ℚ} (hA : A ≠ 0)
    (h : ∀ a b : ℚ, -2 * A ^ 2 * ((a - b) ^ 2 + 2 * κ) = lam * (2 + 3 * (a - b) ^ 2)) :
    κ = 1 / 3 := by
  have h0 := h 0 0
  have h1 := h 1 0
  norm_num at h0 h1
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have : A ^ 2 * (3 * κ - 1) = 0 := by linear_combination (1 / 2) * h1 + (-5 / 4) * h0
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hA2
  · linarith

/-- **The `(−2)`-classes on `Re τ_S = 1/2`:** for integers `r, d, e` with `6d² − 2re = −2` and
`τ_S = 1/2 + iy`, `Im(e^{τ_S h}, (r, dh, e)) = 3y(2d − r)`; if `r = 2d` then
`(r, d, e) = ±(2, 1, 2)`, where `(e^{τ_S h}, δ) = ±(6y² − 1/2)`.

Follow-on paper: `gc:cor:k3-S` (proof) -/
theorem minus_two_classes (r d e : ℤ) (y : ℝ) (hδ : 6 * d ^ 2 - 2 * r * e = -2) :
    (mukai (expH ((1 / 2 : ℂ) + y * I)) ((r : ℂ), (d : ℂ), (e : ℂ))).im = 3 * y * (2 * d - r) ∧
    (r = 2 * d → ((r, d, e) = (2, 1, 2) ∨ (r, d, e) = (-2, -1, -2))) ∧
    mukai (expH ((1 / 2 : ℂ) + y * I)) ((2 : ℂ), (1 : ℂ), (2 : ℂ)) = 6 * y ^ 2 - 1 / 2 := by
  refine ⟨?_, fun hr ↦ ?_, ?_⟩
  · simp only [mukai, expH]
    simp [pow_two]
    ring
  · subst hr
    have h1 : d * (3 * d - 2 * e) = -1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h1 with hd | hd
    · left; subst hd; have : e = 2 := by linarith
      subst this; rfl
    · right; subst hd; have : e = -2 := by linarith
      subst this; rfl
  · simp only [mukai, expH]
    ring_nf
    rw [I_sq]
    ring

/-- **No zero on the line:** for `y > 1/(2√3)`, `6y² − 1/2 > 0`.

Follow-on paper: `gc:cor:k3-S` (proof) -/
theorem no_zero_on_line {y : ℝ} (hy : 1 / (2 * √3) < y) : 0 < 6 * y ^ 2 - 1 / 2 := by
  have h3 : 0 < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h : 1 < 2 * √3 * y := by
    rw [div_lt_iff₀ (by positivity)] at hy; linarith
  nlinarith

end K3Atoms.GeneralCentres.Charges
