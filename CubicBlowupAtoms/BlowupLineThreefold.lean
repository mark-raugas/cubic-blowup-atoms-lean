/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupToricFamily

/-!
# The blow-up of a cubic threefold along a line

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up",
§`sec:blowup-lineY`: the fifth case `(a, k) = (1, 1)` of `CubicBlowupAtoms.BlowupToricFamily`, the
blow-up `Ỹ = Bl_ℓ Y` of a smooth cubic threefold `Y ⊂ ℙ⁴` along a line `ℓ`, a Fano threefold of
index one (Mori–Mukai 2–11), inside the toric ambient `B = Bl_ℓ ℙ⁴`, with `Ỹ ∈ |L|`, `L = 3x + 2E`,
`x = H − E`.

The spectral polynomial along the real mirror family (on `H^•_amb` the characteristic polynomial
of `c₁⋆ + 2s` is `λ²P_s(λ)`) is
`P_s(λ) = λ⁴ + (2 − 12s)λ³ + (48s² − 142s + 1)λ² − 2s(32s² + 164s + 117)λ − 27s(s + 4)`.

## Main definitions

* `PS`, `dPS`, `dsPS` and the second derivatives `dllPS`, `dslPS`, `dssPS`; `q2 s = 27s² + 92s − 3`,
  `discY`, `sigmaY`; `sc = (13√13 − 46)/27`;
* `Qeig` (the cofactor on the spectral curve), `discA`, `discB` (the Bézout cofactors);
* `sT`, `TT`: the critical locus of the mirror Laurent polynomial, parametrised by `t₁`;
* `BLY`: the ring `H^•(B; ℚ) = ℚ[x, E]/(x³, (x + E)²E)` with its `CommRing` structure; `xx`, `EE`,
  `HH`, `LL`, `c1Y`, `intB`, `intY`; `ser`, `chLB`, `tdB`, `tdL`, `dual`, `chiB` (the HRR Euler
  pairing on ambient classes); `KC`, `chK`, `chiK` (classes as integer combinations of line
  bundles `O(aH + bE)`), `chiF`;
* the objects `lb a b = O(aH + bE)`, `phi b = Φ₋₁(O_ℓ(b))`, `ku1`, `ku2` (classes spanning
  `π^* K_num(Ku(Y)) ⊗ ℚ`; over `ℤ` they span a sublattice of index `9`), and the decompositions
  `orlovSeq`, `seqI`, `seqII`, `seqIIIq`, `seqIII`.

## Main results

* `family_data`, `c1_family`, `c1_root` (via `K3Atoms.BlowupToricFamily.points`: at a point of the
  Batyrev scheme with `x ≠ 0`, `L ≠ 0`, the class `c₁ = 2x + E` is a root of `P_s`), `eig_curve`;
* `PS_at_zero`, `PS_s_zero` (`P₀ = λ²(λ + 1)²`), `PS_large`;
* `disc_bezout`, `simple_roots` (off `discY = 0` the roots of `P_s` are simple);
* `crossing_factor`, `crossing_taylor`, `crossing_disc` (at `s = 1/128` two real lines cross
  at `λ = −27/32`: a double root without branching);
* `cusp_PS`, `cusp_hessian`, `cusp_dll` (at `q2 s = 0`, `λ = −(s + 3)/2`: `P = ∂_λP = ∂_sP = 0`, the
  Hessian is singular and nonzero, of corank one; that the cusp is `A₂` is in the paper), `q2_sc`,
  `sc_bounds`, `lamc_eq`;
* `roots_regimeI`, `roots_regimeII`, `roots_s_one` (rational root brackets at `s = 1/256`, `1/50`,
  `1` by sign changes);
* `mirror_root`, `dsdt_neg`, `hessian_neg`, `TT_pos`, `crit_s_one`;
* `beta_eq` (the complement: the two Batyrev relations, identically in `s`, force `x⋆ = 0` and
  `c₁⋆ + 2s = 0` on `π^*H³(Y)`);
* `intB_numbers`, `xx_cube` (`x³ = 0`, `H²E = 0`), `chLB_eq`, `tdB_eq`, `tdL_eq`, `chiB_chLB` (the
  master formula `χ(O(aH + bE), O(a'H + b'E)) = χF(a' − a, b' − b)`,
  `χF(a, b) = (a + 1)(a² + 2a − b² + b + 2)/2`), `chiB_chK`;
* `gram_orlov`, `gram_I`, `gram_II`, `gram_IIIq`, `gram_III` (block upper unitriangular, with the
  block `[[−9, −45], [−36, −189]]` of `π^*Ku(Y)`), `ku_gram_det`;
* `chi_phi_H`, `chi_H_phi`, `chi_phi_phi`, `slope_steps` (the Euler pairings used by the transport
  arguments).

## Implementation notes

The Euler pairings are numerical shadows: that `lb`, `phi`, `ku1`, `ku2` are the classes of the
objects, and the semiorthogonality of the decompositions, are not formalized. Not formalized either:
the quantum product and its characteristic polynomial (exact computer algebra), the mirror theorem,
the asymptotic analysis, the ball-arithmetic certificates for the root tracks and the windows.

## References

* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up", Theorem
  `thm:blowup-entry`, Conjecture `conj:selection-rule-3`, §`sec:blowup-lineY`;
* Coates–Corti–Galkin–Kasprzyk, arXiv:1303.3288, entry 2–11
-/

@[expose] public section

namespace K3Atoms.BlowupLineThreefold

/-! ### The spectral polynomial -/

section Spectral

variable {R : Type*} [CommRing R]

/-- `P_s(λ)`. -/
def PS (s l : R) : R :=
  l ^ 4 + (2 - 12 * s) * l ^ 3 + (48 * s ^ 2 - 142 * s + 1) * l ^ 2 -
    2 * s * (32 * s ^ 2 + 164 * s + 117) * l - 27 * s * (s + 4)

/-- `∂_λ P_s(λ)`. -/
def dPS (s l : R) : R :=
  4 * l ^ 3 + 3 * (2 - 12 * s) * l ^ 2 + 2 * (48 * s ^ 2 - 142 * s + 1) * l -
    2 * s * (32 * s ^ 2 + 164 * s + 117)

/-- `∂_s P_s(λ)`. -/
def dsPS (s l : R) : R :=
  -12 * l ^ 3 + (96 * s - 142) * l ^ 2 - (192 * s ^ 2 + 656 * s + 234) * l - 54 * s - 108

/-- `∂_λ² P_s(λ)`. -/
def dllPS (s l : R) : R := 12 * l ^ 2 - 72 * l * s + 12 * l + 96 * s ^ 2 - 284 * s + 2

/-- `∂_s∂_λ P_s(λ)`. -/
def dslPS (s l : R) : R := -36 * l ^ 2 + 192 * l * s - 284 * l - 192 * s ^ 2 - 656 * s - 234

/-- `∂_s² P_s(λ)`. -/
def dssPS (s l : R) : R := 96 * l ^ 2 - 384 * l * s - 656 * l - 54

/-- The factor `27s² + 92s − 3` of the discriminant. -/
def q2 (s : R) : R := 27 * s ^ 2 + 92 * s - 3

/-- `disc_λ P_s = −256 s²(128s − 1)²(27s² + 92s − 3)³`. -/
def discY (s : R) : R := -256 * s ^ 2 * (128 * s - 1) ^ 2 * q2 s ^ 3

/-- The exceptional set `Σ`: `s(s + 4)(4s + 3)(128s − 1)(27s² + 92s − 3) = 0`. -/
def sigmaY (s : R) : R := s * (s + 4) * (4 * s + 3) * (128 * s - 1) * q2 s

/-- **`P_s(0) = −27s(s + 4)`.**

Follow-on paper: lem:bly-spectrum -/
theorem PS_at_zero (s : R) : PS s 0 = -27 * s * (s + 4) := by simp only [PS]; ring

/-- **`P₀(λ) = λ²(λ + 1)²`:** at `s = 0` the nonzero spectrum is the double eigenvalue `−1` of the
exceptional divisor.

Follow-on paper: lem:bly-spectrum -/
theorem PS_s_zero (l : R) : PS 0 l = l ^ 2 * (l + 1) ^ 2 := by simp only [PS]; ring

/-- **Large `s`:** `P_s(4s + μ)`, whose Newton polygon gives
`ξ₀, ζ_± = 4s + 864^{1/3}s^{2/3}ζ₃^k + …`.

Follow-on paper: lem:bly-spectrum -/
theorem PS_large (s m : R) :
    PS s (4 * s + m) = m ^ 4 + (4 * s + 2) * m ^ 3 + (1 - 118 * s) * m ^ 2 -
      (1368 * s ^ 2 + 226 * s) * m - 3456 * s ^ 3 - 947 * s ^ 2 - 108 * s := by
  simp only [PS]; ring

/-- The Bézout cofactor of `P_s`. -/
def discA (s l : R) : R :=
  64 * s * (-74304 * l ^ 2 * s ^ 4 + 2129764 * l ^ 2 * s ^ 3 - 472088 * l ^ 2 * s ^ 2 +
    6444 * l ^ 2 * s - 56 * l ^ 2 + 495936 * l * s ^ 5 - 19895528 * l * s ^ 4 + 8085588 * l * s ^ 3
    - 209554 * l * s ^ 2 + 2484 * l * s - 30 * l - 421632 * s ^ 6 + 59694820 * s ^ 5 -
    175863900 * s ^ 4 + 23582995 * s ^ 3 - 367075 * s ^ 2 + 3985 * s - 1)

/-- The Bézout cofactor of `∂_λP_s`. -/
def discB (s l : R) : R :=
  32 * s * (37152 * l ^ 3 * s ^ 4 - 1064882 * l ^ 3 * s ^ 3 + 236044 * l ^ 3 * s ^ 2 -
    3222 * l ^ 3 * s + 28 * l ^ 3 - 359424 * l ^ 2 * s ^ 5 + 13160986 * l ^ 2 * s ^ 4 -
    5283367 * l ^ 2 * s ^ 3 + 232465 * l ^ 2 * s ^ 2 - 2937 * l ^ 2 * s + 29 * l ^ 2 +
    843264 * l * s ^ 6 - 58923464 * l * s ^ 5 + 170339478 * l * s ^ 4 - 28486067 * l * s ^ 3 +
    380321 * l * s ^ 2 - 3589 * l * s + l + 40310784 * s ^ 6 + 205198920 * s ^ 5 +
    136227771 * s ^ 4 - 20031467 * s ^ 3 + 303181 * s ^ 2 - 3357 * s)

/-- **Bézout identity for the discriminant:** `A·P_s + B·∂_λP_s = disc_λ P_s`.

Follow-on paper: lem:bly-spectrum -/
theorem disc_bezout (s l : R) : discA s l * PS s l + discB s l * dPS s l = discY s := by
  simp only [discA, discB, PS, dPS, discY, q2]; ring

/-- **Simple roots off the discriminant:** a common root of `P_s` and `∂_λP_s` forces
`disc_λ P_s = 0`.

Follow-on paper: lem:bly-spectrum -/
theorem simple_roots {K : Type*} [Field K] {s l : K} (hd : discY s ≠ 0) (hP : PS s l = 0) :
    dPS s l ≠ 0 := by
  intro h
  apply hd
  rw [← disc_bezout s l, hP, h]; ring

/-- **`sigmaY` contains the discriminant locus off `s = 0`.**

Follow-on paper: lem:bly-spectrum -/
theorem discY_ne {K : Type*} [Field K] [CharZero K] {s : K} (h : sigmaY s ≠ 0) :
    discY s ≠ 0 := by
  simp only [sigmaY, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨hs, -⟩, -⟩, h128⟩, hq⟩ := h
  simp only [discY]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
    (pow_ne_zero 2 h128)) (pow_ne_zero 3 hq)

end Spectral

/-! ### The thresholds `1/128` and `s_c` -/

section Thresholds

variable {K : Type*} [Field K] [CharZero K]

/-- **At `s = 1/128`:** `P_{1/128}(λ) = (32λ + 27)²(32λ² + 7λ − 38)/32768`.

Follow-on paper: lem:bly-spectrum -/
theorem crossing_factor (l : K) :
    PS (1 / 128 : K) l = (32 * l + 27) ^ 2 * (32 * l ^ 2 + 7 * l - 38) / 32768 := by
  simp only [PS]; ring

/-- **Local form at `(1/128, −27/32)`:** no terms of degree `< 2`, quadratic part
`(4563/16)σ² − (845/32)σm − (169/256)m²`.

Follow-on paper: lem:bly-spectrum -/
theorem crossing_taylor (σ m : K) :
    PS (1 / 128 + σ) (-27 / 32 + m) =
      (4563 / 16 * σ ^ 2 - 845 / 32 * σ * m - 169 / 256 * m ^ 2) +
        (54 * σ ^ 3 - 821 / 2 * σ ^ 2 * m - 887 / 8 * σ * m ^ 2 - 47 / 32 * m ^ 3) +
        (-64 * σ ^ 3 * m + 48 * σ ^ 2 * m ^ 2 - 12 * σ * m ^ 3 + m ^ 4) := by
  simp only [PS]; ring

/-- **Two real lines:** the quadratic part has discriminant `371293/256 = 13⁵/2⁸ > 0`, so the two
roots meeting at `s = 1/128` cross transversally (a crossing, not a branch point).

Follow-on paper: lem:bly-spectrum -/
theorem crossing_disc :
    (-845 / 32 : ℚ) ^ 2 - 4 * (4563 / 16) * (-169 / 256) = 371293 / 256 ∧
      (371293 : ℚ) = 13 ^ 5 ∧ (0 : ℚ) < 371293 / 256 := by
  norm_num

/-- **The cusp at `s_c`:** if `27s² + 92s − 3 = 0`, then at `λ_c = −(s + 3)/2` one has
`P = ∂_λP = ∂_sP = 0`.

Follow-on paper: lem:bly-spectrum -/
theorem cusp_PS {s : K} (h : q2 s = 0) :
    PS s (-(s + 3) / 2) = 0 ∧ dPS s (-(s + 3) / 2) = 0 ∧ dsPS s (-(s + 3) / 2) = 0 := by
  have e1 : PS s (-(s + 3) / 2) = q2 s * (27 * s ^ 2 / 16 + 23 * s / 4 - 3 / 16) := by
    simp only [PS, q2]; ring
  have e2 : dPS s (-(s + 3) / 2) = q2 s * (1 - 9 * s / 2) := by simp only [dPS, q2]; ring
  have e3 : dsPS s (-(s + 3) / 2) = q2 s * (9 * s / 2 + 12) := by simp only [dsPS, q2]; ring
  rw [e1, e2, e3, h]; simp

/-- **The Hessian of `P` at `(s, λ_c)` is singular** when `q2 s = 0` (with `cusp_dll`, it has
rank one).

Follow-on paper: lem:bly-spectrum -/
theorem cusp_hessian {s : K} (h : q2 s = 0) :
    dssPS s (-(s + 3) / 2) * dllPS s (-(s + 3) / 2) - dslPS s (-(s + 3) / 2) ^ 2 = 0 := by
  have e : dssPS s (-(s + 3) / 2) * dllPS s (-(s + 3) / 2) - dslPS s (-(s + 3) / 2) ^ 2 =
      q2 s * (-2187 * s ^ 2 - 7452 * s - 95) := by
    simp only [dssPS, dllPS, dslPS, q2]; ring
  rw [e, h, zero_mul]

/-- **The Hessian at the cusp is nonzero:** `∂_λ²P = 26(1 − 24s)` there.

Follow-on paper: lem:bly-spectrum -/
theorem cusp_dll {s : K} (h : q2 s = 0) : dllPS s (-(s + 3) / 2) = 26 * (1 - 24 * s) := by
  have e : dllPS s (-(s + 3) / 2) = 5 * q2 s + 26 * (1 - 24 * s) := by
    simp only [dllPS, q2]; ring
  rw [e, h]; ring

end Thresholds

/-- `s_c = (13√13 − 46)/27`, the positive root of `27s² + 92s − 3`. -/
noncomputable def sc : ℝ := (13 * Real.sqrt 13 - 46) / 27

/-- **`s_c` is a root of `q2`.**

Follow-on paper: lem:bly-spectrum -/
theorem q2_sc : q2 sc = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  simp only [q2, sc]; nlinarith [h]

/-- **Bounds for `s_c`:** `0.03230246 < s_c < 0.03230247`.

Follow-on paper: lem:bly-spectrum -/
theorem sc_bounds : (3230246 / 100000000 : ℝ) < sc ∧ sc < 3230247 / 100000000 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  constructor
  · simp only [sc]; nlinarith [h, h0]
  · simp only [sc]; nlinarith [h, h0]

/-- **The colliding value:** `λ_c = −(s_c + 3)/2 = −(35 + 13√13)/54`.

Follow-on paper: lem:bly-spectrum -/
theorem lamc_eq : -(sc + 3) / 2 = -(35 + 13 * Real.sqrt 13) / 54 := by simp only [sc]; ring

/-! ### The family data and the spectral curve -/

section Family

open K3Atoms.BlowupToricFamily in
/-- **The case `(a, k) = (1, 1)` of the toric family:** allowed, `c₁(Ỹ) = 2x + E` with degrees
`c₁·e = c₁·ℓ' = 1` (Fano of index one), `dim H^•(B) = 9`, four nonzero eigenvalues, ambient
part of dimension `6`.

Follow-on paper: lem:bly-spectrum -/
theorem family_data :
    Allowed 1 1 ∧ c1V 1 1 = (2, 1) ∧ degE (c1V 1 1) = 1 ∧ degL (c1V 1 1) = 1 ∧
      Nat.gcd 1 1 = 1 ∧ dimHB 1 1 = 9 ∧ nExc 1 1 = 4 ∧ dimAmb 1 1 = 6 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, rfl, rfl, rfl, (dimAmb_cases).2.2.2.2⟩ <;>
    simp [c1V, degE, degL]

/-- **`c₁` in the family is `2x + E`.**

Follow-on paper: lem:bly-spectrum -/
theorem c1_family {R : Type*} [CommRing R] (x E : R) :
    K3Atoms.BlowupToricFamily.c1 1 1 x E = 2 * x + E := by
  simp only [K3Atoms.BlowupToricFamily.c1]; push_cast; ring

variable {K : Type*} [Field K]

/-- The cofactor of `w²(1 + w)² − s(3 + 2w)` in `P_s((2 + w)w(3 + 2w))`. -/
def Qeig (w s : K) : K :=
  64 * s ^ 2 * w ^ 2 + 128 * s ^ 2 * w - 64 * s * w ^ 5 - 448 * s * w ^ 4 - 920 * s * w ^ 3 -
    244 * s * w ^ 2 + 650 * s * w + 9 * s + 16 * w ^ 8 + 192 * w ^ 7 + 968 * w ^ 6 + 2648 * w ^ 5 +
    4225 * w ^ 4 + 3914 * w ^ 3 + 1957 * w ^ 2 + 444 * w + 36

/-- **The spectral curve:** `P_s((2 + w)w(3 + 2w)) = (w²(1 + w)² − s(3 + 2w)) · Q`.

Follow-on paper: lem:bly-spectrum -/
theorem eig_curve (w s : K) :
    PS s ((2 + w) * (w * (3 + 2 * w))) = (w ^ 2 * (1 + w) ^ 2 - s * (3 + 2 * w)) * Qeig w s := by
  simp only [PS, Qeig]; ring

/-- **`c₁` is a root of `P_s` on the Batyrev scheme:** at a point of `x³ = EL`, `(x + E)²E = sL²`
with `x ≠ 0` and `L = 3x + 2E ≠ 0`, `P_s(2x + E) = 0`; derived from
`K3Atoms.BlowupToricFamily.points` at `(a, k) = (1, 1)`, `q = 1`.

Follow-on paper: lem:bly-spectrum -/
theorem c1_root [CharZero K] {s x E : K} (h1 : K3Atoms.BlowupToricFamily.rel1 1 1 x E = 0)
    (h2 : K3Atoms.BlowupToricFamily.rel2 1 s x E = 0) (hx : x ≠ 0) (hL : 3 * x + 2 * E ≠ 0) :
    PS s (2 * x + E) = 0 := by
  rcases K3Atoms.BlowupToricFamily.points 1 1 one_ne_zero h1 h2 with ⟨h, -⟩ | ⟨-, c1, c2⟩
  · exact absurd h hx
  · set w := E / x with hw
    have hE : E = w * x := by rw [hw]; field_simp
    have hxw : x = w * (3 + 2 * w) := by simpa using c1
    have h32 : 3 + 2 * w ≠ 0 := by
      intro h0; apply hL; rw [hE]; linear_combination x * h0
    have hc : w ^ 2 * (1 + w) ^ 2 - s * (3 + 2 * w) = 0 := by
      have : (3 + 2 * w) * (w ^ 2 * (1 + w) ^ 2 - s * (3 + 2 * w)) = 0 := by
        rw [hxw] at c2; simp only [pow_one] at c2; linear_combination c2
      exact (mul_eq_zero.mp this).resolve_left h32
    have hC : 2 * x + E = (2 + w) * (w * (3 + 2 * w)) := by rw [hE, hxw]; ring
    rw [hC, eig_curve, hc, zero_mul]

end Family

/-! ### Root brackets -/

section Roots

/-- A sign change of a real polynomial function gives a root in between. -/
theorem root_between (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : f a * f b < 0) : ∃ c, a < c ∧ c < b ∧ f c = 0 := by
  rcases lt_or_gt_of_ne (show f a ≠ 0 by intro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < f b := by nlinarith [mul_pos_of_neg_of_neg ha ha]
    obtain ⟨c, ⟨h1, h2⟩, hc⟩ :=
      intermediate_value_Ioo hab.le hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f a) (f b) from ⟨ha, hb⟩)
    exact ⟨c, h1, h2, hc⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨c, ⟨h1, h2⟩, hc⟩ :=
      intermediate_value_Ioo' hab.le hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f b) (f a) from ⟨hb, ha⟩)
    exact ⟨c, h1, h2, hc⟩

theorem PS_continuous (s : ℝ) : Continuous (fun l : ℝ ↦ PS s l) := by
  unfold PS; fun_prop

/-- **Regime I (`s = 1/256`):** four real roots, in `(−6/5, −1)`, `(−1, −3/4)`, `(−3/4, −1/2)` and
`(0, 1)` (`η₋ < η₊ < ξ₁ < 0 < ξ₀`).

Follow-on paper: lem:bly-spectrum -/
theorem roots_regimeI : ∃ a b c d : ℝ, -6 / 5 < a ∧ a < -1 ∧ -1 < b ∧ b < -3 / 4 ∧ -3 / 4 < c ∧
    c < -1 / 2 ∧ 0 < d ∧ d < 1 ∧ PS (1 / 256) a = 0 ∧ PS (1 / 256) b = 0 ∧ PS (1 / 256) c = 0 ∧
    PS (1 / 256) d = 0 := by
  have hf := PS_continuous (1 / 256)
  obtain ⟨a, h1, h2, ha⟩ := root_between _ hf (show (-6 / 5 : ℝ) < -1 by norm_num)
    (by norm_num [PS])
  obtain ⟨b, h3, h4, hb⟩ := root_between _ hf (show (-1 : ℝ) < -3 / 4 by norm_num)
    (by norm_num [PS])
  obtain ⟨c, h5, h6, hc⟩ := root_between _ hf (show (-3 / 4 : ℝ) < -1 / 2 by norm_num)
    (by norm_num [PS])
  obtain ⟨d, h7, h8, hd⟩ := root_between _ hf (show (0 : ℝ) < 1 by norm_num) (by norm_num [PS])
  exact ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, ha, hb, hc, hd⟩

/-- **Regime II (`s = 1/50`):** four real roots, in `(−7/5, −13/10)`, `(−13/10, −1)`, `(−1, 0)`
and `(0, 2)` (`η₋ < ξ₁ < η₊ < 0 < ξ₀`).

Follow-on paper: lem:bly-spectrum -/
theorem roots_regimeII : ∃ a b c d : ℝ, -7 / 5 < a ∧ a < -13 / 10 ∧ -13 / 10 < b ∧ b < -1 ∧
    -1 < c ∧ c < 0 ∧ 0 < d ∧ d < 2 ∧ PS (1 / 50) a = 0 ∧ PS (1 / 50) b = 0 ∧ PS (1 / 50) c = 0 ∧
    PS (1 / 50) d = 0 := by
  have hf := PS_continuous (1 / 50)
  obtain ⟨a, h1, h2, ha⟩ := root_between _ hf (show (-7 / 5 : ℝ) < -13 / 10 by norm_num)
    (by norm_num [PS])
  obtain ⟨b, h3, h4, hb⟩ := root_between _ hf (show (-13 / 10 : ℝ) < -1 by norm_num)
    (by norm_num [PS])
  obtain ⟨c, h5, h6, hc⟩ := root_between _ hf (show (-1 : ℝ) < 0 by norm_num) (by norm_num [PS])
  obtain ⟨d, h7, h8, hd⟩ := root_between _ hf (show (0 : ℝ) < 2 by norm_num) (by norm_num [PS])
  exact ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, ha, hb, hc, hd⟩

/-- **The canonical point `s = 1` (`𝐭 = 0` up to the unit direction):** real roots in
`(17.4246064, 17.4246065)` (`ξ₀`) and in `(−0.2229, −0.2228)` (`η₊`); the eigenvalues of `c₁⋆` are
`u − 2`.

Follow-on paper: lem:bly-spectrum -/
theorem roots_s_one : ∃ a b : ℝ, 174246064 / 10000000 < a ∧ a < 174246065 / 10000000 ∧
    -2229 / 10000 < b ∧ b < -2228 / 10000 ∧ PS 1 a = 0 ∧ PS 1 b = 0 := by
  have hf := PS_continuous 1
  obtain ⟨a, h1, h2, ha⟩ := root_between _ hf
    (show (174246064 / 10000000 : ℝ) < 174246065 / 10000000 by norm_num) (by norm_num [PS])
  obtain ⟨b, h3, h4, hb⟩ := root_between _ hf (show (-2229 / 10000 : ℝ) < -2228 / 10000 by norm_num)
    (by norm_num [PS])
  exact ⟨a, b, h1, h2, h3, h4, ha, hb⟩

end Roots

/-! ### The critical locus of the mirror -/

section Mirror

variable {K : Type*} [Field K] [CharZero K]

/-- `s(t₁) = (t₁ − 1)²(3t₁ − 1)²/(16t₁³)`. -/
def sT (t : K) : K := (t - 1) ^ 2 * (3 * t - 1) ^ 2 / (16 * t ^ 3)

/-- The critical value `T(t₁) = −(t₁ + 1)(3t₁ − 1)/(4t₁³)`. -/
def TT (t : K) : K := -(t + 1) * (3 * t - 1) / (4 * t ^ 3)

/-- **The critical value is a root of `P_s`:** `P_{s(t₁)}(T(t₁)) = 0`.

Follow-on paper: the Gamma line in §sec:blowup-lineY -/
theorem mirror_root {t : K} (ht : t ≠ 0) : PS (sT t) (TT t) = 0 := by
  simp only [PS, sT, TT]
  field_simp
  ring

/-- **`s(t₁)` decreases on `(0, 1/3)`:** the numerator of
`ds/dt₁ = (t₁ − 1)(3t₁ − 1)(3t₁² + 4t₁ − 3)/(16t₁⁴)` is negative there.

Follow-on paper: the Gamma line in §sec:blowup-lineY -/
theorem dsdt_neg {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 3) :
    (t - 1) * (3 * t - 1) * (3 * t ^ 2 + 4 * t - 3) < 0 := by
  have a : 0 < (t - 1) * (3 * t - 1) := by nlinarith
  have b : 3 * t ^ 2 + 4 * t - 3 < 0 := by nlinarith
  nlinarith

/-- **Non-degeneracy:** the numerator `(t₁ − 1)(3t₁ − 1)³(3t₁² + 4t₁ − 3)` of the bordered
Hessian is negative on `(0, 1/3)`, so the critical point is non-degenerate (that it is the minimum
of `W₀` on `Z_ℝ` is in the paper).

Follow-on paper: the Gamma line in §sec:blowup-lineY -/
theorem hessian_neg {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 3) :
    (t - 1) * (3 * t - 1) ^ 3 * (3 * t ^ 2 + 4 * t - 3) < 0 := by
  have h := dsdt_neg h0 h1
  have c : 0 < (3 * t - 1) ^ 2 := by nlinarith
  have e : (t - 1) * (3 * t - 1) ^ 3 * (3 * t ^ 2 + 4 * t - 3) =
      (3 * t - 1) ^ 2 * ((t - 1) * (3 * t - 1) * (3 * t ^ 2 + 4 * t - 3)) := by ring
  rw [e]; exact mul_neg_of_pos_of_neg c h

/-- **The critical value is positive on `(0, 1/3)`.**

Follow-on paper: the Gamma line in §sec:blowup-lineY -/
theorem TT_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 3) : 0 < TT t := by
  simp only [TT]
  apply div_pos _ (by positivity)
  nlinarith

/-- **The critical point at `s = 1`:** `s(t₁) − 1` changes sign on `(0.193108393, 0.193108394)`,
so `s(t₁) = 1` for some `t₁` there (`s` is continuous).

Follow-on paper: the Gamma line in §sec:blowup-lineY -/
theorem crit_s_one : 1 < sT (193108393 / 1000000000 : ℝ) ∧ sT (193108394 / 1000000000 : ℝ) < 1 := by
  constructor <;> norm_num [sT]

end Mirror

/-- **The complement:** on `π^*H³(Y)` the divisors act by scalars, `x⋆ = α` and `H⋆ = βs` at
`q = 1`: only the classes `e` and `ℓ'`, of anticanonical degree one, contribute, and
`H · e = x · ℓ' = 0`. In the Batyrev ring the class `H` acts by `H⋆ + 2s`, that is by
`γ = (β + 2)s`, so `E = H − x` acts by `γ − α` and `L = 3x + 2E` by `α + 2γ`. If the two Batyrev
relations `x³ = EL` and `H²E = sL²` hold there identically in `s`, then `α = 0` and `β = −2`, i.e.
`c₁⋆ + 2s = 0` on `π^*H³(Y)`: the coefficient of `s²` in the first gives `(β + 2)² = 0`, and then
the second gives `α² = 0`. No assumption on `α` is made.

Follow-on paper: lem:bly-spectrum(1), rem:tf-line-Y -/
theorem beta_eq {K : Type*} [Field K] [CharZero K] {α β : K}
    (h1 : ∀ s : K, α ^ 3 + α ^ 2 + α * ((β + 2) * s) - 2 * ((β + 2) * s) ^ 2 = 0)
    (h2 : ∀ s : K,
      ((β + 2) * s) ^ 2 * ((β + 2) * s - α) - s * (α + 2 * ((β + 2) * s)) ^ 2 = 0) :
    α = 0 ∧ β = -2 := by
  have e0 := h1 0
  have e1 := h1 1
  have em := h1 (-1)
  have hb2 : (β + 2) ^ 2 = 0 := by
    linear_combination (-1 / 4 : K) * e1 + (-1 / 4 : K) * em + (1 / 2 : K) * e0
  have hb : β + 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb2
  have f1 := h2 1
  rw [hb] at f1
  have ha2 : α ^ 2 = 0 := by linear_combination -f1
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha2, by linear_combination hb⟩

/-! ### K-theory on ambient classes -/

/-- An element `p(x) + q(x)E + r(x)E²` of `H^•(Bl_ℓ ℙ⁴; ℚ) = ℚ[x, E]/(x³, (x + E)²E)`, `x = H − E`,
with `p = p₀ + p₁x + p₂x²` and likewise `q`, `r`; `x^iE^j` has degree `i + j`, and `x²E²` is the
class of a point. -/
@[ext] structure BLY where
  p0 : ℚ
  p1 : ℚ
  p2 : ℚ
  q0 : ℚ
  q1 : ℚ
  q2 : ℚ
  r0 : ℚ
  r1 : ℚ
  r2 : ℚ

namespace BLY

instance : Zero BLY := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One BLY := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add BLY :=
  ⟨fun a b ↦ ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2, a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2,
      a.r0 + b.r0, a.r1 + b.r1, a.r2 + b.r2⟩⟩
instance : Neg BLY := ⟨fun a ↦ ⟨-a.p0, -a.p1, -a.p2, -a.q0, -a.q1, -a.q2, -a.r0, -a.r1, -a.r2⟩⟩
instance : Sub BLY :=
  ⟨fun a b ↦ ⟨a.p0 - b.p0, a.p1 - b.p1, a.p2 - b.p2, a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2,
      a.r0 - b.r0, a.r1 - b.r1, a.r2 - b.r2⟩⟩
instance : NatCast BLY := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast BLY := ⟨fun n ↦ ⟨n, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The product, from `x³ = 0`, `E³ = −2xE² − x²E` and `E⁴ = 3x²E²`. -/
instance : Mul BLY := ⟨fun a b ↦
  { p0 := a.p0 * b.p0,
    p1 := a.p0 * b.p1 + a.p1 * b.p0,
    p2 := a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0,
    q0 := a.p0 * b.q0 + a.q0 * b.p0,
    q1 := a.p0 * b.q1 + a.p1 * b.q0 + a.q0 * b.p1 + a.q1 * b.p0,
    q2 := a.p0 * b.q2 + a.p1 * b.q1 + a.p2 * b.q0 + a.q0 * b.p2 - a.q0 * b.r0 + a.q1 * b.p1 + a.q2 * b.p0 - a.r0 * b.q0,
    r0 := a.p0 * b.r0 + a.q0 * b.q0 + a.r0 * b.p0,
    r1 := a.p0 * b.r1 + a.p1 * b.r0 + a.q0 * b.q1 - 2 * a.q0 * b.r0 + a.q1 * b.q0 + a.r0 * b.p1 - 2 * a.r0 * b.q0 + a.r1 * b.p0,
    r2 := a.p0 * b.r2 + a.p1 * b.r1 + a.p2 * b.r0 + a.q0 * b.q2 - 2 * a.q0 * b.r1 + a.q1 * b.q1 - 2 * a.q1 * b.r0 + a.q2 * b.q0 + a.r0 * b.p2 - 2 * a.r0 * b.q1 + 3 * a.r0 * b.r0 + a.r1 * b.p1 - 2 * a.r1 * b.q0 + a.r2 * b.p0 }⟩

section Proj
variable (a b : BLY) (n : ℕ) (k : ℤ)

@[simp] theorem zero_p0 : (0 : BLY).p0 = 0 := rfl
@[simp] theorem one_p0 : (1 : BLY).p0 = 1 := rfl
@[simp] theorem add_p0 : (a + b).p0 = a.p0 + b.p0 := rfl
@[simp] theorem neg_p0 : (-a).p0 = -a.p0 := rfl
@[simp] theorem sub_p0 : (a - b).p0 = a.p0 - b.p0 := rfl
@[simp] theorem natCast_p0 : ((n : ℕ) : BLY).p0 = n := rfl
@[simp] theorem intCast_p0 : ((k : ℤ) : BLY).p0 = k := rfl
@[simp] theorem mul_p0 : (a * b).p0 =
    a.p0 * b.p0 := rfl
@[simp] theorem zero_p1 : (0 : BLY).p1 = 0 := rfl
@[simp] theorem one_p1 : (1 : BLY).p1 = 0 := rfl
@[simp] theorem add_p1 : (a + b).p1 = a.p1 + b.p1 := rfl
@[simp] theorem neg_p1 : (-a).p1 = -a.p1 := rfl
@[simp] theorem sub_p1 : (a - b).p1 = a.p1 - b.p1 := rfl
@[simp] theorem natCast_p1 : ((n : ℕ) : BLY).p1 = 0 := rfl
@[simp] theorem intCast_p1 : ((k : ℤ) : BLY).p1 = 0 := rfl
@[simp] theorem mul_p1 : (a * b).p1 =
    a.p0 * b.p1 + a.p1 * b.p0 := rfl
@[simp] theorem zero_p2 : (0 : BLY).p2 = 0 := rfl
@[simp] theorem one_p2 : (1 : BLY).p2 = 0 := rfl
@[simp] theorem add_p2 : (a + b).p2 = a.p2 + b.p2 := rfl
@[simp] theorem neg_p2 : (-a).p2 = -a.p2 := rfl
@[simp] theorem sub_p2 : (a - b).p2 = a.p2 - b.p2 := rfl
@[simp] theorem natCast_p2 : ((n : ℕ) : BLY).p2 = 0 := rfl
@[simp] theorem intCast_p2 : ((k : ℤ) : BLY).p2 = 0 := rfl
@[simp] theorem mul_p2 : (a * b).p2 =
    a.p0 * b.p2 + a.p1 * b.p1 + a.p2 * b.p0 := rfl
@[simp] theorem zero_q0 : (0 : BLY).q0 = 0 := rfl
@[simp] theorem one_q0 : (1 : BLY).q0 = 0 := rfl
@[simp] theorem add_q0 : (a + b).q0 = a.q0 + b.q0 := rfl
@[simp] theorem neg_q0 : (-a).q0 = -a.q0 := rfl
@[simp] theorem sub_q0 : (a - b).q0 = a.q0 - b.q0 := rfl
@[simp] theorem natCast_q0 : ((n : ℕ) : BLY).q0 = 0 := rfl
@[simp] theorem intCast_q0 : ((k : ℤ) : BLY).q0 = 0 := rfl
@[simp] theorem mul_q0 : (a * b).q0 =
    a.p0 * b.q0 + a.q0 * b.p0 := rfl
@[simp] theorem zero_q1 : (0 : BLY).q1 = 0 := rfl
@[simp] theorem one_q1 : (1 : BLY).q1 = 0 := rfl
@[simp] theorem add_q1 : (a + b).q1 = a.q1 + b.q1 := rfl
@[simp] theorem neg_q1 : (-a).q1 = -a.q1 := rfl
@[simp] theorem sub_q1 : (a - b).q1 = a.q1 - b.q1 := rfl
@[simp] theorem natCast_q1 : ((n : ℕ) : BLY).q1 = 0 := rfl
@[simp] theorem intCast_q1 : ((k : ℤ) : BLY).q1 = 0 := rfl
@[simp] theorem mul_q1 : (a * b).q1 =
    a.p0 * b.q1 + a.p1 * b.q0 + a.q0 * b.p1 + a.q1 * b.p0 := rfl
@[simp] theorem zero_q2 : (0 : BLY).q2 = 0 := rfl
@[simp] theorem one_q2 : (1 : BLY).q2 = 0 := rfl
@[simp] theorem add_q2 : (a + b).q2 = a.q2 + b.q2 := rfl
@[simp] theorem neg_q2 : (-a).q2 = -a.q2 := rfl
@[simp] theorem sub_q2 : (a - b).q2 = a.q2 - b.q2 := rfl
@[simp] theorem natCast_q2 : ((n : ℕ) : BLY).q2 = 0 := rfl
@[simp] theorem intCast_q2 : ((k : ℤ) : BLY).q2 = 0 := rfl
@[simp] theorem mul_q2 : (a * b).q2 =
    a.p0 * b.q2 + a.p1 * b.q1 + a.p2 * b.q0 + a.q0 * b.p2 - a.q0 * b.r0 + a.q1 * b.p1 + a.q2 * b.p0 - a.r0 * b.q0 := rfl
@[simp] theorem zero_r0 : (0 : BLY).r0 = 0 := rfl
@[simp] theorem one_r0 : (1 : BLY).r0 = 0 := rfl
@[simp] theorem add_r0 : (a + b).r0 = a.r0 + b.r0 := rfl
@[simp] theorem neg_r0 : (-a).r0 = -a.r0 := rfl
@[simp] theorem sub_r0 : (a - b).r0 = a.r0 - b.r0 := rfl
@[simp] theorem natCast_r0 : ((n : ℕ) : BLY).r0 = 0 := rfl
@[simp] theorem intCast_r0 : ((k : ℤ) : BLY).r0 = 0 := rfl
@[simp] theorem mul_r0 : (a * b).r0 =
    a.p0 * b.r0 + a.q0 * b.q0 + a.r0 * b.p0 := rfl
@[simp] theorem zero_r1 : (0 : BLY).r1 = 0 := rfl
@[simp] theorem one_r1 : (1 : BLY).r1 = 0 := rfl
@[simp] theorem add_r1 : (a + b).r1 = a.r1 + b.r1 := rfl
@[simp] theorem neg_r1 : (-a).r1 = -a.r1 := rfl
@[simp] theorem sub_r1 : (a - b).r1 = a.r1 - b.r1 := rfl
@[simp] theorem natCast_r1 : ((n : ℕ) : BLY).r1 = 0 := rfl
@[simp] theorem intCast_r1 : ((k : ℤ) : BLY).r1 = 0 := rfl
@[simp] theorem mul_r1 : (a * b).r1 =
    a.p0 * b.r1 + a.p1 * b.r0 + a.q0 * b.q1 - 2 * a.q0 * b.r0 + a.q1 * b.q0 + a.r0 * b.p1 - 2 * a.r0 * b.q0 + a.r1 * b.p0 := rfl
@[simp] theorem zero_r2 : (0 : BLY).r2 = 0 := rfl
@[simp] theorem one_r2 : (1 : BLY).r2 = 0 := rfl
@[simp] theorem add_r2 : (a + b).r2 = a.r2 + b.r2 := rfl
@[simp] theorem neg_r2 : (-a).r2 = -a.r2 := rfl
@[simp] theorem sub_r2 : (a - b).r2 = a.r2 - b.r2 := rfl
@[simp] theorem natCast_r2 : ((n : ℕ) : BLY).r2 = 0 := rfl
@[simp] theorem intCast_r2 : ((k : ℤ) : BLY).r2 = 0 := rfl
@[simp] theorem mul_r2 : (a * b).r2 =
    a.p0 * b.r2 + a.p1 * b.r1 + a.p2 * b.r0 + a.q0 * b.q2 - 2 * a.q0 * b.r1 + a.q1 * b.q1 - 2 * a.q1 * b.r0 + a.q2 * b.q0 + a.r0 * b.p2 - 2 * a.r0 * b.q1 + 3 * a.r0 * b.r0 + a.r1 * b.p1 - 2 * a.r1 * b.q0 + a.r2 * b.p0 := rfl

end Proj

instance : CommRing BLY where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  npow := npowRec
  sub_eq_add_neg _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

end BLY

open BLY

/-- The constant `c`. -/
def cst (c : ℚ) : BLY := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The class `x = H − E`. -/
def xx : BLY := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- The exceptional divisor `E`. -/
def EE : BLY := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩

/-- `H = x + E`. -/
def HH : BLY := xx + EE

/-- `L = 3x + 2E = [Ỹ]`. -/
def LL : BLY := cst 3 * xx + cst 2 * EE

/-- `c₁(Ỹ) = 2x + E`. -/
def c1Y : BLY := cst 2 * xx + EE

/-- `∫_B`: the coefficient of `x²E²`. -/
def intB (a : BLY) : ℚ := a.r2

/-- `∫_Ỹ = ∫_B L · (−)`. -/
def intY (a : BLY) : ℚ := intB (LL * a)

@[simp] theorem cst_mul (c : ℚ) (a : BLY) :
    cst c * a = ⟨c * a.p0, c * a.p1, c * a.p2, c * a.q0, c * a.q1, c * a.q2, c * a.r0, c * a.r1,
      c * a.r2⟩ := by
  ext <;> simp [cst]

/-- **The relations of `H^•(B)`:** `x³ = 0` and `(x + E)²E = 0`.

Follow-on paper: lem:bly-objects -/
theorem xx_cube : xx ^ 3 = 0 ∧ HH ^ 2 * EE = 0 := by
  constructor <;> ext <;> norm_num [pow_succ, xx, HH, EE]

/-- **Intersection numbers:** `∫_B x²H² = 1`, `∫_Ỹ c₁³ = 18`, `∫_Ỹ H³ = 3`, `∫_Ỹ x²H = 2`,
`∫_Ỹ E³ = 0`.

Follow-on paper: lem:bly-objects -/
theorem intB_numbers :
    intB (xx ^ 2 * HH ^ 2) = 1 ∧ intY (c1Y ^ 3) = 18 ∧ intY (HH ^ 3) = 3 ∧
      intY (xx ^ 2 * HH) = 2 ∧ intY (EE ^ 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [intB, intY, pow_succ, xx, HH, EE, LL, c1Y, cst]

open Finset in
/-- The truncated series `∑_{k ≤ 4} f(k) D^k`. -/
def ser (f : ℕ → ℚ) (D : BLY) : BLY := ∑ k ∈ range 5, cst (f k) * D ^ k

/-- `1/k!`. -/
def expS (k : ℕ) : ℚ := 1 / (k.factorial : ℚ)

/-- The coefficients of `D/(1 − e^{−D})`. -/
def tdS : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 12
  | 3 => 0
  | _ => -1 / 720

/-- `ch O(aH + bE) = e^{aH + bE}`. -/
def chLB (a b : ℚ) : BLY := ser expS (cst a * HH + cst b * EE)

/-- `td(B)`, from the toric divisors: three of class `x`, two of class `H`, and `E`. -/
def tdB : BLY := ser tdS xx ^ 3 * ser tdS HH ^ 2 * ser tdS EE

/-- `td(B)(1 − e^{−L})`, so that `χ_Ỹ(α, β) = ∫_B α^∨ β tdL` on restricted classes. -/
def tdL : BLY := tdB * (1 - ser expS (-LL))

/-- The duality `α ↦ α^∨`: sign `(−1)^{deg}`. -/
def dual (a : BLY) : BLY := ⟨a.p0, -a.p1, a.p2, -a.q0, a.q1, -a.q2, a.r0, -a.r1, a.r2⟩

/-- The Euler pairing `χ_Ỹ(α, β) = ∫_B α^∨ · β · td(B)(1 − e^{−L})` on ambient classes. -/
def chiB (a b : BLY) : ℚ := intB (dual a * b * tdL)

open Finset in
/-- **`ch O(aH + bE)` in coordinates.**

Follow-on paper: lem:bly-objects -/
theorem chLB_eq (a b : ℚ) : chLB a b = ⟨1, a, a ^ 2 / 2, a + b, a * (a + b),
    (a + b) * (2 * a ^ 2 - 2 * a * b - b ^ 2) / 6, (a + b) ^ 2 / 2, (a - 2 * b) * (a + b) ^ 2 / 6,
    (a + b) ^ 2 * (a ^ 2 - 2 * a * b + 3 * b ^ 2) / 24⟩ := by
  simp only [chLB, ser, expS, sum_range_succ, sum_range_zero, HH, xx, EE]
  ext <;> simp [pow_succ, Nat.factorial, cst] <;> ring

open Finset in
/-- **`td(B)` in coordinates.**

Follow-on paper: lem:bly-objects -/
theorem tdB_eq : tdB = ⟨1, 5 / 2, 35 / 12, 3 / 2, 43 / 12, 43 / 12, 1, 3 / 2, 1⟩ := by
  simp only [tdB, ser, tdS, sum_range_succ, sum_range_zero, HH, xx, EE]
  ext <;> norm_num [pow_succ, cst]

open Finset in
/-- **`td(B)(1 − e^{−L})` in coordinates.**

Follow-on paper: lem:bly-objects -/
theorem tdL_eq : tdL = ⟨0, 3, 3, 2, 7 / 2, 7 / 2, 1, 3 / 2, 1⟩ := by
  rw [tdL, tdB_eq]
  simp only [ser, expS, sum_range_succ, sum_range_zero, LL, xx, EE]
  ext <;> norm_num [pow_succ, Nat.factorial, cst]

/-- `χ(O(aH + bE)) = (a + 1)(a² + 2a − b² + b + 2)/2`. -/
def chiF (a b : ℚ) : ℚ := (a + 1) * (a ^ 2 + 2 * a - b ^ 2 + b + 2) / 2

/-- **The master formula:** `χ(O(aH + bE), O(a'H + b'E)) = χF(a' − a, b' − b)`, by
Hirzebruch–Riemann–Roch on ambient classes.

Follow-on paper: lem:bly-objects -/
theorem chiB_chLB (a b a' b' : ℚ) : chiB (chLB a b) (chLB a' b') = chiF (a' - a) (b' - b) := by
  rw [chiB, chLB_eq, chLB_eq, tdL_eq]
  simp only [intB, dual, chiF, mul_r2, mul_r1, mul_r0, mul_q2, mul_q1, mul_q0, mul_p2, mul_p1,
    mul_p0]
  ring

/-! ### Classes of objects and the Euler matrices -/

/-- An integer combination `∑ c [O(aH + bE)]`, as a list of `(c, a, b)`. -/
abbrev KC := List (ℤ × ℤ × ℤ)

/-- The Chern character of a class in `KC`. -/
def chK (u : KC) : BLY := (u.map fun t ↦ cst t.1 * chLB t.2.1 t.2.2).sum

/-- The Euler pairing on `KC`, extended bilinearly from `chiF`. -/
def chiK (u v : KC) : ℚ :=
  (u.map fun t ↦ (v.map fun t' ↦ (t.1 : ℚ) * t'.1 * chiF (t'.2.1 - t.2.1) (t'.2.2 - t.2.2)).sum).sum

theorem dual_add (a b : BLY) : dual (a + b) = dual a + dual b := by ext <;> simp [dual] <;> ring

theorem dual_cst_mul (c : ℚ) (a : BLY) : dual (cst c * a) = cst c * dual a := by
  ext <;> simp [dual]

theorem chiB_add_left (a a' b : BLY) : chiB (a + a') b = chiB a b + chiB a' b := by
  simp only [chiB, dual_add, add_mul, intB, add_r2]

theorem chiB_add_right (a b b' : BLY) : chiB a (b + b') = chiB a b + chiB a b' := by
  simp only [chiB, mul_add, add_mul, intB, add_r2]

theorem chiB_cst_left (c : ℚ) (a b : BLY) : chiB (cst c * a) b = c * chiB a b := by
  rw [chiB, chiB, dual_cst_mul, mul_assoc, mul_assoc, cst_mul]; simp only [intB, mul_assoc]

theorem chiB_cst_right (c : ℚ) (a b : BLY) : chiB a (cst c * b) = c * chiB a b := by
  rw [chiB, chiB, mul_comm (cst c) b, ← mul_assoc, mul_assoc (dual a * b), mul_comm (cst c),
    ← mul_assoc, mul_comm _ (cst c), cst_mul]; simp only [intB]

theorem chiB_zero_left (b : BLY) : chiB 0 b = 0 := by simp [chiB, dual, intB]

theorem chiB_zero_right (a : BLY) : chiB a 0 = 0 := by simp [chiB, intB]

theorem chiB_chLB_chK (a b : ℤ) (v : KC) :
    chiB (chLB a b) (chK v) =
      (v.map fun t' ↦ (t'.1 : ℚ) * chiF (t'.2.1 - a) (t'.2.2 - b)).sum := by
  induction v with
  | nil => simp [chK, chiB_zero_right]
  | cons t' v ih =>
    simp only [chK, List.map_cons, List.sum_cons] at ih ⊢
    rw [chiB_add_right, chiB_cst_right, ih, chiB_chLB]

/-- **`chiK` is the HRR pairing of the Chern characters.**

Follow-on paper: lem:bly-objects -/
theorem chiB_chK (u v : KC) : chiB (chK u) (chK v) = chiK u v := by
  induction u with
  | nil => simp [chK, chiK, chiB_zero_left]
  | cons t u ih =>
    have h := chiB_chLB_chK t.2.1 t.2.2 v
    simp only [chK, List.map_cons, List.sum_cons] at ih h ⊢
    rw [chiB_add_left, chiB_cst_left, ih, h]
    simp only [chiK, List.map_cons, List.sum_cons, mul_assoc, List.sum_map_mul_left]

/-- `O(aH + bE)`. -/
def lb (a b : ℤ) : KC := [(1, a, b)]

/-- `Φ₋₁(O_ℓ(b)) = j_*(p^*O_ℓ(b) ⊗ O(E)|_E)`, of class `[O(bH + E)] − [O(bH)]`. -/
def phi (b : ℤ) : KC := [(1, b, 1), (-1, b, 0)]

/-- `π^*κ₁`, `κ₁ = [O] − 5[O(−1)] + [O(−2)] ∈ K_num(Ku(Y))`. -/
def ku1 : KC := [(1, 0, 0), (-5, -1, 0), (1, -2, 0)]

/-- `π^*κ₂`, `κ₂ = 5[O] − 15[O(−1)] + [O(−3)] ∈ K_num(Ku(Y))`. -/
def ku2 : KC := [(5, 0, 0), (-15, -1, 0), (1, -3, 0)]

/-- An Orlov decomposition `⟨Φ₋₁(O(−1)), Φ₋₁(O), π^*Ku(Y), O, π^*O(1)⟩`. -/
def orlovSeq : Fin 6 → KC := ![phi (-1), phi 0, ku1, ku2, lb 0 0, lb 1 0]

/-- Regime I: `⟨Φ₋₁(O(−1)), Φ₋₁(O), π^*O(−1), π^*Ku(Y), O⟩`. -/
def seqI : Fin 6 → KC := ![phi (-1), phi 0, lb (-1) 0, ku1, ku2, lb 0 0]

/-- Regime II: `⟨Φ₋₁(O(−1)), π^*O(−1), Φ₋₁(O), π^*Ku(Y), O⟩`. -/
def seqII : Fin 6 → KC := ![phi (-1), lb (-1) 0, phi 0, ku1, ku2, lb 0 0]

/-- Regime III at `π/4`: `⟨O(E − H), Φ₋₁(O(−1)), Φ₋₁(O), π^*Ku(Y), O⟩`. -/
def seqIIIq : Fin 6 → KC := ![lb (-1) 1, phi (-1), phi 0, ku1, ku2, lb 0 0]

/-- Regime III on the window: `⟨O(E − H), Φ₋₁(O), π^*Ku(Y), O, O(H − E)⟩`. -/
def seqIII : Fin 6 → KC := ![lb (-1) 1, phi 0, ku1, ku2, lb 0 0, lb 1 (-1)]

/-- The Euler matrix `(χ(F_i, F_j))` of a sequence of classes. -/
def gram (f : Fin 6 → KC) : Matrix (Fin 6) (Fin 6) ℚ := fun i j ↦ chiK (f i) (f j)

/-- **The Orlov decomposition `orlovSeq`:** block upper unitriangular.

Follow-on paper: lem:bly-objects -/
theorem gram_orlov : gram orlovSeq = !![1, 2, 3, 6, -2, -3; 0, 1, 0, -3, -1, -2;
    0, 0, -9, -45, -9, -36; 0, 0, -36, -189, -36, -135; 0, 0, 0, 0, 1, 5; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, orlovSeq, chiK, chiF, phi, lb, ku1, ku2]

/-- **Regime I:** block upper unitriangular.

Follow-on paper: lem:bly-objects -/
theorem gram_I : gram seqI = !![1, 2, -1, 3, 6, -2; 0, 1, 0, 0, -3, -1; 0, 0, 1, 0, 9, 5;
    0, 0, 0, -9, -45, -9; 0, 0, 0, -36, -189, -36; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, seqI, chiK, chiF, phi, lb, ku1, ku2]

/-- **Regime II:** block upper unitriangular; `π^*O(−1)` and `Φ₋₁(O)` are numerically orthogonal.

Follow-on paper: lem:bly-objects -/
theorem gram_II : gram seqII = !![1, -1, 2, 3, 6, -2; 0, 1, 0, 0, 9, 5; 0, 0, 1, 0, -3, -1;
    0, 0, 0, -9, -45, -9; 0, 0, 0, -36, -189, -36; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, seqII, chiK, chiF, phi, lb, ku1, ku2]

/-- **Regime III at `π/4`:** block upper unitriangular.

Follow-on paper: lem:bly-objects -/
theorem gram_IIIq : gram seqIIIq = !![1, 1, 2, 3, 15, 3; 0, 1, 2, 3, 6, -2; 0, 0, 1, 0, -3, -1;
    0, 0, 0, -9, -45, -9; 0, 0, 0, -36, -189, -36; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, seqIIIq, chiK, chiF, phi, lb, ku1, ku2]

/-- **Regime III on the window:** block upper unitriangular.

Follow-on paper: lem:bly-objects -/
theorem gram_III : gram seqIII = !![1, 2, 3, 15, 3, 6; 0, 1, 0, -3, -1, -4;
    0, 0, -9, -45, -9, -27; 0, 0, -36, -189, -36, -105; 0, 0, 0, 0, 1, 3; 0, 0, 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, seqIII, chiK, chiF, phi, lb, ku1, ku2]

/-- **The block of `π^*Ku(Y)`:** `[[−9, −45], [−36, −189]]`, determinant `81`.

Follow-on paper: lem:bly-objects -/
theorem ku_gram_det : chiK ku1 ku1 = -9 ∧ chiK ku1 ku2 = -45 ∧ chiK ku2 ku1 = -36 ∧
    chiK ku2 ku2 = -189 ∧ (-9 : ℚ) * -189 - (-45) * -36 = 81 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> norm_num [chiK, chiF, ku1, ku2]

/-- **`χ(Φ₋₁(O(b)), π^*O(−1)) = b`** for every `b`.

Follow-on paper: lem:bly-objects -/
theorem chi_phi_H (b : ℤ) : chiK (phi b) (lb (-1) 0) = b := by
  simp only [chiK, phi, lb, chiF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

/-- **`χ(π^*O(−1), Φ₋₁(O(b))) = 0`** for every `b`.

Follow-on paper: lem:bly-objects -/
theorem chi_H_phi (b : ℤ) : chiK (lb (-1) 0) (phi b) = 0 := by
  simp only [chiK, phi, lb, chiF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

/-- **Pairings inside `Φ₋₁(D^b(ℓ))`:** `χ(Φ₋₁(O(b)), Φ₋₁(O(b'))) = χ_ℓ(O(b' − b))`.

Follow-on paper: lem:bly-objects -/
theorem chi_phi_phi (b b' : ℤ) : chiK (phi b) (phi b') = b' - b + 1 := by
  simp only [chiK, phi, chiF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

/-- **The orthogonality steps of the transport arguments.** (1) In the satellite plane,
`χ(aΦ₋₁(O) + bΦ₋₁(O(−1)), π^*O(−1)) = 0` forces `b = 0`. (2) For `ζ₊`,
`χ(Φ₋₁(O(−1)), π^*O(−1) + cΦ₋₁(O(−1))) = 0` forces `c = 1`, the class of `O(E − H)`.
(3) `χ(O(H − E), G) = 0` for `G = O(E − H), Φ₋₁(O), π^*κ₁, π^*κ₂, O`.

Follow-on paper: lem:bly-objects -/
theorem slope_steps :
    (∀ a b : ℚ, a * chiK (phi 0) (lb (-1) 0) + b * chiK (phi (-1)) (lb (-1) 0) = 0 → b = 0) ∧
    (∀ c : ℚ, chiK (phi (-1)) (lb (-1) 0) + c * chiK (phi (-1)) (phi (-1)) = 0 → c = 1) ∧
    chiK (lb 1 (-1)) (lb (-1) 1) = 0 ∧ chiK (lb 1 (-1)) (phi 0) = 0 ∧
    chiK (lb 1 (-1)) ku1 = 0 ∧ chiK (lb 1 (-1)) ku2 = 0 ∧ chiK (lb 1 (-1)) (lb 0 0) = 0 := by
  refine ⟨fun a b h ↦ ?_, fun c h ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chi_phi_H, chi_phi_H] at h; push_cast at h; linarith
  · rw [chi_phi_H, chi_phi_phi] at h; push_cast at h; linarith
  all_goals norm_num [chiK, chiF, phi, lb, ku1, ku2]

end K3Atoms.BlowupLineThreefold
