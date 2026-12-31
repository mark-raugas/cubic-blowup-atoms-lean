/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupPlaneKTheory
public import CubicBlowupAtoms.BlowupPlaneSpectrum
public import CubicBlowupAtoms.ComplexRootCert

/-!
# The plane blow-up of a cubic fourfold: the exact parts of the proof of (H2)

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_P X`, `X ∈ 𝒞₈`: the finite statements behind Lemma `lem:blpl-frame`, Theorem `thm:blpl-H2`
(Steps 1–3), Remark `rem:blpl-H2mech` and Lemma `lem:blpl-H2geom`(4) of the follow-on paper. The
K-theoretic identities of the proof (pairings on `Φ⁺K(P)`, twists, the final solve) are in
`CubicBlowupAtoms.BlowupPlaneKTheory`.

## Main results

* The frame (`lem:blpl-frame`): `frameGram_eq`, `frameGram_det` (the Gram matrix
  `(∫_X̃ fᵃ⁺ᵃ'Hᵇ⁺ᵇ')` of the nine classical products `fᵃHᵇ` has determinant `648`), the
  triangularity step `det_eq_one_of_degree` (a matrix that is the identity on and above the
  degree is unimodular) and `frame_triangular` (so the Gram matrix of nine classes
  `fᵃHᵇ + (lower degree)` is again `648`, and they are linearly independent);
* `K(ℙ²) ⊗ ℂ` in Chern-character coordinates `(r, d, c)`: `ePl x = (1, x, x²/2) = ch e^{xh}`,
  `ePl_smul_iff` (`e^{ah} ∝ e^{bh}` iff `a = b`), `cone_eq` (Step 1: `2rc = d²`, `r ≠ 0` gives
  `r e^{(d/r)h}`, and `r = 0` forces `d = 0`);
* Step 2: `reality_iff` (`conj Φ⁺(e^{(x−1)h}) ∝ Φ⁺(e^{(x−2)h}) ⊗ O(L)` iff `x + x̄ = 0`);
* `PLinesInput`, `PLinesInput.x_eq_zero`: the analytic inputs of Steps 1–3, stated through their
  consequences, give `x = 0`;
* Remark `rem:blpl-H2mech`: `stokes_iff`, `stokes_three` (the line `Φ⁺O_P + μΦ⁺O_P(−1)` of `η₀` at
  `ψ = π` satisfies reality iff the Stokes number is `μ = −3`; the variable `s` in Lean),
  `no_jump_iff`, `no_jump_re` (without the jump, reality would force `Re x = −3/2`), and the same
  in `K_num(X̃)` for rational `μ`: `PhiM_lin`,
  `stokes_three_PLR`;
* Lemma `lem:blpl-H2geom`(4) (certified): `crossing_root` (the cubic factor `C` of
  `disc P₆` has exactly one zero in the disc `|σ − c₀| < 10⁻⁴`, `c₀ = (−6558425 + 5425433 i)·10⁻¹⁰`,
  simple, and none on its boundary), `crossing_Dpl` (the closed disc meets `Δ = 0` in exactly one
  point).

## Implementation notes

The analytic steps are not formalized: Sabbah's Hukuhara–Turrittin theorem with a parameter,
the transport of the Stokes subspaces (`lem:blpl-deform`), the P-plane (`prop:blpl-Pplane`, via
the Meijer-`G` decay `lem:blpl-meijer` and Kato's projector), the slope rule and the certified
root geometry of `lem:blpl-H2geom`(1)–(3) (`5·10⁶` Smith discs). They enter `PLinesInput` as its
fields, in the form in which the proof uses them.
-/

@[expose] public section

namespace K3Atoms.BlowupPlane

open PLR

/-! ### The two-variable frame (`lem:blpl-frame`) -/

/-- The nine classical products `fᵃHᵇ` of `lem:blpl-frame`, ordered by degree:
`1, f, H, f², fH, H², fH², H³, fH³`. -/
def frameMon : Fin 9 → PLR := ![1, ff, HH, ff ^ 2, ff * HH, HH ^ 2, ff * HH ^ 2, HH ^ 3, ff * HH ^ 3]

/-- Their degrees `a + b`. -/
def frameDeg : Fin 9 → ℕ := ![0, 1, 1, 2, 2, 2, 3, 3, 4]

/-- The Gram matrix `(∫_X̃ mᵢ mⱼ)` of the nine products. -/
def frameGram : Matrix (Fin 9) (Fin 9) ℚ := Matrix.of fun i j ↦ intXt (frameMon i * frameMon j)

theorem frameGram_eq : frameGram =
    !![0, 0, 0, 0, 0, 0, 0, 0, 3;
      0, 0, 0, 0, 0, 0, 2, 3, 0;
      0, 0, 0, 0, 0, 0, 3, 3, 0;
      0, 0, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 2, 3, 0, 0, 0;
      0, 0, 0, 2, 3, 3, 0, 0, 0;
      0, 2, 3, 0, 0, 0, 0, 0, 0;
      0, 3, 3, 0, 0, 0, 0, 0, 0;
      3, 0, 0, 0, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frameGram, frameMon, intXt, intY, pow_succ, LL, HH, ff, cst]

/-- The rows of `frameGram` in reverse order, as a product `L·U` (`L` unit lower triangular,
`U` upper triangular with diagonal `3, 3, 1, 2, 2, 2, 3, 1, 3`). -/
theorem frameGram_rev_eq : frameGram.submatrix Fin.revPerm id =
    (!![1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 2 / 3, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 2 / 3, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 1] : Matrix (Fin 9) (Fin 9) ℚ) *
    !![3, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 3, 3, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 3, 3, 0, 0, 0;
      0, 0, 0, 0, 2, 3, 0, 0, 0;
      0, 0, 0, 0, 0, 2, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 3, 3, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 3] := by
  rw [frameGram_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.revPerm] <;> norm_num

/-- **The Gram determinant of the nine classical products is `648`** (`lem:blpl-frame`): the
`fᵃHᵇ` are a basis of `H^•_amb` (of dimension `9`). -/
theorem frameGram_det : frameGram.det = 648 := by
  have hs : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 9)) = 1 := by decide
  have h := Matrix.det_permute Fin.revPerm frameGram
  rw [hs, frameGram_rev_eq, Matrix.det_mul, Matrix.det_of_isLowerTriangular,
    Matrix.det_of_isUpperTriangular] at h
  · simp [Fin.prod_univ_succ] at h
    norm_num at h
    linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

/-- **Triangularity.** A matrix whose entries vanish on and above the degree, off the diagonal
(`T i j = 0` for `i ≠ j`, `deg i ≤ deg j`), with unit diagonal and a monotone degree, has
determinant `1`. -/
theorem det_eq_one_of_degree {n : ℕ} {R : Type*} [CommRing R] (deg : Fin n → ℕ)
    (hdeg : Monotone deg) (T : Matrix (Fin n) (Fin n) R)
    (hT : ∀ i j, i ≠ j → deg i ≤ deg j → T i j = 0) (hd : ∀ i, T i i = 1) : T.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular T]
  · simp [hd]
  · intro i j hij
    exact hT i j (ne_of_lt hij) (hdeg (le_of_lt hij))

theorem frameDeg_monotone : Monotone frameDeg := by
  unfold Monotone; decide

/-- **The frame of `lem:blpl-frame`.** Let `T` be the coordinate matrix of nine classes
`qᵢ = mᵢ + (terms of lower degree)` in the basis `mᵢ = fᵃHᵇ` (the quantum products
`f^{⋆a} ⋆ H^{⋆b}`: by the dimension axiom the `β`-term of a quantum product lowers the degree by
`c₁·β ≥ 1`). Then the Gram matrix of the `qᵢ` still has determinant `648`; in
particular the `qᵢ` are a basis for every `σ`. -/
theorem frame_triangular (T : Matrix (Fin 9) (Fin 9) ℚ)
    (hT : ∀ i j, i ≠ j → frameDeg i ≤ frameDeg j → T i j = 0) (hd : ∀ i, T i i = 1) :
    (T * frameGram * T.transpose).det = 648 ∧ T.det ≠ 0 := by
  have h1 := det_eq_one_of_degree frameDeg frameDeg_monotone T hT hd
  refine ⟨?_, by rw [h1]; norm_num⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1, frameGram_det]; norm_num

/-! ### `K(ℙ²) ⊗ ℂ` in Chern-character coordinates (`thm:blpl-H2`) -/

section KP2

variable {K : Type*} [Field K]

/-- `ch e^{xh} = 1 + xh + x²h²/2` on `ℙ²` (`h³ = 0`), as coordinates `(r, d, c)`. -/
def ePl (x : K) : Fin 3 → K := ![1, x, x ^ 2 / 2]

/-- **`e^{ah} ∝ e^{bh}` iff `a = b`.** -/
theorem ePl_smul_iff (a b : K) : (∃ μ : K, ePl a = μ • ePl b) ↔ a = b := by
  constructor
  · rintro ⟨μ, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [ePl] at h0 h1
    rw [h1, ← h0, one_mul]
  · rintro rfl; exact ⟨1, by simp⟩

/-- **Step 1, the cone.** If `ch G = (r, d, c)` satisfies `2rc − d² = 0` (`χ(G, 𝗀G) = 0`,
`𝗀 = − ⊗ O_P(−1)`, `pline_conic`), then `r = 0` forces `d = 0`, and `r ≠ 0` gives
`ch G = r·e^{(d/r)h}`. -/
theorem cone_eq [CharZero K] {r d c : K} (h : 2 * r * c - d ^ 2 = 0) :
    (r = 0 → d = 0) ∧ (r ≠ 0 → ![r, d, c] = r • ePl (d / r)) := by
  refine ⟨fun hr ↦ by rw [hr] at h; simpa using h, fun hr ↦ ?_⟩
  ext i
  fin_cases i
  · simp [ePl]
  · simp [ePl]; field_simp
  · simp [ePl]; field_simp; linear_combination h

end KP2

/-- **Step 2, reality.** Complex conjugation maps `𝒜_{η₊}(π) = ℂΦ⁺(e^{(x−1)h})` to
`𝒜_{η₋}(−π) = 𝒜_{η₋}(π) ⊗ O(L) = ℂΦ⁺(e^{(x−2)h}) ⊗ O(L)`. By `PhiP_twist`,
`Φ⁺(e^{yh})^∨ = −Φ⁻(e^{−yh})` (polynomial in `y`, so the conjugate of
`Φ⁺(e^{(x−1)h})` is `−Φ⁻(e^{(1−x̄)h})`) and `Φ⁺(G) ⊗ O(L) = Φ⁻(G(3))`, and `Φ⁻` is injective, so the
condition reads `e^{(1−x̄)h} ∝ e^{(x+1)h}`: it holds iff `x + x̄ = 0`. -/
theorem reality_iff (x : ℂ) :
    (∃ μ : ℂ, ePl (1 - (starRingEnd ℂ) x) = μ • ePl (x + 1)) ↔ x + (starRingEnd ℂ) x = 0 := by
  rw [ePl_smul_iff]
  constructor <;> intro h <;> linear_combination -h

/-- **The analytic inputs of Theorem `thm:blpl-H2`**, for the twist `x` of the line
`𝒜_{η₀}(ψ_c) = ℂΦ⁺(e^{xh})` at `σ = r₀ = 10⁻⁴` (the cone, Step 1, is `cone_eq`):

* Steps 1–2: Proposition `prop:blpl-Pplane` (`V_η(π) = Π⁺`), the transport of Lemma
  `lem:blpl-deform` and the `σ`-loop (the lines of `η±` on `[ψ_c, π]`), then complex conjugation
  and the monodromy around `z = 0`, give the reality condition of `reality_iff`;
* Step 3: the crossing loop of Lemma `lem:blpl-H2geom`(3),(4) (certified; the disc condition is
  `crossing_Dpl`) and the slope rule give `χ(Φ⁺e^{xh}, O(−H)) = 0`, whose value is
  `−x(x − 1)/2` (`step_chis`, exact for every `x`, as `chi_PhiP` is polynomial in `x`). -/
structure PLinesInput (x : ℂ) : Prop where
  /-- Step 2: `conj Φ⁺(e^{(x−1)h}) ∝ Φ⁺(e^{(x−2)h}) ⊗ O(L)`, in `K(P) ⊗ ℂ`. -/
  reality : ∃ μ : ℂ, ePl (1 - (starRingEnd ℂ) x) = μ • ePl (x + 1)
  /-- Step 3: `χ(Φ⁺e^{xh}, O(−H)) = −x(x − 1)/2 = 0`. -/
  crossing : -(x * (x - 1)) / 2 = 0

/-- **Theorem `thm:blpl-H2`, Steps 2–3**: the inputs force `x = 0`, i.e.
`𝒜_{η₀}(ψ_c) = ℂ Γ̂ Ch Φ⁺(O_P) = ℂ Γ̂ Ch j_*O_E(E)` (Step 4, the window, is then the mutation
of `mutation`/`step_chis`). -/
theorem PLinesInput.x_eq_zero {x : ℂ} (h : PLinesInput x) : x = 0 :=
  pline_solve ((reality_iff x).mp h.reality) (by linear_combination -2 * h.crossing)

/-! ### The Stokes number `−3` (`rem:blpl-H2mech`) -/

/-- **Reality at `ψ = π` for the line of `η₀`**, in `K(P) ⊗ K`: with
`𝒜_{η₀}(π) = ℂ(Φ⁺O_P + μΦ⁺O_P(−1))` (the Stokes number `μ` is the variable `s`, and `s'` stands
for `μ̄`), conjugation-duality gives the class `−(Φ⁻O_P + μ̄Φ⁻O_P(1))`, and `⊗ O(L)` the class
`Φ⁻O_P(3) + μΦ⁻O_P(2)`; these are proportional iff `μ = μ̄ = −3`. -/
theorem stokes_iff {K : Type*} [Field K] [CharZero K] (s s' : K) :
    (∃ μ : K, ePl (0 : K) + s' • ePl (1 : K) = μ • (ePl (3 : K) + s • ePl (2 : K))) ↔ s = -3 ∧ s' = -3 := by
  constructor
  · rintro ⟨μ, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [ePl] at h0 h1 h2
    have hμ : μ * (6 + 2 * s) = 0 := by linear_combination h1 - 2 * h2
    rcases mul_eq_zero.mp hμ with hμ | hs
    · rw [hμ] at h0 h1; simp at h1; rw [h1] at h0; norm_num at h0
    · have hs3 : s = -3 := by linear_combination hs / 2
      rw [hs3] at h0 h1
      have : μ = 1 := by linear_combination h1 - h0
      rw [this] at h1
      exact ⟨hs3, by linear_combination h1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [ePl] <;> norm_num

/-- **The Stokes number `μ = −3`** (`rem:blpl-H2mech`; `μ` is the variable `s`): reality at
`ψ = π` holds for `𝒜_{η₀}(π) = ℂ(Φ⁺O_P + μΦ⁺O_P(−1))` exactly for `μ = −3`, up to sign the
Stokes multiplier `3` of `ℙ²`. -/
theorem stokes_three (s : ℂ) :
    (∃ μ : ℂ, ePl (0 : ℂ) + (starRingEnd ℂ) s • ePl (1 : ℂ) = μ • (ePl (3 : ℂ) + s • ePl (2 : ℂ))) ↔ s = -3 := by
  rw [stokes_iff]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl; exact ⟨rfl, by simp [map_ofNat]⟩

/-- **Without the jump**: reality applied to `ℂΦ⁺(e^{xh})` at `ψ = π` reads
`e^{−x̄h} ∝ e^{(x+3)h}`, i.e. `x + x̄ = −3`. -/
theorem no_jump_iff (x : ℂ) :
    (∃ μ : ℂ, ePl (-(starRingEnd ℂ) x) = μ • ePl (x + 3)) ↔ x + (starRingEnd ℂ) x = -3 := by
  rw [ePl_smul_iff]
  constructor <;> intro h <;> linear_combination -h

/-- **`Re x = −3/2` without the jump**, against `x = 0`. -/
theorem no_jump_re {x : ℂ} (h : ∃ μ : ℂ, ePl (-(starRingEnd ℂ) x) = μ • ePl (x + 3)) :
    x.re = -3 / 2 := by
  have h := congrArg Complex.re ((no_jump_iff x).mp h)
  simp at h
  linarith

/-- The three classes `B₀ = ch Φ⁻O_P = 1 − e^{−E}`, `B₁ = H·B₀`, `B₂ = H²·B₀`. -/
def BM (k : ℕ) : PLR := HH ^ k * PhiM 0

/-- **`ch Φ⁻(e^{yh}) = B₀ + yB₁ + (y²/2)B₂`**: `Φ⁻` is linear in `ch G = (1, y, y²/2)`
(`H³E = 0`). -/
theorem PhiM_lin (y : ℚ) : PhiM y = BM 0 + cst y * BM 1 + cst (y ^ 2 / 2) * BM 2 := by
  ext <;> simp [BM, PhiM, chLB_eq, cst, pow_succ, HH] <;> ring

/-- `B₀, B₁, B₂` are linearly independent. -/
theorem BM_indep (a b c : ℚ) (h : cst a * BM 0 + cst b * BM 1 + cst c * BM 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := congrArg PLR.c01 h
  have h2 := congrArg PLR.c11 h
  have h3 := congrArg PLR.c21 h
  simp [BM, PhiM, chLB_eq, cst, pow_succ, HH] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The Stokes number `−3` in `K_num(X̃)`**, for a rational Stokes number `μ` (the variable
`s`): the dual of `A = Φ⁺O_P + μΦ⁺O_P(−1)` is a multiple of `A ⊗ O(L)` iff `μ = −3`. -/
theorem stokes_three_PLR (s : ℚ) :
    (∃ μ : ℚ, dual (PhiP 0 + cst s * PhiP (-1)) =
      cst μ * ((PhiP 0 + cst s * PhiP (-1)) * chLB 2 1)) ↔ s = -3 := by
  have hd : dual (PhiP 0 + cst s * PhiP (-1)) = -(PhiM 0 + cst s * PhiM 1) := by
    rw [dual_add, dual_cst_mul, (PhiP_twist 0).2, (PhiP_twist (-1)).2]; norm_num; ring
  have ht : (PhiP 0 + cst s * PhiP (-1)) * chLB 2 1 = PhiM 3 + cst s * PhiM 2 := by
    rw [add_mul, mul_assoc, (PhiP_twist 0).1, (PhiP_twist (-1)).1]; norm_num
  rw [hd, ht]
  have key : ∀ μ : ℚ, -(PhiM 0 + cst s * PhiM 1) = cst μ * (PhiM 3 + cst s * PhiM 2) ↔
      ePl (0 : ℚ) + s • ePl (1 : ℚ) = (-μ) • (ePl (3 : ℚ) + s • ePl (2 : ℚ)) := by
    intro μ
    have e : ∀ a b c : ℚ, cst a * BM 0 + cst b * BM 1 + cst c * BM 2 = 0 ↔
        a = 0 ∧ b = 0 ∧ c = 0 := fun a b c ↦
      ⟨BM_indep a b c, by rintro ⟨rfl, rfl, rfl⟩; ext <;> simp [cst]⟩
    rw [← sub_eq_zero]
    have hc : -(PhiM 0 + cst s * PhiM 1) - cst μ * (PhiM 3 + cst s * PhiM 2) =
        cst (-(1 + s) - μ * (1 + s)) * BM 0 + cst (-s - μ * (3 + 2 * s)) * BM 1 +
          cst (-(s / 2) - μ * (9 / 2 + 2 * s)) * BM 2 := by
      simp only [PhiM_lin]
      ext <;> simp [cst] <;> ring
    rw [hc, e]
    constructor
    · rintro ⟨h0, h1, h2⟩
      ext i; fin_cases i
      · simp [ePl]; linear_combination -h0
      · simp [ePl]; linear_combination -h1
      · simp [ePl]; linear_combination -h2
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [ePl] at h0 h1 h2
      refine ⟨by linear_combination -h0, by linear_combination -h1, by linear_combination -h2⟩
  simp only [key]
  rw [show (∃ μ : ℚ, ePl (0 : ℚ) + s • ePl (1 : ℚ) = (-μ) • (ePl (3 : ℚ) + s • ePl (2 : ℚ))) ↔
      ∃ μ : ℚ, ePl (0 : ℚ) + s • ePl (1 : ℚ) = μ • (ePl (3 : ℚ) + s • ePl (2 : ℚ)) from
    ⟨fun ⟨μ, h⟩ ↦ ⟨-μ, h⟩, fun ⟨μ, h⟩ ↦ ⟨-μ, by rw [neg_neg]; exact h⟩⟩, stokes_iff]
  constructor
  · exact fun h ↦ h.1
  · rintro rfl; exact ⟨rfl, rfl⟩

/-! ### The crossing point (`lem:blpl-H2geom`(4)) -/

open Complex Metric Finset ComplexRootCert

/-- The centre `c₀ = (−6558425 + 5425433 i)·10⁻¹⁰` of the crossing disc. -/
noncomputable def cX : ℂ := ⟨-6558425 / 10 ^ 10, 5425433 / 10 ^ 10⟩

/-- **The crossing root** (`lem:blpl-H2geom`(4)): the cubic factor
`C(σ) = 16777216σ³ + 37289984σ² + 48896σ + 27` of `disc_λ P₆` has exactly one zero in the disc
`|σ − c₀| < 10⁻⁴`, it is simple, and `C` does not vanish on the circle `|σ − c₀| = 10⁻⁴`
(Rouché, `ComplexRootCert.unique_simple_root`). -/
theorem crossing_root :
    ((∃! z, z ∈ ball cX (1 / 10 ^ 4) ∧ Ccub z = 0) ∧
      ∀ z ∈ ball cX (1 / 10 ^ 4), Ccub z = 0 → deriv (fun z : ℂ ↦ Ccub z) z ≠ 0) ∧
      ∀ z ∈ sphere cX (1 / 10 ^ 4), Ccub z ≠ 0 := by
  refine unique_simple_root (p := fun z : ℂ ↦ Ccub z) (by unfold Ccub; fun_prop)
    (c := cX) (R := 1 / 10 ^ 4) (by norm_num) 3 (by norm_num)
    (fun j ↦ [Ccub cX, 3 * 16777216 * cX ^ 2 + 2 * 37289984 * cX + 48896,
      3 * 16777216 * cX + 37289984, 16777216].getD j 0)
    (fun w ↦ by simp [Finset.sum_range_succ, Ccub]; ring) ?_
  rw [show (range (3 + 1)).erase 1 = {0, 2, 3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have h0 : ‖Ccub cX‖ ≤ 1 / 10 ^ 5 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp [Ccub, cX, pow_succ]
    norm_num [abs_of_neg, abs_of_pos])
  have h2 : ‖3 * 16777216 * cX + 37289984‖ ≤ 37300000 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [cX]; norm_num [abs_of_neg, abs_of_pos])
  have h1 : 40000 ≤ ‖3 * 16777216 * cX ^ 2 + 2 * 37289984 * cX + 48896‖ := le_trans (by
    simp [cX, pow_succ]; norm_num [abs_of_neg, abs_of_pos]) (Complex.abs_im_le_norm _)
  have h3 : ‖(16777216 : ℂ)‖ = 16777216 := by simp
  rw [h3]
  norm_num at h0 h1 h2 ⊢
  nlinarith

/-- **`lem:blpl-H2geom`(4)**: the closed disc `|σ − c₀| ≤ 10⁻⁴` meets the zero set of
`Δ(σ) = σ(64σ − 27)(64σ + 1)(128σ + 63)C(σ)` in exactly one point, a simple zero of `C`
(`crossing_root`); there `disc_λ P₆ = 3¹⁸σ⁴(64σ + 1)³C²` (`disc_bezout`) vanishes to order two. -/
theorem crossing_Dpl : ∃! z, z ∈ closedBall cX (1 / 10 ^ 4) ∧ Dpl z = 0 := by
  obtain ⟨⟨⟨z, ⟨hz, hC⟩, huniq⟩, -⟩, hsph⟩ := crossing_root
  have hre : ∀ w ∈ closedBall cX (1 / 10 ^ 4),
      -7558425 / 10 ^ 10 ≤ w.re ∧ w.re ≤ -5558425 / 10 ^ 10 := by
    intro w hw
    have h := (Complex.abs_re_le_norm (w - cX)).trans (by simpa [dist_eq_norm] using hw)
    rw [abs_le] at h
    simp [cX] at h
    constructor <;> linarith [h.1, h.2]
  have hfac : ∀ w ∈ closedBall cX (1 / 10 ^ 4), Dpl w = 0 → Ccub w = 0 := by
    intro w hw h0
    obtain ⟨h1, h2⟩ := hre w hw
    simp only [Dpl, mul_eq_zero] at h0
    rcases h0 with ((((h | h) | h) | h) | h)
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith
    · exact h
  refine ⟨z, ⟨ball_subset_closedBall hz, by simp [Dpl, hC]⟩, fun w ⟨hw, h0⟩ ↦ ?_⟩
  have hCw := hfac w hw h0
  rcases (mem_closedBall.mp hw).lt_or_eq with hlt | heq
  · exact huniq w ⟨mem_ball.mpr hlt, hCw⟩
  · exact absurd hCw (hsph w (mem_sphere.mpr heq))

end K3Atoms.BlowupPlane
