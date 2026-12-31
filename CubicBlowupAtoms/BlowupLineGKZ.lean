/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupLineKTheory

/-!
# The line blow-up of a cubic fourfold: the `I`-function coefficients and the GKZ operators

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_ℓ X`, a case not treated in arXiv:2608.12191: the coefficients `c_β` of the `I`-function of
Lemma `lem:bll-mirror` and the coefficientwise form of the step in the proof of `lem:bll-H0`(1) that
the GKZ operators `P₁`, `P₂` annihilate the `H^•(B)`-valued series (`B = Bl_ℓ ℙ⁵` the toric ambient)
`𝓘 = Q₁^{−x}Q₂^{−H} Σ_d Q₁^{d₁}Q₂^{d₂} c_{d₁e + d₂ℓ'}`.

For `β = d₁e + d₂ℓ'`, `c_β = ∏_{k=1}^{d₁+2d₂}(L − k) · ∏_{k=1}^{d₁}(x − k)^{−4} ·
∏_{k=1}^{d₂}(H − k)^{−2} · φ_E(d₂ − d₁)`, with `φ_E(n) = ∏_{k=1}^{n}(E − k)^{−1}` for `n ≥ 0` and
`∏_{k=n+1}^{0}(E − k)` for `n < 0` (`E·β = d₂ − d₁`); the inverses exist in `H^•(B)` because
`x`, `H`, `E` are nilpotent.

Since `ϑ₁Q₁^{d₁−x}Q₂^{d₂−H} = (d₁ − x)Q₁^{d₁−x}Q₂^{d₂−H}` and `ϑ₂ ↦ d₂ − H`, the operators
`P₁ = ϑ₁⁴ − Q₁(ϑ₁ + 2ϑ₂ + 1)(ϑ₂ − ϑ₁)` and
`P₂ = ϑ₂²(ϑ₂ − ϑ₁) + Q₂(ϑ₁ + 2ϑ₂ + 1)(ϑ₁ + 2ϑ₂ + 2)` annihilate `𝓘` iff, coefficientwise,
`(x − d₁ − 1)⁴ c_{β+e} = (L − (d₁ + 2d₂ + 1))(E − (d₂ − d₁)) c_β`,
`(H − d₂ − 1)²(E − (d₂ − d₁ + 1)) c_{β+ℓ'} = (L − (d₁ + 2d₂ + 1))(L − (d₁ + 2d₂ + 2)) c_β`, and the
boundary terms `x⁴c_{d₂ℓ'}` and `H²(E + d₁)c_{d₁e}` vanish (`d₁ − x + 2(d₂ − H) + 1 =
−(L − (d₁ + 2d₂ + 1))`, `d₂ − H − d₁ + x = (d₂ − d₁) − E`).

## Main definitions

* `invSub D k = (D − k)⁻¹` for `D ∈ {x, H, E}`, `k ≠ 0`; `Lfac`, `xinv`, `Hinv`, `phiE`;
* `cI d₁ d₂ = c_{d₁e + d₂ℓ'}`.

## Main results

* `invSub_xx`, `invSub_HH`, `invSub_EE`; `phiE_pred` (`φ_E(n − 1) = (E − n)φ_E(n)`);
* `gkz_P1` and `gkz_P2` (the two recursions), `gkz_boundary` (the boundary terms vanish),
  `cI_zero`, `cI_ell_const` (`c_{ℓ'}` has constant term `−2`, i.e. the `z^{−1}` term `2s·1` of
  `𝓘` up to the sign `(−1)^{c₁·β}` of the convention `z ↦ −z`).

## Implementation notes

That `𝓘` is the `I`-function of `X̃ ⊂ B` (Givental's mirror theorem), its convergence, and the
Weyl-algebra statements (the Gröbner basis, the quotient `M₉`) are not formalized.

## References

* arXiv:2608.12191v4, Conjecture `conj:selection-rule`
-/

@[expose] public section

namespace K3Atoms.BlowupLine

open Finset BLR

/-- `(D − k)⁻¹ = −Σ_{j ≤ 5} D^j/k^{j+1}` (for `D` nilpotent of order `≤ 6`). -/
def invSub (D : BLR) (k : ℚ) : BLR := ∑ j ∈ range 6, cst (-(1 / k ^ (j + 1))) * D ^ j

/-- **`(x − k)(x − k)⁻¹ = 1`, and likewise for `H`, `E`** (`k ≠ 0`). -/
theorem invSub_xx {k : ℚ} (hk : k ≠ 0) : (xx - cst k) * invSub xx k = 1 := by
  ext <;> simp [invSub, sum_range_succ, pow_succ, xx, cst] <;> field_simp <;> ring

theorem invSub_HH {k : ℚ} (hk : k ≠ 0) : (HH - cst k) * invSub HH k = 1 := by
  ext <;> simp [invSub, sum_range_succ, pow_succ, HH, xx, EE, cst] <;> field_simp <;> ring

theorem invSub_EE {k : ℚ} (hk : k ≠ 0) : (EE - cst k) * invSub EE k = 1 := by
  ext <;> simp [invSub, sum_range_succ, pow_succ, EE, cst] <;> field_simp <;> ring

/-- `∏_{k=1}^{n}(L − k)`. -/
def Lfac (n : ℕ) : BLR := ∏ k ∈ range n, (LL - cst ((k : ℚ) + 1))
/-- `∏_{k=1}^{d}(x − k)^{−4}`. -/
def xinv (d : ℕ) : BLR := ∏ k ∈ range d, invSub xx ((k : ℚ) + 1) ^ 4
/-- `∏_{k=1}^{d}(H − k)^{−2}`. -/
def Hinv (d : ℕ) : BLR := ∏ k ∈ range d, invSub HH ((k : ℚ) + 1) ^ 2
/-- `φ_E(n)`: `∏_{k=1}^{n}(E − k)^{−1}` for `n ≥ 0`, `∏_{j=0}^{−n−1}(E + j)` for `n < 0`. -/
def phiE : ℤ → BLR
  | (n : ℕ) => ∏ k ∈ range n, invSub EE ((k : ℚ) + 1)
  | Int.negSucc m => ∏ k ∈ range (m + 1), (EE + cst (k : ℚ))

/-- `c_{d₁e + d₂ℓ'}`. -/
def cI (d₁ d₂ : ℕ) : BLR := Lfac (d₁ + 2 * d₂) * xinv d₁ * Hinv d₂ * phiE ((d₂ : ℤ) - d₁)

theorem cst_intCast (n : ℤ) : cst (n : ℚ) = (n : BLR) := by ext <;> simp [cst]

/-- **`φ_E(n − 1) = (E − n)φ_E(n)`** for every integer `n`. -/
theorem phiE_pred (n : ℤ) : phiE (n - 1) = (EE - cst (n : ℚ)) * phiE n := by
  rcases n with (_ | m) | m
  · show phiE (Int.negSucc 0) = (EE - cst (((0 : ℕ) : ℤ) : ℚ)) * phiE ((0 : ℕ) : ℤ)
    simp only [phiE, range_zero, prod_empty, mul_one]
    ext <;> simp [cst]
  · have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
    simp only [Int.ofNat_eq_natCast, e, phiE, prod_range_succ]
    rw [← mul_assoc, mul_comm (EE - _), mul_assoc, show (((m + 1 : ℕ) : ℤ) : ℚ) = (m : ℚ) + 1 by
      push_cast; ring, invSub_EE (by positivity), mul_one]
  · have e : Int.negSucc m - 1 = Int.negSucc (m + 1) := by simp [Int.negSucc_eq]; ring
    rw [e]
    simp only [phiE, prod_range_succ (n := m + 1)]
    rw [mul_comm]
    congr 1
    ext <;> simp [cst, Int.negSucc_eq]; ring

theorem Lfac_succ (n : ℕ) : Lfac (n + 1) = Lfac n * (LL - cst ((n : ℚ) + 1)) := by
  simp [Lfac, prod_range_succ]

/-- **The recursion behind `P₁`:**
`(x − d₁ − 1)⁴ c_{β+e} = (L − (d₁ + 2d₂ + 1))(E − (d₂ − d₁)) c_β`. -/
theorem gkz_P1 (d₁ d₂ : ℕ) :
    (xx - cst ((d₁ : ℚ) + 1)) ^ 4 * cI (d₁ + 1) d₂ =
      (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (EE - cst ((d₂ : ℚ) - d₁)) * cI d₁ d₂ := by
  have e1 : d₁ + 1 + 2 * d₂ = (d₁ + 2 * d₂) + 1 := by ring
  have e2 : ((d₂ : ℤ) - ((d₁ + 1 : ℕ) : ℤ)) = ((d₂ : ℤ) - d₁) - 1 := by push_cast; ring
  have hinv := invSub_xx (k := (d₁ : ℚ) + 1) (by positivity)
  simp only [cI, e1, e2, Lfac_succ, phiE_pred, xinv, prod_range_succ]
  have c1 : (((d₁ + 2 * d₂ : ℕ) : ℚ) + 1) = (d₁ : ℚ) + 2 * d₂ + 1 := by push_cast; ring
  have c2 : (((d₂ : ℤ) - d₁ : ℤ) : ℚ) = (d₂ : ℚ) - d₁ := by push_cast; ring
  rw [c1, c2]
  calc (xx - cst ((d₁ : ℚ) + 1)) ^ 4 *
        (Lfac (d₁ + 2 * d₂) * (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) *
          ((∏ k ∈ range d₁, invSub xx ((k : ℚ) + 1) ^ 4) * invSub xx ((d₁ : ℚ) + 1) ^ 4) *
          Hinv d₂ * ((EE - cst ((d₂ : ℚ) - d₁)) * phiE ((d₂ : ℤ) - d₁)))
      = ((xx - cst ((d₁ : ℚ) + 1)) * invSub xx ((d₁ : ℚ) + 1)) ^ 4 *
        ((LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (EE - cst ((d₂ : ℚ) - d₁)) *
          (Lfac (d₁ + 2 * d₂) * (∏ k ∈ range d₁, invSub xx ((k : ℚ) + 1) ^ 4) * Hinv d₂ *
            phiE ((d₂ : ℤ) - d₁))) := by ring
    _ = _ := by rw [hinv, one_pow, one_mul]

/-- **The recursion behind `P₂`:** `(H − d₂ − 1)²(E − (d₂ − d₁ + 1)) c_{β+ℓ'} =
(L − (d₁ + 2d₂ + 1))(L − (d₁ + 2d₂ + 2)) c_β`. -/
theorem gkz_P2 (d₁ d₂ : ℕ) :
    (HH - cst ((d₂ : ℚ) + 1)) ^ 2 * (EE - cst ((d₂ : ℚ) - d₁ + 1)) * cI d₁ (d₂ + 1) =
      (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (LL - cst ((d₁ : ℚ) + 2 * d₂ + 2)) * cI d₁ d₂ := by
  have e1 : d₁ + 2 * (d₂ + 1) = (d₁ + 2 * d₂ + 1) + 1 := by ring
  have hinv := invSub_HH (k := (d₂ : ℚ) + 1) (by positivity)
  have hφ := phiE_pred ((d₂ : ℤ) - d₁ + 1)
  have e3 : (d₂ : ℤ) - d₁ + 1 - 1 = (d₂ : ℤ) - d₁ := by ring
  rw [e3] at hφ
  have e2 : (((d₂ + 1 : ℕ) : ℤ) - d₁) = (d₂ : ℤ) - d₁ + 1 := by push_cast; ring
  simp only [cI, e1, e2, Lfac_succ, Hinv, prod_range_succ, hφ]
  have c1 : (((d₁ + 2 * d₂ : ℕ) : ℚ) + 1) = (d₁ : ℚ) + 2 * d₂ + 1 := by push_cast; ring
  have c1' : (((d₁ + 2 * d₂ + 1 : ℕ) : ℚ) + 1) = (d₁ : ℚ) + 2 * d₂ + 2 := by push_cast; ring
  have c2 : ((((d₂ : ℤ) - d₁ + 1 : ℤ)) : ℚ) = (d₂ : ℚ) - d₁ + 1 := by push_cast; ring
  rw [c1, c1', c2]
  calc (HH - cst ((d₂ : ℚ) + 1)) ^ 2 * (EE - cst ((d₂ : ℚ) - d₁ + 1)) *
        (Lfac (d₁ + 2 * d₂) * (LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) *
          (LL - cst ((d₁ : ℚ) + 2 * d₂ + 2)) * xinv d₁ *
          ((∏ k ∈ range d₂, invSub HH ((k : ℚ) + 1) ^ 2) * invSub HH ((d₂ : ℚ) + 1) ^ 2) *
          phiE ((d₂ : ℤ) - d₁ + 1))
      = ((HH - cst ((d₂ : ℚ) + 1)) * invSub HH ((d₂ : ℚ) + 1)) ^ 2 *
        ((LL - cst ((d₁ : ℚ) + 2 * d₂ + 1)) * (LL - cst ((d₁ : ℚ) + 2 * d₂ + 2)) *
          (Lfac (d₁ + 2 * d₂) * xinv d₁ * (∏ k ∈ range d₂, invSub HH ((k : ℚ) + 1) ^ 2) *
            ((EE - cst ((d₂ : ℚ) - d₁ + 1)) * phiE ((d₂ : ℤ) - d₁ + 1)))) := by ring
    _ = _ := by rw [hinv, one_pow, one_mul]

/-- **The boundary terms vanish:** `x⁴ c_{d₂ℓ'} = 0` (`x⁴ = 0`) and `H²(E + d₁) c_{d₁e} = 0`
(`H²E = 0`, and `φ_E(−d₁)` contains the factor `E` for `d₁ ≥ 1`). -/
theorem gkz_boundary (d₁ d₂ : ℕ) :
    xx ^ 4 * cI 0 d₂ = 0 ∧ HH ^ 2 * (EE + cst (d₁ : ℚ)) * cI d₁ 0 = 0 := by
  have hHE : HH ^ 2 * EE = 0 := by ext <;> norm_num [pow_succ, HH, xx, EE]
  have hx : xx ^ 4 = 0 := by ext <;> simp [pow_succ, xx]
  refine ⟨by rw [hx, zero_mul], ?_⟩
  rcases d₁ with _ | m
  · have h0 : EE + cst ((0 : ℕ) : ℚ) = EE := by ext <;> simp [cst]
    rw [h0]; simp [cI, Lfac, xinv, Hinv, phiE, hHE]
  · have e : ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = Int.negSucc m := by
      simp [Int.negSucc_eq]
    simp only [cI, e, phiE, prod_range_succ']
    have : HH ^ 2 * (EE + cst ((m + 1 : ℕ) : ℚ)) *
        (Lfac (m + 1 + 2 * 0) * xinv (m + 1) * Hinv 0 *
          ((∏ k ∈ range m, (EE + cst ((k + 1 : ℕ) : ℚ))) * (EE + cst ((0 : ℕ) : ℚ)))) =
        HH ^ 2 * EE * ((EE + cst ((m + 1 : ℕ) : ℚ)) * Lfac (m + 1 + 2 * 0) * xinv (m + 1) *
          Hinv 0 * ∏ k ∈ range m, (EE + cst ((k + 1 : ℕ) : ℚ))) := by
      have : EE + cst ((0 : ℕ) : ℚ) = EE := by ext <;> simp [cst]
      rw [this]; ring
    rw [this, hHE, zero_mul]

/-- **`c₀ = 1`, and `c_{ℓ'} = (L − 1)(L − 2)(H − 1)^{−2}(E − 1)^{−1}` has constant term `−2`:**
with the sign `(−1)^{c₁·β}` of the convention `z ↦ −z` this is the `z^{−1}` coefficient `2s·1` of
`𝓘` (`β = ℓ'` is the only class with `c₁·β = 1`), whence `J = e^{−2s/z}𝓘`. -/
theorem cI_zero : cI 0 0 = 1 := by simp [cI, Lfac, xinv, Hinv, phiE]

theorem cI_ell_const : (cI 0 1).a0 = -2 := by
  simp [cI, Lfac, xinv, Hinv, phiE, prod_range_succ, invSub, sum_range_succ, pow_succ, LL, HH,
    xx, EE, cst]
  norm_num

end K3Atoms.BlowupLine
