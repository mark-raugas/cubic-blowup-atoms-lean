/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Certified simple complex roots from a dominated Taylor expansion

A small helper for the blow-ups of the follow-on paper "Atoms of cubic threefolds and fourfolds
under blow-up": Rouché's theorem (Tau Ceti,
`TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff`) turns an exact Taylor expansion
`p(c + w) = Σⱼ bⱼ wʲ` at a rational centre `c`, with the linear term dominating on a circle,
`Σ_{j ≠ 1} ‖bⱼ‖ Rʲ < ‖b₁‖ R`, into a certificate that `p` has exactly one zero in the open disc
`|z − c| < R`, that it is simple, and that `p` has no zero on the circle `|z − c| = R`.

This is the complex counterpart of the real-root certificates of `CubicBlowupAtoms.PolyRootCert`. In
the applications the norms are bounded through `‖b‖ ≤ |Re b| + |Im b|` and `|Im b| ≤ ‖b‖`
(`Complex.norm_le_abs_re_add_abs_im`, `Complex.abs_im_le_norm`), so that the final check is rational
arithmetic (`norm_num`).

## Main results

* `ComplexRootCert.unique_simple_root`: the certificate.
-/

@[expose] public section

namespace K3Atoms.ComplexRootCert

open Complex Metric Finset

/-- **Certified simple root.** If `p` is entire, `p(c + w) = Σ_{j ≤ n} bⱼ wʲ` for all `w` (`n ≥ 1`),
and `Σ_{j ≤ n, j ≠ 1} ‖bⱼ‖ Rʲ < ‖b₁‖ R` with `R > 0`, then `p` has exactly one zero in the open disc
`ball c R`, this zero is simple, and `p` does not vanish on `sphere c R`. -/
theorem unique_simple_root {p : ℂ → ℂ} (hp : Differentiable ℂ p) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (n : ℕ) (hn : 1 ≤ n) (b : ℕ → ℂ) (hT : ∀ w, p (c + w) = ∑ j ∈ range (n + 1), b j * w ^ j)
    (hdom : ∑ j ∈ (range (n + 1)).erase 1, ‖b j‖ * R ^ j < ‖b 1‖ * R) :
    ((∃! z, z ∈ ball c R ∧ p z = 0) ∧ ∀ z ∈ ball c R, p z = 0 → deriv p z ≠ 0) ∧
      ∀ z ∈ sphere c R, p z ≠ 0 := by
  have h1mem : 1 ∈ range (n + 1) := by simp; omega
  let f : ℂ → ℂ := fun z ↦ b 1 * (z - c)
  let g : ℂ → ℂ := fun z ↦ p z - f z
  have hf : Differentiable ℂ f := by fun_prop
  have hg : Differentiable ℂ g := hp.sub hf
  have hb1 : b 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hdom
    exact absurd hdom (not_lt.mpr (Finset.sum_nonneg fun j _ ↦ by positivity))
  -- the bound on the circle
  have hsph : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hw : ‖z - c‖ = R := by simpa [dist_eq_norm] using hz
    have hgz : g z = ∑ j ∈ (range (n + 1)).erase 1, b j * (z - c) ^ j := by
      have := hT (z - c)
      rw [add_sub_cancel] at this
      simp only [g, f, this]
      rw [← Finset.add_sum_erase _ _ h1mem, pow_one]
      ring
    have hfz : ‖f z‖ = ‖b 1‖ * R := by simp [f, hw]
    rw [hgz, hfz]
    calc ‖∑ j ∈ (range (n + 1)).erase 1, b j * (z - c) ^ j‖
        ≤ ∑ j ∈ (range (n + 1)).erase 1, ‖b j * (z - c) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ (range (n + 1)).erase 1, ‖b j‖ * R ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow, hw]
      _ < ‖b 1‖ * R := hdom
  have hpt : ∀ z, f z + g z = p z := fun z ↦ by simp [g]
  have key := (TauCeti.rouche_add_existsUnique_eq_zero_and_deriv_ne_zero_iff
    (f := f) (g := g) (c := c) (R := R) (fun z _ ↦ hf.analyticAt z)
    (fun z _ ↦ hg.analyticAt z) hsph).mp
  simp only [hpt] at key
  refine ⟨key ⟨⟨c, ⟨mem_ball_self hR, by simp [f]⟩, fun z hz ↦ ?_⟩, fun z _ hz ↦ ?_⟩, ?_⟩
  · have := hz.2
    simp only [f, mul_eq_zero, hb1, false_or, sub_eq_zero] at this
    exact this
  · have hd : deriv f z = b 1 := by
      simp only [f]
      rw [deriv_const_mul _ (by fun_prop)]
      simp
    rw [hd]; exact hb1
  · intro z hz h0
    have := hsph z hz
    have hgz : g z = -f z := by simp [g, h0]
    rw [hgz, norm_neg] at this
    exact lt_irrefl _ this

end K3Atoms.ComplexRootCert
