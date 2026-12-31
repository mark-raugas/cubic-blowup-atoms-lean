/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.G4Holds

/-!
# The stability of `O(−1)` for the glued conditions of `thm:G4`

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the bound
`prop:G4-bounds`(c) (`𝖮 ι^!O ∈ P_{σ_α}(1, 3/2]`), the weak form of Lemma `lem:glued-geometric` (no
semistability of `λF`, only a lower bound on its phases) and Proposition `prop:G4-Om1`:
`O(−1)[4] = S(O(2))` is stable for the conditions `τ_s ∗ ν` of `prop:G4-glue` once `|W(O(2))|` is
large, on every smooth cubic fourfold; so Corollary `cor:fourfold-reduction` of arXiv:2608.12191v4
applies to the geometric conditions of `thm:G4`.

## Main results

* Classes on `X`: `ishr_Om1` (`ι^!O(−1) = 0`), `rho_Om1` (`ρ O(−1)` has the class of
  `Ω²(2)|_X`, so `ρ(O(−1)[4]) = Ω²(2)|_X[2]` has class `15[O[2]] + 6[O(1)[1]] + [O(2)]`),
  `lam_Om1` (`λ(O(−1)[1]) = J₀`), `chi_O_Om1` (`χ(O(k), O(−1)) = 0, 0, 1`), `Phi_J0`
  (`[ΦJ₀] = [𝖮 ι^!O]`, `ΦJ₀ = 𝖮 ι^!O[−2]` as `𝖮³ ≅ [2]`), `Psi4_cube` (`𝖮³ = id` on `λ₁`, `λ₂`),
  `Z_lamF` (`Z_τ(J₀[3]) = 9 + 3i𝖸`, first quadrant).
* `(ℙ³, 𝓑₀)`: `chm1_XiR` (`ch⁻¹(ΞR) = (−12, 9, 21/8)`, `R = 𝖮 ι^!O[−1]`), the case analysis of the
  lower bound in (c): `f_rank_cases`, `nu_B2_pos`, `torsion_branch`, `sheaf_branch`, `hom_P3_Bm1`.
* Phases: `lamF_window` (`λF = J₀[3] ∈ P_τ(s, s + 1]`, `φ⁻_{τ_s}(λF) > 2 − s`).
* `HypWeak`, `glued_geometric_weak`: the weak form of `lem:glued-geometric`.
* `W_test_gen`: the `W`-tests with a threshold, for any coefficients.
* `stable_Om1`: `O(−1)[4]` is stable in the glued heart for `|W(O(2))|` large.
* `threshold_sector`, `threshold_phase`, `threshold_uniform`, `norm_VlamF_lt`: the explicit
  threshold `eq:G4-threshold`, `|W(O(2))| > (3√10 + 6|W(O(1)[1])| + 15|W(O[2])|) /
  sin(π min(m − b, 1/2))`, `m = min(a + 1, c + 2, 2 − s)`, which serves `thm:G4` and
  `prop:G4-Om1` at once.

## Implementation notes

The categorical inputs (that the projections, triangles and Hom-vanishings are those of the
objects, the t-structure arguments, and the bound (c) itself as a statement about
Harder–Narasimhan filtrations) enter through the hypothesis structure `OM1Inputs`; their exact
parts are proved here. The categorical model is `GluedGeometric.TwoBlock`.

## References

* [BLMS] Bayer–Lahoz–Macrì–Stellari, arXiv:1703.10839: Rem. 8.4, Thm. 8.3, Prop. 9.10.
* [CP] Collins–Polishchuk, arXiv:0902.0323: Lemma 2.1, Thm. 3.6.
* A. Kuznetsov, *Calabi–Yau and fractional Calabi–Yau categories*, arXiv:1509.07657:
  Cor. 3.18 and eq. (9) (`𝖮³ ≅ [2]` on `Ku(X)`).
-/

@[expose] public section

namespace K3Atoms.G4OMinusOne

open Complex ComplexConjugate CubicKTheory KrzSelection G4Classes G4Clifford G4Holds

/-! ### Classes on `X` -/

/-- **`ι^!O(−1) = 0`** on classes (`Hom(E, O(−1)[j]) = Hom(O(2), E[4 − j])^∨ = 0` on `Ku(X)`).

Follow-on paper: prop:G4-Om1 -/
theorem ishr_Om1 : ishr (chO4 (-1)) = cls5 0 0 0 0 0 := by
  norm_num [ishr, chO4, rmut_cls5, chi4_cls]

/-- **`[O(−1)] − [ι^*O(−1)] = [Ω²(2)|_X]`**: the projection of `O(−1)` to `⟨O, O(1), O(2)⟩` has
the class of `Ω²(2)|_X[−2]`, so `ρ(O(−1)[4]) = Ω²(2)|_X[2]`, of class
`15[O[2]] + 6[O(1)[1]] + [O(2)]`.

Follow-on paper: prop:G4-Om1 -/
theorem rho_Om1 : (fun m ↦ chO4 (-1) m - istar (chO4 (-1)) m) = OmP 2 := by
  have hi : istar (chO4 (-1)) = cls5 (-9) 3 (3 / 2) (-1 / 2) (-3 / 8) := by
    norm_num [istar, chO4, lmut_cls5, chi4_cls]
  rw [hi]; funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [OmP, chO4, cls5] <;> norm_num

/-- **`λ(O(−1)[1]) = J₀`** on classes: `[ι^*O(−1)] = −[J₀]`. -/
theorem lam_Om1 : (fun m ↦ -istar (chO4 (-1)) m) = Jk 0 := J0_eq.2.1.symm

/-- **`χ(O(k), O(−1)) = 0, 0, 1`** and **`χ(O(k), Ω²(2)|_X) = 0, 0, 1`** for `k = 0, 1, 2`: only
`O(2)` maps to `ρ(O(−1)[4])` (`Hom(O(2), O(−1)[4]) = H⁴(O(−3)) = ℂ`).

Follow-on paper: prop:G4-Om1 (proof, condition (iii)) -/
theorem chi_O_Om1 :
    chi4 (chO4 0) (chO4 (-1)) = 0 ∧ chi4 (chO4 1) (chO4 (-1)) = 0 ∧
      chi4 (chO4 2) (chO4 (-1)) = 1 ∧ chi4 (chO4 0) (OmP 2) = 0 ∧
      chi4 (chO4 1) (OmP 2) = 0 ∧ chi4 (chO4 2) (OmP 2) = 1 := by
  rw [(OmP_eq).2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [chO4, chi4_cls]

/-- **`[ΦJ₀] = [𝖮 ι^!O]`** (`ΦJ₀ = Φ² ι^!O = 𝖮 ι^!O[−2]`, as `𝖮³ ≅ [2]`).

Follow-on paper: prop:G4-Om1 -/
theorem Phi_J0 : Phi (Jk 0) = Psi4 (shO 0) := by
  rw [J0_cls, OAshO_cls]; norm_num [Phi, ishr, chO4, rmut_cls5, twk_cls5, chi4_cls]

/-- **`𝖮³ = id` on `λ₁`, `λ₂`**, the class-level shadow of `𝖮³ ≅ [2]` [Kuznetsov, Cor. 3.18]. -/
theorem Psi4_cube : Psi4 (Psi4 (Psi4 lam1)) = lam1 ∧ Psi4 (Psi4 (Psi4 lam2)) = lam2 := by
  have h2 : Psi4 (cls5 0 (-1) (1 / 2) (1 / 6) (-1 / 8)) = lam1 := by
    rw [lam1_eq]; norm_num [Psi4_eq, twk_cls5, chO4, lmut_cls5, chi4_cls]
  refine ⟨?_, ?_⟩
  · rw [Psi4_lam1, Psi4_lam2, neg_lam_sum, h2]
  · rw [Psi4_lam2, neg_lam_sum, h2, Psi4_lam1]

/-- **`Z_τ(J₀[3]) = −Z_{σ_α}(𝖮 ι^!O) = 9 + 3i𝖸`**, in the open first quadrant. -/
theorem Z_lamF (α : ℝ) :
    Zku α 3 3 = ⟨9, 3 * Yα α⟩ ∧ Zku α 3 3 = -Zku α (-3) (-3) ∧ 0 < (Zku α 3 3).re ∧
      0 < (Zku α 3 3).im := by
  have hY : 0 < Yα α := by unfold Yα; positivity
  have h : Zku α 3 3 = ⟨9, 3 * Yα α⟩ := by apply Complex.ext <;> simp [Zku] <;> norm_num
  refine ⟨h, ?_, by rw [h]; norm_num, by rw [h]; simp; linarith⟩
  rw [h, (Z_values α).2.2.1]; apply Complex.ext <;> simp

/-! ### The bound (c) on `(ℙ³, 𝓑₀)` -/

/-- **`ch⁻¹(ΞR) = ch⁻¹(𝓑₂) − ch⁻¹(N₄) = (−12, 9, 21/8)`**, the image of `3λ₁ + 3λ₂`
(`R = 𝖮 ι^!O[−1]`, `N₄[1] → ΞR → 𝓑₂`).

Follow-on paper: prop:G4-bounds(c) -/
theorem chm1_XiR : chm1 (fun m ↦ Bj 2 m - N4mod m) = (-12, 9, 21 / 8) ∧
    xiA 3 3 = (-12, 9, 21 / 8) ∧ chm1 (Bj 2) = (4, 3, 9 / 8) ∧ chm1 (Bj (-1)) = (4, -3, 9 / 8) ∧
    chm1 (Bj 0) = (4, -1, 1 / 8) := by
  obtain ⟨-, -, -, -, h2, -⟩ := Bj_table
  obtain ⟨-, -, -, -, -, hN4⟩ := modules_eq
  refine ⟨?_, by simp only [xiA]; norm_num, ?_, ?_, ?_⟩
  · rw [h2, hN4]; simp only [chm1, cls]; norm_num
  · rw [(chm1_Bj 2).1]; norm_num
  · rw [(chm1_Bj (-1)).1]; norm_num
  · rw [(chm1_Bj 0).1]; norm_num

/-- **The ranks in `eq:G4-les-R`.** With `h₀ = rk 𝓗⁰f ∈ {0, 4}` (a quotient of `𝓑₂`),
`h₁ = rk 𝓗⁻¹f ∈ 4ℤ_{≥0}` and `rk f = h₀ − h₁ ≥ 0` (`rank_sign_heart` for `E₁`, `f[1] = ΞE₁`):
`rk f > 0` forces `(h₀, h₁) = (4, 0)`, and `rk f = 0` forces `(0, 0)` or `(4, 4)`.

Follow-on paper: prop:G4-bounds(c) -/
theorem f_rank_cases (h₀ h₁ : ℤ) (h0 : h₀ = 0 ∨ h₀ = 4) (h1 : 0 ≤ h₁) (d1 : 4 ∣ h₁)
    (hf : 0 ≤ h₀ - h₁) :
    (0 < h₀ - h₁ → h₀ = 4 ∧ h₁ = 0) ∧
      (h₀ - h₁ = 0 → (h₀ = 0 ∧ h₁ = 0) ∨ (h₀ = 4 ∧ h₁ = 4)) := by
  obtain ⟨a, rfl⟩ := d1
  constructor <;> intro h <;> omega

/-- **`rk f > 0`:** then `f ≅ 𝓑₂`, but `ν_α(𝓑₂) = (9/8 − 2α²)/3 > 0` for `0 < α < 1/4`, so
`𝓑₂ ∉ 𝓕_α`; nor is `ch⁻¹(𝓑₂)` in the plane `ch₂ = −(7/32)ch₀` of `Ξ(Ku X)`.

Follow-on paper: prop:G4-bounds(c) -/
theorem nu_B2_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 4) :
    (((9 / 8 : ℚ) : ℝ) - α ^ 2 / 2 * (4 : ℝ)) / (3 : ℝ) = (9 / 8 - 2 * α ^ 2) / 3 ∧
      0 < (9 / 8 - 2 * α ^ 2) / 3 ∧ (chm1 (Bj 2)).2.2 ≠ -7 / 32 * (chm1 (Bj 2)).1 := by
  refine ⟨by push_cast; ring, by nlinarith, ?_⟩
  rw [(chm1_Bj 2).1]; norm_num

/-- `Δ(4, 3 − n, 9/8) = (n − 3)² − 9`. -/
theorem disc_3n (n : ℚ) : disc (4, 3 - n, 9 / 8) = (n - 3) ^ 2 - 9 := by
  simp only [disc]; ring

/-- **The torsion branch:** `rk f = 0`, `𝓗⁰f` torsion. The kernel `𝓗⁰t` of `𝓑₂ → f` is stable of
rank `4` with `ch⁻¹ = (4, 3 − n, 9/8)`, `n = ch₁⁻¹(f) > 0`; in `𝓣_μ` its slope `−(1 + n)/4` is
`> −1`, so `n < 3`, and then `Δ < 0`, against the Bogomolov inequality [BLMS, Thm. 8.3].

Follow-on paper: prop:G4-bounds(c) -/
theorem torsion_branch (n : ℚ) (hn : 0 < n) (hT : -1 < (-1 - n) / 4) :
    disc (4, 3 - n, 9 / 8) < 0 := by
  rw [disc_3n]; nlinarith

/-- **The sheaf branch:** `rk f = 0`, `𝓗⁰f ≅ 𝓑₂`. Then `M = 𝓗⁻¹f` is stable of rank `4`,
`ch⁻¹(M) = (4, 3 − n, 9/8)`, of slope `−(1 + n)/4 ≤ −1` (`M ∈ 𝓕_μ`); Bogomolov gives `n ≥ 6`,
so `μ(𝓑₀) = −5/4 > μ(M)` (`N₄ → M` kills `𝓑₀`); `Hom(𝓑₋₁, M) ≠ 0` gives `−7/4 ≤ μ(M)`, so `n = 6`
and `ch⁻¹(M) = ch⁻¹(𝓑₋₁)`.

Follow-on paper: prop:G4-bounds(c) -/
theorem sheaf_branch (n : ℚ) (hF : (-1 - n) / 4 ≤ -1) (hΔ : 0 ≤ disc (4, 3 - n, 9 / 8)) :
    6 ≤ n ∧ (-1 - n) / 4 < -5 / 4 ∧
      ((-7 / 4 : ℚ) ≤ (-1 - n) / 4 → n = 6 ∧ chm1 (Bj (-1)) = (4, 3 - n, 9 / 8)) := by
  rw [disc_3n] at hΔ
  have h3 : 3 ≤ n := by linarith
  have h6 : 6 ≤ n := by nlinarith
  refine ⟨h6, by linarith, fun h ↦ ?_⟩
  have hn : n = 6 := by linarith
  refine ⟨hn, ?_⟩
  rw [(chm1_Bj (-1)).1, hn]; norm_num

/-- **`Hom(P₃, 𝓑₋₁) = H⁰(Ω(h) ⊗ Forg 𝓑₀) = H⁰(Ω(1) ⊕ Ω ⊕ Ω(−1)²) = 0`** (F3), the same group as
`Hom(𝓑₂, A)` in `lem:G4-slopes`; so `M ≅ 𝓑₋₁` is impossible.

Follow-on paper: prop:G4-bounds(c) -/
theorem hom_P3_Bm1 : ((twists 0).map (fun d ↦ h0Omega (1 + d))).sum = 0 := hom_tables.1

/-! ### The phase window of `λ(O(−1)[4]) = J₀[3]` -/

/-- **`λF ∈ P_τ(s, s + 1]`:** if the `σ_α`-phases of `𝖮 ι^!O` lie in `[φ_lo, φ_hi] ⊂ (1, 3/2]`, the
`τ`-phases of `J₀[3]` (those of `ΦJ₀[3] = 𝖮 ι^!O[1]`) lie in `(2, 5/2] ⊂ (s, s + 1]` for
`s ∈ [3/2, 2)`, and in `τ_s`-normalisation they exceed `2 − s > 0`.

Follow-on paper: prop:G4-Om1 -/
theorem lamF_window {s φlo φhi : ℝ} (hs1 : 3 / 2 ≤ s) (hs2 : s < 2) (h1 : 1 < φlo)
    (h2 : φhi ≤ 3 / 2) :
    s < φlo + 1 ∧ φhi + 1 ≤ s + 1 ∧ 2 - s < φlo + 1 - s ∧ 0 < 2 - s ∧ φhi + 1 - s ≤ 1 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### The weak form of `lem:glued-geometric` -/

section Weak

open GluedGeometric GluedGeometric.TwoBlock

/-- **Hypotheses of the weak form of `lem:glued-geometric`:** as `GluedGeometric.TwoBlock.Hyp`,
with the semistability of `λF` and `φ_N < φ_T` replaced by: every nonzero quotient of `λF` in
`𝒜_𝒯` has phase larger than `φ_σ(F)` (true when `φ_σ(F) < φ⁻(λF)`). -/
structure HypWeak (M : GluedGeometric.TwoBlock) (F : M.Obj) : Prop where
  memA : M.InA F
  lam_ne : M.lam F ≠ M.zero
  /-- every nonzero quotient of `λF` in `𝒜_𝒯` has phase `> φ_σ(F)`. -/
  lam_quot : ∀ G Q, M.Ses G (M.lam F) Q → M.InT G → M.InT Q → Q ≠ M.zero →
    (M.Z F).arg < (M.V Q).arg
  /-- (ii) `Hom(𝒜_𝒯, F) = 0`. -/
  homT : ∀ X, M.InT X → M.HomZero X F
  /-- (ii) `Hom(F, ℬ) = 0`. -/
  homB : ∀ X, M.InB X → M.HomZero F X
  /-- (iii) every nonzero proper quotient of `ρF` in `ℬ` has `W`-phase larger than `φ_σ(F)`. -/
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    (M.Z F).arg < (M.W Q).arg

/-- **The weak form of `lem:glued-geometric`**: under `HypWeak`, `F` is `σ`-stable.

Follow-on paper: rem:glued-geometric-weak -/
theorem glued_geometric_weak {M : GluedGeometric.TwoBlock} {F : M.Obj} (H : HypWeak M F) :
    M.Stable F := by
  have hF0 : F ≠ M.zero := fun h ↦ H.lam_ne (by rw [h]; exact M.lam_zero)
  have hz := Z_uhp H.memA hF0
  have hquot : ∀ G Q, M.Ses G F Q → G ≠ M.zero → Q ≠ M.zero → (M.Z F).arg < (M.Z Q).arg := by
    intro G Q hs hG hQ
    obtain ⟨hGA, -, hQA⟩ := M.ses_mem hs
    have hrG : M.rho G ≠ M.zero := fun h ↦
      M.sub_hom hs hG (H.homT G (M.mem_T_of_rho hGA h))
    have hlQ : M.lam Q ≠ M.zero := fun h ↦
      M.quot_hom hs hQ (H.homB Q (M.mem_B_of_lam hQA h))
    have hsl := M.lam_ses hs
    have hsr := M.rho_ses hs
    have hV : 0 < (conj (M.Z F) * M.V (M.lam Q)).im := by
      have hvq := M.V_uhp (M.lam_mem hQA) hlQ
      exact (arg_lt_arg_iff hz hvq).mp
        (H.lam_quot _ _ hsl (M.lam_mem hGA) (M.lam_mem hQA) hlQ)
    have hW : 0 ≤ (conj (M.Z F) * M.W (M.rho Q)).im := by
      by_cases hrQ : M.rho Q = M.zero
      · rw [hrQ, M.W_zero, mul_zero, zero_im]
      · have hwq := M.W_uhp (M.rho_mem hQA) hrQ
        exact ((arg_lt_arg_iff hz hwq).mp
          (H.rho_quot _ _ hsr (M.rho_mem hGA) (M.rho_mem hQA) hrG hrQ)).le
    rw [arg_lt_arg_iff hz (Z_uhp hQA hQ),
      show M.Z Q = M.V (M.lam Q) + M.W (M.rho Q) from rfl, mul_add, add_im]
    linarith
  refine ⟨H.memA, hF0, hquot, fun G Q hs hG hQ ↦ ?_⟩
  obtain ⟨hGA, -, hQA⟩ := M.ses_mem hs
  have hq := (arg_lt_arg_iff hz (Z_uhp hQA hQ)).mp (hquot G Q hs hG hQ)
  rw [arg_lt_arg_iff (Z_uhp hGA hG) hz, im_conj_swap]
  have hadd := Z_add hs
  have : (conj (M.Z F) * M.Z G).im = -(conj (M.Z F) * M.Z Q).im := by
    have := congrArg (fun z ↦ (conj (M.Z F) * z).im) hadd
    simp only [mul_add, add_im] at this
    have hself : (conj (M.Z F) * M.Z F).im = 0 := by rw [Complex.conj_mul']; norm_cast
    linarith
  linarith

end Weak

/-! ### The `W`-tests -/

/-- **The `W`-tests of `prop:G4-Om1`, with a threshold.** Let `u = W(O(2))/|W(O(2))|`,
`w₁ = W(O(1)[1])`, `w₀ = W(O[2])`, `e` a direction in the open upper half-plane, with
`arg u < arg w₁, arg w₀, arg e`, and `V` arbitrary. There is `R₀` such that for `R > R₀`,
`Z = V + Ru + pw₁ + qw₀` lies in the open upper half-plane, `arg Z < arg e`, and every
`jw₁ + kw₀`, `(j, k) ≠ 0`, has argument larger than `arg Z`.

Follow-on paper: prop:G4-Om1 -/
theorem W_test_gen (p q : ℕ) (u w₁ w₀ V e : ℂ) (hu : 0 < u.im) (h1 : GluedGeometric.UHP w₁)
    (h0 : GluedGeometric.UHP w₀) (he : 0 < e.im) (hu1 : u.arg < w₁.arg) (hu0 : u.arg < w₀.arg)
    (hue : u.arg < e.arg) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      0 < (V + ((R : ℂ) * u + p * w₁ + q * w₀)).im ∧
      (V + ((R : ℂ) * u + p * w₁ + q * w₀)).arg < e.arg ∧
      ∀ j k : ℕ, (j ≠ 0 ∨ k ≠ 0) →
        0 < (conj (V + ((R : ℂ) * u + p * w₁ + q * w₀)) * ((j : ℂ) * w₁ + (k : ℂ) * w₀)).im := by
  have huU : GluedGeometric.UHP u := Or.inl hu
  have heU : GluedGeometric.UHP e := Or.inl he
  have s1 := (GluedGeometric.arg_lt_arg_iff huU h1).mp hu1
  have s0 := (GluedGeometric.arg_lt_arg_iff huU h0).mp hu0
  have se := (GluedGeometric.arg_lt_arg_iff huU heU).mp hue
  set c := V + ((p : ℂ) * w₁ + (q : ℂ) * w₀)
  have e1 : ∀ R : ℝ, V + ((R : ℂ) * u + p * w₁ + q * w₀) = (R : ℂ) * u + c := by
    intro R; simp only [c]; ring
  set t1 := (conj c * w₁).im
  set t0 := (conj c * w₀).im
  set te := (conj c * e).im
  refine ⟨max (max (-t1 / (conj u * w₁).im) (-t0 / (conj u * w₀).im))
    (max (-te / (conj u * e).im) (-c.im / u.im)), fun R hR ↦ ?_⟩
  have hR1 : -t1 / (conj u * w₁).im < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR0 : -t0 / (conj u * w₀).im < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRe : -te / (conj u * e).im < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hRi : -c.im / u.im < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  rw [div_lt_iff₀ s1] at hR1
  rw [div_lt_iff₀ s0] at hR0
  rw [div_lt_iff₀ se] at hRe
  rw [div_lt_iff₀ hu] at hRi
  rw [e1 R]
  have hZim : 0 < ((R : ℂ) * u + c).im := by
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; linarith
  refine ⟨hZim, ?_, fun j k hjk ↦ ?_⟩
  · rw [GluedGeometric.arg_lt_arg_iff (Or.inl hZim) heU, im_conj_lin]
    linarith
  · rw [mul_add, add_im]
    have ej : (conj ((R : ℂ) * u + c) * ((j : ℂ) * w₁)).im =
        (j : ℝ) * (R * (conj u * w₁).im + t1) := by
      rw [mul_left_comm, show ((j : ℂ)) = ((j : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
        im_conj_lin]
    have ek : (conj ((R : ℂ) * u + c) * ((k : ℂ) * w₀)).im =
        (k : ℝ) * (R * (conj u * w₀).im + t0) := by
      rw [mul_left_comm, show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
        im_conj_lin]
    rw [ej, ek]
    have a1 : 0 < R * (conj u * w₁).im + t1 := by linarith
    have a0 : 0 < R * (conj u * w₀).im + t0 := by linarith
    rcases hjk with hj | hk
    · have : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith

/-! ### `prop:G4-Om1`: `O(−1)[4]` is stable in the glued heart -/

/-- **The inputs of `prop:G4-Om1`** for `F = O(−1)[4]` on the glued heart of `prop:G4-glue`
(`σ_𝒯 = τ_s`, heart `P_τ(s, s + 1]`, `V = e^{−iπs}Z_τ`; `σ_𝒩 = ν`, heart
`ℬ = ⟨O[2], O(1)[1], O(2)⟩`). The existence of the glued condition (CP Thm. 3.6) is not
modelled: `M` is assumed to be a glued heart. -/
structure OM1Inputs (M : GluedGeometric.TwoBlock) (F : M.Obj) (α s : ℝ) (u w₁ w₀ : ℂ)
    (R : ℝ) : Prop where
  /-- `F` lies in the glued heart: `λF = J₀[3] ∈ P_τ(s, s + 1]` (`lamF_window`, from
  `prop:G4-bounds`(c) and `𝖮³ ≅ [2]`) and `ρF = Ω²(2)|_X[2] ∈ ℬ` (Koszul). -/
  memA : M.InA F
  lam_ne : M.lam F ≠ M.zero
  /-- `V(λF) = e^{−iπs} Z_τ(J₀[3])`, `Z_τ(J₀[3]) = Z_{σ_α}(𝖮 ι^!O[1])` of class `3λ₁ + 3λ₂`
  (`Phi_J0`, `Z_lamF`). -/
  V_cls : M.V (M.lam F) = exp (↑(-(Real.pi * s)) * I) * Zku α 3 3
  /-- `W(ρF) = W(O(2)) + 6W(O(1)[1]) + 15W(O[2])` (`rho_Om1`), with `W(O(2)) = Ru`. -/
  W_cls : M.W (M.rho F) = (R : ℂ) * u + 6 * w₁ + 15 * w₀
  /-- The nonzero quotients of `λF` in `P_τ(s, s + 1]` have phases in `(2 − s, 1]`
  (`τ_s`-normalisation): their Harder–Narasimhan phases are `≥ φ⁻_{τ_s}(λF) > 2 − s`
  (`lamF_window`). -/
  lam_quot : ∀ G Q, M.Ses G (M.lam F) Q → M.InT G → M.InT Q → Q ≠ M.zero →
    Real.pi * (2 - s) < (M.V Q).arg
  /-- (ii) `Hom(𝒜_𝒯, F) = 0`, as `ι^!O(−1) = 0` (`ishr_Om1`). -/
  homT : ∀ X, M.InT X → M.HomZero X F
  /-- (ii) `Hom(F, ℬ) = 0`: `Hom(O(−1)[4], O(k)[2 − k]) = H^{−2−k}(O(k + 1)) = 0`. -/
  homB : ∀ X, M.InB X → M.HomZero F X
  /-- (iii) the nonzero proper quotients of `ρF` in `ℬ` are extensions of copies of `O(1)[1]`
  and `O[2]` (only `O(2)` maps to `ρF`: `chi_O_Om1`). -/
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    ∃ j k : ℕ, (j ≠ 0 ∨ k ≠ 0) ∧ M.W Q = (j : ℂ) * w₁ + (k : ℂ) * w₀

/-- **`prop:G4-Om1`: `O(−1)[4] = S(O(2))` is stable in the glued heart** once `|W(O(2))|` is
large: there is `R₀` such that for `R > R₀` the weak hypotheses of `lem:glued-geometric` hold.
No plane condition is used.

Follow-on paper: prop:G4-Om1 -/
theorem stable_Om1 {α s : ℝ} {u w₁ w₀ : ℂ} (P : G4Phases s u w₁ w₀) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → ∀ (M : GluedGeometric.TwoBlock) (F : M.Obj),
      OM1Inputs M F α s u w₁ w₀ R → M.Stable F := by
  set e : ℂ := ((6 : ℝ) : ℂ) * exp (↑(Real.pi * (2 - s)) * I)
  obtain ⟨-, hT0, hT1, hargE⟩ := phiT_range P.s_lo P.s_hi
  have hπ := Real.pi_pos
  have heim : 0 < e.im := by
    simp only [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_im, add_im, ofReal_re, ofReal_im,
      mul_re, add_re, I_re, I_im]
    norm_num
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hargE' : e.arg = Real.pi * (2 - s) := hargE
  set V : ℂ := exp (↑(-(Real.pi * s)) * I) * Zku α 3 3
  obtain ⟨R₀, hR⟩ := W_test_gen 6 15 u w₁ w₀ V e P.u_im P.w₁_uhp P.w₀_uhp heim P.b_lt_a
    P.b_lt_c (by rw [hargE']; exact P.b_lt_T)
  refine ⟨R₀, fun R hR₀ M F O ↦ ?_⟩
  obtain ⟨hZim, hZarg, hquot⟩ := hR R hR₀
  have hZ : M.Z F = V + ((R : ℂ) * u + (6 : ℕ) * w₁ + (15 : ℕ) * w₀) := by
    simp only [GluedGeometric.TwoBlock.Z, O.V_cls, O.W_cls, V]; push_cast; ring
  have hZU : GluedGeometric.UHP (M.Z F) := by rw [hZ]; exact Or.inl hZim
  have H : HypWeak M F :=
    { memA := O.memA, lam_ne := O.lam_ne, homT := O.homT, homB := O.homB
      lam_quot := fun G Q hs hG hQ hQ0 ↦ by
        have := O.lam_quot G Q hs hG hQ hQ0
        rw [hZ]; linarith [hargE']
      rho_quot := fun G Q hs hG hQ hG0 hQ0 ↦ by
        obtain ⟨j, k, hjk, hWQ⟩ := O.rho_quot G Q hs hG hQ hG0 hQ0
        have hQU := M.W_uhp hQ hQ0
        rw [GluedGeometric.arg_lt_arg_iff hZU hQU, hZ, hWQ]
        exact hquot j k hjk }
  exact glued_geometric_weak H

/-- **The rotation of `cor:fourfold-reduction` (arXiv:2608.12191v4)**:
`ψ = φ_σ(O(−1)[4]) = arg Z(O(−1)[4])/π` lies in `(0, 2 − s)` once `|W(O(2))|` is large (that it also
lies below the phases `a + 1`, `c + 2` of `O(1)[1]`, `O[2]` is `G4Natural.natPhases_of_G4`). -/
theorem psi_window {α s : ℝ} {u w₁ w₀ : ℂ} (P : G4Phases s u w₁ w₀) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      let Z := exp (↑(-(Real.pi * s)) * I) * Zku α 3 3 + ((R : ℂ) * u + 6 * w₁ + 15 * w₀)
      0 < Z.arg ∧ Z.arg < Real.pi * (2 - s) := by
  set e : ℂ := ((6 : ℝ) : ℂ) * exp (↑(Real.pi * (2 - s)) * I)
  obtain ⟨-, -, -, hargE⟩ := phiT_range P.s_lo P.s_hi
  have hπ := Real.pi_pos
  have heim : 0 < e.im := by
    simp only [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_im, add_im, ofReal_re, ofReal_im,
      mul_re, add_re, I_re, I_im]
    norm_num
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [P.s_hi]) (by nlinarith [P.s_lo])
  obtain ⟨R₀, hR⟩ := W_test_gen 6 15 u w₁ w₀ (exp (↑(-(Real.pi * s)) * I) * Zku α 3 3) e P.u_im
    P.w₁_uhp P.w₀_uhp heim P.b_lt_a P.b_lt_c (by rw [hargE]; exact P.b_lt_T)
  refine ⟨R₀, fun R hR₀ ↦ ?_⟩
  obtain ⟨hZim, hZarg, -⟩ := hR R hR₀
  have e6 : ((6 : ℕ) : ℂ) = 6 := by norm_num
  have e15 : ((15 : ℕ) : ℂ) = 15 := by norm_num
  rw [e6, e15] at hZim hZarg
  refine ⟨(GluedGeometric.UHP.arg_pos (Or.inl hZim)), ?_⟩
  rw [← hargE]; exact hZarg

/-! ### The explicit threshold `eq:G4-threshold` -/

/-- `Im(e^{iθ} w) ≥ −‖w‖`. -/
theorem im_rot_ge (θ : ℝ) (w : ℂ) : -‖w‖ ≤ (exp (↑θ * I) * w).im := by
  have h := Complex.abs_im_le_norm (exp (↑θ * I) * w)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h
  linarith [(abs_le.mp h).1]

theorem im_rot_le (θ : ℝ) (w : ℂ) : (exp (↑θ * I) * w).im ≤ ‖w‖ := by
  have h := Complex.abs_im_le_norm (exp (↑θ * I) * w)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h
  linarith [(abs_le.mp h).2]

theorem im_rot_real (θ r : ℝ) : (exp (↑θ * I) * (r : ℂ)).im = r * Real.sin θ := by
  rw [exp_mul_I]
  simp [mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

/-- **The sector of the threshold.** If `|U| < r sin δ`, then `z = r e^{iπb} + U`
satisfies `Im(e^{−i(πb−δ)} z) > 0` and `Im(e^{−i(πb+δ)} z) < 0`: `z` lies in the open sector of
half-opening `δ` about the ray of `e^{iπb}`.

Follow-on paper: thm:G4 (proof, the elementary fact) -/
theorem threshold_sector (r b δ : ℝ) (U : ℂ) (hU : ‖U‖ < r * Real.sin δ) :
    0 < (exp (↑(-(Real.pi * b - δ)) * I) * ((r : ℂ) * exp (↑(Real.pi * b) * I) + U)).im ∧
    (exp (↑(-(Real.pi * b + δ)) * I) * ((r : ℂ) * exp (↑(Real.pi * b) * I) + U)).im < 0 := by
  have e1 : ∀ φ : ℝ, exp (↑(-φ) * I) * ((r : ℂ) * exp (↑(Real.pi * b) * I) + U) =
      exp (↑(Real.pi * b - φ) * I) * (r : ℂ) + exp (↑(-φ) * I) * U := by
    intro φ
    rw [mul_add, ← mul_assoc, mul_comm (exp _) (r : ℂ), mul_assoc, ← Complex.exp_add,
      mul_comm (exp _) (r : ℂ)]
    congr 2; push_cast; ring_nf
  rw [e1, e1, add_im, add_im, im_rot_real, im_rot_real]
  have a1 := im_rot_ge (-(Real.pi * b - δ)) U
  have a2 := im_rot_le (-(Real.pi * b + δ)) U
  have s1 : Real.pi * b - (Real.pi * b - δ) = δ := by ring
  have s2 : Real.pi * b - (Real.pi * b + δ) = -δ := by ring
  rw [s1, s2, Real.sin_neg]
  constructor <;> linarith

/-- `Im(e^{−iφ} z) = ‖z‖ sin(arg z − φ)`. -/
theorem im_rot_arg (φ : ℝ) (z : ℂ) :
    (exp (↑(-φ) * I) * z).im = ‖z‖ * Real.sin (z.arg - φ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← ofReal_add, im_ofReal_mul,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re]
  ring_nf

/-- **The phase bound of the threshold.** If `0 ≤ b`, `0 < δ`, `πb + δ ≤ πm`, `|U| < r sin δ`,
and `z = r e^{iπb} + U` has `arg z > 0` (it lies in the upper half-plane or on `ℝ_{<0}`),
then `arg z < πm`.

Follow-on paper: thm:G4 (proof, the elementary fact) -/
theorem threshold_phase (r b m δ : ℝ) (U : ℂ) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hbm : Real.pi * b + δ ≤ Real.pi * m) (hU : ‖U‖ < r * Real.sin δ)
    (hz : 0 < ((r : ℂ) * exp (↑(Real.pi * b) * I) + U).arg) :
    ((r : ℂ) * exp (↑(Real.pi * b) * I) + U).arg < Real.pi * m := by
  set z := (r : ℂ) * exp (↑(Real.pi * b) * I) + U
  have h2 := (threshold_sector r b δ U hU).2
  rw [im_rot_arg] at h2
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.arg_zero] at hz; exact lt_irrefl _ hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_contra hc'
  have hc := not_lt.mp hc'
  have hx0 : 0 ≤ z.arg - (Real.pi * b + δ) := by linarith
  have hx1 : z.arg - (Real.pi * b + δ) ≤ Real.pi := by
    have := Complex.arg_le_pi z; have := Real.pi_pos; nlinarith
  have := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx1
  nlinarith

/-- **The uniform threshold of `thm:G4` and `prop:G4-Om1`.** With `0 ≤ b < m`,
`δ = π min(m − b, 1/2)`, `‖U‖ ≤ N` and `r > N / sin δ`: if `arg z > 0` then `arg z < πm`.

Follow-on paper: thm:G4 (proof, the elementary fact) -/
theorem threshold_uniform (r b m N : ℝ) (U : ℂ) (hb : 0 ≤ b) (hbm : b < m)
    (hUN : ‖U‖ ≤ N) (hr : N / Real.sin (Real.pi * min (m - b) (1 / 2)) < r)
    (hz : 0 < ((r : ℂ) * exp (↑(Real.pi * b) * I) + U).arg) :
    ((r : ℂ) * exp (↑(Real.pi * b) * I) + U).arg < Real.pi * m := by
  have hπ := Real.pi_pos
  set δ := Real.pi * min (m - b) (1 / 2)
  have hmin0 : 0 < min (m - b) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hδ0 : 0 < δ := mul_pos hπ hmin0
  have hδ1 : δ ≤ Real.pi / 2 := by
    have := min_le_right (m - b) (1 / 2); simp only [δ]; nlinarith
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hbm' : Real.pi * b + δ ≤ Real.pi * m := by
    have := min_le_left (m - b) (1 / 2); simp only [δ]; nlinarith
  refine threshold_phase r b m δ U hb hδ0 hbm' ?_ hz
  rw [div_lt_iff₀ hs] at hr; linarith

/-- **`|V(λF)| < 3√10`**: `|9 + 3i𝖸| = 3√(9 + 𝖸²) < 3√10` for `𝖸 = 2α² + 7/8`, `0 < α < 1/4`
(`Z_τ(J₀[3]) = 9 + 3i𝖸`, `Z_lamF`).

Follow-on paper: prop:G4-Om1 -/
theorem norm_VlamF_lt (α : ℝ) (h0 : 0 < α) (h1 : α < 1 / 4) :
    ‖(9 : ℂ) + 3 * ((2 * α ^ 2 + 7 / 8 : ℝ) : ℂ) * I‖ < 3 * Real.sqrt 10 := by
  set Y := 2 * α ^ 2 + 7 / 8
  have hY0 : 0 < Y := by positivity
  have hY1 : Y < 1 := by simp only [Y]; nlinarith
  have e : (9 : ℂ) + 3 * (Y : ℂ) * I = ⟨9, 3 * Y⟩ := by apply Complex.ext <;> simp
  rw [e, Complex.norm_def, Complex.normSq_mk]
  rw [show 3 * Real.sqrt 10 = Real.sqrt (9 * 10) by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

end K3Atoms.G4OMinusOne
