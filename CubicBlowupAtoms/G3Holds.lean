/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K3Atoms.CubicKTheory
public import K3Atoms.GluedGeometric

/-!
# Hypothesis (G₃) for every smooth cubic threefold: the exact parts

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Theorem
`thm:G3-holds` (it discharges Hypothesis (G₃) of arXiv:2608.12191v4, §`subsec:entry`), on the line
`β = −1/2`, `1/6 < α < 1/2`. Here `x = α²`, so `1/36 < x < 1/4`.

## Main results

* Classes (`lem:g3-objects`): `v = [I_ℓ] = (1, 0, −1/3, 0)` and
  `w = (−1, 1, −1/6, −1/6)` lie in `K(Ku(Y))`.
  * `iotaO_eq_three_w`: `[ι^!O] = 3w`.
  * `Ky1_eq`: `[K_y[1]] = −2v + w`.
  * `lamOm1_eq`: `[ι^*O(−1)] = −3v`.
  * `rhoOm1_eq`: `[ρO(−1)] = [E_Ω]`.
  * `euler_vw`: the Euler form is `[[−1, 0], [−1, −1]]`.
  * `serre_w`, `serre_v`: the Serre functor acts by `𝖲w = v`, `𝖲v = v − w`.
* Central charges at `β = −1/2` (`eq:g3-Z`): `Z(av + bw)/H³ = (a + b)/2 + i(b − a)c`,
  where `c = 5/24 + x/2` (`Z_lc`). Then `𝗁 = 3c ∈ (2/3, 1)` (`kappa_bounds`).
* Tilt slopes (`lem:g3-tilt`):
  * `nu_O`: `ν(O) = 1/4 − x`;
  * `nu_O1`: `ν(O(1)) = 3/4 − x/3`;
  * `nu_T2`: `ν(T(−2)[1]) = 1/2 + 2x`.
* The HN factors of `T(−2)[1]`:
  * `subsheaf_bound`: a subsheaf `J ⊂ T(−2)` has `−ch₁^β(J) ≥ 1/2`, with equality iff
    `(rk, c₁) = (1, −1)`.
  * `factor_rank_pos_excluded`: a factor of rank `r ≥ 1` with `Δ ≥ 0` has `ν < ν(T(−2)[1])`.
  * `factor_bound`: in the case `r = −1`, BG gives `ν(B) ≥ 3x − 1/12 > 0`.
  * `hn_two_factors`, `first_factor_cases`, `hn_factors_pos`: the case analysis of the proof —
    one factor, or two with `ch₁^β = 1/2` each; the first has rank `r ≥ 1` or `r = −1`; and then
    every factor has `ν > 0`.
* `destab_class`: a destabilising subobject of `ι^!O` has class `w − v` (an exact enumeration
  over `ℤ`), and `phase_compare` gives `Im(conj Z(3w) · Z(S)) = −3ca`.
* The duality `𝖣 = RHom(−, O(−1))[1]` on classes (`prop:g3-semistable`, `Λ[1]`):
  * `phiStar_v`, `phiStar_w`, `phiStar_lc`: `𝖣` swaps `v` and `w`;
  * `phiStar_objects`: `[𝖣E_Ω] = [T(−2)[1]]`, `[𝖣(O(−1)[1])] = [O]`, `[𝖣Λ] = [ι^!O]`;
  * `chi_phiStar`: `χ(𝖣a, 𝖣b) = χ(b, a)`; `serre_phi`: `𝖲𝖣 = 𝖣𝖲⁻¹` on classes;
  * `Z_phiStar`: `conj Z ∘ 𝖣 = Z`, so `σ^𝖣` and `σ` have the same central charge.
* `phases_order` (`eq:g3-phases`): `0 < φ(ι^!O) < 1/2 < φ(K_y[1]) < φ(Λ[1]) < 1`, and
  `φ(Λ[1]) = 1 − φ(ι^!O)`.
* `natural_windows`, `G3Inputs.phase_bounds`: the phase windows of the follow-on paper
  `cor:threefold-natural`.
* The explicit `W` (`thm:G3-holds`), with `W(O(1)) = 12 + i` and `W(O[1]) = i`:
  * `W_test_Oy`: `arg W(N_y) < arg V(K_y[2])`;
  * `W_test_Om1`: `arg W(E_Ω[1]) < arg V(λ)`.
* `wall_classification`: the only numerical tilt wall of `T(−2)[1]` on `β = −1/2` is
  `α² = 7/12`. It comes from the integrality `ch₁^β ∈ ½ℤ`, `H ch₂/H³ ∈ c²/2 + ⅓ℤ` and BG.
  It lies outside the range used.
* `G3Inputs`, `G3Inputs.stable`: on a `GluedGeometric.TwoBlock`, the object (`O_y` or
  `O(−1)[3]`, `Obj3`) is stable in the glued heart. `G3Inputs` has two parts: `G3Cited`, the
  results cited from the literature (stability of `K_y`) and standard vanishings, and `G3Own`,
  the follow-on paper's own categorical steps that are not formalized (chiefly the semistability of
  `Λ`, `prop:g3-semistable`, and the projections and quotients of `lem:g3-objects`(b), (c)); their
  numerical parts are the theorems above. The numerical conditions of `lem:glued-geometric` are
  proved here. The gluing itself (CP Thm. 3.6), i.e. the existence of `σ_Y`, is not modelled:
  `TwoBlock` assumes a glued heart.

## Implementation notes

Ambient classes are `cls c₀ c₁ c₂ c₃` (`KrzSelection.cls`) with `cᵢ = H^{3−i} chᵢ/H³`.
The twisted characters at `β = −1/2` are
`ch₁^β = c₁ + c₀/2` and `ch₂^β = c₂ + c₁/2 + c₀/8`, so that `Z/H³ = ch₁^β + i(ch₂^β − x c₀/2)`.

The stability-theoretic inputs are not formalized. They enter as hypotheses of the numerical
lemmas (BG, μ-stability) and through `G3Inputs`:
* BG for tilt-semistable objects: BMS Thm. 3.5 (arbitrary real parameters; BMT Cor. 7.3.2 for
  rational ones). A hypothesis of `factor_rank_pos_excluded`, `factor_bound`, `hn_factors_pos`,
  `wall_int`, `wall_classification`.
* Tilt stability of `O`, `O(1)`: BLMS Prop. 2.14. μ-stability of `T(−2)|_Y`, a twist of
  `T(−1)|_Y = E_Ω^∨`:
  arXiv:2608.12191v4, Theorem `thm:G3`, Step 1; a hypothesis of `subsheaf_bound`,
  `first_factor_cases`.
* The Serre-invariant stability conditions `σ(α, −1/2)`: FP Thm. 4.2, PY Thm. 3.3 and Cor. 5.5
  (PY Thm. 3.3 extends BLMS Thm. 6.8, which gives `β = −1/2` with `α` small).
* Stability of `K_y`: BBFHMRS Thm. 1.1, with Thm. 7.1 there (`G3Cited.Ky_semistable`).
* The orbit statement: FP Thm. 3.2, Cor. 4.3 (inside `G3Own.Lam_semistable`).
* Gluing: CP Thm. 3.6 (not modelled).

## References

* arXiv:2608.12191v4, §`subsec:entry`, Lemma `lem:glued-geometric`, Remark `rem:G3`.
* The follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": `lem:g3-objects`,
  `lem:g3-tilt`, `prop:g3-semistable`, `thm:G3-holds`, `rem:G3-choices`, `cor:threefold-natural`.
-/

@[expose] public section

namespace K3Atoms.G3Holds

open KrzSelection CubicKTheory Complex ComplexConjugate

/-! ### Classes -/

/-- `v = [I_ℓ] = [O] − [O_ℓ]`. -/
def v : ℕ → ℚ := cls 1 0 (-1 / 3) 0

/-- `w = [𝖲_{Ku}^{−1} I_ℓ]`. -/
def w : ℕ → ℚ := cls (-1) 1 (-1 / 6) (-1 / 6)

/-- `[T_{ℙ⁴}(−2)|_Y] = 5[O(−1)] − [O(−2)]` (Euler sequence). -/
def T2 : ℕ → ℚ := fun m ↦ 5 * chO (-1) m - chO (-2) m

/-- `[E_Ω] = [Ω_{ℙ⁴}(1)|_Y] = 5[O] − [O(1)]`. -/
def EOm : ℕ → ℚ := fun m ↦ 5 * chO 0 m - chO 1 m

/-- `[K_y[1]] = −[K_y]`, where `K_y = ker(O^{⊕4} ↠ I_y(1))` has `[K_y] = 4[O] − [O(1)] + [O_y]`
(`KrzSelection.Kx`). -/
def Ky1 : ℕ → ℚ := fun m ↦ -Kx m

/-- `[ι^*O(−1)] = [O(−1)] − 5[O] + [O(1)]`. -/
def lamOm1 : ℕ → ℚ := fun m ↦ chO (-1) m - 5 * chO 0 m + chO 1 m

/-- `[ρO(−1)] = [O(−1)] − [ι^*O(−1)]`. -/
def rhoOm1 : ℕ → ℚ := fun m ↦ chO (-1) m - lamOm1 m

/-- `[N_y] = [O(1)] − 4[O]`. -/
def Ny : ℕ → ℚ := fun m ↦ chO 1 m - 4 * chO 0 m

theorem T2_eq : T2 = cls 4 (-3) (1 / 2) (1 / 2) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [T2, chO, cls] <;> norm_num

theorem EOm_eq : EOm = cls 4 (-1) (-1 / 2) (-1 / 6) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [EOm, chO, cls] <;> norm_num

/-- **`v`, `w` lie in `K(Ku(Y)) = ⟨O, O(1)⟩^⊥`.**

Follow-on paper: lem:g3-objects -/
theorem v_w_mem : chi (chO 0) v = 0 ∧ chi (chO 1) v = 0 ∧ chi (chO 0) w = 0 ∧
    chi (chO 1) w = 0 := by
  simp only [v, w, chO, chi_cls]; norm_num

/-- **`[ι^!O] = 3w`.**

Follow-on paper: lem:g3-objects -/
theorem iotaO_eq_three_w : iotaO = lc 3 0 w w := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [iotaO, w, chO, cls, lc] <;> norm_num

/-- **`[K_y[1]] = −2v + w`.**

Follow-on paper: lem:g3-objects -/
theorem Ky1_eq : Ky1 = lc (-2) 1 v w := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [Ky1, Kx_eq, v, w, cls, lc] <;> norm_num

/-- **`[ι^*O(−1)] = −3v`.**

Follow-on paper: lem:g3-objects -/
theorem lamOm1_eq : lamOm1 = lc (-3) 0 v v := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [lamOm1, v, chO, cls, lc] <;> norm_num

/-- **`[ρO(−1)] = [E_Ω]`.**

Follow-on paper: lem:g3-objects -/
theorem rhoOm1_eq : rhoOm1 = EOm := by
  funext m; simp only [rhoOm1, lamOm1, EOm]; ring

/-- `[O_y] − [N_y] = [K_y]`. -/
theorem Oy_sub_Ny : (fun m ↦ pt m - Ny m) = Kx := by
  funext m; simp only [Ny, Kx]; ring

/-- **The Euler form on `(v, w)`: `[[−1, 0], [−1, −1]]`.**

Follow-on paper: lem:g3-objects -/
theorem euler_vw : chi v v = -1 ∧ chi v w = 0 ∧ chi w v = -1 ∧ chi w w = -1 := by
  simp only [v, w, chi_cls]; norm_num

/-- The class `v − w`. -/
def vmw : ℕ → ℚ := lc 1 (-1) v w

/-- **`𝖲w = v`**: `χ(y, v) = χ(w, y)` for `y ∈ {v, w}`.

Follow-on paper: lem:g3-objects -/
theorem serre_w : chi v v = chi w v ∧ chi w v = chi w w := by
  simp only [v, w, chi_cls]; norm_num

/-- **`𝖲v = v − w`**: `χ(y, v − w) = χ(v, y)` for `y ∈ {v, w}`.

Follow-on paper: lem:g3-objects -/
theorem serre_v : chi v vmw = chi v v ∧ chi w vmw = chi v w := by
  have : vmw = cls 2 (-1) (-1 / 6) (1 / 6) := by
    funext m; rcases m with _ | _ | _ | _ | m <;> simp [vmw, v, w, cls, lc] <;> norm_num
  rw [this]; simp only [v, w, chi_cls]; norm_num

/-- The Euler characteristics used in the text: `χ(O, T(−2)) = 1`, `χ(O, E_Ω) = 0`,
`χ(O(1), E_Ω) = −1`. -/
theorem chi_table : chi (chO 0) T2 = 1 ∧ chi (chO 0) EOm = 0 ∧ chi (chO 1) EOm = -1 := by
  rw [T2_eq, EOm_eq]; simp only [chO, chi_cls]; norm_num

/-- Coordinates: `av + bw` has `ch₀ = a − b`, `ch₁ = b`; an integral class of `Ku` has integral
coordinates. -/
theorem lc_coords (a b : ℚ) : lc a b v w 0 = a - b ∧ lc a b v w 1 = b := by
  simp [lc, v, w, cls]; ring

/-! ### Central charges at `β = −1/2` -/

/-- `Re Z/H³ = ch₁^β = c₁ + c₀/2` at `β = −1/2`. -/
def ZRe (c : ℕ → ℚ) : ℝ := ((c 1 + c 0 / 2 : ℚ) : ℝ)

/-- `Im Z/H³ = ch₂^β − x c₀/2 = c₂ + c₁/2 + c₀/8 − x c₀/2` at `β = −1/2`, `x = α²`. -/
noncomputable def ZIm (x : ℝ) (c : ℕ → ℚ) : ℝ := ((c 2 + c 1 / 2 + c 0 / 8 : ℚ) : ℝ) - x * (c 0 : ℝ) / 2

/-- `Z/H³` at `(α, −1/2)`, `x = α²`. -/
noncomputable def Zc (x : ℝ) (c : ℕ → ℚ) : ℂ := ⟨ZRe c, ZIm x c⟩

/-- `c(x) = 5/24 + x/2`. -/
noncomputable def cc (x : ℝ) : ℝ := 5 / 24 + x / 2

/-- `𝗁(x) = 3c(x) = 5/8 + 3x/2`. -/
noncomputable def kappa (x : ℝ) : ℝ := 3 * cc x

/-- **`Z(av + bw)/H³ = (a + b)/2 + i(b − a)c`.**

Follow-on paper: eq:g3-Z -/
theorem Z_lc (x : ℝ) (a b : ℚ) :
    ZRe (lc a b v w) = ((a + b) / 2 : ℚ) ∧ ZIm x (lc a b v w) = ((b - a : ℚ) : ℝ) * cc x := by
  constructor
  · simp only [ZRe, lc, v, w, cls]; congr 1; ring
  · simp only [ZIm, lc, v, w, cls, cc]; push_cast; ring

/-- **`2/3 < 𝗁 < 1`** for `1/36 < x < 1/4`. -/
theorem kappa_bounds {x : ℝ} (h1 : 1 / 36 < x) (h2 : x < 1 / 4) :
    2 / 3 < kappa x ∧ kappa x < 1 := by
  unfold kappa cc; constructor <;> linarith

/-- The tilt slope `ν = Im Z/Re Z` at `β = −1/2`. -/
noncomputable def nu (x : ℝ) (c : ℕ → ℚ) : ℝ := ZIm x c / ZRe c

/-- `ν(O) = 1/4 − x`.

Follow-on paper: lem:g3-tilt -/
theorem nu_O (x : ℝ) : nu x (chO 0) = 1 / 4 - x := by
  simp only [nu, ZIm, ZRe, chO, cls]; push_cast; ring

/-- `ν(O(1)) = 3/4 − x/3`.

Follow-on paper: lem:g3-tilt -/
theorem nu_O1 (x : ℝ) : nu x (chO 1) = 3 / 4 - x / 3 := by
  simp only [nu, ZIm, ZRe, chO, cls]; push_cast; ring

/-- `ν(T(−2)[1]) = 1/2 + 2x`, with `ch₁^β = 1`, `ch₂^β = 1/2`.

Follow-on paper: lem:g3-tilt -/
theorem nu_T2 (x : ℝ) : nu x (fun m ↦ -T2 m) = 1 / 2 + 2 * x ∧ ZRe (fun m ↦ -T2 m) = 1 := by
  rw [T2_eq]; simp only [nu, ZIm, ZRe, cls]; push_cast; constructor <;> ring

/-- **`ν(O) > 0`, `ν(O(1)) > 0`, `ν(T(−2)[1]) > 0`** for `0 < x < 1/4`.

Follow-on paper: lem:g3-tilt -/
theorem nu_pos {x : ℝ} (h0 : 0 < x) (h2 : x < 1 / 4) :
    0 < nu x (chO 0) ∧ 0 < nu x (chO 1) ∧ 0 < nu x (fun m ↦ -T2 m) := by
  rw [nu_O, nu_O1, (nu_T2 x).1]; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The HN factors of `T(−2)[1]` -/

/-- **Subsheaves of `T(−2)|_Y`.** μ-stability of `T(−2)|_Y` (slope `−3/4`) gives, for a
subsheaf `J` of rank `k` and `c₁ = c`, `4c < −3k` if `k < 4` and `c ≤ −3` if `k = 4`.
Then `−2ch₁^β(J) = −2c − k ≥ 1`, with equality iff `(k, c) = (1, −1)`.

Follow-on paper: lem:g3-tilt -/
theorem subsheaf_bound (k c : ℤ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hlt : k < 4 → 4 * c < -3 * k)
    (heq : k = 4 → c ≤ -3) : 1 ≤ -2 * c - k ∧ (-2 * c - k = 1 ↔ k = 1 ∧ c = -1) := by
  omega

/-- **Factors of rank `r ≥ 1` are excluded.** Let `A` have `ch^β = (r, 1/2, d)` with `r ≥ 1`
and `Δ(A) = 1/4 − 2rd ≥ 0`. Then `ν(A) = 2d − xr < 1/2 + 2x = ν(T(−2)[1])` for `x ≥ 0`.

Follow-on paper: lem:g3-tilt -/
theorem factor_rank_pos_excluded {r d x : ℝ} (hr : 1 ≤ r) (hΔ : 0 ≤ 1 / 4 - 2 * r * d)
    (hx : 0 ≤ x) : 2 * d - x * r < 1 / 2 + 2 * x := by
  have hd : d ≤ 1 / 8 := by
    by_contra h; rw [not_le] at h; nlinarith
  nlinarith

/-- **The factor bound.** For `r = −1`, `B = T(−2)[1]/A` has `ch^β = (−3, 1/2, 1/2 − d)`.
BG `Δ(B) = 1/4 + 3(1 − 2d) ≥ 0` gives `ν(B) = 1 − 2d + 3x ≥ 3x − 1/12`, positive for
`x > 1/36`.

Follow-on paper: lem:g3-tilt -/
theorem factor_bound {d x : ℝ} (hΔ : 0 ≤ (1 / 2) ^ 2 - 2 * (-3) * (1 / 2 - d))
    (hx : 1 / 36 < x) :
    3 * x - 1 / 12 ≤ (1 / 2 - d - x * (-3) / 2) / (1 / 2) ∧
      0 < (1 / 2 - d - x * (-3) / 2) / (1 / 2) := by
  have he : (1 / 2 - d - x * (-3) / 2) / (1 / 2) = 1 - 2 * d + 3 * x := by ring
  rw [he]; constructor <;> nlinarith

/-! ### Semistability of `ι^!O` -/

/-- **The destabilising classes.** A subobject `S = av + bw` of `ι^!O = 3w` in the heart that
destabilises it has `a < 0` (phase), `a + b ≥ 0` (`Re Z(S) ≥ 0`) and `b > a` (`Im Z(S) > 0`).
The quotient `3w − S` lies in the heart: `Im Z > 0`, or `Im Z = 0` and `Re Z < 0`. Then
`(a, b) = (−1, 1)`, so `S` has class `w − v` and `Re Z(S) = 0`.

Follow-on paper: prop:g3-semistable -/
theorem destab_class (a b : ℤ) (ha : a < 0) (hre : 0 ≤ a + b) (him : a < b)
    (hQ : 0 < 3 - b + a ∨ (3 - b + a = 0 ∧ 3 - a - b < 0)) : a = -1 ∧ b = 1 := by
  omega

/-- **Phase comparison**: `Im(conj Z(3w) · Z(av + bw)) = −3ca`, positive iff `a < 0`.

Follow-on paper: prop:g3-semistable -/
theorem phase_compare (x : ℝ) (a b : ℚ) :
    (conj (Zc x (lc 3 0 w w)) * Zc x (lc a b v w)).im = -3 * cc x * (a : ℝ) := by
  have h3 : lc 3 0 w w = lc 0 3 v w := by
    funext m; simp [lc]
  rw [h3]
  obtain ⟨h1, h2⟩ := Z_lc x 0 3
  obtain ⟨h3', h4⟩ := Z_lc x a b
  simp only [Zc, mul_im, conj_re, conj_im, h1, h2, h3', h4]
  push_cast; ring

/-! ### The explicit `W` -/

/-- `V(K_y[2]) = iZ(K_y) = 𝗁 + i/2` (heart `P(3/2, 5/2]`). -/
noncomputable def VKy (x : ℝ) : ℂ := ⟨kappa x, 1 / 2⟩

/-- `V(λ) = iZ(3v) = 𝗁 + 3i/2`, where `λ(O(−1)[3]) = Λ[2]`. -/
noncomputable def VLam (x : ℝ) : ℂ := ⟨kappa x, 3 / 2⟩

/-- `W(N_y) = W(O(1)) + 4W(O[1]) = 12 + 5i`. -/
def WNy : ℂ := ⟨12, 5⟩

/-- `W(E_Ω[1]) = W(O(1)) + 5W(O[1]) = 12 + 6i`. -/
def WEO : ℂ := ⟨12, 6⟩

/-- `V(K_y[2]) = iZ(K_y)`, `V(λ) = iZ(3v)`. -/
theorem V_values (x : ℝ) :
    VKy x = I * Zc x Kx ∧ VLam x = I * Zc x (lc 3 0 v v) := by
  have hK : Kx = lc 2 (-1) v w := by
    funext m; have := congrFun Ky1_eq m; simp only [Ky1, lc] at this ⊢; linarith
  have h3 : lc 3 0 v v = lc 3 0 v w := by funext m; simp [lc]
  rw [hK, h3]
  obtain ⟨h1, h2⟩ := Z_lc x 2 (-1)
  obtain ⟨h3', h4⟩ := Z_lc x 3 0
  constructor <;> apply Complex.ext <;>
    simp [VKy, VLam, Zc, h1, h2, h3', h4, kappa, cc] <;> ring

theorem uhp_of_im_pos {z : ℂ} (h : 0 < z.im) : GluedGeometric.UHP z := Or.inl h

/-- **`arg W(N_y) < arg V(K_y[2])`**: `Im(conj W(N_y) · V(K_y[2])) = 6 − 5h > 0`.

Follow-on paper: thm:G3-holds -/
theorem W_test_Oy {x : ℝ} (h2 : x < 1 / 4) : WNy.arg < (VKy x).arg := by
  rw [GluedGeometric.arg_lt_arg_iff (uhp_of_im_pos (by simp [WNy]))
    (uhp_of_im_pos (by simp [VKy]))]
  simp [WNy, VKy, kappa, cc]; linarith

/-- **`arg W(E_Ω[1]) < arg V(λ)`**: `Im(conj W(E_Ω[1]) · V(λ)) = 18 − 6h > 0`.

Follow-on paper: thm:G3-holds -/
theorem W_test_Om1 {x : ℝ} (h2 : x < 1 / 4) : WEO.arg < (VLam x).arg := by
  rw [GluedGeometric.arg_lt_arg_iff (uhp_of_im_pos (by simp [WEO]))
    (uhp_of_im_pos (by simp [VLam]))]
  simp [WEO, VLam, kappa, cc]; linarith

/-- **The support property**: `Im(conj Z(v) · Z(w)) = 𝗁/3 > 0`, so `Z(v)`, `Z(w)` are
`ℝ`-linearly independent.

Follow-on paper: thm:G3-holds -/
theorem Zv_Zw_indep {x : ℝ} (h0 : 0 ≤ x) :
    (conj (Zc x (lc 1 0 v w)) * Zc x (lc 0 1 v w)).im = kappa x / 3 ∧ 0 < kappa x / 3 := by
  obtain ⟨h1, h2⟩ := Z_lc x 1 0
  obtain ⟨h3, h4⟩ := Z_lc x 0 1
  simp only [Zc, mul_im, conj_re, conj_im, h1, h2, h3, h4]
  constructor
  · simp [kappa, cc]; ring
  · unfold kappa cc; linarith

/-! ### The numerical walls of `T(−2)[1]` on `β = −1/2` -/

/-- **The integer part of the wall classification.** Let a wall factor `F` have `rk = r`,
`c₁ = c` with `ch₁^β = c + r/2 = 1/2`, and `H ch₂/H³ = c²/2 + k/3` (`k ∈ ℤ`). Write
`N = 24ch₂^β(F) = 12c² + 8k + 12c + 3r`. Then
* BG for `F` reads `rN ≤ 3`;
* BG for the quotient `G = T(−2)[1]/F`, with `ch^β(G) = (−4 − r, 1/2, 1/2 − N/24)`, reads
  `(−4 − r)(12 − N) ≤ 3`;
* the wall `x = (N − 6)/(12(r + 2))` has `x > 0` iff `(N − 6)(r + 2) > 0`.

The only solutions are `(r, c, k) = (−1, 1, −1)` and `(−3, 2, −8)`.

Follow-on paper: rem:G3-choices -/
theorem wall_int (r c k : ℤ) (hc : 2 * c + r = 1)
    (hF : r * (12 * c ^ 2 + 8 * k + 12 * c + 3 * r) ≤ 3)
    (hG : (-4 - r) * (12 - (12 * c ^ 2 + 8 * k + 12 * c + 3 * r)) ≤ 3)
    (hw : 0 < (12 * c ^ 2 + 8 * k + 12 * c + 3 * r - 6) * (r + 2)) :
    (r = -1 ∧ c = 1 ∧ k = -1) ∨ (r = -3 ∧ c = 2 ∧ k = -8) := by
  set N := 12 * c ^ 2 + 8 * k + 12 * c + 3 * r with hN
  have hcases : 1 ≤ r ∨ r ≤ -5 ∨ r = -1 ∨ r = -3 := by omega
  rcases hcases with hr | hr | hr | hr
  · exfalso
    have hN3 : N ≤ 3 := by nlinarith
    nlinarith
  · exfalso
    have hN9 : 9 ≤ N := by nlinarith
    nlinarith
  · left
    have hc1 : c = 1 := by omega
    subst hr hc1
    have hN' : N = 21 + 8 * k := by rw [hN]; ring
    rw [hN'] at hF hG hw
    refine ⟨rfl, rfl, by omega⟩
  · right
    have hc2 : c = 2 := by omega
    subst hr hc2
    have hN' : N = 63 + 8 * k := by rw [hN]; ring
    rw [hN'] at hF hG hw
    refine ⟨rfl, rfl, by omega⟩

/-- **The only numerical tilt wall of `T(−2)[1]` on `β = −1/2` is `α² = 7/12`.** The data are
as in `wall_int`, with the wall `x(r + 2) = 2ch₂^β(F) − 1/2` (`ν(F) = ν(T(−2)[1])`) and BG
`Δ(F), Δ(G) ≥ 0` written over `ℝ`. Since `7/12 > 1/4`, there is no wall for `α < 1/2`.

Follow-on paper: rem:G3-choices -/
theorem wall_classification (r c k : ℤ) (x : ℝ) (hc : 2 * c + r = 1)
    (hΔF : 0 ≤ (1 / 2 : ℝ) ^ 2 - 2 * r * ((12 * c ^ 2 + 8 * k + 12 * c + 3 * r : ℤ) / 24))
    (hΔG : 0 ≤ (1 / 2 : ℝ) ^ 2 -
      2 * (-4 - r) * (1 / 2 - (12 * c ^ 2 + 8 * k + 12 * c + 3 * r : ℤ) / 24))
    (hwall : x * (r + 2) = 2 * ((12 * c ^ 2 + 8 * k + 12 * c + 3 * r : ℤ) / 24) - 1 / 2)
    (hx : 0 < x) :
    x = 7 / 12 ∧ ((r = -1 ∧ c = 1 ∧ k = -1) ∨ (r = -3 ∧ c = 2 ∧ k = -8)) := by
  set N : ℤ := 12 * c ^ 2 + 8 * k + 12 * c + 3 * r with hN
  have hF : r * N ≤ 3 := by
    have : ((r * N : ℤ) : ℝ) ≤ 3 := by push_cast; nlinarith
    exact_mod_cast this
  have hG : (-4 - r) * (12 - N) ≤ 3 := by
    have : (((-4 - r) * (12 - N) : ℤ) : ℝ) ≤ 3 := by push_cast; nlinarith
    exact_mod_cast this
  have hr2 : r + 2 ≠ 0 := by omega
  have hw : 0 < (N - 6) * (r + 2) := by
    have hr2' : ((r : ℝ) + 2) ≠ 0 := by exact_mod_cast hr2
    have hsq : 0 < ((r : ℝ) + 2) ^ 2 := by positivity
    have : (0 : ℝ) < (((N - 6) * (r + 2) : ℤ) : ℝ) := by
      push_cast
      have h12 : ((N : ℝ) - 6) = 12 * x * ((r : ℝ) + 2) := by linarith
      rw [h12]; nlinarith
    exact_mod_cast this
  have hsol := wall_int r c k hc hF hG hw
  refine ⟨?_, hsol⟩
  rcases hsol with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num at hwall <;> linarith

/-! ### The duality `𝖣 = RHom(−, O(−1))[1]` on classes -/

/-- `𝖣 = RHom(−, O(−1))[1]` on classes: `[𝖣E] = −ch(E)^∨ · e^{−H}` (`H` the hyperplane class),
modulo `H⁴` (follow-on paper, before `lem:g3-objects`; `𝖣` maps `Ku(Y)` to itself and `𝖣² ≅ id`). -/
def phiStar (c : ℕ → ℚ) : ℕ → ℚ :=
  cls (-tmul (dual c) (chO (-1)) 0) (-tmul (dual c) (chO (-1)) 1)
    (-tmul (dual c) (chO (-1)) 2) (-tmul (dual c) (chO (-1)) 3)

/-- **`𝖣` swaps `v` and `w`.**

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem phiStar_v : phiStar v = w := by
  funext m; rcases m with _ | _ | _ | _ | m <;>
    simp [phiStar, tmul, Finset.sum_range_succ, dual, v, w, chO, cls] <;> norm_num

theorem phiStar_w : phiStar w = v := by
  funext m; rcases m with _ | _ | _ | _ | m <;>
    simp [phiStar, tmul, Finset.sum_range_succ, dual, v, w, chO, cls] <;> norm_num

/-- **`𝖣(av + bw)` has class `bv + aw`.**

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem phiStar_lc (a b : ℚ) : phiStar (lc a b v w) = lc b a v w := by
  funext m; rcases m with _ | _ | _ | _ | m <;>
    simp [phiStar, tmul, Finset.sum_range_succ, dual, v, w, chO, cls, lc] <;> ring

/-- **The classes of `lem:g3-objects`(b) under `𝖣`**: `[𝖣(E_Ω)] = [T(−2)[1]]`,
`[𝖣(O(−1)[1])] = [O]`, and `[𝖣(Λ)] = [ι^!O]`, where `[Λ] = 3v`.

Follow-on paper: lem:g3-objects -/
theorem phiStar_objects :
    phiStar EOm = (fun m ↦ -T2 m) ∧ phiStar (fun m ↦ -chO (-1) m) = chO 0 ∧
      phiStar (lc 3 0 v v) = iotaO := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EOm_eq, T2_eq]; funext m; rcases m with _ | _ | _ | _ | m <;>
      simp [phiStar, tmul, Finset.sum_range_succ, dual, chO, cls] <;> norm_num
  · funext m; rcases m with _ | _ | _ | _ | m <;>
      simp [phiStar, tmul, Finset.sum_range_succ, dual, chO, cls] <;> norm_num
  · have h : lc 3 0 v v = lc 3 0 v w := by funext m; simp [lc]
    rw [h, phiStar_lc, iotaO_eq_three_w]; funext m; simp [lc]

/-- **`𝖣` is an anti-isometry of the Euler form** on `(v, w)`: `χ(𝖣a, 𝖣b) = χ(b, a)`.

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem chi_phiStar :
    chi (phiStar v) (phiStar v) = chi v v ∧ chi (phiStar v) (phiStar w) = chi w v ∧
      chi (phiStar w) (phiStar v) = chi v w ∧ chi (phiStar w) (phiStar w) = chi w w := by
  rw [phiStar_v, phiStar_w]; simp only [v, w, chi_cls]; norm_num

/-- The Serre functor in the coordinates `(a, b)` of `av + bw` (`serre_w`, `serre_v`):
`𝖲(av + bw) = (a + b)v − aw`. -/
def serreC (p : ℚ × ℚ) : ℚ × ℚ := (p.1 + p.2, -p.1)

/-- `𝖲⁻¹(av + bw) = −bv + (a + b)w`. -/
def serreInvC (p : ℚ × ℚ) : ℚ × ℚ := (-p.2, p.1 + p.2)

/-- `𝖣` in coordinates: `av + bw ↦ bv + aw` (`phiStar_lc`). -/
def phiC (p : ℚ × ℚ) : ℚ × ℚ := (p.2, p.1)

/-- **`𝖲 𝖣 = 𝖣 𝖲⁻¹` on classes**, and `serreInvC` inverts `serreC`.

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem serre_phi (p : ℚ × ℚ) :
    serreC (phiC p) = phiC (serreInvC p) ∧ serreC (serreInvC p) = p ∧
      serreInvC (serreC p) = p := by
  obtain ⟨a, b⟩ := p
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [serreC, phiC, serreInvC] <;> ring

/-- **`σ^𝖣` has the central charge of `σ`**: `conj Z(𝖣_*(av + bw)) = Z(av + bw)`. So the
element of `GL̃⁺₂(ℝ)` relating `σ^𝖣` and `σ` (FP Thm. 3.2) has trivial matrix part.

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem Z_phiStar (x : ℝ) (a b : ℚ) :
    conj (Zc x (phiStar (lc a b v w))) = Zc x (lc a b v w) := by
  rw [phiStar_lc]
  obtain ⟨h1, h2⟩ := Z_lc x b a
  obtain ⟨h3, h4⟩ := Z_lc x a b
  apply Complex.ext <;> simp only [Zc, conj_re, conj_im, h1, h2, h3, h4] <;> push_cast <;> ring

/-- **The class enumeration for `Λ`, transported by `𝖣`.** Since `𝖣` is a contravariant
involution with `𝖣Λ = ι^!O`, a destabilising quotient of `Λ` gives a destabilising subobject of
`ι^!O` for `σ^𝖣`, which has the central charge of `σ` (`Z_phiStar`). By `destab_class` its class
is `w − v`, so the quotient of `Λ` has class `𝖣_*(w − v) = v − w`, with `Z(v − w) = −2ic`.

Follow-on paper: prop:g3-semistable (`Λ[1]`) -/
theorem lam_destab_class (x : ℝ) :
    phiStar (lc (-1) 1 v w) = lc 1 (-1) v w ∧
      Zc x (lc 1 (-1) v w) = ⟨0, -2 * cc x⟩ := by
  refine ⟨phiStar_lc (-1) 1, ?_⟩
  obtain ⟨h1, h2⟩ := Z_lc x 1 (-1)
  apply Complex.ext <;> simp only [Zc, h1, h2] <;> push_cast <;> ring

/-! ### The phases of `prop:g3-semistable` -/

theorem arg_lt_pi_div_two_of_re_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    z.arg < Real.pi / 2 := by
  rw [← Complex.arg_I]
  rw [GluedGeometric.arg_lt_arg_iff (Or.inl him) (Or.inl (by simp))]
  simp only [mul_im, conj_re, conj_im, I_re, I_im]; linarith

theorem pi_div_two_lt_arg_of_re_neg {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Real.pi / 2 < z.arg := by
  rw [← Complex.arg_I]
  rw [GluedGeometric.arg_lt_arg_iff (Or.inl (by simp)) (Or.inl him)]
  simp only [mul_im, conj_re, conj_im, I_re, I_im]; linarith

/-- **`eq:g3-phases`**: with `Z(ι^!O) = 3/2 + ih`, `Z(K_y[1]) = −1/2 + ih` and
`Z(Λ[1]) = −3/2 + ih` (over `H³`),
`0 < φ(ι^!O) < 1/2 < φ(K_y[1]) < φ(Λ[1]) < 1`, and `φ(Λ[1]) = 1 − φ(ι^!O)` (the duality
`𝖣`, `Z_phiStar`).

Follow-on paper: prop:g3-semistable -/
theorem phases_order {x : ℝ} (h0 : 0 ≤ x) :
    0 < (Zc x (lc 0 3 v w)).arg ∧ (Zc x (lc 0 3 v w)).arg < Real.pi / 2 ∧
      Real.pi / 2 < (Zc x Ky1).arg ∧ (Zc x Ky1).arg < (Zc x (lc (-3) 0 v w)).arg ∧
      (Zc x (lc (-3) 0 v w)).arg < Real.pi ∧
      (Zc x (lc (-3) 0 v w)).arg = Real.pi - (Zc x (lc 0 3 v w)).arg := by
  have hc : 0 < cc x := by unfold cc; linarith
  obtain ⟨r1, i1⟩ := Z_lc x 0 3
  obtain ⟨r3, i3⟩ := Z_lc x (-3) 0
  obtain ⟨r2, i2⟩ := Z_lc x (-2) 1
  rw [← Ky1_eq] at r2 i2
  have e1 : Zc x (lc 0 3 v w) = ⟨3 / 2, 3 * cc x⟩ := by
    apply Complex.ext <;> simp only [Zc, r1, i1] <;> push_cast <;> ring
  have e2 : Zc x Ky1 = ⟨-1 / 2, 3 * cc x⟩ := by
    apply Complex.ext <;> simp only [Zc, r2, i2] <;> push_cast <;> ring
  have e3 : Zc x (lc (-3) 0 v w) = ⟨-3 / 2, 3 * cc x⟩ := by
    apply Complex.ext <;> simp only [Zc, r3, i3] <;> push_cast <;> ring
  rw [e1, e2, e3]
  refine ⟨GluedGeometric.UHP.arg_pos (Or.inl (by simp; linarith)),
    arg_lt_pi_div_two_of_re_pos (by norm_num) (by simp; linarith),
    pi_div_two_lt_arg_of_re_neg (by norm_num) (by simp; linarith), ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr (by simp; linarith)), ?_⟩
  · rw [GluedGeometric.arg_lt_arg_iff (Or.inl (by simp; linarith)) (Or.inl (by simp; linarith))]
    simp only [mul_im, conj_re, conj_im]; nlinarith
  · have hneg : (⟨-3 / 2, 3 * cc x⟩ : ℂ) = -conj (⟨3 / 2, 3 * cc x⟩ : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hpi : (⟨3 / 2, 3 * cc x⟩ : ℂ).arg ≠ Real.pi := by
      intro h; have := (Complex.arg_eq_pi_iff.mp h).1; simp at this; linarith
    rw [hneg, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp; linarith), Complex.arg_conj]
    simp only [hpi, ↓reduceIte]; ring

/-! ### The case analysis of `lem:g3-tilt` -/

/-- **Two factors.** The HN factors of `T(−2)[1]` have `2ch₁^β ∈ ℤ_{≥1}` (none has
`ch₁^β = 0`) and these sum to `2`; so either there is one factor, or two, each with
`ch₁^β = 1/2`.

Follow-on paper: lem:g3-tilt -/
theorem hn_two_factors (l : List ℕ) (hpos : ∀ k ∈ l, 1 ≤ k) (hsum : l.sum = 2) :
    l = [2] ∨ l = [1, 1] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hsum
  · simp at hsum; left; simp [hsum]
  · simp at hsum
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    right; simp; omega
  · exfalso
    have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    simp at hsum; omega

/-- **The first factor.** Let `A` be the first of two HN factors of `T(−2)[1]`, with
`J = H^{−1}(A) ⊂ T(−2)|_Y` of rank `k`, `c₁(J) = cJ`, and `H⁰(A)` of rank `r₀`, `c₁ = c₀`. In
units of `1/2`: `2ch₁^β(H⁰(A)) = 2c₀ + r₀ ≥ 0`, which is `0` only if `H⁰(A)` is supported in
dimension `≤ 1` (so `r₀ = 0`); `2ch₁^β(J) = 2cJ + k`; and `2ch₁^β(A) = 1`. The μ-stability
bounds on `J` are those of `subsheaf_bound`. Then `r = rk A = r₀ − k` satisfies `r ≥ 1` (with
`J = 0`), or `r = −1` (with `(k, cJ) = (1, −1)` and `r₀ = 0`).

Follow-on paper: lem:g3-tilt -/
theorem first_factor_cases (k cJ r₀ c₀ : ℤ) (hk0 : 0 ≤ k) (hk4 : k ≤ 4) (hr₀ : 0 ≤ r₀)
    (hH0 : 0 ≤ 2 * c₀ + r₀) (hH0z : 2 * c₀ + r₀ = 0 → r₀ = 0)
    (hJ0 : k = 0 → cJ = 0)
    (hlt : 1 ≤ k → k < 4 → 4 * cJ < -3 * k) (heq : k = 4 → cJ ≤ -3)
    (hA : (2 * c₀ + r₀) - (2 * cJ + k) = 1) :
    (k = 0 ∧ 1 ≤ r₀ - k) ∨ (k = 1 ∧ cJ = -1 ∧ r₀ = 0 ∧ r₀ - k = -1) := by
  rcases Nat.lt_or_ge 0 k.toNat with hk | hk
  · have hk1 : 1 ≤ k := by omega
    have hb := subsheaf_bound k cJ hk1 hk4 (hlt hk1) heq
    right
    have h1 : -2 * cJ - k = 1 := by omega
    obtain ⟨rfl, rfl⟩ := hb.2.mp h1
    have : r₀ = 0 := hH0z (by omega)
    omega
  · have hk' : k = 0 := by omega
    have := hJ0 hk'
    left; subst hk'; subst this
    refine ⟨rfl, ?_⟩
    -- `2c₀ + r₀ = 1` forces `r₀` odd, hence `r₀ ≥ 1`
    omega

/-- **All HN factors of `T(−2)[1]` have `ν > 0`** for `1/36 < x = α² < 1/4`, in the two-factor
case `0 → A → T(−2)[1] → B → 0` with `ch^β(A) = (r, 1/2, d)` and the case split of
`first_factor_cases`: the case `r ≥ 1` contradicts `ν(A) > ν(T(−2)[1])`, and for `r = −1`,
`ν(B) ≥ 3x − 1/12 > 0` and `ν(A) > ν(T(−2)[1]) > 0`. BG for `A` and `B` is a hypothesis.

Follow-on paper: lem:g3-tilt -/
theorem hn_factors_pos {r d x : ℝ} (hcase : 1 ≤ r ∨ r = -1) (hx1 : 1 / 36 < x) (hx2 : x < 1 / 4)
    (hΔA : 0 ≤ (1 / 2) ^ 2 - 2 * r * d)
    (hΔB : 0 ≤ (1 / 2) ^ 2 - 2 * (-4 - r) * (1 / 2 - d))
    (hAE : 1 / 2 + 2 * x < 2 * d - x * r) :
    r = -1 ∧ 0 < 2 * d - x * r ∧ 0 < 1 - 2 * d + x * (4 + r) := by
  rcases hcase with hr | hr
  · have hΔA' : 0 ≤ 1 / 4 - 2 * r * d := by norm_num at hΔA ⊢; linarith
    exact absurd hAE (not_lt.mpr (factor_rank_pos_excluded hr hΔA' (by linarith)).le)
  · subst hr
    refine ⟨rfl, by linarith, ?_⟩
    have := (factor_bound (d := d) (x := x) (by nlinarith) hx1).2
    have he : (1 / 2 - d - x * (-3) / 2) / (1 / 2) = 1 - 2 * d + x * (4 + -1) := by ring
    linarith [he ▸ this]

/-! ### The phases of `cor:threefold-natural` -/

/-- **The windows of `cor:threefold-natural`.** Let `φι = φ(ι^!O) ∈ (0, 1/2)`,
`ψ = φ_{σ_Y}(O(−1)[3]) ∈ (0, 1/2)` and `φ'_T > ψ` the `σ_Y`-phase of `Λ[2]`, and `t = ψ − 1`. Then
* `−1 < t < −1/2 ≤ t + 1`, and `ι^!O` (of `σ_Ku`-phase `φι − 3/2`) lies in `P_Ku(≤ t)`;
* `ι^!O[1]` (of `σ_Ku`-phase `φι − 1/2`) lies in `(t, t + 1]`;
* there is `a` with `0 < a < min(−1/2 − t, φ'_T − ψ)`, and for each such `a`, `O` (phase `−1/2`)
  lies in `(t + a, t + a + 1]`, `φ'_T > t + a + 1`, and `φι − 3/2 ≤ t + a`.

Follow-on paper: cor:threefold-natural -/
theorem natural_windows {φι ψ φT' : ℝ} (hι0 : 0 < φι) (hι1 : φι < 1 / 2) (hψ0 : 0 < ψ)
    (hψ1 : ψ < 1 / 2) (hT : ψ < φT') :
    (-1 < ψ - 1 ∧ ψ - 1 < -1 / 2 ∧ -1 / 2 ≤ ψ - 1 + 1 ∧ φι - 3 / 2 ≤ ψ - 1) ∧
      (ψ - 1 < φι - 1 / 2 ∧ φι - 1 / 2 ≤ ψ - 1 + 1) ∧
      (∃ a : ℝ, 0 < a ∧ a < -1 / 2 - (ψ - 1) ∧ a < φT' - ψ) ∧
      (∀ a : ℝ, 0 < a → a < -1 / 2 - (ψ - 1) → a < φT' - ψ →
        (ψ - 1 + a < -1 / 2 ∧ -1 / 2 ≤ ψ - 1 + a + 1) ∧ ψ - 1 + a + 1 < φT' ∧
          φι - 3 / 2 ≤ ψ - 1 + a) := by
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨min (1 / 2 - ψ) (φT' - ψ) / 2, ?_, ?_, ?_⟩, ?_⟩
  · have : 0 < min (1 / 2 - ψ) (φT' - ψ) := lt_min (by linarith) (by linarith)
    linarith
  · have := min_le_left (1 / 2 - ψ) (φT' - ψ)
    have : 0 < min (1 / 2 - ψ) (φT' - ψ) := lt_min (by linarith) (by linarith)
    linarith
  · have := min_le_right (1 / 2 - ψ) (φT' - ψ)
    have : 0 < min (1 / 2 - ψ) (φT' - ψ) := lt_min (by linarith) (by linarith)
    linarith
  · intro a ha h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### The categorical inputs -/

/-- The two objects of `thm:G3-holds` to which `lem:glued-geometric` is applied. -/
inductive Obj3
  /-- `O_y`, with `λO_y = K_y[2]` and `ρO_y = N_y`. -/
  | Oy
  /-- `O(−1)[3]`, with `λ = Λ[2]` and `ρ = E_Ω[1]` (`lem:g3-objects`(b)). -/
  | Om1
  deriving DecidableEq

namespace Obj3

/-- `V(λF) = 𝗁 + i m/2`: `m = 1` for `O_y`, `m = 3` for `O(−1)[3]`. -/
def m : Obj3 → ℕ
  | Oy => 1
  | Om1 => 3

/-- `ρF` is an extension of `O[1]^{⊕n}` by `O(1)` in `ℬ'`: `n = 4` for `N_y`, `n = 5` for
`E_Ω[1]` (`lem:g3-objects`(c)). -/
def n : Obj3 → ℕ
  | Oy => 4
  | Om1 => 5

/-- The class of `F`: `[O_y]`, resp. `[O(−1)[3]] = −[O(−1)]`. -/
def cls : Obj3 → ℕ → ℚ
  | Oy => pt
  | Om1 => fun k ↦ -chO (-1) k

/-- The class of `λF`: `[K_y[2]] = [K_y]`, resp. `[Λ[2]] = [Λ] = 3v`. -/
def lamCls : Obj3 → ℕ → ℚ
  | Oy => Kx
  | Om1 => lc 3 0 v v

/-- The class of `ρF`: `[N_y]`, resp. `[E_Ω[1]] = −[E_Ω]`. -/
def rhoCls : Obj3 → ℕ → ℚ
  | Oy => Ny
  | Om1 => fun k ↦ -EOm k

/-- **The classes of the projection triangles** `ρF → F → λF`: `[F] = [λF] + [ρF]`, with
`[ρF] = [O(1)] + n[O[1]]`, and `[λF]` as in `lem:g3-objects` (`[λO(−1)] = lamOm1 = −3v`).

Follow-on paper: lem:g3-objects -/
theorem cls_split (o : Obj3) :
    o.cls = (fun k ↦ o.lamCls k + o.rhoCls k) ∧
      o.rhoCls = (fun k ↦ chO 1 k - (o.n : ℚ) * chO 0 k) := by
  cases o
  · refine ⟨?_, ?_⟩
    · funext k; have := congrFun Oy_sub_Ny k; simp only [cls, lamCls, rhoCls] at this ⊢; linarith
    · funext k; simp [rhoCls, Ny, n]
  · refine ⟨?_, ?_⟩
    · funext k; simp only [cls, lamCls, rhoCls, EOm]
      have := congrFun lamOm1_eq k; simp only [lamOm1, lc] at this ⊢; linarith
    · funext k; simp [rhoCls, EOm, n]

/-- `V(λF) = iZ([λF])` is `𝗁 + i m/2` (`V_values`). -/
theorem V_lamCls (o : Obj3) (x : ℝ) : I * Zc x o.lamCls = ⟨kappa x, (o.m : ℝ) / 2⟩ := by
  cases o
  · show I * Zc x Kx = _; rw [← (V_values x).1]; simp [VKy, m]
  · show I * Zc x (lc 3 0 v v) = _; rw [← (V_values x).2]; simp [VLam, m]

end Obj3

/-- `λF` is `σ_𝒯`-semistable: every nonzero quotient of `λF` in `𝒜_𝒯` has phase `≥ φ(λF)`. -/
def LamSemistable (M : GluedGeometric.TwoBlock) (F : M.Obj) : Prop :=
  ∀ G Q, M.Ses G (M.lam F) Q → M.InT G → M.InT Q → Q ≠ M.zero →
    (M.V (M.lam F)).arg ≤ (M.V Q).arg

/-- **The cited inputs** for `F = O_y` or `O(−1)[3]` on the two-block glued heart of `thm:G3-holds`:
results from the literature and standard vanishings. The glued data `M` are
`σ_𝒯 = (V, P(3/2, 5/2])`, with `V = iZ = Z_{α,−1/2}` on `Ku(Y)` (`Z = −iZ_{α,−1/2}` the central
charge of `σ`), and `σ_𝒩 = (W, ℬ')`, with `ℬ' = ⟨O(1), O[1]⟩`, `W(O(1)) = 12 + i` and `W(O[1]) = i`.
The existence of the glued condition itself (CP Thm. 3.6, with the follow-on paper's verification of
its conditions) is not modelled: `M` is assumed to be a glued heart. -/
structure G3Cited (M : GluedGeometric.TwoBlock) (F : M.Obj) (o : Obj3) : Prop where
  /-- For `F = O_y`: `λO_y = K_y[2]` is `σ_𝒯`-semistable, since `K_y` is stable for every
  Serre-invariant stability condition on `Ku(Y)` (BBFHMRS Thm. 1.1, with Thm. 7.1 there). -/
  Ky_semistable : o = .Oy → LamSemistable M F
  /-- For `F = O_y`, (ii) `Hom(𝒜_𝒯, O_y) = 0`: `O_y` lies in the double-tilted heart
  `Coh⁰_{α,β}(Y)` (BLMS), and `𝒜_𝒯 ⊂ ⟨Coh⁰_{α,β}(Y)[1], Coh⁰_{α,β}(Y)[2]⟩`. -/
  homT_Oy : o = .Oy → ∀ X, M.InT X → M.HomZero X F
  /-- (ii) `Hom(F, ℬ') = 0`, from cohomology vanishing and Serre duality: `Ext^{≤2}(O_y, O(k)) = 0`
  on a threefold; `Hom(O(−1)[3], O(1)) = H^{−3}(O(2)) = 0`,
  `Hom(O(−1)[3], O[1]) = H^{−2}(O(1)) = 0`. -/
  homB : ∀ X, M.InB X → M.HomZero F X

/-- **The follow-on paper's own categorical steps**, which are not formalized. Their numerical parts
are the theorems above: the classes (`cls_split`, `V_lamCls`, `phiStar_objects`), the case analysis
and bounds of `lem:g3-tilt` (`first_factor_cases`, `hn_factors_pos`), the class enumeration of
`prop:g3-semistable` (`destab_class`, `phase_compare`), the duality on classes (`phiStar_lc`,
`chi_phiStar`, `serre_phi`, `Z_phiStar`) and the phases (`phases_order`). -/
structure G3Own (M : GluedGeometric.TwoBlock) (F : M.Obj) (x : ℝ) (o : Obj3) : Prop where
  /-- `F` lies in the glued heart: `λF ∈ P(3/2, 5/2]` (`prop:g3-semistable`) and `ρF ∈ ℬ'`
  (`lem:g3-objects`(b), (c)). -/
  memA : M.InA F
  /-- `λF ≠ 0` (`lem:g3-objects`(b); `K_y ≠ 0`). -/
  lam_ne : M.lam F ≠ M.zero
  /-- `ρF ≠ 0` (`lem:g3-objects`(c)). -/
  rho_ne : M.rho F ≠ M.zero
  /-- `V(λF) = iZ([λF])`: the projection `λF` is `K_y[2]`, resp. `Λ[2]` (`lem:g3-objects`(b)),
  with the class `o.lamCls`. -/
  V_cls : M.V (M.lam F) = I * Zc x o.lamCls
  /-- `W(ρF) = W(O(1)) + n W(O[1])`: `ρF` is an extension of `O[1]^{⊕n}` by `O(1)` in `ℬ'`
  (`lem:g3-objects`(c)), and `W` is additive. -/
  W_cls : M.W (M.rho F) = (⟨12, 1⟩ : ℂ) + (o.n : ℂ) * I
  /-- For `F = O(−1)[3]`: `λF = Λ[2]` is `σ_𝒯`-semistable (`prop:g3-semistable`, by the
  semistability of `ι^!O` from `lem:g3-tilt` and the class enumeration, the duality `𝖣`, and the
  orbit theorem FP Thm. 3.2, Cor. 4.3). -/
  Lam_semistable : o = .Om1 → LamSemistable M F
  /-- For `F = O(−1)[3]`, (ii) `Hom(𝒜_𝒯, F) = 0`, as `ι^!O(−1) = 0` (`lem:g3-objects`(b)). -/
  homT_Om1 : o = .Om1 → ∀ X, M.InT X → M.HomZero X F
  /-- The nonzero proper quotients of `ρF` in `ℬ'` are `O[1]^{⊕j}`, `j ≥ 1`, with `W = j·i`
  (`lem:g3-objects`(c)). -/
  rho_quot : ∀ G Q, M.Ses G (M.rho F) Q → M.InB G → M.InB Q → G ≠ M.zero → Q ≠ M.zero →
    ∃ j : ℝ, 0 < j ∧ M.W Q = ⟨0, j⟩

/-- **The inputs of `thm:G3-holds`** for `F = O_y` or `O(−1)[3]`: the parameter range, the cited
inputs (`G3Cited`) and the follow-on paper's own unformalized steps (`G3Own`). -/
structure G3Inputs (M : GluedGeometric.TwoBlock) (F : M.Obj) (x : ℝ) (o : Obj3) : Prop where
  /-- The parameter range `1/36 < x = α² < 1/4`. -/
  x_lo : 1 / 36 < x
  x_hi : x < 1 / 4
  cited : G3Cited M F o
  own : G3Own M F x o

namespace G3Inputs

variable {M : GluedGeometric.TwoBlock} {F : M.Obj} {x : ℝ} {o : Obj3}

theorem V_lam (H : G3Inputs M F x o) : M.V (M.lam F) = ⟨kappa x, (o.m : ℝ) / 2⟩ := by
  rw [H.own.V_cls, Obj3.V_lamCls]

theorem W_rho (H : G3Inputs M F x o) : M.W (M.rho F) = ⟨12, (o.n : ℝ) + 1⟩ := by
  rw [H.own.W_cls]; apply Complex.ext <;> simp; ring

theorem lam_semistable (H : G3Inputs M F x o) : LamSemistable M F := by
  cases o
  · exact H.cited.Ky_semistable rfl
  · exact H.own.Lam_semistable rfl

theorem homT (H : G3Inputs M F x o) : ∀ X, M.InT X → M.HomZero X F := by
  cases o
  · exact H.cited.homT_Oy rfl
  · exact H.own.homT_Om1 rfl

/-- **The hypotheses of `lem:glued-geometric` hold**, with `φ_T = arg V(λF)/π` and
`φ_N = arg W(ρF)/π`.

Follow-on paper: thm:G3-holds -/
theorem hyp (H : G3Inputs M F x o) :
    M.Hyp F ((M.V (M.lam F)).arg / Real.pi) ((M.W (M.rho F)).arg / Real.pi) := by
  have hπ := Real.pi_pos
  have hκ := kappa_bounds H.x_lo H.x_hi
  have hmn : ((o.m : ℝ) = 1 ∧ (o.n : ℝ) = 4) ∨ ((o.m : ℝ) = 3 ∧ (o.n : ℝ) = 5) := by
    cases o <;> simp [Obj3.m, Obj3.n]
  have hm : 0 < (o.m : ℝ) := by rcases hmn with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hn : 0 < (o.n : ℝ) + 1 := by rcases hmn with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hV : GluedGeometric.UHP (M.V (M.lam F)) := by
    rw [H.V_lam]; exact uhp_of_im_pos (by show (0 : ℝ) < (o.m : ℝ) / 2; linarith)
  have hW : GluedGeometric.UHP (M.W (M.rho F)) := by
    rw [H.W_rho]; exact uhp_of_im_pos (by show (0 : ℝ) < (o.n : ℝ) + 1; linarith)
  refine
    { memA := H.own.memA, lam_ne := H.own.lam_ne, rho_ne := H.own.rho_ne, homT := H.homT,
      homB := H.cited.homB
      lam_phase := by field_simp
      lam_semistable := fun G Q hs hG hQ hQ0 ↦ by
        rw [mul_div_cancel₀ _ hπ.ne']; exact H.lam_semistable G Q hs hG hQ hQ0
      rho_phase := by field_simp
      lt := ?_
      rho_quot := ?_ }
  · -- `φ_N < φ_T`: `Im(conj W(ρF) · V(λF)) = 6m − 𝗁(n + 1) > 0`
    apply div_lt_div_of_pos_right _ hπ
    rw [GluedGeometric.arg_lt_arg_iff hW hV, H.V_lam, H.W_rho]
    simp only [mul_im, conj_re, conj_im]
    rcases hmn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> nlinarith
  · -- (iii): `arg Z(F) < π/2 = arg(j i)`, since `Re Z(F) = 12 + 𝗁 > 0`
    intro G Q hs hG hQ hG0 hQ0
    obtain ⟨j, hj, hWQ⟩ := H.own.rho_quot G Q hs hG hQ hG0 hQ0
    have hZ : M.Z F = ⟨kappa x + 12, (o.m : ℝ) / 2 + ((o.n : ℝ) + 1)⟩ := by
      simp only [GluedGeometric.TwoBlock.Z, H.V_lam, H.W_rho]
      apply Complex.ext <;> simp
    rw [hWQ, hZ, GluedGeometric.arg_lt_arg_iff
      (uhp_of_im_pos (by show (0 : ℝ) < (o.m : ℝ) / 2 + ((o.n : ℝ) + 1); positivity))
      (uhp_of_im_pos (by simpa using hj))]
    simp only [mul_im, conj_re, conj_im]
    nlinarith

/-- **`F` is stable in the glued heart** (`O_y`, resp. `O(−1)[3]`): this is
`lem:glued-geometric` (`GluedGeometric.TwoBlock.glued_geometric`) applied to `G3Inputs.hyp`.

Follow-on paper: thm:G3-holds -/
theorem stable (H : G3Inputs M F x o) : M.Stable F :=
  GluedGeometric.TwoBlock.glued_geometric H.hyp

/-- **`0 < ψ < φ'_T < 1/2`** for `F = O(−1)[3]`, with `ψ = φ_{σ_Y}(F)` and `φ'_T` the phase of
`λF = Λ[2]` (the first input of `natural_windows`); likewise `0 < φ(O_y) < φ_T < 1/2`.

Follow-on paper: cor:threefold-natural -/
theorem phase_bounds (H : G3Inputs M F x o) :
    0 < (M.Z F).arg ∧ (M.Z F).arg < (M.V (M.lam F)).arg ∧
      (M.V (M.lam F)).arg < Real.pi / 2 := by
  have hκ := kappa_bounds H.x_lo H.x_hi
  have hm : 0 < (o.m : ℝ) := by cases o <;> simp [Obj3.m]
  have hb := GluedGeometric.TwoBlock.phase_between H.hyp
  have hπ := Real.pi_pos
  have hc : Real.pi * ((M.V (M.lam F)).arg / Real.pi) = (M.V (M.lam F)).arg := by field_simp
  rw [hc] at hb
  have hZ : M.Z F = ⟨kappa x + 12, (o.m : ℝ) / 2 + ((o.n : ℝ) + 1)⟩ := by
    simp only [GluedGeometric.TwoBlock.Z, H.V_lam, H.W_rho]
    apply Complex.ext <;> simp
  refine ⟨?_, hb.2, ?_⟩
  · rw [hZ]; exact GluedGeometric.UHP.arg_pos
      (Or.inl (by show (0 : ℝ) < (o.m : ℝ) / 2 + ((o.n : ℝ) + 1); positivity))
  · rw [H.V_lam]; exact arg_lt_pi_div_two_of_re_pos (by show (0 : ℝ) < kappa x; linarith)
      (by show (0 : ℝ) < (o.m : ℝ) / 2; linarith)

end G3Inputs

end K3Atoms.G3Holds
