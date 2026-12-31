/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# General centres: the formal monodromy of the block of the centre for a cubic surface

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": Lemma
`gc:lem:formal-monodromy` and the case that the lattice argument after Proposition `gc:prop:dp3`
leaves open (a cubic surface as centre, `X̃ = Bl_S X`, `S = X ∩ ℙ³`): no decomposition that is
spectral in the sense of the general-centres section is a mutation of the refinement of Orlov's
decomposition by a full exceptional collection of `D^b(S)`, whichever eigenvalue the image of
`π^*A_X` carries; beyond arXiv:2608.12191.

The argument has an analytic part (not formalized): for a decomposition spectral at `(𝐭, θ)`, the
Euler form on the classes carrying an eigenvalue `u` and the formal monodromy `T_u` of the regular
part of the block of `u` satisfy `χ(β, α) = χ(T_u α, β)`; so `T_u = 1` when the components
carrying `u` are exceptional objects or copies of `A_X`, whose Euler forms are symmetric. The
exact parts are checked here.

## Main results

* `eq_one_of_transpose_eq`: if `G` is invertible and symmetric and `Gᵀ = Mᵀ G`, then `M = 1`
  (a symmetric Euler form on a sector forces trivial formal monodromy);
* `Nv`, `Nv_eq_mulVec`: the operator `N = c₁⋆ − u` at the eigenvalue `u` of the centre on the eight
  ambient classes `1, H, η, H², Hη, H³, H²η, H⁴` of `Bl_S X` (in the frame where that eigenvalue is
  `−1`), with `c₁⋆` the matrix `Amb s` computed from the `J`-function (the computation of `c₁⋆` is
  not formalized);
* `ker_Nv`: for `s ≠ 0`, `432s + 1 ≠ 0`, the kernel of `N` is spanned by
  `κ = (0, 0, 0, 0, −6s, −1, 1, 1)` (the paper's `r`);
* `indicial_identity`: the row vectors `ℓ = (−1, 0, 1, 6s, 0, 0, 0, 0)` and
  `a = (0, −ρ, ρ + 1, 0, ρ, 15ρs, −6s(ρ + 1), 0)` satisfy `ℓ N = 0`, `a N = ℓ(ρ + 1 + μ)` and
  `a(ρ + μ)κ = −3s(3ρ + 1)(3ρ + 2)`, `μ = diag(−2, −1, −1, 0, 0, 1, 1, 2)` (`a` is the paper's `b`);
* `leading_eq_zero`: if `N v₀ = 0`, `N v₁ = (ρ + μ) v₀`, `N v₂ = (ρ + 1 + μ) v₁` (the first three
  equations for a formal solution `e^{−u/z} z^ρ (v₀ + v₁ z + v₂ z² + ⋯)` of
  `dY/dz = (z⁻² c₁⋆ − z⁻¹ μ) Y`) and `(3ρ + 1)(3ρ + 2) ≠ 0`, then `v₀ = 0`;
  `leading_eq_zero_int`: in particular for every integer `ρ`: no exponent of the block of the
  centre is an integer (with an induction on the leading index, not formalized);
* `gramB8`, `serreB8`, `serreB8_cube`: on the `W(E₆)`-invariant classes of
  `B₈ = O_S^⊥ ⊂ D^b(S)` the Euler form is `[[−1, 0], [3, −3]]`, and the operator `M` with
  `Gᵀ = Mᵀ G` satisfies `M² + M + 1 = 0`, `M ≠ 1`: its eigenvalues are the primitive cube roots of
  unity, those of the formal monodromy of the block of the centre, so the expected thick component
  `Φ(B₈)` passes the test of `gc:lem:formal-monodromy`.
-/

@[expose] public section

namespace K3Atoms.GeneralCentres.FormalMonodromy

open Matrix

/-- **A symmetric form forces trivial monodromy:** if `G` is invertible, `Gᵀ = G` and
`Gᵀ = Mᵀ G` (that is, `χ(β, α) = χ(Mα, β)` for `χ(x, y) = xᵀ G y`), then `M = 1`.

Follow-on paper: `gc:lem:formal-monodromy` -/
theorem eq_one_of_transpose_eq {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    (G M : Matrix n n K) (hG : IsUnit G.det) (hsym : Gᵀ = G) (hrel : Gᵀ = Mᵀ * G) : M = 1 := by
  have h1 : Mᵀ * G = 1 * G := by rw [← hrel, hsym, Matrix.one_mul]
  have h2 : Mᵀ = 1 := by
    have h3 := congrArg (· * G⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.one_mul] at h3
    exact h3
  have := congrArg Matrix.transpose h2
  simpa using this

variable {K : Type*} [Field K] [CharZero K]

/-- The matrix of `c₁⋆` on the ambient classes `1, H, η, H², Hη, H³, H²η, H⁴` of `Bl_S X`
(columns: `c₁ ⋆ bⱼ`), Novikov variable `1` for the fibre line and `s` for the other generator, in
the frame of the `J`-function (the eigenvalue of the centre is `−1`, that of the atom `0`). -/
def Amb (s : K) : Matrix (Fin 8) (Fin 8) K :=
  !![0, 12*s, 0, 18*s, 18*s, 72*s ^ 2, 0, 180*s ^ 2;
     2, 0, 1, 30*s, 0, 45*s, 45*s, 0;
     1, 0, -1, 12*s, 12*s, 0, 0, 72*s ^ 2;
     0, 2, 0, 0, 1, 12*s, 0, 18*s;
     0, 1, 2, 0, -1, 30*s, 30*s, 0;
     0, 0, 0, 2, 0, 0, 1, 0;
     0, 0, 0, 1, 2, 0, -1, 12*s;
     0, 0, 0, 0, 0, 3, 2, 0]

/-- The grading `μ = deg/2 − 2` on the basis, as a vector of diagonal entries. -/
def muv : Fin 8 → K := ![-2, -1, -1, 0, 0, 1, 1, 2]

/-- `N v = (c₁⋆ + 1) v`, written out. -/
def Nv (s : K) (v : Fin 8 → K) : Fin 8 → K :=
  ![v 0 + 12*s * v 1 + 18*s * v 3 + 18*s * v 4 + 72*s ^ 2 * v 5 + 180*s ^ 2 * v 7,
    2 * v 0 + v 1 + v 2 + 30*s * v 3 + 45*s * v 5 + 45*s * v 6,
    v 0 + 12*s * v 3 + 12*s * v 4 + 72*s ^ 2 * v 7,
    2 * v 1 + v 3 + v 4 + 12*s * v 5 + 18*s * v 7,
    v 1 + 2 * v 2 + 30*s * v 5 + 30*s * v 6,
    2 * v 3 + v 5 + v 6,
    v 3 + 2 * v 4 + 12*s * v 7,
    3 * v 5 + 2 * v 6 + v 7]

omit [CharZero K] in
/-- `Nv` is `(Amb s + 1) *ᵥ v`. -/
theorem Nv_eq_mulVec (s : K) (v : Fin 8 → K) : Nv s v = (Amb s + 1) *ᵥ v := by
  funext i
  fin_cases i <;>
    simp [Nv, Amb, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

/-- The kernel vector `κ`. -/
def kappa (s : K) : Fin 8 → K := ![0, 0, 0, 0, -6*s, -1, 1, 1]

/-- **The kernel of `N` is spanned by `κ`** for `s ≠ 0`, `432s + 1 ≠ 0` (an explicit partial
inverse `Q` with `Q N = 6s(432s + 1)(1 − κ e₈ᵀ)` gives the coefficients).

Follow-on paper: `gc:prop:dp3`(3) -/
theorem ker_Nv {s : K} (hs : s ≠ 0) (hs' : 432 * s + 1 ≠ 0) {v : Fin 8 → K}
    (hv : Nv s v = 0) : v = v 7 • kappa s := by
  have e : ∀ i, Nv s v i = 0 := fun i => by rw [hv]; rfl
  have h0 := e 0; have h1 := e 1; have h2 := e 2; have h3 := e 3
  have h4 := e 4; have h5 := e 5; have h6 := e 6; have h7 := e 7
  simp only [Nv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3 h4 h5 h6 h7
  have hc : 6 * s * (432 * s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs) hs'
  have k0 : 6 * s * (432 * s + 1) * (v 0 - v 7 * 0) = 0 := by
    linear_combination (-12*s) * h0 + (288*s ^ 2) * h1 + (2016*s ^ 2 + 18*s) * h2 +
      (-144*s ^ 2) * h4 + (-10368*s ^ 3) * h5 + (-12096*s ^ 3) * h6 + (864*s ^ 3) * h7
  have c0 := (mul_eq_zero.mp k0).resolve_left hc
  have k1 : 6 * s * (432 * s + 1) * (v 1 - v 7 * 0) = 0 := by
    linear_combination (168*s) * h0 + (1152*s ^ 2 + 12*s) * h1 + (-2304*s ^ 2 - 192*s) * h2 +
      (-576*s ^ 2 - 6*s) * h4 + (-10368*s ^ 3 - 360*s ^ 2) * h5 +
      (13824*s ^ 3 - 360*s ^ 2) * h6 + (-12096*s ^ 3) * h7
  have c1 := (mul_eq_zero.mp k1).resolve_left hc
  have k2 : 6 * s * (432 * s + 1) * (v 2 - v 7 * 0) = 0 := by
    linear_combination (-24*s) * h0 + (-2016*s ^ 2 - 6*s) * h1 + (4032*s ^ 2 + 36*s) * h2 +
      (2304*s ^ 2 + 6*s) * h4 + (18144*s ^ 3 + 90*s ^ 2) * h5 + (-24192*s ^ 3) * h6 +
      (1728*s ^ 3) * h7
  have c2 := (mul_eq_zero.mp k2).resolve_left hc
  have k3 : 6 * s * (432 * s + 1) * (v 3 - v 7 * 0) = 0 := by
    linear_combination (2) * h0 + (-48*s) * h1 + (96*s - 2) * h2 + (24*s) * h4 +
      (1728*s ^ 2) * h5 + (-576*s ^ 2 - 6*s) * h6 + (-144*s ^ 2) * h7
  have c3 := (mul_eq_zero.mp k3).resolve_left hc
  have k4 : 6 * s * (432 * s + 1) * (v 4 - v 7 * (-6*s)) = 0 := by
    linear_combination (-1) * h0 + (24*s) * h1 + (1 - 48*s) * h2 + (-12*s) * h4 +
      (-864*s ^ 2) * h5 + (1584*s ^ 2 + 6*s) * h6 + (72*s ^ 2) * h7
  have c4 := (mul_eq_zero.mp k4).resolve_left hc
  have k5 : 6 * s * (432 * s + 1) * (v 5 - v 7 * (-1)) = 0 := by
    linear_combination (8) * h0 + (-192*s) * h1 + (384*s - 8) * h2 + (96*s) * h4 +
      (1728*s ^ 2 - 12*s) * h5 + (-2304*s ^ 2 - 24*s) * h6 + (2016*s ^ 2 + 6*s) * h7
  have c5 := (mul_eq_zero.mp k5).resolve_left hc
  have k6 : 6 * s * (432 * s + 1) * (v 6 - v 7 * 1) = 0 := by
    linear_combination (-12) * h0 + (288*s) * h1 + (12 - 576*s) * h2 + (-144*s) * h4 +
      (-2592*s ^ 2 + 18*s) * h5 + (3456*s ^ 2 + 36*s) * h6 + (-1728*s ^ 2 - 6*s) * h7
  have c6 := (mul_eq_zero.mp k6).resolve_left hc
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, kappa] <;> simp <;>
    first
    | linear_combination c0 | linear_combination c1 | linear_combination c2
    | linear_combination c3 | linear_combination c4 | linear_combination c5
    | linear_combination c6

/-- The left kernel vector `ℓ` (scaled by `6s`). -/
def ellv (s : K) : Fin 8 → K := ![-1, 0, 1, 6*s, 0, 0, 0, 0]

/-- The row vector `a` with `a N = ℓ(ρ + 1 + μ)`. -/
def av (s ρ : K) : Fin 8 → K := ![0, -ρ, ρ + 1, 0, ρ, 15*ρ*s, -6*s*(ρ + 1), 0]

omit [CharZero K] in
/-- **The indicial identities:** `N κ = 0`, `ℓ N = 0`, `ℓ κ = 0`, `ℓ μ κ = 0` (the block is
regular singular after the twist by `e^{−u/z}`: the shearing criterion), `a N = ℓ(ρ + 1 + μ)`,
and `a(ρ + μ)κ = −3s(3ρ + 1)(3ρ + 2)`.

Follow-on paper: `gc:prop:dp3`(3) -/
theorem indicial_identity (s ρ : K) :
    Nv s (kappa s) = 0 ∧
    (∀ v : Fin 8 → K, ∑ i, ellv s i * Nv s v i = 0) ∧
    ∑ i, ellv s i * kappa s i = 0 ∧
    ∑ i, ellv s i * (muv i * kappa s i) = 0 ∧
    (∀ v : Fin 8 → K, ∑ i, av s ρ i * Nv s v i = ∑ i, ellv s i * ((ρ + 1 + muv i) * v i)) ∧
    ∑ i, av s ρ i * ((ρ + muv i) * kappa s i) = -3 * s * (3 * ρ + 1) * (3 * ρ + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [Nv, kappa] <;> ring
  · intro v; simp [Fin.sum_univ_succ, ellv, Nv]; ring
  · simp [Fin.sum_univ_succ, ellv, kappa]
  · simp [Fin.sum_univ_succ, ellv, kappa, muv]
  · intro v; simp [Fin.sum_univ_succ, ellv, av, Nv, muv]; ring
  · simp [Fin.sum_univ_succ, av, kappa, muv]; ring

/-- **No formal solution with a leading coefficient off the two exponents:** if
`N v₀ = 0`, `N v₁ = (ρ + μ) v₀`, `N v₂ = (ρ + 1 + μ) v₁`, `s ≠ 0`, `432s + 1 ≠ 0` and
`(3ρ + 1)(3ρ + 2) ≠ 0`, then `v₀ = 0`. These are the coefficients of `z^{ρ−2}, z^{ρ−1}, z^ρ` in
`dY/dz = (z⁻² c₁⋆ − z⁻¹ μ) Y` for `Y = e^{z⁻¹} z^ρ (v₀ + v₁ z + v₂ z² + ⋯)`.

Follow-on paper: `gc:prop:dp3`(3) -/
theorem leading_eq_zero {s ρ : K} (hs : s ≠ 0) (hs' : 432 * s + 1 ≠ 0)
    (hρ : (3 * ρ + 1) * (3 * ρ + 2) ≠ 0) {v₀ v₁ v₂ : Fin 8 → K} (h0 : Nv s v₀ = 0)
    (h1 : Nv s v₁ = fun i => (ρ + muv i) * v₀ i)
    (h2 : Nv s v₂ = fun i => (ρ + 1 + muv i) * v₁ i) : v₀ = 0 := by
  obtain ⟨-, hl, -, -, ha, hind⟩ := indicial_identity (K := K) s ρ
  have hk := ker_Nv hs hs' h0
  -- ℓ N v₂ = 0 gives ℓ (ρ + 1 + μ) v₁ = 0; then a N v₁ = ℓ (ρ + 1 + μ) v₁ = 0
  have e2 : ∑ i, ellv s i * ((ρ + 1 + muv i) * v₁ i) = 0 := by
    have := hl v₂; rw [h2] at this; simpa using this
  have e1 : ∑ i, av s ρ i * ((ρ + muv i) * v₀ i) = 0 := by
    have := ha v₁; rw [h1, e2] at this; simpa using this
  have e0 : v₀ 7 * (-3 * s * (3 * ρ + 1) * (3 * ρ + 2)) = 0 := by
    rw [← hind, Finset.mul_sum]
    rw [← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hki : v₀ i = v₀ 7 * kappa s i := by
      conv_lhs => rw [hk]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [hki]
    ring
  have hc : -3 * s * (3 * ρ + 1) * (3 * ρ + 2) ≠ 0 := by
    have : -3 * s * (3 * ρ + 1) * (3 * ρ + 2) = (-3 * s) * ((3 * ρ + 1) * (3 * ρ + 2)) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) hs) hρ
  have h7 : v₀ 7 = 0 := (mul_eq_zero.mp e0).resolve_right hc
  rw [hk, h7, zero_smul]

/-- **No integer exponent:** for every integer `ρ`, `(3ρ + 1)(3ρ + 2) ≠ 0`, so a formal
solution `e^{z⁻¹} z^ρ (v₀ + v₁ z + ⋯)` with `ρ ∈ ℤ` has `v₀ = 0`; by induction on the leading
index, the block of the centre has no nonzero formal solution without logarithms and with integer
exponent, and its formal monodromy is not the identity (this induction is not formalized).

Follow-on paper: `gc:prop:dp3`(3) -/
theorem leading_eq_zero_int {s : K} (hs : s ≠ 0) (hs' : 432 * s + 1 ≠ 0) (m : ℤ)
    {v₀ v₁ v₂ : Fin 8 → K} (h0 : Nv s v₀ = 0)
    (h1 : Nv s v₁ = fun i => ((m : K) + muv i) * v₀ i)
    (h2 : Nv s v₂ = fun i => ((m : K) + 1 + muv i) * v₁ i) : v₀ = 0 := by
  refine leading_eq_zero hs hs' ?_ h0 h1 h2
  have a : (3 * (m : K) + 1) ≠ 0 := by
    have : (3 * m + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have b : (3 * (m : K) + 2) ≠ 0 := by
    have : (3 * m + 2 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  exact mul_ne_zero a b

/-- The Euler form of the cubic surface on classes `(r, mK, ch₂)` (`K² = 3`, `χ(O_S) = 1`):
`χ(E, F) = r_E r_F + r_E f₂ + r_F e₂ − c_E·c_F + (r_E c_F − r_F c_E)·(−K/2)`. -/
def chiS (E F : ℚ × ℚ × ℚ) : ℚ :=
  E.1 * F.1 + E.1 * F.2.2 + F.1 * E.2.2 - 3 * E.2.1 * F.2.1 - 3 / 2 * (E.1 * F.2.1 - F.1 * E.2.1)

/-- **`B₈ = O_S^⊥`:** the classes `a = [O] − [pt] = (1, 0, −1)` and
`b = [O(K)] − [O] = (0, K, 3/2)` lie in `O_S^⊥`, and their Gram matrix is `[[−1, 0], [3, −3]]`.

Follow-on paper: `gc:prop:dp3` (the formal-monodromy test after the proof) -/
theorem gramB8 :
    chiS (1, 0, 0) (1, 0, -1) = 0 ∧ chiS (1, 0, 0) (0, 1, 3 / 2) = 0 ∧
    chiS (1, 0, -1) (1, 0, -1) = -1 ∧ chiS (1, 0, -1) (0, 1, 3 / 2) = 0 ∧
    chiS (0, 1, 3 / 2) (1, 0, -1) = 3 ∧ chiS (0, 1, 3 / 2) (0, 1, 3 / 2) = -3 := by
  simp only [chiS]; norm_num

/-- **The Serre-type operator of `B₈` on the invariant classes:** for `G = [[−1, 0], [3, −3]]` and
`M = [[−2, 3], [−1, 1]]`, `Gᵀ = Mᵀ G`.

Follow-on paper: `gc:prop:dp3` (the formal-monodromy test after the proof) -/
theorem serreB8 :
    (!![(-1 : ℚ), 0; 3, -3])ᵀ = (!![(-2 : ℚ), 3; -1, 1])ᵀ * !![(-1 : ℚ), 0; 3, -3] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- **`M² + M + 1 = 0` and `M ≠ 1`:** the eigenvalues of `M` are the primitive cube roots of
unity, `e^{2πiρ}` for `ρ = −1/3, −2/3`.

Follow-on paper: `gc:prop:dp3` (the formal-monodromy test after the proof) -/
theorem serreB8_cube :
    (!![(-2 : ℚ), 3; -1, 1]) ^ 2 + !![(-2 : ℚ), 3; -1, 1] + 1 = 0 ∧
      (!![(-2 : ℚ), 3; -1, 1]) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq] <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this

end K3Atoms.GeneralCentres.FormalMonodromy
