/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Certified real-root counts of integer polynomials

A small kernel-checked root-isolation tool for the event polynomials of the blow-ups of the
follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up": the threshold and event
polynomials of the root-geometry lemmas of the line and plane blow-ups (`lem:bll-rootgeom`,
`lem:blpl-rootgeom`) have degrees up to `186`, too large for `norm_num` sign arguments, but their
root counts on an interval follow from finitely many integer computations, checked here by
`decide +kernel`.

A polynomial is a coefficient list `p : List ℤ`, constant term first; `ev p x` is its value.

* **No root on `[a, b]`** (`pos_of_posCert`): with `a = A/D`, `b = (A + H)/D`, put
  `S(y) = Dⁿ p((A + Hy)/D) ∈ ℤ[y]` (`shiftD`) and `q(t) = (1 + t)^{deg S} S(1/(1 + t))`, the
  Taylor shift by `1` of the reversed list. If `S(0) > 0` and all coefficients of `q` are
  positive, then `p > 0` on `[a, b]` (Vincent–Collins–Akritas, the case of no sign change).
* **One root in `(a, b)`** (`existsUnique_of_oneCert`): `p(a)p(b) < 0` and `p'` has no root on
  `[a, b]` (by the previous test), so `p` is strictly monotone there.
* **Counting** (`encard_of_segCheck`): a list of breakpoints `b₀ < b₁ < ⋯ < b_m` over a common
  denominator `D` and one tag per segment (`true`: one root, `false`: none) gives the number of
  roots in `(b₀/D, b_m/D]`, as `Set.encard`.

## References

* [Collins–Akritas, *Polynomial real root isolation using Descartes' rule of signs*, 1976]
-/

@[expose] public section

namespace K3Atoms.PolyRootCert

/-! ### Coefficient lists -/

/-- The value of the coefficient list `p` (constant term first) at `x`. -/
def ev {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | c :: l, x => (c : R) + x * ev l x

/-- Sum of coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

/-- `c · p`. -/
def smulL (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- `(a + bt) · p`. -/
def mulLin (a b : ℤ) (l : List ℤ) : List ℤ := addL (smulL a l) (0 :: smulL b l)

/-- `c^n` by recursion on `n` (kept separate from the monoid power `NPow.npow` for kernel
evaluation). -/
def ipow (c : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => ipow c n * c

/-- `S(y) = D^{deg p} p((A + Hy)/D)` (Horner). -/
def shiftD (A H D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => addL [c * ipow D l.length] (mulLin A H (shiftD A H D l))

/-- The formal derivative. -/
def derivL : List ℤ → List ℤ
  | [] => []
  | _ :: l => addL l (0 :: derivL l)

/-- `−p`. -/
def negL (l : List ℤ) : List ℤ := l.map (- ·)

/-- All coefficients positive (and the list nonempty). -/
def allPos (l : List ℤ) : Bool := !l.isEmpty && l.all (fun c ↦ decide (0 < c))

/-- The certificate for `p > 0` on `[A/D, (A + H)/D]`. -/
def posCert (p : List ℤ) (A H D : ℤ) : Bool :=
  decide (0 < (shiftD A H D p).headD 0) && allPos (shiftD 1 1 1 (shiftD A H D p).reverse)

/-- The certificate for "`p` has no root on `[A/D, (A + H)/D]`". -/
def noCert (p : List ℤ) (A H D : ℤ) : Bool := posCert p A H D || posCert (negL p) A H D

/-- The certificate for "`p` has exactly one root in `(A/D, (A + H)/D)`": a sign change at the
end points and no root of `p'` on the closed interval. -/
def oneCert (p : List ℤ) (A H D : ℤ) : Bool :=
  decide ((shiftD A H D p).headD 0 * (shiftD A H D p).sum < 0) && noCert (derivL p) A H D

/-- Segments `[bᵢ/D, bᵢ₊₁/D]` with tags (`true`: one root inside, `false`: no root). -/
def segCheck (p : List ℤ) (D : ℤ) : List ℤ → List Bool → Bool
  | [_], [] => true
  | b₀ :: b₁ :: bs, t :: ts =>
      decide (b₀ < b₁) && (if t then oneCert p b₀ (b₁ - b₀) D else noCert p b₀ (b₁ - b₀) D) &&
        segCheck p D (b₁ :: bs) ts
  | _, _ => false

/-! ### Evaluation lemmas -/

section Eval

variable {R : Type*} [CommRing R]

@[simp] theorem ev_nil (x : R) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (c : ℤ) (l : List ℤ) (x : R) : ev (c :: l) x = c + x * ev l x := rfl

theorem ev_addL (p q : List ℤ) (x : R) : ev (addL p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL]
    | cons b q => simp only [addL, ev_cons, ih, Int.cast_add]; ring

theorem ev_smulL (c : ℤ) (l : List ℤ) (x : R) : ev (smulL c l) x = c * ev l x := by
  induction l with
  | nil => simp [smulL]
  | cons a l ih =>
    simp only [smulL, List.map_cons, ev_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

theorem ev_mulLin (a b : ℤ) (l : List ℤ) (x : R) :
    ev (mulLin a b l) x = (a + b * x) * ev l x := by
  simp only [mulLin, ev_addL, ev_smulL, ev_cons, Int.cast_zero]; ring

theorem ev_negL (l : List ℤ) (x : R) : ev (negL l) x = -ev l x := by
  induction l with
  | nil => simp [negL]
  | cons a l ih =>
    simp only [negL, List.map_cons, ev_cons, Int.cast_neg] at ih ⊢
    rw [ih]; ring

theorem ipow_eq (c : ℤ) (n : ℕ) : ipow c n = c ^ n := by
  induction n with
  | zero => simp [ipow]
  | succ n ih => simp [ipow, ih, pow_succ]

theorem ev_zero (l : List ℤ) : ev l (0 : R) = l.headD 0 := by
  cases l <;> simp

theorem ev_one (l : List ℤ) : ev l (1 : R) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem ev_append (l₁ l₂ : List ℤ) (x : R) :
    ev (l₁ ++ l₂) x = ev l₁ x + x ^ l₁.length * ev l₂ x := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, ev_cons, ih, List.length_cons]; ring

theorem ev_shiftD {K : Type*} [Field K] (A H D : ℤ) (hD : (D : K) ≠ 0) (l : List ℤ) (y : K) :
    ev (shiftD A H D l) y = (D : K) ^ (l.length - 1) * ev l ((A + H * y) / D) := by
  induction l with
  | nil => simp [shiftD]
  | cons c l ih =>
    simp only [shiftD, ev_addL, ev_mulLin, ih, ev_cons, ev_nil, ipow_eq, Int.cast_mul,
      Int.cast_pow, List.length_cons, Nat.add_sub_cancel]
    rcases l with _ | ⟨d, l⟩
    · simp
    · simp only [List.length_cons, Nat.add_sub_cancel]
      field_simp
      ring

theorem ev_reverse {K : Type*} [Field K] (l : List ℤ) {y : K} (hy : y ≠ 0) :
    ev l.reverse y = y ^ (l.length - 1) * ev l y⁻¹ := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.reverse_cons, ev_append, ih, List.length_reverse]
    rcases l with _ | ⟨d, l⟩
    · simp
    · simp only [List.length_cons, Nat.add_sub_cancel, ev_cons, ev_nil]
      field_simp
      ring

theorem hasDerivAt_ev (l : List ℤ) (x : ℝ) : HasDerivAt (fun t ↦ ev l t) (ev (derivL l) x) x := by
  induction l with
  | nil => simpa [derivL] using hasDerivAt_const x (0 : ℝ)
  | cons c l ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    simp only [derivL, ev_addL, ev_cons, Int.cast_zero, zero_add]
    convert h using 1
    · ext t; simp
    · simp

theorem continuous_ev (l : List ℤ) : Continuous (fun t : ℝ ↦ ev l t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_ev l x).continuousAt

end Eval

/-! ### The certificates -/

theorem allPos_iff (l : List ℤ) : allPos l = true ↔ l ≠ [] ∧ ∀ c ∈ l, 0 < c := by
  simp [allPos]

theorem ev_nonneg_of_pos {l : List ℤ} (h : ∀ c ∈ l, 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ev l t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ha : (0 : ℝ) < a := by exact_mod_cast h.1
    have := ih h.2
    simp only [ev_cons]; positivity

theorem ev_pos_of_allPos {l : List ℤ} (h : allPos l = true) {t : ℝ} (ht : 0 ≤ t) :
    0 < ev l t := by
  rw [allPos_iff] at h
  obtain ⟨hne, h⟩ := h
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.mem_cons, forall_eq_or_imp] at h
  have ha : (0 : ℝ) < a := by exact_mod_cast h.1
  have := ev_nonneg_of_pos h.2 ht
  simp only [ev_cons]; positivity

/-- **The no-sign-change test:** `posCert p A H D` implies `p > 0` on `[A/D, (A + H)/D]`. -/
theorem pos_of_posCert {p : List ℤ} {A H D : ℤ} (hc : posCert p A H D = true) (hD : 0 < D)
    (hH : 0 < H) {x : ℝ} (hx₁ : (A : ℝ) / D ≤ x) (hx₂ : x ≤ ((A + H : ℤ) : ℝ) / D) :
    0 < ev p x := by
  simp only [posCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h0, hq⟩ := hc
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  set S := shiftD A H D p with hS
  set y : ℝ := (D * x - A) / H with hy
  have hy0 : 0 ≤ y := by
    rw [hy]; apply div_nonneg _ hH'.le
    rw [div_le_iff₀ hD'] at hx₁; linarith
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hH']
    push_cast at hx₂
    rw [le_div_iff₀ hD'] at hx₂; linarith
  have hxy : ((A : ℝ) + H * y) / D = x := by
    rw [hy]; field_simp; ring
  have hev : ev S y = (D : ℝ) ^ (p.length - 1) * ev p x := by
    rw [hS, ev_shiftD A H D hD'.ne' p y, hxy]
  have hSy : 0 < ev S y := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h, ev_zero]; exact_mod_cast h0
    · set t : ℝ := y⁻¹ - 1 with ht
      have ht0 : 0 ≤ t := by rw [ht, sub_nonneg]; exact one_le_inv₀ h |>.mpr hy1
      have hq' := ev_pos_of_allPos hq ht0
      have h1t : (1 : ℝ) + 1 * t ≠ 0 := by linarith
      rw [ev_shiftD 1 1 1 (by norm_num) _ t] at hq'
      simp only [Int.cast_one, one_pow, div_one, one_mul] at hq'
      have h1t' : 1 + t = y⁻¹ := by rw [ht]; ring
      rw [h1t', ev_reverse S (inv_ne_zero h.ne'), inv_inv] at hq'
      exact pos_of_mul_pos_right hq' (pow_nonneg (inv_nonneg.mpr hy0) _)
  rw [hev] at hSy
  exact pos_of_mul_pos_right hSy (pow_nonneg hD'.le _)

/-- **No root:** `noCert p A H D` implies `p ≠ 0` on `[A/D, (A + H)/D]`. -/
theorem ne_zero_of_noCert {p : List ℤ} {A H D : ℤ} (hc : noCert p A H D = true) (hD : 0 < D)
    (hH : 0 < H) {x : ℝ} (hx₁ : (A : ℝ) / D ≤ x) (hx₂ : x ≤ ((A + H : ℤ) : ℝ) / D) :
    ev p x ≠ 0 := by
  simp only [noCert, Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact (pos_of_posCert h hD hH hx₁ hx₂).ne'
  · have := pos_of_posCert h hD hH hx₁ hx₂
    rw [ev_negL] at this; linarith

/-- The two end values in terms of `S = shiftD A H D p`. -/
theorem ev_ends {p : List ℤ} {A H D : ℤ} (hD : 0 < D) :
    ((shiftD A H D p).headD 0 : ℝ) = (D : ℝ) ^ (p.length - 1) * ev p ((A : ℝ) / D) ∧
      ((shiftD A H D p).sum : ℝ) = (D : ℝ) ^ (p.length - 1) * ev p (((A + H : ℤ) : ℝ) / D) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · rw [← ev_zero (R := ℝ), ev_shiftD A H D hD' p 0]; simp
  · rw [← ev_one (R := ℝ), ev_shiftD A H D hD' p 1]; push_cast; ring_nf

/-- **One root:** `oneCert p A H D` implies that `p` has exactly one root in
`(A/D, (A + H)/D)`, and none at the end points. -/
theorem existsUnique_of_oneCert {p : List ℤ} {A H D : ℤ} (hc : oneCert p A H D = true)
    (hD : 0 < D) (hH : 0 < H) :
    (∃! x : ℝ, (A : ℝ) / D < x ∧ x < ((A + H : ℤ) : ℝ) / D ∧ ev p x = 0) ∧
      ev p ((A : ℝ) / D) ≠ 0 ∧ ev p (((A + H : ℤ) : ℝ) / D) ≠ 0 := by
  simp only [oneCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hd⟩ := hc
  set a : ℝ := (A : ℝ) / D
  set b : ℝ := ((A + H : ℤ) : ℝ) / D
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hab : a < b := by
    simp only [a, b]; push_cast
    exact div_lt_div_of_pos_right (by linarith [(by exact_mod_cast hH : (0 : ℝ) < H)]) hD'
  obtain ⟨h1, h2⟩ := ev_ends (p := p) (A := A) (H := H) hD
  have hsR : ((shiftD A H D p).headD 0 : ℝ) * ((shiftD A H D p).sum : ℝ) < 0 := by
    exact_mod_cast hs
  rw [h1, h2] at hsR
  have hDn : (0 : ℝ) < (D : ℝ) ^ (p.length - 1) := pow_pos hD' _
  have hprod : ev p a * ev p b < 0 := by
    have : (D : ℝ) ^ (p.length - 1) * (D : ℝ) ^ (p.length - 1) * (ev p a * ev p b) < 0 := by
      linarith [hsR]
    exact neg_of_mul_neg_right this (mul_pos hDn hDn).le
  have hfa : ev p a ≠ 0 := fun h ↦ by simp [h] at hprod
  have hfb : ev p b ≠ 0 := fun h ↦ by simp [h] at hprod
  -- the derivative has no zero on `[a, b]`, so it has constant sign
  have hder : ∀ x ∈ Set.Icc a b, ev (derivL p) x ≠ 0 := fun x hx ↦
    ne_zero_of_noCert hd hD hH hx.1 hx.2
  have hcont : ContinuousOn (fun t ↦ ev p t) (Set.Icc a b) := (continuous_ev p).continuousOn
  have hinj : Set.InjOn (fun t ↦ ev p t) (Set.Icc a b) := by
    have hconst : (∀ x ∈ Set.Icc a b, 0 < ev (derivL p) x) ∨
        (∀ x ∈ Set.Icc a b, ev (derivL p) x < 0) := by
      by_contra hne
      push Not at hne
      obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hne
      have hu'' : ev (derivL p) u < 0 := lt_of_le_of_ne hu' (hder u hu)
      have hv'' : 0 < ev (derivL p) v := lt_of_le_of_ne hv' (hder v hv).symm
      have hc' : ContinuousOn (fun t ↦ ev (derivL p) t) (Set.uIcc u v) :=
        (continuous_ev _).continuousOn
      obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hc' (Set.mem_uIcc.mpr (Or.inl ⟨hu''.le, hv''.le⟩))
      have : w ∈ Set.Icc a b := Set.uIcc_subset_Icc hu hv hw
      exact hder w this hw0
    rcases hconst with h | h
    · refine (strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx ↦ ?_).injOn
      rw [interior_Icc] at hx
      rw [(hasDerivAt_ev p x).deriv]; exact h x (Set.Ioo_subset_Icc_self hx)
    · refine (strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun x hx ↦ ?_).injOn
      rw [interior_Icc] at hx
      rw [(hasDerivAt_ev p x).deriv]; exact h x (Set.Ioo_subset_Icc_self hx)
  refine ⟨?_, hfa, hfb⟩
  have hex : ∃ x ∈ Set.Icc a b, ev p x = 0 := by
    rcases lt_or_gt_of_ne hfa with ha | ha
    · have hb : 0 < ev p b := by
        by_contra h; push Not at h; nlinarith
      exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    · have hb : ev p b < 0 := by
        by_contra h; push Not at h; nlinarith
      exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  obtain ⟨x, hx, hx0⟩ := hex
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h ↦ hfa (h ▸ hx0))
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h ↦ hfb (h ▸ hx0))
  refine ⟨x, ⟨hxa, hxb, hx0⟩, fun y ⟨hya, hyb, hy0⟩ ↦ ?_⟩
  exact hinj ⟨hya.le, hyb.le⟩ hx (hy0.trans hx0.symm)

/-- The root set of `p` in `(l, u]`. -/
def rootsIoc (p : List ℤ) (l u : ℝ) : Set ℝ := {x | l < x ∧ x ≤ u ∧ ev p x = 0}

theorem rootsIoc_union (p : List ℤ) {l m u : ℝ} (hlm : l ≤ m) (hmu : m ≤ u) :
    rootsIoc p l u = rootsIoc p l m ∪ rootsIoc p m u := by
  ext x; simp only [rootsIoc, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hx : x ≤ m
    · exact Or.inl ⟨h1, hx, h3⟩
    · exact Or.inr ⟨lt_of_not_ge hx, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2.trans hmu, h3⟩
    · exact ⟨hlm.trans_lt h1, h2, h3⟩

theorem rootsIoc_disjoint (p : List ℤ) (l m u : ℝ) :
    Disjoint (rootsIoc p l m) (rootsIoc p m u) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, h, -⟩ ⟨h', -, -⟩
  exact absurd h (not_le.mpr h')

/-- **The root count:** if `segCheck p D (b₀ :: bs) ts` holds, the number of roots of `p` in
`(b₀/D, b_m/D]` (`b_m` the last breakpoint) is the number of tags `true`. -/
theorem encard_of_segCheck (p : List ℤ) {D : ℤ} (hD : 0 < D) :
    ∀ (b₀ : ℤ) (bs : List ℤ) (ts : List Bool), segCheck p D (b₀ :: bs) ts = true →
      (rootsIoc p ((b₀ : ℝ) / D) (((b₀ :: bs).getLast (List.cons_ne_nil _ _) : ℤ) / D)).encard =
        ts.count true := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  intro b₀ bs
  induction bs generalizing b₀ with
  | nil =>
    intro ts h
    cases ts with
    | nil =>
      simp only [List.getLast_singleton, List.count_nil, Nat.cast_zero, Set.encard_eq_zero]
      ext x; simp only [rootsIoc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; exact absurd h2 (not_le.mpr h1)
    | cons t ts => simp [segCheck] at h
  | cons b₁ bs ih =>
    intro ts h
    cases ts with
    | nil => simp [segCheck] at h
    | cons t ts =>
      simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlt, hseg⟩, hrest⟩ := h
      have hH : 0 < b₁ - b₀ := by omega
      have hb01 : (b₀ : ℝ) / D ≤ (b₁ : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hD'.le
      have hlast : (b₀ :: b₁ :: bs).getLast (List.cons_ne_nil _ _) =
          (b₁ :: bs).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
      have hmono : ∀ (c : ℤ) (cs : List ℤ) (us : List Bool), segCheck p D (c :: cs) us = true →
          c ≤ (c :: cs).getLast (List.cons_ne_nil _ _) := by
        intro c cs
        induction cs generalizing c with
        | nil => intro _ _; simp
        | cons c' cs ih' =>
          intro us hu
          cases us with
          | nil => simp [segCheck] at hu
          | cons u us =>
            simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq] at hu
            rw [List.getLast_cons (List.cons_ne_nil _ _)]
            exact hu.1.1.le.trans (ih' c' us hu.2)
      have hb1m : (b₁ : ℝ) / D ≤ (((b₁ :: bs).getLast (List.cons_ne_nil _ _) : ℤ) : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmono b₁ bs ts hrest) hD'.le
      rw [hlast, rootsIoc_union p hb01 hb1m,
        Set.encard_union_eq (rootsIoc_disjoint p _ _ _), ih b₁ ts hrest]
      have hsub : ((b₀ + (b₁ - b₀) : ℤ) : ℝ) = b₁ := by push_cast; ring
      cases t with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hseg
        have : rootsIoc p ((b₀ : ℝ) / D) ((b₁ : ℝ) / D) = ∅ := by
          ext x; simp only [rootsIoc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3⟩
          exact ne_zero_of_noCert hseg hD hH h1.le (by rw [hsub]; exact h2) h3
        rw [this, Set.encard_empty, zero_add]
        simp
      | true =>
        simp only [↓reduceIte] at hseg
        obtain ⟨⟨r, ⟨hr1, hr2, hr3⟩, hru⟩, -, hfb⟩ := existsUnique_of_oneCert hseg hD hH
        rw [hsub] at hr2 hfb hru
        have : rootsIoc p ((b₀ : ℝ) / D) ((b₁ : ℝ) / D) = {r} := by
          ext x; simp only [rootsIoc, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases h2.lt_or_eq with h2 | h2
            · exact hru x ⟨h1, h2, h3⟩
            · exact absurd (h2 ▸ h3) hfb
          · rintro rfl; exact ⟨hr1, hr2.le, hr3⟩
        rw [this, Set.encard_singleton, List.count_cons_self]
        push_cast; ring

/-- **The root count up to a point known only approximately:** if the segments certify the roots
in `(b₀/D, m/D]` and `p` has no root on `[m/D, (m + h)/D]`, the count holds on `(b₀/D, u)` for
every `u ∈ [m/D, (m + h)/D]`. -/
theorem encard_Ioo_of_segCheck (p : List ℤ) {D : ℤ} (hD : 0 < D) (b₀ : ℤ) (bs : List ℤ)
    (ts : List Bool) (h : segCheck p D (b₀ :: bs) ts = true) {m h' : ℤ}
    (hm : (b₀ :: bs).getLast (List.cons_ne_nil _ _) = m) (hh : 0 < h')
    (htail : noCert p m h' D = true) {u : ℝ} (hu₁ : (m : ℝ) / D ≤ u)
    (hu₂ : u ≤ ((m + h' : ℤ) : ℝ) / D) :
    {x : ℝ | (b₀ : ℝ) / D < x ∧ x < u ∧ ev p x = 0}.encard = ts.count true := by
  rw [← encard_of_segCheck p hD b₀ bs ts h, hm]
  congr 1
  ext x; simp only [rootsIoc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    by_contra hx; push Not at hx
    exact ne_zero_of_noCert htail hD hh hx.le (h2.le.trans hu₂) h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, lt_of_le_of_ne (h2.trans hu₁) ?_, h3⟩
    rintro rfl
    exact ne_zero_of_noCert htail hD hh hu₁ hu₂ h3

/-- Evaluation commutes with ring homomorphisms. -/
theorem ev_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : List ℤ) (x : R) :
    ev l (f x) = f (ev l x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! ### Polynomial identities checked by evaluation of coefficient lists

Large polynomial identities (Bézout certificates of resultants and discriminants) are checked by
computing with coefficient lists in the kernel rather than by `ring`: univariate lists
`List ℤ` and bivariate lists `List (List ℤ)` (coefficients in `y` of polynomials in `s`). -/

/-- Product of univariate coefficient lists. -/
def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addL (smulL a q) (0 :: mul1 p q)

/-- `pⁿ`. -/
def pow1 (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mul1 (pow1 p n) p

/-- All coefficients zero. -/
def isZero1 (l : List ℤ) : Bool := l.all (fun c ↦ c == 0)

/-- Sum of bivariate lists. -/
def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Q => Q
  | a :: P, [] => a :: P
  | a :: P, b :: Q => addL a b :: add2 P Q

/-- Product of bivariate lists. -/
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: P, Q => add2 (Q.map (mul1 a)) ([] :: mul2 P Q)

/-- `−P`. -/
def neg2 (P : List (List ℤ)) : List (List ℤ) := P.map negL

/-- All coefficients zero. -/
def isZero2 (P : List (List ℤ)) : Bool := P.all isZero1

/-- The `y`-derivative. -/
def derivY : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: P => add2 P ([] :: derivY P)

/-- The value of a bivariate list at `(s, y)`: `Σⱼ Pⱼ(s) yʲ`. -/
def ev2 {R : Type*} [CommRing R] : List (List ℤ) → R → R → R
  | [], _, _ => 0
  | a :: P, s, y => ev a s + y * ev2 P s y

/-- The certificate of `A·P + B·Q = R` in `ℤ[s, y]`. -/
def bez2 (A P B Q R : List (List ℤ)) : Bool :=
  isZero2 (add2 (add2 (mul2 A P) (mul2 B Q)) (neg2 R))

/-- The certificate of `A·P + B·Q = R` in `ℤ[s]`. -/
def bez1 (A P B Q R : List ℤ) : Bool :=
  isZero1 (addL (addL (mul1 A P) (mul1 B Q)) (negL R))

section Eval2

variable {R : Type*} [CommRing R]

theorem ev_mul1 (p q : List ℤ) (x : R) : ev (mul1 p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul1]
  | cons a p ih => simp only [mul1, ev_addL, ev_smulL, ev_cons, ih, Int.cast_zero]; ring

theorem ev_pow1 (p : List ℤ) (n : ℕ) (x : R) : ev (pow1 p n) x = ev p x ^ n := by
  induction n with
  | zero => simp [pow1]
  | succ n ih => simp [pow1, ev_mul1, ih, pow_succ]

theorem ev_eq_zero_of_isZero1 {l : List ℤ} (h : isZero1 l = true) (x : R) : ev l x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [isZero1, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

@[simp] theorem ev2_nil (s y : R) : ev2 [] s y = 0 := rfl
@[simp] theorem ev2_cons (a : List ℤ) (P : List (List ℤ)) (s y : R) :
    ev2 (a :: P) s y = ev a s + y * ev2 P s y := rfl

theorem ev2_add2 (P Q : List (List ℤ)) (s y : R) : ev2 (add2 P Q) s y = ev2 P s y + ev2 Q s y := by
  induction P generalizing Q with
  | nil => simp [add2]
  | cons a P ih =>
    cases Q with
    | nil => simp [add2]
    | cons b Q => simp only [add2, ev2_cons, ev_addL, ih]; ring

theorem ev2_map_mul1 (a : List ℤ) (Q : List (List ℤ)) (s y : R) :
    ev2 (Q.map (mul1 a)) s y = ev a s * ev2 Q s y := by
  induction Q with
  | nil => simp
  | cons b Q ih => simp only [List.map_cons, ev2_cons, ev_mul1, ih]; ring

theorem ev2_mul2 (P Q : List (List ℤ)) (s y : R) : ev2 (mul2 P Q) s y = ev2 P s y * ev2 Q s y := by
  induction P with
  | nil => simp [mul2]
  | cons a P ih => simp only [mul2, ev2_add2, ev2_map_mul1, ev2_cons, ev_nil, ih]; ring

theorem ev2_neg2 (P : List (List ℤ)) (s y : R) : ev2 (neg2 P) s y = -ev2 P s y := by
  induction P with
  | nil => simp [neg2]
  | cons a P ih =>
    simp only [neg2, List.map_cons, ev2_cons, ev_negL] at ih ⊢
    rw [ih]; ring

theorem ev2_eq_zero_of_isZero2 {P : List (List ℤ)} (h : isZero2 P = true) (s y : R) :
    ev2 P s y = 0 := by
  induction P with
  | nil => simp
  | cons a P ih =>
    simp only [isZero2, List.all_cons, Bool.and_eq_true] at h
    simp [ev_eq_zero_of_isZero1 h.1, ih h.2]

/-- **Bivariate identities from their certificate.** -/
theorem ev2_of_bez2 {A P B Q C : List (List ℤ)} (h : bez2 A P B Q C = true) (s y : R) :
    ev2 A s y * ev2 P s y + ev2 B s y * ev2 Q s y = ev2 C s y := by
  have := ev2_eq_zero_of_isZero2 h s y
  rw [ev2_add2, ev2_add2, ev2_mul2, ev2_mul2, ev2_neg2] at this
  linear_combination this

/-- **Univariate identities from their certificate.** -/
theorem ev_of_bez1 {A P B Q C : List ℤ} (h : bez1 A P B Q C = true) (x : R) :
    ev A x * ev P x + ev B x * ev Q x = ev C x := by
  have := ev_eq_zero_of_isZero1 h x
  rw [ev_addL, ev_addL, ev_mul1, ev_mul1, ev_negL] at this
  linear_combination this

theorem hasDerivAt_ev2 (P : List (List ℤ)) (s y : ℝ) :
    HasDerivAt (fun t ↦ ev2 P s t) (ev2 (derivY P) s y) y := by
  induction P with
  | nil => simpa [derivY] using hasDerivAt_const y (0 : ℝ)
  | cons a P ih =>
    have h := ((hasDerivAt_id y).mul ih).const_add (ev a s)
    simp only [derivY, ev2_add2, ev2_cons, ev_nil, zero_add]
    convert h using 1
    · ext t; simp
    · simp

theorem ev2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : List (List ℤ))
    (s y : R) : ev2 P (f s) (f y) = f (ev2 P s y) := by
  induction P with
  | nil => simp
  | cons a P ih => simp [ih, ev_map]

/-- The even part `A` of `P(s, iy) = A(s, y²) + iyB(s, y²)`. -/
def splitA : List (List ℤ) → List (List ℤ)
  | [] => []
  | [a] => [a]
  | a :: _ :: P => a :: neg2 (splitA P)

/-- The odd part `B` of `P(s, iy) = A(s, y²) + iyB(s, y²)`. -/
def splitB : List (List ℤ) → List (List ℤ)
  | [] => []
  | [_] => []
  | _ :: b :: P => b :: neg2 (splitB P)

/-- **The imaginary axis:** `P(s, iy) = A(s, y²) + iyB(s, y²)` whenever `i² = −1`. -/
theorem ev2_mul_I {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) (P : List (List ℤ))
    (s y : R) : ev2 P s (i * y) = ev2 (splitA P) s (y ^ 2) + i * y * ev2 (splitB P) s (y ^ 2) := by
  induction P using splitA.induct with
  | case1 => simp [splitA, splitB]
  | case2 a => simp [splitA, splitB]
  | case3 a b P ih =>
    simp only [splitA, splitB, ev2_cons, ev2_neg2, ih]
    linear_combination (y ^ 2 * (ev2 (splitA P) s (y ^ 2) + i * y * ev2 (splitB P) s (y ^ 2)) +
      y * y * ev b s * 0) * hi

end Eval2

end K3Atoms.PolyRootCert
