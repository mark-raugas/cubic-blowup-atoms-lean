/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import CubicBlowupAtoms.BlowupLineKTheory
public import CubicBlowupAtoms.BlowupPointH1H2

/-!
# The line blow-up of a cubic fourfold: `κ`, the spectrum of `c₁⋆` and the mirror minimum

Supports the follow-on paper "Atoms of cubic threefolds and fourfolds under blow-up" on
`X̃ = Bl_ℓ X`, a case not treated in arXiv:2608.12191: the exact statements of Lemmas
`lem:bll-kappa`, `lem:bll-spectrum`, the exceptional set `Σ` of `lem:bll-H0`, and the algebraic part
of `lem:bll-osc`(2).

With `q = 1` and the mirror coordinate `s`, the Batyrev ring of `X̃` is
`R_s = ℚ[s][x, E]/(x⁴ − EL, H²E − sL²)`, `L = 3x + 2E`, `H = x + E`, the ambient quantum ring is
`L · R_s` (dimension `9`), and `c₁⋆ + 2s` acts there as multiplication by `C = 3x + E`, with
characteristic polynomial `λ²P_s(λ)`,
`P_s(λ) = λ⁷ − 16sλ⁶ + (96s² + 8)λ⁵ − (256s³ + 933s)λ⁴ + (256s⁴ − 4696s² + 16)λ³
  + (432s³ − 6264s)λ² − 972s²λ + 729s³ − 11664s`.

## Main definitions

* `PS s λ = P_s(λ)`, `dPS = ∂_λ P_s`, `q4`, `q6`, `Dl = (s² − 16)²q₄q₆`,
  `sigmaPoly = s(s² − 16)q₄q₆` (its zero set is `Σ`), `PPoly s = P_s ∈ K[X]`;
* `bmul`, `badd`, `coeffAt`, `intG`, `intF`: binary forms as coefficient lists and Schubert
  calculus on `F ⊂ G(2, 6)`;
* `sOf r = r³(1 + r²)²/(1 − 2r²)²`, `TOf r = 9r(1 − r²)/(1 − 2r²)²`, `W0L`, `W1L`.

## Main results

* `kappa_relations`, `kappa_eq` (`lem:bll-kappa`: the primitive character kills both Batyrev
  relations iff `κ = −2`), `wdvv_step`, `schubert_numbers` (`∫_F g⁴ = 108`, `∫_F g²c = 45`,
  `∫_F c² = 27`, `deg G(2, 4) = 2`, `deg G(2, 6) = 14`, `∫c₂² = 828`, `∫c₂g² = 180`,
  `deg S_ℓ = 21`), `fujiki_step`;
* `PS_at_zero` (`P_s(0) = −729s(16 − s²)`), `PS_s_zero` (`P₀ = λ³(λ² + 4)²`), `disc_bezout`
  (`A·P_s + B·P_s' = −3¹⁵s⁴q₄³q₆²`, the resultant `−disc_λ P_s`), `PPoly_separable`,
  `PPoly_simple_nonzero` (off `Σ` the roots of `P_s` are simple and nonzero), `batyrev_annihilator`
  (`L · C² · P_s(C) = 0` in every ring with the Batyrev relations);
* `q6_pos`, `q4_neg`, `q4_pos`, `sigma_free_real` (`Σ ∩ (0, 2.8005] = ∅`), `sigma_pos_roots`
  (the positive points of `Σ` are `4` and the roots of `q₄`), `sigma_free_disc` (`Σ` misses
  `0 < |s| ≤ 0.00967` in `ℂ`);
* `PS_sOf_TOf` (`P_{s(r)}(T(r)) = 0`), `hasDerivAt_sOf`, `deriv_sOf_pos`, `crit_eq_sOf`,
  `cube_root_sOf`, `min_value_sOf`, `amgm_reduction` (`W₀ ≥ 3g^{1/3} + t₁g` and
  `4s ≤ t₁(1 − t₁)²g` on the real locus, `g = t₂t₃t₄`), `W0L_attained`.

## Implementation notes

The characteristic polynomial `λ²P_s` of the explicit `9 × 9` matrix of `C` on `L · R_s` and its
Jordan structure are not formalized; `batyrev_annihilator` is the polynomial half (the
eigenvalues of `C` on `L · R_s` are roots of `λ²P_s`). The discriminant is replaced by a Bézout
identity (`13 × 13` Sylvester determinant). In `lem:bll-osc`(2) the one-variable minimisation of
`f(t₁) = 3g₀(t₁)^{1/3} + t₁g₀(t₁)` (uniqueness of the critical point) is not formalized; the
rational parametrisation of its critical point and value is. `lem:bll-remax` (the resultant
`R(s) = 3²⁴s⁹q₄³q₆²F₉₀` and real-root isolation of `F₉₀`) is not formalized.

## References

* arXiv:2608.12191v4, §`subsec:selection`, Conjecture `conj:selection-rule`
* [Shen–Vial, *The Fourier transform for certain hyperkähler fourfolds*, App. A]
-/

@[expose] public section

namespace K3Atoms.BlowupLine

section Poly

variable {R : Type*} [CommRing R]

/-- The spectrum polynomial `P_s(λ)` of `c₁⋆ + 2s` on `H^•_amb(X̃)` (the characteristic
polynomial is `λ²P_s(λ)`). -/
def PS (s l : R) : R :=
  l ^ 7 - 16 * s * l ^ 6 + (96 * s ^ 2 + 8) * l ^ 5 - (256 * s ^ 3 + 933 * s) * l ^ 4 +
    (256 * s ^ 4 - 4696 * s ^ 2 + 16) * l ^ 3 + (432 * s ^ 3 - 6264 * s) * l ^ 2 -
    972 * s ^ 2 * l + 729 * s ^ 3 - 11664 * s

/-- `∂_λ P_s(λ)`. -/
def dPS (s l : R) : R :=
  7 * l ^ 6 - 96 * s * l ^ 5 + 5 * (96 * s ^ 2 + 8) * l ^ 4 - 4 * (256 * s ^ 3 + 933 * s) * l ^ 3 +
    3 * (256 * s ^ 4 - 4696 * s ^ 2 + 16) * l ^ 2 + 2 * (432 * s ^ 3 - 6264 * s) * l -
    972 * s ^ 2

/-- `q₄(s) = 32768s⁴ − 256965s² − 256`. -/
def q4 (s : R) : R := 32768 * s ^ 4 - 256965 * s ^ 2 - 256
/-- `q₆(s) = 131072s⁶ − 4679563s⁴ + 43744384s² + 4096`. -/
def q6 (s : R) : R := 131072 * s ^ 6 - 4679563 * s ^ 4 + 43744384 * s ^ 2 + 4096
/-- `D(s) = (s² − 16)²q₄(s)q₆(s)`. -/
def Dl (s : R) : R := (s ^ 2 - 16) ^ 2 * q4 s * q6 s
/-- `s(s² − 16)q₄(s)q₆(s)`, whose zero set is the exceptional set `Σ` of `lem:bll-H0`. -/
def sigmaPoly (s : R) : R := s * (s ^ 2 - 16) * q4 s * q6 s

/-! ### `κ = −2` (`lem:bll-kappa`) -/

/-- The Batyrev relations `x⁴ − EL` and `H²E − sL²` (`H = x + E`, `L = 3x + 2E`). -/
def rel1 (x E : R) : R := x ^ 4 - E * (3 * x + 2 * E)
def rel2 (s x E : R) : R := (x + E) ^ 2 * E - s * (3 * x + 2 * E) ^ 2

/-- **The Batyrev relations at the primitive character** `(x, E, H, L) =
(0, (κ + 2)s, (κ + 2)s, 2(κ + 2)s)`: `−2(κ + 2)²s²` and `(κ − 2)(κ + 2)²s³`. -/
theorem kappa_relations (κ s : R) :
    rel1 0 ((κ + 2) * s) = -2 * (κ + 2) ^ 2 * s ^ 2 ∧
      rel2 s 0 ((κ + 2) * s) = (κ - 2) * (κ + 2) ^ 2 * s ^ 3 := by
  constructor <;> simp only [rel1, rel2] <;> ring

/-- **`κ = −2`:** for `s ≠ 0` both relations vanish at the primitive character iff `κ = −2`. -/
theorem kappa_eq {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ≠ 0) (κ : K) :
    rel1 0 ((κ + 2) * s) = 0 ∧ rel2 s 0 ((κ + 2) * s) = 0 ↔ κ = -2 := by
  rw [(kappa_relations κ s).1, (kappa_relations κ s).2]
  constructor
  · rintro ⟨h, -⟩
    have : (κ + 2) ^ 2 = 0 := by
      have h2 : (-2 : K) * s ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
      have : (-2 * s ^ 2) * (κ + 2) ^ 2 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linear_combination this
  · rintro rfl; constructor <;> ring

/-- **The WDVV check:** from `⟨φ, φ', h³⟩₁ + (φ·φ')⟨pt, h²⟩₁ = 0`, `⟨pt, h²⟩₁ = 6` and
`h³ = 3ℓ_X`: `⟨φ, φ', ℓ_X⟩₁ = −2 φ·φ'`. -/
theorem wdvv_step (a k p : ℚ) (h1 : a + 6 * p = 0) (h2 : a = 3 * k) : k = -2 * p := by
  linarith

end Poly

/-! ### Schubert calculus on `F ⊂ G(2, 6)` (`lem:bll-kappa`, check (b) of its appendix) -/

/-- Sum of binary forms stored by coefficient lists (`[c₀, c₁, …]` is `Σ cᵢ x₁ⁱ x₂^{d−i}`). -/
def badd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: badd p q

/-- Product of binary forms (convolution of coefficient lists). -/
def bmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => badd (q.map (a * ·)) (0 :: bmul p q)

/-- The coefficient of `x₁ⁿ x₂^{d−n}`. -/
def coeffAt (p : List ℤ) (n : ℕ) : ℤ := p.getD n 0

/-- `g = x₁ + x₂`, `c = x₁x₂` (the Chern roots of `S^∨`), `(x₁ − x₂)²`. -/
def bg : List ℤ := [1, 1]
def bc : List ℤ := [0, 1, 0]
def bvd : List ℤ := [1, -2, 1]
/-- `[F] = c₄(Sym³S^∨) = 9x₁x₂(2x₁ + x₂)(x₁ + 2x₂)`. -/
def bF : List ℤ := bmul [0, 9, 0] (bmul [1, 2] [2, 1])
/-- `c₂(T_F) = 5g² − 8c`. -/
def bc2 : List ℤ := badd (bmul [5] (bmul bg bg)) (bmul [-8] bc)

/-- `∫_{G(2, n)} f = −½ [x₁^{n−1}x₂^{n−1}] (f · (x₁ − x₂)²)` (`dim G(2, n) = 2n − 4`). -/
def intG (n : ℕ) (f : List ℤ) : ℚ := -(coeffAt (bmul f bvd) (n - 1) : ℚ) / 2
/-- `∫_F f = ∫_{G(2, 6)} f · [F]`. -/
def intF (f : List ℤ) : ℚ := intG 6 (bmul f bF)

/-- **Schubert numbers on the Fano variety of lines** (`lem:bll-kappa`, check (b) of its appendix):
`deg G(2, 4) = 2`, `deg G(2, 6) = 14`, `∫_F g⁴ = 108`, `∫_F g²c = 45`, `∫_F c² = 27`; with
`c₂(T_F) = 5g² − 8c`: `∫c₂² = 828`, `∫c₂g² = 180`; and `deg S_ℓ = ∫_F g²(g² − c)/3 = 21`. -/
theorem schubert_numbers :
    intG 4 (bmul bg (bmul bg (bmul bg bg))) = 2 ∧
    intG 6 (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg bg))))))) = 14 ∧
    intF (bmul bg (bmul bg (bmul bg bg))) = 108 ∧ intF (bmul bg (bmul bg bc)) = 45 ∧
    intF (bmul bc bc) = 27 ∧ intF (bmul bc2 bc2) = 828 ∧ intF (bmul bc2 (bmul bg bg)) = 180 ∧
    (intF (bmul bg (bmul bg (bmul bg bg))) - intF (bmul bg (bmul bg bc))) / 3 = 21 := by
  simp only [intF, intG]
  rw [show coeffAt (bmul (bmul bg (bmul bg (bmul bg bg))) bvd) (4 - 1) = -4 by decide,
    show coeffAt (bmul (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg (bmul bg bg)))))))
      bvd) (6 - 1) = -28 by decide,
    show coeffAt (bmul (bmul (bmul bg (bmul bg (bmul bg bg))) bF) bvd) (6 - 1) = -216 by decide,
    show coeffAt (bmul (bmul (bmul bg (bmul bg bc)) bF) bvd) (6 - 1) = -90 by decide,
    show coeffAt (bmul (bmul (bmul bc bc) bF) bvd) (6 - 1) = -54 by decide,
    show coeffAt (bmul (bmul (bmul bc2 bc2) bF) bvd) (6 - 1) = -1656 by decide,
    show coeffAt (bmul (bmul (bmul bc2 (bmul bg bg)) bF) bvd) (6 - 1) = -360 by decide]
  norm_num

/-- **The Fujiki step:** from `∫ab g² = 6q(a, b)`, `∫ab c₂ = 30q(a, b)` and `c₂ = 5g² − 8c`,
`∫ab c = 0`, hence `∫_{S_ℓ} ab = ∫ab(g² − c)/3 = 2q(a, b)`; with `q(αφ, αφ') = −φ·φ'` this is
`κ = −2` again. -/
theorem fujiki_step (Ig Ic Ic2 q : ℚ) (h1 : Ig = 6 * q) (h2 : Ic2 = 30 * q)
    (h3 : Ic2 = 5 * Ig - 8 * Ic) : Ic = 0 ∧ (Ig - Ic) / 3 = 2 * q := by
  constructor <;> linarith

/-! ### The spectrum polynomial (`lem:bll-spectrum`) -/

section Poly2

variable {R : Type*} [CommRing R]

/-- **`P_s(0) = −729s(16 − s²)`:** a nonzero eigenvalue reaches the `K3` block only at
`s² = 16`. -/
theorem PS_at_zero (s : R) : PS s 0 = -729 * s * (16 - s ^ 2) := by simp only [PS]; ring

/-- **`P₀(λ) = λ³(λ² + 4)²`:** as `s → 0` the `ξ`-triple tends to `0` and the satellites to
`±2i`. -/
theorem PS_s_zero (l : R) : PS 0 l = l ^ 3 * (l ^ 2 + 4) ^ 2 := by simp only [PS]; ring

/-- The Bézout cofactor of `P_s` in `disc_bezout`. -/
def discA (s l : R) : R :=
    -265080597782921794780397568 * l ^ 5 * s ^ 20 +
    12335350226605586056388542464 * l ^ 5 * s ^ 18 -
    193808840134608010145892925440 * l ^ 5 * s ^ 16 +
    1111030950300735330558513831744 * l ^ 5 * s ^ 14 -
    304290676248416754856290643788 * l ^ 5 * s ^ 12 -
    48457384373141682920387981568 * l ^ 5 * s ^ 10 - 1662761614314997710256619520 * l ^ 5 * s ^ 8 -
    79769161209086160666624 * l ^ 5 * s ^ 6 - 98364580360970305536 * l ^ 5 * s ^ 4 +
    3526948992579264659123601408 * l ^ 4 * s ^ 21 -
    162110500573582182359670718464 * l ^ 4 * s ^ 19 +
    2482603480962663143115501600768 * l ^ 4 * s ^ 17 -
    13154878128436387860854279437056 * l ^ 4 * s ^ 15 -
    6977379886224736166287524591705 * l ^ 4 * s ^ 13 +
    15405577489533778448065309048896 * l ^ 4 * s ^ 11 +
    123763465033190435267608522752 * l ^ 4 * s ^ 9 - 35342363872532986619756544 * l ^ 4 * s ^ 7 +
    7205762244665659097088 * l ^ 4 * s ^ 5 - 913290478705704960 * l ^ 4 * s ^ 3 -
    16689749844826037157082693632 * l ^ 3 * s ^ 22 +
    747641922651647680279832690688 * l ^ 3 * s ^ 20 -
    10821127994658473311524781817856 * l ^ 3 * s ^ 18 +
    46695894140335193630504339438592 * l ^ 3 * s ^ 16 +
    135872964115814790757841473540800 * l ^ 3 * s ^ 14 -
    192272406815118138793209340831152 * l ^ 3 * s ^ 12 -
    2703220511874304373889918501888 * l ^ 3 * s ^ 10 +
    552139058275490500800086016 * l ^ 3 * s ^ 8 + 24577800245755823259648 * l ^ 3 * s ^ 6 -
    229472117494023979008 * l ^ 3 * s ^ 4 + 31341477431372987268581031936 * l ^ 2 * s ^ 23 -
    1181395105576915825004881379328 * l ^ 2 * s ^ 21 +
    9882928918071513707693702381568 * l ^ 2 * s ^ 19 +
    80155396605208114207456629092352 * l ^ 2 * s ^ 17 -
    1265336960721768399394584030307824 * l ^ 2 * s ^ 15 +
    913275488393826267961636340209092 * l ^ 2 * s ^ 13 +
    91108607759667783517189723193088 * l ^ 2 * s ^ 11 +
    687664178628449486021541642240 * l ^ 2 * s ^ 9 + 27697645103263407129231360 * l ^ 2 * s ^ 7 +
    76377085080301801046016 * l ^ 2 * s ^ 5 - 1767629902753824768 * l ^ 2 * s ^ 3 -
    13219603837485970025412034560 * l * s ^ 24 + 920464498767957093247466078208 * l * s ^ 22 -
    24667149534829154978944430112768 * l * s ^ 20 +
    313330985060424673910485873065984 * l * s ^ 18 -
    1927998672762025205842224717402624 * l * s ^ 16 +
    5375701228129095869450309797465032 * l * s ^ 14 -
    7169086776726691908613527260634624 * l * s ^ 12 -
    31128918667645415925358604058624 * l * s ^ 10 + 7849076404061862548660551680 * l * s ^ 8 -
    4573212409379018111975424 * l * s ^ 6 + 477549005298865274880 * l * s ^ 4 -
    11897643453737373022870831104 * s ^ 25 + 942059133942249760936484143104 * s ^ 23 -
    30497194093407369193709799211008 * s ^ 21 + 510978637762205450240949724643328 * s ^ 19 -
    4633210457322865260352800887439360 * s ^ 17 + 21518070027452088222872528102028447 * s ^ 15 -
    40448412909519750196602096351983040 * s ^ 13 - 129237256533320450900724084609024 * s ^ 11 -
    141017645741549809061848154112 * s ^ 9 - 63167845823618174800625664 * s ^ 7 -
    8401800288428177227776 * s ^ 5 - 346266997912240128 * s ^ 3

/-- The Bézout cofactor of `P_s'` in `disc_bezout`. -/
def discB (s l : R) : R :=
    37868656826131684968628224 * l ^ 6 * s ^ 20 - 1762192889515083722341220352 * l ^ 6 * s ^ 18 +
    27686977162086858592270417920 * l ^ 6 * s ^ 16 -
    158718707185819332936930547392 * l ^ 6 * s ^ 14 +
    43470096606916679265184377684 * l ^ 6 * s ^ 12 +
    6922483481877383274341140224 * l ^ 6 * s ^ 10 + 237537373473571101465231360 * l ^ 6 * s ^ 8 +
    11395594458440880095232 * l ^ 6 * s ^ 6 + 14052082908710043648 * l ^ 6 * s ^ 4 -
    590406785971053088374521856 * l ^ 5 * s ^ 21 + 27186512400831931702447177728 * l ^ 5 * s ^ 19 -
    417942159365150411513118326784 * l ^ 5 * s ^ 17 +
    2242053920487071026835024027904 * l ^ 5 * s ^ 15 +
    897408334359152756863510649823 * l ^ 5 * s ^ 13 -
    2216619603606259511493538184640 * l ^ 5 * s ^ 11 -
    18223437572681081841578889216 * l ^ 5 * s ^ 9 + 5022862051599704648318976 * l ^ 5 * s ^ 7 -
    1061513653029288542208 * l ^ 5 * s ^ 5 + 130470068386529280 * l ^ 5 * s ^ 3 +
    3387523483355779819011833856 * l ^ 4 * s ^ 22 -
    152748553946682160332807340032 * l ^ 4 * s ^ 20 +
    2244005845699297086610272681984 * l ^ 4 * s ^ 18 -
    10281109710520357573489263166464 * l ^ 4 * s ^ 16 -
    22221868994768144523945761838288 * l ^ 4 * s ^ 14 +
    32570114725098400759398724122000 * l ^ 4 * s ^ 12 +
    441478979549275895035837737984 * l ^ 4 * s ^ 10 + 452480543775815947420631040 * l ^ 4 * s ^ 8 +
    24833799461658490306560 * l ^ 4 * s ^ 6 + 64602560419885744128 * l ^ 4 * s ^ 4 -
    8207170715772539724109971456 * l ^ 3 * s ^ 23 +
    319379605710829046525614620672 * l ^ 3 * s ^ 21 -
    3062272910970376922792359624704 * l ^ 3 * s ^ 19 -
    13152603929252479943108384083968 * l ^ 3 * s ^ 17 +
    281643275298464155845515999120400 * l ^ 3 * s ^ 15 -
    197846796441702573972894987993024 * l ^ 3 * s ^ 13 -
    21321498894549696513329663130624 * l ^ 3 * s ^ 11 -
    222922286553416828949552070656 * l ^ 3 * s ^ 9 + 3544969407768550094929920 * l ^ 3 * s ^ 7 -
    18334153543485726130176 * l ^ 3 * s ^ 5 + 550735856705470464 * l ^ 3 * s ^ 3 +
    5728494996243920344345214976 * l ^ 2 * s ^ 24 -
    386930027531935027319443292160 * l ^ 2 * s ^ 22 +
    9984243960709659357910665265152 * l ^ 2 * s ^ 20 -
    120364085101117524225435340111872 * l ^ 2 * s ^ 18 +
    662138555673433962881398465808640 * l ^ 2 * s ^ 16 -
    1348081239256180340096971948049919 * l ^ 2 * s ^ 14 +
    1835704287179730915069185578689984 * l ^ 2 * s ^ 12 +
    9695157589700117042483014520832 * l ^ 2 * s ^ 10 -
    4119458016440109799054245888 * l ^ 2 * s ^ 8 + 866126212067564753780736 * l ^ 2 * s ^ 6 -
    95305476228413128704 * l ^ 2 * s ^ 4 + 3965881151245791007623610368 * l * s ^ 25 -
    310053830162837462637871104000 * l * s ^ 23 + 9915262574845266553740938182656 * l * s ^ 21 -
    164813290455303541453366291857408 * l * s ^ 19 +
    1489074498699824667151679717081088 * l * s ^ 17 -
    6857553433418803085927547934401705 * l * s ^ 15 +
    12258422632953753611349787962132528 * l * s ^ 13 -
    25562392726719087706723738573824 * l * s ^ 11 - 450593689197726503265126776832 * l * s ^ 9 -
    26680625469824866310946816 * l * s ^ 7 - 50107742593969123491840 * l * s ^ 5 +
    115422332637413376 * l * s ^ 3 + 2230808147575757441788280832 * s ^ 24 -
    211753887749837074278742228992 * s ^ 22 + 7014073822624517225318423986176 * s ^ 20 -
    106239451216606763674573752238080 * s ^ 18 + 779092182366973124588355667594032 * s ^ 16 -
    2773812180912708833124472707852996 * s ^ 14 + 6686867863234916296758144689488128 * s ^ 12 +
    29027950804226875464122500104192 * s ^ 10 - 7300761946033810458182418432 * s ^ 8 +
    4262355110182888553840640 * s ^ 6 - 444596680778361864192 * s ^ 4


set_option maxHeartbeats 4000000 in
/-- **The discriminant as a Bézout identity:** `A·P_s + B·∂_λP_s = −3¹⁵s⁴q₄³q₆²`
(`disc_λ P_s = 3¹⁵s⁴q₄³q₆²`, and `Res(P_s, P_s') = −disc` for the monic septic). -/
theorem disc_bezout (s l : R) :
    discA s l * PS s l + discB s l * dPS s l = -(3 ^ 15 * s ^ 4 * q4 s ^ 3 * q6 s ^ 2) := by
  simp only [discA, discB, PS, dPS, q4, q6]
  ring

/-- The cofactor of `x⁴ − EL` in `batyrev_annihilator`. -/
def annA (s x E : R) : R :=
    131072 * E ^ 2 * s ^ 4 + 515124 * E ^ 2 * s ^ 3 * x + 707805 * E ^ 2 * s ^ 2 * x ^ 2 +
    25043 * E ^ 2 * s ^ 2 + 377281 * E ^ 2 * s * x ^ 3 + 80212 * E ^ 2 * s * x +
    55209 * E ^ 2 * x ^ 4 + 50184 * E ^ 2 * x ^ 2 + 11664 * E ^ 2 + 397104 * E * s ^ 4 * x +
    1486246 * E * s ^ 3 * x ^ 2 + 2187 * E * s ^ 3 + 1933241 * E * s ^ 2 * x ^ 3 +
    7818 * E * s ^ 2 * x + 945359 * E * s * x ^ 4 + 138256 * E * s * x ^ 2 - 34992 * E * s +
    113746 * E * x ^ 5 + 102160 * E * x ^ 3 + 23328 * E * x + 300744 * s ^ 4 * x ^ 2 +
    1081413 * s ^ 3 * x ^ 3 + 4374 * s ^ 3 * x + 1350252 * s ^ 2 * x ^ 4 - 46989 * s ^ 2 * x ^ 2 +
    609975 * s * x ^ 5 + 51588 * s * x ^ 3 - 69984 * s * x + 59049 * x ^ 6 + 52488 * x ^ 4 +
    11664 * x ^ 2

/-- The cofactor of `H²E − sL²` in `batyrev_annihilator`. -/
def annB (s x E : R) : R :=
    2 * E ^ 7 - 24 * E ^ 6 * s + 53 * E ^ 6 * x + 96 * E ^ 5 * s ^ 2 - 532 * E ^ 5 * s * x +
    621 * E ^ 5 * x ^ 2 + 16 * E ^ 5 - 128 * E ^ 4 * s ^ 3 + 1712 * E ^ 4 * s ^ 2 * x -
    4990 * E ^ 4 * s * x ^ 2 - 1802 * E ^ 4 * s + 4213 * E ^ 4 * x ^ 3 + 328 * E ^ 4 * x -
    1728 * E ^ 3 * s ^ 3 * x + 12256 * E ^ 3 * s ^ 2 * x ^ 2 - 16600 * E ^ 3 * s ^ 2 -
    25187 * E ^ 3 * s * x ^ 3 - 31279 * E ^ 3 * s * x + 18169 * E ^ 3 * x ^ 4 +
    2856 * E ^ 3 * x ^ 2 + 32 * E ^ 3 - 8928 * E ^ 2 * s ^ 3 * x ^ 2 - 65536 * E ^ 2 * s ^ 3 +
    44232 * E ^ 2 * s ^ 2 * x ^ 3 - 268508 * E ^ 2 * s ^ 2 * x - 69831 * E ^ 2 * s * x ^ 4 -
    222428 * E ^ 2 * s * x ^ 2 - 12400 * E ^ 2 * s + 51303 * E ^ 2 * x ^ 5 +
    13616 * E ^ 2 * x ^ 3 + 464 * E ^ 2 * x - 21168 * E * s ^ 3 * x ^ 3 - 100248 * E * s ^ 3 * x +
    89282 * E * s ^ 2 * x ^ 4 - 368652 * E * s ^ 2 * x ^ 2 - 1458 * E * s ^ 2 -
    81610 * E * s * x ^ 5 - 63120 * E * s * x ^ 3 + 18336 * E * s * x + 93551 * E * x ^ 6 +
    148370 * E * x ^ 4 + 103008 * E * x ^ 2 + 23328 * E + 12680 * s ^ 3 * x ^ 4 +
    182365 * s ^ 2 * x ^ 5 - 11178 * s ^ 2 * x ^ 3 - 2187 * s ^ 2 * x + 80044 * s * x ^ 6 +
    375155 * s * x ^ 4 + 8748 * s * x ^ 2 + 102767 * x ^ 7 + 232451 * x ^ 5 + 161352 * x ^ 3 +
    34992 * x

/-- **The annihilator of `C` on `L · R_s`:** in every commutative ring with the Batyrev relations
`x⁴ = EL`, `H²E = sL²`, `L · C² · P_s(C) = 0` for `C = 3x + E`; so the eigenvalues of `c₁⋆ + 2s`
on the ambient quantum ring are roots of `λ²P_s(λ)`. -/
theorem batyrev_annihilator (s x E : R) (h1 : x ^ 4 = E * (3 * x + 2 * E))
    (h2 : (x + E) ^ 2 * E = s * (3 * x + 2 * E) ^ 2) :
    (3 * x + 2 * E) * (3 * x + E) ^ 2 * PS s (3 * x + E) = 0 := by
  simp only [PS]
  linear_combination (norm := (simp only [annA, annB]; ring1)) annA s x E * h1 + annB s x E * h2

end Poly2

section Separable

open Polynomial

variable {K : Type*} [Field K]

/-- `P_s ∈ K[X]`. -/
noncomputable def PPoly (s : K) : K[X] := PS (C s) X

theorem derivative_PPoly (s : K) : derivative (PPoly s) = dPS (C s) X := by
  simp only [PPoly, PS, dPS]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
    derivative_X, derivative_ofNat, derivative_pow, map_natCast]
  simp
  ring

/-- **The roots of `P_s` are simple off `Σ`:** if `3¹⁵s⁴q₄(s)³q₆(s)² ≠ 0` (in
characteristic `0`: `s q₄(s) q₆(s) ≠ 0`) then `P_s` is separable. -/
theorem PPoly_separable {s : K} (h : -(3 ^ 15 * s ^ 4 * q4 s ^ 3 * q6 s ^ 2) ≠ 0) :
    (PPoly s).Separable := by
  set d := -(3 ^ 15 * s ^ 4 * q4 s ^ 3 * q6 s ^ 2) with hd
  refine ⟨C d⁻¹ * discA (C s) X, C d⁻¹ * discB (C s) X, ?_⟩
  rw [derivative_PPoly, PPoly, mul_assoc, mul_assoc, ← mul_add, disc_bezout]
  have : -(3 ^ 15 * C s ^ 4 * q4 (C s) ^ 3 * q6 (C s) ^ 2) = C d := by
    simp [hd, q4, q6, map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [this, ← C_mul, inv_mul_cancel₀ h, C_1]

theorem sigma_disc_ne {K : Type*} [Field K] [CharZero K] {s : K} (h : sigmaPoly s ≠ 0) :
    -(3 ^ 15 * s ^ 4 * q4 s ^ 3 * q6 s ^ 2) ≠ 0 := by
  simp only [sigmaPoly, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨hs, -⟩, h4⟩, h6⟩ := h
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs))
    (pow_ne_zero _ h4)) (pow_ne_zero _ h6))

/-- **`P_s` has seven simple nonzero roots for `s ∉ Σ`.** -/
theorem PPoly_simple_nonzero {K : Type*} [Field K] [CharZero K] {s : K} (h : sigmaPoly s ≠ 0) :
    (PPoly s).Separable ∧ PS s 0 ≠ 0 := by
  refine ⟨PPoly_separable (sigma_disc_ne h), ?_⟩
  rw [PS_at_zero]
  simp only [sigmaPoly, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨hs, h16⟩, -⟩, -⟩ := h
  have : (16 : K) - s ^ 2 ≠ 0 := fun e ↦ h16 (by linear_combination -e)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs) this

end Separable

/-! ### The exceptional set `Σ` (`lem:bll-H0`) -/

/-- **`q₆ > 0` on `ℝ`:** `q₆ = σ(131072σ² − 4679563σ + 43744384) + 4096` with `σ = s² ≥ 0`, the
quadratic having negative discriminant. -/
theorem q6_pos (s : ℝ) : 0 < q6 s := by
  have hσ : 0 ≤ s ^ 2 := sq_nonneg s
  have hq : 0 < 131072 * (s ^ 2) ^ 2 - 4679563 * s ^ 2 + 43744384 := by
    nlinarith [sq_nonneg (s ^ 2 - 4679563 / 262144)]
  have : q6 s = s ^ 2 * (131072 * (s ^ 2) ^ 2 - 4679563 * s ^ 2 + 43744384) + 4096 := by
    simp only [q6]; ring
  rw [this]; positivity

/-- **`q₄ < 0` on `[0, 2.8005]`.** -/
theorem q4_neg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 28005 / 10000) : q4 s < 0 := by
  have hσ0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hσ1 : s ^ 2 ≤ (28005 / 10000) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have : q4 s = 32768 * (s ^ 2) ^ 2 - 256965 * s ^ 2 - 256 := by simp only [q4]; ring
  rw [this]
  nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hσ1)]

/-- **`q₄ > 0` on `[2.8006, ∞)`:** with `q4_neg`, the positive root `s₊` of `q₄` lies in
`(2.8005, 2.8006)`. -/
theorem q4_pos {s : ℝ} (h1 : 28006 / 10000 ≤ s) : 0 < q4 s := by
  have hσ1 : (28006 / 10000) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have : q4 s = 32768 * (s ^ 2) ^ 2 - 256965 * s ^ 2 - 256 := by simp only [q4]; ring
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr hσ1)]

/-- **`Σ ∩ (0, 2.8005] = ∅`:** so `Σ` has no point in the range `0 < s ≤ 2.8005` used here. -/
theorem sigma_free_real {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 28005 / 10000) : sigmaPoly s ≠ 0 := by
  have h4 := q4_neg h0.le h1
  have h6 := q6_pos s
  have h16 : s ^ 2 - 16 < 0 := by nlinarith
  simp only [sigmaPoly]
  have : 0 < s * (s ^ 2 - 16) * q4 s * q6 s := by
    apply mul_pos _ h6
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h16) h4
  exact this.ne'

/-- **The positive points of `Σ`:** `s = 4` and the positive roots of `q₄` (only `s₊`). -/
theorem sigma_pos_roots {s : ℝ} (h0 : 0 < s) : sigmaPoly s = 0 ↔ s = 4 ∨ q4 s = 0 := by
  have h6 := (q6_pos s).ne'
  simp only [sigmaPoly, mul_eq_zero, h0.ne', h6, false_or, or_false]
  constructor
  · rintro (h | h)
    · left; nlinarith [sq_nonneg (s - 4), sq_nonneg (s + 4)]
    · exact Or.inr h
  · rintro (rfl | h)
    · left; norm_num
    · exact Or.inr h

/-- **`Σ` misses the punctured disc `0 < |s| ≤ 0.00967`:** the points of `Σ ∖ {0}` nearest to
`0` are `±0.0096765 i` (roots of `q₆`), so every circle `|s| = r ≤ 0.00967` avoids `Σ`. -/
theorem sigma_free_disc {s : ℂ} (h0 : s ≠ 0) (h : ‖s‖ ≤ 967 / 100000) : sigmaPoly s ≠ 0 := by
  have hn : 0 ≤ ‖s‖ := norm_nonneg s
  have hσ : ‖s ^ 2‖ ≤ (967 / 100000) ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hn h 2
  set σ := s ^ 2 with hσdef
  have hσ0 : 0 ≤ ‖σ‖ := norm_nonneg _
  -- `q₆ = 4096 + σ(43744384 − 4679563σ + 131072σ²)`
  have e6 : q6 s = 4096 + σ * (43744384 - 4679563 * σ + 131072 * σ ^ 2) := by
    simp only [q6, hσdef]; ring
  have e4 : q4 s = -256 + σ * (-256965 + 32768 * σ) := by simp only [q4, hσdef]; ring
  have b6 : ‖σ * (43744384 - 4679563 * σ + 131072 * σ ^ 2)‖ < 4096 := by
    rw [norm_mul]
    have : ‖(43744384 : ℂ) - 4679563 * σ + 131072 * σ ^ 2‖ ≤
        43744384 + 4679563 * ‖σ‖ + 131072 * ‖σ‖ ^ 2 := by
      calc _ ≤ ‖(43744384 : ℂ) - 4679563 * σ‖ + ‖131072 * σ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(43744384 : ℂ)‖ + ‖4679563 * σ‖ + ‖131072 * σ ^ 2‖ := by
          gcongr; exact norm_sub_le _ _
        _ = _ := by simp [norm_pow]
    calc ‖σ‖ * ‖(43744384 : ℂ) - 4679563 * σ + 131072 * σ ^ 2‖
        ≤ ‖σ‖ * (43744384 + 4679563 * ‖σ‖ + 131072 * ‖σ‖ ^ 2) := by gcongr
      _ < 4096 := by nlinarith
  have b4 : ‖σ * (-256965 + 32768 * σ)‖ < 256 := by
    rw [norm_mul]
    have : ‖(-256965 : ℂ) + 32768 * σ‖ ≤ 256965 + 32768 * ‖σ‖ := by
      calc _ ≤ ‖(-256965 : ℂ)‖ + ‖32768 * σ‖ := norm_add_le _ _
        _ = _ := by simp
    calc ‖σ‖ * ‖(-256965 : ℂ) + 32768 * σ‖ ≤ ‖σ‖ * (256965 + 32768 * ‖σ‖) := by gcongr
      _ < 256 := by nlinarith
  have h6 : q6 s ≠ 0 := by
    intro e; rw [e6] at e
    have : σ * (43744384 - 4679563 * σ + 131072 * σ ^ 2) = -4096 := by linear_combination e
    rw [this] at b6; norm_num at b6
  have h4 : q4 s ≠ 0 := by
    intro e; rw [e4] at e
    have : σ * (-256965 + 32768 * σ) = 256 := by linear_combination e
    rw [this] at b4; norm_num at b4
  have h16 : s ^ 2 - 16 ≠ 0 := by
    intro e
    have : σ = 16 := by rw [hσdef]; linear_combination e
    rw [this] at hσ; norm_num at hσ
  simp only [sigmaPoly]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h16) h4) h6

/-! ### The critical point of the mirror potential (`lem:bll-osc`(2)) -/

section Crit

variable {K : Type*} [Field K] [CharZero K]

/-- `s(r) = r³(1 + r²)²/(1 − 2r²)²`. -/
def sOf (r : K) : K := r ^ 3 * (1 + r ^ 2) ^ 2 / (1 - 2 * r ^ 2) ^ 2
/-- `T(r) = 9r(1 − r²)/(1 − 2r²)²`, the minimum of `W₀` on `Z_ℝ`. -/
def TOf (r : K) : K := 9 * r * (1 - r ^ 2) / (1 - 2 * r ^ 2) ^ 2

omit [CharZero K] in
/-- **`P_{s(r)}(T(r)) = 0` identically in `r`.** -/
theorem PS_sOf_TOf {r : K} (h : 1 - 2 * r ^ 2 ≠ 0) : PS (sOf r) (TOf r) = 0 := by
  simp only [sOf, TOf]
  generalize hd : 1 - 2 * r ^ 2 = d at h ⊢
  simp only [PS]
  field_simp
  simp only [← hd]
  ring

/-- **The critical equation** `(1 − 3y)³(1 − y)⁴ = 128s²y⁴` at `y = (1 − 2r²)/3`, `s = s(r)`. -/
theorem crit_eq_sOf {r : K} (h : 1 - 2 * r ^ 2 ≠ 0) :
    (1 - 3 * ((1 - 2 * r ^ 2) / 3)) ^ 3 * (1 - (1 - 2 * r ^ 2) / 3) ^ 4 =
      128 * sOf r ^ 2 * ((1 - 2 * r ^ 2) / 3) ^ 4 := by
  simp only [sOf]
  have e1 : 1 - 3 * ((1 - 2 * r ^ 2) / 3) = 2 * r ^ 2 := by ring
  have e2 : 1 - (1 - 2 * r ^ 2) / 3 = 2 * (1 + r ^ 2) / 3 := by ring
  rw [e1, e2]
  generalize hd : 1 - 2 * r ^ 2 = d at h ⊢
  field_simp
  ring

/-- **`g₀(y)^{1/3} = r/y` and `f(y) = T(r)`:** with `y = (1 − 2r²)/3`, `(r/y)³ · y(1 − y)² = 4s(r)`
and `3(r/y) + y(r/y)³ = T(r)` (`min_value_sOf`). -/
theorem cube_root_sOf {r : K} (h : 1 - 2 * r ^ 2 ≠ 0) :
    (r / ((1 - 2 * r ^ 2) / 3)) ^ 3 * ((1 - 2 * r ^ 2) / 3) * (1 - (1 - 2 * r ^ 2) / 3) ^ 2 =
      4 * sOf r := by
  simp only [sOf]
  have e2 : 1 - (1 - 2 * r ^ 2) / 3 = 2 * (1 + r ^ 2) / 3 := by ring
  rw [e2]
  generalize hd : 1 - 2 * r ^ 2 = d at h ⊢
  field_simp
  ring

theorem min_value_sOf {r : K} (h : 1 - 2 * r ^ 2 ≠ 0) :
    3 * (r / ((1 - 2 * r ^ 2) / 3)) + (1 - 2 * r ^ 2) / 3 * (r / ((1 - 2 * r ^ 2) / 3)) ^ 3 =
      TOf r := by
  simp only [TOf]
  have e : 1 - r ^ 2 = (1 + (1 - 2 * r ^ 2)) / 2 := by ring
  rw [e]
  generalize hd : 1 - 2 * r ^ 2 = d at h ⊢
  field_simp
  simp only [← hd]
  ring

end Crit

/-- **`ds/dr = 3r²(1 + r²)(1 + 3r² − 2r⁴)/(1 − 2r²)³`.** -/
theorem hasDerivAt_sOf {r : ℝ} (h : 1 - 2 * r ^ 2 ≠ 0) :
    HasDerivAt sOf
      (3 * r ^ 2 * (1 + r ^ 2) * (1 + 3 * r ^ 2 - 2 * r ^ 4) / (1 - 2 * r ^ 2) ^ 3) r := by
  have h2 : (1 - 2 * r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h
  have hn : HasDerivAt (fun r : ℝ ↦ r ^ 3 * (1 + r ^ 2) ^ 2)
      (3 * r ^ 2 * (1 + r ^ 2) ^ 2 + r ^ 3 * (2 * (1 + r ^ 2) * (2 * r))) r := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    have h3 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have h4 : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) ^ 2) (2 * (1 + r ^ 2) * (2 * r)) r := by
      simpa using h3.fun_pow 2
    exact h1.mul h4
  have hd : HasDerivAt (fun r : ℝ ↦ (1 - 2 * r ^ 2) ^ 2) (2 * (1 - 2 * r ^ 2) * (-(4 * r))) r := by
    have h3 : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r ^ 2) (-(4 * r)) r := by
      have := ((hasDerivAt_pow 2 r).const_mul 2).const_sub 1
      convert this using 1; push_cast; ring
    simpa using h3.fun_pow 2
  show HasDerivAt (fun r : ℝ ↦ r ^ 3 * (1 + r ^ 2) ^ 2 / (1 - 2 * r ^ 2) ^ 2) _ r
  convert hn.fun_div hd h2 using 1
  field_simp
  ring

/-- **`s(r)` increases on `(0, 2^{−1/2})`**, so `r ↦ s(r)` is injective there. -/
theorem deriv_sOf_pos {r : ℝ} (h0 : 0 < r) (h1 : 2 * r ^ 2 < 1) :
    0 < 3 * r ^ 2 * (1 + r ^ 2) * (1 + 3 * r ^ 2 - 2 * r ^ 4) / (1 - 2 * r ^ 2) ^ 3 := by
  have a : 0 < 1 - 2 * r ^ 2 := by linarith
  have b : 0 < 1 + 3 * r ^ 2 - 2 * r ^ 4 := by nlinarith [sq_nonneg r]
  positivity

/-! ### The AM–GM reduction on the real locus (`lem:bll-osc`(2)) -/

/-- `W₀ = t₂ + t₃ + t₄ + t₁t₂t₃t₄`. -/
def W0L (t₁ t₂ t₃ t₄ : ℝ) : ℝ := t₂ + t₃ + t₄ + t₁ * t₂ * t₃ * t₄
/-- `W₁ = s/P + t₅ + t₁`, `P = t₁⋯t₅`. -/
noncomputable def W1L (s t₁ t₂ t₃ t₄ t₅ : ℝ) : ℝ := s / (t₁ * t₂ * t₃ * t₄ * t₅) + t₅ + t₁

/-- **The two AM–GM steps:** on `Z_ℝ = {t > 0, W₁ = 1}` one has `t₁ < 1`,
`27g ≤ (t₂ + t₃ + t₄)³` (so `W₀ ≥ 3g^{1/3} + t₁g`) and `4s ≤ t₁(1 − t₁)²g` (i.e. `g ≥ g₀(t₁)`),
with `g = t₂t₃t₄`. -/
theorem amgm_reduction {s t₁ t₂ t₃ t₄ t₅ : ℝ} (hs : 0 < s) (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (h₃ : 0 < t₃) (h₄ : 0 < t₄) (h₅ : 0 < t₅) (hW : W1L s t₁ t₂ t₃ t₄ t₅ = 1) :
    t₁ < 1 ∧ 27 * (t₂ * t₃ * t₄) ≤ (t₂ + t₃ + t₄) ^ 3 ∧
      4 * s ≤ t₁ * (1 - t₁) ^ 2 * (t₂ * t₃ * t₄) ∧
      W0L t₁ t₂ t₃ t₄ = (t₂ + t₃ + t₄) + t₁ * (t₂ * t₃ * t₄) := by
  set g := t₂ * t₃ * t₄ with hg
  have hg0 : 0 < g := by positivity
  have hP : 0 < t₁ * t₂ * t₃ * t₄ * t₅ := by positivity
  have hP' : t₁ * t₂ * t₃ * t₄ * t₅ = t₁ * t₅ * g := by rw [hg]; ring
  have hq : 0 < s / (t₁ * t₂ * t₃ * t₄ * t₅) := div_pos hs hP
  simp only [W1L] at hW
  refine ⟨by linarith, BlowupPoint.amgm3 h₂.le h₃.le h₄.le, ?_, by simp only [W0L, hg]; ring⟩
  -- `1 − t₁ = s/(t₁t₅g) + t₅`, and `(a + b)² ≥ 4ab` with `ab = s/(t₁g)`
  have e : 1 - t₁ = s / (t₁ * t₅ * g) + t₅ := by rw [← hP']; linarith
  have hab : 4 * (s / (t₁ * t₅ * g) * t₅) ≤ (s / (t₁ * t₅ * g) + t₅) ^ 2 := by
    nlinarith [sq_nonneg (s / (t₁ * t₅ * g) - t₅)]
  have hprod : s / (t₁ * t₅ * g) * t₅ = s / (t₁ * g) := by field_simp
  rw [← e, hprod] at hab
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < t₁ * g)).mp
    (by linarith : s / (t₁ * g) ≤ (1 - t₁) ^ 2 / 4)
  nlinarith

/-- **The minimum is attained:** at `t₂ = t₃ = t₄ = r/y`, `t₁ = y = (1 − 2r²)/3`,
`t₅ = (1 − y)/2` one has `W₁ = 1` with `s = s(r)`, and `W₀ = T(r)`. -/
theorem W0L_attained {r : ℝ} (h0 : 0 < r) (h1 : 2 * r ^ 2 < 1) :
    W1L (sOf r) ((1 - 2 * r ^ 2) / 3) (r / ((1 - 2 * r ^ 2) / 3)) (r / ((1 - 2 * r ^ 2) / 3))
        (r / ((1 - 2 * r ^ 2) / 3)) ((1 - (1 - 2 * r ^ 2) / 3) / 2) = 1 ∧
      W0L ((1 - 2 * r ^ 2) / 3) (r / ((1 - 2 * r ^ 2) / 3)) (r / ((1 - 2 * r ^ 2) / 3))
        (r / ((1 - 2 * r ^ 2) / 3)) = TOf r := by
  have a : 1 - 2 * r ^ 2 ≠ 0 := by linarith
  have b : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  have e2 : 1 - (1 - 2 * r ^ 2) / 3 = 2 * (1 + r ^ 2) / 3 := by ring
  constructor
  · simp only [W1L, sOf, e2]
    generalize hd : 1 - 2 * r ^ 2 = d at a ⊢
    generalize he : 1 + r ^ 2 = e at b ⊢
    field_simp
    simp only [← hd, ← he]
    ring
  · simp only [W0L, TOf]
    generalize hd : 1 - 2 * r ^ 2 = d at a ⊢
    field_simp
    simp only [← hd]
    ring

end K3Atoms.BlowupLine
