# Ancillary files

Scripts and certificates for the computer-assisted steps of the paper "Atoms of cubic threefolds and
fourfolds under blow-up", and the supplement to the paper, `supplement.pdf` (the detailed status of
the formalization, the numerical checks and the results that no proof of the paper uses, §§S.1–S.16). The same files, with the Lean source and the PDF, are in the repository of
the paper, https://github.com/mark-raugas/cubic-blowup-atoms-lean. Code is BSD-3-Clause.

The scripts name the results they check by their LaTeX labels; the table below gives the printed
numbers (S1, S2, … are the supplementary appendices of the paper; S.1, S.2, …, with a dot, are the
sections of `supplement.pdf`). Results of arXiv:2608.12191v4 are cited by
their numbers there. Run each script with `python -I` from the folder named in its docstring, or from
its own folder where the docstring says so. Requirements are listed in each folder's README or script
header (Python 3.12; python-flint, SymPy, mpmath, NumPy, as stated there). Folders named
`independent/` hold checks by a different method that the text does not use.

| folder | results |
|---|---|
| `complex-scope/` | numerical size of the set reached by admissible paths off the real locus (Corollary 12.2, Remark 12.4; the figures are in the supplement, §S.16) |
| `mirror-critical-points/` | the parametrisation of the mirror of the point blow-up of the cubic threefold (Lemma 8.10(1), n = 3) and the bordered Hessian of the line conifold point (Lemma 9.10(2)) |
| `line-certificates/` | certifications for the line blow-up: θ₁ (Corollary C, Corollary 9.22), Property O (after Theorem 9.12), the crossing (Lemma 9.18: the path, `a30_crossing_path.py`; Σ_ℓ in the disc and the double root at s_c, `a30_crossing.py`), the loops (Lemma 9.15, `loop_cert.py`), the further check of (S⁰) in the proof of Lemma 9.14 (`loop_cert_s0.py`) and the sign change of Lemma 9.15(3), with independent checks in `independent/` |
| `blowup-algebra/` | computer algebra for Lemmas 8.6 (n = 4) and 9.7 and the event polynomials of Lemma 9.14 (Appendices S2, S5, S7; see its README) |
| `point-threefold/` | the same steps for the point blow-up of the cubic threefold (n = 3): ring, spectrum, decompositions, the D-module of Lemma 8.6 and its Newton polygon, the mirror of Lemma 8.10, the rank count of Proposition 8.9 (see its README) |
| `plane/` | the plane blow-up, Section 10 and Appendices S9–S12: spectrum, K-theory, the unique eigenvalue of maximal real part (proof of Lemma 10.1, `realmax_plane.py`), the D-module and Newton polygon (Lemma S9.5), the root geometry (Lemma S10.1), the loops (Lemma S11.2), the satellite lines (Lemmas S11.5, S11.7, Theorem S11.8), the atom (Theorem 10.3, Lemmas S12.1–S12.7) and the numerical checks of the supplement, §S.6 (see its README) |
| `general/` | general centres: Table 5, and Proposition S.13.1 and §S.14 of the supplement (see its README) |
| `models/` | the projective line as a function of the angle (the supplement, §S.8, with §S.8.6) |
| `omega1/` | the wall g_b = 1 and the geometric point at small angles (the supplement, Theorems S.10.4(4), S.10.8; see its README) |
| `rays/` | the mutation rule on every admissible ray (§6.2, Corollaries 6.20, 6.24–6.26), with independent checks in `independent/` |
| `walls/` | the walls before entry for the cubic threefold (the supplement, §S.10, with §S.10.1; see its README) |
| `walls-X/` | the projections and the natural paths of the cubic fourfold (the supplement: Theorems S.11.2, S.12.2, S.12.8, Propositions S.12.4, S.12.5, S.12.11, Lemma S.12.7, Remarks S.12.9, S.12.12, §S.12.1; see its README); it imports `cubic.py` from `walls/` |
| `line-threefold/` | the blow-up of a cubic threefold along a line, Section 11: ring, spectrum and thresholds, the D-module and its Newton polygon (Lemma 11.6), the frame (Lemma 11.7), the mirror, K-theory (Lemma 11.2), the loops (Lemma 11.11), the Meijer formula (Lemma 11.9), and the complex parameters of Section 12 (Lemma 12.5, Corollary 12.6, Remark 12.8, and the supplement, §S.16) (see its README) |
| `toric/` | the toric model of the blow-ups along linear subspaces (Section 7: Lemmas 7.1, 7.3, equation (7.4), Proposition 7.4, Remark 7.6), exact (SymPy); outputs in `output/` |
| `g4-natural/` | Corollary 4.34, with an independent check |
| `g4-omin1/` | Proposition 4.33, with an independent check |

## Runs of the plane, point-threefold and line-loop scripts (2026-12-29)

Python 3.12 with python-flint, SymPy, mpmath and NumPy, at most 8 cores, each script stopped after
5 minutes. For the `plane/` and `point-threefold/` scripts listed, every output was regenerated
and agrees with the file in `output/` up to the printed running times.

- `plane/`: `gkz_plane.py`, `plane_spectrum.py`, `ktheory_plane.py`, `h0_plane.py` at σ = 1/100, 1/20
  and 2/5, `stokes_exact_plane.py`, `loop_plane.py`, `pline_conic.py`, `mirror_plane.py`, `realmax_plane.py`,
  `h2_ktheory_plane.py`, `h2_meijer_plane.py`, `h3_frame_plane.py`, `zero_sector_plane.py` at all seven
  values of σ, `sector_scan_plane.py 0.05 8 800 200`; in `h3/`: `sigma_ode.py`, `lattice_h3.py`,
  `loop_psi.py`, `loop_sigmac.py`, `zero_kappa.py`, `h3_conditions.py`. Not rerun (more than 5
  minutes): `h2_cert_plane.py` (about 10 minutes) and the scans at σ = 0.01, 0.3 and 1.
- `point-threefold/`: `algebra3.py`, `h0_ode3.py`, `h1_mirror3.py`, `h2_deform3.py`.
- `line-certificates/loop_cert.py 1e-4 200000`: parts (L) and (Sr0), in
  `output/loop_cert_L_Sr0.txt` (new output of this run); they give the margins 37.212°, 89.516°, 15.003° (an upper bound), 86.515° and 14.997°
  of Appendix S7, the lower bounds rounded down and the upper bound rounded up (the output rounds to the nearest 0.001°; a run printing six digits gives 37.212538°, 89.516403°, 15.002863°, 86.515742° and 14.997138°). Part (S0) runs longer than 5 minutes and was not completed; the sweep of (S⁰) quoted in
  Appendix S7 is `loop_cert_s0.py` (below).

## Runs of the crossing and (S⁰) certificates (2026-12-31)

Same environment, `OMP_NUM_THREADS=1`. Each output is in the file named, with the running time.
- `line-certificates/a30_crossing_path.py` (about 1 minute), in `output/a30_crossing_path.txt`: 124347 + 315612
  pieces (about 4.4·10⁵), minimum distance 34.984° from ψ_m in Lemma 9.18(1), the signs of Lemma 9.18(2) on
  all 124347 pieces of the segment and the arc, those of J₁ (1267 pieces) and J₂ (1305 pieces) in Lemma 9.18(3),
  and |η − ξ| ≥ 0.1205 around the circle.
- `line-certificates/independent/chk_a30_rouche.py 4` (about 20 s, 4 processes), in
  `independent/chk_a30_rouche_out.txt`: the Rouché certification, 322499 intervals, the same conclusions.
- `line-certificates/loop_cert_s0.py` (about 45 s), in `output/loop_cert_s0.txt`: the further check of (S⁰) in
  the proof of Lemma 9.14, 477926 + 530 intervals, minimum distances 16.147°, 12.792° (on [10⁻⁴, 2.79]),
  10.26° (on [2.79, s₊)) and 51.667°.

`a30_crossing_path.py` and `loop_cert_s0.py` print their certified lower bounds rounded down. `loop_cert.py`
and `plane/h2_cert_plane.py` print them rounded to nearest, so the text uses them rounded down (for
`h2_cert_plane.py`, the bound |P − X| ≥ 0.03597, printed 0.0360, gives 0.035 in Lemma S11.7(3)).
