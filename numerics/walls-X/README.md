# walls-X: the natural paths of the cubic fourfold

BSD-3-Clause. Scripts behind the supplement's Theorem `wallsX:thm:proj` (§ `supp:sec:proj`, continuing § `subsec:G4`
of the paper), § `walls:subsec:X` (Theorems `wallsX:thm:entry`, `wallsX:thm:reach`, Propositions
`wallsX:prop:geometric`, `wallsX:prop:persist`, `wallsX:prop:canonical`, Remarks `wallsX:rem:lifts`,
`wallsX:rem:canonical`) and its subsection `wallsX:sec:supp`. They run with python-flint (Arb ball arithmetic)
and sympy: `python -I <script>` from this folder. They import `cubic.py` from `../walls/`
(certified central charges); `g4_classes.py` (classes on a cubic fourfold) is in this folder.
Outputs go to `output/`.

| script | what it does | status | output | time |
|---|---|---|---|---|
| `wx_classes.py` | Class identities for `O(2)` and a skyscraper along `D_theta`; the charges `Z_tau`; the numerical types `(k, c)` of destabilising subobjects of `J_0[1]`, `iota^!O`, `R`; ranks and `c_1` of the `B_0`-modules; limiting phases and intercepts | exact | `wx_classes.txt` | 5 s |
| `wx_entry.py` | Canonical path of an A_2-split cubic: `T^-`, `T^+` for the six gaps with the new intercepts; certified root of `g_{a,0} = 1` (`wallsX:thm:entry`) | certified | `wx_entry.txt` | 2 min |
| `wx_geom.py` | Conditions (K) and the inequalities of `wallsX:prop:persist` at a time `t_*` (`wallsX:prop:geometric`, `wallsX:lem:from-tstar`, `wallsX:thm:reach`): 5, 10, 15, 20 degrees with `eps'`; (K) only at the earliest windows (`wallsX:rem:lifts`(ii)) | certified | `wx_geom.txt` | 1 min |
| `wx_survey.py` | Windows of (K) on a grid `0.3 <= t <= 6`, with the integers of the path; the glued set `G(t)` from the first window to the entry (`wallsX:rem:lifts`(ii)) | numerical | `wx_survey.txt` | 12 min, 14 processes |
| `wx_canonical.py` | Canonical path: `t_0` (zero of `ghat`), `t_4` (`g_{-1,1} = 4`) in floating point (`wallsX:rem:canonical`(i)); certified `T'` with `ghat(T') < 0` and `g_{-1,0} > 4` on `[T', oo)` at 2, 3, 5, 7 degrees (`wallsX:prop:canonical`) | numerical table; certified part | `wx_canonical.txt` | 3 min, 13 processes |
| `wx_canon_geom.py` | Canonical path near `t = 0.3`: the hypotheses (G), (D2), (D3) of `wallsX:prop:direct` in the frame of `sigma_alpha`, and `G(t)` up to the entry (`wallsX:rem:canonical`(ii)) | numerical | `wx_canon_geom.txt` | 4 min, 12 processes |
| `g4_classes.py` | Classes on a cubic fourfold in the ambient part of `K_num(X)`, imported by `wx_classes.py` | exact | (none) | 1 s |

Conventions. `alpha = 1/8`, `Y = 29/32`. Error bounds are those of Lemmas `lem:exc-error`(2) and
`lem:atom-error`, with the constants stated there. A lift of a phase is certified when the bound is
below 1 (Lemma `lem:phase-error`). In the numerical scripts the lifts are continued on a grid from
`t = 6` (ratio 0.995 in `wx_canonical.py`, 0.996 in `wx_canon_geom.py`), or taken nearest to the
leading asymptotics.

Precision. `cubic.Zclass` needs about `13 t` bits for the cancellation in the series; the scripts
set `ctx.prec` from `t` before any ball is created (a ball created at 53 bits makes the truncation
loop of `Zclass` run without end).

The outputs are those of the runs behind the paper; `wx_classes.py`,
`wx_geom.py`, `wx_entry.py` and `wx_canonical.py` were rerun from this folder with identical
output. The exact arithmetic is checked in Lean (module `CubicBlowupAtoms.WallsFourfold`).
