# walls/: the walls before entry for the cubic threefold

BSD-3-Clause. Scripts behind section `walls:subsec:Y` of the supplement (Theorems `walls:thm:Y`,
`walls:thm:Y-entry`, `walls:thm:geometric`, Remarks `walls:rem:lifts`, `walls:rem:picture`) and
its subsection `sec:suppA-walls`. They run with python-flint (arb ball arithmetic), sympy
and mpmath: `python -I <script>` from this folder. `cubic.py` evaluates the quantum central
charges of the cubic threefold as certified balls (residue series with a rigorous tail bound).
Outputs go to `output/`.

| script | what it does | status | output | time |
|---|---|---|---|---|
| `walls_classes.py` | Classes of `i^!O`, `i^*O(-1)`, `i^!O(1)`, of the decaying objects `T(-2)|_Y`, `Omega(1)|_Y`, of the pieces of a skyscraper; the Euler form of `Ku(Y)` in the basis `v = [I_l]`, `w = [i^!O]/3` and its closed form; fourfold classes | exact | `walls_classes.txt` | 2 s |
| `walls_entry.py` | Sharp entry time of the cubic threefold (`n_a = n_b = 0`): bounds `T^-`, `T^+` with threshold 1, certified root of `g_a = 1`, monotonicity by Cauchy estimates, `g_b > 1`, the scaling; fourfold times with threshold 1 | certified | `walls_entry.txt`, `walls_entry.json` | 3 min |
| `walls_path.py` | Wall times of the canonical path (floating point); the conditions (H), (S) of Theorem `walls:thm:geometric` at `t_kappa`, certified where the stated error bounds are below 1 | numerical table; certified at 45, 50, 60, 70, 80, 89 degrees | `walls_path.txt` | 5 min |
| `walls_tb.py` | The wall `g_b = 1` of the canonical path: certified bracket of a time `t_b`, and the sign of `a - beta - 2 = g_c - 3` on the whole bracket (ball arithmetic in `t`) | certified at 40, 45-50, 55, 60, 70, 80, 85, 89 degrees (negative at 40, 45; positive from 46 on); not certified at 30 degrees, where `../omega1/` certifies it (with 10-25 and 35 degrees) | `walls_tb.txt`, `walls_tb.json` | 1 s |
| `independent/indep_contour.py` | Independent re-evaluation of the charges by contour quadrature in mpmath (45 digits), validated against `cubic.Zclass`: roots of `g_a = 1`, `t_kappa` and the margins of (H), (S), angle scan of (H), times of `walls:rem:picture`, phase of `Z(i^!O(1))`, gaps as `t -> 0`, the heart `P[beta, beta+1)` at `g_b = 1` | floating point | `independent/output/` | 25 min |

Conventions. Error bounds are those of the supplement, Lemmas `lem:exc-error` and `lem:atom-error`, with
the constants as stated there (`M = 1.061`; `eta = 0.0330 t^(-2/3) + 0.00505 t^(-4/3)`). A lift of
a phase is certified when the bound is below 1 (Lemma `lem:phase-error`). In `walls_path.py` the
first table is floating point, with lifts continued from `t = 3`.

The sign column of `walls_tb.txt` says whether the heart `P[beta, beta+1)` of Lemma `walls:lem:hearts`(2)
is glued just below `t_b`; the stability of `Omega(1)|_Y` there no longer depends on it
(Lemma `walls:lem:hearts`(4)), so the remark "not glued: open" at 40 and 45 degrees is superseded.

The outputs are those of the runs behind the paper; `walls_tb.py` and
`walls_classes.py` were rerun from this folder with identical output. The elementary phase
arithmetic is checked in Lean (module `CubicBlowupAtoms.WallsBeforeEntry`).
