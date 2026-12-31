# omega1/: the wall g_b = 1 and the geometric point at small angles

BSD-3-Clause. Certificates behind Theorems `walls:thm:Y`(4) and `walls:thm:geometric`,
Remarks `walls:rem:picture`, and the paragraphs "The wall g_b = 1" and "The geometric point" of
`sec:suppA-walls`, all in the supplement, at the angles where the stated error bound eps_{-1} for
the phase of O(-1) is at least 1 (10°–30° at the wall, 20°–40° at t_kappa), together with 35°, 40°
and 45°. The statement they serve, that Omega(1)|_Y is stable wherever 0 < g_b < 1, is
Lemma `walls:lem:hearts`(4) and needs no computation.

The script runs with python-flint (arb ball arithmetic), sympy and mpmath:
`python -I omega1_cert.py [angles]` from this folder (default 10 15 20 25 30 35 40 45; at most 16
processes). It imports `walls_entry.py` and `cubic.py` from `../walls/` (certified central charges).
Outputs go to `output/`.

| script | what it does | paper labels | status | output | time |
|---|---|---|---|---|---|
| `omega1_cert.py` | Canonical natural path of the cubic threefold at 10°–45°: (1) a time t_1 from which the path is glued and the lift of Lemma `lem:phase-error` is the continuous one; (2) the lift of b = phi(O(-1)) continued down to t_lo by a certified cover of [t_lo, t_1] (Z_t(O(-1)) != 0 on each interval, ball arithmetic in t), with g_a > 0, g_b > 0, g_c > 2 on every interval, so T_gl can be taken to be t_lo; (3) a certified bracket [t_-, t_+] of the wall g_b = 1, with 0 < g_a < 1, g_c > 2 and the value of a - beta - 2 on it; (4) a certified bracket of the time t_kappa with kappa = b + 3, and the conditions (H), (S) at t_kappa rounded to seven decimals | `walls:thm:Y`(4) (rows t_b, g_c(t_b) - 3 at 10°–45°), `walls:thm:geometric` (t_kappa at 20°–40°; 45° agrees with `../walls/`), `walls:rem:picture`, `sec:suppA-walls` | certified: the wall at all eight angles, the geometric point at 20°–45°; at 10° and 15° there is no geometric point above t_lo ((H) fails at t_kappa, numerically) | `omega1_cert.txt`, `omega1_cert.json` | 5–7 min (8 processes; 10° dominates) |

Conventions as in `../walls/README.md`: error bounds of the supplement as stated (M = 1.061;
eta = 0.0330 t^(-2/3) + 0.00505 t^(-4/3)); a comparison that the enclosures do not decide counts as
failed. The script carries its own copy of `cubic.Zclass` for wide balls in t: the truncation order
is the one `cubic.Zclass` chooses at the midpoint, and the tail bound is evaluated for the ball
(the stopping rule of `cubic.Zclass` compares balls and does not terminate for a wide ball).

At 40° and 45° the brackets of t_b and the values of a - beta - 2 agree with
`../walls/output/walls_tb.txt` to the printed digits, and at 45° t_kappa and the margin of (S) agree
with `../walls/output/walls_path.txt`. The outputs were regenerated from this folder with identical
results.
