# blowup-algebra/: the computer algebra of the point and line blow-ups

Scripts for the exact computer algebra in the proofs of Lemma `lem:blp-H0` (point blow-up) and
Lemma `lem:bll-H0` (line blow-up), supplementary appendices `subsec:suppA-newton`,
`subsec:suppA-algebra` and `sec:suppA-line-algebra`, and the event polynomials of Lemma
`lem:bll-rootgeom` (appendix `sec:suppA-line-roots`). All computations are exact over `Q`,
`Q(y, s)`, `Q(Q1, Q2)` or `Q[s]`, except the root enclosures of `bll_events.py`, which are in ball
arithmetic. Requirements: Python 3.12, python-flint 0.9.0, SymPy. Run from this folder with
`python -I`; every script writes into `output/` (or prints, as noted). Each takes seconds unless
stated.

```
python -I blp_spectrum.py > output/blp_spectrum.txt
python -I blp_h0.py       > output/blp_h0.txt        # about 20 s
python -I bll_h0.py                                  # output/bll_h0.txt, output/L9_line.txt
python -I bll_qde_fit.py 1/10 16 > output/bll_qde_fit_1_10.txt   # about 20 s
python -I bl_n1_ansatz.py                            # output/bl_n1_ansatz.txt
python -I blp_cert.py                                # output/blp_cert.txt, output/blp_cert.json
python -I bll_cert.py                                # output/bll_cert.txt, output/bll_cert.json (needs L9_line.txt)
python -I bll_events.py                              # output/bll_events.txt
python -I lean_cert_gen.py point|line-nf             # Lean statements from the certificates (stdout)
```

| script | paper | what it computes |
|---|---|---|
| `blp_spectrum.py` | `lem:blp-spectrum` | Batyrev ring of `Bl_p X` over `Q(s)`, characteristic polynomial `lambda^2 P_s(lambda^3)/(1-4s)^2`, ranks `7`, `6`, discriminant, the resultants `Res_U(P_s(U), P_s(-U))` and `Res_U(P_s(U), P_s(-8U))` and the real roots of the cubic factor |
| `blp_h0.py` | `lem:blp-H0`(1),(2); `subsec:suppA-newton`, `subsec:suppA-algebra` | the GKZ operators `P1`, `P2` on the I-series (to total degree 14); normal forms in `M = D/(DP1 + DP2)` on the ten standard monomials and integrability; `N = K n1 + K th_y n1` stable; symbol `x^3(x - 2E)` of `n1` and its annihilator `L.H*(B)`; the complement determinant `2(4s-1)(4s+3)`; the cyclic determinant; the coefficients `p_k` of `L_s`; `L_s` maps the series into `Ann(L)`; Newton polygon, indicial and edge polynomials, the exponent `nu = -2` and its resultant |
| `bll_h0.py` | `lem:bll-H0`(1)-(3); `sec:suppA-line-algebra` items 1-7 | the same for `Bl_l X`: GKZ operators (to total degree 10), the twelve normal forms (polynomial, integrable), `n1`, `N` stable, determinant `72`, symbols spanning `Ann(L)`, `M9`; the cyclic determinant on the Euler line (top coefficient `-3^10 Delta_l`); `L9` over `Z[s][w]` (written to `output/L9_line.txt`) and its check on the w-series at `s = 1/10, 1/3, 2` (to `w^60`); comparison with the fitted operator at `s = 1/10`; vertex, edge and indicial polynomials, the resonance `chi_1(1) = 0`, the sextic and `Res_c(P_s(-c), sigma_s)`; `th_s [1] = sum r_k th_w^k [1]` with `r_k(infinity)` (`lem:bll-zero`(3)); the Krylov gcd `2^-32 Delta_l` |
| `bll_qde_fit.py` | `sec:suppA-line-algebra` item 3 (last sentence) | the operator at `s = 1/10` found independently, as the kernel of an exact linear system on the w-series (one-dimensional at w-degree 20) |
| `bl_n1_ansatz.py` | `sec:suppA-line-algebra` item 2; `lem:blp-H0`(1) | uniqueness of `n1`: in the ansatz space (coefficients of degree `<= 1` in the Novikov variables, the stated monomials) the operators with `L.(n I) = 0` form a space of dimension `<= 1`, by the exact linear conditions up to total degree 6, 8, 10, 12, and the kernel is spanned by `n1`; with the exact argument of the paper (`n1` kills the charges) it is exactly one-dimensional |
| `weyl_cert.py` | (module) | operators in two Euler operators, fraction-free reduction with cofactors, and an independent check of every certificate through symbols (an operator acts on `u^a v^b` by multiplication by its symbol) |
| `blp_cert.py` | `lem:blp-H0`(1); `subsec:suppA-algebra` | certificates `d T = sum C_k o G_k` with polynomial cofactors: the 20 normal forms; `th_y^2 n1`, `th_s n1`, `th_s th_y n1` in `D n1 + D th_y n1 + DP1 + DP2` (stability of `N`); `2(4s-1) L_s` in `D n1 + D th_y n1 + DP1 + DP2` |
| `bll_cert.py` | `lem:bll-H0`(1); `sec:suppA-line-algebra` items 1, 2, 6 | the 24 normal forms (no denominators); `th_1^3 n1`, `th_2 n1`, `th_2 th_1 n1`, `th_2 th_1^2 n1` in `N + DP1 + DP2`; `4 t^19 L9` in `D n1 + D th_1 n1 + D th_1^2 n1 + DP1 + DP2` in the coordinates `Q1 = t^2`, `Q2` (on the Euler line `t = w`) |
| `bll_events.py` | `lem:bll-rootgeom`; `sec:suppA-line-roots` | the event polynomials: `E(s, y)`, `Q(s, y)`, the factorisations of `disc_y E`, `disc_y Q`, `R_E`, `R_Q` (factors `F76`, `F90`, `F182`, `F186`, `G14`, `F32`, `q4`, `q6`), exact root isolation of the fourteen events in `(0, s_+)`, one rigorous evaluation per interval and Smith's theorem at each event |
| `lean_cert_gen.py` | (tool) | prints the Lean statements of the certificates of `blp_cert.json` (`point`) and `bll_cert.json` (`line-nf`); `line-op` prints those of the operator `L9`, which are too large for `ring` and are not part of the Lean library |

Lean (library `CubicBlowupAtoms` in the repository of the paper): `CubicBlowupAtoms.BlowupAlgebraCert` (the symbol calculus),
`CubicBlowupAtoms.BlowupAlgebraCertPoint` (normal forms, stability of `N`, membership of `L_s` and its
identification with the coefficients `p_k`) and `CubicBlowupAtoms.BlowupAlgebraCertLine` (normal forms and
stability of `N` for the line). The root counts of the event polynomials of `lem:bll-rootgeom` are in
`CubicBlowupAtoms.BlowupLineRoots`, the finite data of the Newton polygons in `CubicBlowupAtoms.BlowupPointODE` and
`CubicBlowupAtoms.BlowupLineODE`.

Not certified in Lean: the independence of the standard monomials (integrability), the ranks of the
quotients and the identification of their solutions with the charges, the cyclic determinants, the
membership of the line operator `L9` (the certificate is in `output/bll_cert.json`, checked here by two
independent computations), the eliminations that produce `F76`, `F90`, `F182`, `F186` and the ball
arithmetic.
