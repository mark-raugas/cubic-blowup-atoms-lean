# plane/h3/: the atom hypothesis (H3) of Bl_P X (Theorem 10.3, Appendix S12)

BSD-3-Clause scripts. Run with `python -I` from this folder (python-flint, sympy, mpmath, numpy). They import
`../qcc_plane.py`, `../ringY.py`, `../spectrum_names.py` and read `../output/L9_plane.txt`. Outputs go to `output/`.

| script | what it does | status | time |
|---|---|---|---|
| `sigma_ode.py` | GKZ operators P1, P2, n on G = Σ a_k(σ) w^{-k} (sympy): n[w⁰] gives 8σa₂ = −3ϑ(1+3ϑ)a₁, P1[w⁻¹] gives D a₁ = 0, D = 27ϑ(ϑ²−1/9) − 64σ(ϑ+1/2)³; Clausen f∓ = y∓², f₀ = y₋y₊; Gauss data at x = 1, t₂/t₁ = (2+√3)², the constants r, s and the isotropy identity; D = Sym² of the Gauss operator ϑ² − 1/36 − x(ϑ+1/4)² (exact) | exact + 50-digit checks | 1 s |
| `lattice_h3.py` | Ψ = L_O(−⊗O(1)) on K_num(A_X) (matrix, Ψ³ = 1, isometry, eigencovectors); duality (π*λ_i)^∨; χ(j_*O_E(E), π*λ_i); (−2)-classes with b = 2a; check of the local monodromies: Ψ^{±1}s_{λ₃}, s_{λ₃}Ψ^{±1} have char poly (λ+1)³, one Jordan block | exact (sympy, HRR) | 10 s |
| `loop_psi.py` | σ = 10⁻⁴e^{iφ}, moving ray ψ = 30° + φ/3: admissible for the 0-row (margin 22.25°), arg X₊ = 120.80°, Re(X₊e^{−5πi/6}) = 0.362 | certified (Smith discs) | 1 s |
| `loop_sigmac.py` | σ = 27/64 + 10⁻³e^{iφ}, ray 8°: roots simple, P₀ winds twice (Δarg = 4π), 4 slope flips, other directions ≥ 7.9° from ψ mod π; the four mutations of (E₃, A_X) give s_{λ₃} | certified + exact | 4 min |
| `zero_kappa.py` | high-precision ϖ(λ_i)(σ) at σ = 1/2000 … 1/100 (fit to the exact formal zero-block solutions of L9, t ≤ 240, ~10⁻²⁵), fit to f₋, f₀, f₊, all relations to 10⁻¹⁹, monodromy at σ_c = s_{λ₃} | numerical | 1 min |
| `h3_conditions.py` | Ω_σ in closed form on a σ-grid: Gram of (Re Ω, Im Ω), isotropy, orientation vs BLMS, Ω(λ₃); comparison with the fits of `../zero_sector_plane.py` and `zero_kappa.py` | numerical check | 1 s |
