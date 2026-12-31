# CubicBlowupAtoms: Lean 4 formalization for "Atoms of cubic threefolds and fourfolds under blow-up"

<!-- ZENODO DOI: badge of the version DOI of this release goes here -->

This repository accompanies

<!-- ARXIV ID: replace "(arXiv identifier to follow)" with [arXiv:NNNN.NNNNN](https://arxiv.org/abs/NNNN.NNNNN) -->
> M. Raugas, *Atoms of cubic threefolds and fourfolds under blow-up*
> (arXiv identifier to follow), the follow-on paper to
> [arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v4).

It holds the Lean 4 checks of the paper's exact statements, the paper and its supplement, and
the scripts and certificates of its computer-assisted steps.

| Folder | Contents | Licence |
|---|---|---|
| `CubicBlowupAtoms/`, `CubicBlowupAtoms.lean` | the Lean library (on Mathlib, Tau Ceti and `K3Atoms`) | Apache-2.0 (`LICENSE`) |
| `papers/` | the paper (`cubic-blowup-atoms-v1.pdf`) and its supplement (`cubic-blowup-atoms-v1-supplement.pdf`), whose §S.1 is the detailed status of the formalization | (see arXiv) |
| `numerics/` | the paper's Python scripts, reference outputs, certificates and their checkers (the ancillary files of the paper) | BSD 3-Clause (`numerics/LICENSE`) |
| `docs/` | results map (`APRIME-RESULTS-MAP.md`) and the GitHub Pages site | Apache-2.0 |
| `scripts/` | axiom check, results-map generator | Apache-2.0 |

Every theorem is checked by Lean's kernel. There is no `sorry`, and no axiom beyond Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`).

## Relation to arXiv:2608.12191v4 and k3-atoms-lean

The paper continues arXiv:2608.12191v4, which treats the cubic fourfold itself, and is built on
it. The formalization of v4 is
[k3-atoms-lean](https://github.com/mark-raugas/k3-atoms-lean), release 4.0.0
([doi:10.5281/zenodo.25771546](https://doi.org/10.5281/zenodo.25771546)), which release 4.1.0
([doi:10.5281/zenodo.25842383](https://doi.org/10.5281/zenodo.25842383)) (tag `k3atoms-4.1.0`) ports to the Lean module system without changing any statement. This
repository does not copy it: it requires release 4.1.0 as a Lake package, pinned to that tag (`lakefile.toml`,
`lake-manifest.json`), and its modules import the modules of the release that they use through
the dependency, for example `K3Atoms.KuzA2Lattice`, `K3Atoms.NaturalSOD`, `K3Atoms.Reduction` and
`K3Atoms.BesselK0Gap`. The linear algebra of Lemma 5.11 (the asymptotics of a simple eigenvalue)
is `K3Atoms.SimpleEigenvalue` of the release itself. None of the modules here is part of the
release.

**Module names.** The modules of this repository are named `CubicBlowupAtoms.*`; their
declarations keep the namespaces `K3Atoms.*` (for example, `K3Atoms.Transport.cor_rays` is in the
module `CubicBlowupAtoms.Transport`). The dependency's library `K3Atoms` owns every module name
`K3Atoms.*`, so a second package cannot add modules under that name.

## What is formalized

Mathlib and Tau Ceti have no derived categories of coherent sheaves, semiorthogonal
decompositions or concrete stability conditions. Tau Ceti has slicings, stability conditions on
triangulated categories and the topology on their space, which carry the stability-condition
arguments. The checks are therefore of two kinds, as described in the paper (§1,
"Formalization", and Appendix A, "Formalization"; the detailed status, result by result, is §S.1
of the supplement to the paper, in `papers/`):

* **Proved outright.** Algebraic identities and elementary arguments: the toric rings,
  intersection numbers and Euler pairings of the blow-ups, the spectra, resultants,
  discriminants and thresholds, the Newton polygons and indicial data of the quantum
  differential operators, with certificates for the `𝒟`-modules as identities of symbols, the
  class identities and lattice checks, the linear algebra of the natural decompositions and of
  the mutation rule on every admissible ray, the braid relations of the transport, the
  monotonicity of the `ℙ¹` gap in the angle for the actual `K₀` and `I₀`, and the exact steps of
  the lemmas listed in the paper.
* **Proved in an abstract model** whose fields, taken as hypotheses, are the cited categorical
  inputs and the steps of the paper that are not formalized: the categorical steps of
  Hypotheses (G₃) and (G₄), of the walls before entry and of the natural paths of the cubic
  fourfold, and the entry theorem with its transport over parameters and directions and to
  complex parameters.

The analytic steps and the ball-arithmetic certifications are not formalized; where a Lean
statement uses a certified value, it takes it as a hypothesis. The module docstrings say which
kind each result is, what is taken as input, and what is not formalized.

## Results map

[`docs/APRIME-RESULTS-MAP.md`](docs/APRIME-RESULTS-MAP.md) lists, by section of the paper, every
result whose label a Lean docstring cites (the docstrings name the results by their LaTeX labels,
such as `tr:thm:transport`), with the declarations, their module and a status: *proved
outright*, *proved from hypotheses*, *hypothesis* (a hypothesis structure or one of its fields)
or *definition*. The results are numbered as in the paper, and those of the supplement are cited
as "Supplement §S.n" (the paper's own supplementary appendices are S1, S2, …, without a dot). It
is generated by `scripts/aprime_results_map.py` from the TeX sources of the paper and its
supplement.

| Section of the paper | Main modules (`CubicBlowupAtoms.*`) |
|---|---|
| §4 Cubic fourfolds and cubic threefolds | `G3Holds`, `G4Classes`, `G4Clifford`, `G4Holds`, `G4Natural`, `G4OMinusOne`, `GluingWindows`, `KrzPlane` |
| §6 Blow-ups: the method | the `GeneralCentres*` and `Rays*` modules, `Transport`, `EntryOpenScope` |
| §7 The toric model | `BlowupToricFamily` |
| §8 The blow-up of a point | the `BlowupPoint*` and `BlowupThreefold*` modules, `BlowupAlgebraCertPoint` |
| §9 The blow-up of a line | the `BlowupLine*` modules other than `BlowupLineThreefold`, `BlowupAlgebraCertLine` |
| §10 The blow-up of a plane | the `BlowupPlane*` modules |
| §11 The blow-up of a cubic threefold along a line | `BlowupLineThreefold`, `TransportLineThreefold` |
| §12 Complex parameters | `Transport`, `EntryOpenScope`, `TransportLineThreefold` |
| Supplement §S.7, §S.9–§S.12 Entry and walls | `EntryTimeExplicit`, `WallsBeforeEntry`, `WallsOmegaStable`, `WallsFourfold` |
| Supplement §S.8 The models | `GapAngle`, `GapAngleModels`, `ProductPathLimit` |
| Supplement §S.13–§S.14 Further centres | `GeneralCentresCubicSurface`, `GeneralCentresE6`, `GeneralCentresCharges` |
| Supplement §S.17 Comparison with the gluing theorems of Karube–Robotis–Zuliani | `GluingWindows` |

## Building

Install Lean with [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`),
[Mathlib](https://github.com/leanprover-community/mathlib4),
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[k3-atoms-lean](https://github.com/mark-raugas/k3-atoms-lean) (`lake-manifest.json`) are pinned,
at the same toolchain, Mathlib and Tau Ceti as k3-atoms-lean 4.1.0, so the prebuilt caches of
Mathlib and Tau Ceti apply. Then

    lake exe cache get                  # clone the dependencies, download prebuilt Mathlib
    lake cache get --package=TauCeti    # download prebuilt Tau Ceti (rerun if it exits with an error)
    lake build CubicBlowupAtoms

The modules of `K3Atoms` that this library imports are compiled from source.

**Download size.** This is large. Mathlib with its prebuilt files takes about 8 GB in
`.lake/packages`; the Tau Ceti clone about 1.8 GB, and its prebuilt files about 3.7 GB more in
Lake's cache under `~/.elan`. Plan for some 15 GB of disk. Without the two cache steps,
`lake build` compiles Mathlib and the imported part of Tau Ceti from source, which takes hours.

## Checking

**Axioms.**

    scripts/check_axioms.sh

builds the library, prints the axioms used by every declaration of the modules
`CubicBlowupAtoms.*`, and ends with `checked N declarations in CubicBlowupAtoms.*: OK` (exit
status 0), or lists the declarations that use `sorryAx` or any other axiom (exit status 1). The
axioms of a declaration include those of everything it uses, in `K3Atoms` and the libraries.

**Results map.** With the paper's `main.tex`, `v4-labels.tex` and `supplement.tex` (in the same
folder) and the `main.aux` and `supplement.aux` of LaTeX runs on them,

    python3 scripts/aprime_results_map.py main.tex --aux main.aux --supplement-aux supplement.aux \
        --map docs/APRIME-RESULTS-MAP.md

regenerates the map.


## Numerics

`numerics/` holds the code for the paper's computer-assisted steps, with reference outputs,
certificates and their checkers: the ancillary files of the paper, apart from the supplement,
which is in `papers/` as `cubic-blowup-atoms-v1-supplement.pdf` (`numerics/README.md` calls it
`supplement.pdf`). See `numerics/README.md` for the setup and the folder of each result. Nothing
in `CubicBlowupAtoms/` relies on them.

## Related papers and repositories

* [k3-atoms-lean](https://github.com/mark-raugas/k3-atoms-lean): the formalization of
  arXiv:2608.12191v4, a dependency of this repository.
* A companion paper on the cubic oscillator will have its own repository.

## Citation

Cite the paper, and for the code this repository.
<!-- ARXIV ID: replace the note in the @article entry with eprint/archivePrefix fields -->
<!-- ZENODO DOI: add a doi field with the version DOI of this release to the @software entry -->

    @article{Raugas:CubicBlowupAtoms,
      author        = {Mark Raugas},
      title         = {Atoms of cubic threefolds and fourfolds under blow-up},
      year          = {2026},
      note          = {arXiv identifier to follow}
    }

    @software{CubicBlowupAtomsLean,
      author    = {Mark Raugas},
      title     = {CubicBlowupAtoms: Lean 4 formalization of
                   ``Atoms of cubic threefolds and fourfolds under blow-up''},
      version   = {1.0.0},
      year      = {2026},
      url       = {https://github.com/mark-raugas/cubic-blowup-atoms-lean}
    }

The formalization of arXiv:2608.12191v4 that this repository depends on is cited as

    @software{K3AtomsLean,
      author    = {Mark Raugas},
      title     = {K3Atoms: Lean 4 formalization of arXiv:2608.12191v4},
      version   = {4.1.0},
      year      = {2026},
      publisher = {Zenodo},
      doi       = {10.5281/zenodo.25842383},
      url       = {https://github.com/mark-raugas/k3-atoms-lean}
    }

## License

Copyright 2026 Mark Raugas.

The Lean code, scripts and documentation are licensed under the Apache License, Version 2.0
(`LICENSE`), the licence of Mathlib and Tau Ceti, so that results can move into those libraries.
The code in `numerics/` is licensed under the BSD 3-Clause License (`numerics/LICENSE`). The
paper and its supplement in `papers/` are distributed on arXiv under the arXiv licence.

See `NOTICE`.
