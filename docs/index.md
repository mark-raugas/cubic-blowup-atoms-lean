---
layout: home
title: Overview
---

This repository holds the Lean 4 formalization for the paper

<!-- ARXIV ID: replace "(arXiv identifier to follow)" with [arXiv:NNNN.NNNNN](https://arxiv.org/abs/NNNN.NNNNN) -->
> Mark Raugas, *Atoms of cubic threefolds and fourfolds under blow-up*
> (arXiv identifier to follow).

Besides the Lean, it contains the paper and its supplement (`papers/`) and the scripts and
certificates of its computer-assisted steps (`numerics/`, BSD 3-Clause), the paper's ancillary
files.

<!-- ZENODO DOI: version DOI of this release goes here -->

The source code is on [GitHub](https://github.com/mark-raugas/cubic-blowup-atoms-lean).

## The work

The paper examines the selection rule along quantum central charge paths for blow-ups of cubic
threefolds and fourfolds: along the quantum central charge of the blow-up, no stable object
should bind the Kuznetsov component to the sectors the blow-up creates. For a cubic fourfold
this is the protection under blow-up of its K3 Hodge atom. The paper proves the rule for the
blow-ups of a cubic fourfold at a point and along a line, along a plane when the fourfold is
very general among the cubics containing one, and for the blow-ups of a cubic threefold at a
point and along a line.

## How it relates to arXiv:2608.12191v4

The paper is the follow-on to
[arXiv:2608.12191](https://arxiv.org/abs/2608.12191) (v4), *K3 atoms of the cubic fourfold and
the BPS structure of the Painlevé I determinant line*. That paper treats the cubic fourfold
itself: it formulates the selection rule, proves the sectoriality and entry criteria and entry
along the glued quantum paths, and works out the solvable models. It does not treat the
blow-ups. The present paper recalls what it uses from v4 and proves the rest: the blow-ups, the
general centres, the extension to every generic ray, the transport over parameters and
directions and to complex parameters, Hypotheses (G₃) and (G₄), the walls before the entry time,
explicit entry times, and quantitative forms of the statements on the models.

The Lean follows the same split. The formalization of v4 is
[k3-atoms-lean](https://github.com/mark-raugas/k3-atoms-lean), release 4.0.0
([doi:10.5281/zenodo.25771546](https://doi.org/10.5281/zenodo.25771546)), which release 4.1.0
([doi:10.5281/zenodo.25842383](https://doi.org/10.5281/zenodo.25842383)) ports to the Lean module system without changing any statement. This repository requires
release 4.1.0 as a Lake package, pinned to its tag `k3atoms-4.1.0`, and does not copy it: the modules
here import the modules of v4 that they use (for example `K3Atoms.NaturalSOD`,
`K3Atoms.Reduction`) from that release, so every result checked there is available here, and none
of the modules here is part of it. The linear algebra of Lemma 5.11 (the asymptotics of a simple
eigenvalue) is `K3Atoms.SimpleEigenvalue` of the release itself.

The modules of this repository are named `CubicBlowupAtoms.*`, since the dependency's library
`K3Atoms` owns the module names `K3Atoms.*`. Their declarations keep the namespaces `K3Atoms.*`:
for example, `K3Atoms.Transport.cor_rays` is in the module `CubicBlowupAtoms.Transport`.

A companion paper on the cubic oscillator will have its own Lean repository.

## What is checked

Every Lean theorem here is checked by Lean's kernel. There is no `sorry`, and no axiom beyond
Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The code builds on
[Mathlib](https://github.com/leanprover-community/mathlib4), on
[Tau Ceti](https://github.com/TauCetiProject/TauCeti), a Lean library for research-level
mathematics, and on k3-atoms-lean.

Some of the mathematics the paper uses is not yet in these libraries, notably derived
categories of coherent sheaves. A result is therefore one of two kinds:

- **Proved outright**, from the libraries alone.
- **Proved in a model**, where results from the literature that the libraries do not contain,
  and the categorical and analytic steps of the paper that are not formalized, are fields of a
  named hypothesis structure, never axioms.

The docstring of each module says which kind each result is and what it takes as input. The
paper's Appendix A, "Formalization", summarises the status, and §S.1 of its supplement
(`papers/`), "Formalization: detailed status", goes through the results one by one, including
what is not formalized (the analytic steps and the ball-arithmetic certifications).

## Tied to the paper

The [results map](APRIME-RESULTS-MAP.html) lists, section by section of the paper, the results
that Lean declarations are tied to, with the status of each: *proved outright*, *proved from
hypotheses*, *hypothesis* (a hypothesis structure or one of its fields) or *definition*. It
uses the numbering of the paper, and cites the sections of the supplement as "Supplement §S.n".
The docstrings name the results by their LaTeX labels, such as `tr:thm:transport`; a script
regenerates the map from the TeX sources of the paper and its supplement.

## Building the Lean

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The repository
pins the Lean version (`lean-toolchain`), Mathlib, Tau Ceti and k3-atoms-lean (`lakefile.toml`,
`lake-manifest.json`), so elan installs the right Lean automatically.

```
git clone https://github.com/mark-raugas/cubic-blowup-atoms-lean
cd cubic-blowup-atoms-lean
lake exe cache get                  # prebuilt Mathlib
lake cache get --package=TauCeti    # prebuilt Tau Ceti
lake build
```

The two cache commands download prebuilt libraries instead of compiling them; the modules of
k3-atoms-lean that this library imports are compiled from source. If the Tau Ceti command exits
with an error after downloading, run it again. Plan for about 15 GB of disk.

To check that no unexpected axioms are used:

```
bash scripts/check_axioms.sh
```

## Numerics

The folder `numerics/` holds the paper's Python scripts for its computer-assisted steps, with
reference outputs, certificates and their checkers; they are also the ancillary files of the
paper. Its README explains the setup and which folder checks which result.

## License

The Lean code is licensed under the Apache License 2.0, the licence of Mathlib and Tau Ceti, and
the numerics under the BSD 3-Clause License; the paper and its supplement are distributed on
arXiv under the arXiv licence. See the `LICENSE` and `NOTICE` files in the repository.
