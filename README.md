# Pointwise convergence of Fourier sums over parabolic rectangles in Lean

A Lean 4 / Mathlib formalization of $L^p$ maximal inequalities, for all $1 < p < \infty$,
for Fourier partial integrals over the parabolic rectangles $[-t,t]\times[-t^2,t^2]$ on
$\mathbb{R}^2$ and for the corresponding Fourier partial sums over $[-n,n]\times[-n^2,n^2]$ on
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$, together with almost-everywhere convergence of
those sums.

The formalization follows the AI-generated companion note
[*Pointwise convergence of Fourier sums over parabolic rectangles*](paper/parabolic_fourier_sums.pdf)
([TeX source](paper/parabolic_fourier_sums.tex)).

## Trust base and axiom check

The four main theorems and three integrability lemmas depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`). There are no `sorry`s or
additional axioms anywhere in `RectangleFourierSum/`.

> **Note on vendored upstream files:** `Upstream/Carleson/ToMathlib/` contains unmodified
> copies of files from `fpvandoorn/carleson` (`530ee83c`), five of which contain 16 unused
> upstream `sorry`s (`Rearrangement.lean`, `Layercake.lean`, and `NoAtoms/{Basics,Defs,Prod}.lean`).
> These may emit `declaration uses 'sorry'` warnings during `lake build`, but none of them
> are used by the two-sided metric Carleson theorem or by this formalization. Running
> `lake env lean CheckAxioms.lean` verifies mechanically that none of the main theorems or
> integrability lemmas depend on `sorryAx` or any non-standard axiom.

In particular, none of the classical harmonic analysis results cited in the companion note
are taken as axioms. Built on top of Mathlib and two unmodified upstream Carleson libraries
(`Upstream/Carleson/` and `Upstream/CarlesonLT/`), the project proves from scratch:

* the one-dimensional Carleson–Hunt theorem on $L^p(\mathbb{R})$ for all $1 < p < \infty$;
* sparse domination for maximally modulated Calderón–Zygmund operators and Rubio de Francia
  weighted/vector-valued extrapolation;
* the concrete 2D Euclidean instantiation of the two-sided metric Carleson theorem for the
  parabolic diagonal;
* parabolic Littlewood–Paley theory, transference from $\mathbb{R}^2$ to $\mathbb{T}^2$,
  and Fejér density of trigonometric polynomials;
* restricted weak-type Marcinkiewicz interpolation and Hilbert-valued weak $(1,1)$ bounds.

## The main theorems

The four statements, and every definition they use, are in
[`RectangleFourierSum/Statements.lean`](RectangleFourierSum/Statements.lean). That file imports only Mathlib,
so it specifies what is proved without reference to the rest of the project. The
theorems proving them are in [`RectangleFourierSum/Final.lean`](RectangleFourierSum/Final.lean).

For a Schwartz function $f$ on $\mathbb{R}^2$ and $t > 0$, define

```math
S_t f(x) = \int_{[-t,t]\times[-t^2,t^2]} \widehat f(\xi)e^{2\pi i x\cdot\xi}\,d\xi,
\qquad M f(x) = \sup_{t>0}\lvert S_t f(x)\rvert.
```

On the torus, let $S_n f$ be the Fourier partial sum over integer frequencies with
$\lvert k_1\rvert\le n$ and $\lvert k_2\rvert\le n^2$, and let
$M_{\mathbb{T}}f=\sup_{n\ge1}\lvert S_n f\rvert$. For every real $p>1$, the project proves:

| Statement in `Statements.lean` | Theorem in `Final.lean` | Content |
|---|---|---|
| `ParabolicMaximalSchwartz` | `parabolic_maximal_schwartz` | $\lVert Mf\rVert_p\le C_p\lVert f\rVert_p$ for all Schwartz functions $f$ on $\mathbb{R}^2$. |
| `ParabolicMaximalLp` | `parabolic_maximal_lp` | The operators $S_t$ extend to $L^p(\mathbb{R}^2)$, and the maximal function of the extension satisfies an inequality of the same form. |
| `TorusParabolicMaximal` | `torus_parabolic_maximal` | $\lVert M_{\mathbb{T}}f\rVert_p\le C_p\lVert f\rVert_p$ for all $f\in L^p(\mathbb{T}^2)$. |
| `TorusParabolicAEConvergence` | `torus_parabolic_ae_convergence` | $S_n f\to f$ almost everywhere as $n\to\infty$, for all $f\in L^p(\mathbb{T}^2)$. |

All names are in the namespace `RectangleFourierSum`. Each constant depends only on $p$. The
Euclidean $L^p$ extension is linear almost everywhere, respects almost-everywhere
equality, agrees almost everywhere with the displayed integral on Schwartz functions,
and has almost-everywhere continuous trajectories in $t>0$.

The Fourier convention is $\widehat f(\xi)=\int f(x)e^{-2\pi i x\cdot\xi}\,dx$, with
Lebesgue measure. The Euclidean supremum is over all real $t>0$, and the
torus carries probability Haar measure. Maximal functions take values in
$[0,\infty]$; their finiteness almost everywhere follows from the bounds.

### Integrability

For the inputs in these theorems, the integrands defining the Schwartz Fourier
transform, the partial Fourier integral, and the torus Fourier coefficients are
integrable for every value of their parameters. The lemmas
`fourier2_integrand_integrable`, `parabolicPartial_integrand_integrableOn` and
`torusFourierCoeff_integrand_integrable` in
[`Final.lean`](RectangleFourierSum/Final.lean) establish this. Thus Mathlib's convention of
assigning zero to a non-integrable Bochner integral does not enter the statements.

## Building

Install [elan](https://github.com/leanprover/elan), then run these commands from the
repository root:

```sh
lake exe cache get                        # download the Mathlib build cache
lake build                                # build the project
lake env lean CheckAxioms.lean            # check the statements and the axioms
python3 scripts/check_statements_imports.py  # verify Statements.lean imports only Mathlib
python3 scripts/check_upstream_hashes.py     # verify vendored upstream SHA-256 digests
```

With the Mathlib cache downloaded, the build compiles only this project and the
upstream modules it uses; this takes about 20 minutes on a recent multi-core machine.

[`CheckAxioms.lean`](CheckAxioms.lean) checks the four theorem statements and the three
integrability signatures, and verifies that all seven proofs depend only on `propext`,
`Classical.choice` and `Quot.sound`. It fails with an error if any other axiom is used,
including `sorryAx`. The GitHub Actions workflow in
[`.github/workflows/build.yml`](.github/workflows/build.yml) runs the full build together
with all three verification checks. Root [`.gitattributes`](.gitattributes) preserves LF
line endings under `Upstream/` so raw SHA-256 verification matches across Linux, macOS,
and Windows.

Lean `v4.35.0` and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned
in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

## Paper-to-Lean roadmap

The Lean proof handles the four orientations through generalized tile classes.
The table maps sections of the companion note to the corresponding Lean modules.

| Companion note | Lean modules and results |
|---|---|
| §1 & Corollary 1.2 (Main statements, $L^p$ extension, torus transference & a.e. convergence) | [Statements.lean](RectangleFourierSum/Statements.lean), [Final.lean](RectangleFourierSum/Final.lean), [Analysis.lean](RectangleFourierSum/Analysis.lean), [LpTorus.lean](RectangleFourierSum/LpTorus.lean), [Assembly.lean](RectangleFourierSum/Assembly.lean) |
| §2 (Tile model, frequency freezing, fiberwise mass & arbitrary-subset tree estimate) | [Definitions.lean](RectangleFourierSum/Definitions.lean), [Grids.lean](RectangleFourierSum/Grids.lean), [Packets.lean](RectangleFourierSum/Packets.lean), [RoosReuse.lean](RectangleFourierSum/RoosReuse.lean), [GeneralModel.lean](RectangleFourierSum/GeneralModel.lean), [GenModelTreeCore.lean](RectangleFourierSum/Discretization/GenModelTreeCore.lean) |
| §3 (Sharp parabolic split, global 2D energy decomposition, stopping-square fiber transfer) | [Energy.lean](RectangleFourierSum/Energy.lean), [Fibers.lean](RectangleFourierSum/Fibers.lean), [Arithmetic.lean](RectangleFourierSum/Arithmetic.lean), [GenModelCore.lean](RectangleFourierSum/Discretization/GenModelCore.lean), [GenModelTreeCore.lean](RectangleFourierSum/Discretization/GenModelTreeCore.lean) |
| §4 (Exceptional set, 2D Marcinkiewicz function, $2m$-th moment high-energy tail for $T^{\mathrm{rem}}$) | [Packing.lean](RectangleFourierSum/Packing.lean), [Remainder.lean](RectangleFourierSum/Remainder.lean), [MaximalCore.lean](RectangleFourierSum/MaximalCore.lean), [GenModelTree.lean](RectangleFourierSum/Discretization/GenModelTree.lean) |
| §5 (Glued energy filtration, layer summation, interpolation & final assembly) | [Completion.lean](RectangleFourierSum/Completion.lean), [Maximal.lean](RectangleFourierSum/Maximal.lean), [GenModelTree.lean](RectangleFourierSum/Discretization/GenModelTree.lean), [Assembly.lean](RectangleFourierSum/Assembly.lean) |
| §6 (Parabolic Littlewood–Paley, 1D Carleson–Hunt, vector-valued bounds, diagonal, discretization) | [CarlesonHunt.lean](RectangleFourierSum/CarlesonHunt.lean), [VectorValued.lean](RectangleFourierSum/VectorValued.lean), [LpTorus.lean](RectangleFourierSum/LpTorus.lean), [Diagonal.lean](RectangleFourierSum/Diagonal.lean), [AnnularCutoff.lean](RectangleFourierSum/Discretization/AnnularCutoff.lean), [PacketFrame.lean](RectangleFourierSum/Discretization/PacketFrame.lean), [ConeDiscretization.lean](RectangleFourierSum/Discretization/ConeDiscretization.lean) |

The cone-discretization proof and the four-orientation model-bound proof import a shared
model core and compile in parallel; [Discretization.lean](RectangleFourierSum/Discretization.lean)
combines their conclusions.

## File overview

| File | Content |
|---|---|
| [Statements.lean](RectangleFourierSum/Statements.lean) | The four main statements and the definitions they use (Mathlib only). |
| [Definitions.lean](RectangleFourierSum/Definitions.lean) | Fourier characters, shifted dyadic cells, tiles, packet families, and shared instances. |
| [Grids.lean](RectangleFourierSum/Grids.lean) | Dyadic geometry, positive factorial-moment estimates, and stopping-cube bounds. |
| [MaximalCore.lean](RectangleFourierSum/MaximalCore.lean) | Cube and strong maximal functions. |
| [Arithmetic.lean](RectangleFourierSum/Arithmetic.lean) | Elementary inequalities for the tree estimates. |
| [Packets.lean](RectangleFourierSum/Packets.lean) | Wave packets and packet expansions. |
| [Energy.lean](RectangleFourierSum/Energy.lean), [Fibers.lean](RectangleFourierSum/Fibers.lean), [Packing.lean](RectangleFourierSum/Packing.lean), [Remainder.lean](RectangleFourierSum/Remainder.lean) | Energy and tree estimates, the fiber decomposition, packing, and remainder terms. |
| [RoosReuse.lean](RectangleFourierSum/RoosReuse.lean) | Packet estimates transferred from Roos's anisotropic Lacey–Thiele argument. |
| [Completion.lean](RectangleFourierSum/Completion.lean) | Bounds for the finite model operators. |
| [Analysis.lean](RectangleFourierSum/Analysis.lean) | The analytic reduction: `parabolic_maximal_conditional` derives the main conclusions from finite rational restricted bounds, interpolation, transference and density. |
| [Maximal.lean](RectangleFourierSum/Maximal.lean) | Maximal functions and restricted weak-type interpolation. |
| [CarlesonHunt.lean](RectangleFourierSum/CarlesonHunt.lean) | The one-dimensional Carleson–Hunt theorem for $1<p<\infty$. |
| [VectorValued.lean](RectangleFourierSum/VectorValued.lean) | Vector-valued bounds via sparse domination and Rubio de Francia weights. |
| [LpTorus.lean](RectangleFourierSum/LpTorus.lean) | Littlewood–Paley theory, transference to the torus, and density. |
| [Diagonal.lean](RectangleFourierSum/Diagonal.lean) | The diagonal term, via the two-sided metric Carleson theorem. |
| [GeneralModel.lean](RectangleFourierSum/GeneralModel.lean) | Generalized tile classes for the four orientations. |
| [Discretization/AnnularCutoff.lean](RectangleFourierSum/Discretization/AnnularCutoff.lean) | Annular cutoffs, band pieces, and decomposition of the rectangle multiplier. |
| [Discretization/PacketFrame.lean](RectangleFourierSum/Discretization/PacketFrame.lean) | Three-grid partitions, selector Fourier modes, packet frames, spatial tails, and smooth decoupling. |
| [Discretization/GenModelCore.lean](RectangleFourierSum/Discretization/GenModelCore.lean) | Generalized finite models, energy decompositions, Bessel bounds, and the remainder envelope. |
| [Discretization/GenModelTreeCore.lean](RectangleFourierSum/Discretization/GenModelTreeCore.lean) | Active/inactive splitting, slice-tree bounds, the four-term identity, and untruncated removal. |
| [Discretization/GenModelTree.lean](RectangleFourierSum/Discretization/GenModelTree.lean) | Frequency freezing, greedy removal, the glued filtration, slice-mass estimates, and the four-orientation model bound. |
| [Discretization/ConeDiscretization.lean](RectangleFourierSum/Discretization/ConeDiscretization.lean) | Packet representations of the cones and the passage from finite models to the continuous operator. |
| [Discretization.lean](RectangleFourierSum/Discretization.lean) | Combines the model bound and cone discretization for the analytic reduction. |
| [Assembly.lean](RectangleFourierSum/Assembly.lean) | Discharges the hypotheses of `parabolic_maximal_conditional`. |
| [Final.lean](RectangleFourierSum/Final.lean) | Proofs of the four main statements, and the integrability lemmas. |

## Upstream code

The formalization uses Joris Roos's anisotropic Lacey–Thiele formalization and the
collaborative metric Carleson project. `Upstream/` contains unmodified copies of
modules from these Apache-2.0 licensed projects. They compile unchanged with the Lean
and Mathlib versions pinned here:

* `Upstream/Carleson/`: the two-sided metric Carleson theorem from
  [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson), commit `530ee83c`;
* `Upstream/CarlesonLT/`: the anisotropic Lacey–Thiele argument from
  [roos-j/lean-lt-carleson](https://github.com/roos-j/lean-lt-carleson), commit `8dc5aac6`.

Their licenses are in [LICENSE-carleson](Upstream/LICENSE-carleson) and
[LICENSE-carlesonLT](Upstream/LICENSE-carlesonLT). The source records
[SOURCE-carleson.json](Upstream/SOURCE-carleson.json) and
[SOURCE-carlesonLT.json](Upstream/SOURCE-carlesonLT.json) give the upstream revisions
and LF-normalized SHA-256 file hashes.

## How this was made

The accompanying note was generated using Gemini 4 Neon over the course of two days.
After promising partial results on the first few attempts, I continued iterating with
minimal feedback (e.g. to focus on bi-parameter arguments and not just slicing) until
the arguments seemed to stagnate at a $\log\log\log N$ growth bound for the maximal
operator over the first $N$ rectangles. I then used Claude Fable 5.2 to critique the
partial proof, from which Gemini 4 Neon was able to complete the argument.

The Lean formalization was mostly generated by Claude Opus 5.5 from the companion note,
with planning and subsequent cleanup/auditing done by ChatGPT Astra 6, Gemini 4 Neon,
and Claude Fable 5.2. In particular, this README was also written by AI; I only checked
the formalized statements and that the Lean code compiles.

## License

Copyright 2026 Lars Becker. Licensed under the Apache License, Version 2.0; see
[`LICENSE`](LICENSE).
