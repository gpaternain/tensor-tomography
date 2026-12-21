# Tensor tomography on simple manifolds in arbitrary dimension and rank

*Developed and written with OpenAI’s ChatGPT and Codex*  
**Under the mathematical direction of Gabriel P. Paternain**

[Full manuscript (PDF)](one_patch_full_v2.pdf) · [LaTeX source](one_patch_full_v2.tex) · [Lean sources](LocalAB/src) · [Verification report](CleanBuild990/README.md) · [Rebuild instructions](CleanBuild990/REBUILD.md)

Which symmetric tensors integrate to zero along every maximal geodesic of a compact simple Riemannian manifold? Theorem 1.1 of the manuscript gives the answer for smooth tensors in dimension $n\geq 2$. For $m\geq 1$,

$$
I_m f=0 \quad\Longleftrightarrow\quad f=d^s a,\qquad a|_{\partial M}=0,
$$

where $a$ is a smooth symmetric tensor of rank $m-1$ and $d^s$ is the symmetrized covariant derivative. Thus $I_m$ is injective on solenoidal tensors. For functions the kernel is trivial.

## Reading the proof

Section 2 reduces the global problem to two local statements on the unit sphere bundle. Theorem A gives angular analyticity at a point of a lifted geodesic from regularity along the punctured segment. Theorem B uses that analyticity to continue a local tensor representation from one side of a hypersurface. Sections 3–7 prove the local results. Section 8 explains how the mathematical statements correspond to the Lean declarations.

## How the work was done

This manuscript is the outcome of an extended mathematical investigation conducted with OpenAI’s ChatGPT and Codex. Their contributions include the discovery and development of proofs, the preparation of the manuscript and the construction of the accompanying Lean formalization. G. P. Paternain directed the investigation, proposed and critically examined mathematical strategies, and reviewed the correspondence between the formal statements and their mathematical formulations.

## What Lean checks

| Result | Scope | Lean declaration |
| --- | --- | --- |
| A. Angular analyticity | Local, $n\geq 2$ | [Positive rank](LocalAB/src/ABMetric.lean#L34) · [Functions](LocalAB/src/ABMetric.lean#L80) |
| B. Continuation from one side | Local, $n\geq 2$ | [Positive rank](LocalAB/src/ABMetric.lean#L58) · [Functions](LocalAB/src/ABMetric.lean#L94) |
| Kernel characterization | Simple ball, $n\geq 3$, $m\geq 1$ | [KConverse.lean](LocalAB/src/KConverse.lean#L90) |
| Solenoidal injectivity | Simple ball, $n\geq 3$, $m\geq 1$ | [KSolenoidal.lean](LocalAB/src/KSolenoidal.lean#L100) |
| Injectivity on functions | Simple ball, $n\geq 3$ | [KScalar.lean](LocalAB/src/KScalar.lean#L19) |

The local statements hold in Riemannian coordinates for an arbitrary smooth metric. The global statements assume a [simple metric](LocalAB/src/IAMetric.lean#L49) and tensor coefficients smooth on a neighborhood of the closed unit ball. See the definitions of a [boundary chord](LocalAB/src/IABoundary.lean#L21) and the [ray integral](LocalAB/src/KInput.lean#L60).

The passage to a ball chart, smooth extension across the boundary, the global theorem for surfaces and the square-integrable version are outside the formalization.

A short [rank-two example in dimension three](CleanBuild990/RankTwo3D/RankTwo3D.lean) writes out the integral and specializes the general theorems. Lean also prints the complete [global statements](CleanBuild990/Ranks/statements.txt) and [local statements](CleanBuild990/LocalAB/statements.txt).

## Reproducing the verification

The [clean build](CleanBuild990/README.md) compiled all 990 modules with Lean 4.19.0 and [pinned dependencies](CleanBuild990/Run/environment.txt). The first 967 modules give the global result. The last 23 add the separate local theorems. The [kernel replay](CleanBuild990/LocalAB/replay.log) and [dependency audit](CleanBuild990/LocalAB/dependencies.log) passed. The audit found only propositional extensionality, classical choice and quotient soundness.

**Check the files and saved reports.** Run the following from the repository root on a Mac with Python 3.9 or later. These commands do not run Lean.

~~~sh
shasum -a 256 -c SHA256SUMS
(cd CleanBuild990 && shasum -a 256 -c SHA256SUMS)
python3 -I LocalAB/verify.py check
~~~

**Build from source.** Unpack the [reproduction kit](CleanBuild990/TT-clean-990.zip) and follow the [instructions](CleanBuild990/REBUILD.md). The kit contains both original source archives and the scripts for a fresh build, kernel replay and comparison with the recorded reports. The recorded run reused an installed Lean toolchain and a built Mathlib checkout. It started with no compiled project modules.

The [source guide](LocalAB/README.md) accompanies the original archive and describes its earlier incremental run. The [clean-build report](CleanBuild990/README.md) documents the subsequent full rebuild.

## Licences

- **Software.** The original Lean code, verification programs and build scripts, including their copies in the reproduction kit, are available under the [BSD 3-Clause License](LICENSE). External dependencies retain their own licences.
- **Manuscript.** The full manuscript and its LaTeX source are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([licence text](LICENSE-MANUSCRIPT.txt)). Please retain the credit below, link to the licence and indicate any changes.

### Suggested citation

*Tensor tomography on simple manifolds in arbitrary dimension and rank*. Companion manuscript and Lean 4 formalization. Developed and written with OpenAI’s ChatGPT and Codex under the mathematical direction of Gabriel P. Paternain. [Project repository](https://github.com/gpaternain/tensor-tomography).
