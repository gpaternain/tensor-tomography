# Theorems A and B in local Riemannian coordinates

Start with [the four principal statements](src/ABMetric.lean) or the [types printed by Lean](Verification/statements.txt). The namespace is `OnePatch.Physical.Geometry.Contour.LocalAtlas`. To use the whole local development after compilation, import `ABPatch`.

| Declaration | Source rank | Conclusion |
| --- | --- | --- |
| `theoremA` | $m=k+1$ | One angular holomorphic extension jointly smooth in all variables |
| `theoremA_scalar` | $m=0$ | The same extension |
| `theoremB` | $m=k+1$ | A smooth symmetric rank $k$ tensor represents $u$ on a product neighborhood |
| `theoremB_scalar` | $m=0$ | $u$ vanishes on a neighborhood of the mark |

All four hold for an arbitrary smooth positive definite Riemannian metric on an open subset of a finite-dimensional real inner product space of dimension at least two. The fixed inner product serves to model a coordinate chart. The variable metric enters the geodesic equation. The assumptions involve no boundary, simplicity, curvature bound, or absence of conjugate points.

## How to read the statements

The base point and its velocity coordinates form a pair $p$. The first component of `field A U a z` is the unit velocity in base coordinates for the metric $A$ on $U$. The letter $a$ denotes the pole of the stereographic chart. [The chart construction](src/ABAtlas.lean) and [metric_coordinates](src/ABAtlasMetric.lean) give a chart and an integral curve through every metric unit vector. The arithmetic instance `Fact (dim E = dim E - 1 + 1)` used by the chart follows from the dimension bound. The [examples](Review/Examples.lean) instantiate it on a surface and in dimension three.

An expression of the form `∀ᶠ z in 𝓝 p, ...` means that the assertion holds throughout a neighborhood of $p$. In a product this contains a product of neighborhoods. Functions outside the relevant neighborhoods play no role. [TensorGerm](src/ABAtlasRegular.lean) requires an actual smooth symmetric tensor near the base point and equality on a neighborhood in the unit tangent bundle. The source only enters through its diagonal in the local transport equation. The statements allow arbitrary multilinear representatives of that diagonal.

[AngularBall](src/ABDefs.lean) puts the radius and a single extension before the quantifier over nearby base points. On this product the extension is jointly smooth over the reals and complex differentiable in the angular variable. Thus the radius is common to all orders of base differentiation. The coordinate norm on a finite product in Lean is the maximum norm. The patch results below accommodate other shapes, including the real trace of an ordinary Euclidean ball.

**Theorem A** assumes regularity on a punctured lifted geodesic. [The angular estimate](src/KMark.lean) gives the joint extension in homogeneous slope coordinates. [The forward change](src/ABForward.lean) returns to sphere coordinates by dividing transverse velocity components by the leading component and restoring the degree $k$ factor.

**Theorem B** assumes an extension, a smooth defining function with nonzero differential tangent to the marked velocity, and one regular direction over each nearby negative-side point. The direction may vary arbitrarily. [Interpolation](src/KPatchRegular.lean) uses analyticity on the full connected patch before decreasing the radius. [Tensor subtraction](src/ABTensor.lean) and [the reverse change](src/ABBackward.lean) give the extension required by [one-sided continuation](src/ContinuationFromExtension.lean). This proof has no punctured-trajectory assumption. See [ABPositive](src/ABPositive.lean) for both proofs in general analytic velocity charts.

[The scalar argument](src/ABScalar.lean) first writes $f$ as the diagonal of $fg$ on unit vectors. For B the rank-two conclusion gives a local one-form representing $u$. Apply rank one to $X(u^2)=2fu$ on the same angular ball. A linear form with constant square on an open subset of a unit sphere vanishes in dimension at least two.

## Stronger patch statements

The [fibrewise theorems](src/ABLocal.lean) allow the tensor identity, or vanishing at rank zero, to hold near a single direction for each fixed negative-side base point. The tensor and the open angular subset can both vary with the point. The [patch theorems](src/ABPatch.lean) allow any connected open real patch. Joint extension is needed only at the mark, with fibrewise real analyticity on the rest of the patch. The lemma `extension_on_patch` derives both conditions from an extension on any open complex neighborhood of that patch.

[Complexification](src/ABComplexify.lean), [composition](src/ABPull.lean) and `Mixed.change_frame` in [ABLocal](src/ABLocal.lean) justify the angular changes using a possibly smaller common neighborhood. The metric statements use stereographic coordinates. The frame statements allow analytic velocity charts with an analytic radial inverse at the mark. The certificate works in local Riemannian coordinates. Translating an abstract manifold and its tangent bundle in a separate manifold library to this local model is outside its scope.

## Verification

The first 967 modules are the unchanged sources in the all-ranks archive. The last 23 modules add the local results. The saved run compiled these 23 with warnings treated as errors and used the existing objects for the earlier modules. The [kernel replay](Verification/replay.log) rechecks the safe project declarations in a base environment containing only external imports. Generated unsafe or partial entries are counted separately. The [audit](Verification/dependencies.log) checks safe declarations, including private ones. The [public dependency report](Verification/axioms.log) lists the new declarations individually. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

[LocalDependencies](Review/LocalDependencies.lean) also traverses the actual proof terms. Its [report](Verification/local-dependencies.log) checks the one-sided proofs for the extension-based continuation lemmas and excludes the earlier combined contact lemmas, the punctured-orbit angular estimate and the global injectivity results. It checks the angular proofs separately.

The distribution contains source files and verification reports. Run the following from the unzipped directory to check the source manifest and saved reports without launching Lean.

```sh
python3 verify.py check
```

For a fresh source build use Lean 4.19.0 and a built Mathlib checkout at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Set `MATHLIB_DIR` to that checkout. The build compiles all project sources in the listed order, checks the examples, prints the statements, audits dependencies and runs the Lean kernel replay.

```sh
export MATHLIB_DIR=/path/to/mathlib
python3 verify.py prereqs
python3 verify.py build
```

A subsequent `python3 verify.py replay` repeats the checks with the compiled objects. New reports go to `Certificates/`. The original reports stay in `Verification/`.
