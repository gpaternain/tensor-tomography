# Tensor tomography • clean build of the 990-module release

**Result — PASS.** All 990 project modules compiled from the archived Lean sources with warnings treated as errors. The Lean kernel replay and both dependency audits passed. A second replay covering the 967 global modules also passed. All 11 freshly generated reports agreed byte for byte with the corresponding reports in the two release ZIPs.

[Full build log](build.log) · [Global replay and file comparisons](global-replay.log) · [Rebuild instructions](REBUILD.md) · [Reproduction kit](TT-clean-990.zip)

## What was tested

| Check | All 990 modules | Global subset of 967 modules |
| --- | ---: | ---: |
| Project modules loaded by the replay | 990 | 967 |
| Safe entries inspected by the dependency audit | 11,940 | 11,809 |
| Distinct fresh declarations replayed by Lean | 11,906 | 11,775 |
| Theorem entries, including generated and private lemmas | 8,331 | 8,213 |
| Generated unsafe or partial entries excluded from replay | 4,233 | 4,223 |
| Generated reports identical to archived reports | 6 of 6 | 5 of 5 |

The 967 global modules form a subset of the 990 modules. The counts overlap. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The replay starts from Lean and the external imports, checks that project modules are absent from that environment, and replays the distinct fresh safe declarations. The audit also traverses private declarations. The public axiom lists focus on the last 23 and 66 modules of the two archives, respectively.

### What a reader can inspect

- [Local theorem statements](LocalAB/statements.txt) and [proof dependencies](LocalAB/local-dependencies.log). Theorems A and B cover all nonnegative ranks in local Riemannian coordinates for dimensions at least two. The eight dependency checks distinguish the angular estimate for A from continuation with a supplied extension for B.
- [Global theorem statements](Ranks/statements.txt). These give the kernel characterization for positive rank, solenoidal injectivity for positive rank, and injectivity for functions on simple balls in dimensions at least three. The metric and tensor are smooth on a neighborhood of the closed ball.
- [Rank two in dimension three](RankTwo3D/RankTwo3D.lean) and [Lean output](RankTwo3D/statements.txt). As a separate test, Lean compiled both implications of the kernel equivalence and the solenoidal vanishing conclusion with the curve integral written out. These are specializations of the general theorems. The extra file is outside the 990-module archive.
- [Full replay](LocalAB/replay.log) and [global replay](Ranks/replay.log). Each ends with the kernel result. See also the [full audit](LocalAB/dependencies.log) and [global audit](Ranks/dependencies.log).

## How the run was isolated

The full build ran on one Apple silicon Mac, from **20 December 2026 at 20:01:38 UTC** to **21 December 2026 at 03:07:38 UTC** (7 hours 6 minutes of wall time). The supplementary global check finished at **03:13:22 UTC** on 21 December. A fresh directory and empty home were used. The environment inherited no project search paths. The two input archives contained no compiled project modules, and the external Lean search path was checked for every project module name before compilation.

The run used isolated copies of the existing Lean 4.19.0 installation and built Mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All eight dependency revisions matched Mathlib's manifest. See [environment](Run/environment.txt). This was a clean build of the project on the original machine. The compiler and external libraries were reused. The kit also offers a fresh-install mode for a second Mac. This run did not exercise that download mode.

The [build script](Run/build990.sh) verified both ZIP digests, all manifest entries and the equality of the first 967 sources in both archives. It invoked the unmodified `LocalAB/verify.py build` under isolated Python. After the full build, [replay-global.py](Run/replay-global.py) copied only the first 967 new objects to a new extraction and ran the global archive's own `verify.py replay`. Each verifier checked its examples, printed the theorem statements, ran the audits and invoked Lean's replay. The new reports here come from the respective `Certificates` directories. The compiled objects are deliberately omitted from this distribution.

The build establishes reproducibility of the coordinate statements printed by Lean. It does not itself verify the passage from abstract manifolds to coordinates, extension across the boundary, the global surface case, the square-integrable version or the additional geometric applications in the short note. Matching the formal definitions to the intended mathematical statements remains a separate review.

## Reproduce the checks

Unpack [TT-clean-990.zip](TT-clean-990.zip) and follow [REBUILD.md](REBUILD.md). Its two inner ZIP files are unchanged. To run the additional rank-two test after the clean build, set `run` to the run directory as in the instructions, and from this report's directory use

```sh
python3 -I -B -u RankTwo3D/check-rank-two.py "$run/LocalAB"
```

For the prebuilt-library option, export the same absolute `MATHLIB_DIR` used for the build. To check the files distributed with this report, run `shasum -a 256 -c SHA256SUMS` in this directory.
