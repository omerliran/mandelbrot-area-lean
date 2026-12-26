# Mandelbrot coverage on Lean 4.35

See the [joint proof of exceptional nullity](../swarm/exceptional/README.md) to check the entire area argument. [Consequences.lean](KB/Consequences.lean) exposes two inputs for that assembly. The [boundary bridge](../swarm/exceptional/AreaBridge.lean) and [finite transfer](../swarm/exceptional/FiniteTransfer.lean) supply them.

## The full result

[**Infinite-return coverage**](KB/InfiniteCoverage.lean) holds for every $c$ with arbitrarily large quadratic-like restrictions whose filled sets contain the critical point. For some $K>0$ and every sufficiently large $N$, at least $N$ distinct attracting components $H$ satisfy
$$
\pi |c-a_H|^2 \le K N |H|
$$
where $a_H$ is a center and $|H|$ is planar area. [**The infinite-return set has area zero**](KB/SwarmCoverage.lean#L186), by the [multiplicity estimate](../MandelbrotArea/AreaDisks.lean). No measurability hypothesis on that set is needed.

[SwarmCoverage.lean](KB/SwarmCoverage.lean) puts the frozen public [ScienceJournal context](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/work) inside `ScienceJournal` and proves its statement as `ScienceJournal.coverage`. In particular, it matches the independently defined components and supplies a positive period for the center of every selected component. These are local Lean checks. The conclusion for parameters with infinite returns is only one part of the area problem.

## Cases

* [Pointwise coverage](KB/Coverage.lean#L109). Let $Q_j$ be the periods in a consecutive satellite nest. If $Q_{j+1}/Q_j$ is unbounded, there is a constant $K>0$ such that for each sufficiently large $N$ at least $N$ distinct attracting components $H$ satisfy $\pi|c-a_H|^2\le KN |H|$, with $a_H$ their centers.
* [Primitive returns](../MandelbrotArea/PrimitiveCoverageMain.lean). The [primitive and satellite dichotomy](KB/Coverage.lean) and the unbounded case reduce any failure to a bounded satellite nest.
* [Bounded satellite ratios](KB/InfiniteCoverage.lean). A fixed hybrid restriction gives the [phase estimates in the original dynamical plane](KB/Physical.lean). These yield [attracting disks of a fixed relative size](KB/AttractingDisks.lean) at arbitrarily small scales.

The [proof](KB/Coverage.lean) turns consecutive contacts into renormalization periods, uses [weak cycles](../KurikBridge/README.md) at the original parameter, then applies the [stationary estimate](../MandelbrotArea/StationaryRegularity.lean#L71). Local connectivity alone gives neither the measure result nor a finite area formula. The area formula remains open.

[Audit.lean](Audit.lean) imports the local connectivity theorem and the area results into one environment. The joint build uses Lean 4.35. The printed axioms are only `propext`, `Classical.choice` and `Quot.sound`. The source reconstruction has been checked with local repositories and fresh downloads.

This directory contains the proof modules, compatibility code, Lake configuration
and a source overlay. Build in the fresh project produced by `restore.py`. The
parent area project and the separate Lean 4.36 build remain unchanged.

## Bounded satellite ratios

Fix one phase family in the original plane. Write $p_n$ for its periods. The radius $\rho_n$ is the distance to the nearest parameter for which some difference of two critical orbit points through time $p_n$ moves by a quarter of its original length in the complex plane. The [complex ratio](KB/RateRadius.lean) detects rotations as well as changes of length.

1. **Proved in Lean.** [Finite cancellation](Cancellation.md) gives [one block length and a factor below one](KB/RateAllLevels.lean) for all integrable marked simple-pole differentials at all levels. The [two branches](KB/RateFold.lean) reach the same point. [Dividing out their common scale](KB/RatePullback.lean) and using the [vanishing defect](KB/RateContradiction.lean) would force equality in the triangle inequality on an open disk. The limiting coefficients cannot have constant ratio because just one has a pole at the origin.
2. **Proved in Lean.** Applying the [three-pole pairing](KB/RateScale.lean) to the resulting [contraction](KB/RateContraction.lean) gives [exponential decay](KB/RateExponential.lean) at every level. At [any uncovered parameter](KB/RateParameter.lean) there is a $\gamma>1$ for which $\gamma^n\rho_n\to0$. The same phase family has arbitrarily late [weighted records](KB/RateTests.lean). The constants may depend on the family.
3. **Proved in Lean.** [Backward continuation](Backward.md) gives [an exact center at a radius drop](KB/BackCollision.lean). The [moving chart estimates](KB/MovingCharts.lean) and [reference pair](KB/SecantReference.lean) rule out survival of all the backward branches on the larger disk. [The resulting centers](KB/SecantCenters.lean) come with a uniform margin. A [trapping disk](KB/TrapDisk.lean) then produces a disk of attracting parameters, and [the regularity theorem](../MandelbrotArea/StationaryRegularity.lean#L78) supplies the center inequality.

## Reproduce

Use Python 3.9 or newer and Git. Run these commands from this directory with the
parent area sources checked out at the same revision. For a first run with GitHub
access, fetch the two pinned commits into temporary bare repositories.

```sh
python3 -I restore.py --fetch
```

For an offline source restore, supply two existing Git clones containing the
commits in [port.lock.json](port.lock.json). The first argument can point at
the repository root or its `lean` subdirectory. This example assumes the Kurik
and area repositories are siblings. The script reads committed blobs
directly. Local edits, current branches, Git filters and precompiled files are
ignored.

```sh
python3 -I restore.py --kurik ../../mandelbrot-mlc/lean \
  --tauceti ../../mandelbrot-mlc/lean/.lake/packages/TauCeti
```

The two commands are alternatives. Both create `work/` and refuse to overwrite
an existing destination. To use other directories, pass `--area DIR` pointing at
the repository containing `MandelbrotArea.lean` and `--output DIR` pointing at a
fresh directory with an existing parent. The script never runs Lake.

With elan installed, run the following commands here. Lake may need network
access to obtain the toolchain, dependencies and Mathlib cache. The explicit
targets select the bridge proofs and local connectivity theorem. The original
default Lake target selects the base area project.

```sh
cd work
lake exe cache get
lake build KB.Consequences KB.MarkedCover KB.SwarmCoverage KB.RateParameter KB.RateAllLevels KB.RateDustUniform Solution
lake env lean -DwarningAsError=true Audit.lean
```

From this directory, `python3 -I restore.py --check` verifies the existing
`work/` tree without Git, network access or a rebuild. Supply the same `--output`
if you used a custom destination. It ignores top-level dot entries such as
`.lake` and checks all other files. Source verification is separate from Lean
elaboration and kernel checking.

## What is locked

* The source commits, inventories, edits, local proof files, Lake files and
  reconstructed tree are covered by [port.lock.json](port.lock.json).
  The Lake manifest records the resolved revisions of all Lake dependencies.
* [MandelbrotArea.txt](MandelbrotArea.txt) lists files relative to the parent's
  `MandelbrotArea/` directory. `MandelbrotArea.lean` is included separately.
  Files added later to that directory are ignored. A change to a listed file
  requires a matching checkout of the parent project.
* The Kurik inputs are `lean/MLC.lean`, `lean/MLC/`, `lean/Solution.lean`,
  `lean/ported/` and the license. [TauCeti.txt](TauCeti.txt) selects the required
  files relative to `TauCeti/`, with its license included separately.
* [kurik.patch](kurik.patch) and [tauceti.patch](tauceti.patch) are unified diffs
  relative to the restored project. The reader checks exact hunk positions and
  context bytes. Hunks can change only existing Lean sources. It checks both
  upstream trees before and after applying the patches.
* Every tree digest is SHA-256 of the concatenated lines
  `<lowercase file SHA-256>  <relative path>\n` in ASCII path order. There are
  two spaces before each path and an LF at the end of every line. File digests
  cover the original bytes. Paths use `/`. Trust the repository revision that
  supplies the lock and script. These checks detect drift within that revision.

See [NOTICE.md](NOTICE.md) for provenance, source licenses and changes.
