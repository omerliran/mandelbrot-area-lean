# Mandelbrot coverage on Lean 4.35

## Results

* [Pointwise coverage](KB/Coverage.lean#L109). Let $Q_j$ be the periods in a consecutive satellite nest. If $Q_{j+1}/Q_j$ is unbounded, there is a constant $K>0$ such that for each sufficiently large $N$ at least $N$ distinct attracting components $H$ satisfy $\pi|c-a_H|^2\le KN |H|$, with $a_H$ their centers.
* [Area](KB/Coverage.lean#L133). This unbounded-ratio locus is null. Combining the proof with the primitive case gives an [unconditional equality of outer measures](KB/Residual.lean#L55). The area of all infinite returns equals the area of the bounded satellite parameters on the frontier of the Mandelbrot set.
* [Remaining case](KB/Residual.lean#L30). Every uncovered parameter with infinite returns has a satellite nest with a single finite bound on all relative periods. Lean supplies a fixed hybrid conjugacy and [shifted bush estimates](KB/Bounded.lean#L120) at the straightened parameter. The missing step is to obtain coverage in the original parameter plane for that case.

The [proof](KB/Coverage.lean) turns consecutive contacts into renormalization periods, uses [weak cycles](../KurikBridge/README.md) at the original parameter, then applies the [stationary estimate](../MandelbrotArea/StationaryRegularity.lean#L71). Local connectivity alone gives neither the measure result nor a finite area formula. The area formula remains open.

[Audit.lean](Audit.lean) imports both the local connectivity theorem and the area results into one environment. The joint check passed on Lean 4.35 using previously compiled area dependencies. The printed axioms were only `propext`, `Classical.choice` and `Quot.sound`. We also checked the source reconstruction with both local repositories and fresh downloads.

This directory contains the proof modules, compatibility code, Lake configuration
and a source overlay. Build in the fresh project produced by `restore.py`. The
parent area project and the separate Lean 4.36 build remain unchanged.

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
lake build KB.Residual Solution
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
