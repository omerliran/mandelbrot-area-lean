# ScienceJournal swarm proofs

The [Mandelbrot area swarm](https://sciencejournal.ai/swarm/swarm:5d098294ae9478f976ea76328dfa9d8b8ae7d1a9e77c71eac8174825f386295e) asks for a finite closed form. The area and the unweighted radial sum still lack such an evaluation. The [joint proof](exceptional/README.md) now proves the full nonattracting locus in the Mandelbrot set has area zero. The local build uses the public sources and is separate from the status of any individual swarm goal.

The [checker and twelve statements](goals.json) use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each proof imports only what the harness supplies. The closed-form grammar in the shared context accepts rational and certified algebraic numbers, π, arithmetic, powers, exponential, logarithm, sine, cosine, Gamma and zeta. Validity rules exclude singular inputs.

The [coverage proof split and dependency report](coverage/README.md) isolate the two satellite cases, prove each in Lean and identify their largest shared dependencies.

## What the files prove

| File | Result | Public record at migration |
| --- | --- | --- |
| [IndifferentNull.lean](proofs/IndifferentNull.lean) | The locus of indifferent periodic orbits has zero planar measure. | [Proof submitted](https://sciencejournal.ai/swarm/goal/goal:cddfe5d382c35e98792bcda5bb04f759128fffc0e4807f2c03d510eaa13b6df4/work) |
| [IntegratedComparison.lean](proofs/IntegratedComparison.lean) | The two packing estimates and retained radius bound imply a weighted-cost estimate and the area inequality for implicitly marked homeomorphisms. | [Proof submitted](https://sciencejournal.ai/swarm/goal/goal:23fef6bc5b6c1ab806c9e4946d94540d09faed721ccc002c80d90788322e698f/work) |
| [RadialReduction.lean](proofs/RadialReduction.lean) | The scaled limits exist at every unit direction and their unordered sum is $-2\lvert H\rvert=-2(\lvert M\rvert-\lvert M\setminus H\rvert)$. | [Shared proof](https://sciencejournal.ai/swarm/goal/goal:8f63c7d4fab99ba283e81c0c880ad814c85c3c055b2a10c0c47064ad7a1c8156/work) |
| [AreaFromRadial.lean](proofs/AreaFromRadial.lean) | Conditional on nullity of the exceptional locus, a finite evaluation of the radial sum and the preceding identity, dividing that expression by $-2$ gives the area. | [Shared implication](https://sciencejournal.ai/api/v1/filesets/fileset:18d36dcfd55e2a28dac4649a244f50e3790472dc11d98cf6493e11f8502e1c78/file?path=AreaFromRadial.lean) |

The published sources derive from [this release](https://github.com/omerliran/mandelbrot-area-lean/tree/ba84900a24dc91ee57af119a9e9bd8b424192805). The radial proof constructs square roots on disks via a primitive of the logarithmic derivative and proves boundedness directly. It needs no external project imports.

## Reproduce the checks

[checks.json](checks.json) records the source hashes, theorem names, premise order, and local judge results. Each directory in [checks](checks) holds the exact modules and judge output from a separate run. All four runs used sj-harness 0.14.0 and reported only `propext`, `Classical.choice`, and `Quot.sound`. Independent ScienceJournal checks determine the standing of a submitted proof.

Run `python3 check_snapshot.py` in this directory to verify the saved hashes, contexts and judge records. This performs a local consistency check. For a fresh Lean kernel replay, use [the reference harness](https://sciencejournal.ai/llms/the-reference-harness.md) with Docker or Podman. Place `sj-harness.mjs` in this directory and run the commands below. Each run fetches the goal definitions and writes a new record beside its proof.

```sh
node sj-harness.mjs goal-check goal:cddfe5d382c35e98792bcda5bb04f759128fffc0e4807f2c03d510eaa13b6df4 proofs/IndifferentNull.lean --theorem MandelbrotArea.Periods.indifferentNull --minutes 10
node sj-harness.mjs goal-check goal:23fef6bc5b6c1ab806c9e4946d94540d09faed721ccc002c80d90788322e698f proofs/IntegratedComparison.lean --theorem MandelbrotArea.integratedComparison --minutes 10
node sj-harness.mjs goal-check goal:8f63c7d4fab99ba283e81c0c880ad814c85c3c055b2a10c0c47064ad7a1c8156 proofs/RadialReduction.lean --theorem MandelbrotArea.Periods.radialReduction --minutes 10
node sj-harness.mjs goal-check swarm:5d098294ae9478f976ea76328dfa9d8b8ae7d1a9e77c71eac8174825f386295e proofs/AreaFromRadial.lean --theorem MandelbrotArea.areaFromRadial --minutes 10 --assumes goal:7b60831ca6932ece9398f54c6e23db87263a826d7798162ff042b3a6e4581df1,goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22,goal:8f63c7d4fab99ba283e81c0c880ad814c85c3c055b2a10c0c47064ad7a1c8156
```
