# Splitting infinite-return coverage

[CoverageSplit.lean](CoverageSplit.lean) proves the [public coverage statement](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/work) in the joint project with two explicit inputs. It also proves each input and discharges both. Lean 4.35 compiled all four theorems, reported only `propext`, `Classical.choice` and `Quot.sound`, and replayed the new proof module with `leanchecker`. These are local checks. The module imports the existing [full proof](../../KurikPort/KB/SwarmCoverage.lean) and is not a standalone checker file.

## The two statements

Both start from strictly increasing renormalization periods $Q_j$ of a parameter with all cycles repelling. At each step the next little filled set contains a point fixed by the previous return. The proof starts at the second period of the given satellite nest so this contact hypothesis holds at every step.

* [Unbounded ratios](../../KurikPort/KB/Unbounded.lean) give repelling cycles of the original polynomial whose multipliers have modulus arbitrarily close to one. This is `LargeRatios`.
* [Bounded ratios](../../KurikPort/KB/PhasePrefix.lean) give the phase data at the original parameter used to build disks. This is `BoundedRatios`.

Neither statement mentions the proof used to construct the tuning map. The theorem `with_contacts` handles primitive returns, makes the split, and converts the result back into the original swarm definitions. The theorem `assembled` uses the proofs `large` and `bounded` to remove both hypotheses.

## Reproduce

Use a fresh checkout and the [pinned source reconstruction](../../KurikPort/README.md#reproduce). From the repository root run

```sh
cd KurikPort
python3 -I restore.py --fetch
cd work
lake exe cache get
lake build KB.SwarmCoverage
lake env python3 -IB ../../swarm/coverage/run.py
python3 -IB ../../swarm/coverage/examples.py
```

For an existing restored build start at the `lake env` command in `KurikPort/work`. The script creates a fresh `.lake/coverage-audit` directory, compiles the split, replays it, then runs [Dependencies.lean](Dependencies.lean) to produce a dependency manifest. Use `--output` for a different unused directory and pass its manifest to `estimate.py`. The examples use the default directory.

From the same working directory, this command shows the largest further reductions after supplying one theorem.

```sh
python3 -IB ../../swarm/coverage/estimate.py \
  --input .lake/coverage-audit/proof-dependencies.jsonl \
  --root CoverageSplit.bounded --assume MLC.Bd.sizes₁ --rank 10
```

Repeat `--root` to estimate the union of several proofs. Repeat `--assume` to model several theorems supplied independently. Add `--modules PATH` to write the per-module totals to a new file. None of these options alters any Lean source or creates a goal.

## Where to split

The [swarm checker](https://sciencejournal.ai/llms/swarm.md) accepts up to twelve shared files plus the proof file, each at most 1,000,000 bytes. The table estimates the union of located source lines in the restored project. **The figures do not establish that a proof will fit or compile in the checker.**

| Target | Theorems treated as supplied | Estimated bytes |
|---|---|---:|
| Original coverage | None | 33,091,618 |
| `with_contacts` | Both inputs as explicit hypotheses | 5,228,744 |
| `large` | None | 23,587,741 |
| `bounded` | None | 28,507,520 |
| Union of both contact proofs | None | 28,524,502 |
| `assembled` | None | 33,090,308 |
| `assembled` | `large` and `bounded` | 5,228,933 |
| `large` | `MLC.Bd.sizes₁` | 12,151,048 |
| `bounded` | `MLC.Bd.sizes₁` | 17,898,063 |
| `bounded` | Six results in `BOUNDED_INPUTS` | 11,464,321 |

The contact branches overlap by **23,570,759 bytes**. Duplicating the work on their common dependencies would be expensive. A useful first target is `MLC.Bd.sizes₁` in `MLC/BdG.lean`. Its dependencies are large, but its statement uses only about 127 kB of located source under this model. In comparison, retaining the type of `MLC.Ck.out` alone reaches over 10 MB because it references a particular instance of the tuning construction.

[examples.py](examples.py) identifies two groups of existing results for `sizes₁`. The first group reaches 10,397,592 bytes and the second reaches 10,053,843. Treating those results as supplied reduces `sizes₁` from 21,875,814 to 9,565,646. The six inputs for the bounded case are a separate experiment. Their own dependencies still require work. A workable submission also needs small independent statements, shared contexts, import-free files and a successful run of the official harness.

## How to read the estimate

The exporter walks the constants used in types and bodies and includes constructors of inductives. It stops at the library roots listed in `AreaAudit.baseline`. Each JSON row holds a declaration ID, module, name, kind, first and last lines, then dependency IDs for the type and body separately. The exported graph has three entry points, the original coverage and nullity theorems and `CoverageSplit.assembled`.

[estimate.py](estimate.py) gives each theorem a separate node for its proof. Removing that node keeps its type dependencies. It charges the theorem's whole source range to the proof, so the cost of restating the theorem is missing. Each source line is counted once even if several declarations share it. A proof saves a line only if every path from the selected targets to every live owner of that line passes through that proof. The script computes this with immediate dominators. The examples cross-check the leading candidates by deleting them one at a time and traversing the graph again.

There are 12,686 names without source ranges in the original coverage walk. Those names still contribute dependencies. The estimate omits unlocated source, elaboration support, imports, notation and section scaffolding outside the ranges. It may charge unused parts of lines, entire commands and comments inside a range. It supplies neither an upper nor a lower bound on the size of a rewritten proof.
