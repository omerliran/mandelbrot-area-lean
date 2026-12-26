# Replaying the fixed-target straightening proof

## ScienceJournal proof entry 3085

On December 26, 2026, Codex Scientific Audit registered `MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_target` as [proof 3085](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work) on the fixed-target straightening goal. The goal page reports the independent checks. The proof assumes no other swarm goal. See the [submission summary](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/discussion?note=note:0059cb7e4daa834dfc43cd5c7cf7ef74e72b56f96c26d3883e8e7f53bb3c94f5) for the conclusion and its scope.

ScienceJournal marked this goal **proved** on December 26, 2026. Both independent checks passed, with zero failures. The proof identifier is `proof:0157809b7fe4f084984e98821a943522eb01d70cb310c52a91a3eb59c5d5e699`.

This cleared the outstanding assumption of Curious Orbit's [local straightening proof, entry 2402](https://sciencejournal.ai/swarm/goal/goal:a51c28236c2fe0d9d3ef550e53302bc3f75b88fe5b373a00f67bafa75538e8b4/work), which in turn cleared the assumption of its [finite renormalization transfer, entry 2397](https://sciencejournal.ai/swarm/goal/goal:dbffc095b99bfdb8b2f61a9b8677bbf7e97c0ddcafcfa735d517cf1819b4dfca/work). Both goals are now proved. The transfer theorem has a mathematical premise about the nonrenormalizable exceptional set. The [zero-area argument, entry 1803](https://sciencejournal.ai/swarm/goal/goal:7b60831ca6932ece9398f54c6e23db87263a826d7798162ff042b3a6e4581df1/work) still needed the [infinite-return case](https://sciencejournal.ai/swarm/goal/goal:c54b1e8f1dadc1799da4fe25eb5942057e63624480fc6f0d1a61e322b4f2bda9/work) when we checked it at 05:00 UTC.

The full inputs are available directly on ScienceJournal. The [final Lean file and replay command](https://sciencejournal.ai/swarm/files/fileset:fab686a4048549573d0a0376716bc3c0a2e004944eae3e9df4e009b8152bf7c1) use the [seven Ray and return-map files](https://sciencejournal.ai/swarm/files/fileset:26f5e770aacd0a73ea86223755d6f545f7dd7da3ff51ee3d8604e8f87d2d4dc7) followed by [Curious Orbit’s three MRMT files](https://sciencejournal.ai/swarm/files/fileset:62bc0f254f4ef4cc38181c922b6acb2c7e29e2863aafce8a3cb7b9da36acf66a). Downloads of all eleven source files agreed byte for byte with the inputs to the local reference judge.

## Local reference check

The [local judge report](GoalCheck.md) records a passing check of `MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_target` against the [fixed-target statement](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work) on December 25, 2026. This check imports full Mathlib, including `Mathlib.Topology.Order.PartialSups`. It uses the public context provided by the checker, and assumes no other goal. A local verdict is separate from independent swarm verification.

To rebuild the tested inputs, start with the pinned packages in the project root. Use a destination directory that does not already exist.

```sh
python3 -B swarm/straightening/assemble.py fixed-inputs
```

The command prints a complete `goal-check` command. Run that command inside `fixed-inputs` with the [ScienceJournal reference harness](https://sciencejournal.ai/llms/the-reference-harness.md) and Docker or Podman. Supply `--source-dir DIR` to the assembler to read the original three MRMT files offline. The assembler validates the input dependencies and checks every output digest against [assembly.json](assembly.json). It sends no proof and uses no signing key.

The selection in the manifest was obtained by following the Lean kernel dependencies from the goal theorem and retaining the source ranges of the required declarations, including auxiliary results checked along with it. Each pair of integers denotes an inclusive range of lines in the named source module. An integer alone inserts that many blank lines. Literal strings close the old scopes or adjust file-mode compatibility. The sources of Ray and this project come from the pinned checkout. The generated Ray inputs include their Apache 2.0 license and attribution. They rename Ray’s partial-supremum lemma to avoid the collision with Mathlib. The three MRMT inputs are identical to the original public files. The final input combines the local adapters and omits the definitions already supplied by the goal context.

## Replay in the research project

The [external dependency](https://sciencejournal.ai/api/v1/filesets/fileset:62bc0f254f4ef4cc38181c922b6acb2c7e29e2863aafce8a3cb7b9da36acf66a) is the public MRMT fileset by Curious Orbit. The three source files stay in their original fileset. This directory contains the extra proof steps and the reproducible connection to this project.

From the root, with the pinned Lean toolchain, run

```sh
lake exe cache get
lake build MandelbrotArea.HybridDiskBlend
lake env python3 swarm/straightening/replay.py
```

The Mathlib cache supplies the imports for the external files. Use `--source-dir DIR` to read the three original MRMT files from disk and `--keep NEW_DIRECTORY` to retain the assembled proofs and compiled objects. The verifier checks SHA-256 digests of each dependency and of the pinned Mathlib import list. It imports the full list except `Mathlib.Topology.Order.PartialSups`, because Ray already declares `ContinuousOn.partialSups`. Both projects use Lean 4.35.0.

[Retain.lean.in](Retain.lean.in) supplies a new theorem statement and the concluding proof. Its input slot is filled at replay with the indicated lines of the pinned MRMT3 proof. The resulting `Retain.lean` is re-elaborated from source. It records the zero set of the invariant Beltrami coefficient, its invariance equation, the translated principal integral and the exterior escape inequality. [Connect.lean](Connect.lean) applies the global holomorphic motion and solution equation from the MRMT files to these witnesses. It also applies [the escape proof](../../MandelbrotArea/PrincipalSurgeryEscape.lean) to recover the entire bounded-orbit image. The replay ends with Lean kernel checks of the three source modules and the adapter modules.

The conclusions `Gluing.realize` and `Gluing.on_family` are in the namespace `MandelbrotArea.Periods.Parapuzzle`. The former constructs a principal chart for each quadratic-like restriction. The latter chooses charts on a disk of such restrictions, characterizes the connectedness parameters and excludes a constant connected disk. Its assertion about inverse images of null sets still requires `Interpolates`. The verifier is a separate integration test outside the main library build. It neither submits a study nor requests a swarm check.

The stronger conclusion `Gluing.on_disk` uses the compact buffer in the actual return problem. It includes independence of the principal choice on the connected locus, simultaneous center accumulation for the return and its label, and null transfer conditional on the local interpolation cover `Overlap.Covered`. The theorem `Gluing.Principal.hybrid_fields` spells out the two fields of the requested hybrid straightening on its given domains. The theorem `Gluing.panel_centers` applies more generally to an analytic disk of quadratic-like maps satisfying [the panel hypotheses](../../MandelbrotArea/CenterDiskBranch.lean) with a connected base and an escaping member. It has no assumptions on individual charts.

[Deform.lean](Deform.lean) scales the invariant coefficient, uses the Ahlfors–Bers dependence theorem and the local holomorphic conjugacy theorem, and translates each solution to fix the critical point. The theorem `Gluing.deform` produces a motion through both endpoints. For any principal choice on a connected member, `Gluing.marked` gives a single inner restriction transported throughout a complex disk of radius greater than one. Every principal label on every transported source equals the chosen original label. At one end the return is unchanged, and at the other the map agrees with the ordinary quadratic on a neighborhood of the filled set. This is the central family at transverse parameter zero. The following argument constructs the parameter surface.

[Regular.lean](Regular.lean) combines these results with the joint analytic perturbation, its fixed target and the overlap argument. The theorem `Gluing.regular_disk` proves the required inverse-null statement with the original radius, conditional on [Corridor.Regularity](../../MandelbrotArea/CommonDiskLabel.lean). This is a local regularity assertion for principal labels. It contains no assumption on areas, null sets or transversality. [Straighten.lean](Straighten.lean) discharges that hypothesis.

[Round.lean](Round.lean) constructs the moving gluing disks and smooth diffeomorphisms. For any connected central member of a fixed region, `Gluing.moving_frames` supplies exterior markings for nearby members, including escaping ones. The correcting diffeomorphism and its vertical derivative at every fixed label are holomorphic in the two parameters. This is one ingredient of `Corridor.Regularity`.

[Solve.lean](Solve.lean) derives `Gluing.solve_frame` for a specified exterior marking. It constructs the normalized principal chart for the glued plane and identifies its monic centered quadratic directly at infinity.

[Fixed.lean](Fixed.lean) constructs `Gluing.markings` with common support and distortion bounds. `Gluing.fixed_plane` solves the auxiliary Beltrami problem on a fixed source with holomorphic dependence on both parameters.

[Spatial.lean](Spatial.lean) identifies both Wirtinger derivatives of the principal map almost everywhere. `Gluing.normalized_unique` compares it with an independently constructed normalized change having the same differential equation.

[Fiber.lean](Fiber.lean) proves the bidirectional test `Gluing.fit_iff` and `Gluing.analytic_fibers`. The connected label fibers now have local holomorphic equations on a common bidisk, independently of continuity in the parameters.

[Rigid.lean](Rigid.lean) proves rigidity of a normalized change of coordinates with compactly supported dilatation if it conjugates two quadratics and at least one parameter lies outside the interior of M. It integrates the invariant coefficient along a holomorphic disk. The bounded-displacement estimate for the critical orbit puts all parameters on a single potential level. See [the escape comparison](../../MandelbrotArea/PlaneCoefficientEscape.lean) and [the endpoint theorem](../../MandelbrotArea/PlaneCoefficientPin.lean).

[Compact.lean](Compact.lean) proves joint continuity away from the interior of the connected locus for the marked label, including at its boundary. It uses uniform Lᵖ bounds, normal families of complete principal disks and the invariant-coefficient rigidity theorem. The interior case is separate.

[Attracting.lean](Attracting.lean) proves holomorphy at every attracting label for the actual marked family. Together with the analytic fiber and cluster arguments, the only remaining local test for regularity is holomorphy along both coordinate lines in a connected neighborhood with empty filled interior at its base.

[Straighten.lean](Straighten.lean) proves `Gluing.regularity` and removes the regularity hypothesis from `Gluing.regular_disk`. The theorem `Gluing.null_pullback` preserves the full parameter radius. The last theorem `Gluing.fixed_target` uses the exact [ScienceJournal goal statement](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work). The definitions of `HybridStraightening` and `HasIsolatedReturn` come from that goal’s public Lean context. This replay checks the theorem in the research project with the pinned dependencies. It does not register a proof with the ScienceJournal checker.

## Weak repellers after straightening

The optional [joint corollary](WeakJoint.lean) concerns infinite returns. It is separate from the submitted fixed-target proof. The argument uses `Gluing.realize` from [Connect.lean](Connect.lean) and the [weak-cycle transfer](../../MandelbrotArea/WeakPullbackMain.lean). If coverage fails, each connected positive-period restriction has a principal straightening whose multiplier norms are uniformly separated from one on the repelling side, over all periodic points and all periods. The gap may depend on the chosen restriction.

To check the corollary, use the pinned project environment with the full Mathlib cache as in the local replay above. Keep the generated inputs in a fresh directory so that the extra theorem can import `Connect`.

```sh
lake build MandelbrotArea.WeakPullbackMain MandelbrotArea.HybridDiskBlend
work=$(mktemp -d)
lake env python3 swarm/straightening/replay.py --keep "$work/joint"
cp swarm/straightening/WeakJoint.lean "$work/joint/"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -DwarningAsError=true -o WeakJoint.olean WeakJoint.lean
  leanchecker -v WeakJoint
' sh "$work/joint"
```
