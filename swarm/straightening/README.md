# Replaying the fixed-target straightening proof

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
