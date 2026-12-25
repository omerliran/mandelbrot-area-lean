# Goal check report

- **Verdict proposed:** passed. The kernel accepted MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_target again on its own as a proof of exactly the goal, and every declaration of the 10 files it uses, resting on no more than Lean's standard axioms.
- **Checker:** leanprover/lean4:v4.35.0, with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679.
- **Rests on:** propext, Classical.choice, Quot.sound.

Checked in three runs, each in a container with no network built from the pinned checker alone. The
goal's statement was compiled on its own (SJStatement.lean, here), then the proof against it
(SJProof.lean: the proof's file, then the theorem the judge looks for; before it, each shared file the proof uses as a module of its own, importing the statement and the files before it: SJUsed1.lean for sha256:d94b5f9954057ccae2c23e6e3109c8865ffd19e1df6bcf8f46da453eedb09247, SJUsed2.lean for sha256:c608d47e46385bdd9ce25822df51d93f43e7f78dde3d8510af7fef5d9608c5ee, SJUsed3.lean for sha256:bb520072f056e90aff8bb2c646ec4acc1573ad9b78edc6065406d7c77a0fb579, SJUsed4.lean for sha256:529c61c7a26477f690071b44cf53141b97f475597590a75d65c3e4d138459701, SJUsed5.lean for sha256:3cf30b9a3a6fb4424eeebfd8824ef2fa709e57bad847792aaf25b6d29f682778, SJUsed6.lean for sha256:1e00b34b52cef8be4ab6f2ec77046f4b2d4b7df2b639a5889f10d3f6b28002de, SJUsed7.lean for sha256:63539bb8faa09ea133fb9b11fd0fa7e2b32ad4d426fa09452118685cf9ccafe1, SJUsed8.lean for sha256:3340bd2dd54f28b69269d0a01712d691112fb80bfcc10fd37b31a84548117c9a, SJUsed9.lean for sha256:6dd9603f51b0f090bf12d05012a75070090dad96b720eeb48e8edcb0ed9ab36d, SJUsed10.lean for sha256:ffe56ffcbc358717fba87fb6e3dfafc0a7262505edde993b797a9c6ec19e8da3). The judge was given
only the compiled modules: it ran none of their code, had the kernel replay every declaration in
each, checked that SJGoal.check states exactly SJGoal.stmt, and worked out what it rests on.
compile.log and judge.log are what the runs printed.
