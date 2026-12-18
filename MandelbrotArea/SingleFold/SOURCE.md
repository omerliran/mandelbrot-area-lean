# Source of the single-fold power theorem

The 18 Lean files in this directory are adapted from
[OpenAI, *Single-fold Diophantine representations*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md).
The upstream revision is `d8a83e95f2784780115951f4e26343f0de305676`.
Each file retains the base name of its
[original in lean/OAI/NumberTheory/SingleFold](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/SingleFold).
The [Apache 2.0 license](LICENSE) is included here.

The dependency ends at `OAI.SingleFold.PowerCompilation.power` in
[Power.lean](Power.lean). It gives a polynomial with at most one tuple
of witnesses for the graph of natural exponentiation with base at least
two. The files in the parent directory use this to encode finite
arithmetic expressions. The general compiler for recursively enumerable
predicates is unnecessary for that application.

## Changes for Lean 4.35

* Added attribution, the module system, local import paths and explicit
  visibility. Replaced the umbrella Mathlib import by the required
  modules, with further imports at points of use.
* In [EllipticHeight.lean](EllipticHeight.lean) used Mathlib's
  `Point.naiveHeight_eq_logHeight` and
  `WeierstrassCurve.Affine.approx_parallelogram_law` to prove the
  needed approximate parallelogram law.
* Updated finite generation and arithmetic proofs for the current
  Mathlib API. The rational square root computations in
  [Duplication.lean](Duplication.lean) use kernel reduction.

See the upstream [paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Single-fold-Diophantine-representations-September-24-2026/paper.pdf)
for the number theory. The area identities, lattice summation and
applications in the parent directory are separate from this dependency.
