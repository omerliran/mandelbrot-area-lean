# Source acknowledgments

The third-party sources below are distributed under the Apache License 2.0.
Their license texts and source headers are retained. Files changed by this
port carry a Lean 4.35 adaptation notice. The exact changes to Kurik,
Tau Ceti, Carleson and No Wandering Domains are in the two patch files.

* [Kaarel Kurik and contributors, Mandelbrot local connectivity](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean)
  supplies `MLC.lean`, `MLC/`, `Solution.lean` and the upstream `ported/` tree.
  See [LICENSE-Kurik](LICENSE-Kurik) and [kurik.patch](kurik.patch).
* [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti)
  supply the modules listed in [TauCeti.txt](TauCeti.txt).
  See [LICENSE-TauCeti](LICENSE-TauCeti) and [tauceti.patch](tauceti.patch).
* Kurik's tree includes parts of Ziang Li and Yusheng Luo's
  [No Wandering Domains](https://github.com/will1491/no-wandering-domains/tree/0a6497b0cc9ed39a6a705bf013449635894b56d0)
  and the [Carleson project](https://github.com/fpvandoorn/carleson/tree/v4.33.0).
  The precise versions used here are the blobs in Kurik's pinned commit.
  The original [source notes](ported/README.md), [4.36 changes](ported/CHANGES.md),
  [No Wandering Domains license](ported/LICENSE-NoWanderingDomains) and
  [Carleson license](ported/LICENSE-Carleson) are included unchanged.
* [Mathlib 4.35](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
  supplies the import list adapted in [Compat/AreaImports.lean](Compat/AreaImports.lean)
  to avoid a duplicate declaration with Ray. [Compat/Norms.lean](Compat/Norms.lean)
  provides compatibility aliases. The remaining adaptations use
  [Mathlib at Kurik's 4.36 revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib).
  [LaurentRoots](Compat/LaurentRoots.lean) derives from Riccardo Brasca's
  `Algebra/Polynomial/Laurent/Roots.lean`. [ModularGeneration](Compat/ModularGeneration.lean)
  adapts Chris Birkbeck's `NumberTheory/ModularForms/LevelOne/GradedRing.lean`
  and `DimensionFormula.lean`. [ParametricIntegral](Compat/ParametricIntegral.lean)
  adapts Patrick Massot's and Yury Kudryashov's `Analysis/Calculus/ParametricIntegral.lean`
  and `ParametricIntervalIntegral.lean`. See [LICENSE-Mathlib](LICENSE-Mathlib).
* The parent area's [SingleFold sources](../MandelbrotArea/SingleFold/SOURCE.md)
  carry their own [license](../MandelbrotArea/SingleFold/LICENSE). Both files
  are also included in the reconstructed source tree.
