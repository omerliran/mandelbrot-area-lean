# Changes against the original files

Port from Lean/Mathlib 4.33.0 to Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Files that are not listed are unchanged copies. No `maxHeartbeats` was raised or added.

Meaning of the labels (the number is the number of changed lines, roughly sorted by a script):

- **Lp**: Mathlib redefined `eLpNorm` (it is `∞` if the function is not a.e. strongly measurable) and `MemLp f p μ` (now just `eLpNorm f p μ < ∞`). Proofs: `.1/.2` → `.aestronglyMeasurable/.eLpNorm_lt_top`, measurability arguments added or dropped, order of arguments of `MemLp.smul`/`MemLp.mul`.
- **Pi**: lemmas such as `Continuous.mul` are now stated with `f * g`; `.fun_mul`, `.fun_sub`, `.div₀` etc. are used instead.
- **Set**: `Set α` no longer unfolds to a predicate; explicit `s₁ s₂`, typed binders, `eventuallySubset`.
- **names**: renamed or moved constants (`enorm` → `eNorm`, `Measure.QuasiMeasurePreserving` → `MeasureTheory.QuasiMeasurePreserving`), `noncomputable`.
- **unif**: functions given explicitly where unification ran into the heartbeat limit.
- **other**: imports, deleted duplicates, small repairs of `simp`/`norm_num`/`rw` steps.

Statements that mention `eLpNorm` or `MemLp` but are textually unchanged refer to the new Mathlib definitions. `MemLp` is equivalent to the old one. An `eLpNorm` of a non-measurable function is now `∞`.

## NoWanderingDomains

- `Analysis/SingularIntegral/AnnulusIntegral.lean`: Set 1
- `Analysis/SingularIntegral/Beurling/Beltrami.lean`: Lp 25, unif 6, other 2
- `Analysis/SingularIntegral/Beurling/Convolution.lean`: Lp 112, names 3, unif 2, Set 2, Pi 1, other 1. new helpers `aestronglyMeasurable_convolution_mul`, `aestronglyMeasurable_dyadicBeurling`; bound proof inside `convCLM` adapted
- `Analysis/SingularIntegral/Beurling/DirichletIsometry.lean`: Pi 6, Lp 3
- `Analysis/SingularIntegral/Beurling/Kernel.lean`: Pi 36, other 6
- `Analysis/SingularIntegral/Beurling/L2Core.lean`: Lp 59, Set 4, Pi 3, unif 3. new helper `aestronglyMeasurable_beurlingKernel_left`
- `Analysis/SingularIntegral/Beurling/LpHighOpNorm.lean`: Lp 52, Pi 3, unif 2, other 1
- `Analysis/SingularIntegral/Beurling/LpLow.lean`: Lp 31, Pi 2, other 1, unif 1
- `Analysis/SingularIntegral/CalderonZygmund.lean`: Lp 3, other 1
- `Analysis/SingularIntegral/Cauchy.lean`: Pi 5, unif 5, Set 1
- `Analysis/SingularIntegral/DyadicCubes.lean`: names 1. `dyadicSquare` marked `noncomputable`
- `Analysis/SingularIntegral/GehringHigherIntegrability/Caccioppoli.lean`: Lp 45, other 5, names 2, unif 1
- `Analysis/SingularIntegral/GehringHigherIntegrability/Poincare.lean`: Lp 21
- `Analysis/SingularIntegral/GehringHigherIntegrability/Residual.lean`: Lp 7
- `Analysis/SingularIntegral/GehringHigherIntegrability/ReverseHolder.lean`: Lp 2
- `Analysis/SingularIntegral/GehringHigherIntegrability/SelfImprovement.lean`: other 1, Set 1
- `Analysis/SingularIntegral/GehringHigherIntegrability/SelfImprovementCore.lean`: other 2
- `Analysis/SingularIntegral/GehringHigherIntegrability/Sobolev.lean`: Lp 16
- `Analysis/SingularIntegral/GehringHigherIntegrability/SobolevPoincare.lean`: Lp 23, unif 1. STATEMENT (private): `cutoff_partial_l1_le` gained the measurability of the function whose norm it bounds
- `Analysis/SingularIntegral/LpDuality.lean`: Lp 4
- `Analysis/SingularIntegral/RieszThorin.lean`: Lp 66, Set 34, other 3. STATEMENT: `eLpNorm_fpow_comp_le_one` gained `(hgm : AEStronglyMeasurable g volume)` (false without it for the new `eLpNorm`); new helpers `measurable_fpow`, `fpow_fpow_inv`
- `Analysis/Sobolev/Coarea/Assembly.lean`: Set 2
- `Analysis/Sobolev/Coarea/Foundations.lean`: Set 5
- `Analysis/Sobolev/DifferenceQuotient.lean`: Lp 15, other 2, unif 1
- `Analysis/Sobolev/GehringLehto/CourantLebesgue.lean`: Lp 1, Pi 1
- `Analysis/Sobolev/GehringLehto/Differentiability.lean`: Lp 22, unif 10, other 1
- `Analysis/Sobolev/Morrey/OscillationBound.lean`: names 3, Lp 3, Pi 1
- `Analysis/Sobolev/SobolevToACL.lean`: unif 11, Set 7, names 2
- `Analysis/Symmetrization/Rearrangement1D.lean`: Set 3. `{g : ℝ → ℝ≥0∞}` written out in three theorems (was auto-bound; type unchanged)
- `Analysis/WeakLimits/JacobianWeakContinuity/NullLagrangian.lean`: Lp 13
- `Analysis/WeakLimits/JacobianWeakContinuity/WeakContinuity.lean`: Lp 3
- `Analysis/WeakLimits/WeakL2Limit.lean`: Lp 14
- `Hyperbolic/ModularFunction/FourTermBounds/Lambda.lean`: unif 4
- `Hyperbolic/ModularFunction/FourTermBounds/Theta.lean`: unif 4
- `Hyperbolic/ModularFunction/GammaTwoInvariance.lean`: Pi 6
- `Hyperbolic/ModularFunction/JacobiIdentity.lean`: Pi 6
- `Hyperbolic/ModularFunction/QExpansionBounds.lean`: unif 3
- `Hyperbolic/PathWinding/LogLiftHomotopy.lean`: Pi 4, other 2, unif 1
- `Hyperbolic/WindingNumber/CircleRectangleWinding.lean`: Pi 5, other 2
- `Hyperbolic/WindingNumber/StarShapedPrimitive.lean`: unif 2
- `QC/Calculus/AnalyticClosedness.lean`: Set 2, Lp 1
- `QC/Calculus/Composition.lean`: Pi 30, unif 7
- `QC/Calculus/Weyl.lean`: names 1, unif 1
- `QC/Defs/SensePreserving.lean`: Pi 11, unif 2
- `QC/Equivalence.lean`: other 2, Set 2
- `QC/Foundations/MultiplicityAreaFormula.lean`: names 2, other 2, Set 1
- `QC/GeometricToAnalytic/GeometricDifferentiable/PlaneSeparation.lean`: other 1
- `QC/GeometricToAnalytic/GeometricDifferentiable/Primitives.lean`: other 1
- `QC/GeometricToAnalytic/InfinitesimalModulus.lean`: Set 2, Pi 1
- `QC/GeometricToAnalytic/ModulusSymmetrization.lean`: Set 3, Pi 2, other 1
- `QC/GeometricToAnalytic/NondegeneracyAssembly.lean`: Lp 2, unif 2
- `QC/InverseQC/LusinN.lean`: unif 12, Lp 1, other 1
- `QC/InverseQC/SliceAC.lean`: unif 7
- `QC/LengthArea/BishopSlices.lean`: other 30. deleted `LipschitzWith.comp_absolutelyContinuousOnInterval` (now in Mathlib, same statement)
- `QC/LengthArea/CurveConcat.lean`: names 2
- `QC/LengthArea/CurveModulus.lean`: unif 2
- `QC/LengthArea/Fuglede.lean`: other 3
- `QC/LengthArea/LengthAreaInverse.lean`: Lp 2
- `QC/LengthArea/Mollification.lean`: Lp 13, other 4
- `QC/LengthArea/ReverseLengthAreaEnergy.lean`: unif 2, Lp 2
- `QC/LengthArea/ReverseLengthAreaForward.lean`: Set 2
- `QC/MRMT/AnalyticDependence.lean`: Lp 12
- `QC/MRMT/Existence.lean`: Lp 20
- `QC/MRMT/NeumannSeries/CauchyTransform.lean`: Lp 14
- `QC/MRMT/NeumannSeries/PrincipalSolution.lean`: Lp 33
- `QC/MRMT/SmoothCase/Inverse.lean`: other 1, Pi 1, names 1, unif 1
- `QC/MRMT/SmoothCase/Regularity.lean`: Lp 4
- `QC/MRMT/SmoothCase/Solution.lean`: Lp 35, other 2, names 1, unif 1
- `QC/MRMT/SmoothCase/Stability.lean`: Lp 19
- `QC/Regularity/GeometricToACL.lean`: Set 8, other 5, unif 4
- `QC/Regularity/Grotzsch.lean`: Pi 1
- `QC/Regularity/MetricExtraction.lean`: Set 5, other 1
- `QC/Regularity/RingModulus.lean`: names 5, Pi 2. `grotzschRing`, `teichmullerRing`, `grotzschInner`, `grotzschOuter`, `teichmullerInner` marked `noncomputable`
- `QC/Regularity/RingModulusTransport.lean`: other 1

## Carleson

- `Calculations.lean`: other 1
- `DoublingMeasure.lean`: names 3, other 1. `dist_congr` renamed to `cdist_congr` (name clash)
- `ProofData.lean`: other 1
- `ToMathlib/BoundedFiniteSupport.lean`: Lp 1
- `ToMathlib/Distribution.lean`: other 5, Set 1, names 1, Lp 1. `enorm ∘ f` written `eNorm ∘ f` in `distribution_eq_zero_of_ae_zero_enorm`
- `ToMathlib/ENorm.lean`: Lp 46, names 11, Set 2, other 1. STATEMENT: `eLpNorm_const_nnreal_smul_le`, `eLpNorm_const_smul'` gained `[ContinuousConstSMul ℝ≥0 ε]`; instance fields renamed as in Mathlib (`enorm_smul` → `eNorm_smul` etc.); import of LpSeminorm.SMul added
- `ToMathlib/HardyLittlewood.lean`: Lp 9, other 3
- `ToMathlib/MeasureTheory/Function/LpSeminorm/Basic.lean`: Lp 38, other 4. STATEMENT: `eLpNorm_zero_of_ae_zero'` gained `(hf : AEStronglyMeasurable f μ)`; `eLpNorm_const_smul_le''` gained `[ContinuousConstSMul NNReal ε] (hf : AEStronglyMeasurable f μ)`
- `ToMathlib/MeasureTheory/Function/SimpleFunc.lean`: other 2
- `ToMathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`: other 5. deleted `enorm_algebraMap'` (now in Mathlib)
- `ToMathlib/MeasureTheory/Integral/Lebesgue.lean`: other 2. import of Group.LIntegral added
- `ToMathlib/MeasureTheory/Integral/Layercake.lean`: commented-out statements with incomplete proofs removed (only comments; the compiled code is the same)
- `ToMathlib/MeasureTheory/Integral/MeanInequalities.lean`: Lp 183, Set 1. private lemmas `eLpNorm_eq_eLpNorm_rpow`, `eLpNorm_top_convolution_le_aux`, `eLpNorm_convolution_le_ofReal_aux`, `eLpNorm_convolution_le_of_norm_le_mul_aux` take measurability hypotheses; new private helpers `eLpNorm_enorm_le`, `aestronglyMeasurable_convolution`, `eLpNorm_convolution_le_of_measurable_case`; public statements unchanged, partly reordered
- `ToMathlib/MeasureTheory/Integral/Periodic.lean`: Lp 7
- `ToMathlib/MeasureTheory/Measure/AEMeasurable.lean`: Lp 1. import of AEStronglyMeasurable added
- `ToMathlib/MeasureTheory/Measure/Haar/Unique.lean`: other 2
- `ToMathlib/MeasureTheory/Measure/NNReal.lean`: Set 2, other 1. hypothesis of `Measure.Subtype.noAtoms`, `Measure.Subtype.sigmaFinite` written `MeasurableSet {x | p x}` instead of `MeasurableSet p`
- `ToMathlib/MeasureTheory/Measure/NoAtoms/Basics.lean`: Set 2. Commented-out statements with incomplete proofs removed (only comments; the compiled code is the same)
- `ToMathlib/MeasureTheory/Measure/NoAtoms/Defs.lean`: commented-out statements with incomplete proofs removed (only comments; the compiled code is the same)
- `ToMathlib/MeasureTheory/Measure/NoAtoms/Prod.lean`: commented-out statements with incomplete proofs removed (only comments; the compiled code is the same)
- `ToMathlib/Misc.lean`: renamed `ENNReal.rpow_le_rpow_of_nonpos` to `ENNReal.c_rpow_le_rpow_of_nonpos` (Tau Ceti has a lemma of the same name, and both libraries must be importable together); Lp 31, other 9, names 1. STATEMENT: `sq_eLpNorm_two` gained `[TopologicalSpace ε] (hf : AEStronglyMeasurable f μ)`; `EquivalenceOn.reprs` marked `noncomputable`; deleted `MeasureTheory.average_smul_const` (now in Mathlib)
- `ToMathlib/Order/ConditionallyCompleteLattice/Basic.lean`: other 1. import of WithTop added
- `ToMathlib/Order/ConditionallyCompleteLattice/Indexed.lean`: other 8. deleted `ciSup₂_le'`, `exists_lt_of_lt_ciSup₂'` (now in Mathlib)
- `ToMathlib/RealInterpolation/Main.lean`: Lp 16, other 10. `@d …` in the `simplify_factor*` and `exists_hasStrongType_real_interpolation_aux*` lemmas has the extra instance placeholder
- `ToMathlib/RealInterpolation/Minkowski.lean`: Lp 36, other 4
- `ToMathlib/RealInterpolation/Misc.lean`: Lp 38, other 11, Set 1. STATEMENT: section variable `[TopologicalSpace ε]` added in namespace `ChoiceScale` because `eLpNorm` needs it, so `ChoiceScale.d`, `spf_ch` and the `d_*` lemmas have one more instance argument (the formula of `d` is unchanged); `eLpNorm_truncCompl_le` gained `(hf : AEStronglyMeasurable f μ)`
- `ToMathlib/Rearrangement.lean`: other 11, names 2, unif 1. `enorm ∘ f` written `eNorm ∘ f` in `rearrangement_eq_zero_of_ae_zero_enorm`. Commented-out statements with incomplete proofs removed (only comments; the compiled code is the same)
- `ToMathlib/Topology/Instances/AddCircle/Defs.lean`: other 13. deleted `AddCircle.equivAddCircle_eq`, `AddCircle.continuous_equivAddCircle` (now in Mathlib)
- `ToMathlib/WeakType.lean`: Lp 11
- `TwoSidedCarleson/Basic.lean`: Lp 4, other 3
- `TwoSidedCarleson/NontangentialOperator.lean`: other 12, Lp 7
- `TwoSidedCarleson/WeakCalderonZygmund.lean`: Lp 33, other 10

## Clean-up of 23 December 2026

Files of the first copy that neither the final theorem nor a remaining ported file uses were removed, and imports of them were replaced by their own imports. The list: `git log --diff-filter=D --name-only -- ported`.

## Port to Lean's module system, 25 December 2026

* `NoWanderingDomains/`: all files have the `module` header, public imports and a public section. `Carleson/` was in this form already.
* Imports that used to come in indirectly are named where they are needed: `Analysis/Sobolev/AbsolutelyContinuousLines`, `Analysis/Sobolev/Coarea/PerPiece`, `Analysis/SingularIntegral/Beurling/L2Core`, `Analysis/SingularIntegral/GehringHigherIntegrability/Sobolev`, `QC/LengthArea/LengthAreaInverse`, `QC/MRMT/Uniqueness`.
* `QC/Foundations/MultiplicityAreaFormula`: the instance on the private type `RatPart` is private. `Analysis/Helpers/WeightedLengthLSC`: one derivative is stated explicitly. No statement was changed.
