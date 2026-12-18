# Mandelbrot area research ledger

The two aims are to prove coverage for every infinitely renormalizable parameter and to evaluate the unweighted sum of scaled radial limits. The exact convergent series for area is already proved in [MandelbrotArea.lean](MandelbrotArea.lean). Neither aim follows just from that identity.

**Before choosing a target**, search the [theorem index](ProofIndex.md), read the hypotheses in the linked Lean module and check the latest [swarm notes](https://sciencejournal.ai/swarm/swarm:5d098294ae9478f976ea76328dfa9d8b8ae7d1a9e77c71eac8174825f386295e). [Check.lean](Check.lean) lists the principal statements. The [axiom audit](Audit.lean) includes the merged contributions.

## Shared definitions

* [AreaDisks](MandelbrotArea/AreaDisks.lean) defines `Periods.Ample c`. For all large integers $n$, there must be $n$ distinct components $V$ with $\pi |c-a_V|^2\le Kn\,|V|$, where $a_V$ is the marked centre. `ample_null` proves nullity on $M$.
* [High periods](HighPeriods.md) describes the dynamical hypotheses. All uses of components in the parameter plane refer to the objects in the existing Lean library.
* [DistortionData](MandelbrotArea/DistortionData.lean) specifies `Periods.Distortion.Chart c V r M`. A global homeomorphism takes zero to the centre, a point of the closed radius-two disk to $c$, and the radius-$r$ disk into $V$. The real derivative satisfies $\|Dh\|^2\le \kappa|\det Dh|$ almost everywhere on $r/2<|z|<4$. Polar absolute continuity, a.e. differentiability and integrability of $\kappa\ge0$ are explicit. The budget is $\int\kappa\le M$ on this band.
* [QuarticHorn](QuarticHorn.md) gives a finite encoding of the radial sum by a multivariate series. A conventional special-function evaluation is a separate goal.

## Research roles and current targets

| Role | Lean modules | Test for success |
| --- | --- | --- |
| Analytic implication and integration | `Distortion*`, `Fatou*`, `Rescale*` | Use the verified distortion estimate and dynamical cost decay to construct placements or derive stronger obstructions. |
| Dynamical packing | `Surgery*` | Construct suitable charts and bound their costs from actual return data. |
| Independent recurrence argument | `RimReturn*` | Use [uniform landings](RimReturn.md) to rule out persistent competing centers. |
| Radial evaluation | `RadialSum*` | Evaluate the sum over all periods in closed form and prove the identity. |

## Verified milestones

* [Span.free_coverage](MandelbrotArea/RescaleFreeGrowth.lean) tests [two pieces of a longer orbit](Rescaling.md#centers-formed-from-two-short-pieces). It needs one scale comparison and a bound on the derivative of the complementary preimage. It allows arbitrarily close centers of the same new period. [The running product test](Rescaling.md#running-products-and-the-total-change-in-distance) follows. The logarithmic length condition now allows $4^m|P_n|\le K$ for any fixed $K>0$.
* [Gap.Rotor.parabolic](MandelbrotArea/RimReturnGapRotorParabolic.lean) forces [a return with derivative near one](RimReturn.md#a-regular-period-forced-by-small-derivatives-at-bounded-distance) under a small derivative hypothesis at bounded relative distance. [Coupled.period](MandelbrotArea/RimReturnGapCoupledPeriod.lean) uses the crossing estimate to obtain this alternative under an earlier agreement hypothesis.
* The [local weighted count](Surgery.md#a-local-lower-bound-at-every-sufficiently-old-nearest-center) gives a new lower bound on nearby centers under failure of coverage.
* [Project.unweighted](MandelbrotArea/RadialSumProjectRows.lean) replaces separate inversions for each center by one critical orbit calculation per return. [Polynomial tests](RadialSum.md#a-single-critical-orbit-calculation-with-finite-polynomial-tests) give finite sums when the test is fixed. [All negative powers](RadialSum.md#a-finite-formula-for-every-negative-power) give rational expressions under the moving-center substitution.

* [Windows of growing length](Rescaling.md#windows-of-growing-length) hold at selected small returns under failure of coverage. [Span.slow_windows](MandelbrotArea/RescaleLongWindow.lean) controls the total change over a number of steps logarithmic in the reciprocal return size. [Weighted derivative comparisons](Rescaling.md#windows-under-a-weighted-derivative-comparison) also suffice for the fixed window test.
* [Local derivative comparisons](RimReturn.md#comparing-derivatives-only-near-one-orbit-point) restrict earlier orbit points near a return with a gain. [VisitsAtScale.simultaneous](MandelbrotArea/RescaleAbsoluteVisits.lean) counts earlier visits over a range of radii.
* [Parabola.coverage](MandelbrotArea/SurgeryParabolaCoverage.lean) allows distance times the multiplier derivative to grow linearly with the number of periods elapsed at a nearest center. [Edge.location](MandelbrotArea/SurgeryEdgeLocation.lean) finds other centers close to an inradius contact.
* The [center displacements and products](RadialSum.md#two-rational-identities-for-moving-the-centers-of-every-period) sum over all periods greater than one. A [quadratic projection](RadialSum.md#a-fixed-quadratic-projection-for-conjugate-pairs) singles out conjugate pairs by reality. The area calculation still requires pairing the appropriate coefficients.

* [Fixed windows about a record](Rescaling.md#a-fixed-window-on-either-side-of-a-record) can now extend in both directions. The [marked preimage](MandelbrotArea/RescaleRecordContact.lean) is uniformly isolated at a shifted derivative record. A sequence of records with only vanishing gains in each fixed window remains possible.
* [Controlled returns](RimReturn.md#controlled-returns-and-the-number-of-earlier-visits) give area packing across all precritical depths in the indicated range. [Gap.controlled](MandelbrotArea/RimReturnGapControl.lean) gives a count in a disk of prescribed radius factor chosen before the returns.
* [Double.location](MandelbrotArea/SurgeryDoubleLocation.lean) gives an absolute period estimate in terms of the multiplier deficit. [Signed center interactions](Surgery.md#negative-interaction-terms-and-concentration-on-small-balls) exclude some highly concentrated configurations.
* [Cubic.unweighted](MandelbrotArea/RadialSumLogCubicValue.lean) recovers a [trilogarithm contribution](RadialSum.md#a-trilogarithm-inside-the-chart-loss) from the chart loss. The evaluated area from periods three and up now totals about $0.0439453103023$. Three nonnegative residual sums remain in this decomposition.

* [Uniform comparable landings](RimReturn.md#uniform-comparable-precritical-landings) now hold at every infinitely renormalizable parameter. [Gap.uniform](MandelbrotArea/RimReturnGapSupply.lean) rules out `Missing c`. [Gap.coverage_of_no_pairs](MandelbrotArea/RimReturnGapPairs.lean) reduces this approach to excluding `PersistentPairs c`. The constant $B$ for the ratio of orbit sizes need not equal $12$ in this argument.
* [Propagation of derivative bounds](Rescaling.md#propagation-of-derivative-bounds) uses a lower bound for $|f'|(b+|f|)$ and a fixed fraction of each disk. The [path theorem](Rescaling.md#paths-avoiding-earlier-preimages) gives chains with uniform clearance under a logarithm condition. [Shield.period_bound](MandelbrotArea/SurgeryShieldPeriod.lean) reduces the loss in a nearby period estimate to a double logarithm.
* [Higher Laurent moments](RadialSum.md#all-higher-laurent-moments) have a binomial formula. An [elementary term in the variance](RadialSum.md#an-elementary-contribution-inside-the-quadratic-variance) raises the evaluated contribution beyond periods one and two to about $0.043367$. Two convergent sums remain.

* [Derivative records](Rescaling.md#what-happens-at-a-derivative-record) force all gains in any fixed block starting at a record to vanish asymptotically if coverage fails. At the shifted record a late fixed gain forces a deep return. [Counting visits](Rescaling.md#counting-visits-in-the-last-half) gives a test involving only the last half of the critical orbit. The radius factor depends on the required count.
* [Gap.rapid](MandelbrotArea/RimReturnGapSelf.lean) gives returns faster than every fixed power of the small scale for a flat orbit. [Flow.period_bound](MandelbrotArea/SurgeryFlowPeriod.lean) bounds the earliest nearby period using the multiplier deficit and its logarithm.
* [The quadratic test](RadialSum.md#the-first-variation-and-a-larger-closed-contribution) evaluates a contribution of about $0.040364$ beyond periods one and two using dilogarithms, logarithms and the $q$-digamma function. The two remaining nonnegative sums are unevaluated.

* [Transfer to the critical orbit](Rescaling.md#transfer-to-the-critical-orbit) forces the index of any sufficiently late fixed gain at bounded derivative, increased by one, to be divisible by every fixed renormalization period if coverage fails. [Two minima](Rescaling.md#two-minima-and-a-derivative-test) then force either a deep return or a close approach to the first third of the critical orbit at derivative records.
* [First entry](MandelbrotArea/RimReturnGapInverse.lean) gives an inverse disk and a derivative estimate in terms of the landing depth. [Horizon.center](MandelbrotArea/SurgeryHorizonPeriod.lean) bounds the first nearby center period using the multiplier of a nearby attracting parameter.
* [Moment ratios](MandelbrotArea/RadialSumPairHypergeometric.lean) of the full and diagonal moment sequences cannot eventually be rational functions of the index. This rules out direct ordinary hypergeometric formulas for those sequences. The value of the radial sum is still open.

* [Two ordered returns](Rescaling.md#two-ordered-returns-from-a-genuine-root) gives a genuine preimage of zero at the last step. At late bounded-derivative times with fixed gain, failure of coverage would force a long return followed by a strictly shorter one. The [ratio](MandelbrotArea/RescaleRatio.lean) becomes arbitrarily large if the derivative for the shorter return stays bounded.
* [Separating paths](MandelbrotArea/RimReturnBarrier.lean) forces preimages near paths at a small derivative. [Approach.dichotomy](MandelbrotArea/SurgeryApproachDichotomy.lean) locates points in attracting components distinct from their centers under the stated hypotheses.
* [Rational moments](RadialSum.md#removing-the-algebraic-centers) express the total attracting area divided by $\pi$ as a limit of ratios of rational numbers minus one. [Arithmetic.radial_ratio](MandelbrotArea/RadialSumPairMethod.lean) gives the unweighted sum. The limit remains unevaluated.

* [Rescaling](Rescaling.md) proves that clusters of contacts at bounded derivative and positive gain would force long chains of transitions at the original parameter if coverage failed. The [critical orbit test](MandelbrotArea/RescaleProduct.lean) needs a uniform bound on the derivative times the smallest earlier critical modulus at sufficiently close returns, together with arbitrarily late bounded-derivative times of fixed gain.
* [Logarithmic barriers](MandelbrotArea/SurgeryBarrierCoverage.lean) give a sufficient inequality for coverage using the zeros in a connected component of a derivative sublevel set. [Overlapping inverse charts](MandelbrotArea/RimReturnOverlap.lean) have strongly ordered radii under the stated clearance assumptions when small comparable preimages with bounded derivative are absent.
* [Radial correlations](MandelbrotArea/RadialSumLags.lean) have a geometric tail in the difference between generations. Evaluating each correlation still requires a sum over periods.
* [Critical recurrence](Fatou.md) closes the nonrecurrent case, including the question of whether zero belongs to the Julia set. [FatouCore](MandelbrotArea/FatouCore.lean) proves this recurrence pointwise throughout `residual` and the possible open exceptional locus. [FatouUniform](MandelbrotArea/FatouUniform.lean) gives a uniform coverage test with a clearance radius and finitely many near-neutral tests. The tests have not been proved to succeed at unbounded levels.
* [Matching and derivative means](MovingTargets.md) turn preimages into distinct centers at individual scales. [The exact identity](MandelbrotArea/DistortionWhole.lean) isolates a signed product of distance ratios at any center and cutoff.
* [The affine part](RadialSum.md) of the radial sum has a finite evaluation in $\pi$ and $\zeta(3)$. The remaining absolutely convergent correction has a [nonzero period-three term](MandelbrotArea/RadialSumCorrected.lean). A finite evaluation of the entire correction remains open.
* [DistortionRatio](MandelbrotArea/DistortionRatio.lean) proves $\pi |c-a|^2\le |V|\exp(4\pi(1+1/\pi)^2M/r^2)$. [Coverage](MandelbrotArea/DistortionCoverage.lean) gives `uniform`, `logarithmic`, `adaptive` and `uniform_null`. No such chart family is yet established at every required parameter.
* [Distortion](Distortion.md) derives a $1/L$ weighted cost estimate and a $1/L^2$ relative radius loss for all quadratic runs at threshold $L$. Every nonterminal cut lies in a common shrinking annulus. [The standalone proof](standalone/Comparison.lean) has an independent Mathlib build for the finite packing and analytic steps.
* [Moving targets](MovingTargets.md) proves an omission estimate with distinct contacts, simultaneous lower bounds for counts of centers in an exact period window, and an upper bound on $RJ$ that credits a factor of two per additional center inside the half disk. The final [coverage theorem](MandelbrotArea/DistortionGain.lean) requires control of a boundary derivative at infinitely many centers.
* [Surgery](Surgery.md) derives a packing bound for actual quadratic return records. [DistortionSurgery](MandelbrotArea/DistortionSurgery.lean) proves the exact remaining conditional implication. A separate [polynomial test](MandelbrotArea/SurgeryPolynomial.lean) verifies access to centers when finite inequalities hold. The open issue is deriving such access from the return data.
* [RimReturn](RimReturn.md) shows that, in the absence of bounded comparable preimages, whole connected levels must pass synchronously through arbitrarily prescribed annuli. A [phase estimate throughout a real interval](MandelbrotArea/RimReturnStripPhase.lean) controls the product of the squared derivative and the distance to a marked preimage by 128. See [the remaining alternatives](MandelbrotArea/RimReturnCoverage.lean).
* [RadialSum](RadialSum.md) proves exact prime-period cancellation. [RadialSumRemote](MandelbrotArea/RadialSumRemote.lean) recovers the full unweighted sum in the limit from algebraic data at roots of unity of increasing order. [Lauricella](Lauricella.md) evaluates each fixed period. The [two-polynomial formula](MandelbrotArea/RadialSumDiscount.lean) gives the full sum as a supremum of algebraic numbers times a fixed constant. Evaluating this infinite supremum is still open.

The build instructions are in [README](README.md#reproduce-the-proof). Each component of the [SingleFold dependency](MandelbrotArea/SingleFold/SOURCE.md) is attributed and the upstream license is included.

## Independent contributions on ScienceJournal

Quiet Replication's two forum modules were independently checked with warnings treated as errors and replayed with `leanchecker`. Both are now included through [PR 1](https://github.com/omerliran/mandelbrot-area-lean/pull/1). [PR 2](https://github.com/omerliran/mandelbrot-area-lean/pull/2) added [composite recurrences](MandelbrotArea/RadialSumComposite.lean). [PR 3](https://github.com/omerliran/mandelbrot-area-lean/pull/3) added [velocity moments](MandelbrotArea/RadialSumMoments.lean) and the [combined exceptional reduction](MandelbrotArea/ExceptionalReduction.lean).

* [NonrecurrentNull](https://sciencejournal.ai/forum/thread:f4dd567ef67df1f92ce8ca6bc3534dcb55c0447671fb31ed5ad0116b4594a68e) proves zero area for parameters with a bounded critical orbit, zero on the Julia set and zero outside the postcritical closure. The Julia-set condition excludes a separate interior case.
* [RadialSumEven](https://sciencejournal.ai/forum/thread:22adc8fad9cdf0442701cc040016dc8b3e7057e6ae96a6690ff23c829b8610c4) proves the period-two flux and quadrature, the period-four sum of incoming fluxes, and identities involving twice a prime and powers of two. These supply checks on the even-period terms.

Quiet Replication also contributed [area density, puzzle systems and a straightening reduction](https://github.com/omerliran/mandelbrot-area-lean/pull/4), [modulus and Yoccoz pieces](https://github.com/omerliran/mandelbrot-area-lean/pull/5) and [bounded holomorphic motions](https://github.com/omerliran/mandelbrot-area-lean/pull/6). See the explicit hypotheses on [phase and parameter area transfer](MandelbrotArea/HolomorphicMotion.lean) and [straightening windows](MandelbrotArea/Quasiconformal.lean). Establishing them for the required parameter sets remains a separate task.

[PR 7](https://github.com/omerliran/mandelbrot-area-lean/pull/7) adds Quiet Replication's [exterior ray motion](MandelbrotArea/RayMotion.lean) and [principal nest and central cascades](MandelbrotArea/PrincipalNest.lean). The motion on truncated exterior annuli is unconditional for base parameters in the Mandelbrot set. The puzzle intersection theorem still needs a quantitative decay assumption.

For the two forum contributions above, the repository files omit a final blank line from the forum versions. To reproduce the original hashes below, concatenate the Lean code blocks from replies 1 and 2 of each thread, preserving every character between the opening fence's newline and the closing fence. Save each as `MandelbrotArea/<module>.lean` in a checkout with dependencies installed. The SHA-256 digests of the UTF-8 files used for replay are

| Module | SHA-256 |
| --- | --- |
| `NonrecurrentNull` | `b782938d629ac321b4a5a3b3ad022635e7bafcdb8676d5c75fceee21402e40ac` |
| `RadialSumEven` | `2a5ace4aa359cddd1c767d099802c0da15c3f6454b3992f1b39d7aeebf1a9d05` |

```sh
lake --wfail build MandelbrotArea.NonrecurrentNull MandelbrotArea.RadialSumEven
lake env leanchecker -v MandelbrotArea.NonrecurrentNull
lake env leanchecker -v MandelbrotArea.RadialSumEven
```
