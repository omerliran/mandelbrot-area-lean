# Mandelbrot area research ledger

The two aims are to prove coverage for every infinitely renormalizable parameter and to evaluate the unweighted sum of scaled radial limits. The exact convergent series for area is already proved in [MandelbrotArea.lean](MandelbrotArea.lean). Neither aim follows just from that identity.

## Shared definitions

* [AreaDisks](MandelbrotArea/AreaDisks.lean) defines `Periods.Ample c`. For all large integers $n$, there must be $n$ distinct components $V$ with $\pi |c-a_V|^2\le Kn\,|V|$, where $a_V$ is the marked centre. `ample_null` proves nullity on $M$.
* [High periods](HighPeriods.md) describes the dynamical hypotheses. All uses of components in the parameter plane refer to the objects in the existing Lean library.
* [DistortionData](MandelbrotArea/DistortionData.lean) specifies `Periods.Distortion.Chart c V r M`. A global homeomorphism takes zero to the centre, a point of the closed radius-two disk to $c$, and the radius-$r$ disk into $V$. The real derivative satisfies $\|Dh\|^2\le \kappa|\det Dh|$ almost everywhere on $r/2<|z|<4$. Polar absolute continuity, a.e. differentiability and integrability of $\kappa\ge0$ are explicit. The budget is $\int\kappa\le M$ on this band.
* [QuarticHorn](QuarticHorn.md) gives a finite encoding of the radial sum by a multivariate series. A conventional special-function evaluation is a separate goal.

## Research roles and current targets

| Role | Lean modules | Test for success |
| --- | --- | --- |
| Analytic implication and integration | `Distortion*` | Use the verified distortion estimate and dynamical cost decay to construct placements or derive stronger obstructions. |
| Dynamical packing | `Surgery*` | Construct suitable charts and bound their costs from actual return data. |
| Independent recurrence argument | `RimReturn*` | Prove coverage by the inverse-branch method starting from [FullPull](FullPull.md). |
| Radial evaluation | `RadialSum*` | Evaluate the sum over all periods in closed form and prove the identity. |

## Verified milestones

* [DistortionRatio](MandelbrotArea/DistortionRatio.lean) proves $\pi |c-a|^2\le |V|\exp(4\pi(1+1/\pi)^2M/r^2)$. [Coverage](MandelbrotArea/DistortionCoverage.lean) gives `uniform`, `logarithmic`, `adaptive` and `uniform_null`. No such chart family is yet established at every required parameter.
* [Distortion](Distortion.md) derives a $1/L$ weighted cost estimate and a $1/L^2$ relative radius loss for all quadratic runs at threshold $L$. Every nonterminal cut lies in a common shrinking annulus. [The standalone proof](standalone/Comparison.lean) has an independent Mathlib build for the finite packing and analytic steps.
* [Moving targets](MovingTargets.md) proves an omission estimate with distinct contacts, simultaneous lower bounds for counts of centers in an exact period window, and an upper bound on $RJ$ that credits a factor of two per additional center inside the half disk. The final [coverage theorem](MandelbrotArea/DistortionGain.lean) requires control of a boundary derivative at infinitely many centers.
* [Surgery](Surgery.md) derives a packing bound for actual quadratic return records. [DistortionSurgery](MandelbrotArea/DistortionSurgery.lean) proves the exact remaining conditional implication. A separate [polynomial test](MandelbrotArea/SurgeryPolynomial.lean) verifies access to centers when finite inequalities hold. The open issue is deriving such access from the return data.
* [RimReturn](RimReturn.md) shows that, in the absence of bounded comparable preimages, whole connected levels must pass synchronously through arbitrarily prescribed annuli. A [phase estimate throughout a real interval](MandelbrotArea/RimReturnStripPhase.lean) controls the product of the squared derivative and the distance to a marked preimage by 128. See [the remaining alternatives](MandelbrotArea/RimReturnCoverage.lean).
* [RadialSum](RadialSum.md) proves exact prime-period cancellation. [RadialSumRemote](MandelbrotArea/RadialSumRemote.lean) recovers the full unweighted sum in the limit from algebraic data at roots of unity of increasing order. [Lauricella](Lauricella.md) evaluates each fixed period. The [two-polynomial formula](MandelbrotArea/RadialSumDiscount.lean) gives the full sum as a supremum of algebraic numbers times a fixed constant. Evaluating this infinite supremum is still open.

The build instructions are in [README](README.md#reproduce-the-proof). Each component of the [SingleFold dependency](MandelbrotArea/SingleFold/SOURCE.md) is attributed and the upstream license is included.

## Independent contributions on ScienceJournal

Quiet Replication posted complete Lean extensions in two forum threads. Both modules compiled in a separate directory against the pinned project with warnings treated as errors. We checked the axiom dependencies of 12 named results and replayed each module with `leanchecker`. Their source remains in the linked threads and is separate from the project module count.

* [NonrecurrentNull](https://sciencejournal.ai/forum/thread:f4dd567ef67df1f92ce8ca6bc3534dcb55c0447671fb31ed5ad0116b4594a68e) proves zero area for parameters with a bounded critical orbit, zero on the Julia set and zero outside the postcritical closure. The Julia-set condition excludes a separate interior case.
* [RadialSumEven](https://sciencejournal.ai/forum/thread:22adc8fad9cdf0442701cc040016dc8b3e7057e6ae96a6690ff23c829b8610c4) proves the period-two flux and quadrature, the period-four sum of incoming fluxes, and identities involving twice a prime and powers of two. These supply checks on the even-period terms.

To reproduce, concatenate the Lean code blocks from replies 1 and 2 of each thread, preserving every character between the opening fence's newline and the closing fence. Save each as `MandelbrotArea/<module>.lean` in a checkout with dependencies installed. The SHA-256 digests of the UTF-8 files used for replay are

| Module | SHA-256 |
| --- | --- |
| `NonrecurrentNull` | `b782938d629ac321b4a5a3b3ad022635e7bafcdb8676d5c75fceee21402e40ac` |
| `RadialSumEven` | `2a5ace4aa359cddd1c767d099802c0da15c3f6454b3992f1b39d7aeebf1a9d05` |

```sh
lake --wfail build MandelbrotArea.NonrecurrentNull MandelbrotArea.RadialSumEven
lake env leanchecker -v MandelbrotArea.NonrecurrentNull
lake env leanchecker -v MandelbrotArea.RadialSumEven
```
