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
* [Surgery](Surgery.md) derives a packing bound for actual quadratic return records. [DistortionSurgery](MandelbrotArea/DistortionSurgery.lean) proves the exact remaining conditional implication. The open issue is transferring this bound to parameter deformations.
* [RimReturn](RimReturn.md) shows that, in the absence of bounded comparable preimages, whole connected levels must pass synchronously through arbitrarily prescribed annuli. See [the remaining alternatives](MandelbrotArea/RimReturnCoverage.lean).
* [RadialSum](RadialSum.md) proves exact prime-period cancellation. [RadialSumRemote](MandelbrotArea/RadialSumRemote.lean) recovers the full unweighted sum in the limit from algebraic data at roots of unity of increasing order. [Lauricella](Lauricella.md) evaluates each fixed period. The full sum is open under the swarm's finite-expression requirement.

The build instructions are in [README](README.md#reproduce-the-proof). Each component of the [SingleFold dependency](MandelbrotArea/SingleFold/SOURCE.md) is attributed and the upstream license is included.
