# Moving the components together

A [model](MandelbrotArea/PerturbIdentify.lean) deforms the quadratic family
to the rescaled return map in a [window](Perturbation.md) of period $p$.
The deformation parameter $e$ lies in the open unit disk. The center
of the window is $a$ and the multiplier derivative there is $J$.
Write $H$ for the full attracting locus. At the endpoint of the deformation
the scaled parameter $s$ corresponds to the original parameter $y=a+2s/J$.

## Component matching

[Model.sufficient](MandelbrotArea/PerturbCopyArea.lean) constructs models
with $e=r$ for any $0<r<1$ at sufficiently large normalized isolation.
[Model.copies](MandelbrotArea/PerturbCopy.lean) matches each component $U$
of $H$ with a distinct actual component $G_U$ of period $p\,\mathrm{per}(U)$,
preserving the multiplier in scaled coordinates. It exhausts the components
whose centers are in the bounded return locus. Moreover
$$
 \sum_U \left|\frac{|J|^2}4\,|G_U|-|U|\right|\le64\pi |e|
$$
by [Model.variation](MandelbrotArea/PerturbCopyArea.lean).
For a component $G$ of period $pk$, deciding whether it occurs here only
requires checking its center. The scaled parameter must have modulus at
most four, as must each of the first $k$ sampled orbit points with indices
$0,p,\ldots,(k-1)p$. [Pass_limit](MandelbrotArea/PerturbTest.lean)
recovers the unweighted sum as a limit of the resulting scaled component
area sums. Each fixed period uses finitely many tests. The full expression
still ranges over all periods.

## Tracking boundary points

The inverse multiplier sheets give a [motion](MandelbrotArea/PerturbMotion.lean)
of $H$. Harnack applied to differences gives a two-sided estimate on
the [closed graph](MandelbrotArea/PerturbGraph.lean). Thus the motion
extends to a [homeomorphism of the closures](MandelbrotArea/PerturbHomeomorph.lean).
For each $x\in\overline H$ the moving point is
[analytic](MandelbrotArea/PerturbTrace.lean) in the deformation parameter,
by a normal family argument. For $x\in\overline H\setminus H$, the
corresponding physical point $y$ lies on the boundary of $M$.

Write $S(x,U)=|x-a_U|^2|J_U|^2$ for the squared normalized distance to the
center of $U$. The two-sided [score estimate](MandelbrotArea/PerturbScore.lean) is
$$
 64S(y,G_U)\le(64S(x,U))^\kappa,\qquad
 64S(x,U)\le(64S(y,G_U))^\kappa,\qquad
 \kappa=\frac{1+|e|}{1-|e|}.
$$
It uses Harnack for the logarithm of eight times the distance from the
moving point to the moving center divided by the conformal radius.
Koebe's quarter theorem bounds this ratio from below. The bound is
uniform even as the conformal radius tends to zero.

[Model.coverage_of_power](MandelbrotArea/PerturbCoverage.lean) proves
coverage at $y$ if there are distinct $U_j$ with
$S(x,U_j)\le K(j+1)^\delta$ and $\delta(1+|e|)\le1-|e|$.
In particular, infinitely many bounded scores suffice. This transfers
a sufficient condition. It leaves open whether every infinitely
renormalizable parameter satisfies the coverage inequality.
