# How much of the renormalizable locus satisfies coverage?

The coverage inequality asks for $N$ distinct attracting components $C$
with $\pi|c-a_C|^2\le K N |C|$, for every sufficiently large $N$ and
some fixed $K>0$ depending on $c$. Here $a_C$ is the center.
The theorem `Ample c` and the proof of nullity are described in
[Towers.md](Towers.md#the-coverage-test).

The [level definition](MandelbrotArea/Renormalizations.lean) requires
a degree-two quadratic-like restriction of $f_c^q$ retaining the
critical orbit under the return map. Its central little filled set
meets each nontrivial translate in at most one point. `UnboundedLevels`
means these periods are arbitrarily large. The more restrictive
[`PrimitiveInfinite`](MandelbrotArea/QuadraticLike.lean) specifies
a nested sequence of connected little filled sets with disjoint
translates, strictly increasing periods and divisibility.

## Verified conclusions

Write $J_C$ for the derivative of the attracting multiplier at the
center and $s(c,C)=|J_C|^2|c-a_C|^2$. The area lower bound
$\pi\le |C|\,|J_C|^2$ makes $s(c,C)<5$ sufficient for
$\pi|c-a_C|^2<5|C|$.

* **Every open disk meeting $\partial M$ contains a set of Hausdorff
  dimension at least $1/57$ of primitively infinitely renormalizable
  parameters satisfying $s(c,C)<5$ at unbounded periods.** This holds
  with any prescribed lower cutoff for the first period of the
  constructed tower. See `strong_dimension` in
  [DenseScore.lean](MandelbrotArea/DenseScore.lean).
* In the relative topology of either of the two renormalizable sets
  above **intersected with $\partial M$**, the parameters satisfying
  this repeated inequality form a dense $G_\delta$. Consequently
  coverage holds on a residual set. Both the repeated inequality
  and coverage have planar measure zero. These are `boundary_levels`
  and `boundary_primitive` in
  [RelativeGeneric.lean](MandelbrotArea/RelativeGeneric.lean).
* **Coverage implies membership in $\partial M$**, even without a
  renormalization hypothesis. Thus for either renormalizable set
  before intersection, coverage is dense in it if and only if the
  whole set is contained in the boundary. See `ample_boundary` in
  [CoverageFrontier.lean](MandelbrotArea/CoverageFrontier.lean) and
  `dense_iff` in [RelativeGeneric.lean](MandelbrotArea/RelativeGeneric.lean).

These theorems are in `MandelbrotArea.Periods.Renorm.Landing`.
A dense $G_\delta$ of area zero leaves open the area of its complement.
The construction does not verify the coverage inequality for every
infinitely renormalizable parameter.

## Windows in an arbitrary boundary disk

A [window](MandelbrotArea/Windows.lean) consists of a period $m+1$,
a center $a$, a nonzero dynamical scale $\rho$ and a nonzero parameter
scale $\tau$. With $t=a+\tau s$, the required estimate is

$$\left|\frac{f_t^m(\rho^2u+t)}{\rho}-(s+u)\right|\le10^{-3}
\qquad (|s|\le4,\ |u|\le16).$$

There is also a first-return condition on $|z|\le3|\rho|$. The
[existence proof](MandelbrotArea/ArbitraryWindows.lean) produces
a full window in any boundary disk with $m$ arbitrarily large.

1. [OppositeCycle.lean](MandelbrotArea/OppositeCycle.lean) finds
   $c_0$ in the disk with $f_{c_0}^q(c_0)=-c_0$ and the latter point
   repelling for $f_{c_0}^q$. The repelling fixed point continues
   analytically as $b(t)$ with $D=1+b'(c_0)\ne0$. Nonvanishing uses
   simplicity of the critical relation.
2. [RepellingPreimages.lean](MandelbrotArea/RepellingPreimages.lean)
   gives preimages of zero arbitrarily near $-c_0$. Otherwise the
   iterates on a whole disk omit zero and a preimage of zero.
   Schottky's theorem bounds the derivatives there, contradicting
   repulsion.
3. Continue the finite landing branch near zero backwards, then
   prepend arbitrarily many inverse cycles contracting to $b(t)$.
   Reflection is possible because $f_t$ is even.
   [UniformPassage.lean](MandelbrotArea/UniformPassage.lean) produces
   inverse branches $H(t,z)$ of $f_t^m$ close to $-b(t)$, with a
   uniform separation from zero before landing.
4. A [diagonal zero](MandelbrotArea/PassageCenter.lean) gives
   $H(a,0)=a$. Use $\rho=\partial_z H(a,0)$ and
   $\tau=\rho^2/D$. Two Schwarz estimates control the quadratic
   error in $z$ and the variation in the parameter. In
   [InverseResidual.lean](MandelbrotArea/InverseResidual.lean)
   the error in approximating
   $H(t,\rho y)-(\rho^2u+t)$ by $\rho^2(y-(s+u))$ is strictly
   less than $|\rho|^2/1000$ for $|y|\le21$. Circle comparison
   solves the inverse equation within $1/1000$ of $s+u$.
   Separation gives the first-return condition.
5. [RelativeTree.lean](MandelbrotArea/RelativeTree.lean) nests
   child windows inside any starting window. The
   [realization](MandelbrotArea/RelativeBands.lean) supplies the actual
   restrictions and their disjointness. A family of 32 choices uses
   the two imaginary directions with sixteen lengths each. The
   [separation estimate](MandelbrotArea/RelativeDimension.lean) gives
   the dimension bound. In normalized coordinates $|s|\le51/50$
   and $|J_C\tau|\le21/10$, so $s(c,C)<5$.

## Why coverage forces boundary accumulation

Let $w_C=|C|/(|C|+\pi|c-a_C|^2)$. If coverage holds then, for
arbitrarily large $N$, at least $N$ terms are at least $1/((K+1)N)$.
Removing any fixed finite set still leaves a positive mass for large $N$.
Therefore [the series diverges](MandelbrotArea/CoverageKernel.lean).
Since the component areas are summable, arbitrarily small disks about
$c$ must contain infinitely many centers. A disk contained in $M$ can
contain centers from at most one component, which proves the claim.

A separate theorem on the full boundary allows any countable family
of strictly increasing period sequences and arbitrarily small positive
errors $d_n$. A dense $G_\delta$ meets, infinitely often along each
sequence, the disks of radius $(1+d_n)$ times the center inradius.
See [BoundaryHits.lean](MandelbrotArea/BoundaryHits.lean) and
[GenericCoverage.lean](MandelbrotArea/GenericCoverage.lean).
When $d_n\le1$ the same nullity conclusion follows.
