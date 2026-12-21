# From dynamical cuts to a conditional area comparison

**What is proved.** The weighted cost of the nonterminal cuts in an actual quadratic return tends to zero as the threshold increases. The retained target contains a disk with relative radius tending to one. Independently, local implicit equations with suitable integral bounds imply the required parameter area comparison.

**What is open.** The parameter homeomorphisms with those equations and bounds have yet to be constructed. The small cost is an estimate in the dynamical plane. It cannot serve as a bound on parameter distortion until such a construction is proved.

[Swarm subgoal](https://sciencejournal.ai/swarm/goal/goal:23fef6bc5b6c1ab806c9e4946d94540d09faed721ccc002c80d90788322e698f/discussion) · [Return construction](Surgery.md) · [Research ledger](ResearchLedger.md)

## Which geometric copies can exist

For every noncenter $c$, there is an
[exact characterization](MandelbrotArea/SurgeryRadialEquivalence.lean)
of the geometric condition [below](#pointwise-coverage-from-shrinking-copies).
A family of uniformly bounded distortion with the three marks and
centers approaching $c$ exists if and only if infinitely many components
$V$ satisfy $\mathrm{score}(c,V)\le B$ for one finite $B$.
This assertion concerns the marks only. No hybrid conjugacy is produced.

### Realization with a radial map

Take the center $a$ of $V$ and $J$ the absolute derivative of
its multiplier map at $a$. For
$\mathrm{score}(c,V)=|c-a|^2J^2\le 16^{2m}$ use
$$
 H(z)=a+(c-a)z|z|^{2m}.
$$
It is a [plane homeomorphism](MandelbrotArea/SurgeryRadialHomeo.lean)
with $\|DH\|^2\le(2m+1)|\det DH|$.
The [differential estimate](MandelbrotArea/SurgeryRadialBound.lean)
also holds at zero, even though the derivative vanishes there for
positive $m$. We have $H(0)=a$, $H(1)=c$ and
[the inner disk maps](MandelbrotArea/SurgeryRadialMark.lean)
into $B(a,1/(4J))\subset V$. As the components have summable areas,
infinitely many bounded scores [supply centers arbitrarily close](MandelbrotArea/SurgeryRadialNearby.lean)
to $c$. This proves the converse.

### Allowing unbounded distortion

Let $P=32\pi\cdot\mathrm{rate}(1/4)$.
For a sequence of marked maps with distinct centers, let $K_j$
be distortion bounds for the approximants of map $j$. It suffices for
[coverage](MandelbrotArea/SurgeryRadialVariable.lean) that for some real $B$
$$
 P K_j \le B+\log(j+1) \quad\text{for all }j\ge0 .
$$
Indeed, the score bound is at most $4\exp(P K_j)$.
This applies to [straightening copies](MandelbrotArea/SurgeryRadialGrowing.lean)
with $K_j=(1+k_j)/(1-k_j)$. No diameter hypothesis is needed in
this version. Failure of coverage would force unbounded excess over
$\log(j+1)$ for every such sequence, with this particular coefficient
$P$. These estimates do not yet construct the required sequence.

## Pointwise coverage from shrinking copies

The [swarm straightening question](https://sciencejournal.ai/swarm/goal/goal:87c0229d4e65734011993914634a92ee64a9c75d075db0fe9f2a1359f6cef0ed/work)
uses shrinking quasiconformal parameter copies to study nullity.
With the definitions in this repository, Lean proves a pointwise
[coverage theorem](MandelbrotArea/SurgeryCopiesCoverage.lean).
Each infinitely renormalizable parameter with the stated shrinking
copies satisfies `Ample`. The proof also gives infinitely many
components with uniformly bounded score.

Here is the weaker [geometric criterion](MandelbrotArea/SurgeryCopiesCluster.lean).
Let $c$ be any parameter other than a center. Suppose a family of
plane homeomorphisms $H$ satisfies
$$
 H(0)\text{ is a center},\qquad H(B_{1/4})\subset M,\qquad
 c\in H(B_{5/2}),\qquad \inf_H |H(0)-c|=0,
$$
where $B_r=B(0,r)$. Assume each $H$ is a **pointwise** limit on
$B_4$ of plane homeomorphisms $h$ which are $C^1$ there and satisfy
$\|Dh\|^2\le K|\det Dh|$ with a common finite $K$. No estimates
on inverse convergence, no nesting and no individual period
constraints are needed. The Beltrami bound
$|\partial_{\bar z}h|\le k|\partial_z h|$ with $0\le k<1$
[gives](MandelbrotArea/SurgeryCopiesDilatation.lean) $K=(1+k)/(1-k)$.

### Two distance comparisons

Let $E=\exp(8\pi K\cdot\mathrm{rate}(1/4))$ with
$\mathrm{rate}(u)=4\pi(1+1/\pi)^2/u^2$.
For $|a|\le5/4$, use $z\mapsto h(a+2z/3)$ on $B_4$. The
[polar estimate](MandelbrotArea/SurgeryCopiesScale.lean) gives
$|h(a)-h(x)|\le E|h(a)-h(y)|$ if
$|x-a|\le4/3$ and $|y-a|\ge1/6$. Take $a=0$ and, if necessary,
$a=x/2$. [Passing to limits](MandelbrotArea/SurgeryCopiesLimit.lean) gives
$$
 |H(x)-H(0)|\le E(1+E)|H(y)-H(0)|
 \qquad (|x|\le5/2,\ |y|=1/6).
$$
Consequently $M$ contains an open disk about $H(0)$ of radius at
least $|c-H(0)|/(E(1+E))$. The center inradius bound
[controls the score](MandelbrotArea/SurgeryCopiesScore.lean) by
$E^2(1+E)^2$. Approaching $c$ supplies infinitely many distinct
centers. This implies the finite-set coverage inequality.

### From straightening to the marks

For $|w|<1/4$ suppose the critical point is in the filled set of a
quadratic-like return at $H(w)$, conjugate on that set to
$z\mapsto z^2+w$ by a homeomorphism fixing zero.
[Boundedness](MandelbrotArea/SurgeryCopiesHybrid.lean) gives $H(w)\in M$,
and the conjugacy at $w=0$ gives a periodic critical point at $H(0)$.
If the diameters of $H(B_3)$ approach zero and $c\in H(B_{5/2})$,
the remaining mark follows. The argument uses no result about the
area of a quasiconformal image. Constructing such families for all
infinitely renormalizable parameters is still open.

## The weighted estimate

Let $R>0$ be the scale, $\tau>0$ the return constant and $L>0$ the cutting threshold. A [run](MandelbrotArea/SurgeryRuns.lean) follows a branch back until the first visit below the threshold. At preceding cut $j$, a target $f_j$ and a source $g_j$ satisfy $f_j=f_c^j\circ g_j$, where $f_c(z)=z^2+c$. The mark $v_j$ satisfies $g_j(v_j)=c$. Define

$$
a_j=1-|v_j|,\qquad P_j=\tau R|(f_c^j)'(c)|,\qquad
m_j=\frac{\tau R^2 a_j}{32 |g_j'(v_j)|},\qquad
t_j=\frac{a_j |f_j'(v_j)|}{32R}.
$$

Then $P_j\ge L$ and $P_j a_j^2=1024m_jt_j$. The packing estimate bounds $\sum m_j^2$ by an absolute constant $C$. The width $t_j$ is a removed disk radius divided by $R$. Put $y=|f'(0)|/R$ for the final univalent target $f$. Since its area is at least $\pi |f'(0)|^2$, the two [retention inequalities](MandelbrotArea/DistortionLoss.lean) give

$$
\sum t_j^2+y^2\le1024^2,\qquad
1024-y\le2048\sum a_j^2.
$$

Write $T=\sum P_j a_j^2$ and $S=\sum a_j^2$. Keeping the term $y^2$ yields

$$
\sum t_j^2\le 2048(1024-y)\le 2^{22}S,\qquad
T^2\le 1024^2 C\sum t_j^2\le 2^{42}CS.
$$

As $LS\le T$, one has $LT\le2^{42}C$ including the case $T=0$. This also gives $L^2 S\le2^{42}C$ and $L^2(1024-y)\le2^{53}C$.

* [DistortionCharges](MandelbrotArea/DistortionCharges.lean) proves the abstract finite-sum inequalities.
* [DistortionLoss](MandelbrotArea/DistortionLoss.lean) proves `decay`, `decay_margins` and `decay_radius` for actual runs. Its `small_cost` supplies arbitrarily late runs of arbitrarily small cost and scale for any `InfiniteReturns` parameter, with the universal constants from `Surgery.available`.

## Consequence for the physical positions of the cuts

If $f$ is univalent on the unit disk, fixes zero, maps into $B(0,H)$ and omits $z$ with $|z|<H$, then

$$
|f'(0)|(1+|z|/H)^2\le4|z|,\qquad
(H-|z|)^2\le4H(H-|f'(0)|).
$$

[DistortionSlit](MandelbrotArea/DistortionSlit.lean) applies the Koebe quarter theorem to $f/(1+u f)^2$ with $u z=|z|/H$. The auxiliary map is injective on $B(0,H)$ and has derivative one at zero.

For $H=1024R$, [DistortionRim](MandelbrotArea/DistortionRim.lean) now gives

$$
B\left(0,\left(1024-\frac{\sqrt{2^{65}C}}{L}\right)R\right)
\subseteq f(\mathbb D).
$$

The excluded points $f_c^j(c)$ of **every nonterminal cut** therefore lie in the complementary outer annulus. This statement makes no analogous assertion about the terminal mark. The disk inclusion is useful for large $L$, and is vacuous for a nonpositive inner radius.

## Passing to a parameter chart

The [analytic bound](MandelbrotArea/DistortionRatio.lean) uses a plane homeomorphism $h$, $0<r\le1$ and a source annulus $\mathcal A=\{r/2<|z|<4\}$. The restrictions of $h$ to almost every circle and almost every radial segment are absolutely continuous. Suppose $h$ is real differentiable almost everywhere and $\|Dh\|^2\le\kappa|\det Dh|$ almost everywhere on $\mathcal A$, with $\kappa$ nonnegative and integrable. If $h(B(0,r))\subset U$ with $|U|<\infty$ and $|x|\le2$, then

$$
\pi|h(x)-h(0)|^2\le |U|\exp\left(\frac{4\pi(1+1/\pi)^2}{r^2}
\int_{\mathcal A}\kappa\,dA\right).
$$

The [upper estimate](MandelbrotArea/DistortionUpper.lean) uses the area formula on the measurable set of differentiability and Cauchy–Schwarz. It does not assume that images of null sets are null. For the [lower estimate](MandelbrotArea/DistortionLower.lean), take the truncated logarithm of distance to $h(0)$. Lifting a segment to a nearest boundary point and an outward ray through $h(x)$ supplies [two circle crossings](MandelbrotArea/DistortionReach.lean). On each selected circle the variation is at least twice the oscillation between two values. A radial segment joins the circles.

In the [implicit formulation](MandelbrotArea/SurgeryImplicit.lean) a local equation $F(h(z),z)=0$ may vary with the point. At that point $F$ must be jointly real differentiable with nonzero complex derivative in the first variable. The second-variable derivative has the same distortion inequality as $Dh$, since the two maps differ by a complex scalar.

For $\kappa=B+\sum P_j W_j$, the profiles $W_j$ may overlap. If they are nonnegative and have integrals at most $ALa_j^2$, the bound becomes $\int\kappa\le16\pi B+2^{42}AC$ for $A,B\ge0$. [`charged_coverage`](MandelbrotArea/DistortionLoss.lean) needs such placements with $h(0)$ the actual center, $h(x)=c$ and $U$ the corresponding attracting component at arbitrarily large periods. The threshold may vary. [`logarithmic`](MandelbrotArea/DistortionCoverage.lean) also allows slowly growing total distortion.

## Reproduce just the comparison theorem

[Comparison.lean](standalone/Comparison.lean) contains the analytic and finite-sum implications as a single Mathlib-only module. The separate project uses the same pinned Lean and Mathlib versions. Its unqualified namespace in the file is `MandelbrotArea.Periods.Distortion`. Start at `Payment.area_threshold` and `Regular.area`.

```sh
cd standalone
lake exe cache get
lake --wfail build
lake env lean Audit.lean
lake env leanchecker -v Comparison
```

The [full build](README.md#reproduce-the-proof) additionally checks the return construction, Koebe argument, and coverage statements in the Mandelbrot library. The standalone proof repeats declarations from that library, so import a single version in a given Lean module.
