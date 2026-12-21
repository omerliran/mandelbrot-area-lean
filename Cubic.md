# A cubic bound from two closest visits

Use $P_i(c)=f_c^i(c)$ and $D_i(c)=(f_c^i)'(c)$ for $f_c(z)=z^2+c$.
The derivative defining $D_i$ is in the dynamical plane. In the
namespace `MandelbrotArea.Periods.Renorm.Visits` the theorem
[`cubic`](MandelbrotArea/CubicOrbit.lean) says

$$
 \boxed{\displaystyle |D_n(c)|\ge (n+1)^{-3}}
$$

whenever $f_c$ has no attracting cycle of period at most $n$.
This is uniform in the parameter, including parameters outside $M$.
For every infinitely renormalizable parameter it holds for **every** $n$.
For context, see [Levin, Przytycki and Shen on lower Lyapunov exponents](https://arxiv.org/abs/1304.6178).

## Rates past the shielded horizon

Let $c$ be infinitely renormalizable and fail coverage. Use the
[orbit notation below](#the-logarithmic-derivatives-at-both-visits)
and put $V_n=P_n'(c)/P_n(c)$. Fix $B,T\ge1$, $\eta,\sigma>0$
and a nonnegative integer $m$. At any $B$-shielded time $k$ consider
$$
 i<j\le k,\quad |x_i|,|x_j|\le T,\quad E_i\ge\eta,\quad E_j\ge(1+\sigma)E_i .
$$
For every $\varepsilon>0$, when $|x_j-x_i|$ is sufficiently small,
[Lean proves simultaneously](MandelbrotArea/CubicWindowStretch.lean) for
**all** $0\le n\le k+m(k+1-i)$ that
$$
\begin{aligned}
 d_j |V_n-V_k| &\le \varepsilon(1+\log^+ |x_n|),\\
 d_j |L_n| &\le \varepsilon(1+\log^+ |x_n|+\log^+(1/E_n)).
\end{aligned}
$$
Here $\log^+ t=\max(0,\log t)$. There is no derivative floor or
position bound on the later test index $n$. One can replace the
expansion hypothesis by a fixed bound on the number of visits to
a fixed neighborhood of $x_i$ through $j$ alone.
The [coverage criterion](MandelbrotArea/CubicWindowTest.lean)
allows the witness to occur **after** $k$. The integer $m$ must
be chosen before the tolerance. The existence of such witnesses
for all infinitely renormalizable parameters is open.

### What changes in the proof

The [earlier full-prefix estimates](Surgery.md#parameter-motion-across-the-whole-orbit-segment)
already controlled the weighted rates through $k$ with factor $d_k$.
In particular, the zero limit of the rate difference in those units
was known in this project. The proofs below give alternative arguments
and use a cutoff at $j$.

1. [Extend the shield](MandelbrotArea/CubicWindowExtend.lean) to
$l=i+(m+1)N(j-i)$ for a fixed $N$. The spacing theorem gives
$k+1-i\le N(j-i)$. A repeated lag estimate keeps $|P_l|$
comparable to $|P_k|$. The extra disk estimate controls the
preimages of zero through $l$.
2. Normalize at $l$. The original pair stays close and the same
count through $j$ works in a smaller disk. At fixed expansion
the [count is automatic](#expanding-returns-have-bounded-visit-counts).
3. [Apply the weighted prefix bound](MandelbrotArea/CubicWindowReach.lean)
with horizon $l$. Uniform distance retention at the second visit
lets us use $d_j$ for the entire segment. [Changing coordinates back](MandelbrotArea/CubicWindowTranslate.lean)
costs only a fixed multiple of the error.

## The rate difference vanishes at every strong collision

Fix $B,T\ge1$, $\eta>0$, and an infinitely renormalizable
parameter $c$ failing coverage. Use the [orbit notation below](#the-logarithmic-derivatives-at-both-visits).
For every $\varepsilon>0$ there is a $\delta>0$ such that at
every $B$-shielded time $k$,
$$
 i<j\le k,\quad |x_i|,|x_j|\le T,\quad |x_j-x_i|\le\delta,\quad E_i\ge\eta
 \quad\Longrightarrow\quad
 d_j|L_j-L_i|<\varepsilon.
$$
Here $E_i=|D_{i+1}|$ is real, while $L_i$ is the logarithmic
parameter derivative of the **complex** $D_{i+1}$.

[Lean also proves the contrapositive coverage criterion](MandelbrotArea/CubicRateCoverage.lean).
It suffices to exhibit such pairs with a fixed positive lower bound
on this product at arbitrarily small separations. There is no multiplier
penalty and the distance is to the centers through period $j+1$.
The limit $v$ in the [logarithmic inequality](Surgery.md#a-sharp-derivative-test-for-expanding-revisits)
is zero, even at strictly expanding collisions. This recovers the
[existing conclusion in $d_k$ units](MandelbrotArea/RimReturnPlaneFlatUniversal.lean)
by a second argument and puts the finite criterion in $d_j$ units.

* For ratios $E_j/E_i$ approaching one, apply the [exterior estimate](MandelbrotArea/CubicRateRatio.lean)
using the analytic normalized ratio at the two exit steps. This gives
[a uniform bound for small gains](MandelbrotArea/CubicRateSlow.lean).
* At any fixed gain the [individual bounds](#expanding-returns-have-bounded-visit-counts)
apply. The count used here also follows from the [earlier classification](Surgery.md#expanding-and-parabolic-collisions).
* [Combine](MandelbrotArea/CubicRateTogether.lean) the cases, [rescale the orbit to end at $j$](MandelbrotArea/CubicRateOwn.lean),
and use [automatic smallness](MandelbrotArea/RimReturnPlaneLagAutomatic.lean)
of the shielded scale at close pairs.

The estimate allows two equal nonzero limiting rates at a neutral
collision. The existence of pairs violating the estimate for every
infinitely renormalizable parameter is open.

## Expanding returns have bounded visit counts

Use the [orbit notation below](#the-logarithmic-derivatives-at-both-visits).
Fix $B,T\ge1$ and $\eta,\varepsilon>0$.
There are $d,\theta>0$ and an integer $N$ uniform over all
infinitely renormalizable $c$ and all $B$-shielded times $k$.
If
$$
 i<j\le k,\quad |x_i|,|x_j|\le T,\quad |x_i-x_j|\le d,
 \quad E_i\ge\eta,\quad E_j\ge(1+\varepsilon)E_i,
$$
then [every visit](MandelbrotArea/CubicRepelUniform.lean)
$l\le k$ with $|x_l-x_i|\le d$ has $E_l>\theta$.
[There are at most $N$ such visits](MandelbrotArea/CubicRepelCount.lean).
No margin at the end of the orbit, failure of coverage, or
smallness of $|P_k|$ is needed for this count.

In particular, if coverage fails for fixed $c$, then
$d_j|L_i|,d_j|L_j|\to0$ as $|P_k|+|x_j-x_i|\to0$
under these conditions. This uses the previous two-visit result.

### Why weak visits cannot accumulate

Put $h=j-i$, $r=|P_k|$ and $L=\alpha r$ for a fixed multiple
below every $|P_a|$ through time $k$. On a disk of radius
comparable to $r^2$ about $P_{i+1}$, [the image under $f_c^h$](MandelbrotArea/CubicRepelImage.lean)
is within $O(r^2)$ of $c$. Its derivative at the center has
modulus $E_j/E_i$. On a smaller uniform disk the return expands
distances by at least $1+\varepsilon/2$.

Apply the [quarter theorem to $f_c^h-\mathrm{id}$](MandelbrotArea/CubicRepelFixed.lean).
This gives a unique nearby fixed point $z$. On a whole disk
about $z$ of radius $\rho L^2$ it is the only such point and
[no positive iterate through $h$ hits $c$](MandelbrotArea/CubicRepelAnchor.lean).

Suppose there were an arbitrarily weak visit very close to $z$.
The [balanced short return argument](MandelbrotArea/CubicRepelExclusion.lean)
then gives a period $q$ with $f_c^q(z)$ close to $z$ and
$|(f_c^q)'(z)|$ close to one. Commutation fixes $f_c^q(z)$ under
$f_c^h$, so uniqueness gives $f_c^q(z)=z$. A fixed multiple
$Mq$ must be at least $h$, since otherwise the disk about $z$
would reach $c$ within $h$ steps. But the
[common-period identity](MandelbrotArea/CubicRepelIsolated.lean)
then gives $1+\varepsilon/2\le |(f_c^h)'(z)|\le |(f_c^q)'(z)|^M$.
The accuracy of the short return can be chosen after $M$.
This contradiction excludes weak visits.

This leaves the individual rates at nearly neutral returns open.

## The logarithmic derivatives at both visits

Let $c$ satisfy `InfiniteReturns`. Set $P_i=f_c^i(c)$,
$D_i=(f_c^i)'(c)$, $E_i=|D_{i+1}|$, $L_i=D'_{i+1}(c)/D_{i+1}(c)$
with the last prime denoting parameter differentiation. Write $d_j$
for the distance from $c$ to centers through period $j+1$.

Fix $B,T\ge1$. At a shielded time $k$ put $r=|P_k|$ and $x_i=P_i/P_k$.
Shielding means $r^2\le B|z-c|$ whenever $f_c^a(z)=0$ with $a\le k$.
Suppose coverage fails. For every $\varepsilon>0$, $R>0$ and
integer $N$, there is a $\delta>0$ such that
[Lean proves both estimates](MandelbrotArea/CubicShiftEndpoint.lean)
$$
 d_j |L_i|<\varepsilon,\qquad d_j |L_j|<\varepsilon
$$
whenever $r<\delta$, $i<j\le k$, $|x|\le T$, both $x_i,x_j$ are
within $\delta$ of $x$, and at most $N$ indices through $j$ visit
$\overline B(x,R)$. The distance $d_j$ can be larger than $d_k$.

There is [no count assumption](MandelbrotArea/CubicShiftInterior.lean)
when $x=x_l$ for some strong interior visit
$E_l\ge\eta>0$, $(m+1)(l+1)\le m(k+1)$, with fixed $\eta,m$.
The result also holds with a count bound only through $l$ in the
case $x=x_l$, $l\le k$. No hypothesis on return speed or global
weighted energy occurs. This controls the two colliding visits.
The [weighted result](#from-return-speed-to-inverse-disks)
also treats later visits at other positions.

### The common lag argument

1. An [isolated pair](MandelbrotArea/CubicShiftPair.lean) with either
rate bounded below in $d_k$ units would have slow relative velocity
compared with that rate, by uniform continuity of $d_kP_i'/P_i$ at
nearby visits. This is the [slow collision test](Surgery.md#coverage-from-slow-collisions-alone).
2. Consider $i<j<n$ in a small cluster. The bounded count gives a
positive phase derivative floor there. Shadowing puts $l=n-j+i$
in a slightly larger cluster. The lag $j-i=n-l$ occurs twice.
[Uniformly as the cluster shrinks](MandelbrotArea/CubicShiftUniform.lean),
$$
 d_k |(L_n-L_l)-(L_j-L_i)|\longrightarrow0.
$$
Indeed the orbit ratios tend to one in parameter disks and the lag
maps have uniform phase derivative estimates. Thus the
[limiting phase derivatives agree](MandelbrotArea/CubicShiftLimit.lean)
on the parameter disk. Taking complex logarithmic derivatives at the
origin gives the stated estimate, including for expanding lags.
3. [Remove the last visit](MandelbrotArea/CubicShiftTriple.lean).
The pairs $(i,j)$ and $(i,l)$ each have a smaller count. Combining
their three rate bounds with the lag estimate controls $L_n$.
[Induction](MandelbrotArea/CubicShiftCluster.lean) proves the claim
for every fixed count. [Rescaling](MandelbrotArea/CubicShiftUnits.lean)
to the second time gives $d_j$ in the conclusion.

This leaves collisions in neighborhoods with unbounded counts, and the
problem of forcing a collision with a sufficiently large rate.

## From return speed to inverse disks

Let $c$ satisfy `InfiniteReturns`, $E_i=|D_{i+1}|$ and $r=|P_k|$. Write
$d_n$ for the distance from $c$ to the nearest attracting center of
period at most $n+1$, and $L_n=D_{n+1}'(c)/D_{n+1}(c)$, where the
prime here is the parameter derivative. Say $k$ is shielded with
constant $B$ if $r^2\le B|z-c|$ whenever $f_c^i(z)=0$ for $i\le k$.

### A sequence with controlled inverse derivatives

Suppose there are a positive integer $q$ and constants $K,H$ such
that infinitely many $n$ satisfy
$$
 E_n\le K,\qquad (n+1)|P_n|^q\le H .
$$
There are **fixed** $B,A,L,\delta>0$ and arbitrarily late shielded
times $k$ with $r$ arbitrarily small and
$$
 \delta\le E_k\le L,\qquad
 E_j^{-1}\le A (|P_j|/r)^\omega \quad (j<k), \qquad
 \omega=(q+1)\log_2(27/4).
$$
[Lean also proves](MandelbrotArea/CubicGuardEnergy.lean) that along
the same times, for each integer $m>4+3\omega$,
$$
 W_m(k)=\sum_{j<k} (r/|P_j|)^m E_j^{-1}
$$
is uniformly bounded. Only the return speed and derivative at $n$
are hypotheses. Shielding, the lower derivative bound and the
power law are conclusions at the selected $k$.

* Increase $K$ past the absolute threshold in the
  [first return theorem](#the-first-return-with-bounded-exit-derivative).
  [Take records](MandelbrotArea/CubicGuardOften.lean) of
  $(n+1)|P_n|^{q+1}$ among indices with $E_n\le K$.
  These record values approach zero.
* For $i\le n$ with $E_i\le K$ take the first $j\le i$ with
  $|P_j|<16384|P_i|$ and $E_j\le K$. Then
  $((j+1)/(i+1))^\nu\le256 E_i$ with $\nu=\log_2(27/4)$.
  The [record inequality](MandelbrotArea/CubicGuardLocal.lean)
  gives $E_i^{-1}\le256(16384T)^\omega$ for $|P_i|\le T|P_n|$,
  $T\ge1$. This holds trivially for $E_i>K$.
* The [chart construction](MandelbrotArea/CubicGuardChart.lean) only
  compares $E_n$ with $E_j$ for $|P_j|\le|P_n|$. With target radius
  $R=2|P_n|$, a source chart $g$ with no mark at distance at least
  $\tau R^2$ from $c$ on the disk of radius $1/64$ would have
  [derivative at most](MandelbrotArea/CubicGuardWidth.lean)
  $128\tau R^2$ at zero. The [chain rule and distortion](MandelbrotArea/CubicGuardMark.lean)
  then contradict the comparison when $\tau$ is sufficiently small.
  This supplies the marks for the [inverse disk construction](Joint.md).
* Only a floor on $E_j$ for $|P_j|\le2048|P_n|$, $j\le n$, is
  needed to [obtain shielding](MandelbrotArea/CubicGuardRecord.lean)
  at a $k\le n$ with $r<2048|P_n|$ and $r$ comparable to $|P_n|$.
  Shielding gives $|P_j|\ge\alpha r$ for $j\le k$ with fixed
  $\alpha>0$, so [transferring the power law](MandelbrotArea/CubicGuardPower.lean)
  preserves its exponent. Terminal packing yields the moment bound.

### An obstruction from a single collision

Assume coverage fails. Fix $T,B,K\ge1$, a positive integer $m$ and
$\eta>0$. [There is an $\varepsilon>0$](MandelbrotArea/CubicGuardBand.lean)
such that at **any** shielded $k$ with $r<\varepsilon$ and $W_m(k)\le K$,
$$
 \boxed{\quad i<j\le n\le k,\quad |P_i|,|P_n|\le Tr,\quad
 |P_i-P_j|\le\varepsilon r
 \quad\Longrightarrow\quad d_n |L_n|<\eta .\quad}
$$
In particular, at any $n$ in this disk with $d_n|L_n|\ge\eta$,
**every** visit through $n$ in the disk admits [inverse branches](MandelbrotArea/CubicGuardInverses.lean)
of all preceding lengths on a disk of uniform radius in units of $r$.
There is no bound on the total parameter speed.

For $n=k$, the [cluster theorem](Surgery.md#coverage-from-slow-relative-motion-in-a-cluster)
would give a pair with velocity difference at least $\theta |L_k|$
in each fixed neighborhood of a sufficiently close pair. But
[uniform continuity in center distance units](Surgery.md#rigidity-for-all-close-visits)
precludes that in a sufficiently small subdisk. Thus a
[nonempty annulus](MandelbrotArea/CubicGuardClose.lean) separates
the two scales. Iteration would violate the
[uniform visit count](MandelbrotArea/CubicGuardSeparation.lean).
A [strict-prefix moment](MandelbrotArea/CubicGuardPrefix.lean) bounds
the terminal derivative away from zero by the weak return theorem.
It passes to every eligible $n$ with loss at most $T^m$, while the
shielding constant increases by at most $T^2$.

The [resulting alternative](MandelbrotArea/CubicGuardCoverage.lean)
leaves two issues if coverage fails. Bounded-derivative returns may
approach zero more slowly than every power of the inverse time.
Even when the controlled sequence exists, it may have no close pairs,
or every such pair may have the small subsequent derivatives above.
Neither possibility has been excluded in general.

## The first return with bounded exit derivative

Write $X_j=f_c^j(0)$ and $D_j=(f_c^j)'(c)$, where $f_c(z)=z^2+c$.
Put $\nu=\log_2(27/4)$. There is an absolute $B\ge1$ such that
if $f_c$ has no attracting cycles through period $p$, then for
$1\le m\le p$ we have
$$
 \boxed{\quad \Big(\forall\, 0<j<m,\quad |D_j|\le B
 \ \Longrightarrow\ |X_j|\ge16384|X_p|\Big)
 \quad\Longrightarrow\quad
 \left(\frac mp\right)^\nu\le256|D_p|.\quad}
$$
The [Lean proof](MandelbrotArea/CubicCarveReturn.lean) in
`Periods.Renorm.Visits.LocalCubic.Trimmed` allows the same multiplier
rate normalization as below, dividing the final derivative by
$\theta^p$ and leaving the earlier derivative test unchanged.
In particular $256 b^\nu |D_p|<1$ forces some $0<j<p/b$ with
$|X_j|<16384 |X_p|$ **and** $|D_j|\le B$ for any integer $b\ge1$.
This improves the earlier first return bound when the earliest
passes through the disk have large derivatives. The [original
radius factor](#a-first-return-as-the-unit-of-time) is smaller.

### Consequence for coverage

For every integer $b\ge1$ and every $K\ge1$ there are $U\ge K$
and $D>0$ with the following property at every $c$ outside the
attracting locus. If $p\le bt$ and $|D_p|\le K$ then
[at least one conclusion holds](MandelbrotArea/CubicCarveComponent.lean).

1. Some $0<j\le t$ has $|X_j|\le U|X_p|$ and $|D_j|\le U$.
2. There is an attracting component $H$ with
   $t<\operatorname{period}(H)\le p$ and $|c-a_H|^2J_H^2\le D$.

Indeed the [predecessor theorem](MandelbrotArea/SurgeryRootFloorLinkedVisit.lean)
gives a component at period $p$ or an earlier visit with controlled
radius and exit derivative. In the latter case, if the gap exceeds
$t$, reduce $b$ by one and continue. For a [short gap](MandelbrotArea/CubicCarvePair.lean)
take the last preceding visit in the enlarged disk. If its derivative
is small, apply the first return bound. Otherwise apply the excursion
estimate below.

The [coverage test](MandelbrotArea/CubicCarveCoverage.lean) now permits
arbitrarily many earlier visits with $|D_j|>U$. If coverage fails,
the first alternative must always hold for sufficiently large $p$.
The constants may grow with $b,K$. In particular $U$ can exceed $K$,
which matters for iterating this conclusion. Ruling out this alternative
at enough of the bounded returns supplied by [renormalization](Packing.md)
remains open.

### Excursions and the proof of the bound

Let $0\le k<p$, $r=|X_p|>0$, $T,A\ge1$ and suppose
$$
 |X_k|^2\le Tr^2,\qquad |X_l|^2\ge Tr^2\quad(k<l<p),\qquad
 |D_p|\le A|D_k|.
$$
For an absolute $L$ from the [cut budget](Packing.md), the
[excursion estimate](MandelbrotArea/CubicCarveSegment.lean) finds
$1\le j\le p-k$ with
$$
 |X_j|<2048ATr,\qquad r|D_{j-1}|\le2AL,\qquad |D_j|<8192 A^2 T L.
$$
The middle bound is independent of $T$.
[Follow](MandelbrotArea/CubicCarveWalk.lean) the single orbit
backwards $p-1-k$ steps with target radius $R=2ATr$ and
$\tau=1/(4A^2T)$. The intermediate points have distance at least
$\tau R^2$ from $c$. While $\tau R|D_i|\ge L$ at all encounters,
one can cut out $c$ before lifting and retain a target derivative
of at least $256R$. At the last chart write $x=c+X_k^2$,
$F=|(f_c^{p-1-k})'(x)|$. Then $F|x-c|\le R$ and $2rF\le A$.
Koebe's quarter theorem puts $c$ in the
[inner part of the source chart](MandelbrotArea/CubicCarveNear.lean),
where the derivative of the iterate is at most $512F$. Thus
[one of the encounters](MandelbrotArea/CubicCarveDetect.lean),
possibly this last one, satisfies the required estimate.

In the [induction](MandelbrotArea/OrbitPowerMiss.lean), at a hypothetical
first failure at time $n$, write $s=|D_n|/\theta^n<1/256$.
The nearest previous point to $c+X_n^2$ lies in the disk about $c$
of radius $(1+8s)|X_n|^2$. Take the **last** visit to this disk
before $n$. The induction gives $s<2|D_l|/\theta^l$ there. Apply
the excursion estimate with $T=1+8s$, $A=2$ to this last visit.
The [derivative threshold](MandelbrotArea/CubicCarveWindow.lean)
$B=65536L$ forces the gap to be at least $m$. The same length
bound now holds at the nearest point. The two complementary inverse
radii below finish the induction.

## Complementary inverse radii

The [stronger bound](MandelbrotArea/OrbitPowerLower.lean) has the same
hypothesis as the cubic bound. Set
$p=2+\log_2(27/16)=\log_2(27/4)<3$. Then
$$
 \boxed{1\le(n+1)^p |D_n|}.
$$
The namespace is `MandelbrotArea.Periods.Renorm.Visits.OrbitPower`.
Here is the step used in the induction. Choose $k<n$ with $r=|P_k-P_n|$
minimal, then $i<n-k$ with $R=|P_i-P_n|$ minimal in that prefix.
For any positive $A,B$,
$$
 1\le A^p|D_k|,\quad 1\le B^p|D_i|
 \quad\Longrightarrow\quad 1\le (A+B)^p|D_n|.
$$
Taking $A=k+1$, $B=n-k$ proves the claim. One can also
[restart at a cutoff](MandelbrotArea/OrbitPowerRestart.lean).
If $1\le A^p|D_j|$ for every $0\le j\le m$, then for all $h>0$
through the given horizon,
$$
 1\le(2A+h-1)^p|D_{m+h}|.
$$

### The inequality for the two branches

If $r=0$, the cycle through $P_k$ has multiplier of modulus at least
one, so $|D_k|\le|D_n|$. Otherwise $R\ge r>0$. Apply (1) below first
at $k$ with radius $R$, then at $i$ with radius $r$. Use fractions
$b=B/(A+B)$ and $1-b$, respectively. Failure of the conclusion gives
$$
 \begin{aligned}
 bR&<(1+b)^2(r+bR)(1-b)^p,\\
 (1-b)r&<(2-b)^2(R+(1-b)r)b^p .
 \end{aligned}
$$
Write $U(x)=(2-x)^2 x^p$ and $t=b(1-b)$. The
[inequality that rules this out](MandelbrotArea/OrbitPowerConflict.lean)
is
$$
 U(b)U(1-b)\le t(1-U(b))(1-U(1-b)).
$$
It is equivalent to the [symmetric bound](MandelbrotArea/OrbitPowerBalance.lean)
$$
 U(b)+U(1-b)+(1-t)(2+t)^2t^{p-1}\le1 .
$$
There is equality at $b=1/2$. At $r=R$ the single-branch estimate
with fraction $1/2$ gives $|D_k|\le(27/4)|D_n|$, explaining the choice
$2^p=27/4$.

For the verification take $b\le1/2$ by symmetry. Write $\alpha=p-2$.
Use [upper tangents](MandelbrotArea/OrbitPowerExponent.lean) for
$x^\alpha$ at $1/2$ for $x=b$ and at $1/4$ for $x=t$.
For $x=1-b$ use the tangent at $1$ when $b\le1/4$ and the
one at $1/2$ otherwise. The values at the three points are rational.
The [resulting bounds](MandelbrotArea/OrbitPowerBounds.lean) are
affine in $\alpha\in[3/4,7/9]$. At both endpoints Lean checks
nonnegative Bernstein coefficients for the differences from one
on [the first interval](MandelbrotArea/OrbitPowerOuter.lean) and
[the second interval](MandelbrotArea/OrbitPowerInner.lean).

### A first return as the unit of time

With $X_j=f_c^j(0)$ and no attracting cycle of period at most $n>0$,
let $m\ge1$ satisfy $|X_j|\ge16|X_n|$ for all $0<j<m$. Then
[the local estimate](MandelbrotArea/OrbitPowerReturn.lean) gives
$$
 \boxed{\displaystyle |D_n|\ge\frac1{256}\left(\frac mn\right)^p}.
$$
The proof uses the [corrected condition](MandelbrotArea/OrbitPowerMiss.lean)
$(1+17|D_n|)|P_n-c|\le(1+m/n)R_0$, where $R_0=|X_n|^2$ for the
application. For a hypothetical first failure, the gap $h=n-k$
to the [nearest earlier visit](MandelbrotArea/OrbitPowerNeighbor.lean)
satisfies $m\le h\le n/2$. Here $b=h/n$. The
[second estimate](MandelbrotArea/OrbitPowerSecond.lean) follows by
applying the induction hypothesis when $16R\le(m/h)^pR_0$.
In the other case the small distance $r\le16|D_n|R_0$ already
gives $r<Rb^p$. Thus both cases lead to the same symmetric
contradiction. The code also treats the derivative divided by a
fixed exponential rate under the corresponding multiplier bounds.

## Proof

Suppose $n$ is the first violation. For $i<n$ put $q=n-i$, $y=P_n$.
If $P_i=y$, the multiplier of $f_c^q$ at $y$ gives
$|D_i|\le |D_n|$, impossible. A disk $B(y,R)$ missing
$P_0,\ldots,P_{q-1}$ admits a univalent inverse branch of $f_c^q$
taking $y$ to $P_i$. For every $0<b\le1$,

$$
 b R |D_i|\le (1+b)^2 (|P_i-y|+bR)|D_n|. \tag{1}
$$

Indeed, the lower growth bound for a univalent map gives the disk
about $P_i$ of radius $bR|D_i|/((1+b)^2 |D_n|)$ inside the inverse
image of $B(y,bR)$ on this branch. If (1) fails, that disk contains
a disk about $y$ of radius strictly larger than $bR$. The forward
iterate maps this larger disk into $B(y,bR)$, forcing an attracting
fixed point by the strict disk contraction argument.
See [DiskAttraction](MandelbrotArea/DiskAttraction.lean) and
[DiskSegment](MandelbrotArea/DiskSegment.lean).

Choose $k<n$ minimizing $r=|P_k-y|$ and put $t=(n-k)/(n+1)$.
Taking $i=k$, $b=1$ and radius $r$ in (1) gives $|D_k|\le8|D_n|$,
so $1<8(1-t)^3$ and $0<t<1/2$.
Now choose $i<n-k$ minimizing $R=|P_i-y|$ on this shorter prefix.
Use (1) at $i$ with radius $r$ and $b=1$, then at $k$ with radius $R$
and $b=t$. The two strict inequalities from the first violation are

$$
 r<4(R+r)t^3,\qquad
 tR<(1+t)^2(r+tR)(1-t)^3 .
$$

Together they contradict the polynomial inequality

$$
 (1-t)^3(1+t)^2(1-4t^3+4t^2)\le 1-4t^3,\qquad 0\le t\le1/2.
$$

[CubicBalance](MandelbrotArea/CubicBalance.lean) checks the signs
by an exact polynomial identity. [CubicOrbit](MandelbrotArea/CubicOrbit.lean)
implements strong induction. This argument needs neither recurrence
nor local connectivity of the Julia set.

## A local cubic bound in units of the first return time

Let $X_j=f_c^j(0)$ and $p>0$. Suppose there are no attracting cycles
of period at most $p$. If $|X_j|\ge16|X_p|$ for $0<j<m$, then
[LocalCubic.returns](MandelbrotArea/LocalCubicReturn.lean) gives
$$
 \boxed{ \displaystyle |D_p|\ \ge\ \frac1{4096}\left(\frac{m}{p}\right)^3 .}
$$
One may take $m$ to be the least positive $j$ with $|X_j|<16|X_p|$.
For example, a derivative below $1/(4096q^3)$ forces a return at a time
strictly below $p/q$ within the **same** factor 16 for every integer $q>0$.
The radius factor and the denominator are absolute. The result applies
to complex parameters outside $M$ as well.

### How the induction stays local

Write $d_i=|P_i-c|=|X_i|^2$ and $a_i=|D_i|$. Fix $R>0$ and
$m\ge1$ with $d_i\ge256R$ for $0<i<m$. Put $x_i=m/i$ for $i>0$.
The [induction](MandelbrotArea/LocalCubicDescent.lean) proves
$$
 i\ge m,\qquad (1+32a_i)d_i\le (1+x_i)R
 \quad\Longrightarrow\quad x_i^3\le4096a_i.
$$
A failure with $d_p\le R$ would satisfy the premise because
$32a_p<x_p^3/128\le x_p$. Use $R=|X_p|^2$.

At the first [failure](MandelbrotArea/LocalCubicFailure.lean) $n$,
choose $k<n$ minimizing $r=|P_k-P_n|$.
[The segment estimate](MandelbrotArea/LocalCubicNeighbor.lean) at $k$
and at zero gives
$$
 a_k\le8a_n,\qquad d_k\le2d_n,\qquad r\le8a_n d_n .
$$
Hence $k>0$ and $k\ge m$. If $2a_k\le a_n$ then
$(1+32a_k)d_k\le(1+32a_n)d_n$, contradicting the earlier bound.
So $a_n<2a_k$. Write $h=n-k$. The derivative of $f^{h-1}$ at $P_k$
has modulus at most $1/|X_n|$, and the image is $X_n$.
A [pullback comparison](MandelbrotArea/RescaleRise.lean) with radius
$9|X_n|$ gives $0<j\le h$ with $d_j\le100d_n<256R$. Thus $h\ge m$.

Now $x_k-x_n\ge x_n^3$. This pays for the change in the left side
of the induction premise since
$$(1+32a_k)d_k\le d_n+1040a_nR\le(1+x_k)R.$$
With $b=h/n$ the [first comparison](MandelbrotArea/LocalCubicScale.lean)
gives $a_n<(1-b)^3a_k$ and $b\le1/2$.

Choose $i<h$ minimizing $s=|P_i-P_n|$ on the shorter prefix.
If $16s\le x_h^3 R$, the [second comparison](MandelbrotArea/LocalCubicSecond.lean)
gives $x_h^3\le4096a_i$. Indeed a smaller derivative would force
$i>0$, $d_i\le3R$, $i\ge m$, and the induction premise at $i$
because $x_n\le x_h/2$. Thus $a_n<b^3 a_i$ and (1) implies
$r<4(s+r)b^3$. When $16s>x_h^3 R$ this radius inequality follows
directly from $r\le16a_nR$ and $x_n=bx_h$. Applying (1) at $k$
with radius $s$ gives the other half of the original cubic contradiction.

### Consequences at both ends of the orbit

At a nonattracting parameter, [LocalCubic.retained](MandelbrotArea/LocalCubicWindow.lean)
gives an earlier or equal time $j+1$ with a fixed positive derivative
floor and $|P_j|\le C|P_n|$ for an absolute $C$, where $p=n+1$ and
$$
       ((j+1)/p)^3\le4096|D_p|.
$$
At a [shielded](RimReturn.md#a-fixed-gain-at-a-shielded-time-suffices)
return, a short initial visit forces many final visits. Fix an integer
$N>0$. If $4096N^3 |D_p|<1$, then
[LocalCubic.weak](MandelbrotArea/LocalCubicAbundance.lean) gives $N$
indices $i<n$ with $|P_i|\le T|P_n|$ and $n-i\le Nm$, where $m$
is the first time in the factor-16 disk. Here $T$ depends on $N$ and
the shielding constant. All successive gaps including the last one
are at most $m$. [LocalCubic.repeated](MandelbrotArea/LocalCubicTail.lean)
iterates the one-period estimate at successively earlier visits.
The theorem `gains` gives the analogous conclusion in any fixed final
fraction for the cumulative improvements discussed in [RimReturn](RimReturn.md#a-short-part-of-the-orbit-controls-all-fixed-multiples)
if coverage fails. These estimates allow the radius factor to increase
with the requested count.

## A single polynomial test for the attracting area

For each integer $k\ge3$ take the open lemniscates

$$
 V_{n,k}=\{c:(n+1)^k|D_n(c)|<1\},\qquad
 D_n(c)=2^n\prod_{i=0}^{n-1}P_i(c).
$$

Every $V_{n,k}$ lies in the union $H$ of the attracting components.
For every $c\in H$ a trapping disk gives
$(n+1)^k|D_n(c)|\to0$ by [CubicDecay](MandelbrotArea/CubicDecay.lean).
Thus $H=\bigcup_n V_{n,k}$, and every member belongs to all sufficiently
late sets. Although the sets need not be nested, the increasing sets
$\bigcap_{n\ge j} V_{n,k}$ exhaust $H$. Consequently
[DerivativeLemniscates](MandelbrotArea/DerivativeLemniscates.lean) gives

$$
 \boxed{\displaystyle \sum_{|w|=1}R(w)=-2\lim_{n\to\infty}|V_{n,k}|.}
$$

Here $R$ is the [scaled radial limit](Residues.md). This still requires
taking a limit. It does not require summing over periodic points,
constructing the individual components or assuming $|M\setminus H|=0$.

## Inside an attracting component

Let $g$ be the inverse multiplier map of a component $U$ of period $p$,
extended to the closed unit disk. [CubicFactor](MandelbrotArea/CubicFactor.lean)
and [CubicInside](MandelbrotArea/CubicInside.lean) prove

$$
 D_n(g(w))=w^{\lfloor n/p\rfloor}h_n(w),\qquad
 (n+1)^{-3}\le |h_n(w)|\le 4^n\qquad (|w|\le1).
$$

The order at zero follows by counting [complete circuits](MandelbrotArea/CircuitPole.lean).
There are no other zeros in the component by uniqueness of the center.
The rim has a neutral cycle and lies on $\partial M$, so the cubic
estimate applies there. Use the maximum principle for $h_n$ and $1/h_n$.

## Area of an individual component

Before the first attracting period, the parameter derivative satisfies

$$
 |P'_n(c)|=|D_n(c)|\left|\sum_{i=0}^n D_i(c)^{-1}\right|
 \le(n+1)^4|D_n(c)|.
$$

For $a=g(0)$ and $J=1/g'(0)$ this gives
$|J|=2|D_{p-1}(a)P'_{p-1}(a)|\le 2p^4|D_{p-1}(a)|^2$.
Using $\pi\le |J|^2|U|$ gives [`orbit_area`](MandelbrotArea/CubicCenter.lean),

$$
 \pi \le 4p^8 |D_{p-1}(a)|^4 |U|.
$$

This last bound alone does not control how close the centers come to a
given infinitely renormalizable parameter. The [coverage condition](Towers.md)
also needs distances and a count of distinct components.
The [comparison for groups of centers](Isolation.md) supplies both
under a bound on the relative multiplicity of nearby zeros.

## Close visits to the terminal point

Write $E_n=|D_{n+1}|=2|P_n||D_n|$ and $r=|P_n|$. Assume there
is no attracting cycle of period at most $n+1$. Choose any
$0<R\le r$. Let $m$ be the first $i+1$ with $|P_i-P_n|<R$.
This is a disk about the **complex point** $P_n$. Set
$$
 H=\#\{j\le n: |P_j-P_n|\le R,\quad 4096r^2|D_j|<R\}.
$$
[Target.localized](MandelbrotArea/LocalCubicTargetCounts.lean) proves
$$
 \boxed{\displaystyle
    \left(\frac{m}{n+1}\right)^3\frac Rr
       \ \le\ 2048 E_n (H+1)^2.}
$$
The namespace is `MandelbrotArea.Periods.Renorm.Visits.LocalCubic.Target`.
The estimate works at any radius, even if $R/r$ tends to zero.
For example, if the first approach stays past a fixed fraction of the
time and $R/r$ stays positive, $H+1$ is at least a fixed multiple of
$1/\sqrt{E_n}$.

### Why there is a square in the count

Use a fixed target $y$, $x_i=m/(i+1)$ and a decreasing weight $w_i$
equal to the reciprocal of one plus the count through time $i$.
Use $|y|$ in place of $r$ and $y$ in place of $P_n$ in the count.
[The induction](MandelbrotArea/LocalCubicTargetBound.lean) gives
$$
 4|P_i-y|\le(1+x_i+w_i)R,\quad i+1\ge m
 \quad\Longrightarrow\quad
 x_i^3 w_i^2 R\le4096|y|^2 |D_i|.
$$
Here $0<R\le |y|$ and $|P_j-y|\ge R$ for $j+1<m$. More generally
$0<w_i\le1$ may be any nonincreasing sequence satisfying
$w_k\ge w_i+w_i^2$ for $k<i$ whenever $i$ contributes to the count.
Apply the result with $i=n,y=P_n$.

Suppose $i$ were the first failure. The [nearest earlier point](MandelbrotArea/LocalCubicTargetDistance.lean)
$P_k$ has distance $d\le64|y|^2|D_i|<w_i^2R/64$ from $P_i$ by
pulling a disk back to the critical value and excluding attraction.
This shift fits the change in $w_i$, so the [earlier bound](MandelbrotArea/LocalCubicTargetNeighbor.lean)
applies at $k$. Put $h=i-k$.

* **Short gap.** If $h<m$, the first $h$ points are separated from
  $P_i$ by at least $R/4$. The earlier bound gives
  $|D_i|<(1-w_i/2)^2|D_k|$. Apply (1) with radius $R/4$ and
  $b=w_i/4$. The estimate $(1+w_i/4)^2(1-w_i/2)^2\le1-w_i/4$
  contradicts $64d<w_i^2 R$.
  See [Loss.long](MandelbrotArea/LocalCubicTargetShort.lean).
* **Long gap.** If $h\ge m$, use the time factor
  $b=h/(i+1)$. The bound at $k$ gives $|D_i|<(1-b)^3|D_k|$ and
  $b\le1/2$. Choose $j<h$ nearest to $P_i$ at distance $s$.
  If $16s\le(m/h)^3 R$, the [earlier estimate](MandelbrotArea/LocalCubicTargetLong.lean)
  gives $(m/h)^3 w_i^2 R\le4096|y|^2|D_j|$, because $x_i\le m/(2h)$.
  Otherwise the bound on $d$ suffices directly.
  [Loss.ratio](MandelbrotArea/LocalCubicTargetRadius.lean) gives
  $d<4(s+d)b^3$. Apply (1) with radius $s$ at $k$ to obtain the
  cubic contradiction from the first section.

### A short iterate with complex derivative close to one

Fix a positive integer $q$ and $B\ge1$. There is a $C=C(q,B)\ge1$
such that if $n+1\le qm$ and $C r E_n\le R$,
[Target.period](MandelbrotArea/LocalCubicTargetPeriod.lean) gives $k<j\le n$
with $h=j-k<m$ satisfying
$$
 \begin{gathered}
   |P_k-P_n|,\ |P_j-P_n|\le R/2,\qquad |D_k|\le C|D_n|,\\
   |P_k-P_j|\le Cr^2\min(|D_k|,|D_n|),\qquad
   \left|\frac{D_j}{D_k}-1\right|<1/B .
 \end{gathered}
$$
There is a univalent inverse of $f_c^h$ on $B(P_j,R/2)$ taking
$P_j$ to $P_k$. This is an orbit segment, with no periodicity assumed.

Here are details of the count. Take a positive integer
$L>128q^2(q(64B)^2+1)$ and $C=4L^4$. Starting at $n$, move
to any earlier index within $L^4r^2|D_i|$ of the current $P_i$
where the absolute derivative is less than half as large.
[Selection](MandelbrotArea/LocalCubicTargetSelect.lean) and the geometric
series leave an index $i$ and $a=L^4r^2|D_i|$ with
$2|P_i-P_n|+4a\le R$.
Apply the localized bound at $P_i$ with radius $a$.
The [count](MandelbrotArea/LocalCubicTargetArithmetic.lean)
is greater than $qL(64B)^2$. The counted derivatives all lie between
$|D_i|/2$ and $L^4 |D_i|/2$ in absolute value.

Divide time into $q$ intervals of length $m$ and the moduli into
$L$ intervals with endpoints proportional to fourth powers of integers.
The first interval starts at the lower bound.
Inside each [annulus](MandelbrotArea/LocalCubicTargetPacket.lean) the
ratio of outer to inner radius is at most 16. If every ordered pair
satisfied $B|D_j-D_k|\ge |D_k|$, area packing would allow at most
$(64B)^2$ points per cell. This proves the [pair assertion](MandelbrotArea/LocalCubicTargetMatch.lean).
The inverse exists since all orbit values of indices below $h$
are outside the open radius-$R$ target disk.

## Early matches or later repetitions at a gain

Use the distances $d_n$ to the nearest center through period $n+1$
and gains $g_n=d_{n-1}/d_n-1$ for $n>0$. Fix $A,\delta,\epsilon>0$
and positive integers $q,N$. Suppose $c\in M$ has no attracting cycle
and fails [coverage](Towers.md). Then at **every sufficiently late**
$n$ with $E_n\le A$ and $g_n\ge\delta$, at least one of these holds.

1. There is an early match $|P_i-P_n|<\epsilon r$ with $q(i+1)\le n$.
2. There is a positive integer $h$ with $qNh\le n$ such that
   for every $1\le l\le N$,
   $$
   |P_{n+lh}-P_n|<\epsilon r,\qquad
   |D_{n+lh}-D_n|<\epsilon |D_n|.
   $$

[Target.runs](MandelbrotArea/LocalCubicTargetRun.lean) proves the assertion
without a shielding hypothesis. Thus infinitely many such gains at
which **both** alternatives fail suffice for [coverage](MandelbrotArea/LocalCubicTargetCoverage.lean).

The [shortened obstruction](Surgery.md#a-visit-before-the-shortened-obstruction)
supplies an earlier arbitrarily weak visit as close to $P_n$ as requested
in units of $r$. If the first alternative fails, use the preceding pair
argument near this earlier visit. A disk near $P_n$ is free of early
critical values, so the inverse in that argument can be taken on a
larger disk. [Taylor control](MandelbrotArea/LocalCubicTargetTaylor.lean)
and the derivative estimate for the displacement give
[Target.gain_disk](MandelbrotArea/LocalCubicTargetGain.lean).
For fixed $B\ge1$ and $0<\alpha\le1/2$ with $16384 B\alpha\le\epsilon$,
some positive $h$ with $qh\le n$ satisfies
$$
 2B|f_c^h(z)-z|\le\alpha r,\qquad
 B|(f_c^h)'(z)-1|\le1\qquad (|z-P_n|\le\alpha r).
$$
Use $qN$ for $q$ and take $B$ large compared with $N$ and
$N/\epsilon$. [Iteration](MandelbrotArea/LocalCubicTargetProgression.lean)
gives the progression. The existence of sufficiently many gains and
the exclusion of the two alternatives remain open.

## Early returns near a parameter with weak derivative

Put $X_j(x)=f_x^j(0)$ and $D_j(x)=(f_x^j)'(x)$. The following
estimates apply **inside attracting components** as well. They concern
the initial fraction of the orbit where the first comparable return
can occur. All constants are explicit in the derivative bounds.

### Periodic multipliers and the first visit

Assume $0<\theta\le1$ and for every $j\le p$ and every point fixed
by $f_x^j$ the multiplier of that iterate has modulus at least
$\theta^j$. If $p,m>0$ and $|X_j(x)|\ge16|X_p(x)|$ for $0<j<m$,
[Rate.returns](MandelbrotArea/LocalCubicReturn.lean) gives
$$
 |D_p(x)|\ge \frac{\theta^p}{4096}\left(\frac{m}{p}\right)^3.
$$

Use $a_j=|D_j(x)|/\theta^j$ in the local induction above. By
[Schwarz-Pick](MandelbrotArea/LocalCubicRatePick.lean), an iterate of
length $j$ mapping $B(z,R)$ into $\overline B(z,r)$ satisfies
$\theta^j R\le r$. Indeed if $r<R$ the map has a fixed point with
derivative of modulus at most $r/R$. This gives the same
[segment estimate](MandelbrotArea/LocalCubicRateSegment.lean)
for the normalized derivatives. In the argument with $h=n-k$,
$a_n\le 2a_k$ implies $|D_n|\le2|D_k|$ since $\theta\le1$.
The same induction therefore proves both bounds.

Suppose $c$ has no attracting cycle and $B(c,d)$ omits centers through
period $N\ge p$. The [log multiplier estimate](Surgery.md#a-sharp-interior-barrier-from-an-arbitrary-marked-parameter)
gives [Rate.parameter](MandelbrotArea/LocalCubicRateParameter.lean).
Thus [Rate.floor](MandelbrotArea/LocalCubicRateFloor.lean) allows
$$
 \theta^p=\exp\!\left(-10^{24}\frac p N\frac d{d-|x-c|}\right)
 \qquad (|x-c|<d).
$$

### A disk centered at a different parameter

Fix an integer $q\ge1$. Say a parameter $x$ has a delayed return at
$p=n+1$ if $|X_i(x)|\ge16|X_p(x)|$ for every positive $i$ with
$qi<p$. Suppose $c$ has no attracting cycle, $|x-c|\le Ld$, $L\ge1$
and **the disk centered at $x$** of radius $d>0$ omits centers through
period $p$. Then [Rate.delayed](MandelbrotArea/LocalCubicRateDelayed.lean)
proves the period-independent estimate
$$
 \boxed{1\le4096 q^3 [512(L+1)]^{16q}|D_p(x)|.}
$$
The point $c$ can be outside this disk. The power of $q$ in the
exponent accounts for repeated laps of a short attracting orbit.

* For an attracting component of period $h\le p$ containing $x$,
  write $\lambda$ for the modulus of its multiplier. The [center
  clearance](MandelbrotArea/LocalCubicRateClearance.lean) and Koebe
  growth give $1\le B\lambda$ with $B=512(L+1)$.
* In the dynamical plane take the [basin chart](MandelbrotArea/SurgeryCaptureRadius.lean)
  at the attracting point in the critical phase. On the coordinate
  disk $|z|<\lambda/16$, the normalized return derivative differs from
  its central value by at most $\lambda/2$. Thus [every prefix](MandelbrotArea/LocalCubicRateInner.lean)
  through length $h-1$ is univalent there and omits zero. If
  $512\lambda^k<\lambda$, the critical orbit after $kh$ steps is in
  the chart at a coordinate of modulus at most $2\lambda^k$.
  The quarter theorem and distortion give
  [Rate.repeat_phase](MandelbrotArea/LocalCubicRatePhase.lean),
  $$
   |X_{kh+i}(x)|\le3|X_{mh+i}(x)|\qquad(0\le i<h,\ m\ge k).
  $$
* If $8qh\le p$, take $m=\lfloor p/h\rfloor$, $i=p\bmod h$ and
  $k=1+\lfloor p/(2qh)\rfloor$. Then $q(kh+i)<p$.
  [Rate.revisit](MandelbrotArea/LocalCubicRateLaps.lean) rules out
  $512^{8q}\lambda^m<1$. If $8qh>p$, the bound $1\le B\lambda$
  already suffices. In both cases [Rate.contraction](MandelbrotArea/LocalCubicRateContraction.lean)
  shows $\theta^h\le\lambda$ for $\theta^p=B^{-16q}$. The common
  multiplier identity handles all multiples of $h$. Apply the
  first-visit bound with $m=\lfloor (p-1)/q\rfloor+1$.

### A surrounding set with delayed returns

[Rate.coverage](MandelbrotArea/LocalCubicRateCoverage.lean) gives a
sufficient condition for $c$ without an attracting cycle to satisfy
[coverage](Towers.md). Fix $q\ge1$ integral and $L,A\ge1$.
Require arbitrarily small $D>0$, with a period cutoff $p$ and a compact
connected set $S$ for each such $D$, satisfying all the following.

1. $c\in S\subseteq\overline B(c,LD)$ and $|D_p(c)|\le A$.
2. The distance from $S$ to every center through period $p$ is at
   least $3D$, and the entire-function hull of $S$ contains such a center.
3. Every parameter at distance less than $2D$ from $S$ has a delayed
   return at $p$ for the same $q$.

There is no assumption on the distances to preimages of zero in the
dynamical plane. First use the lower bound above on the $2D$ neighborhood,
with $L+2$ in place of $L$. [Harnack along the connected set](MandelbrotArea/LocalCubicRateWalk.lean)
then bounds $|D_p|$ from above on its hull. Take a center $a$ of
minimum period $h$ in that hull. If $r=p\bmod h$ is positive then
$X_r(a)=X_p(a)$. For $qi<r$, the quotient $X_p/X_i$ has no poles
in the hull, so the maximum principle gives $16|X_r(a)|\le|X_i(a)|$.
The [remainder estimate](MandelbrotArea/LocalCubicRateRemainder.lean)
is therefore $1\le4096q^3|D_r(a)|$, also true for $r=0$.
The [center estimate](MandelbrotArea/LocalCubicRateEnclosure.lean)
bounds $|a-c|J(a)$ uniformly. Existence of the required surrounding
sets with delayed returns is open for general infinitely renormalizable
parameters.

## One disk for all iterates in an attracting component

Use $f(z)=z^2+x$, $X_j=f^j(0)$ and $D_i=(f^i)'(x)$. Suppose $x$
has an attracting cycle of exact period $h$. Choose the point $p$
on it approached by $X_{kh}$, and write $\lambda=|(f^h)'(p)|$.
For any $i,k\ge0$, [Laps.distortion](MandelbrotArea/LocalCubicLapDistortion.lean)
gives
$$
  \left(\frac{1-\lambda}{1+\lambda}\right)^2
       \lambda^k |D_i|
  \le |D_{i+kh}|
  \le \left(\frac{1+\lambda}{1-\lambda}\right)^2
       \lambda^k |D_i|.
$$
The error factor is independent of both indices. The analogous
[orbit estimate](MandelbrotArea/LocalCubicLapOrbit.lean) for $i>0$
is
$$
  (1-\lambda)^2 |X_{i+kh}|\le (1+\lambda)^2 |X_{i+\ell h}|
       \qquad(k,\ell\ge 0).
$$
Also [Laps.separation](MandelbrotArea/LocalCubicLapShield.lean) gives
$$
  (1-\lambda)^2 |X_{kh}|^2 \le 144\lambda |x-y|
    \quad\text{if } f^j(y)=0 \text{ for any }j\ge0 .
$$
In particular $\rho_n(x)$ may be taken at arbitrarily large depths
on the right, independently of $k$.

### Why the error does not accumulate

Use the [basin charts](MandelbrotArea/BasinLimit.lean) with source
coordinate $w$ for $p$. For each $s$ slightly larger than $\lambda$
we can arrange $2|w|\le s(1+|w|^2)$. The critical value chart $T$
satisfies $T(0)=x$ and $T(w^2)=f(p)$. The first return in this
coordinate takes the form $F(z)=g(z)^2$, where $g$ is an injective
self-map of the unit disk with $g(w^2)=w$. For nonzero multiplier use
$$
    W=\left\{z\in\mathbb D:
       \left|\frac{w^2-z}{1-\overline{w^2}z}\right|<|w|\right\}.
$$
Schwarz-Pick sends $W$ under $g$ into the pseudohyperbolic disk
centered at $w$ of radius $|w|$. The latter contains
[no pair of opposite points](MandelbrotArea/LocalCubicLapDisk.lean).
Thus $F$ is injective on $W$ and carries $W$ into itself. Each
$f^i\circ T$ is injective on $W$ by [induction](MandelbrotArea/LocalCubicLapWindow.lean)
through full laps, using the existing orbit charts for the last
partial lap.

Parametrize $W$ by $z\mapsto (w^2-wz)/(1-\overline{w^2}wz)$ and
compose with $T$ to obtain [a chart](MandelbrotArea/LocalCubicLapChart.lean)
$G$ with $G(0)=f(p)$ and $G(w)=x$. At zero the derivatives of
$f^{i+kh}\circ G$ and $f^i\circ G$ differ by the exact multiplier
power. Compare both derivatives [at $w$](MandelbrotArea/LocalCubicLapTransport.lean)
by Koebe distortion. The total factor is
$((1+|w|)/(1-|w|))^4\le((1+s)/(1-s))^2$. Let $s$ decrease to
$\lambda$. For the orbit estimate use the same chart and the
omitted value zero. At zero multiplier the critical point is periodic
and the formulas follow directly.

Finally $B(0,|w|/3)\subset W$, so the quarter theorem gives a
[precritical-free disk](MandelbrotArea/LocalCubicLapRound.lean) of
radius $|w||T'(0)|/12$ at $x$. Use
$|F^k(0)|\le3|w|^2$, $1-|F^k(0)|^2\ge1-s$ and the growth bound for
$|T(F^k(0))-T(0)|=|X_{kh}|^2$. This gives the separation estimate.

### The center detected by a small derivative

Suppose $p=n+1$, $q$ is a positive integer, $c$ has no attracting
cycle and $x$ satisfies
$$
\begin{aligned}
16|X_p|&\le |X_i| &&(0<i,\ qi<p),\\
4096q^3 512^{16q}|D_p(x)|&<1.
\end{aligned}
$$
For the distance $d_n(x)$ to the nearest center through period $p$,
[Laps.distance](MandelbrotArea/LocalCubicLapDetect.lean) proves
$$
 d_n(x)^q\le4096 q^3 (32|x-c|)^q |D_p(x)|.
$$
When $X_p\ne 0$ we can say more. The parameter $x$ belongs to a
component with center $a$, period $h\le p$ and multiplier modulus
$\lambda<1/512$. Let $r=1+((p-1)\bmod h)$, the least positive
representative of $p$ modulo $h$. Then
$$
 p\le qr,\qquad
 \lambda^q \le 4096 q^3 |D_p(x)|,\qquad |x-a|\le32\lambda|x-c|.
$$
Indeed the earlier derivative floor [off deep cores](MandelbrotArea/LocalCubicRateDelayed.lean)
forces such a small multiplier. The [first lap comparison](MandelbrotArea/LocalCubicLapReturn.lean)
gives $|X_r|\le2|X_p|$, hence [the residue constraint](MandelbrotArea/LocalCubicLapPeriod.lean).
The [normalized bound](MandelbrotArea/LocalCubicLapPower.lean) applies
with $\theta=\lambda^{1/h}$ when $\lambda>0$, since any other
attracting marking lies on the same cycle. Finally, apply growth to
the inverse multiplier chart.

For $q=2$, [Laps.twice](MandelbrotArea/LocalCubicLapTwice.lean)
gives $p=kh$ with $k\in\{1,2\}$, and
$$
 \tfrac14\lambda^k\le |D_p(x)|\le4\lambda^k,\qquad
 |x-a|^k\le4|D_p(x)|(32|x-c|)^k .
$$
An odd $p$ therefore forces the full period. The description of
small derivatives concerns parameters in the attracting locus.
Coverage still needs control as those components approach the
infinitely renormalizable parameter.
