# Moving targets and the number of nearby centers

Let $f_a(z)=z^2+a$, $P_n(a)=f_a^n(a)$ and $D_n(a)=(f_a^n)'(a)$, with the derivative in the dynamical variable. At an exact period $p=n+1$ center $a$, write
$$J=2|D_n(a)P_n'(a)|.$$
This is the absolute derivative of the multiplier in the **parameter** variable. Use the Lean namespace `MandelbrotArea.Periods.Distortion`. The results through the finite tests below are unconditional implications. Applying them at infinitely many scales of an arbitrary infinitely renormalizable parameter remains open.

## A derivative estimate with one allowed hit

Let $F,G$ be holomorphic on $B(a,R)$ with $F(a)=0$ and $G$ everywhere nonzero there. Suppose the graphs $F=G$ and $F=-G$ together have at most **one distinct point of contact**. Then [two_graphs](MandelbrotArea/DistortionShift.lean) gives
$$R|F'(a)|\le 101376\pi |G(a)|.$$

One sign must be omitted, since the two graphs are disjoint. Changing sign if necessary, $q=F/G$ omits $1$. Suppose $q=-1$ occurs at most $N$ times. The single-valued logarithm
$$W=\log(1-q)-\log 2,\qquad W(a)=-\log 2$$
takes values $2\pi i k$, $k\in\mathbb Z$, only at such points. Among $k=1,\ldots,N+1$ one whole pair $\pm 2\pi i k$ is omitted, by counting distinct absolute values. Put $z=2\pi i k$. Apply the Schottky estimate to $(W-z)/(W+z)$, whose modulus is one at $a$. This gives $R|q'(a)|\le50688\pi(N+1)$. The case $N=1$ suffices.

For a single omitted graph, [moving](MandelbrotArea/DistortionOmission.lean) instead counts the distinct zeros of $F$. With $N$ such zeros one obtains $R|F'(a)|\le12672\pi N|G(a)|$. This also gives a [disk in the image](MandelbrotArea/DistortionOmission.lean) without requiring a univalent inverse. [DistortionTargets](MandelbrotArea/DistortionTargets.lean) allows an analytic parameter map.

## Moving preimages and exact return periods

Suppose $B(a,R)$ contains no centers of period at most $m$. For each $i\in\{1,\ldots,m\}$ and $z$ with $f_a^i(z)=0$, take the holomorphic continuation $G$ of $z$ on the disk by [precritical motion](MandelbrotArea/PrecriticalMotion.lean). Neither $G$ nor $-G$ vanishes. A contact $P_n(x)=\pm G(x)$ implies $P_{n+i}(x)=0$.

If
$$202752\pi|D_n(a)|\,|z| < RJ,$$
there must be at least two distinct contacts by [sign_bound](MandelbrotArea/DistortionSigns.lean). The number of roots of $P_n$ is unrestricted. At a common depth, each such parameter can belong to at most two marked preimages. Indeed, agreement up to sign of two lifts anywhere in the disk implies agreement up to sign at $a$.

Choose any finite set $T_i$ of preimages satisfying the strict inequality at each depth. [sign_count and delayed_count](MandelbrotArea/DistortionCount.lean) give at least
$$N=\sum_{i=1}^m \#T_i$$
distinct new parameters in the disk, each a center of period dividing $p+i$ at its depth. Repetition at two depths would give a positive return to zero in at most $m$ iterates. If the disk excludes **all** periods below $p$, all the indicated periods $p+i$ are exact, since $p+i<2p$. See [window_count](MandelbrotArea/DistortionRange.lean). The [one-sign version](MandelbrotArea/DistortionTransfer.lean) can have a better constant when the original period has few roots nearby.

## Using all the additional zeros

Assume $0\le m<p$. For a finite set $E$ of centers other than $a$, each of period at most $p+m$, the [Blaschke estimate](MandelbrotArea/DistortionZeros.lean) implies
$$
 RJ |D_m(a)| \le \max_{|x-a|=R}|D_{p+m}(x)| \prod_{y\in E}\frac{|a-y|}{R}.
$$
The quotient $D_{p+m}(x)/(x-a)$ is entire with modulus $J|D_m(a)|$ at $a$. Each other center in $E$ is still a zero. Removing these zeros one at a time with factors preserving the boundary modulus gives the product. The Lean statement `orbit_product` allows an arbitrary number of complete circuits and a final incomplete one.

[The combined test](MandelbrotArea/DistortionGain.lean) takes a proposed $B>0$. Exclude centers of period at most $m$ from $B(a,R/2)$. Use any collection of distinct preimages at each depth $1\le i\le m$ satisfying
$$405504\pi |D_{p-1}(a)|\,|z|\le B.$$
If
$$\max_{|x-a|=R}|D_{p+m}(x)|\le B|D_m(a)|\,2^N,$$
then $RJ\le B$. Indeed, $RJ>B$ forces $N$ distinct extra centers inside the half disk. The factor $2^{-N}$ from their product cancels the allowed growth on the boundary. The nonzero factor $|D_m(a)|$ cancels as well.

Given $K>0$, [gain_coverage](MandelbrotArea/DistortionGain.lean) proves `Ample c` if these tests succeed at infinitely many distinct components with $|c-a|\le KR$ and fixed $K,B$. Another [sufficient test](MandelbrotArea/DistortionSigns.lean) uses just one small preimage and a count of at most one root at its postponed return. This also permits a bound growing as $\sqrt{j+1}$ along an injective sequence indexed by $j$.

## A comparison of geometric means with no exclusion of shorter periods

Use $M=|D_{p-1}(a)|$ and $C=202752\pi$. Write $G_k(a,R)$ for the geometric mean of $|D_k|$ on the parameter circle of center $a$ and radius $R$. Set
$$
 S_m(a,r)=2^m\prod_{i=1}^m\prod_{f_a^i(z)=0}\max(r,|z|).
$$
[spatial_mean](MandelbrotArea/DistortionCompare.lean) identifies $S_m$ with the geometric mean of $|(f_a^m)'(a+r^2e^{2i\theta})|$. For $R>0$, $m<p$, $m(2^{m+1}-2)\le p$, [unrestricted](MandelbrotArea/DistortionRecover.lean) proves
$$
 \boxed{\displaystyle RJ\,S_m\left(a,\frac{RJ}{CM}\right)\ \le\ G_{p+m}(a,R).}
$$

* First suppose the disk misses centers of periods through $m$. [Finite matching](MandelbrotArea/DistortionMatch.lean) assigns every marked preimage $z$ of depth $i$ with $CM|z|<RJ$ to a distinct root $y$ of $P_{p+i-1}$ satisfying $J|y-a|\le CM|z|$. Apply the counting argument at each marked distance and use Hall's marriage theorem.
* [Jensen's formula](MandelbrotArea/DistortionMean.lean) permits the same zero removal as the earlier supremum bound, with the geometric mean on the right. The [preimage product](MandelbrotArea/DistortionFiber.lean) is $2^m\prod|z|=|D_m(a)|$. Substitution gives the [two-circle inequality](MandelbrotArea/DistortionCompare.lean) with no restriction on $m$ beyond $m<p$ in this case.
* Otherwise shrink to the distance $r$ of a nearest shorter center of period $q\le m$. It is on the smaller circle and contributes at least $\lfloor(p+m)/q\rfloor$ repeated factors to $G_{p+m}$. Each factor grows by $R/r$, by [cap_circuits](MandelbrotArea/DistortionGrowth.lean). There are $2^{m+1}-2$ dynamical factors on the left and one extra radius. The numerical condition ensures the right side grows by at least the required power.

[mean_coverage](MandelbrotArea/DistortionMeanCoverage.lean) therefore needs only
$$
 G_{p+m}(a,R)\le B\, S_m\left(a,\frac{B}{CM}\right),\qquad
 |c-a|\le K R
$$
for fixed positive $B,K$ at infinitely many distinct centers, with $m,R$ allowed to vary. Monotonicity forces $RJ\le B$. [mean_sequence](MandelbrotArea/DistortionMeanCoverage.lean) permits $K$ to grow as $\sqrt{j+1}$ along an injective sequence.

## Accounting exactly for all competing centers at a return

Write $a=a_H$ and let $c$ have no attracting cycle. For any $N\ge p$, put $k=\lfloor N/p\rfloor$, $r=N\bmod p$, and $e_G=\lfloor N/p_G\rfloor-\lfloor r/p_G\rfloor$. [whole_identity](MandelbrotArea/DistortionWhole.lean) gives
$$
 (|c-a|J)^k |D_r(c)| =
 |D_N(c)| \prod_{\substack{G\ne H\\p_G\le N}}
 \left(\frac{|a-a_G|}{|c-a_G|}\right)^{e_G}.
$$
Factor each $P_j$ by the centers of period dividing $j+1$ and multiply through time $N$. Remove the factor of order $k$ at $a$. Its leading coefficient contains $D_r(a)$, which cancels by the same factorization through time $r$. This version uses every center through the cutoff and any $H$, with no estimate for distant centers. At a [derivative record](Isolation.md), $|D_N(c)|/|D_r(c)|$ is already bounded by a universal constant. The remaining product can have factors on both sides of one.

## What still has to be proved

The [return estimates](Packing.md) supply small critical values and bounded dynamical derivatives at the prescribed parameter. The upper comparison uses centers nearby. Continuity at a fixed time gives no uniform comparison between the available radius and the distance to a center. It remains to prove the upper comparison, bound the signed sum of logarithms in the last product, or establish coverage by another argument.
