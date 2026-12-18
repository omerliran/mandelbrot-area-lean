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

## What still has to be proved

The [return estimates](Packing.md) supply small critical values and bounded dynamical derivatives at the prescribed parameter. The tests above use **nearby centers** and either root counts or circle bounds. Continuity at each fixed time gives no uniform comparison between its available radius and the distance to the required center. A useful next step would be to control the growth of $D_{p+m}$ relative to $D_m(a)$ and the preimage count on disks reaching a fixed fraction of that distance. The [surgery approach](Surgery.md) explores this issue through derivative tails on analytic parameter disks.
