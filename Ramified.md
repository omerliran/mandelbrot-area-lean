# The first obstruction to continuation of a preimage

Write $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$ and
$\Lambda_i(c,z)=(f_c^i)'(z)$. For an attracting component $H$,
let $a_H$ be its center, $p_H$ its period, $J_H$ the modulus of its
multiplier derivative at $a_H$, and $s(c,H)=(|c-a_H|J_H)^2$.
The Lean namespace is `MandelbrotArea.Periods.Ramified`.

## What would suffice for coverage?

Take an [infinitely renormalizable](HighPeriods.md) parameter $c$.
For $n>0$ and $f_c^n(z)=0$, let $\rho$ be the supremum of radii
on which this root varies holomorphically. More precisely, a disk
$B(c,R)$ works if it admits a holomorphic $g$ with $g(c)=z$ and
$f_t^n(g(t))=0$ throughout. There is always a
[first obstruction](MandelbrotArea/RamifiedExact.lean) at a center
$a=a_H$ with $|c-a|=\rho$ and $p=p_H\le n$.
The predicate `Stops c z n H` also records how the root meets this center.
For $q=p-1$, $b=n-p$, a holomorphic $F$ on **a larger disk** satisfies
$$
 f_t^q(F(t))=0,\qquad F(c)=f_c^{b+1}(z),\qquad F(a)=a.
$$

Fix $A,\epsilon>0$, $B\ge1$ and a nonnegative integer $N$.
The following two conditions on the backward orbit define `Slow`.
$$
 |\Lambda_n(c,z)|\le A,\qquad |z|\le B|f_c^j(z)|\quad(0\le j<n).
$$
[`offset_bound`](MandelbrotArea/RamifiedOffset.lean) gives a uniform
upper bound for $s(c,H)$ for all sufficiently small $|z|$ satisfying
these conditions, provided
$$
 n\le 2p+N,\qquad
 B(a,\epsilon|c-a|)\text{ has no center of period strictly less than }p-N.
$$
Other centers of period $p$ and higher periods are allowed.
When $N=0$, [`short_bound`](MandelbrotArea/RamifiedThick.lean) needs
no smallness of $z$ and the bound is independent of $c$.
For general $N$ the constants can depend on $c$.

[`sufficient`](MandelbrotArea/RamifiedDichotomy.lean) proves the
[coverage inequality](Towers.md) if there are such preimages with
$|z|$ arbitrarily small. **Their existence for every infinitely
renormalizable parameter remains unproved.**

## Unconditional alternatives

[`uniform_reach` and `limit`](MandelbrotArea/RamifiedLimit.lean)
hold over the entire exceptional locus $E$, including possible interior
points. Uniformly over $c\in E$ and all positive depths,
$$
 |z|\to0,\quad f_c^n(z)=0
 \quad\Longrightarrow\quad
 \rho-\operatorname{dist}(c,M^c)\to0 .
$$
Indeed the disk up to the exterior distance contains no centers.
Any fixed center is strictly farther away by
[the exterior comparison](MandelbrotArea/RamifiedExact.lean#L87).
Conversely, an extension by a fixed positive amount reaches an exterior
parameter with room to spare. All nontrivial
[preimages there](MandelbrotArea/RamifiedExterior.lean) stay a positive
distance from zero by escape. The moving preimage is zero-free and
bounded by four. A [Harnack estimate](MandelbrotArea/RamifiedHarmonic.lean)
on $\log(5/|g|)$ transfers a lower bound to $|z|$.
[Compactness](MandelbrotArea/RamifiedUniform.lean) gives uniformity.
Thus for fixed $c$ every finite set of centers is eventually excluded
as $|z|\to0$.

Suppose coverage fails at an infinitely renormalizable parameter.
[`late`](MandelbrotArea/RamifiedDichotomy.lean) gives the following
conclusion for every fixed $A,B,\epsilon,N$ as above and all sufficiently
small preimages satisfying `Slow`. A first obstruction $H$ has a rival
$G$ with
$$
 |a_G-a_H|<\epsilon|c-a_H|,
 \qquad \min(p_H,p_G,s(c,H),s(c,G))>N,
$$
$$
 p_G+N<p_H\quad\text{or}\quad
 (p_G=2p_H\ \text{and}\ 2p_H+N<n).
$$
When $n\le2p_H+N$ the shorter-period conclusion applies to every
obstruction by [`much_shorter`](MandelbrotArea/RamifiedOffset.lean).
For the longer case use [single-branch doubling](MandelbrotArea/RamifiedOneDouble.lean).
The finite exclusions also apply to the second center by
[`avoid`](MandelbrotArea/RamifiedRival.lean).

There are [arbitrarily small preimages](MandelbrotArea/RamifiedSmall.lean)
of minimal depth among those below a given radius. They satisfy the
second part of `Slow` with $B=1$. For these, `record` gives the rival
or $|\Lambda_n(c,z)|>A$. A different unconditional conclusion, `alternative`,
uses the [guarded returns](Guarded.md). For each $m\ge0$, $0<r\le1$,
$\epsilon>0$, $N\ge0$, and $\delta>0$, there are arbitrarily late
guarded returns $i$ with $|P_i|<\delta$ and a [paired inverse](Joint.md)
$\varphi$ for which one of the following holds if coverage fails.

* At least $m$ distinct $j<i$ satisfy
  $|D_{j+1}|\le r$ and $|P_j-P_i|\le r|P_i|$, with $D_j=\Lambda_j(c,c)$.
* $z=\varphi(0)$ satisfies $|z|<\delta$ and the two-center conclusion
  with $n=i+1$.

The first case follows by [iterating the jump](MandelbrotArea/RamifiedEarly.lean)
when $64^m|D_{i+1}|\le r$. Otherwise the paired estimate and the
guarded disk give [uniform parameters for `Slow`](MandelbrotArea/RamifiedSamples.lean).

## Proof under full shorter-period exclusion

First assume there are no centers with period less than $p$ in the indicated disk.

1. **Opening a branch at the obstruction.** The ramification in the
   parameter is quadratic. Write $t(u)=a+d u^2$ with $d\ne0$. In the
   simplest case the branch $F$ is defined on $B(a,64|d|)$ and
   $F(t)=P_j(t)$ for $0\le j\le b$ only when $j=0,t=a$.
   [`Single.construct`](MandelbrotArea/RamifiedSingle.lean) constructs a
   lift $g(u)$ to depth $n$ on $|u|<8$. The first square root comes
   from a simple zero of $F(t)-t$, and the next $b$ square roots are
   unbranched. The lifted derivative $V(u)=\Lambda_n(t(u),g(u))$ is
   nonzero away from zero. The [factor identity](MandelbrotArea/RamifiedFactor.lean)
   gives
   $$
     |V'(0)|^2=2|d|J_H|\Lambda_b(a,g(0))|^2 .
   $$
   Comparing orbit ratios on the [punctured disk](MandelbrotArea/RamifiedBand.lean)
   transfers the second part of `Slow` to the ring $1\le|u|\le4$.
   For $b<p$, the [backward derivative bound](Backward.md) at the
   center supplies a positive lower bound for the last factor.
   The [edge estimate](MandelbrotArea/RamifiedEdge.lean) bounds $|V|$
   from below on $|u|=3$ by treating small multiplier disks separately.
   The minimum principle and [Harnack's inequality](MandelbrotArea/RamifiedAnalytic.lean)
   applied after dividing by $u$ bound $|V'(0)|$ in terms of $|V(1)|$.

2. **A shorter disk suffices.** Put $r=|c-a|/L$ for a large fixed $L$
   and take $x$ on the segment to $c$ with $|x-a|=r$.
   [`observations`](MandelbrotArea/RamifiedView.lean) transports the
   orbit bounds to $B(x,r/8)$ on the regular part of the continuation.
   In the disk about $a$ omitting shorter centers, $F$ extends from
   $a$ by moving the depth-$q$ root. The two definitions agree on
   their overlap. At a parameter $y$ of the smaller disk write $v$
   for the transported starting point and $w=f_y^b(v)$. Then
   $f_y(w)=F(y)$ and $f_y^p(w)=0$.

3. **What a large score would force.** For any fixed $K\ge1$, choose
   $L$ and then the score threshold sufficiently large. On the smaller
   disk, [`force_patch`](MandelbrotArea/RamifiedThick.lean) gives
   $$
     |\Lambda_p(y,w)|>128,\qquad
     |P_i(y)|\ge(256K+2)|w|\quad(i<q),\qquad
     \exists i<b,\quad |P_i(y)-w|<|w|.
   $$
   Here are the main ingredients. The [comparison with earlier
   preimages](MandelbrotArea/PreimageDrop.lean) bounds their distances
   from $y$ below by a large multiple of $|w|^2$. A small early
   critical value would give a nearby earlier preimage by
   [`Clearance.earlier`](MandelbrotArea/CuspMultiplier.lean).
   This proves the middle estimate. The same comparison makes
   $w$ a smallest nonterminal point on its remaining orbit.
   Step 1 with $b=0$ would [bound the score](MandelbrotArea/RamifiedSuffix.lean)
   if $|\Lambda_p(y,w)|$ were bounded. But the product
   $|\Lambda_p(y,w)\Lambda_b(y,v)|$ is bounded and $|v|\le B'|w|$.
   In the absence of the last displayed encounter the inverse disk
   and quarter theorem give
   $|w|\le2|\Lambda_b(y,v)|\,|v|$ by
   [`avoid_post`](MandelbrotArea/RamifiedPost.lean), a contradiction.

4. **Excluding $i=q$.** A period-$p$ critical relation in $B(x,r/8)$
   would make all critical values repeat. The two orbit conditions
   in step 3 preclude this. For a second moving root $Y$ of depth
   $q$ use the ratio $(Y(t)-t)/(Y(t)-F(t))$. It equals one at $a$.
   Each branch has at most one contact with the diagonal on $B(x,2r)$
   by [local uniqueness](MandelbrotArea/MarkedControl.lean). Neither
   can meet it on $B(x,r/8)$. Thus the [two-contact estimate](MandelbrotArea/RamifiedPeers.lean)
   gives $|x-F(x)|\le K_0|x-Y(x)|$ for an absolute $K_0$.
   If $|P_q(x)|<2|w|$, pull back about $P_q(x)$ through $x$ to radius
   $256K_0|w|$. Step 3 allows this once $K\ge K_0$. The pulled-back
   zero either violates the comparison or equals $F(x)$. In the latter
   case distortion implies $|\Lambda_p(x,w)|\le128$.
   This is [`activated`](MandelbrotArea/RamifiedActivation.lean).
   Consequently $q<i<b$ for an encounter at $x$, so $n>2p$.

5. **Excluding $q<i\le q+N$.** The first $N+1$ points of the critical
   value orbit of $c$ are distinct and nonzero. Keep a fixed separation
   margin $\eta>0$ for [small perturbations](MandelbrotArea/RamifiedFinite.lean).
   Only [finitely many centers](MandelbrotArea/RamifiedFiniteGap.lean)
   can have any fixed positive absolute clearance from shorter periods,
   so we may assume $a$ is close to $c$. Choose $K$ large enough that
   $(256K_0+2)|w|<\eta$. If $P_i$ is small, all $P_j$ with
   $q\le j<i$ are large by the finite separation. In particular the
   [repetition argument](MandelbrotArea/RamifiedPause.lean) excludes
   zeros of $P_i$ in the small disk. To continue a nearby depth-$i$
   root, first follow it forward $i-q$ times. Its resulting depth-$q$
   branch extends on the original disk. Schwarz's estimate keeps
   this branch near its starting value on a fixed smaller disk. It
   cannot hit a critical value of index below $i-q$ there by the
   choice of $\eta$. Thus we can [lift back](MandelbrotArea/RamifiedSurplus.lean)
   and use the two-contact comparison again. Now $f_x^i(F(x))$ is a
   short positive iterate of zero and is far from $P_i(x)$.
   The quarter theorem forces a contradiction with the comparison.
   See [`Patch.wait`](MandelbrotArea/RamifiedLate.lean).

The margin in the last step depends on the initial orbit segment. The
proof does not control it for a growing number of extra steps.


## Allowing a bounded range of shorter periods

Here is the stronger argument in [RamifiedOffset](MandelbrotArea/RamifiedOffset.lean).
Take $m=q-N$. The hypothesis excludes periods at most $m$.
By [finiteness with an offset](MandelbrotArea/RamifiedFiniteGap.lean)
we may suppose $m>0$ and $a$ is so close to $c$ that the first $2N+1$
critical values remain separated. Continue all roots of depth at most
$m$ on the original disk. After a fixed reduction of radius, step 5
above now works for **every** near-diagonal root of depth $i$ with
$m\le i\le m+2N$. In particular we obtain $F$ with $F(a)=a$.

* To compare with a moving earlier root $Y$ of depth below $m$, use
  $U(t)=(Y(t)-F(t))/(Y(t)-t)$. The numerator never vanishes because
  $F$ has no premature zero. The denominator never vanishes by exclusion.
  On a fixed smaller disk $U=1$ only at $a$. A logarithm based at zero
  there omits $\pm 2\pi i$. Schottky's theorem and Schwarz's lemma give
  $|t-F(t)|\le C|t-a||t-Y(t)|/R$, where $R$ is the continuation radius
  used for both roots. See [ratio_schwarz](MandelbrotArea/RamifiedRatioDrop.lean).
  No estimate on $J_H$ is needed for this comparison. It controls
  $P_i$ only for $i<m$. The orbit of $F$ itself is controlled directly
  by [mark_comparable](MandelbrotArea/RamifiedEarlyDrop.lean).
* Suppose the score is large. The [patch of parameters](MandelbrotArea/RamifiedForceRegion.lean)
  now has the first and third properties in step 3, and the second
  through $i<m$. Any small critical value with $m\le i\le m+2N$
  forces all earlier values to be large by finite separation. This
  first excludes every center of these periods on the patch by repetition.
  Then the two-contact estimate applies. When $i<q$, the orbit of
  $F(x)$ cannot be small at $i$, because it hits zero fewer than
  $N+1$ steps later. When $i>q$, it is far from zero by step 5.
  The case $i=q$ is handled by step 4. Thus the encounter has
  $i>m+2N=q+N$. See [partial_delay](MandelbrotArea/RamifiedPartialDelay.lean).
  This contradicts $n\le2p+N$.

For the other range, even without a derivative bound on the preimage,
[force_double](MandelbrotArea/RamifiedRivals.lean) applies if coverage
fails. Only the branch $F$ is needed after reducing the radius.
Let $S=1+(t-F)\sigma^2$ as in [DoubleSpacing](DoubleSpacing.md).
If $S(t)=0$, then $P_p(t)=F(t)$. A shorter cycle would give a
premature zero of $F(t)$, so this gives a center of exact period $2p$.
If $S$ is zero-free, the [level argument](MandelbrotArea/LevelContacts.lean)
applied to $\log S$ forces two distinct simple solutions of $S=1$
when $RJ_H$ is large. Both require $F(t)=t$, impossible in the
uniqueness disk of that single branch. This gives the [combined
alternative](MandelbrotArea/RamifiedRivals.lean) for **each** first
obstruction. The reduction of radius still depends on $c$ and $N$.
