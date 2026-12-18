# Coverage from connected regions of small derivative

Write $P_i(x)=f_x^i(x)$, $D_i(x)=(f_x^i)'(x)$, $f_x(z)=z^2+x$.
Use $p=n+1$ and let $\Omega$ be the connected component of
$\{x:|D_p(x)|<L\}$ containing $c$. All statements below about
$\Omega$ assume $|D_p(c)|<L$.
An attracting component $H$ has center $a_H$, period $p_H$ and
multiplier derivative of modulus $J_H$ at $a_H$.
The Lean namespace is `MandelbrotArea.Periods.Renorm.Visits.Sublevel`.

## What would failure of coverage require?

[records](MandelbrotArea/PeerObstruction.lean) proves the following.
There are absolute $A\ge1,B>0$ such that **every** infinitely
renormalizable $c$ has infinitely many records in the sense
$$
 |D_p(c)|\le A|D_k(c)|\quad(0\le k\le p).
$$
Set $L=32A$ and $T=64A+1$. If $c$ fails the
[coverage inequality](Towers.md), every sufficiently late record must
satisfy **both** conditions below.

1. There are $x\in\Omega$ and $i<n$ with
   $|P_i(x)|=\min_{j<n}|P_j(x)|$ and
   $$
   |P_i(x)D_n(x)|\le1000T,\qquad |D_{i+1}(x)|\le16000T.
   $$
   We can require $D_p(x)=0$ or $|P_i(x)D_n(x)|=1000T$.
2. **Every** center $a_H\in\Omega$ of exact period $p$ has
   a strictly shorter neighbor $a_G$ with $|a_H-a_G|J_H<B$.

The first point can be different from $c$, and the shorter neighbor in
the second condition can be outside $\Omega$. Every $\Omega$ has a zero of
$D_p$ but that zero can have period less than $p$.
These conditions leave a genuine gap in a universal proof of coverage.

## The single-root estimate

Call $\Omega$ isolated if $P_i$ is nonzero on $\Omega$ for every $i<n$
and $P_n$ has at most one zero there. There is no restriction on the
number of centers **outside** $\Omega$. If $16|D_p(c)|<L$ and
$\Omega$ is isolated, [inner_control](MandelbrotArea/DerivativeCoverage.lean)
gives a center $a_H\in\Omega$ of exact period $p$ with
$$
 |c-a_H|J_H\le 2|D_p(c)|.
$$
At infinitely many records this implies coverage because $D_0=1$,
$\pi\le J_H^2|H|$ and the periods are unbounded.

Here is the mechanism. The region is bounded, open and has
$|D_p|=L$ on its boundary by [DerivativeRegion](MandelbrotArea/DerivativeRegion.lean).
Minimum modulus gives a zero. Under isolation it is a unique simple
zero $a$, and $|D_p'(a)|=J_H$.
For any analytic $g$ on a neighborhood of the closure with $|g|\le C$,
the function $(g-g(a))/D_p$ extends analytically and has modulus at most
$2C/L$ on the closure. If $D_p(x)=D_p(y)=w$, iterating this division $k$
times gives
$$
 |g(x)-g(y)|\le2C(2|w|/L)^k.
$$
For $|w|<L/2$ take $g$ to be the identity to get injectivity.
Minimum modulus and the analytic inverse theorem give a univalent
inverse on $B(0,L/2)$, and Koebe gives the distance estimate.
See [OneRoot](MandelbrotArea/OneRoot.lean),
[OneRootInjective](MandelbrotArea/OneRootInjective.lean) and
[OneRootDistance](MandelbrotArea/OneRootDistance.lean).

## A sufficient condition in terms of earlier returns

Let $T\ge1$ and $T\ge 2L$. If throughout $\Omega$
$$
 |P_i(x)D_n(x)|\ge1000T \quad (i<n),
$$
then [isolation](MandelbrotArea/DeepSublevel.lean) holds.
For each $x$ put $M=|D_n(x)|$, $r=T/M^2$. The dynamical iterate
$f_x^n$ is injective on $B(x,64r)$ and has a unique zero $g(x)$
in $B(x,r)$ by the quarter theorem. Local analytic preimages coincide
with this choice by continuity and uniqueness. The early orbit of
$g(x)$ stays far enough away to give
$2|x-g(x)|<|g(x)-f_x^i(g(x))|$ for $0<i\le n$.
See [ClosestRoot](MandelbrotArea/ClosestRoot.lean).

Every zero of $P_n$ in $\Omega$ satisfies $g(x)=x$.
[RoutedMotion](MandelbrotArea/RoutedMotion.lean) proves there is at most
one such point. It works on an arbitrary connected open region here.
[AnalyticConnect](MandelbrotArea/AnalyticConnect.lean) constructs an analytic
map from a disk into the region through any two specified points.
It combines an [entire path](MandelbrotArea/EntirePath.lean) with a
[thin logarithmic strip](MandelbrotArea/ThinDisk.lean).
Composing the marked orbit with this disk gives a two-variable bridge
to which the rigidity theorem applies.

## Why the two conditions follow

For the first, take a zero of $D_p$ and a point where the sufficient
condition fails. If the zero already has a small product, use it.
Otherwise cross the level $1000T$ of the minimum of the earlier
products. At this crossing, $2|P_n|\le |P_i|$ for a minimizing $i$.
The inverse over $B(P_n,|P_i|/2)$ passing through $P_i$ misses zero.
The quarter theorem gives $|D_i|\le8|D_n|$, hence
$|D_{i+1}|\le16|P_iD_n|$. At a zero use the same bound if $P_n=0$
and $|P_i|>0$. If $P_i=0$ the earlier derivative vanishes.
See [FirstContact](MandelbrotArea/FirstContact.lean) and
[SublevelAlternative](MandelbrotArea/SublevelAlternative.lean).

For the second, [PeerContainment](MandelbrotArea/PeerContainment.lean)
shows that a single center of period $p$ in $\Omega$ without such a
neighbor forces isolation. By the [same-period spacing theorem](PeerSeparation.md),
$D_p$ differs by at most $1$ from $D_p'(a_H)(x-a_H)$ on the disk of
multiplier radius $L+1$, once the shorter-period exclusion at scale $B$
holds. Its boundary therefore misses $\Omega$. Connectedness confines
the whole region to the disk, which has no other zeros. In fact
$|x-a_H|J_H\le|D_p(x)|+\epsilon$ with any prescribed $\epsilon>0$
by increasing the exclusion constant.
