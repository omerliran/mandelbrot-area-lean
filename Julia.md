# Shrinking and coverage near finite critical orbits

Let $f_c(z)=z^2+c$, $K_c$ its bounded-orbit set, and $c_0$ a
parameter where the orbit of $0$ is finite and does not return to
$0$. All the theorems in this note are proved in Lean. Names without
a namespace prefix are in `MandelbrotArea.Periods.Renorm.Julia`.

## The local theorem

For every $R>0$ there are a neighborhood $D$ of $c_0$ and an integer
$N$ with the following property. If $c\in D$ and $f_c^q$ has a
[level](MandelbrotArea/Renormalizations.lean) of period $q\ge N$,
its central little filled set is contained in $B(0,R)$.
The quantifiers include **every** choice of the domains of the level.

Fix $\delta>0$. There are also a neighborhood and a cutoff such
that if $c$ has no attracting cycle, $c\in M$ and $q$ is the
period of such a level with
$$|f_c^k(0)|\ge\delta \qquad (1\le k<q),$$
then a component of period $q$ satisfies
$$\pi |c-a_C|^2\le 4608^2\,|C|.$$
See [JuliaShrinking.lean](MandelbrotArea/JuliaShrinking.lean),
theorems `shrink`, `uniform` and `component`. The first is a
dynamical statement. The second bounds the center score, and the
third gives the displayed area estimate. The clearance $\delta$ is
fixed **before** the choice of the neighborhood and cutoff.

## Why the dynamical result holds

1. [ShrinkingDisks](MandelbrotArea/ShrinkingDisks.lean) and
   [UniformShrinking](MandelbrotArea/UniformShrinking.lean) give a
   single disk radius for centers in any fixed compact set. Every
   connected pullback has small diameter at sufficiently large depth.
   The proof includes branches of degree two over a postcritical value.
2. Write $\gamma_w(t)$ for the dynamical external ray at Böttcher
   coordinate $e^{-t}w$, $|w|=1$, $t>0$, using the inverse coordinate
   convention of [Ray](https://github.com/girving/ray).
   [JuliaRays](MandelbrotArea/JuliaRays.lean) proves
   $f^n\gamma_w(t)=\gamma_{w^{2^n}}(2^nt)$.
   [RaySegments](MandelbrotArea/RaySegments.lean) subdivides a compact
   annulus into a fixed number of short radial segments. For any
   fixed ratio $B$, ray segments with endpoint times $0<t\le u\le Bt$
   thus shrink uniformly as $u$ tends to zero.
3. [LongRays](MandelbrotArea/LongRays.lean) removes the ratio
   restriction. Choose $r$ at most the disk radius and the desired
   tolerance. Fix an iterate $n>0$ pulling the test disks back to
   diameter below $r/2$. Put $B=2^n$ and make all the short segments
   of ratio $B$ shorter than $r/2$. Induct on $m$ for $u\le B^m t$.
   If $Bt<u$, the segment $[t,u/B]$ maps by $f^n$ to the segment
   $[Bt,u]$ on another ray. By induction its image is in the test
   disk about the outer endpoint. The pullback and $[u/B,u]$ now
   give the two halves of the estimate. This uses no summable rate.
4. [RayLanding](MandelbrotArea/RayLanding.lean) and
   [RayRetraction](MandelbrotArea/RayRetraction.lean) send escaping
   points to their landing points and fix $K_{c_0}$ pointwise.
   Uniform landing makes this a continuous retraction of the plane.
   [JuliaTopology](MandelbrotArea/JuliaTopology.lean) uses unbounded
   derivatives to show that $K_{c_0}$ has empty interior.
5. [JuliaIntersection](MandelbrotArea/JuliaIntersection.lean) proves
   that two compact connected subsets have preconnected intersection.
   If the intersection of $U,V$ splits into two closed pieces, choose
   a real function $G$ with opposite strict signs on them, then $F$
   positive on $U$ and negative on $V\cap\{G=0\}$.
   [CircleCuts](MandelbrotArea/CircleCuts.lean) uses maxima of finitely
   many disk cones of successively smaller radii. There are only
   finitely many common zeros, which [JuliaCuts](MandelbrotArea/JuliaCuts.lean)
   moves off $K_{c_0}$ by a small translation preserving those signs.
   The retraction and the covering map for squaring give a continuous
   square root of $F+iG$ on $K_{c_0}$. Its real part has a constant
   strict sign on $U$, its imaginary part on $V$. Their product
   contradicts the signs of $G$.
6. [JuliaContinua](MandelbrotArea/JuliaContinua.lean) constructs small
   compact connected neighborhoods using the retraction. A finite cover
   by such neighborhoods and the intersection property show that a
   continuum on which $f^n$ is injective has small diameter for large
   $n$ by [JuliaInjectivity](MandelbrotArea/JuliaInjectivity.lean).
   If a continuum avoids zero, choose an escaping point $w$ very close
   to $c_0$ and take a continuous root of $z-w$ on $K_{c_0}$. Comparing
   this root at $f(x)$ with $\pm x$ proves injectivity there.
   Thus every nondegenerate continuum eventually hits zero by
   [JuliaFolding](MandelbrotArea/JuliaFolding.lean).
7. [JuliaArcs](MandelbrotArea/JuliaArcs.lean) defines the least
   continuum joining two points by intersection. [JuliaOrder](MandelbrotArea/JuliaOrder.lean)
   proves injectivity on each arc starting at zero. Use the first
   time a nondegenerate continuum hits zero and its first later hit.
   [JuliaReturns](MandelbrotArea/JuliaReturns.lean) obtains a branch
   covering one of the finitely many arcs from zero to the postcritical
   orbit. Choose outgoing branches in those arcs avoiding the postcritical
   orbit. A directed cycle gives a periodic point by successive
   injective pullbacks and shrinking, as verified in
   [JuliaBranches](MandelbrotArea/JuliaBranches.lean) and
   [JuliaCycles](MandelbrotArea/JuliaCycles.lean).
8. [JuliaMarked](MandelbrotArea/JuliaMarked.lean) proves every
   nondegenerate continuum contains a point $z$ that lands after $i$
   iterates on a periodic point $p$ outside the postcritical orbit
   and such that $f(z)$ is still nonperiodic. To force the last
   condition one avoids the first preimages of a finite list of
   orbits before taking the branch.
9. For $x\ne0$ choose such a $z$ strictly between zero and $x$.
   [JuliaExpansion](MandelbrotArea/JuliaExpansion.lean) fixes a
   multiple $n$ of the eventual period with multiplier norm above
   four. Take inverse branches $H$ from $p$ to $z$ for $f^i$ and
   $G$ from $p$ to $p$ for $f^n$. On a nearby dynamical plane, use
   the ordinary retraction away from $z$. Near $z$, follow the orbit
   to the neighborhood of $p$ and then to an exit after $j$ return
   steps. Retract that exit point, then apply $H\circ G^j$.
   [JuliaWindows](MandelbrotArea/JuliaWindows.lean) and
   [JuliaRecords](MandelbrotArea/JuliaRecords.lean) prove that overlapping
   choices give projections joined by a continuum avoiding $z$.
   The projections themselves need not agree.
10. An orbit trapped near $p$ is periodic there by expansion.
    If the original point belongs to a level of period $q\ge i$,
    [JuliaExit](MandelbrotArea/JuliaExit.lean) uses the two-to-one
    property to infer that its first image is already periodic of
    period dividing $n$. This is excluded near $z$.
    [JuliaExclusion](MandelbrotArea/JuliaExclusion.lean) propagates
    the consistent labels along the connected little filled set.
    It cannot reach a neighborhood of $x$. Compactness gives
    uniform shrinking.

## Consequence for infinite renormalization

[JuliaCoverage](MandelbrotArea/JuliaCoverage.lean) makes the
neighborhood test independent of the specific finite orbit.
For each $i\ge0$, $j>0$ and $\delta>0$ there are $d>0$ and $N$
such that
$$|f_c^{i+j}(0)-f_c^i(0)|\le d,\qquad q-1\ge N,$$
together with the period and clearance assumptions above, implies the
same area estimate. The proof takes a convergent subsequence in
the compact exceptional set. The limiting parameter is strictly
preperiodic, so the local theorem applies.

For a fixed parameter, if this test succeeds at unbounded periods,
with $i,j,\delta$ allowed to change, `coverage` gives `Ample c`.
The thresholds in `test` are existential choices. This theorem
does not show that arbitrary infinitely renormalizable parameters
pass the test infinitely often. In particular the cutoff and the
permitted defect can deteriorate as the earlier critical visits
get closer to zero. This dependence is the outstanding restriction
in this approach.
