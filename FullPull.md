# Following a single inverse orbit through larger disks

Let $c$ be an [infinitely renormalizable parameter](HighPeriods.md),
$f(z)=z^2+c$, $X_j=f^j(0)$, and $P_i=f^i(c)=X_{i+1}$. The namespace
is `MandelbrotArea.Periods.Ramified.Landing.FullPull`. All estimates
in this note concern complex parameters.

Fix $0<\tau\le1/8$. At scale $R>0$ take $n$ **least** for which
there is a connected $S$ containing $c$ with
$$
 f^n(S)\subset B(0,R),\qquad \exists y\in S,\quad |y-c|>\tau R^2.
$$
This is [`Contraction.First`](MandelbrotArea/FirstLarge.lean).
For an absolute $\tau>0$ such scales exist arbitrarily close to zero
at every infinitely renormalizable parameter.

## A necessary condition for failure of coverage

For every $d\ge R$ there is an index $i=i(d)\le n$ and a univalent
map $G_i$ on $B(0,d)$ with
$$
 f^iG_i(w)=w,\qquad c\in G_i(B(0,d)),\qquad
 f^{n-i}(S)\subset G_i(B(0,d)).
$$
The definitions in [`Stop`](MandelbrotArea/FullPullHit.lean)
use unit disk coordinates $g(v)=G_i(dv)$. In particular
$G_i(P_i)=c$ and $G_i(P_n)=f^{n-i}(c)$. The index and $G_i(0)$
are [unique](MandelbrotArea/FullPullCoverage.lean).

Fix $L\ge1$, $0\le r<1$, a positive $\epsilon$ and a natural $N$.
If the [coverage inequality](Towers.md) fails, then at every sufficiently
small such $R$, **simultaneously for all $d\le LR$ with $R\le rd$**,
[`competition`](MandelbrotArea/FullPullCoverage.lean) proves that
at least one of the following holds.

1. $i<n$ and $rd<|P_i|<d$.
2. $|P_i|\le rd$ and there is a square root $z$ of $G_i(0)-c$
   with [`Both c z (i+1) N ε`](MandelbrotArea/LandingFailure.lean).
   This means the depth exceeds $N$, the first obstruction to the
   motion in parameter space has a competing center, and the first
   $N+1$ radii agree to within a factor $1+\epsilon$.
   See [Landing](Landing.md) for the conditions on both centers.

Thus [`coverage`](MandelbrotArea/FullPullCoverage.lean) uses just
one choice of $d$ and one branch per scale along a sequence where
both conditions are excluded. The existence of this sequence for
general $c$ remains open here.

## What the first alternative says about the orbit

Call bounded preimages available if, for some constants $A>0,B\ge1$,
there are arbitrarily small $z$ with $f^m(z)=0$, $m>0$,
$|(f^m)'(z)|\le A$ and $|z|\le B|f^j(z)|$ for $j<m$.
[`Missing`](MandelbrotArea/FullPullWidths.lean) means their absence.
It implies all the earlier [sparsity conclusions](Landing.md).
[`Missing.annulus`](MandelbrotArea/FullPullAnnulus.lean)
then gives alternative 1 on every indicated disk without assuming
failure of coverage. For instance, for any fixed $1<\alpha<\beta$
use $d=\beta R$, $L=\beta$, $r=\alpha/\beta$. The indices come
from a single orbit. For two stops of depths $i,j$ and radii $d,e$,
[`order`, `orbit` and `value`](MandelbrotArea/FullPullSame.lean) give
$$
 j\le i\ \Longleftrightarrow\ |P_i|<e,\qquad
 i\le j\ \Longrightarrow\
 G_i(0)=f^{j-i}(G_j(0)),\quad G_i(P_j)=f^{j-i}(c).
$$
In particular, larger radii give smaller or equal indices.
For any fixed finite collection of disjoint annuli outside $R$
the first alternative gives distinct indices in that order once $R$
is sufficiently small.

Write $p_i=G_i(0)$ and $C(s)=((1+s)/(1-s))^2$. For $i<j$ one has
$|P_j|<|P_i|$ and
[`difference`](MandelbrotArea/FullPullDifference.lean) gives
$$
 C(s)^{-1}|p_i-c|\le |X_{j-i}|^2\le C(s)|p_i-c|,
 \qquad s=|P_j|/|P_i|.
$$
For $i<n$ with $R<|P_i|$ one also has
$R^2\le C(R/|P_i|)|p_i-c|$. The proof
[restricts the disk](MandelbrotArea/FullPullShorten.lean) to
$B(0,|P_i|)$, where $G_i$ omits $c$, and applies two-sided
distortion.

## Why a contact away from the edge gives a bounded derivative

* At $d=R$, [`full` and `through`](MandelbrotArea/FullPullBranch.lean)
  construct the inverse through $c$ over the entire original disk.
  At every earlier step $i<n$, the current trace $f^{n-i}(S)$
  reaches distance greater than $\tau R^2$ from $c$. Otherwise
  $f^{n-i-1}(S)$ lies inside $B(0,R)$, contradicting minimality.
  An earlier encounter with $c$ on that branch would itself give
  an earlier wide pullback. Thus $i(R)=n$. For larger $d$ take
  the first encounter while lifting through the quadratic map.
* If $|P_i|\le rd$, both $c$ and the trace belong to
  $g(\overline B(0,r))$. The [growth theorem](MandelbrotArea/FullPullInterior.lean)
  gives $(1-r)^2\tau R^2\le 2|g'(0)|$.
  The map $g$ omits a point at distance less than $(6d/5)^2$ from $c$. Otherwise $f^{i+1}$
  traps a disk strictly inside itself. So
  $|g(0)-c|\le(1+C(r))(6d/5)^2$.
* For $f(z)=g(0)$,
  $|(f^{i+1})'(z)|\,|g'(0)|=2|z|d$.
  Earlier images in the inverse orbit omit zero. The trace has
  a point reaching modulus at least $R$ at every earlier time by
  minimality. Applying [distortion](MandelbrotArea/FullPullOrbit.lean)
  after one extra quadratic step gives
  $R^2\le C(r)|f^j(z)|^2$ for $1\le j<i+1$.
  [`Stop.marked`](MandelbrotArea/FullPullExpanded.lean) combines
  these estimates with $d\le LR$.
* For the original disk, when $f^n(S)\subset\overline B(0,R/2)$,
  [`Room.half`](MandelbrotArea/FullPullMargin.lean) gives
  $|z|\le4R$, $|(f^{n+1})'(z)|\le64/\tau$ and
  $|z|\le12|f^j(z)|$ for every $j<n+1$.
