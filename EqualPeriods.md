# Several centers of the same period

Use $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$ and $D_i(c)=(f_c^i)'(c)$,
where the derivative in $D_i$ is in the dynamical plane. Given a component
$H$, let $a$ be its center, $p$ its period, $J$ the absolute value of the
multiplier derivative there and $d=|c-a|$.

## The estimate

Fix $\delta>0$, $A>0$ and a positive integer $q$. Suppose $c$ has no
attracting cycle, $a$ is a nearest center through period $p$ and

* $|D_p(c)|\le A$,
* $B(c,(1+\delta)d)$ contains no center of period less than $p$ and
  at most $q$ centers of period $p$.

Then $dJ\le C(\delta,A,q)$. The constant is independent of the period
and of distances between the centers. The disk can contain any number
of centers with period greater than $p$.

The Lean results [`equal_estimate` and `equal_coverage`](MandelbrotArea/EqualEstimate.lean)
are in `MandelbrotArea.Periods.Renorm.Visits.Punctures`. The estimate for
unbounded periods implies [coverage](Towers.md) because
$\pi d^2\le C^2 |H|$. For the one-center case see
[SingleScale](MandelbrotArea/SingleScale.lean).
The derivative records from [Isolation](Isolation.md) supply bounded
derivatives at unbounded times for every infinitely renormalizable
parameter. Whether those times give the required centers and gaps is open
in this work.

## The orbit estimate behind the result

Write $n=p-1$. On a closed disk of radius $r$ inside a parameter disk
of radius $R$, with the same center and $2r\le L(R-r)$, suppose a
$P_n$-zero belongs to the closed disk, the open disk has at most $q$
such zeros and all earlier $P_i$ avoid zero there. For every $t$ in the
closed disk [`few_floor`](MandelbrotArea/FewRoute.lean) gives

$$
 1\le C(L,q)|P_i(t)|\,|D_n(t)| \qquad(0\le i<n).
$$

Here are the main points of the proof.

1. [MovingZeros](MandelbrotArea/MovingZeros.lean) continues every
   preimage of zero of depth at most $n$ throughout the parameter disk.
   Branches there coincide or are disjoint. Choose the branch $g$ of
   depth $n$ through a center, $g(a)=a$. Set aside the branches meeting
   the diagonal. Each such contact produces a $P_n$-zero and all those
   branches have depth $n$. The number set aside is at most $q$.
2. At the desired endpoint $t$, choose the [closest remaining branch](MandelbrotArea/QuietBasis.lean)
   $Y$ to $g$. Use the coordinate $(z-g)/(Y-g)$ for each dynamical
   plane. Keep the mark $0$ for $g$. Write $W$ for the coordinate of
   the critical value and $Z$ for any mark still present except $0$.
   The function $1-W/Z$ is nonzero, equals one at $a$ and has at
   most $q$ preimages of one. In a logarithm vanishing at $a$, at
   least one pair $\pm 2\pi i k$, $1\le k\le q+1$, is omitted.
   [LimitedOmission](MandelbrotArea/LimitedOmission.lean) applies
   Schottky estimates on the disk. They bound this function and its
   inverse on compact subdisks. The choice of $Y$ gives $|Z(t)|\ge1$,
   so $1/Z$ stays bounded there too. This bounds $|W|$ using $Z=1$
   and gives uniform clearance between $W$ and every remaining mark
   except zero. See [QuietBounds](MandelbrotArea/QuietBounds.lean).
3. [MotionRoute](MandelbrotArea/MotionRoute.lean) transports the
   initial point $W(a)=0$ as the parameter moves. The resulting chain
   at $t$ joins $0$ to $W(t)$ in boundedly many steps with positive
   clearance. Both bounds depend only on $L,q$. Its vertices in
   physical coordinates have disks of radius $\rho |Y(t)-g(t)|$
   omitting all earlier preimages and containing at most $q$ preimages
   of depth $n$. Here $\rho>0$ also depends only on $L,q$.
4. Each phase $f_t^i(z)/(-f_t^i(g(t)))$, $i<n$, omits zero in these
   disks and takes one at most $q$ times. A point attaining one maps
   to zero at depth $n$. [ChainPhase](MandelbrotArea/ChainPhase.lean)
   bounds all the phase ratios in both directions along the chain.
   In smaller disks the images of these phases cannot contain opposite
   points. Hence $f_t^n$ is injective there. Subdivision and univalent
   growth give
   $|(f_t^n)'(g(t))|\le K |D_n(t)|$ in
   [ChainDerivative](MandelbrotArea/ChainDerivative.lean).
5. Let $B$ be the minimum of $|P_i(t)|$ for $i<n$, attained at $j$.
   A univalent inverse over $B(0,B)$ through $g(t)$ and the Koebe
   quarter theorem give $B\le4|(f_t^n)'(g(t))|\,|Y(t)-g(t)|$.
   On the other hand $f_t^{j+1}(g(t))$ is an earlier preimage and
   its distance to $t$ is at most $K^2B^2$. The terminal disk therefore
   gives $\rho |Y(t)-g(t)|\le K^2B^2$.
   [ChainFloor](MandelbrotArea/ChainFloor.lean) combines these estimates.

## From the critical orbit to area

If $E=|D_{n+1}(t)|$ is sufficiently small and positive, the estimate
above puts the last return well inside the disk free of earlier critical
values. Write $B=|P_n(t)|$ and $r_0=B/|D_n(t)|$. All earlier returns
have absolute value at least $1000B$. An inverse over the disk of radius
$256B$ about $P_n(t)$ makes all iterates through $n$ injective on
$B(t,64r_0)$. On $\overline B(t,r_0)$ the earlier phases have modulus
at least $500B$ and the final one has modulus at most $3B$.
Thus $f_t^{n+1}$ maps the disk into $\overline B(t,9B^2)$ and traps
an attracting cycle of **exact period** $p$ with multiplier at most $6E$.
See [DeepLanding](MandelbrotArea/DeepLanding.lean),
[DeepTrap](MandelbrotArea/DeepTrap.lean) and
[SmallDerivativeChart](MandelbrotArea/SmallDerivativeChart.lean).

On $B(c,(1+\delta/2)d)$ a small enough $E$ puts that component's center
$b$ in the original disk, with $|t-b|\le96E|c-b|$. For the finite set
$I$ of period-$p$ centers in the original disk, remove their simple zeros
from $D_p$ by setting
$$
 Q(t)=\prod_{b\in I}\frac{t-b}{c-b},\qquad F(t)=D_p(t)/Q(t).
$$
Every factor has modulus at most $2(1+\delta/2)$ in the smaller disk.
When $E$ is small the factor for $b$ costs at most $96E$. Hence $|F|$
has a uniform positive lower bound even across the removed zeros.
See [EqualMinimum](MandelbrotArea/EqualMinimum.lean).
Now $|F(c)|\le A$. A logarithm and Borel–Carathéodory give a uniform
upper bound at $a$. Restoring every factor other than the one for $a$
bounds $dJ$.
