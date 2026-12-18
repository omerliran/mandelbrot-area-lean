# Two-sided omission and the distance to earlier preimages

## A packing theorem for conformal disks

Let $G_i$ be finitely many holomorphic univalent maps on the unit disk,
let $0<|v_i|<1$, and suppose $G_i(v_i)=c$. Put $p_i=G_i(0)$.
Suppose each $G_i$ omits every $p_j$ for $j\ne i$. Then
[`Univalent.Punctured.Family.sum`](MandelbrotArea/LiftFamily.lean) gives
$$
 0\le b\le 1/4,\quad \max_i(1-|v_i|)\le b^2
 \quad\Longrightarrow\quad
 \sum_i (1-|v_i|)^2\le 10^{23}b .
$$
There is no factor depending on the number of maps. This is useful when
many inverse images approach the same point. The two-sided omission
hypothesis is important. The [earlier packing argument](Packing.md)
requires a different weight and only one-sided omission.

### Finite lifting

For $0<r<1$ and $B(c,\rho)\subset U\subset B(c,R)$ with $\rho>0$,
[`finite_avoidance`](MandelbrotArea/FiniteAvoidance.lean) constructs
an analytic $F$ on the unit disk with $F(0)=c$ and $F(B(0,r))\subset U$.
Every analytic disk based at $c$ with image in $U$ factors through $F$
by an analytic self-map of the unit disk fixing zero. We only ask
for the image condition on the smaller disk.

Start with $F(z)=c+Rz$. Whenever $F(u^2)\notin U$ for $|u|^2<r$,
precompose with $M_{u^2}((M_u(z))^2)$ where
$M_a(z)=(a-z)/(1-\bar a z)$. The [square root construction](MandelbrotArea/DiskSquares.lean)
preserves the lifting property since every old lift omits $u^2$.
[`Projection.descend`](MandelbrotArea/FiniteProjection.lean) multiplies
$|F'(0)|$ by $2|u|/(1+|u|^2)\le 1-(1-r)^2/8$.
Lifting the disk $c+\rho z$ and applying Schwarz gives $|F'(0)|\ge\rho$.
Thus finitely many steps suffice.

### Placing the marks in a common disk

Write $a_i=1-|v_i|$. The [auxiliary disks](MandelbrotArea/CuspAccess.lean)
$$
 z\longmapsto G_i\left(v_i\exp\left(a_i\left(1-\frac{1-z}{1+z}\right)\right)\right)
$$
omit every $p_j$, including $p_i$. Their images are bounded since
$|v_i|\exp(a_i)<1$. At $z_i=-1+a_i/128$ their values are within
$|p_i-p_j|/16$ of $p_i$ for every $j\ne i$.
Use finite lifting for a sufficiently large ball punctured at all the
$p_j$, taking $r$ large enough that $1+|z_i|\le 2r$ for every $i$.
The lifted points $X_i$ satisfy $1-|X_i|\ge a_i/128$.
A [Schottky estimate](MandelbrotArea/CuspDistance.lean) applied between
each pair of punctures gives disjoint disks of radii
$10^{-9}(1-|X_i|)$ about the $X_i$.

For $1-|X_i|\le b$ these disks lie in the outer band of width $2b$,
of [area at most](MandelbrotArea/RimArea.lean) $4\pi b$.
For all remaining indices $a_i\le b^2\le b(1-|X_i|)$, and the sum of
the disk areas is at most $\pi$. [`Spaced.sum`](MandelbrotArea/LiftBudget.lean)
combines these estimates.

## Quadratic dynamics

Write $f=f_c$, $f_c(z)=z^2+c$ and $P_j(c)=f_c^j(c)$.
A point $y$ is earlier if $f^j(y)=0$ for some $0\le j<n$.
Suppose $|y-c|\ge\rho>0$ for every earlier point.
If $0<\epsilon\le 1/2$ and there is no attracting component of
period at most $n$ containing $c$ with multiplier of modulus at most
$\epsilon$, take $R>0$ satisfying $10^{120}R^2\le\epsilon\rho$.
Two simultaneous consequences are
$$
 |P_j(c)|\ge R \quad (j<n),\qquad
 |(f^n)'(x)|\,|x-y|\ge128R\quad(f^n(x)=0,\ y\text{ earlier}).
$$
See [`Scale.avoid`](MandelbrotArea/CuspMultiplier.lean) and
[`Scale.separate`](MandelbrotArea/CuspSeparation.lean) in
`Periods.Renorm.Contraction.Carve.Clearance`.
In particular, at a nonattracting parameter one may use
$R=10^{-61}\sqrt\rho$. The [contrapositive](MandelbrotArea/CuspMultiplier.lean)
also gives an earlier $y$ with
$\epsilon|y-c|\le10^{121}|P_j(c)|^2$ for **each** $j<n$.

To see where packing enters, pull back a target disk of radius $1024R$.
At depth $i$ keep univalent $G_i,h_i$ on the unit disk with
$f^i G_i=h_i$, $h_i(0)=0$ and $|h_i|<1024R$. At encounters $G_i(v_i)=c$
cut the target conformally before taking the next square root.
For $j<i$, $G_j(0)$ is a critical point of $f^i$ and hence omitted by
$G_i$. In the other direction $|f^j G_i(0)|^2\ge\rho$ since
$f^{j+1}G_i(0)$ is earlier. This gives the [two-sided omission](MandelbrotArea/CuspHistory.lean).

If all encounters have $1-|v_i|\le10^{-50}$, take $b=10^{-25}$.
The total loss in $|h_i'(0)|$ is bounded by
$2048R\sum_i (1-|v_i|)^2\le2048R/100$. Thus [the pullback](MandelbrotArea/CuspDescent.lean)
retains derivative at least $512R$, and can keep any connected set
landing in $B(0,R)$. Landing there from $c$ at an earlier time would
require a central encounter. At a root of the last iterate the quarter
theorem gives the separation inequality.

A [deeper encounter](MandelbrotArea/CuspTrap.lean) forces $f^{i+1}$
to map $B(c,\rho/10^{103})$ into the closed disk of radius $(1024R)^2$
about $c$. The small multiplier must be established for the **actual**
period $k\le i+1$. At a periodic point $G_i(w)$ in the small disk,
the first $i+1-k$ steps are univalent on the chart. Their value at
coordinate zero is an earlier preimage. Reverse growth gives a lower
derivative estimate there at $w$. Dividing the estimate on the full
return by this lower estimate gives
[`Trap.periodic`](MandelbrotArea/CuspSlope.lean). The multiplier has
modulus at most $\epsilon$, a contradiction.

For applications to a moving preimage see [Branch transport](BranchTransport.md).
