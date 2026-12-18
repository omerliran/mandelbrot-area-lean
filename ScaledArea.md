# Areas at fixed multiples of an isolated period

Let $f_c(z)=z^2+c$, $M$ be the Mandelbrot set and $H$ its attracting
locus. Write $A_k$ for the area of parameters with an attracting cycle
of exact period $k$. For an attracting component $U$ let $a$ be its
center, $p$ its period and $J$ the **complex** derivative of the
multiplier at $a$. A window of radius $R$ means that $R>0$ and
$B(a,8R)$ contains no center of period at most $p$ other than $a$.
All limits below concern sequences of windows for which $R|J|\to\infty$.

## Two area limits

If $g_U$ is the inverse multiplier mapping on the unit disk, then
$$
  \sup_{|w|<1}|J(g_U(w)-a)-(w-w^2/2)|\longrightarrow0,\qquad
  |J|^2|U|\longrightarrow 3\pi/2.
$$
The proofs are [uniform](MandelbrotArea/ShapeCardioid.lean)
and [area_limit](MandelbrotArea/ShapeArea.lean). For every **fixed** $k$,
[the finite sum theorem](MandelbrotArea/ShapeSelectedArea.lean) gives
$$
 \boxed{\displaystyle
 \lim\frac{|J|^2}{4}\!\!\sum_{\substack{V\ \text{of period }pk\\
             |a_V-a|\,|J|\le8}}\!\! |V|= A_k .}
$$
The sum takes the entire area of each selected component.
In particular, the limit is $\pi/16$ for $k=2$.
For every fixed center $b$ of period $k$, there are centers $a_V$
of period $pk$ with $J(a_V-a)/2$ arbitrarily close to $b$ once the
isolation is sufficiently large. For doubling this says
$J(a_V-a)\to-2$. See [pattern and double_center](MandelbrotArea/ShapeCenters.lean).

The Lean namespace for these theorems is
`MandelbrotArea.Periods.Renorm.Visits.Punctures.Shape`.
The finite sum on the left is `mass U k`, with `selected U k`
defined in [ShapeSelection](MandelbrotArea/ShapeSelection.lean).

## A real sequence to which the limits apply

[ShapeSequence](MandelbrotArea/ShapeSequence.lean) proves that there is
a choice of real center for each $p\ge3$ with
$$
 R=\frac1{64\cdot5^{p-1}},\qquad R|J|\ge\frac{(5/4)^{p-1}}{96}.
$$
Take the largest real $t\in[-2,-5/3]$ for which $P_i(t)=f_t^i(t)$
is nonnegative for $1\le i\le n=p-1$. The set is closed, $-2$
qualifies and $-5/3$ fails at $i=2$. At least one constraint is
tight. It must be the last since $P_i=0$ forces $P_{i+1}=t<0$.
At this center $a$, $|P_i(a)|\ge5/4$ for $0\le i<n$.
For $D_i(t)=(f_t^i)'(t)$, induction gives
$|D_n(a)|\ge(5/2)^n$, $3|P_n'(a)|\ge(5/2)^n+2$ and hence the
claim about $J=2D_n(a)P_n'(a)$. For $x\in B(a,8R)$ the two-sided
estimate
$$
 |x-a|\le |P_i(x)-P_i(a)|\le 2\cdot5^i |x-a| \qquad(0\le i\le n)
$$
proves uniqueness at period $p$ and excludes all shorter periods.
See [ShapeReal](MandelbrotArea/ShapeReal.lean),
[ShapeExpansion](MandelbrotArea/ShapeExpansion.lean)
and [ShapeOrbitGap](MandelbrotArea/ShapeOrbitGap.lean).

## Scaled return maps

Put $s=J(x-a)/2$, $D=D_{p-1}(x)$, $y=Dz$ and $Q_s(y)=y^2+s$.
[ShapeModel](MandelbrotArea/ShapeModel.lean) proves, uniformly on any
fixed bounded disks in $s$ and $y$,
$$
 D_p(x)=2s+o(1),\qquad D f_x^p(z)=Q_s(y)+o(1),\qquad
 (f_x^p)'(z)=2y+o(1).
$$
The proof first removes the simple zero of $D_p$ at $a$.
[ShapeFloor](MandelbrotArea/ShapeFloor.lean) gives a universal
positive lower bound for $R|D_p(x)/(x-a)|$ on $B(a,R)$,
including the removable value. Holomorphic logarithms and Schwarz
estimates give [linearization](MandelbrotArea/ShapeLinear.lean).
The [return gap theorem](ReturnGaps.md) forces
$|P_i(a)D_{p-1}(a)|$ to grow uniformly for $i<p-1$. The reverse
logarithmic comparison in [ShapeClearance](MandelbrotArea/ShapeClearance.lean)
transfers this growth to $B(a,R/4)$. A univalent inverse for
$f_x^{p-1}$ and [Taylor estimates](MandelbrotArea/ShapeQuadratic.lean)
give the two dynamical estimates.

For the inverse multiplier branch use the marked periodic point $z(w)$
with $z(0)=0$. While $|2s|\le5$ and $|y|\le1$, the equations
$y=y^2+s+o(1)$ and $w=2y+o(1)$ force both inequalities to be strict.
Connectedness therefore gives them throughout the multiplier disk.
The area limit needs control up to its boundary. If a holomorphic
map $F$ on the disk differs from $P(w)=w/2-w^2/4$ by at most
$\delta^2/64$, $0<\delta<1$, then
$$
 P(B(0,1-\delta))\subset F(B(0,1))\subset P(B(0,1+\delta)).
$$
Apply the minimum modulus principle to $F-P(w)$ for the inner
inclusion and use the product of distances to the two roots of
$P(t)=F(w)$ for the outer one. The image by $P$ of the intervening
annulus has area at most $16\pi\delta$ by the real Jacobian bound.
See [ShapeInside](MandelbrotArea/ShapeInside.lean),
[ShapeOutside](MandelbrotArea/ShapeOutside.lean)
and [ShapeShell](MandelbrotArea/ShapeShell.lean).

## Tracking the exact periods

In the $s$ plane define
$$
 K_U=\{ s: |s|\le4,\ |D f_x^{pj}(0)|\le4\text{ for every }j\ge0\},
 \qquad x=a+2s/J .
$$
Here $D$ is evaluated at $x$. Write $S_{U,k}$ for those points in
$K_U$ with $x$ in the exact period $pk$ attracting locus and $T_U$
for all points of $K_U$ with $x\in H$.

* For sufficiently large isolation, [ShapeDomain](MandelbrotArea/ShapeDomain.lean)
  gives $x\in M$, $|s|\le13/4$ and all scaled returns at most three in
  modulus. Within the interior of $M$, the functions $D f_x^{pj}(0)$
  are locally bounded uniformly in $j$, by the escape-radius bound.
  Schwarz estimates and the spare unit of radius make membership both
  open and closed there. Hence [whole_component](MandelbrotArea/ShapeWhole.lean)
  takes each attracting component in full or misses it entirely.
  Intermediate times $0<i<p$ take a bounded rescaled point outside
  the working disk by [ShapeAvoid](MandelbrotArea/ShapeAvoid.lean).
  At a center this forces the period to be a multiple of $p$, so
  $T_U$ is the disjoint union of the $S_{U,k}$.
* For every fixed $k$, the first $k$ scaled returns converge uniformly
  to the iterates of $Q_s$ on compact sets. [ShapeExclude](MandelbrotArea/ShapeExclude.lean)
  checks all intermediate times. If $s$ has an attracting cycle of
  exact period $k$, choose a small trapping disk about one cycle point
  and a finite critical segment entering the disk. The estimates
  preserve the trap, the entrance, and the absence of shorter periods.
  [ShapeTransfer](MandelbrotArea/ShapeTransfer.lean) proves eventual
  membership of $s$ in $S_{U,k}$.
* Conversely, a point in $S_{U,k}$ has a phase of its attracting
  cycle in the scaled disk. The derivative of the $k$th return also
  converges there by Cauchy estimates. If $Q_s^k$ has neither an
  attracting nor a neutral fixed point, then
  $\max\{|Q_s^k(y)-y|, |(Q_s^k)'(y)|-1\}$ has a strictly positive
  minimum on the closed disk. [ShapeReverse](MandelbrotArea/ShapeReverse.lean)
  excludes membership eventually. An attracting cycle of a proper
  divisor is already handled by forward transfer and disjointness.
  The [neutral set has area zero](MandelbrotArea/Neutral.lean).
  Thus [dominated convergence](MandelbrotArea/ShapeLayerLimit.lean)
  gives $|S_{U,k}|\to A_k$.
* If a center of period $pk$ has $|s|\le4$, its $k$th scaled return
  is zero. The first $k$ iterates of $Q_s$ therefore stay within
  radius three for large isolation, since after crossing that radius
  they could never return close to zero. Transfer back and use periodicity
  to obtain all the inequalities defining $K_U$. This proves the
  finite distance test for each fixed $k$.

## What this gives for the unweighted sum

Put $B(z)=\sum_{k\ge1}2 A_k z^k/(1+z^k)$ and
$R(w)=\lim_{r\uparrow1}(1-r)B(rw)$ on the unit circle.
[ShapeRadial](MandelbrotArea/ShapeRadial.lean) proves uniform
convergence there,
$$
 -2\sum_{k\ge1:\ w^k=-1}\frac{|S_{U,k}|}{k}\ \longrightarrow R(w).
$$
The total of all $|S_{U,k}|$ is at most $16\pi$. Thus the uniform
error beyond a cutoff $K\ge1$ is at most $64\pi/K$, using the
same bound on the original areas. See [ShapeWeightLimit](MandelbrotArea/ShapeWeightLimit.lean).
The unweighted sum satisfies the exact identity
$$
 \sum_{|w|=1}R(w)=-2\sum_{k\ge1}\lim_U
       \frac{|J|^2}{4}
       \sum_{\substack{V\ \text{of period }pk\\ |a_V-a|\,|J|\le8}} |V|.
$$
A single period has $k$ roots of minus one,
which cancel its $1/k$ factor on summation. The distance test above
was proved for each fixed $k$.

Using the full bounded-return test, the [all-period argument](Perturbation.md)
proves the stronger conclusions
$$
 \sum_{|w|=1}\big|R_U(w)-R(w)\big|\to0,\qquad
 |T_U\triangle H|\to0,\qquad
 \sum_{|w|=1}R(w)=\lim_U -2|T_U|.
$$
Here $R_U$ is the weighted expression on the left of the uniform
convergence statement. These formulas still require a limit.
[ShapeExcess](MandelbrotArea/ShapeExcess.lean) also proves
$|K_U\setminus M|\to0$. For the [coverage question](Towers.md),
membership in $K_U$ implies $|J||x-a|\le8$. The existence of enough
such regions capturing an arbitrary infinitely renormalizable
parameter has not been proved.
