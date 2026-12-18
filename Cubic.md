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
