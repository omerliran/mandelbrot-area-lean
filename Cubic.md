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

## A local cubic bound in units of the first return time

Let $X_j=f_c^j(0)$ and $p>0$. Suppose there are no attracting cycles
of period at most $p$. If $|X_j|\ge16|X_p|$ for $0<j<m$, then
[LocalCubic.returns](MandelbrotArea/LocalCubicReturn.lean) gives
$$
 \boxed{ \displaystyle |D_p|\ \ge\ \frac1{4096}\left(\frac{m}{p}\right)^3 .}
$$
One may take $m$ to be the least positive $j$ with $|X_j|<16|X_p|$.
For example, a derivative below $1/(4096q^3)$ forces a return at a time
strictly below $p/q$ within the **same** factor 16 for every integer $q>0$.
The radius factor and the denominator are absolute. The result applies
to complex parameters outside $M$ as well.

### How the induction stays local

Write $d_i=|P_i-c|=|X_i|^2$ and $a_i=|D_i|$. Fix $R>0$ and
$m\ge1$ with $d_i\ge256R$ for $0<i<m$. Put $x_i=m/i$ for $i>0$.
The [induction](MandelbrotArea/LocalCubicDescent.lean) proves
$$
 i\ge m,\qquad (1+32a_i)d_i\le (1+x_i)R
 \quad\Longrightarrow\quad x_i^3\le4096a_i.
$$
A failure with $d_p\le R$ would satisfy the premise because
$32a_p<x_p^3/128\le x_p$. Use $R=|X_p|^2$.

At the first [failure](MandelbrotArea/LocalCubicFailure.lean) $n$,
choose $k<n$ minimizing $r=|P_k-P_n|$.
[The segment estimate](MandelbrotArea/LocalCubicNeighbor.lean) at $k$
and at zero gives
$$
 a_k\le8a_n,\qquad d_k\le2d_n,\qquad r\le8a_n d_n .
$$
Hence $k>0$ and $k\ge m$. If $2a_k\le a_n$ then
$(1+32a_k)d_k\le(1+32a_n)d_n$, contradicting the earlier bound.
So $a_n<2a_k$. Write $h=n-k$. The derivative of $f^{h-1}$ at $P_k$
has modulus at most $1/|X_n|$, and the image is $X_n$.
A [pullback comparison](MandelbrotArea/RescaleRise.lean) with radius
$9|X_n|$ gives $0<j\le h$ with $d_j\le100d_n<256R$. Thus $h\ge m$.

Now $x_k-x_n\ge x_n^3$. This pays for the change in the left side
of the induction premise since
$$(1+32a_k)d_k\le d_n+1040a_nR\le(1+x_k)R.$$
With $b=h/n$ the [first comparison](MandelbrotArea/LocalCubicScale.lean)
gives $a_n<(1-b)^3a_k$ and $b\le1/2$.

Choose $i<h$ minimizing $s=|P_i-P_n|$ on the shorter prefix.
If $16s\le x_h^3 R$, the [second comparison](MandelbrotArea/LocalCubicSecond.lean)
gives $x_h^3\le4096a_i$. Indeed a smaller derivative would force
$i>0$, $d_i\le3R$, $i\ge m$, and the induction premise at $i$
because $x_n\le x_h/2$. Thus $a_n<b^3 a_i$ and (1) implies
$r<4(s+r)b^3$. When $16s>x_h^3 R$ this radius inequality follows
directly from $r\le16a_nR$ and $x_n=bx_h$. Applying (1) at $k$
with radius $s$ gives the other half of the original cubic contradiction.

### Consequences at both ends of the orbit

At a nonattracting parameter, [LocalCubic.retained](MandelbrotArea/LocalCubicWindow.lean)
gives an earlier or equal time $j+1$ with a fixed positive derivative
floor and $|P_j|\le C|P_n|$ for an absolute $C$, where $p=n+1$ and
$$
       ((j+1)/p)^3\le4096|D_p|.
$$
At a [shielded](RimReturn.md#a-fixed-gain-at-a-shielded-time-suffices)
return, a short initial visit forces many final visits. Fix an integer
$N>0$. If $4096N^3 |D_p|<1$, then
[LocalCubic.weak](MandelbrotArea/LocalCubicAbundance.lean) gives $N$
indices $i<n$ with $|P_i|\le T|P_n|$ and $n-i\le Nm$, where $m$
is the first time in the factor-16 disk. Here $T$ depends on $N$ and
the shielding constant. All successive gaps including the last one
are at most $m$. [LocalCubic.repeated](MandelbrotArea/LocalCubicTail.lean)
iterates the one-period estimate at successively earlier visits.
The theorem `gains` gives the analogous conclusion in any fixed final
fraction for the cumulative improvements discussed in [RimReturn](RimReturn.md#a-short-part-of-the-orbit-controls-all-fixed-multiples)
if coverage fails. These estimates allow the radius factor to increase
with the requested count.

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
