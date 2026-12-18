# A return, its predecessor and the coverage inequality

Put $f(z)=z^2+c$, $X_j=f^j(0)$, $r_j=|X_j|$ and $D_j=|(f^j)'(c)|$,
so $D_0=1$. Throughout, $c$ satisfies [infinite renormalizability](HighPeriods.md).
The namespace is `MandelbrotArea.Periods.Ramified.Landing`.
The Lean statements apply to complex parameters.

## Two alternatives if coverage fails

Call a preimage $f^n(z)=0$, $n>0$, admissible with bound $A$ if
$$
 |(f^n)'(z)|\le A,\qquad |z|\le12|f^i(z)|\quad(0\le i<n).
$$
`Supply c A` asks for such preimages with $|z|$ arbitrarily small.

[Factor.twelve](MandelbrotArea/RimReturnGapFactorUniform.lean)
gives one **absolute** $A>0$ such that `Supply c A` holds for
every parameter under consideration. In fact, [the construction](RimReturn.md#arbitrarily-prescribed-comparison-factor)
works with any prescribed comparison factor $B>1$ and a bound $A(B)$.

If the [coverage inequality](Towers.md) fails at $c$,
[Factor.synchronized](MandelbrotArea/RimReturnGapFactorUniform.lean)
therefore forces the **first** possibility of the original
[alternative](MandelbrotArea/LandingCases.lean).

* **Synchronized radii and nearby centers.** For some $A>0$, every
  $N\in\mathbb N$ and $\epsilon>0$, there are arbitrarily small
  admissible preimages of depths $n>N$ with both of the following
  properties. The radii $\rho_j$ of holomorphic continuation in the
  parameter, starting at the point $f^j(z)$ and solving the remaining
  $n-j$ steps, satisfy $\rho_0\le\rho_j\le(1+\epsilon)\rho_0$ for
  every $0\le j\le N$. A [first obstruction](Ramified.md) at a center
  $a$ has a rival center $b$ with $|a-b|<\epsilon |a-c|$. Both periods
  $p_a,p_b$ and both scores exceed $N$, with either $p_b+N<p_a$ or
  $p_b=2p_a$ and $2p_a+N<n$.

The second possibility concerned a special two-sided orbit derived
under failure of supply. The supply theorem removes this case.
It remains to rule out the simultaneous radius and center conditions,
or deduce coverage by another method. The conditional estimates
below record the earlier route and its auxiliary lemmas.

## Estimates when supply fails

Set $L=2\cdot10^{60}$. For every $q>0$ take
$$ k=\max\{i<q:r_i\le Lr_q\}. $$
The set is nonempty since $r_0=0$. The
[unconditional bridge](MandelbrotArea/LandingBridge.lean) gives
$$
 D_q/D_k\ge 10^{-120},\qquad
 \exists z,\quad |z|\le3Lr_q,\quad f^{q-k}(z)=0,
 \quad |(f^{q-k})'(z)|\le12L D_q/D_k.
$$
Here $|z|\le12|f^i(z)|$ for $0\le i<q-k$.
Consequently **bounded quotients $D_q/D_k$ at arbitrarily small
returns imply supply**. Even without such a sequence,
[`all_passages`](MandelbrotArea/LandingFailure.lean) gives both parameter
conditions above for each sufficiently small return with a prescribed
upper bound on this quotient, if coverage fails.

Suppose there is no supply. For every $A\ge1$ and all sufficiently small
$r_q$ we must have $D_q>A D_k$. Choose $A\ge L^p$ for $p\in\mathbb N$.
If $D_q\le A$ then $k>0$ and $r_k^p D_k<r_q^p D_q$.
[Iterate backwards](MandelbrotArea/LandingDescent.lean) until first
reaching a radius at least $r$, where $r$ is any sufficiently small
fixed threshold above $r_q$. The resulting $j<q$ satisfies
$$ r\le r_j<Lr,\qquad r_j^p D_j<r_q^p D_q. $$
This has three consequences.

1. [`alternative`](MandelbrotArea/LandingAnnulus.lean) shows that
   $D_j$ gets arbitrarily close to zero on every such annulus, at
   arbitrarily late indices. Use $p=1$, $A$ at least the absolute
   [return bound](Packing.md), and take $r_q$ arbitrarily small.
   In particular a positive lower bound on $D_j$ on each of a sequence
   of these annuli tending to zero implies supply. The lower bounds
   can depend on the annulus.
2. The [cubic bound](Cubic.md) gives, for fixed $K,p$, a $C>0$ such that
   $(q+1)^3r_q^pD_q\ge C$ whenever $q>0$ and $D_q\le K$.
   [`rate`](MandelbrotArea/LandingRate.lean) applies this with exponent
   $6p$ to obtain $(q+1)r_q^p\to\infty$ along these times.
   Thus a bounded subsequence of $(q+1)r_q^p$ with $D_q$ bounded implies supply.
3. For each [level](MandelbrotArea/Renormalizations.lean) of period $q$,
   put $R=\max_{z\in K_q}|z|$. The level return estimate gives an
   $i$ with $1\le i\le q$, $r_i<2048R$ and $D_i$ absolutely bounded.
   This yields $q^3R^p\ge C'$ uniformly over all levels, for each $p$.
   [`level_rate`](MandelbrotArea/LandingLevels.lean) gives
   $qR^p\to\infty$, using exponent $4p$. Hence **one fixed $p$ with
   $qR^p$ bounded at unbounded periods suffices for supply**.

## The orbit and its distances to other labels

[`flat`](MandelbrotArea/LandingFlat.lean) and
[`Flat.product`](MandelbrotArea/LandingOrbit.lean) give a two-sided
orbit $Y_j$, $j\in\mathbb Z$, of distinct nonzero points in the closure
of the critical orbit and weights $w_j$ such that
$$
 0<w_j\le w_0=1,\qquad
 Y_{j+1}=f(Y_j),\qquad
 w_j=2|Y_{j+1}|w_{j+1}=|(f^n)'(Y_{j+1})|w_{j+n}.
$$
For each $p\in\mathbb N$ some $r>0$ satisfies
$r^p w_j\le |Y_j|^p$ **for all** $j\in\mathbb Z$.
In particular the point $x=Y_1$ lies at positive distance at most
$1/4$ from $c$, $|x|\ge1/2$, and
$$ |(f^n)'(x)|\ge1,\qquad |(f^n)'(Y_{1-n})|\le1\quad(n\ge0). $$

Here is a consequence for any [level](HighPeriods.md) of period $q$.
Take $R$ with $|X_{kq}|\le R$ for all $k\ge0$. This only requires a
bound on the actual returns at multiples of $q$. Fix any $j\in\mathbb Z$,
$p\in\mathbb N$ and $\epsilon>0$. For every sufficiently small such $R$,
[`Flat.rapid`](MandelbrotArea/LandingCrowding.lean) gives $0\le i<n<q$
with
$$
 |X_{i+1}-Y_{j+1}|<\epsilon R^p,\qquad
 X_{i+1}\in K_{q,(i+1)\bmod q},\qquad
 Y_{j+1}\in K_{q,(n+1)\bmod q}\setminus K_{q,(i+1)\bmod q}.
$$
The point $x$ above is independent of all the thresholds.
[`of_clearance`](MandelbrotArea/LandingPoint.lean) therefore gives
another sufficient test for supply involving only individual points
with the stated forward bounds.

### Proof

* For $u>1$, [minimize](MandelbrotArea/LandingMinimum.lean)
  $u^iD_i$ over $i\ge0$. The cubic bound guarantees attainment.
  Choose $u\to1$ from above with minimum $M\to0$, possible by the
  annular conclusion. Minimizing indices $m$ tend to infinity.
  With $W_i=M/(u^i D_i)$, one has $W_m=1$, $0<W_i\le1$ and
  $W_i=2u r_{i+1}W_{i+1}$. The backward descent gives
  [`Minimum.decay`](MandelbrotArea/LandingWeights.lean)
  $$ r^pW_i\le r_i^p+r^pM. $$
  When $u^iD_i\ge1$, the last term suffices. Otherwise, if $r_i<r$,
  apply descent and use minimality of $M$ at the earlier index.
* [Compactness](MandelbrotArea/LandingWindow.lean) at every integer
  offset from $m$ gives the simultaneous limits of $X_{m+j}$ and
  $W_{m+j}$. The recurrence propagates positivity forwards from $w_0$.
  The power bound at $p=1$ makes a point with positive weight nonzero,
  so positivity also propagates backwards. The postcritical closure
  has no periodic points.
* For every $n>0$, some $i<n$ has
  $|X_{i+1}-Y_{j+1}|\,w_j<9w_{j-n}$. Otherwise the disk at $Y_{j+1}$
  with radius $9w_{j-n}/w_j$ admits the inverse of $f^n$ through
  $Y_{j-n+1}$. On normalizing the source to the unit disk its derivative
  has modulus nine. The quarter theorem puts zero in the image,
  contradicting omission of the first $n$ critical values.
  See [`Flat.near`](MandelbrotArea/LandingProximity.lean).
* For $R<|Y_j|$, the [label partition](MandelbrotArea/LandingPhase.lean)
  supplies a previous central visit $Y_{j-n}$ with $0<n<q$. By
  [closure and uniqueness of labels](MandelbrotArea/LandingCentral.lean)
  it has modulus at most $R$. Apply the power estimate with exponent
  $p+1$ and use the preceding inequality.

## The bridge estimate

Let $m=q-k-1$, $R=2r_q$, $H=10^{60}$ and $x=X_k$.
The [passage construction](MandelbrotArea/LandingPassage.lean) gives
univalent charts $f^m\circ g=h$ with $h(0)=0$,
$256R\le |h'(0)|\le1024R$ and $g(v)=f(x)$ at $|v|\le1/64$.
It uses [backward distortion](Backward.md) along the segment outside
$B(0,HR)$. Every $f^i(g(0))$ for $i<m$ has modulus at least $HR/4$.
Choose $z$ with $f(z)=g(0)$. The chart omits a point within
$(2048R)^2$ of $c$, since otherwise there would be an attracting
trapping disk. This gives the [size bounds](MandelbrotArea/LandingSize.lean)
$|z|\le3HR$ and $|g'(0)|\le20(HR)^2$.
With $F=|(f^m)'(f(x))|$,
[distortion](MandelbrotArea/LandingSlope.lean) gives
$64R\le F|g'(0)|$ and $|(f^m)'(g(0))|\le4F$.
The [chain rule](MandelbrotArea/LandingPrevious.lean) identifies
$RF=D_q/D_k$, yielding both inequalities of the bridge.
