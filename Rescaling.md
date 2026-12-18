# What a cluster of equal-period centers forces at the original parameter

Let $f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=(f^i)'(c)$ and $E_i=|D_{i+1}|$.
Write $d_n$ for the distance from $c$ to the closest center of period at most $n+1$,
$g_n=d_{n-1}/d_n-1$ for $n>0$ and $g_0=0$. Put

$$
\rho_n=\min\{|x-c|:f^j(x)=0,\ 0\le j\le n\}.
$$

The namespace is `MandelbrotArea.Periods.Renorm.Visits.Rescaling`.
The [coverage inequality](Towers.md) is `Ample c`.
The formulas below apply to complex parameters.

## A test involving just the critical orbit and the gains

[product_coverage](MandelbrotArea/RescaleProduct.lean) proves coverage
for an [infinitely renormalizable](HighPeriods.md) $c$ under two hypotheses.

* For fixed $\delta,A>0$ there are arbitrarily late $n$ with $E_n\le A$ and $g_n\ge\delta$.
* For fixed $R,T>0$ and all sufficiently late $q$ with $|P_q|<R$,
  $$
  |D_q|\min_{i<q}|P_i|\le T .
  $$

The two tests are at different indices. [Uniform returns](Packing.md) supply
the derivative bound at arbitrarily late times. The gain at those times
and the product bound at all late small returns remain open.

More precisely, with the first hypothesis and failure of coverage,
for every $R,T,\epsilon>0$ there are arbitrarily late $q$ with
$$
 |P_q|<R,\qquad |D_q|\min_{i<q}|P_i|>T.
$$
At each selected index, either $E_q>T$ or both $g_q<\epsilon$ and
small comparable preimages with bounded derivative are available in
the sense of [FullPull](FullPull.md). See `products` and `fast`.

## A chain of transitions in one dynamical plane

[forced](MandelbrotArea/RescaleActual.lean) gives the following stronger
statement. Fix $\delta>0$. There is $K\ge1$ such that, if $c\in M$ has
no attracting cycle and fails coverage, then for each $A>0$, $B\ge144$
and natural $k$, **every sufficiently late** $n$ with
$E_n\le A$ and $g_n\ge\delta$ has a [trace](MandelbrotArea/RescaleTrace.lean).

A trace is a point $w$ and times $n>T_0>T_1>\cdots>T_k\ge0$.
One has $|w-c|\le K\rho_n$ and $|f^i(w)|\le 10^4$ for $i<n$.
For adjacent times $i=T_{m+1}<j=T_m$ put $q=j-i-1$ and $d=|f^i(w)|^2$.
Each [transition](MandelbrotArea/RescaleJump.lean) satisfies all of the following.

* $Bd<144 |f^j(w)|^2$ and $B|P_q|\le6|f^j(w)|$.
* $Y=f^q$ is univalent on $B(c,Bd)$ and has a zero $y$ with $B|y-c|<d$.
* For $i+1+\ell<n$, the map $f^\ell$ has no zero in the closed annulus
  $d/B\le |z-c|\le Bd$.

For consecutive transitions $i<j<l$ the time gaps satisfy $l-j\le j-i$.
If the inequality is strict, $B^3 |f^i(w)|^2\le4608|f^l(w)|^2$.
For the weak inequality use the larger disk at the next transition.
An iterate of order greater than $q$ has derivative zero at $y$
and so cannot be univalent on that disk.

### Derivatives at one transition

[RescaleGain](MandelbrotArea/RescaleGain.lean) and
[RescaleEarlier](MandelbrotArea/RescaleEarlier.lean) prove
$$
 B<16d|D_q|^2,\qquad Bd\le128 |P_h|^2\quad(h<q).
$$
The first estimate uses a trapping disk centered at zero if the bound
fails. The second uses univalence and the absence of earlier zeros
on the disk, together with another trapping test.
Combining them gives [separation and deep](MandelbrotArea/RescaleClearance.lean),
$$
 B<46|P_h||D_q|,\qquad B|P_q|\le 23 E_q |P_h| \quad(h<q).
$$

There is a [central preimage](MandelbrotArea/RescaleRoot.lean)
$z$ with $z^2=y-c$ and $f^{q+1}(z)=0$. Its intermediate orbit satisfies
$$
 B|z|^2<d,\qquad Bd\le |f^h(z)|^2\quad(1\le h\le q).
$$
Otherwise $f^{h+1}(z)$ would be an earlier zero in the disk of
univalence. Writing $\Lambda=|(f^{q+1})'(z)|$, [comparison](MandelbrotArea/RescaleCompare.lean)
gives $\Lambda^2\le32 E_q$ and $E_q\le2\Lambda^2$.
Here the quarter theorem gives $|z|^2 |D_q|\le4|P_q|$,
and distortion controls the derivatives of $Y$ at $c$ and $y$ in both directions.

Now $B|P_q|\le60000$. Since $P_q\ne0$ at every fixed $q$,
taking $B$ arbitrarily large forces late returns. If $E_q\le T$
along such transitions, then $z$ gives the small comparable preimages.
At the same time $q$ is a deep return. The [earlier deep return test](MandelbrotArea/ContactCoverageTest.lean)
forces $g_q<\epsilon$ once $B$ is sufficiently large.
[RescaleLimit](MandelbrotArea/RescaleLimit.lean) makes both assertions uniform.

## Proof of the chain

1. Suppose the iterates of orders less than $n$ do not vanish on $B(x,r)$,
   yet $f^n$ fails to be injective on $B(x,r/C)$, where
   $L=3^k(2\log B+16\pi)$ and $C=10^8\cdot16\cdot48L^2$.
   [RescalePeak](MandelbrotArea/RescalePeak.lean) maximizes distance
   to a disk boundary times the largest earlier logarithmic derivative.
   Center at the maximizing $w$ and scale by the reciprocal $v$ of
   the largest logarithmic derivative modulus. The [window](MandelbrotArea/RescaleWindow.lean)
   on $|z|<L$ has simultaneous logarithms
   $$
   f^i(w+vz)=f^i(w)\exp L_i(z),\qquad L_i(0)=0,\qquad
   |L_i'(z)-L_i'(0)|\le\eta=1/(16L).
   $$
   The slopes $\sigma_i=|L_i'(0)|$ have maximum one.

2. At a large enough slope $\sigma_j$, lift $L_j(z)=2\pi i$.
   The resulting collision comes from opposite values at an earlier
   iterate. [RescaleTurn](MandelbrotArea/RescaleTurn.lean) gives an
   $i<j$ with $\sigma_j\le 2\sigma_i+3\eta$.
   At the last such $i$, lift $L_i(z)=\pi i$. All later logarithms
   at this point are multiples of $2\pi i$. [RescaleStep](MandelbrotArea/RescaleStep.lean)
   proves $|2\sigma_i-\sigma_j|\le3\eta$ and $\sigma_h\le\eta$
   for $i<h<j$. [Descent](MandelbrotArea/RescalePattern.lean)
   repeats the step $k$ times from a slope of one.

3. Lifting half the logarithm of $(y-c)/f^i(w)^2$ reaches
   [the entire annulus](MandelbrotArea/RescaleAnnulus.lean) at time
   $i+1$. This proves omission of the indicated earlier zeros.
   On the outer circle the intervening iterates stay within one quarter
   of their respective base moduli of their base values. The
   [maximum principle](MandelbrotArea/RescaleBridge.lean) extends
   these inequalities through the disk. There are no opposite values
   there before step $q$, so $Y$ is univalent.
   The [chain rule](MandelbrotArea/RescaleRate.lean) gives
   $$
    2d|Y'(f^{i+1}(w))|\sigma_i=|f^j(w)|\sigma_j .
   $$
   The quarter theorem now puts a [zero of $Y$](MandelbrotArea/RescaleBranch.lean)
   inside the disk. Omission of the closed annulus places it in the
   central hole. [RescaleOrder](MandelbrotArea/RescaleOrder.lean)
   gives the growth and return estimates by distortion.

## From the dynamical disk to parameter space

The [center version](MandelbrotArea/RescaleSpacing.lean) uses the
[preimage separation estimate](Preimages.md) to produce a collision
at a center from a second nearby center of the same period.
[RescaleCoverage](MandelbrotArea/RescaleCoverage.lean) gives groups of
centers each satisfying this conclusion.

To work at $c$ itself, suppose $g_n\ge\delta$ and take the parameter
disk $B(c,(1+\delta)d_n)$. Earlier centers are excluded. Every
preimage of zero through depth $n$ moves holomorphically there.
For a branch $X$ of depth $n$ meeting the diagonal in the inner disk
of radius $(1+\delta/2)d_n$, [location](Contacts.md) gives
$|X(c)-c|\le K_0\rho_n$. For any earlier branch $Y$ the function
$(t-Y(t))/(X(t)-Y(t))$ omits zero. The number of preimages of one
in a smaller disk is bounded uniformly for each branch. Applying
the bounded-hit estimate to the reciprocal gives the
[additional separation](MandelbrotArea/RescaleBuffer.lean)
$$
 |c-Y(c)|\le C_0 |X(c)-Y(c)|.
$$
Thus $B(X(c),\rho_n/C_0)$ is free of all earlier zeros.
If two such points $X(c)$ are close enough to each other, apply the
chain construction in this disk. Otherwise [finite packing](MandelbrotArea/RescaleCount.lean)
bounds their number. A bound per branch on the number of contacts then
allows the [equal-period estimate](EqualPeriods.md). This proves
[trace_coverage](MandelbrotArea/RescaleActual.lean) and its contrapositive.

The argument does not bound the number of transitions independently
of $n$. In particular, having arbitrarily many finite chains does
not produce an infinite descending chain of natural numbers.

## Two ordered returns from a genuine root

[ordered](MandelbrotArea/RescaleOrdered.lean) sharpens the last part of
the trace. Given $\delta>0$ there is a $K\ge1$ with the following
property. Suppose $c\in M$ has no attracting cycle and fails coverage.
For any $A>0$, $B\ge10^5$ with $2K+1\le4B^4$, every sufficiently
late $n$ with $E_n\le A$ and $g_n\ge\delta$ has a point $w$ and
indices $i,j,\ell$ with
$$
 f^n(w)=0,\quad |w-c|\le K\rho_n,\quad q=j-i-1,\quad
 0<\ell<q<i,\qquad n=j+1+\ell.
$$
Set $s_h=|f^h(w)|^2$. The transition $i,j$
has all the properties above with $2B^2$ in place of $B$.
In addition,

* A [single zero](MandelbrotArea/RescaleIsolated.lean) $y$ of $f^q$
  accounts for **all** the zeros of $f^p$ in $B(c,2B^2s_i)$
  for $0\le p\le q+\ell$. Every other such zero has distance from
  $c$ greater than $4B^4|y-c|$.
* $f^\ell$ is univalent on $B(c,2B^2s_j)$ with zero
  $x=f^{j+1}(w)$ at distance exactly $s_j$. Earlier iterates have no
  zeros there. This forces $\ell<q$ since $y$ is closer.
* [The two critical returns](MandelbrotArea/RescaleShortReturn.lean)
  satisfy $B^2 |P_\ell|\le64$ and $4B^4 |P_q|\le64$.
  Both indices therefore tend to infinity as $B$ increases.

### The ratio of the lengths

[Two.ratio](MandelbrotArea/RescaleRatio.lean) gives for every $a\ge1$
and every integer $k\ge0$
$$
 E_\ell\le a,\qquad 4(81a)^{2^k}\le B^2
 \quad\Longrightarrow\quad
 q\ge (k+1)(\ell+1).
$$
In particular, bounded $E_\ell$ forces $(q+1)/(\ell+1)$ to
diverge as $B$ increases. The available bound on $E_n$ is at a
different index. This distinction matters for any attempt to use
return periods with bounded ratios.

Here is the argument. Put $r_0=1$ and $r_{m+1}=81a r_m^2$.
The [block estimates](MandelbrotArea/RescaleBlock.lean) give
$s_j|D_\ell|\le4|P_\ell|$ and $|P_\ell|^2\le a s_j$.
For $8r_m<2B^2$, univalent growth therefore gives
$$
 |f^\ell(z)|\le9r_m |P_\ell|\quad (|z-c|\le r_m s_j).
$$
One more step reaches the disk of radius $r_{m+1}s_j$ about $c$.
Since $81a r_m=(81a)^{2^m}$, [iterate this bound](MandelbrotArea/RescaleRun.lean)
up to $m=k$. If $q=m(\ell+1)+h$ with $m\le k$ and $0\le h\le\ell$,
apply the disk inclusion to $y$. When $h<\ell$ this produces a forbidden
earlier zero. When $h=\ell$, Cauchy's estimate on the original disk
gives $s_j|D_q|\le9r_m|P_\ell|$, contradicting
$2B^2<46|P_\ell||D_q|$.

### Keeping the center at a preimage of zero

[NearPair.centered](MandelbrotArea/RescaleSelect.lean) obtains a window
based at a genuine terminal zero. In an earlier zero-free disk $B(x,r)$,
select two distinct terminal zeros $w,z$ maximizing
$(r-|w-x|)/|w-z|$. A sufficiently close original pair makes this
ratio arbitrarily large. With $s=|w-z|$, all terminal zeros well
inside the selected disk are separated by at least $s/2$.

On disks of radius $Ts$ there are consequently $O(T^2)$ terminal zeros.
For $i<n$ the phase $f^i(u)/f^i(w)$ is nonzero and equals one
only at terminal zeros. The [bounded valence estimate](MandelbrotArea/RescaleValence.lean)
and [packing](MandelbrotArea/RescalePacking.lean) bound
$s|(f^i)'/f^i|$ by $O(T)$ on smaller concentric disks and by an
absolute constant at $w$. Each logarithmic derivative is nonzero.
Its [analytic square root](MandelbrotArea/RescaleSquare.lean) grows at
most as $\sqrt T$ in the scaled coordinate, so Schwarz's lemma makes
its variation arbitrarily small on fixed subdisks by increasing $T$.
If all logarithmic derivatives at $w$ were too small, the terminal
iterate would be injective at both marked points. The resulting
[window](MandelbrotArea/RescaleCentered.lean) has its peak slope
normalized to one.

The [cap estimate](MandelbrotArea/RescaleRimDisk.lean) controls the
intervening iterates using short arcs on an outer circle followed by
the maximum principle. The [final transition](MandelbrotArea/RescaleLast.lean)
and [terminal disk](MandelbrotArea/RescaleEndpoint.lean) then give
[Window.two](MandelbrotArea/RescaleTwo.lean).

## Transfer to the critical orbit

Fix a gain threshold $\delta>0$ and a derivative bound $A>0$. Throughout
this section suppose $c\in M$ has no attracting cycle and fails
`Ample`. The conclusions apply at **all sufficiently late** $n$ with
$g_n\ge\delta$ and $E_n\le A$. Whether there are arbitrarily late
such $n$ is still open in the infinitely renormalizable case.

[Transport](MandelbrotArea/RescaleTransfer.lean) compares the critical
orbit with the orbit of a nearby point $w$ supplied by rescaling.
For $i+1+q<n$, let $f^q(y)=0$. Set $s_i=|f^i(w)|^2$. Each of
$$
 |P_i|^2\le K|y-c|,\qquad |y-c|\le K|P_i|^2
$$
implies the corresponding inequality with $s_i$ replacing $|P_i|^2$
and a larger constant depending only on $K\ge1$ and $\delta$.
To see this, continue the preimage $y$ as $Y(t)$ in the parameter disk
free of earlier centers. For a continued terminal preimage $G(t)$
consider
$$
 \frac{f_t^i(G(t))^2}{Y(t)-t}.
$$
This omits zero and one. The same holds with $G(t)=t$. At a contact
the two expressions coincide. Use Schottky's theorem along the two
paths to and from the contact and once more in the dynamical plane.
The strict inequality $i+1+q<n$ is essential.

[Critical traces](MandelbrotArea/RescaleCritical.lean) of any prescribed
finite length now occur at the original critical value. At each
[transition](MandelbrotArea/RescaleRealized.lean) $i<j<n$, with
$q=j-i-1$, we have, for arbitrary fixed $K\ge144$,
$$
 K|P_i|^2<|P_j|^2,\quad K E_i\le E_j,\quad K|P_q|\le |P_j|.
$$
The map $f^q$ is univalent on $B(c,K|P_i|^2)$ with a zero inside
$B(c,|P_i|^2/K)$. The statement quantifies over $K$ and the length
before choosing the threshold on $n$.

For an infinitely renormalizable $c$, every fixed renormalization
period [divides](MandelbrotArea/RescaleDivides.lean) $n+1$ at these
times. Indeed, $P_j$ and $P_\ell$ in the terminal pair are close to
zero and hence have the central label. Their return times sum to
$n+1$. Consequently [sparse](MandelbrotArea/RescaleSparse.lean)
allows **at most one** gain of size $\delta$ or more in any fixed
length block starting at a sufficiently late time with $E_n\le A$.
The other derivatives in the block are bounded by repeated
multiplication by four.

## Two minima and a derivative test

Under the same hypotheses, fix $K\ge1$. In
[two_minima](MandelbrotArea/RescaleSuffix.lean), there are $i<j<n$
and $0<\ell<q<i$, where $q=j-i-1$ and $n=j+1+\ell$, such that
$$
 K|P_i|\le |P_m|\quad(i<m<n),\qquad
 K|P_j|\le |P_m|\quad(j<m<n).
$$
Both statements exclude the endpoint $n$. In addition
$10^{126} K^2 E_i\le E_j$.

For the intervening iterates, the key is [disk clearance](MandelbrotArea/RescaleFree.lean).
If the preimages of zero of depths below $q$ have distance at least
$10^{126}r^2$ from $c$, then $|f^h(x)|\ge r$ for $h<q$, $|x-c|\le r^2$.
Indeed, all earlier critical values have modulus at least $32r$ by
[the earlier preimage estimate](MandelbrotArea/CuspMultiplier.lean).
If $|f^h(x)|<r$, pull back a disk of radius $16r$ about that value.
Its image misses $c$. The quarter theorem bounds the slope of the
inverse in unit disk coordinates by $4r^2$. The inverse at zero now
produces a forbidden preimage within $2r^2$ of $c$.

There is some $m\le\ell$ with $3(m+1)<n+1$ satisfying
$$
 32K|P_i|\le |P_m|,\qquad
 |P_m-P_n|\,|D_i|\le 6|P_i|\,|D_n|.
$$
For this [comparison](MandelbrotArea/RescaleShadow.lean), univalent
growth across the first transition gives $|P_j|^2 E_i\le 3|P_i|^2 E_j$.
An inverse centered at $P_n$ through $P_{j+1}$ can be continued up
to distance $\min_{m\le\ell}|P_m-P_n|$. Its image misses $c$, so
the quarter theorem and the chain rule give the desired bound.

The [two derivative indices](MandelbrotArea/RescaleSplit.lean)
give different conclusions.

* If $|D_n|\le C|D_h|$ for all $h\le n$, then
  $K|P_m-P_n|\le C|P_m|$. Uniform relative separation from the first
  third at arbitrarily late such gains suffices for coverage.
* If $E_n\le C|D_h|$ for all $h\le n+1$, then either
  $K|P_n|\le C|P_i|$ or both $16K|P_i|\le |P_n|$ and
  $K|P_m-P_n|\le C|P_i|$.

The [frequent record theorem](MandelbrotArea/CubicRecord.lean)
supplies records at arbitrarily late indices. Establishing the gain
at the required indices and excluding the permitted close approaches
remain separate problems.

## What happens at a derivative record

Write `Low c A n` for $|D_n|\le A|D_i|$ at all $i\le n$.
At any $c\in E$ where coverage fails, [quiet](MandelbrotArea/RescaleQuiet.lean)
proves, for each fixed $A\ge1$ and $m$,
$$
 \max_{0\le h\le m}g_{n+h}\longrightarrow0
 \qquad\text{along }\mathrm{Low}(c,A,n).
$$
In particular, `block_coverage` only needs an arbitrarily late gain
bounded below somewhere in these blocks.

Here is the argument. With $w,j,\ell,B$ from the preimage construction,
put $s=|f^j(w)|^2$ and $d=\max(s,|P_j|^2)$. The
[transport estimate](MandelbrotArea/RescaleAccelerate.lean) excludes
all preimages of zero of depth below $\ell$ in $B(c,10^{10}d)$.
For $F=f^\ell$ the [logarithmic estimate](MandelbrotArea/RescaleLog.lean)
then gives
$$
 d|D_\ell|^3\le 10^{10}|F'(P_{j+1})|^2.
$$
This uses a bound for $F'$ on the larger disk and Harnack's inequality
for the logarithm of its reciprocal times a constant. Combining this
with $1<32s|D_\ell|^2$ and $B<10^6|D_\ell|$ gives
$B<10^{18}|F'(P_{j+1})|^2$. Thus
[acceleration](MandelbrotArea/RescaleRecord.lean) gives $K E_j<|D_n|$
for arbitrarily large fixed $K$ by taking the threshold on $n$ large.
Since $E_i\le E_j$ and $j-i$ also becomes arbitrarily large,
there is a much smaller derivative at least $m+1$ steps earlier.
The factor of four bound per step now proves the block assertion.

At the shifted index `Low c A (n+1)` the second alternative in the
preceding section can be discarded. Specifically,
[TwoMinima.deep](MandelbrotArea/RescaleFall.lean) gives
$$
 K|P_n|< A|P_i|\qquad (K\ge1,\ K^2\ge1536 A).
$$
To see how the earlier comparison improves, take
$r=8|P_j|^2 |(f^\ell)'(P_{j+1})|$.
A [pullback](MandelbrotArea/RescaleBlocker.lean) about $P_n$ must meet
$c$ at some depth $m\le\ell$. The marked point of this pullback is
outside $B(c,K^2 |P_i|^2)$. Crossing this circle in a disk of univalence
gives [three bounds](MandelbrotArea/RescaleObstruction.lean)
$$
 |P_m-P_n|<r,\qquad K^2|P_i|^2|D_m|<8r,\qquad
 rE_i\le24|P_i|^2|D_n|.
$$
The [copy of the first segment](MandelbrotArea/RescaleCopy.lean)
satisfies $E_{i+1+m}\le4E_i E_m$. Applying the shifted record bound
there gives $K^2|P_n|<768A|P_m|$. Thus $2|P_n|<|P_m|<2r$,
and $32K|P_i|\le |P_m|$ supplies the claimed depth.

## Counting visits in the last half

For every $\delta>0$ and nonnegative integer $b$ there is $K>1$ such that
if $c\notin H$, $A>0$ and coverage fails, every sufficiently late
$n$ with $E_n\le A$ and $g_n\ge\delta$ satisfies
$$
 \#\{ i:\lfloor n/2\rfloor\le i<n,\ |P_i|<K|P_n|\}>b.
$$
[final_visits and final_visits_coverage](MandelbrotArea/RescaleHalfMany.lean)
give the count and the corresponding coverage criterion. The constant
$K$ depends on $b$ and $\delta$. The estimate allows the number of visits
to stay bounded at each fixed radius factor.

Starting from more than $2b$ distinct pullback encounters, either more
than $b$ of the times are already in the second half or more than $b$
of their reflections $n-1-i$ are there. A single reflected time
[forces a visit](MandelbrotArea/RescaleAcross.lean) between it and
the endpoint. To count distinct visits, take the last one and
[shorten the pullback](MandelbrotArea/RescaleReduce.lean) for each earlier
reflected time. [First entry](MandelbrotArea/RescaleEntry.lean) controls
the new radius. [Induction](MandelbrotArea/RescaleVisits.lean) keeps
each previously selected endpoint out of the new count.
At shifted records the [encounter times](MandelbrotArea/RescaleMiddle.lean)
themselves can be placed in $[n-i,i)$, where $i$ is the earlier of
the two minima.

It remains to force sufficient gains and control the corresponding
returns from infinite renormalizability alone.

## Propagation of derivative bounds

The following results in `Rescaling.Growth` concern entire maps on
complex disks. They provide a way to compare the derivatives at a
critical value and a nearby moving preimage.

**Local estimate.** Let $A\ge e^{10}$, $b,R>0$. Assume
$|f(a)|\le Ab$, $R|f'(a)|\le Ab$, and
$$
 b^2\le A R |f'(z)|(b+|f(z)|)\quad (|z-a|\le R).
$$
Then [extend](MandelbrotArea/RescaleLocalBound.lean) gives
$$
 |f(x)|\le 3A^2 b,\qquad R |f'(x)|\le 3A^2 b
 \quad (|x-a|\le e^{-1024}R).
$$
The fraction of the radius is independent of $A$.
[connected](MandelbrotArea/RescaleConnected.lean) iterates this on any
bounded set whose points can be joined by steps of the indicated size.
The lower bound must hold on each disk. The number of iterations can
be bounded by a [packing number](MandelbrotArea/RescalePropagate.lean).

Here is a proof of the local assertion. Rescale to
$F(z)=f(a+Rz)/(A^2 b)$ and put $L=\log A$. Then $|F(0)|\le1$,
$|F'(0)|\le e^{-L}$ and $|F'|(1+|F|)\ge e^{-5L}$.
If $|F'|$ reaches $2$ within $r=e^{-1024}$, the maximum principle
gives a [point of large derivative](MandelbrotArea/RescaleProjection.lean)
at each larger radius. Moving Chebyshev nodes to those points gives
a [polynomial](MandelbrotArea/RescaleObstacle.lean) $Q$ of degree $n>0$
with $|Q(0)|\le(6r)^n$. On $S=\{|z|\le1,\ |F'(z)|\le1\}$ we have
$|Q|\ge(r/4)^n$, improved to $2^{-n}$ on $|z|=1$.

Consider the maximum on $S$ of
$$
 -\log |F'|-\frac{L}{64n}\log|Q|+|z|^2-|F(z)|^2.
$$
[Local analytic logarithms](MandelbrotArea/RescaleSubharmonic.lean)
and a [quadratic expansion](MandelbrotArea/RescaleTangent.lean)
exclude an interior maximum where $|F'|<1$. Indeed the nonlinear
remainder is $|z-x|^2-|F(z)-F(x)|^2>0$ near that point.
On $|z|=1$ use $-\log|F'|-|F|^2\le5L+1$ from the product bound.
On $|F'|=1$ the first term vanishes. Both boundary values are
[too small](MandelbrotArea/RescaleNormalized.lean) compared to the
value at zero.

## Paths avoiding earlier preimages

The [path theorem](MandelbrotArea/RescaleRestore.lean) uses logarithms
of the ratios $(y-w)/(y-c)$ for obstacles $y\in U$ and distinct marks
$c,w$. Let $S$ contain a choice of these logarithms and $0$.
Assume $|s|\le M$ for all $s\in S$, and
$$
 s,t\in S,\quad |e^s-e^t|<\epsilon\quad\Longrightarrow\quad|s-t|\le1.
$$
There are $K\ge2,\eta>0$ depending only on $M,\epsilon$ so that
$c,w$ can be joined by chains of arbitrarily small step size inside
$$
 |z-c|\le K|w-c|,\qquad |z-y|\ge\eta|w-c|\quad(y\in U).
$$
The Lean formulation `Crossing` transports any predicate that is
preserved under those steps.

In coordinates taking the marks to $0,1$, use $z\mapsto 1/(1-e^z)$.
A point in a large square of the logarithmic plane is blocked if its
exponential is close to $e^s$ for some $s\in S$. This includes the poles
of the map. The [height gap](MandelbrotArea/RescaleHeight.lean)
splits the blocked points into two groups according to whether
$\operatorname{Im}(z-s)<1$ or $\operatorname{Im}(z-s)>5$.
The hypothesis on $S$ keeps the groups separated. One is absent at
the bottom of the square and the other is absent at the top.
Color the clear points according to reachability. If the two vertical
edges have opposite colors, a fine mesh would give a four-color
[rectangle](MandelbrotArea/RescaleMesh.lean) with no nearby opposite
colors. This is impossible by the [row sums](MandelbrotArea/RescaleRows.lean)
of an integer-valued function on oriented edges.
[Mapping back](MandelbrotArea/RescaleCorridor.lean) proves the assertion.

## Paths at contacts

[Growth.contact_path](MandelbrotArea/RescaleContactPath.lean) supplies
the logarithm condition and the path for all the marks needed here.
Let $g$ be a moving preimage of depth $n$ on $B(c,R)$, assume that no
center of period at most $n$ lies in this disk, and let $g(a)=a$ with
$|a-c|<r<R$. Suppose $2r\le H(R-r)$ and put $w=g(c)\ne c$.
Take **all** preimages of zero of depth less than $n$ as obstacles $U$.
Then the conclusion of the path theorem holds with constants $K,\eta$
depending only on $H$.

For each earlier branch $Y$ put $u_Y(t)=(g(t)-Y(t))/(t-Y(t))$.
There are no zeros or poles and $u_Y=1$ at precisely the contacts.
On the disk of radius $(R+r)/2$ the number of these contacts is
bounded in terms of $H$. A [logarithm](MandelbrotArea/RescaleLogChart.lean)
vanishing at $a$ therefore stays uniformly bounded on the closed
$r$-disk. This follows by omitting a pair of translates of zero in
the logarithm plane. If every earlier point lies farther than
$2|w-c|$ from $c$, use a straight segment instead.

Otherwise retain a branch $Z$ with $|Z(c)-c|\le2|w-c|$. For
another branch $Y$ use
$$
 |u_Y-u_Z|\,|Y-t|=|u_Z-1|\,|Y-Z|,\qquad
 |u_Y-1|\,|Y-t|=|g-t|.
$$
Smallness of $|Y-Z|/|Y-t|$ or $|Z-t|/|Y-t|$ at $c$ propagates
to the full closed disk by [omission](MandelbrotArea/RescaleShrink.lean).
A pair of close exponentials can thus be compared all the way back
to $a$. When they are close to one, compare each with one using
the retained branch. [Coherence](MandelbrotArea/RescaleCoherence.lean)
bounds the difference of the logarithms at $c$ by one.
[Growth.coherent_lifts](MandelbrotArea/RescaleLifts.lean) includes
zero in this set of logarithms.

## Isolation at a shifted derivative record

Suppose $c$ has no attracting cycle through period $n+1$,
$|D_{n+1}|\le A|D_j|$ for every $j\le n+1$, $A\ge1$, and
$d=|w-c|\le B\rho_n$, $B\ge1$. Under the contact hypotheses,
[Growth.record_contact](MandelbrotArea/RescaleRecordContact.lean)
shows that $f^n$ is injective on $B(w,\alpha d)$ with
$\alpha>0$ depending only on $A,B,H$.

1. [Growth.clear_at_record](MandelbrotArea/RescaleRecordBase.lean)
   uses [the inverse at a record](MandelbrotArea/RimReturnGapSupply.lean)
   and its nearby precritical point. The quarter theorem gives a disk
   $B(c,\iota d)$ on which every iterate through $n$ is injective and
   misses zero, with $0<\iota\le1$ depending on $A,B$.
2. For $|z-c|\le Kd$ at least $\eta d$ from the earlier preimages,
   [Growth.tube_orbit](MandelbrotArea/RescaleOrbitFree.lean) gives
   $|f^i(z)-c|\ge \kappa d$ for $1\le i\le n$.
   Indeed, $\iota d\le128|P_j|^2$ for $j\le n$ by exclusion of
   attracting disks. Choose $r_0^2=\iota d/(128\cdot32^2)$. If
   $|f^j(z)|<r_0$ for $j<n$, [pull back to a zero](MandelbrotArea/RescaleAccurate.lean)
   $u$ with $r_0|u-z|\le |f^j(z)|\,|z-c|$.
3. Put $T=f^n$. [Growth.along](MandelbrotArea/RescaleAlong.lean)
   finds $m\le n$ and a uniform $\sigma>0$ with
   $$
     \sigma |D_m|\le64|T'(z)|,\qquad
     |P_m|\le|T(z)|+8Kd|T'(z)|.
   $$
   For $z\ne c$ pull back a disk of radius $8|z-c||T'(z)|$ about
   $T(z)$ until the inverse image meets $c$. This must happen by
   Koebe. The image includes a point outside the central disk of
   radius $\sigma |z-c|$ by step 2 or by $m=n$. Use the
   [crossing estimate](MandelbrotArea/RescaleBlocker.lean) for $f^m$
   on this disk, choosing $2\sigma K\le\min(\kappa,\iota)$.
4. The record gives $|P_nD_n|\le A|P_mD_m|$. Set $b=d|D_n|$,
   $F=T-P_n$ and $X=d|T'(z)|$. The quarter theorem gives
   $\iota b\le4|P_n|$. For $X\le b$, combine these inequalities with
   step 3 to get $b^2\le C X(b+|F(z)|)$. For $X>b$ this holds
   immediately. See [Growth.tube_floor](MandelbrotArea/RescaleTubeFloor.lean).
5. Thicken the path using disks of radius $\eta d/2$ and apply the
   preceding estimate with $K+1,\eta/2$ in place of $K,\eta$.
   Starting at $c$, propagate the bounds for $F,F'$ to $w$.
   The product estimate at $w$ then bounds the derivative on
   a smaller disk relative to $|F'(w)|$. [Schwarz's lemma](MandelbrotArea/RescaleControlled.lean)
   gives [local injectivity](MandelbrotArea/RescalePathInjective.lean).

## A fixed window on either side of a record

At $c\in E$ suppose coverage fails. For fixed $A\ge1$, $\delta>0$
and integers $m,k\ge0$, [record_window](MandelbrotArea/RescaleRecordWindow.lean)
proves that for all sufficiently large $N$,
$$
 |D_N|\le A|D_i|\ (0\le i\le N)
 \quad\Longrightarrow\quad g_j<\delta\quad(N-m\le j\le N+k).
$$
Thus a fixed gain anywhere in such a window at arbitrarily late
records suffices for coverage.

For $j=N-1$, a fixed gain would force a
[marked pair](MandelbrotArea/RescaleAligned.lean) violating the
isolation just proved. This gives [quiet_before](MandelbrotArea/RescaleShifted.lean).
For the remaining steps work backwards. The induction in
[Margins.backward](MandelbrotArea/RescaleMarginBlock.lean) gives
$d_{n-1}/d_{n+m}\to1$ at records $N=n+m+1$, for each fixed $m$.
Here is the step from $m$ to $m+1$.

* Suppose $g_n\ge\delta$. An earlier center is excluded on
  $B(c,(1+\delta)d_n)$. The functions $P_j(t)/t$, $0<j<n$,
  omit zero and one there. [Schottky and iteration](MandelbrotArea/RescaleMarginBound.lean)
  bound $P_{n+m+1}$ on $B(c,(1+\delta/2)d_n)$ in terms of $c,\delta,m$.
* At the nearest center $a$ of period $n+1$, $P_{n+m+1}(a)=P_m(a)$.
  This has a [positive lower bound](MandelbrotArea/RescaleMarginInitial.lean)
  since $|a-c|\le d_m/(1+\delta)$ once $n>m$.
  Move a fixed small fraction of the way from $a$ to $c$ using
  [Schwarz's lemma](MandelbrotArea/RescaleMarginEdge.lean).
  The induction hypothesis at $n+1$ gives $d_n/d_{n+m+1}\to1$,
  so the point reached has a uniform margin inside the zero-free disk
  of $P_{n+m+1}$. [Transport the lower bound](MandelbrotArea/RescaleMarginOrbit.lean)
  to $c$.
* Since $D_{n+m+2}=2P_{n+m+1}D_{n+m+1}$, the preceding index is now
  a record with another fixed constant. Apply the induction hypothesis
  there to control $d_{n-1}/d_{n+m}$ and hence $g_n$.

Records occur arbitrarily late for every infinitely renormalizable
parameter. The result leaves open the case of vanishing gains in every
fixed window. The widths are fixed before the record is selected.

## Earlier visits at an absolute scale

Fix any $R>0$. For every infinitely renormalizable parameter,
[VisitsAtScale.absolute](MandelbrotArea/RescaleAbsoluteVisits.lean)
gives a [guided return](RimReturn.md#controlled-returns-and-the-number-of-earlier-visits)
of width $L$ at time $k$ with $3L\le R$. Its chart parameter is one of
two absolute constants. Moreover
$$
 j<k,\quad |P_j|\le R\quad\Longrightarrow\quad 16E_j>1.
$$
The radius $R$ need not bound $|P_k|$. The theorem `simultaneous` in
the same file allows arbitrarily late $k$ with both $R$ and $|P_k|$
arbitrarily small, and gives an absolute $M$ such that
$$
 \#\{j<k:|P_j|\le TL\}\le M T^4
 \qquad(0<T,\ TL\le R).
$$

Start with a guided return at a sufficiently small width. If the
implication fails, choose the first failure $j$.
[The earlier obstruction](MandelbrotArea/RescaleFirstLoss.lean)
has indices $m<i\le j+1$ and a pullback with derivative of modulus
$u\le24R^2$ at zero. For $\ell<i-m$ inside the prescribed radius,
$E_\ell u\le4|P_\ell|^2$ gives $u\le64|P_\ell|^2$. The same bound
holds outside by the estimate in terms of $R$. Taking
$\kappa=1/32768$ gives a guided return with
$L^2\le128\kappa u$ and $3L\le R$.

## Windows under a weighted derivative comparison

For $A\ge1$ the [weighted comparison](MandelbrotArea/RescaleWeightedRecord.lean)
at $n+1$ is
$$
 E_n\le A,\qquad |P_n|^2 E_n\le
 A\max(|P_n|^2,|P_j|^2)E_j \quad (0\le j\le n).
$$
For $c\in E$, [weighted_coverage](MandelbrotArea/RescaleWeightedGain.lean)
gives coverage if this holds with $g_n\ge\delta>0$ arbitrarily late.
For infinitely renormalizable $c$ one can again replace $g_n$ by
any gain in $[n-m,n+k]$ for fixed $m,k$.
See [weighted_window_coverage](MandelbrotArea/RescaleWeightedWindow.lean).

Here is how the marked preimage argument changes.

* A [local comparison](MandelbrotArea/RescaleLocalRecord.lean) at
  $N=n+1$ needs $|D_N|\le100A|D_i|$ only for
  $|P_i-c|\le100|P_N-c|$. This follows directly from the weighted one.
  At an obstruction the pullback radius $r$ is at most $4|P_N-c|$,
  $|P_m-P_N|=r$ and $|D_m|\le8|D_N|$. The copy used to estimate
  the width $u$ has $|P_{m+j}-P_m|\le 2|D_m|u\le16r$.
  Both orbit points are inside the comparison disk.
  [clear_nearby](MandelbrotArea/RescaleNearbyGuided.lean) then gives the
  initial disk on which the iterates are injective and omit zero.
* With $b,F,X,m$ from the [isolation proof](#isolation-at-a-shifted-derivative-record),
  use $\sigma |P_n|^3 b\le64 A\max(|P_n|,|P_m|)^3 X$.
  Combining the bound on $|P_m|$ with $\iota b\le4|P_n|$ gives
  [a cubic estimate](MandelbrotArea/RescaleWeightedCost.lean)
  $b^4\le C X(b+|F|)^3$.
* After [normalization](MandelbrotArea/RescaleCubicFloor.lean),
  $|G'|(1+|G|)^3\ge e^{-9L}$ yields
  $-\log|G'|-|G|^2\le12L$ for $L\ge10$.
  This suffices for [local injectivity](MandelbrotArea/RescaleCubicInjective.lean)
  and [isolation at the contact](MandelbrotArea/RescaleWeightedContact.lean).
* Backwards use the lower bound after a gain. When $|P_n|$ stays
  bounded below the weighted comparison implies an ordinary record
  with a changed constant. For the forward steps with $|P_n|$ small,
  use a fixed renormalization period greater than $k$. Then $n+1$
  is a multiple of that period and none of the next $k$
  steps can have a fixed positive gain arbitrarily late.

## Comparing a longer period with earlier preimages

Let $c$ have no attracting cycle. For $i,j\le n$, $|a-c|<d_n/2$
and $P_{i+1+j}(a)=0$, [Span.split](MandelbrotArea/RescaleReciprocalMotion.lean)
gives $z$ with $f^j(z)=0$ and
$$
 d_n\rho_n |P_{i+1}-z|\le
 4\,\mathit{scaleCost}\,|a-c|\,|P_i|^2 |z-c|.
$$
Move a closest preimage at $c$ as $Y(t)$, and the depth $j$ preimage
through $P_{i+1}(a)$ as $Z(t)$. In the inner half disk,
$|Y-t|$ is bounded by absolute multiples of both $|Z-t|$ and
$|P_i(t)|^2$. Apply Schwarz's lemma at the zero $a$ of
$$
 \frac{Y(t)-t}{P_i(t)^2}-\frac{Y(t)-t}{Z(t)-t}.
$$

For a guided return with indices $k<N$, width $L$ and parameter
$\eta$, [Span.block](MandelbrotArea/RescaleGuidedBlock.lean) gives
$$
 k\le m<N,\quad p<N,\quad p\le k+1+m
 \quad\Longrightarrow\quad d_m\le C(\eta)d_p .
$$
For a new center split at $i=k$. The chart omits the resulting
preimage $z$ and Koebe gives $\eta^3 L^2\le1024|z-P_{k+1}|$.

## Windows of growing length

Fix $B\ge1$ and $\delta>0$. Suppose $|P_n|^2\le B\rho_n$, the
[shield condition](MandelbrotArea/RimReturnGapFence.lean).
For $m\le n$, [Span.drop](MandelbrotArea/RescaleGrowingSpan.lean)
proves
$$
 (1+\delta)d_{n+1+m}\le d_n\quad\Longrightarrow\quad
 \rho_m\le C(B,\delta)\rho_n .
$$
[Span.split_close](MandelbrotArea/RescaleShieldTransport.lean) uses
a fixed margin from the outer circle. The modulus of
$P_n(t)^2/(Y(t)-t)$ is bounded below there, and at $c$ it is at most
$B$. Harnack's inequality bounds it at the contact. Transporting the
branch $Z$ back to $c$ gives the required preimage.

For $c\in E$ one has $1<(16\cdot6^m)^2\rho_m$ and
$\rho_n\le\mathit{scaleCost}\,|P_n|^2$.
Consequently [Span.length](MandelbrotArea/RescaleShieldSamples.lean)
gives $d_n<(1+\delta)d_{n+1+m}$ simultaneously for all $m$ with
$6^m|P_n|\le\epsilon(B,\delta)$.
[The lower bound on preimages](MandelbrotArea/RescaleLongGap.lean)
also rules out $m>n$ under this last hypothesis.

Finally [Span.slow_windows](MandelbrotArea/RescaleLongWindow.lean)
includes the step at $n$. There is an absolute $A\ge1$ such that for
every $\delta>0$ there are $B\ge1$ and $\epsilon>0$ with the following
property. If an infinitely renormalizable parameter fails coverage,
there are arbitrarily late $n$ with $|P_n|$ arbitrarily small,
$E_n\le A$, $|P_n|^2\le B\rho_n$ and
$$
 d_{n-1}<(1+\delta)d_{n+1+m}
 \qquad\text{for every }m\ge0\text{ with }6^m|P_n|\le\epsilon.
$$
[Local.select](MandelbrotArea/RimReturnGapLocalDescent.lean)
preserves the needed preimage bound as the index moves back.
The local derivative comparison gives $g_n<\gamma$.
Apply the preceding result with $\gamma$ so that
$(1+\gamma)^2\le1+\delta$. Excluding these slow changes over
intervals of growing length remains open.

## A derivative estimate at the scale of nearby preimages

Let $f_a(z)=z^2+a$. Suppose $f_a^i$ has no zero in $B(a,R)$,
$R>0$, and $|P_i(a)|\le K |P_j(a)|$ for every $0\le j\le i$, with
$K>0$. Then [Span.free_slope](MandelbrotArea/RescaleFreeSlope.lean)
proves
$$
 |P_i(a)|^2\le B R\quad\Longrightarrow\quad E_i(a)\le256 K B .
$$
Neither a count of earlier returns nor injectivity is required.

Put $r=|P_i(a)|/(32K)$. If $|x-a|<R/2$ and $|f_a^i(x)|<r$,
[accurate_zero](MandelbrotArea/RescaleAccurate.lean) gives a zero $z$
with $r|z-x|\le|f_a^i(x)||x-a|$. This contradicts the absence of
zeros. Hence $1/f_a^i$ has modulus at most $1/r$ on the half disk.
Schwarz's lemma gives
$$
 rR|D_i(a)|\le4|P_i(a)|^2 .
$$
Substituting $r$ gives the claimed bound.

Suppose $c$ has no attracting cycle, $i\le n$, $|P_i(c)|^2\le B\rho_n$
and the parameter disk $B(c,R)$ contains no center of period at most
$n+1$. [Nearest.free_dynamic](MandelbrotArea/RescaleFreeDynamic.lean)
bounds $E_i(a)$ uniformly when $(1+\delta)|a-c|\le R$, for fixed
$B\ge1,\delta>0$. Indeed, move a nearest preimage of depth at most $n$
as $Y$. At $a$, every preimage of depth through $n$ has distance from
$a$ at least a fixed fraction of $|Y(a)-a|$, by
[comparison of roots](MandelbrotArea/RescaleRootComparison.lean).
For $0\le j\le n$ we also have
$$
 |Y(a)-a|\le C_1 |P_j(a)|^2,\qquad
 |P_i(a)|^2\le C_2 |Y(a)-a| .
$$
The second inequality uses [transport](MandelbrotArea/RescaleShieldTransport.lean).
These are exactly the two comparisons needed above.

There is a stronger geometric conclusion under an extra hypothesis.
If some $x$ with $f_c^i(x)=0$ has $|f_c^\ell(x)|$ and $|P_\ell(c)|$
comparable in both directions by $A$ for all $\ell<i$,
[Nearest.tracked](MandelbrotArea/RescaleTrackedDisk.lean) gives injectivity
of $f_a^i$ in a disk of radius $C(A,\delta)|Y(a)-a|$ about $a$.
[Tracks.move](MandelbrotArea/RescaleTracks.lean) transfers the comparisons
to the new parameter by omission of zero and one. The same argument in
the dynamical plane controls earlier images on a slightly smaller disk,
so they cannot contain opposite values near the center.

## Centers formed from two short pieces

Keep the preceding hypotheses on $c,i,n,a$ and let $j\le n$.
Let $W(t)$ be a holomorphic preimage of zero of depth $j+1$ on
$B(c,R)$. Suppose $W(a)=P_i(a)$. Then $a$ is a center of exact
period $i+j+2$, necessarily greater than $n+1$.

[Span.free_crossed](MandelbrotArea/RescaleFreeCrossing.lean) proves
$$
 |(f_c^{j+1})'(W(c))|\le K,\qquad
 |W(c)|\le T |f_c^\ell(W(c))|\quad(\ell\le j)
 \quad\Longrightarrow\quad R\,J(a)\le M(\delta,B,K,T),
$$
where $J(a)$ is the modulus of the multiplier derivative at the center.
[initial_comparison](MandelbrotArea/RescaleCrossingReturn.lean)
supplies the second inequality with $T=T(\delta,B)$ and gives
$|W(c)|^2\le T\rho_n$.

The ratio $P_i(t)/W(t)$ is bounded on a slightly larger concentric
disk since $|W(t)|^2$ is the distance from $t$ to a preimage of depth
$j$. At the contact this ratio equals one.
[Schwarz's lemma](MandelbrotArea/RescaleTrackedRatio.lean) gives
$R|P_i'(a)-W'(a)|\le C |P_i(a)|$.
[Factoring the derivative](MandelbrotArea/RescaleSplitDerivative.lean)
gives the exact identity
$$
 J(a)=2|D_i(a)|\, |(f_a^{j+1})'(W(a))|^2\, |P_i'(a)-W'(a)|.
$$
The first and last factors are controlled together by the new bound
on $E_i(a)$. [Ramified.travel](MandelbrotArea/RamifiedTravel.lean)
transports the derivative of the complementary preimage from $c$ to $a$.

Consequently [Span.free_coverage](MandelbrotArea/RescaleFreeGrowth.lean)
gives coverage if such contacts with bounded complementary derivative
occur for arbitrarily large $n$. Other centers of the same new period
can lie arbitrarily close. At a guided return the matched root gives
a bounded derivative, so [matched_avoid](MandelbrotArea/RescaleMatchedAvoid.lean)
excludes contacts with that branch on every fixed smaller disk if
coverage fails. Other branches remain possible.

## Running products and the total change in distance

For $c\in E$ write
$$
 U_j(h)=\prod_{0\le\ell<j}\min(4,2(|P_\ell|+h)).
$$
[Span.free_drop](MandelbrotArea/RescaleFreeDrop.lean) strengthens
[Span.drop](#windows-of-growing-length). Fix $B\ge1,\delta>0$.
There is $C\ge1$ depending on these two numbers. If coverage fails,
then for **any** $K>0$, at all sufficiently late $n$,
$$
 |P_n|^2\le B\rho_n,\quad m\le n,\quad
 (1+\delta)d_{n+1+m}\le d_n
$$
force a $j\le m$ and $z$ with
$$
 f_c^{j+1}(z)=0,\qquad |z|\le C|P_n|,\qquad |(f_c^{j+1})'(z)|> K .
$$
Indeed the new nearest center has period $n+j+2$. Split its orbit
at time $n$ and apply the crossing result. The derivative must grow
without bound since a fixed bound infinitely often gives coverage.

Put $b=|P_n|$ and $h=C^2 K b$. If $b U_\ell(h)\le K$ for all $\ell\le m$,
then for $|z|\le C b$ with $f_c^{j+1}(z)=0$, $j\le m$, one has
$$
 |f_c^{\ell+1}(z)-P_\ell|\le |z|^2 U_\ell(h)\le h,\qquad
 |(f_c^{\ell+1})'(z)|\le 2|z| U_\ell(h)\le 2 C K\quad(\ell\le j).
$$
[shadow_product](MandelbrotArea/RescaleUpperProduct.lean) proves both
estimates together by induction. Use the fast preimage result at
threshold $2 C K$.

[Span.product_samples](MandelbrotArea/RescaleFreeSamples.lean) combines
this argument with the local derivative comparison. There is an
absolute $A\ge1$ such that for every $\delta>0$ there are $B,C'\ge1$
with the following property. If an infinitely renormalizable $c$
fails coverage, then for any fixed $K>0$ there are arbitrarily late
$n$ with $b=|P_n|$ arbitrarily small, $E_n\le A$, $b^2\le B\rho_n$,
and simultaneously
$$
 d_{n-1}<(1+\delta)d_{n+1+m}\quad\text{whenever}\quad
 m\le n,\qquad b\max_{0\le j\le m} U_j(C' K b)\le K .
$$
The converse test `product_test` in that file still needs an actual
drop in distance.

In particular [logarithmic_samples](MandelbrotArea/RescaleRootTime.lean)
gives the same conclusion for **every** $m$ with $4^m b\le K$.
Here $K$ is arbitrary. To remove the restriction $m\le n$,
`root_time` and `critical_time` prove $4^n\sqrt{\rho_n}\to\infty$
and $4^n|P_n|\to\infty$. For small fixed $h>0$, one return
$|P_k|<h$ implies $\max_{j\le n} U_j(h)\le h4^n$ eventually.
The nearest preimage lifted by one quadratic step has an absolute
[derivative lower bound](MandelbrotArea/RamifiedFloor.lean). If
$4^n\sqrt{\rho_n}$ stayed bounded on a subsequence, taking $h$
sufficiently small and applying the product estimates would violate
that lower bound.

## Signed sums and the location of preimages

For a nonattracting parameter put $w_i=D_i/(2P_i)$,
$S_j=\sum_{i<j}w_i$ and $V_j=\sum_{i<j}|w_i|^2$. The $S_j$ retain complex
cancellation. In [reciprocal coordinates](MandelbrotArea/RescaleSignedChain.lean)
$\xi z^2=1$, $r_0=\xi$ and, as long as the denominators are nonzero,

$$
 r_{i+1}=\frac{r_i^2}{r_i+w_i}=r_i-w_i+\frac{w_i^2}{r_i+w_i}.
$$

The [exact product](MandelbrotArea/RescaleSignedFactor.lean) is

$$
 r_j(f_c^{j+1}(z)-P_j)=D_j,\qquad
 (f_c^{j+1})'(z)r_j^2 =
 2z\xi^2 D_j\prod_{i<j}\left(1-\frac{w_i^2}{(r_i+w_i)^2}\right).
$$

Let $F_i=S_i-w_i$ and $Z_j=S_j-2w_j$. If $4V_j\le d^2$ and
$|\xi-F_i|\ge d>0$ for all $i<j$, then $|r_i+w_i|\ge d/2$ and
$d|r_j-(\xi-S_j)|\le2V_j$. At a zero of $f_c^{j+1}$ this gives
$d|\xi-Z_j|\le2V_j$. Conversely,
[Isolated.predict](MandelbrotArea/RescaleSignedPredict.lean) constructs
such a zero with $|\xi-Z_j|\le d/4$ whenever $8V_j\le d^2$ and
$|Z_j-F_i|\ge 2d$ for $i<j$. The proof finds a zero of
$r_j(Z_j+x)+2w_j$ by the analytic small perturbation lemma.
Under the separation of $\xi$ above, $16V_j\le d^2$ gives

$$
 |P_j|^2 \le |(f_c^{j+1})'(z)|\,|z|^3 |D_j|\le3|P_j|^2
$$

at any such [landing](MandelbrotArea/RescaleSignedLanding.lean).

[Budget](MandelbrotArea/RescaleSignedBudget.lean) means $T>0$,
$\max_{i\le m}|S_i|\le T$ and $4V_m\le T^2$. Any hit $f_c^{j+1}(z)=0$
with $j\le m$ and $4T|z|^2\le1$ now has $j=m$. For
$\lambda=|(f_c^{m+1})'(z)|$ one has
[$E_m\le16\lambda^2$ and $\lambda^2\le36 E_m$](MandelbrotArea/RescaleSignedComparison.lean).

[Signed.samples](MandelbrotArea/RescaleSignedSamples.lean) gives an
absolute $A\ge1$ and, for each $\delta>0$, constants $B,C\ge1$.
If an infinitely renormalizable $c$ fails coverage, for every
$K,r>0$ there are arbitrarily late $n$ with $b=|P_n|<r$,
$E_n\le A$, $b^2\le B\rho_n$, and simultaneously

$$
 d_{n-1}<(1+\delta)d_{n+1+m}
$$

for every $m,T$ satisfying the budget above, $CTb^2\le1$ and $E_m\le K$.
This criterion allows a long interval with large individual orbit
derivatives. A decrease in $d_i$ across the interval is still needed.

## Fixed multiples of a deep return

Put $p=n+1$. A return is $B$-deep if $B|P_n|\le |P_i|$ for all
$i<n$. Fix $A\ge1$, $\delta>0$ and a positive integer $k$.
[Powers.multiples](MandelbrotArea/RescalePowerWindow.lean) gives
$B\ge1$ such that, if $c$ is nonattracting and fails coverage,
every sufficiently late $B$-deep return with $E_n\le A$ satisfies

$$
 d_{n-1}<(1+\delta)d_{kp-1}.
$$

The threshold $B$ can depend on $k$. First exclude
[earlier preimages of zero](MandelbrotArea/RescalePowerDepth.lean)
on arbitrarily large fixed multiples of the scale $|P_n|^2$.
[Transport](MandelbrotArea/RescalePowerTransport.lean) of the nearest
preimages at orders $n-1,n$ preserves any prescribed depth throughout
$(1+\delta)|a-c|\le d_n$ if the initial depth is sufficiently large.
The derivative $E_n(a)$ stays bounded. [Repeated blocks](MandelbrotArea/RescalePowerBlock.lean)
then have bounded derivatives at multiples $jp$ for $j\le k$,
and any center hit by time $kp$ must be at such a multiple.
A [circle estimate](MandelbrotArea/RescalePowerBarrier.lean) gives
coverage if any of those hits occurs in the smaller disk.

## Rigidity for deep returns with a clear invariant core

The rescaled parameter and samples are

$$
 s_n=D_n P_n,\qquad Y_{n,j}=D_n P_{(j+1)p-1}.
$$

For every fixed $j$, $Y_{n,j}-P_j(s_n)$ tends uniformly to zero as
the depth increases with $E_n\le A$ and $P_n\ne 0$.
[Powers.approximate](MandelbrotArea/RescalePowerApprox.lean) uses a
Taylor estimate after one return and a bound for each earlier sample.
Under failure of coverage, the preceding argument prevents zeros of
$Y_{n,j}(a)$ in any fixed smaller disk at sufficiently late deep returns.
If $s_n(c)$ is close to $y\in\partial M$, then every $P_j(y)\ne0$.
A [Harnack estimate](MandelbrotArea/RescalePowerExclude.lean) keeps
$P_j(s_n(a))$ away from zero for each fixed $j$. Choosing a center near
$y$ now forces [small variation](MandelbrotArea/RescalePowerFlat.lean)
of $s_n$.

The boundary condition follows at a boundary parameter $c$ with a
[clear invariant core](MandelbrotArea/ClearCore.lean). This is a compact
connected $K$ containing zero with $f_c^p(K)\subset K$, $|z|\le R$ on
$K$ and $|P_i|\ge5R$ for $i<n$. It gives $E_n\le16$ and $|Y_{n,j}|\le8$
for every $j$. Thus [exterior limits are impossible](MandelbrotArea/RescaleMotionExterior.lean).

To exclude interior limits, write the rescaled first return as

$$
 D_n f_c^p(z/D_n)=H(z^2)+s_n,\qquad
 H(b)=D_n f_c^n(c+b/D_n^2)-s_n .
$$

* [Motion.encloses](MandelbrotArea/RescaleMotionSolid.lean) proves a
  plane topology lemma. A continuous motion of the frontier of a compact
  set by at most $\epsilon$ has a filled image containing each point whose
  closed $2\epsilon$ disk lies in the original set. Filling means the hull
  defined by entire functions. Extend the displacement in two coordinates
  by Tietze, then apply a cutoff. A missed point would give a continuous
  map omitting that point and equal to the identity near infinity.
  A continuous square root of the translated map contradicts
  connectedness of a large circle.
* [Motion.stable](MandelbrotArea/RescaleMotionDeform.lean) uses the
  analytic deformation of attracting components from
  [PerturbPost](MandelbrotArea/PerturbPost.lean). If $0<t<1$ and
  $|H(b)-b|\le t/8$ for $|b|\le128$, move the family $z^2+x$ to
  $H(z^2)+x$ by straight interpolation. The boundary trace moves by
  at most $8t$ by Schwarz. The orbit of zero stays bounded by four on
  that trace. Each iterate is entire in $x$, so the same bound holds
  at every $x$ with $\overline B(x,16t)\subset M$.
* [Motion.floor](MandelbrotArea/RescaleMotionFloor.lean) gives
  $|s_n|>1/1024$ at a nonattracting 1000-deep return.
  This converts increasing depth to arbitrarily good estimates on $H$.
  If $\overline B(s_n(c),32t)\subset M$ at a sufficiently deep return,
  the orbit bound applies at $x=s_n(a)$ for **all** nearby $a$,
  using the corresponding $H$ for each $a$. It follows that
  [$c$ is interior](MandelbrotArea/RescaleMotionInterior.lean).

Finally, compactness gives [Motion.rigidity](MandelbrotArea/RescaleMotionRigidity.lean).
For any $\delta,\epsilon>0$ there is a depth $B$ such that if
$c\in\partial M$ fails coverage, all sufficiently late $B$-deep returns
with a clear invariant core satisfy

$$
 (1+\delta)|a-c|\le d_n\quad\Longrightarrow\quad
 |s_n(a)-s_n(c)|<\epsilon.
$$

A lower bound on variation and the treatment of parameters or return
sequences outside these hypotheses remain open.

## A holomorphic branch measures the nearest center distance

Take $p=n+1$. Suppose $c$ has no attracting cycle and $E_n\le A$, with
$A\ge1$. For fixed $\delta>0$ and sufficiently deep return there is a
nonzero $z$, $|z|\le100 |P_n|$, with $f_c^p(z)=0$, such that
$$
 d_n\le \operatorname{reach}(c,z,p)\le(1+\delta)d_n .
$$
Here reach is the supremum of the radii of open disks about $c$ on
which $z$ continues as a holomorphic solution of $f_t^p(z(t))=0$.
[Branch.radius](MandelbrotArea/RescaleBranchRadius.lean) holds without
a coverage hypothesis.

* [Branch.mark](MandelbrotArea/RescaleBranchMark.lean) finds $z$ with
  $|D_n||z|\le200A$, $|P_n|\le200A|z|$ and $|P_i|\ge B|z|$ for all
  $i<n$. Here $B$ can be prescribed by increasing the depth.
* With the analogous inequalities at $C$ and $8000C$, the
  [univalent chart](MandelbrotArea/RescaleBranchChart.lean) for $f^n$
  contains $c$ and $c+z^2$. Thus $P_n\ne0$, and writing
  $\lambda=|(f^p)'(z)|$, we have
  [$|D_n||z|\le\lambda\le4C$ and $|P_n|\le 2\lambda |z|$](MandelbrotArea/RescaleBranchStrict.lean).
* On a branch disk the ratios $z(t)/f_t^{i+1}(z(t))$ for $i<n$ omit
  zero and one. [Schottky comparison](MandelbrotArea/RescaleBranchSpacing.lean)
  and a [continuation argument](MandelbrotArea/RescaleBranchTravel.lean)
  preserve the three inequalities with a new $C$ on each fixed
  smaller disk. A branch on a disk of radius greater than
  $(1+\delta)d_n$ would exclude even the nearest center.

## Which centers can a connected set enclose

Fix $A,L\ge1$ and a positive integer $k$. Take $c\in E$ failing
coverage. [Circuit.multiples](MandelbrotArea/RescaleCircuitWindow.lean)
gives $B=B(A,L,k)$ such that the following holds for all sufficiently
late $B$-deep returns with $E_n\le A$.

Let $D>0$ and $S$ be compact and connected, with
$c\in S\subset\overline B(c,LD)$. Suppose every point of $S$ has
distance at least $D$ from all centers of period **less than** $p$.
Then the entire-function hull of $S$ contains no center of period
**at most** $kp$. The test includes centers on $S$ itself. The depth
threshold is allowed to depend on $k$.

1. [Circuit.exact_period](MandelbrotArea/RescaleCircuitExact.lean)
   is independent of the coverage problem. Suppose the frontier of
   a compact set has no center of period below $p$ and satisfies
   $2|X_p|\le |X_j|$ for $1\le j<p$, where $X_j(t)=f_t^j(0)$.
   If $q<p$ is the shortest period of a center inside and $r=p\bmod q$
   is positive, $X_p/X_r$ is holomorphic throughout the set. It equals
   one at that center and has modulus at most $1/2$ on the frontier.
   If $q$ divides $p$, use [the entire quotient](MandelbrotArea/RescaleCircuitQuotient.lean)
   $X_p/X_q$ instead. It also takes the value one at that center.
2. Under clearance through period $p$, [Circuit.deep](MandelbrotArea/RescaleCircuitDeep.lean)
   transports depth and the dynamical derivative bound along $S$.
   The independent argument rules out shorter centers in its hull.
   At any enclosed center of period $p$, the whole disk of radius
   comparable to $D$ is in the hull. The maximum principle and the
   [multiplier derivative estimate](MandelbrotArea/RescaleCircuitEnclosed.lean)
   would give a bounded score, impossible at late periods. This is
   [Circuit.excluded](MandelbrotArea/RescaleCircuitCoverage.lean).
3. [Circuit.enlarge](MandelbrotArea/RescaleCircuitClear.lean) upgrades
   clearance through $p-1$ to clearance through $p$ after reducing
   the width by a fixed factor. A failed square root continuation
   would give a bounded length [walk](MandelbrotArea/RescaleCircuitWalk.lean)
   to a center, which would imply coverage if repeated at late returns.
4. [Circuit.inside](MandelbrotArea/RescaleCircuitFill.lean) transfers
   depth into the hull by bounding $P_n/P_i$ there. Hence every
   possible hit through $kp$ must be at a multiple of $p$. We have a
   uniform bound on $D_{jp}$ for $j\le k$ in a neighborhood of $S$.
   Apply the hull inequality to translates of these entire functions
   to bound them on disks about **any** point of the hull.
   [Circuit.cost](MandelbrotArea/RescaleCircuitCost.lean) now bounds the
   score at each such hit.

In particular, let $a$ be any nearest center of period at most $p$.
Fix $0<\epsilon\le1$. At sufficiently late, sufficiently deep returns
as above, every $r\in[\epsilon d_n,d_n]$ has a center $x$ of period
strictly below $p$ with
$$
 \big||x-a|-r\big|<\epsilon d_n/2.
$$
[Circuit.short_mesh](MandelbrotArea/RescaleCircuitShortMesh.lean)
uses the union of the radius-$r$ circle about $a$ and the tangent
closed disk of radius $d_n-r$ about $c$. This leaves open whether
the required deep returns and enclosing sets with clearance can
always be found.

## The remainder at the shortest enclosed period

For a more general return let $|P_n(c)|^2\le B\rho_n(c)$ with $B\ge1$.
Take the same connected compact set $S$, now with every point at
distance at least $6D$ from centers of period at most $p=n+1$.
Assume only that $c$ has no attracting cycle. Suppose $a$ is an
enclosed center of shortest period $Q\le p$, where enclosed means
that $a$ belongs to the entire-function hull of $S$.
[Barrier.contact](MandelbrotArea/RescaleBarrierContact.lean) gives
a constant $C=C(L,B)$ and, for any $K\ge1$, a constant $M=M(L,B,K)$.
At least one of the following holds.

* $|a-c|J(a)\le M$ for the multiplier derivative $J$.
* The remainder $r=p\bmod Q$ is positive and
  $$
    |P_{r-1}(c)|^2\le C\rho_n(c),\qquad K|D_r(c)|<1.
  $$

Consequently under failure of coverage the second case is forced whenever
the shortest enclosed periods tend to infinity. The same $C$ works for
all $K$. This gives a precise derivative obstruction at the original
parameter. We have no general exclusion of that obstruction.

For the proof [Barrier.reach](MandelbrotArea/RescaleBarrierChain.lean)
carries $|P_i|^2\le B\rho_n$ between arbitrary points of $S$, for $i\le n$,
with a new constant depending only on $L,B$. The dynamical derivative
$D_{i+1}$ is then [bounded above](MandelbrotArea/RescaleBarrierSize.lean).
A lower bound at one point [propagates](MandelbrotArea/RescaleBarrierLower.lean)
by Harnack applied to the reciprocal. In particular $|D_p|$ is bounded
throughout the hull by the maximum principle.

If $r>0$, $P_n(a)=P_{r-1}(a)$ and $P_{r-1}$ never vanishes in the hull.
Hence [some point](MandelbrotArea/RescaleBarrierEqual.lean) of $S$
has $|P_{r-1}|\le2|P_n|$. Transport the resulting comparison back to
$c$. Unless the small derivative alternative holds there, $|D_r|$ is
bounded below on $S$ and hence at $a$, again by minimality of $Q$.
For $r=0$ use $D_0=1$ directly. The
[estimate for a partially completed cycle](MandelbrotArea/OrbitBlaschke.lean)
on the disk of radius $D$ around $a$ now gives the
[claimed bound](MandelbrotArea/RescaleBarrierCost.lean).

## Removing the derivative condition at the remainder

Keep $X_j(t)=f_t^j(0)$, $p=n+1$ and suppose $|P_n(c)|^2\le B\rho_n(c)$
with $B\ge1$. Let $c$ have no attracting cycle. Let $S$ be compact and
connected with $c\in S\subset\overline B(c,LD)$, $D>0$ and $L\ge1$.
Suppose every point of $S$ is at least $4D$ from all centers through
period $p$. Write $V$ for the entire-function hull of the closed
$D$-neighborhood of $S$.

If $a\in V$ is a center of minimum period $Q$ in $V$ and $Q\le p$, then
[Factor.contact](MandelbrotArea/RescaleFactorContact.lean) proves
$$
     |a-c| J(a) \le C(B,L).
$$
Here $J$ is the absolute multiplier derivative at the center.
The earlier alternative involving $|D_{p \bmod Q}|$ has been eliminated.
In particular [Factor.excluded](MandelbrotArea/RescaleFactorExclude.lean)
excludes every such center at all sufficiently small $D$ if
[coverage](Towers.md) fails.

Write $p=m+r$ with $m=Q\lfloor p/Q\rfloor$. The main step is
[Factor.multiple](MandelbrotArea/RescaleFactorMultiple.lean),
$$
       |X_m(c)|^2\le C'(B,L)\rho_n(c).
$$
When $r=0$ this is the hypothesis. Otherwise the absence of shorter
centers makes $X_r$ nonzero on $V$, and $X_r(a)=X_p(a)$. The
[comparison along connected sets](#the-remainder-at-the-shortest-enclosed-period)
bounds $|X_r(c)|^2/\rho_n(c)$ and $|X_r(c)|/|X_j(c)|$ for $1\le j\le r$.

1. [Factor.terminal](MandelbrotArea/RescaleFactorTerminal.lean)
   finds a zero $z$ of $f_c^{r-1}$ at distance $O(|X_r(c)|^2)$
   from $c$, with the constant depending only on the latter ratio
   bound. If there were no such zero, the lower estimate for a
   zero-free disk and Harnack's inequality would give a trapping
   disk for $f_c^r$.
2. [Factor.choose](MandelbrotArea/RescaleFactorLift.lean) moves that
   precise root to $Y(t)$ over $V$. The lift is continuous and
   holomorphic on the interior. At each square root step the
   obstruction is a finite set of shorter centers, excluded by
   minimality of $Q$. [Factor.across](MandelbrotArea/RescaleFactorAcross.lean)
   propagates $|Y(t)-t|\le C\rho_n(t)$ over the closed neighborhood of $S$.
3. [Analytic division](MandelbrotArea/RescaleFactorDivision.lean)
   constructs a continuous $F$ on $V$, holomorphic on its interior,
   satisfying
   $$
      X_p(t)(t-Y(t))=(t+X_m(t)^2-Y(t))F(t)X_r(t),\qquad F(a)=1.
   $$
   This follows by factoring the difference of two values of
   $f_t^{r-1}$. It remains valid at zeros of the first factor on the
   right. Somewhere on the closed neighborhood $|F|\ge1/2$.
   There $|X_p/X_r|$ is bounded, so $|X_m|^2\le C\rho_n$.
   [Transporting back to $c$](MandelbrotArea/RescaleFactorPrefix.lean)
   gives the claim.
4. Transporting again bounds $|D_m|$ throughout the closed neighborhood
   and hence on $V$. A disk of radius $D$ about $a$ lies in $V$.
   Now $Q$ divides $m$, so the derivative estimate at the center uses
   the remainder zero.

## Clearance up to the preceding period

Take $c\in E$ with failure of coverage. For fixed $B,L\ge1$ and
sufficiently late $n$ satisfying $|P_n(c)|^2\le B\rho_n(c)$,
[Passage.enlarge](MandelbrotArea/RescalePassageEnlarge.lean) shows that
on a connected set through $c$ of radius $LD$, clearance by a fixed
multiple of $D$ through period $p-1$ gives clearance by $2D$ through
period $p$. The width factor is absolute. How large $n$ must be
can depend on $B,L,c$.

The proof uses a preimage $w$ of zero of depth $n$, with
$|w-c|\le K\rho_n$, and coherent logarithms of $(w-z)/(c-z)$ for
all preimages $z$ of lower depth. The [path argument](#paths-avoiding-earlier-preimages)
and [injectivity on the path](RimReturn.md#derivative-control-along-a-path)
bound $|w-c|\,|(f_c^n)'(w)|^2$ in
[Passage.price](MandelbrotArea/RescalePassagePrice.lean).
A first encounter with a center of period $p$ supplies
[initial logarithms](MandelbrotArea/RescalePassageInitial.lean).
While moving back through disks free of centers through period $p$,
[lift each logarithm](MandelbrotArea/RescalePassageLift.lean) with the
specified value at the previous point. Two exponentials agree
identically or remain disjoint. [Schottky's theorem and continuity](MandelbrotArea/RescalePassagePairs.lean)
preserve the required control on pairs with close exponentials.
A [bounded number of steps](MandelbrotArea/RescalePassageChain.lean)
suffices. If the base disk already meets a period $p$ center, use
[the small gain theorem](MandelbrotArea/RimReturnGapTubeQuiet.lean).
Otherwise the recovered [walk](Paths.md) and derivative bound give coverage
if the situation occurs infinitely often.

If also $c\in\overline{\mathrm{centers}}$, in particular if $c\in\partial M$,
combine with the previous section at a reduced width.
[Passage.shorter](MandelbrotArea/RescalePassageShorter.lean) gives
the following for all sufficiently late shielded $n$. Every compact
connected $S$ through $c$ within radius $LD$ and at distance at least
$D$ from all centers of period below $p$ has a hull free of centers
through period $p$. This requires no depth separation.
[Passage.short_mesh](MandelbrotArea/RescalePassageMesh.lean) gives
the earlier-center mesh around any nearest center, and
[Passage.projections](MandelbrotArea/RescalePassageProject.lean) gives
the parameter analogue of the [dynamical projection test](RimReturn.md#cumulative-gains-force-dense-projections-of-one-generation-of-roots).
For every fixed $0<\epsilon\le1$ and $A\ge1$, at all sufficiently late
such times, take any center $a$ through period $p$ with
$|a-c|\le A d_{n-1}$. For $|u|\le1$ and $\epsilon\le t\le\operatorname{Re}u$
there is a center $z$ of period below $p$ with
$$
     |\operatorname{Re}(u(a-c)/(z-c))-t|<\epsilon.
$$


## Chains across the full diameter

Here is a geometric restriction on **where** earlier centers must
occur. Let $c\in E\cap\overline{\mathrm{centers}}$, fix $B\ge1$ and
$0<\epsilon\le1$. If coverage fails, then at every sufficiently late
$n$ with $|P_n(c)|^2\le B\rho_n(c)$, the following holds.
Take **any** nearest center $a$ through period $n+1$.
[ClusterPath.nearest](MandelbrotArea/RescaleClusterTest.lean) gives
a finite chain starting at $a$ with these properties.

* Every subsequent point is a center of period at most $n$.
* The steps have length at most $\epsilon d_n$.
* The chain stays within distance $2d_n$ of $a$ and ends at distance
  **greater than** $(2-\epsilon)d_n$ from $a$.

Thus failure of this chain test at arbitrarily late shielded returns
for fixed constants implies coverage. No bound on the number of
centers in the initial disk is assumed.

There are two versions of the more general annulus statement.
In each, put $d=|a-c|$. The chain starts in $\overline B(a,d-h)$,
takes steps at most $\epsilon h$ to marked points in $\overline B(a,d+h)$
and ends at distance greater than $d+h-\epsilon h$ from $a$.

* [Parameter plane](MandelbrotArea/RescaleClusterEarlier.lean).
  Use $h=d_n$ and any center $a$ through period $n+1$ with
  $d\le Ld_n$ for fixed $L\ge1$. Mark all centers through period $n$.
* [Dynamical plane](MandelbrotArea/RescaleClusterPhase.lean).
  Let $c$ have no attracting cycle and fail coverage.
  Keep the same shielding hypothesis and suppose that for fixed
  $\delta>0$ and some $m\le n$,
  $(1+\delta)d_{n+1+m}\le d_n$. Put $h=|P_n(c)|^2/B$.
  At all sufficiently late such times there is an $a$ with
  $f_c^j(a)=0$ for some $j\le m$ and $d\le C(B,\delta)|P_n(c)|^2$.
  Mark just the zeros of $f_c^n$. This case uses
  [PhaseHull.window](MandelbrotArea/RimReturnGapHullWindow.lean).

### Why the chain has to extend this far

The geometric [crossing theorem](MandelbrotArea/RescaleClusterFar.lean)
works for arbitrary marks outside $B(c,h)$. Suppose no compact
connected set through $c$ in $\overline B(c,3d)$ at distance at least
$D=\epsilon h/4$ from the marks has a hull containing $a$.
Start with $\overline B(a,d-h)$ and include the marks reachable
by steps of length $2D$. Thicken by $D$ and close the result, obtaining
a connected set $K$. If the desired crossing fails, $K$ lies in
$\overline B(a,d+h-3D)$.

* If $c$ lies outside the hull of $K$, take its
  [connected outer boundary](MandelbrotArea/RescaleClusterRim.lean)
  and [attach](MandelbrotArea/RescaleClusterShell.lean)
  $\overline B(c,h-D)$. This union stays at least $D$ from all marks
  by the [step rule](MandelbrotArea/RescaleClusterBand.lean), and its
  hull contains $a$.
* If $c$ lies inside the hull, the [whole open disk](MandelbrotArea/RescaleClusterEscape.lean)
  $B(c,h-D)$ is in it. The point at distance $h-2D$ from $c$ on the
  ray away from $a$ contradicts the radius bound for $K$.

Stopping at the first crossing gives the stated chain. A
[version at larger radii](MandelbrotArea/RescaleClusterSurround.lean)
allows the alternative that the hull surrounds $c$.
These theorems leave open how to exclude such connected chains
for general infinitely renormalizable parameters.

## Covering disks at the first return

Let $p=n+1$, $r=|P_n(c)|$, and fix $B\ge1$, $\delta>0$ and a positive
integer $k$. Consider the two tests
$$
      r^2\le B\rho_n,\qquad (1+\delta)d_{kp-1}\le d_{n-1}.
$$
The second allows a **cumulative** change up to period $kp$. Suppose
$c\in E$ and [coverage](Towers.md) fails. For each prescribed $N$,
[Crowd.multiples](MandelbrotArea/RescaleCrowdWindow.lean) gives
$L\ge1$ such that every sufficiently late $n$ passing these tests
has the following [family of disks](MandelbrotArea/RescaleCrowdDisks.lean).
For some $s\ge r^2/L$, $R\le Lr^2$ and $N$ distinct roots $x_i$ of
$f^n$, with $f(z)=z^2+c$, one has
$$
 \overline B(x_i,s)\subseteq\overline B(c,R)\subseteq f^p(B(x_i,s)),
 \qquad |x_i-x_j|>4s\quad(i\ne j).
$$
In particular the covering time is always $p$.

* [Disks.orbit](MandelbrotArea/RescaleCrowdWords.lean) realizes
  every infinite sequence of these closed disks by an orbit under $f^p$.
* [Disks.fixed](MandelbrotArea/RescaleCrowdFixed.lean) gives **two**
  distinct points fixed by $f^p$ inside each open disk. Their least
  periods can divide $p$ properly. The proof applies the two-target
  estimate with the holomorphic functions $\pm\sqrt{z-c}$ on the disk.
  The [covering argument](MandelbrotArea/RescaleCrowdCover.lean)
  uses the constant targets $\pm\sqrt{w-c}$ for each $w$ in the large disk.
* For a change by period $2p$ measured from $d_n$,
  [Crowd.disks](MandelbrotArea/RescaleCrowdUniform.lean) takes $R/r^2$
  independent of $N$, uniformly at all sufficiently late times for
  each $N$. For all $k$, a common radius along a subsequence follows below.

### Normal bounds and multiples of the period

If two roots of $f^n$ are within $\epsilon r^2/B$, the inverse at one
of them over the disk of radius $r/(B\cdot\mathrm{scaleCost})$ about
zero must miss the other. [Koebe's quarter theorem](MandelbrotArea/RescaleCrowdSlope.lean)
gives $1\le4\epsilon\cdot\mathrm{scaleCost}\cdot r|(f^n)'(x)|$.
In a chain of such roots one can
[discard isolated marks](MandelbrotArea/RescaleCrowdPrune.lean)
and [select separated roots](MandelbrotArea/RescaleCrowdSelect.lean)
by crossing radial levels. Taking the mesh sufficiently small
gives $101376\pi\sqrt R<s|(f^n)'(x)|$ at each selected root.
This proves both disk conclusions.

For any chosen $A\ge1$, in the absence of such a family with a suitable
$L$, [Crowd.one_step](MandelbrotArea/RescaleCrowdBound.lean) gives
$$
  \max_{|z-c|\le Ar^2}|f^n(z)|\le Cr
$$
for some fixed $C$. A larger value on the bounding circle would force
a chain by the [phase hull estimate](MandelbrotArea/RimReturnGapHullLast.lean).
The [induction](MandelbrotArea/RescaleCrowdIterate.lean) replaces
$n$ in the exponent by $M=jp-1$ for each fixed $j\ge1$, with new
constants. It uses $|f^{M+1}(z)-c|=|f^M(z)|^2$.

[Protection of the whole interval](MandelbrotArea/RescaleCrowdScale.lean)
is the key to using this estimate. Suppose $|f^M|\le Cr$ on
$\overline B(c,4r^2)$. Then $r^2\le T(C)\rho_M$ and
$|P_M|^2\le C^2T(C)\rho_M$. Indeed let $f^i(y)=0$, $i\le M$, with
$|y-c|=\rho_M<r^2$. The absence of attraction gives a $v$ with
$|v|<2Cr$ and $|f^{M-i}(v)|>Cr$. Now $f^i$ omits both signs of $v$
on $B(y,2r^2)$. [Schottky and Schwarz](MandelbrotArea/RescaleCrowdSchwarz.lean)
give $|P_i|\le K(C)\rho_M/r$. Combine this with
$\rho_M\le\mathrm{scaleCost}\cdot |P_i|^2$.

At a fixed gain between periods $M+1$ and $2(M+1)$,
[free_drop](MandelbrotArea/RescaleFreeDrop.lean) now forces a root
$f^{a+1}(z)=0$ with $a\le M$, $|z|\le Dr$ and derivative larger than
any prescribed constant at late times. The bound on $f^M$ on the
larger disk of radius $(D^2+1)r^2$
[prevents this](MandelbrotArea/RescaleCrowdCap.lean).
Applying this to successive multiples, and using
[quiet](MandelbrotArea/RimReturnGapTubeQuiet.lean) for $d_{n-1}/d_n$,
proves the result. [Criterion.multiples](MandelbrotArea/RescaleCrowdWindow.lean)
works for any increasing family of conditions whose absence gives
the required disk bounds.

## Two generations of chains at a common scale

At an [infinitely renormalizable](HighPeriods.md) $c$ failing coverage,
take **any** infinite subsequence passing the two tests above.
[Retreat.simultaneous](MandelbrotArea/RescaleRetreatBoth.lean) gives
a **single** $A\ge1$. For every $0<\epsilon\le1$ and integer $m\ge0$,
there are arbitrarily late $n$ in that subsequence and a point $y$
with $|y-c|=Ar^2$ such that two chains cross the same annulus.
With $h=r^2/B$, the radii around $y$ are $Ar^2-h$ and $Ar^2+h$,
the step size is at most $\epsilon h$ and each chain ends within
$\epsilon h$ of the outer radius from inside. After the initial point,
one chain uses roots of $f^n$ and the other uses **only** roots of $f^i$
with $i<n-m$.

In particular [Retreat.families](MandelbrotArea/RescaleRetreatFamilies.lean)
gives, for every $N$, a $\sigma>0$ independent of $m$ and arbitrarily
late such $n$ for each $m$, with both of the following.

1. There are $N$ covering disks as above with $R=(2A+2)r^2$ and
   $s=\sigma r^2$.
2. Inside $\overline B(c,(2A+1)r^2)$ there are $N$ precritical points
   of orders below $n-m$, separated by more than $h/(2(N+1))$.

[Retreat.count_coverage](MandelbrotArea/RescaleRetreatCount.lean)
allows the requested count to be any function of the normalized radius.
The parameter gain and an upper bound on the counts still need proof
to use this test.

For the common radius, [Crowd.large](MandelbrotArea/RescaleCrowdLarge.lean)
shows that the normalized maxima of $f^n$ are unbounded on some
fixed disk along the chosen subsequence. Otherwise there would be
an eventual bound at each integer radius. Applying the criterion to
violations of the first finitely many bounds gives a contradiction.
Choose $y$ on the bounding circle with a large value. This forces the
first chain by the phase hull estimate. For the second chain use the
following steps.

* On a connected set through $c$ of size $O(r^2)$ cleared of all
  strictly earlier roots by $\eta r^2$, [local univalence](MandelbrotArea/RimReturnGapTubeInject.lean)
  and [boundedly many steps](MandelbrotArea/RescaleRetreatMove.lean)
  give $|f^n(x)-P_n|\le C r^2 |D_n|$ on the
  [entire-function hull](MandelbrotArea/RescaleRetreatShield.lean).
  The presence of terminal roots on the set is allowed.
  [Retreat.small](MandelbrotArea/RescaleRetreatLow.lean) already
  forces a chain of earlier roots for $A\ge4$ and sufficiently small
  $E_n$, with no parameter gain or failure of coverage assumed.
  Otherwise the maximum principle gives a trapping disk.
* At a point $z$ with $|f^n(z)|\le1/(16\cdot6^m)$, avoiding all
  roots of orders below $n-m$ implies [avoidance through $n-1$](MandelbrotArea/RescaleRetreatLate.lean)
  with a fixed loss depending on $m$. A second small value in the
  preceding $m$ steps gives attraction. Schwarz at each new root,
  using the earlier omissions, converts this into distance clearance.
* [Retreat.advance_set](MandelbrotArea/RescaleRetreatAdvance.lean)
  propagates this clearance from $c$ across the connected set by
  extending the part already reached by a small closed disk. The
  motion estimate on that part supplies the required small value
  whenever $r$ is sufficiently small. Along the shielded times
  $r$ tends to zero by [Retreat.shrinking](MandelbrotArea/RescaleRetreatCutoff.lean).
  Hence the hull cannot contain $y$, which forces the second chain.

## Weak derivatives and variable cutoffs

Assume $c$ has no attracting cycle and $r=|P_n|$ satisfies $r^2\le B\rho_n$.
For every fixed $M$ there is $K>0$ depending only on $B,M$ such that
[Retreat.escape](MandelbrotArea/RescaleRetreatEscape.lean) gives
$$
 E_n\le K \quad\Longrightarrow\quad
 \max_{|x-c|\le8r^2}|f^n(x)|>Mr .
$$
This holds independently of gains and coverage. Indeed the [core estimate](MandelbrotArea/RescaleRetreatPinch.lean)
bounds the displacement of $f^n$ on the disk of radius $r^2/(2B)$ by
$Cr^2|D_n|=CrE_n/2$. An outer bound on the disk of radius $8r^2$
would, by interpolation on the annulus, bound displacement on the
disk of radius $4r^2$ by $r/2$. But then $f^{n+1}$ maps $B(0,2r)$
into the closed disk of radius $3r/2$ and gives attraction.
Consequently for each $N$, [Retreat.low_disks](MandelbrotArea/RescaleRetreatSmall.lean)
forces the family of $N$ covering disks in the preceding section
with $R=18r^2$ and $s=\sigma r^2$ as soon as $E_n$ is small enough.

There is also a [variable cutoff](MandelbrotArea/RescaleSuffixTubeWindow.lean).
Fix $0<\epsilon\le1$ and $\delta>0$. For sufficiently small $E_n$,
one $y$ with $|y-c|=8r^2$ gives both chains at mesh $\epsilon r^2/B$.
The earlier chain may use just the roots of depths below $k$ for
**every** $k\le n$ such that
$$
      |P_i|\ge(1+\delta)r\qquad(k\le i<n).
$$
At a fixed cumulative gain on any infinite subsequence of shielded
returns where coverage fails, `SuffixTube.gains` gives a corresponding
conclusion along a further subsequence, with $8$ replaced by one fixed
$A\ge1$ and $1+\delta$ by a factor depending on the mesh.

### How the threshold is chosen

Suppose $|P_i|\ge r+d$ throughout $k\le i<n$. A connected set $S$
through $c$ in a fixed disk of radius $Tr^2$ has clearance $\eta r^2$
from all roots of depths below $k$. The [full estimate](MandelbrotArea/RescaleSuffixTubeRange.lean)
gives a constant $C=C(B,T,\eta)$ such that
$$
 d>16\,\mathrm{price}\,C r^2|D_n|
 \quad\Longrightarrow\quad
 |f^n(x)-P_n|\le Cr^2|D_n| \qquad (x\in\widehat S).
$$
Here `price` is the absolute constant of the [pullback estimate](MandelbrotArea/RimReturnGapChronologyPassage.lean).
The length $n-k$ does not occur in the bound.

1. Take the [least index](MandelbrotArea/RescaleSuffixTubeLeast.lean)
   $j\le k$ starting such a final interval. Any strict suffix minimum
   $|P_i|$ before $j$ satisfies $|P_i|\le|P_{j-1}|<r+d$ if $j>0$.
   It therefore remains a strict suffix minimum before $n$.
   This supplies the derivative bound at the original scale.
2. [Propagation](MandelbrotArea/RescaleSuffixTubeSpeed.lean) requires
   only $|D_i|^2 r^3\le A |P_i|$ at these suffix minima. On a path
   avoiding roots of order below $j$ use the logarithmic estimate with
   $f^i$ to the first power and the relative derivative
   $r^2(f^i)'/f^i$. A comparable omitted precritical point handles
   the other indices as in [PhaseTube](RimReturn.md#derivative-control-along-a-path).
   This gives [local injectivity](MandelbrotArea/RescaleSuffixTubeInject.lean)
   for $f^j$ and displacement at most $(C/2)r^2 |D_j|$ on $S$.
3. The [last step](MandelbrotArea/RescaleSuffixTubeThrough.lean) uses
   a univalent chart $g$ through $P_j$, with $f^{n-j}g$ univalent
   and terminal derivative at least $d/\mathrm{price}$. The hypothesis
   puts the whole displacement inside radius $|g'(0)|/32$.
   Koebe gives distortion at most two in the forward distance estimate.
   The maximum principle extends the bound from $S$ to its hull.

The [common chain argument](MandelbrotArea/RescaleSuffixTubeCommon.lean)
now applies the contrapositive at points of large growth. The separate
[local cubic bound](Cubic.md#a-local-cubic-bound-in-units-of-the-first-return-time)
controls the time of the first nearby return. The unconditional
coverage inequality still requires additional parameter estimates.
