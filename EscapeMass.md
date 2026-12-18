# From critical recurrence to a center of the same period

Write $f(z)=z^2+c$, $X_i=f^i(c)$, $D_i=(f^i)'(c)$, $q=n+1>1$.
The derivative is spatial. Let $\rho=|X_n|=|f^q(0)|$ and choose $B>0$
with $|X_i|\ge B$ for $0\le i<n$. Thus one can use the minimum of the
first $q-1$ positive distances from the critical orbit to zero.
The results below use the namespace `MandelbrotArea.Periods.Pushforward`.

## A test using distances and the period

Assume [infinite renormalizability](HighPeriods.md) in the sense of
`InfiniteReturns c`. Put $k=4\lceil\log_2 q\rceil+1$. If

$$
                 2^{74} k^8 q^{12}\rho\le B^5,
$$

then there is an attracting component $G$ of **exact period $q$**
with center $a$ and multiplier derivative of modulus $J$ at $a$ satisfying

$$
                   |c-a|J\le 288|D_q|.
$$

This is [Rings.Leap.find](MandelbrotArea/PushRingCoverage.lean).
As in [Towers](Towers.md), $\pi\le J^2 |G|$. Consequently the
[coverage inequality](MandelbrotArea/AreaDisks.lean) follows if the test
passes at unbounded periods with bounded $|D_q|$. Two versions of the
result in [PushRingLevels](MandelbrotArea/PushRingLevels.lean) have
no derivative hypothesis.

* For real $c$, use unboundedly many periods of renormalization
  at which the distance test passes. [RealDerivative](MandelbrotArea/RealDerivative.lean)
  gives $|D_q|<172/3$.
* For complex $c$, use unboundedly many levels at which the distance
  test passes and the central little filled set lies in
  $\overline B(0,B/5)$. [ClearCore](MandelbrotArea/ClearCore.lean)
  gives $|D_q|\le16$.

[Rings.obstruction](MandelbrotArea/PushRingCoverage.lean) gives the
strict reverse inequality at all sufficiently late returns with
$|D_q|\le L$ if coverage fails, for each fixed $L>0$. The
[uniform return theorem](Packing.md) produces a sequence with
$\rho\to0$ and $|D_q|$ bounded. It leaves open how $\rho$ compares
with $B$ and $q$ on such a sequence. The test alone does not establish
coverage for all infinitely renormalizable parameters.

## A lower bound on escaping area

For $|c|\le2$, write $E_m=\{z:|z|<4,\ |f^m(z)|\ge4\}$. If
$|x|\le3$, $0<r\le1$ and $|f^m(x)|>5$, then
[Rings.local_area](MandelbrotArea/PushRingArea.lean) gives
$$
          \pi r^2\le512^2 m\, |B(x,r)\cap E_m|.
$$
If $c\in M$ and $r|D_m|\ge14$, the
[estimate at the critical value](MandelbrotArea/PushLayerSlope.lean)
is $\pi r^2\le1024^2 m\, |B(c,r)\cap E_m|$.

Start with radius $t=r$ and $|f^0|\le5$ on $B(x,t)$.
Given $|f^i|\le5$ there, the next iterate has modulus at most 27.
If its modulus exceeds five somewhere, let $d$ be the infimum of the
distances of such points to $x$. Choose
$t'=\max(0,d-(t-d)/128)$. A point of modulus above five for the new
iterate can be found within distance $d+(t-d)/4$ of $x$.
[Schwarz's lemma](MandelbrotArea/PushLayer.lean) puts a disk of
radius $(t-t')/512$ around this point in the region where the new
modulus exceeds four. The disk is contained in
$B(x,t)\setminus B(x,t')$. On $B(x,t')$ the new modulus is at most five.
If there is no loss of radius take $t'=t$.

All the [disks](MandelbrotArea/PushLayerArea.lean) are disjoint and
escape persists through time $m$. [Cauchy–Schwarz](MandelbrotArea/PushLayerSum.lean)
bounds the square of the total decrease in radius by $m$ times the sum
of the squares. The final radius is zero in the first case and at most
$r/2$ by Schwarz in the second.

## Finite sums of inverse derivatives

Use $d_i=1/D_i$, $S=\sum_{i=0}^n d_i$, $W=\sum_{i=0}^n |d_i|$,
$\Delta=|S|+|d_n|$, and $H(z)=\sum_{i<n}d_i/(z-X_i)$.
The [transfer identity](TransferEstimate.md) gives
$H-f_*H=S/(z-c)-d_n/(z-X_n)$ almost everywhere.
Its integral in absolute value on $B(0,4)$ is at most $8\pi\Delta$.
Applying the [two inverse sheets](MandelbrotArea/PushSurvive.lean)
to the successive sets $\{|f^j|<4\}$ gives
[Orbit.exit_mass](MandelbrotArea/PushExit.lean),

$$
                      \int_{E_m}|H|\,dA\le 8\pi m\Delta.
$$

For $0<i<n$ we have $|X_i-c|=|X_{i-1}|^2\ge B^2$. On a disk
of radius $R\le B^2/(4W)$, [the pole at $c$](MandelbrotArea/PushCorePole.lean)
gives $|H|\ge1/(2R)$ away from the pole. Comparing the two area
bounds gives a [first test](MandelbrotArea/PushLayerFind.lean) with
$2^{66}n^4 W^4\rho\le B^5$. The [cubic theorem](Cubic.md) gives
$W\le q^4$, so $2^{66}q^{20}\rho\le B^5$ suffices as well.
The [upper bound on escaping area](MandelbrotArea/PushExitCoverage.lean)
under failure of coverage is valid at every escape time, including
times much shorter than the return.

## Using several rings to reduce the power of the period

Let $m,k\ge1$ with $2W\le2^k$ and $48k^3\le |D_m| B^2$.
[Rings.signal](MandelbrotArea/PushRingSignal.lean) proves
$$
                 B^2\le 2^{30} k^4 m^2 \Delta.
$$

1. Put $r=B^2/(8k^3)$. For $1\le i\le k$ take the circle of radius
   $i^3r+i^2r/2$ about $c$. The Cauchy derivative estimate gives
   a point on each circle with $|f^m|>5$. Apply the local area bound
   on a disk of radius $i^2r/2$ there, then the bound on the integral
   of $|H|$. This gives [points](MandelbrotArea/PushRingNodes.lean) $v_i$ with
   $$
   i^3r\le |v_i-c|\le i^2(i+1)r,\qquad
   r\,|(v_i-c)H(v_i)|\le2^{25}m^2\Delta .
   $$
2. For $\alpha_i=\prod_{j\ne i}(c-v_j)/(v_i-v_j)$ the radial
   [spacing](MandelbrotArea/PushRingFrame.lean) gives
   $$
   |\alpha_i|\le\prod_{j\ne i}\frac{j^2}{|i^2-j^2|}
   =\frac{2(k!)^2}{(k-i)!(k+i)!}\le2.
   $$
   This works for arbitrary arguments of $v_i-c$.
3. Apply Lagrange interpolation with [one extra node](MandelbrotArea/PushRingIdentity.lean)
   $y$. The exact identity is
   $$
   \sum_i \alpha_i \frac{v_i-c}{v_i-y}
          =\prod_i\frac{c-v_i}{y-v_i}.
   $$
   At $y=c$ the product is one. For all the other poles $y=X_j$
   each factor has modulus at most $1/2$. Hence the
   [error](MandelbrotArea/PushRingRemainder.lean) in approximating
   one by $\sum_i\alpha_i(v_i-c)H(v_i)$ is at most $2^{-k}W\le1/2$.
   The [triangle inequality](MandelbrotArea/PushRingEstimate.lean)
   now gives $r\le2^{27}km^2\Delta$.

If $2^{74} k^8 m^4 W^2\rho\le B^5$, this forces
$128W\sqrt{\rho/B}\le\Delta$. The [inverse disk estimate](MandelbrotArea/PushPeakDisk.lean)
gives $|d_n|\le16\rho$. Removing this term leaves
$96W\sqrt{\rho/B}\le |S|$, sufficient for
[the center construction](MandelbrotArea/PushExitFind.lean).
[Rings.locate](MandelbrotArea/PushRingFind.lean) allows any expanding
time $m$. With $m=n$ the needed expansion follows from the same
inequality and $|d_n|\le16\rho$. Substitution of $W\le q^4$ gives
the stated period test.

## Other ways to sample the same transform

* Integrating over $3<|z|<4$ gives
  [Orbit.sample_bound](MandelbrotArea/PushBandLoss.lean),
  $|\sum_{i<n}d_i P(X_i)|\le5A\Delta$ for any entire $P$ bounded
  by $A$ on the closed annulus. A [test function](MandelbrotArea/PushPeakFind.lean)
  with $P(c)=1$ and $|P(X_i)|\le1/(2q^4)$ for $0<i<n$ suffices
  when $2(2048 A q^4)^2\rho<B$. The
  [real version](MandelbrotArea/PushRealCoverage.lean) uses Chebyshev
  polynomials with $4q^4\le(1+B)^k$ and $A=11^k$.
* An [inverted circle](MandelbrotArea/PushInverseFind.lean) isolates
  the pole using a disk $B(y,4r)\subset E_m$. Put $d=|y-c|>4r$.
  Sufficient conditions besides $2\rho\le B$ and $m\ge1$ are
  $(1+L)d\le B^2$, $L\ge1$, $L^{k+1}\ge2q^4$ and
  $384m d^{k+1}q^4\sqrt{\rho/B}\le(3r)^k r^2$.

## Counting visits before escape

The following argument improves the factor $m^2$ in the signal bound.
Write $D=B(c,B^2/4)$ for a disk in the dynamical plane. If every
return to $D$ takes at least $\tau$ steps, take $N$ with $m\le N\tau$.
Then [Rings.visits](MandelbrotArea/PushRingVisits.lean) gives
$$
                B^2\le 2^{30} k^4 m N \Delta.
$$
In particular the center test becomes
$2^{74} k^8 m^2 N^2 W^2 \rho\le B^5$.

To see this, for a measurable $U$ in the disk of radius four about zero
let $C$ be the set of points whose forward orbit meets $U$, including
time zero. We have $f^{-1}C\subset C$ and
$\int_C |G|\le\int_{f^{-1}C}|H|$. Subtraction gives
$$
           \int_{U\setminus f^{-1}C}|H|
                  \le\int_C |H-G|.
$$
This controls the mass of points on their
[last visit](MandelbrotArea/PushLast.lean) to $U$.
[Slice](MandelbrotArea/PushSlices.lean) $D\cap E_m$ by first escape time
into the intervals $(j\tau,(j+1)\tau]$, $0\le j<N$. A slice cannot
meet a later iterate of itself. Applying the last visit bound to
each slice gives the required factor $N$. All the interpolation disks
lie in $D$.

There is an [orbit-only test](MandelbrotArea/PushRingDistortion.lean)
for $\tau$. For $0\le i\le n$ set
$$
       T_i=B^2\sum_{j<i}\frac{|D_j|}{|X_j|}.
$$
When $T_i\le1$ we may use $\tau=i+1$. Indeed, up to time $j\le i$
the difference between $f^j(z)$ and $X_j$ for $z\in D$ has modulus
at most $(1+T_j)B^2|D_j|/4$, by the difference of two squares.
For $j<i$ this is at most $|X_j|/2$, which excludes $f^{j+1}(z)\in D$.
A simpler sufficient condition is $4^i B\le 3$, since
$3T_i\le B(4^i-1)$.

For $m=n$ and $k=4\lceil\log_2 q\rceil+1$, the
[improved period test](MandelbrotArea/PushRingGap.lean) reads
$$
              2^{76} k^8 q^{12} \rho\le B^5(i+1)^2.
$$
Thus at any infinitely renormalizable parameter failing coverage, for
each fixed $L>0$,
$$
          \frac{k^8q^{12}\rho}{B^5}\longrightarrow+\infty
          \quad(q\to\infty,\ |D_q|\le L).
$$
Indeed the earlier minimum tends to zero by recurrence, so each fixed
$i$ eventually satisfies the simpler test. Equivalently, **any finite
upper bound on the ratio** along an unbounded sequence with bounded
$|D_q|$ proves coverage. See
[Rings.required_growth, bounded_ratio and bounded_real_ratio](MandelbrotArea/PushRingGrowth.lean).
It is unknown here whether such a bounded ratio must occur.
