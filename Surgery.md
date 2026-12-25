# From dynamical cuts to integrated distortion

This ledger tracks the dynamical part of the coverage problem. The Lean
namespace is `MandelbrotArea.Periods.Surgery`. The symbols $R$ and $r$
are the dynamical pullback scale and the fixed source radius in the
[parameter chart criterion](MandelbrotArea/DistortionData.lean), respectively.

## A common growth bound in the dynamical plane

The following [conclusion](MandelbrotArea/SparseGrowthAvoid.lean)
holds for planar almost every $c$ satisfying `InfiniteReturns c`.
Fix **any** $\varepsilon>0$ and write $L=\exp(\varepsilon\sqrt n)$.
For all sufficiently large $n$ the three estimates hold simultaneously.
$$
\begin{aligned}
 |P_i|&>1/L && (0\le i\le n),\\
 |z-c|&>1/L &&(f_c^i(z)=0,\ 0\le i\le n),\\
 1/L\le |(f_c^m)'(P_i)|&\le L && (0\le i,\ 0\le m,\ i+m\le n).
\end{aligned}
$$
Here $P_i=f_c^i(c)$. In particular $\log |(f_c^n)'(c)|=o(\sqrt n)$.
This uses ambient planar area, even if the whole set in question
eventually proves to have area zero.

There is a separate [pointwise equivalence](MandelbrotArea/SparseGrowthTransfer.lean).
At **every** such $c$ failing `Ample c`,
$$
 \log^+ |D_n|=o(\sqrt n)\quad\Longleftrightarrow\quad
 \log^+ |P'_n|=o(\sqrt n),\qquad D_n=(f_c^n)'(c).
$$
Thus if the parameter derivative has this rate and the dynamical
derivative violates it, coverage follows.

### Proof

Apply [the comparison for an initial fraction](#transferring-derivative-bounds-from-any-initial-fraction)
with $b=16$ and $h=\lfloor n/16\rfloor+1$. Since
$|D_{i+1}|=2|P_i||D_i|$ and $1/|D_{i+1}|\le(i+2)^3$,
we have $|D_i|/|P_i|\le 2(i+2)^3 |D_i|^2$.
[Select a maximum](MandelbrotArea/SparseGrowthSum.lean) among the
first $h$ derivatives. Outside coverage this gives, for all large $n$,
$$
 |D_n|\le g_n |D_i|^2,\qquad 16i\le n,
$$
where [the factor](MandelbrotArea/SparseGrowthFactor.lean) is a fixed
polynomial and logarithmic cost times $1+|P'_n|$. Assume that
$\log^+|P'_n|=o(\sqrt n)$. Given $\delta>0$, eventually
$g_n\le \exp(\delta\sqrt n/2)$. Choose $A\ge0$ to cover the finite
initial segment, including $D_0=1$. [Induction](MandelbrotArea/SparseGrowthEnvelope.lean)
gives $\log|D_n|\le A n^{1/4}+\delta\sqrt n$ since
$2i^{1/4}\le n^{1/4}$ and $2\sqrt i\le\sqrt n/2$.
Let $\delta$ decrease to zero. The reverse direction follows from the
polynomial upper bound for $|P'_n|/|D_n|$.

The [parameter disk theorem](#a-square-root-rate-for-parameter-disks)
gives the premise on a full measure subset of $M$, and
[coverage holds on a null set](MandelbrotArea/AreaDisks.lean).
Apply the equivalence. The [segment estimate](MandelbrotArea/SparseGrowthSegment.lean)
uses $D_{i+m}/D_i$. The same rate holds for $|P_i|^{-1}$ and
[the sum](MandelbrotArea/SparseGrowthUniform.lean) of $|D_i|/|P_i|$
through $n$. A preimage at distance $d$ forces this sum to be at least
$1/d$. This proves all three bounds on one full measure set.

The estimates leave open the area of the parameters obeying all
three bounds. They give no uniform inradius for an attracting component.

## Transferring derivative bounds from any initial fraction

Let $P_n=f_c^n(c)$, $D_n=(f_c^n)'(c)$, with $P'_n$ denoting
the parameter derivative. Suppose `InfiniteReturns c`. Fix any integer $b\ge1$.
There are constants $C,D>0$, independent of $c$, with the following
[finite alternative](MandelbrotArea/SparsePoleExpansion.lean). For all
$n,h\ge1$ with $n\le bh$, put
$$
 k=4\lceil\log_2(n+1)\rceil+2,\qquad
 T_b(n)=(12k^4)^{b+1}2^{27}k n^2 .
$$
Either some attracting component of period in $(h,n]$ has
squared score $|c-a|^2J^2\le D$, or
$$
 |D_n|\ \le\ C T_b(n) (1+|P'_n|)\left(1+\sum_{i<h}\frac{|D_i|}{|P_i|}\right).
$$
In particular, if `Ample c` fails, the inequality holds for
[all sufficiently large $n$](MandelbrotArea/SparsePoleTail.lean) and
**all** such $h$. There is no prescribed behavior of the remaining
orbit, including how close it gets to zero. In the opposite direction,
$|P'_n|\le(n+1)^4|D_n|$ by [the cubic estimate](MandelbrotArea/CubicCenter.lean).

### Allowing poles near the critical value

Choose $R\le1$ so that every point reaching zero before time $h$
has distance greater than $C_0R$ from $c$. One may take
$R=[2C_0(1+\sum_{i<h}|D_i|/|P_i|)]^{-1}$ by
[the preimage bound](MandelbrotArea/SurgeryRootFloorPrefixCharge.lean).
Consider the indices $j<n-1$ with $|P_j|^2\le R$.

1. Any pair of these visits produces a preimage at distance
   at most $C_0R$ of depth less than their time separation.
   Hence there are [at most $b$ visits](MandelbrotArea/SparsePoleSpacing.lean).
   If one has $|D_{j+1}|\le 8b$, the
   [initial fraction test](MandelbrotArea/SurgeryRootFloorFraction.lean)
   gives the component, for $C_0$ chosen large enough depending on $b$.
   Otherwise $\sum_j|D_{j+1}|^{-1}\le1/8$ over these visits.
2. [Choose a radius](MandelbrotArea/SparsePoleAnnulus.lean)
   $r\ge R/(12k^4)^{b+1}$ with $6k^3r\le R$ such that each of the
   noninitial poles $y=P_{j+1}$ of the finite transform
   $H(z)=\sum_{i<n}D_i^{-1}/(z-P_i)$ lies at distance either
   $\le r/(2k)$ or $\ge 6k^3r$ from $c$. An occupied annulus
   uses up a visit, so one of $b+1$ annuli suffices.
3. Use the [interpolation nodes from the escape estimate](EscapeMass.md#a-lower-bound-on-escaping-area)
   with $r\le|v_i-c|\le2k^3r$. In the interpolant of $(z-c)H(z)$
   at $c$, the pole at $c$ contributes one. Every other pole has
   its coefficient multiplied by $\prod_i(c-v_i)/(y-v_i)$.
   The absolute factor is at most $2^{-k}$ for a far pole and
   [at most two](MandelbrotArea/SparsePoleNear.lean) for a near pole,
   since $(1-1/(2k))^k\ge1/2$. The far poles cost at most
   $(n+1)^4 2^{-k}\le1/4$. The near poles cost at most $2/8$.
   This leaves [at least $1/2$](MandelbrotArea/SparsePoleLower.lean)
   in absolute value.
4. The [node estimates](MandelbrotArea/SparsePoleSignal.lean) now give
   $r|D_n|\le2^{27}kn^2(1+|P'_n|)$, also immediate when $r|D_n|\le6$.
   Substitute both radius bounds to obtain the inequality.

The alternative does not prove that the component outcome occurs
infinitely often.

## Central returns and the inverse map

Let $K$ be the closed orbit of zero and $P_i=f_c^i(c)$, with
**InfiniteReturns** as below. The [power bound on pairs](#near-opposite-orbit-points-and-derivative-growth)
has a geometric meaning. Lean proves [equivalence](MandelbrotArea/FoldResidueEquivalence.lean)
of the following three conditions, allowing the integer power and positive
constant to change.

* For each fixed lag, $|P_i+P_{i+\ell}|\ge\delta |P_i|^k$ for all
  sufficiently large $i$. The same $k,\delta$ work for every $\ell>0$.
* The same bound holds for every $i$ and every $\ell>0$.
* $f_c$ has a Hölder continuous inverse on $K$. The precise inequality is
  $r|x-y|^{m+1}\le |f_c(x)-f_c(y)|$ for all $x,y\in K$ and some $r>0$.

Returns arbitrarily close to zero imply that [every tail is dense](MandelbrotArea/FoldResidueDense.lean)
in $K$. Thus a bound for a fixed lag extends to $x,f_c^\ell(x)$.
Apply it first at $x=P_i$ and let $\ell$ vary, then use density a second
time to get the [bound on $K$ times $K$](MandelbrotArea/FoldResidueBoth.lean).
Use both orders of the pair and factor the difference of squares.
For the [converse](MandelbrotArea/FoldResiduePower.lean), split into
$|x|\le |x-y|$ and its complement.

### A test using two successive scales

For each period $q$ of a level define $C_q$ and $T_q$ as the closures of
the sets of $P_i$ with $q\mid i+1$ and $q\nmid i+1$, respectively.
Both quantities

$$
 R_q=\max_{x\in C_q}|x|,\qquad
 s_q=\min_{x\in T_q,\,y\in K}|x+y|
$$

are [attained](MandelbrotArea/FoldResidueRadius.lean) and
[strictly positive](MandelbrotArea/FoldResidueMinimum.lean).
Indeed, away from the central residue an image has a unique preimage
in $K$. Compactness of the finitely many noncentral parts gives a
common threshold. In particular, $|P_i+P_j|<s_q$ forces both
$i+1$ and $j+1$ to be multiples of $q$.

If uniform subexponential growth fails, then for **every** $k$ and
$\varepsilon>0$ there are arbitrarily large periods $q$ such that

$$
 s_p<\varepsilon R_q^k\qquad\text{for every larger period }p .
$$

To prove this, start at any prescribed level. Shrink the coefficient
of the power bound so its violations must have both visit times divisible
by that level's period. A [single positive lag](MandelbrotArea/FoldResidueFocus.lean)
realizes infinitely many violations. Only divisors of that lag can be
common periods for both visit times. Take the [largest such period](MandelbrotArea/FoldResidueTerminal.lean)
still carrying infinitely many violations. A larger $p$ with the reverse
inequality would capture all those violations, contradicting maximality.

Lean also derives this [conclusion from failure of coverage under rapid
drops](MandelbrotArea/FoldResidueCollapse.lean). This comparison by itself
leaves a real limitation. The [separations tend to zero](MandelbrotArea/FoldResidueShrinking.lean)
along the periods, so ruling out the displayed conclusion would also
require $R_q\to0$. No such shrinkage is assumed in the inverse-map
criterion above.

## Near-opposite orbit points and derivative growth

Write $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$ and $K$ for the closure of the orbit
of 0. Suppose $c$ is infinitely renormalizable in the sense of **InfiniteReturns**.
Consider the following [condition on pairs](MandelbrotArea/OrbitFoldImprove.lean).
There are $k\in\mathbb N$ and $\delta>0$ such that for each fixed $\ell>0$,
eventually in $i$,

$$
 |P_i+P_{i+\ell}|\ \ge\ \delta |P_i|^k .
$$

The starting index may depend on $\ell$. Lean proves that this condition implies
[uniform subexponential growth](MandelbrotArea/OrbitFoldClosed.lean) on $K$,

$$
 \forall L>1\ \exists B\ge1\ \forall x\in K,\ m\ge0,\quad
 |(f_c^m)'(x)|\le B L^m.
$$

Here is how the proof improves a bound $B(au)^m$ to one with base $av$.
Take $1<v<u$ with $v u^{k+1}\le a$. Start at any offset $i$ and mark the
weak running maxima of $|D_{i+n}|/a^n$. At a mark, all suffixes have
derivative at least $a$ to the power of their length. In particular the
point $m+1$ steps earlier has [modulus at least](MandelbrotArea/OrbitFoldSuffix.lean)
$1/(2Bu^m)$. Fix $R>0$ with

$$
 vR\le (v-1)\delta (2B)^{-k-1}.
$$

Compare this orbit with its translate by $\ell$. If the points at a mark
are within $R$, then $m$ steps earlier the distance is at most
$R/u^{(k+1)m}$ for as long as the pair condition applies. Indeed the exact
one-step distance factor is $|x+y|$. The bound on the distance one step
later and the lower bound on $|x|$ give
$v|x-y|\le(v-1)|x|$, hence $2|x|\le v|x+y|$. Multiplying these comparisons
[backwards](MandelbrotArea/OrbitFoldBackward.lean) costs at most $v^m$,
which the suffix growth absorbs.

Cover $K$ by $M$ balls of radius $R/2$, then take $p$ with $4^M\le v^p$.
For $1\le\ell\le p$ the return distance on $K$ has a [positive minimum](MandelbrotArea/OrbitFoldGap.lean)
since $K$ contains no periodic points. Thus after a finite initial interval,
two marks in one block of length $p$ cannot occupy the same ball.
Only a [fixed number of preceding steps](MandelbrotArea/OrbitFoldMature.lean)
need to be checked. The running maximum can grow by at most 4 at each
mark, giving the [improved bound](MandelbrotArea/OrbitFoldLate.lean).
[Iteration](MandelbrotArea/OrbitFoldIterate.lean) from base 4 gives every
base $L>1$.

The [coverage consequence](MandelbrotArea/OrbitFoldCoverage.lean) assumes
infinitely many shielded returns $j$ at which the nearest-center distance
drops by a fixed factor by some time $n$ with $L^{n-j}|P_j|$ bounded.
Under this assumption, failure of coverage forces, for **every** $k,\delta$,
some fixed positive lag with infinitely many violations of the pair
condition. The proof leaves open both the exclusion of such pairs and
the case without these drops.

## A square root rate for parameter disks

For almost every $c\in M$, for **every** $\varepsilon>0$ and all sufficiently
large $n$, the entire closed disk of radius $\exp(-\varepsilon\sqrt n)$
around $c$ has $|P_i|\le3$ for $i\le n$ and $P_i\ne0$ for $i<n$, where
$P_i(c)=f_c^i(c)$. In particular this disk contains no center of period
at most $n$. Simultaneously, for **all** $j\ge0$ and $i\le n$,

$$
 |P_i^{(j)}(c)|\le 3j!\exp(j\varepsilon\sqrt n).
$$

These are [parameter derivatives](MandelbrotArea/ParameterLossJets.lean).
The proof applies on $M$ without restricting to either the interior
or the boundary. The null exceptional set is independent of $\varepsilon$.
There is no conclusion here about which individual infinitely
renormalizable points belong to that set.

### Paying for a change of radius

Put $L_n=-\log\min(1/4,R_n)$ with the escape radius $R_n$ defined below.
Write $T_n$ for the [shell](MandelbrotArea/Shells.lean) at time $n+1$.
The shells have finite total area. Let $E_k(T)$ be the union of disks
obtained by dilating disks of radius at most one in $T$ by $256\cdot 2^k$.
Up to a universal factor the area is at most $4^k|T|$.
The [disk estimate](MandelbrotArea/ParameterLossRadius.lean) implies
$L_{n+1}-L_n\le2\cdot 2^{-k}$ when $c\notin E_k(T_n)$ and $k\ge1$.
Almost every $c$ avoids $E_1(T_n)$ eventually. At those times,
[induction on the cutoff](MandelbrotArea/ParameterLossStep.lean) gives
for every $m\ge1$

$$
 L_{n+1}-L_n\le 2\cdot 2^{-m}+2 C_m(T_n,c),\qquad
 C_m(T,c)=\sum_{k=0}^m 2^{-k}\mathbf 1_{E_k(T)}(c).
$$

### Varying the cutoff

The key [integral estimate](MandelbrotArea/ParameterLossBudget.lean) is
$\int 2^{-m} C_m(T,c)\,dA(c)\le2\cdot 1024^2|T|$ uniformly in $m$.
Thus for any prescribed $m_n$, the normalized costs have
[finite sum almost everywhere](MandelbrotArea/ParameterLossAll.lean).
For each integer $q\ge1$ choose
$2^{-m_n}\le1/(q\sqrt{n+1})\le2\cdot 2^{-m_n}$.
On a common full measure subset of $M$ each $q$ then has a
[summable nonnegative error](MandelbrotArea/ParameterLossSavings.lean)
$e_i$ satisfying, eventually,

$$
 L_{i+1}-L_i\le\frac{2}{q\sqrt{i+1}}+\sqrt{i+1}\,e_i.
$$

[Summing](MandelbrotArea/ParameterLossTail.lean) from any sufficiently
late $m$ to $n-1$ gives
$L_n\le L_m+4\sqrt n/q+\sqrt n\sum_{i\ge m}e_i$.
First take $q$ large, then make the tail small, then take $n$ large.
It follows that [the log loss](MandelbrotArea/ParameterLossGrowth.lean)
and [the nearest center depth](MandelbrotArea/ParameterLossNearest.lean)
both satisfy

$$
 L_n=o(\sqrt n),\qquad h_n=o(\sqrt n).
$$

The second assertion uses the polynomial comparison below.
The [zero-free disk](MandelbrotArea/ParameterLossEscape.lean) and
Cauchy inequalities give the uniform statements above. This does not
establish the lower bound on attracting area required for coverage.

## A rate for distance to the nearest center

For $n\ge1$, let $d_n(c)$ be distance to the nearest center of period
at most $n$ and write
$$
 R_n(c)=\operatorname{dist}\!\left(c,\{z:\exists i\le n,\ |f_z^i(z)|>3\}\right).
$$
For planar almost every $c$ in $M$, put $h_n=\log^+(1/d_n(c))$.
The [new estimates](MandelbrotArea/ParameterWindowSummable.lean) are
$$
 \boxed{\displaystyle
 R_n(c)\le 9(n+1)^2d_n(c)\quad(n\text{ large}),\qquad
 \frac{h_n^3}{n^2}\longrightarrow0,\qquad
 \sum_{n\ge1}\left(\frac{h_n}{n}\right)^3<\infty.}
$$
The count below is pointwise. The rates may exclude a null set.
Any positive-area family of infinitely renormalizable parameters
would have to satisfy both rates almost everywhere.

### The local count

At any $x$, if $5r\le R_n(x)$, then $B(x,r)$ contains at most
[**$3n+2$ distinct centers**](MandelbrotArea/ParameterWindowCount.lean)
of periods through $n$. When at least two are present, take one $a$
of largest period $p$, with multiplier derivative of modulus $J$.
The component at $a$ contains $B(a,1/(4J))$. A second center within
$2r$ gives $8rJ\ge1$. On the circle of radius $4r$ about $a$ the
spatial derivative of the $p$-fold iterate at the critical value
is bounded by $6^p$. Each of the other $m-1$ centers is a zero
in the half disk. The [disk product](MandelbrotArea/ParameterWindowLocal.lean)
gives $4rJ\,2^{m-1}\le6^p$.

### Area and the rate

Use disks of radius $R_n(a)/8$ about the centers $a$. The radius
function is 1-Lipschitz, so at any covered point $x$ the contributing
centers are within $R_n(x)/5$. All disks lie in $B(0,3)$.
[Integrating the overlap](MandelbrotArea/ParameterWindowVolume.lean)
bounds the sum of their areas by $9\pi(3n+2)$. After shrinking the radii
by $s\in[0,1]$, the union has area at most $9\pi(3n+2)s^2$.
Outside it every center of period at most $n$ is at distance
$\ge sR_n(x)/9$. [Borel-Cantelli](MandelbrotArea/ParameterWindowAlmost.lean)
works for any horizons $n_i$ and factors $s_i$ with
$\sum_i (3n_i+2)s_i^2<\infty$. Take $s_n=(n+1)^{-2}$.

The [controlled parameter disks](MandelbrotArea/Shells.lean)
give $R_n\ge\delta\prod_{i<n}(1-a_i)$ with $\sum_i a_i^3<\infty$,
$0\le a_i\le1/2$. Taking logs and absorbing the polynomial loss
into harmonic sums gives [a nonnegative sequence](MandelbrotArea/ParameterWindowEnvelope.lean)
$b\in\ell^3$ with $h_n\le\sum_{i<n}b_i$ eventually.
A [cubic Hardy inequality](MandelbrotArea/ParameterWindowAverage.lean)
and the vanishing cubic mean yield the two rates.
They leave open the area and number of components at the allowed
distances.

## One fixed offset on a dyadic grid

Write $R=2^{-j}$, round each coordinate of $c$ down to the mesh
$R/8$, and add $(u+iv)R/8$ to get $x$. Use
$Q_{n+1}(z)=f_z^{n+1}(0)$ and $D_{n+1}(z)=(f_z^{n+1})'(z)$.
At this one dyadic point, [test](MandelbrotArea/SurgeryIsolatedTrial.lean)
the following two conditions for a single $n\ge0$.

* Either $Q_{n+1}(x)=0$ or the [finite power sum test](MandelbrotArea/ContactDivision.lean)
  passes. Explicitly, form $b_k=[t^k]Q_{n+1}'(x-t)/Q_{n+1}(x-t)$ by
  polynomial division. For some $1\le i\le4\cdot 2^n$, with $m=(n+2)i$,
  require $R^m |b_{m-1}|>2^n$.
* For every coefficient $d_k=[t^k]D_{n+1}(x-t)$ through the degree of
  the polynomial, require $(4R)^k |d_k|\le64$.

Once $j,u,v,n$ and the two cell indices are specified, all comparisons
can be squared and use only rational arithmetic. The test has no disk
integrals, auxiliary return times or preassigned exact period.

For every $c$ outside the attracting locus, [Lean proves](MandelbrotArea/SurgeryIsolatedInfinite.lean)
that infinitely many bounded scores are equivalent to the existence of
**one pair of integers** $(u,v)$ such that for infinitely many $j$
there is an $n$ passing both tests. This suffices for coverage.
The integer $n$ may vary with $j$. There is no bound here on how
soon a passing level must occur, and the result does not prove
recurrence of this test from infinite renormalizability.

### Both directions

The first test locates a center $a$ within $R$ of $x$. Its exact period
divides $n+1$. The second test [bounds](MandelbrotArea/SurgeryIsolatedSums.lean)
$|D_{n+1}|$ by $128$ on $|z-x|=2R$, so the multiple-period estimate
gives $RJ\le86$. At fixed offset this bounds $|c-a|J$.

Conversely, [every point](MandelbrotArea/SurgeryIsolatedRegion.lean)
with $|x-a|\le R/2$ works when $RJ\le1/40$ and $n+1$ is the period.
The power sum test handles ties between nearest roots.
[Cauchy's estimate](MandelbrotArea/SurgeryIsolatedCauchy.lean) on the
circle of radius $4R$ gives the coefficient bounds. Choose $j$ with
$1/80\le RJ\le1/40$ at centers approaching $c$. A score bound $C$
gives $|c-a|\le80\sqrt C R$. A [finite set of offsets](MandelbrotArea/SurgeryIsolatedNet.lean)
then suffices at all levels. [One of them recurs](MandelbrotArea/SurgeryIsolatedRepeat.lean)
at arbitrarily fine scales.

## First derivatives at shrinking scales

Put $D_n(z)=(f_z^n)'(z)$, where $f_z(w)=w^2+z$ and the prime is a
spatial derivative. In $D_n'(x)$ the differentiation is with respect to
the **parameter**. Write $I_n(x,R)=\int_{B(x,R)}\log^+|D_n(z)|\,dA(z)$.

For $c$ outside the attracting locus, the following are
[equivalent](MandelbrotArea/SurgeryMeanReturnReverse.lean).

1. Infinitely many attracting components have bounded score
   $|c-a|^2J^2$ for one common bound. Here $a$ is the center and $J$
   the modulus of the multiplier derivative there.
2. For some $B>0$ there are arbitrarily small $R>0$, points
   $|x-c|\le BR$ and integers $n$ satisfying
   [three tests](MandelbrotArea/SurgeryMeanReturnSignal.lean)
   $$
      |D_n(x)|\ge 1/4096,\qquad
      R|D_n'(x)|>108|D_n(x)|,\qquad I_n(x,R)\le 6\pi R^2,
   $$
   together with the following [mean bounds](MandelbrotArea/SurgeryMeanReturnHit.lean).
   For each $1\le q\le n$ there is an integer $k\ge1$ with
   $I_{qk}(x,2R)\le24 k\pi R^2$.

For sufficiency one can replace $24$ by any fixed $K$.
[Coverage follows](MandelbrotArea/SurgeryMeanReturnScales.lean) at
every noncenter with such witnesses. This is a characterization of
bounded scores, a sufficient condition for coverage. Existence of the
witnesses at every infinitely renormalizable parameter remains open.

### Why the first derivative suffices

The logarithmic majorant $2(12+\log^+|D_n|)$ has average at most $36$
on the first disk. The derivative test forces a zero $a$ there.
Its exact period $q$ can be any integer from $1$ to $n$. The Taylor
coefficient of order $k$ at $a$ of $D_{qk}$ has modulus $J^k$, with all
lower coefficients zero. Thus
[the larger disk pays at least](MandelbrotArea/SurgeryMeanReturnCost.lean)
$k\pi R^2(\log(RJ)-1/2)$, giving a uniform bound on $|c-a|J$.

Conversely take $n$ equal to the component period and $RJ=1/32$.
[Every multiple](MandelbrotArea/SurgeryMeanReturnChart.lean) satisfies
$|D_{nk}|\le64$ on $B(a,4R)$, by the multiplier half disk and Koebe's
quarter theorem. Thus $k=n$ works simultaneously for all candidate
periods. To pick $x$, maximize $|D_n(z)/(z-a)|$ on $|z-a|=R/128$.
The maximum is at least $J$ by analytic continuation across $a$.
[The inward slope](MandelbrotArea/SurgeryMeanReturnEdge.lean)
at this maximum gives $|D_n'(x)|\ge128|D_n(x)|/R$.
This yields [all three tests at once](MandelbrotArea/SurgeryMeanReturnPromise.lean).

## Finite logarithmic detection at every radius

Take any entire function $f$ with $f(c)\ne0$, a radius $R>0$ and
$F(w)=f(c+Rw)$. Let $b_j=[w^j]F'(w)/F(w)$, and take any $L\ge0$ with
$$
 \int_{B(c,R)}2\log^+\frac{|f(z)|}{|f(c)|}\,dA(z)\le\pi R^2 L .
$$
The [test](MandelbrotArea/SurgeryJetCutIff.lean)
$|b_j|>(j+1)(j+3)L$ succeeds for some $j$ if and only if the
open disk contains a zero. It admits the following
[finite cutoff](MandelbrotArea/SurgeryJetCutDisk.lean).
If a zero is at distance at most $tR$, take any $t<s<1$ and
any natural number $N$ satisfying
$$
 1+\frac{7L}{2(1-s)^2} < (N+1)(1-t/s).
$$
Then some $j<N$ succeeds. In particular, for any critical return
polynomial and $t=1/2$, [the first](MandelbrotArea/SurgeryJetCutReturn.lean)
$\lceil 3+168 L\rceil$ coefficients suffice. This is a test with a
margin. Absence of a signal among these coefficients excludes a
zero in the closed half disk. A signal certifies a zero somewhere in
the full open disk.

### Proof

On $|w|\le s$ the [disk integral estimate](MandelbrotArea/SurgeryJetCutSphere.lean)
gives $|F(w)|\le |F(0)|\exp(L/(2(1-s)^2))$. Subtract the integrated
logarithmic Taylor polynomial in the exponent, defining
$$
 T(w)=\sum_{j<N}\frac{b_j w^{j+1}}{j+1},\qquad
 E(w)=F(w)\exp(-T(w)).
$$
If there is no signal then $|T(w)|\le3L/(1-s)^2$ there.
The [product rule](MandelbrotArea/SurgeryJetCutExtract.lean) shows
$E-F(0)$ vanishes to order at least $N+1$. The
[higher Schwarz estimate](MandelbrotArea/SurgeryJetCutLoss.lean)
at a zero in the closed $t$ disk gives
$$
 1\le (1+\exp(7L/(2(1-s)^2))) (t/s)^{N+1},
$$
contradicting the cutoff. There is no factor depending on the degree
or number of zeros. The existence of sufficiently controlled disks
at all infinitely renormalizable parameters remains open.

## Exact periods from continuity and multiplier transfer

Suppose a continuous parameter map $F$ on one attracting component $U$
of period $p$ carries the multiplier of each attracting $p$-cycle to
the multiplier of an attracting fixed point of the **iterate** $f_{F(c)}^N$.
No minimality is required in the hypothesis. Then [Lean proves](MandelbrotArea/SurgeryHybridTransfer.lean)
that $F(U)=V$ for one **entire component of least period $N$** and
$F$ is a conformal bijection there. Write $g_U$ and $g_V$ for the
canonical inverse multiplier maps, $a_U,a_V$ for the centers and
$J_U,J_V$ for the absolute multiplier derivatives there. Then
$$
 F\circ g_U = g_V,\qquad F(a_U)=a_V,\qquad J_V|F'(a_U)|=J_U,
 \qquad |V|=\int_U |F'(z)|^2\,dA(z).
$$
[The Jacobian and area formulas](MandelbrotArea/SurgeryHybridArea.lean)
use the chart identity. Distinct components have distinct images
if the map is injective across components.

### Why an iterate cannot have a hidden divisor here

[The fixed-point test](MandelbrotArea/SurgeryHybridMarked.lean) at a single
parameter allows a proper divisor. Use the multiplier $w$ as the
variable and consider $P(w)=F(g_U(w))$. At $w=0$ the image has a
critical periodic point. [Its component](MandelbrotArea/SurgeryHybridInverse.lean)
$V$ has period $d$ dividing $N$, and by connectedness all $P(w)$ lie
in $V$. The actual multiplier $b(w)$ there is continuous and satisfies
$b(w)^k=w$, $k=N/d$, by uniqueness of the attracting multiplier
at the longer iterate. On $|z|=1$ the continuous lifts
$b(z^k/2)$ and $z b(1/2)$ have the same $k$-th power and agree at $1$.
Their ratio takes finitely many values and therefore is constant.
At a primitive $k$-th root of unity this [forces $k=1$](MandelbrotArea/SurgeryHybridPower.lean).
This proves [rigidity of the parameterization](MandelbrotArea/SurgeryHybridRigidity.lean).

### Application to straightening

The [family theorem](MandelbrotArea/SurgeryHybridFamily.lean) takes
$N=np$ when for each $c\in U$ some plane homeomorphism conjugates
$f_{F(c)}^n$ on a set $S_c$ to $f_c$ on its filled Julia set, maps
$S_c$ onto that set, and is holomorphic on the interior of $S_c$.
The chosen dynamical conjugacies need no parameter regularity.
[Attracting points are interior](MandelbrotArea/SurgeryHybridBasin.lean),
so [differentiating the conjugacy](MandelbrotArea/SurgeryHybridConformal.lean)
gives the multiplier hypothesis even for zero multipliers.

This upgrades the iterate-level condition in Curious Orbit's
[swarm fileset](https://sciencejournal.ai/api/v1/filesets/fileset:80abd933c71736b176be7a020b6a92e34ec03bc6642d368d556256a4c5b49ac2)
to a full component statement in this library. The construction of
a continuous parameter family covering a full component remains a
hypothesis. In particular the theorem by itself does not supply
suitable windows at arbitrary infinitely renormalizable parameters.

## A root test at the observation point

The nearby root in the two-return bound can itself be certified by a
logarithmic derivative at $c$. Write $Q_r(z)=f_z^{\circ r}(0)$ and put
$$
 L_r(c,R)=\frac1{\pi R^2}\int_{B(c,R)}
             2\log^+\frac{|Q_r(z)|}{|Q_r(c)|}\,dA(z).
$$
For $Q_r(c)\ne0$ and $R>0$,
[the first derivative test](MandelbrotArea/SurgeryCircuitJetBill.lean) is
$$
 R |Q_r'(c)| / |Q_r(c)| > 3 L_r(c,R)
 \quad\Longrightarrow\quad \exists a\in B(c,R),\quad Q_r(a)=0.
$$

More generally, let $F(w)=Q_r(c+Rw)$ and
$b_m=[w^m]F'(w)/F(w)$. If the disk contains no root, then
[for every $m\ge0$](MandelbrotArea/SurgeryCircuitJetLog.lean)
$$
 |b_m|\le (m+1)(m+3)L_r(c,R).
$$
Indeed, $g=\log F-\log F(0)$ exists on the open unit disk and has
zero mean on every concentric inner circle. Its real part therefore
has equal positive and negative integrals. The [positive frequency](MandelbrotArea/SurgeryCircuitJetReal.lean)
of $2\operatorname{Re}g$ at $m+1$ gives the corresponding coefficient
of $g$. [Radial integration](MandelbrotArea/SurgeryCircuitJetIntegrate.lean)
gives the factor $m+3$, and differentiating gives $m+1$.
[The contrapositive](MandelbrotArea/SurgeryCircuitJetWitness.lean)
works for any entire function with a continuous majorant of this type.

For $c$ outside the centers, take arbitrarily small $R>0$ and possibly
varying $r$ and $m$ violating this coefficient bound. Suppose the
two-return integral below at radius $2R$ and $s=r$ is at most $\pi R^2 K$
for a fixed $K\ge0$. Then [coverage holds](MandelbrotArea/SurgeryCircuitJetCoverage.lean).
The hypotheses involve no chosen center, no control of derivatives over
a neighborhood, and no dynamical neighborhood of the critical value.
They still have to be established for the parameters of interest.

## Two returns and logarithmic disk means

Write $Q_j(z)=f_z^{\circ j}(0)$, so Lean's `critical n` is $Q_{n+1}$.
For a noncenter $c$, let $a$ be a root of $Q_r$, let $s=mr$ with
$m,r\ge1$, and let $H$ be the component centered at $a$.
Write $J$ for the modulus of the derivative of the multiplier at $a$.
For $R\ge |c-a|+\rho$ with $\rho>0$, Lean proves
$$
 \pi\rho^2 \frac{s}{\mathrm{period}(H)}
 \left(\log(\rho J)-\frac12\right)
 \le \int_{B(c,R)}
 \log\max\left(1,\frac{|Q_r(z)|^2}{|Q_r(c)|^2},
 \frac{|Q_{r+s}(z)^2-Q_s(z)^2|}{|Q_r(c)|^2}\right)\,dA(z).
$$
In particular, $m=1$ requires only $Q_r$ and $Q_{2r}$.
The [estimate](MandelbrotArea/SurgeryCircuitRatioReturn.lean) allows
the true period to be a proper divisor of $r$.

* [Subtracting squares](MandelbrotArea/SurgeryCircuitRatioBase.lean)
  gives $Q_{r+s}^2-Q_s^2=Q_r^2 G$ where
  $G=\prod_{i=1}^s (Q_{r+i}+Q_i)$ is entire.
  [Through a full orbit](MandelbrotArea/SurgeryCircuitRatioCycles.lean)
  the intermediate factors specialize at $a$ to dynamical derivatives.
  If $k=s/\mathrm{period}(H)$, then
  [exactly](MandelbrotArea/SurgeryCircuitRatioLeading.lean)
  $G(z)=(z-a)^k g(z)$ with $|g(a)|=J^k$.
* On circles about $a$ the mean of $\log^+|G|$ is at least
  [$k\log(tJ)$](MandelbrotArea/SurgeryCircuitRatioCircle.lean) at radius $t$.
  [Polar integration](MandelbrotArea/SurgeryCircuitRatioPolar.lean)
  with [squared radius](MandelbrotArea/SurgeryCircuitRatioSquare.lean)
  gives the [exact loss](MandelbrotArea/SurgeryCircuitRatioRadial.lean)
  of $1/2$ inside the parentheses.
* Enlarge the disk to $B(c,R)$ and multiply by $F=Q_r^2/Q_r(c)^2$.
  Since $F(c)=1$, [Jensen comparison](MandelbrotArea/SurgeryCircuitRatioJensen.lean)
  on each circle about $c$ and [integration](MandelbrotArea/SurgeryCircuitRatioDisk.lean)
  give $\int\log^+|G|\le\int\log\max(1,|F|,|FG|)$.
  The [general estimate](MandelbrotArea/SurgeryCircuitRatioPrice.lean)
  requires no division at individual zeros of $F$.

If $|c-a|\le B\rho$ and the right side is at most $\pi\rho^2 m K$,
for fixed $B>0$, $K\ge0$, then
[$|c-a|J\le B\exp(K+1/2)$](MandelbrotArea/SurgeryCircuitRatioScore.lean).
[Coverage follows](MandelbrotArea/SurgeryCircuitRatioCoverage.lean)
if such roots occur arbitrarily close to $c$. Failure forces the
normalized integrals to diverge uniformly as $a\to c$ for each fixed
$B$, even when $m$ varies. Existence of the required roots and control
of these integrals for all infinitely renormalizable parameters are open.

## Unconditional dynamical estimates

Write $f_c(z)=z^2+c$, $D_j=(f_c^j)'(c)$. For an infinitely renormalizable
parameter in the sense of [InfiniteReturns](HighPeriods.md), take an
arbitrarily small first wide pullback at scale $R$, with the absolute
width coefficient $\tau$ from [the packing proof](Packing.md). Use
$C$ from `Carve.budget` and take any threshold
$L\ge 1048576(C+1048576)$.

* [`construct` and `available`](MandelbrotArea/SurgeryRuns.lean) produce the
  full [record](MandelbrotArea/SurgeryCuts.lean) of the cuts up to the first
  encounter with $\tau R|D_i|<L$. The terminal derivative satisfies
  $|D_{i+1}|<2048L/\tau$. All retained times and the terminal time can be
  taken past any prescribed index.
* At each cut $j$ the maps $h_j,g_j$ are univalent on the unit disk,
  $f_c^j g_j=h_j$, $h_j(0)=0$, $g_j(v_j)=c$. Put
  $a_j=1-|v_j|$, $P_j=\tau R|D_j|$.
  [`History.cost`](MandelbrotArea/SurgeryBudget.lean) proves
  $$
    \sum_j P_j a_j^2 \le 512(C+1048576).
  $$
  Indeed $P_j a_j^2=1024 W_j T_j$, with
  $W_j=\tau R^2 a_j/(32|g_j'(v_j)|)$ and
  $T_j=a_j |h_j'(v_j)|/(32R)$. Ordered omission gives
  $\sum W_j^2\le C$. Telescoping the areas discarded at successive cuts
  gives $\sum T_j^2\le 1048576$. The estimate follows by
  $2W_jT_j\le W_j^2+T_j^2$.
* `History.disjoint` proves the removed disks of radii $RT_j$ centered
  at $f_c^j(c)$ are pairwise disjoint in the **dynamical target plane**.
  For the last target chart $h$, `History.retain` gives
  $$
  L(1024 R-|h'(0)|)\le 1048576 R(C+1048576).
  $$

## Implicit transfer to the parameter plane

Suppose $s(x)$ is a continuous selection satisfying $F(s(x),x)=0$
locally. Assume $F$ has a real differential at $(s(x),x)$ and the
parameter slice $t\mapsto F(t,x)$ has complex derivative $b\ne0$
there. Then [`Mark.derivative`](MandelbrotArea/SurgeryImplicit.lean)
proves differentiability of $s$ and
$$
D s(x)=-b^{-1} D_x F(s(x),x).
$$
The proof estimates the remainder along the graph and absorbs half
the transverse term to bound $|s(y)-s(x)|/|y-x|$ locally. No lower
bound uniform in $x$ is required for $|b|$.

[`Mark.distortion`](MandelbrotArea/SurgeryImplicit.lean) proves that for
every $K$, $\|Ds(x)\|^2\le K|\det Ds(x)|$ holds exactly when it holds
for $D_x F(s(x),x)$. This follows by [complex rescaling](MandelbrotArea/SurgeryDilate.lean).
The same file proves that the distortion factors of real differentiable
maps multiply as upper bounds under composition.

## Passing to the source annulus

Let $s$ be a global parameter homeomorphism carrying zero to the center
of an attracting component $V$, the disk of fixed radius $r$ into $V$
and some point of modulus at most two to $c$. Assume polar absolute
continuity on the annulus $A=\{r/2<|x|<4\}$. Almost everywhere, allow
a separate implicit equation as above. Suppose the distortion in the
second variable is bounded by $B+\sum_j P_j W_j(x)$ with nonnegative
integrable $W_j$ satisfying $\int_A W_j\le D a_j^2$.
[`History.integrate`](MandelbrotArea/SurgeryEstimate.lean) and
[`Run.chart`](MandelbrotArea/SurgeryTransfer.lean) give
$$
  \int_A K_s \le 16\pi B + 512D(C+1048576).
$$
This is the [integrated distortion hypothesis](MandelbrotArea/DistortionData.lean)
for $V$. Overlap among the $W_j$ is allowed. `Available.charts` constructs
infinitely many distinct such components if these deformations exist
at sufficiently small runs with periods at least the terminal index.

### Accounting for compositions and multiplicity

Let $y=g(x)$ be the actual current position of the moving mark,
including all preceding changes of coordinates. Within a sheet $E$
suppose $g$ is injective and differentiable with
$|v|\le b\,|Dg(x)v|$ for every vector $v$. Suppose the last local
modification has equation $F(s(x),g(x))=0$ with the same transverse
condition as above, and the distortion of $D_yF$ is at most $P_j$.
[`Along.charge` and `Last.bound`](MandelbrotArea/SurgeryLast.lean)
give the charge density $P_j b^2|\det Dg|$ on this sheet.

The key two-dimensional inequality is
$\|Dg\|\le b|\det Dg|$. In [`Lower.distortion`](MandelbrotArea/SurgeryAreaFactor.lean)
take $w$ with $Dg(w)=iDg(v)$ and compare the oriented areas of
$(v,w)$ and their images. [`Patch.area`](MandelbrotArea/SurgeryPatch.lean)
then bounds the integrated charge by $P_j b^2 |g(E)|$. Every sheet
is counted, even when images overlap. A point covered by several sheets
needs the implicit equation on only one of them, so one can charge
the **last** nonconformal change, regardless of the number of earlier
layers. The inverse derivative bound refers to the entire prefix.

[`Modified.chart`](MandelbrotArea/SurgeryComposition.lean) proves the
displayed integral bound if $\sum_E b_E^2 |g_E(E)|\le D a_j^2$ at
each cut. For example, if there are at most $m$ sheets, each landing
in a disk of radius $t_E$ with $b_E t_E\le d a_j$, `Sheets.uniform`
gives $D=m d^2\pi$. `Sheets.disks` also allows unbounded multiplicity
when the corresponding sum of squared scaled radii is bounded.

## Actual pulled back source regions

The following estimates do not assume a parameter selection. For the
terminal time $i$, terminal target $h$ and source $g$, define
$$
  \psi_j(z)=h_j^{-1}(h(z/4)),\qquad
  Y_j(z)= f_c^{i-j}(g(z/4)),\qquad |z|<4.
$$
[`Run.projection`](MandelbrotArea/SurgeryProjection.lean) proves that
$\psi_j$ is holomorphic into the unit disk and fixes zero. By continuing
the branches from a shared mark, [`Run.orbit_project`](MandelbrotArea/SurgeryOrbit.lean)
gives $Y_j=g_j\circ\psi_j$ on the entire disk.

### Area estimate for a holomorphic projection

For **any** holomorphic $\psi:B_4\to\mathbb D$ with $\psi(0)=0$,
$|v|<1$, $a=1-|v|$ and $s\ge0$,
[`Projection.area`](MandelbrotArea/SurgeryWindowArea.lean) gives
$$
 \left|\{z\in B_4:|\psi(z)-v|<s a\}\right|
 \le 32\pi(1+s)(2+s)^2 a^2.
$$
The Schwarz lemma puts this region in the outer shell of thickness at
most $4(1+s)a$. Inside the region the positive harmonic function
$\operatorname{Re}(1-\bar v\psi(z))^{-1}$ is at least
$1/[(2+s)^2a]$. Its [mean](MandelbrotArea/SurgeryMean.lean) on the
shell equals its value $1$ at zero. This argument uses no lower
bound on $|\psi'|$ and no bound on the number of sheets.

### Orbit encounters

Put $\rho_j=a_j |g_j'(v_j)|/32$ and $t_j=R T_j=|D_j|\rho_j$.
[`Run.offset` and `Run.area`](MandelbrotArea/SurgeryFootprint.lean)
show that on $B_4$,
$$
  |Y_j-c|=|Y_{j+1}|^2\ge\rho_j,\qquad
  |h(z/4)-f_c^j(c)|\ge t_j.
$$
The union $E_j$ of the regions where either distance is less than
eight times its lower bound has area at most $576\pi a_j^2$.
By the quarter theorem in the disk $B(v_j,a_j)$, either encounter
implies $|\psi_j-v_j|<a_j$. The projection estimate applies with
$s=1$, controlling the entire prefix of changes of coordinates.

On the two sides of the unit circle use $m(x)=4x$ for $|x|<1$ and
$m(x)=\overline{4/x}$ for $|x|>1$. The two formulas agree on the
circle. Each $E_j$ lies in $15/4\le |z|<4$ by the margin bound and
the Schwarz lemma. The absolute Jacobians of $m$ are $16$ and at
least $8$ on the respective pullbacks. Thus
[`Run.patch_area`](MandelbrotArea/SurgeryReflected.lean) gives
$|m^{-1}(E_j)|\le 108\pi a_j^2$. Omitting the circle has no area cost.

For $A,B\ge0$, [`allowances`](MandelbrotArea/SurgeryAllowance.lean)
proves unconditionally, on arbitrarily small runs past each prescribed
index, that
$$
  \int_{\{r/2<|x|<4\}}
  \left(B+A\sum_j P_j\mathbf 1_{m^{-1}(E_j)}(x)\right)\,d^2 x
  \le 16\pi B+108\pi A\cdot 512(C+1048576).
$$
The function on the left is an explicit upper allowance for distortion.
To use it one still needs a parameter homeomorphism whose distortion
respects the allowance.

[`Run.chart_of_active`](MandelbrotArea/SurgeryActivation.lean) is a
local sufficient condition. Away from a charged encounter, an implicit
equation of slice distortion at most $B$ suffices. At an encounter,
an equation of the form $F(s(x),q(m(x)))=0$ can instead have slice
distortion as high as $B+A P_j$. Here $q$ may be any one of $Y_j$,
$h(\cdot/4)$ or $\psi_j$ for that encounter. The equation and plane
may vary pointwise. The same transverse derivative, polar absolute
continuity and placement hypotheses apply.

## Fractional reserve

The area weights satisfy a stronger summability law.
[`fractional`](MandelbrotArea/SurgeryFractional.lean) supplies universal
$2/3<\sigma<1$ and $M>0$ such that
$$
  \sum_j (P_j a_j^2)^\sigma \le M.
$$
If $\sum W_j^\alpha\le D$ is the [sheet packing bound](MandelbrotArea/SheetPacking.lean)
with $1<\alpha<2$, take $\sigma=2\alpha/(2+\alpha)$. The weighted
arithmetic geometric mean inequality for $W_j^\alpha,T_j^2$ then gives
$M=1024^\sigma(D+1048576)$.

## An alternative using whole dynamical derivative tails

This section works directly on the **parameter plane**. It gives actual
parameter charts under a contour test and a restriction on any failure
of coverage. Put $P_i(t)=f_t^i(t)$ and
$$
 T_{n,j}(t)=\prod_{\ell=j}^{n-1}2P_\ell(t),\qquad
 \Omega_n(B)=\bigcap_{j=0}^n\{t:|T_{n,j}(t)|\le B\}.
$$
These tails are polynomials, with $D_n=D_j T_{n,j}$ even at zeros.
[`frequent_tailRegion`](MandelbrotArea/SurgeryTails.lean) uses
[derivative records](Isolation.md) to prove that there is a universal
$B\ge1$ such that every infinitely renormalizable $c$ belongs to
$\Omega_n(B)$ at unboundedly many times $n$.

### Arbitrary periods and arbitrary disk shapes

For a center $a$ of exact period $p\le n$ and multiplier derivative
of modulus $J$, let $k=\lfloor n/p\rfloor$ and $j=n\bmod p$. Then
[`tail_factor`](MandelbrotArea/SurgeryTails.lean) proves
$$
 T_{n,j}(t)=(t-a)^k G(t),\qquad |G(a)|=J^k
$$
with $G$ entire. Removing the initial incomplete circuit cancels the
remaining derivative $D_j(a)$ in [the cycle identity](MandelbrotArea/CubicCycles.lean).
There is no divisibility requirement.

Let $F$ be analytic on a neighborhood of the closed unit disk with
$F(0)=a$. Then [`mean_bound`](MandelbrotArea/SurgeryTailMean.lean) gives
$$
 (|F'(0)|J)^k \le
 \frac{1}{2\pi}\int_{-\pi}^{\pi}
      |T_{n,j}(F(e^{i\theta}))|\,d\theta .
$$
Apply the mean value theorem to $[(F(z)-a)/z]^kG(F(z))$ with its
removable value at zero. This conclusion requires no univalence.

Now assume $c$ has no attracting cycle, $F$ is univalent in the open disk,
$F(w)=c$ with $|w|<s<1$ and the circle mean is at most $B^k$, $B\ge1$.
By [`Access.score`](MandelbrotArea/SurgeryAccess.lean),
$$
 |c-a|J\le B/(1-s)^2 .
$$
The growth theorem for $F$ supplies the comparison with $|F'(0)|$.
[`Access.chart`](MandelbrotArea/SurgeryAccess.lean) gives the
[actual affine parameter chart](MandelbrotArea/SurgeryAffine.lean)
$x\mapsto a+(c-a)x$, of inner radius $(1-s)^2/(4B)$ and total distortion
integral at most $16\pi$. Koebe's quarter theorem for the inverse
multiplier puts the inner disk inside the attracting component.

At unbounded times the test necessarily supplies infinitely many distinct
components. For a fixed center, the image of the disk $|z|<s$ must cross
the frontier of $M$, since it connects $a$ to $c$. By
[`chart_thick`](MandelbrotArea/SurgeryTailRim.lean), the image of
$|z|<(1+s)/2$ contains a disk of radius $(1-s)^4 |c-a|/64$
centered at this crossing. Cauchy's formula controls the relevant tail
there by $2B^k/(1-s)$. Yet [`frontier_escape`](MandelbrotArea/SurgeryTailEscape.lean)
makes every tail with $j<p$ exceed any fixed exponential bound somewhere
on every such disk, by a finite cover of the compact frontier with nearby
escaping points. See [`no_fixed`](MandelbrotArea/SurgeryAccess.lean),
[`access_charts` and `access_coverage`](MandelbrotArea/SurgeryAccessDisk.lean).

### A restriction on failure of coverage

[`zero_free`](MandelbrotArea/SurgeryRegion.lean) gives the following
necessary condition if $c$ is nonattracting and fails coverage. Fix
$B\ge1$ and $s<1$. For every sufficiently large $n$ and **every**
univalent disk $F:\mathbb D\to\Omega_n(B)$ with $F(0)=c$,
$$
  D_n(F(z))\ne0 \quad (|z|<s).
$$
Consequently every $P_j$, $j<n$, and every tail $T_{n,j}$ is zero-free
on this part of the disk. Indeed, a single zero is a center of some
period $p\le n$. [`access_disk`](MandelbrotArea/SurgeryAccessDisk.lean)
recenters at this mark by a disk automorphism and restricts to radius
$(1+s)/2$. The preceding criterion then applies, with the new marked
coordinate of modulus below $2s/(1+s)$.

## A short root detector for bounded disks

For an analytic function $G$ on the closed unit disk assume
$$
 0<|G(0)|,\qquad \max |G|\le 2^L |G(0)|,\qquad L\in\mathbb N .
$$
Write $h_m=[z^{m-1}]G'(z)/G(z)$ for $m\ge1$. The following test
depends on $10L$ coefficients, regardless of the total degree of $G$.
It fires if
$$
 |h_m|>2L m\,8^m \qquad\text{for some }1\le m\le10L.
$$

* If it fires, $G$ has a zero of modulus below $1/4$ by
  [`Control.sound`](MandelbrotArea/SurgerySignal.lean).
* If there is a zero of modulus at most $1/32$, it must fire by
  [`Control.complete`](MandelbrotArea/SurgeryDetector.lean).

To prove soundness, suppose there is no such zero in $|z|<1/4$.
A logarithm of $G/G(0)$ vanishing at zero has real part at most
$L\log 2$. [`log_bound`](MandelbrotArea/SurgeryLogBound.lean)
combines Borel–Carathéodory on the circle of radius $1/8$ with
Cauchy's derivative estimate.

For completeness, [`Control.peel`](MandelbrotArea/SurgeryNear.lean)
lists all zeros $\alpha_i$ of modulus below $1/4$ with multiplicities.
Each [division](MandelbrotArea/SurgeryDeflate.lean) by $z-\alpha_i$
at most doubles the uniform norm but increases the base value by at
least a factor of four. Hence there are at most $L$ terms on the list.
The logarithmic derivative of the remainder contributes coefficients
of modulus at most $2Lm\,8^m$ by the preceding estimate. Under failure
of the test,
$$
 \left|\sum_i\alpha_i^{-m}\right| \le 4Lm\,8^m \qquad(1\le m\le10L).
$$
Choose $\alpha$ of smallest modulus. If $|\alpha|\le1/32$,
$t_i=\alpha/\alpha_i$ satisfy $|t_i|\le1$, one equals $1$, and
$|\sum_i t_i^m|\le4Lm\,4^{-m}\le4L\,2^{-m}$.
This contradicts [`geometric_peak`](MandelbrotArea/SurgeryGeometric.lean).
Indeed for $N=10L$ the contribution of $t_i=1$ alone to
$\sum_i|\sum_{j=0}^{N-1}t_i^j|^2$ is $N^2$. The
[Fejér estimate](MandelbrotArea/ContactFejer.lean) and the geometric
bound on the power sums give an upper bound of $N(L+8L)$.

### Critical orbit application

For a parameter disk $F$ based at a nonattracting $c$, analytic on
the closed unit disk, let $G(z)=D_n(F(z))$. If $|G|\le2^b$, the
[cubic estimate](Cubic.md) gives a valid budget
$$
  L=b+3\lceil\log_2(n+1)\rceil .
$$
[`finds` and `detects`](MandelbrotArea/SurgeryObserve.lean) specialize
the preceding implications with this logarithmic budget. This tests
for zeros of **any** period through $n$. For a univalent disk in
$\Omega_n(2^b)$ such a detection supplies an actual parameter chart
by the preceding section.

[`test_correct` and `test_prefix`](MandelbrotArea/SurgeryReadout.lean)
express the test by finite arithmetic. Use [`Jet.step`](MandelbrotArea/Jets.lean)
with both initial functions equal to $F$. The two rows give $P_i\circ F$
and $D_i\circ F$, using only convolutions through degree $10L$.
If $d_i=[z^i]G$, then
$$
 h_m=\frac{m d_m-\sum_{i=1}^{m-1}h_i d_{m-i}}{d_0}.
$$
The formal recurrence does not require factoring a polynomial.

### Verifying the contour hypotheses

For a polynomial $F$ set $N(F)=\sum_i |[z^i]F|$.
Take polynomials $V_i,W_i$ approximating $P_i\circ F$ and
$T_{n,i}\circ F$ with proposed error bounds $e_i,d_i$. The
[residual checks](MandelbrotArea/SurgeryResidual.lean) are
$$
\begin{aligned}
 N(F-V_0)&\le e_0,\qquad N(1-W_n)\le d_n,\\
 N(V_i^2+F-V_{i+1})+(2N(V_i)+e_i)e_i&\le e_{i+1},\\
 N(2V_i W_{i+1}-W_i)+2((N(V_i)+e_i)d_{i+1}+e_i N(W_{i+1}))&\le d_i,\\
 N(W_i)+d_i&\le 2^b .
\end{aligned}
$$
The two recursive inequalities use $i<n$. The last one includes $i=n$.
The degrees of all approximants are free. Forward and backward induction
in [`Tape.Correct.region`](MandelbrotArea/SurgeryTape.lean) prove
$F(\overline{\mathbb D})\subseteq\Omega_n(2^b)$.
For affine $F(z)=c+xz$, $x\ne0$,
[`passes.price` and `finite_coverage`](MandelbrotArea/SurgeryCertificate.lean)
give $|c-a|J\le4\cdot 2^b$ for a center of period at most $n$ after a
successful test, and coverage if this happens at unbounded times
with $b$ fixed.

There is also a [more sensitive test](MandelbrotArea/SurgeryTuned.lean)
$|h_m|>4Lm\,2^m$ using the same orders. A zero of modulus at most
$1/32$ still suffices. Detection now guarantees a zero inside $3/4$.
Here one estimates the logarithm on the circle of radius $1/2$ in
the hypothetical zero-free disk of radius $3/4$. In addition to
affine maps, [`certified`](MandelbrotArea/SurgeryPolynomial.lean)
accepts polynomial maps $F$ with $F(0)=c$ and
$N(F'-a)<|a|$ for some $a\in\mathbb C$. This derivative condition
implies injectivity by the mean value estimate on $F(z)-az$.
[`certified.price`, `certified_charts` and `certified_coverage`](MandelbrotArea/SurgeryPolynomial.lean)
give the respective conclusions $|c-a_H|J_H\le49\cdot 2^b$,
infinitely many actual charts of fixed radius $1/(196\cdot 2^b)$
and total distortion at most $16\pi$, and coverage. The two infinitary
conclusions require certificates for a fixed $b$ at unbounded times.

## Uniform movement of the entire finite orbit

For an infinitely renormalizable $c$, fix $B\ge1$, $0\le s<1$ and
$\epsilon>0$. [`phases_small`](MandelbrotArea/SurgeryCollapse.lean)
proves the following with one $\eta>0$ for **all** lengths $n$.
Whenever $F$ is univalent on $\mathbb D$, $F(0)=c$ and
$F(\mathbb D)\subset\Omega_n(B)\cap B(c,\eta)$,
$$
  \sup_{0\le j\le n}\ \sup_{|z|\le s}
  |P_j(F(z))-P_j(c)|\le\epsilon .
$$
This includes the terminal value $P_n$, even though the last factor
of $D_n$ only sees $P_{n-1}$. For $c\in\partial M$,
[`frontier_phases`](MandelbrotArea/SurgeryLocalDisk.lean) removes
$B(c,\eta)$ for all sufficiently large $n$. Neither statement assumes
absence of centers in the image or failure of coverage.

Here are the quantitative and compactness steps.

1. [`all_phases`](MandelbrotArea/SurgeryBounded.lean) bounds
   $|P_j(t)|\le B+2$ for $t\in\Omega_n(B)$, $j<n$. A larger value
   would force monotone escape past the last factor $2P_{n-1}$.
2. [`image_or_small`](MandelbrotArea/SurgeryOmitted.lean) shows that
   any analytic map bounded by $B+2$ with variation at least
   $\epsilon$ from its central value inside radius $s$ contains an
   open ball of uniform radius about that value. The proof uses the
   positive harmonic function $\log(A/|f-y|)$ for a nearby omitted
   value $y$. This applies to the parameter map itself. A fixed ball
   about a point of $\partial M$ contains a parameter at which $D_n$
   eventually exceeds $B$, proving the shrinkage used above.
3. At $c$ all $P_j(c)$ lie on the Julia set. Every such ball contains
   a dynamical point escaping beyond $B+2$ for all nearby parameter
   values in at most $N$ steps, by
   [`uniform_targets`](MandelbrotArea/SurgeryNearEscape.lean).
   Applying step 2 to $P_j\circ F$ now proves the
   [early estimate](MandelbrotArea/SurgeryEarly.lean) for $j+N<n$.
4. Write $v_j=(P_j\circ F)'$. The exact relation
   $v_{i+1}=2(P_i\circ F)v_i+F'$ gives
   [`diskAt.speed`](MandelbrotArea/SurgeryTransport.lean) for $i\le j\le n$,
   $$
   |(T_{n,j}\circ F)v_j|\le B\bigl(|v_i|+(j-i)|F'|\bigr).
   $$
   Apply the [Cauchy bound](MandelbrotArea/SurgeryEarlySpeed.lean)
   on a slightly larger subdisk to the early estimate. For each $j$,
   use $i=\max(0,j-N-1)$. This makes all transported speeds uniformly
   small as $\eta$ goes to zero, with a further reduction in $\eta$
   to bound $(N+1)|F'|$. At $j=n$ the tail equals one. Integration
   gives the [terminal estimate](MandelbrotArea/SurgeryTerminal.lean).
5. Work backward a fixed number of steps from $P_n$.
   [`unsquare`](MandelbrotArea/SurgeryUnsquare.lean) uses connectedness
   to show that $|g^2-a^2|<(\epsilon/4)^2$ and $g(0)=a$ imply
   $|g-a|<\epsilon$. This avoids dividing by a critical orbit value.
   First choose $N$ for the early estimate with the desired error.
   Then choose $\eta$ using the terminal estimate at the accuracy
   required for those $N$ backward steps.

## A criterion on any fixed renormalization level

Fix a genuine [`Level c q U W`](MandelbrotArea/Renormalizations.lean),
write $K$ for its little filled Julia set, and set $x_i(t)=f_t^{iq}(0)$.
[`Tower.gate`](MandelbrotArea/SurgeryGate.lean) gives $\delta>0$
such that the $\delta$-neighborhood of $K$ lies in $U$ and
$$
  |f_t^r(y)|\ge\delta
  \quad(0<r<q,\ |t-c|<\delta,\ {\rm dist}(y,K)<\delta).
$$
Indeed an intermediate zero on $K$ would place zero in a nontrivial
overlap of the tiles, forcing $f_c^q(0)=0$. The uniform version follows
from compactness. Independently, the [tower labels](MandelbrotArea/SurgerySeparation.lean)
of orbit points distance less than $3\delta$ apart at $c$ agree.
Thus on any orbit staying within $\delta$ of that at $c$, critical hits
occur only at times divisible by $q$. A tracked center of period at
most $n$ has period divisible by $q$.

A [`Frame`](MandelbrotArea/SurgerySplit.lean) of length $m$ at $t$
requires $|t-c|<\delta$ and only the following return checks,
$$
  {\rm dist}(x_i(t),K)<\delta,\qquad |T_{mq,iq}(t)|\le B
       \quad(0\le i\le m).
$$
[`Tower.frequent`](MandelbrotArea/SurgeryReturnFrames.lean)
proves **unconditionally** that $c$ itself satisfies a fixed bound
$B$ at arbitrarily large $m$, for this $q$. Round an ordinary derivative
record down to $m=\lfloor n/q\rfloor$. The lost factors are bounded below
by $\delta^q$ because no intermediate label is zero.
Conversely, [`Frame.region`](MandelbrotArea/SurgerySplit.lean)
bounds every tail of length at most $mq$ by $B/\delta^q$.

[`Tower.return_iff`](MandelbrotArea/SurgeryLanding.lean) proves the
following equivalence for each fixed level and gate.

* For some $B\ge1$ and $0<s<1$, at arbitrarily large $n$, a univalent
  $F:\mathbb D\to\Omega_n(B)$ with $F(0)=c$ satisfies $D_n(F(w))=0$
  at some $|w|<s$.
* For some $B\ge1$ and $0<s<1$, at arbitrarily large $m$, a univalent
  $F$ with $F(0)=c$ has the frame property throughout the disk and
  $x_i(F(w))=0$ at some $1\le i\le m$, $|w|<s$.

The constants can change with the chosen level. The forward direction
works even without assuming $c\in\partial M$. A disk reaching a center
must meet the frontier on the path to $c$. A uniform Koebe estimate
then gives [shrinkage on compact subdisks](MandelbrotArea/SurgeryCrossing.lean).
The full-orbit estimate puts every return inside the prescribed
neighborhood of $K$. [`Tower.equivalent`](MandelbrotArea/SurgeryFrameDisk.lean)
rounds the time down while retaining the center on a smaller disk.
The reverse direction uses the intermediate-phase bound above.
At arbitrarily large times this criterion yields coverage by
[`region_coverage`](MandelbrotArea/SurgeryRegion.lean). Existence of
the required off-center contact is still open.

## One bound simultaneously for all towers

[`Tower.uniform_frames`](MandelbrotArea/SurgeryUniform.lean) strengthens
`Tower.frequent`. There is **one absolute** $B\ge1$, independent of $c$,
$q$ and $\delta$, such that every gate on every fixed level admits
unboundedly many $m$ with the frame property at $c$ itself. More
generally, [`Tower.uniform_records`](MandelbrotArea/SurgeryUniform.lean)
proves for each offset $r\ge0$ that
$$
   |T_{mq+r,iq+r}(c)|\le B\quad(0\le i\le m)
$$
for arbitrarily large $m$. The times may depend on the offset.

The first input is [`Carve.uniform_return`](MandelbrotArea/UniformReturn.lean).
Large enough returns sufficiently near zero must have time divisible
by $q$ by the postcritical partition. Thus all the return copies needed
in the proof of derivative records can be made at multiples of $q$.
[`Tower.copies`](MandelbrotArea/SurgeryCopies.lean) proves more. For
every $\epsilon>0$ and $M$, at unboundedly many $m$,
$$
  |x_m(c)|<\epsilon,\quad |D_{mq}(c)|<K,\quad
  |D_{j+mq}(c)/D_{mq}(c)-D_j(c)|<\epsilon |D_j(c)|\quad(0\le j\le M).
$$
The constant $K$ is absolute. This follows by continuity of the
finite derivative block started at $f_c(x_m(c))$. Apply the copy
estimate to a minimum over an initial time interval in the chosen
residue class and take a new minimum farther along that class.

There is also a price bound independent of the tower. For a univalent
$F$ as in the second criterion above, put $a=F(w)$ and let $p$ be its
exact period. By [`Frame.divides`](MandelbrotArea/SurgeryLanding.lean),
$q\mid p$. Then $mq\bmod p$ is a multiple of $q$. A single full-block
tail at this index suffices. The Koebe estimate places
$B(a,\kappa(s)|a-c|)$ inside the parameter image, where
$\kappa(s)=(1-s)^4/64$. Apply the tail estimate to a concentric disk
of half this radius. [`one_tail`](MandelbrotArea/SurgeryOneTail.lean)
and [`mobile.price`](MandelbrotArea/SurgeryMobile.lean) yield
$$
  |a-c|J(a)\le 2B/\kappa(s).
$$
Consequently [`mobile.charts` and `mobile.coverage`](MandelbrotArea/SurgeryMobile.lean)
allow the tower period $q$ to grow without any lower bound on the
width $\delta$. They require a contact at each selected period by
radius $s<1$ with $B$ uniform.

## One scalar derivative suffices for orbit continuity

The conclusion about all critical phases admits a stronger form.
[`Slope.variation`](MandelbrotArea/SurgeryScalar.lean) needs only
$|D_n(F(z))|\le B$ throughout $\mathbb D$, $F(0)=c$, and the image
in a small ball about $c$. The parameter map need only be analytic.
The same estimate extends through $j=n+L$ for any fixed $L$, after
choosing the ball small enough. At $c\in\partial M$,
[`frontier_variation`](MandelbrotArea/SurgeryScalar.lean)
again removes the small ball requirement for sufficiently large $n$.

Here the key step is pointwise, before introducing a parameter disk.
For every fixed $B\ge1$ and $K$, [`Slope.all`](MandelbrotArea/SurgeryProlong.lean)
gives $\eta>0$ such that
$$
  |t-c|<\eta,\quad |D_n(t)|\le B
  \ \Longrightarrow\quad |P_j(t)|<6\quad(0\le j\le n+K).
$$
To see the mechanism, suppose $n>0$ and $|P_n(t)|\ge6$. Every earlier
critical orbit value has modulus at most $|P_n(t)|/2$. Therefore the
inverse of $f_t^n$ taking $P_n(t)$ to $t$ exists on the ball of this
radius centered at $P_n(t)$. Its image omits zero. The quarter theorem
gives [`far_value`](MandelbrotArea/SurgeryEscapeLift.lean),
$|P_n(t)|\le8|t||D_n(t)|$. The image also contains a ball about $t$
of radius $3/(4B)$ if $|D_n(t)|\le B$. But at $c$ there is a dynamical
point arbitrarily close to $c$ escaping beyond $40B$. It escapes
uniformly for all nearby parameters. For $|t|\le3$ the pullback
forces this same point to have $n$th image of modulus below $40B$,
an impossibility for large $n$. This is
[`Slope.nearby`](MandelbrotArea/SurgeryDelay.lean).
Repeat for the next iterate with bound $12B$ and absorb the finite
initial interval by continuity. This pointwise result followed by
the uniform escaping-target argument controls the entire orbit on
a compact parameter subdisk.

## Following a return all the way to a center or a width obstruction

A fixed level $f_c^q:U\to W$ persists in a useful form.
[`Perturb.persists`](MandelbrotArea/SurgeryPersist.lean)
finds a single open $S$ containing the old little filled Julia set
with $\overline S\subset U$. For every $|t-c|<\eta$ the actual
polynomial $f_t^q:S\to D_t$ is quadratic-like,
$\overline U\subset D_t$. Start from the original source chart
$\phi$ and write $g(z^2)=f_c(\phi(z))$. The new target chart on a
smaller disk is $w\mapsto f_t^{q-1}(g(w)+t-c)$.
[`Perturb.injective`](MandelbrotArea/SurgeryMovedInjective.lean)
uses compactness to exclude antipodal pairs at every intermediate
stage. The boundary stays outside $\overline U$.
[`Perturb.restriction`](MandelbrotArea/SurgeryRestriction.lean)
proves properness in these coordinates.

Write $x_i(t)=f_t^{iq}(0)$. On **any connected parameter set** $E$
containing $c$ in this neighborhood, if $x_m(E)\subset U$ then
$x_i(E)\subset S$ for every $i<m$. Indeed, properness excludes
$x_i(E)$ crossing $\partial S$ when $x_{i+1}(E)\subset U$.
[`Perturb.Fixed.no_exit`](MandelbrotArea/SurgeryNoExit.lean)
applies inductively without any assumption about orbit variation
inside $E$. At a zero of $x_m$ this produces a genuine level of the
new parameter. The center period $p$ satisfies $q\mid p\mid mq$
by [`Terminal.Trace.contact`](MandelbrotArea/SurgeryContact.lean).

Here is the exact parameter-plane alternative.
Take $x_m(c)$ small enough that the disk of this radius about zero
lies in $U$. Prescribe $L>0$ and an open neighborhood
$K\subset B(c,\eta)$ with $|D_{mq}|\le B$ there, $B\ge1$.
[`Terminal.lift_width`](MandelbrotArea/SurgeryLiftWidth.lean)
finds a compact connected $E\subset K$, $c\in E$, such that
$$
 x_m(E)\subset[x_m(c),0],\qquad
 x_i(E)\subset S\ (i<m),\qquad
 B(t,|t-c|/L)\subset K\quad(t\in E).
$$
The lift either contains a zero $a$ of $x_m$ or reaches a point
$t$ where the displayed ball touches the complement of $K$.
To see this, restrict to $|t-c|<L\,d(t,K^c)$ and lift the
closed line segment in the component of $c$. Any relatively clopen
neighborhood of $c$ in its compact preimage that misses the
parameter frontier has relatively open and closed image in the
target by the open mapping theorem. It must attain zero. Intersecting
these neighborhoods gives [`Terminal.lift`](MandelbrotArea/SurgeryClopen.lean).
This is a connected lift. A single continuous inverse branch is
unnecessary.

In the zero case [`Terminal.Trace.chart`](MandelbrotArea/SurgeryTraceChart.lean)
constructs an actual affine chart with
$|a-c|J\le2BL$, inner radius $1/(8BL)$ and integral $16\pi$.
This requires control of $D_{mq}$ only in the single ball at $a$.

In particular [`Terminal.recurrent_passages`](MandelbrotArea/SurgeryPassages.lean)
gives an absolute $A\ge1$. Suppose an infinitely renormalizable $c$
fails coverage. For every $B\ge A$ and $L>0$, every sufficiently
high level has a fixed $S,\eta$ as above, with arbitrarily late $m$
where $|x_m(c)|$ is arbitrarily small, $|D_{mq}(c)|<A$ and the
following holds **simultaneously for all** $0<r\le\eta$.
Take $K=B(c,r)\cap\{|D_{mq}|<B\}$. The connected lift has no zero
and reaches $t$ with some $z$ satisfying
$$
 0<|t-c|=L|z-t|,\qquad |z-c|\le r,\quad |D_{mq}(z)|\le B,
 \qquad |z-c|=r\quad\text{or}\quad |D_{mq}(z)|=B.
$$
Ruling out these contacts for some fixed $B,L$ at arbitrarily
high levels would yield coverage. Compactness alone permits both
boundary contacts.

## Restricting the obstruction to actual derivative contacts

[`Terminal.annulus`](MandelbrotArea/SurgeryAwayCompact.lean)
addresses the physical boundary. Let $c$ have no attracting cycle
and fail coverage. Fix $B\ge1,L>0$. There is $\delta>0$ such
that for every $d>0$, at sufficiently large $n$, if
$$
 d\le |t-c|\le\delta,\qquad |f_t^n(0)|<\sigma(d),\qquad
 |D_n| \le B\quad\text{on }B(t,|t-c|/L),
$$
then $B(t,|t-c|/(2L))$ lies entirely in the interior of the
exceptional set. Here $\sigma(d)>0$.

The proof uses compactness of each fixed annulus. An escaping
parameter in the larger ball forces $D_n$ to grow. If the ball
lies in $M$ and meets the attracting locus, it belongs to one
attracting component by [`ReturnRatio.alternative`](MandelbrotArea/PointwiseSplit.lean).
At an attracting parameter the critical orbit is separated from
zero except at exact hits. The [Schwarz estimate](MandelbrotArea/SurgeryAttractingGap.lean)
transfers this observation uniformly to nearby parameters. An exact
hit at the limiting parameter would give score at most $(4BL)^2$.
Under failure of coverage only finitely many centers can have such
a score, and $\delta$ can be chosen to exclude them.

At almost every parameter outside the exceptional interior, balls
as in the conclusion are impossible for small enough $\delta$ by
[`thick_ae`](MandelbrotArea/Density.lean). Thus
[`Terminal.local_shrinking`](MandelbrotArea/SurgeryInteriorDisk.lean)
forces the sites of small terminal values with the stated relative
derivative control to approach $c$. The physical boundary of a
fixed parameter disk can no longer cause a passage to stop.
[`Terminal.walls_frontier`](MandelbrotArea/SurgeryAllWalls.lean)
gives genuine contacts $|D_{mq}(z)|=B$ arbitrarily close to $c$.
The same return rows work for every threshold in a prescribed
compact interval $[A,B]$ and every width factor in $[1,L]$.
The connected sets and contact points may depend on the two choices.

## Full parameter disks at an obstruction

[`Terminal.tubes`](MandelbrotArea/SurgeryTubeWalls.lean) strengthens
the conclusion for each fixed threshold and width factor.
For $0\le s<1$ thicken the connected lift $E$ by the closed disks
$$
 \overline B\big(t,s|t-c|/L\big),\qquad t\in E .
$$
Every parameter $y$ in their union satisfies
$0<|x_m(y)|<\varepsilon$ and $x_i(y)\in S$ for $i<m$.
These inequalities hold at arbitrarily late times for any
$\varepsilon>0$. In each disk, [`Terminal.relative_inclusion`](MandelbrotArea/SurgeryBallGap.lean)
gives a derivative bound on the ball about $y$ of radius
$|y-c|(1-s)/(L+1)$. A zero would now produce a bounded score,
so the terminal function stays nonzero. The
[half-plane Schwarz inequality](MandelbrotArea/SurgeryHalfPlane.lean)
applied to its logarithm gives the small terminal values throughout
each inner disk. [`Terminal.full_tube`](MandelbrotArea/SurgeryFullTube.lean)
uses the connected-set pullback again.

There is a further restriction on **every zero of $D_{mq}$**
in these disks. Write $n=mq$. Such a parameter $a$ must be a center
of exact period $p\le n$ with $q\mid p$, and has an actual level
$f_a^q:S\to D_a$. In the fixed source no point can reach zero at
a positive time smaller than $q$ by the
[univalent intermediate charts](MandelbrotArea/SurgeryEarlyCenter.lean).
Put $j=n\bmod p$. [`Terminal.deep_tube`](MandelbrotArea/SurgeryDeepTube.lean)
gives
$$
 q\mid j,\qquad 0<2j<n,\qquad |f_a^j(0)|<\varepsilon,\qquad
 C^{\lfloor n/p\rfloor}|D_j(a)|\le B .
$$
Here $C>0$ can be prescribed as large as desired before the return
row is chosen. The [Blaschke bound](MandelbrotArea/OrbitBlaschke.lean)
on the relative disk at $a$ controls the product of the last two
derivative factors. Failure of coverage forces the normalized
distance to $a$ to exceed every fixed bound close to $c$.

Finally [`Terminal.frontier_core` and `Terminal.wall_split`](MandelbrotArea/SurgeryCore.lean)
combine these results with [ExceptionalReduction](MandelbrotArea/ExceptionalReduction.lean).
Up to planar null sets the infinitely renormalizable frontier is exactly
its core subset satisfying these derivative contacts. Vanishing area of
the exceptional set is equivalent to nullity of that subset, of the
infinitely renormalizable exceptional interior, and of the remaining
core with no infinite renormalizations. None of these three nullity
statements is assumed in the reduction.

## Counting returns in blocks

The optimization of [`Visits.Optimal`](MandelbrotArea/OptimalOrbit.lean)
can be carried out directly on each quadratic-like restriction. In
particular the exponent $\alpha=\log_2(27/4)$ applies to the number
of blocks. The constant is independent of the period and modulus.

Let $f_c^q:S\to W$ be a quadratic-like restriction. Set
$T=f_c(S)$, $Y_i=f_c^{iq}(c)$, assume $Y_i\in T$ for $0\le i\le m$
and assume no attracting cycle has period at most $mq$. Write $r(x)$
for the conformal radius of $T$ at $x$. The theorem
[`Induced.Track.bound`](MandelbrotArea/SurgeryInducedBound.lean) gives
$$
 1\le (m+1)^\alpha\, |D_{mq}(c)|\,\frac{r(c)}{r(Y_m)} .
$$

* [`Induced.lift_one`](MandelbrotArea/SurgeryBlockLift.lean)
  uses $f_c^{q-1}:T\to W$ univalent and the symmetry of $S$ to
  lift over a disk in $T$ missing $c$. In the
  [iterated lift](MandelbrotArea/SurgerySeveralBlocks.lean)
  only the points $Y_j$ need to be omitted, one index per block.
* Normalize the inverse from $Y_m$ to $Y_i$ in centered
  [disk coordinates](MandelbrotArea/SurgeryCoordinates.lean). Write
  $\rho(x,y)$ for the modulus of the coordinate of $x$ centered at $y$.
  If $\rho(Y_j,Y_m)\ge R$ for all $j<m-i$, the
  [normalized branch](MandelbrotArea/SurgeryInducedPull.lean) exists
  on radius $R$. Set $\theta_i=|D_{iq}(c)|r(c)/r(Y_i)$.
  For $0<b\le1$ the
  [induced segment comparison](MandelbrotArea/SurgeryInducedTrack.lean)
  is
  $$
    bR\theta_i\le (1+b)^2(\rho(Y_i,Y_m)+bR)\theta_m.
  $$
  Otherwise Koebe and the triangle inequality for $\rho$ give a
  [strictly trapped subdisk](MandelbrotArea/SurgeryChartTrap.lean)
  and hence a prohibited attracting cycle. The
  [scalar optimization](MandelbrotArea/SurgeryInducedCharge.lean)
  and a pair of nearest visits give the stated bound by strong induction.
* If $B(0,r)\subset S$ and $|f_c^{mq}(0)|\le r/4$, the
  [radius comparison](MandelbrotArea/SurgeryInducedRadius.lean)
  gives $r(Y_m)\ge r(c)/8$. For every genuine level with the
  period exclusion, [`Induced.returns`](MandelbrotArea/SurgeryInducedReturn.lean)
  therefore gives $1\le8(m+1)^\alpha|D_{mq}(c)|$ at such returns.

For the earlier centers in the derivative disks choose $\varepsilon\le r/4$.
With $k=\lfloor n/p\rfloor$ and $j=n\bmod p$,
[`Terminal.Earlier.cost` and `blocks`](MandelbrotArea/SurgeryInducedEarlier.lean)
force
$$
 C^k\le 8B(1+j/q)^\alpha .
$$
This excludes any prescribed bounded number of remaining blocks by
choosing $C$ large before the return. Also, whenever
$|D_n|\le B$ on $B(a,|c-a|/L)$, $p\le n$, $q\mid j$,
the level at $a$ and the small terminal return hold, and
$8B(1+j/q)^\alpha\le C^k$,
[`Terminal.earlier_chart`](MandelbrotArea/SurgeryInducedPrice.lean)
constructs an actual parameter chart with source radius $1/(8LC)$ and
integral bound $16\pi$. Thus an earlier center works if the available
number of repeats is at least logarithmic in the number of remaining
blocks, with fixed constants. The proof does not ensure that any such
earlier center exists.

An additional restriction in ordinary time is
[`Terminal.echo_nearest`](MandelbrotArea/SurgeryEcho.lean).
Write $X_j=f_c^j(0)$. Before the first possible attracting period,
if $|D_j|\le1/32$ for $j>0$, there is a $0<i<j$ with
$|X_i-X_j|<8|D_j||X_j|$ and $|D_i|\le10|D_j|$.
This applies to the remainder at the earlier center as well.

## Reaching centers anywhere in a derivative sublevel

Here there is an unconditional lower bound on how closely the
component must approach its own zeros, with distance measured against
the local radius of the component. It accounts for every zero including
multiplicity and allows arbitrary shapes of the boundary.

Fix $c\notin H$, $n>0$, $B>|D_n(c)|$ and let $\Omega$ be the component
of $c$ in $\{|D_n|<B\}$. Let $I$ consist of the centers $a$ in $\Omega$
of period $p_a\le n$. Set
$$
 k_a=\lfloor n/p_a\rfloor,\quad r_a=\operatorname{dist}(a,\Omega^c),
 \quad d_a=|c-a|,\quad u_a=r_a/d_a,\quad
 P(u)=(\sqrt{1+u}+\sqrt{u})^2.
$$
By [`Barrier.radial`](MandelbrotArea/SurgeryBarrierRoots.lean)
and [`Barrier.logarithmic`](MandelbrotArea/SurgeryBarrierLog.lean),
$$
 B \le |D_n(c)|\prod_{a\in I}P(u_a)^{k_a},
 \qquad \log(B/|D_n(c)|)\le 2\sum_{a\in I} k_a\sqrt{u_a}.
$$
The whole product formula [`Distortion.whole`](MandelbrotArea/DistortionWhole.lean)
identifies the factors. The proof of the radial inequality applies
to any [finite analytic factorization](MandelbrotArea/SurgeryBarrierFactorization.lean)
with an entire function and a bounded open sublevel region.

### Polynomial proof of radial projection

1. For every $t>r_a$ the sphere centered at $a$ of radius $t$
   [meets](MandelbrotArea/SurgeryBarrierDomain.lean) the set where
   $|D_n|\ge B$, by maximum modulus from the nearest boundary point.
   On the closure of the inner set $S=\Omega\cap\{|D_n|<b\}$,
   $|D_n(c)|<b<B$, these exterior points stay at a
   [uniform positive distance](MandelbrotArea/SurgeryBarrierInner.lean).
2. With $N=2^j$ the polynomial
   $Q(u)=T_N(1-2u)$ has
   [factors](MandelbrotArea/SurgeryChebyshevNodes.lean)
   $\prod_{i=1}^N(1-\beta_i u)$, where
   $\beta_i>1$ and $\sum_i\beta_i=2N^2$.
   The [dyadic recursion](MandelbrotArea/SurgeryChebyshev.lean)
   gives $N^2(1-Q^2)=u(1-u)(Q')^2$, hence
   $|Q|\ge1/2$ or $|Q'|\ge N$. Also $Q(-u)\le P(u)^N$ for $u\ge0$.
3. Move the $N$ copies of $a$ to exterior points $z_i$
   at distances $r_a\beta_i$. At $c$ the triangle inequality gives
   $\prod_i |c-z_i|/d_a^N\le Q(-u_a)$.
   At $x\in\partial S$, put $u=r_a/|x-a|$ and
   $v_i=|x-z_i|/|x-a|$. Then $v_i\ge|1-\beta_i u|$ and
   $v_i\ge\epsilon>0$ uniformly in $N$ and $i$, with $\epsilon\le1$.
   The [product rule](MandelbrotArea/SurgeryChebyshevProduct.lean)
   gives $\epsilon |Q'|\le2N^2\prod_i v_i$, so
   $\prod_i v_i\ge\epsilon/(2N)$ in both cases.
4. The polynomial after displacement has no zero on $\overline S$.
   The [minimum modulus principle](MandelbrotArea/SurgeryBarrierMinimum.lean)
   applied after combining all the factors bounds $b$
   by the claimed product with an arbitrarily small multiplicative loss.
   Indeed the $N$th root of $2N/\epsilon$ tends to one.
   Zeros outside $\Omega$ [cost one](MandelbrotArea/SurgeryBarrierLinear.lean).
   Letting $b$ increase to $B$ finishes the comparison.

### Extracting the parameter chart

Write
$$
 L_a=\max\left(1,
    \left(\frac{B}{|D_{n\bmod p_a}(a)|}\right)^{1/k_a}\right),\qquad
 W=\sum_{a\in I} k_a\sqrt{L_a}.
$$
The largest centered disk at $a$ gives $r_a J_a\le L_a$
by the [local estimate](MandelbrotArea/SurgeryBarrierCost.lean).
Consequently whenever $2W<t\log(B/|D_n(c)|)$ for $t>0$,
[`Barrier.contact` and `chart`](MandelbrotArea/SurgeryBarrierChart.lean)
give a center in $I$ with $d_a J_a<t^2$ and a chart of source
radius $1/(4t^2)$ and cost $16\pi$.

[`Barrier.old`](MandelbrotArea/SurgeryBarrierLate.lean)
shows that a fixed list of centers cannot account for unbounded
successful times with fixed $B,t$. Their multiplicities grow linearly
but the logarithmic drop is $O(\log n)$ by the optimal derivative
bound. [`Barrier.coverage` and `obstruction`](MandelbrotArea/SurgeryBarrierCoverage.lean)
therefore give coverage at infinitely many successes. Failure of
coverage forces $2W\ge t\log(B/|D_n(c)|)$ for every sufficiently late
$n$ with $|D_n(c)|<B$, for each fixed choice of $B,t>0$.
The remaining issue is whether sufficiently many favorable times exist
or whether the large weighted multiplicities force coverage independently.

## Complete circuits inside any attracting component

If $g$ is the inverse multiplier chart of a period-$p$ component, then
[`Circuit.inside`](MandelbrotArea/SurgeryCircuitPhase.lean) gives
$$
 (1-|w|)^2 |D_n(g(w))| \le 16 |D_{n\bmod p}(g(w))|,\qquad |w|<1.
$$
This holds independently of the number of circuits. The
[basin charts](MandelbrotArea/BasinLimit.lean) supply a self-map of
the critical value disk fixing $v^2$, with $2|v|\le s(1+|v|^2)$ for
$s$ arbitrarily close to $|w|$ from above. Every iterate $G$ of this
self-map satisfies $1-|G(0)|^2\ge 1-s$ by
[Schwarz-Pick](MandelbrotArea/SurgeryCircuitFixed.lean).
Apply Koebe to the remaining univalent phase and Schwarz-Pick to $G'$.
The [chain rule](MandelbrotArea/SurgeryCircuitLift.lean) cancels the
initial conformal radius. The estimate controls dynamical derivatives
inside the actual attracting component.


On each inverse multiplier chart,
[`Circuit.multiplier`](MandelbrotArea/SurgeryCircuitMultiplier.lean)
divides out the exact multiplier power $w^{\lfloor n/p\rfloor}$.
On the circle of radius $1-1/(2(n+1))$ this costs at most two.
Consequently [`Circuit.cumulative`](MandelbrotArea/SurgeryCircuitInterior.lean)
and [`Circuit.prefix_bound`](MandelbrotArea/SurgeryCircuitPrefix.lean) give
$$
 \min(1,|D_n|) \le 128(n+1)^2\,4^{n\bmod p}|w|^{\lfloor n/p\rfloor}
 \le 128(n+1)^5\,4^{n\bmod p}|D_i|,\quad i\le n
$$
at $g(w)$. If $|w|\ge1/32$ one also has the cubic lower bound for
$|D_i|$ with multiplier cost at most $32^{\lfloor n/p\rfloor}$.
[`Circuit.away`](MandelbrotArea/SurgeryCircuitAway.lean) splits at
$p=\sqrt{n+1}$. Thus whenever $c\notin H$, $|D_n(x)|\le B$, $B\ge1$
and $|c-a|\le 2|x-a|$ for every center $a$ of period at most $n$,
[`Circuit.tail_bound`](MandelbrotArea/SurgeryCircuitTail.lean) proves
$$
 |D_n(x)/D_i(x)|\le B F_n,\qquad
 F_n=128(n+1)^5\exp(32\sqrt{n+1}),\quad \log F_n\le170\sqrt{n+1}.
$$
Indeed any prefix below the cubic cutoff places $x$ in an attracting
chart of period at most $n$, and the distance condition rules out
$|w|<1/32$ by the parameter chart estimate.

## A sublevel degree criterion without the incomplete-period factor

Take a record $|D_n(c)|\le C |D_i(c)|$ for all $i\le n$, with
$c\notin H$ and $C\ge1$. For a fixed integer $m\ge0$ put
$$
 L=4^{m+1}\sqrt{n+1},\qquad B=2C(12L)^m.
$$
Let $I$ be the centers of period at most $n$ in the single component
of $\{|D_n|<B\}$ containing $c$. Count $a$ with its exact multiplicity
$k_a=\lfloor n/p_a\rfloor$. If $\sum_{a\in I}k_a\le m$,
[`Circuit.contact` and `chart`](MandelbrotArea/SurgeryCircuitDegree.lean)
give an actual parameter chart at any nearest center $a_*$ among
all periods at most $n$. Explicitly,
$$
 |c-a_*|J_* \le 2^m C \exp(170+\log(2K)),
 \qquad K=2C(12\cdot4^{m+1})^m e^m .
$$
This result uses no separate assumption on $D_{n\bmod p_a}(a)$.
The mechanism also works with any smaller fixed threshold $B\ge1$
provided $(12L)^m |D_n(c)|<B$, with $K=B$ in the bound.
See [`Circuit.radial_contact`](MandelbrotArea/SurgeryCircuitCoverage.lean).

1. By [radial projection](MandelbrotArea/SurgeryCircuitProjection.lean)
   some center in the selected component has $u_a>2L$, since
   $P(u)\le12L$ for $0\le u\le2L$. Thus the component contains
   the entire closed disk of radius $L|c-a_*|$ about $c$.
2. A [vacant annulus](MandelbrotArea/SurgeryCircuitGap.lean)
   $r<|x-c|<4r$ exists there with $r\ge\sqrt{n+1}|c-a_*|$,
   by the degree bound. On its middle circle $|x-c|=2r$
   the preceding tail comparison applies.
3. Set $i=n\bmod p_*$. From the
   [exact factorization](MandelbrotArea/SurgeryCircuitFactors.lean)
   of $D_n/D_i$, divide out the normalized factors of all centers
   within $r$ of $c$. Each factor has modulus at least one on the
   middle circle. The [remaining function](MandelbrotArea/SurgeryCircuitOutside.lean)
   $G$ is analytic and zero-free in the middle disk, with
   $|G|\le B F_n$ there, $|G(c)|\le C$.
   [Harnack](MandelbrotArea/SurgeryCircuitHarnack.lean) for
   $\log(2B F_n/|G|)$ bounds
   $|G(a_*)| \le C\exp(170+\log(2K))$ by the
   [threshold estimate](MandelbrotArea/SurgeryCircuitThreshold.lean).
4. [`Circuit.local_identity`](MandelbrotArea/SurgeryCircuitContact.lean)
   expresses $(|c-a_*|J_*)^{k_*}$ as $|G(a_*)|$ times the exact
   normalized influence of the other local zeros, at most $2^m$
   by nearestness. The same argument gives
   [`Circuit.disk_contact`](MandelbrotArea/SurgeryCircuitDisk.lean)
   directly from the disk and its degree.

[`Circuit.alternative`](MandelbrotArea/SurgeryCircuitDegree.lean)
applies to every infinitely renormalizable parameter. There is an
absolute $C$ giving arbitrarily late records. If coverage fails,
then for every fixed $m$ all sufficiently late records have
$\sum_{a\in I} k_a>m$ at the stated polynomial threshold.
This leaves open the behavior of the high-degree components.

## A local test using a count of distinct centers

Fix $c\notin H$ and a derivative record $n$ with constant $C\ge1$.
Write $d_G=|c-a_G|$, $p_G$ for the period,
$k_G=\lfloor n/p_G\rfloor$. Choose a center $F$ minimizing
$d_F/k_F^2$ among $p_F\le n$. Such a choice is
[available](MandelbrotArea/SurgeryCrowdWeighted.lean) at all late indices.
Set $d=d_F$ and
$$
 L=\max\{4,\log(C(n+1)^3)/k_F\},\qquad
 I=\{G:p_G\le n,\ d_G\le 2Ld\}.
$$
If $\#I\le m$, [`Crowd.Selected.contact` and `chart`](MandelbrotArea/SurgeryCrowdWindow.lean)
give $dJ_F\le C\exp(529(2m+1))$ and an actual chart at $F$. The radius
of this single disk is the same for all competitors. It is enough to
count each center once regardless of its period or repeated zeros.

The underlying [`Crowd.contact`](MandelbrotArea/SurgeryCrowdContact.lean)
allows any $F$ of period at most $n$. For $L\ge4$, $B=A k_F\ge1$ suppose
$\log(C(n+1)^3)\le LB$ and
$$
 \sum_{G\in I} k_G\log(1+d/d_G)\le B.
$$
For $G\notin I$ of period at most $n$ the required control is
$k_G(1-|w|)\le 2LB$ whenever $|w|<1$ and the multiplier chart
$g_G(w)$ lies in $\overline B(c,Ld)$. A sufficient purely geometric
condition by [`Crowd.rim`](MandelbrotArea/SurgeryCrowdDistance.lean)
is $k_G^2d \le LB^2 d_G$. These bounds imply $dJ_F\le C\exp(529A)$.

* In the minimizing case, $k_G^2d\le k_F^2d_G$.
  Each term of the sum is at most $2k_F$, using
  $\log(1+u^2)\le 2u$ for $u\ge0$.
* In general, factor $D_i$ for $i\le n$ by its normalized local
  center factors, leaving $g_i$ analytic with $g_i(c)=D_i(c)$.
  The [logarithmic estimate](MandelbrotArea/SurgeryCrowdCharge.lean)
  $\log(1+Lu)\le L\log(1+u)$ bounds the product of removed factors by
  $\exp(LB)$ on the radius-$Ld$ disk. At an
  [interior component](MandelbrotArea/SurgeryCrowdInside.lean)
  in $I$, the corresponding factor also supplies the required
  multiplier power against the cubic lower estimate. For an
  [exterior component](MandelbrotArea/SurgeryCrowdGeometry.lean)
  the depth bound suffices.
* Consequently $|g_i|\ge \exp(-65LB)/(n+1)^3$ throughout that disk.
  The [two-point comparison](MandelbrotArea/SurgeryCrowdMinimum.lean)
  from $c$ to $a_F$ costs $\exp(264B)$ on the numerator and
  the same [in reverse](MandelbrotArea/SurgeryCrowdOutside.lean)
  on the denominator $i=n\bmod p_F$ if its endpoint value is at most
  $C$. Larger denominator values already suffice.
  Restore the normalized influence at $a_F$, at most $\exp(B)$,
  and take the $k_F$-th root.

[`Crowd.alternative`](MandelbrotArea/SurgeryCrowdCoverage.lean) gives an
unconditional concentration conclusion for infinitely renormalizable
parameters failing coverage. For each fixed $m$ all sufficiently late
records have $\# I>m$ at every minimizing center. Even if one fixed center
were a minimizer infinitely often, it could not produce the bounded-count
case infinitely often. There are infinitely many closer centers by
[`Cluster.closer`](MandelbrotArea/ClusterNearest.lean).

## Off-center access and the cost of an older component

Let $c\notin H$, $x=g_G(z)$ in a component, $|z|<1$,
$D=|c-a_G|$, $r=|x-c|$ and $\Lambda=\pi D^2/|G|$.
When $r\le\eta D$, $0<\eta<1$,
[`Approach.area`](MandelbrotArea/SurgeryApproachArea.lean) gives
$$
 (1-|z|)^2\,\eta D\,\exp(2(1-\eta)^2\Lambda)\le4r.
$$
For $2r\le D$ one also has
[`Approach.jacobian`](MandelbrotArea/SurgeryApproachChart.lean),
$$
 (1-|z|)^2 D^2 J_G\le16r .
$$
To see both estimates, choose the intermediate mark $y=tz$,
$0\le t\le1$, with $|g_G(y)-c|=\eta D$.
[Koebe applied on the remaining radius](MandelbrotArea/SurgeryApproachRadial.lean)
gives $(1-|z|)^2\eta D\le4(1-|y|)^2r$.
Now $|g_G(y)-a_G|\ge(1-\eta)D$.
Use the [Dirichlet area estimate](MandelbrotArea/MultiplierAccess.lean)
up to $y$ to obtain the first result, and ordinary Koebe growth
with $\eta=1/2$ for the second.
In particular [`Approach.successive`](MandelbrotArea/SurgeryApproachCoverage.lean)
proves coverage for any sequence of distinct such components with
$2r_j\le D_j$ and
$8r_j\le e^{K(j+1)}(1-|z_j|)^2 D_j$, $j\ge0$, $K>0$.
The [actual chart](MandelbrotArea/SurgeryApproachChart.lean) has radius
$1/(64A)$ and cost $16\pi$ if $r\le A(1-|z|)^2D$.

### Where an off-center point must occur

Choose an ordinary nearest center $F$ through period $n$.
Use $d=d_F$, $L$ and $I$ as in the local test. Assume the record
condition and the local sum bound by $A k_F$ for fixed $A\ge1$.
[`Approach.alternative`](MandelbrotArea/SurgeryApproachPassage.lean)
yields $dJ_F\le C\exp(529A)$ or a genuine component $G$ with
$p_G\le n$, $D=d_G>2Ld$, and a multiplier mark $z$ satisfying
$$
 r=|g_G(z)-c|\le Ld,\qquad 2LAk_F < k_G(1-|z|).
$$
This is an exterior obstruction to the local test. For example,
[`Passage.encounter`](MandelbrotArea/SurgeryApproachPassage.lean)
shows $8r\le e^K (1-|z|)^2 D$ as soon as
$2dk_G^2\le e^K L(Ak_F)^2 D$.
And [`Passage.period_cost`](MandelbrotArea/SurgeryApproachPeriod.lean)
bounds the area ratio by $4K$ if $2p_F\le e^K LA p_G$.

For infinitely renormalizable $c$, no fixed $G$ can realize this
obstruction arbitrarily late. [`Approach.exclude`](MandelbrotArea/SurgeryApproachProfile.lean)
uses the logarithmic sum and growth of the nearest period to rule
each fixed center out of $I$ eventually. Therefore $Ld$
[shrinks to zero](MandelbrotArea/SurgeryApproachShrink.lean)
on these profiles. Every fixed closed multiplier disk stays
[a positive distance away](MandelbrotArea/SurgeryApproachRepulsion.lean)
by repulsion of every periodic point at $c$.

Thus failure of coverage forces the following
[dichotomy](MandelbrotArea/SurgeryApproachDichotomy.lean).
For each fixed $A\ge1$ and real $K$, every sufficiently late record
either violates the local sum bound or gives the stated off-center
point in a component satisfying $e^K LA p_G<2p_F$.
It remains to control the frequency of large local sums and
how quickly the period ratios of these contacts can grow relative
to the number of distinct components.

## Satellite centers forced by multiplier access

Write $\tau=1-|z|$ and $x=g_G(z)$. Suppose $c\notin H$ and
$32\le \tau k_G$. For each unit angle $a$, there is a primitive dyadic
root $w$ of order $q$ with $8<q\tau\le16$ and $|w-a|\le\tau$
by [`Attach.angle`](MandelbrotArea/SurgeryAttachAngle.lean).
The corresponding [satellite](MandelbrotArea/AllSatellites.lean)
$V$ has period $q p_G\le n$ and $32 k_V>\tau k_G$.
The following two tests give actual locations of its center.

* [`Attach.child`](MandelbrotArea/SurgeryAttachChild.lean) gives
  $d_V\le64|x-c|$ if some unit angle $a$ within $2\tau$ of $z$
  has a regular inverse multiplier arc of radius at least $4\tau$.
  Interior disk inclusion bounds $\tau |g'_G(a)|$ by $8|x-c|$.
  A [speed estimate](MandelbrotArea/SurgeryAttachCenter.lean)
  controls both the shift to the root and the distance from the
  root to the satellite center.
* [`Fringe.satellite`](MandelbrotArea/SurgeryFringeWidth.lean)
  gives $d_V\le331776R$ if $|x-c|\le R$, $R>0$, $|c|\le2$
  and there is a multiplier collar of width
  $r\ge8\tau(1+|\log R|)$. This uses only the analytic extension
  and boundedness in `Collar`. On $|u|=1-\tau/2$
  [shifted Koebe distortion](MandelbrotArea/SurgeryFringeStretch.lean)
  gives $|g_G(u)-c|\tau^4\le1024 R|u-z|^4$. Apply the maximum principle
  on the annulus up to $1+r$ to
  $(g_G(u)-c)(\tau/(u-z))^4u^{-N}$ with $N=\lfloor1/(2\tau)\rfloor$.
  [`Fringe.extension`](MandelbrotArea/SurgeryFringeSpread.lean)
  controls all $1\le |u|\le 1+\tau$, $|u-z|\le3\tau$ in this collar,
  including the parent multiplier at the satellite center obtained by
  [`Fringe.child`](MandelbrotArea/SurgeryFringeChild.lean).

Enlarge the local logarithmic sum to all centers of period through $n$
within $331776Ld$ of $c$. With budget $Ak_F$ as above,
[`Fringe.contact_or_mark`](MandelbrotArea/SurgeryFringeContact.lean)
forces $dJ_F\le C\exp(529\cdot10^7 A)$ or a mark with
$$
 d_G>331776Ld,\quad |x-c|\le Ld,\quad
 \tau k_G>2\cdot10^7 LAk_F.
$$
Such a mark fails both tests for $R=Ld$. Otherwise the satellite
alone breaks the budget. [`Fringe.obstruction`](MandelbrotArea/SurgeryFringeCoverage.lean)
preserves the earlier arbitrarily large period ratio in the failure case.
No uniform bound on the width of collars of the obstructing components
has been assumed or obtained.

## A center near every off-center mark, without a collar hypothesis

Let $c\notin H$ and $x=g_G(z)$ with $|z|<1$ and $|x-c|\le R$, $R>0$.
Put $\tau=1-|z|$. The following statement is unconditional.
[`Horizon.center`](MandelbrotArea/SurgeryHorizonPeriod.lean) finds
a center $a_F$ of least period in the closed disk of radius $200000001R$
about $c$, and proves
$$
 p_F\tau\le6002(1+\log p_F)p_G.
$$
The same inequality holds for every earliest center. The construction
uses no assumptions on regular access arcs, analytic extension widths,
straightening, or orbit itineraries.

### Where the period bound comes from

Write $P_j(t)=f_t^j(t)$ and $D_j(t)=(f_t^j)'(t)$.
If $1/32\le |z|$ and all parameters in $B(x,r)$ have
$P_j(t)\ne0$ for $j<N$, with $|c-x|\le r/200000000$,
[`Horizon.budget`](MandelbrotArea/SurgeryHorizonBudget.lean) gives
$$
 \lfloor N/p_G\rfloor \tau\le6001(1+\log(N+1)).
$$
Take $r=200000000R$ and $N=p_F-1$. Existence of a center follows
by letting $N$ grow if this disk contains none. For smaller multiplier
norm the center of $G$ itself is within $2R$ of $c$.

Here are the main steps in the proof of the budget.

1. [`Horizon.anchor`](MandelbrotArea/SurgeryHorizonAnchor.lean) produces
   a point $y$ in the dynamical plane of $x$ with
   $f_x^{p_G-1}(y)=0$. With $B=(32/\tau)^7$, any full return
   $m=kp_G$ and any precritical point $u$ at any depth satisfy
   $|y-x|\le B|u-x|$ and $|P_m(x)-x|\le B|y-x|$.
   To obtain $y$, use the [basin pullback charts](MandelbrotArea/BasinLimit.lean)
   with slack $\tau^2/256$. The coordinate transition $g$ maps the disk
   to itself and sends $w^2$ to $w$, where
   $1/64\le|w|\le1-\tau/2$. Its
   [normalized derivative](MandelbrotArea/SurgeryHorizonGain.lean)
   at $w^2$ is at least $(1+\tau^2/256)^{-1}$.
   After recentering and shrinking the source by $1-\tau^2/256$,
   omission of zero would allow a square root, contradicting Schwarz-Pick.
   Thus there is a [zero of the transition](MandelbrotArea/SurgeryHorizonPreimage.lean)
   at disk depth at least $\tau^3/4096$. Its image in the critical
   value chart is $y$. Conversely every full return fixes $w^2$ in this
   chart. Schwarz-Pick implies that the disk $|v|<\tau/512$
   [avoids precritical points at every depth](MandelbrotArea/SurgeryHorizonAvoid.lean).
   Koebe growth and the quarter theorem now give the ratios.
2. For $m>0$ and $m+p_G\le N$, continue $y$ and all precritical points
   of depth through $m+p_G-1$ over $B(x,r)$ by
   [`Punctures.extend`](MandelbrotArea/MovingZeros.lean).
   Distinct branches stay distinct and all avoid the diagonal.
   Both $(y(t)-t)/(u(t)-t)$ for distinct branches and
   $(P_m(t)-t)/(y(t)-t)$ omit zero and one. For the second ratio,
   equality at one forces $P_{m+p_G-1}(t)=0$.
   [`Horizon.transport`](MandelbrotArea/SurgeryHorizonTransport.lean)
   bounds both by $3B^2$ on $B(x,r/10^8)$ via Schottky.
3. In the dynamical plane at each such $t$, the disk centered at $t$
   of radius $|y(t)-t|/(3B^2)$ avoids all those preimages. Thus
   $f_t^m$ omits both $t$ and $y(t)$ there. A second Schottky estimate,
   now for this iterate in its spatial variable, gives
   [`Horizon.uniform`](MandelbrotArea/SurgeryHorizonIterate.lean),
   $|D_m(t)|\le13728(3B^2)^3$ on the parameter disk.
4. As $D_m$ is nonzero there,
   [Harnack comparison](MandelbrotArea/SurgeryHorizonHarnack.lean)
   with $|D_m(c)|\ge(m+1)^{-3}$ yields
   $-\log|D_m(x)|\le9\log(m+1)+12(9+\log B)$.
   At $x$ the [full-cycle estimate](MandelbrotArea/SurgeryHorizonDecay.lean)
   gives $|D_m(x)|\le128(m+1)^2|z|^k$
   if $2(m+1)\tau\ge1$. Otherwise $k\tau\le1$ immediately.
   Take $k=\lfloor N/p_G\rfloor-1$ when that is positive.

### A local criterion using just center periods and positions

Let $D=d_F$ for a candidate center $F$ through period $n$,
$L\ge4$, $A\ge1$, and $k_F=\lfloor n/p_F\rfloor$.
Suppose the record condition holds with $C\ge1$,
$\log((n+1)^3 C)\le LAk_F$, and
$$
 \sum_{p_J\le n,\ d_J\le2LD} k_J\log(1+D/d_J)\le A k_F.
$$
For an earliest center $E$ in $d_E\le200000001 LD$, suppose
$(1+\log p_E)k_E\le LAk_F$. Then
[`Horizon.contact` and `Horizon.chart`](MandelbrotArea/SurgeryHorizonGeometry.lean)
give $DJ_F\le C\exp(529\cdot6002 A)$ and a parameter chart with
radius $1/(4 C\exp(529\cdot6002 A))$ and cost $16\pi$.
Indeed every interior mark of any component within $LD$ of $c$
satisfies $k_G(1-|z|)\le12004(1+\log p_E)k_E$.
This supplies the external estimate in `Crowd.Geometry`.

For a convenient [nearest-center test](MandelbrotArea/SurgeryHorizonProfile.lean),
take $F$ nearest and $L=\max(4,1+\log p_F,\log((n+1)^3 C)/k_F)$.
Alongside the local sum require $p_F\le A p_J$ for all
$d_J\le200000001 LD$. This suffices with $2A$ in the preceding test.
[`Horizon.alternative`](MandelbrotArea/SurgeryHorizonCoverage.lean)
shows that an infinitely renormalizable parameter has coverage or
for every constant $A\ge1$ every sufficiently late derivative record
fails one of these two center tests for every nearest center.
The argument has yet to rule out either type of failure.

## Removing the absolute period from the loss

With the same $c,G,x,z,\tau,R,F$ as in the preceding section,
[`Flow.period_bound`](MandelbrotArea/SurgeryFlowPeriod.lean) gives
$$
 p_F\tau \le 8194(1-\log\tau)p_G.
$$
This estimate and `Horizon.First.control` apply simultaneously.
In particular the ratio $p_F/p_G$ is uniformly bounded on each fixed
smaller multiplier disk, independently of the period and geometry.

The new argument compares two interior marks in the same component.
The image of the closed multiplier disk of radius $1-\tau/512$ contains
$x$ and omits $c$. Its [nearest boundary point](MandelbrotArea/SurgeryFlowBoundary.lean)
$y$ lies within $|x-c|$ of $x$. At either mark let $s$ denote the
multiplier depth. For $m=kp_G$ the bounds are
$$
 -25ks-111+50\log s \ \le\ \log|D_m|\ \le\ 63-2\log s-ks/2,
$$
where the lower bound requires $s\le1/2$ and the upper bound
requires nonvanishing. Use the [upper bound](MandelbrotArea/SurgeryFlowDecay.lean)
at $x$ and the [lower bound](MandelbrotArea/SurgeryFlowReverse.lean)
at $y$. The parameter disk comparison from `Horizon.uniform`,
now using $y$ in place of $c$, yields
[$k\tau\le8192(1-\log\tau)$](MandelbrotArea/SurgeryFlowCompare.lean)
when $m+p_G$ is within the center-free cutoff.

### The lower bound in the dynamical plane

Write $\eta(v)=1-|v|^2$, $\rho(a,v)=|(a-v)/(1-\bar a v)|$ and
$Q(f,v)=\eta(v)|f'(v)|/\eta(f(v))$.
For a holomorphic disk self-map the following
[quantitative Schwarz-Pick estimate](MandelbrotArea/SurgeryFlowCentered.lean)
holds at any two marks.
$$
 (1-\rho(a,v))^2(1-Q(f,v))\le8(1-Q(f,a)).
$$
Take the [attracting-phase charts](MandelbrotArea/SurgeryFlowModel.lean)
with slack $s^3/256$. The transition $f$ takes $a=w^2$ to $w$,
has $Q(f,a)\ge1-s^3/256$, and the return map in the critical value
chart is $S(v)=f(v)^2$. For $\rho(a,v)\le|w|^2$, a region preserved
by $S$ and containing zero, [`Flow.Model.variation`](MandelbrotArea/SurgeryFlowCore.lean)
gives
$$
 |w-f(v)|^2\le4\left[\log(1-\rho(a,S(v))^2)-\log(1-\rho(a,v)^2)\right].
$$
This follows from [the exact identity for squaring](MandelbrotArea/SurgeryFlowSquare.lean).
For $b=f(v)$ the ratio $(1-\rho(w^2,b^2)^2)/(1-\rho(w,b)^2)$
equals $(1+|w|^2)(1+|b|^2)/|1+\bar w b|^2$.

Since $Q(S,v)=Q(f,v)\,2|b|/(1+|b|^2)$, the negative log of this
derivative is bounded by $25s$ plus $48$ times the same log difference
[for every step](MandelbrotArea/SurgeryFlowFactor.lean).
The difference [telescopes](MandelbrotArea/SurgeryFlowIterate.lean).
The conformal factors at the two endpoints are controlled by
[reverse Koebe growth](MandelbrotArea/SurgeryFlowPhysical.lean).
This proves the stated lower bound for $D_m$.

## Recovery of the multiplier along the late critical orbit

[`Capture.tail`](MandelbrotArea/SurgeryCaptureTail.lean) proves the
following complex estimate, uniform in both the period $q=p_G$ and
the number $k$ of further turns. At $x=g_G(z)$, whenever
$|z|^i\le1/256$,
$$
 \left|(f_x^{qk})'(f_x^{qi}(0))-z^k\right|\le784|z|^i .
$$
The derivative here starts at the indicated point of the critical
orbit, in the phase of the critical point. The assertion includes
arbitrary multiplier angles.

Choose a [stable disk in this phase](MandelbrotArea/SurgeryCaptureRadius.lean)
centered at its attracting periodic point with conformal radius at
least half that of every other such disk. All concentric subdisks in
these coordinates are stable by Schwarz. If one of coordinate radius
$r$ avoids every critical value through time $qi$, there is a
[regular inverse branch](MandelbrotArea/SurgeryCaptureInverse.lean)
of $f_x^{qi}$ on it fixing the periodic point. Its image is again a
stable disk, by commutation and analytic continuation.
Thus $r\le2|z|^i$. Every larger subdisk contains a critical value,
and the exact period forces its time to be divisible by $q$.
Forward invariance now puts $f_x^{qi}(0)$ at
[coordinate norm at most $2|z|^i$](MandelbrotArea/SurgeryCaptureEntry.lean).
The [derivative estimate](MandelbrotArea/SurgeryCaptureCompare.lean)
follows by applying Schwarz to derivatives on the half disk.

One remaining obstacle is transferring this last, period-independent
control to a parameter neighborhood. A bound on the full derivative
from time zero alone retains the factor involving $\log(1/\tau)$ above.

## Choosing a larger search radius

[`Depth.period_bound`](MandelbrotArea/SurgeryDepthPeriod.lean) separates
the distance of the interior mark from the search radius for centers.
Take $0\le s\le 1/10000$, $|g_G(z)-c|\le2s R$, $c\notin H$ and
$\tau=1-|z|$. For a center $F$ of least period within $200000001 R$
of $c$,
$$
 p_F\tau\le\bigl(326+500000s(1-\log\tau)\bigr)p_G.
$$
In particular [`Depth.absolute`](MandelbrotArea/SurgeryDepthPeriod.lean)
places a center with $p_F\tau\le376p_G$ within
$200000001\cdot5000(1-\log\tau)r$ of $c$ if the mark is within $r>0$.

The calculation uses $D_{5kq}$ and $D_{4kq}$ with $q=p_G$.
When $|z|\ge1/32$ and $k\tau\ge8$,
[`Depth.recover`](MandelbrotArea/SurgeryDepthRecovery.lean) gives
$$
 \left|\log|D_{5kq}|-\log|D_{4kq}|-k\log|z|\right|\le7
$$
assuming $D_{4kq}\ne0$. To use `Capture.tail` one moves between
the marked phases using [`Depth.relation`](MandelbrotArea/SurgeryDepthTransition.lean)
and bounds both critical-point returns by
[`Capture.Large.location`](MandelbrotArea/SurgeryCaptureLocation.lean).
The derivative ratio must [change by at least $k\tau/2-14$](MandelbrotArea/SurgeryDepthShift.lean)
on the log scale between this mark and the nearer multiplier circle of
depth $\tau/2$, when $k\tau\ge16$.
Conversely [two-sided Harnack variation](MandelbrotArea/SurgeryDepthCompare.lean)
costs only a factor proportional to $s$ on the center-free disk.
The remaining logarithmic factor comes from controlling the two full
derivatives separately.

## Finite depth controls the distance to all precritical points

Write $q$ for the period, $p$ for the attracting periodic point in
the critical phase, and $\tau=1-|(f^q)'(p)|\le1/2$.
For $k\tau\ge8$, let $D$ denote the minimum of $|p-y|$
over $f^i(y)=0$ with $0\le i\le(k+1)q$.
[`Shield.clearance`](MandelbrotArea/SurgeryShieldClearance.lean)
proves, at every depth $j$ and for every $f^j(z)=0$,
$$
 D \le 1600000000\left[1+\log(10^{10}B^4)\right]|p-z|,
 \qquad B=(32/\tau)^7.
$$

Let $T$ be the conformal radius from `Capture.large`.
Rebasing the almost extremal pullback at the periodic point gives
[$\tau^2|p|\le16T$](MandelbrotArea/SurgeryShieldScale.lean).
In this coordinate the full return has derivative of modulus
at least $1/2$ at zero, hence no critical points in coordinate
radius $1/32$ by the derivative variation estimate. That subdisk
is forward invariant. The quarter theorem now gives
[$T\le128|p-z|$ at every precritical point](MandelbrotArea/SurgeryShieldInner.lean).
In particular $|p|\le BD$. When $|(f^q)'(p)|^i\le1/16384$,
[the distances from $f^{qi}(0)$ to every such $z$](MandelbrotArea/SurgeryShieldTail.lean)
lie between $|p-z|/2$ and $2|p-z|$.

There is a [companion](MandelbrotArea/SurgeryShieldCompanion.lean)
$w$ with $f^q(w)=0$ and $|p|/B\le|w|\le B|p|$. It comes from a
square root in the first-step chart used by `Horizon.preimage`.
On the disk of radius $D$ at $p$, $f^{kq}$ omits $0,w$ and has no
critical points. Omission and Schwarz give
[$|(f^{kq})'|<10^{10}B^4$](MandelbrotArea/SurgeryShieldOmit.lean)
on the concentric disk of radius $D/200000000$.
Since the modulus at the center is at most $1/32$,
[Harnack gives an invariant disk](MandelbrotArea/SurgeryShieldStable.lean)
after the further shrinkage by $8[1+\log(10^{10}B^4)]$.
No precritical point of any depth can belong to this disk,
by reducing its depth modulo $kq$.

## A double logarithm in the off-center estimate

Let $x=g_G(z)$ with $|z|<1$, $\tau=1-|z|$, $c\notin H$,
$R>0$, and $F$ an earliest center in $|a_F-c|\le200000001R$.
If $0\le s\le1/1000$ and $|x-c|\le2sR$, then
[`Shield.period_bound`](MandelbrotArea/SurgeryShieldPeriod.lean) proves
$$
 p_F \tau \le \left[217+300s\log(1-\log\tau)\right]p_G.
$$
Taking $R=500(1+\log(1-\log\tau))r$ when $|x-c|\le r$
yields $p_F\tau\le218p_G$ in `Shield.absolute`.
This improves the first logarithm in the preceding estimate.
The double logarithm remains unbounded.

### Normalized spatial derivatives on a parameter disk

With $q=p_G$, $1/2\le|z|$ and $k\tau\ge8$, set
$m=qk$, $i=4m$, $\nu_j(t)=f_t^j(0)$, and $B=(32/\tau)^7$.
At $x$ choose a nearest precritical point $y$ through depth $q+m$
to the attracting point $p$ in the critical phase.
[`Shield.witness`](MandelbrotArea/SurgeryShieldWitness.lean) finds
another precritical point $w$ through that depth. If
$L=1600000000[1+\log(10^{10}B^4)]$, the estimates are
$$
 |y-\nu_i(x)|\le4L|u-\nu_i(x)|
 \quad\text{for every precritical }u,\qquad
 (6B^2)^{-1}\le\frac{|\nu_{i+m}(x)-y|}{|w-y|}\le6B^2.
$$

Suppose $B(x,R)$ contains no center through period $6m+q$.
Continue $y,w$ along this parameter disk.
The [marked response](MandelbrotArea/SurgeryShieldResponse.lean)
$$
 A(t)=(f_t^m)'(\nu_i(t))
 \frac{\nu_i(t)-y(t)}{\nu_{i+m}(t)-y(t)}
$$
is analytic and nonvanishing. On $B(x,R/10^8)$
[`Shield.data`](MandelbrotArea/SurgeryShieldCompare.lean) gives
$|A|<10^{36}(1-\log\tau)^3$.

For the proof, [transport](MandelbrotArea/SurgeryShieldTransport.lean)
the preceding ratios by omission of zero and one.
The new factors are $3(4L)^2$ and $3(6B^2)^2$, respectively,
with the source inequality now restricted to depth $2m+q$.
Thus $f_t^m$ omits $y(t),w(t)$ on the spatial disk of radius
$|\nu_i(t)-y(t)|/[3(4L)^2]$ about $\nu_i(t)$.
Schottky on that disk, [keeping the logarithm](MandelbrotArea/SurgeryShieldSlope.lean),
bounds $|A|$ by $1056\cdot3(4L)^2 [12+\log(3(6B^2)^2)]$.

At either multiplier mark, of depth $\tau$ or $\tau/2$,
[`Shield.read`](MandelbrotArea/SurgeryShieldRead.lean) recovers
$k$ times the log multiplier modulus from $\log|A|$ to within $7$
when $k\tau\ge16$. It works for every precritical reference point.
Harnack comparison between the two parameter marks now gives
[$k\tau\le35+50s\log(1-\log\tau)$](MandelbrotArea/SurgeryShieldArm.lean)
if $|x-c|\le sR/10^8$ and $s\le1/1000$.

## An absolute period bound near every attracting parameter

The logarithmic factors can all be removed.
[`Double.location`](MandelbrotArea/SurgeryDoubleLocation.lean) proves
the following unconditional statement. For $c\notin H$ and any
$x=g_G(z)$ with $|z|<1$, there is a center $a_F$ satisfying
$$
 |c-a_F|\le100000000500|x-c|,\qquad
 p_F(1-|z|)\le457p_G.
$$
One can take an earliest center in that disk. The constants are
deliberately generous. The proof uses only holomorphic iteration,
univalent charts and the parameter inverse multiplier branches.

### Uniform precritical geometry by doubling the depth

Let $f$ be the quadratic at an attracting parameter, $q$ its period,
$p$ the periodic point in the critical phase, $\lambda=(f^q)'(p)$,
$\tau=1-|\lambda|$, and $1/2\le|\lambda|<1$.
Write $P_N=\{z:f^j(z)=0\text{ for some }0\le j\le N\}$.
[`Double.uniform`](MandelbrotArea/SurgeryDoubleUniform.lean)
proves that if $k\tau\ge1$ there are two points $y,w$ of $P_{qk}$
with $D=|p-y|>0$ and
$$
 D\le A_*^2|p-z|\quad(z\in\textstyle\bigcup_jP_j),\qquad
 e^{-A_*}D\le |w-y|\le e^{A_*}D,\qquad A_*=10^{53}.
$$

Here are the induction and the main analytic argument.

1. For $N=q\ell$, $\ell$ a power of two and $\alpha=\ell\tau\le1$,
   take the constant $A=10^{50}/\alpha^8$ in place of $A_*$.
   Require $y$ to be nearest in $P_N$ to $p$.
   At $\ell=1$, [the starting estimate](MandelbrotArea/SurgeryDoubleStart.lean)
   follows from `Shield.puncture` and `Shield.pair`.
2. To pass to $2N$ when $\alpha\le1/2$ set $T=A/256$,
   so $T^2\alpha\ge10^{30} A$.
   With $F=f^N$, $F(p)=p$ and $1-\alpha\le|F'(p)|\le1-\alpha/2$.
   Let $Y$ be a new nearest point in $P_{2N}$ with $R=|Y-p|$.
   Then $R\le D\le A^2R$. On $B(p,R)$ the function $F$ omits
   $y,w$ and has nonvanishing derivative. Omission gives
   [$\log |F'|<98A$](MandelbrotArea/SurgeryDoubleBound.lean)
   on the concentric disk of radius $R/200000000$.
   [Harnack](MandelbrotArea/SurgeryDoubleContract.lean) now gives
   $|F'|\le1$ on $B(p,R/T^2)$. This invariant disk excludes all
   precritical points, proving the required clearance at depth $2N$.
3. For the separation estimate consider
   $\Phi(t)=y+(p-y)e^t$. If no point of $P_{2N}$ occurs among
   $\Phi(t)$ with $|t|<T/4$, the function
   $g=(F\circ\Phi-y)/(w-y)$ omits zero and one there.
   Take a logarithm $h$ of $g$. We have $h'(0)=F'(p)$,
   $|\Re h(0)|\le A$ and $h(2\pi i)-h(0)=2\pi i m$ for some
   integer $m$. By Schottky, $|h-h(0)|\le A$ on the disk of
   radius $r=T/400000000$. A [quadratic remainder estimate](MandelbrotArea/SurgeryDoubleVariation.lean)
   forces
   $$
     |m-F'(p)|\le 128A/r^2 < \alpha/2.
   $$
   This is [impossible](MandelbrotArea/SurgeryDoublePair.lean)
   since every integer is at least $\alpha/2$ from $F'(p)$.
   We obtain $V\in P_{2N}$ with
   $e^{-T/4}D\le |V-y|\le e^{T/4}D$.
   Of $y,V$ take the one farther from $Y$. Its distance to $Y$
   is [within a factor $e^T$ of $R$](MandelbrotArea/SurgeryDoubleGeometry.lean).
4. This [doubles the depth](MandelbrotArea/SurgeryDoubleAdvance.lean)
   with new constant $T=10^{50}/(2\alpha)^8$.
   Stop at $1/2\le\ell\tau\le1$ to obtain the uniform result.

### From the dynamical plane to the parameter plane

Apply the uniform result to the marked response $A(t)$ in the
preceding section at $x=g_G(z)$ with $k\tau\ge8$.
The source and target comparison factors can now be taken as
$4A_*^2$ and $2e^{A_*}$, respectively.
Because the second factor enters the derivative bound only
logarithmically, [`Double.data`](MandelbrotArea/SurgeryDoubleData.lean)
gives a uniform bound $|A(t)|<10^{300}$ on $B(x,R/10^8)$
if $B(x,R)$ has no center through period $(6k+1)p_G$.
When $c\notin H$, $|x-c|\le sR/10^8$ and $s\le1/1000$,
[`Double.arm`](MandelbrotArea/SurgeryDoubleArm.lean)
therefore gives $k\tau\le30+45000s$.
Taking $s=1/1000$ gives the stated absolute bound by comparing
with the earliest period.

### Remaining local obstruction

Let $C\ge1$ be the derivative record constant, $d_J=|c-a_J|$,
$k_J=\lfloor n/p_J\rfloor$, and
$L=\max(4,\log((n+1)^3 C)/k_H)$ when $p_H\le n$.
Use the finite sum
$$
 S_H=\sum_{p_J\le n,\ d_J\le100000000500 Ld_H}
       k_J\log(1+d_H/d_J).
$$
At any record `Low c C n`, $S_H\le A k_H$ for $A\ge1$ gives
[`Double.contact` and `Double.chart`](MandelbrotArea/SurgeryDoubleCharge.lean),
in particular $d_H J_H\le C\exp(529\cdot10^{14}A)$.
Indeed any mark within $L d_H$ of $c$ is controlled by an earliest
center $F$ in the sum. Its period controls $k_G(1-|z|)$ by $914k_F$,
and the summand for $F$ is at least $k_F/(1+100000000500L)$.
This [pays for all farther components](MandelbrotArea/SurgeryDoubleLocal.lean).
There is no separate multiplier, period ratio or extension hypothesis.

[`Double.alternative`](MandelbrotArea/SurgeryDoubleCharge.lean) states
that either coverage holds or $S_H/k_H$ tends to infinity
at every sufficiently late derivative record, uniformly for every
nearest center $H$ through that record. It remains to rule out
this concentration or to obtain coverage despite it.

## Negative interaction terms and concentration on small balls

The unsigned sum in the preceding section can discard arbitrarily
large savings from pairs of nearly coincident centers.
Let $n$ be a derivative record with constant $C\ge1$ and write
$\ell=\log(C(n+1)^3)$. For a single choice of $R>0$ set
$$
 I=\{G:p_G\le n,\ d_G\le8R\},\quad
 U=\{G:p_G\le n,\ d_G\le400000002000R\},\quad
 B=\max\{1,\ell,\sum_{G\in U} k_G\log(1+R/d_G)\}.
$$
[`Layer.signed`](MandelbrotArea/SurgeryLayerSigned.lean)
gives the following bound simultaneously for each $p_H\le n$
with $d_H\le R$,
$$
 k_H\log(d_HJ_H)
 \le \log C + 528\cdot10^{14}B\,d_H/R
 +\sum_{G\in I\setminus\{H\}}
 \left(k_G-\left\lfloor\frac{n\bmod p_H}{p_G}\right\rfloor\right)
 \log\frac{|a_H-a_G|}{d_G}.
$$
Indeed the exterior comparison on this fixed disk costs only
[a linear fraction](MandelbrotArea/SurgeryLayerShift.lean) of $B$
in each direction. Each coefficient of a logarithm in this sum
[retains at least half](MandelbrotArea/SurgeryLayerWeight.lean)
of $k_G$, since $2(n\bmod p_H)\le n$.
For any $J\subseteq I$ containing $H$, let $m(J)=\sum_{G\in J} k_G$.
If $|a_H-a_G|\le e^{-2M}d_G$ for every $G\in J$, $M\ge0$, then
[`Layer.Packet.contact`](MandelbrotArea/SurgeryLayerContact.lean)
gives $d_HJ_H\le C e^M$ as soon as
$$
 528\cdot10^{14}B\,d_H/R
 +\sum_{G\in I\setminus J} k_G\log(1+d_H/d_G)\le M m(J).
$$
The unconditional [`Layer.Packet.spread`](MandelbrotArea/SurgeryLayerPacket.lean)
bounds $M(m(J)-k_H)$ by the same left side plus $3k_H+\log C$.

### A sufficient condition involving just two counts

Suppose $d_G\ge r>0$ through period $n$ and $m(U)\ge1$.
Take any radius satisfying $R\ge10^{36}r$ and
$10^{18}r\ell\le Rm(U)$. In particular one can replace $m(U)$
in the second test by $k_H$ for a nearest center $H$ at distance $r$.
For any $d_H\le 2r$ with $p_H\le n$ and $A\ge0$ the test
$$
 m(U)\le A\sum_{\substack{p_G\le n\\ |a_H-a_G|\le e^{-6A}r}} k_G
$$
gives $d_HJ_H\le C e^{3A}$ and
[an actual chart](MandelbrotArea/SurgeryLayerBall.lean).
There is no cap on the number or multiplicity in the inner ball.
The proof bounds the first cost by $m(U)$ via
$\log(1+t)\le2\sqrt t$ and the second cost by $2m(U)$.
[`Layer.obstruction`](MandelbrotArea/SurgeryLayerObstruction.lean)
shows that failure of coverage forces strict reversal of this test
at every nearest center at all sufficiently late derivative records,
for every fixed $A$. The same holds for all the centers within
$2r$ when $r$ is sufficiently small, by `Layer.nearby`.
What remains is to control simultaneous spreading across different
directions and larger annuli.

## Angular moment and missing direction tests

Here $J$ is **any** nonempty subset of the centers through period $n$
in $|a_H-c|\le D$, where $D\le R$. Keep $I,U,B,\ell$ from the preceding
section and set $x_H=(a_H-c)/D$, $m=\sum_{H\in J}k_H$. Define
$$
 E_H=528\cdot10^{14}B\,d_H/R+
 \sum_{G\in I\setminus J} k_G\log(1+d_H/d_G),\qquad
 W=\sum_{G\in J}k_G\log(D/d_G).
$$
Take $s_H=0$ if $n\bmod p_H<p_G$ for every $G\in J$, which
[holds in particular](MandelbrotArea/SurgeryEnergyBand.lean)
when all $k_G$ in $J$ agree. Otherwise use
$s_H=3\log(1+n\bmod p_H)$. Put
$$
 Q=\sum_{H\in J} k_H(E_H+s_H+W),\qquad
 M_i=\sum_{H\in J} k_H x_H^i .
$$

For $0<\epsilon\le1/2$ and any finite $S$ of positive integers,
[`Energy.saving_contact`](MandelbrotArea/SurgeryEnergySaving.lean)
gives $d_HJ_H\le C/\epsilon$ for some $H\in J$ whenever
$$
 \sum_{i\in S}\frac{(1-\epsilon)^i}{i}|M_i|^2
 \ge Q+\epsilon m^2.
$$
In particular [one mode suffices](MandelbrotArea/SurgeryEnergyMode.lean)
if $i\epsilon\le1/2$, $Q\le\epsilon m^2$ and $|M_i|^2\ge4i\epsilon m^2$.

### Why the interaction is negative after averaging

* [`Energy.band`](MandelbrotArea/SurgeryEnergyBand.lean) bounds
  $k_H\log(d_HJ_H)$ by $\log C+E_H+s_H$ plus the sum of
  $k_G\log(|a_H-a_G|/d_G)$ over the other points in $J$.
  For a nonzero surcharge it uses the full center factors of $D_n$,
  [retaining the residual derivative](MandelbrotArea/SurgeryEnergyFull.lean)
  and then applying the cubic estimate at its center.
* For $\alpha=1-\epsilon$, $K(x,y)=-\log|1-\alpha x\bar y|$,
  [`Energy.expansion_sum`](MandelbrotArea/SurgeryEnergyMoments.lean)
  proves $\sum_{H,G\in J}k_H k_G K(x_H,x_G)
     =\sum_{i\ge1}\alpha^i |M_i|^2/i$.
  The elementary [kernel identity](MandelbrotArea/SurgeryEnergyPair.lean)
  $|1-\alpha x\bar y|^2-\alpha|x-y|^2
      =(1-\alpha |x|^2)(1-\alpha |y|^2)$
  gives the upper bound for the pair logarithms by
  $-K(x_H,x_G)+\log(D/d_G)-\log(\alpha)/2$.
  The [diagonal charge](MandelbrotArea/SurgeryEnergyCost.lean)
  is at most $-k_H^2\log\epsilon$ after weighting the row by $k_H$.
  This is exactly the allowance in the target $C/\epsilon$.
  The remaining term $-\log(\alpha)/2$ is at most $\epsilon$.

### Every direction carries mass, or there is a contact

With $N\ge1$ and $64N^3Q\le m^2$, suppose some unit $\zeta$
satisfies
$$
 32N\!\sum_{\substack{H\in J\\ N|\zeta-x_H|^2<16}} k_H \le m .
$$
Then [`Angular.chart`](MandelbrotArea/SurgeryAngularObstruction.lean)
supplies a chart at a member of $J$ with $d_HJ_H\le64N^3C$.
In the Lean statement use $x=\bar\zeta$.
In particular, without coverage, at every sufficiently small disk
and any record with this cost bound, **all** these angular cells
must have more than this share of the mass.

For the proof use the polynomial $T_N(z)=\sum_{j=1}^N\sum_{i=1}^j z^i$.
On the unit disk its real part is at most $N^2$ and
[off the marked cell](MandelbrotArea/SurgeryAngularEstimate.lean)
at most $-3N/8+N^2(1-|z|^2)/32$.
Since $NW\le m$, the [weighted mean](MandelbrotArea/SurgeryAngularMean.lean)
of $T_N(\bar\zeta x_H)$ has modulus at least $Nm/4$.
[Some $1\le i\le N$](MandelbrotArea/SurgeryAngularMode.lean)
has $|M_i|\ge m/(4N)$, as required for the single mode test.

The unexcluded possibilities include large exterior or radial
costs and nearly uniform angular distributions on thin annuli.

## New centers within a fixed multiple of every conformal radius

Let $H$ be **any** attracting component, $a_H$ its center,
$r_H$ its inradius about that center and $b$ any nearest point of
the Mandelbrot boundary. For every $0<\epsilon<1$,
[`Edge.location`](MandelbrotArea/SurgeryEdgeLocation.lean)
proves there is a different component $G$ satisfying
$$
 |a_G-b|\le \epsilon r_H,\qquad \epsilon p_G\le10^{14}p_H.
$$
This is not a claim of satellite combinatorics. No analytic extension
at an angle and no hypothesis on height in a return tower are needed.

Indeed take $\tau=\epsilon/100000000500$ and
$x=b+\tau(a_H-b)$. The maximal centered disk in the Mandelbrot set
lies in $H$. By `ReturnRatio.parameter_bound` the multiplier mark
at $x$ has modulus at most $1-\tau$.
[`Edge.access`](MandelbrotArea/SurgeryEdgeTangent.lean)
and `Double.location` give the stated bounds. The new center cannot
be $a_H$, since its distance to $b$ is smaller. We have
$r_G\le\epsilon r_H$ and $J_H\le4\epsilon J_G$.

Using $\epsilon=1/4$ repeatedly gives an
[infinite injective sequence](MandelbrotArea/SurgeryEdgeChain.lean)
$H_0=H,H_1,\ldots$ with
$$
 r_{H_{j+1}}\le r_{H_j}/4,\quad
 p_{H_j}\le (4\cdot10^{14})^j p_H,\quad
 |a_{H_j}-a_H|+2r_{H_j}\le2r_H .
$$
At period cutoff $n$ the set $J$ of centers within $2r_H$
therefore contains [at least $m+1$ distinct centers](MandelbrotArea/SurgeryEdgeCount.lean)
whenever $(4\cdot10^{14})^m p_H\le n$.
When $d_HJ_H\ge4e^{2M}$ and $p_H\le n$, $d_H\le R$, they belong
to a packet in the sense above. [`Edge.coverage`](MandelbrotArea/SurgeryEdgeContact.lean)
needs the packet cost bound at infinitely many nearest centers at records.
The new count supplies local mass without controlling the other terms
in that bound.

## Linear period cost for a genuinely closer center

For **any** $c$ outside the attracting locus, any attracting component
$H$, and any target $T>0$, [`Parabola.alternative`](MandelbrotArea/SurgeryParabolaAlternative.lean)
gives at least one of the following outcomes. Put $r=r_H$ and
$d=|a_H-c|$.

* $H$ contains a disk of radius $127T/128$ centered at a point $x$
  of the segment from $a_H$ to $c$ with $|x-a_H|=T$.
  In particular $\pi T^2\le2|H|$.
* There is a component $G$ with
  $$
    |a_G-c|+\frac{r^2}{1024T}\le d,\qquad
    |a_G-a_H|\le2T,\qquad
    p_G r\le10^{20}T p_H.
  $$

In particular a nearest center $H$ through period $n$ has
$k_H=\lfloor n/p_H\rfloor$ and
[an actual disk toward $c$](MandelbrotArea/SurgeryParabolaNearest.lean)
at $T=k_H r/10^{20}$, with
$$
 \pi k_H^2 r^2\le2\cdot10^{40}|H|.
$$
[`Parabola.coverage`](MandelbrotArea/SurgeryParabolaCoverage.lean)
therefore needs only $d_HJ_H\le B k_H$ at infinitely many nearest
centers. The indices need not be derivative records.
The resulting area ratio is at most $32\cdot10^{40} B^2$.
Failure of coverage implies $d_HJ_H/k_H\to\infty$
uniformly over the nearest centers through every late index.

### Geometry of the disk movement

For $x\in H$ let $\tau(x)=1-|\lambda_H(x)|$ denote the multiplier
depth. If $B(x,R)\subseteq H$ and $b$ is a boundary point at distance
$R$, [`Tangent.location`](MandelbrotArea/SurgeryTangentLocation.lean)
supplies $G$ with $|a_G-b|\le\epsilon R$ and
$p_G\epsilon\tau(x)\le10^{14}p_H$ for $0<\epsilon\le1$.
Indeed the interior point $b+\theta(x-b)$ has multiplier depth
at least $\theta\tau(x)/2$ by Schwarz-Pick. Use
$\theta=\epsilon/100000000500$ in `Double.location`.

Let $x(s)$ move at unit speed along the ray from $a_H$ to $c$,
and put $\rho(s)=\operatorname{dist}(x(s),H^c)$.
The first positive $t$ with $\rho(t)=7t/8$ already yields
[`Cone.advance`](MandelbrotArea/SurgeryConeAdvance.lean)
with $d_G+t/16\le d_H$, $p_G r^2\le10^{17}t^2 p_H$
and $\pi t^2\le2|H|$. For the linear bound instead use the first
positive $t\le\min(d,T)$ with
$$
 \rho(t)=t-t^2/(128T).
$$
If there is no such $t$, the first outcome above holds by continuity.
Otherwise $r\le2t$, and the earlier radii satisfy
$\rho(s)\ge s-s^2/(128T)\ge s-s^2/(128t)$.
The key [depth estimate](MandelbrotArea/SurgeryParabolaDepth.lean)
is $r\le1200t\tau(x(t))$. Taking $\epsilon=t/(256T)$ at a nearest
boundary point gives [the second outcome](MandelbrotArea/SurgeryParabolaPrice.lean).

### Linear depth from the quadratic radius profile

For $0<u\le1$ take $s=t u^3$, $w=t u^2$.
The disk centered at $x(w)$ with radius $w(1-u^2/128)$
is in $H$. It contains both $x(s)$ and $x(s/8)$ on the same
side of its center. The [two-point Schwarz-Pick estimate](MandelbrotArea/SurgeryParabolaDisk.lean)
gives
$$
 (2-u-u^2/128)(1/8-u/128)\tau(x(s/8))
 \le (2-u/8-u^2/128)(1-u/128)\tau(x(s)).
$$
The [ratio of coefficients](MandelbrotArea/SurgeryParabolaFraction.lean)
is at least $(1-3u/5)/8$, itself at least
$(1+2u)^2/[8(1+4u)^2]$. Thus
$s(1+4u)^2\tau(x(s))$ cannot increase on replacing $u$ by $u/2$.
Start at $u=1$ and stop at $r/16\le s\le r/2$.
On this last disk $\tau(x(s))\ge1/3$ by Schwarz-Pick centered at
$a_H$, yielding $25t\tau(x(t))\ge r/48$.

The remaining issue is to control $d_HJ_H/k_H$ or obtain comparable
coverage by another argument.

## A companion with no period increase at every sufficiently old nearest center

Suppose $c$ is outside the attracting locus.
[`Companion.alternative`](MandelbrotArea/SurgeryCompanionAlternative.lean)
gives an absolute $A>0$ such that for **every** component $H$,
either some $G\ne H$ has $p_G\le p_H$ and $|a_G-a_H|J_H<A$,
or some $G$ has
$$
 p_G\le 8\cdot10^{20}p_H,\quad
 |a_G-a_H|J_H\le4,\quad
 d_G+1/(32768 J_H)\le d_H.
$$
In the absence of the first possibility the normalized area
$J_H^2|H|$ is less than $2\pi$ by
[the single-center shape theorem](MandelbrotArea/ShapeArea.lean).
Apply the preceding result at $T=2/J_H$.

Let $H$ now be nearest through the cutoff $n$. Set
$J=\{G:p_G\le p_H,\ |a_G-a_H|J_H\le A\}$
and $Q_H=\sum_{G\in J\setminus\{H\}}\lfloor p_H/p_G\rfloor$.
For $A\ge1$ sufficiently large, [`Companion.old`](MandelbrotArea/SurgeryCompanionCore.lean)
gives $Q_H\ge1$ whenever $k_H\ge10^{22}$.
The exponent of each of these centers in the signed comparison
[is at least](MandelbrotArea/SurgeryCompanionPressure.lean)
$k_H\lfloor p_H/p_G\rfloor$.
Write $I,B$ as for `Layer.signed`, $R\ge d_H$, and
$$
 U_H=\log C +528\cdot10^{14}B d_H/R
        +\sum_{G\in I\setminus J} k_G\log(1+d_H/d_G).
$$
At a derivative record with $d_HJ_H\ge A$,
[`Companion.bound`](MandelbrotArea/SurgeryCompanionSum.lean) proves
$$
 k_H(1+Q_H)\log(d_HJ_H/A)\le U_H .
$$
Hence [`Companion.coverage`](MandelbrotArea/SurgeryCompanionCoverage.lean)
only needs $U_H\le k_H(1+Q_H)(\log k_H+B_0)$
at infinitely many nearest centers at records, with fixed $A\ge1$
and $B_0\ge0$. The logarithmic allowance follows from the area
of the newly proved directed disk.

## A local lower bound at every sufficiently old nearest center

This estimate applies to every $c$ outside the attracting locus.
There is no derivative record hypothesis.
Write $H$ for a nearest center through $n$, $a=a_H$, $d=d_H$,
$k=\lfloor n/p_H\rfloor\ge10^{34}$, and put $m=4p_H$.
For $L\ge1$ define
$$
 b=\log(10^{34}(m+1)^3),\qquad
 I_L=\{G:p_G\le m,\ d_G\le400000002000 Ld\},\qquad
 W_i=\sum_{G\in I_L}\left\lfloor\frac i{p_G}\right\rfloor
              \log(1+d/d_G).
$$
[`RayProduct.local_estimate`](MandelbrotArea/SurgeryRayProductLocal.lean)
proves, for **every** upper bound $A\ge W_m$,
$$
 L d J_H \le 4\cdot10^{29}\left[b+(L+\log(10^{18}A))A\right].
$$
In particular set $L=\max(1,\log k,b/k)$.
By [`RayProduct.coverage`](MandelbrotArea/SurgeryRayProductCoverage.lean)
it suffices to have $W_n\le B k^2$ at infinitely many such indices
for fixed $B\ge1$.
If coverage fails, then for every fixed $B\ge1$, at **all**
sufficiently late such indices,
$$
 W_m>Bk,\qquad \sum_{G\in I_L}\left\lfloor n/p_G\right\rfloor
 \ \ge\ W_n\ >\ Bk^2 .
$$
The [transfer](MandelbrotArea/SurgeryRayProductWeight.lean)
uses $k W_m\le8 W_n$.
All periods contributing to the last display are at most $4p_H$.

### Evaluation of the derivative at two different parameters

On the segment from $a$ toward $c$ set $t=10^{12}r_H$, $|x-a|=t$.
The first crossing argument with target $2t$ gives $d\ge2t$.
With target $t$ it yields the retained profile, hence
$\tau(x)\ge10^{-16}$.
[`RayProduct.segment_at`](MandelbrotArea/SurgeryRayProductSegment.lean)
therefore gives $|D_m(x)|\le10^{34}$ whereas $(tJ_H)^4\ge10^{44}$.
The latter is the normalized value of the derivative product at $a$
after removing the four factors of its root there.

Since $d_G\ge d$ for all $p_G\le m$, the [exact chord identity](MandelbrotArea/SurgeryRayProductChord.lean)
$$
 d |x-a_G|^2 = (d-t)|a-a_G|^2+t d_G^2 -td(d-t)
$$
gives $|a-a_G|\le(1+4t/d_G)|x-a_G|$ by splitting at $d_G=2d$.
Thus the product from the centers $G\ne H$ within $8Ld$ of $c$
loses at most $\exp(8t A/d)$ in this comparison.
For the reciprocal product at $x$, the bound $|x-a_G|\ge d_G-d+t$
and [concavity of the logarithm](MandelbrotArea/SurgeryRayProductFactor.lean)
give a loss of at most $\exp(2\log(d/t)A)$.
The analytic exterior factor [costs](MandelbrotArea/SurgeryRayProductShift.lean)
at most
$$
 \exp\!\left(264\cdot10^{14}
    \left[b+(L+2\log(d/t))A\right]\frac{t}{Ld}\right)
$$
by Harnack on the disk of radius $3Ld$ around $x$.
[The product comparison](MandelbrotArea/SurgeryRayProductComparison.lean)
forces the combined logarithmic loss to be at least $1/2$.
One [absorbs](MandelbrotArea/SurgeryRayProductAbsorb.lean) the unknown
logarithm by applying $\log y\le y-1$ to $y=d/(10^{18}At)$.

This leaves open the required upper bound for the local weights
and the case of nearest centers with bounded $k$.

## A sharp interior barrier from an arbitrary marked parameter

Let $c$ be outside the attracting locus and suppose the open disk
$B(c,d)$ contains no center of period at most $n$.
For **every** point $x\in H\cap B(c,d)$, set $s=d-|x-c|$,
$\tau(x)=1-|\lambda_H(x)|$. Then
[`Margin.barrier`](MandelbrotArea/SurgeryMarginBarrier.lean) gives
$$
 n s\tau(x)\le 10^{21}d\,p_H.
$$
In particular the estimate at $s\ge\delta d$ costs only a factor
$1/\delta$ and holds for any $0<\delta\le1$.
If $p_H\le n$, [`Margin.logarithm`](MandelbrotArea/SurgeryMarginLog.lean)
strengthens the conclusion to
$n s \log(1/|\lambda_H(x)|)\le10^{24} d\,p_H$.
Consequently for **all** $x\in B(c,d)$, all $i\le n$ and $n>0$,
[`Margin.lower`](MandelbrotArea/SurgeryMarginFloor.lean) proves
$$
 \frac{1}{|D_i(x)|}\le
 (i+1)^3\exp\!\left(10^{24}\frac i n\frac d{d-|x-c|}\right).
$$
None of these assertions assumes thickness, a derivative record or
a minimum multiplier depth.

### Truncating the parabolic profile at the given point

Parameterize the segment from $x$ toward $c$ by distance to the
rim $t=d-|y(t)-c|$, starting at $t=s$. At any point with
$0<\rho(t)=\operatorname{dist}(y(t),H^c)\le t-t^2/(128d)$
apply `Tangent.location` with $\epsilon=t/(256d)$.
The center obtained is strictly inside $B(c,d)$ and hence has
period greater than $n$, giving
[$n t\tau(y(t))<10^{18}d\,p_H$](MandelbrotArea/SurgeryMarginContact.lean).
If the radius condition does not hold at $x$, it holds at a
[first crossing](MandelbrotArea/SurgeryMarginPath.lean) because $c\notin H$.
Using only retained disks between $s$ and $t$,
[`Margin.Track.transfer`](MandelbrotArea/SurgeryMarginTransfer.lean)
gives $s\tau(x)\le500t\tau(y(t))$. The dyadic argument now
stops at a margin in $[s,8s]$, where a single Schwarz-Pick comparison
costs at most a factor of $20$ in depth.

For $|\lambda_H(x)|\le1/64$, [use another point](MandelbrotArea/SurgeryMarginInner.lean)
halfway across the center disk toward $c$.
Its depth is at least $1/3$ and its margin is at least $r_H/4$,
since $|x-a_H|\le16r_H|\lambda_H(x)|$.
This controls the logarithm even for very small multipliers.
The reciprocal derivative bound follows from `cubic_interior`
on components and `lemniscate_sub` elsewhere.

### Actual attracting disks

Set $\Phi_i=e^{64\cdot457}(i+1)^3$.
At any $x$ with $\Phi_i|D_i(x)|<1$, each nonattracting $y$ admits
[a center of period at most $i$](MandelbrotArea/SurgeryThresholdLocation.lean)
within $100000000500|x-y|$.
With just $2(i+1)^3|D_i(x)|<1$ the period bound is $914i$.
Thus inside a disk omitting the corresponding centers, the
[entire open disk](MandelbrotArea/SurgeryThresholdDisk.lean)
of radius $(d-|x-c|)/100000000501$ around $x$ lies in its
attracting component. At [almost every exceptional parameter](MandelbrotArea/SurgeryThresholdThick.lean)
neither kind of sublevel event can occur in **any fixed inner
fraction** of sufficiently small disks omitting the indicated centers.
This last consequence uses `ThickAt`. The linear interior barrier above
instead applies to every parameter outside the attracting locus.

## Counts confined to an arbitrarily thin annulus

Fix a radius $R>0$, an exponent cap $A\ge1$, and
$$
 I=\{G:p_G\le n,\ d_G\le R\},\qquad
 S=\sum_{G\in I} k_G\log(1+R/d_G),\qquad
 k_G=\left\lfloor n/p_G\right\rfloor.
$$
Suppose $k_G\le A$ on $I$.
For $L\ge1$ and $R\le L(R-r)$, [`Strip.Local.minimum`](MandelbrotArea/SurgeryStripMinimum.lean)
gives the following bound at all $|x-c|<r$ and all $i\le n$,
$$
 1\le (n+1)^3\,e^{S+10^{25}LA}
 \left|\frac{D_i(x)}{\prod_{G\in I}
 ((x-a_G)/(c-a_G))^{\lfloor i/p_G\rfloor}}\right|.
$$
The quotient is extended through its removable singularities.
Only the centers in $I$ enter this estimate.
Indeed take the earliest period in $I$ minus one as a cutoff $j$,
or $j=n$ if $I$ is empty. Then $n\le2A(j+1)$.
For points in components centered outside the disk, [use the
linear barrier](MandelbrotArea/SurgeryStripRim.lean) at cutoff $j$
for periods at most $j$, and Koebe distortion for later periods.
Inside each component centered in $I$, the [corresponding factor](MandelbrotArea/SurgeryStripBlock.lean)
compensates the small value of the multiplier.

At a derivative record of constant $C\ge1$, put
$\ell=\log(C(n+1)^3)$ and choose $T\ge1$ with $R\le T(R-d_H)$.
The [signed comparison](MandelbrotArea/SurgeryStripSigned.lean)
for every $H\in I$ satisfying this margin condition is
$$
 k_H\log(d_HJ_H)\ \le\
 \log C+8T\left(1+\ell+S+2\cdot10^{25}T A\right)
  +\sum_{G\in I\setminus\{H\}}
 \left(k_G-\left\lfloor\frac{n\bmod p_H}{p_G}\right\rfloor\right)
 \log\frac{|a_H-a_G|}{d_G}.
$$
Both directions of the Harnack comparison use the disk centered
at $c$, with [the reverse direction](MandelbrotArea/SurgeryStripReverse.lean)
obtained from the half-plane inequality.

In particular take a nearest $H$ and $R=(1+\delta)d_H$
with $0<\delta\le1$, $T=(1+\delta)/\delta$.
By [`Strip.coverage`](MandelbrotArea/SurgeryStripCoverage.lean)
the following condition at infinitely many records for fixed $B$
suffices for coverage,
$$
 10^{27}T^2\left(1+\ell+\sum_{G\in I} k_G\right)
 \le k_H(B+\log k_H).
$$
It allows $\delta$ to vary. All contributing centers lie in the thin
annulus $d_H\le d_G\le(1+\delta)d_H$.
The gap remains to exclude a persistently high count, or bypass it
when $k_H$ is small relative to $\log n$.

## Quadratic count threshold on the nearest annulus

Assume a derivative record at $n$ with constant $C\ge1$. Fix $H$
nearest through $n$, set $d=d_H$, $k=k_H\ge10^{34}$ and take
$R\le2d$, $T\ge1$ with $0<R\le T(R-d)$. Write
$$
 W=1+\log((n+1)^3 C)+\sum_{p_G\le n,\ d_G\le R} k_G.
$$
The new [`Prefix.estimate`](MandelbrotArea/SurgeryPrefixCoverage.lean)
is
$$
 k d J_H \le 10^{40}T^3 W.
$$
It removes the logarithm of the count and allows an arbitrarily
thin annulus. [`Prefix.coverage`](MandelbrotArea/SurgeryPrefixCoverage.lean)
suffices when $T^3W=O(k^2)$ at infinitely many records.
If coverage fails then $T^3W/k^2$ tends to infinity over these
indices. For instance, for fixed $T$ one can use
$R=d(1+\delta)$ with $T=(1+\delta)/\delta$ and $0<\delta\le1$.

### Why the complete-cycle prefix works

Use $m=k p_H$ for the derivative and **keep the same set**
$I=\{G:p_G\le n,\ d_G\le R\}$ of local factors.
Denote the exterior factors from `Strip.Local.minimum` by $F_i$.
By [removing the center zero](MandelbrotArea/SurgeryPrefixFactor.lean),
$$
 (dJ_H)^k= |F_m(a_H)|
     \prod_{G\in I\setminus\{H\}}
     \left(\frac{|a_H-a_G|}{d_G}\right)^{\lfloor m/p_G\rfloor}.
$$
In the record comparison the exponent of each of these factors is
$k_G-\lfloor(n-m)/p_G\rfloor\ge\lfloor m/p_G\rfloor$.
Thus [the upper bound](MandelbrotArea/SurgeryPrefixCap.lean) for
$F_m(a_H)$ inherits the one for $F_n(a_H)/F_{n-m}(a_H)$ with
an additional factor at most $e^S$, independently of how close any
other centers are to $a_H$.

Now use $t=10^{12}r_H$ and the same retained point $x$
as in the four-cycle comparison.
The new bound on $F_m(a_H)$ gives an [inward comparison](MandelbrotArea/SurgeryPrefixShift.lean)
over a distance $t$. Combining it with the [local products](MandelbrotArea/SurgeryPrefixProduct.lean)
gives
$$
 (tJ_H)^k \le
  10^{34} \exp\!\left(
    \frac{64T^2t}{d}
    (1+\ell+S+2\cdot10^{25}T A)
  \right).
$$
Here one can use $A=\sum_{G\in I} k_G$ and $S\le2A$.
Take logarithms and use $10^{11}\le tJ_H\le10^{12}$.
The [same comparison](MandelbrotArea/SurgeryPrefixEstimate.lean)
works at any center with a `Prefix.Test` point, under
the hypotheses of `Prefix.Data`.

## Trimming the count by annular packing

Keep $c$ outside the attracting locus. At a derivative record $n$
with constant $C\ge1$, let $d>0$ be any radius such that
$d_G\ge d$ whenever $p_G\le n$. Use
$W=1+\log((n+1)^3 C)+\sum_{p_G\le n,\ d_G\le2d}k_G$.
Consider any finite set $I$ of [exposed centers](MandelbrotArea/SurgeryShellAccess.lean)
satisfying
$$
 p_G\le n,\qquad k_G\ge\max(10^{34},B),\qquad
 (d_G-d)k_G\le r_G,\qquad B>0 .
$$
The new [count](MandelbrotArea/SurgeryShellCount.lean) and
[weight](MandelbrotArea/SurgeryShellWeight.lean) estimates are
$$
 B^2\,\#I\le10^{68}W,\qquad
 B\sum_{G\in I} k_G\le4\cdot10^{68}W .
$$
Here $d$ need not equal the distance to a center.

Indeed, at any such $G$ the inward step alternative of
`Parabola.alternative` is impossible for every
$0<T\le k_G r_G/10^{20}$. Such a step would reach a center of period
at most $n$ strictly inside the omitted disk.
[The chord argument](MandelbrotArea/SurgeryShellChord.lean) for
$t=10^{12}r_G$ still works when other centers have distance
at least $d_G-t/2$. This gives a [complete cycle test](MandelbrotArea/SurgeryShellTest.lean)
and hence the [lower bound](MandelbrotArea/SurgeryShellEstimate.lean)
$k_G d\le10^{43}W r_G$.

Now let $s=B^2d/(10^{66}W)$.
Choosing $T=d_G-d+s$ gives [a disk in every component](MandelbrotArea/SurgeryShellDisks.lean)
of radius $s/2$ centered at distance exactly $d-s$ from $c$.
All such disks are disjoint, and all lie in the same annulus
$d-2s\le|x-c|<d$. Thus [their count](MandelbrotArea/SurgeryShellRing.lean)
is at most $16d/s$. Sum over dyadic age intervals to get the weight estimate.

In particular, take $d$ to be the closest distance. From the sum in
$W$ one can now [delete every center](MandelbrotArea/SurgeryShellTrim.lean)
with $k_G\ge10^{70}$ and $(d_G-d)k_G\le r_G$ while retaining at
least half of $W$. [`Shell.coverage`](MandelbrotArea/SurgeryShellCoverage.lean)
only requires the reduced count, including its logarithmic term, to be
$O(k_H^2)$ at infinitely many records for $H$ nearest through $n$.
The younger and radially deeper centers are still unaccounted for.

## A gap test using only periods and center distances

[`Previous.shape`](MandelbrotArea/SurgeryPreviousShape.lean)
strengthens the companion alternative. There is an absolute $A\ge1$
such that if $J_H^2|H|\ge2\pi$, there is a center $a_G$ with
$$
 p_G<p_H,\qquad |a_G-a_H|J_H<A .
$$
The period is now strictly smaller. Use
[`Peers.select`](MandelbrotArea/PeerExtraction.lean) to produce
a single-root window directly from the absence of earlier periods,
then apply `Shape.area`.

If coverage fails, at all nearest centers $H$ through $n$
with $k_H\ge10^{22}$, [`Previous.gap_small`](MandelbrotArea/SurgeryPreviousGap.lean)
gives a strictly earlier $G$ with
$k_H|a_G-a_H|/d_H=o(1)$ uniformly as $n\to\infty$.
In particular $k_H(d_{p_H-1}^{\min}-d_H)/d_H=o(1)$,
where $d_j^{\min}$ is the nearest distance through $j$.
A fixed positive lower bound on this last expression infinitely often
at such nearest centers suffices for coverage. No derivative record,
area or multiplier information is required by this gap test.

## The nearest annulus at all cutoffs, without record times

[`TwoScale.coverage`](MandelbrotArea/SurgeryTwoScaleCoverage.lean)
now applies at **arbitrary** cutoffs $n$ and any $c$ outside
the attracting locus. As before, take $H$ nearest through $n$,
$d=d_H$, $k=k_H$, $R\le2d$, $T\ge1$, and $0<R\le T(R-d)$.
Put
$$
 W=1+\log((n+1)^3)+\sum_{p_G\le n,\ d_G\le R} k_G.
$$
It suffices to have $T^3W\le Bk^2$ for a fixed $B\ge1$ at
infinitely many cutoffs. Indeed $k\ge10^{34}$ eventually under
this hypothesis. Then [`TwoScale.Path.estimate`](MandelbrotArea/SurgeryTwoScaleAbsorb.lean)
proves
$$
 d J_H\le 2\cdot10^{42} B \log(4\cdot10^{62}B)\, k.
$$
Thus if coverage fails the ratio $T^3W/k^2$ tends to infinity
uniformly over the indicated choices, including any thin annuli.

### Two different points of the same segment

Let $m=k p_H$, $s=k r_H/10^{20}$,
$t=10^{12}r_H$. Evaluate at $x$ and $y$ on the segment from
$a_H$ toward $c$, with respective displacements $t,s$. The
[depth at $y$](MandelbrotArea/SurgeryTwoScalePath.lean)
is at least $1/k$, so $|D_m(y)|\le64k^2$.
Since $|a_G-y|\ge s$ for all $p_G\le n$, the
[exterior factor](MandelbrotArea/SurgeryTwoScaleEndpoint.lean)
of $D_m$ at $y$ has modulus at most $e^{4U}$ where
$U=W(1+\log(R/s))$. Use the lower modulus estimate for the exterior
factor throughout $B(c,(R+d)/2)$.
[Harnack from $y$ to $a_H$](MandelbrotArea/SurgeryTwoScaleCap.lean)
bounds its value at the center by $e^{10^{28}T^2U}$.
Now compare it at $x$ and $a_H$, incurring a logarithmic cost
at most $10^{29}T^3 U t/d$. Combining the local product estimate
with $|D_m(x)|\le10^{34}$ gives the [new estimate](MandelbrotArea/SurgeryTwoScaleCompare.lean)
$$
 k d\le10^{42}T^3 W r_H(1+\log(R/s)).
$$
When $T^3W\le Bk^2$, take $X=2d/s$, $V=4\cdot10^{62}B$ and use
$2X\le V(1+\log X)$, so $X\le V\log V$.

The finite `Path.prefix_data` packages a single-cutoff derivative
comparison with some finite constant, needed only for reusing the
record-independent product identities in `Prefix.Data`. No uniform
bound on that constant enters the argument. The open case requires
either another method when $k$ is small, or a control of the growing
weight at large $k$.

## Linear local density and the pressure of earlier centers

Under the same assumptions as in the preceding section suppose
$k\ge10^{34}$ and let $10^{12}r_H\le t\le s$ with $2t\le d$.
Set $I=\{G:p_G\le n,\ d_G\le R\}$, $m=k p_H$,
$h_G=\lfloor m/p_G\rfloor$, and define
$$
 Q_G=\frac{t(t+d_G-d)}{|a_H-a_G|^2+t(t+d_G-d)},\qquad
 S(t)=\frac12\sum_{G\in I\setminus\{H\}}h_G Q_G.
$$
Each $Q_G$ is nonnegative. The new
[`Pressure.Test.estimate`](MandelbrotArea/SurgeryPressureEstimate.lean) is
$$
 (k+S(t))d\le 10^{30}T^3 W(1+\log(R/s))t .
$$
At derivative records with constant $C\ge1$, one can replace
$10^{30}W(1+\log(R/s))$ by $10^{29}(W+\log C)$.
For $t+d\le R$ the [local weight](MandelbrotArea/SurgeryPressureDisk.lean)
$L_m(t)=\sum_{p_G\le m,\ |a_G-a_H|\le t}h_G$ satisfies
$L_m(t)\le4(k+S(t))$, since the terms in this disk have $Q_G\ge1/2$.
Thus the local count is at most a linear fraction in $t/d$
of the indicated global budget.

Indeed at $x$ on the inward segment, $|x-a_H|=t$, the
[exact chord comparison](MandelbrotArea/SurgeryPressureChord.lean)
now retains every positive radial gain,
$$
 e^{Q_G/2}|a_H-a_G|\le e^{t/d}|x-a_G| .
$$
This follows by squaring and using $e^{-Q_G}\ge1-Q_G$.
The [profile](MandelbrotArea/SurgeryPressureCycles.lean)
gives $|D_m(x)|\le(tJ_H)^4$ throughout the range of $t$.
Consequently the [logarithmic comparison](MandelbrotArea/SurgeryPressureLog.lean)
bounds $S(t)+(k-4)\log(tJ_H)$ by the logarithmic exterior cost
plus $(t/d)\sum_{G\in I}k_G$.

### An obstruction at every displacement

[`Pressure.coverage`](MandelbrotArea/SurgeryPressureCoverage.lean)
requires only $T^3Wt\le B s(k+S(t))$ at infinitely many cutoffs
for some fixed $B\ge1$. Take $R=2d$, $T=2$.
If coverage fails, [`Pressure.dilution`](MandelbrotArea/SurgeryPressureDilution.lean)
forces
$$
 B s L_m(t)<W t
$$
for every fixed $B\ge1$ at every sufficiently late cutoff,
uniformly for $10^{12}r_H\le t\le s/2$.
In particular $L_m(s/2)/W$ tends to zero.
[`Pressure.multiples`](MandelbrotArea/SurgeryPressureMultiples.lean)
then gives a restriction involving only local periods through $p_H$,
$$
 B k^2\!
 \sum_{\substack{p_G\le p_H\\|a_H-a_G|\le\alpha r_H}}
      \left\lfloor\frac{p_H}{p_G}\right\rfloor
 < \alpha W,\qquad
 10^{12}\le\alpha\le k/(2\cdot10^{20}) .
$$
The sum includes $H$ and can absorb arbitrarily many earlier centers.
This refines the quadratic count obstruction. It remains to exclude
a large weight away from the chosen center, or supply coverage in
a regime where the center is not old.

## Large gains at differences of derivative records

Write $P_j(c)=f_c^j(c)$ and $D_j(c)=(f_c^j)'(c)$.
Suppose $c\in E$ and fix $A\ge1,\ \delta>0$.
Say that $j$ is a record if $|D_j|\le A|D_i|$ for all $i\le j$.
Assume arbitrarily large $p$ have a closest center $a_H$ through
period $p$ of exact period $p$, and some $0\le m<p$ satisfies

* Both $m$ and $p+m$ are records.
* Every center of period at most $p+m$ within
  $(1+\delta)|a_H-c|$ of $c$ has period $p$.

[`Younger.coverage`](MandelbrotArea/SurgeryYoungerCoverage.lean)
proves `Ample c` in this case. Neither the lag $m$ nor the number of
equal-period centers in the disk needs a fixed bound.
Equivalently, if coverage fails and a new period $p$ reduces the
previous nearest-center distance by a factor at least $1+\delta$,
then for every such $m$ some center of period strictly between $p$
and $p+m+1$ must lie in that disk, for all large $p$.
See [`Younger.contact`](MandelbrotArea/SurgeryYoungerContact.lean).

For the proof take $Q=P_p(c)$, $d=|Q-c|$.
An earlier root $f_c^i(z)=0$ with $i<m$ moves holomorphically
as $g(x)$ over the parameter disk. There $g(x)-x$ never vanishes.
Consequently the function
$$
 F(x)=P_{p-1}(x)/\sqrt{g(x)-x}
$$
is holomorphic and vanishes at every center of period $p$.
Both signs $\pm1$ are omitted, since $F(x)^2=1$ would give
$P_{p+i}(x)=0$ and $p<p+i+1<2p$.
[Schottky comparison](MandelbrotArea/SurgeryYoungerWindow.lean)
with the marked zero at $a_H$ bounds $|F|$ on the concentric disk
of radius $(1+\delta/2)|a_H-c|$. It bounds $|F^2-1|$ away from zero.
Thus all earlier roots stay uniformly separated from $c$ and $Q$
in units of $d$. At the record $m$ the existing dynamical
inverse estimates and [`Younger.along`](MandelbrotArea/SurgeryYoungerTail.lean)
now give $|D_j|\le C|(f_c^m)'(Q)|$ for some $j\le m$.
Using the record at $p+m$ gives a [uniform bound on $|D_p|$](MandelbrotArea/SurgeryYoungerOnly.lean).

If some such root lies within $K d$ of $c$, then $|F(c)^2|\ge 1/K$.
A [finite Blaschke estimate](MandelbrotArea/SurgeryYoungerZeros.lean)
bounds the number of centers inside the disk of radius
$(1+\delta/4)|a_H-c|$ by a constant depending only on $K,\delta$.
The [equal-period estimate](MandelbrotArea/EqualEstimate.lean) therefore applies.
Otherwise, choosing $K$ sufficiently large, the record at $m$ gives
[injectivity](MandelbrotArea/SurgeryYoungerFar.lean) of $f_c^m$
on a disk at $c$ containing a large multiple of the scale $d$.
[Local derivative comparison](MandelbrotArea/SurgeryYoungerShift.lean)
on this disk and the record at $p+m$ imply the scaled record condition
at $p$ from [`Gap.Local.quiet_scaled`](MandelbrotArea/RimReturnGapLocalScale.lean),
incompatible with the fixed gain if coverage fails.

The result leaves open the existence of such differences of records,
including the alternatives of small gains and successive different
periods in the enlarged disk.

## Simultaneous inverse disks and removal of the lag hypothesis

The record condition at $m$ can be dropped completely.
[`Cascade.single_period`](MandelbrotArea/SurgeryCascadeTwo.lean)
only needs arbitrarily late derivative records $N$ with a nearest
center $a_H$ through $N$, of period $p$, and a fixed $\delta>0$ such
that every center of period at most $\min(N,2p)$ in the disk
$B(c,(1+\delta)|c-a_H|)$ has period $p$. In particular, if coverage
fails, every sufficiently late record has **two distinct periods**
in the thin annulus at the nearest distance, one equal to $p$ and
the other at most $\min(N,2p)$. No count of equal-period peers or
bound on $N/p$ enters. [`Cascade.every`](MandelbrotArea/SurgeryCascadeEvery.lean)
also treats a closest center through $p$ at any fixed gain, whether
or not that center remains closest through $N$.

### The inverse estimate

For $R>0$ suppose
$$
 514R < |D_i|\,|P_j|^2 \qquad(i+j<n).
$$
Then [`Cascade.family`](MandelbrotArea/SurgeryCascadeFamily.lean)
gives a univalent inverse of $f_c^m$ on $B(P_m,R)$ sending $P_m$ to $c$
for **all** $m\le n$. This statement does not need a derivative record,
a parameter gap, or any renormalization hypothesis.

The [midpoint estimate](MandelbrotArea/SurgeryCascadeMiddle.lean)
uses two inverse branches $g,f$ of the same iterate over disks of
equal radius $R$, each parametrized by the unit disk. If $g(v)=f(0)$
for $|v|<1$, then
$$
 |g(0)-f(0)|\,|(f_c^i)'(f(0))|\le514 R.
$$
Indeed the branches [agree](MandelbrotArea/SurgeryCascadeOverlap.lean)
on the overlap, so $g(v/2)=f(-v/2)$.
At each half step Koebe bounds the distance by twice the derivative
at the center and bounds the ratio of forward derivatives both ways
by $16$. This costs $2(1+16^2)$ regardless of proximity to the rim.

Induct on $m$. In pulling $B(P_m,R)$ back through $i<m$ steps,
a failure to continue would require a branch through $P_{m-i}$
meeting $c$. Compare to the inverse based at $P_i$ through $c$
from the induction hypothesis. The midpoint estimate would give
$|P_{m-i-1}|^2 |D_i|\le514R$. This proves the induction. The same
argument lifts the orbit of any $z$ for which
$|f_c^{m-i}(z)-c|\,|D_i|>514R$ for $i<m$.
If this also holds at $i=m$, Koebe gives
$R\le4|z-c|| (f_c^m)'(z)|$, since any encounter with $c$ at the
final step is excluded too.

### Two intervals on the orbit

Suppose $p+m$ is a record at constant $A$ and
$$
 d\le \min(|P_i|^2,|P_{p+i}|^2)\quad(0\le i<m),\qquad d>0 .
$$
Take $R=d|D_{p+m}|/(1024A)$. The preceding lift at $z=P_p$
gives [injectivity of $f_c^m$](MandelbrotArea/SurgeryCascadeInverse.lean)
on $B(P_p,d|D_p|/(4096A))$. If $d\le|P_p-c|$ it also gives
[`Separated.derivative`](MandelbrotArea/SurgeryCascadeSeparation.lean),
$$
 d|D_p|\le4096 A |P_p-c|.
$$
If instead $d>32768 A L |P_p-c|$, local growth bounds give
$|D_p|\le2A|D_i|$ whenever $i\le p$ and
$|P_i-P_p|\le L|P_p-c||D_p|$.

Consequently if coverage fails and there is a fixed gain at a late
period $p$, every subsequent record $p+m$ forces
[a comparable visit](MandelbrotArea/SurgeryCascadeGain.lean) on at
least one of these intervals, and [a precritical point](MandelbrotArea/SurgeryCascadeRoot.lean)
of depth less than $m$ within a fixed multiple of $|P_p-c|$ from $c$.
These conclusions hold for arbitrary $m$.

In the single-period disk when $m<p$, the omitted signs from the
preceding section give [both interval bounds](MandelbrotArea/SurgeryCascadeTube.lean)
with $d$ a fixed fraction of $|P_p-c|$, by `earlier_clear` and
`Growth.earlier_lower`. The bound for $|D_p|$ and the nearby
precritical point now give [coverage](MandelbrotArea/SurgeryCascadeCoverage.lean)
by the same Blaschke and equal-period argument. For $m\ge p$ the
[double-period estimate](MandelbrotArea/DoubleCoverage.lean) directly
supplies a different period in the enlarged disk if coverage fails.

The remaining case has genuinely different periods entering the
enlarged disk at every late record. No result here excludes that case
at all infinitely renormalizable parameters.

## Allowing many different periods

Keep the record $N=p+m$ above, $p$ the period of a nearest
center $a_H$, and assume $m<p$. Take a fixed $0<\delta\le1$
and $R=(1+\delta)|a_H-c|$. Suppose no period below $p$ occurs
inside $B(c,R)$.

[`FiniteSheet.coverage`](MandelbrotArea/SurgeryFiniteSheetCoverage.lean)
allows periods from $p+1$ through $N$ in the disk with two hypotheses.
The constants are independent of $p,m$.

* For some $B\ge1$, $|P_p(c)-c|\le B|z-c|$ whenever $f_c^i(z)=0$
  with $i<m$.
* For every $i<m$ and every holomorphic choice $g(x)$ of a root
  $f_x^i(g(x))=0$ on the disk, there are at most $q$ parameters
  $x$ there with $P_p(x)=g(x)$.

The test applies if these hypotheses hold at arbitrarily large $p$.
The number of branches, distinct periods, and equal-period peers of
$a_H$ are unrestricted. Conversely, under failure of coverage with
the first hypothesis, [`FiniteSheet.crowd`](MandelbrotArea/SurgeryFiniteSheetCrowd.lean)
forces arbitrarily many distinct centers of the same period $p+i+1$
on one such branch. The period is exact because any proper divisor
would be smaller than $p$.

The proof uses the same square root $F$ as for one period. Now
$(1\pm F)/2$ can take values zero and one at up to $q$ exceptional
parameters, all outside the nearest open disk. A marked zero of $F$
and [propagation of a lower bound](MandelbrotArea/SurgeryFiniteSheetLower.lean)
give a uniform lower bound on $|F(c)^2-1|$. This and the first
hypothesis recover the derivative bound using `Cascade.derivative`.
To count the peers of $a_H$, start from the nearby preimage given
by `Cascade.root`. The value $|F(c)|$ then lies between two fixed
positive constants. [Upper propagation](MandelbrotArea/SurgeryFiniteSheetDisk.lean)
uses a circle avoiding all exceptional points around each new sample,
Schottky along that circle, and the maximum principle. The resulting
bound on the smaller disk gives the same finite zero estimate as before.

What remains here includes proving or avoiding the first hypothesis,
and dealing with arbitrarily many contacts on a single branch.

## Distinct centers forced by the nearest dynamic roots

Let $N=p+m$ be a low derivative record as above and let $a_H$ be
a center of period $p$. Write $h=|a_H-c|$, $d=|P_p(c)-c|$.
[`OneBranch.Stage`](MandelbrotArea/SurgeryOneBranchData.lean)
requires $m<p$, no center of period below $p$ in $B(c,(1+\delta)h)$,
no center of period $p$ in $B(c,h)$, and no center of period at most
$N$ in $B(c,h/2)$. In particular $H$ can be superseded by a closer
center before the derivative record.

Suppose the parameter is exceptional and `Ample c` fails. For fixed
$L\ge1$, $0<\delta\le1$ and all sufficiently late such records,
[`OneBranch.injection`](MandelbrotArea/SurgeryOneBranchInjection.lean)
gives an injection into the centers in $B(c,(1+\delta)h)$ from
all points $z$ with $f_c^i(z)=0$ for some $i<m$ and
$|z-c|\le L|y-c|$ for every root $f_c^j(y)=0$, $j<m$.
The center assigned to $z$ has exact period $p+i+1$.
In fact [`OneBranch.prescribed`](MandelbrotArea/SurgeryOneBranchPrescribed.lean)
forces a center on the indicated moving branch $g(c)=z$. If the same
center were assigned twice, the two depths would agree by the period
formula, and uniqueness of continuation would identify the roots.
This removes the two hypotheses used in `FiniteSheet.coverage` from
the necessary center count.

Here is the strengthened sufficient condition behind the proof.
Suppose at arbitrarily late stages $d\le B|P_i(c)|^2$ for all $i<m$.
A single moving branch with $d/K\le|g(c)-c|\le Kd$ and at most
$q$ collisions $P_p(x)=g(x)$ in $B(c,(1+\delta)h)$ suffices for
[`OneBranch.test`](MandelbrotArea/SurgeryOneBranchEstimate.lean).
Bounds on the number of collisions of all other branches are unnecessary.
The chosen branch bounds $|P_p(x)-x|/|g(x)-x|$ on the disk of radius
$(1+\delta/2)h$ and thus bounds the number of period $p$ peers there.
For another branch $Y$ starting near $P_p(c)$, comparison of two
moving roots bounds
$W(x)=1-(P_p(x)-x)/(Y(x)-x)$ on that disk. This function omits zero
and one on the central disk of radius $h/2$ and takes the value one
at $a_H$. An [annulus estimate](MandelbrotArea/SurgeryOneBranchAnnulus.lean)
and [Schottky's theorem](MandelbrotArea/SurgeryOneBranchCentral.lean)
force a uniform positive lower bound for $|W(c)|$. This supplies the
required separation at $P_p(c)$ simultaneously for all earlier roots.

If a prescribed branch were omitted, [`Stage.omitted`](MandelbrotArea/SurgeryOneBranchOmitted.lean)
would give $d\le C|g(c)-c|$. The comparison with every earlier root
would give the first hypothesis of `FiniteSheet.coverage` and thus the
orbit bound. The nearby root from `Cascade.root` would then bound
$|g(c)-c|/d$ from above, contradicting `OneBranch.test` with $q=0$.

Still open are stages with no uniformly bounded number of collisions
on a suitable branch, exceptionally small earlier critical values,
and how to supply enough stages when many periods accumulate together.

## Two periods without a hypothesis on the critical orbit

Keep $p,m,N,\delta,h,d$ and `OneBranch.Stage` as above.
[`SingleDeep.pair_coverage`](MandelbrotArea/SurgerySingleDeepPairCoverage.lean)
proves `Ample c` if at arbitrarily late such stages

* the centers of period at most $N$ in $B(c,(1+\delta)h)$ have at most
  two distinct periods, and
* each continued branch $f_x^i(g(x))=0$, $i<m$, has at most $q$
  collisions $P_p(x)=g(x)$ in the disk for a fixed $q$.

Thus the test has no further hypotheses on the critical orbit.
Conversely [`SingleDeep.pair`](MandelbrotArea/SurgerySingleDeepPair.lean)
says that if coverage fails, at all late two-period stages there is a
branch with $|g(c)-c|$ comparable to $d$ carrying arbitrarily many
distinct centers of the second period. The comparison constant is
independent of the number of contacts requested.

Here are the main steps of the proof. Put $Q=P_p(c)$.

1. For a sufficiently small fixed multiple of $d$, any precritical
   point in this range of $c$, of depth $i<m$, forces a center of
   exact period $p+i+1$ by the omitted-value estimate. Thus all such
   points have a single depth $j$. If $j<m/2$ and such a point is
   especially close to $c$, [`SingleDeep.duplicate`](MandelbrotArea/SurgerySingleDeepDuplicate.lean)
   produces another one at depth $2j+1<m$. To see this, pull back a disk
   about zero at the square root of the distance scale. Earlier
   critical values do not obstruct the pullback. Too large an inverse
   derivative would create an attracting cycle. Thus one can return
   to the prescribed point at the cost of a bounded enlargement.
   [`Thin.shield`](MandelbrotArea/SurgerySingleDeepThin.lean) gives
   $|y-c|\ge d/B$ for all precritical points $y$ of depth $i<m/2$.
2. This half-length condition suffices for a derivative bound if all
   precritical points of depth $i<m$ stay at least $d/L$ from $Q$.
   This is [`SingleDeep.derivative`](MandelbrotArea/SurgerySingleDeepDerivative.lean).
   At a suitable scale $r^2$ comparable with $d$ there can be at most one
   small value $|P_j(c)|\le r$, necessarily $j\ge m/2$. A small shifted
   value $|f_c^i(Q)|$ would produce an actual root near $Q$ unless the
   inverse branch meets $c$. At a meeting the only possible depth is
   $j$. The orbit point $f_c^{i-j}(Q)$ still lies in the controlled
   first segment. [Comparison with the inverse through $c$](MandelbrotArea/SurgerySingleDeepTerminal.lean)
   rules out this meeting.
3. For a pullback from the endpoint, a meeting with $c$ at depth
   $i>j$ can be analyzed $j+1$ steps forward. Now the comparison
   branch starts at $P_{j+1}(c)$ and has length $i-j-1\le j$.
   [Its slope](MandelbrotArea/SurgerySingleDeepSibling.lean) has a lower
   bound from the record, independent of $|P_j(c)|$.
   A [midpoint comparison](MandelbrotArea/SurgerySingleDeepCrossing.lean)
   therefore prevents the meeting when $P_{j+1}(c)$ is very close to
   $c$. Otherwise the previous two-segment estimate applies.
4. A bounded number of contacts on one branch at the comparable scale
   now gives [`SingleDeep.coverage`](MandelbrotArea/SurgerySingleDeepCoverage.lean)
   by the previous one-branch argument. There must be a branch at that
   scale under failure of coverage. Indeed an empty, sufficiently large
   band about that scale enlarges both clearances used above. For the
   possible small $P_j(c)$, the actual nearby preimage must lie inside
   the small end of the band. This improves the lower bound for $|D_j|$.
   The resulting [large univalent disk](MandelbrotArea/SurgerySingleDeepLarge.lean)
   at $Q$ yields `Gap.Local.Scaled` and precludes the fixed gain.
   [`SingleDeep.crowd`](MandelbrotArea/SurgerySingleDeepCrowd.lean)
   only needs half-length clearance in this argument.

It remains to exclude the many contacts on one branch or obtain coverage
from them, and to handle many distinct periods or the absence of a fixed
gain at the required records.

## Any fixed number of periods

[`Blocks.bounded`](MandelbrotArea/SurgeryBlocksBounded.lean)
extends the two-period criterion to any fixed number of distinct
periods up to $N$ in the enlarged disk. More specifically, if
coverage fails, [`Blocks.forced`](MandelbrotArea/SurgeryBlocksBounded.lean)
forces arbitrarily many collisions on a single branch with
$|g(c)-c|$ comparable to $d$ at every late stage satisfying the period
count. The depth and number of branches can both vary with the stage.

Here is how the dynamic argument avoids assuming a bound on all
earlier critical values. Suppose fewer than $q$ distinct periods
strictly between $p$ and $N+1$ occur in the disk, and put
$J=\lfloor m/q\rfloor$.

* [`Blocks.spread`](MandelbrotArea/SurgeryBlocksFew.lean) starts with
  any root of $f_c^j$ at distance at most $R$ from $c$, $j<J$.
  It gives roots of at least $q$ distinct depths below $m$ within
  $C_q R$. Either one finds successively shorter depths or the
  [isolated root](MandelbrotArea/SurgeryBlocksMultiples.lean)
  supplies the required multiples of its return time. Each sufficiently
  close root forces a center of the corresponding period.
  Thus precritical points through depth $J-1$ avoid $B(c,d/B)$
  for a constant $B$ depending only on the period bound and the
  parameter margin.
* [`Blocks.derivative`](MandelbrotArea/SurgeryBlocksDerivative.lean)
  only needs this fraction of the former clearance, along with the
  separation of $Q=P_p(c)$ from the roots through depth $m-1$.
  It uses induction over the number of intervals of $J+1$ iterates.
  In the proof, $r$ denotes a fixed small multiple of $\sqrt d$.
  On encountering $c$ in a pullback of depth $i$, mark the last
  $\ell\le i$ for which $|P_\ell(c)-c|\le(r/2)^2$. Either $\ell=0$
  or $\ell>J$. Composing with $f_c^\ell$ lets one compare inverses of
  length $i-\ell$.
* For a small terminal value, [`Blocks.Meet.first`](MandelbrotArea/SurgeryBlocksVisit.lean)
  rules out every meeting except at the starting point, provided
  the shifted orbit avoids zero up to $J$ steps before the terminal
  value. In this comparison $i-\ell\ge J$. The slope of the segment
  starting at $P_\ell(c)$ is bounded below by a fixed multiple of
  $1/r$ by [the first-return estimate](MandelbrotArea/SurgeryBlocksPrice.lean).
  The starting point case is controlled by the derivative of the
  ordinary critical orbit. [`Blocks.terminal`](MandelbrotArea/SurgeryBlocksTerminal.lean)
  then bounds every shifted value from below. Only one loss of scale
  per block is needed.
* A separate [induction for arbitrary endpoints](MandelbrotArea/SurgeryBlocksRuleStep.lean)
  expresses the lower bound for the final slope using the minimum
  derivative in the original record. A comparison segment starting
  near $c$ is treated at the smaller scale of its own distance to $c$.
  This makes the distance cancel out of the slope estimate.
  [`Blocks.control`](MandelbrotArea/SurgeryBlocksControl.lean) combines
  these inductions. Once again the [empty-band argument](MandelbrotArea/SurgeryBlocksBand.lean)
  supplies an actual root at the required scale under failure of coverage.

## A count test directly at the derivative records

At a low derivative record $N$, let $h_N$ be the distance to the
nearest center of period at most $N$. Take $0<\delta\le1$.
[`Windows.coverage`](MandelbrotArea/SurgeryWindowsCoverage.lean)
proves `Ample c` if at arbitrarily late records the centers of period
at most $N$ inside $B(c,(1+\delta)h_N)$ have a uniformly bounded
count and all have period strictly larger than $N/2$. No gain or
separation hypothesis needs to be supplied.

Indeed if only the number of distinct periods is bounded, a
[finite descent](MandelbrotArea/SurgeryWindowsSelect.lean) selects
one with a uniform relative margin from all earlier periods while
remaining inside the enlarged disk. It satisfies the stage requirements.
Hence [`Windows.contacts`](MandelbrotArea/SurgeryWindowsContacts.lean)
forces arbitrarily many centers on one continued branch if coverage
fails. [`Windows.old`](MandelbrotArea/SurgeryWindowsCoverage.lean)
shows that failure with bounded total count forces a center of period
at most $N/2$ inside every fixed relative enlargement for all late
such records. Neither this older-center alternative nor the possibility
of unbounded counts has been eliminated.

## Equality and shorter periods at a derivative record

[`Twice.old`](MandelbrotArea/SurgeryTwiceCoverage.lean) sharpens
the count test. If coverage fails, a bounded total count in the
enlarged nearest-center disk at a sufficiently late low record $N$
forces a period $p<N/2$ in the disk such that **no** $i\in[p,2p]$
is low with the same constant. [`Twice.coverage`](MandelbrotArea/SurgeryTwiceCoverage.lean)
is the resulting sufficient condition for coverage.

The equality case $N=2p$ requires continuation across period-$p$
centers. Write $Q(x)=P_p(x)$ and suppose $g(x)$ is a continued root of
depth $p-1$. The difference $f_x^{p-1}(g(x))-P_{p-1}(x)$ is
$(g(x)-x)h(x)$ for a holomorphic divided difference $h$. Therefore
$1-(Q(x)-x)/(g(x)-x)$
[extends](MandelbrotArea/SurgeryTwiceRatio.lean) as $1+P_{p-1}(x)h(x)$,
with value one at every period-$p$ center. This allows the same bound
on the number of preimages of zero and one as for smaller depths.
[`Twice.gap`](MandelbrotArea/SurgeryTwiceGap.lean) supplies the
strictly older period with clearance from its predecessors. The test
leaves open unbounded counts and very old periods followed by a long
interval without a low derivative record.

## Shifted parameter contacts

[`ShiftBridge.bridge`](MandelbrotArea/SurgeryShiftBridgeRoom.lean)
transports an upper derivative bound from a moving point $Q(c)$ to
a second point $g(c)$ when their continuations meet at a parameter
$a$. Here $Q$ and $g$ avoid the parameter $x$ and all roots of
depth less than $m$ over a disk free of centers through period $m$.
Write $d=|g(c)-Q(c)|$. The assumptions include a definite relative
margin in parameter space, $|Q(c)-c|\le T d$, and
$|g(x)-x|\le B|Q(x)-x|$ on an intermediate disk. In the dynamic plane
it suffices that

* $c$ is nonattracting and $m<q(J+1)$,
* the roots at $c$ through depth $J-1$ have distance from $c$ at
  least $d/L$,
* $M>0$ is a lower bound for $|D_i|$ through $i=m$, and
  $|(f_c^m)'(Q(c))|\le A M$.

The conclusion is $|(f_c^m)'(g(c))|\le C M$ and injectivity of $f_c^m$
on $B(g(c),\alpha d)$ for uniform $C,\alpha>0$.

The proof uses the existing `Growth` corridor construction. The
[logarithms](MandelbrotArea/SurgeryShiftBridgeLogs.lean) have exponential
$(Y-g)/(Y-Q)$ for the mark $Y(x)=x$ and for each continued earlier root.
At $a$ the logarithms are zero. Comparing $Q$ and $g$ separately to $Y$
[at the contact](MandelbrotArea/SurgeryShiftBridgeCompare.lean)
gives a uniform upper modulus on an intermediate disk. A
[logarithmic bound](MandelbrotArea/SurgeryShiftBridgeLog.lean) and
[coherence](MandelbrotArea/SurgeryShiftBridgeCoherence.lean) yield
a dynamic corridor joining $Q(c)$ to $g(c)$. This avoids both $c$
and all earlier roots, even when there are arbitrarily many contacts
on the branch. The block induction gives
[derivative lower bounds](MandelbrotArea/SurgeryShiftBridgeRate.lean)
throughout a thickening of the corridor. Applying `Growth.connected`
to $f_c^m-f_c^m(Q(c))$ [propagates the upper bound](MandelbrotArea/SurgeryShiftBridgeFlow.lean).

[`ShiftBridge.ReturnAt`](MandelbrotArea/SurgeryShiftBridgeReturn.lean)
specializes to an actual critical relation. Take $i,j\le n$. On
$B(c,R)$ assume no center through period $\max(n+1,i+1+j)$. Let
$W$ be a continued root of depth $j+1$ with $W(a)=P_i(a)$,
$(1+\delta)|a-c|\le R$, and assume $|P_i(c)|^2\le B|y-c|$ for all
roots $y$ through depth $n$. Take $Q=P_{i+1}$ and $g(x)=f_x(W(x))$.
[`ShiftBridge.inside`](MandelbrotArea/SurgeryShiftBridgeInside.lean)
proves the needed uniform upper bound in parameter space from the
nearest-root estimates of `Span`.

[`ShiftBridge.close`](MandelbrotArea/SurgeryShiftBridgeCoverage.lean)
proves that under failure of coverage, at every sufficiently late
such contact with
$$|(f_c^j)'(Q(c))|\le A\min_{\ell\le j}|D_\ell|,$$
the relative displacement $|g(c)-Q(c)|/|Q(c)-c|$ must be arbitrarily
small. The contrapositive [`ShiftBridge.coverage`](MandelbrotArea/SurgeryShiftBridgeCoverage.lean)
uses no count bound. The derivative condition follows from a low record
at $i+1+j$ and a fixed positive lower bound for $|D_{i+1}|$ by
[`ShiftBridge.low_flat`](MandelbrotArea/SurgeryShiftBridgeSlope.lean).

## Arbitrarily small displacement

The following argument removes the relative displacement hypothesis.
Here $m=i+1+j$, $Q=P_{i+1}(c)$, $w=g(c)$, and $e=|w-Q|$. At first
assume a bounded number of contacts $g(x)=P_{i+1}(x)$ on the
parameter disk. The [bounded-count lift](MandelbrotArea/SurgeryInnerBridgeHits.lean)
and the [corridor construction](MandelbrotArea/SurgeryInnerBridgePath.lean)
now give a path from $Q$ to $w$ at scale $e$, even if $e/|Q-c|$
is arbitrarily small. The previous slope estimate used $|Q-c|$
in the denominator and would not suffice.

The new [product estimate](MandelbrotArea/SurgeryInnerBridgeProduct.lean)
is purely dynamic. Suppose that $x,z$ are within $Kd$ of one another,
$K\ge1$, all earlier roots through depth $j-1$ have distance at least
$d$ from $z$, and $|P_l(c)|^2\ge d$ for $l<j$. If $M>0$ is a lower
bound both for $|(f_c^j)'(x)|$ and for $|D_i|$ through $i=j$, then
for **every** split $j=l+1+k$,
$$
 d M\le 10^8 K^2 |f_c^l(z)|^2 |D_k|.
$$
Indeed, if the right side were smaller, the first $l$ iterates
[would have an inverse](MandelbrotArea/SurgeryInnerBridgeSite.lean)
over a disk about $f_c^l(z)$ of radius $\sqrt d/2$. The location of
the inverse image of zero bounds $d|(f_c^l)'(z)|$ by $2|f_c^l(z)|$.
Consequently the disk of injectivity around $z$ reaches $x$ with room
for a derivative comparison. A [second inverse](MandelbrotArea/SurgeryInnerBridgeSuffix.lean)
at $c$ for the last $k$ iterates controls their derivative at
$f_c^{l+1}(x)$ by $2|D_k|$. This contradicts the assumed lower bound
for the derivative at $x$.

The product estimate gives an inverse through $z$ at radius
$dM/(10^{11}K^2)$. The same derivative comparison, now for the whole
segment from $z$ to $x$, gives
[`InnerBridge.Site.rate`](MandelbrotArea/SurgeryInnerBridgeRate.lean),
$$M\le10^{13}K^3 |(f_c^j)'(z)|.$$
This bound is independent of $|z-c|$. One can take $x=Q$ and $d$
a small fixed multiple of $e$. [`InnerBridge.coverage`](MandelbrotArea/SurgeryInnerBridgeSlope.lean)
follows from derivative transport along the corridor and the existing
criterion for a bounded multiplier at a contact.

## A uniform count on each complementary branch

[`PrefixPacking.count`](MandelbrotArea/SurgeryPrefixPackingLists.lean)
supplies the count needed above. It bounds contacts $P_i(x)=W(x)$
on each continued root $W$ of depth $s>0$ under clearance through
period $i+s$ and `Gap.Shielded c i B`. The bound is uniform in both
lengths, given a fixed parameter margin.

For each such contact $a$ continue the full root $Y$ of depth $i+s$
with $Y(a)=a$. Its value $Y(c)$ maps under $f_c^i$ to $W(c)$ by
uniqueness of continuation. The [full contact path](MandelbrotArea/RescaleContactPath.lean)
stays away from earlier roots, so its starting point shows that
$|Y(c)-c|\le C|P_i(c)|^2$. If the distance is very small, use the
straight segment. Otherwise the same path works at scale $|P_i(c)|^2$
with uniform constants. Applying the existing `Gap.PhaseTube.injective`
to this shorter prefix proves
[uniform injectivity](MandelbrotArea/SurgeryPrefixPackingUniform.lean)
near $Y(c)$. There are [boundedly many](MandelbrotArea/SurgeryPrefixPackingFibers.lean)
possible values in any one fiber, and each full branch has boundedly
many contacts. Combining $W$ and $-W$ bounds the count for $g=P_{i+1}$.

The resulting [`PrefixPacking.obstruction`](MandelbrotArea/SurgeryPrefixPackingCoverage.lean)
applies under failure of coverage at every sufficiently late $m$
with a fixed positive gain in nearest-center distance. For each split
$m=i+1+j$ satisfying
$$ |P_i(c)|^2\le B|y-c|\qquad (f_c^k(y)=0,\ k\le\max(i,j)), $$
and any fixed $A\ge1$, one must have
$$ |D_m|>A |D_{i+1}| |D_l| \quad\text{for some } l\le j. $$
[`PrefixPacking.coverage`](MandelbrotArea/SurgeryPrefixPackingCoverage.lean)
is the contrapositive criterion. It needs neither bounded counts nor a
lower displacement bound. Finding infinitely many gains with such a
split and the reverse derivative inequality for all $l\le j$ remains
open.

## Products at the relevant earlier lengths

The proof of `InnerBridge.Site.rate` in fact only uses
$$d M\le |P_l|^2|D_k| \qquad(k+l<j),$$
in place of the separate bounds on $M$ and $d$ involving the original
critical orbit. The inverse in the proof of `Site.first` uses half
the minimum of $|P_i|$ through the length of the first segment.
This gives a [weighted transport theorem](MandelbrotArea/SurgeryInnerBridgeFlow.lean).

Write $\rho_n$ for the distance of $c$ to the nearest root of depth
at most $n$. Applying weighted transport at $x=c$ gives
[`WholeProduct.obstruction`](MandelbrotArea/SurgeryWholeProductCoverage.lean).
If coverage fails, at every sufficiently late $n$ with fixed positive
gain and bounded $|D_{n+1}|$, for any fixed $A>0$ there must be some
$k+l<n$ with
$$A |P_l|^2|D_k|<\rho_n |D_n|.$$
Indeed the existing `Rescaling.forced_marked` supplies arbitrarily
close roots, one reached by a parameter contact. The reverse product
inequalities would give uniform [injectivity](MandelbrotArea/SurgeryWholeProductIsolation.lean)
near the marked root. No protected split is needed here.
[`WholeProduct.critical_coverage`](MandelbrotArea/SurgeryWholeProductCritical.lean)
uses the simpler sufficient test with $\min_{i\le n}|P_i|^2$ in
place of $\rho_n$, by the first-root bound.

For a split $m=i+1+j$ with `PrefixPacking.Protected c i j B`, assume
instead $|D_m|\le A|D_i|$. Under failure of coverage at sufficiently
late fixed positive gains, [`AdaptiveProduct.obstruction`](MandelbrotArea/SurgeryAdaptiveProductGain.lean)
forces
$$ A |P_l|^2 |D_k| < \rho_{m-1}|D_m| \qquad \text{for some }k+l<j.$$
The [prefix estimate](MandelbrotArea/SurgeryAdaptiveProductMarked.lean)
proved by propagating Koebe bounds along the marked path gives
$|w-Q|\le C\rho_{m-1}|D_{i+1}|$. This cancels the corresponding
factor in the complementary derivative.
[`MovingProduct.obstruction`](MandelbrotArea/SurgeryMovingProductGain.lean)
gives a second test using the scale $|P_i|^2$ directly.
These conditions have not been established at infinitely many gains
for all infinitely renormalizable parameters.

## A simultaneous close visit and small product

The witness in the whole product test can now satisfy a second condition.
For every fixed gain threshold $\delta>0$ and $A>0$, there is $C\ge1$
independent of the derivative bound. Under failure of coverage in the
exceptional set, [`LocalProduct.obstruction`](MandelbrotArea/SurgeryLocalProductObstruction.lean)
gives at every sufficiently late gain of at least $\delta$ with bounded
$|D_{n+1}|$ a pair $i+j<n$ such that
$$
 A |P_j|^2 |D_i| < \rho_n |D_n|,\qquad
 |P_i-P_n|\le C\rho_n|D_n|.
$$
Thus both inequalities hold at one index $i$ and the second compares
the complex values themselves before the next squaring.

The inverse construction uses only products whose targets $P_i$ are
in a prescribed ball. When a lift over $B(P_k,R)$ meets $c$ at depth
$i<k$, we have $|P_i-P_k|<R$. The induction proceeds at radius $R/2$
about $P_i$, so all the disks of radius twice the current radius
stay in the original doubled disk. [Recenter the first lift](MandelbrotArea/SurgeryLocalProductRecenter.lean)
halfway to the meeting, then [compare the two lifts](MandelbrotArea/SurgeryLocalProductMidpoint.lean)
to obtain $|P_{k-i-1}|^2|D_i|\le10000R$. This gives the
[local inverse test](MandelbrotArea/SurgeryLocalProductFamily.lean).
The same localization applies to both parts of the split derivative
estimate above. [`LocalProduct.station`](MandelbrotArea/SurgeryLocalProductFlow.lean)
uses `Gap.Local.transport` to check the derivative floor only where
the current value is controlled, so the test radius can be fixed after
the floor constant. This avoids any shrinking factor depending on the
orbit length.

## Shortening past every local derivative record

[`ResidualProduct.obstruction`](MandelbrotArea/SurgeryResidualProductGain.lean)
improves the preceding simultaneous witness. For any prescribed
$A\ge\texttt{Span.scaleCost}$ and $H\ge2$ the constant $C$ can be
chosen so that
$$
 2i+j<n,\qquad i+j+m<n\quad\text{for every }m\le n
 \text{ with } |D_m|\le H |D_k|\ (0\le k\le m).
$$
The same witness works for every such $m$. In fact,
[`Short.after`](MandelbrotArea/SurgeryResidualProductShort.lean)
only requires the comparison at $k$ with $|P_k-P_m|\le C\rho_n|D_m|$.

To see why, take a marked root $x$ from a close pair supplied by the
gain, and $d=|x-c|$, comparable to $\rho_n$. Take a prefix of length
$m$ satisfying the local comparison. The first-root estimate for
$|P_j|^2$ gives the product floor for that prefix. The stationary
injectivity estimate above then gives disks of radius proportional to
$d$ for $f_c^m$ at every point reachable along the original corridor.
[Comparing derivatives both ways](MandelbrotArea/SurgeryResidualProductChain.lean)
and using the quarter theorem on these disks shows that the image
[has a corridor](MandelbrotArea/SurgeryResidualProductBridge.lean)
at scale $d|D_m|$, clear of roots of depth less than $n-m$.
The derivative of $f_c^{n-m}$ at the new base $P_m$ has modulus
$|D_n|/|D_m|$. Thus the product of the two scales is again
$d|D_n|$. If the product test held just through the shorter length
$n-m$, [injectivity at the marked root](MandelbrotArea/SurgeryResidualProductPrefix.lean)
would follow by composition, contradicting the pair.

Take the last prefix with the tested property and a violating pair
$p+j<n-m$ at this prefix. A [descent](MandelbrotArea/SurgeryResidualProductDescent.lean)
from $p$ to an earlier local record $i\le p$ preserves the product
inequality and changes the target by at most a fixed multiple of
$d|D_p|$. The small product implies $|D_p|\le|D_n|$. Since $i\le m$,
the [shortened pair](MandelbrotArea/SurgeryResidualProductDrop.lean)
satisfies $2i+j<n$. Neither a split with protection against all earlier
roots nor a count hypothesis is needed.

## A visit before the shortened obstruction

Write $E_m=|D_{m+1}|$. Under the same assumptions of failure of
coverage, a fixed positive gain and bounded $E_n$, fix any
$A>0$, $\varepsilon>0$ and positive integer $q$. At every sufficiently
late such $n$, [`ResidualProduct.timing`](MandelbrotArea/SurgeryResidualProductTiming.lean)
gives $i,j,k$ with the time bounds above, including $2i+j<n$, and
$$
 q(k+1)<i+1,\qquad |P_k|<32|P_n|,\qquad
 |P_i-P_n|<\varepsilon |P_n|,\qquad
 A E_i<E_n,\qquad A |P_j|^2 E_i<\rho_n E_n.
$$
Indeed [`Gap.PhaseTube.quiet`](MandelbrotArea/RimReturnGapTubeQuiet.lean)
forces $\rho_n/|P_n|^2$ to be arbitrarily small at such late gains.
The pinning estimate therefore gives any prescribed relative precision.
Apply [`LocalCubic.fraction`](MandelbrotArea/LocalCubicReturn.lean)
to the return at $i$, whose derivative can be made arbitrarily small
by increasing the initial product coefficient. The gain hypotheses
and the possibility of all these earlier visits remain open for the
full infinitely renormalizable case.

## Short targets or an interval of failed tests

[`ProductPath.obstruction`](MandelbrotArea/SurgeryProductPathGains.lean)
allows an arbitrary fixed number of blocks. Fix $H\ge2$, $A\ge
H\,\texttt{Span.scaleCost}$, a gain threshold and an integer $q$.
It gives one uniform $C$ such that, at all sufficiently late gains
above the threshold with bounded $E_n$ under failure of coverage, the
following holds. Take any low record $m\le n$ of constant $H$,
including $m=0$, and positive integers $N,L$ with
$N(n-m)\le q L$. Define failure at $b$ with cutoff $s$ by requiring
some $i+j<s$, $2i+j<b$, with
$$
  A |P_j|^2|D_i|<\rho_n |D_b|,
  \qquad |P_i-P_b|\le C\rho_n |D_b|.
$$
The pair can also be required to satisfy $i+j+h<b$ at every low
record $h\le b$. Either there is failure at $n$ with cutoff $L$,
or there is an $a\ge m$, $a+L<n$, such that every integer
$b\in[a+L/N,a+L]$ has failure with cutoff $b-a$. In particular
the right side always uses the **final** scale $\rho_n$, even at
the intermediate values of $b$.

[`ProductPath.advance`](MandelbrotArea/SurgeryProductPathAdvance.lean)
carries the corridor along a tested block with a quantitative mesh size.
[Iterate this](MandelbrotArea/SurgeryProductPathReach.lean) any fixed
number of times. If a target cannot be reached in one more block,
use the [last reachable prefix](MandelbrotArea/SurgeryProductPathFailure.lean)
to bound the length of the necessary obstruction. If both alternatives
above failed, [each step](MandelbrotArea/SurgeryProductPathPlateau.lean)
could advance at least $L/N$ until the final gap was at most $L$.
The same proof works starting at any local record in the sense of
`ResidualProduct.NearRecord`.

## Both indices together fit in half the orbit

[`HalfProduct.obstruction`](MandelbrotArea/SurgeryHalfProductGain.lean)
improves $2i+j<n$ to
$$2(i+j)+1<n.$$
The small product, complex proximity and comparisons against all the
records stay in force. [`HalfProduct.coverage`](MandelbrotArea/SurgeryHalfProductGain.lean)
is the resulting sufficient test.

Take the last length $m$ at which uniform injection along the
corridor has been proved by either of the two constructions below.
The constants in these constructions are chosen before applying the
test for the remaining length. As above this gives a pair $i+j+m<n$
with $i$ a local record, $P_i$ close to $P_n$, and small product
$|P_j|^2|D_i|$. We can afford an arbitrary fixed factor in both
comparisons.

* Local records yield the first construction. In particular $i\le m$.
  Also choose the minimum of $|P_k|$ over $k\le j$ and apply
  `Span.free_slope` there. The descent then gives a
  [local record $h\le j$](MandelbrotArea/SurgeryHalfProductMinimum.lean)
  with both $|P_h|$ and $d|D_h|$ at most a constant times $|P_j|$.
* One further squaring after this record preserves injection on
  smaller disks, by the quarter theorem and omission of zero.
  It puts the images [in a disk about $c$](MandelbrotArea/SurgeryHalfProductReturn.lean)
  of radius a fixed multiple of $|P_j|^2$. If the local inverse test
  for $f_c^i$ holds at a sufficiently large fixed multiple of
  $|P_j|^2 |D_i|$ around $P_i$, this gives
  [injection for length $i+h+1$](MandelbrotArea/SurgeryHalfProductWindow.lean).
  Hence $m\ge i+h+1$, and $i,h$ satisfy the new bound.

If this last inverse test fails it gives indices $x,y$ with
$x+y<i$, $P_x$ close to $P_i$ at that product scale, and
$|P_y|^2|D_x|$ at most a fixed multiple of the product. Since
$i\le m$, the [replacement pair](MandelbrotArea/SurgeryHalfProductTighten.lean)
satisfies the required bound as well.

## A protected prefix for a product chosen by minimization

Fix the gain threshold and coefficient $A\ge\texttt{Span.scaleCost}$.
[`OptimalProduct.obstruction`](MandelbrotArea/SurgeryOptimalProductObstruction.lean)
retains $2(i+j)+1<n$ and all the earlier bounds, with the following
extra conclusion. Let $C$ be the resulting proximity constant.
The selected pair minimizes
$$ |P_x-P_n|+C A\,|P_y|^2 |D_x| $$
over $x+y\le i+j$. In particular, $|P_j|\le |P_k|$ for $k\le j$.
To obtain the minimizer, use twice the product coefficient in
the preceding argument, then minimize with twice its proximity
constant.

Set $U=|P_j|^2|D_i|$. For all $x+y<i$ with $|P_x-P_i|\le U/2$,
minimality gives $U/2\le |P_y|^2|D_x|$. Hence
[`Best.disk`](MandelbrotArea/SurgeryOptimalProductInverse.lean)
gives an inverse of $f_c^i$ through $c$ on the disk of radius
$U/40000$ around $P_i$. In particular $|P_j|^2\le160000|z-c|$ for
every precritical point $z$ of depth strictly below $i$.
When $i\le j$ and $E_i\le1$, [`Best.inclusive`](MandelbrotArea/SurgeryOptimalProductSafe.lean)
adds roots of depth $i$.

For any integer $q\ge1$ and $T\ge1$, [`OptimalProduct.alternative`](MandelbrotArea/SurgeryOptimalProductAlternative.lean)
therefore gives a pair satisfying the half-length, proximity and
product bounds for which either

* $q(j+1)\le n+1$, or
* $i<j$ and $T|P_j|<|P_k|$ for **all** $k\le i$,
  with $|P_j|^2\le 160000\rho_i$.

Indeed if $k\le\min(i,j)$ has $|P_k|\le T|P_j|$, the prefix
clearance gives shielding at $k$. The fixed gain at $n$ and
[`Gap.Subperiod.short`](MandelbrotArea/RimReturnGapSubperiodShort.lean)
then allow replacing $j$ by a second index in the prescribed first
fraction at bounded cost. The remaining alternative concerns a much
smaller critical value arriving strictly after the weak return.

## An expanding return followed by a second weak visit

[`ProductCopy.alternative`](MandelbrotArea/SurgeryProductCopyAlternative.lean)
strengthens the preceding alternative. Fix $B\ge1$ in advance,
independently of the upper bound on $E_n$. In the case where
$q(j+1)>n+1$, we can take $i<j$ with $T|P_j|<|P_k|$ for all $k\le i$,
$E_j>B$ and $f_c^i$ injective on $B(c,128B|P_j|^2)$.
For $a=i+j+1$ the two weak visits satisfy
$$ A |P_a-P_i|<\rho_n |D_n|,\qquad A|D_a|<|D_n|. $$
Their complex displacement and derivative satisfy
$$ B |P_a-P_i-D_iP_j^2|\le |P_j|^2|D_i|,\qquad
   B |D_a-D_i D_{j+1}|\le |D_iD_{j+1}|. $$

The proof starts with a minimizing pair $(i,j_0)$ for a larger
coefficient. [`ProductCopy.scan`](MandelbrotArea/SurgeryProductCopyScan.lean)
repeatedly halves $j_0+1$ at bounded cost in critical value until
the new index $j$ is early or $E_j>B$. If the prefix through $i$
comes comparably close to zero, the preceding shielding argument
already gives an early index. Otherwise the prefix stays far away
and minimization controls its derivatives near $P_i$. This gives
the enlarged injectivity disk via [`ProductCopy.window`](MandelbrotArea/SurgeryProductCopyWindow.lean).
Koebe estimates along $c$ to $P_{j+1}$ then give the two complex
bounds. For the small final slope, [`ProductCopy.rate`](MandelbrotArea/SurgeryProductCopyReplica.lean)
uses $|P_j|\le F|P_{j_0}|$ and minimality of $|P_{j_0}|$ to get
$\rho_n E_j\le256 F|P_j|^2$ via the free disk estimate.

This still requires a fixed gain at the late bounded-derivative time.
Neither the early second index nor the later expanding return
has yet been ruled out in general.

## Isolation and expansion up to nearly twice the second time

[`ProductLeap.alternative`](MandelbrotArea/SurgeryProductLeapAlternative.lean)
retains the preceding conclusions and adds the following data
in the later case. Fix $B\ge32$. Write $r=j+1$ and $N=n+1$.

* $|P_j|$ is minimal through $j$. If $k+1\le r-N/(2q)$ then
  $B|P_j|<|P_k|$.
* Every $k\le n$ with $k+1\le2r-N/q$ and $|P_k|\le B|P_j|$
  satisfies $E_k>B$.
* There is an inverse of $f_c^j$ through $c$ over the disk about
  $P_j$ of radius $16B^2|P_j|$. For $d=4B|P_j|/|D_j|$,
  $f_c^j$ is injective on $B(c,Bd)$ and has a zero in $B(c,d/B)$.
  This isolates the zero against **all** other roots up to depth $j$.

The [selection](MandelbrotArea/SurgeryProductLeapScan.lean) applies
to every candidate second time at a sufficiently late gain.
First take the minimum through the candidate. An earlier comparable
value directly shortens the length. A comparable return with
bounded derivative up to almost twice the length can be halved.
Each step shortens the length by at least $N/(2q)$.
At the final minimum, increase both thresholds in advance.
Then the large derivatives of all earlier comparable values imply
the [inverse estimate](MandelbrotArea/SurgeryProductLeapInverse.lean)
by the product test near zero. Feed this into the expanding copy
lemma with a larger initial univalence disk.

Large dynamical separation at $j$ does not by itself imply a
parameter gain at $j$. The outstanding issue is to control the
composition after this expanding return or eliminate it from the
product test.

## Moving from a root-free disk with only the initial returns tested

[`ShortLift.control`](MandelbrotArea/SurgeryShortLiftControl.lean)
is a dynamical estimate valid at every nonattracting parameter.
Fix $q\in\mathbb N$ and $K\ge1$. There is $C\ge1$ such that for
$n\le qm$, $r,d>0$, $|x-z|\le Kd$, one has
$$ |f_c^n(x)|\le Cr,\qquad d|(f_c^n)'(x)|\le Cr $$
provided that

* $B(z,d)$ contains no root through depth $n$,
* $|f_c^n(z)|\le r$, and
* $|P_j|\ge Cr$ for $j<m$.

There is no condition on small critical returns at times $j\ge m$.

To prove it, lift a disk about $y=f_c^n(z)$ one step at a time
through the orbit of $z$. At an inverse of length $i$ and radius $R$
write $g$ for the univalent inverse in unit disk coordinates. If
$g(v)=c$, then $|P_i-y|=R|v|$, and for $|w|<1/8$
[`ShortLift.distance`](MandelbrotArea/SurgeryShortLiftDistance.lean)
gives
$$ (R-|P_i-y|)|D_i|\,|g(w)-c|\le4R^2. $$
If $|v|$ is very small this gives a [central encounter](MandelbrotArea/SurgeryShortLiftInterior.lean).
Otherwise a substantial loss $R-|P_i-y|$ allows
[skipping the rest of the block](MandelbrotArea/SurgeryShortLiftSkip.lean)
on a smaller disk, since $g(w)$ cannot equal any of the next $m$
critical values. A tiny loss is paid by shrinking to radius
$|P_i-y|$ and lifting one step. The [lower bound and growth](MandelbrotArea/SurgeryShortLiftGrowth.lean)
for $|D_i|$ at the relevant visits come from the local cubic
estimate and the earlier critical omissions. Within each block of
$m$ steps the derivatives grow at least geometrically. Hence
[all tiny losses together](MandelbrotArea/SurgeryShortLiftBlock.lean)
cost at most half the starting radius.

A full inverse allows direct Koebe estimates. In the central case,
$i\ge m$ and $|f_c^{n-i-1}(z)|^2\le4\varepsilon R/|D_i|$. Apply the
induction hypothesis with $q-1$ to this shortened orbit, then use
the [univalent suffix](MandelbrotArea/SurgeryShortLiftJoin.lean)
near $c$. The required small $\varepsilon$ depends only on $q,K$.

## A short second index or two nearby times

Fix a gain threshold, $A>0$ and an integer $q\ge1$.
[`ShortLift.alternative`](MandelbrotArea/SurgeryShortLiftGain.lean)
gives $C\ge1$ so that under failure of coverage at an exceptional
parameter, every sufficiently late gain above the threshold with
bounded $E_n$ has one of the two properties below. Call $i<n$
near if $|P_i-P_n|\le C\rho_n|D_n|$.

* There is a near $i$ and a $j$ with $q(j+1)\le n$ and
  $A|P_j|^2 |D_i|<\rho_n|D_n|$.
* There are near $i<j$ with $q(j-i)\le n$ and $|D_j|<2|D_i|$.

The first alternative places no bound on $i+j$. The second involves
the same small target disk, at the scale of the nearest root.
For the proof, reuse the inverse argument with an arbitrary target,
requiring the growth condition only at the near visits. In the
central case, use `ShortLift.control` at the preceding near-zero
point. This gives [derivative transfer](MandelbrotArea/SurgeryShortLiftRate.lean)
and [injection](MandelbrotArea/SurgeryShortLiftStation.lean)
along the actual contact corridor. The [coverage criterion](MandelbrotArea/SurgeryShortLiftGain.lean)
still requires infinitely many suitable gains and control of these
two alternatives.

## An inverse derivative sum and an almost identity return

There is a separate result with no growth assumption. Fix $A,\delta>0$
and a positive integer $q$. Under failure of coverage at an exceptional
parameter, [`MassLift.necessary`](MandelbrotArea/SurgeryMassLiftGain.lean)
gives $C\ge1$ such that every sufficiently late gain at least $\delta$
with bounded $E_n$ satisfies
$$ A\min_{q(j+1)\le n}|P_j|^2
  < \rho_n |D_n| \sum_{\substack{i<n\\|P_i-P_n|\le C\rho_n|D_n|}} |D_i|^{-1}. $$
The minimum can be taken over the specified **initial** fraction
even if the smallest value through $n$ occurs much later.

The proof uses the same lifting algorithm. In a block with starting
radius $R$, a tiny loss at depth $i$ is at most $A' R/|D_i|$, where
$A'$ is a fixed multiple of the target radius divided by the minimum
on the left. [Summing over the visits](MandelbrotArea/SurgeryMassLiftBlock.lean)
replaces the geometric estimate. This gives the
[coverage test](MandelbrotArea/SurgeryMassLiftGain.lean).

[`ProductFlat.alternative`](MandelbrotArea/SurgeryProductFlatReturn.lean)
retains the two alternatives above and strengthens the second:
for any fixed $B\ge1$, the pair can satisfy
$$ B |(f_c^{j-i})'(P_i)-1| < 1. $$
Indeed the absence of such a pair allows
[packing the complex derivatives](MandelbrotArea/SurgeryProductFlatMass.lean)
within each factor of 16 in size. Geometric summation would then
bound the entire sum by a fixed multiple of its largest term.

[`ProductFlat.scaled`](MandelbrotArea/SurgeryProductFlatScaled.lean)
converts this into a single $0<k\le n/q$ such that whenever
$16 B C\rho_n |D_n|\le r$ and
$|P_i-P_n|\ge16384 B r$ through $q(i+1)\le n$, one has
$$ 2B |f_c^k(w)-w|\le r,\qquad B |(f_c^k)'(w)-1|\le1 $$
on the closed disk of radius $r$ about $P_n$. There may be no
admissible radius if an early value already approaches the target.
The previous short-product alternative also remains possible.

## Fixed disks and clearance through only an initial fraction

For every $B\ge1,\alpha>0$ and positive integer $q$,
[`WideFlat.weak`](MandelbrotArea/SurgeryWideFlatInitial.lean)
gives an $\eta>0$ valid for every infinitely renormalizable $c$.
If
$$ E_n\le\eta,\qquad |P_n|^2\le B\rho_{\lfloor n/q\rfloor}, $$
some $i$ satisfies $q(i+1)\le n$ and $|P_i-P_n|<\alpha|P_n|$.
The distance treats the two sides of zero separately.
[`WideFlat.initial`](MandelbrotArea/SurgeryWideFlatInitial.lean)
gives the same conclusion under the same clearance hypothesis
at every sufficiently late positive gain bounded away from zero,
if $E_n$ stays bounded and coverage fails.

Here is the proof.

* [`WideFlat.packed`](MandelbrotArea/SurgeryWideFlatPacked.lean)
  packs maps on a disk of fixed radius. Suppose $P_i$ stays outside
  $B(y,R)$ for $i+1<m$. Group visits to $B(y,R/10^9)$ in a block
  of length $m$ by factors of 16 in derivative. Each iterate from
  the first visit to another visit in that group is univalent on
  a [uniform disk](MandelbrotArea/SurgeryWideFlatWindow.lean)
  around the first visit. A [finite sampling argument](MandelbrotArea/RimReturnGapSweepCompact.lean)
  gives a bound on group size depending only on $\epsilon>0$,
  unless some $0<k<m$ satisfies
  $$ |f_c^k(w)-w|\le\epsilon R\qquad (|w-y|\le R/10^8). $$
  The radius is independent of $\epsilon$.
  [Summation over blocks](MandelbrotArea/SurgeryWideFlatBlocks.lean)
  and the [visit count](MandelbrotArea/LocalCubicTargetCounts.lean)
  imply this near identity at an omitted target during a sufficiently
  weak visit. [`WideFlat.gain_return`](MandelbrotArea/SurgeryWideFlatReturn.lean)
  also applies the conclusion to late gains using the earlier weak
  visit from `ResidualProduct.timing`.

* [`WideFlat.root_free`](MandelbrotArea/SurgeryWideFlatOmitted.lean)
  extends the [disk exclusion](MandelbrotArea/RimReturnGapSweepDisk.lean)
  to every scale $r^2\le B\rho_k$. At distance $r^2$ from $c$,
  the iterate $f_c^k$ cannot be arbitrarily close to the identity
  on a disk of fixed relative size. To prove this one needs injectivity
  at $c$ only through the **last** time $j\le k$ with
  $|P_j-c|\le 2r^2$. For $j>0$, the [injectivity argument](MandelbrotArea/SurgeryWideFlatFloor.lean)
  uses $|P_{j-1}|^2\le2r^2$ and the given root clearance.
  Later images cannot obstruct the [inverse continuations](MandelbrotArea/SurgeryWideFlatTrim.lean)
  used to [propagate on circles](MandelbrotArea/SurgeryWideFlatExclude.lean)
  of radius at most $r^2$. The [finite bound on distinct return labels](MandelbrotArea/RimReturnGapExtendFinite.lean)
  then rules out the disk.

* Take $y=P_n$, $R=\min(\alpha,1)|P_n|$ and $m=\lfloor n/q\rfloor+1$.
  [Squaring](MandelbrotArea/SurgeryWideFlatSquare.lean) transfers the
  near identity from $y$ to $P_{n+1}$ at distance $|P_n|^2$ from $c$.
  The assumed clearance through $m-1$ excludes it.

A different application uses the [weighted derivative sum](MandelbrotArea/SurgeryWideFlatMass.lean).
[`WideFlat.scaled`](MandelbrotArea/SurgeryWideFlatScaled.lean)
gives the short product as before, or a near identity for every
$R\ge 10^9 C\rho_n|D_n|$ with no earlier value satisfying
$q(i+1)\le n$ and $|P_i-P_n|<R$. The disk radius is $R/10^8$ and
the displacement bound is $\epsilon R$ for any prescribed $\epsilon>0$.
The constant $C$ may depend on $\epsilon$. Different $R$ may use
different return times $k$.

If the early clearance fails, there is a root much closer than the
scale $|P_n|^2$ already in the initial block. The argument leaves this
possibility open, as well as the early visits themselves.

## An inverse matched to a weak visit under initial clearance

Let $m\le n$ and $r=|P_n|$. Suppose only $r^2\le B\rho_m$ for
$B\ge1$. For every $\varepsilon>0$, [`EarlySplit.matched`](MandelbrotArea/SurgeryEarlySplitMatched.lean)
gives $T\ge1,\eta,\theta>0$ depending only on $B,\varepsilon$.
For an infinitely renormalizable parameter satisfying
$$
    (n+1)^3E_n\le\theta(m+1)^3
$$
there is a split $n+1=(j+1)+(i+1)$ with $j<m$ and
$$
 \theta(j+1)^3<(n+1)^3E_n,\qquad \eta\le E_j\le\varepsilon,
 \qquad \eta E_i\le E_n,\quad \eta E_n\le E_i,
 \qquad r/(16B\,\mathrm{scaleCost})\le |P_i|\le Tr .
$$
There is an inverse of $f^j$ over $B(P_n,R)$,
$\eta r\le R\le\varepsilon r$, carrying $P_n$ to $P_{i+1}$
and $P_j$ to $c$, with $|P_j-P_n|\le (1-\eta)R$.

The [circle gap](MandelbrotArea/SurgeryEarlySplitGap.lean)
only needs the central univalence up to the last early visit
within $3r$ of zero, followed by one step. The
[cubic inverse bound](MandelbrotArea/RimReturnGapPowerFlatEarly.lean)
then gives an [actual hit](MandelbrotArea/SurgeryEarlySplitHit.lean).
The [derivative comparison](MandelbrotArea/SurgeryEarlySplitReturn.lean)
uses the resulting inverse at both marks.
For the lower bound on $|P_i|$, apply
[`LocalCubic.early`](MandelbrotArea/LocalCubicReturn.lean)
to $i$ since $E_i$ is small, [decreasing the threshold](MandelbrotArea/SurgeryEarlySplitWeak.lean)
only after fixing the radius and the margin. Clearance through $m$
controls this earlier value. The
[crossing estimate](MandelbrotArea/SurgeryEarlySplitCap.lean)
now gives the desired small upper bound on $E_j$.

[`EarlySplit.pair`](MandelbrotArea/SurgeryEarlySplitPair.lean)
applies this to a weak visit $i$ supplied by `ResidualProduct.timing`.
At a sufficiently late positive gain bounded away from zero,
assuming bounded $E_n$, failed coverage and the same clearance
through $m$ with $n+1\le q(m+1)$ for fixed $q$, one gets $2i<n$
and a split of $i+1$ with $j<m$. Both $P_i,P_j$ are within
$\varepsilon r$ of $P_n$. We have $E_i\le\varepsilon E_n$
and $\eta\le E_j\le\varepsilon/4$. The inverse is centered at
$P_i$ with $P_n$ in the inner sixteenth of its target disk.
The point above $P_n$ need not be $P_{n-j}$.

There is also a separate parameter argument.
[`EarlySplit.complementary_gain`](MandelbrotArea/SurgeryEarlySplitGain.lean)
compares a moving root of depth less than $j$ with the branch
through $P_{n-j}$ at a center realizing the gain.
If the earlier root has distance at most $B'\rho_j$ from $c$,
its distance is at most $C'|P_{n-j-1}|^2$, with $C'$ depending
only on $B'$ and the gain threshold.
As a result [`EarlySplit.tail`](MandelbrotArea/SurgeryEarlySplitTail.lean)
bounds $r/|P_{n-j-1}|$ whenever $j\le m$, $j<n$ and $|P_h|\le Ar$
for some $h<j$. In the situation of `pair` with
$\varepsilon\le1/4096$, [`EarlySplit.far`](MandelbrotArea/SurgeryEarlySplitFar.lean)
gives $r\le C|P_{n-\ell-1}|$ for **all** $j\le\ell\le m$,
$\ell<n$. Here $C$ depends only on $B$ and the gain threshold.

## Coverage from an initial fraction of the critical values

Fix $A,\delta>0$, $B\ge1$ and any positive integer $q$.
[`InitialTube.coverage`](MandelbrotArea/SurgeryInitialTubeGain.lean)
proves `Ample c` at every $c\in E$ with arbitrarily late times $n$
satisfying
$$
 E_n\le A,\qquad g_n\ge\delta,\qquad
 |P_n|\le B|P_j|\quad\text{for all }q(j+1)\le n.
$$
Here $g_n$ is the gain in the nearest **parameter** center distance.
There is no clearance hypothesis on dynamical roots.
Equivalently, if coverage fails and the first two bounds hold, then
[`InitialTube.early`](MandelbrotArea/SurgeryInitialTubeGain.lean)
gives $q(j+1)\le n$ with $B|P_j|<|P_n|$ at every sufficiently late $n$.
This allows arbitrarily large fixed $q$ and $B$ simultaneously.
In particular the initial clearance in `EarlySplit.pair` would itself
suffice for coverage along infinitely many such gains.

Here is how the early test controls the entire marked path. Set
$m=\lfloor n/q\rfloor$ and $r=|P_n|$, so $n\le 2qm$ once $n\ge q$.
Let $d$ be comparable to $\rho_n$, with constants fixed in advance.
Take a path in $B(c,Td)$ at distance at least $\eta d$ from every
root of depth strictly less than $n$. The following bounds are
uniform in $n$ and $d$.

* For every $i<n$ with $|P_i|\le10^{60}r$,
  [`InitialTube.relative`](MandelbrotArea/SurgeryInitialTubeRelative.lean)
  gives $|P_i|\le L|f^i(z)|$ on a thickening of this path.
  Indeed if $C|f^i(z)|\le |P_j|$ for all $j<m$, apply
  [`ShortLift.control`](MandelbrotArea/SurgeryShortLiftControl.lean)
  to $z$ and $c$ with horizon $i\le2qm$.
  Otherwise $r\le B|P_j|<BC|f^i(z)|$ for some $j<m$.
  [Harnack propagation](MandelbrotArea/SurgeryInitialTubeLog.lean)
  applied to $\log(2L^2|f^i|^2/|P_i|^2)$ bounds
  $d|(f^i)'/f^i|$ along the path.

* At all other $i<n$ reuse the [ordering theorem](MandelbrotArea/RimReturnGapTubeOrder.lean).
  Either an omitted precritical value of size comparable to $|P_i|$
  gives the bound, or the [suffix estimate](MandelbrotArea/RimReturnGapRingPassage.lean)
  gives $2|D_i|\le10^{60}|D_n|$.
  Then $d|D_i|^2$ is bounded since $E_n\le A$ and $d\le C'r^2$
  by `Span.first_root`. The
  [logarithmic estimate](MandelbrotArea/RimReturnGapTubeRatio.lean)
  gives the required bound. [`InitialTube.derivative`](MandelbrotArea/SurgeryInitialTubeSpeed.lean)
  combines the cases.

* Thus $f^n$ is [injective](MandelbrotArea/SurgeryInitialTubeInject.lean)
  on a disk of radius proportional to $d$ at the endpoint.
  At a marked root supplied by
  [`forced_marked`](MandelbrotArea/RescaleAligned.lean),
  the [contact path](MandelbrotArea/RescaleContactPath.lean)
  gives precisely this [isolation](MandelbrotArea/SurgeryInitialTubeIsolate.lean).
  The forced second root contradicts it.

It remains possible that gains bounded away from zero with bounded
$E_n$ eventually disappear, or that every such gain follows much
deeper critical returns arbitrarily early.

## The last interval at a very large logarithmic derivative

[`PeakTube.forced_large`](MandelbrotArea/SurgeryPeakTubeDrop.lean)
proves a different obstruction. Fix $A\ge4096$ and an integer $q$.
At any sufficiently late fixed gain with bounded $E_n$, assuming
$c\in E$ and failure of coverage, one obtains
[`PeakTube.Drop`](MandelbrotArea/SurgeryPeakTubeData.lean) with
$$
 n+1=(j+1)+(k+1),\qquad 0<k\le\ell,\qquad q(\ell+1)\le j,
 \qquad A|P_\ell|<|P_j|,\qquad A|P_j|<|P_n| .
$$
The derivative satisfies $E_j>A$ and $|D_j|^2\rho_n>A$.
All $P_i$ with $i<k$ or $j<i<n$ have modulus greater than $A|P_j|$.
Write $r=|P_j|$ and $x=P_{j+1}$, so $|x-c|=r^2$. Then
$$
  A\max(r,|P_n|)\, |(f^k)'(x)|<1,\qquad f^k(x)=P_n .
$$
There are no roots of earlier depth in the closed disk of radius $Ar^2$
around $c$, and a root $y$ of $f^k$ with $A^2|y-c|<r^2$.
The map $f^k$ is injective on $B(c,A|y-c|)$.
For **every** $R\ge r/A$ some $m<k$ has a
[contact](MandelbrotArea/SurgeryPeakTubeHit.lean)
over $B(P_n,R)$ with the actual orbit.

The [rescaling](MandelbrotArea/SurgeryPeakTubeCenter.lean) of a pair of
very close roots retains an arbitrarily large **physical** logarithmic
derivative in units of the path width $d$.
The index $j$ is the peak for the
[two ordered gaps](MandelbrotArea/SurgeryPeakTubeTwo.lean).
[`PeakTube.stop`](MandelbrotArea/SurgeryPeakTubeStop.lean)
keeps the parameter transport and the path for this same root.
By the [logarithmic estimate](MandelbrotArea/SurgeryPeakTubeLarge.lean)
this forces $d|D_j|^2$ to be arbitrarily large. The
[chain rule](MandelbrotArea/SurgeryPeakTubeLoss.lean)
then gives both small derivative products above.

The [terminal branch](MandelbrotArea/RescaleEndpoint.lean) is univalent
in a disk many times larger than $s=|y-c|$, with $32s|D_k|^2>1$.
The small derivative products
[exclude univalence](MandelbrotArea/SurgeryPeakTubeBlocked.lean)
through a large multiple of $s+r^2$ around $x$.
Consequently $s/r^2$ can be taken as small as needed.
[Earlier root exclusion](MandelbrotArea/SurgeryPeakTubeClear.lean)
at scale $r^2$ follows by transporting the exclusion at scale $s$.
Finally [`PeakTube.before`](MandelbrotArea/SurgeryPeakTubeBefore.lean)
uses `ShortLift.control` in the disk around the selected root,
forcing an arbitrarily early critical value with modulus at most
a fixed multiple of $\sqrt{s}$. This gives $\ell$.

## Coverage at any sequence of fixed gains with bounded derivative

[`LastDisk.coverage`](MandelbrotArea/SurgeryLastDiskCoverage.lean)
proves the following implication for **every** $c\in E$.
If $A,\delta>0$ and there are arbitrarily large $n$ with
$$
  E_n\le A,\qquad g_n\ge\delta,
$$
then `Ample c`. This uses no assumption about the earlier critical
values, the precritical root distances, local records or the number
of centers. Equivalently [`LastDisk.quiet`](MandelbrotArea/SurgeryLastDiskCoverage.lean)
gives $g_n\to0$ on the bounded derivative subsequences if coverage
fails. [`LastDisk.divergence`](MandelbrotArea/SurgeryLastDiskCoverage.lean)
gives $E_n\to\infty$ along every fixed positive gain subsequence
in that case.

### A uniform last-iterate estimate

[`LastDisk.bound`](MandelbrotArea/SurgeryLastDiskExclude.lean)
is the new dynamical input. Write $W=10^6\,\mathrm{scaleCost}$.
There is an absolute $C\ge4096$ such that for every $c$ without an
attracting cycle, $r>0$, and $n\ge0$, the hypotheses

* the closed disk $\overline B(c,Wr^2)$ contains no roots of any
  depth strictly less than $n$,
* there is a root of $f^n$ within $r^2$ of $c$, and
* $32r^2|D_n|^2>1$

imply
$$
  C\max(r,|f^n(x)|)\, |(f^n)'(x)|\ge1
  \qquad (|x-c|\le r^2).
$$
No uniqueness of the root is required.

To prove this, consider a [failure](MandelbrotArea/SurgeryLastDiskData.lean)
with the same $C$ to be chosen below. We first show there is a
uniform $\eta>0$, **independent of $C$**, such that two distinct
roots of $f^n$ within distance $\eta r^2$, with the first in
$\overline B(c,32r^2)$, give a failure at a strictly smaller depth.

1. On $\overline B(c,300r^2)$ every earlier iterate has modulus at
   least $2r$. Indeed the first-root bound at $c$ gives $|P_i|\ge64r$
   for $i<n$, and the [orbit estimate](MandelbrotArea/RescaleOrbitFree.lean)
   transfers this. The [logarithmic estimate](MandelbrotArea/SurgeryLastDiskLarge.lean)
   then shows that a sufficiently large
   $r^2|(f^j)'(w)/f^j(w)|$ at $|w-c|\le33r^2$, $j<n$,
   forces $r^2|(f^j)'(x)|^2>1$.

2. Take an [actual terminal root](MandelbrotArea/SurgeryPeakTubeCenter.lean)
   $w$ near the pair and an index $j$ attaining the maximum logarithmic
   derivative there. With $\eta$ small enough this meets the preceding
   threshold, in a window wide enough for the remaining estimates.
   Set $k=n-j-1$, $x'=f^{j+1}(x)$ and $r'=|f^j(x)|$. Then
   $|x'-c|=(r')^2$. Since $|(f^{j+1})'(x)|=2r'|(f^j)'(x)|$,
   $r'\ge 2r$ and $r|(f^j)'(x)|>1$, the [chain rule](MandelbrotArea/SurgeryLastDiskChain.lean)
   gives both $Cr'|(f^k)'(x')|<1$ and
   $C|f^k(x')|\,|(f^k)'(x')|<1$.

3. The window gives no earlier roots in a disk about $c$ at scale
   $|f^j(w)|^2$. [`LastDisk.next_clear`](MandelbrotArea/SurgeryLastDiskTransfer.lean)
   transfers this to $W(r')^2$. It uses `carry_orbit` with **constant**
   polynomial parameter and variable initial point from $x$ to $w$.
   For a preimage $u$ of zero at depth $i<k$, the quotient
   $(f^j(z))^2/(u-c)$ omits $0$ and $1$ on the original disk.

4. The [last branch](MandelbrotArea/SurgeryLastDiskTail.lean)
   supplies $y'=f^{j+1}(w)$ with $f^k(y')=0$. Put
   $s=|y'-c|$. One has $32s|D_k|^2>1$ and $f^k$ is injective on
   $B(c,2048s)$. [`LastDisk.inside`](MandelbrotArea/SurgeryLastDiskInside.lean)
   proves $s\le(r')^2$. Otherwise Koebe distortion gives
   $128s|(f^k)'(x')|^2>1$. The input product then forces
   $2(r')^2<s$, so the quarter theorem on $B(x',s/2)$ gives
   $s|(f^k)'(x')|/8\le |f^k(x')|$, contradicting the output product.
   This completes [the descent](MandelbrotArea/SurgeryLastDiskShorten.lean).

Fix this $\eta$ and take a failure of least depth. The roots in
$B(c,32r^2)$ are separated and their number is bounded solely in
terms of $\eta$. [`LastDisk.guarded`](MandelbrotArea/SurgeryLastDiskGuard.lean)
applies [`Landing.transfer`](MandelbrotArea/ChainDerivative.lean)
to obtain $|D_n|\le K |(f^n)'(x)|$, where $K$ depends only on
$\eta$. Taking $C=\max(4096,8K)$ gives a contradiction to the
lower bound at $c$.

### Application to parameter gains

Apply [`PeakTube.forced_large`](MandelbrotArea/SurgeryPeakTubeDrop.lean)
with $A\ge\max(W,C)$. The root and its disk of univalence imply
$32r^2|D_k|^2>1$ for $r=|P_j|$, by the
[no-attractor estimate](MandelbrotArea/RescaleGain.lean).
Thus [`LastDisk.impossible`](MandelbrotArea/SurgeryLastDiskObstruction.lean)
excludes the entire forced configuration at the point $P_{j+1}$.
This proves the stated coverage theorem.

The remaining case allows every gain bounded away from zero to
occur at a diverging derivative. It also allows cumulative progress
made entirely of gains tending to zero. The existence of the
required subsequence for every infinitely renormalizable parameter
has not been established.

## Derivative estimates in a disk free of earlier roots

[`RootFloor.bound`](MandelbrotArea/SurgeryRootFloorBound.lean)
gives an absolute $A\ge1$. With the same $W$ as in the last-iterate
estimate, take $c$ outside the attracting locus, $r>0$ and
$\overline B(c,Wr^2)$ free of roots of depths $i<n$. Then
$$
  \min_{0\le i\le n}|D_i| \le A |(f^n)'(x)|
  \qquad (|x-c|\le r^2).
$$
The hypothesis allows any number of roots of depth $n$.
The proof uses [a collision](MandelbrotArea/SurgeryRootFloorWindow.lean)
on any small disk centered in $\overline B(c,r^2)$ to produce a
[shorter comparison](MandelbrotArea/SurgeryRootFloorStep.lean).
The new point is $f^{j+1}(x)$, the new radius parameter is
$|f^j(x)|$ and the derivative at the shorter depth can only
decrease. If there is no such collision, [a chain of disks](MandelbrotArea/SurgeryRootFloorWalk.lean)
compares the derivatives at $c$ and $x$.

For an inverse branch over the radius-$R$ disk, suppose its image
contains $c$ and its central value is at distance at least $r^2$ from
$c$. [`RootFloor.cross`](MandelbrotArea/SurgeryRootFloorCross.lean)
then gives $r^2\min_{i\le n}|D_i| < 2AR$. It applies the derivative
estimate along [the initial segment](MandelbrotArea/SurgeryRootFloorTravel.lean)
of the inverse path up to its first exit. No univalence hypothesis
on the whole central disk is needed.

[`RootFloor.initial` and `RootFloor.close`](MandelbrotArea/SurgeryRootFloorRecord.lean)
apply the estimate at $x=P_{j+1}$ with $r=|P_j|$. If $N=j+1+k$
and `Low c B N` holds, then $E_j\le AB$ unless there is a root
of depth $i<k$ within $W|P_j|^2$ of $c$. Combined with
`LastDisk.divergence` this gives such a root at every sufficiently
late fixed gain before every such low time. Here $W$ is independent
of $B$ and the gain threshold.

## Returns at fixed gains outside a null set

[`GainLag.away_null`](MandelbrotArea/SurgeryGainLagReturn.lean)
proves
$$
 \left|\{c:\operatorname{InfiniteReturns}(c),\
   \exists\delta,\varepsilon>0,\quad
   g_n\ge\delta,\ |P_n(c)|\ge\varepsilon
   \text{ for infinitely many } n\}\right|=0 .
$$
This conclusion has no derivative assumption. Pointwise,
`GainLag.towards_zero` proves $P_n(c)\to0$ along every fixed gain
subsequence at every infinitely renormalizable $c$ satisfying
`ThickAt M c`. This thickness property holds almost everywhere on
$M$ by [`thick_ae`](MandelbrotArea/Density.lean).
At each fixed level of renormalization of period $q$,
[`GainLag.tagged`](MandelbrotArea/SurgeryGainLagReturn.lean)
gives $q\mid n+1$ at every sufficiently late fixed gain.

### Uniform variation in the parameter plane

Fix $\delta,\varepsilon>0$. For every sufficiently small $d>0$
and every $n\ge2$ such that $B(c,(1+\delta)d)$ has no centers of
periods through $n$, [`GainLag.variation`](MandelbrotArea/SurgeryGainLagVariation.lean)
proves
$$
 |P_j(x)-P_j(c)|<\varepsilon
 \qquad (1\le j\le n,\quad |x-c|\le d).
$$
The threshold on $d$ is uniform in $n$. The argument is as follows.

1. [`GainLag.room`](MandelbrotArea/SurgeryGainLagRoom.lean)
   bounds all the $P_j$ on a fixed slightly larger disk, even
   through $n+N$ for any prescribed finite $N$. The bound depends
   on $N$. At a thick point, [`GainLag.retain`](MandelbrotArea/SurgeryGainLagRetain.lean)
   improves the bound to $3$ on a smaller disk by Schwarz's lemma
   using nearby points of $M$. For this step the threshold on $d$
   may depend on $N$.
2. If the stated variation fails, [`image_or_small`](MandelbrotArea/SurgeryOmitted.lean)
   shows that the corresponding $P_j$ covers a disk of fixed
   positive radius around $P_j(c)$. The radius depends only on the
   initial bound through time $n$. Since each $P_j(c)$ is in the
   Julia set, [`uniform_targets`](MandelbrotArea/SurgeryNearEscape.lean)
   gives a target in this disk escaping past $3$ within $N$ steps
   uniformly for all sufficiently close parameters. We use this $N$
   in step 1 to obtain the contradiction.
3. At a fixed gain, $d$ can be the distance to the attaining center
   of period $n+1$. [`GainLag.shrink`](MandelbrotArea/SurgeryGainLagShrink.lean)
   makes $d$ arbitrarily small, and the critical value at time $n$
   at this center equals zero.

There is also an unconditional pointwise consequence for all
infinitely renormalizable $c$, including those without thickness.
[`GainLag.fall`](MandelbrotArea/SurgeryGainLagFall.lean)
shows that for every $\delta,\varepsilon,\tau>0$ there is a fixed
integer $N$ such that all sufficiently late gains with
$g_n\ge\delta$ and $|P_n(c)|\ge\varepsilon$ satisfy
$$
  \operatorname{proximity}(c,n+N)<\tau\operatorname{proximity}(c,n).
$$
Without thickness, [`GainLag.uniform`](MandelbrotArea/SurgeryGainLagUniform.lean)
gives the variation estimate on an interior disk through time $n-N$.
A hypothetical failure of the further drop supplies such an
interior disk at time $n$. An [annulus estimate](MandelbrotArea/SurgeryGainLagAnnulus.lean)
propagates its small variation to the attaining center, using a fixed
upper bound on a larger disk.

The remaining fixed gains outside a null set may occur with
$E_n\to\infty$ and $P_n(c)\to0$ simultaneously. Accumulated
progress consisting of gains tending to zero is also still possible.

## Derivative counts with a common target disk

Write $D_i=(f_c^i)'(c)$ and $E_i=|D_{i+1}|$. Suppose that
$d>0$ and
$$
 514d<|P_j|^2|D_i| \qquad (i+j<q).
$$
This is [`Cascade.Wide`](MandelbrotArea/SurgeryCascadeFamily.lean).
For each $T\ge1$, [`VariableDisk.count`](MandelbrotArea/SurgeryVariableDiskCount.lean)
provides a single constant $M(T)$ bounding
$$
 \#\{0\le i\le q: |P_i-c|\le Td,\quad A\le |D_i|\le 2A\}
$$
simultaneously for every $A>0$, $q$, $c$ and $d$ as above. This
statement applies to all complex parameters.

* At depth $i$ use the radius $d/(4|D_i|)$ around $c$ for univalence.
  For any $x$, there is [at most one](MandelbrotArea/SurgeryVariableDiskUnique.lean)
  $i<q$ with $|f_c^{q-i}(x)-c||D_i|\le d/128$. If two such indices
  existed, [`VariableDisk.escape`](MandelbrotArea/SurgeryVariableDiskEscape.lean)
  would contradict the hypothesis on the product of a radius squared
  and a derivative.
* In a connected pullback of a small disk about $x$, each
  obstruction to continuation of an inverse branch [gives such an index](MandelbrotArea/SurgeryVariableDiskObstacle.lean).
  This uses the [midpoint estimate](MandelbrotArea/SurgeryCascadeMiddle.lean)
  and [propagation across the pullback](MandelbrotArea/SurgeryVariableDiskTransfer.lean).
  Consequently there is at most one obstructing value.
* [`VariableDisk.no_disk`](MandelbrotArea/SurgeryVariableDiskExclude.lean)
  rules out an iterate uniformly close to the identity on a disk
  of radius $\gamma d$ anywhere within $Td$ of $c$, for fixed
  $\gamma>0$. Otherwise [`WideFlat.around`](MandelbrotArea/SurgeryWideFlatAround.lean)
  would propagate the small displacement to $c$ itself.
  Two iterates with derivatives in the same interval that agree to
  sufficient accuracy on the disk of radius $d/(4096 A)$ would
  [violate this exclusion](MandelbrotArea/SurgeryVariableDiskProfile.lean)
  for their difference in times. The count follows by [compactness](MandelbrotArea/RimReturnGapSweepCompact.lean).

When $c\notin\mathrm{attracting}$, the same univalence implies
$|D_i|>1/(128T)$ for every visit above, by the trapping disk
test. Summing the dyadic estimates gives
[`VariableDisk.mass`](MandelbrotArea/SurgeryVariableDiskMass.lean),
a bound on the total $\sum 1/|D_i|$ over all these visits.

### The remaining mass must be far from the previous minimum

Take $c\notin\mathrm{attracting}$, $A\ge1$, and suppose that
`Low c A (n+1)` holds and $1000|P_n|\le r\le|P_i|$ for all
$i<n$, with $r>0$. The [deep return estimate](MandelbrotArea/RescaleMotionFloor.lean)
gives $E_n>1/512$, hence every $|D_i|$ through $n+1$ is at
least $\mu=1/(512A)$. Taking $d=r^2\mu/1024$ above gives
[`VariableDisk.low_mass`](MandelbrotArea/SurgeryVariableDiskWindow.lean)
$$
 \sum_{i<n,\ |P_i|\le Tr}\frac1{E_i}\le C(T,A).
$$
The upper bound is independent of the length of the orbit.

If `Ample c` fails, fix $B,T>0$, $0<\alpha\le2$ and $0<\eta\le1$.
There exists $L\ge6000$ such that all sufficiently late times
with `Low c A (n+1)` and $L|P_n|\le\min_{i<n}|P_i|=r$
satisfy the following.

1. [`VariableDisk.far`](MandelbrotArea/SurgeryVariableDiskFar.lean)
   gives a logarithmic annulus $e^x|P_n|\le |P_i|<e^{x+1}|P_n|$
   with $x\ge0$ in which the earlier visits with $|P_i|>Tr$
   have $\sum 1/E_i>B e^{(2-\alpha)x}$.
2. [`VariableDisk.crowd`](MandelbrotArea/SurgeryVariableDiskCrowd.lean)
   gives $x,y\ge0$ such that the number of earlier visits in such
   an annulus with $|P_i|>Tr$ and $\mu e^y\le E_i<\mu e^{y+1}$
   exceeds $B e^{(2-\alpha)x+(1-\eta)y}$. The two selections may
   use different annuli.

The argument uses the [coverage criterion for a positive moment](MandelbrotArea/QuadTrackCoverage.lean),
removes the uniformly bounded contribution from $|P_i|\le Tr$,
and extracts one [radial interval](MandelbrotArea/SurgeryVariableDiskAnnulus.lean)
and one [derivative interval](MandelbrotArea/SurgeryVariableDiskBand.lean).
Ruling out the large counts at unbounded ratios $|P_i|/r$ remains
open. These implications also leave the case of no sufficiently
deep derivative records.

## Counting visits in time blocks and a subquadratic coverage test

[`VariableDisk.block`](MandelbrotArea/SurgeryVariableDiskBlock.lean)
is unconditional. Assume $r>0$ and $|P_i|\ge4r$ for every
$i+1<m$. Then in any interval of $m$ consecutive times there are
at most $N$ visits with
$$
 r\le|P_i|\le3r,\qquad D\le E_i\le16D .
$$
Here $N$ is absolute and the derivative scale $D>0$ is arbitrary.
For the set $I$ of such visits with $i<n$ and $m\le n$,
[`VariableDisk.blocks`](MandelbrotArea/SurgeryVariableDiskSpan.lean)
gives $m\,\#I\le C n$.

To prove this, consider the points $P_{i+1}$, lying between
$r^2$ and $9r^2$ from $c$. For any iterate of positive length
less than $m$, the only possible critical value within $16r^2$
of $c$ is $c$ itself. The
[extension argument](MandelbrotArea/SurgeryVariableDiskDelay.lean)
excludes near identity on a disk of fixed relative size about
each $P_{i+1}$. Starting at the first such point in a block,
all maps to the other points admit inverse branches over disks
of radius $r^2/2$ about their targets and their derivatives are
between $1/16$ and $16$. A compactness argument bounds their
number.

### When the counts suffice for an attracting component

Fix $A,B>0$, $K\ge1$, and $\xi,\omega\ge0$ with $\xi+\omega<2$.
Write $s_i=\log(|P_i|/|P_n|)$. Assume for all $i<n$ that
$$
 n\le B(i+1)e^{\xi s_i},\qquad 1/E_i\le A e^{\omega s_i}.
$$
These are [`Pace` and `Slope`](MandelbrotArea/SurgeryVariableDiskPace.lean).
There are constants $L\ge6000$ and $D>0$, depending only on the
displayed bounds and $K$, with the following property.
If $c\notin\mathrm{attracting}$, $n>0$, $E_n\le K$ and
$L|P_n|\le |P_i|$ for all $i<n$, then
[`VariableDisk.paced_period`](MandelbrotArea/SurgeryVariableDiskPacePeriod.lean)
produces a component $H$ of period $n+1$ with
$\operatorname{score}(c,H)\le D$.

* Apply the block count with $r=e^x|P_n|$ and $m$ the first
  $j+1$ with $|P_j|<4r$. The first hypothesis gives a bound
  of order $e^{\xi x}$ on the number of visits per derivative
  interval in $x\le s_i<x+1$. The second gives a bound of order
  $e^{(\xi+\omega)x}$ on the total inverse derivative mass there.
  Thus [`paced_reserve`](MandelbrotArea/SurgeryVariableDiskPaceMass.lean)
  bounds the moment with exponent $(2-\xi-\omega)/2$ and the
  [exact period theorem](MandelbrotArea/QuadTrackCoverage.lean)
  applies.
* For `Low c K (n+1)` one can take $\omega=0$, $A=512K$.
  In the absence of any derivative record condition,
  [`Pace.cubic`](MandelbrotArea/SurgeryVariableDiskPaceCubic.lean)
  uses the [local cubic bound](MandelbrotArea/LocalCubicReturn.lean)
  to take $\omega=3\xi$, $A=4096(Be^{4\xi})^3$.
* Consequently [`low_coverage` and `fast_coverage`](MandelbrotArea/SurgeryVariableDiskPaceCoverage.lean)
  prove coverage from arbitrarily deep repeated returns satisfying
  just the first hypothesis and either a low derivative record
  with $\xi<2$ or a bounded terminal derivative with $\xi<1/2$.
  The [single-factor versions](MandelbrotArea/SurgeryVariableDiskGate.lean)
  `low_gate` and `fast_gate` remove the depth assumption when
  $B$ is sufficiently small in terms of $K,\xi$.

There is a sharper location statement for failed coverage.
[`VariableDisk.descent`](MandelbrotArea/SurgeryVariableDiskDescent.lean)
works for any $B,T>0$, $0\le\xi<2$. At each sufficiently late,
sufficiently deep low derivative record there is an earlier strict
minimum $|P_i|$ with
$$
 B(i+1)e^{\xi s_i}<n,\qquad
 T\min_{\ell<n}|P_\ell|<|P_j|\quad (j<i).
$$
In particular the earlier minimum is a first entry into a disk
whose radius can be chosen arbitrarily large relative to the
previous minimum at time $n$. This does not prove the existence
of deep low records or control the derivative at this earlier
minimum.

## Inverse derivative mass on a shared univalent disk

Put $W_m=\sum_{k=0}^m1/|D_k|$, where $D_k=(f_c^k)'(c)$ and
$E_i=|D_{i+1}|$. Take $c$ outside the attracting set, $r>0$ and
$|P_n|\le r$. There is a largest $m\le n$ for which $f_c^m$
is injective on $B(c,256r^2)$. For every $I\subset\{0,\ldots,n-1\}$
with $|P_i|\le r$ on $I$,
[`MassClock.Initial.occupation`](MandelbrotArea/SurgeryMassClockOccupation.lean)
proves
$$
 W_m\sum_{i\in I}\frac1{E_i}\le 2W_n .
$$
No derivative bounds, recurrence assumptions or separation of the
terminal return are used. The
[collision lemma](MandelbrotArea/SurgeryMassClockCollision.lean)
excludes any injective positive iterate on this disk carrying a point
of $\overline B(c,r^2)$ back to this smaller disk. Koebe's theorem
and omission of $c$ would force a trapping disk. Consequently
the intervals $[i+1,i+1+m]$ are disjoint and end by $n$. Distortion
gives $|D_{i+1+k}|\le2E_i|D_k|$ for $0\le k\le m$.

[`MassClock.Bound`](MandelbrotArea/SurgeryMassClockBound.lean)
asks for $W_n\le Be^{\xi t}W_i$ whenever $i<n$, $t\ge0$ and
$f_c^{i+1}$ fails to be injective on
$B(c,256e^{2t}|P_n|^2)$. At $|P_n|$ minimal so far and
$0\le\xi<d$, the occupation estimate gives
$$
 \sum_{i<n}\frac{(|P_n|/|P_i|)^d}{E_i}
 \le \frac{2Be^\xi}{1-e^{-(d-\xi)}} .
$$
[`Bound.high`](MandelbrotArea/SurgeryMassClockPressure.lean)
states this for the integer moments `High.energy`.
For $L\ge1$, `Bound.deep` gives $L|P_n|\le |P_i|$ at all
$i<n$ if $BL^\xi<1$. [`MassClock.coverage`](MandelbrotArea/SurgeryMassClockCoverage.lean)
deduces coverage if the condition holds at infinitely many returns
with $E_n\le K$, for a sufficiently small $B$ depending on $K,\xi$.
The growth condition on $W$ is still
a hypothesis.

## Terminal packing and the removal of visit timing assumptions

Write $r=|P_n|$, $E_i=|(f_c^{i+1})'(c)|$. Assume $c$ outside
the attracting set and $|P_j|\ge (1+L)r$ for $j<n$ with $L>0$.
For **every** $i<j<n$,
[`TerminalPacking.distance`](MandelbrotArea/SurgeryTerminalPackingDistance.lean)
proves
$$
  Lr^2 E_j \le 128 E_n |P_{i+1}-P_{j+1}| .
$$
The disk $B(P_n,Lr)$ avoids all critical values of $f_c^n$, so it
admits an inverse through $c$. Its Koebe disk is carried univalently
to the terminal image. If an earlier $P_{i+1}$ is too close to
$P_{j+1}$, it lies in a smaller carried disk at time $j+1$. Its
next $n-j-1$ steps land near $P_n$ before time $n$,
contradicting terminal isolation. The
[separation argument](MandelbrotArea/SurgeryTerminalPackingSeparation.lean)
also applies to arbitrary terminal univalent disks.

At $L=1$ let $I$ consist of marked $i<n$ with
$|P_i|\le Tr$ and $E_n\le B E_i$, where $T,B\ge1$.
Packing the $P_{i+1}$ in the disk about $c$ gives
[`TerminalPacking.visits`](MandelbrotArea/SurgeryTerminalPackingCount.lean)
$$
 \# I\le (512 B T^2)^2 .
$$
This bound is independent of all intervening times. Suppose now
$E_n\le K$ and
$1/E_i\le A(|P_i|/r)^\omega$ for $i<n$, with $A,K\ge1$,
$\omega\ge0$. The mass up to $Tr$ is at most
$(512KA)^2 A\, T^{4+3\omega}$ for $T\ge1$.
[`TerminalPacking.energy`](MandelbrotArea/SurgeryTerminalPackingEnergy.lean)
bounds `High.energy c n d` uniformly for every integer
$d>4+3\omega$. Conversely, `TerminalPacking.slope` recovers the
individual envelope from a moment of any integer order, with that
order as the exponent.

At a `Low c K (n+1)` record and $|P_i|\ge1000r$ for $i<n$,
`TerminalPacking.low` gives a uniform fifth moment.
[`TerminalPacking.exact_period` and `low_period`](MandelbrotArea/SurgeryTerminalPackingCoverage.lean)
combine these moment bounds with
[`High.exact_period`](MandelbrotArea/QuadHighCoverage.lean)
to produce a component of period $n+1$ with uniformly bounded
score at every sufficiently deep such return.
Thus `TerminalPacking.coverage` and `low_coverage` remove
the earlier timing requirements. Arbitrarily deep low records
would suffice, but their existence does not follow from the
currently available recurrence results.

## Polynomial packing without a gap before the terminal return

Let $c$ have infinitely many renormalizations and let $k$ be
shielded with constant $B$, meaning every preimage of zero
through depth $k$ has distance at least $|P_k|^2/B$ from $c$.
Put $r=|P_k|$ and suppose $E_k\ge\delta>0$.
These hypotheses hold for the existing
[guided samples](MandelbrotArea/RimReturnGapSamples.lean)
with uniform constants. No assumption that $P_k$ is a record
minimum is needed.

[`TerminalPacking.lags`](MandelbrotArea/SurgeryTerminalPackingCluster.lean)
gives $\sigma>0$ and $M$ depending only on $B,\delta$. There is
one set $S\subset\{0,\ldots,k\}$ with $\#S\le M$ such that
$$
 i\le j\le k,\quad E_j\le4E_i,\quad
 |P_{i+1}-P_{j+1}|<\sigma r^2 E_j
 \quad\Longrightarrow\quad k-j+i\in S.
$$
Indeed, the univalent disk about $c$ carries a preimage of
$P_{i+1}$ at time $j+1$.
[Transporting this point to time $k+1$](MandelbrotArea/SurgeryTerminalPackingShift.lean)
gives $|P_{k-j+i}|\le2r$ and $E_{k-j+i}\ge\delta/16$. Now apply
[`Sweep.count`](MandelbrotArea/RimReturnGapSweepHole.lean).

For $A,T\ge1$, [`TerminalPacking.shielded_mass`](MandelbrotArea/SurgeryTerminalPackingShieldedMass.lean)
gives
$$
 \sum_{i\le k,\ |P_i|\le Tr,\ E_i\ge1/A}\frac{1}{E_i}
 \le C(B,\delta)A^3T^4 .
$$
This uses [greedy deletion](MandelbrotArea/SurgeryTerminalPackingSparse.lean)
and [planar packing](MandelbrotArea/SurgeryTerminalPackingRetained.lean)
at each derivative scale.
For every $d>4+3\omega$, $\omega\ge0$, and $t\ge0$,
[`TerminalPacking.shielded_tail`](MandelbrotArea/SurgeryTerminalPackingRemainder.lean)
bounds the sum of $(r/|P_i|)^d/E_i$ on $|P_i|\ge e^t r$ with
$1/E_i\le A(|P_i|/r)^\omega$ by
$C(B,\delta,A,d,\omega)e^{-(d-4-3\omega)t}$.
If the inverse derivative envelope holds at all $i<k$, then
`shielded_energy` bounds the full moment. The issue is the
contribution of smaller derivatives and how to obtain a component
when the terminal return is shallow.

## A disjoint tower at every strong shielded return

The following transfer test now holds on recurring scales of
**every** infinitely returning parameter. No isolation of the
terminal critical value is assumed.

Fix $B\ge1$ and $\delta>0$. Suppose $k$ is shielded with
constant $B$ and $E_k\ge\delta$. Write $r=|P_k|$.
[`FlightWindow.tower`](MandelbrotArea/SurgeryFlightWindowTower.lean)
gives $\rho>0$ and, for each $0<\eta\le1$, a uniform
$0<\theta\le\eta/2$. Given $\eta\le |x|$ and
$|x|+\eta\le \rho$ there is a $z\in B(x,\eta/2)$ such that
$U=B(P_k z,r\theta)$ is a
[`Flight.Tower`](MandelbrotArea/QuadFlightTower.lean)
of height $k+1$. In particular the iterate is injective there
and the first $k+1$ images, counting $U$ as the first, are
pairwise disjoint.

The proof first works on a disk about the critical value $c$ of
radius $R=r^2/A$ with $A$ depending only on $B$. The shielding
gives [univalence](MandelbrotArea/SurgeryFlightWindowSource.lean)
through time $k$. On every smaller disk of a prescribed relative
radius lying in $B(c,R/128)$ do the following.

1. [`FlightWindow.hole`](MandelbrotArea/SurgeryFlightWindowHole.lean)
   uses the terminal derivative lower bound and `Sweep.hole` to
   find a terminal image separated from all $P_i$, $i\le k$,
   by $\varepsilon r$. At a weak time $i$, all images of the
   source disk remain within $E_i r$ of $P_i$. This
   [excludes all weak times together](MandelbrotArea/SurgeryFlightWindowWeak.lean).
2. The remaining possible overlaps have $|P_i|\le4r$ and
   $E_i\ge\varepsilon/4$. [`FlightWindow.finite`](MandelbrotArea/SurgeryFlightWindowFinite.lean)
   bounds their number by `Sweep.count`. For each such time, if
   the two iterates agreed approximately throughout a subdisk,
   $f^{k-i}$ would be close to the identity on a disk of fixed
   relative size. [`FlightWindow.one`](MandelbrotArea/SurgeryFlightWindowStrong.lean)
   rules this out via `WideFlat.no_return`. Finite
   [successive restrictions](MandelbrotArea/SurgeryFlightWindowThin.lean)
   leave a uniform disk whose terminal image misses every earlier image.
3. Pull back once across $z\mapsto z^2+c$ inside the prescribed
   test disk. This gives exactly the tower needed by
   [`Flight.witness`](MandelbrotArea/QuadFlightWitness.lean).

[`FlightWindow.sample`](MandelbrotArea/SurgeryFlightWindowSample.lean)
also gives the quadratic value and derivative approximation with
any fixed positive relative error, by decreasing $\rho$.
[`FlightWindow.frequent`](MandelbrotArea/SurgeryFlightWindowFrequent.lean)
applies this on recurring scales tending to zero at every
`InfiniteReturns` parameter. It gives a test for every differential
satisfying the stated transfer budget. Applying it to the actual
parameter derivative still requires a contradiction from the
deficit estimate on a small disk. The large-radius polynomial
argument used at deep returns does not apply directly.

## Prefix transfer on a clear disk, without a depth hypothesis

[`FlightCut.Window.budget`](MandelbrotArea/SurgeryFlightCutAllowance.lean)
uses a disk $B(c,128t^2)$ on which $f_c^q$ is univalent and every
$f_c^j$ for $j\le q$ misses zero. For **each** $i\le q$ with $t\le |P_i|$
it gives the exact `Budget` for `Cutoff.adjusted` and any `QuadTransfer.Chain`
of length $i$. Its transfer error is at most

$$48\pi+4\pi\log(4|P_i|/t)+2\pi\log(20|P_i|/(t^2|D_i|)).$$

The proof adapts `QuadCutPatches` through `QuadCutEquation` and
`QuadPrefixAllowance`. Injectivity and avoidance give the
[disjointness of each patch from its negative](MandelbrotArea/SurgeryFlightCutSource.lean).
The [cancellation at zero](MandelbrotArea/SurgeryFlightCutRatio.lean)
uses the derivative bound on a disk of radius $6t^2$. This gives
[integrability](MandelbrotArea/SurgeryFlightCutMass.lean) and
[the exact pushforward identity](MandelbrotArea/SurgeryFlightCutEquation.lean).
The [annular estimates](MandelbrotArea/SurgeryFlightCutRing.lean)
allow neighboring visits on the terminal scale.

For `FlightWindow.Source` with $r=|P_k|$, $E_k\ge\delta>0$
and $128\mu A\le1$, $\mu>0$, take $t=\mu r$.
[`FlightCut.budget`](MandelbrotArea/SurgeryFlightCutCap.lean)
bounds the terminal error by
$48\pi+4\pi\log(4/\mu)+2\pi\log(40/(\mu^2\delta))$,
independent of $k$ and $r$. The coefficient of the parameter
term remains `mass b k`. A zero coefficient or a suitable linear
combination is needed for the deficit test.

## Testing the unadjusted forms at a strong return

Fix a source as above and a test radius $\eta>0$ in normalized
coordinates. [`FlightCut.physical`](MandelbrotArea/SurgeryFlightCutPhysical.lean)
gives a smaller tower and a **common** cutoff $\mu r$ for
which both ends of the tower avoid all patches at times $0,\ldots,k$.
To achieve this we [refine the terminal disk](MandelbrotArea/SurgeryFlightCutSeparate.lean)
using `FlightWindow.hole` and the motion estimate, then apply
[`source_bare` and `target_bare`](MandelbrotArea/SurgeryFlightCutBare.lean).
Hence the deficit test at this radius sees the actual meromorphic
forms, simultaneously for all prefixes.

Let $Q_i$ be `QuadTransfer.form` and let
$M_i=(D_iP_i)'/(D_iP_i)$ be the logarithmic derivative in parameter
space. For any $i\le k$ and $a\in\mathbb C$ with $M_k=aM_i$,
[`FlightCut.comparison`](MandelbrotArea/SurgeryFlightCutComparison.lean)
gives the test for $Q_k-aQ_i$. The cost is four times the sum of the
terminal cap and $|a|$ times the earlier logarithmic cost, divided
by $\pi\theta^2$ for a uniform positive tower radius $\theta$.
[`FlightCut.partner`](MandelbrotArea/SurgeryFlightCutPartner.lean)
allows a different comparison differential. If $M_k=0$ then
`FlightCut.stationary` gives the test for $Q_k$ alone. The test
controls one point per disk. This does not yet give a lower bound
on $|M_k|$ or coverage at shallow returns.

## A vanishing transfer cost for nearby critical values

Let $a=P_i\ne0$, $u=P_j\ne0$, $d=|a-u|/|a|\le1/2$.
[`FlightDelta.budget`](MandelbrotArea/SurgeryFlightDeltaCost.lean)
gives the budget for `Ratio.field c i - Ratio.field c j` with
parameter coefficient $P_i'/P_i-P_j'/P_j$ and error at most

$$d(30\pi+4\pi\log(3/d))\le40\pi\sqrt d,$$

with cost zero for coincident values. This has no timing, depth,
or shielding hypothesis. The
[exact factorization](MandelbrotArea/SurgeryFlightDeltaFactor.lean)
writes the defect as $(a-u)/a$ times a translated difference of
two elementary kernels. Integrating separately
[inside](MandelbrotArea/SurgeryFlightDeltaNear.lean)
and outside $|z|=4|a|$ removes any dependence on $|a|$.
[`FlightDelta.velocity_test`](MandelbrotArea/SurgeryFlightDeltaVelocity.lean)
uses this defect on a strong shielded tower. If the logarithmic
derivative difference equals $x M_k$, the unadjusted test for
the field difference minus $xQ_k$ has additional cost at most
$|x|$ times the fixed terminal cap. Thus the defect threshold can
be made arbitrarily small when both $d$ and $|x|$ are small.
Extracting a derivative bound from this test remains open.

## Isolation at early strong visits

Suppose `FlightWindow.Source c k r R A B δ`, $r=|P_k|$ and
$A R=r^2$. For every $T\ge1$, $\varepsilon>0$, there are uniform
$\gamma>0$ and $M\ge2$ such that, if $M(j+1)\le k+1$, $E_j\ge\varepsilon$
and $|P_j|\le Tr$, then

$$|P_{i+1}-P_{j+1}|\ \ge\ \gamma r^2$$

for **all** $i\ne j$ with $M(i+1)\le k+1$. In particular both
signs of $P_j$ are separated from every earlier critical value.
This is [`FlightInterior.band`](MandelbrotArea/SurgeryFlightInteriorEarly.lean).

1. [`FlightInterior.excluded`](MandelbrotArea/SurgeryFlightInteriorShield.lean)
   combines `NearlyNeutral.simultaneous` with the Koebe quarter theorem.
   A sufficiently weak visit has a disk about $P_{i+1}$ that maps
   onto a neighborhood of $c$ after an arbitrarily short fraction
   of $k+1$. Were it contained in a strong interior image, the
   [initial disk would contain a preimage of zero](MandelbrotArea/SurgeryFlightInteriorExclusion.lean)
   before the shielding time. This excludes weak visits even near
   the whole strong image of $B(c,R/128)$.
2. Thus every visit to a fixed disk around $P_{j+1}$ is strong.
   [`FlightInterior.finite`](MandelbrotArea/SurgeryFlightInteriorFinite.lean)
   bounds their number by `Sweep.count`.
3. If one predecessor came too close, the
   [uniform continuity estimate](MandelbrotArea/SurgeryFlightInteriorContinuity.lean)
   would [repeat the encounter](MandelbrotArea/SurgeryFlightInteriorProgression.lean)
   for any prescribed finite number of multiples of the lag.
   This is impossible if those times fit within the horizon.
   [`FlightInterior.spacing`](MandelbrotArea/SurgeryFlightInteriorSpacing.lean)
   gives an explicit time restriction on the possible close pairs.

[`FlightInterior.marker`](MandelbrotArea/SurgeryFlightInteriorWeak.lean)
shows when the restriction on time can be met. If $|P_i|\le Tr$ and
$E_i$ is sufficiently small, `NearlyNeutral.shielded` supplies an
earlier strong time $j$ with $j+1$ at most any prescribed fraction
of $i+1$. The same $M,\gamma$ and a lower bound for $E_j$ work
for all requested fractions. Only the threshold on $E_i$ changes.

## A common waiting time for all levels of an early tower

[`FlightInterior.uniform`](MandelbrotArea/SurgeryFlightInteriorUniform.lean)
requires only `InfiniteReturns c`, a shielded time $k$ with constant
$B\ge1$, and a weak visit $i\le k$ on scale $|P_i|\le T|P_k|$,
$T\ge1$. There is no assumption on $E_k$. More precisely the constants
$\alpha,\varepsilon>0$, $S,L\ge1$ depend only on $B,T$.
For every $u\ge0$ choose a threshold $\theta>0$. If $E_i\le\theta$
there is a $j<i$ with

$$E_j\ge\varepsilon,\quad |P_j|\le S|P_k|,\quad
  (u+1)(j+1)\le N=\lfloor(k+1)/L\rfloor.$$

The disk $U=B(c,\alpha|P_k|^2)$ is clear through time $k$ and satisfies

$$ f_c^\ell(U)\cap f_c^{\ell+p}(U)=\varnothing
\qquad (0\le\ell\le j+1,\ 1\le p\le N). $$

The same $N$ works along every level. Its ratio to the height can
be prescribed before choosing the threshold for a weak visit.
To prove this, [control the displacement](MandelbrotArea/SurgeryFlightInteriorMotion.lean)
of comparable visits on the source disk. An overlap at level $\ell$
would [propagate to level $j+1$](MandelbrotArea/SurgeryFlightInteriorProtected.lean),
contradicting the isolation of the marker through the required
fraction of the original horizon. The [length calculation](MandelbrotArea/SurgeryFlightInteriorLong.lean)
allows all constants except the weakness threshold to be fixed first.
These are phase-plane disks. Producing a parameter component on this
scale is still required for coverage.

## An obstruction using more than one inverse chart

[`FlightPressure.count`](MandelbrotArea/SurgeryFlightPressureCount.lean)
is an analytic obstruction to a nonzero polynomial $H$ of degree at
most $n$ being a zero-deficit limit on many normalized inverse charts.
Suppose each univalent chart $G$ is defined on a connected open
set containing zero and a point mapped to zero. Suppose there is
a complex scale $v$ and a nonempty open subset on which

$$ \operatorname{deficit}\bigl(G'(y)^2 H(z),4G(y)v^2 H(vy)\bigr)=0
       \qquad \text{whenever } z^2=G(y). $$

The number of distinct marks $G(0)$ is at most $\lfloor n/2\rfloor$.

Indeed let $E(z^2)=H(z)+H(-z)$. Summing over the two signs, the
[open mapping theorem](MandelbrotArea/SurgeryFlightPressureAngle.lean)
and analytic continuation show that $G'^2 E(G)$ is proportional
to $8G v^2 H(vy)$ on the entire chart. The proportionality factor
is nonzero, and the two simultaneous signs prevent $E$ from
vanishing identically. At a zero of $G$ this forces $H(0)=0$.
Evaluating at zero then gives [`E(G(0))=0`](MandelbrotArea/SurgeryFlightPressureRoot.lean).
The [degree of `E`](MandelbrotArea/SurgeryFlightPressureEven.lean)
gives the claimed count. Applying this obstruction to a normalized
sequence still requires the chart and deficit limit hypotheses.

## Arbitrarily many separated inverse marks under failure of coverage

Assume `InfiniteReturns c` and $c$ fails `Ample`. For every $B\ge1$
and prescribed positive integer $N$, [`FlightPressure.supply`](MandelbrotArea/SurgeryFlightPressureSupply.lean)
produces $K\ge1$ and $r>0$ uniform in every shielded $k$ with
$|P_k|<r$. With $u=P_k$ there are $N$ charts $G$ univalent on
the unit disk, each with an entry time $n\le k$ and factors $p,v$ satisfying

$$ f_c^n(c+u^2 G(y))=u v y,\qquad G(p)=0,\qquad
   |p|\le1-1/K,\qquad 1\le |v|\le K,\qquad E_n\ge1/K. $$

Each $n$ is the first entry of the critical values into the disk of
radius $|uv|$. Also $|G(0)|\le K$ and $1/K\le|G'(0)|\le K$.
Distinct $G(0)$ have distance at least $1/(4K)$.

The input is [`ExteriorLift.shallow`](MandelbrotArea/RimReturnExteriorCoverage.lean).
By the uniform derivative bound at every earlier visit to $|P_i|\le T|P_k|$,
there is a strictly earlier critical value in a disk of uniformly larger radius.
[`FlightPressure.cofinal`](MandelbrotArea/SurgeryFlightPressureCofinal.lean)
takes a single strong entry strictly preceding *all* visits to the original disk
using [`Diameter.book`](MandelbrotArea/RimReturnGapPowerDiaBook.lean).
[`FlightPressure.entry`](MandelbrotArea/SurgeryFlightPressureEntry.lean)
uses the derivative bounds at this entry to normalize the chart.
[`Marker.apart`](MandelbrotArea/SurgeryFlightPressureMarker.lean)
follows by applying the later branch to an earlier precritical point,
which puts its image outside the first-entry disk. This argument uses
no lower slope assumption or growth bound on the intermediate derivatives.

For any ultrafilter on a family of such $k$,
[`FlightPressure.joint`](MandelbrotArea/SurgeryFlightPressurePassage.lean)
gives $N$ limit charts with distinct marks and interior zeros.
[`Family.compact`](MandelbrotArea/SurgeryFlightPressureNormal.lean) gives
joint convergence in the index and disk variable of both the maps and their
derivatives. These charts still require a transport identity on open subsets
to invoke the polynomial obstruction.

## Transfer identities on the limit charts

Let $u_i=P_{k_i}$. Suppose $k_i$ are shielded, $Z_i$ have
`Budget c 0` with costs tending to zero along a nontrivial filter,
and $G,p,v$ form a limit chart from `Passage`.
[`FlightPressure.saturate`](MandelbrotArea/SurgeryFlightPressureSaturate.lean)
proves the required zero deficit whenever $z^2=G(y)$, $|y|<1$,
$0<|z|<\rho$, and the scaled differentials
$u_i^2 Z_i(u_i\,\cdot)$ converge jointly at $z$ and $vy$.
The radius $\rho$ depends on the shield and chart constants.

[`Marker.motion`](MandelbrotArea/SurgeryFlightPressureForward.lean)
uses the exact derivative identity
$G'(y)(f_c^{n+1})'(uz)=2zv$ before passing to the limit.
[`recover`](MandelbrotArea/SurgeryFlightPressureRecover.lean)
uses Koebe's quarter theorem on arbitrary neighborhoods of $y$
to recover forward values in moving charts.
[`loss_limit`](MandelbrotArea/SurgeryFlightPressureLimit.lean) now
transports the deficit to its joint limit. A positive limit would give
a uniform positive deficit on a disk, contradicting the
[`FlightWindow` test after rescaling](MandelbrotArea/SurgeryFlightPressureWitness.lean).

[`FlightPressure.exclude`](MandelbrotArea/SurgeryFlightPressureExclude.lean)
combines the preceding results. Under failure of coverage and for every
prescribed degree $N$, once all shielded $|u_i|$ are small enough,
any polynomial of degree $\le N$ that is a joint limit of these scaled
differentials along an ultrafilter, on an open dense set and near the
punctured origin, must be zero. This result uses no hypothesis on
individual intermediate derivatives or the depth of a return.

## A uniform bound on the polynomial part of a tested form

Assume `InfiniteReturns c` and failure of `Ample c`. For every
$B\ge1$ and degree $N$ there are $R\ge1$ and $r>0$ such that, for
*every* shielded $k$ with $|u|=|P_k|<r$, every `Budget c 0 F X`
with $X\ge0$, and every polynomial $H(z)=\sum_{j=0}^N b_j z^j$,
[`FlightPressure.coefficients`](MandelbrotArea/SurgeryFlightPressureCoefficients.lean)
gives

$$ \sum_{j=0}^N |b_j| \le R(X+M) $$

whenever $M\ge0$ bounds $|u^2 F(uz)-H(z)|$ on the set

$$ 1/R \le |z|\le R,\quad \min_{i\le k}|z-P_i/u| \ge 1/R. $$

In particular, the approximation need not hold at a pole or even
near one. [`clear_dense`](MandelbrotArea/SurgeryFlightPressureDry.lean)
uses `Sweep.hole` to obtain an open dense domain in the ultrafilter
limit avoiding the normalized posts. This contains zero by the
shield. [`approximate`](MandelbrotArea/SurgeryFlightPressureApprox.lean)
gives joint convergence at each nonzero point of this set if $R$
tends to infinity, $M$ tends to zero and the coefficients converge.
[`finite`](MandelbrotArea/SurgeryFlightPressureFinite.lean)
then proves a uniform positive obstruction by compactness with
normalized coefficients. The bound applies without a derivative
floor or a depth restriction.

## A single inverse chart excludes every nonzero entire limit

Work in `Periods.Surgery.FlightPressure.Chart.Plane`.
Fix an `InfiniteReturns` parameter $c$ and $B\ge1$. If coverage fails,
[`exclude`](MandelbrotArea/RimReturnPlaneDense.lean) gives a threshold
$r>0$ for each ultrafilter. Suppose $k_i$ are shielded with constant
$B$, $|u_i|=|P_{k_i}|<r$, and `Budget c 0` holds for $Z_i$ with error
tending to zero. Suppose also that $H$ is entire and
$$u_i^2Z_i(u_i z)\longrightarrow H(z)$$
jointly in the index and the variable at every point of some dense open
set. Then $H=0$. The entire function can have arbitrary growth. No
convergence near zero or at the normalized critical values is required.

The [single-chart version](MandelbrotArea/RimReturnPlaneVanish.lean)
`direct_zero` only needs shielding, a `Passage`, an entire $H$ and a
`Direct` identity on one nonempty open subchart. The dense open set
version first intersects the source convergence set with its reflection.
The squaring map takes the intersection to an open set. This gives
a subchart where saturation applies to both signs and to the target.
No invariant disk for $G$ is needed.

### Why the forward map extends

Write $n_i$ for the first entry times of the passage and set
$$ f_i(z)=f_c^{n_i+1}(u_i z)/u_i. $$
Use a refining ultrafilter if necessary. On the open component $W$ of
eventual local boundedness containing zero, the maps and their derivatives
[converge jointly](MandelbrotArea/RimReturnPlaneFamily.lean). The limit $f$
satisfies $f(z)=vy$ whenever $z^2=G(y)$ on the chart. If $H\ne0$,
[analytic continuation](MandelbrotArea/RimReturnPlaneTransport.lean)
gives a constant $a\ne0$ with
$$ f'(z)^2 H(f(z))=aH(z)\qquad(z\in W). $$

* [`sheet_fills`](MandelbrotArea/RimReturnPlaneFilled.lean) applies
  the maximum principle to each $f_i$ on a holomorphically embedded
  disk. If the boundary lies in $W$, the center lies there too.
* [`post_circle`](MandelbrotArea/RimReturnPlanePostCircle.lean)
  uses `Sweep.hole` and compactness of a real interval to find
  arbitrarily small circles around any target point at a uniform
  positive distance from $P_j/u_i$, $j\le k_i$, eventually. Shrink
  the allowed radius so that $H$ has no zeros on the circle.
  A finite boundary pair over this circle would give nearby interior
  points with bounded $|f'|$ by the displayed identity. For $f_i$ the
  target has an inverse disk since $n_i\le k_i$. With target clearance
  $\varepsilon$ and derivative bound $K$, the
  [source radius](MandelbrotArea/RimReturnPlaneReturnDisk.lean)
  is $\varepsilon/(4K)$ by Koebe's theorem. This gives eventual
  boundedness across the boundary, proving
  [`sheet_clear`](MandelbrotArea/RimReturnPlaneGuard.lean).
* For a finite pair $(x,y)$ over $\partial W$ with $H(x)H(y)\ne0$,
  [primitives of local square roots](MandelbrotArea/RimReturnPlaneNatural.lean)
  turn the differential equation into an affine change with slope
  $\pm1$. A [univalent continuation](MandelbrotArea/RimReturnPlanePatch.lean)
  agrees on a component inside $W$. Take a relative boundary point
  of that component in the continuation disk. A sufficiently small
  clear circle around its image lifts to a connected curve meeting
  the component and missing its boundary. Its entire lift lies in the
  component. The filled disk property gives a
  [contradiction](MandelbrotArea/RimReturnPlaneCircles.lean).
* At a boundary point with $H(x)\ne0$, every remaining finite target
  is an isolated zero $y$ of $H$. Restrict $f-y$ to a small target
  disk around $y$ and extend it by zero. The preceding exclusion on
  compact target annuli gives continuity near $x$. The extension is
  analytic wherever nonzero and has a zero on every sufficiently
  small circle about $x$. The [boundary uniqueness lemma](MandelbrotArea/RimReturnBarrierPlaneZeros.lean)
  forces it to vanish near $x$. This contradicts the transport identity
  at points tending to the pair. Apply the same argument to $1/f$
  after excluding finite targets. Thus the boundary consists of
  isolated zeros of $H$, which again contradicts filled disks.
  [`Flow.plane`](MandelbrotArea/RimReturnPlaneNoPair.lean) gives $W=\mathbb C$.

Now $f$ is even, $f(0)\ne0$, $f'(0)=0$, and some $b\ne0$ maps to zero.
The zero set of $H$ contains $0,b$ and is backward invariant. If discrete,
the iterates omit these two points off the zero set. The
[local boundedness argument](MandelbrotArea/RimReturnPlaneCalm.lean)
propagates from a fixed point and across the isolated points. This
contradicts [growth of the iterates](MandelbrotArea/RimReturnPlaneExpand.lean)
on a fixed compact disk. Hence [`backward`](MandelbrotArea/RimReturnPlaneBackward.lean)
forces $H=0$.

### A finite bound for analytic approximations

For any function $\Lambda:\mathbb R\to\mathbb R$ and radius $M$,
[`estimate`](MandelbrotArea/RimReturnPlaneFinite.lean) gives $R\ge1$
and $r>0$ at the same $c,B$ under failure of coverage. Let $k$ be
shielded, $|u|=|P_k|<r$, and `Budget c 0 F X` hold with $X\ge0$.
Suppose $H$ is analytic on the radius-$R$ disk,
$A\le |H(w)|$ at some $|w|\le M$, and
$$|H(z)|\le A\Lambda(t)\qquad (1\le t\le R,\ |z|<t).$$
If $Y\ge0$ bounds $|u^2F(uz)-H(z)|$ on `TestedOn c k R`,
then $A\le R(X+Y)$. The [compactness proof](MandelbrotArea/RimReturnPlaneExhaustion.lean)
uses only growth on fixed disks in an exhaustion. Applying the bound
to the orbit differentials still requires controlling the poles and
growth after normalization. No implication from infinite renormalizability
to unconditional coverage is claimed.

## Countably many singularities at shallow returns

The rescaled critical values have more structure than empty interior.
Let $c$ satisfy `InfiniteReturns` and take any ultrafilter of shielded
times $k_i$ with a fixed shielding constant $B\ge 1$. Put $u_i=P_{k_i}$.
Let $P$ consist of points $z$ for which every neighborhood eventually
contains some $P_j/u_i$ with $j\le k_i$, allowing the index $j$ to vary.
For each $T\ge 1$,
[`post_rank`](MandelbrotArea/RimReturnPlanePostRank.lean) gives a
finite $J(B,T)$ such that taking accumulation points $J$ times
starting from $P\cap\overline B(0,T)$ leaves the empty set. In
particular $P$ is countable. This is uniform in the parameter and
does not assume failure of coverage.

The proof uses the [bound on separated regular returns](MandelbrotArea/RimReturnGapSweepLimitBound.lean).
For a fixed lower bound on the inverse radius, the bound on their number
is independent of the requested separation. The allowed error can depend
on that separation. In the limit this gives a finite set for each such
lower bound. Strong returns likewise have finitely many limits at each
fixed positive strength. After removing isolated points, limits have to
come from weak returns. At each further step, failure to belong to the
next weak stratum gives a neighborhood where limits in the current
stratum are regular with a common positive radius. The
[derived set inclusion](MandelbrotArea/RimReturnGapSweepLimitStep.lean)
and the finite number of strata give the
[rank bound](MandelbrotArea/RimReturnGapSweepLimitRank.lean).

### Allowing singularities in the limiting differential

In `FlightPressure.Chart.Plane.Punctured`,
[`dense_zero`](MandelbrotArea/RimReturnPlanePunctureDense.lean)
assumes shielding and vanishing transfer error (`Tested`), a single
limiting inverse chart (`Passage`) and joint convergence to $H$ on
a dense open set. Suppose $H$ is analytic on an open set $O$ with
countable complement and $vp\in O$, where $vp=f(0)$ is the marked
value of the limiting forward map. Then $H$ vanishes on $O$.
The singularities outside $O$ may be essential.

To see why a countable set suffices, suppose $H$ is nonzero.
The [pullback law](MandelbrotArea/RimReturnPlanePunctureLaw.lean)
extends across the connected part of the sheet left after deleting a
countable set. Every finite boundary value at a regular source point must
be a singularity, a zero of $H$ or a limiting post. Their union is
closed and countable. Any nonempty subset has an isolated point. A
[localized barrier](MandelbrotArea/RimReturnPlanePunctureSuppress.lean)
rules this out by forcing constancy. Applying the boundary argument
also to the reciprocal excludes escape to infinity. The forward map
therefore extends to an entire map.

The [dynamical obstruction](MandelbrotArea/RimReturnPlanePunctureExplosion.lean)
applies to even entire $f$ with $f'(0)=0$, $f(0)\ne0$ and a preimage
of zero. There are uncountably many points where no tail of iterates
omits two distinct values on a neighborhood. But regularity at $f(0)$
forces a vanishing limit at zero via the pullback law. Propagating this
through inverse images gives
[local omission outside a countable set](MandelbrotArea/RimReturnPlanePunctureZero.lean),
a contradiction.

### Finite estimate away from the earlier posts

For a `Marker` with first entry time $n\le k$, put $u=P_k$ and
$$
 W_t=\{z:1/t\le |z|\le t,\quad |z-P_j/u|\ge 1/t\ \text{for every }j<n\}.
$$
The [first entry property](MandelbrotArea/RimReturnPlanePuncturePrefix.lean)
keeps the limiting marked value away from zero and the earlier posts.
For fixed $c,B,K$, observation radius $M\ge1$ and any envelope $\Lambda$,
[`estimate`](MandelbrotArea/RimReturnPlanePunctureFinite.lean)
gives $R\ge M$ independent of $k,n$. Suppose the time is shielded,
the marker bound is $K$, `Budget c 0 F X` holds and $X,Y\ge0$.
If $H$ is analytic around $W_R$ and satisfies
$$
  A\le |H(w)|\quad(w\in W_M),\qquad
  |H(z)|\le A\Lambda(t)\quad(1\le t\le R,\ z\in W_t),
$$
and $|u^2F(uz)-H(z)|\le Y$ on `TestedOn c k R`, then
$A\le R(X+Y)$. The proof uses no bounds on pole orders or residues
at the earlier posts. Two issues remain for actual orbit differentials.
The marked value itself can carry a pole if one includes later terms,
and the relative growth bound on the windows still needs justification.

## Singularities at every post including the marked value

Let $c$ satisfy `InfiniteReturns` and suppose `Ample c` fails. For every
fixed shield constant $B\ge 1$ and ultrafilter,
[`Punctured.Branch.exclude`](MandelbrotArea/RimReturnPlaneBranchExclude.lean)
gives $r>0$ with the following property. Take shielded times $k_i$,
$|u_i|=|P_{k_i}|<r$, and differentials $Z_i$ with `Budget c 0`
errors tending to zero. Suppose $H$ is analytic on an open set $O$
with countable complement and $u_i^2 Z_i(u_i z)$ converges jointly
to $H(z)$ at each point of some dense open set. Then $H=0$ on $O$.
There is **no regularity assumption at any marked value**.
Neither the convergence set nor $O$ needs to contain zero.

### Why six distinct marks suffice

Suppose $H$ is nonzero. For any one limit chart, the
[extension argument](MandelbrotArea/RimReturnPlanePunctureDirect.lean)
produces an even entire $f$ with $f'(0)=0$, $f(0)\ne 0$, $f(b)=0$
and $f'^2 H\circ f=aH$ for $a\ne0$ wherever both sides are defined.
The proof of [`dense_value`](MandelbrotArea/RimReturnPlanePunctureDense.lean)
uses joint convergence only on a dense open set.
[`values`](MandelbrotArea/RimReturnPlaneBranchSupply.lean) selects
six such maps with distinct values $y_i=f_i(0)$. Each new first entry
precedes every visit inside a disk strictly larger than the previous
bound on the normalized marked values.

If $H$ had a continuous representative near $y_i$ up to a countable
exceptional set, the pullback equation for $f_i$ would force a
vanishing representative at zero. The argument using omission above
excludes this. Conversely a representative at a point $x$ propagates
to $f(x)$ along any unramified branch by a local inverse.
Thus for any one of the six maps $f$,
[`forced_critical`](MandelbrotArea/RimReturnPlaneBranchTransport.lean)
shows that
$$
  x\in O,\quad f^n(x)=y_i
    \quad\Longrightarrow\quad (f^n)'(x)=0
$$
for every $n$ and every $i$, even for a value supplied by a different map.

### The disk estimate for six totally ramified values

Fix six distinct complex numbers $y_i$. Suppose $g$ is analytic
on a neighborhood of a closed disk $\overline B(c,r)$ and every
preimage there of each $y_i$ is a critical point.
[`derivative`](MandelbrotArea/RimReturnPlaneBranchUniform.lean)
bounds $|g'(c)|$ by a constant depending only on $r$, the $y_i$
and an upper bound on $|g(c)|$.

1. The [quotient](MandelbrotArea/RimReturnPlaneBranchOrder.lean)
   $Q=g'^3/\prod_i(g-y_i)$ extends with value zero at each hit.
   A zero of multiplicity $m\ge2$ leaves order $3(m-1)-m>0$.
   The locally constant case also gives zero.
2. Put $s(z)=r^2-|z-c|^2$ and $P=1+\sum_i |g-y_i|$.
   Maximize $s^3 |Q|P$. At a positive maximum $x$ all seven terms
   $Q,Q(g-y_i)$ are nonzero. Multiply them by the holomorphic weight
   $((r^2-\overline{x-c}(z-c))/s(x))^6$. A
   [quadratic estimate](MandelbrotArea/RimReturnPlaneBranchWeight.lean)
   on the sum of their moduli bounds their derivatives. This uses
   [local square roots and the maximum principle](MandelbrotArea/RimReturnPlaneBranchQuadratic.lean).
   Subtracting the contribution from the derivative of the common
   factor yields [the bound](MandelbrotArea/RimReturnPlaneBranchTerms.lean)
   $s(x)^2|g'(x)|^2\le112r^2 P(x)(d+d^2)$, where
   $d=\min_i |g(x)-y_i|$.
3. By [separation](MandelbrotArea/RimReturnPlaneBranchSeparation.lean),
   $P(x)\le C(1+d)$ and $d(1+d)^5\le C^5|\prod_i(g(x)-y_i)|$.
   The square of the maximum is therefore at most a fixed multiple
   of $r^6 d/(1+d)^2$. Evaluating at the disk center proves the claim.

For the iterates of the entire map $f$, this bound
[propagates boundedness](MandelbrotArea/RimReturnPlaneBranchControl.lean)
over a common small disk by the mean value inequality up to first
exit. A point of non-omission has arbitrarily near it a point
eventually mapping to a fixed point or its negative. Evenness makes
the tail constant there, so the iterates are uniformly bounded on a
smaller disk from some time onward. That gives local omission, a
contradiction. Thus the non-omission set is contained in $O^c$,
contradicting [`explosion`](MandelbrotArea/RimReturnPlanePunctureExplosion.lean).

### The finite estimate with all posts removed

[`Branch.estimate`](MandelbrotArea/RimReturnPlaneBranchFinite.lean)
uses the preceding finite estimate's notation with $n=k+1$, so each
window $W_t$ stays $1/t$ away from zero and **every** $P_j/P_k$ for
$j\le k$. There is no marker input. Fix $c,B,M,\Lambda$ as above,
with `InfiniteReturns c` and failure of `Ample c`. Then there exist
$r>0$ and $R\ge M$ such that for all shielded $k$ with $|P_k|<r$,
the same conclusion $A\le R(X+Y)$ holds. All orders and residues at
all the excluded posts are allowed. Applying the estimate to the
orbit differentials still requires the growth bound relative to
the observed amplitude. This leaves unconditional coverage open.

## Coverage from slow relative motion in a cluster

This test works at shallow returns. It uses the namespace
`FlightPressure.Chart.Plane.Punctured.Moment`.
Write $u=P_k$, $x_i=P_i/u$, $E_i=|D_{i+1}|$, and use parameter derivatives
$$
  V_i=P_i'/P_i,\qquad L_k=(D_k P_k)'/(D_k P_k).
$$
Fix $B,T,K\ge1$, $\omega\ge0$, $R>0$. Suppose `InfiniteReturns c` and that,
for every $\varepsilon>0$, there is a $B$-shielded $k$ with $|u|<\varepsilon$
satisfying
$$
  E_h^{-1}\le K(|P_h|/|u|)^\omega\quad (h<k).
$$
Suppose also that for the same $k$ there are $i<j\le k$ and $|x|\le T$ with
$|x_i-x|,|x_j-x|\le\varepsilon$, such that
$$
 |V_l-V_n|\le\varepsilon |L_k|
 \quad\text{whenever }l<n\le j,\quad |x_l-x|,|x_n-x|\le R .
$$
Then [`coverage`](MandelbrotArea/RimReturnPlaneTaylorCoverage.lean)
proves `Ample c`. This uses no parameter gain, depth bound or assumption
on $E_k$. If $L_k=0$ the hypotheses require equality of the corresponding
velocities. The existence of the required sequence is open.

### What failure of coverage forces

For the same fixed constants, [`power_cluster`](MandelbrotArea/RimReturnPlaneTaylorCoverage.lean)
gives $r,\varepsilon,\theta>0$. If $|u|<r$, the shielding and power bound
hold and two visits $i<j$ are within $\varepsilon$ of $x$, there are
$l<n\le j$ within $R$ of $x$ for which
$$
  V_l\ne V_n,\qquad |V_l-V_n|\ge\theta |L_k|.
$$
The selected pair can differ from $i,j$. Here are three inputs.

* [`terminal`](MandelbrotArea/RimReturnPlaneTaylorFloor.lean) gives a uniform
  lower bound on $E_k$ from any positive lower bound on $E_h$ just at
  earlier visits with $|P_h|\le 2|u|$. Indeed a weak terminal visit would
  give an earlier weak visit there by `Sweep.Packet.shielded` with
  $2(h+1)\le k+1$. In particular, the power bound supplies the terminal
  bound. [`power_energy`](MandelbrotArea/RimReturnPlaneTaylorFloor.lean)
  now gives a uniform bound on
  $W_m=\sum_{h<k}|u/P_h|^m/E_h$ for any integer $m>4+3\omega$.
* At bounded $W_m$ and $E_k$ bounded below, each bounded disk in normalized
  coordinates has [uniformly bounded visit count](MandelbrotArea/RimReturnPlaneTaylorVisit.lean).
  For each earlier visit in the disk its single summand gives a lower
  derivative bound. Then use `Sweep.count`.
* [`cluster`](MandelbrotArea/RimReturnPlaneTaylorCluster.lean) uses induction
  on that count. At radius $d$ choose a much smaller inner radius
  using the isolated-pair estimate below. If the count drops, apply
  induction. Otherwise the [first two visits](MandelbrotArea/RimReturnPlaneTaylorFirst.lean)
  to the outer disk already lie in the inner disk. All other visits
  before the second are separated from the first.

### Detecting an isolated collision

For $i<j\le k$ put $d=|P_i-P_j|/|P_i|$. Assume $x_i,x_j$ bounded,
$E_j,E_k$ bounded below, and $W_{N+1}$ bounded for some fixed $N\ge0$.
Suppose $x_i$ stays a positive distance from zero and every $x_h$
with $h<j$, $h\ne i$. Then
[`speed`](MandelbrotArea/RimReturnPlaneTaylorCollision.lean) gives
$V_i\ne V_j$ and $|V_i-V_j|\ge\theta |L_k|$ for sufficiently small
$|u|,d$ under shielding and failure of coverage.

To prove this take $a$ with $V_i-V_j=a L_k$. Write $F_i$ for
`Ratio.field` and $Q_k$ for `QuadTransfer.form`. Use the corrected
forms $H_i(z)=u^2 F_i(uz)+uV_i/z$ and $J_k(z)=u^2 Q_k(uz)+uL_k/z$.
On any fixed test window $W$ away from zero and all the normalized posts,
[`velocity_estimate`](MandelbrotArea/RimReturnPlaneTaylorVelocity.lean)
bounds
$$
 \sup_W |H_i-H_j-aJ_k|
 \le \max\{C(\sqrt d+|a|),\
       \varepsilon(2+|a|)(12288 A\,W_{N+1}+2+A)\}.
$$
Here $A$ is the source constant from the shield. Choose $\varepsilon$
first, then $C$ and the smallness threshold on $|u|$. The result
bounds every point of the window. The estimate uses the cut-off form
for integrability. The cutoff is chosen to leave the entire test
window unchanged.

[`circle`](MandelbrotArea/RimReturnPlaneTaylorCircle.lean) finds a
uniform test window containing a circle around $x_i$ with radius
smaller than the separation bound. The circle avoids even the later
posts, although some of them can lie inside. Subtract the polynomial
part of $aJ_k$ using the remainder estimate below. The maximum principle
after multiplication by $z-x_i$ then [bounds the residue](MandelbrotArea/RimReturnPlaneTaylorResidue.lean)
of $H_i-H_j$ at $x_i$. Its modulus is
$$
 \left|\frac{uD_j}{P_jD_i}\right|\ge \frac{E_j}{8AT^3}
 \quad (|x_i|,|x_j|\le T).
$$
This precludes $d$ and $|a|$ simultaneously small.

### A Taylor estimate with all poles present

For a principal part $a/(z-x)^2+b/(z-x)$, $x\ne0$, the exact
[remainder](MandelbrotArea/RimReturnPlaneTaylorKernel.lean) after degree $N$ is
$$
  (z/x)^{N+1}\left(\frac a{(z-x)^2}
                    +\frac{b-(N+1)a/x}{z-x}\right).
$$
On $|z|\le t$, $|z-x|\ge1/t$ the factor $|x|/|z-x|$ is at most
$1+t^2$. This gives a bound by
$t^{N+1}(1+t^2)(1+t^2+N+1)$ times
$(|a|/|x|^2+|b|/|x|)/|x|^{N+1}$. Summing the
[orbit coefficients](MandelbrotArea/RimReturnPlaneTaylorMatrix.lean)
and treating zero separately gives the remainder weight
$12288 A\,W_{N+1}+2+A$ for each corrected form.

More generally, let $D$ be a remainder weight valid on all windows for
one common polynomial. The earlier polynomial coefficient estimate
controls that polynomial on all fixed windows. If the size at one
observed point exceeds $\varepsilon D$ and the combined transfer
and approximation errors $X+Y$, this gives the envelope needed for
the six-value estimate. Thus
[`Moment.estimate`](MandelbrotArea/RimReturnPlaneTaylorGrowth.lean)
bounds the observed size by $\max\{C(X+Y),\varepsilon D\}$.
No separate relative growth hypothesis remains for these orbit forms.

## Coverage from local visit counts and inverse returns

The namespace `FlightPressure.Chart.Plane.Exchange` gives an alternative
to the earlier power bound on all inverse derivatives. It has a new
hypothesis on returns of nearby points. The two criteria have different
assumptions. Neither one is known to hold for all `InfiniteReturns`.

Write $u=P_k$, $x_i=P_i/u$. Let $W_M$ be the closed disk of radius $M$
about zero after removing open disks of radius $1/M$ about zero and all
$x_i$, $0\le i\le k$. The reference set in the physical plane is
$U=uW_M$. Let $\Gamma(t)>0$ for $0<t\le1$. No continuity is required.

* [`Fast`](MandelbrotArea/RimReturnPlaneExchangeFast.lean) at a disk
  $\overline B(o,r)$ with extension radius $d$ tests every $z$ in the
  disk with $f^n(z)$ in the disk, $n>0$, and $f^i(z)\notin U$ for
  $0\le i<n$. It requires $|(f^n)'(z)|\ge10^{20}$ and an analytic
  inverse of $f^n$ on $B(f^n(z),d)$ taking $f^n(z)$ to $z$.
* [`Rings`](MandelbrotArea/RimReturnPlaneExchangeCircle.lean) asks,
  for every $\overline B(x,t)\subset W_{1/t}$ with $0<t\le1$, for one
  radius $t/2\le s\le t$ such that at **every** $z$ on the circle
  $\partial B(x,s)$, `Fast` holds with center $uz$ and
  $r=d=|u|\Gamma(t)$. Increasing $M$ makes this condition weaker.

### The coverage test

Fix $B,T,M\ge1$, $R>0$, an integer $J$ and a function $\Gamma$ as above.
Assume `InfiniteReturns c`. For every $\varepsilon>0$ suppose there is
a $B$-shielded $k$ with $|u|<\varepsilon$ satisfying `Rings`, and a disk
$\overline B(x,R)$, $|x|\le T$, with the following properties.

1. Two visits $i<j\le k$ satisfy $|x_i-x|,|x_j-x|\le\varepsilon$.
2. At most $J$ indices through $j$ have $x_l$ in the disk.
3. For each such pair of indices $l<n$ in the disk,
   $|V_l-V_n|\le\varepsilon\max(|L_l|,|L_n|)$, where
   $V_l=P_l'/P_l$ and $L_l=(D_lP_l)'/(D_lP_l)$.

Then [`coverage`](MandelbrotArea/RimReturnPlaneExchangeCoverage.lean)
proves `Ample c`. The count concerns only visits through $j$ in this
one disk. There is no global energy, terminal derivative, gain or
return depth hypothesis. In particular the rates in the comparison
belong to the pair itself.

### The mechanism at a collision

Assume coverage fails. Fix a separation $\sigma>0$. If $|u|$ and
$|x_i-x_j|$ are small, $|x_i|,|x_j|\le T$ and $x_i$ is at distance
at least $\sigma$ from zero and all $x_l$ with $l<j$, $l\ne i$,
[`speed`](MandelbrotArea/RimReturnPlaneExchangeRates.lean) gives
$V_i\ne V_j$ and $|V_i-V_j|\ge\theta\max(|L_i|,|L_j|)$ for a
uniform $\theta>0$. This uses `Rings` and shielding.
[`cluster`](MandelbrotArea/RimReturnPlaneExchangeCluster.lean)
passes from an isolated pair to some pair in the disk by induction
on $J$.

* [`floors`](MandelbrotArea/RimReturnPlaneExchangeFloor.lean)
  gives uniform lower bounds on $E_i,E_j$, where $E_i=|D_{i+1}|$.
  A weak first visit would force an even earlier visit near it.
  A weak second visit would force an earlier weak visit near the
  second, which by isolation would have to be the first.
* For $n\le j$ comparable in scale and $E_n$ bounded below, write
  $V_i-V_j=aL_n$. With $H_i$ and $J_n$ as in the preceding section
  (both scaled at $u$), [`prefix_estimate`](MandelbrotArea/RimReturnPlaneExchangeCost.lean)
  gives
  $$
    \sup_{W_M}|H_i-H_j-aJ_n|
      \le C\left(\sqrt{|P_i-P_j|/|P_i|}+|a|\right).
  $$
  Increase $M$ to include a clear circle about $x_i$.
* If $i<n$, remove just the principal part of $J_n$ at $x_i$.
  The remainder is [analytic on the disk](MandelbrotArea/RimReturnPlaneExchangeOmit.lean).
  The charge $b=uD_j/(P_jD_i)$ satisfies
  $|b|\,|x_j|^2=|x_i|E_j/E_i$. Thus the [size of the removed part](MandelbrotArea/RimReturnPlaneExchangeRelative.lean)
  on the circle is at most $C'|b|$ with no dependence on $1/E_i$.
  The [residue bound](MandelbrotArea/RimReturnPlaneExchangeDetect.lean)
  and the uniform lower bound on $|b|$ exclude small $|a|$.
  Apply this with both $n=i$ and $n=j$.

### Why the estimate needs no growth bound

For a differential $F$ with `Budget c 0 F X`, the error $X$ bounds
the integral of the transfer defect on $B(0,4)$. Suppose $F$ is analytic
on $\overline B(o,R)\subset B(0,4)$ disjoint from a measurable
$U\subset B(0,4)$ and `Fast` holds with
$2R\le r$, $10^{10}R\le d$, $64R(|o|+R)\le dr$, $R>0$.
[`local_bound`](MandelbrotArea/RimReturnPlaneExchangeLocal.lean)
and [`LocalScale.quiet`](MandelbrotArea/RimReturnPlaneExchangeBuffer.lean)
give for $|z-o|\le R/2$
$$
  R^2|F(z)| \le 4\cdot10^{19}\left(X+\int_U |F|\right)
                 +8R^2|F(o)|.
$$
The integral may even be restricted to a measurable set containing
the points in $U$ that reach this disk before returning to $U$.
The proof maximizes $(R-|z-o|)^2|F(z)|$. Near a maximizing point
it compares the mass on two small disks, one slightly nearer the
center. For first returns that avoid $U$, disjoint inverse images and
control of the derivative on both disks allow the comparison with a
single transfer error.

Suppose the [uniform estimate](MandelbrotArea/RimReturnPlaneExchangeEstimate.lean)
fails. Normalize to have maximum one on $W_{2M}$ with $W_M$ nonempty,
errors tending to zero and analyticity on growing windows. Along an
ultrafilter, consider the open region of local boundedness away from
zero and the limiting posts. If this covers the whole punctured plane,
the six-value result forces the limit to vanish, including at the
maximizing points. Otherwise [`band`](MandelbrotArea/RimReturnPlaneExchangeReference.lean)
gives a disk in that plane with a point on **each concentric circle**
where `Fast` fails eventually at every fixed positive pair of normalized
radii. Indeed a local bound would extend boundedness across the frontier.
[`crosses`](MandelbrotArea/RimReturnPlaneExchangeCrossing.lean)
extracts one circle avoiding such points from `Rings`, even when the
selected radii vary with the orbit.

## Coverage from a single limiting critical orbit

Use the namespace `FlightPressure.Chart.Plane.Exchange.Duration`.
The [short-return theorem](MandelbrotArea/RimReturnPlaneFlightUniform.lean)
below holds at every shielded time for every `InfiniteReturns c`.
The coverage conclusions still have hypotheses. In particular, they
do not give the dimension of the limiting orbit for a general parameter.

### What has to be checked

Write $u=P_k$, $x_j=P_j/u$, $E_h=|D_{h+1}|$ and use $V_j,L_j$ from
the previous section. Choose $B,T\ge1$, $R,\eta>0$ and $m\in\mathbb N$.
An [interior trial](MandelbrotArea/RimReturnPlaneFlightPass.lean) at
tolerance $\varepsilon$ consists of a $B$-shielded $k$ with
$|u|<\varepsilon$ and indices $i<j\le k$, $h\le j$ satisfying

* $|x_h|\le T$, $E_h\ge\eta$ and $(m+1)(h+1)\le m(k+1)$,
* $|x_i-x_h|,|x_j-x_h|\le\varepsilon$,
* $|V_l-V_n|\le\varepsilon\max(|L_l|,|L_n|)$ whenever $l<n\le j$
  and both $x_l,x_n$ are in $\overline B(x_h,R)$.

The strong visit $h$ can be $i$ or $j$. There is no visit-count
assumption. [`local_count`](MandelbrotArea/RimReturnPlaneFlightInterior.lean)
bounds the number of visits in a possibly smaller fixed disk and gives
a uniform positive lower bound for their $E_l$. Indeed squaring gives
$$
 |P_{l+1}-P_{h+1}|\le R'(2T+1)|u|^2
$$
for visits within $R'\le1$ of $x_h$. This lets us use
[`FlightInterior.finite`](MandelbrotArea/SurgeryFlightInteriorFinite.lean).

Take such trials on a sequence with tolerance going to zero and
choose a free ultrafilter. Use the **full** orbit at each scale. Define
$Z$ to be all $z$ such that every neighborhood of $z$ contains some
$x_l$ eventually along the ultrafilter. Here $l$ can depend on the
neighborhood and on the scale and has no time cutoff.

* If for every $x\in\mathbb C$ the set of distances $|z-x|$, $z\in Z$,
  contains no nontrivial interval,
  [`interior_coverage`](MandelbrotArea/RimReturnPlaneFlightDimension.lean)
  proves `Ample c`. One choice of ultrafilter suffices.
* Write $Z_*$ for [`deepLimit`](MandelbrotArea/RimReturnPlaneFlightDeep.lean).
  It consists of the nonzero $z\in Z$ for which the following holds
  for every $A>0$. Some neighborhood of $z$ eventually contains only
  visits $x_l$ for which
  $$
    \exists q,\ k<q\le l,\quad \exists w,\quad f_c^q(w)=0,\quad
      A|w-c|<|u|^2.
  $$
  The neighborhood can depend on $A$. The same file proves that
  $Z\setminus Z_*$ is countable. Thus
  [`interior_length` and `interior_dimension`](MandelbrotArea/RimReturnPlaneFlightDimension.lean)
  give coverage if $\mathcal H^1(Z_*)=0$, in particular if
  $\dim_H Z_*<1$. These hypotheses concern a **limit of rescalings**.
  Countability of the individual orbits does not establish them.
* The [same tests](MandelbrotArea/RimReturnPlaneFlightSelect.lean)
  also apply with the bounded local visit count from the previous
  section in place of the interior visit. Slow motion relative to the
  pair of rates is still required.

### A necessary obstruction at slow collisions

Suppose `Ample c` fails and arbitrarily accurate bounded-count trials
exist. They can be restricted to any prescribed set of times $Q$ that
still gives arbitrarily accurate trials. The theorem
[`screen`](MandelbrotArea/RimReturnPlaneFlightScreen.lean) fixes
$x\in\mathbb C$, $r\ge0$, $0<d\le1$, $|x|+r\le1/d$. For **every**
$A>0$ and $\varepsilon>0$ a single trial in $Q$ at tolerance
$\varepsilon$ has, for every $a\in[r,r+d]$, an $l$ satisfying the
preimage test above and
$$
  \big||x_l-x|-a\big|<\varepsilon.
$$
[`Screen.project`](MandelbrotArea/RimReturnPlaneFlightProject.lean)
selects one sequence with the same interval in every free ultralimit.
Since the distance projection is 1-Lipschitz,
[`deep_length`](MandelbrotArea/RimReturnPlaneFlightLength.lean)
gives $\mathcal H^1(Z_*\cap\overline B(x,r+d))\ge d$ in each such limit.

For the countability assertion, fix $A\ge B$ and a size bound on $x_l$.
[`extended_base`](MandelbrotArea/RimReturnPlaneFlightHorizon.lean)
finds a common last time through which a disk of radius proportional to
$|u|^2$ remains clear, covering all these visits before the preimage
test succeeds. [`depth_rank`](MandelbrotArea/RimReturnPlaneFlightDepth.lean)
uses the finite derived-set rank for such disks. A countable union over
integer bounds on size and on $A$ covers the exceptional positions.
[`offset`](MandelbrotArea/RimReturnPlaneFlightOffset.lean) also gives
a uniform gap in the radial distances of those visits before passage
to any limit.

### Why this replaces the inverse-branch test

1. [`short`](MandelbrotArea/RimReturnPlaneFlightUniform.lean) gives
   a radius arbitrarily close to any prescribed radius in
   $[\delta/2,\delta]$ in the `Rings` test. All self-returns through
   time $k$ satisfy the derivative and lift requirements on that circle
   with a uniform positive radius. No avoidance assumption is used.
   [`promote`](MandelbrotArea/RimReturnPlaneFlightLong.lean) therefore
   leaves only times $n>k$ to check if using the inverse-branch criterion.
2. If two normalized inverse branches on a common disk are very close,
   the iterate at the difference of their times is close to the identity
   on a smaller disk. [`separate`](MandelbrotArea/RimReturnPlaneFlightSeparate.lean)
   rules this out for differences at most $k$. Compactness and analytic
   uniqueness then give [finitely many limiting fixed points](MandelbrotArea/RimReturnPlaneFlightFixed.lean)
   in a smaller closed disk. The [contact argument](MandelbrotArea/RimReturnPlaneFlightFinite.lean)
   excludes obstructed points at every radius of an interval.
3. For unrestricted times, a circle around zero clear of all posts
   lets the near-identity estimate propagate around the circle.
   [`hull`](MandelbrotArea/RimReturnPlaneFlightOrigin.lean) excludes this
   by the zero derivative of every positive iterate at zero. A second
   clear interval near the target center supplies the inverse lifts.
   The [same compactness argument](MandelbrotArea/RimReturnPlaneFlightOpen.lean)
   now controls all times.
4. Missing limiting radii give uniform gaps for bounded centers and
   radii by [compactness](MandelbrotArea/RimReturnPlaneFlightOmit.lean).
   [`select`](MandelbrotArea/RimReturnPlaneFlightSelect.lean) requires
   only finitely many resolutions at a time. The estimates from
   [`crosses_via`](MandelbrotArea/RimReturnPlaneExchangeCrossing.lean)
   to [`cluster_via`](MandelbrotArea/RimReturnPlaneExchangeCluster.lean)
   allow a separate starting threshold at each resolution.

## Coverage using connected boundaries

Use `FlightPressure.Chart.Plane.Exchange.Duration` and the same
[interior trials](#what-has-to-be-checked) or bounded-count trials as
above. The slow relative motion and the arbitrarily accurate collisions
are still hypotheses. There are two new choices of geometric test,
each for just one ultrafilter along which the trials occur at every
positive tolerance. Neither test requires an estimate of Hausdorff
dimension or a gap in any given distance projection.

Write $Z$ for the limit of all rescaled posts. Put $P=\mathbb C\setminus D$,
where $x\in D$ if for some $r>0$, eventually
$$
 |x|\ge r,\qquad |x-P_j/P_k|\ge r \quad(0\le j\le k).
$$
Thus $P$ uses only the initial part of the orbit and includes zero.
[`initial_countable`](MandelbrotArea/RimReturnPlaneFlightPassage.lean)
proves that $P$ is countable under the trial hypotheses.

### Two sufficient tests

* **Total disconnectedness.** If every connected subset of $Z$ is
  empty or a singleton,
  [`interior_disconnected` and `disconnected_coverage`](MandelbrotArea/RimReturnPlaneFlightDisconnected.lean)
  prove `Ample c`. In particular, failure of coverage at such trials
  forces a nontrivial connected subset of **every** corresponding $Z$.
  One cannot deduce this criterion just from disconnectedness before
  taking limits.
* **Boundaries around the punctures and infinity.** Choose a nonempty
  connected open $O\subset D\setminus Z$. For each $z\in P$ and each
  $r>0$, find a compact neighborhood of $z$ in $\overline B(z,r)$
  with boundary in $O$. For each $R>0$, find a compact neighborhood of
  $\overline B(0,R)$ with connected boundary in $O$.
  [`interior_shells` and `shells_coverage`](MandelbrotArea/RimReturnPlaneFlightPassage.lean)
  then prove `Ample c`. The [test](MandelbrotArea/RimReturnPlaneFlightShells.lean)
  allows continua away from $P$. Even the small neighborhoods need
  only have their boundaries in the chosen region. No avoidance
  condition is imposed on their interiors.

### How the transfer works

1. Off $Z$, [every compact set](MandelbrotArea/RimReturnPlaneFlightClearance.lean)
   has eventual uniform clearance from all normalized posts, with no
   time cutoff. A compact connected set with zero in its entire hull
   can replace the circle in the exclusion of nearly identical
   iterates. [`flat_exclusion`](MandelbrotArea/RimReturnPlaneFlightEnclosure.lean)
   allows its diameter and clearance to depend on the observation point.
2. In the first test, [`surround`](MandelbrotArea/RimReturnPlaneFlightIslands.lean)
   takes a relatively clopen neighborhood in the closed obstacle.
   A small open neighborhood of this piece has boundary disjoint from
   the obstacle. Filling the outer boundary of the component gives a
   compact neighborhood with connected frontier. A finite number of
   [detours](MandelbrotArea/RimReturnPlaneFlightDetour.lean) connects
   any two outside points while keeping the entire continuum clear.
   The resulting [countability of blocked points off $Z$](MandelbrotArea/RimReturnPlaneFlightCount.lean)
   makes the frontier of the regular set totally disconnected as well.
   [The maximum principle](MandelbrotArea/RimReturnPlaneFlightRemovable.lean)
   extends local boundedness across this frontier in the analytic domain.
3. In the second test, every point in $O$ can be joined inside $O$ to
   the large boundary around zero. [`Region.blocked_finite`](MandelbrotArea/RimReturnPlaneFlightLocal.lean)
   gives local finiteness of the blocked points there. If local
   boundedness held at one point but failed to extend through $O$,
   a whole interval of radii would meet the frontier at blocked points.
   [`Region.propagate`](MandelbrotArea/RimReturnPlaneFlightRegion.lean)
   rules this out. For $x\in D$, start with a large surrounding
   neighborhood. Remove finitely many small neighborhoods covering
   the punctures inside it, chosen to avoid $x$. All remaining
   boundaries are in $O$, so the maximum principle covers $x$.
4. A further rescaling used to test the analytic estimate must
   preserve these hypotheses. [`Near`](MandelbrotArea/RimReturnPlaneFlightTrace.lean)
   keeps the new full limiting set inside $Z$.
   [`InitialNear`](MandelbrotArea/RimReturnPlaneFlightInitialLimit.lean)
   keeps the new analytic domain at least as large as $D$. A single
   point of $O$ is kept in a fixed window before normalization.
   [`Shells.access`](MandelbrotArea/RimReturnPlaneFlightWindows.lean)
   then supplies the estimates for the collision argument.

The remaining dynamical task is to produce the trials with a suitable
limiting orbit, or prove coverage also in their absence. The geometry
is a condition on the **full** limiting orbit, including arbitrarily
late visits. The countability of $P$ alone does not establish either test.

## Coverage using separate regions

Write $D$ for the analytic domain left by the limiting normalized
prefix, $P=D^c$ for its countable exceptional set (including zero), and
$Z$ for the limit using the **full** orbit. Use the same ultrafilter
for these limits and the visits in the [collision test](MandelbrotArea/RimReturnPlaneFlightPass.lean).
A [region](MandelbrotArea/RimReturnPlaneFlightLocal.lean) is an open
connected subset of $D\setminus Z$ containing a compact connected set
whose entire hull contains zero. In particular, an enclosing circle
suffices for the hull condition.

Let $F$ be the closed set left after deleting **all** such regions.
The regions need not intersect one another. Each of the following
geometry tests suffices for coverage with arbitrarily fine trials.

* [Compact part](MandelbrotArea/RimReturnPlaneFlightRegions.lean).
  For some compact $S\subset D$, the set $F\setminus S$ is totally
  disconnected. Even continua of $Z$ can lie in $S$.
* [Local form](MandelbrotArea/RimReturnPlaneFlightLoose.lean).
  At each point of $P$, and at every point of sufficiently large
  modulus, there is an open neighborhood $V$ on which $F\cap V$
  is totally disconnected. There is no common lower bound on the
  neighborhood sizes. These are the hypotheses of `ends_coverage`
  for trials and `interior_ends` for interior trials.

The [compact window lemma](MandelbrotArea/RimReturnPlaneFlightUncovered.lean)
gives a single normalization window containing $S$ eventually. If a
region meets the frontier of local boundedness of the normalized
test maps, openness makes the region meet the set of local boundedness
itself. Propagation through that particular region then excludes the
frontier point. Thus the entire frontier lies in $F\setminus S$.
[Extension](MandelbrotArea/RimReturnPlaneFlightRemovable.lean) and
the obstruction to a bounded normalization prove coverage.

For the local form take $S$ to be the complement of the union of
all admissible $V$. This is compact and avoids $P$. To separate two
different points of $F\setminus S$, intersect $F$ with a small closed
ball in one such $V$ around the first point. This compact totally
disconnected set admits a smaller neighborhood with frontier disjoint
from it, missing the second point. Any connected subset of $F\setminus S$
through both points would have to meet the frontier.

The local form still requires information about arbitrarily late
visits. Neither this geometry nor the existence of slow collisions
is proved for general infinitely renormalizable parameters.

## Delay before a new orbit position

At a shielded time $k$ write $r=|P_k|$, $x_n=P_n/P_k$ and
$E_i=|D_{i+1}|$. Fix $B,T\ge1$ and $\eta>0$. A revisit means
$$
 i<j\le k,\qquad E_i\ge\eta,\qquad
 |x_i|,|x_j|\le T,\qquad |x_j-x_i|\le\varepsilon .
$$
There is no separation from earlier visits, no time margin at $i$ or
$j$, and no derivative test at $j$. The argument uses `InfiniteReturns`
and $B$-shielding. It makes no assumption about coverage.

* [`Revisit.subsequent` and `subsequent_count`](MandelbrotArea/RimReturnPlaneDuoSubsequent.lean)
  give a fixed neighborhood of $x_i$ in which **all later** visits
  through $k$ have a derivative floor and a uniform count bound.
  For a source disk of radius $R=r^2/A$, the comparison
  $R|D_i|\le32|P_i-P_n|+8R|D_n|$ and $r\le A|P_n|$
  give $E_n\ge\eta/(16TA)$ when $|x_n-x_i|\le\eta/(128TA)$.
* [`relative_shift`](MandelbrotArea/RimReturnPlaneDuoShadow.lean)
  applies Koebe's theorem at the strong visit. For $p=j-i$,
  [`repeat_gap` and `shifted`](MandelbrotArea/RimReturnPlaneDuoAdvance.lean)
  control $x_{n+mp}$ relative to $x_n$, $i\le n\le k$, as long
  as a fixed exponential factor times $\varepsilon$ is small.
  The shifted index may exceed $k$.
* The [spacing theorem](MandelbrotArea/RimReturnPlaneDuoSpacing.lean)
  then yields $k<i+Np$ for some uniform integer $N$ at sufficiently
  small tolerance. Otherwise $N$ repetitions would all fit inside
  the neighborhood, exceeding the count bound.

Consequently [`Revisit.horizon`](MandelbrotArea/RimReturnPlaneDuoHorizon.lean)
gives $L>1$ such that, whenever $m\in\mathbb N$ and
$0<L^{m+1}\varepsilon\le1$,
$$
  n\le k+m(k+1-i)\quad\Longrightarrow\quad
  \exists w\le k,\quad |x_n-x_w|\le L^{m+1}\varepsilon |x_n|.
$$
For every [interior trial](MandelbrotArea/RimReturnPlaneDuoTrial.lean)
one may replace the time bound by $n\le k+m(k+1)$ with a different
constant depending also on the interior fraction. The marked strong
visit can occur on either side of a close pair. The earlier local
count theorem supplies a strong earlier visit if the mark is the
second one.

[`Revisit.extend`](MandelbrotArea/RimReturnPlaneDuoDomain.lean)
proves equality of the two limiting analytic domains whenever
$L^{m+1}\varepsilon\to0$. In particular the extra posts still have
only the original countable set of possible limiting positions.
For example one can take tolerances $L^{-2m-2}$ with $m\to\infty$.
The proof uses no bound on parameter velocities. It does not give
such a bound or control the full orbit after these growing intervals.
The coverage criteria requiring slow motion and information on the
full limiting orbit remain conditional.

## Instability at a single strong revisit

Let $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$, $r=|P_k|$, $x_i=P_i/P_k$.
For `InfiniteReturns c` and a $B$-shielded $k$, suppose
$$
 i<j\le k,\quad |D_{i+1}|\ge\eta>0,\quad
 |x_i|,|x_j|\le T,\qquad |x_j-x_i|\le\varepsilon .
$$
Write $p=j-i$. The first three results use only these dynamical conditions,
with $B,T\ge1$. There is no separation, time margin, velocity or
full-orbit geometry assumption.

### The disk before the first loss of injectivity

* For a source disk of radius $r^2/A$ and $0<t<1$,
  [`Revisit.monotone`](MandelbrotArea/RimReturnPlaneDuoSlope.lean) gives
  $$
    \varepsilon\le t^2\eta/(8TA)
    \quad\Longrightarrow\quad |D_j|\ge(1-t)^3|D_i|.
  $$
  The return is univalent on the Koebe disk at $P_i$ of radius
  $r^2|D_i|/(4A)$. If its central derivative had smaller modulus,
  [the growth theorem](MandelbrotArea/RimReturnPlaneDuoShrink.lean)
  would give a strictly trapped disk of relative radius $t$.
* There is an $L>1$ depending only on $B,T,\eta$ such that
  $L^{m+1}\varepsilon\le1$ implies injectivity through time
  $k+mp$ on $B(c,r^2/L^{m+1})$. Every iterate through this time
  misses zero there. One [lift](MandelbrotArea/RimReturnPlaneDuoLift.lean)
  moves the whole smaller disk backwards by one lag. Iteration
  [extends the tower](MandelbrotArea/RimReturnPlaneDuoClear.lean).
  [`longer`](MandelbrotArea/RimReturnPlaneDuoLonger.lean) replaces
  $p$ by $k+1-i$ for positive tolerance, using the spacing estimate.
  For an [interior trial](MandelbrotArea/RimReturnPlaneDuoBeyond.lean)
  one can use $k+1$, allowing $L$ to depend on its time margin.
* Conversely, for each fixed $A'\ge B$ there are $N$ and $d>0$
  such that $0<\varepsilon\le d$ forces
  $$
    k<q\le k+Np,\qquad f_c^q(z)=0,\qquad A'|z-c|<r^2
  $$
  for some $q,z$. If the disk stayed clear, one could
  [renormalize the same pair](MandelbrotArea/RimReturnPlaneDuoRetarget.lean)
  at $k+Np$ because $|P_{k+Np}|\le 2r$. The spacing bound at
  this later time gives a contradiction.
  See [`forced_depth`](MandelbrotArea/RimReturnPlaneDuoForced.lean).
  The constants need not be uniform as $A'$ increases.

### Dynamics seen at the first visit

For a fixed parameter and sequences with $\varepsilon\to0$ along
an ultrafilter, the centered maps
$$
 G_k(w)=\frac{f_c^p(P_i+P_k w)-P_i}{P_k}
$$
[converge locally uniformly](MandelbrotArea/RimReturnPlaneDuoAnalytic.lean)
on some disk at zero to a univalent analytic map $G$ with
$G(0)=0$ and $|G'(0)|\ge1$. Here the indices $i,j,k$ vary together.
The derivatives at zero converge as well.

Crucially $G$ is **unstable**. There is a fixed $\rho>0$ such that
arbitrarily close to zero some point eventually leaves $B(0,\rho)$.
Indeed the precritical point above starts close to zero in this chart.
Subtracting lags from $q$ until it falls in $[i,k]$ shows that one of
the first $N$ images must leave the small Koebe disk. Otherwise the
point would lift to an earlier zero in the original source disk.
[The bound on $N$](MandelbrotArea/RimReturnPlaneDuoUnstable.lean)
for each starting radius lets the [instability pass to the limit](MandelbrotArea/RimReturnPlaneDuoUnstableLimit.lean).
Thus [an analytic conjugacy to any rotation](MandelbrotArea/RimReturnPlaneDuoLinearization.lean)
is impossible. The neutral case without such a conjugacy is still open.

### Where new limiting positions must occur

Use the prefix domain $D$ and full post limit $Z$ of the preceding
sections. The [`Fine` hypothesis](MandelbrotArea/RimReturnPlaneDuoDepth.lean)
requires arbitrarily close strong revisits along the filter. Every
bounded visit at any fixed precritical depth is then
[within $O(\varepsilon)$ of the prefix in relative distance](MandelbrotArea/RimReturnPlaneDuoShallow.lean).
In particular `deepLimit` is exactly $Z\cap D$. For each $z\in D$
there is one neighborhood that works at every fixed depth. The
threshold for the return sequence can depend on the depth.

With arbitrarily fine interior trials, Lean finds a nonzero collision
point $x$ isolated among the excluded prefix positions. There are
$C>1$ and $d_0>0$ such that
$$
  0<d\le d_0\quad\Longrightarrow\quad
  \exists z\in Z\cap D,\qquad d\le|z-x|\le Cd .
$$
Indeed [recurrence](MandelbrotArea/RimReturnPlaneDuoEscape.lean) forces
the orbit $x_{i+mp}$ out of a fixed neighborhood, and the
[first departure](MandelbrotArea/RimReturnPlaneDuoAnnulus.lean)
at each smaller radius has bounded overshoot. The bounded prefix
count near an interior visit [isolates the limiting prefix point](MandelbrotArea/RimReturnPlaneDuoIsolation.lean).
The resulting [deep set cannot be closed](MandelbrotArea/RimReturnPlaneDuoDeep.lean).
The same $G$ preserves both $Z$ and $Z\cap D$ locally in the sense
that $z\mapsto x+G(z-x)$ sends sufficiently near points back into the
respective set. See [`Focused.limit`](MandelbrotArea/RimReturnPlaneDuoLocal.lean)
and [`interior_action`](MandelbrotArea/RimReturnPlaneDuoInterior.lean).

These conclusions do not supply the required collisions at every
infinitely renormalizable parameter. Accumulation on all these scales
also does not decide total disconnectedness of the limiting orbit.

## A single expanding collision controls all isolated positions

Keep the same $P_i,D_i,x_i$ and fix an ultrafilter along shielded indices $k$.
Write $D$ for the open set avoiding zero and all limiting positions through
time $k$, and $Z$ for the limiting **full** postcritical orbit. Let $E$ be
the part of the plane outside every connected open region in $D\setminus Z$
containing a compact connected set whose solid hull contains zero.

The [geometric test](MandelbrotArea/RimReturnPlaneReachGeometry.lean)
requires local total disconnectedness of $E$ at the accumulation points
of $D^c$ and outside some disk. It places no further condition around
individual isolated points of $D^c$. In particular $Z$ may accumulate
there in connected sets.

Assume `InfiniteReturns c` and arbitrarily fine
[slow collisions](MandelbrotArea/RimReturnPlaneFlightPass.lean)
(`Trial`) along the ultrafilter. Suppose there is a pair of indices
$i<j\le k$ varying along it with $x_i,x_j\to x$,
$|D_{i+1}|\ge\eta>0$ and $x$ isolated in $D^c$. Then
[`collision_coverage`](MandelbrotArea/RimReturnPlaneReachCoverage.lean) gives
$$
  |D_j/D_i|\not\to 1 \quad\Longrightarrow\quad
  \text{the coverage estimate holds.}
$$
This pair can be chosen independently of the slow collisions.

### Why expansion at one point suffices

1. If coverage fails, [`necessary`](MandelbrotArea/RimReturnPlaneReachNecessary.lean)
   supplies for every compact $S\subset D$ an open $W\supset S$ with
   [frontier](MandelbrotArea/RimReturnPlaneReachWall.lean) contained in $E$
   and meeting $D$. A frontier point in $D$ cannot have a neighborhood
   whose points all [reach](MandelbrotArea/RimReturnPlaneReachHit.lean) one
   compact subset of $W$ by time $k$ in the scaled dynamics. The entry
   time may vary with the point. The construction keeps the original
   ultrafilter, so the limiting orbit and collision data are unchanged.
2. The limiting lag map $G$ at $x$ has
   [derivative](MandelbrotArea/RimReturnPlaneReachDerivative.lean)
   $G'(0)=\lim D_j/D_i$ of modulus at least one, hence greater than one
   here. Put a small closed annulus around $x$ in $S$. An outermost
   point $z$ of $W^c$ inside it, if distinct from $x$, would be on
   the frontier in $D$. Then $x+G(z-x)$ also lies outside $W$, by
   [the entry restriction](MandelbrotArea/RimReturnPlaneReachLag.lean).
   Choosing the inner radius sufficiently small keeps this image in the
   outer disk, contradicting maximality. Thus a
   [punctured disk](MandelbrotArea/RimReturnPlaneReachRepelling.lean) lies in $W$.
3. Every prefix position has [a representative through time $j$](MandelbrotArea/RimReturnPlaneReachFold.lean)
   with vanishing relative error. For a different nonzero isolated
   position $y$, choose such an [earlier visit](MandelbrotArea/RimReturnPlaneReachOrder.lean)
   tending to $y$. Uniform distortion transfers a small punctured
   neighborhood to the one at $x$, with compact targets chosen locally.
   At zero [use the critical step](MandelbrotArea/RimReturnPlaneReachOrigin.lean)
   followed by $i$ iterates. The frontier restriction again gives
   [punctured disks at all isolated positions](MandelbrotArea/RimReturnPlaneReachAll.lean).
4. [Compactness](MandelbrotArea/RimReturnPlaneReachThin.lean) combines
   the required starting sets into a single compact $S$ on the part
   where $E$ may fail local total disconnectedness. The whole frontier
   would now be totally disconnected, contradicting its maximum principle.

With `InteriorTrial` in place of `Trial`, failure of coverage under the
geometric test [forces an unstable neutral germ](MandelbrotArea/RimReturnPlaneReachCoverage.lean)
at a nonzero isolated prefix point. [Every qualifying pair](MandelbrotArea/RimReturnPlaneReachNeutral.lean)
at any isolated point then has a derivative ratio converging to a
complex number of modulus one. Existence of slow collisions, the two
remaining geometric tests and the neutral case are unresolved in general.

## Removing the multiplier condition

For a fixed ultrafilter and a parameter satisfying `InfiniteReturns c`,
[`Polar.coverage`](MandelbrotArea/RimReturnPlanePolarCoverage.lean)
proves coverage from just the following hypotheses.

* There are arbitrarily fine [`Trial`](MandelbrotArea/RimReturnPlaneFlightPass.lean)
  collisions along the ultrafilter, with fixed shielding constant,
  size bound, positive cluster radius and finite visit bound.
  One can also supply `InteriorTrial`
  with its own constants, using `Polar.interior_coverage`.
* For the same limiting prefix and full orbit,
  [`Accumulation`](MandelbrotArea/RimReturnPlaneReachGeometry.lean)
  holds. This checks local total disconnectedness of the uncovered
  set near nonisolated excluded positions and outside a sufficiently
  large disk.

The preceding test on $D_j/D_i$ has disappeared. In particular a neutral
return, even with no analytic linearization, causes no extra condition.
Neither statement supplies the collisions or the two geometric conditions
for a general infinitely renormalizable parameter.

### Why colliding poles are harmless at isolated positions

The earlier transfer estimate admitted arbitrary analytic fields on the
test windows. For the actual parameter calculation, it suffices to estimate
a smaller class. In a closed disk $\overline B(x,r)$ take the distinct
normalized prefix points in the disk and include zero. Denote this finite
set by $A$ and write
$$Q(z)=\prod_{p\in A}(z-p)^2.$$
The two [corrected fields](MandelbrotArea/RimReturnPlanePolarFields.lean)
used in the velocity calculation have principal parts of order at most
two. Their difference, including the multiple chosen to cancel the
parameter term, therefore admits an analytic extension after multiplication
by $Q$. The equality with the transfer field is needed only on the
expanding windows. It survives normalization by a scalar.

Suppose $|H|\le1$ on the boundary circle, the circle avoids $A$,
and there are at most $N$ prefix visits in the disk. At an interior
point $z$ of the disk satisfying the window test with constant $M$,
each $|z-p|\ge 1/M$. For any $w$ on the boundary,
$$
 |w-p|\le |z-p|+2r\le(1+2rM)|z-p|.
$$
The [maximum principle applied to $QH$](MandelbrotArea/RimReturnPlanePolarMaximum.lean)
gives $|H(z)|\le (1+2rM)^{2(N+1)}$. No lower bound on
the distance between poles appears.

At an isolated excluded position, [bounded local counts](MandelbrotArea/RimReturnPlaneDuoIsolated.lean)
are automatic. Putting [one small circle](MandelbrotArea/RimReturnPlanePolarIsolated.lean)
in the initial compact set now makes the whole punctured disk regular.
[Compactness](MandelbrotArea/RimReturnPlanePolarExclude.lean) handles all
such disks in the part where the geometry test is absent. This contradicts
the [obstruction from a failed estimate](MandelbrotArea/RimReturnPlanePolarObstruction.lean).
The resulting [uniform bound](MandelbrotArea/RimReturnPlanePolarEstimate.lean)
on each fixed window gives a positive [velocity gap](MandelbrotArea/RimReturnPlanePolarCollision.lean)
for a separated first pair. [Induction on the visit count](MandelbrotArea/RimReturnPlanePolarCluster.lean)
gives the contradiction to a slow trial.

## Beyond every fixed multiple of the original time

Write $P_n=f_c^n(c)$, $x_n=P_n/P_k$, and $D$ for the open set excluding
zero and the limiting positions through $k$. Write $Z$ for the full
postcritical limit and $E$ for the uncovered set from the geometric
test above. Limits use a fixed ultrafilter as $|P_k|\to 0$.

### What can be removed from the geometric test

Start with any compact $S\subset D$. In one round add all points of $D$
with a neighborhood whose points all land in a fixed compact subset of
the current set by time $k$ in rescaled coordinates. The compact target
may depend on the neighborhood, and the time may depend on the point.
[Take the union](MandelbrotArea/RimReturnPlaneDeliverySpread.lean) over
all finite rounds. Under the slow collision hypothesis `Trial`,
`Delivery.coverage` proves coverage if what is left of $E$ is locally
totally disconnected near the nonisolated positions of $D^c$ and
outside some disk.

For [interior trials](MandelbrotArea/RimReturnPlaneFlightPass.lean),
one can remove a longer segment **before the first round**. Given a cutoff
$\tau$, put
$$Z_\tau=\{y:\text{ for every }\epsilon>0,\text{ eventually some }
       n\le\tau\text{ has }|x_n-y|\le\epsilon\}.$$
[`Delivery.interior_coverage`](MandelbrotArea/RimReturnPlaneDeliveryCoverage.lean)
has the following sufficient condition. Around each nonzero isolated
$x\in D^c$, choose a positive radius. Consider cutoffs satisfying
$\tau/(k+1)\to\infty$ for which $x_\tau$ converges to a point of $D$
inside that radius. For each such cutoff, require the preceding test
with initial set $S\cup(Z_\tau\cap D)$ for some compact $S\subset D$.
Both the compact set and the tested neighborhoods may vary with the cutoff.

### Why there is a new point to remove

If coverage fails, the [obstruction](MandelbrotArea/RimReturnPlaneDeliveryInterior.lean)
selects a common isolated $x$, indices $i<j\le k$ with $x_i,x_j\to x$,
and a fixed $\alpha>0$. For every radius there is a cutoff as above.
All the segments $Z_\tau$ lie in the limiting [images of one disk](MandelbrotArea/RimReturnPlaneDeliveryTube.lean)
$$\bigcup_{n=0}^{j} f_c^n(B(c,\alpha |P_k|^2))/P_k.$$
The limit of the departing positions belongs to $Z_\tau\cap D$, so
these segments differ from the limiting original prefix.

* [First departure](MandelbrotArea/RimReturnPlaneDeliveryDepart.lean)
  samples the orbit at $i+m(j-i)$. The first $m$ leaving a small fixed
  disk tends to infinity. Every phase up to and including departure
  [lifts](MandelbrotArea/RimReturnPlaneDeliveryTrack.lean) from the
  original critical-value disk. The time margin and lag spacing give
  [divergence relative to the whole prefix](MandelbrotArea/RimReturnPlaneDeliveryLong.lean).
  The exit overshoot is controlled. [Compactness and isolation](MandelbrotArea/RimReturnPlaneDeliveryHit.lean)
  give a limiting endpoint outside the prefix, arbitrarily close to $x$.
* A single circle around $x$ in the initial compact set controls the
  clear part of the limiting images. The [landing argument](MandelbrotArea/RimReturnPlaneDeliveryRoute.lean)
  needs a derivative lower bound only at its destination $j$.
  [One circle](MandelbrotArea/RimReturnPlaneDeliveryOne.lean) also gives
  simultaneous punctured neighborhoods at every isolated excluded point.
* Regularity [pulls back](MandelbrotArea/RimReturnPlaneDeliveryPull.lean)
  under a full round of landings. On disks with inverse branches, an
  [avoiding return](MandelbrotArea/RimReturnPlaneDeliveryAvoid.lean)
  would allow repeated inverse pulls contradicting the uniform landing
  time. The [mass estimate](MandelbrotArea/RimReturnPlaneDeliveryMass.lean)
  uses the enlarged target and one transfer error. Exceptional contacts
  have only finitely many distances locally, so the maximum principle
  completes the pullback.

This leaves the existence of slow trials and the geometry of the residual
set open for general infinitely renormalizable parameters. Control up to
the first departure does not imply control of the whole forward orbit.

## Recurrent paths and matching return times

Let $u=P_k=f_c^k(c)$ and use $D$ and $E$ from the preceding test.
The following results concern possible failure of coverage. The slow
trials and the residual geometric conditions remain hypotheses.

### Eliminating paths with bounded visit counts

Fix a compact target $K$ inside the open set of regularity, and a closed
observation disk $B$ in physical coordinates. If no orbit visits $B$
at $N+1$ strictly increasing times before encountering $uK$ (allowing
the last visit to coincide with entry), then
$$
  \int_B |F| \le N\left(\int_{uK}|F|+X\right)
$$
for a tested field with transfer error $X$, with both sets inside
$B(0,4)$. The [estimate](MandelbrotArea/RimReturnPlaneSurvivorMass.lean)
applies the first-return inequality repeatedly, removing the target at
each step. There is no restriction on elapsed time. The submean
inequality gives [local boundedness](MandelbrotArea/RimReturnPlaneSurvivorLive.lean)
after rescaling.

Consequently [`Survivor.coverage`](MandelbrotArea/RimReturnPlaneSurvivorCoverage.lean)
permits the following deletions before testing $E$ near nonisolated
points of $D^c$ and at infinity.

1. Start with any compact subset of $D$ and add all finite chains of
   uniform landings as above. Call the resulting set $O$.
2. Add points of $D$ at which arbitrarily many visits in every
   neighborhood while avoiding each compact target in $O$ are impossible.
   The precise quantifiers use the same ultrafilter as the trials.
3. Add all finite landing chains to the enlarged set.

For interior trials the [stronger test](MandelbrotArea/RimReturnPlaneSurvivorCoverage.lean)
also includes the limiting tube in $O$ where it meets $D$, and restricts
the paths under consideration. Under failure,
[`interior_obstruction`](MandelbrotArea/RimReturnPlaneSurvivorInterior.lean)
selects one tube size $\alpha>0$ and one endpoint sequence for **all**
compact seeds. The paths must stay outside the finite tube and satisfy
$|f_c^a(z)|\ge\sqrt\alpha |u|$ at every intervening time, including both
endpoints. Indeed the only exit from the tube passes through a
[fixed compact annulus](MandelbrotArea/RimReturnPlaneSurvivorGate.lean)
around the limiting collision. A point closer than $\sqrt\alpha |u|$
to zero enters the tube on its very next iterate. One additional return
gives the bound through the [last observed visit](MandelbrotArea/RimReturnPlaneSurvivorAvoid.lean).

### An inverse radius independent of duration

Assume only arbitrarily close shielded revisits with fixed size and
first derivative bounds, as in `Duo.Fine`. At any $o\in D$ there is
$r>0$ with the following property. Fix any $a>0$ and integer $N\ge0$.
At sufficiently fine resolutions, consider any positive $n$ and any $z$
such that $y=f_c^n(z)$ lies within $R=|u|r$ of $uo$, with
$|f_c^i(z)|\ge a|u|$ for $i<n$.

* Form a graph on the times $i<n$ with $P_i\in B(y,1024R)$.
  Join two vertices when, for their positive difference $d$, either
  $f_c^{n-d}(z)$ or $f_c^d(y)$ lies in that same ball.
* If every nonempty induced subgraph has a vertex of degree at most $N$,
  [`sparse_inverse`](MandelbrotArea/RimReturnPlaneSurvivorSparse.lean)
  provides an inverse branch of $f_c^n$ throughout $B(y,250R)$
  taking $y$ to $z$. The number of vertices can be arbitrarily large.

The proof follows inverse charts centered at the actual endpoint.
A critical visit near $o$ comes after a preimage of zero arbitrarily
close to $c$ at scale $|u|^2$. This preimage is
[omitted](MandelbrotArea/RimReturnPlaneSurvivorRim.lean) by the
corresponding chart. Distortion pushes each cut arbitrarily close to
the rim. [Coloring](MandelbrotArea/RimReturnPlaneSurvivorMatches.lean)
with $N+1$ colors gives [separate packing estimates](MandelbrotArea/RimReturnPlaneSurvivorColor.lean)
within the color classes. The total cost leaves derivative at least
$1000R$ at the origin, so the quarter theorem gives the asserted radius.

### What failure would require

At each point of the regularity frontier in $D$, the
[return dichotomy](MandelbrotArea/RimReturnPlaneSurvivorDichotomy.lean)
supplies arbitrarily close returns avoiding the prescribed compact
target, the tube and the central disk before the endpoint. Either a
branch of the stated size exists with forward derivative below $10^{20}$,
or no such branch exists and some nonempty induced subgraph has minimum
degree greater than $N$. Its earliest vertex alone gives more than $N$
distinct matching lags. This holds for each fixed $N$ eventually, with
the same radius $r$. It does not exclude either alternative.

## A partition test on one orbit

Fix an infinitely renormalizable parameter $c$. Write $f_a(w)=w^2+a$,
$P_i(a)=f_a^i(a)$ and $D_i(a)=(f_a^i)'(a)$, where the prime on
$f_a^i$ differentiates in the dynamical variable. Evaluate at $c$
unless indicated. The [three primitives](MandelbrotArea/SurgeryYoungOrbit.lean)
satisfy the following [spatial and mixed identities](MandelbrotArea/SurgeryYoungJets.lean)
and [parameter identity](MandelbrotArea/SurgeryYoungCurvature.lean).
$$
 \begin{aligned}
 X_i &= \sum_{l<i}D_l^2/D_{l+1}=(f_c^i)''(c)/(2D_i),\\
 Y_i &= \sum_{l<i}2D_l P'_l/D_{l+1}=D'_i(c)/D_i,\\
 Z_i &= \sum_{l<i}(P'_l)^2/D_{l+1}=P_i''(c)/(2D_i).
 \end{aligned}
$$

### Which times and scales are available

There is an absolute $B\ge1$ giving arbitrarily large
[low times](MandelbrotArea/CubicRecord.lean) $n+1$, meaning
$|D_{n+1}|\le B|D_i|$ for all $i\le n+1$.
Write $d_n$ for the distance to the nearest center of period at
most $n+1$. At each low time take
$$
 0<R\le |P_n|/|D_n|,\qquad L=\min(2d_n,4|P_n|/|P'_n|),
$$
using $L=2d_n$ when $P'_n=0$. These scales are
[always available](MandelbrotArea/SurgeryYoungTarget.lean).
The more general target in that file allows a bound on one derivative
ratio in place of the entire low-time condition.

### What remains to be bounded

For an interval $[i,j]\subseteq[0,n]$ use $\Delta X=X_j-X_i$ and set
$$
 J(i,j)=2R|\Delta X|+L|\Delta Y|,\qquad
 Q(i,j)=L^2|\Delta Z|/R.
$$
Use $V_p(J)=\sup\sum_l J(i_l,i_{l+1})^p$ over all nondecreasing
[partitions](MandelbrotArea/SurgeryYoungPartition.lean) in this interval of
times $0,\ldots,n$. Fix $0<p<2$ and $A\ge0$.
There is $\varepsilon>0$ depending only on $p,A,B$ such that
[coverage follows](MandelbrotArea/SurgeryYoungEndpoint.lean)
if arbitrarily late low times admit scales as above satisfying
$$
 V_p(J), V_p(Q)\le A,\qquad
 \max_{i\le n}\frac{L^2|P_i''(c)|}{R|D_i|}\le\varepsilon .
$$
Both variations may stay bounded away from zero.
The proof [interpolates](MandelbrotArea/SurgeryYoungInterpolation.lean)
to a slightly larger exponent still below two. The alternative
[direct test](MandelbrotArea/SurgeryYoungTest.lean) uses
$V_p(J)\le A$ and small $V_p(Q)$.
There is no shielding hypothesis. Verifying one of these tests
often enough for every such $c$ remains open.

### Why signed interval sums suffice

Take $|a-c|\le L$, $t=a-c$ and a starting point $w$. Put
$$
 U_i=\frac{f_a^i(w)-P_i-tP'_i}{R D_i},\qquad
 H_i(z)=R X_i z^2+t Y_i z+t^2 Z_i/R .
$$
Then [exactly](MandelbrotArea/SurgeryYoungMotion.lean)
$U_{i+1}=U_i+H_{i+1}(U_i)-H_i(U_i)$.
A [common increasing function](MandelbrotArea/SurgeryYoungPower.lean)
of time controls the interval increments by its $1/p$ power.
[Split](MandelbrotArea/SurgeryYoungClock.lean) an interval around
the step crossing its midpoint in this time scale. The two outer pieces
contribute a factor $2(1/2)^{2/p}<1$ in the
[quadratic remainder estimate](MandelbrotArea/SurgeryYoungSew.lean).
Iteration gives [uniform control](MandelbrotArea/SurgeryYoungUniform.lean)
independent of $n$.

In particular $|U_i|\le\rho\le1/8$ for $w=a$.
[Sufficiently small perturbations at any intermediate time](MandelbrotArea/SurgeryYoungTube.lean)
stay bounded by one. Cauchy's estimate in the phase variable
[controls all actual derivative tails](MandelbrotArea/SurgeryYoungTerminal.lean).
At the velocity scale a [critical root](MandelbrotArea/SurgeryYoungTrigger.lean)
is forced in the half disk. Otherwise use the
[nearest center](MandelbrotArea/SurgeryYoungNearest.lean), of period $m$,
and the tail starting at $(n+1)\bmod m$. The resulting
[coverage theorem](MandelbrotArea/SurgeryYoungCoverage.lean) also gives
a necessary obstruction on arbitrarily late low times if coverage fails.

## A coverage test from approximate orbits on a circle

Write $P_i(c)=f_c^i(c)$, $f_c(z)=z^2+c$. Fix $B\ge1$.
Let $c$ be **any** parameter without an attracting cycle.
The [affine test](MandelbrotArea/SurgeryShadowAffine.lean) uses the
following quantities computed from $P_i(c),P_i'(c)$.

Choose $n$ with $P_n'(c)\ne0$, set $R=4|P_n(c)|/|P_n'(c)|$ and
take $a$ on $|a-c|=R$. For some $d\ne0$, allowed to depend on $a$, form
$$
 \begin{aligned}
 X_i&=P_i(c)+(a-c)P_i'(c),& D_0&=d,& D_{i+1}&=2X_iD_i,\\
 G_i&=D_i^2/D_{i+1},& E_i&=(a-c)^2P_i'(c)^2/D_{i+1} &&(i<n).
 \end{aligned}
$$
Here $D_i$ is the scaled product **along the approximation**.
Require $D_i\ne0$ through $n$ and
$$
 \begin{aligned}
 \max_{j\le n}\left|\sum_{i<j}G_i\right|&\le1,&
 \sum_{i<n}|G_i|^2&\le1,& \sum_{i<n}|E_i|&\le 1/1024,\\
 |D_n|&\le64|P_n(c)|,&
 192|P_n(c)|\,|D_n|&\le B|d|.
 \end{aligned}
$$
If the test holds on the whole circle, some $a_0$ with
$|a_0-c|\le R/2$ satisfies $P_n(a_0)=0$. Its component has
score at most $(2B)^2$. Unbounded such $n$ imply coverage.
The test uses no shielding, center distance, or absolute sum of the
reciprocals of the actual orbit derivatives.

### Allowing other approximations and earlier marks

For each $a$ on the circle take arbitrary $X_i$ with the same product
recursion. Replace the numerator of $E_i$ by $X_i^2+a-X_{i+1}$ and
require $|a-X_0|\le |d|/1024$. Keep the nonvanishing condition and
the three sum bounds. Pick a common $l<n$ and unit complex number $v$.
The [general test](MandelbrotArea/SurgeryShadowAim.lean) replaces both
terminal inequalities by
$$
 \begin{aligned}
 \operatorname{Re}\left(Rv\,\frac{X_l-P_l(c)}{a-c}\right)
     &\ge 3|P_l(c)|+|D_l|/64,\\
 16|D_n| &\le B^{\lfloor n/p\rfloor}|D_{n\bmod p}|
       \qquad(p\mid l+1).
 \end{aligned}
$$
It [gives a component](MandelbrotArea/SurgeryShadowCoverage.lean) with
the same distance and score bounds. The actual period divides $l+1$.
There is no analytic dependence on $a$ required of the comparison data.
At $l=n$ the [last-step version](MandelbrotArea/SurgeryShadowLast.lean)
uses $32(|X_n|+|D_n|/64)|D_n|\le B|d|$ in place of all the divisor tests.

### Why a boundary test works

For $Z_i=(P_i(a)-X_i)/D_i$ the exact recurrence is
$Z_{i+1}=Z_i+G_i Z_i^2+E_i$. Set $b_i=\sum_{j<i}G_j$.
The [change of variable](MandelbrotArea/SurgeryShadowIdentity.lean)
$Z_i/(1+b_i Z_i)$ leaves the numerator
$E_i(1-G_i Z_i)-G_i^2 Z_i^3$ in the difference. This gives
[$|Z_i|\le1/64$](MandelbrotArea/SurgeryShadowFlow.lean).
Perturbing the starting point at any time $j$ and applying Cauchy's
estimate gives
[$|T_{n,j}(a)|\,|D_j|\le16|D_n|$](MandelbrotArea/SurgeryShadowDerivative.lean)
for the [actual derivative tails](#an-alternative-using-whole-dynamical-derivative-tails).

The [projection estimate](MandelbrotArea/SurgeryShadowRoot.lean)
extends to the disk by applying the maximum principle to the exponential
of the negative divided difference. Comparison on the half-radius
circle yields the critical root. At the actual period $p$, only the
tail starting at $n\bmod p$ is needed to
[bound the score](MandelbrotArea/SurgeryShadowWindow.lean).
No fixed component can [account for unbounded times](MandelbrotArea/SurgeryShadowDistinct.lean).
The unresolved step is to obtain these bounds at arbitrarily late
times for every infinitely renormalizable parameter.

## A distribution on the failed interval

Use the [same hypotheses and notation](#a-common-starting-time-for-every-endpoint)
as in the preceding return test, with $R=64r^2/\theta$.
Failure of coverage gives a [probability distribution](MandelbrotArea/RimReturnPlaneLoadBuild.lean)
$\mu$ on some $[i,j)$ with
$$
 N(m+1)\le i<j\le n-N(m+1),\qquad
 |\sigma_l|\ge\theta W_n\quad(i\le l<j).
$$
For **all** $i\le k<t$, including $t>n$, injectivity of
$f_c^{t-k}$ on $B(P_k,s|D_k|)$ implies
$$
 s\mu[k,t)\le 2R.
$$
In particular $\mu\{k\}|P_k|\le 2R|D_k|$. For every $b\ge t$
[some](MandelbrotArea/RimReturnPlaneLoadFuture.lean) $a<b-k$ satisfies
$\mu[k,t)|P_a-P_b|\le 8R|D_b|$.

### A large derivative or many ordered contacts

Take any integers $q\ge1$ and $J\ge2$. Either some $k\in[i,j)$ has
$$
 |P_k|\le320qJ^2R|D_k|,
$$
or there are [$q$ consecutive nonempty blocks](MandelbrotArea/RimReturnPlaneLoadPattern.lean)
inside $[i,j)$ with all the following properties. Write $[k,t)$
for one such block and $L=20qR$.

* For **every** $b\ge t$ some $a<b-k$ satisfies
  $|P_a-P_b|\le16qR|D_b|$.
* Put $L_l=(1+l/J)L$ for $0\le l<J$. There are
  [strictly decreasing times](MandelbrotArea/RimReturnPlaneLoadLadder.lean)
  $a_l<t-k$ with
  $$
  (1-1/(2J))L_l|D_t|<|P_{a_l}-P_t|<L_l|D_t|.
  $$
  Each contact lies on the inverse branch through $P_{t-a_l}$.
* For **every** $\rho>0$ such that $f_c^{t-k-1}$ is injective on
  $B(c,\rho)$ the [cost](MandelbrotArea/RimReturnPlaneLoadCost.lean) satisfies
  $$
  J^3\rho^2\le (512L|D_t|W_{t-k-1})^2.
  $$

For any nondecreasing $X$ one block satisfies
[$q(X_t-X_k)\le X_j-X_i$](MandelbrotArea/RimReturnPlaneLoadShort.lean).
The [coverage theorem](MandelbrotArea/RimReturnPlaneLoadCoverage.lean)
lets the test choose $q,J,X$ separately on every eligible interval.
Supplying the nearby centers and ruling out both alternatives at
suitable returns remain open.

### How the distribution and cubic bound arise

At each $k$ take the supremum of $0$ and all $x\in(0,1]$ for
which $[k,j)$ fails at radius $R/x$. The running minimum falls
from $1$ to $0$. Its decrements give $\mu$. The linear growth
estimate bounds the [drop over each injective segment](MandelbrotArea/RimReturnPlaneLoadPotential.lean).
A large atom gives the derivative alternative. Otherwise cutting
at quantiles gives $q$ blocks of mass at least $1/(2q)$.

The [growth estimate on the inverse branch](MandelbrotArea/RimReturnPlaneLoadRadial.lean)
places the contacts near the outer edges of their disks in the absence
of a large derivative. Their order follows from inverse branch uniqueness.
[Separation](MandelbrotArea/RimReturnPlaneLoadRealize.lean) at the
initial scale $\rho$ gives a square packing bound on $\rho|D_{a_l}|$.
The [inverse moment inequality](MandelbrotArea/RimReturnPlaneLoadCubic.lean)
$J^3\le(\sum_l|D_{a_l}|^{-1})^2\sum_l|D_{a_l}|^2$ completes the estimate.

## A common starting time for every endpoint

Use the [return notation and hypotheses](#short-intervals-in-the-middle-of-the-orbit)
below. Suppose coverage fails, $r=|P_n|$ is sufficiently small, $n$
is large and shielded, and $d_nW_n\le Mr^2$.
For the same pair $m,h$ and threshold $\theta$, put $R=64r^2/\theta$.

There is a [single index](MandelbrotArea/RimReturnPlaneChainFixed.lean)
$N(m+1)\le k<n-N(m+1)$ with
$$
 |\sigma_k|\ge\theta W_n,\qquad 4R W_n |D_k|^2>1.
$$
For every $k<t\le n$, if $f_c^{t-k}$ is injective on
$B(P_k,s|D_k|)$ with $s\ge0$, then
$$
 s(W_t-W_k)<2R W_n.
$$
The one-step case gives the derivative bound above. For every
such $t$ there is [an earlier orbit point](MandelbrotArea/RimReturnPlaneChainOrbit.lean)
with
$$
 a<t-k,\qquad |P_a-P_t|(W_t-W_k)<8R W_n |D_t|.
$$
Consequently the [position test](MandelbrotArea/RimReturnPlaneChainPositions.lean)
only needs **one** $t$ refuting the last inequality for each eligible
$k$. There is no need to construct inverse branches to use that test.

### Short in time and in weight simultaneously

With $10$ in place of $4$ in the derivative condition, one can
[select a start](MandelbrotArea/RimReturnPlaneChainBoth.lean) that
satisfies the injectivity and position restrictions above with
$5R/2$ in place of $R$. Every such injective segment also has
$s(t-k)<5Rn$. At this same start, for **every real** $q\ge1$,
some $t$ satisfies
$$
 k<t\le n-N(m+1),\qquad q(t-1-k)\le n,\qquad
 q(W_{t-1}-W_k)\le W_n.
$$
Throughout $[k,t)$ the signed sum stays above the threshold in
modulus, and $f_c^{t-k}$ fails to be injective on $B(P_k,5qR|D_k|)$.
The [combined criterion](MandelbrotArea/RimReturnPlaneChainTest.lean)
allows a separate choice among the tests and a different precision at
each start.

### Proof of the linear cost

For a segment injective at normalized radius $L$, the
[growth bound](MandelbrotArea/RimReturnPlaneChainBound.lean) sends
the disk of normalized radius $L/A$ into one of radius $L/(A-2)$
for $A>2$. Thus the loss in the reciprocal radius is at most $2/L$.
[Cutting at successive marks](MandelbrotArea/RimReturnPlaneChainLinear.lean)
gives a factor $2q-1$ for any integer $q\ge1$ if the start may vary
and only weight is prescribed. For a common start, take the
[last suffix](MandelbrotArea/RimReturnPlaneChainLast.lean) failing
at a radius inversely proportional to the remaining weight.
A [positive reserve](MandelbrotArea/RimReturnPlaneChainReserve.lean)
and the combined mark $nW_l+lW_n$ handle the two restrictions together.

The close-center bound and existence of suitable endpoints at
arbitrarily late returns are still open.

## Short intervals in the middle of the orbit

Let $c$ satisfy `InfiniteReturns`. Put $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$,
$E_i=|D_{i+1}|$, $\sigma_i=\sum_{l\le i}1/D_l$, $W_i=\sum_{l\le i}1/|D_l|$
and let $d_n$ be the distance to centers of period at most $n+1$.
Fix $B\ge1$ and $M>0$. Use $B$-shielded $n$ with $r=|P_n|$.

### Where the injectivity test can fail

Suppose coverage fails. There is $\theta>0$ depending only on $B,M$.
Choose any $C\ge1$ and positive integer $N$. For fixed $T\ge1$ and
$\eta,\varepsilon>0$ supplied by the theorem, take any sufficiently
large $n$ as above with $r$ sufficiently small and $d_n W_n\le Mr^2$.

There is [one pair of times](MandelbrotArea/RimReturnPlaneEchoHorizon.lean)
$m+h+1=n$ with
$$
 Cr<|P_m|,|P_h|\le Tr,\qquad E_m\ge\eta,\qquad
 \eta E_n\le E_h,\qquad \eta E_h\le E_n.
$$
For **every** integer $q\ge0$ there is an interval $[i,j)$ with
$$
 \begin{gathered}
 N(m+1)\le i<j\le n-N(m+1),\\
 |\sigma_l|\ge\theta W_n\quad(i\le l<j),\qquad
 W_{j-1}-W_i\le 2^{-q} W_n,
 \end{gathered}
$$
on which $f_c^{j-i}$ fails to be injective on
$B(P_i,64\cdot8^q r^2 |D_i|/\theta)$.
In particular $|\sigma_l-\sigma_i|\le 2^{-q}W_n$ throughout.
The test concerns the weight of the interval. Its length in time
can be large. The disk grows as the allowed weight decreases.

* If $E_n\le\varepsilon\theta/2$, then $W_i-W_m\ge\theta W_n/2$.
* In the presence of a sufficiently close expanding collision in a
  fixed band, [$W_i-W_m>\theta W_n/4$](MandelbrotArea/RimReturnPlaneEchoSeparate.lean)
  for any $E_n$. For $E_n$ bounded below one also has
  $W_h-W_{j-1}>\theta W_n/4$, with the tolerance allowed to depend
  on that lower bound. The condition on the collision is the one in
  [cancellation at strong visits](#cancellation-at-strong-visits).

The [contrapositive coverage test](MandelbrotArea/RimReturnPlaneEchoTest.lean)
allows a different $q$ for each pair and requires just the **initial**
sum $|\sigma_i|\ge\theta W_n$ in the test. It remains open to
supply the required close centers and prove injectivity for all the
remaining intervals or derive another contradiction.

### A weight comparison at every cut

Take a disk about $P_n$ with a branch $g$ of $f_c^{-m}$ taking
$P_n$ to $P_{h+1}$ and an interior point to $c$. In unit disk
coordinates suppose that point has modulus at most $1-\delta$.
Evaluating the shortened inverse at both points gives
[derivative comparisons](MandelbrotArea/RimReturnPlaneEchoDeriv.lean)
simultaneously for every $0\le l\le m$.
Writing $w_j=1/|D_j|$, [Lean verifies](MandelbrotArea/RimReturnPlaneEchoWeight.lean)
for every subset $I\subseteq\{0,\ldots,m\}$
$$
 \frac{\delta}{8}|D_m|\sum_{l\in I}w_l
 \le |D_n|\sum_{l\in I}w_{h+1+l}
 \le \frac{2}{\delta^3}|D_m|\sum_{l\in I}w_l .
$$
This estimate is independent of coverage. With the pair selected
above, [normalizing at the endpoint](MandelbrotArea/RimReturnPlaneEchoScale.lean)
gives the following bounds at **every** $0\le l\le m$.
$$
 \varepsilon W_l\le E_n(W_{h+1+l}-W_h)\le W_l/\varepsilon.
$$

### Cutting off both ends

The [choice of branch](MandelbrotArea/RimReturnPlaneEchoCut.lean)
uses a circle separated from all critical values through time $n$.
The chosen $m$ precedes or equals every earlier visit to a prescribed
band. This makes it possible to arrange [wide disks at both ends](MandelbrotArea/RimReturnPlaneEchoFrame.lean).
At the initial end use the estimates through a multiple of the first
entry time. At the final end restrict the inverse branch.

[Cutting a failed interval](MandelbrotArea/RimReturnPlaneEchoBisect.lean)
at any time leaves a failure on one side at eight times the radius.
Two cuts therefore confine failure to the middle. A second pair in
a larger band makes the removed portions longer than the required
multiple of $m+1$ on both sides. [Bisection in weight](MandelbrotArea/RimReturnPlaneEchoNarrow.lean)
then works even if the middle weight is attained by a single large
jump. The jump across the cut is excluded in both subintervals.

## Injectivity only where the signed sum stays large

Suppose $c$ satisfies `InfiniteReturns`. Write $P_i=f_c^i(c)$,
$D_i=(f_c^i)'(c)$, $E_i=|D_{i+1}|$, $\sigma_i=\sum_{l\le i}1/D_l$,
$W_i=\sum_{l\le i}1/|D_l|$, $V_i=P_i'(c)/P_i$ and
$d_n=\operatorname{dist}(c,\{\text{centers of period at most }n+1\})$.
Fix $B,T\ge1$ and $M>0$. At a $B$-shielded $k$ put $r=|P_k|$.
There are fixed $\theta,C>0$ with the following property.

Take $n\le k$, $L\ge0$ with $LW_n\le Mr^2$. Check the following
[interval condition](MandelbrotArea/RimReturnPlaneActivePattern.lean)
for every $0\le i<j\le n$.
$$
 \left(\forall l\in[i,j),\quad |\sigma_l|\ge\theta W_n\right)
 \quad\Longrightarrow\quad
 f_c^{j-i}\ \text{is injective on } B(P_i,r^2|D_i|/\theta).
$$
The test skips every interval containing even one small sum.
It does not use $\sigma_j$ at the right endpoint.

* On $|a-c|\le L$, [earlier periods are excluded](MandelbrotArea/RimReturnPlaneActiveDisk.lean)
  and $|D_n(a)|\le C|D_n|$. For $|w-a|\le\theta r^2$,
  $|f_a^n(w)-P_n-P_n'(c)(a-c)|\le|P_n|/8$.
* Suppose $E_n\le T$ or $|P_n|\le Tr$. If $L|V_n|\ge4$ or $8d_n<L$,
  [there is a component](MandelbrotArea/RimReturnPlaneActiveComponent.lean)
  of exact period $n+1$ with uniformly bounded score.
  Unbounded such $n$ imply coverage.

### What a failed test forces

If coverage fails, for sufficiently large $n\le k$ with $E_n\le T$
or $|P_n|\le Tr$, either of
$$
 d_nW_n\le Mr^2,\qquad W_n\le Mr^2 |V_n|
$$
[forces a failed interval](MandelbrotArea/RimReturnPlaneActiveNecessary.lean)
with a fixed threshold for the chosen alternative. For the first
inequality together with $9d_n|V_n|\le4$, this holds at **every**
$n\le k$ without either terminal bound or failure of coverage.

If $[i,j)$ fails, take **any** $h\ge j$ and $Z\ge4r^2|D_h|/\theta$.
There is an [inverse branch](MandelbrotArea/RimReturnPlaneActiveFailure.lean)
$g$ satisfying $f_c^m(g(z))=P_h+Zz$ on the unit disk for some
$m<h-i$. It takes zero to $P_{h-m}$ and an interior point to $c$.
If $h\le k+1$, the [same branch](MandelbrotArea/RimReturnPlaneActiveCross.lean)
gives $|P_m-P_h|<Z$ and $\alpha^2r^2|D_m|<64Z$ with fixed $\alpha>0$
depending only on $B$. For $h=j$ the time $h-m-1$ lies in $[i,j)$.

### Why the interval condition suffices

On a stretch of large scaled inputs $x_i=(a-c)\sigma_i/R$,
$R=r^2/A$ from the shield, use the [transition maps](MandelbrotArea/RimReturnPlaneActiveCoordinate.lean)
$$
 \Psi_{ij}(z)=\frac{f_c^{j-i}(P_i+D_iRz)-P_j}{D_jR}.
$$
Univalence gives a [small relative error on every secant](MandelbrotArea/RimReturnPlaneActiveSecant.lean)
in a fixed disk. Projecting the actual displacement at $i$ into
each future coordinate $j$ on that stretch costs at most
$\rho|x_{i+1}-x_i|$ per step. No error is charged for a step with
zero increment. Near small inputs the exact charts from the shield
control the displacement. The [inductive step](MandelbrotArea/RimReturnPlaneActivePass.lean)
uses overlapping thresholds to change coordinates, including jumps
between the two regions. [Summing the costs](MandelbrotArea/RimReturnPlaneActiveTotal.lean)
uses only the total variation bound $LW_n/R$. This removes both the
temporal square sum and the signed second derivative test from the
[earlier shielded criterion](#removing-the-spatial-square-sum-at-shielded-returns).
It remains open whether every infinitely renormalizable parameter
has enough intervals passing the test or an independent source of coverage.

## A center from a partition of the orbit

Let $c$ satisfy `InfiniteReturns`. Put $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$,
$E_i=|D_{i+1}|$, $\sigma_i=\sum_{\ell\le i}1/D_\ell$,
$W_i=\sum_{\ell\le i}1/|D_\ell|$ and $V_i=P_i'(c)/P_i$.
Let $d_n$ be the distance to centers of period at most $n+1$.
The first two criteria use no shield, terminal derivative floor
or summation over the parameter velocities.

### One cut

Take $0\le j\le n$, $L>0$, $0<\varepsilon\le1/8$ and write
$B_i=65536 LW_i/\varepsilon$. Assume

* $f_c^j$ is injective on the disk of radius $B_j$ about $c$,
* $|P_m-P_n|\ge B_n|D_n|$ for every $m<n-j$,
* $40\varepsilon LW_n |D_n|\le |P_n|$.

If $4\le L|V_n|$ or $8d_n<L$, [there is a component](MandelbrotArea/RimReturnPlaneSuffixComponent.lean)
$H$ of exact period $n+1$ with center within $L/2$ and
$$
 \operatorname{score}(c,H)\le
 \min\left((24 E_n)^2,\ \left(\frac{3|P_n|^2}{\varepsilon L W_j}\right)^2\right).
$$
Unbounded such indices with bounded right hand side give coverage.
The first disk uses only $W_j$. The second test can exclude almost
all the critical values when $j$ is near the end.

### An earlier encounter on the derivative scale

At a $B$-shielded horizon $k$, write $r=|P_k|$. There is an $\alpha>0$
depending only on $B$ such that $t=\alpha r$ gives a lower bound for
all $|P_i|$ through $k$ and a clear source disk of radius $t^2/4$.
Write $Z_n=d_n W_n |D_n|$.

For **every** $n\le k$ with $45 Z_n\le |P_n|$ take $K=4718592$.
[Lean proves](MandelbrotArea/RimReturnPlaneSuffixNecessary.lean)
there is a single $i<n$ with all four properties
$$
 \begin{aligned}
 |P_i-P_n|&<K Z_n,&
 t^2 |D_i|&<64K Z_n,\\
 t^2/4 &< K d_n W_{n-i},&
 f_c^{n-i}&\text{ fails to be injective on } B(c,Kd_n W_{n-i}).
 \end{aligned}
$$
This statement is independent of coverage. In particular, fix $M\ge1$.
If $d_kW_k\le Mr^2$ and $45M E_k\le2$, [the weak endpoint estimate](MandelbrotArea/RimReturnPlaneSuffixShield.lean)
gives, with $C=C(B,M)$,
$$
 |P_i-P_k|<C E_k r,\quad |D_i|<C|D_k|,\qquad W_k<C W_{k-i}.
$$
The neighborhood shrinks in units of $r$ as $E_k$ decreases.

If coverage fails, [the four properties above](MandelbrotArea/RimReturnPlaneSuffixEventual.lean)
hold at all sufficiently large $n\le k$ satisfying $E_n\le T$ and
$Z_n\le M|P_n|$, now with $K=212336640 M$.
Under the alternative bound $d_n W_n\le Mr^2$ and $E_n\le T$,
for any fixed positive integer $N$, small enough $r$ and sufficiently
large $n$, one can take an adjusted $K$ and [also require](MandelbrotArea/RimReturnPlaneSuffixLag.lean)
$$
 N(h+1)\le n-i,\qquad |P_h|\le A r,\qquad E_h\ge\eta
$$
for some $h$, where $A,\eta>0$ are uniform.
The proof takes the latest available initial disk and uses the
[failed inverse on the remaining segment](MandelbrotArea/RimReturnPlaneSuffixBlocked.lean).
This produces one witness satisfying the distance and derivative bounds.
[Maximality of the cut](MandelbrotArea/RimReturnPlaneSuffixCollision.lean)
gives the other two properties.

### Arbitrary finite partitions

Start at time zero with error $e=P>0$ and derivative factor $C=1$.
For each consecutive interval $[j,h]$ choose $R>0$, $0<\delta\le1$ with
$$
 e+L\left(|\sigma_j|+W_h-W_j\right)\le R,\qquad Y=32768 R/\delta .
$$
Check [either of two conditions](MandelbrotArea/RimReturnPlaneSuffixMethods.lean)
on this interval. One suffices independently for each interval.

1. $f_c^{h-j}$ is injective on the disk of radius $Y|D_j|$ about $P_j$.
2. $|P_m-P_h|\ge Y|D_h|$ for all $m<h-j$.

Update $e$ to $e+\delta R$ and $C$ to $C(1+8\delta)$.
If at the last time $n$ we have $e|D_n|\le |P_n|/8$ and either
$4\le L|V_n|$ or $8d_n<L$, [the component theorem](MandelbrotArea/RimReturnPlaneSuffixBlocks.lean)
gives exact period $n+1$ and score at most
$\min((6C E_n)^2,(3|P_n|^2/P)^2)$.
As in the [coverage criterion](MandelbrotArea/RimReturnPlaneSuffixCoverage.lean),
all the choices may vary with $n$.

### Projecting increments into a future coordinate

For a perturbed orbit, compare the quantities
$(f_c^{n-i}(w_i)-P_n)/D_n$ at consecutive times $i$ for each future $n$
in the same interval. A perturbation $D_{i+1}u$ at time $i+1$ changes
every future projection by $u$ up to $\delta |u|$.
The [uniform induction](MandelbrotArea/RimReturnPlaneSuffixIterate.lean)
controls the positions by taking the current time as the future time.
For an initial point $P_j+D_j v$ and parameter $a$, this gives
[the leading displacement](MandelbrotArea/RimReturnPlaneSuffixAffine.lean)
$D_i(v+(\sigma_i-\sigma_j)(a-c))$. The error is at most
$\delta |D_i|(|v|+(W_i-W_j)|a-c|)$.
Cauchy estimates in $v$ give the [phase derivative](MandelbrotArea/RimReturnPlaneSuffixPhase.lean)
and the same disks [exclude shorter periods](MandelbrotArea/RimReturnPlaneSuffixMiss.lean).

At a strong shielded endpoint the absence of earlier strong visits
in a fixed band on a final segment [gives the large disks](MandelbrotArea/RimReturnPlaneSuffixInject.lean)
for all its subintervals. The band and strength thresholds depend on
the prescribed size of the disks. It remains open whether every
infinitely renormalizable parameter supplies suitable partitions or a
contradiction to one of the necessary encounters.

## Removing the spatial square sum at shielded returns

Let $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$, $W_n=\sum_{j\le n}|D_j|^{-1}$,
$V_i=P_i'(c)/P_i$ and $Q_i=P_i''(c)/D_i$. As before, $d_n$ is the
distance to centers of period at most $n+1$, and $c$ satisfies
`InfiniteReturns`. Fix $B,T\ge1$, $M>0$. At a shielded time $k$,
write $r=|P_k|$, so $r^2\le B|x-c|$ whenever $f_c^i(x)=0$ for
some $i\le k$.

### The resulting criterion

There exist $\theta,C>0$ depending only on $B,T,M$. Suppose $n\le k$,
$|P_n|\le Tr$ or $|D_{n+1}|\le T$, and $L\ge0$ satisfies
$$
 LW_n\le Mr^2,\qquad L^2\sum_{j<n}|V_j|^2\le\theta,\qquad
 L^2\max_{i\le n}|Q_i|\le\theta r^2.
$$
If $L|V_n|\ge4$ or $8d_n<L$, then
[a component of exact period $n+1$ has score at most $C$](MandelbrotArea/RimReturnPlaneSwitchComponent.lean).
Unbounded such $n$ give coverage. The shield lets us drop the
[previous condition](#a-coverage-test-from-square-sums-without-shielding)
on $r^4\sum_{j\le n}|D_j/P_j|^2$.

If coverage fails there exists $\eta>0$ such that for all sufficiently
large $n$ with the same size and shielding conditions and $d_n W_n\le Mr^2$,
[Lean proves](MandelbrotArea/RimReturnPlaneSwitchDistance.lean)
$$
 \eta<d_n^2\sum_{j<n}|V_j|^2
 \quad\text{or}\quad
 \eta r^2<d_n^2\max_{i\le n}|Q_i|.
$$
The same conclusion with $1/|V_n|$ replacing $d_n$ holds when
$W_n\le Mr^2|V_n|$. The sum excludes the terminal velocity in both tests.

### The switching estimate

Use the [Riccati variables](#a-discrete-riccati-equation) with
$R=r^2/A$ the univalent source radius. In addition take the exact
phase maps
$$
 \Phi_i(y)=\frac{f_c^i(c+Ry)-P_i}{RD_i}.
$$
They satisfy $\Phi_{i+1}=\Phi_i+G_i\Phi_i^2$.
The [phase estimates](MandelbrotArea/RimReturnPlaneSwitchAtlas.lean)
give $|\Phi_i(y)-y|\le K|y|^2$ and the inverse estimate
$$
 \Phi_i(y')=\Phi_i(y)+d,\qquad |y'-y-d|\le K(|y|+|d|)|d|
$$
whenever $K(|y|+|d|)\le1$. Here $K$ also bounds $|X_i|$, $|B_i|$
and the total variation of $X$. Assume $|F_i|\le K\rho^2$,
$\sum |G_i X_i|^2\le\rho$, $|Z_0-X_0|\le\rho$.

* Maintain the homogeneous representation at budget $m$.
  When $|X_i|\ge m$ or $|d|=|X_{i+1}-X_i|\ge m$, the
  [new squared error](MandelbrotArea/RimReturnPlaneSwitchHigh.lean)
  costs at most $800K^4(m|d|+|G_i X_i|^2)$.
* Also require a lift $\Phi_i(y)=Z_i$ whenever $|X_i|\le4m$,
  with $\rho+|y-X_i|\le m+1000Km(|X_i|-2m)$.
  When both $|X_i|$ and $|d|$ are small, the
  [lift step](MandelbrotArea/RimReturnPlaneSwitchLow.lean) costs
  at most $7Km|d|$. Conversion in either direction costs $O(Km^2)$.
  The [variable allowance](MandelbrotArea/RimReturnPlaneSwitchMargin.lean)
  pays for conversion even when there are many switches.

The [combined step](MandelbrotArea/RimReturnPlaneSwitchSwitch.lean)
and [iteration](MandelbrotArea/RimReturnPlaneSwitchIteration.lean)
work with $m_0=4\rho$ and
$m_{i+1}=m_i+10000K^4(m_i|d|+|G_i X_i|^2)$, or larger budgets,
as long as $100000Km_i\le1$. A sufficiently small $\rho$ therefore
gives [uniform linearization](MandelbrotArea/RimReturnPlaneSwitchApproximation.lean).
Allowing a starting displacement directly avoids adding a constant
to every $X_i$ in the velocity square sum.
Whether qualifying disks must exist at all infinitely renormalizable
parameters remains open.

## A coverage test from square sums without shielding

For any $c$ satisfying `InfiniteReturns`, write $P_i=f_c^i(c)$,
$D_i=(f_c^i)'(c)$, $\sigma_i=\sum_{j\le i}D_j^{-1}$,
$W_n=\sum_{j\le n}|D_j|^{-1}$, $V_i=P'_i(c)/P_i$ and
$Q_i=P_i''(c)/D_i$. Define
$$
 b_i=\sum_{j<i}D_j/P_j,\quad A_n=\sum_{j\le n}|D_j/P_j|^2,
 \qquad H_n=\sum_{j<n}|V_j|^2.
$$
Write $d_n$ for the distance to centers of period at most $n+1$.

### The test

Fix $M,T\ge1$. There are $\theta,D>0$ such that for **any**
$R>0$, $L\ge0$ and $n$, assume
$$
 LW_n\le MR,\quad R\max_{i\le n}|b_i|\le M,\quad R^2 A_n\le M^2,
 \qquad L^2 H_n\le\theta,\quad L^2\max_{i\le n}|Q_i|\le\theta R.
$$
If $|D_{n+1}|\le T$ or $|P_n|^2\le TR$, then
$$
 4\le L|V_n|\quad\text{or}\quad 8d_n<L
$$
gives [a component of exact period $n+1$ with score at most $D$](MandelbrotArea/RimReturnPlaneRiccatiComponent.lean).
Unbounded such times imply coverage. This test requires neither
a shield nor a bound on $L\sum_{i<n}|V_i|$. It introduces explicit
conditions on the spatial derivatives and the inverse derivatives.

### What can be said at every time

Put $R=d_n W_n$. For every $M\ge 1$ there is $\eta>0$ such that
[at every $n$](MandelbrotArea/RimReturnPlaneRiccatiLower.lean),
if $R\max_{i\le n}|b_i|\le M$ and $R^2 A_n\le M^2$, then
$$
 d_n^2 H_{n+1}>\eta\quad\text{or}\quad
 d_n\max_{i\le n}|Q_i|>\eta W_n.
$$
This includes $V_n$ and has no restriction on $D_{n+1}$ or $P_n$.
If coverage fails, at all sufficiently large $n$ with the size
condition of the test, [$H_n$ suffices](MandelbrotArea/RimReturnPlaneRiccatiDistance.lean)
with a constant depending also on $T$.

### A discrete Riccati equation

Put $t=a-c$, $X_i=t\sigma_i/R$, $G_i=R D_i/(2P_i)$ and
$Z_i=(f_a^i(a)-P_i)/(R D_i)$. Then [exactly](MandelbrotArea/RimReturnPlaneRiccatiOrbit.lean)
$$
 Z_0=X_0,\qquad Z_{i+1}=Z_i+G_i Z_i^2+(X_{i+1}-X_i).
$$
Two partial sums are $B_i=\sum_{j<i}G_j=Rb_i/2$ and
$F_i=\sum_{j<i}G_jX_j^2=t^2Q_i/(2R)$. For small $\rho>0$ use the
[regularized quantity](MandelbrotArea/RimReturnPlaneRiccatiWeight.lean)
$$
 p_i=\frac{F_i\overline{X_i}+\rho^2 B_i X_i}{\rho^2+|X_i|^2}.
$$
It satisfies $p_i+G_i X_i=p_{i+1}$ if $X_{i+1}=X_i$. Otherwise
the error is [controlled by the input change](MandelbrotArea/RimReturnPlaneRiccatiChange.lean).
The [two auxiliary variables](MandelbrotArea/RimReturnPlaneRiccatiAlgebra.lean)
satisfy $Z_i(1+w_i-B_i u_i-p_i)=X_i+u_i$.
Assume $|X_i|,|B_i|\le K$, $|F_i|\le K\rho^2$ and
$\sum_{i<n}(|X_{i+1}-X_i|+|G_i|^2)\le K$, with $K\ge1$.
If $\sum_{i<n}|G_iX_i|^2\le\rho$, the
[iteration](MandelbrotArea/RimReturnPlaneRiccatiIteration.lean)
bounds $\rho+|u_i|+|w_i|$ by
$(1+100K^2)\exp(100K^3)\rho$ for sufficiently small $\rho$.
Thus [the error $|Z_i-X_i|$ is uniformly small](MandelbrotArea/RimReturnPlaneRiccatiUniform.lean)
regardless of the number of steps.

[Summation by parts](MandelbrotArea/RimReturnPlaneRiccatiShift.lean)
handles a constant shift of $X$ for a nearby initial point. This
gives [linearization on a disk](MandelbrotArea/RimReturnPlaneRiccatiApproximation.lean)
and the [derivative control](MandelbrotArea/RimReturnPlaneRiccatiDisk.lean)
needed for the test. There is no proof yet that every infinitely
renormalizable parameter passes it.

## Coverage using cancellation in the quadratic term

Use the [shield and orbit notation](#coverage-from-a-single-jump-in-velocity)
below. In addition to the absolute moments $U^-_n,J_n$, form
$$
 Q_i=\sum_{j<i}\sigma_j V_j=\frac{P_i''(c)}{D_i}.
$$
[The equality](MandelbrotArea/RimReturnPlaneSignedResponseSecond.lean)
follows from differentiating the orbit recurrence twice. The phases
of both factors matter.

Fix $B,T\ge1$ and **any finite** $M\ge1$. There are $\eta,D>0$
such that the following holds at any $B$-shielded $k$, with $r=|P_k|$,
$n\le k$, if either $|P_n|\le Tr$ or $|D_{n+1}|\le T$.
Take any radius $L\ge0$ with
$$
 LU^-_n\le M,\qquad L^2J_n\le Mr^2,\qquad
 L^2|Q_i|\le\eta r^2 \quad(i\le n).
$$
If $L|V_n|\ge4$ **or** $8d_n<L$, then
[a component of exact period $n+1$ has score at most $D$](MandelbrotArea/RimReturnPlaneSignedResponseComponent.lean).
Here $d_n$ is the distance to centers of period at most $n+1$.
Unbounded such $n$ imply coverage. The previous test needed both
absolute moments small in units of the terminal response.

### A signed obstruction at bounded distance

Suppose coverage fails. With the same shield and size conditions,
for every fixed $H\ge1$ and all sufficiently large $n$,
[Lean proves](MandelbrotArea/RimReturnPlaneSignedResponsePeak.lean)
$$
 \begin{gathered}
 K>0,\quad U^-_n\le K,\quad J_n\le r^2K^2,\\
 4K\le H|V_n|\quad\text{or}\quad 8d_n K<H\\
 \Longrightarrow\quad
 \exists i\le n\colon |Q_i|>\delta r^2 K^2
 \end{gathered}
$$
for a uniform $\delta>0$. In particular a terminal velocity of
**any fixed positive fraction** of $K$ forces this signed sum,
even if the terminal point is isolated. One can instead assume
$d_n U^-_n\le H$, $d_n^2J_n\le H^2r^2$ to obtain
$d_n^2|P_i''(c)|>\delta' r^2 |D_i|$ for some $i\le n$.

### How to keep the signs through a long return

For $t=a-c$ put $b_i=t^2 Q_i/2$ and $Z_i=tP'_i(c)$.
The identity $D_{i+1}(b_{i+1}-b_i)=Z_i^2$ means that the new
square can be absorbed by **moving the source of the inverse**.
Lift $f_a^i(w)-Z_i$ under $f_c^i$ to $x$ near $c+b_i$. Starting
from $x+b_{i+1}-b_i$ at the next time leaves a
[secant error](MandelbrotArea/RimReturnPlaneSignedResponseSecant.lean)
and one cross term. If $R=r^2/A$ is the univalent source radius,
$P$ bounds $|w-a|$ and every $|b_i|$, and $m_i$ bounds
$|x-c-b_i|+P$, the [one-step correction](MandelbrotArea/RimReturnPlaneSignedResponseCost.lean)
requires only
$$
 m_{i+1}=m_i\left(1+6L|V_i|+
 \frac{4608 L^2}{R}|\sigma_i||V_i|\right)
$$
as long as the budgets stay below $R/1024$.
Starting at $2P$, this costs a factor depending only on $A,M$.
Taking $P=\eta r^2$ sufficiently small makes the construction valid
on the whole disk. For any prescribed accuracy we obtain
[simultaneous relative linearization](MandelbrotArea/RimReturnPlaneSignedResponseUniform.lean).
The earlier velocities are small there since
$(L|V_i|)^2\le8A\eta$ for $i<n$ by differencing the signed sums.
[The final disk test](MandelbrotArea/RimReturnPlaneSignedResponseMark.lean)
then gives either $d_n\ge L/8$ or the exact-period center.

Large normalized second derivatives or unbounded absolute moments
remain possible. The proof does not show that all infinitely
renormalizable parameters pass this test.

## Coverage from a single jump in velocity

Assume $c$ satisfies `InfiniteReturns`. Put $P_i(a)=f_a^i(a)$,
$P_i=P_i(c)$, $D_i=(f_c^i)'(c)$, $\sigma_i=\sum_{j\le i}D_j^{-1}$ and
$V_i=P'_i(c)/P_i$. Fix $B,T\ge1$. A time $k$ is shielded with
$r=|P_k|$ if $r^2\le B|x-c|$ whenever $f_c^j(x)=0$ for $j\le k$.
Take $n\le k$ and form two sums **omitting the terminal velocity**
$$
 U^-_n=\sum_{i<n}|V_i|,\qquad J_n=\sum_{i<n}|\sigma_i||V_i|.
$$

### One center of the exact period

There is $C>0$ depending only on $B$ such that if
$$
 |V_n|>96U^-_n,\qquad r^2|V_n|^2\ge C J_n,
$$
then [a center of exact period $n+1$](MandelbrotArea/RimReturnPlaneLinearResponseComponent.lean)
lies within $2/|V_n|$ of $c$. Its score is at most
$$
 \min\left\{(192|D_{n+1}|)^2,
       \left(\frac{3C}{16}\frac{|P_n|^2}{r^2}\right)^2\right\}.
$$
No earlier neighbor or expansion hypothesis is needed. In particular
[coverage follows](MandelbrotArea/RimReturnPlaneLinearResponseCriterion.lean)
if this happens for unbounded $n$ with either $|D_{n+1}|\le T$
or $|P_n|\le Tr$. The shielded horizon can be $k=n$.

Here is the [two-variable estimate](MandelbrotArea/RimReturnPlaneLinearResponseTrack.lean)
behind the construction. Write $R=4/|V_n|$ and $L=16r^2/C$.
The [translated lift](MandelbrotArea/RimReturnPlaneLinearResponseDebit.lean)
starts at an arbitrary $y$ within $L$ of the new parameter $a$.
For $|a-c|\le R$ and $i\le n$ it gives
$$
 |f_a^i(y)-P_i-(a-c)P'_i(c)|\le |P_i|/8.
$$
Indeed the [cost](MandelbrotArea/RimReturnPlaneLinearResponseBound.lean)
is at most $2L+6R^2J_n$ when $24R U^-_n\le1$.
Thus no earlier return vanishes, while on $|a-c|=R/2$ the
linear term dominates. [Comparison on that circle](MandelbrotArea/RimReturnPlaneLinearResponseZero.lean)
gives a zero $a$ and $|P'_n(a)|R/2\le6|P_n|$.
Cauchy's estimate in $y$ gives both $L|D_n(a)|\le|P_n|/4$
and, by keeping the error in
[phase derivative units](MandelbrotArea/RimReturnPlaneLinearResponseAbsolute.lean),
$|D_n(a)|\le32|D_n|$.

### What failure forces before the last visit

Suppose coverage fails. Write $d_n$ for the distance to centers of
period at most $n+1$. For all sufficiently large $n$ satisfying either
size condition above, [some uniform $\eta>0$ gives](MandelbrotArea/RimReturnPlaneLinearResponseDistance.lean)
$$
 d_n U^-_n>\eta \qquad\text{or}\qquad d_n^2 J_n>\eta^2r^2.
$$
This removes $|V_n|$ from the [earlier test](#center-distance-and-logarithmic-parameter-derivatives).
Furthermore let $S>0$ bound only the $|\sigma_i|$ with $i<n$.
For $|P_n|\le Tr$ and $|D_{n+1}||\sigma_n|\ge\varepsilon S$,
[Lean proves](MandelbrotArea/RimReturnPlaneLinearResponseSigned.lean)
$r^2U^-_n\ge\delta S$ for a uniform $\delta>0$.
The argument uses $J_n\le S U^-_n$ and
$2|P_n|^2|V_n|=|D_{n+1}||\sigma_n|$.

It remains possible for many earlier labels to carry this velocity,
or for the mixed moment to dominate. Infinitely many qualifying jumps
have not been proved for all infinitely renormalizable parameters.

## Isolation without a maximum signed sum

Assume `InfiniteReturns c` and failure of coverage. Use $P_i=f_c^i(c)$,
$V_i=P_i'(c)/P_i$, $D_i=(f_c^i)'(c)$ and $\sigma_i=\sum_{j\le i}1/D_j$.
At a $B$-shielded visit $k$, set $r=|P_k|$ and let $d_k$ denote
the distance to centers of period at most $k+1$. Use any $K>0$ with
$$
 \sum_{i\le k}|V_i|\le K,\qquad K d_k\ge\theta>0.
$$
Alternatively, the [joint moment estimate](MandelbrotArea/RimReturnPlaneConcentrationScale.lean)
allows the second condition to be replaced by
$$
  \sum_{i<k}|\sigma_i||V_i|\le r^2K^2.
$$
In this case $\theta$ depends only on $B$. For example one may use
the maximum of the total speed and the square root of the joint moment
divided by $r$. This scale is at most the previous one in velocity
units, $\max(\sum_{i\le k}|V_i|,\max_{i\le k}|\sigma_i|/r^2)$.

Fix $T\ge1$ and $\varepsilon>0$. If $l\le k$, $|P_l|\le Tr$ and
$|V_l|\ge\varepsilon(1+\log T)K$, then for a uniform $\delta>0$,

* [every other label](MandelbrotArea/RimReturnPlaneConcentrationDistinct.lean)
  $j\le k$ satisfies $|P_j-P_l|>\delta r$, and for every $n\le l$
  there is a branch of $f_c^{-n}$ on $B(P_l,\delta r)$ sending $P_l$
  to $P_{l-n}$,
* [every earlier visit](MandelbrotArea/RimReturnPlaneConcentrationEarlier.lean)
  $i\le l$ in a fixed band $|P_i|\le Ar$, $|D_{i+1}|\ge\beta>0$
  also has $|P_j-P_i|>\delta' r$ for all $j\le k$ distinct from $i$.
  Here $T$ may vary, and $\delta'$ depends on $A,\beta$ in its place.

These are [coverage tests](MandelbrotArea/RimReturnPlaneConcentrationTest.lean)
if separation or the inverse branch fails at arbitrarily small
relative radii. They require neither expansion nor an individual
bound on any signed sum.

### Why earlier visits are isolated

A sufficiently close pair anywhere in a fixed bounded band must have
[arbitrarily many visits](MandelbrotArea/RimReturnPlaneConcentrationSparse.lean)
in any fixed larger neighborhood in units of $r$, up to the second
time. Otherwise all bounded visits have almost the same velocity in
units of $K$. Shielding and failed coverage supply as many of them
as needed, contradicting the total speed bound and the large velocity.

For $i\le j\le k$ with $|P_j|\le Ar$ and $|D_{j+1}|\ge\beta$, the
[new transport estimate](MandelbrotArea/RimReturnPlaneConcentrationShadow.lean)
gives
$$
 \sup_{0\le h\le k-j}|V_{h+i}-V_{h+j}|=o(K)
 \quad\text{as } |P_i-P_j|/r\longrightarrow 0 .
$$
The step estimate below controls the derivative difference weighted
by the inverse phase derivative. To pass to logarithmic derivatives,
[the endpoint weight](MandelbrotArea/RimReturnPlaneConcentrationWeight.lean)
times the endpoint position is bounded below by a fixed multiple of
$r^2|D_{j+1}|$. This absorbs the accumulated error at every depth.
Each earlier neighbor of $j\le l$ thus supplies a distinct time
$l-j+i$ of large velocity. The [total speed bounds their count](MandelbrotArea/RimReturnPlaneConcentrationCount.lean),
excluding earlier collisions. A later collision forces expansion by
the prefix count, again impossible in the presence of the large velocity.

The remaining cases include a genuinely isolated large velocity
and velocities all small compared with $K$. No argument here forces
the hypotheses of a coverage test at every infinitely renormalizable
parameter.

## Isolation from a large logarithmic derivative

Use the notation below. Assume `InfiniteReturns c`.
At any $B$-shielded time $k$ let $K$ satisfy
$$
 \max_{h\le k}|\sigma_h|\le K,\qquad
 r^2\sum_{h\le k}|V_h|\le K.
$$
A peak at $l\le k$ means
$|P_l|\le Mr$ and $r^2|V_l|\ge\varepsilon(1+\log M)K$,
where $M\ge1$, $\varepsilon>0$. Here $r=|P_k|$,
$V_l=P_l'(c)/P_l$ and $\sigma_l=\sum_{h\le l}1/D_h$.

**No expansion assumption is required.** If coverage fails, for
fixed $B,M,\varepsilon$ there is a $\delta>0$ such that at each peak
$$
 |P_j-P_l|>\delta r \quad (j\le k,\ j\ne l).
$$
For each $n\le l$, $f_c^n$ has an [inverse branch](MandelbrotArea/RimReturnPlaneCouplingInverse.lean)
on $B(P_l,\delta r)$ taking $P_l$ to $P_{l-n}$.
Thus either a second label arbitrarily close in these units or a
missing inverse at arbitrarily small relative radii proves coverage.
The second label needs no derivative bound and can occur after the peak.

For fixed $T\ge1,\beta>0$, the [same isolation](MandelbrotArea/RimReturnPlaneCouplingIsland.lean)
holds at all $i\le l$ with $|P_i|\le Tr$ and $|D_{i+1}|\ge\beta$,
using a smaller $\delta$ if needed. This version allows $M$ to vary.

### Transport of the phase-sensitive sums

Assume failure of coverage. If $i\le j\le k$,
$|P_i|,|P_j|\le Tr$, $|D_{j+1}|\ge\beta$ and $|P_i-P_j|\le\delta r$,
then for any $\alpha>0$ and sufficiently small $\delta$,
[Lean proves](MandelbrotArea/RimReturnPlaneCouplingTransfer.lean)
$$
  |D_{i+1}\sigma_{h+i}-D_{j+1}\sigma_{h+j}|\le\alpha K
  \quad(0\le h\le k-j).
$$

* [The initial discrepancy](MandelbrotArea/RimReturnPlaneCouplingBase.lean)
  is small since $P_{i+1}'=2P_i^2 V_i+1$, nearby velocities differ
  little in units of $1/d_k$, and $K d_k$ bounds a fixed multiple of
  $r^2$ from above.
* Normalize the difference of the derivatives at later times by
  $D_{i+1}/D_{i+1+m}$. The [exact step](MandelbrotArea/RimReturnPlaneCouplingStep.lean)
  for this normalized difference adds a term bounded by a small
  multiple of $r^2 |D_{j+1}| |V_{j+1+m}|$. This follows from lifting
  the pair into a common univalent disk. Sum the errors and use
  distortion of the derivative ratio at the endpoint.
* A large signed sum at or after $j$ now gives a derivative floor
  for all earlier neighbors of $j$, hence a [local count](MandelbrotArea/RimReturnPlaneCouplingCount.lean).
  This [forces expansion](MandelbrotArea/RimReturnPlaneCouplingGrowth.lean)
  at close pairs starting at a strong visit with a substantial
  subsequent sum. The preceding velocity estimate then
  [excludes concentration](MandelbrotArea/RimReturnPlaneCouplingThin.lean).

The estimates allow a peak with no neighbors, and allow all individual
velocities to be small at this normalization. Neither case gives
unconditional coverage yet.

## Center distance and logarithmic parameter derivatives

Let $c$ satisfy `InfiniteReturns`, $P_i(a)=f_a^i(a)$, $P_i=P_i(c)$,
$D_i=(f_c^i)'(c)$, $\sigma_i=\sum_{l=0}^i1/D_l$ and $V_i=P_i'(c)/P_i$.
Fix $B\ge1$. At a shielded $k$ write $r=|P_k|$, so $r^2\le B|x-c|$
whenever $f_c^j(x)=0$ for some $j\le k$. For $n\le k$ write
$d_n$ for the distance to centers of period at most $n+1$, and put
$$
 U_n=\sum_{i=0}^n|V_i|,\qquad J_n=\sum_{i<n}|\sigma_i||V_i|.
$$

### A bound valid at every shielded time

There is $\eta>0$ depending only on $B$ such that
[Lean proves](MandelbrotArea/RimReturnPlaneAllowanceSpeeds.lean)
$$
 d_n U_n>\eta \qquad\text{or}\qquad d_n^2 J_n>\eta^2 r^2 .
$$
In particular if $|\sigma_i|\le S$ for $i<n$, then
$d_n U_n(1+d_n S/r^2)>\min(\eta,\eta^2)$.
These estimates need no smallness cutoff, collision or assumption about
coverage. They keep the complex phases of the reciprocal derivatives.

Here is the [more general estimate](MandelbrotArea/RimReturnPlaneAllowanceDisk.lean).
Choose numbers $t_i\ge0$, set $t_{-1}=0$ and
$\lambda_i=r^2 |D_i|/|P_i|$. Require only
$$
 \sum_{i\le n}\lambda_i t_i\le1,\qquad
 \sum_{i<n}\lambda_i t_i^2\le1.
$$
If every family of disjoint intervals $[i,j)$ in $[0,n+1)$ satisfies
$$
 \sum_{[i,j)}\left|\sum_{l=i}^{j-1}D_l^{-1}\right|
 \le K\left(1+\sum_{[i,j)}(t_{i-1}+t_{j-1})\right),
$$
then $K d_n>\eta r^2$. To obtain the velocity bound, take
$t_i=|\sigma_i|/K$. The triangle inequality gives the interval test
and the two moment conditions become $r^2 U_n\le K$ and $r^2 J_n\le K^2$.
One may also [subtract a reference path](MandelbrotArea/RimReturnPlaneAllowanceReference.lean)
of total variation at most $K$ before measuring the two moments.

For the proof, take a trial parameter radius $R$ with $RK\le X$,
where $X$ is a small fixed multiple of $r^2$. Use the interpolation
below on the sums multiplied by the parameter step, with vertex radii
$X t_i$. [The cross terms](MandelbrotArea/RimReturnPlaneAllowanceGrowth.lean)
accumulate an exponential factor controlled by the first moment.
The second moment bounds the quadratic error. The [full disk estimate](MandelbrotArea/RimReturnPlaneAllowanceEstimate.lean)
then rules out an exact hit on the closed disk.

### An orbit criterion for coverage

Fix $T\ge1$, $\beta>0$ and $A>1$. Take $i<j\le k$ with
$|P_i|,|P_j|\le Tr$, $|D_{i+1}|\ge\beta$, $|D_j|\ge A|D_i|$.
If coverage fails, then for every $\varepsilon>0$, for all sufficiently
small $|P_j-P_i|/r$, with $S=\max_{h<k}|\sigma_h|$, one has
$$
 r^2 |V_l|\le\varepsilon(1+\log M)(S+r^2 U_k)
 \qquad(l\le k,\ M\ge1,\ |P_l|\le Mr).
$$
A [failure along arbitrarily close pairs](MandelbrotArea/RimReturnPlaneAllowanceOrbit.lean)
therefore suffices for coverage. Indeed $K=S+r^2 U_k$ satisfies
the two moment bounds above and controls the center term in the
[collision estimate](MandelbrotArea/RimReturnPlaneAllowanceFlat.lean).
This test uses just the orbit of $c$. The required collisions and
velocity concentration have not been established for general $c$.

## Disjoint intervals characterize the mean error

Use $P_i,D_i,w_i,W_n$ as in the next section, with $c$ satisfying
`InfiniteReturns`. For $0\le i<j$ put
$$
 S(i,j)=\left|\sum_{\ell=i}^{j-1}D_\ell^{-1}\right|,\qquad
 A(i,j)=\sum_{\ell=i}^{j-1}w_\ell,\qquad
 b(i,j)=w_{i-1}+w_{j-1},\quad w_{-1}=0 .
$$
Let $V_M(n)$ be the maximum of $\sum_I(S(I)-M b(I))$ over finite
families of disjoint half-open intervals $I=[i,j)$ inside $[0,n+1)$,
including the empty family.

### Two inequalities and an equivalence

[Lean proves](MandelbrotArea/RimReturnPlaneIntervalsDistance.lean)
for each $M\ge0$ that

* every sequence with $|Y_i|\le M$ through $n$ has $V_M(n)\le H_n(Y)$,
  where $H_n$ is the weighted recurrence error below,
* there is **one** sequence with $|Y_i|\le2M$ at every time and
  $H_n(Y)\le2V_M(n)$ simultaneously for every $n$.

Thus the [mean condition is equivalent](MandelbrotArea/RimReturnPlaneIntervalsCriterion.lean)
to $\forall \varepsilon>0\ \exists M\ge1\ \forall n,\ V_M(n)\le\varepsilon W_n$.
The response can be chosen independently of the horizon. A [uniform recurrence error](MandelbrotArea/RimReturnPlaneIntervalsUniform.lean)
with no initial condition is possible at every tolerance precisely when
for each $\varepsilon>0$ some $M\ge1$ gives
$S(i,j)\le M b(i,j)+\varepsilon A(i,j)$ on each interval with $1\le i<j$.

Here is the [path transformation](MandelbrotArea/RimReturnPlaneIntervalsPath.lean).
Write $s_i=\sum_{\ell<i}D_\ell^{-1}$ and $f_0=0$,
$f_{i+1}=s_{i+1}-Y_i/D_i$. Then $H_n(Y)$ equals the total length of
this path through vertex $n+1$. The bound $|Y_i|\le M$ prescribes a
disk of radius $M w_i$ at that vertex. A chord gives the lower bound.
In the other direction, [appending an interval](MandelbrotArea/RimReturnPlaneIntervalsVariation.lean)
shows that the maximum score through vertex $j$ exceeds or equals that
through vertex $i$ plus $S(i,j)-M b(i,j)$. Taking these maxima as the
time coordinate, [interpolate each real coordinate](MandelbrotArea/RimReturnPlaneIntervalsEnvelope.lean)
with Lipschitz constant one using the infimum of upper cones.
Combining the two coordinates accounts for the factor two.

### What a center forces

Fix $B,L\ge1$. There is $\varepsilon>0$ such that for every $M\ge1$,
at every sufficiently small shielded return $k$, if $n\le k$ and
$W_n d_n\le L|P_k|^2$, a [disjoint family](MandelbrotArea/RimReturnPlaneIntervalsExtract.lean)
as above satisfies both
$$
 S(I)>M b(I)+\varepsilon A(I)\quad\text{for each }I,\qquad
 \sum_I S(I)>M\sum_I b(I)+\varepsilon W_n.
$$
In particular the sum of all endpoint weights is at most $W_n/M$.
The family can consist of one interval. It remains to establish which
interval estimates hold for general infinitely renormalizable parameters
and how to obtain components of sufficient area.

## Bounded approximate solutions and parameter disks

Write $P_i(a)=f_a^i(a)$, $P_i=P_i(c)$, $D_i=(f_c^i)'(c)$,
$w_i=|D_i|^{-1}$ and $W_n=\sum_{i=0}^n w_i$. For a sequence
$Y_i\in\mathbb C$ define its [weighted error](MandelbrotArea/RimReturnPlaneResponseTrial.lean)
$$
  H_n(Y)=|1-Y_0|+
   \sum_{i<n}w_{i+1}|2P_iY_i+1-Y_{i+1}|.
$$
The exact solution $P_i'(c)$ has zero error but can be large.

Fix $c$ satisfying `InfiniteReturns` and $B,L\ge1$. Take a shielded
time $k$, so $r=|P_k|$ satisfies $r^2\le B|x-c|$ for each $x$ with
$f_c^j(x)=0$ for some $j\le k$. **The main estimates do not assume
failure of coverage.** They require no information about collisions
or strong visits.

### A test for every prefix

For each $\varepsilon>0$ there is $\eta>0$ such that for **every**
$M\ge1$, for all sufficiently small $r$ depending on $M$, and each
$n\le k$, the [following implication](MandelbrotArea/RimReturnPlaneResponseApprox.lean)
holds. If $|Y_i|\le M$ for $i\le n$ and $H_n(Y)\le\eta W_n$, then
$$
 W_n|a-c|\le Lr^2 \quad\Longrightarrow\quad
 |P_i(a)-P_i|\le\varepsilon |P_i|\quad(0\le i\le n).
$$
In particular, if the disk contains a center of period at most $n+1$,
then for a fixed $\eta>0$ **every** sequence bounded by $M$ on that
prefix has $H_n(Y)>\eta W_n$.

Suppose for every $\eta>0$ some $M\ge1$ works at every horizon,
allowing different $Y$ at different horizons. This is the
[mean approximation condition](MandelbrotArea/RimReturnPlaneResponseMean.lean).
Then [Lean proves](MandelbrotArea/RimReturnPlaneResponseCenters.lean)
$W_n d_n>Lr^2$ for all $n\le k$ at all sufficiently small shielded
returns, where $d_n$ is the distance to the closest center of period
at most $n+1$. A uniformly bounded solution with arbitrarily small
uniform error in the recurrence suffices, with the bound allowed to
depend on the tolerance and no requirement on the initial value.
Indeed $W_n\to\infty$ absorbs the initial error, and the finitely
many short prefixes can use the exact derivatives.

### Controlling the nonlinear error

* [Uniform shrinking](MandelbrotArea/RimReturnPlaneResponseShrink.lean)
  gives $\max_{i\le k}r^2|D_i|\to0$. Otherwise Koebe gives a disk
  of fixed radius around $P_i$ inside the image of a sufficiently
  small fixed multiple of the source disk. This disk contains a
  point whose orbit stays uniformly away from zero, contradicting
  the size of the terminal image. Thus
  [absolute motion](MandelbrotArea/RimReturnPlaneResponseSmall.lean)
  tends uniformly to zero when $W_i|a-c|\le\delta r^2$ for a fixed
  $\delta>0$ independent of the desired tolerance.
* For any proposed displacement $Z_i$ put $t=a-c$,
  $e_i=2P_i Z_i+Z_i^2+t-Z_{i+1}$, $C_0=|t-Z_0|$, and
  $C_{i+1}=C_i+6w_{i+1}(|e_i|+4C_i |D_i| |Z_i|)$.
  For a sufficiently small fixed $\theta>0$, if $C_n\le\theta r^2$
  the [translated values](MandelbrotArea/RimReturnPlaneResponseLift.lean)
  $P_i(a)-Z_i$ lift through $f_c^i$ to points within $C_i$ of $c$.
  Their [relative errors](MandelbrotArea/RimReturnPlaneResponseTrack.lean)
  can be made arbitrarily small by decreasing $\theta$.
* Use $Z_i=tY_i$. The [two nonlinear terms](MandelbrotArea/RimReturnPlaneResponseTame.lean)
  after factoring out $|t|$ are bounded by
  $Lr^2 M^2+4\theta r^2|D_i| M$, uniformly small for each fixed $M$.
  This gives the desired estimate with the order of quantifiers above.

The mean condition has not been shown for all infinitely
renormalizable parameters. Center exclusion is also distinct from
the required [coverage inequality](MandelbrotArea/AreaDisks.lean).

## Two disjoint intervals with large signed changes

Put $P_n(a)=f_a^n(a)$, $D_n(a)=(f_a^n)'(a)$, $w_n=|D_n(c)|^{-1}$,
$W_i=\sum_{n\le i}w_n$ and $\sigma_i(a)=\sum_{n\le i}1/D_n(a)$.
Assume `InfiniteReturns c` and failure of coverage. Fix $B,T,L\ge1$,
$0<\alpha<1$ and $\varepsilon>0$. Use a [moving pair](MandelbrotArea/RimReturnPlaneOscillationPair.lean)
$i<j\le k$ with $r=|P_k(c)|$ small and $|P_i(c)-P_j(c)|/r$ small.
As [below](#weak-visits-on-larger-parameter-disks), the time $k$ is
shielded and **only $j$ needs to move**. Use any $0<R\le d_k$ with
$W_jR\le Lr^2$.

There is $\eta>0$ independent of the times and the radius such that
[Lean proves](MandelbrotArea/RimReturnPlaneOscillationWeight.lean)
$$
  W_i>\eta W_k,\qquad W_j-W_i>\eta W_k.
$$
The second bound applies even when $j=k$. No preliminary lower bound
on $W_k-W_i$ is needed. Thus arbitrarily close moving pairs with
either fraction tending to zero give coverage.

### Where the changes occur

Fix any $\rho>0$. For some $\eta>0$ and one $|a-c|\le\rho R$,
the [complex changes](MandelbrotArea/RimReturnPlaneOscillationJump.lean)
$J_n=1/D_n(a)-1/D_n(c)$ satisfy
$$
 |J_n|\le w_n\quad (0\le n\le k),\qquad
 \left|\sum_{n\in I}J_n\right|>\eta W_k
 \quad\text{for each } I=[0,i],\ (i,j].
$$
With a smaller fixed $\eta$ each interval has a [subset](MandelbrotArea/RimReturnPlaneOscillationFar.lean)
with both total weight and modulus of signed change above $\eta W_k$
and with $|J_n|>\eta w_n$ for every selected index. One may require
that $P_n(c)$ for those indices stay a fixed positive distance from
any prescribed finite list of points whose orbits meet the critical
orbit. Choose $\eta$ before choosing the list. The exclusion distance
and the cutoffs for $r$ and the collision may depend on the list.

* The local count gives a [definite expansion](MandelbrotArea/RimReturnPlaneOscillationGrowth.lean)
  $|D_j(c)|\ge(1+\gamma)|D_i(c)|$. [Both signed sums at $c$](MandelbrotArea/RimReturnPlaneOscillationQuiet.lean)
  are arbitrarily small in units of $r^2/R$.
* [The expansion persists](MandelbrotArea/RimReturnPlaneOscillationNearby.lean)
  on a small relative disk, where all the dynamical derivatives
  change little. Interpolation gives a [large parameter derivative](MandelbrotArea/RimReturnPlaneOscillationSlope.lean)
  at some $a$ there. The derivatives at $i,j$ [almost agree](MandelbrotArea/RimReturnPlaneOscillationMatch.lean)
  by Cauchy's estimate on their value difference.
* Since $P_n'=D_n\sigma_n$, both [sums at $a$](MandelbrotArea/RimReturnPlaneOscillationExcursion.lean)
  are large, with $|\sigma_i(a)|\ge(1+\gamma/4)|\sigma_j(a)|$.
  Subtract and use the lower bound on $W_j/W_k$. The exclusion
  step uses [negligible weight near the critical grand orbit](MandelbrotArea/SurgeryRootFloorBackward.lean).

The estimates allow two intervals carrying positive fractions and
do not force the existence of a moving pair at every parameter.

## Nearby stationary parameters from a moving pair

The [disjointness theorem](MandelbrotArea/RimReturnPlaneTurningSingle.lean)
is unconditional. Put $P_n(a)=f_a^n(a)$ with $f_a(z)=z^2+a$. For
**every** $a\in\mathbb C$, $P_n'(a)=0$ holds for at most one $n$.

### Application to coverage

Use the [shield and radius conditions](#weak-visits-on-larger-parameter-disks)
below. Assume $c$ satisfies `InfiniteReturns` and fails coverage.
Fix $B,T,L\ge1$, $0<\alpha<1$, $\varepsilon,\delta>0$. For every
sufficiently small shielded $r=|P_k(c)|$, suppose $i<j\le k$,
$|P_j(c)|\le Tr$ and $j$ moves on its disk of radius $R$. If
$|P_i(c)-P_j(c)|\le\rho r$ for sufficiently small fixed $\rho>0$,
then [both endpoints](MandelbrotArea/RimReturnPlaneTurningPair.lean)
$n=i,j$ have the following witnesses within $0<|a-c|<\delta R$.

* There is a $z$ in this punctured disk with
  $$
     P_n'(z)=0,\qquad
     D_n(z)\ne0,\qquad
     \sum_{l=0}^n 1/D_l(z)=0,
  $$
  where $D_l(z)=(f_z^l)'(z)$.
* There is a $w$ in the same punctured disk with $P_n(w)=P_n(c)$.

The stationary parameters for $i$ and $j$ are necessarily distinct.
We do not assert $z\ne w$ for the same $n$. In fact, [every other
moving label](MandelbrotArea/RimReturnPlaneTurningWitness.lean)
with the same bounds also has both witnesses, using its own allowed
radius, even after $j$.

The contrapositive gives coverage from arbitrarily small such scales
and arbitrarily close pairs when one endpoint lacks either witness
on a fixed fraction of the disk. For example, injectivity of that
polynomial on the fraction suffices. The existence of such pairs and
the exclusion of both witnesses in general remain open.

### Proof

1. [The local count at $j$](MandelbrotArea/RimReturnPlaneTurningCollision.lean)
   supplies control of the logarithmic derivatives. Comparison to
   an earlier record gives [a uniformly small linear term](MandelbrotArea/RimReturnPlaneTurningSlope.lean)
   $R|P_n'(c)|/r$ for any tested label with its allowed radius.
2. Bound the displacement on a slightly larger fraction of the
   disk than $\alpha$. If either $P_n'$ or the divided difference
   $(P_n(a)-P_n(c))/(a-c)$ were zero-free on the prescribed neighborhood,
   [Harnack applied to its reciprocal](MandelbrotArea/RimReturnPlaneTurningHarnack.lean)
   would keep that function small on a smaller disk. [Annular
   interpolation](MandelbrotArea/RimReturnPlaneTurningForce.lean)
   would make motion too small. The restriction on center distance
   [allows division](MandelbrotArea/RimReturnPlaneTurningOrbit.lean)
   by $D_n(z)$.
3. To keep both zeros away from $c$, take [a multiplicative
   valuation](MandelbrotArea/RimReturnPlaneTurningValuation.lean) $v$
   on $\mathbb C$ with $v(2)<1$. Write $V_n=P_n'(c)$.
   If $V_i=0$, the recursion $V_{n+1}=2P_n(c)V_n+1$ shows
   $v(2P_l(c))\ge1$ at some $l<i$. Hence $v(c)>1$, and
   $v(P_n(c))$ is [strictly increasing](MandelbrotArea/RimReturnPlaneTurningEscape.lean).
   Starting at $V_{i+1}=1$ the term $2P_n(c)V_n$ then dominates
   the constant strictly, so no later derivative vanishes. A fixed
   exceptional index has $P_i(c)\ne0$ and leaves the shrinking band.

## Weak visits on larger parameter disks

Assume $c$ satisfies `InfiniteReturns` and fails coverage. Write
$P_i(a)=f_a^i(a)$, $P_i=P_i(c)$, $D_i=(f_c^i)'(c)$,
$E_i=|D_{i+1}|$, $W_i=\sum_{j\le i}|D_j|^{-1}$ and
$\sigma_i=\sum_{j\le i} D_j^{-1}$. Fix $B,T,L\ge1$, $0<\alpha<1$
and $\varepsilon>0$. Consider a shielded time $k$, so
$r=|P_k|$ satisfies $r^2\le B|x-c|$ whenever $f_c^j(x)=0$ for some
$j\le k$. Write $d_k$ for the distance to the closest center of period
at most $k+1$.

For any $i\le k$ with $|P_i|\le Tr$ use **any** radius satisfying
$$
  0<R\le d_k,\qquad W_i R\le Lr^2.
$$
Call a visit moving if $|P_i(a)-P_i|>\varepsilon r$ somewhere on
$|a-c|\le\alpha R$. For all sufficiently small $r$ the following
estimates hold.

* The [motion theorem](MandelbrotArea/RimReturnPlaneStillMotion.lean)
  excludes movement if $E_i\le\theta$, for some fixed $\theta>0$.
  More generally movement requires
  $E_i R\max_{j\le i}|\sigma_j|>\eta r^2$ for a fixed $\eta>0$.
  One can choose $\alpha$ arbitrarily close to one **before** choosing
  the desired error.
* Only [boundedly many indices](MandelbrotArea/RimReturnPlaneStillMany.lean)
  can move. The radius and the parameter can vary with the visit.
  The same conclusion holds if each exceptional index is detected
  by a Taylor derivative of any positive order $j$ satisfying
  $(\alpha R)^j |P_i^{(j)}(c)|>j!\,\varepsilon r$.
* For a moving visit, **all** $j\le k$ with $|P_j-P_i|\le\delta r$
  move by more than $\varepsilon r/2$ at the
  [same parameter](MandelbrotArea/RimReturnPlaneStillCluster.lean),
  for some fixed $\delta>0$. Those with $W_jR\le Lr^2$ have a
  [bounded count](MandelbrotArea/RimReturnPlaneStillLocal.lean) and
  $E_j$ bounded below. This includes all the earlier neighbors.
  The contrapositive gives a coverage test from a single moving visit
  with arbitrarily many nearby labels.

For the proof, a [lift with cancellation](MandelbrotArea/RimReturnPlaneStillShield.lean)
makes the displacement small on a fixed inner fraction of the disk.
A single early return bounds the size of $P_i(a)$ on
[every compact fraction](MandelbrotArea/RimReturnPlaneStillOuter.lean)
in units of $r$. Apply the [maximum principle](MandelbrotArea/RimReturnPlaneStillBound.lean)
on an annulus to $(P_i(a)-P_i)/(a-c)^n$, choosing $n$ large
before selecting the inner tolerance. This passes arbitrarily small
errors to the desired radius. Nearby labels then follow by the
earlier rigidity theorem for ratios of critical values.

These conclusions permit an isolated moving visit. They also permit
all bounded visits to stay nearly fixed on the stated disks. Neither
case has been excluded for general infinitely renormalizable parameters.

## One early return controls later positions

Write $P_i(a)=f_a^i(a)$ for $f_a(z)=z^2+a$ and put $P_i=P_i(c)$,
$D_i=(f_c^i)'(c)$, $E_i=|D_{i+1}|$, $W_i=\sum_{j\le i}|D_j|^{-1}$
and $\sigma_i=\sum_{j\le i}D_j^{-1}$. Let $d_i$ be the distance to
centers of period at most $i+1$. Assume $c$ satisfies `InfiniteReturns`
and fails the [coverage condition](MandelbrotArea/AreaDisks.lean).
Fix $B\ge1$. A time $k$ is shielded if every point $x$ that reaches
zero by time $k$ satisfies $r^2\le B|x-c|$, where $r=|P_k|$.

### All Taylor orders without a close pair

Fix $T,L\ge1$, $N\in\mathbb N$ and $\varepsilon>0$. There are
$A\ge1$, $0<\delta<1/2$ such that for all sufficiently small
shielded returns there is a single $m$ with
$$
 N(m+1)<k,\qquad Tr<|P_m|\le Ar,\qquad |P_j|>Ar\quad(j<m).
$$
For $|a-c|\le R$ where $R=\min(\delta d_k,Lr^2/W_m)$,
[every bounded visit](MandelbrotArea/RimReturnPlanePivotDirect.lean)
$i\le k$ with $|P_i|\le Tr$ satisfies
$$
 |P_i(a)-P_i|\le\varepsilon |P_i|,\qquad
 R^j |P_i^{(j)}(c)|\le j!\,\varepsilon |P_i|\quad(j\ge1).
$$
The [derivatives](MandelbrotArea/RimReturnPlanePivotOrders.lean)
are in parameter space. The **early** mass $W_m$ sets one radius.
The other radius still uses the distance $d_k$ at the full horizon.
The [reciprocal version](MandelbrotArea/RimReturnPlanePivotAll.lean)
gives $r|1/P_i(a)-1/P_i|\le\varepsilon$ for every $i\le k$
without a restriction on $|P_i|$, with its own choice of constants.

Indeed [the first entry](MandelbrotArea/RimReturnPlanePivotEntry.lean)
to a suitable band has small relative motion by the joint estimate
below. On the half disk of radius $d_k/2$ the
[ratios](MandelbrotArea/RimReturnPlanePivotRatio.lean)
$P_m(a)/P_i(a)$ are bounded for all $i$. Apply Schwarz's lemma
and the uniform lower bound on $|P_i|/r$ to pass to reciprocals.

### A significant sum forces a center

For fixed $T,N,\varepsilon$ one can choose $A,C\ge1$ and an $m$
as above with the following [simultaneous bound](MandelbrotArea/RimReturnPlanePivotSigned.lean)
for all $i\le k$, $M\ge1$ with $|P_i|\le Mr$.
$$
 E_i|\sigma_i|\le M^2\left(\varepsilon|\sigma_m|
          +8\log(CM)r^2/d_k\right).
$$
The [earlier estimate](#absolute-motion-and-the-complex-sums)
uses an expanding collision and makes both coefficients small.
Here no collision is required. Only the coefficient of the
earlier signed sum can be prescribed. Koebe gives a small phase
derivative at $m$, and the [logarithmic derivatives](MandelbrotArea/RimReturnPlanePivotLog.lean)
of the critical ratios control the difference between velocities.

* Fix $\beta>0$, $T\ge1$. Suppose $|P_i|\le Tr$ and
  $E_i|\sigma_i|\ge\beta W_k$. Then
  [$W_k d_i\le K r^2$](MandelbrotArea/RimReturnPlanePivotPrefix.lean).
  The period cutoff is **$i+1$**, while the mass includes the later
  steps through $k$. Apply the bound at the shorter shielded time $i$,
  with shield constant $T^2 B$, and absorb the early term.
* For [the original cutoff](MandelbrotArea/RimReturnPlanePivotClose.lean)
  one can replace $W_k$ in both hypothesis and conclusion by any
  $W$ bounding $|\sigma_j|$ for $j<k$.

### A significant sum forces separation

Fix $M,T\ge1$, $\theta,\eta,\beta,\alpha>0$. Suppose $l\le k$,
$|P_l|\le Mr$, $E_l\ge\theta$ and $|\sigma_l|\ge\beta W_k$.
There is $\delta>0$ depending only on the fixed data such that
[the following holds](MandelbrotArea/RimReturnPlanePivotSeparate.lean)
for every shielded $k$. If $i\le k$, $|P_i|\le Tr$, $E_i\ge\eta$ and
$$
 i\le l\quad\text{or}\quad W_k-W_i\ge\alpha W_k,
$$
then **every** other $j\le k$ satisfies $|P_i-P_j|>\delta r$.
No lower bound on $E_j$ is needed, including when $j<i$.

Indeed a close pair starting with a strong visit in the given
range would have a fixed expansion by the subsequent sum or the
remaining mass. This contradicts cancellation at $l$. The local
count and derivative floor also handle pairs in reverse time order.
[Any sufficiently close strong pair](MandelbrotArea/RimReturnPlanePivotTail.lean)
in a fixed band must start after $l$, with at least $\beta W_k/2$
mass between $l$ and its start, and less than $\alpha W_k$ mass left.

The [two coverage tests](MandelbrotArea/RimReturnPlanePivotTest.lean)
follow by contradiction. It remains open whether the required large
responses and conflicting center distances or pairs occur for every
infinitely renormalizable parameter.

## Returning orbits at nearby parameters

Use the [shield and prefix hypotheses below](#strong-visits-before-preimages-and-folds).
Write $P_n(a)=f_a^n(a)$, $D_n(a)=(f_a^n)'(a)$,
$W_n(a)=\sum_{j=0}^n |D_j(a)|^{-1}$, $\sigma_n(a)=\sum_{j=0}^n D_j(a)^{-1}$.
An omitted argument means the original parameter $c$.

Fix $L,T\ge1$, $\varepsilon>0$ and $N\in\mathbb N$. In each statement
one can choose the constants $A,\eta,d$ for these data. Suppose
coverage fails, $k$ is shielded with $r=|P_k|<d$ and no $j<h$ has
both $|P_j|\le Ar$ and $|D_{j+1}|\ge\eta$. Take **any** $n\le N(h+1)$.

* For $W_n|a-c|\le Lr^2$, [the orbit at $a$](MandelbrotArea/RimReturnPlaneLinearRepeat.lean)
  has $|P_n(a)|>Tr$. If $|P_i(a)|\le Tr$ then $|P_{i+1+n}(a)|>Tr$.
  There is **no upper bound on $i$**, or shield assumption at $a$.
* More precisely, put $J=|P_i(a)|^2+W_n|a-c|$ and $m=i+1+n$.
  If $J\le Lr^2$, the [quadratic formula](MandelbrotArea/RimReturnPlaneLinearLanding.lean)
  and [derivative estimate](MandelbrotArea/RimReturnPlaneLinearCopy.lean) give
  $$
  \begin{aligned}
   |P_m(a)-P_n-D_n(P_i(a)^2+\sigma_n\cdot(a-c))| &\le\varepsilon J|D_n|,\\
   |D_m(a)-D_n D_{i+1}(a)| &\le\varepsilon |D_n D_{i+1}(a)|.
  \end{aligned}
  $$
  If also $D_{i+1}(a)\ne0$, the two [block sums](MandelbrotArea/RimReturnPlaneLinearBlock.lean)
  satisfy
  $$
  \begin{aligned}
    |D_{i+1}(a)(\sigma_m(a)-\sigma_i(a))-\sigma_n| &\le\varepsilon W_n,\\
    \big||D_{i+1}(a)|(W_m(a)-W_i(a))-W_n\big| &\le\varepsilon W_n .
  \end{aligned}
  $$

To see the joint dependence on the parameter and the starting point,
put $H=|x-c|+W_n|a-c|$. When $H\le Lr^2$,
[Lean proves](MandelbrotArea/RimReturnPlaneLinearTogether.lean)
$$
  |f_a^n(x)-P_n-D_n(x-c+(\sigma_n-1)(a-c))|
  \le\varepsilon H|D_n|.
$$
The [phase derivative](MandelbrotArea/RimReturnPlaneLinearDerivative.lean)
differs from $D_n$ by at most $\varepsilon|D_n|$.
A [lift back to the starting disk](MandelbrotArea/RimReturnPlaneLinearDisk.lean)
bounds the full displacement by $12H|D_n|$. Apply a
[Cauchy estimate along a complex line](MandelbrotArea/RimReturnPlaneLinearDirection.lean),
then a second one in $x$. Koebe's quarter theorem and absence of
preimages give [relative control](MandelbrotArea/RimReturnPlaneLinearRelative.lean)
in units of $|P_n|$. Substitution of $x=P_i(a)^2+a$ gives the
claims about repeated blocks. These results leave open the case
where the required strong visits occur throughout the tested prefixes.

## Strong visits before preimages and folds

Write $f(z)=z^2+c$, $P_n=f^n(c)$, $D_n=(f^n)'(c)$, $E_n=|D_{n+1}|$,
$W_n=\sum_{j=0}^n1/|D_j|$ and $\sigma_n=\sum_{j=0}^n1/D_j$.
Let $d_n$ be the distance to a center of period at most $n+1$.
Here $c$ satisfies `InfiniteReturns`. Fix $B\ge1$. A time $k$ is
shielded if $r^2\le B|x-c|$ for every $x$ with $f^l(x)=0$, $l\le k$,
where $r=|P_k|$.

### A coverage test without any collision

Fix $T\ge1$, $L>0$ and a positive integer $N$. Suppose coverage fails.
There are $A\ge1$, $\eta,d>0$ such that the following holds
whenever $k$ is shielded and $r<d$. If
$$
 0\le j<h,\quad E_j\ge\eta \quad\Longrightarrow\quad |P_j|>Ar,
$$
then **every** $n\le N(h+1)$ satisfies all three conclusions.

1. [The iterate $f^n$ is injective](MandelbrotArea/RimReturnPlaneClearThrough.lean)
   on $B(c,Tr^2)$.
2. [The closed disk](MandelbrotArea/RimReturnPlaneClearAbsent.lean)
   contains no point reaching zero by time $n$.
3. [Parameter centers](MandelbrotArea/RimReturnPlaneClearCenters.lean) satisfy
   $$
     W_n d_n > L (1+\log(W_n/S_n))r^2,\qquad
     S_n=\max_{i\le n}|\sigma_i|.
   $$
   In particular $W_n d_n>Lr^2$.

Thus [any one failure](MandelbrotArea/RimReturnPlaneClearCoverage.lean)
of the first two conclusions or of $W_n d_n>Lr^2$ for arbitrarily
large $A$, small $\eta$ and small $r$ gives coverage, keeping
$B,T,L,N$ fixed. The index $n$ need not be at most $k$.
This removes the expanding collision hypothesis from the second
[earlier test](#a-necessary-gap-before-a-nearby-center). The new test
only needs $W_n$, even if $n$ is much earlier than $k$.
It remains open whether one can always find such failures or
handle parameters with strong visits throughout the tested prefixes.

### How a preimage forces a strong visit

* Fix $C\ge1$. Take a record minimum $h<k$ with $|P_h|>Ar$ for a
  sufficiently large $A=A(B,C)$. For an earlier zero $f^i(x)=0$,
  $i<h$, $0<|x-c|\le 2Cr^2$, [insulation](MandelbrotArea/RimReturnPlaneMassInsulation.lean)
  rules out any zero of $f^h$ within distance $2|x-c|$ of $x$.
  The [circle estimate](MandelbrotArea/RimReturnPlaneMassRing.lean)
  bounds $|f^h|$ on $B(x,|x-c|)$ by a constant times $|P_h|$.
  [Two omissions](MandelbrotArea/RimReturnPlaneClearEarlier.lean)
  therefore give $|x-c|\,|(f^i)'(x)|\le K|P_h|$.
* If $f^n(y)=0$ with $|y-c|\le Cr^2$, then
  [$\min_{j\le n}|P_j|\le K'|P_h|$](MandelbrotArea/RimReturnPlaneClearBranch.lean).
  Otherwise $n<h$, and early clustering supplies an isolated zero
  $x$ of depth $i\le n$ with a univalent branch on a large disk.
  Koebe growth from $x$ to $c$ gives
  $|P_i|\le2|x-c|\,|(f^i)'(x)|$, contradicting the preceding bound.
  This comparison itself needs no failure of coverage.
* Failure of coverage [supplies the record](MandelbrotArea/RimReturnPlaneMassLevel.lean)
  with $Ar<|P_h|\le A'r$ when $r$ is small.
  [Retaining a strong visit](MandelbrotArea/RimReturnPlaneClearPrior.lean)
  gives $j\le n$, $|P_j|\le A''r$, $E_j\ge\eta$.
  The [fraction theorem](MandelbrotArea/RimReturnPlaneClearFraction.lean)
  allows $M(j+1)\le\min(n+1,k+1)$ for any prescribed integer $M\ge1$
  after adjusting the constants. Apply this with $M=N+2$.
* At a record $m$, [absence of all roots through depth $m$](MandelbrotArea/RimReturnPlaneClearUnivalent.lean)
  on a disk implies injectivity of $f^m$ on a fixed fraction of it.
  Each $f^i$ for $i<m$ omits zero and a point of size comparable to
  $|P_i|$ by the [ordering lemma](MandelbrotArea/RimReturnGapTubeOrder.lean).
  Schottky's estimate bounds the logarithmic derivatives, so a smaller
  disk cannot contain a pair mapping to opposite values.
  Apply this at the [first entry to a larger band](MandelbrotArea/RimReturnPlaneClearEntry.lean).
  Choosing the band again makes all tested times precede that entry.
  The logarithmic saving follows from the
  [earlier center comparison](MandelbrotArea/SurgeryRootFloorLogarithm.lean).

## Signed sums at close pairs

Use the notation of the preceding section. Fix $T\ge1$, $\eta>0$
and a shielded $k$. Consider $i<j\le k$ with $|P_i|,|P_j|\le Tr$,
$E_i\ge\eta$ and $|P_j-P_i|/r$ sufficiently small.
No assumption on $D_j/D_i$ is needed.

* [Independently of coverage](MandelbrotArea/RimReturnPlaneMassCost.lean),
  if $W_k-W_i\ge\varepsilon W_k$, then
  $W_j-W_i\ge\delta W_k$ for some fixed $\delta>0$.
  In particular $W_j/W_k$ stays bounded below.
* If coverage fails, [both endpoints](MandelbrotArea/RimReturnPlaneMassEnds.lean)
  satisfy $|\sigma_i|,|\sigma_j|\le\varepsilon W_k$.
  For some $\gamma>0$ and [every $j\le l\le k$](MandelbrotArea/RimReturnPlaneMassFold.lean),
  $$
    |\sigma_l|\ge\varepsilon W_k
    \quad\Longrightarrow\quad
    |\sigma_{l-j+i}|\ge (1+\gamma)|\sigma_l|.
  $$
  The [bound for all later sums](MandelbrotArea/RimReturnPlaneMassOscillation.lean) is
  $$
    \max_{i\le l\le k}|\sigma_l|
    \le (W_j-W_i)/2 +\varepsilon W_k.
  $$
  The tolerance on $|P_j-P_i|/r$ may depend on $\varepsilon>0$.

Indeed, both a positive mass fraction after $i$ and, if coverage
fails, a large partial sum from $i$ onward give a [local count
and hence expansion](MandelbrotArea/RimReturnPlaneMassWindows.lean).
This recovers a fixed expansion factor for $E_j/E_i$ as well.
[Transport](MandelbrotArea/SurgeryRootFloorTransported.lean) then
gives the backward inequality. A large maximum on an interval
starting no later than $i$ must precede $j$. Use both endpoint
bounds and $|\sigma_l-\sigma_i|\le|W_l-W_i|$ to get the factor $1/2$.

In particular [one maximum](MandelbrotArea/RimReturnPlaneMassBefore.lean)
forced by a nearby center precedes the end of **every** such pair
starting in the interval. A [coverage test](MandelbrotArea/RimReturnPlaneMassTest.lean)
checks proximity in cumulative mass to strong visits only at times
strictly between $i$ and $j$, through the cutoff for the center.
It requires a separate upper bound on the mass accumulated from a
cleared prefix to $i$.

## Cancellation at strong visits

Suppose $c$ satisfies `InfiniteReturns`. Let $f(z)=z^2+c$,
$P_n=f^n(c)$, $D_n=(f^n)'(c)$ and $E_n=|D_{n+1}|$. Write
$$
 W_n=\sum_{l=0}^n 1/|D_l|,\qquad \sigma_n=\sum_{l=0}^n 1/D_l .
$$
Fix $B\ge1$. Put $r=|P_k|$ and suppose $k$ is shielded, meaning
$r^2\le B|z-c|$ for every $z$ with $f^l(z)=0$ and $0\le l\le k$.
Write $d_n$ for the distance to centers of period at most $n+1$.

### Absolute motion and the complex sums

Fix $T\ge1$, $\eta>0$, $A>1$. Take $i<j\le k$ with
$|P_i|,|P_j|\le Tr$, $E_i\ge\eta$ and $|D_j|\ge A|D_i|$.
If coverage fails, for every $\varepsilon>0$ and all sufficiently
small $|P_i-P_j|/r$, [Lean proves](MandelbrotArea/RimReturnPlaneMassWeights.lean)
$$
 E_n|\sigma_n|\le\varepsilon M^2(1+\log M)W_k
 \quad(n\le k,\ M\ge1,\ |P_n|\le Mr).
$$
The collision tolerance works for **all** $n,M$ at once. In
particular the ratio $|\sigma_n|/W_k$ goes to zero at every
bounded relative position where $E_n$ stays bounded below.

For a [stronger form](MandelbrotArea/RimReturnPlaneMassSum.lean),
choose $K\ge1$ before the collision tolerance. There are $L\ge K$
and a single earlier record $h<k$, $Kr<|P_h|\le Lr$, such that
the upper bound above can be replaced by
$$
 \varepsilon M^2\left(|\sigma_h|+(1+\log M)r^2/d_k\right).
$$
Here $L$ is also fixed before the collision. For the parameter velocity
$V_n=P_n'/P_n$, [the same proof](MandelbrotArea/RimReturnPlaneMassAbsolute.lean)
bounds $r^2|V_n|$ by this expression without $M^2$.
The earlier [relative estimate](#parameter-motion-across-the-whole-orbit-segment)
controlled $V_n-V_k$ and allowed a common velocity.

### One large phase derivative among early records

A record $h$ means $|P_h|\le|P_l|$ for $l\le h$.
[Independent of coverage](MandelbrotArea/RimReturnPlaneMassLone.lean),
for every $\alpha>0$ there is $C\ge1$ such that at most one
record $h<k$ with $|P_h|>Cr$ can have
$r^2|D_h|>\alpha|P_h|$.

* If no root of $f^h$ lies within $2R$ of $c$, the estimate for
  [near zeros](MandelbrotArea/RescaleAccurate.lean) gives
  $|f^h|\ge |P_h|/64$ on $B(c,R)$. A derivative estimate for
  its reciprocal gives [$R|D_h|\le256|P_h|$](MandelbrotArea/RimReturnPlaneMassDichotomy.lean).
* Take $R$ a fixed large multiple of $r^2$. For a root $x$ at
  depth $h$ within $2R$, put $s=|x-c|$. Shielding gives $s\ge r^2/B$.
  When $C$ is large, [early clustering](MandelbrotArea/RimReturnPlaneSeparatorEarlyBranch.lean)
  places all roots of depth through $h$ on this scale within
  an arbitrarily small fraction of $s$ from $x$.
  The circle of radius $s$ about $x$ then has a neighborhood on which
  $|f^h|\ge |P_h|/256$. [Harnack and the maximum principle](MandelbrotArea/RimReturnPlaneMassRing.lean)
  give $|f^h|\le C_0|P_h|$ inside, with $C_0$ absolute since the
  circle contains $c$. At any earlier root $y$, $|f^h(y)|\ge |P_h|$.
  Hence [Schwarz's lemma](MandelbrotArea/RimReturnPlaneMassEarlier.lean)
  excludes such a $y$ near $x$. This gives
  [clearance of every earlier depth](MandelbrotArea/RimReturnPlaneMassInsulation.lean)
  on any prescribed fixed multiple of $r^2$.
* Failure of coverage supplies [two records](MandelbrotArea/RimReturnPlaneMassMarker.lean)
  in fixed bands above $Cr$. At least one has small phase slope.
  Use $V_h=D_h\sigma_h/P_h$ there to bound the common velocity.
  Separately, the [rate alternative](MandelbrotArea/RimReturnPlaneMassRecord.lean)
  uses the same clearance to bound either $r^2|V_h|$ or
  $r^2|V_h-L_h|$ relative to $W_k$, with $L_h=(D_hP_h)'/(D_hP_h)$.

### A necessary gap before a nearby center

Fix $J>0$. If coverage fails, [there exist](MandelbrotArea/RimReturnPlaneMassHole.lean)
$\varepsilon>0$ and $C\ge1$ depending only on $c,B,J$.
Choose the collision constants as above and test thresholds $M\ge1$,
$\theta>0$. For sufficiently close expanding collisions, consider
any $a$ with $P_n(a)=0$, $n\le k$ and $W_k|a-c|\le Jr^2$.
There must be $h<l\le n$ such that
$$
 |P_h|\le2Cr,\quad |P_m|>Cr\ (m<h),\quad
 W_l>W_h+\varepsilon W_k,\quad |\sigma_l|>\varepsilon W_k.
$$
Every $m\le k$ with $|P_m|\le Mr$ and $E_m\ge\theta$ satisfies
$|W_l-W_m|>\varepsilon W_k$. The same $h$ works for every such center.
The proof combines [localization](MandelbrotArea/SurgeryRootFloorLocalized.lean)
and [delay](MandelbrotArea/RimReturnPlaneMassDelay.lean) with cancellation
at a separated first entry and $|\sigma_l-\sigma_m|\le|W_l-W_m|$.

Consequently [either test](MandelbrotArea/RimReturnPlaneMassCoverage.lean)
suffices for coverage. One needs arbitrarily close expanding collisions
and a center as above with a single fixed $J$.

1. For every $\varepsilon>0$ one can arrange that every $W_l$ up to
   $n$ above $\varepsilon W_k$ lies within $\varepsilon W_k$ of a
   tested $W_m$. The fixed visit and collision bounds may depend on
   $\varepsilon$.
2. For every $C\ge1$ one can instead arrange $|P_m|>Cr$ for all $m<n$.
   The fixed collision bounds may depend on $C$.

Neither the required collisions nor the center and gap conditions
have been established for every infinitely renormalizable parameter.

## Precritical encounters and sums over all depths

Write $f(z)=z^2+c$, $\Lambda_i(z)=|(f^i)'(z)|$, $P_i=f^i(c)$
and $D_i=\Lambda_i(c)$. Assume $c$ has no attracting cycle.
For a positive scale $R$, a segment of length $n$ starting at $z$
has **clearance $R$** if $|f^i(z)|\ge R$ for $0\le i<n$.
The terminal point is unrestricted. A root of depth $j>0$ is a
point $x$ with $f^j(x)=0$.

### One power of the derivative

Take a root $x$ and a segment from $z$ to $y=f^n(z)$, $n>0$.
Both segments, of lengths $j$ and $n$ respectively, have clearance
$R$. Put $L=\Lambda_j(x)$. There is an absolute $\delta>0$ such that
$$
 |y-x|\le r,\qquad 0<r,\qquad Lr\le\delta R
$$
give a holomorphic right inverse of $f^n$ on $B(y,250r)$ sending
$y$ to $z$. [The proof](MandelbrotArea/RimReturnPlaneRootLinear.lean)
only excludes attracting periods through $j+n$.
It requires no upper bound on $|x|/R$, $L$ or the durations.

* The earlier [first-entry estimate](MandelbrotArea/RimReturnGapInverse.lean)
  already gives an inverse near zero. In
  [physical coordinates](MandelbrotArea/RimReturnPlaneRootReal.lean)
  the radius is $256dR$ at a landing of modulus at most $dR$
  with clearance $R/2$, for an absolute $0<d\le1/8$.
* Apply this first to the root. The
  [source disk](MandelbrotArea/RimReturnPlaneRootCover.lean)
  of radius $dR/(4L)$ at $x$ lands in $B(0,dR)$ with clearance $R/2$.
  Append these $j$ steps to the original segment. The inverse over the
  new landing agrees in its last $j$ steps with the sheet through $x$.
  [Cancel those steps](MandelbrotArea/RimReturnPlaneRootStrip.lean)
  and take $\delta=d/1024$.
* At a shielded time $k$, with $u=P_k$, a uniform multiple of $|u|$
  works as clearance for **every root through depth $k+1$**.
  Thus [the inverse radius](MandelbrotArea/RimReturnPlaneRootSharp.lean)
  is proportional to $|u|/L$ for prefixes of fixed relative clearance.
  The separate [depth test](MandelbrotArea/RimReturnPlaneRootDepth.lean)
  still costs $L^2$. For $|x|\le T|u|$, $1\le L'$ bounding $L$ and
  $f^j(x)=0$, sufficiently small $(L')^2|P_i-x|/|u|$ forces a preimage
  of zero of depth in $(k,i]$ arbitrarily close to $c$ in units of
  $|u|^2$. This holds for `InfiniteReturns` with the threshold
  depending on $T$, the shielding constant and the requested accuracy.
  It applies to [both signs of a chart root](MandelbrotArea/RimReturnPlaneRootBoth.lean).

### Summing over the whole family

For **all** pairs $(x,j)$ with $j>0$, $|x|\le TR$, $f^j(x)=0$ and
clearance $R$, [Lean proves](MandelbrotArea/RimReturnPlaneRootSquares.lean)
$$
  \sum_{(x,j)}\Lambda_j(x)^{-2}\le C T^2
$$
with an absolute constant and $T>0$. Each source disk of radius
$dR/(4\Lambda_j(x))$ enters $B(0,2dR)$ for the first time at $j$.
Overlap therefore forces equal depths. For equal depths, agreement
of the inverse branches [forces equal roots](MandelbrotArea/RimReturnPlaneRootOccupy.lean).
The disks lie in $B(0,2TR)$, giving $C=64/d^2$ by area.
For a disk of radius $\rho$ **anywhere**, if it contains at least
two distinct roots in this family, the source radii for these roots
are at most $2\rho$. The [local bound](MandelbrotArea/RimReturnPlaneRootLocal.lean)
is then $144(\rho/(dR))^2$, independently of $T$ and the disk center.

### All encounters predict the same time

Suppose a segment of length $N$ starting at $z$ has clearance $R$.
Consider all times $0\le i\le N$ and all roots $x$ of depths $j>0$
with clearance $R$ such that
$$
 4\Lambda_j(x)|f^i(z)-x|<dR .
$$
For an absolute $d>0$, if any such encounters exist, **all give
the same $m=i+j\ge N$**. Indeed, each predicts
[the first entrance](MandelbrotArea/RimReturnPlaneRootPredict.lean)
in $B(0,2dR)$. For each encounter the
[extended multiplier](MandelbrotArea/RimReturnPlaneRootAppend.lean)
satisfies $\Lambda_m(z)\le 2\Lambda_j(x)\Lambda_i(z)$.
If a disk of radius $\rho$ contains the orbit at a set $I$ of at
least two times before $m$, the same proof gives
$$
  (dR)^2\sum_{l\in I}\Lambda_l(z)^2
  \le (24\rho\Lambda_j(x)\Lambda_i(z))^2.
$$

In particular take $z=c$, an encounter at $n$ and $L=\Lambda_j(x)$.
For $i<j+n$, $l\le j+n$, $i\ne l$, one has
[the spacing estimate](MandelbrotArea/RimReturnPlaneRootPost.lean)
$$
 dR D_i\le8L D_n |P_l-P_i|.
$$
Thus if $|P_i|\le TR$, $D_{i+1}\ge\eta>0$ and $L D_n R\le K$,
a sufficiently close collision at scale $R$ rules out such an
encounter at the corresponding accuracy. This argument does not
force an encounter with bounded cost on every orbit. The parameter
coverage inequality remains open.

### Total cost on a central chart

There is also a direct proof from the analytic cuts. At a marked
inverse sheet of depth $m$ containing $c$, each $f^i$ for $i<m$
[omits both zero and $-P_i$](MandelbrotArea/RimReturnPlaneRootReflect.lean).
The latter follows from injectivity at time $m$ and $f(-P_i)=f(P_i)$.
A [connected pullback estimate](MandelbrotArea/RimReturnPlaneRootPrior.lean)
at the shortest depth supplies an earlier preimage close to $c$.
If there is no second preimage at comparable scale, the
[empty annulus argument](MandelbrotArea/RimReturnPlaneRootSqueeze.lean)
uses the reflected omissions after an intermediate iterate.
Consequently the [sum of cut costs](MandelbrotArea/RimReturnPlaneRootTotal.lean)
can be made arbitrarily small independently of the number of sheets
at any scale, for sufficiently small central targets relative to the
clearance. Taking zero as the common test point gives a
[central inverse](MandelbrotArea/RimReturnPlaneRootCentral.lean)
without a shielding hypothesis.

## Parameter motion across the whole orbit segment

Let $c$ satisfy `InfiniteReturns`. Put $f(z)=z^2+c$, $P_n=f^n(c)$,
$D_n=(f^n)'(c)$, $E_n=|D_{n+1}|$ and $X_n=P_n/P_k$. Write
$V_n=P_n'/P_n$ and $L_n=(D_nP_n)'/(D_nP_n)$ for the two logarithmic
**parameter** derivatives. Let $d_k$ be the distance from $c$ to
the nearest center through period $k+1$.

Fix $B,T\ge1$ and $\eta>0$. Assume $k$ is shielded, meaning
$|P_k|^2\le B|z-c|$ whenever $f^a(z)=0$ for some $a\le k$.
Take a strong pair $i<j\le k$, with $|X_i|,|X_j|\le T$ and
$E_i\ge\eta$. We consider collisions $|X_i-X_j|\to0$.

### Two coverage tests

Suppose coverage fails at $c$. The following two conclusions
give [sufficient tests for coverage](MandelbrotArea/RimReturnPlaneFlatCoverage.lean)
by contraposition.

1. For every strong collision, [Lean proves](MandelbrotArea/RimReturnPlaneFlatUniversal.lean)
   $d_k |L_i-L_j|\to0$. This removes the restriction to neutral
   collisions. Previously the upper bound was $2\log|\mu|$ for a
   limiting multiplier $\mu$.
2. If $|D_j|\ge A|D_i|$ for a fixed $A>1$, there is
   [simultaneous control](MandelbrotArea/RimReturnPlaneFlatExpansion.lean)
   of all $0\le n\le k$. For any $\varepsilon>0$ and every
   sufficiently close such pair,
   $$
   \begin{aligned}
   d_k |V_n-V_k| &\le \varepsilon(1+\log^+ |X_n|),\\
   d_k |L_n| &\le \varepsilon(1+\log^+ |X_n|+\log^+(1/E_n)).
   \end{aligned}
   $$
   Here $\log^+ t=\max(0,\log t)$. The time $n$ may follow $j$.
   Neither a strength threshold nor a position bound is required at $n$.

The first test needs a nonvanishing scaled rate difference. The second
needs a single nonvanishing weighted quantity from the displayed
inequalities. These tests do not establish either occurrence at an
arbitrary infinitely renormalizable parameter.

### A small pair controls all weighted rates

The [uniform comparison](MandelbrotArea/RimReturnPlaneFlatFinite.lean)
has content before multiplying by $d_k$. Suppose, for some fixed
$\sigma>0$, that $|X_i|\ge\sigma$ and $|X_l-X_i|\ge\sigma$
for $l<j$, $l\ne i$. For sufficiently close pairs, $V_i\ne V_j$,
and the two inequalities hold with $d_k$ replaced by $1$ and
$\varepsilon$ by $C |V_i-V_j|$. The constant depends on $c,B,T,\sigma$.
The proof works without a relative velocity assumption.

* An [isolated collision](MandelbrotArea/RimReturnPlaneFlatIsolated.lean)
  forces the local bound for quadratic differentials, by ruling out
  a return barrier using the inverse theorem on the clear set.
* [Testing two fields together](MandelbrotArea/RimReturnPlaneFlatColumn.lean)
  cancels their scalar defects. The field of the close pair has a
  pole of uniformly positive strength on the collision disk.
  After [subtracting an analytic function](MandelbrotArea/RimReturnPlaneFlatLocal.lean),
  all later double-pole fields have bounded contributions on a suitable
  test circle. The local visit count and the derivative floor through
  $k$ suffice for this step.
* [Absorbing the cost](MandelbrotArea/RimReturnPlaneFlatDetect.lean)
  of the close pair leaves the logarithmic losses from the test at $n$.
  The [selection argument](MandelbrotArea/RimReturnPlaneFlatSelect.lean)
  finds a suitable first pair inside any bounded cluster. For an
  expanding pair the local count is automatic. The previously proved
  [velocity estimate](MandelbrotArea/RimReturnPlaneMotionUniversal.lean)
  gives $d_k|V_i-V_j|\to0$ for the selected first pair.

### The limiting multiplier is stationary

Write $a=c+d_k z$ and
$G_k(z)=(f_a^{j-i})'(P_i(a))$. Under failure of coverage,
along an ultrafilter of strong collisions, $G_k$ converges
locally uniformly on $|z|<1$ to $G$ with $|G|\ge1$.
Now [Lean proves](MandelbrotArea/RimReturnPlaneFlatStationary.lean)
$G'(0)=0$ for both alternatives. There is a holomorphic logarithm
$g$ of $G$ satisfying the [quadratic estimate](MandelbrotArea/RimReturnPlaneFlatQuadratic.lean)
$$
 (1-|z|^2)|g(z)-g(0)|\le 2 |z|^2\log |G(0)|.
$$
The estimate forces constancy when $|G(0)|=1$. For $|G(0)|>1$
it still allows higher-order variation.

## Expanding and parabolic collisions

Let $c$ satisfy `InfiniteReturns`. Write $f(z)=z^2+c$,
$P_i=f^i(c)$, $D_i=(f^i)'(c)$, $E_i=|D_{i+1}|$, $u=P_k$ and $X_l=P_l/u$.
Fix $B,T\ge1$ and $\eta>0$. Consider shielded times $k$,
meaning $|u|^2\le B|z-c|$ whenever $f^a(z)=0$ for some $a\le k$.
A strong pair consists of $i<j\le k$ with $|X_i|,|X_j|\le T$
and $E_i\ge\eta$. In a collision $|X_j-X_i|\to0$.

### The two alternatives

Along any ultrafilter of strong collisions the ratios $D_j/D_i$
and $D_{j+1}/D_{i+1}$ have the same finite limit $\mu$.
[Lean proves the dichotomy](MandelbrotArea/RimReturnPlaneLagRoots.lean)
without a hypothesis on parameter motion or failure of coverage.

* If $|\mu|>1$, there are fixed $R>0$ and $N$ such that eventually
  at most $N$ of the $X_l$ through **all of $k$** lie within $R$
  of $X_i$.
* Otherwise $\mu$ is a root of unity. For every fixed $R>0$ the
  number of visits within $R$ of $X_i$ through **$i$ alone** tends
  to infinity. The limiting germ $G$ of
  $(f^{j-i}(P_i+uz)-P_i)/u$ fixes zero and has derivative $\mu$.
  Whenever $\mu^q=1$, $q>0$, its $q$-th iterate has a
  [nonzero higher term](MandelbrotArea/RimReturnPlaneLagParabolic.lean),
  $G^q(z)-z=z^{m+1}H(z)$ near zero with $m>0$ and $H(0)\ne0$.

There is also a [finite version](MandelbrotArea/RimReturnPlaneLagUniformCount.lean).
For any positive tolerances $e(m)$ there are $\delta>0$ and $N$
such that if $|X_j-X_i|\le\delta$ and $|D_j/D_i|\le1+\delta$,
then $|(D_j/D_i)^m-1|<e(m)$ for some $1\le m\le N$.
The tolerances can decrease arbitrarily fast. The theorem does
not provide a single bound on the order independent of them.

### A coverage test with no visit count

Fix also $A>1$. For each $\theta>0$ suppose there is $R>0$
such that, for every $\varepsilon>0$, some strong pair as above
has $|X_j-X_i|\le\varepsilon$, $|D_j|\ge A|D_i|$, and the
following property. For all $l<n\le j$ satisfying
$$
 |X_l-X_i|, |X_n-X_i|\le R,\qquad
 E_l,E_n\ge\theta,\qquad |D_n|\ge(1+\theta)|D_l|,
$$
require
$$
 |V_l-V_n|\le\varepsilon\max(|L_l|,|L_n|),\qquad
 V_l=P_l'/P_l,\quad L_l=(D_lP_l)'/(D_lP_l)
$$
where the last two derivatives are in the parameter.

Then [coverage holds](MandelbrotArea/RimReturnPlaneLagCoverage.lean).
Indeed, there is a [uniform neighborhood](MandelbrotArea/RimReturnPlaneLagNeighborhood.lean)
of every sufficiently accurate expanding pair containing only boundedly
many visits. All visits in it are strong and every two are uniformly
expanding in time order. The [scale tends to zero](MandelbrotArea/RimReturnPlaneLagAutomatic.lean)
automatically. This gives the hypotheses of the
[earlier criterion](#coverage-from-slow-collisions-alone).
It remains open whether such pairs with the velocity condition
occur at every infinitely renormalizable parameter.

### Why isolated neutral collisions are impossible

For every fixed $m$, the $m$-fold return based at $P_i$ has
[limiting displacement zero and derivative $\mu^m$](MandelbrotArea/RimReturnPlaneLagPowers.lean)
in the rescaled coordinate. Suppose $|\mu|=1$ and the limiting
position is isolated among the limiting normalized posts. Extra
clearance for each fixed $m$ gives an inverse on a disk of radius
$d_m|u|$ about the endpoint. The [annulus](MandelbrotArea/RimReturnPlaneLagAnnulus.lean)
between that disk and a disk of fixed relative radius contains no
critical values of the iterate, eventually for that $m$.
[Extension by square roots](MandelbrotArea/RimReturnPlaneLagEnlarge.lean)
and the quarter theorem thus give a [single stability radius](MandelbrotArea/RimReturnPlaneLagStable.lean)
valid for each fixed power. This contradicts
[instability](MandelbrotArea/RimReturnPlaneLagStrict.lean).
A [fixed count through $i$](MandelbrotArea/RimReturnPlaneLagFinite.lean)
suffices for a uniform expansion gap, as does a fixed fractional
margin in time after a strong $i$.

### Why accumulation forces a root of unity

At $L$ a fixed multiple of $|u|$, work after one squaring, so
$n=i+1$ and $L^2\le |P_n-c|\le C L^2$. A [later strong visit](MandelbrotArea/RimReturnPlaneLagObstruct.lean)
of this kind with $|D_n|\ge\eta$ excludes an approximate identity
for **any** earlier $m\le n$ on the disk about $P_m$ of radius
$|D_m|L^2/1024$, measured in units of $|D_m|L^2$. The time of
the approximate identity can be any positive integer through $k+1$.
A univalent branch [transfers the estimate forward](MandelbrotArea/RimReturnPlaneLagCarry.lean)
to the original scale at $P_n$.

Consequently an earlier weak visit with a short balanced return
has a rescaled affine limit which must be a nonzero translation.
For any rotation about a finite point, some power is uniformly close
to the identity on a bounded disk. This gives the [complex derivative
estimate](MandelbrotArea/RimReturnPlaneLagDirection.lean) without
a guided chart. In particular, [repelling periodic points](MandelbrotArea/RimReturnPlaneLagComplex.lean)
near sufficiently weak earlier visits have a choice of short return
with multiplier close to $1$ in the complex plane.

If the first position has arbitrarily many nearby earlier visits,
some of them must be arbitrarily weak. The [descent on a finite
list of periods](MandelbrotArea/RimReturnPlaneLagTailored.lean)
permits the accuracy and the time cost to depend on the resulting
inverse radius. The resulting short return and the original lag
commute in a common chart. In the limiting argument the short return
is tangent to the identity and is nontrivial on this chart. Comparing
the [first nonzero term of its displacement](MandelbrotArea/RimReturnPlaneLagResonance.lean)
with the two orders of composition forces $\mu^m=1$ for some $m>0$.
The [uniform obstruction](MandelbrotArea/RimReturnPlaneLagNonresonant.lean)
works with moving test points. It gives a [positive derivative
floor](MandelbrotArea/RimReturnPlaneLagEarly.lean) near every
prescribed nonzero multiplier of infinite order, hence the
[local count](MandelbrotArea/RimReturnPlaneLagPrior.lean).

## Coverage from slow collisions alone

[Bridge.coverage](MandelbrotArea/RimReturnPlaneBridgeCoverage.lean)
removes the geometric assumptions from the single collision test.
Assume `InfiniteReturns c`. Put $f(z)=z^2+c$, $P_i=f^i(c)$,
$D_i=(f^i)'(c)$, $E_i=|D_{i+1}|$, $V_i=P_i'/P_i$ and
$L_i=(D_iP_i)'/(D_iP_i)$, using parameter derivatives in $V_i,L_i$.

Fix $B,T\ge1$, $R>0$ and $N\in\mathbb N$. Suppose that for every
$\varepsilon>0$ there are $k$, $i<j\le k$ and $x\in\mathbb C$ satisfying
the [finite orbit test](MandelbrotArea/RimReturnPlaneFlightPass.lean).

* Write $u=P_k$. Require $|u|<\varepsilon$, $|x|\le T$ and shielding,
  meaning $|u|^2\le B|z-c|$ whenever $f^a(z)=0$ for some $a\le k$.
* Both $P_i/u$ and $P_j/u$ are within $\varepsilon$ of $x$.
* The set $I=\{l\le j:|P_l/u-x|\le R\}$ has at most $N$ elements.
  For all $l<n$ in $I$ require
  $|V_l-V_n|\le\varepsilon\max(|L_l|,|L_n|)$.

Then there exists $K>0$ such that, for every sufficiently large $m$,
at least $m$ distinct attracting components $U$ satisfy
$$
  \pi |c-c_U|^2 \le K m\,\operatorname{area}(U),
$$
where $c_U$ is the center. The same conclusion follows from
[interior trials](MandelbrotArea/RimReturnPlaneFlightPass.lean)
with a strong visit and a time margin in place of the count.
These implications do not show that either kind of trial occurs
for every parameter in the class.

### An inverse theorem with unrestricted return times

Work along an ultrafilter. Use only [Fine](MandelbrotArea/RimReturnPlaneDuoDepth.lean)
for now. This means shielding and a pair of normalized positions
approaching each other in a bounded disk, with $E_i$ at the first
visit bounded below by a positive constant. The clear set $D$ is
the complement of zero and the limiting positions of $P_l/u$ for
$l\le k$. Its complement is countable and closed.

[Bridge.over](MandelbrotArea/RimReturnPlaneBridgeEverywhere.lean)
proves the following for every $o\in D$. There exists $d>0$ such that,
for each $\alpha>0$, eventually every segment $z,f(z),\ldots,f^n(z)$
with $n>0$,
$$
  |f^n(z)-uo|\le d|u|,\qquad |f^j(z)|\ge\alpha|u|\quad(0\le j<n)
$$
admits an analytic inverse of $f^n$ on $B(f^n(z),d|u|)$ through $z$.
The starting point can be anywhere and $d$ is independent of $\alpha$.
Thus the [set of failures](MandelbrotArea/RimReturnPlaneContinuationLaw.lean)
is empty. The [focus theorem](MandelbrotArea/RimReturnPlaneOrderedFocus.lean)
supplies Fine for finite trials, and [trial_lifts](MandelbrotArea/RimReturnPlaneOrderedUnrestrictedTime.lean)
now applies.

### Where the test point comes from

1. [Spacing and extra clearance](MandelbrotArea/RimReturnPlaneBridgeSpare.lean)
   give a controlled first entry chart $G$ of order $n$ with $n+1\le j-i$.
   It satisfies $f^n(c+u^2G(z))=uvz$, $G(p)=0$, $1\le |v|\le K$ and
   $1-|p|\ge1/K$. All $|P_l|$ through $k+n+1$ exceed a fixed positive
   multiple of $|u|$.
2. Choose $b_k^2=G(0)$. The point $ub_k$ reaches zero in $n+1$ steps.
   [Koebe's theorem](MandelbrotArea/RimReturnPlaneBridgeGap.lean)
   gives a uniform separation between $b_k$ and every $P_l/u$, $l\le k$.
   Proximity would make $P_{l+n+1}/u$ small. The same argument at zero
   uses $P_n/u$. Consequently a [limit](MandelbrotArea/RimReturnPlaneBridgeSelect.lean)
   $b$ of these test points belongs to $D$.
3. In any fixed compact $W\subset D$ only
   [boundedly many](MandelbrotArea/RimReturnPlaneBridgeVisits.lean)
   positive visits of $f^a(ub_k)/u$ can occur before zero. Indeed,
   for $a=l+1$ with $l<n$, $Y(z)=f^l(c+u^2G(z))$ is univalent and
   omits zero. If $Y(0)/u\in W$, then $Y(p)=P_l$ has size $O_W(|u|)$
   and is separated from $Y(0)$ by a fixed multiple of $|u|$.
   [Reverse growth](MandelbrotArea/RimReturnPlaneBridgeCharge.lean)
   forces $E_l$ to be bounded below. The strong return count applies.

### Joining the target to the test point

[Bend a segment](MandelbrotArea/RimReturnPlaneBridgeBend.lean) between
$o$ and $b$ by replacing $t$ by $t+i\beta t(1-t)$. For distinct
endpoints each excluded point rules out at most one height $\beta$.
The resulting arc has a compact neighborhood in $D$. Precompose
the polynomial with $-\log(1-\rho z)/M$ where
$\rho=1-\exp(-(M+1))$. For large $M$ its image stays within
$(1+\pi)/M$ of $[0,1]$ and contains both endpoints.
This [univalent disk](MandelbrotArea/RimReturnPlaneBridgePath.lean)
persists under [small movements](MandelbrotArea/RimReturnPlaneBridgeStable.lean)
of the two prescribed values.

Pull back this disk at physical scale $u$. When a pullback contains
$c$, the [cut estimate](MandelbrotArea/RimReturnPlaneBridgeCuts.lean)
uses the same test point each time. The number of visits bounds the
number of classes needed for disjointness. [Uniform depth](MandelbrotArea/RimReturnPlaneBridgeUniform.lean)
on the compact chart region lets the total loss of derivative be as
small as required. The [surviving disk](MandelbrotArea/RimReturnPlaneBridgeCompact.lean)
therefore still contains the test point at each stage.
[Carrying the construction](MandelbrotArea/RimReturnPlaneBridgeCarry.lean)
through the full segment gives the [inverse](MandelbrotArea/RimReturnPlaneBridgeLift.lean).

## Testing only the start of the critical orbit

Let $P_i=f_c^i(c)$, $A_i=|P_i|$, $D_i=|(f_c^i)'(c)|$,
$E_i=D_{i+1}$ and $T_i=(i+1)D_i$. A failed inverse at scale
$\eta$ at $i$ means there is no univalent inverse of $f_c^i$
through $c$ on $B(P_i,\eta A_i)$.

### A component or a disk

Fix integers $b,k\ge0$, $K\ge1$ and $\eta>0$.
[Lean gives](MandelbrotArea/SurgeryRootFloorPrefixChoice.lean)
$0<\gamma\le1/4$ and $D>0$ with the following property. Take a
parameter without an attracting cycle. Suppose
$$
 n+1\le bt,\qquad E_n\le K,\qquad
 A_i\ge(1-\gamma)A_n\quad (0\le i<t).
$$
Among these first $t$ indices count only those satisfying **all three**
conditions
$$
 |P_i-P_n|<\eta A_n,\qquad
 T_i\le516^{k+1+b}T_n,\qquad
 \text{failed inverse at scale }\eta.
$$
If at most $k$ such indices exist, at least one conclusion holds.

* Some attracting component $U$ has $t<p(U)\le n+1$ and
  $(|c-a_U|J_U)^2\le D$, with $a_U$ the center and $J_U$ the
  modulus of the multiplier derivative there.
* There is a univalent inverse through $c$ on $B(P_n,\gamma A_n)$.
  In this case $\gamma\le2S E_n$ and
  $\gamma A_n^2\le2 E_n|x-c|$ whenever $f_c^j(x)=0$ for $j\le n$.
  Here $S$ denotes the absolute constant `scaleCost`.

The [explicit derivative cutoff](MandelbrotArea/SurgeryRootFloorPrefixBarrier.lean)
is independent of $K$ and $\eta$. The interval $t\le i<n$ has no
test of any kind. In particular, there is no lower bound on how
close a visit in that interval can come to zero.

### Consequence for coverage

Write $\rho_n$ for the distance from $c$ to the closest preimage
of zero through depth $n$. Let $d_n$ be the distance to the nearest
center of period at most $n+1$.
[The coverage theorem](MandelbrotArea/SurgeryRootFloorPrefixCoverage.lean)
gives constants $\gamma$ as above and $B\ge1$. If $c$ belongs to
the Mandelbrot set outside the attracting locus, the tests hold
infinitely often, and at each such time **at least one** of
$$
 2 S E_n<\gamma,\qquad A_n^2>B\rho_n,\qquad
 d_{n-1}\ge(1+\delta)d_n
$$
holds for a fixed $\delta>0$, then `Ample c` follows.
Indeed, in the absence of coverage the first conclusion above
eventually fails because its periods would be unbounded. The
second conclusion rules out the first two inequalities. It
also gives the shielding needed for the
[small gain theorem](RimReturn.md#a-fixed-gain-at-a-shielded-time-suffices).
Thus the last inequality eventually fails as well.

**Open step.** The returns already available for infinitely
renormalizable parameters can be shielded with small relative gain.
The argument does not show that every such parameter meets the tests.

### Finding an earlier failure with a controlled derivative

1. Consider a contact of order $i<j$. An inverse branch of $f_c^i$
   on $B(P_j,d)$ takes $P_j$ to $P_{j-i}$ and $P_i$ to $c$.
   To exclude contacts near $P_n$, impose only
   $j\le n$, $D_j\le8D_n$, $|P_j-P_n|\le R$, $d\le R$ and
   $i<u$, where $n\le2u$. In their absence, for each $h\le n$
   [there is an inverse](MandelbrotArea/SurgeryRootFloorTaper.lean)
   of $f_c^{n-h}$ through $P_h$ on the disk at $P_n$ of radius
   $(h+1)R/(32(n+1))$. The key is to
   [minimize](MandelbrotArea/SurgeryRootFloorLateMinimum.lean)
   $(n+1)|P_l-P_n|+(l+1)R$ on the last block $n-l\le u$.
   The short inverse to $P_l$ gives $D_l\le8D_n$. For a longer
   pullback, the time penalty separates the remaining possible
   contacts at $P_l$ by the required amount.
2. The [derivative comparison](MandelbrotArea/SurgeryRootFloorTimedLoss.lean)
   is $R T_h\le(128|P_h-P_n|+4R)T_n$. When there is a
   contact, minimize $s=\max(|P_j-P_n|,|P_i-P_j|)$ over the
   admissible pairs of indices. Then $s>0$, and the exclusion
   holds at radius $s/2$. Since $|P_i-P_n|\le2s$, this
   [forces](MandelbrotArea/SurgeryRootFloorTimedHit.lean)
   $T_i\le516T_n$.
3. With a reference point $y$ such that $A_h\ge r=|y|>0$ for
   $h<t$, take $u=\max(t,n-t)$. A sufficiently small failed
   inverse at $P_n$ sufficiently near $y$
   [forces such a pair](MandelbrotArea/SurgeryRootFloorForcePair.lean)
   in any prescribed small relative disk. Here one uses the
   packing argument only on segments ending at $j$ with
   $D_j\le8D_n$. The prefix excludes an almost identity return
   at this fixed relative scale.
4. If $P_i$ has an inverse through $c$ at radius $R=\delta r$
   with $R\le A_i\le2r$, $d\le R/2$, the overlapping branches give
   [the complementary slope estimate](MandelbrotArea/SurgeryRootFloorReflectedExit.lean)
   $R D_{j-i}\le64S A_i^2D_j$. At the same time $A_{j-i-1}/r$
   is arbitrarily small for $d/R$ sufficiently small. The
   initial fraction theorem [produces a component](MandelbrotArea/SurgeryRootFloorProtectedHit.lean)
   with period in $(t,j-i]$ and bounded score.
5. In its absence $i$ also has a failed inverse. If $i\ge t$
   then $i+t<n$ and $D_i\le516bD_n$. This allows
   [induction on the block count](MandelbrotArea/SurgeryRootFloorPrefixFailure.lean).
   Once in the prefix, the radial floor holds throughout the
   earlier orbit. Taking $t=\lfloor n/2\rfloor+1$ at this
   stage [halves the time](MandelbrotArea/SurgeryRootFloorHalfExplicit.lean)
   with loss at most $516$ in $T$. Iteration gives the required
   count. Finally [take](MandelbrotArea/SurgeryRootFloorPrefixRecord.lean)
   $y=(1-\gamma)P_n$ to allow approximate minima.

## Failed inverse disks at separated times

Let $P_i=f_c^i(c)$, $A_i=|P_i|$, $D_i=|(f_c^i)'(c)|$ and
$E_i=2A_iD_i=D_{i+1}$. Suppose $c$ has no attracting cycle.
Call a visit $i$ bad at scale $\eta$ if the inverse of $f_c^i$
through $c$ does not extend univalently over $B(P_i,\eta A_i)$.

### A finite number of bad visits is allowed

Fix $k,m\in\mathbb N$ and $\eta>0$.
[Lean proves](MandelbrotArea/SurgeryRootFloorFewFailures.lean)
that there exists $0<\gamma\le1/4$ with the following property.
Suppose
$$
  t\le n<2^m t,\qquad A_i\ge(1-\gamma)A_n\quad(0\le i<n).
$$
Among $i<t$ with $|P_i-P_n|<\eta A_n$, allow up to $k$ bad
visits at scale $\eta$. There is **no limit** on the number of
other visits. Then there is a univalent inverse through $c$ on
$B(P_n,\gamma A_n)$. In particular
$$
   \gamma\le 2 S E_n,\qquad
   f_c^j(x)=0,\quad j\le n
      \quad\Longrightarrow\quad
       \gamma A_n^2\le 2 E_n |x-c|,
$$
where $S$ is the absolute constant `scaleCost`.
No derivative hypothesis is used. When $E_n\le K$, the last
inequality gives shielding with constant $2K/\gamma$.

There is a stronger [time separation conclusion](MandelbrotArea/SurgeryRootFloorUnprotectedChain.lean)
at an exact minimum. For any $k,m\in\mathbb N$ and $0<\delta\le1$
there is $\gamma>0$ such that failure at scale $\gamma$ at
$n$ with $A_i\ge A_n$ for all $i<n$ forces
$$
 n=i_0,\qquad 2^m i_{j+1}\le i_j,\qquad
 |P_{i_j}-P_n|<\delta A_n\quad(0\le j\le k).
$$
All $i_j$ are positive. Each lacks an inverse of radius $\delta A_n$.
Take $m\ge1$ to force distinct times. Thus failure at arbitrarily
small scales requires arbitrarily long lists of failures at
widely separated times.

### How to double the protected time interval

Fix a target $y$ with $r=|y|>0$ and $A_i\ge r$ for $i<n$.
An interval $[0,t)$ is protected at radius $R$ if each $i<t$
with $|P_i-y|<R$ has an inverse through $c$ of radius $R$.

1. Assume protection with $R=\delta r$ and $0<\delta\le1$.
   For some $0<\alpha\le\delta$,
   [all segments of length at most t](MandelbrotArea/SurgeryRootFloorProtectedSegments.lean)
   ending at $P_j\in\overline B(y,\alpha r)$, $j\le n$, have
   inverse branches of radius $\alpha r$. Otherwise a first contact
   of order $i<t$ reaches $c$, with $|P_i-y|<\delta r$.
   Apply the [reflection estimate](MandelbrotArea/SurgeryRootFloorReflectedSmall.lean)
   to the available inverse at $i$ to deduce $A_{j-i-1}<r$,
   a contradiction. This argument excludes every such contact.
2. If $t\le n$, a positive iterate of length at most $t$ cannot
   be uniformly too close to the identity on the disk of radius
   $\alpha r/10^8$ at $y$. To see this even when many early values
   approach $y$, [shift the center inward](MandelbrotArea/SurgeryRootFloorRadialNoReturn.lean)
   to $(1-4\alpha/10^9)y$. Now the segment to zero has clearance
   from the whole prefix. Near identity propagates to zero, where
   it contradicts evenness on a pair of opposite points.
3. Assume $t\le n\le2t$. For sufficiently small $R'$ proportional
   to $\alpha r$ and $|P_n-y|\le R'$, consider $i\le n$ with
   $n-i\le t$ and $|P_i-P_n|\le R'$. Step 1 bounds $D_i\le8D_n$
   by the absence of attraction. Within a factor of 16 in derivative,
   [packing the branches](MandelbrotArea/SurgeryRootFloorSegmentPacking.lean)
   bounds their number. Too many would produce the near identity
   forbidden in step 2. Summing geometric bands gives
   [$\sum D_i\le C D_n$](MandelbrotArea/SurgeryRootFloorSegmentTotal.lean).
4. [Select a visit](MandelbrotArea/SurgeryRootFloorBranchSelection.lean)
   $l$ in this block and $d=R'D_l/(C D_n)$ with
   $|P_l-P_n|+d\le R'$ and no $P_i$ for $i<l$, $n-i\le t$ inside
   $B(P_l,d)$. A failed inverse there would have contact order $i$
   with $n-i>t$, hence $i<t$, contradicting step 1. Composing at $l$
   [gives the inverse at n](MandelbrotArea/SurgeryRootFloorBlockExtension.lean)
   with radius $R'/(4C)$.
5. [Iterate this doubling](MandelbrotArea/SurgeryRootFloorProtectedDouble.lean)
   any fixed number of times. The contrapositive passes a failure
   back by an arbitrary fixed time factor. Apply it repeatedly.
   For the [approximate minimum](MandelbrotArea/SurgeryRootFloorApproximateRecord.lean)
   use $y=(1-\gamma)P_n$ and count the distinct positive indices
   in the requested prefix.

### Connected access for general returns

Without a radial minimum, a [passage](MandelbrotArea/SurgeryRootFloorPassage.lean)
of width $r$ is a connected set from $P_n$ to zero in
$\overline B(0,B r)$ such that every point of the set has at most
one distinct early value $P_i$, $i<t$, in its open $r$-disk.
Both endpoints must be at least $4r$ from every early value.
The exceptional value can vary with the point. When $n+1\le bt$,
the [connected pullback estimate](MandelbrotArea/SurgeryRootFloorPassagePull.lean)
below still holds with this hypothesis. The key change is
[propagation of near identity](MandelbrotArea/SurgeryRootFloorNoReturn.lean)
along the passage with one local exception at a time.

Take $r=\epsilon A_n$, $B=1/\epsilon$, $0<\epsilon\le1$. If
$E_n\le K$, [the alternative](MandelbrotArea/SurgeryRootFloorAccess.lean)
is a bounded score component of period in $(t,n+1]$ or an inverse
of radius $\delta A_n$, with uniform constants for each $b,K,\epsilon$.
[The line segment suffices](MandelbrotArea/SurgeryRootFloorStraightPassage.lean)
if the endpoints are clear and distinct early values with
$A_i+2r<A_n$ are separated in pairs by at least $2r$.

Consequently, if coverage fails, for each fixed $m,K,\eta>0$
there are $\epsilon>0$ and a shielding constant such that at late
unshielded visits with $E_n\le K$, either some $2^m i\le n$
has $A_i<(1-2\epsilon)A_n$, or [one finds](MandelbrotArea/SurgeryRootFloorUnshieldedRepeat.lean)
$$
  2^m i\le n,\qquad |P_i-P_n|<\eta A_n,\qquad
  (i+1)D_i\le36^m(n+1)D_n .
$$
Here $m$ is an integer and $K\ge1$. At a full radial minimum,
[the same timed visit](MandelbrotArea/SurgeryRootFloorRecordRepeat.lean)
follows from a sufficiently small failed disk alone.

The inverse disk is a dynamical conclusion. It remains to obtain
parameter components in the shielded case, or rule out this case,
and to handle unboundedly many earlier failures.

## Connected pullbacks and the middle of the orbit

Use $P_j=f_c^j(c)$, $A_j=|P_j|$, $D_j=|(f_c^j)'(c)|$ and
$E_j=D_{j+1}=2A_jD_j$. Suppose $c$ has no attracting cycle.
For each integer $b\ge1$ and $K\ge1$ there are constants
$\delta>0$ and $D>0$. Assume only
$$
 n+1\le bt,\qquad E_n\le K,\qquad 2A_n\le A_i\quad (0\le i<t).
$$
[Lean proves](MandelbrotArea/SurgeryRootFloorDiskOrComponent.lean)
at least one of the following conclusions.

* Some attracting component $U$ has $t<p(U)\le n+1$ and
  $|c-a_U|^2 J_U^2\le D$.
* There is a univalent inverse of $f_c^n$ through $c$ on
  $B(P_n,\delta A_n)$.

The second conclusion gives $A_n^2\le (2K/\delta)|x-c|$ whenever
$f_c^j(x)=0$ and $0\le j\le n$. Thus either we have a component
or we have shielding. The lower bound on middle visits in the
[next section](#uniform-inverse-disks-from-a-factor-of-two)
has been removed from this alternative. For the inverse disk
alone the next section still supplies a result without any cap on $E_n$.

[If coverage fails](MandelbrotArea/SurgeryRootFloorUnshieldedEarly.lean),
the second conclusion holds at every sufficiently late qualifying
visit. In particular, when $E_n\le K$ and shielding fails for a
sufficiently large fixed constant, there must be a visit with
$bi\le n$ and $A_i<2A_n$. The factor two is independent of $b,K$.
The constant in the shielding test can depend on both. It remains
open how to force enough components when only the disk is obtained,
or when a very early visit prevents the factor two test.

### A uniform estimate for connected sets

For each $b$ and $\eta>0$ there is $\tau>0$ such that
$n+1\le bt$, $2A_n\le A_i$ for $i<t$, and a connected set $S$
with $c\in S$ satisfy
$$
 f_c^n(S)\subset B(P_n,\tau A_n)
   \quad\Longrightarrow\quad S\subset B(c,\eta A_n^2).
$$
[This estimate](MandelbrotArea/SurgeryRootFloorConnectedPull.lean)
has no derivative hypothesis. It applies to the entire connected
set, even if an intermediate image contains zero.

Use the stronger formulation with initial exclusion $A_i\ge4r$
for $i<t$ and endpoint $A_n+hr\le3r$, where $0<h\le1$.
Replace $A_n$ in the two disk radii by $r$. Here is the induction
on the number $b$ of blocks.

1. A [marked inverse](MandelbrotArea/SurgeryRootFloorMarkedSize.lean)
   of any iterate of length $k$ with $k+1\le bt$, given in unit
   disk coordinates over a disk of radius at most $r/16$ centered
   within $3r$ of zero and sending the center to within $r^2$ of $c$,
   has derivative of modulus at most $C_b r^2$ at the center.
   If $c$ is absent from the inner half, use Koebe's quarter theorem.
   If it is present and $4 A_k\le r$, use the
   [exit derivative floor](MandelbrotArea/SurgeryRootFloorNearZeroSize.lean)
   $256b^{\log_2(27/4)}E_k\ge1$ and distortion. Otherwise the disk
   omits zero, so the image omits all preimages through depth $k$.
   A nearby preimage yields the bound. Consequently a sufficiently
   small concentric target [controls a whole connected set](MandelbrotArea/SurgeryRootFloorUniformMark.lean).
2. Use the induction hypothesis with margin $h/2$. For an inverse
   failure over a small disk, a contact of order $k$ with $n-k>t$
   produces a [connected pullback through $c$](MandelbrotArea/SurgeryRootFloorReflectedPull.lean).
   It contains the point $P_{l-k}$, where $l$ is the terminal time
   at which the lift was attempted. Since $k+1\le(b-1)t$, the
   induction hypothesis gives $A_{l-k-1}<\mu r$ for a prescribed
   $\mu>0$. Also $k\ge t$ by the initial exclusion.
3. If $A_i\ge\mu r$ for all $t\le i<n-t$, apply the
   [block selection](MandelbrotArea/SurgeryRootFloorBlockSelect.lean)
   from the next section, extended to very small targets using
   [expansion between successive visits](MandelbrotArea/SurgeryRootFloorTinyTotal.lean).
   Step 2 rules out every remaining contact, giving an
   [inverse through $c$](MandelbrotArea/SurgeryRootFloorWholePiece.lean).
   Step 1 then bounds $S$.
4. Otherwise choose the last $i$ in the middle with $A_i<\mu r$.
   Step 2 gives an inverse of $f_c^{n-i-1}$ through $P_{i+1}$.
   Apply step 1 to $f_c^{i+1}(S)$ to put it in the disk of radius
   $\mu^2r^2$ about $P_{i+1}$. Since $A_i<\mu r$, the
   [quadratic step](MandelbrotArea/SurgeryRootFloorSplitMark.lean)
   puts $f_c^i(S)$ within $4\mu r$ of $P_i$. Choose $\mu$ small
   enough to invoke the induction hypothesis at $i$ with the
   requested output tolerance. This choice precedes the application
   of step 2 with the new tolerance $\mu^2$.

### From connected pullbacks to a component or shielding

Take $A_n\le2r$ and $E_n\le K$. Unless a component of controlled
score exists, the [initial fraction theorem](MandelbrotArea/SurgeryRootFloorEndFloor.lean)
gives $r\le C A_n$ and $rD_n\le CK$. If $A_i<r$ and all later
$j<n-t$ have $A_j\ge r$, the last inverse from step 4 with
$\mu=1$ gives [$E_i\le C_b rD_n$](MandelbrotArea/SurgeryRootFloorLateExit.lean).
This includes any such $i$ in the final block.

[Induct again on $b$](MandelbrotArea/SurgeryRootFloorFullFloor.lean).
For the last such $i$ in the middle, apply the induction hypothesis
with the new derivative cap because $i+1\le(b-1)t$.
For each such $i$ in the last block apply the initial fraction
theorem directly with the new cap. Thus the absence of a controlled
component implies a positive uniform lower bound on $A_j/r$
for **every** $j\le n$. With $r=A_n/2$ the inverse disk theorem applies.

## Uniform inverse disks from a factor of two

Let $P_j=f_c^j(c)$, $A_j=|P_j|$, $D_j=|(f_c^j)'(c)|$ and
$E_j=D_{j+1}=2A_jD_j$. Assume $c$ has no attracting cycle. There is
a universal $\delta\in(0,1]$ such that
$$
 \left(\forall j<\lfloor(n+1)/2\rfloor,\quad 2A_n\le A_j\right)
 \quad\Longrightarrow\quad
 f_c^n\text{ has a univalent inverse on }B(P_n,\delta A_n)
 \text{ sending }P_n\text{ to }c.
$$
[The disk theorem](MandelbrotArea/SurgeryRootFloorFractionDisk.lean)
requires no derivative bound and leaves the latter part of the orbit
unrestricted. More generally, fix $b\in\mathbb N$ and $\mu>0$.
The same conclusion holds with $\delta=\delta(b,\mu)$ if $n+1\le bt$,
$2A_n\le A_j$ for $j<t$ and $\mu A_n\le A_j$ for $t\le j<n-t$.

Writing $S$ for the universal constant `scaleCost`, Lean deduces
[protection from all preimages](MandelbrotArea/SurgeryRootFloorDiskProtection.lean)
$$
  \delta\le 2 S E_n,\qquad
  f_c^j(x)=0,\quad j\le n
    \ \Longrightarrow\ \delta A_n^2\le 2 E_n |x-c|.
$$
Thus a bound $E_n\le K$ gives shielding with constant $2K/\delta$
directly. This proves a dynamical inverse estimate. Getting a
parameter component with bounded score still requires further work.

### Choosing a disk inside a block

For the induction put $r=A_n/2$ and allow the endpoint to vary in
$(1+\epsilon)r\le A_n\le(3-\epsilon)r$. Assume $A_i\ge4r$ for $i<t$.
Write $d_l=|P_l-P_n|$ and fix $0<R\le\epsilon r/2$. Consider
$I=\{l\le n:n-l\le t,\ d_l\le R\}$, which includes $n$.

1. The [segment inequality](Cubic.md#complementary-inverse-radii) gives
   $D_l\le8D_n$ on $I$. All the marked radii lie in $[r,3r]$.
   In each band $D\le D_l\le2D$ there are at most $N$ marks,
   for a universal $N$ by [the block count](MandelbrotArea/SurgeryVariableDiskBlock.lean)
   applied to $2rD\le E_l\le12rD$.
   [Summing downwards from the maximum](MandelbrotArea/SurgeryRootFloorSumBands.lean)
   gives [$\sum_{l\in I} D_l\le C D_n$](MandelbrotArea/SurgeryRootFloorTerminalTotal.lean)
   with absolute $C\ge8$.
2. Set $w_i=R D_i/(C D_n)$. Minimize
   $d_l+\sum_{i\in I,\ i\le l}w_i$ on $I$.
   [The minimizer](MandelbrotArea/SurgeryRootFloorTerminalSelect.lean)
   satisfies $d_l+w_l\le R$ and
   $|P_i-P_l|\ge w_l$ at every $i<l$ with $n-i\le t$.
   This covers even marks outside $I$.
3. If the inverse through $c$ at $P_l$ fails on radius $w_l$,
   there is a [contact](MandelbrotArea/RimReturnGapVisitHit.lean)
   of some order $k<l$ with $|P_k-P_l|<w_l$. By the previous step,
   $n-k>t$. The initial exclusion gives $k\ge t$. Now $k+1\le(b-1)t$
   and $P_k$ lies in the wider annulus with margin $\epsilon/2$.
   By induction there is an inverse through $c$ at $P_k$ on
   radius $\tau r$. For $w_l\le\eta\tau r$, $\eta\le1/2$,
   [comparison on the overlap](MandelbrotArea/SurgeryRootFloorReflectedSmall.lean)
   forces $A_{l-k-1}^2<16S A_k^2\eta$.
   Since $l-k-1+t<n$, sufficiently small $\eta$ contradicts
   [the lower bound in the middle or the initial exclusion](MandelbrotArea/SurgeryRootFloorMiddleExcludes.lean).
4. Choose $R=\min(\epsilon/2,\eta\tau)r$. We now have the inverse
   at $P_l$. The final $n-l$ iterates have an inverse at $P_n$
   on radius $r$ through $P_l$, with derivative of modulus $D_l/D_n$.
   [Koebe growth](MandelbrotArea/SurgeryRootFloorTerminalLink.lean)
   sends the subdisk of radius $R/(4C)$ into the disk at $P_l$.
   This [completes the induction](MandelbrotArea/SurgeryRootFloorRingInverse.lean).

### Restricting the coverage test by derivative size

Define $W_i=(i+1)D_i$. If $j$ is a closest point to $P_n$
among $P_0,\ldots,P_{t-1}$, where $\lfloor(n+1)/2\rfloor\le t\le n$,
then [$W_j\le36W_n$](MandelbrotArea/SurgeryRootFloorTimedNearest.lean).
For an early $j$ with $R=|P_j-P_n|>0$, minimize
$(n+1)|P_l-P_n|+(l+1)R$ over all $l\le n$. The
[minimizer](MandelbrotArea/SurgeryRootFloorSlopingMinimum.lean)
lies in the second half, has $|P_l-P_n|\le R/2$, and satisfies
$(i+1)R\le(n+1)|P_k-P_l|$ for $k<l-i$. The
[two segment estimates](MandelbrotArea/SurgeryRootFloorSlopingPrefix.lean)
at $n$ and $l$ give the derivative bound.

Consequently the [count and sequence tests](MandelbrotArea/SurgeryRootFloorTimedCount.lean)
for growing $E_n$ in the next section need check only the indices
$j$ with $W_j\le36W_n$, increasing the radius factor by two.
For $n+1\le 2^m t$, [iteration](MandelbrotArea/SurgeryRootFloorTimedPrefix.lean)
gives for each $j<t$ some $i<t$ with
$$
 W_i\le36^m W_n,\qquad |P_i-P_n|\le(2^m-1)|P_j-P_n|.
$$
The [coverage criterion](MandelbrotArea/SurgeryRootFloorTimedCoverage.lean)
at bounded $E_n$ thus only tests $W_i\le36^m W_n$, with a larger
radius factor. We have not yet forced sufficiently many qualifying
returns from infinite renormalization.

## Coverage from an initial fraction of the orbit

Put $P_i=f_c^i(c)$, $A_i=|P_i|$, $D_i=|(f_c^i)'(c)|$ and
$E_i=D_{i+1}=2A_iD_i$. Assume $c$ has no attracting cycle.
For each integer $b\ge1$ and each $K\ge1$ there are uniform
$C\ge1$ and $D>0$. Suppose
$$
   n+1\le bt,\qquad E_n\le K,\qquad
   C A_n< A_j\quad(0\le j<t).
$$
Then [`forward_fraction`](MandelbrotArea/SurgeryRootFloorForwardFraction.lean)
gives an attracting component $U$ with
$$
    t<\operatorname{period}(U)\le n+1,\qquad
    |c-a_U|^2 J_U^2\le D,
$$
where $a_U$ is its center and $J_U$ the modulus of the multiplier
derivative there. In particular $t=\lfloor n/b\rfloor+1$ works.
[Arbitrarily late instances](MandelbrotArea/SurgeryRootFloorForwardCoverage.lean)
give `Ample c`. The early comparison leaves all positions from
$t$ to $n-1$ unrestricted. It uses no distance to a parameter
center, preimage separation, or derivative record.

### The short gap estimate

Let $i<n$, $A_i\le T A_n$, and $R\ge1$. The key
[inequality](MandelbrotArea/SurgeryRootFloorGapSlope.lean) is
$$
 \left(\forall j<n-i,\ A_j\ge 3 R A_n\right)
   \quad\Longrightarrow\quad R E_i\le T^2 E_n .
$$
For $m=n-i-1$ the branch of $f_c^{-m}$ through $P_{i+1}$ is
defined on $B(P_n,2 R A_n)$. Its image misses $c$ since
$A_m\ge3 R A_n$. Koebe's quarter theorem gives
$R A_n\le2 A_i^2 |(f_c^m)'(P_{i+1})|$.
Multiplication by $E_i$ gives the claim by the chain rule.

In particular, suppose $n-i\le t$, $i+1\le bt$ and $E_n\le K$. Put
$p=\log_2(27/4)$ and $R=1+256 b^p T^2 K$. Either some $j<t$
has $A_j<3R A_n$, or $256 b^p E_i<1$. The latter forces an
[early visit](MandelbrotArea/OrbitPowerReturn.lean) with
$b(j+1)<i+1$ and $A_j<16 A_i$. Thus
[`short_pair_radius`](MandelbrotArea/SurgeryRootFloorShortPair.lean)
gives $j<t$ with $A_j\le\max(3R,16T)A_n$.

For the induction on $b$, the
[predecessor alternative](MandelbrotArea/SurgeryRootFloorLinkedVisit.lean)
either supplies the component at period $n+1$ or gives $i<n$ with
$A_i\le T A_n$, $D_i\le(27/4)D_n$ and $E_i\le(27/4)TK$.
Here $T$ depends only on $K$. A gap at most $t$ contradicts
the early comparison by the preceding estimate. A longer gap
gives $i+1\le (b-1)t$. Apply the induction hypothesis at $i$
with its larger cap. The constants can grow with $b$ and $K$.

### Exact period and growing derivatives

For $n>0$ one can keep the exact period by checking the first
$\lfloor(n+1)/2\rfloor$ values. There is a universal nondecreasing
$\Phi\ge1$ such that
$$
  \Phi(E_n) A_n<A_j \quad(0\le j<\lfloor(n+1)/2\rfloor)
$$
forces [full depth](MandelbrotArea/SurgeryRootFloorHalfForward.lean).
Use the [depth function](MandelbrotArea/RimReturnExteriorGrowth.lean)
$\Lambda$, take $b=2$, $T=\Lambda(E_n)$ and $K=\max(1,E_n)$
in the short gap formula. Every remaining $i<n$ satisfies
$n-i\le t$ and $i+1\le2t$. Thus the component has period $n+1$
and score at most $4E_n^2$. [`half_count` and `half_sequence`](MandelbrotArea/SurgeryRootFloorHalfCount.lean)
give coverage for an injective list of such times $n_i$ with
$E_{n_i}^2\le K(i+1)$. The condition on the early radii still
depends on the derivative at the selected time.

### What failure would force

* For each $b,K$, every sufficiently late $n$ with $E_n\le K$
  has a [strong visit](MandelbrotArea/SurgeryRootFloorForwardStrong.lean)
  $i\le\lfloor n/b\rfloor$ with $A_i\le C A_n$ and $E_i\ge\delta$.
  One $\delta>0$ works for all $b,K$, by
  [`Subperiod.retained`](MandelbrotArea/RimReturnGapSubperiodBound.lean).
  In particular $A_n D_i\ge\delta/(2C)$.
* For each $m,K$ there is $T\ge1$ so that beyond any fixed cutoff
  there are [at least $m$ distinct earlier visits](MandelbrotArea/SurgeryRootFloorEarlierVisits.lean)
  with $A_i\le T A_n$ and $D_i\le (27/4)^m D_n$ at every sufficiently
  late $n$ with $E_n\le K$. A
  [two-coordinate ordering argument](MandelbrotArea/SurgeryRootFloorLatePair.lean)
  moves [each predecessor](MandelbrotArea/SurgeryRootFloorLaterPredecessor.lean)
  past a fixed cutoff. [A smaller count](MandelbrotArea/SurgeryRootFloorSparseCoverage.lean)
  infinitely often suffices for coverage. These $m$ visits need
  not lie in the early portion.
* For $c\in M$ this implies a
  [rate restriction](MandelbrotArea/SurgeryRootFloorSubexponential.lean)
  $L^n A_n\to\infty$ along all $E_n\le K$ for every fixed $L>1$.
  The Lean proof uses a separate [preimage estimate](MandelbrotArea/SurgeryRootFloorRate.lean)
  $1\le144\cdot16^j|z-c|$ when $f_c^j(z)=0$.

### Backward and finite sum tests

Write $\rho_t$ for the least distance from $c$ to a point reaching
zero at a time $0\le j<t$, for $t>0$. Two visits $i<n$ with
$A_i,A_n\le r$ imply
[$\rho_{n-i}\le9S r^2$](MandelbrotArea/SurgeryRootFloorSecondVisit.lean)
with the absolute constant $S=$ `scaleCost`. If no early visit
lands in the triple disk, the
[same inverse branch](MandelbrotArea/SurgeryRootFloorLiftVisit.lean)
lifts zero within $9A_i^2$ of $c$. Combining the gap with the
prefix through $i$ [halves the depth](MandelbrotArea/SurgeryRootFloorHalfDepth.lean).
More generally the [induction](MandelbrotArea/SurgeryRootFloorFraction.lean)
works under $\rho_t>C A_n^2$ and gives
[coverage at arbitrarily late successes](MandelbrotArea/SurgeryRootFloorFractionCoverage.lean).
The [finite sum test](MandelbrotArea/SurgeryRootFloorPrefixCharge.lean)
$C A_n^2\sum_{j<t}D_j/A_j<1$ suffices, since
$1\le\rho_t\sum_{j<t}D_j/A_j$.

A parameter with slowly decreasing minimum return radii might
satisfy all these necessary conditions for failure. We have not
excluded this for infinitely renormalizable parameters.

## Coverage from a drop over an interval

Write $f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=(f^i)'(c)$, $E_i=|D_{i+1}|$,
$\rho_i=\min_{0\le j\le i}\min_{f^j(z)=0}|z-c|$. Let $c$ be outside
the attracting locus. Fix $K\ge1$.

**One step.** There are $T\ge2$, $D>0$ depending only on $K$ such
that for every $n>0$,
$$
 E_n\le K,\qquad \rho_{n-1}\ge T\rho_n
 \quad\Longrightarrow\quad
 \exists H,\quad p_H=n+1,\qquad \operatorname{score}(c,H)\le D.
$$
Here $H$ is an attracting component, $p_H$ is its period and the
score is squared distance to the center times squared modulus of
the multiplier derivative there. [Lean combines the two steps](MandelbrotArea/SurgeryRootFloorBoundedDrops.lean)
of the proof. The [return estimate](MandelbrotArea/SurgeryRootFloorDropReturn.lean)
gives a deep critical return for a sufficiently large $T$.
The [exterior transfer argument](RimReturn.md#coverage-from-deep-returns-with-no-energy-bound)
gives the component. In particular the earlier derivative record,
earlier power envelope and lower bound on a cancellation ratio in
the [older tests](#three-tests-for-coverage) are all unnecessary at
a sufficiently large drop. In the reverse direction a return with
$|P_i|\ge1000L|P_n|$ for every $i<n$, $L\ge1$, gives
[$\rho_{n-1}>L\rho_n$](MandelbrotArea/SurgeryRootFloorDeepDrop.lean)
with no upper bound on $E_n$.

**Multiple steps.** Suppose also $c\in M$. Increasing $T$ by a universal
factor, it suffices that $2\le m\le n$, $E_n\le K$ and for some
$y$ with $f^n(y)=0$,
$$
 \rho_{m-1}\ge T4^{n-m}|y-c|.
$$
The root has to have depth $n$. It need not be the closest such root.
The [component and coverage theorems](MandelbrotArea/SurgeryRootFloorWindowComponent.lean)
allow an arbitrary choice of the starting time at each cutoff.
Arbitrarily late successes suffice for coverage.

For the proof, [every preimage](MandelbrotArea/SurgeryRootFloorShadowFloor.lean)
$f^h(x)=0$, $h>0$, satisfies $1\le3\cdot4^h|x|$. Otherwise $f^h$
maps the disk of radius $2|x|$ about zero into the closed disk of
half that radius. To see this, after the first step the difference
from the orbit of $x$ is at most $5|x|^2$. A difference bounded by
$t(1+t)$, $0\le t\le1$, becomes at most $4t(1+4t)$ by the quadratic
identity and the radius two bound along the reference orbit.
Iterating gives the strict trapping needed for attraction.

It follows that if $f^h(x)=f^j(z)=0$, $j<h$, then
[$1\le6\cdot4^h|x-z|$](MandelbrotArea/SurgeryRootFloorRootDistance.lean).
Apply the same difference estimate up to time $j$ and then the preimage
bound with depth $h-j$. Meanwhile $f^{m-1}$ omits $0,c$ on the disk
of radius $\rho_{m-1}$ about $c$. Thus $f^m$ has a
[uniform bound on the half disk](MandelbrotArea/SurgeryRootFloorHalfLimit.lean).
The derivative estimate on the quarter disk shows that an earlier root
close to $y$ would violate separation after $m$ steps. This proves the
[one-step drop needed at the end](MandelbrotArea/SurgeryRootFloorTerminalDrop.lean).

**Variable derivatives.** There is also a single nondecreasing
$\Phi\ge2$ such that it suffices, for every large integer $N$, to
have $N$ distinct positive indices $n$ with
$$
 E_n^2\le K N,\qquad \rho_{n-1}\ge\Phi(E_n)\rho_n.
$$
[The counting proof](MandelbrotArea/SurgeryRootFloorDropCount.lean)
uses the period to distinguish the components. The function $\Phi$
is existential. The results leave open the existence of enough such
drops for every infinitely renormalizable parameter.

## Sparse times and whole renormalization pieces

Take any infinitely renormalizable $c$ and write $P_i=f_c^i(c)$,
$D_i=(f_c^i)'(c)$, $w_i=1/|D_i|$ and $W_n=\sum_{i=0}^n w_i$.
For each $A>0$ there is an $m$ such that
[at every index](MandelbrotArea/SurgerySparseLocal.lean) $i\ge m$,
$$
 \boxed{\qquad \sum_{j=i-m}^{i+m}w_j>A w_i.\qquad}
$$
The same $m$ works for all later indices. For any $\varepsilon>0$
there are $L,N$ such that whenever $n\ge N$ and
$I\subset\{0,\ldots,n\}$ has successive gaps at least $L$,
[Lean gives](MandelbrotArea/SurgerySparseResidue.lean)
$$
 \sum_{i\in I}w_i\le\varepsilon W_n.
$$
This holds simultaneously for all residue classes modulo all $q\ge L$.

### Consequences in the dynamical plane

* For each quadratic-like level of period $q\ge L$ there is a single
  $r>0$ such that the indices of visits $P_i$ within distance $r$
  of any **one** tile carry at most $\varepsilon W_n$ for all $n\ge N$.
  The radius may depend on the level. The proof uses
  [separation from every other label](MandelbrotArea/SurgerySparseClearance.lean)
  on the closed critical orbit.
* Let $K_\infty$ be the intersection of all the renormalization towers.
  There is a single $r>0$ working for the neighborhoods of **all**
  connected subsets of $K_\infty$, including its whole components.
  Choose any one level with $q\ge L$. Every connected subset lies
  within one label at this level, so
  [the tile estimate applies](MandelbrotArea/SurgerySparseTiles.lean).
  Neither conclusion requires shrinking of the little filled Julia sets.

### Proof

If the first inequality fails for every $m$, select $i_m\ge m$
violating it. Around $i_m$ record $P_{i_m+t}$ and the
[complex ratios](MandelbrotArea/SurgerySparseRelative.lean)
$D_{i_m}/D_{i_m+t}$ for $-m\le t\le m$. The sum of their moduli
is at most $A$. [Take a limit](MandelbrotArea/SurgerySparseLimit.lean)
on every fixed window to obtain a full orbit $z_t$ in the closed
critical orbit with coefficients $b_0=1$, $\sum_{t\in\mathbb Z}|b_t|\le A$,
$b_t=2z_t b_{t+1}$.

If $b_t\ne0$, the [chain rule](MandelbrotArea/SurgerySparseOrbit.lean)
gives forward summability at $z_t$. In particular $z_t\ne c$
by divergence of $W_n$. Thus $z_{t-1}\ne0$ and $b_{t-1}\ne0$.
All coefficients are nonzero, and the Cauchy estimate puts
[all orbit points in the Julia set](MandelbrotArea/SurgerySparseVisible.lean).
The postcritical partition rules out repetitions. Now
[the contradiction](MandelbrotArea/SurgerySparseEliminate.lean)
follows from [cyclic convolution](#no-concentration-of-reciprocal-derivatives).

Choose $A=4/\varepsilon$ and $L=2m+1$.
[Disjoint windows](MandelbrotArea/SurgerySparseDisjoint.lean)
give $\sum_{i\in I} w_i\le W_m+W_{n+m}/A$.
Use $W_n\to\infty$ and $W_{n+m}/W_n\to1$ to finish.
A bound on the growth of $m$ with $A$, or an estimate on the
center distance needed for coverage, does not follow here.

## No concentration of reciprocal derivatives

Assume `InfiniteReturns c`, put $f(z)=z^2+c$, $P_i=f^i(c)$,
$D_i=(f^i)'(c)$ and $W_n=\sum_{i=0}^n |D_i|^{-1}$. For every
$\varepsilon>0$ there exist $r>0$ and $N$ such that
[Lean proves](MandelbrotArea/SurgeryNoAtomUniform.lean)
$$
 \boxed{\quad\sum_{\substack{i\le n\\|P_i-x|\le r}}\frac1{|D_i|}
   \le\varepsilon W_n\qquad(n\ge N,\ x\in\mathbb C).\quad}
$$
This excludes the [single remaining trajectory](#a-single-orbit-for-all-concentration-points),
including for boundary parameters. As a consequence
[Lean gives](MandelbrotArea/SurgeryNoAtomRatio.lean)
$$
 W_n\min_{i\le n}|D_i|\longrightarrow\infty,\qquad
 \frac{W_{n+m}}{W_n}\longrightarrow 1 \quad\text{for each fixed }m.
$$
The estimate does not provide a rate relative to the shrinking
radius of a critical return. The coverage inequality remains open.

### A bounded sequence from finite cyclic convolutions

For any absolutely summable complex sequence $(b_t)_{t\in\mathbb Z}$
there exists a [nonzero sequence](MandelbrotArea/SurgeryNoAtomLimit.lean)
$|a_t|\le1$ with
$$
 \sum_{t\in\mathbb Z} b_t a_{t+n}=0\qquad(n\ge0).
$$
Here is a proof avoiding any assumptions on the zeros of a Fourier series.

* On $\mathbb Z/d\mathbb Z$ impose the equations at every nonzero
  residue $n$. These are $d-1$ homogeneous linear constraints on
  $d$ unknowns, so a [nonzero solution](MandelbrotArea/SurgeryNoAtomCyclic.lean)
  exists. Divide by an entry of maximum modulus. Translate its
  periodic extension to put this entry at zero.
* The result takes value one at zero. In $0\le n<d$ at most
  [one equation](MandelbrotArea/SurgeryNoAtomWindow.lean) can fail.
  Pass to a pointwise convergent subsequence as $d\to\infty$.
  Dominated convergence at any two fixed indices shows that in
  the limit at most one nonnegative index fails. Translate beyond
  this last exception, retaining a nonzero entry at a negative index.

### Why this rules out the two-sided orbit

Concentration would supply distinct points $z_t$, $t\in\mathbb Z$,
in the filled Julia set with $f(z_t)=z_{t+1}$, all approached by
escaping points. The reciprocal derivative weights $b_t$ would be
nonzero, absolutely summable and satisfy $b_t=2z_t b_{t+1}$.
Use the sequence just constructed to define, for $n\ge0$,
$$
 Q_n(w)=\sum_{t\in\mathbb Z}\frac{b_t a_{t+n}}{w-z_t}.
$$
The [pushforward calculation](MandelbrotArea/SurgeryNoAtomTransfer.lean)
gives a correction at $c$ with coefficient $-\sum_t b_t a_{t+n}$.
It vanishes for every $n\ge0$, so on the escaping set
[the whole family satisfies](MandelbrotArea/SurgeryNoAtomShift.lean)
$$
 Q_{n+1}(w)+Q_{n+1}(-w)=(2w)^2 Q_n(f(w)).
$$
Put $H(w)=\sup_{n\ge0}|Q_n(w)|$. Thus
$|2w|^2H(f(w))\le H(w)+H(-w)$.
The absolute residues are bounded by **one summable family**
$|b_t|$. Hence the [same finite area bound](MandelbrotArea/SurgeryNoAtomEnvelope.lean)
on inverse disks works for $H$. Disjoint pullbacks of an exterior disk
[now force](MandelbrotArea/SurgeryNoAtomSilent.lean) $H=0$ on $3<|w|<4$.
[Detection of boundary atoms](MandelbrotArea/BoundaryAtoms.lean)
applied to $Q_0$ gives $b_t a_t=0$ at each point,
[contradicting](MandelbrotArea/SurgeryNoAtomImpossible.lean) the nonzero entry.

## Growth across a fixed number of steps

For $c$ infinitely renormalizable put $W_n=\sum_{i=0}^n |D_i|^{-1}$.
Lean proves that for every fixed $m$ and every $B>27/4$,
$$
 W_{n+m}\le B W_n\qquad\text{for all sufficiently large }n.
$$
Only the onset depends on the delay $m$. The [limit above](#no-concentration-of-reciprocal-derivatives)
now improves the threshold to every $B>1$.

To prove it, induct on the delay and consider a new block with indices
$n+1,\ldots,n+1+m$. Near a point with negligible relative mass,
the first new term is arbitrarily small relative to $W_{n+1}$, so
[the shorter delay suffices](MandelbrotArea/SurgeryRootFloorBlockChoice.lean).
At a concentration point every finite forward segment is regular.
If $|D_{n+1}|$ stays bounded away from zero, the new block has bounded
weight there, negligible since $W_n\to\infty$. Otherwise the nearest
earlier visit is close enough to reproduce the whole block, with a
gap longer than $m$. The [nearest derivative bound](MandelbrotArea/OrbitPowerRestart.lean)
and [continuity of the forward sum](MandelbrotArea/SurgeryRootFloorBlockPrices.lean)
give a copy starting at $j+1$ with $j+1+m\le n$ and
$$
 W_{n+1+m}-W_n\le B(W_{j+1+m}-W_j).
$$
Compactness makes this alternative uniform. By [strong induction](MandelbrotArea/SurgeryRootFloorBlockGrowth.lean)
the estimate $W_{j+1+m}\le B W_j+C$ gives an upper bound
$(B-1)W_n+C$ on the new block. The same $C$ works at every step.
Take $B$ slightly smaller at the start to absorb $C$.

There is a separate [finite mass estimate](MandelbrotArea/SurgeryRootFloorOrbitTotal.lean)
across different subsequences. Suppose that for every $x$ in a finite
set, arbitrarily small disks about $x$ capture a fraction greater than
$\varepsilon_x>0$ of $W_n$ at arbitrarily late cutoffs. Then
$\sum_x\varepsilon_x\le18$. The proof orders the points along one
orbit and [propagates bounds forward](MandelbrotArea/SurgeryRootFloorOrbitAlong.lean).
In particular for each $\varepsilon>0$, outside any fixed neighborhood
of at most $18/\varepsilon$ such points,
[all sufficiently small moving disks](MandelbrotArea/SurgeryRootFloorOrbitMoving.lean)
capture at most a fraction $\varepsilon$ for all late cutoffs.

## A single orbit for all concentration points

Let $c$ be infinitely renormalizable. Write $f(z)=z^2+c$,
$P_i=f^i(c)$, $D_i=(f^i)'(c)$ and $W_n=\sum_{i=0}^n |D_i|^{-1}$.
Call $x$ a concentration point if there is an $\varepsilon>0$ such that
for every $r>0$ and arbitrarily large $n$,
$$
 \frac{1}{W_n}\sum_{\substack{0\le i\le n\\ |P_i-x|\le r}}
 \frac{1}{|D_i|}>\varepsilon.
$$
This is the negation of [Light](MandelbrotArea/SurgeryRootFloorPostcritical.lean).
Allowing any subset of the displayed indices in the definition gives
the same condition by positivity.

The [classification](MandelbrotArea/SurgeryRootFloorShiftLocus.lean)
holds **across all choices of cutoff sequence**. If concentration
occurs, the set of all such points is exactly one injective trajectory
$(z_t)_{t\in\mathbb Z}$, with $z_{t+1}=f(z_t)$.
Every $z_t$ lies in the closed critical orbit, outside the grand orbit
of zero. The parameter [lies on the boundary of $M$](MandelbrotArea/SurgeryRootFloorShiftInterior.lean).
After placing any one of the concentration points at $z_0$,
the coefficients
$$
 b_j=\frac{1}{(f^j)'(z_0)},\qquad
 b_{-j}=(f^j)'(z_{-j}) \qquad (j\ge0)
$$
satisfy
$$
 b_0=1,\quad b_t=2z_t b_{t+1},\quad
 \sum_{t\in\mathbb Z}|b_t|<\infty,\qquad
 \sum_{t\in\mathbb Z} b_t\ne0 .
$$
Both directions and the complex phases matter here. In particular the
last sum does not refer to the radial sum of component areas.

### Obtaining both halves of the orbit

For each fixed $m$, [nearby visits](MandelbrotArea/SurgeryRootFloorPointGap.lean)
to $x$ have gaps greater than $m$, since the closed critical orbit
has no periodic points. Over the following $m$ steps, each visit
reproduces, up to a factor of two, the reciprocal derivatives at $x$,
scaled by the weight of the visit. Write
$F_m(x)=\sum_{j=0}^m |(f^j)'(x)|^{-1}$.
For a sufficiently small fixed radius $r$ and any subset $I$ of the
visits within $r/2$ through time $n$, the [complete estimate](MandelbrotArea/SurgeryRootFloorPointComplete.lean)
is
$$
 F_m(x)\sum_{i\in I}|D_i|^{-1}\le 18W_n+\frac{64}{r}F_m(x).
$$
The [last visit](MandelbrotArea/SurgeryRootFloorPointLast.lean)
may lack time to reproduce the segment. Its weight is either at most
$64/r$ or controlled by an earlier visit within radius $r$. Since
$W_n\to\infty$, concentration gives $F_m(x)\le18/\varepsilon$ for
every $m$. [No forward derivative at $x$ vanishes](MandelbrotArea/SurgeryRootFloorPointSummable.lean).

For the other direction, first shrink the disk to exclude visits
with $i<m$. The $m+1$ positions ending at each visit are disjoint
across visits. The [chain rule and disjointness](MandelbrotArea/SurgeryRootFloorPointCost.lean)
give
$$
 \sum_{i\in I} |D_i|^{-1}
     \sum_{j=0}^m |(f^j)'(P_{i-j})|\le W_n.
$$
Select a visit with inner sum at most $1/\varepsilon$ and endpoint
arbitrarily close to $x$. As $m$ increases, [compactness](MandelbrotArea/SurgeryRootFloorPointPast.lean)
gives a single infinite past with a summable series.

### Ruling out a second orbit

The forward derivatives grow without bound, so the Cauchy estimate
puts $x$ in the [closure of the escaping set](MandelbrotArea/SurgeryRootFloorShiftVisible.lean).
For a family of poles at $z_t$ let $Q(w)=\sum_t b_t/(w-z_t)$.
If $\sum_t b_t=0$, the [transfer calculation](MandelbrotArea/SurgeryRootFloorShiftAtoms.lean)
cancels the extra pole at $c$ and gives
$$
 Q(w)+Q(-w)=(2w)^2 Q(f(w)).
$$
[Exterior vanishing](MandelbrotArea/CauchyPayment.lean) and
[boundary detection](MandelbrotArea/BoundaryAtoms.lean) then force
the total coefficient at $x$ to vanish. This contradicts $b_0=1$
because the orbit cannot return to $x$.

If a second concentration point lies outside this trajectory,
take the two families of poles together. Multiply each by the total
coefficient of the other and subtract. Now the combined sum is zero,
but the second point has a nonzero coefficient. This is the
[uniqueness argument](MandelbrotArea/SurgeryRootFloorShiftUnique.lean).
Finally, [lightness pulls back](MandelbrotArea/SurgeryRootFloorBackward.lean)
and [descends from both preimages](MandelbrotArea/SurgeryRootFloorShiftPreimages.lean).
These implications force every point of the trajectory to participate.

### Why the parameter must lie on the boundary

If all parameter derivatives $P_i'(c)$ are bounded, the
[closure of their graph along the orbit](MandelbrotArea/SurgeryRootFloorShiftJet.lean),
including $(0,0)$, gives bounded nonempty sets $G_t$ above $z_t$
such that $v\in G_t$ implies $2z_t v+1\in G_{t+1}$.
For any two choices $v,w\in G_t$, the difference $b_t(v-w)$
is preserved along the pushed choices. It tends to zero by summability,
so [the weighted value is unique](MandelbrotArea/SurgeryRootFloorShiftResponse.lean).
Choose any $v_t\in G_t$. Then $b_{t+1}v_{t+1}-b_t v_t=b_{t+1}$.
[Summing in both directions](MandelbrotArea/SurgeryRootFloorShiftCancellation.lean)
forces $\sum_t b_t=0$, a contradiction. An interior parameter has the
needed uniform derivative bound by Cauchy's estimate on a fixed disk.

The [cyclic convolution argument](#no-concentration-of-reciprocal-derivatives)
now excludes the single orbit also for a boundary parameter.
It controls weight in small fixed disks and gives no rate on the
shrinking scale of a return.
The implication from infinite renormalizability to coverage remains open.

## Fixed and cumulative drops

Let $f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=(f^i)'(c)$, $E_i=|D_{i+1}|$
and $\rho_i=\min\{|x-c|:f^j(x)=0,\ 0\le j\le i\}$. Here $c$ lies
outside the attracting locus. The distances are in the dynamical plane.

### One step

For **every** $\eta>0$ there is a constant $a_\eta>0$ such that
$$
 \rho_{n-1}\ge (1+\eta)\rho_n\quad\Longrightarrow\quad E_n\ge a_\eta.
$$
If also $E_n\le K$, $K\ge1$, there is a constant $B=B(K,\eta)$ with
$$
 |P_n|^2\le B E_n\rho_n .
$$
Both [theorems](MandelbrotArea/SurgeryRootFloorFixedDrop.lean)
omit the weighted record assumption from the earlier fixed-drop test.
The second gives shielding with constant $BK$. A [larger drop](#unconditional-return-estimate)
gives sharper constants and injectivity on an enlarged disk.

The proof works on a disk that extends through the nearest terminal root.
The gap to earlier roots gives [lower bounds](MandelbrotArea/SurgeryRootFloorCollar.lean)
on the earlier iterates. A [logarithmic derivative estimate](MandelbrotArea/SurgeryRootFloorCollarSpeed.lean)
then converts a peak anywhere on a slightly smaller disk into a large
derivative at $c$. A close pair of terminal roots would give just such
a peak. [Shortening at the peak](MandelbrotArea/SurgeryRootFloorCollarPeak.lean)
contradicts the last-iterate estimate. The [spacing](MandelbrotArea/SurgeryRootFloorCollarSeparation.lean)
bounds the number of roots. [Subdividing paths](MandelbrotArea/SurgeryRootFloorCollarWalk.lean)
from a single root controls the variation of the terminal derivative.
[Integration along a radius](MandelbrotArea/SurgeryRootFloorCollarReturn.lean)
gives the return estimate. Combining it with
$\rho_n\le \mathrm{scaleCost}\,|P_n|^2$ gives the derivative floor.

### An arbitrary interval

Here take $c$ in the Mandelbrot set outside the attracting locus.
Let $0<m\le n$, $d>0$, $T>1$ and suppose
$$
 \rho_{m-1}\ge 4Td,\qquad \rho_n\le d .
$$
There are universal $B,C\ge1$ with
$$
 \boxed{\displaystyle
 \sum_{i=m}^n E_i\ \ge\
 \frac1B\left(\frac{Td}{C(m+1)^3}\right)^{2/(T+1)} .}
$$
Lean proves the [logarithmic form](MandelbrotArea/SurgeryRootFloorTimeWindow.lean).
Neither an individual step of prescribed size nor an assumption
on the derivatives is required. In particular, if
$2\log(C(m+1)^3/(Td))\le T+1$, the sum is
[at least $1/(eB)$](MandelbrotArea/SurgeryRootFloorLargeCharge.lean).

For a second version let $d=\rho_n<\rho_{n-1}$, choose any integer
$N\ge2$, and suppose $\rho_{m-1}\ge 2Nd$. The parameter need only lie
outside the attracting locus. The [power estimate](MandelbrotArea/SurgeryRootFloorPowerCharge.lean)
gives
$$
 d\,\frac{|D_m|}{|P_m|}\le A_N\left(\sum_{i=m}^n E_i\right)^N .
$$
If $m$ is a weighted record with fixed constant $K$, then even
$\rho_{m-1}\ge(1+\eta)\rho_n$ gives
[$\sum_{i=m}^n E_i\ge a(K,\eta)>0$](MandelbrotArea/SurgeryRootFloorRecordCharge.lean).
No drop at $n$ itself is needed in this last version.

### Why a sum occurs

Take a nearest preimage $z$ of depth $j\in[m,n]$ and write
$U_i=|f^i(z)-P_i|/|D_i|$ for $m\le i\le j$. The quadratic identity
implies $U_{i+1}\le U_i(1+U_i|D_i|/(2|P_i|))$. Hence
$1/U_i-1/U_{i+1}\le |D_i|/(2|P_i|)$. Since $f^j(z)=0$,
[summing](MandelbrotArea/SurgeryRootFloorWindowExpansion.lean) yields
$$
 \frac1{U_m}\le\frac{|D_j|}{|P_j|}
                 +\frac12\sum_{i=m}^{j-1}\frac{|D_i|}{|P_i|}.
$$

At a weighted record the [disk estimate](MandelbrotArea/SurgeryRootFloorRecordDisk.lean)
directly gives $U_m\le C|z-c|$. For the general interval it suffices
to handle small $E_m$, since otherwise the sum already has a lower bound.
The one-step result then excludes roots through $m$ in the disk of
radius $2Td$. On the disk of radius $Td$,
$|(f^m)'|\le C|P_m|/(Td)$ by the
[logarithmic speed bound](MandelbrotArea/SurgeryRootFloorFreeDerivative.lean).
The derivative has no zeros there. Applying
[Harnack's inequality](MandelbrotArea/SurgeryRootFloorHarnackInterval.lean)
to its logarithmic deficit between $c$ and a point of maximum derivative
on the closed disk of radius $|z-c|$ bounds $U_m$. The ratio of the two
radii explains the exponent in the interval bound. The conversion uses
$|D_m|\ge (m+1)^{-3}$ and $|P_m|\le2$.

These estimates do not bound the sum of the **reciprocal** derivatives
that enters coverage, or guarantee that sufficiently many drops occur
at weighted records.

## A drop in distance to preimages

Take $c$ outside the attracting locus, $f(z)=z^2+c$, $P_i=f^i(c)$,
$D_i=(f^i)'(c)$, $E_i=|D_{i+1}|$, $W_n=\sum_{j=0}^n1/|D_j|$ and
$\sigma_n=\sum_{j=0}^n1/D_j$. Put
$$
 \rho_n=\min\{|x-c|:f^i(x)=0,\ 0\le i\le n\},\qquad
 R_n=\rho_{n-1}/\rho_n \quad (n>0).
$$
The corresponding parameter distance $d_n$ is the distance to centers
of period at most $n+1$. Write $G_n=d_{n-1}/d_n$.

### Unconditional return estimate

There is a universal $A>1$. For $T\ge1$ and $E\ge\max(1,E_n)$, if
$R_n\ge A T^2 E^2$, then
$$
 E_n>1/64,\qquad |P_n|^2\le E_n\rho_n,\qquad
 |P_i|\ge T\sqrt E\,|P_n|\quad(i<n).
$$
[Lean proves this](MandelbrotArea/SurgeryRootFloorDropReturn.lean)
without any bound on the earlier derivatives or the parameter distance.
In fact the [nearest root](MandelbrotArea/SurgeryRootFloorIsolatedDrop.lean)
is unique, including among roots of the same depth. The iterate
$f^n$ is [injective](MandelbrotArea/SurgeryRootFloorDropDisk.lean)
on $B(c,16T\rho_n)$.

The main step rules out two nearby terminal roots. Suppose all earlier
roots lie outside the disk of radius $\mathrm{width}\,(Qr)^2$ with
$Q\ge1$. For universal $B,\eta>0$, assume
$Br|D_n|\le Q$ and $B E_n\le Q$. Then any root of $f^n$ within $32r^2$
of $c$ has [separation](MandelbrotArea/SurgeryRootFloorWideSeparation.lean)
at least $\eta r^2$ from all other roots of $f^n$. Otherwise a close
pair gives a peak of the logarithmic derivative at an earlier step $j$.
Applying the logarithmic bound to $f^j/Q$ keeps the peak threshold
independent of $Q$ and gives
[$r|D_j|>Q$](MandelbrotArea/SurgeryRootFloorWideSpeed.lean).
Dividing by the factor at this step gives both bounds needed to
[shorten the orbit](MandelbrotArea/SurgeryRootFloorWideProducts.lean)
and contradict the [last-iterate estimate](MandelbrotArea/SurgeryLastDiskExclude.lean).

Take $r^2$ proportional to $T\rho_n$ and $Q$ proportional to
$E\sqrt T$. The [input estimate](MandelbrotArea/SurgeryRootFloorClosestDrop.lean)
uses $\rho_n\le\mathrm{scaleCost}\,|P_n|^2$. The separation now gives
a disk with just one terminal root and no earlier roots. The growth
estimate on the resulting univalent disk gives
$|P_n|\le2\rho_n|D_n|$. Multiplication by $|P_n|$ gives the stated
bound. Applying the same first-root inequality at all earlier depths
proves the last assertion after increasing $A$.

### Three tests for coverage

1. Fix $K\ge1$. Call $n$ a weighted record if $E_n\le K$ and
   $|P_n|^2E_n\le K\max(|P_n|^2,|P_i|^2)E_i$ for all $i<n$.
   There are $T,D$ depending only on $K$ such that at each weighted
   record with $R_n\ge T$, Lean gives an attracting component of
   **exact period $n+1$** with score at most $D$. Thus
   [arbitrarily late such records suffice](MandelbrotArea/SurgeryRootFloorRecordComponent.lean)
   for coverage. This includes ordinary derivative records.
   In fact any fixed drop $R_n\ge1+\eta$ at a weighted record gives
   [$|P_n|^2\le C E_n\rho_n$ and $E_n\ge c_0>0$](MandelbrotArea/SurgeryRootFloorRecordDrop.lean),
   with constants depending on $K,\eta$. It follows by
   [propagating control](MandelbrotArea/SurgeryRootFloorRecordDisk.lean)
   up to the nearest root. For a deep return the derivative floor gives
   a [quadratic bound](MandelbrotArea/SurgeryRootFloorRecordSlope.lean)
   on earlier inverse derivatives in terms of the orbit ratio.

2. Fix $K\ge1$ and any nonnegative integer $N$. At an infinitely
   renormalizable parameter where coverage fails, there is a threshold
   $T=T(K,N)$ such that for all sufficiently large $n$ with $E_n\le K$
   and $R_n\ge T$, some $i<n$ must satisfy
   $$
    |P_i|^N E_i<|P_n|^N .
   $$
   This [obstruction](MandelbrotArea/SurgeryRootFloorDropObstruction.lean)
   follows by applying terminal packing to the deep return. Excluding
   such a small derivative for one fixed power at arbitrarily large
   drops would suffice.

3. For a universal $C$ and $1\le T<R_n$, Lean proves the
   [transfer estimate](MandelbrotArea/SurgeryRootFloorDropTransfer.lean)
   $$
     T|\sigma_n| \le C W_n G_n(1+\log T).
   $$
   For a parameter in the exceptional set, if $E_n$ stays bounded
   along an infinite subsequence with
   $T|\sigma_n|>2C W_n(1+\log T)$ for some such $T$ at each index,
   [coverage follows](MandelbrotArea/SurgeryRootFloorDropCoverage.lean).
   The cancellation ratio $|\sigma_n|/W_n$ may tend to zero.
   This test has no earlier derivative envelope assumption.

For the third test move the nearest preimage $y$ holomorphically
and let $F(a)=a-y(a)$. The [derivative of $F$](MandelbrotArea/SurgeryRootFloorMovingSum.lean)
is the sum of reciprocal derivatives based at $y(a)$ through time $n$.
Control of its [spatial variation](MandelbrotArea/SurgeryRootFloorSpatialSum.lean)
and [change with parameter](MandelbrotArea/SurgeryRootFloorMovingError.lean)
gives two estimates. A [direct inverse step](MandelbrotArea/SurgeryRootFloorFindCenter.lean)
leads to $(|\sigma_n|/W_n)^2R_n\le C'G_n$.
The [sharper estimate](MandelbrotArea/SurgeryRootFloorLogarithmicGain.lean)
uses a [uniform bound](MandelbrotArea/SurgeryRootFloorMovingDisk.lean)
on the displacement over a disk of radius proportional to
$T\rho_n/W_n$. Shrinking this disk by $G_n$ excludes zeros of $F$,
so a logarithmic derivative estimate applies.

### Two close visits

For a separate estimate assume $c$ is infinitely renormalizable and
$k$ is shielded with constant $B$. Put $r=|P_k|$. Fix $T\ge1$ and
$\eta>0$. If $i<j\le k$, $|P_i|,|P_j|\le Tr$,
$|P_j-P_i|\le\delta r$ and **either** $E_i\ge\eta$ or $E_j\ge\eta$,
then
$$
 W_k-W_i\le C(W_j-W_i),\qquad W_j\ge W_k/C .
$$
Here $\delta>0$ and $C\ge1$ depend only on $B,T,\eta$.
The [proof](MandelbrotArea/SurgeryRootFloorEitherMass.lean) uses
the comparison of matched sums and the spacing of strong visits.
It does not assume failure of coverage.

The proofs leave open how to force a test for every infinitely
renormalizable parameter. In particular the mere existence of
arbitrarily late derivative records gives no lower bound on $R_n$
beyond one.

## Locating a large partial sum after a return

Use $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$, $E_i=|D_{i+1}|$,
$W_n=\sum_{j=0}^n|D_j|^{-1}$ and $\sigma_i=\sum_{j=0}^iD_j^{-1}$.
Let $d_h$ be the distance to centers of period at most $h+1$.
Assume $c$ is infinitely renormalizable. Write $r=|P_k|$ and fix
$B\ge1$. Throughout this section the cutoff $k$ is **shielded**,
meaning $r^2\le B|z-c|$ for every $f_c^i(z)=0$ with $i\le k$.

### From preimages to actual returns

For each $C\ge1$ and $\varepsilon>0$, take $A\ge1$ sufficiently large
in terms of $B,C,\varepsilon$. If $i<h\le k$, some preimage of zero of
depth at most $i$ is within $Cr^2$ of $c$, and all $|P_j|>Ar$ for
$j<h$, then
$$
  W_h-W_i\le\varepsilon W_h .
$$
The [bound](MandelbrotArea/SurgeryRootFloorDelayMass.lean) includes
the step into the larger disk when $h$ is its first entry time.
There is no upper bound on the time spent before entry.

Here is the proof. In the absence of such a return the short preimages
[cluster](MandelbrotArea/RimReturnPlaneSeparatorEarlyBranch.lean)
and one gets an earlier index $m\le i$ with a zero of $f_c^m$
on a univalent disk. By increasing $A$, the disk can have any fixed
multiple of the preimage scale as radius, and $E_m$ can be forced
arbitrarily large. If there were a preimage at distance comparable to
$|P_m|^2$ from $c$ of depth less than $h-m-1$, take a square root after
subtracting $c$. Its [lift](MandelbrotArea/SurgeryRootFloorSeparateLift.lean)
under $f_c^m$ would give a second point too far from the first zero for
clustering. The resulting [empty annulus](MandelbrotArea/SurgeryRootFloorBranchWindow.lean)
compares the full sum starting at $P_{m+1}$ with $W_{h-m-1}$.
In the original sum this contribution is multiplied by $1/E_m$.
This [pays for the entire interval](MandelbrotArea/SurgeryRootFloorGapCost.lean).

### Counting visits by the mass accumulated before entry

Fix $T\ge1$. There is $A\ge T$ depending on $B,T$ such that whenever
$h\le k$ and $|P_j|>Ar$ for $j<h$,
$$
  W_h\sum_{\substack{i\le k\\|P_i|\le Tr}}\frac{1}{E_i}
      \le 32068\,W_k .
$$
The [proof](MandelbrotArea/SurgeryRootFloorEntryMass.lean) applies
the delay estimate to the start of the copied blocks in the
[occupation bound](MandelbrotArea/SurgeryRootFloorLastVisit.lean).
Only actual orbit visits appear in the conclusion. The
[center-distance version](MandelbrotArea/SurgeryRootFloorEntryPrice.lean)
gives
$$
  r^2\sum_{\substack{i\le k\\|P_i|\le Tr}}\frac{1}{E_i}
      \le C_B W_k d_h
$$
with $C_B$ independent of $T$. If $W_k d_h/r^2$ is bounded, then the
number of these visits is bounded and each $E_i$ is bounded below.
This uses $d_h$, which can exceed $d_k$.

### Where cancellation must fail

Fix $L>0$ and assume $W_kd_k\le Lr^2$. There are
$\varepsilon,\delta,\eta>0$ and $A\ge1$ depending only on $B,L$, and
indices $h\le i\le k$, for which
$$
\begin{aligned}
 |P_h|&\le 2Ar,\qquad E_h\ge\eta, \qquad |\sigma_i|>\varepsilon W_k,\\
 |P_j|&>Ar,\qquad |P_j|\ge |P_h|+\delta r \quad(j<h).
\end{aligned}
$$
The [earlier estimate](MandelbrotArea/SurgeryRootFloorLogarithm.lean)
placed no restriction on the location of the large partial sum.
The [new result](MandelbrotArea/SurgeryRootFloorMarkedPeak.lean)
puts it at or after an actual separated return with a derivative floor.

* Start with a center $a$ at distance $d_k$. The
  [more general localization](MandelbrotArea/SurgeryRootFloorLocalized.lean)
  allows any center of period $n+1\le k+1$ satisfying
  $W_k|a-c|\le Lr^2$. Up to the first nearby preimage of zero, use
  a [linear approximation](MandelbrotArea/SurgeryRootFloorFinalLinear.lean)
  on an enlarged disk. If all subsequent partial sums were small,
  [restart the lift](MandelbrotArea/SurgeryRootFloorLateLift.lean)
  on the smaller univalent disk. The result would be a preimage of
  zero inside that disk, contradicting its clearance.
* Apply the delay bound to [carry a large sum to the first entry](MandelbrotArea/SurgeryRootFloorAfterClear.lean)
  if it occurs too early. A [choice of entry radius](MandelbrotArea/SurgeryRootFloorFirstEntry.lean)
  between $Ar$ and $2Ar$ supplies the separation and derivative floor.

The assumption on $W_kd_k$ is still needed. It remains possible that
the partial sum is large only **after** the separated visit.

### Comparing all the steps following two close visits

Suppose $j\le k$, $E_j\ge\eta>0$, $|P_j|\le Tr$ and
$|P_i-P_j|\le\delta r$. For any prescribed $\varepsilon>0$ one
can choose $\delta>0$ depending only on $B,T,\eta,\varepsilon$ such
that, for every $h+j\le k$,
$$
 \left| E_i (W_{h+i}-W_i)-E_j(W_{h+j}-W_j)\right|
      \le\varepsilon E_j (W_{h+j}-W_j).
$$
The [same error](MandelbrotArea/SurgeryRootFloorMatchedMass.lean)
works with the two terms on the left replaced by
$D_{i+1}(\sigma_{h+i}-\sigma_i)$ and
$D_{j+1}(\sigma_{h+j}-\sigma_j)$.
This follows from [termwise relative errors](MandelbrotArea/SurgeryRootFloorMatchedRatios.lean).
There is no requirement $i+h\le k$.

If additionally $i\le k$, $|P_i|\le Tr$ and coverage fails in the sense
$\neg\mathrm{Ample}(c)$, then for sufficiently small $\delta$,
$$
  |D_{i+1}\sigma_{h+i}-D_{j+1}\sigma_{h+j}|\le\varepsilon W_k .
$$
[This comparison](MandelbrotArea/SurgeryRootFloorTransported.lean)
holds simultaneously for all the same $h$.
Consequently a [neighborhood of $P_j$](MandelbrotArea/SurgeryRootFloorMassWindow.lean)
of radius a fixed multiple of $r$ has bounded visit count and a
derivative floor in either of two cases. One is
$W_k-W_j\ge\alpha W_k$ for some fixed $\alpha>0$, irrespective of
coverage. The other is $|\sigma_l|\ge\alpha W_k$ at some $j\le l\le k$
under failure of coverage. Neither test requires a minimum number
of iterates between $j$ and $k$.

## Where reciprocal derivatives can concentrate

Write $f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=(f^i)'(c)$,
$W_n=\sum_{j=0}^n |D_j|^{-1}$ and $\sigma_i=\sum_{j=0}^i D_j^{-1}$.
For every infinitely renormalizable parameter $c$,
[$W_n$ tends to infinity](MandelbrotArea/SurgeryRootFloorLongSample.lean).
Consider the probability weights $1/(W_n|D_i|)$ at $P_i$, for $0\le i\le n$.

If $f^a(x)=f^b(0)$ for **any** fixed nonnegative integers $a,b$, then
for every $\varepsilon>0$ there is an $r>0$ such that for all sufficiently
large $n$,
$$
 \sum_{\substack{i\le n\\ |P_i-x|\le r}}\frac1{|D_i|}\le\varepsilon W_n .
$$
This is [orbit_relation](MandelbrotArea/SurgeryRootFloorBackward.lean).
It includes every individual point of the critical orbit and all of its
iterated preimages. The radius may depend on $x$. The estimate leaves
open, on its own, the case of other points of the orbit closure.
The [uniform theorem](#no-concentration-of-reciprocal-derivatives) now covers these points too.

### Proof and endpoint control

* [Small visits](MandelbrotArea/SurgeryRootFloorShare.lean) satisfy a
  stronger inequality. For sufficiently small $r$ and **every** $n$,
  $\sum_{i\le n,\ |P_i|\le r}|D_{i+1}|^{-1}\le\varepsilon W_n$.
  The left side can include the step beyond the cutoff.
* A visit near zero lands near $c$ on the following step. A
  [spatial estimate](MandelbrotArea/SurgeryRootFloorPhaseChange.lean)
  compares reciprocal derivatives along the next block with those at
  the start of the orbit. The length is chosen using the earliest
  preimage of zero in an enlarged disk. The
  [blocks are disjoint](MandelbrotArea/SurgeryRootFloorOccupation.lean)
  and the mass copied by each grows as the visit radius decreases.
  At the [last visit](MandelbrotArea/SurgeryRootFloorLastVisit.lean)
  the extra reciprocal is at most $512$ or at most $8016$ times
  the reciprocal after an earlier visit within $1002$ times the radius.
* This gives the estimate near $c$ after removing the initial term.
  [Tower labels and injectivity](MandelbrotArea/SurgeryRootFloorUniqueTail.lean)
  give a unique predecessor in the closed orbit at each following step.
  Compactness then [propagates the estimate forward](MandelbrotArea/SurgeryRootFloorPostcritical.lean).
  Pulling back uses $|D_i|^{-1}\le4|D_{i+1}|^{-1}$. When the final term
  is present, its small share of $W_{n+1}$ gives $W_{n+1}\le2W_n$.

### Two sufficient conditions for coverage

Here $d_n$ denotes distance to the nearest center of period at most $n+1$
and $\rho_n$ the distance to the nearest preimage of zero of depth at
most $n$. The target [Ample](MandelbrotArea/AreaDisks.lean) supplies
arbitrarily many attracting components with controlled ratios of
squared center distance to area.

1. Fix $K\ge1$ and a nonnegative integer $N$. There is a $\delta>0$
   such that [coverage follows](MandelbrotArea/SurgeryRootFloorCoverage.lean)
   for $c$ outside the attracting locus when arbitrarily late $n$ satisfy
   $|D_{n+1}|\le K$ and
   $$W_n |P_n|^{2N}\le\delta W_i |z-c|^N
      \qquad(i<n,\ f^i(z)=0).$$
   The test places no injectivity assumption on a disk about $c$.
2. Suppose $c$ is infinitely renormalizable. Fix $B,T\ge1$. At times
   $k$ with $r=|P_k|$ and $r^2\le B\rho_k$, consider $i<j\le k$
   with $|P_i|\le Tr$ and $|P_j-P_i|\le\delta r$.
   If coverage fails in the sense $\neg\mathrm{Ample}(c)$, then
   for every fixed $m\ge0$ and $\varepsilon>0$ there is a single
   $\delta>0$ giving
   $$
   r^{2m}|P_{j+1}^{(m)}(c)-P_{i+1}^{(m)}(c)|
          \le\varepsilon r^2 W_k^m
   $$
   for all such triples. These are
   [parameter derivatives](MandelbrotArea/SurgeryRootFloorPairedDerivatives.lean).
   In particular, [coverage follows](MandelbrotArea/SurgeryRootFloorPairedSums.lean)
   if $|D_{j+1}\sigma_j-D_{i+1}\sigma_i|>\varepsilon W_k$ occurs for
   every $\delta>0$ at some such pair with a fixed $\varepsilon>0$.
   When $|\sigma_j|\ge\eta W_k$ and $|D_{j+1}-D_{i+1}|\ge u>0$,
   failure of coverage forces
   [$|D_{i+1}|(W_j-W_i)\ge u\eta W_k/2$](MandelbrotArea/SurgeryRootFloorSeparation.lean)
   at sufficiently close pairs.

Neither sufficient condition has been proved for every infinitely
renormalizable parameter. Two further estimates may help with this step.
With $S_n=\max_{i\le n}|\sigma_i|$, if $f^i(z)=0$ implies
$|z-c|>\mathrm{width}\,r^2$ for $i<n$ and $c$ is outside the attracting
locus, a universal $A$ gives
$$
 |\sigma_i(a)-\sigma_i(c)|\le A W_n S_n |a-c|/r^2,\qquad
 i\le n,\quad |a-c|\le r^2/(A W_n).
$$
The [signed estimate](MandelbrotArea/SurgeryRootFloorSignedChange.lean)
preserves cancellation. Separately, if there are only countably many
wandering components at each positive diameter threshold, then
[$L^n d_n\to\infty$ for every $L>1$](MandelbrotArea/SurgeryRootFloorSlow.lean)
at an infinitely renormalizable parameter.

## Distance to centers and cancellation

Fix any parameter $c$ outside the attracting locus $H$. Write
$f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=(f^i)'(c)$ **with its phase** and
$$
 W_n=\sum_{i=0}^n |D_i|^{-1},\qquad
 \sigma_i=\sum_{j=0}^i D_j^{-1},\qquad S_n=\max_{i\le n}|\sigma_i|.
$$
Let $d_n$ be the distance from $c$ to the nearest center of period
at most $n+1$. In the dynamical plane, set
$\rho_n=\min\{|z-c|: f^j(z)=0,\ 0\le j\le n\}$.
There is a universal constant $C$ such that **at every time**
$$
 (1+\log (W_n/S_n))\,\rho_n\le C W_n d_n .
$$
This [comparison](MandelbrotArea/SurgeryRootFloorLogarithm.lean) has
no return, renormalization or coverage hypothesis. In fact, the
[estimate with a free factor](MandelbrotArea/SurgeryRootFloorCancellation.lean)
allows any $T>0$ with $S_n T e^T\le W_n$ in place of the logarithmic
factor, with a change of constant.

### Effect at a shielded return

If $|P_n|^2\le B\rho_n$ and $W_n d_n\le L|P_n|^2$, then
$|\sigma_i|\ge\eta(B,L)W_n$ for some $i\le n$, with $\eta(B,L)>0$.
The second hypothesis is still needed. The conclusion concerns a
partial sum, which could occur earlier than $n$. This leaves open
whether such a sum produces a positive proportion of attracting
parameters near every infinitely renormalizable parameter.

### Why the inverse derivatives can be summed

Work first on a disk of radius $R$ about $c$ whose fixed enlargement
contains no preimage of zero at depths below $n$. The
[sum at one point](MandelbrotArea/SurgeryRootFloorUniformTotal.lean)
satisfies $\sum_{i=0}^n |(f^i)'(x)|^{-1}\le C W_n$ throughout this
disk. The induction splits at the first large distortion. A branch
then yields a [fresh annular gap](MandelbrotArea/SurgeryRootFloorAnnularStep.lean)
and a derivative gain that pays for the remaining part of the sum.
Applying Cauchy's integral formula to each inverse derivative on
the common outer circle gives
[positive bounds](MandelbrotArea/SurgeryRootFloorSimultaneous.lean)
$b_i$ valid even at **different** points of the half disk, with
$\sum_{i=0}^n b_i\le C W_n$.

Take a nearby parameter $a$, put $d=|a-c|$ and start with $w_0=a$.
Lifting a translation by $a-c$ through $f^i$ takes $w_{i-1}$ to
$w_i$ with $f^i(w_i)=f_a^i(a)$. A lift costs at most $b_i d$ while
the accumulated bound stays in the half disk. If $a$ is a center
this produces a preimage of zero. This already gives
[$\rho_n\le C W_n d_n$](MandelbrotArea/SurgeryRootFloorActual.lean).

For the sharper bound, control both the distance moved and the
[deviation from the linear step](MandelbrotArea/SurgeryRootFloorRetain.lean).
Cauchy's derivative estimate gives the step error in terms of
$b_i/R$ and the distance to $c$. The unweighted inverse derivative
bound also applies with $C S_n$ because
$D_i^{-1}=\sigma_i-\sigma_{i-1}$ for positive $i$.
Thus the [accumulated error](MandelbrotArea/SurgeryRootFloorAccumulated.lean)
in $w_i-c-\sigma_i(a-c)$ is bounded by
$C S_n d(\exp(C d W_n/R)-1)$ when the resulting estimate
stays within a quarter disk. Taking $a$ at distance $d_n$ and
$R$ proportional to $W_n d_n/T$ proves the claim. Either the
enlarged disk already has a preimage, or the lift supplies one.

## Diameter growth and wandering components

Let $f(z)=z^2+c$, $P_i=f^i(c)$, $D_i=|(f^i)'(c)|$. Assume
`InfiniteReturns c`. For each [level](HighPeriods.md) of period $q$,
let $K$ be its central little filled Julia set. Write $K_j=f^j(K)$.
The tower is the union of the $K_j$ for $0\le j<q$. The set
$J_\infty$ below is the intersection of **all** these towers.
A continuum here means a nonempty compact connected set.

### A dichotomy in the dynamical plane

If $D_n$ does not have a bound $D_n\le C_L L^n$ for every $L>1$,
there is some $t>0$ such that **uncountably many distinct connected
components of $J_\infty$** have all of the following properties.

* Each is a continuum of diameter at least $t$.
* Each meets the closure of the forward orbit of zero.
* For each such component $X$, the sets $f^i(X)$, $i\ge0$, are pairwise disjoint.

The formal statement [`countable_slow`](MandelbrotArea/TileGrowthUncountable.lean)
uses the contrapositive. Different components are disjoint.
The last property compares iterates of a single component.

For context, [Levin and Przytycki, Corollary 1.4](https://arxiv.org/pdf/2212.13070#page=5)
establish zero growth exponent at the critical value for infinitely
many satellite renormalizations. Their Remark 1.1 discusses the
obstruction from a nontrivial continuum in $J_\infty$. The argument
here uses finite diameter estimates. It does not formalize their
satellite theorem or assume it in Lean.

### Consequence for coverage

Let $d_n$ be distance to the nearest center of period at most $n+1$.
Suppose that for some fixed $B\ge1$, $\delta>0$, $L>1$ and $A>0$
there are arbitrarily large $B$-shielded times $k$ and indices $n$
with
$$
 L^{n-k}|P_k|\le A,\qquad (1+\delta)d_n\le d_k .
$$
At such times $|P_k|^2\le B|y-c|$ whenever $f^j(y)=0$ with $j\le k$.
If `Ample c` fails, [`many_wandering`](MandelbrotArea/RimReturnPlaneSeparatorWanderingCoverage.lean)
gives the uncountable family above. Thus countability at each fixed
positive diameter suffices for coverage **under the displayed drop
hypothesis**. Both the existence of the drops and exclusion of the
geometric obstruction remain open in general.

### One finite cycle

Write $d=\operatorname{diam}S$, $d'=\operatorname{diam}f(S)$ for
a continuum $S$. Then
$$
 d^2\le4d',\qquad 2|x|d\le d'+2d^2\le9d'\quad(x\in S).
$$
To prove the [first inequality](MandelbrotArea/TileGrowthSpan.lean),
take endpoints $y,z$ of a diameter and a point $w$ of $S$ equidistant
from them. Each distance to $w$ is at least $d/2$, and
$d\le |y+w|+|z+w|$. Now apply the difference of squares.
For the [second inequality](MandelbrotArea/TileGrowthStep.lean) use
$2|x|\le |y+z|+2d$. In particular $2|x|d\le b d'$ if $b>1$ and
$bd\le(b-1)|x|$.

Fix $L>1$, choose $b=(1+L)/2$ and $N$ with $9^3<(L/b)^N$.
[Nonperiodicity of zero and continuity](MandelbrotArea/TileGrowthSpacing.lean)
give $r>0$ such that any $q$ consecutive iterates visit the closed
$r$-disk at most $q/N+1$ times. Set $t=(b-1)r/b$.
For a level with $q\ge N$, suppose that at most $q/N$ of
$K_1,\ldots,K_q$ have diameter greater than $t$.
[Multiply the one-step bounds](MandelbrotArea/TileGrowthProduct.lean)
starting at any $x\in K_1$. The diameters telescope, with the final
diameter at most the starting diameter, which is positive. There
are at most $3q/N$ exceptions to the factor $b$. This gives
[the bound $|(f^q)'(x)|\le L^q$](MandelbrotArea/TileGrowthCycle.lean).
The same level [therefore gives](MandelbrotArea/TileGrowthIterate.lean)
$D_n\le4^q L^n$ for **every** $n$.

### Passing to deeper levels

Let $a_q(t)$ be the fraction of the $q$ tiles with diameter above $t$.
For $q\mid n$ the [nesting theorem](MandelbrotArea/Nesting.lean) sends
the later tile $K'_{i+1}$ into $K_{1+(i\bmod q)}$.
For fixed $q,t$ there is a radius $r>0$ such that
$$
 a_n(t)\le a_q(t)\,a_n(r).
$$
Indeed if $K'_{i+1}$ has diameter above $t$, its whole block of $q$
tiles has diameters above $r$. This follows from
[$d^2\le4d'$ and $d'\le4d$](MandelbrotArea/TileGrowthNeighbors.lean).
For $0\le j<q$ the [injection](MandelbrotArea/TileGrowthBlocks.lean)
$(i,j)\mapsto(i\bmod q,q\lfloor i/q\rfloor+j)$ gives
[the product bound](MandelbrotArea/TileGrowthFraction.lean).
Every fixed level divides every sufficiently high level. If
$a_n(r)\le b_0<1$ occurs on arbitrarily high levels for every
$r>0$ with the same $b_0$, [iteration](MandelbrotArea/TileGrowthShare.lean)
makes $a_q(t)$ arbitrarily small for any fixed $t$.
Otherwise, [for each prescribed fraction below one](MandelbrotArea/RimReturnPlaneSeparatorLargeTiles.lean),
some positive diameter threshold is exceeded by more than this
fraction of the tiles at every sufficiently high level.

### Why there are uncountably many components

Choose a threshold with more than half the tiles above it at all
sufficiently high levels. Suppose a residue accounts for at least
$1/M$ of all positions in large tiles along arbitrarily high levels.
Choose an intermediate multiple $q\ge2M$. Removing any one finer
residue leaves at least $1/(2M)$ of the positions.
[Counting twice](MandelbrotArea/TileGrowthResidues.lean) and using
the finite pigeonhole principle gives
[two fixed finer residues](MandelbrotArea/TileGrowthTwins.lean)
that each retain a positive share along arbitrarily high levels.

Repeat this [binary choice](MandelbrotArea/TileGrowthFork.lean).
Each infinite sequence gives a nested intersection. Compactness keeps
a [pair of separated points and a point in the orbit closure](MandelbrotArea/TileGrowthLimits.lean).
Two different choices at a split can meet only at a periodic point.
No periodic point survives all levels, so the [limits are disjoint](MandelbrotArea/TileGrowthSeparate.lean).
The same label argument gives [wandering](MandelbrotArea/TileGrowthWandering.lean).
Every connected subset of $J_\infty$ stays in a
[single label at each level](MandelbrotArea/TileGrowthLabel.lean).
Consequently each limit is a [whole connected component](MandelbrotArea/TileGrowthComponent.lean).

## Early progressions without derivative assumptions

Write $P_l(a)=f_a^l(a)$, $P_l=P_l(c)$, $E_l=|(f_c^{l+1})'(c)|$,
and let $d_l$ be the distance from $c$ to the nearest center of
period at most $l+1$. The prime denotes the dynamical derivative.
Assume `InfiniteReturns c`. Fix $B,T\ge1$, $\delta,\varepsilon>0$,
$L\ge0$ and $N\ge2$, with $L,N$ integers.

[The coverage test](MandelbrotArea/RimReturnPlaneSeparatorSparseCoverage.lean)
uses a shielded time $k$, meaning that $r=|P_k|$ satisfies
$r^2\le B|x-c|$ for every $f_c^h(x)=0$ with $0\le h\le k$.
Look for visits and a drop satisfying
$$
 i<j\le k,\qquad |P_i|,|P_j|\le Tr,\qquad
 n\le k+L(k+1-i),\qquad (1+\delta)d_n\le d_j.
$$
Suppose one can do this with $|P_i-P_j|/r$ arbitrarily small while
**excluding** the following configuration at each such example.
There are indices $p<q<i$ and a common sign $\sigma=\pm1$ with
$$
 (N+1)(q+1)\le i+1,\qquad N(q-p)<n-j,\qquad
 |\sigma P_p-P_j|,|\sigma P_q-P_j|\le\varepsilon |P_j|.
$$
Then `Ample c` holds. No derivative floor or measurements at
perturbed parameters enter this sufficient condition.

### The progression forced by failure

There is a stronger conclusion when `Ample c` fails.
Choose $A\ge1$, $\eta>0$ and an integer $J$ before
$\delta,\varepsilon,L,N$ and the disk fraction $0<\beta<1$.
The list of periods $Q=m+1$ with
$$
 m\le k,\qquad |P_m|\le Ar,\qquad E_m\ge\eta
$$
has at most $J$ entries. For sufficiently small $|P_i-P_j|/r$,
[one of these periods](MandelbrotArea/RimReturnPlaneSeparatorEarlierDrop.lean)
satisfies $NQ<n-j$. There is a time $b$ with
$$
 b+NQ<i,\qquad (N+1)(b+NQ+1)\le i+1,\qquad
 E_b\le\varepsilon,\qquad |P_b-P_j|\le\varepsilon|P_j|.
$$
A single sign $\sigma$ works for every $1\le l\le N$ and every
$|a-c|\le\beta d_j$ in the estimates
$$
 E_{b+lQ}\le\varepsilon,\qquad
 \left|\sigma\,\frac{P_{b+lQ}(a)}{P_j(a)}-1\right|\le\varepsilon.
$$
Taking $l=1,2$ gives the excluded pair.

* With a [lower bound on the first derivative](MandelbrotArea/RimReturnPlaneSeparatorFirstClearance.lean)
  and sufficiently close visits, $d_{k+L(k+1-i)}\ge\gamma d_j$ for
  any fixed $0<\gamma<1$. Choosing $\gamma(1+\delta)>1$ forces
  $E_i$ small in the situation above. A weak visit has an
  [arbitrarily early weak copy](MandelbrotArea/RimReturnPlaneSeparatorBeforeDrop.lean)
  near $P_j$. Use the [common period](MandelbrotArea/RimReturnPlaneSeparatorLastNear.lean)
  at the copy and $j$. Clearance at $j$ gives $NQ<n-j$.
* The [signed repetition estimate](MandelbrotArea/RimReturnPlaneSeparatorMatchedPasses.lean)
  and [change of reference](MandelbrotArea/RimReturnPlaneSeparatorProgression.lean)
  give the disk estimate. Near neutrality at the copy gives a small
  derivative at $b+Q$. The [remaining time estimate](MandelbrotArea/RimReturnPlaneSeparatorRemainingTime.lean)
  transfers this [to every early term](MandelbrotArea/RimReturnPlaneSeparatorEarlyWeak.lean).
* If either $E_i$ or $E_j$ has a fixed positive lower bound,
  [the interval up to $k+L(k+1-j)$](MandelbrotArea/RimReturnPlaneSeparatorEitherClearance.lean)
  is free of such drops. In the case of a strong second visit and a
  weak first visit, [lift a nearby zero through the second visit](MandelbrotArea/RimReturnPlaneSeparatorTerminalLift.lean).
  Its depth exceeds $k$ by shielding. The [additional passes](MandelbrotArea/RimReturnPlaneSeparatorLaterClearance.lean)
  then give the claimed time interval.

### Allowing more repetitions

At each $u=b,j$ the same $Q$ also gives the
[quiet period estimates](#the-estimates-for-the-same-period) with
normalization $d_j$. The following [further test](MandelbrotArea/RimReturnPlaneSeparatorRepeated.lean)
has a constant $\theta>0$ independent of the visits and the drop.
There is a sign $\omega$ for each $u$. Fix a parameter $a$ in
the same disk and put $D=|\omega P_{u+Q}(a)/P_u(a)-1|$.
For **any** integer $M\ge1$ for which
$$
 M^2D\le\theta,\qquad |(f_a^Q)'(P_u(a))|\le1+\frac1{4M},
$$
the error with $lQ$ in place of $Q$ is at most $2lD$ for
$1\le l\le M$, and $P_t(a)\ne0$ for every $t\le u+(M+1)Q$.
The proof bounds the [growth of the errors](MandelbrotArea/RimReturnPlaneSeparatorPassBound.lean)
and [excludes zeros at intermediate times](MandelbrotArea/RimReturnPlaneSeparatorExcludeBlocks.lean).
If these hypotheses hold throughout the disk with one $M$,
then $d_{u+(M+1)Q}\ge\beta d_j$.

The argument does not yet force the required drops or exclude all
early progressions for infinitely renormalizable parameters.

## A common short period at a distance drop

Assume `InfiniteReturns c` and use $P_i,E_i,r,B,T$ as in
[the derivative comparison](#comparing-derivatives-between-visits).
Let $d_n$ be the distance to the nearest center of period at most
$n+1$. Consider a shielded $k$, an earlier visit $i$ and a cutoff $n$
with
$$
 i<k,\quad |P_i|\le Tr,\quad h=k-i,\quad i\le n,\quad h\le n+1,
 \qquad d_n\ge (1+\delta)d_k .
$$
The cutoff covers the lengths $i+1$ and $h$.

If `Ample c` fails, there are constants $A\ge1$, $\eta>0$ and
$J\in\mathbb N$ with the following consequence. Make one list of
periods $Q=m+1$ for $0\le m\le k$ using just
$$
  |P_m|\le Ar,\qquad E_m\ge\eta.
$$
[Its length is at most $J$](MandelbrotArea/RimReturnPlaneSeparatorPeriodTests.lean).
Fix any $\delta,\varepsilon,C>0$, $0<\beta<1$ and positive
integer $N$. [At every sufficiently late drop](MandelbrotArea/RimReturnPlaneSeparatorListDrop.lean)
as above, some $Q$ on the list satisfies $NQ<h$ and the following test.

* The endpoint $l$ is $k$ or $i$. The choice $l=i$ is allowed only
  if $E_k>C E_i$. Thus with bounded derivative growth one can
  require $l=k$.
* Some $j\le l$ satisfies
  $(N+1)(j+1)\le l+1$, $E_j\le\varepsilon$ and
  $|P_j-P_l|\le\varepsilon|P_l|$.
* The **same** $Q$ satisfies the [quiet period estimates](#the-estimates-for-the-same-period)
  at $j$ and $l$, both normalized with $d_l$ and tested at
  $N,\beta,\varepsilon$. These include a nearly neutral dynamical
  derivative, a small logarithmic derivative difference, estimates
  on the whole smaller parameter disk, and clearance from centers
  for $N$ passes.

The [stronger statement](MandelbrotArea/RimReturnPlaneSeparatorCommonDrop.lean)
also gives a single point fixed by $f_c^Q$ close to both $P_{j+1}$
and $P_{l+1}$. Its multiplier has absolute value in $(1,1+\varepsilon)$.
The [coverage test](MandelbrotArea/RimReturnPlaneSeparatorListDrop.lean)
does not need this point as an input. Finding sufficiently many
qualifying drops and ruling out simultaneous satisfaction of the
tests remain open.

### Why the period can be taken so short

1. If $E_k\le C E_i$ and the final position has no earlier weak
   neighbor before $h$, the [inverse branch](MandelbrotArea/RimReturnPlaneSeparatorInverseNear.lean)
   gives a disk around $P_i$ on which all intermediate iterates
   avoid zero. The derivative ratio bounds the forward derivative.
   [The quarter theorem](MandelbrotArea/RimReturnPlaneSeparatorFractionPortion.lean)
   now supplies all the hypotheses for the existing period window,
   contradicting the drop. This forces a weak visit near $P_k$,
   even in [an arbitrarily short initial fraction of the gap](MandelbrotArea/RimReturnPlaneSeparatorEarlyCopy.lean).
   If there is no such visit, $E_i$ must be small by the uniform
   upper bound on $E_k$. This gives an [early weak visit near $P_i$](MandelbrotArea/RimReturnPlaneSeparatorEitherCopy.lean).
2. A weak neighbor [supplies a moving preimage](MandelbrotArea/RimReturnPlaneSeparatorTraceNear.lean)
   for the indicated visit. Thus the [matching argument](MandelbrotArea/RimReturnPlaneSeparatorMatching.lean)
   accepts `NearWeak` in the first conjunct of `Matching.visits`.
   Use `NearWeak.self` for a weak visit itself. The
   [same period works throughout a neighborhood](MandelbrotArea/RimReturnPlaneSeparatorAllNear.lean)
   at all later visits with the specified size and time conditions.
   There is also a [weighted version](MandelbrotArea/RimReturnPlaneSeparatorWeightedNear.lean).
3. For $l=k$ use the short time bound on $j$. For $l=i$ apply
   the theorem with $i$ as the shielded time, with a disk fraction
   $\gamma\ge\beta$ so close to one that $\gamma(1+\delta)>1$.
   If $NQ\ge h$, [clearance would give](MandelbrotArea/RimReturnPlaneSeparatorCommonPeriod.lean)
   $d_k\ge\gamma d_i\ge\gamma(1+\delta)d_k$. This is impossible.

Even the [weaker conclusion about period length alone](MandelbrotArea/RimReturnPlaneSeparatorStable.lean)
is uniform in a useful way. Both thresholds $A,\eta$ for a strong
period can be chosen from $B,T$ alone, independent of $c,N,\delta$.

## Comparing derivatives between visits

Write $P_i=f_c^i(c)$ and $E_i=|(f_c^{i+1})'(c)|$ with the derivative
in the dynamical plane. Fix $B,T\ge1$. At a shielded time $k$, set
$r=|P_k|$. Shielding means $r^2\le B|x-c|$ for every $x$ mapping
to zero in at most $k$ steps.

[Lean proves](MandelbrotArea/RimReturnPlaneSeparatorComparable.lean)
the following statement without any hypothesis about coverage. There
are $A\ge1$ and $\eta>0$ chosen **before** any integer $N\ge1$.
For that $N$ there are constants $C\ge1$ and $d>0$ such that,
for any `InfiniteReturns c` and any
$$
  i<j\le k,\quad |P_i|,|P_j|\le Tr,\quad h=j-i,
$$
either there is an $m$ with
$$
 N(m+1)<h,\qquad |P_m|\le Ar,\qquad E_m\ge\eta,
$$
or both $E_i\le C E_j$ and $E_j\le C E_i$. In the second case
when no such $m$ exists, the inverse of $f_c^h$ taking $P_j$
to $P_i$ extends through $B(P_j,dr)$.

* If the inverse is [blocked](MandelbrotArea/RimReturnPlaneSeparatorInverseCost.lean),
  there is an earlier weak visit close to $P_j$ before time $h$.
  A sufficiently weak visit would force an even
  [shorter strong period](MandelbrotArea/RimReturnPlaneSeparatorInverseWindow.lean).
  The quarter theorem on the inverse branch gives the
  [first inequality](MandelbrotArea/RimReturnPlaneSeparatorInverseStretch.lean).
* For the other direction use the [exclusion disk](MandelbrotArea/RimReturnPlaneSeparatorProtect.lean)
  around $P_i$. If $f_c^h(x)$ is small compared to the preceding
  critical values, the [inverse estimate](MandelbrotArea/RimReturnPlaneSeparatorOrigin.lean)
  gives a zero within a small multiple of $|x|$ of $x$.
  Thus on a smaller disk the [final values stay away from zero](MandelbrotArea/RimReturnPlaneSeparatorOrbitFloor.lean)
  in units of $r$. Applying Cauchy to the reciprocal gives the
  [opposite inequality](MandelbrotArea/RimReturnPlaneSeparatorUpperCompare.lean).

The constants $C,d$ can deteriorate with $N$. This controls the
derivatives through fixed multiples of the first eligible period.
It leaves the behavior over longer intervals open.

## How a small derivative delays a change of scale

Assume `InfiniteReturns c`. Set $P_i(a)=f_a^i(a)$,
$E_i(a)=(f_a^{i+1})'(a)$, with the derivative taken in the
dynamical plane. Let $d_k$ denote the distance from $c$ to
the nearest center of period at most $k+1$. Fix $B,T\ge1$,
$0<\alpha<1$ and an integer $N$ satisfying
$$
   N > 2\left(\frac{1+\alpha}{1-\alpha}\right)^2 .
$$

At a shielded time $k$ set $r=|P_k(c)|$, so
$r^2\le B|x-c|$ whenever $f_c^h(x)=0$ and $h\le k$.
If coverage fails, then for **every** fixed $K$, at all sufficiently
late shielded times and all $i\le k$ with $|P_i(c)|\le Tr$,
[Lean proves](MandelbrotArea/RimReturnPlaneSeparatorAllWindow.lean)
$$
 m\le k+1,\quad |E_i(c)| (4^m r)^N\le K
 \quad\Longrightarrow\quad d_{i+m}\ge\alpha d_k .
$$

At $i=k$ this extends the window $4^m r=O(1)$ when
$|E_k(c)|\to0$. The extra time before rounding is
$\log_4(1/|E_k(c)|)/N$, subject to the cap $k+1$.
[A frequent violation](MandelbrotArea/RimReturnPlaneSeparatorWindowCoverage.lean)
proves `Ample c`. No such violation has been established.

### Keeping the actual derivative

There is a more precise [necessary condition](MandelbrotArea/RimReturnPlaneSeparatorTracePrice.lean).
Fix $K$ and $\varepsilon>0$. At all sufficiently late shielded times,
if $|E_i(c)|$ is sufficiently small and $P_{i+h}(a)=0$ for
$0<h\le k+1$, $|a-c|\le\alpha d_k$, there is an $x$ with
$$
 f_c^h(x)=0,\qquad |x-P_i(c)|<\varepsilon r,\qquad
 |E_i(c)|\,|(f_c^h)'(x)|^N>K.
$$
This allows the preimage derivative to grow. For the coarser result
use the [first factor](MandelbrotArea/RimReturnPlaneSeparatorRootGrowth.lean)
to bound it by $|x|4^h$. The case of $|E_i(c)|$ bounded below
then follows from [the earlier window](MandelbrotArea/RimReturnPlaneSeparatorBoth.lean).

For the proof let $Z$ be the moving preimage on $B(c,d_k)$,
and put $g(a)=(f_a^h)'(Z(a))$. If $|Z(c)|\le (T+\varepsilon)r$,
then on each strictly smaller disk $|g|$ has a
[uniform positive lower bound](MandelbrotArea/RimReturnPlaneSeparatorSlopeFloor.lean)
and $|E_i|$ a uniform upper bound. Both functions are nonvanishing.
Choose $\alpha<s<1$ with $2(1+s)^2\le N(1-s)^2$.
[Apply Harnack](MandelbrotArea/RimReturnPlaneSeparatorCompensate.lean)
to the two logarithms with opposite signs on the disk of radius
$(\alpha/s)d_k$. The bounds at radius $\alpha d_k$ cost factors
$(1+s)/(1-s)$ and its reciprocal. Thus bounded
$|E_i(c)||g(c)|^N$ would give a
[uniform bound](MandelbrotArea/RimReturnPlaneSeparatorTradeRadius.lean)
on $|E_i(a)||g(a)|^2$. At a meeting $Z(a)=P_i(a)$,
[the multiplier derivative estimate](MandelbrotArea/RimReturnPlaneSeparatorTradePrice.lean)
would then give a bounded ratio between center distance and conformal
radius. Under failure of coverage this is
[impossible](MandelbrotArea/RimReturnPlaneSeparatorTradeFree.lean)
at late centers.

## A short neutral period at every weak visit

Let $P_i(a)=f_a^i(a)$, $E_i(a)=(f_a^{i+1})'(a)$, where this prime
means differentiation in the dynamical plane. Write
$L_i=E_i'(c)/E_i(c)$ with the prime here meaning differentiation in
the **parameter**. Put $d_k$ equal to the distance from $c$ to the
nearest center of period at most $k+1$.

Fix `InfiniteReturns c` and $B,T\ge1$. At a shielded time $k$ put
$r=|P_k(c)|$, so that $r^2\le B|x-c|$ for every $f_c^h(x)=0$ with
$0\le h\le k$. Then [`all_quiet`](MandelbrotArea/RimReturnPlaneSeparatorAllQuiet.lean)
gives a bounded list of positive periods for each such $k$.
Its cardinality bound is independent of $k$ and of all the choices below.

Choose a positive integer $A$, a number $0<\beta<1$, an accuracy
$\varepsilon>0$ and an integer $N\ge1$. There is a threshold
$\theta>0$ such that at all sufficiently late shielded $k$, every
$i\le k$ with
$$
 |P_i(c)|\le Tr,\qquad |E_i(c)|\le\theta
$$
has a period $q$ from the list satisfying the conclusions below,
provided at least one of these conditions holds.

* $i+1\le A(k-i)$. This case holds unconditionally.
* Coverage fails at $c$. In this case **even $i=k$ is allowed**.

### The estimates for the same period

Set $j=i+q$. The conclusion [`Quiet`](MandelbrotArea/RimReturnPlaneSeparatorQuiet.lean)
includes $q\le i$, $Nq\le i+1$, no centers of period at most
$i+Nq+1$ in the open disk $B(c,\beta d_k)$, and
$$
 \left|\left|E_j(c)/E_i(c)\right|-1\right|<\varepsilon,\qquad
 d_k|L_j-L_i|<\varepsilon .
$$
There is one sign $\sigma\in\{1,-1\}$ such that for **every**
$|a-c|\le\beta d_k$,
$$
 \left|\sigma P_j(a)/P_i(a)-1\right|\le\varepsilon,\qquad
 \left|E_j(a)/E_i(a)-E_j(c)/E_i(c)\right|<\varepsilon.
$$

The [period bounds](MandelbrotArea/RimReturnGapNearLabels.lean)
also give $|P_{q-1}(c)|\le Kr$ and
$\eta\le|E_{q-1}(c)|\le K$ with $K,\eta>0$ fixed before
$A,\beta,\varepsilon,N$. There is a point $z$ fixed by $f_c^q$
within $\varepsilon r^2$ of $P_{i+1}(c)$ with
$1<|(f_c^q)'(z)|<1+\varepsilon$. Its least period may divide $q$.
With arbitrary nonnegative weights on such a finite collection of
visits of positive total weight,
[`weighted_quiet`](MandelbrotArea/RimReturnPlaneSeparatorWeightedQuiet.lean)
gives a fixed positive fraction of the weight with the **same**
$q,z$. The fraction can depend on the test choices.

### Proof

1. Use the [weighted selection of periodic points](MandelbrotArea/RimReturnGapNearWeighted.lean).
   The integer $m$ controlling weight loss also gives a disk of
   radius $\ell^2/(2m)$ around $z$ on which the displacement of
   $f_c^q$ is bounded by $4\ell^2$, where $\ell=\alpha r$
   for a fixed $0<\alpha\le1$. At fixed $m$, [Cauchy estimates](MandelbrotArea/RimReturnPlaneSeparatorMarkedDisk.lean)
   control the return on a smaller disk independent of the accuracy.
2. For a [sequence of improving matches](MandelbrotArea/RimReturnPlaneSeparatorMatching.lean)
   at this fixed $m$, every fixed number of passes keeps the roots
   of zero [separated](MandelbrotArea/RimReturnPlaneSeparatorMatchedSafe.lean)
   from $P_i(c)$ in units of $|P_i(c)|$. At the same time one can
   get [as close as desired](MandelbrotArea/RimReturnPlaneSeparatorMatchedRoots.lean)
   by allowing more passes, still bounded in number for each accuracy.
   [Clearance](MandelbrotArea/RimReturnPlaneSeparatorMatchedRoom.lean)
   follows from the original time window or, under failure of coverage,
   by tracing a hypothetical new center back to a forbidden root.
3. [Move a common root](MandelbrotArea/RimReturnPlaneSeparatorShared.lean)
   close to both visits, reflecting it if needed. This gives the
   signed ratio and a [uniform bound](MandelbrotArea/RimReturnPlaneSeparatorLagFlat.lean)
   on the normalized return near one. A [contracting limit](MandelbrotArea/RimReturnPlaneSeparatorLagTrap.lean)
   would trap the root away from zero. Evenness makes the sign harmless
   for the iterate that reaches zero.
4. The [shifted slope at the orbit point](MandelbrotArea/RimReturnPlaneSeparatorMatchedSlope.lean)
   has norm tending to one. Each fixed power of the inverse
   derivative quotient is [eventually bounded by two](MandelbrotArea/RimReturnPlaneSeparatorLagPower.lean).
   [Differentiating the powers](MandelbrotArea/RimReturnPlaneSeparatorLagRate.lean)
   gives the logarithmic derivative conclusion. [Schwarz–Pick](MandelbrotArea/RimReturnPlaneSeparatorLagVariation.lean)
   gives [uniform constancy](MandelbrotArea/RimReturnPlaneSeparatorLagPhase.lean)
   on every smaller disk without choosing a limiting angle.
5. [Contradiction by sequences](MandelbrotArea/RimReturnPlaneSeparatorFixedMark.lean)
   gives a tolerance for each $m$. The weighted selection accepts
   this entire sequence of tolerances and returns a finite upper
   bound on $m$. Taking extrema over that finite range gives one
   threshold. A singleton yields the result for each visit.

[`quiet_coverage`](MandelbrotArea/RimReturnPlaneSeparatorQuietCoverage.lean)
takes the contrapositive at $i=k$. For fixed $\beta,\varepsilon,N$,
it suffices to find arbitrarily weak shielded returns where **every**
eligible short strong period fails at least one test, for any fixed
bounds $K,\eta$. Neither the existence of such returns nor the exclusion
of this simultaneous rigidity has been proved.

## Exceptional scales for changes in center distance

Let $P_i=f_c^i(c)$, $D_i=|(f_c^i)'(c)|$, and $d_i$ be the distance
to the nearest center of period at most $i+1$. Fix an infinitely
renormalizable $c$, $B\ge1$ and $\delta>0$. Write $r=|P_k|$
at a shielded time, so $r^2\le B|x-c|$ whenever $f_c^j(x)=0$
for some $j\le k$.

### Counting exceptional bands

For any $L>1$ and $A>0$, call band $j$ exceptional if it contains
even one shielded time $k$ for which there is an $n$ satisfying
$$
  2^{-j-1}<r\le 2^{-j},\qquad L^{|n-k|}r\le A,\qquad
  \max(d_n/d_k,d_k/d_n)\ge1+\delta .
$$
If `Ample c` fails, [Lean proves](MandelbrotArea/RimReturnPlaneSeparatorScaleCount.lean)
that there is an integer $g$ **independent of $L,A$ and $N$** such
that for every fixed positive integer $N$, every sufficiently late
interval of band indices $[m,Nm]$ contains at most $g$ exceptional
bands. The starting threshold can depend on $L,A,N$.

More precisely, if even one shielded return belongs to band $i$,
then [every sufficiently late band](MandelbrotArea/RimReturnPlaneSeparatorOccupied.lean)
$j$ with $i+g\le j\le Ni$ is free of exceptions. The shielding
constant for band $i$ may be chosen separately, before $g$.

Write $F(n)$ for the count of exceptional bands from $0$ through $2^n$.
For any positive integer $D$, use $N=2^{Dg}$ to get
$F(n+Dg)\le F(n)+g$ for all sufficiently large $n$.
[Induction](MandelbrotArea/RimReturnPlaneSeparatorTally.lean) gives
$D F(n)\le n+C_D$. Thus
[`sparse`](MandelbrotArea/RimReturnPlaneSeparatorScaleSparse.lean) gives
$$
   \lim_{n\to\infty}\frac{F(n)}{n}=0 .
$$
A violation proves coverage. This counts bands among **all** dyadic
scales. There may be very few bands containing shielded times.

### The missing radii

[Backward changes](#windows-at-every-shielded-return) are already
excluded. A forward change gives an early preimage $y$ of zero at
depth $i<n-k$ with $|y-c|\le C_0r^2$. For any $K$-shielded time $j$
write $R=|P_j|$. If $R>KC_0r$, shielding forces $j<i$.
For any fixed integer $N>0$, choose $u>1$ with $u^N<L$.
Then $u^j R$ diverges at late $K$-shielded times if coverage fails,
while $L^{n-k}r\le A$. Thus the
[power estimate](MandelbrotArea/RimReturnPlaneSeparatorPowerSeparation.lean)
and [`vacant`](MandelbrotArea/RimReturnPlaneSeparatorVacant.lean)
give, for every fixed $M>0$,
$$
  R>KC_0r\quad\Longrightarrow\quad R^N>Mr
$$
simultaneously for all $K$-shielded times, once $k$ is large.
[Use $M=2$](MandelbrotArea/RimReturnPlaneSeparatorBand.lean)
for the band count.

### Expansion at a single isolated record

There is also a restriction at the early preimage itself. This part
begins **without** assuming failure of coverage. Given $T\ge32$,
[`drop_or_peak`](MandelbrotArea/RimReturnPlaneSeparatorDropPeak.lean)
gives $U,\eta>0$ such that, for every shielded $k$ and $k<n\le2k$
with $d_k\ge(1+\delta)d_n$, one of the following holds.

* Some $m<n-k$ satisfies $|P_m|\le Ur$ and $D_{m+1}\ge\eta$.
* There is a depth $0<i<n-k$ with a root $y$ of $f_c^i$ such that
  all other roots $x$ through depth $i$ satisfy
  $T^2|y-c|<|x-c|$. Moreover
  $$
  T^2|P_i|\le64,\quad D_{i+1}>T,\quad rD_i>T,\quad
  |P_i|\le4C_0r^2D_i,\qquad
  \frac{D_i}{|P_i|}>T\,\frac{D_j}{|P_j|}\quad(j<i).
  $$

In the absence of a comparable initial visit,
[spacing forces coalescence](MandelbrotArea/RimReturnPlaneSeparatorEarlyBranch.lean)
of all the roots at depths below $n-k$ near $c$. Take the first
depth in this cluster. The [empty annulus theorem](RimReturn.md#from-a-hole-in-the-set-of-preimages-to-a-univalent-disk)
gives [univalence](MandelbrotArea/RimReturnPlaneSeparatorFirstDisk.lean)
on $B(c,2T^2C_0r^2)$. The quarter theorem on each earlier iterate
and a growth estimate at the root give the
[strict record](MandelbrotArea/RimReturnPlaneSeparatorPeak.lean).

If coverage fails and $L^{n-k}r\le A$, the
[initial visits](MandelbrotArea/RimReturnPlaneSeparatorRemote.lean)
are excluded at every fixed multiple of the scale for large $k$.
Consequently [`fast_peak`](MandelbrotArea/RimReturnPlaneSeparatorFastPeak.lean)
gives arbitrarily late isolated records with $D_i>H L^i$ for any
fixed $H>0$ along such drops. The exponential growth test therefore
needs to be checked only at the isolated records `Peak c i T` for
one fixed $T>0$. Existence of enough drops or exclusion of the
isolated records remains open.

## Spacing of visits and forward control

Write $P_i=f_c^i(c)$, $D_i=|(f_c^i)'(c)|$, $E_i=D_{i+1}$
and $d_i$ for the distance to the nearest center of period at
most $i+1$. Suppose `InfiniteReturns c`. Fix $B,T\ge1$, set
$r=|P_k|$ and assume $k$ is shielded, meaning $r^2\le B|y-c|$
for all $f_c^h(y)=0$, $0\le h\le k$.

### An earlier period within each time gap

For some $A\ge1$, $\eta>0$ depending only on $B,T$,
[every pair of visits](MandelbrotArea/RimReturnPlaneSeparatorSpacing.lean)
satisfies
$$
  i<j\le k,\quad |P_i|,|P_j|\le Tr
  \quad\Longrightarrow\quad
  \exists m<j-i,\qquad |P_m|\le Ar,\quad E_m\ge\eta .
$$
The period $m+1$ here means the length of a critical orbit segment.
The theorem does not require failure of coverage.

To see why, fix a positive integer $N$ and take the **first** $m$
meeting suitable size and derivative bounds chosen independently of
$N$. If $E_i$ is sufficiently small,
[`common_time`](MandelbrotArea/RimReturnPlaneSeparatorFirst.lean)
guarantees such an $m$, $N(m+1)\le i+1$, and a disk of radius
$\sigma_N r$ about $P_i$ containing no preimage of zero of positive
depth through $N(m+1)$. For this,
[choose a periodic point](MandelbrotArea/RimReturnPlaneSeparatorPrecision.lean)
near $P_{i+1}$ with error small compared to the radius of its inverse
chart. Its period $Q$ satisfies $m+1\le Q$.
[A derivative estimate](MandelbrotArea/RimReturnPlaneSeparatorUnramified.lean)
for $f_c^{NQ}$ on a smaller disk and
[the critical point of the quadratic](MandelbrotArea/RimReturnPlaneSeparatorSafe.lean)
give the exclusion. At a strong visit the lift from the original
shielded disk gives [exclusion through $k-i$](MandelbrotArea/RimReturnPlaneSeparatorProtect.lean).

Now use $N=1$. If the gap is too short to contain the earlier period,
both cases give an excluded disk through $j-i$.
In the absence of any comparable visit before time $j-i$,
[an inverse branch](MandelbrotArea/RimReturnPlaneSeparatorPrecede.lean)
of $f_c^{j-i}$ at $P_j$ taking $P_j$ to $P_i$ would extend to a large
disk in units of $r$. Its image omits zero. Koebe's quarter and growth
estimates then put the image of zero in the excluded disk. Finally
[retain a strong visit](MandelbrotArea/RimReturnGapSubperiodBound.lean)
with a fixed increase in the radius.

If coverage fails, [`spaced`](MandelbrotArea/RimReturnPlaneSeparatorCoalesce.lean)
and the [earlier rate bound](#windows-at-every-shielded-return)
give $L^{j-i}r\to\infty$ for every fixed $L>1$ as $k\to\infty$.
Consequently, for fixed $C$, all preimages of zero within $Cr^2$
of $c$ at depths less than $h\le k$ with $L^h r$ bounded have
diameter $o(r^2)$ by [coalescence](MandelbrotArea/RimReturnGapDebitCollapse.lean).
This still permits a single cluster.

### Forward distances

Assume `Ample c` fails. For any $\alpha\in(0,1)$ and $\sigma>0$,
at sufficiently late shielded times, suppose $i\le k$, $|P_i|\le Tr$
and $E_i$ is sufficiently small. For every $1\le h\le k+1$,
[`trace_root`](MandelbrotArea/RimReturnPlaneSeparatorTrace.lean) gives
$$
 |a-c|\le\alpha d_k,\quad f_a^{i+h}(a)=0
 \quad\Longrightarrow\quad
 \exists x,\quad f_c^h(x)=0,\quad |x-P_i|<\sigma r.
$$
The [short preimage](#short-preimages-with-bounded-derivative)
tracks $P_i$ in parameter space. The preimage through $P_i(a)$
can move back to $c$ on the same disk. [Closeness transfers](MandelbrotArea/RimReturnPlaneSeparatorPulls.lean)
between the two preimages, including when their depths differ.
Thus [exclusion on the phase disk](MandelbrotArea/RimReturnPlaneSeparatorDelay.lean)
implies $d_{i+h}\ge\alpha d_k$. For fixed $N$,
[`forward`](MandelbrotArea/RimReturnPlaneSeparatorForward.lean)
applies this at $h=N(m+1)$ using the same first period for every
sufficiently weak visit. When $i=k$, a fixed drop by time $n>k$
therefore requires $L^{n-k}r\to\infty$ for every fixed $L>1$
along sequences with $E_k\to0$.

### Removing the weakness assumption

Allow arbitrary $E_k$. For $n>k$ and fixed $\delta>0$, $L>1$, if
$$
  d_k\ge(1+\delta)d_n,\qquad L^{n-k}r\ \text{is bounded},
$$
then [`large_mass`](MandelbrotArea/RimReturnPlaneSeparatorRapid.lean)
gives $r\sum_{j<n-k}D_j\to\infty$. Indeed a drop forces a zero
within $Cr^2$ of $c$ of depth less than $n-k$. For a bound
$r\sum_{j<n-k}D_j\le A$, the
[quadratic error estimate](MandelbrotArea/RimReturnPlaneSeparatorMass.lean)
forces some $|P_j|\le2CAr$ before $n-k$. Such a visit inherits
shielding and contradicts the earlier rate bound.

In particular, if $D_j\le K L^j$ for all $j$, the geometric sum
[excludes this drop](MandelbrotArea/RimReturnPlaneSeparatorBoth.lean).
The elementary $D_j\le4^j$ suffices for the two-sided statement
$$
  4^{|n-k|}r\ \text{bounded}
  \quad\Longrightarrow\quad d_n/d_k\to1 .
$$
No condition is imposed on the orbit at time $n$. A fixed drop in
this window infinitely often proves coverage. The existence of such
drops, or a contradiction to the remaining slow changes, is open.

## Rigidity for all close visits

Let $s$ be the hypothesis `InfiniteReturns c`, let $P_i=f_c^i(c)$,
$E_i=|(f_c^{i+1})'(c)|$, $V_i=P'_i(c)/P_i(c)$, and let $d_k$
be the distance to the nearest center of period at most $k+1$.
The prime in $V_i$ means differentiation in parameter space.
Fix $B,T\ge 1$. Write $r=|P_k|$. Shielding at $k$ is the inequality
$r^2\le B|x-c|$ whenever $f_c^h(x)=0$ for some $0\le h\le k$.

### One tolerance for every pair

Suppose `Ample c` fails. Fix $0<\alpha<1$ and $\varepsilon>0$.
[Lean gives a single $\delta>0$](MandelbrotArea/RimReturnPlaneSeparatorModulus.lean)
such that at **every** shielded time $k$, whenever
$$
  i<j\le k,\qquad |P_i|\le Tr,\qquad |P_j-P_i|\le\delta r,
$$
we have
$$
 d_k|V_j-V_i|<\varepsilon,\qquad
 \left|1-\frac{P_j(a)}{P_i(a)}\right|<\varepsilon
 \quad\text{for all }|a-c|\le\alpha d_k.
$$
Here $P_i(a)=f_a^i(a)$. Neither $E_i$ nor $E_j$ has a positive
lower bound in the hypotheses. In the
[limit statement](MandelbrotArea/RimReturnPlaneSeparatorUniversal.lean)
the earlier `Revisit` field for the derivative is set to zero, so
its inequality is automatic. The proof splits into the
[strong case](#rigidity-at-every-strong-revisit) and a new
[weak case](MandelbrotArea/RimReturnPlaneSeparatorShadow.lean).
The finite statement follows by extracting a sequence of
counterexamples and using compact convergence.

### Short preimages with bounded derivative

Here only $s$ and the geometric hypotheses are needed.
[For every $\varepsilon>0$](MandelbrotArea/RimReturnPlaneSeparatorNear.lean)
there is $C\ge1$ such that for each integer $b\ge1$ some $\theta>0$
has the following property. At a shielded time $k$, if $i\le k$,
$|P_i|\le Tr$ and $E_i\le\theta$, there exist $x$ and $1\le m\le i$ with
$$
 bm\le i+1,\quad f_c^m(x)=0,\quad |x-P_i|<\varepsilon r,\quad
 |(f_c^m)'(x)|\le C .
$$
Crucially, $C$ is fixed before $b$.

1. [The selection argument](MandelbrotArea/RimReturnPlaneSeparatorProfile.lean)
   retains a positive minimum inverse radius through the finite induction
   on return labels. A [nearby periodic point](MandelbrotArea/RimReturnPlaneSeparatorChoose.lean)
   then comes with a uniform neighborhood in units of $r^2$.
   On a smaller neighborhood, [one trip](MandelbrotArea/RimReturnPlaneSeparatorTurn.lean)
   increases the distance to this point by a factor of at most $36$.
2. [A bounded number of trips](MandelbrotArea/RimReturnPlaneSeparatorBuffer.lean)
   suffices to find a nearby point that hits zero one step earlier.
   [Pulling both points back](MandelbrotArea/RimReturnPlaneSeparatorPull.lean)
   by the quadratic map costs a square root in accuracy.
   The [lifted disk](MandelbrotArea/RimReturnPlaneSeparatorLift.lean)
   has radius comparable to $r$. On it $f_c^m$ is bounded in units
   of $r$, and its derivative has modulus at least one at the disk center.
3. The zero obtained this way could have a large derivative.
   [Rescale this disk](MandelbrotArea/RimReturnPlaneSeparatorLocalMap.lean)
   and take a limit on the component of local boundedness containing
   its center. The slope at the center makes the limit nonconstant.
   If the frontier comes close, use the
   [boundary zeros](MandelbrotArea/RimReturnPlaneSeparatorZeros.lean).
   Otherwise a compact disk lies inside that component and the original
   zero has a controlled derivative by Cauchy estimates.
   [The replacement](MandelbrotArea/RimReturnPlaneSeparatorReplace.lean)
   keeps the same iterate, with
   [one derivative cap](MandelbrotArea/RimReturnPlaneSeparatorSelect.lean).

Finally, under failure of coverage, [one motion of the zero](MandelbrotArea/RimReturnPlaneSeparatorFollow.lean)
avoids all earlier critical visits on compact subdisks by
[`long_free`](MandelbrotArea/RimReturnPlaneMotionLongFree.lean).
The initial tolerance for this motion is fixed before the derivative
cap. Both close visits track the same zero, so their ratio stays near one.

The conclusion still allows configurations in which all these ratios
stay near one, or there are no arbitrarily close pairs on this scale.
The [longer periods of near-constant center distance](#rigidity-at-every-strong-revisit)
in the strong case use further hypotheses. Unconditional coverage is open.

## Windows at every shielded return

Use $P_j=f_c^j(c)$, $E_j=|(f_c^{j+1})'(c)|$, $r=|P_k|$.
Write $d_j$ for the distance to the closest center of period at most
$j+1$. Assume `InfiniteReturns c` and fix $B\ge1$. At a shielded time
$k$, every $x$ that reaches zero in at most $k$ steps satisfies
$r^2\le B|x-c|$. There is **no lower bound on $E_k$** in the
following results.

### A bound in terms of the elapsed time

If `Ample c` fails, then for fixed $\delta>0$, every sequence of
drops
$$
    d_n\ge (1+\delta)d_k,\qquad k\longrightarrow\infty
$$
ending at shielded times satisfies
$$
    L^{k-n}|P_k|\longrightarrow\infty\quad\text{for every fixed }L>1.
$$
This is [`Separator.logarithmic`](MandelbrotArea/RimReturnPlaneSeparatorElapsed.lean).
Thus every fixed multiple of $\log(1/r)$ steps before the return
sees a vanishing relative change in $d$. The starting time $n$
can vary and has no shielding hypothesis.
Even without a drop, [`subexponential`](MandelbrotArea/RimReturnPlaneSeparatorRate.lean)
gives $L^k|P_k|\to\infty$ at shielded returns if coverage fails.
The two contrapositives are `interval_coverage` and `rate_coverage`.

### An exact sum of shorter periods

Fix an integer $N\ge1$. If coverage fails, there exist $T\ge1$ and
$\theta>0$ such that, for any $\delta>0$, at every sufficiently late
shielded time $k$ there is a cutoff $i$ and a list of $N$ indices
$m_j$ with
$$
\begin{gathered}
 k-i=\sum_{j=1}^N(m_j+1),\qquad k+1\le 2^N(i+1),
 \qquad \min_j m_j\le i,\\
 |P_i|,|P_{m_j}|\le Tr,\qquad E_{m_j}\ge\theta,\qquad
 d_i<(1+\delta)d_k .
\end{gathered}
$$
[The list](MandelbrotArea/RimReturnPlaneSeparatorSum.lean) allows
repetitions. [Iteration](MandelbrotArea/RimReturnPlaneSeparatorIterate.lean)
retains the exact elapsed time. Taking the
[shortest entry](MandelbrotArea/RimReturnPlaneSeparatorBackward.lean)
shows that a drop from $n$ to $k$ as above requires a strong visit
$m$ with
$$
    N(m+1)<k-n,\qquad
    \theta\le 2Tr\,|(f_c^m)'(c)|\le 2Tr\,4^m .
$$
Choose $N$ with $L^N\ge16$. Then
$L^{k-n}r\ge\theta^2/(4T^2 r)$, which diverges since
[shielded radii shrink](MandelbrotArea/RescaleRetreatCutoff.lean).
For the result with exponent $k$, repeatedly take the shorter
piece of a split. [Every fixed initial fraction](MandelbrotArea/RimReturnPlaneSeparatorPrefix.lean)
then contains a strong visit at a comparable radius.

### Why the derivative floor can be removed

The [path argument](#period-windows-without-a-collision-assumption)
needs [three local estimates](MandelbrotArea/RimReturnPlaneSeparatorPortion.lean)
for $F(z)=f_c^{m+1}(P_i+P_k z)/P_k$, with $m+1+i=k$.
They are boundedness on a fixed disk, a positive lower bound for
$|F'(0)|$, and clearance from preimages of zero up to depth $m+1$.
The [uniform distance theorem](MandelbrotArea/RimReturnPlaneSeparatorUniform.lean)
now takes these local hypotheses directly.

* For weak $E_k$, [the packet theorem](MandelbrotArea/RimReturnGapPacketFraction.lean)
  produces a visit $j$ with $2(j+1)\le k+1$ and $|P_j|\le2r$.
  The [inverse branch](MandelbrotArea/RimReturnGapSweepDeep.lean)
  gives $m\le j$, $4r\le R\le Cr$ and a univalent $g$ on the unit disk
  such that
  $$
    f_c^m(g(w))=P_k+Rw,\quad g(0)=c+P_i^2,\quad
    g(v)=c,\quad |v|\le1-\alpha
  $$
  for fixed $\alpha>0$. The visits at $m$ and $i$ have bounded
  relative size. The shorter one at $m$ is strong.
* The branch comparison gives $\alpha^2 E_i\le256C E_k$, while
  $r\le A|P_i|$ by shielding. [The chain rule](MandelbrotArea/RimReturnPlaneSeparatorFloor.lean)
  gives $|F'(0)|\ge\alpha^2/(256CA)$ even when both $E_i,E_k$ vanish
  in the limit.
* Koebe growth gives $|g'(0)|\ge\alpha^2 |P_i|^2$. The
  [small disk estimate](MandelbrotArea/RimReturnPlaneSeparatorRoom.lean)
  puts $c+(P_i+P_kz)^2$ in $g(B(0,1/(128C)))$ for all sufficiently
  small $|z|$, uniformly. The final image has distance at most
  $r/128$ from $P_k$. An earlier zero after the first step would
  put $c$ in a forbidden intermediate image of $g$.
  [These estimates](MandelbrotArea/RimReturnPlaneSeparatorAlive.lean)
  give [the required local control](MandelbrotArea/RimReturnPlaneSeparatorGraft.lean).
* The [weak case](MandelbrotArea/RimReturnPlaneSeparatorWeak.lean)
  and [strong case](MandelbrotArea/RimReturnPlaneSeparatorCut.lean)
  together give a [split at every late shielded time](MandelbrotArea/RimReturnPlaneSeparatorSlice.lean).

A longer window proportional to $k$ is still open. Both $T$ and
$\theta$ can deteriorate with $N$. There is also no proof that
a fixed fractional drop must occur.

## Period windows without a collision assumption

Suppose `InfiniteReturns c`. Let $P_j=f_c^j(c)$,
$E_j=|(f_c^{j+1})'(c)|$ and $d_j$ be the distance to the nearest
center of period at most $j+1$. The derivative is in the phase plane.
Write $u=P_k$. Shielding at $k$ means $|u|^2\le B|x-c|$ for every
$x$ with $f_c^h(x)=0$ for some $0\le h\le k$.

Fix $B,T\ge1$, $\eta>0$. At a shielded time suppose that

$$
 i<k,\qquad |P_i|\le T|u|,\qquad E_i,E_k\ge\eta.
$$

The two positions may be far apart on the scale $|u|$.
If coverage fails, [the uniform estimate](MandelbrotArea/RimReturnPlaneSeparatorUniform.lean)
is

$$
     \frac{d_{\max(i,k-i-1)}}{d_k}\longrightarrow 1
     \qquad(k\longrightarrow\infty).
$$

The ratio is at least one by monotonicity. The cutoff in periods is
the longer of $i+1$ and $k-i$. A fixed fractional decrease from this
cutoff infinitely often [proves coverage](MandelbrotArea/RimReturnPlaneSeparatorCoverage.lean).
The window ends at $k$. The [longer window for close visits](#rigidity-at-every-strong-revisit)
uses a different hypothesis.

### Returns that the dynamics supplies

For each fixed $B\ge1$, $\eta>0$, and integer $N\ge1$, if coverage
fails, there are $T\ge1$ and $\theta>0$ with the following property.
For any $\epsilon>0$, at every sufficiently late $B$-shielded return
with $E_k\ge\eta$, there exist $m\le i<k$ such that
$$
\begin{gathered}
 |P_i|,|P_m|\le T|u|,\qquad E_i,E_m\ge\theta,\\
 N(m+1)\le k-i,\qquad k+1\le 2^N(i+1),\qquad
 d_i<(1+\epsilon)d_k .
\end{gathered}
$$

* [One step](MandelbrotArea/RimReturnPlaneSeparatorCut.lean) uses
  the upper bound on $E_k$ from shielding. If there were no earlier
  visit within a sufficiently large constant times $|u|$, the
  [deep return theorem](RimReturn.md#coverage-from-deep-returns-with-no-energy-bound)
  would apply. The [splitting theorem](MandelbrotArea/RimReturnGapSweepSplit.lean)
  now writes $k+1$ as the sum of two periods of strong visits.
  Use the larger as the cutoff in the uniform estimate.
* [Iteration](MandelbrotArea/RimReturnPlaneSeparatorWindows.lean) applies
  the same argument to the larger piece with the adjusted shield
  constant and derivative floor. Choose the shortest period removed.
  It fits at least $N$ times in the total length removed.
* [The unconditional alternative](MandelbrotArea/RimReturnPlaneSeparatorRecurring.lean)
  applies to every infinitely renormalizable parameter. Either there
  is coverage, or such windows occur at arbitrarily late times with
  $|P_k|$ arbitrarily small. This uses the recurring strong shielded
  returns already provided by [the inverse chart construction](RimReturn.md#controlled-returns-and-the-number-of-earlier-visits).

The constants $T,\theta$ may deteriorate with $N$. The shorter period
$m+1$ may be negligible compared with $k+1$. Neither a fixed fraction
of the full period nor a conflicting lower bound on the gain has been
established.

### Why a decrease would force a contradiction

Write $q=k-i$, $n=\max(i,q-1)$, and work along an ultrafilter.
In normalized phase coordinates consider
$$
     F(z)=f_c^q(P_i+uz)/u .
$$
The indices of $F$ are suppressed. On a fixed disk about zero these
maps are bounded by [lifting to the shielded disk](MandelbrotArea/RimReturnPlaneSeparatorStart.lean).
The limit on the component $W$ of eventual local boundedness
containing zero is [nonconstant](MandelbrotArea/RimReturnPlaneSeparatorActive.lean)
by the derivative bounds at the two visits.

1. Every point of $\partial W$ is approximated by zeros of $F$
   with [uniformly bounded derivative](MandelbrotArea/RimReturnPlaneSeparatorZeros.lean)
   for fixed accuracy. Indeed, at any finite boundary value outside
   the [countable limiting postcritical set](MandelbrotArea/RimReturnPlanePostRank.lean),
   the derivative must grow on approach from inside, since otherwise
   an inverse disk would extend the bounded region. Choose a fixed
   interior sample with large derivative. Its derivative is still
   bounded along the filter. [Continuation to zero](MandelbrotArea/RimReturnPlaneSeparatorTarget.lean)
   gives the desired preimage. In a neighborhood with no such
   preimages, the finite boundary values would therefore belong
   to a closed countable set. The [local boundary argument](MandelbrotArea/RimReturnPlaneSeparatorOmit.lean)
   excludes this. Compactness gives a common cap on each bounded
   part of the frontier.
2. A fixed decrease in distance would give a center $a$ inside
   $B(c,d_n)$ with a fixed margin and period $i+1+h$, $1\le h\le q$.
   Thus a moving depth-$h$ preimage $Y$ meets $P_i$ at $a$.
   Its [phase derivative at the base](MandelbrotArea/RescaleFreeGrowth.lean)
   must exceed any fixed bound eventually. In contrast, the
   depth-$q$ roots $Z$ with derivative below any prescribed cap
   avoid $P_i$ throughout a slightly smaller parameter disk.
3. On the initial fiber one obtains a [path of fixed width](MandelbrotArea/RimReturnPlaneSeparatorRoad.lean)
   from $P_i$ to $Y(c)$ avoiding all those $Z(c)$. For the ratios
   $1+gV$, where $g=Y/P_i-1$ and $V=P_i/(P_i-Z)$, take logarithms
   vanishing at $a$. The coordinates $V$ are bounded, holomorphic
   and disjoint. Harnack applied to differences gives
   [coherent logarithms](MandelbrotArea/RimReturnPlaneSeparatorLogs.lean).
   The resulting path is expressed as chains of arbitrarily short
   steps. Its width is fixed **before** the derivative cap.
4. Choose the cap from step 1 for an accuracy smaller than that
   width. In normalized coordinates the path now
   [cannot cross the frontier](MandelbrotArea/RimReturnPlaneSeparatorBound.lean).
   Consequently $F$ is bounded on a uniform disk at its endpoint.
   The [earlier landing estimate](MandelbrotArea/RimReturnPlaneSeparatorPrice.lean)
   bounds $|(f_c^h)'(Y(c))|$ there. This contradicts step 2 and
   proves [the distance estimate](MandelbrotArea/RimReturnPlaneSeparatorDistance.lean).

## A sharp derivative test for expanding revisits

Continue with the [strong revisits](#rigidity-at-every-strong-revisit)
and notation below. There is no condition on the limiting modulus
of the phase derivative $\Lambda_k$. If coverage fails,
[the analytic limit](MandelbrotArea/RimReturnPlaneMotionExterior.lean)
$G$ of $\Lambda_k$ has $|G(z)|\ge 1$ for all $|z|<1$.
In particular [the two limits](MandelbrotArea/RimReturnPlaneMotionLimitRate.lean)

$$
u=\lim |\Lambda_k(0)|,\qquad
v=\lim d_k\left|\frac{E'_j(c)}{E_j(c)}-\frac{E'_i(c)}{E_i(c)}\right|
$$

exist along the ultrafilter and obey $1\le u$ and $v\le 2\log u$.
Consequently [a frequent excess](MandelbrotArea/RimReturnPlaneMotionRateGap.lean)
of the second quantity over $2\log|\Lambda_k(0)|$ by any fixed
positive amount proves coverage. The constant two is the
Carathéodory bound for exterior-valued analytic functions. Whether
it is attained by these particular limits is unknown.

Here is how the proof extends the neutral result.

1. Work on any closed subdisk of radius less than one. Use
   [the extra time](MandelbrotArea/RimReturnPlaneMotionExtra.lean)
   before reaching a closer center to get
   [nearby preimages of zero](MandelbrotArea/RimReturnPlaneMotionDeepZero.lean)
   throughout this subdisk. The number of passes can depend on the
   subdisk and accuracy.
2. A [uniform bound on the phase maps](MandelbrotArea/RimReturnPlaneMotionBroad.lean)
   near one makes the trapping argument work on each of these
   subdisks, giving the exterior constraint.
3. Apply [Carathéodory's inequality](MandelbrotArea/RimReturnPlaneMotionExteriorRate.lean)
   at zero. The visit ratio tends to one, so the analytic limit
   of $E_j/E_i$ is $G$ as well. Passing to the derivative gives
   $v=|G'(0)/G(0)|$.

This test can detect expanding revisits even when the two orbit values
move together. It does not establish the existence of such a violation.

## Rigidity of neutral return derivatives

Use the [strong close revisits](#rigidity-at-every-strong-revisit)
below and put $a=c+d_kz$. In addition to the ratio of the two orbit
values, consider the **phase derivative**

$$
\Lambda_k(z)=(f_a^{j-i})'(P_i(a)).
$$

Suppose $|\Lambda_k(0)|\to 1$. If coverage fails,
[`neutral_slope`](MandelbrotArea/RimReturnPlaneMotionNeutralSlope.lean)
gives a single $\mu\in\mathbb C$, $|\mu|=1$, such that
$\Lambda_k\to\mu$ locally uniformly on $|z|<1$ along the ultrafilter.
The angle is fixed across the entire parameter disk in the limit.

For an explicit test let $E_h(a)=(f_a^{h+1})'(a)$ denote the
derivative in the dynamical plane, evaluated at the critical value.
[`neutral_rate` and `neutral_rate_coverage`](MandelbrotArea/RimReturnPlaneMotionNeutralRate.lean)
show that failure of coverage also forces

$$
d_k\left|\frac{E'_i(c)}{E_i(c)}-\frac{E'_j(c)}{E_j(c)}\right|\longrightarrow0,
$$

where the primes on $E_i,E_j$ denote parameter derivatives. A fixed
positive lower bound on a frequent set of indices suffices for
coverage. The separate [velocity test](MandelbrotArea/RimReturnPlaneMotionUniversal.lean)
uses $P_i,P_j$ instead of $E_i,E_j$ and also applies away from
neutrality.

### Why a contracting limit is excluded near the origin

* Write $F_a(w)=f_a^{j-i}(P_i(a)w)/P_i(a)$.
  [`mobile_zeros`](MandelbrotArea/RimReturnPlaneMotionZeroes.lean)
  gives, for any $\epsilon>0$, a fixed $m>0$ such that eventually
  for **every** $|z|\le 1/8$ there is $w$ within $\epsilon$ of one
  with $F_a^m(w)=0$. This uses the stability of the distance to
  earlier centers to continue a precritical point for $m$ lags.
* The ratio theorem gives $F_a(1)\to1$. A fixed deficit of
  $|F_a'(1)|$ below one would give a [trapping disk](MandelbrotArea/RimReturnPlaneMotionTrap.lean)
  about one, contradicting the nearby preimage of zero.
  [`no_contraction`](MandelbrotArea/RimReturnPlaneMotionContract.lean)
  gives a positive fraction of the disk independent of the deficit.
* The identity $E_j(a)/E_i(a)=\Lambda_k(z)F_a(1)$, an upper
  bound on the two derivatives and [Harnack control](MandelbrotArea/RimReturnPlaneMotionHeightModel.lean)
  on the reciprocal of the first give [analytic limits](MandelbrotArea/RimReturnPlaneMotionRatioLimit.lean)
  on the full disk. In the neutral case the limit of the phase
  derivative attains a local minimum of its absolute value at zero.
  The minimum modulus and identity principles make it constant.
* Independently, every fixed power of $E_i/E_j$ eventually
  has [the same bound](MandelbrotArea/RimReturnPlaneMotionReverse.lean)
  on a fixed disk, while its absolute value at the center tends
  to one. The [Cauchy derivative estimate](MandelbrotArea/RimReturnPlaneMotionPowerSlope.lean)
  applied to the $n$th power gains a factor of $1/n$ for the
  logarithmic derivative, giving the stated rate test.

These results constrain a possible counterexample. They still allow
a constant neutral phase derivative together with a flat visit ratio,
and they assume the strong revisits exist.

## Rigidity at every strong revisit

[`revisit_flat` and `revisit_coverage`](MandelbrotArea/RimReturnPlaneMotionDivide.lean)
remove the phase expansion assumption from the next section.
Write $P_h(a)=f_a^h(a)$, $u=P_k(c)$, $q=j-i$, and let $d_k$ be the distance
from $c$ to the nearest center of period at most $k+1$.
Suppose `InfiniteReturns c` holds. Consider a family, along an
ultrafilter, with fixed $B,T\ge1$ and $\eta>0$ such that

* $|u|^2\le B|x-c|$ for every $x$ with $f_c^h(x)=0$, $0\le h\le k$,
* $i<j\le k$, $|P_i(c)|,|P_j(c)|\le T|u|$, $|(f_c^{i+1})'(c)|\ge\eta$,
* $|P_i(c)-P_j(c)|/|u|\to0$.

The prime here denotes differentiation in the dynamical plane.
If `Ample c` fails, then locally uniformly on $|z|<1$,

$$
\frac{P_j(c+d_kz)}{P_i(c+d_kz)}\longrightarrow 1.
$$

Hence a single point in this open disk where the ratio fails to
converge to one suffices for coverage. Two consequences give
additional tests.

* [Logarithmic velocities](MandelbrotArea/RimReturnPlaneMotionUniversal.lean)
  obey $d_k|P'_j(c)/P_j(c)-P'_i(c)/P_i(c)|\to0$, with primes
  now denoting parameter derivatives.
* [Nearest centers](MandelbrotArea/RimReturnPlaneMotionGain.lean)
  obey $d_n\ge\alpha d_j$ eventually, simultaneously for every
  $n\le k+m(k+1-i)$, for any fixed positive $\alpha<1$ and
  integer $m\ge0$. In particular $d_n/d_j\to1$ uniformly for
  $j\le n\le k+m(k+1-i)$. The proof [ends the original prefix
  at the second visit](MandelbrotArea/RimReturnPlaneMotionEnd.lean),
  where the shield constant can be replaced by $T^2B$.

### Finding a common parameter disk

The main quantifier in [`Approach`](MandelbrotArea/RimReturnPlaneMotionPair.lean)
is a positive disk fraction chosen **before** the desired accuracy.
The number of return passes and upper bounds on derivatives can
depend on the accuracy.

1. [A first crossing](MandelbrotArea/RimReturnPlaneMotionFirst.lean)
   of a small annulus gives a point of large derivative by the mean
   value theorem. The earlier images of the starting disk stay
   bounded. [Uniform inverse continuation around the annulus](MandelbrotArea/RimReturnPlaneMotionBand.lean)
   and [the landing estimate](MandelbrotArea/RimReturnPlaneMotionBounded.lean)
   give a preimage of zero arbitrarily close to $P_i$ in units of
   $|u|$, with bounded derivative and depth $mq$ for a fixed $m$.
   [The next position is close too](MandelbrotArea/RimReturnPlaneMotionDouble.lean).
2. If $mq\le k$ eventually for **every** fixed $m$,
   [the original disk suffices](MandelbrotArea/RimReturnPlaneMotionShort.lean)
   to move the second position. Otherwise $k<mq$ eventually for
   some fixed $m$. Thus $i$ is an interior time, and the local visit
   count provides [an empty annulus](MandelbrotArea/RimReturnPlaneMotionQuiet.lean)
   about $P_i/u$ of any prescribed relative width.
   [A uniform gap persists](MandelbrotArea/RimReturnPlaneMotionClear.lean)
   for every fixed number of further lags.
3. [Upper and lower derivative bounds](MandelbrotArea/RimReturnPlaneMotionPhase.lean)
   in a small phase disk control the derivative remaining after
   [the first exit](MandelbrotArea/RimReturnPlaneMotionBreak.lean).
   By [compactness](MandelbrotArea/RimReturnPlaneMotionCommon.lean)
   one small ball of exit points works at every accuracy.
   Take one precritical exit there and move it on a fixed parameter
   disk. [Redirect all the segments](MandelbrotArea/RimReturnPlaneMotionReplace.lean)
   to that representative by univalent inverse branches. At each
   intermediate step the branch omits $P_i$, since its forward
   image stays in the inner disk. [Koebe's quarter theorem](MandelbrotArea/RimReturnPlaneMotionDisplace.lean)
   bounds the resulting distances to $P_i$ by twice their original
   values, independently of how many steps are involved.
4. Under failure of coverage, a moving preimage with controlled
   location and derivative [avoids the earlier critical orbit](MandelbrotArea/RimReturnPlaneMotionLongFree.lean)
   on any prescribed smaller disk. A meeting would produce a
   [bounded distance times multiplier derivative](MandelbrotArea/RimReturnPlaneMotionLongPrice.lean)
   at a late center. [Induction](MandelbrotArea/RimReturnPlaneMotionRepeat.lean)
   now continues the entire chain on half the representative's
   parameter disk. [Closeness at the base point](MandelbrotArea/RimReturnPlaneMotionNear.lean)
   propagates to both positions on a common smaller disk.
   The [identity principle](MandelbrotArea/RimReturnPlaneMotionThrough.lean)
   then gives the result on the full normalized disk.

The conclusion includes neutral returns. It still permits the ratio
to tend to one, with nearly unchanged nearest-center distances.
There is also no proof here that every infinitely renormalizable
parameter admits these strong close revisits.

## Coverage from motion at expanding revisits

Take the [shielded strong revisits](#moving-preimages-at-expanding-returns)
below along an ultrafilter, with fixed $B,T,\eta$ and $\epsilon\to0$.
Suppose the phase derivative at the first visit satisfies
$|(f_c^{j-i})'(P_i(c))|\ge1+2\delta$ eventually for some fixed $\delta>0$.
Here $P_i(c)=f_c^i(c)$ and $d_k$ is the distance to the nearest center
of period at most $k+1$. The [parameter ratio](MandelbrotArea/RimReturnPlaneMotionChart.lean) is

$$
Q(z)=\frac{P_j(c+d_k z)}{P_i(c+d_k z)},\qquad |z|<1.
$$

[`expanding_flat` and `expanding_coverage`](MandelbrotArea/RimReturnPlaneMotionFlat.lean)
prove that failure of `Ample c` forces $Q\to1$ locally uniformly on
this entire open disk. **One** fixed point of the disk at which this
convergence fails suffices for coverage. In particular,
[`velocity_coverage`](MandelbrotArea/RimReturnPlaneMotionVelocity.lean)
applies if, for some $\beta>0$ and all sufficiently close revisits
along the filter,

$$
d_k\left|\frac{P'_j(c)}{P_j(c)}-\frac{P'_i(c)}{P_i(c)}\right|\ge\beta,
$$

where the primes here are parameter derivatives. The criterion using
$Q$ also detects higher order motion. There is no empty region,
visit count or transversality hypothesis in the implication from
failure of coverage to $Q\to1$.

### Why the orbit meets a moving preimage

1. [Normality on compact subdisks](MandelbrotArea/RimReturnPlaneMotionLimit.lean)
   gives an analytic limit. If it differs from one anywhere,
   isolated zeros and compactness give [arbitrarily small circles](MandelbrotArea/RimReturnPlaneMotionAround.lean)
   on which $|Q-1|\ge\theta>0$ eventually.
2. Put $q=j-i$ and $F_a(z)=f_a^q(P_i(a)z)/P_i(a)$. Choose a phase
   radius $r$ so that each $F_a$ [expands distances](MandelbrotArea/RimReturnPlaneMotionWorking.lean)
   by at least $L=1+\delta$ on the disk of radius $2r$ about 1,
   with $|F_a(1)-1|<(L-1)r$. Take the [moving preimage](MandelbrotArea/RimReturnPlaneMotionMoving.lean)
   $Y(a)$ of depth $mq$ with $|Y(a)/P_i(a)-1|\le r/4$.
   Only now choose a circle as in step 1 small enough for both estimates.
3. Write $Z_s(a)=F_a^s(1)$. Choose $n$ with $L^n\theta>2r$.
   [At the base parameter](MandelbrotArea/RimReturnPlaneMotionShadow.lean)
   all $Z_s$ through $n+1$ eventually stay within $r/4$ of 1.
   Take the closed set inside the parameter circle on which
   $|Z_s-1|\le r$ through $n+1$. Consecutive displacements grow
   by at least $L$, so this set misses the outer circle.
   [At its frontier](MandelbrotArea/RimReturnPlaneMotionExit.lean)
   only the last sample can first reach distance $r$.
4. The final sample and the normalized target are at distance at
   least $3r/4$ on that frontier and at most $r/2$ at $c$.
   [The maximum modulus principle](MandelbrotArea/RimReturnPlaneMotionIntercept.lean)
   applied to the reciprocal difference forces a meeting.

### From a meeting to coverage

[Parameter stability](MandelbrotArea/RimReturnPlaneMotionTube.lean)
gives a disk of radius proportional to the chosen parameter radius
around the meeting. The proportion can be exponentially small in
$n$, which is already fixed. On this disk the final sample is bounded.
[Cauchy estimates](MandelbrotArea/RimReturnPlaneMotionStable.lean)
control the derivative of the difference. The derivative of the moving
unit $P_i$ cancels at the meeting. The expanding prefix has no critical
hit, and a holomorphic preimage cannot hit zero early by
[`Pull.simple_root`](MandelbrotArea/PullRegular.lean).
Thus the [period is exact](MandelbrotArea/RimReturnPlaneMotionMeeting.lean),
and [`affordable`](MandelbrotArea/RimReturnPlaneMotionAffordable.lean)
bounds the product of the distance to $c$ and the norm of the multiplier
derivative, independently of the original return time.
The [second visit tends to infinity](MandelbrotArea/RimReturnPlaneMotionLate.lean)
by nonrepetition. These centers contradict
[`late_center`](MandelbrotArea/RescaleCrossingGrowth.lean) if coverage
fails. See [`circle_coverage`](MandelbrotArea/RimReturnPlaneMotionCircle.lean)
for the order of the quantifiers.

The [more general proof](#rigidity-at-every-strong-revisit)
also handles neutral returns. Existence of suitable strong revisits
and the case where the ratio converges to one remain open.

## Moving preimages at expanding returns

Write $P_i(c)=f_c^i(c)$, $f_c(z)=z^2+c$, $u=P_k(c)$ and let
$d_k$ denote the distance from $c$ to the nearest center of period
at most $k+1$. Assume `InfiniteReturns c`. A shielded strong revisit
here means

* $|u|^2\le B|z-c|$ whenever $f_c^h(z)=0$ and $h\le k$,
* $i<j\le k$, $|P_i|,|P_j|\le T|u|$, $|P_j-P_i|\le\epsilon|u|$,
* $|(f_c^{i+1})'(c)|\ge\eta$ with the derivative in the dynamical variable.

Fix $B,T\ge1$ and $\eta>0$ and put $q=j-i$. No hypothesis on parameter
derivatives, visit counts or the limiting geometry is needed below.

### A bound on the drop in distance to centers

For every fixed $m$ there is $b>0$ such that, for every such revisit
with $\epsilon$ small enough,
$$
 d_{k+m(k+1-i)}\ \ge\ b\,d_k .
$$
This [parameter estimate](MandelbrotArea/RimReturnPlaneMotionWindow.lean)
also works through fixed multiples of $k+1$ if $k+1-i$ is at least a
fixed fraction of $k+1$. The constant may depend on the multiple.
If $P_j(a)/P_i(a)$ stays uniformly close enough to one on
$B(c,d_k)$, [any prescribed smaller concentric disk](MandelbrotArea/RimReturnPlaneMotionIterate.lean)
stays free of centers through $k+mq$ in the orbit index.

For the proof, a center with new index $n$ in the next interval
would make $P_j(a)$ a preimage of zero of depth $n-j$.
The index $n-j+i$ is still in the cleared range. Continue the
preimage as $Z$ on that disk. Then $P_i$ and $P_i-Z$ are everywhere
nonzero and distinct. A [relative distance bound](MandelbrotArea/RimReturnPlaneMotionDistance.lean)
at $c$ gives [separation after moving](MandelbrotArea/RimReturnPlaneMotionVisible.lean)
by the two omitted values of their quotient. But
[normality](MandelbrotArea/RimReturnPlaneMotionRatio.lean) and
[Schwarz's lemma](MandelbrotArea/RimReturnPlaneMotionShift.lean) keep
the marked visits close on a uniform fraction. Repeat this argument
[one lag at a time](MandelbrotArea/RimReturnPlaneMotionPreserve.lean)
and use the [spacing estimate](MandelbrotArea/RimReturnPlaneDuoSpacing.lean).

### A single moving target

Take a family along an ultrafilter with $\epsilon\to0$ and suppose
$$
 |(f_c^q)'(P_i(c))|\ge 1+2\delta,\qquad \delta>0
$$
eventually. [Revisit.moving_landing](MandelbrotArea/RimReturnPlaneMotionMoving.lean)
proves the following for every fixed $0<\theta\le1$.
There are an integer $m>0$ and constants $b,C>0$ such that eventually
there is a function $Y$ holomorphic on $B(c,2bd_k)$ with
$f_a^{mq}(Y(a))=0$ there, and on $\overline B(c,bd_k)$,
$$
 \left|\frac{Y(a)}{P_i(a)}-1\right|\le\theta,\qquad
 |(f_a^{mq})'(Y(a))|\le C .
$$
The constants can depend on $\theta$ and on the family. The depth is
an exact multiple of the lag. The bound is on the forward derivative
in the starting point.

1. A hole in the scaled prefix remains a [hole of fixed radius](MandelbrotArea/RimReturnPlaneMotionHole.lean)
   through $k+Mq$ for any fixed $M$, eventually depending on $M$.
   The complement of the available points is countable. Zero is
   available by shielding.
2. For a fixed scaled target $x$, consider $f_c^n(z)=ux$,
   $0<n\le k+Mq$. Seek $w$ with $f_c^n(w)=0$ and
   $$
     |w-z|\,|(f_c^n)'(z)|\le K|u|,\qquad
     |(f_c^n)'(w)|\le K|(f_c^n)'(z)|.
   $$
   At zero use $w=z$. [Moving the target](MandelbrotArea/RimReturnPlaneMotionMove.lean)
   a short distance inside a hole adjusts $K$ independently of $M$.
   By [connectedness](MandelbrotArea/RimReturnPlaneMotionPlane.lean)
   this gives a [dense open set of targets](MandelbrotArea/RimReturnPlaneMotionDense.lean)
   with one $K(x)$ valid for all fixed $M$. The order of choices matters.
3. On a [uniform disk](MandelbrotArea/RimReturnPlaneMotionBranch.lean)
   about $P_i$, the lag map expands distances by at least $1+\delta$
   after a fixed reduction of radius. Take one target from step 2
   near the limit of $P_i/u$. [Pull it back](MandelbrotArea/RimReturnPlaneMotionBack.lean)
   for $m$ lags. The two distance errors decay geometrically, apart
   from a term controlled by $\epsilon$. Choose $m$ **after** $K(x)$.
   The [landing at the base parameter](MandelbrotArea/RimReturnPlaneMotionTame.lean)
   then has any prescribed relative accuracy and uniformly bounded derivative.
4. The [comparison along its orbit](MandelbrotArea/RimReturnPlaneMotionSlow.lean)
   permits derivative transport. Use the distance estimate above
   for this fixed $m$, then [continue the preimage](MandelbrotArea/RimReturnPlaneMotionMobile.lean)
   and [retain its relative position](MandelbrotArea/RimReturnPlaneMotionRetain.lean)
   on a smaller disk.

The [intersection argument above](#coverage-from-motion-at-expanding-revisits)
requires motion in the normalized parameter disk. A moving preimage
alone gives no such guarantee.

### Varying both coordinates

Under just the strong revisit conditions, [Revisit.normal_lag](MandelbrotArea/RimReturnPlaneMotionNormal.lean)
gives fixed $b,r,C>0$ for which
$$
 \left| \frac{f_a^q(P_i(a)z)}{P_i(a)} \right| \le C
 \quad\text{when}\quad |a-c|\le b d_k,\quad |z-1|\le r
$$
for every sufficiently accurate revisit. This bound holds regardless of
the expansion factor. A [precritical target](MandelbrotArea/RimReturnPlaneMotionTarget.lean)
at depth at most $Nq$ lies within half the modulus of $P_i(c)$ of
that value. On the smaller parameter disk, [separation](MandelbrotArea/RimReturnPlaneMotionSeparation.lean)
from all preimages through $(N+1)q$ leaves a disk of starting values
whose images omit both zero and the target. The
[two omissions](MandelbrotArea/RimReturnPlaneMotionOmit.lean)
give the estimate on the product of the two disks.

## A single point of positive frequency

Use the [same disks, counts, clearance and slow trials](#coverage-from-relative-frequencies-in-two-disks)
as below. [Ordered.one_point](MandelbrotArea/RimReturnPlaneOrderedEverywhere.lean)
proves coverage if **one point** of each nontrivial compact connected
subset of $D$ with repeated visits everywhere has positive relative
frequency. The previous uncountability requirement has been removed.

Indeed, fix a point in $D$ outside both the liftable and reversible
regions. Even at such a point fixed by a limiting inverse branch,
[Ordered.no_fast](MandelbrotArea/RimReturnPlaneOrderedNoFast.lean)
proves the following. Given any outer radius $\epsilon>0$ and fixed
clearance $a>0$, there is an inner radius $0<d<\epsilon$ such that,
for every $N$, eventually **all** positive returns from the inner
disk to itself with that clearance have more than $N$ intermediate
visits in the outer disk. This holds for arbitrary starting points.
The disks have center $uo$ and radii multiplied by $|u|$.
Counting disjoint gaps gives the scarcity condition at **every** point
of the same continuum if coverage fails.

### Repeating the inverse

* First fix a disk for the [derivative cap](MandelbrotArea/RimReturnPlaneOrderedReturnCap.lean).
  The bounded family of normalized inverse charts has a
  [finite net](MandelbrotArea/RimReturnPlaneOrderedDurations.lean).
  Outside reversibility, charts of distinct durations are separated
  at fixed clearance. Thus some $M$ rules out charts of all durations
  $n,2n,\ldots,(M+1)n$ on this disk, uniformly in $n>0$.
* Suppose a return of length $n$ has at most $N$ intermediate visits.
  Lift on a larger disk. A small displacement of the target
  [preserves clearance and controls the count](MandelbrotArea/RimReturnPlaneOrderedConcatenation.lean)
  in a smaller disk. Start at the original target and
  [apply this inverse repeatedly](MandelbrotArea/RimReturnPlaneOrderedRepetition.lean).
  The initial radius is chosen after $M$ and before $N$.
  Each of the first $M+1$ steps uses the same original estimate.
  The clearance stays at least $a/2$ and the joined count is at most
  $(M+1)(N+1)$.
* Apply the [cap to the joined segments](MandelbrotArea/RimReturnPlaneOrderedCapped.lean).
  Their [charts](MandelbrotArea/RimReturnPlaneOrderedPowers.lean)
  have clearance $a/4$ on the original fixed disk. This contradicts
  the choice of $M$.

The proof leaves two issues. Infinite renormalizability must still
supply the trials, or a substitute for them. Repeated visits alone
have yet to give a point of positive relative frequency.

## Coverage from relative frequencies in two disks

Let $f(z)=z^2+c$, $P_j=f^j(c)$ and $u=P_k$. Fix an ultrafilter
with arbitrarily accurate [slow trials](MandelbrotArea/RimReturnPlaneFlightPass.lean)
and fixed constants $B,T,R,N$ as in the
[critical orbit criterion](#coverage-by-testing-only-the-critical-orbit).
Assume `InfiniteReturns c`. Let $D$ be the plane with zero and
the limiting prefix positions $P_i/u$ for $i\le k$ removed.

For $o\in D$ and $a>0$, consider any segment $P_j,\ldots,P_{j+n}$
satisfying $|P_i|\ge a|u|$ for $j\le i<j+n$. Write $h(d)$ for the
number of terms in the **whole** segment in $\overline B(uo,d|u|)$.
The segment and its length can depend on $k$. Use the following two
conditions at $o$.

* **Repeated visits.** For every $d>0$ some $a>0$ works for arbitrarily
  large counts. For every $M$, eventually some such segment has $h(d)>M$.
* **Positive relative frequency.** There are $e,a>0$ such that for every
  $0<d<e$ some integer $M$ works frequently. Some such segment has
  $h(e)<M(h(d)-1)$. The clearance $a$ and outer radius $e$ are fixed
  before the inner radius $d$. The subtraction requires two visits,
  and prevents a single visit from passing the test.

[Ordered.position_coverage](MandelbrotArea/RimReturnPlaneOrderedPositions.lean)
proves `Ample c` if every nontrivial compact connected subset of $D$
with repeated visits at all its points has **uncountably many points
of positive relative frequency**. These two conditions use only critical
orbit positions. The original slow trials still involve parameter
derivatives. Neither the existence of the trials nor the frequency
condition follows here from infinite renormalizability.

### Whole disks and scarcity

[Ordered.constrained](MandelbrotArea/RimReturnPlaneOrderedFrequency.lean)
gives two simultaneous restrictions if coverage fails. There is one
nontrivial compact connected set of failures in $D$ with repeated visits
at every point. For each $o$ in this set, both disks below are centered
at $uo$.

1. For every sufficiently small $d>0$ and every fixed $M$, eventually
   **every** starting point of the closed disk of radius $d|u|$ makes
   more than $M$ positive-time visits to the open disk of radius
   $2048d|u|$ before any hit of zero. This includes precritical and
   escaping starting points.
2. Outside a countable subset, for **every** $e,a>0$, there exists
   $0<d<e$ such that for every $M$, eventually **every** segment of
   **any** orbit with the indicated clearance satisfies
   $M\max(h(d)-1,0)\le h(e)$. Here $h$ counts visits of that orbit.
   Thus segments with many visits to the inner disk must spend a
   vanishing fraction of their visits there relative to the outer disk.
   There is no inconsistency between the two conclusions. In particular,
   the first does not give the fixed clearance in the second.

### Why the two restrictions hold

1. Call a point reversible if inverse branches of positive iterates
   on a disk of fixed scaled radius converge to the identity after
   rescaling, with a fixed preterminal clearance above the center.
   [Commutation and reflection](MandelbrotArea/RimReturnPlaneOrderedCommuting.lean)
   exclude reversibility at $x$ and $-x$ for $x\ne0$, even with
   different sequences of durations. Indeed the two forward iterates,
   applied successively at $ux$, would give opposite limits in opposite
   orders. Reversibility is [open](MandelbrotArea/RimReturnPlaneOrderedUnion.lean)
   and propagates locally across liftable points. If the remaining
   failures were totally disconnected, the union of those two open
   regions would be dense and connected. Reflection would eliminate
   reversibility, reducing to the earlier lifting criterion. This gives
   a [continuum](MandelbrotArea/RimReturnPlaneOrderedUniversal.lean)
   outside both open regions.
2. In a failed lift, [move the mark](MandelbrotArea/RimReturnPlaneOrderedOffset.lean)
   in each inverse chart to lie over a common auxiliary point in the
   inner disk. Disk automorphisms retain [at least $1/256$](MandelbrotArea/RimReturnPlaneOrderedDisplaced.lean)
   of the cost. An overlap at a moved mark would give a
   [forward visit](MandelbrotArea/RimReturnPlaneOrderedFuture.lean)
   of this one auxiliary point before zero. Boundedly many visits
   would give a [packing bound](MandelbrotArea/RimReturnPlaneOrderedAccount.lean)
   and [preserve enough width](MandelbrotArea/RimReturnPlaneOrderedCarry.lean)
   to [lift](MandelbrotArea/RimReturnPlaneOrderedTestPoint.lean).
   This proves the [whole disk assertion](MandelbrotArea/RimReturnPlaneOrderedWholeDisk.lean).
3. A disk meeting the postcritical orbit contains a precritical point,
   by recurrence and approximation at $c$. Take its
   [last visit](MandelbrotArea/RimReturnPlaneOrderedLastRoot.lean)
   to the enlarged disk before zero. A return between points very
   near $uo$ with boundedly many earlier visits at a fixed outer scale
   lifts on that scale. If the derivative were at least $10^4$, the
   inverse would [move the last visit](MandelbrotArea/RimReturnPlaneOrderedMoveLast.lean)
   to the inner disk. Distortion on every suffix controls the count
   before the landing. Afterward the count stops. This contradicts
   the first restriction and yields a [derivative cap](MandelbrotArea/RimReturnPlaneOrderedReturnCap.lean).
   The inner radius is independent of the fixed bound on earlier visits.
4. Outside the reversible region, [separation](MandelbrotArea/RimReturnPlaneOrderedLocalSeparate.lean)
   applies locally to the bounded inverse charts. Fixed points of
   their limits are locally finite at fixed clearance and chart size,
   hence [countable](MandelbrotArea/RimReturnPlaneOrderedAnchors.lean)
   over a sequence of scales decreasing to zero. Elsewhere a sufficiently
   close return requires [arbitrarily many intervening visits](MandelbrotArea/RimReturnPlaneOrderedNoEarly.lean).
   [Counting disjoint gaps](MandelbrotArea/RimReturnPlaneOrderedCountBetween.lean)
   proves the [second restriction](MandelbrotArea/RimReturnPlaneOrderedScarcity.lean).

## Coverage by testing only the critical orbit

Fix $f(z)=z^2+c$, $P_j=f^j(c)$, $D_j=(f^j)'(c)$ and $u=P_k$.
Assume `InfiniteReturns c` and arbitrarily accurate
[trials](MandelbrotArea/RimReturnPlaneFlightPass.lean) along one
ultrafilter, with fixed $B,T,R,N$. These require shielding and
$|u|\to0$, a collision in a bounded disk with at most $N$ visits
through the second index, and the slow relative velocity test in
[the earlier criterion](#coverage-from-local-visit-counts-and-inverse-returns).
There is no time margin or designated strong visit. Let $D$ exclude
zero and the limiting positions $P_j/u$ for $j\le k$.

[Ordered.critical_coverage](MandelbrotArea/RimReturnPlaneOrderedCritical.lean)
proves `Ample c` under the following additional test on **just the
critical orbit**. In each nondegenerate compact connected subset of
$D$, find one $x$ and $d>0$ with this property. For every $a>0$,
there are $\varepsilon>0$ and $L\in\mathbb N$ such that frequently
there are **no** indices $i,j$ satisfying all of
$$
\begin{gathered}
 i+L(k+1)<j,\qquad P_i,P_j\in\overline B(ux,d|u|),\\
 |P_i-P_j|<\varepsilon|u|,\qquad |D_i-D_j|<\varepsilon|D_i|,\\
 |P_\ell|\ge a|u|\qquad (i\le\ell<j).
\end{gathered}
$$
The derivative comparison includes the complex argument. Since
$D_i\ne0$ it says $|(f^{j-i})'(P_i)-1|<\varepsilon$.
The exclusion only concerns arbitrarily long gaps inside a single
excursion away from zero. Whether the test and the trials follow
from infinite renormalizability remains open.

### Proof of the reduction

1. [A lower bound using only earlier visits](MandelbrotArea/RimReturnPlaneOrderedPrefix.lean)
   applies to any shielded prefix. If $|P_i/u|\le T$ and at most
   $J$ visits through $i$ lie within $R$ of $P_i/u$, then on a smaller
   fixed disk all visits through $k$ have $|D_{\ell+1}|\ge\eta>0$
   and their number is bounded. Induct on $J$. A much closer earlier
   visit reduces $J$ on a smaller disk about that visit. In its absence,
   the first-visit estimate applies directly. This works even at $i=k$.
   [Selecting a focus](MandelbrotArea/RimReturnPlaneOrderedFocus.lean)
   and [the barrier argument](MandelbrotArea/RimReturnPlaneOrderedBarrier.lean)
   now give the [inverse test](MandelbrotArea/RimReturnPlaneOrderedUnrestrictedTime.lean)
   and [derivative band criterion](MandelbrotArea/RimReturnPlaneOrderedTrials.lean)
   for ordinary trials.
2. If coverage fails, the band argument gives a failed inverse on
   $B(y,r)$ with arbitrarily many selected suffixes. Each has an
   inverse $g$ on $B(y,250r)$ and $1/4<|g'(y)|<24$. Here $r$ is a
   physical radius that may be arbitrarily small. Start with the
   longest selected suffix and [extend one step at a time](MandelbrotArea/RimReturnPlaneOrderedContact.lean)
   on $B(y,r)$. If the image misses $c$, an analytic square root gives
   the next step. Some last inverse $G$ of length $m$ must therefore
   attain $c$. Its argument is exactly $P_m\in B(y,r)$.
3. By [uniqueness](MandelbrotArea/RimReturnPlaneOrderedCommon.lean)
   each selected inverse of length $q$ sends **this same** $P_m$
   to $P_{m-q}$. Distortion in [both directions](MandelbrotArea/RimReturnPlaneOrderedTransfer.lean)
   gives $|D_m|/8<|D_{m-q}|<48|D_m|$. Moving the target to $P_m$
   costs at most a factor two in clearance, simultaneously along each
   suffix. [Distinct times](MandelbrotArea/RimReturnPlaneOrderedActual.lean)
   stay distinct. Thus the [large counts](MandelbrotArea/RimReturnPlaneOrderedExcursions.lean)
   occur on one excursion of the critical orbit.
4. At a clear point, [the count in each translated block](MandelbrotArea/RimReturnPlaneOrderedBlocks.lean)
   of $k+1$ steps in a smaller disk is bounded independently of the
   block's starting time. The prefix omits a larger disk and shielding
   excludes near identity there for all durations at most $k$.
   Select a large sublist, first by the
   [complex ratio](MandelbrotArea/RimReturnPlaneOrderedNarrow.lean)
   $D_i/D_m$, then by [position](MandelbrotArea/RimReturnPlaneOrderedRetrace.lean)
   $P_i/u$. The [block bound](MandelbrotArea/RimReturnPlaneOrderedSpan.lean)
   forces the required gap. The clearance is fixed before the accuracy
   and the number of blocks.

## Coverage from visits in a derivative band

Write $f(z)=z^2+c$, $P_i=f^i(c)$ and $u=P_k$. Assume
`InfiniteReturns c` and arbitrarily fine [interior trials](MandelbrotArea/RimReturnPlaneFlightPass.lean)
along a fixed ultrafilter. Let $D$ exclude zero and the limiting
positions $P_j/u$ for $j\le k$.

[Ordered.coverage](MandelbrotArea/RimReturnPlaneOrderedCoverage.lean)
proves the coverage inequality under this test. In each nondegenerate
compact connected $S\subset D$, find one $x\in S$ and $d>0$ for which
the following holds. For every $a>0$ there is a fixed $N$ such that
frequently every orbit segment with
$$z,\ y=f^n(z)\in\overline B(ux,|u|d),\qquad
 |f^j(z)|\ge a|u|\quad(0\le j<n)$$
has at most $N$ indices $0<i<n$ satisfying both
$$
  |f^i(z)-y|<|u|d,\qquad
  1/24<|(f^{n-i})'(f^i(z))|<4 .
$$
The other visits and the total time are unrestricted.
The proof needs no inverse assumption in this test. The trials and
the bounded counts both remain to be proved or eliminated.

### Packing with only past visits

For any shielded family along an ultrafilter,
[Ordered.countable](MandelbrotArea/RimReturnPlaneOrderedUniform.lean)
gives a countable exceptional set. At every other $o$, for fixed
$a>0$ and $N$, there is an $r>0$ such that eventually the following
holds with $R=|u|r$. Let $n>0$, $y=f^n(z)\in\overline B(uo,R)$
and require the same clearance $a$ as above. Take the times
$i<n$ with $P_i\in B(y,1024R)$. Join two of them if their positive
difference $q$ has $f^{n-q}(z)\in B(y,1024R)$. If every nonempty
induced subgraph has a vertex of degree at most $N$, the inverse
sending $y$ to $z$ extends to $B(y,250R)$.

This allows any forward orbit after $y$. At most $N$ visits to
$B(y,1024R)$ strictly between the endpoints [suffice](MandelbrotArea/RimReturnPlaneOrderedFirst.lean).
No trial or collision hypothesis enters the countable exception theorem.
With strong revisits, one $r$ works at each $o\in D$ independently of
$a,N$. The threshold index may still depend on both.

The new [packing estimate](MandelbrotArea/RimReturnPlaneOrderedPacking.lean)
uses disks $G_i$ with $G_i(v_i)=c$. For $i<j$ only the omission of
$G_j(0)$ by $G_i$ is required. Delete the marks in **decreasing**
index order. Each remaining disk still lifts to the current projection,
so each deletion charges its squared rim distance to the derivative.
The projection starts on a bounded region omitting two preimages of
zero. One lies arbitrarily close to $c$ in units of $|u|^2$ and the
other provides a reference distance comparable to $|u|^2$. The image
of any fixed inner disk under the original projection then stays
closer to $c$ than all the marks. This puts an arbitrarily small bound
on the total cost. Coloring the graph gives the inverse theorem.

### What failure would require

Start at an endpoint of a failed inverse over a disk of radius $R$.
Choose the last $N$ earlier visits to $B(y,1024R)$. Each remaining
segment lifts over $B(y,250R)$. If there are too few visits, the
whole path lifts. If one of the selected derivatives is at least $4$,
its inverse sends $B(y,R)$ into a disk of radius $R/2$ at the visit.
The [shorter prefix](MandelbrotArea/RimReturnPlaneOrderedDescent.lean)
must fail at that radius. This process terminates, with total movement
bounded by $2048R$. At termination every selected derivative is below
$4$. Its [lower bound](MandelbrotArea/RimReturnPlaneOrderedBand.lean)
comes from Koebe's quarter theorem. A derivative at most $1/24$ would
produce a strictly trapped disk and hence an attracting cycle.

If coverage fails, [one compact connected set](MandelbrotArea/RimReturnPlaneOrderedSimultaneous.lean)
of positive diameter in $D$ must have these witnesses at every scale.
For each $d>0$, one $a>0$ works for all $N$ and eventually all points
of the set simultaneously. The final lift disks can be arbitrarily
small relative to $|u|d$.

## Inverse branches and connected sets of failures

Fix a family of [interior trials](MandelbrotArea/RimReturnPlaneFlightPass.lean)
at arbitrarily small tolerances along one ultrafilter. Use $f(z)=z^2+c$,
$u=P_k=f^k(c)$ and the clear set $D$ from the preceding argument.

Call $o\in D$ liftable if there exists $d>0$ such that for every $a>0$
the following holds eventually. Whenever $n>0$ and
$$
 z,\ y=f^n(z)\ \in \overline B(uo,|u|d),
 \qquad |f^j(z)|\ge a |u| \quad(0\le j<n),
$$
there is a holomorphic right inverse of $f^n$ on $B(y,|u|d)$ taking
$y$ to $z$. The same $d$ must work for all clearances $a$ and all $n$.
The index threshold may depend on $a$. Write $F$ for the
[set of failures](MandelbrotArea/RimReturnPlaneContinuationLaw.lean)
within $D$.

**Coverage theorem.** [Continuation.coverage](MandelbrotArea/RimReturnPlaneContinuationCoverage.lean)
proves the coverage inequality if $F$ is totally disconnected. This
allows uncountably many failures and imposes no separate condition
near the accumulating excluded positions or at infinity. The new
criterion still requires the trials and control of $F$. It does
not establish either for general infinitely renormalizable parameters.

### Why arbitrarily long return times are allowed

1. Consider inverses of a sequence of positive iterates. Suppose that
   rescaling by $u$ gives the identity in the limit on a disk, and
   that the orbit over its center has fixed clearance. Moving a
   short distance costs at most a factor of two in clearance, by
   distortion on every suffix. At a liftable point the branches admit
   a common extension. [Analytic uniqueness](MandelbrotArea/RimReturnPlaneContinuationSpread.lean)
   and compactness give the identity on a larger disk. Thus the
   existence of this germ is [locally constant](MandelbrotArea/RimReturnPlaneContinuationTransfer.lean)
   on the liftable set.
2. The complement of $D$ is countable. If $F$ is totally disconnected,
   the liftable set is [open, dense and connected](MandelbrotArea/RimReturnPlaneContinuationExcept.lean).
   An identity germ anywhere would give one for the same durations
   at both $x$ and $-x$ for some nonzero $x$. The corresponding
   [forward iterates](MandelbrotArea/RimReturnPlaneContinuationOpposite.lean)
   would have to tend to these two distinct limits. But $f^n$ is even.
3. If two bounded inverse charts with clearance and different durations
   approach each other, the [difference of their durations](MandelbrotArea/RimReturnPlaneContinuationDifference.lean)
   gives just such an identity germ. This proves
   [uniform separation](MandelbrotArea/RimReturnPlaneContinuationSeparate.lean).
   Compactness and the analytic identity theorem now give only
   [finitely many fixed contacts](MandelbrotArea/RimReturnPlaneContinuationFinite.lean)
   in a smaller disk.
4. A regularity frontier required by failure of coverage cannot lie
   wholly outside the liftable set. Near a liftable frontier point,
   the preceding return argument forces lifts with forward derivative
   below $10^{20}$. Every nearby frontier point is a fixed contact.
   This [contradicts the interval of radii](MandelbrotArea/RimReturnPlaneContinuationBarrier.lean)
   that the frontier must meet.

### A simultaneous obstruction at every scale

With the same trials, if coverage fails,
[Continuation.obstruction](MandelbrotArea/RimReturnPlaneContinuationSimultaneous.lean)
gives a **single nondegenerate compact connected set** $S\subset D$.
For every $d>0$ there is an $a>0$ such that for every $\varepsilon>0$
eventually **every** $o\in S$ admits a return as above with no
inverse of the stated size, and with the following restriction.
The witnesses $z,n$ may vary with $o$.

Form the graph of matching differences from the preceding section
using radius $|u|d$. Its vertices are the $i<n$ with
$P_i\in B(y,1024|u|d)$. A positive lag $q$ is matched if
$f^{n-q}(z)$ or $f^q(y)$ lies in the same ball.
[Probability weights](MandelbrotArea/RimReturnPlaneContinuationWeight.lean)
can be assigned to the vertices so that every independent set
has mass less than $\varepsilon$.

This also restricts samples unrelated to the critical orbit.
For any $J\subset\{0,\ldots,m-1\}$ with no matched positive
difference, [Continuation.density](MandelbrotArea/RimReturnPlaneContinuationDensity.lean)
proves $|J|\le(n+m)\varepsilon$. Indeed, for each $t$ the vertices
$i$ with $t\in i+J$ are independent. Summing their masses over
$t<n+m$ counts each vertex $|J|$ times. This estimate supplies
no bound on $n$ as $\varepsilon$ decreases.

## A common lag excludes the successive pattern

**Correction to the two-collision test.** The order assumed in that
test is impossible at sufficiently fine resolution. Its conditional
coverage implications are vacuous. They supply no evidence for coverage
of infinitely renormalizable parameters. The earlier single-collision
tests, including the [connected boundaries](#coverage-using-connected-boundaries)
criterion, did not require this order.

There is an unconditional dynamical conclusion. Fix $B,T\ge1$ and
$\sigma>0$. Take a $B$-shielded $k$ at any `InfiniteReturns c` and
put $x_a=P_a/P_k$. For an isolated close pair $i<j\le k$ require
$|x_i|,|x_j|\le T$, $|x_i|\ge\sigma$ and $|x_l-x_i|\ge\sigma$
for $l<j$, $l\ne i$. Also require
$|x_i-x_j|\le\sigma/2$ and $|x_i-x_j|/|x_i|\le\varepsilon$.
[`Duo.common_lag`](MandelbrotArea/RimReturnPlaneDuoLag.lean)
gives a uniform $\varepsilon>0$ for which any two such pairs
$i<j$ and $n<m$ with $j\le m$ satisfy
$$
 n<j,\qquad m-n=j-i.
$$
There is no condition on the limiting set, the parameter derivatives
or coverage in this theorem.

Here is why the first pair forces the timing of the second. Its
terminal derivative $E_j$ is bounded below by `Exchange.floors`.
The Koebe quarter theorem puts a disk of radius proportional to
$|P_k|$ around $P_j$ in the image of a small source disk. The
point $P_i$ has a preimage in that source disk. For **every** later
$a$ with $j\le a\le k$ and $|x_a|\le T$,
[`Duo.follows`](MandelbrotArea/RimReturnPlaneDuoShadow.lean)
bounds $|x_{a-j+i}-x_a|$ by less than $\sigma/2$. If $n\ge j$,
taking $a=n$ contradicts the isolation of $n$. Taking $a=m$,
isolation forces $m-j+i=n$.

[`Duo.impossible`, `no_two` and `no_pattern`](MandelbrotArea/RimReturnPlaneDuoImpossible.lean)
extend the exclusion to the bounded clusters and the two isolated
punctures. Since `Marked.reduce` supplies the counts for the marked
version, that criterion has the same problem. A viable approach
using multiple collisions must handle the shared lag.

## Coverage from two successive collisions

**Superseded.** [The common-lag theorem](#a-common-lag-excludes-the-successive-pattern)
rules out the hypotheses below. This section records the analytic
argument and its limitation.

The theorems in `FlightPressure.Chart.Plane.Exchange.Duration.Duo`
remove **all parameter derivative conditions** when a second, suitably
ordered collision is available. The proof uses a linear combination
of two differences to cancel the unknown parameter velocity.

### An order test at two isolated punctures

Let `InfiniteReturns c` hold. Use a sequence or family of indices $k$
and one ultrafilter along which $u=P_k$ tends to zero. Use the [sets
$P,D,Z$](#coverage-using-connected-boundaries) from the previous section,
and write $x_j=P_j/u$. Choose $B\ge1$, $R>0$ and two points $x,y$ with
$$
  P\cap\overline B(x,R)=\{x\},\qquad P\cap\overline B(y,R)=\{y\}.
$$
Assume that on a set in the ultrafilter the times are $B$-shielded
and that among $x_0,\ldots,x_k$ the following happens.

1. There are at least two visits to $\overline B(x,R)$ before the
   first visit to $\overline B(y,R)$.
2. There are at least two visits to $\overline B(y,R)$.

Then [`pattern_disconnected` and `pattern_shells`](MandelbrotArea/RimReturnPlaneDuoPattern.lean)
give `Ample c` under either of the [two geometric tests](#two-sufficient-tests).
There is no upper count, derivative floor, time margin, prescribed
speed of collision or parameter velocity assumption. Visits to the
first disk may continue after visits to the second disk have started.

To see how this works, every compact subset of $D$ eventually misses
all posts through $k$. The indicated visits must therefore converge
to their respective centers, uniformly over all the visiting times.
[`isolated_count`](MandelbrotArea/RimReturnPlaneDuoIsolated.lean)
proves that a smaller fixed disk about each isolated point has a
uniform count and a positive lower bound on $E_j$ at every visit.
For the [first visit](MandelbrotArea/RimReturnPlaneDuoFloor.lean),
separation from just its predecessors is enough. Weakness would
force an earlier close visit. In the first half of the time window
one can now apply the interior count. In the last half, any later
weak visit nearby would again force a nearby visit in the first
half, contradicting the original separation.

### A test for moving clusters

The [more general version](MandelbrotArea/RimReturnPlaneDuoCoverage.lean)
allows the centers $x,y$ to move inside a fixed bounded disk. For
each $\varepsilon>0$ take, on a set in the same ultrafilter, a
shielded $k$ with $|u|<\varepsilon$, and $i<j\le k$, $n<m\le k$
satisfying
$$
 x_i,x_j\in\overline B(x,\varepsilon),\qquad
 x_n,x_m\in\overline B(y,\varepsilon).
$$
For fixed $R>0$, all visits to $\overline B(y,R)$ through $m$
must occur at times $\ge j$. Bound the combined visit count in
$\overline B(x,R)$ through $j$ and $\overline B(y,R)$ through $m$.
Alternatively use the two strong interior representatives in
`Marked`. The same coverage conclusions follow. The earlier test
using gaps in distance projections also works with this count.

### Why two pairs suffice

[`exclude`](MandelbrotArea/RimReturnPlaneDuoClusters.lean) shrinks
both neighborhoods together. If a visit is lost, induct on their
total count. Otherwise take the first two visits in each disk. At
a sufficiently small scale this yields isolated pairs $i<j\le n<m$,
with $x_i$ separated from zero and every other $x_l$ for $l<j$ and
$x_n$ similarly separated through $m-1$. Denote the corresponding
velocity differences by $v=V_i-V_j$ and $w=V_n-V_m$, and put
$$
 d_1=|P_i-P_j|/|P_i|,\qquad d_2=|P_n-P_m|/|P_n|.
$$
Failure of coverage implies that there are uniform $\mu,C>0$ and
$K\ge0$ such that [both estimates](MandelbrotArea/RimReturnPlaneDuoCharge.lean)
hold for all $a\in\mathbb C$.
$$
\begin{aligned}
 v=aw &\ \Longrightarrow\
 \mu\le C(\sqrt{d_1}+|a|\sqrt{d_2})+K|a|,\\
 w=av &\ \Longrightarrow\
 \mu\le C(\sqrt{d_2}+|a|\sqrt{d_1}).
\end{aligned}
$$

* The [combined transfer budget](MandelbrotArea/RimReturnPlaneDuoContrast.lean)
  has parameter coefficient zero. The window estimate bounds the
  combined field by the corresponding square-root term.
* In the disk about $x_n$ the entire earlier field is analytic,
  since every index occurring in it is less than $j\le n$. In the
  disk about $x_i$ the later field can have poles. After subtracting
  a holomorphic function, its size on the clear circle is [uniformly
  bounded](MandelbrotArea/RimReturnPlaneDuoPoles.lean) by the local
  count and derivative floor above. This gives the extra $K|a|$.
* The [two estimates are incompatible](MandelbrotArea/RimReturnPlaneDuoSeparate.lean)
  for sufficiently small $d_1,d_2$. The first forces $|v|$ to be at
  least a fixed positive fraction of $|w|$, and the second forces
  $|w|$ to exceed any prescribed multiple of $|v|$. Taking $a=0$
  rules out each zero velocity difference.

The ordering matters here. If the two intervals interleave, the
earlier field may already have a pole in the other disk.

## Remaining work

The construction is in the dynamical plane. To apply it one must produce
parameter selections on the fixed annulus, put the inner disk into an
actual attracting component and match its center and the prescribed
parameter. The source area estimates apply to the indicated orbit
encounters. It remains to show that the high distortion of the
parameter selection is confined to these encounters with the stated
pointwise cost, or give another bound for its integral.

The direct disk test leaves a different gap. At the derivative record
times, the tails are controlled at the single parameter $c$. One must
still find a uniform $s<1$ and disks reaching a zero by radius $s$,
or exclude the zero-free case by a separate dynamical argument.
