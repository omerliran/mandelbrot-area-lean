# Inverse branches before first entrances

This note tracks the recurrence approach to the [coverage inequality](Towers.md).
All statements below use the namespace
`MandelbrotArea.Periods.Ramified.Landing.FullPull`. Let
$f(z)=z^2+c$ with `InfiniteReturns c` as defined in [HighPeriods](HighPeriods.md).
Write $X_j=f^j(0)$, $P_j=f^j(c)$ and $D_j=|(f^j)'(c)|$.

## What is proved

The premise `Missing c` means the following phenomenon does **not** occur.
For some $A>0$ and $B\ge1$ there are arbitrarily small $z$ with
$$
 f^m(z)=0,\quad m>0,\quad |(f^m)'(z)|\le A,\qquad
 |z|\le B|f^i(z)|\quad(0\le i<m).
$$
[FullPull](FullPull.md) explains why this case matters to the coverage problem.

**An inverse on almost the entire disk.** Assume `Missing c`. For fixed
$\kappa>0$ and $0<r<1$, all sufficiently small $L>0$ satisfy the
following estimate simultaneously for all $i\ge0$ and $x\in\mathbb C$.
If
$$
 f^i(x)=0,\qquad \min_{0\le j<i}|f^j(x)|\ge L,\qquad
 |x-c|\ge\kappa L^2,
$$
then there is a holomorphic $G$ on $B(0,rL)$ with
$$
 f^iG(z)=z,\quad G(0)=x,\quad c\notin G(B(0,rL)).
$$
[`Missing.hidden`](MandelbrotArea/RimReturnHidden.lean)
only requires separation on the marked orbit. The other preimages of zero
and critical orbit points are allowed inside the disk.

**A consequence at all stopping times.** Fix $A\ge1$, $0<r<1$ and
$0\le\alpha<1$. For a [first wide pullback](FullPull.md) at sufficiently
small $R$, take a stop at $i<n$ over $B(0,d)$ with inverse $G_i$.
Whenever
$$
 R\le d,\qquad R\le\alpha |P_i|,\qquad |P_i|<rL,\qquad L\le AR,
$$
[`Missing.predecessor`](MandelbrotArea/RimReturnEarlier.lean)
gives $0\le j<i$ with $|f^j(G_i(0))|<L$. For example, one can take
$L=(1+\epsilon)d$ for bounded $d/R$ and fixed $\epsilon>0$.
Indeed $|G_i(0)-c|\ge R^2((1-\alpha)/(1+\alpha))^2$
by [`Stop.separated`](MandelbrotArea/FullPullDifference.lean).
An inverse omitting $c$ would coincide with $G_i$ on the common disk
by uniqueness near zero, contradicting $G_i(P_i)=c$.

## Proof of the inverse estimate

1. Set $R=L/1024$ and take univalent charts $h,g$ on the unit disk
   with $h(0)=0$, $|h|<1024R$ and $f^i g=h$. Assume the orbit of
   $g(0)$ avoids $B(0,L)$ up to depth $i$ and
   $|g(0)-c|\ge\kappa' R^2$. When $g(v)=c$ with a fixed margin
   $1-|v|\ge\eta>0$, a [point omitted by $g$](MandelbrotArea/BackwardProtected.lean)
   within $(2048R)^2$ of $c$ gives $|g(0)-c|=O(R^2)$ by distortion.
   Growth gives $|g'(0)|\ge\eta^2\kappa' R^2$.
   For $f(z)=g(0)$ the chain rule gives
   $|(f^{i+1})'(z)|\,|g'(0)|=2|z|\,|h'(0)|\le2048 R|z|$.
   This is a bounded comparable landing. Hence at sufficiently small
   scales all such encounters have $1-|v|<\eta$. See
   [`rim_slow` and `Missing.rim`](MandelbrotArea/RimReturnMargin.lean).
2. Take $\eta=\beta^2$ with $0<\beta\le1/4$.
   [`pull_rim`](MandelbrotArea/RimReturnChain.lean) follows the marked
   orbit, trimming each encountered point before lifting through the
   next square root. The last chart is trimmed as well. At all
   intermediate encounters $|g(0)-c|\ge L^2$ holds automatically.
   At the last one use the hypothesis on $x$. For any pair of charts
   each omits the other's center. In one direction this follows from
   the separation of the orbit. In the other direction the point
   omitted is critical for the higher iterate.
   [`Budget.bound`](MandelbrotArea/RimReturnPacking.lean) applies
   [two-sided packing](CuspPacking.md) to get
   $\sum(1-|v|)^2\le10^{23}\beta$. The total loss in $|h'(0)|$
   is at most $2L$ times this quantity.
3. Choose $\beta$ with $16\cdot10^{23}\beta<(1-r)^2$.
   [`covers_disk`](MandelbrotArea/RimReturnProjection.lean) proves that
   $|h'(0)|>L(1-(1-r)^2/8)$ forces $B(0,rL)\subset h(\mathbb D)$.
   Indeed omitting even one point in that disk gives the reverse
   inequality by a square root lifting and Schwarz's lemma.
   The required branch is $g\circ h^{-1}$.

The [slope estimate](MandelbrotArea/RimReturnSlopes.lean) also works
with a marked point. Suppose $f^i g(z)=dz$ with $0<d\le L$,
$|f^j(g(0))|\ge L$ for $j<i$, and $|g(0)-c|\le (T L)^2$ for fixed
$T\ge1$. Then $|g'(0)|=o(L^2)$ uniformly in depth by the same chain
rule. In particular, for fixed $A>1$ and $r<1$, if
$|v|\le r$ and $|g(v)-c|\ge(A L)^2$, then $|g(0)-c|\ge L^2$ for all
small $L$, by contraposition and the growth theorem.

## First entrances with any fixed ratio

[`Missing.factor`](MandelbrotArea/RimReturnRatio.lean) proves a uniform
divergence result. Suppose `Missing c`, and fix **any** $B>1$ and $C>0$.
Then as $L\downarrow0$,
$
 L\,|(f^m)'(x)|\ \longrightarrow\ \infty
$
uniformly over all $m\ge0$ and $x$ satisfying
$
 |x-c|\le(CL)^2,\qquad |f^m(x)|\le L,\qquad
 |f^j(x)|\ge BL\quad(0\le j<m).
$
For example, for every $q>0$ put
$k=\max\{j<q:|X_j|\le B|X_q|\}$. The maximum exists since $X_0=0$.
Apply the theorem with $L=|X_q|$, $x=f(X_k)$, $C=B$ and $m=q-k-1$.
The chain rule gives
$
 D_q/D_k=2|X_q|\,|(f^m)'(x)|\longrightarrow\infty
 \qquad (|X_q|\to0).
$
This is [`Missing.ratio`](MandelbrotArea/RimReturnRatio.lean).
The [previous quotient result](Landing.md) needed
$B=2\cdot10^{60}$ for this application.

For a proof, choose $1<D<A<B$. The
[marked inverse construction](MandelbrotArea/RimReturnEntry.lean)
gives a branch $G$ on $B(0,DL)$ with $G(f^m(x))=x$ and
$|f^j(G(0))|\ge AL$ for $j<m$.
Construct it one step at a time starting with the identity.
At each step the given orbit point lies over a coordinate of modulus
at most $1/D$. Its distance from $c$ before taking the next square root
is at least $(BL)^2$. The slope estimate above forces the central
point to have distance at least $(AL)^2$ from $c$ too.
Now `Missing.hidden` at scale $AL$ and fraction $D/A$ gives an
inverse omitting $c$. [`alignment`](MandelbrotArea/RimReturnAlign.lean)
shows it coincides with the current branch. Lift through the quadratic
map and select the sign containing the marked point. At the end,
an omitted point within $(2048 DL)^2$ of $c$ gives
$|G(0)-c|=O(L^2)$ by distortion.
Thus the derivative at zero in unit disk coordinates is $o(L^2)$.
[`slope_inside`](MandelbrotArea/RimReturnExpansion.lean) propagates
this to the marked point, proving the claim.

There is a more general derivative estimate. Choose $0<\kappa\le\beta<1<A$
and $C\ge\beta$. It suffices to have
$
  |x-c|\le (C L)^2,\qquad |f^m(x)|\le\beta L,\qquad
  |f^j(x)|\in[\kappa L,\beta L]\cup[AL,\infty)\quad(0\le j<m).
$
Again $L\,|(f^m)'(x)|\to\infty$ uniformly.
There is no bound on the number of visits to the inner interval.
[`Missing.product`](MandelbrotArea/RimReturnProduct.lean)
cuts the orbit at each such visit. The step through $y$ in the inner
interval has derivative at least $2\kappa L$ in modulus. Its image
satisfies the same starting condition, so the derivative of each
following block exceeds $1/(2\kappa L)$ for all sufficiently small $L$.

## Whole pullbacks and filled sets

The preceding inverse-orbit condition has a stronger geometric
consequence. Fix $1<A<B$, $C>0$ and $\epsilon,\kappa>0$. For all
sufficiently small $R>0$, consider **any connected** $S$ containing $c$
with some pair at distance at least $\kappa R^2$ and
$f^m(S)\subseteq\overline B(0,R)$. Write $T_i=f^i(S)$.
[`Missing.synchronized`](MandelbrotArea/RimReturnTrace.lean) gives a
single $j<m$ such that
$$
 T_j\subset\{z:AR<|z|<BR\},\qquad
 |u-v|<\epsilon R\quad(u,v\in T_j).
$$
Moreover, whenever $j\le i<m$ and $T_i$ meets $\overline B(0,CR)$,
all its points are pairwise closer than $\epsilon R$ too. The final
image $T_m$ is excluded.

This applies to a stopped inverse over the **whole open disk** of
radius $d\in[R,LR]$ for fixed $L$, using $d$ as the reference radius.
It also applies to every sufficiently small level with
$K=\operatorname{filled}(f^q,U)$ and $R=\max_{x\in K}|x|$. Indeed
$S=f(K)$ contains $c$ and a point at distance $R^2$ from $c$.
Therefore one **entire translate** $f^i(K)$, $0<i<q$, is small in
the stated annulus with the same conclusion for each later translate
meeting $\overline B(0,CR)$. See
[`Missing.stop_trace` and `Missing.level_trace`](MandelbrotArea/RimReturnLevel.lean).
These statements impose no lower bound on the moduli at earlier
intermediate times.

There is also an ordered version. Choose an arbitrary fixed integer
$N$. After further shrinking the threshold, the same $S$ has indices
$$
 m>j_0>j_1>\cdots>j_{N-1}
$$
such that $T_{j_i}$ has all pairwise distances below $\epsilon B^i R$
and lies in $A B^i R<|z|< B^{i+1}R$ for $0\le i<N$.
[`Missing.cascade` and `Cascade.times`](MandelbrotArea/RimReturnCascade.lean)
use induction on the shorter pullback ending at $T_{j_0}$ with radius
$BR$ and threshold $\kappa/B^2$. No uniformity as $N\to\infty$ is
claimed.

### Why a single marked orbit suffices

1. In the [first entrance estimate](MandelbrotArea/RimReturnSmall.lean),
   let $S$ be a connected pullback of a strictly smaller disk and let
   the marked point belong to $S$. Its branch contains $S$ by openness
   and compact containment. If **any** point of $S$ lies at distance
   $O(L^2)$ from $c$, the slope estimate gives $\operatorname{diam} S=o(L^2)$.
2. Fix $0<\beta<r<1<A$. Suppose a marked orbit ends in $B(0,rL)$,
   as does the whole connected set, and avoids
   $\beta L<|z|<A L$ at each preceding step. Use induction on the
   number of iterates. If the first preceding visit to
   $\overline B(0,\beta L)$ occurs at $i<m$, apply the induction hypothesis
   to $T_{i+1}$. It contains a point at distance at most $\beta^2 L^2$
   from $c$. The bound on its diameter puts $T_i$ in $B(0,rL)$.
   Apply step 1 to the orbit ending at $i$.
   This is [`Missing.gap`](MandelbrotArea/RimReturnGap.lean). Consequently
   every point of a wide pullback must cross each prescribed annulus
   above its target. See
   [`Missing.crosses`](MandelbrotArea/RimReturnCrossing.lean)
   and [`Missing.turn`](MandelbrotArea/RimReturnTurns.lean).
3. Mark a point, and take its last visit $j<m$ to a slightly narrower
   annulus. For $j\le i<m$, if $T_i$ meets $\overline B(0,CR)$,
   then $T_{i+1}$ meets $\overline B(c,C^2R^2)$.
   Apply step 2 to $T_{i+1}$ with the remainder of the marked orbit.
   It avoids the narrower annulus, so $T_{i+1}$ has diameter $o(R^2)$.
   Connectedness gives diameter $o(R)$ for $T_i$ through the quadratic
   map. In particular the whole $T_j$ lies in the desired annulus.
   See [`Missing.final_visits`](MandelbrotArea/RimReturnLast.lean).

## What is still needed for coverage

[`failure_cases`](MandelbrotArea/RimReturnCoverage.lean) proves that
failure of coverage implies either `Missing c` or `PersistentPairs c`.
In the latter case bounded comparable landings exist with arbitrarily
small starting point, arbitrarily long prefixes of nearly equal
continuation radii, and the [simultaneous rival-center conditions](Landing.md).
Here the comparability constant may be any fixed $B\ge1$.

* To exclude `Missing c` it would suffice to exhibit a fixed annulus
  and fixed tolerance failing the whole-translate condition on a sequence
  of levels with $R\to0$. If no such levels are available, the ordered
  condition on general wide pullbacks or a bounded derivative quotient
  can be used instead.
* A sufficient parameter-side result would exclude `PersistentPairs c`
  on the same class. The exact combinations are `coverage_of_level_gap`,
  `coverage_of_trace_gap` and `coverage_of_ratio`.

These criteria leave both exclusions open in general.
