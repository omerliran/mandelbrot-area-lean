# Inverse branches before first entrances

This note tracks the recurrence approach to the [coverage inequality](Towers.md).
The complex results use the namespace
`MandelbrotArea.Periods.Ramified.Landing.FullPull`. Let
$f(z)=z^2+c$ with `InfiniteReturns c` as defined in [HighPeriods](HighPeriods.md).
Write $X_j=f^j(0)$, $P_j=f^j(c)$ and $D_j=|(f^j)'(c)|$.

## Uniform comparable precritical landings

[`Gap.uniform`](MandelbrotArea/RimReturnGapSupply.lean) proves that there
are **absolute** $A>0$ and $B\ge1$ such that for every complex parameter
satisfying `InfiniteReturns c`, there are arbitrarily small $z$ with
$$
 f^m(z)=0,\quad m>0,\quad |(f^m)'(z)|\le A,\qquad
 |z|\le B|f^i(z)|\quad(0\le i<m).
$$
This proves `¬ Missing c`. The comparability constant $B$ here is
unspecified. The predicate `Supply` in [Landing](Landing.md) uses
the specific constant $12$. Any prescribed factor $B>1$ is now
available [below](#arbitrarily-prescribed-comparison-factor).

[`Gap.uniform_pairs` and `Gap.coverage_of_no_pairs`](MandelbrotArea/RimReturnGapPairs.lean)
reduce coverage to excluding the simultaneous parameter-space
obstructions `PersistentPairs c`. The uniform landings alone do
not prove `Ample c`.

### Derivation from a derivative record

Write $D_i=|(f^i)'(c)|$. Take $n>0$ and $A_0\ge1$ with
$D_n\le A_0 D_i$ for all $i\le n$, as in `Low c A₀ n`.
[`frequent_low`](MandelbrotArea/CubicRecord.lean) supplies arbitrarily
late such times for an absolute $A_0$.

1. **An actual obstruction.** A disk at $P_n$ with radius exceeding
   $4|c|D_n$ cannot support an inverse of $f^n$ through $c$. Otherwise
   the quarter theorem would put zero in the image.
   [`Gap.first_circle` and `Gap.obstruction`](MandelbrotArea/RimReturnGapCircle.lean)
   give $m<n$ and $d=|P_m-P_n|>0$ with two inverse charts.
   The chart $H$ of depth $n$ through $c$ is defined on $B(P_n,d)$.
   The one of depth $m$ through $P_{n-m}$ extends to a strictly larger
   disk and takes $P_m$ to $c$. Indeed, start with the excessive radius
   and pull back one step at a time. Whenever a chart contains $c$,
   diminish the radius until its preimage coordinate is on the boundary.
   Keep the last such step. Other critical values may be much closer to
   $P_n$ than $d$.

2. **Prefix disks.** In unit disk coordinates let $H(0)=c$,
   $f^n H(v)=P_n+dv$ and $\rho=|H'(0)|=d/D_n$. For every $i\le n$,
   $F_i=f^i H$ is univalent, with $|F_i'(0)|=D_i\rho$.
   For $j<n$, $F_{j+1}$ omits $c$ because $F_j$ omits $0$, so
   $D_{j+1}\rho\le4|P_j|^2$. See
   [`Gap.prefix_width`](MandelbrotArea/RimReturnGapChart.lean).
   Apply the [no-attractor disk bound](MandelbrotArea/DiskSegment.lean)
   to the inverse $F_m$ of $f^{n-m}$ over $B(P_n,d)$, with
   $|P_m-P_n|=d$. This gives $D_m\le8D_n$ by
   [`Gap.slope_compare`](MandelbrotArea/RimReturnGapNeutral.lean).
   The reverse inequality $D_n\le A_0 D_m$ is part of the record condition.

3. **Control of all earlier returns.** Put $k=n-m-1$. For $j<k$,
   suppose $8|P_j|^2<\rho$. Then $P_{j+1}$ lies in $H(B(0,1/2))$
   by the quarter theorem. Comparing $F_m'$ and $H'$ there gives
   $|(f^m)'(P_{j+1})|\le256D_m$. Thus
   $$
   D_n\le A_0 D_{j+1+m}
      \le256 A_0 D_m D_{j+1}\le2048 A_0 D_n D_{j+1}.
   $$
   Combine this with step 2. In either case
   $\rho\le8192 A_0 |P_j|^2$ for **every** $j<k$.
   These are [`Gap.copy`, `Gap.copy_lower` and `Gap.copy_clear`](MandelbrotArea/RimReturnGapCopy.lean).

4. **Approaching the obstruction.** Take $\eta=1/(2^{20}A_0^2)$.
   The quarter disk of $F_m$ contains $B(P_m,4096\eta d)$, so we
   have an inverse $G$ of $f^m$ there through $c$. Put
   $64 L^2=|G'(0)|=4096\eta d/D_m$ in unit disk coordinates.
   Then $L^2\le64\eta A_0\rho\le\rho/(8192A_0)$, so $|P_j|\ge L$
   for $j<k$. See [`Gap.room` and `Gap.small_scale`](MandelbrotArea/RimReturnGapFold.lean).
   Follow the radius from $P_n$ toward $P_m$ to fraction $1-\eta$,
   writing $X=H(u)$ above that point. By
   [agreement on the overlap](MandelbrotArea/RimReturnGapLens.lean),
   the two shorter inverse charts identify
   $f^{k+1}X=G(x)$ with $|x|=1/4096$. See
   [`Gap.slide`](MandelbrotArea/RimReturnGapSlide.lean).
   For $w=f^k X$ we have $w^2=G(x)-G(0)$, hence
   $L/16\le |w|\le L/4$ by [distortion](MandelbrotArea/RimReturnGapCore.lean).

5. **Landing exactly at zero.** Distortion in $H,G$ and
   the chain rule give
   $|X-c|\le L^2/\eta^3$ and $L|(f^k)'(X)|\le1024 A_0/\eta$
   by [`Gap.approach_size` and `Gap.approach_slope`](MandelbrotArea/RimReturnGapSlideSlope.lean).
   The disk $B(w,L/2)$ omits $P_0,\ldots,P_{k-1}$, so pull it
   back through $X$. Its preimage $z_0$ of $0$ satisfies
   $$
      |z_0-c|\le C L^2,\quad L |(f^k)'(z_0)|\le D,\quad
      L\le T|f^j z_0|\quad(0\le j<k)
   $$
   for constants $C,D,T$ depending only on $A_0$. For the last
   estimate compare first with $f^j X$ and then with $P_j$ on
   inverse charts omitting zero. See
   [`Gap.shift`](MandelbrotArea/RimReturnGapShift.lean),
   [`Gap.nearby_clear`](MandelbrotArea/RimReturnGapNearby.lean) and
   [`Gap.fold`](MandelbrotArea/RimReturnGapFold.lean).

6. **Passing to arbitrarily small scales.** The source width $\rho$
   tends to zero uniformly over all choices of $H$ as $n\to\infty$.
   Each fixed precritical point is omitted by the image for sufficiently
   large $n$. There are such points arbitrarily close to $c$, so use the
   quarter theorem. This is [`Gap.diminishing`](MandelbrotArea/RimReturnGapBeyond.lean).
   Hence $L\to0$. Choose $z^2=z_0-c$. Then $|z|\le(1+C)L$,
   $f^{k+1}z=0$, $|(f^{k+1})'(z)|\le2(1+C)D$ and one may use
   $B=(1+C)T$. See [`Gap.at_record`, `Gap.landings` and `Gap.Nearby.slow`](MandelbrotArea/RimReturnGapSupply.lean).

## Controlled returns and the number of earlier visits

[`Gap.guided_samples`](MandelbrotArea/RimReturnGapSamples.lean) gives
absolute $A_0,\eta>0$ and arbitrarily late $k$ with $|P_k|$ arbitrarily
small. For some $n>k$ satisfying `Low c A₀ n` and some $L>0$ they
satisfy [`Guided c n k L η`](MandelbrotArea/RimReturnGapGuided.lean).
Writing $s=((2-\eta)/\eta)^2$, this implies
$$
 L\le |P_j|\quad(j\le k),\qquad |P_k|\le sL,\qquad
 \frac{\eta^3}{256}\le D_{k+1}\le4s^2 .
$$
The inverse chart $H$ in the derivation above has
$L^2\le |H'(0)|\le L^2/(8\eta)$. Every precritical $x$ of positive
depth through $n$ satisfies $|x|\ge L/2$. Indeed the critical value
disk of radius $L^2/4$ contains no zero of $f^j$ for $j<n$.

For the derivative lower bound compare the two inverses of $f^m$
at the common point $G(x)=f^{k+1}(H(u))$ in step 4. Distortion
at $u$ and $x$ gives
$\eta^3|(f^m)'(P_{k+1})|\le32D_m\le256D_n$.
Cancel using $D_n=|(f^m)'(P_{k+1})|D_{k+1}$.
See [`Gap.cross_slope`](MandelbrotArea/RimReturnGapDepth.lean).
The upper bound uses the omission estimate in step 2.

[`Guided.opening`](MandelbrotArea/RimReturnGapOpening.lean) yields a
comparable precritical landing $z$ of depth $k+1$ with $|z|\le C L$
and derivative at most $D$, for constants depending only on $\eta$.
For $y=f(z)$ write $Y_j=f^j(y)$, $M_j=|(f^j)'(y)|$. We also get
[`Matched`](MandelbrotArea/RimReturnGapMatched.lean), in particular
$$
 \frac1{9s}\le\frac{|Y_j|}{|P_j|}\le 9s\quad(0\le j<k),\qquad
 \frac{\eta^4}{4096}\le\frac{M_j}{D_j}
       \le\frac{4096}{\eta^4}\quad(0\le j\le k).
$$
[`Gap.meet_value` and `Gap.meet_slope`](MandelbrotArea/RimReturnGapAlong.lean)
use the two overlapping families of univalent charts from steps 4 and 5.

**One area estimate for all generations.** Take any distinct points
$x_i$ with $|x_i|\le R$, $f^{d_i}(x_i)=0$, $1\le d_i\le k+1$.
Set $\lambda_i=|(f^{d_i})'(x_i)|$.
[`Guided.root_area` and `Guided.root_count`](MandelbrotArea/RimReturnGapRootArea.lean)
give
$$
 \sum_i (L/\lambda_i)^2\le (32R)^2,\qquad
 \#\{i:\lambda_i\le D\}\le (32RD/L)^2.
$$
The inverse above $B(0,L/2)$ through $x_i$ exists by the earlier
critical value bound. Its image omits every other precritical point
through depth $n$. For higher depths use $|f^{d_i}(x)|\ge L/2$.
For equal depths use injectivity. For lower depths an intermediate
zero would contradict invertibility. The [quarter theorem](MandelbrotArea/RimReturnGapSpacing.lean)
then gives $L\le8\lambda_i |x_i-x|$, even for $x=0$.
Pack disjoint disks of radii $L/(16\lambda_i)$ in $B(0,2R)$.

**A prescribed radius factor.** Fix $T>0$ before selecting returns.
[`Gap.controlled`](MandelbrotArea/RimReturnGapControl.lean) gives
a finite constant $M(T)$ and a choice between two values of $\eta>0$
depending only on $T$. There are arbitrarily late guided returns with
$|P_k|$ arbitrarily small such that
$$
  \#\{j<k:|P_j|\le TL\}\le M(T),\qquad
  j<k,\ |P_j|\le TL\quad\Longrightarrow\quad D_{j+1}>1/16 .
$$
This permits $|P_k|>TL$. The result does not give the same count for
the disk of radius $T|P_k|$.

To see why, take the first offending $j<k$ at an original guided
scale $L$. Put $i=j+1$. Since $16D_i\le1$, the no-attractor estimate
bounds the source radius of any inverse chart through $c$ by
$8|P_i-c|$. An actual obstruction at $m<i$ therefore has
$|P_m-P_i|\le8D_i|P_i-c|$, $D_m\le8D_i$ and $m>0$.
If $2D_m<D_i$, replace $i$ by $m$. Then
$(1+32D_i)|P_i-c|$ does not increase. [`Gap.descent`](MandelbrotArea/RimReturnGapDescent.lean)
terminates with $D_i\le2D_m$, $m<i\le j+1$ and
$|P_i-c|\le3T^2L^2$.

Use steps 4 and 5 at this obstruction, choosing
$32768\kappa\le1$ and $3072\kappa T^2\le1$.
The new scale $K$ has
$K^2\le128\kappa |H'(0)|\le3072\kappa T^2L^2$.
Thus the original clearance suffices. [`StableDrop.guided`](MandelbrotArea/RimReturnGapShorter.lean)
produces a guided return at $i-m-1<j$ with scale $K\le L$.
This is before the first offending visit even at the original
radius $TL$. See [`Guided.early`](MandelbrotArea/RimReturnGapEarly.lean).
Finally, for any guided return with $D_{j+1}>1/16$ at all the
specified visits, the comparisons for $Y_j,M_j$ imply that these
$Y_j$ have modulus at most $9sTL$ and
$|(f^{k-j})'(Y_j)|=M_k/M_j$ bounded by a constant depending only on
$T,\eta$. [`Guided.count`](MandelbrotArea/RimReturnGapCounts.lean)
applies the area estimate to these distinct precritical points.

The count is in the dynamical plane. A transfer excluding
simultaneous first obstructions in the parameter plane remains open.

## Isolated earlier roots forced by a fixed parameter gain

Write $d_n$ for the distance to the nearest center of period at most
$n+1$, so `Contacts.gain c n` at $n>0$ is $d_{n-1}/d_n-1$.
Assume $c$ is exceptional and `Ample c` fails. Fix $\epsilon,A>0$ and
$B\in\mathbb R$. Consider indices $n$ satisfying
$$
 d_{n-1}\ge(1+\epsilon)d_n,\qquad D_{n+1}\le A,\qquad
 |P_n|^2\le B|x-c|\quad(f^r x=0,\ 0\le r\le n).
$$
The last condition is [`Shielded`](MandelbrotArea/RimReturnGapFence.lean).
The guided indices $k$ above satisfy it with $B=4s^2$ and have
$D_{k+1}\le4s^2$.

For every fixed integer $m\ge0$ and $T\ge1$, all sufficiently late
such $n$ satisfy [`Gap.nested`](MandelbrotArea/RimReturnGapNested.lean).
There are two depths $0<\ell<q$ with
$$
 \lfloor n/2\rfloor+m(q+1)<n,\qquad
 D_{\ell+1}\le T\ \Longrightarrow\ (m+1)(\ell+1)\le q.
$$
Each depth has a root $y$ of $f^r y=0$ isolated in the sense that
$T|y-c|<|x-c|$ for **every other** precritical $x$ through depth $r$,
including depth $r$ itself. For $r=q$ this isolation extends through
depth $q+\ell$. [`Gap.leaps`](MandelbrotArea/RimReturnGapLeap.lean)
also gives a choice of $q$ with this upper bound on $q/n$, isolation
through $q$, $T|P_q|\le1$ and $T<|P_h|D_q$ for all $h<q$.

The upper bound on $q/n$ comes from a spacing argument.
The [two transitions](MandelbrotArea/RescaleRatio.lean) provide a
univalent branch of depth $q=j-i-1$ on a large disk at $c$ with a
root $y$ so close that $R|y-c|<|P_i|^2$ for arbitrarily large fixed
$R$. Use [`final_visits`](MandelbrotArea/RescaleHalfMany.lean) to
force $m+1$ visits $|P_h|<C|P_n|$ for $n/2\le h<n$, where $C$
depends on $m,\epsilon$. Taking $R\ge C^2B$ forces $C|P_n|<|P_i|$.
The suffix minimum at $i$ then puts all these visits before $i$.
Any two visit times differ by at least $q+1$ because the first $q$
iterates on the disk $|z-c|\le |P_i|^2$ avoid $|z|<|P_i|$.
See [`Gap.separated`](MandelbrotArea/RimReturnGapFence.lean) and
[`Gap.time_ratio`](MandelbrotArea/RimReturnGapSpan.lean).

Conversely, at an isolated root with separation factor
$2aT^2$ where $a$ is `Rescaling.allowance` and $T\ge32$,
[`Leap.disk` and `Leap.expands`](MandelbrotArea/RimReturnGapLeapWidth.lean)
give univalence of $f^q$ on $B(c,2T^2|y-c|)$,
$1<64D_{q+1}$ and $T<46|P_i|D_q$ for $i<q$.
Thus [`Gap.isolated_gain`](MandelbrotArea/RimReturnGapLeapGain.lean)
excludes a fixed positive parameter gain at all sufficiently late,
sufficiently isolated roots with bounded $D_{q+1}$ under failure of
coverage. Establishing such gains, or otherwise excluding persistent
parameter obstructions, remains open.

## Comparing derivatives only near one orbit point

Fix $A\ge1$ and a proposed parameter gain $\epsilon>0$.
Set $N=n+1$ and
$$
 r_N=\min\{|y-c|:f_c^i(y)=0,\ 0\le i<N\}.
$$
[`Gap.Local.quiet`](MandelbrotArea/RimReturnGapLocalQuiet.lean)
gives a constant $C=C(A,\epsilon)$. For each exceptional $c$ failing
coverage and each fixed $B>0$, all sufficiently late $n$ satisfy
$$
 D_N\le B,\qquad
 \bigl( i\le N,\ |P_i-P_N|\le C r_N D_N
        \ \Longrightarrow\ D_N\le A D_i\bigr)
 \quad\Longrightarrow\quad d_{n-1}/d_n-1<\epsilon.
$$
The inner implication is [`Pinned`](MandelbrotArea/RimReturnGapLocalRecord.lean).
In particular, if a fixed positive gain occurs and $D_N\le A$, then some
$1\le i<N$ has $A D_i<D_N$ and $|P_i-P_N|\le C r_N D_N$.
The comparison disk is centered at the **orbit point** $P_N$.
Using [the estimate for earlier preimages](CuspPacking.md),
$ r_N\le 2\cdot10^{121}|P_N-c| $.
Thus the test also works using only the critical orbit, with radius
$K D_N |P_N-c|$ for a new $K=K(A,\epsilon)$. This is
[`Scaled` and `quiet_scaled`](MandelbrotArea/RimReturnGapLocalScale.lean).
When $D_N\to0$, even an arbitrarily small fixed multiple of
$|P_N-c|$ suffices eventually. See
[`relative` and `relative_coverage`](MandelbrotArea/RimReturnGapLocalCoverage.lean).

There is an absolute $A\ge2$ such that for any fixed $K\ge0$ each
infinitely renormalizable $c$ has arbitrarily late times satisfying
`Scaled`, $D_N\le A$ and $|P_N-c|$ as small as desired.
[`Gap.Local.samples`](MandelbrotArea/RimReturnGapLocalDescent.lean)
starts from the guided returns. If the local comparison fails, go
back to a witness $i<N$ with $2D_i<D_N$. Then
$$
  e^{2KD_i}|P_i-c|
   \le e^{2KD_i}(1+KD_N)|P_N-c|
   \le e^{2KD_N}|P_N-c|.
$$
Thus the entire descent costs at most a fixed factor in distance.
The existence of fixed positive gains at these selected times remains open.

### Why this local test suffices

1. In the chart construction above $\rho\le4r_N$. With
   $d=D_N\rho$, the comparisons of derivatives are used only at
   $P_m$ and $P_{m+j+1}$ in the central copy. The former is at
   distance $d$ from $P_N$. The latter lies within $16d$ of $P_m$
   by half-disk distortion. Therefore `Pinned` with $C=68$ suffices to
   obtain a [central disk](MandelbrotArea/RimReturnGapLocalChart.lean)
   of univalence of size comparable to $r_N$.

2. The [growth argument](Rescaling.md#propagation-of-derivative-bounds)
   works if the floor $b^2\le AR|F'|(b+|F|)$ is known only when
   $|F|$ and $R|F'|$ are at most $A^3 b$.
   In the normalized coordinates $G(z)=F(a+Rz)/(A^2 b)$ and
   $L=\log A\ge10$, maximize the same function on
   $|z|\le1,\ |G'|\le1,\ |G|\le L$. On the new boundary $|G|=L$
   the floor gives $-\log|G'|-|G|^2\le 6L-L^2\le0$.
   See [`Capped.boundary`](MandelbrotArea/RimReturnGapLocalCap.lean),
   [`Capped.slope`](MandelbrotArea/RimReturnGapLocalSlope.lean) and
   [`advance`](MandelbrotArea/RimReturnGapLocalStep.lean).
   The same finite packing number bounds the steps, so the
   [target cutoff](MandelbrotArea/RimReturnGapLocalChain.lean)
   needed on an entire [thick path](MandelbrotArea/RimReturnGapLocalInject.lean)
   is finite and independent of the map.

3. Take $F=f^n-P_n$ on the path at a marked contact, at scale
   $d'=|w-c|\le J r_N$ and $b=d'D_n$.
   [`precise`](MandelbrotArea/RimReturnGapLocalDistance.lean) keeps
   the complex distance in the derivative comparison. Where the
   floor is needed, some $m\le n$ has $D_m\le C_1 |F'|$ and
   $|P_m-P_n|\le C_1 b$. The central disk implies $b\le C_2|P_n|$,
   so squaring gives $|P_{m+1}-P_N|\le C_3 r_N D_N$.
   Hence [`Pinned.reach`](MandelbrotArea/RimReturnGapLocalFloor.lean)
   supplies exactly the comparison needed in the
   [floor proof](MandelbrotArea/RimReturnGapLocalTest.lean).
   [`contact` and `isolated`](MandelbrotArea/RimReturnGapLocalContact.lean)
   then contradict the marked pair forced by failure of coverage.

## A regular period forced by small derivatives at bounded distance

Consider any collection of guided samples $(n,k,L,\eta)$ for a single
infinitely renormalizable $c$. Fix $T\ge1$. Suppose that for each
$\theta>0$ arbitrarily late $k$ in this collection admit $j\le k+1$ with
$$
 D_j\le\theta,\qquad |P_j-c|\le(T+\theta)L^2 .
$$
[`Gap.Rotor.regular`](MandelbrotArea/RimReturnGapRotorLimit.lean)
gives fixed $\alpha,\kappa>0$ such that for **each** $0<\epsilon\le1$
arbitrarily late samples from this collection admit $0<m<i\le k+1$
and $q=i-m$ with
$$
 D_i\le\epsilon,\qquad (1+\epsilon)^{-1}\le D_i/D_m\le1+\epsilon,
 \qquad |P_i-c|\le(T+1)L^2,\quad
 |P_i-P_m|\le8D_i|P_i-c|.
$$
An inverse of $f^q$ from $P_i$ to $P_m$ exists over
$B(P_i,\alpha L^2)$. The period $q$ itself is a guided time
$q-1$ of width at most $L$ with parameter $\kappa$.
See [`Balanced`](MandelbrotArea/RimReturnGapRotorRegular.lean).

* A [shorter obstruction](MandelbrotArea/RimReturnGapRotorDrift.lean)
  either has $D_i\le (1+\epsilon)D_m$ or decreases
  $(1+64D_i/\epsilon)|P_i-c|$ on descent from $i$ to $m$.
  In the first case we obtain a period $q$ as above. If
  the inverse exists, the absence of attraction implies
  $D_m\le(1+\epsilon)D_i$ once the displacement is small enough.
* Otherwise a [blocked inverse](MandelbrotArea/RimReturnGapRotorInverse.lean)
  gives $j'<q$ with $|P_{j'}-P_i|<\alpha L^2$ and
  $D_{j'}<64\alpha$. Use $j'$ as the next starting time.
  This forces strictly decreasing guided periods at comparable scale.
* Each period produces a different precritical root with bounded
  derivative and modulus at most a constant times $L$. By the
  [packing estimate](MandelbrotArea/RimReturnGapRotorLabels.lean)
  the number of possible periods is bounded in terms of $\kappa$.
  [`finite_disks`](MandelbrotArea/RimReturnGapRotorFinite.lean)
  allows a prescribed accuracy $\epsilon(\alpha)>0$ on each disk and
  returns a finite list of possible radii independent of the sample.
  This proves the stated order of quantifiers in `regular`.

### The complex derivative tends to one

Fix $\eta$ across the guided samples. Under the preceding hypotheses,
[`Gap.Rotor.parabolic`](MandelbrotArea/RimReturnGapRotorParabolic.lean)
also gives
$$
 |(f^q)'(P_m)-1|<\epsilon,\qquad
 D_m L^2\le 2B(\eta)|P_i-P_m|.
$$
Here $B(\eta)$ is [`barrier`](MandelbrotArea/RimReturnGapRotorMark.lean).
The statement concerns an orbit segment. No parabolic periodic point
at the original parameter is asserted.

1. Follow the corresponding [marked precritical orbit](MandelbrotArea/RimReturnGapRotorReach.lean)
   through time $m$. Put $d=D_m L^2$.
   By [`mark`](MandelbrotArea/RimReturnGapRotorMark.lean) there is a
   point $z$ with $f^{k-m}(z)=0$ and $|z-P_m|\le C(\eta)d$ such that
   $d\le B(\eta)|f^t(z)-z|$ for $1\le t\le k-m$.
   The estimate follows by applying `Guided.spacing` to this suffix.

2. In the coordinates $P_m+dw$ consider $F(w)=(f^q(P_m+dw)-P_m)/d$.
   Both $F(0)$ and $w_0=(z-P_m)/d$ stay bounded.
   [Schwarz's lemma twice](MandelbrotArea/RimReturnGapRotorError.lean)
   on the forward disk given by the quarter theorem gives
   $\alpha|F(w)-F(0)-F'(0)w|\le 256\epsilon |w|^2$
   for $16\epsilon |w|<\alpha$.
   As long as $F^l(w_0)$ stays in this range for $0\le l<j$,
   [`zoom_depth`](MandelbrotArea/RimReturnGapRotorTrack.lean)
   gives $jq\le k-m$ because a shorter iterate cannot vanish
   inside the forward disk.

3. Take a subsequential limit of the initial data as the accuracy
   tends to zero. Each fixed iterate converges to the corresponding
   iterate of $w\mapsto x+aw$, $|a|=1$. All positive iterates of the
   initial point remain at distance at least $1/B(\eta)$ from it.
   [An isometry with a fixed point](MandelbrotArea/RimReturnGapRotorAffine.lean)
   cannot have this property by compactness of its bounded orbit.
   Thus $a=1$ and $B(\eta)|x|\ge1$.
   [`flat`](MandelbrotArea/RimReturnGapRotorTranslation.lean)
   and [`direction`](MandelbrotArea/RimReturnGapRotorModel.lean)
   convert this argument into a uniform estimate.

The unresolved point is to force the bounded-distance small derivatives
from failure of coverage, or exclude fixed parameter gains in the
remaining regime. In `Gap.Local.close` the allowed radius grows
with the required derivative loss. It cannot simply be held fixed.

## Comparing the parameter branch with the matched inverse

Let `Guided c n k L η` be as above. Let $Y$ denote a moving inverse
of depth $k$ whose value $y=Y(c)$ satisfies `Matched c y k L η`.
Write $Y_i(t)=f_t^i(Y(t))$. Suppose $B(c,R)$ contains no zeros of
$P_i$ for $i<k$. Call $X$ a contact branch if $f_t^k(X(t))=0$ and
$X(a)=a$ for some $(1+\delta)|a-c|\le R$, where $\delta>0$.

[`Coupled.loss`](MandelbrotArea/RimReturnGapCoupledLate.lean) proves
that if `Ample c` fails, any such contact with
$$
 f_c^{j+1}(X(c))=Y_{j+1}(c),\qquad j<k,\quad |P_j(c)|\le TL
$$
forces $D_{j+1}$ to be arbitrarily small for sufficiently large $k$,
at fixed $T,\eta,\delta$. Indeed, the derivative of the remaining
$k-j$ steps starting at $f_c^j(X(c))$ has the same modulus as that
for $Y_j(c)$. [`Coupled.together`](MandelbrotArea/RimReturnGapCoupledSlope.lean)
bounds its product with $D_{j+1}$. The
[free crossing estimate](MandelbrotArea/RescaleFreeGrowth.lean)
forces this remaining derivative to grow without bound. Repeated such
agreements imply coverage or the nearly translating short periods
described above by [`Coupled.period`](MandelbrotArea/RimReturnGapCoupledPeriod.lean).

In the complementary case,
[`Coupled.late_univalence`](MandelbrotArea/RimReturnGapCoupledLateInject.lean)
proves a disk estimate **at every contact branch**. If coverage fails
and $\epsilon\le D_{j+1}$ at a visit $|P_j(c)|\le TL$, then for all
sufficiently large $k$,
$$
 f_c^{j+1} \text{ is injective on } B(X(c),\alpha L^2).
$$
The radius factor $\alpha>0$ depends only on $\delta,\eta$.
The threshold on $k$ may depend on $c,T,\epsilon$ as well. The proof
uses [`Coupled.away`](MandelbrotArea/RimReturnGapCoupledAvoid.lean)
to exclude all meetings $P_{j+1}(t)=Y_{j+1}(t)$ on a slightly smaller
parameter disk. This gives [modulus comparisons](MandelbrotArea/RimReturnGapCoupledTransfer.lean)
through the prefix and separates $X(c)$ from each earlier root and
from every preimage of $Y_{j+1}(c)$ of order $j+1$.
[`Coupled.noncontact`](MandelbrotArea/RimReturnGapCoupledBuffer.lean)
handles equal-depth preimages using the bound on the number of contacts.
[`Coupled.protect`](MandelbrotArea/RimReturnGapCoupledSafety.lean)
and [`Shield.inj`](MandelbrotArea/RimReturnGapCoupledInject.lean)
turn the two omissions into a disk of univalence. Neither the existence
of such contacts at every scale nor the exclusion of nearly translating
short periods has been proved.

## A gap at any sign and an obstruction on many scales

The restriction $|P_i|\le TL$ is unnecessary at a sign with no
earlier agreement throughout the parameter disk.
[`Gap.SignCross.covered`](MandelbrotArea/RimReturnGapSignCoverage.lean)
proves coverage if this happens arbitrarily late, with fixed margin.
More precisely, take a guided sample and the inverse branch $Y$
of depth $k$ starting at a [mark](MandelbrotArea/RimReturnGapSignMark.lean).
Use $W(t)=Y_i(t)=f_t^i(Y(t))$ and $\lambda(t)=|(f_t^{k-i})'(W(t))|$.
The hypotheses include $i<k$, no earlier centers in $B(c,R)$ and
$$
 P_i(t)\ne W(t)\quad(t\in B(c,R)),\qquad
 P_{i+1}(a)=Y_{i+1}(a),\quad (1+\delta)|a-c|\le R .
$$
Thus $P_i(a)=-W(a)$. The index $i$ may vary with $k$. A mark has
$|Y(c)-c|\le AL^2$ and
$\lambda(c)|P_i(c)-W(c)|\le AL$ for every $i\le k$.
[`joint`](MandelbrotArea/RimReturnGapSignComparable.lean) supplies a mark
with $|P_i(c)|$ and $|Y_i(c)|$ comparable in both directions for
every $i<k$, with constants depending only on $\eta$.

### Why the center derivative is bounded

Write $\rho(t)=|Y(t)-t|$. All constants below depend only on
$A,\delta$ and the estimates hold in a fixed smaller disk containing
$a$ in its interior.

1. [`compare` and `floor`](MandelbrotArea/RimReturnGapSignMove.lean)
   give $\rho(t)\le C |P_j(t)|^2$ for all $j<k$, by moving the
   comparison with the nearest earlier root and using
   [`Nearest.uniform`](MandelbrotArea/RescaleRootComparison.lean).
   The inverse of $f_t^{k-i}$ at zero through $W(t)$ therefore
   extends over a disk of radius at least $\sqrt{\rho(t)/C}$.
   It omits zero, so the quarter theorem gives
   $\rho(t)\le16C(\lambda(t)|W(t)|)^2$.

2. [`quotient_floor`](MandelbrotArea/RimReturnGapSignQuotient.lean)
   thus bounds the modulus of the analytic function
   $$
    \frac{((f_t^{k-i})'(W(t))\,W(t))^2}{Y(t)-t}
   $$
   away from zero. At $c$ the modulus is bounded above since
   $L^2\le4\rho(c)$ and $|W(c)|\le C|W(c)-P_i(c)|$. The latter
   estimate follows by moving the ratio from $a$, using the
   [omitted sign](MandelbrotArea/RimReturnGapSignOrigin.lean).
   [`transported`](MandelbrotArea/RimReturnGapSignTravel.lean)
   applies Harnack to obtain $(\lambda(a)|W(a)|)^2\le C\rho(a)$.

3. Every preimage of $W(a)$ of order $i$ moves without meeting
   the diagonal. A meeting would give the forbidden sign. Thus
   on $B(a,\rho(a)/C)$ the dynamical function $f_a^i$ omits both
   zero and $W(a)$. Apply the [two omissions](MandelbrotArea/RimReturnGapSignOmissions.lean)
   separately in the dynamical plane and in parameter space, obtaining
   [`dynamic` and `parameter`](MandelbrotArea/RimReturnGapSignSpeed.lean),
   $$
    D_{i+1}(a)\rho(a)\le C|W(a)|^2,\qquad
    R|J_k(a)|\le C D_{i+1}(a)\lambda(a)^2 .
   $$
   Here $J_k(a)$ denotes the multiplier derivative at the center.
   [`price`](MandelbrotArea/RimReturnGapSignPrice.lean) combines the
   bounds to give $R|J_k(a)|\le C$. This proves the coverage test.

### Forced sign positions

Fix $\eta,\delta>0$ with $\eta<1$. Suppose `InfiniteReturns c`
and `¬Ample c`. For any $T\ge1$ and integer $m$, every sufficiently
late guided $k$ with `gain c k` at least $\delta$ has **more than
$m$ different** $i<k$ satisfying both of the following.

* For every $i<j<k$, either $T|P_i|<|P_j|$ or $T|P_j|<|P_i|$.
* For every $j<k-i$ there are **no** solutions of $f_c^j(z)=0$
  in the closed annulus $|P_i|/T\le |z|\le T|P_i|$.

This is [`Gap.SignCross.spectrum`](MandelbrotArea/RimReturnGapSignGain.lean).
To see the two conditions arise, [`diagonal`](MandelbrotArea/RimReturnGapSignDiagonal.lean)
excludes a contact on $Y$ itself using the first obstruction to lifting
$Y(t)-t$ through a square root. By [`descent`](MandelbrotArea/RimReturnGapSignCoverage.lean)
each agreement at level $i+1$ then forces an agreement at level $i$
in a slightly larger disk. The shrinkage factor can be prescribed in
advance. Iterating for a fixed finite number of steps gives
[arbitrarily many different signs](MandelbrotArea/RimReturnGapSignMany.lean)
$P_i(a_i)=-Y_i(a_i)$ in an interior disk.

If a holomorphic third value avoids $0,P_i,Y_i$ on the whole parameter
disk and starts at a modulus comparable to $|Y_i(c)|$, then
[`distance`](MandelbrotArea/RimReturnGapSignDistance.lean) separates
$a_i$ from every $a_j$ with $j<i$ by a fixed fraction of $R$.
[Packing](MandelbrotArea/RimReturnGapSignPack.lean) bounds the number
of such positions. At [the others](MandelbrotArea/RimReturnGapSignSparse.lean)
$P_i/Y_i$ even takes every value of the prescribed annulus except
possibly $1$. Any smaller-depth precritical point of comparable
modulus would supply a forbidden third value, by
[`Exposed.annulus`](MandelbrotArea/RimReturnGapSignAnnulus.lean).

## A wide annulus forces an ordered sequence of critical returns

[`Gap.RootRing.ordered`](MandelbrotArea/RimReturnGapRingOrdered.lean)
strengthens the preceding conclusion. The **first direction** of the
size comparison holds throughout each suffix,
$$
       T |P_i|< |P_j|\quad\text{for all }i<j<k.
$$
The argument applies in the complex plane. The time $k$ itself
is excluded.

### From a hole in the set of preimages to a univalent disk

Suppose $f^q$ has a root $x$ within distance $R>0$ of $c$, all its
roots in the open disk of radius $2R$ about $c$ lie within radius
$R/2$, and $f^\ell$ has no zero in that larger disk for $\ell<q$.
Then $f^q$ is injective on the disk of radius $R/K$ for an
**absolute** $K$. This is [`injective`](MandelbrotArea/RimReturnGapRingInject.lean).
There is no bound assumed on the number of roots at time $q$.

For each $\ell<q$, normalize $g(z)=f^\ell(z)/(-f^\ell(x))$.
It omits zero throughout the disk of radius $2R$ and one on all
open disks of radius $R/2$ centered on the circle of radius $R$,
because $f^{\ell+1}$ identifies opposite values. Since $|g(x)|=1$,
the minimum principle gives a point on that circle where $|g|\le 2$.
Schottky estimates along the circle and the maximum principle bound
$|g|$ inside by an absolute constant. [Applying the same argument](MandelbrotArea/RimReturnGapRingCircle.lean)
to $1/g$ controls the relative size of every intermediate image.

[`extraction`](MandelbrotArea/RimReturnGapRingExtract.lean)
now uses just one empty annulus around $c$ for roots of all orders
below a cutoff. If there is any root in the inner disk, choosing the
least such order gives a large univalent disk and a very close root.

### Propagation and iteration

Write `Radial c k i B` when $f^p$ has no roots with
$|P_i|/B\le |z|\le B|P_i|$ for any $p<k-i$. Taking one quadratic
step gives an annulus about $c$ with radius parameter $d=|P_i|^2$
and factor $B^2$. The [one-step theorem](MandelbrotArea/RimReturnGapRingStep.lean)
gives an absolute $C\ge144$. When $i<k$, `NoShort c k` holds,
$K\ge32$ and $CK\le B^2$, one of two alternatives follows.

1. `Exterior c k i B` holds. Every root of order below $k-i-1$
   lies farther than $B^2 d$ from $c$.
2. There is a $j=i+1+q<k$ with `Radial c k j K` and a
   [`Jump c c k K i j`](MandelbrotArea/RimReturnGapRingJump.lean).
   In particular,
   $$
      K|P_i|^2<144|P_j|^2,\qquad K|P_q|\le6|P_j|,\qquad
      K D_{i+1}\le D_{j+1}.
   $$
   Indeed, [Koebe's theorem](MandelbrotArea/RimReturnGapRingLift.lean)
   lifts the entire annulus at $|P_j|$ to the earlier empty annulus.
   Any precritical point there would [contradict the original cutoff](MandelbrotArea/RimReturnGapRingAdvance.lean).

Setting $K=B\ge C$ allows [iteration to a terminal index](MandelbrotArea/RimReturnGapRingTerminal.lean)
without a bound on the number of steps. For a guided sample, the
terminal condition at $i$ implies that $|P_i|$ is small compared
to **both** the critical images before $k-i-1$ and those strictly
between $i$ and $k$. This uses [`Exterior.cut`](MandelbrotArea/RimReturnGapRingSides.lean)
with a matched preimage. In particular $2i+1\ge k$. In the
second alternative, every intermediate $i<h<j$ satisfies
$B|P_i|^2\le512|P_h|^2$ by [distortion on the univalent disk](MandelbrotArea/RimReturnGapRingBetween.lean).
This proves the [strict order on each suffix](MandelbrotArea/RimReturnGapRingSuffix.lean)
for sufficiently large $B$ depending on $T$ and the matching constants.

There are further restrictions on a jump. We have $j\le2i+1$ for
$B>144$ and [`product`](MandelbrotArea/RimReturnGapRingProduct.lean)
gives $B D_{q+1}D_{i+1}\le 12D_{j+1}$. Given any fixed positive
integer $m$ and $A\ge1$, at a sufficiently late fixed gain,
large enough $B$ forces $m(q+1)\le k$ or $D_{q+1}>A$.
[`short_or_large`](MandelbrotArea/RimReturnGapRingWindow.lean)
uses the [multiple-period estimate](MandelbrotArea/RescalePowerWindow.lean)
at the earlier branch.

There is also a derivative bound on each selected suffix record.
For $10^{60}|P_k|<|P_i|$, applying the first entrance estimate to
$P_i$ with target radius $|P_i|/10^{60}$ gives $2D_i\le10^{60}D_k$.
The other case is controlled by the original guided chart.
Thus [`Suffix.uniform`](MandelbrotArea/RimReturnGapRingPassage.lean)
gives $L D_i \le 2\cdot10^{60}\operatorname{stretch}(1-\eta)^2$
for every such $i$.

## Fixed parameter gains at guided times imply coverage

[`Gap.PhaseFlat.coverage`](MandelbrotArea/RimReturnGapFlatQuiet.lean)
proves that if `InfiniteReturns c` and there are fixed
$0<\eta<1$ and $\delta>0$ with
$$
  \exists^\infty k,\quad\exists n,L,\quad
  \text{Guided}(c,n,k,L,\eta)\quad\text{and}\quad
  \text{gain}(c,k)\ge\delta,
$$
then `Ample c`. Equivalently, [`quiet`](MandelbrotArea/RimReturnGapFlatQuiet.lean)
forces the gains to tend to zero at **all** late guided times
for each fixed $\eta$ if coverage fails. This excludes the
unbounded family of ordered sign contacts required above.

### Why large records cannot have nearby opposite values

Let $Y$ be the marked preimage of order $k$ on a parameter disk
free of all earlier centers, and write $W(t)=Y(t)-t$.
Work in a smaller disk with a fixed margin, where $W$ never vanishes
by [`SignCross.diagonal`](MandelbrotArea/RimReturnGapSignDiagonal.lean).
For fixed $A,d>0$ suppose
$$
  |W(t)|\le A|P_h(t)|^2,\qquad
  |x-t|\ge 8d|W(t)|\quad\text{if } f_t^h(x)=0,\qquad h<k.
$$
The [phase floor](MandelbrotArea/RimReturnGapFlatFloor.lean)
then gives $|W(t)|<2048 A |f_t^i(x)|^2$ at every
$|x-t|<4d |W(t)|$ and every $i<k$. It uses the
[estimate for near zeros](MandelbrotArea/RescaleFreeSlope.lean).
Consequently both functions
$$
 F(t,x)=\frac{f_t^i(x)^2}{W(t)},\qquad
 G(t,x)=W(t)\frac{(f_t^i)'(x)}{f_t^i(x)}
$$
are nonzero. On $|x-t|\le 2d|W(t)|$ the
[logarithmic derivative estimate](MandelbrotArea/RimReturnGapFlatSlope.lean)
implies [`Vacant.estimate`](MandelbrotArea/RimReturnGapFlatNormalized.lean),
$$
  |G(t,x)|\le \frac4d\log(2048 A |F(t,x)|).
$$
At the original parameter, the suffix bound gives
$|G(c,c)|^2|F(c,c)|=D_i^2 |W(c)|\le C$
with $C$ fixed. Meanwhile $|F(c,c)|$ is large when $|P_i|/L$
is large.

[`curve`](MandelbrotArea/RimReturnGapFlatCurve.lean) applies
[Harnack interpolation](MandelbrotArea/RimReturnGapFlatHarnack.lean)
to these inequalities. Along an analytic curve through $(c,c)$
the logarithm of $2048 A|F|$ is positive harmonic, hence bounded
above in an inner disk by a constant times its initial value $h$.
Thus $|G|$ is bounded above by $C' h$ there. Apply Harnack a second
time to $\log(C'h)-\log |G|$ with a slightly larger constant.
Any fixed positive lower bound on $|G|$ at the target would
[bound $h$](MandelbrotArea/RimReturnGapFlatArithmetic.lean).

[`disk`](MandelbrotArea/RimReturnGapFlatDisk.lean) takes the curve
$t=c+\lambda(a-c)$, $x=t+\lambda z W(t)$ with $|z|\le d$.
A fixed margin allows $|\lambda|$ slightly larger than one.
We obtain uniform smallness of $G$ throughout the closed phase disk
of radius $d |W(a)|$. The mean value estimate at a maximum of
$|f_a^i|$ on that disk [excludes the opposite value](MandelbrotArea/RimReturnGapFlatOpposite.lean)
$-P_i(a)$ there.

### From phase estimates to parameter separation

[`Scene.vacant`](MandelbrotArea/RimReturnGapFlatVacant.lean)
gives a uniform $d>0$ and also allows $d=1$ when every earlier
root is far from the moving critical value. In that case $Y(a)$
itself is in the phase disk, so [`criterion`](MandelbrotArea/RimReturnGapFlatCriterion.lean)
excludes a sign at every large suffix record.

Otherwise there is an earlier moving root $Z$ within $8|W|$ of
the moving critical value somewhere in the core.
[Separation at the base](MandelbrotArea/RimReturnGapFlatScene.lean)
and Schottky estimates on ratios give $|Z-Y|$ comparable to
$|W|$ throughout the core. For a sign at order $j<i$ at parameter
$b$, continue the root $X(b)=b$ of order $k$. Then $f_t^i(X(t))$
agrees with $f_t^i(Y(t))$ throughout the disk. The ratio
$(X-Y)/(Z-Y)$ omits zero and one. With the same two reference
points we [bound](MandelbrotArea/RimReturnGapFlatContact.lean)
$(X-Y)/(t-Y)$, which is one at $b$. The
[resulting variation estimate](MandelbrotArea/RimReturnGapFlatMotion.lean)
puts $X(a)$ inside the phase disk whenever $a$ and $b$ are
sufficiently close compared to the parameter margin. This
[separates the sign at $i$](MandelbrotArea/RimReturnGapFlatSeparated.lean)
from all previous signs.

In a sufficiently separated sequence of suffix records, at most
the first one can fail the required lower bound on $|P_i|/L$.
[Packing](MandelbrotArea/RimReturnGapFlatBound.lean) now contradicts
the number of signs forced by a fixed gain. This
[excludes interior centers](MandelbrotArea/RimReturnGapFlatExclude.lean)
and proves the gain assertion.

## A fixed gain at a shielded time suffices

[`Gap.PhaseTube.coverage`](MandelbrotArea/RimReturnGapTubeQuiet.lean)
applies to **every** complex $c$ in the exceptional set. Let
$\rho_n$ be the least distance from $c$ to a zero of any $f_c^j$
with $0\le j\le n$. For fixed $B\ge1,\ \delta>0$, if
$$
 |P_n|^2\le B\rho_n,\qquad \mathrm{gain}(c,n)\ge\delta
$$
at infinitely many $n$, then `Ample c` holds. Equivalently,
`Gap.PhaseTube.quiet` forces the gains to tend to zero along all
such shielded times if coverage fails. The earlier guided result
follows by `Guided.shielded`. This proof needs no matched preimage
and no assumptions on return periods.

### Derivative control along a path

The main new estimate is [`PhaseTube.derivative`](MandelbrotArea/RimReturnGapTubeSpeed.lean).
Fix $K,T\ge 1$ and $0<\eta\le1$. Take $0<d\le K\rho_n$ with
$|P_n|^2\le B d$. Join $c$ to $x$ by steps of size at most
$\eta d/8$ in the disk of radius $T d$ about $c$, staying at least
$\eta d$ from all roots of depth **strictly less** than $n$. Then
for every $i<n$, writing $g=f_c^i$, we have
$$
 d\left|\frac{g'(x)}{g(x)}\right|\le C(B,K,T,\eta).
$$

1. If there is a precritical point of depth $<n-i$ in a fixed
   annulus about the scale $|P_i|$, then $g$ omits it and zero on
   the thickened path. [Schottky estimates](MandelbrotArea/RimReturnGapTubeMark.lean)
   along the path give the result. Packing bounds the number of
   steps needed in terms of $T,\eta$.
2. Otherwise [`ordering`](MandelbrotArea/RimReturnGapTubeOrder.lean)
   gives $|P_j|>|P_i|$ for all $i<j<n$. The annulus induction ends
   using a [lower bound at $P_{i+1}$](MandelbrotArea/RimReturnGapTubeExterior.lean)
   from the absence of earlier roots. For $|P_i|$ much larger than
   $|P_n|$, first entrance compares $D_i$ to $D_n$. For the other
   case the reciprocal derivative estimate applies at $i$ itself.
   Thus [`Scale.suffix`](MandelbrotArea/RimReturnGapTubeScale.lean)
   gives $d D_i^2\le C(B,K)$.
3. On a thickening of the path the
   [lower bound](MandelbrotArea/RimReturnGapTubeFloor.lean)
   gives $h=\log(M|g|^2/d)>0$ with fixed $M=M(K,T,\eta)$.
   Set $G=d g'/g$. Then $G$ has no zeros there, $|G|\le C h$ on a
   smaller thickening, and $|G(c)|^2 e^{h(c)}=M d D_i^2$.
   [Harnack propagation](MandelbrotArea/RimReturnGapTubeHarnack.lean)
   first bounds $h$ by a multiple of $h(c)$. For $Q$ a large
   constant times $h(c)$, applying the same argument backwards to
   $\log Q-\log |G|$ gives
   $$
      |G(x)|\le Q^{1-1/L}|G(c)|^{1/L}
   $$
   for a fixed $L>1$. The [exponential bound](MandelbrotArea/RimReturnGapTubeCap.lean)
   on $|G(c)|$ absorbs the power of $h(c)$, yielding the
   [uniform estimate](MandelbrotArea/RimReturnGapTubeRatio.lean).

### From a phase disk to coverage

[`injective`](MandelbrotArea/RimReturnGapTubeInject.lean)
applies the derivative estimate with a slightly wider path.
The images of a sufficiently small disk of radius $d/M'$ about $x$
contain no opposite pair up to time $n-1$. Therefore $f_c^n$ is
injective there. The [path theorem for contacts](MandelbrotArea/RescaleContactPath.lean)
supplies such a path to a marked terminal root. This
[excludes a marked pair](MandelbrotArea/RimReturnGapTubeIsolate.lean)
arbitrarily close on the scale $\rho_n$.
At a shielded time we also have $D_{n+1}\le256\,\mathrm{scaleCost}\,B^2$
by `shielded_slope`. Under failure of coverage a fixed gain would
[force marked pairs](MandelbrotArea/RescaleAligned.lean)
at all sufficiently late such times, a contradiction.

### Remaining question

The argument controls one change in the distance to centers. It
leaves open the accumulated effect of many small gains and any
large gains at times with $|P_n|^2/\rho_n$ unbounded.

## Cumulative gains force dense projections of one generation of roots

Let $d_n$ be the distance to the nearest center of period at most
$n+1$. Fix $\delta>0,\ B\ge1$.
[`Gap.PhaseHull.projections`](MandelbrotArea/RimReturnGapHullTest.lean)
gives $A\ge1$ depending only on these constants. For $c$ with no
attracting cycle suppose `Ample c` fails. Fix any $0<\epsilon\le1$.
At all sufficiently late $n$, suppose
$$
  r=|P_n|,\qquad r^2\le B\rho_n,\qquad
  m\le n,\qquad (1+\delta)d_{n+1+m}\le d_n .
$$
There is then a $y$ with $f^j(y)=0$ for some $j\le m$ and
$|y-c|\le A r^2$ with the following property.
For **every** complex $u$ with $|u|\le1$ and every
$\epsilon\le\tau\le\operatorname{Re}u$ there is a $z$ satisfying
$$
   f^n(z)=0,\qquad
   \left|\operatorname{Re}\left(u\frac{y-c}{z-c}\right)-\tau\right|<\epsilon.
$$
Thus a fixed improvement spread over many periods still requires
many distinct roots, all at the **same** depth $n$.
[`PhaseHull.coverage`](MandelbrotArea/RimReturnGapHullTest.lean)
proves coverage if arbitrarily late improvements of this kind instead
allow a missing interval for every candidate $y$.

### The phase circuit obstruction

Take fixed $T\ge 1$ and $0<\eta\le1$. Suppose a connected set $S$
contains $c$, lies within distance $Tr^2$ of $c$, and stays at least
$\eta r^2$ away from every root of $f^n$. Write
$\widehat S$ for the hull cut out by all entire functions.
[`PhaseHull.window`](MandelbrotArea/RimReturnGapHullWindow.lean)
gives a $y$ as above such that **no such $S$** has $y\in\widehat S$.

1. The [bound for near zeros](MandelbrotArea/RescaleAccurate.lean)
   gives $|f^n|>r/M$ on a thickening of $S$. The earlier orbit floor
   needed here follows from shielding. Starting at $c$ with $|f^n(c)|=r$,
   [Harnack propagation](MandelbrotArea/RimReturnGapHullChain.lean)
   bounds $|f^n|$ by $Cr$ on $S$. This
   [requires clearance only at depth $n$](MandelbrotArea/RimReturnGapHullLast.lean).
   Applying the same bound on slightly enlarged connected sets
   and testing the entire functions $w\mapsto f^n(w+v)$ for
   $|v|<\eta r^2/2$ gives [the bound on a thickening of $\widehat S$](MandelbrotArea/RimReturnGapHullInside.lean).
2. Suppose $f^j(y)=0$ with $j\le n$ and $|f^n|\le R$ throughout
   $B(y,d)$. Then [`all_earlier`](MandelbrotArea/RimReturnGapHullTrap.lean)
   gives $d |(f^j)'(y)|\le101376\pi R$. Indeed, exclusion of an
   attracting disk supplies $v$ with $|v|<2R$ and $|f^{n-j}(v)|>R$.
   The same holds at $-v$. Thus $f^j$ omits both signs in $B(y,d)$
   and the estimate follows from [two omissions](MandelbrotArea/DistortionShift.lean).
   With $d=\eta r^2/2,\ R=Cr$, every such $y$ in $\widehat S$
   therefore satisfies $r |(f^j)'(y)|\le C'$.
3. A cumulative improvement as above
   [forces a fast preimage](MandelbrotArea/RescaleFreeDrop.lean)
   $x$ with $f^{j+1}(x)=0$, $j\le m$, $|x|\le\sqrt A\,r$
   and derivative larger than any prescribed constant for
   sufficiently large $n$. Set $y=f(x)$. The chain rule
   $|(f^{j+1})'(x)|=2|x|| (f^j)'(y)|$ excludes $y\in\widehat S$.

### From circuits to projections

For $u,\tau$ in the specified range set $v=u(y-c)/(2\tau)$.
The circle centered at $c+v$ of radius $|v|$ passes through $c$,
lies in the disk of radius $(A/\epsilon)r^2$ about $c$ and
[encloses $y$](MandelbrotArea/RimReturnGapHullDirections.lean).
The circuit obstruction puts a terminal root $z$ within distance
$\eta r^2$ of some $x$ on that circle. Since $|z-c|\ge r^2/B$,
choosing $2B\eta\le1$ gives $x\ne c$. The
[circle equation](MandelbrotArea/RimReturnGapHullCircle.lean)
gives $\operatorname{Re}(u(y-c)/(x-c))=\tau$.
The [change in the ratio](MandelbrotArea/RimReturnGapHullRatio.lean)
when replacing $x$ by $z$ is less than $2AB^2\eta$. Take
$2AB^2\eta\le\epsilon$.

### Remaining question

The projection theorem gives a necessary condition under failure
of coverage. A proof must still rule out this condition or handle
the case of no fixed cumulative improvement in these windows.

## A short part of the orbit controls all fixed multiples

Fix integers $k,m\ge1$, $B\ge1$ and $\delta>0$. Write $p=n+1$,
$r=|P_n|$ and $E_i=D_{i+1}$. For any $c$ without an attracting cycle
that fails coverage, suppose
$$
  r^2\le B\rho_n,\qquad
  (1+\delta)d_{kp-1}\le d_{n-1}.
$$
[`Gap.Subperiod.short`](MandelbrotArea/RimReturnGapSubperiodShort.lean)
gives fixed $C,\epsilon>0$ such that at all sufficiently large such $n$
there is a $j<n$ satisfying
$$
      m(j+1)\le p,\qquad |P_j|\le C r,\qquad E_j\ge \epsilon .
$$
The constants depend on $k,m,B,\delta$. Thus the earlier time can
lie in an arbitrarily short **fixed fraction** of the total period.
The same statement holds with $C r D_j\ge 1$ in place of the
derivative lower bound, after changing $C$.

* [`window` and `coverage`](MandelbrotArea/RimReturnGapSubperiodProduct.lean)
  allow the alternative $C r<|P_j|$ or $C r D_j<1$ at each earlier
  time with $m(j+1)\le p$. Only that prefix is checked. A fixed
  improvement up to $kp$ at arbitrarily late such returns for
  every $C$ implies coverage.
* [`radii` and `radii_coverage`](MandelbrotArea/RimReturnGapSubperiodRadii.lean)
  give a parallel test using only preimages. A root at an order
  $i<n$ with $m(i+1)\le p$ must have distance at most $C\rho_n$
  from $c$. This extends the additive period window of
  [`Span.before`](Rescaling.md#comparing-a-longer-period-with-earlier-preimages)
  to all fixed multiples when the prefix is a fixed fraction.
* [`exponential`](MandelbrotArea/RimReturnGapSubperiodExponential.lean)
  gives $d_{n-1}/d_{kp-1}\to 1$ under failure of coverage for
  exceptional $c$ along every shielded subsequence satisfying
  $T^n|P_n|\le A$ for fixed $T>1$. Indeed choose $m$ with
  $4<T^m$ and use $D_j\le 4^j$ on the first $1/(2m)$ fraction.

### Proof by reducing the period

1. Shielding bounds $E_n$ by a fixed $A$. A sufficiently deep
   return would prevent the improvement by
   [`Powers.multiples`](MandelbrotArea/RescalePowerWindow.lean).
   Thus an earlier $|P_i|$ is at most $T r$ for a fixed $T$.
   [`retained`](MandelbrotArea/RimReturnGapSubperiodBound.lean)
   lets us require $E_i\ge\epsilon_0$ for an absolute
   $\epsilon_0>0$ with an absolute increase of the radius factor.
   At the first visit in that disk either $16 E_i>1$ or
   [`protected_at`](MandelbrotArea/RescaleFirstLoss.lean)
   gives a still earlier guided visit with the required estimates.
2. [`reflection`](MandelbrotArea/RimReturnGapSubperiodReflect.lean)
   gives a $j$ with $(i+1)+(j+1)\le p$ and
   $|P_j|\le(2A T^2/\epsilon_0+2)r$. For the complementary map
   $F=f^{n-i-1}$ one has
   $|F'(P_{i+1})|=D_n/E_i$.
   An inverse through $P_{i+1}$ on the disk about $P_n$ of radius
   $(2A T^2/\epsilon_0+1)r$ would reach $c$ by the quarter theorem,
   since $|P_{i+1}-c|=|P_i|^2$. Thus a critical orbit value through
   index $n-i-1$ must lie inside.
3. Take the shorter of $i+1,j+1$ and apply `retained` again to
   [halve the period](MandelbrotArea/RimReturnGapSubperiodHalf.lean).
   The new return inherits shielding with an adjusted constant.
   If its period still exceeds $p/m$, the same improvement holds
   starting there and ending at $km$ times its period, by monotonicity
   of nearest center distances. Repeat a fixed number of times.

The argument requires a change of constants at each reduction.
It allows slower decreases at the same time as the scales of all
fixed fractions of the orbit remain comparable.

## A lower bound on the contribution of reflected times

Let $B\ge1$, $\delta>0$. The following holds for a constant $L\ge1$
depending on $B,\delta$. Suppose $c$ has no attracting cycle and fails
coverage. For any **fixed** $T>0$ and all sufficiently large $n$, assume
$$
   r=|P_n|,\qquad r^2\le B\rho_n,\qquad
   m\le n,\qquad (1+\delta)d_{n+1+m}\le d_n.
$$
[`Gap.FoldScale.cost`](MandelbrotArea/RimReturnGapFoldCost.lean)
gives a set $I$ of indices $i<n$ with two properties.

1. For $i\in I$, put $h=n-i-1$. The points $c$ and $P_{i+1}$ lie in
   a [connected subset](MandelbrotArea/FoldVisits.lean) mapped by $f^h$
   into $B(0,(1+T)r)$. In particular $|P_h|<(1+T)r$.
2. Simultaneously for every finite set $J$,
   $$
       1 < L^{2^{|I\cap J|}}\left(\frac1T+
       \sum_{i\in I\setminus J}\frac{r^2D_i}{4|P_i|}\right).
   $$

Taking $J=I$ gives
[$T<L^{2^{|I|}}$](MandelbrotArea/RimReturnGapFoldGrowth.lean).
Taking $T=2L^{2^k}$ for a fixed $k$ proves that after deleting **any**
$k$ terms the sum of $r^2D_i/(2|P_i|)$ still exceeds $L^{-2^k}$.
[`tail_coverage`](MandelbrotArea/RimReturnGapFoldTail.lean) uses the
contrapositive as a sufficient test for coverage.

### Proof by pulling a disk back to the critical value

Start with the disk of radius $Tr$ centered at $P_n$. At step $i$ keep a
univalent map $g_i$ from the unit disk with $g_i(0)=P_i$ such that
$|f^{n-i}g_i|<(1+T)r$. Write
$$
  W_i=\frac{r^2D_i}{|g_i'(0)|},\qquad
  a_i=\frac{r^2D_i}{2|P_i|}.
$$
[`uniform`](MandelbrotArea/RimReturnGapFoldBound.lean) bounds all
$a_i$ for $i<n$ and $T W_n$ by a constant $A$ depending only on $B$.
For any fixed $T$, [`forced`](MandelbrotArea/RimReturnGapFoldForced.lean)
gives $K W_0>1$ for a common $K\ge1$ for all sufficiently large $n$.
Otherwise Koebe's quarter theorem gives a disk of radius $(C^2+1)r^2$
about $c$ on which $|f^n|<(1+T)r$. This contradicts the fast preimage
in the proof of the phase circuit obstruction.

When $g_{i+1}$ omits $c$, a square root gives $W_i=W_{i+1}$.
Otherwise use [disk automorphisms and squaring](MandelbrotArea/RimReturnGapFoldStep.lean)
to obtain $g_i$, and put $i$ in $I$. If $g_{i+1}(w^2)=c$,
$$
  2|w|W_i=(1+|w|^2)W_{i+1}.
$$
The [growth theorem](MandelbrotArea/RimReturnGapFoldCharge.lean) at
$w^2$ yields $W_i^2\le W_{i+1}(W_{i+1}+a_i)$. This gives both
$W_i\le W_{i+1}+a_i/2$ and
$(W_i+\tau)^2\le(W_{i+1}+\tau)(W_{i+1}+\tau+a_i)$ for every $\tau\ge0$.
For $s(x)=\min(1,x)/(1+A)$ the last inequality implies
$s(W_i+\tau)^2\le s(W_{i+1}+\tau)$. At each index of $I\cap J$
use this estimate. At the other indices of $I$ increase $\tau$
by $a_i/2$. [`mixed`](MandelbrotArea/RimReturnGapFoldMixed.lean)
gives the result after iteration, using $L=K(1+A)$.

The unresolved cases include dense connected encounters at increasing
radii and the absence of a fixed improvement over a doubling of period.

## Only a final fraction of the orbit needs the derivative test

[`Gap.Chronology.short`](MandelbrotArea/RimReturnGapChronologyShort.lean)
restricts the sum above to an arbitrarily short fixed final fraction
of the orbit, at times when $D_{n+1}$ is bounded below. Fix
$B\ge1$, $\delta,\epsilon>0$ and a positive integer $k$.
There is a constant $T\ge1$ such that the following holds for
$c$ without an attracting cycle, under failure of coverage.
For all sufficiently late $n$ with
$$
   r=|P_n|,\qquad r^2\le B\rho_n,\qquad D_{n+1}\ge\epsilon,\qquad
   m\le n,\qquad (1+\delta)d_{n+1+m}\le d_n
$$
there is a set of indices $I$ as in [`FoldScale.cost`](MandelbrotArea/RimReturnGapFoldCost.lean)
for the radius $(1+T)r$, now satisfying
$$
     k(n-i)\le n\quad (i\in I),\qquad
     1 < T\sum_{i\in I}\frac{r^2D_i}{2|P_i|}.
$$
Thus every reflected time $h=n-i-1$ in this sum lies in the first
$1/k$ fraction, with $|P_h|<(1+T)r$. In
[`truncated`](MandelbrotArea/RimReturnGapChronologyCharge.lean)
the condition becomes $n-i\le 2(j+1)$ for **any** $j$ satisfying
$2(j+1)\le n$, $|P_j|\le Cr$, $1\le C r D_j$. Here $T$ depends on
$C$ in place of $k$. The short return needed above follows from
[`Subperiod.witness`](MandelbrotArea/RimReturnGapSubperiodProduct.lean).

### Accounting for the remaining times in a punctured disk

Use [charts](MandelbrotArea/RimReturnGapChronologyBranch.lean) $g_l$
with $g_l(0)=P_l$ as before but require $H_l=f^{n-l}g_l$ to be
univalent too. Start with the disk centered at $P_n$ of radius $Tr$.
At the step from $l=i+1$ to $i$, a hit $g_l(v)=c$ is dealt with
by [cutting out the coordinate $v$](MandelbrotArea/RimReturnGapChronologyCut.lean)
before lifting through a square root. The self-map used for cutting
retains a fraction $b\ge |v|/2$ of the derivative, with
$1-b\le 4(1-|v|)^2$. As above let $W_l=r^2D_l/|g_l'(0)|$.

1. Initially [`short_prefix`](MandelbrotArea/RimReturnGapChronologyPrefix.lean)
   gives $W_i=W_l/b\le W_l+32a_i$ at hits with $h=n-l<2(j+1)$,
   where $a_i=r^2D_i/(2|P_i|)$. At other steps with this range of
   $h$ the weight is unchanged. Hence the weight at the cutoff
   is arbitrarily small if $T$ is large and the proposed lower
   bound on the sum fails.
2. Put $\rho=r^2/B$. For $h\ge 2(j+1)$ project at $c$ onto a large
   disk omitting all preimages of zero of order $<h$. The projection
   $F_h$ has the lifting property for all analytic disks based at $c$
   in that domain, with no injectivity requirement. At the cutoff,
   [`initial_bound`](MandelbrotArea/RimReturnGapChronologyInitial.lean)
   gives $Q_h=|F_h'(0)|\le A\rho$ in terms of $B,C$.
   Indeed [finite avoidance](MandelbrotArea/FiniteAvoidance.lean)
   ensures that the inner half disk maps into the indicated domain.
   There $f^j F_h$ omits zero and a preimage of zero at order at most
   $j+1$ of modulus comparable to $r$. The Schottky estimate at
   $P_j$ and $1\le C rD_j$ give the bound.
3. Each hit now satisfies
   [$1\le 4\cdot\mathrm{scaleCost}\cdot A|v|$](MandelbrotArea/RimReturnGapChronologyLower.lean).
   This follows by lifting the chart recentered at $v$ through $F_h$,
   using Koebe growth from $c$ to $P_l$ and the bound on $Q_h$.
   While $64W_l<rD_n$ the identity $|H_l'(0)| W_l=r^2D_n$
   and the quarter theorem give $H_l(w)=0$ with $|w|\le 1/16$.
   The new puncture $g_l(w)$ at order $h$ therefore has a lift with
   modulus less than $1-(1-|v|)/4$. A
   [single square-root step](MandelbrotArea/RimReturnGapChronologyDebit.lean)
   gives the next projection with
   $$
         \rho(1-|v|)^2\le128(Q_h-Q_{h+1}).
   $$
   At all times $Q_h\ge\rho$ by shielding. Only omission of
   **earlier** roots is used. No estimate on their number is needed.
4. The quantity $W_l\exp(4096\cdot\mathrm{scaleCost}\cdot A Q_h/\rho)$
   [does not increase](MandelbrotArea/RimReturnGapChronologyAccount.lean)
   on these steps. Since $2rD_n\ge\epsilon$, taking a sufficiently
   small weight at the cutoff keeps $64W_l<rD_n$ all the way
   to $l=0$. This contradicts [`forced`](MandelbrotArea/RimReturnGapFoldForced.lean).

The constant $T$ can grow with $k$. The estimate leaves open a
concentration of the sum near the terminal index and slow changes
in the nearest center distance.

## A visit in the final part of the orbit from one in the first part

The estimate on the final interval gives two stronger implications
with no parameter gain or noncoverage hypothesis. Let $c$ have no
attracting cycle. Suppose $r=|P_n|$ and $r^2\le B\rho_n$. For fixed
$B,C\ge1$, [`Gap.Chronology.before`](MandelbrotArea/RimReturnGapChronologyReturn.lean)
gives $T\ge1$ with
$$
 \left[ 2(j+1)\le n,\ |P_j|\le Cr \right]
 \quad\Longrightarrow\quad
 \exists i<n,\quad n-i\le 2(j+1),\quad |P_i|\le Tr .
$$
If also $1\le C r D_j$, [`local_sum`](MandelbrotArea/RimReturnGapChronologyLocal.lean)
gives a second estimate with a possibly different constant $T$,
$$
    D_n<T\sum_{i\in I}\frac{r D_i}{2|P_i|},\qquad
    n-i\le 2(j+1) \quad(i\in I).
$$
Here every index has the same connected encounter property as
above for radius $(1+T)r$. In particular this second estimate
is relative to the final derivative even when $D_{n+1}$ is small.

For the first implication use [`retained`](MandelbrotArea/RimReturnGapSubperiodBound.lean)
to ensure $1\le C r D_j$ at a possibly earlier visit with adjusted
constants. If the last $2(j+1)$ iterates before $P_n$ all have modulus
at least $(1+T)r$, they give a first entrance at $P_n$ with clearance
$Tr$. The [two-sided packing estimate](MandelbrotArea/RimReturnGapCost.lean)
then gives [a univalent terminal chart](MandelbrotArea/RimReturnGapChronologyPassage.lean)
with derivative at least $Tr/\mathrm{price}$, where `Gap.price` is an
absolute constant. At the cutoff this gives $W\le r D_n\cdot\mathrm{price}/T$.
For the second implication use the earlier sum estimate for the
first $2(j+1)$ steps directly.

In either argument a small enough initial multiple of $r D_n$ ensures
$64W<r D_n$ for the whole remaining pullback by the projection estimate.
Since $rD_n$ is bounded above, $W_0$ would be arbitrarily small. But
the [final chart](MandelbrotArea/RimReturnGapChronologyReverse.lean)
through $c$ is univalent under $f^n$ and so omits all earlier
precritical points. One of these has distance at most
$\mathrm{scaleCost}\,C^2 r^2$ by the return at $j$. The quarter theorem
gives the contradiction.

Consequently for every fixed $m,k\ge1$ and $\delta>0$, if coverage fails,
then at all sufficiently late shielded times with
$(1+\delta)d_{k(n+1)-1}\le d_{n-1}$, both estimates hold on the
final fraction $m(n-i)\le n$. This removes the derivative floor
and extends the parameter range to all fixed multiples. See
[`last` and `last_coverage`](MandelbrotArea/RimReturnGapChronologyReturn.lean)
and [`relative` and `relative_coverage`](MandelbrotArea/RimReturnGapChronologyGains.lean).
These conclusions still allow many returns near both ends of the
orbit, with different constants for different choices of $m$.

## A visit within one earlier period and coalescence of short preimages

[`Gap.ProjectionRate.one`](MandelbrotArea/RimReturnGapDebitOne.lean)
removes the factor two from the time bound. For each $B,C\ge1$
there is $T\ge1$ such that if $c$ has no attracting cycle,
$r=|P_n|$, $r^2\le B\rho_n$, then for **every** $j<n$
$$
    |P_j|\le Cr\quad\Longrightarrow\quad
    \exists i<n,\qquad n-i\le j+1,\quad |P_i|\le Tr .
$$

### Quantitative estimate with an arbitrary earlier cutoff

Let $0<\rho$ be a lower bound for the distance from $c$ to any
preimage of zero of order $<n$. Let $k\ge16384$ be an integer,
$S=\mathrm{scaleCost}$, and $A\ge\max(256Sr,\rho D_n)$.
For a univalent chart $g$ at $P_{n-m}$ as in `Chronology.Strip`,
$m\le n$, let $H=f^m g$. Take a projection $F$ at $c$ for the
[punctured disk](MandelbrotArea/RimReturnGapChronologySpace.lean)
omitting preimages of zero of orders $<m$, with the outer radius
chosen as there using an upper bound on $|H|$. Then
[`Spacing.radius`](MandelbrotArea/RimReturnGapDebitRadius.lean)
gives
$$
             |H'(0)|\le A\left(\frac{|F'(0)|}{\rho}\right)^k.
$$
When $|P_i|\ge r+d$ for $n-m\le i<n$ with $d>0$,
`Spacing.interval` gives the same right side times `Gap.price`
as an upper bound on $d$.

The power estimate follows by induction on $n-m$. If $g(v)=c$,
the lift from $c$ gives
$1\le 4S (|F'(0)|/\rho)|v|$ by
[`Spacing.reaches`](MandelbrotArea/RimReturnGapDebitSpacing.lean).
Thus failure of the claimed inequality would give
$H(w)=0$ with $|w|<|v|/16$ by the quarter theorem.
The lift of $g(w)$ after recentering at $v$ has modulus
$t\le2|v|$ and $1-t\ge(1-|v|)/4$. Puncturing the projection
there multiplies its derivative norm by $q=2\sqrt t/(1+t)$.
The [ratio estimate](MandelbrotArea/RimReturnGapDebitRatio.lean)
gives $q^k\le b$, where $b$ is the fraction retained by the
univalent cut at $v$. For $|v|\le1/16$ use $q^2\le8|v|$.
Otherwise use $b\ge1/32$ and $1-b\le512(1-q)$.
A violation would therefore persist to $m=n$, where the
lifting property at $c$ rules it out.

For distinct preimages $x,y$ of orders $<m$, Schottky applied to
$(F-x)/(y-x)$ on the half disk gives
[`Spacing.pair`](MandelbrotArea/RimReturnGapDebitPair.lean)
$$
 d\le \mathrm{price}\,A
 \left(2112\frac{|x-c|}{\rho}
 \left(12+\left|\log\frac{|x-c|}{|x-y|}\right|\right)\right)^k.
$$
Here finite avoidance supplies a choice of $F$ mapping that
half disk into the punctured disk. Taking $y=0$ gives a
[direct logarithmic bound](MandelbrotArea/RimReturnGapDebitShort.lean)
for the single-period estimate when $|c|\le2$ and $S(Cr)^2\le1/8$.

### Removing the logarithmic factor

At a shielded $n$, take $\rho=r^2/B$ and $A=256SBr$.
[`Spacing.merge`](MandelbrotArea/RimReturnGapDebitMerge.lean) and
[`collapse`](MandelbrotArea/RimReturnGapDebitCollapse.lean) show that
for fixed $K\ge1,\epsilon>0$, if $|P_i|>Tr$ for $n-m\le i<n$ with
$T=T(B,K,\epsilon)$ large enough, all the preimages of zero of
orders $<m$ within $Kr^2$ of $c$ have pairwise distances $<\epsilon r^2$.

Apply this at $m=j+1$ with $|P_j|\le Cr$. The estimates
$r^2\le BS|P_j|^2$ and $|P_j|^2\le C^2 B\rho_j$ make the two
scales comparable. Coalescence excludes [two separated
disks](MandelbrotArea/RescaleCrowdDisks.lean) at any prescribed
scale factor at $j$. Thus [`Crowd.one_step`](MandelbrotArea/RescaleCrowdBound.lean)
gives a bound $|f^j(z)|\le K'r$ for $|z-c|\le M^2r^2$
with any fixed $M$ after increasing $T$. This is
[`ProjectionRate.slow`](MandelbrotArea/RimReturnGapDebitFast.lean).

If $2(j+1)>n$, the visit at $j$ itself suffices. Otherwise take
the earlier estimate `Chronology.before` with constant $M$. It
gives $|P_i|\le Mr$ for $n-i\le2(j+1)$. If $n-i>j+1$, the bound
on $f^j$ gives $|P_{j+i+1}|\le K'r$, within the last $j+1$
steps. These estimates do not yet exclude clusters of comparable
visits at both ends of a long orbit.

## The terminal chart and derivative sum for one earlier period

With the same hypotheses and a possibly larger constant $T$,
[`Gap.ProjectionRate.chart`](MandelbrotArea/RimReturnGapDebitChart.lean)
gives
$$
   |H'(0)|\le Tr
$$
for every `Chronology.Strip` of length at least $j+1$.
In particular, [`one_sum`](MandelbrotArea/RimReturnGapDebitSum.lean)
gives some finite $I$ with
$$
  \forall i\in I,\quad i<n,\quad n-i\le j+1,\qquad
  D_n < T\sum_{i\in I}\frac{rD_i}{2|P_i|}.
$$
Every $i\in I$ gives a connected encounter in the pullback of
$B(0,(1+T)r)$ at the reflected time $n-i-1$. No lower bound
on $D_j$ or $D_n$ is assumed beyond absence of attracting cycles.

For the chart bound, [two separated
branches](MandelbrotArea/RimReturnGapDebitRapid.lean) at $j$
already give the desired bound by finite avoidance and Schottky.
Otherwise `Crowd.one_step` bounds $|f^j|$ by $Kr$ on
$B(c,(3Ar)^2)$ with $A$ the constant from `ProjectionRate.one`.
Choose the visit $|P_l|\le Ar$, $n-l\le j+1$ given there. Move
the univalent chart forward to $P_l$. It [omits zero](MandelbrotArea/RimReturnGapDebitMove.lean)
and maps the quarter disk into $B(0,3Ar)$ by Koebe. Thus on
the quarter disk $f^{j-(n-l-1)}H$ is bounded by $Kr$.
Since $c$ has no attracting cycle, $H$ cannot map this disk
onto a set containing $B(0,2Kr)$. The
[quarter theorem](MandelbrotArea/RimReturnGapDebitBarrier.lean)
gives $|H'(0)|\le 16(2K+1)r$.

Finally `Chronology.short_prefix` bounds the increase of the
reciprocal chart derivative by the sum over the encounters.
Starting with a sufficiently large disk and using the new chart
bound gives the lower estimate on the sum. There is still no
uniform bound on the number of its terms.

## A single large term or small derivatives throughout an annulus

Fix $B,C\ge1$ and suppose $c$ has no attracting cycle, $r=|P_n|$,
$r^2\le B\rho_n$ and $j<n$ with $|P_j|\le Cr$.
A [contact](MandelbrotArea/RimReturnGapVisitHit.lean) of order
$h<n$ and radius $R$ is an analytic map $g$ on the unit disk with
$$
   f^h g(z)=P_n+Rz,\qquad g(0)=P_{n-h},\qquad
   g(v)=c\ \text{for some }|v|<1 .
$$
In particular $|P_h-P_n|=R|v|$.
[`Gap.ContactsAtScale.weak`](MandelbrotArea/RimReturnGapVisitWeak.lean)
gives $T=T(B,C)\ge1$ such that for every $d,\epsilon>0$ there is
$K>0$ with at least one of the following conclusions.

1. Some contact has $h\le j$, $R\le 2Tr$ and for $i=n-h-1$,
   $$
             |P_i|D_n\le KrD_i .
   $$
   Thus a single term $rD_i/(2|P_i|)$ is at least $D_n/(2K)$.
2. For every $T+d\le L\le 2T$ some contact has $h\le j$ with
   $$
      (L-d)r<|P_h-P_n|<R\le Lr,\qquad rD_h<\epsilon .
   $$
   The same annulus works for every mesh and derivative threshold.
   The constant $K$ in the first conclusion may depend on both.

### How the contacts are selected

The [disk radius bound](MandelbrotArea/RimReturnGapVisitPull.lean)
from `ProjectionRate.chart` excludes an inverse of $f^{j+1}$ through
$P_{n-j-1}$ on any disk $B(P_n,R)$ with $R>Tr$. The first failed
square-root step on that disk gives a contact of order $h\le j$.
For $i=n-h-1$ the [Koebe estimate](MandelbrotArea/RimReturnGapVisitRate.lean)
gives
$$
       |P_i|(1-|v|)^2 D_n\le 2R D_i .
$$
If the first conclusion fails for large enough $K$, the contacts
over radii $Tr<R\le2Tr$ must therefore have $|v|$ close to one.
Sampling enough distinct radii in each specified interval gives
many distinct contact orders there.

### Separation and area packing

If contacts occur at $h<l$ with radii $R,S$, then
[`Hit.order`](MandelbrotArea/RimReturnGapVisitOrder.lean) gives
$S\le|P_h-P_n|<R$. Indeed on the overlap the order-$h$ inverse
equals the order-$l$ inverse followed by $f^{l-h}$. The latter
composition omits $c$ since an intermediate univalent lift omits
zero. Comparing once more on overlapping disks, this time with
a local inverse of $f^l$ through $c$ at $P_l$, shows that
$|P_h-P_l|$ is at least that local inverse radius.

All iterates through time $n$ are [injective on a common disk](MandelbrotArea/RimReturnGapVisitCenter.lean)
$B(c,\delta r^2)$ with $\delta=\delta(B)>0$. Thus the quarter
theorem gives $|P_h-P_l|\ge\delta r^2 D_l/4$. In particular
only a bounded number of the sampled contacts can have
$rD_l\ge\epsilon$, proving the second conclusion.

There is a [two-sided estimate](MandelbrotArea/RimReturnGapVisitSpace.lean)
for contacts at any radii. A contraction on an inner disk would give
an attracting cycle, so
$$
   \delta r^2 D_h\le32|P_h-P_l|+8\delta r^2 D_l
                  \le64|P_h-P_l|.
$$
Consequently `ContactsAtScale.square` gives
$\sum_h(rD_h)^2\le K(B,A)$ over any set of contact orders with
$|P_h-P_n|\le Ar$.

[`window` and `coverage`](MandelbrotArea/RimReturnGapVisitWindow.lean)
apply the alternative under failure of coverage and a fixed gain
$(1+\gamma)d_{k(n+1)-1}\le d_{n-1}$, at every sufficiently late
shielded $n$. One may require $m(h+1)\le n+1$ in both conclusions
for any fixed $m$. For infinitely renormalizable parameters, the [projection
gap](#application-to-reflected-derivatives) now rules out the second
possibility with a suitable choice of $d,\epsilon$.

## Signed derivative sums at the contact angles

Continue to write $P_j=f^j(c)$, $D_j=|(f^j)'(c)|$, $r=|P_n|$.
Write $d_j^*=(f^j)'(c)$ for the complex derivative. Use
$$
 W_j=\frac{d_j^*}{2P_j},\qquad
 S_{q,n}=\sum_{k=q}^{n-1} W_k,\qquad
 V_{q,n}=\sum_{k=q}^{n-1}|W_k|^2 .
$$
These [partial sums](MandelbrotArea/RimReturnGapMomentShift.lean)
use the signed moments from [Rescaling](Rescaling.md#signed-sums-and-the-location-of-preimages).

Fix a contact of order $h$ at radius $R$ as above and put $i+1=n-h$.
For $0<\delta\le1$ suppose
$$
        16 V_{i,n}\le (\delta^2 D_n/R)^2 .
$$
[`Gap.ReverseMoment.fits`](MandelbrotArea/RimReturnGapMomentMatch.lean)
then gives
$$
\begin{aligned}
 (1-\delta-2\delta^2)R &\le |P_h-P_n|<R,\\
 (1-\delta)R|S_{q,n}| &< D_n \quad (i+1\le q\le n),\\
 (1-\delta)|d_n^*+(P_h-P_n) S_{q,n}|
    &\le(\delta+4\delta^2) D_n \quad\text{for some } i+1\le q\le n.
\end{aligned}
$$
The strict upper bound on $|P_h-P_n|$ follows from the contact condition.
The final inequality locates a complex partial sum in the direction
specified by the actual contact.

Put $z_k=(f^{k-i-1}(z)-P_k)/d_k^*$, so $z_{k+1}=z_k(1+W_k z_k)$.
For $\epsilon=\delta^2 D_n/R$, [reciprocal summation](MandelbrotArea/RimReturnGapMomentChain.lean)
on $q\le k<n$ gives
$$
 \epsilon |z_n^{-1}+S_{q,n}-z_q^{-1}|\le 2 V_{q,n}
$$
whenever $z_q\ne0$ and $|z_k|\epsilon\le1$ on this interval.
At $z=P_{i+1}$ every displacement vanishes and at $z=c$ we have
$-4W_i z_{i+1}=1$. Take the path $z=g(tv)$ in the contact chart.
The maximum of $|z_k|\epsilon$ for $i+1\le k\le n$ attains $1$
somewhere on this path by [continuity](MandelbrotArea/RimReturnGapMomentCross.lean).
Use an index $q$ attaining the maximum there. Then
[`contact`](MandelbrotArea/RimReturnGapMomentContact.lean) gives
$|d_n^*+t(P_h-P_n)S_{q,n}|\le 2\epsilon t|P_h-P_n|$ for this $0<t\le1$.

For $z=g(x)$ with $0<|x|\le1-\delta$, all the displacements satisfy
$0<|z_k|\epsilon\le1$ by [univalence and growth](MandelbrotArea/RimReturnGapMomentTube.lean).
If $(1-\delta)R|S_{q,n}|\ge D_n$, put $x=-d_n^*/(R S_{q,n})$.
Then $z_n^{-1}+S_{q,n}=0$, contradicting the reciprocal estimate.
This [upper bound](MandelbrotArea/RimReturnGapMomentUpper.lean) allows
replacing $t$ by $1$ at the stated cost.

[`window`](MandelbrotArea/RimReturnGapMomentWindow.lean) gives
$T=T(B,\gamma,k,m)\ge1$ under failure of coverage. At every sufficiently
late shielded $n$ with $(1+\gamma)d_{k(n+1)-1}\le d_{n-1}$, take
**any** $R>Tr$, $0<\delta\le1$ satisfying
$$
    16 V_{n-\lfloor(n+1)/m\rfloor,n}\le (\delta^2 D_n/R)^2 .
$$
The three conclusions then hold at some contact order $h$ with
$m(h+1)\le n+1$. Here $m,k\ge1$ are fixed integers. The criterion
`coverage` uses failure of this angular constraint at arbitrarily late
gains. The required failures with small sums of squares remain open.

There is also a [transfer estimate](MandelbrotArea/RimReturnGapVisitSlope.lean)
without a sum assumption. If $a<b$ are contact orders at radii
$R\ge 2R'$ respectively, `ContactsAtScale.Hit.transfer` gives
$$
 D_n D_{b-a}\le16D_{n-a}D_b,\qquad
 D_n|P_{b-a}-P_{n-a}|\le2R D_{n-a}.
$$
The chart for $a$ contains both $P_{n-a}$ and $P_{b-a}$ in the
image of its closed half disk.

## Early visits and derivatives on every precritical orbit

Here $P_i=f^i(c)$, $D_i=|(f^i)'(c)|$, $r=|P_n|$, $c$ has no
attracting cycle and $r^2\le B\rho_n$ as before. Select any sequence
of such $n$ tending to infinity. This can include a prescribed gain
or any other condition on $n$.

[`Gap.TimeGap.Often.iff`](MandelbrotArea/RimReturnGapTimeEquivalent.lean)
makes the following properties equivalent. The fixed factor $T\ge1$
can differ from one property to another. Each must hold for every
integer $m\ge1$ along arbitrarily late indices in the sequence.

1. Some $i$ satisfies $m(i+1)<n+1$ and $|P_i|\le Tr$.
2. Some $i<n$ satisfies $m(n-i)<n+1$ and $|P_i|\le Tr$.
3. Some pair $i<j\le n$ satisfies $m(j-i)<n+1$ and
   $\max(|P_i|,|P_j|)\le Tr$.

The [fixed-factor count test](MandelbrotArea/RimReturnGapTimeUniform.lean)
shows that unboundedly many visits $i\le n$ to $|P_i|\le Tr$ at
**one** fixed factor also imply these properties. For every $m$
one can require more than $m$ visits and property 1 at the same $n$.

For 1 to 2 use `ProjectionRate.one`. For 3 to 1 use the following
[contact implication](MandelbrotArea/RimReturnGapTimePair.lean)
for every $i<j$ and $R>0$,
$$
  4|P_i|^2D_j < R D_{i+1}
  \ \Longrightarrow\
  \text{a contact at }j\text{ of order }h\text{ with }h+1\le j-i
  \text{ over radius }R .
$$
Indeed, pull the disk centered at $P_j$ back toward $P_{i+1}$.
If there is no earlier obstruction the displayed inequality and
the quarter theorem put $c$ inside this last inverse image.

If $D_{i+1}$ has a uniform positive lower bound at the first visit
of each pair, the [slope bound](MandelbrotArea/RimReturnGapTimeScale.lean)
$rD_j\le C(B,T)$ lets us use $R=Lr$ with $L$ fixed. The contact
gives 1 by $|P_h|\le |P_j|+R$. If $D_{i+1}$ can tend to zero, apply
[`LocalCubic.fraction`](MandelbrotArea/LocalCubicReturn.lean) to
obtain property 1 already with $16T$. The finite version
[`backward`](MandelbrotArea/RimReturnGapTimeNeighbors.lean) handles
both cases simultaneously.

If property 1 fails, [`branches`](MandelbrotArea/RimReturnGapTimeFree.lean)
gives an equivalent description. For any $T\ge1$ there is a fixed
$m\ge1$ so that at all sufficiently late selected $n$, the disk
$B(P_n,Tr)$ pulls back univalently through $P_i$ whenever $i\le n$
and $m(n-i)<n+1$.

### Precritical segments of any length up to the period

Under this same failure, [`landing`](MandelbrotArea/RimReturnGapTimeLanding.lean)
gives a derivative bound on **arbitrary** precritical segments. For
any fixed $T,K\ge1$ there is $D\ge1$ so that at all sufficiently late
selected $n$, let
$$
      f^i(x)=y,\qquad f^k(y)=0,\qquad k+i\le n+1,
      \qquad \max(|x|,|y|)\le Tr .
$$
Then
$$
 K^{\#\{j<i:|f^j(x)|\le Tr\}}\le D\, |(f^i)'(x)|.
$$
The base $K$ may be chosen arbitrarily large with a different constant
$D$ and threshold each time. The precritical points need not be on the
critical orbit.

* Choose $m$ so that all $h$ with $m(h+1)<n+1$ have
  $|P_h|>(16(T+1)+8KT)r$. Any return from $|x|\le Tr$ to
  $|y|\le Tr$ in $a>0$ steps with $ma<n+1$ admits a univalent
  inverse on $B(y,4KTr)$. This inverse omits zero, giving
  [expansion by at least $K$](MandelbrotArea/RimReturnGapTimeAll.lean).
* For longer intervals use [`avoid`](MandelbrotArea/RimReturnGapTimeAvoid.lean).
  Whenever $h+k\le n$ and $f^k(y)=0$, we have
  $|P_h-y|\ge\delta r^2 D_h$ with $\delta>0$ depending only on $B$.
  This follows by the quarter theorem on the common disk of injectivity
  through time $n$ and the exclusion of precritical points by shielding.
  When $|y|\le Tr$ and $|P_h-y|<r$, the choice of $m$ and
  `LocalCubic.fraction` give $4096m^3D_{h+1}\ge1$. Thus in every
  case $|P_h-y|\ge\eta r$ for a fixed $\eta>0$.
  This gives a [univalent inverse](MandelbrotArea/RimReturnGapTimeClear.lean)
  on $B(y,\eta r)$, and so expansion by at least $\eta/(4T)$
  on every such return, with no length bound beyond the total period.
* There are at most $m$ long intervals. The
  [product proof](MandelbrotArea/RimReturnGapTimeProduct.lean)
  records the loss on a segment of length $i$ using the integer
  $\lfloor mi/(n+1)\rfloor$.

The alternative of very early visits remains possible. In its absence,
the estimates still allow many precritical points with large derivatives.

Moreover, if $y=0$ and $|(f^i)'(x)|\le A$ for fixed $A\ge1$,
[`spacing`](MandelbrotArea/RimReturnGapTimeSpacing.lean) gives
$m\ge1$ such that $m(b-a)\ge n+1$ for every pair of visits
$0\le a<b\le i$ of this precritical orbit to $|z|\le Tr$.
The parts before and after $[a,b]$ each have a uniform positive
derivative lower bound. Hence the middle section has a
[uniform upper bound](MandelbrotArea/RimReturnGapTimeCap.lean),
excluding arbitrarily short intervals by expansion.

### The particular factor twelve

[`supply`](MandelbrotArea/RimReturnGapTimeSupply.lean) shows that
at an infinitely renormalizable parameter the absence of property 1
along even a single infinite sequence of shielded times implies
`Landing.Supply c A` for some $A>0$, with the specific comparison
constant $12$. In fact it suffices to exclude an early return to
$|z|\le32\cdot10^{60}r$ at a single fixed fraction for arbitrarily
late shielded $n$. This gives a positive lower bound on the derivative
at the [predecessor](MandelbrotArea/RimReturnGapTimeComparable.lean)
needed in [`Landing.bridge`](MandelbrotArea/LandingBridge.lean).
If this supply fails, [`no_supply` and `all_last`](MandelbrotArea/RimReturnGapTimeSupply.lean)
therefore force 1 and 2 at **every** sufficiently late shielded $n$
for each fixed $m$, retaining a common radius factor.

## Uniform approach to the identity if the factor twelve fails

The following results are in `Gap.RigidReturn`. For a fixed chart
parameter $0<\eta<1$, [`uniform_on_disk`](MandelbrotArea/RimReturnGapRigidLimit.lean)
gives $T\ge1$ and $0<\kappa<1$ with this property. Suppose
`InfiniteReturns c` and no `Supply c A` holds for any $A>0$.
For any cofinal family of samples `Guided c n k L η`, there is a
single $\alpha>0$ such that for every $\epsilon>0$, arbitrarily
late samples in that family admit $0<m<i\le k+1$, $q=i-m$ with
$
 |P_m-c|\le(2T^2+1)L^2,\qquad D_i\le\epsilon,\qquad
 \sup_{|z-P_m|\le\alpha L^2}|f^q(z)-z|\le\epsilon L^2.
$
Here $q$ has a shorter guide `Guided c n' (q-1) W κ` with $W\le L$.
The [`Patch`](MandelbrotArea/RimReturnGapRigidPatch.lean)
also provides a univalent inverse through $P_m$ over the disk
of radius $512\alpha L^2$ at $P_i$.
[`alternative`](MandelbrotArea/RimReturnGapRigidLimit.lean)
uses `guided_samples` to supply the initial family unconditionally
at infinitely renormalizable complex parameters.

### Why an entire disk occurs

1. At a late guided sample choose the [marked orbit](MandelbrotArea/RimReturnGapRigidMark.lean)
   $Y_j=f^j(y)$ ending at $Y_k=0$. Its minimum
   $r=\min_{j<k}|Y_j|$ satisfies
   [$L/2\le r\le TL$](MandelbrotArea/RimReturnGapRigidMinimum.lean).
   For each $1\le t\le2$, take the first $Y_j$ with
   $|Y_j|\le\sqrt{t}r$. The suffix is admissible for the factor
   twelve, hence its derivative must become uniformly large. The
   [first entrance estimate](MandelbrotArea/RimReturnGapRigidFirst.lean)
   makes $D_jL$ and $(\sqrt{t}r-|Y_j|)/L$ uniformly small.
   By [`weak`](MandelbrotArea/RimReturnGapRigidWeak.lean), for every
   $\theta>0$ at every sufficiently late sample the radii therefore
   satisfy
   $
     \forall t\in[1,2]\quad\exists j'\le k+1,\qquad
      D_{j'}\le\theta,\quad \big||P_{j'}-c|-tr^2\big|\le\theta L^2 .
   $

2. The [descent](MandelbrotArea/RimReturnGapRigidDescent.lean)
   retains both bounds on the radius. Choose a small $\beta>0$.
   [`improve`](MandelbrotArea/RimReturnGapRigidRefine.lean)
   either produces an approximate fixed point $P_m$ of $f^q$
   at the required radius with a regular patch of size $\beta$,
   or gives $j''<q\le j'$ with $D_{j''}\le1024\beta$ and radial
   error at most $(\epsilon'+16\beta)L^2$ for a prescribed
   $\epsilon'>0$. Both alternatives give a label for $q$.

3. If an entire subinterval yields regular patches, the
   [radial mesh](MandelbrotArea/RimReturnGapRigidGrid.lean)
   supplies separated points. A [finite covering](MandelbrotArea/RimReturnGapRigidColor.lean)
   and the bound on labels give many points in a single small disk
   for the same $q$. Interpolate $f^q-\mathrm{id}$ at those points.
   Each [division](MandelbrotArea/RimReturnGapRigidDivide.lean)
   subtracts the sample value and divides by the displacement in
   units of the disk radius. On the full disk each division costs
   a bounded factor by the maximum principle. On the small disk
   reconstruction yields geometric decay. This gives
   [`many_small`](MandelbrotArea/RimReturnGapRigidSmall.lean)
   and [`cluster`](MandelbrotArea/RimReturnGapRigidCluster.lean).

4. Otherwise every radial target has a nearby target in the
   second alternative. [`stage`](MandelbrotArea/RimReturnGapRigidStage.lean)
   recovers the whole interval at the cost of a larger tolerance,
   adding a strictly shorter label for each target. By the
   [finite bound](MandelbrotArea/RimReturnGapRigidFinite.lean)
   this process terminates even with requested accuracy depending
   arbitrarily on the disk radius. This permits choosing $\alpha$
   before $\epsilon$ in `uniform_on_disk`.

The next argument treats the case when the disk stays away
from the critical value. It needs no lower bound on $q/k$.

## Elimination of the no-supply alternative

[`Gap.RigidReturn.Extension.supply`](MandelbrotArea/RimReturnGapExtendSupply.lean)
proves for **every complex parameter** satisfying `InfiniteReturns c`
that there is an $A>0$ with `Supply c A`, using exactly the comparison
factor twelve. Thus the second alternative in the
[landing argument](Landing.md) is unnecessary. For the coverage
inequality the simultaneous obstructions `Synchronized c A` remain.

### Propagation of an approximate identity

Fix a guided sample. Say a point $x$ is free at level $\delta$ for
depth $q\le k+1$ if every $P_j$ with $j<q$ and $D_j\le\delta$
lies farther than $\delta L^2$ from $x$.

* Suppose $x$ is free. Consider any connected preimage piece through
  $x$ whose $f^q$ image lies within $\delta L^2/4096$ of $x$.
  [`one`](MandelbrotArea/RimReturnGapExtendObstacle.lean)
  gives a single possible obstructing value for all inverse disks
  of radius at most $\delta L^2/4096$ based on that piece.
  Indeed, failure of the inverse based at $z$ gives a critical
  value $P_j$ in the target disk with $j<q$ and $D_j>\delta$.
  The [crossing bound](MandelbrotArea/RescaleBlocker.lean)
  forces $f^{q-j}(z)$ within $L^2/128$ of $c$. Otherwise the
  pullback reaching $c$ is too wide. By the
  [quarter theorem and connectedness](MandelbrotArea/RimReturnGapExtendAttached.lean)
  $f^{q-j}(x)$ also lies in that closed disk. Two such indices
  would force a return between points of this disk, contradicting
  [`escape`](MandelbrotArea/RimReturnGapExtendUnique.lean).
* A sufficiently accurate approximation $f^q\simeq\mathrm{id}$
  on any fixed relative disk about $x$ propagates to the entire
  disk of radius $\delta L^2/16384$ there.
  [`step`](MandelbrotArea/RimReturnGapExtendStep.lean)
  bounds the derivative by two, uses the inverse disk for a forward
  bound and [interpolates](MandelbrotArea/RimReturnGapExtendDouble.lean)
  to double a small disk. Follow a
  [ray away from the exceptional value and a complete circle](MandelbrotArea/RimReturnGapExtendBridge.lean).
  The number of steps is [uniformly bounded](MandelbrotArea/RimReturnGapExtendWalk.lean).
  The [maximum principle](MandelbrotArea/RimReturnGapExtendExpand.lean)
  fills the circle, so the exceptional value no longer matters.
* If the approximate identity starts on a disk centered on a
  circle around $c$ of radius $R\le TL^2$ and the entire circle
  is free, apply this argument a bounded number of times around
  the circle. Another maximum principle would give
  $|P_q-c|\le L^2/2$, whereas $|P_{q-1}|\ge L$.
  Consequently [`circle`](MandelbrotArea/RimReturnGapExtendAcross.lean)
  gives $j<q$ with $D_j\le\delta$ and
  $\big||P_j-c|-R\big|\le\delta L^2$. The required starting
  accuracy depends only on $T,\delta$ and the relative disk radius.

### Why the descent terminates

[`not_rich` and `not_net`](MandelbrotArea/RimReturnGapExtendFinite.lean)
exclude uniformly dense weak derivative radii, contradicting
`RigidReturn.weak` under the no-supply assumption.
In `not_rich` the targeted radii squared are
$(\xi+t\mu)L^2$ for $1\le t\le2$, with $\mu$ bounded below,
$\mu\le T$ and $\xi+2\mu\le T$. At every target one records a
witness $j$ and a set of longer labels, which may depend on $t$.

The [induction step](MandelbrotArea/RimReturnGapExtendDescent.lean)
adds a label in **both** alternatives. If failures are dense enough
the earlier descent applies on the same interval. Otherwise a
[subinterval gives a regular return](MandelbrotArea/RimReturnGapExtendBand.lean)
with its own label $q$ and all the previously recorded longer ones.
[`reverse`](MandelbrotArea/RimReturnGapExtendReverse.lean)
then applies `circle` on a narrower interval of radii just inside
$|P_m-c|$. Each new witness has $j<q$. The proof chooses the
tolerance for the same interval first, determining the width of
the narrower interval. It then chooses the tolerance for the
narrower interval, followed by the required accuracy of the
regular return. The finite label bound completes the induction.

### Arbitrarily prescribed comparison factor

The same argument gives a stronger result.
[`Gap.RigidReturn.Factor.uniform`](MandelbrotArea/RimReturnGapFactorUniform.lean)
proves that for **every** $B>1$ there exists an $A>0$ working
simultaneously for all complex $c$ satisfying `InfiniteReturns c`.
There are arbitrarily small precritical $z$ of depth $q>0$ with
$
  |(f^q)'(z)|\le A,\qquad |z|\le B|f^i(z)|\quad (i<q).
$
In particular `Factor.twelve` gives an absolute $A$ in `Supply` and
`Factor.synchronized` gives one absolute $A$ in the remaining
necessary condition `Synchronized c A` if coverage fails.

At each guided sample `Factor.guided` gives such a point with
$q\le k+1$ and $L/2\le|z|\le TL$, with constants depending on
$\eta,B$. For the marked orbit $Y_j$ ending at zero, consider a
preimage $x$ with $f(x)=Y_0$. Use $x$ directly if admissible.
Otherwise put $r=\min_{j<k}|Y_j|$, so $L/2\le r\le TL$.
Choose $\alpha=\min(1/2,(B-1)/2)$ and target radii
$\sqrt{1+t\alpha}\,r$ for $1\le t\le 2$.
[`absent`](MandelbrotArea/RimReturnGapFactorThin.lean) gives a
target at which no approximation by weak derivatives is possible.
By [`entry`](MandelbrotArea/RimReturnGapFactorEntry.lean) the first
entrance at that radius has $D_iL$ bounded below by a positive
constant. Thus the [suffix starting at $Y_i$](MandelbrotArea/RimReturnGapFactorMarked.lean)
has a bounded derivative and satisfies the chosen comparison factor.

## Uniform holes in the finite critical orbit

These estimates hold for every complex `InfiniteReturns c`.
Write $r=|P_n|$ and suppose $r^2\le B\rho_n$ with $B\ge1$.
This is the shielding hypothesis. Fix $T\ge1$.

* For every $R>0$ there is $\epsilon>0$ depending only on $B,T,R$
  such that for every $|x|\le Tr$, some $Rr\le d\le2Rr$ satisfies
  $
     \big||P_j-x|-d\big|>\epsilon r\quad (j\le n).
  $
  See [`Gap.RigidReturn.Sweep.hole`](MandelbrotArea/RimReturnGapSweepHole.lean).
  [`Sweep.empty`](MandelbrotArea/RimReturnGapSweepEmpty.lean)
  gives the underlying result for any real-valued $1$-Lipschitz test.
* For every $\delta>0$ there is a finite $M=M(B,T,\delta)$ such
  that [`Sweep.count`](MandelbrotArea/RimReturnGapSweepHole.lean) gives
  $
     \#\{j\le n: |P_j|\le Tr,\ D_{j+1}\ge\delta\}\le M.
  $
  Both statements concern all shielded samples. The count leaves
  open the possibility of many visits with small $D_{j+1}$.

### Why the holes exist

[`Extension.Base`](MandelbrotArea/RimReturnGapExtendBase.lean) keeps
three properties with $L=\alpha(B)r$. We have $L>0$, $|P_i|\ge L$
through time $n$, and $f^n$ is injective on $B(c,L^2/4)$ where each
$f^i$, $i\le n$, omits zero. The [shorter label bound](MandelbrotArea/RimReturnGapExtendSpacing.lean)
uses the later of two precritical depths to separate the associated
roots. These hypotheses suffice for `Extension.circle` and
`Extension.not_rich`. Thus for any fixed $T\ge1$ and $0<\beta\le1$,
[`Sweep.no_disk`](MandelbrotArea/RimReturnGapSweepDisk.lean)
gives a uniform $\theta>0$ with
$
  \sup_{|z-x|\le\beta L^2/32}|f^q(z)-z|>\theta L^2,\qquad
    1\le q\le n+1,\quad L^2\le|x-c|\le TL^2 .
$
Otherwise the argument around nearby circles would give an
interval of forbidden weak critical radii.

* To exclude a dense Lipschitz projection of weak visits, repeat
  the label descent retaining the [planar position](MandelbrotArea/RimReturnGapSweepPoint.lean).
  Track each $z$ with $L\le|z|\le TL$ through the target $f(z)$.
  Within a small cluster, separated test values imply separation of
  $z,w$ and hence of $f(z),f(w)$ since $|z+w|\ge L$.
  [Interpolation](MandelbrotArea/RimReturnGapSweepBand.lean)
  contradicts `no_disk` if a whole subinterval has regular patches.
  [`Sweep.sparse`](MandelbrotArea/RimReturnGapSweepSparse.lean)
  follows by exhausting all the shorter labels.
* For the strong visits $j<n$ use the family of maps $f^{j+1}$
  on $B(c,L^2/64)$. Their images for $|P_j|\le TL$ lie in the
  disk $B(c,2T^2L^2)$ up to the boundary. If two such maps are
  uniformly close on the smaller central disk, the
  [quarter theorem](MandelbrotArea/RimReturnGapSweepSeparate.lean)
  for the first, with derivative at least $\delta$, contradicts
  `no_disk` for their time difference. The [finite sampling bound](MandelbrotArea/RimReturnGapSweepCompact.lean)
  therefore proves [`Sweep.strong`](MandelbrotArea/RimReturnGapSweepStrong.lean).
  Remove the finitely many strong test values from the gap for the
  weak ones to obtain `Sweep.empty`.

### Application to reflected derivatives

The second alternative in
[the contact estimate](#a-single-large-term-or-small-derivatives-throughout-an-annulus)
is now excluded at suitable fixed $d,\epsilon$. Indeed
[`Sweep.shielded`](MandelbrotArea/RimReturnGapSweepShielded.lean)
applies the weak projection gap to $z\mapsto|z-P_n|$.
Consequently [`Sweep.large`](MandelbrotArea/RimReturnGapSweepSingle.lean)
gives a single large reflected term whenever $j<n$ and $|P_j|\le Cr$,
with constants depending only on $B,C$. Under failure of coverage
and the fixed cumulative gain described there, `Sweep.single` gives
such a term even with $m(h+1)\le n+1$ for any prescribed $m$.
The individual term has yet to be excluded or used to produce
the required parameter estimates.

## Earlier weak visits near a prescribed orbit point

Let $r=|P_k|$ with $r^2\le B\rho_k$, and let $c$ satisfy
`InfiniteReturns c`. Write $E_i=D_{i+1}$ as above. Fix $B,T\ge1$,
an integer $q\ge1$ and $\epsilon>0$. There is a uniform
$\theta>0$ such that **every** $n\le k$ with $|P_n|\le Tr$ and
$E_n\le\theta$ has an earlier or equal $j$ satisfying
$
   q(j+1)\le n+1,\qquad E_j\le\epsilon,\qquad
   |P_j-P_n|\le\epsilon r,\qquad |P_{j+1}-P_{n+1}|\le\epsilon r^2 .
$
See [`Sweep.Packet.shielded`](MandelbrotArea/RimReturnGapPacketFraction.lean).
The derivative threshold depends on the requested fraction and
accuracy. No gain assumption is needed. The first distance keeps
track of the side of zero. In particular a uniformly separated target
through some fixed fraction of the time gives a positive derivative
floor, even if the separation excludes only weak visits.

### How to halve the time

Write $L=\alpha(B)r$ as for `Extension.Base`. Index the visits by
the time after squaring, so $u=n+1$, and use
$
 d(i,j)=\max\{|P_i-P_j|,L|P_{i-1}-P_{j-1}|\}
$
for positive indices.

* At a [first obstruction](MandelbrotArea/RimReturnGapPacketSide.lean)
  of depth $m>0$ at $P_i$, with $|P_m-P_i|<L^2$, the inverse for
  the final step joins $P_{i-1}$ to $P_{m-1}$ over the segment
  between $P_i$ and $P_m$. If the lift reached distance $L$ from
  $P_{i-1}$, the other factor in the difference of squares would
  have modulus at least $L$. Thus $d(m,i)=|P_m-P_i|$.
  [`earlier`](MandelbrotArea/RimReturnGapPacketStep.lean) gives
  $D_m\le8D_i$ and $d(m,i)\le8T^2 D_i L^2$ for $|P_i-c|\le T^2L^2$
  and $16T^2 D_i\le1$.
* Consequently for any fixed $N$ a sufficiently weak visit gives
  a [chain](MandelbrotArea/RimReturnGapPacketChain.lean) of more
  than $N$ such near returns. First [minimize](MandelbrotArea/RimReturnGapPacketRecord.lean)
  $d(i,u)+2C D_i L^2$ over $1\le i\le u$, where $C$ is the cost
  of the chain. At the minimizing time $a$, all chain indices $i$
  satisfy $D_a\le2D_i$ by the triangle inequality.
* Assume there is no nearby weak visit by time $u/2$. All chain
  indices then exceed $u/2$. The [blocked inverse estimate](MandelbrotArea/RimReturnGapPacketStep.lean)
  gives a univalent inverse from $P_j$ through $P_i$ on a disk of
  fixed radius $\delta L^2$ for every $i<j$ among these indices
  and $a$. A failure would supply a nearby weak index below
  $j-i\le u/2$. By `Rotor.inverse_ratio` we now have $D_i\le8D_a$.
* From the earliest chain position, all the
  [forward maps](MandelbrotArea/RimReturnGapPacketForward.lean)
  are univalent on the same disk of radius $\delta L^2/64$ with
  derivative modulus at least $1/16$ and bounded image on the
  scale $L^2$. The [uniform count](MandelbrotArea/RimReturnGapPacketCount.lean)
  for these maps again follows by finite sampling, the quarter
  theorem and `Sweep.no_disk`. Choosing $N$ equal to that count
  proves [`half`](MandelbrotArea/RimReturnGapPacketHalf.lean).
  Iteration gives the stated time fractions.

## Decomposition into a strong prefix and a reflected visit

Suppose $r=|P_n|$, $r^2\le B\rho_n$ with $B\ge1$, and
`InfiniteReturns c`. For any $C\ge1$, let $j<n$ satisfy $|P_j|\le Cr$.
[`Sweep.split`](MandelbrotArea/RimReturnGapSweepSplit.lean)
gives $T\ge1$ and $\delta>0$ depending only on $B,C$. One can find
$m\le j$ and $i$ such that
$
  (m+1)+(i+1)=n+1,\qquad
  \max(|P_m|,|P_i|)\le Tr,\qquad E_m\ge\delta,\qquad
  \delta E_n\le E_i,\quad\delta E_i\le E_n .
$

* At a [fixed cumulative gain](MandelbrotArea/RimReturnGapSweepWindow.lean)
  from $d_{n-1}$ through $d_{k(n+1)-1}$ under failure of coverage,
  `Sweep.fixed_gain` allows $q(m+1)\le n+1$ for every prescribed
  integer $q$ and all sufficiently late such $n$. In this case
  $T,\delta$ may depend on $q$, $k$ and the gain. See also
  `Sweep.split_coverage`.
* At a sufficiently weak return `Sweep.weak_split` gives the same
  short prefix for each $q$ with $T,\delta$ independent of $q$.
  Only the derivative threshold depends on $q$ at fixed $B$.
  This uses `Packet.shielded` with $C=2$.
* More generally [`Sweep.finite`](MandelbrotArea/RimReturnGapSweepFinite.lean)
  works at **all** $n\le k$ with $|P_n|\le C|P_k|$ in a single
  shielded sample at $k$. There is a set of at most $M$ possible
  prefix indices $m$ for all the decompositions, all with
  $E_m\ge\delta$. One may require $q(m+1)\le n+1$ after excepting
  $N(q)$ visits. The bounds $T,\delta,M$ depend only on $B,C$.
  The exceptional count uses `Sweep.count` at the derivative
  threshold for the early weak visits.

### The complementary derivative

Use [`Sweep.deep`](MandelbrotArea/RimReturnGapSweepDeep.lean)
to take a radius $4r\le R\le Ar$ avoiding all the values $P_l$,
$l\le n$, by a fixed relative margin $\epsilon R$ on the circle
centered at $P_n$. The first obstruction over that disk has
depth $m\le j$ and inverse $g$ with $g(0)=P_{n-m}$, $g(v)=c$ and
$|v|\le1-\epsilon$. The quarter theorem at $v$ gives
$\epsilon\le64R D_m$, since otherwise $f^{m+1}$ sends $B(0,4R)$
into $\overline B(0,2R)$ and creates attraction. This and the
uniform floor for $|P_m|$ give the lower bound for $E_m$.

[Distortion between $0$ and $v$](MandelbrotArea/RimReturnGapSweepCarry.lean)
now gives
$
  \epsilon D_m E_i\le8D_n,\qquad \epsilon^3D_n\le 2D_m E_i .
$
The upper bound on $r D_m$ follows from `PhaseTube.Scale.slope`
because $|P_m|\le(A+1)r$. The two estimates thus compare
$E_i$ to $E_n$. Finally $|P_i|^2\epsilon^2D_n\le R E_i$ by growth
of $g$, which gives $|P_i|\le32R/\epsilon^2$.

These conclusions allow arbitrarily many weak visits with the
same short prefix length. An argument excluding the remaining
gain patterns or controlling the nearby components is still needed.

## Inverse branches at weak visits

[`Sweep.Branches.terminal`](MandelbrotArea/RimReturnGapBranchesVisit.lean)
gives a stronger conclusion about **the actual inverse branch** of
a terminal segment. Let $r=|P_k|$ with $r^2\le B\rho_k$, and suppose
`InfiniteReturns c`. Fix $B,T\ge1$, $\epsilon>0$ and $q\ge1$.
For some uniform $\theta>0$, whenever $n\le k$,
$|P_n|\le Tr$ and $E_n\le\theta$, the following holds.

* If $m\le n$ and $f^m$ has an inverse on $B(P_n,\epsilon r)$
  taking $P_n$ to $P_{n-m}$, then $q(m+1)<n+1$.
  Thus `Branches.encounter` gives a contact of depth $m$ with
  $q(m+1)<n+1$ on every such disk or larger disk.
* At $k=n$, [`Branches.matched`](MandelbrotArea/RimReturnGapBranchesMatched.lean)
  gives a choice of radius $R$ with $\eta r\le R\le\epsilon r$.
  The inverse over $B(P_n,R)$ of depth $m$ meets $c$ at relative
  radius at most $1-\eta$. Moreover $\eta\le E_m\le\epsilon$
  and the preceding `Split` holds with lower factor $\eta$ and
  upper size factor $T'$. Both $\eta$ and $T'$ depend only on
  $B,\epsilon$. Again $q(m+1)<n+1$ and the smallness threshold
  for $E_n$ may depend on $q$.

### Descent on one inverse branch

Let $g$ parametrize a branch of $f^m$ over $B(x,R)$. Call $i$
[carried by this branch](MandelbrotArea/RimReturnGapBranchesCompatible.lean)
if $m\le i$ and $g$ takes $P_i$ to $P_{i-m}$ in the disk coordinates.
When the actual obstruction at $P_i$ has depth $j$ and $P_j$
is inside the same disk, then $j$ is also carried. If $j<m$, the
branch would lift past the critical point on the intersection of
the two disks. Otherwise the two lifts of depth $m$ agree on that
intersection by analytic continuation.

1. [`Branches.chain`](MandelbrotArea/RimReturnGapBranchesChain.lean)
   retains the common inverse during descent. Minimize the weighted
   cost used for `Packet.half` over **carried indices**. If all the
   newly obtained visits are in the last $m$ steps, the common
   inverse gives a uniform chart from each later position back
   through every earlier one. Again `Packet.count` gives a
   contradiction.
2. [`Branches.previous`](MandelbrotArea/RimReturnGapBranchesPrevious.lean)
   therefore finds a carried visit at least $m$ steps earlier.
   [Iteration](MandelbrotArea/RimReturnGapBranchesShort.lean)
   proves the time fraction bound near $c$. To handle the scale
   $r$ at $P_n$, [lift the final squaring step](MandelbrotArea/RimReturnGapBranchesSquare.lean)
   to get a branch of depth $m+1$ near $P_{n+1}$ on a disk of
   radius proportional to $r^2$.
3. For `Branches.matched` apply `Sweep.hole` on a smaller annulus
   centered at $P_n$. The [quarter theorem and crossing bounds](MandelbrotArea/RimReturnGapBranchesBounds.lean)
   give
   $
     (1-|v|)R\le16(r+R)^2D_m,\qquad L^2 D_m<64R,\qquad L=\alpha(B)r .
   $
   Choose the annulus sufficiently small to make $E_m\le\epsilon$.
   The [remaining estimates](MandelbrotArea/RimReturnGapBranchesLocal.lean)
   follow from the relative margin as for `Sweep.split`.

### A cubic bound on the same branch

[`Branches.Power.terminal`](MandelbrotArea/RimReturnGapPowerTerminal.lean)
removes both the dependence on $q$ and the smallness assumption.
Under the same shielding and size hypotheses on $k,n$, every inverse of
depth $m$ over $B(P_n,\epsilon r)$ taking $P_n$ to $P_{n-m}$ satisfies
$
   \theta\left(\frac{m+1}{n+1}\right)^3 < E_n .
$
Here $\theta>0$ depends only on $B,T,\epsilon$. This even covers disks
meeting earlier critical values on different sheets.
[`Power.encounter` and `Power.matched`](MandelbrotArea/RimReturnGapPowerMatched.lean)
provide actual contacts and the preceding split, respectively, with
this cubic estimate whenever $E_n\le\theta$ for suitable uniform $\theta$.

The proof proceeds after the last squaring step, on the $L^2$ scale.
Suppose a branch of positive depth $m$ carries $N\le k+1$ over the
disk $B(x,8\rho L^2)$, where $x=P_N$, $|x-c|\le T L^2$ and
$0<2\rho\le1$. Choose a sufficiently large $K=K(T,\rho)$.

1. If $10^{12}KN^3 D_N\le\rho m^3$, [minimize](MandelbrotArea/RimReturnGapPowerRecord.lean)
   $1000K i^3 D_i L^2+m^3|P_i-x|$ over carried $i\le N$.
   The minimum at $n$ satisfies $10^{10}Kn^3 D_n\le\rho m^3$. If $\beta\ge m/n$,
   the comparison with a carried $j\le n$ gives
   $
   \beta^3 |P_j-P_n|\le\delta K D_n L^2
     \quad\Longrightarrow\quad
   (1-\delta/1000)D_n\le(j/n)^3D_j .
   $
2. Consider carried $i$ with $n-m<i\le n$ and $|P_i-P_n|\le K D_nL^2$.
   By [distortion](MandelbrotArea/RimReturnGapPowerNear.lean) and
   the preceding comparison, $D_n/2\le D_i\le (1+\beta/1000)D_n$
   whenever $m/n\le\beta\le1$. Hence `Packet.count` bounds the
   number of these $i$ independently of $K$.
   [Rank selection](MandelbrotArea/RimReturnGapPowerRank.lean)
   produces such an $i$ whose [first obstruction](MandelbrotArea/RimReturnGapPowerExit.lean)
   has index $j\le n-m$. This $j$ is carried, $D_j\le8D_i$, and
   $a=|P_j-P_i|$ and $|P_j-P_n|$ are both bounded by $K D_n L^2$.
3. Put $\beta=1-j/n$. The [time comparison](MandelbrotArea/RimReturnGapPowerBand.lean)
   yields $(1-\beta/1000)D_n\le(1-\beta)^3D_j$, so $\beta\le13/25$.
   An inverse of depth $i-j$ taking $P_i$ to $P_j$ on the disk of radius
   $R=(99-400\beta^3)a/(400\beta^3)$ would imply
   $\beta R D_j\le(1+\beta)^2(a+\beta R)D_i$.
   This contradicts the preceding bounds via a
   [polynomial inequality](MandelbrotArea/RimReturnGapPowerArithmetic.lean).
4. The [new obstruction](MandelbrotArea/RimReturnGapPowerEarlier.lean)
   gives a carried $\ell<i-j$ at distance below $R$ from $P_i$.
   The full inverse of depth $i$ exists up to radius $a$, so
   $a D_\ell\le4(R+a)D_i$. Thus $\beta^3D_\ell\le(99/100)D_i$.
   The cost comparison with $\delta=2$ gives
   $(998/1000)D_n\le\beta^3D_\ell$, a contradiction.

This controls the derivative by the duration of a single inverse. The
duration can still be a vanishing fraction of the return time, so this
does not yet force `Ample`.

### Testing precritical clearance only through the inverse depth

[`Power.Flat.local_floor`](MandelbrotArea/RimReturnGapPowerFlatEarly.lean)
strengthens the cubic estimate. With $r=|P_n|$, require $r^2\le B\rho_m$
only through the **proposed inverse depth** $m\le n$. For every
$\epsilon>0$ and $B\ge1$ there is a uniform $\theta>0$ with
$
  E_n > \theta \left(\frac{m+1}{n+1}\right)^3
$
if the branch of $f^{-m}$ over $B(P_n,\epsilon r)$ through $P_{n-m}$
exists. Equivalently, when the derivative is at most that threshold,
`root_or_hit` gives a precritical point of depth $\le m$ strictly within
$r^2/B$ of $c$ or an actual contact of depth $<m$ on this disk.
Both alternatives concern early indices. Neither requires avoiding
unrelated critical values in the disk.

* Without any clearance, [`Flat.inverse`](MandelbrotArea/RimReturnGapPowerFlatInverse.lean)
  gives a precise alternative after the last squaring step. Given $T\ge1$
  and $\eta>0$ take $\gamma=\gamma(T,\eta)>0$. Assume $0<m\le n$,
  $|P_n-c|\le TL^2$, $0<R\le L^2$ and a branch of depth $m$ from
  $P_n$ to $P_{n-m}$ on $B(P_n,R)$. If
  $n^3D_n L^2\le\gamma R m^3$, then for some $0<s<m$
  $
     |f^s(z)-z|\le\eta R/4\quad
       (|z-P_n|\le R/(4\cdot10^8)).
  $
* The preceding minimum argument needs just a bound on the count
  in step 2. With $8\rho L^2=R$, all these positions are within
  $R/(4\cdot10^9)$ of $P_n$. The [common inverse charts](MandelbrotArea/RimReturnGapPowerFlatCount.lean)
  give the `WideFlat.Window` estimates. If there are too many
  positions, two forward maps agree to the requested accuracy on
  a disk. Their time difference $s<m$ gives the displayed conclusion.
* [`WideFlat.root_free`](MandelbrotArea/SurgeryWideFlatOmitted.lean)
  excludes such a return when the roots through $s$ have clearance.
  Applying this at $P_{n+1}$ proves the early test. In general an
  earlier root, possibly with a large derivative, can still intervene.

### Actual contacts without any clearance

The following bounds concern **all** complex `InfiniteReturns c`.
There is no condition on earlier precritical points. Put $r=|P_n|$.

1. [`Power.Contact.cubic`](MandelbrotArea/RimReturnGapPowerContactWide.lean)
   concerns any contact of depth $m$ on $B(P_n,R)$.
   This is a univalent inverse $G$ of $f^m$ taking $P_n$ to
   $P_{n-m}$ and $P_m$ to $c$. Suppose
   $|P_m-P_n|\le(1-\delta)R$ with $\delta>0$.
   For some $\theta(\delta)>0$ one has
   $
       \theta(\delta)\min(1,R/r)
         \left(\frac{m+1}{n+1}\right)^3 < E_n .
   $
2. `Contact.wide` gives the same estimate with a constant depending
   only on $\epsilon>0$ for **any** inverse taking $P_n$ to $P_{n-m}$
   over $B(P_n,R)$ when $R\ge(1+\epsilon)r$. It need not meet $c$.
   In particular `Contact.encounter` supplies an actual contact of
   cubically bounded depth on **each** such disk if $E_n$ is
   sufficiently small. Its relative margin need not be positive
   uniformly. Taking $R=(1+\epsilon)r$ gives $|P_m|<(2+\epsilon)r$.

The key is an alternative to `Packet.count`. Work in unit coordinates
$g(u)=G(P_n+Ru)$. Consider indices $i$ carried at coordinates
$u_i$, $|u_i|\le1/2$, with $a\le i\le a+m$ and
$1/64\le D_i/D_a\le64$. The [uniform count](MandelbrotArea/RimReturnGapPowerContactCount.lean)
for such indices depends only on the margin $\delta$ when either
$g$ reaches $c$ or the target disk contains zero at this margin.

* [Mark](MandelbrotArea/RimReturnGapPowerContactSheets.lean)
  $F_i=f^{m-(i-a)}g$. Then $F_i(u_i)=P_a$ and
  $|F_i'(u_i)|=R D_a/D_i$. If the list is long,
  [derivative estimates](MandelbrotArea/RimReturnGapPowerContactMark.lean)
  and [finite sampling](MandelbrotArea/RimReturnGapPowerContactCompact.lean)
  provide two maps $F_i,F_j$ with $i<j$ uniformly close on the
  closed disk $|u|\le b$, where $\max(1/2,1-\delta)<b<1$.
  The quarter theorem puts each inner image inside the full
  image of the other map.
* If $P_n+Ru=0$ for some $|u|<b$, write $F_i(u)=F_j(w)$.
  Applying $f^{i-a}$ contradicts omission of zero by the inverse
  of depth $j-i>0$.
* Otherwise the first inclusion $F_j(B(0,b))\subset F_i(B(0,1))$
  implies $f^{m-(j-i)}g$ maps $B(0,b)$ into the original target disk.
  Thus [compose it with the original inverse](MandelbrotArea/RimReturnGapPowerContactCross.lean)
  to obtain a branch of depth $m+j-i$ over $B(P_n,bR)$.
  At the point $P_j$ it agrees through depth $m$ with $G$, since
  $G(P_j)=P_{j-m}$ and $G(P_i)=P_{i-m}$.
  Such an extension is impossible across $P_m$ since $G(P_m)=c$.
* [Lifting the final square](MandelbrotArea/RimReturnGapPowerContactLift.lean)
  on a fixed smaller disk transports the positions of the cubic
  minimum proof back to these $u_i$. The
  [slope comparisons](MandelbrotArea/RimReturnGapPowerContactBound.lean)
  cost a factor of at most four. This completes the
  [cubic estimate](MandelbrotArea/RimReturnGapPowerContactCubic.lean).

### Directional contacts in disks containing zero and the endpoint

A [`Power.Diameter.Window`](MandelbrotArea/RimReturnGapPowerDiaWindow.lean)
is an inverse of $f^m$ on $B(x,R)$ taking $P_n$ to $P_{n-m}$,
where $|x|,|P_n-x|\le(1-\delta)R$. The disk is allowed to have
an arbitrary center. For every $\delta>0$, [`Diameter.uniform`](MandelbrotArea/RimReturnGapPowerDiaCubic.lean)
gives a constant $\theta(\delta)>0$ such that for each such inverse,
$
    \theta(\delta)(m+1)^3 < (n+1)^3 E_n .
$
Here $c$ may be any complex parameter with `InfiniteReturns c` and
$m\le n$. If $E_n\le\theta(\delta)$, then
[`Diameter.encounter`](MandelbrotArea/RimReturnGapPowerDiaEncounter.lean)
produces a depth $m<n$ satisfying this inequality, together with a
window containing $c$ in its image. Taking $x=P_n/2$ and
$R=(1+\epsilon)|P_n|/2$ gives `Diameter.middle` with
$
  |2P_m-P_n| < (1+\epsilon)|P_n|,\qquad
  |P_m| < (1+\epsilon/2)|P_n|.
$
This controls the direction as well as the size. The margin of
$P_m$ in the disk is allowed to be arbitrarily small.

The [counting argument](MandelbrotArea/RimReturnGapPowerDiaCount.lean)
only samples each sheet at the point above zero. Those samples
are separated because a positive-depth univalent inverse omits
zero. [Interior distortion](MandelbrotArea/RimReturnGapPowerDiaScale.lean)
relative to the marks near the endpoint bounds their diameter
and gives an exclusion disk about each sample. Restricting the
original inverse to $B(P_n,\delta|P_n|/2)$ allows the same cubic
minimum argument as above. A [square root with the required sign](MandelbrotArea/RimReturnGapPowerDiaFirst.lean)
lifts an inverse from an interior mark until a contact occurs.

### A finite set of inverse branches at one shielded scale

Suppose `InfiniteReturns c` and $r=|P_n|$, $r^2\le B\rho_n$.
For each $T\ge1$ choose a radius $Tr\le R\le2Tr$ by
[`Diameter.field`](MandelbrotArea/RimReturnGapPowerDiaField.lean).
Every visit $P_i$ to $B(0,R)$ through time $n$ has a fixed
relative margin $\delta>0$ there. This uses `Sweep.hole`.

Call $m\le n$ a mark if $P_m$ is inside this disk
and $f^m$ has a univalent inverse $G_m$ there with $G_m(P_m)=c$.
[`Diameter.book`](MandelbrotArea/RimReturnGapPowerDiaBook.lean)
gives at most $N$ marks and $E_m>\theta$ at each one, with
$N,\theta$ independent of $c,n$. The lower bound follows by
applying `Diameter.uniform` with both time indices equal to $m$.
The number of marks is then bounded by `Sweep.count`.

Every visit $P_i$ to this disk through time $n$ has
[exactly one](MandelbrotArea/RimReturnGapPowerDiaArrow.lean)
mark $m\le i$ with $G_m(P_i)=P_{i-m}$. Lift through successive
squares, stopping at the first inverse whose image contains
$c$, or at depth $i$. Two such depths are incompatible because the
longer branch would extend the shorter inverse through $c$.
On each branch $\theta(m+1)^3 < (i+1)^3 E_i$.
If $m<i$, let $l=i-m-1$.
[`Diameter.catalogue`](MandelbrotArea/RimReturnGapPowerDiaCatalogue.lean)
gives $A\ge1$ depending only on $B,T$ such that
$
       |P_l|^2 \le A r^2,\qquad E_i/A\le E_l\le A E_i .
$
Indeed [distortion](MandelbrotArea/RimReturnGapPowerDiaRates.lean)
at the two interior marks gives $D_i$ comparable to $D_mD_{i-m}$
and $|P_l|^2D_m\le C R$. At a mark,
[$rD_m$ is bounded above and below](MandelbrotArea/RimReturnGapPowerDiaAnchorRates.lean)
by shielding and $E_m>\theta$. Both bounds on $E_l$ follow.

Fix $C,K\ge1$ and any $j$ with $|P_j|\le Cr$.
[`Diameter.family`](MandelbrotArea/RimReturnGapPowerDiaFamily.lean)
chooses $T>K$ so all $i\le n$ with $|P_i|\le Kr$ are assigned
to marks $m\le j$, in the **same disk** and with the same estimates.
An inverse going further would restrict to a disk around $P_i$
forbidden by [the bound for a single earlier visit](MandelbrotArea/RimReturnGapPowerDiaEarly.lean).

### Many terminal visits with comparable derivatives

Iterating this estimate gives [`Diameter.rows`](MandelbrotArea/RimReturnGapPowerDiaRows.lean).
Given $b$ and any $j$ as above with $b(j+1)\le n$, there are
$b$ distinct earlier indices $l$ with
$
     n-l\le b(j+1),\quad |P_l|^2\le A r^2,\qquad E_n/A\le E_l\le A E_n.
$
Here $A$ can depend on $B,C,b$. In the [row](MandelbrotArea/RimReturnGapPowerDiaRow.lean)
each $l$ has a later selected index $a$ or the endpoint $a=n$
such that $a-l=m+1$ for an assigned depth $m\le j$.
For a fixed $\theta>0$ one has both $E_m>\theta$ and
$\theta(m+1)^3<(a+1)^3 E_a$.

* For $4096 b^3 E_n<1$, [`Diameter.weak_rows`](MandelbrotArea/RimReturnGapPowerDiaWindows.lean)
  takes $j$ to be the **first** visit to $B(0,16r)$ and
  $((j+1)/(n+1))^3\le4096 E_n$. No gain is needed.
* Under failed coverage and a fixed cumulative improvement
  $(1+\tau)d_{k(n+1)-1}\le d_{n-1}$, for each fixed $q\ge1$,
  `Diameter.gain_rows` gives the row with $qb(j+1)\le n$
  at every sufficiently late shielded sample. The constants may also
  depend on $q,\tau,k$. [`Diameter.cumulative`](MandelbrotArea/RimReturnGapPowerDiaCumulative.lean)
  gives the common finite family for all visits at any fixed factor
  with cutoff $q(j+1)\le n$.
* For any fixed renormalization period $p$,
  [`Diameter.crowd`](MandelbrotArea/RimReturnGapPowerDiaCrowd.lean)
  retains $p\mid l+1$ for every one of these $b$ indices in the
  last $1/q$ of the interval. `Diameter.crowd_coverage` is the
  corresponding count test. The constants controlling the radii
  and derivative ratios may grow with the requested count, so
  these estimates alone do not contradict `Sweep.count`.

### Repetition of one inverse branch at a weak visit

[`Diameter.common`](MandelbrotArea/RimReturnGapPowerDiaCommon.lean) gives
constants $A,\theta,\delta$ depending only on $B$. For any $q,N,\epsilon$
with $\epsilon>0$, take a sufficiently weak $E_n$ at a shielded return.
There is one mark $m$ with $E_m>\theta$ and one inverse on a disk about
zero of radius $2r\le R\le Ar$, carrying more than $N$ visits $P_i$ within
$\epsilon r$ of $P_n$. Every selected visit and $P_m$ have margin $\delta R$.
The selected times satisfy $q(i+1)\le j+1$ whenever $i<j$ are both
selected. Also $q(m+1)<i+1$ and $E_i\le\epsilon$. Each reflected index
$l=i-m-1$ satisfies $E_l\le\epsilon$, $E_i/A\le E_l\le AE_i$ and
$|P_l|^2\le Ar^2$. [Repeated earlier visits](MandelbrotArea/RimReturnGapPowerDiaRepeat.lean)
come from `Packet.shielded`. [A finite pigeonhole argument](MandelbrotArea/RimReturnGapPowerDiaColumn.lean)
puts them on a single branch from `Diameter.family`. Whether this repetition
can force coverage is still open.

### Transporting a failed gain up to the first sign change

For any fixed $q\ge1$, $A,\epsilon,\delta>0$, $H\ge2$,
consider sufficiently late gains bounded away from zero, with
$E_n$ bounded above, at a parameter with `InfiniteReturns c` and
failed coverage. [`Diameter.gain`](MandelbrotArea/RimReturnGapPowerDiaGain.lean)
gives a constant $V>0$ and indices $i,j$ with
$
  2i+j<n,\quad |P_i-P_n|\le\epsilon |P_n|,\quad A E_i<E_n.
$
Also $i+j+l<n$ for every $l\le n$ with `Visits.Low c H l`.
The same $i,j$ work for **every** disk $B(x,R)$ satisfying
$|x|,|P_n-x|\le(1-2\delta)R$.

On each such disk there is an inverse $G$ of $f^m$ with
$q(m+1)<i+1$, $G(P_i)=P_{i-m}$ and $G(P_m)=c$.
Write $G_k=f^{m-k}G$ for each $k\le m$.
[`Diameter.Across`](MandelbrotArea/RimReturnGapPowerDiaMarked.lean)
gives two possibilities.

* $G(P_n)=P_{n-m}$. Then $G_k(P_n)=P_{n-k}$ through $k=m$.
* At some first $1\le k\le m$, one has $G_k(P_n)=-P_{n-k}$.
  Both $G_k$ and $-G_k$ are univalent inverses on the entire disk.

Up to and including this stopping time, for each positive $k$
let $z=G_k(P_n)$. [`Diameter.Control`](MandelbrotArea/RimReturnGapPowerDiaEffect.lean)
gives all four estimates
$
\begin{aligned}
 |P_{i-k}-z| &\le\epsilon |P_{n-k}|, & A D_{i-k} &< D_{n-k},\\
 |P_{i-k}-z| &\le V\rho_n D_{n-k}, &
 A|P_j|^2D_{i-k} &<\rho_n D_{n-k}.
\end{aligned}
$
The precritical distance here is still taken through the original
time $n$. The proof combines [`ResidualProduct.obstruction`](MandelbrotArea/SurgeryResidualProductGain.lean)
and `ResidualProduct.relative` with the directional contact estimate
at the weak index $i$. The [first change of sign](MandelbrotArea/RimReturnGapPowerDiaFork.lean)
comes from the equality of two squares. [Derivative comparison](MandelbrotArea/RimReturnGapPowerDiaShift.lean)
and omission of zero transfer the distance and derivative constraints
without a loss depending on $k$.

`Diameter.coverage` gives the converse test.

For a fixed renormalization period $p$, the
[sign separation estimate](MandelbrotArea/RimReturnGapPowerDiaResidues.lean)
`Diameter.residues` is independent of any gain. On the critical orbit,
sufficiently close values have equal times modulo $p$.
Sufficiently close opposite values have both times divisible by $p$,
where $P_i$ has time $i+1$. This uses the unique postcritical
partition and the injectivity of the remaining iterate on each
noncentral tile.

[`Diameter.schedule`](MandelbrotArea/RimReturnGapPowerDiaLocked.lean)
makes the sign test simultaneous over the entire family of disks.
Both $n+1$ and $i+1$ are divisible by $p$.
Let $k$ be the first positive shift giving a relatively close
opposite pair with the chosen small tolerance, or $i+1$ if there
is none. Then $p$ divides $k$. A disk whose contact has $m<k$
has a common inverse on both visits. Otherwise the same $k$ works
for every disk, and its inverse through $P_n$ contains $-P_{m-k}$.
[`Diameter.Schedule.test`](MandelbrotArea/RimReturnGapPowerDiaTest.lean)
extracts a condition that only uses the inverse branches through $P_n$
and the opposing pair at the shift.

These conditional conclusions explain restrictions imposed by the
inverse branches. [`Surgery.LastDisk.coverage`](MandelbrotArea/SurgeryLastDiskCoverage.lean)
has since settled the case of infinitely many fixed positive gains at
bounded derivative. The unconditional disk and partition estimates
above also apply to weak derivatives and to cumulative gains.


### Chains of earlier values forced by a weak visit

Fix $q\ge1$, $0<\delta\le 1$. Put $r=|P_n|$ and
$U=\{P_j:q(j+1)\le n\}$. Consider either of these two situations.

* $c\notin\text{attracting}$ and $E_n$ is sufficiently small.
* $c$ is exceptional, `Ample c` fails, and $n$ is a sufficiently
  late gain of fixed positive size with $E_n$ bounded above.

In both cases the [path obstruction](MandelbrotArea/RimReturnGapPowerArcPaths.lean)
`Power.Arc.weak_paths` or `Arc.gain_paths` holds. For any fixed $T$,
every connected set through $P_n$ in the closed disk of radius $Tr$
about $P_n$ whose entire-function hull contains zero must come within
$\delta r$ of $U$. The required smallness or lateness can depend on
$q,\delta,T$.

In particular [`Arc.weak_spans` and `Arc.gain_spans`](MandelbrotArea/RimReturnGapPowerArcWide.lean)
give a simultaneous test at all $\delta\le\alpha\le1$. If $U$ misses
$B(P_n,\alpha r)$, it contains a chain across the annulus about
zero with radii $(1-\alpha)r,(1+\alpha)r$, of step at most $\delta r$.
As in `ClusterPath.Crosses`, the starting point may be anywhere
in the closed inner disk. Each later point is in $U$ and in the
closed outer disk, and the chain gets strictly within one step
of the outer radius. Failure of this test at infinitely many
such gains implies coverage by `Arc.spans_coverage`.

There is also a [shifted version](MandelbrotArea/RimReturnGapPowerArcTerminal.lean)
for `InfiniteReturns c`. For each fixed $\epsilon>0$ there is
$0<\beta\le1$ so that, for any $0<4\delta\le\beta$ and some
$\theta>0$, if $m\le n$ and
$
  (n+1)^3 E_n \le \theta (m+1)^3 ,
$
then on any $B(P_n,R)$ with $R\ge\epsilon r$ there is either
a contact at depth $j<m$ or a chain about $c$ of step $\delta r^2$
across radii $(1\pm\beta/4)r^2$.
The marks of this chain all have the form $P_i$ with $i<m$
and $|P_i-P_{n+1}|\ge(\beta/4)r^2$. This is `Arc.alternative`.
[`Arc.gain`](MandelbrotArea/RimReturnGapPowerArcGain.lean) forces
the shifted chain with $m=\lfloor n/q\rfloor$ and
$\beta=\alpha/(32\cdot 10^8)$ at late gains in the second situation
above if $U$ misses $B(P_n,\alpha r)$.

The proof starts with an iterate close to the identity on one disk.
`Flat.terminal`, `WideFlat.alternative` or `WideFlat.weak_return`
supplies this when there is no indicated encounter.
[`Arc.step`](MandelbrotArea/RimReturnGapPowerArcStep.lean) propagates
the estimate through nearby disks that avoid earlier critical values.
[`Arc.around`](MandelbrotArea/RimReturnGapPowerArcHull.lean)
restarts the estimate directly near the original center, which is
why the shifted chain can omit the marks near $P_{n+1}$.
The chain bound `Circuit.reach` controls the loss of accuracy.
Translation of the hull and Cauchy's estimate then exclude
[all critical points of the iterate](MandelbrotArea/RimReturnGapPowerArcCritical.lean)
from the hull. For the shifted version the square factorization
excludes $c$ itself. The [chain conclusion](MandelbrotArea/RimReturnGapPowerArcChain.lean)
follows by `ClusterPath.far`.

The remaining obstacle is to exclude these alternatives or prove
coverage independently when the earlier values form these chains.

## Repelling periodic points near every sufficiently weak return

Write $r=|P_k|$ and $E_i=D_{i+1}$. Work in the namespace
`Gap.RigidReturn.Sweep.NearlyNeutral`. The following theorems apply
to complex `InfiniteReturns c`, including the [critical-orbit
partition](HighPeriods.md).

Fix $B,T\ge1$. At every shielded $k$ with $r^2\le B\rho_k$
there is a list of **fewer than $N$ positive periods**,
where $N$ depends only on $B,T$. For any integer $b\ge1$
and $\epsilon>0$ there exists $\theta>0$ such that every $i\le k$
with $|P_i|\le Tr$ and $E_i\le\theta$ has a period $q$ from this
same list and a point $z$ such that
$
   q\le i,\qquad bq\le i+1,\qquad |z-P_{i+1}|<\epsilon r^2,\qquad
   f^q(z)=z,\qquad 1<|(f^q)'(z)|<1+\epsilon .
$
Here $q$ is a return time for the periodic point. Its least period
may be a proper divisor of $q$. The list is independent of $b,\epsilon$
and the choice of $i$. Each $q$ is a shorter guided return.
For fixed $\alpha,\kappa\in(0,1]$ depending only on $B,T$ it satisfies
$
   \frac{\kappa^3}{256}\le D_q\le4s^2,\qquad |P_{q-1}|\le s\alpha r,
   \qquad s=((2-\kappa)/\kappa)^2.
$
See [`shielded` and `bounds`](MandelbrotArea/RimReturnGapNearLabels.lean).
On a [guided sample](#controlled-returns-and-the-number-of-earlier-visits)
of scale $L$ with fixed chart parameter $\eta$, [`short`](MandelbrotArea/RimReturnGapNearCycle.lean)
also gives the complex bound $|(f^q)'(z)-1|<\epsilon$.
In that form one uses $|P_i|^2\le TL^2$ and the distance to
$P_{i+1}$ is measured in units of $L^2$.

### Why a true periodic point exists

1. Use [`Packet.fraction`](MandelbrotArea/RimReturnGapPacketFraction.lean)
   to move to an earlier weak visit near $x=P_{i+1}$ by time $(i+1)/b$.
   [Minimizing](MandelbrotArea/RimReturnGapNearRecord.lean)
   $|P_j-x|+CD_jL^2$ over the preceding indices gives a short
   return from $P_m$ to $P_j$ with $q=j-m>0$,
   $D_j\le(1+\varepsilon)D_m$, and displacement
   at most $8D_j |P_j-c|$. The coefficient $C$ depends on the
   requested accuracy and the bound on $|x-c|/L^2$.
2. If the inverse over $B(P_j,aL^2)$ through $P_m$ is blocked,
   [`step`](MandelbrotArea/RimReturnGapNearSelect.lean) supplies
   a weak witness at a time strictly below the guided period $q$.
   [`balanced`](MandelbrotArea/RimReturnGapNearBalanced.lean) uses
   the uniform bound on distinct guided periods to end this descent.
   The required accuracy $\varepsilon$ may depend on the eventual
   inverse radius $a$. The point $P_m$ stays close to $x$ throughout.
3. On a disk at $P_m$ of radius $aL^2/8$ the displacement of
   $f^q$ is $O(L^2)$ by the quarter theorem. If $f^q-\mathrm{id}$
   has no zero in a smaller disk, the [logarithmic Harnack
   estimate](MandelbrotArea/RimReturnGapNearHarnack.lean) makes the
   displacement uniformly small on half that disk. This contradicts
   [`Sweep.no_disk`](MandelbrotArea/RimReturnGapSweepDisk.lean).
   The [derivative variation](MandelbrotArea/RimReturnGapNearSlope.lean)
   on this disk is bounded by $544$ times distance in units of $aL^2$.
   This transfers the multiplier estimate to the actual periodic
   point. The strict lower bound uses [repulsion](MandelbrotArea/LevelExpansion.lean).
   On a guided sample the complex bound follows from the [marked
   orbit estimate](MandelbrotArea/RimReturnGapNearOrbit.lean).

### Total gains from comparable visits

Write $g_i=d_{i-1}/d_i-1$ for $i>0$ and $g_0=0$. Assume
coverage fails at $c$. For every $\epsilon>0$,
[`strong_mass`](MandelbrotArea/RimReturnGapNearMass.lean) gives
$
   \sum_{\substack{i\le k\\ |P_i|\le Tr\\ E_i\ge\epsilon}}g_i
   \longrightarrow 0
$
along the shielded $k$. Indeed, such visits are uniformly bounded in
number by `Sweep.count` and their individual gains go to zero by
`PhaseTube.quiet` with the inherited shielding constant $T^2B$.

For any $I\subseteq\{i\le k: |P_i|\le Tr\}$, let
$G(I)=\sum_{i\in I}g_i$. For every fixed $\delta,\epsilon>0$
and integers $b,M$, if $G(I)\ge\delta$ at a sufficiently late
shielded $k$, then [`concentration`](MandelbrotArea/RimReturnGapNearConcentration.lean)
gives one $q$ from the list and $V\subseteq I$ with
$
     |V|>M,\qquad G(V)>\delta/(2N).
$
Every $i\in V$ satisfies $E_i<\epsilon$ and the periodic point
conclusion for this same $q$. The points $z$ may depend on $i$.
The [sum over period choices](MandelbrotArea/RimReturnGapNearTotal.lean)
uses the same $N$ for all $b,M,\delta,\epsilon$. The theorem
`NearlyNeutral.coverage` gives the contrapositive test.
It remains open whether the gain can be localized to comparable
visits for every infinitely renormalizable parameter, and whether
the resulting near-neutral cycles imply coverage.

### A common periodic point for a positive fraction of any weights

[`NearlyNeutral.weighted`](MandelbrotArea/RimReturnGapNearWeighted.lean)
strengthens the short-period conclusion. Fix $B,T\ge1$.
For **any** sequence of numbers $\varepsilon_m>0$ there exists
an integer $M$. For each integer $b\ge1$ one can choose $\theta>0$.
At any shielded $k$, assign nonnegative weights $g_i$ of positive
total mass to any selection $I$ of times $i\le k$ with $|P_i|\le Tr$
and $E_i\le\theta$. There exist $1\le m\le M$, one guided return
time $q$, one periodic point $z$ and a subset $V\subseteq I$
with
$
   \sum_{i\in I}g_i\le m\sum_{i\in V}g_i,\qquad
   f^q(z)=z,\qquad 1<|(f^q)'(z)|<1+\varepsilon_m .
$
Every $i\in V$ satisfies $q\le i$, $bq\le i+1$ and
$|P_{i+1}-z|<\varepsilon_m r^2$. All constants except $\theta$
can be chosen before $b$. In particular the accuracy required
when only $1/m$ of the mass is retained may decrease arbitrarily
fast with $m$.

* At a chosen inverse radius $aL^2$, the nearby periodic point
  can be located within $aL^2/1024$ of $P_m$ by [`track`](MandelbrotArea/RimReturnGapNearTracked.lean).
  There is a [uniform count](MandelbrotArea/RimReturnGapNearCount.lean)
  of distinct pairs of period and marked point at that radius.
  Indeed, too many zeros of $f^q-\mathrm{id}$ in a common smaller
  disk make that function uniformly small by [analytic interpolation](MandelbrotArea/RimReturnGapNearSpacing.lean).
  `Sweep.no_disk` then gives a contradiction.
  The count is fixed before the required accuracy.
* [`layer`](MandelbrotArea/RimReturnGapNearLayer.lean) selects
  one such pair using the [weight estimate](MandelbrotArea/RimReturnGapNearFiber.lean)
  unless at least half the weight has earlier witnesses below a
  new guided period. In the latter case [`sift`](MandelbrotArea/RimReturnGapNearSift.lean)
  repeats the argument with requested accuracy $\varepsilon_{2m}$
  to absorb the loss of a factor two. The bounded number of
  distinct guided periods forces termination.

### Persistent concentration at one periodic point

Suppose coverage fails at an infinitely renormalizable parameter.
Fix $B,T\ge1$, $\delta>0$ and any additional restriction $P(k,I)$.
Assume there are arbitrarily late shielded $k$ admitting some $I$
as in the cumulative-gain test, with $G(I)\ge\delta$ and $P(k,I)$.
Then [`atomic`](MandelbrotArea/RimReturnGapNearAtomic.lean)
and [`cluster`](MandelbrotArea/RimReturnGapNearTest.lean)
give a **single integer $m\ge1$** and constants $\alpha,\kappa>0$.
For every $\epsilon>0$ and integers $b,N$, there are arbitrarily
late such samples with one listed period $q$, one point $z$ fixed
by $f^q$ and $V\subseteq I$ such that, writing $L=\alpha r$,
$
  |V|>N,\quad G(V)\ge\frac{\delta}{2(m+1)},\quad
  1<|(f^q)'(z)|<1+\epsilon,\quad
  \max_{|w-z|\le L^2/(2m)} |f^q(w)-w|\le4L^2 .
$
Every $i\in V$ has
$
  q\le i,\qquad bq\le i+1,\qquad E_i\le\epsilon,\qquad
  |P_{i+1}-z|<\epsilon r^2 .
$
The period and point may vary with the sample. Both the fraction
of gain and the radius in units of $L^2$ are fixed before
$\epsilon,b,N$.

[`marked_layer`](MandelbrotArea/RimReturnGapNearLayer.lean)
enlarges the bound on weight loss to include the reciprocal disk
radius. This bound passes through [`marked_sift`](MandelbrotArea/RimReturnGapNearSift.lean)
and [`marked_weighted`](MandelbrotArea/RimReturnGapNearWeighted.lean).
Remove visits above a sufficiently small derivative threshold by
`strong_mass`. For any sequence $\epsilon_m>0$ the [adapted
estimate](MandelbrotArea/RimReturnGapNearAdapted.lean) now supplies
$m\le M$ with accuracy $\epsilon_m$, uniformly in $b,N$.
If no single $m$ worked in the conclusion, one could choose
$\epsilon_m,b_m,N_m$ defeating each $m$. Taking the maxima of
$b_m,N_m$ through $M$ contradicts that estimate.
`atomic_coverage` gives a test by the total gain near single
periodic points. The occurrence of comparable samples and the
required smallness of those local sums both remain open.

### A single earlier iterate covers from almost all comparable visits

Fix $B,T,A\ge1$, $\alpha>0$ and an integer $u\ge0$.
At any shielded $k$, put $r=|P_k|$.
[`NearlyNeutral.simultaneous`](MandelbrotArea/RimReturnGapNearSame.lean)
gives $\theta>0$ independent of the sample. If there are any weak
visits $i\le k$ with $|P_i|\le Tr$ and $E_i\le\theta$, there is
one integer $j$ with
$
   0<j,\qquad (u+1)j\le k+1,\qquad
   \overline B(c,Ar^2)\subseteq f^j(B(P_{i+1},\alpha r^2))
$
**for every such weak visit at once**. In particular each source
disk contains a root of $f^{j-1}$ because the image contains $c$.

* [`most`](MandelbrotArea/RimReturnGapNearMost.lean) allows arbitrary
  $i\le k$ with $|P_i|\le Tr$, at a cost of excluding at most $N$
  indices for fixed $N=N(B,T,A,\alpha,u)$. The assertion then
  applies to any selection of more than $N$ visits. Neither theorem
  requires any gain assumption.
* Under failure of coverage, `gain_cover` gives the same conclusion
  for any selection of total gain at least $\delta>0$, with the
  excluded visits contributing less than $\delta$, for all sufficiently
  late shielded $k$. One can take $\delta$ arbitrarily small.

#### Proof of the covering property

Work first at scale $L$ satisfying `Extension.Base`. For $L^2/4\le
|x-c|\le TL^2$ and any prescribed positive $\beta,C$, the number
of $n\le k+1$ such that
$
   f^n(x)=x,\qquad |(f^n)'(x)|\ge1,\qquad
   \max_{|y-x|\le\beta L^2}|f^n(y)-x|\le CL^2
$
is uniformly bounded. This is [`fixed_count`](MandelbrotArea/RimReturnGapNearExpand.lean).
The value and derivative bounds give [injectivity on a smaller
disk](MandelbrotArea/RimReturnGapNearIterates.lean). Two close
members of the family would give a near-identity iterate by the
quarter theorem, contradicting `Sweep.no_disk` at scale $L/2$.

Now take any expanding fixed point of $f^q$ in that annulus.
Apply the count to successive multiples of $q$. By [Schottky](MandelbrotArea/RimReturnGapNearHits.lean)
one such iterate sends a small disk at $x$ to at least one of
any two targets a bounded distance away and separated in units
of $L^2$. For $q$ on the list of guided periods use $c$ and a
nearby root of $f^{q-1}$ from `Label.root`. Thus
[`root`](MandelbrotArea/RimReturnGapNearRoot.lean) finds $z$
arbitrarily close to $x$ in the same units with
$f^{hq-1}(z)=0$, for a bounded $h$. In these statements $q$
must be sufficiently short compared to $k+1$.

The inverse over $B(0,L/2)$ through $z$ omits $x$, since
$|f^{hq-1}(x)|^2=|x-c|$. The quarter theorem gives
$
  L\le8|z-x|\cdot|(f^{hq-1})'(z)|.
$
[`cover`](MandelbrotArea/RimReturnGapNearCover.lean) now uses
[the two-target covering theorem](MandelbrotArea/RescaleCrowdCover.lean)
to cover any fixed central disk at time $hq$. Taking the target
disk large enough to include the source allows
[repetition](MandelbrotArea/RimReturnGapNearMultiple.lean) up to
a common multiple of all possible $h$.

Finally, [`weak_cover`](MandelbrotArea/RimReturnGapNearWeakCover.lean)
uses the nearby repelling point for each weak visit. There are
boundedly many period choices. Add their covering times, using
each active period just once. The [order of composition](MandelbrotArea/RimReturnGapNearTogether.lean)
can place the covering iterate for any one visit first, and each
remaining iterate sends the central disk over itself. This gives
the same earlier time for all the visits. An implication of this
dynamical covering property for the required parameter area bound
is still needed.

### One common shift for exact periods of nearby centers

The [parameter consequence](MandelbrotArea/RimReturnGapNearProgression.lean)
of simultaneous covering applies to all complex `InfiniteReturns`.
Fix $B,T\ge1$, $\delta>0$ and $u\in\mathbb N$. At every shielded
$k\ge u$ there is a single $0<j\le(k+1)/(u+1)$ with the following
property outside at most $N=N(B,T,\delta,u)$ exceptional indices
$i\le k$, $|P_i|\le T|P_k|$. For every parameter $a$ satisfying
$P_i(a)=0$ and every $m>0$, if
$
  mj\le\ell+1,\qquad (1+\delta)|a-c|\le d_\ell ,
$
there is a center within distance $(1+\delta)|a-c|$ of $c$ with
period greater than $\ell+1$ dividing $i+mj+1$. If in addition
$i+mj\le 2(\ell+1)$, this [period is exactly $i+mj+1$](MandelbrotArea/RimReturnGapNearAdditional.lean).
Only the time shift is common. Different steps can use different
centers.

The proof [repeats the covering](MandelbrotArea/RimReturnGapNearShift.lean)
up to time $mj$. This yields $f^{mj-1}(z)=0$ near $P_{i+1}$ in units
of $|P_k|^2$. Move this root as $g(t)$ on $B(c,(1+\delta)|a-c|)$.
The disk is clear through period $mj$, so $g(t)-t$ admits a
nonvanishing holomorphic square root. The [quotient](MandelbrotArea/RimReturnGapNearContact.lean)
$F(t)=P_i(t)/\sqrt{g(t)-t}$ vanishes at $a$. If it avoids
both signs of one, [`Younger.signs`](MandelbrotArea/SurgeryYoungerSigns.lean)
bounds $|F(c)^2-1|$ away from zero in terms of $\delta$.
But this is $|P_{i+1}-z|/|z-c|$, made strictly smaller than
that bound by the choice of accuracy. Thus $P_{i+mj}(t)=0$
somewhere in the disk. The lower period bound follows from
clearance, and excludes every proper divisor under the last
inequality.

Suppose coverage fails. For every $\epsilon>0$,
[`NearlyNeutral.regular`](MandelbrotArea/RimReturnGapNearRegular.lean)
gives at each sufficiently late shielded $k$ a common $j$ as above
which works simultaneously for **all** $\ell$ and all selections $I$
of comparable visits in $(\ell,k]$. After discarding less than
$2\epsilon$ total gain, each retained $i$ has $g_i>0$. For all $m\ge0$
with $mj\le\ell+1$ and $i+mj\le2(\ell+1)$ there is a center of
exact period $i+mj+1$ within distance $(1+\epsilon)d_i$.
The initial indices where $d_\ell\le(1+\epsilon)d_i$ cost at
most $\epsilon$ by [telescoping the distances](MandelbrotArea/RimReturnGapNearSum.lean).
The remaining exceptions cost less than $\epsilon$ by
`progression_gain`. Excluding such arithmetic progressions under
failure of coverage remains open.

## Coverage from local radial progress at strict records

Let $r_i=|P_i|$, $E_i=D_{i+1}$. A strict record at $i$ means $r_i<r_j$
for every $j<i$. Fix a starting strict record $\ell$ and constants
$B\ge1$, $T>1$. At a target time $n$, check this local condition.

* Whenever $i\ge\ell$ is a strict record and $B(i+1)<n$, some $j$
  with $j+1\le B(i+1)$ satisfies $T r_j<r_i$.

This is `Timing.Cadence`. The index $j$ must exceed $i$ by strictness.
There is no constraint on the last $1-1/B$ fraction of the times or on
visits between records. In particular the condition can be tested on
records alone. A starting record always exists at $\ell=0$.

[`Timing.uniform` and `Timing.coverage`](MandelbrotArea/RimReturnTimingCoverage.lean)
apply outside the attracting locus. Given $A\ge1$, there are constants
$L\ge6000$ and $D>0$, uniform in $c,n$ for fixed $A,B,T,\ell$, such that
$$
 n>\ell,\qquad E_n\le A,\qquad Lr_n\le\min_{i<n}r_i
$$
and the local condition imply the existence of a component of exact
period $n+1$ with `score` at most $D$. Arbitrarily late such tests at
arbitrarily large depth imply `Ample c`.

### Proof

1. [`Timing.count`](MandelbrotArea/RimReturnTimingCount.lean)
   and [`Timing.mass`](MandelbrotArea/RimReturnTimingMass.lean)
   work with `Pace c n B ξ`, meaning $n\le B(i+1)(r_i/r_n)^\xi$
   for all $i<n$. Any fixed $\xi\ge0$ is allowed. At
   $t\le\log(r_i/r_n)<t+1$ the number of visits in one fixed ratio
   range of $E_i$ is $O(e^{\xi t})$. A bound
   $E_i^{-1}\le A(r_i/r_n)^\omega$, $\omega\ge0$, then gives
   $\sum E_i^{-1}=O(e^{(\xi+\omega)t})$ on the entire annulus by
   summing a geometric series of derivative ranges.
2. [`Timing.annular`, `Timing.energy` and `Timing.fast`](MandelbrotArea/RimReturnTimingEnergy.lean)
   give a uniform bound for
   $\sum_{i<n}(r_n/r_i)^m/E_i$ when $r_n\le r_i$ for $i<n$ and
   $m>\xi+\omega$. Taking $\omega=3\xi$ by
   [`Pace.cubic`](MandelbrotArea/SurgeryVariableDiskPaceCubic.lean)
   removes the hypothesis on earlier derivatives. Thus
   [`High.exact_period`](MandelbrotArea/QuadHighCoverage.lean)
   applies at a sufficiently deep return.
3. [`Timing.watch` and `Timing.pace_iff`](MandelbrotArea/RimReturnTimingMinimum.lean)
   express the timing condition for an integer exponent $p$ by the
   weights $w_i=(i+1)r_i^p$. Choose $p>0$ with $T^p\ge B$.
   [`Timing.Tail.strict`, `price` and `promote`](MandelbrotArea/RimReturnTimingTail.lean)
   show that a minimizer $i$ of $w_j$ over $\ell\le j<n$ is a strict
   record and satisfies $w_i\le(\ell+1)w_j$ for every $j<n$.
   If `Pace` fails with constant $B(\ell+1)$, then
   $B w_i<n r_n^p$, hence $B(i+1)<n$. But any $j$ with
   $j+1\le B(i+1)$ has $r_i\le T r_j$ by minimality or strictness.
   [`Timing.Tail.plateau` and `Timing.Cadence.pace`](MandelbrotArea/RimReturnTimingPlateau.lean)
   formalize this contradiction.

This proves a sufficient condition. Infinite renormalizability alone
has not been shown to supply the requisite local improvements or the
deep targets with bounded $E_n$.

## Uniform exterior branches at every sufficiently deep bounded return

The new estimate is
[`Exterior.uniform`](MandelbrotArea/RimReturnExteriorUniform.lean).
Write $u=P_n$, $p=n+1$. Fix $K,\kappa\ge1$.
There is $W\ge1$ such that **for each** $R\ge W$ there is $L\ge6000$
with the following property. Assume $n>0$,
$$
 K^{-1}\le D_n|u|\le K,\qquad L|u|\le |P_j|\quad(0\le j<n).
$$
For **every** $k\ge0$ and every $z\in\mathbb C$ with
$$
 |f^j(z)|\ge R|u|/2\quad(j<k),\qquad |f^k(z)|\le 2R|u|,
$$
there is a univalent inverse of $f^k$ on the entire disk
$B(0,\kappa R|u|)$ taking $f^k(z)$ to $z$ when the endpoint belongs
to that disk. In the statement as formalized the same function has
value $z$ at $f^k(z)$ even for $\kappa\le2$. The constructed inverse
actually extends over the larger radius $384\kappa R|u|$. There are
no conditions on the critical orbit beyond time $n$, and no
nonattraction assumption. In particular the constants work for
arbitrarily long excursions.

### Why a one-sided packing estimate is enough

The older [`Backward.uniform_trace`](MandelbrotArea/BackwardUniform.lean)
needed much larger clearance along the orbit than the desired target
radius. That allowed pairwise exclusion of chart centers in both
directions. Here an inverse chart of depth $i$ omits the center of any
chart of depth $j<i$, since the latter maps to zero under $f^j$, so
the derivative of $f^i$ vanishes there. It may contain centers of
later charts. The following argument uses this order explicitly.

Consider finitely many holomorphic disks $g_i$ in a bounded region
$U$, with $g_i(v_i)=c$. The disk $g_i$ omits each earlier $g_j(0)$.
For a disk projection $F$ based at $c$, every holomorphic disk into
the unpunctured remainder based at $c$ lifts through $F$ to a disk
map fixing zero. [`Exterior.price`](MandelbrotArea/RimReturnExteriorPrice.lean)
uses the Möbius reparametrization of $g_i$ taking zero to $c$. Thus
some $w$ of norm at most $|v_i|$ maps to $g_i(0)$ under $F$. Deleting
this point permits composition with a normalized square map at
$\sqrt w$. By [`Projection.descend`](MandelbrotArea/FiniteProjection.lean)
the projection property persists and the norm of the derivative at
zero falls by a factor at most $1-(1-|v_i|)^2/32$.
[`Exterior.Ordered.descend`](MandelbrotArea/RimReturnExteriorList.lean)
therefore gives
$$
 |F_{\rm last}'(0)|\left(1+\tfrac1{32}\sum_i(1-|v_i|)^2\right)
 \le |F_{\rm initial}'(0)|.
$$

Suppose $U=B(0,4)\setminus\{x,y\}$, where
$|c-x|\le B|y-x|$ and $0<|y-x|\le B\sigma$.
[`Exterior.packing`](MandelbrotArea/RimReturnExteriorPacking.lean)
assumes all $g_i(0)$ have distance greater than
$B(\mathrm{cost}(50000,B)+B)\sigma$ from $c$, with
[`Punctures.cost`](MandelbrotArea/UniformOmissions.lean).
The initial projection can be chosen to send the disk of radius
$19999/20000$ into $U$ by
[`finite_avoidance`](MandelbrotArea/FiniteAvoidance.lean).
Schottky's estimate on $(F-x)/(y-x)$ then bounds the image of the
disk of radius $9999/10000$ strictly inside the distances of all
the deleted points. Its rescaling lifts through the final projection.
Schwarz gives
$|F_{\rm last}'(0)|\ge(9999/10000)|F_{\rm initial}'(0)|$.
Hence $\sum_i(1-|v_i|)^2\le1/100$. This argument uses finite
projections only.

### Where the omitted points come from

[`Exterior.Room.roots`](MandelbrotArea/RimReturnExteriorRoots.lean)
uses the deep inverse at $P_n$ to obtain $f^n(x)=0$ with
$|x-c|\le8K|u|^2$. Take $z_0^2=x-c$ and pull back $z_0$ on the
same branch to $y$. Then $f^{2n+1}(y)=0$, $x\ne y$ and
$$
 |c-x|\le40K^2|y-x|,\qquad |y-x|\le40K^2|u|^2.
$$
Indeed $|z_0|$ is at most $4K|u|$ and also at most
$2D_n|y-x|$ by the derivative estimate on the landing disk.
Multiplication yields the first bound. Thus every inverse chart of
depth $>2n+1$ omits both fixed points.

[`Exterior.Room.central`](MandelbrotArea/RimReturnExteriorFirst.lean)
and [`Exterior.Gate.after_twice`](MandelbrotArea/RimReturnExteriorGate.lean)
exclude the earlier cuts. At depths $i<n$ and $n<i<2n+1$ the
critical image is too far from zero. At depth $n$ a chart containing
$c$ stays on the central branch, too small to contain the marked
orbit point. At depth $2n+1$ the critical image is again in the
inner disk and the chart already omits $x$. Distortion again makes
the marked orbit point impossible. At all greater depths, the
marked orbit point in the inner disk is at least $(R|u|/2)^2$ from
$c$, so distortion relative to the same $x$ bounds the chart
center away from $c$.

[`Exterior.History.bound`](MandelbrotArea/RimReturnExteriorHistory.lean)
and [`Exterior.inverse`](MandelbrotArea/RimReturnExteriorPass.lean)
now allow the cuts at all depths, preserving the target derivative.
[`Exterior.Wide.gate`](MandelbrotArea/RimReturnExteriorChoose.lean)
checks the constants with $T=16384\kappa R$ and $L=1000T$.
The [uniform inverse result](MandelbrotArea/RimReturnExteriorUniform.lean)
can be used when estimating transfer through the exterior branches.
It supplies no coverage conclusion by itself.

### A nice neighborhood with a uniform buffer at all exterior returns

[`Exterior.couple`](MandelbrotArea/RimReturnExteriorConstruct.lean)
retains the same quantifier order as `Exterior.uniform` with the extra
choice of $0<\varepsilon\le1/10$ before $W$. Put $r=R|u|$.
There is a connected open $U$ satisfying
$$
 B(0,r)\subseteq U\subseteq B(0,(1+\varepsilon)r).
$$
It is [nice](MandelbrotArea/RimReturnExteriorNice.lean) in the following
sense. If a connected set $S$ meets $U$ and $f^k(S)\subseteq U$, then
$S\subseteq U$.

At each first return $y\in U$ of time $k>0$ with $|y|\ge r/2$,
[`Exterior.Couple.branches`](MandelbrotArea/RimReturnExteriorCouple.lean)
gives a holomorphic inverse $\psi$ of $f^k$ on $B(0,1024r)$ with
$\psi(f^k(y))=y$ and
$$
 \psi(B(0,256r))\subseteq U\setminus\overline B(0,r/4),\qquad
 f^j(\psi(U))\cap U=\varnothing\quad(0<j<k).
$$
The two extension factors are independent of $\varepsilon$.

#### Construction

* Begin with all points reaching a disk of radius $a$ by time $m$.
  Take the connected component containing zero and then the union
  of these components over $m$. The resulting open connected
  [`hull`](MandelbrotArea/RimReturnExteriorNice.lean) has the pullback
  property by relative closedness within the set of points eventually
  reaching the disk.
* [`Extended.band`](MandelbrotArea/RimReturnExteriorBand.lean)
  bounds each finite component by the disk of radius $2a$. Otherwise
  a connected portion outside the initial disk has one point of norm
  $\ge2a$ and another of norm $<3a/2$. At the first time $j$ any
  point of that portion reaches the initial disk, its entire image
  belongs to a component with time bound $m-j$. By induction this
  image lies in the disk of radius $2a$. The [single inverse on the
  connected set](MandelbrotArea/RimReturnExteriorTrace.lean)
  extends over the disk of radius $100a$. It omits zero, so
  [distortion](MandelbrotArea/RimReturnExteriorReach.lean)
  bounds the ratio of the two norms by $121/100$, a contradiction.
* Take this larger nice set $V$ at $a=256r$. Consider all images
  $\psi(V)$ of positive-depth inverses defined on the disk of radius
  $100000r/\varepsilon$. By [`Collar.nested`](MandelbrotArea/RimReturnExteriorTree.lean)
  any two that meet are nested. In fact, if one depth is smaller,
  iterate both by that amount. The shallower image maps onto $V$
  and niceness puts the other image inside $V$. Single-branch
  agreement gives the nesting.
* Adjoin to $B(0,r)$ every such image meeting that disk.
  [`Collar.absorbs`](MandelbrotArea/RimReturnExteriorSaturation.lean)
  now puts every image meeting this union wholly inside it by
  nesting. [`Collar.narrow`](MandelbrotArea/RimReturnExteriorThin.lean)
  bounds the ratio of norms on each image by $1+\varepsilon$.
* [`Collar.pull`](MandelbrotArea/RimReturnExteriorPull.lean)
  proves niceness by induction on the return time of a connected
  set. Any earlier intersection splits the argument into two
  shorter times. Otherwise a point outside the union would have the
  required clearance for the extended inverse. Its entire connected
  set then lies in one enlarged inverse image meeting the union,
  hence inside the union. Finally
  [`Collar.finished`](MandelbrotArea/RimReturnExteriorBranches.lean)
  applies this argument to the exterior first returns.

### Mass arriving from the outer half

Let $U$ satisfy `Couple` and put $W=U\setminus\overline{B(0,r/4)}$.
Take $F$ integrable and holomorphic on $W$, and a measurable set
$E\subseteq U$. Let $S$ consist of any points of $U$ of norm at least
$r/2$ whose first positive return to $U$ lands in $E$. Then
[`Couple.density`](MandelbrotArea/RimReturnExteriorDensity.lean)
proves
$$
  r^2\int_S|F| \ \le\ 262144\,|E|\int_W |F|.
$$
The bound permits singularities anywhere in the deleted central disk.
It is uniform in $\varepsilon$, the times of return and the number of
branches.

* The first return gives a countable family of pairwise disjoint
  open sets $D_i=\psi_i(U)$, after identifying equal domains. See
  [`Branch.agrees`](MandelbrotArea/RimReturnExteriorReturn.lean)
  and [`Domains.represents`](MandelbrotArea/RimReturnExteriorIndex.lean).
* Put $x_i=\psi_i(0)$, $a_i=r|\psi_i'(0)|$,
  $d_i=\operatorname{dist}(x_i,W^c)$ and $B_i=B(x_i,d_i/4)$.
  The quarter theorem gives $B(x_i,a_i/4)\subseteq D_i$ and
  $64a_i\le d_i$. The latter uses the enlarged inverse image
  inside $W$. Distortion and the
  [mean value bound](MandelbrotArea/RimReturnExteriorDisks.lean)
  give $d_i^2|F(\psi_i z)|\le1024\int_{B_i}|F|$ for $z\in U$.
  After change of variables,
  [`Branch.estimate`](MandelbrotArea/RimReturnExteriorEstimate.lean)
  bounds $r^2\int_{\psi_i(E)}|F|$ by
  $4096|E|(a_i/d_i)^2\int_{B_i}|F|$.
* At each $y$ the disjoint disks $B(x_i,a_i/4)$ with $y\in B_i$
  fit into $B(y,\operatorname{dist}(y,W^c))$, and the latter
  radius is at most $2d_i$ for each such $i$. Thus the sum of
  $(a_i/d_i)^2$ over these $i$ is
  [at most 64](MandelbrotArea/RimReturnExteriorOverlap.lean).
  [`Domains.density`](MandelbrotArea/RimReturnExteriorIntegrate.lean)
  integrates this inequality and passes to the countable sum.

## Coverage from deep returns with no energy bound

In `MandelbrotArea.Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift`,
[`exact_period`](MandelbrotArea/RimReturnExteriorCoverage.lean)
proves that for each $A\ge1$ there exist $L\ge6000$, $D>0$ such
that if $c$ has no attracting cycle, $n>0$,
$$
   |D_{n+1}|\le A,\qquad
   L|P_n|\le|P_i|\quad(i<n),
$$
then there is an attracting component $H$ with
$$
   p_H=n+1,\qquad |c-a_H|^2 J_H^2\le D.
$$
Here $P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$, $a_H$ is the center and
$J_H$ is the modulus of the multiplier derivative there. Theorem
`threshold` applies this at infinitely many times to get `Ample c`.
Equivalently, if coverage fails then for each fixed $A$ all sufficiently
late visits with $|D_{n+1}|\le A$ have a predecessor satisfying
$|P_i|<L|P_n|$. See `shallow`. The weighted energy, relative times,
earlier derivatives and later behavior of the central orbit are
unrestricted.

### A single defect at the first return

Work in `Exterior.Sweep` of the preceding section. Let
$U\subset B(0,4)$ and $E\subseteq U$ be measurable. Suppose
$|c|\le2$ and $F-f_*F=G$, with $F,G$ integrable on $B(0,4)$
and $\int_{B(0,4)}|G|\le X$.
Write $S$ for all points in $U$ whose first positive return lands
in $E$. [`sweep`](MandelbrotArea/RimReturnExteriorMass.lean) gives
$$
   \int_E|F|\le \int_S|F|+X .
$$
Define $D$ by first entry in $E$ at a nonnegative time, avoiding $U$
until then. Thus $D\cap U=E$,
$f_c^{-1}(D)\cap U=S$ and $f_c^{-1}(D)\setminus U\subseteq D\setminus U$.
The [one-step transfer estimate](MandelbrotArea/RimReturnExteriorFlow.lean)
with the indicator of $D$ gives the result by cancelling
$\int_{B(0,4)\cap(D\setminus U)}|F|$. This argument does not use
niceness.

### A mass estimate in the critical coordinate

Suppose $u=P_n$, $1/K\le |uD_n|\le K$ and the depth is sufficiently
large for a given large $R$. Choose the nice set above with
$r=R|u|$ and $\varepsilon=2^{-24}$. Take
$E=U\setminus B(0,(1-\varepsilon)r)$. The ratio $|E|/r^2$ is
at most $4\pi\varepsilon$, so
[`small`](MandelbrotArea/RimReturnExteriorRim.lean) bounds
the outer source mass by $\frac14\int_W |F|$ for $F$ holomorphic
on $W$. The [central disk](MandelbrotArea/RimReturnExteriorGap.lean)
$|z|\le|u|$ misses $U$ up to time $n$ and lands in $B(0,r/2)$
at time $n+1$. Consequently the remaining source lies entirely
in $|u|<|z|<(1-\varepsilon)r$.

For a [transfer view](MandelbrotArea/QuadProbeView.lean)
$u^2F(uz)=2a/z^2+v/z+H(z)$ on $1<|z|<2R$, with $H$
holomorphic on $B(0,2R)$, put $I(t)=\int_{1<|z|<t}|u^2 F(uz)|$.
Combining the two source estimates and changing coordinates gives
[`shell`](MandelbrotArea/RimReturnExteriorShell.lean),
$$
   3 I(R)\le 8 I((1-\varepsilon)R)+4X .
$$
Each step requires only a finite depth depending on the chosen radius.

### Eliminating the polynomial approximation assumption

[`chain`](MandelbrotArea/RimReturnExteriorChain.lean)
iterates the estimate a fixed finite number of times to reach radius
at most $R/8$. Suppose $|a|,|v|\le2$. Apply the
[mean bound at radius $R/2$](MandelbrotArea/RimReturnExteriorLower.lean)
and the maximum principle to get, for fixed $K,X$,
$$
  \sup_{|z|<R/2}|H(z)|\le C\left(1+\max_{|z|\le R/8}|H(z)|\right).
$$
Here [`propagate`](MandelbrotArea/RimReturnExteriorPropagate.lean)
allows any sufficiently large fixed $R$ and requires a depth depending
on $R$. Assume $1\le 2K|H(0)|$ and denote the smaller maximum by $M$.
The right side is at most $C(1+2K)M$. Put $D=C(1+2K)$ and choose
$N$ so that $D2^{-N-1}\le1/2$. The polynomial $P_b$ of degree at most
$N$ from [`Jet.build`](MandelbrotArea/QuadTaylorData.lean)
then approximates $H$ with error at most
$DM(4/R)^{N+1}|z|^{N+1}$ on the half disk.
At the smaller maximum [`visible`](MandelbrotArea/RimReturnExteriorJet.lean)
gives $M\le2(N+1)\|b\|R^N$. Therefore for every prescribed radius
$P\ge1$ one can first fix $R$ so large that the error is at most
$\|b\||z|^{N+1}/P$ throughout that disk, and then fix the depth.
The constant coefficient ensures $\|b\|\ge 1/(2K)$.
[Normalizing by $\|b\|$](MandelbrotArea/RimReturnExteriorPacket.lean)
would give transfer packets of unbounded radius with fixed order,
contradicting [`Packet.bounded`](MandelbrotArea/QuadTaylorTraces.lean).
Thus [`Sweep.exclude`](MandelbrotArea/RimReturnExteriorExclude.lean)
holds for every analytic regular part as above.

### Continuing a parameter inverse using only positions

Return to `ExteriorLift`. For $s_n=D_nP_n$ and
$x_i=\log |P_i/P_n|$, [`bounds`](MandelbrotArea/RimReturnExteriorVelocity.lean)
gives $s_n'\ne0$ and, for every fixed $\delta>0$ at sufficient depth,
$$
 \left|\frac{P_i'}{P_i}-\frac{P_n'}{P_n}\right|
   \le\delta x_i\left|\frac{s_n'}{s_n}\right| \quad (i<n).
$$
As in [the transfer comparison](TransferEstimate.md), subtract
a multiple of the simple-pole test for the difference of velocities
to cancel the parameter pole. [`compare`](MandelbrotArea/RimReturnExteriorCompare.lean)
now invokes `Sweep.exclude`. No estimate for $s_i'$ at earlier
times is needed.

For fixed $0<\rho<1$, on a partial inverse
$s_n(g(w))=(1+w)s_n(c)$, allow only
$|x_i(g(w))-x_i(c)|\le x_i(c)/2$. With
$\delta=(1-\rho)/8$ the [speed estimate](MandelbrotArea/RimReturnExteriorSpeed.lean)
improves this factor to $1/4$. The smaller closed region is compact
and the inverse has no critical point there.
[Continuation](MandelbrotArea/RimReturnExteriorInverse.lean) gives
the [full relative disk](MandelbrotArea/RimReturnExteriorBranch.lean).
The existing [attracting patch](MandelbrotArea/QuadTrackPatch.lean)
and [score bound](MandelbrotArea/QuadTrackRadius.lean) finish the proof.

The unresolved case includes critical orbits whose bounded terminal
derivative visits all eventually have an earlier point of comparable
or smaller modulus. Infinite renormalizability alone has not been
shown here to imply `Ample c`.


### Counting visits with unbounded terminal derivatives

In `ExteriorLift.Free` the [relative disk](MandelbrotArea/RimReturnExteriorHop.lean)
preserves any prescribed finite depth after increasing the initial threshold.
A [finite chain](MandelbrotArea/RimReturnExteriorWalk.lean)
of these disks around the origin continues the center inverse to
[any prescribed radius](MandelbrotArea/RimReturnExteriorFull.lean).
In particular [`isolate`](MandelbrotArea/RimReturnExteriorIsolate.lean)
proves that for each $A\ge1,T>0$ all sufficiently deep returns of
terminal derivative $E_n=|D_{n+1}|\le A$ give a closest center
with period exactly $n+1$, parameter gain greater than $T$ and
score at most $4E_n^2$. The returned center also has a shape window
of radius at least $T$ in conformal units.

Taking the maximum of the finitely many required thresholds up to
$\lceil E_n\rceil$ supplies [a universal nondecreasing function](MandelbrotArea/RimReturnExteriorGrowth.lean)
$\Lambda$ of $E_n$. [`Depth.frequency` and `Depth.sequence`](MandelbrotArea/RimReturnExteriorFrequency.lean)
now give `Ample c` for $c$ outside the attracting locus if, for some
$K>0$ and every sufficiently large $N$, there are at least $N$
distinct $n>0$ with
$$
 E_n^2\le KN,\qquad
 \min_{i<n}|P_i|\ge\Lambda(E_n)|P_n|.
$$
In particular, it suffices to have a sequence of such deep returns with
$E_{n_j}^2=O(j+1)$. Neither the existence of these returns for general
infinitely renormalizable parameters nor an effective upper bound for
$\Lambda$ is established here.

## Other inverse estimates

The following sections retain the earlier estimates. Those assuming
both `Missing c` and `InfiniteReturns c` are superseded by the theorem
above. The finite estimates under `NoShort` remain independent results.

**An unconditional first-entry estimate.** The following statements
require only `NoShort c n`, the absence of an attracting cycle through
the indicated duration. Put $E=\exp(1024\cdot10^{23})$.
For $y=f^n(x)$ with $n>0$, assume $|f^j(x)|\ge R>0$ for $0\le j<n$
and $|y|<R$. Then there is an analytic inverse of $f^n$ through $x$
over the disk $B(y,(R-|y|)/(4E))$, and
$
 R-|y| \le 16 E |x|\, |(f^n)'(x)|.
$
See [`Gap.entry_inverse` and `Gap.entry_derivative`](MandelbrotArea/RimReturnGapInverse.lean).
This depends on the depth of entry and is uniform in the duration,
including when the critical orbit has many visits near the target.

For a **return** starting with $|x|\le R$, put $y=f^{n+1}(x)$, assume
$|y|<R$ and $|f^j(x)|\ge R$ for $0<j<n+1$. Under `NoShort c (n+1)`,
[`Gap.first_return`](MandelbrotArea/RimReturnGapReturn.lean) gives
$
 R-|y|\le36 E R^2 |(f^n)'(f(x))|,\qquad
 |x|(R-|y|)\le18 E R^2 |(f^{n+1})'(x)|.
$
In the inverse and return statements one can replace $R-|y|$ by
**any** $d>0$ with $|y|+d\le 2R$ and $|f^j(x)-y|\ge d$ at each
of the indices tested for $|f^j(x)|\ge R$. This permits $|y|\ge R$.
See `Gap.inverse` and `Gap.travel` in the same files.

### Two cuts in the inverse construction

1. Start with $g_0(v)=y+dv$. Keep univalent disks $g_i$ with
   $g_i(0)=f^{n-i}(x)$ and $f^i g_i$ univalent into $B(y,d)$.
   Before the next square root, cut off $y$ if present and $i>0$,
   then cut off $c$ if present. This
   [preserves](MandelbrotArea/RimReturnGapLift.lean)
   the property that every strictly intermediate image of $g_i$
   misses $y$.
2. Keep separate records at $y$ and $c$. Within each record, every
   disk omits the centers of all the other disks. In the direction
   $i<j$, the center of $g_j$ lands outside $B(y,d)$ under $f^i$.
   For $j<i$ its center would force $f^j g_i$ to contain $y$.
   For $j=0$ this is excluded in the record at $c$ by making the cut
   at $y$ first. See [`Route.misses`](MandelbrotArea/RimReturnGapRoute.lean).
3. At either cut, write $g_i(v)$ for the encountered point. Then
   $|v|\ge1/128$. For a cut at $y$, the center is at distance at
   least $d$ and the chart omits some point within $2d$ of $y$.
   Otherwise $f^i$ would trap the disk. For a cut at $c$, the center
   is at distance at least $R^2$ since the next marked preimage
   has modulus at least $R$. There is an omitted point within $8R^2$
   of $c$ since $f^{i+1}$ maps the chart into $B(c,4R^2)$.
   Apply [distortion](MandelbrotArea/RimReturnGapTrap.lean).
4. Apply the [two-sided packing construction](CuspPacking.md)
   to each record, using the full area of the lifting disk.
   [`Gap.mass`](MandelbrotArea/RimReturnGapMass.lean) gives
   $\sum(1-|v|)^2\le10^{23}$ for each record, including deep cuts.
   Each cut retains a fraction at least $\exp(-512(1-|v|)^2)$
   of the derivative. Use the round cut for $|v|\ge1/2$ and the
   dilation $z\mapsto vz$ otherwise. The
   [two estimates](MandelbrotArea/RimReturnGapCut.lean)
   [multiply](MandelbrotArea/RimReturnGapCost.lean) to give
   $|(f^n g_n)'(0)|\ge d/E$. Koebe's quarter theorem supplies the
   inverse. When $n>0$ its image omits zero, so the quarter theorem
   again gives the entry derivative bound.
5. For the return estimate apply the construction starting at $f(x)$.
   The final chart still omits a point within $8R^2$ of $c$ by the
   same trapping argument. Its derivative at zero is at most $36R^2$
   by the quarter theorem, which gives the two return inequalities.

### An arbitrary target with no radius restriction

One can remove the comparison with $R$ completely when the initial
point is closest to the critical value. Write $x_j=f^j(x)$ and assume
$n>0$, `NoShort c n`, $x_1,\ldots,x_n\ne c$ and
$
 |x-c|\le |x_j-c| \quad(1\le j\le n).
$
Put $d=\min_{0\le j<n}|x_n-x_j|$ and
$b=\min_{1\le j\le n}|x_j-x|$. Then
[`Gap.protected_inverse` and `Gap.ratio`](MandelbrotArea/RimReturnGapRatio.lean)
give an inverse through $x$ over $B(x_n,d/(4E))$ for $d>0$, and
$
 d\le 12 E b\, |(f^n)'(x)|.
$
The terminal value can lie anywhere. Every chart at a depth $i<n$
omits $x$, since $f^i(x)$ lies outside the target. Use this extra
[omission](MandelbrotArea/RimReturnGapOrigin.lean) to keep encounters
with $c$ away from the origin. At the final chart each $x_j$ for
$0<j<n$ is omitted since it would land at $x_n$ in $n-j$ steps.
A point at distance at most $2d$ from $x_n$ is omitted by the
trapping argument. The quarter theorem gives the derivative estimate.

There is a consequence for the
[two-sided weighted orbit](Landing.md) $(Y_j,w_j)$ forced by
`Missing c`. For each fixed integer $j$, $p\in\mathbb N$ and
$\epsilon>0$, whenever $|Y_{j-n}|\le R$ with $R$ small enough,
[`Gap.rapid`](MandelbrotArea/RimReturnGapSelf.lean) gives
$
 0<k\le n,\qquad |Y_{j-k+1}-Y_{j+1}|<\epsilon R^p.
$
This time both points are on the **same orbit**. Indeed take
$Y_{j-m}$ of minimum modulus in the specified segment and start at
$Y_{j-m+1}$. The derivative to $Y_{j+1}$ is $w_{j-m}/w_j$,
so [`Gap.revisit`](MandelbrotArea/RimReturnGapOrbit.lean)
bounds the nearest return distance by $48 E w_{j-m}/w_j$.
Use the weight estimate at exponent $p+1$. At $j=0$, given any level
of period $q$ with all $|X_{lq}|\le R$, one can take $0<k<q$
and $|(f^k)'(Y_{1-k})|\le 1$ by `Gap.level`.

### One possible deep encounter for an arbitrary initial point

Keep the previous notation $x_j,d,b$ and assume $n>0$, `NoShort c n`,
$d>0$, $x_1,\ldots,x_n\ne c$. Let $q$ minimize $|x_q-c|$ among
$1\le q\le n$. For any $0<\kappa\le1$, suppose
$\kappa |x_j-c|\le|x_q-c|$ for some $0\le j\le n$ distinct from $q$.
A positive $\kappa$ always exists by taking $j=0$.

* [`Gap.single_inverse` and `Gap.single_ratio`](MandelbrotArea/RimReturnGapSingle.lean)
  give an inverse over $B(x_n,\kappa d/(4E))$ and the bound
  $\kappa d\le 12 E b\, |(f^n)'(x)|$.
* In fact, write $L_i=|(f^i)'(x)|$. For every $i<n$, $j\le n$ with
  $i\ne j$,
  $
     \kappa d L_i\le 12 E L_n |x_i-x_j|.
  $
  For $I\subseteq\{0,\ldots,n-1\}$ and $R\ge|x_n|$ with
  $|x_i|\le R$ on $I$, this implies
  $
     \sum_{i\in I}(\kappa d L_i)^2 \le (48 E R L_n)^2 .
  $
  Apply [`Gap.Route.spread`](MandelbrotArea/RimReturnGapSpread.lean)
  and [`Gap.Route.area`](MandelbrotArea/RimReturnGapArea.lean) to the
  chart in `Gap.single_size`.

Indeed, after the cut at $x_n$, a chart centered at $x_l$ omits all
other marks. Earlier marks would violate target avoidance. Later ones
would hit $x_n$ too soon. Thus at a cut $g_i(v)=c$ with $l\ne q$,
the omitted $x_q$ keeps $|v|\ge1/128$. At $l=q$ use the omitted
$x_j$ instead. Then $\kappa\le128|v|$ by
[`Gap.relative`](MandelbrotArea/RimReturnGapPenalty.lean). The
[derivative calculation](MandelbrotArea/RimReturnGapWeighted.lean)
therefore incurs the factor $\kappa$ only once. Apply the quarter
theorem to all intermediate charts for separation and pack disks
of radii $\kappa d L_i/(24 E L_n)$ for the square sum.

### Application at derivative records

On the critical orbit write $d_n=\min_{i<n}|P_i-P_n|$ for $n>0$.
For `NoShort c n`, let $j\le n$, $i<n$, $i\ne j$. Then
$
 d_n D_i \le 12 E D_n |P_i-P_j|.
$
In particular $d_n/D_n \le 12 E d_i/D_i$ for $0<i<n$.
At a derivative record `Low c A n`, meaning $D_n\le A D_i$ for
all $i\le n$, every earlier pair is separated by $d_n/(12 E A)$.
For any closed disk of radius $R$ containing $P_n$, take $I$ to be
any set of earlier times with $P_i$ in that disk. Then
$
 d_n^2\sum_{i\in I} D_i^2\le (48 E D_n R)^2,\qquad
 d_n^2 |I|\le (48 E A R)^2 .
$
The first bound holds without `Low`. See
[`Gap.critical_spread`, `Gap.normalized`, `Gap.low_spread`,
`Gap.critical_area` and `Gap.low_count`](MandelbrotArea/RimReturnGapCritical.lean).

### Weights retained at the closest returns

For the weighted orbit above, fix $j$ and $m>0$ minimizing
$|Y_{j-i}|$ at $i=m$ among $0\le i\le m$. Put $Z_i=Y_{j-i+1}$,
and choose a closest return $k$, so
$d=|Z_k-Z_0|=\min_{1\le i\le m}|Z_i-Z_0|$. The full segment starts
closest to $c$, so take $\kappa=1$. Then
[`Gap.orbit_spread` and `Gap.orbit_area`](MandelbrotArea/RimReturnGapOrbitSpread.lean)
give
$
 d w_j\le 12 E w_{j-i}|Z_i-Z_l|
 \quad(1\le i\le m,\ 0\le l\le m,\ l\ne i),
 \qquad
 \sum_{i=1}^m(d w_j/w_{j-i})^2\le(96E)^2.
$
Taking $i=k$, $l=0$ yields $w_{j-k}\ge w_j/(12E)$.
[`Gap.retained`](MandelbrotArea/RimReturnGapRetained.lean) gives this
additional conclusion for the return in `Gap.rapid`. In particular the
multiplier in `Gap.level` can be chosen in $[1/(12E),1]$ by
`Gap.level_retained`. These conclusions still permit both very small
terminal clearance and very small intermediate weights.

### Results assuming `Missing c`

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

## A weighted inequality along every finite orbit segment

Assume `Missing c`. Write $z_i=f^i(x)$ and
$L_i=|(f^i)'(x)|$ for **any** starting point $x$. For every fixed
$K>0$, at all sufficiently small $R>0$, every segment ending at
$|z_n|\le R$ satisfies
$
 K\sum_{\substack{0\le i<n\\ |z_i|\le R}}\sqrt{L_{i+1}}
 \ \le\
 \sqrt R\sum_{\substack{0\le j\le n\\ |z_j|<2R}}\sqrt{L_j}.
$
The threshold on $R$ is independent of $x,n$.
See [`Gap.transfer` and `Gap.failed_mass`](MandelbrotArea/RimReturnGapTransfer.lean).
This is another test for excluding `Missing c`. In particular, one may
restrict the left side to $R/2\le|z_i|\le R$ and replace
$\sqrt{L_{i+1}}$ by $\sqrt{R L_i}$ there.

* Start a segment at $u$ with $|u-c|\le R^2$. At the first entrance
  $v=f^j(u)$ into $B(0,d)$, $R\le d\le2R$, put $h=d-|v|$ and
  $W=\sqrt{R |(f^j)'(u)|}$. Then
  [`Gap.gain`](MandelbrotArea/RimReturnGapStep.lean)
  gives $Kh\le RW$. For $h\ge\eta R$, take the previous
  `Missing.factor` at a fixed ratio depending on $\eta$ to get
  $W\ge2K$. For $h\le\eta R$, the unconditional `Gap.derivative`
  yields $h\le132 E R W^2$. Use $\eta=1/(132 E K^2)$.
* Start at $d=2R$. Charge the interval from $\max(R,|v|)$ to $d$
  to $W$, then use that new lower endpoint as the next radius.
  On any segment reaching the closed disk of radius $R$,
  [`Gap.entered`](MandelbrotArea/RimReturnGapSweep.lean)
  bounds the sum of the charged weights below by $K$.
* Apply this for each $i<n$ with $|z_i|\le R$, starting at
  $u=f(z_i)$ and ending at the next visit to the closed disk.
  Multiplication by $\sqrt{L_{i+1}}$ [changes each weight](MandelbrotArea/RimReturnGapWeights.lean)
  to $\sqrt{R L_j}$ at its global index $j$. These indices lie
  in [disjoint intervals](MandelbrotArea/RimReturnGapPartition.lean)
  because the initial visit is excluded and the next is included.
  Summation gives the claim.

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

## Complex directions at a first entrance

Write $y=f^m(x)\ne0$ and $L=|y|$. For any fixed $C,K>0$ suppose
$
 |x-c|\le (CL)^2,\qquad |f^j(x)|\ge L\quad(j<m),\qquad
 L |(f^m)'(x)|\le K.
$
Under `Missing c`, [`Missing.angular`](MandelbrotArea/RimReturnAngular.lean)
gives an earlier $j<m$ with $|f^j(x)-y|=o(L)$ as $L\downarrow0$,
uniformly in $m,x$. In particular at a record $|P_n|\le|P_j|$
for all $j<n$, a bounded $D_{n+1}$ forces some $P_j$ with
$|P_j-P_n|=o(|P_n|)$ by `Missing.record_near`. This controls
both radius and argument.

The proof uses an inverse on a general target. Let $F,f$ be univalent
maps of the unit disk into $B(0,1024R)$, fixing zero, with
$f(\mathbb D)\subseteq F(B(0,\alpha))$ for fixed $0<\alpha<1$.
Assume $y=f(v)$ with $|v|\le r<1$, $|y|\ge R$, and each $f_c^j(x)$
for $j<m$ has modulus at least $2R$ and is at distance at least $\eta R$
from $F(\mathbb D)$ for fixed $\eta>0$. Here $f_c$ denotes iteration
of the quadratic map and $f$ only the smaller chart. Then
[`Missing.shape_entry`](MandelbrotArea/RimReturnShapeEntry.lean)
gives a univalent $G$ with $f_c^m G=f$ and $G(v)=x$.
If $|x-c|=O(R^2)$ then $R|(f_c^m)'(x)|\to\infty$ uniformly by
[`Missing.shape_factor`](MandelbrotArea/RimReturnShapeFactor.lean).

For the general target the [two-sided omission proof](MandelbrotArea/RimReturnShapeBudget.lean)
uses avoidance of $F(\mathbb D)$ along the central orbit.
[The cuts](MandelbrotArea/RimReturnShapeCuts.lean) track the derivative
loss in the coordinate of $F$. This
[recovers](MandelbrotArea/RimReturnShapeRestore.lean) the needed compact
subdisk of that coordinate. [`Missing.shape_guard`](MandelbrotArea/RimReturnShapeGuard.lean)
transfers avoidance to the central orbit while lifting.
For the angular conclusion use $w=y/2$, $R=|w|$, and
[the disk centered at $w$](MandelbrotArea/RimReturnDiameter.lean)
of radius $BR$ for $B>1$ close to 1. A slightly smaller disk still
contains $0,y$. By `Missing.diameter_factor` the earlier orbit must
meet the first disk. The parallelogram identity and the lower bound
$|f_c^j(x)|\ge 2R$ give the conclusion.

The angular estimate permits an endpoint slightly larger than the
earlier radii. [`Missing.neighbor`](MandelbrotArea/RimReturnNeighbors.lean)
uses the last earlier central visit and the
[nearest-point estimate](MandelbrotArea/CriticalNeighbor.lean)
to obtain a previous $P_j$ close to $P_n$ with $D_{j+1}\le16D_{n+1}$
under a bound on derivative quotients at earlier central visits.
There is a version with **arbitrarily small** preceding derivatives.
For each fixed $N$, $K\ge1$, and $\epsilon>0$,
[`Missing.packets`](MandelbrotArea/RimReturnPackets.lean)
gives arbitrarily small $P_n$ with $D_{n+1}$ arbitrarily small
and $N$ earlier points $|P_i|>|P_n|$ with
$|P_i-P_n|<\epsilon|P_n|$. Whenever $i<j$ are two of the selected
indices, including $n$, one has $K D_{i+1}<D_{j+1}$.
Use the [last visit](MandelbrotArea/RimReturnDirectedDrop.lean)
to the union of a central disk and a neighborhood of the endpoint,
then [iterate](MandelbrotArea/RimReturnCluster.lean) while keeping
all selected points near $P_n$.

## A connected band at every small scale

Here is a stronger geometric consequence of `Missing c` for the complex
parameter problem. Fix $0<\epsilon\le1$ and $K\ge1$. For **every**
sufficiently small $R>0$ and every $B>0$,
[`Missing.bands`](MandelbrotArea/RimReturnCrosses.lean) supplies
$n$ with $R\le|P_n|\le4R$ and $D_{n+1}<B$, and a finite set
$I\subset\{0,\ldots,n-1\}$ with all the following properties.

* $4R<|P_i|\le257R$ for $i\in I$ and some $|P_i|>128R$.
* For all $i<j$ in $I\cup\{n\}$, $K D_{i+1}<D_{j+1}$.
* The following union is connected.
  $
    \overline B(0,4R)\ \cup\
    \bigcup_{i\in I}\overline B(P_i,\epsilon R).
  $

Thus the disk centers are drawn from a single orbit, have a prescribed
derivative ordering, and make an arbitrarily fine chain on the relative
scale. The threshold on $R$ is independent of $B$.

### Construction

1. The inverse result for general targets applies to the neighborhood
   of any connected set $U\subseteq\overline B(0,256R)$ containing $0$
   and the terminal point $y$, where $|y|\ge R$. Suppose $f^m x=y$,
   $|x-c|=O(R^2)$, and $f^j(x)$ stays at least $2R$ from zero and
   at least $\epsilon R$ from $U$ for $0\le j<m$. Then
   $R|(f^m)'(x)|\to\infty$ uniformly by
   [`Missing.connected`](MandelbrotArea/RimReturnConnected.lean).
2. If $B(0,2R)\subseteq U$ and $y=P_m$, take the last $k\le m$
   with $X_k$ in the $\epsilon R$ neighborhood of $U$. The previous
   step applied with $x=f(X_k)$ and duration $m-k$ gives
   $K D_k<D_{m+1}$ uniformly, by `Missing.connected_drop`.
3. Choose $n$ with $|P_n|\le4R$, $D_{n+1}<B$ and
   $D_{n+1}\le D_k$ at every earlier $X_k$ in the central disk.
   Existence follows from the annular result of [Landing](Landing.md).
   The quotient estimate `Missing.ratio` forces $|P_n|\ge R$.
   Start with the central disk and $m=n$. The preceding $X_k$ in
   step 2 must be outside the central disk, so $k>0$. Write $i=k-1$.
   Add the disk about $P_i$ to $U$. It meets $U$, and the derivative
   ordering is preserved. If $|P_i|\le128R$, repeat with $m=i$.
   [`Shape.prolong`](MandelbrotArea/RimReturnProlong.lean)
   terminates by strict decrease of the time index.

### Uniform access to a connected set

To justify step 1, normalize $R$ to one. For fixed $\eta>0$,
[`Shape.uniform`](MandelbrotArea/RimReturnUniform.lean)
gives $r<1$ so that any $y\in U$ as above can be reached at $|v|<r$
by a univalent map $F$ of the disk with $F(0)=0$ and image within
$\eta$ of $U$ and in $B(0,1024)$. The map may depend on the endpoint.

* Inside a bounded open neighborhood, take a shortest
  [chain of open disks](MandelbrotArea/RimReturnWalk.lean) from zero
  to the endpoint. Nonadjacent disks cannot meet. The union $P$ admits
  analytic square roots of nonvanishing analytic functions by
  [gluing on connected overlaps](MandelbrotArea/RimReturnPatch.lean).
* The [finite projections](CuspPacking.md) can then be constructed
  with an [analytic section](MandelbrotArea/RimReturnSection.lean)
  $G$ on $P$ with $G(0)=0$. For any prescribed $t<1$ the projection
  $H$ sends $B(0,t)$ into $P$ and satisfies $H G=\mathrm{id}$ on $P$.
  The [identity theorem](MandelbrotArea/RimReturnApproximation.lean)
  gives $G H=\mathrm{id}$ on $B(0,t)$. Every such $G$ obeys a common
  bound $|G(y)|\le r_y<1$ by
  [Schwarz's lemma along the chain](MandelbrotArea/RimReturnAccess.lean).
  Take $t>r_y$ and use $H(tz)$.
* [Compactness](MandelbrotArea/RimReturnCorridor.lean) allows one
  coordinate bound for a compact connected subset of the neighborhood.
  Cover the normalized disk by finitely many small disks. For each
  possible selection meeting $U$, their closed union is connected
  since each meets $U$. Use the doubled open disks as the neighborhood.
  Only finitely many selections occur, giving a common bound.
  [Rescaling](MandelbrotArea/RimReturnScale.lean) now gives the
  two charts needed by `Missing.shape_factor`.

## First entrances near every point of a small level

Assume `Missing c`. Given $A>1$ and $\epsilon>0$, consider any
sufficiently small level of period $n+1$ with filled set $K$ and
$R=\max_{z\in K}|z|$. At **every** point $y\in f(K)$ there is a
point $x\in f(K)$ with $|x-y|\le\epsilon R^2$ satisfying all the
following first entrance restrictions simultaneously. For every
$d\in[R,256R]$, the first index $i\ge0$ with $|f^i(x)|<Ad$ has
$
 i<n,\qquad d<|f^i(x)|<Ad .
$
See [`Missing.level_rims`](MandelbrotArea/RimReturnBoundary.lean).
The index depends on $d$, while one $x$ works on the entire interval.
In particular this concerns the first visit to each outer disk, quite
apart from the ordered last visits along a single inverse orbit.

### Intersections of inverse branches

All the estimates are uniform over depths and over the number of
branches. Let $g,G$ be univalent on the unit disk with $f^i g=h$,
$f^j G=H$ for $i<j$. Assume $h,H$ are univalent, fix zero, have images
inside $B(0,1024R)$ and $|h'(0)|\ge R$. Suppose
$|f^k G(0)|\ge R$ for $k<j$.
For each fixed $r<1$, intersection of
$g(\overline B(0,r))$ and $G(\overline B(0,r))$ implies
$
 |G'(0)|=o(|g'(0)|)\quad\text{as }R\downarrow0 .
$
[`Missing.overlap`](MandelbrotArea/RimReturnOverlap.lean)
uses $J=f^i G$. At an intersection $G(w)=g(v)$ one has
$J(w)=h(v)$. Since $J$ omits zero, distortion gives $|J(0)|=O(R)$.
The orbit of $J(0)$ lands at zero in $j-i$ steps with all earlier
moduli at least $R$. Its derivative tends to infinity under `Missing c`,
so $|J'(0)|=o(R)$. Compare derivatives at $v,w$ by the chain rule,
then apply Koebe distortion to return to the origins.

For $r<\alpha<1$, if the $r$ part of $g$ meets the $\alpha$ part
of $G$, the latter fits entirely in the $\alpha$ part of $g$ by
[`Missing.inside`](MandelbrotArea/RimReturnOverlapInside.lean).
This also controls indirect intersections. A connected set covered by
finitely many $r$ parts, one per depth with the same estimates at each,
lies in the $\alpha$ part of the earliest branch it meets.
[`Overlap.union`](MandelbrotArea/RimReturnClusterUnion.lean)
removes the earliest branch and applies induction to each remaining
connected component. Every relevant component touches the removed
$r$ part. The open version
[`Missing.cover`](MandelbrotArea/RimReturnCover.lean)
allows arbitrarily many branches and multiple branches of the same
depth over a common target.

### Varying the radius and depth

For disk targets with radii between $R$ and $1024R$, use the same
induction ordering first by depth, then by **decreasing** radius.
When two branches of equal depth meet, the smaller target gives the
restriction of the other branch, by analytic continuation.
See [`Missing.group`](MandelbrotArea/RimReturnDepthOrder.lean).
This leads to the following uniform estimate. Suppose $S$ is connected
and meets $\overline B(c,(CR)^2)$ for a fixed $C>0$. Assume **each**
$x\in S$ has some $m\ge0$ and some $R\le d\le256R$ with
$
 |f^m(x)|\le d,\qquad |f^j(x)|\ge Ad\quad(j<m).
$
Then $\operatorname{diam} S=o(R^2)$ by
[`Missing.varying`](MandelbrotArea/RimReturnVariable.lean).
Both $d$ and $m$ can depend on $x$. Indeed the first entrance result
places each such point in a compact part of a guarded inverse disk,
with a fixed margin. Join two points by a finite chain, apply the
ordered union estimate, and use the diameter bound on a single disk.

In the open union of these inverse subdisks, each connected component
meeting the indicated neighborhood is therefore small. If $S$ has
larger diameter, it must meet the complement near its marked point.
Otherwise the component's intersection with $S$ is relatively open
and closed in $S$. [`Missing.near_rims`](MandelbrotArea/RimReturnBoundary.lean)
applies this to a connected set mapped into $\overline B(0,R)$ after
$m$ steps. The point in the complement must enter every outer disk
through its peripheral annulus before step $m$. For a level take
$S=f(K)$ and $m=n$.

## Growth of stopping times

Fix $0<\tau\le1/8$. At any [first wide pullback](FullPull.md)
$(R,\tau,n,S)$ write $i(d)$ for the stopping depth over $B(0,d)$.
Assume `Missing c`. For **every** $1<A<B$ and positive integer $N$,
[`Missing.growth`](MandelbrotArea/RimReturnStopGrowth.lean) gives
$
 N i(BR)<i(AR)\le n
$
at all sufficiently small $R$. In particular $i(BR)=o(n)$ for every
fixed $B>1$. These estimates are uniform over the choice of pullback.
The proof uses both the critical orbit and the geometry of its inverse.

1. Fix $0\le r<1$ and $L,C>0$. Take a stop with inverse $G$ over $B(0,d)$,
   $R\le rd$ and $d\le LR$. If $k<i=i(d)$ and a point
   $x\in f^k G(\overline B(0,rd))$ has $|x|\le CR$, then
   $|(f^{i-k})'(x)|\to\infty$, $|x|\ge R-o(R)$, and the whole image
   $f^k G(\overline B(0,rd))$ has diameter $o(R)$. Indeed each intermediate
   image contains a point of modulus at least $R$ by minimality.
   Each omits zero by univalence of the full iterate. Distortion
   therefore gives a uniform lower bound proportional to $R$ on the
   central orbit, which ends at zero. A bounded derivative on the
   central orbit when this point is $O(R)$ would contradict `Missing c`.
   Transfer the estimates to the compact disk by distortion.
   See [`Missing.small_sheet`](MandelbrotArea/RimReturnCompact.lean)
   and [`Missing.stopped`](MandelbrotArea/RimReturnStopped.lean).
2. At a second stop of depth $j\ge i$ with $|P_j|\le rd$ one has
   $G(P_j)=P_{j-i}$. For **every** $j-i\le k<j$ with $|P_k|\le CR$,
   [`Missing.window`](MandelbrotArea/RimReturnWindow.lean) now gives
   $D_j\ge K D_k$ for any fixed $K>0$ at sufficiently small scales.
3. Write $\Delta_i=d-|P_i|$. [`Stop.forward` and `Stop.backward`](MandelbrotArea/RimReturnPayment.lean)
   give $\Delta_i\le 4d^2 D_i$ and
   $\Delta_i D_i\le U=10L^2/((1-r)^2\tau)$ by Koebe's theorem
   and the absence of a trapping disk. Suppose $R\le re$, $e\le d$
   and the derivatives at distinct stops in $[e,d]$ grow by at least
   a factor two with increasing depth. Moving from $d$ to $|P_i|$
   strictly increases the depth if the latter radius is still in the
   interval. Summing the two bounds by geometric series gives
   $d-e\le 8(LR)^2 D_{i(e)}$ and $(d-e)D_i\le 2U$.
   See [`sweep`](MandelbrotArea/RimReturnSweep.lean).
4. Suppose $i(AR)\le 2i(BR)$. Choose $A<X<Y<Z<B$.
   Every pair of distinct stopping depths from $[AR,ZR]$
   then differs by at most $i(BR)$. Step 2 on the disk $BR$
   gives derivative growth by an arbitrary fixed $K\ge2$.
   Since $XR<|P_{i(YR)}|$ at small scales by
   [`Missing.peripheral`](MandelbrotArea/FullPullAnnulus.lean),
   $i(YR)<i(XR)$. Step 3 for $[YR,ZR]$ and $[AR,XR]$
   with $L=Z$, $r=1/A$ gives
   $K(X-A)(Z-Y)\le16 Z^2 U$ by [`Steep.bound`](MandelbrotArea/RimReturnGrowth.lean).
   This contradicts the choice of a large enough $K$.
   Hence [`Missing.double`](MandelbrotArea/RimReturnDoubling.lean)
   gives $2i(BR)<i(AR)$. Subdividing the band gives the general result.

For **any** wide pullback ending at time $n$, choose the first one with
the same $R,\tau$ and use three stops with radii $BR,CR,AR$, $A<C<B$.
Then $p=i(BR)+1$ satisfies $Np<n$ and $AR<|X_p|<BR$.
[`Missing.wide_early` and `Missing.level_early`](MandelbrotArea/RimReturnEarly.lean)
give this conclusion on every sufficiently small level of period $n+1$
with filled radius $R$. For levels apply the wide pullback result to
$f(K)$ with target $DR$, $1<D<A$, and constants $A/D,B/D$.
The point at this early time need not be the synchronized translate
obtained above.

## A barrier of preimages at small derivative

The following obstruction holds for every `InfiniteReturns c` without
assuming `Missing c` or any failure of coverage. Put
$D=|P_n|^2=|P_{n+1}-c|$.
For each $\eta>0$ there exists $\delta>0$ such that if
$| (f^{n+1})'(c)|<\delta$, every connected set
$U\subset\overline B(c,256D)$ containing $c$ and $P_{n+1}$ has
$
   \exists j\le 2n+1,\qquad f^j(z)=0,\qquad
   \operatorname{dist}(z,U)<\eta D
$
for some $z$. See [`Barrier.separates`](MandelbrotArea/RimReturnBarrier.lean).
In [`Barrier.corridor`](MandelbrotArea/RimReturnBarrier.lean) one can
replace $2n+1$ by $m+n+1$ given $f^m(y)=0$ and $|y-c|\le K D$,
with the threshold also depending on $K$. This is most informative
when the initial disk $B(c,\eta D)$ is known to contain no preimage by
the indicated depth. The statements also cover the case of an earlier
preimage already in that disk.

Indeed the [clearance estimate](CuspPacking.md) supplies such a
$y$ with $m\le n$ and $K=2\cdot10^{121}$. If the neighborhood of
$U$ contains no indicated preimage, $|y-c|\ge\eta D$. Choose a
univalent chart $g$ on the unit disk based at $c$ with image in the
neighborhood, $|g'(0)|\le1024D$, and $g(v)=P_{n+1}$ at a uniformly
bounded $|v|\le r<1$ by the connected access result. The function
$
 H=\frac{f^{n+1}g-c}{y-c}
$
omits $0,1$ and has no critical point. It satisfies $|H(0)|\le1/\eta$
and $|H'(0)|\le1024 |(f^{n+1})'(c)|/\eta$. By
[`Barrier.small`](MandelbrotArea/RimReturnBarrierSlope.lean),
$H$ is uniformly close to $H(0)$ on each fixed compact subdisk when
the return derivative is small. First bound $H$ by Schottky's
theorem, then $H'$ by the Cauchy estimate. Apply Schottky again to
a constant times $1/H'$ starting at any point where $H'$ would stay
large. This would bound $1/H'(0)$, giving a contradiction.
Koebe at $v$ supplies a disk around $P_{n+1}$ of radius comparable
to $D$ inside the image of a fixed larger compact subdisk.
By [`Barrier.trap`](MandelbrotArea/RimReturnBarrierChart.lean),
$f^{n+1}$ would map this disk strictly inside itself, giving an
attracting cycle.

### Both small and large derivatives

Keep $D=|P_n|^2$, write $A=D_{n+1}$ for the slope, and let
$K=2\cdot 10^{121}$. The same return gives a logarithmic bound
for preimages at large slope. By
[`Barrier.fast`](MandelbrotArea/RimReturnBarrierLog.lean)
some $f^j(z)=0$ with $j\le2n+1$ satisfies **both**
$
 |z-c|\le K D,\qquad
 A|z-c|\le1056 D\big(\log K+\log(1+A)+12\big).
$
Indeed take the preimage $y$ with $|y-c|\le K D$ at depth $m\le n$.
Let $r$ be the least $|z-c|$ through depth $m+n+1$. On $B(c,r)$,
$(f^{n+1}-c)/(y-c)$ omits $0,1$. Its logarithmic derivative at
$c$ in modulus is $A/D$, so Schottky gives
$r A\le1056 D(|\log(D/|y-c|)|+12)$.
If $D\le A|y-c|$ use $1/K\le D/|y-c|\le A$.
Otherwise $r A<D$ already. In particular
[`Barrier.band`](MandelbrotArea/RimReturnBarrierBand.lean)
bounds $A$ above and away from zero when **one** of the
corridors above is clear through depth $2n+1$ at fixed relative width.

Here are two consequences for the positions of the preimages.

* For any $\eta>0$, if $A$ lies outside a fixed compact subinterval of
  $(0,\infty)$ depending on $\eta$, then there is a preimage by
  depth $2n+1$ within $(1+\eta)D$ of **both** $c$ and $P_{n+1}$.
  See [`Barrier.extreme`](MandelbrotArea/RimReturnBarrierMany.lean).
  For small $A$ take the straight segment as the corridor.
  For large $A$ there is a preimage in $B(c,\eta D)$.
* Fix $\epsilon>0$ and any positive integer $N$. For sufficiently small
  $A$, if no preimage through depth $2n+1$ lies within $\epsilon D$
  of either endpoint, then
  [`Barrier.many`](MandelbrotArea/RimReturnBarrierMany.lean)
  supplies $N$ preimages by that depth, with pairwise distances greater
  than $2\eta D$, each within $(1+\eta)D$ of both endpoints.
  Here $\eta=\min\{\epsilon/2,\epsilon^2/(128(N+1))\}$.
  Normalize the endpoints to 0 and 1. Use the
  [arcs](MandelbrotArea/RimReturnBarrierArcs.lean)
  $u+i t u(1-u)$ for $0\le u\le1$ and $t=j/(N+1)$, $0\le j<N$.
  For the points of the arcs supplied by the corridor estimate,
  $u,1-u\ge\epsilon/4$. Comparing real and imaginary parts gives
  [separation](MandelbrotArea/RimReturnBarrierSpread.lean)
  at least $4\eta$ between points on different arcs. Each preimage
  lies within $\eta$ of its arc point.

The many-point estimate leaves open what happens when a preimage
approaches an endpoint. The clearance tests by themselves do not
give a comparable landing.

## What is still needed for coverage

[`Gap.pairs`](MandelbrotArea/RimReturnGapPairs.lean) proves that
failure of coverage implies `PersistentPairs c`. The latter means
bounded comparable landings exist with arbitrarily small starting
point, arbitrarily long prefixes of nearly equal continuation radii,
and the [simultaneous rival-center conditions](Landing.md).
It suffices to exclude these parameter-space obstructions.
The earlier tests combining such an exclusion with extra hypotheses
on inverse orbits or filled sets no longer require those hypotheses.

## Real inverse orbits

This part uses `MandelbrotArea.Rigidity.Segment.Inverse`.
On a real [return interval](Records.md) write $q=n+1$ for the return
period, $a$ for its marked center, and $t\in[c,a]$. The reversed orbit
has $x_0=0$, $x_{i+1}^2=x_i-t$ and $x_n(a)=a$. Set $v_i=x_i'$,
$B_i=1-v_i$, $D_i=\prod_{j=1}^i 2x_j$. All quantities below are
computed without differentiating the nested radicals twice. Initialize
$B_0=1$, $S_0=W_0=C_0=0$ and use
$$
 \begin{aligned}
 B_{i+1}&=1+\frac{B_i}{2x_{i+1}}, &
 S_{i+1}&=S_i+\frac{B_i}{4x_{i+1}^2}, \\
 W_{i+1}&=S_{i+1}+\frac{W_i}{2x_{i+1}}, &
 C_{i+1}&=C_i+\frac{W_i+3S_i B_i}{2x_{i+1}^2}.
 \end{aligned}
$$
Write $g_i=x_i-t$, $H_i=B_i+4S_i g_i$ and
$E_i=W_i+3S_i B_i+2g_i C_i$.
[`weight`, `force`, `change`, `first` and `second`](MandelbrotArea/RimReturnWeights.lean)
prove
$$
 W_i=S_i B_i+\frac{x_i''}2,\quad
 (D_i B_i)'=-2D_i W_i,\quad
 S_i'=4S_i^2-C_i,\quad
 P_i'=-D_i^2 H_i,\quad P_i''=2 D_i^2 E_i
 \qquad(P_i=D_i^2g_i).
$$
Here $S_i$ agrees with [the gap velocity notation](GapVelocity.md).
The subscript on $P_i$ refers to an inverse depth in this section.

For fixed $K\ge0$, a sufficient test for real coverage is that at
arbitrarily large periods
$$
 -2(a-c) E_n\ \le\ K H_n
 \qquad\text{whenever } c<t<a,\quad H_n>0.
$$
Indeed $P_n(c)\le128$, $P_n(a)=0$ and $-P_n'(a)>0$.
The mean value theorem gives a point with
$-(a-c)P_n'\le128$. On the positive part of $-P_n'$ the test
bounds its logarithmic growth to the right by $K/(a-c)$.
Consequently $-(a-c)P_n'(a)\le128e^K$ and the component score
is at most $(256e^K)^2$.
[`coverage` and `failure`](MandelbrotArea/RimReturnChange.lean)
also give the obstruction for every sufficiently late period.
This only tests the terminal depth. In particular nonnegative
$E_n$ at the specified points would suffice. Its sign is open here.

### Uniform control throughout the real interval

An unconditional estimate is available at **every** $t\in[c,a]$.
Write $p=|Q_q(t)|$, $x=x_n(t)$, $d=|D_n(t)|$. Then
$$
 \frac p2 \ \le\ d(x-t)\ \le\ 8p,\qquad
 dp\le16,\qquad 0\le P_n(t)=d^2(x-t)\le128.
$$
See [`closeness`, `scale` and `bound`](MandelbrotArea/RimReturnStripPhase.lean)
for the inequalities before the center. The final phase estimate also
includes the center. At $a$ both $p$ and $x-t$ are zero.

* When $x-t\le p^2$, the marked preimage belongs to the first real
  return interval $[t,t+p^2]$. Thus zero belongs to its final image.
  The [shortest interval estimate](MandelbrotArea/ShortestInterval.lean)
  and the two endpoint comparisons apply. Both are needed since the
  sum of the two distances from $x$ to the endpoints is at least $p^2$.
* When $x-t\ge p^2$, use the intervals between $Q_i(t)$ and
  $f_t^{i-1}(x)$, $1\le i\le q$, in place of the usual intervals
  between $Q_i(t)$ and $Q_{i+q}(t)$. The modified final interval
  ends at zero. At every earlier step both endpoints have the same
  sign and modulus strictly larger than $p$ by the
  [least mark property](MandelbrotArea/MarkOrder.lean).
  Hence [the intervals are disjoint](MandelbrotArea/RimReturnStripDisjoint.lean).
* Give the shortest modified interval room on either side equal to
  its own length. The open enlargement contains no whole competing
  interval. [Pull it back](MandelbrotArea/RimReturnStripPull.lean)
  to phase one, preserving that exclusion and the [cross-ratio
  bound](MandelbrotArea/RimReturnStripRoom.lean).
  The resulting interval contains $[t,x]$ and extends at least
  $(x-t)/3$ beyond $x$. No earlier modified interval can lie inside
  $(-23p/20,23p/20)$, since its next image would lie in this enlargement.
  This gives a [two-sided comparison at zero](MandelbrotArea/RimReturnStripFar.lean).
  In particular $d(x-t)\le8p$, and now $dp\le8$ follows from $p^2\le x-t$.

### A test on any fixed fraction of the return interval

Fix $A\ge1$ and $K,L\ge0$. At each of arbitrarily late returns
choose $b\in[c,a)$ with $a-c\le A(a-b)$. It suffices to show
$$
 -2E_n(t)\le K D_n(t)^2 H_n(t)^2
 \qquad\text{if}\quad b<t<a,\qquad
 L < (a-b)D_n(t)^2 H_n(t).
$$
Equivalently $-P_n''\le K(P_n')^2$ is needed only where
$-(a-b)P_n'>L$. The [proof](MandelbrotArea/RimReturnRiccati.lean)
starts at a mean value point in $(b,a)$ with
$-(a-b)P_n'\le128$, using the uniform bound at $b$. Set
$F=-(a-b)P_n'e^{K P_n}$ and $T=(128+L)e^{128K}$. Wherever $F>T$,
the slope is steep enough for the test, so $F'\le0$.
Consequently $-(a-b)P_n'(a)\le T$. The score is at most $(2AT)^2$.
[`test_coverage` and `test_failure`](MandelbrotArea/RimReturnRiccatiCoverage.lean)
give the precise quantifiers. Failure forces an arbitrarily large
positive ratio $-P_n''/(P_n')^2$ and an arbitrarily large
$-(a-b)P_n'$ at the **same point**, for every such $b$ at all
sufficiently late returns.

### Clearance from complex preimages throughout the real interval

Let $q>1$ and use the same real variables $p,x,d$ as above.
[`protected_chart`](MandelbrotArea/RimReturnProtected.lean)
gives a univalent inverse $G$ of $f_t^n$ on $B(0,R)$ with
$$
 G(0)=x,\qquad G(Q_q(t))=t,\qquad
 R\ge\frac{23}{20}\max\{p,\sqrt{x-t}\},\qquad 4Rd\ge1 .
$$
The estimate holds throughout $[c,a]$. Here $G$ and $R$ can depend on
$t$. For $t<a$, [the enlarged branch](MandelbrotArea/RimReturnEnlarged.lean)
gives the first lower bound on $R$ from the modified or usual
intervals. To obtain the second, take the minimum $m$ of $|y|$ on
all the usual earlier intervals, between $Q_i(t)$ and $Q_{i+q}(t)$
for $0<i<q$. These intervals are
[forward invariant under $f_t^q$](MandelbrotArea/RimReturnNearest.lean),
so $|f_t^n(t+m^2)|\ge m>p$. If $x-t>m^2$, the interval from $t$
to $x$ would map into $[-p,p]$ under $f_t^n$, a contradiction.
Thus $t+m^2$ lies within distance $m^2$ of $x$. The inverse on
$B(0,m)$ through $t$ omits $t+m^2$. Koebe's quarter theorem now gives
$m/(4d)\le m^2$. See [`Nearest.product`](MandelbrotArea/RimReturnNearestRadius.lean).
Take the larger available radius. At $t=a$ use the
[center clearance theorem](MandelbrotArea/CenterClearance.lean).

For any $y\in\mathbb C$ distinct from $x$ with $f_t^i(y)=0$
at some $0\le i\le n$, we obtain
$$
 \frac{1}{206}\le \frac{|t-y|}{|x-y|}\le206,\qquad
 16d^2|x-y|\ge1,\qquad 3296d^2|t-y|\ge1 .
$$
The inverse omits $y$. The [first comparison](MandelbrotArea/RimReturnProtectedSpacing.lean)
uses $|Q_q(t)|/R\le20/23$ and the omitted-value distortion factor
$((1+20/23)/(1-20/23))^2$. The remaining inequalities follow by
the quarter theorem. In particular [`Protected.mark_gap`](MandelbrotArea/RimReturnMarkGap.lean)
gives $16d^2(x_i-x_n)\ge1$ for all $i<n$.

### Bounds for the reciprocal coefficients

Write $V_j=D_j/D_{j+1}^2$, $L_i=\sum_{j<i} V_j$.
On every [intermediate inverse branch](MandelbrotArea/RimReturnSheets.lean)
$G_i(u)=f_t^{n-i}(G(Ru))$, expand the reciprocal
$$
 \frac{u G_i'(0)}{G_i(u)-G_i(0)}
 = 1 + R L_i u - R^2\left(\sum_{j<i} V_j^2\right) u^2 + O(u^3).
$$
The first two coefficients are proved by iterating the
[quadratic recurrence](MandelbrotArea/ReciprocalStep.lean).
In particular [univalence gives](MandelbrotArea/RimReturnCoefficients.lean)
$R|L_i|\le 2$ and $R^2\sum_{j<i}V_j^2\le1$. By $4Rd\ge1$, this yields
[uniform bounds](MandelbrotArea/RimReturnMoments.lean)
$$
 |L_i|\le 8d,\qquad \sum_{j<i} V_j^2\le16d^2,\qquad
 |V_j|\le4d \quad (j<i\le n).
$$

Set $T_j=\sum_{r=0}^j D_r$, $Z_i=\sum_{j<i} V_j T_j^2$ and
$N_i=\sum_{j<i} V_j T_j^2(V_j-L_j)$.
Then [`quadratic` and `curvature`](MandelbrotArea/RimReturnSecond.lean) give
$$
 \begin{aligned}
 S_i &= \sum_{j<i}V_j T_j, \qquad
 C_i=4S_i^2-2(L_i Z_i + N_i),\\
 E_i &=4S_i H_i-8g_i S_i^2-Z_i/D_i-4g_i(L_i Z_i + N_i).
 \end{aligned}
$$
The cancellation in the expression for $C_i$ follows directly from
$C_{i+1}-C_i=2V_i(4S_i T_i-Z_i)$.
The [absolute bound](MandelbrotArea/RimReturnEnergy.lean)
$|L_i Z_i + N_i|\le20d\sum_{j<i}|V_j|T_j^2$ is uniform in $i$.

### A weighted moment test

For $A\ge1$ and $K,L\ge0$, keep the terminal fractions
$[b,a]$ and only test points with $-(a-b)P_n'>L$ as above.
For coverage it suffices to prove
$$
 \sum_{j<n}|V_j|\,|T_j|\,(dH_n+|T_j|)
 \ \le\ K d^3 H_n^2.
$$
This inequality is open. All its inputs are functions of the signed
derivatives and the final gap $g_n$. In particular $H_n>0$ here and
$H_n=T_n/D_n + 4g_n \sum_{j<n} V_j T_j$.
The [curvature bound](MandelbrotArea/RimReturnEnergyBound.lean)
uses $d^2g_n\le128$, $|S_n|\le Kd^2H_n$ and the absolute bound above
to obtain $|E_n|\le(10245K+1024K^2)d^2H_n^2$.
As before, the test is needed on arbitrarily late returns.
[`moment_coverage` and `moment_failure`](MandelbrotArea/RimReturnEnergyCoverage.lean)
also show that failure forces violations of the moment test and the
curvature test with the same $K$ at a common point on every such
terminal fraction for all sufficiently late returns.

### Finite differences for the real right factor

For the [signed comparison](Records.md) there is also a finite
displacement identity. Let $u_l,\ldots,u_r$ satisfy
$u_j=u_{j+1}^2+t$ and $x_{j+1}u_{j+1}\ge0$.
Put $\delta_j=D_j(u_j-x_j)$ and assume $\delta_l\ne0$.
Then all $\delta_j$ have the same sign and
$$
 1+\delta_l\sum_{l\le j<r} V_j =
 \frac{\delta_l}{\delta_r}+
 \sum_{l\le j<r}\frac{\delta_l}{\delta_j}
     (V_j\delta_{j+1})^2>0 .
$$
See [`Chain.identity`](MandelbrotArea/RimReturnDifference.lean).
For $l=i+1$, a continuation with $u_l=3x_l$ thus gives a
[strict sign](MandelbrotArea/RimReturnSign.lean) for the right factor
$\sum_{i\le j<r} V_j$ relative to $V_i$. There is no small-visit
count in this test. When $u_r\le t$ prevents further continuation,
[`Chain.stop_at`](MandelbrotArea/RimReturnStop.lean) gives an intervening
chain ending at zero one step later. I have no general exclusion of
such stops, and the right sign alone would not prove coverage.
