# The unweighted radial sum from parabolic parameters at high periods

Let $A_p$ be the area of the attracting components of exact period $p$.
Write $H$ for their union over all $p$ and $R(w)$ for the scaled radial
limit of [Towers](Towers.md). The target is
$\sum_{|w|=1}R(w)=-2|H|$.

**Status.** Lean verifies a cancellation law, an explicit formula at every
prime period, and a limit recovering the full sum from arbitrarily high
periods. A second form of the limit has algebraic terms and samples
only multipliers of arbitrarily high order. The limit still requires
infinitely many terms. I have no finite
evaluation of the full sum in classical constants. No coverage assumption
or exceptional-area hypothesis is used here.

The Lean namespace is `MandelbrotArea.Periods.RadialSum`.

## One fixed multiplier in every prime-period component

Write $g_U$ for the inverse multiplier map of a component $U$, continued
across the unit circle. Put $r_U=g_U(1)$ and $v_U=g'_U(1)$. For **every
prime $q$**, [prime](MandelbrotArea/RadialSumPrime.lean) gives
$$
 \boxed{\displaystyle \sum_{\mathrm{period}(U)=q}
                   \overline{r_U}\,v_U=-\frac{3}{8q}.}
$$
The Lean sum includes a factor $\pi$ on both sides. In particular the
series of these incoming terms over all components fails to converge
absolutely, even if each entire period is summed first.
[roots_diverge and shells_diverge](MandelbrotArea/RadialSumDivergence.lean)
use Euler's divergence of the prime reciprocal sum.

## The cancellation law

A mark is a component $U$ of period $p\mid n$ and a multiplier
$w^{n/p}=1$. To it attach a point $g_U(w)$ and the scaled velocity
$p^2 w g'_U(w)$. Then for $n>0$ and any $h:\mathbb C\to\mathbb C$,
[cancellation](MandelbrotArea/RadialSumPairing.lean) says
$$
 \boxed{\displaystyle
 \sum_{p\mid n}p^2\sum_{\mathrm{period}(U)=p}
       \sum_{w^{n/p}=1} w g'_U(w)h(g_U(w))=0.}
$$

1. When $w\ne1$ has order $d$, the [attached satellite](MandelbrotArea/AllSatellites.lean)
   $V$ has period $pd$. The mark $(V,1)$ has the same point and opposite
   velocity, by [the derivative identity](MandelbrotArea/SatelliteContact.lean).
2. Conversely, if $g'_V(1)\ne0$, a shorter cycle occurs at that point.
   If the period did not drop, differentiating the periodicity equation
   would give $g'_V(1)\sum_{i=1}^{\mathrm{period}(V)}1/(f^i)'(z)=0$
   with nonzero sum at the marked parabolic point $z$. Thus every such
   mark has a parent, by [incoming](MandelbrotArea/RadialSumPrimitive.lean).
3. A point and a nonzero scaled velocity determine the entire mark.
   For small $t>0$, follow the straight line from the point in the
   direction opposite to that velocity. Its image under a local inverse
   of $g_U$ has derivative $-p^2w$ at zero, so lies inside the multiplier
   disk. Two marks with identical data give overlapping components.
   Injectivity there and continuity to the boundary identify both
   multipliers. See [unique](MandelbrotArea/RadialSumOrientation.lean).
   This makes the above pairing an involution after fixing zero velocities.

## The area quadrature

Define
$$
 S_p(q)=\frac{\pi}{q}\sum_{\mathrm{period}(U)=p}
   \sum_{w^q=1} w g'_U(w)\overline{g_U(w)} .
$$
Taking $h(c)=\pi\bar c$ gives $\sum_{p\mid n}pS_p(n/p)=0$.
For the cardioid $g_U(w)=w/2-w^2/4$, the summand without $\pi$ is
$(3-2w-\bar w)/8$ on the unit circle. Hence $S_1(q)=3\pi/8$ for $q>1$.
Taking $n$ prime proves the incoming formula above.

For each fixed $p$, [shell_limit](MandelbrotArea/RadialSumDivergence.lean)
gives $S_p(q)\to A_p$. Expand $g_U(w)=\sum_i c_i w^i$. The finite
[root average](MandelbrotArea/RadialSumGrid.lean) selects only $i=j$
when $i,j<q$. The diagonal contributes $\pi\sum_i i|c_i|^2=|U|$.
All remaining terms have $i+j\ge q$ and the analytic collar makes
their total [geometrically small](MandelbrotArea/RadialSumFlux.lean).
[exact_sample](MandelbrotArea/RadialSumChildren.lean) expresses the result
using just the incoming values $\pi\bar r_V v_V$ of $U$ and its children
at these angles.

For a prime $q>m$, define
$$
 D_m(q)=-q\sum_{p\mid m} p S_{qp}(m/p).
$$
The [prime shift](MandelbrotArea/RadialSumShift.lean) separates the
divisors of $qm$ into those with and without $q$. This gives
$$
 D_m(q)=\sum_{p\mid m}pS_p(qm/p)\longrightarrow\sum_{p\mid m}p A_p.
$$
The first expression samples only periods at least $q$.

## One sequence giving the full unweighted sum

At each $N$ choose a common continuation width $r>0$ through period $N$
as in [Collar](MandelbrotArea/AnalyticCollar.lean). It may be rational.
Put
$$
 s=1+r/2,\qquad x=s/(1+r),\qquad L=72\pi x/(1-x)^3.
$$
For $b_p$ the count of components of period $p$, choose any prime $q_N>N$
with
$$
 s^{q_N}\ge L\sum_{m=1}^N\sum_{p\mid m}p\, b_p .
$$
The [budget estimate](MandelbrotArea/RadialSumBudget.lean) is
$|S_p(q)-A_p|\,s^q\le b_p L$ for $p\le N$. It follows from
$|c_i|\le6/(1+r)^i$ and the product of the two geometric sums
$\sum i x^i$ and $\sum x^j$.

[available, readout_error and unweighted](MandelbrotArea/RadialSumWindows.lean)
prove existence of these choices and
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)=
 \lim_{N\to\infty}\frac{-2}{N}\sum_{m=1}^N D_m(q_N).}
$$
The mean of $D_m(q_N)$ differs by at most $1/N$ from
$$
 \frac1N\sum_{m=1}^N\sum_{p\mid m}p A_p
 =\sum_{p=1}^N\frac{p\lfloor N/p\rfloor}{N}A_p.
$$
The [counting proof](MandelbrotArea/RadialSumMean.lean) uses that the
last weights lie between zero and one and tend to one at each fixed
positive period. Dominated convergence gives $|H|$. **The $1/N$ bound
concerns only the quadrature error.** It gives no effective rate for
the remaining area tail. The finite choices here are existence results.

## Eliminating components, inverse functions and derivatives

For $p>0$ and a nontrivial root of unity $w$, let $X_{p,w}$ consist of
the solutions $(c,z)$ of
$$
 f_c^p(z)=z,\quad f_c^j(z)\ne z\ (0<j<p),\quad (f_c^p)'(z)=w.
$$
Here $f_c(z)=z^2+c$ and $(f_c^p)'$ differentiates in $z$. Set
$$
 J_p(c,z)=\det\frac{\partial(f_c^p(z)-z,\,(f_c^p)'(z))}{\partial(c,z)},
 \qquad
 T_p(w)=\frac1p\sum_{(c,z)\in X_{p,w}}
          \frac{w(1-w)\bar c}{J_p(c,z)}.
$$
All entries of the determinant are polynomial evaluations, by
[the tangent recurrence](MandelbrotArea/RegularCycle.lean).
The equations have exactly $p$ marks per component at this angle.
An analytic inverse at a mark gives an attracting cycle on the
inside of the multiplier disk. Its component determines the parameter
and [the derivative](MandelbrotArea/RadialSumVelocity.lean)
$(1-w)/J_p(c,z)$. The determinant is nonzero. All $p$ shifts of a
periodic point occur. To exclude extra marks for the same component,
take interior multipliers tending to $w$. The attracting cycle is
unique there, and the finite set of possible shifts survives in the
limit. The nonzero scaled velocity determines the component uniquely.

See [Realizes](MandelbrotArea/RadialSumRealizes.lean),
[labeling](MandelbrotArea/RadialSumMarked.lean) and
[count_marks, trace_eq](MandelbrotArea/RadialSumTrace.lean). The result
is $T_p(w)=\sum_{\mathrm{period}(U)=p}w g'_U(w)\overline{g_U(w)}$.
Both $c$ and $\bar c$ are algebraic over $\mathbb Q$ by elimination at
$w$ and $\bar w$, and $z$ is integral over the field of algebraic
numbers by the periodicity equation. Thus these traces are
[algebraic](MandelbrotArea/RadialSumAlgebraic.lean).

[Exact-order cancellation](MandelbrotArea/RadialSumMinimal.lean)
restricts each mark in the cancellation law to $p\,\mathrm{ord}(w)=n$.
Consequently even the singular multiplier $1$ is unnecessary, since
$$
 \frac{S_n(1)}\pi=
 -\frac1{n^2}\sum_{p\mid n}p^2
   \sum_{\substack{\mathrm{ord}(w)=n/p\\ w\ne1}}T_p(w),\qquad
 \frac{qS_n(q)}\pi=\frac{S_n(1)}\pi+\sum_{\substack{w^q=1\\w\ne1}}T_n(w).
$$

## A limit using only roots of large order

For the same primes $q=q_N$ as above, put
$$
 C(N,q)=\frac1{Nq}\sum_{m=1}^N\sum_{pk=m}\frac{p}{k}
              \sum_{\substack{w^{qk}=1\\ w^k\ne1}} T_p(w).
$$
All sampled multipliers have order divisible by $q$. Every $C(N,q)$
is algebraic. For the proof, subtract $S_p(k)/q$ from $S_p(qk)$.
Only the new angles remain, and the amounts subtracted sum to zero
after weighting each $p$ by $p$. This gives
$\pi C(N,q)=N^{-1}\sum_{m=1}^N D_m(q)$ exactly.
[large_order, rootsOnly_eq, algebraic and unweighted_roots](MandelbrotArea/RadialSumRemote.lean)
prove
$$
 \boxed{\displaystyle \sum_{|w|=1}R(w)=-2\pi\lim_{N\to\infty} C(N,q_N).}
$$

## Actionable gaps

The sequence above still uses existence of analytic continuation widths
to choose the primes $q_N$. A useful next step is to choose $q_N$
using only finite polynomial tests. The principal unresolved task
remains evaluation of the resulting single limit. Summing all incoming
velocities first would require controlling the divergence exhibited by
the prime-period terms.
