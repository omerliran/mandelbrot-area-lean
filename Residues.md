# Recovering both area and coverage from the inverse derivative series

Let $P_j(c)=f_c^j(c)$ for $f_c(z)=z^2+c$. Write
$$
 D_j(c)=(f_c^j)'(c),\qquad d_j=1/D_j,\qquad
 H_c(X)=\sum_{j\ge0} d_j(c) X^j,\qquad
 T_n(c)=[X^n]\,\frac{XH'_c(X)}{H_c(X)} .
$$
$D_j$ is a complex dynamical derivative and the prime on $H_c$
denotes formal differentiation in $X$. Away from centers these
coefficients use finite arithmetic alone. Start with $d_0=1$,
$T_0=0$ and use
$$
 d_{j+1}=\frac{d_j}{2P_j},\qquad
 T_n=n d_n-\sum_{j=0}^{n-1}T_j d_{n-j}.
$$
Treat each $T_n$ as a rational function of the parameter. The Lean
namespace is `MandelbrotArea.Periods.Susceptibility`.

## Unweighted sum

For each root $a$ of $P_{n-1}$ write $p(a)$ for the least positive
period of zero under $f_a$. Define
$$
 m(n,a)=\frac{|\operatorname{Res}_{c=a} T_n(c)|^2}{n\,p(a)},\qquad
 S_n=\sum_{a:P_{n-1}(a)=0}m(n,a),\qquad S_0=0 .
$$
[TraceSum.lean](MandelbrotArea/TraceSum.lean) proves
$$
 \boxed{\displaystyle\sum_{|w|=1} R(w)=-2\pi\sum_{n\ge1} S_n.}
$$
Here $R(w)=\lim_{r\uparrow1}(1-r) B(rw)$ and
$B(z)=\sum_{q\ge1}2 A_q z^q/(1+z^q)$ with $A_q$ the area of
the exact-period $q$ attracting locus. The sum over $w$ is unordered.
The theorem has no null-set hypothesis. Both sides converge absolutely.
Also $\lim_{x\uparrow1}(2L(x)-4L(x^2))=\pi\sum_n S_n$, and
$$
 \lim_{n\to\infty}(u_n-a_n)=|E|
     =\pi\left(1-F(1)-\sum_n S_n\right).
$$
In particular the remaining area question is precisely whether
$F(1)+\sum_n S_n=1$. This representation gives no finite evaluation
of the series.

## Reading the coverage test from the same data

[ResidueCoverage.lean](MandelbrotArea/ResidueCoverage.lean) proves
that [`Ample c`](Towers.md) holds if and only if some $K>0$
works for every sufficiently large $N$ as follows. There must be $N$
distinct centers $a$ such that for each one, some finite $b$ satisfies
$$
 |c-a|^2\le KN\sum_{1\le k<b}m(p(a)k,a).
$$
The proof identifies each partial sum, multiplied by $\pi$, with the
corresponding Taylor approximation to the area of the component.
For a single term, $m(p(a),a)=|J(a)|^{-2}$, where $J(a)$
is the parameter derivative of the multiplier at its zero.

## Why residues work

Fix a center $a$ of period $p$. Let $g(w)$ be the inverse multiplier
map of its component with $g(0)=a$ and $b(w)$ the marked periodic
point with $b(0)=0$. Put
$Y_j=f_{g(w)}^j(0)$ and $Z_j=f_{g(w)}^j(b(w))$. Every passage
through a multiple of $p$ gains one order in
$Y_{j+1}-Z_{j+1}=(Y_j-Z_j)(Y_j+Z_j)$. Consequently
$Y_j-Z_j=O(w^{k+2})$ whenever $j>kp$. Multiplying the $p$ derivative
factors of a full circuit gives
$$
 D_{n+p}(g(w))=D_n(g(w))\left(w+O(w^{\lfloor n/p\rfloor+2})\right).
$$
The order of $D_n(g(w))$ is exactly $\lfloor n/p\rfloor$. This
makes $d_{n+p}(g(w))-d_n(g(w))/w$ regular at zero.
See [OrbitFactors](MandelbrotArea/OrbitFactors.lean),
[CycleFactors](MandelbrotArea/CycleFactors.lean) and
[CircuitPole](MandelbrotArea/CircuitPole.lean).

All coefficients of $(1-X^p/w)H_{g(w)}(X)$ therefore have removable
singularities, and its constant term is $1$. Taking the formal
logarithmic derivative shows that the entire polar part of
$T_n(g(w))$ is $p/w^k$ if $n=pk>0$, and zero if $p\nmid n$.
This step uses [formal arithmetic](MandelbrotArea/FormalTrace.lean)
and [CriticalTrace](MandelbrotArea/CriticalTrace.lean).

The residue in the **parameter** is defined by taking the Taylor
coefficient of degree $n-1$ of $u^n T_n(a+u)$ after
[analytic extension](MandelbrotArea/ScaledTrace.lean). For an analytic
test function $h$, [a coefficient change of variable](MandelbrotArea/TraceSubstitution.lean)
gives
$$
 \operatorname{Res}_{c=a}\big(h(c)T_{pk}(c)\big)
       =p [w^{k-1}]\,h(g(w))g'(w).
$$
Taking $h=1$ yields $\operatorname{Res}_{c=a} T_{pk}(c)=pk[w^k]g(w)$.
Thus $m(pk,a)=k|[w^k]g(w)|^2$ exactly. The area formula for each
component and [reindexing of the nonnegative terms](MandelbrotArea/TraceEnergy.lean)
give the total above.

## A finite identity away from the poles

At infinity $c^nT_n(c)\to-1/(-2)^n$ for $n\ge1$ by
[the recursion](MandelbrotArea/TraceInfinity.lean). Subtracting
the polar parts and applying [Liouville's theorem](MandelbrotArea/PartialFractions.lean)
gives [two identities](MandelbrotArea/TraceAssembly.lean). In each
sum $a$ runs over the distinct centers of exact period $p=p(a)$
dividing $n$, and $g_a$ is its inverse multiplier. For $c$ avoiding
the zeros of $P_0,\ldots,P_{n-1}$ one has
$$
 T_n(c)=\sum_{p(a)\mid n} p(a)[w^{n/p(a)-1}]
              \frac{g'_a(w)}{c-g_a(w)}.
$$
For $1\le j\le n$ the power moments satisfy
$$
 \sum_{p(a)\mid n}[w^{n/p(a)}]g_a(w)^j =
 \begin{cases}
 0&j<n,\\
 -1/(-2)^n&j=n.
 \end{cases}
$$
These cancellations concern signed complex coefficients. They do
not directly evaluate the positive sum of squares in the area.

## What infinitely many quadratic-like returns force

The later [periodic trace theorem](Periodic.md) strengthens the lower
bound below to $+\infty$ for the upper mean square, even when each
row retains only centers of period divisible by a fixed return period.
It also proves repulsion directly for every parameter in this section.
The following is the simpler preliminary argument.

Let $c$ satisfy [`InfiniteReturns`](MandelbrotArea/InfiniteReturns.lean),
which requires quadratic-like restrictions of unbounded periods in whose
filled sets the critical point remains. This is a necessary condition
used here for infinite renormalizability. Then [TraceMeans](MandelbrotArea/TraceMeans.lean)
proves
$$
 \limsup_{N\to\infty}\frac1N\sum_{n=1}^N |T_n(c)|^2\ \ge 1.
$$
The formal statement uses every threshold $0<\theta<1$ and
arbitrarily large $N$. For instance, Cauchy–Schwarz in the recursion
gives
$$
 n^2 |d_n|^2\le\left(\sum_{j=1}^n|T_j|^2\right)
                    \left(\sum_{j=0}^{n-1}|d_j|^2\right).
$$
If the trace mean stayed below $\theta$, then $|d_n|^2$ would be
bounded above by $\theta$ times its own preceding mean on a tail.
It would be bounded everywhere by a finite initial maximum. Any
eventual positive bound $B$ can now be improved to $yB$ for
$\theta<y<1$, since the finite initial part has vanishing mean.
[FrequentMeans](MandelbrotArea/FrequentMeans.lean) iterates this
argument. The [uniform dynamical return](Packing.md) supplies a fixed
positive lower bound on $|d_n|^2$ infinitely often, a contradiction.

If all periodic points are strictly repelling, the lower bound $1$
still holds when one deletes **any fixed finite set of centers** from
the Cauchy formula for every $T_n$. In particular it holds after
deleting all periods at most $b$, for any fixed cutoff $b$.
[TraceCollars](MandelbrotArea/TraceCollars.lean) uses the analytic
continuation of $g_a$ across the unit circle. Repulsion keeps the
denominator $c-g_a(w)$ nonzero on the closed disk, so the Taylor
coefficients of $g'_a/(c-g_a)$ tend to zero. Applying
[TraceDifference](MandelbrotArea/TraceDifference.lean) gives
[TraceTail](MandelbrotArea/TraceTail.lean). Its `high_periods_ae`
version discards the [null neutral loci](MandelbrotArea/Neutral.lean).
The lower bound concerns the squared modulus of a sum over centers.
Even after discarding the small periods it does not bound the
number of individual centers at the distances required by coverage.
