# Coverage using connected pullbacks at the base parameter

Write $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$ and $D_i(c)=(f_c^i)'(c)$.
Take $c$ with no attracting cycle. Let $H$ be an attracting component
with center $a$, period $p=n+1$, and multiplier derivative of absolute
value $J$ at $a$. Write $d=|a-c|$.

For $\delta>0$ use the following **gap condition**.

* $B(c,d)$ contains no center of period at most $p$.
* $B(c,(1+\delta)d)$ contains no center of period less than $p$.

For $T>0$, count the indices $i<n$ for which $c$ and $P_{n-i}(c)$
belong to the same connected component of
$$
 \{z:|f_c^i(z)|<T\}.
$$
Equivalently some connected set within this open set contains both
points. Each such index is an earlier visit $|P_i(c)|<T$.
The converse is unnecessary.

## Result

For every $\delta>0$ and integer $m\ge0$ there is $C>1$ such that for
every $A>0$ the following hypotheses give $dJ\le K(\delta,m,A)$.

1. The gap condition holds.
2. $|D_p(c)|\le A$.
3. At $T=C|P_n(c)|$ there are at most $m$ indices as above.

If these conditions hold at unbounded periods with the constants fixed,
$c$ satisfies the [coverage inequality](Towers.md). One can replace
condition 3 by at most $m$ earlier visits with $|P_i(c)|<C|P_n(c)|$.
No prior bound on how many centers share the period is required.
See [FoldCoverage](MandelbrotArea/FoldCoverage.lean), theorems
`Folds.estimate`, `Folds.coverage` and `Folds.records` in
`MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts`.
For the special case with no earlier visit, a direct argument uses
[ContactDeep](MandelbrotArea/ContactDeep.lean) and
[ContactCoverageTest](MandelbrotArea/ContactCoverageTest.lean).

There is an absolute $A\ge1$ such that each infinitely renormalizable
$c$ has arbitrarily late records $|D_p(c)|\le A|D_j(c)|$ for $0\le j\le p$.
**If coverage fails**, for every $\delta,m$ there is $C$ such that at
every sufficiently late record satisfying the gap condition, the count
above exceeds $m$. The radius factor $C$ can grow with $m$. This does
not establish divergence for a single fixed radius factor. Neither the
gap condition nor a bound on these counts has been proved along a
suitable subsequence for all infinitely renormalizable parameters.

## A single branch can meet the diagonal only a bounded number of times

Use $R=(1+\delta)d$, $r=(1+\delta/2)d$ and
$D=\min(\delta/12,1/2)d$, so $r+6D\le R$ and $r/D$ depends only on
$\delta$. A moving preimage is a holomorphic branch $g$ of
$f_t^i(g(t))=0$, $i\le n$. The [gap assumption](MandelbrotArea/MovingZeros.lean)
allows continuation throughout $B(c,R)$. Distinct branches stay distinct.
A contact is a parameter $t$ with $t=g(t)$.

By [ContactBranch](MandelbrotArea/ContactBranch.lean) two distinct
contacts **of the same branch** in $B(c,R-D)$ are at least
$D/(10^{100}+8\,\mathrm{gapCost}(4096))$ apart. This uses the
[relative motion estimate](Preimages.md) and rigidity when the
multiplier derivative is large, and the disk inside the attracting
component when it is small. A finite cover in scaled coordinates bounds
the number of contacts on each branch by a fixed $q$.
See [ContactCount](MandelbrotArea/ContactCount.lean).

## Locating every contacting branch

Suppose $Y$ has a contact in $\overline B(c,r)$. For every $z$ with
$f_c^i(z)=0$ for some $i\le n$,
[locate](MandelbrotArea/ContactLocation.lean) proves
$$
 |Y(c)-c|\le B |z-c|,
$$
where $B\ge1$ depends only on $r/D$. If $z\ne Y(c)$ take the branch
$g(c)=z$ and set $W(t)=(t-g(t))/(Y(t)-g(t))$. The two levels zero
and one are hit at most $2q$ times in total on $B(c,r+5D)$.
Both are omitted on $B(c,2D)$, and $W$ takes the value one on
$\overline B(c,r)$. This implies a uniform lower bound on $|W(c)|$,
giving the estimate by the triangle inequality.

Here is the analytic argument in [ContactLower](MandelbrotArea/ContactLower.lean).
Travel from a point with $W=1$ toward $c$ in steps of length at most
$D$. Maintain a positive lower bound at some point $y$ within $D$
of the current step. The next step $x$ lies within $2D$ of $y$.
Choose a circle about $y$ of radius between $|y-x|$ and $|y-x|+D/2$
whose distance from every zero and one is at least $D/(16(2q+1))$.
[ContactCircles](MandelbrotArea/ContactCircles.lean) proves this by
pigeonhole. The maximum modulus principle gives the previous lower
bound somewhere on the circle. An upper bound on $1/W$ propagates to
the whole circle. Indeed, successive modulus levels $b,4b^2,\ldots$,
$b\ge1$, have representatives separated on the scale of $D$ by the
Schottky estimate. Only boundedly many fit by
[ContactOscillation](MandelbrotArea/ContactOscillation.lean).
The circle comes within $D$ of $x$, giving the next bound.
[ContactPropagation](MandelbrotArea/ContactPropagation.lean) implements
this step. The final comparison at $c$ uses the two omissions on
$B(c,2D)$.

## Counting branches by pulling back a disk

Take $C=(64B)^{2^m}$ and $T=C|P_n(c)|$.
Pull the disk $B(0,T)$ back $n$ times along the orbit of $c$.
[FoldVisits](MandelbrotArea/FoldVisits.lean) constructs a univalent
chart $g$ on the unit disk, centered at $c$. The function $f_c^n\circ g$
has at most $2^k$ distinct zeros and one of them, $w$, satisfies
$$
 |w|^{2^k}\le |P_n(c)|/T,\qquad k\le m .
$$

When lifting the next step after $i$ steps the current disk contains
$P_{n-i}(c)$. If it misses $c$, the square root is univalent on the
chosen sheet, so the zero coordinate is unchanged. If it contains $c$,
the index $i$ counts toward condition 3. Recenter at the critical value
and use a [square chart](MandelbrotArea/FoldOpen.lean). Each old root
has at most two lifts. For $M_u(z)=(u-z)/(1-\bar u z)$,
$$
 |M_{u^2}(z^2)|=|M_u(z)|\,|M_{-u}(z)|.
$$
Thus at least one choice of sign has new normalized distance at most
the square root of the old distance. See [FoldFactor](MandelbrotArea/FoldFactor.lean).

Now $|w|\le1/(64B)$, so the closed disk of radius $B|g(w)-c|$ about
$c$ lies inside the chart by Koebe growth and the quarter theorem.
All branches with a contact in $\overline B(c,r)$ must start in that
disk by the location estimate with $z=g(w)$. There are at most $2^m$
possible initial values by [FoldCluster](MandelbrotArea/FoldCluster.lean).
Hence [FoldCount](MandelbrotArea/FoldCount.lean) bounds the number of
centers by $2^m q$. The [equal-period estimate](EqualPeriods.md) gives
$dJ\le K$, and $\pi\le J^2|H|$ finishes the coverage argument.
