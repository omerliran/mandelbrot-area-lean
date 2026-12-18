# Spacing and nearest-center gains

Write $P_j(a)=f_a^j(a)$, $f_a(z)=z^2+a$. All names here are in
`MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts.Folds`.
Suppose $a$ has exact period $p$, $b\ne a$ satisfies $P_{p-1}(b)=0$,
and $B(a,R)$ contains no center of period strictly smaller than $p$.
Then [`separation_at_center`](MandelbrotArea/CenterClock.lean) gives
$$
 R\log(p+1)\le 56 Cp\,|b-a|,\qquad
 C=10^{114}+8\,\mathrm{gapCost}(4096).
$$
This improves on the worst-case growth in the [logarithmic derivative
bound](Preimages.md) when the spatial derivative is exponential in $p$.
The two estimates apply independently.

## Time spent between small returns

Set $n=p-1$. If an orbit starts and ends within radius
$1/(16\cdot6^k)$ of zero in $k+1$ steps, the parameter has
an attracting cycle of period at most $k+1$.
Here the parameter is in $M$. The proof of
[`capture_pair`](MandelbrotArea/ReturnClock.lean) bounds the variation
of the return on the disk of four times this radius. Applying the
test to the intervals between successive visits, including the
initial point zero, gives the following. For any $J\subset\{0,\ldots,n-1\}$,
$$
 \big(\forall j\in J,\ |P_j(a)|\le 1/(16\cdot 6^k)\big)
 \quad\Longrightarrow\quad (k+1)\#J\le n .
$$
This uses only absence of an attracting cycle with period at most $n$.

At a [defect](Defects.md) for the thresholds $L,m$, more than $m$
earlier visits have modulus less than $2|P_i(a)|<4 e^{-L}$ when
$L\ge\log4$. Consequently $L\ge 64+6k$ implies
$(m+1)(k+1)\le n$ by [`Defect.long`](MandelbrotArea/FoldDuration.lean).
Use the least $m$ with $n\le(m+1)4^m$, and take $k=4^m$.
There can be no defect. The bound from the ordinary steps of the
pullback now gives $R\le C4^m |b-a|$. Minimality of $m$ gives
$4^m\log(n+2)\le 56(n+1)$ by
[`time_window`](MandelbrotArea/CenterClock.lean).

## Consequence for coverage

Let $c$ have no attracting cycle, $d_n$ be the distance to the nearest
center through period $n+1$, $g_n=d_{n-1}/d_n-1$ for $n\ge1$ and
$E_n=|(f_c^{n+1})'(c)|$. For **any** $K,A>0$, if
$$
 E_n\le A,\qquad g_n\log(n+2)\ge K(n+1)
$$
at unboundedly many indices, then $c$ satisfies
[the coverage inequality](Towers.md). Equivalently if coverage fails,
$g_n\log(n+2)/(n+1)$ tends to zero along every subsequence of bounded
$E_n$. See [`clock_coverage` and `clock_obstruction`](MandelbrotArea/ClockCoverage.lean).

Indeed $g_n\ge K>0$, so a closest center has period $p=n+1$.
Every zero $x$ of $P_n$ in $B(c,(1+K/2)d_n)$ has a disk of radius
$g_nd_n/2$ that contains no shorter-period center. For two such zeros
$x\ne y$ the bound above gives $|x-y|\ge K d_n/(112C)$.
Thus the number of these zeros is bounded solely in terms of $K$
by a finite cover in scaled coordinates.
[`clock_bunch`](MandelbrotArea/ClockCoverage.lean) proves this step.
Apply the [equal-period estimate](EqualPeriods.md).

This result requires a growing gain on a bounded-derivative subsequence.
The [guarded return criterion](Guarded.md) can use a constant gain
if the derivative also stays away from zero on the selected returns.
Neither gain hypothesis is known here for every infinitely renormalizable
parameter.
