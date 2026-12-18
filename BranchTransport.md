# Parameter transport for a branch that reaches a center

Write $f_c(z)=z^2+c$, $P_n(c)=f_c^n(c)$ and $D_n(c,x)=(f_c^n)'(x)$.
For a parameter $c$ without an attracting cycle, let $a$ be a center
with $P_n(a)=0$. Fix $\delta>0$ and put
$R=(1+\delta)|c-a|$. Assume $B(c,R)$ contains no center of period at
most $n$. The branch $X(t)$ of $f_t^n(X(t))=0$ with $X(a)=a$
exists on the whole disk. Set
$$
 \Phi(c,n,X(c))=|X(c)-c|\,|D_n(c,X(c))|^2.
$$
If $\Phi(c,n,X(c))\le A$, then
[`meeting_estimate`](MandelbrotArea/PhaseContactBound.lean) gives a
component $H$ of period $n+1$ such that
$$
 |c-a_H|^2 J_H^2\le T(\delta,A),
$$
where $a_H$ is its center and $J_H$ is the modulus of its multiplier
derivative at that center. $H$ may be a different component of that
period. With the same $\delta,A$ at arbitrarily large $n$,
`meeting_coverage` gives [the requested coverage inequality](Towers.md).
The namespace is `Periods.Renorm.Visits.Punctures.Contacts`.

## Real parameters

At a canonical [real return](MandelbrotArea/ReturnOrder.lean)
`Row c q`, let $a$ be the real center supplied by the row. Take
$n=q-1$. If no center of period $<q$ lies in $B(c,(1+\delta)|c-a|)$,
[`meeting`](MandelbrotArea/RealMeeting.lean) identifies $X(c)$ with
the real preimage whose orbit follows the prescribed signs. The
[real distortion bound](MandelbrotArea/ShadowBound.lean) gives
$\Phi\le128$. Thus [`ahead_coverage`](MandelbrotArea/RealAnyGap.lean)
works for **any fixed** $\delta>0$. If coverage fails, for every
$\delta>0$ every sufficiently late row must have a shorter-period
center in this disk. That center need not be real. This does not
establish the required gaps.

## Why the product with an earlier preimage travels

Take an earlier preimage $Y$, meaning $f_t^i(Y(t))=0$ for $i<n$.
It also moves analytically. Write
$$
 U(t)=\frac{t-Y(t)}{X(t)-Y(t)},\qquad
 Q(t)=(X(t)-Y(t))D_n(t,X(t))^2 .
$$
There are no zeros of either function in the parameter disk.
The number of preimages of $1$ under $U$ in a fixed smaller disk is
bounded independently of $n$, by [separation of contacts](MandelbrotArea/ContactBranch.lean).
Starting with $U(a)=1$, propagation gives $1\le K|U|$ on an inner
disk containing both $a$ and $c$. This also holds starting at any
point with a fixed positive lower bound. The proof moves a small
disk along a segment, preserving a lower bound somewhere in it.
[`FewHits.fill`](MandelbrotArea/SparseCircle.lean) uses a circle
separated from the preimages of $1$, a Schottky estimate along it,
and the maximum principle for the function and its reciprocal.
[`FewHits.across`](MandelbrotArea/SparseTravel.lean) and
[`near_travel`](MandelbrotArea/BranchPosition.lean) give
$|X-Y|\le K|t-Y|$ for every earlier $Y$ simultaneously.

At each $t$ let $Z$ be a nearest earlier preimage and
$\rho=|t-Z|$. On a slightly smaller disk the distance from $t$ to
any shorter center is bounded below by a fixed multiple of $|c-a|$.
Since $c$ is nonattracting, a [multiplier disk estimate](MandelbrotArea/CuspMultiplier.lean)
excludes all shorter components with multiplier of modulus below a
fixed $\epsilon>0$. Apply the [two-sided packing estimate](CuspPacking.md)
to $X,Y$ and $X,Z$. Multiplying the two inequalities and using
$|X-Z|\le K\rho$ gives the uniform floor
$$
 \epsilon\le 10^{120} K |Q(t)|.
$$
This is [`Near.floor`](MandelbrotArea/BranchLower.lean).
[Harnack's inequality](MandelbrotArea/BranchHarnack.lean) for a shifted
logarithm now propagates any upper bound from $c$ to $a$. The
[preimage gap estimate](Preimages.md) then gives
$|c-a|J_H\le C(\delta,A)$ for the component centered at $a$
whenever $|Q(c)|$ is bounded. See
[`gauge_score`](MandelbrotArea/BranchUpper.lean).

Finally, let $M=|D_n(c,X(c))|$ and fix a large $K_0$.
If $|P_j(c)|\le32K_0 |X(c)-c|M$ for some $j<n$, the earlier
preimage estimate supplies a $Y(c)$ with bounded $|Q(c)|$.
Otherwise [`phase_drop`](MandelbrotArea/ContactPhase.lean) gives
$K_0|P_n(c)|\le |P_j(c)|$ for every $j<n$ and
$|D_{n+1}(c,c)|\le8A$. Taking $K_0$ from the
[deep return test](MandelbrotArea/ContactCoverageTest.lean)
gives a bounded score at a nearest center. This second case explains
the choice of component in the conclusion.
