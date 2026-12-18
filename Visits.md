# Comparing close visits to the critical point

Suppose `InfiniteReturns c`. Write $P_i=f_c^i(c)$, $A_i=|P_i|$,
$D_i=(f_c^i)'(c)$ and $E_i=|D_{i+1}|=2A_i|D_i|$.
The results in this note refer to complex parameters.
The first three use `MandelbrotArea.Periods.Renorm.Visits`.

## Backward comparison

[CriticalNeighbor](MandelbrotArea/CriticalNeighbor.lean) applies the
inverse branch estimate of [CriticalCloseness](MandelbrotArea/CriticalCloseness.lean).
For $i<n$ and $R>0$ with $|P_k-P_n|\ge R$ for $k<n-i$,

$$
 R |D_i| \le 4(|P_i-P_n|+R)|D_n|.
$$

In particular a nearest earlier visit $P_k$ to $P_n$ has
$|D_k|\le8|D_n|$. If $8|D_n|\le |D_i|$, some $k<n-i$ satisfies
$|P_k-P_n|\le8|D_n/D_i|\cdot|P_i-P_n|$.
[Cubic](Cubic.md) uses variable radii and two prefixes to give
$|D_n|\ge(n+1)^{-3}$.

## Many derivatives on the same scale

[CriticalJump](MandelbrotArea/CriticalJump.lean) shows that $E_n<1/8$
forces an earlier $k<n$ with $E_k\le16 E_n$ and
$|P_k-P_n|\le8 A_n E_n$.
For $E_n\le r\le1$ define
$I=\{i\le n:|P_i-P_n|\le r A_n,\ E_i\le r\}$.
[CriticalCluster](MandelbrotArea/CriticalCluster.lean) gives
$r\le 16\sum_{i\in I}E_i$. Repeatedly take an earlier visit, keeping
track of the total displacement until the sum reaches the threshold.

[`two_sided`](MandelbrotArea/CriticalRank.lean) combines this local
estimate with the [uniform return](Packing.md) and a rank selection.
For every $\theta>1$ there is a uniform $K>0$ and, at arbitrarily
small $A_n$, a nonempty set $J\subseteq\{0,\dots,n\}$ such that

$$
 |P_i-P_n|\le A_n/4,\qquad
 1/(K |J|^\theta)\le E_i\le K\qquad(i\in J).
$$

No divergence of $|J|$ is asserted.

## Record times

Set $b_n=\exp\sqrt{2\log(n+1)\log 10}$.
[`common`](MandelbrotArea/VisitLog.lean) gives for each $n$ a single
$j\le n$ with $A_j<A_i$ for $i<j$ satisfying

$$
 A_j<20b_n A_n,\qquad 320b_n A_n|D_j|\ge 1,\qquad 160b_n E_j\ge1.
$$

## Splitting a short return

[`small_return`](MandelbrotArea/SmallReturn.lean) in
`Renorm.Contraction.Carve` applies if $A_n\le2A_l$ for every $l<n$
and $E_n<1/8$. There are absolute $\epsilon,K>0$ and indices $i,j$
with $n+1=(i+1)+(j+1)$, $A_n/2\le A_i<2048 A_n$,
a [paired inverse branch](MandelbrotArea/TwinReturns.lean) at $i$ and

$$
 E_i\left(1+A_j^2/A_n^2+E_j/E_n+E_n/E_j\right)^\epsilon\le K.
$$

Either $E_i\ge 2^{-20}$ or both $64A_n\le A_i$ and
$24 A_n^2 E_j\le A_j^2 E_n$ hold.
These constraints limit the geometry and relative derivatives of the
two parts of the orbit. They do not guarantee a parameter change that
lands the critical point exactly on a cycle.
