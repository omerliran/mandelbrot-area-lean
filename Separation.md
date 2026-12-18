# Disjoint disks and a fourth-power test for coverage

Use $P_i=f_c^i(c)$, $A_i=|P_i|$, $D_i=(f_c^i)'(c)$.
The condition `clearance c n B` means $A_i\ge B$ for $i<n$.

## Branches ending at zero

Let $G_i$ be univalent on the unit disk for $0\le i\le n$,
$f_cG_i=G_{i+1}$ for $i<n$ and $G_n(0)=0$.
Write $X_i=G_i(0)$, $\rho_i=|G_i'(0)|$ and $R=\rho_n$.
The namespace here is `MandelbrotArea.Rigidity.Moving`.

For $i<j\le n$, $G_i$ misses $0$ and $X_j$. Thus
$\rho_i\le4|X_i|$ and $\rho_i\le4|X_i-X_j|$ by Koebe.
For any subset $I$ of times less than $n$ with $|X_i|\le A$,
[StringSum](MandelbrotArea/StringSum.lean) proves
$\sum_{i\in I}\rho_i\le24 A\sqrt{|I|}$ by ordering the scales.
If clearance also holds at $R$, [StringArea](MandelbrotArea/StringArea.lean)
gives the stronger bound

$$
 \sum_{i\in I}\rho_i^2\le27744 A^2.
$$

For $i<j$ with $|X_i-X_j|\le\rho_j/128$,
[StringContact](MandelbrotArea/StringContact.lean) uses
$k=i+(n-j)$ to obtain $|X_k|\le R/16$ and $\rho_iR\le2\rho_j\rho_k$.
Whenever $l<s$ are two visits within $R/16$ of zero, clearance and
the inverse over a disk about $X_s$ give $3\rho_l\le\rho_s$ by
[StringTransit](MandelbrotArea/StringTransit.lean).
This geometric decay bounds the cost of earlier contacts.
[StringSelect](MandelbrotArea/StringSelect.lean) retains at least
two thirds of the sum of squares in a subfamily with no contacts.
Ordinary area packing now applies. Integrating the radial estimates gives
[StringEnergy](MandelbrotArea/StringEnergy.lean), including

$$
 \sum_{i\in I}\frac{\rho_i^2}{B^2+|X_i|^2}
 \le27744\log(1+A^2/B^2),\qquad B>0.
$$

## Branches ending on the critical orbit

In `MandelbrotArea.Periods.Renorm.Visits` assume $R>0$ with
$|P_i-P_n|\ge R$ for $i<n$. Put $r_i=R|D_i/D_n|$ using the
[inverse branches](MandelbrotArea/CriticalRadius.lean) over $B(P_n,R)$
taking $P_n$ to $P_i$. Choose $\delta>0$ with $8\delta(R+A_n)\le R$.
[CriticalSeparation](MandelbrotArea/CriticalSeparation.lean) proves for
$i<j\le n$ that $r_j\le4|P_i-P_j|$ and $\delta r_i\le4|P_i-P_j|$.
The two directions matter for disks of unequal sizes.

[CriticalPacking](MandelbrotArea/CriticalPacking.lean) uses the disjoint
disks with radii $2\delta r_i/9$ to show
$\sum_{i<n,\ A_i\le A}(\delta r_i/5)^2\le A^2$.
For $c\in M$ with clearance at $B>0$,
[CriticalEnergy](MandelbrotArea/CriticalEnergy.lean) therefore gives

$$
 \sum_{i<n}\left(\frac{\delta r_i}{5A_i}\right)^2
 \le2\log(1+4/B^2).
$$

## The parameter test

Let $S_i=\sum_{j=0}^i1/D_j=P'_i(c)/D_i$ and $W_i=1+2|S_i/S_n|$
when $S_n\ne0$. The [Newton error](MandelbrotArea/CriticalReaction.lean)
is $\sum_{i<n} A_n |D_i| W_i^2/(2 A_i |D_n|)$.
If $2A_n\le B$, take $R=B/2$ and $\delta=1/16$. The energy estimate
and Cauchy–Schwarz yield the following [sufficient test](MandelbrotArea/CriticalTest.lean),

$$
 S_n\ne0,\qquad
 12800 A_n^2\log(1+4/B^2)\sum_{i<n}W_i^4<B^2 .
$$

For `InfiniteReturns c`, a pass with clearance at $B$ and $2A_n\le B$
produces a center of period $n+1$ with score at most $(72 |D_{n+1}|)^2$.
[`fourth_coverage`](MandelbrotArea/CriticalCoverage.lean) proves
`Ample c` if this happens infinitely often with $|D_{n+1}|$ bounded.
The same file gives a version with `Clear.Core`, as well as the
necessary failure of the test on all sufficiently late visits of
bounded derivative at parameters failing coverage. The [uniform
return theorem](Packing.md) supplies a bounded derivative subsequence.
It does not yet supply these inequalities on that subsequence.
