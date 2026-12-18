# What close centers of the same period force at multiple scales

Let $f_a(z)=z^2+a$, $P_i(a)=f_a^i(a)$ and $D_i(a)=(f_a^i)'(a)$.
For a center $a$ of period $n+1$ put $r_i=|P_i(a)|$, $0\le i<n$.
The namespace is `MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts.Folds`.

Fix $L\ge0$ and $m\ge0$ an integer. Call an index $i$ exceptional
for this test when $i+1<n$ and **both** conditions hold.

1. No nonzero preimage $y$ of zero of depth strictly less than $n-i$
   satisfies $e^{-L}r_i\le |y|\le e^Lr_i$.
2. For more than $m$ indices $j<i$, the points $a$ and $P_{i-j}(a)$
   are in the same connected component of
   $\{z:|f_a^j(z)|<2 r_i\}$. In particular $r_j<2r_i$.

See [`Defect`](MandelbrotArea/FoldAllowance.lean) and
[`Defect.many`](MandelbrotArea/DefectScales.lean).
The index $i$ in this definition is a step of the orbit **at a center**.
The earlier [connected pullback condition](Contacts.md) is at the
parameter whose coverage is in question.

## Separation with exceptions

If $B(a,R)$ contains no center of period less than $n+1$ and $b\ne a$
is another zero of $P_n$, [`Allowance.separation`](MandelbrotArea/FoldAllowance.lean)
proves that at most $k$ exceptional indices imply
$$
 R\le C(128\cdot96^k F)\,|b-a|,\qquad
 F=10^8(L+12)+16\cdot4^m,\quad
 C(u)=10^{100}u+8\,\mathrm{gapCost}(4096).
$$
The function `gapCost` is defined in [AllReturnGaps](MandelbrotArea/AllReturnGaps.lean).

Take $r$ equal to the dynamical distance from $a$ to the nearest
preimage of zero of depth less than $n$. For each ordinary $i$ with
$i+1<n$, $|f_a^i|\le3r_i$ on $B(a,r/F)$.
[FoldSpacing](MandelbrotArea/FoldSpacing.lean) uses the omitted value
estimate when the first test has a target. In the other case
[FoldRadius](MandelbrotArea/FoldRadius.lean) uses a proper pullback of
degree at most $2^m$ and Koebe growth to bound its conformal radius
below.

Suppose every step before $i$ satisfies the modulus bound on $B(a,s)$.
Then $f_a^i$ is injective on $B(a,s/12)$ by
[PhaseInjection](MandelbrotArea/PhaseInjection.lean). It misses zero.
Thus $(s/12)|(f_a^i)'(a)|\le4r_i$ by the quarter theorem. On the
concentric eighth disk, distortion gives $|f_a^i|\le2r_i$.
[`amortize`](MandelbrotArea/ExceptionalPhases.lean) repeats this
argument, paying the factor $96$ only when a modulus bound is missing.
The [last step](MandelbrotArea/PreimageModuli.lean) needs no separate
test. This gives univalence of $f_a^n$ on $B(a,r/(128\cdot96^k F))$.
The [preimage separation argument](Preimages.md) transfers the result
to the parameter plane.

## Many scales at each of many centers

Use $d=|c-a_H|$ for a parameter without an attracting cycle and an
attracting component $H$ of period $p$ with center $a_H$. Suppose
the [gap condition](Contacts.md) holds with $\delta>0$ and
$|D_p(c)|\le A$. For any $\epsilon>0$ and integers $m,q,k\ge0$
there is a constant $B=B(\delta,\epsilon,L,A,m,q,k)$ for which
[`many_estimate`](MandelbrotArea/FoldFamilies.lean) gives the following
alternative.

* $d J_H\le B$, where $J_H$ is the absolute derivative of the
  multiplier at $a_H$, or
* there are more than $q$ distinct centers of exact period $p$ in
  $B(c,(1+\delta/2)d)$ with pairwise distances less than $\epsilon d$.
  **Each** of these centers has more than $k$ exceptional indices.

Indeed too many centers force a group of small diameter by
[finite covering](MandelbrotArea/FoldCloud.lean). Apply the separation
estimate to each member with a companion in that group.
[`simultaneous`](MandelbrotArea/FoldDichotomy.lean) proves this step.
The [equal-period theorem](EqualPeriods.md) treats the case of few
centers. The case $k=0$ is also available separately in
[FoldConsequences](MandelbrotArea/FoldConsequences.lean).

When $L\ge\log4$, any nonempty set $I$ of exceptional indices at one
of these centers $a$ satisfies
$$
 r_i<2e^{-L},\qquad
 |\log r_i-\log r_j|>L\quad(i,j\in I,\ i\ne j),\qquad
 \#I\cdot L<\log(8|D_{p-1}(a)|).
$$
For $j>i$ the point $P_j(a)$ is itself an eligible preimage.
Use $1/2\le r_{n-1}\le2$ for the size bound, and
$r_i\ge1/(4|D_n(a)|)$ for the logarithmic count.
See [DefectScales](MandelbrotArea/DefectScales.lean) and
[FoldRanges](MandelbrotArea/FoldRanges.lean).

[`at_gains` and `many_records`](MandelbrotArea/FoldFamilies.lean)
show that if coverage fails, such groups are forced at every sufficiently
late [gain](Guarded.md) of at least $\delta$ with bounded derivative,
and at every sufficiently late [derivative record](Isolation.md)
satisfying the gap condition. The cutoff may depend on all fixed
thresholds. These conclusions leave open both the occurrence of such
gains and the possibility of the indicated groups.
