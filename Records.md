# Signed sums between real orbit minima

[`single`](MandelbrotArea/RecordCore.lean) proves a sign estimate for
each section with at most one visit to $(-3/8,3/8)$. The minimum itself
can be arbitrarily close to zero. [`central_coverage`](MandelbrotArea/RecordCore.lean)
combines this with three remaining estimates to deduce [coverage](Towers.md)
on a real tower. The remaining estimates are hypotheses.

Use the namespace `MandelbrotArea.Rigidity.Segment.Records`.
Fix a real [row](MandelbrotArea/ReturnOrder.lean) at $c$ with period $q>4$,
its [center](MandelbrotArea/RecordCenter.lean) $a>c$, and $t\in[c,a]$.
Put $n=q-1$. Define
$$
 x_0=0,\qquad x_{i+1}=\operatorname{sgn}(f_a^{q-1-i}(0))\sqrt{x_i-t}
 \quad (i<n).
$$
All the $x_i$ are distinct. Their [order](MandelbrotArea/MarkOrder.lean)
is the same for all $t$ in this interval and $x_n$ is the least.
Write
$$
 D_0=1,\qquad D_{i+1}=2x_{i+1}D_i,\qquad
 P_i=\sum_{j=0}^i D_j,\qquad V_i=\frac{D_i}{D_{i+1}^2}.
$$
Here the $D_i$ retain their signs. Use
$$
 M_{lr}=\sum_{l\le i<r}P_iV_i,\qquad
 Z_{lr}=\sum_{l\le i<r}P_i^2 V_i.
$$
[`SignedSums`](MandelbrotArea/SignedSums.lean) proves
$P_i=D_i(1-x_i')$, $D_i'/D_i=-2M_{0i}$ and
$D_i x_i''=-2Z_{0i}$, where primes are parameter derivatives.

## Decomposition

A record $r$ means $x_r<x_j$ for every $j<r$.
For consecutive records $l,r$ it suffices to have
$$
 M_{lr}\ge0,\qquad
 D_nP_n>0\ \Longrightarrow\ Z_{lr}/P_n\le2M_{lr}.
$$
These inequalities add across the
[record sequence](MandelbrotArea/RecordSums.lean).
[`SignedCoverage`](MandelbrotArea/SignedCoverage.lean) and
[`SegmentCoverage`](MandelbrotArea/SegmentCoverage.lean)
use the two resulting growth bounds to control the component at $a$.

To estimate $M_{lr}$, call $[L,R)$ a section if $x_R$ is below
all its values, and $L=0$ or $x_{L-1}$ is below all its values.
Take the index $i$ of the least value on that section. Thus
$|x_{i+1}|$ is smallest among $|x_{L+1}|,\ldots,|x_R|$.
Its contribution is
$$
 C_{LiR}=\left(\sum_{j=L}^i D_j\right)
          \left(\sum_{j=i}^{R-1} V_j\right).
$$
Start with section $[0,r)$ whose minimum is at $l$. Include its
contribution, then recurse on $[l+1,r)$. At each subsequent minimum
include both subintervals $[L,i)$ and $[i+1,R)$. The
[triangle identity](MandelbrotArea/RecordTriangle.lean) counts each
pair $D_jV_k$, $j\le k$, $l\le k<r$, exactly once. Thus
[`mass_nonneg`](MandelbrotArea/RecordFactor.lean) reduces $M_{lr}\ge0$
to $C_{LiR}\ge0$ on these sections.

## Proof for at most one small visit

Put $s=-t$. [`RecordTrap`](MandelbrotArea/RecordTrap.lean) proves
$11/8\le s\le2$ with the upper bound in [`RecordRegion`](MandelbrotArea/RecordRegion.lean).
For example, in $5/4\le s\le11/8$ put $b=s^2-s$ and $d=(s-b^2)^2-s$.
For $d>0$, the second iterate maps $[0,b]$ into $(0,b]$.
For $d<0$ one has $-3/20<d$ and
$$
 d\le f_{-s}^{4}(x)\le d+(20/3)x^2<0\qquad(d\le x\le0).
$$
The intermediate iterates avoid zero. The case $d=0$ returns by
period four. [`RecordParameter`](MandelbrotArea/RecordParameter.lean)
handles smaller $s$.

Divide each sum in $C_{LiR}$ by its entry at $i$.
Since $D_i V_i>0$, it suffices to show that both ratios are nonnegative.

* The left ratios $B_j=(\sum_{k=L}^j D_k)/D_j$ start at $B_L=1$
  and satisfy $B_j=1+B_{j-1}/(2x_j)$. If all marks from $x_{L+1}$
  through $x_i$ have modulus at least $3/8$, then $0\le B_j\le2$.
  For $3/8\le |x_j|<1/2$ we have $x_{j-1}\le-9/8$ and
  $x_{j-1}^2-s>-3/8$. The induction gives $B_{j-1}\le3/4$.
  The [starting case](MandelbrotArea/RecordLeft.lean) uses
  $|x_L|\le|x_{L+1}|$.
* The right ratios $T_j=(\sum_{k=j}^{R-1} V_k)/V_j$ start at
  $T_{R-1}=1$. They satisfy
  $T_j=1+x_{j+1}T_{j+1}/(2x_{j+2}^2)$. At $x=x_{j+1}$,
  $U=T_j$, the [induction](MandelbrotArea/RecordCap.lean) proves
  $U\le3/2$ and
  $$
  \begin{aligned}
    x<0 &\ \Longrightarrow\ 4(s+x)U\ge4(s+x)+3x,\\
    x\ge0 &\ \Longrightarrow\ U\ge-3,\\
    0\le x,\ x^2\le s &\ \Longrightarrow\ (x^2-s)U\le x^2.
  \end{aligned}
  $$
  The last estimate uses
  [`cube_shift`](MandelbrotArea/RecordCubic.lean), based on
  $4s^3-27x^2(s-x^2)^2=(s-3x^2)^2(4s-3x^2)$.
  At the minimum, $|x_{i+1}|\le|x_j|$ for $i+1\le j\le R$
  gives $T_i\ge0$. The [actual restriction](MandelbrotArea/RecordRight.lean)
  requires $|x_{j+3}|\ge3/8$ only for $i\le j$, $j+2<R$ with
  $x_{j+1}\ge0$, $x_{j+2}<0$ and $T_{j+1}<0$.

## What remains

It suffices to prove the following at every interior $t$ for
arbitrarily large return periods of the real tower.

1. Prove $C_{LiR}\ge0$ on the sections with **at least two distinct**
   marks of modulus below $3/8$ among $x_{L+1},\ldots,x_R$.
2. When $D_nP_n>0$, bound $|Z_{lr}|\le A|P_r|M_{lr}$
   for consecutive records.
3. In the same case bound $|P_r|\le B|P_n|$ at every positive record,
   with $A\ge0$ and $AB\le2$.

The constants can depend on the row and on $t$. These are sufficient
tests. The coverage inequality might hold even if some of them fail.
The construction uses the order of the real line.
