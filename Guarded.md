# Univalent disks and earlier returns at the same indices

Write $f(z)=z^2+c$, $P_j=f^j(c)$, $A_j=|P_j|$, $D_j=|(f^j)'(c)|$
and $E_j=D_{j+1}=2 A_jD_j$. The derivative in $D_j$ is spatial.

## Results valid at every infinitely renormalizable parameter

[`Carve.samples`](MandelbrotArea/GuardedDrop.lean) gives absolute
$\kappa,\beta,L,\epsilon,K>0$. For every complex $c$ with
[`InfiniteReturns c`](HighPeriods.md) and every $\delta>0$ there
are arbitrarily late $i$ with $0<A_i<\delta$ at which **all** the
following statements hold. Put $m=\kappa E_i^\beta$.

* The [paired inverse](Joint.md) exists with constants $\epsilon,K$.
  In particular $E_i\le K$.
* $0<m\le1$. The disk $B(c,m A_i^2)$ in the dynamical plane
  contains no preimage of zero of any depth $0$ through $i$.
  The iterate $f^i$ is injective there. For all $j\le i$,
  $$
  m A_i^2<36 A_j^2,\qquad m A_i^2D_j\le4A_j .
  $$
* For **every** $B>0$,
  $$
  \sum_{j<i}\left(\frac{m^4 A_i^2D_j B}{B^2+A_j^2}\right)^2
     \le 110976.
  $$
* For each $j<i$ there is a $y$ with $f^s(y)=0$ for some $s<i$ and
  $m^4|y-c|\le L A_j^2$.

The main definitions are [`Guarded`](MandelbrotArea/GuardedReturns.lean)
and [`Sample`](MandelbrotArea/GuardedDrop.lean) under
`MandelbrotArea.Periods.Renorm.Contraction.Carve`.
[`Guarded.sum` and `Guarded.count`](MandelbrotArea/GuardedVisits.lean)
give a consequence at any fixed radius factor $T>0$. Take any set $I$
of indices $j<i$ with $A_j\le T A_i$. Then
$$
m^8\sum_{j\in I} E_j^2\le 1775616 T^4 .
$$
If $E_j\ge\eta>0$ on $I$, the same upper bound holds for
$m^8\eta^2\# I$. This does not give a uniform count in the absence
of lower bounds on the derivatives.

## From these disks to parameter coverage

Let $d_i$ be the distance from $c$ to a nearest center through period
$i+1$. Set $g_i=d_{i-1}/d_i-1$ for $i>0$.
[`Contacts.sample_alternative`](MandelbrotArea/SampleCoverage.lean)
gives a universal $D\ge1$ such that, if [coverage](Towers.md) fails,
then at **every sufficiently late** index with the sample properties
and $E_i\le K$,
$$
       d_{i-1}\,m^5 < (D+1)d_i.
$$
In fact $g_i\,m^5\ge D$ at unboundedly many such indices suffices for
coverage. The argument has two parts.

1. A positive gain means the nearest center $a$ has exact period $i+1$.
   Write $J$ for the modulus of its multiplier derivative.
   The disk with center $c$ and radius $(1+g_i)d_i$ omits all
   shorter-period centers. Also $4d_i J\ge1$ by the quarter theorem.
   For $B\ge1$ define
   $C(B)=10^{100}B+8\,\mathrm{gapCost}(4096)$, using
   [the return estimate](ReturnGaps.md).
   If $g_i\ge C(B)$, the [motion estimate](Preimages.md) gives a
   zero $x$ of $f^i$ at the base parameter such that
   $B|x-c|\le |y-c|$ for every earlier preimage $y$.
   See [PreimageDrop](MandelbrotArea/PreimageDrop.lean) and
   [CenterGains](MandelbrotArea/CenterGains.lean).
2. By the disk and earlier preimage estimates,
   $B m^5 A_i^2\le L A_j^2$ for all $j<i$. Choose the constant $K_0$
   from the [deep return test](MandelbrotArea/ContactCoverageTest.lean)
   for relative gap one and derivative bound $K$.
   Use $D=C(1+L K_0^2)$ and $B=1+L K_0^2/m^5$.
   The assumed gain gives $g_i\ge C(B)$, so $K_0 A_i\le A_j$
   for all $j<i$. Hence $d_iJ$ has a uniform upper bound.
   See [GuardedGap](MandelbrotArea/GuardedGap.lean).

This leaves open whether the gains are large enough. In particular the
orbit estimates alone do not imply that a nearest center changes at the
selected indices.

## Keeping the distance to the edge of the chart

Use the charts from the [weighted packing argument](Joint.md).
In the notation of that argument $f^i\circ g=h$, $g(v)=c$,
$h(0)=0$, $a=1-|v|$, $0<w\le2$ and $1<\alpha<2$.
Constants in this paragraph are independent of the parameter and period.
The [revised selection](MandelbrotArea/WeightedDescent.lean) accounts
for the weight $w^\alpha$ of each cut as well as the derivative cost.
At the [selected encounter](MandelbrotArea/RimSaving.lean),
$$
 w^2\le4w^\alpha\le4\,\mathrm{limit}(C)a^2,\qquad
 E_i\le C_1 w^{1-\alpha/2}.
$$
When $|v|\ge1/2$ the formula for $w$ gives
$a|g'(v)|\ge C_2 w R^2$. For $|v|<1/2$ the
[distortion estimate](MandelbrotArea/RimRadius.lean) gives the same
bound. Apply the quarter theorem to $g$ on $B(v,|v|a)$, which misses
the zero coordinate. Since $A_i\le1024R|v|$, this produces
[a disk of radius $C_3w A_i^2$](MandelbrotArea/RimClearance.lean)
with the required exclusions. [RimPrefixes](MandelbrotArea/RimPrefixes.lean)
uses the quarter theorem and the impossibility of a trapping disk at
a Julia point to get the two inequalities on earlier iterates.

For $G_j=f^j\circ g$, $j<i$, both $G_j$ and $1/G_j$ are univalent.
[Distortion of the two functions](MandelbrotArea/RimSpherical.lean) gives
$$
 a^3 \frac{|G_j'(v)|}{B^2+|G_j(v)|^2}
 \le 2 \frac{|G_j'(0)|}{B^2+|G_j(0)|^2}.
$$
Apply the [disk packing estimate](MandelbrotArea/RimEnergy.lean)
to the [rescaled maps](MandelbrotArea/RimString.lean) $G_j(rz)$
with $r=C_4 w A_i/R$. The final scale is small enough by the earlier
radius bounds. [RimCost](MandelbrotArea/RimCost.lean) gives
$r a^3|g'(v)|\ge C_5 w^4 A_i^2$. Finally
[RimFormer](MandelbrotArea/RimFormer.lean) uses $y=G_{j+1}(0)$ and
$a^2|G_j(0)|\le9 A_j$. Set $\beta=(1-\alpha/2)^{-1}$ and
[choose $\kappa$](MandelbrotArea/RimMass.lean) so $m\le w/2$,
$m\le C_3 w$ and $m^4\le C_5 w^4$.
