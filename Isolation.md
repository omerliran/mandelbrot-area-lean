# From derivative records to groups of centers

For $f_c(z)=z^2+c$ put $P_i(c)=f_c^i(c)$ and $D_i(c)=(f_c^i)'(c)$,
where the prime in $D_i$ is a dynamical derivative.
Suppose $c$ has no attracting cycle. At an attracting component $G$ let
$q_G$ be its period, $a_G$ its center and $J_G$ the absolute value of
the derivative of the multiplier with respect to the parameter at $a_G$.
Write $d_G=|c-a_G|$. Recall $\pi\le J_G^2|G|$.

## What is unconditional

[ClusterCoverage](MandelbrotArea/ClusterCoverage.lean) proves the following
alternative in `MandelbrotArea.Periods.Renorm.Visits.Cluster`.

There is a universal $C\ge1$ such that every infinitely renormalizable
parameter $c$ has arbitrarily late times $n$ with
$$
 |D_n(c)|\le C |D_i(c)|\quad(0\le i\le n). \tag{1}
$$

At each such time choose **any nearest center** $a_H$ among centers of
period at most $n$. Write $p=q_H$, $d=d_H$, $k=\lfloor n/p\rfloor$.
Form the finite set $I$ and integer $M$ by
$$
 L=24+\frac{4\log((n+1)^3 C)}k,\qquad
 I=\{G:q_G\le n,\ d_G<16(1+\lfloor p/q_G\rfloor)^2 Ld\},
 \qquad M=\sum_{G\in I}\lfloor n/q_G\rfloor .
$$
Then [Nearest.power](MandelbrotArea/ClusterMass.lean) gives
$$
 \boxed{\displaystyle (d J_H)^k\le C(2e^2)^M.} \tag{2}
$$
Consequently **either** $c$ satisfies the [coverage inequality](Towers.md)
**or** $M/k\to\infty$ along all the times (1), uniformly in ties for
the nearest center. Indeed, if $M\le mk$ infinitely often for some
integer $m$, then $d J_H\le C(2e^2)^m$ there. No finite list of centers
can keep supplying these choices. This yields infinitely many distinct
components with $\pi d_H^2\le C^2(2e^2)^{2m}|H|$, stronger than the
required bound growing linearly in the number requested.

**Unresolved.** The proof supplies (1), the estimate (2) and the
alternative. I do not know how to exclude the second case for every
infinitely renormalizable $c$, or how to verify coverage in that case.

## Proof of the alternative

1. [CubicRecord](MandelbrotArea/CubicRecord.lean) uses the
   [derivative copies](Periodic.md) to get (1). Given a cutoff $N$,
   minimize $|D_i|$ through $N$. There is a later $n$ with $|D_n|$
   at most a universal multiple of this minimum. If a new minimum
   occurs between $N$ and $n$, take that time. Otherwise $n$ works.
2. [ClusterNearest](MandelbrotArea/ClusterNearest.lean) shows that for
   every $H$ there is a strictly closer center. The ball $B(c,d_H)$
   meets $H$ since $H$ is open and contains $a_H$. The ball contains
   $c$, so it meets the frontier of the attracting locus by connectedness.
   That frontier is $\partial M_{\rm set}$, the boundary of the Mandelbrot
   set, and every point of it is approximated by centers. This argument
   works even if $c$ were in a hypothetical nonhyperbolic interior component.
3. For $0\le i\le n$ put $k_G(i)=\lfloor i/q_G\rfloor$ and set
   $$
    Q_i(x)=\prod_{G\in I}
     \left(\frac{x-a_G}{c-a_G}\right)^{k_G(i)},\qquad
    F_i(x)=D_i(x)/Q_i(x).
   $$
   [CubicCycles](MandelbrotArea/CubicCycles.lean) computes the leading
   coefficient at a single center. Both the value and the parameter
   derivative of the critical orbit repeat after one full circuit there.
   [ClusterRemoval](MandelbrotArea/ClusterRemoval.lean) extends $F_i$
   analytically to every center. Let $r=n\bmod p$ and let $Q_i^*$ omit
   the factor of $H$. Then
   $$
    |F_n(a_H)Q_n^*(a_H)|=(dJ_H)^k |D_r(a_H)|,\qquad
    |F_r(a_H)Q_r^*(a_H)|=|D_r(a_H)|.
   $$
4. [ClusterMinimum](MandelbrotArea/ClusterMinimum.lean) gives the common
   lower bound on $B(c,Ld)$,
   $$
    1\le B|F_i(x)|,\qquad B=(16L)^M(n+1)^3 .
   $$
   To see it, use $d_G\ge d$ in $I$. Each normalized linear factor
   has modulus at most $2L$. If $x$ is in $G\in I$ with multiplier
   $w$, the bound for that factor improves to $16L|w|$ by univalent
   growth for $|w|\le1/2$ and the triangle inequality otherwise.
   This absorbs the entire multiplier power in the [cubic
   bound](Cubic.md). For $x$ in a component outside $I$ of period $q\le n$,
   the search radius and distortion give $|w|^{1+\lfloor p/q\rfloor}
   \ge1/2$. Since $\lfloor n/q\rfloor\le 2k(1+\lfloor p/q\rfloor)$,
   this costs at most $4^k$. See [ClusterGrowth](MandelbrotArea/ClusterGrowth.lean)
   and [ClusterRim](MandelbrotArea/ClusterRim.lean).
5. More generally take any $L>2$ and any finite $I$ containing $H$
   and the specified centers, with $d_G\ge d$ in $I$. If
   $2\log(BC)\le h(L-2)$, apply the [logarithmic comparison](MandelbrotArea/ClusterDistance.lean)
   in the two disks of radius $(L-1)d$ centered at $c$ and $a_H$.
   In each use the analytic logarithm and Borel–Carathéodory. This gives
   $$
    |F_n(a_H)|\le e^h |D_n(c)|,\qquad
    |D_n(c)|\le Ce^h |F_r(a_H)|.
   $$
   The reverse comparison uses (1) and $Q_r(c)=1$ when $|F_r(a_H)|\le C$.
   Otherwise $|D_n(c)|\le C$ already suffices.
6. [ClusterWeights](MandelbrotArea/ClusterWeights.lean) cancels the
   nonzero $D_r(a_H)$ and keeps the exact exponents,
   $$
    (dJ_H)^k\le Ce^{2h}
      \prod_{G\in I\setminus\{H\}}
        \left(\frac{|a_H-a_G|}{d_G}\right)^{k_G(n)-k_G(r)}. \tag{3}
   $$
   The product can be small even for many neighbors. With $h=k$,
   a product bounded by $A^k$ infinitely often suffices for coverage
   (`product_coverage`). For the displayed choice of $L$ at the start,
   [ClusterScale](MandelbrotArea/ClusterScale.lean) gives $h=M$ using
   $\log(16L)\le 5+L/4$ and $k\le M$. Bound each ratio by two to get (2).

## Other local estimates

* At a center $a$ with first return $n+1$, [CenterClearance](MandelbrotArea/CenterClearance.lean)
  gives $1\le4|P_i(a)||D_n(a)|$ and $|D_i(a)|\le16 |P_i(a)||D_n(a)|^2$
  for $i<n$. Take $j<n$ minimizing $R=|P_j(a)|$. The inverse branch
  of $f_a^n$ on $B(0,R)$ taking zero to $a$ misses $P_{j+1}(a)$, which
  maps to $P_j(a)$ on the boundary. Its distance from $a$ is $R^2$.
  Koebe's quarter theorem gives $R/(4|D_n(a)|)\le R^2$.
* For $t_i=\log(2(i+1)^3 |D_i(c)|)$, if $R>0$ and
  $2(t_n+t_{n+1})|P_n(c)|<R|P_n'(c)|$, then
  [CubicLocation](MandelbrotArea/CubicLocation.lean) finds $x\in B(c,R)$
  in a component $G$ of period $q\le n+1$. Put $b=\lfloor(n+1)/q\rfloor$.
  Then $d_G<16b^2R$ and $\pi|x-a_G|^2\le |G|\log(2b)$.
  Apply the [half-plane Schwarz estimate](MandelbrotArea/CubicChange.lean)
  to the logarithms of $D_n$ and $D_{n+1}$, using $D_{n+1}=2P_nD_n$.
* For a single center of period $p$, [CubicComparison](MandelbrotArea/CubicComparison.lean)
  proves $d_H J_H\le e|D_p(c)|$ if every other center with $q_G\le p$
  has $d_G\ge 16\lfloor p/q_G\rfloor^2 Fd_H$, where
  $F=16(1+\log(16(p+1)^3|D_p(c)|))$. For an isolated center at a later
  record see [CubicTransit](MandelbrotArea/CubicTransit.lean) and
  [CubicVacancy](MandelbrotArea/CubicVacancy.lean).
