# Every residue class detects arbitrarily high periods

For $f_c(z)=z^2+c$, write $P_i(c)=f_c^i(c)$, $D_i(c)=(f_c^i)'(c)$,
$d_i=1/D_i$, and $H_c(t)=\sum_{i\ge0}d_i t^i$. At a parameter
where zero never returns to itself form the signed sum
$$
 S_n(c)=\sum_{f_c^n(z)=0}\frac1{((f_c^n)'(z))^2},\qquad S_0(c)=1.
$$
The squares are complex. Use the Lean namespace
`MandelbrotArea.Periods.Susceptibility`.

## The result for infinitely renormalizable parameters

Let $c$ satisfy [InfiniteReturns](HighPeriods.md). For **every**
quadratic-like level of period $q$, and **every** $0\le m<q$,
[`every_class_diverges`](MandelbrotArea/TreeArithmeticClasses.lean) proves
$$
 \sum_{n\equiv m\bmod q}|S_n(c)|=\infty .
$$
Here `Summable` in Lean uses unordered sums. For complex numbers it
is equivalent to absolute convergence. The result makes no assertion
about conditional convergence in the natural order.

The same divergence holds with **all centers of period at most $b$
removed**, for any fixed $b$. To state it, for a center $a$ let $p_a$
be the least positive period of zero and let $g_a$ be the inverse
multiplier map with $g_a(0)=a$. Form a polynomial and a rational function
$$
 A_a(t)=\sum_{j=0}^{p_a-1}d_j(a)t^j,\qquad
 K_a(t)=\frac{1-t^{p_a}}{(1-t^{p_a}/2)A_a(t)}.
$$
Put $u_{n,a}=g'_a(0)[t^{n-p_a}]K_a(t)$ for $n\ge p_a$.
[`high_centers`](MandelbrotArea/TreeArithmeticDelete.lean) gives
$$
 \boxed{\displaystyle
 \sum_{n\equiv m\bmod q}
 \left|\sum_{a:\ b<p_a\le n}\frac{u_{n,a}}{c-a}\right|=\infty .}
$$
Each row counts each distinct center at most once. Each fixed center
contributes an absolutely summable sequence across all rows.

The weight $u_{p_a,a}=g'_a(0)$ is the first term in the
[component area formula](Residues.md), in the sense that
$|C_a|\ge\pi |u_{p_a,a}|^2$. For [coverage](Towers.md) the missing
estimate is quantitative. The displayed divergence alone allows
large numbers of tiny terms at many distances. It gives no lower bound
of order $N$ on the number of centers satisfying
$\pi|c-a|^2\le KN|C_a|$.

## One simple pole per center

[`tree_inverse`](MandelbrotArea/TreeInverseTree.lean) identifies
$\sum S_n(c)t^n=1/H_c(t)$ as a formal series. Indeed the two lifts of
each preimage give $S_{n+1}=-F_n(c)$ with $F_n$ the
[preimage potential](Periodic.md). The resolvent equation is then
$\sum_{i=0}^n d_{n-i}S_i=0$ for $n>0$.

For $n>0$ [`tree_cauchy`](MandelbrotArea/TreeInverseParts.lean) gives
$$
 S_n(c)=-\sum_{a:\ p_a\le n}\frac{u_{n,a}}{c-a},\qquad
 \sum_{a:\ p_a\le n}a^i u_{n,a}=
 \begin{cases}0&0\le i<n-1,\\ -1/(-2)^n&i=n-1.\end{cases}
$$
This uses the rational continuation `treeMass` off the indicated finite
set. In particular it only has simple poles, including for $n$ a large
multiple of $p_a$. The individual $d_n$ can have poles of higher orders.

Here is the residue calculation. Set $p=p_a$, $c=g_a(w)$ and let
$b(w)$ be the marked periodic point with $b(0)=0$. Write
$Y_j=f_c^j(0)$, $Z_j=f_c^j(b(w))$. Then
$$
 Y_{i+1}-Z_{i+1}=D_i(c)w^2 E_i(w),\qquad
 E_i(0)=-\frac{1}{4D_{p-1}(a)^2}.
$$
All $E_i$ are regular. The first identity starts with $-b(w)^2$.
Each $Z_j$ has a holomorphic complementary factor with product $w$,
by the multiplier equation. This lets the induction multiply by
$(Y_{i+1}+Z_{i+1})/(2Y_{i+1})$ with a removable value of one,
including when the two marks coalesce at zero. See
[TreeInverseSeparation](MandelbrotArea/TreeInverseSeparation.lean).

Put $l=i\bmod p$. On the common orbit at $w=0$ there are $p-1-l$
steps to zero, one critical step, then $l$ more steps. The
[secant of the multiplier](MandelbrotArea/TreeInverseSecant.lean) across
the two marks has limiting value
$2(D_{p-1}(a)/D_l(a))^2D_l(a)$. Thus
[one full circuit](MandelbrotArea/TreeInverseCircuit.lean) gives
$$
 \frac{D_{i+p}(c)}{D_i(c)}=w+D_i(c)w^2 L_i(w),\qquad
 L_i(0)=-d_l(a)/2.
$$
Consequently [the finite value](MandelbrotArea/TreeInverseValue.lean)
of $d_{i+p}(c)-d_i(c)/w$ at $w=0$ is $d_l(a)/2$.
[Summing the periodic tail](MandelbrotArea/TreeInverseRegular.lean)
coefficientwise gives
$$
 (1-t^p/w)H_{g_a(w)}(t)\longrightarrow
 A_a(t)\frac{1-t^p/2}{1-t^p}.
$$
[Inversion](MandelbrotArea/TreeInverseSimple.lean) and
[return to parameter coordinates](MandelbrotArea/TreeInverseParameter.lean)
give residue $-u_{n,a}$. The [Newton identity](MandelbrotArea/TreeInverseInfinity.lean)
$n S_n=-\sum_{j<n}S_j T_{n-j}$ with the [periodic traces](Periodic.md)
gives $c^nS_n(c)\to1/(-2)^n$ at infinity. Partial fractions and the
moment identities follow.

## Removing finitely many centers

For $p=p_a$ and $|t|\le1$, [`center_spectral`](MandelbrotArea/TreeInversePolynomial.lean)
proves
$$
 |t^{p-1}d_{p-1}(a)|^2\le
 96\left(\sum_{i<p}|d_i(a)|\right)|A_a(t)|.
$$
Use the [transfer inequality](TransferEstimate.md) with weights
$t^i d_i$. The symmetric two-sheet equation gains a factor $t$ of
modulus at most one. The same local mass estimate applies to the
weighted poles and the only error is $A_a(t)/(z-a)$.
See [PushFrequency](MandelbrotArea/PushFrequency.lean) and
[PushClosedDisk](MandelbrotArea/PushClosedDisk.lean).
Together with $A_a(0)=1$ this proves nonvanishing on the closed disk.
Therefore $K_a$ has an [exponentially summable Taylor series](MandelbrotArea/TreeInverseKernel.lean)
with sum zero at every $p$th root of unity. No common decay rate over
the centers is assumed.

## Why every remainder occurs

For a primitive $q$th root $\xi$ the [projection](MandelbrotArea/TreeInverseProjection.lean)
$$
 G_m(t)=\sum_{j<q}\frac{\xi^{-mj}}{H_c(\xi^j t)}
      =q\sum_{n\equiv m\bmod q}S_n(c)t^n
$$
has $H_cG_m$ bounded on the open disk by the
[rotation estimate](MandelbrotArea/TraceRotations.lean). If the selected
coefficients are absolutely summable, $G_m$ is continuous on the closed
disk. The [large values of $H_c$](MandelbrotArea/DeterminantBoundary.lean)
in every neighborhood of every boundary point force $G_m$ to vanish
on the circle. The [maximum principle](MandelbrotArea/TreeInverseAnnihilator.lean)
forces $G_m=0$. Thus absolute convergence would imply
[identical cancellation](MandelbrotArea/TreeInverseDivergence.lean)
throughout the selected class.

The remaining exclusion is arithmetic and works for **any modulus**
$q>0$, independent of the level hypothesis.

1. If even one $S_n(c)=0$, then $c$ is an algebraic integer.
   [TreeArithmeticProper](MandelbrotArea/TreeArithmeticProper.lean)
   works with values of proper fractions with integral coefficients and
   monic denominators. For $j\ge2$, $(-2c)^j d_j$ belongs to this
   nonunital ring, by using the successive ratios $-c/P_{j-1}(c)$.
   The [convolution](MandelbrotArea/TreeArithmeticIntegral.lean) puts
   $(-2c)^nS_n-1$ in it too. Representing $-1$ by such a fraction
   gives a monic relation for $c$.
2. Some [embedding of $\mathbb Q(c)$](MandelbrotArea/TreeArithmeticConjugate.lean)
   sends $c$ to a parameter $b$ outside $M$. Otherwise the distinct
   $P_i(c)$ would be algebraic integers of that field with every
   embedding bounded by two, a finite set. Every zero coefficient
   remains zero under the same embedding.
3. At $b$, $H_b$ is [entire](MandelbrotArea/TreeArithmeticEntire.lean).
   For every sufficiently large $n$, on the
   [circle](MandelbrotArea/TreeArithmeticScale.lean) of radius
   $16|P_{n-1}(b)|$, the terms grow by a factor of at least eight up
   to $n$ and decay by at least eight per step afterward.
   For $W(t)=t^n d_n(b)$ the [two tails](MandelbrotArea/TreeArithmeticPeak.lean)
   give $|H_b-W|\le2|W|/7$ and $|W/H_b-1|\le2/5$.
4. Choose $n+m\equiv0\bmod q$. Then each of the $q$ summands in
   $W(t)G_m(t)$ for parameter $b$ lies within $2/5$ of one on that
   circle. Their [sum cannot vanish](MandelbrotArea/TreeArithmeticRoot.lean).
   But identical cancellation in the class gives $G_m=0$ near zero.
   Multiplication by $\prod_{j<q}H_b(\xi^jt)$ and the identity theorem
   would force the cleared sum to vanish everywhere. This contradiction
   proves [`Arithmetic.every_class`](MandelbrotArea/TreeArithmeticClasses.lean).

## A finite sufficient test

For a finite set $F$ avoiding $c$, put
$$
 L_{c,F}(z)=\prod_{x\in F}\frac{z-x}{c-x}.
$$
The moment cancellations give the [exact identity](MandelbrotArea/TreeFilterProduct.lean)
$$
 S_n(c)=-\sum_{p_a\le n}L_{c,F}(a)\frac{u_{n,a}}{c-a}
 \qquad (|F|<n).
$$
This permits auxiliary roots away from centers. The [cost](MandelbrotArea/TreeFilterScore.lean)
is $E_n(c,F)=\sum_{p_a\le n}|L_{c,F}(a)|\,|[t^{n-p_a}]K_a(t)|$.
If $E_n(c,F)<|S_n(c)|\sqrt B$, at least one center outside $F$ has
$|c-a|^2<B|g_a'(0)|^2$. The proof uses the triangle inequality.

[`Passes c N R B`](MandelbrotArea/TreeFilterCount.lean) asks that
for every set $T$ of fewer than $N$ centers of periods through $R$,
some $n\le R$ and $F\supseteq T$ with $c\notin F$ and $|F|<n$ satisfy
the strict cost test. Successively taking $T$ to contain all previously
selected centers gives $N$ distinct components. Thus `filtered_coverage`
reduces the target to finding one $K>0$ and, for every sufficiently
large $N$, a finite $R$ with `Passes c N R (K*N)`.
The test loses all phase cancellation in the cost. Whether such $R$
exist for general infinitely renormalizable $c$ remains open here.
