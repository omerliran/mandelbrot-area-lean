# Why the separation cannot be dropped in the first tree sum

Informal proof for review, 29 December 2026. In this note use the ceiling convention of [TwoValues](TwoValues.md), **not** the floor convention of [BinaryValues](BinaryValues.md). Put $C_n(q)=c_{2^{n+1}}(q)$ and $e(q)=e^{2\pi i q}$. At every finite depth, each jump of the contour $C_n$ occurs with its reverse. Consequently the ordinary polygon that joins consecutive values has signed area **zero**. We locate the contribution that survives in the angular sums of TwoValues §5.

## 1. The two histories on a wake

We use the characteristic pairs of parameter angles. The external inputs are the pairing of nonzero periodic angles under doubling into noncrossing pairs of the same exact period and the fact that neither orbit enters the open interval between paired angles, using the interval that omits zero. See Milnor, [Theorems 1.2 and 1.5](https://arxiv.org/pdf/math/9905169#page=4) and [Lemma 2.6, its proof and the following remark](https://arxiv.org/pdf/math/9905169#page=11). Noncrossing also follows from the disjoint ray pairs.

Let $\alpha<\beta$ be a pair. We claim, at every depth $n$,
$$
   \boxed{\quad C_n(\alpha-)=C_n(\beta+),\qquad
                C_n(\alpha+)=C_n(\beta-).\quad}                     \tag{1}
$$
Fix one of these two comparisons. At either angle $a$ use throughout
$$
    j_h(a)=
       \begin{cases}
         \lceil(2^h-1)a\rceil &\text{on the minus side},\\
         \lfloor(2^h-1)a\rfloor+1 &\text{on the plus side}.
       \end{cases}
$$
The two $j_h$ have equal parity at each $h\ge1$. Indeed nonzero points on the grid of denominator $2^h-1$ are exactly the nonzero angles whose periods divide $h$. All the grid points strictly between $\alpha,\beta$ have partners there as well. When the two ends are on the grid, both or neither enter the count for the chosen comparison.

We prove by induction on $p\ge1$ that $Y_M$, $M=2^p$, is the same for the two one-sided histories and
$$
           Y_M(e(j_{p+r}(\alpha)/M))
                  =Y_M(e(j_{p+r}(\beta)/M))\qquad(r\ge0).             \tag{2}
$$
At $p=1$ use the slit and parity. In the induction, $r=0$ gives the same mark for the next square root, hence the same $Y_{2M}$. For (2) at $2M$ put $h=1+r$, $J_a=j_{p+h}(a)$ and $K_a=j_p(a)$. The two candidate values have equal squares by (2). If they are nonzero, neither $J_a$ modulo $M$ equals either cut index $K_\alpha,K_\beta$, since both lower cut vertices have the marked value.

In this nonzero case $(2^h-1)a$ is nonintegral, since otherwise $J_a-K_a=M(2^h-1)a$ by consistent one-sided rounding. In fact
$$
           \left\lfloor\frac{J_a-K_a}{M}\right\rfloor
                           =\lfloor(2^h-1)a\rfloor .
$$
The integer $J_a-K_a$ differs from $M(2^h-1)a$ by less than one and is not a multiple of $M$. Thus the signs of the two half circles, measured from their respective cuts, agree by the parity statement.

These signs also agree when measured from the **same** cut. Indeed $1\le K_\alpha\le K_\beta<M$. Set $u=\{2^h a\}$. Before reduction modulo $M$, the one-sided upper rounding of $Mu-a$ lies in $[0,M]$ and represents $J_a$ modulo $M$. If $u\le\alpha$ this integer is at most $K_\alpha$, and if $u\ge\beta$ it is at least $K_\beta$. At equality with an endpoint this uses either the identical convention at that endpoint, or the strict inequality after subtraction of the other angle. The characteristic interval property exhausts the possibilities. The residue avoids both cut indices. Changing cuts therefore cannot change either sign. The two radial rays of TwoValues §2 now select the same lift, a rule valid also at vertices with nonzero common square. This proves (2) and hence (1).

## 2. What survives at a nonzero separation

Let $\delta_x=C_n(x+)-C_n(x-)$ at every nonzero periodic angle $x$ of exact period at most $n$. These include all possible interior jumps. By (1) paired jumps are negatives and the whole preceding histories occur in reverse order. The sum of the interior jumps is zero, so periodic continuation has no jump at zero either. Every antisymmetric function of successive histories has sum zero, including the signed area integrand $\Im(\bar u v)$ on consecutive marked values.

For $0<h<1$ there is an exact formula
$$
  \boxed{\displaystyle
    \int_0^1\Im(\overline{C_n(q)}\,C_n(q+h))\,dq
       =-\sum_{0<\{y-x\}<h}
                 (h-\{y-x\})\Im(\overline{\delta_x}\,\delta_y).}      \tag{3}
$$
Use ordered pairs of the angles just specified. The left side is continuous and piecewise linear. Its value at zero is zero and its right derivative there is the sum over jumps of $\Im(\overline{C_n(x-)} C_n(x+))$, also zero. Its distributional second derivative is minus the imaginary part of the periodic autocorrelation of the derivative measure of $C_n$, by integration by parts. That measure consists of the atoms of mass $\delta_x$. Integrating twice proves (3).

The two ends of a single characteristic pair contribute no imaginary product with one another. In particular for each finite $n$ formula (3) vanishes identically below the least positive jump separation. Taking this small-separation limit first would discard the entire area.

## 3. Deleting a fixed finite set of periods

Use (3) with $h=1/K$, divide by $\sin(2\pi h)$ and average over the depths in TwoValues §5. For any fixed $p$ one may delete all terms in which **either** angle has period at most $p$, with no change of limit.

Take $h$ smaller than the circular separation among these finitely many selected angles. At one selected angle $x$, its terms in (3) add up to
$$
  \Im\left(\overline{\delta_x}
        \left[h(C_n(x+)+C_n(x-))-\int_{-h}^h C_n(x+r)\,dr\right]\right)
$$
by summation by parts on each side. There is no double counting by the separation condition. Combining the expressions for a selected pair $\alpha,\beta$ cancels the boundary terms exactly by (1), leaving
$$
          -\Im\left(\overline{\delta_\alpha}
            \int_{-h}^h (C_n(\alpha+r)-C_n(\beta+r))\,dr\right).
$$
After normalization and averaging, replacing the two functions inside the integral by $C=\Psi\circ e$ costs $O(\sqrt K N^{-1/60})$ for this pair by $|\delta_\alpha|\le4$, Cauchy–Schwarz and TwoValues (10). Here $N=K^{60}$.

Both centered interval means of $C$ tend to the same point. Indeed the radial limits at the two periodic rays agree by the wake theorem. The interval multiplier $\sin(2\pi jh)/(2\pi jh)$ differs from the Poisson multiplier $\exp(-2\pi|j|h)$ by $O(\min(|j|h,1/(|j|h)))$ for $j\ne0$. The sum of squared differences divided by $|j|$ is uniformly bounded by splitting at $1/h$. Since $\sum |j||\widehat C(j)|^2<\infty$ and the difference tends to zero on each mode, Fourier Cauchy–Schwarz on the tail gives convergence to zero of the discrepancy of the two means. The Poisson value differs from the exterior radial value at radius $\exp(2\pi h)$ only in the leading power, by $O(h)$. This proves the claim.

The terms with growing periods at both angles are still needed. The argument does not justify a cutoff growing with $K$, nor does it sum the remaining correlations.
