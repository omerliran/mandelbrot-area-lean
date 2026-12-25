# A Euclidean route to a multiplier gap at centers

**Proposed argument, December 25, 2026.** This is an alternative to the hyperbolic metric step of [Jaswal, Proposition 10.8](https://hexagonmath.org/2612.06494v1). It uses univalent inverse branches on disks, Cauchy's estimate and finite packing. The proposal has had an informal independent review. The Lean verification status is separate.

## Statement

There should be an absolute $\epsilon>0$ with the following property. If $0$ has exact period $p$ under $f(z)=z^2+c$ and $X$ is any other cycle of exact period $p$, the multiplier $\mu$ of $X$ has $|\mu|\ge 1+\epsilon$. Write $B$ for the critical cycle. The essential equality is $\#B=\#X=p$.

Each other cycle is repelling. The [center parameter is an algebraic integer](MandelbrotArea/CenterJacobian.lean), and [no neutral cycle is possible](MandelbrotArea/IntegralCycles.lean) since a multiplier of positive period is twice an algebraic integer. Two attracting cycles cannot coexist, since the unique critical point must be attracted to each. Thus $|\mu|>1$. On the disk $D(x,d)$ with $d=\operatorname{dist}(x,B)$, the [univalent inverse branches](MandelbrotArea/DiskPullbacks.lean) of $f^{mp}$ fixing $x$ exist for all $m\ge1$ because the disk misses all critical values.

## Suppose that $|\mu|\to1$

Allow the polynomial, period and both cycles to vary. All statements about convergence below concern such a sequence, and all estimates are independent of the choice of $x\in X$. The finite set $B$ contains every critical value of every positive iterate, and every member of $B$ is a critical point of $f^p$.

1. **Separation.** Put $d=d_x=\operatorname{dist}(x,B)>0$. In coordinates $z=(w-x)/d$, let $I_m$ be the inverse branch of $f^{mp}$ fixing 0 on the unit disk. It is injective and $I_m'(0)=\mu^{-m}$. Suppose another point of $X$ has coordinate $u$ with $0<|u|<1/8$. For $|\mu|\le 2$, Koebe's quarter theorem puts $u$ in the image of $I_1$, so $I_1(u)=u$. The growth theorem gives $|I_1(z)|\le |z|/(1-|z|)^2<1$ for $|z|<1/8$. Thus $I_{m+1}=I_m\circ I_1$ on that disk by uniqueness near 0 and the identity theorem. Every $I_m$ then fixes $u$, contradicting $|I_m(u)|\le |\mu|^{-m}|u|/(1-|u|)^2$ as $m\to\infty$. In particular $|x-y|\ge d_x/8$ for distinct $x,y\in X$.

2. **A near-identity iterate.** Pass to a subsequence where $\mu^{-1}$ has a unit limit. For any prescribed accuracy choose a positive power of that limit sufficiently close to 1 by recurrence on the circle. Diagonal selection gives integers $h>0$ with $\mu^{-h}\to1$. Put $F=f^{hp}$, in the same normalized coordinates, and $J_m=I_{hm}$ with $J_0=\mathrm{id}$. There is an absolute $r>0$ such that $F\to\mathrm{id}$ uniformly on $D(0,r)$.

   Here is a proof avoiding a limit of iterated germs. The growth estimate gives $|J_m(z)|\le4|z|$ for $|z|\le1/2$. Cauchy estimates give an absolute $t\in(0,1/8)$ with $|J_m'(z)-J_m'(0)|\le1/4$ when $|z|\le4t$. First fix $N$. Eventually $|J_m'(0)-1|\le1/4$ for $0\le m\le N$. On $|z|\le t$, $J_{m+1}(z)=J_m(J_1(z))$. Integrating the derivative along the segment from $z$ to $J_1(z)$ gives
$$
 |J_{m+1}(z)-J_m(z)-(J_1(z)-z)|\le |J_1(z)-z|/2 .
$$
   Sum over $0\le m<N$. It follows that $|J_1(z)-z|\le 2|J_N(z)-z|/N\le 10t/N$. The image of $D(0,t)$ covers $D(0,t/8)$ by Koebe since $|J_1'(0)|\to1$. Taking $r=t/8$ transfers the estimate to $F$ there, then $N$ is arbitrary.

3. **Propagation away from $B$.** Suppose a fixed finite chain of overlapping open disks starts in this disk and avoids the normalized critical values with a fixed positive clearance. Convergence to the identity continues locally uniformly along the chain. For a new disk choose a point in its overlap with the old region. There the values and first derivatives of $F$ tend to those of the identity. On the new disk take the inverse branch through this point, prescribed at its image under $F$. Its values and derivatives there are bounded, so it is locally bounded by Koebe distortion. On a smaller overlap it converges to the identity by local inversion, hence throughout the disk by normality and analytic uniqueness. Koebe inclusion on small subdisks transfers convergence to $F$ itself. Cover a compact path or circle by such disks. This argument works branch by branch, with no assertion of trivial monodromy on a loop.

4. **Why many critical values are needed.** Fix an integer $M\ge2$, and take $\delta=1/(100M)$. For all sufficiently late parameters and every $x\in X$, the set $B\cap D(x,2d_x)$ contains $M$ points at pairwise distances at least $\delta d_x$. Otherwise select a contrary sequence of $x$'s. In normalized coordinates choose maximal $\delta$-separated sets in the radius-2 disk of size $<M$, and pass to a subsequence so their points have limits. Their $\delta$-balls cover all local marks. Choose a radius $R\in[5/4,3/2]$ avoiding the distances of these limits from 0 by $3\delta$, and a height $a\in[0,1/4]$ avoiding their imaginary parts by $3\delta$. The excluded intervals have total length at most $6M\delta<1/4$ in either selection. The segment from 0 to $ia$ is free because $B$ misses the unit disk. The horizontal segment from $ia$ to the right intersection with the circle of radius $R$, and then the entire circle, have a fixed clearance from the marks. Hence $F\to\mathrm{id}$ uniformly on the circle by Step 3. The maximum principle and Cauchy give $F'\to1$ uniformly on the closed unit disk. A nearest member of $B$ has modulus 1 and derivative zero under $F$, a contradiction.

5. **A packing contradiction.** For a finite set $B$ let $N(s)$ be the maximum size of an $s$-separated subset. At dyadic $D=2^k$ take the points with $D\le d_x<2D$. Select a maximal $10D$-separated subset $Y$ of these. Every such $x$ lies within $10D$ of a selected point, and the disks of radius $D/16$ about the $x$'s are disjoint by Step 1. Thus this scale contains at most $161^2\#Y$ points. Start with a $16D$-separated subset of $B$ of cardinality $N(16D)$. For each selected point remove at most one mark within distance $5D$ and insert $M$ mutually $\delta D$-separated marks within $4D$ from Step 4. Different inserted groups are separated by $2D$ and surviving old marks are outside the $5D$ disks. Consequently
$$
  (M-1)\#Y\le N(\delta D)-N(16D).
$$
   Sum over the finitely many occupied dyadic scales. Increasing the sum to the intervening full integer interval and using monotonicity, the differences telescope with shift $L=\lceil\log_2(16/\delta)\rceil$. Their sum is at most $L\#B$. Thus $(M-1)p\le 161^2 Lp$. Fixing $M=2^{24}$ gives $L=35$ and a contradiction. This proves the asserted gap under the strict repulsion input.

## Application to coverage and remaining inputs

Let $\psi_H$ be the inverse multiplier of any period-$p$ component. Suppose the critical values of the multiplier on the normalized cycle surface stay outside a fixed disk of radius $1+\rho$ as claimed in [Jaswal, Corollary 1.5](https://hexagonmath.org/2612.06494v1). Properness then gives a single-valued holomorphic extension of each sheet over that disk. Univalence outside the unit disk is unnecessary. At a parameter in $\psi_H(D(0,1/2))$ all the other $p$-cycles have multiplier modulus at least $(1+\epsilon)^{1/3}$ by applying Harnack to the logarithm of each modulus over the unit multiplier disk. Here the other cycles move holomorphically since the component is simply connected and no cycle has multiplier one. The asserted uniform extension, the cycle surface, and the holomorphic motion over an attracting component are additional Lean obligations.

Fix $0<r<\min(\rho,1/2,(1+\epsilon)^{1/3}-1)$. Then on $|\lambda|=1+r$ the extended sheet avoids the above image. By Koebe its distance to $a=\psi_H(0)$ is at least $|\psi_H'(0)|/8$. The holomorphic function
$$
 h(\lambda)=\frac{\psi_H(\lambda)-a}{\lambda\psi_H'(0)},\qquad h(0)=1
$$
has no zero there or inside, by the multiplier gap at the center and uniqueness over the open disk. Harnack applied to $\log(8(1+r)|h|)$ gives an absolute upper bound on $|h|$ throughout $|\lambda|\le1+r/2$. This gives the shape input to [the coverage argument](InfiniteCoverage.md). More directly, a parameter with multipliers of modulus at most $1+r/2$ at unbounded exact periods has infinitely many distinct witnesses to coverage via the corresponding sheets. This is a conditional shortcut. Such multipliers at the specified parameter have yet to be produced, and bounded-type nests may require the separate disk argument.
