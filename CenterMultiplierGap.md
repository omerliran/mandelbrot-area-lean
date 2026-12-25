# A uniform multiplier gap at quadratic centers

**Proved in Lean, December 25, 2026.** [CenterGap.uniform and CenterGap.same_period](MandelbrotArea/CenterGapUniform.lean) use only the standard axioms of Lean. The same-period statement implies the logarithmic gap of [Jaswal, Proposition 10.8](https://hexagonmath.org/2612.06494v1) by taking the logarithm. The proof below also covers a shorter critical period.

## Statement

Write $f(z)=z^2+c$. There is an absolute $\epsilon>0$ such that if $0<q\le p$, $f^q(0)=0$ and $x$ has exact period $p$ with nonzero multiplier $\mu=(f^p)'(x)$, then
$$
 |\mu|\ge 1+\epsilon.
$$
Here $q$ need not divide $p$. The proof gives existence without a practical numerical value of $\epsilon$.

Write $X$ for the orbit of $x$ and $B$ for the critical orbit. [Cycle data](MandelbrotArea/CenterGapCycles.lean) gives $\#B\le q\le p=\#X$ and strict repulsion. Indeed the multiplier cannot have modulus one by algebraic integrality at a center, and two distinct attracting cycles are impossible. At every $b\in B$ and $n\ge p$, $(f^n)'(b)=0$. At each $x\in X$ let $R=R_x$ be its positive distance to $B$.

## Finite proof

1. **Separate the orbit.** Assume $1<|\mu|\le2$. Since the open disk $D(x,R)$ avoids all critical values of every iterate, the analytic inverse $I_j$ of $f^{pj}$ fixing $x$ exists there. Its derivative at $x$ is $\mu^{-j}$. If another point of $X$ lies in $D(x,R/8)$, it lies in the image of $I_1$ by Koebe quarter, hence is fixed by $I_1$. The growth bound puts $I_1(D(x,R/8))$ in $D(x,R)$. Uniqueness near $x$ and analytic continuation give $I_{j+1}=I_j\circ I_1$ on the inner disk. The second point is then fixed by every $I_j$, contrary to $|I_j(z)-x|\le4|\mu|^{-j}|z-x|$. This proves [separation at scale $R_x/8$](MandelbrotArea/CenterGapBranch.lean).

2. **Find one near-identity return.** For any tolerance $\eta>0$ there is a finite $N$ independent of $c,p,x,R$. If $|\mu|^N\le2$, take a single inverse $G$ of $f^{pN}$ above $u\mapsto x+Ru$ on the unit disk, with $G(0)=x$. Put $J_i=f^{p(N-i)}\circ G$, $0\le i\le N$. These univalent maps all take $0$ to $x$, with $R/2\le |J_i'(0)|\le R$. The [finite covering argument](MandelbrotArea/RimReturnGapPowerContactCompact.lean) supplies $i<j$ with $|J_i-J_j|\le\eta R$ throughout the half disk. The image of this disk by $J_j$ contains $D(x,R/16)$ by Koebe quarter. Since $f^{p(j-i)}\circ J_j=J_i$, we have found an [iterate](MandelbrotArea/CenterGapRecurrence.lean) $F=f^{p(j-i)}$ with $|F(z)-z|\le\eta R$ on that disk. Its exponent may depend on $x$.

3. **Propagate smallness.** For every $\delta>0$ one can choose $\eta$ so that $|F(z)-z|\le R/32$ throughout any connected subset of $\overline D(x,2R)$ containing $x$ and staying at distance at least $\delta R$ from $B$. Here is the [local estimate](MandelbrotArea/CenterGapTransport.lean). If $|F-\mathrm{id}|\le D/2$ on $D(y,D)$ and $D(y,128D)$ misses $B$, then $|F'(y)|\le2$. An inverse above $D(F(y),64D)$ taking $F(y)$ to $y$ covers $D(y,8D)$, so $|F-\mathrm{id}|\le128D$ there. [Propagation by divided differences](MandelbrotArea/DiskPropagation.lean) now makes the displacement as small as desired on $D(y,2D)$ by asking for sufficient smallness on the original disk. Take $D=R\min(1,\delta)/128$. A [packing bound](MandelbrotArea/RescaleCircuitChains.lean) gives a uniform finite number of steps of length at most $D$.

4. **Force many separated marks.** Let $b\in B$ be nearest to $x$. Every circle about $b$ of radius $s\in[3R/4,7R/8]$ meets $\overline D(x,R/4)$. If the circle stayed at least $\delta R$ from every critical value, with $\delta\le1/8$, Step 3 applied to the union would bound $|F-\mathrm{id}|$ by $R/32$ on the circle. Cauchy's estimate would give $|F'(b)-1|\le R/(32s)<1$, contrary to $F'(b)=0$. Fix $M\ge2$ and take $\delta=1/(100M)$. The $M$ radii $3R/4+4i\delta R$ for $0\le i<M$ therefore give [marks in $B$](MandelbrotArea/CenterGapCircle.lean) within $2R$ of $x$ at mutual distances at least $\delta R$.

5. **Count at all scales.** [The finite packing proof](MandelbrotArea/CenterGapPacking.lean) takes $a=\delta/2$ and visits pairs $(x,b)\in X\times B$ in descending order of $R_x$. Retain a pair unless a previously retained mark lies at distance less than $aR_x$ from $b$. The retained pairs have different marks, so there are at most $\#B$. For each $x$ the $M$ marks of Step 4 have distinct representatives within $3R_x$ of $x$ at scales at least $R_x$. At most one representative has scale at least $2^nR_x$ if $a2^n\ge6$, by separation of retained marks. Conversely, a fixed representative of scale $T$ is used by at most $C$ points per band $(T/2^{j+1},T/2^j]$ by Step 1 and planar packing. Thus
$$
 (M-1)\#X\le nC\#B.
$$
Take $k=C+11$, $M=2^{2k}$ and $n=2k+11$. Then $a2^n\ge6$ and $M-1>nC$, a contradiction.

Choose $M$ first, then $\delta$, then the tolerance of Step 3, then $N$ in Step 2. Continuity gives $t>1$ with $t\le2$ and $t^N\le2$. The contradiction applies whenever $|\mu|\le t$, so $\epsilon=t-1$ works.

## Application to coverage and remaining inputs

Let $\psi_H$ be the inverse multiplier of any period-$p$ component. Suppose the critical values of the multiplier on the normalized cycle surface stay outside a fixed disk of radius $1+\rho$ as claimed in [Jaswal, Corollary 1.5](https://hexagonmath.org/2612.06494v1). Properness then gives a single-valued holomorphic extension of each sheet over that disk. Univalence outside the unit disk is unnecessary. At a parameter in $\psi_H(D(0,1/2))$ all the other $p$-cycles have multiplier modulus at least $(1+\epsilon)^{1/3}$ by applying Harnack to the logarithm of each modulus over the unit multiplier disk. Here the other cycles move holomorphically since the component is simply connected and no cycle has multiplier one. The asserted uniform extension, the cycle surface, and the holomorphic motion over an attracting component are additional Lean obligations.

Fix $0<r<\min(\rho,1/2,(1+\epsilon)^{1/3}-1)$. Then on $|\lambda|=1+r$ the extended sheet avoids the above image. By Koebe its distance to $a=\psi_H(0)$ is at least $|\psi_H'(0)|/8$. The holomorphic function
$$
 h(\lambda)=\frac{\psi_H(\lambda)-a}{\lambda\psi_H'(0)},\qquad h(0)=1
$$
has no zero there or inside, by the multiplier gap at the center and uniqueness over the open disk. Harnack applied to $\log(8(1+r)|h|)$ gives an absolute upper bound on $|h|$ throughout $|\lambda|\le1+r/2$. This gives the shape input to [the coverage argument](InfiniteCoverage.md). More directly, a parameter with multipliers of modulus at most $1+r/2$ at unbounded exact periods has infinitely many distinct witnesses to coverage via the corresponding sheets. This is a conditional shortcut. Such multipliers at the specified parameter have yet to be produced, and bounded-type nests may require the separate disk argument.
