# A single pair with unit resultant

Informal proof for review, 27 December 2026. Let $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $J$ the sum of squared root moduli with multiplicity and $a=|M|/\pi$. For $m\ge 0$ and $k\ge1$ put
$$
 \begin{aligned}
 g&=\gcd(m+1,k),\\
 A_{m,k}&=(P_{m+k}+P_m)/P_{g-1},\qquad B_{m,k}=P_{m+k}/P_{g-1},\\
 q_{m,k}&=A_{m,k}/B_{m,k}.
 \end{aligned}                                                        \tag{1}
$$
Both polynomials are monic, integral and squarefree. All roots of $A$ are strictly preperiodic parameters and all roots of $B$ are centers. We have
$$
      |\operatorname{Res}(A,B)|=1,\qquad A(0)=2,\qquad B(0)=1.
$$
In particular every difference of a root on one side and a root on the other is an algebraic unit.

Take $k=k_N=O(N)$ eventually divisible by each positive integer. This allows $N=k=j!$ along a sequence. Then
$$
 \boxed{\displaystyle
 \frac1N\sum_{m=0}^{N-1}
    \left|J(A_{m,k})-J(B_{m,k})-2a\log 2\right|\longrightarrow0.}        \tag{2}
$$
So a fraction tending to one of the **individual** pairs work at each fixed tolerance. There is no normalization of the individual differences by time or degree. A deterministic choice with the stated limit is any pair attaining a median. One can also use a block from $N$ to $2N-1$.

For every fixed parameter $b$ with finite critical orbit, $q_{m,k}(b)=2$ exactly once $m$ is sufficiently large and $k$ is a multiple of the eventual period. By contrast $\int\log|q_{m,k}|\,d\mu_M=0$ at every step for harmonic probability from infinity. Section 4 tests whether the integral data at all those finite orbits suffice for evaluating the root difference. The multiplicity issue there remains important.

## 1. Arithmetic in any characteristic

In an arbitrary field, a zero of $P_{r-1}$ has exact critical period $s\mid r$. At such a parameter the formal derivative $P_{r-1}'$ equals $P_{s-1}'$. More precisely, as polynomials,
$$
                P_{r-1}\equiv P_{s-1}\pmod{P_{s-1}^2}
                        \qquad(s\mid r).                              \tag{3}
$$
Indeed $f_c^s(z)-P_{s-1}$ is divisible by $z^2$, where $f_c(z)=z^2+c$. Thus the orders of a common zero of $P_{m+k},P_m$ in both polynomials agree with its order in $P_{g-1}$. This proves exact division over the integers and coprimality of the two reduced polynomials in every characteristic, including after adding one to the other. Hence the resultant assertion.

Over characteristic zero all $P_i$ are squarefree since their formal derivatives reduce to one modulo two. At a common center both unreduced polynomials $P_{m+k}$ and $P_m$ have the same first derivative, so the sum divided by $P_{g-1}$ takes value two. A root of the sum has equal iterates one step later, and if periodic from zero its two equal-phase precursors must coincide and therefore vanish. Consequently all remaining roots are strictly preperiodic. They are simple by [collision transversality](CollisionRoots.md) applied to $P_{m+k+1}-P_{m+1}$. This proves the root claims.

For a fixed finite orbit outside the centers, the assertion about $q(b)$ is immediate by equality of the two marks. At centers use (3) if necessary. The harmonic mean of the logarithm vanishes because the logarithmic potential of $\mu_M$ is zero on $M$ and all the roots lie there.

## 2. Signed convergence

Write $G$ for the parameter Green function and use $d\sigma=dA/\pi$ on a fixed centered disk of radius greater than two. Let
$$
       u_{m,k}=\log|q_{m,k}|,\quad T=(\log 2)\mathbf1_M,\qquad
       S_j=c\prod_{l=0}^{j-1}P_l,\qquad L=\frac1p\log|\lambda|
$$
on attracting components of period $p$ and multiplier $\lambda$. Set $L=0$ elsewhere. Products telescope exactly,
$$
 \sum_{m<N}u_{m,k}
   =\log|P_{N+k}-P_N|-\log|P_k-c|-\log|S_{N+k}|+\log|S_k| .             \tag{4}
$$
Center each logarithm by subtracting its degree times $G$. This leaves (4) unchanged.

Here and below we use the uniform estimates of [CollisionRoots §§1 and 6](CollisionRoots.md#6-uniform-integrability) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Dividing the first centered term by $N$ gives $L$ in $L^1$. On attracting components the two marks approach the same phase and the linearization gives the limit for almost every parameter. Off $M$ it is zero. The centered $L^2$ bound is $O(N+k)$ before division. The second centered term divided by $N$ gives zero by the same estimate and pointwise convergence, since $c$ itself is not on the limiting cycle almost everywhere. Finally,
$$
           (\log|S_j|-2^j G)/j\longrightarrow L-T
                           \quad\text{in }L^1 .
$$
As $(N+k)/N$ is bounded, subtraction in (4) proves $N^{-1}\sum_{m<N} u_{m,k}\to T$ in $L^1$.

## 3. Putting absolute values inside the mean

On $M$ the individual $u_{m,k}$ tend to $\log 2$ almost everywhere when $N,m\to\infty$ with $m<N$. Off $M$ they tend to zero. This by itself does not justify averaging their integrals. Use
$$
             u_{m,k}^+\le \log 3+\log^-|P_{m+k}| .                       \tag{5}
$$
Indeed if $|P_m|>2$ the orbit grows thereafter, including for $|c|>2$. Otherwise the triangle inequality suffices.

On $M$ the average of $\log^-|P_{m+k}|$ over $m<N$ is bounded in $L^2$, by subtracting the signed logs of the product $S_{N+k}/S_k$ from the positive logs bounded by $\log 2$ per term. On each attracting component away from centers and finite critical orbits the limiting cycle avoids zero. Therefore the time average of $|u_{m,k}^+-T|$ goes to zero almost everywhere on $M$, and hence in $L^1$ by (5). Off $M$, the sum of the negative logs of the $P_i$ up through time $N+k$ is $O(N+k+1)$ uniformly by [the cubic bound](Cubic.md) up to the first exit past two, as in CollisionRoots §6. The time average there tends to zero by dominated convergence.

It follows from (4) that the mean of the integrals of $u_{m,k}^-$ tends to zero as well. Thus
$$
           \frac1N\sum_{m<N}\|u_{m,k}-T\|_{L^1}\longrightarrow0.         \tag{6}
$$
Circular integration gives $\int u_{m,k}\,d\sigma=(J(A_{m,k})-J(B_{m,k}))/2$, proving (2). The block statement follows by applying the result at $2N$ with the same $k$.

## 4. A test with extra factors

The following construction preserves the unit resultant, integral monicity, location of every root at a finite critical orbit, squarefreeness of the center denominator, values at zero, arbitrarily many leading Laurent coefficients at infinity, and eventual equality to two at every fixed finite critical orbit. Yet the difference of the root sums can go to $-\infty$. The new numerator has repeated centers. Thus this test leaves open the effect of requiring *only* strictly preperiodic roots in a squarefree numerator.

Take individual pairs in (2) with $m\to\infty$ and converging differences, for instance medians of the later blocks. Fix one such pair, suppress its indices and choose a prime $p>m+k+2$. Put $i=p-1$ and let $h$ run through multiples of $(2p)!$. Set
$$
 \begin{aligned}
 X&=\prod_{t=i}^{i+h-1}\frac{P_{t+p}+P_t}{P_{t+1}+P_t}
     =\frac{\Phi_p(c,P_{i+h})}{\Phi_p(c,P_i)},\\
 Y&=\prod_{t=i}^{i+h-1}\frac{P_{t+p}}{P_{t+1}}
     =\prod_{j=p}^{2p-2}\frac{P_{j+h}}{P_j},\qquad
 \Phi_p(c,z)=\frac{f_c^p(z)-z}{f_c(z)-z}.
 \end{aligned}                                                        \tag{7}
$$
The factors in the first product are $D_{1,p}(c,P_t)$ in [CycleTest](CycleTest.md). Equivalently, $f_c^p(z)+z$ is divisible by $f_c(z)+z$, since the latter relation makes $-z$ fixed. The last product is polynomial by (3). Both $X,Y$ are monic integer polynomials of equal degree. Their roots have finite critical orbit. At infinity $X/Y=1+O(c^{-2^i})$ by the two left-hand products. Choose $p$ arbitrarily large to postpone this change as far as desired.

In every characteristic the roots of $Y$ are centers of periods greater than $p$, since the orders at periods at most $p$ agree between $P_{j+h}$ and $P_j$ by (3). In characteristic zero $Y$ is squarefree since those remaining periods cannot divide two distinct numbers $j+h+1$ in this range. No center of period greater than $p$ can be a root of any $P_{t+p}+P_t$ in any characteristic, since its next two marks would coincide at gap $p$. The same argument applies to $A$ at gap $k$.

At a center of period $r<p$, the point $P_i$ has exact period $r$ and $P_{i+h}=P_i$. For $r>1$, $\Phi_p(c,P_i)$ is nonzero. For $r=1$ the center is zero and $\Phi_p(0,0)=1$. Thus $X=1$ at every root of $B$ in every characteristic. This also proves $X(0)=1$, while (3) gives $Y(0)=1$. In particular $AX,BY$ are coprime after reduction at every prime and have resultant of absolute value one.

At any fixed complex parameter of finite critical orbit, eventually $P_{i+h}=P_i$ on a cycle of period less than $p$ and $Y=1$ by (3) or periodicity. Again $X=1$. In the case of a fixed point $z$ use $\Phi_p(c,z)=\sum_{j=0}^{p-1}(2z)^j$, which can vanish for at most one prime $p$.

Finally for fixed $p$ and $h\to\infty$ along the prescribed multiples,
$$
   \frac{J(X)-J(Y)}{2h}\longrightarrow
       I_p=\int_{\mathcal H_p}\frac{\log|\lambda|}{p}\,d\sigma<0 .        \tag{8}
$$
Indeed the centered contribution of $X$ follows by [the fixed-gap calculation](CycleTest.md#6-the-exact-terms-in-the-root-sum). In $Y$ each of the two blocks on the left of (7) has the same centered limit by the $S_j$ calculation. There are period-$p$ components since $P_{p-1}$ has $2^{p-1}$ distinct roots and only zero has lower period. Choose $h$ large enough at each step to make $J(AX)-J(BY)$ as negative as desired. Centers of period $p$ occur repeatedly in $X$ at the times $p\mid t+1$.

This example isolates a loss in replacing the integral by point tests even when retaining some arithmetic restrictions. It gives no different value for (2). A finite evaluation of (2) is still missing.

[Exact finite checks](check_unit_pair.py) test the resultant, the divisibility and the change of factors. The convergence statements are informal.
