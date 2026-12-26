# Measuring the area with two integer parameters

This is an informal argument for the endpoint value. It gives a linear growth law for a difference of two sums of squared root moduli. It does not determine the slope in closed form.

Write $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$. Use the following polynomials and their root moments, with multiplicities.
$$
 B_0(v,c)=1,\qquad B_{N+1}(v,c)=P_N(c)B_N(v,c)+v^{N+1},
 \qquad Z_N(v)=\sum_{B_N(v,c)=0}|c|^2.
$$
For fixed $v$ the polynomial in $c$ is monic of degree $2^N-1$. The recurrence gives $B_N(1,c)=P_N(c)/c$ and $B_N(1/2,c)=P_N'(c)/2^N$. In particular $Z_N(1)$ counts the critical orbit centers whose periods divide $N+1$, with the zero center immaterial.

For **every fixed integer $R\ge 2^{40}$**,
$$
 \boxed{\qquad a=\lim_{N\to\infty}
       \frac{Z_N(R)-Z_N(1)}{2N\log R}.\qquad} \tag{1}
$$
The large cutoff is only for convenient estimates. The numerator is an algebraic integer. In contrast with the [residue sum](CenterResidues.md), the quantities being subtracted have exponentially many terms without decaying weights. The cancellation in (1) has to be justified. The zeros used at $R$ all lie outside $M$. A [separate argument](FixedTargetMoments.md) uses two orbit times to remove the division by $N$ and to reduce to one target.

## Root counts and the multiplier distribution

Put $d_j=2^j\prod_{i<j} P_i(c)$, and $S_N(t,c)=\sum_{j=0}^N t^j/d_j$. Then
$$
 B_N(v,c)=2^{-N}d_N(c)\,S_N(2v,c).
$$
Before fixing the two integer inputs, consider the zeros in the *other* variable. Let $k_N(r,c)$ count the zeros of $B_N(t/2,c)$ in $|t|<r$. For every fixed $r>0$ there is a limit
$$
 \lim_{N\to\infty}\frac1N\int k_N(r,c)\,dm(c)=
 \begin{cases}
 \displaystyle\sum_{n\ge1}E_n r^{2n},&0<r\le1,\\
 a,&1\le r<\infty,
 \end{cases}
 \tag{2}
$$
with $E_n$ as in the [residue calculation](CenterResidues.md). In particular the whole positive series is recovered on one side of a threshold, and the value stays constant on the other side.

Indeed the degree in $t$ is $N$. The support of $k_N(r,\cdot)$ lies in a disk depending only on $r$. For $|c|>\max(3,2r)$, all $|P_i(c)|\ge|c|$ and the nonconstant terms of $S_N$ have sum of moduli less than 1 on the closed disk. At every escaping $c$ the partial sums converge locally uniformly to an entire function of $t$ with value 1 at 0. By choosing a slightly larger circle free of zeros the count is bounded independently of $N$.

In a period $p$ attracting component let $\alpha$ be the multiplier, omitting the center. We have
$$
 \lim_{j\to\infty}|d_j|^{1/j}=|\alpha|^{1/p}=:\rho
$$
because the critical orbit converges to the attracting cycle and one full block of factors converges in modulus to $|\alpha|$. If $r<\rho$ the preceding bounded-count argument applies. If $r>\rho$, use the reversed polynomial $d_N u^N S_N(1/u,c)$. Its constant term is 1. For any $\rho<\rho'<r$, the products $|d_N/d_{N-j}|$ are bounded by $C(c,\rho')(\rho')^j$ for $0\le j\le N$, by grouping into full blocks after a fixed starting time. Hence these reversed polynomials are uniformly bounded on a disk strictly larger than $|u|\le1/r$. Jensen's formula bounds the number of zeros there in $|u|\le1/r$ independently of $N$. Thus $k_N(r,c)/N\to1$ in this case.

The circle $|\alpha|=r^p$ has null preimage in each component, and the [exceptional set is null](swarm/exceptional/ZeroExceptional.lean). Dominated convergence and the Taylor area formula on each multiplier disk of radius $\min(1,r^p)$ give (2).

## Passing from a circle average to individual values

For $0<v_1<v_2$, Jensen in $t$ and then integration over $c$ give
$$
 \frac1{2N}\int_0^{2\pi}
 \left[Z_N(v_2e^{i\theta})-Z_N(v_1e^{i\theta})\right]\frac{d\theta}{2\pi}
 =\int_{2v_1}^{2v_2}\frac1N\int k_N(r,c)\,dm(c)\,\frac{dr}r .
 \tag{3}
$$
In fact all the roots in $c$ here stay in a common disk by the same domination estimate. For any disk centered at zero and large enough to enclose the roots, the identity
$$
 \int_{|c|<D}\log|c-b|\,dm(c)=
 \frac12|b|^2+D^2\log D-\frac12D^2,\qquad |b|\le D,
$$
applies to each linear factor. This also justifies changing integration order since the absolute logarithms have uniformly bounded integral on that disk. Outside the disk the Jensen difference is zero. Subtracting cancels the degree terms.

For $v_2>v_1\ge1/2$ the limit of (3) is $a\log(v_2/v_1)$. The desired statement (1) uses no angular average. We now prove it at the two individual inputs. In particular, agreement of the circular means alone would be insufficient.

## A bound at the centers

On any fixed disk we have
$$
 \frac1N\int\log^-|P_N|\,dm\longrightarrow0,\qquad
 \log^- x=\max(0,-\log x).
 \tag{4}
$$
Pointwise convergence holds almost everywhere. An orbit escaping to infinity or approaching an attracting cycle other than a critical cycle stays away from zero eventually. Use exceptional nullity.

For uniform integrability suppose $|P_N(c)|<s=e^{-u}\le16^{-N-2}$ with $N\ge1$. The orbit through this time stays in the closed disk of radius 2 by the escape criterion. Starting at any $|z|\le2s$, the first image differs from $c$ by at most $4s^2$. The next $N$ steps each magnify the error by at most 5 while the error is at most 1, which is ensured by $4s^2 5^N<s$. Thus $f_c^{N+1}$ maps this disk strictly inside itself with derivative bounded by $4s\,6^N<1$. There is an attracting fixed point whose underlying period $p$ divides $N+1$. Its multiplier for the first return satisfies
$$
 |\alpha|^{(N+1)/p}\le4s\,6^N,\qquad
 |\alpha|\le(4s\,6^N)^{1/(N+1)}.
$$
Restricting a multiplier disk to radius $r\le1$ retains at most $r^2$ times its area in the parameter by the positive Taylor area formula. Summation bounds $m\{|P_N|<e^{-u}\}$ by $a(4e^{-u}6^N)^{2/(N+1)}$. With $u=Ny$ this is at most $Ce^{-y}$ for all sufficiently large $y$, uniformly in $N$. This proves (4).

## The exterior rings

Let $\Phi$ be the normalized exterior conformal map, $\Psi$ its inverse and $G=\log|\Phi|$ extended by zero on $M$. We use
$$
 |P_i(\Psi(w))-w^{2^i}|\le3,\qquad |w|>1.
 \tag{5}
$$
Indeed $\Phi(c)^{2^i}=P_i(c)+O(1)$ at infinity. The product correction to $P_i$ there is $\prod_{k\ge i}(1+c/P_k^2)^{2^{i-k-1}}$ using powers near 1. Thus the difference in (5) is bounded at infinity. Its upper limiting modulus at the unit circle is at most 3 since every cluster value of $\Psi$ there lies in $M$. Apply the maximum principle.

Put $K=\frac32\log R$, $h_j=K2^{-j}$. In $h_{j+1}<G\le h_j$ with $0\le j<N$ normalize by the term of index $j$, writing
$$
 A_{j,N}=B_N(R,c)\Big/\Big(R^j\prod_{i=j}^{N-1}P_i\Big).
$$
Moving from this term to earlier ones multiplies successively by $P_i/R$ for $i<j$. Moving to later ones multiplies by $R/P_i$ for $i\ge j$. On the enlarged ring $2/5<G/h_j<6/5$ we have
* $|P_i|/R\le(R^{9/10}+3)/R<1/8$ for $i<j$,
* $R/|P_i|\le R/(R^{6/5}-3)<1/8$ for $i>j$,
* $R/|P_j|\le R/(R^{3/5}-3)$ and this ratio is less than $1/8$ on $G=h_j$.

Thus $|A_{j,N}|\le C_R$ on the enlarged ring and $|A_{j,N}|\ge1/2$ on $G=h_j$. We claim
$$
 \int_{h_{j+1}<G\le h_j}|\log|A_{j,N}||\,dm
 \le C_R\,m\{h_{j+1}<G\le h_j\}.
 \tag{6}
$$
For $h_j\le1$ partition a full turn into equal angular intervals of lengths between $h_j/2$ and $h_j$. With $\theta_0$ the midpoint of each interval use $c=\Psi(\exp(i\theta_0+h_j z))$, univalent on $2/5<\Re z<6/5$, $|\Im z|<1$. The normalized functions in this rectangle are uniformly bounded and have modulus at least $1/2$ at 1. Their absolute log moduli have bounded integrals on $1/2\le\Re z\le1$, $|\Im z|\le1/2$. Otherwise Montel would give a subsequence converging locally uniformly to a function that is not identically zero. Log moduli then converge in local $L^1$, as seen by factoring off each finite cluster of zeros near a zero of the limit. Koebe distortion bounds the ratio of the largest and smallest area Jacobians on this fixed compact rectangle. The normalized integration boxes have area bounded below, giving (6) on summing. For the finitely many larger $h_j$ use the same normal-family argument directly on each fixed enlarged ring.

By (5), $\log|\prod_{i=j}^{N-1} P_i|=(2^N-2^j)G+O_R(1)$ on the original ring. Indeed the relative errors are bounded by $3\exp(-2^i h_{j+1})$, summable uniformly from $i=j$. Also $\log|P_N|=2^NG+O_R(1)$ and $|\log|c||$ is bounded since $0$ is interior to $M$. Consequently
$$
 \log |B_N(R,c)/B_N(1,c)|=j\log R+\log |A_{j,N}|+O_R(1).
 \tag{7}
$$

We can count the roots in each ring exactly. On $G=h_j$ the term $M_{j,N}=R^j\prod_{i=j}^{N-1}P_i$ strictly dominates the combined remainder, including for $j=N$ with empty product. This is a Jordan contour and all zeros of the dominant polynomial lie in $M$. Rouché gives $2^N-2^j$ zeros inside. Thus the $j$-th ring contains exactly $2^j$ zeros counted with multiplicity.

## What the slope measures

In $G\le h_N$, including $M$, the final term $R^N$ dominates since $|P_i|/R\le(R^{3/4}+3)/R<1/8$ for $i<N$. This proves the location assertion in (1). There
$$
 \log |B_N(R,c)/B_N(1,c)|=N\log R-\log|P_N(c)|+\log|c|+O_R(1).
$$
Here $\log^+|P_N|$ is bounded by (5) and $\log^-|P_N|$ has integral $o(N)$ by (4). For $G>h_0$ the first term dominates since all $R/|P_i|<1/8$. On that region inside a fixed disk the log ratio is bounded uniformly in $N$ by the same summable relative error argument.

Integrate over a disk containing $\{G\le K\}$ and all roots under comparison. By (6), (7) and the preceding estimates,
$$
 \frac{Z_N(R)-Z_N(1)}{2}
 =(\log R)\sum_{j=1}^N m\{G\le h_j\}+o(N).
 \tag{8}
$$
The step function equal to $j$ on the $j$-th ring, to $N$ inside and to 0 outside is $\sum_{j=1}^N\mathbf1_{G\le h_j}$. Its integral divided by $N$ tends to $a$ by continuity from above and Cesàro convergence. This proves (1). In fact the log ratio divided by $N\log R$ tends to $\mathbf1_M$ in local $L^1$.

For a bounded-error variant use $2R$ and $R$ on the **same** rings. All geometric ratio estimates needed above continue to hold with $2R$ in place of the input. The inner $P_N$ term disappears on subtraction, giving
$$
 \frac{Z_N(2R)-Z_N(R)}{2\log 2}
 =\sum_{j=1}^N m\{G\le h_j\}+O_R(1).
 \tag{9}
$$
This holds without exceptional nullity. The bounded error is relative to the sum of outer areas. No bounded error relative to $Na$ has been proved.
