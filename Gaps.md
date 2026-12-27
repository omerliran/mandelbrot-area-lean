# A factorial scale for a single dyadic operator

Informal argument, December 27, 2026. We use $P_0(z)=z$, $P_{n+1}(z)=P_n(z)^2+z$, $D=2^n$, and $G$ the parameter escape rate, normalized by $G(z)-\log |z|\to0$ at infinity. Put $dm=dA/\pi$, $a=m(M)$.

The result is a trace limit with a uniform spectral gap on the **whole** Mandelbrot set. The matrix entries and time scales are independent of the exterior coefficients and the area. No boundary regularity assumption is used.

There is a bounded operator $J$, a norm limit of repeated rational matrices, for which
$$
 \mathcal F(T)=\int_{\mathbb C}\tau
    \exp[-T(J-z)^*(J-z)]\,dm(z),\qquad
 \boxed{\displaystyle
   \lim_{n\to\infty} 2^n\mathcal F\left(\frac{(n!)^2}{n^{8/3}}\right)=a .}   \tag{1}
$$
Here $\tau$ is the normalized trace in the repeated-block algebra. On $M$ there is exactly $2^{-n}$ of the trace in the bottom cluster, separated by a growing factor from the rest. We will also compute the transition between adjacent clusters. The plan for a finite value would be to integrate out $z$ first and use the structure of $J$ to evaluate this asymptotic by another method. Formula (1) alone is not such an evaluation.

## 1. Weighted binary products

Let $I_i$ be the positions of the ones in the binary expansion of $i$, starting with bit 0. Define
$$
 Q_i=\prod_{k\in I_i}P_k,\qquad
 w_i=\prod_{k\in I_i}(k+1),\qquad
 p_i=Q_i/w_i,\qquad b_n=(n+1)/n!.
$$
On the quotient by $P_n$ use the basis $p_i$ for $0\le i<D$ and denote multiplication by the variable by $J_n$, acting on columns. For $k=\nu_2(i+1)$,
$$
       J_n e_i=b_k e_{i+1}
            -\sum_{j=1}^k\frac1{j!}e_{i+2-2^j},
              \qquad e_D=0.                                     \tag{2}
$$
This follows by carrying through the low $k$ ones with $P_j^2=P_{j+1}-z$. The term omitted at the end is $P_n/n!$.

Embed each matrix algebra in the next by two identical diagonal blocks. Equivalently repeat each matrix on consecutive blocks on the half-line. Then
$$
             \|J_{n+1}-J_n\|\le b_n+1/(n+1)!,
             \qquad \|J-J_n\|\le (1+O(1/n))b_n                 \tag{3}
$$
for the norm limit $J$. The normalized matrix traces agree under embeddings and extend by continuity to a positive trace $\tau$. Statements about the singular distribution at $J$ can be read as limits of integrals of continuous functions of the singular values, which exist by functional calculus.

## 2. An inverse up to rank one

In the unweighted basis let $S e_i=e_{i+1}$, $e_D=0$, and let $U$ send the end of each aligned dyadic interval of length $2^k$, $k\ge1$, back to its start with coefficient 1, summing all such edges within the block. Thus $U^2=0$. Denote conjugation by $\operatorname{diag}(w_i)$ by a hat, with each entry multiplied by $w_i/w_j$ in position $(i,j)$. We have
$$
  J_n=\widehat S (I-\widehat U),\qquad
  L_n(z)=z(I+\widehat U)-\widehat S=(z-J_n)(I+\widehat U).
$$
The norm of $\widehat U$ is at most $\sum_{k\ge1}1/k!$ by grouping by length. Its extension to the repeated-block algebra exists by the same estimate.

For $P_n(z)\ne0$ let $p$ be the column of $p_i(z)$ and $R$ reversal of the $D$ coordinates. Then
$$
 L_n(z)^{-1}=\frac{n!}{P_n(z)} R p p^{\mathsf T} - H,\qquad
 H_{ij}=\begin{cases}
  (w_i/w_j)\det L_n(z)_{[i+1,j)} &i<j,\\
  0&i\ge j .
 \end{cases}                                                     \tag{4}
$$
The subscript means a principal submatrix. The determinant of an empty matrix is 1.

To check this, first undo the weights. The unweighted pencil is upper Hessenberg with subdiagonal $-1$. Each aligned block of length $2^k$ has determinant $P_k$, by expanding the corner entry added when marrying two half blocks. An arbitrary interval has determinant the product for its maximal aligned dyadic subintervals, since the submatrix is block lower triangular in this partition. Prefixes and suffixes of length $j$ thus have determinant $Q_j$. Expanding along the first row shows that the unweighted pencil applied to the reversed column of the $Q_i$ gives $P_n e_0$. Applied to the unweighted $H$, the same row expansion gives $e_0 (Q_i)_i^{\mathsf T}-I$. Conjugation and $w_{D-1-i}=n!/w_i$ give (4).

## 3. The remainder has a uniform bound

Fix $\gamma<2$ positive. On $G(z)\le\gamma\log(n)/D$ we have, for all large $n$,
$$
                        \|p\|\lesssim_\gamma 1,\qquad
           \|H\|\lesssim_\gamma (n-1)!/n = n!/n^2.                \tag{5}
$$
First $|P_k(z)|\le C e^{2^kG(z)}$ uniformly. This follows from the bounded difference between $\log^+|w^2+z|$ and $2\log^+|w|$ for bounded $z$, by telescoping from level $k$. Thus
$$
      \|p\|^2=\prod_{k<n}\left(1+\frac{|P_k(z)|^2}{(k+1)^2}\right)
                     \lesssim_\gamma 1.
$$
Indeed for $k\le n-\lceil\log_2 n\rceil$ the exponential is bounded, and the remaining $O(\log n)$ terms added to 1 in the factors are $O(n^{\gamma-2})$ each.

Now split the strictly upper triangle by the highest bit $k$ at which $i$ and $j$ differ. On each aligned interval of length $2^{k+1}$ this is the rectangle with row $a$ in the left half and column $b$ in the right half, indexed locally from zero. The determinant in (4) factors into a suffix and a prefix. Exactly,
$$
 H_{ij}=\frac{w_a}{(k+1)w_b} Q_{2^k-1-a}Q_b
           =\frac{k!}{k+1} p_{2^k-1-a}p_b .
$$
At fixed $k$ these rectangles have disjoint row and column supports. Their operator norms are at most $(k!/(k+1))\|p\|^2$. The sum for $0\le k<n$ is dominated by a constant times the last term. This proves (5).

## 4. The gap and exterior exclusion

Write $\sigma_1\le\sigma_2\le\cdots$ for singular values in increasing order. From (4)–(5), on the indicated sublevel,
$$
 \sigma_2(z-J_n)\gtrsim n^2/n!,\qquad
 \sigma_1(z-J_n)\le |P_n(z)|/n!.                                \tag{6}
$$
In fact $(z-J_n)^{-1}=(I+\widehat U)L_n(z)^{-1}$ is within $O(n!/n^2)$ of rank one. The first bound extends to the roots by continuity. The second follows from $p^{\mathsf T}(z-J_n)=(P_n(z)/n!)e_{D-1}^{\mathsf T}$ and $\|p\|\ge1$.

Take $\gamma=23/12$. On $G(z)=\gamma\log(n)/D$, telescoping also gives $|P_n(z)|\gtrsim n^\gamma$, so
$$
          \|(z-J_n)^{-1}\|\lesssim n!/n^\gamma .
$$
This holds throughout $G(z)\ge\gamma\log(n)/D$ by the maximum principle applied to the matrix elements against arbitrary unit vectors, because all roots of $P_n$ lie in $M$. By (3), the same exterior lower bound $\sigma_1\gtrsim n^\gamma/n!$ applies to every $z-J_N$, $N\ge n$, for large $n$.

For every $z$ with $G(z)\le\gamma\log(n)/D$ and $N\ge n$, all but the bottom $2^{N-n}$ singular values are at least $c n^2/n!$ by (3) and (6). For $G(z)\le\log(n)/D$ the bottom $2^{N-n}$ are at most $C n/n!$. This uses the uniform bound for $P_n$ and singular value perturbation against the direct sum of copies of $z-J_n$. Thus on the smaller sublevel the limiting singular distribution gives mass **exactly** $1/D$ to the interval $[0,Cn/n!]$, with no further mass up to $c n^2/n!$. This includes every $z\in M$ and all periodic critical points.

In particular the spectrum of $J$ is exactly $M$. Outside, use the inverse bound for some sufficiently large block and the norm tail. Inside, the upper bound for the least singular value tends to zero, which excludes a bounded inverse.

## 5. The integrated limit and its error

For $T_n=(n!)^2/n^{8/3}$ and
$$
          f_n(z)=2^n\,\tau\exp(-T_n |z-J|^2),\qquad |A|^2=A^*A,
$$
the bounds above give
$$
 \begin{array}{ll}
 f_n\ge 1-O(n^{-2/3}) & G\le\log(n)/D,\\
 f_n\le 1+2^n e^{-c n^{4/3}} & G\le\gamma\log(n)/D,\\
 f_n\le 2^n e^{-c n^{7/6}} & G\ge\gamma\log(n)/D .
 \end{array}                                                     \tag{7}
$$
The last estimate can be integrated on a fixed disk containing the spectrum. For $|z|\ge 2\|J\|+1$ use $f_n\le 2^n e^{-T_n |z|^2/4}$. The sublevels decrease to $M$ for $n$ large, which proves (1).

One can see the exterior contribution without losing it in the first error of (7). Use the polynomial times exponential
$$
                 h(x)=e^{-x}\sum_{j=0}^8 x^j/j!
$$
in place of the exponential, giving $f_n^{[8]}$. The first error is now $O(n^{-6})$, while both exponential estimates hold with altered constants by $0\le h\le1$ and $h(x)\le C e^{-x/2}$ on $x\ge0$. Put $W(s)=m\{0<G\le s\}$. The exterior area theorem gives $W(\gamma s)\lesssim W(s)$ as $s\downarrow0$ for fixed $\gamma>1$ by comparing $e^{2s}-1$ and each $1-e^{-2js}$ separately. The [cusp lower bound](MarkedStability.md#a-real-cusp-supplies-a-lower-bound) gives $W(\log(n)/D)\gtrsim n^{-5}$. Hence
$$
             \int f_n^{[8]}\,dm-a\asymp W(\log(n)/D).
$$

## 6. Resolving the transition

There is more information in the trace than the area alone. For $z\in M$ let $p_\infty(z)=(p_i(z))_{i\ge0}$ and let $V$ denote the norm limit of the repeated $\widehat U$ from (4). Set
$$
    K(z)=\|p_\infty(z)\|\,\|(I+V^{\mathsf T})p_\infty(z)\| .
$$
It is continuous on $M$, real and bounded above and below by positive constants. Indeed
$\|p_\infty\|^2=\prod_{j\ge0}(1+|P_j|^2/(j+1)^2)$ converges uniformly there. Moreover $V^2=0$ and the zeroth coordinate of $p_\infty$ equals one. Then, for every fixed $x>0$,
$$
        \boxed{\displaystyle
        \lim_{n\to\infty}2^n\mathcal F(x/b_n^2)
         = \frac12\int_M (1+\exp(-x/K(z)^2))\,dm(z) .}           \tag{8}
$$
All derivatives in $x$ converge locally uniformly on the positive ray.

To see this, first resolve the two smallest singular values of $z-J_{n+1}$. The least is $O(1/(n+1)!)$ by (6). Uniformly on $M$ the second is
$$
              \sigma_2(z-J_{n+1})= b_n (1/K(z)+o(1)).            \tag{9}
$$

Use (4) at size $2D$. The rectangle $k=n$ of $H$ has just the upper right block $b_n^{-1}R p p^{\mathsf T}$ in size $D$. The rest has norm $O(n!/n^2)=o(1/b_n)$. Multiply on the left by $I+\widehat U$ of size $2D$ to get the inverse of $z-J_{n+1}$. The two rank-one terms have the following properties.

1. The first term in (4) has norm at least $c(n+1)!/|P_{n+1}(z)|$. Its right singular vector is asymptotically supported on the first half and its left singular vector on the second half, since the larger $p$ is $(p,P_n p/(n+1))$ and the off-diagonal block of $\widehat U$ has norm $1/(n+1)!$.
2. The rectangle term after multiplication has norm
$$
     \frac1{b_n}\|p\|\|(I+\widehat U)R p\|
                       =\frac1{b_n}(K(z)+o(1))
$$
with $\widehat U$ on the right of size $D$. This uses $R\widehat U R=\widehat U^{\mathsf T}$. Its right singular vector is supported on the second half and its left singular vector on the first half.

Hence the two right unit vectors and the two left unit vectors each have inner product $o(1)$ within their pair. The matrices with these columns have both singular values $1+o(1)$. Factoring the sum through those two matrices and a diagonal matrix shows that its second largest singular value is $(K(z)+o(1))/b_n$. The remainder is negligible in operator norm at this scale. At a root of $P_{n+1}$ pass by continuity, using the same estimates with $|P_j|\le3$ up to $j=n+1$ on a sufficiently small neighborhood before taking that limit. This proves (9).

In any larger block $J_N$ the perturbation from copies of $J_{n+1}$ is $O(b_{n+1})=o(b_n)$ by (3). The remaining singular values are at least $c n^2/n!$ by comparison with $J_n$. Thus, after multiplication by $2^n$, the two clusters give limiting weights $1/2$ each on $M$, with the rest negligible. The same exterior bounds as in (7) work for $x/b_n^2$ on compact subsets of $\operatorname{Re} x>0$, since $\operatorname{Re}(x/b_n^2)\ge T_n$ there eventually. The shrinking layer outside $M$ has vanishing area and the integrand there remains bounded after multiplication by $2^n$. Integration and Cauchy's formula for derivatives prove (8).

## 7. An entire series after integrating out the parameter

Put $Z(T)=T\mathcal F(T)$. For a balanced word $w$ of length $2k$ in $J,J^*$ let $r(w)$ count the cyclic occurrences of $J^* J$, and write $\tau(w)$ for its trace. Then
$$
 Z(T)=1+\sum_{k\ge2}\frac{T^k}{(2k)!(k-2)!}
 \sum_{w}(-1)^{r(w)}(k-r(w))!(k+r(w)-2)!\,\tau(w).             \tag{10}
$$
The inner sum is over distinct ordered strings including all their distinct rotations. For instance $[T^2]Z=\tau((J^*J-JJ^*)^2)/12$. The series is entire of exponential type.

Indeed set $u=\sqrt T z$ in the integral for real $T>0$. Then
$$
 Z(T)=\int e^{-|u|^2}\tau\exp\big(\sqrt T(\bar u J+u J^*)-TJ^*J\big)\,dm(u).
$$
The exponential expansion is absolutely integrable locally uniformly in the complex square root of $T$, with integrated majorant $2\exp(3|T|\|J\|^2)$ by completing the square in an inequality. Only balanced strings survive averaging. If $j$ adjacent pairs $J^*J$ come from the last term of the exponential, the factor is $(-1)^j(k-j)!/(2k-j)!$. On averaging the starting point over the $2k$ possible cuts of a cyclic word, $\binom{r(w)}j(2k-j)/(2k)$ choices survive, since the marked pairs are disjoint and the cut cannot split them. This averaging preserves the total by cyclicity, including periodic strings. For $k=1$ the terms cancel. For $k\ge2$ the sum of the factors for a string is
$$
 \frac1{2k(k-2)!}\int_0^1 x^k(1-x)^{k-2}(1-1/x)^{r(w)}\,dx
  =\frac{(-1)^{r(w)}(k-r(w))!(k+r(w)-2)!}{(2k)!(k-2)!}.
$$
This proves (10).

## 8. A test of summation by differential equations

The entire function $Z$ is not D-finite, even over $\mathbb C(T)$. If it were, so would be $\mathcal F=Z/T$. After clearing denominators and using $E=T\,d/dT$, we would have
$$
                  \sum_{j=0}^q T^j R_j(E)\mathcal F(T)=0,
                         \qquad R_q\ne0
$$
for polynomials $R_j$. Substitute $T=x/b_n^2$, multiply by $2^n T^{-q}$ and use (8), including derivative convergence. It follows that the entire function on the right of (8) is annihilated by $R_q(x\,d/dx)$. But the coefficient of every $x^k$, $k\ge1$, is nonzero by strict positivity of $K^{-2k}$ and positive area of $M$. This would require $R_q(k)=0$ at every positive integer.

A similar obstruction holds for a linear recurrence in any **fixed** finite collection of positive dilations of $T$, with polynomial coefficients in $T$ and the Euler derivative. The top powers would require $\sum_j d_j^k R_j(k)=0$ for all positive integers, with $d_j>0$ distinct. Dividing out the largest exponential shows that its polynomial tends to zero, and continuing removes every term.

There is no nonzero polynomial differential equation of **order at most two**, even nonlinear, over $\mathbb C(T)$. To see this, write a proposed equation for $\mathcal F$ using $E$ and polynomial coefficients in $T$. Keep the highest power of $T$ and within it the lowest homogeneous degree $d$ in the three jet variables. Substitution of $T=x/b_n^2$, division by that highest power of $T$ and multiplication by $2^{nd}$ make all smaller powers of $T$ negligible because $b_n$ decays faster than exponentially. By (8) we obtain a nonzero homogeneous polynomial relation in $L,EL,E^2L$, with $L$ denoting the right side of (8) and $E=x\,d/dx$.

Now $L\to a/2>0$ on the positive ray, $EL$ is nonzero and exponentially small, and
$$
 \frac{E^2L}{EL}=1-x\frac{\int_M K^{-4}\exp(-x/K^2)\,dm}
                            {\int_M K^{-2}\exp(-x/K^2)\,dm}
$$
has magnitude comparable to $x$. Among monomials of the relation with nonzero coefficients keep those with the fewest derivative factors, then the one with highest power of $E^2L$. All others are negligible relative to that one, a contradiction.

This excludes several ways of summing (10) before taking the limit. It does not decide the arithmetic of the limit in (1).
