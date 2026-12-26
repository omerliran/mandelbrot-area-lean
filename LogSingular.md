# The parameter set as an exact singular value limit

Informal mathematics, 26 December 2026. The input is the quadratic recurrence
$P_0(x)=x$, $P_{k+1}(x)=P_k(x)^2+x$. Write $dm=dA/\pi$, $a=m(M)$, and let $h=G_M$ be the Green function extended by zero on $M$. All matrix coefficients below are rational before inserting the variable $z$. Write $u=h/\ln 2$ for the escape rate in base two.

## The result

Choose weights
$$
 b_{2j}=16\cdot 2^j,\qquad b_{2j+1}=24\cdot 2^j,\qquad
 w_k=2^{b_k},\qquad B_k=\prod_{i<k}w_i,\qquad g_k=\log_2(B_k/w_k).
$$
Use the basis $q_i=\prod_{j\in I(i)}(P_j/w_j)$, where $I(i)$ is the set of one bits of $i$ and $q_0=1$. Each $q_i$ has degree $i$. Let $A$ be multiplication by $x$ on coefficient vectors in this basis. The rectangular matrix $R_n(z)$ consists of the first $2^n-1$ columns of $A-zI$ and the first $2^n$ rows. No entries of those columns are lost. Every singular value is positive, by injectivity on polynomials.

Put
$$
 T_n(z)=\sum_{\sigma\text{ singular value of }R_n(z)}
             (\log_2 \sigma)^2,
 \qquad L(u)=\sup_{k\ge0}(\log_2 B_k-2^ku).
$$
Here $L(0)=+\infty$. Uniformly on $|z|\le4$, for $n\ge2$,
$$
 \boxed{\displaystyle T_{n+1}(z)-2T_n(z)
      =\big(\max(0,\min(g_n,L(u)))\big)^2+O(1+g_n).}           \tag{1}
$$
The increment is nonnegative if one uses the squared negative logarithms alone. The same estimate holds in that case. In particular,
$$
 \boxed{\displaystyle \frac{T_{n+1}-2T_n}{g_n^2}\longrightarrow\mathbf1_M,
       \qquad
       \frac{T_n}{272\,n\,2^n}\longrightarrow\mathbf1_M.}       \tag{2}
$$
Both limits hold pointwise and in every finite $L^p$ on this disk, including with any mass on the boundary counted in full. Integration gives $a$. The same construction realizes the whole closed set as the point spectrum of $A^*$, with simple eigenspaces. A sharp norm estimate off the set is
$$
                       \|(A-zI)^{-1}\|\asymp 2^{L(u)}
                   \qquad (|z|\le4,\ z\notin M).                 \tag{3}
$$

The proof identifies the part of the second logarithmic moment which could conceivably yield a new evaluation. Its entire leading term already occurs in a **first** logarithmic moment. The end of this note quantifies what information is still needed.

## The multiplication matrix

For $k=\nu_2(i+1)$, substitution of $P_j^2=P_{j+1}-x$ through the initial run of ones gives
$$
 A e_i=\alpha_k e_{i+1}-\sum_{r=1}^{k}\frac{w_0}{B_r}\,e_{i+2-2^r},
 \qquad \alpha_k=w_k/B_k=2^{-g_k}.                              \tag{4}
$$
Indeed the first reduction replaces the lowest $P_0^2$ by $P_1-x$. The error after $r$ reductions is $-x$ times the product with the low $r$ bits removed. Those bits now vanish, so inserting just bit zero gives the displayed coefficient. This binary factorization is related to [sparse companions of Mandelbrot polynomials](https://research.lawrences.info/posters/eccad2012_poster_Piers_Lawrence.pdf). We use a rectangular restriction and rapidly varying weights.

One has
$$
 g_{2j}=24\cdot2^j-40,\qquad g_{2j+1}=32\cdot2^j-40.            \tag{5}
$$
Every fixed $r$ correction in (4) is a constant times a partial isometry. The sum of absolute coefficients converges, and the forward part is a bounded weighted shift. Thus $A$ extends to $\ell^2(\mathbb N_0)$.

For later use we need a bound a little more precise than $\|P_k(A)\|=O(w_k)$:
$$
                  \|P_k(A)\|\le w_k(1+\delta_k),
                  \qquad \sum_k\delta_k<\infty .                \tag{6}
$$
To see it, multiply a basis polynomial by $P_k$. If $r$ consecutive ones begin at bit $k$, the forward coefficient is $w_{k+r}/\prod_{k\le j<k+r}w_j$. The displacement is $2^k$ for every column. For $r=0$ the coefficient is $w_k$. For $r=1$ it is at most $\sqrt{w_k}$ since $b_{k+1}\le3b_k/2$, and further steps only decrease it by (5). The error at step $l\ge1$ is $-A$ applied to the basis vector with the $l$ bits from $k$ removed, with scalar factor $1/\prod_{k\le j<k+l}w_j$. On its domain each such removal is injective. Summing the resulting operator bounds proves (6).

For $z\in M$, $|P_k(z)|\le 2$ gives
$$
 \sum_{i\ge0}|q_i(z)|^2=\prod_{k\ge0}(1+|P_k(z)|^2/w_k^2)<\infty.
$$
Evaluation is a bounded functional, giving an eigenvector of $A^*$ with eigenvalue $\overline z$. Each eigenspace has dimension at most one by (4), since the coordinates are determined by coordinate zero. Conversely, if $z\notin M$, then $|P_k(z)|> \|P_k(A)\|$ for all large $k$ by (6) and escape. The difference of these polynomial values factors through $zI-A$, with commuting factors, so $zI-A$ is invertible. Conjugation preserves $M$.

## Two estimates for division by $x-z$

Recall the [exterior estimate](FixedTargetMoments.md#outside-the-mandelbrot-set)
$$
 |P_k(z)-\Phi(z)^{2^k}|\le3 \quad(z\notin M),\qquad
 |P_k(z)|\le 4\,2^{2^ku}\quad\text{everywhere}.
$$
Set $t_k=b_k/2^k$, so successive ratios alternate between $3/4$ and $2/3$. For $u>0$ let $m$ be the first index with $u\ge t_m$. Then $L(u)=\log_2 B_m-2^m u$ by comparing adjacent entries of the supremum. Equality of neighboring entries causes no difficulty.

First, the resolvent estimate (3). Put $p_i=P_i(z)$ and $M_i=\max(w_i,2^{2^iu})$. Up to $i=m$,
$$
           \prod_{i=0}^m \frac{\|P_i(A)\|+|p_i|}{M_i}\le C.   \tag{7}
$$
The factor at $m$ and the preceding factor are bounded absolutely. For $i\le m-2$, $u<t_{m-1}\le3t_i/4$ gives $|p_i|/w_i\le4w_i^{-1/4}$. These bounds and (6) give the product bound, also for any subproduct.

The divided differences $D_i(x,z)=(P_i(x)-p_i)/(x-z)$ satisfy
$$
                 D_0=1,\qquad D_{i+1}=(P_i+p_i)D_i+1.
$$
Hence (7) gives $\|D_{m+1}(A,z)\|\le C\prod_{i\le m}M_i$, since omitting the first $j$ factors saves at least $B_j$. At $m+1$, $2^{m+1}u\ge2b_m\ge4b_{m+1}/3$, so (6) gives
$\|(P_{m+1}(A)-p_{m+1}I)^{-1}\|\le C\,2^{-2^{m+1}u}$ for all sufficiently large $m$. Bounded $m$ is handled by the continuous resolvent on a compact subset of the exterior. Multiplication gives the upper bound in (3).

For the lower bound, $m\ge1$ since $|\Phi(z)|\le7$ here by the estimate at $k=0$. Take the evaluation row $(q_i(z))_{i<2^m}$ padded by zeros. Multiplying it by $A-zI$ leaves $-p_m/B_m$ in column $2^m-1$. Beyond this column the only nonzero contributions are $-z/B_r$ in columns $2^r-1$, $r>m$, by (4). The row has norm at least one, and its residual norm is at most $C\,2^{2^m u}/B_m$. This proves (3).

Second, for all $n\ge2$ and $|z|\le4$ we have
$$
    \log_2(1/\sigma_{\min}(R_{n+1}(z)))\le
                   \min(g_n,L(u))+O(1).                       \tag{8}
$$
If $u\ge t_n$, use (3) on the restricted matrix, since in that range $L(u)\le g_n$. For $u\le t_n$ the right side is $g_n+O(1)$. We give a bounded left inverse on the polynomial space by $Q\mapsto (Q(x)-Q(z))/(x-z)$. Put $r_i=|p_i|/w_i$. We have $\prod_{i\le n}(1+r_i)\le C$ as in (7), and for $k\le n$,
$$
                    \|D_k(A,z)\|\le C B_k.
$$
For this bound use (6), the product estimate for the $r_i$, and the divided difference recursion.

Telescope $q_j(x)-q_j(z)$ in increasing order of the bits, replacing each lower bit by its value at $z$. The term divided at bit $k$ first erases the low bits through $k$ on columns with bit $k$ set. A fixed lower bit pattern gives a partial isometry with scalar modulus $\prod_{i<k,\ i\in I(j)}r_i$. Summing these scalars costs at most $C$. Then apply $D_k(A,z)/w_k$ to the remaining high-bit basis vector. The norm of the left inverse is therefore at most $C\sum_{k\le n}B_k/w_k\le C' 2^{g_n}$ by (5). This proves (8).

## The individual groups

Order the singular values of $R_n$ from largest to smallest. For $d=2^n$ put $N_k=d-d/2^k$, so $N_0=0$, $N_n=d-1$. Then each group satisfies
$
  \log_2\sigma_i=-\min(g_k,L(u))+O(1)\qquad
     (N_k<i\le N_{k+1},\ 0\le k<n),
$
with a uniform absolute constant. For the lower bound retain copies of $R_{k+1}$ on the aligned blocks of length $2^{k+1}$, deleting the column at the end of each block when present. Their domains together have dimension $N_{k+1}$. Formula (8) and the min-max principle apply. The first two levels omitted in (8) have uniformly bounded left inverses by compactness and full column rank.

For the upper bound let $l=\min(k,m)$ with $m=\infty$ on $M$. In the domain take the vectors represented by
$
               q_{s2^l}(x) D_l(x,z)/B_l,\qquad 0\le s<d/2^l-1 .
$
Their coefficient supports are disjoint because the low $l$ bits contain the expansion of $D_l/B_l$ and the higher bits come from $s$. Their norms are at least one by the leading coefficient. Multiplication by $x-z$ sends them to $(P_l(A)-p_l I)e_{s2^l}/B_l$. On this subspace the operator norm is thus bounded by
$(\|P_l(A)\|+|p_l|)/B_l\le C 2^{-\min(g_k,L(u))}$. There are at least $d/2^k-1$ such vectors. This proves the upper bound by min-max.

## The exact determinant and the change in one step

Write $\Delta_n=\tfrac12\log_2\det(R_n^*R_n)$. The vector of signed maximal minors is proportional to the evaluation row, because it annihilates all columns. Its first entry in absolute value is the product of the subdiagonal coefficients $\prod_{j=0}^{2^n-2}\alpha_{\nu_2(j+1)}=B_n$, either by telescoping leading coefficients or by (4). Cauchy-Binet now gives
$$
 \det(R_n^*R_n)=B_n^2\sum_{i<2^n}|q_i(z)|^2
              =\prod_{k<n}(w_k^2+|P_k(z)|^2).                  \tag{9}
$$
Thus
$$
 \Delta_n=\sum_{k<n}\max(b_k,2^ku)+O(1)                         \tag{10}
$$
uniformly on the disk. For $u=0$ this follows from summability of $w_k^{-2}$. When $u>0$, use the estimates for $k<m$ in (7). For $k>m$ we have $2^ku\ge 4b_k/3$ and $||p_k|-2^{2^ku}|\le3$, so the errors are again absolutely summable with bounded sum. The possible transition term at $m$ costs $O(1)$.

It follows that
$$
               2\Delta_n-\Delta_{n+1}
                   =\min(g_n,L(u))+O(1).                     \tag{11}
$$
Indeed for $u\le t_n$ all entries through $n$ use $b_k$. Otherwise the geometric sum from $m$ through $n-1$ minus $2^nu$ leaves $-2^mu$.

There is also an exact relation among the singular values. In $R_{n+1}$ all but the middle column form $R_n\oplus R_n$. The high bit supplies an unchanged common factor $P_n/w_n$ in the second block. Consequently $R_{n+1}R_{n+1}^*$ is the direct sum of two copies of $R_nR_n^*$ plus a positive rank-one matrix. For any threshold $s>0$ the number of positive singular values below $s$ increases by either zero or one relative to the two copies. Indeed one zero disappears and the eigenvalues interlace. For the counts above a threshold the increase is also zero or one, away from equality.

Let $J_n(y)$ be the difference of the counts below $2^{-y}$ for $y\ge0$. The change in the sum of positive logarithms is bounded by $\log_2^+(\|A\|+4)$ by interlacing. The change of the squared positive logarithms is likewise bounded. Equations (8) and (11) therefore give, with $H=\max(0,\min(g_n,L(u)))$,
$$
 0\le J_n\le 1,\qquad
 \int_0^\infty J_n(y)\,dy=H+O(1),\qquad J_n(y)=0\quad(y>H+C).
$$
In particular $\int_0^\infty|J_n-\mathbf1_{[0,H]}|\,dy=O(1)$. Multiplying by $2y$ and integrating gives (1), by the layer representation of the squared negative logarithm. This also proves the first limit of (2), boundedly everywhere.

For the second limit, telescope $(T_{k+1}-2T_k)/2^{k+1}$ to $T_n/2^n$. By (5), $g_k^2/2^{k+1}$ tends to $288$ on even $k$ and $256$ on odd $k$. Their average is $272$. The first limit and Cesàro summation give the second, with uniform boundedness and hence the claimed $L^p$ convergence.

## What a scalar evaluation would have to use

The entire change in (1), through its leading order, is given by the clipped function $L(u)$ in (11). For example on $M$ the difference $T_{n+1}-2T_n$ is $g_n^2+O(g_n)$ with an absolute error constant. At every exterior point it stays bounded as $n$ grows. The uniform estimate was needed to justify integration of the transition without assuming any bound on the area of a narrow exterior collar.

There is an exact description of the remaining scalar in terms of the exterior area function. Write
$$
 \mathcal A(t)=m\{u\le t\},\qquad
 v(y)=\sup_{k\ge0}\frac{\log_2 B_k-y}{2^k}.
$$
For positive $y$ the supremum is positive and attained, $L(u)\ge y$ precisely for $u\le v(y)$, and $v(y)\asymp(1+y)^{-1}$ by the two geometric subsequences in (5). Up to the contribution of bounded $y$, the sublevels in this formula are contained in $|z|\le4$. Thus (1) gives
$$
 \int_{|z|\le4}\frac{T_{n+1}-2T_n}{g_n^2}\,dm
    =\frac{1}{g_n^2}\int_0^{g_n} 2y\,\mathcal A(v(y))\,dy+O(g_n^{-1}).       \tag{12}
$$
For the bounded range of $y$ the sublevels have uniformly bounded area since $v(0)<\infty$. The weights on the right are nonnegative and have integral one. The exterior map $\Psi(w)=w+b_0^{\rm ext}+\sum_{j\ge1}b_j^{\rm ext} w^{-j}$ gives the [area expansion](AtOne.md)
$$
 \mathcal A(t)=2^{2t}-\sum_{j\ge1}j|b_j^{\rm ext}|^2\,2^{-2jt}\quad(t>0).
$$
Every fixed square enters the limit in (12) with its original coefficient. The same proof of (1) applies to a fixed power $p\ge1$ of the negative logarithm, with main term $H^p$ and error $O_p((1+H)^{p-1})$. Switching between those powers therefore gives no independent evaluation. An evaluation by an identity for the rational matrices **before** passage to the Green function would still be of interest. No finite value for $a$ is claimed.
