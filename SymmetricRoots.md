# Matching the two root lists by symmetric polynomials

Informal proof, 27 December. This concerns the original [collision formula](CollisionRoots.md). It gives a different way of summing it without labeling conjugates. The main issue is the cost of all the other permutations, which can occur at the same order as the sought term. This cost cancels in a difference at a smaller scale than a count of all permutations would give.

Write $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $D=2^m$, and put
$$
  A_{m,k}=P_m-P_{m-k},\qquad B_m=c\prod_{j=0}^{m-1}P_j .
$$
Take $k=o(m)$ eventually divisible by each fixed positive integer, for example $m=k^2+k$, $k=j!$. Choose any fixed $0<\rho<1$, put $l=\lfloor\rho m\rfloor$, and compare
$$
    F=A_{m,k},\qquad H=A_{l,k}\prod_{j=l}^{m-1}P_j .                    \tag{1}
$$
Assume $l>k$. The choice of $H$ subtracts an earlier instance of the same formula, since $F/H=(A_{m,k}/B_m)/(A_{l,k}/B_l)$.

For a real monic polynomial $Q$ of degree $D$ with roots $x_i$ including multiplicities, define
$$
 \begin{aligned}
 J(Q)&=\sum_i |x_i|^2,\\
 Z_Q(t)&=\frac1{D!}\sum_{\sigma\in S_D}
                \exp\left(t\sum_i x_i x_{\sigma(i)}\right).
 \end{aligned}
$$
The two Taylor series $Z_F,Z_H$ have **nonnegative rational coefficients**, and coincide through degree $p-1$, where
$$
                     p=2^l-2^{l-k}.                                  \tag{2}
$$
Yet on the positive real axis, with $s=D/m$,
$$
   \boxed{\quad \frac1D\log\frac{Z_F(su)}{Z_H(su)}
                \longrightarrow 2(1-\rho)(\log 2)\,a\,u .\quad}       \tag{3}
$$
The convergence is uniform on bounded nonnegative real intervals. One can replace both entire functions by their Taylor polynomials through degree $D^2$ there.

Thus (3) uses rational operations followed by one logarithm for rational $u$ at each step with the polynomials. But agreement of arbitrarily long initial segments of the two series does not let us compute the slope by continuing the limiting series from zero. In fact every fixed disk about $u=0$ eventually contains at least $c p/\log D$ **uncancelled** zeros or poles of the ratio in (3). This also holds for the Taylor polynomials.

## 1. What can be read at infinity

For $\alpha=(\alpha_1,\ldots,\alpha_D)$ a nonincreasing list of nonnegative integers, let $m_\alpha$ be the sum of all distinct monomials obtained by permuting its exponents, and let $N_\alpha$ count them. Expansion and averaging over permutations give
$$
 [t^h]Z_Q(t)=\sum_{|\alpha|=h}
       \frac{m_\alpha(x)^2}{N_\alpha\prod_i \alpha_i!}.                 \tag{4}
$$
For integral input these monomial symmetric polynomials are integers. In fact $h![t^h]Z_Q$ has denominator dividing $D!$ by its permutation formula.

For a Laurent expansion at infinity,
$$
   P_j(\Psi(w))=w^{2^j}+O(w^{1-2^j}),
$$
with $\Psi$ the inverse exterior map. In (1) the leading power for both polynomials is $w^D$. The relative error for $F$ begins at order $2^m-2^{m-k}$, and the one for $H$ begins at order $p$. Hence $F/H=1+O(c^{-p})$. The first $p-1$ coefficients after the leading term agree, giving (2) by (4).

## 2. A continuity estimate for Gaussian permanents

For a list $z$ of $D$ complex points put
$$
 G(z)_{ij}=\exp(z_i\bar z_j-|z_i|^2/2-|z_j|^2/2),\qquad
                K(z)=\log\operatorname{per}G(z) .
$$
If $\bar d=D^{-1}\sum_i|z_i-w_i|$, I get the bound
$$
                  |K(z)-K(w)|\le C D\,\bar d^{2/3}
                         \qquad(0\le\bar d\le1).                       \tag{5}
$$
No separation or bound on the diameters of the lists is assumed. The relevance is the exact identity
$$
      \log Z_Q(t)=t J(Q)-\log D!+K(\sqrt{t}\,x),\qquad t\ge0.            \tag{6}
$$
Indeed conjugation permutes columns and the Gaussian factors extract the diagonal exponential. A bound of order $D\log D$ on each error separately would be insufficient even at $t=D$.

### Symmetric product

For vectors $v_i$ write $P(v)$ for $\sqrt{D!}$ times their symmetrized tensor, using orthogonal symmetrization. Use norm one for the empty product. Its squared norm is the permanent of the Gram matrix. For disjoint sublists $I,J$,
$$
   \|P(v_I)\|\|P(v_J)\|\ \le\ \|P(v_{I\cup J})\|\
            \le \binom{|I|+|J|}{|I|}^{1/2}\|P(v_I)\|\|P(v_J)\|.          \tag{7}
$$
The upper bound is contraction of orthogonal projection. For the lower bound one can work with homogeneous polynomials in a finite-dimensional span, using the inner product with orthogonal monomials of squared norm $\alpha!$. Then $P(v)$ corresponds to the product of the linear forms. For multiplication $M_f$ by a homogeneous polynomial $f$ the product rule gives
$$
             M_f^* M_f=\sum_\alpha
                   \frac1{\alpha!}M_{\partial^\alpha f}
                                      M_{\partial^\alpha f}^*
$$
on polynomials. Indeed multiplication by each coordinate has adjoint partial differentiation. The terms with $|\alpha|=\deg f$ give $\|f\|^2 I$, proving the lower bound. In particular the permanent in (5) is at least one.

### Moving a subset of the points

Represent $G(z)$ using unit vectors on the plane
$$
       v_z(y)=\exp(-|y|^2/2+z\bar y-|z|^2/2)
$$
in $L^2(dm)$, linear in the first argument of the inner product. In moving $z$ to $z+h$, choose the unit phase of the new vector to cancel $\Im(h\bar z)$. Denote the difference by $e$. With $d=|h|$ one has
$$
             |e(y)|\le C d(1+d)^6 (1+|y-z|)^{-6}.
$$
For $d\le1$, differentiate $e^{-i t\Im(h\bar z)}v_{z+th}(y)$ along $0\le t\le1$. The modulus of the derivative is bounded by $d(1+|y-z|)\exp(-|y-z-th|^2/2)$. For $d>1$ use the two Gaussian envelopes and the triangle inequality. Therefore with $b_i=d_i(1+d_i)^6$ and $d_i=|w_i-z_i|$,
$$
 |\langle e_i,e_j\rangle|\le C b_i b_j(1+|z_i-z_j|)^{-6}
$$
by splitting the integral according to which distance is larger.

For any subset $I$ of size $q$, group $z_i$, $i\in I$, in unit squares indexed by $a\in\mathbb Z^2$ and let $n_a$ be the counts. The row sum bound for a nonnegative permanent gives
$$
  \|P(e_I)\|^2\le C^q\prod_{i\in I} b_i^2\prod_{a:n_a>0} r_a^{n_a},
             \qquad r_a=\sum_b(1+|a-b|)^{-6} n_b .
$$
Here one first pulls the $b_i$ out of the rows and columns. Since $\sum r_a\le C q$, the weighted geometric mean of $r_a/n_a$ on the occupied cells, with weights $n_a/q$, is bounded by $C$. In the other direction apply (7) separately to each cell. Projection onto the tensor power of the coherent vector at its center gives
$$
                \|P(v_I)\|^2\ge e^{-Cq}\prod_a n_a!.
$$
Indeed each squared overlap with the center is at least $e^{-1}$. Using $n!\ge(n/e)^n$ yields
$$
                 \|P(e_I)\|\le C^q\|P(v_I)\|\prod_{i\in I} b_i .
$$

### Combining the errors

Expand the new product by multilinearity. The phases have no effect on its norm. Using (7) above and below, for $0<t\le1$ the ratio of the new norm to the old one is at most
$$
 \sum_I \binom D{|I|}^{1/2}\prod_{i\in I} C b_i
                 \le (1+t^2)^{D/2}\prod_i(1+C b_i/t).
$$
But $\log(1+C b_i/t)\le C' d_i/t$ by the definition of $b_i$. Take $t=\bar d^{1/3}$ when $\bar d>0$, and interchange the lists for the reverse bound. This proves (5).

## 3. Transport at the scale in (3)

Let $\nu_F,\nu_H$ be the two root probabilities in (1). The [collision calculation](CollisionRoots.md) and subtraction at level $l$ give on any bounded disk
$$
      \frac1m\log|F/H|\longrightarrow
                   (1-\rho)\log 2\ \mathbf1_M\qquad\text{in }L^1 .
                                                                         \tag{8}
$$
In particular $(J(F)-J(H))/m\to2(1-\rho)a\log 2$. It also follows that the two lists can be matched with **mean distance**
$$
                         o\big(\sqrt{m/D}\big).                         \tag{9}
$$
Here are details of the little-oh improvement.

All roots lie in the disk of radius two. Use real 1-Lipschitz tests $f$ with $f(0)=0$, cut off by a fixed smooth function outside a larger disk. Smooth by convolution at scale $\epsilon$ to obtain $f_\epsilon$ with sup error $O(\epsilon)$, gradient bounded by a constant, and Laplacian bounded by $C/\epsilon$. Uniformly over these tests
$$
                \int_M \Delta f_\epsilon\,dm=o(1/\epsilon).
$$
Indeed approximate $\mathbf1_M$ to arbitrary $L^1$ accuracy by one smooth compactly supported function and integrate by parts on that term. Applying the distributional Laplacian in (8) thus gives
$$
  \left|\int f\,d(\nu_F-\nu_H)\right|
       \le C\epsilon+o\left(\frac{m}{D\epsilon}\right).
$$
Take $\epsilon=\lambda\sqrt{m/D}$ for each fixed $\lambda>0$, then send $\lambda$ to zero.

For completeness this supremum equals the minimum mean matching cost. Label the lists $x_i,y_i$ in an optimal matching. The inequalities
$$
             h_i-h_j\le |x_i-y_j|-|x_j-y_j|
$$
have a solution since there are no negative cycles by optimality. Take shortest path lengths from an additional common source with zero edges to all vertices. Then the minimum over $j$ of $|x-y_j|+h_j-|x_j-y_j|$ is a 1-Lipschitz function with values $h_i$ at $x_i$ and $h_i-|x_i-y_i|$ at $y_i$, by the inequalities and the Lipschitz bound. Subtract its value at zero. This proves (9).

Using this matching in (5) at scale $\sqrt{su}$ gives a difference $o(D)$ uniformly on each bounded nonnegative interval. Substitution in (6) proves (3).

Since $|\sum_i x_i x_{\sigma(i)}|\le4D$, truncating the exponential series at $D^2$ on any fixed $|u|\le R$ makes absolute error at most $\exp(-c D^2\log m)$ for large $m$, by the factorial bound. On the nonnegative axis both series start at one and have nonnegative coefficients. This proves the truncation assertion.

## 4. Zeros near the apparently flat expansion

Let $A(u),B(u)$ be the two entire functions in (3), or both indicated Taylor polynomials. Write $L=A'/A-B'/B$. In every disk $|u|\le R$, $R>0$ fixed, each function has $O_R(D^2)$ zeros with multiplicities by Jensen's formula on a larger circle. Indeed both equal one at zero and their absolute values are bounded by $\exp(4Ds|u|)$.

Choose $r\in[R/2,3R/4]$ so that the circle of radius $r$ is at distance at least $D^{-4}$ from all zeros in the disk of radius $R$. On this circle $|L|\le C_R D^6$. To see this, divide each function by the product of $1-u/\alpha$ over its zeros $\alpha$ in $|u|\le R$. The quotient has at most the same upper bound in modulus on $|u|=2R$ and hence inside. Its logarithm vanishing at zero is analytic on $|u|<R$ with real part bounded above by $C_R D^2$. Its derivative on $|u|\le 3R/4$ is therefore $O_R(D^2)$ by the real-part bound and Cauchy estimates. Restore the logarithmic derivatives of the removed factors, using the distance bound.

Let $\gamma_1,\ldots,\gamma_q$ be the **distinct** uncancelled zeros or poles of $A/B$ inside $r$. Each is a simple pole of $L$. The function
$$
              L(u)\prod_{j=1}^q \frac{u-\gamma_j}{2R}
$$
is holomorphic in this disk, bounded by $C_R D^6$, and vanishes to order at least $p-1$ at zero by (2). It is consequently at most $C_R D^6 4^{1-p}$ on $[R/16,R/8]$. Off intervals of total length $O_R(D^{-4})$ we may also require distance at least $D^{-6}$ to all the poles. If $q<c p/\log D$ for a sufficiently small absolute $c>0$, restoring the product then gives $L=o(1)$ there.

On the whole real interval both logarithmic derivatives are bounded by $C_R D^2$. For example the nonnegative coefficients give convexity of $\log A(e^v)$ in $v$, and $0\le u A'(u)/A(u)\le \log A(2u)/\log 2$. The excluded intervals thus cost $o(1)$ in the integral of $L$. This contradicts (3), which gives growth of order $D$ in the logarithm from one end to the other since $a>0$. This proves the claimed count, including after cancellations.

## 5. What would be needed for an evaluation

The identity (6) alone changes very little, because a crude estimate of either permanent loses more than the area term at $t=D/m$. Estimate (5) cancels that error between the two lists. The entire coefficient formula (4) can then be used at this scale. The resulting limiting linear function has an unknown slope. Equating it with its formally limiting series even on a short positive interval would give zero, in contradiction with (3). The zeros in §4 explain why the logarithms cannot be continued through a common disk by this procedure.

## 6. A comparison with all but the last coefficient unchanged

In the same calculation one may instead take $F=P_m-D^2$ and $H=P_m-D$. Then the Taylor coefficients agree through degree $D-1$, and
$$
         D^{-1}\log(Z_F(su)/Z_H(su))\longrightarrow 2a(\log 2)\,u,
             \qquad s=D/m.
$$
The zero count applies with $p=D$ as well. To check the input to §3, on any bounded disk
$$
     m^{-1}\log|(P_m-D^2)/(P_m-D)|\longrightarrow(\log2)\mathbf1_M
                                                     \quad\text{in }L^1 .
$$
For the logs with moduli truncated below at one, the normalized difference is bounded by an absolute constant by the triangle inequality. Use pointwise convergence on $M$ and its exterior. The two negative parts have bounded integrals. Indeed for $T=D,D^2$ all inverse branches over $|z-T|\le1$ are simple for large $m$, by the critical-value bound in [UnitLogs](UnitLogs.md). Circular means about $T$ of the sum of their squared derivative moduli are nondecreasing. Integration against $\log(1/|z-T|)$ on that disk thus costs at most a constant times the unweighted integral, which is bounded by the area of the preimage in a fixed disk. This proves the assertion. Roots here lie in the disk of radius three for large $m$, so the coefficient and growth estimates above only need a change of absolute constants.

[ResultantIndex](ResultantIndex.md) handles angular averages of the shifted problem with finite polynomial kernels and a different argument. In that formula even an arbitrarily slowly growing kernel parameter works.
