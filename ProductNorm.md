# A polynomial identity for the full area norm

Informal mathematics, December 31, 2026. We continue [FiniteHankel](FiniteHankel.md). There is a way to make the single surviving singular value in §7 the **only** nonzero one at every dyadic size and every complex argument. It leads to a rational minimization with one polynomial identity. We prove convergence even when the identity is imposed exactly at finite size, far outside the attracting components as well as inside.

Write $m=dA/\pi$ for normalized area measure, $a=m(M)$, $p_0(z)=z$, $p_{j+1}=p_j^2+z$, $d=2^n\ge2$. Use the exterior coefficients $b_k$, Faber polynomials $F_j$, $q_j=F_j'/j$ for $j\ge1$, and $F_0=1$. Put
$$
       p=p_n=F_d,\qquad \chi=q_d=p'/d,\qquad
       p\chi+1/(2d)=q_{2d}.                                         \tag{1}
$$
The last identity is important in the construction.

## 1. The minimum

Use indices $1,\ldots,d-1$ for
$$
         A_{jj}=1-j/d,\qquad T_{ij}=-i\Gamma_{ij},\qquad K=A T A
$$
with $A$ diagonal. Let $q=(q_1,\ldots,q_{d-1})^t$ and $F=(F_1,\ldots,F_{d-1})^t$. Form the positive definite polynomial kernel
$$
 \begin{aligned}
 \mathcal K_d(x,y)
   &=
   \big(q(x)^t A(I+K^*K)^{-1}A \overline{q(y)}\big)\\
   &\quad{}\cdot
   \big(1+F(x)^t A(I+KK^*)^{-1}A \overline{F(y)}\big)
       =\sum_{i,j=0}^{2d-3} (G_d)_{ij}x^i\bar y^j .                 \tag{2}
 \end{aligned}
$$
Indeed the products $q_i F_j$, with $1\le i<d$, $0\le j<d$, include a monic polynomial of every degree through $2d-3$. The entries are real rational numbers. For any **fixed** polynomial $h$ write $[h]$ for its coefficient column in this degree range when $d$ is large enough. Then
$$
 \boxed{\displaystyle
             [h]^* G_d^{-1} [h]\ \longrightarrow\
                                  \int_M |h|^2\,dm .}              \tag{3}
$$
In particular the ratio of the principal minor deleting the constant to the full determinant tends to $a$. Section 2 gives the minimum as a polynomial identity, and §§3–6 prove (3). Convergence of the kernels alone would give only one inequality in (3).

The formula is a limit, and computing the limiting ratio in finite form remains open. We give one test in §7 of what remains if one exploits the sparsity of (1).

## 2. A rank one matrix for every $x$

Use the window $I_d$, matrix $C_d$, projection $P=P_d$ and upper triangular $J_d(x)$ of [FiniteHankel §§1 and 7](FiniteHankel.md#7-finite-matrices-at-an-interior-point). Write $Q=I-P$, $l=-d+1$, $b=d-1$, and use the positive diagonal weight
$$
    W_i=\begin{cases}1+i/d&i\le0,\\ (1-i/d)^{-1}&i>0.\end{cases}
$$
Identify a vector $u$ with the polynomial $\sum_{i\in I_d}u_i q_{d+i}/W_i$. In these coordinates define
$$
 S=W(C_d+e_l e_b^t/(2d))W^{-1},\qquad
 J(x)=W J_d(x)W^{-1},\qquad E(x)=QJ(x)P.
$$
Here $e_i$ denotes a coordinate vector, distinct from an evaluation. The operator $S$ multiplies by $z$ modulo $p\chi$ by (1). Also $J(x)$ is the divided difference $R\mapsto (R(z)-R(x))/(z-x)$, by
$$
     \frac{q_j(z)-q_j(x)}{z-x}=\sum_{k=1}^{j-1} q_k(x) q_{j-k}(z).
$$
This follows by subtracting the two generating functions $1/(\Psi(w)-z)$ and $1/(\Psi(w)-x)$.

By [the dyadic lift](FiniteHankel.md#9-the-dyadic-lifting-identity-for-the-quadratic-family) the range of $P$ is the space of $p R$ with $\deg R\le d-2$. Indeed multiplying the old lift on the left by $W$ and on the right by $A$ gives the columns defining $P$. Therefore in the orthogonal splitting $P,Q$,
$$
    S=\begin{pmatrix}U&B\\0&V\end{pmatrix},\qquad
    E(x)=f(x)e(x),\qquad
    f(x)=Q\frac{p(z)-p(x)}{z-x},\qquad e(x):pR\longmapsto R(x).     \tag{4}
$$
Operators between the two spaces can be extended by zero in the other blocks. The formula for $E$ follows by taking the divided difference of $p R$. The term divisible by $p$ is killed. Both factors are nonzero for every $x$ by degrees.

In fact $\mathcal K_d(x,y)=\langle E(x),E(y)\rangle_{\rm HS}$, with the inner product linear in its first argument. To verify this, use the isometries of [FiniteHankel §2](FiniteHankel.md#2-a-polynomial-identity-and-its-finite-cutoff). The row for $e(x)$ becomes $q(x)^t A(I+K^*K)^{-1/2}$. For the column use
$$
      \frac{p(z)-p(x)}{z-x}
               =\sum_{i=1}^d F_{d-i}(x)\,q_i(z).
$$
Indeed put $z=\Psi(w)$, multiply by $w\Psi'(w)$ and keep positive powers. Use $p(\Psi(w))=w^d+O(w^{1-d})$ and
$w\Psi'(w)/(\Psi(w)-x)=\sum_{j\ge0}F_j(x)w^{-j}$.
It follows that $f(x)$ has constant coordinate one and remaining coordinates $(I+KK^*)^{-1/2} A F(x)$ in the complement. This proves (2) in matrix form.

Consequently the left side of (3) is
$$
         \min_X \|X\|_{\rm HS}^2
        \qquad \text{subject to}\qquad e(x)Xf(x)=h(x)
                              \quad\text{as polynomials in }x,      \tag{5}
$$
where $X$ maps the second space into the first. Indeed $eXf=\operatorname{Tr}(XE)$, and the coefficient map times its adjoint is $G_d$ by (2).

## 3. One exact lift of the constant

Write $\gamma=W e_l$ for the constant polynomial one and $\ell=e_b^t W^{-1}$ for the functional extracting the coefficient of degree $2d-2$. Decompose these with respect to (4),
$$
                    \gamma=\binom{g}{r},\qquad \ell=(k,j).
$$
The identities
$$
       (V-x)f(x)=-p(x)r,\qquad e(x)(U-x)=-\chi(x)k                  \tag{6}
$$
follow by multiplying the divided difference by $z-x$ modulo $p$, and by reducing $zR$ modulo $\chi$, respectively. The leading coefficient of $R$ in the second calculation is taken in degree $d-2$. It is $k(pR)$.

Let $\lambda_x$ denote evaluation of the whole polynomial and put $\tau_x=(p(z)\chi(z)-p(x)\chi(x))/(z-x)$. Directly,
$$
 [S,J(x)]=\tau_x\ell-\gamma\lambda_x,\quad
 Q\tau_x=\chi(x)f(x),\quad \ell\tau_x=1,\quad \lambda_x P=p(x)e(x).
$$
Here $[S,J]=SJ-JS$. Taking the trace of the first diagonal block gives
$$
                    eBf=1-p(x)e g-\chi(x)j f .                     \tag{7}
$$
We have suppressed $x$ on the two vectors.

Both $r$ and $k$ are nonzero by degrees. With the indicated row and column define
$$
 u=r^*/\|r\|^2,\qquad v=k^*/\|k\|^2,\qquad
 X=g u-v j-(k g)v u .
$$
Since $kg+jr=\ell\gamma=0$, one has $Xr=g$ and $kX=-j$. Consequently
$$
              Z_0=B+U X-X V,\qquad e(x) Z_0 f(x)=1                \tag{8}
$$
exactly, by (6) and (7). This construction uses neither the minimum nor the area.

We will use two estimates at the ends of the window. For every fixed $s\ge1$ one has
$$
             \|P e_{-d+s}\|\le s/\sqrt d,\qquad
             \|Q e_{d-s}\|\le(s/d)\sqrt{d/(d-s)}\qquad(d>s)
$$
by the row and column bounds of [FiniteHankel §2](FiniteHankel.md#2-a-polynomial-identity-and-its-finite-cutoff). In particular
$$
        \frac{\|g\|}{\|r\|}+\frac{\|j\|}{\|k\|}\to0,\qquad
        \|X\|_{\rm HS}\to0,                                       \tag{9}
$$
where in the last term in $X$ use $|kg|\le\|k\|\,\|g\|$. The unit vectors in the directions $u^*,v$ tend in norm to the moving coordinate vectors at the left and right ends, respectively.

## 4. The weighted corners and the area integral

For any fixed polynomial $H$ we claim
$$
      \sup_d\|S\|<\infty,\qquad
      \|P H(S) Q\|_{\rm HS}^2\longrightarrow \int_M |H'|^2\,dm .     \tag{10}
$$
Here and below the first norm is the operator norm. We detail the passage through the weights since their condition number diverges.

Call matrices concentrated at one end if they have bounded Hilbert–Schmidt norms and, up to an arbitrarily small error in that norm for large $d$, both indices can be restricted to a fixed number of positions about that end. We also allow a sum of two such matrices, one for each end. There are no blocks connecting opposite ends in this approximation.

The matrix $S-C_d$ is such a sum. In fact the added corner has norm $1/(2d^3)$ and can be discarded in this assertion. On the diagonal $j-i=m>0$, the factor $1-W_i/W_j$ is $m/(d+j)$ for $j\le0$, $m/(d-i)$ for $i\ge0$, and at most $m/d$ for $i<0<j$. Its squared sum is at most a constant times $m$, using also that it is at most one. For $i=j+1$ the absolute differences are reciprocal distances to an end, with bounded squared sum. For each fixed diagonal only a bounded number of positions near the two ends is needed for any given accuracy. Now use $\sum m|b_m|^2<\infty$. In particular $S$ is bounded uniformly since $C_d$ compresses multiplication by the bounded symbol $\Psi$.

Multiplication on either side by $C_d$ preserves concentration at each end, by square summability of the Laurent coefficients and approximation on each fixed coordinate. The same holds for $S$ by the preceding paragraph and for $P,Q$ by the bounds in §3. On a matrix concentrated at the left, multiplication on the left by $P$ gives $o(1)$ in Hilbert–Schmidt norm. On a matrix concentrated at the right the corresponding assertion holds for multiplication on the right by $Q$. Thus telescoping $H(S)-H(C_d)$ gives
$$
                  P H(S)Q=P H(C_d)Q+o_{\rm HS}(1).
$$

Now extend $P$ by the identity above the window and zero below, as in [FiniteHankel](FiniteHankel.md), with $Q=I-P$. Use $N$ for multiplication by $\Psi$ on the circle. Then, with finite blocks extended by zero,
$$
                P H(C_d)Q=P H(N) Q+o_{\rm HS}(1).                  \tag{11}
$$
For clarity, expand each fixed power using the three cuts below, in and above the window. A term crossing a cut has a block of $N$ crossing that cut. This block is concentrated at the cut since the squared sum on displacements $m>m_0$ downwards is bounded by $\sum_{m>m_0}m|b_m|^2$, and the only positive shift is one. This argument includes direct crossings between the two outside regions. Multiplication by the remaining fixed number of factors and cuts preserves concentration there as before. The outer projections kill this term in the limit. Terms staying entirely above or entirely below vanish identically.

Finally $\|Q H(N)P\|_{\rm HS}\to0$ by telescoping with $\|QNP\|_{\rm HS}\to0$. The difference
$$
           \|P H(N) Q\|_{\rm HS}^2-\|Q H(N)P\|_{\rm HS}^2
             =\sum_{k\in\mathbb Z} k\, |[w^k]H(\Psi(w))|^2
             =\int_M |H'|^2\,dm
$$
is exact. For the first equality use invariance under finite rank change of projection as in [FiniteHankel §3](FiniteHankel.md#3-the-norm-in-the-other-direction), then count crossings of the positive modes. The two crossing blocks there are Hilbert–Schmidt by the polynomial expansion and the corresponding property of $N$. For the second equality use Green's formula inside $\Psi(|w|=R)$ for $R>1$, where the summands acquire the factors $R^{2k}$. The domains decrease to $M$ up to their boundaries as $R\downarrow1$. The positive sum is finite and the negative part converges absolutely. This proves (10).

## 5. Lifting all fixed polynomials

The coefficient of $x^{2d-3}$ in $e(x)Y f(x)$ is $kY r$. This follows from the leading coefficients in (4). If the degree is smaller, either operation
$$
 \begin{aligned}
     \mathcal T_1(Y)&=U(I-vk)Y+v k Y V,\\
     \mathcal T_2(Y)&=U Y r u+Y(I-r u)V
 \end{aligned}                                                      \tag{12}
$$
multiplies the represented polynomial by $x$. Indeed expand using (6), $kv=ur=1$ and $kYr=0$. Both operations have bounded norms on the Hilbert–Schmidt space uniformly in $d$, since $vk$ and $ru$ are orthogonal projections.

For fixed nonnegative $i,j$ one has
$$
            \mathcal T_1^i\mathcal T_2^j(Z_0)
                        =U^i B V^j + o_{\rm HS}(1).                \tag{13}
$$
For $i=j=0$ this follows from (8)–(10). For $Y=U^i B V^j$ the estimates needed to replace $\mathcal T_1(Y)$ by $UY$ and $\mathcal T_2(Y)$ by $YV$ are
$$
                   \|v k Y\|_{\rm HS}+\|Y r u\|_{\rm HS}\to0 .
$$
These are the norms of $Y^*$ and $Y$ applied to the unit directions from §3 at the right and left ends respectively. For the first, $(U^*)^i$ preserves concentration on the right, as does $S^*$, and $B^*=Q S^* P$ kills such vectors in the limit. For the second use $V^j$ on the left and $B=P S Q$. This proves (13) by induction.

Take $H(x)=\sum_m H_m x^m$ with $H'=h$. For $d$ large enough compared with its fixed degree, put
$$
                 Z_h=\sum_{m\ge1}H_m
                   \sum_{i+j=m-1}\mathcal T_1^i\mathcal T_2^j(Z_0).
$$
By (8) and (12), $e Z_h f=h$ exactly. By (13) and the triangular form in (4), $Z_h=P H(S)Q+o_{\rm HS}(1)$. Equation (10) now gives the upper bound in (3).

## 6. Why smaller lifts cannot save a fixed amount

For $x$ in an interior component, $\sum_{k\ge1}k|q_k(x)|^2<\infty$ by the Dirichlet integral. Thus exactly the weight argument of §4 on the downward diagonals shows that $J(x)-J_d(x)$ is a sum concentrated at the ends. This time $Q$ on the left kills concentration at the right end, and $P$ on the right kills concentration at the left end. Consequently
$$
            E(x)=Q J_d(x)P+o_{\rm HS}(1).
$$
By [FiniteHankel §7](FiniteHankel.md#7-finite-matrices-at-an-interior-point), $\mathcal K_d(x,y)$ converges on pairs of interior points to the Bergman kernel for the direct sum of the components with measure $m$.

Choose any finite list of distinct interior points $x_i$. The limiting Gram matrix $L$ of the evaluation kernels is invertible, as polynomials interpolate arbitrary values on the list. Relax (5) to evaluation there only. Its minimum for large $d$ tends to $h_*^*L^{-1}h_*$ where $h_*=(h(x_i))_i$. This is the squared norm of the projection of $h$ onto the span of the limiting evaluation kernels. Their span over all finite lists is dense since orthogonality implies vanishing everywhere. Taking the supremum gives the integral over the interior. To obtain the integral over $M$ we use the exceptional set nullity cited in [FiniteHankel §6](FiniteHankel.md#6-the-full-singular-value-list). This proves (3).

In particular the minimum lift and $Z_h$ differ by $o(1)$ in Hilbert–Schmidt norm by orthogonal projection. By polarization (3) also yields the limit of every fixed entry of $G_d^{-1}$, the moment $\int_M\bar z^i z^j\,dm$ in row $i$, column $j$ starting at zero.

## 7. Which information is still missing?

The analogous polynomial minimum works unchanged on ellipses, for which both the degrees and the shrinking end correction are especially simple. For $\Psi(w)=w+\beta/w$, $0\le\beta<1$, use $p=F_d$ for any $d\ge2$, so
$$
       p(\Psi(w))=w^d+\beta^d w^{-d},\qquad
       F_{2d}=F_d^2-2\beta^d,\qquad q_{2d}=F_d q_d.
$$
Omit the corner in $S$. The lift follows by the same positive-mode argument, and the proofs then apply verbatim to this single Jordan component. For instance $K$ is diagonal with entries $-(1-i/d)^2\beta^i$. The limiting constant entry is $1-\beta^2$. Hence the existence of exact lifts and the fact that the scaled corner goes to zero cannot evaluate the answer. The ellipses do not satisfy the nonzero correction in (1). Any use of that distinction must retain its influence on the coefficients at successive scales.

For another check one can express (3) in the $q$ basis. The limit of the entry for $q_i,q_j$ is
$$
       \int_M \overline{q_i}q_j\,dm
          =\delta_{ij}/i-\sum_{k\ge1} k\,\overline{\Gamma_{ki}}\Gamma_{kj}.
$$
This follows by polarizing the Green formula in §4 on primitives $F_i/i$ and $F_j/j$. In particular returning to the first entry by this argument gives precisely the old area series. What (5) adds is a simultaneous constraint on polynomial products, including for growing degrees at each finite size. The convergence proved here is only for fixed polynomials.

The [rational checks](check_product_norm.py) test the rank one factorization, block equations, constant correction, both monomial lifts through the top degree and selected minimum lifts through $d=16$ for the actual family and the ellipse $\beta=2/5$. The limiting arguments are informal. There is no Lean claim for them.
