# A positive trace from just two adjacent center lists

Informal proof for review, December 30, 2026. Write $Q=P_{n-1}$, $P=P_n=Q^2+z$, $P_0=z$, $d=\deg P=2^n$, $dm=dA/\pi$. Let $R\to\infty$ with $\log R=o(d)$ and $U=\{|P|<R\}$. Take a conformal chart $\phi$ from the disk to $U$.

Mark the zeros of $Q$ and of $P$ in the same disk chart. Let $L,B$ be the two finite Blaschke products of these lists. The phases are immaterial and we take $B=P(\phi)/R$. For any finite Blaschke product $I$ let $\Pi_I$ be orthogonal projection onto
$$
                    K_I= H^2\ominus I H^2
$$
in the Hardy space of the disk, with normalized circle length. These spaces are finite dimensional. For a simple list they are spanned by the ordinary kernels $k_a(v)=1/(1-\bar a v)$ of its points, and multiplicities add the corresponding derivative kernels. In particular $\Pi_{L^2}$ uses the earlier list doubled. Then
$$
        \boxed{\displaystyle
         \frac{|M|}{\pi}=\lim_n R^2 \operatorname{Tr}
                      ((1-\Pi_B)(\Pi_{L^2}-2\Pi_L)).}                \tag{1}
$$
Although the weight has both signs, the finite answer is nonnegative. There is no need for the critical points of a polynomial or Blaschke product. Each term is invariant under a common change of disk chart, and algebraic at algebraic $R$ by [CriticalProduct §7](CriticalProduct.md). A [companion determinant](CenterKernel.md) uses both lists to recover the interior Bergman kernel and shows how the critical orbit sets the scale of a single small eigenvalue. Even an arbitrarily slow divergent $R$ works. In the limiting formula the degree enters only through the two input lists.

We prove an exact error formula which also explains the role of the quadratic step. For example (1) applies to $R=n$ for large $n$.

## 1. A divided difference and two projections

For $F$ holomorphic past the closed disk put
$$
        H_F(v,w)=\frac{F(v)-F(w)}{v-w},\qquad
        H_F(v,v)=F'(v),\qquad f=F'.
$$
By the power series,
$$
    \|H_F\|_{H^2\otimes H^2}^2
       =\sum_{k\ge1} k |[v^k]F|^2
       =\int_{\mathbb D}|f|^2\,dm=:\|f\|_A^2 .                       \tag{2}
$$
For a finite Blaschke product $I$, let $T_I$ be multiplication by $I$ on $H^2$ and $M_I$ multiplication by $I$ on Bergman $A^2$. We have
$$
 (T_I^*\otimes 1)H_F=(1\otimes T_I^*)H_F
               =H_{T_I^* F},\qquad (T_I^* F)'=M_I^* f .             \tag{3}
$$
Indeed the coefficient of $v^j w^k$ after either operation is $\sum_{\ell\ge0}\overline{I_\ell} F_{j+k+1+\ell}$ for ordinary Taylor coefficients. For the last identity the coefficient of $v^{r-1}$ on the right is $\sum_{\ell\ge0}\overline{I_\ell} r F_{r+\ell}$ by $\|v^{r-1}\|_A^2=1/r$. Since $\Pi_I=1-T_I T_I^*$ and $T_I$ is isometric, (2)–(3) give
$$
 \boxed{\displaystyle
 \|(\Pi_I\otimes\Pi_I)H_F\|^2=
        \|f\|_A^2-2\|M_I^* f\|_A^2+\|M_{I^2}^* f\|_A^2 .}           \tag{4}
$$
In particular the loss is between $\|M_I^* f\|_A^2$ and $2\|\bar I f\|_{L^2}^2$. The upper bound uses orthogonal projection to the Bergman space.

## 2. Turning the norm into a trace

For $B$ inner of degree $d$, $H_B$ is the sum of $d$ elementary tensors $e_j\otimes u_j$ with both families orthonormal bases of $K_B$. Indeed for $b_a=(v-a)/(1-\bar a v)$ the tensor is $(1-|a|^2)k_a\otimes k_a$. Then use
$$
 H_{IJ}(v,w)= I(v)H_J(v,w)+J(w)H_I(v,w),\qquad
    K_{IJ}=K_I\oplus I K_J=K_J\oplus J K_I .
$$
Multiplying by a phase poses no restriction on the bases. Consequently
$$
      \|M_I^* B'\|_A^2
               =\operatorname{Tr}((1-\Pi_I)\Pi_B)
$$
by (2)–(3) and the orthogonality in the other slot. Use this twice in (4) with $F=B$ and $I=L$, noting $\operatorname{Tr}\Pi_{L^2}=2\operatorname{Tr}\Pi_L$. We obtain
$$
   \boxed{\displaystyle
        \|(\Pi_L\otimes\Pi_L)H_B\|^2
          =\operatorname{Tr}((1-\Pi_B)(\Pi_{L^2}-2\Pi_L)).}           \tag{5}
$$
On the right one can compute the traces using only finite kernel Grams. If $V,W$ are columns of basis kernels for two subspaces then their overlap trace is
$$
    \operatorname{tr}\big((V^*V)^{-1}(V^* W)(W^*W)^{-1}(W^*V)\big).
$$
The entries are rational in the points and their conjugates, including for derivative kernels by differentiating the kernel function. The coordinate invariance follows as a common disk automorphism acts by unitary weighted composition, with the analytic square root of its derivative as weight. It carries each vanishing-jet subspace onto the transformed one, preserving the traces.

## 3. What the quadratic step does

In disk coordinates
$$
                 R B=(Q\circ\phi)^2+\phi .
$$
The divided difference of the square has a factor $Q\circ\phi$ in one of the two variables in each summand, so is annihilated by $\Pi_L\otimes\Pi_L$. In terms of point data this uses both $P(z)=z$ and $P'(z)=1$ at the zeros of $Q$. Thus
$$
     R(\Pi_L\otimes\Pi_L)H_B=(\Pi_L\otimes\Pi_L)H_\phi .
$$
Combine (4) with (5). Writing $T_n$ for the scaled trace of (1) gives
$$
 \boxed{\displaystyle
    m(U)-T_n=2\|M_L^*\phi'\|_A^2-\|M_{L^2}^*\phi'\|_A^2 .}           \tag{6}
$$
The right side is nonnegative. For large $n$ we have $U\subset\{|z|<3\}$ by the escape estimate. On the circle $|Q\circ\phi|^2\ge R-3$, so $(Q\circ\phi)/L$ has modulus at least $\sqrt{R-3}$ throughout the disk by the minimum principle, since all zeros were divided out. On $M$, $|Q|\le2$. Thus
$$
         0\le m(U)-T_n\le
              \frac{8m(M)}{R-3}+2m(U\setminus M).                   \tag{7}
$$
Here we used change of variables on $M$, and $|L|\le1$ on the remaining portion. As in [CriticalMetric §5](CriticalMetric.md), $m(U\setminus M)\to0$, proving (1).

## 4. A single positive determinant ratio

For two finite inner functions with $\deg I\le\deg B$ put
$$
          J(I,B)=\det(\Pi_I\Pi_B\Pi_I|_{K_I}).
$$
In our situation the two determinants below are nonzero for large $n$. Set
$$
                 V=\frac{J(L,B)^2}{J(L^2,B)}.
$$
We will prove a bound independent of dimension:
$$
 \boxed{\displaystyle
      0\le R^2\log V-T_n\le C R^{-2}T_n,\qquad
                  \frac{|M|}{\pi}=\lim_n R^2(V-1).}                 \tag{8}
$$
The ratio can be computed with ordinary points, without derivative kernels.

To see this, write $\mathsf B$ for multiplication by $B$ compressed to $K_{L^2}=K_L\oplus L K_L$. It has the block form
$$
          \mathsf B=\begin{pmatrix} A&0\\ W&A\end{pmatrix},\qquad
        A=\Pi_L T_B|_{K_L},\qquad W=\Pi_L T_L^* T_B|_{K_L} .
$$
Indeed the upper right block vanishes by divisibility and the lower right equals the upper left by isometry. Since $B-\phi/R$ is divisible by $L^2$, the matrix is also the compression of $\phi/R$, so $\|\mathsf B\|\le3/R$. The adjoint of multiplication by any bounded analytic function preserves each $K_I$, since the multiplication operator leaves $I H^2$ invariant. It follows that
$$
       \Pi_{L^2}\Pi_B\Pi_{L^2}|_{K_{L^2}}=1-\mathsf B\mathsf B^*,
       \qquad \Pi_L\Pi_B\Pi_L|_{K_L}=1-AA^*.
$$
Taking traces of the complementary matrices and subtracting twice the smaller gives the exact $T_n=R^2\|W\|_{\rm HS}^2$.

Let
$$
           Y=(1-AA^*)^{-1/2}\,W\,(1-A^*A)^{-1/2}.
$$
The Schur complement of the first diagonal block of $1-\mathsf B\mathsf B^*$ is
$$
       1-AA^*-W(1-A^*A)^{-1}W^*
                =(1-AA^*)^{1/2}(1-YY^*)(1-AA^*)^{1/2}.
$$
Consequently
$$
                  V=1/\det(1-YY^*) .
$$
Here $\|Y\|\le (3/R)/(1-9/R^2)$ and
$$
       \|W\|_{\rm HS}^2\le\|Y\|_{\rm HS}^2
             \le(1-9/R^2)^{-2}\|W\|_{\rm HS}^2 .
$$
Apply $x\le-\log(1-x)\le x/(1-x)$ for $0\le x<1$ to the eigenvalues of $YY^*$. This gives (8) since $T_n$ stays bounded by (7).

### 4.1. Ordinary point lists

Let the earlier list be $a_i=\phi^{-1}(\alpha_i)$ with $Q(\alpha_i)=0$. These points are distinct since the monic $Q$ has derivative one modulo two, hence odd discriminant. Put $K_{ij}=1/(1-a_i\bar a_j)$. Since $B(a_i)=\alpha_i/R$, kernel evaluation gives
$$
          J(L,B)=\frac{\det\big((1-\alpha_i\bar\alpha_j/R^2) K_{ij}\big)}
                            {\det K} .                              \tag{9}
$$
For monic disk polynomials $X,Z$ of equal degree, let
$$
        E(X,Z)=\frac{\big|\prod_{i,j}(1-x_i\bar z_j)\big|^2}
         {\big|\prod_{i,j}(1-x_i\bar x_j)\prod_{i,j}(1-z_i\bar z_j)\big|},
$$
using their root lists. If $N_L,N_B$ denote the monic polynomials of the two lists, we have
$$
                    J(L^2,B)=1/E(N_L^2,N_B).                        \tag{10}
$$
In fact for simple lists the squared determinant of the cross Gram divided by the two ordinary Gram determinants is $J$. The Cauchy determinant formula gives exactly (10) after cancelling the Vandermonde factors. Approximate by distinct points for multiplicities. The projections are continuous in operator norm, since the inner functions converge uniformly on the circle, and finite products on the right are continuous. This argument also proves invariance of the ratio $E$ under common chart change.

## 5. Separating the projection error from the area error

In (6)–(8) the comparison with the area of $U$ itself gives
$$
 \boxed{\displaystyle
    0\le m(U)-T_n=o((\log R)/R),\qquad
                 R^2\log V=m(U)+o((\log R)/R).}                     \tag{11}
$$
More precisely, let $U_b=\{|P|<b\}$ and $\tau=m(U_{R^2/4}\setminus U_4)$. Write $l=L\circ\phi^{-1}=Q/h$ with $h$ holomorphic nonvanishing in $U$ and $|h|\ge\sqrt{R-3}$. By conformal change and duality in the Bergman space,
$$
       \|M_L^*\phi'\|_A=\sup_{\|u\|_{A^2(U)}=1}
                                    \left|\int_U l u\,dm\right|.
$$
We claim
$$
       \left|\int_U Q w\,dm\right|^2
                \le C(1+\tau\log R)\,\|w\|_{A^2(U)}^2 .              \tag{12}
$$
Take $w=u/h$ and use (6), (8) and $\tau=o(1)$ by escape. This gives (11).

For (12) it suffices to take $w$ holomorphic past $\overline U$ and of norm one. Use the same reflected contour as in [CriticalProduct §8.5](CriticalProduct.md#85-a-smaller-level-suffices). Let $P(Z(v))=R v^d$ with $Z$ the exterior inverse. By Stokes use the integral of $Qw\bar z\,dz/(2\pi i)$ on $\partial U$. On $4\le|P|\le R$ continue the boundary factor $\bar z$ by $\overline{Z(1/\bar v)}$ and move to a level $4\le b_0\le8$ with
$$
          \oint_{|P|=b_0} |w|^2\,\frac{|dz|}{|P'|}\le C,
$$
which exists by area change. Here $|Q|^2\le |P|+|z|\le11$ on $U_{b_0}$ and its boundary. Replacing the continued factor by $\bar z$ on this contour gives an integral of size $O(1)$ by Stokes over $U_{b_0}$. For the difference put $\ell=\log(R/b_0)/d$. The mean square on the unit circle of
$$
                   Z(e^\ell\omega)-Z(e^{-\ell}\omega)
$$
is $O(\ell\tau)$ by radial integration and Cauchy–Schwarz, since the intervening annulus maps into $U_{R^2/4}\setminus U_4$. Meanwhile the mean square of $w(Z(v))v Z'(v)$ on $|v|=e^{-\ell}$ is $O(d)$ by the choice of $b_0$ and $|P'(Z(v)) vZ'(v)|=d b_0$. Cauchy–Schwarz proves (12).

## 6. A limit for the entire spectrum

Use real disk coordinates for $U$, normalized at zero with positive derivative. Identify a tensor $K(v,w)$ with the matrix $([v^i w^j]K)_{i,j\ge0}$ acting on $\ell^2(\mathbb N_0)$. Denote the matrix for $H_F$ by $\mathsf H_F=(F_{i+j+1})_{i,j\ge0}$. In particular the following is a real symmetric matrix of finite rank:
$$
       D_n=R\,\Pi_L\,\mathsf H_B\,\Pi_L
           =\Pi_L\,\mathsf H_\phi\,\Pi_L,\qquad
       \operatorname{Tr} D_n^2=T_n .                                \tag{13}
$$
The projection is real because the list is stable under conjugation. This makes the right projection in matrix notation equal to its transpose.

For each attracting component $J$ let $\phi_J$ be its disk map, using positive derivative at zero. For conjugation-invariant components take a real interior base point. Choose conjugate base points for the other pairs. Consider the self-adjoint Hilbert–Schmidt direct sum $\mathsf D$ with blocks
$$
      \boxed{\displaystyle
        \mathsf H_{\phi_J}\quad (J=\bar J),\qquad
        \begin{pmatrix}
              0&\mathsf H_{\phi_J}\\
              \mathsf H_{\phi_J}^*&0
        \end{pmatrix}
                   \quad\text{once per pair } J\ne\bar J.}            \tag{14}
$$
The squared norm is $\sum_J m(J)=m(M)$ by (2) and the [joint exceptional-set theorem](swarm/exceptional/ZeroExceptional.lean). The signs in (14) matter. Each nonreal pair contributes both signs of each singular value. For a real component the signed eigenvalues themselves occur.

We claim the following convergence, with each list padded by zeros:
$$
  \boxed{\displaystyle
         \lambda_\pm(D_n)\longrightarrow \lambda_\pm(\mathsf D)
                           \quad\text{in }\ell^2 .}                 \tag{15}
$$
Here $\lambda_+$ lists positive eigenvalues in decreasing order and $\lambda_-$ does the same for the absolute values of the negative eigenvalues. For instance, (15) entails convergence of every trace of powers $k\ge2$, and convergence locally uniformly for complex $u$ of
$$
        \det(1-uD_n^2)\longrightarrow
                  \prod_J\det(1-u\mathsf H_{\phi_J}\mathsf H_{\phi_J}^*) .
                                                                         \tag{16}
$$
The product on the right is over individual components. Both claims follow from convergence in $\ell^1$ of the squared lists, with the usual interpretation of the determinant as the product over eigenvalues with multiplicity.

### 6.1. The disk charts at different components

Let $a_{J,n}$ be the disk automorphism such that $\phi\circ a_{J,n}$ is based at $\phi_J(0)$ with positive derivative, taking this derivative normalization also in the nonreal case. The maps $\phi\circ a_{J,n}$ converge locally uniformly to $\phi_J$. Here are details to clarify the use of the component interiors.

The compact subsets of $J$ lie in $U$ eventually, and every compact subset of the exterior of $M$ eventually misses $U$ by escape. The component of $\operatorname{int}M$ meeting $J$ equals $J$. Indeed on this connected open component the critical iterates are uniformly bounded, and the subsequence of iterates of $0$ along multiples of the period $p$ of $J$ has a unique holomorphic limit by normality and agreement on $J$. The limit is a periodic point for $f_z(x)=x^2+z$. Its multiplier for $f_z^p$ cannot have modulus greater than one on an open set. At such points convergence to this repelling point forces eventual exact landing, by expansion in a neighborhood of the point. That would cover an open set by countably many finite zero sets of nonzero polynomial orbit relations. The maximum principle and strict inequality in $J$ imply strict inequality everywhere. Thus this entire connected open component lies in the same attracting locus, proving the assertion.

Now use normal limits of the based maps and inverses as in [CriticalMetric §2](CriticalMetric.md). Each limit map is nonconstant by the fixed interior disk at its base point. Its image is in $J$ by openness. The two composition identities give inverse maps there and uniqueness proves the claimed convergence. In particular this also constructs the component chart. A conjugation-invariant component meets the real axis by connectedness.

For distinct $J,K$, the relative automorphisms $a_{K,n}^{-1}\circ a_{J,n}$ take zero to points escaping compact subsets of the disk. Otherwise the base point in $J$ would belong to the image of the limiting chart of $K$.

### 6.2. Orthogonality in the limit

Write $C_a g=(a')^{1/2}(g\circ a)$ on $H^2$ for a disk automorphism. Either square root gives a unitary by circle change of variables. Direct substitution of a fractional linear map gives
$$
            H_{F\circ a}=(C_a\otimes C_a) H_F .
$$
Let $U_{J,n}=C_{a_{J,n}}^*$, with conjugate choices of roots for conjugate charts and real choices in real charts. For $J\ne K$ we have
$$
                   U_{J,n}^* U_{K,n}\rightharpoonup0
$$
in weak operator topology. Indeed up to sign this is weighted composition by the relative automorphism of §6.1. Its derivative tends to zero locally uniformly by the disk automorphism formula. Test against polynomials first and then use unitarity. In each fixed chart
$$
         (U_{J,n}^*\otimes U_{J,n}^*)H_\phi \rightharpoonup H_{\phi_J}
$$
by convergence of individual Taylor coefficients and the bounded norm (2).

For any finite conjugation-invariant collection $\mathcal S$ of components put
$$
        W_n=\sum_{J\in\mathcal S}
                   (U_{J,n}\otimes U_{J,n})H_{\phi_J}.
$$
The two weak limits, tested first on finite tensors, give
$$
        \lim_n\|H_\phi-W_n\|^2
                 =m(M)-\sum_{J\in\mathcal S}m(J).                   \tag{17}
$$
In matrix notation a summand is $U_{J,n}\mathsf H_{\phi_J}U_{\bar J,n}^*$, since $U_{J,n}^t=U_{\bar J,n}^*$. Thus a pair of conjugate summands has the off-diagonal form of (14) after placement in its two charts.

For precision truncate each of the finitely many tensors to finitely many Taylor coefficients in both variables. The truncation error for the sum is arbitrarily small uniformly in $n$ by unitarity and the triangle inequality. The images under all $U_{J,n}$ of the retained basis vectors have Gram matrix tending to the identity by the relative weak limit. Multiplying the column map by the inverse square root of that Gram changes it by $o(1)$ and gives an isometry. The resulting finite matrix therefore has exactly the nonzero eigenvalues of the corresponding truncated direct sum in (14), and differs from the original truncated sum by $o(1)$ in Hilbert–Schmidt norm.

By (6) the Hilbert–Schmidt norm of $D_n-\mathsf H_\phi$ tends to zero. Take $\mathcal S$ exhausting the component areas in (17), then truncate as just explained. The variational principle for compact self-adjoint operators gives coordinatewise convergence of both lists to those in (15), since the operator norm is bounded by the Hilbert–Schmidt norm. Finally the combined squared norms converge to that of $\mathsf D$ by (1) and (13). Coordinatewise convergence and convergence of norms give strong convergence in the direct sum of the two sequence spaces. This proves (15).

### 6.3. Two explicit factors

The main cardioid has chart $v/2-v^2/4$ from its fixed-point multiplier. Its nonzero Hankel block has entries $1/2,-1/4,-1/4,0$ in row order. Its eigenvalues are $(1\pm\sqrt2)/4$. The period-two component has chart $-1+v/4$, giving the single eigenvalue $1/4$. Thus (16) contains the factor
$$
        (1-3u/8+u^2/256)(1-u/16).
$$
These factors contribute $7/16$ to the trace. There is no ordering assertion relative to the other factors. The remaining derivative at the origin involves all higher periods.

## 7. A pencil that recovers the radial moments

Use the same two lists and the finite operators
$$
     X=R\Pi_L T_B|_{K_L}=\Pi_L T_\phi|_{K_L},\qquad
     C=X X^*,\qquad D=C+D_n^2|_{K_L}.
$$
The $D_n$ on the right is the signed matrix in (13). For $r_n=\|\phi\|_\infty$, these satisfy $0\le C\le D\le r_n^2$. For $0\le s<r_n^{-2}$ one has
$$
 \boxed{\displaystyle
       0\le\log\frac{\det(1-s C)}{\det(1-s D)}
                \le\int_U \frac{s}{1-s|z|^2}\,dm .}                 \tag{18}
$$
In addition,
$$
 \boxed{\begin{aligned}
     \lim_n\operatorname{Tr}(D^j-C^j)&= j\int_M |z|^{2j-2}dm,\quad j\ge1,\\
     \lim_n\log\frac{\det(1-s C)}{\det(1-s D)}
                   &=\int_M \frac{s}{1-s|z|^2}\,dm,\quad |s|<1/4 .
 \end{aligned}}                                                       \tag{19}
$$
The second limit is locally uniform, using the zero branch of the logarithm at zero. This uses the same matrices for every $s$ and $j$. Replacing $X$ by $X-\xi$ yields the corresponding formulas with $z-\xi$ and the radii adjusted to the translated sets. The determinant of (18) is different from the Schur ratio of (8).

### 7.1. The infinite operators and a finite comparison

Put $F=\phi-\xi$, $T=T_F$, $H=\mathsf H_F=\mathsf H_\phi$, $\Pi=\Pi_L$. Write $X_\xi=X-\xi$ and use $C_\xi,D_\xi$ in the translated assertion. On the full Hardy space let
$$
            \mathcal U=T^* T,\qquad \mathcal V=T T^*,\qquad
            \mathcal U-\mathcal V=H H^* .
$$
The last identity follows by splitting circle multiplication into nonnegative and negative Fourier modes, since its off-diagonal block from negative to nonnegative modes is $H$. As the adjoint preserves $K_L$,
$$
           C_\xi=\Pi\mathcal V|_{K_L},\qquad
           D_\xi=C_\xi+\Pi H\Pi H^*|_{K_L}\le \Pi\mathcal U|_{K_L}.
$$
In particular, both norms are at most $\|F\|_\infty^2$.

There is a short trace computation:
$$
 \begin{aligned}
  \operatorname{Tr}(\mathcal U^j-\mathcal V^j)
    &=\operatorname{Tr}[T^*,T\mathcal U^{j-1}]
     =\operatorname{Tr}\big((T^*)^{j-1}[T^*,T^j]\big)\\
    &=\frac1j\operatorname{Tr}[(T^*)^j,T^j]
     =\frac1j\|\mathsf H_{F^j}\|_{\rm HS}^2
     =j\int_U |z-\xi|^{2j-2}dm .                                    \tag{20}
 \end{aligned}
$$
We reordered $T\mathcal U^{j-1}$ as $(T^*)^{j-1}T^j$ up to trace class by the commutator formula. A commutator with the trace class error has zero trace. Expanding the commutator of the powers and cycling the trace gives $j$ equal terms, since $[T^*,T^j]$ is trace class.

For $0\le s<\|F\|_\infty^{-2}$, enlarge $\Pi$ to a finite projection $E$ and set $\mathcal U_E=E\mathcal U|_{\operatorname{ran}E}$ and similarly for $\mathcal V_E$. Then
$$
 \begin{aligned}
  1\le\frac{\det(1-s C_\xi)}{\det(1-s D_\xi)}
    &\le\frac{\det(1-s\mathcal V_\Pi)}{\det(1-s\mathcal U_\Pi)}
     \le\frac{\det(1-s\mathcal V_E)}{\det(1-s\mathcal U_E)}\\
    &=\det\big(1+s H^*E(1-s\mathcal U_E)^{-1}E H\big).
 \end{aligned}
$$
The equality is the finite rank determinant identity exchanging two factors. It also proves the last inequality because the compressed inverse, extended by zero, increases with the trial space. Indeed its quadratic form at $h$ is the maximum of $2\Re\langle h,u\rangle-\langle (1-s\mathcal U)u,u\rangle$ over that space.

Let $E$ increase strongly to the identity. Each trace of $\mathcal U_E^j-\mathcal V_E^j$ converges to that in (20), by telescoping and using $E H\to H$ in Hilbert–Schmidt norm together with strong convergence of the bounded powers. Its absolute value is bounded by $j\|F\|_\infty^{2j-2}m(U)$ by the same telescoping. Expanding the log of the last ratio and summing (20) now proves (18).

### 7.2. A bound for every fixed moment

Let $\epsilon=(1+\tau\log R)/R$ as in §5. For any fixed $\xi$ and $j\ge1$,
$$
       \operatorname{Tr}(D_\xi^j-C_\xi^j)
           =j\int_U |z-\xi|^{2j-2}dm+O_{j,\xi}(\epsilon).            \tag{21}
$$
For the proof first note that
$$
       \|(1-\Pi)\mathsf H_{F^k}\|_{\rm HS}^2
                      =\|M_L^*(F^k)'\|_A^2=O_{k,\xi}(\epsilon).
$$
In fact one can replace $F^k$ here by $p(\phi)$ for any fixed polynomial $p$. In the dual integral of §5 this inserts $\overline{p'(z)}$, so use $\overline{p(z)}$ in Stokes and in the reflected continuation. The factor is bounded on the inner domain and the same difference estimate applies since $p$ is Lipschitz on $|z|\le3$. That disk contains the entire collar for large $n$.

For any fixed word $A$ in $T,T^*,H,H^*$,
$$
                 \|(1-\Pi)A H\|_{\rm HS}=O_{A,\xi}(\sqrt\epsilon).
$$
Indeed $H^*=H$, and all letters are uniformly bounded. Split at the first Hankel letter, so it suffices to consider words in $T,T^*$ before $H$. Reorder with $T^*$ first using $TT^*=T^*T-HH^*$. The correction terms split at a Hankel letter after a shorter word, allowing induction. Use $(1-\Pi)T^*\Pi=0$ to remove the initial adjoints. Finally the divided difference rule gives
$$
          T^k H=\mathsf H_{F^{k+1}}-\mathsf H_{F^k}T^t ,
$$
where the last factor is the transpose in the monomial basis. This proves the bound. Inserting any fixed number of projections $\Pi$ inside the word preserves it, by writing the rightmost insertion as $1-(1-\Pi)$ and using the bound on the resulting suffix.

Expand $D_\xi^j-C_\xi^j$ using $D_\xi=C_\xi+\Pi H\Pi H^*\Pi$, and compare with the same expansion of $\mathcal U^j-\mathcal V^j$ omitting the projections. Each trace contains at least two Hankel letters. Removing one projection at a time gives an error with $1-\Pi$ in the place of that projection. Cycle that factor to the seam, duplicate it using idempotence, and cut the remaining word between two Hankel letters. Both halves have Hilbert–Schmidt norm $O(\sqrt\epsilon)$ by the word estimate, taking an adjoint on one side. Thus each error is $O(\epsilon)$ and (20) yields (21).

The power series in (19) follows since
$$
        0\le\operatorname{Tr}(D_\xi^j-C_\xi^j)
                   \le j\|F\|_\infty^{2j-2}T_n
$$
by the eigenvalue ordering or telescoping. We have $\|F\|_\infty\to\max_{z\in M}|z-\xi|$ by escape. The translated moments in (21) recover every mixed moment by polynomial interpolation in $\Re\xi,\Im\xi$ and coefficient comparison. No assumption on the area of the boundary is used in this section.

### 7.3. At the first radial contact

Even if $s_n\to1/4$ with $0\le s_n\le r_n^{-2}$, including equality, the log ratio in (18) converges to
$$
                      \int_M \frac{dm}{4-|z|^2}.
$$
To see this, for $r\ge2$ put $Y_j(r)=P_j(-r)$ for $j\ge1$. We have $Y_1(r)=r^2-r$, $Y_{j+1}=Y_j^2-r$, $Y_j\ge r$, $Y_j'>1$ by induction. Reverse triangle inequalities give $|P_n(z)|\ge Y_n(|z|)$ for $|z|\ge2$, strictly off the negative axis. Thus $r_n>2$ solves $Y_n(r_n)=R$ and is attained just at $-r_n$ on the boundary. This also gives the strict norm bound for $D$ at contact by comparison with $\Pi T_\phi^*T_\phi|_{K_L}$, since no nonzero Hardy vector can attain equality in multiplication by $\phi$.

For $z\in\overline U$, the inequalities $|P_j(z)|^2\le |P_{j+1}(z)|+r_n$ give $|P_1(z)|\le r_n^2-r_n$ going backwards. At $z=-r e^{i\theta}$, $3/2\le r\le r_n$, we get
$$
       2r^3(1-\cos\theta)
          =|P_1(z)|^2-(r^2-r)^2\le C(r_n-r).
$$
The layer $r_n-\delta\le|z|\le r_n$ therefore costs $O(\sqrt\delta)$ in the integral of $1/(r_n^2-|z|^2)$ uniformly. The same estimate holds on $M$ with radius two. The upper integral in (18) now converges at contact by removing the layer and then letting its width decrease to zero. For the lower bound use monotonicity of the finite log ratio and convergence at every fixed smaller positive $s$.

### 7.4. Weak convergence of the radial distributions

For each fixed $\xi$ the nonnegative integer-valued functions
$$
    \Omega_{n,\xi}(x)=\#\{\lambda(D_\xi)>x\}
                               -\#\{\lambda(C_\xi)>x\},\qquad x\ge0
$$
give measures $\Omega_{n,\xi}(x)\,dx$ converging weakly to the image of $dm|_M$ under $z\mapsto |z-\xi|^2$. Their moments of order $j-1$ are exactly the traces in (21) divided by $j$, and the supports stay in a fixed compact set, so use polynomial approximation. The limiting density is the fraction of the circle $\xi+\sqrt{x}\,\mathbb T$ in $M$ for almost every $x$. We make no claim of pointwise convergence or of interlacing of the two spectra.

### 7.5. Controlling the analytic function itself

The error in (21) extends to the whole log ratio. Locally uniformly for $|s|<\max_M|z-\xi|^{-2}$,
$$
  \log\frac{\det(1-s C_\xi)}{\det(1-s D_\xi)}
             =\int_U\frac{s}{1-s|z-\xi|^2}dm+O_{s,\xi}(\epsilon).    \tag{22}
$$
Here is a proof which avoids summing word-dependent constants. For any smooth circle symbol $h$ write $T_h$ for its Hardy compression, $H_h$ for the block from negative to nonnegative modes. Use $h=h_0(\phi,\bar\phi)$ where $h_0$ is rational and its denominator stays nonzero near $M\times\bar M$. Then
$$
                         \|(1-\Pi)H_h\|_{\rm HS}^2=O_{h_0}(\epsilon).
$$
Indeed applying $T_L^*$ to this block gives $H_{\bar L h}$, since multiplication by $\bar L$ preserves negative modes. By (2) the squared norm is the Dirichlet norm squared of the analytic boundary part of $\bar L h$, or the Bergman norm squared of the projection of $\bar L\,\partial h$ in the disk, using the same smooth symbol in the interior. The latter identity follows by Stokes against the monomials. Dualizing as in §5, the integral to estimate is
$$
        \int_U l(z)u(z)\,\overline{\partial_z h_0(z,\bar z)}\,dm(z)
$$
with $\partial_z$ differentiating the first variable. Use $\overline{h_0(z,\bar z)}$ in place of $\bar z$ in the argument of (12). The barred coordinate continues by reflection, while the unbarred one is unchanged. Both arguments stay in the required neighborhoods by escape applied at $R^2/4$. The difference bound follows from the rational difference quotient with denominators uniformly separated from zero. The estimate is uniform over compact families with this separation.

Put $b=|F|^2$, $g=(1-sb)^{-1}$, $\mathcal A_t=\mathcal V+tHH^*$ for $0\le t\le1$ and $R_t=(1-s\mathcal A_t)^{-1}$. Then
$$
                          \|(1-\Pi)R_t H\|_{\rm HS}=O_{s,\xi}(\sqrt\epsilon).
$$
Indeed $\mathcal A_1=T_b$, so the Toeplitz product rule gives
$$
 R_1=T_g-sH_g H_b^* R_1,\qquad
 T_g H=H_{gF}-H_g T^{\mathsf t}
$$
where the final superscript means transpose. Use the last estimate for $g$ and $gF$, then the resolvent identity $R_t=R_1-s(1-t)R_1HH^*R_t$.

Finally take $W=1-s\mathcal A_t$ and $R_\Pi=\Pi(\Pi W|_{K_L})^{-1}\Pi$, extending the compressed inverse by zero. Direct multiplication gives
$$
 \begin{aligned}
 R_t-R_\Pi&=R_t(W-WR_\Pi W)R_t,\\
 W-WR_\Pi W&=(1-\Pi)(W-WR_\Pi W)(1-\Pi).
 \end{aligned}
$$
Thus $\operatorname{Tr}(H^*(R_t-R_\Pi)H)=O_{s,\xi}(\epsilon)$ by the preceding bounds at $s$ and $\bar s$. Integrate in $t$ after multiplication by $s$. In the full space the result of integrating $s\operatorname{Tr}(H^*R_t H)$ is the integral in (22) by the power series and (20), differentiating powers in $t$ and cycling the trace. In the compression we obtain the finite log ratio with $D_\xi$ replaced by $\Pi\mathcal U|_{K_L}$. Their difference as matrices has trace norm $\|(1-\Pi)H^*\Pi\|_{\rm HS}^2=O(\epsilon)$, so the remaining replacement in the log costs $O_{s,\xi}(\epsilon)$ by integrating along the segment between these matrices. This proves (22).

## 8. Finite tests and a control

[Exact tests](check_center_trace.py) use rational Cauchy and derivative kernel matrices, computing (5) in two ways and checking the determinant formulas of §4 and invariance under a common disk automorphism. The lists in the general matrix tests have real rational entries, with sizes $1,2$ through $8,16$.

There is a check for the actual first polynomial $P=z^2+z$ as well. In the chart based at $-1/2$ with positive derivative write $b=1/(4R)$, so
$$
    \phi(v)=-1/2+\sqrt{R(1-b^2)}\,v/\sqrt{1-bv^2},\qquad
    B(v)=\frac{v^2-b}{1-bv^2}.
$$
Indeed the displayed map is univalent by squaring the shifted variable, and maps onto $U$ by properness. The old point is $\sqrt b$ and the two new points are $\pm\sqrt b$. The scalar compression gives $T_1=R/(1+b)^2$. Taking $R$ a square of an integer makes both lists rational.

The last step alone does not fix the coefficient. For example use $Q=z^{d/2}$ and $P=z^d+z$ in (5)–(6). At $R\to\infty$, $\log R=o(d)$, the sets $U$ contain the unit disk and shrink to it in area by the reverse triangle inequality. All critical values have modulus at most one, so these levels again have one chart. On the disk $|Q|\le1$, so (7) with that disk in place of $M$ gives $T_n\to1$. Thus taking the same step $Q\mapsto Q^2+z$ and the same growth of levels can result in the disk coefficient. An evaluation for the Mandelbrot sequence must use more of the dynamics. This note gives no finite closed form for its coefficient.
