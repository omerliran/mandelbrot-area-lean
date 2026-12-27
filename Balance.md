# The area from balancing a matrix with one variable entry

Informal proof, December 27, 2026. Write $dm=dA/\pi$, $a=m(M)$, $P_0(z)=z$, $P_{h+1}=P_h^2+z$, $D=2^h$, $n=D-1$. The construction below uses the **ordinary derivative in the parameter**
$$
                    p_n(z)=P_h'(z)/D.
$$
The input is a pair of matrices over the rationals, of size $n$. One may take the ordinary Frobenius companion $C_n$ for $p_n$ with subdiagonal ones and the adjustable entry $B_n=e_0 e_{n-1}^*$. In particular $\det(z-C_n-tB_n)=p_n(z)-t$. A second useful choice with the same determinant is in §1.

For $s\in\mathbb R$ minimize over invertible complex $G$ the function
$$
 \mathcal E_n(s)=\min_G\left(
       \|G C_nG^{-1}\|_F^2+e^{2s}\|G B_nG^{-1}\|_F^2\right).
$$
Here $\|X\|_F^2=\operatorname{Tr}X^*X$. Equivalently one minimizes the average squared norm for the circle $t=e^{s+i\theta}$, with the **same** change of coordinates throughout that circle. Put $b_n^*(s)=e^{2s}\|G B_nG^{-1}\|_F^2$ at the minimum. The minimum is attained, and $b_n^*(s)$ is independent of the minimizing $G$. We prove
$$
 \boxed{\quad b_{2^h-1}^*(s_h)\longrightarrow |M|/\pi
       \qquad\text{if }\ \inf_h s_h>-\infty,\quad s_h=o(2^h).\quad}    \tag{1}
$$
In particular one may take $s_h=0$ at all depths. Equations with real algebraic data have a uniquely specified real algebraic output at every such step. For a finite closed form one still needs to evaluate their limit. The result describes the minimizing change of coordinates only through its action on one rank-one matrix.

## 1. A basis that preserves the variable entry

Write $\Phi$ for the external map of $M$, $\Psi=\Phi^{-1}$ and
$$
       \Psi(w)=w+b_0+\sum_{k\ge1} b_k w^{-k}.
$$
Let $S$ be the subdiagonal shift on the ordered basis $e_0,\ldots,e_{n-1}$. Use
$$
          T_n=S+\sum_{k=0}^{n-1} b_k(S^*)^k .                          \tag{2}
$$
This choice is exact. If $F_j$ is the polynomial part of $\Phi^j$ at infinity, the monic polynomials $q_j=F_{j+1}'/(j+1)$ satisfy
$$
 \frac1{v(\Psi(1/v)-z)}=\sum_{j\ge0} q_j(z)v^j .
$$
Indeed the $j$th coefficient by Laurent residue is the polynomial part of $\Phi(w)^j\Phi'(w)$ at $w=z$, after substituting $w=\Psi(1/v)$. Multiplication of the generating series gives $z q_j=q_{j+1}+\sum_{k=0}^j b_k q_{j-k}$. The exact identity $F_D=P_h$ for $h\ge1$ follows from the [dyadic expansion](DyadicEnergy.md#3-the-contradiction). Hence $q_n=p_n$. Multiplication by $z$ modulo $p_n-t$ has matrix $T_n+tB_n$ in the $q_j$ basis. The change from monomials preserves both the constant polynomial and the functional extracting the coefficient of $z^{n-1}$, hence preserves $B_n$ and gives a simultaneous similarity.

We use two area facts. Write $\mu$ for harmonic measure from infinity and $B=\int|z|^2\,d\mu(z)$. By circular means and the area theorem,
$$
 B=1+\sum_{k\ge0}|b_k|^2,\qquad
                    a=1-\sum_{k\ge1}k|b_k|^2 .
$$
We use $B_n$ for the matrix throughout and $B$ for the scalar.

## 2. Minimization and differentiation

The pair $C_n,B_n$ is irreducible. A common invariant subspace not killed by $B_n$ contains $e_0$ and hence all the monomials by cyclicity. If killed by $B_n$, all iterates of all its elements have zero top coefficient. For an element of degree $j$ just multiplying by $z^{n-1-j}$ disproves this unless the subspace is zero.

Ignore scalar and left unitary factors of $G$, and take $G$ positive with determinant one. A bounded objective forces bounded condition number. Otherwise along a sequence one ratio of successive decreasing singular values tends to infinity, and the orthonormal bases of right singular vectors may be taken convergent. In the limiting basis both original matrices have zero entries across this gap from the smaller singular directions into the larger. This gives a common proper nonzero invariant subspace. Compactness now gives a minimum.

Between any two choices of $G$ the left unitary ambiguity allows interpolation by $e^{tX}G_0$, $0\le t\le1$, with $X$ Hermitian by polar decomposition. In an eigenbasis of $X$ the objective is a sum of nonnegative multiples of exponentials of affine functions of $t$, also when $s$ varies linearly. This proves joint convexity along that interpolation and hence convexity of $\mathcal E_n(s)$. At fixed $s$ equality between two minima requires $X$ to commute with both matrices in the initial coordinates, hence to be scalar by irreducibility. In particular the rank-one term is unique. At each $s$ the smooth objective at the fixed minimizer touches the convex minimum from above. Thus the minimum is differentiable and
$$
               \tfrac12\mathcal E_n'(s)=b_n^*(s).                     \tag{3}
$$

For $A=GC_nG^{-1}$ and $U=e^sGB_nG^{-1}$ the necessary and sufficient critical equation is
$$
                       [A^*,A]+[U^*,U]=0 .                           \tag{4}
$$
This follows by differentiating in every Hermitian direction, with sufficiency by convexity. Since $C_n$ is rational the equation with invertibility is real algebraic whenever $e^s$ is algebraic, using two real coordinates per matrix entry and auxiliary variables for the inverse. The unique real output $\|U\|_F^2$ is then algebraic by real closed field elimination.

## 3. The spectral lower estimate

The proof works for any compact connected full plane set $K$ of logarithmic capacity one with its normalized exterior map $\Psi$, using $p_n=F_{n+1}'/(n+1)$ and $a=m(K)$. We allow all $n\to\infty$. No boundary nullity hypothesis is needed. Set $G_K=\log|\Phi|$ on the exterior and zero on $K$.

With $r=e^s$, let $\mathcal L_n(s)$ be the average over uniform $\theta$ of the sum of squared absolute values of the zeros of $p_n(z)-r e^{i\theta}$. Schur triangularization for each $\theta$ gives $\mathcal E_n(s)\ge\mathcal L_n(s)$. Indeed the phase average of the squared Frobenius norm of $A+e^{i\theta}U$ is the objective in §2.

For any disk $|z|<R$ containing $K$ and all these roots,
$$
 \mathcal L_n(s)-nB
     =2\int_{|z|<R}\left(\max(\log|p_n(z)|,s)-nG_K(z)\right)\,dm(z). \tag{5}
$$
Use Jensen's formula for the phase, $G_K(z)=\int\log|z-w|\,d\mu(w)$ and
$$
     \int_{|z|<R}\log|z-w|\,dm(z)=R^2(\log R-1/2)+|w|^2/2
                      \qquad(|w|<R).
$$
The integrals are locally absolutely integrable, uniformly in bounded $w$. In particular $\mathcal L_n'(s)/2=m\{|p_n|<e^s\}$ since the level curves have zero area. This concerns separately triangularized matrices. The common minimum has a different derivative at finite $n$ in general.

Fix $C>0$. Uniformly for $|s|\le C\log n$ we have
$$
                 \mathcal L_n(s)\ge nB+2as-o(\log n).                \tag{6}
$$
To see this, $R$ can be fixed since the matrices from (2) are finite compressions of multiplication by a bounded Laurent symbol. Indeed take the symbol $\Psi(\rho e^{i\theta})$ with $\rho>1$ tending to one to obtain a common norm bound. To handle the last entry at $s>0$ take a diagonal similarity with ratio $e^{s/n}$, which changes the symbol to $\Psi(e^{s/n}w)$ and the terminal entry to modulus $e^{s/n}$. These bounds use just boundedness of $\Psi$ in a fixed collar of the circle.

On $K$ the integrand in (5) is at least $s$. On $0<G_K\le 2\log(n)/n$ it is bounded below by $-(C+2)\log n$ and this layer has area tending to zero. On the rest of the disk write $z=\Psi(w)$ and
$$
       F_{n+1}(\Psi(w))=w^{n+1}+\sum_{j\ge1} d_j w^{-j}.
$$
Then $\sum j|d_j|^2\le n+1$ by Green's identity applied to the integral of $|F_{n+1}'|^2$ inside an equipotential, followed by decreasing its height to zero. Consequently
$$
  |p_n(\Psi(w))\Psi'(w)-w^n|
   \le \frac1{\sqrt{n+1}}\left(\sum_{j\ge1}j|w|^{-2j-2}\right)^{1/2}
   =\frac1{\sqrt{n+1}(|w|^2-1)} .
$$
Here $|w|^n\ge n^2$. Therefore the integrand is at least $-\log^+|\Psi'(w)|-O(1)$. By Cauchy on disks of radius $(|w|-1)/2$ this loss is $O(\log n)$ uniformly over the remaining set. Divided by $\log n$ and extended by zero elsewhere it tends to zero pointwise, so dominated convergence gives (6).

## 4. A matching trial at negative logarithmic scales

At $s=0$ the direct Toeplitz trial gives $\mathcal E_n(0)\le nB$. At $s=-\frac12\log n$ take the diagonal similarity with entries $(j+1)^{-1/2}$ in the Toeplitz representation, and write $H_j=\sum_{i=1}^j1/i$. Its subdiagonal has squared norm $n-H_n$, and the terminal term costs one. Superdiagonal $k$ contributes
$$
              |b_k|^2\sum_{i=1}^{n-k}\frac{i+k}{i}
                        =|b_k|^2(n-k+k H_{n-k}).
$$
Thus $\mathcal E_n(-\tfrac12\log n)\le nB-a\log n+O(1)$. At $s\ge0$ the diagonal similarity with ratio $e^{s/n}$ gives
$$
 \mathcal E_n(s)
        \le n e^{2s/n}+\sum_{k=0}^{n-1}(n-k)|b_k|^2 e^{-2ks/n}
        \le nB+2as+o(s)
$$
when $s\to\infty$ and $s=o(n)$. For the last inequality increase the factors $n-k$ to $n$, include all $k$, and use dominated convergence with $\sum k|b_k|^2<\infty$.

By convexity and (6), for any fixed $C>0$ one obtains
$$
      \mathcal E_n(s)=nB+2as+o(\log n)\quad
                    (-\tfrac12\log n\le s\le C\log n)
$$
uniformly. Thus (3) and the two secant slope bounds for a convex function give $b_n^*(s_n)\to a$ whenever
$$
     (-\tfrac12+\epsilon)\log n\le s_n\le C\log n
$$
with $\epsilon>0$ fixed, using the comparison up to $(C+1)\log n$. For $s_n\ge\log n$ and $s_n=o(n)$ monotonicity gives the lower limit from $s=0$. The same tangent at zero gives $\mathcal E_n(s_n)\ge nB+2as_n-o(s_n)$, so use the upper trial at $2s_n$ and the right secant slope. This proves (1), including the strengthening to $s_n\ge(-1/2+\epsilon)\log n$.

The entire proof also holds when minimizing only over positive diagonal similarities of (2). Indeed these minimizers also exist by the subdiagonal and terminal entries, the interpolation is now just linear interpolation of the logarithms of the diagonal, and all the trials were diagonal. This restriction depends on the basis. In particular it does not follow that positive diagonal similarities of an arbitrary sparse companion give the same limit.

## 5. A comparison at each finite size

There is also a direct inequality that does not integrate logarithms. For $n>1$, any $r>0$ and any $s$,
$$
 \boxed{\displaystyle
 b_n^*(s)+2 r^{n+1}e^{-s}\sqrt{b_n^*(s)}
             \ \ge\ r^2-\sum_{k=1}^{n-1} k |b_k|^2 r^{-2k}.}          \tag{7}
$$
It holds both for the full and the diagonal minima in the Toeplitz basis. For example, take $r=e^{-L/n}$ for fixed $L>0$ and $s\ge0$. Taking the lower limit and then $L\to\infty$ recovers the correct lower bound.

For the proof first conjugate by the diagonal of successive powers of $r$. Write
$$
 X=rS+\sum_{k=0}^{n-1} b_k r^{-k}(S^*)^k,\qquad
           U_0=e^s r^{1-n}u v^*,\quad u=e_0,\quad v=e_{n-1}.
$$
Then
$$
  [X^*,X]=r^2(uu^*-vv^*)+R-L,\qquad R,L\ge0,\qquad
  \operatorname{Tr} R=\operatorname{Tr}L=
                         \sum_{k=1}^{n-1} k |b_k|^2 r^{-2k}.         \tag{8}
$$
The mixed commutators vanish because the powers of the same shift commute. For the polynomial in $S^*$ compress the corresponding normal Laurent multiplier on the bilateral shift. The two lost squares are positive matrices and have the stated trace by counting the crossing entries.

Let $H$ be a positive definite similarity attaining the minimum starting from this scaled pair, with $H$ diagonal in the restricted case. Put
$$
      \alpha=\|Hu\|^2,\quad\beta=\|H^{-1}v\|^2,\quad
      b=b_n^*(s)=e^{2s} r^{2-2n}\alpha\beta.
$$
Take the orthogonal projection $P$ onto the eigenspaces of $H^2$ with eigenvalue greater than $\sqrt{\alpha/\beta}$. We have $\|Pu\|^2\le\sqrt{\alpha\beta}$ and $\|(1-P)v\|^2\le\sqrt{\alpha\beta}$. Set $A=HXH^{-1}$ and $U=H U_0H^{-1}$. Then
$$
 \begin{aligned}
  b&\ge\operatorname{Tr}P[U^*,U]=\operatorname{Tr}P[A,A^*]\\
   &\ge\operatorname{Tr}P[X,X^*]\\
   &\ge r^2(1-2\sqrt{\alpha\beta})-\operatorname{Tr}R .
 \end{aligned}
$$
Indeed the balance holds when tested against $P$ even in the restricted case. Conjugation by $H$ increases the squared norm of the block mapping into $P$ from its complement, and decreases the one mapping out. This proves the middle inequality. The last one follows from (8). Substitution proves (7).


## 6. A sharper finite comparison

In fact the left side needed in (7) can be reduced to a maximum:
$$
 r^2-\sum_{k=1}^{n-1} k |b_k|^2 r^{-2k}
             \le\max\{b,\ e^{-s}r^{n+1}\sqrt b\},\qquad b=b_n^*(s).     \tag{9}
$$
Normalize $H$ by a scalar to have $\alpha=\beta=t=e^{-s}r^{n-1}\sqrt b$. Let $p,q$ be the spectral probability measures of $H^2$ at $u,v$. Then $\int z\,dp(z)=\int z^{-1}\,dq(z)=t$. Set $C=r^2$ and $J=b/t$. The estimate of §5 works with $P=f(H^2)$ for any nondecreasing $f$ valued in $[0,1]$, by averaging upper spectral cuts. Keeping the negative terms in the first bound instead of discarding them gives
$$
 C-\operatorname{Tr}R-b
 \le \int f(z)(C-Jz)\,dp(z)
       +\int (1-f(z))(C-J/z)\,dq(z).
$$
If $C\le J$, take $f=1_{(1,\infty)}$ to make both integrals nonpositive. If $C>J$, set
$$
 f(z)=
 \begin{cases}
 \dfrac{(C-J)z}{2(C-Jz)}, & 0<z<2C/(C+J),\\
 1, & z\ge2C/(C+J).
 \end{cases}
$$
This is nondecreasing. Its two integrands are at most $(C-J)z/2$ and $(C-J)/(2z)$, respectively. The second assertion on the first interval reduces to $C(C+J)(z-1)^2\ge0$. Thus their integrals sum to at most $(C-J)t=Ct-b$. This proves (9).

For all polynomial moments and comparison of different scales, see [BalanceMoments](BalanceMoments.md). The sharper condition for the actual full minimum is [JetTrace (10)](JetTrace.md#7-sharp-transition-for-the-parameter-derivatives), which also uses the full-area attracting locus.
