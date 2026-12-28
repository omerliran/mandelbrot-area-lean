# How the two oscillator moments split between singular directions

Informal proof for review, 28 December 2026. We compare the squared singular values of Gaussian multiplication by a monic polynomial with those of the pure power of the same degree. Each eigenvalue admits its own nonnegative correction. Their total logarithm is an exponential determinant, whose variation can be summed over [all powers](AllPowers.md). The specific weight needed for the area remains open.

Let $p$ have degree $D\ge2$. Use [Half](Half.md) with $s$ separated from the operators. Write
$$
       M=p(Z/\sqrt{t}),\qquad K=[d,M],\qquad [d,Z]=I .
$$
Enumerate the singular vectors using orthonormal bases $f_j$ of the source and $g_i$ of the target. Use positive indices $j\ge1$ for the eigenvalues $\lambda_j$ of $M^*M$ in increasing order and the corresponding vectors
$$
             M f_j=\sqrt{\lambda_j}\,g_j.
$$
Complete the target basis with $D$ vectors $g_i$ for $1-D\le i\le 0$ of eigenvalue zero for $MM^*$. Thus $\lambda_i=0$ on these extra indices. The singular vectors are in all the polynomial domains by the weight estimates in Half §1. Put $K_{ij}=\langle g_i,K f_j\rangle$ and extend by zero when $j\le0$. For $\lambda_i<\lambda_j$ define
$$
           u_{ij}=\frac{|K_{ij}|^2}{\lambda_j-\lambda_i},\quad
           v_{ij}=\frac{|K_{ji}|^2}{\lambda_j-\lambda_i},\quad
           w_{ij}=u_{ij}+v_{ij}.
$$
All are zero at ties by convention. In fact $K_{ij}=0$ at ties. To see this use $ZM=MZ$. For positive indices $i,j$, let $d^f_{ij}=\langle f_i,d f_j\rangle$, and similarly on the target. Then
$$
   \sqrt{\lambda_i}\,d^g_{ij}=\sqrt{\lambda_j}\,d^f_{ij},\qquad
   K_{ij}=\sqrt{\lambda_j}d^g_{ij}
                                      -\sqrt{\lambda_i}d^f_{ij}.
$$
In the first relation only $i,j>0$ are used. On the extra target rows $K_{ij}=\sqrt{\lambda_j}d^g_{ij}$, and $d$ takes their span into itself.

## 1. Conserved current

For every integer $m\ge0$, including cuts of repeated singular values,
$$
                       \sum_{i\le m<j} w_{ij}=D.                      \tag{1}
$$
Indeed for a finite set of basis vectors, the sum of $\|Zg_i\|^2-\|dg_i\|^2$ is their number. The internal entries cancel. Over the first $m+D$ target vectors the sum becomes
$\sum_{i\le m<j}(|d^g_{ij}|^2-|d^g_{ji}|^2)$. Subtract the analogous identity on the first $m$ source vectors. The $ij$ difference of squares is $u_{ij}$ and the negative $ji$ difference is $v_{ij}$ by the displayed formulas. For $i\le0$ only the $ij$ contribution of the target is present, since $d$ maps the kernel of $M^*$ to itself. This proves (1). Subtracting consecutive identities gives at each positive $j$
$$
          \sum_{i<j} w_{ij}=\sum_{i>j} w_{ji}\le D .
$$
With $c_i=s/(s+\lambda_i)$ the first moment in Half reads
$$
         D=\sum_{i<j}w_{ij}(c_i-c_j).
$$
This follows also from (1) by writing $c_i-c_j$ as a sum of consecutive drops. In particular the first moment is unchanged by every nonincreasing profile between one on the kernel and zero at infinity.

## 2. The asymmetry and one exact mixed identity

Let $c_i(s)=s/(s+\lambda_i)$, $c_i(s)=1$ on the extra rows. Define
$$
 A(s,r)=\sum_{i<j}(u_{ij}-v_{ij})
          (c_i(s)-c_j(s))(c_i(r)-c_j(r)).
$$
By (1) this is absolutely convergent with absolute sum at most $D$. The second moment in Half §2 has the form
$$
 \begin{aligned}
 t L_s'-L_s&=\sum_{i<j}(c_i(s)-c_j(s))(c_j(s)u_{ij}+c_i(s)v_{ij})\\
           &=D/2-A(s,s)/2,
 \end{aligned}                                                       \tag{2}
$$
since the profile $c_i(s)^2$ also has unit drop. In fact
$$
           0<A(s,r)<D \qquad(r,s>0).                                \tag{3}
$$
To prove this put $V=K M^\dagger$ as in Half and let $T=V^*V-VV^*$. Then $T$ is trace class of trace zero with nonnegative compression off the extra rows. Put
$$
    f_s(x)=\frac{s}{s+x},\qquad \varphi(x)=\int_0^x y f_s'(y)f_r'(y)\,dy .
$$
For $0\le a<b$ write $\delta_s=f_s(a)-f_s(b)>0$, similarly for $r$. We claim
$$
 \frac{a}{b-a}\delta_s\delta_r<
         \varphi(b)-\varphi(a)<\frac{b}{b-a}\delta_s\delta_r .         \tag{4}
$$
The lower bound uses $y>a$ almost everywhere and the integral Chebyshev inequality for the decreasing functions $-f_s'$ and $-f_r'$. The upper bound follows by Cauchy-Schwarz from the diagonal case $s=r$, where $\varphi(x)=q(x)^2/2-q(x)^3/3$ with $q=x/(s+x)$ and $q(y)(1-q(y))<q(b)(1-q(a))$ in the open interval. Integrate against $dq(y)$ for the upper bound.

For $a=\lambda_i,b=\lambda_j$, the two summands in $A$ are
$$
  \frac{b}{b-a}\delta_s\delta_r |V_{ij}|^2
              -\frac{a}{b-a}\delta_s\delta_r |V_{ji}|^2.
$$
Use (4) on both terms and sum. This gives a strict lower bound for $A(s,r)$, namely
$$
 \sum_{i,j}\big(\varphi(\lambda_j)-\varphi(\lambda_i)\big)|V_{ij}|^2
                =\operatorname{Tr}\varphi(MM^*)T\ge0 .
$$
Indeed $\varphi(0)=0$ and $\varphi(MM^*)-\varphi(\infty)I$ is trace class by $\varphi(\infty)-\varphi(x)=O((1+x)^{-2})$. At least one off-diagonal term from a positive eigenspace to the kernel is nonzero since $K e_0$ does not belong to the range of $M$. The strict upper bound follows from (1) since all the $r$-profile differences are less than one.

## 3. Velocity of an individual logarithm

For a local eigenvalue branch of $M^*M$ write $E_j=-t\lambda_j'/\lambda_j$. In a multiple eigenspace choose the basis diagonalizing the compressed derivative. Then
$$
 \boxed{\displaystyle
 E_j=\|d g_j\|^2-\|d f_j\|^2
       =\sum_{i<j}u_{ij}-\sum_{i>j}v_{ji},\qquad |E_j|\le D.}         \tag{5}
$$
Indeed $tM'=-[Zd,M]/2$. The eigenvalue derivative tested against $f_j$ is $2\Re\langle M f_j,M' f_j\rangle$. The first identity follows. The next equality and bound follow by expanding each norm and using (1). For precision, take the compact inverse $(1+M^*M)^{-1}$, analytic between the weighted spaces in Half §1 by the inverse identity. An isolated positive eigenvalue of this inverse has a finite cluster with analytic contour projection locally. Restrict the projection to the original eigenspace and multiply on the right by the inverse square root of its Gram matrix. This gives an analytic isometry onto the cluster. At the base point, differentiating the compressed inverse cancels the two isometry derivative terms since its restriction is scalar. By finite dimensional min-max, the one-sided slopes are exactly the eigenvalues of the compressed derivative, in opposite orders on the two sides. Differentiating the inverse gives the stated slopes for $\lambda_j$. The ordered logarithms therefore satisfy
$$
        |\log\lambda_j(t_2)-\log\lambda_j(t_1)|\le D|\log(t_2/t_1)|.
$$
Indeed the ordered functions are locally Lipschitz by the same finite-dimensional min-max argument, so the derivative bound integrates.

For monic $p$, (5) has an immediate consequence for each index separately. Define $a_j=(j+D-1)!/(j-1)!$ for $j\ge1$. Then
$$
 \boxed{\displaystyle
   \log\left(\frac{t^D\lambda_j(t)}{a_j}\right)
     =\int_0^t
          \left(\sum_{i<j<k} w_{ik}
              +\sum_{i<j}v_{ij}+\sum_{k>j}v_{jk}\right)
                                      \frac{du}{u}\ge0.}            \tag{6}
$$
The entries in the integral are at scale $u$. Indeed subtract (5) from (1) at $m=j-1$. The normalization follows as $u\downarrow0$ by $u^{D/2}p(Z/\sqrt u)\to Z^D$ in graph norm, giving $u^D\lambda_j(u)\to a_j$ by the variational principle. In particular for all $t>0$,
$$
                      \lambda_j(t)\ge a_j/t^D .
$$
The excess can only grow after multiplying by $t^D$. This is a comparison of **individual** eigenvalues with the monomial model, stronger than comparison of their partial sums.

## 4. Equality

In fact if $p$ has at least two distinct roots then every derivative in (6) is strictly positive. Place the eigenvector in question first in its block of equal singular values, at index $j$. Permuting the indices in this block preserves (1) and (5). Set $E=\operatorname{span}\{g_i:i<j\}$. If $D-E_j=0$, the nonnegative terms in the integrand vanish. The terms $v_{ij}$ for $i<j$ together with $w_{ik}$ for $i<j<k$ force
$$
                  dE\subset E,\qquad Z E\subset E+\mathbb C g_j.
$$
Indeed the singular values are strictly separated across this cut, so the vanishing factors imply the corresponding off-block entries of $d$ vanish by §1. For the zero eigenspace, $d$ already maps it into itself.

But $E$ contains $\ker M^*$, including a coherent eigenvector of $d$ for each distinct root of $p$, with distinct eigenvalues. For each such vector $v$ take the largest $l$ with $Z^l v\in E$. It exists by finite dimension and linear independence of these vectors at one site. The vectors $Z^{l+1}v$ are independent modulo $E$. Indeed each belongs to the generalized eigenspace of $d$ for its particular eigenvalue by $[d,Z]=I$. Polynomial projectors in $d$ distinguish these finitely many vectors by the Chinese remainder theorem and preserve $E$. Thus $\dim((E+ZE)/E)$ is at least the number of distinct roots. This proves the claim. For $p(z)=(z-a)^D$ the spectrum is exactly the monomial spectrum by unitary Gaussian translation.

The other end of (5) is always strict. If $E_j=-D$, place the vector last in its tied block. Then all of the weight crossing cut $m=j$ is outgoing $v_{jk}$. Hence $u_{ik}=0$ for every $i\le j<k$. Since $\lambda_j<\lambda_{j+1}$ this implies $Z$ preserves the span of the first $D+j$ target vectors, impossible since multiplication by $z$ has no eigenvector.

## 5. A global product of the excesses

Translate to center $p$ so its subleading coefficient vanishes and let $\rho_1,\ldots,\rho_D$ be its roots, for now distinct. With $\ell_j(t)$ the left side of (6), we have
$$
 \boxed{\displaystyle \sum_{j\ge1}\ell_j(t)
    =\log\left(\frac{\prod_{k<D}(k!/t^k)}{|\Delta(\rho)|^2}
                    \det[e^{t\rho_i\bar\rho_j}]\right).}             \tag{7}
$$
Use the first $N$ normalized monomials, retaining all coefficient rows for multiplication. Let $A_{p,N}$ be the Gram matrix of the output and $q=z^D$. The limit of $\det A_{p,N}/\det A_{q,N}$ is the exponential determinant ratio by [Sections](Sections.md) (8). Adding $sI$ to each changes the limiting log ratio by
$$
 \sum_{j\ge1}\left(\log(1+s/\lambda_j(t))-
                        \log(1+s t^D/a_j)\right).
$$
Indeed the finite Ritz values decrease to the full ones by the polynomial core and are bounded below by $a_j/t^D$ by (6). These log series are absolutely convergent for each $s>0$. As $s$ increases to infinity the negative of this series increases to $\sum\ell_j(t)$ by monotone convergence.

The log ratio with $sI$ tends to zero as $s\to\infty$, uniformly in $N$. Normalize both forms by $(sI+A_{q,N})^{-1/2}$ on each side. Write $X,Y$ for multiplication by $q,p-q$ respectively after this normalization on the input. Then $\|X\|\le1$ and
$$
       \|Y\|_{\rm HS}^2\le C_{t,p}\sum_{j\ge1}
                         \frac{j^{D-2}}{s+a_j/t^D}\to0
$$
by centering and dominated convergence. The normalized numerator is $I+E$, where $E=X^*Y+Y^*X+Y^*Y$ has Hilbert-Schmidt norm tending uniformly to zero and trace $\|Y\|_{\rm HS}^2$ by disjoint degrees on each input. Thus $\log\det(I+E)=\operatorname{Tr}E+O(\|E\|_{\rm HS}^2)\to0$, proving (7).

More generally the still unevaluated positive difference between the two traces is
$$
 L_q(t,s)-L_p(t,s)=\sum_{j\ge1}\int_0^{\ell_j(t)}
                   \frac{s\,t^D a_j e^u}{(s t^D+a_j e^u)^2}\,du .    \tag{8}
$$
For $p=P_n$, $t/D\to\infty$, $s\to\infty$, $\log s=o(D)$, this difference divided by $t$ tends to $1-|M|/\pi$. Formula (7) supplies the total unweighted size of the exponents, while (8) samples the weight near a threshold that varies with the index.

## 6. Exact sum of velocities

Write $H(t)$ for the argument of the logarithm in (7). The result extends across repeated roots using the derivative evaluations in [AllPowers](AllPowers.md) §1. Indeed the finite Gram formula for the first $N$ inputs is continuous when the alternating determinant is divided by the squared Vandermonde. Its exponential kernel truncated to $N+D$ terms converges with all derivatives on compact sets, so its divided differences converge too.

With $q_j=t\ell'_j=D-E_j$ one has at **every** $t>0$
$$
                      \sum_{j\ge1}q_j(t)=t\partial_t\log H(t).       \tag{9}
$$
One-sided slopes in a tied block are taken together. To see the pointwise equality, let $s=R t^{-D}$ in §5. Scale both multiplications by $t^{D/2}$ and normalize instead by the square root of $R+\operatorname{diag}a_j$. Now $X$ is independent of $t$, and both $Y$ and $tY'$ tend uniformly to zero in Hilbert-Schmidt norm for $R\to\infty$, locally in $t$ and uniformly in $N$, by the same summable estimate. The off-diagonal trace cancellation persists under differentiation. Thus
$$
  \operatorname{Tr}((1+E)^{-1}tE')=\operatorname{Tr}(tE')
                 +O(\|E\|_{\rm HS}\|tE'\|_{\rm HS})\longrightarrow0 .
$$
In the limit $N\to\infty$ the same bound on the derivative follows from the uniform Lipschitz bound on the log ratio in the variable $\log t$. For fixed $R$ that limiting ratio has log derivative
$$
       t\partial_t\log H-\sum_{j\ge1}q_j(t)\frac{R}{R+t^D\lambda_j}.
$$
The series differentiations are justified by the summable bound $2DR/a_j$ on individual absolute slopes, grouping the ties. Monotone convergence as $R\to\infty$ proves (9). In the notation of AllPowers the answer in (9) is exactly the first summand of (1).
