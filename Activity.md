# Two orders of summation for neutral charges

Informal proof, December 28. The same positive weights give
$|M|/\pi$ in one limit and $7/16$ in the other. Here the entire
increase comes from unbounded activity. This is an actual sum
over arbitrary numbers of double and empty pairs. For instance
on the circular comparison there is no such difference.

Let $\Psi$ be the normalized inverse exterior map of $M$,
$F(w)=\Psi(Rw)$ for $R>1$. Use the increasing function $H$
and real part $\gamma$ of [Gates](Gates.md) for the curve
$F(e^{i\theta})$. They are given by
$$
  x=\cos\theta,\qquad H(x)=\Re j(F(e^{i\theta})),\qquad
            \gamma(x)=\Re F(e^{i\theta})
$$
where $j$ maps the enclosed domain conformally to the disk
and preserves the real axis with its orientation.
Use any even $N$ and set
$$
 \theta_i=(i+1/2)\pi/N,\quad x_i=\cos\theta_i,\quad s_i=\sin\theta_i,
 \qquad \nu_i=(\pi/N)\sqrt{s_i},\quad 0\le i<N .
$$
On $\tau_i\in\{-1,0,1\}$ with $\sum_i\tau_i=0$ give weight
$$
  \prod_{\tau_i\ne0}\sqrt{\lambda/(4\pi)}\,\nu_i\,H'(x_i)^{1/4}
  \prod_{i<j}\big|(x_i-x_j)(H(x_i)-H(x_j))\big|^{\tau_i\tau_j/2}.   \tag{1}
$$
All weights are nonnegative for $\lambda\ge0$. Write
$D_f=\sum_i\tau_i f(x_i)$. Put
$$
 \mathcal V_\lambda(R)=\frac{R^2-1/8}2+
       R\lim_{N\to\infty}\mathbb E\big[D_x D_{2\gamma-Rx}\big],
$$
using the identity function for $x$ in the subscripts.
The mesh limit exists. We prove
$$
 \boxed{\begin{aligned}
       \lim_{R\downarrow1}\lim_{\lambda\to\infty}
                     \mathcal V_\lambda(R)&=|M|/\pi,\\
       \lim_{\lambda\to\infty}\lim_{R\downarrow1}
                     \mathcal V_\lambda(R)&=7/16 .
 \end{aligned}}                                                       \tag{2}
$$
The inner limit in the second line is uniform on every bounded
interval of activities by [Loops](Loops.md) (3), since $\gamma$
is uniformly bounded near $R=1$. For the first line we give
a direct analysis of (1). In fact the same area limit results
on requiring $\tau_i\ne0$ at every site before taking $N\to\infty$.
This does not yet give a finite value for the difference in (2).

## 1. The circular law

Start with $H(x)=x$, leaving out the curve for now. Then (1) is
$$
   \prod_{\tau_i\ne0}\sqrt{\lambda/(4\pi)}\,\nu_i
                  \prod_{i<j}|x_i-x_j|^{\tau_i\tau_j}.             \tag{3}
$$
Set $X_k=\sum_i\tau_i\cos(k\theta_i)/\sqrt k$, $k\ge1$.
Write $u(\theta)=\sum_{k>0}u_k\cos(k\theta)$.
The aim is convergence of all finite collections of the
$X_k$ as $N$ increases, and then to independent real Gaussians
of variance $1/2$ as $\lambda\to\infty$. We also need bounds
for exponential changes of the weights.

Use the sign matrix $S_{ij}=\operatorname{sgn}(j-i)$ and write
$$
 U_N=-\frac{\pi}{2N}S,\qquad
 (B_N)_{ij}=\frac{\sqrt{s_i s_j}}{N(x_i-x_j)}\quad(i\ne j),
 \qquad B_N(u)_{ij}=(B_N)_{ij}\cosh(u_i-u_j),
$$
with zero diagonals and $u_i=u(\theta_i)$ (in site subscripts). Let $Z_N(u)$ be the sum (3) with the extra factor $e^{\sum\tau_i u_i}$. Then
$$
 \frac{Z_N(u)}{Z_N(0)}
   =\frac{\operatorname{Pf}(U_N^{-1}+\lambda B_N(u))}
          {\operatorname{Pf}(U_N^{-1}+\lambda B_N)},\qquad
 F_N=(I+\lambda U_N B_N)^{-1}U_N .                                \tag{4}
$$
Indeed at a prescribed even site set the last product of (3)
equals the Pfaffian on the occupied sites of the matrix with entries
$\mathbf1_{\tau_i\ne\tau_j}/(x_i-x_j)$ off the diagonal and zero
on the diagonal. Group positives then negatives. The Pfaffian
for $2l$ sites is then $(-1)^{l(l-1)/2}$ times a Cauchy
determinant. The orientation sign of its numerator cancels
this sign. Its denominator has one negative sign per inversion
in the grouping, cancelled on undoing the permutation.
Unbalanced signs give zero. Summing over signs independently
on each edge gives the principal Pfaffian of
$(\lambda\pi/(2N))B_N(u)$ after including the site factors.

For any invertible skew matrix $L$ and skew $T$ of the same size,
$$
 \frac{\operatorname{Pf}(L+T)}{\operatorname{Pf}L}
  =\sum_{I,\ |I|\ {\rm even}}(-1)^{|I|/2}
    \operatorname{Pf}((L^{-1})_{I,I})\operatorname{Pf}(T_{I,I}).
                                                                    \tag{5}
$$
Expand by the rows assigned to the second term. The complementary
Pfaffian identity follows by moving $I$ to the front and taking a
skew Schur complement of the other block, using
$\operatorname{Pf}(V^{-1})=(-1)^l/\operatorname{Pf}(V)$ in size
$2l$. Polynomial continuation removes the block invertibility
condition. Since every even principal Pfaffian of $S$ equals one,
(5) with $L=U_N^{-1}$ gives (4). The denominators are nonzero by
positivity.

## 2. Convergence of the background inverse

Embed Euclidean vectors isometrically as the step functions taking value $\sqrt N\,v_i$ on the cells of length $\pi/N$ in $L^2((0,\pi),d\theta/\pi)$. Extend matrices by zero on the orthogonal complement. Then $U_N$ tends in Hilbert–Schmidt norm to the operator
$$
                 (U f)(\theta)=\tfrac12\int_0^\pi
                   \operatorname{sgn}(\theta-\phi) f(\phi)\,d\phi .
$$
In particular $U f$ has derivative $f$ and opposite endpoint values.

The matrices $B_N$ are uniformly bounded in operator norm. In fact they are the entrywise product of the discrete kernel
$$
                 -\frac1{2N\sin((\theta_i-\theta_j)/2)}
                     \quad(i\ne j)
$$
with the correlation matrix
$$
 \frac{\sqrt{s_i s_j}}{\sin((\theta_i+\theta_j)/2)}
 =\frac{2\sqrt{b_i b_j}}{b_i+b_j},\qquad b_i=\tan(\theta_i/2).
$$
The latter is the Gram matrix of unit vectors $\sqrt{2b_i}e^{-b_i r}$ in $L^2(0,\infty)$, so entrywise multiplication is a compression of tensoring by identity. The discrete kernel differs by entries $O(1/N)$ from $-1/(\pi(i-j))$ off the diagonal, with zero diagonal. The latter has uniformly bounded norm by compression of the discrete Hilbert transform, whose bounded Fourier multiplier follows from $\sum_{j\ge1}\sin(j\theta)/j=(\pi-\theta)/2$.

Here and through §3 write $F$ also for the limiting inverse
operator in (7), distinguished from the exterior function by context.
Put $\phi_k(\theta)=\sqrt2\sin(k\theta)$, $s=\sin\theta$, $g_k=\phi_k/\sqrt{s}$. The strong limit $B$ of $B_N$ is specified on a dense set by
$$
 B(\sqrt{s}\,\phi_k)=\frac1{\sqrt s} L_o\phi_k
            =\tfrac12(g_{k+1}-g_{k-1}),\qquad g_0=0.              \tag{6}
$$
Here $L_o$ is the sine-basis skew tridiagonal with entries $1/2$
just below the diagonal. To see this, sample $\sqrt s\,\phi_k$ at the mesh points. The result after applying $B_N$ is the odd action of $L_N$ in Disk §2 on the sampled $\phi_k$, divided by $\sqrt{s_i}$. The shifted sine functions after this division are continuous up to the endpoints for fixed $k$, and the coefficients tend to $1/2,-1/2$. This proves convergence on the stated functions, whose span is dense by the completeness of the sine basis and positivity of $s$ in the open interval. Both $B_N$ and their adjoints thus converge strongly, with $B$ skew. Compactness of $U$ gives $U_N B_N\to U B$ in operator norm.

We claim that $I+\lambda U B$ is invertible for every real $\lambda\ge0$. By compactness it suffices to prove injectivity. If $h+\lambda U B h=0$, then $h$ is absolutely continuous with derivative in $L^2$, $h(0)=-h(\pi)$, and $h'+\lambda B h=0$. Put $v_k=\langle g_k,h\rangle$ using the real $g_k$. Test against $\sqrt s\,\phi_k$, integrate by parts, and use (6). Since
$$
 (\sqrt s\,\phi_k)'=\tfrac12\big((k+1/2)g_{k+1}
                              -(k-1/2)g_{k-1}\big),
$$
one obtains
$$
        (k+1/2+\lambda)v_{k+1}=(k-1/2+\lambda)v_{k-1},\quad v_0=0 .
$$
All even coefficients vanish. The integrable function $h/\sqrt s$ is therefore symmetric about $\pi/2$ by uniqueness of sine coefficients in $L^1$ (use the odd periodic extension). Consequently $h$ has equal endpoint values, hence both are zero. Cauchy–Schwarz applied to $h'$ now gives $h/\sqrt s\in L^2$. But the odd coefficients from this recurrence have size comparable to $|v_1|/\sqrt k$, by taking logarithms of the successive ratios. Square summability forces $v_1=0$. This proves the claim.

It follows directly that
$$
 F_N\longrightarrow F=(I+\lambda UB)^{-1}U
               \quad\text{in operator norm, indeed Hilbert–Schmidt norm}.
                                                                    \tag{7}
$$
In particular the finite inverses in (4) after multiplication by $U_N$ are uniformly bounded for each fixed $\lambda$, also locally uniformly on the nonnegative real axis.

### Identification with the endpoint Jacobi inverse

Define $G_N$ with infinitely many columns by
$$
             (G_N)_{ik}=g_k(\theta_i)/\sqrt N,\quad k\ge1,
 \qquad A_N=\lambda G_N^t F_N G_N .
$$
These products involving infinitely many indices are interpreted entrywise. Each column has Euclidean norm $\le\sqrt2 k$ since $|\sin(k\theta)|\le k\sin\theta$ on $[0,\pi]$. Thus
$$
 |(A_N)_{kl}|\le C_\lambda k l,\qquad
 (A_N)_{kl}\longrightarrow\lambda\langle g_k,F g_l\rangle .        \tag{8}
$$
Every leading even section of the limiting matrix equals $L_{\lambda,m}^{-1}$ defined below, interpreted by continuity at $\lambda=0$.

Define $L_{\lambda,m}$ as the leading section of size $m$,
even, of the skew tridiagonal with subdiagonals
$(1+(k+1/2)/\lambda)/2$, $k\ge1$. Thus
$\lambda L_{\lambda,m}=L_{{\rm lin},m}+\lambda L_{o,m}$
where $L_{\rm lin}$ has subdiagonals $(k+1/2)/2$.

To verify this, let $a_{kl}=\langle g_k,F g_l\rangle$. The matrix is skew by (7), and $a_{kl}=0$ when $k,l$ have the same parity since $U$ and $B$ both anticommute with reflection $\theta\mapsto\pi-\theta$. Now $h=F g_l$ satisfies $h'+\lambda B h=g_l$ with opposite endpoint values. The same test as above gives
$$
 \tfrac12\big((k-1/2+\lambda)a_{k-1,l}
              -(k+1/2+\lambda)a_{k+1,l}\big)=\mathbf1_{k=l}.
$$
The equations on the odd $k$ rows determine all even rows recursively, with $a_{0,l}=0$. Together with skew symmetry and the parity zeros these determine every leading even section. The ordinary inverse of the finite skew tridiagonal matrix $L_{{\rm lin},m}+\lambda L_{o,m}$ satisfies exactly these equations for odd $k<m$ and has those same symmetries. This proves the assertion, including the factor $\lambda$ in (8).

## 3. Analytic fields with a uniform subcritical bound

For real analytic even $u$ put
$$
 H(u)=\tfrac12(e^u L_o e^{-u}+e^{-u} L_o e^u)-L_o
$$
on the sine space. Here the symbol with argument $u$ denotes
a matrix, distinct from the increasing function of (1).
The integral kernel with respect to $d\phi/\pi$ is
$$
 \sin\theta\,\sin\phi\,
       \frac{\cosh(u(\theta)-u(\phi))-1}{\cos\theta-\cos\phi}.
$$
For example the same kernel without the numerator $\cosh-1$ gives $L_o$ in principal value. Indeed its action on $\sin(k\phi)$ is $\sin\theta\cos(k\theta)$, by the sine recurrence starting from
$\operatorname{pv}\int_0^\pi(\cos\theta-\cos\phi)^{-1}d\phi=0$, which follows by the tangent half-angle substitution. Alternatively apply the discrete odd action of Disk §2 to both conjugations and pass to the limit by continuous quadrature of the difference. The displayed kernel is analytic with the diagonal filled by zero and has an absolutely convergent double sine series. The apparent poles are removable since $u$ is even analytic and thus locally analytic in $\cos\theta$ also at the endpoints.

Consequently there is an **exact** sampling identity
$$
                 B_N(u)-B_N=G_N H(u) G_N^t .                       \tag{9}
$$
In fact dividing the kernel by $N\sqrt{s_i s_j}$ gives the entry on the left. Substituting into (4) gives
$$
\frac{Z_N(u)}{Z_N(0)}
=\sum_{\substack{I\subset\mathbb N_{\ge1}\ {\rm finite}\\ |I|\ {\rm even}}}
 (-1)^{|I|/2}\operatorname{Pf}((A_N)_{I,I})
                              \operatorname{Pf}(H(u)_{I,I}).       \tag{10}
$$
To verify the expansion, first retain finitely many sine columns in (9). Square the normalized Pfaffian and use the matrix determinant lemma to obtain $\det(I+A_N H(u))$ in those columns. The right side of (10) squares to the same determinant by (5), first for an invertible skew $A_N$ of even size and then for every skew matrix by polynomial continuation, adjoining a zero index if necessary. The sign is fixed by taking the perturbation initially zero and scaling it by a formal variable. For infinitely many columns pass to the limit using the bound below.

### A singular-value estimate for either parity

For a bounded operator $B$ write $\mathcal J(B)=\sup_{k\ge0}\log\|\wedge^k B\|$. In finite dimensions this is $\sum\log^+ s_j(B)$ for the decreasing singular values $s_j$. This quantity is subadditive under products and cannot increase under orthogonal compression. For a self-adjoint operator of the form identity plus a positive trace class operator it equals the logarithm of the Fredholm determinant. Only finite compressions and trace class commutators enter below.

With $h=u$ real on the circle and bounded by $A$ in
$|\Im\theta|\le\rho$, set $S_h=\sum k u_k^2/4$. Define on the
full Laurent space
$$
\mathcal A_h=\tfrac12(e^h J e^{-h}+e^{-h}J e^h),
\qquad J e_n=\operatorname{sgn}(n)e_n .
$$
This is self-adjoint and anticommutes with reflection, since $h$ is even. Thus its two opposite-parity blocks are adjoints. Each block has
$$
                     \mathcal J\le 2 S_h+C_\rho(1+A). \tag{11}
$$
For the proof write $h=g+\bar g$ on the circle with $g=\sum_{k\ge1}g_k z^k$ analytic and $\sum k|g_k|^2=S_h$. In this paragraph the bar denotes actual conjugation. The sup norm of $g$ on the unit circle is at most $C_\rho A$. Let $P$ project to nonnegative modes, $P_0$ to the constant, so $J=2P-I-P_0$. Temporarily omit $P_0$.

Conjugate $e^h P e^{-h}$ by the unitary multiplier $e^{\bar g-g}$ on the left by its inverse and on the right by itself. This gives $e^{2g}P e^{-2g}$, an oblique projection onto nonnegative modes of the form $\left(\begin{smallmatrix} I&B\\0&0\end{smallmatrix}\right)$. Therefore $\mathcal A_h$ without the $P_0$ terms is unitarily equivalent to
$$
     \mathcal B=\begin{pmatrix}I&B\\B^\dagger&-I\end{pmatrix},
\qquad \mathcal B^2=\operatorname{diag}(I+BB^\dagger,I+B^\dagger B).
$$
Here $\dagger$ denotes Hilbert adjoint. Put $T=T(e^{2g})=e^V$, $V=2T(g)$, on nonnegative modes. The upper block is
$$
 I+BB^\dagger=T T^{-\dagger}T^{-1}T^\dagger
 =e^V e^{-V^\dagger}e^{-V}e^{V^\dagger}.
$$
Indeed multiplying the projection by its adjoint compresses $e^{-2h}$ between the two analytic factors, and the compression of $e^{-2h}$ is $T^{-\dagger}T^{-1}$.

The commutator $[V^\dagger,V]$ is trace class of trace $4S_h$. This follows either by counting the entries of the Hankel square or by expanding in shifts, since $\operatorname{Tr}[(S_+^\dagger)^j,S_+^k]=k\mathbf1_{j=k}$ and the commutator trace norms are bounded by $\min(j,k)$ before the exponential coefficients. The determinant of $I+BB^\dagger$ is $e^{4S_h}$. Explicitly replace $V,-V^\dagger$ in the four exponentials by $sV,-sV^\dagger$ and differentiate. The product differs from identity by a trace class analytic function since the additive commutator is trace class. In the logarithmic derivative the constant term cancels, the coefficient of $s$ is $2\operatorname{Tr}[V,-V^\dagger]=8S_h$, and all higher terms have trace zero as iterated commutators with the first trace class commutator. Equivalently the derivative is $8sS_h$ and integration gives the claim. The expansions converge in trace norm after the constant cancellation, by the exponential series and the boundedness of the two generators.

It follows that $\mathcal J(\mathcal B)=4 S_h$ using the matching nonzero singular spectra of $B,B^\dagger$. Restoring the $P_0$ terms changes the operator by rank at most two with norm $O(e^{2A})$. The resulting $\mathcal J$ is at most $4S_h+C(1+A)$ by singular-value interlacing, or by factoring out $\mathcal B$ whose inverse has norm at most one. The two adjoint off-diagonal blocks have identical singular values above one. This proves (11).

### Uniform summation

There are three versions of (10) to consider.

1. For fixed $\lambda$ use $A_N$ as above, with the bound (8).
2. After letting $N\to\infty$, use the inverse sections of
   $L_{\lambda,m}$. Their entries are bounded by two uniformly
   for $0\le\lambda\le\infty$. Indeed after reordering by parity
   the nonzero inverse entries in absolute value are, up to
   transpose, products
   $l_{2j+1}^{-1}\prod_{r=i}^{j-1}(l_{2r+2}/l_{2r+1})$
   for the positive subdiagonals $l_k$, $0\le i\le j$.
   Use $l_{2r+2}\le l_{2r+3}$. Here $\lambda=\infty$
   means the constant subdiagonal $1/2$.
3. Require all sites occupied from the start. By the same Cauchy
   Pfaffian proof the ratio is
   $\operatorname{Pf} B_N(u)/\operatorname{Pf} B_N$. In (10)
   this replaces $A_N$ by $G_N^t B_N^{-1}G_N$. In fact
   $B_N=\operatorname{diag}(s_i^{-1/2})L_{N,o}
           \operatorname{diag}(s_i^{-1/2})$
   in grid coordinates with $L_{N,o}$ the odd block from Disk §2.
   The columns of $G_N$ after cancelling the diagonal factors
   are the sampled sine basis. They are orthonormal up to index
   $N-1$, with norm $\sqrt2$ at $N$, and all higher columns
   reduce by reflection with sign or vanish. The subdiagonals
   of $L_{N,o}$ are $(1-(k+1/2)/N)/2$ with an extra $\sqrt2$
   on the final link. The preceding product formula bounds the
   inverse entries by $C N$, and by a constant when both indices
   are less than $N/2$. The matrix in (10) thus again has entries
   bounded by $C k l$ and converges entrywise to the inverse
   sections for $\lambda=\infty$.

Here is the estimate justifying all passages. For an index set
$I$ of size $l$ let $W=\sum_{i\in I}i$. Absolute values of its
summand in (10) admit both upper bounds
$$
 \begin{aligned}
 &\exp(C l\log(2+l+W)+C A l-cW),\\
 &\exp(S_u+C(1+A)+C l\log(2+l+W)).
 \end{aligned}
$$
Constants depend on the strip and the constant in the
polynomial entry bound. For the first estimate expand both
Pfaffians. Entries of $H(u)$ are $O(e^{CA-c(i+j)})$ by
the analytic kernel, using a slightly smaller strip for
the removable quotient. For the second estimate use
$$
       H(u)=i\sin\theta\,(\mathcal A_u-J)|_{\rm odd}.
$$
By (11) any minor of size $l$ has modulus at most
$2^l\exp(2S_u+C(1+A))$. Indeed the term subtracted has
norm at most one, so the $j$th singular value of any
compression is at most one plus that of the first term.
Take the square root.

For $W>C_1l(1+A+\log(l+1))$, with $C_1$ sufficiently large,
the first bound is at most $e^{-cW/2}$, summable over all
subsets by multiplying $1+e^{-ci/2}$. In the remaining terms
$l=O(1+A)$ since $W\ge l(l+1)/2$, giving $W=O((1+A)^2)$.
Use the second bound and count the possible labels. Thus
the whole sum is bounded by
$$
       C\exp(S_u+C(1+A)\log(2+A)).                                \tag{12}
$$
The argument gives absolute uniform convergence for bounded
sources in the strip. For bounded complex sources the first
estimate alone suffices for such convergence. The limit at
fixed $\lambda$ therefore exists by (8). The two routes to
$\lambda=\infty$ give the same generating function.

For fixed finitely many indices, these moment generating functions
give convergence in distribution and of all moments. Use (12)
for tightness and exponential integrability and uniqueness of
the limiting moment generating function. There is also a
uniform bound, for fixed $r>1$ and $0<d<r^2$,
$$
                 \mathbb E\exp\left(d\sum_{k\ge1}
                        r^{-2k}X_k^2\right)\le C_{d,r}.            \tag{13}
$$
The constant may additionally depend on $\lambda$ in case 1,
and is uniform in case 2. To see this use independent standard
real Gaussians $Z_k$ and take $u_k=\sqrt{2d/k}\,r^{-k} Z_k$,
first with finite cutoffs. The Gaussian average of the
generating function is exactly the corresponding expectation.
Here $S_u=(d/2)\sum r^{-2k}Z_k^2$ and on a sufficiently small
strip $A^2\le C\sum e^{-c k} Z_k^2$ by Cauchy–Schwarz.
The second term in the exponent of (12) can be absorbed in
$\epsilon A^2+C_\epsilon$. Choose $\epsilon$ so small that
every coefficient of $Z_k^2$ is strictly below $1/2$.
The sum of coefficients is finite, so the Gaussian averages
are bounded uniformly, proving (13).

## 4. Identifying the limiting Gaussian

Let $u$ be an even trigonometric polynomial of mean zero
and insert a scalar variable in front of it. At any fixed
order the matrix $H(u)$ is supported in a finite leading
corner by its kernel in §3. Indeed $u$ is a polynomial in
$x$ and every positive-order numerator is divisible by
$x-y$. Thus at $\lambda=\infty$ the limiting series (10)
at this order is
$$
          \frac{\operatorname{Pf}(L_{o,m}+H(u)_m)}
                  {\operatorname{Pf}(L_{o,m})}                     \tag{14}
$$
for every sufficiently large even $m$.

Here is a direct check of (14) by the full circle ensemble.
Take all $N$-subsets of the $2N$ roots of $-1$, with weight
the squared Vandermonde modulus. Use the even source $u$,
so the statistic is $\sum_i\tau_i u(\theta_i)$ where $\tau_i$
is the number selected from the pair minus one. Centering is
zero for the frequencies considered, by cosine orthogonality.
Write $A,B$ for the two matrices of Disk (1),
$\Sigma_{ii}=(-1)^i$ and $\widetilde B(u)_{ij}
=B_{ij}\cosh(u(\theta_i)-u(\theta_j))$. The generating function
is
$$
             \frac{\operatorname{Pf}(A+\Sigma\widetilde B(u)\Sigma)}
                       {\operatorname{Pf}(A+\Sigma B\Sigma)} .
$$
Indeed use the factorization of the circular weights in Gates §1
with $a_i=\tan(\theta_i/2)$. On the split sites the sign sum
gives the Pfaffian of $A$ after extracting two per site.
On the occupied sites the opposite-charge Cauchy Pfaffian
from §1 applies with increasing coordinates $a_i^2$,
giving after the same extraction a Pfaffian with entries
$2a_i a_j\cosh(u(\theta_i)-u(\theta_j))/(a_j^2-a_i^2)$.
These are $-\widetilde B(u)_{ij}$. The shuffle sign moving
a set of $2l$ indices to the front is $(-1)^{l+\sum i}$,
accounting for the minus signs and the two $\Sigma$ factors.
The Pfaffian expansion gives the ratio.

Conjugate the two matrices by $\Sigma$ and divide by $-N$.
In the sine basis of Gates §4 the unperturbed matrix is then
exactly $L_{o,N}$ with its final link multiplied by $\sqrt2$.
The two subdiagonals add as
$(k+1/2)/(2N)+(1-(k+1/2)/N)/2$. The perturbation has exactly
the sampled kernel of $H(u)$. At the fixed Taylor orders
this gives the same finite leading corner by discrete sine
orthogonality. Its Pfaffian ratio agrees with (14) since the
unperturbed tail has even size and connects to the leading
even section by just one link, which cannot occur in a
perfect matching.

Finally the generating function of this full ensemble is
$\exp(\sum k u_k^2/4)$ at every fixed order once $N$ is large.
Indeed Fourier orthogonality gives the discrete Gram determinant
of the monomials with weight $e^u$. At fixed order it equals
the continuous one since frequencies added by $u$ have bounded
range and monomial differences have magnitude below $N$.
In the Schur expansion of Disk §7 use $g_k=u_k/2$.
The length cutoff disappears at each fixed order since the
specialized power sums have bounded frequency, so total
partition size is bounded by frequency times Taylor order.
The Cauchy identity then gives the displayed exponential.
Thus the limiting $X_k$ at infinite activity are independent
centered real Gaussian variables of variance $1/2$.

## 5. Putting the interior map back

Fix $R>1$. In the notation of Gates write $C$ for the
Grunsky matrix of $F/R$ and $K=C(I-C)^{-1}$. Then
$\|C\|<1$ by Disk §8. For $w_{i,k}=\cos(k\theta_i)/\sqrt k$,
Gates (8) gives
$$
 e^{-(w_i-w_j)^t K(w_i-w_j)}
   =\left(\frac{H'(x_i)H'(x_j)(x_i-x_j)^2}
                   {(H(x_i)-H(x_j))^2}\right)^{1/4}.
$$
All pairings converge absolutely by the exponential decay of
$K$ in both indices. Since $X=\sum_i\tau_i w_i$ and the total
charge vanishes, the ratio of (1) to (3) is precisely
$\exp(-X^t K X)$. Also
$$
       D_x=X_1,\qquad D_{2\gamma-Rx}=R(e_1+2Ce_1)^tX.             \tag{15}
$$

The fixed-$R$ change of measure is valid in all limits above.
Indeed $K\ge C$ and $C=\Lambda C_0\Lambda$ for
$\Lambda_{nn}=r^{-n}$ with $1<r<R$, $\|C_0\|\le1$.
We have $\exp(-X^t K X)\le\exp(\|\Lambda X\|^2)$. Both
$K=C+C(I-C)^{-1}C$ and $C$ have the same exponential factors
up to a bounded middle operator. For $1<r_0<r$ the error in
cutting the quadratic after the first $m$ indices is at most
$O((r_0/r)^m\sum r_0^{-2k}X_k^2)$, with the analogous
linear estimate in (15). Apply (13) at $r_0$ with $d>1$
to absorb the marks and errors. The limiting denominator
is positive since the quadratic is finite almost surely.

At infinite activity the change of measure on the independent
Gaussian sequence gives covariance
$(I+K)^{-1}/2=(I-C)/2$. This follows in finite sections by
completing the square and then by the same truncation estimates.
Using $C_{11}=1/(8R^2)$,
$$
 \begin{aligned}
 \lim_{\lambda\to\infty}\mathcal V_\lambda(R)
 &=\tfrac12(R^2-1/8)
        +\tfrac12R^2 e_1^t(I-C)(I+2C)e_1\\
 &=R^2(1-(C^2)_{11}).
 \end{aligned}
$$
By the area theorem this is the normalized area enclosed by
$F$. The domains decrease to $M$ as $R\downarrow1$, which
proves (2).

For the unit disk comparison replace the fixed coefficient
$1/8$ by zero, put $\Psi(w)=w$, and use $\gamma(x)=R x$,
$H(x)=x$. From (14) with $L_{\lambda,m}$ in place of $L_{o,m}$
the variance of $X_1$ at finite activity tends to
$\lambda/(2\lambda+3)$. In detail, multiplication by $\cos\theta$
on the sine space is $(S+S^t)/2$ for the unilateral shift $S$,
whereas $L_o=(S-S^t)/2$. Their commutator is the projection
on index one divided by two. The second derivative of $H(u)$
at $u=t\cos\theta$, $t=0$, therefore changes only the first
link by $1/4$. Divide by $(1+3/(2\lambda))/2$ to obtain the
variance. Thus both orders of limits give one on the circle.
