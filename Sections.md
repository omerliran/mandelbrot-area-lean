# Positive Gaussian sections and the two root targets

Informal argument for review, 28 December 2026. The determinant in §5 also occurs in [CollisionDeterminant](CollisionDeterminant.md) §3. Here we use the whole rectangular multiplication matrix for a singular-value count, bound a derivative at one target uniformly in its phase and extract a single integer degree from a sum of squares. Write $dm=dA/\pi$, $P_0(z)=z$, $P_{n+1}(z)=P_n(z)^2+z$, $a=m(M)$. In this note $P$ is any polynomial of degree $D$ and $t>0$. Normalize the monomial basis to be orthonormal for the Gaussian weight $e^{-t|z|^2}dm(z)$. Write $A$ for multiplication by $P$ on polynomials of degree less than $N$, with all $N+D$ output coefficients retained. Then
$$
      A_{ij}=[z^{i-j}]P\,\sqrt{\frac{i!}{j!t^{i-j}}}
       \quad(0\le i<N+D,\ 0\le j<N).
$$
The regularized inverse in this space costs a dimension error of at most $D$, uniformly in its regularization. There is a parallel bound for a determinant of the original shifted roots, including arbitrarily close pairs.

## 1. Exact finite dimension error

For $s>0$, set
$$
   L(s)=\operatorname{Tr} s(sI+A^*A)^{-1},\qquad
   \rho_l(z)=t e^{-t|z|^2}\sum_{j=0}^{l-1}\frac{(t|z|^2)^j}{j!}.
$$
Then
$$
 \boxed{\displaystyle
 0\le\int_{\mathbb C}\frac{s}{s+|P(z)|^2}\rho_{N+D}(z)\,dm(z)-L(s)
         \le D.}                                                    \tag{1}
$$
Indeed take an orthonormal basis of the $N$-dimensional graph consisting of pairs $(\sqrt{s} f,P f)$, with $\deg f<N$. The diagonal density of this basis is
$$
   K(z)=e^{-t|z|^2}(s+|P(z)|^2)\sum_j |f_j(z)|^2 .
$$
Its integral is $N$ and $K(z)\le\rho_{N+D}(z)$. For the upper bound, at each $z$ all value vectors are in the same complex line. Project them onto the unit vector of that line and use the squared norm of the evaluation functional on pairs in the ambient space. The density for just the first coordinate has integral $L(s)$ by the Gram matrix formula. Thus
$$
 L(s)=\int_{\mathbb C}\frac{s K(z)}{s+|P(z)|^2}\,dm(z).
$$
Now use $\int\rho_{N+D}\,dm=N+D$. This proves (1), including the sign.

For rational $t,s$ and rational polynomial coefficients the trace is rational. Removing normalization on the monomials replaces Euclidean adjoints by adjoints using their diagonal Gram matrices with entries $j!/t^{j+1}$. In particular the Gaussian sections use only finite arithmetic.

## 2. The ordinary area and a sharp cutoff

Use $P=P_n$, $D=2^n$, $t/D\to\infty$, $N=\lceil 9t\rceil$, $s\to\infty$, $\log s=o(D)$. Then
$$
 \boxed{\displaystyle
    \lim_{n\to\infty}\frac{L(s)}t=a,\qquad
    \lim_{n\to\infty}\frac{\#\{\sigma_j(A)^2\le s\}}{t}=a .}          \tag{2}
$$
For the first limit, $\rho_{N+D}/t\le1$ tends to one throughout $|z|\le2$ by the elementary concentration of a Poisson variable. On $M$ the scalar fraction in (1) tends to one by boundedness. In the exterior it tends to zero by escape. For $|z|\ge3$ we have $|P_n(z)|\ge2(|z|/2)^D$ by induction. Thus the tail is integrable and vanishes in the limit. Apply (1) and divide by $t$.

For the second limit write $B$ for the count. For positive $s$,
$$
 L(\sqrt{s})-N/\sqrt{s}\le B\le(1+1/s)L(s^2).
$$
These are the scalar inequalities for the two smooth tests at each singular value. Both have the limit just proved. In particular one can take $t=D(n+1)$ and $s=(n+1)^2$.

## 3. The full Gaussian space

Suppose $D\ge2$. The trace $L_N(s)$ increases with $N$ to the trace $L_\infty(s)$ of the corresponding operator on the whole space of entire functions square integrable against the Gaussian weight. To see this, use the graph in §1. Entire functions with $P f$ square integrable have Taylor partial sums converging in the graph norm since $1+|P(z)|^2$ is comparable to $1+|z|^{2D}$ and the latter weight is radial. The increasing projections therefore converge strongly to the projection onto the full graph. Taking the trace of its first diagonal block gives the assertion by monotone convergence. In particular
$$
 0\le \int_{\mathbb C}\frac{s}{s+|P(z)|^2}\,dm(z)-\frac{L_\infty(s)}t
       \le\frac Dt.                                                 \tag{3}
$$
The [half-degree estimate](Half.md) improves this error bound to strictly less than $D/(2t)$, with monotone bounds from both sides. The integral is finite since $D\ge2$. In differential notation this trace is
$$
 L_\infty(s)=\operatorname{Tr}\ s\left(s+\bar P(\partial_z/t)P(z)\right)^{-1},
$$
where $\bar P$ conjugates coefficients and the positive product has the closed quadratic form $\|P f\|^2$. Indeed the adjoint of multiplication by $z$ is differentiation divided by $t$ on the Gaussian monomials.

## 4. A class with an explicit summation

For $P(z)=z^D$, $D\ge2$, (3) reads
$$
 0\le \frac{\pi s^{1/D}}{D\sin(\pi/D)}
       -\frac1t\sum_{j\ge0}\frac{s t^D}{s t^D+(j+1)\cdots(j+D)}
 \le D/t.                                                          \tag{4}
$$
The matrix is diagonal after taking the positive product. The planar integral follows by radial integration and the beta integral. In this case a direct bound also follows from $j^D\le(j+1)\cdots(j+D)\le(j+D)^D$ and an integral comparison for decreasing functions.

At even $D$ this full trace itself admits a finite trigonometric expression for generic positive $s,t$. Let
$$
 B(x)=s t^D+\prod_{k=1}^D(x+k)
$$
have simple roots. Then
$$
 \boxed{\displaystyle
    2 L_\infty(s)+D=-\pi\sum_{B(r)=0}
                    \frac{s t^D\cot(\pi r)}{B'(r)}.}                \tag{5}
$$
Indeed $B(-D-1-x)=B(x)$. The terms of the two-sided integer sum for $-D\le j\le-1$ are each one, and none of the roots is an integer. Partial fractions followed by the symmetric cotangent sum give (5). In particular the right side uses only algebraic numbers, $\pi$ and trigonometric operations when $s,t$ are rational. The generic assumption is only to keep the formula for the residues short.


## 5. Shifted roots without a separation assumption

Now use $p=P_n-T$ with $T=R e^{i\theta}$, $R\to\infty$, $\log R=o(D)$. Define
$$
      g(z)=\frac{T}{T-P_n(z)},\qquad
      \varepsilon_n=\|g-\mathbf1_M\|_{L^1(dm)} .
$$
Then
$$
 \varepsilon_n\longrightarrow0 \quad\text{uniformly in }\theta,\qquad
 \int_{\mathbb C}\Re g\,dm
    =\frac12\,\partial_{\log R}\sum_{p(\lambda)=0}|\lambda|^2 .       \tag{6}
$$
Here and below $n$ is large enough that $D>2$ and all roots are simple. The right side of (6) therefore tends to $a$. In particular integrating at a fixed angle from $R$ to $2R$ gives the original shifted root difference, divided by $2\log 2$.

For the first claim, pointwise convergence follows from boundedness and escape, with a common integrable tail from §2 since $\log R=o(D)$. The only issue is uniform integrability near poles. In exterior parameter coordinates $z=\Psi(\zeta)$ use $|P_n(\Psi(\zeta))-\zeta^D|\le3$ from [OrbitSamples](OrbitSamples.md). About each root $\zeta_0$ of $\zeta_0^D=T$ take the disk of radius $|\zeta_0|/(2D)$. These are disjoint and outside the closed unit disk eventually. Their boundaries satisfy $|\zeta^D-T|\ge c R$ with a fixed $c>0$ by uniform convergence of $(1+w/D)^D$ to $e^w$ on $|w|=1/2$. Rouché gives one simple solution in each disk for $P_n(\Psi(\zeta))=y$, whenever $|y-T|<cR/2$. By degree these are all roots. This gives disjoint holomorphic inverse branches $z_i(y)$, with images in $|z|<3$ by escape.

The subharmonic density $\sum_i |z_i'(y)|^2$ has integral at most nine against $dm(y)$ in this target disk. Monotonicity of its disk averages gives
$$
         m\{|P_n-T|<\eta R\}\le C\eta^2\qquad(0<\eta<c/2).
$$
Thus the tails of $|g|$ are uniformly integrable on compact sets, proving the claim. Finally
$$
       g(z)=-\sum_{\lambda}\frac{v_\lambda}{z-\lambda},
         \qquad v_\lambda=T/p'(\lambda)=\partial_{\log R}\lambda .
$$
Integrate on a disk about zero containing all roots. The integral of $1/(z-\lambda)$ against $dm$ there equals $-\bar\lambda$ by the angular mean. This proves (6).

Let $A_T$ denote the rectangular multiplication matrix for $p$. Then
$$
 \boxed{\displaystyle
 \left|\frac1{2t}\partial_{\log R}\log\det(A_T^*A_T)-a\right|
   \le \varepsilon_n+\frac Dt+
         \int_M(1-\rho_{N+D}/t)\,dm .}                              \tag{7}
$$
Indeed choose a basis $f_j$ of the input such that the $p f_j$ are orthonormal at the current $T$. Differentiate the Gram determinant with this change of basis held fixed. Since $\partial_{\log R}(p f_j)=g\,p f_j$ the derivative divided by $2t$ equals
$$
      \int_{\mathbb C}\Re g(z)\,\frac{K_p(z)}t\,dm(z),\qquad
      K_p=e^{-t|z|^2}\sum_j|p f_j|^2 .
$$
We have $0\le K_p\le\rho_{N+D}\le t$ and $\int(\rho_{N+D}-K_p)\,dm=D$. This proves (7) with no estimate on individual spacings or inverse Gram matrices. Thus again it suffices to use $N=\lceil 9t\rceil$ and let $t/D\to\infty$ at any speed.

## 6. A finite positive sum

Write $\Lambda=(\lambda_i)_{i=1}^D$ for the roots, $\Delta(\Lambda)$ for their Vandermonde, $h_k=k!/t^{k+1}$, $E_l(x)=\sum_{k<l}x^k/k!$. Put
$$
 \begin{aligned}
 H_N(T)&=\frac{\prod_{k<D}h_k}{\prod_{k=N}^{N+D-1}h_k}
                     \det(A_T^*A_T)\\
       &=\left(\prod_{k<D}\frac{k!}{t^k}\right)
           \frac{\det[ E_{N+D}(t\lambda_i\bar\lambda_j)]_{i,j}}
                {|\Delta(\Lambda)|^2}.                              \tag{8}
 \end{aligned}
$$
To see the second equality take the unnormalized coefficient matrix $B$ of multiplication by $p$. Its annihilator has rows $(\lambda_i^k)_{0\le k<N+D}$. Complementary maximal minors of these matrices are proportional up to the permutation sign, by taking exterior products of bases of the image and its annihilator. The minor of $B$ in the last $N$ rows is one by monicity and its complement is the Vandermonde. The squared minor in rows $I$ gains the factor $\prod_{k\in I}h_k/\prod_{k<N}h_k$ in $A_T$. Cauchy-Binet on both sides gives (8). Sending $N\to\infty$ at fixed $n,t,T$ gives the corresponding exponential determinant, also after differentiation, by local convergence at simple roots. The last term in (7) then vanishes.

In the finite case index the $D$-element complements by their decreasing levels $m_i=\nu_i+D-i$ with $N\ge\nu_1\ge\cdots\ge\nu_D\ge0$. The alternant ratio for these levels is, up to sign, the Schur polynomial $s_\nu(\Lambda)$. It is a polynomial in $T$ over the integers, since $p$ is monic with coefficients in $\mathbb Z[T]$. Write $c_{\nu,k}=[T^k]s_\nu(\Lambda)$. Averaging (8) gives
$$
 \begin{aligned}
 Z_N(R)&=\int_0^{2\pi} H_N(R e^{i\theta})\,\frac{d\theta}{2\pi}
       =\sum_{\nu,k} W_{\nu,k},\\
 W_{\nu,k}&=\frac{t^{|\nu|} R^{2k}|c_{\nu,k}|^2}
                       {\prod_{i=1}^D\prod_{j=1}^{\nu_i}(D+j-i)} .
                                                                    \tag{9}
 \end{aligned}
$$
Indeed the weights in (9) follow by expanding the determinant by minors and taking the constant Fourier term of each squared alternant ratio. The last elementary symmetric coordinate is $\pm T$ and the others are constant. Homogeneity and the full-column factor $\prod_i\lambda_i^{\nu_D}$ give
$$
           W_{\nu,k}>0\ \Longrightarrow\ \nu_D\le k\le |\nu|/D.
$$

Normalize these nonnegative rational weights for positive rational $R,t$ to a probability distribution. Under the simultaneous assumptions of (7) with $N=\lceil9t\rceil$ and $D=o(t)$,
$$
 \boxed{\displaystyle
     \frac{\mathbb E k}t\to a,\qquad
     \limsup\frac1{t\log R}
       \log\Pr\big\{|k/t-a|\ge\delta\big\}\le-2\delta
                       \qquad(\delta>0).}                           \tag{10}
$$
The logarithmic derivative of $Z_N$ in $R$ equals $2\mathbb E k$. It is the weighted average of the logarithmic derivative of $H_N$ with positive weights, so (7) applies. The convergence is uniform on replacing $R$ by $R e^u$ for $|u|\le(1-\eta)\log R$ with any fixed $0<\eta<1$, as every such sequence still satisfies the hypotheses. Integrate the derivative estimate to obtain
$$
    \log\mathbb E e^{2u(k-ta)}
          =\log Z_N(R e^u)-\log Z_N(R)-2uta=o(t\log R)
$$
at each endpoint of this interval. Markov's inequality with both signs followed by $\eta\downarrow0$ proves (10).

The integer $k$ now measures a single degree of the dependence on the target. Formula (10) locates the area in a positive finite sum. The coefficients inside each square can still have cancellations. Evaluating their typical degree independently for the iterated quadratic, or summing the trace in §3 as in §4, remains open.

## 7. A single optimal coefficient and rare events

One can replace the mean in (10) by the degree $k$ of a single term of maximum weight in (9). There are at most $(N+1)\binom{N+D}{D}$ terms, with log count $o(t)$ since $D=o(t)$ and $N=O(t)$. Thus every maximizer has $k/t\to a$. This remains true for all terms within a factor $\exp(o(t\log R))$ of the maximum by (10).

There is also a local version, even after conditioning on a potentially very rare event. Take integers $0\le l\le u\le N+D$ with $u-l\ge D$, $l/t\to b$, $u/t\to c$. Keep precisely those diagrams whose $D$ levels $m_i$ are **all** in $[l,u)$. In the conditional law, or for a single maximizing term subject to this constraint,
$$
 \boxed{\displaystyle
        (k-l)/t\longrightarrow m\{z\in M:b<|z|^2<c\}.}              \tag{11}
$$
Indeed all rows below $l$ and from $u$ onward are forced into the $N$-row minor of $B$ in (8). The first $l$ rows use only the first $l$ columns, with triangular determinant $(-T)^l$ since $P_n(0)=0$. The last $N+D-u$ rows use only the last $N+D-u$ columns, with triangular determinant one by monicity. Expanding these two blocks leaves a minor of multiplication by $p$ on monomials of indices $l,\ldots,u-D-1$, with output indices $l,\ldots,u-1$.

All factors from the forced rows are common, contributing exactly the shift $l$ in the target degree. For the remaining matrix (7) uses the ambient density $\rho_u-\rho_l$ instead of $\rho_{N+D}$. In fact the proof gives a difference from $\int_M(\rho_u-\rho_l)dm/t$ bounded by $\varepsilon_n+D/t$, since the same codimension $D$ is lost. The two Poisson tails now select the annulus in (11) almost everywhere. Repeating the logarithmic derivative and maximum-term argument proves (11) with no lower bound on the original probability of the restriction.

For a distinct approach that permits **local** row exchanges in place of a global maximizing term, see [Pivots](Pivots.md). [Exact arithmetic checks](check_sections.py) test the finite identities. The remaining question is how to predict the selected degree, or the density of a suitable selection of rows, directly from the recurrence.
