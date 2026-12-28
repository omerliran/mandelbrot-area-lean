# An explicit phase for the pair logarithm

Informal proof for review, December 28, 2026. Use the sign coding, exterior maps and measures of [LinearCuts](LinearCuts.md) and [PairLog](PairLog.md). The application to the area appears in §5 and [Spectrum](Spectrum.md) §7. The [exact checks](check_spectrum.py) also cover the intervening [change of exponent](Twist.md). A finite evaluation of the area is open.

Take $w=e^{it}$ on the boundary, $c=\Psi(w^2)$ and $s_j(u)=\operatorname{sgn}\sin(2^j u-t)$. Let $e_S$ be the Walsh product on a nonempty finite subset $S\subset\mathbb N_0$, with the indices in increasing order. Work on the mean-zero space of the fair signs. Almost every $t$ identifies this space unitarily with the mean-zero angular space by $U_t e_S=\prod_{j\in S}s_j$.

In these coordinates the inverse angular derivative is $A-A^*$ with an explicit real matrix $A$. Its entry in row $S$, column $T$ vanishes unless $S$ is a proper initial segment of $T$. Define $\Sigma$ by the pair gap logarithm in PairLog §2, with one independent sign variable for each argument of its kernel,
$$
 \Sigma(w)= (\log 2)\operatorname{diag}(2^{-\max S})-L(w).
$$
This is a symmetric Hilbert-Schmidt valued function holomorphic at infinity and in the exterior. The main formula is
$$
 \boxed{\quad M(t)=\Sigma(e^{it})+i A(t),\qquad
 U_t M(t) U_t^* e^{inu}=
  \begin{cases}
   n^{-1} F_{n,c}(\psi_c(e^{iu})) & n>0,\\
   0 & n<0 .
  \end{cases} \quad}                                                \tag{1}
$$
Here $F_{n,c}$ is the monic dynamical Faber polynomial with $F_{n,c}(\psi_c(z))=z^n+O(z^{-1})$. This splits a family with fixed eigenvalues into an analytic symmetric part and an explicit purely imaginary triangular part.

## 1. The code and the kernel

Write $a=t/\pi\bmod 1$. The last of $N$ signs cuts the circle into $2^N$ equal intervals with endpoints $i+a$ in units $\pi/2^{N-1}$. Earlier cuts $k$ levels back, $1\le k<N$, occur in intervals with left index
$$
                  i=\lfloor(2^k-1)a\rfloor\pmod {2^k}.
$$
If $(2^k-1)a$ is an integer, these cuts split no intervals. This saves a fixed positive fraction of unsplit intervals at all sufficiently large $N$ since $\sum_{k\ge1}2^{-k}=1$. An overlap between any two of the occupied residue classes also saves a fixed positive fraction. In the absence of either event for all $k$, the class at $k$ would have to be $2^{k-1}-1\bmod 2^k$ by induction. Indeed only this class and $2^k-1$ are still free and the latter is too large. The inequalities force $a=1/2$.

Thus for $a\ne1/2$ the limsup of the sets of unsplit intervals has positive measure. Each such interval fills a whole sign cylinder modulo endpoints by independence and equality of the measures. A second point with this finite code outside the countable cut set would have a neighborhood with that code, so must belong to the same interval. Points in the limsup away from the cuts are uniquely coded by shrinking lengths. Almost every angle eventually enters the limsup by ergodicity of doubling. The preceding lifts are uniquely selected by their signs. This gives a measurable inverse, for example by taking the first tail which belongs to infinitely many such unsplit cylinders and then lifting. At $a=1/2$ the angles $u$ and $-u$ do have the same code.

For the symmetric kernel $L$ take the log of $(Z_\sigma-Z_\tau)/(\xi(2w)^{1-b})$ with value zero at infinity, as in PairLog. Estimate (2) there gives a square-summable Hilbert-Schmidt series. The kernel has zero conditional mean in either variable. The equilibrium potential is zero on the filled set, the conditional mean of $1-b$ is zero, and hence the real part of the mean vanishes. Holomorphy and the normalization at infinity give the assertion. This also follows after projection to each finite set of Walsh coordinates in the other variable.

## 2. Lifting the log phase

For independent angular variables $u,v$ put
$$
\begin{aligned}
 p_j&=s_j(u)s_j(v),\qquad I_j=\prod_{k<j}(1+p_k)/2,\qquad
 b=\min\{j:p_j=-1\},\\
 \eta_j(u)&=\pi/2-((2^j u-t)\bmod\pi),\\
 R_0(u,v)&=\sum_{j\ge0}I_jp_j=b-1,\\
 S_0(u,v)&=\frac12\sum_{j\ge0}I_jp_j(\eta_j(u)+\eta_j(v)).
\end{aligned}
$$
Each sum stops at the first disagreement and belongs to $L^2$ by the geometric law. Define the kernels
$$
 D(u,v)=-\log|e^{iu}-e^{iv}|,\qquad
 G(u,v)=\sum_{j,k\ge1}A_{jk}(c)e^{-iju-ikv},
$$
with $A_{jk}(c)$ as in PairLog §3, unrelated to the matrix $A(t)$. We claim the following full complex identity, without any undetermined multiples of $2\pi i$,
$$
     U_t L(e^{it}) U_t^*
            =(\log2)R_0-D+iS_0-G .                                  \tag{2}
$$

Take $w=R e^{it}$, $R>1$, and use the unbroken rays $z_R(\rho,u)$ of LinearCuts §2, at parameter $\Psi(w^2)$. We discard ties, all equalities after finitely many doublings, and all pairs with identical infinite codes. Write $\Lambda_R$ for the value at $\rho=1$ of
$$
  \log\frac{z_R(\rho,u)-z_R(\rho,v)}
                  {\rho(e^{iu}-e^{iv})}
$$
continued from zero at $\rho=\infty$. The limit exists because the difference tends to a nonzero value at the landing. At level $j$, take the log of the corresponding sum or difference divided by its leading term, replacing $\rho$ by $\rho^{2^j}$ and both angles by their $2^j$ multiples. These logs exist also for sums by oddness and the exceptions already discarded. They vary continuously with $R$ by the small disjoint sublevel neighborhoods in LinearCuts §2, which give uniform control of the final portion of each ray locally in $R$.

By the difference of squares identity, $\Lambda_R$ equals the difference log at level $b$ minus the sum logs at $j<b$. This holds with the branches fixed at infinity. In each log used here the two signed rays being **added**, after negating the second one in the difference case, start in the same half-plane relative to the line of direction $e^{it}$. For large $R$ each ray stays in this open half-plane. To see this, in coordinates rotated by $-t$ the model
$$
       \sqrt{r^2e^{2i\alpha}-R^2},\qquad \alpha=2^ju-t,\quad r=\rho^{2^j},
$$
taken asymptotic to $r e^{i\alpha}$, has imaginary part of the sign of $\sin\alpha$ and of magnitude at least $c_\alpha(r+R)$ when $\sin\alpha\ne0$. This follows by continuity on the compactified ratio $r/R$, with the two endpoint limits included. The uniform relative error is $O_\alpha(1/R)$ by LinearCuts. The same argument applies to $v$ and the sign reversal.

Thus at each level used, the imaginary part of the corresponding log tends to $(\eta_j(u)+\eta_j(v))/2$ as $R\to\infty$. Indeed the initial sum of the two unit directions has the average argument in their shared half-plane and the terminal sum tends in direction to its midpoint. The total tends to $-S_0$. Its real counterpart follows from the leading gap and bare denominator. The normalized exterior log $L(w)$ has limit zero and is continuous on this radial path. Matching the exponentials, and using the phase just computed at infinity to fix the integer, gives
$$
 \Lambda_R=(1-b)\log(2R)+D-iS_0+
            L(R e^{it},s(u),s(v)).                                 \tag{3}
$$

As $R\downarrow1$ the right side tends in joint $L^2$ to the expression with $R=1$, by the isometry for two signs and the Hilbert-Schmidt expansion. We verify separately that the left side tends in probability to $-G$.

First stop at $\rho=e^h$ with $h>0$. Once $R<e^h$ one is in the univalent chart above the highest critical level. For almost every $t$ the stopped normalized log converges to the log for $\psi_c$ at radius $e^h$, by continuity on the radial path including infinity. As $h\downarrow0$ the latter tends to $-G$ in joint $L^2$ by PairLog §3. In particular the squared norms of $G$ are bounded uniformly by the continuous second moment on the compact parameter set.

To compare stopped and terminal logs, the proof of LinearCuts (5) gives
$$
   \int \sup_{1\le \rho\le e^h}
       |z_R(\rho,u)-z_R(1,u)|^2\,\frac{du}{2\pi}\le C h
$$
uniformly near $R=1$, since Cauchy-Schwarz uses the full interval on the right. The terminal gap has uniformly small probability of modulus below $\delta$ as $\delta\downarrow0$ by the disk estimate of PairLog §1. Outside this event, if both motions are at most $\epsilon\delta$ for $\epsilon<1/4$, the log variation is at most $4\epsilon+h$ by using the single log branch near one for the gap ratio. This proves the convergence in probability by first choosing $\delta$ small and then $h$ small. Taking the limit in (3) proves (2).

## 3. The real triangular term

Define $A$ by giving its adjoint in the angular realization,
$$
 (U_t A^* U_t^*)(u,v)=\sum_{j\ge0} I_jp_j\,\eta_j(u).
$$
The kernel $I_jp_j$ is $2^{-j}$ times the projection onto the span of products with maximum index $j$. Indeed expand the product defining $I_j$. This proves that $U_t^* R_0 U_t=\operatorname{diag}(2^{-\max S})$ and
$$
 U_t A^* e_S=2^{-j}\eta_j\cdot U_t e_S,\qquad j=\max S .
$$
Now $\eta_j$ has mean zero and is a function of $2^{j+1}u$ modulo $2\pi$. By §1 it is a function of signs strictly after $j$. Thus $A^*$ extends a Walsh word strictly at the end. Its squared Hilbert-Schmidt norm is $(\pi^2/12)\sum_{j\ge0}2^{-j}=\pi^2/6$. Also $U_t(A+A^*)U_t^*=2S_0$.

For $-\pi<d<\pi$ with $d\ne0$ put $K(d)=\pi\operatorname{sgn}(d)-d$ and extend periodically. Let $d_j$ be the representative of $2^j(u-v)$ in that interval. At every $j<b$, $\eta_j(v)-\eta_j(u)=d_j$ since the two angles belong to the same half-circle. At $j=b$ the difference is $-K(d_b)$ by the opposite half-circles. Therefore the kernel of $U_t(A-A^*)U_t^*$ is
$$
     \sum_{j<b}d_j+K(d_b)=K(u-v),
$$
since $K(d)=d+K(2d)$ on the stated interval away from ties. Convolution with $K$ is precisely the mean-zero inverse derivative, with multiplier $1/(in)$ at frequency $n$.

By (2) and the symmetric part of $A$ we obtain
$$
      U_t M U_t^*=D+\tfrac i2\partial_u^{-1}+G .
$$
The first two terms have total multiplier $1/n$ for $n>0$ and zero for $n<0$. For $n>0$,
$$
       F_{n,c}(\psi_c(z))=z^n+n\sum_{j\ge1} A_{jn}(c)z^{-j}.
$$
Indeed the coefficient of $v^{-n}$ in $\log((\psi_c(v)-y)/v)$ is $-1/n$ times a monic polynomial in $y$. Substitute $y=\psi_c(z)$ and separate the bare logarithm of $1-z/v$ to get the stated expansion, proving that this polynomial is the required one. This proves (1).

## 4. Analytic eigenvectors and a fixed input

For $n>0$ put $x_n(w)=w^{-n} F_{n,\Psi(w^2)}(X(w,\sigma))$, with $X$ as in LinearCuts. This vector is holomorphic at infinity and bounded in the exterior for fixed $n$. The coefficients of $F_{n,c}(y)$ use only monomials $c^j y^k$ with $2j+k\le n$, directly by the log expansion above and the dynamical Laurent recurrence. At the boundary
$$
       M x_n=x_n/n,\qquad
       iA x_n=(1/n-\Sigma)x_n.                                     \tag{4}
$$
In particular, although $A$ is time dependent and real, $A x_n$ has only nonpositive time frequencies. The zero time coefficient of $x_n$ is obtained by taking the scaled dynamical inverse $\sqrt{z^2-1}$ and evaluating its Faber polynomial at $i\sigma_0$. For $n=2j+1$ this gives
$$
    x_{2j+1}(\infty)=i\sigma_0\,p_j,\qquad p_j=4^{-j}\binom{2j}{j},
$$
by taking the polynomial part of $(y^2+1)^{j+1/2}$ and using the alternating partial binomial sum.

For the single input $e_{\{0\}}=\sigma_0$, the Fourier series of $\operatorname{sgn}\sin(u-t)$ gives for integer $q\ge1$
$$
      M^q\sigma_0=\frac{2}{\pi i}
                     \sum_{j\ge0}\frac{x_{2j+1}}{(2j+1)^{q+1}} .   \tag{5}
$$
For $q=1$ this uses (1) and then one iterates (4). The series converges in joint $L^2$ since $\|x_n\|_2^2\le1+n$. Indeed $\sum k|\beta_{nk}|^2\le n$ for the negative coefficients of $F_{n,c}(\psi_c(z))$ by integrating $|F_{n,c}'|^2$ over the region inside a dynamic equipotential and decreasing the height to zero. This also proves that each of these vectors $M^q\sigma_0$ has no positive time frequencies.

We can therefore evaluate the whole family of moments in a single gamma quotient. With the scalar product conjugate linear in the first variable, for $|\lambda|<1$,
$$
 \boxed{\displaystyle
 \int \langle\sigma_0,(I-\lambda M)^{-1}\sigma_0\rangle\,\frac{dt}{2\pi}
     = \frac{\Gamma((1-\lambda)/2)}
              {\sqrt{\pi}\,\Gamma(1-\lambda/2)} .}                  \tag{6}
$$
In fact the mean of $\langle\sigma_0,M^q\sigma_0\rangle$ for $q\ge1$ is $(2/\pi)\sum_{j\ge0}p_j/(2j+1)^{q+1}$ by the constant terms in (5). This also gives one when $q=0$ by the arcsine series. Now sum the geometric series and integrate
$$
        \frac{2}{\pi}\int_0^1\frac{r^{-\lambda}}{\sqrt{1-r^2}}\,dr.
$$
The resolvent series converges for $|\lambda|<1$ by the block form (1), which has upper block diagonal $1/n$, lower diagonal zero and a uniformly bounded off-diagonal block.

## 5. The exact weighted quantity

There is a useful operator simplification. Let $B=i(A-A^*)$ on the sign space. Write $M^{\mathsf T}$ for transpose in the real sign basis. Formula (1) gives
$$
     M-M^{\mathsf T}=B,\quad M M^{\mathsf T}=0,\quad
     M^q=M B^{q-1}\ (q\ge1),\quad
     M^{\mathsf T}M=[M,B].
$$
Indeed in angular coordinates the transpose interchanges positive and negative frequencies as well as transposing. It has purely negative output. The other statements follow by multiplication. In particular
$$
   (M^q)^{\mathsf T}M^q
          =(-1)^{q-1}B^{q-1}[M,B]B^{q-1}.
$$
Let $y=\lim_{q\to\infty} M^q\sigma_0$. By (5) this limit exists in the joint norm and is $2x_1/(\pi i)$. Using (2) of LinearCuts gives, for $z=1/w$,
$$
   C(z)=z^2\Psi(z^{-2})=\frac{\pi^2}{4}\,y^{\mathsf T}y,\qquad
   a=\sum_{\ell\ge0}(1-\ell/2)|[z^\ell]C|^2 .                       \tag{7}
$$
The first scalar uses an unconjugated product, which is analytic in the disk. The second uses conjugation. The area theorem gives absolute convergence for this second sum. The average resolvent (6) only takes the constant coefficient of a linear observation, so (6) alone is insufficient for the area.

## 6. Orthogonal rows in a joint Hardy space

Define an analytic array $Y(z)$ with columns $x_n(1/z)/\sqrt n$ where in this section $x_n$ has the exterior argument in §4. On the circle
$$
                 Y Y^*=\Sigma+\Sigma^* .                            \tag{8}
$$
To verify this, order the angular coordinates by positive and negative frequencies. Put $d=\operatorname{diag}(1/n)$, $H=(A_{mn}(c))_{m,n\ge1}$ and $\Gamma_{mn}=\sqrt{mn}\,A_{mn}(c)$. The operator $\Gamma$ is unitary almost everywhere. Indeed $|K_c|=0$ for almost every landing, and applying the area computation in §4 to arbitrary finite linear combinations of the Faber polynomials gives an isometry. The inner region integral of the squared polynomial derivative tends to zero by area nullity. Symmetry gives surjectivity. Removing a unitary diagonal factor $w^{-n}$ on the right, $U_tY$ has blocks $d^{1/2},d^{1/2}\Gamma$. Its product with its adjoint has diagonal blocks $d,d$ and lower left $H$. This is the matrix of $M+\overline M$ with the bar denoting conjugation in real signs, by (1). Since $A$ is real and $\Sigma$ symmetric this proves (8).

Consequently for all nonempty finite $S,T$,
$$
 \sum_{n\ge1}\sum_{\ell\ge0}
 \frac{([z^\ell]x_{n,S}(1/z))\overline{[z^\ell]x_{n,T}(1/z)}}{n}
       = (2\log2)\,2^{-\max S}\mathbf 1_{S=T}.                       \tag{9}
$$
Indeed the diagonal follows from Tonelli, Parseval and the constant part of $\Sigma$. The off-diagonal follows by absolute convergence and the same identities. All the positive Taylor coefficients of $\Sigma$ are the one-sided shifted correlations of these same rows. Formula (9) evaluates a sum in which the first column from (7) participates. It includes all other columns of the same binary valuation as well.
