# Every Faber degree and a positive limit for the exponential transform

Informal mathematics, December 27, 2026. Write $dm=dA/\pi$, $a=m(M)$, $\Phi$ for the external map of the Mandelbrot set and $\Psi$ for its inverse. Let $F_n$ be the polynomial part of $\Phi^n$ at infinity. With the symmetric Grunsky coefficients of [RootMellin](RootMellin.md), put
$$
    F_n(\Psi(w))=w^n+n\sum_{k\ge1}G_{nk}w^{-k},\qquad
                      C_{nk}=\sqrt{nk}\,G_{nk}.
$$
In particular $F_1'=1$. The diagonal defect in the area theorem is
$$
 \varepsilon_n=\frac1n\int_M |F_n'|^2\,dm
                  =1-\sum_{k\ge1}|C_{nk}|^2 .
$$
Thus $\varepsilon_1=a$. We prove
$$
                   \boxed{\lim_{n\to\infty}\varepsilon_n=0.}        \tag{1}
$$
This holds over **all positive integers**. For the power-of-two subsequence the corresponding conclusion is already in the [Lean project](AtOne.md#all-coefficient-blocks-in-a-dyadic-row). The proof here uses a separate geometric theorem. It does not assume nullity of the nonattracting locus.

There is also a family of normalized exponential coefficients starting, in degree one, at $1-a$. Its limiting value is the Laplace transform of a finite positive random variable at the boundary. We give the exact formula below. Neither high-degree limit alone evaluates the first degree.

## 1. Approach to a typical boundary point

Write $d\omega=d\theta/(2\pi)$, $u=e^{i\theta}$, $\xi=\Psi(u)$ for the radial limit. We use the measurable depth theorem of [Graczyk and Świątek, Theorem 2](https://arxiv.org/pdf/1904.09434#page=6). For almost every such angle there are $\delta>0$ and $r_0>0$ such that
$$
               m(M\cap B(\xi,r))\le r^{2+\delta}\qquad(0<r<r_0).
                                                                    \tag{2}
$$
Indeed harmonic measure is the radial pushforward of $d\omega$, and in that theorem $2-\dim_H J_\xi$ is positive almost everywhere. Only the exponent at each typical point has to be positive.

We also have at almost every angle, for each $\epsilon>0$ and sufficiently small $h>0$,
$$
 \begin{aligned}
       h^\epsilon&\le|\Psi'(e^h u)|\le h^{-\epsilon},\\
       |\Psi(e^h u)-\xi|&\le 2h^{1-\epsilon},\qquad
       \operatorname{dist}(\Psi(e^h u),M)\ge h^{1+\epsilon}/4 .
 \end{aligned}                                                      \tag{3}
$$
For completeness let $L(v)=\log\Psi'(1/v)$ with $L(0)=0$. The local distortion estimate on disks of radius $|w|-1$ in the exterior gives $|L'(v)|\le C/(1-|v|)$, using boundedness near zero. In fact the second coefficient estimate for a normalized univalent map on the disk gives $|\Psi''/\Psi'|\le4/(|w|-1)$. Consequently
$$
       \int |L(ru)|^2d\omega
        =4\int_0^r s\log(r/s)\int |L'(su)|^2d\omega\,ds
        \le C(1+|\log(1-r)|),
$$
by integration of the Taylor series.

Chebyshev's inequality and Borel–Cantelli at $r_j=1-e^{-j^2}$ give $L(r_j u)=o(j^2)$ almost everywhere. The derivative bound gives variation $O(j)$ along each intervening radial segment. This proves the first line of (3), after inverting the angular coordinate. Integration and Koebe quarter give the second line, using a smaller positive $\epsilon$ first if necessary.

Fix any $\delta\le1$ for which (2) holds. Choose $0<\epsilon<\delta/40$. Uniformly on angles with the same bounds and cutoffs in (2)–(3),
$$
       \sup_{0<h<h_0}\int_M
           \frac{dm(x)}{|\Psi(e^hu)-x|^{2+\delta/2}} <\infty .      \tag{4}
$$
Indeed for $|x-\xi|>4h^{1-\epsilon}$ use (2) in dyadic annuli, which also works at $h=0$. On the inner disk the integral is bounded by a constant times
$h^{(1-\epsilon)(2+\delta)-(1+\epsilon)(2+\delta/2)}$,
with positive exponent. In particular
$$
      X(\xi)=\int_M|\xi-x|^{-2}dm(x)
            =\lim_{h\downarrow0}\int_M|\Psi(e^hu)-x|^{-2}dm(x)
                 \in(0,\infty)                                    \tag{5}
$$
by uniform integrability. By choosing common $\delta$, $\epsilon$ and cutoffs we can cover a set of angles of measure arbitrarily close to one. This follows by first fixing a small enough $\delta$ and then decreasing the two cutoffs.

## 2. A compact restriction of the Beurling transform

Let $\mathcal B$ denote the Beurling transform, with kernel $-(z-x)^{-2}$ against $dm$. It is an isometry on planar $L^2$. Indeed it sends $\bar\partial f$ to $\partial f$ for smooth compactly supported $f$ by the Cauchy formula, and the Fourier multipliers of the two derivatives have equal modulus. Equivalently differentiate the fundamental solution $1/(\pi z)$ of $\bar\partial$ to obtain the kernel away from the diagonal. The Fourier multiplier for the transform is the ratio of the two symbols off zero.

Fix a good set of angles $U$ as in §1 and let
$$
        W=\{\Psi(e^hu):u\in U,\ h>0\}.
$$
The restriction $\mathbf1_M\mathcal B\mathbf1_W$ is **compact** on $L^2$. To prove this, discard the kernel where $|z-x|<r$ for $z\in W$, $x\in M$. The remaining kernel is Hilbert–Schmidt with norm $O(1/r)$ since $M$ is bounded. On a discarded dyadic annulus $s/2\le |z-x|<s$ the integral of the absolute kernel in $x$ is at most $C s^{\delta/2}$ by (4). This applies to all $z\in W$ for small enough $s$, since points with $h\ge h_0$ stay a positive distance away. The integral in $z$ is bounded absolutely. Schur's test bounds the operator norm on that annulus by $C s^{\delta/4}$. Summing gives a norm error $O(r^{\delta/4})$. This integral construction agrees with the stated restriction, first for inputs supported a positive distance from $M$ and then by density.

For $z$ outside $M$ put
$$
       u_n(z)=\sqrt n\ \overline{\Phi'(z)\Phi(z)^{-n-1}}
$$
and extend by zero. These functions are orthonormal by change of variables. Moreover
$$
          -\mathbf1_M\mathcal B u_n=\mathbf1_M F'_n/\sqrt n .       \tag{6}
$$
To verify, take first the restriction of $u_n$ to $|\Phi(z)|>R>1$. Substitute $z=\Psi(w)$ in the integral. For $x\in M$ use
$$
     \frac{\Psi'(w)}{(\Psi(w)-x)^2}
                    =\sum_{j\ge1} F'_j(x)w^{-j-1},
$$
by differentiation of the Faber generating function. Angular integration against $\sqrt n\,\bar w^{-n-1}$ followed by radial integration gives $R^{-2n}F'_n(x)/\sqrt n$. Pass to the $L^2$ limit as $R\downarrow1$. This proof works on the boundary as well in the sense of planar $L^2$.

Now $\|u_n\mathbf1_{W^c}\|_2^2=1-\omega(U)$ for every $n$. The image of $u_n$ under the compact restriction tends to zero since the inputs are weakly null. Thus
$$
            \limsup_n\sqrt{\varepsilon_n}\le\sqrt{1-\omega(U)} .
$$
Taking good sets of arbitrarily high measure proves (1).

The same proof works for bounded weakly null linear combinations of the $u_n$ whose squared masses in the angular coordinate are uniformly integrable. As a concrete example the map $e_n\mapsto F'_n/\sqrt n$ into $L^2(M,dm)$ is compact on the span of the dyadic indices. In fact for $v=\sum_{n\ {\rm dyadic}} a_n u_n$ the angular density of $|v|^2 dm$ is
$$
               b(u)=\int_0^\infty
                  \left|\sum_n a_n\sqrt{2n}\,e^{-nh}u^n\right|^2 dh .
$$
A sum of two powers of two determines its unordered pair. By expanding the fourth power the $L^4$ norm squared of the sum in the integrand is at most $\sqrt{2}$ times the sum of the squared coefficient moduli. Consequently $\|b\|_2\le\sqrt2\sum |a_n|^2$. The restriction to the bad angles thus has arbitrarily small operator norm, giving compactness on the indicated span.

This form of the proof identifies a limitation. To obtain nonvanishing mass on $M$ from a bounded weakly null combination, some angular mass must concentrate on sets of vanishing length.

## 3. Exponential transform on the external disk

For $|s|,|t|<1$ let $Z(s)=\Psi(1/s)$ with $Z(0)=\infty$. Define kernels
$$
 \begin{aligned}
  A(s,t)&=\int_M \frac{dm(x)}{(Z(s)-x)\overline{(Z(t)-x)}},\\
  Q(s,t)&=\log\frac1{1-s\bar t}-A(s,t),\\
  K(s,t)&=1-e^{-A(s,t)} .
 \end{aligned}                                                      \tag{7}
$$
Use the logarithm zero at the origin.

Write $R_{ij}=[s^i\bar t^j]R$ for a kernel analytic in $s,\bar t$. All three kernels have positive semidefinite coefficient matrices. For $A,Q$ this follows directly from the Faber series and [RootMellin, (8)](RootMellin.md#3-fourier-factorization), which give
$$
    A_{ij}=\int_M\frac{F_i'\overline{F_j'}}{ij}\,dm,\qquad
    Q_{ij}=\sum_{k\ge1} k G_{ik}\overline{G_{jk}},\qquad
    A_{nn}=\frac{\varepsilon_n}{n},\quad Q_{11}=1-a.               \tag{8}
$$
Use $i,j\ge1$, with zero constant rows and columns. For $K$ use [exponential transform positivity, §2](https://arxiv.org/pdf/1902.00959#page=4) with the indicator of $M$. The Hilbert space factorization near infinity suffices, since composing with $Z$ near zero gives the Gram matrix of the coefficient vectors.

In particular the entries $K_{nn}$ satisfy
$$
          0\le K_{nn}\le A_{nn}\le 1/n,\qquad K_{11}=a,
$$
because $A=\sum_{j\ge1}K^j/j$ and all ordinary kernel powers are positive. Also
$$
          \sum_{n\ge1} K_{nn}
          =1-\int\exp(-X(\Psi(u)))\,d\omega(u)<1                   \tag{9}
$$
by angular averaging and (5). For each positive integer $j$ the same argument gives $\sum_n (K^j)_{nn}\le1$.

## 4. A family with a full limiting law

Let $\Re\lambda>0$. Put
$$
 \begin{aligned}
    B_\lambda(s,t)&=e^{\lambda Q(s,t)},\\
    c_n(\lambda)&=\frac{\Gamma(n+\lambda)}
                                {\Gamma(\lambda)\Gamma(n+1)},\\
    p_n(\lambda)&=\frac{(B_\lambda)_{nn}}{c_n(\lambda)} .
 \end{aligned}
$$
Then $p_0=1$, $p_1=1-a$ and
$$
   \boxed{\displaystyle
     \lim_{n\to\infty}p_n(\lambda)=
          \int e^{-\lambda X(\Psi(u))}\,d\omega(u)=:L(\lambda)}      \tag{10}
$$
locally uniformly in the right half-plane. At $\lambda=1$ the sequence is nonincreasing, with
$$
           p_n(1)=1-\sum_{j=1}^n K_{jj},\qquad
                      0<L(1)\le 1-a.
$$
The same limit with a fixed angular frequency is available. For each integer $\ell\ge0$,
$$
 \frac{(B_\lambda)_{n+\ell,n}}{c_n(\lambda)}
        \longrightarrow
          \int \bar u^\ell e^{-\lambda X(\Psi(\bar u))}\,d\omega(u).
                                                                    \tag{11}
$$
The conjugated argument corresponds to using $Z(s)=\Psi(1/s)$.

For the proof write
$$
          B_\lambda=(1-s\bar t)^{-\lambda}E_\lambda,\qquad
          E_\lambda=e^{-\lambda A}=(1-K)^\lambda .
$$
On a compact parameter set in the right half-plane take $0<\eta<\min(1,\inf\Re\lambda)$. For $m\ge1$,
$$
             \left|\binom\lambda m\right|
                  \le C\left|\binom\eta m\right|.
$$
This follows from the products or the uniform Gamma ratio estimate, also at positive integer parameters by using $1/\Gamma(-\lambda)$. Consequently the coefficients of $1-E_\lambda$ are bounded in modulus by $C\sqrt{b_i b_j}$ at position $(i,j)$, with $b_i=(1-E_\eta)_{ii}$. Indeed the coefficients of $1-(1-K)^\eta$ as a power series in $K$ are positive. Apply Cauchy–Schwarz to the Gram coefficients of each $K^m$ and then to the sum. By the argument of (9), $b$ is summable. Also $\eta A=\sum_{m\ge1}(1-E_\eta)^m/m$ gives
$$
                       0\le b_i\le \eta A_{ii}=o(1/i).
$$

Thus $v_j=(E_\lambda)_{j+\ell,j}$ is absolutely summable with a common summable majorant and $v_j=o(1/j)$ uniformly. By (5) and bounded convergence applied to angular averages, its sum is exactly the integral in (11). On the other hand
$$
       \frac{(B_\lambda)_{n+\ell,n}}{c_n(\lambda)}
              =\sum_{j=0}^n\frac{c_{n-j}(\lambda)}{c_n(\lambda)}v_j .
$$
For $j\le n/2$ the ratios are bounded and tend to one for fixed $j$. For $j>n/2$ their absolute sum is $O(n)$ by the Gamma ratio estimate. Hence this last range costs $o(1)$. This proves (10) and (11). At $\lambda=1$ the coefficients of $(1-s\bar t)^{-1}$ on its diagonal are all one, giving the exact partial sums.

## 5. Fixing the number of factors

Put $\Lambda(s,t)=\log(1/(1-s\bar t))$ and take ordinary powers of kernels. For $1\le k\le n$ put
$$
           R_{n,k}=\frac{(Q^k)_{nn}}{(\Lambda^k)_{nn}} .
$$
This lies in $[0,1]$ by positivity of $Q,A$ and $\Lambda=Q+A$. The two extreme values are
$$
                 R_{n,1}=1-\varepsilon_n,\qquad
                 R_{n,n}=(1-a)^n.                                  \tag{12}
$$
For each $n$, (10) uses an average in $k$ with weights proportional to $\lambda^k(\Lambda^k)_{nn}/k!$ for positive real $\lambda$. In fact the following holds without averaging:
$$
       \boxed{\quad
       \frac{k}{\log n}\to\rho\in(0,\infty)
                    \ \Longrightarrow\ R_{n,k}\to L(\rho).
              \quad}                                               \tag{13}
$$

We first control the generating function opposite the positive real axis. For $b$ in a compact subinterval of $(0,\infty)$,
$$
                          (e^{bA})_{nn}=o(n^{b-1}) .                \tag{14}
$$
Use the order on positive kernels given by coefficient matrices. Products preserve positivity by tensoring Gram vectors. Thus
$$
            0\le e^{b A}-1\le
                      A\int_0^b e^{t\Lambda}\,dt
$$
since each $A^m$ is bounded above by $A\Lambda^{m-1}$. The integral has diagonal coefficients $d_j=\int_0^b c_j(t)\,dt$, where $c_0=1$. They satisfy $d_j\le C j^{b-1}/\log j$ for $j\ge2$ by the uniform Gamma ratio on $0\le t\le b$.

In $\sum_{i=1}^n A_{ii}d_{n-i}$, the range $i\le n/2$ now costs $o(n^{b-1})$ since $\sum_{i\le n/2}A_{ii}=o(\log n)$ by (1) and (8). The rest has the same bound since $\sup_{i>n/2}A_{ii}=o(1/n)$ and $\sum_{j\le n}d_j=O(n^b)$. This proves (14).

Suppose $\lambda$ ranges over a compact set, and $-\Re\lambda\le b$ with $b$ in a fixed compact subinterval of $(0,\infty)$. Then
$$
       |(E_\lambda)_{jj}|\le C(e^{bA})_{jj}
$$
by binomial expansion in $K$, since $|\binom\lambda m|\le C c_m(b)$ and $e^{bA}=(1-K)^{-b}$. In particular, if $\Re\lambda\le-\eta<0$, take $b=-\Re\lambda$. We get
$$
                      |(B_\lambda)_{nn}|=o(n^{b-1})                \tag{15}
$$
uniformly there. Indeed convolve with $|c_j(\lambda)|\le C(j+1)^{-b-1}$. For $j\le n/2$ use (14) and summability. For $j>n/2$ the result is $O(n^{-1})$ by the bound for the partial sums in (14). In the middle region $|\Re\lambda|\le\eta$ take $b=\eta$ instead. Both factors in the convolution are bounded by $C c_j(\eta)$ at index $j$, giving $O(n^{2\eta-1})$.

To extract the coefficient of $\lambda^k$, take $r=k/\log n$ and integrate on $\lambda=r e^{it}$, $-\pi\le t\le\pi$. Choose $0<\eta<\rho/4$. In the range $\Re\lambda\ge\eta$, (10) gives
$$
        (B_\lambda)_{nn}
             = n^{\lambda-1}\left(\frac{L(\lambda)}{\Gamma(\lambda)}
                                      +o(1)\right)
$$
uniformly. Apart from $r^{-k}n^{r-1}$, the phase and amplitude from the Cauchy integral are $e^{k(e^{it}-1-it)}$. This has modulus at most $e^{-c k t^2}$ for an absolute $c>0$ and converges to $e^{-v^2/2}$ for $t=v/\sqrt{k}$. The opposite region $\Re\lambda\le-\eta$ costs $o(1/\sqrt{k})$ after the same normalization by (15), using the Gaussian bound centered at $\pi$. The middle region costs $O(n^{2\eta-r})$, which is smaller still. Thus
$$
   \frac{(Q^k)_{nn}}{k!}=
       \frac{r^{-k}n^{r-1}}{\sqrt{2\pi k}}
           \left(\frac{L(r)}{\Gamma(r)}+o(1)\right).
$$
For $\Lambda$ the same formula holds with $L=1$, directly by the Gamma ratio and the same positive saddle. This proves (13).

## 6. Below the logarithmic scale

If $k/\log n\to0$, then $R_{n,k}\to1$. First, $k$ fixed is immediate by
$$
          0\le\Lambda^k-Q^k\le kA\Lambda^{k-1}.
$$
For $k>1$ the diagonal coefficients of $\Lambda^{k-1}$ are $O((1+\log j)^{k-2}/j)$ in degree $j$ by the identity
$$
        D_{j,h}:=(\Lambda^h)_{jj}
              =\frac{h!}{j}\,[v^{h-1}]\prod_{i=1}^{j-1}(1+v/i).
                                                                    \tag{16}
$$
This identity follows by expanding $(1-x)^{-v}$. It gives $D_{n,k}\sim k(\log n)^{k-1}/n$ for fixed $k$ by summing over distinct indices, since $\sum i^{-2}<\infty$. Convolving with $A_{ii}=o(1/i)$ and splitting at $n/2$ proves the claim. The case $k=1$ is (1).

For $k\to\infty$ put $r=k/\log n\to0$. We give the uniform estimates needed in the same coefficient integral as in §5. For $|\lambda|=r$ and $b=\Re\lambda\ge r/4$,
$$
                       p_n(\lambda)=1+o(1) .                        \tag{17}
$$
Indeed with $\eta=b/2$ the coefficient bound by $1-E_\eta$ in §4 still has bounded constant. The factor $|\lambda|/\eta$ is bounded and the remaining Gamma ratios are uniform. The sum of the diagonal majorant is $1-L(\eta)=o(1)$ by (5). On $j\le n/2$ this suffices. On $j>n/2$ use $|(E_\lambda)_{jj}|=o(r/n)$ and $\sum_{j>n/2} |c_{n-j}(\lambda)/c_n(\lambda)|=O(n/r)$. The latter follows from $|c_j(\lambda)|\asymp r j^{b-1}$ for $j\ge1$.

On the opposite arc $b=-\Re\lambda\ge r/4$, (14) improves to
$(e^{bA})_{jj}=o(b j^{b-1})$ uniformly as $j\to\infty$. Use $d_\ell\le C b \ell^{b-1}/\log\ell$ for $\ell\ge2$ and $\sum_{\ell\le j}d_\ell\le C b j^b$ in the proof of (14). The comparison of $E_\lambda$ with $e^{bA}$ still has bounded constant since $r/b\le4$. Also $|c_j(\lambda)|\le C r j^{-b-1}$ for $j\ge1$. Convolution as in (15) now gives
$$
            |(B_\lambda)_{nn}|\le o(r n^{b-1})+O(r/n).
$$
On the middle arc both sets of coefficients are bounded by a constant times $c_j(r/4)$, giving $O(r n^{r/2-1})$ after convolution. In particular all contributions outside the positive arc are negligible compared with $r n^{r-1}/\sqrt{k}$ before multiplying by $r^{-k}$. On the opposite arc this uses the Gaussian bound and $n^r=e^k$. Apply (17) on the positive arc with $1/\Gamma(\lambda)\sim\lambda$ and the same Gaussian rescaling as in §5. The asymptotic agrees with that for $\Lambda^k$, as claimed.

## 7. Above the logarithmic scale

Suppose $k/\log n\to\infty$. We prove $R_{n,k}\to0$.

First consider $n/k$ bounded. Fix a subsequence with $n/k\to\gamma\ge1$. For $0<x<1$ put
$$
     H(x)=\log\frac1{1-x},\qquad
     q(x)=\max_{|s|^2=x}Q(s,s)<H(x).
$$
The inequality is strict by the positive area in (7). The angular mean of $Q^k$ gives $(Q^k)_{nn}\le q(x)^k x^{-n}$. If $\gamma=1$, choose $x$ small enough that $q(x)/x<1$ by (8). Also $D_{n,k}\ge1/(n-k+1)$ by taking all but the last part equal to one in the composition sum for $H^k$. Thus the ratio decays exponentially in $k$.

If $\gamma>1$ choose $x$ so that $xH'(x)/H(x)=\gamma$. This mean is strictly increasing from one to infinity, since its derivative in $\log x$ is the positive variance of the law with masses $x^j/(jH(x))$, $j\ge1$. Then
$$
                 D_{n,k}^{1/k}\longrightarrow H(x)x^{-\gamma}.
$$
For the upper bound evaluate at $x$. For the lower bound truncate $H$ after a fixed degree $J>\gamma$, and choose $x_J>0$ for the same mean with the truncated polynomial $H_J$. Take frequencies of parts $1,\ldots,J$ approaching the corresponding distribution, with total count $k$ and total sum $n$. This is possible by rounding the frequencies for parts $3,\ldots,J$ and solving for the first two, both positive in the limit. The multinomial term alone gives a lower limit at least $H_J(x_J)x_J^{-\gamma}$ by Stirling's formula. Let $J\to\infty$, so $x_J\to x$ by strict monotonicity and local uniform convergence. This proves exponential decay of the ratio also in this case.

Now let $k=o(n)$. Sample a composition of $n$ into $k$ positive parts $J_1,\ldots,J_k$ with probability proportional to $\prod_i 1/J_i$. Write $N_h=\sum_{i\le h}J_i$. Conditional on the deleted parts $J_{h+1},\ldots,J_k$, the first $h$ parts have the same sampling law for their remaining total. Positivity gives $Q^h\le\Lambda Q^{h-1}$ in the kernel order. Taking diagonal coefficients and dividing by $D_{N_h,h}$ gives
$$
            R_{N_h,h}\le
              \mathbb E[R_{N_{h-1},h-1}\mid J_{h+1},\ldots,J_k]
                                    \qquad(h\ge2).                 \tag{18}
$$
Also $J_1\to\infty$ in probability. Indeed for fixed $m$,
$$
 \mathbb P(J_1\le m)=\sum_{j\le m}
       \frac{D_{n-j,k-1}}{j D_{n,k}}
    \le \frac{n}{n-m}\frac{\sum_{j\le m}1/j}{\sum_{j=k-1}^{n-1}1/j}.
$$
For the bound use (16). In adding one unused index to a term of degree $k-2$ in the elementary symmetric function, the available reciprocal sum is at least the displayed denominator. Each resulting term is counted $k-1$ times.

Starting with $h=k$ decrease $h$ until $h\le\rho\log N_h$ for a fixed $\rho>0$, stopping at one in any case. At the stopping index $H$ we have $N_H\ge J_1$. With probability tending to one the threshold was reached, and then $\rho\log N_H-1<H\le\rho\log N_H$ by monotonicity of $N_h$ and the previous step. Thus (13) and boundedness show $\mathbb E R_{N_H,H}\to L(\rho)$. Iterating (18) up to this bounded stopping time gives $\limsup R_{n,k}\le L(\rho)$. Let $\rho\to\infty$ and use (5) to obtain zero.

## 8. What survives at the endpoint

Combining the three regimes by subsequences yields the uniform statement
$$
 \lim_{n\to\infty}\max_{1\le k\le n}
          |R_{n,k}-L(k/\log n)|=0 .                                \tag{19}
$$
This is an absolute error estimate. Even very near the last column the exponential rate contains the original scalar:
$$
             k\to\infty,\quad n-k=o(k)
            \quad\Longrightarrow\quad R_{n,k}^{1/k}\to1-a .         \tag{20}
$$

For the upper bound use the $x\downarrow0$ version of §7, since $q(x)/x\to1-a$. For the lower bound write $v_j=(\sqrt m G_{jm})_{m\ge1}$ so $Q$ has Gram vectors $v_j$. The first two vectors are linearly independent. In fact $b_1=1/8$, $b_2=-1/4$, $b_3=15/128$ by inversion at infinity, and
$$
                 G_{11}G_{22}-G_{12}^2
                   =b_1(b_3+b_1^2/2)-b_2^2=-3/64 .
$$
The numerator $(Q^k)_{nn}$ is the squared norm of the sum of tensors $v_{j_1}\otimes\cdots\otimes v_{j_k}$ over compositions of $n$. Project the first $n-k$ factors orthogonally onto $v_1^\perp$. In any surviving term those indices are at least two. Hence they must all be two and the remaining indices must all be one. The squared norm is at least
$$
              \|\operatorname{proj}_{v_1^\perp} v_2\|^{2(n-k)}
                              (1-a)^{2k-n}.
$$
The denominator is at most $\binom{n-1}{k-1}=\exp(o(k))$ by counting compositions. This proves (20).

For comparison, $L(n/\log n)^{1/n}\to1$ since $X$ is bounded on some set of positive harmonic measure. Thus using (19) in place of the actual coefficient at $k=n$ gives the **wrong exponential rate**, despite uniform convergence. A finite evaluation of the correct rate is still missing.


[Exponential decay at sparse indices](SparseRate.md) gives the sharp order of $-\log R_{n,k}$ when $k/\log n$ and $n/k$ both tend to infinity. [A uniform lower bound](DyadicEnergy.md) uses the quadratic recurrence to show that $Q(s,s)$ diverges at least logarithmically in every direction.
