# Integer shifts in the angular projection

Informal proof for review, December 30, 2026. Use the parameter and dynamical inverses $\Psi,\psi_c$ as in [TwoAngles](TwoAngles.md). Put
$$
     c=\Psi(1/s),\quad C=sc,\quad
     \psi_c(v)=v+\sum_{n\ge1}p_n(c)v^{-n},\qquad |s|<1.
$$
Only odd $n$ occur, and $p_1=-c/2$. For odd $n$ write $f_n(s)=s^{(n+1)/2}p_n(c)$, analytic at zero. Use $\mathcal D(F)=\sum_{m\ge1}m|[s^m]F|^2=\int_{|s|<1}|F'|^2dm$ with $dm=dA/\pi$.

Consider the functions
$$
   B_d=-2s^{1-d}\sum_{n\ge1}\frac{p_n(c)}n s^{dn}
       = C-2\sum_{k\ge1}\frac{f_{2k+1}(s)}{2k+1}s^{(2d-1)k},
             \qquad d\ge1 .                                        \tag{1}
$$
They come from the primitive of the dynamical inverse at $s^{-d}$. For powers of two they also come from a correlation of the exterior logarithms at two times. Here are two different behaviors.

* For **all integer shifts**, put $H_N=\sum_{1\le d\le N}1/d$. Then
$$
       \lim_{N\to\infty}\mathcal D\left(
           \frac1{H_N}\sum_{d=1}^N\frac{B_d}{d}-C\right)=0 .         \tag{2}
$$
In fact any infinite set of shifts with divergent reciprocal sum works, with its own normalization.
* For **doubling shifts** $d_j=D\,2^j$ there are absolute $c_0>0$ and $D_0$ such that for all integers $D\ge D_0$ and all finitely supported complex sequences $\alpha_j$ indexed by $j\ge0$,
$$
       \mathcal D\left(\sum_j\alpha_j(B_{d_j}-C)\right)
                         \ge c_0\sum_j d_j|\alpha_j|^2 .             \tag{3}
$$
Thus when $\sum\alpha_j=1$, even signed combinations have error at least $c_0 D/2$ in squared norm. Increasing the number of terms does not overcome this bound.

More generally, for a fixed set $\mathcal S$ of positive integers with finite reciprocal sum, the same lower bound holds on $D\mathcal S$ for sufficiently large $D$ depending on the set. When the reciprocal sum diverges the conclusion of (2) holds on every $D\mathcal S$ with $D$ fixed. We also compute the transition when $D$ grows with $N$.

The norm in (2) controls the area since $a=|M|/\pi=\|C\|_{H^2}^2-\mathcal D(C)$ and $B_d(0)=C(0)=1$. The result eliminates the higher modes in the strong norm. An independent finite evaluation would still require a way of summing the normalized energies without inserting $C$.

## 1. Two times in the exterior logarithm

Write $w^2=1/s$ and use the signs $Z_\sigma(w)$, shift $S$ and $\ell_\sigma(1/w)$ from [TwoAngles](TwoAngles.md). Set
$$
 T_d=-2s^{1-d}\big(\psi_c(s^{-d})-s^{-d}\big),\qquad
 W_d=2d s^{1-d}\mathbb E_\sigma
             \big[Z_{S^{r+1}\sigma}(w)\ell_\sigma(1/w)\big],
                      \qquad d=2^r .
$$
Here $\psi_c(s^{-d})=f_c^r(c)$ by the critical orbit. We claim
$$
                        B_d=2W_d-T_d.                               \tag{4}
$$

For the monic dynamical Faber polynomials $F_m^c$ one has
$$
            \ell_\sigma(1/w)
            =-\frac12\sum_{m\ge1}\frac{s^m}{m}
                             F_m^c(Z_{S\sigma}(w)).
$$
This follows by applying the Faber logarithm at $1/s$, where $\psi_c(1/s)=c$. Indeed the square of the argument of the original logarithm is $s(c-Z_{S\sigma})$. For fixed $0<|s|<1$ the generating series converges normally on the required dynamical support by univalence of $\psi_c$ for $|v|>|s|^{-1/2}$ and disjointness from the filled set.

Condition on $Y=Z_{S^{r+1}\sigma}$. The preimages $Z_{S\sigma}$ at depth $r$ are uniform. Averaging $F_m^c$ on them gives zero unless $m=dn$, in which case the result is $F_n^c(Y)$. Indeed the average is a polynomial in $Y$. Near infinity take $Y=\psi_c(v^d)$, use all preimages $\psi_c(\xi v)$ with $\xi^d=1$, and compare nonnegative Laurent powers of $v$. Next
$$
       \mathbb E[Y F_n^c(Y)]=(n+1)p_n(c).
$$
To verify this, holomorphic moments of the Green probability are the constant Laurent coefficients after substitution of $\psi_c(v)$, by the potential at infinity. In $F_n^c(\psi_c(v))=v^n+\sum_{j\ge1}\beta_{nj}v^{-j}$ one has $\beta_{n1}=n p_n$, by symmetry of the logarithm of the divided difference of $\psi_c$ in the two dynamical coordinates. Equivalently compare the terms of bidegree $(-n,-1)$ in its Laurent expansion. Thus the desired constant term is $p_n+n p_n$. We conclude
$$
      W_d=-s^{1-d}\sum_{n\ge1}(1+1/n)p_n(c)s^{dn},
$$
proving (4).

## 2. A useful bounded operator

The polynomial recurrence $\psi_c(v)^2+c=\psi_c(v^2)$ gives $\deg p_n\le(n+1)/2$. The area theorem for the dynamical inverse scaled at the critical height gives
$$
          \sum_n n |f_n(s)|^2\le1\qquad(|s|<1).
$$
Indeed $|v|>|s|^{-1/2}$ is in the univalent region. The same bound holds on the boundary at landing parameters. We also have
$$
     \mathcal D(f_n)=\tfrac{n+1}2\|f_n\|_{H^2}^2-
                         \int_M |p_n'(c)|^2 dm(c),
          \qquad \sum_n\mathcal D(f_n)\le1 .                        \tag{5}
$$
For the identity apply the signed Laurent area formula to $p_n(\Psi(w))$ on exterior level curves. Its normalized integral of $\overline{p_n}\,dp_n/(2\pi i)$ is the integral of $|p_n'|^2$ over the enclosed parameter region. Let the height decrease to zero. There are only finitely many nonnegative Laurent powers and the negative weighted terms converge by monotonicity and nonnegativity of the integral. Shifting the powers by $(n+1)/2$ proves (5).

For a polynomial $L$ with $L(0)=0$ put
$$
         (\mathcal A L)(s)=\sum_{k\ge1}
                       \frac{f_{2k+1}(s)}{2k+1} L(s^k).
$$
The sum converges locally uniformly. The differentiated part where the derivative hits $L$ satisfies, also for any subset $E$ of the indices,
$$
     \int\left|\sum_{k\in E}
           \frac{f_{2k+1}}{2k+1}(L(s^k))'\right|^2dm(s)
                  \le\mathcal D(L)\sum_{k\in E}\frac{k}{(2k+1)^3}.    \tag{6}
$$
Here and below all such integrals are on the open unit disk. This is Cauchy–Schwarz with the pointwise area bound followed by $\mathcal D(L(s^k))=k\mathcal D(L)$. For the other differentiated part,
$$
     \left|\sum_{k\in E}\frac{f_{2k+1}'(s)}{2k+1} L(s^k)\right|^2
             \le \sum_{k\in E}|f_{2k+1}'(s)|^2
                          \sum_{k\in E}\frac{|L(s^k)|^2}{(2k+1)^2}.
                                                                    \tag{7}
$$
The first factor has bounded integral by (5). Thus $\mathcal A$ is bounded from polynomials with norm $\|L\|_\infty+\sqrt{\mathcal D(L)}$ to the Dirichlet space.

For a set $\mathcal S$ of positive integers with $\sum_{d\in\mathcal S}1/d=\infty$, let $H_N$ be its partial reciprocal sum and put
$$
              L_N(s)=\frac{1}{H_N}
                         \sum_{d\in\mathcal S,\ d\le N}\frac{s^{2d-1}}d.
$$
Then $|L_N|\le1$, $L_N\to0$ locally uniformly in the disk and $\mathcal D(L_N)\le2/H_N$. Thus (6) tends to zero and (7) has integral tending to zero by dominated convergence. This proves (2) on the full set of integers and on each such $\mathcal S$, since the error in (2) is $-2\mathcal A L_N$. On a prescribed finite set, weights proportional to $1/(2d-1)$ even minimize $\mathcal D(L)$ subject to $L(1)=1$ and those exponents, directly by Cauchy–Schwarz.

## 3. A comparison for arbitrary multiples

Let $D$ be a positive integer. For any finitely supported complex sequence $\alpha=(\alpha_m)_{m\ge1}$ put
$$
    E_D=\sum_m\alpha_m(B_{Dm}-C),\qquad
    \gamma_m=\sqrt{Dm}\,\alpha_m,\qquad P(v)=\sum_m\gamma_m v^m .
$$
For $k\ge1$, write $n_k=2k+1$, $q_k=s p_{n_k}(c)=s^{-k}f_{n_k}(s)$ on the circle. Denote the Fourier multiplier $\sqrt j$ in nonnegative degrees by $N^{1/2}$. We claim that in circle $L^2$ with probability measure
$$
      N^{1/2} E_D=
        -2\sqrt2\sum_{k\ge1}\frac{\sqrt k}{n_k}\,
                       q_k(s)P(s^{2Dk})+o_D(1)\|\alpha\|_1 .         \tag{8}
$$
All errors here are uniform over the indicated finite sequences, even as the length grows. To prove this define
$$
          e_k^2=\sum_{l\ge-k}|l||\widehat q_k(l)|^2.
$$
Since $e_k^2\le \mathcal D(f_{n_k})+k\|f_{n_k}\|_2^2$, we have $\sum e_k^2<\infty$ by (5) and the dynamical area theorem. In the $k,m$ term replace the multiplier $\sqrt{l+2Dmk}$ by $\sqrt{2Dmk}$. All shifted frequencies are positive. The squared difference is at most $|l|$ and tends to zero for each fixed $k,l$ uniformly in $m\ge1$. For a single shift, the error on $q_k$ in $L^2$ is bounded by $e_k$ and tends uniformly to zero. Since $\sum e_k/n_k<\infty$, this proves (8). For the main sum the tail has squared norm at most
$$
       \left\|\sum_{k>K}\frac{\sqrt k}{n_k}\,q_k(s)
                                      P(s^{2Dk})\right\|_2^2
           \le\|\gamma\|_2^2\sum_{k>K}\frac{k}{n_k^3}
$$
by Cauchy–Schwarz, $\sum n_k|q_k|^2\le1$ and Parseval. These estimates also justify the passage from the finite sums to (8).

## 4. The norm on the prime circles

We use that almost every angle has singleton impression, as do the rational angles, by [Gauthier and Vigny, §2.1 and proof of Theorem 2.3](https://arxiv.org/pdf/1602.00925#page=9). Pick any impression value at each exceptional angle. Then the bounded landing function is continuous at every singleton angle by the definition of impression. In particular each bounded product $p_{n_k}(c(s))\overline{p_{n_l}(c(s))}$ is Riemann integrable. Its average on the $2D$ roots of $v$ converges to its circle integral uniformly in $|v|=1$, since these are one-point samples of the equal intervals, up to endpoint convention.

Let $\chi$ be a completely multiplicative unit phase with independent Haar values on primes. Set
$$
 b_k(c)=\frac{\sqrt k}{2k+1}p_{2k+1}(c),\quad
 S(\chi,c)=\sum_{k\ge1} b_k(c)\chi(k),\quad
 W(\chi)=\int|S(\chi,c)|^2d\mu_M(c).
$$
The series converges absolutely and uniformly on the torus times $M$, by Cauchy–Schwarz with $\sum n_k|p_{n_k}(c)|^2\le1$ and $\sum k/n_k^3<\infty$. Here $\mu_M$ is the parameter harmonic probability at infinity. We have
$$
 \boxed{\displaystyle
 \left|\sqrt{\mathcal D(E_D)}-2\sqrt2
    \left(\mathbb E_\chi W(\chi)\Big|\sum_m\gamma_m\chi(m)\Big|^2\right)^{1/2}\right|
       \le o_D(1) (\|\alpha\|_1+\|\gamma\|_2).}                    \tag{9}
$$
In fact for fixed $K$ disintegrate the leading norm in (8) over $v=s^{2D}$. The finite matrix of averages over the roots converges uniformly as above. The resulting error is $o_{D,K}(1)\|\gamma\|_2^2$ in the squared norm, using $\|P(v^k)\|_2=\|\gamma\|_2$. The limiting squared norm before the factor $8$ is
$$
 \iint\left|\sum_{k\le K}b_k(c)P(v^k)\right|^2d\mu_M(c)\,\frac{|dv|}{2\pi}
   =\sum_{h\ge1}\left\|\sum_{mk=h,\,k\le K}\gamma_m b_k\right\|_{L^2(\mu_M)}^2 .
$$
This last convolution has the same norm on the prime torus by orthogonality of the monomials $\chi(h)$. Take $K\to\infty$ using the tail bound after (8) and uniform absolute convergence, proving (9).

The symbol $W$ has a strictly positive minimum on the whole compact torus. Indeed the derivative of the $k=1$ term of $S$ at $c=0$ is $-1/12$. All other possible contributions come from $k=2^j-1$, $j\ge2$. Their absolute sum is at most
$$
 \sum_{j\ge2}\frac{\sqrt{2^j-1}}{(2^{j+1}-1)2^{j+1}}
 \le \frac27\sum_{j\ge2} 2^{-3j/2}<\frac1{14}<\frac1{12}.
$$
Here $2^{j+1}-1\ge(7/4)2^j$. To check the derivatives, differentiate the dynamical recursion at $c=0$, where $\psi_0(v)=v$. One obtains
$$
       \left.\partial_c\psi_c(v)\right|_{c=0}
                  =-\sum_{h\ge1} 2^{-h}v^{1-2^h}.
$$
If $W(\chi)=0$, the continuous function $S(\chi,\cdot)$ vanishes on the full support $\partial M$ and hence by the maximum principle in the interior. This contradicts the derivative bound. Compactness of the countable product of circles and continuity give the positive minimum. It follows that for any fixed $\mathcal S$ with $\sum_{m\in\mathcal S}1/m<\infty$ and all sufficiently large integer $D$ the comparison
$$
       \mathcal D(E_D)\asymp \sum_{m\in\mathcal S} Dm|\alpha_m|^2
$$
holds for **all** finitely supported complex weights on $\mathcal S$. Indeed $\|\alpha\|_1\le (D^{-1}\sum_{\mathcal S}1/m)^{1/2}\|\gamma\|_2$. The constants can be absolute after taking $D$ sufficiently large for the set. This includes sets with arbitrarily long dense blocks. The common dilation is material. For $\mathcal S=\{2^j:j\ge0\}$ we obtain (3), and then $|\sum_j\alpha_{2^j}|^2\le(2/D)\sum D2^j|\alpha_{2^j}|^2$ proves the stated consequence.

## 5. What appears at roots of unity

The normalized error in (2) tends to zero in Dirichlet norm. There is still a nonzero residual on the scale $1/\log N$ in **squared norm**. We give a lower bound and isolate all the radial values contributing to it.

For this section take every integer $d\le N$ and put $F_N=H_N^{-1}\sum_{d\le N}B_d/d-C$. At a root of unity $\rho$ put $b_\rho=\Psi^*(1/\rho)$ and
$$
     R_\rho=-2\rho\sum_{\substack{k\ge1\\\rho^{2k}=1}}
                       \frac{p_{2k+1}(b_\rho)}{2k+1}.
$$
The values exist by [the landing theorem for rational parameter rays](https://arxiv.org/pdf/math/9711213#page=3) and the series is absolutely convergent by the area bound. We have
$$
       F_N\!\left((1-1/N)\rho\right)\longrightarrow R_\rho,
          \qquad
       \liminf_{N\to\infty}(\log N)\mathcal D(F_N)
                                \ge\sum_\rho |R_\rho|^2 .             \tag{10}
$$
The sum counts each root once. In particular $R_{-1}=0$ since $\psi_{-2}(v)=v+1/v$. At the other end, $R_1\ge3/64$. Indeed the radius on the positive axis lands at $1/4$, and the recurrence for $p_n$ shows all its nonzero coefficients at this parameter are negative. Start with $p_1=-1/8$, then $p_3=-9/128$, and use $2p_n=p_{(n-1)/2}-\sum_{a+b=n-1}p_a p_b$ for odd $n>1$, with even entries zero.

For each fixed $k$, $L_N(((1-1/N)\rho)^k)$ tends to $\rho^{-k}$ if $\rho^{2k}=1$ and to zero otherwise. Indeed the radial damping changes the normalized sum by at most $2k/H_N$ by Bernoulli's inequality, and in the nonresonant case the partial reciprocal sums with the phase are bounded by summation by parts. Since $|L_N|\le1$ and $|f_{2k+1}|\le1/\sqrt{2k+1}$, one may pass to the limit in (1). The very same argument gives zero at any fixed nonresonant angle, without needing a landing assumption there.

In the Dirichlet space of functions vanishing at zero, evaluation at $z$ is represented by $-\log(1-\bar z s)$. For any finite set of distinct $\rho$, use these vectors at $z=(1-1/N)\rho$. The squared norms are $\log N+O(1)$ and all cross products are bounded, by the explicit kernel. Orthogonal projection onto their span, or the inverse Gram matrix inequality, now proves (10) for each finite selection. This gives the stated bound by taking the supremum. The sum there is finite. Indeed for $q$ the order of $\rho^2$, Cauchy–Schwarz with $\sum n|p_n(b_\rho)|^2\le1$ gives $|R_\rho|^2\lesssim\sum_{k\ge1:q\mid k}(2k+1)^{-3}\lesssim q^{-3}$, and there are at most $2q$ such roots.

For **any nonnegative weights** on $1\le d\le N$ of total one there is also the lower bound $(3/64)^2$ for the liminf of the squared error multiplied by $\log N$. Use the real point $1-1/(N\log N)$ instead. At this point, for each fixed $k$ the powers $s^{k(2d-1)}$ tend to one uniformly over $1\le d\le N$, with squared kernel norm still asymptotic to $\log N$. In fact the same argument applies when the sum of absolute weights stays bounded. These are lower bounds. No claim that all of the energy at this scale is atomic is needed.

## 6. The transition under dilation

For $1\le m\le N$ let $\alpha_m=1/(mH_N)$ and set all other weights to zero. Let $D,N\to\infty$ with $D/H_N\to\lambda\in[0,\infty)$. Put
$$
 V=\sum_{k,l\ge1}\frac{\gcd(k,l)}{n_k n_l}
       \int p_{n_k}\overline{p_{n_l}}\,d\mu_M
  =\sum_{h\ge1}\varphi(h)\left\|\sum_{h\mid k}\frac{p_{n_k}}{n_k}
                 \right\|_{L^2(\mu_M)}^2 .                          \tag{11}
$$
Here $\varphi$ is Euler's totient. Absolute convergence follows from $\gcd(k,l)\le\sqrt{kl}$ and the uniform bound in §4 on $\sum_k|b_k|$. The second identity follows from $\sum_{h\mid g}\varphi(h)=g$. Then
$$
 \mathcal D(E_D)\to8\lambda V,\qquad
 \left\|\sum_m\alpha_m B_{Dm}\right\|_2^2
    -\mathcal D\left(\sum_m\alpha_m B_{Dm}\right)\to a-8\lambda V.    \tag{12}
$$
Indeed the weight of $b_k\overline b_l$ inside the expectation in (9) is
$$
 \sum_{mk=jl}\gamma_m\bar\gamma_j
 =\frac D{H_N^2}\frac{g}{\sqrt{kl}} H_{\lfloor Ng/\max(k,l)\rfloor},
       \qquad g=\gcd(k,l),\quad H_0=0.
$$
It is bounded in modulus by $D/H_N$ and tends to $\lambda g/\sqrt{kl}$. Apply (9) using $\|\gamma\|_2^2=D/H_N$ and $\|\alpha\|_1=1$. Since $E_D$ has no terms below degree $2D-1$, its ordinary Hardy norm and its Dirichlet pairing with $C$ tend to zero. This proves both limits. In particular $V>0$, by the strictly positive minimum in §4 applied with $\lambda=1$.

This same $V$ is encoded in the radial values from §5 with the resonance condition changed to $\rho^{2Dk}=1$. We have
$$
 R_{D,\rho}=-2\rho\sum_{k:\rho^{2Dk}=1}\frac{p_{n_k}(b_\rho)}{n_k},
 \qquad
       D^{-1}\sum_\rho |R_{D,\rho}|^2\to8V.                         \tag{13}
$$
Truncate at $k\le K$. In the expanded square each pair $k,l$ then has $2D\gcd(k,l)$ common roots. Apply the Riemann averages from §4 for each pair. For the omitted terms Cauchy–Schwarz bounds the squared tail at a single root by $4\sum_{k>K:\rho^{2Dk}=1} n_k^{-3}$. Thus the squared tail norm divided by $D$ is at most $8\sum_{k>K}k/n_k^3$. This proves (13) without interchanging the fixed and moving dilation limits. It identifies the entire extra term in (12) by radial values. The parameter contribution $a$ is unchanged.

## 7. Cancelling the large term by doubling

The functions themselves need not converge for a cancellation between their **energies** to work. Write
$$
   \mathscr A(G,H)=\sum_{j\ge0}(1-j)[s^j]G\,\overline{[s^j]H},
   \qquad \mathscr A(G)=\mathscr A(G,G).
$$
Use a phase $\xi$ on the unit circle and a finitely supported complex sequence $\alpha$ with $\sum\alpha_m=1$. Define
$$
 \begin{aligned}
   B_{d,\xi}&=C-2s\sum_{k\ge1}\frac{p_{n_k}(c)}{n_k}(s^2\xi)^{dk},\\
   F_{D,\xi}&=\sum_m\alpha_m B_{Dm,\xi},\qquad F_D=F_{D,1},\\
   P_h(c)&=\sum_{mk=h}\alpha_m\frac{p_{n_k}(c)}{n_k},\\
   J_\alpha&=\sum_{h\ge1}\int_M|P_h'|^2dm,\qquad
   V_\alpha=\sum_{h\ge1} h\|P_h\|_{L^2(\mu_M)}^2 .
 \end{aligned}
$$
The phase is raised to the same power as $s^2$. Its average gives
$$
 \begin{aligned}
       \mathbb E_\xi\mathscr A(F_{D,\xi})&=a+4J_\alpha-8D V_\alpha,\\
       \mathbb E_\xi\left[2\mathscr A(F_{D,\xi})
                           -\mathscr A(F_{2D,\xi})\right]&=a+4J_\alpha.
 \end{aligned}                                                       \tag{14}
$$
In fact phase orthogonality leaves only $C$ and the separate profiles $-2s^{1+2Dh}P_h(c)$. The signed Laurent formula in (5) gives for each polynomial $Q$ of degree at most $1+2Dh$
$$
 \mathscr A\big(s^{1+2Dh}Q(\Psi(1/s))\big)
             =\int_M|Q'|^2dm-2Dh\|Q\|_{L^2(\mu_M)}^2 .
$$
The finiteness of the list and the area bounds in §2 imply convergence. Specifically (6)–(7) apply with each coefficient at $k$ multiplied by a phase of modulus one, giving convergence in the Dirichlet norm uniformly in $\xi$ for each fixed list and $D$. Also $V_\alpha<\infty$ by the dynamical area bound and the finite triangle inequality.

By (5) we have $\sum_n\|p_n'\|_{L^2(M)}^2\le1$. Sum the derivative profiles for each fixed $k$ by the triangle inequality in $\ell^2_h(L^2(M))$, and then apply Cauchy–Schwarz in $k$. This gives
$$
 \sqrt{J_\alpha}
       \le\|\alpha\|_2\sum_{k\ge1}\frac{\|p_{n_k}'\|_{L^2(M)}}{n_k},
 \qquad
       0\le4J_\alpha\le(\pi^2/2-4)\sum_m|\alpha_m|^2 .              \tag{15}
$$
Thus equal weights on any $L$ distinct powers of two give excess at most $(\pi^2/2-4)/L$ in (14), despite (3).

There is also a uniform lower bound
$$
         4J_\alpha\ge \tfrac14(5/84)^2\|\alpha\|_2^2 .
$$
Indeed $|c|\le1/4$ implies that the closed disk of radius $1/2$ about zero is forward invariant, so these parameters lie in $M$. The submean inequality gives $J_\alpha\ge\frac1{16}\sum_h|P_h'(0)|^2$. On the prime circles this last sum of squares equals
$$
 \mathbb E_\chi\left|\sum_m\alpha_m\chi(m)\right|^2
              \left|\sum_{k\ge1}\frac{p_{n_k}'(0)}{n_k}\chi(k)\right|^2
$$
where the expectation applies to the product. In the second factor before squaring the leading term has modulus $1/12$. By the calculation in §4 the rest has modulus at most
$$
            \sum_{j\ge2}\frac{1}{2^{j+1}(2^{j+1}-1)}
                         \le\frac27\sum_{j\ge2}4^{-j}=\frac1{42}.
$$
This proves the bound since $1/12-1/42=5/84$. No finite list of total one can make $J_\alpha$ vanish. For $L$ terms the order $1/L$ is best possible for the least excess in (14), even for complex weights.

## 8. Removing the phase

The following estimate for the original $B_d$ is at **constant order**, after subtracting a quantity linear in $D$. For any fixed finite list as above,
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac1N\sum_{N\le D<2N}
        \left|\mathscr A(F_D)-(a+4J_\alpha-8D V_\alpha)\right|=0 .}   \tag{16}
$$
This estimate uses only the energy and support bounds from §2.

Put $w_h=\max(h,1)$, $a_0=c$ and $a_h=-2hP_h(c)$ for $h\ge1$, as functions on the $s$ circle. Then
$$
 F_D=s\sum_{h\ge0}s^{2Dh}a_h(s)/w_h .
$$
Use $a_{h,u}$ for the Laurent coefficient at $u$. We have
$$
 a_{h,u}=0\ (u<-h-1),\qquad
 \operatorname*{ess\,sup}_s\sum_h w_h|a_h(s)|^2<\infty,\qquad
 d_h^2=\sum_u |u||a_{h,u}|^2,\quad \sum_h d_h^2<\infty.             \tag{17}
$$
Indeed for $mk=h$ one has $h/n_k\le m/2$. Use the degree bound, pointwise area bound and §3 estimate for $e_k$ (shifting a Laurent profile by one costs at most its ordinary squared norm in the weighted sum), then the finite triangle inequality. Constants may depend on $\alpha$. For each fixed $D$ truncation in $h$ converges in Dirichlet norm by §7.

The diagonal in this expansion gives (14). For $h>l$ set $v=2D(h-l)$. The corresponding cross term up to sign is
$$
        \frac1{w_hw_l}\sum_u (u+2Dh)a_{h,u}\overline{a_{l,u+v}}.     \tag{18}
$$
The reverse term is its conjugate. The estimates below apply uniformly to finite truncations.

**The term $u$.** For $h>2l$ and $D\ge4$, $v\ge2(h+1)$, so $|u|\le|u+v|$ on the support. For $l<h\le2l$, use $|u|\le |u+v|+h+1$. Cauchy–Schwarz bounds the whole $u$ contribution by
$$
      \frac{d_h}{w_hw_l}\big(d_l^2+3w_l\|a_l\|_2^2\big)^{1/2}.
$$
This is summable in the two indices by (17). For each fixed pair it tends to zero since the second profile is sampled beyond $v-h-1$.

**The term $2Dh$ for comparable indices $l<h\le2l$.** Up to conjugation the inner sum without weight is the Fourier coefficient of $b=\bar a_h a_l$ at $v$. The standard difference-quotient expression for $\dot H^{1/2}$ gives
$$
      \|b\|_{\dot H^{1/2}}
       \le \|a_h\|_\infty d_l+\|a_l\|_\infty d_h
       \lesssim (d_h+d_l)/\sqrt l .
$$
Indeed the integral of $|b(s)-b(t)|^2/|s-t|^2$ in the two angles is $\sum |u||\hat b(u)|^2$ by checking monomials and orthogonality. Sampling at distinct frequencies gives
$$
   \left(\sum_{D\ge4}\frac1D
      \left|\frac{2D}{l}\hat b(2D(h-l))\right|^2\right)^{1/2}
       \lesssim\frac{d_h+d_l}{l^{3/2}\sqrt{h-l}} .                   \tag{19}
$$
The right side sums to $O(\sum_{l\ge1}d_l/l)$ by summing the inverse square root of the gap first for each fixed index.

**The term $2Dh$ for distant indices $h>2l$.** Fix $l$ and a dyadic block $K\le h<2K$ subject to this inequality. On $N\le D<2N$, $N\ge4$, we have $u+v\ge NK/2$ on the relevant support, so replace $a_l$ by its tail $b_l$ in degrees $\ge NK/2$. Apply Cauchy–Schwarz in $h$ with $\sum_{K\le h<2K}1/h\lesssim1$, then Parseval in the distinct sampled frequencies for each fixed $h$. Using (17) gives
$$
 \begin{aligned}
 \sum_{N\le D<2N} D
      \left(\sum_{K\le h<2K,\,h>2l}
              |\widehat{\bar a_h b_l}(2D(h-l))|\right)^2
    &\lesssim N\sum_h w_h\|\bar a_h b_l\|_2^2\\
    &\lesssim N\|b_l\|_2^2 .
 \end{aligned}                                                        \tag{20}
$$
Sum over dyadic $N\ge4$. The right side totals at most a constant times $d_l^2/K$, since at frequency $j$ the sum of $N\le2j/K$ over powers of two is at most $4j/K$. Taking the square root and restoring the factor $2/w_l$ gives a bound proportional to $d_l/(w_l\sqrt K)$ in $\ell^2(1/D)$. It is summable over dyadic $K$ and $l\ge0$ by (17).

Thus the whole error has the form $o(1)+e_D$ where $\sum_{D\ge4}|e_D|^2/D<\infty$. Indeed the $u$ part tends to zero by dominated convergence, and (19)–(20) bound the rest in this weighted space. This proves (16) by Cauchy–Schwarz on $[N,2N)$. Moreover the shifts on which the absolute error exceeds any fixed positive threshold have **finite reciprocal sum**. On any set with divergent reciprocal sum the mean absolute error with normalized reciprocal weights tends to zero, also by Cauchy–Schwarz.

## 9. Two separated shifts

There is a useful polarized version. Take positive coprime integers $p,q$. Then
$$
 \begin{split}
    &2\mathscr A(B_{Dp},B_{Dq})-\mathscr A(B_{2Dp},B_{2Dq})\\
    &\qquad\longrightarrow
      a+4\sum_{j\ge1}
                \frac{\int_M p_{2qj+1}'\,\overline{p_{2pj+1}'}\,dm}
                     {(2qj+1)(2pj+1)}
 \end{split}                                                        \tag{21}
$$
in the sense of averaged absolute difference of (16). With phase averaging as in (14) one has equality for every $D$. Indeed the argument permits any finite list without the unit sum if $a$ is multiplied by $|\sum\alpha_m|^2$. Polarize, use $pk=ql$ precisely for $k=qj$ and $l=pj$, and observe that (16) also holds along $2D$ by positivity of the absolute errors and comparison with the average on $[2N,4N)$.

The correction in (21) has modulus at most $1/(pq)$, by (5), Cauchy–Schwarz and $4/((2qj+1)(2pj+1))\le1/(pq)$. In particular for $p=1$ and $q=2^r$ the remaining correction is at most $2^{-r}$. This bounds the correction in the limit, without a uniform rate in (16). The cancellation of the term linear in $D$ uses the same factor two as the orbit iteration. The expression on the left still involves the parameter inverse. The argument does not give a finite independent value for that expression.

## 10. A mixed pair with no correction

There is an exact cancellation of every correction term in a different mixed pairing. Introduce
$$
     P_c(u)=\sum_{k\ge0}p_{2k+1}(c)u^k,\qquad
     Q_c(u)=P_c(u)+\tfrac u2 P_c(u)^2 .
$$
Using $\psi_c(v)=v+v^{-1}P_c(v^{-2})$, the identity $\psi_c(v)^2+c=\psi_c(v^2)$ is exactly
$$
                   Q_c(u)=-c/2+\tfrac u2 P_c(u^2).
$$
Define
$$
 B^{[2]}_{D,\xi}=-2s\sum_{k\ge0}\frac{[u^k]Q_c(u)}{2k+1}(s^2\xi)^{Dk},
       \qquad B^{[2]}_D=B^{[2]}_{D,1}.
$$
Then, for every integer $D\ge1$,
$$
       \mathbb E_\xi \mathscr A(B^{[2]}_{D,\xi}, B_{2D,\xi})=a.       \tag{22}
$$
Moreover
$$
 \lim_{N\to\infty}\frac1N\sum_{N\le D<2N}
        \big|\mathscr A(B^{[2]}_D,B_{2D})-a\big|=0.                 \tag{23}
$$
For (22) the common constant profile is $C$. Every other frequency in the first factor is $D$ times an odd number, while those in the second are multiples of $2D$. For (23) apply the proof of (16) by polarization. In the notation of (17) the new nonconstant profiles vanish for even $h$ and are
$$
          a_h=-\frac{h}{2h+1}\,p_h(c)
                           \qquad(h\ {\rm odd}).
$$
They have the required support, pointwise weighted bound and finite sum of squared half-derivative norms by (5) and §3, including the single index $h=1$. To check convergence in Dirichlet norm, each nonconstant summand of $B^{[2]}_D$ is
$$
       -\frac{s^{(4D-1)(h-1)/2+2D}}{2h+1}f_h(s)
                         \qquad(h\ {\rm odd}).
$$
The derivative on $f_h$ is controlled by (7) with the new denominators, and that on the power by (6) with the convergent majorant $\sum_{h\ {\rm odd}} 2Dh/(h(2h+1)^2)$. Thus (17)–(20) apply to linear combinations of the two families. Their mixed diagonal consists of the constant profile alone, proving (23) with the same finite reciprocal sum conclusion as in §8.

For the phase average only, one can even omit the primitive and take the first shift to be one half. On $|\xi|=1$ set
$$
       Y_\xi=-2sP_c(s^2\xi^2),\qquad
       X_\xi=-2sQ_c(s\xi)=C+\frac{s\xi}{2}Y_\xi.
$$
These are defined in $L^2$ of the phase with values in the analytic Dirichlet space including the constant term. Indeed the coefficient in $Y$ at $2k$ is $-2s^k f_{2k+1}$ and
$$
    \sum_{k\ge0}\mathcal D(s^k f_{2k+1})
       =\sum_{k\ge0}\big(\mathcal D(f_{2k+1})+k\|f_{2k+1}\|_2^2\big)
         <\infty
$$
by (5) and the area theorem. Multiplication by $s$ is bounded in this space. The same opposite parity argument gives
$$
                  \mathbb E_\xi\mathscr A(X_\xi,Y_\xi)=a.           \tag{24}
$$
The [coefficient checks](check_angles.py) use $1-\xi X_\xi=(1-\xi)G(s,\xi)^2$ from [MarkContact §1](MarkContact.md#1-the-two-exterior-maps). This follows by substituting $\psi_c(1/(s\xi))=1/(s\xi)+s\xi P_c(s^2\xi^2)$.

At the single phase $\xi=1$ the series are also determined pointwise in $|s|<1$. The critical identity $\psi_c(1/s)=c$ gives
$$
                 Y_1=-2(C-1)/s,\qquad X_1=1,\qquad
                          \mathscr A(X_1,Y_1)=1
$$
since $[s]C=-1/2$. Thus the computable value at the critical phase differs from (24), already because $[s^2]C=1/8\ne0$. The common constant coefficient in the phase is the full function $C(s)$, whose signed energy still needs to be determined.

A control separates the role of the marked critical value from the mixed cancellations. Replace $c(s)$ by $\lambda/s+\epsilon s$ with $0<\lambda<1/4$ fixed and $0\le\epsilon<\min(\lambda,1/4-\lambda)$. Its boundary is an ellipse in the trapping disk $|c|\le1/4$. The map is injective on $0<|s|\le1$ by comparing the two terms in a divided difference. The parameter Green function satisfies $G_M(c(s))\le-\log|s|$ by the maximum principle for subharmonic functions, since $G_M(c(s))+\log|s|$ has limit $\log\lambda$ at zero and vanishes on the circle. Thus the dynamical area estimates at height $-\tfrac12\log|s|$ still apply, and (5) holds with the filled ellipse in the integral. The proofs of (22)–(24) go through with the new $C=sc(s)$ and give $\lambda^2-\epsilon^2$, which varies even at fixed $\lambda$. These ellipses fail both the original capacity normalization and the critical identity $\psi_c(1/s)=c$. The cancellation alone therefore leaves room for different values.
