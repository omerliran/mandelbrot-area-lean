# Recovering the constant moment from high moments of the critical orbit

Informal proof, 29 December 2026. Use $dm=dA/\pi$, $P_m(c)=f_c^{m+1}(0)$ with $f_c(z)=z^2+c$, and let $H_*$ be the union of attracting components of periods at least two. Write
$$
 u_k(h)=\int_{H_*} h(c)(-c/2)^k\,dm(c),\qquad u_k=u_k(1).
$$
We want $u_0=a-3/8$ by the [exceptional-area result](swarm/exceptional/ZeroExceptional.lean). The following statements about $H_*$ do not need that equality.

We construct a polynomial $Q_N(c)=\sum_{k\ge N} p_{N,k}(-c/2)^k$ with rational coefficients from a difference of two consecutive critical iterates and the two fixed multipliers. For **every** fixed $b\ge0$,
$$
  \boxed{\displaystyle
        \int_{H_*}|1-Q_N|\,dm
          +\sum_{k\ge N}|p_{N,k}|(1+k)^b 8^{-k}\ \longrightarrow\ 0.}   \tag{1}
$$
Consequently for every bounded density $h$, if $v_k=u_k(h)+O((1+k)^b8^{-k})$, then
$$
                   u_0(h)=\lim_N\sum_{k\ge N} p_{N,k}v_k.             \tag{2}
$$

The base $1/8$ is optimal for a rule that works on all the bounded densities. Section 6 allows arbitrary subexponential losses at this base if the weights are chosen for the error envelope. In contrast, the [large-moment formula](MomentPowers.md#5-what-the-large-moments-actually-contain) alone gives an error $o(k^{-4})$. Formula (2) needs more information and by itself is still a limit.

## 1. A power series at the fixed point

Write
$$
 c=c(\lambda)=\lambda(2-\lambda)/4,\quad \alpha=\lambda/2,\qquad
 d_j=f_c^j(0)-\alpha.
$$
Thus $d_0=-\lambda/2$, $d_{j+1}=\lambda d_j+d_j^2$ and $d_1=-\lambda^2/4$. On $0<|\lambda|<1$ the orbit tends to the attracting fixed point, so
$$
   \kappa=\lim_j d_j/\lambda^j,\qquad
   A(\lambda)=(\lambda-1)\kappa/\lambda
$$
exist locally uniformly. Indeed in a small neighborhood of any such parameter, fix a common contraction rate $r$ with $|\lambda|<r$ and $r^2<|\lambda|$. After finitely many iterations all nearby orbits stay in the contraction disk. Sum the differences $d_j^2/\lambda^{j+1}$. At zero, $d_j$ has order at least $j+1$, and $|d_j/\lambda^{j+1}|\le1$ for $|\lambda|\le1/2$ and $j\ge1$, by the product bound starting at $1/4$ with successive factors at most $1+2^{-j}$. Hence the series also converges across zero.

Put $\Delta_m=P_m-P_{m-1}$ for $m\ge1$. The sum starting at $j=m$ has order at least $m+1$. Therefore
$$
     A_m(\lambda)=\frac{\Delta_m(c(\lambda))}{\lambda^{m+1}}
             = A(\lambda)+O(\lambda^m),\qquad A(0)=1/4 .              \tag{3}
$$
In particular $\Delta_m$ is divisible by $c^{m+1}$.

We need only the following rough quantitative bounds.
$$
   \frac{|\lambda|(1-|\lambda|)^2}{4}\le|\kappa|\le2|\lambda|,
   \qquad
   |A_m(\lambda)|\le C(1-|\lambda|)^{-2}.                            \tag{4}
$$
Here is a proof. In the dynamical variable the same contraction series near $\alpha$ gives a holomorphic coordinate with derivative one conjugating $f_c$ to multiplication by $\lambda$. Its inverse $\psi$ is univalent on a maximal open disk of radius $\rho$ centered at zero and satisfies
$$
          \psi(0)=\alpha,\qquad
          \psi'(0)=1,\qquad \psi(\lambda z)=\psi(z)^2+c .
$$
Its image omits zero by differentiation, hence $\rho\le4|\alpha|$ by the quarter theorem. At some $|z_*|=\rho$ we must have $\psi(\lambda z_*)=c$. Otherwise the right square root of $\psi(\lambda z)-c$ extends to a larger disk, since there is no zero even inside and $|\lambda|<1$. This extension is automatically injective there by squaring and using injectivity on the smaller disk.

Now $f_c^j(0)=\psi(\lambda^j z_*)$ for $j\ge1$, so $\kappa=z_*$. Koebe growth at $\lambda z_*$ gives $|\lambda|^2/4=|c-\alpha|\le|\lambda|\rho/(1-|\lambda|)^2$, proving both bounds on $\kappa$. Apply the same growth estimate at $\lambda^m z_*$ and $\lambda^{m+1}z_*$ and subtract, using the triangle inequality, to obtain the second part of (4).

It follows that
$$
               \frac1{A(\lambda)}=\sum_{j\ge0} b_j\lambda^j,
       \qquad b_j\in\mathbb Q,\qquad |b_j|\le C(j+1)^3 .            \tag{5}
$$
Use (3) for rationality and Cauchy's estimate at radius $j/(j+1)$ for $j\ge1$. Thus all coefficients needed below can be obtained by finite rational arithmetic.

## 2. The polynomial

Let $\lambda,\mu=2-\lambda$ be the two roots of $x^2-2x+4c=0$, and put
$$
 S_j=\lambda^{-j}+\mu^{-j},\qquad
 S_0=2,\quad S_1=1/(2c),\quad
 S_{j+2}=S_{j+1}/(2c)-S_j/(4c).
$$
For $N\ge16$ choose
$$
   K=2N,\qquad m=N^5,\qquad L=2\lfloor\sqrt N/2\rfloor,
     \qquad h_N=\lfloor(\log_2 N)/12\rfloor .
$$
Use the following formula, where the apparent singularity at zero is removable.
$$
 \begin{aligned}
       R_N&=1-\Delta_m\sum_{j=0}^{K-1} b_j S_{m+1-j},\\
       Q_N&=R_N\big((1-S_L/2)(1-S_L)\big)^{h_N}.                                    \tag{6}
 \end{aligned}
$$
In fact $R_N$ is a polynomial by the recurrence for $S_j$ and the order of $\Delta_m$. At zero use the small root $\lambda$. The part of the subtracted term from $\lambda$ is $A_m(\lambda)\sum_{j<K}b_j\lambda^j=1+O(\lambda^K)$ by (3). The part from $\mu$ starts at degree at least $m+1$. Thus $R_N$ is divisible by $c^K$, and the last factor in (6) costs at most $2Lh_N\le N$ degrees there. This proves the required vanishing. It is the last factor in (6) that will suppress errors at the points $c=1/4$ and $c=-3/4$.

## 3. The integral on the attracting components

On $H_*$ both fixed multipliers are repelling. The area formula for $c(\lambda)$ gives for $j>4$
$$
 \int_{H_*}|S_j|\,dm
       \le\int_{|\lambda|>1}|\lambda|^{-j}|1-\lambda|^2\,dm(\lambda)/4
       \le \frac2{j-4}.
$$
Both preimages are counted in this single integral. Also $|\Delta_m|\le4$ on $M$, so
$$
          \int_{H_*}|1-R_N|\,dm\le C K^4/(m-K-2).
$$
Since $|S_L|\le2$ on $H_*$, for $L>4$ the binomial theorem for the product (bounding its absolute coefficient sum at two by $6^{h_N}$) now gives
$$
       \int_{H_*}|1-Q_N|\,dm
          \le C\,6^{h_N}\left(\frac{K^4}{m-K-2}+\frac1{L-4}\right)
          =O(N^{-1/4}).                                             \tag{7}
$$

## 4. Coefficient size at the critical radius

We prove that $Q_N$ and each fixed number of its derivatives go to zero uniformly on $|c|=1/4$. The only point needing a correction is the cusp. For $c$ on this circle other than $1/4$ write $t=|1-4c|^{1/2}$. On the complex disk $|z-c|\le\epsilon t^2$ with sufficiently small absolute $\epsilon$, take
$$
    s=\sqrt{1-4z},\quad \lambda=1-s,\quad \mu=1+s,\qquad
      |\lambda|\le1-bt,\quad |\mu|\ge1+bt,\quad |s|\le 2t             \tag{8}
$$
for some absolute $b>0$. At the center, $\Re s\ge t/\sqrt2$, and $|\lambda\mu|=1$. Choosing $\epsilon$ small gives (8) since $s$ changes by $O(\epsilon t)$. The two moduli also stay bounded away from zero by the product.

Put $B_K(x)=\sum_{0\le j<K} b_jx^j$. On $|x|\le1-bt/2$ the analytic function $1-A_m(x)B_K(x)$ is bounded by $C K^4 t^{-2}$ by (4)–(5). It vanishes to order at least $K$ at zero, so its value at $\lambda$ is at most $C K^4 t^{-2}e^{-bKt/2}$ in modulus. For the other root the expression to subtract is
$$
         A_m(\lambda)(\lambda/\mu)^{m+1}B_K(\mu).
$$
Its modulus is at most $C K^4 t^{-2}e^{-bmt}$, using $|\mu|\ge1$ and $K\le m$. We have bounded $R_N$ on the entire disk.

On the same disk we have
$$
         |(1-S_L/2)(1-S_L)|\le C L^2 t^2 e^{C L t}.
$$
For small $t$ expand $(1\pm s)^{-L}$ together, canceling the linear terms in their sum and bounding the second derivatives on the segments to $\pm s$. For $t$ bounded below use the absolute lower bounds on $|\lambda|$ and $|\mu|$. Since $Lh_N=o(K)$, Cauchy's estimate gives for every fixed integer $d\ge0$, with $h=h_N$,
$$
    |Q_N^{(d)}(c)|
        \le C_d K^4 (C L^2)^h t^{2h-2-2d} e^{-bKt/4}.
$$
The right side tends uniformly to zero, since the maximum of $t^j e^{-bKt/4}$ is $(4j/(ebK))^j$ for $j>0$. Indeed $L^2\le N$ and $h$ grows like a positive constant times $\log N$, so the log of the bound is at most $-h\log N+O(h\log h+\log N)$ for each fixed $d$. Include the cusp by continuity.

On $c=e^{i\theta}/4$ the Fourier coefficients are $p_{N,k}(-1/8)^k$. Integrating by parts an integer number $d>b+1$ of times for the exponent in (1) proves its second assertion. This establishes (1) and (2).

## 5. Testing the full leading oscillation

We can now compute what this rule does to **all** the terms of the oscillatory profile in [MomentPowers (1)](MomentPowers.md#5-what-the-large-moments-actually-contain), with the true scale retained. Write
$$
 T=3\pi^2/8,\qquad x_{qj}=Tq^2 4^{-j},\qquad
 v_k=\frac{a F(\log_4 k)}{k^4}
   =a\sum_{\substack{q\ge1\ {\rm odd}\\ j\in\mathbb Z}}
       \frac{x_{qj}^4}{T^2 q^4} e^{-k x_{qj}/2},\qquad k\ge1.
$$
Although $u_k/v_k\to1$, the replacement gives
$$
     \boxed{\displaystyle
       \lim_N \sum_{k\ge N}p_{N,k}v_k
             = a\,C_*,\qquad
       C_*=\sum_{x_{qj}<2\log(8/3)}
                   \frac{x_{qj}^4}{T^2 q^4}<\frac1{16}.}            \tag{9}
$$
Here and below the range of $q,j$ is the same as for $v_k$. Since the main cardioid and the period-two disk give $a\ge7/16$, the replacement loses strictly more than $9/256$ of normalized area.

Indeed the artificial moments are carried by $c=-2e^{-x_{qj}/2}$. On $[-2,0]$ the real polynomials $Q_N$ are uniformly bounded and converge pointwise to the indicator of $[-2,-3/4)$. We give the details since no separation of the atoms from $-3/4$ is assumed.

Use $\lambda=-r$, $\mu=2+r$, $0\le r\le2$. On the closed $\lambda$ disk the polynomial $A_m$ is $O(m^2)$ by (4) for $|\lambda|\le1-1/m$ and by $|\Delta_m|\le4$ on the remaining annulus, where the parameter belongs to $M$ by the cardioid formula. The same maximum argument as in §4 now yields
$$
 |R_N|\le C m^2 K^4 r^K \quad(0\le r\le1).
$$
For $1\le r\le2$ we have $|R_N-1|\le C K^4 r^{-m+K}$ directly from $|\Delta_m|\le4$. Put $h=h_N$ and $D_L=(1-S_L/2)(1-S_L)$. Evenness of $L$ gives
$$
  |D_L|\le1\quad(r\ge1),\qquad
  |D_L|\le 6\min(1,r)^{-2L}\min(1,L|1-r|+2^{-L}) \quad (r>0),
$$
using $|1-r^{-L}|\le L|1-r|\min(1,r)^{-L}$ for $r$ near one. Hence for some absolute $b'>0$,
$$
 |Q_N-\mathbf1_{\{r\ge1\}}D_L^h|
  \le C m^2 K^4 6^h e^{-b'N|1-r|}
                         \min(1,L|1-r|+2^{-L})^h .
$$
At zero use the continuous value, interpreting the second term on the left as zero there. This bound vanishes uniformly by separating $|1-r|\le N^{-3/4}$ from its complement. The retained term tends to one at $r>1$, and to zero at $r=1$ since $S_L=1+3^{-L}$ there. This proves the real interval assertion.

For $c$ near zero we also have $|Q_N(c)|\le C|c|$ by §4 and the vanishing there. This gives a summable majorant for the test on the atomic measure, using convergence of the series for $v_1$. Dominated convergence proves the equality in (9). For its bound, $T^2<14$ and $\sqrt{2\log(8/3)/T}<3/4$ by $31/10<\pi<22/7$ and $e>8/3$. Thus only $j\ge1$ occur, with $q=1$ the only possibility at each of $j=1,2$. Bound the remaining sums of $q^4$ by $(3\cdot 2^j/4)^5$. This gives
$$
       C_*<14\left(2^{-8}+2^{-16}+(3/4)^5
                         \sum_{j\ge3}8^{-j}\right)
            =\frac1{16}-\frac3{16384}.
$$

## 6. A sharp tolerance and missing exponents

The following result is existential and improves the range of errors in (1) if the polynomial may depend on the tolerance. Let $\tau_k>0$ satisfy $\limsup \tau_k^{1/k}\le1/8$. Also allow any set $\Lambda$ of missing indices of natural density zero. For any $\epsilon>0$, $N\ge1$, and any bounded function $F_0$ constant separately on each component of $H_*$, there exists a polynomial
$$
  P=\sum_{\substack{k\ge N\\ k\notin\Lambda}} p_k(-c/2)^k,\qquad
  \int_{H_*}|F_0-P|\,dm+\sum_k|p_k|\tau_k<\epsilon .                  \tag{10}
$$
Thus even the separate component masses can be recovered. The possible error using $u_k(h)+O(\tau_k)$ is bounded by $\epsilon$ times the sum of $\|h\|_\infty$ and the implied constant. This requires knowledge of which indices to omit.

Suppose (10) fails. Apply Hahn–Banach to the span of the pairs $((-c/2)^k,\tau_k e_k)$ for the allowed $k$ in $L^1(H_*)\oplus_1\ell^1$. Separating $(F_0,0)$ gives a bounded function $h$ with $\int_{H_*}F_0h\,dm\ne0$ and $|u_k(h)|\le C\tau_k$ at those indices. Its Cauchy transform $D$ is continuous in the plane and in the exterior of the radius-two disk is given by
$$
                D_*(z)=\sum_{k\ge0}(-2)^k u_k(h)z^{-k-1}.
$$

This series actually converges on $|z|>1/4$. Indeed the portion on the allowed indices does. If the complementary series had inner radius $R>1/4$, [Fabry's gap theorem](https://encyclopediaofmath.org/wiki/Fabry_theorem) in $1/z$ would give a natural boundary at $|z|=R$, since its support has density zero. But the complementary series continues along the entire positive real ray $z>1/4$ as $D$ minus the allowed series. The real critical orbit there increases without a real fixed point.

The open disk of radius $1/4$ and its boundary except $q=1/4$ lie in the main cardioid by its multiplier parametrization. Moreover $q$ does not belong to the closure of any single component of period $p\ge2$. Otherwise a limiting $p$-cycle for $f_q$ would have multiplier of modulus at most one for the $p$th iterate. All cycles other than $1/2$ are repelling, since the closed disk $|z|\le1/2$ is invariant and $|f_q(z)-1/2|=|z-1/2|\,|z+1/2|$ strictly decreases the distance there except at $1/2$. A collision at $1/2$ is impossible because the polynomial quotient $(f_c^p(z)-z)/(f_c(z)-z)$ has value $p$ at $(q,1/2)$ by iterating $u\mapsto u+u^2$.

Consequently $D_*$ is holomorphic near the closure of each such component $V$. We have $D=D_*$ on the connected exterior and therefore on $\partial V\subset\partial M$ by continuity. It follows that $\int_V h\,dm=0$.

For detail, $D-D_*$ is continuous with distributional $\bar\partial$ derivative $h\mathbf1_{H_*}$ near $\overline V$. Localizing by a smooth cutoff gives a compactly supported $L^2$ function with $\bar\partial$ derivative in $L^2$, hence both first derivatives in $L^2$ by Plancherel. On almost every horizontal line it is absolutely continuous on bounded intervals by one-dimensional Sobolev theory and Fubini. Its horizontal derivative integrates to zero on each interval of that line in $V$ since both endpoint values vanish. Do the same vertically. This proves the integral assertion with no regularity assumption on the boundary. Summing with the constants of $F_0$ gives the required contradiction.

Conversely for any $\rho>1/8$, the [small component argument](MomentPowers.md#1-small-components-near-each-boundary-point) gives a disk in $H_*$ near $q$ where $|c/2|<\rho$. Its indicator changes the total mass by a positive amount while changing the moments by $O(\rho^k)$. This proves sharpness for bounded densities. It also explains why controlling only the nearest singularity is insufficient. The explicit discrepancy in (9) tests the actual quadratic recurrence separately.

## 7. Exact checks

The [finite checker](check_moment_tail.py) computes the reciprocal series by iterating the normalized $d_j$ recurrence. For small test parameters it verifies the coefficients against direct composition of the full critical polynomials, the reciprocal-root identity and the cancellation of low powers with the cusp factors included. It also checks the rational constants in the discrepancy test. These finite calculations do not certify the estimates at unbounded degree or the area value.
