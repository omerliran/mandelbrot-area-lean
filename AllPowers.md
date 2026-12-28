# An exact sum over all powers of a fixed polynomial

Informal proof for review, 28 December 2026. Let $p$ be monic of degree $D\ge 2$, centered so that its roots $\rho_j$ have sum zero. Repetitions are allowed. Set $m_l=\sum_j\rho_j^l/D$. In the unit Gaussian space of entire functions with weight $e^{-|z|^2}dA/\pi$, put $Z=z$, $d=\partial_z$ and let $J_k$ consist of functions divisible by the polynomial $p(z/\sqrt t)^k$. Here $t>0$ and $J_0$ is the full space. Use the orthogonal projections
$$
                      E_k=P_{J_k}-P_{J_{k+1}} .
$$
They have rank $D$. Their ranges consist of finite combinations of Gaussian evaluation functions and derivatives at the roots, by interpolation. We sum the following series in the natural order.
$$
 \boxed{\displaystyle
       \sum_{k=0}^\infty
         \left(\|E_k d E_k\|_{\rm HS}^2
                  -(2k+1)\frac{D(D-1)}2\right)=t^2|m_2|^2 .}       \tag{1}
$$
For the centered polynomial with original orbit roots $P_n(z)=T$, where $P_0=z$, $P_{n+1}=P_n^2+z$ and $n\ge2$, $m_2=1/4$ by the first two Newton identities. In particular the right side is $t^2/16$ for every target, including repeated roots. The zeroth summand in the difference between two target laws, divided by $t$, tends to the shifted root sum difference for fixed $n$ as $t\to\infty$. Thus the entire target difference in the higher levels is its negative. A summation excluding the initial summand is still needed. The full sum of the velocities in [Directional](Directional.md) (9) gives precisely this initial summand.

## 1. The partial sum is a derivative

For $k\ge1$ put $N=kD$, and let $\Lambda$ be the list of roots repeated $k$ times. Use the normalized determinant
$$
 H_k(t)=\left(\prod_{j<N}j!/t^j\right)
             \frac{\det[e^{t\lambda_i\bar\lambda_j}]}
                  {|\Delta(\Lambda)|^2},
$$
interpreted by continuity for repeated roots. This exists, is positive and gives the evaluation determinant for the full jet list after dividing the alternating rows and columns by their Vandermonde factors. Indeed consecutive divided differences converge to normalized derivative rows. Equivalently the convergent nonnegative Schur sum in §2 defines the value at collisions.

Let $P=P_{J_k^\perp}$, the projection onto the span of the corresponding evaluation vectors. Then
$$
          t\frac{d}{dt}\log H_k(t)
              =\operatorname{Tr}(P Z d P)-N(N-1)/2.                  \tag{2}
$$
For simple nodes put the coordinate vectors
$(t^{j/2}\bar\lambda_i^j/\sqrt{j!})_{j\ge0}$ into a column matrix $V$. Now $P=V(V^*V)^{-1}V^*$ and $t V'=Z d V/2$, so the formula follows on differentiating the Gram determinant. The same calculation applies after column divided differences with respect to the fixed $\bar\lambda_i$, also in their confluent limit.

Differentiation loses at most one order of divisibility, and $Z$ preserves every $J_j$ on its domain. Hence
$$
                     d E_j=E_j d E_j+E_{j-1}d E_j
$$
with $E_{-1}=0$. Summing $[d,Z]=I$ on $J_j^\perp$ leaves only the block across that cut, giving $\|E_{j-1}d E_j\|_{\rm HS}^2=jD$. Thus (2) is the partial sum $F_k(t)$ of the first $k$ terms in (1). For distinct points at fixed degree the off-diagonal entries of the normalized Gram matrix decay exponentially at large $t$, as do their first derivatives. Thus $t^{-1}F_1(t)\to\sum|\rho_j|^2$. With repeated points the same result follows by taking a translated oscillator basis for each group of jets. The group of multiplicity $r$ has trace $tr|\rho|^2+r(r-1)/2$ for $Zd$, and the overlaps between different groups, including entries with $Zd$, are exponentially small times polynomials in $\sqrt t$. Since the centroid is unchanged by the original target shift, subtracting two such traces gives the claimed difference.

## 2. Summation by the Cauchy identity

For a partition $\nu$ padded to length $N$, put $b_\nu=\prod_{(i,j)\in\nu}(N+j-i)$. Then
$$
    H_k(t)=\sum_\nu\frac{t^{|\nu|}|s_\nu(\Lambda)|^2}{b_\nu}
$$
by the alternant computation in [Sections](Sections.md). For comparison use the ordinary Cauchy identity
$$
    H_k^0(t)=\sum_\nu(t/N)^{|\nu|}|s_\nu(\Lambda)|^2
         =\exp\left(\sum_{r\ge2}\frac{|m_r|^2 t^r}{r N^{r-2}}\right).
$$
This holds for $|t|\max|\rho_j|^2<N$, by the product $\prod_{i,j}(1-t\lambda_i\bar\lambda_j/N)^{-1}$, since $m_1=0$.

On any fixed compact set of $t$ the second series tends to $\exp(|m_2|^2t^2/2)$. So does the first. Indeed $b_\nu\ge(N/e)^{|\nu|}$ by grouping the boxes by columns. For each column of height $r$ the factors dominate the $r$ largest integers in $[1,N]$, whose geometric mean is at least $(N!)^{1/N}$. The absolute tail of degrees $\ge l$ on $|t|\le T$ is bounded by $2^{-l}H_k^0(2eT)$ for all sufficiently large $k$. Each fixed coefficient agrees in the limit by $b_\nu/N^{|\nu|}\to1$. This argument also gives convergence of the Schur expansion at repeated nodes. For fixed $N$ one can instead use $b_\nu\ge\prod_i\nu_i!$ and the product identity inside any smaller disk, giving convergence on every compact set.

By local uniform convergence, the derivatives converge as well. Thus (2) proves (1).

## 3. Exact block variance and individual signs for the summands

Write $A_j=E_j d E_j$ and $B_j=E_{j-1}d E_j$ with $B_0=0$. Put
$$
 S_j=\|A_j\|_{\rm HS}^2-(2j+1)D(D-1)/2,\qquad
 F_k=\sum_{j<k}S_j,\qquad F_0=0 .
$$
The block commutators are
$$
 B_{j+1}B_{j+1}^*=I+B_j^*B_j+A_j^*A_j-A_j A_j^*,
 \qquad B_{j+1} A_{j+1}^*=A_j^*B_{j+1}.
$$
The cutting invariant of §1 is $\|B_j\|_{\rm HS}^2=jD$. Define
$$
 U_k=\frac{(kD)^2-\operatorname{Tr}((B_k^*B_k)^2)}2
                    =\|\wedge^2 B_k\|_{\rm HS}^2,\qquad U_0=0.
$$
Then
$$
 \boxed{\displaystyle
 (t\partial_t-1)F_k=U_k,\qquad (t\partial_t-1)S_j=U_{j+1}-U_j .}   \tag{3}
$$

To verify the two trace relations in detail, use $P$ from §1, $N=kD$, $A=P dP$ on its range and $B=P d(I-P)$, whose only nonzero block is $B_k$. The invariance of $P$ under $d$ and the oscillator relation give
$$
 Q=B B^*=I+A^*A-AA^*,\qquad
 F_k=\operatorname{Tr} A^* A-N(N-1)/2 .
$$
The confluent evaluation columns of §1 satisfy $tV'=Zd V/2$. Hence $tP'=\tfrac12((I-P)ZdP+P Zd(I-P))$. In particular
$$
 tF_k'=\|(I-P) Zd P\|_{\rm HS}^2
       =\operatorname{Tr} A A^* Q=\|B_k^* A_{k-1}\|_{\rm HS}^2 .
$$
The identity $\operatorname{Tr} A A^*(A^*A-AA^*)=-\frac12\operatorname{Tr}(A^*A-AA^*)^2$ now proves (3). No assumption of simple roots enters. For at least two distinct roots, $U_k>0$ at each $k\ge1$ since differentiation on the $k$th jet layer supplies one independent outgoing direction for each distinct root. This follows also by applying it to functions with arbitrary prescribed values after division by $p^k$. Thus $F_k/t$ increases strictly, and in fact
$$
 \frac1k \int_0^\infty U_k(t)\frac{dt}{t^2}=\sum_i|\rho_i|^2
 \quad\text{for every }k\ge1.                                     \tag{4}
$$
Indeed $F_k/t$ has derivative $U_k/t^2$, tends to $k\sum_i|\rho_i|^2$ at infinity by §1 and starts at zero by the absence of a linear term in the centered Schur expansion.

There cannot be a corresponding fixed sign for each $S_j$, $j\ge1$. Write $\mu_l=\sum\rho_i^l/D$ for the centered roots as before. For fixed $k$ the expansion at zero from the two partitions of degree two is
$$
 F_k(t)=\frac{(kD)^2}{(kD)^2-1}t^2|\mu_2|^2+O_k(t^3).
$$
Thus $S_j$ is negative at all small positive $t$ when $j\ge1$ and $\mu_2\ne0$. At large $t$ for fixed $j$ and simple roots, the separated clusters in §1 give
$$
 S_j(t)=t\sum_i|\rho_i|^2-(2j+1)D(D-1)/2+o(1),
$$
which is positive. For $\mu_2\ne0$ and simple roots this rules out convexity and concavity of $S_j$ as a function of $t$ for every $j\ge1$.

## 4. Large block order has a definite sign for the quadratic target

For centered fixed roots the whole expansion in $1/N$, $N=kD$, exists locally uniformly on compact $t$ sets, including any prescribed finite number of $t$ derivatives. In particular
$$
 \begin{aligned}
 \log H_k(t)&=\tfrac12t^2|\mu_2|^2+\tfrac1{3N}t^3|\mu_3|^2+O(N^{-2}),\\
 F_k(t)&=t^2|\mu_2|^2+\frac{t^3|\mu_3|^2}{kD}+O(k^{-2}),\\
 S_j(t)&=-\frac{t^3|\mu_3|^2}{D j^2}+O(j^{-3}).
 \end{aligned}                                                      \tag{5}
$$
The last line uses the full expansion one order beyond the one displayed. For the centered shifted $P_n$, $n\ge2$, $\mu_2=1/4,\ \mu_3=-3/4$ independent of the target. Indeed the centered $P_2-T$ is $z^4-z^2/2+z-7/16-T$, and the first three normalized moments are unchanged by squaring and adding a linear polynomial. Thus for every fixed $t>0$ the summands of (1) are eventually negative, increasing and concave in $j$ (ordinary second difference negative). The partial sums approach their value from above. No extrapolation of this sign to small $j$ is justified.

Here is a proof that also handles target differences. Use the power-sum definition of the Schur polynomials and put $x=1/N$. At homogeneous size $l$, for $\nu\vdash l$, define
$$
 J_\nu(x)=x^l\,s_\nu(p_r=\mu_r/x)\,s_\nu(p_r=\bar\mu_r/x)
                     \prod_{(i,j)\in\nu}(1+(j-i)x)^{-1}.
$$
It is analytic at zero, since $\mu_1=0$ allows at most $l/2$ power sums on each side. Its value at $x=1/N$ gives the term in the expansion of $H_k$ in §2 without $t^l$, whenever $l\le N$. For any fixed $T\ge1$ there is a constant $c>0$ such that, on $|x|=c/l$,
$$
                   \sum_{\nu\vdash l}|J_\nu(x)|\le C_T (2T)^{-l}.
$$
Indeed the denominator costs at most $2^l$ for $c\le1/2$. Apply Cauchy-Schwarz and the formal Cauchy identity. The absolute square sum on either side after multiplication by $|x|^l$ is the coefficient of $z^l$ in
$$
           \exp\left(\sum_{r\ge2}|\mu_r|^2 |x|^{r-2} z^r/r\right).
$$
This is uniformly bounded at $z=4T$ for sufficiently small $c$ by the fixed bound on the roots. The formal Cauchy identity for arbitrary power sums at a fixed degree also follows from the ordinary identity by algebraic independence of the first $l$ power sums in $l$ variables. Taylor expansion through order $m$ for $l\le cN/2$ now costs total remainder $O_{T,m}(N^{-m-1})$ by Cauchy estimates and the convergent sum of $2^{-l}l^{m+1}$. For larger $l$, all formally computed coefficients have exponential tails by the same bound, and the actual $H_k$ tail is exponential by the estimate in §2. This justifies summation and differentiation to every fixed order. Local nonvanishing near the exponential limit justifies taking the logarithm.

At first order the correction from the denominator product has coefficient minus the sum of the box contents. This sum changes sign on transposing the partition. The constant numerator coefficients at $x=0$ are equal on transposed partitions, since only powers of $p_2$ are then used, and transposition replaces $p_r$ by $(-1)^{r-1}p_r$. Thus the denominator correction cancels. The Cauchy identity gives the remaining first-order coefficient in (5).

### An exact cancellation through order $D-3$ after averaging targets

For centered $P_n-T$ with $n\ge2$, write $\langle F_k\rangle_R$ for the angular average at $T=R e^{i\theta}$ and use the same notation for the individual $S_j$. For fixed $D=2^n$, $R_2>R_1>0$ and $t>0$ we have
$$
 \boxed{\begin{aligned}
  \langle F_k\rangle_{R_2}-\langle F_k\rangle_{R_1}
    &=\frac{(R_2^2-R_1^2)t^D}{(kD)^{D-2}}+O(k^{1-D}),\\
  \langle S_j\rangle_{R_2}-\langle S_j\rangle_{R_1}
    &=-\frac{(D-2)(R_2^2-R_1^2)t^D}{D^{D-2} j^{D-1}}
                          +O(j^{-D}).
 \end{aligned}}                                                      \tag{6}
$$
Again this is a fixed-degree conclusion. Its coefficient is elementary and the tail sign is strict.

By Newton's identities $\mu_r$ for $r<D$ are independent of the target and $\mu_D=\mu_D(0)+T$. For any numerator term of $J_\nu$, each appearance of a power sum $p_r$ costs $x^{r/2-1}$ after allocating the factor $x^{l/2}$ to that side. Thus a target-dependent term costs at least $x^{D/2-1}$ on one side. To survive angular averaging, there must be a target occurrence and a conjugate target occurrence. This costs at least $x^{D-2}$, and equality requires exactly one occurrence of $p_D$ on each side, with all remaining power sums of index two and no denominator corrections. The coefficient of an unbalanced term at order exactly $D/2-1$ vanishes after summing over partitions, since without denominator corrections the Cauchy identity pairs equal indices. This also excludes products of two lower-order unbalanced terms contributing to the first angular coefficient of $\log H_k$. Applying the ordinary Cauchy identity at equality gives the difference in $\log H_k$ at order $D-2$ as $(R_2^2-R_1^2)t^D/D$. The same uniform estimates over the two compact target circles justify the averaging of all asymptotic coefficients. Logarithmic differentiation and taking one further difference give (6).

### Sign of the initial target perturbation

For fixed $k$, the first term of the angular difference for $F_k$ above as $t\to0$ is
$$
  D k^2 (R_2^2-R_1^2)t^D
              \sum_{l=0}^{D-1}\frac{(kD-l-1)!}{(kD+D-l-1)!}
                +O_k(t^{D+1}).                                    \tag{7}
$$
Only partitions of size $D$ enter the coefficient, since no smaller size depends on the target. The coefficient of $p_D$ in $s_\nu$ is $(-1)^l/D$ on hooks $(D-l,1^l)$, zero elsewhere, by the expansion of the power sum into hooks. Equivalently this follows by setting all other power sums equal to zero in Jacobi-Trudi and expanding the single nonzero entry of degree $D$. The coefficient of $T$ in $p_D$ for the repeated roots is $kD$. The product of the hook denominators is the inverse of the displayed factorial ratio.

The leading coefficient in (7) is strictly decreasing in $k\ge1$ when $D\ge3$. After taking out the positive multiple of $(kD)^{2-D}$, the remaining sum has a convergent expansion in $1/(kD)$ with nonnegative even coefficients and vanishing odd coefficients. Indeed the contents $a=-l,\ldots,D-1-l$ reverse sign on the transposed hook, and $\prod_a(1+a x)^{-1}$ is the moment generating function of $-\sum_a a X_a$ for independent unit exponential variables. This proves strict negativity of the initial angular difference of every $S_j$, $j\ge1$. At large $t$ it is positive for each such $j$ if the roots over both circles are simple and the squared root sum has positive angular difference. For exterior circles the latter follows by subharmonicity and nonconstant local inverse branches. Together with (6), this excludes either global sign in the summation of the target differences.

## 5. Localization of the variance integral

For fixed centered roots put $L=\max_i|\rho_i|^2$. The measure on $\tau>0$ given by
$$
                   \frac{U_k(k\tau)}{k^2\tau^2}\,d\tau
$$
has mass $\sum_i|\rho_i|^2$ by (4). It is uniformly tight away from zero and infinity as $k$ varies. In fact
$$
 \int_0^\epsilon\frac{U_k(k\tau)}{k^2\tau^2}\,d\tau
          \le e^4 L^2\epsilon,\qquad
 \int_R^\infty\frac{U_k(k\tau)}{k^2\tau^2}\,d\tau
          \le \frac{D(D-1)}{2R},                                  \tag{8}
$$
provided $e^2\epsilon L\le D/2$. To prove the first inequality use the positivity of the Schur expansion, so $\log H_k$ is convex in $\log t$. Hence, at $t=k\epsilon$,
$$
 F_k(t)\le\log H_k(et)-\log H_k(t)\le\log H_k^0(e^2 t)
               \le e^4 L^2 t^2
$$
by the comparison in §2 and $|\mu_r|\le L^{r/2}$. Divide by $k^2\epsilon$ and use (3). The second bound follows from $\operatorname{Tr}R_k=kD$ and rank at most $D$.

At the opposite end, if the roots are distinct with minimum separation $\delta>0$, then uniformly for $1\le k\le c_\delta t$,
$$
 \begin{aligned}
 F_k(t)&=kt\sum_i|\rho_i|^2-k^2D(D-1)/2+O_p(e^{-c'_\delta t}),\\
 S_{k-1}(t)&=t\sum_i|\rho_i|^2-(2k-1)D(D-1)/2+O_p(e^{-c'_\delta t}).
 \end{aligned}                                                      \tag{9}
$$
Use normalized translated monomials of degree $l<k$ at each scaled root. They are exactly orthonormal within each group. Their Gaussian probability density has squared radius about the center distributed as $\operatorname{Gamma}(l+1,1)$. Outside the centered disk of radius $\sqrt t\,\delta/3$, the mass is at most $2^{l+1}e^{-t\delta^2/18}$ by the exponential moment at $1/2$. Take $c_\delta$ small enough for exponential decay, also for $l\le k+1$. The disks are disjoint, so Cauchy-Schwarz gives exponentially small overlaps between distinct groups. Under $Zd$ only adjacent translated degrees are added with coefficients polynomial in $t$ for these degrees. Thus the same estimate holds for cross entries of this operator after reducing the exponential constant. The Gram matrix and inverse differ from identity by exponentially small errors in operator norm, since $kD=O_p(t)$. The individual diagonal entries of $Zd$ are $l+t|\rho_i|^2$, proving (9) on summation. The estimate is uniform over compact sets of simple roots with common bounds and separation.

The scale $t$ proportional to $k$ is consequently essential in (4), and (9) identifies the plateau in the angular difference of the $S_j$ through $j+1\le c_\delta t$. In particular its leading coefficient is already the unknown squared root sum difference. Taking a fixed number of large-$k$ corrections from (5) or (6) at fixed $t$ does not control this regime.
