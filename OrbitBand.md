# How many temperature derivatives isolate the first band?

Informal proof, 1 January 2027. Use the notation of [NegativeBands](NegativeBands.md),
$$
  G=\log|\Phi|\text{ off }M,\quad G|_M=0,\quad d=2^n,\quad
  L_n(c)=P_n'(c)/d,\quad dm=dA/\pi,\quad a=m(M).
$$
We use the absolutely convergent integral at real $t>d$
$$
 \begin{aligned}
     C_n(t)&=\int_{\mathbb C}|L_n|^2 e^{-2tG}dm-\frac1{t-d},\\
     S_{n,p}(t)&=\frac{(-1)^{p-1}}{(p-1)!}C_n^{(p-1)}(t),\\
     X_{n,p}(t)&=4b^{p+1}\big(b S_{n,p+1}(t)-S_{n,p}(t)\big),
                \qquad b=t+d,\quad p\ge2.
 \end{aligned}
$$
Here $p$ is an integer. In the integral these derivatives are simply powers of $-2G$, hence use only the exterior. The two adjacent derivatives, including the explicit subtractions, give
$$
                  \boxed{X_{n,2n}(2d)\longrightarrow a.}             \tag{1}
$$
For this family the linear growth in $n$ is necessary. More precisely, as $p\to\infty$, $p=o(d)$,
$$
  \boxed{\displaystyle
      X_{n,p}(2d)=a+o(1)
          -\big(72\mathcal N+o(1)\big)d(3/5)^{p+1},\qquad
   \mathcal N=\sum_j|[w^j]p_3(\Psi(w))|^2\ge1/64,}                    \tag{2}
$$
where $p_3(c)=-c/4-c^2/8$. Thus convergence to the area in this regime is equivalent to
$$
                p-\frac{n\log2}{\log(5/3)}\to+\infty .
$$
Every bounded sequence of orders gives divergence to $-\infty$. These statements concern the explicit two-derivative formula above. The tests in [BandImages](BandImages.md) use other input.

## 1. The shift in the signed coefficient

Write $c_m=[w^m]\Psi(w)$, $H_h=[w^h]P_n(\Psi(w))$. For the coefficients $A_h=A_h(L_n)$ in [NegativeBands (4)](NegativeBands.md#2-moving-the-mellin-evaluation) one has
$$
  A_h=\frac hd H_h,\qquad
  A_d=1,\qquad A_h=0\quad(1-d<h<d\text{ or }h>d),\qquad
              \sum_{h<0}\frac{|A_h|^2}{|h|}\le\frac1d.                \tag{3}
$$
Indeed differentiate the Laurent series and use nonnegativity of $\int_M|L_n|^2dm$ for the last bound. Throughout the first band,
$$
             A_{m-d}=\tfrac12(1-m/d)c_m,\qquad 2-2d<m\le1,            \tag{4}
$$
by the coefficient $p_1(c)=-c/2$ of the dynamical inverse, as in [BandImages §1](BandImages.md#1-rotating-once-at-half-an-orbit-turn). The next term begins precisely at $h=2-3d$.

By the Mellin expansion,
$$
        C_n(t)=\int_M |L_n|^2dm+\sum_{h<0}\frac{|A_h|^2}{t-h}.
$$
This also gives continuation to $t>1-d$, including $t=d$ after the explicit subtraction. Therefore
$$
   X_{n,p}(t)=4\sum_{m\le1} |A_{m-d}|^2 m
                           \left(\frac b{b-m}\right)^{p+1}.          \tag{5}
$$
In particular the power in the prefactor of $X$ must be $p+1$, since
$b/(t-h)^{p+1}-1/(t-h)^p=(d+h)/(t-h)^{p+1}$.

For $b\to\infty$, $p=o(b)$, the portion in (4) tends to $\sum_m m|c_m|^2=a$. Indeed the multipliers $(1-m/d)^2(b/(b-m))^{p+1}$ there are bounded and tend to one at every fixed $m$. For $m\le2-2d$ all terms have the same negative sign. When $1<b\le C d$ their absolute sum costs
$$
                O_C\left(d\left(\frac b{b+2d-2}\right)^{p+1}\right).
$$
To see this, factor out $|A_{m-d}|^2/|m-d|$, use $|m||m-d|/(b-m)^2=O(1)$, and bound the remaining $p-1$ powers at $m=2-2d$. This proves (1), since $2(3/5)^2=18/25<1$. It also gives the continued test $X_{n,2}(-d+\sqrt d)\to a$ from just the first and second derivatives.

## 2. The first error term

At $t=2d$ divide the absolute contribution of $m\le2-2d$ by $d(3/5)^{p+1}$. The result is
$$
       4\sum_{m\le2-2d}\frac{|m|}d
        \left(\frac{m-d}{d}\right)^2 |H_{m-d}|^2
                    \left(\frac{5d}{3d-m}\right)^{p+1}.              \tag{6}
$$
For $m\le-3d$ the same proof as above bounds this part by $O((5/6)^{p-1})$. For $-3d<m\le2-2d$, put $j=m+2d$. We have exactly
$$
              H_{j-3d}=[w^j]p_3(\Psi(w))-c_{j-2d}/2
$$
for large $d$, since $p_5$ starts at most at $h=3-5d$. The second summand tends to zero in squared sum on $-d<j\le2$. The first is square summable, with leading coefficient $-1/8$ at $j=2$. The weights in (6) are uniformly bounded for $p=o(d)$ and tend to $72$ at every fixed $j$. This proves (2). For bounded $p$ just the $j=2$ term of the unscaled negative tail costs at least a positive constant times $d$ while the first band stays bounded.

## 3. Combining orders reduces the cost to order $n/\log n$

There is a shorter derivative formula. The distinction is that we now allow a combination of orders. Put
$$
  z(m)=\frac{3d}{3d-m},\qquad
  \mathcal X_n(F)=4\sum_{m\le1}m|A_{m-d}|^2 z(m)^3 F(z(m)).
$$
For $F(z)=\sum_{r=0}^N f_r z^r$, this is exactly $\sum_r f_r X_{n,r+2}(2d)$, using derivatives through order $N+2$ at a single positive argument. All integrals converge absolutely.

Use the higher bands themselves as interpolation nodes,
$$
  z_k=\frac3{3+2k},\qquad
      F_N(z)=\prod_{k=1}^N\frac{z-z_k}{1-z_k}.
$$
Let $N=N_n$ be the least positive integer such that $d(3/2)^N/N!\le n^{-2}$. Then
$$
   \boxed{\displaystyle
        \mathcal X_n(F_{N_n})\to a,\qquad
               N_n\sim\frac{n\log2}{\log n}.}                        \tag{7}
$$
Even the sum of the absolute values of the terms with $m\le2-2d$ goes to zero. The size of the coefficients in this linear combination is moderate,
$$
             \sum_r |f_r|=\prod_{k=1}^N(1+3/k)=\binom{N+3}3.
$$
The degree asymptotic follows from Stirling's formula.

To prove convergence, put $u=-m/(2d)$, so $z=z(m)=3/(3+2u)$. Then
$$
                     F_N(z)=z^N\prod_{k=1}^N(1-u/k).                \tag{8}
$$
On the first band $2-2d<m\le0$, this is in $[0,1]$. At each fixed $m\le1$ it tends to one since $N=o(d)$, including the growing term $m=1$. Thus the first band gives $a$ by (4). For $u\ge N$ use
$$
           |F_N(z)|\le\frac{(zu)^N}{N!}\le\frac{(3/2)^N}{N!}.
$$
The sum of $4|m||A_{m-d}|^2 z(m)^3$ on the whole tail is $O(d)$ by (3). Hence the part with $u\ge N$ tends to zero.

It remains to treat $1-1/d\le u<N$. Let $r$ be a nearest integer to $u$, $1\le r\le N$. In (8), the product before $k=r$ costs at most $\prod_{k<r}(r+1-k)/k=r$, and that after it is at most one. Thus
$$
                      |F_N(z)|\le z^N |u-r| .                       \tag{9}
$$
Retain $j=-m$ and use the square-summable array of [BandImages (4)](BandImages.md#1-rotating-once-at-half-an-orbit-turn),
$$
     a_{k,\ell}=[w^{-\ell}]p_{2k+1}(\Psi(w)),\qquad
     H_{m-d}=\sum_{k=0}^{\lfloor(j+1)/(2d-1)\rfloor}a_{k,j-2dk},
     \qquad
     \sum_{k,\ell}(1+k+|\ell|)|a_{k,\ell}|^2<\infty .
$$
By (3) and (9) the absolute summand of $\mathcal X_n$ is bounded by $C d z^N |u-r|\,|H_{m-d}|^2$, since $|m|(1-m/d)^2z^3\le C d$. In Cauchy–Schwarz with the displayed weights, the reciprocal sum is at most
$$
         \frac1{1+r+|j-2dr|}+\frac{C\log(2+r)}d .
$$
Indeed for $k\ne r$ one has $|j-2dk|\ge d|k-r|$ and all indices are $O(r)$. After multiplying by $d |u-r|=|j-2dr|/2$ the bound is $O(1+\log(2+r))$. Each input occurs in only one output row. Since $z\le3/4$ and $z\lesssim1/r$ here, the entire intermediate contribution is $O((3/4)^{N-1})$. This proves (7).

## 4. Optimal degree for absolute suppression of the other bands

Suppose $F$ can vary with depth and $|F(1)|$ stays bounded below by a fixed positive number. Suppose the absolute contribution
$$
             \sum_{m\le 2-2d}4|m||A_{m-d}|^2 z(m)^3 |F(z(m))|
$$
stays bounded. Then its degree $N$ must satisfy
$$
          \boxed{\displaystyle
             \liminf_{n\to\infty}\frac{N\log n}{n}\ge\log 2 .}         \tag{10}
$$
It is enough to argue at depths with $N\le n$. For each $1\le k\le N+1$ choose the actual leading frequency
$$
      m_k=-2dk+k+1,\qquad
      x_k=z(m_k)=\frac{3d}{3d-1+(2d-1)k}.
$$
At this index the $k$th term of the array is $(-1)^{k+1}\binom{1/2}{k+1}$, as in [BandImages §4](BandImages.md#4-how-much-angular-averaging-is-necessary). Its absolute value is at least $c(k+1)^{-3/2}$ by the central binomial estimate. No larger index occurs. The total contribution to $H_{m_k-d}$ from smaller indices has absolute value at most
$$
                 C\sqrt{\log(2+k)/d}
$$
by the same weighted Cauchy inequality since $k\le n+1$. This is uniformly negligible compared with the leading coefficient. Consequently
$$
       4|m_k||A_{m_k-d}|^2 x_k^3\ \gtrsim\ \frac d{(k+1)^3},
      \qquad
            |F(x_k)|\ \lesssim\ \frac{(N+2)^3}{d}.                  \tag{11}
$$

At these nodes,
$$
  \prod_{\substack{1\le j\le N+1\\j\ne k}}
        \left|\frac{1-x_j}{x_k-x_j}\right|
     = x_k^{-N}\prod_{j\ne k}\frac{j-1/(2d-1)}{|j-k|}
     \le x_k^{-N}\binom{N+1}{k}.
$$
Lagrange interpolation and (11) give
$$
          1\ \lesssim\ |F(1)|
          \ \lesssim\ d^{-1}(N+2)^3\,2^{N+1}(N+2)^N .
$$
Taking logarithms proves (10). The same proof works with $|F(z(1))|$ bounded below, by including a bounded factor per term in this interpolation estimate. These assumptions are met by (7).

This lower bound concerns polynomials of the indicated multiplier at this argument, with absolute control on the tail and a preserved first band. It says nothing against an identity using cancellation between different bands. In fact the terms at the centers of those bands, though easy to suppress, are exactly the ones that an independent evaluation would need to relate to the first band. The proof of (7) still uses the entire area series at (4).

## 5. Distinct positive arguments and a general lower bound

One can realize the same asymptotic cost using **only values** of $C_n$ at distinct real arguments between $d$ and $2d$. Conversely allowing arbitrary locations of the arguments and mixtures of values and derivatives cannot improve the asymptotic order under the stability condition below.

Write $u=-m/(2d)$ and
$$
   X_n[R]=4\sum_{m\le1} m |A_{m-d}|^2 R(-m/(2d)).
$$
For an upper bound with nonnegative multipliers, take the least positive $J$ with
$d((3/2)^J/J!)^2\le n^{-2}$ and put $D=2J+3$. Choose any distinct $1<a_i\le3/2$ for $1\le i\le D$ and set
$$
     R(u)=\frac{\prod_{k=1}^J(1-u/k)^2}
                    {\prod_{i=1}^D(1+u/a_i)}.
$$
Then $D\sim n\log2/\log n$ and $X_n[R]\to a$. Indeed for nonnegative $u$ this is bounded above by $z^3 F_J(z)^2$, $z=3/(3+2u)$. For fixed $m\le1$ it tends to one. The proof of (7) applies, squaring the last factor in (9) and using the defining inequality of $J$ for $u\ge J$.

Write $uR(u)=\sum_i \beta_i/(u+a_i)$. The sum of residues vanishes since this function decays quadratically. Thus the integral over $M$ in $C_n$ cancels and
$$
          \boxed{\displaystyle
             X_n[R]=-16 d^2\sum_i \beta_i C_n(d(2a_i-1)).}             \tag{12}
$$
All coefficients are elementary residues. For example with $a_i=1+i/(2D)$,
$$
       |\beta_i|=\frac{a_i\,\prod_l a_l\,\prod_k(1+a_i/k)^2}
                        {\prod_{l\ne i}|a_l-a_i|}
          \le C^D .
$$
Indeed the denominator is $(i-1)!(D-i)!/(2D)^{D-1}$ and the numerator is at most $(3/2)^{D+1}$ times a polynomial in $D$. This is an exact formula without any claim of numerical stability under rounding.

### Lower bound for varying poles

Let $R=P/Q$ with both degrees at most $D$, and all poles of modulus at least one. A pole with multiplicity counts that many times. Suppose at $u_*=-1/(2d)$ one has $|R(u_*)|\gtrsim1$, and
$$
             \sum_{m\le2-2d}4|m||A_{m-d}|^2 |R(-m/(2d))|=O(1).
$$
Then $\liminf D\log n/n\ge\log2$. In particular when $R$ is real nonnegative on the sampled points, $R(u_*)\to1$ and $X_n[R]$ converges, the absolute bound is automatic. There is just one term with $m>0$ and it stays bounded.

As in §4 take $D\le n$. Use $u_k=-m_k/(2d)=u_*+k(1-1/(2d))$ for $k=1,\ldots,D+1$. By (11), since $x_k\asymp1/(k+1)$, we have $|R(u_k)|\lesssim1/d$. Take the reduced representation and normalize $Q(u_*)=1$. For every pole $p$,
$$
       \left|\frac{u_k-p}{u_*-p}\right|\le 1+ k ,
$$
by $|u_*-p|\ge1-1/(2d)$. Thus $|P(u_k)|\lesssim (D+2)^D/d$. The interpolation weights from these equally spaced nodes to $u_*$ have absolute values $\binom{D+1}k$, giving
$$
            1\lesssim |P(u_*)|\lesssim 2^{D+1}(D+2)^D/d .
$$
This proves the assertion.

For a linear combination of $C_n(t)$ and its derivatives through order $s_t-1$ at each of several $t$ with $\Re t>d$, the rational weight on $|A_{m-d}|^2$ has poles $-(t+d)/(2d)$ with multiplicities at most $s_t$. If the constant interior contribution is canceled and the rational weight vanishes at $m=0$, it has the required factor $m$. Dividing it out adds no pole, and gives a proper rational $R$ of degree at most $\sum_t s_t$. Thus the lower bound counts the total number of values in the derivative lists, including any omitted lower derivatives, and (12) realizes the sharp leading constant with distinct simple poles.

The proof is specific to the actual orbit coefficients through the lower bounds (11). It allows complex arguments and arbitrary signed combinations with the absolute bound. It does not exclude a rule relying on unbounded cancellation, nonlinear use of the data, a different observable, or analytic continuation closer to the first band. In particular the shorter formulas have not provided a finite evaluation.

## 6. Using only the two actual orbit polynomials

All of (1), (7) and (12) and the optimal leading cost in §5 have versions with **no Green function input**. Take $Q=P_{n+1}=P_n^2+c$, $R_0=4$ and substitute
$$
     \widetilde C_n(t)=
        \frac1{d^2R_0}\int_{|Q|>R_0}|P_n'|^2
                   (|Q|/R_0)^{-t/d}dm-\frac1{t-d}
            \qquad(\Re t>d).                                      \tag{13}
$$
In each formula use this instead of $C_n$ and multiply the answer by $R_0^2$. The same $p,N,J,D$ and residues work. In particular
$$
     \boxed{\displaystyle
       a=\lim_n -16d^2 R_0^2\sum_{i=1}^D
                  \beta_i\widetilde C_n(d(2a_i-1)).}                 \tag{14}
$$
This uses just a truncated Mellin integral of the central row of [HeatSystem](HeatSystem.md). In its notation the derivative of the degree-$2d$ polynomial primitive $A_d$ is $P_n'/d$ for $d\ge2$. The row measure pushed to $|Q|^2$ has Laplace transform $U_{dd}$. Formula (13) is an integral against that measure, so this counts Mellin arguments, not the cost of inverting a Laplace transform.

### Proof

Take the exterior inverse $X(w)$ of $Q$ with $Q(X(w))=R_0 w^{2d}$ and leading coefficient $R_0^{1/(2d)}$ at infinity. It is univalent on a neighborhood of the closed exterior. Indeed $\{|Q|\le R_0\}$ contains the connected set $M$ and all roots of $Q$, and every component has a root. The same applies for any radius between two and $R_0$, so the outer inverse extends through the unit circle by the exterior power map. Also $|X|\le3$ on the circle by escape.

Set
$$
 \begin{aligned}
  \widetilde H_h&=[w^h]P_n(X(w))/\sqrt{R_0},&
   \widetilde A_h&=(h/d)\widetilde H_h,\\
  P_n(X(w))/\sqrt{R_0}
     &=w^d+\sum_{k\ge0} w^{-(2k+1)d}
                          \gamma_k (X(w)/R_0)^{k+1},&
      \gamma_k&=(-1)^{k+1}\binom{1/2}{k+1}.
 \end{aligned}
$$
This time the expansion is just a square root. The bound (3) holds with tildes by Green's formula on the circle. By exterior integration, $\widetilde C_n(t)=\sum_{h<0}|\widetilde A_h|^2/(t-h)$, so all multiplier identities apply.

On the first band $R_0\widetilde A_{m-d}=\tfrac12(1-m/d)[w^m]X$. The measures $|m||[w^m]X|^2$ on nonzero integer indices converge in $\ell^1$ to $|m||c_m|^2$. Indeed at fixed index the coefficients of $X$ agree eventually with those of $\Psi(R_0^{1/(2d)}w)$ by the exterior expansion at depth $n+1$. Their negative weighted sums converge as well by Green's formula, since the areas of $\{|Q|\le R_0\}$ decrease to $a$ and the squared leading coefficient tends to one. Hence (4) works with a converging input instead of a fixed one.

For the higher terms put $\widetilde a_{k,\ell}=\gamma_k[w^{-\ell}](X/R_0)^{k+1}$. The support is as before and
$$
        \sum_\ell (1+k+|\ell|)|\widetilde a_{k,\ell}|^2
                            \le C(k+1)(3/4)^{2k+2}.
$$
Indeed the unweighted sum follows by Parseval. The part with $\ell<0$ has $|\ell|\le k+1$, and its weighted sum dominates that for $\ell>0$ by nonnegativity of the area with multiplicity. The total input bound is uniform, so (9) and the estimates after it are unchanged. This proves the limits.

Finally, to prove the lower bound it suffices to take $D\le 2n/\log n$. The leading entry at $m_k$ now has size at least $c(k+1)^{-3/2}4^{-k-1}$. This still dominates $C\sqrt{\log(2+k)/d}$ uniformly up to $k=D+1$ because $D=o(n)$. The bound $|R(u_k)|\lesssim 1/d$ becomes $|R(u_k)|\lesssim 16^{k+1}/d$. This extra exponential in $D$ costs $O(D)$ after logarithms and the same leading constant follows.
