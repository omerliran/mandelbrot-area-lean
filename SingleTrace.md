# One rational trace with a common child period

Informal proof for review, December 28, 2026. Let $f_c(Y)=Y^2+c$, $dm=dA/\pi$, $a=m(M)$ and let $T_n$ consist of parameters with an attracting cycle of period dividing $n$. There is a rational function of $c$ using only one iterate and one ordinary cyclotomic polynomial which approximates $\mathbf1_{T_n}$ in every $L^q$ below two. All its poles are simple, all on the boundary, and all at satellite contacts with the same child period. The signed integral recovers $m(T_n)$ at a faster rate. In particular we can take a single trace along factorials, without averaging periods.

The calculation uses the common multiplier charts and the counting estimate [CyclePacking](CyclePacking.md). Compare the [two root lists](RadialSum.md#one-sequence-giving-the-full-unweighted-sum) for the same divisibility sets and the [logarithmic pairings](Periods.md) on bands of periods. Here the finite input is a single rational function with a built-in selection of one copy per cycle.

## 1. The trace

Take integers $n,h\ge1$, $h\ge6$. Let $R\ge2$ be squarefree and contain every prime factor of $nh$. Put
$$
      M_0=hR,\qquad K=nM_0,\qquad
      F_m(v)=\frac1{\varphi(m)}\sum_{\operatorname{ord}\zeta=m}
                 \frac{\zeta}{\zeta-v}
             =1-\frac{v\Phi_m'(v)}{\varphi(m)\Phi_m(v)} .
$$
Here $\Phi_m$ is the ordinary cyclotomic polynomial, $\varphi$ the Euler totient. Work in the algebra
$$
    A_n=\mathbb Q(c)[Y]/(f_c^n(Y)-Y).
$$
Let $U$ act by composition with $f_c$, let $P=n^{-1}\sum_{j=0}^{n-1}U^j$, and let $D$ act by multiplication by $(f_c^n)'(Y)$.

Define
$$
 \boxed{\displaystyle
   Z(c)=\operatorname{Tr}_{A_n}\big(PF_{M_0}(D)\big).
 }                                                                 \tag{1}
$$
The trace is of linear maps over $\mathbb Q(c)$. None of the denominators vanishes identically, by the multiplier bounds at infinity below. We have $U^n=I$, and $D$ commutes with $U$ by the chain rule modulo the fixed point equation. For generic $c$ the polynomial has simple roots. In the point basis $P$ averages over each cycle, and $D$ has a constant value on it. Thus
$$
             Z(c)=\sum_{C:p_C\mid n} F_{M_0}(\lambda_C^{n/p_C}),
                                                                    \tag{2}
$$
where $p_C,\lambda_C$ are exact period and multiplier and each cycle occurs once.

For each $1\le q<2$ and $\epsilon>0$ the estimates are
$$
 \begin{aligned}
 \|Z-\mathbf1_{T_n}\|_{L^q(\mathbb C,dm)}
             &\le C_{q,\epsilon}(hR)^{-1/q+\epsilon},\\
 \left|\int_{\mathbb C}Z\,dm-m(T_n)\right|
             &\le C\frac{\tau^{-h}}{\varphi(R)}
                           \quad\text{with some }\tau>1.
 \end{aligned}                                                     \tag{3}
$$
The constants are uniform in $n,h,R$. In particular for $n=N!$, $R=\prod_{r\le N,\ r\ {\rm prime}}r$ and $h=6$, $N\ge3$, the trace converges to $\mathbf1_M$ in all these spaces, by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and dominated convergence. One may also increase $h$ through powers of two to reduce the signed error. The estimates only concern $T_n$, leaving the tail of component areas uncontrolled.

## 2. The common child period

Let $b$ range over the centers of period $p\mid n$. Use $g_b$ for their inverse multiplier charts. Then
$$
 \boxed{\displaystyle
    Z(c)= -\sum_{p\mid n}
           \frac1{\varphi(K/p)}\sum_{b:p_b=p}
                 \sum_{\operatorname{ord}\zeta=K/p}
                 \frac{\zeta g_b'(\zeta)}{c-g_b(\zeta)}.}          \tag{4}
$$
Indeed if $l=n/p$, then every $l$th root of a primitive $M_0$th root is primitive of order $lM_0$, as each prime factor of $l$ already divides $M_0$. Hence
$$
        F_{M_0}(v^l)=F_{lM_0}(v),\qquad
        \Phi_{M_0}(v^l)=\Phi_{lM_0}(v).
$$
Apply the multiplier polynomial identity in [PeriodTrace §2](PeriodTrace.md) in (2). The sum of $1/(\zeta-\lambda_C)$ over cycles of period $p$ is the logarithmic derivative in $\zeta$ of the multiplier polynomial. Its leading coefficient in $c$ is independent of $\zeta$, so this logarithmic derivative is exactly the sum of $-g_b'(\zeta)/(c-g_b(\zeta))$. This gives (4) including at non-generic parameters as a rational identity.

These are the contacts from parent period $p$ to child period $K$. At $\zeta\ne1$ the chart derivative is nonzero. The multiplier on the parent has order exactly $K/p$. Each contact is indexed once by the uniqueness of the parent and its multiplier, or equivalently by the [satellite correspondence](RadialSum.md#the-cancellation-law). If $V$ is the child then $(K/p)^2g_V'(1)=-\zeta g_b'(\zeta)$.

In particular there are $\varphi(K)\dim(PA_n)/2$ poles. Indeed there are $\nu_p/2$ components of period $p$ and $\nu_p/p$ cycles generically, with $\nu_p=\sum_{j\mid p}\mu(p/j)2^j$ and $\mu$ the arithmetic Möbius function. Use $p\varphi(K/p)=\varphi(K)$. The component count also follows from the degree in $c$ of the multiplier polynomial. All the finite poles therefore have the same intrinsic designation, even though their parents may differ.

By (3)–(4) we have the finite algebraic quadrature
$$
 \begin{aligned}
 B(n,h,R)&=-\sum_{Z\ {\rm pole\ at}\ b} \bar b\,\operatorname{Res}_b Z\\
    &=\sum_{p\mid n}\frac1{\varphi(K/p)}
       \sum_{b:p_b=p}\sum_{\operatorname{ord}\zeta=K/p}
          \overline{g_b(\zeta)}\,\zeta g_b'(\zeta),\\
 |B(n,h,R)-m(T_n)|&\le C\,\tau^{-h}/\varphi(R).
 \end{aligned}                                                      \tag{5}
$$
The first sum uses pole locations, the second uses centers. Indeed $(c-b)^{-1}$ integrates to $-\bar b$ on any centered disk containing $b$ in its interior. Use (4) on such disks, then (3). This gives $a=\lim B(n,h,R)$ along the indicated factorials.

## 3. The multiplier bounds

We give the uniform estimates, starting with a simple identity. When $l\mid n$,
$$
 F_{M_0}(v^l)=\frac1{\varphi(R)}
       \sum_{e\mid R}\frac{\mu(R/e)e}{1-v^{hle}} .                  \tag{6}
$$
This follows by summing over all $e$th roots and Möbius inversion at $v^{hl}$.

Write $E_j(v)=(1-v^j)^{-1}-\mathbf1_{|v|<1}$. Fix $\rho>1$ strictly within the common extension disk of [PeriodTrace](PeriodTrace.md). On $|v|\le\rho$ for $1\le r<2$,
$$
      \int_{|v|\le\rho}|E_j(v)|^r dm(v)\le C_{\rho,r}/j.             \tag{7}
$$
Indeed substitute $w=v^j$ to get the integral of $|E_1(w)|^r |w|^{2/j-2}/j$ up to $\rho^j$. Use $|E_1(w)|=O(|w|)$ at zero, the integrable simple pole at one and $O(1/|w|)$ at infinity, where $|w|^{2/j}\le\rho^2$. For $|v|>\rho$,
$$
    |F_{M_0}(v^l)|
       \le\frac{C_\rho}{\varphi(R)} |v|^{-hl}.                     \tag{8}
$$
Use (6) and the geometric bound on $\sum_{e\ge1} e|v|^{-hl(e-1)}$.

For the strong cycles $|\lambda_C|>\rho$, group by $l=n/p_C$. By [CyclePacking (3)](CyclePacking.md) the sum of $|\lambda_C|^{-6}$ over cycles of each exact period is uniformly bounded on a fixed parameter disk. Thus their total cost there in (8) is at most
$$
           \frac C{\varphi(R)}\sum_{l\ge1}\rho^{6-hl}
                     \le C'\frac{\rho^{-h}}{\varphi(R)} .
$$
Outside a sufficiently large fixed parameter disk each periodic point satisfies $|Y|\ge\sqrt{|c|}/2$ by the escape bound. Hence $|\lambda_C|\ge |c|^{p_C/2}$. There are at most $2^n$ cycles under consideration, so the tail is bounded pointwise by $C_\rho 2^n |c|^{-hn/2}/\varphi(R)$. This is integrable even for $n=1$, giving the required exponential estimate in all the norms by taking the disk large enough.

For $|\lambda_C|<\rho$, subtract the indicator of the unit disk in each summand of (2). The subtracted terms sum to $\mathbf1_{T_n}$ by uniqueness of an attracting cycle. Since $\sum_{e\mid R}\mu(R/e)e=\varphi(R)$, a common majorant on the multiplier disk for the error for **any** $l\mid n$ is
$$
     H(v)=\frac1{\varphi(R)}\sum_{l\mid n}\sum_{e\mid R}e|E_{hle}(v)|.
$$
By (7) its $L^r$ norm is at most
$$
 \begin{aligned}
   C_r h^{-1/r}\sum_{l\mid n}l^{-1/r}
             \frac{\sum_{e\mid R}e^{1-1/r}}{\varphi(R)}
 &\le C_r h^{-1/r}\prod_{s\mid R,\ s\ {\rm prime}}
              \frac{1+s^{1-1/r}}{(1-s^{-1/r})(s-1)}\\
 &\le C_{r,\delta} (hR)^{-1/r} R^\delta
                       \qquad(\delta>0).
 \end{aligned}
$$
For the last inequality each factor times $s^{1/r}$ is bounded uniformly and hence at most $s^\delta$ for sufficiently large primes. Apply [Periods (10)](Periods.md) with $q<r<2$ (or $r=q=1$). Taking $r$ close enough to $q$ and $\delta$ small proves the first assertion in (3).

## 4. Signed integration

By the chart change of variables the weak part of the signed error is
$$
   \frac1{\varphi(R)}
   \sum_{pl=n}\sum_{b:p_b=p}\sum_{e\mid R}\mu(R/e)e
          \int_{|v|\le\rho} E_{hle}(v)|g_b'(v)|^2dm(v).
$$

For each radius $0<t\le\rho$ the angular Fourier coefficients of $|g_b'(te^{i\theta})|^2$ at indices $k$ are bounded by $C s_b^2 \tau_0^{-|k|}$ for some $\tau_0>1$, $s_b=|g_b'(0)|$, by Cauchy on a larger disk. On $t\ne1$, $E_j(te^{i\theta})$ has zero mean and all remaining frequencies are nonzero multiples of $j$ with coefficients bounded by one. Thus the integral for each $b,e,l$ is bounded by $C s_b^2\tau_0^{-hle}$. Summing $e\tau_0^{-hle}$ and using $\sum_b s_b^2\le a$ gives (3), after decreasing $\tau$ to account for (8).

When $h$ is fixed, the signed estimate even improves to
$$
        \varphi(R)\big|B(n,h,R)-m(T_n)\big|\longrightarrow0
                   \qquad(n\to\infty).
$$
Indeed in the weak estimate, each fixed center either is absent or has $l\to\infty$. On the strong part use decay of the cycle sum for each fixed $l$ by CyclePacking and summability of $\rho^{6-hl}$. The large disk tail also tends to zero.

## 5. One polynomial on an entire radius interval

The same matrix gives a single polynomial for all the multiplier radii at once. With $d=\varphi(R)$ put
$$
 \begin{aligned}
  Q(c,t)&=\det\nolimits_{PA_n}
              \left(\prod_{\operatorname{ord}\eta=R}
                         (D^h-t\eta I)\right),\\
  Z_t(c)&=\frac{t}{d}\frac{\partial_t Q(c,t)}{Q(c,t)},\qquad
  J(t)=\sum_{Q(b,t)=0}|b|^2 .
 \end{aligned}                                                     \tag{9}
$$
Use multiplicities in $J$. We have $Q\in\mathbb Z[c,t]$ and $Z_1=Z$. To see integrality use the factorization over cycles,
$$
     Q(c,t)=\prod_{pl=n}\prod_{C:p_C=p}
             \prod_{\operatorname{ord}\eta=R}
                         (\lambda_C^{hl}-t\eta).
$$
The periodic points, hence also their derivatives, are integral over $\mathbb Z[c]$, and the coefficients are rational functions of $c$ by the matrix construction. Use integral closedness. Equivalently if $H_p(c,x)=\prod_{C:p_C=p}(x-\lambda_C)$, then
$$
       Q(c,u^{hn})=\pm\prod_{p\mid n}
          \prod_{\operatorname{ord}\zeta=K/p}H_p(c,u^p\zeta)
$$
by the same prime support calculation as before. The leading coefficient in $c$ is independent of $t$ by growth of multipliers at infinity. Its absolute value is $4^{\deg_c Q}$ and $\deg_c Q=\varphi(K)\dim(PA_n)/2$. At $t=1$ all zeros as a polynomial in $c$ are simple by (4) and the pole count.

For $0\le r\le1$ write
$$
 A_n(r)=m\{c:\text{some attracting cycle with }p_C\mid n
                              \text{ has }|\lambda_C|^{hn/p_C}<r\}.
$$
In particular $A_n(1)=m(T_n)$. For all $0<|t|\le1$,
$$
 \boxed{\displaystyle
   \left|\int Z_t\,dm-A_n(|t|)\right|
            \le C |t|\tau^{-h}/d,\qquad
   \left|\frac{J(t)-J(0)}{2d}
               -\int_0^{|t|} A_n(r)\frac{dr}r\right|
            \le C |t|\tau^{-h}/d.}                               \tag{10}
$$
In particular the errors are uniform even when $|t|$ is exponentially small.

Indeed writing $t=r e^{i\theta}$, the multiplier function in $Z_t$ is $F_{M_0}(v^l/t^{1/h})$. In (6) the denominators become $1-v^{hle}/t^e$. The indicator cutoff in the weak range is now $|v|^{hl}<r$. The strong estimate gains a factor $r$. For the weak signed estimate take a chart extension disk of radius $\rho_0>\rho$ with $|g_b'|\le C s_b$ as before. At radius $y\le\rho$, the Fourier coefficient of $|g_b'|^2$ at $k$ is bounded by $C s_b^2(y/\rho_0)^{|k|}$, by the Taylor series of $g'_b$. Put $j=hle$. On $y^{hl}\ne r$ the difference of the kernel $(1-v^j/t^e)^{-1}$ from the cutoff has frequencies on just one side, of absolute indices $mj$, $m\ge1$.
 In either case the coefficient at absolute index $mj$ is bounded by $(r^e/y^j)^m$. This gives a convergent angular pairing bounded by $C s_b^2 r^e\rho_0^{-j}$. The original kernels are locally integrable for each fixed $t\ne0$ by their simple poles in the multiplier plane. This proves the first part of (10) after summation.

The roots are given by $g_b(t^{1/(hl)}\zeta)$ at the orders of (4), with $pl=n$. These labels are holomorphic along the open ray for each choice of root. In particular
$$
      \int Z_t\,dm
                 =\frac1d \sum_b \bar b\,t\,b'(t),\qquad
      r\partial_r J(t)=2d\,\Re\int Z_t\,dm
$$
where $b$ in this display runs through the moving roots. Integrate and use continuity of $J$ at zero. This proves the second part of (10).

Put
$$
          g_b(w)=b+\sum_{j\ge1}u_{b,j}w^j .
$$
Consequently for all real $s\ge0$ and all real $\theta$ we obtain the simultaneous estimate
$$
 \boxed{\displaystyle
 \frac{J(e^{-hns+i\theta})-J(0)}{\varphi(K)}
    = \sum_{p\mid n}\frac1p\sum_{b:p_b=p}\sum_{j\ge1}
                              |u_{b,j}|^2 e^{-2pjs}
                 +O\left(\frac{e^{-hns}\tau^{-h}}{\varphi(K)}\right).
 }                                                                 \tag{11}
$$
Indeed the area of the image of $|w|<r^{1/(hl)}$ under a chart is $\sum_{j\ge1}j|u_{b,j}|^2r^{2j/(hl)}$. Integrate it against $dr/r$ in (10) and use $\varphi(K)=hnd$.

Here is the connection to a series already known from critical orbits. If $n=N!$, the right hand side of (11) converges uniformly on $s\ge0$ to
$$
            \sum_{m\ge1} \frac{E_m}{m}e^{-2ms}
             \quad\text{with}\quad
       E_m=\sum_{pj=m}j\sum_{b:p_b=p}|u_{b,j}|^2.
$$
This is the integrated [critical residue series](CenterResidues.md). Absolute summability of the $E_m$ follows from the area theorem on the components and their disjointness. Its derivative with respect to $s$ at zero is $-2a$. For the actual polynomials, convergence of that derivative follows separately from (10). On the original $t$ scale this states in particular that
$$
       \lim_{N\to\infty}
         \frac{J(t)-J(1)}{2\varphi(R)}=a\log|t|\qquad(0<|t|\le1)
                                                                    \tag{12}
$$
uniformly on compact subannuli when $R$ is the product of the primes through $N$. Indeed for each fixed $r>0$ in the integration interval the test in $A_n(r)$ ultimately accepts every attracting parameter. Use monotonicity in $r$ and exceptional nullity.

The [exact checks](check_single_trace.py) construct (1) by polynomial quotient matrices and compare to (9) using exact-period resultants. These finite comparisons and the estimates above still leave the first slope in (12) unevaluated in finite form.
