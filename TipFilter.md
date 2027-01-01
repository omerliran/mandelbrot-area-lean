# A polynomial filter for the area of every copied period

Informal argument, 1 January 2027. The question of using a character to select a polynomial fibre in [Arithmetic tensor curve XIX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L24620-L24672) suggested isolating one layer of the odd-square grid near the real tip. We give three tests. The first has rational coefficients, uses just holomorphic moments and evaluates the normalizing factor exactly. The second needs only a sparse sequence of these moments and has a bounded inverse. The third uses one quadratic phase. All the arguments here are independent of the theorems claimed in that preprint.

Write $dm=dA/\pi$, $M$ for the Mandelbrot set, $\mathcal H_d$ for its attracting locus of exact period $d$, $a_d=m(\mathcal H_d)$, $a=m(M)$. We use the [joint exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) and the [uniform estimate for the area of copies](TipPeriods.md). Define
$$
               u_k=\int_M(-c/2)^k\,dm(c).
$$
These moments are real by symmetry. Our first result is
$$
     \boxed{\displaystyle
       a=\frac{27}{32}\lim_{N\to\infty}
                     \sum_{k=N}^{4N-1}\binom{k+3}3 u_k .}            \tag{1}
$$
The error in this formula is $O(N^{-\epsilon})$ for some $\epsilon>0$. A second result is that just the moments $u_{2\cdot4^n}$, with the component period recorded, suffice to isolate **every** original period in a chosen large set of multiples, with total absolute error exponentially small in the multiplying index. This removes the need for the full block in (1) if one allows an auxiliary convolution. We do not have a finite evaluation of these high holomorphic moments. Section 5 tests the logical role of the critical orbit in determining them.

## 1. Moving from mass to holomorphic moments

Put $T=3\pi^2/8$. For a bounded sequence $\beta_\ell$, extended by zero to nonpositive indices, write
$$
 dm_\beta=\sum_{\ell\ge1}\beta_\ell\mathbf1_{\mathcal H_\ell}dm,\quad
 b_p=\sum_{d\ge1} a_d\beta_{pd},\quad
 u_k(\beta)=\int(-c/2)^k\,dm_\beta .
$$
Normalize $\|\beta\|_\infty\le1$. We need the following consequence of [TipPeriods §§1–5](TipPeriods.md). Let $h=4^{-n}$, $x_{jq}=q^2 4^{-j}$, $j\in\mathbb Z$, $q$ odd positive, and $s_k=kTh/2$. Uniformly on any compact subinterval of $0<s_k<\infty$ one has, for some fixed $\eta>0$,
$$
       \frac{u_k(\beta)}{T^2 h^4}=
          \sum_{j,q}\frac{x_{jq}^4}{q^4}
                       e^{-s_k x_{jq}} b_{n+j+1}+O(2^{-\eta n}).
                                                                        \tag{2}
$$
With any continuously differentiable $g$ satisfying
$|g(x)|+|g'(x)|\le A(1+x)^{-10}$ for $x\ge0$, the corresponding formula for real radial tests is
$$
 \frac{1}{T^2 h^4}\int g\left(\frac{4-|c|^2}{4Th}\right)dm_\beta
     =\sum_{j,q}\frac{x_{jq}^4}{q^4}g(x_{jq})b_{n+j+1}
                       +O(A2^{-\eta n}).                              \tag{3}
$$

Indeed on the [annulus](TipPeriods.md#1-annuli-and-a-uniform-selection-of-centers) with $t=4^m(c+2)$ and $T/2\le|t|<2T$ write $\rho=4^{n-m}$. The measure $h^{-4}dm_\beta$ becomes $\rho^4|t|^4 |c+2|^{-4}dm_\beta$. For each odd $q$ let $l\ge0$ be the unique index with $1/2<y=q^2 4^{-l}<2$. The retained disks in that proof have $t=Ty+O(2^{-m})$ uniformly. Their inverted mass with the mask is
$$
                 \frac{1}{T^2 q^4} b_{m+l+1}
$$
with total absolute error over the disks $O(2^{-\eta_0 m})$ for some $\eta_0>0$, including the discarded region. This uses (7), (9), (10), (13) there separately on the copies, before the summation in (14). Extending the list to $l>\lfloor m/10^4\rfloor$ costs only an exponentially small tail by $\sum q^{-4}<\infty$ and geometric growth of $q$ with $l$.

On this annulus $(4-|c|^2)/(4Th)\asymp \rho$ by tangency at $-2$, and on each retained disk the argument is $\rho y+O(\rho2^{-m})$. Thus replacing the factor $\rho^4|t|^4g$ by its central approximation $\rho^4(Ty)^4g(\rho y)$ costs at most $C A2^{-m}\rho^4(1+\rho)^{-9}$ per unit inverted mass. For (2), $-c/2=1-4^{-m}t/2$. Its $k$th power has modulus at most $C e^{-c_0\rho}$ throughout the annulus in $M$. The logarithm of the base multiplied by $k$ is $-s_k\rho y+O(\rho2^{-m})$ on the retained disks. Interpolating between these exponents gives the analogous bound for this replacement as well, uniformly in $k$ on the indicated range.

In both cases the summed error on the annulus costs at most $C A2^{-\eta_1 m}\rho^4(1+\rho)^{-9}$ with $\eta_1>0$, taking $A=1$ in (2). The part away from the tip is $O(Ah^6)$ after scaling, by uniqueness of the maximum modulus. Summing over $m$, extending the model sum to all integer $m$ by the same geometric decay, and setting $j=m+l-n$ gives (2) and (3).

## 2. A factor-four block with exact normalization

Let $n=\lfloor\log_4 N\rfloor$ and $\sigma=NTh/2\in[T/2,2T)$. Summing (2) after multiplying by the indicated binomial weights gives
$$
 \sum_{k=N}^{4N-1}\binom{k+3}3 u_k(\beta)
  =\frac{16}{6T^2}
     \sum_{j,q}\frac{x_{jq}^4}{q^4} b_{n+j+1}
                    \int_\sigma^{4\sigma}s^3 e^{-s x_{jq}}\,ds
                         +O(2^{-\eta n}).                            \tag{4}
$$
Indeed the sum over $j,q$ in (2) and its first derivative in $s_k$ are bounded uniformly on $T/2\le s_k\le 8T$. For each $q$ sum on the geometric grid in $x_{jq}$ before summing $q^{-4}$. Thus the replacement of the binomial by $k^3/6$ and the Riemann integral with spacing $Th/2$ cost $O(h)$, reducing $\eta$ if necessary.

For $\beta_\ell=1$, replace $b_p$ by $a$ even for $p\le0$ with exponentially small cost due to the factor $e^{-\sigma x_{jq}}$. With $u=s x_{jq}$ the intervals for each fixed $q$ tile the positive half-line. The remaining multiplier of $a$ is
$$
       \frac{16}{6T^2}\sum_{q\ge1\ {\rm odd}}\frac1{q^4}
                 \int_0^\infty u^3 e^{-u}\,du
               =\frac{16}{T^2}\,\frac{\pi^4}{96}
               =\frac{32}{27}.
$$
This proves (1), including the error estimate. The same scalar identity without a rate follows directly from [TipMass (1)](TipMass.md) by integrating the polynomial block on fixed rescaled compact sets and using the fourth-power mass bound for the two tails.

For evaluating the finite polynomial there is also a short endpoint formula. Put $z=-c/2$ and $R_m(z)=z^m\sum_{j=0}^3\binom{m+j-1}j(1-z)^j$. Then
$
          (1-z)^4\sum_{k=N}^{4N-1}\binom{k+3}3 z^k=R_N(z)-R_{4N}(z).
$
Indeed $R_m$ agrees with one through third order at $z=1$ by the binomial expansion. The difference $R_m-R_{m+1}$ has degree at most $m+4$, is divisible by $z^m(1-z)^4$ and has leading low coefficient $\binom{m+3}3$ at zero. Sum from $N$ to $4N-1$.

### A stable inverse for a period mask

Use $N=4^n$ and let $B_n(\beta)$ be $27/32$ times the sum on the left of (4). Then
$$
        B_n(\beta)=\sum_{j\in\mathbb Z}w_j b_{n+1+j}
                            +O(2^{-\eta n}),\qquad
  w_j=\frac{96}{\pi^4}\sum_{q\ge1\ {\rm odd}}
         \frac{G(Tx_{jq}/2)-G(2Tx_{jq})}{q^4},                       \tag{5}
$$
where $G(u)=e^{-u}(1+u+u^2/2+u^3/6)$. The weights sum to one by telescoping.

In fact $w_0>3/4$. Retain $q=1$ only and use $7/2<T<4$. Since $G$ decreases, it suffices to check
$$
         \frac{96}{(22/7)^4}\big(G(2)-G(7)\big)>3/4,
$$
which follows already from $27/10<e<68/25$. The sequence has exponential decay on both ends. For $j\to-\infty$ this follows from the Gaussian exponential. For $j\ge0$ in (4) use $\sum_{q\ {\rm odd}} q^4 e^{-s q^2 4^{-j}}=O(2^{5j})$, by comparing the rescaled sum to a Gaussian integral and its maximum. The additional $4^{-4j}$ gives $O(2^{-3j})$.

Let $e_0$ be the unit mass at zero and $*$ convolution on $\mathbb Z$. Put
$$
      v=\frac1{w_0}\sum_{l\ge0}(-1)^l
                       \left(\frac{w-w_0e_0}{w_0}\right)^{*l}.
$$
Then $v*w=e_0$, $\sum|v_j|\le(2w_0-1)^{-1}<2$ and $\sum e^{\alpha|j|}|v_j|<\infty$ for some $\alpha>0$. Indeed the latter weight is submultiplicative and for small $\alpha$ the norm of the iterated factor is still below one by continuity. Thus for every sufficiently large integer $p$,
$$
      \boxed{\displaystyle
       \sum_{|j|\le p/2} v_j B_{p-1+j}(\beta)
                  =\sum_{d\ge1}a_d\beta_{pd}+O(e^{-c p}).}           \tag{6}
$$
The omitted tail and the errors in (5) have this size separately, with some $c>0$ independent of the mask. This bound on amplification concerns errors in the normalized $B_n$, not in the unscaled raw moments.

Write $B_n^{[\ell]}$ for $B_n$ restricted to $\mathcal H_\ell$. The error in (6) is equivalent to a bound in total absolute value,
$$
     \sum_{\ell\ge1}\left|
        \sum_{|j|\le p/2} v_j B_{p-1+j}^{[\ell]}
             -\mathbf1_{p\mid\ell}\,a_{\ell/p}\right|=O(e^{-cp})
$$
where the last term is zero if $p\nmid\ell$. Take the signs of the individual errors as the mask. All sums over $\ell$ for each finite polynomial are absolutely convergent. The copies of periods one and two provide the controls $a_1=3/8$ and $a_2=1/16$, from the main cardioid and the period-two disk.

## 3. Just one power per scale

One can also use (2) directly with $k=2\cdot4^n$. Put
$$
    B_n^*(\beta)=4^{4n}u_{2\cdot4^n}(\beta)/T^2,\qquad
    w_j^* = 4^{-4j}\sum_{q\ge1\ {\rm odd}} q^4 e^{-T q^2 4^{-j}} .
$$
The convolution in (5) and the inversion in (6) carry over with the starred data. The starred weights need not sum to one. Their inverse satisfies
$$
                 \sum_j 2^{|j|}|v_j^*|<75.                         \tag{7}
$$
To verify the contraction let $f(y)=y^4e^{-T y^2}$. Its integral on the positive ray is $3\sqrt\pi/(8T^{5/2})<1/38$, and its maximum is $4/(T^2e^2)<1/24$ using $369/100<T<371/100$ from $157/50<\pi<22/7$. By counting odd mesh points in the superlevel intervals of this unimodal function,
$$
     \sum_{q\ge1\ {\rm odd}} f(q2^{-j})
                 \le 2^{j-1}\int_0^\infty f+\max f .
$$
Hence $\sum_{j>0}2^j w_j^*\le 1/228+1/168$. For $j=-r<0$ each weighted term is $512^r q^4 e^{-T q^2 4^r}$. Increasing $r$ by one costs a ratio at most $512e^{-42}$, and increasing the odd $q$ by two costs at most $81e^{-112}$. Thus
$$
            \sum_{j<0} 2^{|j|} w_j^*
                  \le 512(3/8)^{14}(1-1/100)^{-2}.
$$
Since $w_0^*\ge e^{-T}\ge(25/68)^4(1+29/100+(29/100)^2/2)$, subtracting both weighted tail bounds leaves more than $1/75$. This proves (7) by the same series argument. The [exact checks](check_tip_filter.py) verify these rational comparisons, the normalization constants, the block endpoint polynomial and the character cancellations in §4.

### Eliminating the kernel by a ratio at an arbitrary degree

Let $n=\lfloor\log_4 k\rfloor$ and take $\beta_\ell$ to be the indicator of $|\ell-(n+1)|\le n/3$. Then for some $\epsilon>0$,
$$
                    a=\frac38\,\frac{u_k}{u_k(\beta)}
                                         +O(k^{-\epsilon}).          \tag{8}
$$
Indeed for $|j|\le n/4$ we have $b_{n+1+j}=a_1$ since every multiple with factor at least two is too large. For the unmasked moments the corresponding factor is $a$. On this whole range of $s_k$, the remaining grid weights have exponentially small total outside $|j|\le n/4$, by the same estimates as for (5). The weight at $j=0,q=1$ stays bounded below. This proves (8) and ensures the denominator is eventually positive.

## 4. One quadratic phase without deconvolution

The underlying trick from [the polynomial fibre test](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L24620-L24672) is to remove unwanted polynomial values by additive characters. Here one character suffices. Take real masks. Put
$$
 J=\lfloor\sqrt n\rfloor,\qquad p=n+J+2,\qquad
 Z=s+2\pi i4^J,\qquad
 C_s=\frac{T^2\Gamma(5/2)}{32s^{5/2}},\qquad s>0 .
$$
One may prescribe any sufficiently large $p$ by taking $J=\lfloor\sqrt p\rfloor$ and $n=p-J-2$ instead. The estimates only use $J=\sqrt n+O(1)$.

Let $r_j$ be any real sequence with $|r_j|\le1$. Uniformly over these choices,
$$
 2^{3J}\sum_{j,q}\frac{x_{jq}^4}{q^4}e^{-s x_{jq}}
                     \sin(2\pi4^J x_{jq}) r_j
     =\frac{\Gamma(5/2)}{32s^{5/2}} r_{J+1}+O_s(2^{-J}).           \tag{9}
$$
The proof uses the odd-square grid twice. First all terms $j\le J$ vanish identically. For $j=J+k$ with $k\ge1$ put $N=2^{J+k}$ and $f(y)=y^4e^{-s y^2}$. The $j$ layer without $r_j$ on the left equals
$$
  2^{-3k}N^{-1}\sum_{q\ge1\ {\rm odd}}
          f(q/N)\sin(2\pi q^2/4^k).
$$
At $k=1$ the sine is exactly one. The odd mesh has spacing $2/N$, giving
$$
   \frac1{16}\int_0^\infty y^4 e^{-s y^2}\,dy+O_s(2^{-J})
       =\frac{\Gamma(5/2)}{32s^{5/2}}+O_s(2^{-J})
$$
using the integrable derivative of $f$. For every $k\ge2$ the shift $q\mapsto q+4^{k-1}$ preserves oddness and reverses the sine. Indeed the change in the argument divided by $2\pi$ is $q/2+4^{k-2}$. The partial sums of the sine over odd $q$ are bounded by $C4^k$ by splitting into pairs of adjacent blocks. Summation by parts therefore bounds that layer by
$$
 C_s' 2^{-3k}4^k/N=C_s' 2^{-J-2k}.
$$
Summing proves (9). In particular this uses one character with no limit over a separate auxiliary averaging window. The need for a real sequence $r_j$ is only for taking an imaginary part in the next step.

Taking $X=(4-|c|^2)/(4Th)$ and $g(x)=e^{-Zx}$ in (3) costs $A=O_s(4^J)$. Putting $r_j=b_{n+j+1}$ in (9) after allowing a bound of four instead of one yields
$$
        -2^{3J}h^{-4}\Im\int e^{-ZX}\,dm_\beta
                  = C_s b_p+O_s(2^{-J}+2^{5J-\eta n}).                \tag{10}
$$
We can implement this directly with **holomorphic** moments in a finite interval. Set
$$
       L=4^{4J},\qquad \lambda=ThL/Z,\qquad B=4^{n+3J}.
$$
Then
$$
 \boxed{\displaystyle
 -2^{3J}h^{-4}\Im
   \sum_{k=4^n}^{B}\binom{L+k-1}{k}
      \left(\frac{\lambda}{2+\lambda}\right)^L
      \left(\frac{2}{2+\lambda}\right)^k u_k(\beta)
      =C_s b_p+O_s(2^{-J}).}                                          \tag{11}
$$
Choosing $s=(18T^2\Gamma(5/2))^{2/5}$ makes $C_s=1/576$, the constant in [the third-derivative difference](TipStieltjes.md#7-an-elementary-evaluation-over-one-complete-scale). Formula (11) has large absolute coefficients before cancellation. Its use here is theoretical.

### Keeping the complex phase bounded on the actual set

Put $u=(c+2)/(Th)$, $x=\Re u$, $y=\Im u$. On $M$, by [Extremum (8)](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors) and compactness,
$$
      X\asymp x,\qquad |y|\le C\sqrt h\,x^{3/2},
                  \qquad 0\le x-X\le C h x^2.
$$
Consider $R(u)=(1+Zu/L)^{-L}$. Along the segment from $X$ to $u$, at $v=\xi+i\gamma$ one has $\xi\asymp x$ and $|\gamma|\lesssim\sqrt h\,\xi^{3/2}$. Therefore
$$
  |1+Zv/L|^2
       \ge 1+\frac{2s\xi}{L}
               -C\frac{|Z|\sqrt h\,\xi^{3/2}}{L}
                      +\frac{|Z|^2\xi^2}{L^2}
       \ge 1+\frac{s\xi}{L}
$$
for large $n$, by $hL\to0$ and the arithmetic-geometric mean inequality. Thus $|R'(v)|\le C_s |Z|(1+x)^{-12}$ by the binomial expansion. Also
$$
   |R(X)-e^{-ZX}|\le C_s\frac{|Z|^2 X^2}L(1+X)^{-12}.
$$
Indeed for $\Re v\ge0$ one has $|(1+v)^{-1}-e^{-v}|\le3|v|^2/2$ by the Taylor remainders. The moduli of both functions are at most $(1+\Re v)^{-1}$. Compare the $L$th powers at $v=ZX/L$ by a telescoping sum. As the $h^{-4}$ scaled mass with $x\le b$ is $O(b^4)$ for all $b>0$, integration gives
$$
          2^{3J}h^{-4}\int_M|R(u)-e^{-ZX}|dm
              \ \lesssim_s\ 2^{3J}\left(4^J\sqrt h+4^{2J}/L\right)
                         =O_s(2^{-J}).
$$
This replacement controls the large imaginary exponent even away from the tip.

### Truncating in both directions

Put $r=|2/(2+\lambda)|$. The full binomial expansion of $R(u)=(\lambda/(2+\lambda+c))^L$ converges uniformly on $M$ since $r<1$. The absolute sum for $k<4^n$ is at most
$$
       \left|\frac{\lambda}{2+\lambda}\right|^L
                    \binom{L+4^n}{L}
         \le (C_s'4^{-J})^L,
$$
where $|\lambda|\asymp_s h4^{3J}$ and $L\ll4^n$. For $k>B$ split $r^k$ into two half powers and sum the full binomial bound. The result is at most
$$
       r^{B/2}\left|\frac{\lambda}{(2+\lambda)(1-\sqrt r)}\right|^L
               \le e^{-c_s4^{5J}}(C_s'4^J)^L
$$
since $1-r\asymp_s\Re\lambda\asymp_s h4^{2J}$. Both bounds are negligible after the normalization in (11). This finishes the proof.

## 5. A control preserving every bounded period test

The following deletion experiment checks the logical force of the identity. It preserves the entire relation (2) with all its masks, any prescribed finite initial list of period areas and the interior disk contribution, while changing the limiting mass.

Fix $D_0\ge2$ and select a prime $d_0>D_0$. There is an attracting component $V_0$ of exact period $d_0$. Indeed $f_c^{d_0}(0)$ has degree $2^{d_0-1}$ and a simple zero at $0$ by the quadratic recurrence, hence a nonzero root. At that root the period divides $d_0$ and cannot be one. Choose the threshold $m_0$ for the selected copy annuli larger than $d_0$. By TipPeriods §3 each copy sends every original component $V$ to a whole attracting component of period $(m+l+1)\operatorname{per}(V)$. An output component has at most one parent, since distinct selected disks are disjoint across and within annuli, and in one copy the charts of different components are disjoint. The integer period increases strictly on every such edge.

Delete $V_0$ and recursively all descendants under these copy maps. Let $M'$ be the union of the retained attracting components and $a'_d=m(M'\cap\mathcal H_d)$. An output in a selected disk's straightened copy is retained if and only if its parent is retained, since $V_0$ itself cannot be such an output. The copy error bound (9) in TipPeriods holds on every sublist by the absolute sum. The other omitted regions still satisfy (7) and (13) by inclusion. Thus the argument of §1 applies with $a'_d$ and the restricted measures on $M'$, and the rest of the calculation applies with these substitutions as well. We have $a'_d=a_d$ for every $d\le D_0$ and $\sum a'_d\le a-m(V_0)<a$. The main cardioid remains intact, hence the original disk of radius $1/4$ remains up to a null set. For example its open interior belongs to the cardioid by the fixed multiplier $\lambda=1-\sqrt{1-4c}$, since $|\lambda|=4|c|/|1+\sqrt{1-4c}|<1$ there.

This is a control on the use of local copy data and the projected traces. The deleted set does not satisfy the full critical-orbit membership criterion defining $M$. In particular the holomorphic moments entering the test change. The new filter isolates the period labels and evaluates its own scalar factor exactly, but a separate argument is needed to evaluate (1) for the **actual** critical orbit without invoking those unknown area moments.
