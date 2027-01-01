# One rational target for all mixed moments

Informal proof, 1 January 2027. Write $dm=dA/\pi$, $P_0=c$, $P_{i+1}=P_i^2+c$, $J_0=1$, $J_{i+1}=2P_iJ_i$, $Y=J_N$, $d=2^N-1$. Let $M$ be the Mandelbrot set.

There is an explicit finite rule using just real algebraic comparisons on the polynomial data, returning **one positive dyadic number** $y_N$ with
$$
    y_N\longrightarrow 1,\qquad
    2^{N+\lceil\log_2 N\rceil}y_N\in\mathbb Z .
$$
The roots on this fiber are simple for all sufficiently large $N$. For **every** pair of nonnegative integers $j,k$ the same choice gives
$$
  \boxed{\displaystyle
     \lim_{N\to\infty}
             \sum_{J_N(c)=y_N}
               \frac{y_N\, c^j\bar c^{k+1}}{(k+1)J_N'(c)}
                =\int_M c^j\bar c^k\,dm .}                           \tag{1}
$$
In particular the normalized area uses $j=k=0$. This removes complex target optimization and allows a real target tending to a prescribed nonzero number. It leaves open whether the constant choice $y_N=1$ works. The selection uses no area input and makes no attempt to optimize running time.

Let $K=[-3,3]^2$ in the parameter plane. More generally, for each $0<\alpha\le1$,
$$
 \sup_{\|g\|_{C^\alpha(K)}\le1}
 \left|\int_K g(c)\left(\frac{y_N}{y_N-Y(c)}-\mathbf1_M(c)\right)dm(c)\right|
                   \longrightarrow0                                  \tag{2}
$$
with the supremum norm plus Hölder seminorm. The kernel has poles. Convergence here uses cancellation.

## 1. The finite comparisons

For $N\ge6$ set $h=2^{-N-\lceil\log_2 N\rceil}$ and $I=[1/2,2]$. Use the grid $G=I\cap h\mathbb Z$. Keep the points $y\in G$ satisfying both conditions
$$
 \begin{aligned}
        &|Y(c)-y|\ge h &&\text{whenever }Y'(c)=0,\\
        &W(y+v)-W(y)\le N^2 |v| &&\text{for all } v\in\mathbb C,\quad |v|\le1/8 ,
 \end{aligned}                                                        \tag{3}
$$
where $W(u)=\sum_{Y(c)=u}|c|^2$ counts multiplicities. These are real algebraic tests. One can quantify the root list by matching polynomial coefficients, then eliminate quantifiers over a real closed field. Write $G_*$ for the set kept.

For a polynomial $g=\sum b_{jk} c^j\bar c^k$ of total degree $<d-2$ set
$$
     F_g(c)=\sum b_{jk} c^j\frac{\bar c^{k+1}}{k+1},\qquad
     T_y(g)=\sum_{Y(c)=y}\frac{y F_g(c)}{Y'(c)}
                  \quad(y\text{ regular}).
$$
At level $\ell$ take the tensor product Bernstein basis $\mathcal B_\ell$ on $K$, with degree $n=2^\ell$ in each variable. Its elements are products of
$$
               B_i^n(x)=\binom ni x^i(1-x)^{n-i},\quad 0\le i\le n,
$$
at $x=(\Re c+3)/6$ and at $x=(\Im c+3)/6$, with independent indices. Extend them as polynomials to the plane. Use levels $0\le\ell\le L=\lfloor N/2\rfloor$. Then $2^{L+1}<d-2$.

For two linear functionals $T,S$ define
$$
        D(T,S)=\max_{0\le\ell\le L}
          \frac{\sum_{g\in\mathcal B_\ell}|T(g)-S(g)|}{(1+\ell)^5}.
$$
Choose the least minimizer in $G_*$ of
$$
          |y-1|+\operatorname{median}_{z\in G_*} D(T_y,T_z),          \tag{4}
$$
taking the lower median. If $N<6$ or $G_*=\varnothing$ use $1$. All inputs to (4) are algebraic.

## 2. The kernel and the vanishing shell

Use [the product limit and logarithmic comparison](ProductPeak.md#2-a-logarithmic-comparison) at threshold zero, including [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Almost everywhere $|Y|\to0$ on $M$ and $|Y|\to\infty$ off $M$. Thus
$$
              \sigma_N=m\{1/4\le|Y|\le4\}\to0.                      \tag{5}
$$
This shell is inside $K$ for large $N$. Write $L_y(c)=y/(y-Y(c))$. For regular $y\in I$, integration by parts as in [ProductPeak §5](ProductPeak.md#5-a-single-complex-target-controls-every-tested-derivative) gives
$$
                 T_y(g)=\int_{\mathbb C} g L_y\,dm .
$$
The restriction on the degree makes the boundary term at infinity vanish and gives absolute integrability.

Here are uniform bounds for the exterior. For $r=|c|\ge3$, $|P_i|\ge2(r/2)^{2^i}$ by induction, since $|P_i|\ge r$ gives $|P_{i+1}|\ge |P_i|^2/2$. Hence $|Y|\ge4^N(r/2)^d$. Also $\sum_{\mathcal B_\ell}|g(c)|\le (1+r/3)^{2n}\le(r/2)^{4n}$.
Consequently the absolute contribution from $\mathbb C\setminus K$ tends to zero even summed over a whole basis, uniformly in the level and the target. The same holds for any fixed polynomial. On $K$ off the shell we have
$$
       \int_{K\setminus\mathrm{shell}}\sup_{y\in I}
                              |L_y-\mathbf1_M|\,dm\to0
$$
by bounded convergence. On the shell the indicator costs at most $\sigma_N$ against an entire basis by positivity and the partition of unity.

## 3. Cancellation on a real interval

For a compactly supported finite positive measure $\mu$ in the plane write
$$
         C_\mu(y)=\int\frac{d\mu(u)}{y-u}
$$
where absolutely convergent. For real $y$ and $\lambda>0$,
$$
      \big|\{y:|C_\mu(y)|>\lambda\}\big|
                   \le 2\pi \mu(\mathbb C)/\lambda                  \tag{6}
$$
on this set of definition, with length on the left. To see this, reflect the upper half of $\mu$ to the lower half and write $F$ for the resulting transform in the upper half-plane. On the real line the real part is unchanged and all imaginary contributions now have the same sign. Vertical boundary limits agree with this calculation at points of absolute convergence, by domination. The harmonic function
$$
       H(z)=\Re\frac{iF(z)}{\lambda+iF(z)}
$$
is nonnegative and bounded by one since $\Re(iF)\ge0$. Its boundary value is at least $1/2$ wherever $|C_\mu|>\lambda$. For $\epsilon>0$ the Poisson formula on the line at height $\epsilon$ gives
$$
       \int_{\mathbb R}\frac{R^2 H(x+i\epsilon)}{R^2+x^2}\,dx
                          =\pi R H(iR+i\epsilon).
$$
Let $R\to\infty$, using $iRF(iR+i\epsilon)\to\mu(\mathbb C)$, then $\epsilon\downarrow0$ with Fatou. This proves (6).

For $g\in\mathcal B_\ell$ let $\mu_g$ be the pushforward by $Y$ of $g\,dm$ on the shell. Absolute convergence holds off the finitely many critical values by the inverse function theorem. The masses sum to $\sigma_N$. For $y$ uniform on $I$ the shell term is $y C_{\mu_g}(y)$. By (6), integration of the distribution function and subadditivity, for $0<p<1$,
$$
  \mathbb E\left(\sum_{g\in\mathcal B_\ell}|yC_{\mu_g}(y)|\right)^p
   \le \frac{C}{1-p}\sum_g\mu_g(\mathbb C)^p
   \le \frac{C}{1-p}(2^\ell+1)^{2(1-p)}\sigma_N^p .
$$
Take $p=1-1/(\ell+2)$. The right hand side is $O((1+\ell)\sigma_N^p)$. After division by $(1+\ell)^{5p}$ the bounds sum to $o(1)$ over all levels through $L$, by (5) and $p\ge1/2$. Markov and the union bound now give, for $T(g)=\int_M g\,dm$,
$$
             D(T_y,T)\longrightarrow0
                         \quad\text{in measure on }I .              \tag{7}
$$
The absolute value inside each Cauchy integral could spoil this argument. In particular the proof does not require $\sigma_N N\to0$.

## 4. Transport to the grid

Let $\nu$ be the pushforward by $Y$ of $dm$ restricted to $K$. The first test of (3) loses at most $3(d-1)$ grid points and hence a vanishing fraction. At any point $y$ passing it, all inverse branches on the open disk $B(y,h)$ are regular and inside $K$, by properness, simple connectivity and §2. There $\nu$ has subharmonic density with respect to $dm$, the sum of squared absolute derivatives of the branches. In particular
$$
 \nu(B(y,r))\le (r/h)^2\nu(B(y,h))\quad(0<r\le h),\qquad
 \sup_{B(y,3h/4)}\frac{d\nu}{dm}\le C h^{-2}\nu(B(y,h)).            \tag{8}
$$
Let $\sum_y'$ run over points passing this first test. We claim
$$
 h\sum_y' \sup_{|v|\le h/4}\int_K |L_{y+v}-L_y|\,dm
                                     \le C(h+\sigma_N).             \tag{9}
$$
Off the shell the integrand is $O(h)$. On $|Y-y|<h/2$ the integral is $O(\nu(B(y,h))/h)$ by the density bound in (8) and local integration of the two reciprocal distances. The disks of radius $h$ have bounded overlap inside the shell in target coordinates. On the rest of the shell use
$$
 |L_{y+v}-L_y|\le C h |Y-y|^{-2},\qquad
          \sum_{y\in G:\ |u-y|\ge h/2}h^2|u-y|^{-2}\le C .
$$
The second estimate follows by grouping according to distance of $y$ from $\Re u$ in steps of $h$. This proves (9).

On $K$ the sum of absolute differences of the integrals in any basis is dominated by the integral in (9). Exterior errors are uniformly negligible. The intervals $[y-h/4,y+h/4]\cap I$ are disjoint and have length at least $h/4$. For any fixed $\epsilon>0$, apart from $o(1/h)$ exceptions the variation of $T$ with the target on these intervals, measured by $D$, is below $\epsilon$. Thus (7) gives $D(T_y,T)\to0$ in grid proportion on the first-test points.

## 5. Absolute control of the selected point

The logarithmic comparison of [ProductPeak](ProductPeak.md) gives
$$
       W(y+v)-W(y)
           \le 2|v|\int_{\mathbb C}\frac{dm(c)}{|Y(c)-y|}.
$$
The right hand integral has grid average $O(1+\log(1/h))=O(N)$ over the first-test points. Indeed the exterior of $K$ costs $O(1)$ by §2. On $|Y-y|<h/2$ the proof of (9) bounds the average by $C\sigma_N$, and on the remainder in $K$ use
$$
                 \sum_{y\in G:\ |u-y|\ge h/2}h|u-y|^{-1}
                          \le C(1+\log(1/h)).
$$
Thus the second test in (3) loses only a vanishing fraction too.

Conversely the second test controls absolute values for **each** retained point. For $0<r\le1/16$ average $v$ on $|v|=2r$. Jensen applied to the logarithmic difference gives
$$
                2(\log 2)\,\nu(B(y,r))
                  \le 2\int_0^{2r}\nu(B(y,t))\,\frac{dt}{t}
                  \le 2 N^2 r .
$$
Sum reciprocal-distance integrals on dyadic rings from $1/16$ down to $h$. Below $h$ use (8), now with $\nu(B(y,h))\le C N^2 h$, so that the ring bounds decrease geometrically. This proves
$$
                   \sup_{y\in G_*}\int_K |L_y|\,dm\le C N^3 .        \tag{10}
$$

By (7) and (9), for every $\epsilon>0$ all but a vanishing fraction of $G_*$ satisfy $D(T_y,T)<\epsilon$. In particular such a point exists within $\epsilon$ of one for all large $N$. Its score in (4) is at most $3\epsilon$ by the triangle inequality.
At least half the points are then within $3\epsilon$ of the selected functional, so one of those also lies within $\epsilon$ of $T$. This proves $y_N\to1$ and $D(T_{y_N},T)\to0$. Every fixed polynomial belongs to the span of one fixed basis. This already proves (1).

## 6. Uniform Hölder tests

Rescale $K$ to the unit square. For a function in the unit ball in (2), let $g_\ell$ be the tensor Bernstein polynomial with coefficients given by function values at the mesh of size $2^{-\ell}$. Binomial variance gives $\|g-g_\ell\|_\infty\le C_\alpha 2^{-\ell\alpha/2}$, since $g_\ell$ is an expectation at two independent rescaled binomial variables. Also $g_\ell-g_{\ell-1}$ has coefficients bounded by $C_\alpha 2^{-\ell\alpha/2}$ **in the level $\ell$ basis**. Indeed raise degree from $n/2$ to $n$ in each coordinate by multiplying by $(x+1-x)^{n/2}$. The new coefficient at index $i$ averages old indices $k$ with weights
$$
            \frac{\binom{n/2}{k}\binom{n/2}{i-k}}{\binom ni} .
$$
This is the hypergeometric law from drawing $n/2$ objects without replacement out of $n$ containing $i$ successes. The rescaled index $2k/n$ has mean $i/n$ and variance $O(1/n)$ by the nonpositive covariance of distinct draws. Use independent weights for the two coordinates and apply the Hölder bound.

Now telescope from $g_0$ to $g_L$. On $K$ the discrepancy in each basis is bounded by $(1+\ell)^5 D(T_{y_N},T)+o(1)$ in sum of absolute values, with the uniform $o(1)$ from the exterior estimate. The series $\sum_\ell (1+\ell)^5 2^{-\ell\alpha/2}$ converges. The remaining error on $g-g_L$ is $O_\alpha((1+N^3)2^{-L\alpha/2})$ by (10). This proves (2).

## 7. Thresholds and the missing trace

The argument is uniform if $Y$ is replaced throughout by $4^{\lfloor sN\rfloor}J_N$ for $0\le s<\infty$, and $M$ on the right by the corresponding multiplier threshold set in [ProductPeak §1](ProductPeak.md#1-a-finite-algebraic-rule). In fact for any sequence of thresholds one can pass to a subsequence with limit in $[0,\infty]$. The threshold indicators converge almost everywhere on it, the scaled product tends in modulus to zero or infinity as in [ProductPeak (6)](ProductPeak.md#2-a-logarithmic-comparison), and the exterior bound only improves. This gives (5) and the off-shell bound on that subsequence, with the varying indicator. The grid estimates are unchanged. Thus the errors in (1) for each pair and in (2) for each exponent tend to zero uniformly in the threshold, and the selected targets tend uniformly to one.

A useful diagnostic comes from separating the pairing from the trace. The [Schur calculation in OpenAI/math XIV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex#L1241-L1274) and the [projections in XVIII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex#L5277-L5357) motivated this check. The following complex polynomial calculation is independent of those arithmetic constructions.

On a regular fiber write $u_i=y/Y'(c_i)$, $v_i=c_i$. By Lagrange interpolation $\sum_i u_i=0$. Average $uv^*$ over simultaneous permutations of rows and columns. The resulting matrix has constant diagonal and constant off-diagonal, column sums zero and unchanged trace, so it equals
$$
            \frac{T_y(1)}{d-1}
           \left(I_d-\frac{\mathbf1\mathbf1^*}{d}\right).
$$
Independent permutations give zero. Simultaneous permutation preserves the value sought but leaves the scalar on this entire subspace undetermined. Omitting conjugation makes the trace zero by the same Lagrange rule. This identifies a limitation of averaging the trace. It places no restriction on the existence of a closed form by a different calculation.

See [the exact finite checks](check_product_peak.py) and [the stationary equation](ProductPeak.md#6-what-the-recurrence-would-still-have-to-compute).
