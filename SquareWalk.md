# A Gaussian limit of the exact Laplace steps

1 January 2027. Informal. Use the notation of [AffineHeat](AffineHeat.md). With $N=2^{n+1}$ set $Q_s=P_n^2/\Lambda_N+sc$, where $\Lambda_N\to\infty$ and $\log\Lambda_N=o(N)$. For an input $w$, a step $s\to t$ adds $(t-s)c$ after choosing a uniform root of $Q_s(c)=w$, counting multiplicities. It has transition operator $T_{s,t}$. Put
$$
       b=\int c\,d\omega(c)=-\tfrac12,\qquad
       v=\int |c-b|^2\,d\omega(c)>0,\qquad
       \gamma_y(dw)=y^{-1} e^{-|w|^2/y}dm(w)\quad(y>0),
       \qquad \gamma_0=\delta_0 .
$$
Take a square starting at $s$, traverse it $l$ times with successive steps
$$
            \epsilon,\ i\epsilon,\ -\epsilon,\ -i\epsilon,\qquad
                     \epsilon=(4l)^{-1/2},
$$
and call the product of the $4l$ operators in chronological order $B_{N,l,s}$. With $N,l\to\infty$ at **arbitrary relative speed**,
$$
 \begin{aligned}
      B_{N,l,s}f(w)&\longrightarrow \int f(w+u)\,d\gamma_v(u),\\
      N(B_{N,l,s}^*m-m)&\longrightarrow
          (s_\#m_M)*\int_0^1\gamma_{vr}\,dr.                          \tag{1}
 \end{aligned}
$$
The first convergence is locally uniform for continuous compactly supported $f$. The second is vague. The distinction matters because the integral of the first limiting operator against planar measure sees zero excess.

## 1. Centering the increments

Write $s_j$ for the current vertex and $\delta_j=s_j-s_{j-1}$. At all sufficiently large $N$ the uniform root law has mean $b$ and complex centered second moment $1/4$, exactly for all targets. The first two power sums only use the two leading nontrivial coefficients, unchanged upon adding affine terms when $N>3$. For $P_1=c^2+c$ the root mean is $-1/2$. For $P_2=c^4+2c^3+c^2+c$ the mean square is $1/2$ and stays there under the later squarings and linear additions. These values pass to $\omega$ by [the root limit](AffineHeat.md#2-a-uniform-root-limit-including-the-small-targets). On bounded sets of inputs the absolute centered second moment converges uniformly to $v$ by the same result.

Consider any consecutive part of the walk starting at index $j$ with $W_j=w$. Then
$$
                 W_k-w-b(s_k-s_j)
$$
is a complex martingale. While the positions stay in a fixed disk each centered increment is bounded by $C\epsilon$. The predictable trace of the two-dimensional covariance over $k-j$ steps on this event is
$$
      (k-j)\epsilon^2 v+o(1).
$$
The difference of its diagonal entries plus twice $i$ times the off-diagonal entry is exactly $\sum_{j<h\le k}\delta_h^2/4=O(\epsilon^2)$, because the squares alternate in sign. The mean displacement $b(s_k-s_j)$ is $O(\epsilon)$.

Paths may be localized uniformly. At all vertices the root bound in [AffineHeat §3](AffineHeat.md#3-the-limiting-excess) is $C(1+|W|)^{1/3}$ for $N\ge4$ sufficiently large. Starting in a bounded set and stopping at the first exit from a disk of radius $L$, the centered increments have bound $C(1+L)^{1/3}\epsilon$. The maximal martingale exponential inequality applied to the two signs of the two coordinates gives an exit probability at most $4\exp(-c L^{4/3})$ for large $L$. Here one can use the exponential supermartingale from the conditional bound $\mathbb E[e^{\lambda X}\mid\mathrm{past}]\le e^{\lambda^2 B^2/2}$ for real mean-zero increments $|X|\le B$, followed by optimization in $\lambda$.

For a direct limit argument, after an exit replace the rest of the centered increments by independent bounded increments with the covariances of $\delta_h(c-b)$ for $c\sim\omega$. For a fixed real two-vector $\xi$, conditional Taylor expansion of each characteristic function differs from that of a centered Gaussian with this deterministic target covariance by $o_L(1)\epsilon^2+O_{L,\xi}(\epsilon^3)$, where the first bound is for fixed $\xi,L$ as $N\to\infty$. The sum of these errors tends to zero, by telescoping conditional expectations from the last step. Then let $L$ increase. Along any sequence with $(k-j)/(4l)\to r$, the displacement converges to $\gamma_{vr}$. This also holds for varying initial position in a compact set. In particular it gives the first limit and the analogous approximation uniformly over all suffixes with the corresponding remaining fraction of steps.

## 2. The term after subtracting planar measure

For $f$ supported in a fixed disk, each suffix applied to $f$ is bounded at large $|w|$ by
$$
                   4\|f\|_\infty\exp(-c |w|^{4/3}).
$$
Indeed, stop at the first displacement of size $|w|/2$ from $w$ and use the same inequality. Thus the preimage integrals of the suffix tests under $Q_{s_j}$ have uniformly integrable tails by escape. For a sequence of indices with $1-j/(4l)\to r$ these integrals tend to
$$
                  \int_M\int f(sc+u)\,d\gamma_{vr}(u)\,dm(c)
$$
by the first part and [AffineHeat (6)](AffineHeat.md#3-the-limiting-excess). This convergence for every sequence, with a continuous limit as a function of $r$, makes [the exact sum (4)](AffineHeat.md#1-the-measure-identity) a convergent Riemann sum after integration. That proves (1).

## 3. Which constants can be eliminated?

At $s=0$ the second limit in (1) has density against $dm$, for $w\ne0$,
$$
       \frac{a}{v}\int_{|w|^2/v}^\infty e^{-x}\frac{dx}{x}
          =-\frac{a}{v}\log |w|^2+O(1)
                    \quad(w\to0).
$$
Testing with $e^{-t|w|^2}$ gives exactly
$$
                  a\,\frac{\log(1+tv)}{tv}.
$$
The same proof of convergence applies by adding the Gaussian tail at $|w|/2$ to the bound in §2. For $s\ne0$ the input $s_\#m_M$ in (1) instead has density $|s|^{-2}$ on the scaled set, including the disk of radius $|s|/4$.

There is a way to remove $v$ entirely. Use $l$ round trips from $0$ to $(2l)^{-1/2}$ and back, with no imaginary steps. The argument stays the same except that the complex centered second moment of the limiting increment over a suffix of fraction $r$ is $r/4$. Thus the two real variances are $r(v+1/4)/2$ and $r(v-1/4)/2$, with zero covariance. For any continuous cutoff $\chi$ equal to one near zero and of compact support, use $B^{\rm line}_{N,l,0}$ for the resulting product. We obtain
$$
 \boxed{\displaystyle
  \lim_{R\to\infty}\ \lim_{N,l\to\infty}
       N\int w^2\chi(w/R)\,d\big((B^{\rm line}_{N,l,0})^*m-m\big)(w)
     =\frac a8 .}                                                     \tag{2}
$$
Indeed the limiting second moment is $a\int_0^1(r/4)\,dr$, and the Gaussian moments justify removing the cutoff after taking the limit.

For a harmonic polynomial probe without cutoff, the first and second power sums give
$$
                    B^{\rm line}_{N,l,0}(w^2)=w^2+1/4
$$
exactly at every sufficiently large $N$. The integral of the constant increase over the plane diverges. In particular one cannot use that exact identity inside (2) to assign the incoming mass. The same issue persists if the steps are chosen so that the constant increase vanishes. Only localized tests give (1), and the cutoff terms then contribute.
