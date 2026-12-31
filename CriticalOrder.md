# The transition at multiplier $2^n$

31 December 2026. Informal. Write $f(z)=z^2+c$, $D=2^n$, $F=f^n$, $X_j=f^j(0)$, $g(c)=G_M(c)/2$ with $G_M$ the exterior Green function extended by zero, and $a=m(M)$ for $dm=dA/\pi$. Use all $D$ finite roots $F(y)=y$, with multiplicity, and put
$$
                   L_y=F'(y),\qquad w_y=L_y/D .
$$
This gives a different scale from the [small common multiplier](SingleTarget.md) and the [exponential exterior regime](BinaryPencil.md). Here is the limiting mass at any *fixed* threshold $r>0$ for almost every parameter.
$$
             \boxed{\displaystyle
               \frac1D\#\{y: |w_y|\le r\}\ \longrightarrow\
                                      \frac12\mathbf1_M(c).}          \tag{1}
$$
The same limit holds with strict inequality. We use this to compute a trace limit for [all orders together](OrderTrace.md), and a difference of two squared root sums. For a single fixed pair without averaging, see [FixedPhase](FixedPhase.md) and [the uniform argument](UniformMultipliers.md). The missing step for evaluating the area is to compute the difference in constants directly.

## 1. The multiplier law

Exclude the real line, nonhyperbolic parameters and parameters with finite critical orbit. Together these are null by [the joint exceptional theorem](swarm/exceptional/ZeroExceptional.lean) and countability for finite orbits. For such a fixed $c$ and a uniformly sampled point as above, there is $\sigma(c)>0$ with
$$
         \frac{\log |w_y|-ng(c)}{\sqrt n}
                       \ \xrightarrow{\rm law}\ \sigma(c) Z,\qquad
                   Z\sim N(0,1).                                   \tag{2}
$$
Here and below the Gaussian cdf is $\mathcal N$.

We detail the use of [Sharp and Stylianou, §3, especially Lemmas 3.3, 3.5 and 3.11](https://arxiv.org/pdf/2010.15646#page=5). The Julia set is not contained in a generalized circle. Its symmetry under $z\mapsto-z$ would force a circle centered at zero or a line through zero since two distinct generalized circles intersect in at most two points. In the circle case forward invariance forces $c=0$ by the same intersection test. In the line case infinitely many points on that line must map back into it, forcing the line and $c$ real.

Take $r_0=\log |f'|$ on the Julia set and $\alpha$ the derivative of the pressure $P(t r_0)$ at $t=0$. This is an interior choice by strict convexity as in Lemma 3.3. Thus $\xi=0$ in their notation, $H(\alpha)=\log 2$, and the asymptotic variance is strictly positive. With $b=t/\sqrt n$, their small-frequency estimate gives
$$
  D^{-1}\sum_{y\ {\rm repelling}}e^{ib(\log|L_y|-n\alpha)}
         =\left(1-\frac{\sigma(c)^2 b^2}2+O_c(|b|^3)\right)^n
                 +O_c(\beta^n),\qquad 0<\beta<1 .
$$
All repelling fixed points of the iterate are included, regardless of exact period. This proves the centered Gaussian limit. The attracting cycle, when counted, adds at most its period many terms. To identify the center, the empirical mean of $\log |L_y|/n$ must tend to $\alpha$ by the limit and boundedness of $\log|f'|$ on the Julia set and the possible attracting cycle. But $f$ permutes the roots, so
$$
                 \prod_y w_y=X_n^n,\qquad
      \frac1{nD}\sum_y\log |L_y|=\log 2+\frac{\log|X_n|}D
                                      \longrightarrow\log 2+g(c) .
$$
The attracting cycle avoids zero and at escape we used the definition of the Green function. This proves (2).

Fix real $s$, let $r_n=\exp(s\sqrt n)$ and set
$$
                        h_s(c)=\mathbf1_M(c)\mathcal N(s/\sigma(c)).
$$
In particular the functions $h_s$ are measurable up to null sets by the following limit. On the Riemann sphere,
$$
             D^{-1}\sum_y\delta_{w_y/r_n}
                \ \longrightarrow\ h_s(c)\delta_0+(1-h_s(c))\delta_\infty .
                                                                    \tag{3}
$$
Indeed the fraction in every fixed disk of positive radius about zero tends to $h_s$ by (2), proving also (1). Any factor $\exp(o(\sqrt n))$ in $r_n$ is immaterial here.

## 2. The resolvent in the order variable

For each $n$ use the rational continuation of the power series at zero. By [OrderTrace (12)](OrderTrace.md#a-direct-check-for-every-power),
$$
 T_n(x,c)=\sum_{m\ge0}x^m\operatorname{Tr} A_m^n
         =\sum_{y\ {\rm repelling}}\frac{L_y}{(L_y-1)(L_y-Dx)}
                              -\frac{\mathbf1_M(c)}{1-x}.
$$
For $1\le q<2$ one has on compact subsets of $(\mathbb C\setminus\{0,1\})\times\mathbb C$,
$$
               \boxed{\displaystyle
           T_n(x,c)\ \xrightarrow{L^q(dx\,dc)}\
                       -\frac{1+x}{2x(1-x)}\mathbf1_M(c).}            \tag{4}
$$
Both measures here are planar. More generally, after restoring the last term to the left, replacing $x$ by $r_n x$ and multiplying by $r_n$, the limit away from $x=0$ is $-h_s(c)/x$.

Indeed the map $u\mapsto (u-x)^{-1}$ into $L^q$ on each compact $x$-disk is continuous on the sphere with value zero at infinity. This follows from local integrability and translation continuity. Consequently (3) gives
$$
              \frac1D\sum_y\frac1{w_y/r_n-x}
                    \ \xrightarrow{L^q(dx\,dc)}\ -h_s(c)/x.
$$
One can first work in $L^q(dx)$ for each good $c$, and then use the uniform norm bound and dominated convergence. Removing the attracting terms makes no difference. For the extra factor $L_y/(L_y-1)$ use
$$
 r_n\sum_{\rm rep}\frac{L_y}{(L_y-1)(L_y-D r_n x)}
   =\frac{D r_n x}{D r_n x-1}\frac1D\sum_{\rm rep}\frac1{w_y/r_n-x}
                   +\frac{r_n}{1-D r_n x}\sum_{\rm rep}\frac1{L_y-1}.
$$
By the polynomial fixed point index the last sum is zero except on components of periods $p\mid n$, where it equals $p/(1-\mu^{n/p})$ with $\mu$ the cycle multiplier. Its $L^q(dc)$ norm is $O_q(n)$ by [the common derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together) in inverse multiplier coordinates and disjointness of the components. Indeed the disk integrals of $|1-v^k|^{-q}$ are bounded uniformly in $k\ge1$ by subharmonicity, taking circular means first. This proves (4), since $r_n/(1-D r_n x)=O(1/D)$ away from zero. The rational continuation is essential, as the radius of the series can go to zero.

## 3. Moving the target a fixed distance

Put
$$
      R_n(c,z)=\prod_{F(y)=y}(w_y-z),\qquad
      J_n(z)=\sum_{R_n(c,z)=0}|c|^2 .
$$
Count all parameter roots with multiplicity. The product is a polynomial by the resultant. As a polynomial in $c$ it is monic of degree $nD/2$, since $R_n(c,0)=X_n^n$ and all periodic moduli are asymptotic to $\sqrt{|c|}$ at infinity. For each bounded set of scaled targets $z=r_n x$, all roots lie in a common parameter disk $B$. Indeed on a bounded orbit and for large $|c|$, each modulus lies between $\sqrt{|c|-2\sqrt{|c|}}$ and $2\sqrt{|c|}$. Take $B$ large enough to contain $M$ as well.

Let $\overline J_n(r)$ denote the circular mean at radius $r$. With $b_s=\int_M h_s\,dm$,
$$
      \boxed{\displaystyle
           K_n(x)=\frac{J_n(r_n x)-\overline J_n(r_n)}{D}
                         \ \longrightarrow\ 2 b_s\log|x| .}          \tag{5}
$$
This holds locally in $W^{1,q}$ away from zero for $1\le q<2$, and in every finite angular $L^q$ on each target circle, uniformly for radii in compact subintervals of $(0,\infty)$. In particular the coefficient at $s=0$ is exactly $a$. At opposite values of $s$ the coefficients add to $2a$.

Indeed the disk mean formula for $\log|c-u|$ for $u\in B$ gives
$$
        K_n(x)=2\int_B \frac1D\sum_y
          \left(\log |x-w_y/r_n|-\log^+|w_y/r_n|\right)dm(c).         \tag{6}
$$
Use Jensen in $x$ for the subtracted term. The integrand as a function of $u=w_y/r_n$ is continuous on the sphere into each of the indicated spaces, taking value zero at infinity and $\log|x|$ at zero. For the Sobolev norm use the same translation argument as in §2. For circles use the bound $O(\epsilon)$ on the fraction of any such circle lying within $\epsilon$ of any point, uniformly over the stated radii. This gives uniform integrability of every fixed finite log power near a singularity. Now (3) and dominated convergence prove (5), with uniformity by joint continuity in the circle radius and $u$.

There are two consequences for phases. The functions $K_n$ are continuous subharmonic by (6) or analytic motion of the root multiset. Therefore
$$
        \limsup_{n\to\infty}
           \sup_{x\in E}\left(K_n(x)-2b_s\log|x|\right)\le 0
$$
on any compact $E$ avoiding zero, by taking disk means inside a slightly larger compact set and applying (5). Also the **maximum** on each circle converges to the stated limit since the mean does. In particular with $J_n^*(r)=\max_{|x|=r}J_n(x)$,
$$
             \frac{J_n^*(e)-J_n^*(1)}{2^n}\ \longrightarrow\ a .        \tag{7}
$$
The lower estimate at an individual phase does not follow from these norm bounds. The distinction matters because a logarithm can have a narrow negative peak.

## 4. A window of width $\sqrt n$

There is also a differentiable limiting profile
$$
  \frac{\overline J_n(e^{s\sqrt n})-\overline J_n(1)}{D\sqrt n}
   \ \longrightarrow\
         2\int_M\mathbf E\left[(s-\sigma(c)Z)_+-(-\sigma(c)Z)_+\right]dm(c).
                                                                    \tag{8}
$$
Convergence is locally uniform together with first derivatives. Indeed differentiation of the circular mean in (6) for the unscaled variable gives for the derivative of the left side
$$
              2\int_B\frac1D\#\{y:|w_y|<e^{s\sqrt n}\}\,dm(c).
$$
Take the same large parameter disk for any fixed bounded range of $s$. Equality in the threshold has parameter area zero, since the multipliers vary on every local branch off the discriminant by the monicity of the resultant in $c$. Hence the formula with a strict inequality gives a continuous derivative. The derivatives converge by (3) to $2 b_s$, uniformly on compact intervals by monotonicity and continuity of the limit. The values at zero vanish, proving (8).

The odd part of the right side is exactly $as$. This symmetry recovers the same scalar as (5). Determining that linear term by a separate computation of the polynomial root statistic would evaluate the area. The Gaussian law does not by itself supply that computation.
