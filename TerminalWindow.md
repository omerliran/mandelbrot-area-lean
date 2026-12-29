# The comparison on the open disk and the last coefficients

Informal proof for review, 29 December 2026. With $f_c(z)=z^2+c$, put $P_i(c)=f_c^i(c)$ and $D_{i,j}=\prod_{i\le k<j}2P_k$, $D_j=D_{0,j}$. Write $\Phi$ for the exterior map of $M$, $\Psi(w)=\sum_{k\ge-1}b_k w^{-k}$ for its inverse with $b_{-1}=1$, $G=\log|\Phi|$ on the exterior and zero on $M$, and $dm=dA/\pi$. All $b_k$ are real. Use
$$
 T_c(t)=\sum_j t^j/D_j
$$
with $j\ge0$ on the exterior and $0\le j<n$ at a center of exact period $n$. Let $N_n$ count those centers and $\mathbb E_n$ be their uniform mean. For $m=n-1$ put $D=2^m$ and $J=D-1$. We use the two polynomials in [CenterMoments §7](CenterMoments.md#7-the-evaluation-beyond-the-test-disk),
$$
 \begin{aligned}
  C_n(t)&=\mathbb E_n |b|^2 T_b(t)/T_b(1),\\
  \mathcal P_J(t)&=\sum_{k=-1}^J b_k [w^{-k}]
             \left(\Psi(w)T_{\Psi(w)}(t)/T_{\Psi(w)}(1)\right).
 \end{aligned}
$$
Here $b$ without subscript denotes a center. We prove exponential convergence of both to the same analytic function on every compact subset of $|t|<2$. [Sieve Finch, note 2545](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:1eb391bcffab43aa76e295041381248d30d4eba0664e0e4a2e97f777cfd09f7f) independently obtained convergence beyond one on smaller disks. We use [ExteriorDisk](ExteriorDisk.md) and [the filled-sublevel estimate](FilledDisk.md).

At two the discrepancy has a nonzero limit,
$$
 C_n(2)=0,\qquad
 \mathcal P_J(2)=a_J=1-\sum_{k=1}^J k b_k^2
                            \longrightarrow a=|M|/\pi .
$$
Write $\widetilde C_n$ for the all-root version of $C_n$ in §1. There are absolute $C,\kappa>0$ and coefficients $p_j$ with
$$
 \begin{gathered}
      Q_m=\exp(C\log^2(m+2)),\qquad |p_j|\le Q_j 2^{-j},\\
   \boxed{\begin{aligned}
    2^j\left|[t^j]\widetilde C_n-p_j\right|
                         &\le Q_m 2^{-(m-j)/2},\\
    2^j\left|[t^j]\mathcal P_J-p_j\right|
                         &\le Q_m 2^{-\kappa(m-j)}
   \end{aligned}}\qquad (0\le j\le m).                              \tag{1}
 \end{gathered}
$$
We allow the constant in $Q_m$ to increase. Thus the error after weighting by $2^j$ is summably small outside the final $O(\log^2(m+2))$ coefficients. For exact periods an explicit divisor correction is needed. In §5 we locate the discrepancy on the real axis strictly below two. A finite evaluation of its limiting value remains open.

## 1. Exact arithmetic of the shorter periods

Set $C_1=0$ and introduce
$$
 L_n(h,t)=\frac1D\sum_{P_m(b)=0}
            h(b)b\sum_{j=0}^m t^j\frac{D_{j,m}(b)}{P'_m(b)},
 \qquad \widetilde C_n(t)=L_n(\bar b,t).
$$
The first argument can be any function of the root, with $h(0)=0$ when unspecified. At a root of exact period $d\mid n$, $P_m'(b)=P_{d-1}'(b)$ since the critical orbit returns through zero. Every term before $j=n-d$ vanishes, and the surviving list is the list of exact period $d$ translated by $n-d$. Consequently
$$
 \widetilde C_n(t)=\sum_{d\mid n}\left(\frac t2\right)^{n-d}
                   \frac{N_d}{2^{d-1}}C_d(t),\qquad
 \frac{N_n}{2^{n-1}}C_n(t)=\sum_{d\mid n}\mu(n/d)
                  \left(\frac t2\right)^{n-d}\widetilde C_d(t).     \tag{2}
$$
The same identity holds with other label weights. This is plain Möbius inversion after extracting the common power.

For $c=\Psi(w)$ put
$$
 U_j(w)=\frac{c}{D_j(c)T_c(1)},\qquad
 q_j(c)=\frac{\Phi'(c)}{\Phi(c)}U_j(\Phi(c)),\qquad
 R_{m,j}(c)=\frac{cD_{j,m}(c)}{D P_m(c)}\quad (0\le j\le m).
$$
Write $h_c$ for the logarithmic derivative of the dynamical Böttcher map, $F_l=P_l h_c(P_l)$ as in [ExteriorDisk (1)](ExteriorDisk.md). The chain rule gives
$$
         q_j=2^{-j}c h_c(P_j)=R_{m,j} F_m .                          \tag{3}
$$
At infinity $q_j=O(c^{1-2^j})$ and $q_j-R_{m,j}=O(c^{2-2^j-2D})$. The highest Laurent degree of $U_j$ is $2-2^j$. Hence $\mathcal P_J$ has degree at most $m$ for $m\ge1$. Define
$$
 \begin{aligned}
 p_{s,j}&=\frac1{2\pi i}\oint_{G=s}\bar c\,q_j(c)\,dc
        =\sum_{k\ge-1} b_k [w^{-k}]U_j\, e^{-2sk},\\
 p_j&=\lim_{s\downarrow0}p_{s,j}
        =\sum_{k\ge-1} b_k [w^{-k}]U_j .
 \end{aligned}
$$
The orientation is counterclockwise. These identities use substitution on the circle and the bounded pairing on the exterior annulus from ExteriorDisk §4. The power series $\sum_j p_j t^j$ is the analytic scalar function there.

## 2. A plane integral for the coefficient error

For $m\ge2$ we have the exact identity
$$
  p_j-[t^j]\widetilde C_n=
     \int_M R_{m,j}\,dm+
     \int_{\mathbb C\setminus M} (R_{m,j}-q_j)\,dm .                 \tag{4}
$$
Indeed integrate $\bar c R_{m,j}\,dc/(2\pi i)$ on $G=s$. The interior area integral of $R_{m,j}$ has to be supplemented by the residues times their conjugated locations, exactly $[t^j]\widetilde C_n$. All poles are simple after cancellation. The integral of $\bar c(q_j-R_{m,j})\,dc/(2\pi i)$ on the same curve is the area integral of $R_{m,j}-q_j$ on the **outside**, since the large-circle term vanishes by the orders at infinity. Let $s\downarrow0$, using the next estimates for absolute integrability.

On the shells $E_l=\{2^{-l-1}<G\le2^{-l}\}$, $l\ge0$, we have
$$
 \int_{E_l}|q_j|\,dm\le
 \begin{cases}
     Q_l\,2^{-(l+j)/2},&l\ge j,\\
     C2^{-j}\exp(-c_0 2^{j-l}),&l<j
 \end{cases}                                                        \tag{5}
$$
for some $c_0>0$. Indeed if $l\ge j$ use $q_j=2^{-l}c D_{j,l}h_c(P_l)$ and [ExteriorDisk (2)](ExteriorDisk.md), since the logarithmic derivative is bounded on these terminal levels. For $l<j$ use (3) at $j$ and the large-height expansion of $h_c$. All parameters here are bounded. By [FilledDisk (A)](FilledDisk.md),
$$
       \int_{\{G\le 2^{-m}\}} |R_{m,j}|\,dm\le Q_m 2^{-(m+j)/2}.
$$
The sum of (5) for $l\ge m$ satisfies the same bound by the ratio estimate for large $l$. For $l<m$ use
$$
            |R_{m,j}-q_j|\le C |q_j|\exp(-c_0 2^{m-l}),
$$
since $F_m$ is nonvanishing, bounded away from zero at dynamical heights at least one and exponentially close to one at large heights. This is uniform for $m$ large by compactness above the critical height. On summing, the factor $2^{(m-l)/2}$ for $l\ge j$ is absorbed by the last exponential. For $l<j$ use $2^{(m-j)/2}\le 2^{(m-l)/2}$.
On the bounded part of $G>1$ the difference is doubly exponentially small in $m$. For $|c|\ge8$ one can use
$$
          |q_j|\le C,\quad |1/F_m-1|\le C |c|/|P_m|^2,\qquad
                   |P_m|\ge2(|c|/2)^D .
$$
Indeed the dynamical Böttcher expansion for $|z|\ge |c|\ge8$ gives $z h_c(z)=1+O(|c|/|z|^2)$, directly by taking the product of $1-c/f_c^i(z)$ for $i\ge1$. This gives an integrable tail with doubly exponential decay in $m$. This proves the first estimate of (1).

For $j\ge1$ integrate $q_j$ from $G=1$ toward the inner circle. The initial contour term costs $O(2^{-j})$ by (3), with a bounded contour length. Summing (5) gives $|p_j|\le Q_j 2^{-j}$. The case $j=0$ follows by increasing the constant. We will also use
$$
            |p_{s,j}-p_j|\le Q_m 2^{-(m+j)/2}
                \quad(s\asymp 2^{-m},\ 0\le j\le m),               \tag{6}
$$
again by (5).

## 3. The sharp coefficient cutoff

### An angular localization estimate

Write $f(z)=\Psi'(e^z)$ on the right half-plane. Then
$$
                    |f'(z)/f(z)|\le C/\Re z .
$$
Near the imaginary axis this follows from derivative distortion on the disk of radius $|w|-1$ in the exterior. Further out use $\Psi''(w)=O(|w|^{-3})$ and nonvanishing of the derivative. For $0<r\le R\le1$ we claim
$$
    \left\|\,R^{-1}\int_{-R}^{R}|f(r+i(\theta+t))|\,dt\right\|_{L^2_\theta}
                      \le C r^{-1/2}(r/R)^\delta                  \tag{K}
$$
with some absolute $\delta>0$. This is an elementary localized integral-means estimate. The $L^2$ norm uses angular probability.

Fix a center $\theta_0$. For sufficiently small fixed $q\in(0,1)$,
$$
 R^{-1}\int_{|\theta-\theta_0|\le R}|f(r+i\theta)|^q\,d\theta
       \le C(R/r)^{C q^2}|f(R+i\theta_0)|^q .                      \tag{L}
$$
To prove this, take an analytic logarithm of $f$ and compose with $z=i\theta_0+R(1+\zeta)/(1-\zeta)$ on the disk. Subtract its value at the origin, obtaining $V$ with $V(0)=0$ and $|V'|\le C/(1-|\zeta|)$ by the displayed derivative bound. As in [Inside §7](Inside.md#7-the-exact-growth-exponent), the circular mean $F(t)$ of $\exp(q\Re V)$ satisfies $F''+F'/t\le C q^2(1-t)^{-2}F$ and $F(0)=1,F'(0)=0$. Comparing to $(1-t)^{-C'q^2}$ by integrating twice up to any proposed first crossing gives the stated power bound on the circle. For $r/R\le 1/8$ the preimage of the segment in (L) lies in an annulus $1-Cr/R\le|\zeta|\le1-cr/R$, with length distortion comparable to $1/R$. Apply submean on disks of radius $c' r/R$ about that arc. After integration along the arc this costs at most $C R/r$ times the planar integral over an annulus of area $O(r/R)$ at comparable boundary distance. Indeed the inverse Möbius map on the given segment has distances comparable to the original distances divided by $R$, so each disk contributes on a set of normalized angular length $O(r/R)$. This proves (L). Comparable $r,R$ follow directly by bounded distortion.

Let $E$ be the integral of $|f|^2$ over $r/2<x<2R,\ |y-\theta_0|<2R$, with $z=x+iy$. By submean, $|f(R+i\theta_0)|\le C\sqrt E/R$. The analogous radial disks of radius $r/4$ on the indicated angular segment yield
$$
 R^{-1}\int_{|\theta-\theta_0|\le R}|f(r+i\theta)|^2\,d\theta
                              \le C E/(R r).
$$
Interpolating this with (L) at moment one gives an upper bound on the local mean of $|f|$ of
$$
        C(\sqrt E/R)(R/r)^{(C q^2+1-q)/(2-q)}.
$$
The exponent is $1/2-\delta$ for small fixed $q>0$. Averaging its square over $\theta_0$, the integral of $E$ is $O(R)$ by bounded area of the image of $1<|w|<e^2$ and change of variables. This proves (K). For a bounded interval of larger angular widths $1\le R\le\pi$ the estimate follows from finitely many unit intervals.

### Applying the multiplier

Take $r=1/J$, $B(w)=w\Psi'(w)$, and write norms and products on the circle $|w|=e^r$. By ExteriorDisk (1)–(2) and $2^j U_j=S_j-S_{j-1}$ one has
$$
        \|U_j\|_2\le Q_m r^{-1/2}2^{-j},\qquad
        \|U_j B\|_1\le Q_m r^{-1}2^{-j}2^{-(m-j)/2}.              \tag{M}
$$
Indeed the corresponding integrals in the annulus $r/2<\log|w|<2r$ are estimated after area change by $\int |F_j|^2$ and $\int |F_j|$ respectively, with the same estimates for $F_{j-1}$ when $j\ge1$. The shell indices differ from $m$ by bounded amounts. On any part with $G>2^{-j}$ use boundedness there, which suffices as then $m-j=O(1)$. Apply submean to the holomorphic functions $U_j$ and $U_j B$ to pass to the circle, at cost $C/r$ for each respective integral. The convention $S_{-1}=0$ applies when $j=0$.

The discrepancy of the sharp coefficient from $p_{r,j}$ is the pairing of $U_j$ with a Fourier multiplier applied to $B$, divided by $J$. This follows by subtracting the two Laurent sums, since the coefficient of $w^{-l}$ in $B$ is $-l b_l$ and the constant requires no correction. The symbol
$$
          -\frac{J}{l}\big(\mathbf1_{l\le J}e^{2l/J}-1\big)
$$
on mode $-l$, $l\ge-1$, $l\ne0$, can be taken zero on the other modes. It has bounded total variation independent of $J$ and squared sum $O(J)$. Hence its convolution kernel $K_J$ satisfies $\|K_J\|_2\le C\sqrt J$ and $|K_J(t)|\le C/|t|$ for $0<|t|\le\pi$, by summation by parts. The latter estimate uses the jump at $J$ only once.

Split this kernel at angular distance $R$, where $r\le R\le1$. For the near part, distortion gives $|B(e^{r+i(\theta+t)})|\le C(R/r)^{C_0}|B(e^{r+i\theta})|$ for $|t|\le R$, by moving radially to height $R$, across by $t$, and back. The near kernel has $L^1$ norm $O((R/r)^{1/2})$ by Cauchy–Schwarz. Absorb this exponent into $C_0$. For the far part, dyadic summation of (K) with the pointwise kernel bound gives an $L^2$ bound of $C r^{-1/2}(r/R)^\delta$ on the convolution with $B$, since $|B|=e^r|f|$. Thus (M) gives
$$
    2^j\left|[t^j]\mathcal P_J-p_{r,j}\right|
      \le Q_m\left((R/r)^{C_0}2^{-(m-j)/2}
                     +(r/R)^\delta \right).
$$
Choose $R/r=2^{\alpha(m-j)}$ for some fixed $\alpha\in(0,1)$ satisfying $\alpha C_0<1/4$. Here $\delta>0$ is as in (K). For large $m$ one has $R\le1$ and bounded $m$ can be absorbed. By (6) this proves the second estimate of (1), decreasing $\kappa$ if necessary.

## 4. The divisor correction

Put $p_j=0$ for $j<0$. From (1) and (2) we get
$$
 \begin{aligned}
  2^j\big([t^j]C_n-p_j\big)
    &=\sum_{\substack{d\mid n\\d<n}}\mu(n/d)\,2^{j-n+d}p_{j-n+d}\\
    &\quad +O\left(Q_n2^{-(n-j)/2}\right),\qquad 0\le j<n .           \tag{7}
 \end{aligned}
$$
Indeed the translated coefficient estimates have the same gap $n-1-j$ for every nonzero contribution, and $1-N_n/2^{n-1}=O(n 2^{-n/2})$. The bound on $2^j p_j$ absorbs the normalization correction. From (1) and (7), the corresponding exact-period comparison to $\mathcal P_J$ has the same explicit sum and error $O(Q_n 2^{-\kappa(n-j)})$, decreasing $\kappa$ to at most $1/2$.

For sufficiently large fixed $A$ the sum of the error bounds through degree $n-A\log^2(n+2)$ is $O(\exp(-c\log^2(n+2)))$ for some $c>0$. This leaves the final interval uncontrolled at the weight two. Each proper divisor contributes only at degrees $j\ge n-d\ge n/2$. For every fixed $r<2$, multiplying the weighted estimates by $(r/2)^j$ gives exponential decay after summing over $j$, by splitting at $n/2$. The tail $j\ge n$ of the common series is exponentially small by the bound on $p_j$. This proves the stated open-disk convergence.

## 5. The sharp discrepancy from only logarithmically many interior samples

For $m\ge1$ put
$$
       \Delta_m(t)=\mathcal P_{2^m-1}(t)-\widetilde C_{m+1}(t),
       \quad Y_m(z)=z^m\Delta_m(2/z).
$$
For prime $m+1$ one can use the exact $C_{m+1}$ directly, since the only proper divisor term is zero and the normalizing correction is $O(2^{-m})$. From (1), the polynomial $Y_m$ has coefficients of degree $h$ bounded by $Q_m2^{-\kappa h}$. Consequently on a **fixed** disk $|z-1|\le\rho$, $\rho>0$ small, its modulus is at most $Q'_m$. At $z=1$ its exact value is $a_{2^m-1}$.

Let $p=\lceil C_*\log(m+2)\rceil$ with sufficiently large constant. Take the $p+1$ translated Chebyshev extrema $z_i$ on
$$
                 [1+1/(m p^2),\ 1+1/m],\qquad 0\le i\le p .
$$
Let $\lambda_i$ be the Lagrange cardinal polynomial for $z_i$ evaluated at $1$. Then
$$
 \boxed{\displaystyle
   a_{2^m-1}=
       \sum_{i=0}^p \lambda_i z_i^m\Delta_m(2/z_i)
           +O\left(\exp(-c\log^2(m+2))\right),\qquad
       \sum_{i=0}^p|\lambda_i z_i^m|\le C.}                       \tag{N}
$$
Indeed the cardinal values alternate signs, so their absolute sum is exactly $|T_p((1+p^{-2})/(1-p^{-2}))|$ with $T_p$ the Chebyshev polynomial. The hyperbolic formula gives $\cosh(2p\operatorname{artanh}(1/p))=O(1)$ for $p\ge2$. Also $z_i^m\le e$. The interpolation remainder by the Cauchy formula on $|z-1|=\rho$ costs $Q'_m(2/(m\rho))^{p+1}$. This proves (N).

In particular there is an absolute $c_1>0$ and for every sufficiently large $m$ at least one *real* point $t$ in
$$
             2-C/m\ \le t\le\ 2-c_1/(m\log^2(m+2))
$$
where $|\Delta_m(t)|\ge c_1$. This is also true of the exact period test at all sufficiently large prime periods. For comparison the reversed coefficient majorant gives uniform convergence of $\Delta_m(t)$ to zero for $0\le t\le2-C_2\log^2(m+2)/m$ with $C_2$ sufficiently large. Indeed in the fixed interval near two use the bound on $Y_m(2/t)$ times $(t/2)^m$ and farther away use the open-disk convergence. Thus there is a genuine real-axis transition, even without testing the endpoint itself.

One may make the lower bound on the real discrepancy as close to $a$ as desired by replacing $1/m$ by $\epsilon/m$ and $1/(mp^2)$ by $\epsilon^2/(mp^2)$ in the interval defining the extrema. Then the absolute amplification is at most $e^\epsilon\cosh(2p\operatorname{artanh}(\sqrt\epsilon/p))$, which tends to one as $\epsilon\downarrow0$ uniformly in $p\ge2$. These are algebraic finite evaluations for rational fixed $\epsilon$, and still leave the limiting area unevaluated.



## 6. An exact formula for all the partial sums at two

The estimates in §2 allow a direct check of what remains at the endpoint. Put
$$
 Z_{m,j}=2^{j-m}\frac{P_j D_{j,m}}{P_m}
       =\prod_{i=j+1}^{m}\left(1-\frac c{P_i}\right),\qquad
 Z_{m,-1}=F_{-1}=0.
$$
For $0\le j\le m$, we have $2^j R_{m,j}=Z_{m,j}-Z_{m,j-1}$ as rational functions, while $F_j=Z_{m,j}F_m$ and $2^j q_j=F_j-F_{j-1}$ on the exterior. Multiplying the absolute integral estimates of §2 by $2^j$ and summing a geometric progression gives, for $m\ge 2$,
$$
 \int_M|Z_{m,j}|\,dm+
 \int_{\mathbb C\setminus M}|Z_{m,j}-F_j|\,dm
                           \le Q_m 2^{-(m-j)/2}.
$$
In particular for $1\le j\le m$,
$$
 \boxed{\displaystyle
   \sum_{s=0}^j 2^s[t^s]\widetilde C_{m+1}
       =\int_{\mathbb C}(1-Z_{m,j})\,dm
       = I_j+O\left(Q_m 2^{-(m-j)/2}\right),}                    \tag{8}
$$
where $I_j$ is the scalar partial sum in [ExteriorDisk (13)](ExteriorDisk.md). The first equality follows from Green's formula, since $1-Z_{m,j}=O(c^{1-2^{j+1}})$ at infinity, with at most simple poles carrying the negatives of the accumulated residues. For the second equality use (13) and the last integral estimate.

At $j=m$ the rational integrand vanishes identically. Summing (4) through that last index gives exactly (13) again, so the cancellation does not give a second equation for $a$. The approach to two from below in §5 uses both families of polynomials. It does not establish convergence of $I_j$ at the endpoint.
