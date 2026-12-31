# A single multiplier target at a single iterate

31 December 2026. Informal proof. This strengthens [ThreeTargets](ThreeTargets.md). The main input is a [linear bound on the signed reciprocal trace](ProjectedTrace.md). It removes both nuisance coefficients in ThreeTargets (9). The two-target formula needs no cancellations imposed on the targets. The first derivative formula needs no extra power of the spatial derivative. Both work without averaging in the iterate.

For $f_c(z)=z^2+c$ let $H_p$ be the period-$p$ attracting locus, $H[n]=\bigcup_{p\mid n}H_p$, $a_p=m(H_p)$ and $d_n=\sum_{p\mid n}a_p$, with $dm=dA/\pi$. Then $d_{n!}\to a=m(M)$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). We write $B$ for a fixed large parameter disk centered at zero containing the chart images used below. All $L^s$ norms are on $B$.

Use the polynomial $P_n(c,\eta)$ of [ThreeTargets §1](ThreeTargets.md#1-the-polynomial-ratio), formed from the monic squarefree part in $c$ of
$$
          \operatorname{Res}_y\big(f_c^n(y)-y,(f_c^n)'(y)-\eta\big).
$$
Form it over the target function field **before** specializing, retaining any collisions on specialization. Let $x(\eta)$ be its roots and $E_n(\eta)=\sum_x|x(\eta)|^2$. For each $0<|\eta|<1$,
$$
 \boxed{\displaystyle
  \left\|\eta\partial_\eta\log P_n(\cdot,\eta)-
                        \mathbf1_{H[n]}\right\|_s\longrightarrow0
                          \qquad(1\le s<2),}                       \tag{1}
$$
$$
 \boxed{\displaystyle
  \sum_x\bar x\,\eta x'(\eta)=d_n+o(1),\qquad
  E_n(\eta)-E_n(\xi)=2\log|\eta/\xi|\,d_n+o(1)}                     \tag{2}
$$
for $0<|\xi|<1$ as well. In particular $E_{n!}(2/3)-E_{n!}(1/3)\to 2a\log 2$. Everything is uniform on compact subsets of the punctured disk. We prove a uniform version of (1) even for $0<|\eta|\le\rho_0$ with some $\rho_0>1$, with an explicit change of the indicator near zero.

## 1. Two estimates for signed powers

Fix $1<\rho_0<\rho$ strictly within the [common chart disk](PeriodTrace.md#2-all-the-weak-multipliers-together). In sums over cycles $C$ of exact period $p$ count each cycle once and put $\mu_C=(f_c^p)'(x)$ for $x\in C$. Write
$$
        S_{p,j}=\sum_{C:p,\ |\mu_C|\ge\rho}\mu_C^{-j},\qquad
        I_p=\sum_{C:p,\ |\mu_C|\ge\rho}|\mu_C|^{-3}.
$$
For $1\le s<2$ we will show
$$
        \boxed{\displaystyle
           \|S_{p,1}\|_s+\|S_{p,2}\|_s\to0.}                       \tag{3}
$$
The signs are important. We have $\|I_p\|_s\to0$ already from [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss), including its $L^s$ extension. Hence $\|S_{p,j}\|_s\le\rho^{3-j}\|I_p\|_s$ for $j\ge3$.

First set
$$
        R_n=\frac1n\sum_{f_c^n(x)=x,\ |\lambda_x|>1}\lambda_x^{-1},
                             \qquad\lambda_x=(f_c^n)'(x).
$$
Then $R_n\to0$ in every finite $L^s$. Indeed [ProjectedTrace (1)](ProjectedTrace.md) bounds $|R_n|$ uniformly off a null set. At almost every parameter the critical point escapes or is attracted. There the sum over all depths of the inverse squared moduli of repelling fixed point multipliers is finite by [OrbitOrders (11)](OrbitOrders.md#4-the-pointwise-logarithm-from-escaping-disks). In particular the minimum repeller modulus tends to infinity, so we may replace $\lambda_x^{-1}$ by $(\lambda_x-1)^{-1}$ at a cost tending to zero. By the index identity the new sum divided by $n$ is zero at escape and at a finite attractor of period $p$ is zero unless $p\mid n$, when it equals
$$
                           \frac1{K(1-\mu^K)},\qquad K=n/p
$$
with $\mu$ the attracting multiplier. It tends to zero. Apply dominated convergence.

### Weak cycles

We give details on summing errors across periods. For $1\le s<u<2$ suppose a finite collection of terms $h_C(c)$, one per cycle occurring in the sum, is supported on $|\mu_C|<\rho$. Then
$$
        \left\|\sum_C |h_C|\right\|_s
             \le C_{s,u}\left(\int_B\sum_C|h_C|^u\,dm\right)^{1/u}.
                                                                    \tag{4}
$$
Indeed the number of cycles in that collar over **all periods** belongs to every finite $L^q$ by [Periods (10)](Periods.md#5-all-finite-means) with the disk indicator. Use Hölder first on the cycle list and then over $B$. For a term that only depends on $p$ and $\mu_C$, its $u$th power summed over the period and integrated is bounded by
$$
             C a_p\int_{|v|<\rho}|h_p(v)|^u\,dm(v)                  \tag{5}
$$
by [PeriodTrace (5)](PeriodTrace.md#2-all-the-weak-multipliers-together).

For $p\mid n$, put $K=n/p$ throughout. If $h_p(v)=K^{-1}v^{-jK}$ on $1<|v|<\rho$, $j\ge1$, and zero otherwise, the integrals on the right without $C a_p$ are $O(K^{-u})$. The same estimate holds for $h_p(v)=K^{-1}(v^K-1)^{-1}$ on $|v|<\rho$. Indeed on $|v|^K\le1/2$ or $|v|^K\ge2$ the denominator is harmless. In the middle put $z=v^K$, giving weight $K^{-1}|z|^{2/K-2}$ and an integrable pole of order $u<2$. Thus the corresponding sums over $p\mid n$ are $o(1)$ in $L^s$ by (4) and $\sum_{p\mid n}a_p/K^u\to0$ by dominated convergence over $p$.

### Removing the first two powers

On $|\mu_C|\ge\rho$ the difference between the index fraction $(\mu_C^K-1)^{-1}$ and the first two terms $\mu_C^{-K}+\mu_C^{-2K}$ costs at most $C_\rho|\mu_C|^{-3K}$. The summed error in $L^s$, even without a factor $1/K$, is bounded by
$$
              C_\rho\sum_{K\mid n}\rho^{3-3K}\|I_{n/K}\|_s=o(1)
$$
by dominated convergence over $K$. Divide the fixed point index identity by $n$ and group points into cycles. We have just proved, with errors in $L^s$,
$$
 \begin{aligned}
      0&=\sum_{p\mid n}\frac1K(S_{p,K}+S_{p,2K})+o(1),\\
      R_n&=\sum_{p\mid n}\frac1K S_{p,K}+o(1).
 \end{aligned}
$$
Subtract. In the resulting sum with $2K$, the terms with $K\ge2$ vanish together in the limit by the same argument with bound $\rho^{3-2K}\|I_{n/K}\|_s$. This proves $\|S_{n,2}\|_s\to0$. Now in the second line remove the $K\ge3$ terms by $\rho^{3-K}\|I_{n/K}\|_s$ and the $K=2$ term when present by the result for the second power. This proves (3).

One immediate consequence strengthens [PeriodTrace (1)](PeriodTrace.md). For the sum over **exact** period $p$,
$$
      \boxed{\displaystyle
       \sup_{|w|\le\rho_0}
               \left\|\sum_{C:p}\frac1{\mu_C-w}\right\|_s\to0 .}   \tag{6}
$$
For the weak part apply (4)–(5) using a uniform bound on the integral of $|v-w|^{-u}$. For the strong part expand through degree one in $w$ and use (3) and $\|I_p\|_s\to0$. In particular $B_{p,2}\to0$ by [LinearPhase (5)](LinearPhase.md#2-from-a-cycle-trace-to-a-taylor-coefficient). This is cancellation within an individual period. It does not by itself give a rate summable over a doubling interval, as needed in [DoublingCorrection (3)](DoublingCorrection.md).

## 2. The target may even vary with the iterate

For $0<|\eta|\le\rho_0$, define $D_n(\eta)$ to consist of parameters in $H[n]$ whose attracting multiplier satisfies $|\mu|^K<|\eta|$. We claim
$$
 \boxed{\displaystyle
   \sup_{0<|\eta|\le\rho_0}
       \|\eta\partial_\eta\log P_n(\cdot,\eta)
                     -\mathbf1_{D_n(\eta)}\|_s\longrightarrow0 .}   \tag{7}
$$
In fact by [ThreeTargets (3)](ThreeTargets.md#1-the-polynomial-ratio), continued as a polynomial identity, the logarithmic derivative equals
$$
             \sum_{p\mid n}\sum_{C:p}\frac{\eta}{\eta-\mu_C^K}.    \tag{8}
$$
On the strong part $|\mu_C|\ge\rho$ expand as
$$
            -\eta\mu_C^{-K}-\eta^2\mu_C^{-2K}
                             +O_{\rho,\rho_0}(|\mu_C|^{-3K}).
$$
The sum is $o(1)$ in $L^s$ uniformly. Indeed for $K=1,2$ use (3) and the inverse cubic bound. For $K\ge3$ use the summable geometric majorants from §1 without $1/K$.

For the weak part set $z=v^K/\eta$. The difference between $1/(1-z)$ and $\mathbf1_{|z|<1}$ is $O(|z|)$ at zero and $O(|z|^{-1})$ at infinity. The integral of the $u$th power of this difference over $|v|<\rho$ is $O(1/K)$ uniformly. To see this put
$$
             dm(v)\ \leadsto\ \frac{|\eta|^{2/K}}{K}
                               |z|^{2/K-2}dm(z) .
$$
Here the formula is for functions of $z$, with all inverse sheets counted. For $K\ge2$ integrate over the whole $z$-plane. At infinity $2/K-u<0$ with uniform slack, and the singularity at one is integrable since $u<2$. For $K=1$ use directly the uniform integrability of $|\eta/(\eta-v)|^u$ on $|v|<\rho$. When $|\eta|>1$ the subtracted indicator also includes repellers with $1<|v|<\rho_0^{1/K}$, an annulus of area $O(1/K)$. Equations (4)–(5) and $\sum_{p\mid n}a_p/K\to0$ prove (7).

On compact subsets of $0<|\eta|\le\rho_0$, the difference of the two indicators in (1) and (7) has support of measure $O(\sum_{p\mid n}a_p/K)$ by (5), proving (1). On the other hand with $\eta=t^n$, $0<|t|<1$, the selected portion in each period is exactly $|\mu|<|t|^p$. This describes the transition all the way down to exponentially small multipliers.

## 3. Root sums

For $0<|\eta|<1$ the roots are simple. On $0<|\eta|\le\rho_0$ use the analytic chart labels with multiplicities even at collisions, as in [ThreeTargets §5](ThreeTargets.md#5-two-real-targets-by-a-doubling-cancellation). By monicity and partial fractions
$$
         \eta\partial_\eta\log P_n(c,\eta)
                =-\sum_x\frac{\eta x'(\eta)}{c-x(\eta)}.
$$
Integrating over $B$ proves the first formula of (2), since $\int_B (c-x)^{-1}\,dm(c)=-\bar x$. For a moving target in (7) the right side of that formula becomes $m(D_n(\eta))+o(1)$ uniformly. More generally for any compactly supported $C^1$ function $h$ in the interior of $B$,
$$
   \sum_x \eta x'(\eta) h(x)
            =\int_{D_n(\eta)}\partial_{\bar c} h(c)\,dm(c)+o(1)
$$
by distributional differentiation. The error is uniform over $h$ with bounded first derivatives. Taking the real differential of $E_n$ now gives
$$
       dE_n=2\Re\left(\sum_x\bar x\,\eta x'(\eta)
                                    \frac{d\eta}{\eta}\right).
$$
Integrate on a fixed compact annulus along radial segments and circular arcs to obtain the second formula of (2).

At the target in [OneMultiplier](OneMultiplier.md) this gives an especially short expression using just the squarefree resultant,
$$
    a=-\lim_{j\to\infty}\sum_{P_{j!}(x,\eta)=0}
           \bar x\,\frac{\eta\,(\partial_\eta P_{j!})(x,\eta)}
                         {(\partial_c P_{j!})(x,\eta)},
                  \qquad \eta=2^{-96}.                            \tag{9}
$$
The derivatives here are ordinary polynomial derivatives, and no labels are used. This can be just as well evaluated at $\eta=1/2$. The right side of (9) is a limit of algebraic numbers.

## 4. Why the exact index identity does not evaluate the limit

At $\eta=1$, counting the chart labels as in §3, weighting each contribution by $1/K$ makes the sum in (8) identically zero by the fixed point index identity. The same proof as for (7) with these weights gives as its main term the function taking value $1/K$ on each $H_p$ with $p\mid n$, and zero elsewhere. But the mass of that function is $\sum_{p\mid n}a_p/K\to0$. The exact relation therefore evaluates a weighted expression in which the signal from each fixed period disappears. Removing the weights in (9) is essential.

In particular taking the difference of two unweighted expressions at different targets just cancels the common area contribution. The signed trace bound and the resulting single-iterate limits establish convergence. A finite evaluation of (9) still needs independent information.

## 5. Relative error and the whole radial transition

For $1\le s<2$ even the following relative version of (7) holds,
$$
 \sup_{0<|\eta|\le1}|\eta|^{-2/(sn)}
       \|\eta\partial_\eta\log P_n(\cdot,\eta)
                     -\mathbf1_{D_n(\eta)}\|_s\longrightarrow0.     \tag{10}
$$
The main component alone gives $m(D_n(\eta))\ge|\eta|^{2/n}/4$ from $g(v)=v/2-v^2/4$. To see (10) it suffices to treat $|\eta|\le1/2$. Strong repellers contribute $|\eta|o(1)$ in $L^s$ from the expansion in §2. For weak repellers use (4)–(5) with $2|\eta||v|^{-K}$, giving the same conclusion. There is only one attracting term, so use $s$ directly. For $K\ge3$ its integrated error to power $s$ on the multiplier disk is $O_s(|\eta|^{2/K}/K)$, by the change of variables in §2 since $s-2/K\ge1/3$. For $K=1$ the bound is $O_s(|\eta|^s)$ by integrating the simple pole and adding the inner disk. For $K=2$ the same change of variables gives $O_s(|\eta|)$, with an extra factor $\log(e/|\eta|)$ if $s=1$. All are bounded by $C_s|\eta|^{2/n}/K$ for $n\ge3$. Apply (5) and sum $a_p/K$.

For the scalar a stronger estimate comes directly from chart expansions. Put $r=|\eta|^{2/n}$ and $g_b(v)=b+\sum_{j\ge1}u_{b,j}v^j$. Uniformly for $0<|\eta|\le1$,
$$
 \begin{aligned}
  E_n(\eta)-E_n(0)
      &= n\sum_{p\mid n}\frac1p\sum_{b:p}\sum_{j\ge1}
                           |u_{b,j}|^2 r^{pj}+|\eta|o(1),\\
  \sum_x\bar x\,\eta x'(\eta)
      &=\sum_{p\mid n}\sum_{b:p}\sum_{j\ge1}
                          j|u_{b,j}|^2 r^{pj}+|\eta|o(1).          \tag{11}
 \end{aligned}
$$
At zero $E_n(0)$ uses specialization multiplicities, so each center of period $p$ is counted $K=n/p$ times.

Indeed use the exact expansion in [ThreeTargets §3](ThreeTargets.md#3-what-survives-without-filtering-the-targets), leaving the diagonal as it stands. Every off-diagonal pair of indices $j,k$ has $j+k\ge K$, hence contributes a factor $|\eta|^{(j+k)/K}\le|\eta|$. Applying $\eta\partial_\eta$ only multiplies the pair by $j/K$. For positive $j,k$ the summed errors are bounded by $C|\eta|\sum_{p\mid n}a_p/K$. For the center terms of order $qK\ge3$ use exactly the bound giving ThreeTargets (10), with the factor $|\eta|$ retained. For $qK\le2$ use $B_{p,2}\to0$ and $B_{p,1}\to0$, both by (3) and LinearPhase (5). This proves (11).

Consequently on $0\le r\le1$ the continuous functions
$$
            r\longmapsto\frac{E_n(r^{n/2})-E_n(0)}n
$$
converge along factorial $n$ in $C^1$ to
$$
              A(r)=\sum_{p\ge1}\frac1p\sum_{b:p}\sum_{j\ge1}
                                    |u_{b,j}|^2 r^{pj}.
$$
For the differentiated estimate divide the second line of (11) by $r$ along this real radius, using conjugation symmetry and $r^{n/2-1}\le1$ for $n\ge2$. Each function extends with one continuous derivative at zero by its chart expansion. For the limiting diagonal use the summable bound $\sum_p a_p$. In this form $A'(1)=a$ and $r A'(r)$ is exactly the power series of [CenterResidues (2)](CenterResidues.md#the-recurrence). The finite transition recovers that entire series, including its endpoint derivative, but an independent evaluation at one is still missing.
