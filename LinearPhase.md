# Only the first multiplier coefficient survives

Informal proof for review, December 28, 2026. Let $f_c(z)=z^2+c$, $dm=dA/\pi$, $a=m(M)$ for the Mandelbrot set $M$, and $a_p$ the normalized area of all attracting components of period $p$. We have $\sum_p a_p=a$ by the [Lean proof of exceptional nullity](swarm/exceptional/ZeroExceptional.lean). The limits in this note are new paper arguments. They isolate the term still needing a finite evaluation.

For each component of exact period $p$ with center $b$ write its inverse multiplier
$$
        g_b(w)=b+\sum_{j\ge1}u_{b,j} w^j,\qquad s_b=|u_{b,1}|.
$$
Write $b:p$ to indicate summation over these centers. Put
$$
 B_{p,j}=-\sum_{b:p}\bar b\,u_{b,j},\quad
 J_p(w)=\sum_{b:p}|g_b(w)|^2,\quad \omega_N(x)=(1-x/N)_+ .
$$
Each $B_{p,j}$ is real by conjugation. For a sequence $X_p$ let
$$
     \mathscr L(X)=\lim_{N\to\infty}\frac1{\log N}
                            \sum_p\omega_N(p)X_p
$$
when this exists. The cutoff concerns the **period alone**.

## 1. The result

There is $S>1$ such that for $|w|\le S$
$$
 \boxed{\displaystyle
 \mathscr L\left(\sum_{j\ge1}B_{p,j} w^j\right)=a w.}              \tag{1}
$$
Convergence is uniform on that disk, so one can also differentiate on smaller disks, including at $1$. Thus all coefficients of order at least two cancel in the logarithmic average, even when their number grows with the cutoff. In particular
$$
     a=\mathscr L(B_{p,1})
      =\mathscr L\left(-\frac12\sum_{b:p}
          \frac{\bar b}{D_{p-1}(b) P_{p-1}'(b)}\right)              \tag{2}
$$
where $P_j(c)=f_c^j(c)$ and $D_j(c)=(f_c^j)'(c)$ with the **spatial** derivative. The last identity uses the [derivative at a center](CenterResidues.md).

We can also use two lists of polynomial roots without matching them. The formula is
$$
 \boxed{\displaystyle
       \lim_{N\to\infty}
       \frac{\sum_{p<N}(1-p/N)(J_p(-1)-J_p(1))}{4\log N}=a .}     \tag{3}
$$
These are the sums of squared moduli of roots of the same period multiplier polynomial at $-1$ and $1$, counted with multiplicity. The two values describe the period-doubling contacts and the roots of the period-$p$ components, respectively.

Here is the stronger angular assertion. Put
$$
 F_N(\theta)=\sum_{n\ge1}\omega_N(n)\frac{\cos(n\theta)}n
                                            \sum_{p\mid n} p a_p .
$$
Then uniformly in $\theta$,
$$
 \left|\sum_p\omega_N(p) B_{p,1}\cos(p\theta)-F_N(\theta)\right|
   +\sum_{j\ge2} S^j j
        \left|\sum_p\omega_N(p) B_{p,j}\cos(p\theta)\right|
      =o(\log N).                                                  \tag{4}
$$
In fact the supremum over $\theta$ can be taken in each absolute value separately. It follows that inserting $\cos(p\theta)$ on the left of (1) replaces $a$ on the right by $\sum_{p:e^{ip\theta}=1}a_p$. This is pointwise in $\theta$ for the limiting formula. Indeed $F_N/\log N$ tends to that sum by the harmonic series at each period and dominated convergence using $\sum a_p<\infty$.

The earlier [orbit phase estimate](OrbitPhase.md) controls a sum with index $n=pj$ and the angle on $n$. Extracting $j=1$ requires two additional ingredients. [Higher order transfer determinants](OrbitOrders.md) give a family of cancellations, one for each fixed reciprocal power. [Packing across periods](CyclePacking.md) simultaneously controls the unbounded tail. Neither separate convergence for each order nor exponential decay at a fixed period would by itself justify the extraction.

## 2. From a cycle trace to a Taylor coefficient

By [PeriodTrace (3)–(5)](PeriodTrace.md) there is a common radius $R_0>1$ with $|g_b'|\le C s_b$ on that disk. We have $\sum_{b:p}s_b^2\le a_p$. Take a fixed large parameter disk $B$ about zero containing the extended images, shrinking $R_0$ a little if needed. For a cycle $C$ write $p_C$ for its exact period and $\mu_C$ for the multiplier. Count each cycle once. For $1\le\rho<R_0$,
$$
 \begin{aligned}
 I_{p,j}(\rho)&=\int_B\sum_{\substack{C:\,p_C=p\\|\mu_C|\ge\rho}}
                                      \mu_C^{-j}\,dm,\\
 j B_{p,j}&= I_{p,j}(\rho)
       +\sum_{b:p}\sum_{l\ge1}(l+j)\bar u_{b,l}u_{b,l+j}\rho^{2l}
             = I_{p,j}(\rho)+O_\rho(R_0^{-j} a_p).                  \tag{5}
 \end{aligned}
$$
The error bound uses Cauchy for $g_b'$.

To check the identity, for $|w|<\rho$ use the multiplier polynomial
$$
 \prod_{C:\,p_C=p}(\mu_C-w)=L_p\prod_{b:p}(c-g_b(w))
$$
with $L_p$ independent of $w$. The coefficients are integral polynomials in $c,w$, by symmetry over periodic points and integrality over $\mathbb Z[c]$. Take the negative logarithmic derivative in $w$ and integrate over $B$. Since $\int_B(c-z)^{-1}dm(c)=-\bar z$ for $z\in B$,
$$
   \int_B\sum_{C:\,p_C=p}\frac1{\mu_C-w}dm
                    =-\sum_{b:p}\overline{g_b(w)}\,g_b'(w).
$$
By the same polynomial identity the part with $|\mu_C|<\rho$ is
$$
       \sum_{b:p}\int_{|v|<\rho}\frac{|g_b'(v)|^2}{v-w}dm(v)
$$
by change of variables with multiplicities. The singularity is locally integrable. Applying Cauchy–Green to $(\overline{g_b(v)}-\bar b)g_b'(v)$ makes the integral for $b$ equal to
$$
     -(\overline{g_b(w)}-\bar b)g_b'(w)
      +\frac1{2\pi i}\int_{|v|=\rho}
           \frac{(\overline{g_b(v)}-\bar b)g_b'(v)}{v-w}dv .
$$
Subtract and extract $[w^{j-1}]$ using $\bar v=\rho^2/v$ on the circle. This proves (5), including its sign.

## 3. Cancellation for a fixed order

For fixed $h\ge1$ put
$$
 V_h(N,\theta)=\sum_{p,l\ge1}\omega_N(pl)\,h B_{p,hl}\cos(pl\theta).
$$
We claim
$$
     V_h(N,\theta)=\mathbf1_{h=1}F_N(\theta)+o_h(\log N)             \tag{6}
$$
uniformly in $\theta$. Apply [OrbitOrders (5)](OrbitOrders.md) at $m=h$ and integrate over $B$. The points of a cycle of period $p\mid n$ occur $p$ times with derivative $\mu_C^{n/p}$. Thus for $n=pl$ their total factor after division by $n$ is $\mu_C^{-hl}/l$. Neutral cycles can be discarded almost everywhere. By (5) at $\rho=1$, the integrated coefficient is therefore $\sum_{pl=n}h B_{p,hl}$ up to errors summing absolutely over $n$, since $\sum_{p,l}a_p R_0^{-hl}/l<\infty$. On the other side $\int_B\eta_n\,dm=\sum_{p\mid n} p a_p/n$. This gives (6).

## 4. Summing the tail and descending to order one

Fix $1<S<\rho<R_0$. For $j\ge6$ use $|\mu|^{-j}\le\rho^{6-j}|\mu|^{-6}$ on the part of (5) with $|\mu|\ge\rho$. By [CyclePacking (3)](CyclePacking.md) at $M_0=\rho$,
$$
 \sum_{X/2<p\le X}\sum_{j\ge6} S^j j |B_{p,j}|
 \le C\left(\int_B A_X(c)dm(c)+\sum_{X/2<p\le X}a_p\right)=o(1).
$$
The constant absorbs both geometric series in $j$. Sum over dyadic intervals. By Cesàro averaging,
$$
                  \sum_{p\le N}\sum_{j\ge6} S^j j|B_{p,j}|
                                       =o(\log N).                 \tag{7}
$$
The absolute values come **after** summing the centers of a given period.

Now put $U_h(N,\theta)=\sum_p\omega_N(p)h B_{p,h}\cos(p\theta)$. We have the finite identity
$$
        V_h(N,\theta)=U_h(N,\theta)
                   +\sum_{l\ge2}\frac1l U_{hl}(N/l,l\theta).
$$
The terms with $hl\ge6$ together cost $o(\log N)$ by (7). For $h=5,4,3$ all terms with $l\ge2$ satisfy this bound. Thus (6) gives $U_h=o(\log N)$ uniformly for those three indices. At $h=2$ subtract also $\frac12 U_4(N/2,2\theta)$, now known to satisfy the same estimate. At $h=1$ subtract the terms with $2\le l\le5$ in exactly the same way. This proves (4) and hence (1) and (2).

Finally
$$
      J_p(0)-J_p(w)=2\operatorname{Re}\sum_{j\ge1} B_{p,j} w^j
                               -\sum_{b:p}|g_b(w)-b|^2 .
$$
For $|w|\le S$ the last term costs $O(a_p)$, summable. Subtract the formulas at $1$ and $-1$ to get (3).

## 5. What is evaluated

As an example the first coefficients from high periods alone satisfy
$$
 \lim_{J\to\infty}\lim_{N\to\infty}
 \frac{J!}{\varphi(J!)\log N}
     \sum_{\substack{J<p<N\\\gcd(p,J!)=1}}
                      (1-p/N) B_{p,1}=\frac38 .
$$
Indeed the restriction is a finite cosine filter at fixed $J$, so (4) permits replacement of $B_{p,1}$ by $\sum_{d\mid p} d a_d/p$. Removing the finitely many terms $p\le J$ has no effect. For $p=dl$ the coprimality condition applies to both factors. Averaging $1/l$ over the allowed classes gives $\varphi(J!)/J!$ times $\log N$ to leading order for fixed $d,J$. Use dominated convergence for $\sum a_d$ first in $N$, then in $J$. Only $a_1=3/8$ survives, from $g_0(w)=w/2-w^2/4$.

Without the filter the surviving sum in (2) is still unknown as a finite expression. The estimates prove cancellation of the higher multiplier powers. They do not yet evaluate the first one.

## 6. Where the first term comes from

For **every fixed** $T>1$ one has, on a sufficiently large parameter disk $B$,
$$
             \mathscr L\left(\int_B\sum_{\substack{C:\,p_C=p\\
                           |\mu_C|>T}}\frac1{\mu_C}\,dm\right)=a .
$$
Indeed (5) at $j=1$ gives this up to the intervening bounded range. On $\rho\le|\mu|\le T$, for $1<\rho<\min(R_0,T)$, even the count is bounded by $T^6$ times the sum of $|\mu|^{-6}$. Its integral has zero logarithmic average by [CyclePacking (3)](CyclePacking.md). Enlarging $B$ in (5) preserves that identity.

There is a related extension of (1) using all the roots of the multiplier polynomial to define $J_p(v)$ for every complex $v$. On every fixed circle $|v|=r$, $r>0$, we have
$$
   \frac1{\log N}\sum_p\omega_N(p)(J_p(v)-J_p(0))
                         \longrightarrow -2a\operatorname{Re}v
                    \quad\text{in }L^1\text{ of arc length}.        \tag{8}
$$
Take $T>2(1+r)$ and $B$ containing all polynomial roots through $|v|\le T$, possible uniformly in the period since periodic points have modulus at least $\sqrt{|c|}/2$ for large $|c|$. Integrating the log of the multiplier polynomial ratio gives
$$
     J_p(v)-J_p(0)=2\int_B\sum_{C:\,p_C=p}\log|1-v/\mu_C|\,dm
$$
by the disk mean formula for log distances. On the circle the kernel has $L^1$ norm $\le C_{r,T}(1+|\log|\mu||)$ for $|\mu|\le T$, by integrability of the logarithmic singularity uniformly in its location. The range below $\rho$ costs $O(a_p)$ by [PeriodTrace (5)](PeriodTrace.md), the intervening range is negligible as just proved. For $|\mu|>T$ expand through degree five. The remainder costs $O_r(|\mu|^{-6})$ and the five coefficients are controlled by (4) and (5) after dropping the same bounded range. This proves (8). It does not permit the radius to grow with the cutoff. In particular counting only multipliers in a bounded range cannot evaluate the term we need.
