# One complex time and an error smaller than every inverse power

Informal proof, December 30, 2026. Put $x_j(c)=f_c^j(0)$, $f_c(z)=z^2+c$, and fix a complex time $y$ of large modulus $R$. Use
$$
  F(y,c)=S(2y,c)=\sum_{j\ge0}\frac{y^j}{\prod_{i=1}^j x_i(c)} .
$$
The series is entire in $y$ on escape. At noncentral attracting parameters take its meromorphic continuation in time from zero, as in [SignedCount §1](SignedCount.md). Set $B=\{|c|<3\}$, $dm=dA/\pi$ and $a=m(M)$. On the null set left over by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and the countable centers, arbitrary choices do not matter.

Write $L=\log R$, $H=L\log_2 L$. For $0<\alpha<1$ consider the set
$$
        \mathcal U_\alpha(y)=\{c\in B:|F(y,c)|<e^{\alpha H}\}
$$
with the usual infinite modulus at poles. I obtain, uniformly in the phase of $y$,
$$
     m(\mathcal U_\alpha(y)\triangle M)
        \ll e^{-\alpha H/5-L/5}+e^{-2(1-\alpha)H+C L}.               \tag{1}
$$
In particular $\alpha=10/11$ gives error $\exp(-2H/11+O(L))$. This is faster than $R^{-A}$ for every fixed $A$. The evaluation uses one complex time without an angular, radial or period average. For the fixed threshold one we get $O(R^{-1/5})$. The estimate concerns the continued function. It says nothing about how many Taylor coefficients would be required to approximate it.

## 1. An attracting component

Let $U$ have period $d$, multiplier $\lambda$, inverse multiplier $g$ and put $q=1-|\lambda|$, $h=-\log|\lambda|$. The uniform bound $|g'|^2\ll m(U)$ on the multiplier disk is [PeriodTrace §2](PeriodTrace.md). We use the univalent linearizing charts $\psi_i$ of [SignedCount §1](SignedCount.md), in particular $\psi_1(\lambda)=c$ and $\psi_d(w)^2=\psi_1(\lambda w)-c$. Their images lie in $|z|\le2$.

Write $t=2y$, $z_k=t^d\lambda^{k-1}$. On the open unit disk define
$$
 \begin{aligned}
   H_t(w)&=1+\sum_{\ell=1}^{d-1}t^{-\ell}
                  \prod_{i=d-\ell}^{d-1} 2\psi_i(w),\\
   P(w)&=\psi_d(w)\frac{\psi_1'(\lambda)}{\psi_1'(\lambda w)}H_t(w)
           =\sum_{k\ge0}P_k w^k .
 \end{aligned}
$$
The local formula for $S$ in [SignedCount (4)](SignedCount.md) gives
$$
                   yF(y,c)=\sum_{k\ge0}P_k\frac{z_k}{1-z_k}.          \tag{2}
$$
Indeed $\psi_{i+1}'=2\psi_i\psi_i'$ up to the last step and $2\psi_d\psi_d'=\lambda\psi_1'(\lambda w)$. This changes $\frac\lambda2 \sum_{j=0}^{d-1}t^{j+1-d}\psi_1'(\lambda)/\psi_{j+1}'(w)$ into $P$. The argument includes $d=1$ with empty suffix sum.

There is no need here for an asymptotic expansion of the Taylor coefficients of $P$. For $R\ge8$ the suffix series is bounded by $4/3$. The disk distortion theorem gives $\sup|P|\ll q^{-4}$ and hence $\sum |P_k|^2\ll q^{-8}$. Also
$$
            |\psi_d(w)|^2\le C|1-w|/q
$$
by the derivative bound $|\psi_1'|\le C/q$ on the segment from $\lambda w$ to $\lambda$, using boundedness of $\psi_1$. Therefore
$$
    \left|\sum_{k=0}^m P_k\right|\le C q^{-9/2} \qquad(m\ge0).
$$
In fact the partial sum is a coefficient of $P(w)/(1-w)$, whose absolute circular means are bounded by $C q^{-9/2}$ by integration of $|1-w|^{-1/2}$.

Let $m$ be the nearest nonnegative integer to $d\log|t|/h$. Leave out $k=m+1$. For the remaining indices replace $z_k/(1-z_k)$ by $-1$ for $k\le m$ and zero for $k>m+1$. At a distance $j\ge1$ from the omitted index the absolute error is at most
$$
  \frac{1}{e^{(j-1/2)h}-1}\le\frac{1}{(j-1/2)q}.
$$
Cauchy–Schwarz in (2) therefore gives
$$
 R|F(y,c)|\le C q^{-5}+
        C q^{-4}\left|\frac{t^d\lambda^m}{1-t^d\lambda^m}\right| .    \tag{3}
$$

For fixed $|\lambda|$, $m$ is fixed. If $m=0$ the fraction in (3) is bounded. Otherwise the argument of $t^d\lambda^m$ is uniform under normalized Lebesgue measure of $\arg\lambda$. For every $\rho\ge0$ the fraction $\rho e^{i\theta}/(1-\rho e^{i\theta})$ has tail probability $\ll\min(1,1/X)$ above level $X>0$, by measuring the angle at which $|\rho^{-1}e^{-i\theta}-1|<1/X$. Use the chart derivative bound and integrate in $q$. It follows for $RT\ge1$ that
$$
 \begin{aligned}
  m\{c\in U:|F(y,c)|\ge T\}
   &\ll m(U)\left((RT)^{-1/5}
                 +\int_0^1\min(1,(RT)^{-1}q^{-4})\,dq\right)\\
   &\ll m(U)(RT)^{-1/5}.                                             \tag{4}
 \end{aligned}
$$
The constants are independent of the component. In particular for $0<p<1/5$,
$$
              \int_U |F(y,c)|^p dm(c) \ll_p m(U)R^{-p}.
$$

## 2. Escape and powers of two

Use $\Phi$ for the normalized exterior map of $M$, $\Psi$ for its inverse, $G=\log|\Phi|$. Write $A_j=2^{j-1}G$ for $j\ge1$, and
$$
 v_j=\frac{y^j}{\prod_{i=1}^j x_i(c)},\qquad V=\max_{j\ge0}|v_j| .
$$
On $B\setminus M$ we have $0<G\le C$ and
$$
  \log^+|x_j|=A_j+O(1),\qquad
  x_j=\Phi^{2^{j-1}}\big(1+O(e^{-2A_j})\big)\quad(A_j>C).             \tag{5}
$$
The first follows by telescoping $\log^+|x_{j+1}|-2\log^+|x_j|=O(1)$. For the second take the product from stage $j$ of $(1+c/x_i^2)^{2^{j-1-i}}$ with the logarithms chosen near one. It equals $\Phi^{2^{j-1}}/x_j$ by the normalized limit at infinity and continuation across a connected region $A_j>C$. Indeed for $|c|\ge4$ all $|x_i|\ge |c|$ and grow at least geometrically. On the bounded part use the first estimate to keep $|c/x_i^2|<1/2$ throughout the product. The same estimates hold for every bounded exterior collar $0<G<C_0$ with constants depending only on $C_0$, since that collar is bounded in $c$.

At $J=1+\lfloor\log_2(L/G)\rfloor$ we have $L/2<A_J\le L$. Thus
$$
 \log V\ge \log|v_J|\ge JL-2A_J-CJ\ge H-C_1 L.                       \tag{6}
$$
The last step uses $J\ge \log_2 L-O(1)$ and $L>C$. There is no upper bound on $J$ assumed.

**Uniform estimate near cancellations.** For $0<\eta\le1$ we claim
$$
  m\{c\in B\setminus M: |F(y,c)|\le\eta V\}\ll\eta^2 .               \tag{7}
$$
First take $\eta$ small enough, say $\eta<1/20$. Relative to $v_J$, the two neighbors have moduli $e^{A_J-L+O(e^{-L})}$ and $e^{L-2A_J+O(e^{-L})}$. One is at most $O(e^{-L/3})$. All earlier backward ratios are at most $e^{-L/2+C}$, and all later forward ratios at most $e^{-L+C}$, by (5). So $V\le2|v_J|$, and cancellation to the stated precision can occur only when $|A_j-L|\le1$ for $j=J$ or $j=J+1$.

Use the coordinate
$$
                \zeta=\Phi(c)^{2^{j-1}}/y,\qquad |\log|\zeta||\le1 .
$$
In fact we can enlarge to $|\log|\zeta||<2$ on each such annulus. For those meeting $B$, the enlarged annuli are contained in a common bounded exterior collar since $2^{j-1}\gg L$. Now (5) and the orbit ratios give
$$
             F(y,c)/v_{j-1}=1+1/\zeta+O(e^{-L/2})
$$
uniformly on the enlargement. Here $\log|x_{j-1}|\le L/2+C$, the forward ratios after $j$ are at most $e^{-L+C}$, and the two leading terms have bounded ratio. In particular $V\ll |v_{j-1}|$.

For sufficiently small $\eta$ the only possibility is $|\zeta+1|<1/4$. On the disk $|\zeta+1|<1/2$ all the inverse branches
$$
             c(\zeta)=\Psi\big((y\zeta)^{1/2^{j-1}}\big)
$$
are univalent, with the roots taken separately. On each branch the holomorphic function $F/v_{j-1}$ has a single simple zero $\zeta_*$ in $|\zeta+1|<1/4$ by Rouché. Its modulus is bounded below by $C_2|\zeta-\zeta_*|$ on that disk with a universal $C_2>0$, by applying the maximum principle to $(\zeta-\zeta_*)v_{j-1}/F$ on the disk of radius $1/3$. In particular the sublevel set in (7) lies in a disk of radius $O(\eta)$ in this coordinate.

By the disk distortion theorem on the larger disk, this costs $O(\eta^2)$ times the area of the branch image. The larger branch images are disjoint. At fixed $j$ they come from distinct roots, and at different $j$ the conditions $|2^{j-1}G-L|<2$ are disjoint for large $L$. All the images are in a bounded collar. Summing proves (7), with the remaining $\eta$ handled by the trivial area bound.

It follows in particular that
$$
   \int_{B\setminus M}|F(y,c)|^{-p}dm(c)\ll_p e^{-p(H-C_1L)},
                             \qquad 0<p<2 .                          \tag{8}
$$
Combining (4), (6) and (7), then using the exceptional-area result, proves (1). For $\alpha=0$ the $R^{-1/5}$ assertion follows in the same way.

## 3. What the single time determines

For example, take any fixed $K>1$, $\tau=\exp(10H/11)$ and use the continuous test
$$
        D_\tau(F)=\log\frac{\max(|F|,K\tau)}{\max(|F|,\tau)} .
$$
It equals $\log K$ at $|F|\le\tau$ and zero at $|F|\ge K\tau$, so the same estimates give
$$
        \int_B D_\tau(F(y,c))\,dm(c)
                  =a\log K+O_K\big(\exp(-2H/11+C L)\big).              \tag{9}
$$
Equivalently the integrand is the angular average over $\phi$ of
$$
       \log\left|\frac{F(y,c)+K\tau e^{i\phi}}
                         {F(y,c)+\tau e^{i\phi}}\right|
$$
by the circular mean of a linear factor. This optional averaging is over the additive shift only. At a pole use the continuous value zero.

The error in (9) bounds the replacement of the indicator by a relative logarithm. It gives no independent value for the integral. Meromorphic continuation in time was essential for (2). For a fixed Taylor polynomial taken through any positive degree and then $R$ tending to infinity, $D_\tau$ tends to $\log K$ almost everywhere since $\tau$ grows faster than that polynomial. Its integral tends to $9\log K$ instead. A joint truncation argument would have to control the effect of crossing the moving poles.
