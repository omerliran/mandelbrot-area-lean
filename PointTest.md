# Real Gaussian samples of the doubled orbit

Informal proof, 1 January 2027. Put $P_0=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $Q=P_{n+1}$, $dm=dA/\pi$, $a=m(M)$, and use
$$
          T_n(t)=\frac1d\int |P_n'(c)|^2 e^{-t|Q(c)|^2}\,dm(c),
          \qquad V_n(t)=T_n(t)/\sqrt t .
$$
This is the actual doubling step, with the parameter $+c$ present. For $d\ge2$, $T_n=d\,U_{dd}$ in [HeatSystem](HeatSystem.md). We use real positive samples of this one row directly. There is no Mellin inversion, no cutoff in $|Q|$ and no need to know the parameter Green function in the rule.

The shortest grid rule is [equation (10)](#6-the-shorter-real-rules) with the [cutoff (14)](#uniformly-shorter-cutoff). In particular it uses about $\sqrt n$ samples at $4^{-j}/64$. A [two-depth identity](MellinGaps.md#4-two-consecutive-depths-at-one-ordinary-gaussian-temperature) uses two samples at the same real temperature, changing which data enter the rule.

## 1. Statement

Write $\partial=t\,d/dt$, $E_h f(t)=f(e^{-h}t)$ and fix $t_0=1/64$. For $N\ge1$ and $h>0$ set
$$
 \begin{aligned}
   B_h&=\frac{1-E_h}{h}\frac{e^h-E_h}{e^h-1},\\
   L_{N,h}&=\prod_{j=1}^{2N}
           \frac{E_h-e^{-hj/2}}{1-e^{-hj/2}},\\
   B_0&=\partial(\partial+1),\qquad
   L_{N,0}=\prod_{j=1}^{2N}(1-2\partial/j).
 \end{aligned}
$$
The products are polynomials in the same shift, or in the same derivative at $h=0$. Define
$$
        W_{n,N,h}=\frac{8d}{\sqrt\pi}(B_h L_{N,h} V_n)(t_0).
$$
We obtain
$$
             \boxed{\displaystyle W_{n,N,h}\to a}                  \tag{1}
$$
in each of the following regimes.

* Choose $N$ least with $\Gamma(N+1/2)/\sqrt\pi\ge d$. Then $N\sim n\log2/\log n$, and (1) holds uniformly for $0\le h\le H$ for any fixed $H$. In particular $h=0$ uses derivatives at a single fixed temperature up through order $2N+2$. Taking $h=(\log2)/(2N+2)$ uses $2N+3$ values of $T_n$ in the **fixed interval** $[1/128,1/64]$.
* For fixed $h>0$, taking $N=\lceil\sqrt{\log d/h}\rceil$ suffices. In particular $h=\log4$ uses just $2\lceil\sqrt{n/2}\rceil+3$ values on the grid $t=4^{-j}/64$.

The first rule uses an integer or rational comparison for choosing the cutoff, since $\Gamma(N+1/2)/\sqrt\pi=(2N)!/(4^N N!)$. In both rules the estimates are for exact samples and include no guarantee under rounding. The proposed finite evaluation still has a gap. These operations on the heat recurrence recover the entire signed area series.

## 2. The central row of the heat recurrence

Let $Y$ be the inverse germ at infinity with $Q(Y(w))=w^{2d}$, $Y(w)\sim w$. Write
$$
          P_n(Y(w))=w^d+\sum_{l\ge d-1}r_l w^{-l}.
$$
Then $r_l=0$ when $2d$ divides $l$, since summing over all rotations of the argument gives the sum of $P_n$ over a $Q$-fiber, a constant by Newton's identities. For $x=l/(2d)$ we have
$$
  T_n(t)=\Gamma(3/2)t^{-1/2}
      -\sum_{\substack{l\ge d-1\\2d\nmid l}}
            \frac l d |r_l|^2\Gamma(1-x)t^x .                        \tag{2}
$$
This is the Laurent-column solution in [HeatSystem §7](HeatSystem.md#7-a-polynomial-shift-for-the-individual-amplitudes), applied to the derivative of $P_n(Y(w))/d$. At exponent $x$ the factor is $\Gamma(-x)(l/d)^2/2=-(l/d)\Gamma(1-x)$. At the growing mode it is $\Gamma(1/2)/2$. The series with derivatives of every fixed order converges absolutely for each fixed depth and $t>0$.

To use [OrbitBand §6](OrbitBand.md#6-using-only-the-two-actual-orbit-polynomials), take $R_0=4$, $X(w)=Y(R_0^{1/(2d)}w)$ and
$$
          H_{-l}=[w^{-l}]P_n(X(w))/\sqrt{R_0}=r_l R_0^{-x-1/2}.
$$
Put $m=d-l$, $u=-m/(2d)=x-1/2$ and
$$
      b_h(u)=\frac{1-e^{-hu}}{h}\frac{e^h-e^{-hu}}{e^h-1},\quad
      f_{N,h}(u)=\prod_{j=1}^{2N}\frac{e^{-hu}-e^{-hj/2}}{1-e^{-hj/2}} .
$$
At $h=0$ use the limits $u(1+u)$ and $\prod_{j=1}^{2N}(1-2u/j)$. The leading term of $V_n$ has exponent $-1$ and is killed by $b_h$. Since $t_0 R_0^2=1/4$,
$$
 W_{n,N,h}=
    4R_0^2\sum_m
       m |H_{m-d}|^2(1+2u)\frac{b_h(u)}u\,4^{-u}
                    \frac{\Gamma(1/2-u)}{\sqrt\pi} f_{N,h}(u).       \tag{3}
$$
The sum runs over $m\le1$ except $u\in1/2+\mathbb Z$. At $u=0$ use the continuous quotient.

## 3. The first band and its neighbors

For $u\ge0$ we have $0\le b_h(u)/u\le 1+u$. For the second factor use $1-e^{-hu}\le hu$ and $e^h-1\ge h$. Also, for $u\ge0$ and $v>0$,
$$
        \left|\frac{e^{-hu}-e^{-hv}}{1-e^{-hv}}\right|
                          \le |1-u/v| .
$$
This is convexity of the exponential on both sides of $v$. Consequently
$$
 \left|\Gamma(1/2-u)f_{N,h}(u)\right|
   \le \frac{\sqrt\pi|\Gamma(N+1/2-u)|}{\Gamma(N+1/2)}
                 \prod_{k=1}^N|1-u/k|.                              \tag{4}
$$
All arguments at poles on the original grid have already been excluded. The $N$ half-integer factors cancel the nearest $N$ poles. The integer factors control the higher harmonics of $P_n(X)$.

On $0\le u\le N$ the gamma ratio on the right excluding $\sqrt\pi$ is uniformly bounded by log convexity and the endpoint values. On $1-1/d\le u\le N$ it is $O(N^{-1/2})$ by using $u\ge1/2$ and the endpoint estimate at $1/2$. On $0\le u\le1$ the product in (4) is bounded by one. At every fixed $m$ the factor multiplying $4R_0^2 m |H_{m-d}|^2$ in (3) tends to one. In particular for $h$ bounded,
$$
       \left|\frac{e^{-hu}-1}{1-e^{-hj/2}}\right|
                       \lesssim_H |u|(1+1/j)\qquad(|u|\le1),
$$
so $N=o(d)$ suffices, also at $m=1$. On $2-2d<m\le1$ we have $H_{m-d}=-[w^m]X/(2R_0)$, with the weighted squares tight and converging by [OrbitBand §6](OrbitBand.md#6-using-only-the-two-actual-orbit-polynomials). Thus this part tends to $a$.

For $u\ge1-1/d$, let $r$ be a nearest integer to $u$. The expansion in that section gives $H_{m-d}=\sum_{k\ge0} a_{k,-m-2dk}$ with $a_{k,\ell}=\gamma_k[w^{-\ell}](X/R_0)^{k+1}$, $\gamma_k=(-1)^{k+1}\binom{1/2}{k+1}$, $\ell\ge-k-1$. Write
$$
    Z_m=\sum_{k\ge0}(1+k+|-m-2dk|)|a_{k,-m-2dk}|^2 .
$$
Then $\sum Z_m\le C$ and as in [OrbitBand §3](OrbitBand.md#3-combining-orders-reduces-the-cost-to-order-nlog-n),
$$
   |H_{m-d}|^2\le C Z_m
        \left(\frac1{1+r+2d|u-r|}+\frac{\log(2+r)}d\right).           \tag{5}
$$
For $1-1/d\le u<N$ the product in (4) costs at most $|u-r|$ by [OrbitBand (9)](OrbitBand.md). Hence this part of (3) is bounded absolutely by
$$
   C N^{-1/2}\sum_m Z_m (1+u)^3 4^{-u}(1+\log(2+r))=o(1).
$$

## 4. The tail past the last canceled pole

Write $\delta=\operatorname{dist}(u,1/2+\mathbb Z)$. For $u\ge N$ in (3), $\delta\ge1/(2d)$. The crucial bound is
$$
            \frac{|H_{m-d}|^2}{\delta}
                         \le C Z_m (1+\log(2+r)).                    \tag{6}
$$
Outside $\delta<1/4$ this follows directly from (5). Inside, $|u-r|\ge1/4$, giving the additional $1/d$ in both terms of (5). Thus a grid point close to a gamma pole has a smaller coefficient, and the cost of the pole is absorbed.

For $v\ge0$, reflection and the boundedness of $1/\Gamma(1/2+v)$ give
$$
         |\Gamma(1/2-v)|\le C/\operatorname{dist}(v,1/2+\mathbb Z)
$$
away from poles. Apply this with $v=u-N$ in (4) and use $\prod_{k=1}^N|1-u/k|\le u^N/N!$. For $u\ge N$,
$$
   4^{-u}\frac{u^N}{N!}\le(e/4)^N
                              \exp(-(\log4-1)(u-N)).
$$
It follows from (3)–(6) that the absolute tail is bounded by
$$
       C \frac{d}{\Gamma(N+1/2)}(e/4)^N (1+N)^3(1+\log(2+N)).
$$
This proves the first assertion in (1).

At fixed $h>0$ use instead
$$
      |f_{N,h}(u)|\le
      \frac{e^{-hN(N+1/2)}}{\prod_{j\ge1}(1-e^{-hj/2})}\qquad(u\ge N).
$$
The denominator is positive since the geometric series converges. Apply reflection now at $v=u$ and use (6) directly. The absolute tail is bounded by
$$
          C_h d e^{-hN(N+1/2)} 4^{-N}(1+N)^3(1+\log(2+N)),
$$
which tends to zero for the second choice of $N$. This completes the proof.

## 5. A signed calculation removes half the factors

In fact all half-integer zeros in $L_{N,h}$ can be omitted. The stronger estimate uses the quadratic step. Define $B=P_n$ in this section and put
$$
      G_k(z,c)=\int_0^z(y^2+c)^kdy,\qquad
      D_k(c)=(\partial_c G_k)(B(c),c)
           \qquad (k\ge1).
$$
Here $\partial_c$ holds $z$ fixed. We claim
$$
 \boxed{\displaystyle
       d^2\sum_{0<|j|<d/2}\frac{|H_{j-2dk}|^2}j
          =\frac{\int_M |D_k|^2dm}{4k^2 R_0^{2k+1}}+o(1)
                    \quad\text{for each fixed }k .}                 \tag{7}
$$
The sum on the left including the prefactor is bounded in absolute value by $C^k$ uniformly in $n,k$. The bound is on the **signed sum**, with no assertion of this bound after taking absolute values inside. The integral on the right may still vary with $n$. For example $D_1=P_n$.

For polynomials $F$ put $A_j(F)=[w^{j-1}]F(X(w))X'(w)$ and $g_j=[w^j]G_k(B(X(w)),X(w))$. Since $Q(X(w))=R_0 w^{2d}$ one has
$$
    (j-2dk)R_0^{k+1/2} H_{j-2dk}
           = A_j(B' Q^k)=j g_j-A_j(D_k).                             \tag{8}
$$
We will use
$$
 \begin{aligned}
   d\sum_{|j|<d/2}|g_j|^2
         &\le C^k,\\
   \frac1d\sum_{|j|<d/2}|A_j(D_k)|^2+
       \sum_{|j|\ge d/2}\frac{|A_j(D_k)|^2}{|j|}
         &\le C^k .                                                 \tag{9}
 \end{aligned}
$$
Each left side tends to zero at fixed $k$.

For the second line integrate $|D_k(X)X'|^2$ over $1<|w|<e^{1/d}$. The weight of the $j$th term is $2\int_0^{1/d}e^{2js}ds$, which controls the weights shown. The image is contained in $R_0<|Q|<R_0e^2$, has bounded area tending to zero by escape, and $|c|,|B|$ are bounded there independently of the depth. Thus $|D_k|\le C^k$ there as required.

For the first line use
$$
       G_k(B,c)=B\sum_{\nu=0}^k d_\nu Q^\nu c^{k-\nu},
                   \qquad \sum_\nu |d_\nu|\le3^k .
$$
Indeed expand the integral and replace $B^{2i}$ by $(Q-c)^i$. Substitute $X$ and use
$$
      B(X(w))=\sqrt{R_0}\,w^d\sum_{p\ge0}
            (-1)^p\binom{1/2}p R_0^{-p} X(w)^p w^{-2dp}.
$$
Every power $X^s$ with $s=k-\nu+p$ is shifted by $(2\nu+1-2p)d$, an odd multiple of $d$. Thus every coefficient in the first line of (9) comes from a frequency of $X^s$ of absolute value at least $d/2$. For each integer $s\ge0$,
$$
       \sum_l |l|\,|[w^l]X^s|^2\le 2s\,9^s .
$$
This follows from Parseval, $|X|\le3$, the support $l\le s$ and the nonnegative signed area. At each fixed $s$ these weighted squares are tight, by coefficient stabilization and convergence of the signed sums to $\int_M s^2 |c|^{2s-2}dm$ for $s\ge1$ by Green's formula, as in [OrbitBand §6](OrbitBand.md#6-using-only-the-two-actual-orbit-polynomials). The case $s=0$ is immediate. Apply the triangle inequality in the square root of the first line of (9) to the shifted series. The cost of each shift before scalar coefficients is at most $2\sqrt{s}\,3^s$ and tends to zero at fixed $s$. The factor $R_0^{-p}$ makes the $p$ sum converge since $3/R_0<1$. The remaining factors and the sum over $\nu$ cost at most $C^k$. This proves (9).

In particular $d^{-1}\sum_{|j|<d/2}|A_j(B'Q^k)|^2$ has the same bounds by (8). On the left in (7) after substitution we can replace $d^2/(j-2dk)^2$ by $1/(4k^2)$ at cost $C^k$ tending to zero at fixed $k$, since the difference is $O(|j|/d)$. The terms involving $g_j$ in the resulting signed sum cost at most
$$
   \sum_{|j|<d/2}|j|\,|g_j|^2+
         2\left(\sum_{|j|<d/2}|g_j|^2
                      \sum_{|j|<d/2}|A_j(D_k)|^2\right)^{1/2}.
$$
By (9) these obey both estimates. Finally $A_0(D_k)=0$ and
$$
       \sum_{j\ne0}|A_j(D_k)|^2/j=\int_{|Q|\le R_0}|D_k|^2 dm
$$
by Green's formula. The omitted part of this sum has the bound in (9) and $\{|Q|\le R_0\}\setminus M$ has vanishing area with $|D_k|\le C^k$ there. This proves (7).

## 6. The shorter real rules

Replace $L_{N,h}$ in (1) by
$$
    L^*_{N,h}=\prod_{k=1}^N\frac{E_h-e^{-hk}}{1-e^{-hk}}
          \quad(h>0),\qquad L^*_{N,0}=\prod_{k=1}^N(1-\partial/k).
$$
Then
$$
      \boxed{\displaystyle
          \frac{8d}{\sqrt\pi}(B_h L^*_{N,h}V_n)(t_0)\longrightarrow a}
                                                                        \tag{10}
$$
in both of the following regimes.

* Choose the same least $N$ with $\Gamma(N+1/2)/\sqrt\pi\ge d$ and any $0\le h\le H$. In particular $h=(\log2)/(N+2)$ uses $N+3$ values in $[1/128,1/64]$. The derivative version has order $N+2$.
* For fixed $h>0$ choose $N=\lceil\sqrt{2\log d/h}\rceil$. In particular the grid $4^{-j}/64$ needs just $\lceil\sqrt n\rceil+3$ values.

In (3) replace $f_{N,h}$ by the corresponding product $f^*(u)$ with $N$ integer nodes. For $u\ge0$,
$$
            |f^*(u)|\le\prod_{k=1}^N |1-u/k| .
$$
The argument at fixed $m$ in §3 is unchanged. At $u\ge N$ use
$$
      |\Gamma(1/2-u)|\le C/(\delta\,\Gamma(N+1/2))
$$
for large $N$ by reflection. Thus §4 applies in the first regime. In the second replace the bound for the product by
$$
      |f^*(u)|\le e^{-hN(N+1)/2}/\prod_{j\ge1}(1-e^{-hj}).
$$
This handles the entire tail.

On $0\le u<N$ exclude temporarily the intervals $I_k=(k-3/4,k-1/4)$ for $1\le k\le N$. On the remaining first band the multipliers are bounded, so the same tightness gives $a$. For $1-1/d\le u<N$ with nearest integer $r$, use
$$
         |f^*(u)|\le |u-r|\prod_{j=r+1}^N(1-u/j)
$$
as in [OrbitBand (9)](OrbitBand.md). After the factor $|u-r|$ the bound tends to zero for fixed $r$ uniformly on this part, since $u\ge1/2$. The gamma function is uniformly bounded away from its poles here. By (5) this gives a sum tending to zero, first restricting $r$ and then bounding the rest by $C\sup_{u\ge r_0-1}(1+u)^3 4^{-u}(1+\log(2+u))$. Empty ranges can be ignored.

It remains to treat $I_k$, **including $k=1$**. Define
$$
     M_k(u)=(k-1/2-u)\Gamma(1/2-u)(1+2u)b_h(u)4^{-u}f^*(u)
$$
with the removable value filled in. For $k\le N$ we have
$$
   \sup_{I_k}(|M_k|+|M_k'|)\le C_H^k/(k-1)! ,
        \qquad
   \sup_{I_k}(|M_k|+|M_k'|)\to0\quad(k\text{ fixed}).                 \tag{11}
$$
Indeed reflection gives the gamma bound, including the derivative, by using
$(k-1/2-u)/\cos(\pi u)$ and $1/\Gamma(1/2+u)$. For the latter use the recursion from arguments in $[3/4,5/4]$, with at most a harmonic sum after differentiating the product. The other elementary factors before $f^*$ and their derivatives cost at most $C_H^k$.

For $f^*$ the factors at $j<k$ have product bounded by $\prod_{j<k}(k-j)/j=1$, and the sum of their absolute logarithmic derivatives is at most $4k$, by $h/(e^{h(u-j)}-1)\le1/(u-j)$. For $j\ge k$ each factor is at most both $1-u/j$ and $e^{-hu}$. With
$$
                   S=h(N-k+1)+\sum_{j=k}^N 1/j
$$
their product is at most $e^{-uS/2}$. The sum of their absolute logarithmic derivatives is bounded by $\sum_{j=k}^N(h+1/(j-u))\le4k S$. These estimates include $h=0$ by limits. Since $u\ge1/4$, this proves (11).

In $I_k$ put $j=2d(k-1/2-u)$. The part of (3) here is exactly
$$
       -\frac{16R_0^2}{\sqrt\pi}
                d^2\sum_{0<|j|<d/2} \frac{|H_{j-2dk}|^2}j\, M_k(u).
$$
Replacing $M_k(u)$ by $M_k(k-1/2)$ costs at most $C^k\sup|M_k'|$, by the bound on $d^{-1}\sum |A_j(B'Q^k)|^2$ after (9), which implies $d\sum |H_{j-2dk}|^2\le C^k$ on this interval. For the constant part use (7). Dominated convergence over $k$ with (11) proves (10).

## 7. Sample counts under control of selected terms

The leading counts in (10) are optimal for the following restricted question. In (3) replace $b_h f_{N,h}$ by $K(u)$, the multiplier of a linear combination of values or derivatives of $V_n$. The scalar $8d/\sqrt\pi$ is still outside that combination. Each sample at $t=t_0 e^s$ using derivative order $p$ contributes a multiple of $u^p e^{su}$. Allow coefficients and sample points to vary with $n$.

Suppose
$$
    K(-1)=K(0)=0,\qquad d|K(u_*)|\gtrsim1,\qquad u_*=-1/(2d).
$$
These conditions remove the growing and constant powers and preserve a nonzero weight at $m=1$. Assume also that **each** of the terms in (3) at
$$
       u_k=u_*+(1-1/(2d))k,\qquad 1\le k\le D,                      \tag{12}
$$
is bounded in absolute value by a common constant. They are the leading frequencies of the higher harmonics, well away from the half-integer poles for the values of $D$ needed below. We do not assume absolute summability at the poles.

* If all temperatures lie in a fixed compact subset of $(0,\infty)$ and $D$ counts the derivative lists, including order zero and any omitted lower orders at each point, then
$$
                  \liminf D\log n/n\ge\log2.
$$
* If using just values on $t_0 e^{-jh}$ for $0\le j\le D$ with fixed $h>0$, then
$$
                  \liminf D/\sqrt n\ge\sqrt{2\log2/h}.
$$

The rules (10) satisfy the conditions by the absolute estimates away from the poles. The conclusions concern the leading constants, without any additive precision on the counts.

### Proof

It suffices to consider $D\le2n/\log n$, since larger values exceed both asserted lower bounds. The lower estimate in [OrbitBand §6](OrbitBand.md#6-using-only-the-two-actual-orbit-polynomials) gives at (12)
$$
            |H_{m-d}|\gtrsim (k+1)^{-3/2}4^{-k-1}.
$$
Also $|\Gamma(1/2-u_k)|\gtrsim1/k!$ by reflection. Consequently the hypothesis on individual terms implies
$$
                     |K(u_k)|\le C^k k!/d .                          \tag{13}
$$

For compact samples put $\alpha=1-1/(2d)$ and $z=e^{\alpha s}$. The function $K(u)$ is obtained by applying one linear functional in $z$ to $z^{(u-u_*)/\alpha-1}$. Indeed at each point $s$ take derivatives in $s$ of
$$
                   e^{(u_*+\alpha)s} z^{(u-u_*)/\alpha-1}=e^{us}.
$$
Thus the functional depends just on the jets at the positive points $e^{\alpha s}$ with total multiplicity $D$. Its values on $1,z,\ldots,z^{D-1}$ are precisely $K(u_1),\ldots,K(u_D)$.

For $u_*\le u\le0$ compute $K'(u)$ by applying the same functional to
$$
            z^{(u-u_*)/\alpha-1}(\log z)/\alpha .
$$
On the fixed compact positive interval of the nodes its interpolating polynomial with these jets has coefficient absolute sum at most $C^D$, even for arbitrarily close nodes. Indeed the function is analytic and uniformly bounded on a fixed complex neighborhood of that interval. In Newton interpolation the divided difference of order $p$ is bounded by $C^{p+1}$ by the usual contour integral on a surrounding curve, also for repeated nodes. The product of the first $p$ linear factors has coefficient absolute sum at most $(1+\max z)^p$. Thus
$$
       \sup_{[u_*,0]}|K'(u)|\le C^D \max_{1\le k\le D}|K(u_k)|.
$$
The left side is bounded below by a positive constant since $K(0)=0$. Hence $d\le C_1^D D!$ by (13). This proves the compact-sample assertion.

For the geometric samples write $K(u)=(1-e^{-hu})P(e^{-hu})$ with $\deg P\le D-1$. We have $|P(e^{-hu_*})|\gtrsim_h1$ and the nodal bounds (13) for $P(e^{-hu_k})$ with a changed constant. At $z_k=e^{-hu_k}$ the Lagrange weights to $z_*=e^{-hu_*}$ are bounded by
$$
             C_h^D\exp(hD(D-1)/2).
$$
Indeed for $k\ne j$ one has $|z_k-z_j|\gtrsim_h e^{-h\min(k,j)}$ since $\alpha\ge1/2$. The sum of $\min(k,j)$ over $j\ne k$ is at most $D(D-1)/2$. This gives
$$
              \log d\le hD(D-1)/2+O_h(D\log(D+1)),
$$
as required.

### Uniformly shorter cutoff

There is a common improvement in (10), valid even for $h$ varying in any bounded interval $[0,H]$. Use the least positive $N$ with
$$
                        N!\,e^{hN(N+1)/2}\ge d .                     \tag{14}
$$
Indeed the proof of §6 remains unchanged below $u=N$, since $N\to\infty$ and $N=o(d)$ uniformly there. In the tail $u\ge N$ each factor in $f^*$ has absolute value
$$
        e^{-hj}\frac{1-e^{-h(u-j)}}{1-e^{-hj}}
               \le e^{-hj}\max(1,(u-j)/j)\le e^{-hj}u/j .
$$
Use the continuous inequality at $h=0$. Thus the first tail estimate of §4 holds with the extra factor $e^{-hN(N+1)/2}$ by using reflection at $u$ as in §6. By (14) the ratio $d e^{-hN(N+1)/2}/\Gamma(N+1/2)$ is $O(\sqrt N)$, which proves convergence.

For fixed $h>0$, with $L=\log d$, (14) gives
$$
             N=\sqrt{2L/h}-\frac{\log L}{2h}+O_h(1).
$$
This follows by inserting the displayed terms into the logarithm in (14), using Stirling and the successive difference $h(N+1)+\log(N+1)$. In the geometric lower bound above we can keep $\log D!+O_h(D)$ for the error from the nodal values and interpolation, so under those assumptions the count is sharp up to a bounded additive error.

For example with $h=\log4$ use the least $N$ satisfying $2^{N(N+1)} N!\ge 2^n$. All shift operators in (10) are then rational combinations of real samples, apart from the common factor $1/\log4$. The [exact checks](check_negative_bands.py) verify the two kinds of cancellation algebraically.
