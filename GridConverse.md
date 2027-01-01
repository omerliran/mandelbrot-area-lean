# A degree obstruction at two early observation times

Informal proof, 1 January 2027. Here is a converse to [the single-layer calculation](GridTransfer.md). It tests the actual critical products, so it does not require treating the return integrals as independent variables.

Use $dm=dA/\pi$, $P_0=c$, $P_{i+1}=P_i^2+c$, $J_0=1$, $J_{i+1}=2P_i J_i$, and fix $t>0$. Put
$$
     h=4^{-m},\qquad b=2^m,\qquad T=3\pi^2/8,\qquad
     I_{m,r}=\int_{\mathbb C} V_m(c)e^{-t|J_{m+1+r}(c)|^2}\,dm(c).
$$
Here the same polynomial $V_m$ is used for both observations. We allow arbitrary complex coefficients depending on $m$.

## 1. Statement and the two ratios

Suppose $C=\limsup_m\deg V_m/b<\infty$ with the zero polynomial assigned degree zero. Take a fixed nonnegative integer $R$ with $2^R>\sqrt3 C/4$. Assume for $r=R,R+1$ that
$$
 \lim_{A\to\infty}\limsup_{m\to\infty}
     \int_{|c+2|>Ah}|V_m(c)| e^{-t|J_{m+1+r}(c)|^2}\,dm(c)=0 .       \tag{1}
$$
No bound is assumed inside the disk, even on the real axis. Then
$$
       \boxed{\displaystyle I_{m,R+1}-\tfrac18 I_{m,R}\to0 .}        \tag{2}
$$
The desired first-return values from [DerivativeTiming (1)](DerivativeTiming.md#1-a-single-temperature) are $U_1(16^r t)=1/(4t\,16^r)$. They have ratio $1/16$. Thus
$$
    \liminf_m \max_{r=R,R+1}
          \left|I_{m,r}-\frac1{4t\,16^r}\right|
                      \ \ge\ \frac1{72t\,16^R} .                    \tag{3}
$$
Indeed the discrepancy of the targets under (2) is $1/(64t\,16^R)$ and the sum of absolute coefficients is $9/8$.

Consequently a family satisfying (1) for every fixed offset, and transferring correctly for all of them, must have $\deg V_m/2^m\to\infty$. Otherwise apply (3) on a subsequence. The early-product construction in [GridTransfer §5](GridTransfer.md#5-using-only-an-earlier-product) satisfies (1) by its absolute tail estimates and permits this ratio to grow arbitrarily slowly. The restrictions to absolute localization, the same weight, and more than one observation matter. There is no claim for a test at a single prescribed horizon.

## 2. The real parameter interval and a cutoff

Set $l=m+R+1$, $Y=J_{l+1}$ and $W=h^4 V_m$. For any fixed $A>0$, on $|Y|\le1$, $|c+2|\ge(A+1)h$, we have
$$
       |W(c)|\ \le\ C_{R,t}\int_{|z+2|>Ah}|V_m(z)|e^{-t|Y(z)|^2}\,dm(z).
                                                                        \tag{4}
$$
Here and below we take $m$ sufficiently large. In fact $|Y'|\le C_R h^{-2}$ throughout $|Y|\le2$. To see this, the inverse estimate in [DerivativeTiming §5](DerivativeTiming.md#5-a-small-derivative-forces-a-small-mark) bounds $|P_{l+1}|$ there. The escape estimate $|f_c(z)|\ge 2+4(|z|-2)$ for $|z|\ge2$, $|c|\le2$, gives $|P_i|\le2+C'2^{i-l}$ up to $l$. If $|c|>2$, use $|P_{i+1}|\ge |P_i|^2-|P_i|$ instead, which gives at least the same geometric control. Thus any consecutive product of $s$ factors $2P_i$ has modulus $\le C'4^s$. The parameter derivative recurrence gives $|P_i'|\le C'4^i$. Differentiate the product $Y$ to obtain the assertion. A disk of radius $c_R h^2$ about each point of $|Y|\le1$ stays in $|Y|\le2$ by integrating to a first possible exit. Apply the submean inequality for $|V_m|$ to this disk to get (4).

Use the real variable $v$ and entire trigonometric polynomials
$$
   \theta=\sqrt{2T}\,v/b,\qquad
   Z_m(v)=W(-1-\cos\theta),\qquad
   \psi_m(v)=\left(\frac{\sin(d\theta/2)}{d\sin(\theta/2)}\right)^{2m},
    \qquad d=\lfloor b/m^2\rfloor .
$$
The quotient is taken by continuity. The cutoff is even, bounded by one on the real axis, and tends to one on every fixed complex disk since $m d^2/b^2\to0$. On $0\le\theta\le\pi$ with $v\ge m^3$ it is bounded by $(C'/m)^{2m}$ since $\sin(\theta/2)\ge\theta/\pi$. Put
$$
                 T_m=Z_m\psi_m,\qquad M_m=\max_{\mathbb R}|T_m|,
           \qquad \Delta=2^{-R-1}.
$$
Choose $\Lambda$ strictly between $\sqrt{2T}\,C$ and $\pi/\Delta$, possible by the hypothesis on $R$. The degree in $\theta$ is at most $\deg V_m+m(d-1)$, so the frequencies in $v$ in radians have absolute values at most $\Lambda$. Thus
$$
                     |T_m(x+iy)|\le M_m e^{\Lambda|y|}               \tag{5}
$$
for real $x,y$. Use the maximum principle on the Laurent polynomial in $e^{i\theta}$ after multiplication by the appropriate power inside or outside the unit circle.

Fix $A$ large enough that the integral in (4) is bounded by (1). Inside $|c+2|\le(A+1)h$ we have $|W|\le C_A M_m$. Indeed solve $-1-\cos\theta=c$ by a complex arcsine with $v$ bounded and use (5) and compact convergence of the cutoff. Thus $|W|\le C_{A,R,t}(1+M_m)$ on $|Y|\le1$. The maximum principle outside this lemniscate applied to $W^{\deg Y}/Y^{\deg W}$, including the removable point at infinity, gives
$$
            |W|\le C_{A,R,t}(1+M_m)\max(1,|Y|)^{\deg W/\deg Y}.
$$
For real $c\in[-2,0]$, the interval $[c,-c]$ is forward invariant, so $|Y|\le4^{l+1}$. It follows that $|Z_m(v)|\le(1+M_m)e^{O(m)}$ for real $v$. If $M_m\ge1$, some maximizing point $v_m$ lies in $[0,m^3]$ by the cutoff bound and evenness.

## 3. The real sample points force boundedness

For $1\le n\le 2m^3/\Delta$ there are real $v_{n,m}$ with
$$
                  v_{n,m}=n\Delta+o(1),\qquad
       Y\big(-1-\cos(\sqrt{2T}\,v_{n,m}/b)\big)=0,                   \tag{6}
$$
uniformly in this range. To check this, write $n=2^s q$ with $q$ odd. Put $i=l-s=m+O_R(\log m)$ and $h_i=4^{-i}$. Then $P_i$ divides $Y$. In the variable $u$ with $c=-2+h_i T u^2$ the cosine estimate of [ReturnCoordinates (9)](ReturnCoordinates.md#the-growing-list-of-real-centers) reads
$$
        P_i(c)=2\cos(\pi u/2)+O(i h_i(1+q)^4),\qquad |u-q|\le1/2 .
$$
Its hypotheses hold since $q$ and $4^s$ are bounded by polynomials in $m$. The error decreases exponentially, uniformly here. A sign change yields a real zero at $u=q+O(i h_i(1+q)^4)$. Passing to $v$ by the arcsine gives $v=2^s\Delta u(1+O(h_i u^2))$, proving (6). Negative indices follow by reflection.

Suppose now $M_m\to\infty$ along a subsequence. Consider $T_m(v_m+z)/M_m$, bounded by $e^{\Lambda|\Im z|}$, and pass to a subsequence converging on compact sets to an entire function $G$ with $|G(0)|=1$. Write $v_m=k_m\Delta+\tau_m$ with $0\le\tau_m<\Delta$ and pass further so that $\tau_m\to\tau$ and $k_m$ either is constant or tends to infinity. By (4), (6), $G$ vanishes at every $n\Delta-\tau$, $n\in\mathbb Z$, apart from at most finitely many exceptions. Indeed for each fixed $n$ use the sample at index $k_m+n$. If $k_m\to\infty$, its parameter lies outside $(A+1)h$ from $-2$ eventually, since $(c+2)/h\sim T v_{k_m+n,m}^2$. For constant $k_m$ the same is true for all sufficiently large $|n|$. Thus $T_m$ is bounded at those samples before division by $M_m$.

This zero density contradicts (5). The number of zeros in $|z|\le x$ is at least $2x/\Delta-O(1)$ as $x\to\infty$. Its integral against $dx/x$ from zero to $L$ is at least $2L/\Delta-O(\log L)$. By Jensen's formula the integral is at most $2\Lambda L/\pi$, using the circular mean of $\Lambda|\Im z|$ and $|G(0)|=1$. Hence $M_m$ is bounded.

From any subsequence we can now extract a further one on which $T_m\to F$ compactly for an even entire $F$. Then $Z_m\to F$ too and
$$
                   W(-2+hT v^2)\to F(v)                            \tag{7}
$$
on complex compact sets, by using the arcsine in place of the small-angle approximation. The subsequential argument to follow will give (2) independently of $F$.

## 4. The actual integral on each lattice

Fix one of $r=R,R+1$ and set $i=m+r$, $X_i=J_{i+1}/2$. The zeros of
$$
        h_i X_i(-2+h_i u)\longrightarrow
                      -2\frac{\sin\sqrt{8u/3}}{\sqrt{8u/3}}
$$
on compact subsets converge to the simple zeros $T n^2$, $n\ge1$. This compact convergence with derivatives is [BranchProjector §2](BranchProjector.md#2-a-rational-choice-for-the-critical-orbit). The limiting derivative at $T n^2$ is $(-1)^{n+1}/(T n^2)$. For each fixed disk in $w=X_i$, each of the finitely many such zeros in a fixed $u$ disk thus gives one inverse, with
$$
              |dc/dw|\sim h_i^2 T n^2,\qquad
              (c+2)/h\to T(n2^{-r})^2 .
$$
If the disk boundary avoids the limiting zeros these are all the inverses there, for large $m$.

On that $u$ disk the absolute weight is $O(h^{-4})$ by (7). For $|w|\le c_0/h_i$, with $c_0$ sufficiently small depending on the disk, the same inverse count and $|dc/dw|=O(h_i^2)$ hold by local inversion and compact separation of the rest of the disk from zero. Thus the integral tail above any fixed $w$ cutoff up to $c_0/h_i$ is bounded by a constant times the ordinary Gaussian tail. Beyond that use the disk area and the exponential bound $e^{-4t c_0^2/h_i^2}$. Changing variables, using (7) and $\int e^{-4t|w|^2}dm(w)=1/(4t)$ and then enlarging the disk by (1) gives
$$
   I_{m,r}\longrightarrow
     \frac{S_r}{4t\,16^r},\qquad
   S_r=\sum_{n\ge1}\eta(n2^{-r}),\qquad \eta(v)=T^2 v^4 F(v).        \tag{8}
$$
Indeed $h_i^4 h^{-4} T^2 n^4=16^{-r}T^2(n2^{-r})^4$. The argument also applies to $|V_m|$, giving absolute summability on each lattice. This step uses only a fixed offset and compact inversion.

## 5. Alternating samples

Take a smooth $2\pi$-periodic function identically one in a neighborhood of $[-\Lambda\Delta,\Lambda\Delta]$ and zero near $\pi$. Write it as $\sum_{j\in\mathbb Z}a_j e^{-ijx}$. The coefficients decrease faster than any power by integration by parts. For every $\lambda$ with $|\lambda|\le\Lambda\Delta$,
$$
          \sum_j a_j(n-j)^4 e^{i(n-j)\lambda}=n^4 e^{in\lambda},
$$
by differentiating the identity for the exponential four times on that neighborhood. Thus the doubly infinite sequence $T^2(n\Delta)^4 T_m(n\Delta)$ is reproduced by convolution with $a_j$. Each term is bounded by $C'(1+|n|)^4$ by §3. Pass to the subsequential limit in each convolution by absolute domination to obtain
$$
                  \eta(n\Delta)=\sum_j a_j \eta((n-j)\Delta).
$$
Both sequences are absolutely summable by (8) and the decay of $a_j$. Take alternating sums. The right side vanishes since $\sum_j(-1)^j a_j=0$. On the left use evenness and $\eta(0)=0$ to obtain
$$
                       0=2(2S_R-S_{R+1}).
$$
This gives (2) by (8). Since the limit of the difference is independent of the subsequence, the proof is complete. In particular it needs no theorem on the area of exceptional parameters.

The conclusion is an additive relation, so no division by a potentially vanishing integral is required. The missing contribution is precisely the zero sample. If the sampled profile had $\eta(0)=-2$ instead, the alternating sum identity would read $S_{R+1}=2S_R-1$, consistent with $S_R=S_{R+1}=1$ in [GridTransfer (2)](GridTransfer.md#1-two-formulas).
