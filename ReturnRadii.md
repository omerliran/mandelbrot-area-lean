# Inverse squares across all multiplier sizes

Informal proof for review, December 29, 2026. Let $B$ be a bounded parameter disk, $dm=dA/\pi$ and $f(z)=z^2+c$ for $c\in B$. Count a repelling cycle $C$ once at its least period $p_C$. Write $\mu_C$ for its multiplier and $\chi_C=(\log|\mu_C|)/p_C$. For any $\rho>1$ and integers $P\ge2$ set
$$
 I_P(c)=\sum_{\substack{P/2<p_C\le P\\|\mu_C|\ge\rho}}
                 |\mu_C|^{-2},\qquad L=\log(2P).
$$

**Theorem.** There is an absolute $1<s<2$ such that for some $\tau>0$ depending only on $B,\rho$,
$$
 \boxed{\displaystyle
      \int_B\exp\left(\tau\sup_{P\ge2}\frac{I_P(c)}{L^{2s}}\right)
                                      dm(c)<\infty .}                  \tag{1}
$$
In particular for **every** $\gamma>0$,
$$
 \boxed{\displaystyle
      \int_B\sum_{C:\,|\mu_C|>1}
               \chi_C^\gamma|\mu_C|^{-2}\,dm(c)<\infty .}             \tag{2}
$$
Even a divisor consisting of a fixed power of a logarithm suffices in place of the positive power of $\chi_C$, as specified in §6. Section 7 proves unweighted decay for cycles on which the inverse disks cover a sufficient range of scales about zero. The argument also works with $s=2$ using only ordinary plane packing in §4.

The main point is to count **all** multiplier sizes in the same estimate. At a repelling point use the largest disk on which its particular inverse exists. When two small images overlap, a map comparing their histories can neither contract too much, since this would extend that inverse, nor expand too much, since that would trap a repeller. The comparison thus needs no multiplier bins. Then we charge many different radii to the same marks of the critical orbit, averaging the observation point to control the total charge.

This uses the ideas of overlapping images across periods in [Sieve Finch #2687](https://sciencejournal.ai/swarm/files/fileset:70af81f5d9411f6132d56c4a47935b398018b65deca51124ca286479f85d35a4), varying the first entry time in [#2689](https://sciencejournal.ai/swarm/files/fileset:07f02440b3a6a2c953ccecc84677db334ad78763b226efb9f1d8214a73d6ecb6) and comparing maps at an endpoint in [#2690](https://sciencejournal.ai/swarm/files/fileset:a9bcd05b31c40ad154758c6f37ffece9163b64c876600c7463cad610bed77a4b). We give the comparison here. The proof does not require the final estimates in those notes. Our other inputs include [OrbitMinimum](OrbitMinimum.md), [Packing](Packing.md), [PeriodTrace](PeriodTrace.md) and [SquareTail](SquareTail.md).

We do not prove $\int_B I_P\,dm\to0$. For the [open case of repetition two](QuarterTurn.md#3-the-crossing-limit-with-a-fixed-repetition) even the corresponding signed sum matters. The results below leave that cancellation and the finite evaluation of the area open.

## 1. Cycles entering a single disk

Use $Z_j=f^j(0)$, $V_h=\{Z_j:1\le j\le h\}$ and $D_j=(f^j)'(c)$ with the derivative in the dynamical variable. Fix $P$ and a parameter with
$$
                     m_*=\min(1,|Z_1|,\ldots,|Z_P|)>0.
$$
This excludes only finitely many parameters at each $P$. At a point $x$ of a counted cycle of period $p$, let $\mathcal R_x$ be the largest open disk radius about $x$ on which the inverse $h_x$ of $f^p$ fixing $x$ exists. Such inverses are univalent and agree on their common disk. We have
$$
              \operatorname{dist}(x,V_p)\le\mathcal R_x\le|x-c|,
 \qquad \exists j\in\{1,\ldots,p\},\quad |Z_j-x|=\mathcal R_x.       \tag{3}
$$
Indeed $V_p$ contains the critical values, every preimage of $c$ is critical, and if all boundary points were regular, properness and local inversion around the boundary would extend the branch. See [CyclePacking §2](CyclePacking.md#2-a-missing-scale-forces-attraction).

Set $K=200$ and $a=m_* /(10K)$. The contribution to $I_P$ from cycles with some $|x|\le a$ is bounded by a constant. For $\rho\le|\mu|<4K$ use [CyclePacking (1)](CyclePacking.md), summing finitely many bands and dividing the point count by $P/2$. For $|\mu|\ge4K$ use the following argument.

Every such small point $x$ has $h_x$ defined on $U=D(0,Ka)$ with $h_x(U)\subset D(0,2a)$. Indeed $\mathcal R_x>4Ka$ by (3) and Koebe growth gives
$$
        |h_x(w)-x|\le\frac{(K+1)a}{4K}
                           \left(1-\frac{K+1}{4K}\right)^{-2}<a
                      \qquad (w\in U).
$$
Put $E_x=h_x(D(0,a/4))$. Then $m(E_x)\gtrsim a^2|\mu|^{-2}$ by distortion. At each period the images are disjoint. A common point determines the same inverse germ at its forward image and hence the same inverse on $U$. Its fixed point in $D(0,2a)$ is unique since the derivative has modulus at most $2/(K-2)$ there by Cauchy.

If $z\in E_{x_p}\cap E_{x_q}$ for $p>q$, put $u_i=f^i(z)$ and $k=f^q\circ h_{x_p}$. Then $k$ is a univalent inverse of $f^{p-q}$ on $U$, omits zero and takes $u_p$ to $u_q$. Quarter gives $|k'(u_p)|\le4|u_q|/((K-1)a)$. Growth and $|u_p|,|u_q|<a/4$ give $k(D(0,2a))\subset D(0,a/2)$. Thus $f^q(x_p)=k(x_p)$ is another small point on the cycle of $x_p$.

We need a slightly more general version later. For arbitrary $a>0$, call $x$ eligible if $|x|\le a$ and $h_x$ extends to $U$ with $h_x(U)\subset D(0,2a)$. Use just the eligible points. The same argument applies, since $y=k(x_p)$ is itself eligible. In fact $h_{x_q}\circ k=h_{x_p}$ on $D(0,2a)$ by agreement near $u_p$, so $k\circ h_{x_q}$ is an inverse of $f^p$ on $U$ fixing $y$ and taking values in $D(0,a/2)$.

Give each eligible point $x$ a weight $b_x$ equal to the number of steps since the preceding eligible point of the cycle, or $p$ for a single one. These weights sum to $p$ on each such cycle. At any $z$, order the images $E_x$ containing $z$ by increasing period. The first weight is at most its period. Every later weight is bounded by the gap to the preceding period by the previous paragraph. Consequently $\sum_{x:z\in E_x} b_x\le P$. Integrate over $D(0,2a)$ and use the lower area bound and $p>P/2$ to obtain a constant bound on the sum over cycles with an eligible point, counting each once. This proves the asserted deletion for the original $a$.

## 2. How many radii can occur?

For every point on any remaining cycle,
$$
                  m_*^2 P^{-9}\lesssim\mathcal R_x\lesssim_B1.       \tag{4}
$$
The upper estimate follows from (3) and the escape bound. For the lower estimate first suppose there is no attracting cycle of period $l\le P$ with multiplier modulus below $e^{-l/P}$. Then every fixed point of $f^j$ has multiplier modulus at least $e^{-j/P}$ for $1\le j\le P$, by taking powers. The [adjusted return estimate](MandelbrotArea/OrbitPowerReturn.lean) gives
$$
                   |D_j|\ge e^{-1}j^{-3}/256\qquad(1\le j\le P).
$$
Use the [multiplier condition](MandelbrotArea/LocalCubicRatePick.lean) with $\theta=e^{-1/P}$ and apply `rate_return` with $n=j-1$, $m=1$. The earlier visit condition is empty and the [adjusted speed](MandelbrotArea/LocalCubicRateSpeed.lean) is $|D_j|/\theta^j$. The [exponent](MandelbrotArea/OrbitPowerExponent.lean) is less than three.

Take $r=\epsilon m_*^2 P^{-4}$ for a sufficiently small fixed $\epsilon$ and $r_j=r(1-1/(2P))^j$. Lift $D(x,r_j)$ along the cycle through $j$ steps, starting at $j=0$. If $g$ is the inverse of $f^j$ so obtained and $j<p$, then
$$
 |g(x)-c|=|f^{p-j-1}(x)|^2\ge a^2 .
$$
If $G(w)=g(x+r_j w)$ takes the value $c$ at $|w|\le1-1/(2P)$, then $|G'(w)|=r_j/|D_j|\lesssim rP^3$. Recenter the unit disk at $w$ by an automorphism and apply Koebe growth back to zero. This gives
$$
 a^2\le |G(0)-G(w)|
   \le(1-|w|^2)|G'(w)|\frac{|w|}{(1-|w|)^2}
   \lesssim rP^4 ,
$$
impossible for our choice of $\epsilon$. The restricted inverse minus $c$ thus has a square root, with sign chosen for the next backward step. This completes the induction and gives $\mathcal R_x\ge r_p\ge r/2$.

Suppose the attracting period is $l\le P$ with multiplier modulus $\sigma<e^{-l/P}$. Its immediate basin cycle contains $0$ and there is no other attracting cycle, as in [OrbitMinimum §2](OrbitMinimum.md#2-a-multiplier-bound-and-a-sum-over-visits). Use the compatible disk charts $\phi_j\colon\mathbb D\to U_j$, $0\le j<l$, of its immediate basin components there, indexing $0\in U_0$. The origin of each chart is its cycle point. For $\zeta=\phi_0^{-1}(0)$ and $r_0=|\zeta|$ the degree-two return in the central chart fixes the origin and has multiplier modulus $\sigma=2r_0/(1+r_0^2)$. All critical marks in each component are represented in the corresponding chart at modulus $\le r_0$, by Schwarz applied to the return and compatibility of the charts. Put $\delta=1-r_0$. Then
$$
       \delta^2=(1-\sigma)(1+r_0^2)\ge 1-e^{-1/P}\gtrsim P^{-1}.
$$
The two points $0,Z_l$ of the central component have separation at least $m_*$. Koebe growth gives $|\phi'_0(0)|\ge \delta^2 m_*/2$. For any chart $\phi$ and $|w|\le r_0$, the conformal radius at $\phi(w)$ is
$$
       (1-|w|^2)|\phi'(w)|
          \in [\delta^2/4,4/\delta^2]\,|\phi'(0)|
$$
by Koebe distortion. Thus the conformal radius at $0$ in $U_0$ is $\gtrsim m_*\delta^4$, as is that at every mark in $U_0$. By quarter there is a disk of that order about zero in $U_0$, and its image is a disk about $c$ of radius $\gtrsim m_*^2\delta^8$. For $l>1$ this is inside $U_1$.

For $1\le j<l$ the map $f^{j-1}:U_1\to U_j$ is a conformal isomorphism. The conformal radius at $Z_j$ is therefore $\gtrsim |D_{j-1}|m_*^2\delta^8$. The original [cubic bound](Cubic.md) applies through $j-1<l$ since there is no shorter attracting cycle. Thus $|D_{j-1}|\gtrsim P^{-3}$. By the conformal radius comparison, all later marks in that component have conformal radius $\gtrsim m_*^2\delta^{12}P^{-3}\gtrsim m_*^2P^{-9}$. The case $l=1$ needs only the central estimate. Quarter now separates every mark from every repelling periodic phase by at least $c_0m_*^2P^{-9}$. Critical-value avoidance on this smaller disk proves (4) also in this case.

In either case the number of dyadic scales $R/2<\mathcal R_x\le R$ is $O_B(L+|\log m_*|)$.

## 3. Comparing two returns

Fix a scale $R$. For each phase $x$ of each remaining cycle at this scale take the image
$$
   E_x=h_x(D(x,\delta R)),\qquad
   m(E_x)\gtrsim_\rho R^2|\mu|^{-2}.
$$
Here $\delta$ is sufficiently small depending only on $\rho$. Koebe distortion gives the area bound and makes $h_x$ a contraction on the disk of radius $4\delta R$. At a fixed period these images are disjoint. If two meet, the inverses agree near the common forward image and then on the intersection of the enlarged disks. The two centers are within $2\delta R$, giving two fixed points in the same contraction disk.

Let $\mathcal M_R(z)$ count how many images contain $z$. For every $t$ within $\eta R$ of $z$, with $\eta,\delta$ small, use coordinates in units of $R$ centered at $t$. We continue to write $t$ for the origin in these units and $f$ for the conjugated map. Each occurrence at $z$ gives a distinct period $p$, a phase $x_p$ and a point $u_p=f^p(z)$, all spatial points within $1/20$ of $t$. By (3) some $Z_j$ with $1\le j\le P$ is within $2$ of $t$ if there is any occurrence.

Suppose two occurrences at $z$ have periods $p>q$ and phases $x_p,x_q$. Let $\Omega=D(t,A)$ in the original notation at unit scale, with $4\le A\le5$. Suppose $\Omega$ misses $V_{p-q}$. Then the germ $T=f^q\circ h_{x_p}$ at $u_p$ extends univalently on $\Omega$ by critical-value avoidance. It sends $u_p$ to $u_q$ and
$$
             |T'(u_p)|=\frac{|(f^q)'(z)|}{|(f^p)'(z)|}.
$$
There are absolute constants $0<a_0<A_0<\infty$ such that
$$
                        a_0\le |T'(u_p)|\le A_0.                  \tag{5}
$$

For the lower bound, by Koebe growth on $D(u_p,3)$ a sufficiently small derivative would send $D(x_p,2)$ into $D(x_q,1/2)$. Then $h_{x_q}\circ T$ is an inverse of $f^p$ on $D(x_p,2)$ taking $u_p$ to $z$. By agreement at that point it extends the inverse fixing $x_p$ through more than its maximal radius, impossible. For the upper bound a sufficiently large derivative makes $T(D(u_p,1/4))$ contain $D(t,1)$ by quarter. Hence $f^{p-q}$ carries $D(t,1)$ into $D(u_p,1/4)\Subset D(t,1)$. The repelling periodic point $x_p$ there contradicts boundedness of the iterates of $f^{p-q}$ and Cauchy. This proves (5).


## 4. Transporting one mark at each first entry time

Let $1<s<2$ be the exponent in the [ordered family estimate](Packing.md#the-two-packing-estimates). Keep the coordinates from §3 and a point $z$ with $\mathcal M_R(z)>0$. For $4<a<5$ let $n(a)$ be the first $j\ge1$ with $Z_j\in D(t,a)$.
Use dyadic blocks $D/2<n(a)\le D$, $D=1,2,4,\ldots$ up to the first power of two at least $P$. The notation $D$ for the dyadic number and $D(t,a)$ for the disk will be distinguished by arguments. Each block with positive radial length occupies one interval $(a_-,a_+)$ up to endpoints. Let $\ell=a_+-a_->0$. Put
$$
        a'=a_-+\ell/3,\qquad a''=a_-+2\ell/3,\qquad
        v=Z_{n(a')},\qquad \Omega=D(t,a'').
$$
Thus $v$ has margin at least $\ell/3$ in $\Omega$. With $m_{t,D}$ counting indices $i\in(D/2,2D]$ whose marks lie in $\Omega$, we have
$$
             \frac{\mathcal M_R(z)}{P}\,\ell^{2s}
                                \lesssim_\rho m_{t,D}/D .           \tag{6}
$$
This estimate applies separately to every one of the positive intervals.

To prove (6), partition the period range into $O(P/D)$ intervals of at most $n(a'')$ consecutive integers. Work in one nonempty interval and write $p_l$ for the increasing periods of the occurrences at $z$, starting at $p_*$. Write $u_l=f^{p_l}(z)$ and $u_*=f^{p_*}(z)$. Let $U_l$ be the inverse of $G_l=f^{p_l-p_*}$ taking $u_l$ to $u_*$. This includes the identity. All $U_l$ are univalent throughout $\Omega$, since $p_l-p_*<n(a'')$. Moreover $|U_l'(u_l)|\asymp1$ by (5). Let $y_l=U_l(v)$. If $p_l<p_m$ and $y_l\in U_m(\Omega)$, then
$$
       G_m(y_l)=f^{p_m-p_l}(v)\in\Omega .
$$
For fixed $m$, these encounters give distinct indices $n(a')+p_m-p_l$ in $(D/2,2D]$, as $p_m-p_l<n(a'')\le D$. Thus each $U_m(\Omega)$ contains at most $m_{t,D}$ of the earlier points with multiplicity. Greedily color in increasing time so that within each color $U_m(\Omega)$ omits all earlier $y_l$ of that color. This takes at most $m_{t,D}+1\le 2m_{t,D}$ colors.

It remains to bound the size of one color by $C\ell^{-2s}$. Here $v$ may be close to the center if an early critical value lies inside the maximal disks but does not obstruct those branches. When $|v-t|\le2$, all $U_l(v)$ lie within a bounded disk about $t$, with an absolute disk about each contained in $U_l(\Omega)$ by distortion and quarter. Each color has bounded size by ordinary separation. Hence assume $|v-t|>2$.

Now $|y_l-u_*|\gtrsim1$ by lower growth at $u_l$ and $|U_l'(u_l)|\asymp1$. Group the distances $|y_l-u_*|$ dyadically in $A\le |y_l-u_*|<2A$ with $A\gtrsim1$. In the normalized chart $\varphi:\mathbb D\to\Omega$ sending zero to $u_l$, take the radial segment ending at $\varphi^{-1}(v)$. The radial parameter $T(w)=(1+|w|)/(1-|w|)$ at its endpoint is at most $C/\ell$. On this segment take a point $w$ with
$$
                   |U_l(\varphi(w))-u_*|=A/2 .
$$
Ordinary upper growth from zero gives $(1+|w|)/(1-|w|)\gtrsim\sqrt A$. Recenter the disk at $\varphi^{-1}(v)$ by an automorphism and orient a positive radius back towards $w$. The new radial parameter there is exactly $T(\varphi^{-1}(v))/T(w)$, hence at most $C/(\ell\sqrt A)$. We have a univalent chart $\psi_l$ of $U_l(\Omega)$ centered at $y_l$ reaching a point at distance at least $A/2$ from $y_l$ at this parameter.

Partition the annulus into a fixed number of cells of diameter $\le A/1000$. In each nonempty one let $y_0$ denote the first point in time of the chosen color. On every later chart in this cell put $F_l=1000(\psi_l-y_0)/A$. Then $F_l$ is univalent, omits zero and every earlier center after this same normalization, and $|F_l(0)|\le1$. At the indicated parameter $T$ its modulus is at least $499$. Thus $2WT^2\le499$ for constant weight $W=c_1\ell^2 A$ with $c_1$ sufficiently small. The ordered family estimate gives $\sum_l W^s\lesssim1$. This gives at most $C(\ell^2 A)^{-s}$ later charts. The first chart is absorbed since $A\lesssim\ell^{-2}$ by upper growth. For the elementary version, the displacement by $A/2$ in the chart $\psi_l$ forces $|\psi_l'(0)|\gtrsim\ell^2 A^2$ by upper growth. Quarter and omission of earlier centers give ordinary separation at least $c_2\ell^2 A^2$, hence the same count with $s=2$. Summing the geometric bound over $A\gtrsim1$ proves the color estimate and (6).


## 5. Averaging the center and summing the radii

Return to the original spatial units. Let $H=1+\lceil\log_2 P\rceil$ bound the number of time blocks. For $|t-z|<\eta R$, (6) gives bounds $\mathcal M_R(z)/P\le F_R(t)$ depending only on $t$ and the marks at this scale. Use $F_R=0$ when there is no mark of $V_P$ within $2R$ of $t$. Averaging in $t$ and integrating in $z$ gives
$$
 \frac1{P R^2}\int \mathcal M_R(z)\,dm(z)
                \le R^{-2}\int F_R(t)\,dm(t).
$$
Let $r_D=\operatorname{dist}(t,V_D)$, using floors for nonintegral subscripts and infinite distance to the empty set. The interval of block $D$ is $(4,5)\cap(r_D/R,r_{D/2}/R)$ up to endpoints. These intervals have total length one at the centers in question.

Write $\ell_D$ for the radial length of block $D$. If any $\ell_D\ge1/16$, use (6) for a broad interval, costing $O(H)$ for the right side at each scale after integrating centers. Indeed the upper bound can use the sum over all $D$ of $C m_{t,D}/D$ at that scale, and each index lies within $5R$ of centers of area $O(R^2)$. Over all scales the cost is $O(H(L+|\log m_*|))$.

Otherwise remove the outermost occupied interval, the innermost one and the one immediately above the innermost. These cost at most $3/16$ of total width. Every remaining positive interval is interior and
$$
 r_{D/2}-r_D=\ell_D R,\qquad r_D-r_{2D}=\ell_{2D}R .
$$
Indeed $r_{D/2}\le5R$ and $r_{2D}\ge4R$ by the discarded extremes. Here and below take floors on integer time indices. Remove intervals with $\ell_{2D}>8\ell_D$, costing at most $1/8$ of width by summing over successors, and intervals with $\ell_D<1/(4H)$, costing at most $1/4$. The remaining width is bounded below by an absolute positive constant. Multiply (6) by $\ell_D^{1-2s}$ and sum over the retained intervals to give
$$
 F_R(t)=C_\rho\sum_{D\ {\rm retained}}
              \ell_D^{1-2s}\,m_{t,D}/D .
$$

For each index $D/2<i\le2D$ let $v=Z_i$, $A=V_{\lfloor D/2\rfloor}$, $\delta_i=\operatorname{dist}(v,A)$ and
$$
                     g(t)=\operatorname{dist}(t,A)-|t-v|.
$$
The index can be charged in a retained interval only if
$$
 \ell_D R/3\le g(t)\le9\ell_D R,\qquad
             |t-v|\le5R,\quad\operatorname{dist}(t,A)\le5R.
$$
The lower estimate follows from $a_+ - a''=\ell_D/3$. For the upper estimate use $|t-v|\ge r_{2D}$. In particular $0<g(t)\le\delta_i$ by the triangle inequality. Thus duplicate marks from $A$ are never charged.

Assume $\delta_i>0$ from now on. For dyadic $T\le\ell_D<2T$ the possible centers have
$$
 R^{-2}m\{t:\ i\text{ charged at this }D,T,R\}
 \ \lesssim\
     \mathbf1_{\{TR\le3\delta_i\}}\min(1,TR/\delta_i).                \tag{7}
$$
Indeed the disk bound and the indicator are immediate. To see the other factor, square both distances before subtracting. The difference
$$
 h(t)=\min_{b\in A}\big(|t-b|^2-|t-v|^2\big)
$$
is a concave minimum of affine functions. Where the index is charged, $0<h(t)\le180TR^2$. Away from finitely many bisector lines the gradient has norm at least $2\delta_i$, so one coordinate derivative has absolute value at least $\delta_i$. On each line in that coordinate direction the slope is nonincreasing. The part with slope at least $\delta_i$ and $h$ in this range has length at most $180TR^2/\delta_i$. The same holds with slope at most $-\delta_i$. Integrate transversely over the projection of $D(v,5R)$, and use both directions. This proves (7).

At fixed $D,i,T$ the right side of (7) sums to $O(1)$ over dyadic $R$ by a geometric series. Multiply by $T^{1-2s}$ and sum dyadic $T\ge1/(8H)$ at cost $O(H^{2s-1})$. There are $O(D)$ indices of weight $1/D$ per block and at most $H$ blocks. Including the broad intervals gives
$$
 \sum_R\frac1{P R^2}\int \mathcal M_R(z)\,dm(z)
                  \lesssim_{\rho,B} H(L+|\log m_*|)+H^{2s}.
$$
Use the lower image areas in §3, $p>P/2$ phases per cycle and §1. Since $s>1$ we conclude that
$$
          I_P(c)\lesssim_{\rho,B} L^{2s}+L|\log m_*| .               \tag{8}
$$

## 6. Parameter integration, weak multipliers and convergence

By [OrbitMinimum (1)](OrbitMinimum.md), $|\log m_*|\le C L+Y(c)$ simultaneously in $P$, with $Y\ge0$ having a positive exponential moment. Outside $|c|\le2$ one can take $Y=0$. Thus (8) gives (1). The sums are measurable by local continuation of simple repelling points. The radii in §2 were used only at fixed parameters.

In fact we can replace the cutoff $|\mu_C|\ge\rho$ in (1) by **all repellers**. To see this, choose $\rho_0>1$ strictly inside the common multiplier radius in [PeriodTrace §2](PeriodTrace.md#2-all-the-weak-multipliers-together). The number $W$ of cycles with $1<|\mu_C|<\rho_0$ over all periods has a positive exponential moment. Here are details of the dependence on the exponent in the [finite means argument](Periods.md#5-all-finite-means).

For each center $b$ let $s_b=|g'_b(0)|$ for its inverse multiplier chart. By the multiplier polynomial identity, except on a null set $W$ is bounded by a fixed constant times the sum of indicators of $D(b,Cs_b)$ over all centers. Indeed each chart on the closed disk of radius $\rho_0$ lands in this larger disk by the derivative bound. Its valence is bounded uniformly, by normality of $(g_b-b)/s_b$ on a slightly larger disk and nonzero derivative at zero in any limit, as in [Periods §5](Periods.md#5-all-finite-means). The disks $D(b,s_b/8)$ lie in disjoint components by quarter.

For integer $q\ge1$ expand the $q$th power of the sum of indicators and order the $q$ disks by nonincreasing radius, at cost at most $q!$. If they meet, each consecutive pair meets and the intersection area is bounded by the area of the last disk. For a fixed penultimate disk, all possibilities for the last disk have their disjoint inner disks in a fixed dilation of the penultimate one. The sum of the possible last areas is thus bounded by a constant times the penultimate area. This includes repetitions. Iterating and using $\sum_b s_b^2<\infty$ gives $\int_B W^q\,dm\le C_0^q q!$, proving the exponential moment assertion. Combine with (1) for $\rho=\rho_0$ by Cauchy–Schwarz.

Finally use [SquareTail (2)](SquareTail.md) for $|\mu_C|\ge\rho_0$. In a dyadic window the part above $\log|\mu_C|=K\sqrt{P L}$ has inverse square sum $O(P^{-2})$ uniformly for sufficiently large $K$. All $\chi_C$ are bounded above by the escape bound. In the remaining part $\chi_C\lesssim\sqrt{L/P}$, so (1) gives (2) by a geometric series, with the weak cycles covered by $W$.

More precisely let $J(u)=1+\log^+(1/u)$. Both
$$
     \sum_{C:\,|\mu_C|>1}\chi_C^\gamma|\mu_C|^{-2},
 \qquad
     \sum_{C:\,|\mu_C|>1}
      \frac{|\mu_C|^{-2}}
      {J(\chi_C)^{2s+1}(1+\log J(\chi_C))^{1+\epsilon}}
$$
have a positive exponential moment for every $\gamma,\epsilon>0$. Indeed $J(\chi_C)\gtrsim L$ below the cutoff for large $P$. Writing $P=2^j$, the second sum thus costs a constant times $\sum_{j\ge2}j^{-1}(\log j)^{-1-\epsilon}$ times the random supremum in (1), in addition to a bounded term and $W$.


## 7. An unweighted part that tends to zero

For a cycle $C$, let $w(C)$ be the length of the union
$$
     \bigcup_{x\in C}
           [\,\log|x|,\ \log(\mathcal R_x/(4K))\,]
$$
with empty intervals discarded and $K=200$. No point of a repelling cycle is zero. Write $J_P=\min(L,1+|\log m_*|)$. For every $\epsilon>0$ and $1\le q<\infty$ we obtain
$$
 \boxed{\displaystyle
   \left\|
       \sup_{P\ge X}
       \sum_{\substack{P/2<p_C\le P,\ |\mu_C|>1\\w(C)\ge\epsilon J_P}}
                  |\mu_C|^{-2}
   \right\|_{L^q(B,dm)}
                     \longrightarrow0 \qquad (X\to\infty).}          \tag{9}
$$
In particular this includes cycles with $\max_{x\in C}\mathcal R_x/|x|\ge P^\beta$ for any fixed $\beta>0$ and large $P$, taking $\epsilon$ sufficiently small.

For a uniform majorant, use $W$ from §6 for the weak multipliers and [CyclePacking (1)](CyclePacking.md) for the fixed range from $\rho_0$ to $4K$. Discard the cycles of §1 at bounded cost. For every $u$ in the union defining $w(C)$, a point $x$ of the cycle satisfies $|x|\le e^u$ and $\mathcal R_x\ge4K e^u$. The growth estimate in §1 makes it eligible with $a=e^u$. Therefore at each $u$ the inverse square sum for these cycles is bounded by a fixed constant.
All the remaining intervals lie between $\log(m_* /(10K))$ and a fixed upper bound by (3). Integration in $u$ gives
$$
   \sum_{\text{remaining }C}w(C)|\mu_C|^{-2}\lesssim_B 1+|\log m_*|.
$$
Dividing by $\epsilon J_P$ and using §6 gives a majorant $C_{\epsilon,B}(1+W+Y)$ for the supremum in (9). The inverse radii are measurable by the Taylor coefficient formula for the convergence radius of the local inverse germ.

By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), almost every parameter has critical orbit escaping or attracted. At each such parameter the repelling multipliers grow at least exponentially in the period by hyperbolic expansion, as recalled in [Displacement §1](Displacement.md). Thus [SquareTail (2)](SquareTail.md) gives pointwise decay of the full window. Dominated convergence proves (9).

The missing case includes diverging multipliers below the cutoff in §6 whose points allow only a short union of these intervals. The positive logarithmic power in (8) still permits concentration of their mass on shrinking parameter sets.
