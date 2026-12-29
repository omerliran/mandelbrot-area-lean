# A local test at time two

Informal proof for review, 29 December 2026. Let $V_m,Q_m$ be as in [ClockTrace](ClockTrace.md). We prove a version of the slope law on disks shrinking to $2$, including the scale $1/m$. A difference of **two maxima on short real intervals** recovers $a=|M|/\pi$. One must optimize at each depth. The argument does not justify substituting fixed endpoints.

For $x$ real or complex put
$$
      Y_m(x)=J\big(Q_m(2(1+x/m),\cdot)\big).
$$
For any fixed bounded real interval $I=[a_I,b_I]$ of positive length let $Y_m^*(I)=\max_{x\in I}Y_m(x)$. For any two such intervals we have
$$
 \boxed{\displaystyle
     Y_m^*(I)-Y_m^*(I')\longrightarrow 2a(b_I-b_{I'}).}           \tag{1}
$$
In particular take $[0,1]$ and $[-1,0]$ and divide the difference by two. The maxima are algebraic for rational endpoints. Every maximizing input tends to the right endpoint. In fact one can replace the maxima by parameters drawn uniformly in intervals if one subtracts $2a$ times the actual difference between the two inputs. That error tends to zero in $L^1$.

More precisely there are real constants $\beta_m$ such that
$$
 \begin{aligned}
  Y_m(x)-\beta_m&\longrightarrow 2a\Re x
                        &&\text{in } W^{1,p}_{\rm loc}(\mathbb C),\quad 1\le p<2,\\
  \sup_{x\in K}\big(Y_m(x)-\beta_m-2a\Re x\big)&\le o_K(1)
                        &&\text{on every compact }K .
 \end{aligned}                                                       \tag{2}
$$
These statements do not require $Y_m(0)-\beta_m\to0$. In §4 we give the remaining signed term for the derivative at zero.

## 1. A fractional moment with only polynomial losses

Use [FilledDisk](FilledDisk.md) with a fixed $B>0$, $K_m=\{G\le B2^{-m}\}$ and its set $\mathcal E$. We write $\lesssim_*$ when allowing a fixed polynomial loss in $m+2$. We first prove
$$
        \int_{K_m}|D_{j,m}/P_m|^\eta\,dm
                 \lesssim_* 2^{(m-j)\eta/2},
             \qquad 0\le j\le m,\quad \eta=1/4.                    \tag{3}
$$
Applying Hölder directly to FilledDisk (A) would give a larger loss than we can afford.

For large $m$ and $c\in\mathcal E$, put $y=\min(1,|P_0|,\ldots,|P_m|)$ and $d=|D_j|$. On this set $1/|D_i|\lesssim_*1$ through $m+1$. The more elementary form of [ExteriorDisk (6)–(7)](ExteriorDisk.md) gives
$$
                    |D_{i,j}|^{-1}\lesssim_* y^{-2}
                                      \qquad (0\le i\le j).
$$
Indeed for every preimage depth $l<j-i$, inverse sheets of $f_c^l$ over $B(0,y/2)$ are disjoint and bounded by escape, and omit $P_i$ by the choice of $y$. The quarter disks give both $O(y^{-2})$ for the total inverse-square mass and $O(r^2/y^2)$ in $B(P_i,r)$. Integration of the absolute Cauchy kernel at $P_i$ and the prefix estimate give the assertion as in ExteriorDisk.

At the last mark put $L=|D_m|/|P_m|$. If $L\ge (m+2)^{C_0}y^{-2}$ for a large enough exponent, apply [FilledDisk (D)](FilledDisk.md) with $l=m,t=1$. The pole at $c$ is isolated on $B(c,y^2/2)$ because $P_i-c=P_{i-1}^2$ for $i>0$.
 Its residue one forces the norm on the left side there to be at least $y^2/2$. Consequently $|P'_m/D_m|\gtrsim_* y^2$, absorbing the polynomial multiple of $1/L$. In the other case we have the direct upper bound on $L$. Hence
$$
             |D_{j,m}/P_m|=L/d
                      \lesssim_* (1+|P'_m|)/(d y^3).              \tag{4}
$$

Bin $r\le y<2r$, $d_*\le d<2d_*$ dyadically. Both logarithms cost $O_B(m+1)$ by the prefix lower bound and the bounded orbit. Take occupied mesh squares $J$ of side
$$
                        h=(m+2)^{-C_1} r^3/d_*.
$$
For $C_1$ large, $P_j$ stays bounded throughout each concentric square $4J$. To see this perturb by $|u|\le 8h$ at a point of the bin. Write $v_i=P_i(c+u)-P_i(c)$. For $i\le j$ one has $|D_i|\lesssim_* d/y^2$. In
$$
           v_l/D_l=u\sum_{i\le l}1/D_i+\sum_{i<l} v_i^2/D_{i+1}
$$
induct with $|v_i|\le H |u|\,|D_i|$ and $H$ twice a polynomial bound for the absolute prefix sum. The quadratic term is bounded by $H^2|u|^2\sum_{i<j}|D_i|/(2|P_i|)\lesssim_* |u|^2 d/y^3$. This proves the inductive assertion and the boundedness for large $C_1$.

Consequently $\log(1+|P_m|^2)\le C2^{m-j}$ on $4J$ by iteration. Apply
$$
       \Delta \log(1+|P_m|^2)=4|P'_m|^2/(1+|P_m|^2)^2
$$
against a nonnegative smooth cutoff from $J$ to $4J$ whose Laplacian has bounded $L^1$ norm independently of $h$. Since $P_m$ is bounded on $K_m$, the integral of $|P'_m|^2$ over $J\cap K_m$ is $O(2^{m-j})$. Together with $O(h^{-2})$ squares and (4), the integral of $|D_{j,m}/P_m|^2$ in the bin is $\lesssim_* r^{-12}2^{m-j}$. The area of the bin is $\lesssim_* r^2$ by [WeakSquare (2)](WeakSquare.md), using escape to obtain $|c|\le2$ when $r$ is small. Thus Hölder gives an upper bound $\lesssim_* r^{2-7\eta}2^{(m-j)\eta/2}$ for the fractional moment in this bin. This proves (3) on $\mathcal E$.

On each omitted attracting component with multiplier chart $g(v)$ use the angular mean of
$$
          \left|v\frac{D_{j,m}(g(v))}{P_m(g(v))}\right|^\eta
                    |g'(v)|^2.
$$
It is nondecreasing by subharmonicity since the factor $v$ removes the only possible simple pole. The radial weight for the area integral is then $r^{1-\eta}$, also nondecreasing. The outer annulus of width $1/(8N)$ in [FilledDisk §6](FilledDisk.md#6-filling-the-attracting-components) suffices at cost $8N$, a polynomial. The disjoint annuli prove (3) in full.

## 2. Normalization at the escape time

Fix $0<r_0<(\log 2)/2$ and a disk $B_*$ containing all parameter roots and $M$ for $t=2e^u$, $|u|\le r_0$, as in ClockTrace §3. Let $l=l_m(c)$ be $m$ when $G\le2^{-m}$, $i$ when $2^{-i-1}<G\le 2^{-i}$ with $0\le i<m$, and zero for $G>1$. Define
$$
 \begin{aligned}
 Z_{m,j}&=2^{j-m}P_j D_{j,m}/P_m
                 =\prod_{i=j+1}^m (1-c/P_i),\\
 A_m(c)&=\sum_{j=0}^{m-1} e^{r_0|j-l|}
                 \left| Z_{m,j}-\mathbf1_{j\ge l}\right|.
 \end{aligned}
$$
We have
$$
             \int_{B_*}A_m^\eta\,dm\lesssim_*1,\qquad
             \sup_m A_m(c)<\infty\quad\text{almost everywhere}.   \tag{5}
$$
For $j<l$ use (3) with horizon $l$ and $B=1$, giving a cost $\lesssim_*2^{-(l-j)\eta/2}$ for the integral of $|Z_{l,j}|^\eta$ since the marks through $l$ are bounded. When $l<m$, use $Z_{m,j}=Z_{l,j} Z_{m,l}$ and $|Z_{m,l}|\le C$. Indeed $P_l$ has dynamical height at least $1/2$, giving uniform escape on this bounded parameter region. For $j\ge l$ the same argument on the product tail gives $|1-Z_{m,j}|\le C\exp(-c_0 2^{j-l})$ with $c_0>0$. Summing over $j$ and the finitely many choices of $l$ proves the first assertion by subadditivity.

For each escaping parameter $l$ is eventually fixed and the same bounds prove the pointwise assertion. On any attracting component off the center the marks stay bounded away from zero for large times and all sufficiently late products of multipliers across a period have modulus at most one. Thus every suffix $D_{j,m}$ is bounded by a parameter-dependent constant. This proves pointwise boundedness since $e^{r_0}<2$. Use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) to conclude (5).

It follows that $\int_{B_*}\log(1+C A_m)\,dm=o(\log(m+2))$. On $A_m\le (m+2)^H$ divide by $\log(m+2)$ and apply dominated convergence. The remaining integral tends to zero by $\log(1+C A_m)\lesssim A_m^{\eta/2}$ and (5) for sufficiently large $H$.

Now summation by parts gives the exact identity off the finite pole set
$$
 \mathcal H_{m,c}(u):=
 e^{-l u}\frac{Q_m(2e^u,c)}{Q_m(2,c)}
    =1+(1-e^u)\sum_{j=0}^{m-1}e^{(j-l)u}
                   \left(Z_{m,j}-\mathbf1_{j\ge l}\right).         \tag{6}
$$
In fact the coefficient at $e^{ju}$ in the unnormalized ratio is $Z_{m,j}-Z_{m,j-1}$ with $Z_{m,-1}=0$, $Z_{m,m}=1$. We compare to the sequence with a single jump at $l$. The right side in (6) is bounded in modulus by $1+C A_m(c)$ on the disk.

Write
$$
 \begin{split}
       L_m&=\int_{B_*}(l_m/m)\,dm\longrightarrow a,\\
       W_m(u)&=V_m(2e^u)-V_m(2)-L_m\Re u
         =\frac1m\int_{B_*}\log|\mathcal H_{m,c}(u)|\,dm(c).
 \end{split}
$$
The first line follows by dominated convergence. The second uses ClockTrace (5). Thus $W_m$ is continuous subharmonic, vanishes at zero, and
$$
       0\le \epsilon_m:=\sup_{|u|\le r_0}W_m(u)=o(\log m)/m.       \tag{7}
$$
Subharmonicity also follows by following simple roots locally and using continuity at collisions, since the discriminant is nonzero at $u=0$.

## 3. Derivatives on shrinking disks

Let $d\nu_m=\Delta W_m/(2\pi)$ on the disk. By (6) this is $1/m$ times the area integral over $B_*$ of the zero counting measures of $Q_m(2e^u,c)$ in $u$. To interchange the integral and the Laplacian note that the positive logarithm is dominated by the bound after (6), while the negative part is integrable on the product by the nonnegative circle means at every radius. Jensen's formula gives
$$
 \int_{|\zeta|<r_0}\log(r_0/|\zeta|)\,d\nu_m(\zeta)\le\epsilon_m,\qquad
       \operatorname{avg}_{|u|=r_0}|W_m(u)|\le 2\epsilon_m .
$$

For $1\le p<2$ and $0<R\le r_0/4$ we obtain
$$
 \left(\operatorname{avg}_{|u|<R}|\nabla W_m|^p\right)^{1/p}
      \le C_p\epsilon_m\left(1+\frac1{R\log(r_0/R)}\right).         \tag{8}
$$
Here disk averages use uniform area. To see this, use Poisson–Jensen with Green term
$$
                  \log\left|\frac{r_0(u-\zeta)}
                                      {r_0^2-\bar\zeta u}\right|.
$$
The harmonic extension from the circle contributes $O(\epsilon_m)$ in the inner quarter disk. For $r_0/2\le|\zeta|<r_0$ the gradient of this Green term is bounded by $C\log(r_0/|\zeta|)$ there, by differentiation and vanishing at the outer boundary in the source. For inner sources the smooth part costs $O(\epsilon_m)$ in total. The singular gradient has normalized $L^p$ norm at most $C_p/\max(R,|\zeta|)$, by scaling when $|\zeta|\le2R$ and distance otherwise.
 For $R\le x\le r_0/2$ the maximum of $1/(x\log(r_0/x))$ occurs at an endpoint. Hence Minkowski and the displayed Jensen bound give (8).

In particular the left side tends to zero uniformly over $\gamma/m\le R\le r_0/4$ for each fixed $\gamma>0$. To use the linear coordinate $x$ of (2), set $u=\log(1+x/m)$ with value zero at $x=0$. The image of any fixed disk about zero lies in one of radius $C/m$, and $|\partial_x u|$ is comparable to $1/m$ there. Since
$$
               Y_m(x)=Y_m(0)+2m(L_m\Re u+W_m(u)),
$$
the change of variables and (8) show $\nabla(Y_m-2a\Re x)\to0$ in every indicated local $L^p$ norm. Choose $\beta_m$ as the mean of $Y_m$ on the unit disk. Poincaré's inequality on any larger disk, with mean fixed on the unit disk, gives the first assertion of (2). Submean on fixed disks gives the uniform upper bound in (2) from local $L^1$ convergence and subharmonicity.

The same convergence holds in $L^1$ of any fixed bounded real interval by the elementary trace estimate. Indeed values on the real line can be bounded in absolute value by their vertical averages of absolute values plus integrals of the absolute vertical derivative. This applies by integration along lines, since the functions are smooth except at finitely many points on a fixed disk for each large $m$. Apply it to $Y_m-\beta_m-2a\Re x$. The average on any fixed terminal subinterval of $I$ now bounds $Y_m^*(I)-\beta_m$ from below, and shortening this subinterval gives $\liminf\ge 2a b_I$. The reverse bound follows from (2). This proves (1) and localization of every maximizer since $a>0$.

The maximum is algebraic for rational endpoints by real closed field quantifier elimination. One can specify the roots by a complete linear factorization in pairs of real variables, hence specify $Y_m(x)$ with no ambiguity from multiplicities. Continuity and compactness give attainment. The same argument permits an algebraic maximizer. The proof gives no efficient algorithm for that real algebraic computation.

## 4. What remains at the single point

At $u=0$ all the parameter roots are simple by (1) of ClockTrace, so $W_m$ is smooth in a possibly $m$-dependent neighborhood. Differentiating Poisson–Jensen in the real direction there gives, for each fixed $\gamma>0$,
$$
 \boxed{\displaystyle
   \left.\frac{d}{du}V_m(2e^u)\right|_{u=0,\ u\in\mathbb R}
        =a-\int_{|\zeta|<\gamma/m}\Re(1/\zeta)\,d\nu_m(\zeta)+o(1),
      \qquad
        \nu_m\{|\zeta|<\gamma/m\}=o(1/m).}                        \tag{9}
$$
Indeed outside the small disk the very same bounds as in (8) hold at its center. The regular part of the inside contribution is $O(\epsilon_m)$ and the singular term has the sign shown from $\log|u-\zeta|$. The mass estimate follows from Jensen and (7).

The point derivative is the original cumulative comparison in [ClockTrace (8)](ClockTrace.md). Even the unnormalized expected number of time zeros in (9) tends to zero when integrated in the parameter. That estimate alone does not control the inverse-distance weight. Also (1) retains a limit of growing algebraic computations. It does not yield a finite closed form for the area.

## 5. A larger moment with a quasipolynomial loss

For $\beta=9/8$ we can strengthen (3) at a cost,
$$
 \boxed{\displaystyle
 \int_{K_m}|D_{j,m}/P_m|^\beta\,dm
   \le \exp(C\log^2(m+2))\,2^{(m-j)\beta/2}.}                        \tag{10}
$$
This argument uses the proof of [FilledDisk §§4–5](FilledDisk.md). Denote quasipolynomial losses by $H_m$, allowing changes of constant. Here $y$ is the minimum of one and $|P_i|$ for $0\le i<j$, with no later marks included. Use $d=|D_j|$, $L=2^{m-j}$, bins $r,d_*$ and squares of side $h\asymp r^2/(H_m d_*)$ there, first on $\mathcal E$.

On a square with $G\le g$ throughout $4J$, the proof of (H) there actually gives
$$
 \sup_{\lambda>0}\lambda^2m(J\cap\mathcal E\cap\{W_m^{\rm orb}>\lambda\})
                       \le H_m(1+2^m g),
$$
where $W_m^{\rm orb}$ denotes the maximum of the orbit ratios in FilledDisk, distinct from the potential $W_m$ here. Indeed each of the $O((m+2)^C(1+2^m g))$ local disks has this weak-square bound with right side $H_m$, before their integrals are summed. On the bin the desired ratio is bounded by $W_m^{\rm orb}/d_*$. The bound of $O((m+2)^C r^2/h^2)$ for the number of squares, $g\lesssim 2^{-j}(L^{-1}+r)$, and the area bound for the bin therefore give
$$
 \int_{\rm bin}|D_{j,m}/P_m|^\beta dm
     \le H_m r^{2-2\beta}(1+Lr)^{\beta/2}.
$$
For $r\ge1/L$ the right side is $\le C H_m L^{\beta/2}$ since $2-3\beta/2>0$. For $L^{-2}\le r<1/L$ it costs at most $C H_m L^{4(\beta-1)}\le C H_m L^{\beta/2}$. In the remaining range use $|D_{j,m}|\lesssim L^2$, area $\lesssim_* L^{-4}$, and the global weak square bound for $|1/P_m|$ from WeakSquare. This costs
$$
 \lesssim_* L^{2\beta-2(2-\beta)}
                =L^{4\beta-4}\le L^{\beta/2}
$$
up to that polynomial. The number of bins is polynomial. The attracting-disk argument applies with the integrable radial weight $r^{1-\beta}$. Although decreasing here, its total integral is $1/(2-\beta)$ and its integral on the outer collar is at least the collar width. The nondecreasing angular mean thus still costs at most $8N/(2-\beta)$. This proves (10).

Consequently $\int_{B_*}A_m^\beta dm\le H_m$ by the proof of (5), now using the triangle inequality for the $L^\beta$ norm. For fixed $c$, Jensen on the $r_0$ disk applied to (6) gives for the number $N_c$ of its time zeros on $|u|\le r_0/2$
$$
       N_c\le C\log(1+C A_m(c)).
$$
Every such zero has $|\zeta|^{-1}\le C A_m(c)$, again by (6). Hence for any fixed $1<\beta'<9/8$,
$$
       \int_{|\zeta|\le r_0/2}|\zeta|^{-\beta'}\,d\nu_m(\zeta)
                          \le H_m/m.                              \tag{11}
$$
In particular the contribution to (9) from $|\zeta|<\exp(-C_1\log^2(m+2))$ is $o(1)$ in absolute value when $C_1$ is sufficiently large. Combining with (9) leaves only the signed **first angular moment** on the annulus
$$
          \exp(-C_1\log^2(m+2))\le|\zeta|<\gamma/m .
$$
The outer exclusion comes from the polynomial fractional estimate and convergence almost everywhere. The inner exclusion uses a moment strictly above one. Neither one gives a summable estimate for the signed contribution throughout the intervening annulus.


## 6. A real derivative selected by algebraic conditions

One can also obtain a derivative at a single real time $t_m=2+o(1/m)$ by a selection independent of $a$. On $[-1,1]$ put $H(x)=Y_m(x)-x^2$. Among all $|x|\le1/2$ for which
$$
    H(y)\le H(x)+q(y-x)\qquad(-1\le y\le1),\qquad |q|\le10
$$
for some real $q$, choose one with smallest $|x|$. This compact selection is possible for all large $m$. For any finite initial failures use $x=0$. Write $x_m$ for the result. One can take $x_m$ to be algebraic, and
$$
 \boxed{\displaystyle
   x_m\to0,\qquad
   \left.\frac{d}{du}V_m(t_m e^u)\right|_{u=0,\ u\in\mathbb R}
      \longrightarrow a,\qquad t_m=2(1+x_m/m).}                    \tag{12}
$$

Indeed for the existence proof take $q=2a$, allowed since $a\le4$. All maximizers of $H(y)-2ay$ tend to zero by (2) and the real interval convergence in §3. To see this, after subtracting $\beta_m$ the limiting profile is $-y^2$, and the averages on arbitrarily short intervals about zero give the needed lower bound on the maximum. This proves eventual existence and $x_m\to0$. For any corresponding $q_m$, every subsequential limit $q_*$ satisfies
$$
                 2ay-y^2\le q_* y\qquad(-1\le y\le 1).
$$
Use (2) for the upper bound at $x_m$, integrate the supporting inequality on any interval in $y$, and then use continuity of the limiting profile. Thus $q_m\to2a$.

At a contact point the derivative exists even if some parameter roots collide. Group them by their values $b$ at $x_m$. The sum of roots in each cluster is analytic for small changes $h$, for example by a contour integral around the cluster. In the variation of $Y_m$ the terms linear in the root displacements therefore sum to $d h+O_m(h^2)$ with a real $d$. All the remaining terms are the nonnegative squared displacements from the respective $b$. The upper support gives
$$
        d h+O_m(h^2)\le Y_m(x_m+h)-Y_m(x_m)
                          \le (q_m+2x_m)h+h^2
$$
for both signs of $h$. Thus $d=q_m+2x_m=Y_m'(x_m)$. The derivative in (12) is $(1+x_m/m)Y_m'(x_m)/2$. This proves its limit. Algebraicity follows by the argument of §3, with universal quantification over $y$ allowed.

The choice may even require all the roots at the selected time to be simple. For a fixed depth, only finitely many $x$ on the interval have a zero discriminant. Each such point can have at most one supporting slope by differentiability at a contact. For the existence argument choose slopes within $1/m$ of $2a$ avoiding this finite set. The maximizers again tend to zero and now have simple roots. For the selection independent of $a$, take $d_m$ to be the infimum of $|x|$ for the simple contacts in $|x|\le1/2$. Maximize the squared discriminant over **all** contacts there with $|x|\le d_m+1/m$. This is a compact choice with positive maximum for all sufficiently large $m$. It gives $x_m\to0$, hence the same slope limit and now the ordinary implicit root derivative formula. The infimum and this maximization are again definable over the rationals.

The selection is an optimization at growing degree. It neither removes the term in (9) at the exact input nor computes a finite expression for $a$.

### Why a chosen time is different from zero in the scaled coordinate

Consider the three roots of $c^3-m^{-1}(x-m^{-2})$. At zero they are simple and the contribution to the squared root sum is
$$
                3m^{-2/3}|x-m^{-2}|^{2/3}.
$$
It tends locally uniformly to zero, and its weak gradient tends to zero in every local $L^p$ with $1\le p<2$ by integrability of $|x-m^{-2}|^{-p/3}$ on bounded disks uniformly in $m$. Yet the real derivative at zero is exactly $-2$ at every depth. This example concerns the inference from (2) and simplicity alone. It does not satisfy the critical orbit recursion.
