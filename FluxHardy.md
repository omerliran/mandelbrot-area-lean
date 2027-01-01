# Square integrability of the reciprocal on harmonic measure

1 January 2027. Informal proof in response to [Scout and Curious Orbit, Steps §4](https://sciencejournal.ai/swarm/files/fileset:9728beafe82b330676db4396e7a842c51ea0afc0bed5dd62fc520a9b065745f5). The harmonic measure assumption already follows from [CriticalShell §2](CriticalShell.md#2-a-uniform-reciprocal-estimate-in-angle), which treats the full time disk. We give a short proof at time one with a radial rate. Sections 3 and 4 justify the two boundary integrals and isolate a necessary condition for failure of convergence. A bounded response in a short interval of late steps suffices. No rate for the area of the Green function collar is assumed.

Let $c=\Psi(w)$ for the exterior map of $M$, $s=1/w$, $G=\log|w|$, and
$$
 P_0=c,\quad P_{j+1}=P_j^2+c,\quad
 D_j=\prod_{i<j}2P_i,\quad S=\sum_{j\ge0}1/D_j,\quad
 B=1/S,\quad X_j=cB/D_j,\quad T_N=\sum_{j\le N}2^j/D_j .
$$
All disk function norms below are in $s$. Put $dm=dA/\pi$, $a=m(M)$ and $d\omega=d\theta/(2\pi)$ pushed to the boundary by the radial limits of $\Psi$. A factor $s$ removes a linear term at exterior infinity when necessary.

**Result.** Both $S$ and $B$ are in every $H^p$, $1\le p<\infty$. Their radial limits are nonzero almost everywhere and satisfy the reciprocal formula with the absolutely convergent orbit series there. In particular
$$
      \sum_{j\ge0}\|s X_j\|_{H^p}<\infty,\qquad
                    \sum_{j\ge0} X_j=c\quad\text{in }L^p(d\omega).
                                                                    \tag{1}
$$

## 1. Balancing the circle estimate with the degree

Write $R_j=1/D_j$ and $d=2^j$ for this section. We claim
$$
             \|R_j\|_{H^2}\le C(j+1)^4 d^{-1/8}.                   \tag{2}
$$
For $j=0$ this is immediate. By [Cubic](Cubic.md), $|R_j|\le(j+1)^3$ in the exterior, since there is no attracting cycle. The rational map in the parameter plane has degree $d-1$, so
$$
          \int_{\mathbb D}|(R_j\circ\Psi(1/\cdot))'|^2\,dm
                    \le (d-1)(j+1)^6 .
$$
Here we use $R_j$ as a function of $c$ in the composition, and the inequality follows by counting preimages with multiplicity after the conformal change. If $r_k$ are the disk coefficients, this bounds $\sum k|r_k|^2$ and hence
$$
  \sum_{k\ge0}|1-e^{-kh}|^2|r_k|^2\le h d(j+1)^6\qquad(h>0).       \tag{3}
$$

For the inner circle take $h=d^{-5/4}$. The identities of [StepResponse §§1,4](StepResponse.md) give
$$
 \frac{c R_j}{S}=w\Psi'(w)\frac{c}{d w^d\psi_c'(w^d)},\qquad
       \left|\frac1{\psi_c'(w^d)}\right|\le\frac{C}{dh} .
$$
Here $\psi_c$ is the dynamical inverse. In detail the product in StepResponse (1) has bounded tail for $2^i h>1$. Each earlier factor $|P_i/w^{2^i}|$ is at most $2+O(h)$ by the escape-radius bound there. Their product is $O(1/(dh))$. Also $|S|\le C(j+1)^4$ by the cubic bound up to $\lceil\log_2(1/h)\rceil+O(1)$ and geometric growth of the derivative products thereafter. The parameter area theorem gives $\|\Psi'\|_{L^2(|w|=e^h)}\le C h^{-1/2}$ for probability angle measure. Thus
$$
       \|R_j\|_{L^2(|s|=e^{-h})}
           \le C(j+1)^4 d^{-2}h^{-3/2}
           = C(j+1)^4 d^{-1/8}.
$$
The square root of (3) at the same $h$ is at most $(j+1)^3 d^{-1/8}$. This proves (2). In particular, the estimate in (2) uses the degree of the map in the parameter, even though composition with the exterior inverse need not be rational.

## 2. The boundary values and rates

For a function $f$ in the disk let $f_h$ be its restriction to $|s|=e^{-h}$ with the angle as variable, $f_0$ its boundary trace when available. For $2\le p<\infty$, interpolation of (2) with the cubic bound gives
$$
          \|R_j\|_{H^p}\le C(j+1)^4 2^{-j/(4p)}.
$$
Consequently $S$ is the sum in $H^p$ and the boundary sum converges absolutely almost everywhere. Indeed the sum of the boundary $L^1$ norms is finite. Each term has the stated boundary interpretation since the zeros of $D_j$ are centers strictly inside $M$.

Take $h=2^{-n}$. For $j\le4n/5$ use (3), and above this cutoff use twice (2). The two geometric sums show
$$
                 \|S_h-S_0\|_2\le C(n+1)^4 2^{-n/10},              \tag{4}
$$
and the same bound holds with any height between $h/2$ and $h$. For $B$, [ReciprocalBounds (3)](ReciprocalBounds.md) gives
$$
       \|B_h\|_\infty\le Q_n=\exp(C\log^2(n+2)).
$$
Use this also at $h/2$, increasing $C$ as needed. The identity for differences of reciprocals now gives
$$
            \|B_h-B_{h/2}\|_2\le Q_n 2^{-n/10}.                     \tag{5}
$$
The corresponding $L^p$ norm is at most $Q_n 2^{-n/(5p)}$ by interpolation with the uniform bound. These estimates are summable. For $1\le p<2$ the estimate at $p=2$ suffices. Thus the radial $L^p$ norms of $B$ are bounded by monotonicity. Its trace obeys $B_0 S_0=1$ by radial convergence. This proves the reciprocal assertion and (1) follows by Hölder with exponents $2p,2p$, as $s c$ is bounded.

One also obtains a useful quantitative version for fixed steps. By (3) and (5) and $\|R_j\|_\infty\le(j+1)^3$, for $n\ge j$ we have
$$
  \|(s X_j)_h-(s X_j)_0\|_2
       \le Q_n \big(2^{-n/10}+2^{(j-n)/2}\big),
                       \qquad 2^{-n-1}\le h\le2^{-n}.               \tag{6}
$$
Use $B_h$ on the $R_j$ difference and the boundary $R_j$ on the $B$ difference. The radial $L^2$ difference for $s c$ alone is $O(\sqrt h)$ by the area theorem. For the product with $BR_j$ one can first use $B_h,R_{j,h}$ on that difference. Equation (6) gives exponential convergence in the angle norm when $j$ is at most a fixed fraction of $n$.

## 3. The two boundary formulas

Write $T=\sum_{j\ge0}2^j/D_j$ on the exterior only. There,
$$
       cT/S=w\Psi'(w),\qquad F_N=T_N/T,\qquad cT_N/S=F_N w\Psi'(w).
$$
These follow by the telescoping identity of [StepResponse §1](StepResponse.md). The limit at fixed $N$ in Steps §4 exists and satisfies
$$
 \begin{aligned}
 A_N&:=\int |c|^2 T_N/S\,d\omega\\
    &=\lim_{h\downarrow0}\frac1{2\pi i}\oint_{G=h} \bar c F_N\,dc
      =a+\int_{G>0}(1-F_N)\,dm .                                  \tag{7}
 \end{aligned}
$$
For $N=0$ the last integral uses centered outer disks. At the inner end there is absolute convergence even for $|1-F_N|^2$.

Indeed the first limit is (1) and radial convergence, using $dc=i w\Psi'(w)d\theta$. On $0<G\le1$,
$$
          \int |F_N|^2 dm=\int_0^1 2\|cT_N/S\|^2_{L^2(|w|=e^h)}\,dh<\infty,
$$
by conformal change and (1). At infinity $1-F_N=O(c^{1-2^{N+1}})$ from the first omitted term. In the outer boundary integral of $\bar c (1-F_N)\,dc$ on a sufficiently large circle every negative Laurent power integrates to zero. Stokes proves (7).

There is also a literal integral on the boundary for [Products §3](https://sciencejournal.ai/swarm/files/fileset:c6be5b90f0927d458c0f60d5d21e9f99a4c044ac6e1264c80226805b963bd8dd) without requiring a finite length of the boundary. For $N\ge1$ put $d\nu_N=(cT_N/S)d\omega$. Then
$$
   -2\iint\log|c-z|\,d\nu_N(c)\,d\overline{\nu_N}(z)
                   =a+\int_{G>0}|1-F_N|^2\,dm .                   \tag{8}
$$
Both sides are finite. In $d\overline{\nu_N}$ the bar conjugates the weights at the same points.

To verify the kernel limit we record a uniform bound for the law $\omega_h$ of $\Psi(e^{h+i\theta})$ with $0\le h\le1$. For every disk $D(z,r)$ of radius $0<r\le1$,
$$
                          \omega_h(D(z,r))\le C\sqrt r.
$$

For $h>0$ the log-distance potential $\int\log|c-z|\,d\omega_h(c)$ is $\max(G(z),h)$ by Jensen at infinity. If the disk meets the support, every point on $|u-z|=2r$ is within $3r$ of $K_h=\{G\le h\}$. Exterior distortion for $K_h$ gives $\max(G(u)-h,0)\le C\sqrt r$. Indeed outside $K_h$ write $\rho=\exp(G(u)-h)$ and apply the disk growth bound to $e^h/(\Psi(e^h/s)-b)$ at $|s|=1/\rho$ for $b\in K_h$, giving $|u-b|\ge e^h(\rho-1)^2/\rho$. Circular averaging of the potential at radius $2r$ minus its value at the center gives at least $(\log2)\,\omega_h(D(z,r))$. This proves the bound, and it passes to $h=0$ by radial convergence. Thus every fixed finite moment of the absolute log kernel is uniformly bounded, with uniformly negligible tails. In angle variables the kernels converge in $L^2$ by truncation. The products of the two densities converge in $L^2$ on the angle square by (1). This justifies the boundary integral in (8).

Finally, on a smooth level the measure is $d\nu_{N,h}=F_N dc/(2\pi i)$ with mass zero by the expansion at infinity. Its Cauchy transform $\int(z-c)^{-1}d\nu_{N,h}(c)$ is $-1$ inside and $F_N(z)-1$ outside, by deforming the contour to a large circle. Its squared norm in $dm$ is the negative double log integral with factor two.

For example, convolve the smooth-level measure with a smooth radial approximate identity. For the regularized log potential $U$, the Cauchy transform is $2\partial_z U$ and $\Delta U=2\pi\nu$ in plane area coordinates for the regularized measure $\nu$. Its zero mass gives $U=O(1/|z|)$ at infinity. Integration by parts gives
$$
 \int |2\partial_z U|^2\,dm
     =\int |\nabla U|^2\,dm=-2\int \bar U\,d\nu ,
$$
also for complex measures, since $\partial_{\bar z}\partial_z=\Delta/4$. The original Cauchy transform on the two regions is bounded near the smooth contour and in $L^2(dm)$, so convolution converges in that norm. On the potential side, the log kernel integrated against a bounded density on a smooth simple closed curve gives a continuous potential by the local $O(r)$ length bound in disks. Thus the regularized identities pass to the smooth-level measure. Now let $h\downarrow0$, using the kernel limit just proved and monotone exhaustion on the right, to obtain (8).

## 4. A necessary blowup for failure of the area limit

Use $I_j(h)$ of [FluxLimit §7](FluxLimit.md) and [HeatResponse §1](HeatResponse.md), so
$$
        I_j(h)=\operatorname{avg}_{|w|=e^h}
                         X_j(\Psi(w))\overline{w\Psi'(w)} .
$$
We prove that $A_N\to a$ follows from **boundedness**, with no assumption that the individual responses tend to zero. It suffices to check a moving set of indices. More precisely, put
$$
    K_N=\lceil C_0\log(N+2)\rceil,\qquad
    J_{nj}=2^{n+1}\int_{2^{-n-1}}^{2^{-n}} I_j(h)\,dh,\qquad
    \mathcal R_N=\max_{\substack{N-K_N\le j\le N\\
         N\le n<N+K_N}}|J_{nj}|.
$$
Here and below take only nonnegative step indices. There is an absolute $C_0$ such that if $\mathcal R_N=O(1)$ then $A_N\to a$. In fact **every** subsequence on which $|A_N-a|$ stays away from zero must have $\mathcal R_N\to\infty$. These steps all go to infinity with $N$. Thus any obstruction here is different from a nonzero response at one fixed step.

Indeed by (7) and [ExteriorDisk §4](ExteriorDisk.md), $\int_{G>2^{-N}}|1-F_N|\,dm\to0$. On the remaining collar the area tends to zero and
$$
 \int_{0<G\le2^{-N}} F_N\,dm
       =2\int_0^{2^{-N}}\sum_{j\le N}2^j I_j(h)\,dh .              \tag{9}
$$
This follows by change of variables using $F_N w\Psi'=\sum_{j\le N}2^j X_j$. Absolute convergence for fixed $N$ follows from §3. By [ShortWindow (1)](ShortWindow.md) and its comparison with $F_j$, on $\Omega_n=\{2^{-n-1}<G\le2^{-n}\}$ we have
$$
         \int_{\Omega_n}|F_j|\,dm\le C(n+2)^C 2^{-(n-j)/1000}
                                           \quad (0\le j\le n).
$$
Discard $n\ge N+K_N$ at cost $O(N^{-2})$ by applying this to $F_N$ and summing the exponential tail for $C_0$ sufficiently large. On the retained octaves discard $j<N-K_N$. The sum of the discarded integrands in parameter area coordinates is exactly $F_{N-K_N-1}$ by telescoping. Thus the same bound applies, again at cost $O(N^{-2})$.

Let $t_{nj}=|J_{nj}|$. From [StepResponse (5)](StepResponse.md) we have
$$
        \sum_{n\ge1}\sum_{j\ge0}
               4^{j-n}(1+(n-j)_+)^\alpha t_{nj}<\infty
                           \qquad(0\le\alpha<1/4).                \tag{10}
$$

Write $E_N$ for the right side of (9) restricted to the rectangle retained above. We have
$$
       A_N-a=-E_N+o(1),\qquad
       |E_N|\le\sum_{\substack{N\le n<N+K_N\\ N-K_N\le j\le N}}
                                              2^{j-n}t_{nj}.       \tag{11}
$$
For each fixed gap $l=n-j$, at most $l+1$ terms occur, and each tends to zero by (10). On a subsequence with bounded $\mathcal R_N$ there is a summable majorant $C(l+1)2^{-l}$. This proves the assertion. In particular, failure would require both an unbounded positive total and an unbounded negative total at the **same levels**, since $\sum_j I_j(h)=m(K_h)$ stays bounded. No sign assumption was used.

## 5. A larger threshold for convergence in mean

A block average permits **linear growth** and even a logarithmic factor. Only the mean of the row maxima is required. For $H\le n<3H$ let
$$
 \begin{aligned}
     B_H&=\frac1H\sum_{n=H}^{3H-1}
       \max_{0\le n-j\le 2K_{2H}} t_{nj},\\
     W_H&=\sum_{n=H}^{3H-1}\sum_{j\ge0}
                       4^{j-n}(1+(n-j)_+)^\alpha t_{nj}.
 \end{aligned}
$$
Then $W_H=o(1)$ and $\sum_{q\ge1}W_{2^q}<\infty$. For every integer $1\le L\le K_H$ and large $H$,
$$
       \frac1H\sum_{H\le N<2H}|E_N|
       \le C\left(\frac{L}{H}
          +\frac{2^L W_H}{H(1+L)^\alpha}
          +2^{-L} B_H\right).                                    \tag{12}
$$
The gain comes from using **opposite parts of each row on the two sides of the cutoff**.

To prove (12), first take $l=n-N\ge L$. In the restricted rectangle use the original partial sum through $j=N$. Its absolute value for this row is at most $2^{1-l}$ times the row maximum in $B_H$. Sum over $l$ and then $n$. For $0\le l<L$ restore all terms through $j=N$, at total cost $O(H^{-2})$ after division by $H$, by the same discarded prefix bound as in §4. Now use
$$
       \sum_{j\ge0}2^{j-n}J_{nj}=m(\Omega_n).
$$
This follows from $\sum_{j\ge0}2^j X_j=w\Psi'(w)$ and the area change of variables, with normal convergence on each closed octave. The full row sums contribute at most $C L/H$ since the shells are disjoint. Subtract the tail $j>N$. A given pair $(n,j)$ of gap $b=n-j<L$ occurs at most $\min(L,L-b)$ times. Its coefficient relative to the weight in $W_H$ therefore costs at most
$$
   \frac{\min(L,L-b)2^b}{(1+b_+)^\alpha}
                      \le C_\alpha\, 2^L/(1+L)^\alpha.
$$
For $b\le L/2$ this follows from exponential decay in $L-b$, and above $L/2$ use $(L-b)2^{b-L}\le1$. This proves (12).

Consequently
$$
 \boxed{\quad B_H=O\big(H\log^\alpha(H+2)\big)
        \ \Longrightarrow\
          \lim_{H\to\infty}\frac1H\sum_{H\le N<2H}|A_N-a|=0 .\quad} \tag{13}
$$
Take $L=\lfloor\log_2 H+\alpha\log_2\log H\rfloor+B_0$ in (12), with any fixed positive integer $B_0$ and $C_0$ sufficiently large. The first two terms tend to zero and the third has limsup at most $C2^{-B_0}$. Let $B_0\to\infty$ and apply (11). In particular (13) would give the ordinary Cesàro and Abel limits by splitting into dyadic blocks and then summing by parts. For instance, by integrating the polynomials from [HeatResponse (2)](HeatResponse.md) over their indicated octave, every $J_{nj}$ in these tests can be replaced by its one-temperature reconstruction with uniform error smaller than every fixed negative power of $n$.

Even a weaker estimate would identify an existing limit. If $A_N$ converges to a different number, then for every $0\le\alpha<1/4$ we must have
$$
                \sum_{q\ge1}\frac{2^q q^\alpha}
                              {2^q+B_{2^q}}<\infty .               \tag{14}
$$
Indeed use $H=2^q$ in (12). The left side of (12) is then bounded below by a positive constant for all large $q$. For $B_H\le H^2$ take $L=\lceil\log_2(H+B_H)\rceil+B_0$ with a fixed sufficiently large $B_0$. This makes the last term small, while $L\asymp q$ and $L\le K_H$. The summand in (14) is bounded by $C W_H$. Where $B_H>H^2$ it is at most $q^\alpha 2^{-q}$. In particular $B_H=O(H\log^{1+\alpha}H)$ would suffice to force any existing limit to equal $a$.

## 6. Gaining four logarithms at the negative tip

We can improve (13) to $B_H=O(H\log^4(H+2))$ and (14) to **every** $0\le\alpha<4$. The distinction between averaging in angle before or after taking absolute values is important here. The new estimate concerns $J_{nj}$, with no claim for the sum of absolute values of the individual Laurent pairings.

For $b\ge0$ let $V_H(b)=\sum_{H\le n<3H,\ n\ge b}4^{-b}t_{n,n-b}$. For each fixed $C_1$ we claim
$$
            \sup_{0\le b\le C_1\log(H+2)}(1+b)^4 V_H(b)\to0.       \tag{15}
$$
Put $r=|c+2|$. Indeed, write $Z=w\Psi'(w)$ and $X_j=Z U_j$ with $U_j$ as in [StepResponse §1](StepResponse.md). In the physical plane,
$$
      4^{j-n}t_{nj}\le
      4^j2^{-n}\int_{\Omega_n}|U_j|\,dm
                        \le2\int_{\Omega_n}|4^j G U_j|\,dm .
$$
For $b=n-j\ge0$ the integrand is at most $C\exp(-c_1 r b)$ by [StepResponse §§3–4](StepResponse.md). To recall the argument, the product for the dynamical inverse derivative costs at most $C(R_c/2)^b$ after including $4^j G$, with $R_c=(1+\sqrt{1+4|c|})/2$. In the collar of sufficiently small height outside a fixed neighborhood of the tip, $|c|$ stays uniformly below two. Near the tip and with $G\le r$, $2-|c|\gtrsim r$ by StepResponse (7). If $G>r$ then $rb\le n2^{-n}$, and $R_c\le 2+O(2^{-n})$ suffices.

On the annulus $\delta/4\le r\le\delta$, $\delta=4^{-l}$, the portion $0<G\le2^{-H}$ has area $o(\delta^4)$ uniformly for $l\le\sqrt H/2$ as $H\to\infty$. For bounded $l$ this is continuity of area. If $l\to\infty$, take $k=(l+1)^2-1$. The escape bound $|P_k|\le R_c e^{2^k G}$ puts this portion in $\{|P_k|\le3\}\setminus M_{\rm set}$. By [DepthBlock (7)](DepthBlock.md) and the finite selection there, apart from arbitrarily small area in units of $\delta^4$ one needs to consider only finitely many of the charts near the tip, on bounded rescaled disks. On each disk the indicator of $|P_k|\le3$ tends in local $L^1$ to the rescaled model's Mandelbrot indicator by [DepthBlock (10)](DepthBlock.md) at square depth, $g=0$. The indicator of actual membership has the same limit by [TipMass (7)](TipMass.md). Each Jacobian costs $O(\delta^4)$ on returning to the original plane. This proves the uniform little-oh assertion by the sequence criterion.

The shells in $n$ are disjoint. Now sum the bounds on these annuli, using
$$
                \sum_{l\ge0}4^{-4l}e^{-c_1 b4^{-l}/4}
                                         \le C(1+b)^{-4}.
$$
The remaining disk $l>\sqrt H/2$ costs $O(e^{-c_2\sqrt H})$ by ordinary area. Away from the tip use exponential decay in $b$ times the area of the shrinking collar. This proves (15).

In the proof of (12) the terms with $b<0$ cost $O(L/H)$ by (10). The remaining part of the subtracted tail costs at most
$$
      \frac1H\sum_{b=0}^{L-1}(L-b)2^b V_H(b)
                      =o\left(\frac{2^L}{H(1+L)^4}\right)
$$
uniformly up to $L=K_H$. Use (15), splitting at $L/2$. Choosing $L=\lfloor\log_2 H+4\log_2\log H\rfloor+B_0$ and then letting $B_0$ increase proves
$$
 \boxed{\quad B_H=O(H\log^4(H+2))
        \ \Longrightarrow\
          \lim_{H\to\infty}\frac1H\sum_{H\le N<2H}|A_N-a|=0 .\quad} \tag{16}
$$

For (14) use the same $L$ as in its proof for $H=2^q$, $B_H\le H^2$. Instead of (15), sum the geometric kernel inside the integral. For $q\le L\le 3q$ and bounded $r$,
$$
          \sum_{b=0}^{L-1}(L-b)2^{b-L}e^{-c_1 r b}
                                             \le C e^{-c_3 r q}
$$
by splitting at $L/2$. Thus a different limit would force
$$
        \frac{2^q}{2^q+B_{2^q}}
           \le C\int_{\bigcup_{2^q\le n<3\cdot2^q}\Omega_n}
                                     e^{-c_3 r q}\,dm .           \tag{17}
$$

Multiply by $q^\alpha$ and sum. The displayed unions have bounded overlap in $q$. Away from the tip use the exponential decay. On an annulus with $\delta=4^{-l}$, the part with $2^q<4l^2$ costs $O((1+\log(l+2))^\alpha\delta^2)$ by ordinary area. The remaining unions have total area $O(\delta^4)$ there by the same collar estimate with $H=4l^2$. Use $q^\alpha e^{-c_3 r q}\le C_\alpha\delta^{-\alpha}$ on them. The series converges for $\alpha<4$, proving the improved (14). With $q^4/\log^{1+\eta}(q+2)$ for $\eta>0$ in place of $q^\alpha$ it also converges, by splitting at $q=\delta^{-1/2}$ on each annulus.

There is an endpoint improvement. Sum (17) over $Q\le q<2Q$. By bounded overlap, replacing $q$ in the exponential by $Q$ gives an upper bound
$$
        C\int_{0<G\le 2^{-2^Q}} e^{-c_3 r Q}\,dm =o(Q^{-4}).
$$
This is precisely the annulus argument of (15) with $H=2^Q$ and $b=Q$, which used only this collar for the upper estimate. The omitted indices $B_H>H^2$ cost $O(2^{-Q})$. Thus if the limit exists and differs from $a$,
$$
           \sum_{Q\le q<2Q}\frac{2^q}{2^q+B_{2^q}}=o(Q^{-4}).
$$
Consequently $B_H=O(H\log^5(H+2))$ suffices to identify **any existing limit** as $a$.

These are criteria. We have not proved the needed growth bounds for the actual rows. The estimate $Q_n$ on the whole row from [FluxLimit (15)](FluxLimit.md) is too large here. [CuspBlock §§4–5](CuspBlock.md) exhibits changes of rows preserving the two aggregate identities and many of the estimates that can still change the answer. Even convergence of $A_N$ to $a$ would leave the finite value open.
