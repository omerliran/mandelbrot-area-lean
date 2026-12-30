# Green functions between attracting components of the critical lemniscates

Informal proof for review, 30 December 2026. Write $f_c(z)=z^2+c$, $P_n(c)=f_c^n(c)$ and $dm=dA/\pi$. Use
$$
        V_n=\{ |P_n|<4\},\qquad
        g_n=g_{V_n},\qquad
        u_U(b)=\int_U g_U(z,b)\,dm(z)
$$
for the filled lemniscate, the positive Green function and the torsion function of a bounded simply connected domain. The Green function has singular part $-\log|z-b|$. We extend it by zero off its domain. Each $V_n$ is a simply connected domain by [the connected sublevel argument](DerivativeList.md#1-two-exterior-coordinates). These domains are decreasing and contain $M$.

Take any two distinct attracting components $H,J$ with centers $a,b$ and periods $q,p$, respectively. Equal periods are allowed. Write $g_H$ for the inverse multiplier when its argument is a multiplier, and $g_H(z,a)$ for the Green function with two arguments. Use $L_H$ of [CycleBlocks](CycleBlocks.md), so that $L_H=\log(2q)+Y_a$ with $\sum_H m(H)e^{\beta Y_a}<\infty$ for some $\beta>0$. Put
$$
              E_{n,H}=\frac qn\big(L_H+\log(n/q)\big).
$$
For $p,q\le n/4$ we prove
$$
 \boxed{\displaystyle
     g_n(a,b)\le C \frac{pq}{n^2}
      \min\{(L_H+\log(n/q))^2,(L_J+\log(n/p))^2\}.}                \tag{1}
$$
For a single component with $q\le n/4$ we have
$$
 \boxed{\displaystyle
        0\le g_n(z,a)-g_H(z,a)\le C E_{n,H}\quad(z\in V_n).}      \tag{2}
$$
At $a$ take the continuous difference. In particular
$$
       0\le u_{V_n}(a)-u_H(a)\le C E_{n,H},\qquad
       0\le\log\frac{\operatorname{rad}(V_n,a)}
                         {\operatorname{rad}(H,a)}\le C E_{n,H}.
$$
Here $\operatorname{rad}$ denotes conformal radius. The estimates are useful even when the two components are separated by many other components. No estimates on the landing of rays or on a vertical line through a parabolic contact are needed.

The main application is **(17) and (22)**. For $R_n=P_n'$ or $(cP_n)'$, discard all roots at bounded distance in the hyperbolic metric of $V_n$ from any attracting component with $\lfloor n/q\rfloor\ge C_0 L_H$. This includes all components of period $q\le c_0\sqrt n$. We show that the discarded roots together cost $o(n)$ in the sum of $u_{V_n}$, even with the observation variable integrated over **all** of $V_n$.

This matters for the area because, with $J$ the sum of squared root moduli including multiplicity,
$$
     \frac{J(P_n)-J(R_n)}{2n\log2}
        =m(M)+\frac1{n\log 2}\sum_{R_n(\alpha)=0}u_{V_n}(\alpha)+o(1).
$$
Indeed [CriticalShell §§4–5](CriticalShell.md#5-the-remaining-area-term-and-a-necessary-disk-test) places $|R_n|\le1$ in $V_n$ for large $n$ and gives the formula with $\int\log^-|R_n|\,dm$ in place of the sum. The integral of $\log^+|R_n|$ on $V_n$ and that of its harmonic extension from $\partial V_n$ are $o(n)$ by the arguments in §§3 and 5 below. Integrate the Green decomposition of $\log|R_n|$ as in [Curious Orbit #2904](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:49a961bed15634473e80c95fbe95f8485ca23719733cdb4bd8f82a95da8e9824). This leaves a nonnegative remainder on a smaller set of roots. Its vanishing and a finite evaluation of $m(M)$ remain open.

## 1. Two points on a single orbit

Let $M_0=\lfloor n/(2q)\rfloor\ge2$, $l=M_0q$ and $r=\exp(-1/M_0)$. For every $w=g_H(\lambda)$ on the curve $\Gamma=g_H(\{|\lambda|=r\})$ and every integer $1\le j\le n-l$ we claim
$$
             |P_{l+j}(w)-P_l(w)|\ge e^{-C L_H}(1-r)^3.             \tag{3}
$$

Use the [inverse linearization](SignedCount.md#1-the-coefficients-at-the-moving-poles) $\psi$ of the attracting return at the phase $y_0$ whose immediate basin contains the critical value. Thus
$$
        \psi(0)=y_0,\quad \psi(\lambda)=w,\quad
        f_w^q(\psi(z))=\psi(\lambda z),\quad
        P_l(w)=\psi(\lambda^{M_0+1}).
$$
The map is univalent in the unit disk. Let $y_{q-1}$ be the preceding phase. The product of the other $q-1$ derivatives on the cycle is at most $\exp(C L_H)$ by [CycleBlocks (1)](CycleBlocks.md). Hence $|w-y_0|=|y_{q-1}|^2\ge e^{-C L_H}$ since $|\lambda|\ge e^{-1/2}$. Koebe growth gives
$$
                  |\psi'(0)|\ge (1-r)^2 e^{-C L_H}.
$$
The coordinate $\lambda^{M_0+1}$ has modulus between $e^{-3/2}$ and $e^{-1}$. If $q$ does not divide $j$, then $P_{l+j}(w)$ lies in another immediate basin and is outside $\psi(\mathbb D)$. The quarter and distortion theorems give the lower bound $c_0|\psi'(0)|$ for the distance. If $j=kq$, its coordinate is $\lambda^{M_0+1+k}$, at distance at least $e^{-3/2}(1-r)$ from the first coordinate. The lower growth bound on a fixed compact subdisk gives (3).

## 2. A divisor sum and a geodesic

For any $1\le j\le n-l$ consider $P_{l+j}-P_l$ on $V_n$. Its modulus is at most eight, since every orbit through time $n$ there stays in the disk of radius four. At a center $b$ of exact period $p\mid j$ it vanishes to order at least $1+\lfloor l/p\rfloor$. Indeed
$$
     f_c^{l+j+1}(0)-f_c^{l+1}(0)
       = f_c^j(0)\prod_{i=0}^l (f_c^{i+j}(0)+f_c^i(0)).
$$
Each factor with $p\mid i$ vanishes there, including $i=0$. Jensen in $V_n$ and (3) now give
$$
    \sum_{p\mid j}\frac np\sum_{b:\ \text{period }p}g_n(w,b)
                       \le C(L_H+\log(n/q)) \qquad(w\in\Gamma).     \tag{4}
$$
Here $l\ge n/4$ and $1-r\asymp q/n$. In particular with $j=q$ we have $g_n(w,a)\le C E_{n,H}$. Extend to the outside of $\Gamma$ by the maximum principle, and to its inside by applying the same argument to $g_n(\cdot,a)-g_H(\cdot,a)$. Domain monotonicity proves (2) with both signs. Its consequences follow by integration and by taking the regular part at the pole.

Take $w$ on the hyperbolic geodesic in $V_n$ from $a$ to $b$ where it meets $\Gamma$. For $A=g_n(a,w)$, $B=g_n(w,b)$ the disk distance formula gives
$$
         g_n(a,b)=2\operatorname{arctanh}
                   \big(\tanh(A/2)\tanh(B/2)\big)\le AB/2 .
$$
Indeed $\tanh(g/2)$ is the exponential of minus the hyperbolic distance for curvature $-1$, and $\operatorname{arctanh}(tx)\le t\operatorname{arctanh}(x)$ for $0\le t\le1$, $0\le x<1$. Apply (4) with $j=q,p$, then repeat in the opposite direction to prove (1). For fixed components, Harnack in the two variables gives the same order $O((\log n)^2/n^2)$ on any two fixed compact subsets of them.


### 2.1. Summing over centers of a given period

At the center one has a different improvement. Put $s_H=|g_H'(0)|$. Using the same $l=M_0 q$ as before, for $1\le j\le n-l$,
$$
  \mathbf1_{q\mid j} (M_0+2)\log\frac{\operatorname{rad}(V_n,a)}{s_H}
     +\sum_{p\mid j}\frac n{4p}
            \sum_{\substack{b:\ \text{period }p\\ b\ne a}}g_n(a,b)
                       \le C L_H .                                 \tag{4a}
$$
In particular the log conformal radius estimate improves to $C qL_H/n$.

Write $x_i=f_c^i(0)$ and $D=\prod_{i=1}^{q-1}2x_i(a)$. If $q$ does not divide $j$, the polynomial $P_{l+j}-P_l$ has value $x_j(a)^2$ at $a$, of modulus at least $e^{-C L_H}$ by [CycleBlocks §1](CycleBlocks.md#1-normalizations-and-small-marks). Otherwise its expansion in the multiplier $\lambda$ starts with
$$
           (P_{l+j}-P_l)(g_H(\lambda))
                 =\frac{\lambda^{M_0+2}}{4D^2}
                                +O_{H,j,l}(\lambda^{M_0+3}).
$$
Indeed in $x_j^2\prod_{i=1}^{l}(x_{i+j}+x_i)$, every $x_{kq}\circ g_H$ with $k\ge1$ has first derivative $1/(2D)$ at zero by the center multiplier derivative formula and the reset at the critical point. Each block of $q$ successive factors in the product therefore gives first coefficient $D/D=1$. These identities can also be [checked in exact arithmetic](check_green_channels.py). In both cases divide out the disk factors of the indicated zeros in $V_n$ and evaluate the result at the center. In the vanishing case the modulus of the first coefficient picks up $(\operatorname{rad}(V_n,a)/s_H)^{M_0+2}$ in the centered disk coordinate. The modulus of the divided function is at most eight and $|D|\le e^{C L_H}$, proving (4a).
## 3. Many poles and the spatial product

Here is a different estimate which treats all the centers in the spatial derivative at once. Use
$$
 D_n=\prod_{i=0}^{n-1}2P_i,\qquad
 \chi(z)=\begin{cases}
          -\log|\lambda_H(z)|/p_H& z\in H,\\
          0&\text{outside the attracting components},
         \end{cases}
$$
with $p_H$ the least period and $\lambda_H$ the multiplier. Values at centers are immaterial for area integrals. With $b_H$ the center, the following convergence holds for every $1\le s<\infty$:
$$
 \boxed{\displaystyle
    U_n=\sum_{p_H\le n}\frac{\lfloor n/p_H\rfloor}{n}\,g_n(\cdot,b_H)
                    \longrightarrow\chi \quad\text{in }L^s(dm).}    \tag{5}
$$
In particular
$$
  \sum_{p_H\le n}\lfloor n/p_H\rfloor
          \big(u_{V_n}(b_H)-u_H(b_H)\big)=o(n).                    \tag{6}
$$
The weights in (6) are all nonnegative, as are the differences.

Indeed the zeros of $D_n$ are precisely the indicated centers with those multiplicities. If $h_n$ is harmonic in $V_n$ with boundary values $\log|D_n|$, then $nU_n=h_n-\log|D_n|$. The [cubic bound](Cubic.md) applies on the boundary, and each factor has modulus at most eight in $V_n$. Thus $-3\log(n+1)\le h_n\le n\log8$. By [CycleBlocks (13)](CycleBlocks.md), $\log^-|D_n|/n\to\chi$ in every indicated norm on the radius-four disk. Also $\mathbf1_{V_n}\log^+|D_n|/n\to0$ by bounded convergence, using local convergence of the orbits on each component and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Extend $h_n$ by zero off $V_n$.

For $z$ in each fixed attracting component, $h_n(z)/n\to0$ by the block argument of [AngularEntropy §§1–3](AngularEntropy.md#3-from-the-critical-orbit-to-the-width-of-an-arc). We explain its application here. The normalized Riemann maps to $V_n$ tend to the component chart locally and in boundary $L^2$. The domains decrease to $M$ and the area is uniformly bounded, so the same kernel and Dirichlet argument applies. Equivalently, (2) at the center gives convergence of conformal radii, which identifies the limit by Schwarz. The dynamical Green functions at the boundary marks satisfy
$$
          g_c(P_i(c))=2^{i-n}g_c(P_n(c))\le C2^{i-n},
                     \qquad 0\le i\le n.
$$
Thus the limiting conditional laws for $i,n-i\to\infty$ are supported on the filled Julia set of the limiting parameter, with holomorphic moments given by the corresponding neutral phase, just as in AngularEntropy. For a fixed block length $l$ divisible by the period the limsup of the harmonic mean from the center of the log positive part of a block product is at most $C\sqrt{\log(2+l)}$ by (2)–(3) there. This is uniform for all blocks whose two distances from the ends exceed $\sqrt n$ by the sequential statement. Bound the remaining $O(\sqrt n+l)$ factors by eight. Summing the complete blocks, dividing by $n$ and then taking $l\to\infty$ proves the bound at the center. Harnack on the fixed component applied to $h_n+3\log(n+1)$ gives it at $z$.

Bounded convergence now proves (5). In (5) replacing every $g_n(\cdot,b_H)$ by $g_H(\cdot,b_H)$ also gives convergence to $\chi$, by domination by $\chi$ on each disjoint component. Subtraction and integration prove (6).

## 4. Excluding torsion carried by roots in inner multiplier disks

Let $R_n=P_n'$ or $R_n=(cP_n)'$. Count its roots with multiplicity. In each component $H$ put
$$
      m_H=\lfloor n/p_H\rfloor,\quad
      B_H=L_H+\log(2+m_H),\qquad
      \delta_H=\sqrt{B_H/m_H}\quad(m_H>0).
$$
Take an absolute $C_0$ sufficiently large. The following estimate concerns the **full** torsion of each retained root, integrated over all of $V_n$.
$$
 \boxed{\displaystyle
 \sum_{H:\ m_H\ge C_0 B_H}
      \ \sum_{\substack{\alpha\in H:\ R_n(\alpha)=0\\
                         |\lambda_H(\alpha)|\le 1-\delta_H}}
                          u_{V_n}(\alpha)=o(n).}                    \tag{7}
$$
It is different from removing the integral of $\log^-|R_n|$ over the indicated parameter disks.

For $0<\delta\le1/4$ and $m_H\ge C_0 L_H$, the estimate needed on one chart is
$$
       \sum_{\substack{\alpha\in H:\ R_n(\alpha)=0\\
                       |\lambda_H(\alpha)|\le1-\delta}}
                (1-|\lambda_H(\alpha)|)
                           \le C (L_H+\log(1/\delta)).              \tag{8}
$$
Use $U=P_n\circ g_H$ or $U=(cP_n)\circ g_H$. The proof of [CycleBlocks (10)–(11)](CycleBlocks.md) gives $|U'(\lambda_0)|\ge e^{-C L_H}$ at some $|\lambda_0|\le1/4$. Cauchy bounds $|U'|$ by $C/\delta$ on $|\lambda|=1-\delta/2$. Apply Jensen from $\lambda_0$ in that disk. The Green function at each listed zero is bounded below by an absolute multiple of $1-|\lambda|$, by the disk formula. This proves (8), since $g_H'$ is nonzero in the open disk.


Put $W_H=u_{V_n}-u_H$ in $H$. It is nonnegative by domain monotonicity and harmonic, since the two torsion functions satisfy $-\Delta u=2$. Thus
$$
 \begin{aligned}
  u_H(g_H(\lambda))&\le C m(H)(1-|\lambda|),\\
  W_H(g_H(\lambda))&\le 2W_H(b_H)/(1-|\lambda|).
 \end{aligned}
$$
For the first bound integrate the disk Green function against $|g_H'|^2\,dm$, use [the chart derivative bound](WeakCycles.md#1-disks-at-all-boundary-scales) $|g_H'|^2\le C m(H)$ and $u_{\mathbb D}(\lambda)=(1-|\lambda|^2)/2$. The second is Harnack. In (8) use $\delta=\delta_H$ and $1/(1-|\lambda|)\le(1-|\lambda|)/\delta_H^2$ on the indicated subdisk. The left side of (7) is bounded above by
$$
       C\sum_{p_H\le n} m(H) B_H
           + C\sum_{p_H\le n} m_H W_H(b_H)=O(\log(2n))+o(n).
$$
The second term uses (6). This proves (7). In particular the insertion at slowly growing periods described next is ruled out for the actual derivative even when the period changes at every stage.

## 5. The obstruction from moving components

[Curious Orbit, #2908 §2](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:f20b0e4d04ee7f550af06d71f052720c14e4f02bdf4ac29fa02cd31bef98e620) suggests multiplying the actual derivative by a Blaschke factor in a moving component. Here is a proof of that obstruction using (1).

The proposed slit estimate there would require a separate argument. In particular the exact expansion is
$$
       f_{-3/4+iy}^2(-1/2+x)
        =-1/2+x-y^2-2iyx-2x^3+2iyx^2+x^4 .
$$
The term $2iyx^2$ is not $O(|x|^4+|y|^3)$ jointly, as seen at $y=x^{4/3}$ for $x>0$. A local escape estimate would in any case require control of all the intersections along the vertical line for the stated supremum. We do not use or decide that asymptotic.

Choose components $J_j$ of increasing periods $p_j$ with centers $b_j$. Such components exist since $P_{p-1}$ is separable by reduction modulo two, and for prime $p$ all its roots other than zero have exact period $p$. For each $n$ sufficiently large take $j=j(n)\to\infty$ so slowly that
$$
       p_j\le\log n,\qquad L_{J_j}\le\log n,\qquad
                   u_{J_j}(b_j)\ge n^{-1/2}.
$$
Each condition holds eventually for every fixed $j$. Put
$$
      k_n=\lceil n/u_{J_j}(b_j)\rceil,\quad
      F_n=P_n'\,\varphi_{n,b_j}^{\,k_n},\qquad
      \varphi_{n,b_j}:V_n\longrightarrow\mathbb D
$$
using a conformal isomorphism taking $b_j$ to zero. Then $k_n\le1+n^{3/2}$, the boundary moduli are unchanged, and the moduli inside can only decrease. On every compact subset of any fixed attracting component, (1) and Harnack give
$$
       k_n g_n(\cdot,b_j)=O_K(n^{-1/2}\log^3 n)\to0 .
$$
Thus $|F_n|-|P_n'|\to0$ locally uniformly there, since the derivatives are locally bounded there.

For clarity, here are checks of the other properties used in #2908.

* On $V_n$, $|P_n'|\le9^n$ by the derivative recurrence. Its minimum modulus on the boundary tends to infinity by [CriticalShell §4](CriticalShell.md#4-a-smaller-shell-for-every-individual-root), since there $2^n G_M(c)=g_c(P_n(c))$ is bounded below away from zero. Indeed $|c|\le4$ and $|z|\ge4$ imply $|f_c(z)|\ge3|z|^2/4$. Its boundary log mean divided by $n$ tends to zero from each fixed attracting parameter and after averaging in area, by the same argument as for (5). For the upper bound on $\log|P_n'|$ take all suffix products. The sum of log positive parts of the same fixed complete blocks controls every suffix up to at most two partial blocks and the discarded ends, and taking the sum of the products costs only $\log(n+1)$ more.
* The normalized divisor still converges to the equilibrium probability $\mu_M$, since the addition is $o(2^n)$ points in $M$. To see convergence for $P_n'$ itself, the potentials $2^{-n}\log|P_n'|$ are locally bounded above by the recurrence. They tend locally uniformly to $G_M$ off $M$ by $P_n'/(2^n P_n)\to\Phi'/\Phi$, with $\Phi$ the normalized exterior coordinate. On each attracting component the derivatives tend along each phase subsequence to a nonzero holomorphic function in the sense of not being identically zero by [CycleBlocks (9)](CycleBlocks.md). This gives local $L^1$ convergence of the normalized logs to zero in the component. By subharmonic compactness and exceptional nullity every $L^1_{\rm loc}$ limit is $G_M$ almost everywhere. Apply the distributional Laplacian. All derivative roots are in $\{|P_n|\le2\}$ by the connected sublevel argument. To get the strict inequality in #2908, suppose $P_n'(\alpha)=0$. Under any embedding of the field of $\alpha,\bar\alpha$ in $\overline{\mathbb Q}_2$ both roots have absolute value greater than one, since $P_n'\equiv1\bmod 2$. Monicity gives $|P_n(\alpha)P_n(\bar\alpha)|_2>1$, excluding equality to $4$. The inserted points in attracting components also have $|P_n|<2$ by the maximum principle.
* By the positive-part bound $n\log 9$, local convergence and exceptional nullity, $\int_{V_n}\log^+|P_n'|\,dm=o(n)$. Hence
$$
     \int_{V_n}\log^-|F_n|\,dm
         \ \ge\ k_n u_{V_n}(b_j)-o(n)\ \ge\ n-o(n).
$$
The added torsion is at least $n$, all within the disks of (7) for large $n$. One can replace the repeated inserted zero by $k_n$ distinct new ones in a sufficiently small neighborhood of $b_j$. Take them in the multiplier disk of radius $1/2$, avoiding the old roots and with $u_{J_j}$ at least $(1-1/n)u_{J_j}(b_j)$ by continuity. Use a separate disk factor for each. Harnack in the second variable bounds the effect on the fixed compacta by three times the previous bound.

These examples are holomorphic on $V_n$. They do not have the polynomial or recurrence constraints of the derivative. The argument rules out an inference from the five stated properties alone. For the actual derivatives, (7) still leaves the outer part of the multiplier disks, components with too few completed returns, and the part outside all attracting components. We next treat the whole rim in two circumstances.

## 6. A bound up to the entire rim

Let $s_H=|g_H'(0)|$, $m(H)\asymp s_H^2$, and take the family
$$
             \mathcal G_n=\{H:m_H\ge C_0 L_H\}.
$$
It is enough here to require $L_H$ in the threshold. Zeros on a boundary are included, even in each of two sums if a point belongs to both closures. For every $K\ge1$,
$$
 \boxed{\displaystyle
   \sum_{H\in\mathcal G_n}
      \sum_{\substack{\alpha\in\overline H\\ R_n(\alpha)=0}}
         \int_{V_n\cap B(b_H,Ks_H)}g_n(z,\alpha)\,dm(z)
                    \ \le\ K^{3/2} o(n) .}                         \tag{9}
$$
The sequence in $o(n)$ is independent of $K$. There is also a weighted global bound
$$
 \boxed{\displaystyle
   \sum_{H\in\mathcal G_n}
      s_H^{3/2}\!
      \sum_{\substack{\alpha\in\overline H\\ R_n(\alpha)=0}}
                             u_{V_n}(\alpha)=o(n).}                \tag{10}
$$
In particular, in **each fixed component** even the roots that approach its boundary have total full torsion $o(n)$.

### 6.1. A plane estimate

Fix one $H$ and abbreviate $b=b_H$, $s=s_H$, $V=V_n$. Choose $\xi=g_H(\lambda_0)$, $|\lambda_0|\le1/4$. For every $\alpha\in\overline H$ we show
$$
      \int_{B(b,Ks)\cap V}g_V(z,\alpha)\,dm(z)
                       \le C K^{3/2}s^2 g_V(\xi,\alpha)
                       \qquad(K\ge1) .                             \tag{11}
$$
Here $H\in\mathcal G_n$ is only used to get
$\operatorname{dist}(b,\partial V)\le C s$. Indeed (2) gives this by the conformal radius estimate since $q=p_H$ satisfies $qL_H/n\le1/C_0$ and $(q/n)\log(n/q)$ is bounded.

First take $\alpha\in H$ different from $\xi$ and $v(z)=g_V(z,\alpha)$ extended by zero. Recenter the chart to $h$ by a disk automorphism taking zero to $\lambda_0$. It extends to $|\lambda|\le1+2\epsilon$ for some common $\epsilon>0$ with
$$
       |h(\lambda)-b|+|h'(\lambda)|\le C s,\qquad
       h(0)=\xi,\qquad |h'(0)|\asymp s.
$$
These follow from [the common chart bounds](CycleBlocks.md#1-normalizations-and-small-marks). Use smooth interior approximants $H_r=h(r\mathbb D)$, $1/2<r<1$, with $\alpha\in H_r$, and $U$ the unbounded exterior of $\overline{H_r}$. Write $\sigma$ for circle probability. We have
$$
        B_r=\int v(h(r\zeta))\,d\sigma(\zeta)
                  =g_V(\xi,\alpha)-g_{H_r}(\xi,\alpha).
$$
Indeed the difference has its pole canceled. The left side is nonnegative and decreases to $g_V(\xi,\alpha)-g_H(\xi,\alpha)$ as $r\uparrow1$.

For a sufficiently large absolute $A$, we claim
$$
  v(z)\le C B_r\quad (|z-b|\ge A s),\qquad
           \int_{U\cap B(b,A s)} v\,dm\le C s^2 B_r.              \tag{12}
$$
On $U$ the extended $v$ is bounded subharmonic and zero near infinity. Hence it is at most the harmonic extension of its boundary values. We estimate the exterior harmonic measures in the coordinates $h(r\zeta)$.

Use $G_U(y,z)$ for the Green function of the exterior domain with the point at infinity included. By quarter, $H_r$ contains the closed disk of center $\xi$ and radius $\rho=c_1s$ with $c_1>0$ absolute. For $y$ in the image of $h$ on $|\lambda|\le1+\epsilon$ and $y,z\in U$, comparison with the exterior of this disk gives
$$
  0\le G_U(y,z)\le
       \log\frac{|(y-\xi)\overline{(z-\xi)}-\rho^2|}{\rho|y-z|}
                 \le C+\log^+\frac{s}{|y-z|}.
$$
For $|z-b|\ge A s$ this is bounded by $C$ and $z$ lies outside the indicated image. Pull back $G_U(\cdot,z)$ extended by zero under $h(r\lambda)$. On $1<|\lambda|<1+\epsilon$ the result is subharmonic, since extension by zero adds a nonnegative boundary Laplacian. It vanishes at $|\lambda|=1$, so is at most $C\log|\lambda|$ by the maximum principle. The outward radial derivative at one is the density of the exterior harmonic measure relative to $\sigma$, since the boundary length factor is $r|h'(r\zeta)|$. This proves the first inequality in (12).

For the second, take $0\le f\le1$ smooth with compact support in $U\cap B(b,A s)$, and use
$$
             H_f(y)=\int_U G_U(y,z) f(z)\,dm(z).
$$
The same comparison and the disk integral of the log give $H_f\le C s^2$ on the indicated image. Inside $U$ its Laplacian is $-2 f$. Again extend by zero and pull back. The Laplacian of the resulting function in the annulus is bounded below by $-C s^2$ since $|h'|\le C s$. Compare from above with
$$
          s^2\left(C_2\log|\lambda|- C_3(|\lambda|^2-1)\right)
$$
taking first $C_3$ large for the Laplacian and then $C_2$ large for the outer boundary. The radial derivative at one is at most $C s^2$. It is the density of the exterior harmonic measures integrated against $f\,dm$ by the normal derivative formula, here with all poles away from the boundary. Let the cutoffs increase to one on the region. This proves (12).

Inside $H_r$, separate $v$ into $g_{H_r}(\cdot,\alpha)$ and a nonnegative harmonic function with value $B_r$ at $\xi$. In the chart $h(r\,\cdot)$ the Jacobian is at most $C s^2$. The normalized disk integral of the harmonic term is $B_r$ and that of the Green term is $(1-|h^{-1}(\alpha)/r|^2)/2\le g_{H_r}(\xi,\alpha)$. Together with (12) this proves (11) up to $K=A$.

### 6.2. The decay outside this disk

Increase $A$ to ensure that $B(b,A s)$ contains a point of $\partial V$. For $t\ge0$ put $v_t(\theta)=v(b+A s e^{t+i\theta})$ and $N(t)=\|v_t\|_{L^2(d\sigma)}$. The complement of $V$ is connected and unbounded. Thus $v_t$ vanishes somewhere on the circle, so
$$
        \|\partial_\theta v_t\|_2^2\ge \tfrac14 N(t)^2
$$
by the interval Dirichlet inequality. The function $v$ is continuous and piecewise smooth here, zero on and outside the analytic boundary of $V$, and harmonic inside it. Its square has distributional Laplacian $2|\nabla v|^2$, with no boundary term. Consequently in log polar coordinates
$$
   (N^2)''=2\|\partial_t v_t\|_2^2+2\|\partial_\theta v_t\|_2^2 .
$$
On intervals where $N>0$, $|N'|\le\|\partial_t v_t\|_2$ and $N''\ge N/4$ in the weak sense. Since $N$ vanishes eventually, comparison on each such interval with $N(0)e^{-t/2}$ gives $N(t)\le N(0)e^{-t/2}$. By (12), $N(0)\le C B_r$. Integrating in the radius gives the factor $K^{3/2}$ in (11). The inequality extends to $\alpha\in\partial H$ by continuity or Fatou, and at $\alpha=\xi$ the right side is infinite.

### 6.3. Summing the bounds

Take $\xi=\xi_{n,H}$ from (8), where $|R_n(\xi)|\ge e^{-C L_H}$ by the chart derivative upper bound. Let $h^+_n$ be the harmonic extension from $\partial V_n$ of $\log^+|R_n|$. Jensen gives
$$
  \sum_{\substack{\alpha\in\overline H\\ R_n(\alpha)=0}}
       g_n(\xi,\alpha)\le h_n^+(\xi)+C L_H.
$$
The nonnegative $h_n^+$ is at most $C n$ and is $o(n)$ at each fixed center by the block proof of §5. The same upper estimate applies to $(cP_n)'$ by boundedness of $P_n$ and $c$ on the boundary. Harnack in the chart gives $h_n^+(\xi)\le3h_n^+(b_H)$. By dominated convergence,
$$
           \sum_{H\in\mathcal G_n}s_H^2
                      (h_n^+(\xi_{n,H})+C L_H)=o(n).
$$
Here $\sum_{\mathcal G_n}s_H^2 L_H=O(\log(2n))$. Apply (11) with a common $K$ to get (9), and with $K=C/s_H$ chosen to include all of $V_n$ to get (10).

This gives an additional restriction on any positive limiting excess. For roots in $\overline H$ with $H\in\mathcal G_n$, only observations at distances large compared with $s_H$ from components with $s_H\to0$ can contribute. By (7) the inner multiplier disks there can also be deleted when the stronger return threshold holds. The argument has not controlled the sum of all the remaining contributions or evaluated the normalized area in finite form.

## 7. A thinner omitted strip in (7)

In the notation of §4, we can reduce the omitted width to
$$
                  \delta=A B_H/m_H
$$
for a large enough absolute $A$ and $m_H\ge C_0 B_H$, increasing $C_0$ after $A$. With this choice we even have
$$
 \boxed{\displaystyle
     \sup_{|\eta|=1}
       \sum_{\beta\in Z_H}\frac{1-|\beta|^2}{|\eta-\beta|^2}
                       \le C m_H .}                                \tag{13}
$$
Here $Z_H$ lists the multiplier coordinates of the $R_n$ zeros with $|\beta|\le1-\delta$. The estimate holds for either derivative individually.

Write $g=g_H$, $m=m_H$, $L=L_H$, $n=m p_H+l$ with $0\le l<p_H$. For $k=0,1$ respectively, put
$$
     U(\lambda)=g(\lambda)^kP_n(g(\lambda)),\qquad
     Y(\lambda)=g(\lambda)^k y_l(\lambda)
$$
using the phase $y_l$ of [CycleBlocks §5](CycleBlocks.md#5-two-consequences-inside). Both functions are bounded by four on the unit disk. As in §1, the inverse linearization gives, on $1/2\le|\lambda|<1$,
$$
  e^{-C L}(1-|\lambda|)^2|\lambda|^{m+1}
         \le |U(\lambda)-Y(\lambda)|\le 8|\lambda|^{m+1}.          \tag{14}
$$
Indeed the upper estimate follows from the zero of order at least $m+1$ at zero. For the lower estimate the linearizer at the $l$-th phase has derivative at zero equal to $\psi'(0) E_l$, with $E_l$ of [CycleBlocks (8)](CycleBlocks.md). Apply the lower Koebe growth bound at $\lambda^{m+1}$. The extra factor $g$ has modulus at least $1/4$ off the main component, and at least $1/8$ on this annulus in the main chart by its formula $\lambda/2-\lambda^2/4$.

Fix $|\eta|=1$. Pick $|\xi|=1$ with $|\xi-\eta|\le200\delta$ and $|\xi-1|\ge100\delta$ and set $v=(1-2\delta)\xi$. Since $\delta$ is sufficiently small the disk $B(v,40\delta)$ avoids 1 and lies in the common continuation region. The chosen branch of $Y$ extends to a neighborhood of its closure with an absolute bound. We claim that there is $w$ with
$$
     |w-\eta|\le250\delta,\qquad
       2\delta\le1-|w|\le42\delta,\qquad
          |U'(w)|\ge e^{-40m\delta}.                              \tag{15}
$$
Take the arc $z=v+40\delta \xi e^{it}$ with $\cos t\le-1/2$. Then $1-|z|\ge20\delta$ and the segments $[v,z]$ meet both geometric conditions in (15). If the derivative bound failed throughout, integration would give $|U(z)-U(v)|\le40\delta e^{-40m\delta}$. Thus on one third of the circle, by (14),
$$
                         |Y(z)-U(v)|\le C e^{-20m\delta}.
$$
On the rest of the circle this difference is bounded. Submean for its logarithm gives $|Y(v)-U(v)|\le C e^{-(20/3)m\delta}$. The lower bound in (14) is at least $e^{-CL}\delta^2 e^{-3m\delta}$, impossible for $m\delta=A B_H$ sufficiently large relative to $L+\log(1/\delta)+1$. This proves (15).

Apply Jensen to $U'$ in $r\mathbb D$, $r=1-\delta/2$, from $w$. The log upper bound from Cauchy and the log lower bound in (15) give cost at most $C m\delta$. Each indicated zero contributes at least
$$
   g_{r\mathbb D}(w,\beta)
       \ge\frac{(r^2-|w|^2)(r^2-|\beta|^2)}
                {2|r^2-\bar\beta w|^2}
       \ge c\delta\frac{1-|\beta|^2}{|\eta-\beta|^2}
$$
by $|\eta-\beta|\ge\delta$. This is (13).

For each $z\in V_n$ fixed, the excess
$$
   W_z(\lambda)=g_n(z,g(\lambda))-g_H(z,g(\lambda))
$$
is nonnegative and harmonic, with a canceled pole if needed. Apply its positive Poisson representation to (13) to get
$$
                 \sum_{\beta\in Z_H}W_z(\beta)\le Cm W_z(0).
$$
The sum over components on the right is $o(n)$ in every fixed finite $L^s$ by (5) and the intrinsic comparison following it. In $L^1$ the intrinsic terms on the left cost $O(\log(2n))$ in total as in (8), now using $\log(1/\delta)\le\log m$.

For any fixed $1\le s<\infty$, integration in $\eta$ of (13) gives $\#Z_H\le Cm$. Each pole in disk coordinates has Green function of uniformly bounded $L^s$ norm by comparison with a disk of radius two centered at the pole. The norm tends uniformly to zero as the pole approaches the circle by the $L^{2s}$ bound and convergence in measure. On every compact subdisk the count is bounded for a fixed component by (8). Thus on the unit disk the sum of the intrinsic terms has norm $o_H(m)$, with uniform bound $C_s m$. The Jacobian of $g$ is at most $C m(H)$. Dominated convergence over the components after division by $n^s$ in the $s$-th power gives
$$
   \left\|\sum_{H:\ m_H\ge C_0 B_H}
           \ \sum_{\beta\in Z_H}g_n(\cdot,g_H(\beta))\right\|_{L^s(dm)}
                       =o(n).                                    \tag{16}
$$
This proves the strengthened (7). In particular the possible excess for the derivative must still be sought in the thin omitted strip with distant observations, at components below the return threshold, or away from attracting components. This does not evaluate the remaining area scalar.

## 8. Summing the distant contributions over the whole moving family

In fact the weights in (10) can all be dropped. We prove
$$
  \boxed{\displaystyle
         \sum_{H\in\mathcal G_n}
               \ \sum_{\substack{\alpha\in\overline H\\ R_n(\alpha)=0}}
                                   u_{V_n}(\alpha)=o(n).}           \tag{17}
$$
Here $\mathcal G_n$ is as in §6. This includes every period $p\le c\sqrt n$ for a sufficiently small absolute $c>0$. We use the simultaneous estimate (9) at fixed $K$. To control the remote part we stop at the **first** component reached, treating contributions from all the others as harmonic up to this time.

### 8.1. Angular means on the rims

On $\mathcal G_n$, writing $s=s_H$, $p=p_H$, $L=L_H$,
$$
          \log^+(1/s)\le C L,\qquad
          L\le C p,\qquad L\le C n/p,\qquad L\le C\sqrt n.
$$
The first inequality is [CycleBlocks (2)](CycleBlocks.md). For the second use [the definition of the center variable](OrbitMinimum.md#8-passing-to-centers). Every nonzero mark $x_i(b_H)$ before the return has modulus at least $c p^{-3}4^{-p}$ by [Cubic](Cubic.md) and the trivial upper bound on the preceding product. At the return the divided mark has modulus $1/(2|D_{p-1}(b_H)|)\ge 4^{-p}/2$. This proves $L\le Cp$ for all components and the inclusion just stated. The third bound is the defining threshold. There are at most $C\sqrt n$ dyadic sizes for $s$.

For either $R_n$ the required boundary estimate is
$$
   \int\log^-|R_n(g_H(\zeta))|\,d\sigma(\zeta)\le C(L+\log(2n)).
                                                                    \tag{18}
$$
Let $n=mp+l$, $0\le l<p$. The function $D_n(g_H(\lambda))/\lambda^m$ is analytic and zero free on the closed disk, with value $D_l(b_H)$ at zero. Indeed each lap contributes leading coefficient $1$ by the same calculation as in (4a). The only center on the closed chart is its own center. Thus the mean of $\log|D_n|$ on this circle is $\log |D_l(b_H)|\le C L$ by [CycleBlocks §1](CycleBlocks.md#1-normalizations-and-small-marks). Its negative part is at most $3\log(n+1)$ by Cubic on the rim, where there is no attracting cycle. Since $P_n'=D_n\sum_{i=0}^n 1/D_i$ with every inverse bounded by $(n+1)^3$ there, the mean of $\log^+|R_n|$ is at most $C(L+\log(2n))$. Use also $|c|,|P_n|\le2$ for $(cP_n)'$. Jensen at the point $\xi_{n,H}$ of §6.3 gives (18), since the Poisson density there is bounded above and below in disk coordinates. Boundary logarithms are integrable by the analytic extension.

### 8.2. A visit bound at each size

Fix $A$ as in (12), uniformly large for all charts. For planar Brownian motion killed on leaving $V=V_n$, put
$$
    P_H(z)=\Pr_z\{\text{reach }\overline B(b_H,A s_H)
                               \text{ before leaving }V\}.
$$
The event is counted immediately if the starting point belongs to the closed disk. Then
$$
         \sup_{z\in V}
           \sum_{\substack{H\in\mathcal G_n\\ r\le s_H<2r}} P_H(z)
                                      \le C_A\qquad(r>0).           \tag{19}
$$

At the first hit $x$ of any such disk, $\operatorname{dist}(x,\partial V)\le C'_A r$ by §6.1. With $K_A$ large enough the probability of traveling $K_A r$ farther in Euclidean displacement from $x$ before exit is at most $1/2$. To see this, take the harmonic function giving the probability of reaching the circle at $K_A r$ before exit and extend by zero on the complement of $V$ inside this circle. The function is bounded between zero and one, and subharmonic on the open ball. The circular $L^2$ norms on the log radius interval from $2C'_A r$ to $K_A r$ satisfy the same inequality $N''\ge N/4$ as in §6.2. Indeed every intermediate circle meets the complement of $V$ and the extension has zero boundary values on the part of $\partial V$ inside the ball. On the translated interval $[0,T]$ the norms are therefore at most $e^{-t/2}+e^{-(T-t)/2}$ by comparison, using a limit from inside at the outer endpoint. Submean at the middle circle proves the claim for large $T$.

The centers at this size are separated by at least $r/2$ by quarter and disjointness. Before the indicated displacement only $O_A(1)$ distinct disks of this size can have been visited. By the strong Markov property the supremum in (19) is bounded by this constant plus half itself. It is finite since the family is finite. This proves (19).

### 8.3. The first contact with a selected chart

Assign each selected root to just one incident component, counting its multiplicity. Each point is incident to at most two closures. Indeed a boundary preimage in an analytically extended chart contributes a sector of angle arbitrarily close to at least $\pi$ in the open component, by the first nonzero Taylor term and interior univalence. Disjointness gives the bound. Thus it suffices to prove (17) for the assigned roots.

Let $\Pi$ be the sum of their Green functions on $V$. For any subsum $\Pi_0$ we have
$$
              \Pi_0(y)\le h_n^+(y)+\log^-|R_n(y)|.                 \tag{20}
$$
This follows by the Green decomposition with all zeros in $V$, using the harmonic majorant from §6.3. By the block argument there and exceptional nullity, $\int_V h_n^+\,dm=o(n)$. On the union of components in $\mathcal G_n$, [CycleBlocks (11)](CycleBlocks.md) gives an integral $O(\log(2n))$ for the other term. The remainder of $V$ has area $o(1)$, since every fixed component eventually belongs to $\mathcal G_n$.

Fix $z$ in this remainder, omitting component boundaries. Roots assigned to those $H$ with $|z-b_H|<A s_H$ cost $o(n)$ after integration by (9). Let $\mathcal R=\mathcal R(z)$ be the other components of $\mathcal G_n$. Write $\Pi_{\mathcal R}$ for the Green sum of all roots assigned to these components. We claim
$$
           \Pi_{\mathcal R}(z)
               \le h_n^+(z)+C\sum_{H\in\mathcal R}
                           P_H(z)(L_H+\log(2n)) \le C' n .          \tag{21}
$$
The last step follows from (19), the $O(\sqrt n)$ dyadic sizes and the bound $L_H\le C\sqrt n$.

To prove the first inequality, use $H_r=g_H(r\mathbb D)$, $r\uparrow1$, for every $H\in\mathcal R$. Stop at the first hit of any of their closures or on exit from $V$. Let $\nu_{H,r}$ be the subprobability of stopping on $\partial H_r$. Then
$$
        \nu_{H,r}\le C P_H(z)\, (g_H(r\,\cdot))_*\sigma .
$$
Indeed first reach the circle of radius $A s_H$. From there ignore all other obstacles, including the killing boundary, which can only enlarge the probability of first hitting $H_r$ on any prescribed subset of its boundary. Use the exterior harmonic measure bound in the proof of (12) with $\xi=b_H$.

For fixed $n$ and $r$ sufficiently close to one, keep all interior poles of $\Pi_{\mathcal R}$ fixed. Move any pole $g_H(\eta)$ assigned to a rim, $|\eta|=1$, to $g_H(r^2\eta)$. The resulting sum $\Pi^{(r)}$ is bounded and harmonic on the stopping domain and vanishes on $\partial V$. Hence
$$
 \begin{aligned}
      \Pi^{(r)}(z)
       &=\sum_{H\in\mathcal R}\int\Pi^{(r)}\,d\nu_{H,r}\\
       &\le h_n^+(z)+
           C\sum_{H\in\mathcal R} P_H(z)
                 \int(\Pi^{(r)}-h_n^+)_+(g_H(r\zeta))\,d\sigma(\zeta).
 \end{aligned}
$$
Here the harmonic term is paid only once, by stopping it on the same domain and using its nonnegativity on $\partial V$.

As $r\uparrow1$ the integrands on the circles converge in $L^1(d\sigma)$. For each log singularity this amounts to $\log|g_H(r\zeta)-\alpha_r|$ with $\alpha_r\to\alpha$. Near each preimage of $\alpha$ use the local coordinate in which $g_H-\alpha$ is a fixed positive integer power. Factor the difference of this power and $\alpha_r-\alpha$ into linear factors. On a sufficiently short arc the coordinate is uniformly bi-Lipschitz for $r$ close to one. The angular length within any distance $\epsilon$ of any factor root is at most $C_H\epsilon$, giving uniform log integrability. The regular part is continuous on the compact sets in question for fixed $n$. At the limit apply (20) and (18) on each circle. This proves (21).

Integrating (21) on the set of area $o(1)$ finishes (17). No estimate on the number of derivative zeros in a thin strip was needed. After this deletion, the unresolved full torsion can only come from roots **outside** all the closures in $\mathcal G_n$. This leaves a smaller support for the remainder in [CriticalShell (10)](CriticalShell.md), without determining it or the desired finite area expression.

## 9. Including roots outside the components

Write $d_V$ for the curvature $-1$ disk distance in $V=V_n$ and $\mathcal U_n=\bigcup_{H\in\mathcal G_n}H$. Then even
$$
  \boxed{\displaystyle
      \sum_{\alpha\in V:\ R_n(\alpha)=0}
                  e^{-2d_V(\alpha,\mathcal U_n)}u_V(\alpha)=o(n).} \tag{22}
$$
In particular we can discard all the roots at **any fixed bounded distance** from the indicated components. Here we count each root with its polynomial multiplicity and no further duplication. By (17) it suffices to consider roots outside all the indicated closures. For each such root set $t_\alpha=d_V(\alpha,\mathcal U_n)$ and choose one $H$ with a point $y\in\partial H$ at distance at most $t_\alpha+1$ from $\alpha$.

### 9.1. A pole inside the chart

Put $h=\operatorname{dist}(y,\partial V)$, $s=s_H$, $\xi=\xi_{n,H}$. We have $h\le C s$ since $|y-b_H|\le Cs$ and $\operatorname{dist}(b_H,\partial V)\le Cs$. By [the interior disk construction](WeakCycles.md#1-disks-at-all-boundary-scales) there exists $\beta=\beta_\alpha\in H$ with
$$
      |\beta-y|\le c h,\qquad
        \operatorname{dist}(\beta,\partial H)\ge c' h ,
$$
where $c>0$ is chosen small enough that $|\beta-y|\le h/2$ and $|\beta-y|\le\operatorname{dist}(\xi,\partial H)/2$. Here $\operatorname{dist}(\xi,\partial H)\asymp s$ by distortion on the central subdisk. Thus $d_V(\alpha,\beta)\le t_\alpha+C$. Also $\beta$ is separated in $d_V$ by an absolute positive constant from $\xi$ and from the whole of $V\setminus H$. Indeed its boundary distance in $V$ is comparable to $h$, so this follows by Koebe. All constants are independent of $t_\alpha$.

Since $\min(1,g_V)$ is comparable to $\exp(-d_V)$, the triangle inequality gives
$$
 \begin{array}{ll}
 e^{-t_\alpha}g_V(x,\beta)\le C g_V(x,\alpha)
             &\text{at }x=\xi\text{ and on }V\setminus H,\\
 e^{-t_\alpha}\min(1,g_V(x,\alpha))\le C g_V(x,\beta)
             &\text{on all of }V.
 \end{array}                                                       \tag{23}
$$
The integral of $\min(1,g_V(\cdot,\alpha))$ is at least an absolute constant times $u_V(\alpha)$. In disk coordinates centered at $\alpha$ the only difference occurs at radii below $e^{-1}$. There the area Jacobian is comparable to the squared conformal radius by distortion and the integral of $-\log|z|$ on this subdisk is finite. Consequently
$$
             e^{-2t_\alpha}u_V(\alpha)
                          \le C e^{-t_\alpha}u_V(\beta_\alpha).
$$

### 9.2. Sweeping the weighted poles

Use poles $\beta_\alpha$ of weights $e^{-t_\alpha}$, assigned to their respective $H$. The sum of their local contributions with cutoff $A s_H$ is $o(n)$ by (11), the first line of (23) at $\xi$, and the Jensen estimate of §6.3. The latter allows any subset of the original roots in $V$.

For $z\in\mathcal U_n$ the remaining poles are assigned to components not containing $z$, since $A$ is large enough to include the whole respective component in its local disk. Thus the remaining potential is at most $C$ times the original all-root potential by (23). Its integral here is $o(n)$ by (20) and [CycleBlocks (11)](CycleBlocks.md).

For $z$ outside the union use the remote family of §8.3. All moved poles belong to the open components, so we can perform the same stopping with the smooth approximants. At the limit the boundary values of the weighted sum on every rim are bounded above by $C$ times the original all-root sum by (23). Thus (20) with this extra factor bounds them. Stop the weighted sum minus $C h_n^+$ and estimate its positive part on the rims by $C\log^-|R_n|$. This gives (21) with an absolute constant change. Integration as in §8 gives $\sum_\alpha e^{-t_\alpha}u_V(\beta_\alpha)=o(n)$ for these poles, proving (22).

### 9.3. Polynomial modifications

Both (17) and (22) extend to $R_n=(A_n P_n+B_n)'$ where $A_n,B_n$ have degree at most $d_n=o(n)$, maximum coefficient modulus one between them, and $B_n(0)=0$. Use the stronger threshold $m_H\ge C_0 D L_H$ with $D=d_n+1$. Indeed [CycleBlocks (11)](CycleBlocks.md) gives the lower witness and the integral bound with cost $C D L_H$ in place of $C L_H$. The estimates for $h_n^+$ on the boundary and (18) acquire an additive $O(D)$ for the coefficient growth of the polynomials and their derivatives, and (18) uses the new witness. In particular $\int_V h_n^+\,dm=o(n)$ still holds. For a boundary zero of $R_n$ the inequality (20) follows by subharmonic majorization after adding the interior Green terms to $\log|R_n|$.

The selected components have $p_H\le C n/D$, $L_H\le C\sqrt{n/D}$, and there are $O(\sqrt{n/D})$ dyadic sizes. Thus the sum of the angular costs in (21) is at most
$$
             C\sqrt{n/D}\,(\sqrt{nD}+\log(2n))=O(n).
$$
The area-weighted cost over selected charts is $O(D\log(2n/D))=o(n)$ by the center moment and the period cutoff. Every fixed component eventually qualifies, so the area outside the selected charts in $V$ still tends to zero. This proves the extension.

For the ordinary derivatives, an obstruction to the full torsion limit must therefore come from roots at distances tending to infinity in the moving hyperbolic metric. Neither the absence of this obstruction nor a finite evaluation of the area follows here.
