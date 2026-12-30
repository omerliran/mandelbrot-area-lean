# A pointwise slope from two root lists on any one time ray

Informal proof for review, 30 December 2026. Write $J(P)=\sum_{P(c)=0}|c|^2$ with multiplicities. Use the [weighted derivative polynomials](ClockSheets.md)
$$
      P_0=c,\quad P_{n+1}=P_n^2+c,\quad Q_0=1,\quad
      Q_{n+1}(t,c)=2P_n Q_n(t,c)+t^{n+1}.
$$
Write $D_n=Q_n(0,c)$, $S_n=Q_n/D_n$, $dm=dA/\pi$ and $a=m(M)$. At time one, $Q_n=P_n'$ with derivative in $c$.

For any sequence $\tau\downarrow0$ with $n\tau\ge C_0\log^2(n+2)$ and large enough absolute $C_0$, we get
$$
 \boxed{\displaystyle
      \frac{J(Q_n(e^{-\tau+i\phi},\cdot))
                   -J(Q_n(e^{-2\tau+i\psi},\cdot))}{2n\tau}
                          \longrightarrow a }                       \tag{1}
$$
uniformly in both angles. In particular no averaging or maximization in time is necessary. One can use rational positive times. For example take $q=\lfloor n/\lceil\log_2(n+2)\rceil^3\rfloor$ for sufficiently large $n$. Then
$$
       \frac{q}{2n}\left[J(Q_n(1-1/q,\cdot))
                     -J(Q_n((1-1/q)^2,\cdot))\right]\longrightarrow a.
$$
Both lists come from rational polynomials of degree $2^n-1$. The leading asymptotic of their difference still needs an independent finite evaluation. This does not justify replacing either time by $1$.

## 1. Reduction to a logarithmic error

Take $B=\{|c|<3\}$. Write $p$ for the least period on an attracting component $H$, $b$ for its center, $g=g_H$ for the inverse multiplier, $\lambda$ for the multiplier and $a_H=m(H)$. Put $\theta(c)=|\lambda|^{1/p}$ there, with $\theta=1$ elsewhere. Values of integrands on the countable centers can be ignored.

Define
$$
             r_n=1-C\log^2(n+2)/n
$$
with the constant of [ClockSheets](ClockSheets.md). We prove
$$
 \boxed{\displaystyle
    \sup_{|t|\le r_n}\int_B
       \left|\log|S_n(t,c)|-n\log^+\frac{|t|}{\theta(c)}\right|\,dm(c)
                           =o(\log^2(n+2)).}                         \tag{2}
$$
Indeed the two polynomials in $S_n$ have the same degree and leading coefficient and all roots in $B$. The disk integral of $\log|c-z|$ equals $|z|^2/2$ plus a constant for $z\in B$. Thus
$$
        \int_B\log|S_n(t,c)|\,dm(c)=
              \tfrac12\big[J(Q_n(t,\cdot))-J(D_n)\big].
$$
The difference of the two model logarithms in (2) divided by $\tau$, omitting the factor $n$, is bounded between zero and one and tends to one on each attracting component. It vanishes off them. Dominated convergence, [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and (2) prove (1) for $C_0$ sufficiently large.

In proving (2) take $0<|t|\le r_n$ since $t=0$ is immediate. Write $N=\log(n+2)$. Off the attracting components, [Cubic](Cubic.md) and [ReciprocalBounds](ReciprocalBounds.md) give
$$
        e^{-C_1 N^2}\le |S_n(t,c)|\le C_2 n^4
                                                                    \tag{3}
$$
as in the confinement argument. At every escaping parameter this bound for the absolute logarithm improves to $O_c(1)$, uniformly in these times. Indeed the series $S$ is entire and zero-free through $|t|\le1$ by the bounded inverse in [OrbitPhase §2](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle). Its truncations converge there uniformly. Thus (2) off the attracting components follows by dominated convergence and exceptional nullity.

## 2. An identity in one component

In $H$ write
$$
     n=mp+\ell,\quad 0\le\ell<p,\quad r=|t|^p,\quad
     T(u,\lambda)=(1-u^p/\lambda)S(u,g(\lambda)).
$$
Write $T_j(t,\lambda)$ for the truncation of $T$ at degree $j$ in time. Use the [coefficient regularization and nonvanishing](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle) on the bidisk,
$$
               |[u^i]T(u,\lambda)|\le 2(i+1)^3.
$$
At $z=\lambda/t^p$ the exact identity is
$$
         f_m(z)=z^m S_n(t,g(t^p z))=
              \sum_{j=0}^m z^j T_{\ell+jp}(t,t^p z).              \tag{4}
$$
This follows by expanding $(1-u^p/\lambda)^{-1}$ before truncation. The singularity at $z=0$ is removed.

The comparison function on $|\lambda|<1$ will be $m\log^+(r/|\lambda|)$. Replacing $m$ by $n/p$ costs at most $C a_H$ in integral, including $m=0$, since $|g'|^2\le C a_H$ and $\log^-|\lambda|$ is disk integrable. On the whole disk,
$$
       \log^+|S_n(t,g(\lambda))|\le C N + m\log^+(r/|\lambda|).
                                                                    \tag{5}
$$
Indeed the regularized coefficient $\lambda^{\lfloor i/p\rfloor}/D_i(g(\lambda))$ is bounded by $(i+1)^3$ by the maximum principle and Cubic on the boundary.

The circular mean of $\log|S_n|$ in $\lambda$ at any radius $0<v\le1$ is at least its boundary mean, and so at least $-C N^2$ by (3). Indeed $\lambda^m S_n$ has exactly $m$ zeros there in the full disk by confinement, all counted before cancellation at zero. Factoring them off gives an increase over the boundary mean of $\sum_j\log^+(|\lambda_j|/v)$ for $S_n$. Thus on $r\le|\lambda|\le1$ the integral of the absolute logarithm in multiplier coordinates is $O(N^2(1-r^2))$. For $|t|$ bounded away from one, (3) improves to a uniform constant on the boundary. The outside-annulus estimate is then $O(N)$.

On the inner disk $|\lambda|<r$, the error is exactly $\log|f_m(z)|$. By (5), $|f_m|\le e^{C N}$ on $|z|\le1$. Two bounds for its negative logarithm will suffice.

* Without information at interior points, (5) and the circular lower bound give an integrated absolute error at most $C(N^2+m)$ in the multiplier disk.
* If $\log\max_{|z|\le1/2}|f_m(z)|\ge-L$ then the cost is at most $C(N+L)$ on the inner disk. Precompose with a disk automorphism taking zero to a maximizing point. Both Jacobians are bounded by absolute constants. Apply submean to the log and use the upper bound for the positive part.

## 3. The numerator on the limiting disk

Extend the sum on the right of (4) to infinity in $|z|<1$. Denote this analytic limit with $\ell,p,t$ fixed by $f_\infty$ and put $h(z)=(1-z)f_\infty(z)$. Then
$$
 h(z)=T_\ell(t,t^p z)+\sum_{j\ge1}z^j
       \sum_{\ell+(j-1)p<i\le\ell+jp} [u^i]T(u,t^p z)\,t^i .
                                                                    \tag{6}
$$
This extends to $|z|<1/r$ by the cubic coefficient estimate, and $h(1)=T(t,t^p)\ne0$. Thus $f_\infty$ has a genuine simple pole at one. Other zeros of $h$ are allowed. On $|z|\le1/2$ the difference $f_m-f_\infty$ is bounded by $C(1-|t|)^{-4}2^{-m}$.

We will prove
$$
       \log\max_{|z|\le1/2}|h(z)|\ge -C(N+Y_b)N,                    \tag{7}
$$
where [OrbitMinimum](OrbitMinimum.md) gives $\sum_H a_H e^{\beta Y_b}<\infty$ for some $\beta>0$.

First suppose $r<e^{-1}$. On $|z|=r^{-1/2}$ formula (6) gives $|h(z)|\le C r^{-1/2}(1-|t|)^{-4}$. Indeed $r^{-j/2}|t|^i\le r^{-1/2}|t|^{i/2}$ on its block. At one we have $\log|T(t,t^p)|\ge-C N^2$. This uses the maximum principle for $1/T(t,\cdot)$ from the boundary, where $S$ has the uniform reciprocal estimate and $|1-t^p/\lambda|\ge1-r$. Three circles at $1/2,1,r^{-1/2}$ prove (7), since the outer log bound enters with factor $2\log 2/\log(1/r)$ when solving for the inner one.

Suppose next that $r\ge e^{-1}$, so $p\le n$ for these times. Write $y_i=\lim_{k\to\infty}P_{kp+i}$ in this component, $E_i=\prod_{j=0}^{i-1}2y_j$. Define for $0\le i<p$
$$
        \alpha_i(\lambda)=\sum_{j\ge0}\lambda^j[u^{jp+i}]T(u,\lambda)
                        =\lim_{k\to\infty}\frac{\lambda^k}{D_{kp+i}(g(\lambda))}.
$$
The equality follows by telescoping through $j=k$. Each function has modulus at most $C p^3(1-|\lambda|)^{-4}$ by the coefficient estimate. In particular $\alpha_0$ is holomorphic, $\alpha_0(0)=1$, and nonvanishing by Hurwitz since each finite quotient after cancellation is nonzero. Harnack gives $|\alpha_0|\ge (2p)^{-C}$ on $|\lambda|\le1/2$. The orbit limit gives $\alpha_i=\alpha_0/E_i$.

Regrouping (6) modulo $p$ gives, for $\lambda=t^p z$ on the initial disk,
$$
 \begin{aligned}
 V(\lambda)&=\lambda h(\lambda/t^p)/\alpha_0(\lambda)\\
 &=\sum_{i=0}^\ell t^i\prod_{j=i}^{p-1}2y_j+
           \frac{\lambda}{t^p}\sum_{i=\ell+1}^{p-1}t^i
                         \prod_{j=i}^{p-1}2y_j .                     \tag{8}
 \end{aligned}
$$
By [CycleBlocks (1)](CycleBlocks.md) the right side lifts holomorphically to the universal cover of $|\lambda|<R$ punctured at $1$ for a common $R>1$. On the entire cover,
$$
                  \log|V|\le C(N+Y_b).
$$
Only the cyclic products need continuation in (8).

## 4. A lower bound and the cost of continuation

At $\lambda_*=t^p$ we claim
$$
                  \log |V(\lambda_*)|\ge-C(N+Y_b)                    \tag{9}
$$
on the initial sheet. Since $h(1)=T(t,\lambda_*)$ and the bound on $\alpha_0$ costs $O(N)$ in log, it suffices to bound $1/T$ there. By [OrbitPhase §3](OrbitPhase.md#3-a-uniform-logarithmic-limit) away from $\lambda_*$,
$$
          \log^-|T(t,\lambda)|\le C N+2Y(g(\lambda))
                                      +\log^-|\lambda-\lambda_*|.
$$

Average over the disk centered at $\lambda_*$ of radius $(1-r)/4$. On this disk $|g'|\ge c |g'(0)|(1-r)$ by Koebe distortion. Thus the average of $e^{\beta Y(g(\lambda))}$ is bounded above by $C |g'(0)|^{-2}(1-r)^{-4}$ for small fixed $\beta$, by [OrbitMinimum](OrbitMinimum.md). By [CycleBlocks (2)](CycleBlocks.md) and Jensen the middle term costs $O(N+Y_b)$ on average. The last term costs $O(N)$. Submean proves (9).

For clarity, the following explicit cover gives a logarithmic cost even if the phase at a satellite root has many branches. Put
$$
     v=\frac{R(1-\lambda)}{R^2-\lambda},\qquad
     w=-\log v,\qquad
     \zeta=\frac{w-\log R}{w+\log R}.
$$
The first variable ranges over the punctured unit disk. The covering half-plane $\Re w>0$ maps to it by $e^{-w}$. The last variable identifies the half-plane with the disk, taking the initial lift at zero multiplier to zero. On the initial multiplier disk the first variable is in the disk of diameter $(0,2R/(R^2+1))$. In particular $|\Im w|<\pi/2$ on this initial lift. Hence
$$
      1-|\zeta_*|^2=\frac{4\log R\,\Re w_*}{|w_*+\log R|^2}
         \ \ge\ \frac{c_R}{1+\log^+(1/|1-\lambda_*|)}
         \ \ge\ \frac{c_R'}N .
$$
Choose a fixed $\rho>0$ so small that $|\zeta|\le\rho$ stays on the initial sheet over $|\lambda|\le1/8$. Apply three circles in $\zeta$ to $V$ at radii $\rho,|\zeta_*|,1$, using the uniform upper bound at the outer radius by a limit. If $|\zeta_*|\le\rho$ use (9) directly.
 We obtain
$$
        \log\max_{|\lambda|\le1/8}|V(\lambda)|\ge -C(N+Y_b)N.
$$
Use (8), the lower bound for $\alpha_0$ and $|\lambda/t^p|\le e/8<1/2$ there to conclude (7). This step uses the extension past the neutral circle. Working just in the original multiplier disk would cost a reciprocal distance in place of the logarithm.

## 5. Summation over all periods

If $m\ge C'(N+Y_b)N$ with $C'$ sufficiently large, then (7) and the truncation estimate for $f_\infty-f_m$ give
$$
                   \log\max_{|z|\le1/2}|f_m(z)|\ge-C(N+Y_b)N.
$$
Otherwise use the crude $O(N^2+m)$ bound in §2. In both cases after change of variables the full absolute error on $H$ in (2) is bounded by $C a_H(N+Y_b)N$.

For each fixed component the error is $o_H(N^2)$ uniformly. To verify this consider subsequences where $|t|$ stays bounded away from one or tends to one. In the first case all upper estimates for the analytic functions in (6) are uniform on $|z|\le1+c$ for some $c>0$, and $|h(1)|=|T(t,t^p)|$ is bounded below by compactness. Thus the three-circles estimate from §3 gives a constant lower bound for the maximum modulus on the half disk. Since $m\to\infty$ the same holds for $f_m$. In the second case
$$
       f_m(0)=T_\ell(t,0)=\sum_{j=0}^\ell t^j/D_j(b)
$$
belongs to a fixed finite set of polynomials in $t$ with constant coefficient one. Near the time circle each modulus is bounded below by $c_H(1-|t|)^p$, by factoring off the zeros on that circle. Thus the inner integral costs $O_H(N)$ and the outer one costs $O_H((1-r^2)N^2)=o_H(N^2)$.

Finally $\sum_H a_H(1+Y_b)<\infty$. Dominated convergence completes (2).

### The roots at one fixed time

For $0<|t|<1$ fixed, dividing (2) by $n$ and taking distributional Laplacians on each component gives
$$
      \frac1{m_H}\sum_{\alpha\in H:\ Q_n(t,\alpha)=0}\delta_\alpha
         \ \longrightarrow\
         (\varphi\mapsto g_H(|t|^p e^{i\varphi}))_*\,\frac{d\varphi}{2\pi}.
$$
In fact the divisor of $S_n$ subtracts $m_H$ copies of the center. In the multiplier disk the Laplacian of $\log^+(r/|\lambda|)$ divided by $2\pi$ is circle probability on $|\lambda|=r$ minus unit mass at zero. Conformality transports this signed measure. The limiting mass is one in the component and confinement gives probability at every large $n$, so the local distributional statement implies weak convergence. This argument allows isolated roots inside the limiting circle.

## 6. A finite check on the reversed sum

For $m\ge1$ in (4), $0<|t|<1$, put $U=\prod_{mp\le j<n}2P_j(g(\lambda))$. Then at the center
$$
   \left(1-\frac{\lambda}{t^p}\right)\frac{Q_n(t,g(\lambda))}{t^{mp} U}
    \equiv\sum_{i=0}^\ell\frac{t^i}{E_i}
           +\frac{\lambda}{t^p}\sum_{i=\ell+1}^{p-1}\frac{t^i}{E_i}
                          \pmod{\lambda^{m+1}} .                    \tag{10}
$$
Indeed $(1-z)f_m\equiv h$ to this order by (4), and $\lambda^m/D_{mp}\equiv\alpha_0$ by telescoping. Cancel that unit and use (8). Both sides have finite Laurent-polynomial dependence on $t$, so the identity holds for all nonzero $t$ as a congruence.

The [exact tests](check_clock_sheets.py) calculate the multiplier and $E_i$ on the actual lifted cycles by iteration in the local ring at the centers. They check (10) and independently lift the local factors of $Q_n$ by division, recovering the signed powers of the root displacements in [ClockSheets (1)](ClockSheets.md) by Newton's identities. All centers of periods one through five are included at depths five through eight. These tests address the finite algebra only.
