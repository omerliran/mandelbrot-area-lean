# A uniform absolute estimate for the satellite terms

31 December 2026. Informal. Use the [notation of ResidualEnergy](ResidualEnergy.md), $dm=dA/\pi$, $G$ the parameter Green function extended by zero, $\Psi$ the inverse exterior map, $g_U$ the inverse multiplier of an attracting component, $a_U=g_U(0)$, $s_U=|g'_U(0)|$, and $p_U$ its period. This note uses the [weak multiplier escape bound](WeakEscape.md).

## 1. The comparison

Define
$$
      C_N(A)=\sum_{j\le N}j\int_A |\beta_j(c)\beta'_j(c)/c|\,dm(c),
     \qquad E_U(h)=g_U(\{v:1-h\le |v|\le1+h\}).
$$
Suppose equipotentials $\Gamma_t=\{G=t\}$ have length $P(t)\lesssim t^{-\theta}$ for some $\theta>0$ and $0<t\le 1$. The area theorem gives $\theta=1/2$ by Cauchy–Schwarz on the Laurent series of $\Psi'$. One can use some $\theta<1/4$ by [Binder, Ivrii, Prause and Smirnov, Theorem 1.1](https://arxiv.org/pdf/2610.23853v2#page=3) at exponent one, applied to the bounded univalent function $z\mapsto1/\Psi(1/z)$ on the disk. Indeed $M$ contains the disk of radius $1/4$ about zero and $\Psi$ is bounded in an annulus just outside the unit circle. See also [PositiveMeans](PositiveMeans.md). We use the preprint's strict bound only for the improved exponent.

For a reduced turn $a/q$ with $q\ge2$ write $V(U,a/q)$ for the direct satellite at this turn. Put $\epsilon_U=1$ for primitive parents, including the main cardioid, and zero for the others. Write $e(t)=\exp(2\pi i t)$ and $L=\log(2N)$. Uniformly for integers $N\ge2$,
$$
 \boxed{\begin{aligned}
       C_N(M)&\lesssim_\theta N^\theta,\\
       \sum_U C_N(E_U(h))&\lesssim_\theta hN^\theta
                                   &&(0<h\le c_0/L^2),\\
       \sum_U\frac{C_N(V(U,a/q))}{|1-e(a/q)|^{\epsilon_U}}
                        &\lesssim_\theta N^\theta/q^4
                                   &&\text{at each reduced turn.}
 \end{aligned}}                                                       \tag{1}
$$
The collars may overlap, include both sides of the boundaries and fold at the cusps. The denominator power in the last estimate is optimal. The first row alone contributes $m(V)/4$ on $V$ since $\beta_1=-c/2$. For the period-two parent $g_U(v)=v/4-1$ the child areas are $\gtrsim q^{-4}$ by the contact law and area change.

Sum the third inequality over turns with $q\ge Q$ to obtain $O_\theta(N^\theta/Q^2)$. In particular, with $q_V$ the incoming denominator and any $\epsilon>0$, $B>0$,
$$
 \boxed{\displaystyle
    \sum_V\sum_{j\le B q_V^{2/\theta}/\log^{1/\theta+\epsilon}(2q_V)}
            j\int_V|\beta_j(c)\beta'_j(c)/c|\,dm(c)<\infty .}         \tag{2}
$$
Here $V$ ranges over **all** satellites, over all periods and generations. Indeed dyadic bands $2^l\le q_V<2^{l+1}$ cost $O_{\theta,\epsilon,B}(l^{-1-\theta\epsilon})$. With the strict integral means bound this includes some fixed power greater than eight. We give a [larger range for a fixed parent](WakeCutoff.md) separately.

## 2. A distance estimate without a logarithmic loss

Write $d_t(c)=\operatorname{dist}(c,\Gamma_t)$. Then
$$
                  \int_M \frac{dm(c)}{d_t(c)}
                                   \lesssim_\theta t^{-\theta}
                                      \qquad(0<t\le1).               \tag{3}
$$
Choose a nearest point $\Psi(e^{t+i\phi})$ to $c\in M$ and put $d=d_t(c)$. Set $t_j=2^jt$ through the first $t_j\ge1$, and $b_j=t_j|\Psi'(e^{t_j+i\phi})|$. By quarter at height $t$ we have $b_0\lesssim d$. By distortion, $b_{j+1}\lesssim b_j$ and the radial image segment between those heights has length $O(b_j)$. Indeed in logarithmic coordinates the map $w\mapsto\Psi(e^w)$ is univalent on disks of radius $t_j/2$ at real part $t_j$, and boundedly many comparable disks suffice.

Take the first $j$ with $b_j\ge c_1 d/(1+j)^2$ for sufficiently small fixed $c_1>0$. This exists since $d$ is bounded above and the last $b_j$ is bounded below on a fixed compact annulus. We have $b_j\lesssim d$ and $\sum_{i<j} b_i\lesssim d$, so $c$ is within $O(d)$ of the point at height $t_j$.

Split angles into intervals $I$ of length comparable to $t_j$ at level $j$. On each such arc $b_j$ is comparable to its middle value $b_I$ by distortion, so its image has diameter $O(b_I)$ and $\sum_I b_I\lesssim P(t_j)$. All $c$ assigned to $j,I$ lie in a disk of radius $C(1+j)^2 b_I$ and have $d_t(c)\gtrsim b_I$. Their contribution is at most $C'(1+j)^4 b_I$. One can simply use these disks intersected with the distance ranges for a measurable cover. Summing gives
$$
           \int_M d_t(c)^{-1}dm(c)\lesssim
                 \sum_j(1+j)^4 P(t_j)\lesssim_\theta t^{-\theta},
$$
using bounded length also on $1\le t_j\le2$.

## 3. Two scales for polynomial estimates

Write $F_N(c)=(\sqrt{j}\,\beta_j(c))_{1\le j\le N}$. The dynamical area theorem gives $\|F_N\|\le1$ on $M$. Its entries are polynomials of degree at most $N$ by the quadratic recurrence, so Bernstein–Walsh applied to each scalar projection gives
$$
                       \|F_N(c)\|\le \exp(NG(c)).
$$
Also $\|F_N(c)/c\|\le4$ on $M$ by the removable singularity and maximum principle on $|c|\le1/4$. With $t=1/N$, Cauchy on the disk of radius $d_t(c)$ gives $\|F_N'(c)\|\lesssim1/d_t(c)$ on $M$. This and (3) prove the first inequality of (1) by Cauchy–Schwarz.

For $p=p_U$ put $h_U=c_2\min(1,p^2/L^2)$ with small absolute $c_2$. We have
$$
 \begin{aligned}
     \|F_N\circ g_U\|&\le2 &&(|v|\le1+4h_U),\\
     \|(F_N\circ g_U)'\|&\lesssim h_U^{-1} &&(|v|\le1+2h_U).
 \end{aligned}                                                       \tag{4}
$$
Indeed take $c_2$ small enough that $N G(g_U(v))\le\log 2$ there by [WeakEscape (6)](WeakEscape.md#5-a-probability-bound-at-the-boundary), then use Cauchy. The charts are defined on a common larger disk with $|g_U'|\lesssim s_U$, as [proved in Lean](MandelbrotArea/UniformChartBounds.lean).

Split at $p=\eta L$, taking $\eta>0$ so small that $\eta\log 2<\theta/2$. The number of charts with $p\le\eta L$ is $O(N^{\theta/2})$ by the center polynomial degrees. All $s_U$ are bounded by area change. For periods $p>\eta L$ the extension width in (4) is bounded below by a positive constant depending on $\eta$.

Let $d_U=d_t(a_U)$. For $p>\eta L$ on $|v|\le1+2h_U$,
$$
                   \|(F_N\circ g_U)'\|\lesssim_\eta s_U/d_U .
$$
If $d_U$ is at most a large constant times $s_U$, use (4). Otherwise the entire chart image here lies within $d_U/2$ of $a_U$, and Cauchy in the physical disk and the chart derivative bound give the result. We have
$$
                    \sum_U s_U^2/d_U\lesssim_\theta N^\theta         \tag{5}
$$
by (3) on the disjoint quarter disks $B(a_U,s_U/4)$, using $d_U\ge s_U/4$ and the Lipschitz property of the distance.

On the collars $E_U(h)$ in (1) we have $|c|\ge1/8$ for $c_0$ small, by the uniform derivative bound and $|c|\ge 1/4$ on the component boundaries. On pulling back to each chart, one factor of $|g'_U|$ remains in the area integral after applying the chain rule to $F_N'$. Multiplicity only enlarges the resulting upper bound. Thus
$$
         C_N(E_U(h))\lesssim_\eta h
          \begin{cases}
                s_U L^2 & p\le\eta L,\\
                s_U^2/d_U & p>\eta L .
          \end{cases}
$$
Use the count of the low periods, (5), and $N^{\theta/2}L^2\lesssim_\theta N^\theta$ to prove the second inequality of (1).

## 4. A single incoming angle

Set $\zeta=e(a/q)$ and $V=V(U,a/q)$. By [UniformContacts §1](UniformContacts.md),
$$
   |g'_U(\zeta)|\asymp s_U |1-\zeta|^{\epsilon_U},\quad
   s_V\asymp |g'_U(\zeta)|/q^2,\quad
   g_V(1)=g_U(\zeta).
$$
For all sufficiently large $q$, the closed child is in $g_U(B(\zeta,C_3/q^2))$. On this disk $g'_U/g'_U(\zeta)=1+O(C_3/q)$ by the uniform bound on the normalized second derivative and $|1-\zeta|\gtrsim1/q$. Thus the local image covers the required disk by quarter when $C_3$ is large enough.

If the disk fits within the derivative estimate (4), use area change there as for the collars. The disk area is $O(q^{-4})$, yielding
$$
       C_N(V)\lesssim_\eta \frac{|g'_U(\zeta)|}{q^4}
          \begin{cases}
             L^2 & p\le\eta L,\\
             s_U/d_U & p>\eta L.
          \end{cases}                                                \tag{6}
$$
For the remaining $q$, in the low-period case $q^2\lesssim L^2$, use (4) on the child chart itself. This costs at most $C s_V L^2$, so (6) holds with $L^4$ in the first line.

In the high-period case the remaining $q$ are bounded in terms of $\eta$. The child chart gives $O_\eta(s_V)$, sufficient when $d_U$ is at most a large constant times $s_U$. Otherwise $V$ lies in $B(a_U,d_U/2)$ by the contact and diameter bounds. Here Cauchy in the physical disk gives cost $O(s_V^2/d_U)$ by area. These estimates imply the second line of (6) throughout. Summing proves the last assertion of (1) by the low-period count and (5).

This argument leaves a range of larger indices on each satellite and the remaining parts of the primitive components. None of (1)–(3) licenses the full interchange in [the original question](ResidualEnergy.md#4-what-1-does-and-does-not-settle).
