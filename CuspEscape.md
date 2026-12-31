# The small escape probabilities at the cusp

Informal proof, 31 December 2026. We complete the lower bound in [TwoRadii (2)](TwoRadii.md#1-results). Write
$$
   c=(1-s^2)/4,\quad z=(1+s)/2,\quad z'=(1-s)/2,\quad
             \delta=|s|,\quad \phi=\arg s .
$$
For $0<\delta$ sufficiently small and $|\phi|\le\phi_0$ for an absolute $\phi_0>0$ small enough, the fixed point $z'$ is attracting, since $|1-s|<1$. We show
$$
                  \boxed{\displaystyle \tau(c)=O(\delta)}            \tag{1}
$$
uniformly in this sector. The matching lower bound is in TwoRadii. It is useful to keep a sector of positive width in the proof since we need a planar area statement.

## 1. The reciprocal coordinate

At the fixed point $z'$ a rotation and dilation about $z'$ has no effect. For the other choice the initial point after the change is $X=z+A e^{i\theta}(z'-z)$ where $A=2$ or 4. The coordinate $v=(z-X)/s$ starts at $A e^{i\theta}$ and the ordinary dynamics is
$$
                    v\longmapsto (1+s)v-sv^2 .
$$
Set $w=1-1/v$. Then
$$
    w_0=1-A^{-1}e^{-i\theta},\qquad
    a_j=\frac{w_j}{1-w_j},\qquad
    \frac{w_{j+1}}{w_j}=1-\frac{s}{1-sa_j},\qquad
    \frac{1-w_{j+1}}{1-w_j}=\frac1{1-sa_j}.                           \tag{2}
$$
The limiting case $w=0$ corresponds to the attracting fixed point.

Take $\delta<10^{-3}$ and $|\phi|\le1/100$. Stop when $|1-w_j|\le100\delta$ or $|w_j|\le1/2$. Before stopping $|w_j|\le3/2$ by induction. Indeed $|sa_j|\le0.015$, so
$$
       |s/(1-sa_j)-\delta|\le0.03\delta,\qquad
       |w_{j+1}|\le(1-0.97\delta)|w_j|.
$$
If the smaller disk $|w_j|\le1/2$ is reached the same estimate applies forever and the point converges to $z'$. All formulas up to a stop have nonvanishing denominators. A stop occurs by $2/\delta$ steps. Hence every escape must have a first hit $N$ of $|1-w_N|\le100\delta$.

Starting with $|\arg w_0|\le\pi/6$, each step up to that hit changes the argument by at most $0.04\delta$ by (2). Consequently $\Re w_j\ge0.4$ for $j<N$, and
$$
        \Re(w_j-w_{j+1})\ge0.3\delta .
$$
In particular the points $1-w_j$ have strictly increasing real parts. We obtain
$$
                 \sum_{j<N} \delta^2(1+|a_j|^2)=O(1).                \tag{3}
$$
To see this, group the points by intervals of length $\delta$ in the real part of $1-w_j$. There are boundedly many points per interval. The few intervals near zero use $|1-w_j|>100\delta$, and the other bounds sum as reciprocal squares.

## 2. The cancellation of the logarithmic error

Use the principal log of $w_j$ and continue the argument of $1-w_j$ along the successive straight segments up to the hit. No segment passes through zero since the final ratio in (2) is close to one. This second argument changes by a bounded amount in total displacement, since the polygon crosses the imaginary axis at most once and on each side stays in a half-plane. The changes of logarithm at individual steps are the small branches given by (2). Therefore
$$
  B_j=\frac{\log w_j}{s}+\log(1-w_j)
$$
satisfies
$$
 \begin{aligned}
 B_{j+1}-B_j
  &=\frac1s\log\left(1-\frac{s}{1-sa_j}\right)-\log(1-sa_j)\\
  &=-1-\tfrac12s+O\big(\delta^2(1+|a_j|^2)\big).
 \end{aligned}                                                       \tag{4}
$$
The two terms linear in $sa_j$ cancel. The error estimate follows from the Taylor expansions on $|sa_j|\le0.015$. Estimating the first logarithm in isolation would retain a term with a potentially growing absolute sum.

By (3), (4) and $N\le2/\delta$, the imaginary displacement of $B_j$ is bounded by an absolute constant. Since $\log w_N=O(\delta)$, a necessary condition for escape is
$$
       |\Im(e^{-i\phi}\log(1-A^{-1}e^{-i\theta}))|\le C\delta .       \tag{5}
$$
At $\phi=0$ the function inside the absolute value has precisely two zeros on the angular circle, at $0,\pi$, both simple. On small fixed neighborhoods its derivative with respect to $\theta$ stays bounded away from zero for $|\phi|\le\phi_0$ sufficiently small. On the compact complement the function is bounded away from zero. This works for both values of $A$. Thus the set in (5) has length $O(\delta)$, proving (1).

## 3. Lower mass and support

On this sector $s\mapsto c$ is injective with area Jacobian $|s|^2/4$. For all sufficiently small $u>0$, (1) places its subregion $0<|s|\le u/C'$ in $\{\tau\le u\}$ for a sufficiently large fixed $C'$. This gives a lower bound by a positive constant times $u^4$. Monotonicity gives the required bound on $0<u\le1$ after decreasing the constant.

In fact the support of $\nu$ contains $[0,1/2]$. In the main component, only choosing the repelling fixed point for the center can cause escape. Conditional on that center, the probability varies continuously from its cusp limit zero on the positive real $s$ axis to one at $s=1$ ($c=0$). At $c=0$ the filled set is the unit disk, the center is one, and the two radii are 2 and 4. Even the smaller circle lies outside the disk except for a tangency. Hence the full $\tau$ ranges up to $1/2$. We check continuity on the whole component, which ensures positive parameter area over every open interval of values in this range.

Here the Julia set is a Jordan curve with the dynamics conjugate to angle doubling. Indeed the immediate basin of the attracting fixed point is completely invariant, since it contains the critical point. Its boundary is the Julia set, and it is a Jordan domain by the hyperbolic polynomial result recalled in [Belk and Forrest §3.2.2](https://link.springer.com/article/10.1007/s00208-025-03238-y). Use the exterior Riemann map for the conjugacy. Any regular subarc would contain a relatively open arc, mapping onto the full curve under a suitable iterate. Since there are no critical points on the curve this would make the entire curve regular $C^1$, forcing every repelling multiplier to be real by tangent invariance.

For nonreal $s$ already $1+s$ is nonreal. For real $0<s<2$ and $s\ne1$ we have $-3/4<c<1/4$ with $c\ne0$. A period-three cycle has multiplier $8(1+c+cT)$ with $T^2+T+c+2=0$, which is nonreal. For completeness, the cubic
$$
 P_T(X)=X^3-TX^2+(c-1-T)X-1-c-cT
$$
satisfies
$$
 P_T(X)P_{-1-T}(X)=\frac{f_c^3(X)-X}{f_c(X)-X},\quad
 (X+T)P_T(X)=X+f_c(X)+f_c^2(X)-T
$$
by multiplication. All roots of the quotient have exact period three since both fixed point multipliers have modulus different from one. Each triple has the indicated sum, and hence is the triple in one cubic, with multiplier eight times its product. All are repelling here.

Thus except at $c=0$ there is no regular subarc. The density argument of [TwoRadii §3](TwoRadii.md#3-circle-intersections) applies to both nondegenerate circles at every such parameter. At zero we already checked their boundary intersections directly. Almost every rotation is therefore in one of the two open alternatives of attraction or escape. Dominated convergence proves the claimed continuity.
