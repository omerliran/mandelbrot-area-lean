# Testing the contact measure with the exterior map

1 January 2027. Informal proof. Use the [projected contact trace](TraceProjection.md)
$$
 R_n(c)=\frac1n\sum_{\substack{k\mid n\\k>1}}\varphi(k)
   \sum_{f_c^{n/k}(z)=z}\frac1{1-((f_c^{n/k})'(z))^k},
 \qquad r_b=\operatorname{Res}_b R_n .
$$
Let $M$ be the Mandelbrot set and $a=|M|/\pi$. Its mixed moment satisfies $-\sum_b\bar b\,r_b=A_n$, $A_{m!}\to a$. We prove that a large class of replacements for $\bar b$ gives a limit of zero. The first result applies to polynomials of degree up to $\exp(c n^{1/4})$ for a small absolute $c>0$. The second concerns the **whole** reflected Laurent series with arbitrary Abel damping.

## 1. A bound on all the contours

Write $\Phi$ for the normalized exterior parameter coordinate, $G_M=\log|\Phi|$, and $\Psi=\Phi^{-1}$. On $G_M(c)=\gamma$ for small $\gamma>0$, let $\tau\gtrsim1/\log^3(2/\gamma)$ be as in [ContourPressure](ContourPressure.md). Then
$$
 \boxed{\displaystyle
 |R_n(c)|\le C\gamma^{-6}\frac{e^{-n\tau/2}}{1-e^{-n\tau/2}}.}        \tag{1}
$$
Indeed for $rk=n$ each fixed point of $f_c^r$ has derivative $\Lambda$ with $|\Lambda|^k\ge e^{\tau n/2}$. Use $|1-\Lambda^k|^{-1}\le|\Lambda|^{-k}/(1-e^{-\tau n/2})$, [ContourPressure (7)](ContourPressure.md) with power $k\ge2$, and $\sum_{k\mid n}\varphi(k)=n$.

Let $P$ be any polynomial of degree at most $D$. On $|w|=e^\gamma$ we have $|\Psi'(w)|\le C/\gamma$ by Cauchy's estimate on a disk of radius comparable to $\gamma$, using boundedness of $\Psi$ on a fixed annulus adjacent to the circle. Thus the contour has length at most $C/\gamma$. Applying the maximum principle to $P/\Phi^D$ and integrating (1) gives
$$
 \left|\sum_b P(b) r_b\right|\le
 C\|P\|_M\gamma^{-7}e^{D\gamma}
                      \frac{e^{-n\tau/2}}{1-e^{-n\tau/2}} .          \tag{2}
$$
Here $\|P\|_M$ is the sup norm on $M$. Two choices illustrate the range.

* For any fixed $K$, the bound is exponentially small relative to $\|P\|_M$ uniformly over $D\le Kn$. Choose a fixed small $\gamma$ with $\tau/2>K\gamma$.
* For $D\le\exp(c_0 n^{1/4})$ choose $\gamma=\exp(-c_0 n^{1/4})$. Then $D\gamma\le1$ and $n\tau/2\ge c\, c_0^{-3} n^{1/4}$ for large $n$ with an absolute $c>0$. Choose $c_0$ sufficiently small to absorb the factor $\gamma^{-7}$ with room to spare. Thus the bound is $C\|P\|_M\exp(-c_1 n^{1/4})$ for some $c_1>0$.

By [TraceProjection (2)](TraceProjection.md), $A_n\ge3/8-o(1)$ from the main component alone. A polynomial of the second degree range matching even the scalar to $o(1)$ would therefore require norm at least a positive constant times $\exp(c_1 n^{1/4})$.

## 2. The infinite reflected series

Write
$$
 \Psi(w)=w+b_0+\sum_{j\ge1}b_j w^{-j},\qquad
         m_{j,n}=\sum_b r_b F_j(b),
$$
where $F_j$ is the polynomial part of $\Phi^j$ at infinity, $F_0=1$. The Laurent expansion on $|w|>1$ is
$$
                 \Psi'(w) R_n(\Psi(w))
                    =\sum_{j\ge0}m_{j,n}w^{-j-1}.                  \tag{3}
$$
Indeed integrate against $w^j$ on a large circle. In the parameter variable the integral uses $\Phi^j R_n$, whose coefficient at $c^{-1}$ only sees the polynomial part of $\Phi^j$ since $R_n(\infty)=0$. The residue theorem gives (3), with the full exterior domain following by analyticity.

Equation (1) bounds each moment by $C\gamma^{-7}e^{(j+1)\gamma} e^{-n\tau/2}/(1-e^{-n\tau/2})$. At $\gamma=\exp(-c_0 n^{1/4})$ with $c_0$ small enough, we can even sum,
$$
             \sum_{j\ge0}e^{-2j\gamma}|m_{j,n}|
                              \le C\exp(-c_2 n^{1/4}).               \tag{4}
$$
This costs one additional factor $O(1/\gamma)$, absorbed by the same choice with a smaller $c_0$ if necessary.

The reflected coefficients satisfy a stronger statement for **any** damping,
$$
 \boxed{\displaystyle
       \lim_{n\to\infty}\sup_{0<x<1}
                \left|\sum_{j\ge0}\bar b_j x^j m_{j,n}\right|=0 .}   \tag{5}
$$
For $\rho>1$ let $K_\rho=\{G_M\le\log\rho\}$ and $D$ be a centered disk containing it in its interior. Then
$$
 \sum_{j\ge0}\bar b_j\rho^{-2j}m_{j,n}
       =\frac1{2\pi i}\oint_{\partial K_\rho}\bar c\,R_n(c)\,dc
       =-\int_{D\setminus K_\rho} R_n(c)\,dm(c),\quad dm=dA/\pi .
                                                                    \tag{6}
$$
The first equality follows from (3) on $|w|=\rho$ with
$\overline{\Psi(w)}=\rho^2/w+\bar b_0+\sum_{j\ge1}\bar b_j\rho^{-2j}w^j$.
For the second use Cauchy–Green on the annulus. The outer integral vanishes since $\bar c$ there is a constant divided by $c$ and $R_n(\infty)=0$.

On any bounded range $1<\rho\le\rho_0$, choose $D$ once. The right side is uniformly $o(1)$ by [SingleTarget (7)](SingleTarget.md) at target one, which gives $\|R_n\|_{L^1(D\setminus M)}\to0$. For larger $\rho$ use (4) and boundedness of the $b_j$ by the exterior area theorem. This proves (5). The pairing sees only the contribution in the exterior, which vanishes. The missing mixed moment is precisely the one in [TraceProjection (2)](TraceProjection.md).

For fixed $b\in M$, applying the same contour argument to $1/(c-b)$ gives
$$
 \lim_{\rho\downarrow1}\sum_{j\ge0}\bar b_j \rho^{-2j}F_j(b)
             =\bar b-\mathcal C_M(b),\qquad
 \mathcal C_M(b)=\int_M\frac{dm(z)}{b-z}.
$$
Indeed the integral of the kernel on the full centered disk is $-\bar b$ and the integral on $M$ is $-\mathcal C_M(b)$. Local integrability gives the passage to the limit even at boundary points. Thus the direct replacement loses precisely the Cauchy transform. At the poles of the actual trace,
$$
              -\sum_b r_b\mathcal C_M(b)=\int_M R_n\,dm=A_n+o(1).
$$
Recovering the rational function from its exact Laurent data at fixed $n$ and then finding the poles is a different, nonlinear operation. The obstruction above concerns the indicated linear pairings only.

## 3. A sharper rate for the damped square sum

There is a second range where the full list comes under quantitative control. Write $L=1+\log(1/\gamma)$ and let $\tau$ be as above. Equations (9) and (1) in [ContourPressure](ContourPressure.md) give
$$
 \begin{aligned}
 \sum_{f^r(z)=z}|(f^r)'(z)|^{-k}
   &\le C L^2 (1-e^{-r\tau/2})^{-2} e^{-n\tau/2},\qquad rk=n,\ k\ge2,\\
 \sup_{G_M(c)=\gamma}|R_n(c)|
   &\le C L^8\frac{e^{-n\tau/2}}{1-e^{-n\tau/2}} .
 \end{aligned}
$$
The second bound uses $1-e^{-r\tau/2}\gtrsim L^{-3}$ and the same proper-divisor argument as (1).

For $n\ge3$, (3) and a change of variables give
$$
 \sum_{j\ge1} e^{-2j\gamma}\frac{|m_{j,n}|^2}{j}
         =\int_{G_M(c)>\gamma}|R_n(c)|^2\,dm(c).
$$
Here $m_{0,n}=0$ by the order at infinity. The integral inside $|c|\le2$ costs at most four times the square of the displayed supremum by the exterior maximum principle. Outside that disk it is $O(2^{-n})$ by [EscapeBands §4](EscapeBands.md). Consequently, for every $A>0$, taking a sufficiently small $c_A>0$ and
$$
            \gamma=\exp\big(-c_A(n/\log n)^{1/3}\big)
$$
gives $O_A(n^{-A})$ for this entire damped square sum. Indeed $n\tau$ dominates an arbitrarily large multiple of $\log n$ by the choice of $c_A$. [The undamped limit](EscapeBands.md) also vanishes, without the quantitative rate.
