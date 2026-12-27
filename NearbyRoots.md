# Using neighboring roots and omitting the selected one

Informal proof for review, 27 December 2026. In the [shifted root sum](RotatedRoot.md), put $f_c(z)=z^2+c$, $P_m=f_c^m(c)$, $D=2^m$, $R=D^2$ and $a=|M|/\pi$. For each parameter root $P_m(c)=T$ start at the dynamical root $z=c$ of $f_c^m(z)=T$. Move $\ell$ places by winding the target $\ell$ times around its circle with $c$ held fixed. Call the result $z_\ell(c,T)$ and write
$$
 S_m(\ell)=\frac{\displaystyle
    \sum_{P_m(c)=2R}|z_\ell(c,2R)|^2-\sum_{P_m(c)=R}|z_\ell(c,R)|^2}
    {2\log2}.
$$

Here are two results.

1. The original limit $S_m(0)\to a$ can be obtained using **only moved roots**, with signs after taking squares,
$$
 \boxed{\displaystyle
 a=\lim_{m\to\infty}
    \frac{56S_m(1)-28S_m(2)+8S_m(3)-S_m(4)}{35}.}                     \tag{1}
$$
One can even omit all $|\ell|<c_0 m/\log m$ for a fixed $c_0>0$, using $O(\log m)$ terms with total absolute weight at most three. The [exact check](check_nearby_roots.py) tests the interpolation weights.

2. For a single fixed integer $\ell\ne0$ there is a common $L\in[0,+\infty]$ with
$$
                  \liminf_m S_m(\ell)=a-\ell^2L .                    \tag{2}
$$
The equality $L=0$, equivalently convergence to $a$ even for one place, is decided by **one rational coefficient growth test**. Use the exterior map $\Psi=\Phi^{-1}$ and the dynamical inverse Böttcher map $\psi_c$. Define
$$
 \begin{aligned}
 K(z)&=\psi'_{\Psi(1/z)}(1/z)=\sum_{j\ge0}\kappa_j z^j
       =\prod_{i\ge0}\left(z^{2^i} P_i(\Psi(1/z))\right)^{-1},\\
 L=0&\quad\Longleftrightarrow\quad
                  \sum_{j\le N}\kappa_j^2=o\big(N\log^2 N\big).
 \end{aligned}                                                       \tag{3}
$$
Here the prime differentiates the dynamical argument alone. Replacing $L=0$ by $L<\infty$ replaces little-oh by big-oh. This is the series $E^2$ from [AtOne](AtOne.md#the-square-root-at-the-endpoint). Each coefficient is rational and uses finitely many factors. For example put $C(z)=z\Psi(1/z)$ and $A_0=C$, $A_{i+1}=A_i^2+z^{2^{i+1}-1}C$. For sufficiently large $i$, $A_i=1$ to any prescribed order, which determines $C$ successively with rational coefficients.

I have not determined $L$. The formulas still leave a limit to evaluate and give no finite value of $a$.

## 1. The size of the dynamical derivative

Use normalized angular means and $L^2$ norms on circles. For $w$ outside the unit circle write $c=\Psi(w)$,
$$
 H_\rho(w)=e^{-\rho}\psi_c(e^\rho w),\qquad
 Z(w)=\partial_\rho H_\rho(w)|_{\rho=0}=w K(1/w)-\Psi(w).
$$
These functions are holomorphic when $\log|w|>0$ and $\Re\rho>-\tfrac12\log|w|$. In particular $H_0=\Psi$. The product in (3) follows by differentiating at fixed $c$ along the escaping orbit. Differentiating in the parameter as well gives
$$
 K(1/w)=\Psi'(w)\sum_{i\ge0}1/D_i(c),\qquad D_i(c)=(f_c^i)'(c).       \tag{4}
$$
Indeed $P_j'(c)/D_j(c)$ is the partial sum through $j$, and $P_j(\Psi(w))=\psi_c(w^{2^j})$. The parameter derivative of $\psi_c$ at the last argument tends to zero, and $D_j$ tends to infinity.

On $|w|=e^t$, $t\downarrow0$, the time to exceed radius four is $O(\log(1/t))$ by the escape rate, since the dynamical Green function is uniformly bounded on that disk for bounded $c$. Until then the [cubic estimate](Cubic.md) gives $|D_i|^{-1}\le(i+1)^3$, since the parameter escapes. Afterwards the reciprocals decay geometrically. By the area theorem $\|\Psi'\|_2^2=o(1/t)$, using dominated convergence on $t j e^{-2jt}$ against the summable $j|b_j|^2$ of the Laurent coefficients of $\Psi$. Therefore
$$
         M(t):=\|K(1/w)\|_2^2=o\big(t^{-1}\log^8(1/t)\big).          \tag{5}
$$

## 2. Extrapolation

Set $t_m=\log R/D$, $s_m=\log(2R)/D$ and $\gamma_m=2\pi/D$. On Laurent series at infinity define the seminorm
$$
 \|H\|_m^2=\sum_{j\ge1} j\,|[w^{-j}]H|^2
             \frac{1}{s_m-t_m}\int_{t_m}^{s_m}e^{-2ju}\,du.
$$
We have uniformly for integer $\ell$, by [the grid comparison](RotatedRoot.md#2-a-uniform-comparison),
$$
             S_m(\ell)=1-\|H_{i\gamma_m\ell}\|_m^2+o(1).              \tag{6}
$$
To extend the squared norm holomorphically in $\ell$ use the bilinear form with these same weights on the coefficients of $H_{i\gamma_m x}$ and $H_{-i\gamma_m x}$. Call one minus the resulting function $F_m(x)$. Symmetry under conjugation gives the right value at real $x$, and $F_m$ is even.

Write $t=t_m$. On $|w|=e^{t/2}$ and $|\rho|\le t/16$, dynamical univalence on $|\zeta|>e^{t/4}$ and disk distortion at $w$ give
$$
 |H_\rho-H_0|\le C|\rho|(1+|K(1/w)|),\qquad
 |H_\rho-H_0-\rho Z|\le C|\rho|^2 t^{-1}(1+|K(1/w)|).               \tag{7}
$$
Indeed $e^\rho w$ stays within a fixed fraction of the distance to the inner circle. The second estimate follows by Taylor expansion of the normalized univalent map there. Parseval and $j e^{-jt}\le C/t$ bound the squared seminorm by $C/t$ times the squared circle norm here. Thus for some absolute $\delta>0$,
$$
             \sup_{|x|\le \delta m} |F_m(x)|
                   \le C(1+t M(t/2))=o(m^8),                        \tag{8}
$$
using also $\|H_0\|_m\le1$. The same coefficient estimate justifies holomorphy on this disk, taking $\delta$ with slack.

Interpolate an even function at zero from squared nodes $x_j^2$, for positive distinct integers $x_j$. The weights are
$$
                 b_j=\prod_{k\ne j}\frac{x_k^2}{x_k^2-x_j^2}.
$$
With $h$ nodes this eliminates the even Taylor terms of degrees $2,\ldots,2h-2$. If $q=\max x_j/(\delta m)<1$, the absolute error on $F_m$ is bounded by
$$
              \sum_j|b_j|\,\frac{q^{2h}}{1-q^2}
                        \sup_{|x|\le\delta m}|F_m(x)|.
$$
Taking $1,2,3,4$ gives (1) by (6) and (8).

For a larger gap let $h=\lceil10\log m\rceil$, $k=\lfloor\delta m/(4h)\rfloor$. Use $h+1$ nodes $k,2k,4k,6k,\ldots,2hk$. Then $q\le1/2$. The weights of the last $h$ nodes are
$$
                \frac{-1}{4j^2-1}
            \frac{2(-1)^{j+1}(h!)^2}{(h-j)!(h+j)!},\quad 1\le j\le h .
$$
Their absolute sum is less than one by telescoping, so the first weight has modulus at most two. This proves the growing gap claim and keeps the error in (6) negligible.

## 3. A single shift

Put $A_m=\gamma_m^2\|Z\|_m^2$ for $m\ge2$. We prove
$$
                        L=\limsup_{m\to\infty} A_m .                 \tag{9}
$$
First $A_m=O(m^6)$ by Parseval at $t_m/2$ and (5). Introduce
$$
                   B_m=1+\sup_{n\ge2} 2^{-|m-n|/2}A_n .
$$
The required estimate for the Taylor remainder in (7) uses
$$
                    1+M(t_m/2)\le C\,2^m m B_m .                    \tag{10}
$$
To check it put $X_n=1/t_n\asymp 2^n/n$ and $Z_j=[w^{-j}]Z$. On $X_{n-1}< j\le X_n$ for $n\ge3$, the weights in $\|Z\|_n^2$ are bounded below by $c X_n$, since $s_n/t_n$ is bounded. Thus
$$
             \sum_{X_{n-1}< j\le X_n}|Z_j|^2\le C\, 2^n n A_n .
$$
Use $\kappa_{j+1}=Z_j+[w^{-j}]\Psi$ and sum with factor $e^{-j t_m}$. The terms from $\Psi$ and the finitely many missing indices are bounded. For $n\le m$ the terms divided by $2^m m B_m$ are at most $C2^{-(m-n)/2}$. For $n>m$ they are bounded by
$$
 C 2^{3(n-m)/2}(1+n-m)\exp\big(-c\,2^{n-m}/(1+n-m)\big).
$$
This gives (10). By (7) the error for fixed $\ell$ satisfies
$$
 \|H_{i\gamma_m\ell}-H_0-i\gamma_m\ell Z\|_m^2
            \le C_\ell D^{-4}t_m^{-3}(1+M(t_m/2))
            \le C_\ell B_m/m^2.                                     \tag{11}
$$
Since both $Z$ and $H_0$ have real coefficients, the squared seminorm of $H_0+i\gamma_m\ell Z$ is exactly $\|H_0\|_m^2+\ell^2 A_m$. For bounded $A_m$, (11) and (6) give $S_m(\ell)=a-\ell^2 A_m+o(1)$.

If $A_m$ is unbounded, start at any sequence of indices $l$ with $A_l\to\infty$. Choose $m$ maximizing $2^{-|l-m|/2}A_m$, possible by polynomial growth. Then $A_m\ge A_l$ and $B_m=1+A_m$ by the triangle inequality on indices. Along these $m$ the error norm in (11) is $o(\sqrt{A_m})$. This gives $S_m(\ell)\to-\infty$ there. Thus (2) and (9) hold also in this case.

Finally, $A_m\to0$ implies the little-oh estimate in (3) by the same dyadic block sum through $X_m$, since $2^m m\asymp X_m\log^2 X_m$ and consecutive $X_m$ have bounded ratios. In reverse, the coefficient bound gives $M(t_m/2)=o(2^m m)$ by summing with the same exponential factor. Parseval at $t_m/2$ yields $A_m\le C D^{-2}t_m^{-1}(1+M(t_m/2))=o(1)$. The bounded versions follow in the same way.

The estimates explain why the control of a signed combination can be stronger than the available control of an individual shift. In particular, even if the loss is unbounded along subsequences, (1) still holds.
