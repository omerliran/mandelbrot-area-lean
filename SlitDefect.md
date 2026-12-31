# A boundary defect in the finite square root recursion

December 31, 2026. Informal calculation. Let $\Psi$ be the parameter exterior map from the exterior unit disk onto the complement of the Mandelbrot set, normalized by $\Psi(w)\sim w$. With $C(s)=s\Psi(1/s)$ the area theorem gives
$$
 a=|M|/\pi=1-\sum_{m\ge2}(m-1)|[s^m]C|^2.
$$
There is a tempting shortcut through the normalized quadratic lift. Stop at the slit map of $[-2,2]$, whose area is zero and whose Grunsky matrix is explicit. Repeat the lift with the critical value marked anew at each step. This matches arbitrarily many exact Taylor coefficients. But **the area obtained by using all its coefficients stays strictly below the answer**, even in the limit superior. We prove an explicit defect at the single scale $1-s\asymp2^{-n}$.

## 1. Which recursion

Use the branch at infinity normalized to have linear coefficient one. Set
$$
 X_0(v)=v+v^{-1},\qquad
 X_{j+1}(v)^2=s\big(X_j(v^2/s)-X_j(1)\big),\qquad C_j(s)=X_j(1).
 \tag{1}
$$
In particular $X_1(v)=v-s/v$ and $C_2(s)^2=(1-s)(1+s^2)$. For $0<|s|<1$, $X_j$ with $j\ge1$ is odd and univalent outside $|v|=\sqrt{|s|}$. In the induction the radicand is nonzero in this exterior by injectivity of $X_j$ at and beyond 1, using the explicit formula to start. The square root divided by $v$ is normalized at infinity and the oddness gives injectivity. These functions are holomorphic in $s$ on the disk at $|v|\ge1$, with the removable values at zero for $j\ge1$ given by $X_j(v)=v$. For example one can iterate with $H_j(t)=tX_j(1/t)$ using
$$
 H_{j+1}(t)^2= H_j(st^2)-st^2 H_j(1).
$$

The fixed germ is $X(v)=s\psi_c(v/s)$ with $c=\Psi(1/s)$ and $\psi_c$ the dynamical inverse Böttcher map at infinity. Indeed $\psi_c(1/s)=c$ and $\psi_c(z)^2=\psi_c(z^2)-c$ give (1). The equation for $H$ increases the order of agreement in $s$ by at least one because the difference on the right vanishes at $t=0$ before substitution into the first term. In particular $C_n-C=O(s^n)$ at zero. For clarity about these germs, the escape level of the critical point is $(\log |1/s|)/2$. Thus the normalized $X$ is odd univalent for $|v|>\sqrt{|s|}$ by the exterior Böttcher coordinate. It depends holomorphically on the parameter there, first near infinity and then by pulling back through noncritical points. At $s=0$ it extends with value $v$ for $|v|\ge1$. Indeed by the area theorem on the exterior of radius $\sqrt{|s|}$ its negative Laurent coefficients $d_m$ satisfy $\sum m |d_m|^2|s|^{-m}\le |s|$. Cauchy–Schwarz gives $X(v)-v=O(|s|)$ uniformly on $|v|\ge1$.

We prove
$$
 \liminf_{n\to\infty}\sum_{m\ge n}(m-1)|[s^m]C_n|^2\ \ge\ (1120000)^{-2}. \tag{2}
$$
The constant is deliberately loose. No numerical area data enter. The summands through $n-1$ therefore give the correct limit and including the remaining terms introduces a strictly positive excess in the subtracted sum.

## 2. Real trajectories and a derivative comparison

Fix $n\ge2$ and $0<x\le1/2$. Take $\delta=x/2^n$, $w=e^\delta$, $s=w^{-1}$ and $q=x^2$. In logarithmic coordinates
$$
 U_j(u)=wX_j(e^{u/2^j}/w),\qquad
 U_1(u)=2\sqrt w\sinh((u-\delta)/2),\qquad
 U_{j+1}(u)^2=U_j(u)-U_j(2^j\delta).
$$
We use positive square roots above the marks. Divide $U_1$ by $\chi=\sqrt w\,\delta$ and let
$$
 \begin{aligned}
 t_i&=(2^i-1)\frac{\sinh(\lambda_i x)}{\lambda_i x},&
 \lambda_i&=(2^i-1)/2^{n+1},\qquad 0\le i\le n,\\
 V_1(t)&=t,& B_i&=V_i(t_i),\qquad V_{i+1}(t)=\sqrt{V_i(t)-B_i}.
 \end{aligned}
$$
Use the continuous quotient at zero. Then
$$
 C_n(e^{-\delta})=w^{-1}\chi^{2^{1-n}} B_n.
 \tag{3}
$$
For $D=25/24$ and $i<j$,
$$
 2^j-2^i\ \le\ t_j-t_i\ \le\ D(2^j-2^i)
$$
by the mean value theorem and $\cosh(1/4)<D$. Dots denote derivatives in $q$ at fixed $n$. The positive Taylor series gives $\dot t_{i+1}\ge8\dot t_i$ for $i\ge1$.

The competing factor comes from differentiation in $t$ with all $B_j$ **fixed**. We claim
$$
 \frac{V_i'(t_i)}{V_i'(t_{i+1})}\le7,\qquad
 t_i V_i'(t_i)\ge B_i/7,\qquad B_i\ge1/100. \tag{4}
$$
Use the first inequality when $i<n$. These hold directly at $i=1$. For $i\ge2$ put
$$
 b=t_{i-2},\quad a_0=t_{i-1},\quad u=t_i,\quad v=t_{i+1},\quad
 f=V_{i-1},\quad R=(f')^{-1/2}.
$$
Here $v$ is needed only when $i<n$. On $(b,\infty)$, $R$ is positive, nondecreasing and concave. Indeed $f$ is increasing and concave. Its Schwarzian $Sf=f'''/f'-(3/2)(f''/f')^2$ is nonnegative by the chain rule and $S\sqrt{t}=3/(8t^2)$, so $R''=-R\,Sf/2\le0$.

Let $r=R(v)/R(u)\le (v-b)/(u-b)$. With $\ell$ the line interpolating $R$ on $u,v$, we have $R\le\ell$ on $[a_0,u]$ and $R\ge\ell$ on $[u,v]$. Integrating $R^{-2}$ and comparing with $\ell^{-2}$ gives
$$
 \frac{f(v)-f(a_0)}{f(u)-f(a_0)}\le \frac{v-a_0}{u-a_0}\frac1r.
$$
Indeed the ratio of the integrals on $[u,v]$ and $[a_0,u]$ can only increase under the replacement. Thus
$$
 \frac{V_i'(u)}{V_i'(v)}
 =r^2\sqrt{\frac{f(v)-f(a_0)}{f(u)-f(a_0)}}
 \le D^2\sqrt{3(7/3)^3}<7.
$$
Also $(t-b)^2 f'(t)$ is nondecreasing by concavity of $R$. Consequently
$$
 \begin{aligned}
 f(u)-f(a_0)&\le f'(u)\frac{(u-b)(u-a_0)}{a_0-b},\\
 \frac{f(v)-f(u)}{f(u)-f(a_0)}
 &\ge\frac{(v-u)(a_0-b)}{(u-a_0)(v-b)}\ge\frac{2}{7D^2}.
 \end{aligned}
$$
The first inequality gives $u V_i'(u)/B_i\ge1/(6D)$. The second gives
$$
 B_{i+1}^2=V_i(v)-V_i(u)\ge B_i\big(\sqrt{1+2/(7D^2)}-1\big)\ge B_i/10 .
$$
This last estimate also holds at $i=1$ by the bounds on the marks. Induction proves (4).

## 3. The response to all moving marks

The inverse chain is $F_1(z)=z$, $F_{i+1}(z)=F_i(z^2+B_i)$. Differentiate the identity $t_m=F_m(B_m)$, propagating each variation of $B_i$ from its own level. It gives
$$
 \dot t_m=\sum_{i=1}^m F_i'(V_i(t_m))\,\dot B_i
         =\sum_{i=1}^m\frac{\dot B_i}{V_i'(t_m)}.
$$
For $i\le m$ the ratio $V_i'(t_m)/V_i'(t_{m+1})$ increases with $i$ by the square root recursion, so it is at most 7 by (4). Starting from $\dot B_1>0$, the contributions of $i\le m$ to the equation at $m+1$ are therefore nonnegative and sum to at most $7\dot t_m\le(7/8)\dot t_{m+1}$. This proves inductively
$$
 \dot B_n\ge V_n'(t_n)\dot t_n/8,\qquad
 \frac{\dot B_n}{B_n}\ge\frac1{56}\frac{\dot t_n}{t_n}
 \ge\frac1{56}\frac{\lambda_n^2}{6D}\ge\frac1{2800}.
$$
At $x=1/2$, $dq/dx=1$ and the prefactor in (3) is increasing in $x$ and at least $1/4$. For the latter bound take logarithms and use $2^{1-n}(n+1)\le 3/2$ and $\delta\le1/8$. We obtain
$$
 \left.\frac{d}{dx}C_n(e^{-x/2^n})\right|_{x=1/2}
 \ \ge\ \frac1{1120000}.
$$

## 4. Applying the correct weights

Let $P_{n-1}$ be the degree $n-1$ Taylor truncation of $C$ and $g=C_n-P_{n-1}$. Use $\mathcal D(g)=\sum_m m|[s^m]g|^2$. Since $\mathcal D(C)<\infty$, the contribution of $P_{n-1}$ to the derivative just bounded is $O(n2^{-n})$ by Cauchy–Schwarz. For $s=e^{-x/2^n}$ another Cauchy–Schwarz estimate gives
$$
 (1-s^2)|g'(s)|\le\sqrt{\mathcal D(g)},\qquad
 2^n(1-s^2)/s=2^{n+1}\sinh(x/2^n)\ge2x.
$$
Together at $x=1/2$ they give (2) because $g$ starts in degree $n$ and the sum in (2) is at least $(1-1/n)\mathcal D(g)$.

The argument is specific to this terminal condition. It does not preclude a different terminal condition, removing a computable defect before taking a limit, or polarizing between two approximations. It supplies no finite expression for $a$.
