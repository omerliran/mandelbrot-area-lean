# The negative exterior ray as a positive integral

Informal proof, 26 December 2026. I tried to evaluate the area by replacing the repeated square roots with Laplace integrals. A positive integral evaluates the real branch and its continuation recovers the full area. A Bessel limit of the same integral is explicit. Section 5 identifies a scale at which that limit misses the area data. The [Mellin mean](Mellin.md) recovers the area using just the positive ray. A finite expression remains open.

Write $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $p_n(x)=P_n(-x)$, $d=2^n$, $n\ge1$, and $a=|M|/\pi$. Use the normalized inverse $X_n(w)\sim w$ at infinity, with $p_n(X_n(w))=w^d$. Its limiting map is $X(w)=-\Psi(-w)$, where $\Psi$ is the inverse exterior parameter map. Thus the Laurent coefficients $a_m$ of $X$ are the usual $b_m$ times $(-1)^{m+1}$, for $m\ge 1$.

## 1. The integral

Set
$$
 K(x,y)=\frac{\exp(-x^2/(4y))}{\sqrt{\pi y}},\qquad
 H_n(y)=\int_{(0,\infty)^{n-1}}\prod_{j=1}^n K(y_{j-1},y_j)\,dy_1\cdots dy_{n-1},
 \qquad y_0=\sum_{j=1}^n y_j,\quad y_n=y.
$$
For example $H_1(y)=e^{-y/4}/\sqrt{\pi y}$. By weighted Cauchy,
$\sum y_{j-1}^2/y_j\ge(\sum y_{j-1})^2/\sum y_j\ge \sum y_j$.
Thus $H_n$ is continuous for $y>0$ and bounded by $2^{n-1}H_1(y)$.

For $t>0$ let $h_n(t)$ be the largest real root of $p_n(x)=t$. Then
$$
 \boxed{\int_0^\infty e^{-ty} H_n(y)\,dy = d h_n'(t).} \tag{1}
$$
This identity uses the long return constraint on $y_0$. Without it, the same kernels give the dynamical inverse for a fixed parameter.

To prove (1) put $R_{n+1}(z)=t$ and $R_j(z)=\sqrt{z+R_{j+1}(z)}$ for $j=n,\ldots,1$, with the principal root in $\Re z>0$. On the positive reals $R_1$ is strictly increasing and concave, positive at zero and sublinear at infinity. Its unique positive fixed point $h$ satisfies $p_n(h)=t$. This is the largest root because starting at any $x>h$ the successive values $x^2-x,\ldots,p_n(x)$ strictly exceed the positive comparison values $R_2(x),\ldots,t$. Indeed the first comparison follows from $x>R_1(x)$, and squaring preserves it. We have $R_1'(h)<1$ and
$$
 d\,\partial_t h=\frac{\prod_{j=1}^n R_j(h)^{-1}}{1-R_1'(h)}.
$$
In the integral fix $y_0=u>0$ for the moment and let $v=\sum_{j=1}^n y_j$. The density in $v$ of $e^{-t y_n}\prod K(y_{j-1},y_j)\,dy_1\cdots dy_n$ has Laplace transform
$$
 e^{-uR_1(z)}\prod_{j=1}^n R_j(z)^{-1}
$$
by the elementary integral $\int_0^\infty K(x,y)e^{-s y}dy=e^{-x\sqrt{s}}/\sqrt s$. This integral follows by differentiating twice in $x$, integrating by parts in $y$ and evaluating at $x=0$. The density is continuous for $v>0$ by scaling $y_j=v r_j$ and domination on the simplex by a constant times $\prod r_j^{-1/2}$.

Apply Fourier inversion on $\Re z=b$ for $0<b<h$, evaluate at $v=u$, and integrate over $u>0$. On the density side the change of variables from $u$ to $y_n=u-\sum_{j<n} y_j$ has Jacobian one. On the transform side $\Re R_1(z)\ge R_1(b)>b$, and the $R_j$ are asymptotic to $\sqrt z$ uniformly at infinity in this half-plane. For $n\ge2$ absolute integrability after integrating $u$ follows from $O(|z|^{-(n+1)/2})$. This gives
$$
 \frac1{2\pi i}\int_{b-i\infty}^{b+i\infty}
 \frac{\prod R_j(z)^{-1}}{R_1(z)-z}\,dz .
$$
The only pole to the right is $h$. A fixed point would satisfy $\Re z\ge R_1(\Re z)$ and $|z|\le R_1(|z|)$, hence $\Re z\ge h\ge |z|$. Close to the right, clockwise, to obtain (1). For $n=1$ the elementary kernel integral gives (1) directly.

## 2. Continuation and the area

For clarity, the two facts about polynomial inverses used here follow from the exterior area theorem and the critical recurrence. In the exterior parameter coordinate,
$P_n(\Psi(w))=w^d+O(1)$ at infinity by the [dyadic exterior expansion](AtOne.md#all-coefficient-blocks-in-a-dyadic-row) (the next omitted factor starts at order $2d-1$). All cluster points of $\Psi$ at the unit circle lie in $M$. Consequently $|P_n(\Psi(w))-w^d|\le3$ by the maximum principle. As $u$ runs radially from infinity down to any $|u|>2$, the roots of $P_n(c)=u$ stay outside $M$. None can have $w^d$ opposite to $u$ since then $|u-w^d|>3$. The $d$ angular sectors between these forbidden rays each retain one root counted with multiplicity. Thus $X_n$ is univalent for $|w|>2^{1/d}$ and maps onto the exterior of the corresponding filled lemniscate in the reflected plane.

Write
$$
 X_n(w)=w+a_{0,n}+\sum_{m\ge1}a_{m,n}w^{-m}.
$$
For each fixed $m$, $a_{m,n}=a_m$ eventually, by comparing $P_n(\Psi(w))$ with $w^d$ at infinity and taking the $d$-th root. For every $R>2$ the nonnegative arrays
$$
 m |a_{m,n}|^2 R^{-2m/d} \longrightarrow m|a_m|^2
$$
converge in $\ell^1$. Indeed they converge term by term, and the area theorem gives convergence of the totals to $1-a$ because the sets $\{|P_n|\le R\}$ decrease to $M$. For the nesting, if $|c|>R$ then all the orbit values grow from the start, and if $|c|\le R$ then $|P_n|>R$ forces $|P_{n+1}|>R$.

Since $h_n(t)=X_n(t^{1/d})$ for large $t$, (1) yields
$$
 H_n(y)=\frac{y^{-1/d}}{\Gamma(1-1/d)}-
 \sum_{m\ge1}\frac{m a_{m,n}}{\Gamma(1+m/d)}y^{m/d}. \tag{2}
$$
The series converges absolutely locally uniformly for complex $y^{1/d}\ne0$. It can be integrated termwise after weighting with $e^{-ty}$ for any real $t>2$, by absolute convergence of the differentiated inverse series. Uniqueness of the Laplace transform and continuity give the equality on the positive ray, and the series supplies the continuation.

Define $D_n(z)$ by removing the leading term on the right of (2) and setting $y^{1/d}=z$. The resulting function is entire and vanishes at zero. With $dm=dA/\pi$,
$$
 \boxed{\quad F(1)=1-a=\lim_{n\to\infty}
       \int_{|z|<1} |D_n(z)/z|^2\,dm(z).\quad} \tag{3}
$$
In fact the functions $D_n(z)/z$ converge in this norm to $-\sum_{m\ge1}m a_m z^{m-1}$. For the squared norms the summands are $m|a_{m,n}|^2/\Gamma(1+m/d)^2$. The continuous factor $R^{2v}/\Gamma(1+v)^2$ is bounded for $v\ge0$, tends to 1 as $v\to0$, and the other factor is the convergent array above. This proves tightness of the squared norms and convergence in norm by the finite-coordinate argument. In (3) the leading term has to be removed on the correct sheet. Using the principal root at every angle loses information.

## 3. What the stationary chain predicts

For $x,y>0$ put $Q(x,y)=2e^{2x-4y}K(x,y)$. This is a probability transition density by the transform in Section 1. Its conditional mean is $x/4+1/8$. Under the constraint $y_0=\sum y_j$ the exponential factors telescope and
$$
 d e^{-2y} H_n(y)=\int\prod_{j=1}^n Q(y_{j-1},y_j)\,dy_1\cdots dy_{n-1}.
$$
The invariant probability density for $Q$ is $2e^{-2y}K_0(2y)$, where here $K_0(2y)=\int_0^\infty e^{-2y\cosh v}\,dv$ denotes the [modified Bessel function](https://dlmf.nist.gov/10.32.E9). In fact, writing
$$
 I(t)=\int_0^\infty e^{-ty}K_0(2y)\,dy
 =\int_0^\infty \frac{dv}{t+2\cosh v},
$$
one has $I(2)=1/2$ and $I(t)=2 I(\sqrt{t+2})/\sqrt{t+2}$ for $t\ge2$. This follows by substituting $u=\tanh(v/2)$, which gives $I(t)=\operatorname{arcosh}(t/2)/\sqrt{t^2-4}$ for $t>2$. The functional equation says precisely that the proposed probability density is invariant, by taking its Laplace transform after one step of $Q$.

There is an exact limit for the constrained problem,
$$
 \boxed{d e^{-2y} H_n(y)\longrightarrow 3 e^{-2y}K_0(2y)
       \quad\text{in both }L^1(dy)\text{ and } L^2(dy).} \tag{4}
$$
The constraint accounts for the mass $3/2$.

## 4. Proof of the density limit

For $t\ge2$ all the iterates of $g_x(u)=\sqrt{x+u}$ used to form $R_1(x)=g_x^n(t)$ stay at least 2 when $x\ge2$. Their derivatives in the input are at most $1/4$ per step, and $0\le R_1'(x)\le1/3$ by the chain rule. At $x=2$ one has the explicit identity
$$
 g_2^n(t)=2\cosh\big(d^{-1}\operatorname{arcosh}(t/2)\big).
$$
Since $h_n$ is the fixed point of $R_1$, we have $0\le h_n(t)-2\le(3/2)(g_2^n(t)-2)=O_t(d^{-2})$. On this shrinking interval the derivatives $R_1'$ converge uniformly to $1/3$. Indeed they are sums of products of the last $k$ factors $1/(2g_x^j(t))$ for $1\le k\le n$. For each fixed $k$ the product tends to $4^{-k}$, and this also dominates it. The other derivative $\partial_t R_1(h_n(t))$ divided by $\partial_t R_1(2)$ tends to 1. Each factor has relative error $O_t(d^{-2})$ since the parameter derivatives of the iterates are bounded by $1/3$. Consequently
$$
 d^2 h_n'(t)\longrightarrow \frac32\frac{d}{dt}\operatorname{arcosh}^2(t/2)=3 I(t).
$$
At $t=2$ this follows directly by the geometric sum. Thus the nonnegative densities on the left of (4) converge weakly as finite measures to the one on the right. For instance use polynomial approximation in $e^{-y}$ on $[0,\infty]$, including the constant moment. The limit has no mass at infinity.

To obtain strong convergence take $t$ with $\Re t\ge2$. The iteration $x\mapsto g_x^n(t)$ sends the closed right half-plane $\Re x\ge2$ into itself and is Lipschitz with constant $1/3$ there by the same derivative bounds. Thus the fixed point extends holomorphically in the interior, continuously to the boundary, and the derivative formula and (1) extend there. If $\Im t\ge0$ then $\Im h_n(t)\ge0$ by iteration from $2$, and all $u_j=g_{h_n(t)}^j(t)$ have this property. The case $\Im t\le0$ follows by conjugation. In particular $|u_j|\ge |u_{j-1}|^{1/2}$ and $|u_j|\ge2$. Thus
$$
 |d^2 h'_n(t)|\le\frac32\prod_{j=1}^n\frac{2}{|u_j|}
 \le C(1+\log |t|)|t|^{-1+1/d}.
$$
For the last bound keep the first $\min(n,\lfloor\log_2\log_2 |t|\rfloor)$ factors and use 1 for the rest. With $d\ge4$ this gives a common square-integrable majorant on $\Re t=2$. Weak convergence gives pointwise convergence of the Fourier transforms there, so Plancherel gives $L^2$ convergence. It implies $L^1$ convergence on compact intervals, and tightness gives $L^1$ convergence on the whole half-line.

## 5. The scale which survives

For every fixed $u>0$, (2) and the norm convergence in Section 2 imply
$$
 H_n(e^{-du})\longrightarrow e^u X'(e^u).
$$
Here evaluation at $z=e^{-u}$ is bounded in the disk norm. In contrast,
$$
 \frac3d K_0(2e^{-du})\longrightarrow 3u.
$$
Indeed the defining integral for $K_0(2y)$ is trapped between the integrals of $e^{-2ye^v}$ and $e^{-ye^v}$ over $v>0$, both equal to $\log(1/y)+O(1)$ at zero. The two profiles differ since the first is $e^u+O(e^{-u})$ at large $u$. Even after subtracting the leading Laurent term the second would have the wrong behavior near $z=0$. This rules out replacing the constrained density by its explicit limit in the area calculation. It leaves open a summation of the full correction.

The reason for using the unusual small scale in this test is exact. The same scale with $u$ varying by an imaginary increment between $0$ and $2\pi i$ makes $y$ go around the puncture $d$ times. Formula (3) uses all of those sheets. The fixed-scale $L^1$ and $L^2$ results alone control neither this continuation nor the normalized area.
