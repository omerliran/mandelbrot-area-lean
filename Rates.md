# The full exponential rate of the exterior coefficient table

Informal proof, December 27, 2026. In the notation of [ExteriorTrace](ExteriorTrace.md), put
$$
    H(x)=-\log(1-x),\quad
    t(x)=-\Psi(-1/\sqrt x),\quad
    q(x)=H(x)-X(-t(x)),\qquad 0<x<1.
$$
Here $X(z)=\int_M |z-c|^{-2}\,dm(c)$ with $dm=dA/\pi$, $a=m(M)$ and $\Psi$ the inverse exterior map. Write $Q(s,t)=H(s\bar t)-A(s,t)$ for the complementary kernel and
$$
     R_{n,k}=\frac{[s^n\bar t^n]Q(s,t)^k}{[x^n]H(x)^k},\qquad
                   1\le k\le n .
$$
The central input is the [global minimum theorem](Extremum.md). We obtain
$$
      \lim_{n\to\infty}\max_{1\le k\le n}
           \big| R_{n,k}^{1/k}-\mathcal R(k/n)\big|=0 ,             \tag{1}
$$
where the continuous rate function is
$$
       \boxed{\quad
       \mathcal R(u)=
          \frac{\min_{0<x<1}q(x)x^{-1/u}}
               {\min_{0<y<1}H(y)y^{-1/u}}
             \quad(0<u<1),\qquad
       \mathcal R(0)=1,\quad \mathcal R(1)=1-a .\quad}               \tag{2}
$$
Both minimizing points are unique. The rate is real analytic and strictly between zero and one in the open interval. Its first correction at zero gives the boundary minimum
$$
    \lim_{u\downarrow0} \log(1/u)\big(-\log\mathcal R(u)\big)=X(-2).
                                                                    \tag{3}
$$
Knowing this real analytic function on **any** open subinterval determines the area. The final section explains why, and where the missing evaluation occurs.

## 1. The unique radial saddle

Let $B(s,t)=Q(-s,-\bar t)$, holomorphic in $s,t$. The coefficients are real and symmetric. For $x=r^2$, the positive-kernel property and [the extremum bound](Extremum.md) give
$$
    |B(re^{i\theta},re^{i\phi})|\le
    \big[Q(-re^{i\theta},-re^{i\theta})
        Q(-re^{-i\phi},-re^{-i\phi})\big]^{1/2}\le q(x),
$$
with equality only at $\theta=\phi=0$ modulo $2\pi$. Positivity of $q(x)$ follows from the strict maximum and nonnegativity of the diagonal.

For fixed $r$ the drop on the diagonal is bounded below by $c_r\theta^2$ on $[-\pi,\pi]$ for some $c_r>0$. Indeed at $c=\Psi(-e^{i\theta}/r)$ we have $|c+1/2|\le t(x)-1/2$ and hence
$$
       2(t(x)-1/2)(t(x)+\Re c)\ge |c+t(x)|^2.
$$
Use the nonzero derivative of the conformal map at $-1/r$ and compactness away from zero. In particular the real symmetric matrix
$$
     J(x)=\left[
       \frac{\partial^2}{\partial z_i\partial z_j}
        \log B(r e^{z_1},r e^{z_2})\bigg|_{z_1=z_2=0}
                                           \right]_{i,j=1}^2
$$
is positive definite. In fact the Hessian of the log modulus in the two angular variables is $-J$, and the preceding bound gives a strictly negative quadratic upper bound on the change of the log modulus.

Let $D=x\,d/dx$, and $\mu_f=D\log f$, $V_f=D\mu_f$ for $f=q,H$. By symmetry both first partial derivatives of the log in the preceding display are each $\mu_q(x)$ at zero. Also $4 V_q(x)=(1,1) J(x)(1,1)^T>0$. For $H$ the corresponding $V_H$ is the variance of the law with masses $x^j/(jH(x))$ on positive integers.

As $x\downarrow0$,
$$
   q(x)=q_1 x(1+2p\sqrt x+O(x)),\qquad
       q_1=1-a>0,\qquad p=-Q_{21}/q_1>0.                           \tag{4}
$$
Here $q_1>0$ since the first Grunsky coefficient is $1/8$. The strict sign of $p$ follows by comparing the opposite points $r$ and $-r$. Their diagonal difference $Q(-r,-r)-Q(r,r)$ is $-4Q_{21}r^3+O(r^4)$ by the Taylor series. The global gap for $c=\Psi(1/r)$ gives a lower bound asymptotic to $2^{-47}r^3$ since $t(r^2)\sim1/r$.

Thus both means $\mu_f$ start at one. Both increase to infinity since the functions diverge at one, using $X(-t(x))\to X(-2)<\infty$. A bounded logarithmic derivative would prevent divergence there. For each $\gamma>1$ the two equations
$$
             \mu_q(x)=\gamma,\qquad \mu_H(y)=\gamma
$$
therefore determine the unique minimizing radii in (2) for $u=1/\gamma$. They are real analytic functions of $\gamma$. The strict bound $\mathcal R(u)<1$ follows by testing the numerator at $y$.

## 2. Proportional growth and the upper endpoint

For $\gamma=n/k$ in compact subintervals of $(1,\infty)$ we obtain the relative asymptotic
$$
          R_{n,k}=(1+o(1))\,
                \mathcal R(k/n)^k
          \sqrt{\frac{V_H(y)}{2\pi k\det J(x)}} .                  \tag{5}
$$
For the numerator integrate on the two circles of radius $r=\sqrt x$. The signs from the two substitutions cancel. The phase is
$$
    \log\!\left(\frac{B(re^{i\theta},re^{i\phi})}{q(x)}\right)
                               -i\gamma(\theta+\phi)
$$
in a neighborhood of zero. It has zero gradient and Hessian $-J(x)$. Away from that neighborhood the modulus ratio is uniformly below one. The Taylor expansion, the positive lower eigenvalue bound on compact intervals and Gaussian scaling by $k^{-1/2}$ give
$$
         [s^n t^n]B^k\sim
              \frac{q(x)^k x^{-n}}{2\pi k\sqrt{\det J(x)}} .
$$
For $H$ the same one-dimensional calculation gives
$[x^n]H^k\sim H(y)^k y^{-n}/\sqrt{2\pi k V_H(y)}$. Strictness of the modulus bound off zero follows from positive coefficients of consecutive degrees. This proves (5).

The same relative formula holds if $\ell=n-k\to\infty$ but $\epsilon=\ell/k\to0$. Indeed $r\sim\epsilon/p$, $y\sim2\epsilon$, and near the origin
$$
      \log\frac{B(s,t)}{q_1 s t}=p(s+t)+O((|s|+|t|)^2).
$$
The real part on the two circles falls below the value at zero angles by at least $c r(\theta^2+\phi^2)$ for $-\pi\le\theta,\phi\le\pi$ when $r$ is sufficiently small. The linear term has this bound, and the drop from the higher terms is bounded in absolute value by $C r^2(\theta^2+\phi^2)$ by summing the series and using $1-\cos u\le u^2/2$. Also $J(x)=prI+O(r^2)$ and the third angular derivatives are $O(r)$. Thus the same Gaussian argument works on scale $(kr)^{-1/2}$. Use $\log(H(y)/y)=y/2+O(y^2)$ on the other side. At fixed $\ell\ge0$ one instead gets
$$
        R_{k+\ell,k}\sim q_1^k\frac{(2p^2 k)^\ell}{\ell!}.
$$
Indeed the coefficient of $s^\ell t^\ell$ in $(B/(q_1st))^k$ has leading term $(kp)^{2\ell}/(\ell!)^2$ as a polynomial in $k$, by taking only linear terms. The denominator after the same shift has leading term $(k/2)^\ell/\ell!$.

In particular the endpoint is continuous. More precisely (4) at the two minimizing radii gives
$$
   \log\mathcal R(1/(1+\epsilon))
      =\log q_1+\epsilon\left(1+\log\frac{2p^2}{\epsilon}\right)
                     +O(\epsilon^2).
$$

## 3. The other endpoint and uniformity

For $\gamma\to\infty$, both minimizing radii tend to one, with
$$
                  H(x)\sim H(y)\sim\log\gamma.
$$
For $y$ this follows from the formula $\mu_H(y)=y/((1-y)H(y))$. For the other one, $s\mapsto q(e^{-s})$ is convex because its logarithm is convex. Its difference between $s$ and $2s$ tends to $\log 2$ as $s\downarrow0$, since $X(-t(e^{-s}))$ has a finite limit. Bounds from the two secants on $[s/2,s]$ and $[s,2s]$ thus give $Dq(x)\asymp 1/(1-x)$. This suffices for the stated equivalent. The minimizing inequalities give
$$
       \frac{q(x)}{H(x)}\le\mathcal R(1/\gamma)\le\frac{q(y)}{H(y)} .
$$
Both sides equal $1-(X(-2)+o(1))/\log\gamma$, proving (3).

For the actual coefficients the bounds in [SparseRate](SparseRate.md) now agree, since [HarmonicTip](HarmonicTip.md) puts $X(-2)$ in the essential range under harmonic measure. In particular
$$
      \log n=o(k),\quad k=o(n)
      \quad\Longrightarrow\quad
      -\log R_{n,k}\sim X(-2)\frac{k}{\log(n/k)}.                   \tag{6}
$$
For $k/\log n$ tending to a finite limit use [ExteriorTrace (19)](ExteriorTrace.md#8-what-survives-at-the-endpoint). It gives $R_{n,k}^{1/k}\to1$ there as well, by positivity of the limiting Laplace transform and its value one at the origin. This gives (1) by taking subsequences on which $k/n$ converges and using §2 and the endpoint limits.

## 4. Recovery, and the remaining problem

Put
$$
   P(\gamma)=\log\mathcal R(1/\gamma)+\log H(y)-\gamma\log y
            =\log q(x)-\gamma\log x .
$$
The saddle equation cancels the terms involving $dx/d\gamma$, giving the inverse formulas
$$
         P'=-\log x,\qquad
         q(x)=\exp\{P-\gamma P'\},\qquad
         a=1-\lim_{\gamma\downarrow1}\exp P(\gamma).
$$
For the last assertion use (4) and $(\gamma-1)\log x\to0$. Since $x$ runs through $(0,1)$, the rate on an open interval determines $q$ on an open interval, and hence on $(0,1)$ by real analyticity. Equivalently the inverse problem is to determine
$$
    H(x)-q(x)=\int_M \frac{dm(c)}{|t(x)+c|^2}
$$
on part of the exterior real ray with the specified parametrization. In particular a local determination would be enough for uniqueness. An explicit continuation all the way to the leading coefficient at zero is still needed for evaluation.

There is also an exact statement about differential algebraicity, over the complex rational functions of the respective independent variables. The rate is differentially algebraic on an open interval if and only if $q$ is. Indeed the local operations above use only derivatives, elementary functions, composition and inversion of analytic functions of nonzero derivative, which preserve differential algebraicity. To see the last assertion directly, express derivatives of an inverse using the chain rule, substitute into a differential polynomial relation for the original function and clear denominators. The substitution on jets is invertible wherever the first derivative is nonzero. The required invertible maps here have $V_f>0$. This observation by itself gives neither a differential equation nor a finite evaluation of its endpoint.
