# A positive kernel for all signed orbit rows

Informal proof, 1 January 2027. Use $dm=dA/\pi$, $a=m(M)$ and [the upper half-plane coordinate](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density)
$$
 F(z)=\Psi(W(z))=z-\tfrac12-G(z),\qquad W+1/W=z,\quad |W|>1,
 \qquad G(z)=\int\frac{\rho(x)}{z-x}\,dx.
$$
Here $\Psi$ is the inverse exterior map of the Mandelbrot set $M$, $\rho(x)=\Im F(x+i0)/\pi$ is bounded and supported in $[-2,2]$, and $m_0=\int\rho=7/8$. Write $f(x)=F(x+i0)$ at almost every $x$ of the interval. Use $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $L_d(z)=W^d+W^{-d}$.

For the measure on pairs
$$
    \boxed{\displaystyle dK(x,y)=\frac1{2\pi^2}
           \log\frac{|f(x)-\overline{f(y)}|}{|f(x)-f(y)|}\,dx\,dy}
                                                                        \tag{1}
$$
both marginals are $\rho(x)\,dx$. The kernel is symmetric and positive semidefinite. The nonnegative density in (1) is taken on the square $[-2,2]^2$ and set to zero outside. Its double Cauchy transform near infinity is
$$
  \boxed{\displaystyle
    \mathcal K(z,w)=\iint\frac{dK(x,y)}{(z-x)(w-y)}
      =\log\frac{F(z)-F(w)}{z-w}
      =\log\left(1+\int\frac{\rho(x)}{(z-x)(w-x)}\,dx\right).}          \tag{2}
$$
The logarithm is normalized to vanish at infinity and the diagonal is taken by continuity.

## 1. Getting the logarithm including boundary landings

For a real polynomial $P$ let $H_P$ be the polynomial part of $P(F(z))$ at infinity. Every real polynomial is obtained uniquely this way by triangularity. For $c\in M\cap\mathbb H$ we have
$$
 \int_{-2}^2 H_P'(x)\,\log\frac{|c-\overline{f(x)}|}{|c-f(x)|}\,
          \frac{dx}{2\pi}=\Im P(c).                                    \tag{3}
$$
Here and below the same left side at a real $c$ is zero.

To see this, first take $c$ exterior in the upper half-plane. Write $J(c)=F^{-1}(c)$. The derivative of the integral in direction $v$ is
$$
 \Re\frac v{2\pi}\int_{-2}^2 H_P'(x)
     \left(\frac1{c-\overline{f(x)}}-\frac1{c-f(x)}\right)dx.
$$
The inner integral is the limit of the counterclockwise integral of $H_P'(z)/(c-F(z))$ on $z=w+1/w$, $|w|=R\downarrow1$, by bounded convergence. For fixed exterior $c$ the denominators stay away from zero by continuity of the inverse near $c$. Moving to a large circle crosses one pole of residue $-H_P'(J(c))J'(c)$. The large-circle integral is $-2\pi iP'(c)$ by $H_P'=P'(F)F'+O(z^{-2})$ and substitution. The integral in (3) therefore equals $\Im(P(c)-H_P(J(c)))$ outside, since both vanish at infinity. For interior points of $M$ there is no pole in the annulus and we have the derivative of $\Im P(c)$.

The integral is continuous across the boundary. Indeed $x=2\cos\theta$ shows that the pushforward of $dx$ by $f$ is bounded by $4\pi$ times harmonic measure from infinity. This latter measure gives balls of radius $r\le1$ mass $O(r^\alpha)$ for some $\alpha>0$. One proof uses [the compact Hölder estimate](HorizontalLaw.md#3-the-original-mass-at-the-marked-critical-point) for the parameter Green function $G_M$ and Jensen's formula on disks centered on its zero set. The Riesz measure $\Delta G_M/(2\pi)$ is the angular pushforward, as is seen first for $\max(G_M-\log R,0)$ by the smooth exterior coordinate and then by passage to the limit. The ball bound implies uniform integrability of the logarithmic singularities by summing over dyadic radii. Also $J(c)=\Phi(c)+1/\Phi(c)$ with $\Phi=\Psi^{-1}$, so $\Im H_P(J(c))\to0$ at the boundary by $|\Phi(c)|\to1$. Continuity gives (3) there, fixing each interior constant too. This proof works as well for the small exterior deformations in [CriticalEdge §5](CriticalEdge.md#5-a-test-with-unchanged-edge-data) by the bi-Lipschitz change of boundary values.

Taking $P(c)=c$ and $c=f(y)$ proves the second marginal. Symmetry gives the first. Positivity follows from
$$
       \log\frac{|c-\bar b|}{|c-b|}
             =\int_0^\infty
            (e^{-t|c-b|^2}-e^{-t|c-\bar b|^2})\frac{dt}{2t}
$$
for upper points off the diagonal. Each integrand is a positive semidefinite kernel by odd reflection of the planar Gaussian. Truncate in $t$ and then use domination by the integrable kernel for bounded tests. The marginal identity extends the pairing by Cauchy–Schwarz to $L^2(\rho\,dx)$.

For (2), pair the first variable with $H_P'$ by taking the coefficient of $z^{-1}$ after multiplication by $H_P'(z)$. By (3), the left side gives the Cauchy transform of $\Im P(f(y))/\pi$, which equals $H_P(w)-P(F(w))$. This uses the bounded imaginary part and zero constant at infinity as in [ChordalHeat §1](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density). On the right the same coefficient is, by integration by parts on a large circle,
$$
       [z^{-1}]H_P(z)\left(\frac1{z-w}-\frac{F'(z)}{F(z)-F(w)}\right)
                              =H_P(w)-P(F(w)).
$$
For the last part use $H_P=P(F)+O(z^{-1})$ and substitute $F(z)$. All moments in the first variable agree, which proves (2). The identity extends by holomorphy off the cuts, using the exponential of the equality to avoid any branch choice.

## 2. Where the quadratic equations enter

Let $T$ be the operator with
$$
       \langle h,Tg\rangle_\rho=\iint\overline{h(x)}g(y)\,dK(x,y).
$$
This self-adjoint positive contraction preserves constants. At $d=2^n$, $n\ge1$, the polynomial part for $P_n$ is $L_d$ and (3) gives
$$
 \boxed{\displaystyle
    \rho\, T L_d'=\frac{\Im P_n(f)}{\pi}=\beta_n,\qquad
     \langle L_e',T L_d'\rangle_\rho=\frac{3d}{4}\,\mathbf1_{d=e}
                 \quad(e=2^j,\ j\ge1).}                                \tag{4}
$$

Indeed the [exterior expansion](ChordalHeat.md#4-why-the-quadratic-orbit-occurs-in-the-rescaled-equation) gives
$$
      B_n=L_d-P_n(F)=\tfrac12 z^{1-d}+\tfrac34 z^{-d}
                                       +O(z^{-d-1})
$$
by $B_n=(1+F/2)W^{-d}+O(|W|^{2-3d})$. The first omitted term of $L_d'$ after $dz^{d-1}$ has degree at most $d-3$. Pair with $B_n$ at infinity for $e\le d$, then use symmetry. Thus **the same positive kernel gives every signed input** of [the Laplace convolution recurrence](ChordalHeat.md#5-one-sided-convolution-with-no-unknown-angular-labels).

## 3. Positive coefficients indexed by order

Write $h[x_1,\ldots,x_n]$ for the divided difference of order $n-1$, with continuous values at repetitions. Use polynomials or entire functions. Define
$$
 \begin{aligned}
    w_n(h)&=\frac1{n!}\int\overline{h[x_1,\ldots,x_n]}\,
                    h[y_1,\ldots,y_n]\prod_{j=1}^n dK(x_j,y_j),\quad n\ge1,\\
    Z_q(h)&=\sum_{n\ge1} q^n w_n(h).
 \end{aligned}                                                         \tag{5}
$$
All coefficients are nonnegative by positivity on tensor products. More explicitly, for finite sums of separated functions the pairing uses a tensor product of positive semidefinite matrices, and uniform approximation handles continuous functions on the cube. Cauchy's formula
$$
               h[x_1,\ldots,x_n]=\frac1{2\pi i}
                 \oint\frac{h(z)}{\prod_j(z-x_j)}\,dz
$$
on any circle about zero of radius $R>2$ bounds the integral in (5) before division by $n!$ by $R^2\max_{|z|=R}|h(z)|^2(m_0/(R-2)^2)^n$.

There are two exact sums
$$
 \boxed{\begin{aligned}
       Z_1(h)&=\int |h|^2\rho\,dx,\\
       Z_2(h)&=2Z_1(h)+\int |h[x,y]|^2\rho(x)\rho(y)\,dx\,dy .
 \end{aligned}}                                                         \tag{6}
$$
Indeed (5) extracts $[z^{-1}w^{-1}]$ of
$\overline{h(\bar z)}h(w)(e^{q\mathcal K(z,w)}-1)$. With $B=\int\rho(x)/((z-x)(w-x))\,dx$ the last factor is $B$ and $2B+B^2$ respectively. Apply Cauchy's formula once more. Equivalently one may compare finitely many coefficients first, then approximate by polynomials. In particular (6) is a family of Parseval identities with no limit over orbit length.

## 4. Laplace weights

Use $w_n(t), Z_q(t)$ for the test $h(x)=e^{-itx}$ at $t\ge0$. Write
$$
 \phi(t)=\int e^{-itx}\rho(x)\,dx,\qquad
 \chi(t,u)=\iint e^{itx-iuy}\,dK(x,y).
$$
Then, with convolution in the two nonnegative variables,
$$
  w_n(t)=\frac{\chi^{*n}(t,t)}{n!},\qquad
  \sum_{n\ge1}\frac{\chi^{*n}(t,u)}{n!}=\phi(u-t).
$$
For the first assertion use
$$
     h[x_1,\dots,x_n]=(-i)^{n-1}\int_{\substack{s_j\ge0\\\sum s_j=t}}
           e^{-i\sum s_j x_j}\,ds_1\cdots ds_{n-1}.
$$
This follows by induction using the divided-difference recursion, or by Laplace transformation and partial fractions. The second assertion is (6) polarized, with this same identity.

In particular
$$
 \begin{aligned}
      \sum_n w_n(t)&=m_0,\qquad
      Z_2(t)=2m_0+2\int_0^t(t-u)|\phi(u)|^2\,du,\\
      Z_2(t)-t Z_2'(t)&=a+2\int_t^\infty u|\phi(u)|^2\,du,\\
      Z_2(t)&=2t\int_0^\infty|\phi(u)|^2du+a+o(1)
                                               \quad(t\to\infty).
 \end{aligned}                                                         \tag{7}
$$
The first row uses $|h[x,y]|^2=|\int_0^t e^{iu(x-y)}du|^2$. The other two follow from [the half-plane energy](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density). The remainder in the last line is $2\int_t^\infty(u-t)|\phi(u)|^2du$. Thus $a=\lim_{t\to\infty}(2 Z_2(t)-Z_2(2t))$.

For $y>0$ let $Q(z)=\int\rho(x)/|z-x|^2\,dx$. The exact Laplace identity is
$$
 \boxed{\displaystyle
  2\pi\int_0^\infty e^{-2yt} Z_q(t)\,dt
            =\int_{\mathbb R}\big((1+Q(x+iy))^q-1\big)\,dx.}           \tag{8}
$$
Use (2) with $w=\bar z$ to get $\mathcal K(z,\bar z)=\log(1+Q(z))$. By the resolvent divided difference,
$$
 \int_{\mathbb R}\frac{\mathcal K(x+iy,x-iy)^n}{n!}\,dx
                      =2\pi\int_0^\infty e^{-2yt}w_n(t)\,dt.
$$

Indeed $\prod_j(z-x_j)^{-1}=-i\int_0^\infty e^{izt} h[x_1,\ldots,x_n]dt$ for $h(s)=e^{-its}$. Apply Plancherel to the two products and integrate in $K^{\otimes n}$. The uniform simplex bound $t^{n-1}/(n-1)!$ at positive height gives all needed integrability. Sum first for $q\ge0$ by Tonelli. The right hand side of (8) is finite for every real $q$, since $Q$ is bounded at each positive height and integrable on each such line. Absolute domination using $|q|$ extends (8) to complex $q$.

[ChordalTime](ChordalTime.md) recovers $a$ using one positive coefficient whose order and height both vary. [ChordalGram](ChordalGram.md) tests whether the special dyadic rows in (4) give the intercept through finite polynomial identities. Neither method presently evaluates it independently.
