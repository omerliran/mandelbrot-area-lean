# One positive coefficient for each vertical moment

Informal argument, 1 January 2027. Use $m=dA/\pi$ in integral notation, $a=m(M)$, $M^+=M\cap\mathbb H$, $m_0=7/8$ and [the positive weights](ChordalKernel.md#4-laplace-weights) $w_k(t)$ of the quadratic orbit kernel. Their sum is $m_0$ at every $t\ge0$. For $y>0$ sample $t$ with either of the probability densities
$$
       2y e^{-2yt},\qquad 4y^2t e^{-2yt}
$$
on the positive half-line. Given $t$, draw $N$ with probabilities $w_k(t)/m_0$ for $k\ge1$. Write $\Pr_1,\Pr_2$ for the respective laws. Define
$$
   d_n(y)=m_0\left(\Pr_2\{N\le n+1\}-\Pr_1\{N\le n\}\right)
                                   \qquad(n\ge0).
$$
These differences are positive. They are also the weights of a single Poisson mixture after scaling. For $p>1$ put $y_n=e^{-n/p}$. Then
$$
 \boxed{\displaystyle
    \lim_{n\to\infty}\frac{n!\,d_n(y_n)}{y_n^2(n/p)^n}
           =\int_{M^+}(\Im c)^{p-2}\,dm(c).}                           \tag{1}
$$
In particular $2\sqrt{2\pi n}\,2^n d_n(e^{-n/2})\to a$. In a different regime,
$$
 \boxed{\displaystyle
      \frac{d_n(y)}y\ \longrightarrow\ \frac9{4\pi}
             \quad(n\to\infty,\quad n=o(\log(1/y)),\quad y\downarrow0).} \tag{2}
$$
The second limit measures a known length. We check below how much of the quadratic orbit is needed to preserve both laws.

## 1. A moving region

Write $F=\Psi\circ W$ as in [ChordalHeat](ChordalHeat.md), $z=x+iy$, $U+iV=F(z)$, and
$$
       \Omega_y=\{c:\Im c>y\}\setminus F(\{z:\Im z>y\}).
$$
Its upper boundary is the simple analytic curve $F(x+iy)$, possibly with overhangs. In fact $V=y(1+Q(z))>y$ and the map is univalent in the upper half-plane. The end at infinity has $U=x-1/2+O(1/x)$, $V=y+O(y/x^2)$, $U_x=1+O(1/x^2)$. For $0<y\le1$ the region has uniformly bounded height and far from the origin, at $u=\Re c$, lies in $y<v<y(1+C/u^2)$ up to the upper boundary, $v=\Im c$. This follows directly from the uniform expansion at infinity and the uniform bound for $F$ on bounded subsets. In particular $m(\Omega_y)$ is finite. As $y\downarrow0$ the indicators tend pointwise in $\mathbb H$ to that of $M^+$ by the inverse map. No null-boundary claim is needed.

Set
$$
         D_q(y)= y^q\int_0^\infty e^{-2yt} Z_q(t)\,dt
               =\frac1{2\pi}\int_{\mathbb R}(V^q-y^q)\,dx
$$
by [ChordalKernel (8)](ChordalKernel.md#4-laplace-weights). Then
$$
 \boxed{\displaystyle
         D_q'(y)=\frac{q(q-1)}2 \int_{\Omega_y} v^{q-2}\,dm(c).}        \tag{3}
$$
Indeed $V_y=U_x$, and $\int(U_x-1)\,dx=0$ since the horizontal displacement has the same limit at both ends.
 Thus differentiation gives
$$
        D_q'=\frac q{2\pi}\int (V^{q-1}-y^{q-1})\,dU .
$$
Green's theorem on the region cut off by vertical lines at large positive and negative real part gives (3). The vertical sides contribute zero and the bottom term has already been subtracted. The expansion at infinity justifies integration, differentiation and passage to the limit, locally uniformly in $q\in\mathbb C$ and $y>0$.

## 2. The positive formula

Write $A(q),B(q)$ for $m_0$ times the probability generating functions of $N$ in the two laws respectively. They are entire by the Laplace formula, using a smaller positive height for domination of the second integral. Differentiating the first expression for $D_q$ gives $y^{q-2}(q A(q)-B(q))/2$. Thus
$$
   \sum_{n\ge0}d_n(y)q^n
      =\frac{B(q)/q-A(q)}{1-q}
      =y^2\int_{\Omega_y} v^{-2}\exp(q\log(v/y))\,dm(c).                \tag{4}
$$
Both apparent singularities are removable. In particular the two cumulative probabilities differ by an explicitly positive term. Coefficient comparison gives
$$
   \boxed{\displaystyle
       2^n d_n(y)=
         \int_{\Omega_y} e^{-\lambda}\frac{\lambda^n}{n!}\,dm(c),
                          \qquad \lambda=2\log(v/y).}                  \tag{5}
$$
Hence $\sum_n 2^n d_n(y)=m(\Omega_y)\to a/2$. Strict positivity follows already on an open piece of the region.

For (1) use (5) at $y=y_n$. After rescaling the integrand is
$$
           v^{-2}\big(1+(p/n)\log v\big)^n\le v^{p-2}
                                      \qquad(v\ge y_n).
$$
It tends pointwise at fixed $v>0$ to $v^{p-2}$. On a bounded rectangle the majorant is integrable for $p>1$, and the tails at $|u|\ge R$ are $O_p(y_n^{p-1}/R)$ by §1. This proves (1), including the stated area formula by Stirling.

## 3. The other end of the distribution

Let $b_y(v)$ be the horizontal length in $\Omega_y$ at height $v$. With $s=\log(v/y)$, (5) reads
$$
          \frac{\pi d_n(y)}y
                 =\int_0^\infty e^{-s}\frac{s^n}{n!} b_y(ye^s)\,ds.
                                                                        \tag{6}
$$
For $y\le1$, §1 gives $b_y(ye^s)\le C(1+(e^s-1)^{-1/2})$. We have
$$
           b_y(ye^s)\to9/4
                \qquad(s\to\infty,\ s=o(\log(1/y)),\ y\downarrow0).
$$
Indeed, for fixed $u$ outside $[-2,1/4]$, $J=F^{-1}$ is analytic across $u$ with strictly positive derivative. At $v=ye^s$ this gives $\Im J(u+iv)>y$ eventually. For $-2<u<1/4$ an exterior point $u+iv$ satisfies
$$
        0<\Im J(u+iv)\le2\sinh G_M(u+iv)\le C_u v^{1+\eta_u}
$$
for some $\eta_u>0$ by [the real quadratic iteration](CriticalEdge.md#1-expansion-along-the-real-orbit). This is $o(y)$, so the point belongs to $\Omega_y$ whether exterior or in $M$. All slices for $s\ge1$ are in a fixed bounded interval, so dominated convergence gives the claim.

In (6) the gamma variable has mean $n+1$ and variance $n+1$, so it lies between $n/2$ and $2n$ with probability tending to one. On this interval convergence of the lengths is uniform in the regime of (2) by the sequential assertion just proved. On $s\ge1$ the integrand length is bounded, and on $0<s<1$ its contribution is $O(1/n!)$. This proves (2).

## 4. Taking the height limit first

For each fixed $s>0$ we instead have
$$
 \begin{aligned}
    \lim_{y\downarrow0} b_y(ye^s)&=b(s),\\
    b(s)&=\frac94+
         \int_{\substack{|x|>2\\ F'(x)>e^s}} F'(x)\,dx .
 \end{aligned}                                                         \tag{7}
$$
Use the same proof as in §3. The exterior real point $u=F(x)$ is now included in the limit when $J'(u)e^s<1$. Equality affects a null set since $F'(x)=1+Q(x)$ is strictly monotone on each real exterior ray. Thus for each fixed $n$
$$
 \begin{aligned}
       h_n&=\lim_{y\downarrow0}\frac{\pi d_n(y)}y
           =\int_0^\infty e^{-s}\frac{s^n}{n!} b(s)\,ds\\
          &=4-\sum_{j=1}^n\frac1{j!}\int_{|x|>2}(\log F'(x))^j\,dx .
 \end{aligned}                                                         \tag{8}
$$
Indeed the domination in §3 applies. Interchanging positive integrals and integrating the gamma density up to $\log F'(x)$ gives the last line by
$\int_{|x|>2}(F'(x)-1)\,dx=4-9/4$, from the real endpoint values and the shared translation at infinity.

There is an explicit first correction, with the limits in this order,
$$
        \boxed{\displaystyle
           h_n=\frac94+\frac{(\pi\log4)^2}{n^2}+o(n^{-2}).}            \tag{9}
$$
For $s>\log(3/2)$ only $x>2$ contributes to (7) since $F'(-2-)=3/2$ by [CriticalEdge (4)](CriticalEdge.md#2-only-one-finite-endpoint-value). There is a unique $x_s>2$ with $F'(x_s)=e^s$, and $b(s)-9/4=F(x_s)-1/4$.

Here is a derivation of the needed cusp constant. At $c=1/4+h$ with $h\downarrow0$ use the [real iteration](MarkedStability.md#a-real-cusp-supplies-a-lower-bound)
$$
        r_j=P_j(c)-1/2,\qquad r_{j+1}=r_j+r_j^2+h,\qquad r_0=h-1/4
$$
up to the first index $L$ with $r_L\ge4$. We have $\sqrt h L\to\pi$. Indeed, for fixed small $\epsilon>0$, only $O_\epsilon(1)$ steps start outside $[-\epsilon,\epsilon]$, by monotonicity and increments at least $\epsilon^2$. The first point in the central interval is at most $-\epsilon+\epsilon^2+h$, and the first beyond it is between $\epsilon$ and $\epsilon+\epsilon^2+h$. On each central step,
$$
        \int_{r_j}^{r_{j+1}}\frac{dr}{h+r^2}=1+O(\epsilon+h)
$$
since $(r^2-r_j^2)/(h+r_j^2)=O(\epsilon+h)$. Integrating by the arctangent and then sending $\epsilon$ to zero proves the assertion.

The orbit at exit stays in a bounded part of the escape region away from its boundary, so $G_M(c)\asymp 2^{-L}$. Consequently
$$
          J(c)-2=2(\cosh G_M(c)-1),\qquad
          \lim_{h\downarrow0}\sqrt h\log\frac1{J(1/4+h)-2}
                      =\pi\log4 .
$$
Thus $H(r)=F(2+r)-1/4\sim(\pi\log4)^2/\log^2(1/r)$ as $r\downarrow0$. By monotonicity of $F'$,
$$
       \frac{H(r^\alpha)-H(r)}{r^\alpha-r}
                \le F'(2+r)\le H(r)/r,\qquad 0<\alpha<1,\quad 0<r<1.
$$
The numerator on the left is asymptotic to $(\alpha^{-2}-1)H(r)$. Letting $\alpha\uparrow1$ gives $\log F'(2+r)\sim\log(1/r)$. Now $b(s)-9/4\sim(\pi\log4)^2/s^2$. Its gamma integral yields (9), since the integral of $s^{-2}$ under that density is $1/(n(n-1))$ and every bounded $s$ interval costs $o(n^{-2})$ by §3.

## 5. What would have to be evaluated

The **entire** sequence $h_n$ determines the exterior map. Indeed the series $\sum h_n z^n$ on $|z|<1$ gives the Laplace transform of $b$ at $1-z$. The length bound in §3 gives uniqueness by holomorphy and Fourier inversion with an exponential weight. On $s>\log(3/2)$ the function $b$ is smooth with
$$
          x_s=2-\int_s^\infty e^{-t} b'(t)\,dt,\qquad
          F(x_s)=b(s)-2.
$$
Thus one recovers $F$ on a real interval, enough by analytic continuation.

However one can keep any finite initial block $h_0,\ldots,h_N$ **exactly**, as well as (2), (9), and any finite initial block of the signed quadratic moment conditions, while changing the area. Here are details since retaining exact nonlinear integrals requires more than matching finitely many Laurent coefficients.

Use the [rational exterior deformations](CriticalEdge.md#5-a-test-with-unchanged-edge-data) $T(c)=c+D(c)$ with $D$ in the real vector space
$$
       D(c)=S(1/c)P(1/c),\qquad
       S(u)=u^L(u+1/2)^r(u-4)^r ,
$$
where $P$ is any real polynomial, $r\ge3$ and $L\ge2$ is large enough for the specified prefix. Work locally in finite-dimensional subspaces. The maps are univalent on $|c|\ge1/4$ for sufficiently small coefficients, preserve reflection, the translation, the endpoints and their first derivatives, and take the upper exterior into the upper half-plane. Replace $F$ by $T\circ F$. The two cusp equivalents in §4 persist by the fixed value and derivative at $1/4$. The inverse-height estimate used in §3 persists as well. Indeed, if a sequence of exterior points tends to an interior point of the real segment, its preimages under $T$ tend to a real point of the same open segment by monotonicity on the two rays $|c|\ge1/4$ of the real axis. The inverse is locally Lipschitz there, so the complex estimate of CriticalEdge (3) applies. If no such exterior points exist the required inclusion is automatic. Thus the slice limits (2), (7)–(9) still hold with the same leading constants. The unchanged coefficient at infinity keeps $m_0$ fixed.

Preserving $h_1,\ldots,h_N$ means preserving the integrals in (8) for $1\le j\le N$. On the real rays the perturbed logarithm is $\log F'(x)+\log(1+D'(F(x)))$. These integrals are $C^2$ in any finite family near zero. Indeed $\log F'$ grows at most logarithmically near $2$ by the bound in §4, is bounded near $-2$, and is $O(1/x^2)$ at infinity. Also
$$
        |D'(c)|\le |c|^{-2}\|(SP)'\|_{\infty,I},\qquad
           I=[-1/2,4]
$$
on the exterior real rays. In particular the first and second variations at zero are bounded by constants times the first and second powers of $\|SP\|_{C^1(I)}$, respectively.

The differentials of these $N$ constraints are independent. A linear dependence would give a real polynomial $R$ of degree below $N$ with
$$
         \int_{|x|>2}R(\log F'(x)) D'(F(x))\,dx=0
$$
for every direction $D$. Change variables to $c=F(x)$ and use smooth tests $D$ compactly supported in $1/4<c<\infty$. They are admissible by approximation, since after division by $S$ in the variable $1/c$ one can approximate in $C^1(I)$ by polynomials, approximating the derivative first. The continuous function
$$
         \frac{R(\log F'(J(c)))}{F'(J(c))}
$$
must be constant on this ray. But $\log F'$ there in the original variable has range $(0,\infty)$, and $e^{-t}R(t)$ can only be constant on that interval for $R=0$.

Choose $N$ fixed directions giving an invertible response matrix. Take also
$$
       D_k(c)=k^{-2}S(1/c)\,T_k(\ell(1/c)),\qquad k\ge1,
$$
where $T_k$ is the first-kind Chebyshev polynomial and $\ell$ takes $I$ affinely onto $[-1,1]$. These directions have bounded $C^1$ norm in $u=1/c$ on $I$ by $|T_k'|\le k^2$. Yet at any fixed nonreal exterior point $c_*$ we have $|D_k(c_*)|\to\infty$, by the expression $2T_k((w+w^{-1})/2)=w^k+w^{-k}$ with $|w|>1$.

For each $k$ the implicit function theorem gives a path of exact constraints through zero, using $\tau D_k$ plus a combination of the fixed directions depending on $\tau$. The first two derivatives of the correction coefficients at zero are bounded uniformly in $k$ by the preceding estimates and the fixed inverse matrix. The allowed size of $\tau$ may shrink with $k$. Write $D(\tau)$ for the resulting path and
$$
        D(\tau)(\Psi(w))=\sum_{j\ge1} d_j(\tau)w^{-j},\qquad
        b_j=[w^{-j}]\Psi(w).
$$
The perturbed area in units of $\pi$ is $1-\sum_{j\ge1}j|b_j+d_j(\tau)|^2$. Every fixed direction has finite Dirichlet norm by applying the area theorem to a sufficiently small nonzero multiple and to the original map. Thus the second derivative of the area at zero is
$$
           -2\sum_j j|d_j'(0)|^2+O(1)
$$
uniformly in $k$, since the acceleration uses only the fixed directions with bounded coefficients.
 But evaluation of the first variation at $w_*=\Phi(c_*)$ has modulus tending to infinity and is bounded by
$$
      \left(\sum_j j|d_j'(0)|^2\right)^{1/2}
                   \left(\sum_j |w_*|^{-2j}/j\right)^{1/2}.
$$
The area therefore has strictly negative second derivative for large $k$ and is nonconstant. When $N=0$ the same proof takes no corrections.

The controls preserve a finite prefix only. They do not satisfy the complete orbit constraints that characterize the true input. In particular they rule out extracting the area by combining just finitely many $h_n$, finitely many signed moment rows and the universal leading laws proved here.

## 6. A positive recovery on the real interval

There is a way to use the full limiting length function (7) without continuing it into the complex plane. Set
$$
       x_*= \lim_{s\downarrow\log(3/2)} x_s,\qquad
       D=x_*-2,\qquad X(t)=2+\frac{D e^t}{1+e^t},\qquad
       R(t)=X'(t)(F'(X(t))-1).
$$
All these real values are given by §5 since $F'(x_s)=e^s$. In fact one can take any finite $D>0$ if $F'$ on that real interval is given separately. With $\widehat R$ in the convention $e^{-it\xi}$ we have
$$
 \boxed{\displaystyle
    m_0-\frac a2
       =\frac1{2\pi^2}\int_0^\infty
                    \frac{\sinh(2\pi\xi)}{\xi}|\widehat R(\xi)|^2\,d\xi
       =\sum_{k\ge0}\frac{(2\pi)^{2k}}{(2k+1)!}
                    \int_{\mathbb R}|R^{(k)}(t)|^2\,dt .}              \tag{10}
$$
To prove it, $X$ maps $0<\Im t<\pi$ conformally onto $\mathbb H$, and $R=-(G\circ X)'$ there. By reflection and (1) of ChordalHeat the integral of $|R|^2$ over $|\Im t|<\pi$ is $2\pi(m_0-a/2)$ with ordinary planar area.

On a closed substrip all horizontal restrictions are in $L^2$ by the disk mean-value bound, uniformly there. The same holds for derivatives by interior estimates. The Cauchy–Riemann equation therefore gives
$$
            \widehat{R(\cdot+iy)}(\xi)=e^{-y\xi}\widehat R(\xi)
$$
first on bounded frequency intervals by solving the linear equation in $L^2$. Plancherel in each line followed by integration in $y$ proves the first identity of (10), since $R$ is real on the central line. The second follows by expanding the hyperbolic sine with nonnegative coefficients and applying Plancherel again.

This also specifies what a shortcut through the known cusp would need to control. For fixed $k$ the $k$th term tends to zero as $D\downarrow0$. Indeed the upper strip maps to a region that still covers the entire upper half-plane, but any closed substrip $|\Im t|\le \pi-\epsilon$ maps into $|z-2|\le C_\epsilon D$. The energy there vanishes by absolute continuity of the finite Dirichlet integral. The disk derivative bound integrated along the central line proves the assertion. Thus **no fixed number of derivative orders** carries the missing constant when the interval shrinks into the cusp.

## 7. The scale of the orders that escape

Write $E_k(D)$ for the $k$th term of (10). As $D\downarrow0$, the positive measures $\sum_k E_k(D)\delta_{kD}$ have a weak limit, with no mass at zero. Its Laplace transform at $\lambda>0$ is
$$
      \boxed{\displaystyle
      \int_{\Im(-1/(z-2))>\pi\lambda/2}|G'(z)|^2\,dm(z).}             \tag{11}
$$
In particular the relevant real derivative orders are of size $1/D$ in the sense of tightness on that scale away from both zero and infinity.

Indeed the same strip proof with height $\pi\theta$ gives
$$
        \theta\sum_k \theta^{2k}E_k(D)
          =\int_{\substack{z\in\mathbb H\\
                 \arg((z-2)/(2+D-z))<\pi\theta}}
                          |G'(z)|^2\,dm(z),\qquad 0<\theta<1 .
$$
For $z=2+u+iv$ the angular inequality is
$u^2+v^2<D(u-v\cot(\pi\theta))$. With $\theta=e^{-\lambda D/2}$ it converges off a null circle to the inequality in (11). Dominated convergence proves convergence of the Laplace transforms. The value tends to the common total mass as $\lambda\downarrow0$ and to zero as $\lambda\to\infty$. For a direct weak-convergence argument, push the measures by $r\mapsto e^{-r}$ into $[0,1]$. The integer moments fix any subsequential limit by polynomial approximation. The limits in $\lambda$ exclude mass at either endpoint. This proves (11).

One can identify this as an absolutely continuous limit. Let $A(w)=G(2-1/w)$ on $\mathbb H$. Write the horizontal Fourier transform of $A'(\cdot+iy)$ as $e^{-y\xi}C(\xi)$, first on bounded frequency intervals as in §6. Finite Dirichlet integral implies $C=0$ almost everywhere at negative frequencies by integration over $y>0$. Applying Plancherel above height $\pi\lambda/2$ turns (11) into
$$
          \int_0^\infty e^{-\pi\lambda\xi}
                     \frac{|C(\xi)|^2}{4\pi^2\xi}\,d\xi .
$$
Thus the limit is the image of this spectral density at $\lambda=0$ by $\xi\mapsto\pi\xi$. This shows exactly where the global information persists when the input interval shrinks onto the real cusp. The total energy in this limit is still the unknown in (10).
