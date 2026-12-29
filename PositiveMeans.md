# Uniform positive first integral means for bounded univalent maps

Informal proof for review, December 29, 2026. This gives the uniform constants used in [ContactWindows](ContactWindows.md) for the coefficient formula in [MarkContact](MarkContact.md). The source is [Binder, Ivrii, Prause and Smirnov, Brennan's Conjecture and the Universal Integral Means Spectrum, version 2](https://arxiv.org/pdf/2610.23853v2), especially [Propositions 2.4–2.5](https://arxiv.org/pdf/2610.23853v2#page=8) and [§3, Proposition 3.1](https://arxiv.org/pdf/2610.23853v2#page=12). Theorem 1.1 bounds the supremum of the growth exponents. A finite-radius bound with the same constant for many maps needs an additional check. The proof supplies an absolute constant, including for a degenerating derivative at the center.

## 1. Statement

There exist absolute $0<\beta<1/4$ and $C<\infty$ such that every bounded holomorphic injection $f:\mathbb D\to\mathbb C$ satisfies
$$
   \boxed{\displaystyle
       \int_0^1 (1-r^2)^{\beta-1}
                  \int_0^{2\pi}|f'(re^{i\theta})|\,d\theta\,dr
                  \le C\|f\|_\infty .}                               \tag{1}
$$
In particular, by monotonicity of the integral means of the subharmonic modulus,
$$
        \int_0^{2\pi}|f'(re^{i\theta})|\,d\theta
                \le C\|f\|_\infty(1-r)^{-\beta}
                   \qquad(0\le r<1).                                 \tag{2}
$$
Indeed integrate on the interval from $r$ to one, using $1-u^2\le2(1-u)$. One can replace $\|f\|_\infty$ by the diameter of the image by subtracting $f(0)$ first. No common omitted disk, positive lower bound on $|f'(0)|$ or extension across the boundary of the original map is needed.

## 2. Uniform upper comparison for the signed integral

Scale to $\|f\|_\infty\le1$ and take $F(z)=f(\rho z)/\rho$, $1/2<\rho<1$. Then $\|F\|_\infty\le 2$ and $0<a=|F'(0)|=|f'(0)|\le1$. Take the exponent $t=1$ and therefore $\alpha=2-t=1$ in the paper, and fix $K=[1/5,1/3]$. For $k\in K$, put $b=k-1$, $r=|z|$, $s=1-r^2$,
$$
 G(z)=F(z)+\frac{s F'(z)}{2k\bar z},\quad
 T(z)=\frac{r s^{k-1}}{|F'(z)|},\quad J(z)=\det DG(z),\quad
 M(r)=\int_0^{2\pi}|F'(re^{i\theta})|\,d\theta.
$$
For $r\ge r_0=1/3$ the Cauchy estimate gives $s|F'(z)|\le4$, so $|G|\le L$ there for one absolute $L$, chosen with slack. Write
$$
                 D=-\int_{G^{-1}(B(0,L))}T J\,dA .
$$
The bounds and dilation hypotheses of [Proposition 2.4](https://arxiv.org/pdf/2610.23853v2#page=8) apply. In particular $b>-1$ handles the outer boundary. That proposition represents $D$ as the nonnegative weighted count of pole-free components of superlevel sets for $V_\xi=s^k/|F-\xi|$, with $\xi$ integrated over $B(0,L)$.

In the last step of Proposition 2.5 the paper uses an annulus compactly contained in the disk with constants depending on $f$. The uniform replacement at this exponent is as follows. On $0<r\le1/3$, Koebe distortion and the pre-Schwarzian bound give
$$
       |F'|\asymp a,\qquad |F''/F'|\le C.
$$
On the part with $|G|<L$ we have $s|F'|/(2kr)=|G-F|\le L+2$, hence $r\ge c a$. Differentiating $G$ yields $|J|\le C a^2 r^{-4}$ there, and $T\le C r/a$. Thus
$$
 \int_{\{r\le 1/3,\ |G|<L\}} T |J|\,dA
                \le C a\int_{ca}^{1/3} r^{-2}dr\le C .                \tag{3}
$$
An empty interval means zero. The shrinking excluded disk causes no growth in this estimate.

Use the radial integration by parts on $r_0<r<1$ in [Proposition 2.5, pp. 9–10](https://arxiv.org/pdf/2610.23853v2#page=10). The lower boundary terms are bounded by $C(|M(r_0)|+|M'(r_0)|)\le C a$ by the same compact distortion estimate. The outer terms vanish on each dilation since $b+1=k>0$ and $M,M'$ are bounded for fixed $\rho$. By (3) we obtain their (3.2) at $t=1$, now uniformly:
$$
        D=\int_{1/3}^1 (1-r^2)^{k-1} M(r)
                           (1/k-4r^2)\,dr+O(1).                       \tag{4}
$$
The use of unnormalized angular integrals here matches their area integral convention. Equivalently all angular and signed integrals can be divided by $2\pi$.

## 3. Uniform strictness

Apply [Proposition 3.1 and its concluding integration](https://arxiv.org/pdf/2610.23853v2#page=13) with the same compact $K$ and $I=\{1\}$. It gives constants $R<1$ and $\gamma>0$ depending only on these two intervals. At every center $z$ with $|z|\ge(1+R)/2$ the weighted count restricted to components compactly contained in the pseudohyperbolic disk $D_R(z)$ is at least $\gamma s(z)^{k+1}|F'(z)|$.

For these centers $D_R(z)\subset\{|w|>1/3\}$. Every counted component has an interior maximum, so its target $\xi$ is in the image of this outer annulus by $G$. Thus only $\xi\in B(0,L)$ occur. Integrate in the centers using hyperbolic area $4s(z)^{-2}dA(z)$. Any one component can contribute only for centers whose disk contains a fixed point in that component. Their hyperbolic area is bounded by the area of $D_R(0)$, depending only on $R$. Therefore the global deficit satisfies
$$
        D\ge d \int_{1/3}^1 (1-r^2)^{k-1} M(r)\,dr-O(1)               \tag{5}
$$
for an absolute $d>0$. Here we used $r\ge1/3$ in the area element and added the fixed compact interval $[1/3,(1+R)/2]$, costing at most a constant by Cauchy. This is the uniform version of their (3.3).

For a fully explicit measurability argument for this counting integration, enumerate rational points of the disk and represent each component of $s(w)^k>h|F(w)-\xi|$ by its first rational point. Membership of two rational points in the same component is a countable union of tests for a rational polygonal path contained in that open set, each an open condition through a positive minimum on a compact path. For $\xi\in F(\mathbb D)$, the pole $F^{-1}(\xi)$ varies continuously. One can test connection to it by a final segment with that endpoint. Compact containment in $D_R(z)$ is equivalent to some $n$ making the pseudohyperbolic distances of all rational points of the component at most $R-1/n$. These Borel tests justify Tonelli for the nonnegative counts without choosing maxima measurably.

Combining (4) and (5) gives
$$
         \int_{1/3}^1 (1-r^2)^{k-1} M(r)
                                (4r^2-1/k+d)\,dr\le C.
$$
Fix $0<\delta<\min(1,d)$ and $k=\beta=1/(4+\delta)\in K$. The parenthesis is at least $(d-\delta)/2$ for $r$ above an absolute $r_1<1$. Its negative part on the remaining compact interval costs only an absolute constant. This proves (1) for $F$ uniformly. Fatou as $\rho\uparrow1$ and scaling give (1) and (2).

## 4. Local version for an arc

Suppose $0<t\le h\le1/4$ and $f$ is holomorphic, injective and bounded on
$$
    U=\{\exp(i\theta_0\pm h v):\ \Re v>0,\ |v|<3\}
$$
with one fixed sign. The plus sign is useful for exterior maps. Then
$$
 \boxed{\displaystyle
   \int_{|\theta-\theta_0|\le h}
       |f'(\exp(\pm t+i\theta))|\,d\theta
       \le C\,\operatorname{diam} f(U) (h/t)^\beta .}                \tag{6}
$$
To see this, set $B(v)=f(\exp(i\theta_0\pm hv))$ on the right half-disk $H$ of radius three. The exponential is injective here since $6h<2\pi$. Choose a fixed conformal chart $\phi:\mathbb D\to H$ with $\phi(0)=1$. The inverse chart extends holomorphically with nonzero derivative near the middle of the flat side by reflection. On a narrow strip at distance $x=t/h$ from the edge and $|\Im v|\le5/4$, one has $1-|\phi^{-1}(v)|\asymp x$ and both chart derivatives are bounded above and below. Apply (2) to $B\circ\phi-B(1)$.

For $x$ small, the submean inequality for $|B'|$ on disks of radius $x/4$ centered at $x+iy$, $|y|\le1$, and integration of the centers bound the line integral by $C/x$ times the area integral on that strip, with real part between $3x/4$ and $5x/4$. Under the inverse chart this is bounded by $C/x$ times the area integral of $|(B\circ\phi)'|$ on a disk annulus at boundary distance comparable to $x$. This is $O(x^{-\beta}\operatorname{diam} f(U))$ by (2). For $x$ bounded below and $x\le1$ use Cauchy on a fixed compact subdomain of $H$. Finally $|B'(v)|=h|\exp(i\theta_0\pm hv)|\,|f'(\exp(i\theta_0\pm hv))|$ where the exponential factor is comparable to one on the interval. The angular change of variables proves (6).

In particular any family of exterior injective maps on $|w|>1$ with uniformly bounded images on $1<|w|< e$ obeys the same strict bound on circular means at $e^t$, $0<t\le1/4$, by finitely many arcs. This includes the rescaled dynamical inverses $Z_c(Rw)$ for $1\le R\le2$, $|c|\le C_0$ whenever $g_c(0)\le\log R$. They are univalent on that exterior disk and their images in the stated annulus are bounded in terms of $C_0$ by the uniform dynamical escape estimate $g_c(z)=\log^+|z|+O_{C_0}(1)$. The latter follows by iterating the bounded one-step discrepancy of $\log^+$ under $z^2+c$. The assertion concerns the derivative in the dynamical argument, with $c$ fixed along each arc.


## 5. Disk estimates on an interval of positive powers

The same argument works simultaneously for $t$ in any fixed compact interval of $(0,2)$. Scale as before. Choose a compact $K\Subset(0,1)$ containing all $(2-t)/4$ in its interior, put $\alpha=2-t$, $b=(k-1)\alpha$, and use the integrand $T^\alpha |J|$ in (3). Its inner contribution is now bounded by
$$
        C a^t\int_{ca}^{1/3} r^{-1-t}dr\le C
$$
uniformly in the interval, and the inner integration boundary costs $O(a^t)$. Proposition 3.1 is uniform in both intervals. Its combination with Proposition 2.5 gives
$$
 \int_{1/3}^1 r^{1-t}(1-r^2)^b M_t(r)
                   (4r^2-\alpha/k+t^2 d)\,dr\le C
$$
whenever $b>-1$, with $M_t$ the integral of $|F'|^t$. Take $k=\alpha/(4+\delta t^2)$ with a single small $\delta>0$ below $d$ so that $k\in K$ and
$$
    b+1=\frac{t^2}{4}
               \left(1-\frac{\delta(2-t)^2}{4+\delta t^2}\right)>0 .
$$
The parenthesis in the integral is uniformly positive on a fixed collar. Integrating and using monotonicity again gives the bound with the exponent $b+1$ uniformly for this interval. The right side scales by the $t$th power of the image diameter. For the corresponding local estimate on an arc of length comparable to $h$, the change of variables in §4 contributes an extra factor $h^{1-t}$. The compact interval excludes $t=0,2$.
