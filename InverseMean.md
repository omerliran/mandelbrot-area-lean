# A radial comparison for inverse derivatives and the undamped coefficient sum

Informal mathematics, 29 December 2026. The issue here is an interchange at moving powers of $\Psi'$, where $\Psi$ maps the exterior disk onto the exterior of the Mandelbrot set $M$, with $\Psi(w)=w+b_0+\sum_{k\ge1}b_k w^{-k}$. Let $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$. Use
$$
 d=2^m,\qquad \ell=d-1,\qquad
 D(x)=x^\ell P_m'(1/x)/d,\qquad B_k=[x^{k+1}]D(x)^{k/\ell}.
$$
In [DerivativeList](DerivativeList.md) the coefficient sum stopped below $\ell$ and carried a radius factor. Put $p_\ell=0$ and $p_k=B_k^2/[k(1-k/\ell)]$ otherwise. The undamped expression has a sharp transition. For any integer sequence $0\le J=o(d)$,
$$
 \boxed{\displaystyle
      \lim_{m\to\infty}\left(\frac{\ell}{\ell+1}-
                         \sum_{1\le k\le2\ell} p_k\right)=a,
 \qquad
       \sum_{\ell<k\le2\ell+J}|p_k|\sim\frac{d^{2J/\ell}}{36\log d}.}
                                                                    \tag{1}
$$
In particular, stopping at $2\ell+\lfloor\ell(\log\log d+\tau)/(2\log d)\rfloor$ for fixed real $\tau$ gives $a+e^\tau/36$. The correction is independent of the bulk area. We also obtain a quantitative mean-square asymptotic for the coefficients of $1/\Psi'(1/x)$ in (7). The polynomial perturbation in §5 tests whether these evaluations determine $a$. They leave its value open.

The proof uses the strict inverse-first-power theorem from [OpenAI Family 072](https://github.com/openai/math/blob/main/lean/docs/072.md) and a local comparison at the inverse-square endpoint. We give a short proof of the comparison using a variable radial potential in the critical-point argument of [OpenAI](https://github.com/openai/math/blob/main/preprints/A-strict-inverse-first-power-bound-for-univalent-functions-September-24-2026/paper.pdf) and [Binder, Ivrii, Prause and Smirnov, §2](https://arxiv.org/pdf/2610.23853v2#page=6). The uniform inverse-square bound alone also follows from the spectrum result and [Bertilsson, Theorem 3.7](https://kth.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf#page=49).

## 1. Comparing any two inverse-square means

Write $\langle\cdot\rangle$ for normalized angular mean and let $f$ be holomorphic and injective on the unit disk. For $0<u\le T\le1$ we have
$$
 \boxed{\displaystyle
 u\left\langle|f'(e^{-u+i\theta})|^{-2}\right\rangle
  \le C T\left\langle|f'(e^{-T+i\theta})|^{-2}\right\rangle .}         \tag{2}
$$
There is no loss in the ratio $T/u$. The constant is absolute. In particular for $f'(0)=1$, take $T=1$ and use the Koebe distortion theorem on a compact disk.

By replacing $f(z)$ by $f(\rho z)/\rho$ and taking $\rho\uparrow1$ it suffices to prove (2) for maps univalent on a neighborhood of the closed disk. Put $w=t+i\theta$, $z=e^{-w}$, $F(w)=f(z)$ and $h(t)=\langle |F'|^{-2}\rangle$. Define $A=T-u/2$ and choose
$$
 \alpha(t)=
 \begin{cases}
  t/2&0<t\le u,\\
  t-u/2&u\le t\le T,\\
  A\exp(2(t-T)/T)&T\le t .
 \end{cases}
$$
Define $q(t)>0$ by $q'/q=1/\alpha$, $q(T)=A$. It is $t^2/(2u)$ on the first interval, $t-u/2$ on the second, and
$$
 q(t)=A\exp\big(T(1-e^{-2(t-T)/T})/(2A)\big)
$$
on the last. In particular $q$ is $C^1$. As a function of $z$ it extends positively and with two continuous derivatives at zero since $2/T\ge2$.

For $\xi\in\mathbb C$ consider the potential and its critical map
$$
 V_\xi(w)=q(t)/|F(w)-\xi|,\qquad G(w)=F(w)-\alpha(t)F'(w).
$$
Away from a pole the critical equation for $\log V_\xi$ is $G(w)=\xi$. The center $z=0$ cannot be critical away from a pole, because the radial factor has zero gradient there and $f'(0)\ne0$. For $J=\det DG$ in the $t,\theta$ coordinates, direct differentiation with $R=F''/F'$ gives
$$
 \frac{J}{|F'|^2}=(1-\alpha')-(2-\alpha')\alpha\Re R+\alpha^2|R|^2.
$$
At a critical point off the joins $t=u,T$, the Hessian of $\log V_\xi$ has trace $-\alpha'/\alpha^2<0$ and determinant $-J/(\alpha^4|F'|^2)$. Thus a positive $J$ gives a saddle and a negative $J$ gives a local maximum.

We claim, with $W=(q/\alpha)^4$,
$$
         \int_0^\infty\left\langle W |F'|^{-4}J\right\rangle\,dt\le0.
                                                                    \tag{3}
$$
For each regularized map this is absolutely convergent. At $t=0$ use extension across the boundary and $W=(t/u)^4$ on the first interval. At infinity, $|F'|\asymp_f e^{-t}$, $R=O_f(1)$ and $W\alpha^2|F'|^{-2}=O_{f,u,T}(e^{(2-4/T)t})$.

To prove (3), omit the target images under $G$ of the two joins, the critical values on the smooth pieces, $f(0)$ and $f(\partial\mathbb D)$. They form a null set by smoothness on the joins and Sard's theorem. For every remaining target the critical points are finite, by regularity and compactness since $G$ tends to the boundary curve at one end and tends to infinity at the other. For regular $s>0$, each component of $\{V_\xi>s\}$ is relatively compact in the disk and has no holes. A hole would contradict the minimum principle for $\log V_\xi$, which is superharmonic also across the joins by continuity of the normal derivative, and not constant on any open set. Thus each component has one regular Jordan boundary. The index count of the gradient is one there since it points inward. Each maximum and each simple pole contributes one and each saddle contributes minus one. There is at most one pole over all components by injectivity. The number of maxima above $s$ is therefore at least the number of saddles above $s$.

Integrate against $4s^3ds$, then over the target plane. The critical value raised to the fourth power is exactly $W|F'|^{-4}$. Changing variables through the positive and negative Jacobian regions proves (3).

Now $h'=-2\langle |F'|^{-2}\Re R\rangle$ and $h''=4\langle |F'|^{-2}|R|^2\rangle$, by averaging the Laplacian. Since $(W\alpha^2)'=2(2-\alpha')W\alpha$, we get
$$
  \left\langle W|F'|^{-4}J\right\rangle
   =W(1-\alpha')h+\tfrac14(W\alpha^2h')'.                            \tag{4}
$$
The differentiated expression is continuous at the joins and vanishes at both ends. The first term is zero from $u$ to $T$.

Let $L(t)=e^{-2t}h(t)$, a decreasing function by subharmonicity of $|1/f'|^2$. From (3) and (4),
$$
 \frac u{10}L(u)
 \le\frac12\int_0^u(t/u)^4 h(t)\,dt
 \le\int_T^\infty W(\alpha'-1)h\,dt
 \le \frac{e^6}2 T L(T).
$$
Indeed with $v=(t-T)/T$ one has $W\le e^{4-8v}$, $\alpha'\le2e^{2v}$ and $h(t)\le e^{2+2v}L(T)$. This proves (2) with $C=5e^6$.

## 2. What the strict exponent controls

Let $S(x)=\Psi'(1/x)$, $S(0)=1$, and use $\log S(0)=0$ to fix the powers of $S$. Take $f(x)=1/\Psi(1/x)$. This is a normalized univalent disk map. Indeed $\{|c|\le1/4\}\subset M$, and $f'(x)=S(x)/(x\Psi(1/x))^2$. The factor $x\Psi(1/x)$ and its reciprocal are bounded, by the interior disk and boundedness of $\Psi$ on a collar. By (2) and the [strict first-power estimate](https://github.com/openai/math/blob/main/lean/docs/072.md), there are $0<\beta<1/4$ and a universal constant for normalized disk maps $g$ such that
$$
  \langle |g'|^{-2}\rangle_{e^{-1/N}}\ll N,\qquad
  \langle |g'|^{-1}\rangle_{e^{-1/N}}\ll N^\beta .
                                                                    \tag{5}
$$
Throughout $N\ge1$. Consequently if $H=S^{-1/2}$, Parseval gives
$$
 \sum_{j\le N}|H_j|^2\ll N^\beta,\qquad
 \sum_{j\ge N}(1+j)^{-1/4}|H_j|^2\ll N^{\beta-1/4}.
$$
The second statement uses dyadic summation. In particular it needs the strict gain.

We will need a quantitative version of (2) near its endpoint. Uniformly for $1\le\lambda\le 2$ and $0<u\le T\le 1$, put $M_\lambda(t)=\langle |f'(e^{-t+i\theta})|^{-\lambda}\rangle$. Then
$$
 \boxed{\displaystyle u^{\lambda^2/4}M_\lambda(u)
  \le C T^{\lambda^2/4} M_\lambda(T).}                               \tag{6}
$$
To see this, set $p=\lambda+2$ and make just two changes in §1. Use the exponent $p$ instead of 4 throughout the signed count and give $\alpha$ the middle slope $4/p$. Thus $\alpha=u/2+(4/p)(t-u)$ on $[u,T]$ and $A=\alpha(T)\in[T/2,4T/3]$. Keep $q'/q=1/\alpha$, $q(T)=A$. With $h=\langle |F'|^{-\lambda}\rangle$, $W=(q/\alpha)^p$, we have
$$
 \begin{aligned}
 \lambda^2\left\langle W |F'|^{-p} J\right\rangle
   &= W\left(\lambda^2(1-\alpha')h
               +\lambda(2-\alpha')\alpha h'+\alpha^2 h''\right)\\
   &=(4-p\alpha')Wh+
       \left(W\alpha^2 h'+(p-4)W\alpha h\right)' .
 \end{aligned}
$$
This uses $W'=p(1-\alpha')W/\alpha$. Absolute integrability and vanishing of the boundary term follow as before, the tail now bounded for fixed regularization by $O_{f,u,T}(\exp(\lambda(1-2/T)t))$. With $b=p(4-p)/4=1-\lambda^2/4$, we have $W=(A/\alpha)^b$ in the middle. On $[0,u]$ it equals $W(u)(t/u)^p$. Thus the positive contribution from $[u/2,u]$ is at least $c u(T/u)^b M_\lambda(u)$. The middle term vanishes. On $t\ge T$, setting $v=(t-T)/T$, the absolute cost is at most
$$
 C T M_\lambda(T)\int_0^\infty e^{(-2p+2+\lambda)v}\,dv
      \ll T M_\lambda(T)
$$
by $W\ll e^{-2pv}$. This proves (6). The constant independent of $\lambda$ will allow optimization as $\lambda\uparrow2$.

## 3. A quantitative inverse-square limit for the parameter map

For $t>0$, $r=e^{-t}$, $x=re^{i\theta}$ and $N\ge3$ we obtain
$$
 \begin{aligned}
 (1-r^2)\left\langle
        \left|S(x)^{-1}-\frac1{3(1+x)}\right|^2\right\rangle
   &\ll \mathcal E(1/t),\\
 \frac1N\sum_{j\le N}\left|[x^j]S(x)^{-1}-\frac{(-1)^j}3\right|^2
   &\ll \mathcal E(N),
 \qquad \mathcal E(N)=\frac{1}{\sqrt{\log N}} ,
 \end{aligned}                                                       \tag{7}
$$
where the first estimate is for $0<t\le1/3$. The second follows by Parseval at $t=1/N$. In particular the positive measures
$$
       (1-r^2)|S(re^{i\theta})|^{-2}\frac{d\theta}{2\pi}
              \rightharpoonup \tfrac19\delta_\pi
$$
converge weakly by the Poisson kernel and Cauchy–Schwarz. This time the exact constant uses the recurrence. We prove (7) without any assertion about the area of the boundary.

### Expansion in a neighborhood of the left tip

Write $Z=t+i\vartheta$, $c=\Psi(-e^Z)$ with $|\vartheta|\le\pi$. We use two results proved in [TipMass §6](TipMass.md). First
$$
        c=-2-\tfrac32 Z^2+O(|Z|^3),\qquad |Z|\ll |c+2|^{1/2}          \tag{8}
$$
where the expansion is local as $Z\to0$ with $t>0$ and the second bound holds on $0<t\le1$. The latter follows there by evaluating the dynamical ray at the parameter. Second, introduce the elliptic coordinates
$$
 R(z)=\operatorname{arccosh}\frac{|z+2|+|z-2|}{4},\qquad
 A(z)=\arccos\frac{|z+2|-|z-2|}{4}.
$$
For the exterior dynamical inverse $\psi_c$ and $u>t/2$ we have
$$
 \begin{aligned}
 |R(\psi_c(e^{u+i\alpha}))-u|+
 |A(\psi_c(e^{u+i\alpha}))-\arccos(\cos\alpha)|
          &\ll |c+2|^{1/2}.
 \end{aligned}                                                       \tag{9}
$$
The use here is for small $|c+2|$. Recall the reason for uniformity even near the folds. Under $z\mapsto z^2-2$ the two coordinates transform by doubling and the tent map $T(a)=\arccos(\cos(2a))$. Changing the parameter adds an $O(|c+2|^{1/2})$ error to each. On any complete ray tail the $A$-values form an interval. The length under $T^2$ is at least twice the interval length or at least $\pi/2$. Iterating backwards from a tail near infinity proves the uniform angle estimate.

### A product estimate and the first bad intervals

Write $w=-e^{t+i\vartheta}$ and choose $m$ so that $8\le 2^m t<16$. The expansion
$$
       P_m(\Psi(w))=w^d+u_m(w),\qquad |u_m(w)|\le3|w|^{1-d}
$$
follows by the formal expansion in [DerivativeList §4](DerivativeList.md), followed by the maximum principle for $w^{d-1}u_m$ on the exterior disk. For fixed $m$ all cluster values of $\Psi$ at the circle lie in $M$, so $|P_m|\le2$ there. Cauchy's estimate on the disk of radius $(|w|-1)/2$ gives $|u_m'(w)|\le6/t$ and hence
$$
          |(P_m\circ\Psi)'(w)|\gtrsim d,\qquad |P_m(c)|\le e^{16}+3.
                                                                    \tag{10}
$$
Every earlier iterate is bounded absolutely as well, by escape at large modulus.

Two consequences of the derivative recurrence will be useful. First set $\rho=(1+\sqrt{1+4|c|})/2$, so that $e_i=(|P_i(c)|-\rho)_+$ satisfies $e_{i+1}\ge2\rho e_i$. Thus $\sum_{i\le m} e_i\ll1$. Every product of $q$ successive factors $2P_i(c)$ through $i=m-1$ has modulus at most $C(2\rho)^q$, and therefore
$$
 |P_j'(c)|\le C(2\rho)^j\quad(0\le j\le m),\qquad
 |\Psi'(w)|^{-1}\le C\rho^m .
                                                                    \tag{11}
$$
On a shell $b_0\delta\le|\vartheta|\le2b_0\delta$ with $b_0>0$ fixed small, $\delta=2^{-n}$ small and $t\ll\delta$ with sufficiently small implicit constant, (8) gives $|c|\le2-c_1\delta^2$ for a fixed $c_1>0$. Consequently
$$
           |\Psi'(w)|^{-1}\ll t^{-1+\kappa\delta^2}                  \tag{12}
$$
for some $\kappa>0$. Outside all these shells and away from the tip the same estimate holds with a fixed positive gain. Indeed any cluster value in $M$ there differs from $-2$ by (8), and $P_1(c)=c(c+1)$ shows that $-2$ is the only point of $M$ of modulus two.

Second, in a shell write $Z=\delta v$, $v=s+iy$, $s=t/\delta$, $b_0\le|y|\le2b_0$. Put
$$
 B_\delta(v)=\delta^{-2}\big(\Psi(-e^{\delta v})+2\big),\qquad
 z_j=P_{n+j}(c)=\psi_c(e^{2^j v}),\qquad
 \chi_j=|z_j^2-4|^{1/2},\qquad k=m-n.
$$
We call $v$ good if
$$
    2^j s+|\sin(2^j y)|\ge K(j+1)\delta
                      \qquad(1\le j\le k)                           \tag{13}
$$
for an absolute sufficiently large $K$. At every good point with $0<s\le b_0$,
$$
                         |B_\delta'(v)|\gtrsim1.                   \tag{14}
$$
For this assertion we do not need $s$ to be much smaller than $b_0$. When $s\le b_0$, (8) gives $|c+2|\ll\delta^2$, so (11) implies $|P_n'(c)|\ll\delta^{-2}$ even if $\rho$ slightly exceeds two. By (9), $\chi_0\gtrsim1$ and $\chi_j\gtrsim K(j+1)\delta$ at the good point. Indeed
$$
              \chi_j=2\sqrt{\sinh^2 R(z_j)+\sin^2 A(z_j)} .
$$
The key near-telescoping product is
$$
 |z_j|^2\chi_j^2=|(z_{j+1}-(c+2))^2-4|\le\chi_{j+1}^2+C\delta^2.
$$
Dividing by $\chi_{j+1}^2$ and multiplying costs only a bounded factor since $\sum_{j=1}^k\delta^2/\chi_j^2$ is bounded. Thus
$$
  \prod_{j=i}^{k-1}|2z_j|\ll 2^{k-i}\chi_k/\chi_i.
$$
The recurrence for $P_m'$ gives $|P_m'(c)|\ll 2^k(\delta^{-2}+\delta^{-1})$ by separating the term with $P_n'(c)$ and summing the products with $i\ge1$. By (10), $|\Psi'(w)|\gtrsim\delta$, proving (14).

Partition $b_0\le |y|\le 2b_0$ into its two intervals. Test each interval $I$ of length $h$ at $h+i y_I$ with $y_I$ the midpoint. At each test recalculate $k$ so that $8\le2^k h<16$. The top intervals are good for $\delta$ small. Bisect good intervals and stop at the first bad intervals, meaning (13) fails with $s=h$. For any disjoint collection of these stopped intervals,
$$
                          \sum_I h^2\ll\delta^2 .                   \tag{15}
$$
Assign a violating $j\ge1$ to each. Then $h\le K(j+1)2^{-j}\delta$ and $|\sin(2^j y)|\le2K(j+1)\delta$ throughout the interval. The total length for that $j$ is $O((j+1)\delta)$ by periodicity. Multiplying by the bound for $h$ and summing proves (15).

### Transferring the cost to all smaller heights

If the test on the parent of $I$ passed, (14) and (6) yield
$$
    \int_I |B_\delta'(s+iy)|^{-\lambda}\,dy
              \ll h(h/s)^{\lambda^2/4},\qquad 0<s\le h,\quad
                                1\le\lambda\le2.                     \tag{16}
$$
Here and below the implicit constants are independent of all these quantities. For details rescale by setting $B(v)=B_\delta(hv+i y_I)/h$ on the fixed right half-disk $H=\{|v|<5,\ \Re v>0\}$. This is univalent since the exponential has no repetitions there after the small scaling. At the parent test point with rescaled coordinates $2\pm i/2$, $|B'|$ is bounded below. By distortion it has a uniform lower bound on any fixed compact subset of $H$.

Let $\phi$ map the disk conformally to $H$ with $\phi(0)=1$. On a neighborhood of the central portion $[-i,i]$ of the flat edge the inverse chart extends holomorphically with derivative bounded above and below, by reflection. Apply (6) at $T=1$ to $B\circ\phi$, using the derivative bound at $1$ and compact distortion. At height $z=s/h$ sufficiently small, use the sub-mean inequality for $|B'|^{-\lambda}$ on disks of radius $z/2$ and integrate the centers over $\Re v=z$, $|\Im v|\le1/2$. The resulting bound is $C/z$ times the area integral over the strip swept out by these disks. Pulling it back to the unit disk costs only a constant, and gives an annulus with $-\log|\zeta|\asymp z$. Its integral is $O(z^{1-\lambda^2/4})$ by (6). Larger $z\le1$ are covered by compact distortion. Rescaling proves (16).

For a given $s=t/\delta$ small, continue the bisection only down to a length in $[s,2s)$. Good terminal cells together contribute $O(s)$ to $s\int |B_\delta'(s+iy)|^{-2}\,dy$ by distortion. On stopped bad cells use (16) with $\lambda=2-\gamma$, $\gamma=2\kappa\delta^2\le1/2$, decreasing $\kappa$ if needed. Since $|B_\delta'|^{-1}\lesssim s^{-1} t^{\kappa\delta^2}$ there by (12),
$$
 \begin{aligned}
 s\int_I |B_\delta'(s+iy)|^{-2}\,dy
      &\ll h^{1+\lambda^2/4}
               s^{-\gamma^2/4}t^{\gamma\kappa\delta^2}\\
      &\le h^{2-\gamma}t^{\kappa^2\delta^4}.
 \end{aligned}
$$
The argument of (15) gives $\sum_I h^{2-\gamma}\ll\delta^{2-\gamma}\ll\delta^2$ uniformly, by summing $(j+1)^{2-\gamma}2^{-j(1-\gamma)}$ and using $\gamma=O(\delta^2)$. Returning to $\vartheta$ proves
$$
 t\int_{b_0\delta\le|\vartheta|\le2b_0\delta}
      |\Psi'(-e^{t+i\vartheta})|^{-2}\,d\vartheta
            \ll t/\delta+\delta^2\exp(-\kappa^2\delta^4\log(1/t)).
                                                                    \tag{17}
$$

Sum (17) over dyadic shells from $|\vartheta|\asymp t^{2/3}$ to a fixed small angle. The geometric first term sums to $O(t^{1/3})$. Split the second term at $\delta=(\log(1/t))^{-1/4}$. Below this threshold sum $\delta^2$, above it use the exponential, giving $O((\log(1/t))^{-1/2})$ in all. On the remaining outer arc use (12) with a fixed gain $\eta>0$ and (6) with $\lambda=2-2\eta$ for small $\eta$. Then the normalized contribution of that arc is $O(t^{\eta^2})$ by taking the supremum for the remaining power $2\eta$.

The model $S_0(x)=3(1+x)$ itself contributes $O(t^{1/3})$ in normalized inverse-square mass outside the central arc $|\vartheta|\lesssim t^{2/3}$. On the central arc take $x=-e^{-Z}$ in (8). Cauchy's estimate on disks of radius $t/2$ gives
$$
   S(x)=e^{-Z}\big(3 Z+O(|Z|^3/t)\big),
   \qquad S(x)/S_0(x)=1+O(t^{1/3}).
                                                                    \tag{18}
$$
The logarithms match with the same error by continuation from the negative real ray, where both are real. The normalized mean of $|S_0|^{-2}$ is $1/9$, so the central error costs only $O(t^{2/3})$. This proves (7).

## 4. Recovering the undamped sum

Set $T(x)=x\Psi(1/x)$ and
$$
     A_k(u)=[x^{k+1}]S(x)^u,\qquad
     E(x)= x^\ell P_m'(\Psi(1/x))S(x)/d .
$$
For every $k\ge1$,
$$
                B_k=[x^{k+1}]S(x)^{1-k/\ell}E(x)^{k/\ell}.          \tag{19}
$$
Indeed $B_k$ is the coefficient of $c^{-1}$ in the Laurent expansion of $(P_m'(c)/d)^{k/\ell}$ having leading term $c^k$. Substitute $c=\Psi(w)$ in the residue and use $x=1/w$.

The first departure of $E$ from one can be found exactly by taking the square root of $P_{m+1}(\Psi(w))-\Psi(w)$, using the expansion before (10) at level $m+1$. We obtain
$$
 \begin{aligned}
 P_m(\Psi(w))&=w^d-\tfrac12\Psi(w)w^{-d}+O(w^{2-3d}),\\
 E(x)&=1+\tfrac12 x^{2\ell+1}\big(T(x)-S(x)/d\big)+O(x^{4\ell+2}).
 \end{aligned}
$$
In particular
$$
 \begin{aligned}
 B_k&=A_k(1-k/\ell)  &&(1\le k<2\ell),\\
 B_{2\ell+j}&=A_{2\ell+j}(-1-j/\ell)\\
       &\quad +(1+j/(2\ell))[x^j](T-S/d)S^{-1-j/\ell}
                        &&(0\le j<2\ell+1).
 \end{aligned}                                                       \tag{20}
$$
At $j=0$ this gives $A_{2\ell}(-1)=-\ell/d$, since $\deg D^2\le2\ell$. This exceptional coefficient is consistent with the mean in (7).

### The lower part

Here is a summable majorant, with $0/0$ assigned the value zero,
$$
             \sum_{k\ge1}\sup_{-1/2\le u\le1}
                          \frac{|A_k(u)|^2}{k|u|}<\infty.           \tag{21}
$$
Take a dyadic block $N\le k<2N$, $N\ge4$, and use $r=e^{-1/N}$. We have $|\log S|\ll\log N$ on this circle by integration of the pre-Schwarzian bound for univalent functions along a radius in the exterior. The bound follows from the second Taylor coefficient estimate on disks of radius comparable to the distance to the unit circle. For $|u|\le1/2$, use $A_k(0)=0$ and Cauchy–Schwarz on the integral of $A_k'$ from zero to $u$. The contribution to (21) is at most
$$
 \frac1N \int_{-1/2}^{1/2} \sum_{N\le k<2N}|A_k'(v)|^2\,dv
                    \ll N^{-1/2}\log^2 N .
$$
Use Parseval, (5) for negative $v$, and $\langle |S|^2\rangle_r\ll N$ for positive $v$ by the area theorem. On the negative half alone the bound is $O(N^{-1+\beta}\log^2 N)$.

For $1/2\le u\le1$ divide the exponent interval into pieces $I$ of length $1/\log N$ or smaller, starting at one and moving down. For the upper endpoint $v$ of each piece the same derivative estimate and the triangle inequality in Euclidean norm give
$$
 \sum_{N\le k<2N}\sup_{u\in I}|A_k(u)|^2\ll\langle|S|^{2v}\rangle_r
                                       \le (N E_N)^v,\qquad
 E_N=N^{-1}\langle|S|^2\rangle_r .
$$
Indeed $|S^{u-v}|$ stays bounded, and the factor $\log N$ in the derivative cancels the interval length. Now $\sum_{N=2^j}E_N<\infty$ by Parseval and $\sum k|b_k|^2\le1$, first summing $N^{-1}\exp(-2(k+1)/N)$ over $N$ at fixed $k$. If $E_N\ge N^{-1/2}$, the bounds $(N E_N)^v/N$ sum geometrically to $O(E_N)$. Otherwise their sum is $O(N^{-1/2}\log N)$. This proves (21).

For each fixed $k$, $A_k(1)=-k b_k$. By (20), (21), dominated convergence and the area theorem,
$$
 \sum_{k<\ell}p_k\longrightarrow \sum_{k\ge1}k |b_k|^2=1-a,\qquad
 \sum_{\ell< k\le3\ell/2}|p_k|\ll d^{-1+\beta}\log^2 d .              \tag{22}
$$

### Localizing to a narrow group of coefficients

Write $L=\lfloor d/\log d\rfloor$ and let $I$ be any interval of at most $L$ consecutive frequencies between zero and $4d$. Put $r=e^{-1/d}$ and use $\vartheta$ for angular distance with sign from $-1$. We claim that the Fourier coefficients on $I$ of
$$
             (S^{-\sigma}-S_0^{-\sigma})(re^{i\theta})
$$
have Euclidean norm at most
$$
 C
 \begin{cases}
 Q^\sigma &1/2\le\sigma\le1,\\
 d^{\sigma-1} Q &1\le\sigma\le 2 ,
 \end{cases}
 \qquad Q=(d/L)^\beta\left(L/\sqrt{\log L}\right)^{1/2}.            \tag{23}
$$
The same bounds with a factor $\log d$ hold for the derivative in $\sigma$. We have $Q=o(\sqrt L)$ precisely because we can take $\beta<1/4$. The bounds remain true for
$$
              (T-S/d)S^{-\sigma}-2 S_0^{-\sigma}
$$
on the same circle.

On $|\vartheta|\le d^{-2/3}$ use (18), where also $T-S/d=2+O(d^{-2/3})$. The $L^2$ norm of the difference is $O(d^{-1/3}d^{\sigma/2})$ for $\sigma\le1$ by the model norm and Hölder. For $\sigma\ge1$ it is $O(d^{-1/3}d^{\sigma-1}\sqrt d)$. Both fit (23), also after differentiation with the extra logarithm. Off this arc the model has squared norm $O(d^{2/3})$ at exponent one. Use Hölder below one and the bound $|S_0|^{-1}\ll d$ above one. For the actual map, $|S|^{-1}\ll d$ by distortion and $|S|\ll d$ by the area theorem. Hence $T-S/d$ is bounded and so it suffices to control the absolute pairings of $|S|^{-\sigma}$ with a test polynomial for $1/2\le\sigma\le1$.

Partition the circle into $L$ equal arcs $J$, retaining those meeting $|\vartheta|>d^{-2/3}$. Let $a_J=(1-1/L)e^{i\theta_J}$ at the midpoint angle of each. Then
$$
       \int_J |S(re^{i\theta})|^{-\sigma}d\theta
          \ll L^{-1}(d/L)^{\beta\sigma}|f'(a_J)|^{-\sigma}.         \tag{24}
$$
Indeed replace $S$ by $f'$ up to bounded factors, use the sub-mean inequality on disks of radius $1/(4d)$, and integrate in $\theta$. The result is bounded by $C d$ times the area integral of $|f'|^{-\sigma}$ on the union of these disks. Change variables there by $z=\phi_a(\zeta)=(a+\zeta)/(1+\bar a\zeta)$, $a=a_J$. Throughout the union,
$$
  1-|z|^2\asymp d^{-1},\quad |1-\bar a z|\asymp L^{-1},\quad
  1-|\zeta|^2\asymp L/d,\quad |\phi_a'(\zeta)|\asymp L^{-1}.
$$
For $g=(f\circ\phi_a-f(a))/((1-|a|^2)f'(a))$ we have $|f'(z)|\asymp|g'(\zeta)f'(a)|$. Apply the strict estimate (5) and Hölder on the transformed annulus to $g$. Its integral of $|g'|^{-\sigma}$ is at most $C(L/d)(d/L)^{\beta\sigma}$, proving (24) after accounting for the Jacobian.

By distortion within each arc at the base radius and (7),
$$
 \sum_J L^{-1}|f'(a_J)|^{-2}\ll L/\sqrt{\log L}.
$$
Indeed the retained arcs stay outside $|\vartheta|\le d^{-2/3}/2$ and the model there costs at most $O(d^{2/3})$. A test polynomial $p$ of unit circle $L^2$ norm, supported in the frequency interval $I$, satisfies $\sum_J L^{-1}\sup_J |p|^2\ll1$. Modulate to degree at most $L$ and integrate the absolute derivative of $|p|^2$ to bound the excess of the supremum over the local average. Then use $\|p'\|_2\le L$ after modulation. Thus (24), Hölder and Cauchy–Schwarz give
$$
         \int_{\rm retained} |p| |S|^{-\sigma}\,d\theta\ll Q^\sigma.
$$
Duality proves (23), with the extra $\log d$ when differentiating. Removing the radial weights costs at most $e^4$ throughout. Finally on each interval of exponents of length at most $L/\ell$, the same bounds apply at its right endpoint with the supremum over that interval **inside** the Euclidean norm. Use the coefficient vector at that endpoint and integrate its derivative in norm, since $(L/\ell)\log d=O(1)$.

### The exact mass through and beyond the second integer exponent

For any sequence of integers $0\le J=o(d)$ we have
$$
 \boxed{\displaystyle
 \sum_{\ell<k\le2\ell+J}|p_k|
          \sim\frac{d^{\,2J/\ell}}{36\log d}.}                       \tag{25}
$$
Here are the two sides of the calculation. Use $k=2\ell+j$. From (20), for $-\ell/2<j<0$ our model coefficient is the first term below, and for $1\le j\le J$ it is the sum of both,
$$
 [x^{2\ell+1+j}]S_0^{-1-j/\ell}
        +2(1+j/(2\ell))[x^j]S_0^{-1-j/\ell}.
$$
At $j=0$ keep the exact zero. Split the negative indices into blocks of length $L$ starting at $-1$ and moving left. The sum of the squared differences from this model is $O(Q^2)$ by (23), since the successive bounds $Q^{2(1-hL/\ell)}$ for blocks numbered $h\ge0$ are geometric with ratio bounded away from one. On the positive side start instead at $J$ and move left in blocks of length $L$. The corresponding cost is $O(d^{2J/\ell}Q^2)$ by the second estimate in (23). Together the squared errors are $o(Ld^{2J/\ell})$.

For $v=j/\ell$ and positive integer $n$ the exact formula
$$
       [x^n]S_0^{-1-v}=(-1)^n 3^{-1-v}\prod_{i=1}^n(1+v/i)
$$
gives a bound $O(d^{j/\ell})$ on the negative side for $n=2\ell+1+j$. For $|j|=o(d)$, $j\ne0$, the model coefficient is
$$
       d^{j/\ell}\left(\frac{(-1)^j\operatorname{sgn}(j)}3+o(1)\right).
                                                                    \tag{26}
$$
Indeed the logarithm of the product differs from $v\log n$ by $O(|v|)$, and $v\log(j/d)=o(1)$ even for the second term with $n=j>0$. The first term alone has the opposite sign to $(-1)^j$. The factor two from $T(-1)$ reverses it on the positive side.

The negative indices with $|j|>d/\sqrt{\log d}$ have negligible squared model sum by the geometric bound. On the rest of the range $(2\ell+j)(1+j/\ell)\sim 2d$ uniformly. The sum of the squared model coefficients is asymptotic to
$$
         \frac19\sum_{j=-\infty}^J d^{2j/\ell}
                 \sim\frac{d\,d^{2J/\ell}}{18\log d},
$$
since omission of the single index zero is negligible. This is stable under the squared errors just estimated by the triangle inequality in the weighted norm, as the denominator stays comparable to $d$ for $-\ell/2<j\le J$. The contribution from the earlier interval in (22) is negligible as well. This proves (25).

Taking $J=0$ proves (1) with an asymptotic for the added mass. For any fixed real $\tau$ take instead
$$
    J=\left\lfloor\frac{\ell}{2\log d}(\log\log d+\tau)\right\rfloor.
$$
Since $p_k\le0$ on the upper interval, (22) and (25) imply
$$
 \boxed{\displaystyle
       \lim_{m\to\infty}\left(\frac{\ell}{\ell+1}
                  -\sum_{k=1}^{2\ell+J}p_k\right)=a+\frac{e^\tau}{36}.}
                                                                    \tag{27}
$$
The additive term is explicit. Subtracting two instances of (27) eliminates the unknown area along with all of the lower interval.

## 5. Changing the last step and checking for independence

A stronger test is to keep the whole coefficient window in (27) and change only the polynomial in its last step. For a fixed polynomial $g$ with real coefficients use $P_m+d g$ in place of $P_m$, thus $D_g=D+x^\ell g'(1/x)$. Write $B_k(D_g)$ and $p_k(D_g)$ for the resulting expressions, again assigning zero at $k=\ell$. With $J$ as in (27), we obtain
$$
 \boxed{\displaystyle
 \lim_m\left(\frac{\ell}{\ell+1}-\sum_{1\le k\le2\ell+J} p_k(D_g)\right)
          =a-\int_M|g'|^2\,dm+\frac{e^\tau}{36}.}                     \tag{28}
$$
For $g(c)=\lambda c$ the bulk term is $(1-\lambda^2)a$. At $\lambda=1$ it vanishes. This yields an exactly evaluated sum in the same family, but the coefficient of the unknown vanishes with it.

Here are the details. For integer $j$ and a fixed polynomial $h$ put
$$
 C_j(u;h)=[w^{-1}]w^j h(\Psi(w))\Psi'(w)^u .
$$
Then
$$
            \sum_{j\ge1} j^{-1}\sup_{-1/2\le u\le1}|C_j(u;h)|^2<\infty .
                                                                    \tag{29}
$$
In the proof of (21) the extra factor is bounded on all the circles in use, and its fixed pole order in the reciprocal variable does not affect Parseval. For $|u|\le1/2$ use also the vector at zero, bounded in squared norm on each dyadic block by Parseval.

For constant $g$ there is nothing to check. Otherwise for large $m$ put $q=k/\ell$. Throughout the indicated range the binomial expansion gives
$$
 \begin{aligned}
    B_k(D_g)&=B_k+U_k+V_k,\\
    U_k&=q\,C_{k-\ell}(2-q;g'),\\
    V_k&=\tbinom q2 C_{k-2\ell}(3-q;(g')^2).
 \end{aligned}                                                       \tag{30}
$$
Indeed the third binomial term after the constant starts at degree $3(\ell-\deg g')$, beyond $k+1$. For the first two corrections substitute $c=\Psi(w)$ as in (19). Before multiplication by the fixed polynomial, the largest leading exponent is $\ell+J$. This is too small for $E-1$ to affect the residue. At $k=\ell$ the coefficient still vanishes by degree.

For $j=k-\ell\ne0$ one has
$$
       \frac{|U_k|^2}{k(1-k/\ell)}
           =-\frac{1+j/\ell}{j}|C_j(1-j/\ell;g')|^2 .
$$
Its absolute value is dominated by a summable sequence by (29), since only a fixed finite number of negative $j$ are possible. Differentiating $g\circ\Psi$ gives $C_j(1;g')=-j[w^{-j}]g(\Psi(w))$. Thus the sum of the signed terms from $|U_k|^2$ tends to
$$
              -\sum_{j\ne0} j\,|[w^{-j}] g(\Psi(w))|^2
                         =\int_M |g'|^2\,dm.
$$
The last step is Green's formula applied to $g$ on the interiors of exterior equipotentials decreasing to $M$. It includes any boundary area. For $V_k$ its support has $2\ell-O_g(1)\le k\le2\ell+J$, and its absolute weighted squared mass is $O_g((1+J)/d)$ by (29), which tends to zero. The total absolute weighted squared mass from $B_k$ is bounded by (22) and (25) and its mass on $|k-\ell|\le C$ tends to zero for any fixed $C$ by (21). Therefore the mixed term with $U_k$ tends to zero by Cauchy–Schwarz, first on that fixed range and then on the complement using (29). All terms containing $V_k$ vanish by Cauchy–Schwarz as well. This proves (28).

One can also check the disk control. Take $P_m=c^d$ in the coefficient construction. Then $D=1$ and all $B_k$ vanish. Its limiting normalized area is one and its transition term is zero. In the actual recurrence the coefficient $1/36$ uses the quadratic tip (8) and its derivative estimates. The reversal of the sign in (26) additionally uses the first correction to $P_m(\Psi)$ in (20).

### Comparison with the direct area integral

The clipped integral suggested by [DerivativeList (12a)](DerivativeList.md) at unit radius has limit
$$
     \lim_m\int_{\mathbb C}\big(1-|P_m'/d+g'|^2\big)_+\,dm
                       =\int_M(1-|g'|^2)_+\,dm .                     \tag{31}
$$
Indeed $\int_M |P_m'|^2\,dm\le4d$ by degree and $|P_m|\le2$ on $M$. Use the Lipschitz property of $(1-|z|^2)_+$ there. For each fixed exterior point $|P_m'|/d\to\infty$ by differentiating the expansion before (10) and using Cauchy's estimate. The roots of $P_m'$ have modulus at most two by Gauss–Lucas, so outside a fixed large disk the lower bound $(|c|-2)^\ell$ eventually dominates $1+|g'|$. This gives dominated convergence.

Subtracting (31) from (28) gives
$$
           \frac{e^\tau}{36}-\int_M(|g'|^2-1)_+\,dm .
$$
For $g(c)=\lambda c$ with $|\lambda|>1$, (31) vanishes and the second term of this difference is $(1-\lambda^2)a$. Thus the tip correction alone does not convert the signed sum into a clipped integral. For $|g'|\le1$ on $M$, removing the correction gives the same bulk moment in both expressions. Neither comparison supplies a second independent evaluation of $a$.

## 6. Finite checks

The [rational check](check_inverse_mean.py) computes $D$ directly from the polynomial recurrence. Independently it obtains $S,T$ by Laurent inversion using $P_{m+2}^{1/(4d)}$ at infinity. Its first omitted relative power in $\Phi$ is $8d-1$, beyond the range tested. The check compares (20) at every $1\le k\le4\ell$ and (30) for $g'=2$ and $g'=1-2c+3c^2$ at every $1\le k\le 3(\ell-\deg g')-2$. These equalities and the two exact zeros pass for $d=8,16,32,64$. The test uses python-flint and exact formal power series with rational coefficients. It checks the finite identities only. The limiting estimates above are informal.
