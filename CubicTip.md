# A closed moment law on the shifted roots at the negative tip

Informal proof, December 27. Let $a=|M|/\pi$, $dm=dA/\pi$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$. There is a cubic statistic of the roots with **the same relative weights** as the [inverted area](TipMass.md) but with an independently calculable normalization. The comparison is local. It does not determine $a$.

Set $\epsilon=2^{-n}$, $m=10n$, $D=2^m$, $\theta_i=(2i+1)\pi/D$, $x_i=2\cos\theta_i$. Order the roots $c_i$ of $P_m=-D^2$ by continuing $R^{1/D}e^{i\theta_i}$ from infinity as in [CyclicRoots](CyclicRoots.md). In all sums take only indices with
$$
      0<\theta_i<\pi,\qquad \epsilon^2<x_i+2<4\epsilon^2 .
$$
Write $Y(c)=\Im c/|c+2|^2$. Then
$$
        \boxed{\displaystyle
           \frac4D\sum_i\sin\theta_i\,Y(c_i)^3\ \longrightarrow\
                               \frac1{54}.}                          \tag{1}
$$
All the finite inputs are algebraic.

Here is the full law. Set $C=3\pi^2/8$. For each positive odd $q$ choose the unique integer $j$ with
$$
     1<d_q^2<4,\qquad d_q=\frac{\pi q}{2^{j+1}},\qquad
     u_q=\tfrac32 d_q^2=Cq^2\,4^{-j},\qquad l_q=\frac{4}{3\pi q}.
$$
Let $Z$ have density $4t^2/(\pi\sqrt{1-t^2})$ on $0<t<1$. For every continuous function $g$ of the two displayed arguments,
$$
 \boxed{\displaystyle
 \frac4D\sum_i\frac{\sin\theta_i\,Y(c_i)}{x_i+2}\,
   g\left(\frac{x_i+2}{\epsilon^2},\sqrt{x_i+2}\,Y(c_i)\right)
       \longrightarrow \sum_{q>0\ \mathrm{odd}}
                  \frac1{2Cq^2}\,\mathbb E[g(d_q^2,l_q Z)].}          \tag{2}
$$
The arguments stay in one compact set. The total mass is $1/6$. For the $p$th moment of the second variable, $p\ge0$, the answer is
$$
 \frac1{2C}\left(\frac4{3\pi}\right)^p
       (1-2^{-2-p})\zeta(2+p)\,
       \frac{2\Gamma((p+3)/2)}{\sqrt\pi\,\Gamma((p+4)/2)} .
$$
In particular $\mathbb E[Z^2]=3/4$, so the cubic statistic in (1) assigns $1/(4C^2 q^4)$ to each $q$.

In comparison, take $\frac32\epsilon^2<|c+2|<6\epsilon^2$ in $M$. By [TipMass (1)](TipMass.md), the limiting mass of $|c+2|^{-4}dm(c)$ at $u_q$ in the rescaled coordinate is $a/(C^2q^4)$. The ratio of the area weights to the cubic weights is $4a$. Also $l_q$ times the [limiting normalized threshold](TipThreshold.md) $\pi q/4$ is $1/3$.

## 1. The atom and the other third

Let $W(z)+W(z)^{-1}=z$ with $W(z)\sim z$ at infinity, $f(z)=\Psi(W(z))$ with $\Psi$ the exterior inverse of $M$ and $\Phi=\Psi^{-1}$, and $H(z)=-1/(f(z)+2)$. On the upper half-plane, $W,f,H$ have positive imaginary part by univalence and symmetry. The expansion $f(z)=z-1/2-7/(8z)+O(z^{-2})$ gives a measure of mass $7/8$ for $f-z+1/2$. We use the different positive measure $\sigma$ for $H$,
$$
                   H(z)=\int_{-2}^2\frac{d\sigma(x)}{x-z}.
$$
Indeed this is the upper half-plane Herglotz representation, with compact support since $H$ is analytic through the rest of the real line and real there. Its mass is one by the expansion at infinity. The [uniform tip estimate](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) gives $f(z)+2\sim\tfrac32(z+2)$ there, and also prevents $f(z)$ approaching $-2$ away from this endpoint. Thus
$$
 \sigma=\tfrac23\delta_{-2}+\sigma_*,\qquad
           d\sigma_*(x)=Y(f(x+i0))\,dx/\pi .                         \tag{3}
$$
In fact boundedness away from the endpoint gives absolute continuity there by Poisson inversion. The notation $f(x+i0)$ denotes the almost everywhere existing boundary value. Under $x=2\cos\theta$ it is the landing value $c(\theta)=\Psi(e^{i\theta})$ in the upper half.

An exact check from the orbit is
$$
      \int U_{D-1}(x/2)\,d\sigma_*(x)=-1/(3D),\qquad D=2^m,\quad m\ge1,
$$
where $U$ are Chebyshev polynomials of the second kind. Before subtraction, this integral is $[w^{-D}](\Psi(w)+2)^{-1}=P_m'(-2)/D$ by the Faber generating identity in [Balance §1](Balance.md#1-a-basis-that-preserves-the-variable-entry). Now $P_m'(-2)=-(2D^2+1)/3$ by induction, and $U_{D-1}(-1)=-D$.

## 2. Accounting for all scales

The following is vague convergence on $0<t<\infty$, now summing over **all** $j\in\mathbb Z$:
$$
 \epsilon^{-2}\,\sigma_*\{x:(x+2)/\epsilon^2\in\cdot\}
           \ \longrightarrow\
     \sum_{\substack{q>0\ \mathrm{odd}\\ j\in\mathbb Z}}
                    \frac{4^{-j}}3\,\delta_{\pi^2 q^2 4^{-j-1}} .    \tag{4}
$$
For $L>0$ small take $v>0$ with $2\cosh v-2=L$, and $h=-2-f(-2-L)$. By the real recursion of [Extremum §2](Extremum.md#2-a-derivative-estimate-including-the-periodic-term),
$$
 \begin{aligned}
  H(-2-L)-\frac{2}{3L}
     &=\frac{1/3-A(v)+h E(v,h)}{L},\\
  A(v)&=\frac{\sinh v}{v}\left(\frac13+v^2 V(v)\right),\\
  V(v)&=\sum_{k\ge1}\left(\frac{1}{2^k v\sinh(2^k v)}
                                     -\frac{1}{(2^k v)^2}\right).
 \end{aligned}                                                       \tag{5}
$$
Here $E$ is continuous at the origin by the contraction recursion. Since $h/L\to3/2$, $V(v)=O(1+|\log v|)$ and $v V'(v)=O(1)$, the first line equals $-V(\sqrt L)$ plus a constant and $o(1)$.

Use the cosecant partial fractions
$$
     \frac1{t^2}-\frac1{t\sinh t}
             =2\sum_{l\ge1}\frac{(-1)^{l+1}}{t^2+\pi^2 l^2}.
$$
At fixed $L>0$ the double series is absolutely summable, since summing absolute values in $l$ costs $O((2^k\sqrt L)^{-1})$. Put $l=2^b q$ with $q$ odd, and $p=k-b$. For $p\ge1$ the coefficient of $1/(L+\pi^2 q^2 4^{-p})$ is
$$
                    2\cdot4^{-p}\left(1-\sum_{b\ge1}4^{-b}\right)
                       =\tfrac43\,4^{-p}.
$$
For $p\le0$ it is $-2/3$, giving a part continuous at zero. Hence with a real constant $c_*$,
$$
     \int\frac{d\sigma_*(x)}{L+x+2}
       = c_*+\sum_{\substack{q>0\ \mathrm{odd}\\ j\ge0}}
           \frac{4^{-j}/3}{L+\pi^2 q^2 4^{-j-1}}+o(1).              \tag{6}
$$

Take the difference of (6) at $L=\epsilon^2 b$ and $L=2\epsilon^2$ and divide by $2-b$, with $b>0$, $b\ne2$. This tests the left side of (4) against $1/((b+t)(2+t))$. On the right, the rescaled indices start at $j=-n$. The infinite sum with this kernel converges, since each shell $s\le t<4s$ has mass $O(s)$ by summing $1/q^2$. This proves convergence of all these tests. For precision, multiply the measures by $1/((1+t)(2+t))$ on the compactification $[0,\infty]$. Their masses converge by $b=1$, and integrals of $(1+t)/(b+t)$ determine every weak limit. Indeed these functions and constants generate the powers of $1/(1+t)$ by differentiation near $b=1$. Polynomials in $1/(1+t)$ are dense. This proves (4) and in particular accounts for all mass on the chosen shell.

## 3. The conditional distribution at one atom

Use $x=2\cos\theta$, $0<\theta<\pi$ and let $\mu$ be harmonic probability from infinity, the pushforward of all angles with measure $d\theta/(2\pi)$. For the upper angles one has
$$
 \frac{d\sigma_*(x)}{x+2}=
          \frac{4\sin\theta}{x+2}\,Y(c(\theta))\,\frac{d\theta}{2\pi}
$$
in the sense of measures with positive orientation. By [TipMass (9)](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches), for $x$ on the shell,
$$
       c(\theta)+2=\tfrac32(x+2)+O(\epsilon^3),\qquad
                  |\Im c(\theta)|\le C_0\epsilon^3.                  \tag{7}
$$
In particular $\sqrt{x+2}\,Y(c(\theta))$ stays bounded. The converse localization also holds. If $c(\theta)+2=\epsilon^2(u_q+o(1))$ then $(x+2)/\epsilon^2\to d_q^2$ and $\sin\theta/\epsilon\to d_q$. These follow from the same estimate and its converse at the tip.

Fix one $(q,j)$ on the shell and abbreviate $d=d_q$, $u=u_q$, $\lambda=u\,2^{-j}$. Take the real center $b_n$ of period $p=n+j+1$ at $b_n+2\sim\epsilon^2 u$ from [TipMass §3](TipMass.md#3-the-centers-that-carry-the-mass). For the escape rate $G$,
$$
     \epsilon^{-2}G(b_n+\epsilon^3 v)
              \ \longrightarrow\
      \frac1{3d}|\Im\sqrt{v^2+\lambda^2}|                              \tag{8}
$$
locally uniformly. To check constants, [TipThreshold (7)](TipThreshold.md#2-uniform-upper-bound-at-every-intermediate-scale) gives $f_{b_n+\epsilon^3v}^p(0)=\epsilon(A v+o(1))$ with $A^2=2\cdot4^j/(3u)$. Here $f_c(z)=z^2+c$ in the iterate only. Use (4) there and the factor $2^{1-p}$ to pass from the dynamical Green function at that iterate to $G$. This gives the prefactor $2^{-j-1}|A|=1/(3d)$ and $d/|A|=\lambda$.

Applying $\Delta/(2\pi)$ in $v$ gives vague convergence of $\epsilon^{-2}\mu(b_n+\epsilon^3\,\cdot)$ to the Laplacian measure of the right side with the same normalization. In the upper half-plane its only part is the open segment $v=iy$ with $0<y<\lambda$, of density
$$
                         \frac{y\,dy}{3\pi d\sqrt{\lambda^2-y^2}}.
$$
Indeed the real part of the square root is nonzero there and the transverse derivative of its imaginary part has absolute value $y/\sqrt{\lambda^2-y^2}$. The square-root tip gives no atom by local continuity of the potential.

On this scale $\epsilon Y\to y/u^2$, so the second argument of $g$ tends to $d\,y/u^2=l_q(y/\lambda)$, where $d$ denotes the number $d_q$. The weighted contribution from the segment is therefore
$$
   \frac4{3\pi d^2u^2}
        \int_0^\lambda g(d^2,d\,y/u^2)
                 \frac{y^2\,dy}{\sqrt{\lambda^2-y^2}}
       =\frac1{2Cq^2}\mathbb E[g(d^2,l_q Z)] .                       \tag{9}
$$
For $g=1$ this is exactly $(4^{-j}/3)/d^2$ from (4). Take finite collections of centers and compactly supported cutoffs inside their rescaled upper half-planes, supported away from the real line. Their original supports are eventually disjoint as the $u_q$ are distinct. Vague convergence and exhaustion give the lower bound for every nonnegative continuous test. The constant test already converges by (4), so applying the lower bound to a constant minus the test proves equality. Real landings contribute zero weight. This proves (2) for the continuous angular integral.

## 4. Passing to the actual finite lists

Let $h=(\log R)/D$ with $R=D^2$. On the angular cell of length $2\pi/D$ centered at $\theta_i$ use the constant value $c_i$ and denote that step function by $c_D$. Then
$$
         \|c_D-c(\cdot)\|_{L^2(d\theta)}=O(\sqrt h).
$$
Indeed $\log(\Phi(c_i)/(e^{h+i\theta_i}))=O(1/(D R^2))$ by the recurrence as in [RootChords](RootChords.md#lower-estimates). Changing the input of $\Psi$ by this logarithmic error costs $O(1/(hD R^2))$ by Cauchy's inequality. The radial change from the boundary to height $h$ costs $O(\sqrt h)$ in $L^2$ by $\sum n b_n^2<\infty$ and $(1-e^{-hn})^2\le hn$. The angular derivative at this height has $L^2$ norm $O(1/\sqrt h)$ by the same weighted square sum, so replacing by midpoint values costs $O(1/(D\sqrt h))$.

For cells meeting the shell, the uniform expansion in (7) applies to $c_i$ too, with $x_i$ in place of $x$ and $h\ll\epsilon^2$. Both $|c_i+2|$ and $|c(\theta)+2|$ are bounded below by $c_0\epsilon^2$. Hence
$$
               |Y(c_D)-Y(c(\theta))|
                         \le C_1\epsilon^{-4}|c_D-c(\theta)|.
$$
The tests with $g=1$ differ on the common part by at most $C_2\epsilon^{-9/2}\sqrt h+O(1/(D\epsilon^2))$ after integration. For the first term use the factor $O(1/\epsilon)$ multiplying $Y$ and the angular length $O(\epsilon)$. For the second use the derivative bound $O(1/\epsilon^2)$ on $\sin\theta/(x+2)$ and $Y=O(1/\epsilon)$. The cells at the two endpoints cost another $O(1/(D\epsilon^2))$. All these errors vanish for $m=10n$.

For Lipschitz $g$ the first argument changes by $O(1/(D\epsilon))$, the second by $O(1/(D\epsilon)+\epsilon^{-3}|c_D-c(\theta)|)$. The full angular weight is $O(\epsilon^{-2})$ so the same estimates suffice. Uniform approximation on a compact rectangle and the mass bound now give (2). The beta integral gives the displayed moments. This computation does not use an area evaluation to normalize the angular statistic.

[Exact symbolic checks](check_cubic_tip.py) cover the slit constants, the beta and zeta normalizations and the dyadic moment subtraction through degree 4096.
