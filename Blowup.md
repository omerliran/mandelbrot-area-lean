# A fourth-order rescaling at every first landing on the parabolic pole

Informal mathematics. Use $dm=dA/\pi$ and $a=m(M)$. We use the charts of [Root motion](RootMotion.md) and the rational model of [Rational slices](RationalSlices.md). All the limits below permit approach in a fixed Stolz angle. The question is what information disappears in the first, parabolic limit when a component collapses to a single point. In the windows below the answer includes the full polynomial area.

Fix a root of unity $\omega$ of order $q\ge2$ and an integer $1\le j<q$. For $G_T(y)=y+1/y+T$, choose $T_0$ so that $G_{T_0}^k(-1)=0$ for the first time at $k\ge1$. Put
$$
 N=kq+j,\qquad d=|1-\omega^j|^2,\qquad
 D=(G_{T_0}^{k-1})'(T_0-2),\qquad
 L=\left.\frac{d}{dT}G_T^k(-1)\right|_{T=T_0}.
$$
The prime in $D$ is the dynamical derivative. In particular $D=L=1$ for $k=1$. We prove below that $T_0DL\ne0$.

For $\lambda=\omega(1-h)$ with $h\to0$, $\Re h\ge\gamma |h|$, $0<\gamma\le1$, take the parameter
$$
        \tau=-qh/T,\qquad \nu=(1-\tau^2)/\lambda,\qquad
        b=\frac{q^2}{1/(\omega\nu-1)-(1-h)/h}
          =\frac{T^2-q^2h}{1-h}.                                      \tag{1}
$$
The second expression for $b$ extends over any removable singularities in the first. It is the coordinate in (1) of Root motion on the selected labels.

There is an analytic center germ $b_*(h)$ with $b_*(0)=T_0^2$ such that a critical point has exact period $N$ there for small nonzero $h$. Use
$$
            \beta=-\frac{2q^4}{T_0^3 D L d^2},\qquad
                   b=b_*(h)+\beta h^4 c.                                \tag{2}
$$
In this window let $I_h(c)$ indicate a second attracting cycle, of any period, for the map having fixed multipliers $\lambda,\nu$ in (1). Let $J_h(c)$ indicate that the two critical orbits do not both tend to the marked attracting fixed point. Then
$$
                I_h,\ J_h\ \longrightarrow\ \mathbf1_M
                                 \quad\text{in }L^1_{\rm loc}(dm).     \tag{3}
$$
In particular, for fixed $R>2$, let $E_h$ be the region in $|b-b_*(h)|<R|\beta h^4|$ where there is a second attracting cycle. Then
$$
        \boxed{\displaystyle
        \lim_{h\to0}|h|^{-8}m(E_h)
            =\frac{4q^8}{|T_0|^6|DL|^2 d^4}\,a .}                       \tag{4}
$$
The result is local. It gives neither a bound of order $|h|^8$ for a fixed neighborhood of $T_0^2$ nor a closed evaluation of $a$. Equation (3) uses [polynomial exceptional nullity](swarm/exceptional/ZeroExceptional.lean). It requires no null-set result for parabolic parameters.

## 1. Simplicity of the first landing

Write $g=G_{T_0}$ and $x_i=g^i(-1)$, $1\le i\le k$. We have $\Re T_0>0$, since otherwise the left half-plane is invariant and $-1$ stays strictly inside it. The points $x_i$ are distinct, with $x_k=0$, and avoid both critical points. A return to $-1$ would make the orbit periodic, while $+1$ escapes in the open right half-plane. Thus $D\ne0$. Define $a_1=1$, $a_{i+1}=a_i/g'(x_i)$ for $i<k$. By differentiation $L=D\sum a_i$.

Suppose $L=0$. Then the quadratic differential
$$
                     Q=\sum_i \frac{a_i}{z-x_i}\,dz^2
$$
has at most a double pole at infinity. Push it forward by summing pullbacks over the two local inverse branches of $g$. In $g_*Q-Q$ all finite poles cancel except possibly simple poles at the two critical values. Indeed the indicated recurrence cancels the poles at $x_2,\ldots,x_k$, and a simple branch point over a regular point of $Q$ gives at most a simple pole. At infinity the density of the difference is $O(z^{-3})$. The inverse branch there is $z-T_0+O(1/z)$ and the branch near zero contributes $O(z^{-3})$ even with the simple pole at zero. A rational density with at most two simple poles and this decay is zero, so $g_*Q=Q$.

The nonnegative defect $g_*|Q|-|g_*Q|$ integrates on a large disk $\mathbb D_R$ to
$$
              \int_{g^{-1}\mathbb D_R}|Q|-\int_{\mathbb D_R}|Q|
                   =O(1/R).
$$
In fact the symmetric difference is in an annulus of bounded width around $|z|=R$ and a disk of radius $O(1/R)$ about zero. The defect therefore vanishes. Equality in the triangle inequality implies that $Q/g^*Q$ is nonnegative real almost everywhere. It is constant by meromorphy, and pushing forward gives $g^*Q=2Q$. This contradicts the leading pullback ratio one at infinity. Hence $L\ne0$.

## 2. The critical return through a jump

Use $x$ for the dynamic coordinate with marked point zero and put
$$
 F(x)=\lambda x\frac{1-x}{1-x+\tau^2x},\qquad
 Y=\frac{x-1}{\tau},\qquad
 f(Y)=\frac1\tau\left(\lambda(1+\tau Y)\frac{Y}{Y-\tau-\tau^2Y}-1\right).
$$
The critical points in the $Y$ coordinate are $C=-1/(1+\tau)$ and $C_+=1/(1-\tau)$. For $Y$ finite and nonzero, $f^q(Y)$ extends holomorphically to $h=0$ with value $G_T(Y)$. Indeed the first image in $x$ is $\lambda(1+\tau(Y+1/Y)+O(\tau^2))$ and the next $q-1$ steps preserve the expansion up to multiplication by $\lambda$ and an $O(\tau^2)$ error. Now $(\lambda^q-1)/\tau=T+O(h)$.

Let $\mathcal R=f^{kq}$. The first-landing condition implies that $\mathcal R$ extends analytically near $(h,T,Y)=(0,T_0,-1)$. At the limit its value is zero, its $T$ derivative is $L$, and $\mathcal R_{YY}/2=-D$ since $G_T''(-1)/2=-1$. Also $\mathcal R_Y(C)=0$ identically.

For the remaining $j$ steps take $Y=\tau Z'$, and set
$$
              J(Z')=F^j(1+\tau^2 Z'),\qquad
                       z_*=(1-\omega^j)^{-1}.
$$
The first step gives $\lambda(1+\tau^2 Z') Z'/(Z'-1-\tau^2 Z')$. At $h=0$, $Z'=z_*$ the subsequent inputs through time $j-1$ are the roots $\omega^{l-j}$, $1\le l<j$, away from 1. Thus $J$ extends analytically near this point with limiting function $\omega^j Z'/(Z'-1)$. At $z_*$ its value is 1 and its derivative is $d$. The equation $J(Z')=1+\tau C$ has a unique local analytic solution $Z'(h,T)$ with limit $z_*$. Put $P=\tau Z'(h,T)$. In particular
$$
                  f^j(P)=C,\qquad
               (f^j)'(P)=\frac{d+O(h)}{\tau^2},
$$
and $(f^j)''=O(|\tau|^{-3})$ on $|Y-P|\le c_1|\tau|$ for some $c_1>0$.

The equation $\mathcal R(C)=P$ now has a unique analytic solution $T=T_*(h)$ by §1, defining $b_*$ by (1). The critical period is exactly $N$. The intermediate regular returns have limiting $Y=x_i$ distinct from $-1$. At time $kq$ the limit is zero. Every intermediate phase between regular returns and along the jump has limiting $x$ a root different from 1.

Write $A=-D$, $\tau_0=-qh/T_0$, and take $b$ as in (2) using the branch $T$ near $T_0$. Then
$$
       T-T_*(h)=\frac{\tau_0^4 c}{A L d^2}+O(h^5),\qquad
                  Y=C+\frac{\tau_0^2}{A d}Z .
$$
Uniformly on bounded $c$ disks and for $|Z|\le c_0 |h|^{-3/2}$ with a sufficiently small fixed $c_0>0$,
$$
 \begin{aligned}
 \mathcal R(Y)-P
     &=\frac{\tau_0^4}{A d^2}(Z^2+c)
             +O\big(|h|^5(1+|Z|^2)+|h|^6 |Z|^3\big),\\
 \mathcal T_{h,c}(Z)
     &:=\frac{A d}{\tau_0^2}(f^N(Y)-C)\\
     &=Z^2+c+
       O\big((1+|Z|^2)(|h|+|h|^2|Z|+|h|^3 |Z|^2)\big).
 \end{aligned}                                                         \tag{5}
$$
The first estimate is Taylor expansion at the moving critical point. Its error estimate holds as long as $|h|^2|Z|$ is sufficiently small. In the stated range for the second estimate the first difference stays in $|Y-P|\le c_1|\tau|$ as a displacement from $P$. Use the derivative bounds for $f^j$ and $\tau=\tau_0(1+O(h))$. For bounded $(Z,c)$ the return extends analytically across $h=0$.

For a polynomial component $V$ of period $p$ the attracting cycle persists locally in these coordinates and gives a second attracting cycle of exact period $Np$ in the full map, by the same separation of intermediate phases. By nonvanishing of the polynomial multiplier derivative, solving for its prescribed multiplier $w$ gives
$$
                    b=b_*(h)+\beta h^4(g_V(w)+O(h))
$$
locally uniformly in the multiplier disk. The labels agree on overlapping neighborhoods by uniqueness. Distinct polynomial components give distinct labels, by disjointness at $h=0$ in the rescaled parameter. In particular $I_h$ tends to 1 on every polynomial attracting component.

## 3. Escape after crossing the rescaling region

For the positive critical point every fixed number of $q$-returns converges to the corresponding orbit of $+1$ under $G_{T_0}$. This orbit satisfies $G_{T_0}^m(1)/m\to T_0$ since the real part increases by at least $\Re T_0$ at each step. Thus for arbitrarily large fixed $B>0$, choosing $m$ sufficiently large puts the actual $x$-orbit in $|x|<1-B|h|$ after $mq$ steps for all sufficiently small $h$. Here $\tau=-qh/T_0+O(h^2)$ and $\Re h\ge\gamma |h|$. For $B$ large this disk contracts to zero by the formula for $F$, since $|\tau^2 x/(1-x)|\le C|h|/B$ and $|\lambda|\le1-\gamma|h|/2$. This argument is uniform on bounded $c$ disks.

We use an elementary escape criterion for the other critical point. Suppose an orbit position is
$$
      x=\omega^s(1+\xi),\quad |\xi|=o(1),\quad
      |h|=o(|\xi|),\qquad
      |\Im(\xi\bar h)|\ge\epsilon|\xi||h|                              \tag{6}
$$
for some fixed $\epsilon>0$. Then the orbit goes to zero. Compare with $x_l=\lambda^l x$ up to $l_0=\lceil 8|\xi|/(\gamma |h|)\rceil$. Uniformly through this time
$$
              x_l=\omega^{s+l}(1+\xi-lh+O_\gamma(|\xi|^2)).
$$
When the phase is one, projection perpendicular to $h$ bounds $|x_l-1|$ below by $\epsilon|\xi|/2$. For other phases it is bounded below by a fixed positive constant. While the error is smaller than $\epsilon|\xi|/4$, each step costs $O_\epsilon(|h|^2/|\xi|)$ by the formula for $F$. The total is $O_{\epsilon,\gamma}(|h|)=o(|\xi|)$, closing the induction. At time $l_0$ the modulus is below $1-2|\xi|$, so the contracting disk applies.

## 4. Exterior parameters and the full area

Fix a compact subset of $\mathbb C\setminus M$. For $P_n(c)=f_c^n(0)$, $f_c(z)=z^2+c$, use local escape coordinates $g+i\theta$ satisfying
$$
              P_n(c)=\exp(2^n(g+i\theta))(1+o(1)),\qquad g>0 .
$$
For example after a uniform escape depth $n_*$ take a branch of $2^{-n_*}\log P_{n_*}$ and add the convergent series of $2^{-l-1}\log(1+c/P_l^2)$ for $l\ge n_*$. The tail multiplied by $2^n$ tends to zero by uniform escape. The real part is harmonic and nonconstant on the connected exterior, by growth at infinity. Remove neighborhoods of its isolated critical points with arbitrarily small area, and use finitely many relatively compact coordinate patches with bounded Jacobian and inverse Jacobian for the remainder.

Put $M_h=\log(1/|h|)$ and take $n$ least with $e=2^ng/M_h\ge3/2$. Thus $e<3$, $2^n\asymp M_h$ uniformly and there are only a bounded number of possible $n$ for each $h$. Fix $0<\epsilon<1/10$. Discard points where $e$ is within $\epsilon$ of $3/2,2$ or $3$. Also discard those where either of
$$
        \frac{\tau_0^3\bar h}{A d}\exp(i2^n\theta),\qquad
        \frac{A d^2\bar h}{\tau_0^3}\exp(-i2^{n+1}\theta)
$$
has imaginary part of magnitude less than $2\epsilon$ times its modulus. The discarded area is $O(\epsilon)$ on each fixed patch uniformly in small $h$. Indeed the bad $g$ intervals have length $O(\epsilon)$, as do the bad portions of the bounded angular intervals by periodicity.

Write $Z_n=\mathcal T_{h,c}^n(0)$. Uniformly on the remaining patches
$$
         Z_n=P_n(c)(1+o(1))
              =|h|^{-e}\exp(i2^n\theta)(1+o(1)).                      \tag{7}
$$
Choose $n_*$ so that $|P_l|$ is large and $|P_{l+1}|\ge|P_l|^2/2$ from then on. At this fixed depth the absolute error is $O(|h|)$ by (5). Through $n-1$ the exact polynomial positions satisfy $|P_l|\lesssim |h|^{-3/2+\epsilon/2}$ by $e\le3-\epsilon$. As long as relative errors are at most $1/2$, (5) bounds the next relative error by a constant times the current one plus $O(|h|^\epsilon)$. As $n=O(\log M_h)$, the accumulated bound is $o(1)$ and closes the induction.

For $2+\epsilon\le e\le3-\epsilon$ the $x$ position at time $Nn$ is $1+\xi$ with
$$
                           \xi=\frac{\tau_0^3}{A d}Z_n(1+o(1)).
$$
Indeed the bounded critical point term in $Y$ contributes $O(|h|)$ to $x-1$, negligible by (7). This is (6) by the first angular test.

For $3/2+\epsilon\le e\le2-\epsilon$, $Y=C+\tau_0^2 Z_n/(A d)$ tends to $-1$. By the first Taylor estimate in (5),
$$
               \mathcal R(Y)=\frac{\tau_0^4}{A d^2}Z_n^2(1+o(1)).
$$
Its modulus tends to zero and dominates $|h|$, so the $O(|h|)$ term $P$ has disappeared. One more step gives the $x$ position
$$
      \lambda\,\frac{1+\tau\mathcal R(Y)}{1-\tau/\mathcal R(Y)-\tau^2}
       =\omega(1+\xi),\qquad
                      \xi=\frac{A d^2}{\tau_0^3 Z_n^2}(1+o(1)).
$$
Here $|\xi|\asymp |h|^{2e-3}$, so (6) follows by the second angular test.

Both critical points therefore tend to zero off the discarded exterior sets. Let $h\to0$, then $\epsilon\to0$, then let the neighborhoods removed in constructing the coordinates have arbitrarily small area. This proves convergence of both indicators to zero in area on exterior compacta. By exhaustion and boundedness it holds on the exterior within any bounded disk. On $M$ use the persistence from §2, $I_h\le J_h\le1$ and polynomial exceptional nullity. This proves (3). The affine area factor in (2) gives (4).
