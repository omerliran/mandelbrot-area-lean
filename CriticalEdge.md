# The critical time of the real support

Informal argument, 1 January 2027. In [ChordalHeat](ChordalHeat.md) the normalized area $a$ is minus twice the initial derivative of a rescaled entropy. Use the **unscaled** time $t$ and the notation there,
$$
 \begin{gathered}
   F(z)=\Psi(W(z))=z-1/2-G(z),\qquad W(z)+1/W(z)=z,\quad |W(z)|>1,\\
   G(z)=\int_{-2}^2\frac{\rho(x)}{z-x}\,dx,\quad
   Q(z)=\int_{-2}^2\frac{\rho(x)}{|z-x|^2}\,dx,\quad H_t(z)=z+tG(z),\\
   \omega_t=(H_t|_{D_t})^{-1},\quad D_t=\{z\in\mathbb H:tQ(z)<1\},\qquad
   \rho_t(x)=-\frac1\pi\Im G(\omega_t(x+i0)).
 \end{gathered}
$$
Here $\Psi$ is the inverse exterior parameter coordinate. We extend $Q$ to the real axis by its integral, allowing infinity.

For all $t>0$ the support is one interval. The left edge $l(t)$ satisfies
$$
 \boxed{\displaystyle
   l(t)=\begin{cases}
           -2-t/2,&0<t\le2,\\
           H_t(u_t),\quad u_t<-2,\quad Q(u_t)=1/t,&t>2.
         \end{cases}}                                                 \tag{1}
$$
At $\delta\downarrow0$,
$$
                 l(2+\delta)=-3-\frac{\delta}2+
                \left(\frac{\log4}{12}+o(1)\right)
                         \frac{\delta^2}{\log(1/\delta)} .            \tag{2}
$$
We also find the density at the transition and test whether a finite amount of edge data fixes the area.

## 1. Expansion along the real orbit

For the parameter Green function $G_M$ we claim that for each $c_0\in(-2,1/4]$ there are $C,\eta>0$ with
$$
               G_M(c_0+\delta)\le C|\delta|^{1+\eta}
                         \quad\text{for small complex }\delta.        \tag{3}
$$
The estimate is uniform on compact subintervals. Write $x_j=f_{c_0}^j(0)$, $f_c(z)=z^2+c$. For $-2<c_0<0$ put $\beta=(1+\sqrt{1-4c_0})/2$. The interval $[c_0,|c_0|]$ is invariant and lies inside $(-\beta,\beta)$ since $|c_0|=\beta(\beta-1)<\beta$. The derivative in the length element $|dx|/\sqrt{\beta^2-x^2}$ has square
$$
       \frac{4x^2(\beta^2-x^2)}{\beta^2-f_{c_0}(x)^2}
          =\frac{4x^2}{x^2+2\beta-\beta^2}\le2\beta<4.
$$
For $0\le c_0\le1/4$ the orbit stays in $[0,1/2]$, where the ordinary derivative has absolute value at most one. Thus for some $\lambda\in(1,2)$ there are positive weights $b_j$ bounded above and away from zero with $|2x_j|b_{j+1}\le\lambda b_j$. Take the metric weights above in the first case and one in the second.

Set $e_j=b_j|f_{c_0+\delta}^j(0)-x_j|$. The quadratic recurrence gives $e_{j+1}\le\lambda e_j+C(e_j^2+|\delta|)$. Choose $\lambda<\Lambda<2$ and absorb the quadratic error in $\Lambda e_j$ for small $e_j$. Starting at zero, a geometric sum keeps the orbit bounded up to $j=\lfloor\log_\Lambda(b/|\delta|)\rfloor$ for sufficiently small fixed $b>0$. The escape rates there are uniformly bounded, so $G_M(c_0+\delta)\le C'2^{-j}$. This gives (3) with $1+\eta=\log2/\log\Lambda$.

## 2. Only one finite endpoint value

We have
$$
                  Q(-2)=1/2,\qquad Q(x)=\infty\quad(-2<x\le2).
                                                                        \tag{4}
$$
Indeed, finite $Q(x)$ gives by dominated convergence
$$
          F(x+iy)=c_0+i(1+Q(x))y+o(y),\qquad c_0\in\mathbb R .
$$
For $-2\le x\le2$, $G_M(F(x+iy))=\log|W(x+iy)|$ tends to zero. Hence $c_0\in M\cap\mathbb R=[-2,1/4]$. The right side is comparable to $y$ for interior $x$ and to $\sqrt y$ at the endpoints by the quadratic equation for $W$. This excludes $c_0>-2$ by (3).

The [external angle estimate at the tip](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) shows that exterior $c\to-2$ implies $\Phi(c)\to-1$, where $\Phi=\Psi^{-1}$. Thus $c_0=-2$ requires $x=-2$. Conversely
$$
   \Psi(-e^Z)=-2-\tfrac32 Z^2+O(|Z|^3),\qquad
      -2\cosh Z=-2-Z^2+O(|Z|^4)
$$
give $F(-2+iy)=-2+\tfrac32 i y+o(y)$. Since $\Im F(z)=\Im z\,(1+Q(z))$, monotone convergence gives (4).

For $t>0$ set $v_t(x)=0$ if $Q(x)\le1/t$. Otherwise take the unique $v_t(x)>0$ with $Q(x+i v_t(x))=1/t$. This graph is continuous by strict decrease in height, including where $v_t=0$ by comparison at every positive height. Its epigraph $D_t$ has Jordan boundary on the sphere. By the boundary extension theorem for Jordan domains the map $H_t$ takes the graph in increasing order homeomorphically onto the real axis. At height zero the boundary value agrees with the vertical value by finite $Q$. Using $G(\omega_t(z))=(z-\omega_t(z))/t$ gives the continuous density
$$
           \rho_t\big(H_t(x+i v_t(x))\big)=\frac{v_t(x)}{\pi t}.
                                                                        \tag{5}
$$
On $x>2$, $Q$ decreases from infinity to zero, and on $x<-2$ it increases from zero to $1/2$. Together with (4) this proves positivity on one open interval, and (1) since $G(-2)=-1/2$. For $t>2$ the left endpoint comes from the unique maximum of $H_t$ on $(-\infty,-2]$. Indeed $H_t'=1-tQ$ there and $Q'(u_t)>0$.

## 3. The logarithm at the transition

In every closed sector avoiding the positive real ray, as $z\to0$,
$$
        F(-2+z)=-2+\tfrac32 z+\kappa z^2\log\frac1{-z}+O(|z|^2),
        \qquad \kappa=\frac3{8\log4}.                                \tag{6}
$$
Here the logarithm is real for $z<0$. To see this put $A(s)=-1/(F(-2-s)+2)-2/(3s)$. By [CubicTip (3), (5)](CubicTip.md#2-accounting-for-all-scales),
$$
       A(s)=\int_{[0,4]}\frac{d\sigma_*(x)}{x+s},\qquad
       A(h)=\frac1{6\log4}\log(1/h)+O(1)\quad(h\downarrow0)
$$
where the coordinate of the finite positive measure is translated by two. In detail the singular part for positive $h$ is
$$
      \sum_{k\ge1}\left(\frac1{r_k^2}-\frac1{r_k\sinh r_k}\right),
                           \qquad r_k=2^k\sqrt h .
$$
For $r_k\le1$ each term is $1/6+O(r_k^2)$, and the tail past one is bounded geometrically. For complex $s$ with $|s|=h$ in a closed sector avoiding the negative ray,
$$
       |A(s)-A(h)|\le C\int\frac{h}{(x+h)^2}\,d\sigma_*(x)
                       \le 2C(A(h)-A(2h))=O(1).
$$
Thus the logarithm also holds there with a bounded remainder. Invert $2/(3s)+A(s)$ and substitute $s=-z$ to get (6). This proof also permits differentiating the remainder by Cauchy estimates in smaller sectors.

Differentiate on the negative real axis to obtain
$$
         Q(-2-h)=\tfrac12-2\kappa h\log(1/h)+O(h).
$$
For $t=2+\delta$ let $\ell=\log(1/\delta)$ and $h=-2-u_t$. Since $Q(u_t)=1/t$, we have
$$
        h\sim\frac{\delta}{8\kappa\ell}.
$$
Using (6) once more gives
$$
     l(t)+2+t/2=(\delta/2) h-t\kappa h^2\log(1/h)+O(h^2)
                    \sim\frac{\delta^2}{32\kappa\ell},
$$
which proves (2).

## 4. Density on both sides of the transition

At the critical time the density satisfies
$$
       \boxed{\displaystyle
       \rho_2(-3+x)\sim\frac1{2\pi\sqrt{\kappa}}
                             \sqrt{\frac{x}{\log(1/x)}}}
                          \qquad (x\downarrow0).                   \tag{7}
$$
Indeed $H_2(-2+z)+3=-2\kappa z^2\log(1/(-z))+O(|z|^2)$. Take $z=\sqrt{x/\log(1/x)}\,\xi$ and divide by $x$. This tends to $-\kappa\xi^2$ locally uniformly in the upper half-plane. The equation with right side one has a simple solution at $i/\sqrt\kappa$. Rouché's theorem on a small circle there produces a solution with $\Im z>0$ to $H_2(-2+z)=-3+x$. Since the target is real, the solution is on the graph of §2. Apply (5).

More generally, let $t=2+\sigma\delta$, $\sigma\in\{-1,1\}$ and $\ell=\log(1/\delta)$. Then
$$
  \frac{\ell}{\delta^2}
  \left(H_t(-2+(\delta/\ell)\xi)+2+t/2\right)
          \longrightarrow -\sigma\xi/2-2\kappa\xi^2 .               \tag{8}
$$
The convergence is locally uniform in $\mathbb H$. It gives the following profile, locally uniformly for **all real** $s$, with $r_+=\max(r,0)$:
$$
 \boxed{\displaystyle \frac\ell\delta\,
   \rho_t\!\left(-2-t/2+\delta^2 s/\ell\right)
       \longrightarrow
          \frac{\sqrt{(8\kappa s-1/4)_+}}{8\pi\kappa}.}              \tag{9}
$$
Above $s_*=1/(32\kappa)$ the equation in (8) with right side $s$ has a simple root in $\mathbb H$ of imaginary part $\sqrt{8\kappa s-1/4}/(4\kappa)$. The proof of (7) applies, including along any sequence tending to such an $s$.

Here are details for the zero part of (9). On a compact $s$ interval write
$$
      z=\omega_t(-2-t/2+\delta^2s/\ell)+2,\qquad \xi=\ell z/\delta .
$$
The real part of $\xi$ is bounded. Indeed enclose the interval by one fixed negative value and one fixed value above $s_*$. At the negative value the limit quadratic has a negative real solution with positive derivative. The expansion is holomorphic near that solution, so a nearby real solution exists and is on the left increasing branch. At the upper value we have just proved the bound. Use the ordered graph in §2 between the two values.

Also $z\to0$ uniformly here. To see it, the graph heights are bounded by $\sqrt{t M_0}$. Any subsequential positive limiting height at abscissa $-2$ would give $Q(-2+i v)=1/2$ with $v>0$ by continuity, contrary to (4) and strict decrease.
If $|\xi|\to\infty$ along a subsequence, its imaginary part must dominate the bounded real part. Thus (6) applies and $|z|\log(1/|z|)/\delta\to\infty$, by comparison with $|z|=A\delta/\ell$ for each fixed $A$ and monotonicity near zero. The quadratic logarithmic term in $H_t$ would dominate the linear term and be much larger than $\delta^2/\ell$, impossible. This bounds $\xi$. A subsequential limit with positive imaginary part would satisfy (8) at the limiting $s$, impossible for $s\le s_*$. Equation (5) proves (9). At $t<2$ the actual support starts at $s=0$ in these coordinates. There is positive density on $0<s<s_*$ for small $\delta$ even though the displayed scaling limit vanishes there.

## 5. A test with unchanged edge data

The trajectory at $t>2$ determines the full exterior map if known on any open time interval. Indeed
$$
               l'(t)=G(u_t),\qquad u_t=l(t)-t l'(t)                 \tag{10}
$$
by stationarity. Also $u_t'=-1/(t^2 Q'(u_t))<0$. This gives $G$ on a real interval in its domain of holomorphy.

In contrast one can keep the entire edge up to time two, the transition laws (2), (7), (9), any finite order of accuracy for the change in (2), any finite set of values and derivatives of $l$ after two, and any finite initial block of the moment conditions in [ChordalHeat §5](ChordalHeat.md#5-one-sided-convolution-with-no-unknown-angular-labels), while changing the area.

Take real $\epsilon$ small, integers $r\ge3$, $L\ge2$, and define
$$
 \begin{aligned}
  T_\epsilon(c)&=c+\epsilon B(c),\\
  B(c)&=\frac{(c+2)^r(c-1/4)^r}{c^{2r+L}}
               \prod_i(1-F(u_{t_i})/c)^{k_i},
 \end{aligned}
$$
where $t_i>2$ are the specified times and $k_i\ge2$ exceed the desired derivative orders. Replace $\Psi$ by $T_\epsilon\circ\Psi$. The negative Laurent polynomial $B$ is Lipschitz on $|c|\ge1/4$ by factoring differences of powers of $1/c$. Thus $T_\epsilon$ is injective there and preserves the sign of the imaginary part by comparison with the conjugate point. This domain contains the exterior of $M$ since $|c|\le1/4$ admits the invariant disk $|z|\le1/2$. The replacement is again a normalized univalent exterior map with the same real endpoints. The upper half-plane construction still applies. The first $L-1$ negative Laurent coefficients do not change, so a sufficiently large $L$ preserves the requested block by (8)–(11) of ChordalHeat.

Near $-2$ the change in $F(-2+z)$ is $O(|z|^r)$ and the variation of $Q(-2-h)$ is $O(h^{r-1})$ by differentiation off the cut. The imaginary parts of the two maps are comparable, so the divergence in (4) persists and the finite value there is unchanged. This retains (1) for $t\le2$ and (6)–(9). Both maximizers at $t=2+\delta$ satisfy $h=O(\delta/\ell)$, so comparison of the maximum values costs $O((\delta/\ell)^r)$. At each $t_i$ both critical equations have the same solution, since the change vanishes to order at least two at that point. The critical points depend analytically on $t$ near $t_i$. Comparison of the two maxima therefore costs $O(|t-t_i|^{k_i})$.

But if $B(\Psi(w))=\sum_{j\ge L}d_j w^{-j}$ the new normalized area is $1-\sum_{j\ge1}j|b_j+\epsilon d_j|^2$ with $d_j=0$ for $j<L$. This has a strictly negative quadratic coefficient since $d_L=1$. The series of squared terms is finite by the area theorem for both maps. This rules out a determination by the stated finite data. These deformations need not satisfy the entire quadratic recurrence.

Conversely all derivatives at just one $t_*>2$ suffice for a positive series. Choose $v\in(-1,0)$ with $v+1/v=u_{t_*}$ and put $p(\zeta)=(v+\zeta)/(1+v\zeta)$. Write
$$
           G(p(\zeta)+1/p(\zeta))=\sum_{j\ge0}\gamma_j\zeta^j .
$$
The function is holomorphic on the disk with the removable value taken at $p=0$. Each coefficient uses finitely many edge derivatives by (10) and local inversion. By conformal invariance of the Dirichlet integral on the disk and [ChordalHeat (2)](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density),
$$
                   a=\frac74-\sum_{j\ge1}j|\gamma_j|^2 .
$$
This infinite recovery still requires an independent evaluation. See also [the next order of the density](EdgeAtoms.md) and the [exact finite checks](check_chordal_heat.py).
