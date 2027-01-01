# A transfer between harmonic measure and area near the real tip

1 January 2027. Informal. Let $dm=dA/\pi$, $a=m(M)$, and let $\Phi$ be the quadratic parameter exterior map with $\Phi(c)\sim c$. Write $\Psi=\Phi^{-1}$. We compare two transforms at the **same parameter**,
$$
       p(c)=\frac{\Phi'(c)}{\Phi(c)},\qquad
       A(c)=\int_M\frac{dm(u)}{c-u}.
$$
The first is the Cauchy transform of harmonic measure from infinity, by the logarithmic potential formula. The second uses planar area. We obtain an explicit linear transfer between their leading rescaled functions, including the normalizing factor it fails to determine.

On the positive real ray put
$$
 \begin{aligned}
      c(t)&=-2-\frac32 t^2,\qquad s(t)=\log(-\Phi(c(t))),\quad b=-\frac23,\\
      Y(t)&=t\frac{d}{dt}\left(\frac{b}{t^2}-\frac{b}{s(t)^2}\right),
                  &Z(t)&=-\frac{t^2}{256}A^{(4)}(c(t)).
 \end{aligned}
$$
Here $s(t)=\int_0^t p(c(v))c'(v)\,dv$. Derivatives of $A$ are in its own argument. We prove that $Y(2^{-n}t),Z(2^{-n}t)$ converge to two functions $\sigma(t),\rho(t)$ periodic under $t\mapsto2t$. The convergence is locally holomorphic about each $t>0$. Let $E=(t/2)d/dt$.

For odd $m\ge1$ set $\alpha_m=m^{-4}\prod_{\ell\mid m}(1-\ell^2)$, with the product over distinct primes. Then
$$
   \boxed{\displaystyle
     \rho(t)=\frac{a}{144\pi^2}(E+1)(E+2)(E+3)
             \sum_{m\ {\rm odd}\ge1}\alpha_m\,\sigma(t/m).}            \tag{1}
$$
The dilation series is absolutely convergent, and the operation after removing the factor $a$ is invertible. The two limiting functions also satisfy a relation through squared modulus on a vertical line. A [separate independence argument](DoubleGrid.md) shows why replacing the series by a finite differential equation fails. In §5 we vary the internal area continuously while keeping the entire exterior coordinate, so the scale issue in (1) persists even when that coordinate is known exactly.

## 1. The first exterior correction

Write $C(t)=\Psi(-e^t)$, $f_c(z)=z^2+c$, and near $c=-2$ define
$$
           \beta(c)=\frac{1+\sqrt{1-4c}}2,\qquad \lambda(c)=2\beta(c).
$$
Use the local linearizer $L(c,z)$ with $L(c,\beta(c))=0$, $L_z(c,\beta(c))=1$ and $L(c,f_c(z))=\lambda(c)L(c,z)$. One construction takes the limit of $\lambda(c)^j(r_c^j(z)-\beta(c))$ for the inverse branch $r_c(z)=\sqrt{z-c}$ fixing $\beta(c)$. The successive differences are $O((5/9)^j)$ by Taylor expansion in a small common neighborhood with $|r_c'|\le1/3$ and $|\lambda|\le5$. This proves joint holomorphy. At $c=-2$ the formula is
$$
                        L(-2,2\cosh t)=t^2
$$
since $r_{-2}^j(2\cosh t)=2\cosh(2^{-j}t)$.

Let $D(c,t)$ be the inverse dynamical Böttcher map at positive potential $t$ on the right real ray, for real $c$ close to $-2$. Near each $(-2,t_0)$, $t_0>0$, this function is jointly holomorphic. Indeed the potential near infinity is the real part of
$$
        \log z+\sum_{j\ge0}2^{-j-1}
                       \log\left(1+\frac{c}{f_c^j(z)^2}\right),
$$
a normally convergent correction to $\log z$. Continue down the ray by finite iteration with nonzero derivative, using the near-one branches. At $-2$ the potential on $z>2$ is $\operatorname{arccosh}(z/2)$ with nonzero derivative, so inversion gives the claim. Thus
$$
           D(-2,t)=2\cosh t,\qquad D(c,2t)=D(c,t)^2+c .
$$

Write $\delta=c+2$ and take $t_0>0$ sufficiently small for the linearizing chart. Put
$$
 \begin{aligned}
    B(c)&=L(c,-c)=b\delta+b_2\delta^2+O(\delta^3),\\
    \lambda(c)/4&=1+\ell\delta+O(\delta^2),\qquad \ell=-1/6,\\
    H(c,t)&=L(c,D(c,t))=t^2+\delta h(t)+O(\delta^2).
 \end{aligned}
$$
Here $b=-1-\beta'(-2)=-2/3$. For $c_n=C(2^{-n}t)$ we have
$$
                   B(c_n)=\lambda(c_n)^{-n}H(c_n,t).                  \tag{2}
$$

Indeed $c_n<-2$ on the negative real exterior ray and $c_n\to-2$. The dynamical potential at $-c_n$ equals that at $c_n$ by evenness, hence is the parameter potential $2^{-n}t$. Since $-c_n>\beta(c_n)$, the orbit increases up to its $n$th iterate $D(c_n,t)$ inside the chart. The potential is strictly increasing to the right of the fixed point, by increasing iteration into the large positive ray. This proves (2) for real $t$.

To obtain local holomorphic convergence, set $u=4^n(c+2)$ and rewrite (2) as
$$
          u=(4/\lambda(c))^n H(c,t)(c+2)/B(c),\qquad c=-2+4^{-n}u .
$$
On a sufficiently large fixed disk in $u$, the right side converges uniformly to $t^2/b$ with derivative $O(n4^{-n})$ in $u$, also for $t$ near $t_0$. It is a contraction strictly into the disk for large $n$. The actual real branch stays bounded in this scale by (2) since $\lambda(c_n)>4$. Thus the unique holomorphic solution gives the original $C(2^{-n}t)$ by the identity theorem. In particular $4^n(c_n+2)=t^2/b+O(n4^{-n})$ locally.

Define $Q(v)=1/(C(v)+2)-b/v^2$. Expand (2) after multiplying by $4^n/(c_n+2)$ to get
$$
  4^n b+4^n b_2(c_n+2)+O(4^{-n})
       =\frac{t^2}{c_n+2}+h(t)-n\ell t^2+O(n^2 4^{-n}).
$$
Consequently
$$
   Q(2^{-n}t)-n\ell\longrightarrow \frac{b_2}b-\frac{h(t)}{t^2}.       \tag{3}
$$

This applies to $Y$ since $b/t^2-b/s(t)^2=Q(s(t))$. Locally $2^n s(2^{-n}t)\to t$ with derivatives by inverting $4^n(C(2^{-n}v)+2)\to v^2/b$ near the positive point $v=t$, where the limiting derivative is nonzero. We obtain
$$
         Y(2^{-n}t)\longrightarrow \sigma(t)=-t\frac{d}{dt}\frac{h(t)}{t^2}.
$$
Changing $n$ by one proves the factor-two periodicity and extends the convergence from small to arbitrary positive $t$. Also $Q(2^{-n}2t)-Q(2^{-n}t)\to-\ell$, so $\int_1^2\sigma(t)\,dt/t=1/6$.

For an explicit formula set $V(t)=\partial_c D(-2,t)$. Then
$$
 V(2t)=4\cosh t\,V(t)+1,\qquad
 \frac{V(t)}{\sinh t}=-W(t),\qquad W(t)=\sum_{j\ge1}2^{-j}\operatorname{csch}(2^jt).
$$
Indeed divide the recurrence by $\sinh(2t)$ and iterate towards infinity, where $V(t)=O(e^{-t})$ by the exterior expansion. Since $L_z(-2,2\cosh t)=t/\sinh t$,
$$
                   h(t)=L_c(-2,2\cosh t)-t W(t).
$$

The linearizer derivative here is even with constant $1/3$, by differentiation at the moving fixed point. It contributes $2/(3t^2)+O(t^2)$ to $\sigma(t)$. Hence
$$
 \begin{aligned}
   \sigma(t)&=\sum_{j\in\mathbb Z} g(2^jt),\\
   g(v)&=\operatorname{csch}'(v)-\frac{\operatorname{csch}(v)}v+\frac2{v^2}
       =4v^2\sum_{k\ge1}\frac{(-1)^{k-1}}{(v^2+\pi^2 k^2)^2}.
 \end{aligned}                                                        \tag{4}
$$
For the first equality, $W'-W/t$ gives the terms with $j\ge1$ except for the correction $2/v^2$, which sums to $2/(3t^2)$ there. Shrink $t$ by powers of two. The remainder goes to zero and the sum converges since $g(v)=O(v^2)$ at zero and $O(v^{-2})$ at positive infinity. The second equality follows by applying $d/dv-1/v$ to the paired partial fractions
$$
       \operatorname{csch}(v)=1/v+2v\sum_{k\ge1}(-1)^k/(v^2+\pi^2 k^2).
$$
For instance integrate $z\operatorname{csch}(z)/(z^2-v^2)$ around squares of half-side $\pi(N+1/2)$. The contour integral tends to zero by exponential decay away from the imaginary axis, giving these fractions by residues.

## 2. Two sums on the same grid

Use $s=t^2/\pi^2$ as a positive variable in the rest of the calculation, distinct from the function $s(t)$ in §1. Write $T=3\pi^2/8$. All sums over $j,q$ below have $j\in\mathbb Z$, $q$ odd and positive, with $y=q2^{-j}$. Use the functions
$$
  F_{\nu,r}(s)=\sum_{j,q}\frac{2^{-\nu j}y^{2\nu-4}}{(s+y^2)^r},
          \qquad (\nu=2,\ r\ge2)\quad\text{or}\quad(\nu=4,\ r\ge5).
$$
These are holomorphic on the plane slit along the nonpositive real axis. For example at $s=1$ write $2^{-\nu j}y^{2\nu-4}=q^{-\nu}y^{3\nu-4}$, sum first over the geometric scales of $y$ and use $\sum q^{-\nu}<\infty$. The same majorant works up to a constant on compact subsets.

The two limits are
$$
 \boxed{\displaystyle
   \sigma(t)=\frac8{3\pi^2}\,s F_{2,2}(s),\qquad
   \rho(t)=\frac{4a}{9\pi^4}\,s F_{4,5}(s).}                         \tag{5}
$$
For $\sigma$ factor $k=2^b q$ in (4) and shift the dyadic index by $b$. The sum over $b$ gives $1-\sum_{b\ge1}4^{-b}=2/3$. Absolute convergence follows by the same estimates with positive signs.

For $\rho$ use the [tip area theorem](TipMass.md) with $\epsilon=2^{-n}$ and $h=\epsilon^2$. It gives
$$
 h^{-4}m\{u\in M:(u+2)/h\in\cdot\}\ \longrightarrow\
    aT^2\sum_{j,q}y^4 2^{-4j}\delta_{Ty^2}
$$
vaguely, and $m(M\cap D(-2,r))=O(r^4)$. Since
$$
 c(\epsilon t)-u=-h\big((u+2)/h+4Ts\big),
$$
the fourth derivative of the Cauchy transform satisfies
$$
  (\epsilon t)^2 A^{(4)}(c(\epsilon t))
            \longrightarrow -\frac{24a}{T^3}t^2 F_{4,5}(4s).
$$
The fifth-power denominator and $\Re(u+2)\ge0$ give a summable geometric tail on dyadic annuli by the fourth-power mass bound, uniformly on a small complex disk about each $t>0$. The sign comes from the odd power five. Shifting $j$ gives $F_{4,5}(4s)=F_{4,5}(s)/4$. Thus division by $-256$ gives (5). The same limit holds with argument $C(\epsilon t)$ in place of $c(\epsilon t)$ since their difference is $O(n\epsilon^4)$ by (2).

## 3. From one measure to the other

Put $h_2(x)=x/(1+x)^2$ and $h_5(x)=x/(1+x)^5$. Then
$$
 \begin{aligned}
   sF_{2,2}(s)&=\sum_{q\ {\rm odd}\ge1} q^{-2}
                                 \sum_{j\in\mathbb Z}h_2(4^j s/q^2),\\
   sF_{4,5}(s)&=\sum_{q\ {\rm odd}\ge1} q^{-4}
                                 \sum_{j\in\mathbb Z}h_5(4^j s/q^2).
 \end{aligned}                                                          \tag{6}
$$
Here $E=s\partial_s$. Direct differentiation gives
$$
                 (E+1)(E+2)(E+3)h_2=24 h_5.
$$
Dyadic sums of all fixed Euler derivatives in (6) are uniformly bounded for $s>0$ by geometric tails.

On the odd positive integers the Dirichlet convolution of $\alpha$ with $q\mapsto q^{-2}$ gives $q\mapsto q^{-4}$. The inverse weights are
$$
         \beta_m=m^{-2}\prod_{\ell\mid m}(1-\ell^{-2}).
$$
Indeed $\alpha=(q^{-4})*(\mu(q)q^{-2})$ and $\beta=(q^{-2})*(\mu(q)q^{-4})$ with $\mu$ the Möbius function. Each sequence is absolutely summable. Equations (5)–(6) now prove (1). The operation on the right apart from the scalar is invertible using the $\beta$ dilation sum and
$$
             (E+j)^{-1}f(t)=2\int_0^1 v^{2j-1}f(tv)\,dv,\qquad j>0,
$$
on smooth bounded functions periodic in log scale. The inverse Euler factor has supremum norm at most $1/j$.

A zeroth-frequency check uses
$$
       \sum_{m\ {\rm odd}}\alpha_m
       =\frac{(1-2^{-4})\zeta(4)}{(1-2^{-2})\zeta(2)}
       =\frac{\pi^2}{12}.
$$
Since the integral of $\sigma$ over one period against $dt/t$ is $1/6$, (1) gives
$$
                         \int_1^2 \rho(t)\,\frac{dt}t=\frac{a}{1728}.
$$
This recovers the area term in [the radial calculation](TipStieltjes.md). It also follows by tiling the second integral in (6) and using $\int_0^\infty h_5(x)\,dx/x=1/4$.

### All the odd dilations are needed for this linear operation

No finite sum of arbitrary positive real dilations of $\sigma$ and their Euler derivatives equals $\rho$. Indeed on the circle $\log t\bmod\log 2$ every Fourier coefficient of $\sigma$ is nonzero. Tiling the first sum in (6) gives, up to nonzero factors,
$$
       \Gamma(1-i\tau)\Gamma(1+i\tau)
            (1-2^{-2-2i\tau})\zeta(2+2i\tau),\qquad
                         \tau=2\pi k/\log 4 .
$$
This follows from the beta integral for $h_2$ and the odd Dirichlet series. The Gamma factors are nonzero and the Euler product converges absolutely.

If a finite formula of the stated type existed, divide its Fourier coefficients by those of $\sigma$ and compare with (1). Writing $\omega=2\pi/\log 2$, some finite list of polynomials $P_j$ and arguments $x_j$ distinct modulo $\log2$ would satisfy
$$
 \sum_j P_j(k)e^{-ik\omega x_j}
 =\frac{a}{144\pi^2}
       \prod_{d=1}^3(i\omega k/2+d)
          \sum_{m\ {\rm odd}}\alpha_m e^{-ik\omega\log m}.
$$
All $P_j$ have degree at most three. Otherwise divide by $k$ to the largest degree, multiply by the opposite phase of one leading term and take Cesàro means for $k\ge1$. A nonzero coefficient would equal zero. Now divide by $k^3$ and do the same at a phase $\log m$ absent on the left. Every odd $m$ has a distinct phase, so the right-hand mean is a nonzero multiple of $\alpha_m$ by absolute convergence. This is a contradiction. It also proves uniqueness of the atomic weights for the displayed third-order operator.

## 4. A squared-modulus identity

The same area limit, up to the factor $a$, can be read from transverse values of the exterior correction. Use (4) to extend $\sigma$ holomorphically to the right half-plane. The sum there converges normally on compact sets by the small and large argument estimates on closed subsectors. For $s>0$,
$$
   \boxed{\displaystyle
    F_{4,5}(s)=\frac92\lim_{\eta\downarrow0}\eta^3
          \int_0^\infty\frac{x^4}{(s+x^2)^5}
                         |\sigma(\eta+i\pi x)|^2\,dx .}              \tag{7}
$$
To see the weights, work first in any compact interval $I\subset(0,\infty)$ of heights $x$ and keep the sites $y$ in a slightly larger compact interval $J$ with $I$ in its interior. The representation (5) gives
$$
  \sigma(v)=\frac83\sum_{j,q}2^{-2j}
                       \frac{v^2}{(v^2+\pi^2 y^2)^2}.
$$
For $y\in J$, the part at $i\pi y$ has leading term $\frac23\,2^{-2j}(v-i\pi y)^{-2}$ and simple-pole coefficient $O_J(2^{-2j})$. The parts at $-i\pi y$ are bounded there after summation near $i\pi I$. Indeed the retained weights have finite sum by counting the $O_J(2^j)$ sites per level for $j\ge0$, and there are only finitely many negative levels meeting $J$. The omitted sites give a holomorphic remainder by separation and the majorant for $F_{2,2}$.

For each site,
$$
      \eta^3\int_{\mathbb R}\frac{dx}{|\eta+i\pi(x-y)|^4}=\frac12.
$$
With a continuous compactly supported test this tends to half its value at the site. Distinct-site cross terms tend to zero by separating their neighborhoods, and are bounded after scaling by Cauchy–Schwarz. The simple poles have $L^2$ norms $O(\eta^{-1/2})$, so their contribution vanishes. Summability of the weights gives vague convergence on $(0,\infty)$,
$$
      \eta^3|\sigma(\eta+i\pi x)|^2\,dx
               \longrightarrow\frac29\sum_{j,q}2^{-4j}\delta_y .
$$
On $[R,2R]$ with $R$ dyadic and $R\ge\eta$ the mass on the left is $O(R^4)$ by scaling to $[1,2]$ and using periodicity. For $R<\eta$, scaling the real part to $[1,2]$ instead gives mass $O(\eta^3 R)$ by local boundedness. Thus the two tails with the test in (7) are uniformly summable for $0<\eta\le1$, proving (7). This identity compares the weights directly. The limiting copies in §2 still carry their own area factor.

## 5. Varying the scale without changing the exterior map

There is a continuum of controls with **every** normalized area between zero and $a$, keeping the real trace, every center, the exterior map, and both the microscopic and macroscopic copy laws. For $0<r<1/2$ the examples have bounded complementary regions, which the actual Mandelbrot set lacks. Thus they test equations using only the listed inputs.

For $0<r\le1/2$ put
$$
 U_r=\{v:|\Im v|>r,\ |v|<1-r\},\quad
 K_r=M\setminus\{c:\text{an attracting cycle has multiplier in }U_r\},
 \qquad a_r=m(K_r).
$$
The removed set is open by continuation of attracting cycles. It lies in the interior of $M$. Thus $K_r$ is compact, contains $\partial M$, and has the same unbounded exterior component. Every center keeps an open neighborhood since the multiplier there is zero. For real parameters the attracting cycle, if any, is preserved by conjugation by uniqueness, so its multiplier is real. Hence $K_r\cap\mathbb R=M\cap\mathbb R$.

The boundaries of $U_r$ and the real multiplier locus have area zero in each component by the holomorphic multiplier chart. The [joint exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean) covers the remainder. Dominated convergence shows that $a_r$ is continuous, tends to zero as $r\downarrow0$, and has $a_{1/2}=a$. Strict increase follows from the main cardioid alone, since $U_r$ loses an open region at every increase of $r$. Every $r<1/2$ cuts genuine holes inside the cardioid.

We check the microscopic law. Use the real centers $b_n=b_{n,j,l}$, return time $p=n+j+1$ and scales $J_n,\Delta_n$ of [TipMass §§3–4](TipMass.md#3-the-centers-that-carry-the-mass), for fixed $j,l$. Thus $|J_n|\asymp4^n$, $|\Delta_n|\asymp4^{-2n}$ and
$$
    T_{n,w}(X)=J_n f_{b_n+\Delta_n w}^{p}(X/J_n)
                       \longrightarrow X^2+w
$$
locally uniformly. If $w$ has an attracting cycle of exact period $d$, that cycle persists for $T_{n,w}$ with the same exact period, and its multiplier converges to the one at $w$. Indeed use the simple roots of the $d$th return equation in disjoint small disks about the cycle, and convergence of derivatives.

The resulting cycle of $f_{b_n+\Delta_n w}$ has exact period $pd$. All intermediate times $1\le i<p$ from any of the $d$ rescaled cycle points stay a fixed distance from zero. This follows from the $O(4^i4^{-2n})$ intermediate error in [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). The central orbit at those times stays uniformly away from zero by the initial block near $-2,2,\ldots$ and the finitely many nonzero terminal limits in §3 of that proof. At multiples of $p$ the actual points have size $O(4^{-n})$. Therefore only a multiple of $p$ can be a period, proving the claim. The multiplier of the full cycle is exactly the multiplier for $T_{n,w}$.

Consequently membership in $K_r$ converges pointwise at almost every model parameter in $M$, excluding only the exceptional set and multipliers on $\partial U_r$. Outside $M$ the upper estimate for the returned sets in TipMass applies by inclusion. This proves
$$
     \mathbf 1_{K_r}(b_n+\Delta_n w)
                      \longrightarrow\mathbf 1_{K_r}(w)
                                  \qquad\text{in }L^1_{\rm loc}(dm).
$$
Use the same finitely many scaled windows followed by the same uniform tail bounds as in [TipMass §5](TipMass.md#5-the-limit-at-the-tip). Thus the vague limit in §2 holds with $K_r,a_r$ replacing $M,a$. Here $\Phi$ and $p$ refer to the common unbounded exterior component. Accordingly (1) is valid with the **identical** $\sigma$ for the whole interval of areas but with $\rho$ computed from $K_r$ and the coefficient $a_r$.

This does not give another full compact set with the same exterior. Filling every bounded complementary region recovers $M$. In particular these controls violate the original bounded-critical-orbit criterion and change the area transform. A proof that extracts the missing scale from exterior data has to use more than the leading correction and the two copy laws. The result sharpens the [test with a deleted family of components](TipFilter.md) by retaining neighborhoods of every center and the whole real trace while the mass ranges over $(0,a]$.

A [second construction](AreaCharts.md) also varies the area among **full** compact sets. It keeps the same $\sigma$ and both copy laws, and can match arbitrarily many prescribed exterior derivatives. Its entire exterior map changes.
