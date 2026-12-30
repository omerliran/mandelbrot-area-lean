# Reading the exterior logarithm in two angles

Informal proof for review, December 30, 2026. The logarithms in [LogDegrees](LogDegrees.md) and [MarkContact](MarkContact.md) use two different coordinates. There is a simple boundary identity between them, including the imaginary part. It gives exact angular selection rules on the two-variable coefficients.

Let $w=e^{h+i\theta}$, $h>0$, $t=1/w$, $s=t^2$, $c=\Psi(w^2)$, and let $\alpha$ be an independent dynamical angle. All angle averages have total mass one. Write
$$
      x=e^{2i(\theta-\alpha)},\qquad
      \sigma_j(\theta,\alpha)=\operatorname{sgn}\sin(2^j\alpha-\theta)
                    \quad(j\ge0).
$$
For fixed $\theta$ these signs for uniform $\alpha$ are independent fair bits. Indeed the two inverse images under angle doubling are opposite and give opposite first signs, and one can condition successively on the doubled angles. Ties are ignored.

Let $\psi_c$ be the inverse dynamical Böttcher map near infinity and $Z_\sigma(w)$ the exterior sign branches. Use the logarithms vanishing at the origin
$$
 \begin{aligned}
   \ell_\sigma(t)&=\log\frac{t Z_\sigma(1/t)}{i\sigma_0},\\
   U(s,x)&=\log G(s,x),\qquad
       (1-x)G(s,x)^2=s x\big(\psi_c(1/(sx))-c\big).
 \end{aligned}
$$
Here $G$ denotes the analytic function of [MarkContact (3)](MarkContact.md#1-the-two-exterior-maps). It differs from the parameter Green function, whose value at $c$ is $2h$.

We prove
$$
 \boxed{\displaystyle
    \ell_{\sigma(\theta,\alpha)}(e^{-i\theta})
       = U(e^{-2i\theta},x)+\tfrac12\log(1-\bar x) }                  \tag{1}
$$
in $L^2$ of both angles, the left and the first term on the right interpreted as radial boundary values. Thus the negative powers of $x$ are explicit. The coefficient of $x$ is
$$
             [x]U(s,x)=\tfrac12\big(1-C(s)\big),\qquad
             C(s)=s\Psi(1/s).                                       \tag{2}
$$
This follows by taking the linear term in the displayed equation for $G$.

## 1. Lifting the logarithm along a dynamical ray

For $v>0$ let $z(v,\alpha)$ be the point at height $v$ on the dynamical ray of angle $\alpha$ at parameter $c$. Take $\alpha$ avoiding the countable collection whose rays meet precritical points, precisely the angles with a sign tie. At positive heights the ray is obtained by finitely many inverse branches from its initial part. Write
$$
         B(v,\alpha)=\log\frac{z(v,\alpha)}{e^{v+i\alpha}},
$$
following the continuous branch from zero at infinite height. The ray lands at $Z_\sigma(w)$ with the signs above. In fact the two preimages of the ray segment from $c$ to infinity, including $c$, separate the two sides of the first square root. Doubling the angle gives the next sign, with the convention fixed by $i\sigma_0 w+O(1)$ at parameter infinity. See [the sign convention](LogDegrees.md#42-reading-the-signs-at-the-critical-value).

For clarity, on any compact subinterval of the open parameter ray $h>0$ the landing and convergence of these ray tails are uniform in height as height decreases to zero, locally for the continuation of any fixed nonexceptional angle. To see this first take a fixed parameter. A level disk $\{g_c<v_0\}$ for $h<v_0<2h$ contains zero and avoids $c$. Its closure lies in a slightly larger simply connected level disk still avoiding $c$. Both inverse branches send the latter strictly into itself. They contract its hyperbolic metric on the smaller disk, and the same bounds hold on a neighborhood of the parameter by using fixed disks with strict inclusions. The compact invariant set is the limit of nested inverse images and the ray has the indicated itinerary. The inverse charts can be chosen using the two sides of the slit, since this disk misses the slit. This argument also shows that $B(0,\alpha)$, defined by continuation to the endpoint, depends continuously on $h>0$ with $\theta,\alpha$ fixed. The endpoints stay away from zero locally.

Write $\beta=(\alpha-\theta)\bmod\pi\in(0,\pi)$, so $x=e^{-2i\beta}$. The precise branch relations are
$$
  B(0,\alpha)=h+\ell_\sigma(t)+i(\pi/2-\beta),
       \qquad
  B(h,\alpha)=\tfrac12\log(1-x)+U(s,x).                            \tag{3}
$$
For the first, exponentiation gives the identity modulo $2\pi i$. The integer is constant in $h>0$ by continuity. To fix it, let $R=e^h$ tend to infinity. Along the ray
$$
          z(v,\alpha)^2=z(2v,2\alpha)-c .
$$
For $e^v\ge R^{3/4}$, the right side is $e^{2v+2i\alpha}-R^2e^{2i\theta}+o(R^2)$ uniformly. Indeed the dynamical inverse is $\zeta+O(|c|/|\zeta|)$ for $|\zeta|\ge R^{3/2}$ by the escape product, and $c=w^2+O(1)$. For $e^v\le R^{3/4}$ the term $z(2v,2\alpha)$ is $o(R^2)$ uniformly by escape, since $|z|\gg R$ implies $e^{g_c(z)}\asymp |z|$. The leading line segment in the first range stays at distance $\gtrsim_\beta R^2$ from zero. Therefore the argument accrued by $z(v,\alpha)^2/e^{2v+2i\alpha}$ is the one along $1-\rho e^{-2i\beta}$ from $\rho=0$ to infinity, up to $o(1)$. This tends to $\pi-2\beta$ without any extra turn. Taking half fixes the claimed branch.

For the second identity in (3), follow the ray from infinity down to $v=h$. On that path put $x_v=e^{-2(v-h)}x$. The equation for $G$ gives $\exp(2B(v,\alpha))=(1-x_v)G(s,x_v)^2$. Starting at $x_v=0$ fixes the logarithms. In particular $\arg(1-x)=\pi/2-\beta$. Subtracting gives, at every positive $h$,
$$
    \ell_\sigma(t)=U(s,x)+\tfrac12\log(1-\bar x)
           +\int_h^0 \frac{\partial_v z(v,\alpha)}{z(v,\alpha)}\,dv .
                                                                    \tag{4}
$$
The error is the actual complex line integral along the final ray segment.

## 2. The limit through the cut rays

For $0<h<1$ the integral error in (4) has $L^1$ norm $O(\sqrt h)$ in $\alpha$, uniformly in $\theta$. Indeed the rays at height $v$ have distribution the potential measure of $\max(g_c,v)$ for uniform $\alpha$. Above the critical height this is the exterior uniformization. At lower heights pull back a higher equipotential by iteration and divide by the degree. Almost every higher ray has exactly all of its lifts, and the potential identity follows from the functional equation. Hence the fraction with $|z(v,\alpha)|\le r$ is $O(r^\kappa)$ for some $\kappa>0$ by uniform Hölder regularity and the circle formula. Such uniformity holds since these parameters are in a compact set.

On $r/2<|z(v,\alpha)|\le r$ the area in $dv\,d\alpha$ for $0<v<h$ is therefore $O(hr^\kappa)$. On this same set the integral of $|\partial_v z/z|^2$ is $O(1)$ by the change of variables to the geometric annulus. The map is locally conformal as a function of $v+i\alpha$ and injective away from the discarded rays. Two regular rays meeting would agree by continuation outward to infinity. Cauchy–Schwarz and dyadic summation now give the error bound, using the uniform upper radius of the level sets.

The left side of (4) has uniformly bounded $L^2$ norm in both angles. Indeed its real part is $\log|Z_\sigma(w)|-h$, uniformly square integrable by the same small-ball estimate at height zero. For each $\sigma$ the analytic logarithm vanishes at zero, so its squared norm on any centered circle is twice the squared norm of its real part. The joint angle average equals the sign and circle average since the signs at each $\theta$ are fair independent bits. Consequently the left side converges in $L^2$ by the Hardy coefficient identity, first taking the radial trace in the sign and circle variables and then using the measure preserving relabeling. The logarithm in $x$ alone belongs to $L^2$. Thus $U(s,x)$ converges in $L^1$ in the two angles to the indicated $L^2$ function, since $e^{-2i\theta}$ and $x$ are independent uniform circle variables. Its coefficients are the radial limits of the Fourier coefficients at $h>0$. Parseval on this limiting function gives square summability, so radial convergence is also in $L^2$. This proves (1).

For use with products the convergence also holds in every finite $L^p$. For any analytic $F$ with zero constant on a disk containing the circle of integration, the zero mean of $\Re(F^{2m})$ and Hölder on the mixed terms give $\|\Im F\|_{2m}\le C_m\|\Re F\|_{2m}$. Apply this in $t$ to each $\ell_\sigma$ and in $x$ to $U(s,x)$, then average in the other variable. The real parts have bounded moments of every fixed order by the small-ball bound, since
$$
             \Re U(s,x)=\log|z(h,\alpha)|-h-\tfrac12\log|1-x|.
$$
Interpolation with the $L^1$ bound proves the assertion.

## 3. Selecting a single sign

Write $u_{j,k}=[s^jx^k]U$ and $\ell_\sigma(t)=\sum_{n\ge1}l_n(\sigma)t^n$. To incorporate the explicit part of (1) use the array
$$
       v_{j,k}=
       \begin{cases}
         u_{j,k}&j\ge1,\ k\ge1,\\
         1/(2k)&j=0,\ k<0,\\
         0&\text{otherwise}.
       \end{cases}
$$
It is square summable. We have $u_{j,k}=0$ if $k>2j-1$ by [MarkContact §1](MarkContact.md#1-the-two-exterior-maps) and taking the logarithm. Write $\varphi=\arg x$. After dropping the initial sign, which cancels in $\ell_\sigma$, we have
$$
      \sigma_r=\operatorname{sgn}\sin\big((2d-1)\theta-d\varphi\big),
             \qquad d=2^{r-1},\quad r\ge1.
$$
For any integer $n$ let $l_n=0$ if $n\le0$. Taking the single sign coefficient at frequency $n$ in (1) yields
$$
       \boxed{\displaystyle
       \sum_{q\in2\mathbb Z+1}
          \frac{v_{(n+(2d-1)q)/2,\,dq}}q
              =\frac{\pi i}{2}\,\mathbb E[\sigma_r l_n].}            \tag{5}
$$
Fractional subscripts contribute zero. This is Parseval against $e^{in\theta}\sigma_r$, since the coefficient of $e^{iqy}$ in $\operatorname{sgn}\sin y$ is $2/(\pi i q)$ for odd $q$. Absolute convergence follows by Cauchy–Schwarz.

For example $l_1=-i\sigma_1/2$ from the square recursion, so
$$
       \sum_{j\ge1}\frac{u_{j,2j-1}}{2j-1}=\frac\pi4-\frac12 .
$$
Indeed the term with $q=-1$ in (5) contributes $1/2$. For $d=1$ the diagonal at $n=2j-1$ contains $u_{j,1}$. It also contains all the terms with larger first index on that diagonal.

## 4. Two signs and a zeta value

The first two noninitial signs give, for every integer $m\ge0$,
$$
 \boxed{\displaystyle
   \sum_{\substack{j\ge1\\ k\ge1\ {\rm odd}}}
      \frac{u_{j,k}}{(2j-k+2m)(3k-4j-4m)}
        =-\frac12\sum_{q\ge1\ {\rm odd}}
                  \frac1{q(q+2m)(3q+4m)}.}                          \tag{6}
$$
In particular the value at $m=0$ is $-7\zeta(3)/48$. The formulas use no derivatives of boundary values.

Indeed multiply (1) by $e^{-2im\theta}\sigma_1\sigma_2$. Its mean is zero since $\ell_\sigma$ is strictly analytic in $e^{-i\theta}$ with zero constant and the conditional signs have the same law at every $\theta$. The two arguments of the sign functions are $\theta-\varphi$ and $3\theta-2\varphi$. This integer coordinate change has determinant one. In particular their Fourier indices $a,b$ are independent odd integers and the product coefficient is $-4/(\pi^2 ab)$. Pairing against $e^{-2ij\theta}e^{ik\varphi}$ forces
$$
             a+2b=k,\qquad a+3b=2j+2m,
$$
so $b=2j-k+2m$ and $a=3k-4j-4m$. Parseval and Cauchy–Schwarz justify absolute summation. Moving the terms with $j=0$ to the other side proves (6).

## 5. The cancellation occurs on each diagonal

In fact the sum in (6), **with** the explicit $j=0$ terms, vanishes separately for each fixed odd $b=2j-k$. Define
$$
       H_b(y)=\sum_{k\equiv b\bmod2}v_{(b+k)/2,k}\,y^k .
$$
Use the formal variable $v$ and the branch at $v=0$. For $0<|y|<1$,
$$
 \begin{aligned}
   \sum_{b\ge1} v^b H_b(y)
   &= U(v^2,y/v)+\tfrac12\log(1-v/y)\\
   &=\tfrac12\log\left(C(v^2)
            -\frac{v}{y}\sqrt{1-y^2}\,G(v^2,y^2)\right).             \tag{7}
 \end{aligned}
$$
Here the first line is to be expanded in $v$ with the indicated diagonals. The equality of squares in [MarkContact (3)](MarkContact.md#1-the-two-exterior-maps) gives
$$
  (1-v/y)G(v^2,y/v)^2
                  =C(v^2)-(v/y)\sqrt{1-y^2}\,G(v^2,y^2).
$$
Expand this directly in formal power series in $v$ and $y$ after clearing $y$. The support $k\le2j-1$ for $[s^jx^k]G$ makes the substitution a series in nonnegative powers of $v,y$. Its coefficient of $v^0$ is one. Taking the formal logarithm in positive $v$ degrees now gives (7), and the right side has each coefficient analytic in the punctured $y$ disk.

For odd $b$, (7) shows that
$$
       H_b(y)=\sqrt{1-y^2}\,P_b(y),                                   \tag{8}
$$
where $P_b$ is an odd Laurent polynomial of highest exponent at most $\max(-1,2b-5)$. Indeed
$$
 P_b(y)= -\frac12\sum_{\substack{1\le q\le b\\q\ {\rm odd}}}
 \frac{(1-y^2)^{(q-1)/2}}{q y^q}
   [s^{(b-q)/2}]\left(\frac{G(s,y^2)}{C(s)}\right)^q.
$$
At order $i>0$ the coefficient in brackets has degree in $y$ at most $4i-2$, and at $i=0$ it is one. This proves the bound.

For every even integer $M\ge 2b$ we have the absolute identity
$$
        \boxed{\displaystyle
        \sum_{k\ {\rm odd}}\frac{v_{(b+k)/2,k}}{k-M}=0.}              \tag{9}
$$
Indeed this is the finite part of $\int_0^1 H_b(y)y^{-M-1}dy$, where powers diverging at zero are subtracted. The series in (8) is absolutely summable in coefficients since the binomial coefficients of the square root are $O((1+j)^{-3/2})$. Termwise integration follows by treating the finitely many negative exponents of the integral separately. A monomial $y^q$ of $P_b$ contributes
$$
     \tfrac12\,\frac{\Gamma((q-M)/2)\Gamma(3/2)}
                           {\Gamma((q-M+3)/2)}=0
$$
by the beta integral continued in the exponent. Indeed $(q-M)/2$ is a half integer at most $-3/2$, so the denominator has a pole and the numerator is finite. The continuation agrees with the finite part by subtracting a finite Taylor polynomial at zero before continuation.

Equivalently, on $|y|=1$, multiplication of (8) by $-\operatorname{sgn}\sin(\arg y)$ changes the square root into $iy\sqrt{1-y^{-2}}$. The result has no Fourier coefficients at $M\ge2b$. The square wave coefficient is proportional to $1/(k-M)$, giving (9) without analytic continuation.

For (6) use $M=2b+4m$ and multiply (9) by $1/(b+2m)$. Thus the zeta value is already supplied by the explicit negative-frequency contribution after the separate cancellations. While (5) and (6) evaluate infinite sums containing the desired coefficients, they have no independent information about their squared magnitudes from this test.

## 6. Opposite shifts and the square of one coefficient

On an odd diagonal $b=2j-1$ we know from (8) that $H_b(y)^2$ is a finite Laurent polynomial. Opposite rotations of $v$ in two copies of (7) select equal diagonals. In fact with $H^{\rm o}$ denoting the odd part in $v$ of (7),
$$
   \int_0^{2\pi} H^{\rm o}(ve^{i\eta},y) H^{\rm o}(ve^{-i\eta},y)
                        \frac{d\eta}{2\pi}
       =\sum_{b\ {\rm odd}>0} v^{2b} H_b(y)^2.                       \tag{10}
$$
This holds coefficientwise, or for small $v$ at fixed $0<|y|<1$. The wanted power of $y$ is two. There are only three contributing ordered pairs since the sole negative frequency of $H_b$ is $-b$. Consequently
$$
       [y^2]H_b^2=u_{j,1}^2-\frac1b u_{b+1,b+2}.                  \tag{11}
$$
The additional term is linear. One can also remove it before multiplying by replacing $H_b$ by $H_b+y^{-b}/(2b)$, at the cost of losing the finite Laurent polynomial property.

There is a way to retain finiteness and cancel the extra term. Put
$$
    R_b(y)=(1-y^2)(b+y\partial_y)P_b(y)-y^2P_b(y).
$$
Then
$$
          R_b=\sqrt{1-y^2}\,(b+y\partial_y)H_b .
$$
The right side kills $y^{-b}$ before multiplication by the square root. Thus $R_b$ is an odd polynomial with no negative powers, and
$$
         [y^2]R_b^2=(b+1)^2 u_{j,1}^2=j^2 C_j^2,\qquad
                                           C_j=[s^j]C(s).           \tag{12}
$$
Since $C_0=1$ and $C_j$ for $j\ge1$ is the Laurent coefficient of $w^{1-j}$ in $\Psi(w)$, the result for the normalized area is
$$
           \frac{|M|}{\pi}=
                    1-\sum_{j\ge2}\frac{j-1}{j^2}
                                       [y^2]R_{2j-1}(y)^2.          \tag{13}
$$
This calculation removes the entire linear correction and avoids summing over the higher angular powers inside each square. It does not yet evaluate the remaining sum. [Exact tests](check_angles.py) compare the Laurent polynomials with an independent expansion from the defining functional equation.
