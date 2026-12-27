# The critical Laurent rows as a Gaussian expectation

Informal mathematics, 27 December 2026. The zero-density computation (1) is a stationary-chain version of [Heat](Heat.md), using a different normalization of its kernels from that in §3 there. The excess law, two real poles, infinitely divisible remainder and coefficient results below go beyond that calculation. The area in (8) is an infinite sum, with $a=|M|/\pi$. Write $s=1/w>0$, $x>0$, $c=-x$, $P_0(c)=c$, $P_i(c)=P_{i-1}(c)^2+c$, $D=2^J$ for $J\ge1$, $d_j=2^j-1$. Let $x_J(w)$ on $w>0$ be the rightmost positive solution of $P_J(-x)=w^D$, and $B_J(s)=s x_J(1/s)$. Write $\Psi$ for the parameter inverse at infinity so $x(w)=-\Psi(-w)$ for $w>1$ and $B(s)=s x(1/s)$. Let $(X_j)_{j\ge1}$ be a stationary Markov chain, each $X_j$ unit exponential and forward density on the positive half-line
$$
 p(y\mid x)=(\pi y)^{-1/2}\exp(x-y-x^2/(4y)).
$$
This is indeed stationary since the reverse conditional law of $x$ given $y$ is the normalized density $(\pi y)^{-1/2}\exp(-x^2/(4y))$. Equivalently $X_j=2\sqrt{Z_j X_{j+1}}$ in reverse, with $Z_j$ independent of the future and of Gamma law of shape $1/2$ and rate one. Put $V_J(s)=\sum_{j=1}^J s^{d_j}X_j$. I claim
$$
 \boxed{\displaystyle
    B_J(s)-sB'_J(s)=x'_J(1/s)
          =\mathbb E\frac{\exp(-V_J(s)^2/(4X_1))}{\sqrt{\pi X_1}}.}       \tag{1}
$$
The same identity holds in the limit $J=\infty$ at $0<s<1$.

## Positive axis proof

For $\Re v\ge0$ put $R_J(v)=1$ and $R_{j-1}(v)=(R_j(v)+s^{d_j}v)^{1/2}$ for $1\le j\le J$, using the positive real part. Each $R_j$ has real part at least one since $\Re\sqrt{a+ib}\ge\sqrt a$ for $a\ge0$. The equation $v=R_0(v)$ has a positive solution $b$ since $R_0(0)=1$ and $R_0(u)=O_s(\sqrt u)$ at positive infinity. It has exactly one solution in the closed right half-plane. Indeed $R_0$ maps that half-plane into $\Re v\ge1$ and is not the identity, so Schwarz's lemma at an interior fixed point gives uniqueness and $R'_0(b)<1$ (the map is not an automorphism). The negative of $R_0$ has no such fixed point. Squaring back through the recursion identifies $b=B_J(s)$, as follows. Indeed $P_j(-x)=R_j(b)/s^{2^j}$ for $1\le j\le J$ at the starting point, and for a larger root one could bound all its intermediate absolute values by the corresponding nested positive square roots of their backward equations, yielding $s x\le R_0(s x)$, impossible.

Use Fourier inversion of the Gaussian density in (1). On $v=iu$ one has
$$
 \mathbb E \exp(v^2 X_1-v V_J)
    =\frac{1}{R_0(v)^2-v^2}\prod_{j=1}^{J-1} R_j(v)^{-1}.             \tag{2}
$$
This follows by integrating successively from the last $X_j$ back using
$$
    \int_0^\infty p(y\mid x)e^{-ty}\,dy
             =(1+t)^{-1/2}e^{(1-\sqrt{1+t})x}\qquad(\Re t\ge0).
$$
The elementary integral follows e.g. by substituting $y=u^2$ and differentiating in $x$ before multiplication by $e^x$. The integral of the absolute value before expectation and with $du/\pi$ is integrable by the negative half moment of $X_1$. Consequently the right side of (1) integrates the right side of (2) up the imaginary axis with $dv/(\pi i)$. Closing in the right half-plane costs zero at infinity since $R_0(v)^2=O_s(1+|v|)$ and all remaining inverse factors have modulus at most one. The residue gives
$$
     \frac{1}{b(1-R'_0(b))}\prod_{j=1}^{J-1} R_j(b)^{-1}.
$$

For an independent computation of this derivative vary only the terminal value $R_J=q^D$ near $q=1$, keeping $s$ fixed. Then the root is $b(q)=s x_J(q/s)$. At fixed input the partial derivative $\partial_q R_0(b)$ at $q=1$ is $\prod_{j=0}^{J-1}R_j(b)^{-1}$ by the chain rule, since $D=2^J$. The implicit derivative of $b(q)$ therefore gives exactly the displayed residue. This proves (1).

For $w>1$, the real positive branch tends to $-\Psi(-w)$ even by the usual escape coordinate on the exterior. At $x=2$, $P_J(-2)=2$, and for $x>2$ one has $P_J(-x)^{1/D}\to-\Phi(-x)$ strictly increasing in the limit by exterior univalence on the real ray. Thus roots are squeezed between any fixed brackets across $x(w)$ for large $J$ by monotonicity on $x>2$. For $s<1$ the random series increases to a finite value a.s. by summability of the expectations, and dominated convergence applies by the negative half moment. The limiting expectation is continuous. Integrate (1) between two positive $w$'s above one, use the bound one and then differentiate to obtain the infinite version.

## Exact law of the positive excess

Adjoin the preceding $X_0$ in stationarity. For $y>0$ the density of $X_0-V_J(s)$ at $y$ is obtained by replacing $V_J$ by $V_J+y$ in (1). This inserts $e^{-vy}$ in (2), bounded in the right half-plane. Thus
$$
    \mathbb P(X_0>y+V_J(s))
      = \left(1-\frac{s B'_J(s)}{B_J(s)}\right)e^{-y B_J(s)} .           \tag{3}
$$
This holds also at $y=0$ and for the infinite chain on $0<s<1$. Thus the positive excess is exactly memoryless. In particular
$$
   \mathbb P(V(s)<X_0)=\frac{w x'(w)}{x(w)},\qquad
   \mathbb E[(X_0-V(s))_+]=\frac{x'(w)}{s^2 x(w)^2}.
$$
This also gives $\mathbb E[X_0\wedge V(s)]=1-(1/B(s)+s(1/B)'(s))$.

Put $Y_s=sX_0-\sum_{j\ge1} s^{2^j}X_j$. For $s=e^{-t}$ write $X(t)=-\Psi(-e^t)$. Equation (3) says
$$
      \mathbb P(Y_{e^{-t}}>y)=\frac{X'(t)}{X(t)}\,e^{-y X(t)} .
$$
Integrating in $t>0$ uses only $X(0)=2$. Thus
$$
    \boxed{\displaystyle
      \mathbb E\int_{\{0<s<1:Y_s>0\}}h(Y_s)\frac{ds}s
                        =\int_0^\infty h(y)e^{-2y}\frac{dy}y .}          \tag{4}
$$
This holds for all nonnegative Borel $h$ by Tonelli. In particular the moment of order $q>0$ is $\Gamma(q)/2^q$. The random function $Y_s$ is strictly concave on the positive interval. It has a unique positive root $S$ there almost surely since $\sum X_j=\infty$ a.s. Indeed even without ergodicity the stationary unit exponential marginal gives $\mathbb P(X_j\to0)\le\liminf \mathbb P(X_j\le\epsilon)$ for every $\epsilon>0$. Its root satisfies $\mathbb E[-\log S]=\log2$ by integrating (3) at zero. Both calculations are insensitive to the shape of the curve between the endpoints when the weight uses only $Y_s$.

## Opposite pole and a positive remainder

For $0<s<1$ let $\varepsilon$ be an independent equiprobable sign and put $W=V(s)+\varepsilon X_0$. Define $\alpha=B(-s)=s\Psi(1/s)$, $b=B(s)=-s\Psi(-1/s)$. Both are positive. The distribution admits the decomposition
$$
                  W\ \stackrel{d}= E_\alpha-E_b+L,                 \tag{5}
$$
where $E_\alpha,E_b$ are independent exponentials of the indicated rates and $L$ is independent of both, nonnegative and infinitely divisible. Moreover $L$ has an exponential moment of order strictly larger than $\alpha$. The negative side of (5) gives an immediate explanation of (3). The positive tail gives the other real access to $\Psi$.

First take a finite length $J$. Write $r_J(v)=1$, $r_{j-1}(v)=\sqrt{r_j(v)-s^{d_j}v}$ for $1\le j\le J$, the functions from (2) with $v$ replaced by $-v$. For real $v$ near zero,
$$
    M_J(v):=\mathbb E e^{v(V_J+\varepsilon X_0)}
        =\mathbb E e^{v V_J+v^2 X_1}
        =\frac{\prod_{j=1}^{J-1} r_j(v)^{-1}}{r_1(v)-s v-v^2}.
$$
The first equality between expectations is the conditional half-normal law. For $\Im v>0$ each $r_j$, $j<J$, lies in the open fourth quadrant by induction, and the lower half-plane is obtained by reflection. The real branches from zero have first zeroes $\rho_j$ with $0<\rho_1<\cdots<\rho_{J-1}$, where $\rho_J=\infty$. Indeed on $0<v<\rho_{j+1}$ the radicand decreases strictly from one to a negative value (to $-\infty$ for $j=J-1$).

The two real poles are $\alpha_J=B_J(-s)$ and $-b_J=-B_J(s)$, interpreting $B_J(-s)$ by the physical positive root. The first lies in $(0,\rho_1)$ by monotonicity, and the second was handled above. Write
$$
 K(v)=\frac{r_1(v)-s v-v^2}{(\alpha_J-v)(b_J+v)} .
$$
Then
$$
 K(v)=1+\frac1\pi\int_{\rho_1}^\infty
      \frac{ -\Im r_1(u+i0)}{(u-\alpha_J)(u+b_J)(u-v)}\,du.
$$
Indeed the two real singularities are removable, the function tends to one at infinity with $O(1/v)$ error, and Cauchy's formula around the cut gives the integral. This shows it has positive imaginary part in the upper half-plane unless $J=1$, when $K=1$. It is positive on the real axis below the cut. Thus there are no other poles of $M_J$ off the cut.

The remainder transform is
$$
  D_J(v)=(1-v/\alpha_J)(1+v/b_J) M_J(v)
              =(\alpha_J b_J K(v))^{-1}\prod_{j=1}^{J-1}r_j(v)^{-1}.
$$
Set $\theta=\arg K(u+i0)$ and $\phi_j=-\arg r_j(u+i0)$ for $u>\rho_1$ off the branch points. If $\rho_k<u<\rho_{k+1}$ then $\phi_k=\pi/2$, the later angles are zero and $\phi_j\ge\phi_{j+1}/2$ for $j<k$, since subtracting a positive number before taking the square root increases the absolute argument in the lower half-plane. Thus $\sum_{j=1}^k\phi_j+\phi_1\ge\pi$. Also $\theta=\arg(u^2+s u-r_1(u+i0))\le\pi-\phi_1$. Consequently $\sigma_J(u)=(\sum_j\phi_j-\theta)/\pi\ge0$. Use logarithms real below the cut, summing their arguments without reduction modulo $2\pi$. Cauchy's formula for $\log D_J(v)/v$, which has at most logarithmic singularities at the branch points and decays like $O_J(\log|v|/|v|)$ at infinity, gives
$$
 \log D_J(v)=\int_{\rho_1}^\infty
       \frac{v\,\sigma_J(u)}{u(u-v)}\,du
  =\int_0^\infty (e^{v y}-1)\int_{\rho_1}^\infty
             e^{-uy}\sigma_J(u)\,du\,dy .                              \tag{6}
$$
Thus $D_J$ is the moment generating function of an infinitely divisible nonnegative variable. To see it directly take independent Poisson jumps on the size intervals $(2^k,2^{k+1}]$, $k\in\mathbb Z$, with intensity given by the inner integral. The sum has finite expectation by (6), and dividing all intensities by any positive integer gives the corresponding convolution root. Multiplying by the transforms of the two exponentials proves (5) at finite depth.

## Passing to the infinite law

Write $\Psi_m^+(w)$ for the unique positive $c$ with $P_m(c)=w^{2^m}$. This converges locally uniformly on $w>1$ to $\Psi(w)$ by the same comparison as for the negative axis. The convergence holds for derivatives as well. Indeed on $|w|>2^{1/2^m}$ the normalized inverse is well defined by the exterior equipotential argument in [Heat, §2](Heat.md). The inverses are locally bounded by the escape bound, so one may also use normal families and uniqueness on the real line. Squaring the equations in the preceding section gives
$$
 \alpha_J=s\Psi_J^+(1/s),\qquad
 \rho_j=s\Psi_{J-j-1}^+(s^{-2^{j+1}})\quad (1\le j<J).
$$
Indeed at the zero of $r_j$, $r_{j+1}=s^{2^{j+1}}(v/s)$, and later positive entries satisfy the scaled polynomial recurrence. Hence $\rho_j\to \rho_j^\infty=s\Psi(s^{-2^{j+1}})$ and in particular $\rho_1^\infty>\alpha$. Moreover $\rho_j\ge s(s^{-2^{j+1}}-1)$ by $P_m(c)+1\le(c+1)^{2^m}$ for positive $c$.

The functions $\sigma_J$, extended by zero below the cut, tend pointwise off the limiting thresholds to a function $\sigma$. Indeed at fixed $u$ the backward square roots for all sufficiently large indices are near one and contract uniformly there. The finitely many remaining operations are continuous on the chosen sides, with no zeroes away from the thresholds. At a threshold-free point above the first cut the argument of $K$ is defined since the imaginary part of $r_1(u+i0)$ is strictly negative. The threshold bound gives $\sigma_J(u)\le C_s(1+\log\log(e+u))$.

Dominated convergence in (6), locally uniformly for $\Re v<\rho_1^\infty$, gives a limiting transform $D$ of the same form. Characteristic functions now prove (5) for the infinite chain by almost sure convergence and the two rate limits. At the positive pole,
$$
      \lim_{v\to\alpha}(\alpha-v)\mathbb E e^{v W}
        =\frac{b\alpha}{b+\alpha}D(\alpha)
        =\frac12\Psi'(1/s).                                     \tag{7}
$$
To check the last equality first take finite depth and vary the terminal $r_J=q^D$. The positive root of $r_1(v)-sv-v^2=0$ is then $s\Psi_J^+(q/s)$. The partial derivative of this equation in $q$ at one is $2\prod_{j=1}^{J-1}r_j(v)^{-1}$, hence the positive pole has exactly the asserted coefficient with $\Psi_J^+$ in place of $\Psi$. Take limits. The same argument at the negative pole gives $b\alpha D(-b)/(b+\alpha)=\Psi'(-1/s)/2$.

For every $\alpha<\lambda<\rho_1^\infty$ the actual density of $W$ at $h>0$ is
$$
    \frac12\Psi'(1/s)e^{-\alpha h}+O_{s,\lambda}(e^{-\lambda h}).
$$
This follows by convolution with the two-sided exponential density of $E_\alpha-E_b$, using $\mathbb E e^{\lambda L}<\infty$ on $L>h$. The error is nonpositive. On the negative half-line the leading exponential of rate $b$ is exact, as expected from (3). Thus both real branches are encoded in one real random variable for each $s$.

## A positive test for the area using both signs

Put $F(s)=B(s)-sB'(s)$, $h(x)=(1-F(\tanh x))/\sinh^2 x$, filling the removable value at zero. The two real formulas above determine $h$ solely from the distributions, including through (7) for negative $x$. Then
$$
 \boxed{\displaystyle
  1-a=\frac12\sum_{j=0}^{\infty}\frac{(\pi/2)^{2j}}{(2j+1)!}
                       \int_{\mathbb R}|h^{(j)}(x)|^2\,dx .}             \tag{8}
$$
This is a sum of nonnegative quantities involving no analytic continuation of the Gaussian expectation inside an integral. To see the normalization, let $f(z)=(1-F(z))/z^2$. The coefficient of $z^{n-1}$ is $n(-1)^{n+1} b_n$ in the Laurent convention for $\Psi$. The area theorem therefore gives $\pi^{-1}\int_{\mathbb D}|f|^2dA=1-a$. The function $h$ is its pullback as a differential by $\tanh$ on $|\Im x|<\pi/4$. This strip has the same squared norm by change of variables. With the unitary Fourier transform, the transform on a horizontal line at height $y$ is $e^{-\xi y}\widehat h(\xi)$. Indeed each line has an $L^2$ restriction with all its derivatives, locally uniformly in height by the disk mean and Cauchy inequalities. The Cauchy–Riemann equation gives the formula first on compact frequency intervals. Thus
$$
     1-a=\frac1\pi\int_{\mathbb R}
          |\widehat h(\xi)|^2\frac{\sinh(\pi\xi/2)}{\xi}\,d\xi.
$$
Expand the positive weight and use Plancherel to obtain (8). On the other hand $h=-(\coth x+\Psi(-\coth x))'$ so $\int_{\mathbb R}h=1/4$ as an improper integral by the two endpoint values. The first moment alone loses the squared energies.

## An exact coefficient window

Let $C(s)=s\Psi(1/s)=B(-s)$ and $K_m(s)$ be the $m$-th cumulant of $W$ divided by $(m-1)!$, $m\ge1$. Near $s=0$ it has a convergent series in powers of $s$ with nonnegative coefficients, supported on indices of the same parity as $m$. To see this take $m[v^m]\log M_J(v)$ in the finite formula, then pass to the limit. Each $1-r_j$ has nonnegative bivariate coefficients by the expansion of $1-\sqrt{1-u}$ and the recursion. The same therefore holds for $-\log r_j$ and $-\log(r_1-sv-v^2)$. The recursion uses only $v^2$ and $s^{d_j}v$, and $d_j$ is odd. The coefficients stabilize at each finite order. Absolute convergence locally near $(0,0)$ follows from uniform contraction of the roots near one and summability of the inputs. For instance at small positive $s,v$ all $r_j\ge3/4$ and $1-r_j\lesssim v\sum_{k>j}s^{d_k}$ uniformly in $J$.

By (5)–(6),
$$
   K_m(s)=C(s)^{-m}+(-1)^m C(-s)^{-m}
                    +m\int_{\rho_1^\infty}^\infty \frac{\sigma(u)}{u^{m+1}}du.
$$
As $s\downarrow0$ the last term is asymptotic to $\tfrac12 s^{3m}$. In fact $\rho_1^\infty\sim s^{-3}$ and $\rho_2^\infty\sim s^{-7}$. At $u=s^{-3}x$ for fixed $x>1$ only $\phi_1=\pi/2$ contributes eventually and $\arg K\to0$ since $|r_1(u+i0)|=O_x(1)$. The bound on thresholds gives the integrable majorant $C(1+\log(1+x))x^{-m-1}$ on $x\ge 1/2$.

It follows that
$$
  \boxed{\displaystyle [s^k] C(s)^{-m}=
     \tfrac12 [s^k] K_m(s)-\tfrac14\mathbf1_{k=3m}>0,
       \qquad 0\le k\le3m,\quad k\equiv m\pmod2.}                     \tag{9}
$$
Indeed $v^2,sv,s^3v$ all occur with positive coefficients in $v^2+sv+(1-r_1)$, so all the specified powers occur in its logarithmic series. Up to $k=m$ use $k$ copies of $sv$ and $(m-k)/2$ copies of $v^2$. Beyond that use $(k-m)/2$ copies of $s^3v$ and the rest of $m$ copies of $sv$. At $k=3m$ the single $-\log r_1$ term already contributes at least $1/2$ in $K_m$ by $-\tfrac12\log(1-s^3 v)$, in addition to the positive contribution from the denominator.
