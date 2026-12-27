# Dyadic traces as positive measures on a real half-line

Informal proof, December 27, 2026. Write $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $D=2^h$ with $h\ge1$, and let $\Psi$ denote the inverse exterior map of the Mandelbrot set $M$,
$$
      \Psi(w)=w-\frac12+\sum_{n\ge1} b_n w^{-n}.
$$
Write $\Phi=\Psi^{-1}$ and $G=\log|\Phi|$ on the exterior with $G=0$ on $M$. We work with the entire trace
$$
 T_D(t)=\sum_{w^D=t}\Psi(w)+D/2=D\sum_{q\ge1} b_{Dq} t^{-q},\qquad |t|>1.
$$
We show
$$
                   T_D(t)<0<T_D(-t)<-T_D(t)\qquad(t>1),               \tag{1}
$$
give an explicit real integral for it, and determine the scaling limit
$$
 \boxed{\displaystyle
  \lim_{h\to\infty}-h^2 T_D\left(\exp(2^{-\lambda h})\right)
       =H(\lambda):=\pi^2\sum_{1\le k\le\lambda}
        \left(\frac{(k+1)^2}{(\lambda+1)^2}-\frac{k^2}{\lambda^2}\right)}
                        \quad(\lambda>0).                              \tag{2}
$$
The formula holds with the empty sum equal to zero. Thus $H$ is continuous, with a corner at every positive integer. We also obtain the Abel value at $t=1$ and an energy bound on the individual classes
$$
       e_h=\sum_{v_2(n)=h}n b_n^2,\qquad
       \liminf_{h\to\infty} 2^h h^5 e_h\ \ge\
             \frac1{2\log 2}\int_1^\infty H'(\lambda)^2\,d\lambda>0. \tag{3}
$$
The sum over all classes including $h=0$ is $1-|M|/\pi$. These real limits are explicit. We do not derive an evaluation of the whole sum.

## 1. An exact positive representation

Fix $t>1$. The dynamical inverse $Z_c(t)$, initially defined at infinity in the dynamical coordinate, has a canonical continuation in its **parameter** $c$ to the plane cut along $[a,\infty)$, $a=\Psi(t^2)>1/4$. It is obtained by taking successive principal roots
$$
              Z_c(t^{2^j})=\sqrt{Z_c(t^{2^{j+1}})-c}
$$
from large $j$ downwards. On the upper half-plane the values have positive real part and strictly negative imaginary part. At high levels this follows from $Z_c(y)=y-c/(2y)+O_c(y^{-3})$ at large positive $y$. It then holds at all levels by the recursion. For $c$ near a real interval the starting sign also follows by integrating the real part of the parameter derivative, $-1/(2y)+O(y^{-3})$, along a vertical segment. The conjugate construction works below the real axis. The expansions converge locally uniformly for large $y$ on compact parameter sets by the usual Böttcher coordinate near infinity.

On the real axis a vanishing entry at level $j$ requires $x>0$ and $\Phi(x)=t^{2^{j+1}}$, by squaring back and taking positive escape rates. Conversely at $x=\Psi(t^{2^{j+1}})$ the entries from level $j+1$ onwards agree with the forward orbit of $x$, by the inverse chart at infinity and the positive roots along that orbit. Thus each cut starts at the indicated zero. The real boundary values on its upper side are continuous, by taking finitely many closed lower-half-plane roots on each compact interval. The statement about the cut follows since a level crossing its zero takes purely negative imaginary values until the next crossing, and earlier inverse steps preserve the strict imaginary sign. In particular
$$
    W(x,t)=Z_{x+i0}(t),\qquad \Re W\ge0,\qquad \Im W<0\quad(x>a).
$$
At intermediate branch points use continuity. The estimate $|Z_c(y)|\le 2\max(y,\sqrt{|c|},1)$ for $y\ge t$ follows by descending from large iterates since $2\max(y^2,\sqrt{|c|},1)+|c|\le 4\max(y^2,|c|,1)$.

For $\sigma=\pm1$ put
$$
 Q_D(c,\sigma t)=\prod_{w^D=\sigma t}(c-\Psi(w)),\qquad
 K_D(c,\sigma t)=\log\frac{P_h(c)-\sigma Z_c(t)}{Q_D(c,\sigma t)}.
$$
The zeros cancel simply. Indeed a zero of the numerator gives $D G(c)=\log t$ by iterating to infinity, where $G$ is the parameter Green function. In this region the dynamical chart is defined above $G(c)/2$ and $P_h(c)=Z_c(\Phi(c)^D)$. Thus the zeros are exactly those of $Q_D$ and are simple by local univalence. The continued branch agrees with this chart there, since on the connected parameter sublevel $G(c)<2\log t$ both are analytic and agree near zero. There are no zeros on either edge of the cut, including the initial point since $P_h(a)>0$. Use the analytic logarithm vanishing at infinity on the slit plane.

The polynomial $Q_D(x,\sigma t)$ is strictly positive throughout the cut by monicity and the location of its zeros. The upper boundary imaginary part of $K_D$ is consequently the principal argument
$$
    \theta_h^\sigma(x,t)=\arg(P_h(x)-\sigma W(x,t)).
$$
Indeed this choice holds near positive infinity and continues without a jump. In particular $0<\theta_h^+<\pi$ and $-\pi/2<\theta_h^-<0$ for $x>a$. At infinity the coefficient of $c^{D-1}$ in $P_h$ is $D/2$ by iteration. Hence
$$
           K_D(c,\sigma t)=T_D(\sigma t)/c+O_t(|c|^{-3/2}).
$$
Cauchy's formula on the slit plane and conjugation now give
$$
       \boxed{\displaystyle K_D(c,\sigma t)=\frac1\pi
              \int_a^\infty\frac{\theta_h^\sigma(x,t)}{x-c}\,dx,
       \qquad T_D(\sigma t)=-\frac1\pi
              \int_a^\infty\theta_h^\sigma(x,t)\,dx.}                 \tag{4}
$$
For the first formula close on large circles and approach the two sides using continuity. The angles are $O_t(x^{1/2-D})$ at infinity, so the second formula follows by tending to negative infinity. Finally
$$
                T_{2D}(t^2)=T_D(t)+T_D(-t),
$$
by splitting the roots. This proves (1). The integrals also give a sign for the entire [rotated product](Rotated.md) logarithm $J_D=-K_D$ on the real axis to the left of the cut.

## 2. Two scalar limits on the cusp scale

Let $h\to\infty$ and $t=t_h>1$ with
$$
             -\frac1h\log_2\log t_h\ \longrightarrow\ \lambda,
                         \qquad 0<\lambda\le\infty.
$$
We use $c_h(z)=1/4+z/h^2$. The two limits we need are
$$
\begin{aligned}
 h(P_h(c_h(y))-1/2)&\longrightarrow p(y)=-\sqrt y\cot\sqrt y,
                                      &&0\le y<\pi^2,\\
 h(Z_{c_h(z)}(t_h)-1/2)&\longrightarrow
      A_\lambda(z)=\sqrt{-z}\coth(\lambda\sqrt{-z}),
                                      &&z\notin[0,\infty).
\end{aligned}                                                         \tag{5}
$$
Use $p(0)=-1$ and $A_\infty(z)=\sqrt{-z}$ with positive real part. The limits are locally uniform. The second one will give the real integrals even when the inverse dynamics crosses the cusp region more than once.

For the first limit, put $\epsilon=\sqrt y/h$ and $u_i=P_i(c_h(y))-1/2$. The recursion and the time scale until the first $P_n\ge2$ are
$$
   u_{i+1}=u_i+\rho_i,\qquad \rho_i=u_i^2+\epsilon^2,\qquad
   n=\pi/\epsilon+O(1).
$$
Indeed $\rho_{i+1}/\rho_i=1+2u_i+\rho_i$ is bounded above and away from zero through the last step. Integration of $du/(u^2+\epsilon^2)$ over the step gives $1-u_i+O(\rho_i)$ by substituting $u=u_i+t\rho_i$, $0\le t\le1$. Also $\tfrac12\log(\rho_{i+1}/\rho_i)=u_i+O(\rho_i)$ and $\sum_{i<n}\rho_i=O(1)$. Summing gives the estimate for $n$, and at an intermediate time $h<n$ the same integral up to $u_h$ is $h+O(1+\log(1/\epsilon))$. Evaluating it by arctangents proves the first limit at $0<y<\pi^2$. For $y=0$ the reciprocal of $-u_i$ grows by $1+o(1)$ per step. Monotonicity in $y$ gives compact uniformity. At $y>\pi^2$, $P_h(c_h(y))$ grows at least doubly exponentially in $h$ for each fixed such $y$. Finally
$$
  \log_2 G(1/4+\epsilon^2)=-\pi/\epsilon+O(1),
  \qquad h^2(\Psi(t_h^2)-1/4)\longrightarrow \pi^2/\lambda^2          \tag{6}
$$
since the final $P_n$ lies in a fixed bounded interval with lower endpoint two and the dynamical height there is bounded above and below by positive constants.

For the second limit it suffices to use real negative $z=-s^2$, $s>0$. Indeed on the slit plane the scaled functions omit $(-\infty,0]$. This follows from the signs of the imaginary parts and from $Z_c(t)>1/2$ for real $c<1/4$, by the backward roots. Thus Montel's theorem and uniqueness of analytic continuation apply once the limits are known on this ray.

Set $b=s/h$. Start at $Z_{c_h(z)}(t_h^{2^N})-1/2$ with $N=\lceil-\log_2\log t_h\rceil$. This is bounded above and bounded below by a fixed positive constant for large $h$, since $t_h^{2^N}\in[e,e^2]$ and the maps vary continuously there. Write $v_j$ for the result after $j$ inverse steps in the centered coordinate. We have
$$
 v_{j-1}=v_j+v_j^2-b^2,\qquad
 L_j=\frac{v_j-b}{v_j+b},\qquad
        \frac{L_j}{L_{j-1}}=\frac{1+v_j-b}{1+v_j+b}.
$$
Here $v_j>b$ and the sequence decreases. While $v_j\ge2b$, $1/v_j-1/v_{j-1}$ is bounded below by a positive constant. Hence $\sum_{j\le N} v_j=O(1+\log N+Nb)$. If $N/h\to\lambda<\infty$, taking logarithms gives $L_N\to e^{-2s\lambda}$. If $N/h\to\infty$ the ratio bound $1-c b$ for a fixed $c>0$ gives $L_N\to0$. This proves (5).

## 3. Reading the boundary measures

We use a simple fact about nonnegative harmonic functions in the upper half-plane. Local uniform convergence implies vague convergence of their boundary measures, in the normalization with density $u(x+i0)/\pi$ wherever boundary values extend continuously. Indeed map to the disk by $w=(z-i)/(z+i)$. The measures of $u(rw)$ on $|w|=1$ against normalized arclength have total mass $u(i)$, and their Fourier coefficients have unique limits by the harmonic power series. This gives the representing measure by compactness and the Poisson formula. Locally uniform convergence implies convergence of all its Fourier coefficients by evaluating on a fixed smaller circle, so also weak convergence. Transform the measure back on the finite line and multiply by $1+x^2$. This gives the stated normalization and ignores any mass at infinity. In particular the function $-\Im[R/(z-b)]$ with $b$ real and $R>0$ gives a mass $R$ at $b$. Bounded harmonic functions have absolutely continuous boundary measure by the same construction.

First use
$$
      u_h(z)=\arg\left(m-h\big(Z_{c_h(z)}(t_h)-1/2\big)\right)
                       \quad (m\in\mathbb R).
$$
These are between zero and $\pi$ and converge to $\arg(m-A_\lambda(z))$. On the cut in the scaled $y$ coordinate the boundary values are exactly the positive angles from (4) with $P_h$ replaced by $1/2+m/h$. We can replace $m$ by $h(P_h(c_h(y))-1/2)$ on any compact interval inside $(\pi^2/\lambda^2,\pi^2)$. Indeed partition the interval, sandwich between constant values just outside the range of $p$ on each piece by monotonicity of the argument in $m$, and refine. For finite $\lambda$ the limiting densities are indicators of $m<A_\lambda(y)$, where
$$
                    A_\lambda(y)=\sqrt y\cot(\lambda\sqrt y).
$$
The ambiguous points after substitution of $p(y)$ are discrete. For infinite $\lambda$ use $A_\infty(y+i0)=-i\sqrt y$ and the limiting density is continuous in $m$.

There is no loss at the integration boundaries. The angles are bounded by $\pi$, (6) locates the lower endpoint and for $y\ge\pi^2+\delta$ on the portion $x=c_h(y)\le4$ the double exponential lower bound for $P_h$ is uniform by monotonicity. For $x\ge4$, $P_h(x)\ge x^D$ and $|W(x,t_h)|\le C\sqrt x$, so this tail is negligible even after multiplying by any fixed power of $h$. These bounds give (2) also for the moving $t_h$ of §2. In fact, writing $s=\sqrt y$, the region of density one is precisely
$$
         k\pi/\lambda<s<(k+1)\pi/(\lambda+1),
                  \qquad k=1,2,\ldots,\quad k<\lambda .
$$
For $\lambda=\infty$ the density is $(\pi-s)/\pi$ on $0<s<\pi$. Thus
$$
                       H(\infty)=\pi^2/3 .                            \tag{7}
$$

The negative argument gives a different order of magnitude. For $\lambda\in(0,\infty]\setminus\mathbb N$ we get
$$
   \boxed{\displaystyle
     h^3 T_D(-t_h)\ \longrightarrow\
      L(\lambda)=\frac{2\pi^2}{\lambda^3}\sum_{1\le k<\lambda} k^2,\qquad
                      L(\infty)=\frac{2\pi^2}{3}.}                    \tag{8}
$$
Indeed apply the same harmonic argument to
$$
     -h\arg(1/2+Z_{c_h(z)}(t_h)),\qquad -h\Im Z_{c_h(z)}(t_h).
$$
Both converge to $-\Im A_\lambda$. Both boundary measures vanish below the actual cut. When $\lambda$ is finite the limiting measure on the positive real axis consists exactly of masses $2\pi^2 k^2/\lambda^3$ at $(k\pi/\lambda)^2$, $k\ge1$, by taking the residues of $\sqrt z\cot(\lambda\sqrt z)$. For infinite $\lambda$ the limiting measure has density $\sqrt y/\pi$ on the positive line. There is no atom at zero in either case.

The desired integrand uses $P_h$ in place of $1/2$ in the first argument. On $0\le y\le\pi^2-\delta$ its difference after multiplying by $h$ is bounded by
$$
       16\left|P_h(c_h(y))-1/2\right|\,h|\Im W(c_h(y),t_h)|
$$
by differentiating the argument and using $P_h(x)\ge1/4$, $\Re W\ge0$. Its integral tends to zero by the second measure bound. On $|y-\pi^2|\le\delta$ the integrand has magnitude at most $4h|\Im W|$ and there is no limiting atom at $\pi^2$ for the indicated $\lambda$. The rest is negligible by the same estimate at infinity. This proves (8). At an integer $\lambda=k\ge1$ the scaled values are bounded and lie between $L(k-)$ and $L(k+)$ in the limit. For the upper bound one can use $P_h(c_h(y))\ge P_h(1/4)=1/2-O(1/h)$ on the entire interval and monotonicity in $P_h$ of the magnitude of the angle.

## 4. The endpoint and the individual energy classes

For each fixed $D$ the Abel limits $T_D(\pm1)$ exist. In fact for fixed $x>1/4$ the upper boundary value $W(x,t)$ tends to $b=1/2-i\sqrt{x-1/4}$ as $t\downarrow1$. To see this choose $1<r<\Psi^{-1}(x)^{1/2}$ and first arrange $t^{2^N}\in[\sqrt r,r]$. The values there lie in a compact subset of the lower half-plane. The remaining $N$ inverse steps iterate the holomorphic self-map $u\mapsto\sqrt{u-x}$ of the lower half-plane. Its fixed point $b$ is interior with multiplier of modulus $1/(2\sqrt x)<1$, so Schwarz's lemma after conjugation gives locally uniform convergence. Dominated convergence in (4) now gives the formula with lower limit $1/4$ and $W=b$. The conclusions (7) and (8) at $\lambda=\infty$ give
$$
              -h^2 T_D(1)\longrightarrow\pi^2/3,\qquad
               h^3 T_D(-1)\longrightarrow 2\pi^2/3                     \tag{9}
$$
by choosing each $t_h$ sufficiently close to one.

For $u>0$ set
$$
 f_h(u)=\frac{T_D(e^u)-T_D(-e^u)}2
          =D\sum_{q\ {\rm odd}} b_{Dq} e^{-qu}.
$$
The odd indices have the estimate
$$
  \int_0^\infty u|f'_h(u)|^2\,du
       \le\frac{D^2}2\sum_{q\ {\rm odd}}q b_{Dq}^2=\frac D2 e_h .        \tag{10}
$$
Indeed the Gram matrix of the functions $\sqrt q\,e^{-qu}$ for the measure $u\,du$ is $\sqrt{pq}/(p+q)^2$. Its Schur bound with weights $q^{-1/2}$ is at most $1/2$, since
$$
        \sum_{q\ {\rm odd}}\frac{p}{(p+q)^2}
             \le\frac12\int_0^\infty\frac{p}{(p+x)^2}\,dx
$$
by the midpoint inequality for convex functions. Apply this first to finite sums and use Fatou. The full energy is finite by the area theorem.

The functions $\lambda\mapsto h^2 f_h(2^{-\lambda h})$ tend to $-H(\lambda)/2$ on $\lambda>0$ by (2) and (8), including the bounded estimates at integers. The integrals over the entire line of their squared derivatives are equal to
$$
            h^5\log 2\int_0^\infty u|f_h'(u)|^2\,du
                      \le\frac{\log 2}2 h^5 D e_h .
$$
On any finite partition in $(0,\infty)$ an integral of a squared derivative bounds from below the sum of the squared increments divided by the interval lengths. Take the lower limit and then refine the partition on each consecutive unit interval. This proves (3) since $H$ is continuous and piecewise smooth, nonconstant on $(1,2)$ and $H'=O(\lambda^{-1})$ at infinity by cancellation of the two leading sums of squares.

For example, the single interval $[1,2]$ already gives the explicit bound
$$
          \liminf_{h\to\infty} 2^h h^5 e_h
                         \ \ge\ \frac{49\pi^4}{2592\log2}.
$$
The inequality comes from testing the trace only on a line. Its full norm has contributions from other directions.


## 5. A test for a positive geometric representation

Set $\tau_h=\sum_{2^h\mid n} n b_n^2$ for $h\ge0$. Then
$$
              \boxed{\displaystyle
       \tau_1^2-\tau_0\tau_2\ \ge\ \tau_0/128>0.}                     \tag{11}
$$
In particular there is no real positive measure $\nu$ such that $\tau_h=\int x^h\,d\nu(x)$ for all $h$. Even the first three values violate Cauchy–Schwarz. This also excludes $\tau_h=\|A^h v\|^2$ for a bounded normal operator $A$, by the spectral theorem.

Indeed $P_3(\Psi(w))=w^8+O(w^{-7})$ by the dynamical chart or the [dyadic Faber identity](DyadicEnergy.md#3-the-contradiction). Equating coefficients from degree seven through degree one gives
$$
 \Psi(w)=w-\frac12+\frac1{8w}-\frac1{4w^2}+\frac{15}{128w^3}
                     -\frac{47}{1024w^5}-\frac1{16w^6}+O(w^{-7}).
$$
Hence $e_1=\tau_1-\tau_2\ge2b_2^2+6b_6^2=19/128$. The main cardioid $c=u/2-u^2/4$ and the period-two disk $|c+1|<1/4$ are disjoint and have combined area $7\pi/16$. Thus $\tau_0\le9/16$ and
$$
      \tau_1^2-\tau_0\tau_2=(\tau_1-\tau_0/2)^2
                          +\tau_0(e_1-\tau_0/4)\ge\tau_0/128.
$$
This rules out a particular way to recover the full area from positive geometric data. It leaves open identities using signed sums, nonlinear recursions, or only later classes.
