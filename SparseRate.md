# Exponential decay between logarithmic and proportional scales

Informal mathematics, Dec 27, 2026. Use $A,Q,\Lambda,R_{n,k}$ as in [ExteriorTrace](ExteriorTrace.md). Define
$$
    X(z)=\int_M |z-y|^{-2}dm(y),\qquad
    b=\min_{\partial M} X,\qquad
    B=\mathop{\rm ess\,inf}_{\xi\sim\mu}X(\xi)
$$
where $\mu$ is harmonic measure from infinity. Then $0<b\le B<\infty$ by lower semicontinuity and the measurable depth theorem in ExteriorTrace §1.

Suppose $n/k\to\infty$ and $k/\log n\to\infty$. Write
$$
  H=\log(1/(1-x)),\qquad \frac{x}{(1-x)H}=\frac nk,\qquad
           \delta=1-x,\quad r=\sqrt x,\qquad \lambda=k/H.
$$
Here $0<x<1$ is unique, $H\sim\log(n/k)$ and $\lambda\to\infty$. We show
$$
 \boxed{\qquad b\ \le\ \liminf\frac{-\log R_{n,k}}{\lambda}
      \ \le\ \limsup\frac{-\log R_{n,k}}{\lambda}\ \le B .\qquad}      \tag{1}
$$
In particular the correct order is $k/\log(n/k)$. The constant $B$ is attained on a sequence. The proof allows arbitrarily slow divergence of $\lambda$ and no uniform rate of radial convergence at regular boundary points.

## 1. Controlling angular separation

Take $|u|=|v|=1$, $u/v=e^{it}$, $-\pi\le t\le\pi$. Set $X_u=A(ru,ru)$, $X_v=A(rv,rv)$ and
$$
     h=\log\frac{|1-xe^{it}|}{\delta}
       =\frac12\log\left(1+\frac{4x\sin^2(t/2)}{\delta^2}\right).
$$
Uniformly as $\delta\downarrow0$,
$$
  |\Lambda(ru,rv)|\le H-h/2,\qquad
  |Q(ru,rv)|\le H-\max\left(\frac{X_u+X_v}2,\frac h4\right).        \tag{2}
$$
Indeed $\Re\Lambda=H-h$ and $(\Im\Lambda)^2\le C h$, since the argument is bounded and is $O(|t|/\delta)$ for small $|t|/\delta$. Also $h\le H+\log2$. Squaring proves the first bound for large $H$. For the second use both positive kernels. Cauchy–Schwarz gives the bound $H-(X_u+X_v)/2$ from $Q$, and the bound $H-h/2+(X_u+X_v)/2$ from $\Lambda-A$. Their average proves the other bound.

In particular for each fixed $\alpha>0$ and $T\ge0$,
$$
 \int_{|t|\ge T\delta}\exp(-\alpha\lambda h)\,dt
       \ \le\ C_\alpha\frac{\delta}{\sqrt{\lambda}}
                      (1+cT^2)^{-\alpha\lambda/4}                    \tag{3}
$$
for large $\lambda$, using $h\ge\frac12\log(1+ct^2/\delta^2)$ with $c>0$. Use half the exponent for the tail and integrate the remaining power on the line, by the beta integral.

For the denominator $D_{n,k}=(\Lambda^k)_{nn}$,
$$
              D_{n,k}x^n\sim\frac{H^k\delta}{\sqrt{2\pi\lambda}}.   \tag{4}
$$
In the coefficient integral set $t=\delta y$. On a fixed small complex disk about $y=0$,
$$
     \log\frac1{1-xe^{i\delta y}}=H-\log(1-iy)+o(1)
$$
locally uniformly, also after differentiation. The normalized phase
$$
     H\log\left(\frac{\log(1/(1-xe^{i\delta y}))}{H}\right)-ixy
$$
has zero value and derivative at zero, and second derivative tending to $-1$. Its multiplier is $\lambda$ since $n\delta=\lambda x$. Scaling $y$ by $\lambda^{-1/2}$ gives the Gaussian integral. The bounds (2)–(3) apply on the complement.

Every cluster point of $\Psi(1/(ru))$ as $r\uparrow1$ is on the boundary, even with $u$ varying. Thus $X_u\ge b-o(1)$ uniformly. For any $0<\epsilon<1$ use (2) in the double coefficient integral, with the maximum bounded below by
$(1-\epsilon)(b-o(1))+\epsilon h/4$. Integration and (3)–(4) give
$$
       R_{n,k}\le C_\epsilon
                   \exp(-\lambda(1-\epsilon)(b-o(1))).
$$
This proves the lower bound on the negative logarithmic rate.

## 2. A scalar coefficient on each good ray

Fix $\epsilon>0$. Choose a set $U$ of positive angular measure with the uniform estimates of ExteriorTrace §1, on which $\xi=\Psi(\bar u)$ satisfies
$X(\xi)\le B+\epsilon$. With $u\in U$ put
$$
                F_u(y)=Q(ru e^{i\delta y},ru).
$$
For bounded $y$ in compact subsets of $\Im y>-1/2$, uniformly in this set of angles,
$$
           F_u(y)=H-\log(1-iy)-X(\xi)+o(1).                         \tag{5}
$$
The expansion of $\Lambda$ is direct. To treat $A$, the functions
$x'\mapsto(\Psi(1/(ru))-x')^{-1}$ have uniformly bounded $L^p(M,dm)$ norms for some $p>2$, by ExteriorTrace (4). Their partners evaluated at $ru e^{i\delta y}$ have uniformly bounded $L^q$ norms for every fixed $q<2$, by local integrability on the plane and boundedness of $M$. Choose $1/p+1/q<1$. Both external points approach $\xi$ uniformly. For the second, use the derivative bound at the first from ExteriorTrace (3) and distortion on a chain of disks at distance comparable to $\delta$ from the circle. The products thus converge in integral uniformly, by discarding a disk of small fixed radius about $\xi$ by Hölder and then using uniform convergence outside it. This gives (5) with all derivatives on smaller compact sets.

For the following angular integral the resulting estimate is
$$
 \left|\int Q(ru e^{it},ru)^k e^{-int}\frac{dt}{2\pi}\right|
    =H^k\frac{\delta}{\sqrt{2\pi\lambda}}\,
                \exp\big(-\lambda(X(\xi)+o(1))\big).                \tag{6}
$$
Here and below angular integration is over a full circle, unless restricted.

To check (6), (2)–(3) dispose of $|t|\ge T\delta$ with a bound $O(H^k\delta\exp(-\lambda(B+2\epsilon+1))/\sqrt\lambda)$ for fixed sufficiently large $T$. At $|t|\le T\delta$ use $t=\delta y$ and the analytic phase
$$
     \phi_u(y)=H\log(F_u(y)/H)-ixy
                 =-X(\xi)-\log(1-iy)-iy+o(1).
$$
This phase converges with derivatives in the indicated sense. Its limiting real part on the real interval $[-T,T]$ has unique maximum at zero. The actual phase has a complex critical point $y_u=o(1)$ near zero by the simple derivative zero of the limiting phase. Translate the central part of the segment through $y_u$, keeping it horizontal, with short connectors at the ends of that part. The real part on the rest has a fixed gap below the maximum, by (5). On the translated segment the second derivative of the real part is bounded above by $-1/2$ if the segment was chosen small, and $\phi_u''(y_u)\to-1$. The Gaussian integral after scaling the horizontal displacement by $\lambda^{-1/2}$ gives the leading factor $\delta e^{\lambda\phi_u(y_u)}/\sqrt{2\pi\lambda}$ relative to $H^k$, with relative error $o(1)$ uniform on $U$. This proves (6). The translation is needed since $\lambda$ can grow much faster than the reciprocal of the error in (5).

## 3. Combining enough rays

Let $g(s)=(\sqrt j\sum_{i\ge1}G_{ij}s^i)_{j\ge1}$, with $Q(s,t)=\langle g(s),g(t)\rangle$. Write
$$
     W_n=[s^n]g(s)^{\otimes k},\qquad
     V_u=g(ru)^{\otimes k}/(H-X_u)^{k/2}.
$$
The squared norm of $W_n$ is $(Q^k)_{nn}$ and each $V_u$ is a unit vector. On $U$, (6) gives
$$
     x^n|\langle W_n,V_u\rangle|^2
           = H^k\frac{\delta^2}{2\pi\lambda}
                  \exp(-\lambda(X(\xi)+o(1)))                       \tag{7}
$$
since $X_u=X(\xi)+o(1)$ and $|\langle W_n,g(ru)^{\otimes k}\rangle|r^n$ equals the modulus in (6).

The vectors $V_u$ are sufficiently close to orthogonal in the following precise sense. For every vector $W$,
$$
             \int_U|\langle W,V_u\rangle|^2d\omega(u)
                      \le C_U\delta \|W\|^2,\qquad
                 d\omega(e^{it})=dt/(2\pi).                         \tag{8}
$$
Indeed their Gram kernel has modulus at most one when $|t|\le T\delta$ for the angular difference $t$. On the complement (2) bounds its modulus by $\exp(\lambda(B+2\epsilon-h/4))$ for large $n$. Using (3) with large enough $T$, its integral in either variable is $O(\delta)$. Schur's test proves (8), by applying it to the analysis operator times its adjoint.

Integrating (7), applying (8) and dividing by (4) gives
$$
               R_{n,k}\ge c_U \lambda^{-1/2}
                           e^{-\lambda(B+\epsilon+o(1))}.
$$
In this step it is essential to recover one factor $1/\delta$. A single projection would leave an extra factor $\delta$, which can be exponentially smaller than the quantity being estimated. This proves (1) by sending $\epsilon\downarrow0$.

## 4. Sharpness at one end

For the Laplace transform $L$ of ExteriorTrace (10),
$-\log L(t)/t\to B$ as $t\to\infty$, by restriction to any sublevel $X<B+\epsilon$ of positive harmonic measure. For each fixed positive integer $j$, take $k=\lfloor j\log n\rfloor$ and send $n\to\infty$. The coefficient law gives $R_{n,k}\to L(j)>0$, and $k/H\to j$. Taking $n$ sufficiently large for each successive $j$ proves that the upper endpoint in (1) is achieved along a sequence.

Also $R_{n,k}^{1/k}\to1$ whenever $k=o(n)$, by (1) and the logarithmic law on the other subsequences. At the opposite endpoint $n-k=o(k)$ the limit is $1-a$, where $a=m(M)$. Thus the entire sparse range has lost the area at the scale of the $k$-th root. [The negative tip](HarmonicTip.md) gives the additional inequality $B\le X(-2)$. We have not shown $b=B$ or evaluated either constant.
