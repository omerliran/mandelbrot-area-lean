# The roots of the weighted derivative inside each attracting component

Informal argument for review, 30 December 2026. Use the polynomials of [ClockTrace](ClockTrace.md),
$$
 \begin{aligned}
 &P_0=c,\quad P_{j+1}=P_j^2+c,\quad D_0=1,\quad D_{j+1}=2P_j D_j,\\
 &Q_0=1,\quad Q_{j+1}(t,c)=2P_jQ_j(t,c)+t^{j+1},\qquad
 S_n(t,c)=Q_n(t,c)/D_n(c)=\sum_{j=0}^n t^j/D_j(c).
 \end{aligned}
$$
At $t=0,1,2$ we recover $D_n,P'_n,2^nP_n/c$, respectively. The prime on $P_n$ is the derivative in the parameter. Write $dm=dA/\pi$ and $a=m(M)$. For each component $H$ with an attracting cycle use its least period $p=p_H$, multiplier $\lambda$, center $b=b_H$ and inverse multiplier chart
$$
                  g_H(w)=b+\sum_{j\ge1}u_{H,j}w^j.
$$
Use $a_H=m(H)$ and $m_H=\lfloor n/p_H\rfloor$. We use the usual [chart facts](PeriodTrace.md#2-all-the-weak-multipliers-together) and the [joint Lean result](swarm/exceptional/ZeroExceptional.lean) that $\sum_H a_H=a$. The root statements here do not need that last equality.

## 1. Confinement and the signed sums

For a sufficiently large absolute constant $C$ put
$$
     \delta_n=C\log^2(n+2)/n,\quad r_n=1-\delta_n,\quad R_n=1-2\delta_n
$$
and take $n$ large enough that $R_n>0$. For every $|t|\le r_n$, **all** $2^n-1$ parameter roots of $Q_n(t,\cdot)$ belong to attracting components. Exactly $m_H$ lie in $H$, with multiplicities.

Given a holomorphic function $h$ on $H$ form
$$
 \begin{aligned}
 B_{H,n}^h(t)&=m_H h(b)-\sum_{\alpha\in H:\ Q_n(t,\alpha)=0} h(\alpha),\\
 G_H^h(t)&=h(g_H(t^p))-h(b).
 \end{aligned}
$$
These functions are holomorphic on the disk of confinement. We have the exact jet and the estimate
$$
 \boxed{\begin{aligned}
       B_{H,n}^h(t)&=G_H^h(t)+O(t^{n+1})\quad(t\to0),\\
 \frac1p\int_{|t|<R_n}|(B_{H,n}^h-G_H^h)'|^2\,dm(t)
      &\le (1+n/p)^2(R_n/r_n)^{2n+2}
                    \int_H |h'|^2\,dm .
 \end{aligned}}                                                     \tag{1}
$$
Thus even when the individual roots cannot be labeled holomorphically the sum has prescribed coefficients. One may use a different $h$ on each component. In particular with $h(c)=c$, writing $B_{H,n}=B_{H,n}^h$,
$$
 \boxed{\displaystyle \sum_{p_H\le n}
        \frac1{p_H}\int_{|t|<R_n}|B_{H,n}'(t)|^2\,dm(t)
                       \longrightarrow a.}                           \tag{2}
$$
The small error in (1) concerns a comparison at the **same radius** $R_n$. The error from discarding $R_n<|t|<1$ in (2) has a different source. Neither (1) nor (2) supplies a finite value for $a$.

## 2. Counting even when the roots collide

On $\partial H$ there is no attracting cycle. Thus [Cubic](Cubic.md) and [ReciprocalBounds (1)](ReciprocalBounds.md) give, for $|t|\le1-\delta$ and $S=\sum_{j\ge0} t^j/D_j$,
$$
       |S-S_n|\le C_1\delta^{-4} e^{-n\delta/2},\qquad
       |S|\ge e^{-C_2\log^2(2/\delta)} .
$$
For $\delta=\delta_n$ the error is smaller than half the lower bound. There is no zero of $Q_n$ on any component boundary, throughout the homotopy from zero in the time disk. Its degree $2^n-1$ and leading coefficient $2^n$ in $c$ are constant.

At zero the roots are those of $D_n$. Each $P_j$ has simple roots since it is monic integral with derivative equal to one modulo two. Its roots are precisely the centers of periods dividing $j+1$. This proves the count at zero, hence throughout by continuity of the root multiset. The counts already exhaust the degree. Keeping the numerator in this argument avoids any problem at a simultaneous zero of the numerator and denominator.

Locally in $t$, enclose the roots in $H$ by finitely many small disjoint circles in $H$, avoiding all roots and the center on the circles. Integration against $h(c)\partial_c\log Q_n(t,c)$ gives the sum in (1), before subtracting from $m_H h(b)$. This proves holomorphy including at collisions.

For small $t$ use just one circle around the center. On that circle, through order $n$ in $t$, the logarithmic derivative of $S_n$ agrees with the logarithmic derivative of
$$
                 S(t,c)=\frac{\lambda(c)}{\lambda(c)-t^p} T(t,c).
$$
Here $T$ is the [regularized series of OrbitPhase](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle), holomorphic and zero-free on $\mathbb D\times H$. For small nonzero $t$, the last expression has a zero at $b$ and a pole at $g_H(t^p)$, both simple and inside the circle. Integrating the two logarithmic derivatives against $h(c)\,dc/(2\pi i)$ therefore compares $-B_{H,n}^h$ with $-G_H^h$. This proves the first line of (1), including the empty group $p>n$.

## 3. The degree in time bounds the error

The discriminant in $c$ is nonzero as a polynomial in $t$, since at $t=2$ the roots of $P_n/c$ are simple. Away from finitely many times take local root functions $\alpha(t)$, and apply Cauchy–Schwarz to the derivative of the sum. The area formula gives
$$
 \begin{aligned}
 \int_{|t|<r_n}|(B_{H,n}^h)'|^2\,dm(t)
 &\le m_H\int_{|t|<r_n}\sum_{\alpha\in H}|h'(\alpha(t))\alpha'(t)|^2\,dm(t)\\
 &\le m_H n \int_H |h'(c)|^2\,dm(c).
 \end{aligned}
$$
Indeed subdivide the regular time set measurably into subsets admitting the local labels. Each parameter is covered at most $n$ times since $Q_n$ is monic of degree $n$ in time. The finitely many omitted times do not affect the integral.

The integral for $|(G_H^h)'|^2$ over the whole unit disk is $p\int_H |h'|^2\,dm$ by change of variables. By Taylor orthogonality the squared derivative norm on the disk of radius $r$ is $\sum_{j\ge1}j|d_j|^2 r^{2j}$ for coefficients $d_j$. The difference in (1) starts at order $n+1$. The triangle inequality at $r_n$ followed by restriction to $R_n$ gives (1) since $\sqrt{m_H n/p}\le n/p$.

Sum the bound for $h(c)=c$. The squared error in the direct sum with weights $1/p$ is at most $(1+n)^2 e^{-2(n+1)\delta_n}a$. The corresponding squared norm of the $G_H^h$ is
$$
           \sum_{H,j\ge1}j |u_{H,j}|^2 R_n^{2p_H j}\longrightarrow a.
$$
This proves (2).

## 4. The cusp obstructs full confinement

The disk of confinement cannot be taken at distance $o(\log n/n)$ from the unit circle. To see this use the parabolic parameter $c=1/4$ and set $v_j=1/2-P_j(c)$ and $a_j=1/D_j(c)$. Then
$$
      v_0=1/4,\quad v_{j+1}=v_j-v_j^2,\quad
      a_{j+1}=a_j/(1-2v_j).
$$
The increment of $1/v_j$ is $1/(1-v_j)$, giving first $v_j\le1/(j+4)$ and then $1/v_j=j+O(\log(j+2))$. Thus $a_j\sim A j^2$ with $0<A<\infty$, since the log increments differ from $2/(j+1)$ by a summable sequence. With $\Delta$ the forward difference,
$$
     \Delta a_j=\frac{2v_j a_j}{1-2v_j},\qquad
     \Delta^2 a_j=\frac{2v_j^2 a_j}{1-2v_j+2v_j^2}.
$$
The second differences decrease after the first step. With $v=v_j$ their successive ratio is
$$
      \frac{(1-v)^2(1-2v+2v^2)}
        {(1-2v)(1-2v+4v^2-4v^3+2v^4)}.
$$
The denominator minus the numerator is $v^2(1-6v+8v^2-4v^3)$, positive for $0<v\le3/16$ since the cubic is decreasing and positive at $3/16$. Also $v_j^2 a_j$ increases to $A$ by its ratio $(1-v_j)^2/(1-2v_j)>1$, so $A\ge1/16$ and $\Delta^2 a_j\to2A$. The first two second differences are $1/5$ and $18/89$. Thus $\sum_{j\ge0}|\Delta^3 a_j|\le36/89-1/5-2A<1/5$, and
$$
     G(t)=(1-t)^3 S(t,1/4)=1-t+\tfrac15t^2+
                  \sum_{j\ge0}\Delta^3 a_j\,t^{j+3}
$$
is continuous on the closed disk with $G(-1)>0$ and no zeros on the circle. Indeed $1-t+t^2/5$ has both roots real and larger than one and has minimum modulus $1/5$ there.

Let $N=n+1$, and take $N$th roots of unity $\xi_N$ with limit $\xi$. Assume $n|1-\xi_N|\to\infty$ and put $L_N=n|1-\xi_N|$. For bounded complex $u$ put $t=\xi_N\exp((-2\log L_N+u)/N)$, which is inside the disk eventually. Three differences of the tail give
$$
 \begin{aligned}
     (1-t)^3(S-S_n)(t,1/4)
       =t^N\left(a_N(1-t)^2+t(1-t)\Delta a_N+t^2\Delta^2 a_N+
                    \sum_{j\ge0} t^{j+3}\Delta^3 a_{N+j}\right).
 \end{aligned}
$$
Pass to sequences for which $(1-\xi_N)/|1-\xi_N|\to\omega$. We have $(1-t)/(1-\xi_N)\to1$, $\Delta a_N=O(n)$ and $\Delta^2 a_N=O(1)$. Thus locally uniformly in $u$,
$$
              (1-t)^3 S_n(t,1/4)\longrightarrow
                             G(\xi)-A\omega^2 e^u .
$$
The limit has simple zeros, so for any $u_0$ with $e^{u_0}=G(\xi)/(A\omega^2)$ there are times
$$
      t_n=\xi_N\exp((-2\log L_N+u_0+o(1))/N),
                           \qquad Q_n(t_n,1/4)=0.                   \tag{3}
$$

Taking $\xi_N$ nearest to $-1$ gives $|t_n|=\exp((-2\log n+O(1))/N)$. For odd $n$ the zero can be taken negative real by conjugation and uniqueness of the nearby solution with real limiting $u_0$. Since $1/4$ is parabolic this gives the claimed obstruction. There are also times tending to **positive one** with a crossing at this same parameter. For example, take $\xi_N=\exp(2\pi i\lfloor N/\log N\rfloor/N)$. The leading radial deficit is still $2\log n/n$ in the sense of asymptotic equivalence. These complex times do not settle confinement along the positive real interval itself.

The [pointwise comparison of squared root moduli](ClockRadial.md) works throughout the smaller guaranteed disk. It uses a separate analytic estimate for the roots deep inside the components.
