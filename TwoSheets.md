# Two fixed-point choices and a common tridiagonal matrix

Informal proof, 29 December 2026. Let $m\ge2$, $L=2^{m-1}$, $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$, $P=P_{m-1}$. Set
$$
      c(s)=\frac{1-s^2}4,\quad
       \alpha=\frac{1-s}2,\quad\beta=\frac{1+s}2,\quad
       G(s)=1+2P(c(s)),\qquad \kappa=2\cdot4^{-L}.
$$
Here $G$ denotes a polynomial. Use the coordinate $s=\sqrt{1-4c}$ with $\Re s>0$ off $[1/4,\infty)$. Factor
$$
               G(s)+s=\kappa\,U(s)V(-s)                            \tag{1}
$$
with $U,V$ real monic of degree $L$ and all their roots in $\Re s>0$. This is possible by the right half-plane count of [DyadicGrid §2](DyadicGrid.md#2-every-root-on-the-chosen-side-occurs), since $G(it)>0$ on the imaginary axis. Write $u_i,v_i$ for the roots of $U,V$, including $v_i=1$ for the zero parameter. On the right, $c(u_i)$ are the parameters at the odd dyadic angles. Both lists are in $M$, because one of $-\alpha,-\beta$ is attained by $P$ and the next critical iterate is fixed. In particular $|u_i|,|v_i|\le3$.

The two spectra have real tridiagonal realizations agreeing except at the last edge. Holomorphic power sums admit a closed summation over every depth. Ordinary mixed matrix traces can be summed too, but they do not give the mixed products of eigenvalues.

## 1. The ratio in the right half plane

Let
$$
        H(s)=\frac{U(-s)}{V(-s)},\qquad
              \theta_m(t)=\arctan\frac{t}{G(it)}\quad(t>0).
$$
Then
$$
 \begin{aligned}
  \log H(s)&=\frac2\pi\int_0^\infty\frac{t\,\theta_m(t)}{s^2+t^2}\,dt,\\
  H(s)-1&=\frac{2}{\pi\kappa}\int_0^\infty
              \frac{t^2\,dt}{(s^2+t^2)|V(it)|^2},\\
  1-\frac1{H(s)}&=\frac{2}{\pi\kappa}\int_0^\infty
              \frac{t^2\,dt}{(s^2+t^2)|U(it)|^2}.
 \end{aligned}                                                       \tag{2}
$$
Indeed $H(it)=(G(it)-it)/(\kappa|V(it)|^2)$ by (1), and $1/H(it)=(G(it)+it)/(\kappa|U(it)|^2)$. Apply Cauchy's formula in the variable $s^2$ with the negative real slit. The three functions on the left are holomorphic there, tend to zero at infinity, have conjugate boundary values and are bounded at zero. The logarithm is the branch vanishing at infinity by continuity, since the real part of $H(it)$ stays positive.

In particular if $p_j=\sum_i(u_i^j-v_i^j)$,
$$
 p_{2k}=\frac{4k(-1)^k}\pi\int_0^\infty t^{2k-1}\theta_m(t)\,dt
       \quad(1\le k<L),\qquad
            p_j=0\quad(j\text{ odd},\ 1\le j<2L-1).                \tag{3}
$$
For even powers expand $\log H$ through the indicated orders on the positive ray. The required moments converge by $\theta_m(t)=O_m(t^{1-2L})$. For odd powers use
$$
        \frac{H(-s)}{H(s)}=\frac{G(s)+s}{G(s)-s}
                         =1+O_m(s^{1-2L})                           \tag{4}
$$
as an identity near infinity.

## 2. Evolving just one edge

There are real matrices $X_\pm=\rho e_1e_1^\mathsf{T}+J_\pm$ with $\rho>0$, $J_\pm$ skew tridiagonal of order $L$, positive upper edge entries $a_{k,\pm}$ and
$$
         \det(sI-X_+)=U(s),\quad\det(sI-X_-)=V(s),\quad
              a_{k,+}=a_{k,-}\quad(1\le k\le L-2).                 \tag{5}
$$
For $W=U,V$, set $B(s)=W(s)/W(-s)$ and $R(s)=(1-B(s))/(1+B(s))$. The even degree gives a product of factors $(s-z)/(s+\bar z)$ for the right roots $z$. Thus $B$ maps the right half plane into the disk. Along the imaginary axis its argument decreases at rate $\sum_z 2\Re z/|it-z|^2$ with total decrease $2\pi L$. There are exactly $L$ simple poles of $R$ where $B(it)=-1$, with positive real residues by this derivative. The function $R$ is odd and zero at infinity. Write its partial fractions as
$$
                       R(s)=\rho\sum_t\omega_t/(s-it)
$$
with symmetric positive probability weights $\omega_t$. In their orthonormal polynomial basis multiplication by $t$ is symmetric tridiagonal with positive off-diagonal entries and zero diagonal, by orthogonality, positive leading coefficients and parity. A diagonal phase change fixing $e_1$ turns multiplication by $it$ into the specified skew matrix $J$. Therefore $R(s)=\rho e_1^\mathsf{T}(sI-J)^{-1}e_1$. The determinant formula for a rank-one change gives
$$
             B(s)=\frac{\det(sI-J-\rho e_1 e_1^\mathsf{T})}
                           {\det(sI-J+\rho e_1 e_1^\mathsf{T})}.
$$
There is no cancellation since $B$ has degree $L$, proving the desired characteristic polynomials.

The two functions $R$ differ by $O_m(s^{1-2L})$ at infinity by (4). Thus $\rho$ and the moments of orders zero through $2L-3$ agree. Orthogonalization agrees through degree $L-2$, giving (5). Now put
$$
 \delta_m=a_{L-1,+}^2-a_{L-1,-}^2,\qquad H_0=H(0).
$$
The squared trace $\operatorname{tr}X_\pm^2=\rho^2-2\sum a_{k,\pm}^2$ and the constant term from the last row give
$$
 \delta_m=\frac2\pi\int_0^\infty t\,\theta_m(t)\,dt>0,\quad
 a_{L-1,-}^2=\frac{\delta_m}{H_0-1},\quad
 a_{L-1,+}^2=\frac{H_0\delta_m}{H_0-1}.                              \tag{6}
$$
Indeed at even order $L$ the polynomial constant is the product of the odd-indexed squared edges. If $W$ is the monic characteristic polynomial of the common leading block of size $L-2$, the last continuant step gives
$$
       U-V=\delta_m W,\qquad Y_t=V+t(U-V)=V+t\delta_m W .            \tag{7}
$$
This is the characteristic polynomial with last squared edge $a_{L-1,-}^2+t\delta_m$. For $t\ge0$ all eigenvalues stay in the open right half plane. Indeed the Hermitian part is $\rho e_1 e_1^\mathsf{T}$ and the tridiagonal equations with nonzero edges exclude a zero first entry for any eigenvector.

For an arbitrary word $Z$ of length $j\le2L-2$ in $X,X^*$ with $b$ adjoint letters,
$$
      \operatorname{tr} Z(X_+,X_+^*)-\operatorname{tr} Z(X_-,X_-^*)
                                =(-1)^b p_j.                         \tag{8}
$$
Replace $X^*$ by $2\rho e_1e_1^\mathsf{T}-X$. All traces with at least one such rank-one factor are products of first diagonal entries of powers of degrees at most $j-1$. These agree since a walk from the first site and back using the last edge takes at least $2L-2$ steps. The term with no rank-one factor is the right side of (8).

## 3. Summing over all depths

Write $H_m$ for $H$ at depth $m$, and similarly for other quantities where needed. Include the elementary first degree with $U(s)=s-3$, $V(s)=s-1$, so $H_1(s)=(s+3)/(s+1)$ and $G(s)+s=-(s-3)(s+1)/2$. Formula (2) for $\log H$ and (4) remain valid. We obtain
$$
 \boxed{\displaystyle
   \prod_{m\ge1}H_m(s)=(1+1/s)^2\quad(\Re s>0),\qquad
                    \sum_{m\ge2}\delta_m=3.}                        \tag{9}
$$
For every polynomial $p$,
$$
 \boxed{\displaystyle
   \sum_{m\ge1}\left(\sum_i p(u_{m,i})-\sum_i p(v_{m,i})\right)
                         =2(p(1)-p(0)).}                            \tag{10}
$$
In particular the physical polynomial $p(s)=f((1-s^2)/4)$ gives $2(f(0)-f(1/4))$. By (8) we can also sum differences for each fixed matrix word, after keeping finitely many early levels separate.

To see this, for either fixed point $\beta,\alpha$ we have $P_m-\beta=(P_{m-1}-\beta)(P_{m-1}+\beta)$, starting at $P_0-\beta=-\beta^2$, and similarly for $\alpha$. Hence
$$
   \prod_{m=1}^N\frac{H_m(-s)}{H_m(s)}
       =\left(\frac{1-s}{1+s}\right)^2
                          \frac{P_N(c)-\beta}{P_N(c)-\alpha}.         \tag{11}
$$
At $s=it$ with $t>0$ one has $P_N(c)\to+\infty$. The phase sum converges locally uniformly by escape on compact intervals. Matching arguments at infinity yields
$$
                        \sum_{m\ge1}\theta_m(t)=2\arctan(1/t).
$$
In fact the ratios in (11) have arguments $2\theta_m$ and the sum of the angles tends to zero as $t\to\infty$ by quadratic growth of the positive real iterates.

Sum the first formula of (2) for positive real $s$ using positivity. Replacing $1$ by $b$ in $\arctan(1/t)$ gives an integral whose derivative in $b>0$ is
$$
         \frac4\pi\int_0^\infty\frac{t^2\,dt}
                           {(s^2+t^2)(b^2+t^2)}=\frac2{s+b} .
$$
The integral vanishes at $b=0$. This proves the product formula by integration and holomorphic continuation, with locally uniform convergence by the integral majorant. Removing $H_1$ leaves $3$ as the coefficient of $s^{-2}$ in the log product, equal to the sum of (6) by monotone convergence after multiplying the integral by $s^2$.

For the even power $2k$ first remove all levels with $L\le k$. The remaining phase sum is bounded at infinity by $O(t^{1-2L_0})$ with $L_0>k$ the first remaining size, by quadratic growth. Thus its $(2k-1)$st moment is integrable. Compare coefficients through $s^{-2k}$ in the remaining integral, then restore the finite initial levels using their Laurent expansions. The coefficient of $s^{-2k}$ in $2\log(1+1/s)$ is $-1/k$, giving (10). For odd $j$ the tail already vanishes by (3). Comparing the logarithm in (11) at infinity gives the sum $2$ once $2^{N+1}-1>j$. Constants cancel by equal counts. This argument avoids interchanging an infinite Laurent expansion with the full product.

## 4. Bounds for the ratio

For each fixed integer $j\ge0$,
$$
       m^{j+1}\int_0^\infty t^{j-1}\theta_m(t)\,dt
                  \longrightarrow \frac{(2\pi)^{j+1}}{2(j+1)}.      \tag{12}
$$
Indeed the real orbit for $c=(1+t^2)/4$ in the centered coordinate has
$$
          z_0=-1/4+t^2/4,\qquad z_{k+1}=z_k+z_k^2+t^2/4 .
$$
As $t\downarrow0$ the time to reach a fixed positive threshold is asymptotic to $2\pi/t$. Outside $[-b,b]$ the number of steps up to the threshold is bounded for each small fixed $b>0$. In that interval the integral of $1/(z^2+t^2/4)$ over each step is $1+O(b)$ for $t\ll b$ by comparison with the starting value. The two endpoint overshoots cost $O(1)$ in the integral by monotonicity and the size of a step at $\pm b$. The integral through the interval is asymptotic to $2\pi/t$. Now let $b$ decrease. This also follows from [DyadicTransfer §2](DyadicTransfer.md#2-two-scalar-limits-on-the-cusp-scale).

For $t=x/m$ the final $z_{m-1}$ therefore tends to zero for $0<x<2\pi$ and diverges for $x>2\pi$. Thus $\theta_m(t)/t$ tends to $1/2$ and zero respectively. This ratio is bounded by one. On $C/m\le t\le4$ with $C$ sufficiently large, the orbit reaches two by time $m/2$ by monotonicity and the passage estimate. Then growth by squaring makes the rest negligible. For $t\ge4$ use $P\ge (t^2/4)^L$ on this ray. This proves (12), including $j=0$.

In particular $\log H(0)\sim2/m$ and
$$
       \delta_m\sim\frac{8\pi^2}{3m^3},\qquad
          a_{L-1,\pm}^2\sim\frac{4\pi^2}{3m^2}.
$$
Uniformly on the right half plane where $|s|\ge m^{-1/2}/4$ we have
$$
        H(s)-1=\frac{\delta_m}{s^2}
                   +O\left(\frac{m^{-5}}{|s|^4}\right),\qquad
          \left|\frac{dH}{dc}\right|\le C\frac{m^{-3}}{|s|^4}.       \tag{13}
$$
Here the derivative uses $s^2=1-4c$. To see this write
$$
        \log H(s)=\frac1\pi\int_0^\infty
                      \frac{\theta_m(\sqrt v)}{s^2+v}\,dv .
$$
Use a smooth cutoff equal to one for $v\le1/(128m)$ and zero for $v\ge1/(64m)$, rescaled from a fixed cutoff. The small-$v$ part has (13) for $\log H$ by expansion and (12) for $j=2,4$.

For completeness the large-$v$ part and its first derivative in $s^2$ are negligible even at the cut on every bounded range of $s$. Its density extended by zero has norms in $C^2$ and $W^{1,1}$ smaller than any power of $1/L$. On its support the real orbit has reached two by time $O(\sqrt m)$ or earlier. Derivatives of $P((1+v)/4)$ through order two there are bounded by $C L^2 P$, by differentiating its nonnegative coefficients in the variable $c\ge1/4$. The factors from $\sqrt v$ and the cutoff cost at most fixed powers of $m$ on bounded intervals and for large $v$ use $P\ge(v/4)^L$.

For the Cauchy transform, integrate by parts once for the derivative and apply the same bound to the differentiated density. Within one of the real projection of the pole subtract the central density value on that symmetric interval. Its constant part has bounded Cauchy integral, while the difference is controlled by the derivative supremum. The remainder is bounded by the $L^1$ norm. This proves the claimed uniformity on bounded sets. Exponentiation preserves (13).

For $|s|\ge10$ use the convergent Laurent series for $\log H$ instead. In degrees $4\le 2k\le L$ the coefficient is $O(16^k m^{-5})$ by (3), (12) with $j=4$ through $t=4$, and $\theta_m(t)\le t(4/t^2)^L$ beyond. Odd degrees through $L$ vanish. The later coefficients are at most $2L\,3^j$ in absolute value at degree $j$ by the root bound. These estimates prove (13) and its derivative bound there by geometric summation, also on the reflected branch for $|s|\ge10$.

The ratio estimate concerns values away from the narrow region at $s=0$. It does not justify differentiating the individual roots of $Y_t$ arbitrarily close to the cusp.


For use at smaller scales, (13) holds also for $|s|\ge 4B/m$ on the same side, for any fixed $B>2\pi$. Use the cutoff equal to one through $B^2/m^2$ and zero beyond $4B^2/m^2$. In the first part $|v/s^2|\le1/4$. In the discarded part the orbit already reaches two before $(1-\epsilon)m$ at $t=B/m$ for some fixed $\epsilon>0$. This suffices for the same bounds on the tail density.

## 5. A closed mixed determinant

Let $X_t$ denote the real matrix of (7) with $t\ge0$, and write $x_i$ for its eigenvalues. For $m\ge2$ define
$$
  \mathcal D_m(t)=\det(X_t\otimes I+I\otimes X_t^*)
                  =\prod_{i,j}(x_i+\overline{x_j}).
$$
This product **includes all cross pairs**. For the edge entries at $t$ we have
$$
 \mathcal D_m(t)=(2\rho)^L\prod_{j=1}^{L-1}a_j^{2(L-j)},\qquad
 \frac{\mathcal D_m(t)}{\mathcal D_m(0)}=1+t(H_0-1).               \tag{14}
$$
Indeed let $D_j$ be the characteristic polynomial of the trailing block starting at site $j$, with $D_{L+1}=1$. At a root $x_i$ of $D_1$ the rank-one change from $X_t$ to $-X_t^*$ gives $\det(x_i I+X_t^*)=2\rho D_2(x_i)$. The product is thus $(2\rho)^L$ times the resultant of $D_1,D_2$. In the continuant recursion, switching two consecutive degrees has positive resultant sign, and $D_j=a_j^2 D_{j+2}$ at the zeros of $D_{j+1}$. This gives the first formula including multiplicities. Apply (6) for the second.

In particular
$$
 \lim_{m\to\infty}
      \log\frac{\mathcal D_m(2m)}{\mathcal D_m(m)}=\log(5/3),\qquad
 \boxed{\displaystyle
  \lim_{N\to\infty}\frac1{N^2}\prod_{m=2}^{N}
      \frac{\mathcal D_m(1)}{\mathcal D_m(0)}
                     =\frac{e^2}{12\pi^2}.}                         \tag{15}
$$
The first follows from $\log H_0\sim2/m$. For the second we need a product at the endpoint left out of (9). For every fixed real $u\ge0$,
$$
 \lim_{N\to\infty}N^{-2}\prod_{m=1}^N H_m(u/N)
          =\frac{\exp(2-(u/\pi)\arctan(2\pi/u))}{u^2+4\pi^2}         \tag{16}
$$
with exponent $2$ at zero.

To see this let $S_N=\sum_{m=1}^N\theta_m$. Then $S_N(x/N)\to\min(x/2,\pi)$ for each $x>0$. For $m/N\to v>0$, $N\theta_m(x/N)$ tends to $x/2$ for $vx<2\pi$, and zero for $vx>2\pi$, by §4. Integrate the bounded step functions in $v$. We have $S_N(x/N)\le x$. In the log integral (2) through $t=2\pi/N$, scaling gives
$$
              \frac1\pi\int_0^{2\pi}\frac{x^2}{u^2+x^2}\,dx
                         =2-(u/\pi)\arctan(2\pi/u).
$$
Above $2\pi/N$ we can use $S_\infty(t)=2\arctan(1/t)$ with $o(1)$ error in the integral. Through $C/N$ this follows by bounded convergence after scaling. Beyond $C/N$ for large fixed $C$, the tail on $t\le4$ is negligible by passage before $N/2$ followed by squaring, and beyond four use $P_{j-1}\ge (t^2/4)^{2^{j-1}}$. The integral of $(S_\infty-\pi\mathbf1_{t<1})/t$ over the positive ray is absolutely convergent and zero by $t\mapsto1/t$. By dominated convergence the upper part of (2) therefore equals
$$
    2\int_{2\pi/N}^1 \frac{t\,dt}{t^2+u^2/N^2}+o(1)
                     =2\log N-\log(u^2+4\pi^2)+o(1).
$$
This proves (16). Set $u=0$ and remove $H_1(0)=3$ for (15).

The determinant is sensitive to the changed edge. Its value does not isolate the matching of each root with its own conjugate that occurs in [EdgeMotion](EdgeMotion.md).
