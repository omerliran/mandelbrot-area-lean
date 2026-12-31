# Critical orbit statistics at every irrational multiplier

31 December 2026. Informal proof for review. Let $f_c(z)=z^2+c$, $x_j(c)=f_c^j(0)$, and let $g_U$ be the inverse multiplier of any period-$p$ quadratic hyperbolic component. At $c=g_U(v)$ with $v$ an irrational unit multiplier, write $Z_i$ for the neutral cycle in cyclic order. Then as $L\to\infty$,
$$
 \boxed{\displaystyle
 \frac1L\sum_{j=0}^{L-1}\delta_{x_j(c)}
          \ \longrightarrow\ \frac1p\sum_{i=0}^{p-1}\mu_i
                      \quad\text{weakly},}                        \tag{1}
$$
where $\mu_i$ is the point mass at $Z_i$ for a Cremer cycle and harmonic probability from $Z_i$ on the boundary of its phase for a Siegel cycle. No growth condition on continued fractions enters. The initial point here is the critical point. For comparison [Avila and Cheraghi](https://ems.press/journals/jems/articles/15544) prove unique ergodicity on the measure-theoretic attractor in the high-type fixed-point case. We do not claim a result about all initial points or literature priority.

For a polynomial $P$ use the symmetric cycle mean $S_{U,P}(v)=p^{-1}\sum_{i=0}^{p-1}P(Z_i(v))$ with the continuation described in [CriticalRepeats §4](CriticalRepeats.md). Write
$$
        E_{U,N}(v)=\frac1{pN}\sum_{j=0}^{pN-1}P(x_j(g_U(v)))-S_{U,P}(v).
$$
For **all** components, $N\ge1$ and $|v|\le1$, including the parabolic cases, we obtain
$$
 \boxed{\displaystyle
  |E_{U,N}(v)|\lesssim_P\sqrt{\frac{\log\log(16p)}p},\qquad
     \sup_{U,\,N,\,|v|\le1,\,pN\ge L}|E_{U,N}(v)|\to0 .}            \tag{2}
$$
The two assertions are distinct when $p$ stays bounded. For a direct child $V$ of period $n=pq$ attached to $U$ at $\zeta$,
$$
 \sup_{N\ge1,\ |w|\le1}
   \left|\frac1{nN}\sum_{j<nN}P(x_j(g_V(w)))-S_{U,P}(\zeta)\right|
                                  \longrightarrow0\quad(n\to\infty) . \tag{3}
$$
This lets us compare arbitrary whole numbers of blocks on the child with a single parent-cycle mean in [SatelliteAliases (6)](SatelliteAliases.md). It does not evaluate the area independently.

## 1. A wider disk at a rational turn

Uniformly in all $U$, $N\ge1$, $|v|=1$, the points $x_j$ through time $pN$ stay bounded by an absolute constant in the chart at $v\exp(z/N^2)$, $|z|\le d_0$, for a sufficiently small absolute $d_0>0$. Indeed [WeakEscape (6)](WeakEscape.md) gives $G(g_U(m))\lesssim 2^{p-p/\sqrt r}$ for $|m|\le1+r$ with $r$ small. An orbit exceeding 100 by time $pN$ has $G\gtrsim 2^{-pN}$.

If $\zeta$ has order $1\le q\le N$ we have the larger disk
$$
               m=\zeta\exp(z/(qN)),\qquad |z|\le d_0 .             \tag{4}
$$
For $\Re z\le0$ this is immediate. When $q>1$ take the period-$pq$ child $V$ with $g_V(1)=g_U(\zeta)$. There is a holomorphic $w(z)$ with
$$
      g_V(w(z))=g_U(m),\qquad
      w(z)=1-\frac qN z+O\big((q/N)^2|z|^2\big).                   \tag{5}
$$
To verify this, write $s_H=|g_H'(0)|$ for any component $H$. By [UniformContacts (1)–(3)](UniformContacts.md),
$g'_V(1)=-\zeta g'_U(\zeta)/q^2$, $|g'_V(1)|\asymp s_V$,
$|g'_U(\zeta)|\gtrsim s_U/q$, and $|g_H''|\lesssim s_H$ on a common enlarged disk. In the coordinate $(c-g_V(1))/g'_V(1)$ the child has a uniform inverse $1+t+O(t^2)$ by Taylor and quarter. The parent Taylor remainder there is $O(q|z|^2/N^2)$. This proves (5).

For $\Re z\ge0$ we have $|w(z)|\le1+C d_0^2(q/N)^2$. Thus the **child** escape estimate gives $G\lesssim 2^{pq-pN/(\sqrt C d_0)}$. Decreasing $d_0$ proves the claim for $q>1$. The gain over $1/N^2$ matters when $q$ is much smaller than $N$.

For $q=1$ put $t=\exp(z/N)-1$. At a [primitive component](RadialSum.md) including the main component, $g'_U(1)=0$. The normalized chart has the form
$$
 g_U(1+t)=g_U(1)+s_U t^2 k(t)
$$
with $k$ bounded above and away from zero on a common disk by UniformContacts (2). The second branch at the same parameter has multiplier $1-t+O(t^2)$ uniformly, by inverting $t\sqrt{k(t)/k(0)}$. For $\Re z\ge0$ its modulus is at most $1+C|z|^2/N^2$. If $U$ is a satellite of order $d$ at turn $\xi$ of an older component, the old multiplier at this same parameter is
$$
                  \xi(1-t/d^2+O(t^2/d^2)).
$$
Indeed at $\xi$ the old inverse exists on a parameter disk of radius at least a fixed constant times $|g'_{\rm old}(\xi)|/d$ by the derivative bounds above. The displacement here is $O(|g'_{\rm old}(\xi)|\,|t|/d^2)$. Use the contact derivative for the linear term and Cauchy for the remainder. Its modulus is at most $1+C|z|^2/(d^2N^2)$. Apply WeakEscape with period $p$ or $p/d$ respectively. This proves (4) also at 1.

## 2. An attracting test with separated rotations

Suppose $|u|=1$ satisfies
$$
              |u^j-1|\ge b/N\qquad(1\le j<N),\quad 0<b\le1.       \tag{6}
$$
Use $m=ru$, $r=\exp(-\lambda/N^2)$ with $0<\lambda\le c_0 b^4$ for a small absolute $c_0$. In the [immediate basin disks](CriticalRepeats.md) put the attracting points at the origins, choose all conformal phase maps to be identities, and rotate the common coordinate to put the critical point on the positive real axis. The remaining map has degree two, so
$$
  B(z)=u z\frac{r-z}{1-rz},\qquad
  y_0=\frac r{1+\sqrt{1-r^2}},\qquad y_{j+1}=B(y_j).
$$
If $\phi_i$ is the Riemann map of phase $i$, then $x_{pj}=\phi_0(y_j)$, $x_{pj+i}=\phi_i(y_{j+1})$ for $1\le i<p$.

Put $h=1-r$, $a_j=u^j y_0$, and $D=\max_{j\le N}|y_j-a_j|$. By Schwarz $|y_j|\le y_0$ and $1-y_0\asymp\sqrt h$. Telescoping the one-step errors relative to rotation gives
$$
 D\le 2h\sum_{j<N}\frac1{|1-r y_j|}.
$$
Among $a_0,\ldots,a_{N-1}$ at most $C(1+NL/b)$ points lie within distance $L$ of any fixed point by (6). Those within $4(D+\sqrt h)$ of 1 cost at most $C(1+N(D+\sqrt h)/b)/\sqrt h$ in the sum. For the rest use $|1-r y_j|\gtrsim|1-a_j|$. Apart from the closest point with cost $O(1/\sqrt h)$, the $k$th closest has distance $\gtrsim kb/N$ for $k\ge2$. Hence
$$
 D\le C\left(\sqrt h+\frac{N\sqrt h}b D+\frac{Nh}b\log(2N)\right)
   \lesssim \frac{\sqrt\lambda}N+\frac{\lambda\log(2N)}{bN},       \tag{7}
$$
where the last estimate follows after absorption by taking $c_0$ small.

For either list $Y=(y_j)_{j<N}$ or $(y_{j+1})_{j<N}$, and any $|a|\le1$, we have
$$
 \frac{\#\{y\in Y:\ |1-\bar a y|<s\}}N
       \le \min\left(1,C\left(\frac{s}b+\frac{\log(2N)}N\right)\right).
                                                                    \tag{8}
$$
Use $|a-y|\le|1-\bar a y|$, separation and (7), allowing one extra point for the shifted list. There are no such points for $s<c\sqrt\lambda/N$.

## 3. Controlling the values of disk maps on the two lists

For $\phi(z)=\sum a_kz^k$ define its Dirichlet seminorm by $\|\phi\|_{\mathcal D}^2=\sum_{k\ge1}k|a_k|^2$. The squared norm of evaluation of its tail after $K\ge0$ as a map into the normalized mean-square space on $Y$ is at most
$$
      R_K(Y)=\max_{x\in Y}\frac1N\sum_{y\in Y}
             \left|\sum_{k>K}\frac{(x\bar y)^k}k\right| .          \tag{9}
$$
This is the absolute row sum bound on the Gram matrix for the Dirichlet coordinates $\sqrt k\,a_k$. With $\delta=|1-z|$, $|z|<1$, the series $\sum_{k>K}z^k/k$ is bounded by $C/((K+1)\delta)$ by summation by parts. It is also bounded by $C+\log^+(1/\delta)$ by splitting at $1/\delta$.

Consequently
$$
 \begin{aligned}
       R_0(Y)&\lesssim 1+\log(1/\lambda),\\
       \lim_{K\to\infty}\limsup_{N\to\infty}R_K(Y)&=0
                               \quad\text{for fixed } b,\lambda . \tag{10}
 \end{aligned}
$$
For the first line integrate (8) against $ds/s$ from $c\sqrt\lambda/N$ to $b$, using the trivial bound above $b$. The cost is at most
$C(1+\log(1/b)+(\log(2N)/N)\log(CN/\sqrt\lambda))$. For the second line the limiting upper bound in each row on $\delta<\epsilon$ is $C_b\epsilon(1+|\log\epsilon|)$ by the same integration. On the remainder use $C/((K+1)\epsilon)$.

By change of variables and the disjointness of immediate disks in $|z|\le2$,
$$
       \sum_{i=0}^{p-1}\|P\circ\phi_i\|_{\mathcal D}^2
                      \le4\sup_{|z|\le2}|P'(z)|^2 .
$$
Apply (9) with $K=0$ and then Cauchy–Schwarz to obtain
$$
              |E_{U,N}(m)|\lesssim_P
                   \sqrt{\frac{1+\log(1/\lambda)}p}.              \tag{11}
$$
If $u$ tends to an irrational turn, $b,\lambda$ fixed and $N\to\infty$, the means of every fixed positive power on either list tend to zero by (7) and the geometric sum. Truncating first and using (10) therefore also gives convergence of each phase mean to its value at the moving periodic point, uniformly over the disk maps in question.

## 4. Getting to every turn

For $v=e^{2\pi i t}$ take the least $1\le q\le N$ minimizing $\|qt\|$ (distance to an integer), and let $a$ be the nearest integer. Then $a/q$ is reduced by minimality and $\|qt\|\le1/N$ by the pigeonhole principle. Take $0<d_0<1$ as in §1, decreasing it as needed.

* If $2\pi N\|qt\|\ge d_0/2$, then $u=v$ satisfies (6) with a fixed $b>0$. Use the first disk in §1 and test at $z=-\lambda$ for all $\lambda$ in a small fixed positive interval.
* Otherwise put $\zeta=e^{2\pi i a/q}$. In (4) the target is $z_*=2\pi i N(qt-a)$ with $|z_*|<d_0/2$. Test instead at $z=is-\lambda q/N$ with $d_0/8\le s\le d_0/4$, i.e. use $u=\zeta\exp(is/(qN))$. These have (6) with a common $b>0$. For $j<N$ not divisible by $q$ the original angular distance was at least $2\pi/q$ and changes by at most $|s|/q$. For $j=kq$ the distance is $k|s|/N$. Fix $\lambda>0$ sufficiently small.

Every uniformly bounded holomorphic observable in these disks that tends to zero at all the indicated tests also tends to zero at the target. Indeed on any subsequence take a further one on which $q/N$ converges and the holomorphic functions have a locally uniform limit. The limit vanishes on a nondegenerate segment and thus vanishes identically.

This proves the vanishing assertion of (2) for fixed $U$, $N\to\infty$ and circle targets tending to an irrational turn by (10) and §3. The same argument applies when the limiting turn is rational, including 1. Indeed all nonconstant Taylor coefficients of each $\phi_i$ at the tests then tend to zero. Otherwise a nonconstant normal limit would have open image inside the limiting filled set by persistence of finite escape. Its center is a point on the limiting parabolic cycle, which lies in the Julia set. This is impossible. Use (10) on the tails and the vanishing coefficients on the first finitely many nonconstant terms.

## 5. Uniformity in the period

To retain the exponent $1/2$ in (11), use segments approaching the target. In the first case of §4 take $\epsilon\le\lambda\le\lambda_*$ for fixed small $\lambda_*$. In the second take
$$
             \epsilon\le |s|\le 3d_0/4,\qquad
             \lambda=c_1\epsilon^4
$$
with the sign of $s$ chosen according to $\Im z_*$, either at zero. The same separation proof gives $b\gtrsim\epsilon$, so (11) applies with sufficiently small absolute $c_1>0$. In each case the test segment $I$ stays in a compact subdisk, has length bounded below and comes within $C\epsilon$ of the target. The error is bounded there by
$$
                   M_1=C_P\sqrt{(1+\log(1/\epsilon))/p},
$$
and throughout the disk by $M_0=C'_P$ by §1 and the bounded analytic extension of $S_{U,P}$.

Here is an explicit propagation bound when $M_1<M_0$. Affinely map $I$ to $[-1,1]$, calling the new variable $\xi$. The Green function
$\log|\xi+\sqrt{\xi^2-1}|$ with the branch at infinity is zero on the segment, bounded below by an absolute positive constant on the outer circle in the original variable, and $O(\sqrt\epsilon)$ at the target. The last bound follows from the square root formula near the segment, including its endpoints. Multiply it by a suitable absolute constant and $\log(M_0/M_1)$ to majorize $\log(|E_{U,N}|/M_1)$ by the maximum principle. Thus the target error is at most
$M_1(M_0/M_1)^{C\sqrt\epsilon}$.

Take $\epsilon=c_2/\log^2(16p)$ with fixed small $c_2>0$. The last factor stays bounded. This gives the first bound of (2) on the circle and hence inside by the maximum principle. There are finitely many components of bounded period by the center equations. The fixed-chart conclusion of §4 and this bound give the uniform vanishing in (2).

## 6. Propagating a linear projection before taking a weak limit

We prove (1). Fix $U$ and an irrational $v$. Let $Z_0$ denote the simple phase obtained by following the critical phase from the center. Give $\mathbb C^N$ its normalized mean-square norm. Write
$$
 X_N=(x_{pj}(g_U(v)))_{0\le j<N},\qquad
 L_{N,K}=\operatorname{span}\{(v^{kj})_{0\le j<N}:0\le k\le K\}.
$$
We claim
$$
        \lim_{K\to\infty}\limsup_{N\to\infty}
                       \operatorname{dist}(X_N,L_{N,K})=0 .        \tag{12}
$$

First replace $v$ in $X_N$ by a test multiplier of §4, leaving the subspace unchanged. The chosen $q$ tends to infinity by irrationality. In the second case the angular shift from the original $v$ to $u$ is $O(1/(qN))$, so $\max_{j<N}|u^j-v^j|\to0$. Thus at either test $\max_{j<N}|y_j-v^j|\to0$ by (7). Evaluate the degree-$K$ Taylor polynomial of $\phi_0$ on $v^j$ instead of $y_j$ with error $o(1)$ for each fixed $K$. By the tail estimate (10) this proves (12) at the tests.

If (12) failed, choose a subsequence and $K_N\to\infty$ on which the distances stay bounded below. Take complex-linear unit functionals $\ell_N$ vanishing on $L_{N,K_N}$ and attaining the distances at the target vectors. Apply §4 to
$$
                  \ell_N((x_{pj}(g_U(m)))_{j<N}) .
$$
These functions are holomorphic and uniformly bounded on the stated disks. The tested values tend to zero by (12) at the tests and monotonicity in $K$. This contradicts the target lower bound. By the same propagation of the ordinary mean, using the last paragraph of §3 on phase zero, the means of $X_N$ tend to $Z_0$.

Take a subsequential weak limit $\sigma$ of the empirical probabilities of
$(v^j,x_{pj}(c))$, $0\le j<N$. Its first marginal is Haar probability. For each fixed $K$ the squared distance in (12) tends along this subsequence to the best $L^2(\sigma)$ error squared in approximating the second coordinate by a polynomial of degree at most $K$ in the first. Indeed the Gram matrix tends to the identity and all the cross moments converge. Thus the second coordinate equals $H(z)$ almost everywhere for the boundary values of a Hardy function with no negative modes. It is bounded by two and has mean $Z_0$, so Poisson extension gives a bounded analytic $H$ in the disk with $H(0)=Z_0$.

Shifting one time step of this sequence gives invariance of $\sigma$ under $(z,x)\mapsto(vz,f_c^p(x))$. The graph therefore satisfies
$$
                  H(vz)=f_c^p(H(z))                               \tag{13}
$$
almost everywhere on the circle, hence throughout the disk by analytic uniqueness. If $H$ is nonconstant, comparing its first nonconstant degree $d$ gives $v^d=v$, so $d=1$. Also $H(z)=H(w)$ implies $H(v^jz)=H(v^jw)$ for all $j\ge0$. Apply uniqueness to $H(tz)-H(tw)$ in the scalar variable $t$ and compare derivatives at zero. Thus $H$ is univalent.

Such a nonconstant $H$ puts its open image in the bounded Fatou phase containing $Z_0$ by (13). At a Cremer point it must therefore be constant. At a Siegel point conjugating (13) by the full Siegel chart gives a linear map by irrationality. A constant map or proper concentric subdisk would put its boundary values strictly inside the Fatou phase. This contradicts support of the second marginal in the Julia set by [CriticalRepeats §5](CriticalRepeats.md). Thus $H$ is the full Siegel chart up to rotation and its radial boundary values send Haar probability to harmonic probability from $Z_0$. No boundary continuity of the disk map was required.

All subsequential second marginals are now identified. Push forward by $f_c^i$ for the remaining phases, which carry the corresponding point masses or harmonic probabilities by conformality. Averaging and discarding fewer than $p$ excess terms proves (1).

## 7. On the whole child

We finish by proving
$$
    \operatorname{osc}_{|v|\le1}S_{U,P}(v)\longrightarrow0
                                   \quad\text{as }p\to\infty,     \tag{14}
$$
where oscillation means the largest absolute difference. By (2) it suffices to use the mean over $X_j(v)=x_j(g_U(v))$, $0\le j<p$. All these functions, including $X_p$, are uniformly bounded on a common enlarged disk by §1. Pass to any subsequence of centers tending to $b$. The charts tend uniformly to $b$ there by disjoint component areas and UniformContacts.

Take a weak subsequential limit of the empirical probabilities $p^{-1}\sum_{j<p}\delta_{X_j}$ on the compact family of bounded holomorphic paths with the topology of locally uniform convergence. The limit is invariant under $X\mapsto f_b\circ X$ by the shift identity and uniform convergence of the charts. Formally this map is continuous into the full space of holomorphic functions and the image probability is again supported on the compact family.

Almost every path is recurrent by Poincaré recurrence and has all iterates in the bounded family. For a nonconstant such path its open image lies in $K_b$, hence inside a single bounded Fatou component. Recurrence forces a return to this component, making it periodic. It cannot be attracting or parabolic since one can choose an image value off the finite limiting cycle. Thus it is a Siegel phase. For any two points of this phase, time averages of the holomorphic $P$ have the same limit by irrational rotation and the mean-value property in disk coordinates. For a constant path the two compared values already coincide.

Integrate this conclusion for the two values $X(v),X(w)$ using bounded convergence and invariance. The limiting mean is constant in $v$, and convergence on compact subdisks follows by normality. This proves (14). At the child root the cycle mean is exactly the parent cycle mean by parabolic collapse. Apply (14) to the child and then (2) to obtain (3).
