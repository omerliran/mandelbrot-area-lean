# Two flux measurements for the Green function collar

Informal argument, December 31, 2026, following the question in [swarm note 3007](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:4d91a6b273b52d280b19641c536d63311f3dd6f14874070b5a264f01ab4424b6). We give a quantitative upper bound on the area of the exterior collar using two values of the same polynomial. At each value use all the roots once. The finite bound needs no rectifiability or zero-area hypothesis on the boundary. How close it is depends on a separate interior contribution which we quantify below.

Use $f_c(z)=z^2+c$, $P_j=f_c^j(c)$ and the spatial derivative
$$
     D_n(c)=(f_c^n)'(c)=2^n\prod_{j=0}^{n-1}P_j(c).
$$
Let $m=dA/\pi$, $G$ be the Green function of $M$ with pole at infinity, $a=m(M)$, and $E(t)=m\{0<G\le t\}$. The unbounded exterior is normalized by $G=\log|\Phi|$ with $\Phi(c)\sim c$.

## 1. The finite bounds

For $n\ge2$ set
$$
 \begin{gathered}
 d=2^n-1,\qquad
 T_-=(n+1)^{-8},\qquad T_+=8^n,\qquad
 S_\pm=\sum_{D_n(b)=T_\pm}\frac{T_\pm\bar b}{D_n'(b)},\\
 \delta_-=\frac{32}{(n+1)^4},\qquad
 \delta_+=\frac{80(n+1)}{2^n},\\
 h=\frac{n\log2}{d},\qquad
 H=\frac{n\log8+3\log(n+1)+\log25}{d}.
 \end{gathered}
$$
The prime on $D_n$ differentiates the polynomial in the parameter. Both lists have $d$ simple roots, and the two sums are real algebraic numbers. Put $V_\pm=\{|D_n|<T_\pm\}$. Then
$$
 \begin{gathered}
            V_-\subset M\subset\{G\le h\}\subset\overline{V_+}
                                         \subset\{G\le H\},\\
            |S_\pm-m(V_\pm)|\le\delta_\pm.                            \tag{1}
 \end{gathered}
$$
In particular the following upper bound uses no parameter exclusions or cycle enumeration:
$$
       \boxed{\displaystyle
       E(h)\le S_+-S_-+\delta_++\delta_-,\qquad
                   S_- -\delta_-\le a\le S_++\delta_+.}              \tag{2}
$$
It also applies to $E(t)$ at any $0<t\le h$. The right side of the first inequality is within $2(\delta_++\delta_-)$ of $m(V_+\setminus V_-)$. The small errors in (1) are for taking a **single phase** in each contour flux, and do not bound the full area error.

The upper sum tends to $a$ without any nullity hypothesis. The lower sum tends unconditionally to the area of the attracting locus. Thus by the [joint exceptional-set proof](swarm/exceptional/ZeroExceptional.lean) the gap in (2) tends to zero. We specify exactly where that input matters in §5. The estimates give computable enclosures and do not evaluate the common limit as a finite expression.

## 2. Smooth contours and the two scales

We use the [cubic derivative estimate](MandelbrotArea/CubicOrbit.lean) in [its dynamical form](Cubic.md):
$$
              |D_n|\ge B_-=(n+1)^{-3}
$$
if there is no attracting cycle of period at most $n$. Thus $\{|D_n|< B_-\}$ lies in the union of the corresponding attracting components. Each component of this polynomial sublevel contains a zero, by properness over the disk. All zeros are centers. There is only one center in any attracting component, by the multiplier coordinate. In particular each component of the small sublevel contains just one distinct zero.

Each component is simply connected, since a Jordan curve in it encloses points still in the sublevel by the maximum principle. In a conformal disk chart taking zero to the root, $D_n$ is $B_-v^k$ up to rotation, where $k$ is the multiplicity. Indeed a proper disk map with a single zero at the origin has this form, by dividing by the corresponding power and using the maximum principle at radii tending to one. The derivative cannot vanish above $T_-$.

At the other scale use $B_+=4^n$. On $M$ every factor $2P_j$ has modulus at most four. The compact sublevel $\{|D_n|\le B_+\}$ is connected since it contains the connected $M$ and every component of the strict sublevel meets $M$ at a root. The compact sublevel is the closure of the open one by the open mapping theorem. It is full by the maximum principle. In its exterior coordinate $v$ with inverse $z=g(v)$ normalized at infinity, we have
$$
 D_n(g(v))=B_+v^d,\qquad g(v)=A v+b_0+\sum_{j\ge1} b_jv^{-j},\qquad
 A=(4^n/2^n)^{1/d}\le2 .
$$
This follows by the same proper-map argument in reciprocal coordinates. In particular the derivative cannot vanish above $T_+$ either.

Now $|D_n(c)|\le4^n\exp(dG(c))$ by the maximum principle in the exterior applied to $D_n/\Phi^d$ including infinity. This proves the inner inclusion for $V_+$ with its closure. In the opposite direction take an escaping parameter and let $j$ be the first time with $|P_j|\ge4$. From then on $|P_i|\ge |c|$ and the moduli increase. Since $|P_{i+1}|\le(5/4)|P_i|^2$ there, the formula $G=\lim 2^{-i}\log|P_i|$ gives
$$
          2^iG\le\log |P_i|+\log(5/4)\qquad (i\ge j).
$$
When $j>0$, $|P_j|\le20$ and so $2^jG\le\log25$. Use the cubic bound up to time $\min(j,n)$ and $2|P_i|\ge\exp(2^iG)$ thereafter. This proves
$$
              |D_n(c)|\ge(n+1)^{-3}\exp(dG(c))/25 ,
$$
including when $j=0$ or $j\ge n$. The last inclusion of (1) follows.

For a regular value of the modulus, the area of the sublevel is the angular mean of the root flux:
$$
      m\{|D_n|<T\}
        =\int_0^{2\pi}\sum_{D_n(b)=T e^{i\theta}}
             \frac{T e^{i\theta}\bar b}{D_n'(b)}
                                       \frac{d\theta}{2\pi}.
$$
Indeed $db=iT e^{i\theta}d\theta/D_n'(b)$ and the positively oriented boundaries are traced exactly once when all roots are included, using local continuations. Apply Green's formula. To replace the mean by the value at zero phase we will use a plane integral and cancellation.

## 3. A cancellation estimate independent of the covering degree

Here is a useful disk estimate. For $0<t<1$, $L=\log(1/t)$ and $k\ge1$, set
$$
  \Delta_{t,k}(u)=\frac{t}{t-u^k}-\mathbf1_{\{|u|^k<t\}},\qquad
  B(t)=\frac{t}{(1-t)^2}\big(1+\sqrt{2L}\big).
$$
For any analytic $g=\sum_{j\ge0} b_j u^j$ in the disk of finite Dirichlet energy $Q=\sum_{j\ge1}j|b_j|^2$,
$$
             \left|\int_{\mathbb D}\Delta_{t,k}|g'|^2\,dm\right|
                             \le B(t)Q.                             \tag{3}
$$
On $|u|<\rho=t^{1/k}$ the difference is $\sum_{l\ge1}t^{-l}u^{kl}$, and outside this circle it is $-\sum_{l\ge1}t^l u^{-kl}$. Thus the integral is
$$
 \sum_{l\ge1}t^l\sum_{j\ge1}
      \left( j b_j\bar b_{j+kl}t^{2j/k}
              -(j+kl)b_{j+kl}\bar b_j(1-t^{2j/k})\right).
$$
For a polynomial use the angular expansions on each radius off the circle and then integrate in radius. Approximation in Dirichlet norm gives the integral for general $g$, using uniform convergence of derivatives near the simple poles and boundedness of $\Delta_{t,k}$ away from them.

After factoring out $\sqrt{j(j+kl)}|b_j b_{j+kl}|$, the bound on the inner summand is at most
$$
       t^{2j/k}+\sqrt{1+kl/j}\,(1-t^{2j/k})
          \le 1+\sqrt{kl/j}\,\min(1,2Lj/k)
          \le 1+\sqrt{2lL}.
$$
Cauchy–Schwarz and $\sqrt l\le l$ prove (3), also justifying the limits of the sums.

We also need a pole at zero. If $k\ge3$ and $Q\le A^2$ for $A>0$, then
$$
 \left|\int_{\mathbb D}\Delta_{t,k}
          \left|\left(A/u+g(u)\right)'\right|^2 dm\right|
       \le A^2\left(B(t)+
               \frac{t^{1-2/k}}{(1-t)^2}(1+2L/\sqrt k)\right).       \tag{4}
$$
The pole squared has zero angular contribution and is integrable after multiplication by the difference, since $k>2$. For the cross terms only the index $j=kl-1$ of the regular part occurs. Their absolute contribution at $l$ is at most
$$
    A t^l |b_j|\big(t^{-2/k}+j(t^{-2/k}-1)\big)
      \le A^2 t^{l-2/k}\left(1+2L\sqrt{l/k}\right),
$$
by $|b_j|\le A/\sqrt j$. Here the two radial factors come respectively from integrating $2r^{2kl-3}$ below $\rho$ with the derivative coefficient $j$, and $2r^{-3}$ above $\rho$. Summation proves (4).

## 4. One phase on each contour

For $T=T_-$ or $T_+$ one has
$$
       \sum_{D_n(b)=T} \frac{T\bar b}{D_n'(b)}
             =\int_{\mathbb C}\frac{T}{T-D_n(z)}\,dm(z).            \tag{5}
$$
Indeed use $\bar z T/(T-D_n(z))$ in Green's formula with small disks about the poles deleted. At each inner boundary the negative orientation cancels the minus sign from differentiating the denominator. All poles are simple and the rational integrand is integrable at infinity since $d\ge3$.

For the minus choice take $t=T_-/B_-=(n+1)^{-5}$. The integral outside the disk of radius two is zero by angular integration, since all poles lie in $M$. In the disk but off the small sublevel at $B_-$, the rational integrand is bounded by $t/(1-t)$. Within each component of that sublevel the difference from the characteristic function of $V_-$ becomes $\Delta_{t,k}$ times the squared derivative of its conformal chart after change of variables. The sum of the chart energies is at most four by disjointness. Thus
$$
               |S_--m(V_-)|\le4(t/(1-t)+B(t)).
$$
Here $(1-t)^{-2}\le2$ and $\sqrt{10\log(n+1)}\le 2(n+1)$, so this is at most $\delta_-$.

For the plus choice take $t=B_+/T_+=2^{-n}$. The area of the compact sublevel at $B_+$ is at most $A^2$, and the Dirichlet energy of the regular part of $g(1/u)$ is at most $A^2$, by the exterior area theorem with the notation of §2. On that compact sublevel the difference from one is at most $t/(1-t)$. In the exterior the substitution $u=1/v$ turns the difference from the characteristic function of $V_+$ into $-\Delta_{t,d}(u)$, since $D_n=B_+/u^d$. Apply (4). The resulting bound is
$$
    |S_+-m(V_+)|\le A^2
       \left(\frac{t}{1-t}+B(t)+\frac{t^{1-2/d}}{(1-t)^2}
                             (1+2\log(1/t)/\sqrt d)\right).
$$
Use $A^2\le4$, $(1-t)^{-2}\le2$, $t^{-2/d}\le4$ and $\log(1/t)\le n$ to bound this by $\delta_+$. This proves (1) and (2). The more precise bounds before rounding can be used instead.

## 5. Separating the exterior error and the attracting area left out

Let $\mathcal A$ be the attracting locus, with component areas $a_U=m(U)$ and least periods $p_U$. The inclusions in (1) and continuity of measure suffice to show $S_+\to a$. Also $S_-\to m(\mathcal A)$ since $D_n(c)$ decays exponentially at every attracting parameter. Indeed the critical orbit converges to the attracting cycle, so the products in blocks of its period are eventually bounded in modulus by a fixed number strictly below one. On an exact return a zero factor already suffices. Apply dominated convergence in the fixed disk to $V_-\subset\mathcal A$. These limits identify the limiting surplus even without knowing the area of $M\setminus\mathcal A$.

More precisely, put
$$
    R_n=\sum_U a_U\min\{1,p_U\log(n+1)/n\},\qquad
    \mathcal B_n=S_+-S_-+\delta_++\delta_- .
$$
With the analytic chart and derivative estimates of [CycleBlocks](CycleBlocks.md), we get
$$
 \begin{aligned}
 E(h)+m(M\setminus\mathcal A)+c_0 R_n
       &\le \mathcal B_n\\
       &\le E(H)+m(M\setminus\mathcal A)+C_0 R_n
                                     +2(\delta_++\delta_-)
 \end{aligned}                                                       \tag{6}
$$
for absolute $0<c_0<C_0$. This statement about tightness is separate from the finite certificate (2). In particular we need the additional estimates only for (6).

Here are the details. Use the inverse multiplier coordinate $g_U$, normalized by taking zero to the center, and write $p=p_U$. Within $U$ the polynomial $D_n$ has just the center as a possible zero, of order $l=\lfloor n/p\rfloor$. Indeed a factor $P_j$ vanishes precisely when $p$ divides $j+1$ at that center, and each zero is simple. One proof of simplicity is that the roots are algebraic integers by monicity and the derivative of $P_j$ is $1$ modulo $2$, so its value at such a root cannot vanish.

When $p>n$, Cubic excludes $V_-$ on all of $U$. For $p\le n$ the holomorphic function $D_n(g_U(\lambda))/\lambda^l$ is zero free, extends continuously to the boundary, and has modulus at least $(n+1)^{-3}$ there by Cubic. The same bound holds throughout the disk by the minimum principle. Therefore the portion left out includes
$$
                  |\lambda|\ge \exp(-5\log(n+1)/l).
$$
By [CycleBlocks (3)](CycleBlocks.md#1-normalizations-and-small-marks), $|g_U'(\lambda)|$ is comparable with $|g_U'(0)|$ times either one or $|1-\lambda|$, with uniform constants, and $|g_U'(0)|^2\asymp a_U$. Consequently an outer annulus of width $\sigma$ in the multiplier disk has image area comparable with $a_U\sigma$. This proves the lower bound for the missed attracting area.

For the upper bound, use [CycleBlocks (12)](CycleBlocks.md#8-whole-returns-on-the-critical-orbit):
$$
 \log |D_n(g_U(\lambda))|
       \le l\log|\lambda|+C(\log(2p)+Y_U+Z),
             \qquad Z=-\log(1-|\lambda|).
$$
Here $\sum_U a_U\exp(\beta Y_U)<\infty$ for some $\beta>0$ by the [center bound](OrbitMinimum.md#8-passing-to-centers). The total area where $Y_U$ or $Z$ exceeds $B\log(n+1)$ is $O((n+1)^{-2})$ on choosing $B$ sufficiently large, by that bound and the chart estimate. Elsewhere for $p\le n$, being outside $V_-$ implies $-l\log|\lambda|\le C'\log(n+1)$. Use the same annulus comparison and $l\ge n/(2p)$. The discarded area is absorbed by $R_n$ using the period-one component. Thus $m(\mathcal A\setminus V_-)\asymp R_n$. Adding the missing part of $M$, the exterior portion and the errors of (1) proves (6).

The analytic cost of using just two values is small. What remains in (6) includes the true exterior collar and the weighted tail of periods. In particular a fixed inverse power of $n$ for the full gap has not been established here.


The [finite tests](check_collar_flux.py) compare the angular and radial calculation with the boundary and pole terms from integration by parts for pairs of Laurent monomials, including the exterior pole. They also check both polynomial lists for simplicity through $n=8$ by exact greatest common divisors. The error bounds and limiting arguments are informal.
