# Moving all the area onto the boundary along parallel lines

Informal argument. Rotate coordinates once and for all and let $E_x=\{y:x+iy\in M\}$. In what follows $M$ denotes the rotated set, $dA=dx\,dy$, and the upper direction is increasing $y$. We use ordinary area without dividing by $\pi$.

**Result.** There is a positive measure $\nu$ of mass $|M|$ on $\partial M$ with the same $x$-projection as area on $M$. It has the following properties.

* It gives zero mass to the union of the boundaries of **all** attracting components. At transverse intersections with any such arc there is a local power bound on the conditional mass, both almost everywhere and in mean.
* It is mutually singular with harmonic measure from infinity.
* It arises by moving mass only upwards. The law of the move on each interval of a finite approximation is explicit, including its dependence on the position reached so far.

The direction is arbitrary and the exceptional lines can depend on it. The assertions concern this particular measure. We do not prove that all its conditional measures have no atoms. In particular, excluding every endpoint appearing in the attracting component sum does not tell us how to integrate over the remaining set. No finite scalar evaluation follows yet.

## 1. The one-dimensional measure

Write $C_\sigma(z)=\int (z-y)^{-1}\,d\sigma(y)$. For a measurable $E\subset[-2,2]$ put
$$
 F_E(z)=\exp\int_E\frac{dy}{z-y}
        =1+C_{\sigma_E}(z),\qquad z\notin[-2,2].                    \tag{1}
$$
This is the exponential form of the Markov transform. Here is a direct verification of all the facts we use. For a finite disjoint union of intervals $[a_j,b_j]$ in increasing order, merge touching intervals and ignore singletons. Then
$$
 F_E(z)=\prod_j\frac{z-a_j}{z-b_j},\qquad
 \sigma_E=\sum_j (b_j-a_j)
        \prod_{k\ne j}\frac{b_j-a_k}{b_j-b_k}\,\delta_{b_j}.
$$
All residues are positive and their sum is $|E|$ by expansion at infinity. Approximate a general $E$ in length of symmetric difference by finite unions. The transforms converge locally uniformly off $[-2,2]$. Weak compactness and uniqueness by polynomial moments give a unique positive measure of mass $|E|$, with weak continuity for this approximation.

The support is contained in the essential boundary, where every neighborhood sees positive length on both sides of membership. Indeed a full subinterval can be factored out, so $F_E$ continues holomorphically through any locally full or locally empty open interval with real values there. This excludes mass by Stieltjes inversion. Conversely, off the support the real analytic $1+C_{\sigma_E}$ is strictly decreasing unless the measure is zero. At a nonzero real value, continuation of its logarithm from the upper half-plane gives imaginary boundary value $0$ or $-\pi$ according to sign. This is also $-\pi\mathbf 1_E$ almost everywhere by Poisson convergence. A real zero gives a change from positive to negative and thus **is** on the essential boundary, despite lying off the support. These left endpoints are the only points to discard from the essential boundary.

For a precise version, off $\operatorname{supp}\sigma_E$ the indicator is locally either constant or a single upward step modulo null sets. Conversely any such neighborhood is off the support by factoring out the occupied interval. This characterization includes the case $|E|=0$.

Set
$$
 \nu(dx\,dy)=dx\,\sigma_{E_x}(dy),\qquad \ell(x)=|E_x|.
$$
Measurability follows from the expansion at infinity and polynomial approximation. By the support statement $\nu$ is carried by $\partial M$. It projects to $\ell(x)\,dx$ and has total mass $|M|$. Its first vertical moment satisfies
$$
 \int y\,d\nu=\int_M y\,dA+\frac12\int\ell(x)^2\,dx.              \tag{2}
$$
Indeed this is the coefficient of $z^{-2}$ in (1). The same weak approximation works in the plane whenever the approximating regions in a fixed box converge in area of symmetric difference. One can take a subsequence with summable errors and then use Fubini on the lines. This works both for decreasing escape sets and for finite lists of attracting components exhausting their union, in the latter case using [the exceptional area theorem](swarm/exceptional/ZeroExceptional.lean).

## 2. The upward motion

For $D\subset [y,2]$, let $P_D(y,\cdot)$ be the probability measure with Cauchy transform
$$
 C_{P_D(y,\cdot)}(z)=\frac{F_D(z)}{z-y}.                              \tag{3}
$$
If $D=[a,b]$ and $y\le a<b$, send a particle at $y$ to $b$ with probability $(b-a)/(b-y)$ and keep it at $y$ otherwise. This gives (3) by partial fractions, including when $a=y$. For finitely many ordered intervals apply the rule successively. Each step multiplies the transform by the corresponding factor. Weak approximation within $[y,2]$ proves existence, positivity and support in $[y,2]$ for general measurable $D$. The kernel is Borel in $y$ by moments. Its composition rule extends to arbitrary ordered pieces by multiplying (3). The probability of staying is
$$
 P_D(y,\{y\})=\exp\left(-\int_D\frac{dt}{t-y}\right),
$$
by taking $z\uparrow y$ from the left on the real axis in $(z-y)C_P(z)$, allowing infinite cost.

Inject unit density at the occupied points and apply the remaining transitions above each point. The output is exactly
$$
 \sigma_E=\int_E P_{E\cap(y,\infty)}(y,\cdot)\,dy .                    \tag{4}
$$
To see this, integrate the negative derivative of $\exp\int_{E\cap(y,\infty)}dt/(z-t)$ from below $E$ to above it. In particular, subdividing the incoming mass by its component of origin gives positive summands. Every null set for the total is null for each summand.

## 3. A local test for the remaining mass

Take $R>2$, $-2\le c\le 2$ and write
$$
 h_c(t)=|\mathbf1_E(t)-\mathbf 1_{\{t<c\}}|,\qquad
 J_\eta(c)=\int_{-R}^R h_c(t)\frac{|t-c|}{(t-c)^2+\eta^2}\,dt .
$$
For $\eta>0$, compare (1) with the single occupied interval $[-R,c]$. Taking real parts in the exponent gives
$$
 \eta |F_E(c+i\eta)|
   =\sqrt{(R+c)^2+\eta^2}\,\exp(-J_\eta(c)).
$$
By dominated convergence of $i\eta C_{\sigma_E}(c+i\eta)$ and monotone convergence of the integral,
$$
 \sigma_E(\{c\})=(R+c)\exp\left(-\int_{-R}^R
                                      \frac{h_c(t)}{|t-c|}\,dt\right).   \tag{5}
$$
The Poisson kernel gives the estimate
$$
 \sigma_E([c-\eta,c+\eta])\le -2\eta\Im F_E(c+i\eta)
                       \le 2\sqrt{(R+c)^2+\eta^2}\,e^{-J_\eta(c)}.        \tag{6}
$$
In particular each occupied piece of length $\ge d$ at distances between $d$ and $Cd$ above $c$, with $d\ge\eta$, contributes at least $1/(2C)$ to $J_\eta$. So does each such empty piece below $c$.

## 4. The satellite estimate

Let $U$ be an attracting component. On a compact transverse arc of its boundary write
$$
 \gamma(s)=g_U(e^{2\pi i s})=p(s)+i v(s),\qquad |p'(s)|\ge c_0>0 ,
$$
where $g_U$ is the inverse multiplier in the chosen coordinates. Use an arc inside $0<s<1$ and keep the bounds on a slightly larger arc. Near it the boundary is a graph. The local side occupied by $U$ is fixed.
If it is the upper side then $J_\eta(v(s))\ge\log(1/\eta)-O(1)$ by integrating just above the graph. We analyze the lower side case.

There are constants $\epsilon,\rho>0$ and $C\ge1$ depending only on this chart such that for each reduced $a/q$ on the larger arc with $q$ sufficiently large,
$$
 |s-a/q|\le\epsilon/q^2
 \quad\Longrightarrow\quad
 \left\{p(s)+i(v(s)+t):\frac{\rho}{q^2}\le t\le\frac{2\rho}{q^2}\right\}
            \subset V_{a/q},                                         \tag{7}
$$
where $V_{a/q}$ is the satellite attached to $U$ at $\gamma(a/q)$.

Here are details of the uniformity. The [inverse multiplier bounds](MultiplierSheets.md) give a fixed extension disk of radius $>1$ on which $|g_V-g_V(0)|\lesssim|g'_V(0)|$ for every component $V$. On this disk $g'_V$ cannot vanish away from 1. At a multiplier different from 1 the finitely many corresponding periodic points at the parameter are simple roots and continue analytically. For nearby multipliers a point realizing the extended sheet must be on one of these branches, by compactness of periodic points at bounded parameters. The product of the differences between their multipliers at $g_V(w)$ and $w$ vanishes locally identically. Thus one of the branches gives a local left inverse.

For $V=V_{a/q}$, putting $w=e^{2\pi i a/q}$, the [contact and derivative identities](MandelbrotArea/SatelliteContact.lean) give
$$
 g_V(1)=\gamma(a/q),\qquad g'_V(1)=-w g'_U(w)/q^2\ne0 .
$$
The family $g'_V/g'_V(0)$ for these satellites is locally bounded on the extension disk by Cauchy's estimates. It has no zeros and equals one at zero. By compactness and Hurwitz the values at 1 are bounded away from zero uniformly. Hence $|g'_V(0)|\asymp|g'_V(1)|\asymp q^{-2}$ on this arc, with the higher derivatives at and near 1 bounded by $O(q^{-2})$.

In the rescaled coordinate $Z=q^2(z-\gamma(a/q))$, the inverse branch of $g_V$ at 1 has expansion
$$
 1-\frac{Z}{w g'_U(w)}+O(|Z|^2)
$$
on a uniform neighborhood of zero. Indeed the normalized forward maps have derivative bounded below and uniform second derivative bound, so the linear term dominates the remainder on a fixed small circle and Rouché gives uniform local inversion. The normal $w g'_U(w)$ points out of the parent. By transversality $\Re(i/(w g'_U(w)))$ is uniformly positive. Thus the whole segment $Z=i[\rho,2\rho]$ and a fixed neighborhood of it map inside the unit disk for small fixed $\rho$. The shift $q^2(\gamma(s)-\gamma(a/q))$ is uniformly small for small $\epsilon$. This proves (7).

## 5. Many distinct scales with high probability

Write $p_n/q_n$ for the continued fraction convergents of $s\in(0,1)$, with digits $a_n$. Use Lebesgue probability on the whole interval. With a fixed integer $A>1/\epsilon$, every hit $a_{n+1}\ge A$ gives $|s-p_n/q_n|\le\epsilon/q_n^2$. Choose $n_0$ large enough so that for $s$ in the compact arc all convergents with $n\ge n_0$ belong to the larger arc and have sufficient denominator. This choice can be made uniformly by the Fibonacci lower bound.

Conditioned on the first $n$ digits, the continued fraction tail in $(0,1)$ has density proportional to $(q_n+q_{n-1}t)^{-2}$ by the fractional linear inverse. The normalized density lies between $1/4$ and $4$. In particular the conditional hit probability is at least $\delta=1/(4A)$. For the number $H_N$ of hits at $n_0\le n<N$, iterated conditioning gives for each $b>0$
$$
 \mathbb E e^{-b H_N}\le (1-\delta(1-e^{-b}))^{N-n_0}.                  \tag{8}
$$
Also the conditional expectation of $(a_{n+1}+1)^{1/2}$ is bounded by an absolute $K$ by integration. Since $q_N\le\prod_{j=1}^N(a_j+1)$, there is an absolute $L$ with
$$
 \Pr(q_N>e^{LN})\le K^N e^{-LN/2}\le e^{-N}.                            \tag{9}
$$
Take $N=\lfloor\log(\rho/\eta)/(2L)\rfloor$. Outside the exceptional set in (9), (7) gives $H_N$ disjoint occupied segments as in §3 with $C=2$ and $d\ge\eta$. They are disjoint since distinct reduced fractions give [distinct children](MandelbrotArea/AllSatellites.lean). Thus $J_\eta(v(s))\ge H_N/4$ there. Combining (6), (8) and (9), and changing variables $x=p(s)$, gives for some $\alpha>0$, with $c(x)=v(p^{-1}(x))$ and $I$ the chart projection,
$$
 \boxed{\displaystyle
 \int_I \sigma_{E_x}([c(x)-\eta,c(x)+\eta])\,dx
                  \ \lesssim_I\ \eta^\alpha .}                        \tag{10}
$$
The same estimate holds if $E_x$ is cut from any measurable region in the box that contains the satellites used in (7) for $q\le\sqrt{\rho/\eta}$, in the lower side case. In the upper side case it suffices to include the parent. For instance, truncating to all periods $\le B$ gives the bound $O_I(B^{-2\alpha})$ for the integrated mass at the exact graph by choosing $\eta=\rho(\operatorname{period}(U)/B)^2$.

By Markov's inequality at dyadic $\eta$ and summability, the mass in (10) is $O_x(\eta^{\alpha/2})$ at almost every $x$, using monotonicity between dyadic scales for the fixed set. In particular no atom survives there. The boundary charts are analytic and their projections are nonconstant, so the remaining roots and exceptional tangencies give a null set of projections. Countably many charts suffice for all components. We obtain
$$
 \nu\left(\bigcup_{U}\partial U\right)=0 .                              \tag{11}
$$

## 6. Comparison with harmonic measure

The bound $\nu(\{x+iy:x\in B\})=\int_B\ell(x)\,dx\le4|B|$ shows that $\nu$ vanishes on every set of zero one-dimensional Hausdorff measure, by orthogonal projection.

By [Graczyk and Świątek, Corollary 4.1](https://numdam.org/item/10.1016/j.crma.2011.01.010.pdf#page=5), harmonic measure on the Mandelbrot boundary gives full mass to twist points. On twist points harmonic measure is carried by a set of zero length, by McMillan and Makarov as stated in [Bishop and Jones, p. 512](https://www.math.stonybrook.edu/~bishop/papers/HM_and_Arclength.pdf#page=2). To use the bounded-domain formulation, invert about an interior point of $M$. The exterior together with infinity becomes a bounded simply connected domain, the boundary transformation is bi-Lipschitz, and a nonzero local conformal derivative preserves twisting. Hence the original harmonic measure is mutually singular with $\nu$.

Equations (4) and (11) leave a concrete question. The starting measure is carried by the attracting components up to an area-null set. Every component's output gives zero mass even to the boundaries of all the others combined. Identifying that output on the residual boundary by an independently normalized law would allow its mass to be tested against known quantities. Neither (1) nor the conditional probabilities in (3) supply such a normalization. In particular (10) is a local bound on the loss of weight at previously visible endpoints, with chart-dependent constants. It gives no rate for the total missing area and no reduction of the target to a finite expression.
