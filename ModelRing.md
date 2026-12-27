# A polynomial lower bound for the first satellite modulus

Write $f_c(z)=z^2+c$, $G_c(z)=\lim_{j\to\infty}2^{-j}\log^+|f_c^j(z)|$ and $e(t)=\exp(2\pi i t)$. We use the convention that a round annulus of radii $r<R$ has modulus $\log(R/r)/(2\pi)$. All comparison constants below are absolute.

Let $H$ be the satellite attached to the main cardioid at the reduced turn $a/q$ and $S$ the satellite attached to $H$ at the reduced turn $a'/q'$, with $q,q'\ge2$. Write $N_H,N_S$ for their closed tuning copies, including the roots. Let $c$ be **any superattracting center in $N_S$**, so $0$ is periodic for $f_c$. In particular the center can have any continuation after these two attachments, with primitive or satellite steps in any order. Put $f=f_c$ and $F=f^q$. Denote by $K$ the canonical small filled Julia set of this first satellite return in the phase containing the critical point $0$.

**Theorem.** There are Jordan disks $V\Subset U$ such that $F:V\to U$ is proper of degree two with filled Julia set $K$, and

$$
   K\subset V,\qquad U\subset\{G_c<1\},\qquad
   \operatorname{mod}(U\setminus\overline V)
       \ \gtrsim\ \frac{q}{A^2(1+\log A)^2}
       \ \gtrsim\ (qq')^{-8},
   \qquad A=q^3q'\max(q,q').
   \tag{1}
$$

At the center of $H$ itself the same construction gives modulus $\gtrsim q^{-5}(1+\log q)^{-2}$, corresponding to $A=q^3$ without any second attachment.

The geometric estimate behind (1) uses only the first dividing fixed point $\alpha$, whose $q$ rays have rotation number $a/q$. Write

$$
  \lambda=f'(\alpha)=2\alpha,\qquad
  \ell=\log|\lambda|,\qquad \tau=q\ell,\qquad
  \eta=\min\{1/10,\ell\}.
$$

We will obtain

$$
    \operatorname{mod}(U\setminus\overline V)
         \ \gtrsim\ \frac{q\eta^2}{(1+|\log\eta|)^2}.
    \tag{2}
$$

The second attachment gives the lower bound for $\ell$. In the dynamical plane we estimate how far down the external rays one must go to enter controlled linearizing disks. We also exclude entries by other branches of the linearizing map. This lets us add disks about the two vertices of the return puzzle, move the ray sides slightly and bound the modulus by a test metric.

## 1. The dividing multiplier

References prefixed by J are to [Jaswal, *Local connectivity of the Mandelbrot set at satellite parameters with unbounded denominators*, version 1](https://hexagonmath.org/2612.06501v1). We use the satellite multiplier charts and two parameter rays at a root from that paper. We recall all quantitative inputs where used. For the classical wake and tuning descriptions see also [Milnor, §§6, 8, 9](https://arxiv.org/pdf/math/9905169#page=28) and [Lyubich, §§5.2–5.3](https://arxiv.org/pdf/math/9903201#page=46).

Set $\xi=e(a/q)$ and $\xi'=e(a'/q')$. Let $g_H$ be the inverse multiplier on the unit disk, $c_H=g_H(0)$, $s_H=|g_H'(0)|$, and $r_H=g_H(1)$ the root. By J Theorem 2.1 and Lemma 2.2, $g_H$ is univalent on a disk of absolute radius about $1$, its derivative there on a smaller disk has modulus comparable to $s_H$, and

$$
  s_H\asymp |g_H'(1)|=
       \frac{|1-\xi|}{2q^2},\qquad
  r_H=\frac{\xi}{2}-\frac{\xi^2}{4}.
  \tag{3}
$$

Here we used $g_H'(1)=-\xi g_{\rm main}'(\xi)/q^2$ and $g_{\rm main}(u)=u/2-u^2/4$.

We prove on all of $N_S$ that

$$
  |c-r_H|\gtrsim s_H D,\qquad
  |\lambda-\xi|\gtrsim q^{-2}D,\qquad
  \ell\gtrsim q^{-3}D^2=A^{-1},
  \qquad D=\min\{1/q',1/\sqrt{qq'}\}.
  \tag{4}
$$

### 1.1. Identifying the local inverse in the wake

Let $W$ be the open wake of $H$. Its boundary on the sphere consists of the two parameter rays landing at $r_H$, the root and infinity. By J §2.4 the multiplier $M_H(c)$ of the continued period-$q$ cycle is holomorphic on $W$ and agrees with the ordinary multiplier on $H$. We need to know that the inverse of the chart in (3) gives this particular continuation near the root, including on the portion of the wake we will use.

Fix a small absolute $\rho>0$ such that $g_H$ is univalent on $B(1,2\rho)$ and J Lemma 2.3 applies throughout $B(1,\rho)\setminus\{1\}$ with $v=\log\mu$, $\log 1=0$, $|2\pi i/v|>R_T$ in that lemma. Here $B(z,r)$ denotes a Euclidean disk. Put

$$
        \Omega=g_H(B(1,\rho)),\qquad T_q=1+\log^2(2q).
$$

We claim that for some absolute $\epsilon>0$,

$$
    M_H(c)=g_H^{-1}(c)
    \qquad(c\in W\cap g_H(B(1,\epsilon/T_q))),
    \tag{5}
$$

where the inverse is taken on $\Omega$.

For large $q$, J Proposition 17.12(b),(c) puts both terminal parameter ray arcs at depths $qd$, for every real $d\ge C T_q$, inside $\Omega$. In detail, its parameter at this depth is $g_H(e^v)$ with

$$
              |v|\le\frac{\pi+1/4}{\lfloor d/2\rfloor},
              \qquad G_c(0)=2^{-qd}.
$$

Here depth refers to the critical point, so the parameter potential is $G_c(c)=2^{1-qd}$, as in J §17.1. By J §§14.1 and 17.1 the estimates through this proposition allow any satellite component of the main molecule with denominators bounded by the auxiliary $p$ used there. We take $p=q^2$, so that the last denominator $k=q$ tends to infinity and $1+\log^2(2p)\asymp T_q$. Increasing $C$ puts the displayed logarithms inside the fixed chart. These arcs cover the whole of the two tails since both rays are parametrized by all the stated depths.

Conversely let a boundary ray point have chart coordinate $|\mu-1|<\epsilon/T_q$. By J Corollary 4.2(a), $|\mu-1|\le c_*/N$ implies $G_c(0)<2^{-Nq}$ with an absolute $c_*>0$. Take $N=\lceil C T_q\rceil$ and decrease $\epsilon$. The ray point belongs to one of the two tails. Thus all of $\partial W$ in the smaller chart lies on a compact connected subarc $I$ of $\partial W$ in $\Omega$, formed by the two tails and $r_H$. For bounded $q$ there are only finitely many choices of $H$. Landing gives terminal arcs inside $\Omega$ for each, and the remaining closed parts of the rays stay a positive spherical distance from the root. Decreasing $\epsilon$ once more gives the same conclusion.

The Jordan–Schoenflies theorem gives a connected inside collar of $I$ in $W\cap\Omega$ that contains the intersection of $W$ with a neighborhood of $I$. Indeed, straighten $\partial W$ to a circle and use a thin annular sector along a slightly extended image arc. Any point of $W$ in the smaller chart can be joined to this collar within $W\cap\Omega$. Follow the image under $g_H$ of the straight segment to $1$ up to its first exit from $W$. That exit lies on $I$, so the path meets the collar before exiting. The smaller chart contains an open part of $H$ on which the two functions agree. All points in (5) belong to the component of $W\cap\Omega$ meeting this part of $H$, proving (5) by the identity theorem.

### 1.2. Clearance from the first root

By J Lemma 2.6 and §2.4, $N_S\subset W$, it misses $r_H$, and it meets neither the open component $H$ nor the open main cardioid. If $c$ lies outside the smaller chart of (5), Koebe's quarter theorem and (3) give

$$
              |c-r_H|\gtrsim s_H/T_q\gtrsim s_H D,
$$

since $T_q\lesssim\sqrt q$. Inside the chart put $\mu=M_H(c)=g_H^{-1}(c)$ and $v=\log\mu$. Koebe distortion and J Lemma 2.3(c) give

$$
              |c-r_H|\asymp s_H |v|,\qquad
              0\le\Re v\le C|v|^2.
              \tag{6}
$$

At the root of $S$ we have $\mu=\xi'$, hence $|v|\ge2\pi/q'$. Elsewhere on $N_S$, the period-$q$ cycle is repelling, with $q'$ rays permuted by $f^q$ with rotation number $a'/q'$ at each point, by J Proposition 3.1(b),(c). Apply the first inequality of J Proposition 3.7 to the **full quadratic**, with $m=q$ and $q'$ rays in that proposition. The external multiplier is $2^{qq'}$. For an integer $j$ this gives

$$
    |q'v-2\pi i a'+2\pi i q'j|^2
             \le 2qq'\log 2\,\Re v.
    \tag{7}
$$

The factor $q'$ on the integer ambiguity matters. The period in J Proposition 3.7 is $q'$ times a logarithm of $\mu$ minus $2\pi i a'$, by the cyclic order of the lifts of the rays. If $|v|<\pi/q'$, the modulus on the left before squaring is at least $\pi$ because $q'\nmid a'$. Then (6) and (7) give $|v|\gtrsim1/\sqrt{qq'}$. The alternative $|v|\ge\pi/q'$ proves the desired bound directly. This establishes the first inequality of (4).

Since $c=\lambda/2-\lambda^2/4$,

$$
          4(c-r_H)=(\lambda-\xi)(2-\lambda-\xi).
$$

If $|\lambda-\xi|\le|1-\xi|$, the second factor has modulus at most $3|1-\xi|$, so (3) gives the second inequality of (4). Otherwise use $|1-\xi|\ge4/q$.

On $N_H\setminus\{r_H\}$ the dividing fixed point is repelling with $q$ external rays in one cycle of rotation number $a/q$, by J Proposition 3.1(b) applied to the main cardioid. Applying J Proposition 3.7 to the full quadratic with $m=1$ gives a logarithm $l$ of $\lambda$ such that

$$
        |l-2\pi i a/q|^2\le (2\log 2)\ell/q.
        \tag{8}
$$

It follows that $0<\tau\le2\log 2$. Exponentiating along this segment gives $|\lambda-\xi|\le4|l-2\pi i a/q|$, proving the last inequality of (4). At $c_H$ the distance to $r_H$ is at least $s_H/4$ by Koebe's theorem. The last two arguments with $D=1$ give $\ell\gtrsim q^{-3}$ there.

## 2. Phases and the common vertex

From here on $c$ is a center as in the theorem. Write $G=G_c$, $\mathcal K_c=\{G=0\}$ and $z_i=f^i(0)$. Let $L$ be the small filled set in the critical-value phase. We recall the exact tuning facts being used. By J Proposition 3.1(a) and its proof, on $N_H\setminus\{r_H\}$ there are locally moving disks $B'\Subset B$ containing $z_1$ with $F:B'\to B$ proper of degree two and connected filled set $L$ containing $z_1$. The set $L$ is full and canonical, and $z_i\notin L$ for $2\le i\le q$. See also [McMullen, Theorems 7.1 and 7.3](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=103) for uniqueness and intersections of the small filled sets.

Pulling both disks back by $f$ gives the restriction in the critical phase. Indeed, the full preimages are disks since $z_1$ is in both target disks. The commutation $Ff=fF$ shows properness on these preimages and degree two by multiplication of degrees. The filled set is $K=f^{-1}(L)$. It contains $0$, so the critical point of this degree-two restriction stays in its domain. Thus $K$ is connected and full, as can also be seen by taking successive preimages of the smaller disk, each a disk containing the critical value of the restriction. By full invariance in the restriction,

$$
       0\in K,\qquad K=-K,\qquad f(K)=L,\qquad
       F(K)=K,\qquad f^{q-1}(L)=K.
       \tag{9}
$$

In particular $z_q\in K$. The degree at $0$ of $F$ is two. Indeed there is no earlier return to $0$ since such a return at time $i<q$ would give $z_{i+1}=z_1\in L$.

### 2.1. Incidence for arbitrary continuations

The point $\alpha$ belongs to $L$ and hence to $K$. To see this, first take $c=c_H$. The immediate basin of $z_1$ under $F$ has $\alpha$ on its boundary by J Lemma 5.2(a). This basin is contained in $L$. In fact $z_1$ is then a superattracting fixed point of $F$ in $L$, and $\partial L$ lies in the Julia set of $f$. For the latter assertion, a point of $\partial L$ in the interior of $\mathcal K_c$ would have a neighborhood where all $F^j$ are uniformly bounded. Equicontinuity there and $L\Subset B'$ would give a neighborhood whose orbits all stay in $B'$, which is impossible. Thus the basin cannot cross $\partial L$, proving incidence at $c_H$.

Now use the connected parameter set

$$
          N_S\ \cup\ \{g_H(t\xi')\mid 0\le t\le1\}.
$$

It contains $c_H$ and lies in $N_H\setminus\{r_H\}$. The dividing fixed point moves continuously there by J Proposition 3.1(b) for the main cardioid. As it is fixed by $F$, membership in $L$ is equivalent to membership in $B'$. This condition is open by the motion of the disks. It is closed as well, since a fixed point cannot lie on the source boundary, which maps to the target boundary disjoint from $\overline{B'}$. The argument is local in the parameter by uniqueness of $L$. This proves incidence on the whole connected set. In particular it requires no restriction on the itinerary after the second satellite.

### 2.2. Single accesses in the straightenings

We give details of the connectivity needed below. By [Douady and Hubbard's straightening theorem](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf), the two restrictions at our center straighten to quadratics with periodic critical point. For the critical phase this follows from periodicity of $0$. For the other phase, $F$ maps its unique critical point in the restriction to $z_1$, since $0\in f^{q-1}(L)$ and $F=f\circ f^{q-1}$. This critical point is on the periodic orbit of $z_1$, as $z_1$ has only its double preimage in the restriction. Thus both straightened maps are hyperbolic.

For each quadratic here with a periodic critical point the inverse Böttcher map extends continuously to the unit circle. One proof uses the plane with the finite critical orbit removed. If the period is at least two this surface is hyperbolic, and its preimage under the quadratic is a proper subdomain on which the polynomial is a covering onto the surface. By strict Schwarz–Pick inclusion the inverse branches contract the hyperbolic metric of the surface by a common factor less than one on the compact set of exterior points of height at most $1$ together with the Julia set. This compact set misses the removed orbit and its preimages, which lie in attracting basins. More precisely the contraction ratio at a preimage is the density of the surface divided by the density of its preimage domain. Ray segments between heights $1/2$ and $1$ have uniformly bounded length in this metric. Their successive lifts have geometrically decreasing lengths, proving uniform convergence of the ray parametrizations as height tends to zero. The period-one map is $z^2$. The boundary map is onto the Julia set by compactness.

In each straightening the image of $\alpha$ is the fixed point $\beta$ with external angle zero. Indeed an external ray of $f$ landing at $\alpha$ is fixed as a germ by $F$, and its tail lies outside both small filled sets. The straightening takes it to an exterior path landing at a fixed point of the model. Its cluster set in the model Böttcher coordinate is a connected subset of the unit circle in a single boundary fiber. Such a fiber contains no nontrivial arc, by Schwarz reflection applied after subtracting the constant value. Hence there is just one limiting angle for the path. The conjugacy and invariance of the germ force that angle to be fixed by doubling, hence zero.

Only the ray at zero lands at $\beta$. The angles landing there map injectively to themselves under doubling and preserve cyclic order, by local conformality at $\beta$ and the order of disjoint rays. With zero fixed, doubling is strictly increasing on the other members of this fiber represented in $(0,1)$. An angle in $(0,1/2)$ would have a strictly increasing orbit in this order, impossible once it reaches $[1/2,1)$. An angle in $(1/2,1)$ would have a strictly decreasing orbit, impossible since its distance from $1$ doubles until it reaches $(0,1/2]$. The angle $1/2$ violates injectivity. The other preimage $-\beta$ likewise has just one ray by the regular inverse branches. In $K$ the two preimages of $\alpha$ are exactly $\pm\alpha$ by (9) and degree two.

Deleting a point with one access from a model filled Julia set leaves it connected. Its boundary minus that point is the continuous image of a circle with one point removed, and each bounded Fatou component has another boundary point in this connected set. The filled set is locally path connected. Indeed on the Julia set nearby points can be joined by small paths using the boundary parametrization, since preimages of nearby points must be close to the compact fiber of the given point. Nearby interior points can first be joined to nearest boundary points by straight segments in the filled set. This also gives local path connectivity after deleting a point. Transporting by straightening proves in particular that $L\setminus\{\alpha\}$ and $K\setminus\{-\alpha\}$ are path connected.

## 3. The two puzzle disks

Write $\Psi$ for the inverse Böttcher map of $f$, normalized by $\Psi(w)/w\to1$ at infinity. In the exterior use angle $\theta$ in turns and height $g>0$, so the point is $\Psi(e(\theta)\exp g)$ and $f$ doubles both coordinates. Reflection through zero translates the angle by $1/2$, since $\Psi(-w)=-\Psi(w)$ by evenness of $f$ and the normalization.

Let $\Theta$ be the $q$ angles landing at $\alpha$. Doubling acts by one cyclic rotation on them, hence also on their gaps considered by endpoints. Each gap of length $s$ has image gap length $2s-\lfloor2s\rfloor$. No gap has length $1/2$ by injectivity on $\Theta$. Summing these lengths gives exactly one gap longer than $1/2$, and cycling from its image gives the list

$$
              b,\ 2b,\ \ldots,\ 2^{q-1}b,
              \qquad b=(2^q-1)^{-1}.
$$

The rays and the common landing point divide the plane into the corresponding sectors. Every sector of angle length less than $1/2$ maps conformally to the sector between its image sides. In fact off the two image rays and their landing point, the number of preimages in the sector counted with multiplicity is constant on each of the two complementary regions, by properness away from the image of the boundary. Counting at large height gives one in the indicated region and zero in the other. Openness rules out an interior point mapping to a boundary ray or its endpoint. Consequently $z_1$ lies in the shortest sector. In any other sector it would have a regular preimage, and it cannot lie on the rays or at the repelling point. Thus $z_1,\ldots,z_q$ visit the distinct sectors in the displayed order of lengths.

Let $h_0=b/100$. Cut the shortest sector at height $2h_0$ and let $Y$ be its full preimage under $f$. The cut sector is a Jordan disk containing $z_1$, so $Y$ is a Jordan disk containing $0$. It has two caps at height $h_0$ with angular intervals of width $b/2$, and four ray sides ending in pairs at $\alpha$ and $-\alpha$. Each cap has one end with angle in $\Theta$. Indeed each end of the shortest gap has just one predecessor in $\Theta$, and the two predecessors cannot be on the same cap since their spacing is at least $b$. The other two labels are the half-turn translates. All distinct labels among $\Theta$ and these translates are separated by at least $b/2$, since $2^q-1$ is odd and each angle in $\Theta$ is fixed by $2^q$ and thus a multiple of $b$.

Since $L\setminus\{\alpha\}$ is connected, contains $z_1$ and misses the rays, it lies in the shortest sector. Hence

$$
         K\setminus\{\alpha,-\alpha\}\subset Y,\qquad
         z_q\in Y,\qquad z_i\notin\overline Y\quad(1\le i<q).
         \tag{10}
$$

For the last assertion apply the sector calculation to $f(z_i)$. All critical values of $F$ are among $z_1,\ldots,z_q$, so $z_q$ is its only critical value in $\overline Y$.

Let $X$ be the component of $F^{-1}Y$ containing $0$. It is a Jordan disk of degree two over $Y$. Indeed, deleting the fiber over $z_q$ leaves a connected cover of the punctured disk. Its monodromy is transitive and generated by one loop, so is a single cycle whose length is the local degree two at $0$. The boundary is unramified, and lifting a collar of the target boundary gives one Jordan boundary curve, by the same monodromy. Since $F(\partial Y)\cap Y=\varnothing$ by the fixed and reflected labels and the cap heights, $X\subset Y$.

Both $\alpha$ and $-\alpha$ are on $\partial X$. Take a simple arc in $K$ from $z_q$ to $\alpha$ avoiding $-\alpha$, using §2.2. Lift it by the canonical degree-two restriction on $K$. Both lifts start at $0$ and lie in $X$ until the endpoint by (10). The endpoints are $\alpha,-\alpha$. At $\alpha$ the inverse germ of $F$ preserves each of the two original sides as a germ, since their angles are fixed by $2^q$. Uniqueness of the lifts then gives these very sides of $\partial X$ up to height $2^{-q}h_0$, and reflection gives the same at $-\alpha$. The remaining ray sides of $\partial X$ map to the sides of $\partial Y$ landing at $-\alpha$. All its caps have height $2^{-q}h_0$.

## 4. A uniform estimate on the lifted rays

We work in a linearizing coordinate at $\alpha$. Let $P$ be the Poincaré function

$$
   P(0)=\alpha,\qquad P'(0)=1,\qquad P(\lambda u)=f(P(u)).
$$

For clarity, if $P(u)-\alpha=\sum_{j\ge1}a_j u^j$, then $a_1=1$ and

$$
      (\lambda^j-\lambda)a_j=\sum_{i=1}^{j-1}a_i a_{j-i}\qquad(j\ge2).
$$

Since $|\lambda^j-\lambda|\ge(j-1)(|\lambda|-1)$, induction gives $|a_j|\le(|\lambda|-1)^{1-j}$. This constructs the germ and the functional equation extends it to an entire function. On $|u|\le c_1\eta$ for an absolute $c_1>0$ we have $|P'(u)-1|\le1/4$, so the chart there is uniformly bi-Lipschitz. Decrease $c_1$ to have $G(P(u))<1$ there. Indeed $|\lambda|^q\le4$, $|\alpha|\le2$, so the first two iterates have modulus at most $3$ by the same chart on a slightly larger disk. Use $G(z)\le\log(|z|+2)$, which follows by iteration from $|c|\le2$.

### 4.1. Half-plane maps and energy

For $\theta\in\Theta$ and $\Re w>0$ define a holomorphic map $E_\theta$ by first taking the small inverse of $P$ in

$$
       P(E_\theta(w))=\Psi(e(\theta)\exp w)
       \tag{11}
$$

for $w$ near zero in this half-plane. This is possible by boundary continuity. Local injectivity gives

$$
       E_\theta(2^q w)=\lambda^q E_\theta(w),\qquad
       E_{2\theta}(2w)=\lambda E_\theta(w).
       \tag{12}
$$

Extend by the first equation, shrinking $w$ before evaluating the germ. Both equations and (11) then hold on the entire half-plane. The maps never vanish, since their images under $P$ escape. They are injective and have disjoint images. Indeed if two values coincide, shrink both arguments by $2^{qj}$ for every large $j$ and use (11) and (12). Equality of the exterior coordinates first forces equality of the angles by passage to the limit, and then equality of the arguments.

Take any holomorphic logarithm $L_\theta=\log E_\theta$. Put $H_\theta(t)=L_\theta(\exp t)$ on $|\Im t|<\pi/2$ and $T=q\log 2$. By (12),

$$
       H_\theta(t+T)=H_\theta(t)+\sigma,\qquad \Re\sigma=\tau,
$$

with constant $\sigma$ independent of the angle by the second identity in (12). A half-open cell of this strip of horizontal length $T$ injects into the torus $\mathbb C/(\sigma\mathbb Z+2\pi i\mathbb Z)$ under $H_\theta$. An equality modulo the lattice can be reduced to equality of two $E$-values by shifting by an integer multiple of $T$ in the source. The same argument proves disjointness of the $q$ cell images. Their areas are equal by the second identity in (12) and periodicity of the derivative. Therefore for every real $x$,

$$
     \int_{\substack{x<\Re t<x+T\\|\Im t|<\pi/2}}
                     |H_\theta'(t)|^2\,dA(t)
           \le 2\pi\tau/q=2\pi\ell.
     \tag{13}
$$

This is the strip area argument of J Lemma 3.6 with the accesses kept separate.

Submean on fixed-radius disks centered on the real line gives $\int_0^T|H_\theta'(x)|^2\,dx\lesssim\ell$. Indeed the disks use a bounded number of cells since $T\ge2\log 2$, and integration over their centers costs bounded multiplicity. Cauchy–Schwarz on any part of a period and then periodicity give

$$
     \Re H_\theta(x)=\Re L_\theta(1)+\frac{\ell x}{\log2}
                                      +O(\sqrt\tau),\qquad x\in\mathbb R.
     \tag{14}
$$

For $|y|<\pi/2$ one also has

$$
     |H_\theta(x+iy)-H_\theta(x)|
           \lesssim\sqrt{\ell\big(1+\log(1/\cos y)\big)}.
     \tag{15}
$$

To see this, split the vertical segment into pieces at dyadic distances from the nearer edge of the strip. Divide each piece into a bounded number of intervals of length at most one eighth of its minimum distance to that edge. Submean bounds the image increment over each interval by a constant times the square root of the integral of $|H_\theta'|^2$ over a disk centered at its midpoint of radius half the minimum distance. These disks have bounded multiplicity and occupy a bounded number of cells. There are $O(1+\log(1/\cos y))$ intervals, so (13) and Cauchy–Schwarz give (15).

### 4.2. Absolute normalization

Every $u$ for which $P(u)$ escapes has the form $E_\theta(w)$ with $\theta\in\Theta$ and $\Re w=G(P(u))$. In fact $P(\lambda^{-qj}u)\to\alpha$ through the exterior. The angles of these points approach the finite set $\Theta$ in distance by boundary continuity. Consecutive angles are related by multiplication by $2^q$ going from $j+1$ to $j$. Every element of $\Theta$ is fixed under that multiplication. Once both errors are smaller than the minimum spacing divided by $3(2^q+1)$, the closest angles in $\Theta$ must agree, and the signed error at $j+1$ is the error at $j$ divided by $2^q$. The heights satisfy the same scaling. Thus for large $j$ the points have coordinates $e(\theta)\exp(2^{-qj}w)$ with a single $w$, and in the local chart $E_\theta(2^{-qj}w)=\lambda^{-qj}u$. Equation (12) proves the assertion. The imaginary part of $w$ can be large.

We claim the uniform bounds

$$
             \log(c_1\eta)\le\Re L_\theta(1)\le C.
             \tag{16}
$$

The lower bound follows from $G<1$ in the local chart of radius $c_1\eta$. For the upper bound Cauchy's estimate and $P'(0)=1$ give some $|u|=10$ with $|P(u)|\ge10$. Such a point has height greater than one since $|f(z)|\ge(1-2/100)|z|^2$ there and thereafter. By the preceding representation and (12), for any prescribed $\theta$ there is a $w$ with $\Re w\ge1$ and $E_\theta(w)=\lambda^j u$ for some $0\le j<q$. Write $x=\log|w|\ge0$ and $y=\arg w$. Then $\log(1/\cos y)\le x$. By (14) and (15),

$$
     \Re L_\theta(1)\le
        \log 10+\tau+C\sqrt\tau-\ell x/\log2
                              +C\sqrt{\ell(1+x)}\le C'.
$$

The last inequality uses $\tau\le2\log 2$ and the bounded maximum of a square root minus a positive linear term in $\ell x$. This proves (16) without any estimate of winding in the exterior coordinate.

## 5. Control near the vertices

For $r\le c_1\eta$ put $D_\pm(r)=\pm P(B(0,r))$. We may take $c_1$ so small that these two disks are disjoint, since $|\alpha|>1/2$. At each of the four labels $\theta_0$ of the sides of $Y$ consider the wedge

$$
           \Psi(e(\theta_0+v)\exp g),\qquad
           |v|\le g/10,\qquad 0<g\le h_0.
           \tag{17}
$$

A label in $\Theta$ is called a plus label and its half-turn translate a minus label. In the plus case the prescribed chart value is $E_{\theta_0}(g+2\pi i v)$. In the minus case reflect the point through zero and use the corresponding plus label.

### 5.1. Entries into the correct chart

Fix absolute constants $C_0,B_0$ in this order, both sufficiently large, and let

$$
      R=e^{-B_0}\eta^4,\qquad
      \Lambda=C_0\frac{B_0+4|\log\eta|}{\eta},\qquad
      g_*=h_0e^{-\Lambda}.
      \tag{18}
$$

Take $\Lambda>2q\log2$, using $q\eta\le2\log2$. We will use the following facts.

* Both $D_\pm(R)$ have height everywhere below $2^{-q}h_0/10$.
* A wedge can meet $D_+(R)$ only for its plus label and only by its prescribed chart value. The reflected assertion holds for $D_-(R)$.
* For $g\le g_*$ each wedge lies in $D_\pm(\epsilon_0 R)$ at its own vertex, for any fixed small absolute $\epsilon_0>0$ required below, by increasing $B_0$.
* If a point of a wedge at height $g$ belongs to $D_\pm(r)$ with $r\le R$, every point of that wedge at height at most $g$ lies in $D_\pm(C_2r)$ for an absolute $C_2$, provided $C_2 r\le c_1\eta$.

For the first fact the initial $4q+20$ iterates of $P(u)$ for $|u|\le R$ stay of modulus at most $3$. Indeed $|\lambda|^{4q+20}$ is absolutely bounded by (8), and $B_0$ can be chosen so that the arguments $\lambda^j u$ stay in the chart. The reflected point has the same image after one step. Thus $G\le2^{-4q-20}\log 5$ on the two disks.

For $w=g+2\pi i v$ as in (17), $\log |w|=\log g+O(1)$ and $|\arg w|$ stays a fixed distance from $\pi/2$. Equations (14)–(16) give for the prescribed determination

$$
      \log |E_\theta(w)|
          =\Re L_\theta(1)+\frac{\ell\log g}{\log 2}+O(1).
      \tag{19}
$$

In particular $g\le g_*$ gives the upper bound $C-\ell\Lambda/\log2$ for this logarithm. By (18) and $\ell\ge\eta$ the prescribed value then has modulus less than $\epsilon_0 R$. The point is in the correct chart and the local inverse is unique there.

For $g_*\le g\le h_0$ suppose a point of (17) lies in $D_+(R)$ and write it as $P(u)$ with $|u|<R$. By §4.2 there are $\theta\in\Theta$ and $j\in\mathbb Z$ for which

$$
       u=E_\theta(w),\qquad
       w=g+2\pi i(\theta_0+v-\theta+j).
$$

Unless this is the prescribed determination of a plus label, spacing from §3 gives $|w|\gtrsim 2^{-q}$. Put $x=\log|w|$. Then $x\ge-Cq$ and $-\log g\le Cq+\Lambda$. Applying (14)–(16) with $\cos(\arg w)=g/|w|$ gives

$$
 \begin{aligned}
    \log|u|
       &\ge\log(c_1\eta)-C+\ell x/\log2
                           -C\sqrt{\ell(1+x-\log g)}\\
       &\ge\log(c_1\eta)-C'-C'\sqrt{\ell\Lambda}.
 \end{aligned}
 \tag{20}
$$

For $x<0$ use $q\ell\le2\log2$. For $x\ge0$ absorb the term $C\sqrt{\ell x}$ into the linear term with a bounded loss. Since $\ell/\eta$ is absolutely bounded, the loss from $\log\eta$ in (20) is at most

$$
          C''\big(1+\sqrt{C_0(B_0+4|\log\eta|)}\big).
$$

Choose $C_0$ large enough for the earlier upper estimate, then $B_0$ large enough that this last quantity is less than $B_0+3|\log\eta|$ uniformly in $\eta$. This would give $\log|u|>\log R$, a contradiction. Reflection proves the assertion about $D_-(R)$. Finally, comparison of (19) at two ordered heights in the same wedge proves the last fact, with $C_2$ independent of $B_0$ and $\epsilon_0$.

### 5.2. The critical values miss the patches

Write $h(P(u))=P(\lambda^{-q}u)$ on $D_+(R)$. This is an inverse branch of $F$, and $-h$ is the branch at the other vertex. By §5.1 and (12), $h$ carries points of the two original plus sides in this disk to the same sides at heights divided by $2^q$. We claim that for a small absolute $\gamma>0$,

$$
            w\in Y\cap D_+(\gamma R)
                 \quad\Longrightarrow\quad \pm h(w)\in X .
            \tag{21}
$$

Take $\gamma$ so that $F(D_+(\gamma R))\subset D_+(R)$, using $|\lambda|^q\le4$. In $D_+(\gamma R)$ the only boundary arcs of either puzzle are the two original plus sides. For $Y$ this follows by §5.1. For $X$, the caps are excluded by height, and the other sides map to minus sides, excluded from $D_+(R)$. The original sides of $X$ extend to height $2^{-q}h_0$ by §3, well above the heights in these disks. Thus $h^{-1}(\partial X)$ and $\partial Y$ agree inside $D_+(\gamma R)$. At each regular point of these arcs the inside labels agree under $h$ because $X\subset Y$ and $h$ preserves the direction of increasing height on each arc. For any point of $Y$ in the disk, take a path in the disk avoiding the vertex to a regular point of an arc and stop at its first contact with $\partial Y$. The inside test near this contact persists back to the starting point since the image path cannot meet $\partial X$ earlier. This proves (21), using symmetry for the other sign. No bound on the number of crossings of a circle by an original ray is used.

If $z_q\in D_+(\gamma R)$, (21) gives two regular preimages in $X$, whereas the double preimage $0$ exhausts its degree. Consequently $z_q$ is absent there. For some smaller absolute $\gamma_1>0$,

$$
          z_i\notin D_+(\gamma_1 R)\cup D_-(\gamma_1 R)
                     \qquad(1\le i<q).
          \tag{22}
$$

Indeed $q-i$ further iterates would take such a point into $D_+(\gamma R)$, since a reflected initial point has the same first image and $|\lambda|^q\le4$. It is harmless if $z_q$ itself lies near $-\alpha$.

## 6. Enlarging the return puzzle

Set $\Delta=q/\Lambda$ and $d_0=1/100$. For $0<g\le h_0$ define

$$
 \begin{aligned}
      d(g)&=d_0\left(1+\min\left\{2,\frac{\log(h_0/g)}{\Lambda}\right\}\right),\\
      d_-(g)&=d(g)-d_0\Delta/4 .
 \end{aligned}
 \tag{23}
$$

Here $0<\Delta<1$ by (18). Both displacements $g\,d(g)$ and $g\,d_-(g)$ have bounded Lipschitz constants, and the slopes lie strictly between zero and $1/10$. On the range $2^{-q}g_*\le g\le2^{-q}h_0$ the cutoff at $2$ is inactive since $\Lambda>2q\log 2$, and

$$
       d_-(g)-d(2^q g)=d_0\Delta(\log2-1/4)>0.
       \tag{24}
$$

At each exterior height $0<g<h_0$ enlarge the two angle intervals of $Y$ by $g\,d(g)$ at each end into the exterior side. Retain cap height $h_0$ and call the resulting disk $Y^+$. Define $Y^-$ with displacement $g\,d_-(g)$ and cap height $h_0/2$. More precisely take the interiors of the resulting contours of four shifted sides and two caps. These are Jordan curves. At positive heights their sides are disjoint by the spacing in §3 and remain in the four wedges, and at height zero they tend to the required vertices by (19). The changes from the original sides occur only in the exterior of $\mathcal K_c$. Indeed one can interpolate the displacements continuously down to zero inside the wedges, keeping the endpoints at the vertices. For the lower cap one first cuts $Y$ at height $h_0/2$. In particular $Y^-\subset Y^+$, and the intervals at positive height are precisely those just specified. Reflection preserves both contours and the sign of the outward displacement on corresponding sides.

For a bounded connected open set $O$ write $\operatorname{fill}(O)$ for the complement of the component of $\widehat{\mathbb C}\setminus O$ containing infinity. Choose $r$ a small absolute multiple of $R$ and put $r_-=e^{-\tau/2}r$. Define

$$
 \begin{aligned}
   U&=\operatorname{fill}\big(Y^+\cup D_+(r)\cup D_-(r)\big),\\
   U_-&=\operatorname{fill}\big(Y^-\cup D_+(r_-)\cup D_-(r_-)\big).
 \end{aligned}
 \tag{25}
$$

We specify the choices and the effect of filling.

### 6.1. Geometry of the filled disks

Take $C_3>2C_2+2$ with $C_2$ from §5.1, increasing $C_2$ to at least one if necessary. Take $r\in[\delta R,2\delta R]$ with an absolute $\delta>0$ so small that $4C_3r<\min(\gamma,\gamma_1)R$. Use $\epsilon_0<\delta/4$ in §5.1, possible by the order of constants there. Since $r_-\ge r/2$, all the shifted and original sides at heights at most $g_*$ lie strictly inside their respective added disks. The upper and lower caps are disjoint from these disks by height.

We may choose $r$ in the stated range so that all side intersections with the corresponding circles are transverse, away from break heights, for both radii at once. Apply Sard's theorem to the chart radius along each smooth side inside its chart, noting that $r_-/r$ is fixed for the given parameter. The relevant intersections are compactly away from the vertices and finite by transversality. The unions in (25) are connected because each added disk meets the corresponding puzzle. Their boundaries consist of finitely many piecewise smooth simple closed curves. Indeed at a transverse intersection the boundary of a union follows the two arcs enclosing the exterior corner, and the vertices are interior to the added disks. Thus $U$ and $U_-$ are Jordan disks.

All changes due to adding disks and filling occur inside

$$
                  D_+(C_3r)\ \cup\ D_-(C_3r).
                  \tag{26}
$$

To see this, take the last exit on each shifted side from its added disk, following the side out from the vertex. At the last exit the chart radius equals the chosen disk radius. Apply the last assertion of §5.1 at a slightly larger radius and let it decrease to the chosen one. The part up to this exit stays in the closed disk of chart radius $C_2r$, strictly within the disk of radius $C_3r$. The slight enlargement is permitted by $2C_2r<C_3r<R$. What remains consists of two long arcs, each joining the two circles through a cap and disjoint from the circles except at its endpoints. Each cap belongs to the outer boundary because increasing height along a middle cap angle goes straight to infinity without meeting the union. The whole of each long arc then belongs to that boundary, as there is no intersection along it where the boundary could switch. The remaining portions of the outer boundary are confined to the two disjoint enlarged vertex disks. They replace the original two end portions inside those same disks. This replacement preserves winding about every point outside the disks, by homotopy inside each disk. This proves (26), with room to include the closures of the holes. The argument applies to both fills.

It follows from (10), (22) and (26) that $K\subset U\subset\{G<1\}$ and that the only critical value of $F$ in $\overline U$ is $z_q\in U$. Indeed the shifted parts outside the patches have positive height and the unchanged part of $\overline Y$ has no other critical value. We have $U_-\subset U$ by nesting of the original unions and monotonicity of filling.

### 6.2. A local inverse test after filling

We claim

$$
        w\in U\cap D_+(C_3 r)
            \quad\Longrightarrow\quad
                    h(w),-h(w)\in U_- .
        \tag{27}
$$

First consider the raw union defining $U$ and its boundary in this chart.

* If $w\in\overline{D_+(r)}$, the two inverse chart radii are at most $e^{-\tau}r<r_-$.
* For $w\in Y$ use (21). The two inverse images lie in $X\subset Y$ at heights below the lower cap, hence in $Y^-$.
* All remaining points of the raw union or its boundary in this chart are on original plus sides or in their added wedges, including the shifted sides. Outside $D_+(r)$ they have height $g>g_*$. By §5.1 the small chart value is the prescribed determination. Equation (12) divides both the height and the signed angular displacement by $2^q$ under $h$. Thus the new height is $g/2^q$, below the lower cap, and the displacement is at most $(g/2^q)d(g)$ into the exterior. By (24) this lies strictly inside $Y^-$. Reflection treats $-h$.

Any filled hole meeting this chart lies with its closure in the same chart by (26) and disjointness of the two enlarged disks. Its entire boundary has just been dealt with. The two inverse branches are univalent there. Since each takes the boundary compactly into the full Jordan disk $U_-$, it takes the interior into $U_-$ as well, by the Jordan inside test. This proves (27).

### 6.3. Boundary exclusion and the central return

We prove

$$
                         F(\partial U_-)\cap U=\varnothing.
                         \tag{28}
$$

On a remaining portion of an added circle the image lies in $D_+(C_3r)$ since $|\lambda|^q\le4$ and in fact $|\lambda|^q r_-=e^{\tau/2}r\le2r$. The boundary point is one of the two inverses in (27), which excludes membership of its image in $U$. The lower caps map to heights $2^qh_0/2>h_0$, outside $U$.

Now let $z$ be on a shifted side of $\partial U_-$ at height $g$. Since it is outside the open added disks, $g\ge g_*$. If $2^q g>h_0$ the assertion follows by height. Otherwise the angle of $F(z)$ is displaced by $2^qg\,d_-(g)$ to the exterior of the corresponding original plus side. Indeed the plus label is fixed under $2^q$, and a reflected label maps to the same plus label with the same displacement sign. These displacements stay in the disjoint wedges. By (24) this point misses $Y^+$. To belong to $U$ it must therefore lie in one of (26). The minus disk is impossible by §5.1. In the plus disk the prescribed determination of the image, divided by $\lambda^q$ in (12), gives exactly the original side point or its reflection. Thus $z=\pm h(F(z))$, and (27) again excludes $F(z)\in U$. This proves (28).

Let $V$ be the component of $F^{-1}U$ containing $0$. Since $0\in U_-$, (28) gives $V\subset U_-$. The critical value calculation in §6.1 and the punctured-disk argument of §3 show that $V$ is a Jordan disk and $F:V\to U$ is proper of degree two. Since $K$ is connected, contains $0$, and $F(K)=K\subset U$, it is contained in $V$.

## 7. Modulus and identification of the filled set

We exhibit disks about all points of $\partial U_-$ inside $U$ and a conformal metric of small area that costs at least one to cross from the center to the rim of any such disk. In the exterior we use the local logarithmic Böttcher coordinate $g+2\pi i\theta$. In this coordinate area is $2\pi\,dg\,d\theta$ and disks are taken in the flat cylinder. Absolute constants below include the fixed conversion between turns and radians.

**Shifted sides.** At an active point of a lower shifted side of height $g$, use a coordinate disk of radius $c_2\Delta g$ with a sufficiently small absolute $c_2>0$. It lies in $Y^+$ by the gap $g d_0\Delta/4$ between the two displacements in (23), the bounded Lipschitz constant of $g\,d(g)$, and $g\le h_0/2$. At each height $t$ the union of all such disks has angular width $O(\Delta t)$. Indeed any contributing center has $|g-t|\lesssim\Delta t$ and $g\asymp t$, so its angular location differs by $O(\Delta t)$ from the shifted side formula at height $t$, by the Lipschitz bound for $g\,d_-(g)$. There are only four sides. On this union use density $C/(\Delta t)$ in the coordinate metric. With $C$ large it gives the required crossing cost, and its squared integral is

$$
           \lesssim \Delta^{-1}\int_{g_*/2}^{h_0}\frac{dt}{t}
                 \lesssim \frac{\Lambda^2}{q}.
           \tag{29}
$$

**Lower caps.** Use coordinate disks of radius $c_2\Delta h_0$ at the lower caps, decreasing $c_2$ if necessary. The same endpoint gap and Lipschitz bounds put them in $Y^+$. Their union has angular width $O(h_0)$ since $b=100h_0$, and height thickness $O(\Delta h_0)$. Density $C/(\Delta h_0)$ on this union costs $O(1/\Delta)$ in squared integral.

**Added circles.** At a remaining point of an added lower circle take a Euclidean disk of radius $c_3\tau r$. This lies inside the corresponding outer added disk by the bi-Lipschitz bound and $r-r_-=(1-e^{-\tau/2})r\gtrsim\tau r$. The circle has length $O(r)$ by the same chart bound, so the union of these disks has area $O(\tau r^2)$. For example cover the circle by $O(1+1/\tau)$ arcs of length at most $\tau r$. The metric of density $C/(\tau r)$ on the union has squared integral $O(1/\tau)$.

These disks show $\partial U_-\subset U$, hence $U_-\Subset U$. Pull back the coordinate metrics to the plane and add the three densities. Their total squared integral is $O(\Lambda^2/q)$, by conformal invariance of metric area, (29), $1/\Delta=\Lambda/q$ and $1/\tau\lesssim\Lambda/q$. Every path from $\overline{U_-}$ to the exterior of $U$ meets $\partial U_-$ and must subsequently leave the disk centered at that meeting point. Its metric length is therefore at least one. Equivalently one can use the last meeting point so that the entire charged segment lies in the intervening annulus. By extremal length of curves joining the boundary components and $V\subset U_-$,

$$
      \operatorname{mod}(U\setminus\overline V)
           \ge \operatorname{mod}(U\setminus\overline{U_-})
           \gtrsim \frac{q}{\Lambda^2}
           \gtrsim \frac{q\eta^2}{(1+|\log\eta|)^2}.
$$

Finally $V\Subset U$, and the filled set of $F:V\to U$ contains $K$. Every point of $K$ already has its full degree of preimages in $K$ by the canonical restriction, so there are no other preimages in $V$. Straighten the new restriction, whose critical point stays in $K$. The backward orbit of a nonexceptional point of $K$ accumulates on the entire Julia set of this restriction, by the usual Montel argument for the straightened polynomial. Indeed the iterates on any open set missing this backward orbit omit three distinct points of the orbit. Thus $K$ contains the Julia set of the new restriction, and by fullness also its fill. This proves equality with the prescribed canonical $K$.

We have proved (2). By (4), $\eta\gtrsim A^{-1}$, and $1+|\log\eta|\lesssim1+\log A$. The same holds for $A=q^3$ at $c_H$. This gives the first bound of (1), and the pure power follows from $A\le q^4(q')^2$ and $(1+\log A)^2\lesssim qq'$. All costs depend only on the indicated initial denominator or pair of denominators.
