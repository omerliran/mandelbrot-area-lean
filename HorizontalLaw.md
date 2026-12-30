# A horizontal harmonic measure identity and a discontinuity at the critical point

Informal argument for review, December 30, 2026. Let $f_c(z)=z^2+c$, $g_c(z)$ be the dynamical Green function extended by zero, $G(c)=g_c(c)$, $M=\{G=0\}$ and $dm=dA/\pi$. With ordinary planar Laplacians put
$$
 \mu_c=\frac1{2\pi}\Delta_z g_c(z),\qquad
 \nu_z=\frac1\pi\Delta_c g_c(z),\qquad
 H(z)=\nu_z(M).
$$
Both are probability measures, the dynamical and parameter harmonic measures at infinity for a fixed parameter or starting point, respectively. In particular $\nu_0=\Delta G/(2\pi)=:\mu_M$. The different constants come from degree two at the first iterate.

We have two exact facts.
$$
 \boxed{\displaystyle
   \frac{|M|}{\pi}=\frac12\int_{\mathbb C}(4|z|^2-1)H(z)\,dm(z),
   \qquad
   H(0)=1,\qquad
   \lim_{r\downarrow0}\frac1{r^2}\int_{|z|<r}H(z)\,dm(z)=0 .}           \tag{1}
$$
The integral identity even holds for arbitrary bounded parameter regions and at every finite periodic-point level. The discontinuity uses quantitative information special to the Mandelbrot boundary. It concerns the mass assigned to the **fixed original parameter set** by the moving harmonic measure. Weak convergence of the probabilities does not control these masses. This also distinguishes the problem from the [moving planar overlaps](MarkContact.md). The exact scalar in (1) still needs evaluation.

## 1. The horizontal and vertical formulas

For $|c|$ bounded the functions $2^{-n}\log^+|f_c^n(z)|$ converge locally uniformly by the bounded one-step error. Thus $g$ is continuous and plurisubharmonic in $(c,z)$, with pluriharmonic restriction to the escape locus by the local escape criterion. The identity $2g_c(z)=g_c(z^2+c)$ gives $g_c(z)=\frac12\log|c|+o(1)$ at parameter infinity with $z$ fixed, by the escape product. The corresponding normalization at dynamical infinity is $\log|z|+o(1)$. Hence the measures have the indicated masses. The logarithmic potentials of $\mu_c,\nu_z$ are $g_c(z),2g_c(z)$ in their respective variables. The measures depend weakly continuously on the fixed variables, by the distributional formulas and uniform local support bounds. For $c\in M$ the dynamical filled set lies in $|z|\le2$. If $|z|>2$ then each $c\in M$ has an escaping neighborhood for this fixed $z$, so $H(z)=0$.

Write $Q\varphi(c)=\int\varphi(z)\,d\mu_c(z)$ and $T h(z)=\int h(c)\,d\nu_z(c)$. For smooth compactly supported $\varphi$, as measures in $c$,
$$
      \int (\Delta\varphi)(z)\,\nu_z(dc)\,dm(z)
                  = 2\Delta_c(Q\varphi)(c)\,dm(c),                    \tag{2}
$$
where the right side is interpreted distributionally. Indeed the two Laplacians commute when tested against products of smooth compactly supported functions. The left side is a locally finite signed measure, so the identity extends to bounded Borel test functions of $c$ with bounded support. Polynomial $\varphi$ are allowed by taking a cutoff beyond the entire dynamical support over that parameter region, including a neighborhood of its closure. The horizontal measures there have the same support bound by pluriharmonicity.

By symmetry $\int z\,d\mu_c=0$ and $f_c$ preserves $\mu_c$, as follows by pulling back the potential and using its functional equation. Therefore
$$
 Q(|z|^4)(c)=\int|f_c(z)-c|^2\,d\mu_c(z)
                   =Q(|z|^2)(c)+|c|^2 .
$$
Take $\varphi=|z|^4-|z|^2$ and use $\Delta\varphi=4(4|z|^2-1)$ in (2). For every bounded Borel $h$ of bounded support we obtain
$$
 \boxed{\displaystyle
            \int h(c)\,dm(c)
            =\tfrac12\int (4|z|^2-1)T h(z)\,dm(z).}                  \tag{3}
$$
In particular $h=\mathbf1_M$ proves the integral in (1). A check against another region is $h=\mathbf1_{|c|\le1/4}$, giving $1/16$. The identity only fixes the integral once the horizontal probability of the chosen region is known.

## 2. A finite check at every period

Replace $\mu_c$ by the probability on the $2^n$ zeros of $f_c^n(z)-z$ in $z$ and $\nu_z$ by the probability on its $2^{n-1}$ zeros in $c$, with multiplicity. Then (2) holds with these probabilities, using $2^{-n}\log|f_c^n(z)-z|$ as a locally integrable potential. The map $f_c$ permutes the periodic points at generic $c$, and the mean of the points is constant by the top coefficient, equal to zero for $n>1$ and $1/2$ at $n=1$. Thus $Q(|z|^4-|z|^2)$ is $|c|^2$ up to a harmonic term and (3) holds unchanged.

An alternative check uses the parameter velocities $v_z$ of the periodic points. Off finitely many parameters, $v_{f_c(z)}=2zv_z+1$ and $\sum v_z=0$ by the same top coefficient. Consequently
$$
  \sum_{f_c^n(z)=z}(4|z|^2-1)|v_z|^2
     =\sum_{f_c^n(z)=z}(|v_{f_c(z)}-1|^2-|v_z|^2)=2^n .
$$
Changing variables to $z$ recovers (3). This is a finite version of the [slope calculation on the trace](AtOne.md#the-slope-recurrence-on-the-closed-mandelbrot-set).

## 3. The original mass at the marked critical point

For a displacement $u\in\mathbb C$ define
$$
    G_u(c)=g_c(c+u),\qquad \rho_u=\frac{\Delta_c G_u}{2\pi}.
$$
Here $\Delta_c$ differentiates the composite with $u$ fixed. Then $\nu_z=\rho_{z^2}$, $\rho_0=\mu_M$. We will prove
$$
           \lim_{r\downarrow0}r^{-2}
                \int_{|u|<r}\rho_u(M)\,dm(u)=0 .                    \tag{4}
$$

We use the following facts at $\mu_M$-almost every $b$. Write $P_j(b)=f_b^j(b)$ and $D_j(b)=(f_b^j)'(b)$, the latter a spatial derivative.
* Both $|D_j(b)|^{1/j}$ and $|P'_j(b)|^{1/j}$ tend to two by the [Lyapunov exponents at typical angles](AtOne.md#the-lyapunov-exponent-for-almost-every-landing-angle). There are no zero spatial derivatives on this set.
* There is a $\beta>0$ with $m(M\cap B(b,s))\le s^{2+\beta}$ for small $s$. This is the measurable depth bound from [Graczyk and Świątek, Theorem 2](https://arxiv.org/pdf/1904.09434#page=6), using the positive dimension deficit there. See also [ExteriorTrace](ExteriorTrace.md).

Fix an arbitrarily small loss of probability. We can choose a compact $K\subset\partial M$ of measure at least one minus the loss on which the second bound holds uniformly with a common $\beta$ and threshold. After an arbitrarily small further loss, for any fixed sufficiently small $\epsilon>0$ we may also take
$$
  C^{-1}2^{(1-\epsilon)j}\le |D_j(b)|\le C 2^{(1+\epsilon)j},\qquad
  |P'_j(b)|\ge C^{-1}2^{(1-\epsilon)j}\quad(j\text{ sufficiently large})
$$
uniformly for $b\in K$, with the spatial bounds for all $j\ge0$ by increasing $C$. These uniform choices follow by increasing the thresholds and inner regularity. In particular
$|P_j(b)|\ge C^{-1}2^{-2\epsilon j}$ by dividing two consecutive spatial derivatives, changing $C$ as needed.

The Green function is uniformly Hölder on bounded sets in the relevant variables, with some exponent $\alpha>0$. Indeed truncate the defining sequence after $n$ steps. Its uniform error is $O(2^{-n})$, and its Lipschitz norm on compact sets is $O(C_0^n)$ for fixed $C_0$. Up to escape use bounded one-step derivatives, and thereafter use logarithmic derivatives and the summable relative errors from $f_c(z)=z^2(1+c/z^2)$. Balancing the two bounds gives the claim.

Choose $\theta>0$ with $2\theta<\min(\beta,1)$, then $\epsilon>0$ so small that
$$
     7\epsilon<\alpha\theta,\qquad 7\epsilon+2\theta<\beta,\qquad
                      14\epsilon+2\theta<1 .
$$
Use the scale $\delta$ given by $r=\delta^{1+\theta}$. Let $K_t=\{c:\operatorname{dist}(c,K)<t\}$.

### 3.1. Covering the typical set

At every $b\in K$ and sufficiently small $s>0$ we have
$$
                 \mu_M(B(b,s))\gtrsim s^{1+3\epsilon}.
$$
To see this take $j=\lceil(1+2\epsilon)\log_2(1/s)\rceil$. By the parameter derivative bound and Cauchy's inequality, the maximum of $|P_j|$ in $B(b,s/4)$ tends uniformly to infinity. Thus the supremum of $G$ there is at least $c_1 2^{-j}$ by escape. The mean of $G$ on the circle of radius $s$ is at least a constant times this supremum by subharmonicity, positivity and the Poisson kernel. Since $G(b)=0$ that mean equals $\int_0^s\mu_M(B(b,t))dt/t$. At $t<s^A$ the contribution is $O(s^{A\alpha})$ by the Hölder estimate and the same circle formula. Take $A$ large. The rest is at most $A\log(1/s)\mu_M(B(b,s))$. This proves the bound.

By a maximal separated subset we need at most $C\delta^{-1-3\epsilon}$ disks of radius $\delta$ centered on $K$. The same disks enlarged by a fixed factor cover the corresponding neighborhoods. Thus
$$
        m(K_{3\delta})\lesssim\delta^{1-3\epsilon},\qquad
        m(M\cap K_{3\delta})\lesssim\delta^{1+\beta-3\epsilon}.        \tag{5}
$$

### 3.2. Uniform injectivity on the displaced disks

Take $n=\lfloor(1-4\epsilon)\log_2(1/\delta)\rfloor$ and $w_j=f_c^j(c+u)$. If $|c-b|\le4\delta$ for $b\in K$ and $|u|\le2r$, write $e_j=w_j-P_j(b)$. Then
$$
 \frac{e_j}{D_j(b)}
       =c-b+u+\sum_{i<j}\frac{c-b+e_i^2}{D_{i+1}(b)} .
$$
For $j\le n$, $|e_j|\le C_1\delta |D_j(b)|$. Indeed the linear terms on the right are bounded by a constant times $\delta$ by the uniform spatial lower bound. Under this estimate at earlier indices the quadratic sum is bounded by
$$
         C C_1^2\delta^2\sum_{i<j}2^{(1+3\epsilon)i}=o(\delta).
$$
Fix $C_1$ larger than twice the linear constant and induct. Thus $\sum_{i<n}|e_i/P_i(b)|=o(1)$ uniformly. If $A_j=\partial_u w_j$, the product formula gives $A_j/D_j(b)=1+o(1)$ for all $j\le n$. At $j=n$ the derivatives lie in a small disk about one after this constant rescaling, so $u\mapsto w_n$ is injective on the disk by integrating along segments. Also
$$
 \left|\frac{\partial_c w_n}{\partial_u w_n}\right|
       =\left|1+\sum_{j=1}^n A_j^{-1}\right|\le C,\qquad
 |\partial_u w_n|^{-1}\lesssim\delta^{1-5\epsilon},\qquad
 |\partial_u w_n|\lesssim\delta^{-1}.                               \tag{6}
$$
The values of $w_n$ remain in a common bounded disk.

### 3.3. Concentration of the full moving probability

On $K_{3\delta}$ and $|u|\le r$, by (6) and the Hölder estimate,
$$
       |G_u(c)-G(c)|\le C 2^{-n}(|u|/\delta)^\alpha
                   \le C\delta^{1-4\epsilon+\theta\alpha}.
$$
Take a smooth cutoff $0\le\chi\le1$ equal to one on $K$, supported in $K_{2\delta}$, with $|\Delta\chi|\lesssim\delta^{-2}$, by convolving the indicator of $K_\delta$ with a smooth probability bump of radius $\delta/2$. From (5)
$$
        \left|\int\chi\,d(\rho_u-\mu_M)\right|
                 \lesssim \delta^{\theta\alpha-7\epsilon}=o(1).
$$
Consequently $\rho_u(\mathbb C\setminus K_{2\delta})\le 1-\mu_M(K)+o(1)$ uniformly for these displacements. This step controls where the entire measure goes. It does not distinguish the two sides of the boundary yet.

### 3.4. The part carried by the original set

For $S=M\cap K_{2\delta}$ use the change of variables $(c,u)\mapsto(c,w_n)$ on the product of $K_{3\delta}$ with $|u|<2r$. It is biholomorphic onto its image by (6). In the target variables write $g(c,w)=g_c(w)$. We claim
$$
     \int_{|u|<r}\rho_u(S)\,dm(u)
                \lesssim 2^{-n}\left(m(S)+\delta^{2-10\epsilon}\right).
                                                                        \tag{7}
$$

To prove this take smooth plurisubharmonic convolutions of $g$ on a neighborhood of the bounded image. For each convolution $g^*$ the Laplacian in $c$, with $u$ fixed, satisfies
$$
 \Delta_c [g^*(c,w_n(c,u))]
        \le 2\left[(\Delta_c g^*)(c,w_n)
                +|\partial_c w_n|^2(\Delta_w g^*)(c,w_n)\right].
$$
Indeed, the left side uses the positive semidefinite complex Hessian on the vector $(1,\partial_c w_n)$. Split this vector into its two coordinates and use the squared triangle inequality. The real volume Jacobian is $|\partial_u w_n|^2$. By (6) and $G_u=2^{-n}g(c,w_n)$, the pushforward of $\rho_u(dc)\,dm(u)$ to the image is bounded as measures by
$$
 C 2^{-n}\left[\delta^{2-10\epsilon}\,\nu_w(dc)\,dm(w)
                      +\mu_c(dw)\,dm(c)\right].
$$
Here we first test against smooth nonnegative functions compactly supported in the image. Local uniform convergence of the convolutions implies distributional convergence of the Laplacians, including the Laplacian of the composite. The measure inequality then holds on all Borel subsets of the open image. In particular it holds on the image of the indicated part of the product over $S$, without needing to bound the mass of its frontier. The first measure in brackets before the small multiplier has bounded mass in the common box, and the second has mass at most $m(S)$. This proves (7).

After division by $r^2$, (5) and (7) give the bound
$$
      C(\delta^{\beta-7\epsilon-2\theta}
                 +\delta^{1-14\epsilon-2\theta})=o(1).
$$
Together with §3.3, this gives a limsup at most $1-\mu_M(K)$ in (4). The loss can be arbitrarily small, proving (4).

Finally
$$
 \frac1{s^2}\int_{|z|<s} H(z)\,dm(z)
        =\frac1{2s^2}\int_{|u|<s^2}\frac{\rho_u(M)}{|u|}\,dm(u).
$$
The part on $|u|<t s^2$ is at most $t$ for $0<t<1$. At fixed $t$ the remainder tends to zero by (4). This proves the last assertion of (1). In particular the averages of the measures $\nu_z$ **restricted to the complement of $M$** converge weakly to $\mu_M$ as the averaging disks shrink to zero, even though $\nu_0$ puts no mass on this complement.

### 3.5. The threshold estimate and fixed directions

The proof gives more than convergence in the mean. For each fixed $q>0$ there are $C_q,\eta_q>0$ with
$$
           m\{|z|<s:H(z)>q\}\le C_q s^{2+\eta_q}\qquad(0<s<1).
                                                                    \tag{8}
$$
Indeed choose $K$ with loss less than $q/4$. By §3.3, for small $r$ the event $\rho_u(M)>q$ in $|u|<r$ implies $\rho_u(S)>q/2$. By (7) and Markov's inequality its measure is $O_q(r^{2+\eta})$ for some $\eta>0$. To lift this bound by squaring, sum over the annuli $2^{-j-1}s^2\le |u|<2^{-j}s^2$, using the weight $1/(2|u|)$ as above. This gives (8) with $\eta_q=2\eta$. There is no asserted uniformity as $q$ decreases to zero.

For any $0<\eta'<\eta_q$ it follows by dyadic summation that
$$
       \int_{|z|<1}\mathbf1_{\{H(z)>q\}} |z|^{-2-\eta'}\,dm(z)<\infty .
$$
For almost every angle the corresponding integral in radius against $h^{-1-\eta'}dh$ is finite. This holds simultaneously at all positive rational thresholds with their respective exponents. Boundedness of $H$ and chopping at each such threshold give
$$
           \lim_{s\downarrow0}\frac1s\int_0^s H(he^{i\phi})\,dh=0
                       \quad\text{for almost every }\phi .
$$
Likewise $H(s_j z)\to0$ for almost every $z$ along any prescribed geometric sequence $s_j\downarrow0$, by (8) on each fixed disk and the summable bound for each threshold. These statements need no assertion about pointwise convergence on a specified ray.

## 4. Winding and a real fold

The following test is from [Curious Orbit, turn 22](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898). We give the details with the normalizations of (1). For $R>1$ put $K_R=\{G\le2\log R\}$ and $H_R(z)=\nu_z(K_R)$. Write $c=\Psi(w^2)$ using the exterior inverse of $M$, and take iid fair signs $\sigma$. There are holomorphic functions on $|w|>1$ with
$$
       Z_\sigma(w)=i\sigma_0 w+O(1),\qquad
       Z_\sigma(w)^2=Z_{S\sigma}(w)-\Psi(w^2),
$$
where $S$ shifts the signs left. These have law $\mu_c$ and depend continuously on the signs locally uniformly by [the periodic approximation](PairLog.md#2-the-same-exterior-contribution-from-infinity).

For fixed $z$ the potential $g_c(z)=\mathbb E\log|z-Z_\sigma(w)|$ is pulled back to the double cover. Its Laplacian divided by $2\pi$ counts the expected zeros of $Z_\sigma(w)-z$ with multiplicity. This follows by testing off the unit circle, using local upper bounds and local integrability of the expectation to interchange integrals. The degree two of the cover exactly cancels the factor of two from the normalization $\nu_z=\Delta_c g_c(z)/\pi$. Thus
$$
          H_R(z)=1-\mathbb E\#\{w:|w|>R,\ Z_\sigma(w)=z\}.          \tag{9}
$$
For almost every $z$ in area, the image of the circle $|w|=R$ avoids $z$ for almost every sequence, by Fubini. For these $z$, (9) gives the expected winding number about $z$ on the counterclockwise circle by the argument principle. The pole at infinity is simple.

For $F(w)=\sum b_j w^j$ meromorphic at infinity and holomorphic on the exterior, write $B_R(F)=\sum j|b_j|^2 R^{2j}$. This is the signed area divided by $\pi$, with winding multiplicity, by Green's formula. Put $m_k(R)=\int |z|^{2k}H_R(z)dm(z)$. Then
$$
       (k+1)^2m_k(R)=\mathbb E B_R(Z_\sigma^{k+1}).
$$
This follows by applying the area form of Green's formula after the power map, whose Jacobian is $(k+1)^2|z|^{2k}$. For Fubini the absolute winding is bounded by one plus the number of roots in (9), of expectation at most one, on a common bounded disk. Outside the disk the winding vanishes. The square recurrence, $\mathbb E Z_{S\sigma}=0$ and shift invariance give
$$
              4m_1(R)=m_0(R)+B_R(\Psi(w^2))=m_0(R)+2m(K_R).
$$
This recovers (1) as $R\downarrow1$. At the next squaring, with $C=\Psi(w^2)$, the identity $Z_\sigma^4=Z_{S^2\sigma}-2C Z_{S\sigma}+C^2-C$ gives
$$
        16m_3(R)=m_0(R)+4\mathbb E B_R(C Z_{S\sigma})+B_R(C^2-C).
$$
The cross terms vanish on conditioning on all later signs. The additional terms have introduced mixed data. In the first equation the signed area of $\Psi(w^2)$ is precisely the unknown we started with in the limit.

One cannot evaluate (9) by assuming the individual branches are univalent. For $\xi>2$ take $c=\xi-\xi^2<-2$ and the positive real branch
$$
      Z=\sqrt{\xi^2-\xi-\sqrt{\xi^2-2\xi}} .
$$
Its orbit runs through $-\sqrt{\xi^2-2\xi}$, $-\xi$, $\xi$, and then stays fixed. Thus it is one of the same analytic branches along the negative real parameter ray, by continuation of its germ at infinity. The derivative of $Z^2$ is $2\xi-1-(\xi-1)/\sqrt{\xi^2-2\xi}$. Its sign changes once from negative to positive because the first term increases and the subtracted ratio decreases from infinity to one. Equivalently the zero satisfies $4\xi^4-12\xi^3+8\xi^2-1=0$. Every value strictly between the minimum of $Z$ and $\sqrt2$ therefore has two simple preimages on this ray. For $R$ sufficiently close to one these preimages both lie outside $|w|=R$. They persist under a small perturbation of the target and agreement of sufficiently many initial signs, by the argument principle. In particular a set of signs of positive probability gives a negative contribution to (9) on an open set of targets.

There is a distinction between topological and metric smallness here. For example at $z=1$, $c=-3$ gives the cycle $1,-2$ outside $M$. The cycle varies nontrivially with $c$ by its equation $z^2+z+c+1=0$. The set of parameters where $1$ has bounded orbit has **positive Hausdorff dimension** in every neighborhood of $-3$. Indeed, for $|c+3|<1/10$ a bounded orbit stays in $|z|\le12/5$ by the escape test. Then $\Re z^2\ge 29/10-12/5=1/2$, so $|\Re z|\ge1/\sqrt2$. Two bounded orbits with the same sequence of signs of real parts must coincide since each iteration would multiply their distance by at least $\sqrt2$. If the orbit of $1$ were bounded on a connected parameter disk about $-3$ its sign sequence would be constant, hence periodic of period two. The uniqueness just proved would give $f_c^2(1)=1$ throughout the disk, which is impossible. Thus $g_c(1)$ has both a zero and positive values in every such disk. By the minimum principle $\nu_1$ gives it positive mass. The Hölder estimate and the circle formula of §3.1 give $\nu_1(B(c,r))\lesssim r^\alpha$ on a smaller disk. A cover by small balls proves the dimension assertion, since $\nu_1$ is supported on parameters where $1$ has bounded orbit.

## 5. A sharp logarithmic law for the exterior branches

The averaged discontinuity determines a different scalar **exactly**. Set
$$
       L_\sigma(t)=\log\frac{t Z_\sigma(1/t)}{i\sigma_0},\qquad
       e^{pL_\sigma(t)}=\sum_{j\ge0} d_j(p,\sigma)t^j,\qquad |t|<1 .
$$
The logarithm exists with value zero at the origin since $Z_\sigma$ cannot be zero at an escaping parameter. For any real $p>0$, there is the convergent identity
$$
  p^2\int |z|^{2p-2}H(z)\,dm(z)
      =p-\sum_{j\ge1}(j-p)\mathbb E|d_j(p,\sigma)|^2 .             \tag{10}
$$
Indeed one can use the winding calculation with the area form $p^2|z|^{2p-2}dm(z)$, whose angular primitive on the punctured plane is $p|z|^{2p}\,d\arg z/(2\pi)$. It is valid by cutting off a disk about zero, since the winding there is bounded for each fixed curve and the deleted circle term tends to zero. Equivalently the signed integral is half the derivative in $\log R$ of the angular mean of $|Z_\sigma|^{2p}$ by the Cauchy–Riemann equations. On $|w|=R>1$ the expected mean is
$$
          \sum_{j\ge0} \mathbb E |d_j(p,\sigma)|^2 R^{2(p-j)} .
$$
Differentiation is termwise on compact subintervals of $R>1$, by bounds on slightly larger $t$-circles. Let $R\downarrow1$. On the left $H_R$ decreases pointwise and the weight is integrable on the common support. On the right only finitely many terms have $j\le p$, so monotone convergence proves (10).

The result of §3 now gives
$$
 \boxed{\displaystyle
       \lim_{p\downarrow0}\frac1p
            \sum_{j\ge1}j\,\mathbb E |d_j(p,\sigma)|^2=1 .}         \tag{11}
$$
To see this, $p\int |z|^{2p-2}H(z)\,dm(z)\to0$. On a small disk of radius $r_0$ use $\int_{|z|<r} H\,dm\le\eta r^2$ for every $r\le r_0$. Integration by parts bounds the contribution there by $\eta r_0^{2p}$ for $0<p<1$. Off this disk the integral with the prefactor tends to zero. The distinction between $j$ and $j-p$ in (11) costs a relative factor at most $1/(1-p)$, proving the claim.

Every fixed coefficient at $j>0$ is $O_j(p)$, uniformly in $\sigma$, by the expansion at infinity. Thus the mass in (11) moves past every fixed degree. In particular,
$$
     \mathbb E\int_{|t|<1} |L_\sigma'(t)|^2\,dm(t)=+\infty .
$$
Indeed $|tZ_\sigma(1/t)|$ is uniformly bounded by the escape radius estimate and the growth of $\Psi$. If the displayed energy were finite, applying the Dirichlet integral formula to $e^{pL_\sigma}$ would bound the sum in (11) by $O(p^2)$.

There is also a direct logarithmic cutoff. Choose $b>0$ so small that $Z_\sigma(w)$ stays outside $|z|\le b$ for $|w|\ge2$, uniformly in $\sigma$. This is possible by compactness of the signs and the nonvanishing, with the uniform growth at infinity. For $h\downarrow0$, the change of variables with multiplicity and (9) give
$$
 \begin{aligned}
  \mathbb E\int_{\substack{|w|>1\\ h<|Z_\sigma(w)|<b}}
         \left|\frac{Z_\sigma'(w)}{Z_\sigma(w)}\right|^2\,dm(w)
     &=\int_{h<|z|<b}\frac{1-H(z)}{|z|^2}\,dm(z) \\
     &\sim 2\log(1/h).
 \end{aligned}
$$
The discarded $H$ integral is $o(\log(1/h))$ by (1) on dyadic annuli.

## 6. A control for the new scalar

The leading coefficient in (11) alone does not fix a signed area. For $N\ge2$ consider
$$
            F_N(w)=w-(1+1/N)+w^{-N}/N .
$$
These functions are univalent for $|w|>1$ because the difference quotient of $w^{-N}/N$ there has modulus strictly less than one by the geometric sum. The same estimate is strict for distinct points of the closed exterior by strictness of the triangle inequality when both lie on the circle. The boundary has a cusp at zero since $F_N(w)=(N+1)(w-1)^2/2+O((w-1)^3)$. The omitted region has density zero at zero. Indeed the inverse branches in the coordinate $\sqrt z$ have leading increments $\pm\sqrt{2z/(N+1)}$ from one, so at least one branch is exterior unless $|\Re\sqrt z|\lesssim |z|$. The latter condition costs $O(\sqrt{|z|})$ of the angles.

The winding and small-power proof of (11) applies with $Z_\sigma$ replaced by $F_N$ and normalization $tF_N(1/t)$. The winding at zero on each $R>1$ is one and the disk average of the limiting winding tends to zero. The scalar in (11) is always one. But the normalized omitted area is $1-1/N$, and even the weighted expression of (1) varies. In fact it is $\tfrac12(B_1(F_N^2)-B_1(F_N))$ with
$$
       B_1(F_N^2)=2+4(1+1/N)^2
                     -4(N-1)/N^2-4(1+1/N)^2/N-2/N^3 .
$$
Here $B_1$ denotes the finite sum at radius one. These controls test the information in the cusp law alone. They do not satisfy the sign recursion of §4. Using that recursion at $p=2$ in (10) reproduces $2m(M)$ after the $p=1$ term is subtracted. A finite evaluation of this remaining value would require more information connecting the different powers.
