# The norm of the coefficient rule and the inverse integral means of the Mandelbrot set

Informal proof, December 31, 2026. The recurrence in [MovingCoefficients](MovingCoefficients.md) uses a linear functional $R$ on polynomials. We determine its growth in the physical supremum norm. The result tests whether one can transfer that recurrence to bounded approximations of an area integrand.

Let $f_c(z)=z^2+c$, $P_j(c)=f_c^j(c)$, $M$ the Mandelbrot set and $K_c$ the filled Julia set. Write $\Phi$ for the exterior map of $M$, $\Psi=\Phi^{-1}$ and $G=\Phi'/\Phi$. Set
$$
  R(H)=[c^{-1}]H(c)G(c)^2,\qquad
  N(D)=\sup_{\deg H\le D,\ \|H\|_M\le1}|R(H)|,\qquad
  I_p(t)=\int_0^{2\pi}|\Psi'(e^{t+i\theta})|^{-p}\frac{d\theta}{2\pi}.
$$
The coefficient denotes a Laurent coefficient at infinity. Norms on compact sets are suprema. In (1) of MovingCoefficients the leading central coefficient is $R(H R_q)$. Write $I_{p,c}$ for the same circular mean for the inverse exterior map $\psi_c$ of $K_c$ when $c\in M$.

For $p>0$ define
$$
 \mathcal P_c(p)=\sup_{\nu}
     \left(h_\nu(f_c)+p\int\log |2z|\,d\nu(z)\right),
 \qquad \mathcal P_*(p)=\sup_{c\in\partial M}\mathcal P_c(p).
$$
Here $\nu$ varies over ergodic invariant probability measures on $K_c$. Logs and entropy use base $e$ unless indicated. A negative infinite integral contributes $-\infty$.

The following equalities hold with ordinary limits.
$$
 \boxed{\displaystyle
 \kappa=\lim_{D\to\infty}\frac{\log N(D)}{\log D}
 =\lim_{t\downarrow0}\frac{\log I_1(t)}{\log(1/t)}
 =\frac{\mathcal P_*(1)}{\log2}-2,\qquad
             \frac{2}{15}<\kappa<\frac14.}                         \tag{1}
$$
More generally,
$$
 \boxed{\displaystyle
 \lim_{t\downarrow0}\frac{\log I_p(t)}{\log(1/t)}
   =\frac{\mathcal P_*(p)}{\log2}-p-1
   =\sup_{c\in M}
          \lim_{t\downarrow0}\frac{\log I_{p,c}(t)}{\log(1/t)},
 \qquad
 \lim_{t\downarrow0}\frac{\log I_{p,c}(t)}{\log(1/t)}
   =\frac{\mathcal P_c(p)}{\log2}-p-1.}                             \tag{2}
$$
There is also an algebraic description of $2^\kappa$ by suprema and infima over finite problems in §8. The lower bound in (1) uses a polynomial on one dynamical plane, certified by [integer arithmetic](check_inverse_growth.py). The strict upper bound uses the [strict inverse first-power estimate](https://github.com/openai/math/blob/main/lean/docs/072.md) as applied in [InverseMean §2](InverseMean.md). The dynamical pressure interpretation has classical precedents, including [Binder, Makarov and Smirnov, Lemma 2](https://www.math.utoronto.ca/ilia/Research/bms.pdf#page=4). We give the argument for the variational quantity used here, including the passage to the parameter plane.

In particular $R$ has **no representation by a finite complex measure on $M$**. Even polynomial tests converging uniformly to zero can have $R$ equal to one, by rescaling near extremizers. This rules out an unrestricted continuity step in attempts to sum the coefficient rule. Section 7 checks the distinction between computing this growth and computing the area.

## 1. A comparison for arbitrary exterior maps

Let $K$ be a compact full continuum of capacity one, with normalized exterior maps $\phi,\psi=\phi^{-1}$. Use the analogues $G_K,R_K,N_K,I_{p,K}$ of the quantities above. Write $g_K=\log|\phi|$ outside $K$, extended by zero, and
$$
 W(\tau)=\psi(e^\tau),\qquad V(\tau)=G_K(W(\tau))=\frac1{W'(\tau)},
 \qquad I(t)=\operatorname{mean}_\theta |V(t+i\theta)|=e^{-t}I_{1,K}(t).
$$
Changing variables on $g_K=t$ writes $R_K(H)$ as the angular mean of $H(W)V$. Thus $N_K(D)\le e I(1/D)$ by Bernstein–Walsh. A converse up to logarithms will suffice. For $0<t<1/4$,
$$
 I(t)\le C\log^2(1/t)\left(1+N_K(C\log(1/t)/t)\right).                  \tag{3}
$$

Choose $\asymp1/t$ equally spaced points $\tau_j=t+i\theta_j$ with angular spacing between $t$ and $2t$. Set $z_j=W(\tau_j)$ and $r_j=t|W'(\tau_j)|$. By Koebe, disks of radii $c_0r_j$ about $z_j$ for a small absolute $c_0$ are disjoint and in $g_K>3t/4$. In fact one can use the images of disjoint disks of radius $t/5$ in the periodic coordinate. We have $r_j\gtrsim t^2$ by $|\psi'(w)|\ge1-|w|^{-2}$ from the diagonal Grunsky inequality. Also $r_j\lesssim1$ by boundedness of the collar and the disk inclusion.

Use the rational test
$$
       H(z)=\sum_j a_j\,r_j^2/(z_j-z)^2,\qquad |a_j|=1 .
$$
On $K$, $\|H\|_K\lesssim\log(1/t)$. For fixed $z\in K$ group centers by dyadic distance from $z$. The disjoint disks of one group all lie in a disk of a constant times that distance, so their squared radii sum to at most a constant times the squared distance. There are $O(\log(1/t))$ groups. Extend the functional to this test by integration on $g_K=t/2$. Moving out to infinity and choosing the phases to align the residues gives
$$
  \left|\frac1{2\pi i}\oint H G_K^2\,dz\right|
   =\sum_j r_j^2|(G_K^2)'(z_j)|=2t^2\sum_j|V'(\tau_j)|.
$$

We can approximate $H$ on $g_K\le t/2$ to error $t^4$ by a polynomial of degree at most $C\log(1/t)/t$. Indeed for $\xi=\psi(w)$ in the pole disks, use the Faber expansion
$$
   (\xi-z)^{-1}=\sum_{k\ge0}F_k(z)\,w^{-k-1}/\psi'(w).
$$
The coefficients are $O(t^{-1}e^{-3kt/4})$. Differentiating in $\xi$ at $z_j$ costs at most $C/r_j$ by Cauchy. On the smaller filled level we have $|F_k|\le C(k+1)e^{kt/2}$. For $k>0$ this follows on height $t/2+1/k$ by Cauchy–Schwarz on the negative Laurent part of $F_k(\psi(w))$ with squared Dirichlet norm at most $k$ by Grunsky, then by the maximum principle. The geometric tail with ratio $e^{-t/4}$ now beats any prescribed power of $t$ at that degree by increasing $C$. The functional error on the chosen contour is at most $t^4 I(t/2)\lesssim t^3$.

Averaging the equally spaced test over all angular translates gives
$$
 t\,\operatorname{mean}_\theta|V'(t+i\theta)|
    \le C\log(1/t)(1+N_K(C\log(1/t)/t)).
$$
Integrating radially from $t$ to $1/4$ proves (3). Since $R_K(z)=1$ and $I_{1,K}\ge1$, whenever the integral means exponent exists the norm exponent exists and is equal to it. For the lower bound use $t=C'\log D/D$ in (3) with $C'$ sufficiently large.

## 2. The signed functional in a dynamical plane

For $c\in M$ let $\phi_c=\psi_c^{-1}$. Put
$$
 \mathcal L_c Q=R_{K_c}((z-c)Q),\qquad
 D_c(s)=\mathcal L_c((s-z)^{-1})=(s-c)(\phi_c'(s)/\phi_c(s))^2 .
$$
The last equality is a generating series at infinity. Define the polynomial operator
$$
 (\mathcal B_c Q)(u)=\frac{(z-c)Q(z)+(z+c)Q(-z)}{2z},
          \qquad z^2=u-c .
$$
Then $\mathcal L_c1=1$ and $\mathcal L_c\mathcal B_c=\mathcal L_c$. Indeed $D_c(s)=(s-c)D_c(f_c(s))$ by the exterior functional equation and $\mathcal B_c((s-z)^{-1})(u)=(s-c)/(f_c(s)-u)$. Moreover $\mathcal B_c$ reduces degree $m$ to at most $\lfloor m/2\rfloor$ and pulls out factors in $f_c$. Hence
$$
 \mathcal L_c(Q(z)T(f_c^a(z)))=(\mathcal L_c Q)(\mathcal L_c T)
                      \quad(\deg Q<2^a).
$$
In particular $N_c(a)=\sup_{\deg Q<2^a,\ \|Q\|_{K_c}\le1}|\mathcal L_c Q|$ is supermultiplicative in $a$, by taking products of this form. These norms start at one for $a=0$.

For fixed $c\ne0$ they have the same growth as $N_{K_c}(2^a)$ on the logarithmic scale. The factor $z-c$ costs at most a fixed norm and one degree. Conversely $R_{K_c}$ only sees the odd part by symmetry, so $\mathcal L_c(H_{\rm odd})=-c R_{K_c}(H)$ and $\|H_{\rm odd}\|_{K_c}\le\|H\|_{K_c}$. At $c=0$ the compact set is the unit disk and both exponents vanish. Thus by §1, Fekete's lemma and (2) proved below,
$$
       \sup_{a\ge1}\frac{\log N_c(a)}a
       =\lim_{a\to\infty}\frac{\log N_c(a)}a
       =\mathcal P_c(1)-2\log2 .
$$

### How this functional enters the parameter recurrence

Write $\mu(H)=[c^{-1}]HG$ for the harmonic mean from infinity. If $d=2^n$ and $\deg H\le d-2$, then
$$
     R(H P_n)=-R(cH)+2\mu(H)/d,\qquad \mu(H P_n)=0 .
$$
Indeed $P_n-\Phi^d=O(c^{1-d})$, so the first identity follows from [MovingCoefficients (8b)](MovingCoefficients.md). For the second use $P_n G=P_n'/d+O(c^{-d})$. Consequently for $i_1<\cdots<i_r$, $r>0$ and $2^{i_1}\ge\deg H+r+2$,
$$
  R\left(H\prod_{j=1}^r P_{i_j}\right)=R(H(-c)^r)+2^{1-i_1}\mu(H(-c)^{r-1}).
$$
Strip the largest index first. The degree fits at each step since the sum of the smaller distinct powers is at most $2^{i_j}-2^{i_1}$. Every harmonic term except the last vanishes by the second identity.

Use $L$ with $2^L>\deg Q$. Uniquely write
$$
        Q(z)=\sum_{A\subset\{0,\ldots,L-1\}} q_A(c)
                                 \prod_{j\in A} f_c^j(z).
$$
The monomials on the right are monic of distinct degrees $0,\ldots,2^L-1$, so all $q_A$ are polynomials of bounded degree for this fixed block. Set
$$
 \begin{aligned}
    B(c)&=\sum_A q_A(c)(-c)^{|A|}=\mathcal L_c Q,\\
    b_0(c)&=q_\varnothing(c),\\
    C(c)&=\sum_{A\ne\varnothing}
              2^{-\min A}q_A(c)(-c)^{|A|-1}.
 \end{aligned}
$$
The sign in $B$ follows from $\mathcal L_c((z+c)p(f_c(z)))=0$. For $W_{r,n}=\prod_{k<r}Q(P_{n+kL})$ and $2^n\ge\deg H+C_Qr+4$ with $C_Q$ large enough, we get
$$
 \boxed{\displaystyle
 R(HW_{r,n})=R(HB^r)+2^{1-n}\mu\left(
       H C\sum_{k=0}^{r-1}2^{-kL} b_0^k B^{r-1-k}\right).}          \tag{4}
$$
Here $\mu$ is harmonic probability from infinity, applied to polynomials. Indeed in each term only the earliest selected mark contributes to the harmonic correction. All preceding blocks are empty and all subsequent blocks are unrestricted. The additive degree cost includes at most $rL$ selected marks.

## 3. Pressure upper bound

### 3.1. A local area bound of subexponential rate

We give the local area argument for the curves needed here. Compare the general local volume strategy of Yomdin as discussed in [Burguet, equation (4)](https://burguet.pages.math.cnrs.fr/files/LMS.pdf#page=4). Write $dm=dA/\pi$ for normalized planar area. Use the complex polynomial map $F(c,z)=(c,z^2+c)$, and write $Z_j(c)=(c,P_j(c))$. Fix a large compact ambient ball containing all orbits through the times under consideration. For every $\eta>0$ there is an $\varepsilon>0$ such that for any reference orbit $\zeta_j$ in this ball and all $m$,
$$
 \int_{\{|Z_j-\zeta_j|\le\varepsilon,\ 0\le j\le m\}}
                 |P'_m(c)|^2\,dm(c)\ \le C_\eta e^{\eta m}.         \tag{5}
$$
Exactly the same proof holds for a fixed parameter and the disk of initial points $z\mapsto f_c^j(z)$.

Choose a large step length $s$ and sample the times $0,s,2s,\ldots,m$, including a final shorter step. Index these sampled times by $l=0,\ldots,b$, and put $V_l=(Z_{j_l}-\zeta_{j_l})/\varepsilon$. Choose $\varepsilon$ so small for this fixed $s$ that $|V_l|\le2$ implies $|V_{l+1}|\le 2A^s$ by the Lipschitz bound $A$ on a fixed larger ball, through all intervening steps. Let $\chi$ be a smooth square cutoff equal to one on the unit ball, zero outside radius two, with $|\nabla\chi|^2\le C\chi$. Put $\chi_l=\chi(V_l)$ and
$$
 D_l=\int \left(\prod_{k<l}\chi_k\right)
                        \Delta\log(1+|V_l|^2)\,dA .
$$
The Laplacian is nonnegative and dominates $c|V_l'|^2$ on $|V_l|\le2$ by direct differentiation of the logarithm of a squared holomorphic vector norm plus one. The initial integral is bounded absolutely by the affine formula. For $l>0$ integrate by parts onto the product. On its differentiated support $|V_{l-1}|\le2$, so the logarithm is $O(s)$, uniformly in the reference orbit and in the small radius.

Single-cutoff derivatives of order two are bounded by $C|V_k'|^2$ on $|V_k|\le2$. A mixed derivative with $k<a<l$ has absolute value bounded, apart from the other untouched cutoffs, by
$$
    C\big(2^{a-k}|V_k'|^2\chi_a+2^{k-a}|V_a'|^2\chi_k\big)
$$
on the intersection of the two cutoff supports. Thus in the term charging index $k$ all the earlier cutoffs are still present, and so for index $a$. Drop unneeded later ones. Summation yields
$$
                  D_l\le Cs\sum_{k<l}2^{l-k}D_k .
$$
This implies $D_b\le C(C's)^b$. On the set in (5) all earlier cutoffs equal one, so its left side is at most $C\varepsilon^2 D_b$. Taking $\log(C's)/s<\eta$ proves (5). No control of global polynomial degrees or the number of components of the orbit ball is required.

### 3.2. Relating the exterior integral to weighted orbit volume

For $t\downarrow0$ choose $d=2^m$ with $16\le dt\le32$. At all heights in $[0.9t,1.1t]$, the estimate $P_m(\Psi(w))=w^d+O(|w|^{1-d})$ and Cauchy's inequality give
$$
     |(P_m\circ\Psi)'(w)|\asymp d,\qquad |P_m(\Psi(w))|\lesssim1 .
$$
The constants are absolute. Indeed $w^{d-1}(P_m(\Psi(w))-w^d)$ is bounded at infinity by the Laurent gap, and has boundary limsup in modulus at most three since all cluster values of $\Psi$ are in $\partial M$ and the orbit there stays in $|z|\le2$. The maximum principle and differentiation on disks of radius $1/d$ give the stated bounds. The earlier marks are uniformly bounded by escape at large modulus. Submean applied to $|\Psi'|^{-p}$ across this annulus and change of variables $c=\Psi(w)$ give
$$
 I_p(t)\lesssim_p d^{-p-1}\int_{\rm collar}|P'_m(c)|^{p+2}\,dm(c).
                                                                         \tag{6}
$$
Indeed the submean costs $1/t$, while $dA_w=|\Psi'|^{-2}dA_c$. Write $g$ for the Green function of $M$, and $g_c$ for that of $K_c$, given more generally by the dynamical escape rate. Then $g(c)=g_c(c)$. By the exterior case of [Cubic](Cubic.md), $|(f_c^j)'(c)|\ge(j+1)^{-3}$ throughout that collar. In fact $P'_m=(f_c^m)'(c)\sum_{j=0}^m 1/(f_c^j)'(c)$, so
$$
        |P'_m(c)|\le C(m+1)^4 \prod_{j=0}^{m-1}|2P_j(c)|.
$$
For a fixed $c\in M$, use $f_c^m(\psi_c(w))=\psi_c(w^d)$ on the exterior of $K_c$. The same comparison on the collar holds by compactness at the fixed large heights. The derivative in that case is exactly the product.

### 3.3. Weighted separated sets

For clarity the entropy argument is given explicitly. On the compact collar in the parameter plane greedily choose a point maximizing the product weight $\prod_{j<m}|2P_j|^p$, remove its open orbit ball of radius $\varepsilon$ through time $m$, and repeat on the remaining compact set. This terminates with an $\varepsilon$-separated finite set since the orbit map is continuous. Equations (5) and (6) bound the integral up to the polynomial factors by $d^{-p-1} C_\eta e^{\eta m}$ times the sum of the weights at the chosen points.

The latter sum has logarithmic upper rate at most $\mathcal P_*(p)$. In detail normalize the weights to probabilities $\sigma_m$ on the chosen initial graph points in $\mathbb C^2$, and pass to a convergent subsequence of the time averages $\nu_m=(m+1)^{-1}\sum_{j=0}^m F_*^j\sigma_m$. The limiting probability $\nu$ is invariant since all points throughout the time interval stay in a fixed compact ball. Its projection in the parameter lies in $\partial M$ by the collar heights, and it is carried by bounded forward orbits by invariance. For a finite partition $\mathcal A$ of the ball of diameter less than $\varepsilon$ and $\nu$-null boundaries, the $m+1$ names are distinct. Its entropy against $\sigma_m$ is exactly the entropy of the discrete weights. For any fixed block length $l$ the chain rule, summed over the $l$ starting residues and using concavity of entropy, gives that entropy divided by $m+1$ at most
$$
     \frac1l H_{\nu_m}\left(\bigvee_{j<l}F^{-j}\mathcal A\right)
                +O(l\log|\mathcal A|/(m+1)).
$$
Extend the partition outside the ball with a spare atom and take the ball slightly larger than all orbit points. Pass to the limit by the null boundary condition and invariance, and then let $l\to\infty$. The mean logarithmic weight divided by $m$ has upper limit at most $p\int\log|2z|\,d\nu$ by first truncating from below. The omission of the last orbit point in that sum is harmless for each fixed truncation. Adding the two bounds gives the claimed rate by the entropy formula for the partition sum. Indeed ergodic decomposition makes the parameter constant on each ergodic component and averages the entropy and the potential integral. The identical argument in the fixed fiber gives $\mathcal P_c(p)$. Taking $\eta\downarrow0$ proves the upper bounds in (2). The means are at least one by subharmonicity at infinity in the reciprocal coordinate, so the two proposed right sides are nonnegative.

## 4. High-entropy inverse branches

We need a concrete form of the usual inverse-branch construction. Suppose $c\in M$ and an ergodic probability $\nu$ on $K_c$ has entropy $h$ and exponent $\chi=\int\log|2z|\,d\nu$ with
$$
                        h+p\chi>(p+1)\log2 .
$$
Then $\chi>\log 2$ by the [degree entropy bound](https://www.ub.edu/dynsys/wp-content/uploads/AnnouncementHan.pdf#page=1) $h\le\log2$ for a degree-two polynomial on its filled Julia set. For $p\le1$ the measure is non-atomic since a periodic orbit has zero entropy and $\chi\le2\log2$. For $p>1$ an atomic orbit can have the inequality. In that case use the single repelling return branch of the orbit and its iterates in the following construction, with entropy zero. The non-atomic argument below applies in all other cases.

### 4.1. The inverse estimates

Put $J_c=\partial K_c$. For every small $\eta>0$ with $\chi-\eta>\log2$, there are arbitrarily large $L$, a disk $U$ centered on $J_c$ and $M_L\ge\exp((h-3\eta)L)$ distinct holomorphic inverse branches $\gamma_l$ of $f_c^L$ on a neighborhood of $\overline U$, mapping it compactly into $U$ with disjoint closed images, and
$$
              \sup_U|\gamma_l'|\le e^{-(\chi-\eta)L}.               \tag{7}
$$
For the non-atomic construction take the natural extension with typical history $(z_0,z_{-1},\ldots)$. By Birkhoff in negative time, and Borel–Cantelli using the integrability of $\log^-|2z|$, on a positive measure set of histories
$$
 \prod_{l=1}^j |2z_{-l}|\ge C^{-1}e^{(\chi-\eta/2)j},
                \qquad |z_{-j}|\ge C^{-1}e^{-\rho j}
$$
simultaneously for all $j\ge1$ with one $C$, where $2\rho<\chi-\eta/2$. These imply a common inverse disk at $z_0$. In detail, denoting the product by $D_j$, pull a displacement $v$ backwards from time zero. As long as the displacement at time $-j+1$ is at most $2|v|/D_{j-1}$, its ratio to $|z_{-j}|^2$ is bounded by $C'|v|\exp(-(\chi-\eta/2-2\rho)j)$. Choose $|v|$ uniformly small so the square root about $z_{-j}$ is defined and the product of all relative errors in its linear approximation is less than two. The displacement bound then propagates. This gives a uniform univalent inverse of every depth with image radius bounded by $2|v|/D_j$ and the corresponding derivative bound on a smaller concentric disk by Cauchy. Thus all intermediate backward distances contract at rate $C'e^{-(\chi-\eta/2)j}$.

For the branch count take a finite partition with entropy at least $h-\eta$, having boundary of measure zero. Such partitions exist by taking a refining sequence of small-mesh continuity partitions. Choose a small boundary neighborhood of measure $\delta$ with the entropy of changing $2\delta L$ names among the partition letters less than $\eta L$ for large $L$. Restrict the preceding positive measure set to a smaller patch with the zero-time coordinate within a very small ball about a common point $y\in J_c$. This point can be chosen off $c$ in the non-atomic case. The measure lives on $J_c$ since positive Lyapunov exponent excludes interior points by Cauchy. Choose a disk $U$ about $y$ with, say, four times the patch radius, small enough that the uniform inverse estimates hold on a neighborhood of its closure and that the whole intermediate contraction bound times its diameter is smaller than the width of the chosen boundary neighborhood.

There are arbitrarily large $L$ with probability of returns from the patch back to itself bounded below by a fixed positive constant, by the mean ergodic theorem. By Shannon–McMillan–Breiman and Birkhoff, discard a set of probability tending to zero so that each remaining forward $L$-name has probability at most $e^{-(h-2\eta)L}$, and at most $2\delta L$ visits to the boundary neighborhood occur. Each returning history at time $L$ supplies an inverse branch of length $L$ on $U$ returning inside $U$ with (7). Any two such branches either coincide or have disjoint images on the closed disk by local invertibility and analytic continuation. One branch accounts for at most $e^{\eta L}$ names, by the intermediate contraction bound and the boundary count. This gives the asserted number, allowing a harmless arbitrarily small reduction of the initial entropy tolerances to absorb the constant prefactor. The atomic case uses instead a fixed disk about the repelling point, with $L$ large multiples of its period. If that point happens to be the critical value, it would lie on a superattracting cycle, which is excluded.

Each finite system just obtained persists over a complex neighborhood of the parameter, with (7) after replacing $\eta$ by $2\eta$, by holomorphic implicit inversion and compactness. Its images can be assumed to lie in the concentric disk of half the radius by taking $L$ sufficiently large in the construction.

### 4.2. Selecting a parameter that is transverse to the loops

If $c\in\partial M$, choose one of these branches and its attracting fixed point for the inverse dynamics. This is a repelling point of forward period dividing $L$, with derivative of the $L$th iterate exceeding $2^L$. Arbitrarily near $c$ there is a parameter $c_*$ for which the critical orbit eventually lands on this continued repeller. If it does not already land at $c$, all inverse branches landing on the chosen point are noncritical there. Choose three distinct preimages of sufficiently large fixed depth, continuing holomorphically on a small parameter disk. If no orbit in this disk landed on the moving repeller, all the functions $P_n$ would omit these three moving targets, so after a holomorphic moving Möbius normalization they would be normal by Montel. This is impossible at a parameter of $\partial M$, since on an open subset there is escape to infinity and at the parameter itself the values remain bounded. Thus we can take $c_*$ with the persisting loop system and $|\lambda|>2^p$ at the actual least period $p$ of the repeller. Here $p$ in $2^p$ denotes period, independently of moment order. Section 5 applies. The local chart then shows that $c_*\in\partial M$.

## 5. The transverse chart

Let $c_*$ be a parameter where $P_s$ first meets a repelling cycle of period $p$ and multiplier $\lambda$ with $|\lambda|>2^p$. For $\mathrm i$ take $s=1,p=2,\lambda=4(1+\mathrm i)$. The derivative of $P_3-P_1$ at $\mathrm i$ is $-4+8\mathrm i$. In general the transversality here has a short algebraic proof. Put $P_{-1}=0$, and note $s\ge1$ since a cycle containing the critical value must also contain zero. Then
$$
  P_{s+p}-P_s=(P_{s+p-1}-P_{s-1})(P_{s+p-1}+P_{s-1}).
$$
The first factor is nonzero and the second vanishes by minimality and repulsion. The base parameter is integral since the second factor is monic. The half derivative of the second factor is $1+P_{s+p-2}P'_{s+p-2}+P_{s-2}P'_{s-2}$. Modulo any prime over 2 this is $1$. The two marks at time one earlier agree by injectivity of squaring in the residue field and each nonnegative-index derivative is $1$ modulo that prime. If $s=1$ both preceding marks vanish in the residue field. Thus the half derivative is nonzero. This proves the required transversality with the repelling branch by implicit differentiation.

With $\delta=\lambda^{-j}$, linearize $f_c^p$ at the moving point $\alpha(c)$ with $\alpha(c_*)=P_s(c_*)$. The linearizing coordinate with derivative one is holomorphic also in $c$. For example, write $h_c$ for the local inverse at the repeller in centered coordinates. It contracts at a rate $q$ with $|\lambda(c)|q^2<1$ uniformly on small disks. The consecutive differences of $\lambda(c)^j h_c^j$ are then summable by the quadratic Taylor error. By transversality the linearizing coordinate of $P_s(c)$ has a simple zero. On a small disk in $u$,
$$
  P_{s+jp}(c_*+\delta u)\to F(u),\qquad
  2^{jp}g(c_*+\delta u)\to 2^{-s}g_{c_*}(F(u)),
$$
locally uniformly, where $F'(0)\ne0$. For the second limit use $g(c)=2^{-a}g_c(P_a(c))$ at $a=s+jp$ and joint continuity. Indeed the moving multiplier contributes $(\lambda(c)/\lambda)^j=1+o(1)$ uniformly on these scales. Shifting the times forward by a fixed number of steps to any other point on this cycle still gives a holomorphic limit with nonzero derivative, since the cycle avoids zero. The limiting repelling point belongs to the Julia set, so there is an escaping $u_0$ arbitrarily near zero with nonzero escape gradient. Compact local harmonic convergence then gives, for $z_j=c_*+\lambda^{-j}u_0$,
$$
 \operatorname{dist}(z_j,M)\gtrsim|\lambda|^{-j},\quad
 g(z_j)\asymp 2^{-jp},\quad G(z_j)=(\lambda/2^p)^j(A+o(1)),\quad A\ne0 .
$$
The complex phase is $\lambda^j$, from the holomorphic derivative $2\partial g$. For $\mathrm i$ the square contributes $(2\mathrm i)^j$.

## 6. Lower bounds at every inverse order

Fix loops as in §4, and let $A_l$ be lower bounds on their forward derivatives on the image disks, with $A_l>2^L$. Write $S_p=\sum_l A_l^p$. Keep fixed margin in these estimates for parameter variation. In the fixed dynamical plane, choose a small closed disk $E\subset U\setminus K_c$ of escaping points, since $U$ contains a Julia point. For all words $w$ of length $r$, the sets $\gamma_w(E)$ are disjoint. On them $g_c$ is between positive fixed multiples of $2^{-rL}$ and the exterior coordinate derivative has modulus comparable to $2^{-rL}|(f_c^{rL})'|$ by the dynamical chain rule and the fixed compact target. Integrating over the union and changing variables gives
$$
 \int_{\alpha\, 2^{-rL}\le\log|\zeta|\le\beta\,2^{-rL}}
           |\psi_c'(\zeta)|^{-p}\,dA_\zeta
                       \ \gtrsim\ 2^{-(p+2)rL} S_p^r                \tag{8}
$$
for some fixed $0<\alpha<\beta<\infty$. Indeed the integral in the physical plane contains the $(p+2)$th power of the exterior derivative. The area substitution by the forward iterate cancels two powers.

In the parameter plane move the loops to $c_*$ as in §4.2. The target disk $E$ can now be chosen in $U\setminus K_{c_*}$ about a point near the selected repeller. On a neighborhood of this compact disk and for all parameters sufficiently close to $c_*$ the dynamical escape rates are bounded above and below by positive constants, their complex derivatives in the dynamical argument are bounded away from zero, and their partial derivatives in the parameter are bounded. To justify the derivative assertions, iterate the compact disk into the domain of a uniform normalized Böttcher germ and use the escape functional equation. At $c_*$ the exterior Böttcher coordinate is conformal. Shrink the neighborhoods by continuity.

The chart in §5 gives arbitrarily late fixed times $a$ for which $P_a$ has an inverse branch $\sigma_a$ on a fixed disk about the selected repelling cycle point, mapping into a small parameter disk about $c_*$, with derivative uniformly tending to zero. This follows directly from the locally uniform convergence on the scaled chart and its nonzero limiting derivative. Prepend a fixed number $l_0$ of copies of the distinguished inverse loop to all words so that their images of $U$ lie in that disk, uniformly in a smaller complex parameter neighborhood. With $a$ sufficiently large, for every $z\in E$ and word $w$ the map
$$
              c\longmapsto \sigma_a(\gamma_{c,w}(z))
$$
is a strict contraction into a fixed smaller closed parameter disk. Here the prepended copies are included in $w$. Indeed the holomorphic dependence of all the compositions on the parameter is uniformly bounded by the fixed target disk $U$ on a larger neighborhood, so Cauchy's estimate bounds their parameter derivatives independently of word length. The contraction has a holomorphic fixed point $c_w(z)$, and
$$
       P_a(c_w)=\gamma_{c_w,w}(z),\qquad
       P_m(c_w)=z,\qquad m=a+(r+l_0)L .
$$
The images of these parameter inverses are disjoint since a common point would determine $z$ and the same inverse word at that parameter. Differentiating at the fixed point gives
$$
    P_m'(c_w(z))
      =\frac{P_a'(c_w)-\partial_c\gamma_{c_w,w}(z)}
                    {\partial_z\gamma_{c_w,w}(z)} .
$$
The numerator is bounded away from zero by the same choice of $a$. Thus $|P_m'|\gtrsim\prod_{l\in w}A_l$, with the extra prefix absorbed in constants. On these images $g(c)=2^{-m}g_c(P_m(c))$. Differentiation shows $|\Phi'(c)|\asymp 2^{-m}|P_m'(c)|$ for large $r$ since the parameter partial derivative of $g_c$ at the target is bounded. The substitution in (8) works verbatim with $\Psi$ and exponent $m$ in place of $rL$.

The angular means are monotone when the exterior radius decreases, by subharmonicity in the reciprocal coordinate. Divide each lower bound by the annulus thickness $O(2^{-m})$ to get the lower angular rate at its inner radius. The depths have fixed spacing $L$, so this proves the lower bound for the full liminf. Equations (7) and the count of branches give $\log S_p/L\ge h+p\chi-O_p(\eta)$. Sending $\eta\to0$ proves (2) in every case of strict gain, while zero gain follows from the lower bound one.

### 6.1. Interior versus boundary

In fact $\sup_{c\in M}\mathcal P_c(p)=\mathcal P_*(p)$. Here is a direct maximum-principle proof. With $R$ a large fixed constant consider
$$
  J_m(c)=\int_{|u|\le R}\sum_{f_c^m z=u}|(f_c^m)'(z)|^p\,dm(u)
        =\int_{|f_c^m z|\le R}|(f_c^m)'(z)|^{p+2}\,dm(z).
$$
This is continuous subharmonic in $c$, by local holomorphic root branches away from collisions, bounded extension at collisions, and integration. More explicitly for fixed $u$ the discriminant is not identically zero because the critical values $f_c^j(0)$ are nonconstant in $c$, and the root multiset and derivative vary continuously. Thus the supremum on $M$ lies on $\partial M$.

For variable $c_m\in\partial M$ all the orbits in the right integral are uniformly bounded through time $m$. The fixed-fiber proof of §3.1 is uniform for these maps, and the weighted separated-set argument with the parameters included in the compact ambient space gives
$$
      \limsup_m m^{-1}\log\max_{c\in M}J_m(c)\le\mathcal P_*(p).
$$
For any fixed $c\in M$ the loop lower bound uses the first integral with target $u\in E$ and gives at least $m(E)\,S_p^r$ at $m=rL$. This covers strict gain. In the remaining case §3 already gives $\mathcal P_*(p)\ge(p+1)\log2$. Taking the supremum of the lower rates proves the claim. This avoids a density hypothesis for hyperbolic parameters.

## 7. What the exponent determines about area

The rate in (1) measures the positive Lyapunov pressure excess. Its positivity at a single Misiurewicz parameter rules out boundedness and all subpower bounds for the global functional. The strict inverse first-power upper bound applied in [InverseMean](InverseMean.md) thus implies $\mathcal P_*(1)<(9/4)\log2$. The weighted return products now suffice to recover the full optimal exponent.

However, even the entire inverse spectrum plus the growth exponent of $N$ cannot directly normalize the area. For a concrete control take
$$
        D_\epsilon(c)=c+\epsilon(c+2)^2/c^3,\qquad
                  \widetilde\Psi=D_\epsilon\circ\Psi .
$$
For small real $\epsilon$ this is univalent on $|c|\ge1/8$ since the displacement is Lipschitz there. Write $\widetilde M$ for the omitted set. The new inverse means at every order are comparable by fixed constants to the old ones by boundedness above and below of $D_\epsilon'$ on the exterior. The omitted area is strictly nonconstant in $\epsilon$ by the area theorem. The negative Laurent coefficients change from $b_j$ to $b_j+\epsilon [w^{-j}]((\Psi+2)^2/\Psi^3)$, with nonzero displacement at index one.

Even the polynomial growth functions are comparable at **the same degrees**. For any polynomial $H$ bounded by one on $M$, let $E=D_\epsilon^{-1}$ in the exterior, and set
$$
  V(z)=H(E(z))D_\epsilon'(E(z)),\qquad \widetilde H=[V]_+ .
$$
This polynomial part at infinity has degree at most $\deg H$. Its norm on $\widetilde M$ is bounded independently of the degree. Indeed on the curve $D_\epsilon(\{|c|=3/16\})$ the function $V$ is uniformly bounded, the curve is a positive distance inside the omitted set, and its Cauchy integral bounds the negative Laurent part on the outer boundary. The full $V$ is uniformly bounded there as well. Use the maximum principle for $\widetilde H$. Changing variables at infinity with $\widetilde G(D_\epsilon(c))=G(c)/D_\epsilon'(c)$ gives
$$
                  \widetilde R(\widetilde H)=R(H).
$$
The negative Laurent part does not contribute because $\widetilde G^2$ starts in order $z^{-2}$. Reversing the same construction gives the opposite comparison. Thus $N(D)\asymp\widetilde N(D)$ uniformly in $D$ despite the varying area. The control changes the physical recurrence. It isolates a limitation on using only these rates or the two-sided norm comparisons. A further input sensitive to the global normalized derivative itself would still be needed to evaluate $a=|M|/\pi$.

### The extra information in the two-depth calculation

It matters which identity one transports to other maps. Write $b_j=[w^{-j}]\Psi(w)$ and $F_j$ for the Faber polynomial. For $j\ge1$ the identity
$$
         [w^0]\Psi(w)F_j(\Psi(w))=(j+1)b_j
$$
is universal by Grunsky symmetry. But the evaluation of this constant term by
$$
 L_{j,d}=2d\left([x^{6d}]-[x^{3d}]\right)
     \frac{x F_j(\Psi(1/x))}{\Psi'(1/x)}
$$
in [MovingCoefficients §2.1](MovingCoefficients.md) uses the specific recurrence. For instance take $\Psi(w)=w-1/2+\epsilon/w$, $0<\epsilon<1$. Then $F_1(c)=c+1/2$ and the series in this display is $(1+\epsilon x^2)/(1-\epsilon x^2)$. For dyadic $d\ge16$ we get $L_{1,d}=4d(\epsilon^{3d}-\epsilon^{3d/2})<0$ whereas $2b_1=2\epsilon>0$. After using the specific recurrence, the resulting energy sum is the usual one and still needs an independent evaluation.

## 8. Two-sided finite extremal characterization

There is a more concrete pressure normalization if one wants upper certificates as well as lower ones. Define, with multiplicity,
$$
    B_n(c,p)=\max_{u\in K_c}\sum_{f_c^n(z)=u}|(f_c^n)'(z)|^p,
            \qquad B_n^*(p)=\max_{c\in M} B_n(c,p).
$$
This notation is independent of the single-block polynomial $B(c)$ in §2. Then
$$
   \mathcal P_c(p)=\inf_{n\ge1}\frac{\log B_n(c,p)}n,\qquad
   \mathcal P_*(p)=\inf_{n\ge1}\frac{\log B_n^*(p)}n .               \tag{9}
$$
Indeed the compact maxima exist by upper semicontinuity of $K_c$ and continuity of the root multisets. Both sequences are submultiplicative by the chain rule and complete invariance of $K_c$. Their upper exponential rates are bounded by the corresponding pressures by applying submean in $u$ to the nonnegative branch sum, using a fixed disk of radius one about each $u\in K_c$ and then §6.1 with $R\ge4$. For fixed $c$ just omit the parameter maximum in that argument.

For the lower rate, a loop system of length $L$ gives $B_{rL}(c,p)\ge S_p^r$ at a target point of the invariant limit set in $U$. This suffices for every strict gain by submultiplicativity and (7). The no-gain baseline follows also at **each** depth by harmonic measure on $K_c$. That probability $\mu_c$ is balanced under $f_c$, and $\int\log|2z|\,d\mu_c=\log2$ by the equilibrium potential at zero. Thus Jensen gives
$$
 B_n(c,p)\ge
      \int\sum_{f_c^n z=u}|(f_c^n)'(z)|^p\,d\mu_c(u)
     =2^n\int |(f_c^n)'|^p\,d\mu_c
     \ge 2^{(1+p)n}.
$$
One can check the equilibrium identity by the usual Green potential of the compact full filled Julia set of a monic polynomial, of capacity one. Balance follows from $g_c\circ f_c=2g_c$ by pulling back its Laplacian. This proves (9).

In particular, if $\kappa$ denotes (1), then
$$
       \boxed{\displaystyle
        2^\kappa=
          \sup_{c\in M,\ a\ge1} N_c(a)^{1/a}
          =\inf_{n\ge1}\frac{B_n^*(1)^{1/n}}4 .}                   \tag{10}
$$
These are genuine upper and lower families. For each upper bound, replace the compact graph $c\in M,u\in K_c$ by $|c|,|u|\le2$ and the first $s$ mark and orbit restrictions $|P_j(c)|,|f_c^j(u)|\le2$. The sets decrease to the graph, and the maxima decrease to the claimed value at fixed $n$. For rational $p>0$ the finite upper problems use only real polynomial equalities and inequalities, by listing all roots with multiplicity via the coefficient factorization. They therefore admit exact algebraic optimization in principle. For lower bounds at $p=1$, §4.2 allows restriction to algebraic parameters landing on repelling cycles. Enumerate them and polynomials with rational complex coefficients, using the decreasing outer approximations of $K_c$ for upper bounds on each polynomial norm. Indeed any strict gain can be approximated from below by one of the persistent loop systems at a landing parameter (§§4 and 6), hence by a finite block norm there by §2. Rational approximation of the test coefficients preserves any strict lower estimate. The two searches with running bounds converge to the same exponent. No effective rate or practical complexity is implied. These finite quantities estimate the spectrum, and §7 explains why that alone falls short of estimating the desired area.

## 9. A degree-sixteen certificate

Take $c=i$, with $i\mapsto-1+i\mapsto-i\mapsto-1+i$ and cycle multiplier $4(1+i)$. This is a boundary parameter by §5. Also $K_i$ lies in the disk of radius $(1+\sqrt5)/2<13/8$ by escape outside that radius. Write $f=f_i$ and $\mathcal L=\mathcal L_i$.

For $m\ge0$ set $T_m(z)=\prod_{j:\,\mathrm{bit}_j(m)=1} i f^j(z)$ and $T_0=1$. Then $\deg T_m=m$ and $\mathcal L T_m=1$. Indeed deleting a low zero bit uses invariance, and deleting a low one bit uses $\mathcal L[i z\,g(f(z))]=\mathcal L[g]$. Set $Q_{16}=\sum_{m=0}^{16}(a_m+i b_m)T_m$, using the following ordered list of pairs.

```text
 (2537,-1660), (855,-994), (1645,-435), (967,437),
 (505,6), (764,362), (-489,664), (-691,123),
 (491,565), (189,-894), (180,666), (469,1721),
 (473,-128), (1242,473), (499,-802), (-862,-344), (1226,240)
```

Their sum is $(10000,0)$. The integer proof [check_inverse_growth.py](check_inverse_growth.py) verifies
$$
             |Q_{16}(z)|\le6299\quad
                  \text{if } |f^j(z)|\le13/8\text{ for }0\le j\le6 .
$$
Therefore $N_i(5)\ge10000/6299$ and
$$
                  \kappa\ge\frac{\log_2(10000/6299)}5>\frac2{15},
      \qquad 10000^3>4\cdot6299^3.
$$
For the verification use enclosing disks with a single denominator $D=2^{32}$. Each triple $(x,y,r)$ represents the center $(x+iy)/D$ and radius $r/D$. Write $N(x,y)=1+\lfloor\sqrt{x^2+y^2}\rfloor$, computed by integer square root. For multiplication of $(x,y,r)$ by $(u,v,s)$ and addition of $(X,Y,t)$ return
$$
 \left(
  \left\lfloor\frac{xu-yv}D\right\rfloor+X,\
  \left\lfloor\frac{xv+yu}D\right\rfloor+Y,\
  \left\lfloor\frac{r N(u,v)+s N(x,y)+rs}{D}\right\rfloor+3+t
 \right).
$$
The center rounding is less than $\sqrt2/D$ in Euclidean norm and the radius rounding loses less than $1/D$, justifying the additional three units. The root square has center zero and half-width two. A square with center $(x+iy)/D$ and half-width $h/D$ is enclosed by the disk $(x,y,3h/2)$. All $h$ encountered are even. Subdivide into four squares by halving the half-width and offsetting both coordinates by the new half-width with independent signs.

Exclude if the orbit disk $(u,v,s)$ satisfies $u^2+v^2>(13D/8+s)^2$. Otherwise evaluate $Q_{16}$ by starting with the listed coefficient disks and eliminating bits in order $4,3,2,1,0$. For bit $j$ replace each entry $v_u$ with $u<2^j$ by $v_u+i f^j(z)v_{u+2^j}$, padding absent entries by zero, and discard the upper half. Accept if the final disk satisfies $N(u,v)+s\le6299D$. The terminal counts by first excluded time followed by the polynomial-bound count were
$$
        (36,94,214,460,905,1919,8508,46836).
$$
The tree had $58972$ leaves and maximum depth $19$.
