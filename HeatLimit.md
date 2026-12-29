# The heat limit for the Mandelbrot equilibrium measure

Informal proof for review, 28 December 2026. Let $M$ be the Mandelbrot set, $G_M$ its exterior Green function extended by zero, and $\Phi$ its normalized exterior map. Write $P_0(z)=z$, $P_{m+1}(z)=P_m(z)^2+z$, $D=2^m$, $G=G_M$ with $G(z)-\log |z|\to0$ at infinity, and $dm=dA/\pi$. Our logarithmic potentials use $\log|z|$ and we use $a=m(M)$. Write $\lambda_F=(2\pi)^{-1}\Delta F$. The operator is $H_{D,t}=\exp(-t\partial_z^2/(2D))$.

**Claim.** At every fixed $t\in\mathbb C$, $h\in\mathbb R$ and arbitrary real phases $\theta_m$, put
$$
        Q_{m,t,h}=H_{D,t}P_m-\exp(hD+i\theta_m).
$$
Then locally in $L^1$,
$$
   D^{-1}\log|H_{D,t}P_m|\longrightarrow W_t,\qquad
   D^{-1}\log|Q_{m,t,h}|\longrightarrow \max(h,W_t).             \tag{1}
$$
The empirical zero measures converge to the respective Riesz measures. This holds for fixed $t$ and any heights converging to $h$. In particular no generic-phase or no-flat-level hypothesis is needed. For $t=0$, $W_0=G$. For $t\ne0$ choose $\alpha$ with $t=b e^{2i\alpha}$, $b>0$. The answer is the contour barrier
$$
 W_t(w)=\inf_\gamma\ \sup_{v\in\gamma}
     \left\{G(w+e^{i\alpha}v)+\frac{\Re(v^2)}{2b}\right\}.        \tag{2}
$$
The paths go from negative to positive imaginary infinity, piecewise smooth with vertical tails. The phase rotates both the domain and the direction of heat. This formula specifies the barrier before the constant $h$ is inserted. Applying (2) to $\max(G,h)$ without further justification risks a different answer, even in a disk example.

The key issue is selection of a unique limit for the singular initial law. The following works motivate the approach.

* [Hall–Vu, arXiv:2612.39626, Theorems 1.4 and 1.5](https://arxiv.org/pdf/2612.39626#page=4) give exterior information without regularity and transport under Lipschitz regularity. Our Cauchy transform has no such Lipschitz bound.
* [Chandler, *The additive Hall–Ho conjecture and deterministic limits for polynomial zeros*, Theorem 1 and §§2–4](https://hexagonmath.org/pdf/2612.02246v1) uses singularity to harmonic measure of every bounded plane domain. Our measure is harmonic measure from infinity. For instance a bounded annular truncation of the exterior gives a positive common submeasure.

Here a two-phase argument suffices for this singular measure. We adapt the split into two entire functions from Chandler's paper, applying it to the inverse heat integral. The proof uses neither a boundary area assumption nor a finite area formula. The [area speed calculation](AreaSpeed.md) uses the result to remove a regularity assumption and to isolate the phase in the integral for $a$.

## 1. A short route through the two theorems of Eremenko, Fuglede and Sodin

Use $\lambda_f=\Delta f/(2\pi)$. On a bounded disk $B$, suppose $U$ is finite and continuous, $U,u,v$ are subharmonic and
$$
        L=\max(u,v)=\max(u,U)=\max(v,U).
$$
The potential $U$ in the applications is a positive multiple of the exterior Green function of $M$, plus a harmonic term, up to rotation and translation of the plane. Define
$$
 D_u=\{u<U\}\cap B,\qquad D_v=\{v<U\}\cap B,\qquad
 \sigma=(\lambda_L-\lambda_u-\lambda_v)^+ .
$$
The phases are disjoint ordinary open sets. In particular $D_u$ is exactly the strict set $L>u$ in $B$ even though $L$ need not be continuous. The measure $\sigma$ vanishes in each phase by locality of the Riesz charge, since $L=v$ on $D_u$ and $L=u$ on $D_v$.

By [Eremenko–Fuglede–Sodin, Theorem 1, p. 192](https://www.math.purdue.edu/~eremenko/dvi/rieszcharge.pdf#page=2) we have $\sigma\le\lambda_U$. Indeed, if $S=\lambda_u+\lambda_v+\lambda_U$, the charge of the minimum of the three functions is $S-2\lambda_L$. The three pairwise minima have lattice infimum of their charges $S-\lambda_L-(\lambda_u\vee\lambda_v\vee\lambda_U)$. Thus $\lambda_L\le\lambda_u\vee\lambda_v\vee\lambda_U$.

To compare with harmonic measures use [Theorem 2 of the same paper](https://www.math.purdue.edu/~eremenko/dvi/rieszcharge.pdf#page=2) for $w=L-u$. Its zero set is the relatively closed $K=B\setminus D_u$. The base $E=b(K)$ is contained in $K$ and $K\setminus E$ is polar by [§1, p. 194](https://www.math.purdue.edu/~eremenko/dvi/rieszcharge.pdf#page=4). In particular $\sigma(K\setminus E)=0$ since the continuous-potential measure $\lambda_U$ does not charge polar sets.

Choose one ordinary pole per component of $D_u$. If a Borel subset of $E$ is null for those harmonic measures, it is null at every pole in $D_u$ by Harnack comparison. At such a pole the sweep onto $E$ relative to $B$ equals the sweep onto $K$, by polar invariance in §1. The latter is ordinary harmonic measure of the pole's component restricted to $B$, as follows from the Green function description in §1, (1.2), or the regular exhaustion of that ordinary open set. Theorem 2 needs only one pole in each fine connected component of $B\setminus E$. Each such component is finely open by local fine connectedness [§2, Lemma 2 proof, p. 196](https://www.math.purdue.edu/~eremenko/dvi/rieszcharge.pdf#page=6), hence is nonpolar and meets $D_u$. These ordinary poles therefore suffice, including in the presence of irregular boundary points. Applying Theorem 2 to $\lambda_L-\lambda_u$ gives the claimed absolute continuity for $\sigma$, as $\sigma\le|\lambda_L-\lambda_u|$. In case $D_u$ is empty one has $L=u$ on $B$, immediately giving $\sigma=0$.

The same argument with $v$ shows that $\sigma$ is absolutely continuous with respect to each of two countable positive weighted sums of harmonic measures of components of the respective disjoint open sets. We will also use the same sweep for a continuous subharmonic function $V\ge0$ on $B$ in place of $L-u$. It shows that its Riesz measure on $V=0$ is absolutely continuous with respect to a countable sum of harmonic measures from $\{V>0\}\cap B$.

## 2. The precise planar theorem and the equilibrium measure

[Bishop, *A characterization of Poissonian domains*, Theorem 1.7, p. 3](https://www.math.stonybrook.edu/~bishop/papers/Poissonian.pdf#page=3) directly treats disjoint plane domains. On any set where the two harmonic measures are mutually absolutely continuous, they have a common full-measure rectifiable subset where both are equivalent to length. To apply this to a measure simultaneously absolutely continuous with respect to two countable mixtures, use the sum of those mixtures as reference. At almost every point for the common measure, some component density of each mixture is positive. The countably many resulting pairs suffice. Restrict to the set where both individual densities are positive for each pair. This gives mutual absolute continuity on that set. There is no need to take products with another Euclidean factor.

Invert the exterior of $M$ about zero, a point of its interior. The bounded image domain $\Omega$ is regular and simply connected, with the image of infinity an interior pole for the image of $\lambda_G$. Its complement is a connected unbounded continuum in the plane in the sense of being closed, connected and unbounded, since $M$ is full and connected and zero has a disk in $M$. For each boundary point the distance function on the complement has range $[0,\infty)$, giving linear lower Hausdorff content inside every boundary-centered disk. This checks [Akman–Azzam–Mourgoglou Definition 1.5](https://arxiv.org/pdf/1605.07291#page=5). By their [Theorem II, p. 7](https://arxiv.org/pdf/1605.07291#page=7), almost every boundary point on a fixed Lipschitz graph for harmonic measure is an interior cone point. By [Graczyk–Świątek Theorem 4, p. 312](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2011.01.010.pdf#page=4) the exterior of $M$ has no John access arc at almost every harmonic landing point. A cone provides such an arc along its axis, and the inverse coordinate is locally bi-Lipschitz on the boundary. Thus the image harmonic measure vanishes on every fixed Lipschitz graph. The authors' [later treatment of accessibility](https://doi.org/10.1112/jlms.12646) gives a stronger obstruction to John access.

The entire argument requires only Lipschitz **graphs**. A rectifiable set in the plane is covered by countably many Lipschitz graphs up to a length-null remainder. The latter is harmless because the common measure is absolutely continuous with respect to length, independently of whether the original equilibrium measure charges any length-null set. Alternatively [Theorem III of Akman–Azzam–Mourgoglou](https://arxiv.org/pdf/1605.07291#page=7) applies on a positive finite-length portion where harmonic measure is absolutely continuous with respect to length. Thus $\sigma=0$ on $B$.

A countable disk cover now gives $\lambda_L\le\lambda_u+\lambda_v$ on the plane in the application below. Translation or rotation of the domain and adding a harmonic function to $G$ do not affect the argument.

## 3. Direct proof of the heat law by splitting the inverse Gaussian

Fix $t>0$ and monic polynomials $P$ of degrees $d\le D$ with $d/D\to1$, all roots in a common disk $|z|\le R$. Assume $D^{-1}\log|P|\to G$ in $L^1_{\rm loc}$. Put
$$
 Q=\exp(-t\partial_z^2/(2D))P,\qquad
 W_t(w)=\inf_\gamma\sup_{z\in\gamma}
     \left(G(z)+\frac{\Re((z-w)^2)}{2t}\right).
$$
Paths run from negative to positive imaginary infinity with two vertical tails. Smooth or polygonal paths with finitely many pieces suffice. We show
$$
                         D^{-1}\log|Q|\ \longrightarrow\ W_t
                      \quad\text{in } L^1_{\rm loc}.              \tag{3a}
$$

### 3.1. Compactness and the contour upper bound

The zeros of $Q$ are in $|z|\le R+2\sqrt t$. For a submultiset $S$ of the roots let $F_S$ be the heat transform of its product using the same denominator $D$. For $T=S\setminus\{a\}$, counting multiplicities, commutation with $z$ gives
$$
 F_S=(z-a)F_T-\frac{t}{D}\sum_{b\in T} F_{T\setminus\{b\}}.
$$
Induction outside that disk gives $|F_S|>\sqrt t\,|F_T|$ for every such deletion. This is the elementary localization argument of [Chandler §4](https://hexagonmath.org/pdf/2612.02246v1#page=7). Any subsequence therefore has a further subsequence with a noncollapsed $L^1_{\rm loc}$ logarithmic limit $V$ represented by a subharmonic function. We repeatedly use the compact upper bound for such limits, $\limsup D^{-1}\log|Q(z_D)|\le V(z)$ if $z_D\to z$, by disk means.

For any fixed $w$, Gaussian moments and contour deformation give
$$
 Q(w)=\sqrt{\frac D{2\pi t}}\int_\gamma
                       P(z)e^{D(z-w)^2/(2t)}\,\frac{dz}{i}.
$$
Cut the tails at a height where $\log(1+R+|z|)$ plus the quadratic phase for every nearby target is at most $-1-(\Im z)^2/(8t)$. The finite remaining arc is controlled uniformly by the compact upper bound and continuity. Each admissible contour has nonnegative height by crossing the horizontal through $w$. Disk means in the target give $V(w)\le W_t(w)$.

### 3.2. Split the inverse integral

Fix $w$ and write $s=z-w$. Invert heat on the horizontal line through $w$ and split at $w$,
$$
 A_{\pm,D}(s)=\sqrt{\frac D{2\pi t}}
     \int_{\pm x\ge0} Q(w+x)\exp\!\left[\frac D t
                  \left(sx-\frac{x^2}{2}\right)\right]\,dx.
$$
These are entire functions of $s$, and
$$
            A_{+,D}(s)+A_{-,D}(s)=P(w+s)e^{Ds^2/(2t)}.            \tag{3b}
$$
The inverse Gaussian formula is immediate first for real $s$ and then for complex $s$ by analyticity. The log profiles of the two parts are locally bounded above, using $D^{-1}\log|Q(w+x)|\le\log(1+|w|+R+2\sqrt t+|x|)$. For each sign the bound is uniform on the **whole** half-plane $\pm\Re s\le0$. Extract further subsequences with subharmonic log limits $u_\pm$ or collapse. Neither can collapse. Indeed if one did, convergence almost everywhere along a subsequence in (3b) would force the other log limit to equal
$$
                       U(s)=G(w+s)+\Re(s^2)/(2t)
$$
almost everywhere. The other limit is bounded above on a half-plane, which is impossible because $U$ grows quadratically on both real rays and is continuous.

The three triangle inequalities in (3b) give $\max(u_+,u_-)=\max(u_+,U)=\max(u_-,U)$ almost everywhere, hence everywhere by subharmonic representatives. By Sections 1–2, applied in translated coordinates with the indicated harmonic term, the minimum $u_++u_--\max(u_+,u_-)$ has nonnegative Riesz charge. Its subharmonic representative is bounded above globally by the two half-plane bounds. It must be a finite constant $C_w$. The minimum equals $C_w$ **pointwise**. First both limits are at least $C_w$ everywhere by upper semicontinuity. At each point each limit is finite and converges in mean absolute deviation to its value on shrinking disks, by upper semicontinuity and convergence of the disk means. The minimum shares this property, proving the pointwise assertion.

There is a stronger bound on the far half-planes. For any real $b>V(w)$ choose $b'<b$ with $V(w)<b'$. For some $\delta>0$, the compact upper bound gives $D^{-1}\log|Q(w+x)|\le b'$ uniformly on $|x|\le\delta$ for large $D$. For all $|x|\ge\delta$ and some large $L$ one has
$$
 \log(1+|w|+R+2\sqrt t+|x|)-L|x|/t-x^2/(2t)
                          \le b'-x^2/(4t).
$$
Bounding the two pieces gives $u_\pm(s)\le b'$ on $\pm\Re s<-L$ by disk means. This proves $C_w\le V(w)$, excluding $V(w)=-\infty$. Crucially, the estimate is uniform over imaginary ordinates.

### 3.3. The separating path

Take $R_0>L$ and a tall rectangle $[-R_0,R_0]\times[-Y,Y]$ in the $s$ plane. The two closed sets in that rectangle
$$
 E_-=\{u_-\ge b\}\cup\{\Re s=-R_0\},\qquad
 E_+=\{u_+\ge b\}\cup\{\Re s= R_0\}
$$
are disjoint, by the minimum identity and the far half-plane bounds. Choose a rectangular grid fine enough that each cell has diameter smaller than their distance. Color a closed cell black if it intersects $E_-$ and white otherwise. Every left-edge cell is black, every right-edge cell white. Take the graph of common edges of differently colored cells. Every interior vertex has even degree by parity of changes around it. There are no endpoints on the two vertical sides. The top and bottom sides each have an odd number of endpoints because the colors change from black to white. A component therefore joins top to bottom. Its edges avoid both obstacles since each lies in a white cell missing $E_-$ and in a black cell missing $E_+$.

Along that polygonal crossing both profiles are below $b$, so $U<b$. With $Y$ sufficiently large the same inequality holds throughout $|\Re s|\le R_0$, $|\Im s|\ge Y$, directly by growth of $G$. Connect the endpoints to the imaginary axis and extend vertically. Consequently $W_t(w)\le b$. Let $b\downarrow V(w)$ to prove (3a) for this subsequence. The additional subsequence for the split could depend on the target $w$ because it gives a pointwise inequality for the already fixed $V$. Rotation covers nonzero complex times. At zero time the claim is the assumed input convergence.



## 4. Why the derivative has the same initial law

We check the initial laws for both polynomials in §3. These use only boundedness, the exterior uniformization and ordinary integer polynomials.

**The derivative $P_m'$ is square-free over $\mathbb Q$ for every $m$.** Its exact expansion is
$$
            P_m'=1+\sum_{j=1}^m 2^j
                       \prod_{i=m-j}^{m-1}P_i .
$$
The $j$th product is monic of degree $d_j=2^m-2^{m-j}$, with $d_0=0$. For a nonzero rational polynomial $F(X)=\sum a_k X^k$ and $u\in\mathbb R$, let $l_F(u),r_F(u)$ be the least and greatest exponents attaining the minimum of $v_2(a_k)-uk$, excluding zero coefficients. Both extreme indices add under multiplication. Indeed at either extreme sum of minimizing indices the contributing minimal-weight product is unique. All other summands there have strictly greater valuation. Outside the interval of the extreme sums every product has strictly greater weight.

For $P_m'$ the unique minimizing exponent for $u\le0$ is zero. For $u>0$ the candidates are exactly the leading terms of the displayed products and the constant, with weights $j-u d_j$ for $0\le j\le m$. At each $d_j$ the valuation is exactly $j$, since larger-index products have coefficients divisible by $2^{j+1}$, and smaller ones have lower degree. The successive differences of the candidate weights are $1-u2^{m-j}$, strictly increasing in $j$. Hence a positive width $r-l$ occurs only at $u=1/k$ with $k=2^{m-j}$ and there it is exactly $k$.

If $F^2$ divides $P_m'$ for a nonconstant rational polynomial $F$, then $F(0)\ne0$. The minimizing exponent of $F$ changes from zero at large negative $u$ to $\deg F$ at large positive $u$, with some positive width at a transition. By additivity this must be at $u=1/k$ as above. Equality of two weights there forces their exponent difference to be a multiple of $k$, because $v_2$ of rational numbers is integral. The width of $F^2$ would then be at least $2k$, impossible. This proves square-freeness. The same proof works for $P_{m+1}=P_m^q+X$ at a fixed prime degree $q$ using $v_q$ and products of $P_i^{q-1}$.

For $P_m$ itself square-freeness follows from $P_m'\equiv1$ modulo 2 and monicity. Now use either $F=P_m$ or $P_m'$, with degree $d\to\infty$ and leading coefficient $L\in\{1,2^m\}$. Both root sets stay in one disk by the orbit bound and Gauss–Lucas. Every subsequential weak limit $\sigma$ of their empirical probabilities is supported on $M$. For $P_m'$ this follows because on the exterior
$$
                 \frac{P_m'}{2^m P_m}\longrightarrow
                           \frac{\Phi'}{\Phi}
$$
locally uniformly by differentiating the locally uniformly convergent harmonic logs. The limit is nowhere zero there. Since the discriminant is a nonzero integer,
$$
      \sum_{i\ne j}\log|z_i-z_j|
               \ge -(2d-2)\log L=o(d^2)
$$
in the sense that the displayed lower bound divided by $d^2$ tends to zero. Truncating the kernel from below at $-N$, taking the subsequential limit, then letting $N$ increase, gives
$$
                  \iint\log|z-w|\,d\sigma(z)d\sigma(w)\ge0.
$$
The capacity of $M$ is one by the exterior normalization, so uniqueness of its equilibrium probability gives $\sigma=\lambda_G$. The integrability of the local log singularity, uniform under bounded translations, gives the log limits in local $L^1$. Applying §3 to $P_m$ and $P_m'/D$ proves the unshifted limit (1) and the same limit for the normalized derivatives after evolution, since $H_{D,t}$ commutes with the derivative.

The barrier (2) is continuous in $w$ by uniform continuity of $G$. It is also continuous in $t\ne0$ by rescaling the paths by $\sqrt b$ before rotation. The change in $G(w+\sqrt b e^{i\alpha}v)$ is uniformly small for nearby parameters on bounded $v$, and near infinity by $G(z)-\log|z|\to0$.

The shifted inputs have uniformly bounded roots by escape, even for varying heights tending to $h$. The root bound in §3.1 gives compactness of their evolved laws. Let $V$ be a subsequential log limit of $Q_{m,t,h}$. Its derivative is unchanged, so Cauchy's estimate on shrinking disks gives $V\ge W_t$ and excludes collapse. By the triangle inequality $V\le\max(h,W_t)$, and subtracting the polynomials gives $h\le\max(V,W_t)$. Thus $V=\max(h,W_t)$, including at all ties. This proves (1).


## 5. Plateau and the physical area

Every path crosses the horizontal line in its rotated coordinates, so
$$
 W_t(w)\ge\inf_{x\in\mathbb R}
        \{G(w+e^{i\alpha}x)+x^2/(2b)\}\ge0 .
$$
Consequently $Z_t=\{W_t=0\}\subseteq M$. If $0<b_1<b_2$, the barrier at $b_1$ is at most $b_2/b_1$ times the barrier at $b_2$ by $G\ge0$. These plateaus are nested on each ray of complex times. For $b$ sufficiently large they are empty uniformly in the ray. Indeed for $w\in M$ each path crosses $\Im v=8$, where $G(w+e^{i\alpha}v)\ge\log4$ by the potential representation with support inside $|z|\le2$, and the quadratic term is at least $-32/b$.

The upper bound from the vertical path and the lower bound from the horizontal crossing also squeeze $W_t$ to $G$ locally uniformly as $t\to0$. In particular $W$ is jointly continuous.

For real $h$ put
$$
         J_t(h)=\lim_m D^{-1}\sum_{Q_{m,t,h}(z)=0}|z|^2 .
$$
The roots for fixed $t,h$ are uniformly bounded by the finite-degree heat root bound at [Chandler, §4, p. 7](https://hexagonmath.org/pdf/2612.02246v1#page=7), applied to $P_m-e^{hD+i\theta_m}$, whose roots lie in a common disk by escape. Hence this limit follows from (1). For $h_1<h_2$ the difference of the limiting potentials is compactly supported by the horizontal lower bound. Integration by parts against $|w|^2$ gives
$$
 \begin{aligned}
 J_t(h_2)-J_t(h_1)
 &=2\int_{\mathbb C}\big(\max(h_2,W_t)-\max(h_1,W_t)\big)dm\\
 &=2\int_{h_1}^{h_2} m\{W_t\le x\}\,dx .
 \end{aligned}
$$
In particular
$$
                 J_t'(0+)=2m(Z_t),\qquad J_0'(0+)=2a.            \tag{4}
$$
The plateau refers to the flat part of the logarithmic potential in $w$. The right derivative in the height variable gives its area.



## 6. Maximization on the complex time circle

Here there is an exact ordinary real Legendre transform. For $b>0$ put
$$
 p_b(z)=\frac{|z|^2}{2}-bG(z),\qquad
 p_b^*(w)=\sup_z\big(\Re(z\bar w)-p_b(z)\big).
$$
Then
$$
 \boxed{\displaystyle
 \max_{|t|=b} W_t(w)=A_b(w)
    :=\sup_{z\in\mathbb C}\left(G(z)-\frac{|z-w|^2}{2b}\right)
    =\frac{p_b^*(w)-|w|^2/2}{b}.}                                  \tag{5}
$$
The vertical line in (2) gives the upper bound for every $t$. The supremum is attained by quadratic decay. For the lower bound let $L$ be the maximum on the left. For fixed $w,b$,
$$
   \max_{|t|=b}\left(
       |H_{D,t}P_m(w)|+|(H_{D,t}P_m)'(w)|\right)
                        \le \exp\big(D(L+o(1))\big).
$$
Indeed if it failed one could take a sequence of offending times converging to some $t$ on the circle. Use a contour within arbitrary positive slack of (2) at that limiting time. The upper bound of §3.1 applies to the same contour for nearby times after rotating back to the original coordinates. The Gaussian tails still have uniform quadratic decay. This gives the bound for the first polynomial, locally uniformly in the target. Apply Cauchy's derivative estimate on a sufficiently small fixed target disk for the other term.

Write $P_m(w+x)=\sum_{k=0}^D c_k x^k$. Use Cauchy in complex time on the first heat polynomial for $k=2j$ and on its spatial derivative for $k=2j+1$. In either case
$$
              |c_k|\frac{k!}{j!}\left(\frac b{2D}\right)^j
                            \le \exp\big(D(L+o(1))\big).
$$
The maximum of $r^k\exp(-Dr^2/(2b))$ over $r\ge0$ is $(bk/(eD))^{k/2}$, interpreted as 1 for $k=0$. Dividing this by the displayed factorial factor costs at most a fixed polynomial in $D$ by Stirling, uniformly for all $k\le D$, including the odd indices. Summing the $D+1$ bounds and taking the log limit gives $G(z)-|z-w|^2/(2b)\le L$ almost everywhere, hence everywhere by continuity. This proves (5).

The common plateau $K_b=\bigcap_{|t|=b} Z_t$ and its last time for $w\in M$ are therefore
$$
 \begin{aligned}
 K_b&=\mathbb C\setminus\bigcup_{z\notin M}
                           D(z,\sqrt{2bG(z)}),\\
 B_*(w)&=\inf_{z\notin M}\frac{|z-w|^2}{2G(z)},\qquad
            w\in K_b\iff B_*(w)\ge b .
 \end{aligned}                                                       \tag{6}
$$
The disks are open. For the height-$h$ common plateau with $h\ge0$, replace $G$ in the disk formula by $G-h$ and restrict the centers to $G>h$. The inequalities are exact, including ties. The last section concerns $h=0$.

## 7. No first-order loss of the common plateau

For the actual Mandelbrot set,
$$
                 m(M\setminus K_b)=o(b)\qquad (b\downarrow0).         \tag{7}
$$
Consequently $J_t'(0+)=2a+o(|t|)$ uniformly in the direction of time. This uses the singular boundary geometry. A disk as initial compact would have linear loss.

To prove it, put $\mu=\lambda_G$. At $w\in M\setminus K_b$ choose $z$ with $G(z)>r^2/(2b)$ where $r=|z-w|>0$. By the submean inequality, $G(z)$ is at most four times the average of $G$ over $D(w,2r)$, since $G\ge0$. Write $Q=\sup_{0<s\le 2r}\mu(D(w,s))/s^2$. The circle mean at $w$ of radius $\rho\le2r$ is at most $Q\rho^2/2$ by Jensen and $G(w)=0$. Thus $G(z)\le4Qr^2$ and for some $0<s\le2r$,
$$
                   s^2<8b\,\mu(D(w,s))\le 8b .
$$
Take pairwise disjoint balls from these witnesses whose fivefold enlargements cover the loss set. This already gives $O(b)$.

By [Graczyk–Świątek, p. 312](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2011.01.010.pdf#page=4), $M$ has planar density zero at $\mu$-almost every point. For any $\epsilon>0$ take a compact set of $\mu$-mass at least $1-\epsilon$ with this density limit uniform, by Egorov and inner regularity. For all small $b$, the intersection of $M$ with the fivefold enlargement of a witness meeting this set has area in $m$ at most $36\epsilon s^2$, by containment in a sixfold ball centered there. The other witnesses together have $\sum s^2\le 8b\epsilon$. This proves (7).

For every fixed time ray the area of the zero plateau decreases from $a$ to zero, and (7) shows that there is no mass at zero in the resulting distribution of last times. Its total mass is $a$. Computing the distribution still requires more than the first-order law.
