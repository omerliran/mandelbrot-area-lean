# A nearby center of comparable period at a thick return

For the quadratic family $f_c(z)=z^2+c$, consider a return of period $D$ with a controlled hybrid conjugacy. We give a condition on the earlier visits of the critical point which, together with a bounded number of prescribed renormalizations after the return, produces a nearby hyperbolic component of period between $D$ and a fixed multiple of $D$. The component contains a disk about its center of radius comparable to the distance from that center to the initial parameter. The earlier renormalization periods can be arbitrarily large.

This is an informal proof. The orbit derivative estimate used in §4 is available in Lean. The transversality and continuation arguments below have not been formalized.

## 1. Statement and inputs

Let $M$ be the Mandelbrot set. Write $z_j(c)=f_c^j(0)$ and $y_j=|z_j|$. At $u\in M$ write $E_r(u)=\{G_u<r\}$ for the disk of dynamical Green height $r>0$. A center is a parameter with periodic critical point. A center $b$ has least positive critical period $p_b$. Let $\mathcal C_b$ be its hyperbolic component and $s_b$ the conformal radius of $\mathcal C_b$ at $b$.

Fix $\kappa\ge1$, $A,C>0$ and a finite family $\mathcal A$ of satellite copies attached to the main cardioid. A letter specifies one of these copies and the associated maximal renormalization. Successive letters are read by straightening the preceding return. We use the central phase, containing 0, at every level. A simple return has a connected quadratic-like restriction whose little filled sets are disjoint or have only the prescribed contacts at their $\beta$-points.

**Theorem.** There exist $D_0,J,M_0$ depending only on $\kappa,A,C,\mathcal A$ with the following property. Let $a$ be a center with a simple return of period $D>D_0$. Assume the following.

1. There is a $\kappa$-quasiconformal hybrid conjugacy $h$ from $E_1(u)$ onto a physical target, taking 0 to 0 and $K(f_u)$ to the marked little filled set $K_{\rm phys}$, with
   $$
             f_a^D\circ h=h\circ f_u \quad\text{on }E_{1/2}(u).
   $$
   The return is the actual restriction of the polynomial iterate to the image of the smaller disk. Set $\Delta=\operatorname{diam}K_{\rm phys}$.
2. The critical orbit at $a$ satisfies
   $$
        \frac{D}{j}\le C\left(1+\frac{|z_j(a)|}{\Delta}\right)^A
                       \qquad(1\le j<D).                       \tag{1}
   $$
3. The model $u$ admits at least $J$ successive letters from $\mathcal A$.

Then some center $b$ satisfies
$$
 \boxed{\quad D\le p_b\le M_0 D<p_a,\qquad
        0<|a-b|\le M_0 s_b .\quad}                             \tag{2}
$$
In fact $\mathcal C_b$ contains the disk centered at $b$ of radius $|a-b|/M_0$. The conclusion makes no assertion about the address of $\mathcal C_b$. There is no condition on the continuation after the specified letters.

We argue by contradiction along sequences on which $D$ and the number of available letters tend to infinity. It suffices to bound $p_b/D$ and $|a-b|/r_b$ on a subsequence, where $r_b$ is the radius of a disk centered at $b$ contained in $\mathcal C_b$. Indeed a failure of uniform bounds would give counterexamples with both thresholds and the proposed common bound tending to infinity. Constants in this subsequence argument can depend on the limiting data. We write $\lesssim$ for an inequality up to such a constant and $\asymp$ for two such inequalities. To ensure $M_0D<p_a$, one may increase $J$ after obtaining the bound. The model critical point is periodic by conjugacy, since $a$ is a center. If its least model period is $d$ then $p_a=Dd$. The local degree at 0 of $f_a^{Dd}$ is both 2 by the conjugacy and $2^{Dd/p_a}$ by the critical visits. The same argument at each further return gives $d\ge2^J$.

### Renormalization facts used

Here a quadratic-like map is a proper holomorphic map of degree two between topological disks $U\Subset V$. Its filled set consists of the points remaining in $U$ forever. A hybrid conjugacy is quasiconformal near this set with zero Beltrami coefficient almost everywhere on it. We work with its germ near its connected filled set, up to linear rescaling fixing 0. We use the following results.

* [Dudko and Lyubich, Theorem A and §§2.2.3–2.2.5](https://arxiv.org/pdf/2309.02107v3#page=3) give the bounded-type a priori bounds and the convention on little filled sets. For the copy correspondence, simple return branches and their fixed finite compositions see [Lyubich, §§5.1–5.3](https://arxiv.org/pdf/math/9903201#page=44). We only use satellite branches off the deleted root. One more proper letter removes that root.
* A bounded-type infinite word has a unique quadratic parameter. This follows from the a priori bounds and [Lyubich, §5.7, Theorem 5.9](https://arxiv.org/pdf/math/9903201#page=50). In particular the nested closed copies shrink to that point, by compactness. We use the periodically repelling property and the fact that the critical point is in the Julia set for these infinitely renormalizable quadratics. See [McMullen, Chapter 8](https://people.math.harvard.edu/~ctm/papers/home/text/papers/real/real.pdf#page=123) and [Dudko and Lyubich, §2.2.1](https://arxiv.org/pdf/2309.02107v3#page=9). The filled sets have empty interior. The straightened parameter is approached by the centers of its nested copies with periods tending to infinity, hence belongs to $\partial M$. An interior disk could lie in only one component and contain at most one center. By [Lyubich, §10.2 after Theorem 10.5](https://arxiv.org/pdf/math/9903201#page=90), the corresponding Julia set supports no invariant line field. This property transfers by hybrid conjugacy.
* For the local analytic geometry we use [Lyubich, Lemma 4.6, Theorem 4.11 and §§4.8–4.10](https://arxiv.org/pdf/math/9903201#page=29). In holomorphic coordinates on a fixed smaller domain a hybrid class is a complex analytic hypersurface. Its tangent space consists of infinitesimal hybrid conjugacies. Nearby plaques vary continuously with the straightening label in a local product box. One can use common smaller Banach slices there, with tangent convergence by Cauchy's estimate. We use [Lemma 5.3](https://arxiv.org/pdf/math/9903201#page=47) that a finite renormalization has nonzero transverse differential on its strip. Below we specify the tangent and scaling conventions explicitly.

We use compact convergence on neighborhoods of filled sets. A Banach slice for variations can be taken to consist of bounded holomorphic functions on a fixed such neighborhood with the supremum norm. Restricting to a relatively compact smaller neighborhood makes bounded families precompact. When finitely many iterates occur on a compact invariant set, we always choose the input neighborhood small enough that all the finitely many intermediate images stay in the specified larger domain. This convention concerns fixed compositions. The diverging physical iterate lengths will be treated by inverse branches.

### Outline

We first restart at a fixed deeper return with a target avoiding all preceding critical values. The new dynamical scale is itself a moving critical mark. The main estimate, (14) below, compares the full derivative of the normalized return and the motions of all preceding marks with one transverse derivative. If that estimate failed, finite evaluation functionals approximating a transverse covector would give rational quadratic differentials whose pushforward changes by arbitrarily little in area norm. The history bound controls their high Taylor coefficients in the central region. A contour integral detects a nonzero limiting differential there. Equality in the triangle inequality for pushforward then forces a holomorphic pullback identity incompatible with the critical point. Finally we continue the transverse coordinate far enough to reach a fixed nearby center plaque.

## 2. Compactness and separation from the old phases

Use a contrary sequence as above. We often suppress its index. Let
$$
                 P(w)=f_a^D(\Delta w)/\Delta .
$$
After passing to a subsequence there is a limiting even quadratic-like return $P_*$ with an infinite bounded itinerary. We give the compactness and separation details since the earlier periods are unrestricted.

Pass to a limit of the model parameters and stabilize every fixed number of future letters by diagonal extraction. The limit belongs to all the corresponding closed copies. The preceding inputs show it is a bounded-type Feigenbaum parameter. In the dynamical plane the Green functions vary continuously. On compact subsets of the limiting unit Green disk the embeddings $h/\Delta$ have a subsequence converging to a quasiconformal embedding, with convergence of inverses on compact subsets of the image. To see the normalization, take Riemann maps of the disk to $E_1(u)$ and $h(E_1(u))/\Delta$ sending zero to zero, with derivatives real and positive. In these coordinates $h/\Delta$ becomes a $\kappa$-quasiconformal disk self-map fixing 0. Such maps and their inverses are compact in the topology of local uniform convergence. The source charts converge after extraction by kernel convergence of the Green disks. The model filled sets lie on a common compact part of the disk in these coordinates. Indeed any limit of points in these sets has limiting Green function zero, and the inverse charts converge on compacta. Their diameters in disk coordinates are bounded below by Koebe and the fact that each model filled set has capacity one. The same two statements hold for their images under the disk self-maps, by compactness. The target chart takes those images to sets of diameter one. Koebe now bounds its derivative at 0 above and below. This proves the claimed compactness with the prescribed scale.

Use, for example, the smaller pair of model heights $1/4,1/2$ to leave margins. The holomorphic maps $P$ converge on compacta of the limiting source by the conjugacy. The limit is conjugate there to the model restriction and hence is proper of degree two. The marked restrictions of any fixed finite depth transfer through that limiting conjugacy. Indeed successive inverse images of a quadratic-like target decrease to its filled set after taking closures, so one can first trim the domains to keep all intermediate inputs in the conjugacy neighborhood. This step uses topological conjugacy. In addition the limit embedding $\chi$ is hybrid. Indeed the conjugacy equation on a neighborhood makes its Beltrami coefficient invariant a.e. on the model filled set. The critical point and the exceptional sets for differentiation and their inverse images are null. Since the model has empty filled interior and no invariant line field by §1, that coefficient vanishes a.e. on the filled set. This verifies the limiting hybrid property directly. Each finite simple return and its contacts are preserved in both directions. In particular the limit has the prescribed renormalization orders. Its straightening is itself a bounded-type Feigenbaum quadratic, as is the straightening of each of its fixed further returns. Evenness on a neighborhood of zero follows by passage to the limit. Where a symmetric domain is needed below, the deck involution of an even degree-two return is $w\mapsto-w$ near zero, hence throughout its connected source by analytic continuation. Its filled set is symmetric.

For clarity, the central little sets of the limiting model shrink to 0. Here is a direct consequence of the a priori bounds. On the polynomial side every representative of a return germ agrees on its source with the entire polynomial iterate, by the identity theorem. For a sequence of those representatives with modulus bounded below, take source and target disk charts $\phi,\psi$ centered at 0 and the critical value, with return $\psi(z^2)$ on $\phi(z)$. The image of the source in the target disk coordinate stays in a compact subdisk by the annulus bound, since it contains 0. This is the usual Grötzsch ring estimate. If $r$ is the maximum modulus of the source coordinates of the little filled set, then $r$ is bounded away from 1 by the square relation. The diameter $\delta$ of the little filled set satisfies
$$
        \delta\asymp |\phi'(0)|r\asymp|\psi'(0)|r^2
$$
by surjectivity on the filled set and Koebe. Thus on a disk of radius $c_1\delta$ at 0 the image under the return stays within $C_1\delta$ of its critical value, with fixed positive constants. All the little sets are contained in the model filled set. A subsequence with $\delta$ bounded below would give a fixed disk at zero with bounded images at arbitrarily large times. The escape test would put that disk in the filled set, contrary to 0 being a Julia point. Shrinking transfers to $P_*$ and to its fixed further returns.

For $1\le j<D$ let $\psi_j$ be the inverse of the last $D-j$ iterates in the $\Delta$ coordinate over the physical target of $P$, through $z_j(a)/\Delta$. These branches exist on the entire target. Indeed each partial image of the source maps properly to the target, since the preimage of a compact set is the corresponding partial image of a compact preimage under the full return. The degrees multiply to two and the first critical step already gives degree at least two. Every remaining map on that image is therefore univalent. Its source omits 0. The point $\psi_j(0)$ is critical for the full iterate, and is different from zero. It is outside the central source and hence has modulus bounded below.

On a compact part of the target containing 0 and any of the compact sets of target values under consideration, Koebe distortion and omission of 0 give
$$
 |\psi_j(v)-\psi_j(0)|\lesssim|\psi_j'(0)|,\qquad
             |\psi_j(v)|\gtrsim|\psi_j'(0)|.
$$
All constants are uniform in $j$ by using a fixed compact chain in the limiting target. Thus on a fixed neighborhood of the limiting filled set, for all late members,
$$
      |f_a^j(\Delta w)/\Delta|=|\psi_j(P(w))|\ge 4d_0
                      \qquad (1\le j<D)                         \tag{3}
$$
with some $d_0>0$. The branch identity follows first near zero and then throughout the connected smaller source.

We also record a separation fact used twice. For a fixed return order $p$ of a limiting germ $P_*$, let $K_p$ denote its central little filled set. If $q$ is a sufficiently deep further order divisible by $p$, then
$$
 \begin{aligned}
  P_*^r(K_q)&\subset K_p &&(p\mid r),\\
  P_*^r(K_q)&\cap K_p=\varnothing &&(p\nmid r),\qquad 0\le r<q .
 \end{aligned}                                                    \tag{4}
$$
Indeed the other phases of $K_p$ meet it only at a finite collection of periodic contacts. Choose $K_q$ small enough to miss the entire finite cycles of those contacts. If one of the displayed translates contained a contact, applying $P_*^{q-r}$ would contradict this choice. The same choice can be made for several fixed earlier returns at once.

## 3. A target avoiding earlier marks

Choose a fixed relative return order $p_0>1$ of $P_*$ with $K_{p_0}\subset\{|w|<d_0/8\}$. Here and below a relative order inside a map is the product of the finitely many relative periods used. At a running physical parameter $c$ write
$$
 n=Dp_0,\quad t=z_D(c),\quad
 H(w)=H_c(w)=f_c^n(tw)/t,\quad u_j=z_j(c)/t,\quad
 A_j=(f_c^{j-1})'(c),\quad a_j=|A_j|\quad(j\ge1).                 \tag{5}
$$
In each physical parameter family $D$ and $n$ are fixed and $t$ varies. At the starting points $c=a$, $t/\Delta=P(0)$ tends to $P_*(0)\ne0$. Thus the new limiting germ $H_*$ is the $p_0$ return of $P_*$ conjugated by this limiting similarity.

There is a fixed bounded Jordan target $V$ for a proper representative of $H_*$ whose closure avoids all the earlier $u_j$, $1\le j<n$, at the starting points with uniform positive clearance. In the old units, earlier times not divisible by $D$ are excluded by (3), applied to the finitely many lap inputs $P^r(0)$ for $0\le r<p_0$. Earlier multiples of $D$ converge to $P_*^r(0)$ for $0<r<p_0$. They are outside $K_{p_0}$ by (4), since 0 belongs to every deeper central set. Trim a representative of the limiting return into this neighborhood, allowing a small margin for the change of scale. To get analytic boundaries, start with a proper pair $U'\Subset V'$ and choose an analytic Jordan disk $W$ containing $\overline{U'}$ compactly inside $V'$. Successive inverse images of $W$ give nested proper pairs with analytic boundaries shrinking to the filled set. The critical value is in every target. Denote the limiting source by $U_*$.

Keep fixed connected open neighborhoods
$$
          K(H_*)\subset U_0\Subset U_+\Subset U_*,\qquad
                    H_*(\overline{U_+})\Subset V.
$$
Allow another small margin around $\overline{U_+}$ inside the source. At the starting points $H\to H_*$ there by convergence of the fixed compositions. During continuation we will keep $u_j$ a fixed positive distance from $\overline V$ for $1\le j<n$, and keep $H$ close to $H_*$ on $\overline{U_+}$.

In these new units let $\psi_j$ denote the inverse of the last $n-j$ physical iterates on $V$ through $\psi_j(H(0))=u_j$, with $\psi_n$ the identity. For $j<n$ the critical values of those iterates are among the excluded marks. Hence the branches exist by simple connectivity and omit zero. Put
$$
       X_j(w)=f_c^j(tw)/t,\qquad
       \varphi(v)=\frac{\psi_1(v)-c/t}{t}.
$$
By continuation from zero we have on $U_+$
$$
 X_j(w)=\psi_j(H(w))\ (1\le j\le n),\qquad
 \varphi(H(w))=w^2,\qquad
 \varphi'(H(0))=\frac{2}{H''(0)},\quad H''(0)/2=t A_n .          \tag{6}
$$
In particular $\varphi$ is univalent on $V$. On the fixed compact sets, with constants independent of $j,n$, Koebe and omission give
$$
 \begin{aligned}
 |t|a_n&\asymp1,\qquad |u_j|\gtrsim1,\qquad
                    |t|^2a_j/y_j\lesssim1 &&(1\le j<n),\\
 |X_j(w)|&\asymp |u_j| &&(1\le j<n),\\
 |\psi_j'(H(w))|&\asymp a_j/a_n &&(1\le j\le n).
 \end{aligned}                                                     \tag{7}
$$
For the third estimate in the first line use $|\psi'_j(H(0))|=a_j/a_n$ on a fixed disk about $H(0)$ and the omitted value 0. For comparability of the moduli, bound $|\psi'_j/\psi_j|$ on a compact chain by the same omission argument.

We use a running hypothesis
$$
               n/j\le C_2(1+|u_j|)^{A_2}
                  \qquad(1\le j<n).                              \tag{8}
$$
Initially it holds with exponent $A$ and some fixed constant by (1), $|t|\asymp\Delta$ and $n/D=p_0$. For $j\ge D$ use $n/j\le p_0$. Choose $A_2=2A$ and $C_2$ sufficiently large to leave strict slack. We will prove the differential estimate on a fixed small neighborhood of the limiting data, assuming the indicated avoidance and (8). No membership of the running parameter in $M$ will be assumed.

## 4. Derivative sums from the history bound

For a sufficiently large fixed integer $m_0$ we claim that
$$
       \sum_{j=1}^{n-1}\frac1{a_jy_j}
               \left(\frac{|t|}{y_j}\right)^{m_0}\le C_3 .          \tag{9}
$$
We prove this also at running parameters which may have attracting cycles.

### A finite multiplier bound

Choose a fixed $L\ge2$ with $|H_*^L(0)|$ sufficiently small, using the shrinking central sets. For $H$ sufficiently near $H_*$ the first $L$ laps are defined in the fixed neighborhoods. Then $y_{nL}/|t|$ is small, whereas
$$
             y_{nL-l}/|t|\ge c_2>0\qquad(1\le l<n)
$$
by (7) at the last lap. The lower constant can be fixed before $L$ since the limiting orbit lies in the compact filled set. We may therefore make all the ratios $y_{nL}/y_{nL-l}$ smaller than a prescribed absolute constant.

Every fixed point of $f_c^j$ for $1\le j<n$ has multiplier of modulus at least $\exp(-C_4 j/n)$. It suffices to prove this for an attracting cycle of least period $l<n$. We include the argument. The immediate basin components of the cycle are simply connected. A Jordan curve in one surrounds only points converging to the same attracting point under the return, by uniform convergence on the curve and the maximum principle. The maps between successive components are proper and onto. Indeed preimage limits over a compact subset of the next component are in the basin, hence limits of points in the given component still belong to it. If there were no critical point in the cycle of components the return would be a disk automorphism with an attracting interior fixed point. Thus 0 belongs to one component. Its map has degree two and all the others are isomorphisms.

Take a Riemann map $\phi_0$ from the unit disk to the component containing 0 with the cycle point at coordinate zero. Its first return in these coordinates is a degree-two Blaschke product
$$
    B(w)=e^{i\gamma} w\frac{w-\xi}{1-\bar \xi w}.
$$
Write $\zeta=\phi_0^{-1}(0)$, $r_0=|\zeta|$ and $\lambda=B'(0)$. Differentiation gives
$$
       |\lambda|=|\xi|=\frac{2r_0}{1+r_0^2},
                \qquad |B(\zeta)|=r_0^2 .
$$
Here $r_0=0$ is excluded by $z_l\ne0$. For $0<j<l$ choose the phase chart $\phi_j$ by $f_c^{l-j}\phi_j=\phi_0$. Then
$$
 z_v=\phi_{v\bmod l}\big(B^{\lceil v/l\rceil}(\zeta)\big)
                                      \quad(v>0).
$$
The moduli $|B^k(\zeta)|$ decrease and satisfy $|B^k(\zeta)|\le|\lambda|^k$. Indeed the critical values of $B^k$ lie among $B^i(\zeta)$ for $1\le i\le k$. The inverse branch fixing zero therefore exists on the open disk of radius $|B^k(\zeta)|$ if that radius is positive. Apply Schwarz's lemma to this inverse with derivative of modulus $|\lambda|^{-k}$.

Compare the two marks at times $v=nL-l$ and $v+l=nL$. If $r_0\le1/4$, their positive-time coordinates have moduli at most $r_0^2$. On a nonzero phase the chart omits 0, giving comparable image moduli by Koebe. On phase zero compare distances to $\zeta$ using $\phi_0$, since the two coordinate distances are between $r_0-r_0^2$ and $r_0+r_0^2$. This too gives comparability, contrary to the small ratio chosen above. For $r_0>1/4$ every phase chart omits 0 on the open disk of radius $1/4$. If $|\lambda|^{\lceil v/l\rceil}<1/100$, both coordinates are in the disk of radius $1/100$, again impossible. Since $v\ge n$ this proves the claimed multiplier bound. Taking powers handles all multiples up to $n-1$.

### The local derivative input and summation

Use the following [local derivative estimate in the public Lean proof](MandelbrotArea/OrbitPowerReturn.lean#L79-L89). If $0<\theta\le1$ and every fixed point of $f_c^k$ has multiplier modulus at least $\theta^k$ for $1\le k\le j$, then for $1\le h\le j$,
$$
 y_v\ge16y_j\ (1\le v<h)
 \quad\Longrightarrow\quad
    \left(\frac{h}{j}\right)^\nu
         \le256\,\frac{|(f_c^j)'(c)|}{\theta^j},
       \qquad \nu=\log_2(27/4)<3.                                 \tag{10}
$$
In the [public repository](https://github.com/omerliran/mandelbrot-area-lean), the theorem is named `MandelbrotArea.Periods.Renorm.Visits.OrbitPower.rate_return`. Its index $n+1$ is $j$ here. The [critical sequence](MandelbrotArea/Density.lean#L56-L64) starts at the critical value. See also the [multiplier assumption](MandelbrotArea/LocalCubicRatePick.lean#L45-L53), [derivative recursion](MandelbrotArea/Expansion.lean#L24-L29), [rate normalization](MandelbrotArea/LocalCubicRateSpeed.lean#L54) and [exponent](MandelbrotArea/OrbitPowerExponent.lean#L22-L52). We take $\theta=\exp(-C_4/n)$ and only use $j<n$, so $\theta^{-j}$ is uniformly bounded.

For a nonempty shell $R|t|\le y_j<2R|t|$, let $h$ be the first positive visit below $128R|t|$. Then (10) gives
$$
             \frac1{2a_jy_j}\lesssim(n/h)^3
$$
since $(f_c^j)'(c)=2z_jA_j$. Split the times into intervals of $h$ consecutive integers. If $j<j'$ in the shell belong to the same interval, the disk at $z_{j'}$ of radius $64R|t|$ misses all critical values of the lag $j'-j<h$. Pull it back through the branch taking $z_{j'}$ to $z_j$. The branch omits 0 since $z_{j'-j}$ is outside the disk. Koebe quarter gives
$$
              |A_{j'}/A_j|\ge\frac{64R|t|}{4y_j}\ge8.
$$
Thus on one interval the shell terms $1/(a_jy_j)$ sum to at most a constant times the first bound. The whole shell costs $O((n/h)^4)=O((1+R)^{4A_2})$ by (8) at $h$. The dyadic shells start at a positive fixed radius by (7). Summing with any fixed $m_0>4A_2+1$ proves (9).

## 5. A transverse covector approximated by finite evaluations

We now choose three fixed deeper return orders $p\mid k\mid q$ **inside** $H_*$, with $1<p<k<q$. First choose $d>0$ small enough that the disk $|s|\le 2d$ is in the central source and
$$
     |X_j(w)|>4d\quad (1\le j<n,\ w\in\overline{U_0})
$$
by (7). Decrease $d$ to ensure the same strict estimate for $u_j$. Choose $p$ with central little set $K_p\subset\{|w|<d/8\}$. Choose $k$ and then $q$ sufficiently deep that (4) holds at both $p$ and $k$ relative to $q$. From now on $K_p,K_k,K_q$ refer to $H_*$. Write
$$
           g=H_*^p,\qquad F=H_*^q,\qquad K=K_q=K(F).
$$
All these iterates are understood on fixed neighborhoods of their marked sets.

A variation $v$ at $F$ is holomorphic near $K$ and has $v'(0)=0$ when the critical point is fixed. A variation tangent to the hybrid class will be called horizontal. We work before normalizing the quadratic coefficient. In particular
$$
                b_F(w)=F(w)-wF'(w)
$$
is the infinitesimal coordinate change from $F(w)\mapsto \rho F(w/\rho)$ at $\rho=1$. We include it in the hybrid tangent space. After this convention the tangent space still has complex codimension one. In fact at a map of quadratic coefficient one, normalization sends $v$ to $v+\tfrac12 v''(0)b_F$ to first order. Apply the tangent theorem of §1 in these normalized coordinates.

Choose a transverse variation $v_*$ at $F$, $v_*'(0)=0$. Let $\Lambda$ denote the linear functional on variations with derivative zero whose kernel is the hybrid tangent and with $\Lambda(v_*)=1$. Extend it to all holomorphic variations by setting $\Lambda(w)=0$ on the linear function. Use the kernel
$$
                       e_s(w)=\frac1{s-w}-\frac1s.
$$

**Approximation lemma.** There exist finite linear combinations $\lambda_m$ of point evaluations supported on successively shrinking neighborhoods of $K$ such that
$$
 \begin{aligned}
 \lambda_m(b_F)&=\lambda_m(w)=0,\qquad \lambda_m(v_*)=1,\\
 \int_{\mathbb C}\left|
       \lambda_m[e_s\circ F-F'e_s]\right|\,dA(s)&\longrightarrow0 .
 \end{aligned}                                                     \tag{11}
$$
Here $dA$ denotes planar area. On every fixed smaller Banach slice the $\lambda_m$ are eventually bounded in dual norm and converge to $\Lambda$ uniformly on compact sets of variations.

**Proof.** Fix a small open neighborhood of $K$ in the domains of $F,v_*$. On the vector space of finite evaluation combinations $\lambda$ there annihilating $b_F$ and $w$, consider
$$
               \lambda\longmapsto \lambda[e_s\circ F-F'e_s]
                    \quad\text{as a function of }s .
$$
It is integrable. All finite poles are simple, and the coefficient at $s^{-2}$ at infinity is $\lambda(b_F)=0$. If (11) could not be attained to arbitrary accuracy on this neighborhood, homogeneity would give
$$
             |\lambda(v_*)|\le C_5
                       \|\lambda[e_s\circ F-F'e_s]\|_1 .
$$
This includes the case where the functional on the left vanishes identically. By Hahn–Banach and $L^1$ duality there is $\mu\in L^\infty(\mathbb C)$ representing $\lambda(v_*)$ by integration against the displayed residual. Put
$$
 \alpha(w)=\int_{\mathbb C}
        \left(e_s(w)-\mathbf 1_{\{|s|>1\}}\frac{w}{s^2}\right)
                              \mu(s)\,dA(s).
$$
The subtraction ensures convergence at infinity and gives zero in the residual by annihilation of $b_F$. This Cauchy transform has bounded distributional $\bar\partial$, locally square integrable first derivatives and $\alpha(0)=0$. Its modulus of continuity on compacta is $O(r(1+|\log r|))$. The last estimate follows by integrating the difference of the kernels within distance $2r$ of the two points and then on larger annuli. Local Sobolev regularity also follows by cutting off the density on a larger disk and using the $L^2$ Cauchy transform derivative estimate there, since the rest is holomorphic.

Testing the identity against all finite evaluations as above gives on the neighborhood, for some scalars $\gamma,\xi$,
$$
          v_*=\alpha\circ F-F'\alpha+\gamma b_F+\xi w .            \tag{12}
$$
Indeed two evaluations already distinguish the linearly independent functions $b_F,w$ since $F(0)\ne0$. Subtract their fitted combination and test each remaining evaluation. The conjugacy variation on the right of (12) is holomorphic and has derivative zero at 0. The change of $\alpha\circ F$ from its value at 0 is $O(|w|^2(1+\bigl|\log |w|\bigr|))$ by the quadratic critical point, and the same bound holds for $F'(w)\alpha(w)$. Hence $\xi=0$.

Taking $\bar\partial$ in (12) gives invariance of $\bar\partial\alpha$ under $F$ near $K$. This differential vanishes a.e. on $K$ by the no-line-field input of §1. Indeed a nonzero invariant measurable coefficient there would give an invariant line field on its positive-area support by dividing by its modulus. For the tangent theorem one may cut off the vector field outside a larger neighborhood preserving it at both arguments of the conjugacy on a smaller neighborhood of $K$. Its $\bar\partial$ still has these properties. The infinitesimal solution of the corresponding Beltrami equation normalized at 0 and infinity differs from the field at most by a linear field, which contributes a multiple of $b_F$. Thus by Lyubich's Lemma 4.6 the variation (12) is tangent to the hybrid class. This contradicts the choice of $v_*$.

Now choose (11) with error tending to zero and neighborhoods decreasing to $K$. For any horizontal variation the same tangent theorem gives a field $\alpha$ vanishing at 0 with bounded distributional $\bar\partial$, and the representation $\alpha\circ F-F'\alpha$ up to scaling. Cut off as before. Cauchy's formula for the cut-off field, subtracting its value at zero, expresses it by $e_s$ against a bounded density of compact support. Applying (11) gives convergence to zero on that variation. Codimension one and the normalization on $v_*$ give pointwise convergence to $\Lambda$ on variations with derivative zero. Annihilation of $w$ gives the same for all variations. On a fixed Banach slice discard the finitely many initial supports outside its domain and apply the uniform boundedness principle. This gives the claimed convergence on compact subsets. $\square$

For a sequence $H_i\to H_*$ on $\overline{U_+}$ write $F_i=H_i^q$. We will use functionals $\Lambda_i$ obtained by taking $\lambda_{m(i)}$ with $m(i)\to\infty$ sufficiently slowly and correcting by a multiple of evaluation at 0 so that
$$
 \Lambda_i(b_{F_i})=0,\qquad
   \|\Lambda_i[e_s\circ F_i-F_i'e_s]\|_{L^1(dA(s))}\longrightarrow0 .
                                                                    \tag{13}
$$
For fixed $m$ the correction is $-\lambda_m(b_{F_i})/F_i(0)$ and tends to zero. The residuals converge in $L^1$ for fixed $m$ by local $L^1$ continuity of translated simple poles, with uniformly $O_m(|s|^{-3})$ tails because of the exact cancellation at infinity. Choose the diagonal so that the error in this convergence and the size of the correction both tend to zero. This retains the dual norm bounds and convergence on compact subsets in the approximation lemma. No bound on the sum of the absolute weights of the discrete measures is needed.

## 6. The transverse derivative estimate

Let $Z$ be the linear functional obtained by applying $\Lambda$ to the differential at $H_*$ of the fixed composition $H\mapsto H^q$. It annihilates scaling and is nonzero on the normal to the hybrid class of $H_*$ by the transverse nonsingularity in §1. It is continuous in the supremum norm on a neighborhood compactly inside $U_0$ containing $K(H_*)$, by the choice of the smaller slice in §5. Although defined from the limiting map, $Z$ is now a fixed linear functional on all these variations.

Write a dot for the actual complex parameter derivative, including the variation of $t$. We claim that for all sufficiently large indices and all running parameters in a fixed sufficiently small neighborhood of the limiting data as in §3,
$$
 \begin{aligned}
 Z(\dot H)&\ne0,\qquad \|\dot H\|_{U_0}\le C_6|Z(\dot H)|,\\
 \left|\partial_c\log u_j\right|
       &\le C_6 |Z(\dot H)|\,(1+\bigl|\log |u_j|\bigr|)
                                 \qquad(1\le j<n).
 \end{aligned}                                                     \tag{14}
$$
The logarithmic derivative is independent of branch. The assumptions for this estimate are the fixed clearance of $\overline V$ from the earlier marks, (8) and closeness of $H$ to $H_*$ on $\overline{U_+}$. The parameter may lie outside the connectedness locus.

If the claim fails, take a sequence of such running maps $H_i\to H_*$ with $n\to\infty$ along which, writing
$$
 W_i=\max\left(\|\dot H_i\|_{U_0},
           \max_{1\le j<n}
           \frac{|\partial_c\log u_j|}{1+\bigl|\log |u_j|\bigr|}\right),
$$
we have $|Z(\dot H_i)|/W_i\to0$. This normalizer is positive since otherwise $z_2/z_1=c+1$ would have zero derivative for $n>2$.

For a physical variation $v(x)$ at $f=f_c$ with $v'(0)=0$ write $\dot H_i^v,\dot F_i^v$ for the first variations of the normalized iterates and use the analogous notation for the marks. Both the orbit starting at 0 and the scale $t$ are varied. At finitely many inputs these variations require only the values of $v$ at finitely many orbit points, by the chain rule. The true parameter direction is $v=1$. Define a linear test $B_i$ by choosing either evaluation of $\dot H_i^v$ at some $w_i\in\overline{U_0}$ or the variation of $\log u_l$ divided by its fixed weight $1+\bigl|\log |u_l|\bigr|$, so that $|B_i(1)|\ge W_i/2$.

Use (13) for this sequence. Then $\Lambda_i(\dot F_i^1)/W_i\to0$. In fact $\dot H_i/W_i$ is precompact on compact subsets of $U_0$. The fixed differentiated composition on a smaller neighborhood of $K$ is a finite sum and converges along each convergent subsequence to the corresponding differential at $H_*$. Applying (13) and the convergence on compact subsets from §5 gives the assertion by the definition of $Z$. We can thus choose $\epsilon_i\to0$ with
$$
       T(v)=\Lambda_i(\dot F_i^v)+\epsilon_i B_i(v),
                       \qquad T(1)=0 .                            \tag{15}
$$
The dependence of $T,f,t$ on $i$ will be implicit.

### The rational quadratic differential

For general variations project to those keeping the critical point fixed by
$$
 (\Xi v)(x)=v(x)-\tfrac12v'(0)(2x-1).
$$
For a conjugacy field $\alpha$ put $\delta_\alpha f=\alpha\circ f-f'\alpha$. Direct differentiation gives $\Xi\delta_\alpha f=\delta_{\alpha-\alpha(0)} f$. Define
$$
          R(z)=T\Xi\left[\frac{2x}{z-x}\right],\qquad
          Q_i(s)=t^2R(ts).                                        \tag{16}
$$
These are coefficients of quadratic differentials. They are rational with at most simple finite poles, since the evaluations and the mark variations use finitely many orbit points. The correction by the derivative at zero contributes only a simple pole at zero.

The moving scale also forces cancellation at infinity. The physical dilation $f_\rho(x)=\rho f(x/\rho)$ has variation $c-x^2$. Each mark including $t$ scales by $\rho$. The normalized maps and all tested ratios stay fixed. Hence $T(c-x^2)=0$ and $T(x^2)=0$ by (15). The expansion of the projected kernel is
$$
                \Xi[2x/(z-x)]=z^{-1}+2x^2z^{-2}+O(z^{-3}).
$$
Thus $R$ is integrable on the plane for every $i$.

At regular values use the pushforward
$$
    f_*R(z)=\sum_{f(v)=z}\frac{R(v)}{f'(v)^2},\qquad
    f_*|R|(z)=\sum_{f(v)=z}\frac{|R(v)|}{|f'(v)|^2}.
$$
Pushing the kernel in (16) by the two square-root branches gives $1/(z-f(x))-1/(z-c)$. Thus, with $\alpha_z(x)=1/(z-x)$,
$$
         (I-f_*)R(z)=\frac{T(1)}{z-c}-T\Xi(\delta_{\alpha_z}f).
                                                                    \tag{17}
$$
These are identities away from finite pole sets. There is no requirement that the varied map be holomorphic on an entire physical filled set.

For a conjugacy field $\beta$ vanishing at 0 the variations of the marks telescope to $\beta(z_j)$. At $z=ts$ the field $\beta=\alpha_z-\alpha_z(0)$ satisfies $\beta(tw)=e_s(w)/t$. Thus $t^2$ times the normalized variation of $F_i$ is
$$
             e_s\circ F_i-F_i'e_s-b_{F_i}e_s(1).
$$
Here the final term comes from varying the scale. It vanishes under $\Lambda_i$ by (13). For the evaluation test the same expression at $w_i$ with $H_i$ replacing $F_i$ has uniformly bounded $L^1(dA(s))$ norm. Its poles have bounded coefficients and locations in a fixed disk, and the $s^{-2}$ term cancels. For the ratio test, before dividing by its weight, the scaled variation is
$$
            \frac{e_s(u_l)}{u_l}-e_s(1)
            =\frac1s\left(\frac1{s-u_l}-\frac1{s-1}\right).
$$
Its area norm is $O(1+\bigl|\log |u_l|\bigr|)$ since $|u_l|\gtrsim1$. For bounded $u_l$ this follows by separating a disk at zero and the far tail. For large $|u_l|$ integrate $O(|s|^{-2})$ between $2$ and $|u_l|/2$, scale the annulus of radii $|u_l|/2,2|u_l|$ by $|u_l|$, and integrate $O(|u_l|/|s|^3)$ farther out.

By (13), (15), (17) and the area change under $z=ts$, we conclude
$$
 \begin{aligned}
 \|R-f_*R\|_1&=o(1),\\
 \int_{\mathbb C}(f_*|R|-|f_*R|)\,dA
     &=\|R\|_1-\|f_*R\|_1\le\|R-f_*R\|_1=o(1).
 \end{aligned}                                                     \tag{18}
$$
The second integrand is nonnegative. We have used no uniform bound for $\|R\|_1$.

## 7. A nonzero limit off the deeper little sets

Take a proper restriction $g:U\to V_1$ of the $p$ return at the limit with both disks inside $|w|<d$. By (4) we can trim it so the closure of $V_1$ misses all $H_*^r(K_q)$ with $0\le r<q$ and $p\nmid r$. Also take the source sufficiently small that its images in the first $p$ steps are in the compact domains used for (7). Put
$$
             E=\bigcup_{\substack{0\le r<q\\p\mid r}}H_*^r(K_q)
                         \subset K_p .
$$
We claim there are $M_i\ge1$ such that after passage to a subsequence
$$
       Q_i/M_i\longrightarrow Q\quad\text{locally in }L^1(V_1\setminus E),
       \qquad Q\text{ holomorphic there},\quad Q\not\equiv0 .        \tag{19}
$$

### The high Taylor coefficients

We give the estimates for the separate parts of $T$. Temporarily extend the raw chain rule expressions linearly to variations with a linear term at zero, holding the initial point of the critical orbit at zero. This allows the projection $\Xi$ to be handled separately. First hold $t$ fixed. On a lap of length $n$ with input $w$ the contribution at time $j$, $0\le j<n$, to the normalized first variation for the kernel in (16), multiplied by $t^2$, is
$$
        \frac{t}{\psi'_{j+1}(H_i(w))}
                \frac{2X_j(w)}{s-X_j(w)} .                       \tag{20}
$$
Indeed the remaining derivative is the reciprocal derivative of the marked inverse of the last $n-j-1$ steps. In a composition of $q$ such laps multiply the term by the subsequent derivatives of the normalized return. There are only finitely many such derivatives, uniformly bounded on the fixed smaller neighborhoods of the phase inputs.

For $j\ge1$ the prefactor in (20) is bounded by $C_7/a_{j+1}=C_7/(2a_jy_j)$. The kernel is analytic on $|s|\le 2d$ and $|X_j(w)|\gtrsim y_j/|t|$. The Taylor tail at degrees $\ge m_0$ on $|s|\le d$ is bounded by a constant times $(|t|/y_j)^{m_0}$ by the geometric series and the strict margin at radius $2d$. Thus (9) bounds the sum of all these tails uniformly. For the main term one makes this estimate **before** applying $\Lambda_i$, in the supremum norm on a fixed neighborhood of $K_q$ whose first $q$ inputs lie in $U_0$. The eventual dual norm bound of §5 then applies. The moving-scale term in the main summand is killed by $\Lambda_i(b_{F_i})=0$.

For the separate evaluation test apply (20) directly on one lap. The moving-scale correction is a bounded coefficient times the variation of $z_D$ divided by $t$. For the variation of $\log z_l$ at any earlier mark the unprojected physical term at $1\le j<l$ after multiplying by $t^2$ is
$$
        \frac{t^2 A_l}{z_l A_{j+1}}\frac{2u_j}{s-u_j}.
$$
The factor apart from $1/A_{j+1}$ is bounded by (7), including $l=D$. At the initial input 0 the unprojected kernel vanishes. This deals with both the scale correction of the evaluation and the whole ratio test.

The correction from $\Xi$ uses the variation $2x-1=\delta_{-1}f$. The unscaled mark velocities for this variation are $-1$ at every positive time, since the spatial derivative from 0 vanishes. The moving normalized return variation is $(H_i'-1+b_{H_i})/t$, and similarly for $F_i$. Thus the correction in $Q_i$ is a simple pole at zero of bounded residue. Indeed the derivative of the kernel at the physical input zero contributes $2/(ts)$ and the overall multiplier is $t^2$. The bounds on the $\Lambda_i$ were taken on general holomorphic functions, including those with linear terms.

### The lap starts and normalization

For each compact subset of $V_1\setminus E$ one can use two nested neighborhoods of $K_q$, with closures inside the domains of the $q$ inputs. Shrink them to keep the lap starts off the compact subset, using (4). Make the estimates first on the larger neighborhood. Restriction to the smaller one gives precompactness of the bounded holomorphic families there, so (13) controls the pairings. For the contour below take a compact collar of it avoiding the limit of the separate evaluation points.

In (20) at $j=0$ the prefactor is $H_i'(w)/(2w)$ by (6), with its removable value at 0. For the main term, on any compact part of $V_1\setminus E$ the lap-start inputs of the limiting $q$-composition avoid this compact set by (4) and the choice of $V_1$. Choose a fixed sufficiently small neighborhood of $K_q$ to keep the inputs of the nearby compositions uniformly separated as well. The same dual norm bound now gives a locally bounded holomorphic family in $s$ there for all sufficiently late indices. For the separate evaluation at $w_i$ there is at most one moving pole with bounded residue, times $\epsilon_i\to0$. This term tends to zero locally in $L^1$, even on compact sets it crosses. The pole at zero from the projection causes no problem since $0\in E$.

Consequently $Q_i$ is a polynomial of degree $<m_0$ with possibly large coefficients, plus terms normal on compact subsets of $V_1\setminus E$, plus an error tending to zero locally in $L^1$. Let $M_i$ be the maximum of 1 and the moduli of those polynomial coefficients. If $M_i$ tends to infinity on a subsequence, the limit after normalization is a nonzero polynomial by finite dimensional compactness. Otherwise extract a finite limit of $M_i$ and a locally holomorphic limit of the bounded parts. We must show that the latter limit including the polynomial cannot vanish by cancellation.

### A contour detecting the transverse variation

Take a smooth Jordan contour $\Gamma$ in $V_1$ surrounding $K_p$. It may be taken close to $K_p$ by fullness, for example an exterior equipotential. Pass to a subsequence of any evaluation points $w_i$ and keep $\Gamma$ away from their limit. For an even polynomial $h_1$ consider
$$
                \frac1{2\pi i}\int_\Gamma
                        \frac{h_1(s)}{2s}Q_i(s)\,ds .              \tag{21}
$$
All arguments used in the contour calculation stay on their indicated sides with a fixed positive margin, except that the separate evaluation point can lie on either side and is kept off the contour. For an input $x$ of the unprojected kernel in normalized coordinates the integral gives
$$
          \mathbf 1_{\{x\text{ inside }\Gamma\}}h_1(x)-h_1(0).
$$
This follows by adding the two residues, and holds also at $x=0$ by cancellation. The common constant gives zero by $T(1)=0$, and the projection correction involves $h_1'(0)=0$. These statements can be applied before summing over the finitely many physical inputs.

Among the main terms, only lap starts indexed by multiples of $p$ lie inside $\Gamma$. All intermediate inputs are outside by the choice of $d$. At an enclosed start the resulting variation is $H_i'(w)h_1(w)/(2w)$. Grouping into blocks of $p$ laps shows that the induced variation of $g_i=H_i^p$ is
$$
                       \frac{g_i'(w)}{2w}h_1(w).
$$
The induced variation of $F_i$ is obtained by ordinary differentiation of the $q/p$-fold composition. The limiting expression in (21) is the value of $\Lambda$ on this composed variation at $g$. Indeed the scale correction is annihilated, the holomorphic variations converge on a smaller neighborhood, and the $\Lambda_i$ converge on compact subsets. The auxiliary test contributes only $O(|\epsilon_i|)$. For the mark variations only the initial input 0 remains inside, with factor bounded by (7). For the evaluation test use the bounded lap-start prefactor and the same mark estimate for its moving scale.

We can choose $h_1$ so that this limiting value is nonzero. The function $g'(w)/(2w)$ is even, holomorphic and nonvanishing on a neighborhood of $K_p$ by the proper degree-two restriction. Every transverse class at $g$ has an even representative. Indeed, for $v'(0)=0$ let $\alpha=-v_{\rm odd}/g'$. This is even and holomorphic near $K_p$ and vanishes at 0. The odd part of $\alpha\circ g-g'\alpha$ is $v_{\rm odd}$, so subtract this analytic infinitesimal conjugacy. Divide an even transverse representative by $g'(w)/(2w)$ and approximate it uniformly on a slightly enlarged full compact neighborhood of $K_p$ by polynomials. The neighborhood may be taken symmetric by using the exterior equipotentials of $K_p$. Symmetrize the approximants. The finite further composition is continuous on a smaller slice, and its transverse differential is nonzero by Lyubich's Lemma 5.3. Thus a sufficiently close approximation gives the asserted nonzero value.

The bounded parts in the preceding normal-family argument converge uniformly near $\Gamma$ after extraction, and the possible moving test pole stays a fixed distance away. Thus (21) proves nonvanishing when $M_i$ stays bounded. This completes (19).

## 8. Equality in the pushforward estimate

Let $A'$ be a small closed disk inside $U\setminus g^{-1}(E)$ on a neighborhood of which $g$ is univalent. Such disks cover that open set, since the critical value belongs to $E$. Then $g_i=H_i^p$ is univalent on $A'$ for all large $i$, and $f_c^{np}$ is injective on the physical disk $t A'$.

The images $f_c^r(t A')$, $1\le r\le np$, have multiplicity at most $p$. To see this, suppose the images at $r<l$ meet. Apply $f_c^{np-l}$. The final image in normalized coordinates is inside $|w|<d$. The image at time $np-l+r$ has modulus $>4d$ unless $n$ divides $l-r$, by the exclusion for intermediate inputs in §5. The choices of $U,V_1$ ensure all relevant lap inputs stay in the fixed neighborhoods. Thus only one residue class modulo $n$ occurs at any given point.

Put $\mathcal D(v,w)=|v|+|w|-|v+w|$. We claim
$$
       \int_{A'}\mathcal D\left(Q_i,(g_i')^2Q_i\circ g_i-Q_i\right)
                                     \,dA=o(1).                    \tag{22}
$$
To prove it set $\xi_r(w)=f_c^r(tw)$, $Y_r=(\xi_r')^2R(\xi_r)$, $J_r=(\xi_r')^2R(-\xi_r)$ and
$E_{r+1}=(\xi_{r+1}')^2(R-f_*R)(\xi_{r+1})$. The two preimages have the same squared derivative under $f_c$, so
$$
                    Y_{r+1}=Y_r+J_r+E_{r+1}.
$$
Summing the triangle inequalities gives
$$
 \begin{aligned}
      |Y_0|+\sum_{r<np}|J_r|-|Y_{np}|
             &\le\sum_{r<np}\mathcal D(Y_r,J_r)+\sum_{r<np}|E_{r+1}|,\\
              |Y_{np}-Y_0|&\le\sum_{r<np}|J_r|+\sum_{r<np}|E_{r+1}|.
 \end{aligned}
$$
The single-step defect $\mathcal D(Y_r,J_r)$ equals $|\xi_{r+1}'|^2$ times $f_*|R|-|f_*R|$ evaluated at $\xi_{r+1}$. Every $\xi_{r+1}$ is injective on the disk since the total iterate is. The area formula, the multiplicity bound and (18) therefore bound the integral of $\mathcal D(Y_0,Y_{np}-Y_0)$ by
$$
       p\left(\int(f_*|R|-|f_*R|)\,dA+2\|R-f_*R\|_1\right)=o(1).
$$
Now $Y_0=Q_i$ and $Y_{np}=(g_i')^2 Q_i\circ g_i$. This proves (22) with a factor independent of $n$.

Divide (22) by $M_i$. Both slots converge in local $L^1$ by (19), using injective change of variables for the composed term and compact convergence of $g_i$. The set $E$ is forward invariant, so $A'$ itself misses $E$. Equality in the triangle inequality gives
$$
                Q=\omega(g')^2Q\circ g,\qquad 0<\omega\le1          \tag{23}
$$
on $U\setminus g^{-1}(E)$, with a single constant $\omega$. We justify the connectedness and the nonzero ratio used here.

We have $E\subset K_p\Subset V_1$, with $K_p$ full and of empty interior. Hence $V_1\setminus K_p$ is connected and dense in $V_1\setminus E$. For connectedness one may reroute any path in the complement of $K_p$ through an outer collar of a Jordan curve enclosing it inside $V_1$. Thus $V_1\setminus E$ is connected. Its two-sheeted preimage in $U$ is connected since a Jordan loop close to $\partial V_1$ enclosing $E$ exchanges the sheets around the sole critical value. By (19) neither $Q$ nor $(g')^2Q\circ g$ is identically zero there. Their meromorphic ratio belongs to $[0,1]$ wherever defined by (22) and continuity, hence is a positive constant by the open mapping theorem.

### Removal of the possible singularities on $E$

Let $C_j=g^j(K_k)$, with labels $j$ modulo $k/p\ge2$. Each point of $E$ belongs to exactly one such phase by (4) at $k$ and the contact avoidance in its proof. A point $y\in E\cap C_j$ with $j\ne1$ is a regular value of $g$. At most one of its two preimages in $U$ belongs to $E$. Indeed any such preimage belongs to $C_{j-1}$, and $g$ is injective on that noncentral phase by the degree-two factorization. Take a local inverse $\sigma$ through a preimage outside $E$. Equation (23) gives the extension
$$
                    Q(v)=\omega^{-1}\sigma'(v)^2Q(\sigma(v))
$$
near $y$, since the right side is holomorphic and agrees off $E$. For $y\in E\cap C_1$ the image $g(y)$ has label $2\bmod(k/p)$, different from 1. Use the extension just obtained there and the forward expression in (23) to extend across $y$.

For this second extension the identity initially holds off $g^{-1}(E)$. That complement is dense since $g$ is open and $E$ is closed with empty interior. Agreement therefore holds everywhere in the neighborhood off $E$, including at points mapped into $E$. The local extensions agree by density of the complement. Indeed $E$ is contained in the filled set of a bounded-type Feigenbaum map, which has empty interior. Thus $Q$ is holomorphic on $V_1$ and (23) holds on all of $U$. It gives $Q(0)=0$, since $g'(0)=0$, and then $Q=0$ at every iterated preimage of zero under the proper restriction. These form an infinite subset of the compact $K_p$, since 0 is nonperiodic. The identity theorem contradicts (19).

This contradiction proves (14). In particular the constants and a positive neighborhood of the limiting data can be fixed at once. Failure on every shrinking neighborhood with unbounded constants would have supplied precisely the sequence just excluded.

## 9. A parameter disk of fixed transverse radius

For each late starting point $a$ of the extracted sequence use the scalar coordinate
$$
                       \zeta(c)=Z(H_c-H_a).
$$
By (14) its derivative is nonzero at $a$. Along its local inverse the same estimate gives
$$
 \left\|\frac{dH_c}{d\zeta}\right\|_{U_0}\le C_6,\qquad
 \left|\frac{d\log u_j}{d\zeta}\right|
                     \le C_6(1+\bigl|\log |u_j|\bigr|).                     \tag{24}
$$
We show that the inverse through $a$ extends univalently to a disk $|\zeta|<r_*$ of fixed positive radius, independently of the index along this subsequence.

First, while the estimates apply, the right side of the logarithmic inequality is at most $C_8(1+\log(1+|u_j|))$ by the lower bound in (7). Along a path in the coordinate of length $\ell$, Gronwall compares each $1+\log(1+|u_j|)$ to its initial value within the factors $\exp(\pm C_8\ell)$. In particular
$$
   \log(1+|u_j(a)|)\le
      e^{C_8\ell}\log(1+|u_j(c)|)+e^{C_8\ell}-1 .
$$
Thus (8) is preserved with strict slack on short paths by the choice of the exponent and the enlarged constant in §3. The same estimates keep the earlier marks a fixed distance from $\overline V$. Large marks remain beyond a fixed disk containing it, and marks of bounded initial modulus move by $O(\ell)$ by integration of (24). For this argument use a clearance threshold smaller than half the initial one.

Second, we must preserve the closeness condition on $\overline{U_+}$ although the first bound of (24) is on the smaller $U_0$. Consider paths of lengths tending to zero, with the estimates valid up to a proposed first exit. At their endpoints $H_c\to H_*$ on $U_0$ by integration. The normalized inverses $\varphi_c$ of (6) are univalent on the same $V$ by the already preserved clearance. Their value and derivative at $H_c(0)$ are 0 and $2/H_c''(0)$, respectively. Koebe compactness gives compact convergence after extraction to a univalent map $\varphi_*$. The limiting identity $\varphi_*(H_*(w))=w^2$ near zero determines it uniquely on $V$. This identity extends throughout $U_*$ by analytic continuation. In particular the squares of points of $\overline{U_+}$ lie compactly in $\varphi_*(V)$. By convergence of the univalent inverses, $\varphi_c^{-1}(w^2)$ is defined on a neighborhood of that compact set of inputs for all late indices and converges there to $H_*(w)$. It agrees with $H_c$ by continuation from zero in the connected source. Consequently $H_c\to H_*$ also on $\overline{U_+}$. There can be no first exit from the larger closeness condition at lengths tending to zero. This proves persistence with strict margins through a common positive path length.

There is no other obstruction to a radial continuation on a fixed parameter family. To verify compactness at an endpoint, observe that $|z_n/t|=|H_c(0)|$ stays bounded and $n-D\to\infty$. For $|c|\le4$ any modulus above 4 at a positive time grows by at least a factor of two at every subsequent time. For $|c|>4$ this holds starting at $y_1=|c|$, since then $y_j\ge|c|$. Thus $y_D>4$ is impossible for large $n-D$. It follows that $|c|$ and all marks through time $n$ stay bounded by a fixed constant using the bound on $y_n/y_D$. For fixed $n$, $t$ cannot tend to zero since $|tA_n|$ stays bounded below and $A_n$ is a polynomial in the bounded parameter. All finite formulas remain holomorphic at a subsequential limit, with the margins just proved. Estimate (14) still gives a nonzero coordinate derivative there. Local inversion therefore continues the path. To see this from a subsequential limit, enter its local inverse neighborhood sufficiently late that the rest of the radial segment lies in the image disk, then use uniqueness.

Taking $r_*$ smaller than the common length, the lifted radial segments define a single holomorphic inverse $c=c_a(\zeta)$ on $|\zeta|<r_*$. Indeed a finite chain of local inverse neighborhoods along any one segment applies to all sufficiently close radial segments and gives holomorphic dependence at its endpoint. The map is injective since it is a right inverse of the single-valued coordinate. In particular this argument does not require a lower bound on the physical size of its image.

## 10. Reaching a center plaque

On a fixed smaller product of the parameter disk and a dynamical neighborhood of $K(H_*)$, the holomorphic families
$$
                         \mathcal H_a(\zeta,w)=H_{c_a(\zeta)}(w)
$$
are uniformly bounded by the preceding construction. Pass to a compactly convergent subsequence, with limit $\mathcal H(\zeta,w)$. Its central member is $H_*$. Around the central member choose a proper representative with analytic boundaries compactly inside the common domains by trimming once more. A smaller fixed parameter disk gives actual nearby quadratic-like restrictions. For instance fix an analytic target enclosing the closure of the trimmed source and lift its boundary at nearby maps in a thin collar of the original preimage. Regularity of the boundary lifts and the argument principle preserve degree two. The critical point remains zero and the quadratic coefficient stays nonzero. The fixed identities of the scalar coordinate pass to the limit,
$$
              Z(\mathcal H(\zeta,\cdot)-\mathcal H(0,\cdot))=\zeta .
$$
Since $Z$ kills scaling, the limit family after normalizing the quadratic coefficient is transverse to the hybrid class at the basepoint.

Take the local product chart of §1 on a common smaller slice. The limiting family meets the base plaque simply at zero. In coordinates where plaques are graphs over the tangent direction, the scalar difference between the family and the base graph has a simple zero. Its restriction to a sufficiently small parameter circle is nonzero. Nearby straightening labels give nearby graphs, so on that same circle Rouché's theorem gives one simple intersection inside. Choose a **fixed** such label which is a center of period $d$, different from the limiting label. It is available by the shrinking of the nested bounded-type copies. Its intersection is away from zero. At the intersection the critical point has least return period $d$. Choose a smaller closed disk about the intersection, avoiding zero, in which this cycle persists as an attracting cycle. This uses openness for a fixed finite cycle of the proper return. The intermediate iterates of the polynomial are defined throughout.

For every late family the intersection with the chosen center plaque persists by Rouché, and a fixed smaller disk around that intersection is still attracting by compactness and openness. Write $\zeta_a$ for this new intersection, $b=c_a(\zeta_a)$ for its physical parameter. Then $b$ is a center by hybrid equivalence with the chosen model. The least period at the intersection under the return is $d$. The local degree at zero of $f_b^{nd}$ is two, since the $d$-cycle of the restricted map meets its sole critical point exactly once. In the full quadratic this degree is $2^{nd/p_b}$. Hence
$$
                           p_b=nd=Dp_0d.                          \tag{25}
$$
The disk in the coordinate maps into $\mathcal C_b$. Indeed the attracting cycle gives an attracting periodic orbit of the physical polynomial there, and the connected image contains $b$.

Finally, Koebe distortion for $c_a$ on a common compact subdisk gives $|b-a|\lesssim |c_a'(0)|$ and $|c_a'(\zeta_a)|\gtrsim |c_a'(0)|$. Quarter applied to the fixed smaller disk around $\zeta_a$ puts a disk centered at $b$ of radius $\gtrsim |b-a|$ in $\mathcal C_b$. The distance is positive by injectivity. By monotonicity the conformal radius $s_b$ is at least that disk radius. Both factors $p_0,d$ in (25) are fixed along the extracted subsequence. This contradicts the contrary sequence of §1 and proves the theorem.
