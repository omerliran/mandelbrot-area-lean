# Filled Julia areas at the negative tip

Informal argument, 31 December 2026. Write $m$ for area divided by $\pi$, $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$, $K_c$ for the filled Julia set, $M$ for the Mandelbrot set, $a=m(M)$, and
$$
          A(c)=m(K_c),\qquad T=3\pi^2/8 .
$$
We obtain the sharp upper envelope
$$
 \boxed{\displaystyle\limsup_{c\to-2,\ c\in M}
            \frac{A(c)}{|c+2|^2}=\frac{8}{3\pi^2}.}                 \tag{1}
$$
In particular the $o(|c+2|)$ conclusion of [DyadicTipRoots §3](DyadicTipRoots.md#3-every-part-of-the-leading-energy-is-accounted-for) improves by a full power compared with the original linear scale. There is also a limit for each small copy and for the whole distribution over a shell. The sum over inverse branches, including those with a long wait before the first return, gives the exact conversion between a dynamical **area** and a parameter **length**.

## 1. Where the filled area can be

Set $\epsilon=2^{-n}$, $\delta=\epsilon^2$, and suppose
$$
              0<l_0\le |c+2|/\delta\le l_1<\infty,\qquad c\in M .
$$
Constants are uniform in this annulus for large $n$. We use the orbit estimates in [TipMass §§1–2](TipMass.md#1-the-orbit-is-forced-to-visit-a-very-small-disk), with both orbits now at the **same** parameter. We supply the details since the first block of a dynamical orbit can be very different from that of the critical value.

As there, put $d(z)=|z^2-\beta^2|^{1/2}$ with $\beta$ the fixed point near 2. All entries of bounded orbits have modulus at most two and imaginary part $O(\epsilon)$. A small entry is one with $|z|\le B\epsilon$, where $B$ is large and fixed. At every ordinary entry
$$
       |2z|\frac{d(z)}{d(f_c(z))}
                 =\frac{2|z|}{|z^2+c+\beta|^{1/2}},
$$
since $f_c(z)-\beta=z^2-\beta^2$. We may discard the countable set of eventual hits on $\pm\beta$. The right side is bounded below by a number arbitrarily close to 2 if $B$ is large, using $c+\beta=O(\delta)$. Label the ordinary entries by the signs of their real parts. For a second orbit with the same labels, $|z+z'|\ge\cos(\theta)\sqrt{|2z||2z'|}$ if both angles are within $\theta$ of the labeled half-axis. Here $\theta=O(1/B)$.

Consequently for some fixed $\lambda>\sqrt2$ the product of $|z+z'|$ on an initial segment of $k$ ordinary entries ending just before a small entry is at least $b\lambda^k$, $b>0$. Indeed $d$ at the start is bounded above and at the end is bounded below. For an arbitrary initial segment of $k$ ordinary entries, with no condition at the end, the bound $b_n\lambda^k$ suffices, with $b_n>0$ allowed to depend on $n$. To see this, stop just before the last entry of modulus at most $3/2$ on each separate orbit. At that entry $|2z|\ge2B\epsilon$, and subsequent factors exceed 3. With no such entry use 3 throughout. Apply the angular loss only after taking the geometric mean of these two estimates, choosing $\lambda$ with room for that loss.

After **any** small entry the next one starts within $O_B(\delta)$ of $-2$. The next $m_0=n-C_B$ entries are forced near $-2,2,2,\ldots$ with $C_B$ a fixed sufficiently large integer. Indeed the distance error grows by at most four times its preceding value plus $|c+2|$ at each step. In this prefix the metric ratio and the angular comparison cost a relative $O_B(\delta)$ per step. Thus for a full block of ordinary entries of length $m_0+j$ between two small entries the paired product is bounded below by
$$
                          b\delta^{-1}\lambda^j .
$$
The two factors of order $\epsilon^{-1}$ come from $d$ at the start being $O_B(\epsilon)$ and from $2^{m_0}$. Reduce $b$ as needed, independently of the next choices.

Call an entry deep if $|z|\le D\delta$ with $D$ large. Stop an arbitrary bounded orbit at its first deep entry. If it has $s$ small entries through this one, partition by the initial length $k$, the intermediate block lengths $m_0+j_i$, the ordinary signs, and four equal sectors for all nonterminal small entries. Write $J_*=\sum_{i=1}^{s-1}j_i$. There are at most $2^{k+J_*}4^{s-1}$ cells at fixed lengths. Since at a nonterminal small entry $|z+z'|\ge D\delta$, the diameter of each cell of **initial points** is at most
$$
                  C D\delta (bD)^{1-s}\lambda^{-k-J_*}.             \tag{2}
$$
Indeed $f_c(z)-f_c(z')=(z-z')(z+z')$ exactly. Increasing $D$ makes the sum of the squared diameters at most $C_D\delta^2$, by geometric summation. At each fixed sufficiently large $n$, almost every bounded orbit has such a stop. For infinitely many small entries but none deep stop at the $s$th one with terminal radius $B\epsilon$ replacing $D\delta$ in the numerator of (2) and let $s\to\infty$. For an ordinary infinite tail, the arbitrary segment bound and $2/\lambda^2<1$ give zero area. Any finite inverse image of that null set is null, by local invertibility away from finitely many critical points.

In particular we have
$$
 \begin{aligned}
      A(c)&\le C\delta^2,\\
      m\{z\in K_c:k>K\text{ or }|f_c^k(z)|>L\delta\}
             &\le C\delta^2\big((2/\lambda^2)^K+L^{-2}\big),
                       \qquad L>D ,                                 \tag{3}
 \end{aligned}
$$
where $k$ denotes the first small index. For the second tail in (3), $s\ge2$ and the first small factor in the product improves by $L/D$.

### Restart at a small point

A consequence needed below is that for each $\eta>0$, if $A(c)\ge\eta\delta^2$ then
$$
              |P_{n+j}(c)|\le C_\eta\delta
                         \quad\text{for some } |j|\le C_\eta .       \tag{4}
$$
Choose $K,L$ in (3) leaving mass at least $\eta\delta^2/2$. For a fixed $k\le K$, the preimages of the disk $|z|\le L\delta$ under $f_c^k$ lie on finitely many branches with bounded derivatives, uniformly for large $n$. In fact $0$ is a regular value for $f_{-2}^k$. By forward invariance there is therefore mass at least $\eta'\delta^2$ of $K_c$ in this disk, with $\eta'>0$ fixed. Discard $|z|\le d_0\delta$ with $d_0^2<\eta'/2$.

Restart at the remaining $z$, stopping at the first deep entry at a **positive** time. For almost every $z$ this stop exists by applying the null statement after one iteration. Label the initial small entry by sector even if it is deep. The product for this first small entry and subsequent ordinary block is at least $b d_0\lambda^j$, where $m_0+j$ is the length of the block. All later factors have the original bounds. Summation as in (2) now bounds the mass with $j>J$ or with first subsequent small modulus $>L'\delta$ by
$$
                     C_{d_0}\delta^2\big((2/\lambda^2)^J+(L')^{-2}\big).
$$
Taking fixed $J,L'$ sufficiently large leaves at least one initial point with a small return at time $p=n+j'+1$ with $j'$ bounded and $|f_c^p(z)|\le L'\delta$. Since $f_c(z)=c+z^2$, its value at the return differs from $P_{p-1}(c)$ by at most $4^{p-1}L^2\delta^2=O_\eta(\delta)$. This proves (4).

## 2. The area in a returning family

In the notation of [TipMass §§3–4](TipMass.md#3-the-centers-that-carry-the-mass), the limiting functions for any fixed integer $j$ are
$$
      P_{n+j}(-2+\delta t)\longrightarrow 2\cos(2^j\sqrt{2t/3})
$$
locally uniformly. Their simple zeros are $u=Tq^2 4^{-j}$, with $q$ positive odd. Put $p=n+j+1$ and let $b_n$ be the actual center, so $P_{p-1}(b_n)=0$, $b_n=-2+\delta(u+o(1))$. With
$$
       r_n=P_{p-1}'(b_n),\qquad J_n=(f_{b_n}^{p-1})'(b_n),
        \qquad \Delta_n=1/(r_n J_n),
$$
one has
$$
         r_n/J_n\to2/3,\qquad
         \Delta_n\sim\delta^2 u 4^{-j},\qquad
         \Delta_n/|b_n+2|^2\to1/(Tq^2).                            \tag{5}
$$
In particular the scales $\Delta_n$ are positive for large $n$. By simple local inversion of the finitely many relevant limiting functions, (4) implies that all parameters with $A(c)\ge\eta\delta^2$ lie in the union of a fixed finite list of disks $|c-b_n|\le C'_\eta\Delta_n$. We may enlarge the original compact annulus slightly in forming the list.

Consider any sequence $w_n\to w$ and $c_n=b_n+\Delta_n w_n\in M$. Then
$$
             T_n(X)=J_n f_{c_n}^p(X/J_n)\longrightarrow f_w(X)
$$
locally uniformly, by [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). We claim
$$
 \boxed{\displaystyle
        \limsup_n \frac{A(c_n)}{\Delta_n}\le A(w),
        \qquad \lim_n \frac{A(c_n)}{\Delta_n}= A(w)
              \quad\text{if the critical orbit at } w
                       \text{ tends to an attracting cycle}.}       \tag{6}
$$
For such $w$ all large $c_n$ automatically lie in $M$, since a trapping disk reached by the critical orbit persists for $T_n$. The upper bound alone requires no attracting hypothesis on $w$.

### Starting at the critical scale

Write $E_n=J_n K_{c_n}$. By (3), $m(E_n)\le C$. We first prove that on every fixed compact set $F$ outside $K_w$,
$$
                            m(E_n\cap F)\to0 .                       \tag{7}
$$
We can discard arbitrarily small neighborhoods of the precritical points in $F$. Only finitely many are present, since escape beyond a fixed large radius is uniform on $F$. On the remaining compact set, still denoted by $F$, for all sufficiently large fixed $h$,
$$
                      |(f_w^h)'|\ge \exp(\gamma 2^h)
$$
for some $\gamma>0$. This follows by multiplying the factors $2 f_w^j(X)$, using the positive minimum for the finitely many initial factors and uniform double exponential escape thereafter, directly from $|f_w(z)|\ge |z|^2/2$ at large modulus. The same bound with $\gamma/2$ holds for $T_n^h$ for each such fixed $h$ and large $n$. Its valency on $F$ is at most $2^h$. To verify this, take a disk containing $F$ on whose boundary $|f_w^h|$ exceeds $\max_F |f_w^h|+2$, then use Rouché for every target in $T_n^h(F)$. By the area formula and $T_n^h(E_n)\subset E_n$ we get
$$
           \limsup_n m(E_n\cap F)\le C 2^h\exp(-\gamma 2^h).
$$
This proves (7). In particular on each fixed closed disk the upper limit of the areas of $E_n$ is at most the area of $K_w$ there, by outer regularity or a compact exhaustion of the exterior.

Every point in the basin of the attracting cycle at $w$ belongs to $E_n$ eventually, by the same trapping argument as for the critical point. In this case the basin has full area in $K_w$. Here are details for that last assertion. Choose an open trapping neighborhood $U$ of the critical orbit and cycle, compactly contained in the basin, with $f_w(\bar U)\subset U$. This can be done first on the cycle, using small disks with successive radii chosen by strict attraction, then on a finite initial orbit in reverse order. Take $V=\{|z|<R\}\setminus\bar U$ with $R$ large. Then $f_w^{-1}(V)$ is relatively compact in $V$ and covers $V$ without branching. For
$$
   L(z)=\sup\{|h'(0)|:h:\mathbb D\to V\text{ holomorphic},\ h(0)=z\}
$$
lifting the disks through any prescribed preimage and expanding their images by a fixed factor about that preimage gives
$$
           |f_w'(z)| L(z)\ge(1+\alpha)L(f_w(z))
                \quad(z\in f_w^{-1}(V))
$$
with $\alpha>0$ by relative compactness. This uses only that the image of each lifted disk is in $f_w^{-1}(V)$. The function $L$ is bounded above by Cauchy's estimate and below on compact subsets by small affine disks. Thus the derivatives of the iterates grow uniformly exponentially on the compact set $S$ of bounded orbits outside the basin. It has empty interior by Cauchy's estimate. On fixed small disks centered at its forward images, inverse branches of all previous iterates exist since the postcritical set is in $U$. Every concentric half disk has a fraction bounded away from zero disjoint from $S$, by compactness and empty interior. By Koebe distortion the pullbacks supply a fixed missing fraction in disks centered at the original point with radii tending to zero. There are no area density points in $S$. This proves the full area assertion, and hence convergence locally in measure of the indicators of $E_n$ to that of $K_w$ in this attracting case.

### Starting away from zero

For any fixed $k$, every root $x$ of $f_{-2}^k(x)=0$ gives a branch of $f_{c_n}^{-k}$ on a fixed disk about zero, converging there on a smaller disk with derivatives to the branch at $-2$. For $k=0$ use the identity. At these roots all shorter iterates are nonzero. Hence for all large $n$, taking the inverse branches on $|z|\le R_0/|J_n|$ with $R_0$ fixed, all the resulting points have first small index $k$. The lists for finitely many different $k$ are disjoint. By complete invariance of $K_{c_n}$ and change of variables, the total contribution of these branches through $k=K$ to $|J_n|^2 A(c_n)$ is
$$
    m(E_n\cap\{|X|\le R_0\})\sum_{k=0}^K
            \sum_{f_{-2}^k(x)=0}|(f_{-2}^k)'(x)|^{-2}+o(1).
$$
By (3) the omitted contribution is $O((2/\lambda^2)^K+R_0^{-2})$ for large fixed $R_0$, since $|J_n|\asymp\delta^{-1}$. The tail estimate matters because the sets $E_n$ as a whole can have mass going out to infinity.

For $k\ge1$ write $x=2\cos\theta$ with $\theta=(2i+1)\pi/2^{k+1}$, $0\le i<2^k$. Differentiating the cosine formula gives $|(f_{-2}^k)'(x)|=2^k/\sin\theta$. The squared sines sum to $2^{k-1}$ by the geometric series. Thus
$$
        \sum_{k\ge0}\sum_{f_{-2}^k(x)=0}|(f_{-2}^k)'(x)|^{-2}
                   =1+\sum_{k\ge1}2^{-k-1}=\frac32 .               \tag{8}
$$
Multiplying by $\lim 1/(|J_n|^2\Delta_n)=2/3$ gives exactly one. Sending $K,R_0$ to infinity proves (6). In the attracting case the same proof with a continuous test of the original point gives the weak measure limit
$$
             \frac{\mathbf1_{K_{c_n}}\,dm}{\Delta_n}
                 \longrightarrow
     \frac{2A(w)}3\sum_{k\ge0}\sum_{f_{-2}^k(x)=0}
                 |(f_{-2}^k)'(x)|^{-2}\delta_x .                    \tag{9}
$$

## 3. The upper envelope and equality

For $w\in M$ write $\psi_w(v)=v+\sum_{h\ge1} Q_h(w)v^{1-2h}$ for the normalized inverse dynamical Böttcher coordinate. By the area theorem
$$
      A(w)=1-\sum_{h\ge1}(2h-1)|Q_h(w)|^2\le 1-|w|^2/4,             \tag{10}
$$
using $Q_1(w)=-w/2$. In (6) it suffices to know $A(w)\le1$ everywhere, with equality only at zero. For $w\notin M$ we have $A(w)=0$. In fact, choose a positive Green height $t$ below the height of the escaping critical point. The bounded open set $V=\{g_w<t\}$ has $f_w^{-1}(V)$ relatively compact in $V$, and the map to $V$ is an unbranched cover. Applying the disk-lifting and density argument of §2 to $K_w$ itself proves the assertion.

Along any sequence with $A(c)/|c+2|^2$ bounded below by a positive constant, use a fixed annulus such as $1\le |c+2|/\delta\le4$ and extract a subsequence. By (4)–(5) we are on a fixed pair $j,q$ with bounded $w_n$ converging to some $w$. Then
$$
                \limsup \frac{A(c_n)}{|c_n+2|^2}
                             \le\frac{A(w)}{Tq^2}.
$$
Equality with $1/T$ requires $q=1$, $w=0$ on any subsequence approaching that value. Conversely (6) gives equality in the limit for these choices, including all the actual centers with $q=1$. This proves (1). In particular, writing $b_p^*$ for the real center on the $q=1$ branch at period $p$, the maximizing sequences are precisely those admitting periods $p\to\infty$ with
$$
                         |c-b_p^*|=o(|c+2|^2).
$$
Indeed $b_p^*$ can be defined using $n=p-1,\ j=0$ since the general fixed $j$ version is the same zero by local uniqueness. Necessity follows by taking a subsequence violating this approximation and using the extraction above. Sufficiency follows by trapping at the model $w=0$ and (5)–(6).

## 4. A distribution with a finite inversion at every positive height

For $s\ge0$ put
$$
       N(s)=m\{w\in\mathbb C:A(w)>s\}.
$$
Thus $N(s)=0$ for $s\ge1$ and $N(0)=a$ by [full attracting area](swarm/exceptional/ZeroExceptional.lean). The distribution on $M$ has no atom at any level. Indeed on each attracting component the vector $(\sqrt{2h-1}\,Q_h)_h$ is holomorphic into $\ell^2$ by its norm bound and coordinatewise holomorphy, by the Cauchy formula. Hence $A$ is real analytic there, with $\partial\bar\partial A\le-1/4$ in scalar derivative notation by the first entry. The level sets of a nonconstant real analytic function have zero area, as follows also by successive one-variable restrictions. Use countability of the components and full attracting area. All distributions used here are measurable, for instance by the closed graph of filled sets and their local boundedness.

Take $l>0$ such that neither $l$ nor $4l$ is any $u$ in §2. Define
$$
     W(s)=\lim_{n\to\infty}\int_{\{c\in M:\ l\delta<|c+2|<4l\delta\}}
           \mathbf1_{\{A(c)>s|c+2|^2\}}\frac{dm(c)}{|c+2|^4}.
$$
Then
$$
 \boxed{\displaystyle
      W(s)=\frac1{T^2}\sum_{\substack{q\ge1\\q\text{ odd}}}
                         \frac{N(Tq^2s)}{q^4},
  \qquad
      N(s)=T^2\sum_{\substack{q\ge1\\q\text{ odd}}}
                  \frac{\mu(q)}{q^4}\,W(q^2 s/T).}                  \tag{11}
$$
Here $\mu$ is the Möbius function. Both sums are finite at every $s>0$. Convergence in the definition of $W$ is uniform on $[0,\infty)$.

To see this, for each odd $q$ there is one $j$ with $l<u<4l$. For each fixed pair consider the disk $|c-b_n|\le3\Delta_n$. Within it the parameter indicators tend in $L^1$ in the $w$ coordinate to $\mathbf1_M$ by [TipMass (7)](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). On almost every $w\in M$ we have (6) and eventual membership in $M$. By (5), and the zero area of each level, the disk contribution therefore tends to $N(Tq^2s)/(T^2 q^4)$ for every $s\ge0$. For $s>0$ we can use (4) with a fixed $\eta$ depending on $s$ to reduce to finitely many disks, enlarged by a fixed factor if necessary. The same convergence holds on each enlarged disk. For $s=0$ use full attracting area and [TipMass (1)](TipMass.md). Alternatively the finite disk contributions at $s=0$ exhaust the shell limit since
$$
                  \frac1{T^2}\sum_{q\text{ odd}} q^{-4}=\frac2{27}.
$$
The limit $W$ is continuous by uniform summability and vanishes from $1/T$ on. Uniform convergence now follows from monotonicity in $s$ and a finite partition by values of the limit. The inverse formula follows by absolute convergence and summing $\mu$ over divisors.

For $\Re z\ge0$ write $I(z)=\int_{\{A>0\}} A(c)^z\,dm(c)$. Applying (11) to the corresponding measures gives
$$
 \lim_n\int_{\{c\in M:\ l\delta<|c+2|<4l\delta\}}
     \left(\frac{A(c)}{|c+2|^2}\right)^z\frac{dm(c)}{|c+2|^4}
          =\frac{(1-2^{-4-2z})\zeta(4+2z)}{T^{2+z}}I(z).          \tag{12}
$$
This uses (3) for bounded support and discards the null level at zero, which is also null for the limiting distribution. In particular the limit at $z=0$ is $2a/27$. Each integer moment $I(k)$ for $k\ge1$ is the product-measure volume of the tuples $(c,z_1,\ldots,z_k)$ with all $z_i$ in $K_c$. The normalization $m$ is used on every coordinate. The integral can be taken over all parameters, by the vanishing off $M$.

## 5. An exact calculation at the top of the distribution

There is a convergent series at small positive $t$,
$$
 \begin{aligned}
      T^2 W((1-t)/T)=N(1-t)&=\sum_{k\ge1} d_k t^k,\\
      d_1&=\frac32,\qquad d_2=-\frac{363}{245},\qquad
      d_3=\frac{76386}{1860775}.                                   \tag{13}
 \end{aligned}
$$
**All** $d_k$ are rational and can be found by finite arithmetic. No truncation of a Julia set or of the parameter exterior map is required. The same numbers give the expansion for each fixed integer $r\ge1$
$$
           I(p)=\sum_{k=1}^r \frac{d_k}{\binom{p+k}{k}}
                         +O_r(p^{-r-1})\qquad(p\to+\infty).          \tag{14}
$$
Here $p$ can be real, with the binomial defined by the product. In particular $pI(p)\to 3/2$.

To prove this, put $x=v^{-2}$ and expand about the dynamical map at zero,
$$
        \frac{\psi_w(v)}v=1-\sum_{i\ge1}w^i R_i(x).
$$
The identity $\psi_w(v^2)=\psi_w(v)^2+w$ gives
$$
       2R_i(x)=R_i(x^2)+\mathbf1_{\{i=1\}}x+
                        \sum_{0<j<i}R_j(x)R_{i-j}(x).              \tag{15}
$$
All these series have zero constant term and nonnegative rational coefficients by the recursion. Define a convergent germ
$$
 H(y,z)=\sum_{i,j\ge1} H_{i-1,j-1} y^{i-1}z^{j-1},\qquad
 H_{i-1,j-1}=\sum_{b\ge1}(2b-1)([x^b]R_i)([x^b]R_j).
$$
Its convergence near zero follows from the norm-convergent Taylor expansion of the vector in §4 on a small disk in the main component. By (10),
$$
                    1-A(w)=|w|^2 H(w,\bar w).
$$
We have $H_{00}=2/3$, $H_{01}=H_{10}=2/7$ and $H_{11}=254/315$.

For small $t$ all points with $A(w)>1-t$ have $|w|<2\sqrt t$. In this disk $1-A(w)$ increases strictly along every radius away from zero by the positive constant $H_{00}$. Write $w=\rho e^{i\theta}$ and solve
$$
             \sqrt t=\rho H(\rho e^{i\theta},\rho e^{-i\theta})^{1/2}
$$
near zero. There is a common positive radius of convergence for the local inverses by compactness in $\theta$. The angular mean of $\rho^2$ at this level is the required normalized area. In the Lagrange inversion formula at order $b$ in $\sqrt t$, the factor is $2/b$ times the coefficient of $\rho^{b-2}$ in $H^{-b/2}$ along the given radius. Averaging kills the odd orders and gives
$$
              \boxed{\displaystyle d_k=\frac1k
                           [y^{k-1}z^{k-1}] H(y,z)^{-k}.}           \tag{16}
$$
Only $q=1$ survives in (11) near this upper endpoint. For (14), use
$I(p)=p\int_0^1(1-t)^{p-1}N(1-t)\,dt$.
The remainder after $r$ terms is bounded in absolute value by $C_r t^{r+1}$ throughout the unit interval by local convergence and boundedness, and the beta integrals give (14).

### Finite evaluation of the infinite Gram sums

For any finite list $u$ of positive integers write $R_u$ for the product of the indicated $R_i$, with empty product one. By (15), in finitely many steps we can write
$$
                     R_u(x)=\sum_{b,U} a_u(b,U)x^b R_U(x^2).
$$
Every term is obtained by either delaying a factor into $R_i(x^2)$, using the $x$ term for an index one, or splitting a factor into two positive smaller indices and continuing at the same scale. Write $|u|$ for the sum of the indices, $\ell(u)$ for their count. Then $b+|U|=|u|$, and when $b=0$ we have $\ell(U)\ge\ell(u)$, with equality only for delaying every factor. The lists can be sorted.

For lists $u,v$ and an integer offset $h$, compute the pair
$$
 (C,E)_{u,v,h}=\sum_{m=n+h,\ m,n\ge0}
                ([x^n]R_u)([x^m]R_v)\,(1,n).
$$
Taking the expansions on both sides gives a finite transition. For choices $(b,U),(d,V)$ retain only integral $h'=(h+b-d)/2$. If the child pair is $(C',E')_{U,V,h'}$, add
$$
                   a_u(b,U)a_v(d,V)(C',\,b C'+2E').
$$
With both lists empty use $(\mathbf1_{h=0},0)$. With only $u$ empty and $h\le0$ or only $v$ empty and $h\ge0$ the answer is zero.

The total index sum decreases unless $b=d=0$. When it is unchanged the total count increases except when every factor is delayed. In that case $|h|$ decreases unless $h=0$. Thus the only cycles are repetitions of one unchanged state at zero offset with both lists nonempty. For $l=\ell(u)+\ell(v)$ the self contributions multiply $C$ by $2^{-l}$ and $E$ by $2^{1-l}$. Both are at most $1/2$. Summing the consecutive repetitions by the geometric formula is justified directly by nonnegativity. Each contributing pair of finite degrees is produced by finite expansions, since each delay doubles the positive minimum degree of the delayed factor. Induction then gives finiteness and rationality at all states. Offsets are bounded throughout by the maximum of the starting absolute offset and starting total index sum.

Now $H_{i-1,j-1}=2E-C$ at $(u,v,h)=((i),(j),0)$. In particular only powers of two and factors $2^l-1$ with $l\le i+j$ are needed in its denominator. The [rational checker](check_filled_tip.py) implements these transitions and (16).

## 6. What is lost by looking only at the maximum

For the complete distribution we still need an independent evaluation of $N(0)$. The same issue persists even with the entire germ (13), every term of (14), the scale equations (11)–(12), and finitely many given $I(p)$ for positive real $p$. Here is one way to check which information these statements use. We allow weights on parameter space only, keeping the quadratic maps, filled areas and individual estimates (1)–(10) unchanged.

Fix a small disk $B$ in the period-two component with closure disjoint from zero and the tip. Allow a bounded weight function on $B$ to be repeated **identically** inside every sufficiently late returning family. More precisely, take the affine maps
$$
       L_{N,q}(w)=b_{N,q}+\Delta_{N,q}w,\qquad q>0\text{ odd},\quad N\ge N_q ,
$$
where these are the centers and scales at $n=N,j=0$. The images of the closed disk of radius three may be made disjoint and contained in an arbitrarily small neighborhood of $-2$, avoiding $\bar B$. Indeed for each fixed $q$, distances to the tip are asymptotic to $Tq^2 4^{-N}$ and the radii are $O_q(16^{-N})$. Within any finite list the ratios of distinct leading distances are separated from one by oddness and the discreteness of powers of four. Add one $q$ at a time, starting sufficiently late also to miss the finitely many earlier disks preceding this separation. None of their closures contain the tip.

Assign a bounded weight $h$ on $B$, repeat it by pullback on every finite word image of $B$, and use weight one elsewhere. The images are disjoint by the first different letter and separation of $B$ from all first images. Write $H_*$ for this parameter weight. Then $H_*(L_{N,q}w)=H_*(w)$ for $|w|\le3$. This exact equality works for every fixed $j,q$ in §2 for all sufficiently large $n$, by using $N=n+j$. Hence the proof of (11)–(12) works unchanged after weighting both the parameter integrals and their model integrals by $H_*$, with the zero-level identity obtained by exhaustion using the original unweighted bound on the discarded mass. Equations (13)–(14) are unchanged since $H_*$ equals one near zero and (10) separates all other points from the maximum.

To preserve prescribed moments $I(p_i)$ for distinct $p_i>0$ as well, use two nonnegative bounded weights. The difference can be any sufficiently small bounded function on $B$ repeated as above. The response of $I(p)$ to such a difference on $B$ has density
$$
         F_p(w)=A(w)^p+\sum_{L\ne\mathrm{id}} |L'|^2 A(Lw)^p
$$
over all nonempty finite words. For $p=0$ use the positive-area indicators. The sum is uniformly arbitrarily small, by taking the neighborhood of the tip small so that the first-level squared scales have small sum, and then using a geometric series. On $B$, the functions $1,A^{p_1},\ldots,A^{p_j}$ are linearly independent since $A$ is positive, continuous and nonconstant there and the distinct exponentials in $\log A$ are independent on any interval. Their Gram determinant is therefore strictly positive, and remains so for $F_0,F_{p_1},\ldots,F_{p_j}$ with sufficiently late starts. Subtract the orthogonal projection of $F_0$ onto the span of the other functions. The bounded nonzero residual, scaled down, gives the desired difference by taking weights on either side of $1/2$ on $B$. The zero moments differ.

These weighted tests omit the requirement that the full parameter region have density one everywhere on $M$. They explain why neither the conversion at the tip nor the rational expansion at the maximum has yet given the unweighted value. The calculation does not exclude a finite expression using other properties of the full dynamics.
