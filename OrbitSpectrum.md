# Polynomial upper gaps for the quadratic Thurston operator

Informal proof for review, 29 December 2026. We estimate the inverse of a finite matrix acting on the poles of a critical orbit. Section 7 uses this to bound cancellation throughout the unit disk, a step needed in [the reduction of the area sum](SparsePeriods.md). Additional poles on arbitrary repelling cycles are treated separately by a hyperbolic covering argument.

Let $f(z)=z^2+c$ with $0$ of exact period $n$, and put $P=\{x_i=f^i(0):0\le i<n\}$. Write $g=g_c$ for the dynamical Green function, $g(f(z))=2g(z)$. For a coefficient $Q(z)$ of a quadratic differential $Q(z)\,dz^2$ the pushforward is
$$
      f_*Q(w)=\sum_{f(z)=w}\frac{Q(z)}{f'(z)^2}.
$$
For fixed sufficiently large absolute $B$, let $\|Q\|_B=\int_{\{g<B\}}|Q|\,dA$, and set
$$
        \mathcal V_P=\left\{\sum_{p\in P}\frac{q_p}{z-p}\right\}.
$$
This is slightly larger than the simple-pole sphere space with poles contained in $P\cup\{\infty\}$, because it imposes no moment restrictions at infinity.

**Results.** For every $\delta>0$ there is $b_\delta>0$ independent of $n,c$ such that
$$
 \boxed{\displaystyle
  \|(I-t f_*)Q\|_B\ge b_\delta n^{-10-\delta}\|Q\|_B,\qquad
     |t|\le1+b_\delta n^{-10-\delta},\quad Q\in\mathcal V_P.}         \tag{1}
$$
In particular the postcritical eigenvalues stay at least $c_\delta n^{-10-\delta}$ below unit modulus. For every periodic orbit disjoint from $P\cup\{\infty\}$ of period $l$, its multiplier $\mu$ satisfies
$$
 \boxed{\displaystyle
     |\mu|^{1/l}\ge 1+\frac{c_0}{n^3\log(2n)}.}                       \tag{2}
$$
Thus the upper eigenvalue gap of order $n^{-10-\delta}$ holds also for the pushforward on **all** meromorphic quadratic differentials on the sphere with at most simple poles. Formula (1) for an approximate eigenvector is asserted only on $\mathcal V_P$. The full simple-pole space has unboundedly many possible poles.

## 1. Scope and prior work

[Buff, Epstein and Koch, *Eigenvalues of the Thurston operator*](https://doi.org/10.1112/topo.12145) give a strict upper bound of one and a uniform lower bound of $1/(4D)$ in degree $D$ for the nonzero eigenvalues in the unicritical periodic setting. Their [author manuscript, introduction and Theorem 1](https://www.math.univ-toulouse.fr/~buff/Preprints/Eigenvalues/eigenvalues.pdf#page=2) separates the postcritical spectrum $\Sigma_f$ from the quotient spectrum $\Lambda_f$ involving inverse normalized periodic multipliers. The latter is addressed by (2).

## 2. Inner annuli and the cost of moving poles

Normalize $\|Q\|_B=1$. Write $d=\|(I-t f_*)Q\|_B$ and $a=(|t|-1)_+$. For any measurable $E\subset\{g<B\}$ and integer $l\ge1$,
$$
   \int_E |Q|\le |t|^l\int_{f^{-l}E}|Q|
                           +d\sum_{j<l}|t|^j .                      \tag{3}
$$
This follows by telescoping and the area change under $f$, since all inverse images stay in $\{g<B\}$. For $la\le1$ the right side is at most $\int_{f^{-l}E}|Q|+C l(d+a)$.

The immediate basins $U_i$ about $x_i$ are disjoint simply connected disks. The return map $f^n:U_i\to U_i$ is proper of degree two with a critical fixed point at $x_i$. Indeed the maps between these periodic components are proper, the only finite critical point is encountered once, and the components are simply connected. The latter fact also follows by applying the maximum principle to $f^{kn}-x_i$ on each closed Jordan disk bounded by a curve in $U_i$. A Riemann chart $\varphi_i:\mathbb D\to U_i$ centered at $x_i$ conjugates the return to $\zeta^2$ up to rotation, by the degree-two disk map and its double zero at zero. Choose the rotation to obtain exact squaring. Set $\rho_i=|\varphi_i'(0)|$.

Let $V(r)$ be the union of the images $\varphi_i(D(0,r))$ over all phases $i$. Use (3) with $l=n$ and $E=\{g<B\}\setminus V(1/4)$. Its inverse image avoids $V(1/2)$, so
$$
        \int_{V(1/2)\setminus V(1/4)}|Q|\le Cn(d+a).
$$
Pulling back $Q$ by $\varphi_i$ gives a quadratic coefficient with a simple-pole term $q_{x_i}\varphi_i'(0)/\zeta$. On each circle its absolute integral in arc length is at least $2\pi|q_{x_i}|\rho_i$ by that Laurent coefficient. Hence
$$
                  \sum_i |q_{x_i}|\rho_i\le Cn(d+a).                \tag{4}
$$
All phases were handled in one application. There is no extra factor of $n$.

The quadratic term of $f^n(x_i+u)-x_i$ has modulus $\rho_i^{-1}$. It is a product of at most $2(n-1)$ factors of modulus at most four. The derivatives on the path from $x_i$ to zero enter twice, and those from $c$ back to $x_i$ enter once. Thus
$$
              4^{-2(n-1)}\le\rho_i\le 2,\qquad
              D(x_i,\rho_i/4)\subset U_i .                         \tag{5}
$$
The upper bound follows from $U_i\subset D(0,2)$ and Schwarz–Pick, the disk inclusion from Koebe. The leading coefficient at $x_i$ of $f^{kn}-x_i$ has order $2^k$ and modulus $\rho_i^{1-2^k}$. By Cauchy's estimate on the circle of radius $2\rho_i$ the maximum of $|f^{kn}-x_i|$ there is at least $\rho_i\,2^{2^k}$. Choose $k=\lceil\log_2(C_1 n)\rceil$ with large absolute $C_1$. The maximum is then high enough to ensure $g(f^{kn}(p_i))\ge1$ at a circle point $p_i$, using the uniform bound on $g-\log^+|z|$. This gives
$$
             |p_i-x_i|=2\rho_i,\qquad g(p_i)\ge h=2^{-N},
             \qquad N=kn=O(n\log(2n)).                              \tag{6}
$$
The moved points may have overlapping circles and may belong to different orbits.

Let $R=\sum q_{x_i}/(z-p_i)$. For a fixed bounded disk, the $L^1$ cost of moving a Cauchy pole a distance $r\le4$ in a bounded region is $O(r(1+\log^+(1/r)))$. Integrate each term directly within $2r$ of the first pole, and bound the difference by $Cr/|z-x_i|^2$ outside. Thus (4)–(5) give
$$
                     \|Q-R\|_B\lesssim n^2(d+a).                    \tag{7}
$$
There is no need to estimate this cost at infinity, where moving the poles might violate the original moment conditions.

## 3. Exterior propagation with an explicit exponent

The interpolation argument from [MarkedEscape §4, (12)](MarkedEscape.md#proof-of-12) applies to **arbitrary** $n$ poles of height at least $h$ in (6). Here is a version with its powers tracked. Let $\eta$ be the fraction of the mass $\|R\|_B$ in $h/3<g<B$, and assume $R\ne0$. For every $\delta>0$ and large $n$,
$$
                  \eta\ge c_\delta n^{-8-\delta}.                  \tag{8}
$$

Normalize $\|R\|_B=1$ in this section. Let $\Omega=\{g<3h/4\}$ and $D(z)=\min(1,\min_i|z-p_i|)$. This is a smooth Jordan disk since the Julia set is connected and the exterior has a Böttcher coordinate. On its closure $D(z)\ge e^{-C N}$. Indeed iterate $N+C_2$ times, after which the heights differ by at least $2^{C_2}/4$. A large fixed $C_2$ guarantees that the images are more than one apart. The relevant orbit of $z$ stays in an absolute bounded disk throughout. An initially smaller separation than $C_3^{-N-C_2}$ would keep the orbits within one, by the difference of squares. Consequently
$$
                       \int_\Omega D(z)^{-2}dA\lesssim n N.           \tag{9}
$$
Use a fixed $B$ containing the closed two-neighborhood of $\Omega$ in $g<B$.

At $z\in\partial\Omega$ put $r=D(z)$ and $U(\zeta)=r^2R(z+r\zeta/2)$. This is analytic and uniformly bounded in the disk by submean on smaller disks in the original plane, using the normalization. Fix a small $\gamma>0$, let $s=N^{-\gamma}$ and take a sufficiently large **fixed** integer $m=m(\gamma)$. Use $m$ equally spaced radii between $rs/32$ and $rs/16$ about $z$. Each circle contains a point of $g\ge3h/4$ by subharmonicity. At each point grow concentric disks in $C_4 N$ equal radial increments up to $rs/(256m)$. Some step has maximum at most twice the preceding maximum $M$, since $g<B$. On a disk of one step radius centered at a maximizing point from the preceding disk the mean is at least $M$ and the maximum at most $2M$. Thus on at least a third of the disk $g\ge M/2>h/3$.

Each original radius therefore gives a sample $\zeta_j$ with $|\zeta_j|\le s/4$, $|\zeta_j-\zeta_l|\gtrsim_m s$ for distinct indices and
$$
                  |U(\zeta_j)|\lesssim_m N^{2+2\gamma}\eta .
$$
This uses only the just-proved area $\gtrsim_m (rs/N)^2$. The sum of absolute Lagrange interpolation weights at zero is bounded in terms of $m$. The remainder using the circle of radius $3/4$ is $O_m(s^m)$ by the product of the node radii divided by their distances from that circle. Choose $m\gamma\ge20$. Thus
$$
      D(z)^2|R(z)|\lesssim_\gamma
                N^{2+2\gamma}\eta+N^{-20}=:H,\qquad z\in\partial\Omega.     \tag{10}
$$

For $w\in\Omega$ use a disk map $\psi$ with $\psi(0)=w$. The functions $K_i=(w-p_i)/(\psi-p_i)$ are univalent, zero-free, normalized by $K_i(0)=1$. For every $0<b<1/2$, their $b$-power means on the boundary circle are uniformly bounded by a constant depending only on $b$. One direct proof is as follows. Koebe quarter gives $|K_i'(0)|\le4$, hence growth gives $|K_i(\zeta)|\lesssim(1-|\zeta|)^{-2}$. The same argument bounds $1/K_i$. In the disk Green formula for $|K_i|^b$, the area integrand up to a constant is $|K_i|^{b-2}|K_i'|^2\log(1/|\zeta|)$. On the half disk the estimates for both functions and the Cauchy estimate suffice. Outside it the logarithm is at most $C\min(1,|K_i|^{-1/2})$. Change variables by injectivity, giving an upper bound by a constant times the plane integral of $|u|^{b-2}\min(1,|u|^{-1/2})$, finite precisely for this range. Each individual map extends continuously to the circle.

On the boundary $(D(w)/D(\psi(\zeta)))^b\le1+\sum_i |K_i(\zeta)|^b$. Apply the submean inequality to $|R\circ\psi|^{b/2}$ and (10), obtaining
$$
                      |R(w)|\lesssim_{\gamma,b} H n^{2/b}D(w)^{-2}.
$$
By (9), $1\le\eta+C_{\gamma,b}n^{1+2/b}N H$. Since $N=O(n\log(2n))$, choosing $\gamma$ sufficiently small and $b$ sufficiently close to $1/2$ gives (8).

## 4. Resolvent and the postcritical spectral bound

Apply (3) with $E=\{g<B\}$ and $l=N+C_5$, with $B/2^{C_5}<1/3$. The mass of $Q$ in $h/3<g<B$ is at most $Cl(d+a)$ when $la\le1$. Under the contrary assumption $d+a\ll n^{-10-\delta}$, (7) gives $\|R\|_B\ge1/2$ and $\eta\lesssim n^2(d+a)$. This contradicts (8) after fixing the small constant in (1). For any finite list of smaller periods there are only finitely many centers. On $\mathcal V_P$ every nonzero coefficient loses a positive amount of norm under $f_*$, since the inverse image of $\{g<B\}$ is $\{g<B/2\}$ and a nonzero rational coefficient has positive mass in the intervening ring. Finite-dimensional compactness gives a uniform positive margin for the remaining finite list. This proves (1). Applying it with $t=1/\lambda$ proves the postcritical eigenvalue statement.

## 5. Repelling multiplier bound by a lifted winding argument

Assume $n\ge2$. Let $X=\mathbb C\setminus P$, with the complete curvature $-1$ hyperbolic metric $\lambda_X|dz|$. Its area is $2\pi(n-1)$ by Gauss–Bonnet for the sphere with $n+1$ punctures. The area formula can also be seen by an ideal triangulation into $2(n-1)$ hyperbolic triangles. I claim that for $m=\lceil C_6 n\log(2n)\rceil$,
$$
 \boxed{\displaystyle
   \frac{\lambda_X(f^m(z))\,|(f^m)'(z)|}{\lambda_X(z)}
               \ge1+c_1 n^{-2}\qquad (z\in J(f)).}                \tag{11}
$$
In fact the proof needs only that $f^m(z)$ remains in the filled Julia set outside all the immediate basin disks in (5), and that $z\notin f^{-m}(P)$.

Fix such $z$ and let $\pi_X:\mathbb D\to X$ be the universal covering centered at $z$. Put $R_0=\log(4n)$. The hyperbolic disk of radius $R_0$ has area $2\pi(\cosh R_0-1)>2\pi(n-1)$. Thus two distinct points in this open disk have the same projection. Join them by a hyperbolic geodesic segment, contained in the disk by convexity. On this compact segment choose a repeated pair of projected values with the smallest positive separation along the segment. Such a pair exists because the projected curve is locally one-to-one and compactness gives a positive minimum gap for any repetition. The subarc projects to a simple closed curve $\Gamma$. It is nontrivial in $X$ because its lift has distinct endpoints. By the Jordan theorem the bounded side contains at least one $p_0\in P$.

Suppose for a contradiction that $f^m\circ\pi_X$ avoids $P$ on the hyperbolic disk of radius $R_0+1$. The image of $\Gamma$ avoids $p=f^m(p_0)$, and its winding about $p$ has absolute value at least
$$
                            2^{\lfloor m/n\rfloor}
$$
by the argument principle. Indeed the polynomial has no finite poles, all zeros inside contribute with the same sign, and the ramification order of $f^m$ at $p_0$ is at least this large by its periodic visits to zero. This remains true if $\Gamma$ is not smooth at the identified endpoints, as it is piecewise smooth and simple.

On the larger disk take a holomorphic logarithm
$$
                   H=\log\frac{f^m\circ\pi_X-p}{q-p}
$$
for any other $q\in P$. Its values avoid $2\pi i\mathbb Z$. At its center, $|\Re H(0)|\le Cn$ by (5). The two different immediate basins contain disjoint disks, posts have modulus at most two, and $f^m(z)$ is outside all those disks. The oscillation of $H$ between the two endpoints of the lifting subarc is at least $2\pi\,2^{\lfloor m/n\rfloor}$.

Here is a uniform elementary upper bound for this oscillation. For every holomorphic $H$ omitting $2\pi i\mathbb Z$ on a hyperbolic disk with its **own** complete hyperbolic metric $ds$,
$$
                   |dH|\le C(1+|\Re H|)\,ds .                      \tag{12}
$$
It suffices to check at zero on the unit disk, by conformal change of coordinates. Subtract an integer multiple of $2\pi i$ so the imaginary part at zero belongs to $[-\pi,\pi]$, and divide by the positive integer $\lceil1+|\Re H(0)|\rceil$. The resulting holomorphic function omits both $0$ and $2\pi i$ and has bounded value at zero. Such functions have uniformly bounded derivative at zero by Montel's theorem since any subsequential spherical limit with finite central value is locally bounded in a smaller disk about zero. Undoing the normalization proves (12).

The distance from zero to any point of the radius-$R_0$ disk in the intrinsic metric of the radius-$(R_0+1)$ disk is at most $R_0+C_7$. Indeed putting $r=\tanh(R_0/2)$ and $s=\tanh((R_0+1)/2)$ gives $\log((s+r)/(s-r))\le R_0+C_7$. Integrate (12) radially to bound
$$
           |H(\zeta)-H(0)|\le C(1+|\Re H(0)|)\exp(C(R_0+C_7))
                        \le C' n^{C_8}.
$$
This contradicts the winding estimate once $C_6$ is sufficiently large. Hence a point of $f^{-m}(P)\setminus P$ has a lift $a$ with $0<|a|\le s$ in the larger disk.

The map $f^m:X_m=\mathbb C\setminus f^{-m}(P)\to X$ is an unbranched covering since all finite critical values lie in $P$. The restriction of $\pi_X$ to $\pi_X^{-1}(X_m)$ is also a covering onto $X_m$ (use the component of zero). By monotonicity of the complete hyperbolic density,
$$
 \begin{aligned}
 \frac{\lambda_X(f^m(z))|(f^m)'(z)|}{\lambda_X(z)}
    &=\frac{\lambda_{X_m}(z)}{\lambda_X(z)}
    \ge\frac{\lambda_{\mathbb D\setminus\{a\}}(0)}
             {\lambda_{\mathbb D}(0)}\\
    &=\frac{1-|a|^2}{2|a|\log(1/|a|)}
          =\frac{\sinh(\log(1/|a|))}{\log(1/|a|)}
       \ge 1+\frac{c_1}{n^2}.
 \end{aligned}                                                       \tag{13}
$$
The equality uses the punctured unit disk density $1/(|u|\log(1/|u|))$ and a disk automorphism. For the last inequality $\log(1/|a|)\ge\log(1/s)\gtrsim e^{-R_0}$ suffices. This proves (11).

Take the product of (11) over every point of an $l$-cycle disjoint from $P$ and infinity. Such a cycle is contained in the filled Julia set and misses all immediate basins, so the proof of (11) applies even without first identifying repulsion. The hyperbolic densities cancel by permutation of the cycle, and every one-step derivative enters exactly $m$ times. Thus
$$
                   |\mu|^m\ge(1+c_1 n^{-2})^l ,
$$
which implies (2). For $n=1$, $f(z)=z^2$ and the normalized multiplier of every such cycle is two.

## 6. Passage to all meromorphic simple-pole differentials

Suppose $f_*Q=\lambda Q$, $\lambda\ne0$, with $Q$ a meromorphic quadratic differential on the sphere having at most simple poles. If there are no poles outside the postcritical set, (1) applies. Otherwise let $E$ be the nonempty finite set of additional poles. Every $y\in E$ must be the image of some $x\in E$ because $y$ is not a critical value and postcritical poles map to postcritical points. Finiteness forces $f$ to permute $E$, without collisions. At each $y=f(x)$ in this set the leading coefficient relation reads
$$
                   \lambda q_y=q_x/f'(x).
$$
Multiply around its cycle to get $\lambda^l=1/\mu$. Thus (2) proves the full eigenvalue statement without invoking a spectrum decomposition theorem. Nothing here bounds the resolvent on the space of all simple-pole differentials in a norm independent of their extra poles.

## 7. Transversality at every center

The postcritical inverse estimate is uniform in the phase of $t$, even just outside the closed unit disk. The transversality polynomial
$$
      \tau_n(t)=1+\sum_{j=1}^{n-1}
                \frac{t^j}{\prod_{l=1}^j 2x_l}
$$
has no zero in $|t|\le1+b_\delta n^{-10-\delta}$. Indeed for
$$
      Q_t(z)=\sum_{j=0}^{n-1}
          \frac{t^j}{\prod_{l=1}^j 2x_l}\frac1{z-x_{j+1}},
           \qquad x_n=0,
$$
one has $(I-tf_*)Q_t=\tau_n(t)/(z-x_1)$ by the two inverse branches of $f$, using $f_*((z-0)^{-1})=0$. For $n=1$ the same formula has $\tau_1=1$. All poles at the finite cycle are distinct. This also gives $\|Q_t\|_B\lesssim_\delta n^{10+\delta}|\tau_n(t)|$ on that disk.

We show that for some absolute $a_0,C>0$,
$$
 \boxed{\displaystyle
    \exp(-C\sqrt{n\log(2n)})\le|\tau_n(t)|\le C n^4
              \qquad (|t|\le 1+a_0 n^{-11}).}                       \tag{14}
$$
The [cubic estimate in Lean](Cubic.md) gives the upper bound since there is no attracting cycle of period less than $n$. For the other side we adapt [the residue extraction on an escaping orbit](MarkedStability.md#a-reciprocal-series-on-the-exterior). Work with (1) at $\delta=1$ and take $a_0$ so small that all the zeros of $\tau_n$ have modulus greater than $1+4a_0 n^{-11}$. We may take $0<a_0<1/8$.

For $1\le k<n$ we have $|f^k(0)|\ge c_* 6^{-k}$ with an absolute $c_*>0$. Otherwise the disk of radius $2c_* 6^{-k}$ about zero maps strictly inside itself under $f^k$, contradicting exact period by Schwarz–Pick. Indeed the first displacement from $f(0)$ is bounded by the squared radius, and the remaining steps cost at most five each while the displacement stays below one.

Set $L=\sqrt{n\log(2n)}$, $R=e^{-L}$. For large $n$ choose an interval of radii of length at least $R/(2n+2)$ in $[R,2R]$ about $x_1$ containing no pole on the corresponding circles. Write $J$ for the indices $j=0,\ldots,n-1$ with $x_{j+1}$ inside. Then $0\in J$, and if $j<l$ are in $J$, comparison of the two orbit segments starting at $x_{j+1}$ and $x_1$ gives, with $k=l-j$,
$$
     c_*^2 6^{-2k}\le |f^k(0)|^2
       =|f^k(x_1)-x_1|
       \le 2(4^k+1)R .
$$
Thus $k\gtrsim L$ and $|J|\lesssim 1+n/L$. Write $D_j=\prod_{l=1}^j2x_l$, with $D_0=1$. Integrating $Q_t$ on these circles and averaging the absolute bound in the radius gives
$$
       \left|\sum_{j\in J}\frac{t^j}{D_j}\right|
            \le C n^{12} e^L |\tau_n(t)|,\qquad |t|\le1+2a_0 n^{-11}.
                                                                    \tag{15}
$$

Take $b=a_0/(8n^{14})$, $Ep(t)=p(e^bt)$. Apply
$\prod_{j\in J,\,j>0}(E-e^{bj})$ to the polynomial on the left of (15), before taking the modulus. Only the constant term survives, with absolute value at least $b^{|J|-1}$. The operator has coefficient sum in absolute value at most $3^{|J|-1}$. For every $|t|\le1+a_0 n^{-11}$ at least one $t'=e^{lb}t$, $0\le l<|J|$, therefore satisfies
$$
         |\tau_n(t')|\ge (b/3)^{|J|-1}e^{-L}/(C n^{12})
                                  \ge e^{-C' L}.
$$
Here $|t'-t|\le a_0 n^{-13}$. In the product of linear factors of $\tau_n$ the absolute ratio at $t'$ and $t$ for each factor is at most $1+1/n^2$, by the zero exclusion. There are fewer than $n$ factors. This proves (14), increasing $C$ for finitely many small periods.

For example, for every integer $l\ge0$ Cauchy's formula gives
$$
       \left|[t^l]\frac1{\tau_n(t)}\right|
         \le \exp\left(C\sqrt{n\log(2n)}-c_2 l/n^{11}\right).
$$
At $t=1$ the issue was the possibility of very strong cancellation in the parameter derivative. Since $\partial_c f_c^n(0)=D_{n-1}\tau_n(1)$, (14) excludes exponential loss there even for a single exceptional center. It does not evaluate the weighted sum of the reciprocals.
