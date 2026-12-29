# Tangents and velocity moments under complex heat flow

Informal proof, 28 December 2026. We use the [close pair bounds](HeatPairs.md) to identify the part of the limiting root measure on curves, including its orientation. The main expressions are (17) for the two angular moments, (19) for the area and (20) for all microscopic directions. The estimates below are independent of the initial support radius. The continuum conclusions require a weak limit at almost every time and a common spatial bound on compact time sets. The precursor for the logarithmic estimate and collision law is [Schubr §§3–4](https://research.luminaryoddities.org/LO-2026-0737/v/1/read). For the classical identity for the squared norm compare [Tolsa and Verdera, Theorem 2](https://mat.uab.cat/~xtolsa/xv2.pdf). I give a direct proof, including the complex identity and a pointwise strengthening. Density in this note is mass per unit length, with a factor $2$ in the denominator of the disk ratio.

## 1. The two scale identities

For any monic degree $n\ge2$ polynomial $P$, let $x_i$ be the roots of $\exp(-t\partial_X^2/(2n))P$ and use
$$
 v_i=x_i'=\frac1n\sum_{j\ne i}\frac1{x_i-x_j},\qquad
 d_{ij}=x_i-x_j,\qquad J_n(t)=\frac1n\sum |x_i|^2 .
$$
Write $dA$ for Lebesgue area and use $\Delta=4\partial\bar\partial$. Outside finitely many times the roots are simple. Near any collision the roots have convergent expansions in the square root of $t-t_0$ with distinct leading Hermite terms inside a cluster. At infinity $x_i=\sqrt t(h_i+O(t^{-1/2}))$ with $h_i$ distinct Hermite zeros. These assertions follow by the heat semigroup and the simple root theorem after scaling. They suffice throughout to work off the branch points and extend the symmetric identities distributionally.

Symmetrization gives
$$
 \partial J_n=\frac1{n^2}\sum_{i<j}\frac{\bar d_{ij}}{d_{ij}},\qquad
 \Delta J_n=\frac4n\sum_i |v_i|^2 .
$$
In particular $|\nabla J_n|\le1$. The second equation has no atoms by boundedness of the gradient. For any time disk $B_\rho$ of radius $\rho$,
$$
 \frac1{n^2}\int_{B_\rho}\sum_{i<j}|d'_{ij}|^2 dA
 =\frac1n\int_{B_\rho}\sum_i |v_i|^2 dA \le \frac{\pi\rho}2 .      \tag{1}
$$
Use the vanishing sum of velocities and the boundary integral on circles of regular radii.

A second, global identity is
$$
 \int_{\mathbb C}\sum_{i<j}|d'_{ij}/d_{ij}|^2 H(|d_{ij}|)\,dA
     =\pi\binom n2\int_0^\infty H(s)\frac{ds}{s}                     \tag{2}
$$
for any nonnegative Borel $H$. Indeed the monic polynomial in $u$ given by $\prod_{i<j}(u-d_{ij}^2)$ has polynomial coefficients in $t$. For fixed $u$ it has degree $\binom n2$ in $t$ by the expansion at infinity, with nonzero leading coefficient independent of $u$. Thus the maps $t\mapsto d_{ij}^2$ together cover the $u$-plane with precisely this degree counting sheets with multiplicity. To justify this even for repeated differences, restrict to ordinary sheets and remove critical values, branch values and the values over exceptional times. These are null sets, since none of the analytic branches are constant by continuation to infinity. Each preimage contributes the local number of factors vanishing, by the nonzero derivative. The area formula and $|d'/d|^2=|(d^2)'|^2/(4|u|^2)$ give (2). In particular
$$
 \int_{\mathbb C}\sum_{i<j:\,|d_{ij}|\le r} |d_{ij}'|^2 dA
       =\frac{\pi r^2}{2}\binom n2.                                  \tag{3}
$$


## 2. Estimates used below

For each $i$ let $n_i(r)$ count the other roots within $r$ of $x_i$. We restate the local estimates proved in [HeatPairs §§2–3](HeatPairs.md), now with ordinary area and after rescaling the time disk.
$$
 \boxed{\displaystyle
 \int_{B_\rho}\frac1{n^3}\sum_i n_i(r)^2\,dA\lesssim \rho r^2,
 \qquad
 \int_{B_\rho}\frac1{n^2}\sum_i n_i(r)\,dA\lesssim \rho^{3/2}r.}       \tag{4}
$$
The same dyadic argument with (2) now gives
$$
 \boxed{\displaystyle
 \int_{B_\rho}\frac1{n^2}\sum_{\substack{i\ne j\\ |d_{ij}|\le r}}
             \left|\frac{v_i-v_j}{d_{ij}}\right| dA
        \lesssim \min(\rho,\rho^{3/4}\sqrt r).}                       \tag{5}
$$
Integrating (4) in $dr/r$ up to $\eta$ bounds the normalized close-pair $\log^+(\eta/|d|)$ integral by $O(\rho^{3/2}\eta)$.


The overall bound in (5) follows from the small-distance bound up to radius $\sqrt\rho$ and from (1) beyond that radius.

## 3. The spacetime limit

Suppose the empirical laws $\mu_{n,t}$ converge to $\mu_t$ at almost every time and the roots are bounded uniformly on compact time sets. By (4) the limit has no atoms and finite logarithmic energy at almost every time. The vector measures $n^{-1}\sum_i v_i\delta_{x_i}dA(t)$ admit local weak limits $v(x,t)d\mu_t(x)dA(t)$ with $L^2$ control by (1) and duality. At almost every fixed time the limit is uniquely specified by
$$
  \int v(x) f(x)\,d\mu(x)
    =\frac12\iint\frac{f(x)-f(y)}{x-y}\,d\mu(x)d\mu(y) .              \tag{6}
$$
Take a countable dense set of smooth tests in the $C^1$ norm on spatial compacta and use symmetrization. The diagonal causes no difficulty by nonatomicity. This also gives full weak convergence, without selecting a further subsequence.

For kernels continuous and bounded off a fixed neighborhood of the diagonal, one may also pass linear terms in $v_i$ against pairs. Indeed for a continuous compactly supported test $K(x,y,t)$, the inner integral $\int K(x,y,t)d\mu_{n,t}(y)$ converges uniformly in $x$ at almost every $t$, hence in $L^2(dA(t);C_x)$ by dominated convergence. The limit test can be approximated in that same norm by continuous tests. Bounds (1) then justify passage. By duality for the total variation and (5), the function
$$
 L(x)=\int\frac{|v(x)-v(y)|}{|x-y|}\,d\mu(y)
$$
is in $L^1(d\mu_t dA(t))$ locally in time, with the same estimates as (5), allowing an arbitrarily small enlargement of the cutoff. Therefore the signed velocity pair integrals with denominators $x-y$ or $\overline{x-y}$ pass to the limit even without a cutoff.

Total Menger curvature $c^2(\mu)=\iiint R(x,y,z)^{-2}d\mu^3$ is finite at almost every time. This follows by lower semicontinuity off the diagonals and the finite identity from the constant weight in [the triangle identity](HeatPairs.md),
$$
 \frac1n\sum |v_i|^2
 =\frac1{n^3}\left(2\sum_{i<j}|d_{ij}|^{-2}
                       +\sum_{i<j<k}R_{ijk}^{-2}\right).
$$
We work at any of these good times below.

## 4. A maximal density estimate

Let $C(z)=\int(z-y)^{-1}d\mu(y)$ be defined for Lebesgue almost every $z$. As functions on the plane,
$$
                   C^2=2\,C(v\mu).                                 \tag{7}
$$
Indeed $C^2$ is locally integrable by finite logarithmic energy, using
$\int_K |z-x|^{-1}|z-y|^{-1}\,dA(z)\lesssim_K 1+\log^+(1/|x-y|)$
for bounded $x,y$. The estimate follows by scaling within twice the separation of the two poles and integrating an inverse square outside. Expand the square, use the divided-difference identity of the Cauchy kernel and test by a smooth compactly supported function of $z$. Apply (6) to the convolution of that test with the kernel, smooth on the spatial support. This proves (7).

Fix a point $x$ with finite $v(x)$ and $L(x)$. Complete the square in (7),
$$
 (C(z)-v(x))^2=v(x)^2+2\int\frac{v(y)-v(x)}{z-y}\,d\mu(y).            \tag{8}
$$
The average of $|z-y|^{-1}$ on any disk centered at $x$ is bounded by $C_0/|x-y|$. Consequently
$$
 \sup_{r>0}\frac1{\pi r^2}\int_{D(x,r)} |C|^2 dA \lesssim |v(x)|^2+L(x).
$$
Since $\bar\partial C=\pi\mu$, a cutoff equal to one on $D(x,r)$ with gradient $O(1/r)$ supported in $D(x,2r)$ gives
$$
 \boxed{\displaystyle
 (M_1\mu(x))^2:=\sup_{r>0}(\mu(D(x,r))/r)^2
       \lesssim |v(x)|^2+L(x).}                                     \tag{9}
$$
In particular $\int_{B_\rho}\int(M_1\mu_t)^2d\mu_t\,dA(t)\lesssim\rho$.

At this point the principal value and flat tangent assertions used below follow from the results summarized before [Tolsa–Verdera, Theorem 2](https://mat.uab.cat/~xtolsa/xv2.pdf). I include an independent argument from (8), avoiding any dependency on those geometric measure results for the identities themselves.

## 5. Tangent measures and the pointwise laws

Use the regularization
$$
 K_r(y)=\frac1{|y-x|^2+r^2},\quad
 \omega_r(y)=|y-x|^2 K_r(y),\quad
 f_r(y)=(y-x)K_r(y),\quad
 v_r(x)=-\overline{\int f_r\,d\mu},\quad A_r(x)=r\int K_r\,d\mu .
$$
The value $v_r(x)$ is also
$$
 v_r(x)=\int C(x+r\xi)\frac{dA(\xi)}{\pi(1+|\xi|^2)^2}.
$$
This follows by the circular mean of the Cauchy kernel and Fubini. Thus $|v_r|^2\lesssim |v|^2+L$ by the disk average estimate, uniformly in $r$. The tail in this display over $|\xi|>R$ is $O_x(R^{-2})$ for $R\ge1$, by dyadic summation.

For fixed $x$ also assume $\mathcal K(x):=\iint c(x,y,z)^2d\mu(y)d\mu(z)<\infty$, where $c=1/R$ is Menger curvature. The exact real divided difference is
$$
 \Re\frac{f_r(y)-f_r(z)}{y-z}
  =K_r(y)K_r(z)(r^2-\Re((y-x)\overline{(z-x)}))
      +\tfrac12 c(x,y,z)^2\omega_r(y)\omega_r(z).
$$
This follows by multiplying out, using
$c^2=4\Im((y-x)\overline{(z-x)})^2/
  (|y-x|^2 |z-x|^2 |y-z|^2)$.
Test (6) on $f_r$ and subtract the value $v(x)$ inside the left integral. Then
$$
 A_r^2-|v_r-v(x)|^2\ \longrightarrow\
 2\Re\int \frac{v(y)-v(x)}{\overline{y-x}}d\mu(y)
           -|v(x)|^2-\tfrac12\mathcal K(x)=:\kappa(x).               \tag{10}
$$
This uses domination by $L(x)$ and $\mathcal K(x)$.

Now put $F_r(\xi)=C(x+r\xi)-v(x)$ and $\sigma_r(E)=\mu(x+rE)/r$. We have $\bar\partial F_r=\pi\sigma_r$ and
$$
 F_r^2\longrightarrow
 \beta(x):=v(x)^2-2\int\frac{v(x)-v(y)}{x-y}d\mu(y)
             \quad\text{in } L^1_{\rm loc}(dA_\xi).                  \tag{11}
$$
For (11) apply (8) with $z=x+r\xi$. For each fixed $y\ne x$ the Cauchy kernel converges locally uniformly in $\xi$ as $r\downarrow0$. Its local $L^1$ norm is bounded by a constant times $|x-y|^{-1}$, allowing dominated convergence.

These $F_r$ are relatively compact in $L^1_{\rm loc}$. On a fixed disk, subtract the Cauchy transform of $\sigma_r$ cut off smoothly to a slightly larger disk and equal to $\sigma_r$ near the first. This family of transforms is relatively compact in local $L^1$ since the masses are bounded by (9) and the kernel can be approximated there by smooth kernels with uniformly small $L^1$ error. The remaining functions are holomorphic on the first disk with uniformly bounded local $L^1$ norms, hence normal. Use nested disks and a diagonal argument.

Every limit $F$ satisfies $F^2=\beta$ almost everywhere and $\bar\partial F=\pi\sigma$ for a positive measure $\sigma$. When $\beta=0$ both are zero. Otherwise take $w^2=\beta$. The only possibilities are the constant functions $\pm w$ and
$$
        F(\xi)=w\,\operatorname{sign}(\Re(\xi\,w/|w|)-a),
        \qquad a\in\mathbb R.                                      \tag{12}
$$
In fact divide by $w$ and rotate coordinates to $\eta=\xi w/|w|$. The resulting function is real and takes values $\pm1$, has vanishing derivative in the imaginary coordinate and nonnegative derivative in the real coordinate. It is therefore monotone with at most one jump. For (12), $\sigma=(|w|/\pi)\mathcal H^1$ on the jump line.

Along any subsequence with this step limit,
$$
 A_r\longrightarrow\frac{|w|}{\sqrt{1+a^2}},\qquad
 v_r-v(x)\longrightarrow-\frac{wa}{\sqrt{1+a^2}} .
$$
For the first use $A_r=\int (1+|\xi|^2)^{-1}d\sigma_r$ with tail $O_x(1/R)$ by linear growth. For the second use the radial averaging formula for $v_r$. The one-dimensional marginal of its kernel is $ds/(2(1+s^2)^{3/2})$. A constant limit instead gives $A_r\to0$ and $v_r-v(x)\to\pm w$. Thus by (10) in the step case $\kappa=|w|^2(1-a^2)/(1+a^2)$. Replacing $r$ by $\lambda r$ in the subsequence gives an offset $a/\lambda$ and the same $\kappa$ for every $\lambda>0$. Necessarily $a=0$. Also no constant limit can coexist with a step limit, by their opposite signs of $\kappa$.

It follows that $v_r(x)$ converges for almost every $x$. In the constant-only case the two possible limits cannot both occur since $r\mapsto v_r(x)$ is continuous. By the uniform integrable square majorant and symmetrization, this pointwise limit equals $v$ almost everywhere. Indeed integrating against a smooth test and symmetrizing gives (6) in the limit by the bounded divided difference. Consequently a nonzero constant-only case is impossible at almost every point.

We have proved the following dichotomy at $\mu$-almost every $x$. Either $\sigma_r\to0$ or it converges to $\theta(x)\mathcal H^1$ on a line through zero of unit tangent $T(x)$, with
$$
 \theta(x)=\lim_{r\downarrow0}\frac{\mu(D(x,r))}{2r}
      =\frac{\sqrt{|\beta(x)|}}{\pi},\qquad
 \beta(x)=-\pi^2\theta(x)^2\bar T(x)^2,\qquad
 \kappa(x)=\pi^2\theta(x)^2.
$$
Use $\theta=0$ and any $T$ in the zero case. In the step case $T=i\bar w/|w|$ is a choice of tangent. The ordinary hard truncation of the Cauchy transform also tends to $v(x)$. Indeed the difference from $v_r$ is the integral against $\sigma_r$ of an odd kernel bounded by $O(|\xi|)$ near zero and $O(|\xi|^{-3})$ at infinity. Its jump on $|\xi|=1$ has zero mass in the limit, and its integral against the tangent is zero by oddness. The uniform bound for the hard truncation follows from the one for $v_r$ and an $O(M_1\mu(x))$ bound on the difference by summing annuli. If needed, the positive-density set is carried by countably many rectifiable curves by the criterion cited in Tolsa–Verdera above.

Equations (10) and (11) give the two pointwise identities
$$
 \boxed{\begin{aligned}
 2\int\frac{v(x)-v(y)}{x-y}d\mu(y)
      &=v(x)^2+\pi^2\theta(x)^2\bar T(x)^2,\\
 2\Re\int\frac{v(x)-v(y)}{\overline{x-y}}d\mu(y)
      &=|v(x)|^2+\pi^2\theta(x)^2+\tfrac12\mathcal K(x).
 \end{aligned}}                                                     \tag{13}
$$
The integrals on the left are absolutely convergent. Integrate against $\mu$ and use symmetrization, regularizing first by $\omega_r$ and then using $v_r\to v$ in $L^2(\mu)$. This proves
$$
 \boxed{\begin{aligned}
  \int v^2 d\mu &=\frac{\pi^2}{3}\int\theta^2\bar T^2\,d\mu,\\
  \int|v|^2d\mu&=\frac{\pi^2}{3}\int\theta^2d\mu+\frac16 c^2(\mu).
 \end{aligned}}                                                     \tag{14}
$$
Thus only the rectifiable part contributes to the complex integral. On a smooth arc with density $\theta\,ds$ this is a cubic density $\theta^3\,ds$. A diffuse part of zero linear density can still contribute to the second formula through the total Menger curvature.

## 6. The collision field, kinetic energy, and the fourth harmonic

The empirical pair formulas and §3 give the following distributional identities in complex time. Write $J(t)=\int |x|^2 d\mu_t$ and $I(t)=\iint\log|x-y|\,d\mu_t^2$. We have
$$
 \partial_t I=\int v^2 d\mu_t,\qquad
 \tfrac14\Delta J=\int |v|^2d\mu_t,\qquad
 \partial_t^2 J=-\tfrac12\iint(v(x)-v(y))
                    \frac{\overline{x-y}}{(x-y)^2}d\mu_t^2.          \tag{15}
$$
For the first formula use the finite potential $I_n=n^{-2}\log|\mathrm{Disc}\,P_t|$. Its derivative is half the ordered-pair average of $(v_i-v_j)/d_{ij}$ with the diagonal excluded. The limit follows from (4) for $I_n$, (5) for the derivative and the symmetrization following (13). For the other two differentiate the ordered-pair formula for $\partial J_n$. There are no atomic terms since the summands there are bounded at exceptional times. In particular there is no kinetic defect in the limit of $n^{-1}\sum |v_i|^2$.

For the last integral of (15) a second localization eliminates every triple of positive diameter. For $K(a)=1/a$ or $K(a)=\bar a/a^2$, take $K_r(a)=K(a)\chi(|a|/r)$ with $\chi$ smooth, zero up to $1$, one from $2$ onwards. With directed sides $a=x-y$, $b=y-z$, $c=z-x$, (6) gives
$$
 \begin{aligned}
 \iint(v(x)-v(y)) K_r(x-y)\,d\mu^2
   &=\iiint \frac{K_r(x-y)-K_r(z-y)}{x-z}\,d\mu^3\\
   &=\frac13\iiint\frac{a^2K_r(a)+b^2K_r(b)+c^2K_r(c)}{abc}\,d\mu^3 .
 \end{aligned}                                                        \tag{16}
$$
The second step is cyclic averaging, using $a+b+c=0$. The numerator has terms $a\chi(|a|/r)$ or $\bar a\chi(|a|/r)$. It vanishes if all edges are at least $2r$, or all are at most $r$. Otherwise it is $O(\min(|a|,|b|,|c|))$ since each of these two functions is odd and uniformly Lipschitz. The quotient is therefore $O(\ell^{-2})$, where $\ell$ denotes the diameter.

The integral on the right of (16) over $\ell>Rr$, $R\ge4$, is $O(R^{-1}\int (M_1\mu)^2d\mu)$. Indeed use symmetry to name a short side $x-y$, then sum over dyadic diameters $s<\ell\le2s$, starting at $s=Rr$. Each ring costs at most a constant times
$$
   \int \mu(D(x,2r))\,\mu(D(x,2s))\,s^{-2}d\mu(x)
       \le 4(r/s)\int(M_1\mu)^2d\mu.
$$
For fixed $R$, integrate first in $y,z$ and rescale about $x$ by $r$. On the bounded region $\ell/r\le R$ the scaled integrand is uniformly bounded and continuous except at coincident points or the cutoff boundary, sets of tangent product measure zero. Domination uses $O_R((M_1\mu(x))^2)$, integrable by (9). Thus the limiting answer is determined by the two tangent measures from §5. For either choice of $K$ the real line integral gives the same constant. The rotation factors are $\bar T^2$ for the first and $\bar T^4$ for the second. Let $R$ tend to infinity using the same geometric tail bound on the line.

The common coefficient including $1/3$ in (16) is $2\pi^2/3$. To see this take the uniform probability on $[0,1]$ with $v(x)=\log(x/(1-x))$. Equation (6) here follows by symmetric truncation, since the hard transforms converge in $L^2$ by the explicit logarithm. The absolute pair integral is finite, as follows for each log term by $y=ux$ on $0<y<x<1$ and $\int_0^1|\log u|/(1-u)\,du<\infty$. The left side of (16) tends to $2\int_0^1 v^2dx=2\pi^2/3$ by symmetrization. The integral of the square follows for example by differentiating $\int_0^1(x/(1-x))^pdx=\pi p/\sin(\pi p)$ twice at zero.

Write $B_k(t)=\int\theta(x)^2\bar T(x)^k\,d\mu_t(x)$ for $k=0,2,4$. We obtain
$$
 \boxed{\displaystyle
 2\partial_t I=\frac{2\pi^2}3 B_2,\qquad
 \Delta J=\frac{4\pi^2}3 B_0+\frac23 c^2(\mu_t),\qquad
 \partial_t^2 J=-\frac{\pi^2}3 B_4.}                                  \tag{17}
$$
The right sides are locally integrable in time. If the normalized collision measures $n^{-2}\sum_\tau\delta_\tau$ have a common compact support, the first field in (17) is their limiting Cauchy transform. Even without that bound their vague limit equals $(1/\pi)\bar\partial_t(2\partial_t I)$. For a time direction $e^{i\alpha}$,
$$
 \frac{d^2}{ds^2}J(t+s e^{i\alpha})\bigg|_{s=0}
   =\frac13 c^2(\mu_t)+\frac{4\pi^2}3
       \int\theta^2\sin^2(\alpha-2\arg T)\,d\mu_t .
$$
This last identity is an equality of distributions on the time plane. Restriction to a given exceptional time line would need separate justification. The Hermite example $\mu_t$ equal to the semicircle scaled by $\sqrt t$ gives $J(t)=|t|$ and $2\partial_t I=1/(2t)$, as a check of the constants.

## 7. Recovering the Mandelbrot scalar without the curvature term

Use the laws $\mu_{t,h}=\lambda_{\max(W_t,h)}$ of [the singular heat law](HeatLimit.md), $J_t(h)=\int |x|^2d\mu_{t,h}(x)$ and the corresponding fourth harmonics $B_{4,h}(t)$. For every bounded range of $h\ge0$, the functions $U_h(t)=J_t(h)-J_t(0)$ are compactly supported in one fixed time disk. Indeed at $t=b e^{2i\alpha}$ every contour in that note's (2) crosses the level of imaginary coordinate $\pm\sqrt b$ chosen with the sign of $\Im(e^{-i\alpha}w)$. Hence $W_t(w)\ge\log(\sqrt b-2)-1/2$ for $\sqrt b>2$, which tends to infinity uniformly in $w$.

We have $\partial_t^2(t/\bar t)=\pi\delta_0$ distributionally. With (17), compact support and continuity of $U_h$, convolution gives for every $s$
$$
 U_h(s)=-\frac{\pi}3
       \int_{\mathbb C}\frac{t-s}{\overline{t-s}}
                         (B_{4,h}(t)-B_{4,0}(t))\,dA(t).             \tag{18}
$$
The kernel is bounded, so the integral is continuous by dominated convergence. In particular the desired scalar satisfies
$$
 \boxed{\displaystyle
 \frac{|M|}{\pi}=-\frac{\pi}6\lim_{h\downarrow0}
   \frac1h\int_{\mathbb C}\frac{t}{\bar t}
                       (B_{4,h}(t)-B_{4,0}(t))\,dA(t).}              \tag{19}
$$
This follows from the right derivative of $J_0$ in the height variable. All triple curvature and all zero-density contributions have vanished from the displayed evaluation. There is no assumption of a pointwise derivative of the fourth harmonic. I have no finite value for (19).

## 8. All microscopic orientations and absence of excess Menger curvature

In spacetime we have convergence of the full inverse-square angular measure to the tangent law
$$
 \boxed{\displaystyle
 \frac1{n^3}\sum_{i\ne j}|d_{ij}|^{-2}
           \delta_{(x_i,d_{ij}/|d_{ij}|)}\,dA(t)
 \ \longrightarrow\
 \frac{\pi^2}{3}\theta(x)^2\,\frac{\delta_{T(x)}+\delta_{-T(x)}}2
                             d\mu_t(x)\,dA(t).}                      \tag{20}
$$
Convergence is against continuous compactly supported tests in time, space and unit direction. The tangent is needed only up to sign. There is also no concentration on the diagonals in the limit of the Menger curvature terms.

To prove (20), the total kinetic convergence of (15) gives convergence of all localized quadratic velocity moments. Here are details. For a nonnegative compactly supported time cutoff $\chi$, approximate $v$ in $L^2(\chi d\mu_t dA)$ by a continuous function $g(t,x)$. By (15), the weak momentum and the empirical laws, the finite mean square error integrated with $\chi$ tends to $\int\chi |v-g|^2 d\mu_t dA$. Thus Cauchy–Schwarz gives the convergence of localized $v_i^2$ and $|v_i|^2$ as well.

For each $i$, expansion and interchange of $j,k$ give
$$
 \frac2n\sum_{j\ne i}\frac{v_i-v_j}{d_{ij}}
       =v_i^2+\frac3{n^2}\sum_{j\ne i}\frac1{d_{ij}^2}.
$$
Indeed the ordered sum of $1/(d_{ik}d_{jk})$ over $j,k$ distinct from each other and $i$ is minus the unordered sum of $1/(d_{ik}d_{ij})$. The signed pair term on the left passes by (5) and §3. The first formula of (13) therefore identifies the second angular moment, integrating $\bar u^2$ in the direction $u$, of any subsequential limit in (20) as
$$
                 \frac{\pi^2}3\theta^2\bar T^2\,d\mu_t\,dA .
$$
The total variation of this field is a lower bound for the spatial projection of the angular measure. On the other hand the kinetic identity of §3, lower semicontinuity of total Menger curvature and (14) give exactly the same upper bound after integration in space with an arbitrary nonnegative compact time cutoff. The equality forces equality of the spatial measures, and all directions over $x$ must have $\bar u^2=\bar T(x)^2$. The angular measure is invariant under reversal of $u$, since interchanging $i,j$ only changes position by a distance tending to zero in this weighted measure. Indeed the mass from $|d|\ge\epsilon$ over any bounded time set is $O_\epsilon(1/n)$. This proves (20) and saturation of lower semicontinuity for Menger curvature. The latter also gives full weak convergence of the weighted triple measures, by continuity off the diagonals and equality of total masses with time cutoffs.

Formula (20) provides a second proof of the fourth harmonic in (17). In fact at finite degree
$$
       \partial_t^2J_n=-\frac1{n^3}
                   \sum_{i\ne j}\frac{\bar d_{ij}}{d_{ij}^3},
$$
by differentiating the velocity formula and canceling terms with three distinct indices. This is the negative fourth angular moment in (20).
