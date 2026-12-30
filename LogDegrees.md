# Where the energy of a small power goes

Informal proof for review, December 30, 2026. Use [HorizontalLaw](HorizontalLaw.md), including $dm=dA/\pi$ and $G(c)=g_c(c)$. For random independent fair signs $\sigma$, write
$$
       c=\Psi(w^2),\qquad Z_\sigma^2+c=Z_{S\sigma},\qquad
       Y_\sigma(t)=t Z_\sigma(1/t)/(i\sigma_0),\qquad
       Y_\sigma(t)^p=\sum_{j\ge0}d_j(p,\sigma)t^j
$$
for $|w|>1,\ t=1/w$, with the power one at $t=0$. Here $S$ drops the first sign. The positive coefficient measure of the small power has an explicit weak limit
$$
 \boxed{\displaystyle
    \frac1p\sum_{j\ge1}j\,\mathbb E|d_j(p,\sigma)|^2
                   \,\delta_{p\log j}
             \ \xrightarrow[p\downarrow0]{}
                 e^{-x}\mathbf1_{x>0}\,dx.}                          \tag{1}
$$
In particular every fixed positive fraction of its mass requires exponentially large degrees in $1/p$. We also give the limit with fixed shifts.

## 1. Logarithmic scale of the moving parameter

For $u$ in a disk of radius $r$ with uniform area probability, sample $c$ with conditional law $\rho_u$, the parameter equilibrium probability from $g_c(c+u)$. For every $0<b<1$ we have
$$
         \Pr\{r^{1+b}<G(c)<r^{1-b}\}\longrightarrow1.              \tag{2}
$$
We give details since the limiting probability on the exterior alone does not specify a scale.

Use the compact set $K$ of [HorizontalLaw §3](HorizontalLaw.md#3-the-original-mass-at-the-marked-critical-point). In addition, by [the sublevel area estimate](LandingRegular.md), we may take on $K$ a uniform exponent $\gamma>0$ and constant $C$ such that
$$
         m\{w:g_\xi(w)\le t\}\le C t^\gamma
                \quad(\xi\in K,\ 0<t<1).
$$
Indeed one first takes this condition at dyadic values with countably many choices of constants, and then uses monotonicity. We can still take $\mu_M(K)$ arbitrarily close to one. Let $\alpha$ be the joint Hölder exponent of $g$ and $\ell=\min(\alpha,b)$. Choose $\theta>0$ with $2\theta<\min(b,1,\gamma\ell)$. Next choose $\epsilon>0$ small enough for the bounds of HorizontalLaw §3, with
$$
  4\epsilon+\theta<b,\qquad
  17\epsilon+2\theta<\gamma\ell,\qquad
  14\epsilon+2\theta<1 .
$$
We retain the scales $r=\delta^{1+\theta}$ and $n=\lfloor(1-4\epsilon)\log_2(1/\delta)\rfloor$.

On $K_{2\delta}$, $P_n(c)=f_c^n(c)$ is uniformly bounded by [the shadowing estimate](HorizontalLaw.md#32-uniform-injectivity-on-the-displaced-disks). Thus $G(c)\lesssim2^{-n}\lesssim\delta^{1-4\epsilon}=o(r^{1-b})$, giving the upper bound there. We claim
$$
       m(S_r)\lesssim \delta^{1-13\epsilon+\gamma\ell},
      \qquad S_r=K_{2\delta}\cap\{G\le r^{1+b}\}.                    \tag{3}
$$
To see this take $\xi\in K$. For $D_j(\xi)=(f_\xi^j)'(\xi)$, the continuous function on $K$
$$
        A(\xi)=1+\sum_{j\ge1}D_j(\xi)^{-1}
$$
is bounded away from zero. Indeed $P_n'(\xi)/D_n(\xi)$ equals the partial sum through $n$. If $A(\xi)=0$, the uniform spatial bounds of HorizontalLaw §3 give $P_n'(\xi)=O(2^{2\epsilon n})$, contradicting its lower bound. Continuity follows by uniform convergence. For $|c-\xi|\le 4\delta$, the spatial derivative comparison there gives
$$
          P_n'(c)/D_n(\xi)=A(\xi)+o(1)
$$
uniformly, by summability of the reciprocal derivatives. Hence $P_n$ is injective on this disk by integration along segments and $|P_n'|^{-1}\lesssim\delta^{1-5\epsilon}$. On its intersection with $S_r$,
$$
        g_\xi(P_n(c))\le C\delta^\alpha+2^n G(c)
                  \lesssim \delta^\ell .
$$
The image has area $O(\delta^{\gamma\ell})$. Changing variables and summing over $O(\delta^{-1-3\epsilon})$ disks proves (3).

Apply the measure change in [HorizontalLaw (7)](HorizontalLaw.md#34-the-part-carried-by-the-original-set), which holds for any Borel subset of the band, to $S_r$. This gives
$$
  r^{-2}\int_{|u|<r}\rho_u(S_r)\,dm(u)
    \lesssim \delta^{\gamma\ell-17\epsilon-2\theta}
                +\delta^{1-14\epsilon-2\theta}=o(1).
$$
Outside the band the mass of $\rho_u$ is at most $1-\mu_M(K)+o(1)$ by [HorizontalLaw §3.3](HorizontalLaw.md#33-concentration-of-the-full-moving-probability). Letting the loss go to zero proves (2).

By squaring $z$ to $u$ and cutting out a small central subdisk as in HorizontalLaw, this implies, for $z$ uniform in $|z|<s$ and $c$ of conditional law $\nu_z$,
$$
        \Pr\{s^{2+2b}<G(c)<s^{2-2b}\}\longrightarrow1.              \tag{4}
$$
By first using a slightly smaller $b$, the same holds with $s$ replaced by $|z|$ inside the event. Indeed the difference of the two log scales is bounded on each fixed relative annulus and the omitted inner disk can have arbitrarily small probability.

## 2. The random Dirichlet measures

Consider the finite positive measures in the disk
$$
     d\Lambda_p(t,\sigma)=p^{-1}|(Y_\sigma^p)'(t)|^2\,dm(t)\,d\Pr(\sigma),
         \qquad 0<p<1 .
$$
Their masses tend to one by [HorizontalLaw (11)](HorizontalLaw.md#5-a-sharp-logarithmic-law-for-the-exterior-branches). With $w=1/t$ put $z=Z_\sigma(w)$, $c=\Psi(w^2)$ and
$$
      X_p=-2p\log|z|,\qquad U_p=-p\log G(c).
$$
We will show
$$
     (X_p,U_p)\ \Longrightarrow\ (X,X),\qquad
          X\text{ exponential of mean one}.                        \tag{5}
$$

We may work on $1<|w|<2$. The omitted part is $O(p)$ in mass by uniform bounds for $Y_\sigma$ and its logarithmic derivative on $|t|\le1/2$. Such bounds follow from compactness and nonvanishing. By conformal change of variables the density on the annulus, relative to $dm(w)$ times the signs, is
$$
     p|z/w|^{2p}\left|Z_\sigma'(w)/z-1/w\right|^2 .
$$
Up to $o(1)$ in total variation this is
$$
                   p|z|^{2p-2}|Z_\sigma'(w)|^2.                     \tag{6}
$$
Indeed the squared norm of the discarded term with $1/w$ is $O(p)$, so Cauchy–Schwarz bounds the change of squared norms in $L^1$ by $O(\sqrt p)$. The factor $|w|^{-2p}$ tends uniformly to one.

Choose $0<h<1$ so small that all hits of $|z|<h$ have $1<|w|<2$, uniformly in the signs, as in HorizontalLaw §5. By the area formula with multiplicity and the logarithmic potential argument of [HorizontalLaw (9)](HorizontalLaw.md#4-winding-and-a-real-fold), pushing (6) to $z,c$ on $|z|<h$ gives
$$
        p|z|^{2p-2}\,dm(z)\ \mathbf1_{c\notin M}\,\nu_z(dc).       \tag{7}
$$
For the version with $c$ marked, simply retain the test function of $\Psi(w^2)$ in that calculation. The factor on the $z$-plane has mass $h^{2p}\to1$. Restoring the part with $c\in M$ costs $o(1)$ by the disk mean result and integration by parts as in HorizontalLaw §5. In particular the remainder on $|z|\ge h$ is negligible, by the known total mass.

The marginal of $X_p$ under the restored measure is $e^{-x}dx$ on $x>-2p\log h$. Relation (4) with scale $|z|$ holds also in probability for this family by integrating the exceptional disk means against the same Mellin weight. Thus $U_p/X_p$ tends to one in probability on the exterior, proving (5). The angle of $z$ is uniform and independent of $X$ in the limit. For every bounded continuous function of $c$ the conditional mean under $\nu_z$ tends to its $\mu_M$ integral as $z\to0$. Thus the limiting parameter has law $\mu_M$ and is independent of both $X$ and the angle of $z$.

## 3. Fourier degree

For $\Lambda_p$, integrate in the angle of $t$. The remaining measure is a mixture over degrees $j\ge1$ with weights $j\,\mathbb E |d_j(p,\sigma)|^2/p$. The conditional density of $r=|t|$ given $j$ is $2j r^{2j-1}dr$ by Parseval. But $G(c)=-2\log r$. Consequently the conditional variable $jG(c)$ has density $e^{-v}\,dv$ on $v>0$, exactly and independently of $j$. We obtain
$$
              U_p=p\log j-p\log v .
$$
The last term tends to zero in probability. The distribution in (5) now proves (1). In particular at any fixed $x>0$ the normalized energy past $e^{x/p}$ tends to $e^{-x}$.

There is a version for any fixed integer shift $k\ge0$ and bounded function $F$ of the signs. With $\vartheta=\arg t$, multiply $\Lambda_p$ by $e^{ik\vartheta}F(\sigma)$ and push forward by $U_p$. The same computation gives a complex mixture with weights
$$
     \frac1p\frac{2j(j+k)}{2j+k}\,
       \mathbb E\left[F(\sigma)d_j(p,\sigma)
                                  \overline{d_{j+k}(p,\sigma)}\right]    \tag{8}
$$
and variable $p\log(j+k/2)-p\log v$ with the same exponential density in $v$. The absolute sum of the weights is bounded by $\|F\|_\infty\|\Lambda_p\|$, since the harmonic mean does not exceed the geometric mean and one can apply Cauchy–Schwarz. It follows that in bounded Lipschitz tests the variable can be replaced by $p\log j$, at a cost $O_k(p\|F\|_\infty)$ for norm-one tests. The weight factor can likewise be replaced by $j/p$ to within $o(1)$ total variation, since the ratio tends to one as $j$ grows and each fixed degree has vanishing mass. To find the limit it remains to identify the angle and sign marks in (5).

## 4. Which signs occur in the energy?

Write $e(\theta)=\exp(2\pi i\theta)$ and take $\theta\in(0,1)$ uniform. Set
$$
    k_j(\theta)=\operatorname{sgn}\sin\bigl(\pi(2^j-1)\theta\bigr)
                         \quad(j\ge1).
$$
For independent uniform signs $\eta,\omega$, independent also of $\theta$ and $X$, let
$$
   t_*=\omega e(-\theta/2),\qquad
   \sigma_*=(\eta,\omega k_1(\theta),\omega k_2(\theta),\ldots),
       \qquad c_*=\Psi^*(e(\theta)).
$$
Here the star on $\Psi$ denotes the radial landing value. We prove the joint law
$$
         (U_p,t,\sigma,c)\ \Longrightarrow\ (X,t_*,\sigma_*,c_*).
                                                                    \tag{9}
$$
In particular every continuous sign test $F$ in (8), combined with any bounded Lipschitz test $B$ on the rescaled degrees, gives
$$
 \boxed{\displaystyle
  \lim_{p\downarrow0}\frac1p\sum_{j\ge1}j B(p\log j)
       \mathbb E[F(\sigma)d_j(p,\sigma)\overline{d_{j+k}(p,\sigma)}]
     =\mathbb E[t_*^k F(\sigma_*)]\int_0^\infty B(x)e^{-x}dx.}        \tag{10}
$$

### 4.1. Locating the parameter angle

We use the classical orbit portrait theorems of [Milnor, Theorems 1.1, 1.2 and 1.5](https://arxiv.org/pdf/math/9905169#page=3). A nonzero periodic parameter angle is paired with one of the same period. The two rays land together at a root and bound an open parameter wake $W_I$ with exterior angles in their characteristic interval $I\subset(0,1)$. The orbits of the endpoints avoid $I$ by [the proof of Lemma 2.6](https://arxiv.org/pdf/math/9905169#page=11). Inside this wake the corresponding dynamical ray pair lands at a repelling periodic point, with the critical value in the open sector corresponding to $I$.

For almost every $\theta$ there are such intervals containing $\theta$ of arbitrarily small width. Indeed, for a prime $l$ take $N=2^l-1$. All the angles $j/N$, $1\le j<N$, have period $l$. For fixed $s>0$ only $o(N)$ can be endpoints of wakes of width at least $s$. Their doubling orbits would have to miss one of a fixed finite collection of dyadic intervals, by choosing an interval strictly inside the wake interval. Missing a given binary word of length $d$ even on disjoint blocks of the $l$ digits costs a fraction at most $(1-2^{-d})^{\lfloor l/d\rfloor}$. This proves the count.

Each remaining endpoint contributes the adjacent segment of length $1/N$ on its wake side. At most two such segments overlap away from endpoints. In each fixed interval $J$ the union of wakes of width below $s$ therefore covers at least half of its length in angle, letting $l$ grow and discarding the two edge segments. By the density theorem the complement is null. Take a countable sequence $s\downarrow0$.

The radial landing law of uniform parameter angles is $\mu_M$, by the exterior map and the potential formula. Indeed the pushforward at exterior height $h$ has potential $\max(G,h)$ by Jensen's formula applied in the exterior coordinate, and the potentials converge uniformly. This measure has no atoms since its potential is continuous. For almost every $\theta$ each selected wake contains its landing point, since it contains the parameter ray and the landing is not its root.

In a weak limit of the measures of §2, the variable $c$ has this same marginal. Whenever a limiting $c$ is inside an open wake, the accompanying limiting angle of $w^2$ must belong to $\bar I$. These countably many restrictions determine the angle uniquely over almost every $c$, by the small intervals just proved and the radial landing law. For precision, the joint radial landing law of angle and parameter has full measure on the set of pairs satisfying all these restrictions with intervals shrinking to a point. Thus for almost every parameter in its marginal the intersection in angle is a singleton. The angle in our limit is the same singleton and has the uniform distribution. Also $|t|\to1$ in probability by (5). The parameter and hence this angle are independent of $X$.

### 4.2. Reading the signs at the critical value

For each fixed $m$ one can further choose the small wake intervals so that
$$
            2^j\bar I\cap\bar I=\varnothing\qquad(1\le j\le m)
$$
on the angle circle. Indeed the limiting angle has no exact return almost surely. For an exterior parameter $c$ in this wake let $\theta_c$ be its parameter angle. The dynamical ray segment from $c$ out to infinity, including $c$, has angle $\theta_c$ and will be denoted by $\mathscr R$. Its inverse image by $f_c$ consists of two rays meeting at zero, of angles $\theta_c/2$ and $(\theta_c+1)/2$. They mark the two inverse branches over the slit plane, as in [Milnor, Lemma 2.9](https://arxiv.org/pdf/math/9905169#page=13). With the positive lift $w=|w|e(\theta_c/2)$ the branch with sign $+$ lies on the side corresponding at infinity to angles in $(\theta_c/2,(\theta_c+1)/2)$.

Here is a way to fix this convention. At large $|w|$ the orbit values are $O(|w|)$, while the slit starts at $c=w^2+O(1)$ and extends outward at scale $|w|^2$ or larger. The branch taking $iw+O(1)$ agrees there with the lift on the stated side. This follows also by lifting the ray from $c$ in direction $-w^2$, away from the slit, to the positive $iw$ direction and using the small relative error at infinity of the Böttcher coordinate. The labeling persists as $|w|$ decreases at fixed angle because the filled set cannot meet the moving cuts. Changing the lift reverses every sign.

Let $V_I(c)$ be the open dynamical sector of the characteristic pair containing $c$. For $1\le j\le m$, $f_c^{-j}\mathscr R$ misses this sector. The bounding rays, including the landing point, do not meet the pullback, by the disjointness of their image angles from $\theta_c$ and the bounded orbit of the landing point. Every point on the pullback can be connected along it to infinity by lifting the outward path, including from a branch point. Its angles at infinity are outside $\bar I$, so separation proves the assertion. Thus the first $m$ successive sides for a point of $V_I(c)$ are constant there. Read them near infinity at angle $\theta_c$. At step $j$ the angle $2^{j-1}\theta_c$ is on the positive side precisely when $k_j(\theta_c)=1$. These values are constant on the interval.

Near a parameter $c_*\in M$ inside this wake, the sector contains a fixed disk about its critical value for all nearby parameters. Indeed the two rays persist continuously down to their repelling landing point. On compact height ranges this follows by inverse branches along the rays for the parameter in $M$. At small heights use a contracting local inverse of the periodic return once a fundamental ray segment is sufficiently close to the repelling point. The tails stay uniformly close to that point under nearby parameter changes, and the critical value is strictly inside the sector.

In (7) a hit $Z_\sigma(w)=z$ satisfies $Z_{S\sigma}(w)=c+z^2$. In the limit the latter point is in the prescribed sector for nearby parameters with $|z|$ sufficiently small. Thus the tail signs $\sigma_1,\ldots,\sigma_m$ are the prescribed ones up to the sign of the lift, for every fixed $m$ in the limiting law. All these restrictions use countably many wakes. Finally, replacing $(\sigma,w)$ by $(-\sigma,-w)$ keeps $Z_\sigma(w)$ fixed, and changing only $\sigma_0$ negates it. Both preserve the measures of §2 and their two log scales. Indeed $Y_{-\sigma}(-t)=Y_\sigma(t)$, and changing only $\sigma_0$ leaves $Y_\sigma$ unchanged. The two symmetries give precisely the two independent bits of (9), completing (10).

## 5. An exact logarithmic coefficient for one fixed series

Write $\ell_\sigma(t)=\log Y_\sigma(t)=\sum_{j\ge1}l_j(\sigma)t^j$. Then for any continuous $F$ of the signs and fixed $k\ge0$ we have
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac1{\log N}\sum_{1\le j\le N}j\,
      \mathbb E[F(\sigma)l_j(\sigma)\overline{l_{j+k}(\sigma)}]
               =\mathbb E[t_*^k F(\sigma_*)].}                      \tag{11}
$$
In contrast to (10) these coefficients are independent of $N$.

Set $p=1/\log N$. On $G(c)\ge1/N$ the factor $|Y_\sigma|^{-2p}$ is uniformly bounded. To see this, for $1<|w|<2$ we have $z=Z_\sigma(w)\in K_c$, so
$$
      G(c)=2g_c(0)\le C|z|^\alpha
$$
by the joint Hölder estimate. For $|w|\ge2$ use the compact nonvanishing already noted. Thus multiplication of $\Lambda_p$ by
$$
        \mathbf1_{\{U_p\le1\}}|Y_\sigma|^{-2p}
$$
gives a measure with limiting law on $t,\sigma$ equal to the probability law of $t_*,\sigma_*$. Indeed, we may discard $|w|\ge2$ at negligible cost. Then the weight apart from the cutoff is $e^{X_p}|w|^{2p}$. Use (5), (9), the absence of an atom at one and the uniform bound, integrating $\int_0^1 e^x e^{-x}dx=1$.

The resulting measure is exactly $|\ell_\sigma'(t)|^2dm(t)d\Pr(\sigma)/\log N$ on $|t|\le e^{-1/(2N)}$. Integrating the same marks as in §3 gives the limit in (11) with $j$ replaced by
$$
        \frac{2j(j+k)}{2j+k} \exp\left(-\frac{j+k/2}{N}\right).
$$
The harmonic mean factor can be replaced by $j$, as in §3 using the unmarked total. To pass to the sharp cutoff let $a_j=j\,\mathbb E|l_j|^2$. We have $\sum a_j e^{-j/N}\sim\log N$. For any fixed $0<\delta<1$, using $N^{1+\delta}$ instead of $N$ gives $\limsup\sum_{j\le N}a_j/\log N\le1+\delta$. Conversely the tail beyond $N$ of the sum smoothed at $N^{1-\delta}$ is $o(1)$, by comparison with the sum smoothed at twice that scale, gaining $e^{-N^\delta/2}$. This gives the lower bound $1-\delta$.

In particular the $a_j$ sum below $N$ lost to the smoothing is $o(\log N)$, by separating $j<N^{1-\delta}$ from the remaining band and letting $\delta$ decrease to zero. The sum gained above $N$ is therefore also $o(\log N)$. Thus $\sum a_j|\mathbf1_{j\le N}-e^{-j/N}|=o(\log N)$. The same holds with $a_{j+k}$ by the fixed shift and the same band argument. The mixed terms in (11) are dominated by $\|F\|_\infty(a_j+a_{j+k})/2$, proving (11).

For $F=1$ the right side is $\mathbf1_{k=0}$. For two positive indices $r,s$ and $k=0$ we have
$$
 \lim_{N\to\infty}\frac1{\log N}
    \sum_{j\le N} j\,\mathbb E[\sigma_r\sigma_s|l_j|^2]
         =\frac{(2^{\gcd(r,s)}-1)^2}{(2^r-1)(2^s-1)} .              \tag{12}
$$
Indeed the integral of $\operatorname{sgn}\sin(\pi A\theta)$ times $\operatorname{sgn}\sin(\pi B\theta)$ on $(0,1)$ for odd positive $A,B$ is $\gcd(A,B)^2/(AB)$ by the sine expansion over odd harmonics and orthogonality. Apply this with $A=2^r-1$, $B=2^s-1$. More generally any finite sign test in (11) uses piecewise constant values on intervals with rational endpoints, multiplied by the elementary exponential from $t_*^k$.
