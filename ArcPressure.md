# Inverse integral means on every angular arc

Informal extension of [InverseGrowth](InverseGrowth.md), in response to Scout's swarm note [#2976](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:f75720d02ba4cb7eaff2117256d4be32e720bec62d70a69884cea329fb2da75f). Let $J$ be any closed arc of positive length in the unit circle and $p>0$. As usual $\Psi$ denotes the exterior map from $|w|>1$ onto the complement of $M$. Put
$$
 C_J=\{\,\lim_n\Psi(e^{t_n}\zeta_n):t_n\downarrow0,\quad
                         \zeta_n\in J\,\},
 \qquad
 \beta_c(p)=\mathcal P_c(p)/\log 2-p-1.
$$
Here $C_J$ is the compact cluster set obtained from within the arc, including radial approaches to either endpoint. Then
$$
 \boxed{\displaystyle
 \lim_{t\downarrow0}
     \frac{\log\int_J|\Psi'(e^t\zeta)|^{-p}|d\zeta|}
          {\log(1/t)}
    =\max_{c\in C_J}\beta_c(p)
    =\operatorname*{ess\,sup}_{\zeta\in J}\beta_{\Psi^*(\zeta)}(p).}
                                                                    \tag{1}
$$
The star denotes radial landing and the essential supremum uses arclength. Endpoints can equally be discarded from the integration arc. There is no local connectivity assumption on the entire boundary.

## 1. Continuity of the dynamical exponent

The function $c\mapsto\beta_c(p)$ on $M$ is continuous. Indeed [InverseGrowth (9)](InverseGrowth.md) makes $\mathcal P_c(p)$ an infimum of upper semicontinuous functions. For each fixed depth the root sum with multiplicity is continuous in the parameter and target, and the compact fibers $K_c$ are upper semicontinuous. For the lower bound every strict gain over $(1+p)\log2$ can be approximated from below by a finite family of returning inverse branches as in §§4 and 6 there. The branches persist with arbitrarily small loss by holomorphic implicit inversion. The lower estimate on the dynamical plane therefore holds nearby in $M$. At zero gain apply the uniform baseline $\beta_c(p)\ge0$.

## 2. The cluster set is the support seen from the arc

We claim that every neighborhood of every $c\in C_J$ has radial landings from a positive-length subset of the interior of $J$. In this assertion we keep the angular approaches inside $J$ as in the definition. No equality of two one-sided impressions is necessary.

Consider the univalent disk map $F(z)=1/\Psi(1/z)$ with its removable value at zero. For any omitted value $b$ and $z$ in the disk we have
$$
 \int_{\mathbb T}|F^*(\eta)-b|^q\,d\omega_z(\eta)
                     \le C_q |F(z)-b|^q,\qquad 0<q<1/2 ,             \tag{2}
$$
where $\omega_z$ is Poisson probability. To see this, precompose by a disk automorphism taking zero to $z$ and subtract the value at zero. The derivative there has modulus at most $4|F(z)-b|$ by Koebe. The normalized univalent function left after division has uniformly bounded Hardy $q$ mean.

For completeness, if $f(0)=0,\ f'(0)=1$ and $f$ is univalent, Green's formula bounds the radial means of $|f|^q$ by a constant times
$$
         \int_{\mathbb D}\log(1/|v|)\,
              |f(v)|^{q-2}|f'(v)|^2\,dA(v).
$$
Inside $|v|\le1/2$ use distortion and $|f(v)|\asymp |v|$. Outside use $\log(1/|v|)\lesssim 1-|v|\le |f(v)|^{-1/2}$ from the growth theorem. The image stays outside a fixed disk about zero there, so change variables to get a convergent integral for $q<1/2$. This proves (2) by the boundary limit theorem and the Poisson change of variables.

Now take $z_n=e^{-t_n}\overline{\zeta_n}$ for a sequence in the definition of $C_J$, with $b=1/c$. The reflected arc has Poisson probability bounded below at these points, even at its endpoints, whereas the right side of (2) tends to zero. Thus a positive arclength subset of that arc maps into any prescribed neighborhood of $1/c$ once $n$ is large enough. Inversion gives the claim. Conversely almost all radial limits from the arc lie in $C_J$. By continuity this proves the equality of the two right sides of (1).

We may also insist that the nearby landing parameter $c'$ from the interior of $J$ belongs to exactly one parameter ray impression. This follows from the full harmonic measure set of [Zakeri, Theorem 1(iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1). Consequently some physical disk about $c'$ meets the exterior only at arguments in the interior of $J$. Otherwise take a convergent subsequence of the excluded arguments to contradict that impression property.

## 3. The localized upper and lower estimates

For the upper bound perform the submean and area estimate of [InverseGrowth §3](InverseGrowth.md) only over $J$, enlarging the angular range by $O(t)$ for the submean disks. This enlargement adds no cluster points. Indeed for two arguments at distance $O(t)$ on radius $e^t$, the difference of their $\Psi$ values tends uniformly to zero. The derivative submean estimate on disks of radius comparable to $t$ bounds this difference by a constant times the square root of the image area of a collar shrinking to the circle. That area tends to zero by univalence and boundedness on a fixed collar. The resulting invariant probabilities in the weighted orbit estimate have parameter projection supported on $C_J$. This gives the upper bound with $\max_{c\in C_J}\mathcal P_c(p)$.

For a positive maximum, choose $c'$ as in §2 with exponent arbitrarily close to it. Use the persistent branches and transverse landing of [InverseGrowth §§4–6](InverseGrowth.md) inside the physical disk about $c'$. The compact target and all inverse words in that proof can be taken with their parameter images inside this disk, so the full annulus lower bound there now applies to the integration restricted to $J$. Local angular means need not be monotone. Instead Koebe distortion compares the derivatives on the same ray for any two sufficiently small heights of bounded ratio, with a constant depending on the ratio. This follows by chaining disks of radii comparable to their distance from the unit circle. The annuli have fixed height ratio and consecutive lower estimates have fixed depth spacing. Hence the lower exponential rate holds at all sufficiently small heights. Taking the approximation loss to zero proves the lower bound.

For the zero baseline, $L(z)=\log\Psi'(1/z)$ with $L(0)=0$ is analytic and $|L(z)|\lesssim 1+\log(1/(1-|z|))$ by distortion, for example using the disk map $F$ and the bounded nonvanishing quotient $F(z)/z$. For the complex logarithm bound, integrate the pre-Schwarzian estimate $|F''/F'|\le 6/(1-|z|^2)$ radially and use the same radial bound for the log quotient. The primitive of $L(z)/z$ is therefore bounded, so the integral of $\operatorname{Re}L$ on any fixed angular arc stays bounded as the radius increases to one. Jensen gives the required positive constant lower bound on the inverse mean.

It follows in particular that taking fixed arcs shrinking to an angle, with that angle interior to each arc, gives in the iterated limit the **maximum over the full impression** there. This uses nested compactness and continuity. It does not assert a rate uniform as the angular width shrinks together with the height.
