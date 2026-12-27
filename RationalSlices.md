# A sum over roots of unity for the area of quadratic rational slices

Informal mathematical argument. All areas here use $dm=dA/\pi$. Let $H_{\lambda,p}$ be the locus of quadratic rational maps with a marked attracting fixed point of multiplier $\lambda\in\mathbb D$ and a **different** attracting cycle of exact period $p$. Use the parameter $\sigma$ equal to the product of the two remaining fixed-point multipliers, counted with multiplicity. Put $a_p(\lambda)=m(H_{\lambda,p})$. In particular
$$
                    \sum_p a_p(0)=16\,m(M)
$$
by [the exceptional area theorem](swarm/exceptional/ZeroExceptional.lean).

For the parabolic family
$$
                  G_T(y)=y+T+1/y,\qquad B=1-T^2 ,
$$
write $h_p$ for the area in the **$B$-plane** where there is a finite attracting cycle of exact period $p$. The signs of $T$ are conjugate by a half turn. Write $h=\sum_p h_p$ and $h^+$ for the area where the two critical points do not both enter the parabolic basin at infinity. We keep the two areas distinct until the final step. In particular $h_1=1$ since the multiplier at the finite fixed point is $B$.

Write $\langle\cdot\rangle$ for the mean over $\lambda=r e^{i\theta}$, $\delta=1-r$, and define
$$
 b_q=\frac1{4q^4}\sum_{\operatorname{ord}(\omega)=q}|1-\omega|^4,\qquad
 C=\sum_{q\ge1} b_q=\frac{6\zeta(3)-23/4}{4\zeta(4)} .
$$
Then for each $p$ and every $0\le x\le1$,
$$
 \boxed{\begin{aligned}
 \lim_{r\uparrow1}\delta^3\langle a_p(\lambda)\rangle
      &=\sum_{q\mid p} b_q h_{p/q},\\
 \lim_{r\uparrow1}\delta^3\left\langle\sum_{p\ge1}x^p a_p(\lambda)\right\rangle
      &=\sum_{q\ge1} b_q\sum_{j\ge1} h_j x^{qj}.
 \end{aligned}}                                                       \tag{1}
$$
At $x=1$ this gives the full angular coefficient $Ch$. This last case uses [the parabolic residual proof](Parabolic.md), which uses polynomial exceptional nullity. Without that input the liminf is at least $Ch$ and the limsup at most $Ch^+$. These are statements about the outer circle of the $\lambda$ disk. They do not yet evaluate the center of the disk, where the original question lives.

The underlying degeneration of the maps is classical. See [Epstein, Bounded Hyperbolic Components of Quadratic Rational Maps, §§3–4](https://arxiv.org/pdf/math/9709225#page=9). We include the needed formulas and the estimates to pass from this degeneration to area averages.

## 1. Coordinates and elementary exceptions

Move the marked fixed point to zero and another fixed point to infinity. Up to a dilation the map and the multipliers satisfy
$$
 F(z)=\frac{z(z+\lambda)}{1+\mu z},\qquad
 \nu=\frac{2-\lambda-\mu}{1-\lambda\mu},\qquad
 \sigma=\mu\nu,\qquad \mu+\nu=2-\lambda+\lambda\sigma .
$$
The formula follows by differentiation at the third fixed point. The two choices of root of the quadratic for $\mu,\nu$ give the same marked class by interchanging the two unmarked points and renormalizing. Repeated fixed points cause at most finitely many exceptional values of $\sigma$ and do not affect the area. When $\lambda=0$, inversion gives $z\mapsto z(z+\mu)$, a translate of the polynomial $z^2+c$ with $4c=\mu(2-\mu)=\sigma$.

An attracting cycle and a parabolic basin each require a critical orbit, so the areas for different periods can be added in either family. The parabolic parameters $B$ with $|T|$ large have both critical points tending directly into the parabolic basin. Indeed $y=\pm1$ maps to $T\pm2$ and the real part in coordinates $u=y/T$ then increases by at least $1/2$ at each subsequent step. Thus $h^+$ is finite. Convergence into this basin means that the iterates tend to infinity without landing on it. Parameters of a critical landing at infinity are a countable exceptional set, since each finite equation is rational and fails for large $|T|$.

We may discard parameters $T$ with a finite neutral cycle. For each fixed period the finite points and multipliers are algebraic functions of $T$. No branch has constant unit modulus. Indeed for any fixed $p$ and large $|T|$, a finite cycle of period at most $p$ must visit $|y|\le1/|T|$, by summing $T+1/y$ around the orbit. Every point of the cycle either has $|y|\le4/|T|$ or has $|y|>|T|/2$, since in the gap its next iterate has $\Re(y_{\rm next}/T)>1/4$ and then escapes. The former points have derivative modulus at least $|T|^2/16-1$, the others at least $1-4/|T|^2$. Thus all such multipliers have modulus above one. Continuation along the finite algebraic cover and the real analytic level set criterion show the asserted nullity. This argument concerns finite cycles only.

For $|\lambda|>1/2$ and sufficiently large $|\sigma|$, take $\mu$ to be the bounded root. Uniformly in this range the quadratic formula, or Rouché on a large fixed circle, gives $\mu=1/\lambda+O(1/|\sigma|)$. Set $t^2=1-\lambda\mu$ and $\kappa_\lambda=-(1-\lambda)^2/\lambda^2$. Substitution gives
$$
 \sigma=\frac{\kappa_\lambda}{t^2}+O(1),\qquad
       0<|t|\lesssim\frac{|1-\lambda|}{\sqrt{|\sigma|}}.               \tag{2}
$$
In $x=-z/\lambda$ the map and critical points are
$$
 f(x)=\lambda x\frac{1-x}{1-x+t^2x},\qquad x_\pm=\frac1{1\pm t}.       \tag{3}
$$

## 2. Concentration on small arcs

We need a bound that is uniform even as the second period tends to infinity. Put $l=|t|$, $\lambda=r e^{i\theta}$. There is an absolute $C_0$ such that a second attracting cycle for (3) requires
$$
 l>\delta/32,\qquad
     |1-e^{ij\theta}|\le C_0 l^2/\delta
          \quad\text{for some }1\le j\le C_0 l/\delta .              \tag{4}
$$
We only need this for $\delta$ small and $l$ small. It suffices to show the two critical points both tend to zero when the requirements fail. Their first images are $\lambda/(1\pm t)^2$. If $l\le\delta/32$ both images belong to $|x|\le1-\delta/2$, where $|t^2x/(1-x)|\le\delta/512$ and (3) contracts the modulus uniformly.

Suppose now that $l>\delta/32$. Take $B_0=10^4$, $K=10^8$,
$$
 \eta=K l^2/\delta,\qquad L=\lceil B_0 l/\delta\rceil,\qquad
 J=\max(L,\lceil16 l^2/\delta^2\rceil).
$$
If $\eta\ge 1/100$, (4) follows by increasing $C_0$. Otherwise suppose $|1-e^{ij\theta}|>8\eta$ for all $1\le j\le L$. We have $J\delta<\eta/10$ from these choices, using $l>\delta/32$. Call a time $j\ge1$ close if $|1-e^{ij\theta}|\le4\eta$. There are none through $L$, and any two are separated by more than $L$ by the triangle inequality.

Write $x_j=f^j(x_\pm)$. For $1\le j\le J$ we claim
$$
                 |x_j-\lambda^j|\le4l+\tfrac1{16}j\delta .           \tag{5}
$$
This holds for the first image. Assuming the bounds to date, $|x_j|\le2$. At any nonclose time, $|1-\lambda^j|> 4\eta-j\delta$ and $|1-x_j|\ge\eta$ by (5). At a close time $j>L$, the radial bound $1-r^j\ge 3j\delta/4$ yields $|1-x_j|\ge j\delta/2$. From (3) the one-step error $|x_{j+1}-\lambda x_j|$ is at most $8l^2/|1-x_j|$, since $2l^2\le |1-x_j|/2$ in either case. Thus in reaching time $n\le J$ the errors after the first image cost at most
$$
             8n l^2/\eta+(n/L)\,16l^2/(L\delta)
          \le (8/K+16/B_0^2)n\delta,
$$
which closes the induction. At $J$ we have $|x_J|\le 1-J\delta/2\le1-8l^2/\delta$. On that smaller disk, $|t^2 x/(1-x)|\le\delta/8$, so the orbit tends to zero. This proves (4).

Set $s=\delta^2\sigma$. With $H_\lambda=\bigcup_p H_{\lambda,p}$ the expression of interest becomes
$$
 \delta^3\langle m(H_\lambda)\rangle
    =\delta^{-1}\int_{\mathbb C}\left\langle
           \mathbf1_{\{s\in\delta^2 H_\lambda\}}\right\rangle\,dm(s).
$$
For $|\sigma|$ sufficiently large, (2) and (4) imply $|s|\le C_1|1-\lambda|^2$ and $l\le C_2\delta/\sqrt{|s|}$. Hence the allowed angles satisfy
$$
 |1-e^{ij\theta}|\le C_3\delta/|s|,\qquad
                 1\le j\le C_3/\sqrt{|s|}
$$
for some $j$. Each angular set has normalized length at most $C_4\delta/|s|$ by measure preservation under the circle power map. The union has length at most $C_5\delta/|s|^{3/2}$. The same bound covers the bounded $\sigma$ region by enlarging the constant, as the right side there exceeds one. Consequently the whole integral is bounded, and
$$
 \delta^{-1}\int_{|s|\le u}
      \left\langle\mathbf1_{\{s\in\delta^2 H_\lambda\}}\right\rangle\,dm(s)
                      \lesssim\sqrt u .                              \tag{6}
$$
For fixed $u>0$, $|s|>u$ leaves only a finite list of roots of unity and angles at distance $O_u(\delta)$ from them. The root 1 can be omitted for small enough $\delta$, since there $|s|\le C_1|1-\lambda|^2\to0$. This estimate uses no period cutoff.

## 3. The limit near one root

Fix $\operatorname{ord}(\omega)=q\ge2$, bounded real $v$, $s\ne0$, and take
$$
 \lambda=(1-\delta)\omega e^{i\delta v},\qquad \sigma=s/\delta^2 .
$$
By (2), $t/\delta\to\beta$ with $\beta^2=\kappa_\omega/s$ after a choice of the sign. Put
$$
 T=\lim\frac{\lambda^q-1}{t}=\frac{q(-1+iv)}{\beta},\qquad
 B=1-\frac{q^2(-1+iv)^2s}{\kappa_\omega}.                             \tag{7}
$$
Near $x=1+ty$, on compact subsets of $0<|y|<\infty$, the first step gives $\lambda(1+t(y+1/y)+O(t^2))$. The next $q-1$ steps are away from 1 at their inputs, with errors $O(t^2)$ relative to multiplication by $\lambda$. Consequently
$$
               \frac{f^q(1+ty)-1}{t}\longrightarrow G_T(y)             \tag{8}
$$
locally uniformly there, also with derivatives.

For fixed $p$, for almost every $s$ we claim
$$
 \mathbf1_{\{s\in\delta^2 H_{\lambda,p}\}}
       \longrightarrow
 \begin{cases}
  \mathbf1_{\{B\ \text{has a finite attractor of period }p/q\}},
                                              &q\mid p,\\
  0,& q\nmid p .
 \end{cases}                                                         \tag{9}
$$
The exclusions in §1 apply by (7). In the forward construction, every finite attracting cycle of $G_T$ avoids 0 and persists under (8) by the implicit function theorem or Rouché. Its distinct points remain distinct, and the intermediate stages near $\omega^j$, $1\le j<q$, are separated from the rescaling disk. Thus its period is multiplied by $q$.

Conversely take an attracting $p$-cycle along a sequence $\delta\to0$. It avoids $0,\infty$ since the former is the marked fixed point and the latter has multiplier $\mu=(1-t^2)/\lambda$ of modulus greater than one. Pass to limits of all the points in the sphere and of the rescaled values $y=(x-1)/t$. Some point has bounded $y$. Otherwise at every point $f(x)/x=\lambda(1+o(t))$, so multiplication around the cycle gives $\lambda^p-1=o(t)$. This is impossible since $|\lambda^p-1|\ge1-r^p\sim p\delta$.

No rescaled value can tend to zero. Indeed
$$
 f'(x)=\lambda\frac{(1-x)^2-t^2x^2}{(1-x+t^2x)^2}.
$$
Its modulus tends to infinity when $y\to0$, to one for $y\to\infty$ and to $|1-1/y^2|$ for a finite nonzero limit $y$. A divergent factor in a bounded product forces some other rescaled limit to be $1$ or $-1$. Starting at that point, (8) and the separation of the intermediate stages propagate the orbit forward around the cycle without any limiting zero, since by §1 the critical orbits of $G_T$ avoid 0. This is a contradiction.

Starting at a bounded rescaled point we can now follow (8) repeatedly. It forces $q\mid p$ and gives a finite periodic point of $G_T$ of period dividing $p/q$. The multiplier over those $p/q$ returns has modulus at most one and hence less than one by the neutral exclusion. The exact period cannot decrease, since the fixed point of that iterate is simple and continuation of the shorter cycle already provides its unique nearby fixed point. This proves (9).

For the union over periods there is also a uniform exclusion on the parabolic escape locus. Suppose both critical points of $G_T$ tend to infinity without landing. Along each such orbit $y_j/j\to T$ by summing the recurrence, so
$$
       \Re(\beta y_j)/j\longrightarrow \Re(\beta T)=-q .
$$
The critical points of (3) start at rescaled coordinates tending to $\pm1$. For each take $j$ large enough that $\Re(\beta y_j)<-10(1+|\beta|^2)$. By (8) their images after $qj$ steps have moduli $1+\delta\Re(\beta y_j)+o(\delta)$ and hence belong to $|x|\le1-8|t|^2/\delta$ for sufficiently small $\delta$. The contracting disk at the end of §2 now applies. We obtain for almost every $s$ at each fixed $v$
$$
 \mathbf1_{\{B\ \text{has a finite attractor}\}}
  \le\liminf_{\delta\downarrow0}\mathbf1_{\{s\in\delta^2H_\lambda\}}
  \le\limsup_{\delta\downarrow0}\mathbf1_{\{s\in\delta^2H_\lambda\}}
  \le\mathbf1_{\{B\ \text{outside the two-critical escape locus}\}}. \tag{10}
$$

## 4. The coefficient in the area sum

By (6) we can first restrict to $|s|>u$ with error $O(\sqrt u)$. There are only finitely many angular windows, disjoint for small $\delta$, and in each we integrate with measure $dm(s)\,dv/(2\pi)$ after the substitutions of §3. Use (9) and bounded convergence, or the one-sided Fatou bounds in (10). Then let $u$ decrease to zero. To spell out this exhaustion, choose the finite root list and the bounds on $|v|$ increasing to include every root of order at least two and every finite interval. They can always be enlarged for fixed $u$. Outside the chosen windows the integrand at $|s|>u$ vanishes eventually. The $s$ integrals use a common bounded disk by (2) and (4), which can be enlarged to include all the limiting sets by (7) and boundedness of the parabolic locus.

The factor converting $dm(B)$ to $dm(s)$ is $|\kappa_\omega|^2/(q^4(1+v^2)^2)$ by (7). Since $|\kappa_\omega|^2=|1-\omega|^4$ and
$$
 \int_\mathbb R\frac{dv}{2\pi(1+v^2)^2}=\frac14 ,
$$
the sum over the roots gives the first line of (1) and the bounds at $x=1$. For $0\le x<1$ the omitted periods above $P$ cost $O(x^{P+1})$ uniformly near $r=1$ by §2. This proves the second line. Sending $x\uparrow1$ afterward is monotone convergence. Finally [the parabolic residual argument](Parabolic.md) gives $h^+=h$, so the bounds agree when $x=1$ is taken at the outset.

To evaluate $C$, use $c_q(k)=\sum_{\operatorname{ord}(\omega)=q}\omega^k$. Expansion gives $4q^4b_q=6\varphi(q)-8c_q(1)+2c_q(2)$. The geometric sum over all $q$-th roots and divisor inversion give $c_q(k)=\sum_{d\mid(q,k)}d\,\mu(q/d)$ where $\mu$ is the Möbius function. Thus
$$
 \sum_{q\ge1}\frac{\varphi(q)}{q^4}=\frac{\zeta(3)}{\zeta(4)},\qquad
 \sum_{q\ge1}\frac{c_q(k)}{q^4}=\frac{\sum_{d\mid k}d^{-3}}{\zeta(4)}
                       \quad(k>0).
$$
All sums are absolutely convergent. This gives the claimed finite expression for $C$.

One can also remove the angular factor $|1-\omega|^4$ entirely. For every integer $k$,
$$
 \lim_{r\uparrow1}\delta^3\left\langle
      \frac{e^{ik\theta}}{|1-\lambda|^4}\sum_{p\ge1} a_p(\lambda)\right\rangle
   = \frac{h}{4\zeta(4)}
         \begin{cases}
          \zeta(3)&k=0,\\
          \sum_{d\mid |k|}d^{-3}&k\ne0 .
         \end{cases}
$$
For this formula include the direction 1. Use $s=\delta^2\sigma/|1-\lambda|^2$ and the proof of angular tightness in [Root motion, §4](RootMotion.md). It uses only the earlier parts of this note. For $\omega\ne1$ the limiting change from $s$ to $B$ has derivative modulus $q^2(1+v^2)$, and at 1 it is $B=(1+v^2)s$. The resulting angular measure has mass $h/(4q^4)$ at each root of exact order $q$, now including $q=1$. The same divisor sums evaluate its Fourier coefficients.

## 5. Why this does not yet give the area at the center

The leading coefficient at the outer circle is different data from the area at $\lambda=0$. Even at period one the distinction is exact. A second fixed multiplier $w$ gives $\sigma=w(2-\lambda-w)/(1-\lambda w)$, univalent for $|w|<1$ since the third fixed point cannot also attract and the two inverse roots correspond to the two other fixed multipliers. Its expansion is
$$
       \sigma=2w-w^2-\sum_{k\ge1}\lambda^k w^k(1-w)^2 .
$$
Taking the squared derivative in $w$, integrating in the disk and averaging in the argument of $\lambda$ gives
$$
 \langle a_1(\lambda)\rangle=6+\sum_{k\ge1}6(k+1)r^{2k}
                           =\frac6{(1-r^2)^2}.
$$
Hence the entire term of size 6 at the center is invisible in (1). In contrast, $a_2$ contributes $b_2 h_1=1/4$ at the outer scale. The actual multiplier of the unique two-cycle is $4+2\lambda-\lambda^2+(1+\lambda)^2\sigma$ by dividing $F^2(z)-z$ by the fixed point equation and multiplying the two derivatives. Thus $a_2(\lambda)=|1+\lambda|^{-4}$, with mean $(1+r^2)/(1-r^2)^3$, in agreement with that value.

For an odd prime $p$ the outer coefficient is exactly $3/(2p^3)$ since $h_1=1$. At most $p-1$ labels of that period contribute to it. Indeed at each primitive $p$th root there is only the parabolic main component in the limit. To see the label count directly, take a compact rectangle $|v|\le N$, $|B|\le 1-1/N$ in (7). The finite fixed point $-1/T$ is uniformly attracting. For small enough $\delta$ its continuation gives a second attractor of period $p$ on the entire rectangle. The image of this rectangle times a small open interval in $\delta$ is connected and therefore lies in one bidisk label. Exhaustion by nested rectangles gives a single label at each such root. Formula (9), the angular tail and bounded convergence show that all other labels have zero contribution. There are $2^{p-1}-1$ polynomial labels of period $p$ by the center count in §6. Thus at least $2^{p-1}-p$ entire components of positive central area are invisible in this limit.

[The simultaneous deformation](RootMotion.md) gives a separate interpolation starting at every actual polynomial component. Its endpoint still requires parabolic moments and the change in area under deformation.

## 6. What the signed derivative sum gives

For $p\ge2$ let $\Sigma_U(\lambda,w)$ denote the parameter $\sigma$ of the map in label $U$ with marked fixed multiplier $\lambda$ and other attracting multiplier $w$. These are bidisk charts by [Bassanelli and Berteloot, Theorem 5.2](https://arxiv.org/pdf/0801.2590#page=16). They are labeled by polynomial components at $\lambda=0$. There is an exact identity
$$
       \sum_{\operatorname{per}U=p}\partial_w\Sigma_U(\lambda,w)
                   =K_p(\lambda)=\frac{\lambda^{p-2}(1-\lambda)^2}
                                            {(1-\lambda^p)^2}.        \tag{11}
$$

Use two conjugate coordinates
$$
 f_{\lambda,c}(z)=c+\frac{z^2}{1+\lambda z},\qquad
 \sigma=2(2-\lambda)c-\lambda^2c^2,
 \qquad G_{\lambda,A}(z)=\frac{z+A+1/z}{\lambda},\quad
 A=\lambda-2+\lambda^2c .
$$
For $\lambda\ne0$ the change $z\mapsto1+\lambda z$ gives $G$. Also $A^2=(2-\lambda)^2-\lambda^2\sigma$. Fix $0<|\lambda|<1$. The exact-period multiplier polynomial
$$
       Q_p(\sigma,w)=\prod_{\mathcal O\ {\rm exact}\ p}
                         (w-\Lambda_{\mathcal O})
$$
is a polynomial in $\sigma,w$. Indeed its coefficients are single-valued algebraic functions of $A$ at generic parameters. They are even by conjugacy. Over bounded $A$, finite periodic orbits are bounded above in modulus, by the equation at a point of maximal modulus and $|\lambda|<1$. Their moduli are bounded below by solving for $1/z$. Thus all finite singularities of the coefficients are removable. These same bounds give polynomial growth at infinity.

For large $A$ write $y_i=z_i/A$, $\tau=A^{-2}$. The orbit equations are
$$
             y_i(y_i+1-\lambda y_{i+1})+\tau=0.
$$
At $\tau=0$ mark the sites with $y_i=0$. At all other sites $y_i=\lambda y_{i+1}-1$. If the next mark is $n$ steps ahead this is $-S_n$, $S_n=1+\lambda+\cdots+\lambda^{n-1}$. The unmarked constant solution is $-1/(1-\lambda)$. Each choice of marks is nonsingular, since the linearization is triangular along each gap, with nonzero factors $S_n$ at the marks, and the unmarked equation has $1-\lambda^p\ne0$. This gives all $2^p$ finite fixed points of the $p$th iterate. Exact cycles correspond to primitive binary necklaces. If there are $r$ marks and the successive gaps are $n_i$, then $y_i=-\tau/S_{n_i}+O(\tau^2)$ at each mark. The multiplier satisfies
$$
  \Lambda_{\mathcal O}
       =\lambda^{-p}(-A^2)^r\prod_{i=1}^r S_{n_i}^2
                   (1+O(A^{-2}))
       \sim\lambda^{2r-p}\sigma^r\prod_{i=1}^r S_{n_i}^2 .
$$
The sum of the $r$ over primitive necklaces is half the number of primitive ordered words by complementation. This equals $d_p=\frac12\sum_{d\mid p}\mu(d)2^{p/d}$ by counting polynomial centers. Indeed $f_c^p(0)$ is monic of degree $2^{p-1}$ and has simple roots since its derivative is $1$ modulo $2$. Count exact periods by divisor inversion. In particular $Q_p$ has degree $d_p$ in $\sigma$ and leading coefficient independent of $w$. For generic $w\in\mathbb D$ its $d_p$ distinct roots are exactly the given attracting sheets.

The power sum $\sum_U\Sigma_U^j$ is therefore polynomial in $w$ of degree at most $j$. To see the degree, at infinity an orbit with $r$ marks gives $r$ inverse branches of size $O(|w|^{1/r})$. Only the unique one-mark necklace gives linear growth and it contributes $\lambda^{p-2}w/S_p^2+O(1)$. Taking $j=1$ proves (11), including $\lambda=0$ by continuation.

Summing period by period gives a classical Lambert series,
$$
   \sum_{p\ge2}K_p(\lambda)
     =\frac{(1-\lambda)^2}{\lambda^2}
                     \sum_{m\ge1}\sigma_1(m)\lambda^m-\frac1\lambda ,
$$
where $\sigma_1$ is the divisor sum and the apparent pole at zero is removable. The signed formula has $K_p(1)=1/p^2$ but $K_p(0)=0$ for every $p\ge3$. At the polynomial slice all the area in these periods is in the part lost on taking the signed mean.

More precisely, let $d_p$ be the number of labels. At any $\lambda$ subtract the common mean $K_p(\lambda)/d_p$ from each derivative before integrating its squared modulus in the $w$ disk. The total decreases by $|K_p(\lambda)|^2/d_p$. For $p\ge3$ the angular mean of this decrease is
$$
   \frac{r^{2p-4}(1+4r^2+r^4)(1+r^{2p})}{d_p(1-r^{2p})^3}.
$$
Indeed in $K_p=\sum_{j\ge1}j\lambda^{pj-2}(1-\lambda)^2$ the triples of coefficients are disjoint. For an odd prime this term contributes just $1/d_p$ of the leading outer value, compared with zero at the center.
