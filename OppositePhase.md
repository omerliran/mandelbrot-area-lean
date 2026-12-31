# Inverting the full oscillatory moment matrix

Informal argument, 31 December 2026. The matrix of [Fresnel](Fresnel.md) moments has an exact inverse in terms of the opposite phase. We compute both limits on the critical orbit. For example, the first entry of the matrix tends to the normalized area of $M$ and the first entry of its inverse tends to the normalized area of the **inverted exterior**. The latter is strictly below the answer one would get by inverting the limiting positive moments. This identifies a surviving contribution from degrees going to infinity.

## 1. Finite identity

Take a real monic polynomial $P$ of degree $d\ge2$. Use $e(z)=(1,z,\ldots,z^{d-2})^t$, $dm=dA/\pi$. In this note $t$ as a superscript means transpose. For $\lambda\ne0$ let
$$
  G_P(\lambda)=\int_{\mathbb C}^{\rm osc}
           e(z)\overline{e(z)}^t
              \exp\!\left(i\lambda P(z)+i\bar\lambda\overline{P(z)}\right)
                                                                      dm(z).
$$
Use a fixed smooth radial cutoff in $P(z)/T$, compactly supported and one near zero, then send $T\to\infty$. At high polynomial degrees a sharp cutoff need not converge.

Write $[z^{-1}]$ for the Laurent coefficient at infinity. Define $B,A$ by
$$
    B_{ij}=[z^{-1}]\frac{z^{i+j}}{P'(z)},\qquad
    e(x)^t A e(y)=\frac{P'(x)-P'(y)}{x-y} .
$$
Then $A=B^{-1}$. Indeed taking $[x^{-1}]$ after multiplying the last quotient by $x^i/P'(x)$ gives $y^i$ for $0\le i\le d-2$. The exact inverse is
$$
        \boxed{\displaystyle
        G_P(\lambda)^{-1}=|\lambda|^2 A G_P(-\bar\lambda) A.}       \tag{1}
$$
This is an identity of the full $(d-1)$ by $(d-1)$ matrices. In particular $\left|\det G_P(\lambda)\right|=(d|\lambda|)^{-(d-1)}$ since $G_P(-\bar\lambda)=\overline{G_P(\lambda)}$ by real symmetry and $|\det A|=d^{d-1}$.

Here and below we use both variables of [the separation formula](Fresnel.md#1-the-separation). Write $X$ for the inverse $P(X(\zeta))=\zeta^d$, $X(\zeta)\sim\zeta$. Define
$$
 \begin{aligned}
       \zeta X'(\zeta) X(\zeta)^i&=\sum_m c_{im}\zeta^{-m},\\
       Y(v)_{ir}&=\sum_{m\equiv r\bmod d}
                       c_{im}v^{m/d}/\Gamma(1+m/d),\\
       K_{rr}&=-\frac{\pi}{d}(\cot(\pi r/d)-i),\quad
       S_{rs}=\mathbf1_{r+s=d},\qquad C=SK .
 \end{aligned}
$$
Here $K$ is diagonal, $0\le i\le d-2$ and $1\le r,s<d$. The first series has $m\ge-i-1$, with no multiples of $d$. Indeed the trace of $X^{i+1}$ on the $d$ branches is constant by Newton's identities and $i+1<d$. We have
$$
      G_P(\lambda)=Y(v) K Y(w)^t,\qquad v=i\lambda,\quad w=i\bar\lambda
                                                                     \tag{2}
$$
with arguments summing to $\pi$.

Apply [Fresnel §§2–3](Fresnel.md#2-the-ordinary-interior-integral-is-the-exact-finite-part) with $c_{im}c_{jl}$ replacing $ml a_m\bar a_l$ and primitives of $z^iP^k$ and $z^jP^h$. For convergence near infinity use a smooth partition in $u=P(z)$ into dyadic annuli of radii $L$. Three integrations by parts in the phase direction on each annulus for powers $u^{-1-\alpha}\bar u^{-1-\beta}$ give
$$
           O_\lambda\big((1+|\alpha|+|\beta|)^3 L^{-3-\Re(\alpha+\beta)}\big).
$$
This works uniformly with the cutoff and suffices for $\alpha,\beta\ge-1+1/d$. It continues the single-term formula into the required extra strip, permits the same exterior summation and proves cutoff independence.

## 2. Cancellation at every nonnegative order

Write $-v$ with argument increased by $\pi$ in the first identity, decreased by $\pi$ in the second. Then
$$
  Y(v) C Y(-v)^t=B/v,\qquad
  Y(v) C^t Y(-v)^t=-B/v.                                           \tag{3}
$$
For the first identity an index pair $m,l$ contributes at power $h=(m+l)/d$, an integer at least $-1$. With $\alpha=m/d$, the factor multiplying $c_{im}c_{jl}$ is
$$
        \frac{\pi(-1)^h}
        {d\sin(\pi\alpha)\Gamma(1+\alpha)\Gamma(1+h-\alpha)}
               =\frac1{d\prod_{k=0}^h(\alpha-k)} .
$$
For $h=-1$ it equals $1/d$. The coefficient is thus $[\zeta^d](\zeta X')^2 X^{i+j}/d=B_{ij}$ by changing variable in the residue. For $h\ge0$ decompose in simple fractions at $0,\ldots,h$. For each $0\le k\le h$ separately,
$$
                   \sum_{m+l=hd} \frac{c_{im}c_{jl}}{kd-m}=0 .
$$
Indeed this is the contour residue after substituting $z=X(\zeta)$ in $Q(z)z^jP(z)^{h-k}\,dz$, where $Q'=z^i P^k$. The form is polynomial. The integration constant contributes zero. This proves the first identity. Decreasing the argument and swapping $C$ with $C^t$ negates the factor, proving the other.

In (2) use the first identity of (3) on the left and the second on the right. Since $C K^{-1} C=K$ this gives
$$
 (Y(v)K Y(w)^t)^{-1}
      =-vw A Y(-w) K Y(-v)^t A .
$$
The new pair of arguments again sums to $\pi$, proving (1).

The full determinant also has a simple phase. Put $N=d-1$ and $S_P=\sum_{P'(\xi)=0}P(\xi)$ with multiplicities. Then
$$
              \det G_P(\lambda)=(d|\lambda|)^{-N}
                         \exp(2i S_P\Re\lambda).                    \tag{4}
$$
For a polynomial $h$ let $Y_h$ denote the row obtained by inserting $h(X)$ instead of $X^i$, ignoring all multiples of $d$ for any degree. Shifting Laurent exponents by $d$ and using the gamma recurrence gives $Y_h'=Y_{Ph}$ and $Y_{h'}+vY_{P'h}=0$, the latter by differentiating $h(X)$ in $\zeta$. Divide $z^iP=U_i P'+V_i$ with $\deg V_i<d-1$. The system for $Y'$ has rows the coefficients of $V_i-v^{-1}U_i'$. The trace of multiplication by $P$ modulo $P'$ is $S_P$ by triangular multiplication in each local factor. The leading term of $U_i$ is $z^{i+1}/d$. Thus the logarithmic derivative of $\det Y$ is $S_P-N/(2v)$. Reverse the columns and factor out $v^{-q/d}$ from column $q=d-r$. At zero the remaining matrix is lower triangular, with diagonal $1/\Gamma(1-q/d)$. Gamma multiplication gives
$$
   \det Y(v)=(-1)^{N(N-1)/2}\frac{\sqrt d}{(2\pi)^{N/2}}
                                 v^{-N/2}e^{vS_P}.
$$
Now use $\det K=(2\pi i)^N/d^{N+1}$ by the product over nontrivial roots of unity. This proves (4).

## 3. Two limits

Take the original polynomials $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $d=2^n$. Choose $\lambda_n\ne0$ with
$$
      |\lambda_n|\to0,\qquad \frac1d\log(1/|\lambda_n|)\to s\ge0 .
$$
Write $M_s$ for the closed exterior Green sublevel at $s$, so $M_0=M$, $G_n=G_{P_n}(\lambda_n)$. Then, for each fixed $i,j$,
$$
                     (G_n)_{ij}\to\int_{M_s}z^i\bar z^j\,dm(z).     \tag{5}
$$
For $a,b$ in the interior of $M_s$, locally uniformly, we have
$$
 \boxed{\displaystyle
       e(a)^t G_n^{-1}\overline{e(b)}
            \longrightarrow
        \int_{\mathbb C\setminus M_s}
                  \frac{dm(z)}{(z-a)^2(\bar z-\bar b)^2}.}          \tag{6}
$$
In particular all fixed entries of the inverse have limits, by Taylor expansion around zero.

First, either phase exponential, for $\lambda_n$ or $-\bar\lambda_n$, converges weakly against compactly supported integrable functions to $\mathbf1_{M_s}$. On $M$ this follows from $|P_n|\le2$. Outside $M$ use the [exterior comparison](FixedTargetMoments.md#outside-the-mandelbrot-set) $P_n(z)=\Phi(z)^d+O(1)$ for the exterior coordinate $\Phi$. One may replace the phase polynomial by $\Phi^d$ at a uniform $O(|\lambda_n|)$ cost in the exponential. For $\log|\Phi|<s$ use pointwise convergence. Strictly above level $s$, one integration by parts in the exterior variable proves weak convergence to zero on compact sets for smooth tests, hence by approximation for integrable tests. The level $s>0$ has area zero. The scaled polynomials $\lambda_nP_n$ and all their derivatives converge to zero locally uniformly inside $M_s$ by Cauchy.

For (5) and below, any fixed polynomial growth at infinity is harmless. Take a smooth cutoff to the region $|z|\ge R$ for $R>4+2e^s$. There
$$
 |P_n'(z)|\ge d(|z|-2)^{d-1},\qquad
 |P_n''(z)/P_n'(z)|\le (d-1)/(|z|-2).
$$
Use confinement of the zeros and Gauss–Lucas. Integration by parts dividing by $i\lambda_n P_n'$ makes this exterior term tend to zero for any test and its first derivatives bounded by fixed polynomial growth there. The derivative of the remote cutoff in $P_n/T$ costs at most $C d/(|z|-2)$ by the logarithmic derivative estimate for $P_n$. This proves (5).

To prove (6), first keep $a\ne b$. Suppress the subscript $n$, put $v=i\lambda$, $w=i\bar\lambda$ and
$$
 E=\exp(-wP-v\bar P),\qquad
 D_a(z)=\frac{P'(z)-P'(a)}{z-a},\qquad
 L_a(z)=\frac1{(z-a)^2}+\frac{wP'(a)}{z-a},\quad
 L_b^*(z)=\frac1{(\bar z-\bar b)^2}+\frac{v\overline{P'(b)}}{\bar z-\bar b}.
$$
We claim
$$
   e(a)^tG_P(\lambda)^{-1}\overline{e(b)}
     =-vw\int_{\mathbb C}^{\rm osc} E D_a\overline{D_b}\,dm
     =-\int_{\mathbb C}^{\rm osc} E L_a L_b^*\,dm .                 \tag{7}
$$
The last integral also uses circular principal values at the two separate points. The first equality follows from (1). For the second integrate by parts in $z$ using $\partial_z E=-wP'E$. This replaces $w D_a$ by $-L_a$ since $\overline{D_b}$ is antiholomorphic. Integrate in $\bar z$ next. The only possible extra term at $a$ vanishes. Indeed with Dirac masses for ordinary area,
$$
            \bar\partial L_a=-\pi\partial\delta_a+
                                        \pi wP'(a)\delta_a
$$
annihilates $E/(\bar z-\bar b)$ near $a$. This proves (7). Derivatives of the remote cutoff contribute zero in the limit for each fixed polynomial. On $|P|\asymp T$ the branch derivatives in the variable $u=P$ of order $j$ of all these amplitudes have size $O(T^{C-j})$ for a fixed $C$, by their convergent Laurent expansions. Arbitrarily many integrations by parts there give the assertion.

At separated points the local principal values converge with the integrands after smooth factors converge in $C^1$, by subtracting the value at the pole in a small disk. This applies near both $a$ and $b$ since $E\to1$ smoothly inside $M_s$. Elsewhere use (5)'s weak and exterior estimates. The right side of (7) tends to
$$
            -\int_{M_s}^{\rm pv}\frac{dm(z)}{(z-a)^2(\bar z-\bar b)^2}.
$$
The same principal value over the plane is zero at distinct points. Integrate the $z$ derivative of $-1/((z-a)(\bar z-\bar b)^2)$ off small disks. Both small boundary terms vanish by angular integration, and the large circle gives zero in the limit. This proves (6) off the diagonal. Convergence is uniform on compact subsets away from the diagonal by the same estimates and compactness of the families of remaining smooth tests. On small disks inside $M_s$ apply Cauchy in $a$ on a larger circle keeping $b$ in the smaller disk. This gives the locally uniform statement on the diagonal as well.

## 4. A strictly positive gap at the first entry

For $s=0$ let $T_k=(\int_M z^i\bar z^j\,dm)_{0\le i,j<k}$. Then
$$
 \boxed{\displaystyle
  \lim_n (G_n^{-1})_{00}=\int_{M^c}|z|^{-4}\,dm
       \le \frac{784}{225}<4=\lim_k(T_k^{-1})_{00}.}               \tag{8}
$$
For the inequality invert about zero. The complement of the open main cardioid $c=u/2-u^2/4$, $|u|<1$, has inverted area
$$
    4-\sum_{j\ge1}j/4^j=32/9
$$
by the exterior area theorem applied to $2w+1/(1-1/(2w))$, $|w|>1$. The inverted period-two disk $|c+1|<1/4$ has radius $4/15$. Deduct its area as well.

Here is a direct justification of the last limit. The diagonal inverse entry is the supremum of $|q(0)|^2/\int_M |q|^2\,dm$ over nonzero polynomials of degree below $k$. The main cardioid alone bounds this by 4 via its disk map and the mean value inequality. For $s>0$ the interior of $M_s$ is simply connected with analytic boundary. Write $h_s$ for its map from the unit disk, normalized at zero with positive derivative. Then $h_s'(0)\to1/2$ as $s\downarrow0$. Indeed Schwarz gives $h_s'(0)\ge1/2$, while every subsequential normal limit is open with image inside $M$, hence inside the main cardioid. The last inclusion follows from the component of zero in the interior of $M$ being the main cardioid. To see it, the bounded critical orbit functions on this component converge to a holomorphic fixed point by normality and uniqueness on the cardioid. If the fixed point were repelling on any open subset, convergence would force the orbit to hit it exactly, impossible on an open set by countability of the roots of $P_{n+1}-P_n$. The maximum principle now makes the multiplier strictly attracting throughout.

For each $s>0$ the derivative of $h_s^{-1}$ is holomorphic on a neighborhood of $M$ and its squared integral over $M_s$ equals one. Approximate this derivative uniformly on $M$ by polynomials using connectedness of the complement. The limiting supremum is therefore at least $1/h_s'(0)^2$ for every $s$, proving (8).

The gap can also be read from the exterior coordinate. Write
$$
      \frac1{\Psi(u)-a}=\sum_{j\ge1}f_j(a)u^{-j}.
$$
The right side of (6) is $\sum_{j\ge1} j f_j(a)\overline{f_j(b)}e^{-2js}$ by changing variable and differentiating. Thus the limit of the exact inverse gives the exterior Dirichlet norm. Replacing it by the inverse of the limiting positive form would lose at least $116/225$ at zero. The finite identity alone has not supplied an independent evaluation of the area.

## 5. Even the phase of the determinant can be matched

Let $0\le h<1$ and let $Q_d$ be the monic polynomial satisfying
$$
           Q_d(u+h/u)=u^d+h^d u^{-d}.
$$
The recurrence from $Q_0=2$, $Q_1=x$ is $Q_{d+1}=xQ_d-hQ_{d-1}$. Its critical values are $2(-1)^j h^{d/2}$ for $j=1,\ldots,d-1$, with multiplicities, by the substitution $u=\sqrt h e^{i\theta}$ or directly for $h=0$. Thus for even $d$ their sum is $-2h^{d/2}$. Replace $Q_d$ by
$$
           Q_d+\frac{S_{P_n}+2h^{d/2}}{d-1},\qquad d=2^n .
$$
This matches (4) for the critical sequence for every $\lambda$. The added constant stays bounded since $|S_{P_n}|\le2(d-1)$ by [the critical-value bound](DerivativeList.md).

For $s=0$ the same limits (5) and (6) hold with $M$ replaced by the filled ellipse of exterior map $u+h/u$. Indeed the polynomials before shifting are bounded by two there by the maximum principle and satisfy the exterior comparison by construction. Their zeros are in $[-2,2]$, so at large radius the derivative estimates are unchanged. Thus the first forward entry tends to $1-h^2$ and the inverse entry to
$$
                \sum_{m\ge0}(2m+1)h^{2m}
                             =\frac{1+h^2}{(1-h^2)^2}.
$$
The determinant constraint, even with its exact phase, permits both limits to vary.

For the arithmetic of this note and the companion formulas see the [exact checks](check_fresnel.py). They use the residue expression $c_{im}=[z^{-1}]z^iP^{m/d}$ by change of variable, and test the partial fractions of §2, the gamma recurrence for the differential system, and $AB=I$.
