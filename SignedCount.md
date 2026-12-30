# An integrable signed count near the fixed zero

Informal mathematics, December 30, 2026. Use [SimpleTwo](SimpleTwo.md) for notation and the classification of fixed orders. Here the time function is
$$
     S(t,c)=\sum_{j\ge0}\frac{t^j}{D_j(c)},\qquad
     D_j(c)=(f_c^j)'(c),\qquad f_c(z)=z^2+c ,
$$
continued from time zero. The prime in $D_j$ is spatial. For an attracting component $U$ of exact period $d$ let $g$ be the inverse multiplier, $b=g(0)$ and $\lambda$ the multiplier. Use $dm=dA/\pi$. For a noncentral parameter on $U$ and $0<r\le 1/8$ set
$$
     N(c,r)=\sum_{|t-2|<r}\operatorname{ord}_t S(\cdot,c).
$$
The order is positive at a zero and negative at a pole.

**Result.** There is an absolute constant $C$ such that
$$
 \boxed{\displaystyle
   \int_U\sup_{0<r\le1/8}|N(c,r)|\,dm(c)\le C d^3 m(U),\qquad
   \lim_{r\downarrow0}\int_U N(c,r)\,dm(c)=m(U).}                    \tag{1}
$$
The bound includes circles with a zero or a pole on them, using the open-disk convention. In contrast, the integral of the number of poles in any one of these disks is infinite even for the main cardioid. The cancellation in (1) is required **before** taking absolute values. As a consequence, if $a_d$ is the normalized area of all the components of period $d$, then for $|z|<1$
$$
       \lim_{r\downarrow0}\sum_{d\ge1} z^d
             \int_{\mathcal H_d} N(c,r)\,dm(c)=\sum_{d\ge1} a_d z^d. \tag{2}
$$

More importantly, §7 obtains an estimate without any period weights. At radius $\exp(-L d^2 2^d)$ in period $d$, the sum over **all** periods of the integrated absolute errors from one is $O((1+\log L)/L)$. Section 8 computes a first moment of the zeros and locates the remaining area term. None of these results supplies a finite evaluation of the area.

## 1. The coefficients at the moving poles

Write $a_j=\lim_{m\to\infty}x_{md+j}$, where $x_j=f_c^j(0)$ and $1\le j\le d$. We use an inverse linearizing function $\psi_1$ for the return $F=f_c^d$ at $a_1$, normalized by
$$
 \psi_1(0)=a_1,\quad F(\psi_1(w))=\psi_1(\lambda w),
       \qquad \psi_1(\lambda)=c,\qquad |w|<1 .
$$
All the maps $\psi_j=f_c^{j-1}\circ\psi_1$ for $1\le j\le d$ are univalent on this disk.

For clarity, the following elementary normalization argument suffices. In the immediate attracting basin of $a_1$ the return $F$ is proper of degree two with critical value $c$. Indeed the immediate basin cycle contains the unique critical point by the attracting basin theorem. The immediate basins are simply connected by the maximum principle on Jordan curves applied to the iterates of the return minus the fixed point. The degree is one at each intervening step and two at the step containing zero. Thus $f^{j-1}$ is injective on the first phase for $j\le d$. Start with a local inverse linearization of derivative one. Extend to the maximal round disk of univalence into this basin. Its radius is finite by boundedness. The image under the linearization of the disk of radius multiplied by $|\lambda|$ must avoid $c$, since any occurrence would force a critical point in the conjugacy identity by differentiation. The image of the corresponding **closed** smaller disk must contain $c$. Otherwise the inverse branch of $F$ fixing the attracting point extends the linearization to a slightly larger disk, by simply connected covering over the image avoiding $c$. This proves the normalization upon complex rescaling. The initial linearizing coordinate evaluated at $c$, divided by $\lambda$, gives that rescaling. It depends holomorphically on the punctured multiplier disk by following a finite orbit into a linearization chart. Thus all Taylor coefficients used below are holomorphic in $\lambda\ne0$.

For $0\le j<d$ put
$$
             B_{j,k}(\lambda)=\psi'_1(\lambda)
                       [w^k]\,\frac1{\psi'_{j+1}(w)}.
$$
These functions extend holomorphically to zero and obey
$$
 \begin{aligned}
 |B_{j,k}(\lambda)|&\le C d^3(1-|\lambda|)^{-3}(1+k)^2,\\
 B_{j,k}(0)&=\frac{[w^k]\sqrt{1-w}}{D_j(b)} .                       \tag{3}
 \end{aligned}
$$
For the bound, write $\psi'_1(\lambda)=\psi'_{j+1}(\lambda)/D_j(c)$. The [cubic bound](Cubic.md) and the maximum principle give $|1/D_j|\le(j+1)^3$ throughout $U$ for $j<d$. There are no zeros of $D_j$ there. At the boundary one can apply the cubic estimate since no boundary parameter lies in an attracting component. Koebe distortion bounds $|\psi'_{j+1}(\lambda)/\psi'_{j+1}(0)|$ by $2(1-|\lambda|)^{-3}$ and bounds $|\psi'_{j+1}(0)/\psi'_{j+1}(w)|$ by $8/(1-|w|)$. Cauchy on $|w|=k/(1+k)$ now suffices, treating $k=0$ directly.

For the specialization let $u=a_d$. Since $\psi_1(\lambda)-a_1=-u^2$, the normalized univalent expansion gives $\lambda\psi'_1(0)\sim-u^2$. Furthermore
$$
     \psi_d(w)^2=\psi_1(\lambda w)-c,\qquad
               \frac{\psi_d(w)}u\longrightarrow\sqrt{1-w}
$$
locally uniformly as $\lambda\to0$. The sign is fixed by the value at zero. On compact subdisks $\psi_1$ tends to the constant $b$, since $\psi'_1(0)=O(u)$ by $\lambda=2u (f_c^{d-1})'(a_1)$, where the product starts at the cycle mark. The derivative of the fixed finite iterate connecting $\psi_{j+1}$ to $\psi_d$ tends to a nonzero constant there. Hence the reciprocal derivative coefficients normalized at zero converge to the coefficients of $\sqrt{1-w}$ in every phase. This gives the second line of (3).

Differentiating the linearizing identity and using $\psi_1(\lambda)=c$ yields the meromorphic expansion
$$
                  S(t,c)=\sum_{k\ge0}
                \frac{\lambda^k\sum_{0\le j<d}t^j B_{j,k}(\lambda)}
                     {1-t^d\lambda^{k-1}} .                          \tag{4}
$$
Indeed the spatial derivative at $c$ in $ld+j$ steps equals $\lambda^l\psi'_{j+1}(\lambda^{l+1})/\psi'_1(\lambda)$. Sum first at small $|t|$ and use (3) for normal convergence off the poles.

### A lower bound on average

Write $h=-\log|\lambda|$, $\theta=\arg\lambda$. Outside the unit disk the candidate poles are the points $\tau^d=\lambda^{-m}$, $m\ge1$. They have distinct moduli for distinct $m$. Each has residue
$$
   R(\tau)=-\frac{\lambda}{d}
              \sum_{j<d}\tau^{j+1-d} B_{j,m+1}(\lambda).
$$
They are genuine simple poles outside a discrete exceptional list for each $m$. Indeed substitute $\lambda=v^d$, $\tau=\zeta v^{-m}$ for $\zeta^d=1$. The sum on the right is holomorphic on the full $v$ disk. Its value at zero has modulus at least
$$
             c_0 (1+m)^{-2}4^{-d}
$$
by (3), the binomial formula and $|D_{d-1}(b)|\le4^{d-1}$. On the circle $|v|=e^{-h/d}$ the upper bound in (3) applies. For $0<h\le1$, Jensen and $\log^- x=\max(0,-\log x)$ give
$$
 \int_0^{2\pi}\sum_{\tau^d=\lambda^{-m}}
                   \log^- |R(\tau)|\,\frac{d\theta}{2\pi}
      \le C d\left(d+\log(1+m)+\log(1/h)\right).                    \tag{5}
$$
In this integral the sum over $\zeta$ is unchanged under rotations of $v$ by $d$th roots of unity, so we can use the full $v$ circle even when $d,m$ have common divisors.

This already proves divergence of the integrated number of poles. In the main component $\lambda\mapsto g(\lambda)=\lambda/2-\lambda^2/4$. For each $m\ge1$ the condition $\lambda^{-m}\in D(2,r)$ has $m$ inverse branches. Their Jacobian at $t$ is $m^{-2}|t|^{-2-2/m}$. For $m\ge2$ the average of $|g'(\lambda)|^2$ over the branches is $(1+|t|^{-2/m})/4$. Thus their combined contribution is bounded below by $c(r)/m$, and the sum diverges.

## 2. A rough bound for all angles

For all $h>0$ and almost every angle we have
$$
    \#\{\text{zeros and poles of }S\text{ in }|t|<3\}
                  \le C d^2(1+1/h)+C h.                                \tag{6}
$$
Multiplicity is counted. To verify it, clear the denominators in (4) through $k=1+M$, where $M=\lceil 4d/h\rceil$, using $1-t^d\lambda^m$ for $0\le m\le M$ and $\lambda-t^d$ for $k=0$. The resulting function is holomorphic on $|t|\le4$ and its modulus at zero is $|\lambda|$. Its supremum is at most $\exp(Cd^2(1+1/h))$ by (3). Indeed all these factors are bounded by $1+4^d$, the remaining denominators are uniformly separated from zero, and $\sum_k|\lambda|^k(1+k)^2\le C(1-|\lambda|)^{-3}$. Jensen controls the zeros and counting the denominators controls the poles. The $h$ in the last term of (6) is integrable against the area density $e^{-2h}$.
## 3. Distribution of poles at most angles

For $0<h<h_0$ sufficiently small put
$$
   \delta=h^{1/16},\qquad \rho=\delta/d,\qquad
                             K=\lfloor h^{-1/4}\rfloor .
$$
Call an angle good if
$$
         |1-e^{ij\theta}|\ge h^{1/3}\qquad(1\le j\le K).
$$
The excluded angles have relative measure $O(h^{1/12})$ by the union bound. For good angles any disk of radius $\rho$ centered at $t_*$ with $|t_*-2|\le1/4$ contains between $c\delta^2/h$ and $C\delta^2/h$ candidate poles. The upper bound holds with a different absolute constant if the radius is increased by any factor at most $100$.

Indeed, in the local coordinate $d\log(t/t_*)$ each disk is sandwiched between rectangles of comparable side lengths $\delta$. The real condition selects consecutive integers $m$ in a block of length $L\asymp\delta/h$ by testing $mh-d\log|t_*|$. The imaginary condition selects an interval modulo $2\pi$ of length comparable with $\delta$ for $m\theta$, with at most one pole for each $m$. To bound the count use triangular majorants and minorants with bases of order $\delta$, heights bounded above and below, and Fourier coefficients of size at most
$$
               C\min(\delta,1/(\delta j^2))\quad(j\ne0).
$$
One can take an inscribed tent and a tent of twice the base and twice the height. Their constant terms are comparable to $\delta$. For the first $K$ frequencies the geometric sum bound gives a total error $O(h^{-1/3})$, and the rest cost $O(L/(\delta K))$. Both are $o(L\delta)$. This proves the counts uniformly, since $\delta\to0$ and all the selected blocks are positive for sufficiently small $h_0$.

## 4. Counting on a short arc

Fix a good angle, discarding the null exceptional cases of canceled poles. Consider an arc of the circle $|t-2|=r$ of length at most $\rho$, starting at $t_*$. Assume the circle avoids the zeros and poles. Select a candidate pole $\tau$ in $D(t_*,\rho)$ minimizing $\log^-|R(\tau)|$. In $D(\tau,16\rho)$ form
$$
         H(t)=S(t,c)\prod_{|\eta-\tau|<32\rho}
                             \frac{t-\eta}{64\rho},
$$
using the candidate poles $\eta$, including $\tau$. Write $L_0=\log(2d/h)$ and $V=\delta^2/h$. Then
$$
 \log^+\|H\|_{\infty,D(\tau,16\rho)}\le C L_0,\qquad
 \log^-|H(\tau)|\le C V L_0+\log^-|R(\tau)|.                        \tag{7}
$$

For the first bound use (4) term by term, setting $q=t^d\lambda^{k-1}$. Write $\lambda^k t^j=\lambda t^{j-d}q$. For $k\le1+\lceil4d/h\rceil$ the factor $q/(1-q)$ after multiplication by the product is bounded by $C(1+1/(d\rho))$. For $|q-1|\ge1/2$ this is immediate. Otherwise $\eta=t\exp(-(\log q)/d)$ with the near-one logarithm satisfies $|t-\eta|\le C|1-q|/d$. It is either in the product or at distance at least $16\rho$ from $t$. Each product factor has modulus at most one on the test disk. The remaining terms in (4) have exponentially small $q$ in $hk$ and (3) bounds their sum by a polynomial in $d/h$. This proves the first estimate. At the selected pole all other factors have modulus at least $c h/(d\rho)$, by radial spacing for different $m$ and angular spacing at the same $m$. There are $O(V)$ factors by §3. Evaluating $H(\tau)$ gives the second estimate.

We shall use the following elementary consequence of Jensen. If $H$ is holomorphic and bounded in a disk of radius $16\rho$ about $\tau$ with $H(\tau)\ne0$, the absolute change of its argument along a circular arc of length at most $\rho$ in $D(\tau,3\rho)$ avoiding its zeros is at most
$$
             C\log(\|H\|_\infty/|H(\tau)|).
$$
Take an intermediate circle of radius between $8\rho$ and $10\rho$ avoiding zeros. Jensen on a larger disk bounds the number of zeros inside by the stated quantity. Divide by their disk Blaschke factors. Each costs bounded argument variation because both numerator and denominator are affine on the arc. In fact the argument of a translated circular arc makes at most two reversals in one traversal and has absolute change at most a fixed multiple of $2\pi$. The quotient has modulus at most $\|H\|_\infty$ on the intermediate disk and at least $|H(\tau)|$ at its center. For the analytic logarithm of the quotient, the derivative estimate from the half-plane Schwarz lemma and Harnack's inequality give a bound by $C\log(\|H\|_\infty/|H(\tau)|)/\rho$ on the smaller disk. This proves the assertion.

Undoing the affine product in $H$ costs another $O(V)$ on the arc. The minimum in the selection of $\tau$ is bounded by the average over at least $cV$ points. Set
$$
          A(h,\theta)=\sum_{1\le m\le 1+\lceil4d/h\rceil}
                    \sum_{\eta^d=\lambda^{-m}}\log^-|R(\eta)|.
$$
For an individual arc the argument change in absolute value is thus bounded by
$$
                 C(V L_0+A_{t_*}/V),
$$
where $A_{t_*}$ is the part of $A(h,\theta)$ within $\rho$ of its starting point. Partition into $\lceil 2\pi r/\rho\rceil$ equal arcs, at most $C d/\delta$ of them. The disks of radius $\rho$ at the starting points have bounded overlap. Indeed for $r\le\rho$ there are at most seven disks, and otherwise the centers have mutual spacing at least $c\rho$ by the chord formula. Summing and using the argument principle gives, uniformly and including boundary coincidences by increasing the radius from below,
$$
      \sup_{0<r\le1/8}|N(c,r)|\le
              C\left(\frac{d V L_0}{\delta}+\frac{A(h,\theta)}V\right).
$$
One can take the supremum over rational radii from below. The counts are measurable, for example by limiting argument-principle integrals from radii below the chosen one, assigning zero to the contour integral at circles not avoiding all zeros and poles. At each parameter all sufficiently close smaller radii avoid them.

## 5. Integrating

By (5) the angular mean of $A$ is at most $C d^2 h^{-1}(d+L_0)$. Apply (6) on the excluded angles, with relative measure $O(h^{1/12})$. The resulting bound on the full mean of the supremum is
$$
    C\left(d^2 h^{-11/12}
       +d h^{-15/16} L_0
       +d^2 h^{-1/8}(d+L_0)\right).
$$
This is integrable near zero with cost $O(d^3)$. Elsewhere use (6) and the radial weight $e^{-2h}$. To change to parameter area use the [common multiplier-chart bound](PeriodTrace.md#2-all-the-weak-multipliers-together), $|g'|^2\le C m(U)$. This proves the first part of (1). The other part follows by dominated convergence since the fixed order is one almost everywhere on $U$. Finally $\sum a_d<\infty$ and $d^3 |z|^d$ bounded give (2), including absolute convergence of the signed integrals with these weights.

## 6. Arithmetic cost of the first nonzero time derivative

To remove the period weight in (2) we use a smaller radius at longer periods. For the moment write
$$
       E_b(\lambda)=(\partial_t S)(2,g(\lambda)),\qquad
       E_b(\lambda)=\eta_b \lambda^\nu+\cdots,\quad\eta_b\ne0
$$
near the center. This is the time derivative of the marked series, with $g$ still the inverse multiplier chart. It is regular at the center by (12)–(14) of [SimpleTwo](SimpleTwo.md). We claim the uniform bound
$$
          0\le\nu\le 8(d+1),\qquad
          \log^-|\eta_b|\le C d^2 2^d .                           \tag{8}
$$

We can take $d>1$ since there is only one period-one component. Use the notation $u,a_r,c(u),A,F,P,Q,h_r,w$ of §§2–3 of SimpleTwo. In particular $h_1(u,-u)=G_{c(u)}(1,c(u))$, where the mark is the critical value. By (10) there, the order of this series is at most $8(d+1)$. The order is unchanged for $E_b$ by division by $-2c(u)$ and the coordinate change $\lambda=2^d A$, since $b\ne0$.

Every $x_i(b)$ for $1\le i<d$ is a global algebraic unit. Indeed, at a prime ideal dividing one of them, the first return after reduction would have a period $e<d$ dividing $d$. But $f_b^e(z)=x_e(b)+z^2 R(z)$ for an integral polynomial $R$. Iterating gives $0=x_d(b)\equiv x_e(b)\bmod x_e(b)^2$. Since $x_e(b)\ne0$, it must be a unit, a contradiction.

Work over the ring of integers of $\mathbb Q(b)$. In the coefficient recursion (6) of SimpleTwo use $s=c-b$ as the parameter. The formal series $u=u(s)$ is integral because the implicit equation $f_c^d(u)-u=0$ has spatial derivative $-1$ at $(b,0)$. In each positive degree $k$ in $v$, first cancel the factor $u$ **algebraically**. Indeed $w/u$ is integral by the Taylor expansion of $F(a_1+uv)$ and $\lambda/u=2^d A/u$ integral. The positive-degree parts of $P(a_1+uv)$ and $Q(a_1+uv)$ also have explicit factors $u$. The remaining divisor is, up to sign,
$$
                       (A/u)(1-2^{dk}A^{k-1}) .
$$
Here $A/u$ is an integral unit series by the previous paragraph. The second factor is a unit except in degree $k=1$, where it is the nonzero integer $1-2^d$. In degree zero the divisor $A-1$ is a unit. The recursion is **linear** in the earlier unknown coefficients. Thus $(1-2^d)h_1(u(s),v)$ is integral in $s,v$ without further denominator growth. Substituting $v=-u(s)$ and using $b$ a unit shows that
$$
         2(1-2^d)\,\eta_b\,\lambda'(b)^\nu
                    \quad\text{is an algebraic integer}.            \tag{8a}
$$
The derivative is in the parameter. Here $\lambda'(b)=2^d x_d'(b)\prod_{j<d,\,j\ge1}x_j(b)$ since $(du/ds)(0)=x_d'(b)$. All quantities in (8a) belong to $\mathbb Q(b)$.

Each embedding sends $b$ to an exact period-$d$ center, where the same argument applies with the same order $\nu$, by the formal construction. At each such center $|\lambda'(b)|\le 20^d$ by the elementary bounds $|x_j(b)|\le2$, $|x_d'(b)|\le 5^d$. Moreover on $|\lambda|\le 8^{-d}$ and $|t-2|\le 1/4$, (3)–(4) give $|S(t,g(\lambda))|\le \exp(Cd)$ using $\lambda/(\lambda-t^d)$ for the first reciprocal denominator. For $k\ge2$, $|t^d\lambda^{k-1}|$ is bounded away from one, and the denominator with $k=1$ stays away from zero. Two Cauchy estimates give $|\eta_b|\le \exp(Cd^2)$. Thus every conjugate of (8a) has size at most $\exp(Cd^2)$. Its nonzero norm is a rational integer and $[\mathbb Q(b):\mathbb Q]\le2^{d-1}$. This proves (8).

## 7. One scale per period and no period weights

For $L\ge2$ define
$$
                   r_d(L)=\exp(-L d^2 2^d).
$$
Then
$$
 \boxed{\displaystyle
    \sum_{d\ge1}\int_{\mathcal H_d}
        \sup_{0<r\le r_d(L)} |N(c,r)-1|\,dm(c)
                            \le C\frac{1+\log L}{L}.}               \tag{9}
$$
In particular the **undamped** sum of the integrated signed counts at these radii tends to $a$ with this error. We do not need to know which candidate pole is matched to which zero.

Fix $h>0$, put $M_0=\lceil4d/h\rceil$ and write
$$
   Q(t,\lambda)=(\lambda-t^d)(1-t^d)
                   \prod_{m=1}^{M_0}(1-t^d\lambda^m),
       \qquad P(t,\lambda)=Q(t,\lambda)S(t,g(\lambda)).
$$
Both $P,Q$ are holomorphic on a neighborhood of $|t|\le4$, $|\lambda|\le e^{-h}$ by the cleared series (4), including at $\lambda=0$. The proof of (6) gives
$$
               \log^+|P|+\log^+|Q|\le C d^2(1+1/h).
$$
Also $P(2,\lambda)$ vanishes identically by the fixed zero, and $P^*(t,\lambda)=P(t,\lambda)/(t-2)$ satisfies the same type of bound on $|t-2|\le1$. At the middle of this time disk we have
$$
    P^*(2,\lambda)=Q(2,\lambda) E_b(\lambda),\qquad
                 Q(2,0)=-2^d(1-2^d).
$$
This product identity is meromorphic near the possible resonances, so values there can be omitted when integrating on the multiplier circle.

Jensen in $\lambda$ on the circle of radius $e^{-h}$ yields
$$
 \mathbb E_\theta\log|Q(2,\lambda)|\ge0,\qquad
 \mathbb E_\theta\log|P^*(2,\lambda)|
                          \ge -C d^2 2^d-\nu h ,
$$
by (8) and the leading term at zero. Next use Jensen in $t$ on the circle of radius one about two. For a nonzero middle value, each zero within $r_d(L)$ costs at least $L d^2 2^d$ in Jensen's sum. The absolute count $|N(c,r)-1|$ is bounded by the sum of the zero counts of $P^*$ and $Q$ within $r_d(L)$ for every $r$ in (9). Therefore
$$
 \mathbb E_\theta\sup_{0<r\le r_d(L)}
                     |N(c,r)-1|
       \le \frac{C}{L d^2 2^d}
              \left(d^2(1+1/h)+d^2 2^d+dh\right).                 \tag{10}
$$
The exceptional zeros of the middle values in the multiplier variable have angular measure zero.

Finally take $H=h_0(Ld)^{-96}$ with the small absolute $h_0$ of §3. On $0<h<H$ the estimate of §5 including the extra one integrates to at most $C d^3 H^{1/16}(1+\log(2d/H))\le C/L$. On $h\ge H$ integrate (10) against $e^{-2h}dh$. The only logarithmic cost is $C\log(1/H)/(L 2^d)\le C'(1+\log L)/L$. Using the same multiplier chart bound as before and summing the component areas proves (9).

The right side of (9) can be made small with no period tail assumption beyond finite total area. The radii are extremely small. The choice is dictated by estimates, without a claim of optimality. This result removes a convergence issue in the use of the time zeros. The sum still uses the individual component domains. By itself it gives no independent evaluation of the area.

## 8. The reciprocal sum of the other zeros

There is one global cancellation which can be evaluated in full. Let $\mathcal Z(c)$ denote the zeros of $S(\cdot,c)$ with multiplicities. The following sums are absolutely convergent at almost every parameter. Define them to be zero on any remaining null set. Then
$$
 \boxed{\displaystyle
   \int_{|c|<3}\sum_{z\in\mathcal Z(c)}\frac1z\,dm(c)=0,\qquad
   \int_{|c|<3}\sum_{\substack{z\in\mathcal Z(c)\\z\ne2}}
                     \frac1z\,dm(c)=-\frac{a}{2}.}                 \tag{11}
$$
It is the sum, evaluated at each $c$, that is integrable here. Absolute integrability after moving each term through the integral is not asserted.

In fact on an attracting component the entire function
$$
 E(t)=S(t,c)\prod_{m=-1}^\infty(1-t^d\lambda^m)
$$
has growth $\log^+\max_{|t|\le R}|E(t)|=O_c(1+\log^2 R)$ for $R\ge2$. To see this, in (4) cancel each term's denominator against the product. The remaining product in absolute value is at most $\prod_{m\ge-1}(1+R^d|\lambda|^m)$, with the stated logarithmic bound by splitting at $m=\lceil d\log R/h\rceil$. The numerator sum has polynomial growth by (3). Every candidate pole is genuine at generic parameters. For $m\ge1$ this was proved in §1, and $m=0$ follows from SimpleTwo. For $m=-1$, at $t^d=\lambda$ the numerator in (4) tends to $B_{0,0}(0)=1$ as $\lambda\to0$ on every sheet. Analyticity in a $d$th root of $\lambda$ gives the assertion up to another countable set.

At an escaping parameter take $E=S$. Its growth satisfies the same bound since $1/|D_j|\le C_c\exp(-\epsilon_c 2^j)$. Hadamard factorization for entire functions of order zero now gives, in both cases,
$$
            E(t)=\prod_{z\in\mathcal Z(c)}(1-t/z)
$$
with $\sum 1/|z|<\infty$, since $E(0)=1$. Comparing linear coefficients gives
$$
     \sum_{z\in\mathcal Z(c)}\frac1z
             =-\frac{1}{2c}
                 +\mathbf1_{\mathcal H_1}(c)\frac1{\lambda(1-\lambda)}.
                                                                    \tag{12}
$$
Every denominator group at period $d>1$ has zero linear coefficient. Both terms on the right of (12) are integrable on $|c|<3$. The first integrates to zero by rotation. For the second, changing variables using $g(\lambda)=\lambda/2-\lambda^2/4$ gives
$$
    \int_{|\lambda|<1}\frac{1-\bar\lambda}{4\lambda}\,dm(\lambda)=0 .
$$
By the generic multiplicity of the zero at two, (11) follows. This calculation reduces the desired area to a single moment of the remaining zeros, but computing it by subtracting that same zero from (12) simply reintroduces the indicator of the Mandelbrot set.
