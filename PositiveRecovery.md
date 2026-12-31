# Recovering area from positive order moments

Informal proof, 31 December 2026. Use [TwoRadii](TwoRadii.md) and [CuspEscape](CuspEscape.md). For the measure $\nu$ there we know
$$
          c_* u^4\le\nu([0,u])\le C_* u^4\qquad(0<u\le1).
$$
In particular $\nu(\{0\})=0$. We seek its mass $a=|M|/\pi$. The inputs are the positive order moments $M_j$, or equivalently
$$
                     b_j=\int u(1-u)^j\,d\nu(u),\qquad j\ge0.        \tag{1}
$$
The first $N$ of these are an invertible triangular combination of $M_1,\ldots,M_N$.

One can obtain $b_j$ by a limit **using only trials with changes**. Choose exactly $j+1$ changed steps uniformly in the length $n$ experiment of TwoRadii §4. Integrate the probability that the modulus immediately before the last change is at most eight and the final modulus exceeds eight. Escape before the last change is excluded by this test. In the long gap limit the initial $j$ changes must return to the basin and the last must cause escape. The same proof as for TwoRadii (5) gives precisely (1). Evaluating these limits in known constants remains open.

## 1. The direct sum and an acceleration

The first recovery formula is
$$
               a=\sum_{j\ge0}b_j,\qquad
               a-\sum_{j<N}b_j=\int(1-u)^N d\nu(u)\asymp N^{-4}.     \tag{2}
$$
Use the geometric series and no atom at zero. For the order of the tail, on $u\le1/(2N)$ the power is at least $1/2$, and the upper bound follows by $(1-u)^N\le e^{-Nu}$ and the fourth power mass bound.

For a sharper finite recovery let $T_m$ be the Chebyshev polynomial, $m=\lfloor N/5\rfloor+1$, and
$$
    F_m(u)=\frac{1-T_m(1-2u)}{2m^2u},\qquad
    P(u)=F_m(u)^5,\qquad
    \frac{1-P(u)}u=\sum_{j=0}^{N-1}w_j(1-u)^j .
$$
These are polynomials with rational coefficients. In fact $F_m(0)=1$ and $\deg P\le N$. With $u=\sin^2\theta$,
$$
 F_m(u)=\left(\frac{\sin(m\theta)}{m\sin\theta}\right)^2
                \le\min(1,(m^2u)^{-1}).
$$
Using the integral of the measures of superlevel sets,
$$
   \boxed{\displaystyle
   0\le a-\sum_{j<N}w_j b_j
         =\int P(u)\,d\nu(u)
         \le C_*m^{-8}\int_0^1 v^{-4/5}dv=5C_*m^{-8}.}            \tag{3}
$$
The order $N^{-8}$ is sharp among polynomial residuals $P$ of degree at most $N$ with $0\le P\le1$ and $P(0)=1$. Indeed the Markov polynomial inequality on $[0,1]$ gives $|P'|\le2N^2$, so $P\ge1/2$ on $[0,1/(4N^2)]$. Apply the lower mass bound.

## 2. Price of the weights

Allow real $|w_j|\le R$ with $R\ge1$. For the same residual restrictions and $m_*=\min(N,1+\log R)$, the optimal error has order
$$
                      \boxed{\displaystyle (N m_*)^{-4}.}           \tag{4}
$$
Constants can depend on the two mass bounds. Thus (2) and (3) are the two ends of the range. This is a stability restriction for the inputs (1). It does not restrict general algorithms using the full orbit.

For the lower bound write $P(u)=1-u\sum_{j<N}w_j(1-u)^j$. Put $l=\lceil 1+\log R\rceil$. When $l\ge N$ the preceding Markov argument suffices since $m_*\asymp N$ then. Otherwise take $a_0=l/(32N)$. On $|u|\le a_0$,
$$
                  |P(u)|\le 1+(l/32)R e^{l/32}.
$$
Truncate its Taylor expansion to degree $8l$ or to its actual degree if smaller. Cauchy's bound gives an error at most $(1+(l/32)R e^{l/32})2^{-8l}<1/8$ on $[0,a_0/2]$. The truncation has value one at zero and norm at most $9/8$ on this interval. By Markov there its derivative has magnitude at most $C l^2/a_0$. Hence $P\ge1/2$ on $[0,c/(Nl)]$ for an absolute $c>0$. The lower mass bound proves the lower half of (4).

For the upper bound use (2) when $N<20$. Otherwise set
$$
 m=1+\left\lfloor\min\left(\frac N{20},\frac{\log R}{5\log7}\right)\right\rfloor,
 \qquad k=\left\lfloor\frac N{10m}\right\rfloor,\qquad
 P(u)=(1-u)^{\lceil N/2\rceil} F_m(1-(1-u)^k)^5 .
$$
This has degree at most $N$, $m\asymp m_*$, $k\asymp N/m$ and $0\le P\le1$. To bound the weights, use
$$
       F_m(1-v)=\frac1m\left(1+2\sum_{j=1}^{m-1}
                      (1-j/m) T_j(2v-1)\right).
$$
This follows from squaring the modulus of the geometric sum on the unit circle. The sum of the absolute coefficients of $T_j(2v-1)$ is at most $7^j$ by its recursion, and the weights on the right are nonnegative and sum to one. Thus the sum of absolute coefficients of $P(1-v)$ is at most $7^{5(m-1)}\le R$. Each coefficient of $(1-P(1-v))/(1-v)$ is a tail sum of those coefficients because $P(0)=1$, so $|w_j|\le R$.

When $ku\le1$, the argument of $F_m$ is at least $ku/2$. When $ku>1$, it is at least $1-e^{-1}$ and the factor $(1-u)^{\lceil N/2\rceil}$ is at most $e^{-Nu/2}$. Thus in both cases
$$
                P(u)\le\min\left(1,\frac{C}{(N m u)^5}\right)
$$
with an absolute $C$. The calculation of (3) proves the upper bound of (4).

## 3. How much can be inferred from the mass bound alone?

For the class of measures with density between $x^3$ and $3x^3$ on $[0,1]$, the order (4) is also a worst-case lower bound for **any** estimator of mass from (1) that is $R$-Lipschitz in the sum norm. In particular the positivity restriction on polynomial residuals can be dropped in this worst-case statement. With exact data and no stability requirement the lower bound is of order $N^{-8}$ even for nonlinear recovery.

Here is a proof using a normalized Jacobi polynomial. Write $h_l=\binom{l+4}4$ and
$$
 J_l(x)=\frac{x^{-4}}{l!\,h_l}\left(\frac{d}{dx}\right)^l
                       \big[x^{l+4}(1-x)^l\big]\qquad(l\ge1).
$$
Then $J_l(0)=1$, $J_l(1)=(-1)^l/h_l$, and $|J_l|\le1$ on $[0,1]$. For the bound, direct differentiation or expansion gives
$$
 x(1-x)J_l''+(5-6x)J_l'+l(l+5)J_l=0.
$$
Consequently $J_l^2+x(1-x)(J_l')^2/(l(l+5))$ has derivative $(10x-9)(J_l')^2/(l(l+5))$ and maximum at an endpoint. Integration by parts gives
$$
 \int_0^1 x^{3+j}J_l(x)\,dx=0\quad(1\le j\le l),\qquad
 \int_0^1 x^3 J_l(x)\,dx
     =h_l^{-1}\int_0^1 x^3(1-x)^l\,dx=\frac1{4h_l^2}.
$$
For the last identity differentiate $x^{-1}$ in the integration by parts. The boundary terms at zero all vanish by the power $x^{l+4}$.

Use two densities
$$
             2x^3\ \pm\ x^3 J_l(x/a_0)\mathbf1_{x\le a_0},
                      \qquad 0<a_0\le1 .
$$
They have mass difference $a_0^4/(2h_l^2)$ but their positive moments through $l$ agree. Taking $l=N$, $a_0=1$ proves the unrestricted worst-case claim.

For finite $R$ take $l=\lceil C_0(1+\log R)\rceil$ with sufficiently large absolute $C_0$. If $l\ge N$, use that same exact pair at degree $N$ since $m_*\asymp N$ in that case. Otherwise set $a_0=l/(32N)$. In the integrals (1), expand $(1-x)^j$ and discard powers below $l$ by orthogonality against the extra factor $x$. On $0\le x\le a_0$ the sum of absolute values of the remaining terms for $j<N$ is at most
$$
             \sum_{i\ge l}(eNa_0/i)^i\le 2(e/32)^l .
$$
Hence the sum norm of the difference in the first $N$ inputs is at most $4Na_0^5(e/32)^l$. Multiplication by $R$ still leaves less than half the mass difference for $C_0$ large, since $Na_0=l/32$ and $h_l=O(l^4)$. At least one error is therefore at least a quarter of the mass difference, of order $(Nl)^{-4}$. This proves the asserted worst-case bound. The estimators in §2 are indeed $R$-Lipschitz.

These examples test the information in a fourth power bound. They do not model the quadratic recurrence. A finite evaluation would have to use more information, for example an identity summing the probabilities in (1) for that recurrence.

## 4. Removing the known main component

For the part outside the main component alone the direct and accelerated errors have the improved upper bounds $O(N^{-5})$ and $O(N^{-10})$, respectively. Indeed write $c=(1-s^2)/4$. Both fixed point multipliers $1\pm s$ have modulus at least one, hence
$$
                          |\Re s|\le|s|^2/2 .
$$
The bound $\tau(c)\le u$ implies $|s|\le180\pi u$ by [TwoRadii (1)](TwoRadii.md#1-results). In the $s$ plane the intersection of the two constraints lies in a rectangle of width $O(u^2)$ and height $O(u)$. The area Jacobian to the $c$ plane is $|s|^2/4=O(u^2)$. Thus the pushforward of this restricted mass assigns $O(u^5)$ to $[0,u]$. Use the proof of (2), then that of (3) with power six and $m=\lfloor N/6\rfloor+1$. The restricted inputs can be obtained by excluding parameters with an attracting fixed point in the same finite tests. Add the known mass $3/8$ separately. We do not claim matching lower bounds for this restricted measure.

## 5. What if the radii can depend on the parameter?

The cusp cost uses the fixed radii 2 and 4. There is an exponential alternative with a different experiment. Write $S=|1-4c|^{1/2}$ again. For $S>0$ use the **single** factor $10/S$ at either randomly chosen fixed point. The change at $S=0$ can be arbitrary. For every incoming point, one of its distances to the two fixed points is at least $S/2$. The corresponding output circle has radius at least five and its center has modulus at most two. Thus this branch always escapes. The new probability $\tau_{10}$ is at least $1/2$. The proof of the changed-trial limit (1) works unchanged, since $10/S\ge10/3$ throughout $|c|\le2$ and at each fixed parameter away from the cusp the factor is finite. Consequently the geometric tail for this choice is at most $2^{-N}a$.

More generally take the factor $L/S$ with $L\ge10$ and send $L$ to infinity. On the main component the escape probability is always $1/2$. Outside that component, for almost every parameter no cycle point is fixed and the limit is one. Therefore for $j\ge1$,
$$
     \lim_{L\to\infty}\int_M \tau_L(c)^j dm(c)
                      = a-\frac38(1-2^{-j}).
$$
The differences of consecutive positive moments in this limit have finite evaluations because the unknown mass cancels. The individual limits still contain it. Making escape faster in this way does not resolve the summation.
