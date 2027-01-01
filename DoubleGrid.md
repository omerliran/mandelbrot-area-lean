# Algebraic independence at several real scales

1 January 2027. Informal. The [transfer near the negative tip](TipTransfer.md) expresses the leading area function $\rho$ through a convergent sum of dilations of an exterior correction $\sigma$, with a common unknown factor $a=|M|/\pi$. Here we show why a finite differential identity cannot replace that infinite operation. The scales in the theorem can be **arbitrary positive real numbers**.

Write $\mathcal M_0$ for germs meromorphic at zero. We test relations on the positive ray near zero, with the analytic branches specified there. Say that functions are differentially independent if all their derivatives, including order zero, are jointly algebraically independent. Differentiate in the displayed variable.

**Theorem.** Take finitely many functions
$$
                      \sigma(m_i t),\qquad \rho(m_j t).
$$
Within each of the two lists require that no ratio of distinct entries' scales belongs to $2^{\mathbb Z}$. The two lists may share scales. Then the functions together are differentially independent over $\mathcal M_0$. The same conclusion holds for
$$
              \Phi(c(m_i t)),\qquad A(c(m_j t)),\qquad
                           c(t)=-2-\tfrac32 t^2 .                     \tag{1}
$$
In the latter list one may replace $\Phi$ by $p=\Phi'/\Phi$. In particular the Cauchy transforms of harmonic measure and of area are differentially independent as functions of the **same parameter** near $-2$ from the left. Also $\Psi(-e^t)$ and $A(\Psi(-e^t))$ are differentially independent over $\mathcal M_0$.

The ratio condition is necessary for the first assertion by factor-two periodicity. We make no such necessity claim for (1). This is a theorem about functions. It does not exclude finite formulas for $a$ or for the Fourier coefficients of a limiting function.

## 1. A pair of weighted grids

Use $s=t^2/\pi^2$, and for $\nu\in\{2,4\}$ and $m>0$ let
$$
  G_{\nu,r,m}(s)=\sum_{j\in\mathbb Z,\ q>0\ {\rm odd}}
                \frac{2^{-\nu j} y^{2\nu-4}}{(s+y^2)^r},
                 \qquad y=\frac{q}{m\,2^j}.
$$
We use $r>\nu$ and also the primitive with $\nu=r=2$. The sums are normally convergent on the slit plane $\mathbb C\setminus(-\infty,0]$ by [TipTransfer §2](TipTransfer.md#2-two-sums-on-the-same-grid), and $\partial_s G_{\nu,r,m}=-rG_{\nu,r+1,m}$. Indeed these are $m^{2r+4-2\nu} F_{\nu,r}(m^2s)$ in that notation. Thus $\sigma(mt)$ and $\rho(mt)$ are nonzero constants times $sG_{2,2,m}$ and $sG_{4,5,m}$, respectively.

We first prove algebraic independence of every finite selection of $G_{\nu,r,m}$ with $r>\nu$ at the allowed scales, over the field of meromorphic germs in $\sqrt s$ at zero. This will extend the [binary digit argument](TipStieltjes.md#6-several-scales-at-once) to two different weights and to scales with arbitrary irrational ratios. The main additional point is that the two grids may have no common nonzero site.

## 2. The rescaled values as the observation point varies

Represent all scales as $m=v_m\cdot\theta$ where $\theta\in\mathbb R^h$ has entries linearly independent over $\mathbb Q$ and $v_m\in\mathbb Z^h$. This uses a rational basis and clearing a common denominator. Fix a nondegenerate compact interval $I\subset(0,\infty)$ and take $x$ uniform on $I$. Put
$$
          \epsilon=2^{-n},\qquad s_n(x)=-x^2+2ix\epsilon .
$$
We describe the joint limit in distribution, including the coordinate $x$, of
$$
           (2x)^r\epsilon^{r-\nu}G_{\nu,r,m}(s_n(x)).
$$
Let $Y_k$, $k\ge0$, be compatible uniform vectors modulo $2^{k+1}$ in each of $h$ coordinates, independent of $x$. More explicitly start with $Y_0$ uniform in $[0,2)^h$ and put $Y_{k+1}=Y_k+2^{k+1}B_k$ with independent uniform binary vectors $B_k$. The limits are $x^{2\nu-4}W_{\nu,r,m}(Y)$, where every inner sum in the following formula uses **all signed odd integers**,
$$
 \begin{aligned}
 W_{\nu,r,m}(Y)
  ={}&\sum_{\ell\ge0}2^{-\nu\ell}
     \sum_{q\ {\rm odd}}\left(i+\frac{2^{-\ell}q-v_m\cdot Y_0}{m}\right)^{-r}\\
   &+\sum_{k\ge1}2^{\nu k}
     \sum_{q\ {\rm odd}}\left(i+\frac{2^k q-v_m\cdot Y_k}{m}\right)^{-r}.
 \end{aligned}                                                         \tag{2}
$$
Each phase is well defined modulo its indicated period.

To prove this, restrict $y$ to $[\min I/2,2\max I]$. The other terms stay bounded before scaling by comparison with $G_{\nu,r,m}(1)$, so disappear. For $j=n-k$ the denominator divided by $2x\epsilon$ is exactly
$$
              i+\frac{y+x}{2x}\frac{2^k q-m2^n x}{m}.
$$
At fixed $k$ the last fraction runs through a translated lattice. On bounded portions of that lattice $(y+x)/(2x)\to1$ and $y^{2\nu-4}\to x^{2\nu-4}$ uniformly, and the remaining portions have summable tails since $r>1$. Every bounded portion is eventually included by the positive $q$ in the original sum. Negative $k=-\ell$ give the first sum of (2).

For fixed $K$, the vector $2^n\theta x$ modulo $2^{K+1}$ converges jointly with $x$ to the product of uniform measures. Indeed for each nonconstant character the frequency in $x$ tends to infinity by rational independence, giving zero against any continuous test on $I$. Approximation by trigonometric polynomials suffices. Reduction to the smaller periods gives the compatible phases in (2). This proves convergence on any finite set of levels.

The fine levels $k=-\ell$ cost $O(2^{-(\nu-1)\ell})$ uniformly by the spacing of the translated lattice. On coarse levels $k\ge1$ the absolute contribution before taking the limit is bounded by
$$
        C\,2^{-(r-\nu)k}
             \operatorname{dist}(m2^{n-k}x,2\mathbb Z+1)^{-r}.         \tag{3}
$$
Indeed after taking out the nearest odd site all other inverse powers sum uniformly. On the retained interval of $y$ there are no terms for $k>n+C_I$ with a fixed constant depending also on the finite list of scales.

Take $0<\delta<1/\max r$. For $k\le n+C_I$ the density of $m2^{n-k}x$ modulo two is bounded uniformly, since the unwrapped interval has length bounded below. The expectation of (3) to the power $\delta$ is therefore $O(2^{-\delta(r-\nu)k})$. For (2) the identical estimate uses the uniform phase $v_m\cdot Y_k/2^k$ modulo two. The powers are summable in $k$. This proves almost sure absolute convergence of the limiting sums and uniform smallness in probability of the original tails, by subadditivity of the power $\delta$ and Markov's inequality. Approximating bounded Lipschitz tests by their evaluations on finite level sums proves the claimed joint convergence.

## 3. A polynomial on the support of the limit

Suppose there is a polynomial relation in §1. It continues into the upper half of a small slit disk. Take $I$ sufficiently near zero that every nonzero coefficient has a finite nonzero upper value at every $-x^2$ for $x\in I$, since its germ in $\sqrt s$ is meromorphic. Give each coordinate the positive weight $r-\nu$. Multiply the identity at $s_n(x)$ by $\epsilon$ raised to the largest total weight of its monomials. By §2, taking the limit in distribution gives a polynomial identity in (2) almost surely. The terms of smaller weight vanish, and a leading monomial retains its coefficient evaluated at $-x^2$ times the factors $x^{2\nu-4}/(2x)^r$ for its coordinates. No two distinct monomials have been identified. Fixing an $x$ in the full-measure set given by independence and Fubini, we get a **nonzero** polynomial with constant complex coefficients vanishing almost surely on (2).

We need this identity at special phase vectors, even though the probability of any one vector is zero.

Choose $u\in\mathbb Z^h$ so that every $d_m=v_m\cdot u$ is positive and their odd parts are distinct within either scale list. Rounding $N\theta$ for large $N$ works, since $d_m/N\to m$ and ratios of scales in the same list avoid the relatively closed set $2^{\mathbb Z}$ in the positive reals. Write $d_m=2^{a_m}M_m$ with $M_m$ odd. Take $H=2^b-1>4\max d_m$. Use binary sequences $\beta_j$ with $\beta_0=0$ and, from some point on, ones exactly at multiples of $b$. Put
$$
           b_k=\sum_{j=0}^k2^j\beta_j,\qquad
              Y_k=u b_k\pmod{2^{k+1}}.                                \tag{4}
$$
The fractions $b_k/2^{k+1}$ tend along residue classes to a finite list of rationals with reduced denominator $H$ by geometric summation. Consequently $d_m b_k/2^{k+1}$ stays a positive distance from both integers and half-integers for large $k$. Indeed $H$ is odd and greater than $2d_m$, so neither $d_m$ nor $2d_m$ can cancel that denominator. The deterministic tail of (2) at (4) then converges absolutely by the analogue of (3).

For large $K$ condition on $Y_K$ in a small open neighborhood of (4). There $z=v_m\cdot Y_K/2^{K+1}$ stays at distance at least $1/(2H)$ from the integers for all $m$. We can shrink the neighborhood further to approximate all contributions through level $K$ as closely as desired by continuity. It has positive probability.

For $k=K+j$, $j\ge1$, given $Y_K$ the later phase is
$$
         v_m\cdot Y_k/2^k=2^{1-j}(z+v_m\cdot B)\pmod2
$$
where $B$ is uniform on integer vectors modulo $2^j$. The maximum atom of $v_m\cdot B$ modulo $2^j$ is at most $C_m2^{-j}$ by fixing all but one coordinate with nonzero coefficient. Hence the conditional mean of the distance to the odd lattice raised to $-r\delta$ is bounded uniformly in $j,K$. In detail with $N=2^j$ the bound is a constant times
$$
     N^{r\delta-1}\sum_{l=0}^{N-1}
               \operatorname{dist}(z+l,N/2+N\mathbb Z)^{-r\delta}=O(1).
$$
This follows by the gap from the integers and $r\delta<1$. We recover the summable bound in §2 for the conditional tails, independently of how small the neighborhood was chosen. Thus with positive probability the full vector is arbitrarily close to the specified one, first taking $K$ large and then the neighborhood small. The polynomial vanishes on every vector (4).

## 4. Separating one coordinate

At $Y$ in (4) change the index $k$ to $k-a_m$ in (2). Apart from a fixed nonzero factor and a constant independent of $\beta$, each coordinate is now
$$
 P_{\nu,r,m}(\beta)=
     \sum_{k\ge1}2^{\nu k}\sum_{q\ {\rm odd}}
        \left(i+\frac{2^k q-M_m b_k}{h_m}\right)^{-r},
                  \qquad h_m=m/2^{a_m}.                               \tag{5}
$$
Indeed $b_{k+a_m}\equiv b_k\bmod 2^{k+1}$ and shifting by an even integer preserves the odd lattice. Levels with shifted index nonpositive are constant since all $b_k$ are even. Invertible affine changes of coordinates preserve nontrivial polynomial dependence.

Take a nonzero polynomial of least total degree vanishing on all the vectors (5). Among coordinates on which it depends choose the least weight $w=r-\nu$, then the largest $\nu$ at that weight, then the largest $M_m$ at that pair. Denote the chosen odd integer by $M_*$.

Let $L$ be a large multiple of $b$ and $B$ a large fixed positive integer. Keep the digits below $L$, replace those at positions $L$ through $L+B$ by the $B+1$ binary digits, low first, of $\lfloor 2^B/M_*\rfloor$, and keep the original digits above. This is still admissible. At $k_*=L+B$ the new residue is
$$
                 \widetilde b_{k_*}=2^{k_*}/M_*+2^L e,\qquad
                 e=b_{L-1}/2^L-\{2^B/M_*\}.
$$
Here $0<c\le|e|\le1$ uniformly for large $L$, since $b_{L-1}/2^L\to1/H$ and the fractional parts have denominator dividing $M_*<H$.

If $M_*\mid M_m$, at level $k_*$ the term $q=M_m/M_*$ has modulus comparable to
$$
                      2^{\nu B}2^{-(r-\nu)L}.                         \tag{6}
$$
All other changed terms of (5), including the original tail from $L$ on, cost $O(2^{-(r-\nu)L})$ in that coordinate uniformly in $B$. Here are the separation details for this estimate.

* At $k=L+i$, $0\le i<B$, the new $\widetilde b_k/2^k$ equals $2^{B-i}/M_*+2^{-i}e$ modulo two. For large $i$ the first term times $M_m$ has even numerator over odd denominator, a fixed distance from the odd integers, and the perturbation is small. For bounded $i$, use $(\lfloor2^B/M_*\rfloor+b_{L-1}/2^L)/2^i$ modulo two instead. The fractional denominator $H$ prevents equality after multiplying by $M_m$, uniformly over the finitely many relevant residues.
* At $k=k_*$ only the indicated divisibility permits an approaching odd integer. All remaining lattice points stay uniformly separated in the normalized coordinate.
* Above $k_*$, at height $k_*+i$, the normalized residue is $(a+1/M_*+2^{-B}e)/2^i$ with $a$ even. For bounded positive $i$ the numerator without the perturbation, after multiplication by $M_m$, has odd numerator over odd denominator. Division by $2^i$ keeps it away from the odd integers. At large $i$ use the unchanged original digits above $k_*$, which give the original separation with an error $O(2^{-i})$.

These bounds imply the asserted geometric estimate by summing inverse powers over the separated odd lattices.

Subtract the polynomial identity at the two vectors and divide by the change of the chosen coordinate. That change has size (6) up to fixed positive factors, by taking $B$ large. For fixed $B$ the Taylor remainder tends to zero after division as $L\to\infty$. The same is true of the terms with larger weight. At the chosen weight and $\nu$, no other active $M_m$ is a multiple of $M_*$, so those ratios are $O(2^{-\nu B})$. At the same weight with $\nu'<\nu$ the ratios are $O(2^{-(\nu-\nu')B})$ even for multiples. Sending $B\to\infty$ now shows that the chosen partial derivative vanishes on every admissible vector. It is a nonzero polynomial of smaller degree, impossible. This proves the asserted grid independence.

## 5. Returning to derivatives and the original transforms

We use a standard finite derivative count. If $d$ functions have a nontrivial algebraic relation among their derivatives over a differential field of characteristic zero, their derivatives through order $N$ generate a field of transcendence degree at most $(d-1)N+O(1)$ over that field. To see this, take a minimal dependent subfamily. A member satisfies a nonzero differential polynomial over the field of the other members' derivatives. Take such a relation of minimal order and minimal degree in its highest derivative. Its partial derivative in that variable does not vanish at the functions by minimality. Differentiating repeatedly therefore expresses all subsequent derivatives rationally using the initial ones and derivatives of the others through order $N+O(1)$. This proves the count. It follows that replacing each function by any differential rational expression in the list of bounded order cannot yield $d$ differentially independent functions. The same holds after adjoining finitely many primitives or logarithms of nonzero functions, since each contributes at most one additional generator before differentiation.

In particular the original list of $\sigma,\rho$ dilations is differentially independent. Indeed $s$ and $t$ are related by a square and $\partial_s=(\pi^2/(2t))\partial_t$. After division by nonzero multiples of $s$, the derivatives in $s$ of order one and higher give the independent coordinates of §1 up to nonzero factors. This contradicts the count if the original list had a relation.

For (1), first take $Y(m_i t)$ and $Z(m_j t)$ of [TipTransfer](TipTransfer.md). A nonzero differential relation over $\mathcal M_0$ would persist in the scaling limit. Write it as a sum of distinct monomials in the derivatives with nonzero coefficients $a_e(t)$, and let $d_e$ be the sum of the derivative orders in a monomial with multiplicities. On replacing $t$ by $\epsilon t$, $\epsilon=2^{-n}$, and writing derivatives of the rescaled functions in the new variable, the coefficient becomes $\epsilon^{-d_e}a_e(\epsilon t)$. Divide by the smallest occurring power $\epsilon^{\operatorname{ord}_0 a_e-d_e}$ and pass to the limit. At least one coefficient survives, and distinct monomials remain distinct. Local holomorphic convergence gives a differential relation for $\sigma,\rho$, which has just been excluded.

Now $Y(m_i t)$ is obtained from $\Phi(c(m_i t))$ using a logarithm and differentiation, or from $p(c(m_i t))$ by taking a primitive of the logarithmic derivative with the chain-rule factor. $Z(m_j t)$ uses four derivatives of $A$ in the parameter, obtained from the composite by iterating $(d c(m_j t)/dt)^{-1}\partial_t$. Thus the finite derivative count proves (1) and the assertion for $p$. In particular substitution of $c(t)$ in a relation with coefficients meromorphic at $c=-2$ gives a relation over $\mathcal M_0$. This substitution on derivatives is triangular with nonzero diagonal away from zero.

Finally put $C(t)=\Psi(-e^t)$. In the two-function case take $tQ'(t)$ with $Q(t)=1/(C(t)+2)-b/t^2$ in [TipTransfer (3)](TipTransfer.md#1-the-first-exterior-correction), and $-t^2 A^{(4)}(C(t))/256$. These are differential rational expressions in $C,A(C)$ with the same scaling limits $\sigma,\rho$. The argument applies unchanged.

For a direct consequence, use $P_0(c)=c$ and $P_{n+1}(c)=P_n(c)^2+c$. Near infinity the equality of log moduli in the parameter and dynamical coordinates gives
$$
  p(c)=2^{-n}\frac{P_n'(c)}{P_n(c)}
     +\sum_{j\ge n}2^{-j-1}\frac{d}{dc}
                         \log\left(1+\frac{c}{P_j(c)^2}\right).
$$
The tail is $O(c^{-2^{n+1}})$ by the monic degrees and the locally convergent logarithmic telescope. Thus for $k\le2^{n+1}-2$ the root moment $2^{-n}\sum_{P_n(b)=0}b^k$ with multiplicities is stationary. Write it as $m_k$. The two ordinary generating functions
$$
    \sum_{k\ge0}m_k z^k=p(1/z)/z,\qquad
    \sum_{k\ge0} z^k\int_M u^k\,dm(u)=A(1/z)/z
$$
are jointly differentially independent over $\mathbb C(z)$. A relation would continue through the connected exterior and contradict (1) on the negative real ray. Hence a differential equation for the whole second series cannot be obtained even with access to the first series and its derivatives. The constant coefficient of the second series is still $a$, whose evaluation is a separate question.
