# The area slope for other starting points

Informal proof, 31 December 2026. This addresses the two missing hypotheses in §1 of [Start, #3024](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:ad44ca34d3c6e5c1a77b3e0838d6e633aca01f265758973e18f30d452dab774e) for a **difference** of potentials at large times. It extends the argument in [LargeTime §4](LargeTime.md#4-independence-from-the-interior-classification). We can avoid both domination of the constant and a classification of all marked bounded orbits.

Use an arbitrary nonconstant polynomial $s(c)$ and write
$$
 \begin{aligned}
   X_0&=s(c),\qquad X_{k+1}=X_k^2+c,\qquad
       M_s=\{c:\sup_k|X_k(c)|<\infty\},\\
   Q_0&=1,\qquad Q_{k+1}(t,c)=2X_k(c)Q_k(t,c)+t^{k+1},\\
   J_n(t)&=\sum_{Q_n(t,c)=0}|c|^2,\qquad
   V_n(r)=\frac1{2n}\operatorname{avg}_{|t|=r}J_n(t).
 \end{aligned}
$$
Take all roots with multiplicities. With $dm=dA/\pi$, the result for every $r\ge4$ is
$$
    \boxed{\displaystyle
       \lim_{n\to\infty} r\partial_r^\pm V_n(r)=m(M_s).}            \tag{1}
$$
Thus for any $4\le r_1<r_2$,
$$
       \lim_{n\to\infty} \frac{V_n(r_2)-V_n(r_1)}{\log(r_2/r_1)}
                              =m(M_s).
$$
In fact the difference from the mean at radius four converges as a function of complex time, on every bounded annulus $4<|t|<A$,
$$
        \frac{J_n(t)}{2n}-V_n(4)
             \longrightarrow m(M_s)\log(|t|/4)                     \tag{2}
$$
in every finite $L^q$ and in $W^{1,b}$ for $1\le b<2$. No pointwise assertion throughout that annulus is made.

## 1. Compactness of the time kernels

Fix $A>4$. A sufficiently large parameter disk $B$ contains $M_s$ and all parameter roots for $|t|\le A$. Indeed at large $|c|$, $|s(c)|>\max(2\sqrt{|c|},2A)$ and the orbit grows from there. Thus $Q_n(t,c)/Q_n(0,c)$ differs from one by at most $\sum_{j\ge1}4^{-j}<1$. The degree and leading coefficient in $c$ are independent of $t$. Using the disk mean in [ClockTrace (5)](ClockTrace.md#3-the-parameter-integral) then factoring the monic time polynomial gives, for $0<R\le A$,
$$
    \frac{J_n(t)}{2n}-V_n(R)
        =\int_B\frac1n\sum_{Q_n(\tau,c)=0}
        \big(\log|t-\tau|-\log\max(R,|\tau|)\big)\,dm(c).            \tag{3}
$$
Jensen and bounded one-sided logarithmic difference quotients give
$$
  r\partial_r^\pm V_n(r)=\int_B\frac1n
              \#\{\tau:Q_n(\tau,c)=0,\ |\tau|\le r\}\,dm(c),        \tag{4}
$$
with strict inequality for the left derivative. The integrands are between zero and one.

The kernel in (3) is continuous in $\tau$ on the whole Riemann sphere into $L^q(|t|<A)$ and $W^{1,b}(|t|<A)$, taking value zero at infinity. Use continuity of translations of a smoothly cut off log kernel with gradient of magnitude $1/|t|$ near zero. At infinity use $\log|1-t/\tau|$ and its first derivatives. Domination now requires only the finite measure of $B$.

## 2. The threshold four

Ignore the countable set where $X_j=0$ for some $j$. For each escaping parameter $Q_n(t,c)/Q_n(0,c)$ converges locally uniformly to an entire function with value one at zero. Hence the proportion of time roots in each compact set tends to zero. The corresponding norm contribution to (3) tends to zero as well.

By [StepResponse §7](StepResponse.md#7-check-of-the-maximum-principle-in-the-question), $M_s\setminus M$ has zero measure. Thus for almost every bounded marked orbit $|c|<2$. All of its points have modulus at most $L=(1+\sqrt{1+4|c|})/2<2$. The polynomial
$$
      u^n Q_n(1/u,c)=1+\sum_{j=1}^n
                         u^j\prod_{k=n-j}^{n-1}2X_k
$$
is uniformly bounded on compact subsets of $|u|<1/(2L)$. Hence there are only a bounded number of time roots of modulus at least $r$ for any fixed $r>2L$, by Jensen. All time roots have modulus at most $4L$, and every fixed positive power sum is bounded independently of $n$ by Newton's identities on the leading coefficients. Every subsequential weak limit of their probability measures is therefore supported in $|\tau|\le 2L$ with vanishing positive moments. For $|t|>4$ the integral of the kernel (3) at $R=4$ against any such limit is $\log(|t|/4)$ by geometric expansion. Continuity of the kernel into the given norm spaces implies norm convergence along that subsequence by a finite partition of unity in $\tau$. The answer is the same on all subsequences. Dominated convergence in (3) and (4) proves (1) and (2).

For a direct version avoiding any parameter classification, choose $R$ larger than twice the maximum escape bound $L$ on $M_s$ and replace four by $R$ throughout. A further variant for bounded measurable marks on any finite measure parameter disk uses only the right sides of (3) and (4). Use $R>2\sup L$ on the disk and assume the orbit avoids zero almost everywhere.

## 3. What happens below four

Suppose additionally that almost every bounded marked orbit converges to an attracting cycle. Write $\theta=|\lambda|^{1/p}$ for its geometric mean multiplier, omitting centers. Then (1) holds already for $r\ge1$, and (2) holds on the disk $|t|<A$ if the right side is replaced by
$$
                \int_{M_s}\log\frac{\max(|t|,\theta(c))}{4}\,dm(c).
$$
Indeed the time measures at a bounded parameter converge to the uniform law on the circle of radius $\theta$. The proof of [ClockTrace §2](ClockTrace.md#2-time-zeros) works without change. On $|t|<\theta$ use normal convergence of $Q_n(t,c)/Q_n(0,c)$, and on $|t|>\theta$ use the reverse polynomials on the subsequences of fixed final phase. Their coefficients converge along these subsequences with geometric majorants at every radius larger than $\theta$. Thus all limiting mass is on that circle, and the power sums determine its angular distribution. Use the same continuous kernels. This still needs no bound on the integrals of $-\log|D_n^s|/n$.

The additional hypothesis holds for almost every constant perturbation $s(c)+h$ in the complex $h$ plane. Outside $M$ apply StepResponse for each such polynomial. In $M$ use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and Fubini. For each attracting parameter the filled Julia set outside the attracting basin consists of the hyperbolic Julia set, which has zero area by porosity. Thus the translation variable lands there on a null set. For a prescribed polynomial, the contact argument of StepResponse within each hyperbolic component gives the same conclusion except if the mark follows a Julia point holomorphically throughout an open parameter disk. This qualification is unnecessary in (1) and (2).

There is also an unconditional answer at one. For $s$ as above let $\mathcal B_s$ be the set of parameters where the marked orbit converges to a finite attracting cycle. Then
$$
             \lim_n\partial_r^\pm V_n(1)=m(\mathcal B_s).          \tag{5}
$$
Indeed, by exceptional nullity and the exterior result, only orbits on hyperbolic Julia sets remain to consider. At each such point the spatial derivatives grow at least exponentially with rate greater than one, by uniform expansion on that Julia set. Thus the power series in time converges normally on a disk strictly larger than the closed unit disk, and the time roots there cost only $O_c(1)$. Use (4) again. The same proof works on a finite parameter disk directly with the right side of (4) for any entire mark without an identically zero iterate. This makes any discrepancy between radii one and four explicit.

The subtraction in (2) is important. We have not derived an uncentered value of the intercept. In particular the slope formula applies to marks of varying areas, so it cannot by itself fix the critical value.
