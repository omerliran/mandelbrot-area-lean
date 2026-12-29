# Recovering the area from a single period and a real maximum

Informal argument for review, 29 December 2026. Only the first inverse multiplier derivative at each retained center is used. Neither a sum over earlier periods nor a matching of two root lists is needed. The remaining problem is to evaluate a limiting maximum in finite form. The results here use the [joint Lean exceptional-nullity theorem](swarm/exceptional/ZeroExceptional.lean). The new limit calculations are on paper.

Write $a=|M|/\pi$, $a_p$ for the total normalized area of the attracting components of exact period $p$, $dm=dA/\pi$, and
$$
 J(U)=\sum_{U(\alpha)=0}|\alpha|^2
$$
for a nonzero polynomial with all complex roots counted with multiplicity. At each exact period-$n$ center $b$ put
$$
 z_i=f_c^i(0),\quad D_b=\prod_{i=1}^{n-1}2z_i(b),\qquad
 u_b=\frac1{2D_b z_n'(b)} .
$$
These are [the first derivatives](CenterResidues.md) of the inverse multiplier maps. Define the two polynomials $P,Q$ at this **one period** by
$$
 P(c)=\prod_{b}(c-b),\qquad
 Q(c)=n\sum_b u_b\,\frac{P(c)}{c-b},\qquad R_n=Q/P.               \tag{1}
$$
One may use all centers of exact period $n$, or retain only
$$
                   \log|D_b|<K\sqrt{n\log(2n)}
$$
for a sufficiently large fixed $K$. See [DerivativeBands](DerivativeBands.md) for the deletion bound. Write $D=\deg P$. Then $\deg Q<D$ with the usual convention for the zero polynomial. At an empty list use $P=1$, $Q=0$ and $J(1)=0$.

## 1. The formula

For $v\in I=[1/4,5]$ set
$$
             F_n(v)=J(P-nvQ),\qquad
             x_n=\min\operatorname*{arg\,max}_{v\in I}
                               \big(F_n(v)-2v\big).
$$
For all integers $n$ tending to infinity we have
$$
 \boxed{\displaystyle x_n-\sum_{p\mid n}a_p\longrightarrow0.}       \tag{2}
$$
In particular
$$
             \boxed{\displaystyle a=\lim_{j\to\infty}x_{j!}.}     \tag{3}
$$
The same works at $n=\operatorname{lcm}(1,\ldots,j)$, or along any sequence tending to infinity eventually divisible by each positive integer. At prime periods the limit instead is $a_1=3/8$.

An equivalent formulation uses the sum of squared moduli alone. Maximize
$$
                  J\left((c^2+v-5)(P(c)-nvQ(c))\right)
$$
over the same interval. The extra two roots contribute $10-2v$, including multiplicity at $v=5$.

The degree in the original root calculation is $D$, at most $\exp(O(\sqrt{n\log(2n)}))$ in the sparse version. The full-list $P,Q$ have rational coefficients since the exact centers are a Galois-stable set of algebraic numbers and $u_b$ is a rational function of $b$ over the rationals. The sparse input is still algebraic for any chosen subset. All finite maximizers can be described by real algebraic equations and inequalities with quantifiers. Indeed one can quantify the real and imaginary parts of an ordered list of roots, requiring equality of the coefficients of the factored monic polynomial. Root continuity gives existence, and real quantifier elimination shows the least maximizer is algebraic. There is no claim that determining the maximum is inexpensive.

Up to an additive constant, the entire limiting objective on a divisible sequence is $2a\log v-2v$. We prove convergence in all finite integral powers and the upper estimate needed to pass to maxima. We do not assume pointwise convergence at a chosen shift.

## 2. The rational function in the parameter plane

At any fixed attracting or escaping parameter $c$, for the full list and all sufficiently large $n$,
$$
                R_n(c)=p\mathbf 1_{p\mid n}+O_c(e^{-\epsilon_c n}) .\tag{4}
$$
Here $p$ is the period of the attractor when present. Read the main term as zero on the escaping set. Use [PeriodTrace (4)](PeriodTrace.md#2-all-the-weak-multipliers-together) and [OrbitOrders §4](OrbitOrders.md#4-the-pointwise-logarithm-from-escaping-disks). The inverse disks used there exist because the postcritical closure misses $J_c$. By disjointness of inverse images of the small escaping disk at each patch of a finite cover of the Julia set $J_c$ the sum over all times, all patches and all inverse branches of the squared supremum derivative on each patch is finite. Thus
$$
 B_j=\sup_{x\in J_c}\sum_{f_c^j(y)=x}|(f_c^j)'(y)|^{-2}
$$
is summable in $j$ before making any fixed point argument. Since all those $y$ are again in $J_c$, $B_{j+k}\le B_jB_k$, yielding exponential decay from one term below one and finitely many bounded terms. All the branches contract on the patch disks at large $j$. There is at most one fixed point per patch and branch. Koebe distortion on the larger disks gives
$$
         \sum_{f_c^j(x)=x,\ {\rm rep}} |(f_c^j)'(x)|^{-2}
                             \le C_c e^{-\epsilon_c j}.
$$
Every repelling cycle of period $d$ therefore has multiplier of modulus at least $\exp(\epsilon'_c d)$ with a smaller positive exponent if needed to include small periods. Put $\Lambda_x=(f_c^n)'(x)$. At these parameters every root of $f_c^n(x)-x$ is simple. Summing residues of $1/(f_c^n(x)-x)$ gives $\sum_x 1/(\Lambda_x-1)=0$ over the finite fixed points, since the residue at infinity vanishes. In this identity replace the repelling terms $1/(\Lambda-1)$ by $1/\Lambda$ at a cost $O_c(e^{-\epsilon_c n})$. The finite attractor, if fixed by the iterate, has contribution $-p+O_c(e^{-\epsilon''_c n})$. The shorter repelling cycles, for each $n=dl$ with $l\ge2$, cost at most $C_c\exp(-\epsilon_c d-\epsilon'_c(l-2)d)$ by taking out the additional $l-2$ powers. The exponent is at most $-c_0n$ for some $c_0>0$, since $(l-1)d\ge n/2$. The number of divisors is at most $n$. The remaining exact-period sum over points is $n$ times the sum over cycles. By PeriodTrace (4) this is exactly $R_n$, proving (4) here. At a superattracting $c$ of a fixed smaller period, the exact-period terms remain regular for large $n$.

On $|c|\ge8$, all periodic points have modulus greater than two since their moduli are at most $r=(1+\sqrt{1+4|c|})/2$ and at least $\sqrt{|c|-r}>2$. Thus $|R_n(c)|\le 2^{-n}$ since there are at most $2^n$ points and each multiplier product has modulus at least $4^n$.

In the sparse case take $K$ sufficiently large for
$$
               \sum_n n^2 \sum_{b:n,\ {\rm deleted}} |u_b|<\infty .
$$
On $B=\{|c|<8\}$ the integral of $|c-b|^{-1}$ is bounded uniformly in $b$, and off $B$ there is uniform separation. Thus multiplication of $R_n$ by $n$ gives a field that changes by $o(1)$ almost everywhere on $B$ and uniformly outside under the sparse deletion. In either version we have, with $W_n=nR_n$,
$$
 W_n(c)=n p\mathbf1_{p\mid n}+o_c(1)
$$
for almost every attracting parameter of period $p$, and $W_n(c)=o_c(1)$ almost everywhere on the exterior. The [exceptional-nullity result](swarm/exceptional/ZeroExceptional.lean) exhausts the plane up to a null set. All the roots of $P-nvQ$ lie in $B$ for large $n$ uniformly over $v\in I$, by the estimate outside $B$.

## 3. Passing to the maximum

Let $\langle u\rangle_I$ be the mean of $u$ on $I$ with respect to ordinary length. If $y\in\mathbb C$ write
$$
         K_I(v,y)=\log|v-y|-\langle\log|\cdot-y|\rangle_I,\qquad
         K_I(v,\infty)=0 .
$$
This depends continuously on $y$ as a map from the sphere into $L^q(I)$ and into $L^q_{\rm loc}(\mathbb C)$ for every finite $q\ge1$. The bounds are uniform in $y$ on each fixed domain. Near finite $y$, clip the logarithm below at $-T$. The negative tail in the line norm to power $q$ is $O_q(e^{-T})$ by comparison with an interval of length $2e^{-T}$ using $|\Re y-v|$, and the planar analogue costs $O_q(e^{-2T})$. At infinity the centered kernel tends to zero uniformly on compact sets. As a function of both arguments this kernel is upper semicontinuous and bounded above on any compact set of $v$ times the sphere, allowing $-\infty$ at a pole.

For $|\alpha|<8$, angular integration gives
$$
              \int_B\log|c-\alpha|\,dm(c)
                       =64(\log 8-1/2)+|\alpha|^2/2.
$$
Indeed the circular mean at radius $r$ is $\log\max(r,|\alpha|)$. Factoring both monic polynomials and using this identity gives
$$
 \begin{aligned}
 F_n(v)-J(P)&=2\int_B\log|1-vW_n(c)|\,dm(c),\\
 F_n(v)-\langle F_n\rangle_I
        &=2\int_B K_I(v,1/W_n(c))\,dm(c).                          \tag{5}
 \end{aligned}
$$
The equalities hold at every $v\in I$ for all sufficiently large $n$. The logarithms are integrable for each shift, and averaging in $v$ is justified by the uniform log-kernel estimate after separating $\log|W_n|$. If $Q=0$, the second equality holds directly. Use the convention $1/0=\infty$ for the argument on the sphere in (5).

Put $a(n)=\sum_{p\mid n}a_p$, and let $E_n$ be the set of attracting parameters whose attracting period divides $n$. By §2 the spherical distance from $1/W_n$ to the function equal to zero on $E_n$ and infinity off it tends to zero almost everywhere. This holds even though $E_n$ need not converge. By the kernel continuity and boundedness, integration in (5) gives, for each finite $q\ge1$,
$$
 \|F_n-\langle F_n\rangle_I-2a(n)K_I(\cdot,0)\|_{L^q(I)}\to0.
$$
Furthermore if $v_n\to v\in I$, then
$$
 \limsup_n \big(F_n(v_n)-\langle F_n\rangle_I-2a(n)K_I(v_n,0)\big)
                                                               \le 0.    \tag{6}
$$
Indeed $K_I(v_n,1/W_n(c))-\mathbf1_{E_n}(c) K_I(v_n,0)$ is bounded above uniformly and tends to zero almost everywhere, since $I$ stays away from zero. Apply reverse Fatou.

Along any subsequence with $a(n)\to a_*$ and maximizing arguments tending to $x_*$, the limit objective after centering $F_n$ is
$$
                         2a_*K_I(v,0)-2v.
$$
By (6) its value at $x_*$ bounds the upper limit of the maxima of the centered objectives. Their lower limit is at least its value at every $v\in I$, by averaging on arbitrarily small intervals around $v$ and using the $L^1$ convergence. Thus $x_*$ maximizes this strictly concave function. Since $3/8=a_1\le a_*\le4$, the unique maximizer $a_*$ is interior. Here $a_1$ follows by integrating the squared derivative of $w/2-w^2/4$ on the unit disk. Compactness proves (2) for any choice of maximizers, and $\sum a_p=a$ gives (3) by dominated convergence.

## 4. A single fixed shift for almost every choice

The uncentered formula has a second use. For each finite $q\ge1$,
$$
 \left\|\frac{F_n-J(P)}{2\log n}-a(n)\right\|_{L^q(I)}\to0.         \tag{7}
$$
When $n=j!$, convergence to $a$ holds at **almost every fixed** $v\in I$. This does not specify an algebraic shift with the property.

To prove this, first observe
$$
                \int_B |W_n|\,dm\le C n^2\sum_{b:n}|u_b|
                                      \le C(2n)^C
$$
by [WeakSquare (3)](WeakSquare.md). Thus $\log^+|W_n|/\log n$ is bounded in every fixed finite $L^q(B)$ for $n\ge2$, by integrating the tail bound $\min(1,C(2n)^C n^{-s})$ at height $s$. Its difference from $\mathbf1_{E_n}$ tends to zero almost everywhere by §2. Uniform integrability gives
$$
             \frac1{\log n}\int_B \log^+|W_n|\,dm-a(n)\to0.       \tag{8}
$$
Uniformly in complex $w$, the $L^q(I)$ norm of $\log|1-vw|-\log^+|w|$ is bounded. For $|w|\le1/10$ this is immediate and otherwise use $\log|v-1/w|$ and a bounded constant. The first identity of (5) now proves (7). The error compared with the left integral in (8) is $O_q(1/\log n)$ in $L^q(I)$. At $n=j!$ the squares of these error norms for $q=2$ are summable, proving the almost-everywhere assertion. More generally the same argument applies to the difference in (7) along any subsequence with $\sum (\log n)^{-q}<\infty$.

## 5. A deterministic pair of polynomials without optimization

There is also an explicit formula with a larger degree. Take $d=\max(1,D)$ and $n\ge2$. Then
$$
 \boxed{\displaystyle
     \frac{J(P^d-(nQ)^d)-d J(P)}{2 d\log n}
                              -\sum_{p\mid n}a_p\to0.}             \tag{9}
$$
Indeed the mean of $J(P-n e^{i\theta}Q)-J(P)$ over uniform angle is exactly $2\int_B\log^+|W_n|\,dm$ by the disk identity and Jensen in the shift variable. The roots lie in $B$ for large $n$ by §2. The positive log part is bounded by $\log(1+|W_n|)$, integrable at fixed $n$, and Jensen also bounds the mean of the negative part by this quantity.

The variation of the root sum around that circle is $O(D)$. To see this, follow all roots between the finitely many critical shifts of the map $P/(nQ)$. On these arcs the roots are simple and they have continuous endpoint limits by algebraicity. They trace the real algebraic curve
$$
                        |P(c)|^2-n^2|Q(c)|^2=0,
$$
using each regular point at most once since the shift is uniquely determined. The curve has degree $2D$ and each generic vertical line intersects it at most $2D$ times. Integrating the number of crossings between $-8$ and $8$ bounds the sum of variations of the real coordinates by $32D$, first on closed subarcs and then by increasing limits. The imaginary coordinates satisfy the same bound. The squared norms therefore have total variation $O(D)$ since the roots are bounded. The empty list is immediate.

Replacing the circular mean by $d$ equally spaced samples costs $O(D/d)$ by this variation bound. The product of the sampled polynomials is $P^d-(nQ)^d$, so their root sums add with multiplicity. After division by $2\log n$ the error tends to zero. Equation (8) proves (9).

## 6. An unpenalized maximum

Take $n=j!$ and use instead
$$
  W_n^\circ=(1-n)R_n+nR_n^2,\qquad
  F_n^\circ(v)=J\left(P^2-v((1-n)PQ+nQ^2)\right).
$$
For $v$ in $I^\circ=[1/8,15/16]$, let $y_n$ be any real maximizer of $F_n^\circ$. Then
$$
                         y_n\to1-\frac{3}{8a}.
$$
The degree here is $2D$, and we no longer subtract $2v$ in defining the objective. In fact $W_n^\circ$ tends almost everywhere to zero on the escaping set, one on the main cardioid, and infinity on the remaining attracting components. At period one use $R_n=1+o(1/n)$ from §2. Outside $B$ the convergence to zero is uniform. Applying §3 on $I^\circ$ leaves the limiting function up to an additive constant
$$
                  2a_1\log(1-v)+2(a-a_1)\log v .
$$
Its unique maximizing point lies inside $I^\circ$, since $7/16\le a\le 4$ gives $1/7\le1-a_1/a\le29/32$. The lower bound includes the period-two disk of radius $1/4$. The same proof by upper limits and interval averages applies.

In (2) and (9), periods not divisible by a given $p$ omit its contribution. The distinction persists even though the formulas use no lower-period input. The unknown coefficient of the limiting log function in §3 is precisely what a separate evaluation still needs to determine.
