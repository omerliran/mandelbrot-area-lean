# Parameter derivatives for two orbits that meet later

Informal proof for review, December 31, 2026. This is a quantitative result about the delayed pairings in [Recoding](Recoding.md). It controls the energy of a logarithmic gap in the quadratic family. It also gives an estimate for a conditional velocity, including tests that depend on the conjugate of the moving point. The area itself still has no finite evaluation here.

## 1. Statements

Use $f(z)=z^2+c$, $dm=dA/\pi$ and write $\mu_c$ for the dynamical harmonic probability measure. The parameter varies on any fixed compact disk. At an attracting or escaping parameter, write $v(X)$ for the parameter derivative of a Julia point $X$, using a fixed external angle in the connected case, and the fixed sign label in the escaping case. These motions are local and holomorphic. By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) these two cases suffice when integrating in $dm(c)$. Recall
$$
           \int \mathbb E |v(X)|^2\,dm(c)<\infty                     \tag{1}
$$
on every compact disk, by the moment argument of [PairLog §6](PairLog.md).

Let
$$
         \mathcal P^m g(w)=2^{-m}\sum_{f^m x=w} g(x)
$$
with multiplicities. This is conditional expectation for $X$ with law $\mu_c$ and $f^m X=w$. For a smooth complex function $g$ on a sufficiently large disk of points there is a constant $C$ depending only on the parameter disk such that
$$
 \boxed{\displaystyle
 \int\!\int\left|\mathcal P^m(v g)(w)-\mathbb E[v(X)g(X)]\right|^2
       d\mu_c(w)\,dm(c)
       \le C\|g\|_{C^2}^2(m+1)2^{-m/2}.}                           \tag{2}
$$

Fix a nonzero forward lag $d\ge1$ and a depth $h\ge0$. Let $W\sim\mu_c$, choose $X$ uniformly from $f^{-(h+d)}W$ and independently given $W$ choose $Y$ uniformly from $f^{-h}W$. Write $\rho$ for this coupling and $\perp$ for independent points of law $\mu_c$. For both, put
$$
     V(c)=\mathbb E\log^2|X-Y|,\qquad
     B(c)=\mathbb E\left|\frac{v(X)-v(Y)}{X-Y}\right|^2.
$$
There are $C<\infty$, $\gamma>0$, depending only on the parameter disk, such that
$$
    \boxed{\quad
      \sup_c|V_\rho(c)-V_\perp(c)|\le C2^{-\gamma(h+d)},\qquad
      \int |B_\rho-B_\perp|\,dm(c)\le C2^{-\gamma h}.
          \quad}                                                     \tag{3}
$$
The second estimate is in total variation for the energy measures. In particular it can be restricted to the Mandelbrot set without a bound for the area of a thin collar of its boundary. The better exponent involving the longer path in the first estimate gives a weak estimate for the Laplacians. We do not infer the longer exponent for total variation.

Here is an angular consequence on $M$. Let $A_{jk}(c)$ be the polynomials defined by
$$
 \log\frac{\psi_c(u)-\psi_c(v)}{u-v}
         =-\sum_{j,k\ge1} A_{jk}(c)u^{-j}v^{-k},
$$
where $\psi_c$ is the dynamical inverse exterior map. Set $D=2^d$ and $s=2^h$. Then
$$
 \int_M\left|
       \sum_{\ell\ge1}\sum_{r=0}^{s-1}
       \left|\sum_{\substack{j+Dk=\ell\\ k\equiv r\bmod s}}
                 A'_{jk}(c)\right|^2
       - \sum_{j,k\ge1}|A'_{jk}(c)|^2
           \right|\,dm(c)\le C2^{-\gamma h}.                       \tag{4}
$$
The bound is uniform in the positive lag. It controls the net cross terms. The diagonal includes $|A'_{11}|^2=1/4$, together with infinitely many other terms. Section 7 isolates the part that cannot be changed by these lag averages.

## 2. Uniform estimates with a prescribed target

Work on a slightly larger parameter disk than the one of interest, and choose a large point disk containing all filled Julia sets there, with room to spare. We give details of the estimate
$$
       \left|\mathcal P^m F(w)-\int F\,d\mu_c\right|
       \le C\|\Delta F\|_\infty (m+1)2^{-m/2} ,                     \tag{5}
$$
for smooth $F$ supported in a fixed large disk. Use a target $w$ in a fixed disk that is either escaping or on the Julia set. When $|c|\ge1/16$, any bounded target works.

For the Green function $g_c$ the difference $2^{-m}\log^+|f^m z|-g_c(z)$ is uniformly $O(2^{-m})$ by telescoping. Thus it suffices to bound the integral of $\log^-|f^m z-w|$ over the support disk. Indeed the positive logs with and without the bounded translation differ by $O(1)$, and the log potential of the root measure in (5) is $2^{-m}\log|f^m z-w|$.

There is an absolute $\epsilon>0$ such that on any backward path from an allowed target two consecutive points cannot both have modulus at most $\epsilon$.
Take $\epsilon=1/32$. For $|c|\ge1/16$ this follows from the recurrence. Otherwise the closed disk of radius $1/4$ lies strictly in the bounded Fatou set.

Suppose $|f^m z-w|<e^{-t}$ with $t>0$. Follow a path $w_m=w,\ldots,w_0$ backwards, at each stage choosing the root nearest $f^j z$. The errors $e_j=|f^j z-w_j|$ satisfy
$$
              e_j\le\sqrt{e_{j+1}},\qquad
              e_j\le e_{j+1}/\epsilon\quad (|w_j|\ge\epsilon).
$$
Use the product of the two root distances, the larger being at least $|w_j|$. Hence $z$ lies in one of at most $2^m$ disks of radius $\epsilon^{-m}\exp(-t/2^{\lceil m/2\rceil})$. Integrating the lesser of the sum of their areas and the fixed support area over $t>0$ gives $O((m+1)2^{m/2})$. This proves (5) by the planar log potential formula.

## 3. Conditional velocity

For a smooth compactly supported complex $F$ put
$$
        H(c,w)=\mathcal P^m F(w)-\int F\,d\mu_c .
$$
On either stable locus, differentiating along a moving target $w$ with fixed label gives
$$
        \partial_c H=\mathcal P^m(v F_z)(w)-\mathbb E[v F_z].
$$
Here $\partial_c$ is the Wirtinger derivative and $F_z$ is computed in the point variable. This formula uses the conditional law of the labels, which is locally independent of the parameter. The small amplitude (5) gives a derivative estimate in the **integrated** norm, as we detail next.

Set $b_m=(m+1)2^{-m/2}$, $K(c)=\mathbb E|X|^2$ and $J(c)=\int |H(c,w)|^2d\mu_c(w)$. We may first take $F$ real. We claim that for an absolute choice of the disk-dependent constant $C_0$,
$$
                 J+C_0 b_m\|F\|_{C^2}^2 K
                          \quad\text{is subharmonic}.               \tag{6}
$$
This claim avoids any integration by parts across an unverified boundary trace of $H$.

Approximate $W$ by a uniform root of $f^N w=e^{2^N u}$, with $u>0$ small and fixed and $N$ sufficiently large that the target escapes on the whole parameter disk. All these points are bounded uniformly for $u\le1$. Approximate $X$ by choosing a uniform $m$-step preimage of that root. In $H$ subtract the average of $\mathcal P^m F$ over the approximating $W$ law. In particular (5) bounds the approximating $H$ by $C b_m\|F\|_{C^2}$, with no error from approximating the mean.

Off the finite branch set all sheets are holomorphic and the absolute Laplacian of $F(x(c))$ is at most $C\|F\|_{C^2}|x'(c)|^2$. In $\Delta(H^2)$ retain the nonnegative gradient term and bound $2H\Delta H$ below by minus its absolute value. Averaging the remaining costs, both from the conditional term and its mean, gives at most $C b_m\|F\|_{C^2}^2$ times the Laplacian of the approximating $K$, by $\Delta|x(c)|^2=4|x'(c)|^2$. Thus (6) holds for the approximations. At a branch point the symmetric sums are continuous, since the finite preimages including multiplicities vary continuously as multisets. This removes the branch set in the subharmonic inequality.

As $N\to\infty$ the approximating $W$ law has limiting log potential $\max(g_c,u)$. Indeed the potentials converge off the level $g_c=u$, which has area zero by harmonicity on the escape set. They are locally uniformly integrable by boundedness of the roots and local square integrability of each translated logarithm. Now let $u\downarrow0$. The measures converge weakly to $\mu_c$, and the $X$ laws also converge to $\mu_c$ by balance. At fixed $m$ the conditional averages are continuous in $(c,w)$ by the same multiset property. Thus the expressions in (6) converge pointwise and locally boundedly to the desired continuous functions, and (6) follows.

On the stable sets we can repeat the differentiation for the limiting laws by using the holomorphic motions, locally bounded together with their derivatives on smaller parameter disks by Cauchy's estimate. The Laplacian in (6), with the same sufficiently large constant, dominates
$$
                         8\int|\partial_c H|^2\,d\mu_c
$$
there. To integrate use a nonnegative smooth cutoff equal to one on the parameter disk of interest. By transferring the Laplacian to the cutoff, the full mass it tests is $O(b_m\|F\|_{C^2}^2)$ by (5) and the local bound for $K$. By positivity this bounds the integral on the stable sets. Applying the estimate to the real and imaginary parts allows complex $F$.

Finally choose $F$ with $F_z=g$ on the disk of Julia points. One can cut off $g$ on a larger disk and convolve with $1/(\pi\bar z)$ for planar area, then cut off $F$ sufficiently far out. The $C^2$ norm is controlled by that of $g$ by taking the derivatives on the smooth factor and using local integrability of the kernel. This proves (2).

## 4. A small gap is unlikely uniformly in **both** lengths

For either coupling in §1 we have, with uniform constants,
$$
         \Pr(|X-Y|\le r)\le C r^\alpha\qquad(0<r<1),\quad\alpha>0.    \tag{7}
$$
Write $X_j=f^j X$, $Y_j=f^j Y$ and take a fixed Lipschitz bound $L\ge2$ for $f$ on a disk containing all the relevant points. The event forces $|X_j-Y_j|\le\epsilon$ for $0\le j<n$, with $n$ at least $\log(1/r)/\log L-O(1)$ and $\epsilon=1/32$ as in §2.

Under the delayed coupling, sample a long enough forward path of $X$ backwards with the usual fair inverse steps. For $j\ge h$, the target $Y_j=X_{j+d}$ is known before the choice of $X_j$, since $d\ge1$. For $j<h$ we can make the $Y_j$ choice first, independently of the remaining $X$ choices given the common tail. For independent points we may simply reveal the whole $Y$ path. In every case the two possible $X_j$ are opposites. If both pass the test then both have modulus at most $\epsilon$. At the very next inverse step at most one choice can pass, by §2. Thus any two consecutive tests backwards succeed with conditional probability at most $1/2$, including a possible double root counted twice. The bound $2^{-\lfloor n/2\rfloor}$ proves (7).

There is also a small-gap estimate for the kinetic term,
$$
 \int\mathbb E\left[\mathbf1_{\{|X-Y|\le r\}}
       \left|\frac{v(X)-v(Y)}{X-Y}\right|^2\right]dm(c)
                               \le C r^\alpha .                     \tag{8}
$$
Use the potential
$$
              U(c)=\mathbb E\left(\log^+\frac{2r}{|X-Y|}\right)^2.
$$
This potential is continuous subharmonic. For the independent coupling the argument is [PairLog §1](PairLog.md), using the convex function $(\log(2r)-t)_+^2$ of a harmonic logarithm in place of $t^2$. For the delayed coupling approximate $W$ as in §3, now also averaging over a uniform phase of the large endpoint. On the finite sheets $X=Y$ is impossible since it would make the escaping $W$ periodic. Average over the two inverse choices with multiplicities as in §1, so root collisions within either list give removable singularities for the subharmonic inequality.

For passage to the limit at fixed $h,d$ the same Hölder bound for the approximating log potentials as in PairLog §1 applies to the marginal of $X$. Its potential is $\max(2^{-h-d}u,2^{-(N+h+d)}\log^+|f^{N+h+d}z|)$ by circular averaging. Hence the probability of a disk of radius $\delta$ is at most $C\delta^\beta$, $\beta>0$. A small gap implies
$$
         |f^{h+d} X-f^h X|=|f^h Y-f^h X|\le L^h |Y-X| .
$$
Use a sufficiently large fixed orbit disk here, since the orbits through the common point stay bounded uniformly. The polynomial on the left has degree $2^{h+d}$ and is monic, so a gap below $\delta$ puts $X$ within $(L^h\delta)^{1/2^{h+d}}$ of one of its roots. This fixed-length bound suffices for uniform integrability of the log squares in the approximations. It is (7), proved separately for the limiting laws, that gives the uniform estimate in $h,d$.

By (7) we have $0\le U\le C r^\alpha$ on the larger disk. On the stable sets its Laplacian dominates twice the integrand in (8), since the logarithm of each nonzero gap is harmonic locally and the convex function has second derivative two in the indicated range.
Here the two labels are distinct almost surely, and distinct points remain distinct in a motion chart. One can integrate the Laplacian inequality against a nonnegative compactly supported test first for each pair, then over the labels by positivity and local integrability. The same cutoff argument as in §3 proves (8). In particular each $B$ in (3) is locally integrable, uniformly in the lengths, by using (1) away from the small gap.

For completeness the energy has no extra boundary part. First $\mathbb E\log|X-Y|=0$ at every $c$. For the independent law this is the equilibrium potential. For the delayed law take the product over $Y$ to reduce to $2^{-h}\mathbb E\log|Z-f^d Z|$ with $Z=f^h X$. The roots of the last monic polynomial up to sign are periodic points, so again their equilibrium potentials are zero. Thus for $t=\log|X-Y|$ and $A>0$,
$
                 V=\mathbb E[(t+A)_+^2-A^2]
                         +\mathbb E[(-t-A)_+^2].
$
The second term has Laplacian of locally exponentially small mass in $A$ by the argument just given. For the first term the finite-sheet approximation gives
$
       0\le \Delta\mathbb E[(t+A)_+^2]\le C e^{2A}\Delta K .
$
Indeed the first derivative matches at $t=-A$ and the bound uses $|X'-Y'|^2\le2(|X'|^2+|Y'|^2)$ on the holomorphic sheets. At branch points use removal on both sides of the subharmonic comparison, and then pass to the limit. The right hand side has no mass on the exceptional set by [PairLog §6](PairLog.md). On the stable sets differentiation for the cutoff uses ordinary holomorphic labels. At the single cutoff level one can either smooth the cutoff or observe that each nonconstant holomorphic gap spends zero parameter area on a level circle, and a constant gap contributes zero. As $A\to\infty$ the resulting densities increase to $2B$. Consequently $\Delta V=2B\,dA$ as measures with ordinary planar area $dA$, proving the asserted interpretation of (3).

## 5. Proof of the two rates

Given $Y$, the law of $X$ is uniform on the $(h+d)$-step preimages of $f^h Y$. Replace $\log^2|x-y|$ by a smooth cutoff version agreeing for distances at least $2r$ and vanishing for distances at most $r$, $0<r<1/4$. Use fixed large support cutoffs as needed. Its $C^2$ norm costs at most $C r^{-4}$. The error under either law costs $C r^{\alpha/2}$ by (7). Thus (5) bounds the left side of the first estimate in (3) by
$$
                   C(r^{\alpha/2}+r^{-4} b_{h+d}).
$$
For example $r=2^{-3-(h+d)/16}$ gives exponential decay.

For the second estimate cut off $|x-y|^{-2}$ in the same manner, at cost $C r^\alpha$ by (8). The resulting kernel on a fixed large box has a Fourier series
$$
       \sum_{j,k\in\mathbb Z^2}a_{jk} e_j(x)e_k(y),\qquad
       \sum_{j,k}|a_{jk}|(1+|j|)^2(1+|k|)^2\le C r^{-12},            \tag{9}
$$
where $e_j$ are the unit-modulus characters of the periodized box. Indeed the derivatives up to order ten cost $O(r^{-12})$, and $(1+|(j,k)|)^{-6}$ is summable in dimension four. Take the support cutoffs strictly inside the period cell.

For the term with $|v(X)|^2$ average $e_k(Y)$ first given $X$. The cost of replacing it by its independent mean is at most $C(1+|k|)^2 b_h$ after integration by (5) and (1). For $|v(Y)|^2$ exchange the roles and use $b_{h+d}$. For a cross term take conditional means of $v(X)e_j(X)$ and $\overline{v(Y)}e_k(Y)$ given $W$. Their product minus the product of their unconditional means, after averaging in $W$, is the average of the product of their centered versions. Thus by (2) and Cauchy-Schwarz the integrated absolute difference costs at most
$$
           C (1+|j|)^2(1+|k|)^2\sqrt{b_{h+d} b_h}.
$$
Conjugation handles the other cross term. By (9) the total cost, including the small gap, is at most
$$
                  C\left(r^\alpha+r^{-12} b_h\right),
$$
using $b_{h+d}\le C b_h$. Taking $r=2^{-3-h/48}$ proves (3).

## 6. The angular sum

In the attracting parameter locus take a uniform unit circle variable $z$ and an independent uniform $s$-th root of unity $\eta$. The delayed law has coordinates $\psi_c(z),\psi_c(\eta z^D)$ by the angle doubling law. Along the parameter motion the labels stay fixed. Differentiating the complex logarithm of the gap removes the bare difference in the exterior coordinates. Thus the only powers in the velocity quotient are $z^{-\ell}$, with coefficients
$$
                     -\sum_{j+Dk=\ell} A'_{jk}(c)\eta^{-k}.
$$
One justification is first to use $u=Rz$, $v=\eta(Rz)^D$ with $R>1$. On decreasing $R$ to one, the radial gap at almost every angle has a nonzero limit. The label derivatives converge by normal families in the parameter on a small attracting disk.
For detail, take a countable dense set of parameters on that disk. Radial convergence holds simultaneously almost everywhere there. Normality and uniqueness then give convergence on compact subsets, with derivatives, to the holomorphic motions of the radial values. Equivalently, one can use continuity of landing points for the hyperbolic maps on the disk. For $R>1$ the gap never vanishes and is bounded above in modulus, so the logarithmic derivative on a smaller parameter disk is bounded by $C(1+|\log|\mathrm{gap}||)$ by the harmonic gradient estimate. For the pair above use the fixed-length small-ball argument of §4 at positive heights, with $\max(\log R,g_c)$ the potential of the first marginal. This gives uniform integrability of the squares as $R\downarrow1$ for fixed lengths. It justifies Parseval for the limiting quotient. The same reasoning with independent angles gives the sum of $|A'_{jk}|^2$ for the independent case. Averaging in $\eta$ retains precisely congruence modulo $s$, proving (4) from (3).

In fact (4) gives a cancellation at each exact binary order. At the same lag let $\rho^-$ use $f^h Y=-f^{h+d}X$ with the same uniform sampling. Then
$
             \rho_{d,h+1}=(\rho_{d,h}+\rho^-_{d,h})/2 .
$
Indeed the two independent inverse choices out of the common tail at depth $h+1$ agree with probability $1/2$. Thus (3) holds for the minus law as well. On the angular side subtract the two consecutive plus formulas in (4). With both orders of a pair included,
$
 \int_M\left|
    \sum_{\ell\ge1}
    \sum_{\substack{j+Dk=j'+Dk'=\ell\\
                    k-k'\equiv 2^h\bmod 2^{h+1}}}
               A'_{jk}\overline{A'_{j'k'}}
             \right|dm\le C2^{-\gamma h}.
$
The sum over each $\ell$ is finite and the series is the difference of two convergent energy sums almost everywhere. Thus the integrated absolute values of the grouped cross terms are summable over $h$, uniformly in the lag. This statement does not assert absolute summability over the four angular indices separately.

## 7. What the operation extracts

For every $d\ge1$ and $h\ge0$, the first possible row $\ell=1+D$ has just $(j,k)=(1,1)$. Its integral over $M$ is exactly $a/4$, where $a=m(M)$. Thus this row is unchanged by any of these conditional averages. The sum of the remaining rows is at least the contribution of $(3,1)$ alone. In fact $j+Dk=3+D$ has just that pair unless $D=2$, when there is also $(1,2)$ with $A_{12}=0$ by oddness of the dynamical map. The coefficient $A_{31}=-c/4-c^2/8$ gives an integral at least $85/4096$ already on the main component by [Recoding §6](Recoding.md).

There is nevertheless an isolation that works **before** taking squared absolute values. It is useful to record how it differs from the averaging in (4).

Use the complex gap velocity $L=(v(X)-v(Y))/(X-Y)$ and put $Z=f^h X$, so $W=f^d Z=f^h Y$. For $h\ge2$ there is an [exact conditional formula](check_delayed.py)
$$
              \boxed{\ \mathbb E_\rho[(XY+c)L\mid Z]=1/2.\ }        \tag{10}
$$
Indeed conditional on $Z$ the two lists of $2^h$ preimages over $Z,W$ are sampled independently and uniformly. This argument even allows arbitrary distinct holomorphically moving $Z,W$ with simple preimages and the induced velocities. At fixed $X$ first average over $Y$. The product over these roots of $X-Y$ is $Z-W$, whence $\mathbb E_Y L=2^{-h}(v(Z)-v(W))/(Z-W)$. Also $\mathbb E_Y v(Y)=0$ by the root sum. Since
$$
            (XY+c)L=(X^2+c)L-X(v(X)-v(Y)),
$$
the $X$ average now uses $\mathbb E_X(X^2+c)=0$ and $\mathbb E_X Xv(X)=-1/2$. These are exactly the mean of the $(h-1)$-step inverse list and its derivative, explaining the depth requirement. The possible coincidence $Z=W$ has probability zero by nonatomicity.

On the attracting locus the contribution with $XY$ in (10) also selects the first angular coefficient after unconditional averaging. Indeed the largest power of $z$ in $XY$ is $\eta z^{1+D}$, which meets just the lowest negative power of the quotient in §6. The term with $c$ has zero average. But (10) is an algebraic identity that works in the escaping locus too. Integrating the squared modulus of its right hand side on $M$ would presuppose exactly the area being sought. Thus the fast estimate and the exact coefficient extraction address different operations, and neither evaluates the required integral in the finite class.
