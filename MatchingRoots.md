# Matching the full lists and joining the boundary roots

Informal proof for review, 27 December 2026. Use $P_m(c)=f_c^m(c)$, $f_c(z)=z^2+c$, $D=2^m$, $J(X)=\sum_{x\in X}|x|^2$, and identify monic polynomials with their root lists. Write
$$
         C(X,Y)=\min_{\sigma}\sum_i |x_i-y_{\sigma(i)}|^2 .
$$
There is **no division by the number of roots**. Write $dm=dA/\pi$, $a=m(M)$. In this note an error tending to zero in mean means that the Cesàro mean of its **absolute value** tends to zero.

### Results

* Compare the centers $P_m$ to the exterior list $Y_m=P_m-64$. For each attracting component $H$ let $b_H$ be its center, $p_H$ its period and $d_H=\operatorname{dist}(b_H,\partial H)$. Then
$$
               C(P_m,Y_m)=\sum_{p_H\mid m+1} d_H^2+o(1)
                               \quad\text{in mean}.                  \tag{1}
$$
The right hand sequence determines all $\sum_{p_H=p}d_H^2$ by progression means or Fourier inversion over the divisors. This is the sum of the inscribed disk areas at the centers in units of $\pi$, not the areas of the full components.

* For $m\ge2$ let
$$
                  X_m=(c+2)(P_m+P_{m-1})/c.
$$
It has simple strictly preperiodic roots. We have $C(X_m,Y_m)\to0$ in mean. Order $Y_m$ by a positive turn in the target, and list the roots $x_i$ of $X_m$ according to **any** minimizing matching in that order. With cyclic subscripts,
$$
       \sum_i |x_{i+1}-x_i|^2\longrightarrow0,\qquad
       \frac1{2\pi}\sum_i\Im(\overline{x_i}x_{i+1})\longrightarrow a
                                  \quad\text{in mean}.              \tag{2}
$$
The area on the left is signed. Simplicity of the polygon is not required.

* The actual [unit pairs](UnitPair.md) $A,B$ admit $C(A,B)\to0$ with $J(A)-J(B)\to 2a\log 2$. However all three [squarefree arithmetic tests](SquarefreePairs.md) **together with** $C(A,B)\to0$ still allow $|J(A)-J(B)|\to\infty$. In particular every individual difference in an optimal matching can be tiny, and even the sum of their squares can be tiny, without fixing the area statistic. The construction below uses [nonperiodicity](BasinFrequencies.md).

These statements do not give a finite expression for $a$.

## 1. A test function for matching

All lists below lie in a fixed disk. There is a real $g$ with $2$-Lipschitz gradient before cutoff, such that for an optimal matching with the paired entries given the same index,
$$
 \nabla g((x_i+y_i)/2)=x_i-y_i,\qquad
       \tfrac12 C(X,Y)\le\sum_i(g(x_i)-g(y_i))
             =\frac1{2\pi}\int \log|X/Y|\,\Delta g\,dA.               \tag{3}
$$
For the last equality cut $g$ off outside a larger fixed disk. The functions can all be taken in a fixed bounded set of $C^{1,1}$ after cutoff.

Here is a proof in real coordinates. The pairing maximizes $\sum x_i\cdot y_i$. There is a finite convex function $\phi$ with $y_i\in\partial\phi(x_i)$. Indeed take a maximum of the planes $a_i+y_i\cdot(x-x_i)$, choosing $a_j\ge a_i+y_i\cdot(x_j-x_i)$. The difference inequalities are feasible by maximum path weights since no cycle has positive weight by optimality. Let $h=\phi+|x|^2/2$. For each $u$ the maximizer $p(u)$ of $u\cdot x-h(x)$ is unique and
$$
   (p(u)-p(v))\cdot(u-v)\ge|p(u)-p(v)|^2
$$
by monotonicity of convex subgradients. In particular $p$ is continuous, the convex conjugate $h^*$ has derivative $p$ by evaluation at the two maximizers, and $2p-\mathrm{id}$ is nonexpanding. Take $g(z)=h^*(2z)-|z|^2$ up to an additive constant. Then $\nabla g(z)=2p(2z)-2z$, giving the asserted gradient since $p(x_i+y_i)=x_i$. Integrating on the segment loses at most $2\int_{-1/2}^{1/2}|s|\,ds=1/2$ of the squared distance. Normalize at zero and use a fixed smooth cutoff. The identity follows by the logarithmic fundamental solution and smoothing, since the Laplacians are bounded.

Suppose one list has degree-normalized root measures tending to harmonic probability of $M$ and the costs stay bounded while degrees grow. Then along any $C^1$ convergent subsequence of the tests in (3) the limit $g$ satisfies
$$
          \nabla g=0,\qquad g=\text{constant}\quad\text{on }\partial M. \tag{4}
$$
In fact each neighborhood of a boundary point contains unboundedly many roots by full support, while only boundedly many pairs have length greater than any prescribed tolerance. Apply the midpoint identity. For constancy, the boundary is connected, for instance as the intersection of the nested closed exterior collars including the boundary. It has zero area by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). On boundary points the value difference is at most a constant times squared distance by the gradient statement. A square cover of arbitrarily small total area now shows the connected set of values has length zero. The cutoff is always taken to be one near $M$.

We use that the interior of $M$ consists exactly of the attracting components. Indeed a connected component of $\operatorname{int}M$ has a normal family of iterates. It meets some attracting component $H$ by exceptional nullity. For $p=p_H$ the subsequence of times $kp$ of the critical orbit has a unique limit throughout that interior component by uniqueness on $H$. The limit is a point fixed by $f_c^p$, whose multiplier has modulus at most one there. An open set of repelling limits would force eventual landing on the cycle at every such parameter, impossible since finite critical orbits occur on a countable set. Apply the maximum principle to get strict attraction. Hence the whole component is $H$ and $\partial H\subset\partial M$.

In particular for a limit test in (4),
$$
                       \int_M \Delta g\,dA=0.                        \tag{5}
$$
For instance the restriction of $\nabla g$ to $M$, extended by zero, is Lipschitz by (4). Its divergence integrates to zero and agrees almost everywhere with $\mathbf1_M\Delta g$ by boundary nullity.

## 2. The logarithms for the three lists

Write $G$ for the parameter Green function, $h_Z=\log|Z|-D G$ for a monic list of degree $D$. Work on a fixed disk large enough for the tests. We need the following facts for $Z=P_m,X_m,Y_m$.

1. The averages of $|h_Z|$ through time $N$ are bounded in $L^2$, independently of $N$.
2. On compact subsets of each $H$, all three sequences are precompact in $L^1$. Any subsequential limit for $X_m,Y_m$ is harmonic. For $P_m$ subtract $\mathbf1_{p_H\mid m+1}\log|\lambda_H|$ on $H$ to obtain harmonic limits.
3. On the exterior the limits on compact subsets are zero for $P_m,Y_m$ and $\log|(c+2)/c|$ for $X_m$.

For $P_m$ use the bounded positive part of $h_{P_m}$ and [the centered product estimate](CollisionRoots.md#6-uniform-integrability). For the sum in $X_m$ use the same bound on the positive part before division by $c$, and
$$
        \prod_{m=1}^N(P_m+P_{m-1})=(P_{N+1}-P_N)/(P_1-P_0).
$$
The centered collision estimate there at gap one gives the $L^2$ bound after division by $N$. The extra fixed logarithms are square integrable. By [the arithmetic of the unit pairs](UnitPair.md#1-arithmetic-in-any-characteristic) the sum divided by $c$ has only simple strictly preperiodic zeros. Such parameters are on the boundary, as follows also from exceptional nullity and the interior description above. The extra $-2$ is distinct for $m\ge2$.

For $Y_m$ the positive part is uniformly bounded too. The negative part is bounded apart from $\log^-|P_m-64|$, since $\log^+|P_m|-D G$ is bounded. The inverse branches of $P_m$ on the disk of radius two about 64 have disjoint images since [all critical values have modulus at most two](UnitLogs.md#1-geometry-of-the-two-root-lists). These images are in a fixed bounded disk. Koebe on the inner unit disk and change of variables give the uniform squared integral of the last negative logarithm, since the sum of squared inverse derivatives at 64 is bounded by the sum of the image areas divided by $\pi$.

On $H$ take phases modulo $p_H$. The critical orbit converges locally uniformly to the marked cycle. Consecutive limiting marks cannot sum to zero unless both equal zero, hence only at the period-one center. There $P_m/c$ and the limiting marked point divided by $c$ have removable value one. In the critical phase of $P_m$ the limiting mark has a simple zero at the center by the multiplier product, since the other marks are nonzero. This proves the compact assertions by dividing out the simple zeros. The exterior assertion follows by escape.

## 3. Passing from the logarithms to the cost

The normalized root measures of $Y_m$ tend to harmonic probability by applying the distributional Laplacian to $D^{-1}\log|Y_m|\to G$. For clarity we give the averaging argument. For $Z=X_m$ use $C(Z,Y_m)$ directly. For $Z=P_m$ first move each center of period at most a fixed $q$ present in the list to a chosen nearest boundary point $b_H^*$. Call the modified list $Z^q$ and use tests for $C(Z^q,Y_m)$. This move adds just the evaluations $g_m(b_H^*)-g_m(b_H)$ in (3) for the indicated centers, where $g_m$ denotes the test.

The mean costs are bounded by (3) and §2 for fixed $q$. Thus $g_m$ approaches the class (4) in $C^1$ in density. Indeed if the distance exceeds a fixed tolerance along a sequence of indices, the costs there must tend to infinity by compactness and the proof of (4). The class consists here of limits within the common $C^{1,1}$ bounds.

The following cutoff avoids passing a varying Laplacian through a limit of critical orbits. Fix a small $\delta>0$, and take a smooth $0\le\chi\le1$ equal to one within distance $\delta$ of $\partial M$ and zero beyond $2\delta$, with derivative bounds $C_j\delta^{-j}$ up to order two. One may mollify a neighborhood indicator. Except on a set of indices of density zero we have
$$
       \sup_{\partial M}|\nabla g_m|\le\delta,\qquad
       \sup_{\partial M}|g_m-c_m|\le\delta^2
$$
for a constant $c_m$. For these good indices the near test $\chi(g_m-c_m)$ has bounded Laplacian independently of $\delta$, by Taylor at nearest boundary points. In evaluating differences the constant cancels. The near test contributes, in absolute mean, at most
$$
               C_q\, |\{z:\operatorname{dist}(z,\partial M)<2\delta\}|^{1/2}
$$
by §2 and Cauchy–Schwarz, including the finitely many logarithmic corrections from the moves. For $X_m$ use an absolute constant. The displayed bound tends to zero by boundary nullity.

The far test $(1-\chi)(g_m-c_m)$ can be evaluated on the lists directly. Every $Y_m$ point has $G=O(1/D)$ and is outside $M$, so all are eventually within the $\delta$ neighborhood. Every $X_m$ point and every replacement point is on the boundary. This leaves only centers with $p_H>q$ and $d_H>\delta$ in the case of $P_m$. Each contributes at most
$$
                   \delta^2+\delta d_H+d_H^2\le3d_H^2 .
$$

For the density-zero indices use (3) with the original test, whose Laplacian is always bounded. The part in the same $2\delta$ neighborhood obeys the very same small-area bound. Outside the neighborhood the logarithms have uniformly bounded $L^1$ norm for fixed $\delta,q$ by the compact assertions of §2, since a compact subset of $\operatorname{int} M$ meets only finitely many components. Hence that part contributes zero in the mean.

This proves $C(X_m,Y_m)\to0$ in mean. For the modified centers it gives
$$
      \limsup_{N\to\infty}\frac1N\sum_{m=1}^N C(Z^q,Y_m)
                   \le 6\sum_{p_H>q}d_H^2 .
$$
Here $\sum d_H^2\le a$ by disjoint disks. The direct cost of moving the short periods is $\sum_{p_H\le q,\ p_H\mid m+1} d_H^2$. Apply the triangle inequality for $\sqrt C$ and Cauchy–Schwarz, then let $q\to\infty$. Conversely each center must move at least its own distance $d_H$ because the exterior list misses $M$. This proves (1).

For the recovery of the exact period contributions $s_p=\sum_{p_H=p}d_H^2$, the mean of $C(P_m,Y_m)\exp(2\pi i(m+1)/l)$ is $\sum_{l\mid p}s_p/p$. Ordinary Möbius inversion over multiples is justified since the number of divisors of $p$ is at most $p$.

## 4. The polygon

The parameter map $\Psi$ is normalized at infinity with leading coefficient one. The points $y_j$ of $Y_m$ can be labeled by $0\le j<D$ so that the exterior coordinates lie in the disks of radius $1/(2D)$ around
$$
                w_j=\exp((\log64+2\pi i j)/D).
$$
This follows from $|P_m(\Psi(w))-w^D|\le3$ and Rouché as in [the grid comparison](RotatedRoot.md#2-a-uniform-comparison), for large $D$. The same disks rotate with a turn of the target and give the cyclic order in the statement.

On any interval of angles $[2\pi j/D,2\pi(j+1)/D]$ at radius $64^{1/D}$ the squared length of its $\Psi$-image, as well as $|y_j-\Psi(w_j)|^2$, is bounded by a constant times the integral of $|\Psi'|^2$ over a neighborhood of that arc of radius $2/D$. Indeed bound derivatives along the paths by the disk submean inequality. These neighborhoods have bounded overlap and lie in a shrinking exterior collar. Thus the sums of the squared lengths and of the squared displacements tend to zero.

Joining $\Psi(w_j)$ by chords changes the oriented area of the smooth curve by at most a constant times the sum of the squared lengths, using translation of each arc to start at zero. The areas of the smooth enclosures tend to $|M|$. For any polygon with vertices $z_i$ and displacements $v_i$, the signed area change in absolute value is bounded by
$$
   \left(\sum |v_i|^2\right)^{1/2}
   \left(\sum |z_{i+1}-z_i|^2\right)^{1/2}+\tfrac12\sum |v_i|^2,
$$
by expansion and cyclic summation. Apply this first to $Y_m$ and then to the optimal displacement to $X_m$. This proves (2) by §3 and Cauchy–Schwarz. Deleting the single added vertex $-2$ has negligible effect in mean too, by the bound for the squared edges.

## 5. Adding the matching test to the arithmetic tests

Write
$$
       A_*=\frac{P_{m+k}+P_m}{P_{g-1}},\qquad
       B_*=\frac{P_{m+k}}{P_{g-1}},\qquad g=\gcd(m+1,k).
$$
Take $k\to\infty$ eventually divisible by each integer. By [UnitPair](UnitPair.md) we can take $k/2<m<k$ such that $\log|A_*/B_*|\to(\log 2)\mathbf1_M$ in $L^1$ on the whole cutoff disk. Its proof gives the mean of the $L^1$ errors tending to zero, so we may minimize that error in the stated interval. The normalized roots of $B_*$ tend to harmonic probability. Indeed the degree loss is negligible and the centered logarithms of $P_i$ have $L^1$ norm $O(i+1)$ by the product bound and the upper bounds on each summand. The costs are bounded by (3). Since $\int_M\Delta g\,dA=0$ for each limiting test in (4), (3) proves $C(A_*,B_*)\to0$. The disk integral gives the asserted limit of the difference in $J$.

Now take a growing integer $b$. By [BasinFrequencies](BasinFrequencies.md) and [the block construction](SquarefreePairs.md#2-a-block-with-a-prescribed-discrepancy), fix an extra pair $X,Y$ for this $b$ with $|J(X)-J(Y)|>b$. Retain that note's notation $F,r,l,t$. The degrees of $X,Y$ agree. Their values at zero are one, $X/Y$ takes value one on the prescribed finite orbits and $X/Y=1+O(c^{-b})$ at infinity. The roots of $X$ are strictly preperiodic and those of $Y$ are centers of period greater than $F>b$.

**Choose the ordinary pair last.** Set $k=F!\,r^2\,2^u$ with $u$ arbitrarily large. No period of a root of $Y$ in any characteristic divides $k$. In fact each such period divides $i+j+1+lp$ in [equation (5)](SquarefreePairs.md#3-matching-the-degrees-with-simple-roots) there but does not divide $i+j+1$, by strong divisibility. It is prime to $r$ since $r>i+j+1$ and $r\mid l$. For every prime at most $F$, the valuation of $i+j+1+lp$ is the same as that of $i+j+1$, because $l$ is divisible by $F!$ and $F=2t(i+t+1)$. For explicitness $i+j+1\le i+t+1\le F/2$, so even a prime power dividing that number gains a further factor of the prime in $F!$ by also counting twice that number, or by counting another multiple of the prime. Hence some prime factor of the period is greater than $F$ and different from $r$.

It follows that no root of $Y$ is a root of $A_*$ even after reduction, since a collision at a center requires its period to divide $k$. Conversely, the gaps in the sums defining $X$ all divide $k$ since they divide $t$ or $r^2$. No center root of $B_*$ has period dividing $k$ in any characteristic, since the entire common factor was removed. It follows that $A=A_*X$, $B=B_*Y$ have unit resultant. For large $u$ the numerator lists are disjoint by preperiod. To make the two denominator lists disjoint too we impose one further restriction on $m$.

**Room for the ordinary pair.** We may arrange in choosing the extra pair that the set $\mathcal Q$ of primes greater than $F$ dividing any of the top periods $i+j+1+lp$ satisfies $\sum_{q\in\mathcal Q}1/q<1/4$. Here are details, since the number of factors can grow.

After fixing $b,s,t$ there are a fixed number of bit indices $(p,j)$ in [equation (5)](SquarefreePairs.md#3-matching-the-degrees-with-simple-roots). Increase $i$ and thus $F$ as much as necessary. In [equation (6)](SquarefreePairs.md#3-matching-the-degrees-with-simple-roots) choose $r$ so large that the number of bits of $M_0G$ is below $r^2/4$. Instead of requiring $r^2\mid T$, allow all $T$ with $r^2\nmid T+j+1$ for each set bit $j$ of $M_0G$. This is the only purpose of the restriction on $T$ there, to prevent an extra center. More than three quarters of the residue classes remain. The root discrepancy still grows in absolute value along these $T$ by precisely the same fixed-period limit.

Average over $1\le T\le L$ initially without restrictions. Each top period has the form $v+w\,2^T$ with $0<v<F$ and $w$ fixed. A prime $q>F$ divides this for at most one class modulo $\operatorname{ord}_q(2)$, and the order is at least $\log_2 q$. The average sum of the relevant prime reciprocals for this factor is at most
$$
       \sum_{q>F\ \mathrm{prime}} \frac1{q\log_2 q}
          +\frac1L\sum_{q\le v+w\,2^L\ \mathrm{prime}}\frac1q .
$$
The first tends to zero with $F$ and the second with $L$. For example the primes between $n$ and $2n$ divide $\binom{2n}{n}\le4^n$ apart from the lower endpoint, giving $O(2^j/j)$ primes in each dyadic interval starting at $2^j$. Summing over the fixed list, take the limsup of the average below $1/16$. Hence arbitrarily large admissible $T$ give the claimed bound. Fix such an extra pair once $b$ is chosen.

Require now that $m+k+1$ miss every prime in $\mathcal Q$. As $u\to\infty$ at least half of the indices $k/2<m<k$ remain by a union bound. This guarantees disjoint denominators. We can still minimize the ordinary $L^1$ error over the remaining indices. Along the diagonal $b\to\infty$ it tends to zero by [UnitPair](UnitPair.md), since $k$ is eventually divisible by every fixed integer.

**Cost of the combined lists.** For fixed $b,X,Y$ and sufficiently large $u$, every test from (3) for the combined matching has oscillation on $\partial M$ and supremum of the gradient there smaller than
$$
                       \eta_b=1/(b(1+\deg Y)).
$$
Indeed the normalized roots of the ordinary denominator tend to harmonic probability for all these choices of $m$. The combined costs stay bounded for fixed $b$ when the ordinary $L^1$ error is at most one, by (3) for the ordinary logarithm and the bounded number of extra evaluations. Thus (4) proves the assertion by compactness. The size requirement on $u$ can be imposed before selecting $m$, using this conditional statement. For large $b$ the minimizing errors are at most one as just proved.

All extra numerator roots are on $\partial M$. For each extra denominator root $b_H$ evaluate the test first at a nearest boundary point, at cost at most $\eta_b d_H+d_H^2$ by Taylor's inequality. Hence the total absolute effect of the extra evaluations is bounded by
$$
                  5\eta_b\deg Y + \sum_{p_H>F}d_H^2 \longrightarrow0.
$$
There are no repeated centers. The contribution of the ordinary logarithm to (3) also tends to zero by (4), (5) and $L^1$ convergence. Consequently $C(A,B)\to0$ although $|J(A)-J(B)|\to\infty$. The prescribed values at zero, eventual values at each finite critical orbit and agreement at infinity are preserved by multiplication, as required.

Thus the signed area in (2) is stable under an error in this matching metric when the reference edges have vanishing squared sum. The difference of unnormalized squared norms need not have that stability.
