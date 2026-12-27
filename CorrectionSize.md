# The size of the signed corrections by period

Informal arguments, 27 December. Write $p_U$ for the least period, $a_U$ for the center, $g_U$ for the inverse multiplier chart, and $s_U=|g'_U(0)|$. Fix the scale $s=4/3$ in [the signed correction](RadialSum.md#exact-unweighted-sum), and abbreviate $C_U=C_s(U)$. For an open disk $B$ meeting $\partial M$ put
$$
    T_p(b,B)=\sum_{\substack{p_U=p\\a_U\in B}} |C_U|^b,\qquad b>0 .
$$

Here are two results about summing the corrections.

1. There is a threshold at $b=1/2$ for **exponential growth**. In every such disk,
$$
 \begin{array}{ll}
  \displaystyle\liminf_{p\to\infty} \frac{\log T_p(b,B)}p>0,&0<b<1/2,\\[6pt]
  \displaystyle\lim_{p\to\infty} \frac{\log T_p(b,B)}p=0,& b\ge1/2.
 \end{array}                                                        \tag{1}
$$
   For $b>1/2$ the upper bound is polynomial in $p$. Below the threshold even the positive terms from primitive components grow exponentially at every sufficiently large exact period. One may restrict both lower bounds to primitive components entirely inside $B$.
2. Near $b=1$ the question whether the absolute corrections admit a power saving in period is exactly the corresponding question for areas. More precisely, for some $\delta>0$, $1-\delta\le b\le1$ and $0\le\alpha\le\delta$,
$$
             \sum_U p_U^\alpha |C_U|^b
             \asymp\sum_U p_U^\alpha |U|^b .                         \tag{2}
$$
   This comparison holds through every common period cutoff, with constants independent of it.

In particular (1) does not claim convergence of a sum over periods in the zero growth regime. Equation (2) concerns absolute values. It cannot exclude an identity for the signed sum at the endpoint.

## 1. The two positive parts

Write $P_U=P_s(g_U)$ and $I_{U,w}=P_s(B_wg_U)$ for the incoming model term of the direct satellite $Uw$ at a root $w$ of order $q>1$. By the [packing identity](RadialSum.md#exact-unweighted-sum), the formula for the model derivative and the [common sheet estimate](PeriodTrace.md#2-all-the-weak-multipliers-together),
$$
 |U|\le P_U\le \frac{16}{7}|U|,\quad
 P_U=|U|+\sum_w I_{U,w},\quad
 I_{U,w}\le C q^{-4}s_U^2,\qquad
                 |U|\asymp s_U^2.                                 \tag{3}
$$
In particular $\sum_w I_{U,w}/P_U\le9/16$. Because there are at most $q$ roots of order $q$, for small enough $\delta>0$ there is $\theta<1$ such that
$$
 \sup_U \sum_w q^\alpha (I_{U,w}/P_U)^b\le\theta
$$
throughout the rectangle in (2). Indeed the tails are uniformly small by the power bound and on finitely many orders the functions of $I_{U,w}/P_U\in[0,1]$ vary uniformly. Since $p_{Uw}=q p_U$ and the parent is unique, the weighted sum of incoming $b$th powers is at most $\theta$ times the weighted sum for $P_U^b$, even with a period cutoff. Use $P_U\le |C_U|+I$ and $|C_U|\le P_U+I$, with $I=0$ for primitive components, then subadditivity of the $b$th power. This proves (2).

## 2. The upper bounds

Put $A_U=|(f_{a_U}^{p_U-1})'(a_U)|$, and $z_j(c)=f_c^j(0)$. At the center the derivative identity and the [cubic lower bound](Cubic.md) on spatial derivatives through the critical orbit give
$$
 s_U^{-1}=2A_U|z_{p_U}'(a_U)|
   =2A_U^2\left|\sum_{j=0}^{p_U-1}\frac{1}{(f_{a_U}^j)'(a_U)}\right|
   \le 2p_U^4 A_U^2 .
$$
All cycles of shorter period repel. For $1<d<2$ put $v=4-2d\in(0,2)$. Then $s_U^d\le C p_U^{2v}s_U^2 A_U^v$. The [moment estimate (26)](OrbitMinimum.md#9-the-sharp-range-for-exponential-moments) now gives
$$
        \sum_{p_U=p} s_U^d\le C_d p^{L_d}\qquad(d>1) .             \tag{4}
$$
For $d\ge2$ this also follows directly from area. At $d=1$ apply Hölder with any $d'>1$ and the bound $2^{p-1}$ on the number of centers, then take $d'\downarrow1$. This gives a subexponential upper bound.

The sum of the absolute $b$th powers of the corrections at period $p$ is bounded by a constant times
$$
 \sum_{p_U=p} s_U^{2b}+
 \sum_{\substack{q\mid p\\q>1}} q^{1-4b}\sum_{p_U=p/q}s_U^{2b}.
$$
Indeed this bounds both parts of the difference in (3). This proves all upper estimates claimed in (1).

## 3. From inverse branches to primitive components

We give the details needed to get **every** sufficiently large period and to exclude satellite centers. Suppose $c_0\in B\cap\partial M$, and on a fixed disk $U_*$ there are $m\ge1$ holomorphic inverse branches $\tau_i$ of $f_{c_0}^L$ with disjoint compact images of $\overline{U_*}$ in $U_*$. Assume they extend past the closed disk and
$$
                   0<d<|\tau_i'|<\gamma<1
$$
there. These strict properties persist on a parameter disk by simple inversion. For $a=1,\ldots,L$ the intermediate maps $f_c^{L-a}\circ\tau_{i,c}$ omit zero, since the full iterate is univalent. We may take the initial parameter disk compactly in $B$.

**Entry.** The fixed point $\beta(c)$ of $\tau_{1,c}$ is a moving repelling point. Find a parameter $c_1$ arbitrarily close to $c_0$ and $j>0$ with $z_j(c_1)=\beta(c_1)$. If $c_0$ itself works, use it. Otherwise three distinct preimages of $\beta$ under a common iterate are regular at $c_0$ and move holomorphically. If all critical iterates avoided all three on a neighborhood, applying a moving Möbius transformation and Montel's theorem would give normality there. This is impossible at $\partial M$, since a subsequential limit must be infinity on the escaping open part and finite at $c_0$. A hit gives the required relation. It is isolated since $z_{j+L}-z_j$ is a nonzero polynomial. The critical orbit at $c_1$ is strictly preperiodic, so it never hits zero after time zero.

**Exit.** For each residue class modulo $L$, choose a positive length $\ell$ in it and a point $x_\ell\in U_*$ with $f_{c_1}^\ell(x_\ell)=0$. Indeed for the required residue $r$ take an $r$th preimage of zero and use its backward orbit under $f_{c_1}^L$. The backward orbit is infinite since zero is not periodic. It meets every neighborhood of $\beta$ by Montel's theorem applied to three backward images. These exits are regular and have no earlier visit to zero. Continue them as $x_\ell(c)$, shrinking to a common closed parameter disk $B_1$ about $c_1$. Keep the earlier positive entrance marks away from zero and $z_j-\beta$ nonzero on the circle of $B_1$.

**Counting.** Choose $b_0$ so large that $\tau_{1,c}^{b_0}(\overline{U_*})$ lies within half the minimum boundary modulus of $z_j-\beta$ from $\beta(c)$ throughout $B_1$. For every word $i_1,\ldots,i_k$ and chosen exit, Rouché gives a solution of
$$
     z_j(c)=\tau_{1,c}^{b_0}\circ\tau_{i_1,c}\circ\cdots
                      \circ\tau_{i_k,c}(x_\ell(c)).
$$
The first return to zero is exactly at $p=j+(b_0+k)L+\ell$. All earlier positive marks stay uniformly away from zero by the entrance, the finitely many branch pieces, and the exits. Distinct words of the same length and exit give distinct centers by disjoint images and injectivity. Choose the exit to fit $p$ and then $k$ is determined. This gives $m^k$ centers with $k=p/L+O(1)$.

The derivative along the critical value orbit at the center satisfies $A_H\le C d^{-k}$. Also $|z'_p|\le C A_H$, by the derivative sum in §2. Its denominators grow geometrically in the number of completed blocks by the contraction bound, and all partial blocks, entrance and exit cost bounded factors. Thus at the selected centers
$$
                              s_H\ge c_* d^{2k}.                      \tag{5}
$$

**Primitivity.** This needs a separate check. At a center, follow the itinerary backwards from a small disk about zero to the critical value. The fixed inverse exit lands in $U_*$. The long word of inverse branches contracts there. Then the inverse of $f_c^{j-1}$ from a neighborhood of $\beta(c)$ returns near the critical value. This last branch exists after shrinking $B_1$, since $f_{c_1}^{j-1}(c_1)=\beta(c_1)$ with nonzero derivative. Increase $b_0$ if necessary. One obtains holomorphic functions $T(c,x)$ on a common neighborhood of $B_1$ times $|x|\le r_0$ with
$$
     f_c^{p-1}(T(c,x))=x,\qquad
     |\partial_x T(c,x)|\le C\gamma^k,\qquad T(a_H,0)=a_H .
$$
The iterates of $T$ through time $p-2$ stay at distance at least $2r_0$ from zero, for a sufficiently small common $r_0$. This follows from the same finite lists as above, now on small closed neighborhoods, and the univalence of each branch. All choices can be made with a margin beyond $B_1$.

The whole chart $g_H(\overline{\mathbb D})$ stays in that parameter neighborhood for large $k$, because the diameters tend uniformly to zero by (3), disjointness and the common derivative bound. Along $c=g_H(v)$ solve
$$
                         2x=v\,\partial_x T(c,x).
$$
There is a unique small solution, holomorphic past $|v|\le1$, by Rouché on $|x|=r_0$ and the derivative bound. Near $v=0$ it is the cycle point continuing zero. Indeed that periodic point obeys $x^2+c=T(c,x)$ and its multiplier is $2x/\partial_x T(c,x)$. The first identity therefore persists up to $v=1$ by analytic continuation. At $v=1$ none of the intervening iterates can equal $x$ because of the distance bound. There is no period drop, so the component is primitive by [the satellite contact description](RadialSum.md#the-cancellation-law). In particular its correction is $P_H\ge\pi s_H^2$.

## 4. Producing the branches

We use [Shishikura, Corollary 3 and the proof of Theorem B](https://www.math.stonybrook.edu/~bishop/classes/math627.S22/papers/Shishikura2.pdf#page=8). Parameters on the boundary with hyperbolic dimension two are dense there. Parabolic parameters are also dense there.

**For $0<b<1/2$.** Choose $4b<d_1<d_2<2$. Choose $c_0\in B\cap\partial M$ with a compact forward invariant hyperbolic set $X$ in its Julia set of dimension greater than $d_2$. We explain how to arrange $m d^{4b}>1$ in §3.

Write $f=f_{c_0}$. Fix $h$ with $|(f^h)'|>4$ on $X$. By compactness, the inverse through any $y\in X$ is defined on $B(f^h(y),2\rho)$ with derivative norm below $1/2$, for some $\rho>0$. By composition, the inverse through $y$ for $f^{lh}$ exists on the radius-$2\rho$ disk at $f^{lh}(y)$ with uniform distortion on the radius-$\rho$ disk for every $l$.

Choose $x_*\in X$ outside the postcritical orbit with $\dim_H(X\cap V)>d_2$ in every neighborhood $V$ of $x_*$. This is possible by deleting the countable postcritical orbit and the union of a countable basis of open sets with intersection dimension at most $d_2$. The backward orbit of $x_*$ is dense on the Julia set by Montel's theorem, and its points are regular. Take finitely many inverse branches of iterates defined near $x_*$ such that for each $y\in X$ one branch lands in $B(y,\rho)$. Use a sufficiently fine finite net of backward images and shrink the common disk $U_*$ about $x_*$ so the entire closed image of the chosen branch fits there. Their derivative norms are bounded above and below by positive constants.

For $x\in X$ in the half disk of $U_*$, stop at the first $l$ with $|(f^{lh})'(x)|\ge1/t$, $t>0$ small. The overshoot factor is bounded. Select a branch from the finite list landing near $f^{lh}(x)$ and compose with the inverse through $x$. On $\overline{U_*}$ the resulting inverse derivative has norm between $c t$ and $C t$, and the image lies in $B(x,Ct)$. The total lengths take only $O(\log(1/t))$ different integer values. Choose a $3Ct$ separated set of such $x$ of size at least $t^{-d_1}$, possible for all sufficiently small $t$ by the dimension bound. Keep the most frequent length. We obtain
$$
       m\ge c' t^{-d_1}/\log(1/t),\qquad d=c t/2.
$$
All the closed images are disjoint and contained in $U_*$. For small $t$ this gives $m d^{4b}>1$. By (5) the contribution to $T_p$ is at least a positive constant times $(m d^{4b})^k$, proving the first line of (1).

**For $b\ge1/2$.** There are repelling periodic orbits at parameters $c_0\in B\cap\partial M$ with return derivative arbitrarily close to one in modulus. To see this take a parabolic parameter in the disk and an iterate $L$ for which the parabolic point has multiplier one. Apply the entry argument to a repelling orbit to get nearby strictly preperiodic critical orbits landing on repellers. A repelling orbit exists already among the fixed points, whose multipliers sum to two, except at $c=1/4$ where the two-cycle has multiplier five. Such parameters belong to the boundary. Indeed a critical orbit landing on a repeller cannot be normal in any parameter disk there. If it were normal, sufficiently near parameters would have all iterates at the landing phase close to the moving repeller by equicontinuity. Local expansion would force the landing identity throughout a disk, which is impossible. At each such parameter all finite periodic orbits repel. Indeed the finite postcritical set $P$ has at least two points and contains the landing orbit. On $Y=\mathbb C\setminus P$ the unbranched covering $f_c:f_c^{-1}(Y)\to Y$ is a local hyperbolic isometry, and the inclusion of its domain in $Y$ strictly contracts the hyperbolic metric because $|f_c^{-1}(P)|=2|P|-1>|P|$. This handles all cycles outside $P$, and the only cycle inside it is repelling by construction. Some fixed points of $f_c^L$ converge to the original parabolic point by continuity of polynomial roots. This proves the assertion.

A small disk about such a repelling point gives a single inverse branch for $f_{c_0}^L$ with lower derivative bound $d$ arbitrarily close to one. Apply §3 with $m=1$. The lower exponential rate is at least $4b\log(d)/L$. Letting $d$ increase to one proves the remaining lower bound.

## 5. Exact cost of the rational approximation

Let $Q_N$ be the rational function in [the period trace estimate](PeriodTrace.md#5-a-rational-approximation-directly-in-the-parameter-plane). Fix a disk $B_0$ containing $M$, take $u=N^{-4}$ and let
$$
 E_N=\|Q_N-\log(2)\mathbf1_M\|_{L^1(B_0)}.
$$
There is a matching lower bound. In fact as $N\to\infty$,
$$
 \boxed{\displaystyle E_N\asymp
             \sum_U |U|\min(1,p_U\log(N)/N).}                         \tag{6}
$$

Only the lower bound needs proof. In a chart of period $p$ restrict to $|v|>N^{-p/N}$. For every multiple $pq$ with $N<pq\le2N$ one has $|v^q|>N^{-2}$. The attracting sum on this shell is therefore $O(N^{-2})$ by the harmonic bound. The repelling contribution on the whole disk is $O_{B_0}(N^{-2})$ in $L^1$. The shell has image area at least $(1-N^{-2p/N})|U|$, by the Taylor squares of $g_U$. Thus
$$
 E_N\ge(\log 2-O(N^{-2}))\sum_U(1-N^{-2p_U/N})|U|-O_{B_0}(N^{-2}).
$$
The weight in the sum is comparable to the one in (6), and the period-one term absorbs the absolute error for large $N$.

Combining (2) with (6) shows the following are equivalent.

* There exists $\eta>0$ with $E_N=O(N^{-\eta})$.
* There exists $\alpha>0$ with $\sum_U p_U^\alpha |U|<\infty$.
* There exists $\alpha>0$ with $\sum_U p_U^\alpha |C_U|<\infty$.

In one direction take $\min(1,x)\le x^\alpha$ for $0<\alpha<1$. In the other direction (6) bounds the area tail above period $N$ by $O(N^{-\eta})$, giving every smaller positive moment by dyadic summation. One can shrink the exponent to apply (2). Thus the rational test has the same power rate problem as [the closest return criterion](MinimumTime.md). This comparison does not assume such a rate.

The entire size argument leaves open the value of $\sum_{p_U\ge3}C_U$. In particular, the absence of exponential growth for absolute corrections does not supply a relation between their signed sum and an independently known constant.

## 6. A strict bound from repeated satellite steps

The next result separates exponential growth at one period from convergence over **all** periods. For $b>0$ define
$$
   h(b)=\sup\{\alpha\in\mathbb R:\sum_U p_U^\alpha |U|^b<\infty\},
   \quad h_C(b)=\sup\{\alpha\in\mathbb R:\sum_U p_U^\alpha |C_U|^b<\infty\},
$$
allowing $-\infty$. Using (3) alone together with the derivative matching law gives
$$
                  h(b)<4b-2,\qquad h_C(b)\ge h(b).                 \tag{8}
$$
In particular, for some $b>1/2$ there is polynomial growth in the cumulative sum of area powers through period $N$. Here and below polynomial growth from below means a bound $c N^\xi$ with $\xi>0$.

To prove this, $g'_U/s_U$ is uniformly bounded and equicontinuous on the unit circle by the common extension estimate. The circular mean of its modulus is at least one. Hence an arc of fixed positive length has modulus at least $1/2$. Uniformly on such arcs the number of primitive roots of order $q$ is at least $c\varphi(q)$ for all large $q$. Indeed inclusion and exclusion gives the arc fraction times $\varphi(q)$ with error $O(2^{\omega(q)})$, where $\omega$ counts distinct prime divisors. The ratio $2^{\omega(q)}/\varphi(q)$ tends to zero by the prime factorization formula. The [contact law](RadialSum.md#the-cancellation-law) and the upper derivative bound at the child now give
$$
                       s_{Uw}\ge c_0 s_U/q^2
$$
for at least $c\varphi(q)$ children of each sufficiently large order at every parent. At $\alpha=4b-2$ the sum of the resulting lower bounds for the child-to-parent ratios of $p_U^\alpha s_U^{2b}$ contains a positive constant times $\sum \varphi(q)/q^2$, which diverges. For instance the prime terms alone diverge. Use a finite set of orders making the lower bound greater than two. It stays greater than some $L>1$ after decreasing $\alpha$ a little. If $Q$ is the largest chosen order, $k$ successive steps starting at the main component give total weight at least $L^k$ through period $Q^k$, since the parent is unique. This proves the strict bound. At $(b,\alpha)=(1/2,0)$ the same finite choice still works after increasing $b$ a little, proving the cumulative assertion by (3).

For $\alpha<h(b)$ the incoming $b$th powers with weights $p^\alpha$ are bounded in sum by a constant times
$$
          \left(\sum_U p_U^\alpha s_U^{2b}\right)
                        \sum_{q\ge2} q^{1+\alpha-4b}<\infty.
$$
Together with (3) this proves the second part of (8).

**Conditional transfer to signed corrections.** Suppose we use the [primitive insertion estimate (7)](FinalLetter.md) with its stated additional geometric hypotheses. It gives an injection $J$ from satellite-ending components to primitive ones such that $p_{J(U)}/p_U$ and $|U|/|J(U)|$ are at most fixed powers of $1+\log p_U$ times a constant, and $p_{J(U)}\ge p_U$. Since $C_V\ge |V|$ for primitive $V$, for every $\epsilon>0$
$$
     \sum_U p_U^{\alpha-\epsilon}|U|^b
                 \le C_{\epsilon,\alpha,b}\sum_V p_V^\alpha |C_V|^b .
$$
Apply the bound directly to primitive terms and charge the others to their distinct images. Consequently $h_C(b)=h(b)$ under these extra hypotheses. For the polynomial lower bound on $\sum_{p_U\le N}|C_U|^b$ at some $b>1/2$, only a fixed finite alphabet is needed. In fact one can append a single primitive letter to every word of the finite construction, assuming [the bounded-alphabet size comparisons (7)](PrimitiveAtlas.md). They make the area of the extended component comparable to that of the original one with a fixed multiplier in period. No use of these additional hypotheses was made in (1)–(8).
