# Ranks on periodic grids and the failure of cyclic averaging

1 January 2027. Informal argument. The satellite contributions to a radial difference sum can be recovered using the rank of each external angle in its doubling orbit. Even the full periodic grid gives a formula with explicit Fourier weights. The average over all dyadic conjugates of the finite algebraic calculation is zero. We prove that, on a sequence of single grids, a fraction tending to one of these same conjugates tend uniformly to the ordinary area. We do not obtain a closed value for the common limit.

## 1. A two-temperature Laplace formula

Write $D\theta=2\theta\bmod 1$, take representatives in $[0,1)$ and put
$$
 G_n=\{\theta:D^n\theta=\theta\},\quad
 E_n=\{\theta:\text{exact period }n\},\quad
 r_n(\theta)=\#\{0\le j<n:D^j\theta<\theta\}.
$$
The rank counts with multiplicity. Use the inverse exterior map $\Psi$ and the [periodic ray formulas](PrefixArea.md#2-radial-inputs-at-the-periodic-rays). Set
$$
 c_\theta=\lim_{L\to\infty}\Psi(e(\theta)\exp(2^{-L})),\quad
 h_\theta=\lim_{L\to\infty} L\left(\Psi(e(\theta)\exp(2^{-L}))-c_\theta\right),
       \qquad e(t)=\exp(2\pi i t).
$$
At a primitive cusp $h_\theta=0$. At a satellite $V$ of period $m=pq$ from a parent $U$ of period $p$ at multiplier $\eta$ of exact order $q>1$, its two angles $\theta^-<\theta^+$ have
$$
        c_{\theta^\sigma}=g_V(1)=g_U(\eta),\qquad
        h_{\theta^\sigma}=-\sigma 2\pi i m g'_V(1)
                   =\sigma\frac{2\pi i p}q\eta g'_U(\eta).          \tag{1}
$$

By [Milnor's characteristic arc and satellite portrait](https://arxiv.org/pdf/math/9905169#page=11) the angles in (1) are on a single doubling orbit, with no angle of that orbit between them. In fact, any distinct group with a point inside the characteristic arc must lie entirely inside by unlinking, and would have a shorter complementary gap. Thus $r_m(\theta^+)-r_m(\theta^-)=1$. If $m\mid n$, we have $r_n/n=r_m/m$ on this orbit. Consequently
$$
    R_n=\frac1{2\pi i n}\sum_{\theta\in G_n}
                           r_n(\theta)\overline{c_\theta}h_\theta
              =\sum_{m\mid n}H_m,\qquad
       H_m=-\sum_{V:p_V=m}\overline{g_V(1)}g'_V(1).                  \tag{2}
$$
Removing the ranks would give zero. The angles on a primitive orbit cause no problem even if the same orbit contains one satellite pair.

Define $\mathcal R(x)=\sum_{n\ge1}R_ne^{-nx}$ for $x>0$. The growth bound in [PrefixArea §5](PrefixArea.md#5-summing-the-whole-grid) gives absolute convergence. With $a=|M|/\pi$,
$$
      \mathcal R(x)-2\mathcal R(2x)=\sum_{m\ge1}\frac{H_m}{e^{mx}+1},
      \qquad
       \boxed{\displaystyle
          a=\lim_{x\downarrow0}\frac{2\mathcal R(x)-4\mathcal R(2x)}
                                               {\log(1/x)}.}        \tag{3}
$$
The first identity follows by summing the geometric series over the multiples of $m$. For the second use the kernel $(1+e^t)^{-1}$ in (14)–(15) of PrefixArea. This is specific to the rank transform defined here.

## 2. Fourier weights without sorting

For $\theta\in G_n$ one has
$$
 \frac{r_n(\theta)}n
   =w_n(\theta)-\frac1n\sum_{j=0}^{n-1}\{2^j\theta\},\qquad
 w_n(\theta)=\theta+\frac1n\sum_{j=1}^{n-1}\{(2^j-1)\theta\}.        \tag{4}
$$
This is the carry in subtracting $\theta$ from $\{2^j\theta\}$, including equality. The discarded term is constant on each orbit, so $w_n$ may replace $r_n/n$ in (2). Put $M=2^n-1$. For $d\ge1$ define $g=\gcd(d,M)$ and
$$
 J_d(k)=\sum_{\theta\in G_n}\{d\theta\}\sin(2\pi k\theta)
   =\begin{cases}
     -\dfrac g2\cot\!\left(\dfrac{\pi l}{M/g}\right)
            & g\mid k,\ M\nmid k,\quad
                    l\equiv(k/g)(d/g)^{-1}\pmod{M/g},\\
       0&\text{otherwise}.
     \end{cases}
$$
To see this, first sum the character on a fiber of multiplication by $d$ on the residue classes. It sums to zero unless $g\mid k$. In the other case this leaves a geometric derivative, the imaginary part of $g/(e(l/(M/g))-1)$ at nonzero frequencies.

Write $b_{-1}=1$ and $\Psi(w)=\sum_{j\ge-1} b_j w^{-j}$. Take $R=1+2^{-L}$, $S=1+2^{-2L}$ and $K=2^{4L}$. Expanding two radial values gives the following formula for each fixed $n$,
$$
 \begin{aligned}
 \pi R_n=\lim_{L\to\infty}L\sum_{-1\le j<k\le K}
      & b_j b_k(S^{-k}R^{-j}-S^{-j}R^{-k})\\
      &{}\cdot\left(J_1(k-j)+\frac1n
                     \sum_{\ell=1}^{n-1}J_{2^\ell-1}(k-j)\right).    \tag{5}
 \end{aligned}
$$

Indeed if $C_R,C_S$ are the Laurent polynomials at $R e(\theta),S e(\theta)$, then $2L(C_R-C_S)\to h_\theta$ by (1) and [the truncation estimate](PrefixArea.md#2-radial-inputs-at-the-periodic-rays). Take the imaginary part of $\overline{C_S}C_R$ to get (5). Every product in this formula is off the diagonal, and terms in the same residue class vanish too. Keeping only matching residues loses the full value.

## 3. One period and nearly all of its dyadic conjugates

For a single angle $\theta$ of exact period $m$, test each proper divisor $p$ of $m$. Put $q=m/p$, and group its orbit into the $p$ sets of times congruent modulo $p$. Require the groups to be pairwise unlinked on the circle and $D$ to preserve cyclic order from each group to the next, including the last to the first. The order condition is empty for pairs. These are integer comparisons. In a genuine satellite portrait the true parent period passes both tests by [the orbit portrait properties](https://arxiv.org/pdf/math/9905169#page=9).

At most one divisor passes. Suppose $p,p'$ both pass and put $l=\operatorname{lcm}(p,p')$. If $l<m$, exchange the two if necessary so $p'$ does not divide $p$. On the group of times $0\bmod p$, doubling $p$ times gives a transitive cyclic rotation. The classes modulo $p'$ within this group are equally spaced subclasses, the orbits of the $l$-fold doubling, each of size $m/l\ge2$. There are at least two, contradicting unlinking. If $l=m$, take the group of times $0\bmod p$ and its image by $D^{p'}$. They are distinct and unlinked. Chords joining corresponding points belong to distinct $p'$-groups, so cannot cross. A noncrossing bijection between two separate strings of points on the circle reverses their linear order. This contradicts cyclic order preservation if $q\ge3$. Interchange the groups if needed, since two distinct divisors cannot both have quotient two.

Put $n=N!$, $K=n^4$, $N\ge2$. On $E_K$ define $\omega(\theta)=K/p$ if there is an accepted $p$ dividing $n$, and zero otherwise. It is constant on orbits. Let $r_K^0=r_K-(K-1)/2$. For $0\le l<K$ set
$$
    B_l=\frac1{2\pi i\varphi(K)}
       \sum_{\theta\in E_K}\omega(\theta)\,
           r_K^0(D^{-l}\theta)\,\overline{c_\theta}h_\theta.         \tag{6}
$$
The inverse here is on the finite orbit. We obtain
$$
 \boxed{\displaystyle
       \sum_{l=0}^{K-1} B_l=0,\qquad
       B_l=B_0\ \ (2n\le l<K),\qquad
       \lim_{N\to\infty}B_0=a .}                                    \tag{7}
$$
The first identity holds already term by term in $\theta$. For the second we prove a rank statement below. For the third use (1), the rank difference of one and $\varphi(K)=p\,\varphi(K/p)$ for $p\mid n$. This gives
$$
 B_0=\sum_{p\mid n}\sum_{U:p_U=p}
          \frac1{\varphi(K/p)}
             \sum_{\operatorname{ord}\eta=K/p}
                      \overline{g_U(\eta)}\,\eta g'_U(\eta).
$$
This is [the single trace quadrature](SingleTrace.md#2-the-common-child-period). Here is a direct check for these powers. Each summand as a function on the circle has a Laurent expansion bounded in coefficient $j$ by $C |g'_U(0)|\rho^{-|j|}$ for some common $\rho>1$, by analytic extension on an annulus using $\overline{g_U(1/\bar z)}$ and [the uniform chart bound](UniformContacts.md).

Averaging a character of index $j$ over primitive roots of order $q$ annihilates it unless $q/\operatorname{rad}(q)$ divides $j$, by inclusion-exclusion on divisibility by the primes of $q$. Here $\operatorname{rad}(q)$ denotes their product and $q/\operatorname{rad}(q)\ge n^2$. Thus all nonconstant terms together cost $O(2^n\rho^{-n^2})$ by the center count. The constant terms are the normalized chart areas by the boundary integral for area. Their sum tends to $a$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean).

### 3.1. The rank after each early shift

For a satellite pair at exact period $m=pq$ we claim
$$
 \begin{aligned}
    r_m(D^j\theta^+)-r_m(D^j\theta^-)&=1 &&(0\le j\le m-2p),\\
    r_m(D^{m-p}\theta^+)-r_m(D^{m-p}\theta^-)&=1-q.                 \tag{8}
 \end{aligned}
$$
Since $m=K$ and $p\le n$ in the nonzero contributions in (6), this proves the second assertion of (7).

For the parent use its wake $(a_0,b_0)$, with $(0,1)$ in the main case. Put $B=2^p$, $P=(B-1)a_0$, $Q=(B-1)b_0$. The [angular series](VelocityPairs.md#3-boundary-samples-at-separated-scales) for an irrational internal turn $x$ equals
$$
    a_0+(Q-P)\sum_{s\ge1}B^{-s}
                  (\lfloor(s+1)x\rfloor-\lfloor sx\rfloor).
$$
Take the two one-sided limits at the reduced turn of denominator $q$. The base-$B$ blocks in each period are $P$ or $Q$, with the same first $q-2$ blocks, and ending $PQ$ in $\theta^-$ and $QP$ in $\theta^+$. This follows since only the floors at multiples of $q$ change. The $q$ complete block rotations stay strictly in $(a_0,b_0)$.

All other rotations lie outside that interval. Indeed a partial shift begins with a suffix of $s$ bits, $1\le s<p$, of $P$ or $Q$, followed by a block rotation $x\in(a_0,b_0)$. If the integer suffix is $u$, the angular value is $(u+x)/2^s$. For a suffix of $P$ its value at $x=a_0$ is $D^{p-s}a_0$, either strictly below $a_0$ or at least $b_0$ by [wake avoidance](TraceMatch.md#1-separation-on-the-scale-of-a-half-window). In the first case it stays below $a_0$, since hitting $a_0$ would give $x=D^s a_0$ in the open wake. In the second it is strictly above $b_0$ in the interior. Use $x=b_0$ for a suffix of $Q$. This argument permits equality at the opposite endpoint for a parent which is itself a satellite.

For $j\le m-2p$ the two angles share their first $j$ binary digits. Thus the forward map on their interval has no wrap and preserves order. For $j$ a multiple of $p$ the endpoints after this shift belong to the group of complete blocks, in which they are circular successors because the shifts preserve cyclic order. They are therefore successive in increasing order, and no other group is between them by the preceding paragraph. For $j$ between two such multiples, apply the shift to the next multiple, still at most $m-2p$. It has no wrap on the interval in question, and the orbit is permuted bijectively. Any intervening angle would give one at the next multiple. Finally the shift by $m-p$ places $Q$ first in the lower word and $P$ first in the upper one. It is the reverse-order pair of circular successors in the complete group, which has size $q$ and occupies consecutive slots. This proves (8).

### 3.2. A finite algebraic version

At each $K$ take the two polynomials $C_R,C_S$ as in §2, with cutoff $2^{4L}$, and put
$$
             A_l=\frac L{\varphi(K)}
                     \sum_{\theta\in E_K}\omega(\theta)\,
                  r_K^0(D^{-l}\theta)
                      \Im(\overline{C_S(\theta)}C_R(\theta)).
$$
This is algebraic. In the cyclotomic field generated by $i$ and $e(1/(2^K-1))$ the substitution fixing $i$ and squaring the latter generator is an automorphism, by the Chinese remainder theorem. Its $l$th power sends $A_0$ to $A_l$ by changing the angular variable. Accordingly
$$
    \sum_{l=0}^{K-1}A_l=0,\qquad
     \sup_{l=0\text{ or }2n\le l<K}\big|A_l-|M|\big|\longrightarrow0
                           \quad(L=2^{4K},\ N\to\infty).            \tag{9}
$$
These are $K$ specified embeddings, counted even if their values agree. The full average is zero at every depth. The omitted $2n-1$ values have a sum asymptotic to $-K|M|$.

Here is the uniform error check. By VelocityPairs (1) and its radial argument the satellite relative error in recovering $h_\theta$ with $2L(C_R-C_S)$ is $O(\sqrt{K^3/L})$ before the exponentially small truncation and radius errors, and $|h_\theta|\lesssim K|g_U'(0)|$. For primitives [PrefixArea §2](PrefixArea.md#2-radial-inputs-at-the-periodic-rays) gives $|C_R-c_\theta|+|C_S-c_\theta|\lesssim |g_V'(0)| K^2/L^2+O(2^{-L})$ uniformly for $L\ge C K^3$.

To check uniformity in that argument take the coordinate of the square root at the primitive cusp normalized by $g_V''(1)/2$, whose modulus is comparable to $|g'_V(0)|$ by [UniformContacts (2)](UniformContacts.md). The inverse exists on a common small coordinate disk by the uniform derivative bound and the divided power series at the double zero. Thus the real-part bound is absolute, using the formula for the square root away from that disk and Koebe quarter at the center. The initial bound at height one is uniform as well, since the fixed exterior circle image has positive distance from $M$. In the rectangle estimate at index $j$ the factor is $Kj$, since the angular log-energy estimate has this factor. The radial step costs $O(K)$, so for discrepancy $E>C K$ one can use $c E/K$ rectangles. This gives $E\lesssim K\sqrt j$. At $j=L/K+O(1)$ the motion to the desired height costs $O(K)$ because the wake width is between $1/(2^K-1)$ and one. Thus $L\ge C K^3$ suffices to bound the imaginary part of the transformed coordinate below by a positive multiple of $L/K$, proving the estimate by inversion. Rounding the height index has no effect on this bound.

The weights have size at most $K^2$ before division by $\varphi(K)$, and the grid size is less than $2^K$. All radii $|g_U'(0)|$ are bounded. Thus the error $|A_l-\pi B_l|$ tends to zero uniformly, by taking real parts in (6). Here $B_l$ is real by reflection, which reverses the centered rank. This proves (9). A sufficiently large fixed power $L=K^C$ works too using [WeakSquare (3)](WeakSquare.md) to sum the radii. For the satellites at period $K$ sum first by parent period $p\mid K$, with at most $K/p$ marks per parent. For the primitives use the same bound at period $K$.

## 4. The rank at each lag

For an angle of exact period $p$ form
$$
     L_x(X)=\sum_{s=1}^{p-1}\mathbf1_{\{D^{p-s}x<x\}}X^s.
$$
For a component $U$ of that period define $K_U=L_{b_0}-L_{a_0}$ on its characteristic angles, with $K_U=0$ in the main case. At every direct satellite $V$ of $U$ one has
$$
                  \boxed{K_V=X^p+(X^p-1)K_U.}                     \tag{10}
$$
To verify it use the complete and partial rotations in §3.1. For $1\le s<p$, the comparison for the index $s$ uses the suffix of the last block, hence the opposite parent endpoint. At $p+s$ it uses the penultimate block, hence the same endpoint. At $jp+s$, $j\ge2$, the blocks agree. Among the shifts by a positive multiple of $p$, the two ranks on the complete group start as consecutive ranks and rotate by the same step of order $q$. For all nonzero shifts except the one sending the upper rank to zero, both ranks either increase or decrease together. The exceptional shift is the backward shift by $p$, since $(Q+\theta^-)/B>\theta^-$ while $(P+\theta^+)/B<\theta^+$. This proves (10).

In particular, on $E_{\ell^h}$ with $\ell$ prime, summing the comparisons at lags having exact $\ell$-adic order $j$ selects just the contributions of parents of period $\ell^j$ in (2). Indeed the lags $s,p+s$ in (10) have the same $\ell$-adic order for $s<p$. For general grids the orbit test in §3 works without such an assumption.

The [finite checks](check_prefix_area.py) verify (4), (8), (10) and the order tests on exact binary orbits. Neither the cyclic cancellation nor the prime-power separation evaluates (3). In (9) averaging over the common values gives $|M|$ in the limit, while including the rare terms gives zero.
