# A periodic multiplier law through the boundary

31 December 2026. Informal. This strengthens [CriticalOrder §1](CriticalOrder.md#1-the-multiplier-law) and controls the central part of the spectrum in a shrinking exterior collar as well. That control is used to [fix a single target](FixedPhase.md). Neither result requires a boundary area theorem.

Write $f(z)=z^2+c$, $X_j=f^j(0)$, $D=2^n$, $g(z)=G_c(z)$ for the dynamical Green function, $\gamma=g(0)=G_M(c)/2$, $\mu$ for the balanced probability measure of $f$. Fix a bounded parameter disk $B$. All unspecified constants below can depend on $B$. Sample $y$ uniformly among **all** $D$ roots of $f^n(y)=y$ with multiplicities and write
$$
           w_y=\frac{(f^n)'(y)}{D}=\prod_{j<n} f^j(y),\qquad
                     \log 0=-\infty .
$$
There is a continuous $\sigma(c)\ge0$ with
$$
          \frac{\log|w_y|-n\gamma}{\sqrt n}
                  \ \xrightarrow{\rm law}\ \sigma(c)Z,
                       \qquad Z\sim N(0,1),                          \tag{1}
$$
for every $c$, allowing variance zero. The value of $\sigma^2$ on $M$ is precisely the function $v$ of [VarianceIntegral](VarianceIntegral.md#1-identifying-the-zeros). On $M$ it vanishes only at $0,-2$. For any fixed $A>0$ and some $\epsilon>0$,
$$
 \boxed{\displaystyle
 \int_B \Pr\big\{\big|\log|w_y|-s\sqrt n\big|\le A\log^2 n\big\}
                     \,dm(c)=O_A(n^{-\epsilon}),\quad |s|\le A,}     \tag{2}
$$
where $dm=dA/\pi$. At each fixed $c\ne 0,-2$ the probability is also $O_{A,c}(n^{-\epsilon})$. We give direct proofs by inverse images and a martingale estimate.

## 1. Estimates uniform over the parameter disk

Let $\mu_h=(2\pi)^{-1}\Delta (g-h)_+$ for $0\le h\le1$, so $\mu_0=\mu$. The supports lie in a fixed disk, and
$$
              \mu_h(B(z,r))\le C r^\delta\quad(0<r<1)               \tag{3}
$$
for some $\delta>0$. Indeed $g$ is uniformly Hölder on bounded disks. For two points at distance $r$, compare iterates while $L^k r<1$ and both orbits stay below a fixed large escape radius, taking $L>2$ larger than the Lipschitz constant up to that radius. If the separation bound reaches one first, use boundedness of $g$ on the terminal disk and divide by $2^k$. If either orbit reaches the escape radius first, both points are far out, so the Lipschitz estimate for $g$ there gives $O(2^{-k}L^k r)$. The exterior estimate follows from harmonicity and boundedness of $g(z)-\log|z|$ near infinity uniformly over $B$. This gives exponent $\delta=\log 2/\log L$ and (3) follows by Jensen on $(g-h)_+$. In particular every fixed finite power of a logarithmic singularity has bounded integral for poles in a fixed disk.

Use the uniform inverse-image operator $L_f H(z)=\tfrac12\sum_{f(w)=z}H(w)$ counting multiplicities. For compactly supported Lipschitz functions,
$$
  \|L_f^j H-\mu(H)\|_{L^2(\mu)}
                      \le C 2^{-j/2}\|\nabla H\|_{L^2(dA)}.         \tag{4}
$$
Indeed summing the two inverse gradients, applying Cauchy and changing variables gives $\int|\nabla L_f H|^2\le\tfrac12\int|\nabla H|^2$. Isolated critical values are removable for bounded continuous representatives with this energy bound, by logarithmic cutoffs. For the trace on the support of $\mu$, compare a function to its disk mean on a fixed larger disk. Integration along line segments bounds the difference at $z$ by $C\int |\nabla H(w)|/|z-w|\,dA(w)$ over that disk. Cauchy separates the integral of $|\nabla H(w)|^2|z-w|^{-\delta/2}$ from the integral of $|z-w|^{-2+\delta/2}$. The latter is bounded, and integration of the former over $z$ uses (3). For continuous Sobolev functions use mollification on a slightly larger disk. The $\mu$ mean minimizes squared error, and $\mu L_f=\mu$ by the balanced property, proving (4).

## 2. Orthogonal differences and a quantitative normal approximation

Let $v_0(z)=\log|z|-\gamma$, of $\mu$ mean zero by the monic potential identity. Multiplying the inverse images yields
$$
           L_f^j v_0(z)=2^{-j}(\log|z-X_j|-g(X_j)).
$$
The $L^p(\mu)$ norms are $O_p(2^{-j})$ for every finite $p$ by (3) and the exterior estimate for large $X_j$. Put $b=\sum_{j\ge1}L_f^j v_0$. Then
$$
       W=v_0+b-b\circ f
       =\frac12\sum_{j\ge1}2^{-j}\log\left|\frac{z-X_j}{z+X_j}\right|,
       \qquad \sigma^2=\mu(W^2).                                    \tag{5}
$$
In fact $L_f(v_0+b)=b$, so the difference is the odd part of $v_0+b$. Hence $L_f W=0$. The paired series defines $W$ on all the measures $\mu_h$ with uniformly bounded moments of all finite orders. Comparing to [VarianceIntegral (3)](VarianceIntegral.md#1-identifying-the-zeros) identifies the variance on $M$ (the sign of the observable is reversed).

We will use
$$
 \left|\mu(W^2\, W^2\circ f^k)-\sigma^4\right|\le C\theta^k,
 \qquad |\mu_h(W^2)-\sigma^2|\le C h^\xi,                           \tag{6}
$$
where $\theta<1$ and $\xi>0$. Replace each $\log|z-u|$ by $\tfrac12\log(|z-u|^2+\rho^2)$, $0<\rho<1$, in (5). On a disk containing all supports the paired series $W_\rho$ has sup norm $O(\log(2/\rho))$ and first and second derivatives $O(\rho^{-1})$ and $O(\rho^{-2})$. Its error in $L^4(\mu_h)$ is $O(\rho^\eta)$ for some $\eta>0$. Indeed split at distance $\sqrt\rho$ from each pole, using (3) and the uniform eighth moments in the near part. For large poles use the paired differences. Thus $W_\rho^2$ has $L^2$ error $O(\rho^\eta)$. For the first estimate apply (4) to a smooth cutoff of $W_\rho^2$ of gradient cost $O(\rho^{-2})$ and take $\rho=2^{-k/8}$. For the second integrate its Laplacian against $(g-h)_+-g$, at cost $O(h\rho^{-3})$, and take $\rho=h^{1/4}$. This also shows continuity of the variance in $c$ by uniform approximation, using weak continuity of $\mu$ from continuity of the Green functions.

Let $S_n=\sum_{j<n}v_0\circ f^j$. On the probability space with law $\mu$, $W\circ f^{n-i}$ for $i=1,\ldots,n$ are martingale differences for the increasing filtration generated by $f^{n-i}$, beginning with $f^n$. Their squares are predictable, since $W^2$ is even. By (6) the sum of squares on a block of $k$ indices differs from $k\sigma^2$ by $O(\sqrt k)$ in $L^2$. A sum of $k$ differences has third absolute moment $O(k^{3/2})$. Indeed expansion after adding one difference and Hölder give for fourth moments $A_{k+1}\le A_k+C(\sqrt{A_k}+A_k^{1/4}+1)$, so $A_k=O(k^2)$.

Divide the differences into blocks of length $\lceil n^{1/3}\rceil$ and a possible shorter one. Conditional on the start of a block of length $k$, its characteristic function at $t/\sqrt n$ differs from $\exp(-t^2 k\sigma^2/(2n))$ in $L^1$ by at most
$$
            C(t^2\sqrt k/n+|t|^3 k^{3/2}/n^{3/2}+t^4 k^2/n^2).
$$
This follows by Taylor expansion using the conditional expectation of the sum of squares for the conditional second moment. Take expectations successively from the last block and restore the two endpoint terms involving $b$. We get
$$
 \left|\mu(e^{itS_n/\sqrt n})-e^{-t^2\sigma^2/2}\right|
  \le C\left(t^2 n^{-1/6}+|t|^3 n^{-1/3}
                       +t^4 n^{-2/3}+|t| n^{-1/2}\right).            \tag{7}
$$
In particular $\mu(S_n^2)\le Cn$ by the martingale decomposition. For $\sigma>0$ any interval of length $A\log^2 n$ has $S_n$ probability at most
$$
                        C_A(n^{-1/32}/\sigma+n^{-1/10}).              \tag{8}
$$
Indeed after scaling by $\sqrt n$ majorize its indicator by a fixed multiple of a translated squared sinc with frequency support $[-n^{1/32},n^{1/32}]$ and Fourier sup norm $O(n^{-1/32})$. The Gaussian term integrates against it at cost $O(n^{-1/32}/\sigma)$ and (7) costs $O(n^{-1/10})$.

## 3. Lower bound for the variance near $M$

When $\gamma>n^{-1/4}$, the second moment of $S_n$ bounds the probability that $S_n+n\gamma$ is within $A\log^2 n$ of $s\sqrt n$ by $O_A(n^{-1/2})$. Assume $\gamma\le\eta=n^{-1/4}$ and put $h=\sqrt\eta$. Take $N$ largest with $2^N\eta\le h/2$, so $2^{-N}=O(h)$. Define
$$
                 U=\sum_{1\le j\le N}2^{-j} X_j .
$$
The inverse exterior coordinate is conformal above the critical height $\gamma$, by lifting along the squaring relation with no intervening critical points. On the circle of height $h$ the measure $\mu_h$ is uniform angle. For $j\le N$ we have $g(X_j)<h$ so the logarithms in (5) through $N$ can be expanded in that coordinate from infinity. Their first harmonic is $\Re(-e^{-h}U e^{-it})$ at angle $t$. The tail has $L^2(\mu_h)$ norm at most $C2^{-N}$. Thus by (6)
$$
                 \sigma^2\ge(e^{-h}|U|/\sqrt2-Ch)_+^2-C h^\xi .      \tag{9}
$$

Use $r=|c|$ and $\beta\ge1$ given by $\beta^2-\beta=r$. If $g(z)$ is small then $|z|\le\beta+Cg(z)$, since an excess above $\beta$ at least doubles at each iterate until a fixed large escape radius is reached. Therefore $|X_j|\le\beta+Ch$ through $N$, with error $O(\eta)$ for $j=1,2$. In particular $r\le2+C\eta$ and $r|c+1|\le\beta+C\eta$.

For $r\le1/4$ we have $|X_j|\le2r$ by induction, giving $|U|\ge r(1-2^{-N}-2r)$. For $1/4\le r\le 2-\sqrt2$ use the first three terms,
$$
              8|U|\ge r(7-3r-2r^2-r^3)-\beta-Ch .
$$
The concave polynomial exceeds $\sqrt2$ at both endpoints and $\beta\le\sqrt2$. This lower bound stays positive for large $n$ on a slightly extended interval as well. For larger $r$ use
$$
              4|U|\ge r(3-r)-\beta-Ch
                    =\beta(2-\beta)(\beta^2-2)-Ch.
$$
Near $r=2$ the bound for $X_2$ and $|1+c|^2=|c+2|^2/2+r^2/2-1$ imply $|c+2|^2\le C((2-r)_++\eta)$.

Choose $\kappa>0$ so small that $2\kappa<1/64$ and $4\kappa<\xi/8$. Outside disks of radius $n^{-\kappa}$ about $0,-2$ we get $|U|\ge C_1 n^{-2\kappa}$ and $\sigma\ge C_2 n^{-2\kappa}$ by (9), with positive constants. The two disks have total area $O(n^{-2\kappa})$. This and (8) give the analogue of (2) with $S_n+n\gamma$ under $\mu$. At a fixed parameter of $M$ other than the two stated points the same bounds as $h\to0$ show strict positivity, while (5) gives zero at those points.

## 4. Closing the inverse branches

Here is the comparison with periodic points. Put $V_k(w)=\sum_{j<k}\log|f^j(w)|$. For $l=\lceil C_0\log n\rceil$ with $C_0$ sufficiently large and any interval $I$,
$$
 \Pr\{\log|w_y|\in I\}\le
       \mu\{V_{n-l}\in I+[-C\log^2 n,C\log^2 n]\}+O(n^{-2}).          \tag{10}
$$
This includes half-lines with the convention at $-\infty$. All constants are uniform on $B$.

Choose a square mesh of side $r=n^{-A_0}$ with $A_0\delta>5$ in (3). Put $\rho=rn^{-3}$. By averaging the translation we may assume the mass within $2\rho$ of grid lines is $O(n^{-3})$. Discard squares within $10r$ of any $X_j$, $1\le j\le n$, at cost $O(n r^\delta)$. Also discard squares of mass $\mu_Q=\mu(Q)<n^{-2A_0-3}$ at total cost $O(n^{-3})$ by the support bound. On each remaining square $Q$ choose a Lipschitz cutoff $\chi_Q$ between zero and one supported in $Q$ at distance at least $\rho$ from its boundary, equal to one at distances $\ge2\rho$ inside. Its gradient has planar $L^2$ norm $O(n^3)$ even by a sup estimate. The total missing mass $1-\sum_Q\mu(\chi_Q)$ is $O(n^{-3})$.

For $z\in Q$ all $D$ inverse branches of $f^n$ exist on $B(z,5r)$ by avoidance of the critical values. At each depth $k\le n$ the $2^k$ images are disjoint in a fixed bounded disk. Koebe distortion and area show that all but $O(2^{k/2})$ have image diameter at most $2^{-k/4}$ on $B(z,2r)$. A uniform inverse branch of length $n$ starts with a uniform inverse branch of depth $k$ when counted backwards. Discard those failing the diameter bound for any $l\le k\le n$. The loss summed over squares is $O(n^{2A_0}2^{-l/2})$.

Let $w$ be a surviving preimage of $z$ with $\chi_Q(w)>0$. The branch maps the closed square into its interior for large $n$ and contracts, since $2^{-n/4}\ll\rho$ and its derivative is $O(2^{-n/4}/r)$ by Cauchy. This gives a repelling fixed point $y$ of $f^n$ in the interior. Distinct branches for the same $z$ give distinct points. Different squares also give distinct points, regardless of the choices of $z$. We have
$$
            |f^j(w)-f^j(y)|\le2^{-(n-j)/4},\qquad j\le n-l.
$$
Take $A_1\delta>2A_0+8$ and discard further branches if any $|f^j(w)|<n^{-A_1}$ for $j<n$. For $z$ sampled in each $Q$ with conditional law $\mu|_Q/\mu_Q$ and a uniform inverse branch, the sum of these losses is at most
$$
        n^{2A_0+3}\mu\{\min_{j<n}|f^j(w)|<n^{-A_1}\}
               \le C n^{2A_0+4-A_1\delta}
$$
by invariance, balance and (3).

Take $C_0$ large enough after $A_0,A_1$. The first $n-l$ log terms for $w$ and $y$ differ in sum by $O(n^{-1})$. During the last $l$ steps both orbits remain at distance at least $r C_1^{-l}$ from zero for some fixed $C_1>1$. Otherwise at $k$ steps from the end an orbit within $r C_1^{-k}$ of zero would finish within $r$ of $X_k$, by the elementary Lipschitz estimate on a disk one unit larger than the bounded orbit. Both final points are in $Q$, contradicting its separation from $X_k$. The initial $l$ terms for $w$ cost $O(\log^2 n)$ by the imposed threshold. Hence
$$
                    |V_n(y)-V_{n-l}(f^l(w))|\le C\log^2 n.           \tag{11}
$$

It remains to check how much mass these returning branches carry. For any event $E$ depending on $f^l(w)$ the sum of cutoff counts before discarding bad branches, averaged over the indicated base points and inverse choices, is
$$
           \sum_Q\frac1{\mu_Q}\int_Q L_f^{n-l}
                       \big((L_f^l\chi_Q)\mathbf1_E\big)\,d\mu .
$$
Replace $L_f^l\chi_Q$ by $\mu(\chi_Q)$ at a cost $O(n^{4A_0+6}2^{-l/2})$ by (4), $L^1$ contraction and the mass cutoff. Increase $C_0$ to make this $O(n^{-3})$. Since the new coefficients $\mu(\chi_Q)/\mu_Q$ are at most one and the missing mass is $O(n^{-3})$, the result is at least $\mu(E)-O(n^{-3})$. On each realization of base points the surviving weighted count is bounded by the actual periodic fraction satisfying the conclusion of (11) for this event, by distinctness and weights at most one. Taking $E$ to be the complement of the enlarged event in (10) and subtracting from one proves (10).

Now (7) and (10) on both half-lines prove (1) since $\log^2 n=o(\sqrt n)$. The variance-zero case follows at continuity thresholds of the point mass. Section 3 applies unchanged with time $n-l$ and the enlarged interval in (10), proving (2).

In particular the mass limit [CriticalOrder (3)](CriticalOrder.md#1-the-multiplier-law) and the conclusions for squared root sums in §§3–4 there do not require exceptional nullity or any hyperbolicity assumption. The two exceptional parameters in the positive-variance assertion have planar measure zero on their own.
