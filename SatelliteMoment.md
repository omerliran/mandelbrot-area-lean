# Every satellite ratio in the area sum

This is an informal argument for review. It uses the analytic and geometric inputs below. The claim concerns the distribution of component areas and leaves the finite area evaluation open.

Use the successive maximal tuning addresses from [PrimitiveAtlas](PrimitiveAtlas.md). Write $H_v$ for the component of a finite word $v$, $N_v$ for its full copy, $a_v$ for its center, $s_v$ for its conformal radius there and $m(v)=|H_v|$ for its ordinary area. Write $n_v$ for the period, the product of the relative periods of the letters. The empty word represents the main cardioid. Each letter is either a primitive step or a direct satellite, the latter with denominator $q$ as its relative period. Write
$$
 r(v)=\#\{\text{primitive letters in }v\}, \qquad
 B(v)=\prod_{\text{satellite letters in }v} q .
$$

**Claim.** For some absolute $\gamma>0$,
$$
              \boxed{\displaystyle
             \sum_v m(v)\, e^{\gamma r(v)} B(v)^\gamma
                         \le 2\sum_v m(v).}                         \tag{1}
$$
In particular the full period has a positive power moment if the relative periods of primitive letters are restricted to any fixed bounded set. The satellite denominators in (1) may be unbounded and in any order. This extends [Fading](Fading.md), which pays for the product of large denominators, and [PrimitiveAtlas §7](PrimitiveAtlas.md#7-counting-every-initial-stretch), which also counts initial bounded runs. It covers arbitrarily long strings of small steps **after** large ones.

Section 5 gives a test on the missing primitive periods. Section 6 bounds the upper Minkowski dimension of the pure satellite boundary union. No positive moment of the unrestricted full period is assumed or deduced.

## 1. Many controlled levels

Fix $B_0\ge2$ large enough that [Fading (1)](Fading.md) gives
$$
                 \sum_v m(v)e^{\epsilon S(v)}<\infty,\qquad
 S(v)=\sum_{\substack{\text{satellite letters of }v\\q>B_0}}\log q   \tag{2}
$$
for some $\epsilon>0$. All other constants in the proof can depend on $B_0$.

Work at **one actual terminal center** $a=a_v$. Consider its initial run of $m$ satellite letters with denominators $q_i$, followed by an arbitrary continuation. Put $n_0=1$ and $n_i=q_1\cdots q_i$ for $1\le i\le m$. Write $z_j=f_a^j(0)$. Let $K_i$ be the central small filled set of the return of period $n_i$ at this parameter, and $\Delta_i=\operatorname{diam}K_i$. The sets are nested. The returns are simple with the canonical marking, as in [Lyubich §§5.1–5.2](https://arxiv.org/pdf/math/9903201#page=44) and the [satellite model](ModelRing.md).

By [HybridRecovery (4)](HybridRecovery.md), for a fixed $\kappa$ and integer $N$ and each further fixed $J_1$, there are indicators $e_i\in\{0,1\}$ with
$$
                \sum_{i=1}^m e_i\ge m/N-C_{J_1}(1+S(v)).           \tag{3}
$$
When $e_i=1$, the return has a hybrid conjugacy of dilatation at most $\kappa$ on the dynamical Green disk of height one as in [ThickCrossing §1](ThickCrossing.md). The next $J_1$ letters belong to the finite alphabet of satellites with denominator $\le B_0$. In particular $e_m=0$.

Two consequences hold with $c>0$ and an integer $J$ independent of $J_1\ge J$. Whenever $e_i=1$,
$$
     |z_j|\ge c\Delta_i\quad(1\le j<n_i),\qquad
                         \Delta_{i+J}\le\tfrac12\Delta_i .           \tag{4}
$$

For the first assertion call the physical source and target $U,V$, the images of the Green disks of heights $1/2,1$. In units of $\Delta_i$ the filled set is uniformly buffered inside both disks. In fact the model filled sets have diameter bounded above and below, and the two Green levels are separated uniformly from the filled set by compactness and continuity of the Green function. Normalized quasiconformal compactness on the model disks gives the assertion, along with a uniform bound for the hyperbolic diameter of $K_i$ in $V$.

The intermediate maps on the images of $U$ are proper with degrees multiplying to two, by properness of the full composition. Indeed a sequence tending to the source boundary has final image leaving compact subsets of the target, so the same holds at each intermediate image relative to that image. The first critical step uses degree two. All remaining maps are univalent and their sources omit zero. For $1\le j<n_i$, take the inverse $\psi_j:V\to f_a^j(U)$ of the last $n_i-j$ steps. It omits zero. Moreover $\psi_j(0)$ is a critical point of the **full** iterate as a polynomial, since its orbit passes through zero before time $n_i$. As it differs from zero it is outside $U$, hence has modulus at least $c_0\Delta_i$. The univalent map omitting zero has bounded modulus ratio on $K_i$ by Koebe and the hyperbolic diameter bound. Apply this to $0$ and $z_{n_i}$ in $K_i$, noting $\psi_j(z_{n_i})=z_j$.

For the second assertion take a contrary sequence with bounded continuations of length tending to infinity, extract a common limiting code, and pass to a limit of the model parameters. This gives a bounded-type Feigenbaum parameter as in [HybridRecovery §4](HybridRecovery.md). Its central small filled sets shrink to zero in diameter. One way to see the shrinking is to use the beau bounds in [Dudko and Lyubich](https://arxiv.org/pdf/2309.02107v3#page=11) at all sufficiently deep levels. If the diameters stayed bounded below, compactly buffered degree-two restrictions would put a fixed disk about zero in their sources with the corresponding high iterates bounded there, contrary to the critical point being in the Julia set as in [ThickCrossing §1](ThickCrossing.md). Indeed §3 of HybridRecovery gives the restrictions in a fixed bounded ambient disk. By §2, inverse straightenings from fixed Green disks have bounded dilatation and give the claimed source buffer. The escape test would then put the fixed disk in the filled set.

Now take a fixed sufficiently deep prefix in that limit. Its small filled set is upper semicontinuous under the perturbations in the sequence, as in §4 of HybridRecovery. By nesting all later small sets are as small as desired in the model. Uniform quasisymmetry on the model filled sets makes their relative diameters small in the physical plane, a contradiction. This gives a single $J$ for (4).

## 2. Earlier visits at a record level

Set $\delta=1/(4N(1+\log B_0))$. Consider the strict running maxima, starting at zero, of
$$
                       \sum_{h=1}^i(e_h-\delta\log q_h).
$$
Since $\log n_m\le m\log B_0+S(v)$ and upward increments are at most one, (3) gives at least $m/(2N)-C'_{J_1}(1+S(v))$ record indices. Every such $i$ has $e_i=1$, and
$$
              \sum_{h=l}^i e_h\ge\delta\log(n_i/n_{l-1})
                         \qquad(1\le l\le i).                      \tag{5}
$$

For $1\le j<n_i$, take $l$ with $n_{l-1}\le j<n_l$. Let $h$ be the first index in $[l,i]$ with $e_h=1$. Write $k=\sum_{u=l}^i e_u$. Then
$$
             |z_j|\ge c\Delta_h,\qquad
             \Delta_i\le 2^{1-k/J}\Delta_h .
$$
The first follows from $j<n_h$ in (4). For the second, starting at $h$ greedily take disjoint stretches of steps $(h',h'+J]$ of length $J$ starting at indicated indices and ending by $i$. Each selected stretch accounts for at most $J$ starts, with at most $J$ unused starts at the end. Now use nesting and (4). Thus
$$
                 \frac{n_i}{j}\le C(1+|z_j|/\Delta_i)^A,
                    \qquad A=\frac{J}{\delta\log 2}.                 \tag{6}
$$
Indeed $k\ge\delta\log(n_i/j)$ by (5). Comparing the running sum to its value at $l-1$ includes the possible large denominator at step $l$.

The constants $A,C$ do not depend on $J_1$. We may therefore **now** choose $J_1\ge J$ large enough for the theorem of [ThickCrossing](ThickCrossing.md) with these constants, $\kappa$ and the fixed finite alphabet. After discarding a bounded number of initial indices below its period threshold, each record provides an attracting center $b$ with
$$
                n_i\le n_b\le M_0 n_i<n_v,\qquad
                      |a-b|\le M_0 s_b .                            \tag{7}
$$
Here $n_b,s_b$ denote the period and conformal radius of the component centered at $b$. No identification of that component with an ancestor is needed.

## 3. Overlap of enlarged disks

Let $D_b$ be the open disk at $b$ of radius $s_b/4$, for every attracting center in the family. They are disjoint by Koebe. Put $\Lambda=8\max(1,M_0)$, and let
$$
                  F=\sum_b {\bf1}_{\Lambda D_b}.
$$
Select every $k_0$th remaining record, for $2^{k_0}>M_0$. Their period ranges in (7) are disjoint, so the witnesses are distinct. Also $a\ne b$ and $s_v/4\le |a-b|$ by disjointness. Therefore $D_a\subset\Lambda D_b$ for each selected witness. With the record count this proves on $D_a$
$$
       m\le C_1(1+F+S(v)),\qquad
       \log n_m\le C_2(1+F+S(v)).                                    \tag{8}
$$
This holds even when there are no records. It also covers the empty initial run.

Here is a direct exponential estimate. Write $A_0=\sum_b |D_b|<\infty$. For integers $k\ge1$,
$$
           \int \binom{F}{k}\,dA
                      \le \Lambda^2(2\Lambda+1)^{2(k-1)} A_0.       \tag{9}
$$
For a finite collection, order the disks of each $k$-element subset by decreasing radii with fixed tie breaking. If the enlarged disks intersect, each original disk after the first lies within the $(2\Lambda+1)$-fold enlargement of its predecessor. The common intersection costs at most $\Lambda^2$ times the last original area. Sum from last to first, using disjointness of possible next disks at each step. This proves (9), and monotone convergence handles the countable case. Consequently
$$
          \int ((1+s)^F-1)\,dA<\infty\quad(0<s<(2\Lambda+1)^{-2}).
$$

Write $b(v)=n_m$ for the product in the initial satellite run of $v$. Exponentiate (8) with a small positive coefficient and integrate over the disjoint disks $D_{a_v}$. Apply Cauchy–Schwarz using (2) and (9), with $S(v)$ constant on each disk. Since $m(v)\asymp s_v^2$ by the [uniform multiplier estimates](MultiplierSheets.md), this gives some $\alpha>0$ with
$$
                      \sum_v m(v)b(v)^\alpha<\infty .               \tag{10}
$$
The arbitrary continuation in §1 matters here. The sum includes all components following the run.

## 4. Restarting at primitive letters

Let $u$ be empty or end in a primitive letter. For $v=uw$ put $b_u(v)=b(w)$. By (10) the union of model components with $b(w)>T$ has area at most $C T^{-\alpha}$ for $T\ge1$. Tuning takes these components precisely to the corresponding physical ones. Use only the upper area distortion of [PrimitiveAtlas (5)](PrimitiveAtlas.md),
$$
                       |\tau_u(E)|\le C m(u)|E|^\kappa
$$
with a uniform exponent $\kappa>0$ (independent of the constant in §1). Thus with $\sigma=\alpha\kappa$,
$$
              \sum_{v\succeq u,\ b_u(v)>T}m(v)
                                \le C m(u)T^{-\sigma}.
$$
The same argument without the tail condition gives $\sum_{v\succeq u}m(v)\le C m(u)$. Integration in $T$ gives
$$
 \sum_{v\succeq u}m(v)(b_u(v)^\gamma-1)
                   \le C m(u)\frac{\gamma}{\sigma-\gamma}
                          \qquad(0<\gamma<\sigma).                 \tag{11}
$$

Put $W(v)=e^{\gamma r(v)} B(v)^\gamma$. At each $u$ take the following run and, if present, its next primitive letter. These pieces divide the word into disjoint segments, allowing empty runs. Telescoping over these segments gives
$$
 W(v)-1\le\sum_{u\preceq v,\ u\ \mathrm{empty\ or\ primitive\ ending}}
                        W(u)\big(e^\gamma b_u(v)^\gamma-1\big).
$$
The inequality permits an extra primitive factor at the last run. Sum with weights $m(v)$ over any finite prefix-closed tree. By (11) the cost at each $u$ is at most
$$
        C m(u) W(u)\left(e^\gamma-1+e^\gamma\frac{\gamma}{\sigma-\gamma}\right).
$$
Choose $\gamma$ small enough to make the coefficient at most $1/2$ uniformly. Absorb half the weighted sum and exhaust the tree to get (1).

## 5. What is left for a power of the full period

Write $\mathcal S$ for all pure satellite words including the empty one. Let $P$ range over single maximal primitive letters, with relative periods $n_P$. A positive power of $n_v$ is summable against $m(v)$ **if and only if** for some $\xi>0$
$$
                 \sum_{u\in\mathcal S}\sum_P m(uP)n_P^\xi<\infty.  \tag{12}
$$
Necessity is immediate. For sufficiency, in the model put $p(v)=n_P$ for the first primitive letter, or one when absent. By the subtree bound of §4 at $uP$, (12) implies $\sum m(v)p(v)^\xi<\infty$. By (10) and Cauchy–Schwarz, $b(v)p(v)$ also has a positive moment. Apply the same area transfer and telescoping in §4 with $b(v)p(v)$ in place of $b(v)$ and without the extra $e^\gamma$. The product is now the entire period.

Even a fixed polynomial loss in the previous period is harmless. Equivalently it suffices that, for some finite $A\ge0$ and some $\xi>0$,
$$
                     \sum_{u\in\mathcal S}\sum_P
                       m(uP)n_u^{-A} n_P^\xi<\infty.                \tag{13}
$$
Apply Hölder between (13) with exponent $\theta$ and (10) with exponent $1-\theta$, taking $0<\theta<1$ so that $(1-\theta)\alpha\ge A\theta$. This gives (12) at exponent $\theta\xi$. For instance it would suffice to prove the separate bounds
$$
                \sum_P m(uP)n_P^\xi\le C n_u^A m(u)
                       \qquad(u\in\mathcal S).
$$
No such uniform bound for all these primitive jumps is supplied by the argument. Even a positive moment would control convergence and would still leave the value of the area to compute.

## 6. A geometric consequence for the satellite part

Let $X$ be the closure of the union of the boundaries $\partial H_v$ over $v\in\mathcal S$, including the main cardioid. Its upper Minkowski dimension is strictly below two. More precisely, there is $1<d<2$ such that
$$
                  |\{z:\operatorname{dist}(z,X)<t\}|
                                  =O(t^{2-d})\qquad(t\downarrow0). \tag{14}
$$
Indeed $\sum_{\mathcal S} n_v^{-4}<\infty$ by a geometric series, since each denominator $q$ offers at most $q$ choices and $\sum_{q\ge2}q^{-3}<1$. By (1), $\sum_{\mathcal S} s_v^2 n_v^\gamma<\infty$. Apply Hölder with powers $\theta,1-\theta$ of these latter and former summands, respectively. Taking $\theta<1$ sufficiently close to one gives
$$
             \sum_{\mathcal S} (n_v^\lambda s_v)^d<\infty,\qquad
             d=2\theta,\qquad \lambda=(\theta\gamma-4(1-\theta))/d>0 .
$$
Mark the components for which $n_v^\lambda s_v\ge t$. They number $O(t^{-d})$ and the sum of their radii $s_v$ is $O(t^{1-d})$. Each boundary has length $O(s_v)$ by the uniform inverse multiplier estimates and Cauchy's bound. The last marked ancestor of an unmarked component exists for small $t$. Consecutive boundaries touch, so the distance from any point of the unmarked boundary to that ancestor's boundary is bounded by the sum of the intervening unmarked diameters, including the last. This is $O(t)$ since $n_v$ at least doubles at each step and $s_v<t n_v^{-\lambda}$ along that segment. This estimate persists on taking closure. Cover a rectifiable curve of length $l$ by $O(1+l/t)$ disks of radius $t$ and enlarge the radii by a fixed factor. Summing over marked curves proves (14).

In particular $X$ contains every parameter in an infinite pure satellite nest. Indeed the copies shrink by [Jaswal, Theorem 1.1](https://hexagonmath.org/2612.06501v1) in the unbounded case and by bounded-type rigidity as in [ThickCrossing §1](ThickCrossing.md) in the bounded case. Their main component boundaries therefore approach the nested point. Even for unbounded denominators the distance of this point from $a_v$ at **each** prefix $v$ is $O(n_v^{-\gamma/2})$. Sum consecutive center displacements using the touching boundaries, $s_v\lesssim n_v^{-\gamma/2}$ from (1), and geometric period growth. This controls the coded points inside a copy. A bound of this order for the entire copy does not follow from this argument.


The estimate also holds uniformly **after every primitive restart**. For $u$ empty or ending in a primitive letter, put
$$
               X_u=\overline{\bigcup_{v\in\mathcal S}\partial H_{uv}} .
$$
For $0<\eta<\sigma$, the subtree bound and (11) give
$$
                \sum_{v\in\mathcal S}(s_{uv}/s_u)^2 n_v^\eta
                             \le C_\eta ,
$$
since $b_u(uv)=n_v$. Repeat the proof of (14) at scale $s_u$, with relative periods $n_v$ and exponent $\eta$. The root now has normalized radius one. With one $1<d<2$ for every $u$ and $(X)_r$ the open $r$-neighborhood,
$$
           |(X_u)_{t s_u}|\le C s_u^2 t^{2-d},\qquad
           \sum_u |(X_u)_{t s_u}|\le C' t^{2-d}\quad(0<t<1).
$$
The sum uses $\sum_u s_u^2<\infty$. Every component boundary and every infinite nest with finitely many primitive letters lies in the countable union of the $X_u$, by the same shrinking argument in the model and continuity of tuning. The union has packing and Hausdorff dimension at most $d$ by countable stability and the upper box bound for each $X_u$. This gives no such box bound for the closure of the union, and leaves out nests with infinitely many primitive letters.
