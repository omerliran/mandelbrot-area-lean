# Reading a single binary digit at every doubling

Informal proof for review, 29 December 2026. Keep the construction of [TwoValues](TwoValues.md) with $d=2^{n+1}$ and $m=d/2$, but make **one change throughout the recursion**:
$$
            k_d=\lfloor m q\rfloor,\qquad 0<q<1.                       \tag{1}
$$
Use irrational $q$ in proofs, with arbitrary conventions on a null set. In particular the lower charts are built with the same floor rule. Thus the new index is double the previous index plus one fresh bit. On the two halves of one parent interval the next two marks are the **two ends of a single edge** on the same polynomial tree.

Explicitly let $e(x)=e^{2\pi i x}$ and
$$
 \begin{aligned}
        Y_2(z)&=z+z^{-1},& Q_2(y)&=y,\\
        c_d&=Y_m(e(k_d/m)),& Y_d(z)&=\sqrt{Y_m(z^2)-c_d},&
        Q_d(y)&=Q_m(y^2+c_d)
 \end{aligned}
$$
for $d\ge4$, using the square root asymptotic to $z$. Then $Q_m(c_d)=2(-1)^{k_d}$. All the marked numbers are algebraic integers with every conjugate of modulus at most two, by TwoValues §1. There are $2^n$ equally likely inputs at depth $n$, given by $n$ independent fair bits. We prove that the resulting $c_d$ still converge exponentially in $n$ to $\Psi(e(q))$ for almost every $q$. Section 4 gives a signed sum on the binary words.

The choice of which preimage of $2$ or $-2$ to use still matters. Just choosing a root with the right endpoint sign, without its angular position, is not the recursion above.

## 1. Matching by the right endpoints

Partition the circle in turns into the closed arcs $I_j=[j/d,(j+1)/d]$ with disjoint interiors. This time put $x_j=(j+1)/d$ at the **right** endpoint. Pair indices when the lists of earlier signs at $x_j$ agree:
$$
                s_l(x)=\operatorname{sgn}\sin(2\pi 2^l x-\pi q),
                  \qquad 0\le l<n .
$$
Each list occurs twice, once with each parity of the grid site $j+1$. Indeed the two parity grids map under $x\mapsto 2^n x$ to $0,1/2$ respectively, and the signs determine unique successive inverse choices. The arcs of each pair still have identical images under $Y_d$ in reverse directions, as in TwoValues (3). For $n=0$ this is the slit. Doubling takes $x_j$ to the right endpoint with index $j\bmod m$ at the preceding level. For $n\ge1$ the first sign is positive exactly when
$$
                 mq<j+1<mq+m,\qquad
                 \text{that is,}\qquad k_d\le j<k_d+m.
$$
Thus both arcs of a pair are in the same half circle determined by the zero lifts, and the lifting proof in TwoValues §2 applies.

For the word tree, append to the earlier signs the last bit
$$
                        \epsilon_n(x)=\lfloor 2^{n+1}x\rfloor\bmod2 .
$$
At the grid use the value from the right. All $d$ words occur exactly once at the $d$ sites $j/d$ by the two parity grids. The earlier cuts are the original pairs through rank $n-1$. At the last rank cut at the grid itself, using the new pairing. This splits each earlier loop in half, since on that loop $e(2^n x)$ traverses the circle once. At any earlier pair the new bit agrees on the endpoints, whose difference is an even number of grid steps. Thus the construction still gives the tree of incident words. Now delete the edges of the last rank. Its components are precisely the equivalence classes of grid vertices under the endpoint identifications of the paired arcs. Indeed walking from $j/d$ on its right to $x_j$ on its left crosses just earlier edges, and the word immediately before $x_j$ is the word immediately after the partner $x_{j'}$. This connects $j/d$ and $(j'+1)/d$. Counting as in TwoValues §3 proves equality of the classes.

Write $L_n(x)$ for the size of the component of the word at $x$, $M_n$ for the maximum, and $\sim_n$ for connection. The suffix after dropping the first sign is the new word at $Tx=2x\bmod1$ one depth lower, including its final bit. The two-copy recursion (4) of TwoValues therefore holds verbatim, with the two copies joined over the word of $q$. Each component has a common last bit.

## 2. The size of a vertex class

Here the binary structure simplifies the probability bound. First, $x\sim_n y$ is determined by the first $n$ bits of $q$ together with the two grid cells containing $x,y$, closed on the left. Inside a cell only earlier edges can be crossed, so all words there belong to the same component. The grid equivalence is determined just by the paired arcs, and all signs at grid sites depend only on $\lfloor 2^n q\rfloor$.

For uniform $q$ write its bits $q_i$ starting at one. In
$$
       \log_2 L_j(q)=\sum_{r=1}^j
                    \mathbf1_{\{T^r q\sim_{j-r}q\}},
$$
each event requires $q_{j+1}=q_{j-r+1}$ by the last bit. Conditional on $q_{j+1}$ the earlier bits are independent and fair. This gives
$$
                     \mathbb E_q L_j(q)\le (3/2)^j .
$$
For independent uniform $x$, the argument of TwoValues §3 then gives
$$
           \Pr_{q,x}(x\sim_m T^r x)\le C(3/4)^m \quad(r\ge1).
$$
Indeed conditional on $Tx$ there is at most one successful lift unless $Tx$ belongs to the component of $q$ one level lower, whose expected measure is at most $(3/4)^{m-1}/2$.

Project the event $T^r q\sim_m q$ down to level $k=\lfloor m/2\rfloor$. It implies $x\sim_k T^r x$ with $x=T^{m-k}q$. This $x$ is uniform and independent of the grid relation, since $m-k\ge k$. Thus
$$
            \Pr_q(T^r q\sim_m q)\le C(\sqrt3/2)^m .
$$
The last part of TwoValues §3 applies with $\theta=\sqrt3/2$ and $\gamma=\log_2(2/\sqrt3)>1/5$. In particular $M_n$ grows at most polynomially almost surely and
$$
         \Pr(M_{2N}>u)\le C N^{-4}+C\log(2N)u^{-\gamma}.              \tag{2}
$$

## 3. Controlling the new pairing

The right endpoints need not have identical dynamical images. We compare them on the loop before the last cut. Use the notation of TwoValues §4 for the true chart $\psi$, its Laurent truncation $Q$ at $k<d$, and $J_n$. Let
$$
      B_n^*=\sum_{\alpha\text{ of ranks }0,\ldots,n-1}
                      |Q(e(\alpha))-\psi(e(\alpha))|^2
$$
where these are the original cuts of the earlier signs in turns. Write $D_n$ for the largest number of jumps in any loop through those ranks.

If $j,j'$ are paired, then $x_j,x_{j'}$ are in the same earlier loop, of length $2/d$ in turns. Along the arcs use Cauchy–Schwarz for the integral of the derivative of $Q$. At a jump use the equality of the true values by [LandingPairs](LandingPairs.md). As there is just one pair per loop and at most $D_n$ jumps in any loop, summing gives
$$
        \sum_{\{j,j'\}} |Q(e(x_j))-Q(e(x_{j'}))|^2
                          \le C(J_n+D_n B_n^*).
$$
Each original jump uses only the two errors on its actual endpoints, and it occurs in at most two loops. As before, passing to the other end of a cell costs another $O(J_n)$ in squared sum. The interpolation and cancellation in TwoValues §4 now apply with $J_n+B_n$ replaced by $J_n+D_nB_n^*$. In particular
$$
         |c_d-\Psi(e(q))|^2\le C\min(1,M_n^2(J_n+D_n B_n^*)).          \tag{3}
$$

At a fixed good $q$, each of the $n$ earlier rank grids is uniform of size $v\le d$. The alias argument of TwoValues §4 still gives a bound $O_q(d^{-2\epsilon})$ per grid: the sum of $k^{-1-2\epsilon}$ over one residue modulo $v$ with $k\ge d$ is $O_\epsilon(d^{-2\epsilon}/v)$. Also $D_n\le n$, since the common loop coordinate $e(2^n x)$ runs once around the circle and each earlier rank has just one value of that coordinate. We obtain exponential convergence for almost every $q$ in the same weighted norm as before.

For integration, with probability at least $1-O(N^{-4})$ we have $D_n=O(\log(2N))$ simultaneously for $N\le n\le2N$. Indeed the loop words have length $n$. Each incident jump at rank $l<n$ forces the final $n-1-l$ signs to be the first $n-1-l$ signs of
$$
                         s_0(q),s_1(q),\ldots .
$$
If two such lengths are at least $H$, the first $H$ signs repeat starting at some position $r$ between one and $2N$. At fixed $r$ this has probability at most $C(H+1)2^{-H/2}$. To see this freeze the cut on bins of width $2^{-\lfloor H/2\rfloor}$ as in TwoValues §3, retaining the last $\lceil H/2\rceil$ comparisons. The frozen signs from position $\lfloor H/2\rfloor$ onwards are independent fair signs conditionally on the bin. Even for overlapping blocks the later sign in each comparison is a fresh bit when tests are read in order, so the probability is $2^{-\lceil H/2\rceil}$. Unfreezing costs $O(H2^{-H/2})$ by conditional uniformity of each input. A union bound over $r$ with $H$ a sufficiently large multiple of $\log(2N)$ gives the assertion, as at most $H$ shorter lengths are available.

By [ChordRate (17)](ChordRate.md#7-sampling-a-finite-range-of-high-frequencies), $B_n^*\le C(N^{-8}+\log^2(2N)H_n)$ outside another common exceptional set of probability $O(N^{-4})$, in the notation of TwoValues §5. Thus the block mean in (3) is bounded on the good set by
$$
                     C\min(1,M_{2N}^2\log^4(2N)/N).
$$
Using (2) as in TwoValues (10) gives
$$
          \frac1{N+1}\sum_{n=N}^{2N}\|C_n-\Psi\circ e\|_2^2
            \le C N^{-\gamma/2}\log^{1+2\gamma}(2N)
            \le C' N^{-1/10},                                        \tag{4}
$$
where $C_n(q)=c_{2^{n+1}}$ for the floor rule (1).

## 4. A binary sum with only roots over two values

For a word $a$ of $n$ bits, including initial zeros, let $c(n,a)$ be the marked value obtained by using its successive integer prefixes as indices in (1). For dyadic $K\ge4$ put $N=K^{20}$ and
$$
 \begin{aligned}
   W_K={}&\frac1{(N+1)\sin(2\pi/K)}
       \sum_{n=N}^{2N}2^{-n}
         \sum_{a=0}^{2^n-1}
            \Im\left(\overline{c(n,a)}\,c(n,a+2^n/K)\right),\\
   \boxed{\displaystyle\frac{|M|}{\pi}={}\lim_{K\to\infty} W_K .}
 \end{aligned}                                                       \tag{5}
$$
Addition in a word is cyclic. In particular the two terms of each product use the same final $n-\log_2 K$ bits.

Indeed the integral $\mathcal M_K(C_n)$ in TwoValues §5 is now exactly the inner finite sum with its sine and probability factors. The proof of (9) there with the adjusted block error (4) gives
$$
          |W_K-\mathcal M_K(\Psi\circ e)|=O(K^{-1/2}).
$$
Explicitly the two cross terms together are $O(\sqrt K N^{-1/20})$ by the $L^2$ displacement bound on $\Psi\circ e$, and the quadratic term is $O(K N^{-1/10})$. This proves (5) as well as absolute convergence after telescoping on dyadic $K$. The error of the sine-weighted expression itself relative to the area is still separate. The surviving task is to sum the correlations with a shared suffix, retaining the angular branches.
