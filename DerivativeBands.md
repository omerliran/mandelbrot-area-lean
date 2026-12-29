# Polynomial prefactor in the derivative bands

Informal proof for review, 29 December 2026. This combines the estimates for variable sizes of returns in [WeakSquare](WeakSquare.md) with the exterior holes of [SlowWeights](SlowWeights.md). An entropy estimate allowing different stopping depths is important. Fixing all the depths in advance would reintroduce an exponential in $\log^2 n$.

As in those notes let $b:n$ range over centers of exact period $n$ for $f_c(z)=z^2+c$, and put
$$
 z_j=f_c^j(0),\quad D=\prod_{j=1}^{n-1}2z_j(b),\qquad A=z_n'(b),
 \quad \tau=A/D,\qquad s_b=1/(2|D A|).
$$
We prove with absolute constants that for $0\le L\le n\log4$,
$$
 \boxed{\displaystyle
 \sum_{b:n,\ L\le\log|D|<L+1}
      (s_b+|D|^{-2}+|A|^{-2})\le C(2n)^C \exp(-c L^2/n).}          \tag{1}
$$
Consequently, for a sufficiently large absolute $K$, the [first multiplier formula](LinearPhase.md) becomes
$$
 \frac{|M|}{\pi}=\lim_{N\to\infty}\frac{-1}{2\log N}
       \sum_{n<N}(1-n/N)
       \sum_{\substack{b:n\\\log|D|<K\sqrt{n\log(2n)}}}
                                     \frac{\bar b}{D A}.
$$
There are $\exp(O(\sqrt{n\log(2n)}))$ retained centers at period $n$. The argument gives neither a finite evaluation of this sum nor a convergence rate in digits. No new Lean result is claimed.

## 1. A supply of holes

We can take $c=2^{-40}$ in the exponent of (1), leaving the polynomial constants unspecified. It suffices to take $n$ large and $L\ge\sqrt{n\log(2n)}$. In the other cases use [WeakSquare (3)](WeakSquare.md) and increase the polynomial constants.

Use normalized area $dm=dA_{\rm plane}/\pi$ and the annuli
$$
 E_b=\{g_b(v):1/(20n)<|v|<1/(10n)\}
$$
where $g_b$ is the inverse multiplier chart of the component with center $b$. These are disjoint subsets of $M$ with $m(E_b)\gtrsim s_b^2/n^2$. On the union $E$ for our band we have $|c|\ge1/8$ and
$$
       L-C\le F_P=-\log\min_{1\le i\le n}|z_i(c)|\le C n.          \tag{2}
$$
This is [SlowWeights §1](SlowWeights.md#1-parameter-annuli), using $z_n$ itself for the left inequality. We take the horizon exactly $n$ as in WeakSquare. In particular at most $O(n)$ unit intervals for $F_P$ occur.

By [ReciprocalBounds (3)](ReciprocalBounds.md), $|\tau|\ge \exp(-C\log^2(2n))\ge e^{-L/4}$. For the Green function $G$ of $M$ and
$$
 M_c(R)=\max_{|w-c|\le R}G(w),\qquad T=\lfloor3L/(2\log2)\rfloor,
 \qquad R_j=2^{-j}/16\quad(0\le j<T),
$$
we have $M_c(R_j)\ge2^{-10n}$ for all $c\in E$. Indeed the proof in [SlowWeights §4](SlowWeights.md#4-holes-at-free-depths) needs only the above lower bound on $|\tau|$ and $L$ sufficiently large. The degree-ten Taylor coefficient of $z_{10n}-z_{9n}$ at $b$ is $(2DA)^{10}/(4D)$, so a circle of radius $s_b e^{L/8}\le e^{-13L/8}$ about $b$ already supplies the required escape.

Set $m_*=\lceil256 n/L\rceil$. By telescoping, the increments $\log_2(M_c(2R_j)/M_c(R_j))$ sum to at most $10n+1$. Thus at most $22n/m_*\le(22/256)L$ of them exceed $m_*/2$. At every other level divide $[R_j,2R_j]$ into $m_*$ equal intervals of length $v=2^{-j}/(16m_*)$. At least half have ratio of maxima at most two. For each such interval take a maximizing point $x$ at its lower endpoint, necessarily on the circle by the maximum principle. Thus $M_x(v)\le 2G(x)$, and the chosen points have distances from $c$ separated by at least $v$.

For clarity, write $t=G(x)$ and $\Psi$ for the inverse exterior map with $G(\Psi(w))=\log|w|$. We have $t>0$ and $2t<\pi$ since $|x|\le2+1/8$ and $G(x)\le\log(1+|x|)$ by the orbit recursion. Write $x=\Psi(e^{t+i\theta})$. The map $s\mapsto\Psi(e^s)$ is injective on $B(2t+i\theta,2t)$, whose imaginary span is less than $2\pi$. Uniformize that disk from the unit disk with zero mapping to $t+i\theta$. Its center $2t+i\theta$ is at pseudohyperbolic distance $1/2$ from this input. The image of the center has Green value $2t$ and must be at distance at least $v$ from $x$ by the maximum principle. Upper growth at $1/2$ and quarter therefore give
$$
             v\le 2|F'(0)|\le8\operatorname{dist}(x,M),
$$
where $F$ is the composed univalent map. Thus the hole radius $v/8$ is valid.

Use the nine dyadic grids translated by vectors in $\{0,1/3,2/3\}^2$ with half-open squares. At each such level $j$ some grid puts $c$ at distance at least $2^{-j}/3$ from the edges, so that all these points belong to the same square $Q$. Set $H=\lceil\log_2 m_*\rceil+8$. The relative depth-$H$ descendant containing each chosen point fits inside its hole, since its diameter is at most $\sqrt2\,2^{-j}/(256m_*)$. Hence those descendants miss $M$. Put equal masses on them to define $\sigma_Q$. For a subsquare $P'$ at relative depth $l\le H$,
$$
             \sigma_Q(P')\le C_0 2^{-l},\qquad C_0=2^{11}.           \tag{3}
$$
Indeed $P'$ contains at most $1+16\sqrt2\,m_*2^{-l}$ chosen points and $2^H\le512m_*$. Call a square at $0\le j<T$ with such a distribution on missing descendants **deficient**. Only one witness is needed per square.

## 2. Entropy with different stopping depths

Let $Q_0$ be a starting square in one grid. Take a finite list of dyadic subsquares $S$ of $Q_0$, allowing multiplicities, each meeting $M$, with overlap at most $B$. Write $N(S)$ for the number of deficient strict ancestors of $S$ starting at $Q_0$, including $Q_0$ if appropriate. For $\eta=(32C_0)^{-1}=2^{-16}$ we have
$$
             \sum_S |S|\exp(\eta 2^{-H}N(S))\le C B |Q_0|.         \tag{4}
$$
Here $|S|$ is the area. Color the list in at most $B$ disjoint families by the number of ancestors in the list, resolving repeated equal squares by their list order. In one family assign probabilities $p_S$ to its terminal squares and let $p$ be uniform inside each with those masses.

At each node define $d$ to be the relative entropy of the four child probabilities with respect to the uniform four-point law, zero at unvisited nodes. For a deficient strict ancestor $Q$ of positive mass put
$$
          Y_l(P')=\sqrt{4^l p(P')/p(Q)}
$$
on descendants of relative depth $l$. Write $E_{Q,l}$ for the conditional mean given $Q$ of the entropy $d$ at depth $l-1$ below $Q$. By the elementary child inequality in [SlowWeights §5](SlowWeights.md#5-the-entropy-cost-at-overlapping-depths),
$$
  \sum_{P'}4^{-l}(Y_l(P')-Y_{l-1}(\widehat P'))^2\le E_{Q,l},
$$
where $\widehat P'$ is the immediate parent. This follows by applying $-\log x\ge1-x$ to $(4p_i)^{-1/2}$ with weights $2p_i$ at the positive child probabilities $p_i$. By (3) and Cauchy–Schwarz the absolute mean increment along $\sigma_Q$ is at most $\sqrt{C_0 2^l E_{Q,l}}$.

Only terminal squares of relative depth $l<H$ can contribute to $p$ on the missing descendants. By uniformity inside each stop,
$$
 \left(\mathbb E_{\sigma_Q}Y_H\right)^2
 \le\mathbb E_{\sigma_Q}Y_H^2
 =\sum_{S\subset Q,\ l<H}4^l \sigma_Q(S)\frac{p_S}{p(Q)}
 \le C_0\sum_{S\subset Q,\ l<H}2^l\frac{p_S}{p(Q)} .
$$
Telescope from $Y_0=1$, square using $(a+b)^2\le 2a^2+2b^2$ for the final value and the sum of increments, and use Cauchy–Schwarz with $\sum_{l=1}^H2^{-(H-l)/2}<4$. This yields
$$
 2^{-H}p(Q)\le 8 C_0\sum_{l=1}^H 2^{-(H-l)/2}p(Q)E_{Q,l}
              +2 C_0\sum_{S\subset Q,\ l<H}2^{l-H}p_S .
$$
Sum over these ancestors. Each expected entropy has total coefficient at most $32C_0$ and each $p_S$ at most $2C_0$ in the last term. The chain rule identifies the sum of expected entropies with $\sum p_S\log(p_S |Q_0|/|S|)$ since the law inside a stop is uniform. Hence
$$
    \eta 2^{-H}\sum_S p_S N(S)
         \le 1/16+\sum_S p_S\log(p_S|Q_0|/|S|).
$$
Take $p_S$ proportional to $|S|\exp(\eta 2^{-H}N(S))$ to get (4) after summing the colors.

## 3. The scales used by a path

Consider original points of $E$ with $F_P$ in one unit interval. Use the chart paths of [WeakSquare §§1–9](WeakSquare.md). In what follows the gain variable called $L$ there is distinct from the derivative size $L$ here. Normalize every chart by the coordinate $v=16U/R$ so that the full image is over the unit disk and the inverse $\psi$ extends to radius 16. Let $r=|\psi'(0)|$ and let $\alpha=16e^{-t}/R$ for its realized height label $t$. The actual target point is in $|v|\le\alpha$ and $\alpha$ is uniformly as small as needed for the following absolute choices by enlarging $X_0$ and then the constant $H_*$ in WeakSquare.

Choose the outer dyadic depth $k$ so the side length is in $[r/64,r/32)$. The outer squares meeting the target points lie within the full image by Koebe quarter and the smallness of $\alpha$. Their number per chart is bounded, even over all allowed height labels. They meet $M$. Next choose the core depth $d$ with side length in $[C_1 r\alpha,2C_1 r\alpha)$, for a sufficiently large fixed $C_1$. Then $d\ge k$, and only boundedly many such squares are needed to contain the indicated target points inside each outer square. Their areas sum to at most $C\alpha^2$ times the area of that outer square. We count $[k,d)$ as the forced interval for the chart. Its length satisfies
$$
                         (d-k)\log 2=\log(1/\alpha)+O(1).           \tag{5}
$$

For successive charts on an actual path, the next outer depth is at least the preceding core depth. Indeed the transition from the next normalized chart to the preceding one is univalent and omits zero on radius two, by the nesting argument in WeakSquare §9. At the common target point its derivative has modulus at most $4\alpha$ by quarter. Derivative distortion at the target in both normalized disks then gives $r_{\rm next}\le C r\alpha$, proving the assertion with the chosen $C_1$. Notice that the normalization factors enter (5), while the output radii $r$ need never be specified as separate labels.

## 4. Integrating with a reward on the free levels

Fix one grid and call the levels outside the forced intervals **free**. Let $N_{\rm free}$ count deficient free ancestors on a path. Then for this unit interval and any assignment of actual paths to its points in $E$ we have
$$
        \int \exp(2F_P+\eta 2^{-H} N_{\rm free})\,dm\le C(2n)^C.   \tag{6}
$$
Use the upper integral for an arbitrary assignment and outer area below. The finite sum of weighted covering indicators in the proof is a measurable majorant even for the pointwise maximum over the available paths.

Use the same choices of types, large bands, dyadic labels of their sizes, requests and conflict resolutions as in WeakSquare §9. Keep only actual paths of charts, heights and squares realized by common target points. Start with a bounded number of squares at depth $-5$ covering $|c|\le2$. The outer depths lie below these squares in the tree since the images are bounded. In the free interval from a starting square to the next outer squares, multiply the area of each such square $S$ by $\exp(\eta 2^{-H}N(S))$ as in (4). For each fixed group, the overlap of the outer squares is at most the full-image multiplicity in that group. Use (4), counting a given outer square for a given chart once before summing its height labels.

For each outer square pass to the boundedly many core squares for each allowed height. Their area cost $C\alpha^2$ is exactly the factor $C X^{32}e^{-2t}$ used in WeakSquare §§8–9. The upper weights for a jump depend only on the fixed data, group and height. The sum over heights is bounded uniformly within the group at each representative. Thus after summing heights and applying (4) to the outer squares we have exactly the group bounds there up to absolute factors, including the saving from each retained request. This applies to inserted charts with their unit weight too.

Each core square is the new starting square. For the final free interval take all occupied squares within this starting square at the greater of its own depth and $T$, and use (4) with multiplicity one. Induction from the last interval bounds the sum over continuations of each actual prefix. It is harmless to count extra squares in the bounds. The number of charts is $O(\log(2n))$ so the additional fixed factors cost at most a polynomial. Summation of the remaining choices as in WeakSquare §9 proves (6). There is no enumeration cost for the free lengths, the outer radii or the counts of deficient levels.

For a second estimate let $U_*$ be the total number of forced levels on a path, counting even depths beyond $T$. The area on which some path has $U_*\log 2\ge9L/8$ is bounded by
$$
                            \exp(C\log^2(2n)-9L/4).                \tag{7}
$$
Indeed repeat the counting with no jump weights or free rewards, multiplying by $4^{d-k}$ at each chart to cancel its area cost by (5). All choices of groups and heights now cost at most a polynomial per band. To see this, the dyadic label of any large band is $O(n)$ since $|D_t|\le4^n$ at its time $t$. The list index $q$ is at most $P$. The log scales of ordinary and inserted charts are $O(\log(2n))$ by the bound on $K_p$ there. For a large band with dyadic label $k_p$ one has $H_p\le(2k_p)^{1/16}$, so the enlarged log scales are $O(n)$ too. By (2) all heights are $O(n)$ and each group multiplicity is polynomial. Thus the integral of the largest $4^{U_*}$ over actual paths is at most $\exp(C\log^2(2n))$, proving (7).

## 5. Comparing lengths and completing the estimate

The forced depths for a fixed path depend on the radii and labels, independently of the grid. Outside (7), at least
$$
             3L/(8\log2)-1-(22/256)L
$$
levels below $T$ are free and have the supply of holes in §1. Thus for large $L$ at least one grid has $L/32$ deficient free ancestors. Since $L\le n\log4$, we have $2^H\le512m_*<2^{18}n/L$. Hence the extra exponent in (6) is at least $2^{-39} L^2/n$ for that grid. Sum (6) over the nine grids and use (2) and (7), then sum over the $O(n)$ unit intervals. This yields
$$
       e^{2L}m(E)
          \le C(2n)^C\exp(-2^{-39}L^2/n)
                       +\exp(C\log^2(2n)-L/4).
$$
The last term is at most $e^{-L/8}$ for large $n$ since $L\ge\sqrt{n\log(2n)}$.

On the annuli, $m(E_b)\gtrsim n^{-2}s_b^2\gtrsim n^{-2}e^{-2L}|A|^{-2}$. Summing gives (1) for the inverse parameter squares. The other two terms follow from $|\tau|\le Cn^4$ at every center, as in WeakSquare §10. This proves the stated estimate with $c=2^{-40}$.

## 6. What can be deleted

Given any fixed $B>0$, one can choose $K=K(B)$ so the sum of all three weights in (1) over $\log|D|\ge K\sqrt{n\log(2n)}$ is $O_B(n^{-B})$ at period $n$. Indeed sum the bound over $O(n)$ consecutive unit bands beginning at that threshold. For $B>1$ the deleted terms in the area formula are absolutely summable since $|b|\le2$, and the factor $1/\log N$ removes their total in the limit. For the remaining count use
$$
       e^{2K\sqrt{n\log(2n)}}\sum_{b:n}|D|^{-2}
                       \le \exp(O_K(\sqrt{n\log(2n)}))
$$
by WeakSquare (3).

The exponent constant in (1) alone does not specify a numerical value for $K(B)$, since we did not track the polynomial constants. One can take any slowly growing factor tending to infinity in place of $K$ if one accepts the corresponding factor in the counting exponent. For dyadic cutoffs the [root search](LocateCenters.md) allows a bounded transition in $\log|D|$. Thus the deletion can also be used when the cutoff must be implemented by a finite precision test.
