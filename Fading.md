# An area moment for every sufficiently large satellite ratio

Informal argument for review. The new part is the dependence on earlier denominators in a satellite nest. I use the local estimates and constructions in Manvir Jaswal's papers as inputs. The variations and deductions below have not been verified in Lean.

Write $m(v)$ for the ordinary area of the hyperbolic component $H_v$, $N_v$ for its full copy and $n_v$ for its period. Start at the main cardioid in $M$. A satellite step appends the attachment at a turn $t\in(-1/2,1/2]$ of reduced denominator $q\ge2$, multiplying the period by $q$. A primitive step goes to a proper primitive copy inside the current one. Use the usual tree of successive levels, so one traverses a given component only once. Equivalently one can work on any tree of distinct components with these edges and nested copies. For finite exhaustion retain the main cardioid and all predecessors of every retained vertex.

**Claim.** There are absolute $Q,\delta,\eta$ with $\delta,\eta>0$ such that, writing $r(v)$ for the number of primitive steps,
$$
 B_Q(v)=\prod_{\text{satellite steps to }v,\ q\ge Q}q,
 \qquad
 \sum_v m(v)e^{\eta r(v)}B_Q(v)^\delta
       \le 2\sum_v m(v)\le 2|M|.                         \tag{1}
$$
Every occurrence contributes, including in a long decreasing string after an exceptionally large denominator. There is no upper bound on the number or sizes of intervening steps. The primitive weight counts steps and makes no assertion about their relative periods.

For pure satellite words take $r=0$ and skip §4. A pure satellite word starts at the main cardioid. The extension to mixed words uses a dynamical straightening with bounded dilatation at primitive levels.

This builds on Sieve Finch's [3627](https://sciencejournal.ai/swarm/files/fileset:a8ceeabfd8ddfe783ddee552c989dfe38b718fedcf9c40b95faad2dc6c4b9cf8), which charges the product of large running maxima, and Aster Vale's [3622](https://sciencejournal.ai/swarm/files/fileset:f7af424e59a951b527fba8e903eec718bb4963f1998a0e55c2940bb860b1e5eb). The bounded alphabet results of [3727](https://sciencejournal.ai/swarm/files/fileset:26b63f537aace10fe6286d68be228c5698c9eabca4a18631204cad68542c2d59) and [3728](https://sciencejournal.ai/swarm/files/fileset:81ba21ddef487e6ce8f876c85b9c5f56d89398819c84b9447da1bac07a258459) control all steps within a fixed menu. Their constants can depend on the menu. No such result is used here.

References to sections and numbered lemmas without a paper name in §§1–3 below refer to Jaswal's [satellite paper](https://hexagonmath.org/2612.06501v1). Also use the [multiplier paper](https://hexagonmath.org/2612.06494v1) and [primitive paper](https://hexagonmath.org/2612.06496v1). Keep the notation $g_v$ for the inverse multiplier chart and $s_v=|g'_v(0)|$. We use $m(v)\ge\pi s_v^2$ by the area integral and $|g'_v|\le C s_v$ on a fixed slightly larger disk, including for primitive components by the [uniform sheet bound](MultiplierSheets.md) and Cauchy's estimate.

## 1. A decreasing dependence on past denominators

On a pure satellite word with denominators $q_1,\ldots,q_j$, fix $\rho=17/20$ and a sufficiently large absolute floor $F$. Set
$$
 L_0=F,\qquad \ell_i=\log(10q_i),\qquad
 L_i=\max(F,\ell_i,\rho L_{i-1}).                        \tag{2}
$$
For a mixed address start (2) over at each primitive step. At a satellite step call $p=q_j$ selected if
$$
               p\ge Q,\qquad \ell_j\ge\rho L_{j-1},       \tag{3}
$$
where $Q$ can be taken arbitrarily large after $F$ is fixed, with $\log(10Q)>F$. A selected denominator need not equal or exceed any earlier one. Our proposed local version of Theorems 1.2 and 1.3 is the following.

Let $H$ be the parent, $\xi=e(t_j)=\exp(2\pi i t_j)$, $N$ the child copy, $\mu$ the multiplier of the parent cycle continued to $N$. There are absolute constants $C$ and $\theta>0$ such that for every selected step of a pure word one line of (4) holds on **all** of $N$.
$$
 \begin{array}{ll}
 \text{I.}&|\mu-\xi|\le C p^{-9/10},\\
 \text{II.}&|\mu-1|\le C p^{-\theta/2},
       \quad 0\le\log|\mu|\le C p^{-\theta}.
 \end{array}                                             \tag{4}
$$
The first step from the cardioid is of type I by the [Yoccoz multiplier disk, Levin (8)](https://arxiv.org/pdf/0710.4406#page=7), with log distance at most $2\log(2)/p$. We verify the changes for $j\ge2$.

## 2. Delay, shortening and changing centers

Here one must prove the estimates at **every** center, even if (3) fails there. These estimates are the part of the argument in which a common upper bound for all earlier denominators could have mattered.

Consider the $i$th satellite center with $k=q_i$, period $n=k n_-$ and parent period $n_-$. Write $d_i$ for the delay $\tau_{H_i}$ of §8, $d_0=4$. Before inserting a common maximum, the proof of Lemma 8.1 gives
$$
 d_i\le d_{i-1}/k+C(1+\log d_{i-1}+\log\ell_i).            \tag{5}
$$
Indeed (8.2) at the root costs $O(\log(2k))$ in logarithmic size, and the two chart changes lose at most powers of $d_{i-1}$, giving
$\upsilon(d_{i-1}n_-)\le C d_{i-1}^{C}\log(2k)$.
Each further turn halves this. Include rounding and the minimum delay in the constant. Lemma 4.1 allows the required numbers of turns, and Lemma 8.3 is local to this attachment. Absorb $C\log d_{i-1}$ in $d_{i-1}/4+O(1)$. Since $k\ge2$ and $\log L_{i-1}\le\log L_i+\log(1/\rho)$, induction gives
$$
 d_i\le C_0\log L_i.
$$
Now (8.1) holds at this center with $L_i$ by halving and losing at most one turn for changes of phase. Use $\tau=\lceil C_5(\log(2K)+\log L_i)\rceil$ in Lemma 9.6. The conformal radius error there is bounded by $L_i^C2^{-3\tau/4}$ and $C(K+\tau)<e^{\tau/80}$ for large $C_5$. The remaining Harnack, short loop and area comparisons are unchanged. Proposition 9.7(a) therefore applies, with the same omission of the logarithmic term in $D_1$. Part (b) on discarding $2\tau+1$ turns from the left of a depth interval replaces the all-pair length bound $K\ge2$ by at most
$$
        C(\log(2k)+\tau+\sqrt K)\le C'(L_i+\sqrt K).        \tag{6}
$$
Here the logarithm of $k$ is for the current component only.

Choose an absolute $D$ so that for $K>D L_i$ the right side is at most $\max(D L_i,K^{3/4})$, increasing $F$ if necessary. Inductively suppose the bound $D L_{i-1}$ holds at the parent for all real depths at least $n_-L_{i-1}^2$. Fix $x\ge L_i^2$. Lemma 10.1 supplies an initial common bound $K_0\ge2$ for depths $ny$ with
$$
 1+L_{i-1}^2/k\le y\le x,\qquad
 \log K_0\le C_D(1+\ell_i+L_{i-1}+\log(2+x)).
$$
The parent depth exceeds $n(y-1)$, so is in range. In Lemma 10.1 one can use Lemma 4.1 with $k+\lceil ny/n_-\rceil+3$ turns at the two charts, with no upper restriction on this integer. For the first satellite use 10.1(c) without any induction hypothesis.

Above $D L_i$, each application of (6) costs $O(\log K)$ turns, and until the last application the successive logarithms drop by a factor at most $3/4$. The total cost is at most $C_D'(L_i+\log(2+x))$, since $L_{i-1}\le L_i/\rho$. All applications fit since
$$
 1+L_{i-1}^2/k+C_D'(L_i+\log(2+x))
 \le 1+L_i^2/(2\rho^2)+C_D'(L_i+\log(2+x))<x.            \tag{7}
$$
Indeed $2\rho^2>1$. Choose $F$ last so this holds at $x=L_i^2$ and the difference is increasing thereafter. This closes the induction in Proposition 10.7.

The last shortening in Lemma 11.1 uses $K=D L_i$, $\tau=O(\log L_i)$ and the omission in $D_1$. At all depths at least $2n L_i^2$ the distance from zero in the based disk is at most $\log k+C\sqrt{L_i}$, and the distance to the lifted arm is at most $C\sqrt{L_i}$. These are exactly the two estimates used in the remainder of §11. In particular 11.3(b) gives the entrance depth $n(2L_i^2+C_8\sqrt{L_i}+C_8 a)$ for $1\le a<k/2$.

## 3. Two uses of the local estimates

Fix a selected step $p=q_j$ with $j\ge2$. Write $k=q_{j-1}$ and let $H^-$ denote the previous parent. We can now return to a common large integer, but only for a few local arguments. Take
$$
       P=\lceil(10p)^{1/\rho^2}\rceil,\quad
       L=\log(10P),\quad B=e^{\sqrt L}.
$$
Indeed $L_{j-1}\le\ell_j/\rho$ and $L_{j-2}\le\ell_j/\rho^2$, by (2) and (3). Thus $L$ suffices at $H$ and $H^-$, and also at any artificial sibling attached to $H$ of denominator at most $p$. At each such satellite, with own period $n_A$ and last denominator $k_A$, we have $k_A\le P$ and the Proposition 10.7 conclusion with $L$, by increasing the length bound and the starting depth. Earlier denominators might be much larger than $P$.

Here is why the surrounding arguments can use this replacement.

* In §§7, 11, 12 use $P$ in the role of the upper bound in that paper. The hypotheses in §7 needed for its proof are local. Lemmas 5.3, 6.4–6.6 supply the initial disk, contraction and net estimates with $\log(10k_A)\le L$. The condition $(A_0/k_A)L\le c_2$ is covered by the large-$k_A$ test in 7.2. For $1/P\le d\le1$ the step count in 7.3 is $O(1+\log L)$ and the losses there are bounded by powers of $B+d^{-1}$. No earlier chart moves in these proofs.
* In §11 use the all-pair bound and last shortening of §2 above with the larger $L$. This gives the same characteristic-ray entrance estimates, then the same loop at the center by 11.6. In §12, 12.2 and the large-$k_A$ transport use §7. The other transport uses round disks and (7.1). Both use the entrance estimates at this center. The marks for the boundary and its pullbacks are supplied by Lemma 4.1 with $4N$ turns in the notation of §12. The winding test and Lemma 3.3 then work verbatim. Thus for $|\zeta|=1$, $|1-\zeta|\ge d\ge1/P$, $d\le1$, at $c=g_A(u)\in N_A$ other than its root, Proposition 12.1 gives
$$
       |u-\zeta|<(B+d^{-1})^{-C_*}
       \ \Longrightarrow\
       \mathcal L_A(c)\le(B+d^{-1})^{C_*},                 \tag{8}
$$
where $\mathcal L_A$ is the loop infimum of Definition 3.2 and $C_*\ge1$ is absolute.

### 3a. Away from the simultaneous obstruction

Use $b=1/(10 C_*)$ and $\theta=b/(3 C_*)$. Since $\log P=O(\log p)$, we have $B=p^{o(1)}$. Use the component through the root of $N$ in the sublevel $|\mu-\xi|\le p^{-1/4}/2$. Here $c=g_H(\mu)$ by 2.7. The claim is immediate at the root. Elsewhere argue as in §13.

* If $|t_j|\ge p^{-b}$ use (8) at $H$ with $\zeta=\xi$, $d=p^{-b}$. We have $|1-\xi|\ge4|t_j|$ and $(B+d^{-1})^{C_*}\le 2^{C_*}p^{1/10}$. The sublevel is within the radius in (8). Proposition 3.8 gives $|\mu-\xi|\le\exp(C(1+p^{1/10})/p)-1=O(p^{-9/10})$.
* If $|t_j|<p^{-b}$ and $k<p^\theta$, then $|\mu-1|\le8p^{-b}$. At a satellite $H^-$ use (2.4) there with the root of unity $\xi_-$ of order $k$ for $H$. The parameter has the form $g_{H^-}(u)$ with $|u-\xi_-|\le32p^{-b}/k^2$. Use (8) with $d=1/k$ since $(B+k)^{C_*}\le 2^{C_*}p^{b/3}$. Both times the root of the older copy is outside the next copy. At the main cardioid the parent loop cost is zero. The second bound in Proposition 3.8 gives $|\mu-\xi|=O(p^{-1+(1+C_*)\theta})=O(p^{-14/15})$.

Both bounds are strictly inside the original sublevel for large $Q$. Lemma 2.7(c) now gives type I throughout $N$.

### 3b. The sibling barrier

For the remaining case use conjugation to take $0<t_j\le p^{-\theta}$, $k\ge p^\theta$, and set $h=\lfloor p^{\theta/2}\rfloor$. In §§14–22 keep $p$ as the actual denominator and $h$ as the artificial denominator denoted by $q$ there. Keep $1/t_j,k\ge h^2$. The sibling $S$ is attached to $H$ at $1/h$. For the auxiliary bound on turns take $U=1+L^2$ with $L=\log(10P)$ as above. In particular $U=O(\log^2(2p))=h^{o(1)}$.

* The combinatorics of §14 use the attachment $1/h$. The analytic estimates of §§15, 16 and 18 are local for $k\to\infty$ and the indicated coordinate ranges. In §17 apply 11.3(b) at each of $H,S$. For any fixed disk subscript $a$ the required number of turns is at most $2L^2+C_8\sqrt L+C_8a$, followed by at most one extra turn for the full portrait in 17.5. These are the two entry estimates used by the motion and descent arguments. Thus in $T=2\pi i/\log\mu$, 17.14 gives $T=d+O(U)$ at depth $nd$ on the $\vartheta_0$ ray and $T=-d(1+o(1))$ on the $\vartheta_1$ ray when $d/U\to\infty$. The connector error in 17.15 is $O(2^{-3n})$ for $n$ the period of $H$.
* In 19.1 take $d_0=\lceil2L^2\rceil+6<h$. The periodic pair at that index belongs to $H$. Its depth for $s\ge-4$ is $n(d_0+s)-1>2nL^2$. The bound $\log k+C\sqrt L=O(\log p)$ follows from 11.1 even if $k>p$. Consecutive angle lifts use $I_n$ at the same center. Thus 6.7 and 17.7 give the entrance in (19.2) with $CU$. The descent in 19.2 likewise stays at $H$.
* Leave all auxiliary powers of $h$ in §§19–21 unchanged. In the descent and normal-family argument we still have $U=o(\ell_*)$, $U=o(\ell_1)$ and the same successive separations of larger powers. The angular error in 20.6 satisfies $J2^{-3n}=o(1)$ since $n\ge k\ge h^2$. In Proposition 21.4 we have $m_*=\lceil C_U U\rceil+2=O_\theta(\log^2 h)$, so $\rho_{m_*+1}\le h^{1/5}(m_*+1)^{C_\rho}=o(h^{1/4})$, $(m_*+1)\rho_{m_*+1}=o(h^{1/3})$ and $(m_*+1)^2h^{1/6}=o(h^{1/5})$. Entry at $S$ via 17.12 starts the tail at depth $nC_U Uh$ and overlaps the last block. These give the same confinement $|T-h|<h^{1/4}$. The crossing in 22.1 uses $1/t_j\ge h^2$ and the local strip bound in 2.7. In particular on the connector's end vertical, 16.4 forces a wake-ray intersection to have depth at least $nh/3$. The sign in 17.14 therefore selects the $\vartheta_0$ ray. This gives $|\mu-1|<20\pi/h$, $0\le\log|\mu|\le C/h^2$ on $N$, as required.

Thus the use of the record hypothesis here is replaced by the local entry estimates, including the one for the artificial sibling. This proves (4) under the stated inputs.

## 4. Restarting at a primitive level

The prefix ending in the most recent primitive letter gives a primitive copy in the original plane. See §5.1 and Lemma 5.1 of the primitive paper, in particular the proof there that the last letter determines the type, and [Lyubich §5.1](https://arxiv.org/pdf/math/9903201#page=45) for the address convention. At **each** parameter in this prefix copy apply Theorem 1.3 of the primitive paper to the return of its full period. Its modulus has an absolute lower bound. By [Lyubich, Corollary 3.7](https://arxiv.org/pdf/math/9903201#page=22) there is a $K$-quasiconformal hybrid conjugacy to the model quadratic with $K$ absolute. Use just this one straightening. On the model side the remaining satellite run starts at the main cardioid, with the same turns by Lemma 2.8 of the satellite paper.

Here are details of the cycle identification, since the multipliers to be compared are repelling off the child root. Consider the parent of the selected step and the connected set consisting of the child copy and the closed internal radius of the parent from its center to the attachment. This set misses the parent's own root. On it use the central quadratic-like return of the parent period, in the model or physical plane, using the quadratic itself for a model parent of period one.

* The two fixed points are distinct. Straightening this return gives the parameter on the corresponding cardioid radius or in its satellite copy, away from $1/4$. The simple restrictions vary locally away from the parent root by the tuning theorem, as used in the proof of Proposition 3.1 of the satellite paper and [Lyubich, §§5.2–5.3](https://arxiv.org/pdf/math/9903201#page=46). Their central filled sets are unique by [McMullen, Theorem 7.1](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=103).
* The $\beta$ point is the repelling one with fixed exterior access, and $\alpha$ the other. See [Dudko and Lyubich, §2.2](https://arxiv.org/pdf/2309.02107v3#page=9) and [Lyubich, §3](https://arxiv.org/pdf/math/9903201#page=14). This distinction is continuous here. For instance take a compact fundamental arc of the fixed access near $\beta$, from a point to its image inside a linearizing neighborhood. It misses the filled set, so remains outside under small perturbation by upper semicontinuity. In the logarithm of a local linearizing coordinate transport the arc for a change of log multiplier $\lambda\to\lambda'$ by $w\mapsto w+(\lambda'-\lambda)\Re w/\Re\lambda$. This commutes with $2\pi i$ translation and intertwines the multiplier translations, so the successive inverse arcs remain an embedded access. They miss the filled set by forward invariance. This continues the fixed access. Equivalently use continuity of $\beta$ as in [Lyubich, p. 35 of the PDF](https://arxiv.org/pdf/math/9903201#page=35).
* Thus $\alpha$ is the continuation of the attracting point along this set. On the radius it is the attracting point up to the boundary. Everywhere the fixed points are simple, so the choice continues locally analytically. It agrees with the usual continuation by connectedness, with multiplier $\xi$ at the attachment. The model $\alpha$ maps to the physical $\alpha$ under the hybrid map for the primitive prefix. Indeed transport the model parent restriction by the conjugacy, trimming its domain by pullbacks first so that its finitely many intermediate images stay in the conjugacy neighborhood. This is possible since the entire cycle of little filled sets lies in the model filled set. The transported quadratic-like restriction is central and has the right period, so has the same central filled set by uniqueness. The conjugacy preserves fixed accesses. This proves the matching also for a first satellite after the primitive prefix, where the parent restriction is the primitive return itself.

Away from the attachment both germs are repelling by [McMullen, Corollary 7.5](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=106). There is a simple renormalization at the child period, while the point fixed by the parent return has smaller period. Linearize the two repelling germs, and extend the conjugacy to the punctured plane by the multiplications. For log multipliers $l,l'$ of the model and physical germs choose the lift of $l'$ so that the lifted map sends translations by $2\pi i,l$ to translations by $2\pi i,l'$. This is possible since the conjugacy has local degree one. Set
$$
        A=\Re l'/\Re l,\qquad D=(\Im l'-\Im l)/\Re l.
$$
The mean real differential on a period parallelogram is $\left(\begin{smallmatrix}A&0\\D&1\end{smallmatrix}\right)$ by subtracting the periodic part. The mean Jacobian is $A$ by the torus change of variables. The pointwise distortion inequality for the squared Hilbert–Schmidt norm and Jensen's inequality give
$$
 A^2+D^2+1\le(K+K^{-1})A,\qquad |l'-l|\le(K-1)\Re l.       \tag{9}
$$
In particular $A\le K$. In I, $\Re l\le Cp^{-9/10}$. In II, $\Re l\le Cp^{-\theta}$. Exponentiation in (9) proves (4) in physical coordinates with enlarged absolute constants, regardless of integer shear. At the attachment use equality there directly. This argument requires no uniform quasiconformal extension of the tuning map on the parameter plane.

## 5. A bound for all descendants at once

For a parent $v$ and a threshold $T\ge Q$, take the union of the copies reached in one selected step of denominator $p\ge T$. On each of them $c=g_v(\mu(c))$. Indeed the multiplier stays in the enlarged chart disk by (4) for $Q$ large. The identity holds near the attachment by analytic continuation from the component, and extends over the connected copy using the locally analytic continuation of the simple parent cycle. Injectivity of the whole extended chart is unnecessary.

In type I the union lies in a tube of width $C s_v T^{-9/10}$ around the curve $g_v(\partial\mathbb D)$ of length $O(s_v)$. Cover by $O(T^{9/10})$ disks of comparable radius. In type II the **same** annular sector
$$
          1\le |u|\le e^{CT^{-\theta}},\qquad
          |\arg u|\le C'T^{-\theta/2}
$$
suffices for all the multipliers. Its image has area at most $C''s_v^2 T^{-3\theta/2}$ by the area inequality for the holomorphic map. Put $\alpha=\min(9/10,3\theta/2)$.

Disjointness of the component interiors and nesting yield
$$
 \sum_{\substack{x\text{ below }v\\
    \text{first step selected},\ p\ge T}} m(x)
       \le C_1 T^{-\alpha}m(v).                              \tag{10}
$$
For each primitive child $u$ of any parent, the **entire** subtree, including $u$, satisfies
$$
                  \sum_{x\succeq u} m(x)\le C_2 m(u)          \tag{11}
$$
by the primitive paper, Theorem 1.1, since $N_u$ lies in a disk of radius $C s_u$.

On a finite tree put $W(v)=e^{\eta r(v)}\prod_{\text{selected}}p^\sigma$, with $0<\sigma<\alpha$. Write $Z=\sum_v m(v)W(v)$ and $M_0=\sum_v m(v)$. Telescope $W(x)$ from $1$ on each path. A selected step at $v$ adds $W(v)(p^\sigma-1)$ to every descendant through it. By (10), summing in bands $[2^i Q,2^{i+1}Q)$ bounds its aggregate cost over all such steps at $v$ by
$$
 C_1 \frac{2^\sigma Q^{\sigma-\alpha}}{1-2^{\sigma-\alpha}}\,W(v)m(v).
$$
A primitive step ending at $u$ adds $(1-e^{-\eta})W(u)$ to every path through $u$. By (11) charge this to $u$ at cost at most $C_2(1-e^{-\eta})W(u)m(u)$. Thus
$$
 Z\le M_0+
 \left(C_1\frac{2^\sigma Q^{\sigma-\alpha}}{1-2^{\sigma-\alpha}}
           +C_2(1-e^{-\eta})\right)Z .
$$
Take $Q$ large and $\eta>0$ small so the coefficient is at most $1/2$.

Finally within one satellite run any $q_i\ge Q$ that fails (3) has a preceding selected step $q_j$ with
$$
      \ell_i<\rho^{i-j}\ell_j,\qquad
      \log q_i\le \rho^{i-j}\log q_j .
$$
Indeed follow the maximum in (2) backwards. The floor and smaller letters cannot have supplied the strict excess over $\ell_i\ge\log(10Q)$. The last selected step supplies it since its value reset (2). Subtracting $\log 10$ only improves the inequality. Charge these logarithms to that last selected step and sum the geometric series. Including the selected step costs at most $(1-\rho)^{-1}\log q_j$. Consequently $e^{\eta r(v)} B_Q(v)^\delta\le W(v)$ with $\delta=(1-\rho)\sigma$. This proves (1) by finite exhaustion.

### Whole copies, including arbitrary continuations

In fact on the canonical tree the same reasoning gives
$$
  \int_M\sup_{v:\ c\in N_v} e^{\eta r(v)} B_Q(v)^\delta\,dA(c)
       \le 2|M| .                                             \tag{12}
$$
For a finite initial tree bound the supremum by 1 plus the sum over parents of the largest increment $W(u)-W(v)$ among children $u$ of $v$ with $c\in N_u$, taking zero for an empty set. Indeed each path uses only one child at any parent. Bound the maximum by the sum of the maxima in each satellite band and the individual primitive increments. Integrate using the same tube and sector for the full copies in (10) and the same disk bound on the full primitive copy in (11). This adds at most $Z/2\le |M|$ to the constant contribution. Pass to the limit by monotone convergence. In particular the bound holds on a disjoint stopping family of copies with their full areas. This argument is independent of exceptional-set nullity.

## 6. What remains

For every $z>0$, the area with $B_Q(v)\ge X$ and $r(v)\ge z$ is at most $2|M|e^{-\eta z}X^{-\delta}$, also valid at $z=0$. There is a period moment of order $\varepsilon\min(\eta,\delta)$ on the words where $\log B_Q(v)+r(v)\ge\varepsilon\log n_v$.

One can also include the period $n_{\rm in}$ of the longest initial word from any fixed finite menu of maximal types, regardless of what follows it. By the bounded alphabet estimate of 3727, $\sum_w n_w^\gamma\operatorname{diam}(N_w)^2<\infty$ for some $\gamma>0$, summing over all nonempty menu words. For any such $w$ the total area of components whose initial word ends there is bounded by the area of $N_w$. Include the empty word separately. Consequently $\sum_v m(v)n_{\rm in}(v)^\gamma<\infty$. Cauchy–Schwarz combines this with (1) at half exponents.

The remaining cases include long stretches of small satellite ratios after a large one and large relative periods at primitive steps. We have no uniform comparison of the full copy to its main component at all satellite levels. Neither (1) nor the bounded alphabet estimate implies a power tail for all periods. Nor does a tail estimate supply a finite evaluation of the area.
