# Polynomial lower bound for every derivative landing on the critical point

Informal proof for review, 29 December 2026. This is a mathematical argument using two existing Lean results, the local cubic bound and subquadratic packing. The argument combining them has not been formalized. We use it to estimate [transversality at the centers and in the exterior](ReciprocalBounds.md).

**Theorem.** Let $f(z)=z^2+c$ have no attracting cycle of period at most $N\ge1$. If $1\le q\le N$, $|x|\le4$, $f^q(x)=0$ and $f^i(x)\ne0$ for $0\le i<q$, then for an absolute $C$
$$
                     |(f^q)'(x)|\ge (N+1)^{-C}.                     \tag{1}
$$
In particular, let $z_j=f^j(0)$, $D_j=\prod_{l=1}^j 2z_l$ and $D_0=1$. At any center of exact period $n$ this gives
$$
 \boxed{\displaystyle
              |D_{n-1}/D_i|\ge n^{-C}\qquad (0\le i<n).}          \tag{2}
$$
Take $N=n-1$, $x=z_{i+1}$ and $q=n-i-1$. The empty case is immediate. The center has no shorter attracting cycle since every finite attracting cycle attracts a finite critical point.

The mechanism uses only $O(\log(N+1))$ exceptional dyadic scales. At every other radius $r$, any orbit first entering the radius-$r$ disk lifts a disk about the endpoint of radius much greater than $r$. Koebe bounds the loss by the gap to the preceding good scale. The polynomial exponent here is absolute but potentially very large.

## 1. Inputs and an elementary collision estimate

I use the following two quantitative results already in the project.

* [Cubic, local bound](Cubic.md#a-local-cubic-bound-in-units-of-the-first-return-time), Lean theorem [LocalCubic.returns](MandelbrotArea/LocalCubicReturn.lean). For $1\le j\le N$, if $|z_l|\ge16|z_j|$ for $1\le l<m$, where $1\le m\le j$, then
$$
                       |D_j|\ge 2^{-12}(m/j)^3.                   \tag{3}
$$
* [Packing](Packing.md#the-two-packing-estimates), Lean theorem [Univalent.Packing.packing](MandelbrotArea/SheetPacking.lean). Let $F_i$ be a finite ordered family of univalent maps of the unit disk omitting zero and every earlier $F_j(0)$, with $|F_i(0)|\le2$. Suppose $W_i\ge0$ and for each $i$ there is $t_i\ge1$ with
$$
 |F_i((t_i-1)/(t_i+1))|\ge\max(40,2W_i t_i^2).
$$
Then for absolute $1<p<2$ and $C_0$ one has $\sum W_i^p\le C_0$.

Here and below $\mathbb D$ denotes the open unit disk. I also use the elementary round cut in Packing, described in §4. No multiplier estimate or infinite-time dynamical assumption is needed.

**Collision estimate.** If $1\le h\le N$ and $f^h$ is univalent on $B(c,d)$, it cannot carry a point of $B(c,d/256)$ into $B(c,d/256)$. Indeed it omits $c$ there, because a preimage of $c$ is critical for $f^h$. At such an input $w$, the derivative has modulus at most $4(d/256)/(d/2)=1/32$ by Koebe quarter on $B(w,d/2)$. The growth theorem on the concentric half disk then places its image inside $B(c,d/256+d/32)$, relatively compact in $B(w,d/4)$. This gives a forbidden attracting fixed point of $f^h$. In particular univalence of $f^i$ on $B(c,d)$, $i\le N$, implies
$$
                   |z_l|\ge\sqrt d/16\qquad(1\le l\le i),          \tag{4}
$$
since all shorter iterates are univalent there and $f^l(c)=c+z_l^2$.

## 2. Two exceptional sets of scales

Fix $K=1024$, $A=16(K+1)$, and radii $r_k=2^{2-k}$, $k\ge0$. Define the nondecreasing integers
$$
 m_k=\min\big(\{1\le j\le N: |z_j|\le A r_k\}\cup\{N+1\}\big).
$$
Choose $0<\theta<1$ with $1/p+\theta/2>1$, possible by $p<2$, and choose $\delta>0$ so small that
$$
                      \kappa=1-\theta-3\delta\theta/2>0.           \tag{5}
$$
Call $k$ regular if
$$
                m_{k+h}\le 2^{\delta h}m_k\quad(h=1,2,\ldots).
                                                                    \tag{6}
$$
There are at most $\delta^{-1}\log_2(N+1)$ irregular indices. Indeed take the first irregular $k$, choose a witnessing $h$ and cover the integer interval $[k,k+h)$. Repeat from the first uncovered irregular index. The intervals are disjoint and $h$ costs more than $\delta h$ in the total increase of $\log_2 m$.

The second exceptional set, for fixed small constants $\eta,\sigma>0$ selected later, consists of the indices admitting some $1\le j\le N$ with
$$
 \eta r_k\le |z_j|\le(K+1)r_k,\qquad
        f^{j-1}\ \text{univalent on } B(c,\sigma r_k^2/4).        \tag{7}
$$
There are $O_{\eta,\sigma}(\log(N+1))$ of these. Choose $H$ so large that $(K+1)2^{-H}<\min(\eta,\sqrt\sigma/32)$. In each residue class modulo $H$, choose one witness per exceptional index. Their times increase strictly by (4) at the earlier witness and the lower distance in (7), which rules out equality. For three successive witnesses $j_1<j_2<j_3$, if $j_3-j_2<j_1$ the iterate of that difference is univalent on the first disk, and carries $c+z_{j_2}^2$ to $c+z_{j_3}^2$. Both lie in its concentric $1/256$ disk. This contradicts the collision estimate. Thus $j_3\ge j_2+j_1$ and the count follows from Fibonacci growth.

A **good index** is regular and fails (7). We will choose $\sigma$ first, then $\eta$ depending on it. The total number of other indices is $O(\log(N+1))$.

## 3. The key estimate at a cut

Fix a regular $k$, abbreviate $r=r_k$, and consider a univalent chart $g:\mathbb D\to\mathbb C$ such that $h=f^i\circ g$ is univalent with image inside $B(y,Kr)$, $|y|\le r$, and $0\le i<N$. Suppose $g(v)=c$ at $v\in\mathbb D$. Write
$$
         a=1-|v|,\qquad S=a|g'(v)|,\qquad T=a|h'(v)|/r,
                          \qquad j=i+1.
$$
Then
$$
 |z_j|\le(K+1)r,\qquad T=|D_i|S/r\le 2K,
       \qquad f^i\text{ univalent on }B(c,S/4).                   \tag{8}
$$
Indeed $h(v)=z_j$, the derivative bound follows from Schwarz-Pick, and the last assertion is Koebe quarter. In particular $m_k\le j\le N$. Use (4) with $d=S/4$. For the least $b\ge0$ with $A r 2^{-b}<\sqrt S/32$ we have $m_{k+b}\ge i+1=j$, where the sentinel $N+1$ is harmless. Consequently
$$
        j/m_k\le 2^{\delta b}\le C_1\max(1,r/\sqrt S)^\delta .
$$
Apply (3) with $m=m_k$, using $A=16(K+1)$. Since $|D_j|=2|z_j||D_i|$, we obtain
$$
       |D_j|\ge c_1\min(1,S/r^2)^{3\delta/2},\qquad
       \frac1{r|D_i|}\le C_2\max(1,r^2/S)^{3\delta/2}.             \tag{9}
$$
All constants here are independent of $\eta,\sigma$. In particular, if $S\ge\sigma r^2$ for $0<\sigma<1$, (8) gives $|D_i|\le 2K/(\sigma r)$, so
$$
                     |z_j|\ge c_1\sigma^{1+3\delta/2}r/(4K).
$$
Choose $\eta$ smaller than that coefficient after fixing $\sigma$. This would give a witness in (7). Hence at every good index,
$$
                           S<\sigma r^2.                           \tag{10}
$$
The lower threshold in (7) is important. A single near miss to zero could otherwise count as a witness at many unrelated large scales.


## 4. Lifting the first entry

Fix a good index and a segment $x_0,\ldots,x_q$ with $x_{l+1}=f(x_l)$,
$$
       1\le q\le N,\qquad |x_l|\ge r\ (0\le l<q),\qquad
                                  |x_q|=|y|\le r.
$$
We show that $f^q$ admits a univalent inverse taking $y$ to $x_0$ on a disk about $y$ of radius $Kr/8$. In fact we will construct univalent maps $g_i,h_i$ of $\mathbb D$, $0\le i\le q$, with
$$
 f^i\circ g_i=h_i,\qquad g_i(0)=x_{q-i},\qquad h_i(0)=y,\qquad
        h_i(\mathbb D)\subset B(y,Kr),\qquad |h_i'(0)|\ge Kr/2.     \tag{11}
$$
Take $g_0=h_0=y+Kr\,z$. At $i<q$ we have
$$
                         |g_i(0)-c|=|x_{q-i-1}|^2\ge r^2.          \tag{12}
$$
If $g_i$ omits $c$, lift through $f$ by the analytic square root with prescribed sign at zero, keeping $h_i$ unchanged. Otherwise let $v_i=g_i^{-1}(c)$ and use $a_i,S_i,T_i$ of §3. For $\sigma<1/100$ we must have $|v_i|\ge1/2$, since at smaller radius the Koebe growth and derivative bounds give $|g_i(0)-c|\le2|g_i'(0)|$ and $S_i\ge(2/27)|g_i'(0)|$, contradicting (10) and (12).

Use the round cut of [Packing](Packing.md#the-two-packing-estimates). There is a univalent $\phi:\mathbb D\to\mathbb D$ fixing zero, omitting $B(v_i,a_i/8)$, with
$$
             |\phi'(0)|=(1-a_i^2)/(1+a_i^2)\ge 1-2a_i^2 .
$$
This follows, for example, from the explicit map in [RoundCut](MandelbrotArea/RoundCut.lean). Replace $h_{i+1}=h_i\circ\phi$ and lift $g_i\circ\phi$ through $f$, again choosing the required sign. All properties except the derivative bound persist. The target charts are nested, and at a cut the image loses the disk of radius $a_i|h_i'(v_i)|/32$ about $h_i(v_i)$ by Koebe quarter. Hence over any finite run of cuts
$$
                           \sum_i T_i^2\le32^2 K^2.                \tag{13}
$$

### The earlier marks must actually map to zero

Here $y$ need not be zero. The packing estimate requires a change of centers in the source charts. As long as (11) holds before a cut, $h_i$ has a preimage $u_i$ of **zero** with $|u_i|\le1/64$. Indeed the lower growth theorem at $1/64$ gives a disk of radius larger than $r$ around $y$. By (12), $|v_i|\ge1/2$ and the two growth bounds for $g_i$,
$$
                         |g_i(u_i)-c|\ge r^2/2.
$$
For example $|g_i(0)-c|\ge(2/9)|g_i'(0)|$ and $|g_i(u_i)-g_i(0)|\le(64/63^2)|g_i'(0)|$.

Let $\alpha_i$ be the disk automorphism $(u_i+z)/(1+\overline{u_i}z)$, $G_i=g_i\circ\alpha_i$ and $v_i'=\alpha_i^{-1}(v_i)$. Put
$$
             F_i(z)=\frac{r^2}{G_i(v_i' z)-c}.
$$
These are univalent, omit zero and have $|F_i(0)|\le2$. For an earlier cut $l<i$ the point $g_l(u_l)$ satisfies $f^l(g_l(u_l))=0$, so it is critical for $f^i$. It cannot belong to $g_i(\mathbb D)$ where $f^i$ is univalent. Consequently $F_i$ omits $F_l(0)$ as required.

Write $b_i=|v_i'|$ and $t_i=(1+b_i)/(1-b_i)$. Then $1-b_i\asymp a_i$, and
$$
            (1-b_i^2)|G_i'(v_i')|
                         =(1-|v_i|^2)|g_i'(v_i)|\le2 S_i.
$$
The pseudohyperbolic distance between $v_i'$ and $b_i v_i'$ equals $b_i/(1+b_i+b_i^2)\le1/3$. Growth after a disk automorphism thus gives
$$
           |G_i(b_i v_i')-c|\le(3/2)S_i,\qquad
           |F_i((t_i-1)/(t_i+1))|\ge 2r^2/(3S_i).
$$
Choosing $\sigma$ small enough makes the last expression greater than 40. Since $t_i\lesssim1/a_i$, the first packing estimate with weights a fixed small constant times $W_i=a_i^2r^2/S_i$ gives
$$
                          \sum_i W_i^p\le C_3.                     \tag{14}
$$
The constant is absolute, independent of $\sigma$. Centering at $x_{q-i}$ without the automorphism would not yield the required omitted earlier points when $y\ne0$.

### Interpolation of the two budgets

We have the exact identities
$$
             a_i^2 = W_i S_i/r^2 = W_i T_i/(r |D_i|).
$$
Use powers $1-\theta$ and $\theta$ of the two representations, respectively. By (9), (10) and (5),
$$
        a_i^2\le C_4 W_i T_i^\theta
           (S_i/r^2)^{1-\theta-3\delta\theta/2}
                    \le C_4\sigma^\kappa W_i T_i^\theta.
$$
Since $\theta p/(p-1)>2$, Hölder and the inclusion of $\ell^2$ in that higher exponent space give
$$
       \sum_i a_i^2
          \le C_4\sigma^\kappa
                    \left(\sum_i W_i^p\right)^{1/p}
                    \left(\sum_i T_i^2\right)^{\theta/2}
          \le C_5\sigma^\kappa.                                    \tag{15}
$$
Choose $\sigma$ small enough for all preceding requirements and $C_5\sigma^\kappa<1/8$, then $\eta$ as in §3. The bounds apply to any partial run including a putative first cut violating (11), since they need the derivative bound only on the charts **before** those cuts. But the retained factor is at least $1-2\sum a_i^2>3/4$. Thus (11) holds throughout. Koebe quarter at $h_q$ supplies the claimed inverse disk.

In fact we directly have
$$
                |(f^q)'(x_0)| = |h_q'(0)|/|g_q'(0)|
                          \ge \frac{Kr}{8 |x_0|}.                  \tag{16}
$$
Indeed $g_q$ omits zero because $q\ge1$ and $f^q$ is univalent on its image. Therefore $|g_q'(0)|\le4|x_0|$. The strict inequality $p<2$ was essential in (5) and (15).

## 5. Multiplying the first-entry estimates

List the good indices $k_1<k_2<\cdots$. For the orbit in (1) let $t_j$ be its first time with $|f^{t_j}(x)|\le r_{k_j}$. These times exist and eventually equal $q$. Set $t_0=0$, $k_0=0$ as a reference, so the starting modulus is at most $r_{k_0}=4$ even when 0 is an exceptional index. Coincidence of $k_1,k_0$ is harmless.

Whenever $t_j>t_{j-1}$, apply (16) to the segment from $t_{j-1}$ to $t_j$. It has all intermediate moduli larger than $r_{k_j}$, including its starting point. Hence the modulus of its derivative is at least
$$
   (K/8)\,2^{-(k_j-k_{j-1})}
       \ \ge\ 2^{-\max(0,k_j-k_{j-1}-1)} .
$$
When the times coincide the same final bound holds for the empty segment. The summed exponents count at most the total number of exceptional indices. This proves (1), hence (2).

## 6. Scope and a useful reformulation

Only the local cubic bound, ordered packing, round cuts and univalence estimates enter. In terms of the conformal radii $r_i^{\rm bas}$ at the points of the immediate basin cycle of an exact center, $r_{i+1}^{\rm bas}=|2z_i|r_i^{\rm bas}$ for $1\le i<n$, with cyclic indexing. Thus (2) also gives $r_i^{\rm bas}\le n^C r_0^{\rm bas}$ at every point of that cycle. Combining (2) with the prefix bound immediately gives an upper bound $n^{C+3}|D_{n-1}|$ for the modulus of each subproduct of $D_{n-1}$. This is a uniform polynomial strengthening of the suffix input to the localization argument. It supplies no closed scalar value for the area by itself.


## 7. Polynomial inverse-derivative mass at every exponent greater than two

The construction gives a stronger answer over the entire inverse tree, even when the allowed depths grow. For each fixed $\beta>2$ there is $C_\beta$ independent of $c,N$ such that under the hypotheses on $f$ in (1),
$$
 \boxed{\displaystyle
   \sum_{q=0}^N\ \sum_{\substack{f^q(x)=0\\ |x|\le4}}
                |(f^q)'(x)|^{-\beta}
                       \ \le\ (N+1)^{C_\beta}.}                  \tag{17}
$$
Each inverse is simple, for an earlier hit of zero would give a forbidden periodic critical point. Distinct depths cannot count the same point. At centers the radius restriction is automatic. This does not include the exponent two.

### 7.1 How many scales fail a variable width?

Repeat §§2–4 with $K=2^L$, $L\ge10$, retaining the same $p,\theta,\delta$ independent of $L$. The exceptional count is now at most
$$
                            C L\log(N+1).                          \tag{18}
$$
Indeed the irregular count is unchanged for the new $A=16(K+1)$. The cost in (9) is at most polynomial in $K$: the least $b$ used there satisfies $2^{\delta b}\le C K^\delta\max(1,r/\sqrt S)^\delta$. We can take $c_1=c_* K^{-3\delta}$ and $C_2=C_*K^{1+3\delta}$. The automorphism and packing constants in (14) are independent of $K$, and (13) only costs $K^2$. Thus $C_5$ in (15) grows at most polynomially in $K$, and both $\sigma$ and $\eta$ can be chosen to be fixed constants times fixed negative powers of $K$. The spacing $H$ needed for (7) is then $O(\log K)$, proving (18).

Let $\mathcal G$ be the good indices for $L=10$. For $k\in\mathcal G$ let $L_k$ be the largest $L\ge10$ at which $k$ is good for the corresponding choice above, or $+\infty$ if unbounded. With $K_k=2^{L_k}$, the estimate (18) implies for every $\gamma>0$
$$
                     \sum_{k\in\mathcal G} K_k^{-\gamma}
                                      \le C_\gamma\log(N+1).        \tag{19}
$$
Indeed each level set $L_k=L$ is contained in the exceptional set at $L+1$, so summation against $2^{-L\gamma}$ works. No nesting of the good sets is required. A first entry of positive length at $k$ precludes $L_k=\infty$ by (16).

### 7.2 A square budget for one first entry, uniformly over its length

Fix $0<r\le R$, a good scale $r$ of width $K$, and a target $|y|\le r$. Sum over all segments of positive length $1\le l\le N$ starting at $x$ with $|x|\le R$, ending at $y$ and having $|f^i(x)|>r$ for $0\le i<l$. Then
$$
                \sum_{l,x}|(f^l)'(x)|^{-2}\le C_6(R/r)^2.         \tag{20}
$$
To see this, the inverse $F$ of each such segment on $B(y,Kr/8)$ from §4 has intermediate inverse maps $f^i\circ F$, $i<l$, univalent and omitting zero. For each of those maps $G$, quarter and upper growth at $y$ give
$$
       |G(w)-G(y)|\le 4|G(y)|\,v/(1-v)^2,
                \qquad v=|w-y|/(Kr/8).
$$
For $|w|<r/4$ and $K\ge1024$ the right side is less than $|G(y)|/2$. Therefore $F(B(0,r/4))$ lies inside $B(0,2R)$ and all its points have first entrance to $B(0,r/2)$ precisely at time $l$. These images are disjoint across distinct lengths. At the same length they are disjoint by uniqueness of the inverse branch, since a shared point would identify the corresponding target and then the inverse germs on the common disk. Each image has area at least $c\, r^2 |F'(y)|^2$ by Koebe distortion and area change of variables. This proves (20). With (16) we obtain
$$
    \sum_{l,x}|(f^l)'(x)|^{-\beta}
          \le C_6\,8^{\beta-2}K^{-(\beta-2)}(R/r)^\beta.            \tag{21}
$$

### 7.3 Multiplying the budgets

For each path landing at zero record its first-entry times at the indices of $\mathcal G$ as in §5. A finite list of good scales suffices simultaneously for all paths through depth $N$, since there are finitely many such paths. Recover paths backwards starting at zero. At each successive inverse stage the continuation can be empty with weight at most 1, or a positive-length first-entry segment covered by (21). Discarding compatibility and total-length constraints only overcounts nonnegative weights. For $R=r_{k_{j-1}}$ and $r=r_{k_j}$ the cost of stage $j$ is at most
$$
     1+C_\beta' K_{k_j}^{-(\beta-2)} 2^{\beta(k_j-k_{j-1})}
       \le 2^{\beta\max(0,k_j-k_{j-1}-1)}
             (1+2^\beta C_\beta' K_{k_j}^{-(\beta-2)}).
$$
The logarithm of the product is $O_\beta(\log(N+1))$ by the exceptional count at $L=10$ and (19) with $\gamma=\beta-2$. This proves (17).


### 7.4 The exact square exponent

For $\beta=2$ the same proof gives the weaker bound
$$
       \sum_{q=0}^N\sum_{\substack{f^q(x)=0\\ |x|\le4}}
                      |(f^q)'(x)|^{-2}
                 \le\exp\big(C(\log(N+1))^2\big).                  \tag{22}
$$
For a fixed positive length $l$ the proof of (20) works on $B(y,Kr/64)$ instead of $B(0,r/4)$, using disjointness of the images for this length alone. They still lie inside $B(0,2R)$ by the omitted zero bound. The area gain after summing over lengths is therefore
$$
          \sum_{l,x}|(f^l)'(x)|^{-2}
               \le C(R/r)^2\min(1,N K^{-2}).
$$
Use this in §7.3. The sum of $\min(1,N K_k^{-2})$ is $O((\log(N+1))^2)$ by (18). For example put $L_*=\max(10,\lceil\log_2(N+1)\rceil)$. There are $O(L_*\log(N+1))$ indices with $L_k<L_*$, and for $L_k\ge L_*$ use (18) at each $L+1$ with weight $N2^{-2L}$. This proves (22).

The limiting issue is the overlap across different lengths when the target disk is enlarged. The small recentered disk in (20) ensures a unique time of first entrance to $B(0,r/2)$. The enlarged disk need not have that property. A saving $K^{-\xi}$ for any fixed $\xi>0$ in the multitime square budget would suffice for a polynomial bound. The assertion (1) and the budgets (17) need no such strengthening.
