# A bound for every inverse multiplier power above two

Informal proof, 29 December 2026. Write $f(z)=z^2+c$, $dm=dA/\pi$. Each periodic orbit $C$ is counted once, $p_C$ is its least period, $\mu_C$ its multiplier. On every bounded parameter disk $B$, for $\rho>1$ and **every real $s>2$**,
$$
   \boxed{\displaystyle
    \lim_{N\to\infty}\int_B
      \sum_{N/2<p_C\le N,\ |\mu_C|\ge\rho}|\mu_C|^{-s}\,dm(c)=0 .}
$$
In particular this applies to the absolute cubic power, replacing the sixth power in [CyclePacking](CyclePacking.md). The count we prove is
$$
 \int_B\#\{C:N/2<p_C\le N,\ M\le|\mu_C|<2M\}\,dm(c)
                    \le C_{\epsilon,\rho,B}\, M^{2+\epsilon}
              \qquad (M\ge\rho,\ \epsilon>0).
$$
Here $M$ denotes a lower bound for a multiplier modulus, not the Mandelbrot set. The loss $M^\epsilon$ is not known to be removable. Even without this loss the resulting inverse-square series bound would not be summable. For the area application see [the comparison at $i$ and $1$](QuarterTurn.md).

Here is the argument. First count **points** on the cycles, also called phases. At one fixed scale the difficult cases are very close phases of different periods. The shorter time differences act almost linearly. They either have a nearby periodic point with controlled multiplier or move a point of the critical orbit to many separated positions. We count those positions using the first times at which two nearby critical values can be distinguished. On an unusually large annulus without marks we use a logarithmic coordinate. Here many phases that might have filled a disk actually fit in a thin rectangle.

Write $V_j=\{f^i(0):1\le i\le j\}$, $V_0=\varnothing$, $p(x)$ for least period and $\mu_x=(f^{p(x)})'(x)$. Constants may depend on the parameter disk and $\rho$. All large-$M$ arguments below take place outside the null set of postcritically finite parameters and of parameters with neutral cycles. These exclusions follow from the polynomial equations and [multiplier charts](PeriodTrace.md#2-all-the-weak-multipliers-together). We use [separation for different periods](CyclePacking.md#1-a-separation-lemma-with-different-periods), the inverse function theorem, Koebe distortion and the quarter theorem.

## 1. Transition extension when the early marks have at most one cluster

Here $D(v,r)$ denotes the Euclidean open disk with center $v$ and radius $r$. Assume $M\le|\mu_x|<2M$, $M$ sufficiently large. In a cluster all phases $x_i$ lie within $\eta R/M$ of a common member $x$, where
$$
             R/2\le\operatorname{dist}(x_i,V_N)\le R,
             \qquad N/2<p_i\le N.
$$
Here $\eta>0$ is an absolute small constant chosen below. The inverse $h_i$ of $f^{p_i}$ fixing $x_i$ is univalent on $D(x_i,R/2)$. Throughout $D(x,R/8)$ its derivative has modulus between $c_0/M$ and $C_0/M$. Its logarithmic derivative has modulus $\le C_0/R$ and derivative $\le C_0/R^2$ by Koebe and Cauchy. Shrinking $\eta$ if necessary, these phases have distinct periods. Indeed for equal period the image of $h_i$ contains $x_j$ by quarter, so $h_i(x_j)=x_j$, impossible by contraction for distinct points.

For $p_i<p_j$ let
$$
           F_{ij}=f^{p_j-p_i},\qquad T_{ij}=f^{p_i}\circ h_j.
$$
Then $F_{ij}T_{ij}=\mathrm{id}$. Near $x$, $T_{ij}=h_i^{-1}\circ h_j$, because $h_i(D(x_i,R/8))$ contains a disk about $x_i$ of radius $R/(64M)$ by quarter, and $h_j(x)$ is within $O(\eta R/M)$ of $x_i$. In particular $|T_{ij}(x)-x|\le C_1\eta R$.

Partition the cluster further by bins of arbitrarily small **fixed** diameter for the two bounded complex quantities $M/\mu_i$ and $R h_i''(x_i)/h_i'(x_i)$. For any fixed $\gamma>0$, choosing these diameters and $\eta$ sufficiently small gives within each group
$$
     |T_{ij}'(x)-1|\le\gamma,\qquad
     R|T_{ij}''(x)/T_{ij}'(x)|\le\gamma.                             \tag{1}
$$
Indeed $T'=h_j'/(h_i'\circ T)$ and $T''/T'=h_j''/h_j'-(h_i''/h_i'\circ T)T'$. The bounds above transport these jets to the indicated arguments, with the derivative ratio using $|M/\mu_i|\ge1/2$.

Choose a large absolute $A$ so that an inverse univalent on $D(x,AR)$ satisfying (1) and $|T(x)-x|\le R/100$ gives a forward map $F$ univalent on $D(x,1000R)$, with
$$
          1/2\le |F'|\le2,\qquad |F(x)-x|\le R/10.                  \tag{2}
$$
This follows by quarter on $D(x,AR/10)$, Koebe distortion there, and $FT=\mathrm{id}$, with $\gamma$ small. Fix $\gamma<1/(10A)$.

There exists a fixed $B>10A$ with the following property. Restrict this group to periods in an interval of length $d$. Suppose
$$
 V_d\cap D(x,BR)\ \text{has diameter at most } R/B                 \tag{3}
$$
(the empty set is allowed). Then every $F_{ij}$ in this restricted group satisfies (2).

Indeed $T_{ij}$ is an inverse of $F_{ij}$ whose critical values lie in $V_d$. With no critical mark in $D(x,AR)$ the covering assertion suffices. Otherwise choose $v\in V_d$ there. Every critical value lies in $D(v,2R/B)$ or outside $D(v,(B-A)R)$, and $R/2\le |x-v|\le AR$. Lift $v+(x-v)e^w$ through $F_{ij}$ using $T_{ij}$ at $w=0$ to get $H(w)$ holomorphic on $|\Re w|<L$, with $L\to\infty$ as $B\to\infty$. Its period subgroup is $2\pi i \nu\mathbb Z$ for a positive integer $\nu$ by monodromy, and all coincidences differ by such a period by uniqueness. We have
$$
       H''(0)/H'(0)=1+(x-v)T_{ij}''(x)/T_{ij}'(x),
$$
within $1/10$ of one. This forces $\nu=1$ for sufficiently large $B$. Otherwise along a counterexample sequence $L\to\infty$, either $\nu\to\infty$ on a subsequence, in which case univalence on $|w|<\min(\pi \nu,L)$ makes the ratio tend to zero, or $\nu\ge2$ is fixed on a subsequence. In the latter case $\phi(u)=H(\nu\log u)$ is univalent on $e^{-L/\nu}<|u|<e^{L/\nu}$. Normalize by translation and scaling to value zero and derivative one at $1$. A subsequence converges on compact subsets of $\mathbb C^*$ to a univalent function by Koebe along finite disk chains and Hurwitz. This function has no essential singularity at either end by injectivity, hence is Möbius and either $u-1$ or $1-1/u$. Thus the ratio for $H$ tends to $\pm1/\nu$, again a contradiction.

For $\nu=1$ the inverse on the annulus extends univalently to the full outer disk. Indeed the image under it of an intermediate concentric circle is Jordan. The polynomial maps this curve onto the original circle with winding one. By the argument principle the Jordan domain maps properly with degree one onto the disk, and the inverse agrees on the inner side by local uniqueness. Taking a circle well beyond $D(x,AR)$ proves (2).

## 2. A fixed point or distinct transported marks

In the preceding restricted group, assume (2) on $D(x,1000R)$ for every positive difference of periods, with $x$ retained as the original reference member even if not in this group. [CyclePacking (2)](CyclePacking.md) gives $|x_i-x_j|\gtrsim R/M^2$ for $R\le1$. In fact this version holds for every $R$ in this setup since both inverse radii are at least $R/2$ and the separation proof uses only the available radii. We claim
$$
       |F_{ij}(x)-x|\gtrsim R/M.                                    \tag{4}
$$
We have $F_{ij}(x_i)=f^{p_j}(x_i)=h_j^{-1}(x_i)$ since $p_i<p_j$ and $x_i$ lies in the small inverse image disk of $h_j$. The derivative bound on $h_j$ gives $|F_{ij}(x_i)-x_j|\gtrsim M|x_i-x_j|$. In replacing $x_i,x_j$ by $x$ in the displacement we lose at most $3\eta R/M$ by (2). Choose $\eta$ small enough relative to the separation constant, proving (4).

Define a parameter weight
$$
     W_M=1+\sum_{C:\,1/r<|\mu_C|<r}
                 \min(M^2,1/|\log|\mu_C||)
$$
where $1<r$ is below the common multiplier-sheet radius. We may discard neutral and collision parameters, a null set. By [PeriodTrace (5)](PeriodTrace.md) and summability of component areas,
$$
                      \int W_M\,dm=O(\log(2M))                       \tag{5}
$$
on the fixed bounded disk. This uses the full sheets on both sides of the unit circle.

Suppose first that one $F_{ij}$ fixes some $b\in D(x,20R)$. By (2), (4) and Jensen, $F_{ij}-\mathrm{id}$ has at most $C\log(2M)$ zeros in $D(x,100R)$. Put $p_*=\min p_i$ in this group and $H_i=f^{p_i-p_*}$, including the identity. Each $H_i(b)$ is also a zero by commutation and is in $D(x,100R)$ by (2). Let $t$ be the exact period of $b$ and $\lambda$ its multiplier. Within each class of equal $H_i(b)$, the time differences are multiples of $t$, and derivative ratios at $b$ are the corresponding powers of $\lambda$. By (2) each class has at most $1+\log(4)/|\log|\lambda||$ members. Also this entire group has $O(M^2)$ members by separation inside its $\eta R/M$ disk. Thus this case costs at most
$$
                              C W_M\log(2M).                        \tag{6}
$$

Otherwise no $F_{ij}$ fixes any point of $D(x,20R)$. Choose one nearest mark $v\in V_N$ to $x$. For all $i$, $H_i(v)\in V_{2N}\cap D(x,3R)$. For $p_i<p_j$, $H_j(v)=F_{ij}(H_i(v))$. On $D(x,20R)$ the positive harmonic function
$$
            \log(100R/|F_{ij}(z)-z|)
$$
has value at most $\log(C M)$ at $x$ by (4). Harnack on $D(x,3R)$ costs at most $23/17<2$. Thus the marks $H_i(v)$ are pairwise separated by at least $\alpha_0 R/M^2$ for a fixed $\alpha_0>0$. This second case costs at most the size of a separated subset of $V_{2N}\cap D(x,3R)$. The same conclusion includes a singleton group.

## 3. Counting over space and time

Recall $x_i\notin V_N$ under the exclusions above. For $\operatorname{dist}(x_i,V_N)>1$, the point count at each fixed period is $O(M^2)$ by boundedness of periodic points and quarter applied to the inverse branches fixing the points at that period. Indeed for distance $\le c_0/M$ with $c_0$ sufficiently small between two phases, the argument in §1 would force equality. Thus at these large distances $O(NM^2)$ phases suffice.

For the rest put $R=2^{-j}$, $j\ge0$, and assign phases to the unique scale $R/2<\operatorname{dist}(x_i,V_N)\le R$. Let $P_j$ be nested maximal $2^{-j}/128$-separated nets of $V_{2N}$ as in [CyclePacking §3](CyclePacking.md), constructed over all integer scales from a singleton at sufficiently coarse scales. Each time the scale decreases by half retain earlier points and complete to a maximal separated set. For a nearest mark $v_i\in V_N$, choose $t\in P_j$ with $|v_i-t|\le R/128$ and assign the phase to $(j,t)$. Thus every assigned phase lies in $D(t,2R)$. Write $\mathcal P$ for the occupied pairs.

We use
$$
                            |\mathcal P|\lesssim NM .                 \tag{7}
$$
To prove this, take $L=C M$ for the normalized empty-annulus lemma in §4. If a phase in $(j,t)$ has no mark of $V_{2N}$ in the annulus around its chosen $v_i$ of relative radii $e^{\pm L}$ times $|x_i-v_i|$, then $f^{p_i}$ normalized about $v_i$ has no critical values and no image of $v_i$ in that annulus. Here $f^{p_i}(v_i)\in V_{2N}$, essential for the application. By §4 no repelling periodic point is within $R/6$ of $v_i$. Thus no later pair $(k,t)$ with $k\ge j+4$ is occupied. This costs at most $4|V_{2N}|$ pairs. For all other pairs the two marks $v_i,u$ have separation at least $Re^{-L}/2$ and are within $(e^L+1)R$ of $t$. At scale $j$ first charge $t\notin P_{j-J}$ to $|P_j|-|P_{j-J}|$ where $J=\lceil L/\log 2\rceil+12$. For remaining $t$ choose the farther mark and approximate it by a member of $P_{j+J}$ within $2^{-J}R/128$. This point differs from $t$ and lies in $D(t,(e^L+2)R)$. These disks are disjoint for $t\in P_{j-J}$ and contain no other point of that earlier net. Summing the differences $|P_{j+J}|-|P_{j-J}|$ and the previous charges over $j$ proves (7).

Let $K_{jt}$ denote the maximal cardinality of an $\alpha_0 R/M^2$-separated subset in $V_{2N}\cap D(t,5R)$, with $\alpha_0$ from §2 decreased if needed. For $0\le d\le N$ call a pair **bad at $d$** if
$$
        \operatorname{diam}\big(V_d\cap D(t,(B+2)R)\big)> R/B .
$$
Set $V_0=\varnothing$. Both estimates below hold without requiring occupancy. The implied constants are independent of $N,d,M$.
$$
 \sum_{j,t}(K_{jt}-1)_+\lesssim N\log(2M),\qquad
                 \#\{\text{bad pairs at }d\}\lesssim d.               \tag{8}
$$
To prove both, take nested maximal nets $Q_j$ for $V_{2N}$ or $V_d$, respectively, with the same mesh $2^{-j}/128$. For each separated set in $D(t,H R)$ with spacing at least $\alpha R$, choose distinct representatives in $Q_{j+J}\cap D(t,(H+1)R)$ with $J=O(1+\log^+(1/\alpha))$ sufficiently large. For a fixed $J_0$ large enough depending only on $H$, at most one representative can lie in $Q_{j-J_0}$. Since $t\in P_j$ are $R/128$-separated, any individual net point lies in at most $C_H$ of these disks. Hence at one scale the sum of the separated sizes minus one, taking positive parts, is at most $C_H(|Q_{j+J}|-|Q_{j-J_0}|)$. Telescope in $j$. Use $H=5,\alpha=\alpha_0/M^2$ for the first estimate and $H=B+2,\alpha=1/B$ for the second. A bad pair contributes at least one to the latter estimate.

For a pair good at $d$, partition its phases into $O(M^2)$ spatial clusters of diameter at most $\eta R/M$, each with its own reference member $x$. Apply the fixed number of jet bins from §1. Within any interval of periods of length $d$, (3) holds since $|x-t|<2R$. By §2 its count of phases for the entire pair is at most
$$
                  C M^2 \big(W_M\log(2M)+(K_{jt}-1)_+\big).         \tag{9}
$$
A singleton is absorbed by $W_M\ge1$. The reference $x$ stays the same throughout the jet and period partitions. Regardless of goodness, each pair holds $O(M^4)$ phases by [CyclePacking (2)](CyclePacking.md).

## 4. A normalized empty annulus

Fix $r_0>1$. Suppose $F$ is a polynomial with $F(1)=1$, $m=|F'(1)|\ge r_0$, and the annulus
$$
                        e^{-L}<|u|<e^L                              \tag{10}
$$
contains neither $F(0)$ nor any finite critical value of $F$. If $L\ge C(r_0)m$, then $F$ maps $B(0,1/3)$ into $B(0,1/4)$. In particular there are no repelling periodic points of $F$ in $B(0,1/3)$.

Lift $\exp$ on the simply connected strip $|\operatorname{Re}w|<L$ through $F$ at 1. This gives a holomorphic $h$ with $F(h(w))=e^w$, $h(0)=1$ and $h'(0)=1/F'(1)$. There is a smallest positive integer $\nu$ such that $2\pi i \nu$ is a period of $h$, by finiteness of the monodromy on inverse values. If $h(w)=h(w')$, then $w'-w$ is an integral multiple of $2\pi i$ and by uniqueness of the lift it is a period, hence a multiple of $2\pi i \nu$. Thus $h$ is univalent on the disk of radius $\min(L,\pi \nu)$. It omits zero by hypothesis. Koebe quarter therefore gives $\min(L,\pi \nu)\le4m$. We take $C(r_0)>4$, so $\nu\le 4m/\pi$. The map
$$
 \phi(u)=h(\nu\log u),\qquad e^{-L/\nu}<|u|<e^{L/\nu}
$$
is well defined, univalent and omits zero. We have $F(\phi(u))=u^\nu$, $\phi(1)=1$, $\phi'(1)=\nu/F'(1)$. The image of every positively traversed concentric circle is a positively oriented Jordan curve. Indeed the winding of $F\circ\phi$ about zero is $\nu>0$ and $F$ has no finite poles.

Here is the elementary approximation used on this annulus. For each $\epsilon>0$ there is $D(\epsilon)$ such that an injective holomorphic map $\phi$ on a circular annulus sending circles to positively oriented curves, with Laurent coefficients $a_j$, satisfies
$$
 \left|\phi(\rho u)-a_0-\rho a_1 u\right|\le\epsilon\rho |a_1|
           \quad(|u|=1),\qquad
 |\phi'(\rho)-a_1|\le\epsilon |a_1|                               \tag{11}
$$
when the logarithmic distance of $\rho$ from each rim exceeds $D(\epsilon)$. To prove this, normalize by subtracting $\phi(\rho)$ and dividing by $\rho\phi'(\rho)$ at scale $\rho$. If the logarithmic margins tend to infinity the normalized maps form a normal family on compact subsets of $\mathbb C^*$, by Koebe estimates along finite chains of disks starting at 1. Every subsequential limit is injective there since the derivative at 1 is 1. Its two isolated singularities are removable or poles, since dense values near an essential singularity contradict injectivity on a fixed open disk. The resulting rational map has degree one, as seen by taking generic values. It is either $u-1$ or $1-1/u$ by normalization. The latter orientation is excluded by convergence of winding about the center of its image circle. Thus the maps converge to $u-1$. Contour convergence of the normalized first two Laurent coefficients gives (11), including that $a_1\ne0$.

Write $b=\nu/m\le4/\pi$. Apply (11) at radii $1,\epsilon,1/2,16/b$. All have the required margins once $C(r_0)$ is large enough depending on $\epsilon$, since $L/\nu\ge C(r_0)/b$ and $b\log(16/b)$ is bounded. Thus $|a_1|\asymp b$, $|1-a_0-a_1|\le\epsilon |a_1|$, and the curve at $16/b$ winds once about zero for small fixed $\epsilon$. Since $\phi$ omits zero throughout the annulus, the curve at $\epsilon$ also winds once about zero. Therefore $|a_0|\le\epsilon(1+\epsilon)|a_1|$ and $a_1=1+O(\epsilon)$. It follows that $\nu/m=1+O(\epsilon)$, so $\nu\ge2$ by choosing $\epsilon$ sufficiently small depending on $r_0$. The circle at radius $1/2$ consequently encloses the closed disk $\overline B(0,1/3)$, while $|F|=2^{-\nu}\le1/4$ on its image. The maximum principle proves the claim. Boundedness of all iterates on the smaller disk excludes any repelling periodic point there.

We will also use a version with $L$ shorter. Suppose the same omissions hold and a repelling periodic point of $F$ lies in $D(0,1/3)$. If $L\ge C_1\log(2m)$ for a sufficiently large absolute $C_1$, then the lift is univalent on
$$
                 |w|<\frac{L}{C_2\log(2m)}
$$
for a suitable $C_2$ depending only on $r_0$. Indeed $L<C(r_0)m$, and if $\pi \nu$ were smaller than this radius we would have $\nu/m\le1$ by choosing $C_2$ large. Also $L/\nu>\pi C_2\log(2m)$. This supplies the margins for the same four circles used with (11), since $16/b=16m/\nu\le16m$. The resulting trapped disk is impossible.

## 5. Paying for early marks at their own time

Fix any $\epsilon>0$. Call a pair bad at $(B,d)$ when
$$
          \operatorname{diam}(V_d\cap D(t,(B+2)R))>R/B .
$$
The second bound of (8) holds with a constant depending on $B$. There is a larger fixed $B'$ so that whenever a pair is good at $(B',d)$, we can run §§1–2 for each interval of length $d$, transporting **any one mark** $v\in V_{d'}\cap D(t,(B+2)R)$ to separated marks of $V_{d+d'}\cap D(t,C_B R)$ in the case without a nearby fixed point.

Indeed require (2) on $D(x,1000(B+10)R)$ instead of $D(x,1000R)$. Increase $A$, shrink the fixed jet bins and $\eta$, then take $B'$ sufficiently large in §1. Enlarge all radii in the fixed-point Jensen and Harnack tests by $B+10$. Then (4) continues to hold and the Harnack loss stays below two. The new separation constant $c_B$ is positive and fixed. The substituted mark need not be nearest since $|v-x|\le(B+4)R$. The first bound in (8) now holds for these local packing sizes with right side $C_B(d+d')\log(2M)$ using $Q_j$ for $V_{d+d'}$ and keeping $P_j$ unchanged.

All pairs bad at $(B_0,N)$, for fixed sufficiently large $B_0$, cost together at most
$$
               C_\epsilon N M^{2+\epsilon} W_M\log^2(2M)           \tag{12}
$$
phases. Take $K>2/\epsilon$ and choose fixed $B_0,\ldots,B_K$ successively as above. Let $n_j$ be the first integer for which this pair is bad at $(B_j,n_j)$. These times are nonincreasing between $1$ and $N$. If all ratios $n_j/n_{j+1}>M^\epsilon$, then $n_K\le N/M^2$. All pairs with $n_K\le N/M^2$ number $O_\epsilon(N/M^2)$ by (8) and cost $O_\epsilon(NM^2)$ by unconditional separation.

Otherwise choose a $j<K$ with $n_j/n_{j+1}\le M^\epsilon$. Group $n_j$ in $(D/2,D]$ for $D=N,N/2,\ldots$ down to $N/M^2$, at most $O(\log(2M))$ groups. There are $O_\epsilon(D)$ pairs per group and each has an available mark $v$ of index at most $\lfloor D\rfloor$ within $(B_j+2)R$ of $t$. Split periods into at most $C(N/D)M^\epsilon$ intervals of length $n_{j+1}-1$ holding $n_{j+1}$ consecutive integers, separately for each pair. The pair is good at that length with $B_{j+1}$. Thus (9) holds in each interval with the new separated size using $V_{2\lfloor D\rfloor}$. Its excess over one summed over these pairs is $O_\epsilon(D\log(2M))$ by the preceding argument. Multiplying and summing proves (12).

## 6. A long empty annulus forbids expansive transitions

Let $v=Z_i=f^i(0)$, $i\le N$, and assume
$$
       V_{2N}\cap\{ e^{-L}R<|z-v|< e^L R\}=\varnothing              \tag{13}
$$
for $L$ sufficiently large. Suppose $x$ repelling of period $p\le N$ has $R/3\le|x-v|\le 2R$, and that the pullback of the annulus along the inverse fixing $x$ for $f^p$ has monodromy order $\nu\ge4$. Here $\nu$ is the number of turns about $v$ until that inverse germ returns.

**Claim.** No iterate $F=f^d$, $1\le d\le N$, univalent on $D(v,e^{L/2}R)$, can have
$$
                2\le |F'(v)|\le e^{L/10},\qquad
                |F(v)-v|\le e^{-L}R.                                \tag{14}
$$

By Koebe distortion on the large disk, uniformly on $D(v,10^4 R)$ we have $F'(z)/F'(v)=1+O(e^{-L/2})$, also as a complex ratio. Rouché against the linear part gives a unique fixed point $b$ there with $|b-v|\le 2e^{-L}R$ and $|\Lambda|=|F'(b)|\ge 3/2$. For the inner estimate take a circle of radius $2e^{-L}R$ centered at $v$ and use $|F'(v)-1|\ge |F'(v)|/2\ge1$.

There is a univalent local coordinate $\phi$ on $D(b,1000R)$ with $\phi(b)=0,\phi'(b)=1$ conjugating $F$ to multiplication by $\Lambda$ as germs. Indeed the inverse fixing $b$ is defined there by quarter and maps this disk strictly into itself with derivative modulus $<3/4$. Its form is $I(b+w)-b=\Lambda^{-1}w(1+O(|w|/R))$ with small error on the disk by distortion. The normalized iterates $\Lambda^k(I^k-b)$ converge locally uniformly by summability of the relative errors from geometric decay. Their limit is univalent by Hurwitz with derivative one at $b$.

Set $D=\phi^{-1}(D(0,5R))$ in this coordinate. By quarter and growth, $D(v,3R)\subset D\subset D(v,10R)$. Whenever $f^r(b)=b$ for $r\ge1$, the germ of $f^r$ commutes with $F$ and is linear in the same coordinate by comparing coefficients against multiplication by $\Lambda$. Its derivative has modulus greater than one since $b$ is repelling. Therefore
$$
              I_r(z)=\phi^{-1}\big(\phi(z)/(f^r)'(b)\big)
$$
is a univalent inverse branch of $f^r$ mapping $D$ inside $D$. The right-inverse identity extends by analyticity from the germ. Its image is a full component of $f^{-r}D$ since a global inverse is open and relatively closed in the preimage.

**Returns between two critical marks fix $b$.** Suppose $j<l\le p$ and $|Z_j-v|,|Z_l-v|\le e^{-L}R$. Write $r=l-j=kd+s$ with $0\le s<d$, $G=f^s$. Then
$$
       u=F^k(Z_j)=Z_{j+kd},\quad |u-v|\le e^{-L}R,\quad G(u)=Z_l.
$$
Indeed each intermediate mark through $Z_{j+kd}$ has index at most $l\le N$. By (14) and distortion each mark in the small disk stays within $3e^{L/10} e^{-L}R$ for one step of $F$, so (13) forces it back inside the small disk. This proves the induction. The map $G$ is univalent on the full large disk since $F=f^{d-s}\circ G$ is.

If $|G'(u)|\le1$, distortion gives $|G(b)-v|\le C e^{-L}R$, and $G(b)$ is fixed by $F$ by commutation. Hence $G(b)=b$. If $|G'(u)|>1$, quarter on $D(u,20e^{-L}R)$ gives $w$ with $G(w)=b$ and $|w-v|\le C e^{-L}R$. Then $F(w)$ is within $C'e^{-9L/10}R$ of $v$, in the univalence disk of $G$. Since $G(F(w))=F(b)=b=G(w)$, injectivity yields $F(w)=w$ and hence $w=b$. Thus $G(b)=b$ and $f^r(b)=b$ in both cases.

**Two critical encounters contradict the inverse.** Let $U_a$ be the component of $f^{-a}D$ containing $f^{p-a}(x)$, $0\le a\le p$. Then $U_0=D$ and $f^j(U_a)=U_{a-j}$ for $j\le a$ by properness. The degree of $f^p:U_p\to D$ is at least $\nu$ by lifting a loop around the inner marks based at $x$ in $D$ and in the annulus of (13). All $\nu$ inverse values lie in this component. Each step $f:U_a\to U_{a-1}$ has degree one or two and degree two requires $0\in U_a$. Indeed the domains are simply connected components of polynomial preimages of the Jordan disk $D$ with regular boundary, and $f$ has the single critical point zero. Thus there exist $1\le j<l\le p$ with $0\in U_j\cap U_l$. Both $Z_j$ and $Z_l$ belong to $D$, hence to the tiny disk in (13).

Take $r=l-j$. By the return argument, $f^r(b)=b$. Also $Z_j\in U_r$ since $0\in U_l$ and $f^j(U_l)=U_r$. The inverse branch $I_r$ on $D$ takes $Z_l$ to $Z_j$. Indeed for $s>0$, $I_s(Z_l)$ and $u$ coincide by univalence of $G$ on the large disk, since both belong to $D$. For $s=0$ use the identity. Then apply $I_d$ successively using the same univalence of $F$ and the intermediate-mark induction. The composition equals $I_r$ in the linearizing coordinate. Thus $U_r=I_r(D)\subset D$ with $f^r$ univalent on $U_r$.

Now $U_l\subset U_j$ since $f^j(U_l)=U_r\subset D$ and both domains contain zero. Apply $f^{j-a}$ to obtain
$$
                           U_{a+r}\subset U_a\qquad(0\le a\le j).
$$
Consequently for $kr\le l$ we have $U_{kr}=I_r^k(D)$, by induction using $U_{kr}\subset U_r$, the univalence of $f^r$ there and $f^r(U_{kr})=U_{(k-1)r}$. Choose $k=\lceil j/r\rceil$. Then $j\le kr\le l$, so $f^{kr}:U_{kr}\to D$ has a critical step through $U_j$ but is univalent by that inverse formula. This contradiction proves the claim.

The reverse bound poses no issue. If $F(v)$ is within $e^{-L}R$ of $v$ and $|F'(v)|\le1/2$ with the same large univalence disk, distortion makes $D(v,3R)$ a trapping disk. This contradicts the repelling hypothesis on $x$.

## 7. Long annuli cost only a logarithmic loss

Consider pairs $(j,t)$ good at $(B_0,N)$ with $B_0$ from (12). Any subcollection of $O(N\log(2M))$ such pairs costs $O(NM^2 W_M\log^2(2M))$ phases by (9) with $d=N$ and (8). This handles the short annuli and terminal cases.

Choose in each pair one of the nearest marks $v\in V_N$ assigned in its definition. Thus $|v-t|\le R/128$ and all its phases have $R/3\le|x_i-v|\le2R$. Discard the pairs for which $D(v,R/10)$ contains no repelling periodic point. There are only $O(N)$ of them, as a pair $(k,t)$ with $k\ge j+6$ would give a point within $(1/128+2/64)R<R/10$. For the rest let $D_*$ be the largest logarithmic half-width satisfying (13) with this $v,R$. It is $\le C M$ by §4 applied to any of the phases, since $|x_i-v|/3>R/10$. The number of pairs with $D_*\le S$ is $O((1+S)N)$ by the witness-net argument of (7). Thus we can discard all $D_*<C_1\log(2M)$ for any fixed large $C_1$.

Use dyadic windows $L\le D_*<2L$ above this threshold. Each has $O(LN)$ pairs. Put
$$
                \ell=L/(C_2\log(2M)),
$$
where $C_2$ is sufficiently large and then $C_1$ sufficiently large that $\ell$ exceeds a large absolute threshold. We have $\ell\le M$ by increasing $C_2$. Let $H_i$ be the lift through $f^{p_i}$ of $v+(x_i-v)\exp w$ taking $0$ to $x_i$, so $H_i'(0)=(x_i-v)/\mu_i$. It is defined on $|\Re w|<L-\log 3$ and univalent on $|w|<\ell$.

To check the latter assertion let $\nu_i$ be the inverse monodromy order. If $\pi \nu_i<\ell$, use the last argument of §4, now with $F=f^{p_i}$ normalized by $v,x_i$. Its annular uniformization has logarithmic margins $(L-\log 3)/\nu_i$, larger than an absolute constant plus $\log(16|\mu_i|/\nu_i)$ by choice of $C_2$. Also $\nu_i/|\mu_i|\le1$ and $f^{p_i}(v)\in V_{2N}$. Thus the same approximation of the annular uniformization at radii $1,\varepsilon,1/2,16|\mu_i|/\nu_i$ gives a trapped disk about $v$ of radius $|x_i-v|/3$, contrary to the retained point in $D(v,R/10)$. Hence $\pi \nu_i\ge\ell$. In particular $\nu_i\ge4$.

Cover the phases by $O(M^2/\ell^2)$ clusters of diameter $\eta_1\ell R/M$ with $\eta_1>0$ a small absolute constant. Partition further by bins of small fixed diameter for $M/\mu_i$. Consider two members of one group with $p_i\le p_j$. Locally
$$
   K=H_i^{-1}H_j,\quad
   T=f^{p_i}\circ h_j,\quad
   Y(w)=T(v+(x_j-v)e^w)=v+(x_i-v)\exp K(w),                         \tag{15}
$$
where $h_j$ is the ordinary inverse of $f^{p_j}$ fixing $x_j$. The image of $H_i$ on $|w|<\ell$ contains the cluster by quarter. Koebe gives
$$
 |K(0)|\le C\eta_1\ell,\qquad
 K'(0)=\frac{(x_j-v)\mu_i}{(x_i-v)\mu_j}(1+O(\eta_1)),\qquad
 |K''(0)/K'(0)|\le C/\ell .
$$
For the second formula use complex derivative distortion at $K(0)$, for the third the logarithmic derivatives of both lifts. Since $\ell\le M$, taking small bins, small $\eta_1$ and large lower threshold for $\ell$ gives
$$
          |Y''(0)/Y'(0)-1|
            =|K'(0)+K''(0)/K'(0)-1|\le1/10 .
$$
Assume first $p_i<p_j$. Then $Y$ is a log lift of an inverse branch for $F=f^{p_j-p_i}$, since $FT=\mathrm{id}$. The strip of its continuation has width at least $L-\log 3$ on each side by (13). The curvature argument in §1 forces monodromy one. Thus $T$ extends univalently over $D(v,e^{9L/10}R)$ by the argument principle as in §1. At $x_j$, (15) gives
$$
 |T(x_j)-v|\le e^{L/50}R,\qquad
 e^{-L/50}\le |T'(x_j)|
     =\left|\frac{x_i-v}{x_j-v}\exp(K(0)) K'(0)\right|\le e^{L/50}.
$$
These hold by the choices of constants and $|K(0)|\le C\eta_1\ell$. By quarter and distortion the image contains $D(v,e^{L/2}R)$ where $F$ is univalent, $|F'(v)|\le e^{L/10}$ and $|F(v)-v|\le e^{L/10}R$. Indeed quarter on $D(x_j,e^{4L/5}R)$ gives a disk about $T(x_j)$ of radius at least $e^{3L/4}R$ for the inverse. On its central half the derivative of $F$ is at most a constant times $e^{L/50}$, and $F(T(x_j))=x_j$.

Now $F(v)\in V_{2N}$. By (13), $|F(v)-v|\le e^{-L}R$. Section 6 rules out both $|F'(v)|\ge2$ and $|F'(v)|\le1/2$, giving
$$
                           |\Re K(0)|\le C .                         \tag{16}
$$
Indeed $T'(x_j)=1/F'(T(x_j))$ has modulus bounded above and below by absolute constants by distortion comparing $T(x_j)$ and $v$, and $K'(0)$ is close to one. If $p_i=p_j$, $T$ is the identity directly, so (16) also holds.

Choose as reference $i$ a member with least period in the group. Every member $x_j$ equals $H_i(u_j)$ with $u_j=K_{ij}(0)$, $|u_j|\le C\eta_1\ell$ and $|\Re u_j|\le C$. These logarithmic coordinates lie in a rectangle coverable by $O(\ell)$ unit disks within $|w|\le\ell/2$. By distortion their images have diameter $O(R/M)$. This handles distinct winding numbers even when several phases have identical period. After a further fixed subdivision each small cluster has diameter $\eta R/M$ as needed for §§1–2. The full period range works at once because the pair is good at $(B_0,N)$. Moreover $K_{jt}=1$ for $C_1$ large enough, since all marks of $V_{2N}$ in $D(t,5R)$ lie within $e^{-L}R$ of $v$. Thus each small cluster costs $O(W_M\log(2M))$ phases including the second-jet bins in §1.

In total each long-annulus pair costs $O(M^2 W_M\log(2M)/\ell)$ phases. Multiplication by $O(LN)$ pairs per window and summation over $O(\log(2M))$ windows gives
$$
        O\big(NM^2 W_M\log^3(2M)\big).                              \tag{17}
$$

## 8. Result and remaining loss

Let $A_{N,M}$ denote the number of cycles with $N/2<p_C\le N$, $M\le|\mu_C|<2M$. Combine (12), (17) and the shorter cases at the start of §7. Divide by $N/2$ to count cycles. Replacing $\epsilon$ in (12) with a smaller positive number absorbs the logarithms and gives, using (5) in the second bound,
$$
  \boxed{\displaystyle
  \sup_N A_{N,M}\le C_\epsilon M^{2+\epsilon} W_M,\qquad
  \int_B\sup_N A_{N,M}\,dm(c)\le C'_\epsilon M^{2+\epsilon}.}          \tag{18}
$$
Here $B$ is the bounded parameter disk from the introduction. All thresholds for $M$ are fixed for a given $\epsilon$. For smaller bands bounded away from one use [CyclePacking (1)](CyclePacking.md), dividing by $N/2$ to count cycles. For almost every $c$ the critical point is attracted or escapes, by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). At those parameters there are only finitely many repelling cycles in any fixed bounded multiplier band by [CyclePacking §4](CyclePacking.md#4-the-tail-for-cycles). Thus $\sup_{N\ge X} A_{N,M}$ decreases to zero a.e. for each fixed $M$. For $s>2$ choose $\epsilon<s-2$. The bounds in (18) multiplied by $M^{-s}$ are summable for $M=2^j\rho$, $j\ge0$. Dominated convergence gives
$$
 \boxed{\displaystyle
 \lim_{X\to\infty}\int_B\sup_{N\ge X}
    \sum_{N/2<p_C\le N,\ |\mu_C|\ge\rho}|\mu_C|^{-s}\,dm(c)
                      =0\qquad(s>2).}                                \tag{19}
$$
The suprema may use real $N$ since only countably many period windows occur.

For $1<q<\infty$, (19) also holds with the $L^q(B)$ norm of the supremum in place of its integral whenever $s>4-2/q$. Indeed choose $u>q$ close enough to $q$ and $\epsilon>0$ small enough to have $s>4-2/u+\epsilon$. Applying [Periods (10)](Periods.md#5-all-finite-means) to the weight in (5) bounds $\|W_M\|_q$ by $C_{q,u} M^{2-2/u}$. The scalar integral for its $u$th power in the multiplier plane is bounded by a constant times
$$
        \int_0^{\log r}\min(M^2,1/t)^u\,dt=O_u(M^{2u-2}).
$$
Use (18) and sum the $L^q$ bounds after multiplying by $M^{-s}$. This includes $s=3$ for every $q<2$. The estimate at inverse square remains open. Even an $O(M^2)$ count by itself would only give a constant per multiplier band with no summable upper tail at the endpoint.
