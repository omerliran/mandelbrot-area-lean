# Counting repelling points across all periods

Informal proof for review, December 28, 2026. This is the uniform tail estimate used to [isolate the first multiplier coefficient](LinearPhase.md). It is independent of parameter area estimates.

Let $f(z)=z^2+c$ with $c$ in a bounded disk. Write $p(x)$ for the exact period of a periodic point and $\mu(x)=(f^{p(x)})'(x)$. Fix $M_0>1$. For $M\ge M_0$ and integers $N\ge1$ we claim
$$
 \boxed{\displaystyle
 \#\{x:p(x)\le N,\ M\le|\mu(x)|<2M\}
                 \le C M^5\log(2M) N .}                            \tag{1}
$$
The constant depends only on the parameter disk and $M_0$. Every point on the cycle is counted. We first prove separation even when the periods differ. Then we count the possible scales. An annulus without a second point of the critical orbit usually provides no scale information. Here a sufficiently wide empty annulus forces an attracting cycle near the point being counted.

## 1. A separation lemma with different periods

For a repelling point $x$ of exact period $p$, write $R_x$ for the supremal radius of a disk about $x$ admitting the inverse $h_x$ of $f^p$ taking $x$ to itself. For any two distinct points $x,y$ of respective periods $p,q$ and multipliers of moduli in $[M,2M]$ one has
$$
 |x-y|\ \ge\ c(M_0) M^{-2}\min(1,R_x,R_y).                       \tag{2}
$$
Indeed let $d=\min(1,R_x,R_y)$, and choose $\delta=\delta(M_0)>0$ so small that on their concentric disks of radii $4\delta d$ the inverse branches have derivative norms in $[1/(4M),\kappa]$ with $\kappa<1$. This follows from Koebe distortion. Assume $|x-y|<c_* M^{-2}d$ with $c_*$ sufficiently small depending only on $M_0$. On $B=B(x,\delta d)$ both branches then map $B$ into itself, by the derivative bound and $(1+\kappa)|x-y|<(1-\kappa)\delta d$. The two compositions $h_xh_y,h_yh_x$ are univalent on $B$, are inverse branches of the **same** map $f^{p+q}$, have derivative modulus at least $1/(16M^2)$ at $x$, and take $x$ within $2|x-y|$ of $x$. Thus quarter shows both image domains contain $x$. At the common domain point $f^{p+q}(x)\in B$ the two inverses coincide, hence agree throughout $B$. But then $h_y(x)$ is a fixed point of $h_x$ in $B$, so $h_y(x)=x$ by contraction. This implies $y=x$, a contradiction.

## 2. A missing scale forces attraction

Let $V=\{f^i(0):1\le i\le 2N\}$, and $R_x$ be the maximal disk radius of the inverse of $G=f^p$ taking $x$ to itself, with $p=p(x)$. A radius at least one costs $O(M^4)$ points by separation and boundedness. Otherwise write $\delta=R_x<1$. There is a critical value $v=f^j(0)$, $1\le j\le p$, at distance $\delta$ from $x$. Indeed if all boundary values are regular, the inverse continues across each by properness, and the extensions agree by uniqueness from the disk.

Set $\log L=C M\log(2M)$ with $C$ sufficiently large. Suppose there is no point of $V$ at a distance in the closed interval $[\delta/L,L\delta]$ from $v$. Choose $U$ to be the component over $D(v,L\delta)$ containing $x$. It is bounded and simply connected by the maximum principle for the polynomial lemniscate. The restriction is proper of degree $e\ge2$ since degree one would continue the inverse to a larger disk about $x$. The annulus $\delta/L<|z-v|<L\delta$ has no critical values. Its preimage in $U$ is one annulus of degree $e$. Indeed in a Riemann map $\psi:\mathbb D\to U$ with $\psi(0)=x$ the normalized map
$$
                B=(G\circ\psi-v)/(L\delta)
$$
is a finite Blaschke product of degree $e$ with all $e-1$ critical points over $D(0,L^{-2})$. For $L^{-2}\le s\le 1$ every sublevel $|B|<s$ is connected, since each component is simply connected and their degrees sum to $e$ while their ramification counts sum to $e-1$. Thus the annular claim holds.

Lift $w\mapsto v+(x-v)e^w$ from $w=0$ to this annulus starting at $x$. The lift is univalent on the disk of radius $\min(\log L,\pi e)$ since its full period group in the strip is $2\pi i e\mathbb Z$. Its derivative has modulus $\delta/|\mu|$. If the radius were greater than $8M$, quarter would put $v$ in the lifted annulus. This contradicts $G(v)=f^{j+p}(0)\in V$. Hence $e\le8M$.

Write $r=L^{-1/e}$ so $10000(M+1)r\le1$. The connected set $|B|<r^{2e}$ lies in the union of the $e$ pseudohyperbolic disks of radius $r^2$ about its zeros $\alpha_i$. Their Euclidean diameters are at most $4r^2$. Thus that set has diameter $\le4er^2<r/100$. Since $\prod |\alpha_i|=|B(0)|=r^e$, all the moduli lie between $.99r$ and $1.01r$. In particular projection along the direction of $1/\alpha_1$ gives
$$
       |B'(0)/B(0)|=\left|\sum_i(1-|\alpha_i|^2)/\alpha_i\right|
                       \ge e/(2r).
$$
It follows that $|\psi'(0)|\ge\delta e/(4Mr)$, so $v\in U$ by quarter. As $G(v)\in V$, in fact $|G(v)-v|<\delta/L$ and $\beta=\psi^{-1}(v)$ belongs to the same small cluster. In particular $|\beta|\le1.02r$ and Koebe growth implies $\delta\le2r|\psi'(0)|$.

On $|\zeta-\beta|\le r/32$ the pseudohyperbolic distances to the zeros are at most $r/22$. Thus $|G\psi(\zeta)-v|\le\delta/484$. The $\psi$-image of the same coordinate disk contains $D(v,\delta/320)$ by quarter and Koebe distortion $|\psi'(\beta)|\ge0.9|\psi'(0)|$. This gives a strict contraction in the hyperbolic metric and an attracting fixed point $y$ of $G$. The disk is in its basin, with $|v-y|\le\delta/484$. No repelling periodic point is in this disk. In particular
$$
             \delta/1000\le \inf_{x'\ \mathrm{repelling}}|x'-y|
                           \le |x-y|\le 2\delta .
$$
The quadratic map has at most one finite attracting cycle, of period at most $N$ if it occurs here. For each possible attracting point the distances $\delta$ are comparable by these inequalities, so there are $O(M^4)$ such repelling points per attracting point by separation. This costs $O(N M^4)$ in total.

## 3. Counting scales when there is a second mark

It remains to count $x$ for which there is $w\in V$ with $\delta/L\le |v-w|\le L\delta$. For each integer $j$, choose a maximal $s_j/128$-separated subset $P_j$ of $V$, $s_j=2^{-j}$, retaining all earlier points. This is possible starting with a singleton at all sufficiently negative $j$. Assign $x$ to $(j,t)$ with $s_j/2<\delta\le s_j$, $t\in P_j$, $|t-v|\le s_j/128$. Each pair holds $O(M^4)$ points by (2), since they lie within $2s_j$ of $t$ and have radii greater than $s_j/2$.

Put $J=\lceil\log_2 L\rceil+12$. At level $j$ the pairs with $t\notin P_{j-J}$ cost at most $|P_j|-|P_{j-J}|$. For $t\in P_{j-J}$ at least one of $v,w$ is at distance greater than $s_j/(4L)$ from $t$, and both are within $(L+1)s_j$. Approximate the farther one by a point of $P_{j+J}$ to accuracy $s_{j+J}/128$. This is a point distinct from $t$ in $D(t,(L+2)s_j)$. These disks are disjoint for distinct $t\in P_{j-J}$ by separation, and each contains no other point of $P_{j-J}$. Thus the number of these pairs is at most $|P_{j+J}|-|P_{j-J}|$. Summing both bounds over all $j$ costs at most $3J|V|$ by telescoping. This proves (1).

## 4. The tail for cycles

Count each exact cycle $C$ once and write $p_C$ for its period and $\mu_C$ for its multiplier. It follows that for $X\ge1$
$$
 A_X(c)=\sum_{\substack{X/2<p_C\le X\\|\mu_C|\ge M_0}}|\mu_C|^{-6}
       \le C',\qquad
 \lim_{X\to\infty} A_X(c)=0\quad\text{at every hyperbolic }c.       \tag{3}
$$
Indeed in each band divide (1) by $X/2$ and multiply by $M^{-6}$. The resulting bounds $O(M^{-1}\log(2M))$ are summable for $M=2^l M_0$, $l\ge0$. For a parameter with an escaping or attracted critical orbit its postcritical closure is a positive distance from the repelling points, which lie on the boundary of the filled Julia set. Thus every $R_x$ is bounded below at this parameter by the covering property off the critical values. By (2) only finitely many points in any fixed band occur over **all** periods. This proves (3) by dominated convergence. The [exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean) now gives $A_X\to0$ in every finite parameter $L^q$ on bounded disks.
