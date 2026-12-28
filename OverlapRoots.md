# A root difference with a sharp contact constant

Informal argument for review, 28 December 2026. I tried to evaluate $a=|M|/\pi$ by moving two copies in a coordinate from period three. This gives a family of explicit polynomial root sums with the desired value at one end. I find the sharp relative coefficient at the other end,
$$
                    \boxed{\displaystyle\frac{64}{15625\pi^4}} .
$$
The coefficient **before** dividing by the value at one is still proportional to $a$. A compactly supported profile intervenes on the smaller scale. It prevents recovering the value by continuation of a linear differential equation from that end.

Use $dm=dA/\pi$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, $L=D^2$. Write $J$ for the sum of squared root moduli with multiplicity. Put
$$
  C(x)=-2+x-x^2,\qquad G_h(x)=-2+hx-x^2,\qquad K=C^{-1}(M).
$$
For $h\in\mathbb C$ form the following polynomial of $z$,
$$
 H_{m,h}(z)=P_m(C(x))P_m(C(y)),\qquad x+y=h,\quad xy=z+2.
$$
It is monic of degree $2D$ by symmetry and the top term, with coefficients in $\mathbb Z[h]$. Equivalently take the resultant in $x$ of $x^2-hx+z+2$ and $P_m(C(x))$.

## 1. Result

The limit
$$
 B(h)=\lim_{m\to\infty}
 \frac{J(H_{m,h}^L-D^{2L})-J(H_{m,h}^L-D^L)}{2L\log D}              \tag{1}
$$
exists locally uniformly. For rational $h$ the polynomials can be cleared to integer polynomials. Then
$$
 \begin{aligned}
 B(1)&=a,\qquad B(h)=B(2-h),\\
 B(h)&=0\quad\text{if }\Re h\notin(0,2),\\
 \limsup_{h\to0}\frac{B(h)}{|h|^6}
     &=\frac{64}{15625\pi^4}\,a,\qquad
 \lim_{n\to\infty}4^{6n} B(4^{-n}u)=0\quad\text{for each fixed }u.
 \end{aligned}                                                       \tag{2}
$$
The same limsup holds for positive real $h$ and even for positive rational $h$. There is no nonzero linear ordinary differential operator with coefficients meromorphic at zero annihilating $B$ on a positive interval $(0,\eta)$, even in distributions. The relation of the first line to the [original root difference](CollisionRoots.md) is equality of limits. At $h=1$ we have $H_{m,1}=P_m^2$.

The choice of powers in (1) averages over the roots of unity of order dividing $L$. It gives one finite rule that does not require a generic target or a separate choice of phases for each $h$.

## 2. What is being measured?

In period three, if $T$ is the sum of the three points of a cycle, then $c=-T^2-T-2$. Thus $x=-T$ gives the coordinate $C$ above. See [the projection calculation](FoldedMarks.md) for the identity and for an issue with using single points of the cycle.

In the $z$-plane the set $G_h(K)$ is counted once or twice by the two solutions of $G_h(x)=z$. Write $N_h(z)$ for the number in $K$, with multiplicity. Then
$$
 \begin{aligned}
  \int N_h\,dm &= \int_K |h-2x|^2\,dm(x)=2a+|1-h|^2m(K),\\
  B(h)&=m\{N_h=2\}\\
      &=\frac12\int_{\mathbb C}|2x-h|^2
                          \mathbf1_K(x)\mathbf1_K(h-x)\,dm(x).       \tag{3}
 \end{aligned}
$$
The first equality of the first line is area change. For the second use $1-K=K$ and the two preimages under $C$. Thus, for example,
$m(G_h(K))=2a+|1-h|^2m(K)-B(h)$. The integral representation shows continuity by translation continuity in $L^1$, and substitution $x\mapsto1-x$ gives the stated symmetry.

Here is the strip responsible for the zero interval,
$$
             0\le\Re x\le1\quad(x\in K),
      \qquad\text{equality only at }x=0,1.                            \tag{4}
$$
For real $v\ne0$ one has $|P_2(-2+v^2+iv)|>2$. In fact with $s=v^2$ the squared modulus minus four is
$$
       s(s^7-8s^6+32s^5-76s^4+108s^3-76s^2+25).
$$
The polynomial in parentheses has no positive root, by [the exact Sturm check](check_overlap.py). The critical values satisfy $256z^3+368z^2+104z+23=0$ by elimination, hence have modulus strictly below two by comparison with the leading term. So the open set $|P_2|<2$ is connected, for example by pulling down a large level circle through the annulus free of critical values. It contains zero, so lies to the right of the parabola. Its closure contains $M$, which can meet the parabola only at $-2$. Now
$$
   \Re C(x)+2-(\Im C(x))^2=\Re x(1-\Re x)(1+4(\Im x)^2).
$$
This proves (4). In particular the common-region integral in (3) vanishes when $\Re h\le0$, and at the other end by symmetry.

## 3. Recovering the double region directly from the roots

Write $Q=P_m\circ C$, $H=H_{m,h}$. On any bounded range of $h$ the roots in (1) and the set $|H|\le D^2$ lie in a common disk. Indeed for large $|z|$ both inverse points under $G_h$ have large modulus and both factors escape faster than required. Use such a disk centered at zero for all integrals in $z$ below. For monic polynomials of equal degree with roots in that disk, circular integration gives
$$
        \frac{J(F)-J(G)}2=\int\log|F/G|\,dm .
$$
For $R=D,D^2$ one has uniformly
$$
 \frac1L\log|H^L-R^L|=\log\max(|H|,R)
                         +O_{L^1}(D\log D/L).                        \tag{5}
$$
Take $v=H/R$ and let $d$ be its distance to the nearest $L$-th root of unity. Then
$$
  c_0\min(d,1)\le\frac{|v^L-1|}{\max(1,|v|)^L}\le 2 .
$$
Outside $1/2\le |v|\le 2$ this is immediate. Invert if necessary and rotate to $v=r e^{i\theta}$ with $r\le1$, $|\theta|\le\pi/L$. Use $1-r^L\ge1-r$ and, if $r^L\ge1/2$, $1-\cos(L\theta)\gtrsim L^2\theta^2$. Inversion within the annulus changes distances to the grid by bounded factors. By monicity,
$$
      \log^-d\le\log R+2D\log^-\operatorname{dist}(z,Z),
         \qquad Z=\{H^L=R^L\}.
$$
Here $\log^-t=\max(0,-\log t)$. The integral of the last negative logarithm is $O(1+\log(2DL))$ by the union bound for disks about at most $2DL$ zeros. This proves (5).

Consequently (1) before the limit differs by $O(D/L)$ from the integral of a function between zero and one, equal to one for $|H|\le D$ and zero for $|H|\ge D^2$, linear in $\log|H|$ between them. Pull this integral back by $G_h$ with weight $|h-2x|^2/2$. Whenever $x,h-x\in K$ the function is one for $D\ge4$. On every bounded disk of $x$,
$$
              D^{-1}\log|Q(x)|\longrightarrow g_M(C(x))
                                \quad\text{in }L^1,                    \tag{6}
$$
where $g_M$ is the exterior Green function extended by zero. Outside $K$ this is escape-rate convergence. Inside, almost every parameter is attracting by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), and its attracting cycle misses zero apart from the countable set of centers. The pullback of the exceptional null set is null by area change. Thus convergence holds almost everywhere. The positive parts are uniformly bounded on compact disks by the recursion. For the negative parts factor $Q$ into $2D$ linear factors and use the uniform local $L^2$ bound for each translated negative logarithm.

If one of the two limiting Green functions exceeds $\eta>0$ and $|H|\le D^2$, the sum of the two errors in (6) in absolute value exceeds $\eta/2$ for large $m$. The area of this exception tends to zero uniformly in $h$ since both arguments range over a fixed disk and $x\mapsto h-x$ preserves area. The remaining discrepancy outside the double region requires a Green function in $(0,\eta]$. Its area tends to zero with $\eta$, again uniformly. This proves (1) and (3).

## 4. Simultaneous root depth and shift

In fact the finite expression $B_m$ on the right side of (1) resolves the peaks in (2) without an iterated limit. Put $\delta=4^{-n}$. For any fixed $R$,
$$
 \sup_{|h|\le R\delta}|B_m(h)-B(h)|=o(\delta^6)
          \qquad\text{if }m/n^2\to\infty.                             \tag{7}
$$

First, on any bounded disk,
$\int\log^-|Q|\,dm=O(m)$. For $P_m$ itself this holds in every finite $L^v$ norm. Its zeros are simple and at them $|P_m'|\ge e^{-C m}$ by the [center derivative estimate](RootMellin.md#1-estimates-at-the-centers). At each zero Cauchy estimates give second derivative at most $e^{C m}$ on a disk of radius $e^{-C m}$ after increasing $C$, since the critical orbit there stays bounded through step $m$. On disks of radius $e^{-C' m}$ with $C'$ large they thus give $|P_m(c)|\ge e^{-C''m}|c-b|$ at the root $b$ and nearby. Take disjoint such disks by the same estimate on twice the radius. Outside use the minimum modulus principle, and inside sum the integrals over at most $2^m$ disks. To pass to $Q$ the inverse area density for $C$ is $1/(2|c+7/4|)$, so Hölder with $v=3$ suffices.

On a bounded parameter disk $\log^+|P_m|=Dg_M+O(1)$ by telescoping. Put $s=D^{-1/2}$ and $K_s=\{g_M\circ C\le s\}$. If $|H|\le D^2$ and one inverse point is outside $K_s$, the other has $\log^-|Q|\ge\sqrt D/2$ for large $m$. This costs $O(m/\sqrt D)$ area including the bounded Jacobian. Along with (5), it remains to consider $x,h-x\in K_s$.

Both these points are $O_R(\delta)$ in modulus. Indeed they tend uniformly to zero by (4) and compactness. Moreover any $x\in K_s$ tending to zero with $|x|\ge\delta$ has argument tending to zero. Take $j\le n$ with $4^j|x|\in[1,4]$ and pass to a limit $4^j x\to t$. By [cosine scaling](TipMass.md#3-the-centers-that-carry-the-mass),
$$
       P_{j+b}(C(x))\longrightarrow 2\cos(2^b\sqrt{2t/3})
$$
for each fixed positive integer $b$. All these limits have a common bound from the escape estimate and $2^{j+b}s\to0$, so $t$ is positive real. Since the two points sum to $h$ the claim follows. The weight in (3) is now $O_R(\delta^2)$.

It remains to prove
$$
             m\big((K_s\setminus K)\cap B(0,C_R\delta)\big)
                          =o(\delta^4).                               \tag{8}
$$

### Finite stopping in the tip estimate

It suffices to prove the analogous statement on a fixed annulus about $-2$ of radii comparable to $\delta$ for $\{g_M\le s\}\setminus M$. The inverse coordinate at zero has derivative one. To fill in the disk sum over scales $4^{-j}$, $n-O_R(1)\le j\le 3n$, with uniform little-oh since $m/j^2\to\infty$ along every such sequence. The smaller disk costs $O(\delta^6)$ even with no restriction.

Use [TipMass §§1–5](TipMass.md#1-the-orbit-is-forced-to-visit-a-very-small-disk) on the annulus, with $\xi=2^{-n}$, so $\xi^8=\delta^4$. We explain why the upper bound for $M$ there gives the same bound for $\{g_M\le s\}$. The orbit is uniformly bounded through time $m/3$ by the escape estimate. Thus the comparison with the Green function at $-2$ still gives $|\Im u|\lesssim \xi$ for every orbit entry through $m/4$, using at least $n$ further steps. The initial blocks near $-2,2,2,\ldots$ and all finite diameter estimates there apply unchanged. The initial block comparison can use error growth $4e+e^2+O(\xi^2)$ for the discrepancy $e$, giving $O_B(4^i\xi^2)$ through step $i\le m_0=n-C'_B$ by taking $C'_B$ large.

Use the small threshold $B\xi$ and deep threshold $D_0\xi^2$ there, with $D_0$ fixed large after $B$. The ordinary blocks preceding small visits have lengths $m_0+j_i$, $j_i\ge0$. Stop at the first deep visit, or at $N=\lceil A n\rceil$ small visits, or when an ordinary block lasts $m_0+N$ steps. For fixed $A$ this uses $O_A(n^2)$ steps. The two extra stopping rules cost $o(\xi^8)$ for $A$ sufficiently large.

* At $N$ small visits with none deep the diameter at fixed itinerary is bounded by $C_B\xi^3(c_BD_0)^{1-N}\lambda^{-\sum j_i}$, by using terminal distance $2B\xi$ in [TipMass §2](TipMass.md#2-a-summable-estimate-over-all-itineraries). Here $\lambda>\sqrt2$ is the product bound for extra ordinary steps. The count is at most $4^{N-1}2^{\sum j_i}$. Summing squared diameters costs $O_{B,D_0}(\xi^6\rho^N)$ with some $\rho<1$.
* For the long ordinary block after $b<N$ small visits use the partial product bound for the final block. The terminal distance is bounded by an absolute constant. This gives diameter at most $C_B(c_BD_0)^{-b}\lambda^{-N-\sum_{i\le b}j_i}$, with count at most $4^b 2^{N+\sum_{i\le b}j_i}$. The sum of squares is $O_{B,D_0}((2/\lambda^2)^N)$ by the same geometric sums.

All other stops use the summable deep-visit bounds. Up to arbitrarily small normalized area they localize to a finite collection of disks of radius $O(\delta^2)$ at the tip centers. The [restart after escape](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape) on a compact set of escaping scaled parameters also applies. First take its fixed $k$ returns, which require only $O_k(n)$ steps. After the large divided difference in that proof restart with the finite rules above. The two extra costs still vanish after division by $\xi^8$ for each fixed $k$, and the deep-visit contribution on that compact is bounded in the limit by $O_E(d^2 e^{-4\eta d})$ for $d=2^{k-1}$ as there. Letting $k$ increase excludes the scaled exterior. On the scaled $M$ the lower bound for $M$ itself already exhausts its area by [TipMass (7)](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). This proves the same local limit on every fixed disk and hence (8). Together the estimates give (7).

## 5. Why only one pair can contribute at full size

Write $\delta=4^{-n}$, $U=3\pi^2/8$. Index the centers by positive dyadic rationals $r=q_r2^{-j}$ with $q_r$ positive odd, $j\in\mathbb Z$. Put
$$
 t_r=U r^2,\qquad d_r=t_r4^{-j}=\frac{t_r^2}{U q_r^2}.
$$
Let $x_{r,n}$ near zero correspond under $C$ to the real root $b$ of $P_{n+j}$ with $(b+2)/\delta\to t_r$. Existence and local uniqueness follow from the cosine limit. By [TipMass (6)–(7)](TipMass.md#3-the-centers-that-carry-the-mass), on bounded sets
$$
      \mathbf1_K(x_{r,n}+\delta^2 z)\longrightarrow
                  \mathbf1_{d_r M}(z)\quad\text{in }L^1.               \tag{9}
$$
Indeed $C$ at this scale induces a change of the scaled coordinates converging in $C^1$ to the linear change, so this follows by continuous approximation. In $|x|\le R\delta$ the portion of $K$ outside a finite list of disks of radii $O(\delta^2)$ about these centers has area at most $\eta\delta^4$ for all large $n$, for any $\eta>0$ with a suitable fixed list.

There can be several representations of a fixed number as $t_r+t_s$. What separates the pairs is a growing correction to the center positions,
$$
     x_{r,n}=\delta t_r+\frac{n}{6}\delta^2 t_r^2+O_r(\delta^2).
                                                                         \tag{10}
$$
To prove this write $c=-2+d$ and let $\beta$ be the fixed point near 2, with multiplier $\lambda=2\beta=4(1-d/6+O(d^2))$. Take the linearization $F_c$ with $F_c(0)=\beta$, $F_c'(0)=1$, $F_c(\lambda z)=f_c(F_c(z))$. This is analytic in the parameter on compact $z$-sets. Indeed iterate the local inverse branch fixing $\beta$ and multiply the displacement by $\lambda^k$. Successive differences are geometrically summable on a common small disk by contraction with constant $b$ satisfying $|\lambda|b^2<1$. Invert the limiting coordinate there and use the functional equation to reach any compact set. At $-2$ the function is $2\cosh\sqrt z$.

The inverse local coordinate of $P_1(c)$ is $-8d/3+O(d^2)$, by subtracting $\beta$. At the root $b$ in question we thus have
$$
      \lambda^{n+j-1}(-8d/3+O(d^2))=-\pi^2 q_r^2/4+O_r(d),
$$
because the argument tends to this simple zero of $F_{-2}$ and the zero varies analytically. Expanding gives
$d=\delta t_r(1+nd/6+O_r(d+n^2d^2))$. Since $x=d+O(d^2)$, substitution gives (10).

Consequently the sums $x_{r,n}+x_{s,n}$ for distinct unordered pairs in any fixed finite list are separated by distances much larger than $\delta^2$. Indeed equal first and growing second coefficients would give equal sums and sums of squares and hence the same unordered pair.

For $r\ne s$ let $h_n=x_{r,n}+x_{s,n}$. The entire profile, uniformly for $v$ in a fixed compact set, is
$$
 \lim_{n\to\infty}\frac{B(h_n+\delta^2v)}{\delta^6}
              =(t_r-t_s)^2\, m\big(d_rM\cap(v-d_sM)\big).           \tag{11}
$$
To see this, use (3). Both points $x,h-x$ have size $O(\delta)$ as in §4. If either misses the finite list, the contribution is $O(\eta\delta^6)$. Enlarge the list to include the given pair, using disks large enough to contain the limiting copies with room. Among the remaining terms only this pair can contribute by (10). The equal integrals for the two orderings cancel the factor $1/2$. In one ordering put $x=x_{r,n}+\delta^2 z$, so the other point is $x_{s,n}+\delta^2(v-z)$. Formula (9) then proves (11), since translation preserves each $L^1$ error. Send $\eta$ to zero. The same argument for a repeated label gives zero by the weight in (3).

For $h=\delta u$ with $u$ fixed no sum of centers from a fixed list comes within $O(\delta^2)$, even if $u=t_r+t_s$, because the second term in (10) grows in units of $\delta^2$. This proves the last assertion in (2).

## 6. Evaluating the sharp ratio

Take any $h\to0$, choosing $n$ so $1\le |h|/\delta<4$. For a fixed finite list at most one unordered pair contributes. If it contributes along a subsequence then $h/\delta\to t_r+t_s$ there. Use the smaller of the two areas in (11) for the upper bound, with the same arbitrarily small tail error. For $t_r>t_s$ and $u=t_s/t_r$ this bounds the contribution to $B(h)/|h|^6$ in the limit by
$$
       \frac a{U^2}\frac{(1-u)^2}{(1+u)^6}
                            \min(q_r^{-4},u^4 q_s^{-4}).              \tag{12}
$$
The factor after $a/U^2$ is at most $9/15625$.

* For $u\le1/4$ use $f(u)=u^4(1-u)^2/(1+u)^6$, increasing through $1/2$ and with $f(1/4)=9/15625$.
* For $u>1/4$ and $q_s\ge3$ the bound is $f(1/2)/81=1/(729\cdot81)$. With $q_s=1$ we must have $q_r>1$. If $q_r\ge5$, use $(3/4)^2/(5^4(5/4)^6)$. If $q_r=3$, the only choice is $u=4/9$, which gives at most $(5/9)^2/(81(13/9)^6)$. These bounds are strictly smaller.

Take $r=1,s=1/2$, so $t_r=U$, $t_s=U/4$, $d_r=U$, $d_s=U/16$. Since $M$ contains the disk of radius $1/4$ about zero and lies in the disk of radius two, $-M/16$ lies inside $M$. Thus the smaller area bound is **attained** at $v=0$ in (11), and even throughout $|v|<U/8$. This gives $9a/(15625 U^2)$ as claimed. One may round $h_n$ to any real dyadic grid of mesh $o(\delta^2)$, for instance $2^{-5n}$. Together with $m=n^3$, (7) now gives a single sequence of finite algebraic root tests at the maximum.

## 7. A limitation on continuation

Suppose $\sum_j p_j(h)B^{(j)}(h)=0$ on a sufficiently short positive interval, with finitely many meromorphic germs $p_j$ at zero, some nonzero. Use the winning pair in §6. In the coordinate $h=h_n+\delta^2 v$ the function $\delta^{-6}B(h)$ converges locally uniformly for real $v$ to a nonzero compactly supported function by (11). Its derivatives converge in distributions. For each nonzero coefficient write $p_j(h)\sim c_jh^{e_j}$ and let $e=\min_j(e_j-2j)$. The rescaled coefficients
$$
              \delta^{-e-2j}p_j(h_n+\delta^2 v)
$$
converge smoothly on compact intervals to constants, including a nonzero one because $h_n/\delta\to5U/4$. The limit would satisfy a nontrivial constant-coefficient equation. Its Fourier transform would be continuous and supported on the finite zero set of a nonzero polynomial, impossible.

This explains why ordinary linear continuation in $h$ cannot turn the known zero interval into a value for $B(1)$. It places no restriction on which constants could occur at $1$. In particular the sharp coefficient calculation determined a ratio. The height of its plateau still contains the original area. The analytical arguments here are informal. The [finite checks](check_overlap.py) use exact arithmetic.
