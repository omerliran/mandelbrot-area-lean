# A linear bound for the sum over an entire period

Informal proof, 27 December. Write $f_c(z)=z^2+c$. Count each cycle $C$ of exact period $p$ once and write $\mu_C=(f_c^p)'(z)$ on it. Define the rational function
$$
 Z_p(c,w)=\sum_{C:\,{\rm per}(C)=p}\frac1{\mu_C-w}.
$$
We prove that for some $r>1$ and every fixed disk $B$ in the parameter plane
$$
 \boxed{\displaystyle\sup_{|w|\le r}\int_B |Z_p(c,w)|\,dA(c)
                        \le C_B p .}                                     \tag{1}
$$
The number of summands grows exponentially. The sum must be taken **before** the absolute value. We also obtain this bound when only repelling cycles are included, and for the sum of the absolute **squares of the reciprocals of the multipliers** of repelling cycles.

Two consequences are useful for the signed correction.

* For the [root averages](RadialSum.md#the-area-quadrature), $|S_p(q)-A_p|\le C p\,r^{-q}$ after a possible decrease of $r$. Thus logarithmically many angular samples per period suffice to control the total quadrature error through a period cutoff. This estimate does not control the omitted area.
* Explicit rational functions of the parameter alone, made from fixed point resultants in a single interval of iterate lengths, converge in $L^1(B)$ to the indicator of $M$ times $\log 2$. No matching of conjugates is needed to construct them. Computing their limiting integral still requires a new argument.

## 1. Inverse branches at strong repellers

Fix $\epsilon>0$. Uniformly for $c$ in a bounded parameter disk,
$$
 \sum_{\substack{f_c^p(z)=z\\ |(f_c^p)'(z)|\ge1+\epsilon}}
                  |(f_c^p)'(z)|^{-2}\le C_\epsilon p^2.                  \tag{2}
$$
Here the sum is over points. Constants can depend on the disk.

Put $F=f_c^p$ and $V=\{f_c^j(0):1\le j\le p\}$, which contains all finite critical values of $F$. All periodic orbits lie in a common disk of radius $L$. There is $K>1$ independent of $p$ such that two distinct points in (2) are at least $K^{-p}$ apart. Indeed on a disk of radius $D^{-p}$ about a periodic point all the first $p$ images are within distance one of its orbit, by induction with $D>2L+2$. In the concentric disk of half that radius the quadratic remainder in $F(z+h)-F(z)$ is bounded by $2(L+1)D^{2p}|h|^2$ by Cauchy. At a point of (2), $|F'(z)-1|\ge\epsilon$. This proves the separation by increasing $K$.

At most $p$ points are within $K^{-p}/3$ of $V$. For every other point put
$$
 s_z=\min(1,\operatorname{dist}(z,V)),\qquad r_z=\delta s_z.
$$
The inverse branch $h_z$ fixing $z$ is defined on $B(z,s_z)$ by the covering property off critical values. Choose $\delta>0$ so small that on $B(z,4r_z)$ it has derivative norm strictly below one, by Koebe distortion and $|h'_z(z)|\le(1+\epsilon)^{-1}$.

The images $h_z(B(z,r_z))$ are disjoint. If two intersect, the centers have distance less than $r_z+r_{z'}$, since the small images lie in their own disks. Choose $r_z\ge r_{z'}$. Both inverse branches agree at the forward image of a common point and hence throughout the intersection of their enlarged disks. This puts two fixed points in the contraction disk of $h_z$, a contradiction.

Each image has area at least $\pi r_z^2/|F'(z)|^2$ by the mean square estimate. On that image $\min(1,\operatorname{dist}(\cdot,V))$ is comparable to $s_z$ by the Lipschitz property, and is at least $K^{-p}/6$. Thus the sum of the inverse squares is bounded, up to a constant and the $p$ excluded points, by the integral of $\min(1,\operatorname{dist}(\cdot,V))^{-2}$ on $B(0,L+1)$ with those tiny neighborhoods of $V$ deleted. Outside the unit neighborhoods this costs bounded area. Inside, sum the annular integrals of inverse squared distances around at most $p$ points. Each costs $O(p)$, proving (2).

For cycles of exact period $p$ divide (2) by $p$.

## 2. All the weak multipliers together

Let $g_U$ be the [inverse multiplier map](https://arxiv.org/pdf/1505.05422#page=2) of an attracting component $U$, and let $a_U=g_U(0)$. Write $A_p=\sum_{p(U)=p}|U|$. We use the [common multiplier sheets](MultiplierSheets.md) and the [derivative bound](RadialSum.md#absolute-convergence-of-the-signed-correction). There are $R>1$ and $D<\infty$ independent of the period such that the sheets are analytic past the closed disk of radius $R$ and
$$
       |g'_U(w)|\le D |g'_U(0)|\quad(|w|\le R),
       \qquad \pi|g'_U(0)|^2\le |U|.                                  \tag{3}
$$
Univalence outside the unit disk is unnecessary.

Here is why these sheets account for the whole sum. Over the generic parameter field the product $P_p(c,w)=\prod_C(\mu_C-w)$ is a polynomial in $c,w$ by integrality of periodic points and invariance under field automorphisms. At large $|c|$ all the periodic points satisfy $z^2=-c+O(\sqrt{|c|})$ by escape, so the leading coefficient in $c$ is independent of $w$. For a generic $|w|<1$, its roots in $c$ are exactly the $g_U(w)$ of period $p$, with multiplicity one. Indeed a cycle with multiplier in the open disk is simple as a periodic point, admits no competing attractor, and the multiplier is a conformal coordinate. Parameters with collisions of other periodic points can be left out in this generic argument. Conversely polynomial roots at a special parameter come from limits of cycles, by continuity of the roots and boundedness. Continuing the polynomial identity gives
$$
 P_p(c,w)=L_p\prod_{p(U)=p}(c-g_U(w)),\qquad
 Z_p(c,w)=-\partial_w\log P_p(c,w)
          =\sum_{p(U)=p}\frac{g'_U(w)}{c-g_U(w)}                        \tag{4}
$$
through $|w|\le R$, with $L_p$ constant. Values at collisions are interpreted rationally in $c$.

Choose $1<r<R$. By changing variables with multiplicity in (4), for any nonnegative measurable $H$,
$$
 \int_{\mathbb C}\ \sum_{C:\,|\mu_C|<R} H(\mu_C)\,dA(c)
 =\sum_{p(U)=p}\int_{|v|<R}H(v)|g'_U(v)|^2\,dA(v)
 \le \frac{D^2 A_p}{\pi}\int_{|v|<R} H(v)\,dA(v).                    \tag{5}
$$
Only exact period $p$ is included. The equality counts inverse images with their generic multiplicities, so branch values and the finitely many parameters with nonsimple periodic points do not matter. In particular, use $H(v)=1/|v-w|$ or $H(v)=1$ for the entire weak part. The bounds are uniform for $|w|\le r$. Combining with (2) proves the assertion on the inverse squares of the repelling multipliers, by using $H(v)=\mathbf1_{|v|>1}$ in (5).

## 3. Removing the unknown constant term

For $|\mu_C|\ge R$ and $|w|\le r$,
$$
 \left|\frac1{\mu_C-w}-\frac1{\mu_C}\right|
 \le \frac{r}{1-r/R}|\mu_C|^{-2}.
$$
Equations (2) and (5) therefore give
$$
    \sup_{|w|\le r}\|Z_p(\cdot,w)-Z_p(\cdot,0)\|_{L^1(B)}\le C_B p .
$$
To control the missing constant use the polynomial fixed point formula. For generic $c$ the sum of $1/((f_c^p)'(z)-1)$ over fixed points of the iterate vanishes by the residue theorem applied to $1/(f_c^p(z)-z)$. Splitting by least period and using partial fractions gives
$$
 Z_p(c,1)=-\sum_{\substack{d\mid p\\d>1}}\frac1{d^2}
                        \sum_{v^d=1}v Z_{p/d}(c,v).
$$
For every $d>1$ the constant $Z_{p/d}(c,0)$ drops out because the roots sum to zero. Thus the right side has norm at most $C_B p\sum_{d>1}d^{-2}$. This proves (1) by the difference estimate. Removing the attracting terms costs at most $C A_p$ by (5). Unit modulus occurs on a null set, also by (5).

## 4. Cancellation among components of one period

For $B$ large enough to contain all $g_U(w)$ for $|w|\le r$, centered at zero, (4) gives
$$
 \pi\sum_{p(U)=p}\overline{g_U(w)}g'_U(w)=-\int_B Z_p(c,w)\,dA(c).
$$
Indeed the integral of $1/(c-b)$ is $-\pi\bar b$ for $b\in B$, by circular integration. Replacing $\overline{g_U(w)}$ by $\bar a_U$ costs at most $C A_p$ in the sum by (3). Thus $H_p(w)=\sum_{p(U)=p}\bar a_U g'_U(w)$ is holomorphic and bounded by $C p$ there. More generally the same reasoning with a compactly supported smooth function $h$ gives
$$
 \sup_{|w|\le r}\left|\sum_{p(U)=p}h(a_U)g'_U(w)\right|
            \le C_B p\|\nabla h\|_\infty
$$
for functions supported in $B$, by the Cauchy integral formula with area term. In particular, with $b_{Uk}=[w^k]g_U(w)$,
$$
                 \left|\sum_{p(U)=p} k b_{Uk}\bar a_U\right|
                          \le C p r^{-k}\quad (k\ge1).                    \tag{6}
$$

On the annulus $r^{-1}\le|w|\le r$, the function
$$
 J_p(w)=\pi w\sum_{p(U)=p} g'_U(w)\overline{g_U(1/\bar w)}
$$
is holomorphic and bounded by $C p$, by subtracting the centers in the reflected factor and using (3) again. Its constant Laurent coefficient is $A_p$. Averaging over the $q$th roots of unity retains only multiples of $q$, so
$$
 \boxed{\displaystyle |S_p(q)-A_p|\le C p\, r^{-q}.}                    \tag{7}
$$
For instance $\sum_{p\le m}S_p(q)$ differs from the corresponding area by $O(m^2r^{-q})$. The same holds for samples in any rotation of the grid.

For $p\ge3$ even the squared-position trace
$$
 \sum_{p(U)=p}\left(g_U(w)\overline{g_U(1/\bar w)}-|a_U|^2\right)
$$
is bounded by $C p$ on that annulus. Integrate $H_p$ for each linear term and use (3) for the quadratic term. The argument is unchanged with $g_U(\rho w)$ and $g_U(\rho/\bar w)$ for $0\le\rho\le1$. Hence a difference of two such sums has the same quadrature bound without ever inserting the centers. These statements also hold for $p=1,2$.

## 5. A rational approximation directly in the parameter plane

For $N\ge2$ put $u=N^{-4}$ and
$$
 Q_N(c)=\sum_{N<n\le2N}\frac1n
                   \sum_{f_c^n(z)=z}\frac{u}{u-(f_c^n)'(z)} .
$$
These are sums of logarithmic derivatives of resultants at a single rational argument. They belong to $\mathbb Q(c)$. On any fixed disk $B$,
$$
 \boxed{\displaystyle
 \|Q_N-\log(2)\mathbf1_M\|_{L^1(B)}
 \le C_B\left(N^{-2}+\sum_{p\ge1} A_p
            \min\left(1,\frac{p(1+\log N)}{N}\right)\right).}          \tag{8}
$$
We use the [exceptional-area result](swarm/exceptional/ZeroExceptional.lean) only to identify the indicator. The right side tends to zero by summability of the areas. The same estimate holds if $u$ has any phase and modulus $N^{-4}$, and for the indicator of the attracting locus without exceptional nullity.

For the repellers of exact period $p$ in the $n$th iterate put $q=n/p$. If $q=1$, (1) for the repelling sum gives cost $O_B(|u|p)$. If $q\ge2$ use $|u/(u-\mu^q)|\le2|u|/|\mu|^2$ and the inverse square estimate. Including the factor $p/n$ gives total cost at most
$$
     C_B |u|\sum_{N<n\le 2N}\sum_{q\mid n} n/q^2=O_B(N^{-2}).
$$

On a component of exact period $p$ with multiplier $v$ the attracting part is
$$
 \sum_{N/p<q\le2N/p}\frac1q\,\frac{u}{u-v^q}.
$$
Replacing the last fraction by one gives $\log 2+O(\min(1,p/N))$ by harmonic summation. For the cost use
$$
 \int_{|v|<1}\left|\frac{v^q}{u-v^q}\right|\,dA(v)
     \le C\min\left(1,\frac{1+|\log|u||}{q}\right).
$$
On $|v|^q\ge2|u|$ bound the integrand by two and use the area of the annulus. For $|v|^q\le |u|/2$ integrate $2|v|^q/|u|$ directly to get $O(1/q)$. In between use $s=v^q/u$, whose inverse area element summed over branches is $|u|^{2/q}|s|^{2/q-2}dA(s)/q$. The remaining singularity $|1-s|^{-1}$ is integrable. By (3) and the bounded harmonic sum in the indicated range this gives (8).

## 6. What is left at the endpoint

Let $K=(155X-298Y+143Z)/576$ in [the signed decomposition](RadialSum.md#absolute-convergence-of-the-signed-correction). For any fixed disk centered at zero containing $M$ in its interior the sum of the corrections from periods at least three is
$$
 \lim_{N\to\infty}\frac1{\log 2}\int_B Q_N(c)\,dA(c)-K .
$$
The estimate for the repelling part has no period-tail hypothesis. The attracting part of (8) still depends on the distribution of $A_p$. Also, complex integration of a rational function over a disk is not a holomorphic trace at infinity. Even a single simple pole introduces its conjugate location. Thus (1) removes an exponential loss in quadrature and (8) justifies a parameter-space limit. Neither evaluates the remaining scalar in finite form.

[An endpoint calculation with double poles](ReciprocalTrace.md) explains what is lost when the fixed point identity is used at multiplier one and how differentiation preserves the mass of colliding poles.
