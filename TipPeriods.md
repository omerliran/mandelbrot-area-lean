# One inverted period and an absolutely summable error

Informal mathematics. Write $dm=dA/\pi$, $x_j=f_c^j(0)$ for $f_c(z)=z^2+c$, and $\mathcal H_d$ for the union of attracting components of exact period $d$. Here an attracting component means a connected component of the open parameter locus with an attracting cycle. Set
$$
  a_d=m(\mathcal H_d),\qquad
  B_n=\int_{\mathcal H_n}\frac{dm(c)}{|c+2|^4}.
$$
Thus $B_n$ is ordinary normalized area after applying $c\mapsto 1/(c+2)$ to **one** period. We will prove
$$
 \boxed{\displaystyle
       \sum_{n\ge1}\left|B_n-\frac2{27}\sum_{d\mid n} a_d\right|
                                          <\infty .}             \tag{1}
$$
The [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) gives $\sum a_d=a=m(M)$. Consequently
$$
       \lim_{N\to\infty}B_{N!}=\frac{2a}{27},\qquad
       \lim_{q\to\infty,\ q\ {\rm prime}} B_{h q}
               =\frac2{27}\sum_{d\mid h}a_d \quad (h\ge1).           \tag{2}
$$
For $h=1,2$ the latter values are $1/36$ and $7/216$, respectively. The argument sharpens the logarithmic area law in [TipMass](TipMass.md) to a comparison of entire lists of periods. Sections 6 and 7 show exactly what an explicit signed trace misses. Section 8 extracts period areas by contour integration with no contribution from the summable error. We still seek an independent evaluation of the first limit.

## 1. Annuli and a uniform selection of centers

Set $T=3\pi^2/8$, $\xi=2^{-m}$ and consider
$$
 {\cal A}_m=\{c:T/2\le |t|<2T\},\qquad
 t=4^m(c+2).
$$
These annuli partition a punctured neighborhood of $-2$ for $m\ge m_0$. Fix
$$
              H=\lfloor m/10^4\rfloor,\qquad U=2^H .
$$
We track the dependence on $m$ only for sufficiently large $m$. An exponentially small error is one bounded by $C e^{-\kappa m}$ for some positive absolute $C,\kappa$.

### 1.1. The real grid

For $0\le j\le H$ and odd positive $r$ let
$$
   t_{jr}=T r^2 4^{-j},\qquad p=m+j+1,\qquad
   Y_j(t)=2\cos(2^j\sqrt{2t/3}).
$$
Keep only $T/2<t_{jr}<2T$. For each odd $r$ there is a unique $j\ge0$ with this property before truncation. No equality at the endpoints is possible, since a square of an odd integer is not an odd power of two. The retained values are separated from each other and both endpoints by at least $T4^{-H}/2$, by clearing denominators. For each there is one center $b=b_{m,j,r}$ of exact period $p$ satisfying
$$
              4^m(b+2)=t_{jr}+O(2^{-m}).
$$
It is real. At this center put
$$
  R=x_p'(b),\qquad J=(f_b^{p-1})'(b),\qquad \Delta=(R J)^{-1}.
$$
The first prime is parameter differentiation, the second is spatial. Uniformly for the indicated grid, with relative errors $O(2^{-m/3})$,
$$
 \begin{aligned}
 R&\sim 4^m Y'_j(t_{jr}),\quad Y'_j(t_{jr})^2=\frac{2\cdot4^j}{3t_{jr}},&
 R/J&\sim 2/3,\\
 \Delta&\sim t_{jr}\,4^{-j}\xi^4,&
 \frac{|\Delta|^2}{|b+2|^4}&\sim\frac1{T^2 r^4}.                    \tag{3}
 \end{aligned}
$$

### 1.2. Uniform location and derivative estimates

Write $P_k=x_{k+1}$ and $Z_m(t)=P_m(-2+4^{-m}t)$. On every fixed compact set,
$$
                  Z_m(t)-Y_0(t)=O(3^{-m}).                         \tag{4}
$$
Indeed the initial local boundedness follows as in [TipMass §3](TipMass.md#3-the-centers-that-carry-the-mass) by comparing to the orbit at $-2$. Both functions take value two at zero for $m\ge1$, and $Z_m'(0)=-2/3+O(4^{-m})$ by differentiating the recurrence. On a sufficiently small fixed disk the quadratic remainder of the difference after subtracting its linear term and dividing by $t^2$ has supremum $s_m$ satisfying
$$
            s_{m+1}\le(5/16)s_m+C4^{-m}.
$$
Indeed $Z_{m+1}(t)=Z_m(t/4)^2-2+4^{-m-1}t$ and $Y_0$ satisfies the same equation without the last term. The factor $Z_m(t/4)+Y_0(t/4)$ is bounded by five there with uniformly bounded derivative. This proves (4) on the small disk and the same recursions extend the rate to any fixed compact set.

If $c\in{\cal A}_m\cap M$, then $P_m(c)$ has imaginary part $O(\xi)$ by [TipMass §1](TipMass.md#1-the-orbit-is-forced-to-visit-a-very-small-disk). Its modulus is at most two. Consequently $t$ approaches $[T/2,2T]$, since $\cos z\in[-1,1]$ implies $z$ real. The derivative $Y'_0$ is nonzero throughout that interval. The reality symmetry and (4) then show $|\Im t|\le C\xi$.

For $t$ with $\Re t\in[T/3,5T/2]$ and $|\Im t|\le 2^{-m/4}$, all $Y_j(t)$ up to $j=H$ are bounded by $2+o(1)$. From (4), propagation through at most $H$ squarings gives
$$
   P_{m+j}(-2+4^{-m}t)=Y_j(t)+O(5^H3^{-m})
                            =Y_j(t)+O(2^{-3m/2}).                   \tag{5}
$$
At each step the difference of squares costs at most five by induction, and the added perturbation is $O(4^{-m})$. The same estimate holds for bounded negative $j$ by rescaling (4). In the inner half of the thin strip, away from its ends, the derivative error is $O(2^{-5m/4})$ by Cauchy. At each retained zero $t_{jr}$, $|Y_j'|\asymp2^j$, with second derivative $O(4^j)$ locally. Rouché on the circle of radius $2^{-m}$ gives the asserted unique real root. The same comparison works for radius $2^{-m/2}$. More precisely, for $-C_0\le j\le H$ and $c$ in the part of $M$ under consideration, the bound
$$
                    |P_{m+j}(c)|\le U\xi^2
$$
forces $|t-t_{jr}|\le C 2^{-3m/2-j}$ for some retained zero, by (5) and the simple separated zeros of cosine in its own argument. Negative $j$ have no such zeros because their first positive zero is at least $4T$. The gap from the endpoints ensures the chosen zero is retained. The derivative estimate throughout the $2^{-m}$ disk now gives
$$
                   |c-b|\le C U 2^{-j}\xi^4.                      \tag{6}
$$

For $k\le \lfloor m/2\rfloor+2$ the critical marks at $b$ differ from those at $-2$ by $O(4^k\xi^2)$, since the center orbit is bounded by two. A proper divisor of $p$ is at most $p/2$, and the same error is still $o(1)$ through $p/2$, proving exact period. In the parameter derivative formula for $R$ the first $\lfloor m/2\rfloor$ terms have sum
$$
   J\sum_{i=0}^{\lfloor m/2\rfloor-1}\frac1{(f_b^i)'(b)}
       =J(2/3+O(m2^{-m})),
$$
by comparison with $1-\sum_{i\ge1}4^{-i}$. Each remaining term, written as a suffix derivative, is bounded by $4^{p-1-i}$ at index $i$. Their sum is $O(4^{m/2+H})$, negligible relative to $|R|\asymp 4^m2^j$ from (5). This proves all of (3).

### 1.3. What the grid omits

Take the disks
$$
              {\cal D}_{m,j,r}=\{b+\Delta w:|w|<U^3\}.
$$
They are pairwise disjoint and contained in the annulus by (3) and the grid spacing. We have
$$
   \int_{({\cal A}_m\cap M)\setminus\bigcup_{j,r}{\cal D}_{m,j,r}}
          |c+2|^{-4}\,dm(c)\le C e^{-\kappa m}.                    \tag{7}
$$
Indeed use [TipMass §2](TipMass.md#2-a-summable-estimate-over-all-itineraries) with its fixed constants $B,D$ and $\lambda>\sqrt2$. Except for ordinary area bounded by
$$
              C\xi^8\left((2/\lambda^2)^H+U^{-2}\right)
$$
and a null set, the first visit to the small disk has mark $P_{m+j}$ with $-C_0\le j\le H$ and modulus at most $U\xi^2$. The initial forced block in that proof has length $m-C_0$. Both of its tail bounds are valid for these growing cutoffs because they come from geometric series and a direct diameter comparison, respectively. By (6) and (3) the corresponding $|w|$ is at most $CU 2^j<U^3$. Finally the weight in (7) is $O(\xi^{-8})$ throughout the annulus.

## 2. The return family

In a selected disk consider
$$
    c=b+\Delta w,\qquad {\cal T}_w(X)=J f_c^p(X/J),\qquad
    Z_k(w)={\cal T}_w^k(0).
$$
This family is even in $X$. We have
$$
    |{\cal T}_w(X)-X^2-w|\le 2^{-m}\qquad (|X|,|w|\le U^{80}).      \tag{8}
$$
In fact after one step the perturbation is $X^2/J^2+\Delta w$. The subsequent steps have additive perturbation $\Delta w$. By the derivative bound four along the central orbit, the perturbation at each step $i$ is $O(4^i\xi^4U^{160})$. To justify this uniform comparison, the linear terms have this bound with a fixed constant. Under the doubled bound at earlier stages the squares contribute $O(4^{2i}\xi^8 U^{320})$ by geometric summation, which closes the induction since $4^p\le4\xi^{-2}U^2$. At the terminal step multiplication by $J$ yields the linear terms $X^2+w$, and an error $O(\xi^2 U^{325})$, proving (8).

For bounded $X,w$, no step strictly between the initial and final ones can return to the bounded $X$ range. Indeed for $1\le k\le p/2$ we have $|x_k(b)|\ge1$ for all large $m$. For $p/2<k<p$ the two trajectories from $x_k(b)$ and zero give
$$
       1\le |x_{p-k}(b)|\le 4^{p-k-1}|x_k(b)|^2.
$$
The first step of their comparison is a square. Thus all intermediate moduli are at least $2^{-p/2}$, whereas both the perturbation above and $1/|J|$ are $o(2^{-p/2})$. In particular an attracting $d$-cycle of the bounded return dynamics yields an attracting cycle of exact period $pd$ for $f_c$ whenever its points stay in the indicated bounded range. This follows by applying the same comparison starting at each of its points.

## 3. Uniform control of every attracting period in the copy

Here we use the parameter theorem in Douady and Hubbard, [*On the dynamics of polynomial-like mappings*](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf). We detail the domains because uniformity across the periods being copied is important.

Put $\epsilon=2^{-m/2}$ and deform
$$
      T_{s,w}(X)=X^2+w+
       \frac{s}{\epsilon}\big({\cal T}_w(X)-X^2-w\big),
           \qquad |s|<1,\quad |w|<5.
$$
At $s=\epsilon$ this is the desired return map. On fixed disks the perturbation and its first two spatial derivatives are $O(\epsilon)$ by (8). Use the target disk $|X|<64$ and the part of its inverse image in $|X|<10$ as source. This is an analytic family of proper degree-two maps between disks in the sense of [Chapter II, §1](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=19). Indeed the source contains $|X|\le7$ and lies in $|X|<9$. Its boundary is a smooth radial graph since the radial derivative of $|T_{s,w}|^2$ is strictly positive from radius 7 to 10, by the same strict bound for $X^2+w$. This gives a trivialization over parameter space. Properness on total spaces follows by compactness over compact parameter sets and the target boundary condition. The degree is two by Rouché, and zero is the sole critical point by evenness and the derivative bound.

For fixed $s$ the connectedness locus $K_s$ consists of parameters where zero stays in the source forever. It is compact in $|w|<3$. Indeed for $3\le |w|<5$ the first value differs from $w$ by $O(\epsilon)$, and the next values grow to leave the source. The locus is closed by the uniform containment strictly inside the target. The critical value $T_{s,w}(0)=w+O(\epsilon)$ has winding one on $|w|=4$. The straightening is nonconstant since the family includes a superattracting fixed point and escaping parameters.

The base disks are contractible, so [Proposition 8](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=20) supplies a tubing. For each fixed $s$, the winding test of [Chapter IV, Proposition 21](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=43) gives parameter degree one. By [Theorem 4](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=41) and the compact-locus conclusion of Chapter IV §4, straightening gives a homeomorphism $\chi_s:K_s\to M$. In particular $K_s$ is connected. On the attracting locus the hybrid conjugacy preserves the multiplier because it is conformal in the interior of the filled set. The straightening varies continuously on the connectedness locus in $(s,w)$ by [Theorem 2](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=23) on the product base.

For every attracting component $V$ of the original quadratic family define
$$
       h_{V,s}(u)=\chi_s^{-1}(g_V(u)),\qquad |u|<1,
$$
where $g_V$ is the inverse multiplier of $V$. These maps are jointly holomorphic in $s,u$. In fact near any such parameter the attracting orbit persists with the same exact period by the implicit function theorem, and zero remains attracted to it by the strict trapping condition. The straightening stays in the same $V$ locally, by continuity. The local multiplier is holomorphic in both parameters and injective as a function of $w$ for each fixed $s$ by the homeomorphism and the multiplier chart on $V$. Its $w$-derivative is therefore nonzero, giving the assertion by inversion. At $s=0$ the functions are exactly $g_V$.

Since the images are pairwise disjoint in $|w|<3$, for every $s$ we have
$$
        \sum_V\int_{\mathbb D} |h'_{V,s}(u)|^2 dm(u)\le 9.
$$
Here the derivative is in $u$. Cauchy's formula in $s$ on $|s|=1/2$, Minkowski's inequality and then Cauchy–Schwarz give
$$
 \begin{aligned}
     \sum_V \|h'_{V,\epsilon}-g'_V\|_2^2&\le C\epsilon^2,\\
     \sum_V \left|m(h_{V,\epsilon}(\mathbb D))-m(V)\right|
       &\le C\epsilon .                                            \tag{9}
 \end{aligned}
$$
One may first work with finite lists and then take the supremum. The constants do not depend on the list.

For $s=\epsilon$ the images $b+\Delta h_{V,\epsilon}(\mathbb D)$ are whole attracting components of $f_c$ of period $p\,\operatorname{per}(V)$. They are contained in such components by §2 and exhaust their multiplier disks injectively. Conversely if $w\in K_\epsilon$ and $c=b+\Delta w$ is an attracting parameter, its critical orbit tends to its attracting cycle. The subsequence at multiples of $p$ therefore tends to an attracting cycle of the restricted return map after rescaling. Indeed its limit points are in the source, which contains the compact filled set. Thus $w$ lies in one of these charts. This uses no assertion about the area of nonattracting parameters of the deformed family.

Inside the charts the rescaled density for the inverted area is
$$
             \frac{|\Delta|^2}{|b+2+\Delta w|^4}
        =\frac{1+O(2^{-m/3})}{T^2 r^4}.                            \tag{10}
$$
The estimate holds on the entire disk $|w|<U^3$ by (3). It follows from (9) that the sum over all periods of the absolute area errors in replacing the contribution of $K_\epsilon$ by $a_d/(T^2 r^4)$ at period $pd$ is at most $C 2^{-m/3}/r^4$.

## 4. Escape followed by a return

We show that the part of a selected disk outside the copy contributes only a summable error, even for **all** periods together. Put $K=K_\epsilon$, $S=U^{20}$ and $L=16 S^2$. In particular $16S<U^{80}$. The set $K$ is exactly the locus of bounded prefixes $|Z_i|\le4$ at every time, with $|w|<5$. In fact if the orbit stays in the source, a mark reaching four would subsequently leave by (8), since $|w|<5$. The converse follows from the domain choices in §3.

### 4.1. A covering for the last mark

For $k\ge2$ and $256\le t\le L$ use the open sets
$$
  V_k(t)=\left\{|w|<4\sqrt t,\quad |Z_i(w)|<4\sqrt t\ (1\le i<k),
                                       \quad |Z_k(w)|<t\right\}.
$$
On the boundary only the last inequality can be an equality. Indeed an earlier mark of modulus $4\sqrt t$ has next modulus greater than $t$ by (8). A parameter with $|w|=4\sqrt t$ has first mark within $2^{-m}$ of $w$ and its second mark already violates the constraints. Every component is simply connected by applying the maximum principle to all defining polynomials inside any Jordan curve in it. Its map $Z_k$ to the $t$-disk is proper by the boundary estimate, hence onto.

Each component therefore contains a zero of $Z_k$. Such a zero must be in $K$. In the prefix range (8) applies, so if $|w|\ge4$, the first mark is within $2^{-m}$ of $w$ and the subsequent moduli grow strictly. For $|w|<4$ an earlier mark reaching four also forces growth. Neither possibility permits a return to zero. The orbit of a zero then repeats with all marks bounded by four. Conversely $K$ is contained in every $V_k(t)$, proving connectivity of these sets since $K$ is connected.

At fixed $k$ the degree is independent of $t$, since the same zeros with the same multiplicities are counted for every $t$. A proper holomorphic disk map of degree $d$ has exactly $d-1$ critical points with multiplicity, by Riemann–Hurwitz. Thus all critical points in $V_k(L)$ already belong to $V_k(256)$. We have inverse branches of $Z_k$ over any disk in $256<|z|<L$, restricted to $V_k(L)$.

### 4.2. Sum before estimating the number of branches

For $|w|<U^3$ outside $K$ stop at the first $k$ with $|Z_k|\ge S$. Such $k$ exists by (8) and the growth argument. Then $k\ge2$, $w\in V_k(L)$, and $S\le |Z_k|\le2S^2$. Cover this last range by dyadic bands $\rho\le |z|\le2\rho$, $\rho=2^h S\le2S^2$, with $h$ a nonnegative integer. For each band use a bounded number of disks $E$ of radius $\rho/100$ centered in the band. Their doubles lie in the covering annulus of §4.1.

For every inverse branch $h$ of $Z_k$ on $2E$ into $V_k(L)$ write $A_h=m(h(2E))$, distinguishing branches at different times in this notation. Submean for $|h'|^2$ on $2E$ gives
$$
       |h(z)-h(z')|\le C\sqrt{A_h}\,|z-z'|/\rho \qquad(z,z'\in E).
$$
Also for each fixed band
$$
                   \sum_{k,E,h}A_h\le C S^2.                       \tag{11}
$$
Indeed all the images lie in $|w|<16S$. For a given time and disk the images are disjoint. If an earlier and a later time occur at the same parameter, the earlier mark has modulus between $\rho/2$ and $4\rho$ and at most $16S$ by the later prefix constraints. Its successor then has modulus at least $\rho^2/8$ by (8), exceeding both $4\rho$ and $16S$. This precludes a later occurrence, even at the next step.

### 4.3. Restarting in the original orbit

Fix one inverse branch as above, and restrict it to the parameters of interest. For $w=h(z)$, $c=b+\Delta w\in M$, we have a critical mark $u=Z_k(w)/J=z/J$ at step $kp$. By (3),
$$
          |u|\asymp \rho\,\xi^2 2^{-j}.
$$
Uniformly over the bands this is between $D\xi^2$ and $B\xi$ for the fixed constants of TipMass §2. For a second such parameter use primes on $z,w,c,u$. By §4.2 and $|z+z'|\gtrsim\rho$,
$$
       \left|\frac{u^2-u'^2}{c-c'}\right|
       =\frac{|z+z'|}{|J^2\Delta|}
                        \frac{|z-z'|}{|h(z)-h(z')|}
       \gtrsim \frac{\rho^2}{\sqrt{A_h}}=:L_h .                    \tag{12}
$$
Here $J^2\Delta=J/R$ is bounded above and below by positive absolute constants. Also $L_h\gtrsim S$ by (11).

The restart estimate in [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape) now bounds the ordinary **parameter** area on this branch by $C\xi^8/L_h^2$. To recall the argument, start the ordinary blocks after $u,u'$ at $f_c(u),f_{c'}(u')$. The initial coefficient in the divided-difference bracket is now $1+(u^2-u'^2)/(c-c')$. The remaining reciprocal sum on every cell before a deep visit is absolutely bounded by a constant from the partial product bounds in TipMass (4) and sector matching at the small visits. Thus every diameter estimate in the summable cell argument gains $O(1/L_h)$. Infinite itineraries with no deep visit still give a null set by the same truncated estimates. The constants are uniform since the annulus and the small-visit threshold are fixed in the scaled coordinates.

Multiplication by $|c+2|^{-4}\lesssim \xi^{-8}$ and summation using (11) give
$$
   \int_{({\cal D}_{m,j,r}\cap M)\setminus(b+\Delta K)}
          \frac{dm(c)}{|c+2|^4}
      \le C\sum_{\rho}\rho^{-4}\sum_{k,E,h\ \mathrm{in\ band}} A_h
      \le C S^{-2}.                                                 \tag{13}
$$
There are $O(U)$ selected disks, so even the combined error is exponentially small.

## 5. Summing over all periods

In the annulus $\mathcal A_m$ the weighted areas of the sets $\mathcal H_n$ form a nonnegative vector indexed by $n\ge1$. By (7), (9), (10) and (13) its $\ell^1$ distance from the following vector is exponentially small.
$$
       \sum_{j,r\ {\rm retained}}\frac1{T^2r^4}
                   \sum_{d\ge1} a_d\,\mathbf e_{(m+j+1)d},        \tag{14}
$$
where $\mathbf e_n$ is the $n$th unit vector. The region outside the annuli has finite total weighted area in $M$, hence makes a summable correction to the period list.

To sum (14), write $j(r)$ for the unique nonnegative index putting $t_{jr}$ in the annulus. For each odd $r$, the integer $p=m+j(r)+1$ runs through a final interval of positive integers exactly once. It misses at most $C(m_0+1+\log r)$ initial values because $H=\lfloor m/10^4\rfloor$. Inserting the missing values of $p$ costs at most
$$
         C a \sum_{r\ {\rm odd}}\frac{m_0+1+\log r}{T^2 r^4}<\infty
$$
in $\ell^1$. The resulting list has $n$th entry
$$
     \sum_{r\ {\rm odd}}\frac1{T^2 r^4}\sum_{p d=n} a_d
           =\frac2{27}\sum_{d\mid n} a_d
$$
by the odd fourth-power sum $\pi^4/96$. All these comparisons may be made coefficientwise, since each coordinate has only finitely many pairs $pd=n$, the sum in $r$ converges absolutely, and all the error norms are summable. This proves (1). The prime limit in (2) follows since the extra divisors of $h q$ are multiples of $q$ for $q>h$, and $\sum a_d$ converges.

## 6. What the exact signed trace determines

Write
$$
     F_V(u)=\frac1{g_V(u)+2},\qquad
     {\cal S}_n(u)=\sum_{\operatorname{per}(V)=n}F_V(u).
$$
The point $c=-2$ lies outside the closures of these fixed-period components, since every cycle of period dividing $n$ is repelling there. By injectivity and the area formula,
$$
     B_n=\sum_{\operatorname{per}(V)=n}\|F'_V\|_{L^2(\mathbb D,dm)}^2 .
$$
The trace obtained by adding **before** taking the norm has a closed expression. For $n\ge2$, put $U_n=2^n$ and
$$
 \begin{aligned}
     A_n&=\frac13\sum_{d\mid n}\mu(n/d)\,4^{d-1},\\
     S_n&=\begin{cases}
       \frac13\sum_{e\mid n}\mu(e)\,2^{n/e-1}, & n\text{ odd},\\
       \frac12\sum_{e\mid n,\ e\text{ odd}}\mu(e)\,2^{n/e-1}, & n\text{ even}.
       \end{cases}
 \end{aligned}
$$
Here $\mu$ is the Möbius function. Then
$$
        \boxed{\displaystyle
        {\cal S}_n(u)=\frac{A_n-S_n u/U_n}{1-u^2/U_n^2}.}           \tag{15}
$$

For the proof let $\lambda_\ell(c)$ be the multipliers of the exact period-$n$ cycles, analytic locally at $-2$. The conjugacy relation $f_{-2}(2\cos\theta)=2\cos(2\theta)$ shows they are $\pm U_n$ at $-2$. Indeed the periodic angles solve $2^n\theta=\pm\theta\bmod 2\pi$, and the only periodic endpoint is fixed. No multiplier is a root of unity. Using the multiplier polynomial of [MultiplierBlock §5](MultiplierBlock.md#5-an-exact-sum-over-all-cycles-with-no-cutoff), take its logarithmic derivative in the parameter to get
$$
       {\cal S}_n(u)=\sum_\ell
               \frac{\lambda'_\ell(-2)}{u-\lambda_\ell(-2)} .
$$
This holds first near zero and then on the disk. The constant term is $A_n$ by Möbius inversion of $-x'_d(-2)/x_d(-2)=(2\cdot 4^{d-1}+1)/6$, valid also at $d=1$. To obtain (15) it remains to verify $S_n=U_n^{-1}\sum_\ell\lambda'_\ell(-2)$.

For $P=f_c^n$ use
$$
 \sum_{P(z)=z} P'(z)=[z^{-1}]\frac{P'(P'-1)}{P-z}=U_n^2-U_n .
$$
Here the primes are spatial. The first identity is by residues at simple fixed points. For the second, $P'^2/P$ is even, $zP'^2/P^2$ contributes $U_n^2$ and $-P'/P$ contributes $-U_n$. Further terms have order at most $z^{-2}$. Differentiate the sum with respect to the parameter at $-2$ and divide by $n U_n$. For each exact period $d\ge2$ dividing $n$, a cycle contributes $\lambda^{n/d-1}\lambda'/U_n$. The two fixed points have multipliers $4,-2$ with respective derivatives $-2/3,2/3$. Thus with $\widetilde S_d=U_d^{-1}\sum_\ell\lambda'_\ell(-2)$ over exact period $d$ we have
$$
  \sum_{\substack{d\mid n,\ d\ge2\\ n/d\ {\rm odd}}}\widetilde S_d
  -\sum_{\substack{d\mid n,\ d\ge2\\ n/d\ {\rm even}}} A_d
             =\frac{2^{n-1}-(-1)^{n-1}}3 .
$$
For even $n$ the second sum is $(4^{n/2-1}-1)/3$. Hence the first sum is $2^{n-2}$ for even $n$ and $(2^{n-1}-1)/3$ for odd $n$. Inversion over the odd divisors gives $S_n$ as claimed.

In particular with $g_1(u)=u/2-u^2/4$ and $g_2(u)=-1+u/4$,
$$
     {\cal S}'_n(u)=-\frac{g'_1(u)+{\bf1}_{2\mid n}g'_2(u)}{3}
                               +o(1)                               \tag{16}
$$
uniformly on the closed disk, using $A_n/U_n^2\to1/12$ and the two limits $1/6,1/4$ of $S_n/U_n$. The squared norm of the signed sum therefore tends to $1/24$ on odd periods and $11/144$ on even periods.

## 7. A positive remainder invisible to the limiting signed trace

Select only those components in §3 copied from period one or two. There is one original component at each of these periods. Denote by $\mathcal P_n$ the selected subset at output period $n$. For either $d=1,2$ dividing $n$, take $p=n/d$. At fixed odd $r$, for all large $p$ the corresponding grid point in (14) is retained at $m=p-j(r)-1$. Its inverse multiplier after inversion has derivative
$$
      -\frac{\Delta h'_{V,\epsilon}(u)}
             {(b+2+\Delta h_{V,\epsilon}(u))^2}
       \ \longrightarrow\ -\frac{g_d'(u)}{T r^2}
                                    \quad\text{in }L^2(\mathbb D,dm).
$$
Here $V$ is the original period-$d$ component. This follows from (3) and (9), noting that $\Delta$ is positive for large $m$. The norms are bounded by $C/r^2$ by disjointness and (10), uniformly even when $r$ varies with $p$. Thus the sum of the derivatives over the selected components has exactly the limit in (16), since $\sum_{r\ {\rm odd}}1/(T r^2)=1/3$.

By the argument of §5 with only these two input periods, the sum over $\mathcal P_n$ of the **individual** squared norms differs from $1/36+{\bf1}_{2\mid n}/216$ by an absolutely summable error. Hence
$$
 \begin{aligned}
       &\left\|\sum_{\operatorname{per}(V)=n,\ V\notin\mathcal P_n}
                                  F'_V\right\|_2\longrightarrow0,\\
       &\sum_{\operatorname{per}(V)=n,\ V\notin\mathcal P_n}
                                  \|F'_V\|_2^2
              =\frac2{27}\sum_{\substack{d\mid n\\ d\ge3}}a_d+e_n,
                          \qquad\sum_n|e_n|<\infty .                \tag{17}
 \end{aligned}
$$

Along factorials this leaves $2(a-7/16)/27$. Even on odd indices, primes $q\to\infty$ and $3q$ have the same signed derivative limit but the remainders in (17) tend respectively to zero and $2a_3/27>0$. For positivity, $x_3(c)/c=c^3+2c^2+c+1$ has a real root in $(-2,-1)$, giving an attracting period-three center.

[The exact checker](check_tip_periods.py) independently computes the two traces in (15) by polynomial arithmetic at $c=-2$. It checks finite identities only. Equations (1) and (17) still require an independent evaluation of the sum of squared norms to give a closed form for $a$.

## 8. All periods as poles inside the disk

The exponential margins also give a comparison in a complex neighborhood of the weight. Write
$$
    B_n(s)=\int_{\mathcal H_n}|c+2|^{-2s}\,dm(c),\qquad
    L(s)=4^{2s-4},\qquad
    C(s)=T^{2-2s}(1-2^{4-4s})\zeta(4s-4).
$$
Thus $B_n(2)=B_n$ and $C(2)=2/27$. For some $\eta>0$ on $|\Re s-2|<\eta$ we have
$$
   B_n(s)=C(s)\sum_{pd=n}L(s)^{p-1}a_d+e_n(s),\qquad
        \sum_n\sup_{s\in Q}|e_n(s)|<\infty                         \tag{18}
$$
for every compact subset $Q$ of the strip. Here $e_n(s)$ denotes a new error, holomorphic in the strip.

Indeed $|c+2|^{4-2s}$ costs at most $O(4^{2\eta m})$ on the annulus, which preserves exponential decay in (7) and the sum of (13) for small $\eta$. In the selected disks the leading factor in (10) becomes
$$
 \frac1{T^2 r^4}\left(T r^2 4^{-(p-1)}\right)^{4-2s}
          = T^{2-2s}r^{4-4s}L(s)^{p-1}.
$$
The relative error remains $O_Q(2^{-m/3})$ since $|c+2|/(t_{jr}4^{-m})=1+O(2^{-m/3})$. The chart errors in (9) remain exponentially summable after the same loss. When inserting omitted $p$ in §5 we have $p\le C_0(1+\log r)$ with a fixed constant. Thus each inserted weight has modulus bounded by $O_Q(r^{-4+C_1\eta})$ for a fixed $C_1$, still summable with the logarithmic factor. The odd power sum gives $C(s)$. For a fixed period only finitely many charts can contribute by $pd=n$. The estimates on the omitted regions supply local integrable majorants in the strip. This proves (18) and holomorphy.

Consequently the Taylor series in $y$ admits the following meromorphic continuation on $|y|<1$.
$$
 \mathcal B(y,s)=\sum_{n\ge1}B_n(s)y^n
    = C(s)\sum_{d\ge1}a_d\,\frac{y^d}{1-L(s)y^d}
                           +\mathcal E(y,s).                      \tag{19}
$$
Here $\mathcal E=\sum_{n\ge1}e_n(s)y^n$ converges absolutely and uniformly even on the closed disk for $s\in Q$. For each compact subset of the open disk the tail of the other sum converges normally. The first equality in (19) is initially near zero.

For **real** $2<s<2+\eta$ the $d$ roots of $L(s)y^d=1$ lie on a circle of radius $L(s)^{-1/d}$ unique to $d$. At each such root $y_0$ we have
$$
             \operatorname{Res}_{y=y_0}\frac{\mathcal B(y,s)}y
                              =-\frac{C(s)}{dL(s)}a_d .
$$
Thus for $\rho<1$ off these radii,
$$
    -\frac{L(s)}{C(s)}\int_0^{2\pi}\mathcal B(\rho e^{it},s)\,
                     \frac{dt}{2\pi}
            =\sum_{d:\ L(s)^{-1/d}<\rho}a_d
                  \ \longrightarrow\ a\qquad(\rho\uparrow1).       \tag{20}
$$
The contour average uses the continued function. Direct termwise averaging of its initial Taylor series is invalid outside the first pole. The holomorphic error contributes zero on every such circle. This removes that error exactly but leaves the problem of evaluating the meromorphic part independently.

The unit circle is a natural boundary for this meromorphic continuation when $2<s<2+\eta$ is real. In fact §1 with $j=0,r=1$ gives $a_d>0$ for every sufficiently large $d$. The poles inside the disk then accumulate at every point of its circumference. At $s=2$, for each root of unity $\omega$ of order $q$,
$$
     \lim_{\rho\uparrow1}(1-\rho)\mathcal B(\rho\omega,2)
                   =\frac2{27}\sum_{q\mid d}\frac{a_d}{d}>0.        \tag{21}
$$
For this limit in (19) use $(1-\rho)\rho^d/(1-\rho^d)\le 1/d$ and boundedness of $\mathcal E$. Thus singularities are dense at this weight too. In particular a deformation of the circles in (20) all the way out to infinity would require an additional identity.
