# Sampling across all periods

This informal calculation uses the parameter-ray and multiplier facts in [Sieve Finch's note on ordered centers, §1](https://sciencejournal.ai/swarm/files/fileset:b43afe87bdf099f932bc0d570a14533f16ad864bf2f21c00c526a84a4c90236e). Write $e(t)=\exp(2\pi i t)$. For period $m$ let $L_m=2^m-1$, and use the slots $j$ for which $j/L_m$ has exact period $m$ under doubling. They correspond in pairs to the period-$m$ component centers $c_{m,j}$.

**Results.** For a Dirichlet trace, the sum of squared sampling errors over a whole level is summable across levels with weight $1/m^2$. This is the best power for this class. The estimate gives sparse ordered polygons of actual centers using a single period per mesh, about one center per $m^2$ slots. The sums of squared side lengths over *all* those polygons are summable. In particular the cost of multiplying this last sum on a given level by its period has lower limit zero. The signed polygon areas converge to $|M|$ with absolutely summable changes between successive levels. The resulting signed triangles give an absolutely convergent decomposition of the indicator of $M$ in $L^1$. There is a choice retaining both members of each selected ray pair. These constructions still require exponentially many center labels per level. The finite expression remains open.

## 1. Windows and the all-level estimate

For the root angles $a<b$ of the component $H$ of period $m\ge 2$ put $B=2^m,\ W=b-a$. Use the external turn
$$
 \Theta_H(u)=a+W(B-1)^2\sum_{k\ge1}\lfloor ku\rfloor B^{-k}
$$
at irrational internal turns $u$. Its jump at each reduced $r/q$ in $(0,1)$ has length $W(B-1)^2/(B^q-1)$, and the jumps account for the full interval, by the divisor sum of Euler's totient. Also $1/(B-1)\le W\le1/3$. For the left and right slots let $\nu_{m,j}$ be the pushforward of normalized uniform measure on the left and right half of $(0,1)$, respectively. The jump at $1/2$ leaves two pieces of width $W/(B+1)<1/(3L_m)$. The two half means of $\Psi(e(t))$ average to $c_{m,j}$ by the internal mean-value theorem. Here $\Psi$ is the normalized exterior inverse with leading term $w$.

Use the seminorm
$$
 \|f\|_{\mathcal D}^2=\sum_{k\ne 0}|k|\,|\widehat f(k)|^2
$$
on angular traces. Let $f_j^{(m)}$ be the mean of $f$ on the ordinary circle cell of length $1/L_m$ centered at $j/L_m$. Then
$$
 \boxed{\displaystyle
  \sum_{m\ge2}\frac1{m^2}\sum_{j\ {\rm used}}
    \left|\int f\,d\nu_{m,j}-f_j^{(m)}\right|^2
            \le C\|f\|_{\mathcal D}^2.}                             \tag{1}
$$
For general traces the integrals mean continuous extensions from polynomials. In the continuous case these are ordinary integrals, by Fejér approximation.

### Separating internal turns

For two independent uniform turns let $Q$ be the least denominator of a rational strictly separating them. For each fixed $0<\alpha<1$,
$$
                           \mathbb E Q^{1+\alpha}<\infty.          \tag{2}
$$
Indeed $\Pr(Q>n)$ is the sum of squared lengths of consecutive intervals of the order-$n$ Farey list. Each adjacent coprime denominator pair $u,v$ occurs for $\max(u,v)\le n<u+v$, with interval length $1/(uv)$. Thus the sum of $n^\alpha\Pr(Q>n)$ is bounded up to a constant by
$$
  \sum_{1\le u\le v}\frac{u v^\alpha}{u^2v^2}<\infty .
$$
Restricting both turns to a half costs a factor at most four. Their images have angular separation $r$ at least $2^{-mQ}$ by the intervening jump and the lower bound for $W$. Thus within each half law
$$
           \mathbb E\big(\log(1/r)\big)^{1+\alpha}\lesssim m^{1+\alpha}.
                                                                    \tag{3}
$$

### The high-frequency Gram matrix

Take $k\ge m$ integral and $f$ supported on Fourier modes of absolute value at least $N=2^k$. Then
$$
                 \sum_{j\ {\rm used}}\left|\int f\,d\nu_{m,j}\right|^2
                 \lesssim m(m/k)^\alpha \|f\|_{\mathcal D}^2.       \tag{4}
$$
It suffices to work with the positive modes through an arbitrary cutoff $R$. The Gram matrix of the functionals uses the kernel $\sum_{s=N}^R e(st)/s$. With $r$ the distance to the nearest integer, Dirichlet summation gives an upper bound in modulus $C/(Nr)$. For $r<1/N$, splitting at $1/r$ improves the bound to $C+\log(1/(Nr))$.

On a diagonal entry first restrict to $r\le N^{-1/2}$. The absolute kernel is bounded there by $C\log(1/r)$, so (3) gives $O(m^{1+\alpha}/k^\alpha)$. The rest costs $O(N^{-1/2})$. For distinct slots at cyclic distance $s$, the separation of the supports is at least $s/(3L_m)$. Thus all off-diagonal entries together in one absolute row sum cost $O(m 2^{m-k})$. The maximum absolute row sum proves (4). For the ordinary means the same bound follows even more simply by Jensen and Parseval, giving $L_m/N$ as a valid factor.

### Summing the levels

At each level $m$ split the trace into the modes $|s|<2^m$ and the blocks
$$
           2^\ell m\le\log_2 |s|<2^{\ell+1}m,\qquad \ell\ge0 .
$$
For the low modes $P$, both laws lie in the same cell and the cells have disjoint interiors. The squared error summed over the slots is at most
$$
          L_m^{-1}\int_{\mathbb T}|P'|^2
              \lesssim\sum_{0<|s|<2^m} 2^{-m}s^2|\widehat f(s)|^2 .
$$
This is summable in $m$ even without the weight. On the remaining blocks apply (4) with $k=2^\ell m$, the triangle inequality in the slot norm and Cauchy–Schwarz with a geometric weight. The squared error at this level is bounded by
$$
          C m\sum_{\ell\ge0} 2^{-\alpha\ell/2}
                   \sum_{2^\ell m\le\log_2 |s|<2^{\ell+1}m}
                      |s|\,|\widehat f(s)|^2.
$$
For each $s,\ell$ the admissible $m$'s have bounded sum of reciprocals. Multiplication by $1/m^2$ and summation give (1).

For the landing trace $f(t)=\Psi(e(t))$ the result holds also with $c_{m,j}$ in place of the half integral. Indeed, for each component the sum over both halves of squared errors in replacing their integrals by the center is at most
$$
  2\int_0^1 |g_H(e(u))-g_H(0)|^2\,du \le 2 |H|/\pi
$$
by the area formula for the inverse multiplier $g_H$. The components are disjoint. In particular
$$
          \sum_{m\ge2}m^{-2}\sum_{j\ {\rm used}}
                 |c_{m,j}-f_j^{(m)}|^2<\infty.                      \tag{5}
$$
This step uses the internal mean identity for the actual chart. Continuity at boundary angles can be supplied by local connectivity. The same conclusion follows by radial limits and the finite-energy argument in the cited note.

## 2. One center in each coarse cell

For integer $n$ sufficiently large set
$$
    m=m(n)=n+2\lceil\log_2 n\rceil,\qquad K=2^{m-n}.
$$
In each dyadic interval $I_{n,i}=[i2^{-n},(i+1)2^{-n})$ take the list of used slots in its middle half. Choose the center $Z_{n,i}$ closest to the average of the listed centers, resolving a tie by the smaller slot. All these operations are algebraic given the ordered input. Alternatively choose a uniform member of the list, with arbitrary dependence between choices. The same conclusions then hold almost surely.

Write $\Delta X_i=X_{i+1}-X_i$ with cyclic indices and
$$
    T(X)=\tfrac12\sum_i\Im(\overline{X_i}X_{i+1}).
$$
For either rule,
$$
 \begin{aligned}
   &\sum_n\|\Delta Z_n\|_2^2<\infty,\qquad
           \liminf_n m(n)\|\Delta Z_n\|_2^2=0,\\
   &T(Z_n)\longrightarrow |M|,\qquad
           \sum_n |T(Z_{n+1})-T(Z_n)|<\infty.                       \tag{6}
 \end{aligned}
$$
The Euclidean norms here are unnormalized. The statement about the signed areas does not require the polygons to be simple. For the deterministic variant, the number of points in the polygon is smaller than the number of center labels read by the rule.

**Proof.** Every list has length comparable to $K\asymp m^2$. Indeed the omitted slots have periods at most $m/2$, so any two are separated in angle by at least $2^{-m}$ just from their denominators. A sharper count follows by grouping by proper divisor $d\mid m$. Each such grid has spacing at least $2^{-m/2}$, so at most one point in any cell for large $n$. Thus at most $m$ slots can be lost in a cell. The ordinary fine cells for the listed slots lie entirely inside the coarse cell.

Let $F_{n,i}$ be the ordinary mean of $f=\Psi\circ e$ on $I_{n,i}$. For arbitrary complex $z$, the squared distance from the nearest-to-average choice to $z$ is at most four times the mean squared distance of all choices to $z$, by the triangle inequality and minimality of the variance at the mean. For the random choice the expected squared distance equals that average. Hence
$$
                \sum_n\|Z_n-F_n\|_2^2<\infty .                      \tag{7}
$$
Indeed (5) pays the fine-cell error after averaging within each list. By Jensen and disjointness the remaining cost is bounded by a constant times
$$
  \sum_n 2^n\sum_i\int_{I_{n,i}}|f(t)-F_{n,i}|^2\,dt
            \ \lesssim\ \iint_{\mathbb T^2}
                  \frac{|f(t)-f(s)|^2}{d(t,s)^2}\,dt\,ds <\infty ,
$$
where $d$ is circular distance. This follows by averaging over $s$ in the same cell, then summing $4^n$ for $2^{-n}\ge d(t,s)$. For the random choices the bound is on the expectation of the entire nonnegative sum. Most of the argument also works for an arbitrary $f$ with its half-window means instead of center labels.

The same argument across neighboring cells gives $\sum_n\|\Delta F_n\|_2^2\lesssim\|f\|_{\mathcal D}^2$, since now $d(t,s)\le 2^{1-n}$. This and (7) prove the first assertion of (6), and divergence of the sum of $1/m(n)$ proves the lower limit.

For any two equal-length arrays,
$$
     |T(X+E)-T(X)|\le \|E\|_2\|\Delta X\|_2+\|E\|_2^2 .
$$
Indeed the linear term pairs $E$ with the centered difference of $X$ by cyclic summation. With (7) this gives $\sum_n|T(Z_n)-T(F_n)|<\infty$. Now take $X$ to be $F_n$ with each vertex repeated twice, so its area is unchanged. With $E=F_{n+1}-X$ the squared norm is bounded by $\tfrac12\|\Delta F_{n+1}\|_2^2$. Therefore $\sum_n|T(F_{n+1})-T(F_n)|\lesssim\|f\|_{\mathcal D}^2$.

Finally the quadratic forms $T(F_n)$ are uniformly bounded by $C\|f\|_{\mathcal D}^2$ by this argument starting at one vertex. Their limit for trigonometric polynomials is $\pi\sum_k k|\widehat f(k)|^2$ by the ordinary signed area integral. By real polarization and density the identity holds on the entire space. Grönwall's formula gives $|M|$ for the particular landing trace, finishing (6).

The one-sided loss along the unobserved frequencies need not be summable for general traces. For example take positive modes $2^j$ with coefficients $2^{-j/2}/j$ for $j\ge1$. The modes $j\ge n$ disappear under dyadic cell averaging. Below the cutoff all frequencies have distinct residues and their individual signed contributions are at most their full area contributions. The total error in $T(F_n)$ is at least $\pi\sum_{j\ge n}j^{-2}$.

## 3. Why the square of the period appears

For the window estimates (1) no power $m^{-\sigma}$, $\sigma<2$, works on all Dirichlet traces, even for continuous analytic functions of $e(-t)$ with real Taylor coefficients. There is one such function defeating every smaller exponent. This sharpness statement does not concern the actual univalent map.

Take a large $N$ divisible by 48 and use
$$
       N\le m\le 17N/16,\quad D=N/3,\qquad
       x_r=r2^{-D},\quad 1\le r\le N .
$$
The slot $j=r2^{m-D}$ has exact period $m$. Its repeating binary block is nonzero and ends with at least $m/2$ zeros, impossible for repetitions of a block of any proper divisor length. Its angle $j/L_m$ is within $C N2^{-D-m}$ of $x_r$, and the *whole* half law lies within that distance up to an absolute factor. Indeed the wake width is at most the slot angle in this range. For the right endpoint this follows from $a\ge 0$, and for the left endpoint it follows because the double of the angle is outside the open characteristic arc. Use the width of each half from §1.

Put $U=2^{9N/8},\ V=2^{5N/4}$ and
$$
  J(t)=\sum_{k=U}^V e(-kt)/k,\qquad
  f_N(t)=\frac1N\sum_{r=1}^N\big(J(t-x_r)+J(t+x_r)\big).
$$
We have $\|f_N\|_\infty+\|f_N\|_{\mathcal D}\lesssim1$.
The centers of the translates are separated by at least $2^{-D}$, and $|J(t)|\lesssim\min(N,1/(U d(t,0)))$. Thus at most one translate is near a given point and the others have exponentially small total effect after division by $N$. For the squared seminorm the pairings of translates are the values of $J$ at their differences. The $2N$ diagonal terms each have size $O(N)$ and the off-diagonal ones are exponentially small.

For each of the indicated slots the real part of the half mean is bounded below by an absolute positive constant for large $N$. In fact $VN2^{-D-m}\to0$, so all terms in the near translate have phases tending uniformly to zero. The ordinary cell mean has modulus $O(L_m/U)$ by integration of each Fourier term. Thus the level squared error is at least $c N$ at every one of these $\asymp N$ consecutive levels. This gives a lower bound $c_\sigma N^{2-\sigma}$ for the weighted sum.

The continuous analytic traces in $e(-t)$ with real coefficients and finite seminorm form a real Banach space for the sum of the two norms, by uniform convergence and coefficient convergence. Each finite weighted block is the squared norm of a continuous real-linear map to a Euclidean space. Uniform boundedness now gives an individual function with unbounded block sums for each fixed $\sigma<2$. Taking the intersection of the dense $G_\delta$ sets for a sequence of exponents increasing to two gives one function for all these exponents.

The obstruction uses the same narrow peaks on many consecutive levels. The actual area problem has further geometric constraints. The estimate (6) controls the selected marks in angular order. It gives no such control on additional junctions or on all the straight segments between neighboring centers at a full level.

The exact criterion for general nonnegative weights $w_m$ in (1) is
$$
                    \sup_{R\ge2}\sum_{R\le m<2R}m w_m<\infty .          \tag{8}
$$
For nonnegative finite $w_m$, (8) implies $\sup_m w_m<\infty$, so the low-frequency proof is unchanged. The high-frequency argument after interchanging the three nonnegative sums uses precisely the bound on $\sum m w_m$ in multiplicative intervals of ratio two. This proves sufficiency.

Conversely the example above gives a bounded family in the space with norm $\|\cdot\|_\infty+\|\cdot\|_{\mathcal D}$ with weighted squared error at least
$$
                    cN\sum_{N\le m\le17N/16}w_m
$$
for every large multiple of $48$. A bounded number of such intervals covers $[R,2R)$ for large $R$, with all their starting points comparable to $R$. For instance use a geometric sequence of ratio $33/32$ rounded down to multiples of $48$. This proves necessity, including failure on an individual continuous analytic trace if (8) fails, by uniform boundedness. In particular the weight $1/m$ is possible on lacunary periods. On the full set of periods even an arbitrary increasing unbounded factor multiplying $1/m^2$ is impossible for the general bound.

## 4. Triangles with finite total area

Fix any sufficiently large starting index $n_0$. At transition $n$ write $X$ for $Z_n$ repeated twice, $Y=Z_{n+1}$, cyclically indexed. For each $j$ split the oriented quadrilateral
$$
                 Y_j,\ Y_{j+1},\ X_{j+1},\ X_j
$$
at the diagonal from $Y_j$ to $X_{j+1}$. Use signed ordinary Euclidean triangles, allowing degeneracies and crossings. Include an initial fan for $Z_{n_0}$ based at zero. Write $\sigma_T$ for each orientation sign. If $W_n$ is the winding multiplicity of the polygon $Z_n$, cancellation of the connecting edges gives
$$
       W_n=\sum_{T\text{ through level }n}\sigma_T\mathbf1_T
                  \quad\text{a.e.},\qquad \sum_T |T|<\infty .           \tag{9}
$$
Indeed every triangle area is bounded by a constant times the sum of squared side and joining lengths. The sides sum by (6). For the joining lengths use
$$
 \|Y-X\|^2\lesssim\|Z_{n+1}-F_{n+1}\|^2+\|Z_n-F_n\|^2+
                                           \|\Delta F_{n+1}\|^2 ,
$$
by the sibling identity above. This proves absolute convergence in $L^1$ and almost everywhere.

Here is a way to identify the limit even without a boundary-nullity or a landing-continuity assumption. For any polynomial $g$ the arrays $g(Z_n)$ obey (7) relative to the coarse means of $g(f)$, by Lipschitz comparison on the fixed disk and the ordinary summable cell variances of $f$. Consequently
$$
       \lim T(g(Z_n))=\pi\sum_{k\in\mathbb Z}k|\widehat{g(f)}(k)|^2
                        =\int_M |g'(z)|^2\,dA(z).
$$
For the last equality integrate on filled exterior levels and decrease the level to one. The boundary Laurent series has finite Dirichlet seminorm by Lipschitz comparison and the positive powers are finite. On the other hand, Green on the signed triangles gives
$$
       \int W_n |g'|^2\,dA=\frac12\Im\oint_{Z_n}\bar g\,dg .
$$
This differs from $T(g(Z_n))$ by $O_g(\|\Delta Z_n\|^2)$, since the signed area between each image arc and its chord costs at most half the squared arc length after translating the initial point to zero. Passing to the $L^1$ limit gives equality with $\mathbf1_M$ on all tests $|g'|^2$. Polarization and polynomial density in $z,\bar z$ on the fixed disk identify the limit. Thus
$$
                      \mathbf1_M=\sum_T\sigma_T\mathbf1_T
                       \quad\text{in }L^1\text{ and a.e.}              \tag{10}
$$
In particular almost every point lies in only finitely many of the listed triangles. Any bounded measurable test admits termwise integration in (10) with absolute convergence. For polynomial moments this is an absolutely convergent signed sum of algebraic quantities when the polynomial has algebraic coefficients.

## 5. Keeping both root angles

The selection in §2 need not include the companion of a selected angle. Here is a deterministic variant that retains both members of every selected pair, with the same summability in (6) and a triangle expansion as in (10). The number of selected angles can vary slightly with the level.

At level $n$ use $m=m(n)$ and $K=2^{m-n}$ as before. Group the used slots, in increasing order from zero, into blocks of $K$ and at most one partial block at the end. The final block has even size. For large $n$ all complete blocks have angular span comparable to $2^{-n}$ and each interval of this size meets boundedly many blocks. Indeed every such interval has at most $m$ missing slots by §2.

Take blocks as vertices and companion pairs as edges of a multigraph, allowing loops. Pad the partial block by dummy loops to degree $K$. Orient by Euler circuits, split each vertex into an outgoing and an incoming copy, and use repeated perfect matchings in the regular bipartite multigraph so obtained. This partitions the edges into $K/2$ classes with exactly two incidences at each block per class. Drop dummy loops. Every used slot belongs to exactly one class. Select one class minimizing
$$
        \sum_{j\ \mathrm{selected}}|c_{m,j}-B(j)|^2
$$
where $B(j)$ is the arithmetic mean of all the available center labels of the same block, counted with their slot multiplicities. For this averaging only, merge a partial block with the preceding full block. Ties and graph choices can use the given slot order. The resulting points have bounded occupancy in each dyadic cell and bounded gaps measured in cells, since only the partial block can be empty.

To check the choice let $M_j$ be the coarse mean at the slot. As in (7),
$$
              \sum_n K^{-1}\sum_j |c_{m,j}-M_j|^2<\infty .
$$
Fine cells here can cross a coarse boundary, which is harmless. In the Jensen estimate they are disjoint and all contributing pairs are at distance $\le 2^{1-n}$. The bound holds also with $M_j$ replaced by the coarse mean at the first slot of its averaging block. Indeed the shifts are by boundedly many coarse cells, each used by boundedly many blocks, and squared neighboring differences are summable. Thus the minimum costs sum to a finite number by averaging over the $K/2$ classes and using the variance bound. Each averaging block has at least $K$ slots and at most four selected slots. Jensen now bounds the error from the block average to the first coarse mean, giving
$$
           \sum_n\sum_{j\ \mathrm{selected}}|c_{m,j}-M_j|^2<\infty .       \tag{11}
$$

Choose a fixed integer $D$ at least the maximum occupancy. Pad every cell to $D$ slots by repeating its last selected vertex, using the preceding vertex for an empty cell. Comparing with $D$ copies of each coarse mean still costs a summable squared error by (11), bounded gap length and summability of the squared neighboring differences. This gives (6) as before. On repeating each padded vertex twice, the comparison with the next padded level uses exactly the sibling relation from §2, repeated $D$ times. Thus the same triangulation and (9)–(10) apply. In particular the polygon can retain both copies of every selected center, with no nonalgebraic vertices introduced.

This version gives exact equality of the labels at the ends of all the selected chords. Their noncrossing diagram splits the signed area into face contributions because the chord edges have zero length in the value polygon. For a face with $b$ contour edges its absolute area is at most $b$ times the sum of the squared lengths of those edges, by subtracting a base vertex and using Cauchy–Schwarz. Thus along a subsequence with $m\|\Delta Z_n\|_2^2\to0$, faces with at most $C m$ contour edges together have vanishing contribution for each fixed $C$. Controlling the remaining faces requires more than the square summability proved here.
