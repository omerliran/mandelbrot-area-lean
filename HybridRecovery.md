# Recovering a bounded hybrid conjugacy

Here is a quantitative way of passing through a finite sequence of satellite renormalizations. A large denominator can degrade the conjugacy. Each sufficiently long block from one fixed finite alphabet can instead cut the dilatation by a factor two until it is uniformly bounded. Both assertions hold at actual centers, with arbitrary continuations of the indicated finite words.

The two analytic points are a polynomial bound for extending a prescribed marking through a thin fundamental ring and a way of keeping the beau bound inside the domain on which the preceding conjugacy is defined. We use [Dudko and Lyubich, Theorem A and §§2.2–2.2.5](https://arxiv.org/pdf/2309.02107v3#page=9). This is an informal argument.

## 1. Interpolating a boundary parametrization

Let $h$ be a smooth increasing lift of a circle diffeomorphism in turns. Choose the lift so that $|h(x)-x|\le2$. For $0<d\le1$ let
$$
               A\ge\max(1+\|(\log h')'\|_\infty,\ \|h'\|_\infty/d).
$$
We extend $h$ from the bottom of a unit cylinder to a map onto a cylinder of height $d$ with identity angular map on top and dilatation $\le C A$. The small values of $h'$ matter here. The direct lower bound $h'\ge e^{-A}$ from mean one and log oscillation would entail an exponential cost in a simple linear interpolation.

For $0\le t\le 1/2$ put
$$
 \begin{aligned}
  r(t)&=\frac1A\log\frac{1+e^{A(4t-1)}}{1+e^{-A}},\\
  X(x,t)&=(1-r(t)^2)h(x)+r(t)^2x .
 \end{aligned}
$$
This gives $r(0)=0,\ r(1/2)=1$ and
$$
      r'=4\left(1-\frac{e^{-Ar}}{1+e^{-A}}\right)
                        \le4\min(1,Ar+e^{-A}).
$$
Write $D=X_x,\ B=X_t$. Then
$$
   \max(r^2,e^{-A})\le D\le A d,\qquad
   (r')^2\le64 A^2 D,\qquad B^2\le16 D(r')^2 .
$$
Indeed $Ad\ge1$, and $B=2rr'(x-h(x))$.

Let $u(\xi,t)$ be the inverse in $x$ of $X(\cdot,t)$. Prescribe the height by integrating at fixed **new** angular coordinate $\xi$,
$$
  Y(\xi,t)=\frac1{68 A}\int_0^t\left(D(u(\xi,s),s)+r'(s)^2\right)ds .
$$
We have $Y_t>0$, $Y\le d/8$ since $D\le Ad$ and $(r')^2\le16\le16Ad$. Also $|Y_\xi|\le 1/136$ since the angular derivative inside the integral is $X_{xx}/X_x$ at the inverse point, of modulus at most $A$.

Send $(x,t)$ to $(X,Y(X,t))$. Its image is the region below the graph of $Y(\cdot,1/2)$ in the target cylinder. This is a homeomorphism by the two successive changes of one coordinate. Write $P=Y_t(X,t)$ and $q=Y_\xi(X,t)$. The derivative and Jacobian are
$$
         \begin{pmatrix}D&B\\qD&qB+P\end{pmatrix},\qquad DP,
         \qquad P=\frac{D+(r')^2}{68 A}.
$$
Hence the dilatation is bounded by a constant times $D/P+B^2/(DP)+P/D=O(A)$. For the upper half leave the angle unchanged and interpolate vertically from the graph to height $d$. Since the vertical derivative is comparable to $d$ and the other entries are bounded, this costs $O(1/d)=O(A)$. The maps agree at the seam, where $X=x$.

## 2. A uniform size for the output disks

Write $E_r(y)=\{G_y<r\}$ for the dynamical Green disk of $f_y(z)=z^2+y$ at $y\in M$. A quadratic-like map $g:U\to V$ between bounded Jordan disks with connected filled set and fundamental ring modulus $m>0$ admits a hybrid straightening with inverse $\chi$ defined on $E_1(y)$, conjugating on $E_{1/2}(y)$, with
$$
                        K(\chi)\le C\min(1,m)^{-1}.                 \tag{1}
$$
Here $\chi(E_1)\subset V$ and $\chi(E_{1/2})\subset U$. A smaller ring modulus can be substituted for $m$. We may trim the target and take the corresponding preimage if necessary, retaining at least half of any fixed lower bound.

Use the angular orientation $x-it$ for angle $x$ and outward height $t$ on both rings. Take the analytic core curve $\gamma$ at half height of the fundamental ring. Its preimage $\gamma'$ is the core of a ring of modulus $m/2$ covering the first ring with degree two. Indeed the only critical value is in the filled set and a loop around the inner disk exchanges the sheets. Choose conformal angular coordinates on the rings so that $g(\gamma'(s))=\gamma(2s)$ in turns. The disks bounded by the curves give a smaller quadratic-like restriction with the same filled set.

Consider the annulus $B$ between these curves. Its modulus $M_B$ is at least $m/2$ since it contains the inner half of the first ring as an essential subring. It also contains the outer half of the preimage ring. Each prescribed angular parametrization on the boundary, in a circumference-one uniformization of $B$, gives a circle map $h$. The lifts extend univalently on strips of half-width at least $m/4$ around the boundary lines, using the indicated half-rings and Schwarz reflection. Indeed the lift of each degree-one cylinder embedding is univalent, and reflection places the other half in the opposite half-plane. By Koebe on disks of radius $m/8$, both maps have $|(\log h')'|\le C/m$.

Take $d=\min(1,M_B)$. If $M_B\le1$ the reflected map, after subtracting its boundary height, has imaginary part bounded by $M_B$ on the strip. The harmonic gradient estimate gives $\sup h'\le C M_B/m$. Otherwise use $\sup h'\le 1+\int_0^1 |h''|\le 1+C/m$. Thus $A=1+C'/m$ suffices in §1 with this $d$, for both boundaries.

Put $M'=\max(1,M_B)$. Send a cylinder of height $M'$ to $B$ in uniformizing coordinates. At each end use §1 in a strip of height $1/3$, mapping to height $d/3$ by constant vertical rescalings before and after the interpolation. The prescribed angular map at the boundary becomes identity at the far edge of each strip. Map the middle by linear scaling in height with unchanged angle. Its height ratio is one for $M_B\ge1$ and $M_B$ otherwise. This yields (1) for the interpolation and its inverse.

Use the inverse interpolation and the exponential coordinate to obtain
$$
                \Phi:B\longrightarrow\{e^{2\pi M'}<|w|<e^{4\pi M'}\}.
$$
The angular coordinates on $\gamma',\gamma$ are the original ones. Consequently $\Phi(g(z))=\Phi(z)^2$ on $\gamma'$. Attach the exterior of the outer circle, including infinity, to the disk bounded by $\gamma$ by the analytic identification on $\gamma$. This gives a sphere with an analytic seam. Use $g$ inside $\gamma'$, the exterior-coordinate value $\Phi(z)^2$ in $B$, and squaring outside. These definitions agree at the seams and give a quasiregular branched covering of degree two.

Use the standard complex structure on the exterior and on the filled set. On $B$ use the pullback by $\Phi$, and elsewhere inside use its pullback at the first visit to $B$. This defines an invariant structure up to a null set of seams and their preimages. Pullbacks through $g$ leave the dilatation bound unchanged. Integrating and normalizing gives a monic centered quadratic $f_y$, because infinity is totally ramified and fixed. The new map is hybrid equivalent to $g$ on the smaller restriction. In the exterior coordinate the straightening $H$ is conformal and satisfies $H(w^2)=H(w)^2+y$, hence $H(w)=w+O(1/w)$ by Laurent comparison. Thus $G_y(H(w))=\log |w|$, with the corresponding identity on $B$ by one iterate. The heights are $2\pi M'$ and $4\pi M'$. Both exceed one, proving the claimed domain control. The parameter $y$ is the prescribed straightening by uniqueness.

## 3. Why the beau bound can be used inside the given domain

For a fixed $B_0\ge2$, Dudko and Lyubich give $\mu>0$ depending only on $B_0$. For any $\nu>0$ they give $N_0(B_0,\nu)$ so that any infinitely renormalizable quadratic-like map with relative periods at most $B_0$ and modulus at least $\nu$ has all renormalizations from level $N_0$ onward of modulus at least $\mu$. By [their (2.1)](https://arxiv.org/pdf/2309.02107v3#page=9) this modulus is a supremum over representatives of a germ.

Suppose we start with a given restriction $F:U\to V$ between Jordan disks of fundamental modulus at least $2\nu$. We need a representative on which **all** the intermediate applications of $F$ are defined inside $U$. Here is a way to enforce this with the same output constant. It suffices to obtain any strict lower bound below $\mu$.

Choose an analytic Jordan disk $W$ with $\overline U\subset W\Subset V$ and $\operatorname{mod}(W\setminus\overline U)\ge\nu$, using a level line of the fundamental ring. Define $W_0=W$ and take successive preimages $W_j=F^{-1}(W_{j-1})$. They are nested Jordan disks containing the filled set. On $\partial W_j$ the iterate $F^j$ maps locally biholomorphically onto $\partial W$, as the critical value stays in the filled set. The map $F:W_1\to W$ has the same filled set and modulus at least $\nu$.

Choose a conformal map $R:W\to\mathbb D$ taking the critical point to zero. It extends conformally across the boundary. Put
$$
       A=\tau\circ R,\qquad
       \tau(z)=z+\tfrac14\sum_{j\ge1}4^{-j} z^{2^j}.
$$
The derivative of $\tau-z$ has norm at most $1/4$, so $\tau$ is univalent and bi-Lipschitz on the closed disk. For each dyadic root of unity $\xi$, the real part of $\xi^2\tau''(s\xi)$ tends to positive infinity as $s\uparrow1$. Every sufficiently late summand has positive phase and its limiting magnitude tends to $1/4$ with the index. Thus $A$ has no analytic continuation across any point of $\partial W$.

Apply the theorem to $\widetilde F=A F A^{-1}:A(W_1)\to A(W)$. It has input modulus at least $\nu$ and the same combinatorics. Each finite return can first be trimmed around its filled set to keep the prescribed finite list of iterates in the domain. For any period $p$ the expression $A F^p A^{-1}$ on $A(W_p)$ has natural boundary there. Otherwise precompose the continuation with $A$ near a point of $\partial W_p$ and then with a local inverse of $F^p$ to extend $A$ across $\partial W$.

A representative of a renormalization of total period $p$ at the critical point, after undoing the linear rescaling, agrees with this expression near the little filled set. Its source lies in $A(W_p)$. Indeed a path inside the source from that set to a first boundary contact would give the forbidden extension by analytic uniqueness, since $\partial A(W_p)$ is locally a smooth arc. The target is in $A(W)$ by surjectivity. Pulling back by $A$ preserves the modulus and places the representative in the required domain. Moreover all intermediate inputs are compactly buffered in $U$ by $W\Subset V$.

## 4. A finite bounded continuation suffices

Fix the finite alphabet of direct satellites with denominators at most $B_0$, and a constant $K_0>1$. Let $\phi$ be any global $K_0$-quasiconformal map normalized at $0,1,\infty$ such that
$$
    F=\phi f_y\phi^{-1}:\phi E_{1/2}(y)\longrightarrow\phi E_1(y)
$$
is holomorphic. Its fundamental modulus is at least $1/(4\pi K_0)$ by comparison with the round ring in the Böttcher coordinate.

Choose $N\ge N_0(B_0,1/(8\pi K_0))$ positive. There is an $L$ such that whenever the first $N+L$ letters of $y$ are in this alphabet, the level-$N$ return of $F$ has an actual restriction of modulus $>\mu/2$ as in §3. We need this for centers with an arbitrary continuation.

Otherwise take a sequence with $L\to\infty$. Extract a subsequence with fixed infinite limiting coding, $y_j\to y_*$ and $\phi_j\to\phi_*$ with inverses by quasiconformal compactness. Closedness of each finite copy gives an infinitely renormalizable limiting parameter, off the root of every prefix since it has further letters. The conjugated maps converge on compact subsets of the limiting source by continuity of the Green functions and the normalized maps. The limit is holomorphic there. Its finite marked restrictions are the conjugates of restrictions in the polynomial, trimmed if necessary. The limiting conjugacy here only needs to be topological on the filled set.

By §3 take the indicated restriction for the limit with modulus strictly larger than $\mu/2$. Trim slightly to analytic Jordan boundaries preserving the strict inequality. The intermediate inputs stay compactly in the ambient source. The restriction persists as a proper degree-two map for the nearby systems by lifting the regular target boundary. More explicitly, the inverse branches near the compact source boundary persist on finitely many disks and glue with the same double covering. The enclosed disk maps properly with degree two by the argument principle. The annular modulus converges by convergence of the smooth curves.

To check the marking, let $K_j$ be the canonical little filled set of $f_{y_j}$ at the fixed prefix of length $N$. The marked return has a local quadratic-like family at $y_*$ off the root, by [Lyubich, §§5.1–5.3](https://arxiv.org/pdf/math/9903201#page=46). Its filled set varies upper semicontinuously. Indeed after trimming with a fixed target one can pass every fixed number of closed-source orbit conditions to the limit, and points on the source boundary exit. Thus $\phi_j(K_j)$ eventually lies inside the continued source. Trim the canonical restriction at each $j$ around that compact set and conjugate by $\phi_j$. Both its target and source can be taken inside the continued source by taking sufficiently deep inverse images of an initial target, where both maps agree with the same iterate. The two degree-two restrictions have the same filled set by [McMullen, Theorem 5.11](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=80), applied with the smaller source as the intersection. This proves the finite continuation assertion.

## 5. Cutting a large cost in half

A witness of cost $K$ for a marked return $T$ with model parameter $y$ is a hybrid map $\chi$ of dilatation at most $K$ on $E_1(y)$, taking zero to zero and carrying the filled set to the marked one, with $T\chi=\chi f_y$ on $E_{1/2}(y)$. Here the physical map $T$ is an iterate of a quadratic polynomial. At the initial level use the identity.

Choose $D_0>1$ large enough for (1) when $m\ge\mu/2$. Set $K_0=2D_0$, and only now take $N,L$ as in §4. If $y$ has $N+L$ further letters in the alphabet, the marked return after the first $N$ of them has a witness of cost at most
$$
                            \max(D_0,K/2).                          \tag{2}
$$

To see this, take the Beltrami coefficient $\sigma$ of $\chi$ on $E_1$ and extend by zero. Clip the modulus at $k_0=(K_0-1)/(K_0+1)$, keeping its argument, and call the result $\nu$. Integrate $\nu$ to a global quasiconformal map $\phi$ fixing $0,1,\infty$. Pullback by $f_y$ preserves $\sigma$ on $E_{1/2}$ by holomorphicity of $T$. The pointwise clipping commutes with multiplication by unit complex numbers, so the same is true for $\nu$. This gives the holomorphic $F$ of §4. The residual $r=\chi\phi^{-1}$ conjugates $F$ to $T$ there. At $\phi(z)$ its pointwise dilatation is a.e.
$$
         \frac{1+|\sigma(z)|}{1-|\sigma(z)|}
         \frac{1-|\nu(z)|}{1+|\nu(z)|}\le\max(1,K/K_0),
$$
by the composition rule and equality of the arguments. Both factors are hybrid on the corresponding filled sets, since the coefficients vanish there a.e. and quasiconformal maps preserve null sets.

Apply §4 to $F$. Straighten its prescribed level-$N$ return by §2 and compose the inverse straightening with $r$. All intermediate inputs to the return lie in $\phi E_{1/2}$ and the output in $\phi E_1$. Thus the composition is defined on the required Green disk and conjugates the new return on the smaller disk. Its label is the prescribed tail by hybrid uniqueness. The cost is $\le D_0\max(1,K/K_0)$, proving (2).

## 6. Paying for exceptional steps

Consider the initial run of $m$ satellites in the address of any component center, with further letters unrestricted. Denote their denominators by $q_i$ for $1\le i\le m$, and write
$$
                     S=\sum_{i:q_i>B_0}\log q_i .
$$
When proceeding by one letter with $i<m$, use the [model ring estimate](ModelRing.md) on the current model. By marked tuning and hybrid uniqueness, the current model parameter is the center of the remaining address, beginning with letters $i,i+1$. Its new restriction has outer disk inside $E_1$ and modulus at least $c(q_iq_{i+1})^{-8}$. On its source the first $q_i$ inputs belong to $E_{1/2}$ by $G_y(f_y z)=2G_y(z)$. Thus §2 followed by the existing witness gives a witness of cost at most
$$
                          C K(q_iq_{i+1})^8 .                       \tag{3}
$$
This estimate uses the next letter. Take $L\ge1$ in §4. Process only the first $m-1$ letters when $m\ge1$, counting the final letter as available for lookahead.

Group letters into consecutive blocks of $N$ whenever at least $N+L$ consecutive bounded letters remain at that point. Here bounded means $q_i\le B_0$. Use (2) on such a block and (3) at each remaining single step. There are $O_{B_0}(1+S)$ single steps, because each large denominator can leave at most $N+L$ unused bounded letters in the preceding run. The sum of all their positive contributions to $\max(0,\log(K/D_0))$ is also $O_{B_0}(1+S)$, since each large denominator occurs at most twice in (3).

Every block entered with $K\ge2D_0$ reduces the nonnegative logarithmic quantity by at least $\log 2$, so the number of such blocks is $O_{B_0}(1+S)$ as well. Thus for every fixed $J$ there are at least
$$
                         m/N-C_{B_0,J}(1+S)                         \tag{4}
$$
indices $1\le i<m$ with a witness of cost $\le2D_0$ at level $i$ and with the next $J$ letters bounded. Indeed take the remaining block starts, with $i$ the number already consumed. Discard the initial position and at most $J$ positions near the end of each bounded run. The constants were chosen with $B_0$ fixed first. They need no effective dependence on an expanding alphabet.
