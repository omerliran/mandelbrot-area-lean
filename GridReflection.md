# A reflection on a fixed grid

Informal calculation, 29 December 2026. Start with [the angular pairs](Chords.md) and put
$$
       d=2^{n+1},\qquad N=d-1,\qquad h=\pi/d,\qquad \omega=e^{ih}.
$$
Take $0<t<\pi$ with $t/\pi$ irrational. A rank $l$ pair has endpoints satisfying $2^l\theta=t\bmod\pi$, and the earlier signs of $\sin(2^j\theta-t)$ agree. Round **each** endpoint angle to $rh$ with $r=\lfloor\theta/h\rfloor$, retaining its pair. Distinct endpoints may land at the very same vertex. Write $a_i,b_i$ for the rounded unit points, and set
$$
 \begin{aligned}
  V_j&=(a_i^j-b_i^j)_i,\qquad V=[V_1,\ldots,V_N],\\
  K&=\operatorname{diag}(1,\ldots,N),\qquad S=\sin(hK),\qquad
  J_{jk}=\mathbf1_{j+k=d},\qquad D=\operatorname{diag}(a_i^d).
 \end{aligned}
$$
Both endpoints in each pair round by the same amount. We prove $V$ is invertible and
$$
 \boxed{\begin{gathered}
 U=\sqrt S\,V^{-1}DV\,(\sqrt S)^{-1}=I-2P,\qquad
 P=P^*=P^2,\quad \operatorname{rank}P=\lfloor t/h\rfloor,\\
 X=-V^{-1}\overline V,\qquad
 A=\sqrt S\,X\,(\sqrt S)^{-1}=-U J,\quad A=A^{\mathsf T},\quad AA^*=I.
 \end{gathered}}                                                      \tag{1}
$$
All these maps in the Fourier basis are constant on each open grid interval for $t$. A full half circle gives $d$ projections with ranks $0,\ldots,d-1$. For $d>2$ the entry of interest is
$$
                   p=X_{11}=2P_{1,d-1}.                              \tag{2}
$$
The negative space of $U$ is specified by a subset of the binary digits of the grid index. The location of this space relative to the first Fourier modes matters for (2).

## 1. A permutation on the half-grid

Assign a value $g_r$ throughout the open cell $(rh,(r+1)h)$. Write $\delta_r=g_r-g_{r-1}$ cyclically. Each of the $d$ sign words of length $n+1$ occurs once among even grid points and once among odd grid points. Indeed each word is a loop in [Chords §1](Chords.md#1-the-loops), and on a loop $e^{id\theta}$ traverses the circle exactly once. Let $\pi_t$ be the permutation of $\{0,\ldots,d-1\}$ such that grid points $2r$ and $2\pi_t(r)+1$ have the same word.

We have the equivalence
$$
 \boxed{\quad g\text{ matches at all rounded pairs}
    \quad\Longleftrightarrow\quad
     \delta_{2r}+\delta_{2\pi_t(r)+1}=0\quad(0\le r<d).\quad}         \tag{3}
$$
Follow a loop of the original pairs. The total change at the two grid points equals the sum, with signs, of endpoint differences across its jumps. Those differences are exactly the rounded pair discrepancies with the chosen cell values. The incidence graph between loops, with one edge per chord, is a tree. Splitting a loop preserves connectivity and ends with $d$ vertices and $d-1$ edges. So the vanishing of the sums at every vertex is equivalent to the vanishing of each discrepancy. This covers cells with several endpoints.

Project further onto the $d$ cells of size $2h$, replacing vertex $r$ by $\lfloor r/2\rfloor$. The resulting pairs give a second tree. Take $g_{2j}=g_{2j+1}$ in (3). Then the odd differences vanish. Matching forces the even ones to vanish as well. Thus only constants match on this second graph, giving connectivity and the claim by the edge count.

Set $a=\lfloor t/h\rfloor$ in this note only. The word at a grid point cannot change for $ah<t<(a+1)h$, since every $2^j rh$ is a grid angle. Thus the matching space depends just on $a$.

## 2. Orthogonality

All endpoints of rank $l$ have rounded indices congruent to
$$
            \lfloor a/2^l\rfloor\bmod (d/2^l).
$$
Their parity is bit $l$ of $a$. Call each row of $V$ even or odd according to that parity. Each group of rows is separately linearly independent. Within a group the rows are differences of rows of the $d$-point discrete Fourier matrix on the second tree, times common column factors of modulus one. The constant column of differences is zero, and the rows of any subset of tree edges are independent in the incidence matrix.

For $m$ odd with $0<m<2d$,
$$
          \sum_{j=1}^{d-1}\frac{\omega^{jm}}{\sin(jh)}=i(d-m).        \tag{4}
$$
Pair opposite indices $j,d-j$ for the real part. For the imaginary part, starting at $m=1$ each increment by two adds $2\sum_{j=1}^{d-1}\cos((m+1)jh)=-2$ as long as $m+2<2d$.

Even rows of $V(\sqrt S)^{-1}$ are orthogonal to odd ones. The inner product is the mixed difference of (4) for the two endpoint indices of each. The linear terms cancel. The jump term is proportional to the oriented crossing number, which is zero. The two pairs still have disjoint endpoints and do not cross since rounding preserves cyclic order up to ties. Only pairs of **opposite** parity are used here.

This proves invertibility. The rows of $V(\sqrt S)^{-1}$ diagonalize $U$ from the left. Identify a row with its adjoint in specifying a subspace. Then the orthogonal projection $P$ onto the span of the odd rows has rank
$$
         \sum_{l=0}^n 2^l\,\mathbf1_{\{\text{bit }l\text{ of }a=1\}}=a .
$$
The even rows span its orthogonal complement. This gives $U=I-2P$. Since $\bar V=DVJ$ and $S$ commutes with $J$, we have $A=-U J$ and $A$ is unitary. The identity $X\bar X=I$ implies $A\bar A=I$, so $A$ is symmetric.

Finally $X$ in (1) is obtained by solving with input $z^{-j}$ and correction supported on frequencies $1,\ldots,N$ in (3), separately for each $1\le j\le N$. This proves that $X,A,U,P$ are constant throughout each open grid interval, even across changes of the original matching.

## 3. A formula with one permutation

Put $E=\omega^K$, $T=\tan(hK/2)$, and let
$$
     F_{rj}=d^{-1/2}\omega^{2rj},\quad 0\le r<d,\quad 1\le j\le N,
     \qquad (\Pi v)_r=v_{\pi_t(r)},\qquad B=F^*\Pi F E .
$$
The range of $F$ is the mean-zero space. Thus $B$ is unitary. In fact
$$
 \begin{aligned}
     Y&=(I+B)^{-1}(I-B)
          = i E^{-1/2}\sqrt T\, U\sqrt T\, E^{1/2},\\
     p&=\omega Y_{1,d-1}.
 \end{aligned}                                                       \tag{5}
$$
Take $E^{1/2}=\exp(ihK/2)$. To prove (5), compare in (3) the powers $z^k$ and $z^{k-d}$. On the even grid their differences are column $k$ of $\sqrt d F$ times $1-\omega^{-k}$ and $1+\omega^{-k}$, respectively. On the odd grid there are the additional factors $\omega^k$ and $-\omega^k$. The equations are therefore
$$
       (I+B)(I-E^{-1})XJ+(I-B)(I+E^{-1})=0.
$$
The homogeneous system for the first term has trivial kernel by invertibility of $V$, so $I+B$ is invertible. Use (1) and the half-angle formulas. The first entry follows using $T_{11}T_{d-1,d-1}=1$.

A convenient recursive specification of the permutation works entirely on indices. At $d=1$ take the identity. At size $d=2m$ write $a=2b+\epsilon$ with $\epsilon=0,1$. For $\epsilon=1$, lift the size-$m$ permutation of index $b$ through reduction modulo $m$ so as to preserve the interval $\{b+1,\ldots,b+m\}$ and its complement modulo $d$. For $\epsilon=0$, use that same lift and then exchange the two output indices $b,b+m$. Indeed the later signs are those of the lower system by doubling. For the first sign, the even sites with positive sign are exactly the indicated interval for both indices $a$. The odd sites use this interval if $\epsilon=1$, and the interval $\{b,\ldots,b+m-1\}$ if $\epsilon=0$.

It follows also that $B$ has no eigenvalue $1$, and exactly $a$ eigenvalues in the open upper semicircle, counted with multiplicity. This follows from inertia in (5) and $(1-e^{i\theta})/(1+e^{i\theta})=-i\tan(\theta/2)$.

## 4. Rounding does not change the limit

On the full-measure set of [Chords §3](Chords.md#3-pointwise-convergence), also require that $q=t/\pi$ is normal in base two. This holds almost surely by ergodicity of doubling. Write angles in turns in the following argument. At depth $n$ put an edge between the two grid cells of every pair. Denote by $L_n(x)$ the number of cells in the component of $x$, taking cells closed on the left, and $M_n=\max_x L_n(x)$. At depth $-1$ take two isolated cells. Write $x\sim_n y$ for membership in the same component and $Tx=2x\bmod1$ in this section.

Doubling maps a cell at one depth onto a cell at the preceding depth. All positive-rank pairs form two lifts of the previous forest: each edge lifts to a matching of the two fibers, by the two inverse signs. Each component, being a tree, has two disjoint copies upstairs. Add the rank-zero pair. This connects the two copies of the component containing $q$. Thus we still have a forest, and
$$
 \begin{aligned}
 L_n(x)&=L_{n-1}(Tx)\,2^{\mathbf1_{\{Tx\sim_{n-1}q\}}},\\
 M_n&=\max(M_{n-1},2L_{n-1}(q)),\\
 \log_2 L_n(x)&=\sum_{r=1}^{n+1}\mathbf1_{\{T^r x\sim_{n-r}q\}} .
 \end{aligned}                                                       \tag{6}
$$
In particular $M_n/2^{n+2}$ is nonincreasing and takes dyadic power values. Its limit must be zero. Otherwise $M_n$ would double at every sufficiently large step. At each such step there would be a unique largest component, containing $q$ to allow the next doubling. Projecting that component down gives $Tq\sim_m q$ at every sufficiently large $m$. Project $Tq\sim_{m+j}q$ down by $j$ further steps to find $T^{j+1}q\sim_m T^j q$ for every $j\ge0$. This contradicts density of the orbit in view of the other components at any fixed large $m$.

For any fixed $m$, each event in (6) with $n-r\ge m$ implies
$$
                T^{n-m}x\sim_m T^{n-r-m}q .
$$
The counted iterates of $q$ thus lie in one component at depth $m$. By normality their number is at most $n M_m/2^{m+2}+o_m(n)$ uniformly in $x$ since there are finitely many components. There are at most $m+1$ other terms. Taking $m\to\infty$ gives $M_n=2^{o(n)}$.

Fix a principal index $j$. The continuous Faber trace $f$ of Chords §3 has principal part $z^{-j}$ and positive-frequency coefficients $\gamma_{kj}$ (output index first here, so $\gamma_{kj}=\gamma^{\mathrm{Chords}}_{jk}$), matches at the actual endpoints and belongs to $H^{1/2+\epsilon}$ for some $\epsilon>0$. The oscillations $o_I$ of $f$ on the closed cells satisfy $\sum_I o_I^2\le C_{t,j}\rho^n$ with $\rho<1$. In each component $B$ choose one point of one of its cells and assign its value of $f$ to all the vertices of $B$. The resulting array $g$ matches on all rounded pairs. By walking the path of actual endpoint matches,
$$
          \sum_r |g_r-f(\omega^r)|^2
           \le \sum_B |B|\bigg(\sum_{I\in B}o_I\bigg)^2
           \le M_n^2 \sum_I o_I^2 .
$$
Write $g_+$ and $g_-$ for its discrete Fourier coefficients at the positive and negative indices $1,\ldots,d-1$ respectively, with a factor $1/(2d)$ in the transform. Ignore the constant and the frequency $d$, which already match. Thus $g_+=Xg_-$. In the squared norm with weights $s_k=(d/\pi)\sin(kh)$, $X$ is an isometry by (1). The difference from the sampled $f$ costs $O(M_n^2\rho^n)$ in the sum of both squared norms by discrete Parseval. The difference between the sampled and true Fourier coefficients of $f$ costs $O_{t,j}(d^{-2\epsilon})$. Indeed the absolutely convergent aliases at each $|k|<d$ satisfy
$$
 \left|\sum_{m\ne0} f_{k+2dm}\right|^2
     \le C_\epsilon d^{-1-2\epsilon}\sum_{m\ne0}|k+2dm|^{1+2\epsilon}
                               |f_{k+2dm}|^2 .
$$
Summing and using $s_k\le d$ gives the assertion. Applying the isometry to $g_--e_j$ now yields
$$
             \sum_{k=1}^{d-1}s_k |X_{kj}-\gamma_{kj}|^2
                              =O_{t,j}(\eta^n),\qquad \eta<1 .       \tag{7}
$$
Since $s_k\to k$ and $s_k\le k$, this also gives strong column convergence of $A$ to the conjugate dynamical Grunsky matrix in the normalization of Chords. In particular,
$$
       -2\bar p\longrightarrow \Psi(e^{2it})
$$
almost everywhere and in all finite angular $L^p$ spaces, using $|p|\le1$. No claim about taking a derivative in $t$ in this convergence is needed.

## 5. The signed sum in permutation coordinates

For dyadic $L\ge4$ and $d=2^{n+1}\ge L$ use $B_a$ from (5) at index $a$ and put
$$
          R_{n,a}=[(I+B_a)^{-1}]_{1,d-1}.
$$
Then
$$
    \boxed{\displaystyle
       \frac{|M|}{\pi}=\lim_{L\to\infty}\lim_{n\to\infty}
            \frac{16}{d\sin(2\pi/L)}
               \sum_{a=0}^{d-1}
                    \Im\big(R_{n,a}\overline{R_{n,a+d/L}}\big).}       \tag{8}
$$
Indices wrap modulo $d$. Indeed $Y=2(I+B)^{-1}-I$ in (5), so the approximate landing in §4 is $-4\bar\omega\,\overline{R_{n,a}}$. At fixed $L$ convergence in angular $L^2$ suffices in the integral of the product at the shift $1/L$ in turns. For the limit in $L$, the Fourier multiplier of the normalized signed form is $\sin(2\pi j/L)/\sin(2\pi/L)$. It tends to $j$ with modulus at most $|j|$, giving the area theorem by dominated convergence. This does not justify setting $L=d$ or supply a finite evaluation. See also the [two-reflection determinant](TwoReflections.md) and the [exact checks](check_reflections.py).
