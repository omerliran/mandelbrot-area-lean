# Neutral pairs on two intervals

Informal proof, December 28. This part gives an estimate for
**all finite intensities** simultaneously. It uses an elementary
decomposition into matchings. The identity behind the decomposition
can also be recognized in the multiple SLE$_4$ partition functions
of [Peltola and Wu, Theorems 1.1 and 1.5](https://arxiv.org/pdf/1703.00898).
We give the combinatorial proof, with no stochastic input.

Let $H:[-1,1]\to[-1,1]$ be a smooth increasing diffeomorphism.
Take distinct $x_i\in(-1,1)$, positive weights $\nu_i$ and
an activity $b\ge0$. Sum over all $d_i\in\{-1,0,1\}$ of total
zero. For the ordered list $I$ of the occupied indices and
any increasing coordinates $z_i$, define
$$
       P_z(I,d)=\prod_{i<j\text{ in }I}|z_i-z_j|^{d_i d_j/2}
             =\frac{\Delta(z_+)\Delta(z_-)}{\sqrt{\Delta(z_I)}} .
$$
Here the subscripts are the two signs, and all Vandermondes use
increasing order. Give this configuration probability proportional
to
$$
     b^{|I|}P_x(I,d)P_H(I,d)\prod_{i\in I}\nu_i H'(x_i)^{1/4},       \tag{1}
$$
where $P_H$ uses $H(x_i)$, and the empty weight is one.
Take $x_i=\cos((i+1/2)\pi/N)$ in increasing order and
$\nu_i=(\pi/N)(1-x_i^2)^{1/4}$, i.e. the angular quadrature
for $\rho(x)dx=(1-x^2)^{-1/4}dx$. For any function $f$ write
$D_f=\sum_i d_i f(x_i)$.

The hypothesis on a family of such maps $H$ is that
$$
 K_H(x,y)=\left(\frac{(x-y)^2H'(x)H'(y)}
                           {(H(x)-H(y))^2}\right)^{1/4}\to0
            \quad\text{in measure on the square}.                    \tag{2}
$$
[Gates](Gates.md) §6 gives this for the interior maps of the
quadratic orbit domains. It also applies to the true exterior
equipotentials of $M$ by the same argument, using their exact
angles. Our conclusion, with $x$ the identity function, is
$$
   \boxed{\displaystyle
    \lim_{H}\ \limsup_{N\to\infty}\
     \sup_{\substack{0\le b\le b_0\\ \|f\|_\infty\le1}}
            \left|\mathbb E(D_x D_f)\right|=0}                      \tag{3}
$$
for every finite $b_0$. The first limit ranges along the family in (2).
The order of these limits matters.

## 1. Matchings with positive weights

For any even list $I$ there are nonnegative numbers $Z_z(\alpha)$
on perfect matchings of the list such that
$$
           P_z(I,d)=\sum_{\alpha\sim d} Z_z(\alpha) .               \tag{4}
$$
The relation $\alpha\sim d$ means that every edge connects
opposite signs. The weights can be supported on noncrossing
matchings, though that extra property will not be needed.

Here is a proof. Translate and scale first so that the coordinates
are distinct nonnegative integers $m_i$. For $|I|=2n$, use
lattice paths from $(-m_i,0)$ to $(0,j)$, $0\le j<n$, with
steps $(1,0),(1,1)$. Add a vertical input edge at each source
from height $-1$ and a terminal edge continuing to the right at
each sink. The path counts are $\binom{m_i}j$. For either sign
class the determinant with these columns is its Vandermonde
divided by $\prod_{j=0}^{n-1}j!$. It counts vertex-disjoint
families with one path from each source of that sign and one
to each sink. Indeed in the determinant expansion intersecting
families cancel by interchanging tails at the first intersection.
Disjoint families end in the required order by planarity.

Superpose two such families, one of each color. Forget their
colors but keep edge multiplicities. At a vertex visited once
join the incoming and outgoing edges. At one visited twice join
the two incoming edges to each other and the two outgoing
edges to each other. Double edges may be given two distinguishable
copies, dividing counts by two at each such edge. The sink ends
of the two terminal copies are also joined. The resulting trails
pair the sources and may include closed circuits. Along a trail
colors must switch exactly where the direction reverses. Hence
the two ends have opposite colors. Conversely reversing the
colors on any whole trail preserves admissibility at every
vertex, since only paired edges are changed there. The number
of colorings giving either orientation of each open trail is
therefore independent of the orientations, for any superposition
that occurs. Grouping by the induced matching proves (4), with
the normalizing factors already computed. At each shared vertex
incoming edges are consecutive in cyclic order and so are the
outgoing edges, permitting planar trails.

The scale factor under a positive dilation is independent of
$d$ by neutrality. Thus this proof covers rational coordinates.
For real coordinates take a limit. Each matching weight is
bounded by the value of $P_z$ for any one compatible coloring,
so simultaneous subsequential limits exist.

**Deletion.** For a partial matching $\alpha_0$ with endpoints
$J\subset I$ and a fixed coloring $d$ of $I\setminus J$,
$$
 \sum_{\substack{\alpha\supset\alpha_0\\
           \alpha\setminus\alpha_0\sim d}} Z_z(\alpha)
       \le P_z(I\setminus J,d)
                    \prod_{ij\in\alpha_0}|z_i-z_j|^{-1/2}.          \tag{5}
$$
For an unbalanced remainder take the right side as zero.
Indeed extend $d$ by orienting the edges of $\alpha_0$
arbitrarily. The sum on the left is bounded by (4) for
every extension. Take their geometric mean with independent
fair orientations. All cross terms in the log have mean zero.
This step needs only positivity and (4).

## 2. Marking one loop

Put zero on the diagonals of the symmetric matrices
$$
 A_{ij}=\frac{\sqrt{\nu_i\nu_j}}{\sqrt{|x_i-x_j|}},\qquad
 B_{ij}=\frac{\sqrt{\nu_i\nu_j}\,(H'(x_i)H'(x_j))^{1/4}}
                   {\sqrt{|H(x_i)-H(x_j)|}}\quad(i\ne j).
$$
Apply (4) twice in (1). Each superposition of the two matchings
is a disjoint union of even cycles, with two parallel edges
allowed. Conditional on the superposition, the signs alternate
around each cycle with independent fair orientations. Hence the
conditional mixed moment is a sum over single marked cycles
of products of alternating sums.

For a fixed cycle of length $2k$, prescribe both its edge
matchings and fix the occupied sites and colors off the
cycle. Use (5) separately in the two coordinates. The weight
summed over all extensions with the prescribed cycle is bounded
by the weight of the remaining configuration times
$$
          2b^{2k}\prod_{ij\text{ on first matching}} A_{ij}
                   \prod_{ij\text{ on second matching}} B_{ij}.
$$
The factor two counts the cycle orientations. Summing the remaining
weights, even allowing the deleted positions for the upper
bound, cancels against the normalizing constant.

For $k=1$ the alternating product of the marks has absolute
value at most $2|x_i-x_j|$. For $k\ge2$ use $(2k)^2$.
The sum of the matrix products at length $2k$ is bounded
by $\operatorname{Tr}((AB)^k)$ by listing consecutive
vertices starting with the first type of edge, and allowing
repeated vertices in the upper bound. The trace is nonnegative
and bounded by $\|AB\|_{\rm HS}^k$ for $k\ge2$ by
Hilbert–Schmidt Cauchy–Schwarz and the operator norm bound.
Thus
$$
 \left|\mathbb E(D_x D_f)\right|
  \le 4b^2\sum_{i<j}\nu_i\nu_j K_H(x_i,x_j)
       +8\sum_{k=2}^N k^2\big(b^2\|AB\|_{\rm HS}\big)^k .          \tag{6}
$$
No bound on the mean number of occupied sites is needed.

## 3. A uniform operator estimate

Use Lebesgue measure on the interval. For nonnegative
$q\in L^2$ let $T_q$ have kernel
$$
             T_q(u,v)=\frac{\sqrt{q(u)q(v)}}{\sqrt{|u-v|}}.
$$
This is a positive compact operator with
$\sum_j s_j(T_q)^3\le C\|q\|_2^3$ for its singular values.
We include the elementary estimate. Positivity follows by
representing $|r|^{-1/2}$ as a positive integral of
$e^{-t|r|}$, which have nonnegative Fourier transforms.
For the trace of the cube one needs to bound
$$
 \int \frac{q(u)q(v)q(w)}
  {\sqrt{|u-v||v-w||u-w|}}\,du\,dv\,dw .                            \tag{7}
$$
Extend $q$ by zero to the line. For a dyadic interval $I$ let
$a_I=|I|^{-1/2}\int_I q$. For any finite family of distinct
dyadic intervals,
$$
 \left\|\sum_{I\in\mathcal F}|I|^{-1/2}\mathbf1_I\right\|_2^2
              \le C\#\mathcal F .
$$
Indeed the inner products with larger containing intervals
sum geometrically for each $I$. Thus
$\#\{I:a_I>t\}\le C\|q\|_2^2/t^2$ and $a_I\le\|q\|_2$,
giving $\sum a_I^3\le C\|q\|_2^3$. The same sum bound holds
with $a_{3I}$ in place of $a_I$, since $3I$ is a union of
three neighbors.

Group triples by the nearest and furthest pair distances,
rounded up to dyadic sizes $r\le R$. The other distance is
at least $R/4$. Center at one of the closest two points and
take containing dyadic intervals $J\subseteq I$ of lengths
$r,R$. The other two points are then in $3J,3I$, respectively.
The integral is bounded by a constant times
$$
 \sum_{h\ge0}2^{-h/2}
   \sum_{J\subseteq I,\ |I|=2^h |J|}a_{3J}^2 a_{3I}
 \le C\sum_{h\ge0}2^{-h/2+h/3}\|q\|_2^3
$$
by Hölder, since each $I$ occurs $2^h$ times. This proves
the estimate. To justify the operator assertion first truncate
the positive integral in $t$ to a compact interval, giving
Hilbert–Schmidt operators for which the trace is the cyclic
kernel integral. These are Cauchy in the Schatten 3-norm by
the same formula for their positive differences and dominated
convergence in (7). This also identifies the limiting kernel
by integration on bounded nonnegative tests.

## 4. Passage to the limit

Put $\mathcal A=T_\rho$ and let $\mathcal B$ have kernel
$$
    \mathcal B(x,y)=\mathcal A(x,y)K_H(x,y).
$$
Under $u=H(x)$ the latter operator is unitarily equivalent
to $T_q$ with $q(H(x))=\rho(x)/\sqrt{H'(x)}$. Its $L^2$
input norm is thus unchanged. By §3 both operators are
positive and their Schatten 4-norms are uniformly bounded.

By (9) of Gates and (2), $K_H$ tends weakly to zero in
$L^2(dx\,dy)$. This gives weak operator convergence of
$\mathcal B$ to zero on bounded tests with separated supports.
For full weak convergence we check the diagonal. For bounded
tests and any interval $I$, the integral of the nonnegative
kernel over $I\times I$ is at most
$C |I|\,\|\rho\|_{L^2(I)}$ by applying §3 just to the
restricted interval. Partition into intervals of length at
most $\epsilon$, using neighboring pairs as well to cover
the diagonal strip. The resulting bound is $o(1)$ uniformly
as $\epsilon\downarrow0$. This proves weak convergence on
bounded tests and then on all $L^2$ tests by density.
By positivity and uniform operator norm it follows that
$\mathcal B$ tends strongly to zero.

Consequently
$$
             \|\mathcal A\mathcal B\|_{\rm HS}\to0.                \tag{8}
$$
Indeed approximate $\mathcal A$ by a fixed finite rank
operator in the Schatten 4-norm. Its product with $\mathcal B$
tends to zero in Hilbert–Schmidt norm by strong convergence
and self-adjointness. The remaining product is bounded in
that norm by the product of the two Schatten 4-norms,
by Cauchy–Schwarz on the squares.

For each fixed smooth $H$ we have
$$
  \lim_{N\to\infty}\|AB\|_{\rm HS}^2
            =\|\mathcal A\mathcal B\|_{\rm HS}^2.
$$
Indeed expand as a cyclic sum of four kernel factors.
The corresponding integral for four $\mathcal A$ factors
is finite by §3 and the same positive truncation, taking
the fourth power. Each $\mathcal B$ factor is dominated
by a constant depending on $H$ times $\mathcal A$.
To verify dominated convergence on the grid, use the
cosine images of equal angular intervals as cells. Each
$\nu_i$ is comparable with the integral of $\rho$ on its
cell and the ratios tend to one for interior points. On
a pair of different cells the distance between arbitrary
points is at most an absolute constant times the distance
between their cosine nodes, by the sine difference formula.
Thus the step approximation of the distance kernel using
the node values and zero on equal cells is dominated by a
constant times the continuous distance kernel, almost
everywhere. This proves the assertion. The first sum in
(6) also converges by ordinary quadrature since $K_H$
is continuous at fixed $H$.

Finally $\rho(x)\rho(y)$ is in $L^2$ on the square, so
the first integral tends to zero by the weak convergence
of $K_H$. In the second sum of (6), for sufficiently late
$H$ and then sufficiently large $N$ the geometric ratio
is at most $1/2$, and its limiting value tends to zero
by (8). This proves (3).

The estimates also apply along a growing bound $b_0=b_0(H)$
provided both $b_0^2\|\mathcal A\mathcal B\|_{\rm HS}$ and
$b_0^2\int K_H \rho(x)\rho(y)\,dx\,dy$ tend to zero. They
leave the larger activity range open.
