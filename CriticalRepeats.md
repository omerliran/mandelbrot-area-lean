# Repeated segments of a critical orbit at an irrational multiplier

31 December 2026. Informal. Use $f_c(z)=z^2+c$, $x_j(c)=f_c^j(0)$, $g_U$ the inverse multiplier of a period-$p$ hyperbolic component $U$, $e(t)=\exp(2\pi i t)$. For $v=e(t)$ with $t$ irrational write $c=g_U(v)$, and let $Z_0,\ldots,Z_{p-1}$ be the neutral cycle in cyclic order.

For **every** such $v$ and reduced approximations $|t-a/q|\le A/q^2$ with $q\to\infty$, put $n=pq$. For every fixed finite $A,B>0$,
$$
 \boxed{\displaystyle
    \max_{0\le j\le Bn}|x_{n+j}(c)-x_j(c)|\longrightarrow0.}       \tag{1}
$$
In particular all continued fraction convergents work. The conclusion includes nonlinearizable cycles. For each fixed polynomial $P$,
$$
 \boxed{\displaystyle
  \max_{0\le j\le Bn}
    \left|\frac1n\sum_{l=j}^{j+n-1} P(x_l(c))
          -\frac1p\sum_{i=0}^{p-1}P(Z_i)\right|\longrightarrow0 .} \tag{2}
$$
The convergence of unshifted averages holds over **all lengths**, without any condition on continued-fraction growth. [NeutralMeans](NeutralMeans.md) proves this stronger result and identifies the limiting measure even for continuous observations. Its argument uses a wider disk from two tangent charts. The elementary version below gives additional information on the **maximum** in (1) and on growing offsets for joint observations. No rigidity on the entire Julia set is assumed or proved.

The application to the area question is the distinction between two samplings in [SatelliteAliases](SatelliteAliases.md). It needs the behavior of short critical segments at the actual roots. Ordinary equidistribution applied to an observation varying with the denominator would miss an entire area term.

## 1. Moving many marked points at once

Fix $U$ and $|v|=1$, $v\ne1$, allowing rational turns here. Then
$$
 \max_{0\le j\le BpQ}\ \sup_{|\Re u|\le A,\ |\Im u|\le\delta_B}
 |x_j(g_U(v\exp(iu/Q^2)))-x_j(g_U(v))|\ \longrightarrow 0            \tag{3}
$$
as $Q\to\infty$, with a sufficiently small fixed $\delta_B>0$. This holds also for the inverse points of the marked cycle and of zero through the same depth, continued from $v$.

Indeed take a slightly larger rectangle. [PhaseCusps §6](PhaseCusps.md#6-marking-through-a-fraction-of-the-child-period) gives distinct holomorphic marks there, after identifying repetitions in the labeling. By [WeakEscape (6)](WeakEscape.md), for small $r>0$,
$$
       G(g_U(w))\lesssim 2^{p-p/\sqrt r}\qquad (|w|\le1+r).
$$
An orbit exceeding 100 at time $j$ has $G\gtrsim2^{-j}$ by the quadratic escape estimate. Hence the marks are bounded by an absolute constant on the rectangle after decreasing $\delta_B$. For inverse points use escape in the dynamical plane.

Take a locally uniform subsequential limit $h$ of selected marks. A fixed label tends to its constant value at $v$. Otherwise pass to distinct labels. They eventually omit the continuation of each fixed label. By Hurwitz a nonconstant $h$ would omit every fixed mark value at $v$. But $h(0)$ is a limit of these very values, contradicting openness at zero. All limits are constant, proving (3). The fixed base point in this argument matters.

## 2. Contact and transfer through the entire child

Let $\zeta=e(a/q)$ and $V$ be the direct child with $g_V(1)=g_U(\zeta)$ and period $n=pq$. There is a cap $|w-1|<d$ of fixed radius on which
$$
             g_V(w)=g_U(v_q(w)),\qquad
             |v_q(w)-\zeta|\le C|w-1|/q^2 .
$$
Indeed [UniformContacts (1)–(3)](UniformContacts.md) gives
$|g_U'(\zeta)|\gtrsim |g_U'(0)|/q$,
$|g_U''|\lesssim |g_U'(0)|$ nearby, and
$|g_V'|\lesssim |g_U'(\zeta)|/q^2$. Invert on a disk of radius $c_1/q$ in the parent coordinate using the linear approximation and quarter theorem, decreasing $d$ absolutely.

For the approximations in (1), take $Q=q$ in (3), enlarge $A,B$ there by fixed amounts as necessary and decrease $d$. The cap stays in the rectangle of (3) in rescaled coordinates. Thus the marks at the child differ from those at $g_U(v)$ by $o(1)$ there through time $(B+1)n$. On the larger disk $|w|<1+\eta_B$ all these marks are bounded by WeakEscape applied to the child, for some fixed $\eta_B>0$. Take the cap small enough to lie in this disk. Normality and the identity theorem applied to any selected index give
$$
  \sup_{|w|\le1}\ \max_{0\le j\le(B+1)n}
             |x_j(g_V(w))-x_j(c)|\longrightarrow0 .                \tag{4}
$$
At $w=0$ the critical point is periodic with period $n$. This proves (1).

## 3. A second return estimate allowing arbitrary approaches

Let $H$ vary over components of period $n\to\infty$, with centers tending to a nonparabolic boundary parameter. Then
$$
 \sup_{|w|\le1}\ \max_{0\le j\le Bn}
   |x_{n+j}(g_H(w))-x_j(g_H(w))|\longrightarrow0 .                 \tag{5}
$$
There is no angular approximation requirement in (5).

For $|w|<1$ write $D_i$ for the immediate basin phases and $\phi_i:\mathbb D\to D_i$ for their Riemann maps with $\phi_i(0)=Z_i$, now the attracting cycle, $0\in D_0$. The phase maps are proper, the first of degree two and the rest conformal. Here we use the usual simply connected immediate basins of a quadratic polynomial with connected filled set, and capture of the unique critical point by the immediate basin. Thus the first return in $D_0$ is conjugate to a degree-two Blaschke product fixing zero. Its critical point in the disk has modulus
$$
                t_w=\frac{|w|}{1+\sqrt{1-|w|^2}}                  \tag{6}
$$
by differentiation. All subsequent internal coordinates have modulus at most $t_w$ by Schwarz. For $|w|\le1/2$ Koebe gives
$|x_j-Z_{j\bmod n}|\lesssim|\phi_{j\bmod n}'(0)|$ uniformly in time.

All these radii tend to zero uniformly on $|w|\le1/2$. Otherwise a fixed open disk is inside one phase along a subsequence by quarter and compactness. The parameter limit is unchanged by the diameter bound and disjoint component areas. At any fixed distinct forward times the images of this disk are in disjoint phases for large $n$. Their limits are open, bounded by 2 and pairwise disjoint. Any overlap would persist by local mapping degree at interior preimages. The disk would therefore be in a bounded Fatou component of the limiting polynomial. An attracting cycle would persist in a neighborhood, impossible on the boundary. By [Sullivan's theorem and the classification of periodic Fatou components](https://people.math.harvard.edu/~ctm/papers/home/text/class/notes/pn/course.pdf), at a nonparabolic limit the only possible bounded behavior is eventual entry in a Siegel disk. There an open set overlaps some later image by irrational rotation, a contradiction.

This proves the inner disk version of (5). The same boundedness on $|w|<1+\eta_B$ as in §2 and three circles give (5) on the closed disk. In particular (5) applies at the roots of all direct children whose turns approach a fixed irrational turn, however slowly. It compares the orbit at the root to itself at a later time. Transferring to a fixed irrational parameter in (4) uses the approximation rate.

## 4. Bounds for shifted blocks and proof of (2)

Continue with an arbitrary period-$n$ component $H$. Write $m=dA/\pi$ for normalized area. For $|w|\le r<1$ and $|z|\le t_w\le r$, the Dirichlet integral and Cauchy–Schwarz give
$$
              |\phi_i(z)-Z_i|^2\le m(D_i)\log\frac1{1-r^2}.
$$
The disjoint phases have total normalized area at most four.

Fix integer offsets $0\le h_1,\ldots,h_k\le J$ and a polynomial $P$ of $k$ variables. With periodic indexing set
$$
 S(w)=\frac1n\sum_{i=0}^{n-1}P(Z_{i+h_1},\ldots,Z_{i+h_k}),\quad
 Y(w)=\frac1n\sum_{j=0}^{n-1}P(x_{j+h_1},\ldots,x_{j+h_k})
$$
at $g_H(w)$. The cyclic mean $S$ extends boundedly and analytically to a fixed enlarged disk. The marked cycle continues along paths avoiding 1 by simplicity and [MultiplierSheets](MultiplierSheets.md). Loops returning inside the unit disk must preserve the unique attracting cycle and hence its cyclic order. Boundedness of periodic points removes the puncture. At the root of a direct child the limiting cycle repeats the parent cycle $q$ times. Indeed its limit is parabolic for the $n$-iterate and the parent cycle accounts for the unique parabolic orbit.

Put $\eta=c_2(1+J/n)^{-2}$ with $c_2>0$ small. Uniformly on $|w|\le1$,
$$
 \begin{aligned}
 |Y(w)-S(w)|^2 &\lesssim_P \frac{\log\log(16n)+\log(1+J/n)}n,\\
 \frac1n\sum_{j=0}^{n-1}|x_{j+h+n}-x_{j+h}|^2
       &\lesssim\frac{\log\log(16n)+\log(1+J/n)}n
                        \qquad (0\le h\le J).                     \tag{7}
 \end{aligned}
$$
On $|w|\le r$ both left sides are $O_P(n^{-1}\log(1/(1-r^2)))$, since each lag visits every phase once, using the disk bound above and Cauchy–Schwarz. On $|w|\le1+\eta$ both are bounded by WeakEscape through time $2n+J$. Apply three circles to the scalar difference and to the vector of differences divided by $\sqrt n$, testing with all unit linear functionals. At $r=1-\eta/\log(16n)$ the exponent of the outer bound is $O(1/\log(16n))$, which gives (7).

Thus (7) gives convergence even for $J=\exp(o(n))$ on the child. For (2) use $k=1$, $J=\lfloor Bn\rfloor$ at $w=1$, then (4) and continuity of the simple parent cycle. The same proof works for joint polynomial observations with any fixed number of lags through $Bn$, comparing with the corresponding lags modulo $p$. The larger range of offsets in (7) is a statement on the closed child only.

## 5. One further consequence of (1)

For every irrational neutral parameter the critical point belongs to the Julia set. Indeed (1) gives recurrence to zero. A recurrent Fatou point at such a parameter would belong to a periodic rotation disk by the classification in §3 and the [Fatou–Shishikura inequality](https://arxiv.org/abs/math/9902158). Infinity and the neutral cycle already account for the two nonrepelling cycles. The critical point is impossible in a rotation disk since the return map there is conformal. This argument will locate the limit measure on the boundary of the full Siegel disk in [NeutralMeans](NeutralMeans.md).
