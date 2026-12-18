# The grid gap and the Lambert limit

**What remains open here.** I have no proof that the gap tends to zero
and no finite closed form for the limit. Lean proves a geometric criterion
for the first assertion, a natural boundary for the function in the second,
and a conditional implication connecting the two. All theorem names below
are in the namespace `MandelbrotArea.Periods`.

Use planar area $|\cdot|$. For $f_c(z)=z^2+c$, put
$P_n(c)=f_c^{\circ n}(c)=f_c^{\circ(n+1)}(0)$. The Mandelbrot set $M$
consists of the parameters with bounded critical orbit. Let $T_q$ be the
set where $f_c^{\circ q}$ has an attracting fixed point, $H_q$ the set
whose **first** successful test is $q\ge 1$, and $A_q=|H_q|$. Write

$$
H=\bigcup_{q\ge 1} H_q,\quad E=M\setminus H,\quad
S=|H|=\sum_{q\ge 1}A_q,\quad L(x)=\sum_{q\ge 1}|T_q|x^q.
$$

The [earlier grid proof](Progress.md) defines $a_n$ as the area of cells
certified to be attracting, and $u_n$ as 36 minus the area of cells
certified to escape in $[-3,3)^2$. It gives

$$
\lim_{n\to\infty}(u_n-a_n)=|E|=|M|-S,\qquad
\lim_{x\uparrow1}(2L(x)-4L(x^2))=S.
$$

### Where to inspect the proofs

| Result | Lean source |
| --- | --- |
| Exact remaining geometric conditions | [`gap_zero_geometry`](MandelbrotArea/Link.lean) |
| Centers near boundary points | [`center_free_disk` and `boundary_centers`](MandelbrotArea/Centers.lean) |
| A null subset of $E$ defined by critical returns | [`regular_null`](MandelbrotArea/Distortion.lean) |
| Conditional gap theorem | [`Neighborhoods.gap_zero_of_cover`](MandelbrotArea/Towers.lean) |
| Dense singular directions | [`radial_limit`](MandelbrotArea/Radial.lean), [`natural_boundary`](MandelbrotArea/NaturalBoundary.lean) |
| Recovery of the limit from all directions | [`endpoint_mass` and `gap_mass`](MandelbrotArea/Spectrum.lean) |
| Conditional gap theorem using the left slope | [`Neighborhoods.gap_zero_of_slope_and_cover`](MandelbrotArea/Link.lean) |

## How close are the attracting parameters?

Call $a$ a center if some $P_n(a)=0$. Then zero is periodic, with
multiplier zero. For $c\in M$ and $0<R\le1$, Lean proves

$$
B(c,R)\text{ contains no center}\quad\Longrightarrow\quad
B(c,R/64)\subseteq M .
$$

In particular, every boundary point is a limit of centers. Here is the
argument, with $B(c,R)$ denoting an open disk.

1. [CloseReturns.lean](MandelbrotArea/CloseReturns.lean) gives
   $|P_n(c)|>1/(8\cdot 6^n)$ on $E$. A smaller or equal return would
   make $f_c^{\circ(n+1)}$ a contraction of the closed disk about zero
   of radius $1/(4\cdot 6^n)$ into itself. At any parameter other than a
   center, including attracting and escaping parameters, the weaker
   $|P_n(c)|\ge8^{-n-1}$ holds eventually.
2. On a disk free of centers, take analytic roots
   $g_n^{2^n}=P_{n+m}$ for fixed $m$. On the disk $|g_n|\le8^{2^m}$,
   and pointwise $|g_n|\ge1/2$ eventually. A finite cover and Schwarz's
   lemma give $|g_n|\ge1/4$ on the closed disk of half the radius for
   sufficiently large $n$. See [RootBounds.lean](MandelbrotArea/RootBounds.lean).
3. If $w$ in the disk of radius $R/64$ escapes, choose $m$ with
   $|P_m(w)|\ge16$. Then $|g_n(w)|\ge8$ while $|g_n(c)|\le2$.
   The reciprocal is bounded by four on the half disk. Schwarz's estimate
   makes its change from $c$ to $w$ less than $1/4$, contradicting
   the lower bound $1/2-1/8$.

**How much area is nearby?** Let $D=|a-c|>0$ and $K\ge1$. A regular
return at $a$ means $P_n(a)=0$ and there is a common $r>0$ such that
for every $w\in B(a,D)$,

$$
|P_n(w)|\le Kr,\qquad
4r\left|[f_w^{\circ n}]\big(f_w(x),f_w(y)\big)\right|\le1
\quad (|x|,|y|\le r).
$$

The brackets denote the divided difference, using the derivative on the
diagonal. [Distortion.lean](MandelbrotArea/Distortion.lean) shows that
the closed disk about $a$ of radius $D/(4K)$ is then contained in
$T_{n+1}$. Such disks at arbitrarily small distances for fixed $K$
exclude density one of $E$ at $c$.

Define $D_*$ to be the boundary points in the closure of the centers where
for **every** fixed $K\ge 1$ all sufficiently close distinct centers fail
the regular return test for every $n,r$. Lean proves

$$
|\partial M|=|D_*|,\qquad
u_n-a_n\longrightarrow 0
\ \Longleftrightarrow\
|D_*|=0\ \text{ and }\ \overline{H}=M .
$$

The second condition also concerns the interior of $M$. Center density
on the boundary alone gives neither condition. The first includes the
[boundary area problem discussed by Astorg et al.](https://www.idpoisson.fr/astorg/papiers/lebesgue.pdf#page=2).

## Singular directions of the Lambert combination

[Extension.lean](MandelbrotArea/Extension.lean) proves holomorphy on
$|z|<1$ of

$$
B(z)=\sum_{q\ge1}A_q\frac{2z^q}{1+z^q},
\qquad B(x)=2L(x)-4L(x^2)\quad(0\le x<1).
$$

For **every** $|w|=1$ define $m(w)=\sum_{q\ge1:\,w^q=-1}A_q/q$. Then

$$
\boxed{\lim_{r\uparrow1}(1-r)B(rw)=-2m(w)},\qquad
\boxed{\sum_{|w|=1}m(w)=S}.
$$

Indeed each scaled summand has modulus at most $2A_q$. Its limit
is zero unless $w^q=-1$, in which case factoring $1-r^q$ gives
$-2A_q/q$. Dominated convergence gives the first identity. For the
second, each $q$ divides its area among the $q$ distinct roots of
$w^q=-1$. [Atoms.lean](MandelbrotArea/Atoms.lean) justifies exchanging
the sums. The support is countable. This is a sum of point masses,
not an integral against arclength.

[RealCenters.lean](MandelbrotArea/RealCenters.lean) constructs a real
center of every exact period. [Positive.lean](MandelbrotArea/Positive.lean)
shows that each $H_q$ is open and $A_q>0$. Hence the nonzero radial limits
above all have the same sign. Every arc contains a root of some $w^q=-1$,
so $B$ is unbounded inside the disk near every boundary point. Even a
continuous extension to a neighborhood of a single boundary point is
impossible. The real limit at 1 is finite. This argument excludes analytic
continuation across 1 as a way to evaluate it. It leaves open the possibility
of a closed form for the individual number $S$.

## What would link the two targets?

[Approach.lean](MandelbrotArea/Approach.lean) bounds the endpoint error
for $0\le x<1$. Write $T(x)=\sum_{q\ge1}A_q\min\{1,q(1-x)\}$. Then

$$
\frac{T(x)}{3}\le S-B(x)=
\sum_{q\ge1} A_q\frac{1-x^q}{1+x^q}\le T(x).
$$

[Slope.lean](MandelbrotArea/Slope.lean) proves the dichotomy

$$
\lim_{x\uparrow1}\frac{S-B(x)}{1-x}=
\frac12\sum_{q\ge1} q A_q,
$$

where divergence on the right means a limit of $+\infty$ on the left.
Finiteness of this moment remains undecided.

Fix one measurable region $W(C)\supseteq C$ of finite area for each
connected component $C$ of $H$. These regions may overlap. Each $C$
has a single period $p(C)$. For any nonnegative function $f$ of the period,
[ComponentPeriods.lean](MandelbrotArea/ComponentPeriods.lean) proves

$$
\int_{\mathbb C}\sum_{C:\,c\in W(C)}
 f(p(C))\frac{|C|}{|W(C)|}\,d^2c
 =\sum_{q\ge1} f(q)A_q.
$$

If the right side is finite, so is the integrand almost everywhere.
Consequently, the following condition would suffice for the gap to vanish.
For almost every $c\in E$, find distinct components $C_j$, $j\ge0$,
with $c\in W(C_j)$ and a constant $K(c)>0$ such that eventually

$$
|W(C_j)|\le K(c)(j+1) f(p(C_j))|C_j|.
$$

Indeed these components would contribute at least the divergent harmonic
tail divided by $K(c)$. For $f=1$ the integral is $S$, unconditionally
finite. A finite left slope would allow $f(q)=q$. The family $W$ must
be fixed before selecting the sequences for individual parameters.
The Lean proof permits restricting the coverage premise to a
[subset of $E$ with the same area](MandelbrotArea/Towers.lean).

**Missing step.** No such coverage estimate is proved here. A possible
choice for $W(C)$ is the associated small Mandelbrot copy. Theorem F in
[Avila and Moreira](https://www.math.stonybrook.edu/~mlyubich/Archive/Real%20Dynamics/One%20Dimentional/Artur.pdf#page=3)
reduces the external measure problem to infinitely renormalizable
parameters. [Dudko's Conjecture 1.2](https://epubs.siam.org/doi/full/10.1137/25M1807101)
proposes uniform geometric control of components and their small copies.
The argument above would allow area ratios growing linearly along a chosen
sequence. Neither external statement is used as an axiom in Lean.

See the [build and audit commands](README.md#reproduce-the-proof).
