# Center coverage and the sum of scaled radial limits

**Status.** Lean proves a test for zero area using finite sets of nearby
centers. I have not verified this test for the infinitely renormalizable
parameters. Lean also gives an absolutely convergent series for the full
radial sum. Its finite closed form remains unknown here.

For $f_c(z)=z^2+c$, let $M$ be the Mandelbrot set, $H$ the parameters
with an attracting cycle, and $E=M\setminus H$. Write $|X|$ for planar
area. Each connected component $C$ of $H$ has a unique center $a_C$
where the critical point is periodic. The [uniformization proof](MandelbrotArea/Uniformization.lean)
and [bijection with centers](MandelbrotArea/CenterSeries.lean) establish
this inside Lean. The theorem names below are in `MandelbrotArea.Periods`.

## The coverage test

For $c\in M$, consider the following condition, called `Ample c` in
[AreaDisks.lean](MandelbrotArea/AreaDisks.lean). There is a constant
$K>0$ such that for every sufficiently large integer $N$, there are
$N$ distinct components $C$ satisfying

$$
\boxed{\pi |c-a_C|^2\le K N\,|C|.}
$$

The chosen collection can change completely with $N$ and $c$. This
condition requires no depth labels, nesting, or uniform roundness.
**The set of such parameters has area zero** (`ample_null`).

Here is the proof. Round $K$ up to an integer $k$. At scale $N$ use
the regions

$$
W_N(C)=C\cup\overline B\left(a_C,\sqrt{kN|C|/\pi}\right).
$$

For $N\ge1$, $|W_N(C)|\le (1+k)N|C|$. The general theorem
[`Neighborhoods.sparse`](MandelbrotArea/Multiplicity.lean) works for
any fixed sequence of measurable region families with that area bound.
Put $h_N(c)=N^{-1}\sum_C{\bf1}_{W_N(C)}(c)$. For each component,

$$
\int_M \frac{{\bf1}_{W_N(C)}(c)}{N}\,d^2c
\le \min\left(\frac{|M|}{N},(1+k)|C|\right).
$$

The first bound tends to zero. The second is summable over components
because they are pairwise disjoint and contained in $M$. Dominated
convergence gives $\int_M h_N\to0$. Fatou's lemma gives
$\liminf_N h_N=0$ almost everywhere on $M$. A parameter satisfying the
test has $h_N(c)\ge1$ eventually, proving the claim. This argument
does not pass from a vanishing mean to pointwise convergence of the
whole sequence.

### How far does this go for renormalization?

The motivation is the association between renormalization combinatorics,
little Mandelbrot copies, and superattracting centers described by
[Dudko and Lyubich, sections 2.2.4–5](https://arxiv.org/pdf/2309.02107#page=10).
Suppose $c$ belongs to little copies with distinct central components
$C_j$ and centers $a_j$. For example, a bound on the squared diameter
of each copy by $K(j+1)|C_j|/\pi$ would suffice by taking the first
$N$ components. Even if that bound fails, the test above permits
selecting any $N$ components. Uniform geometric comparisons of copies
and components appear in [Dudko, Conjecture 1.2](https://epubs.siam.org/doi/full/10.1137/25M1807101).
None of these comparisons is an axiom of the proofs here.

[`gap_from_centers`](MandelbrotArea/Synthesis.lean) separates two inputs
for a chosen set $I\subseteq\mathbb C$.

1. $|E\setminus I|=0$.
2. For almost every $c$ in the plane, membership in $I$ implies `Ample c`.

For the intended $I$ of infinitely renormalizable parameters, the first
input corresponds to [Avila and Moreira, Theorem F](https://www.math.stonybrook.edu/~mlyubich/Archive/Real%20Dynamics/One%20Dimentional/Artur.pdf#page=3).
It is external to this Lean project. The second is the missing geometric
estimate. I have not formalized the full renormalization correspondence.
The Lean definition of a [tower](MandelbrotArea/CopyTowers.lean) records
incidence, increasing periods and centers. It does not define infinite
renormalizability. Unconditionally, `residual_gap` gives

$$
u_n-a_n\longrightarrow
\big|E\setminus\{c\in M:\mathrm{Ample}(c)\}\big|.
$$

The [earlier proof](Directions.md) defines the grid quantities and
the fixed-region estimate `LinearCover`.

## Tests using only the critical orbit

Set $P_n(c)=f_c^{\circ n}(c)=f_c^{\circ(n+1)}(0)$. At a center $a$,
write $q=n+1$ for the first positive return time of zero. Define

$$
D_n(a)=(f_a^{\circ n})'(a),\qquad
J(a)=2D_n(a)P'_n(a),\qquad J_C=|J(a_C)|.
$$

The two derivatives are with respect to the dynamical variable and
the parameter respectively. [`center_estimate`](MandelbrotArea/OrbitCover.lean)
proves

$$
B(a_C,1/(4J_C))\subset C,\qquad \pi\le J_C^2 |C|.
$$

Consequently the following tests need no knowledge of the areas.

* For any sequence of distinct components, an eventual bound
  $(|c-a_j|J_{C_j})^2\le K(j+1)$ implies the coverage test for $c\in M$
  by [`covered_of_eventual`](MandelbrotArea/Synthesis.lean). In particular,
  `almost_every_growth` proves that at almost every $c\in M$, for **every**
  such sequence, the ratio $(|c-a_j|J_{C_j})^2/(j+1)$ is unbounded
  on every tail. With a fixed depth function $d(C_j)=j$ the same bound
  at all levels also gives [`depth_coverage`](MandelbrotArea/CenterDisks.lean)
  for a single family of regions.
* Given $0<r<1$ and $B>0$, suppose for every $j$ that
  $J_{C_j}\le rJ_{C_{j+1}}$ and $J_{C_j}|a_{j+1}-a_j|\le B$.
  The centers automatically converge. Summing the geometric tail gives
  $J_{C_j}|c-a_j|\le B/(1-r)$ at the limit $c$. This yields fixed
  regions with uniformly bounded area ratios. The set of **all** such
  limits has area zero by [`successive_null`](MandelbrotArea/Successive.lean).

For arbitrary fixed measurable neighborhoods $W(C)\supset C$ of finite
area, set $D=\sqrt{|W(C)|/\pi}$. The preceding area inequality gives
$|W(C)|/|C|\le (D J_C)^2$. A second test uses a return map. If $K\ge1$,
$r>0$ and $|f_w^{\circ q}(z)|\le Kr$ for $|w-a_C|<D$, $|z|<r$,
[ReturnDisk.lean](MandelbrotArea/ReturnDisk.lean) and
[CopyArea.lean](MandelbrotArea/CopyArea.lean) prove

$$
\overline B(a_C,D/(64K^2))\subset C,\qquad
|W(C)|\le4096K^4|C|.
$$

Along increasing periods through $c$, either estimate yields the
fixed-region linear cover if its ratio bound grows at most linearly.
There is also a weaker [block test](MandelbrotArea/BlockTest.lean).
Write $b_j$ for upper bounds on $|W(C_j)|/|C_j|$. If eventually
$\sum_{j=2^m}^{2^{m+1}-1} b_j\le K(m+1)4^m$, Cauchy–Schwarz gives
$\sum_{j=2^m}^{2^{m+1}-1}1/b_j\ge 1/(K(m+1))$. This contradicts
the [almost everywhere summability](MandelbrotArea/Towers.lean)
of the component fractions. See [Coverage.lean](MandelbrotArea/Coverage.lean)
and [`orbit_ae`](MandelbrotArea/OrbitCover.lean).

### A numerical check independent of Lean

Run `python3 -B doubling.py` with Python 3.10 or newer. The
[script](doubling.py) uses Newton iteration on the real critical
relations at successive powers of two and compares two decimal
precisions. The step from period $8192$ to $16384$ gave
$J_{C_{j+1}}/J_{C_j}\approx4.66920160432$ and
$J_{C_j}|a_{j+1}-a_j|\approx1.18599097082$. These are numerical
observations on a finite sequence. They supply no rigorous bound for
an infinite sequence or for other combinatorics.

## The multiplier map in Lean

The classical uniformization theorem is described in
[Levin, p. 1](https://arxiv.org/pdf/math/0702011#page=1). Here is the
argument formalized in this project. For a period $q$, use the map

$$
\Phi(c,z)=\big(f_c^{\circ q}(z)-z,\ (f_c^{\circ q})'(z)\big).
$$

1. At $(a,0)$ the determinant of the derivative is $J(a)\ne0$.
   [CenterJacobian.lean](MandelbrotArea/CenterJacobian.lean) proves
   that $a$ is an algebraic integer and $P'_n(a)=1+2u$ with $u$ an
   algebraic integer. Vanishing would make $-1/2$ integral.
   [CycleSystem.lean](MandelbrotArea/CycleSystem.lean) and
   [MultiplierGerm.lean](MandelbrotArea/MultiplierGerm.lean) give a
   local analytic inverse at $(0,0)$.
2. For nonzero multiplier $\lambda$ and cycle points $z_i$, solve
   $b_i=2z_i b_{i+1}+1/z_i$ cyclically. Put
   $Q(x)=\sum_i((x-z_i)^{-2}+b_i/(x-z_i))$. If $\sum_i b_{i+1}=0$,
   [Transfer.lean](MandelbrotArea/Transfer.lean) gives
   $Q(x)+Q(-x)=(2x)^2Q(f_c(x))$ on the escaping set.
   Attraction separates that set from the poles.
3. [Exterior.lean](MandelbrotArea/Exterior.lean) pulls a disk
   $g(\mathbb D)$ in $3<|x|<4$ back along both square roots.
   The univalent area inequality and the transfer identity give
   $\pi|g'(0)|^2 |Q(g(0))|\le K |f_c^{-k}(g(\mathbb D))|$ for every
   $k$, with $K$ independent of $k$. These preimages are disjoint
   across $k$ and contained in $|x|\le4$. Thus $Q$ vanishes on the
   annulus, contradicting its [double poles](MandelbrotArea/DoublePoles.lean).
4. A periodic variation satisfies
   $\dot\lambda/\lambda=\dot c\sum_i b_{i+1}$ by telescoping.
   [RegularCycle.lean](MandelbrotArea/RegularCycle.lean) uses the
   nonvanishing sum to prove invertibility. [MarkedZero.lean](MandelbrotArea/MarkedZero.lean)
   handles the zero multiplier by moving the marked point to zero.
5. A [compact domain](MandelbrotArea/CoverDomain.lean) uses divided
   differences to separate the exact period from smaller periods.
   The local inverses give a [covering](MandelbrotArea/MultiplierCover.lean)
   over $(0,\lambda)$ for $|\lambda|<1$. Simply connectedness gives
   [analytic lifts](MandelbrotArea/FullBranch.lean). In the parameter
   plane intersecting images agree by uniqueness of the multiplier
   and the analytic identity theorem. Connectedness then forces the
   [image of the inverse](MandelbrotArea/Uniformization.lean) to be
   the entire component. Its derivative at zero is $1/J(a)$.

## An arithmetic series for the radial sum

Let $A_q$ be the area of the attracting parameters of exact period $q$.
For $|z|<1$ let $B(z)=\sum_{q\ge1}2A_q z^q/(1+z^q)$ and write
$R(w)=\lim_{r\uparrow1}(1-r)B(rw)$ for $|w|=1$. The
[radial proof](Directions.md) gives $R(w)=-2\sum_{w^q=-1} A_q/q$.
Here the sum over directions is a sum over the countable support,
with each direction included once.

Write $g_a(t)=\sum_{k\ge0}g_{a,k}t^k$ for the parameter of multiplier
$t$ in the component centered at $a$. The area formula on the disk
gives $|C|=\pi\sum_{k\ge1} k|g_{a_C,k}|^2$.
[`raw_radial` and `energy_sum`](MandelbrotArea/Synthesis.lean) give

$$
\boxed{\sum_{|w|=1}R(w)=-2\pi\sum_a\sum_{k\ge1}k|g_{a,k}|^2},
\qquad
\sum_a\sum_{k\ge1}k|g_{a,k}|^2=1-F(1)-|E|/\pi.
$$

The normalized sum $\sum_w(-R(w)/2)$ equals $|H|$. The exterior
series $F(1)$ is defined in the [endpoint investigation](AtOne.md).
Thus `energy_gap_iff` identifies the vanishing grid gap with equality
of the two coefficient sums added together to one.

Each term can be obtained by finite field operations given the center
and first return time. [Jets.lean](MandelbrotArea/Jets.lean) and
[InverseRecurrence.lean](MandelbrotArea/InverseRecurrence.lean)
prove the following recurrence for $(g(t),p(t))$ solving
$\Phi(g(t),p(t))=(0,t)$.

1. Start with $(g_0,p_0)=(a,0)$. At order $k\ge1$ truncate both
   series below $k$, treating the unknown coefficients as zero.
2. Start $(Z,V)=(p,1)$ and repeat $(Z,V)\gets(Z^2+g,2ZV)$
   simultaneously $q$ times modulo $t^{k+1}$. Let $u,v$ be the
   degree $k$ coefficients of the result.
3. Set $p_k=({\bf1}_{k=1}-v)/(2D_n(a))$ and
   $g_k=(p_k-u)/P'_n(a)$.

In particular $g_1=1/J(a)$. Finite partial sums of the component area
increase to its positive area. Some prefix therefore captures at least
half. Consequently [`ample_iff_prefix`](MandelbrotArea/AreaDisks.lean)
allows $|C|$ in the coverage test to be replaced by a finite prefix
chosen for that component, up to doubling the constant. This gives no
uniform cutoff or finite evaluation of the total.

### What positive Fourier moments determine

For $M_n=\sum_{|w|=1}w^n R(w)$, rotation by a primitive $q$-th root
kills the contribution of period $q$ unless $q\mid n$.
[Moments.lean](MandelbrotArea/Moments.lean) and
[Factorial.lean](MandelbrotArea/Factorial.lean) prove, for $n>0$,

$$
M_n=-2\sum_{q\mid n}(-1)^{n/q}A_q,\quad
M_1=3\pi/4,\quad M_2=-5\pi/8,\quad
\operatorname{Re}M_n>\operatorname{Re}M_0,\quad M_{j!}\to M_0.
$$

In the larger class of Lambert sums, any finite set of radial directions
and finitely many positive moments leave $M_0$ undetermined.
[`finite_data`](MandelbrotArea/FiniteData.lean) doubles just one weight
$A_q$ with $q$ a sufficiently large factorial. This preserves the selected
data while changing $M_0$ by $-2A_q$, arbitrarily small and nonzero.
The modified weights have no asserted dynamical realization. This result
does not rule out a closed form specific to the Mandelbrot set.
