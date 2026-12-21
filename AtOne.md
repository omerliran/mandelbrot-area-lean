# Evaluating the single number F(1)

**The closed form is unresolved.** I proved a direct identity that separates
the first three periods, all higher periods, and the parameters with no
attracting cycle. This approach uses the value at $1$ alone. It does not
require a formula or a differential equation for $F(x)$.

## Two consecutive degrees control the exceptional area

Let $E$ be the subset of $M$ without any attracting cycle.
Use $P_n(c)=f_c^{\circ n}(c)$ and the exterior coefficients $u_{n,j}$
from the [mixed moment formula](#mixed-moments-of-the-critical-orbit).
A slot $x$ specifies either an exterior order $j$ or a pair $(U,j)$
of an attracting component and an order. For the inverse multiplier
chart $g_U$, put
$$
 v_n(x)=
 \begin{cases}
 u_{n,j} & \text{exterior},\\
 [z^j]P_n(g_U(z)) & \text{component }U.
 \end{cases}
$$

For $m\le n$, one [absolutely summable family](MandelbrotArea/FaberChartKernel.lean)
now covers the exterior and every attracting component.
$$
 \pi\sum_x j(x)\overline{v_n(x)}v_m(x)
 =\pi 2^m \mathbf 1_{m=n}-\int_E\overline{P_n'}P_m'\,dA.
$$
The proof uses [change of variables](MandelbrotArea/FaberChartTransfer.lean)
and [absolute convergence over all pairs](MandelbrotArea/FaberChartDouble.lean).
In particular, finite selections may have different cutoffs in different charts.

For a finite set $J$ of slots, define
$G_n(J)=2^n-\sum_{x\in J}j(x)|v_n(x)|^2$.
Lean verifies for **every** $n,J,K$ that
$$
 \boxed{\quad |E|/\pi\le17\bigl(G_n(J)+G_{n+1}(K)\bigr).\quad}
$$
The constant is independent of the degree. Indeed
$P_{n+1}'=2P_nP_n'+1$ gives
$1\le4|P_n'|+|P_{n+1}'|$ on $M$.
[Squaring and integrating](MandelbrotArea/FaberChartDefect.lean)
bounds $|E|$ by the two diagonal remainders.
A [second choice of weights](MandelbrotArea/FaberChartGap.lean)
gives $20G_n(J)+5G_{n+1}(K)$.

Each $G_n(J)$ is [real algebraic](MandelbrotArea/FaberChartAlgebraic.lean).
The [input formulas](MandelbrotArea/FaberChartCompute.lean)
use the rational cascade table, the center and period of each selected
component, and the coefficient recurrence $P_{n+1}=P_n^2+c$.
The following [finite tests](MandelbrotArea/FaberChartCertificate.lean)
are equivalent to $|E|=0$.
For arbitrarily large $n$ there is a finite $J$ with
$$
 G_n(J)+G_{n+1}(J)<1/(n+1).
$$
Under nullity, one finite $J$ achieves any positive tolerance
simultaneously on any prescribed finite set of degrees.
An unconditional construction of the required sets remains open.

## Area from consecutive high degrees

Use the [critical iterates and remainder coefficients](#mixed-moments-of-the-critical-orbit)
below. For $d=2^n$, all $u_{n,j}$ with $j<d-1$ vanish. The next
$2d-1$ entries are known exactly.

$$
u_{n,d-1+s}=-\tfrac12 a_{0,s}\qquad(0\le s<2d-1).
$$

This [initial block](MandelbrotArea/FaberBlockFirst.lean) follows by
using the cascade twice. First the missing coefficients through degree
$d-1$ rule out every interior term of the square up to degree $2d-1$.
The resulting [longer gap](MandelbrotArea/FaberBlockVanish.lean)
allows the same argument up to degree $4d-3$.

Let $B_n=4\pi\sum_{d-1\le j<3d-2}j|u_{n,j}|^2$ and
$T=\pi(1+\sum_{j\ge0}|b_j|^2)$. Lean proves
$$
 B_n=2^nT-|M|+o(1),\qquad
 |M|=\lim_{n\to\infty}(B_{n+1}-2B_n).
$$
The [first limit](MandelbrotArea/FaberBlockIntercept.lean) bounds the error
from replacing a finite sum by $T$. The [second](MandelbrotArea/FaberBlockLimit.lean)
eliminates $T$. Specifically, put
$C_n=\pi\sum_{0\le j<2d-2}j|b_j|^2$ and $e_n=\pi-|M|-C_n$.
For $n\ge1$,
$$
 e_n\le B_{n+1}-2B_n-|M|\le e_n+3(C_{n+1}-C_n)\le4e_n.
$$
The [cusp bound](MandelbrotArea/FaberBlockCusp.lean) makes the
error at least $\pi/(2\cdot10^8(2n+3)^6)$ for all sufficiently large $n$.
The cancellation recovers an exact limit but leaves the slow tail.

There is also a [complementary identity](MandelbrotArea/FaberBlockResidual.lean).
Define
$$
 J_n=\int_M |P_n'|^2\,dA+\pi\sum_{j\ge3d-2}j|u_{n,j}|^2.
$$
Then $4J_n=4\pi d-B_n$ and $4(2J_n-J_{n+1})\to |M|$.
This version uses the higher coefficients and a moment of the full
parameter set. Neither limit gives a finite evaluation yet.

## Mixed moments of the critical orbit

Write $P_n(c)=f_c^{\circ n}(c)$, $D_n=2^n$, and use the exterior
chart $\Psi(z)=\operatorname{pray}(2,z)/z$ on the punctured unit disk.
For the cascade coefficients $a_{n,k}$ in the
[triangular recurrence](MandelbrotArea/Recurrence.lean), put
$u_{n,j}=a_{n,D_n+j}$. Lean proves the following formula for every $m\le n$.

$$
\int_M \overline{P_n'(c)}P_m'(c)\,dA(c)
+\pi\sum_{j\ge1} j\,\overline{u_{n,j}}u_{m,j}
=\pi D_m\,\mathbf{1}_{m=n}.
$$

The [main file](MandelbrotArea/FaberOrbit.lean) gives the convergent
mixed series, its real diagonal, and the special case $m=n=0$.
The last case recovers $|M|=\pi(1-F(1))$. The other rows relate
different degrees to the same area measure. Evaluating the first
entry in closed form remains open.

**Proof.** The [cascade expansion](MandelbrotArea/FaberDyadic.lean)
shows that $P_n(\Psi(z))=z^{-D_n}+u_n(z)$ where $u_n$ is analytic
through zero with coefficients $u_{n,j}$. For two entire functions
$P,Q$ with single principal parts of orders $d\ge m>0$, use the
one-form $\overline P\,Q'\,dc$. Its
[antiholomorphic derivative](MandelbrotArea/FaberPotential.lean)
gives the area pairing. A smooth cutoff equals one near $M$ and
vanishes at infinity. The integral of its derivative over the whole
plane is zero. [Transport the exterior part](MandelbrotArea/FaberTransport.lean)
to the disk, retaining the full integral over $M$, including its
boundary.

On each circle $1/2\le r<1$, the cutoff is one after pullback.
The [disk Green formula](MandelbrotArea/FaberGreen.lean) and
[boundary calculation](MandelbrotArea/FaberCompare.lean) cancel
the mixed terms involving a pole and a regular part. The two poles
contribute only at equal orders. The [diagonal bound](MandelbrotArea/FaberFinite.lean)
first gives finite energy. [Polarization](MandelbrotArea/FaberParseval.lean)
then gives the full series with both orders free. No assertion about
the area of the boundary or coverage by attracting components enters
this argument.

## What Lean proves

Use planar Lebesgue area $|S|$. Let $f_c(z)=z^2+c$ and let $M$ consist of
the parameters for which the orbit of zero stays bounded. The
[exterior area theorem](MandelbrotArea/Obstruction.lean) gives
$|M|=\pi(1-F(1))$ with $F(1)=\sum_{n\ge 1} n b_n^2$.

Define $T_q$ for $q\ge 1$ by a polynomial test. A parameter $c$ belongs to
$T_q$ if there exists $z\in\mathbb C$ satisfying

$$
f_c^{\circ q}(z)=z,\qquad
\left|(f_c^{\circ q})'(z)\right|<1 .
$$

Let $H_q=T_q\setminus\bigcup_{j<q}T_j$ and
$E=M\setminus\bigcup_{q\ge 1}T_q$. In Lean the index starts at zero
with $T_0=H_0=\varnothing$. Each $H_q$ counts a parameter once, at its
first successful period.

The [main endpoint theorem](MandelbrotArea/AllPeriods.lean) is

$$
\boxed{
F(1)=\frac{9}{16}
-\frac{1}{\pi}\left(I_3+\sum_{q=4}^{\infty}|H_q|+|E|\right)
}
$$

where the contribution from all period-three components is

$$
I_3=\int_{\{a\in\mathbb C\,:\,|8(a^3+2a^2+3a+1)|<1\}}
       |2a+1|^2\,dA(a).
$$

The integral has no orbit test. All terms in the parentheses are
nonnegative and the series is proved convergent. The first two periods
contribute $3\pi/8+\pi/16=7\pi/16$, explaining the constant $9/16$.

The same development proves

$$
F(1)=1-\frac{1}{\pi}\sum_{q\ge 1}|H_q|
\quad\Longleftrightarrow\quad |E|=0.
$$

The [original study](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e)
estimates contributions of selected attracting components. Even if the
internal contributions were summed exactly, using them alone to evaluate
the entire area would require the zero-measure statement above. The set
$E$ is defined by the absence of an attracting cycle. Identifying it
with the boundary would require further justification.

## A target for a proposed constant

For $n\ge0$ define a set $U_n$ by the finite conditions

$$
|f_c^{\circ j}(c)|\le 2 \quad\text{and}\quad c\notin T_j
\qquad(0\le j\le n).
$$

The sets decrease to $E$. Each is measurable and contained in the
closed disk of radius two. By continuity of measure from above,
$|U_n|\to |E|$. The [candidate criterion](MandelbrotArea/Remainder.lean)
then gives, for every real $K$,

$$
F(1)=K\quad\Longleftrightarrow\quad
|U_n|\longrightarrow
\pi(9/16-K)-I_3-\sum_{q=4}^{\infty}|H_q|.
$$

The right side uses polynomial tests and area alone. It is an equivalent
limit problem. There is no certified rate of convergence or finite decision
procedure here. I could not evaluate the combined terms in closed form.

## Proof map

| Source | What is checked |
| --- | --- |
| [Attracting.lean](MandelbrotArea/Attracting.lean) | Any disk about an attracting periodic point meets the forward critical orbit. Otherwise inverse branches exist on the disk by successive analytic square roots. Schwarz's lemma bounds their derivatives uniformly, contradicting attraction. It follows that the parameter belongs to $M$. |
| [Cycles.lean](MandelbrotArea/Cycles.lean) | A neighborhood of the cycle eventually contains the critical orbit permanently. Two attracting periodic points at one parameter must be on the same orbit. |
| [Interior.lean](MandelbrotArea/Interior.lean) | The map $u\mapsto u/2-u^2/4$ is injective on the open unit disk. Its image and the open disk of radius $1/4$ about $-1$ are disjoint. [Ray's disk area theorem](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/Ray/Koebe/DiskArea.lean) gives the cardioid area from its two nonzero coefficients. |
| [Three.lean](MandelbrotArea/Three.lean) | Both directions of the period-three parametrization, injectivity, and the area change of variables. |
| [AllPeriods.lean](MandelbrotArea/AllPeriods.lean) | Measurability of polynomial tests via projections of countable unions of compact sets, disjointness, identification of $H_1,H_2,H_3$, convergence and the endpoint identity. |
| [Remainder.lean](MandelbrotArea/Remainder.lean) | Decreasing finite tests, the intersection, the limit, and both equivalences. |

For period three, the trace $a=z+f_c(z)+f_c^{\circ 2}(z)$ determines
$c=-a^2-a-2$ and the multiplier $8((a+1)c+1)$. The algebra uses the
classical cycle equations in [Wolf Jung, Section 2](https://www.mndynamics.com/papers/expl.pdf#page=2).
The converse starts with a root of
$z^3-az^2+(c-a-1)z-((a+1)c+1)=0$. Substitution produces an orbit of
period dividing three. A fixed point in this construction would force
multiplier one, which the strict inequality excludes. Uniqueness of the
attracting orbit makes the trace unique. The change of variables therefore
counts the area once, with Jacobian $|2a+1|^2$.

## Numerical work outside Lean

Run with Python 3.10 or newer. Only the standard library is required.

```sh
python3 -B third_moment.py
python3 -B recognition.py
python3 -B endpoint_search.py
```

[third_moment.py](third_moment.py) found $I_3/\pi\approx
0.01799801067877856$ in two ways. First it expands all three branches of
$P(a)=-\lambda/8$, where $P(a)=a^3+2a^2+3a+1$. The two critical values of
$-8P$ have modulus $8\sqrt{621}/27>1$. The three branches at zero can
therefore be continued over the closed unit disk. The Taylor coefficients
are calculated in the cubic field of a root of $P$. For positive degree
the three parameter coefficients $x,y,\overline{y}$ add to zero, since
the three parameters sum to $-2$. Thus their squared norms sum to
$3x^2-\operatorname{Tr}(x^2)$ for the real branch $x$. This is used in
the disk area series at orders 24 and 48. The second computation uses
Green's formula on the three boundary curves at 128 and 512 points.
These values are numerical cross-checks. No error certification is claimed.

[recognition.py](recognition.py) tested small polynomial relations for
$I_3/\pi$, including relations in the associated cubic field.
[endpoint_search.py](endpoint_search.py) used the
[October 2025 statistical estimate](https://hsing.org/mandelbrot-area/)
of $1.5065918902\pm0.0000000054$ to test three targets,
$F(1)$, $9/16-F(1)$ and $9/16-F(1)-I_3/\pi$.
For each, the script tried $(a+bu+dv)/q$ with a pair of constants
from its list, $|a|\le32$, $|b|,|d|\le8$ and $1\le q\le64$. None fit
the specified numerical window. A separate test of small powers against
rationals produced two numerical matches. Their errors on the area scale
were about $3.8$ and $4.9$ billionths. The input uncertainty is about
$5.4$ billionths, and testing many possibilities creates coincidences.
Neither match has an analytic justification. The searches establish no
identity or rigorous exclusion for $F(1)$.
