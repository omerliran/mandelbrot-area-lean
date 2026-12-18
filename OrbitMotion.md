# Transport of critical orbits and primitive renormalizations

All results below are in `MandelbrotArea.Periods.Perturbation`.
Write $P_i(x)=f_x^i(0)$ **starting at index zero**. In the Lean files
`critical n x` denotes $P_{n+1}(x)$. A [model](Motion.md) with parent
period $p$ sends $x\in\overline H$ to $y$, where $H$ is the attracting
locus. Set $D=(f_y^{p-1})'(y)$. The following results hold even for
$x\in\overline H\setminus H$.

## Dynamics on the orbit closure

[Model.orbitCopy](MandelbrotArea/PerturbSampled.lean) is a homeomorphism
$$
 \overline{\{P_i(x):i\ge0\}}\longrightarrow
 \overline{\{P_{pi}(y):i\ge0\}}.
$$
It takes zero to zero and [conjugates](MandelbrotArea/PerturbConjugate.lean)
$f_x$ to $f_y^p$ there. All earlier positive iterates of zero up to time
$p-1$ miss this target. The orbit traces $Z_i(u)$ are
[analytic](MandelbrotArea/PerturbPost.lean) on $|u|<1$, with
$Z_i(0)=P_i(x)$ and $Z_i(e)=D P_{pi}(y)$ at the endpoint $e$.
A [two-sided distance estimate](MandelbrotArea/PerturbCollision.lean)
is obtained first for nonzero attracting multipliers, then by closure.
Thus any two traces either agree identically or never meet.
For $|u|,|v|\le r<1$ and $K\ge1$,
[Atlas.relative](MandelbrotArea/PerturbRelative.lean) gives
$$
 |Z_i(u)-Z_j(u)|\le K|Z_k(u)-Z_j(u)|
 \quad\Longrightarrow\quad
 |Z_i(v)-Z_j(v)|\le C(r,K)|Z_k(v)-Z_j(v)|.
$$
The constant works for arbitrarily late iterates. For distinct points
one applies the two omitted values estimate to a ratio of differences.

## A class defined by critical orbit data

Put $q=n+1>1$, $\rho=|P_q(x)|>0$ and $d=|(f_x^n)'(x)|$.
[Deep](MandelbrotArea/PerturbDeep.lean) requires $K\ge1$ and
$$
 |P_i(x)|>R\rho\quad(0<i<q),\qquad
 |P_{qj}(x)|\le K\rho\quad(j\ge0),\qquad \rho d\le K.
$$
`ArbitrarilyDeep x` means that **one** $K$ works for arbitrarily late
returns for every $R\ge1$. [Model.deep](MandelbrotArea/PerturbDeepCopy.lean)
shows that $y$ has the same property. A period $q$ becomes $pq$.
The new $K$ depends only on $K$ and $|e|$. One can prescribe the new
separation factor by increasing the original $R$.

Here is how the derivative is controlled. The deformed return is
$z\mapsto G_u(z^2)$, where $G_u(0)=Z_q(u)$. The product
$$
 b(u)=|Z_q(u)|\,|G'_u(0)|
$$
is continuous. At the endpoints it equals $\rho d$ and
$|P_{pq}(y)|\,|(f_y^{pq-1})'(y)|$. See the
[analytic coefficient](MandelbrotArea/PerturbStrength.lean) and
[physical derivative](MandelbrotArea/PerturbPhysical.lean).
On $|u|\le |e|$ let $K'$ bound both $K$ and the ratios of the multiples.
Make all earlier visits larger than $64K'|Z_q(u)|$. Then $G_u$ has an
[inverse branch](MandelbrotArea/PerturbFold.lean) on the disk of radius
$32K'|Z_q(u)|$ centered at $Z_q(u)$, taking the center to zero.
If $b(u)\le6K'$, Koebe's quarter theorem puts $Z_q(u)^2$ in its image.
The inverse therefore takes $Z_{2q}(u)$ to $Z_q(u)^2$.
[Distortion](MandelbrotArea/PerturbPressure.lean) gives $b(u)\le4K'$.
Continuity and the [excluded interval](MandelbrotArea/PerturbBarrier.lean)
give this bound at the endpoint. Earlier visits whose indices are not
multiples of $p$ are controlled by the model's avoidance estimate.

## Building an actual primitive tower

[ArbitrarilyDeep.primitive](MandelbrotArea/PerturbTower.lean) constructs
a tower satisfying the [quadratic-like definition](MandelbrotArea/QuadraticLike.lean).
No attracting components or prior tower are required as inputs to this implication.

* [Recurrence along multiples](MandelbrotArea/PerturbRecurs.lean) follows
  because every single progression of multiples meets all deeper progressions.
  This proves [the floor](MandelbrotArea/PerturbFloor.lean) $64\rho d\ge1$
  when $R\ge2$. Otherwise the return traps the disk of radius $2\rho$
  in the disk of radius $\rho/2$ centered at $P_q$.
* Choose $W>K$, $W\ge1024$ and $R\ge256W^2K+2$. The
  [round restriction](MandelbrotArea/PerturbDomain.lean)
  has source $B(0,W\rho)$ and its target contains the closed disk of
  radius $W^2\rho/512$. Every critical multiple remains in the source.
  [Early translates](MandelbrotArea/PerturbEarly.lean) miss the closed
  source. The argument uses injectivity of $z\mapsto f_x^n(x+z)$ on
  a disk of radius $64(W\rho)^2$.
* [Primitive separation and divisibility](MandelbrotArea/PerturbPrimitive.lean)
  follow. If two translates meet, iterating to the next multiple gives
  a forbidden earlier return. A later qualifying period is a multiple
  of the earlier one. [Nesting](MandelbrotArea/Nesting.lean) applies.

[Model.deep_coverage](MandelbrotArea/PerturbTower.lean) proves both
primitive infinite renormalizability and the [coverage inequality](Towers.md)
at $y$ if $x$ satisfies `ArbitrarilyDeep` and the [score growth bound](Motion.md).
The derivation of the tower does not supply that score bound. For example,
the return separation required here is a dynamical plane condition, whereas
the score compares two different parameters.

## A geometric test for the deep returns

[large_iff](MandelbrotArea/PerturbCriterion.lean) proves the following
equivalence. A parameter satisfies `ArbitrarilyDeep` if and only if it
has quadratic-like restrictions $f_x^q:U\to V$ with $0$ in their filled
sets, arbitrarily late and with arbitrarily large
$$
\frac{\operatorname{rad}(V,P_q)}{|P_q|}.
$$
The radius here is conformal. Lean asks for the uniformizing charts
$\phi,\psi$ of $U,V$ with $\phi(0)=0$ and
$f_x^q(\phi(w))=\psi(w^2)$. Thus $\eta=|\psi'(0)|$ is the numerator.
The condition quantifies over *every* threshold and requires arbitrarily
late restrictions at each such threshold. The round restrictions above
give one direction with explicit charts.

In the converse, put $\rho=|P_q|$ and $d=|(f_x^{q-1})'(x)|$.
When $\eta\ge4096\rho$, [the chart estimates](MandelbrotArea/PerturbWide.lean)
and [the trapping argument](MandelbrotArea/PerturbWideFloor.lean) give
$$
1/64\le \rho d\le33,\qquad
\eta\le 10^{122}d|P_i|^2\quad(0<i<q).
$$
The latter follows by locating an omitted point of the univalent
tail chart near $x$ and applying Koebe's quarter theorem. For
$\eta\ge10^7\rho$, [the entire filled set](MandelbrotArea/PerturbWideFilled.lean)
lies in the closed disk of radius $4608\rho$. First the furthest
source coordinate has squared modulus at most $2/3$, since a point
closer to the rim would force a derivative bound contradicting the floor.
Growth estimates in the central disk then control the physical radius.
Taking $\eta\ge10^{125}R^2\rho$ supplies `Deep x (q-1) 4608 R`.
The constants serve only to prove the equivalence.

`Model.large` transports this conformal-radius condition along the same
motion as the critical orbit. The equivalence does not prove unbounded
conformal-radius ratios for general infinitely renormalizable parameters.
