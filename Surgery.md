# From dynamical cuts to integrated distortion

This ledger tracks the dynamical part of the coverage problem. The Lean
namespace is `MandelbrotArea.Periods.Surgery`. The symbols $R$ and $r$
are the dynamical pullback scale and the fixed source radius in the
[parameter chart criterion](MandelbrotArea/DistortionData.lean), respectively.

## Unconditional dynamical estimates

Write $f_c(z)=z^2+c$, $D_j=(f_c^j)'(c)$. For an infinitely renormalizable
parameter in the sense of [InfiniteReturns](HighPeriods.md), take an
arbitrarily small first wide pullback at scale $R$, with the absolute
width coefficient $\tau$ from [the packing proof](Packing.md). Use
$C$ from `Carve.budget` and take any threshold
$L\ge 1048576(C+1048576)$.

* [`construct` and `available`](MandelbrotArea/SurgeryRuns.lean) produce the
  full [record](MandelbrotArea/SurgeryCuts.lean) of the cuts up to the first
  encounter with $\tau R|D_i|<L$. The terminal derivative satisfies
  $|D_{i+1}|<2048L/\tau$. All retained times and the terminal time can be
  taken past any prescribed index.
* At each cut $j$ the maps $h_j,g_j$ are univalent on the unit disk,
  $f_c^j g_j=h_j$, $h_j(0)=0$, $g_j(v_j)=c$. Put
  $a_j=1-|v_j|$, $P_j=\tau R|D_j|$.
  [`History.cost`](MandelbrotArea/SurgeryBudget.lean) proves
  $$
    \sum_j P_j a_j^2 \le 512(C+1048576).
  $$
  Indeed $P_j a_j^2=1024 W_j T_j$, with
  $W_j=\tau R^2 a_j/(32|g_j'(v_j)|)$ and
  $T_j=a_j |h_j'(v_j)|/(32R)$. Ordered omission gives
  $\sum W_j^2\le C$. Telescoping the areas discarded at successive cuts
  gives $\sum T_j^2\le 1048576$. The estimate follows by
  $2W_jT_j\le W_j^2+T_j^2$.
* `History.disjoint` proves the removed disks of radii $RT_j$ centered
  at $f_c^j(c)$ are pairwise disjoint in the **dynamical target plane**.
  For the last target chart $h$, `History.retain` gives
  $$
  L(1024 R-|h'(0)|)\le 1048576 R(C+1048576).
  $$

## Implicit transfer to the parameter plane

Suppose $s(x)$ is a continuous selection satisfying $F(s(x),x)=0$
locally. Assume $F$ has a real differential at $(s(x),x)$ and the
parameter slice $t\mapsto F(t,x)$ has complex derivative $b\ne0$
there. Then [`Mark.derivative`](MandelbrotArea/SurgeryImplicit.lean)
proves differentiability of $s$ and
$$
D s(x)=-b^{-1} D_x F(s(x),x).
$$
The proof estimates the remainder along the graph and absorbs half
the transverse term to bound $|s(y)-s(x)|/|y-x|$ locally. No lower
bound uniform in $x$ is required for $|b|$.

[`Mark.distortion`](MandelbrotArea/SurgeryImplicit.lean) proves that for
every $K$, $\|Ds(x)\|^2\le K|\det Ds(x)|$ holds exactly when it holds
for $D_x F(s(x),x)$. This follows by [complex rescaling](MandelbrotArea/SurgeryDilate.lean).
The same file proves that the distortion factors of real differentiable
maps multiply as upper bounds under composition.

## Passing to the source annulus

Let $s$ be a global parameter homeomorphism carrying zero to the center
of an attracting component $V$, the disk of fixed radius $r$ into $V$
and some point of modulus at most two to $c$. Assume polar absolute
continuity on the annulus $A=\{r/2<|x|<4\}$. Almost everywhere, allow
a separate implicit equation as above. Suppose the distortion in the
second variable is bounded by $B+\sum_j P_j W_j(x)$ with nonnegative
integrable $W_j$ satisfying $\int_A W_j\le D a_j^2$.
[`History.integrate`](MandelbrotArea/SurgeryEstimate.lean) and
[`Run.chart`](MandelbrotArea/SurgeryTransfer.lean) give
$$
  \int_A K_s \le 16\pi B + 512D(C+1048576).
$$
This is the [integrated distortion hypothesis](MandelbrotArea/DistortionData.lean)
for $V$. Overlap among the $W_j$ is allowed. `Available.charts` constructs
infinitely many distinct such components if these deformations exist
at sufficiently small runs with periods at least the terminal index.

### Accounting for compositions and multiplicity

Let $y=g(x)$ be the actual current position of the moving mark,
including all preceding changes of coordinates. Within a sheet $E$
suppose $g$ is injective and differentiable with
$|v|\le b\,|Dg(x)v|$ for every vector $v$. Suppose the last local
modification has equation $F(s(x),g(x))=0$ with the same transverse
condition as above, and the distortion of $D_yF$ is at most $P_j$.
[`Along.charge` and `Last.bound`](MandelbrotArea/SurgeryLast.lean)
give the charge density $P_j b^2|\det Dg|$ on this sheet.

The key two-dimensional inequality is
$\|Dg\|\le b|\det Dg|$. In [`Lower.distortion`](MandelbrotArea/SurgeryAreaFactor.lean)
take $w$ with $Dg(w)=iDg(v)$ and compare the oriented areas of
$(v,w)$ and their images. [`Patch.area`](MandelbrotArea/SurgeryPatch.lean)
then bounds the integrated charge by $P_j b^2 |g(E)|$. Every sheet
is counted, even when images overlap. A point covered by several sheets
needs the implicit equation on only one of them, so one can charge
the **last** nonconformal change, regardless of the number of earlier
layers. The inverse derivative bound refers to the entire prefix.

[`Modified.chart`](MandelbrotArea/SurgeryComposition.lean) proves the
displayed integral bound if $\sum_E b_E^2 |g_E(E)|\le D a_j^2$ at
each cut. For example, if there are at most $m$ sheets, each landing
in a disk of radius $t_E$ with $b_E t_E\le d a_j$, `Sheets.uniform`
gives $D=m d^2\pi$. `Sheets.disks` also allows unbounded multiplicity
when the corresponding sum of squared scaled radii is bounded.

## Actual pulled back source regions

The following estimates do not assume a parameter selection. For the
terminal time $i$, terminal target $h$ and source $g$, define
$$
  \psi_j(z)=h_j^{-1}(h(z/4)),\qquad
  Y_j(z)= f_c^{i-j}(g(z/4)),\qquad |z|<4.
$$
[`Run.projection`](MandelbrotArea/SurgeryProjection.lean) proves that
$\psi_j$ is holomorphic into the unit disk and fixes zero. By continuing
the branches from a shared mark, [`Run.orbit_project`](MandelbrotArea/SurgeryOrbit.lean)
gives $Y_j=g_j\circ\psi_j$ on the entire disk.

### Area estimate for a holomorphic projection

For **any** holomorphic $\psi:B_4\to\mathbb D$ with $\psi(0)=0$,
$|v|<1$, $a=1-|v|$ and $s\ge0$,
[`Projection.area`](MandelbrotArea/SurgeryWindowArea.lean) gives
$$
 \left|\{z\in B_4:|\psi(z)-v|<s a\}\right|
 \le 32\pi(1+s)(2+s)^2 a^2.
$$
The Schwarz lemma puts this region in the outer shell of thickness at
most $4(1+s)a$. Inside the region the positive harmonic function
$\operatorname{Re}(1-\bar v\psi(z))^{-1}$ is at least
$1/[(2+s)^2a]$. Its [mean](MandelbrotArea/SurgeryMean.lean) on the
shell equals its value $1$ at zero. This argument uses no lower
bound on $|\psi'|$ and no bound on the number of sheets.

### Orbit encounters

Put $\rho_j=a_j |g_j'(v_j)|/32$ and $t_j=R T_j=|D_j|\rho_j$.
[`Run.offset` and `Run.area`](MandelbrotArea/SurgeryFootprint.lean)
show that on $B_4$,
$$
  |Y_j-c|=|Y_{j+1}|^2\ge\rho_j,\qquad
  |h(z/4)-f_c^j(c)|\ge t_j.
$$
The union $E_j$ of the regions where either distance is less than
eight times its lower bound has area at most $576\pi a_j^2$.
By the quarter theorem in the disk $B(v_j,a_j)$, either encounter
implies $|\psi_j-v_j|<a_j$. The projection estimate applies with
$s=1$, controlling the entire prefix of changes of coordinates.

On the two sides of the unit circle use $m(x)=4x$ for $|x|<1$ and
$m(x)=\overline{4/x}$ for $|x|>1$. The two formulas agree on the
circle. Each $E_j$ lies in $15/4\le |z|<4$ by the margin bound and
the Schwarz lemma. The absolute Jacobians of $m$ are $16$ and at
least $8$ on the respective pullbacks. Thus
[`Run.patch_area`](MandelbrotArea/SurgeryReflected.lean) gives
$|m^{-1}(E_j)|\le 108\pi a_j^2$. Omitting the circle has no area cost.

For $A,B\ge0$, [`allowances`](MandelbrotArea/SurgeryAllowance.lean)
proves unconditionally, on arbitrarily small runs past each prescribed
index, that
$$
  \int_{\{r/2<|x|<4\}}
  \left(B+A\sum_j P_j\mathbf 1_{m^{-1}(E_j)}(x)\right)\,d^2 x
  \le 16\pi B+108\pi A\cdot 512(C+1048576).
$$
The function on the left is an explicit upper allowance for distortion.
To use it one still needs a parameter homeomorphism whose distortion
respects the allowance.

[`Run.chart_of_active`](MandelbrotArea/SurgeryActivation.lean) is a
local sufficient condition. Away from a charged encounter, an implicit
equation of slice distortion at most $B$ suffices. At an encounter,
an equation of the form $F(s(x),q(m(x)))=0$ can instead have slice
distortion as high as $B+A P_j$. Here $q$ may be any one of $Y_j$,
$h(\cdot/4)$ or $\psi_j$ for that encounter. The equation and plane
may vary pointwise. The same transverse derivative, polar absolute
continuity and placement hypotheses apply.

## Fractional reserve

The area weights satisfy a stronger summability law.
[`fractional`](MandelbrotArea/SurgeryFractional.lean) supplies universal
$2/3<\sigma<1$ and $M>0$ such that
$$
  \sum_j (P_j a_j^2)^\sigma \le M.
$$
If $\sum W_j^\alpha\le D$ is the [sheet packing bound](MandelbrotArea/SheetPacking.lean)
with $1<\alpha<2$, take $\sigma=2\alpha/(2+\alpha)$. The weighted
arithmetic geometric mean inequality for $W_j^\alpha,T_j^2$ then gives
$M=1024^\sigma(D+1048576)$.

## Remaining work

The construction is in the dynamical plane. To apply it one must produce
parameter selections on the fixed annulus, put the inner disk into an
actual attracting component and match its center and the prescribed
parameter. The source area estimates apply to the indicated orbit
encounters. It remains to show that the high distortion of the
parameter selection is confined to these encounters with the stated
pointwise cost, or give another bound for its integral.
