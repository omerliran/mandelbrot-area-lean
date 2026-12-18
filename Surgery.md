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

## An alternative using whole dynamical derivative tails

This section works directly on the **parameter plane**. It gives actual
parameter charts under a contour test and a restriction on any failure
of coverage. Put $P_i(t)=f_t^i(t)$ and
$$
 T_{n,j}(t)=\prod_{\ell=j}^{n-1}2P_\ell(t),\qquad
 \Omega_n(B)=\bigcap_{j=0}^n\{t:|T_{n,j}(t)|\le B\}.
$$
These tails are polynomials, with $D_n=D_j T_{n,j}$ even at zeros.
[`frequent_tailRegion`](MandelbrotArea/SurgeryTails.lean) uses
[derivative records](Isolation.md) to prove that there is a universal
$B\ge1$ such that every infinitely renormalizable $c$ belongs to
$\Omega_n(B)$ at unboundedly many times $n$.

### Arbitrary periods and arbitrary disk shapes

For a center $a$ of exact period $p\le n$ and multiplier derivative
of modulus $J$, let $k=\lfloor n/p\rfloor$ and $j=n\bmod p$. Then
[`tail_factor`](MandelbrotArea/SurgeryTails.lean) proves
$$
 T_{n,j}(t)=(t-a)^k G(t),\qquad |G(a)|=J^k
$$
with $G$ entire. Removing the initial incomplete circuit cancels the
remaining derivative $D_j(a)$ in [the cycle identity](MandelbrotArea/CubicCycles.lean).
There is no divisibility requirement.

Let $F$ be analytic on a neighborhood of the closed unit disk with
$F(0)=a$. Then [`mean_bound`](MandelbrotArea/SurgeryTailMean.lean) gives
$$
 (|F'(0)|J)^k \le
 \frac{1}{2\pi}\int_{-\pi}^{\pi}
      |T_{n,j}(F(e^{i\theta}))|\,d\theta .
$$
Apply the mean value theorem to $[(F(z)-a)/z]^kG(F(z))$ with its
removable value at zero. This conclusion requires no univalence.

Now assume $c$ has no attracting cycle, $F$ is univalent in the open disk,
$F(w)=c$ with $|w|<s<1$ and the circle mean is at most $B^k$, $B\ge1$.
By [`Access.score`](MandelbrotArea/SurgeryAccess.lean),
$$
 |c-a|J\le B/(1-s)^2 .
$$
The growth theorem for $F$ supplies the comparison with $|F'(0)|$.
[`Access.chart`](MandelbrotArea/SurgeryAccess.lean) gives the
[actual affine parameter chart](MandelbrotArea/SurgeryAffine.lean)
$x\mapsto a+(c-a)x$, of inner radius $(1-s)^2/(4B)$ and total distortion
integral at most $16\pi$. Koebe's quarter theorem for the inverse
multiplier puts the inner disk inside the attracting component.

At unbounded times the test necessarily supplies infinitely many distinct
components. For a fixed center, the image of the disk $|z|<s$ must cross
the frontier of $M$, since it connects $a$ to $c$. By
[`chart_thick`](MandelbrotArea/SurgeryTailRim.lean), the image of
$|z|<(1+s)/2$ contains a disk of radius $(1-s)^4 |c-a|/64$
centered at this crossing. Cauchy's formula controls the relevant tail
there by $2B^k/(1-s)$. Yet [`frontier_escape`](MandelbrotArea/SurgeryTailEscape.lean)
makes every tail with $j<p$ exceed any fixed exponential bound somewhere
on every such disk, by a finite cover of the compact frontier with nearby
escaping points. See [`no_fixed`](MandelbrotArea/SurgeryAccess.lean),
[`access_charts` and `access_coverage`](MandelbrotArea/SurgeryAccessDisk.lean).

### A restriction on failure of coverage

[`zero_free`](MandelbrotArea/SurgeryRegion.lean) gives the following
necessary condition if $c$ is nonattracting and fails coverage. Fix
$B\ge1$ and $s<1$. For every sufficiently large $n$ and **every**
univalent disk $F:\mathbb D\to\Omega_n(B)$ with $F(0)=c$,
$$
  D_n(F(z))\ne0 \quad (|z|<s).
$$
Consequently every $P_j$, $j<n$, and every tail $T_{n,j}$ is zero-free
on this part of the disk. Indeed, a single zero is a center of some
period $p\le n$. [`access_disk`](MandelbrotArea/SurgeryAccessDisk.lean)
recenters at this mark by a disk automorphism and restricts to radius
$(1+s)/2$. The preceding criterion then applies, with the new marked
coordinate of modulus below $2s/(1+s)$.

## A short root detector for bounded disks

For an analytic function $G$ on the closed unit disk assume
$$
 0<|G(0)|,\qquad \max |G|\le 2^L |G(0)|,\qquad L\in\mathbb N .
$$
Write $h_m=[z^{m-1}]G'(z)/G(z)$ for $m\ge1$. The following test
depends on $10L$ coefficients, regardless of the total degree of $G$.
It fires if
$$
 |h_m|>2L m\,8^m \qquad\text{for some }1\le m\le10L.
$$

* If it fires, $G$ has a zero of modulus below $1/4$ by
  [`Control.sound`](MandelbrotArea/SurgerySignal.lean).
* If there is a zero of modulus at most $1/32$, it must fire by
  [`Control.complete`](MandelbrotArea/SurgeryDetector.lean).

To prove soundness, suppose there is no such zero in $|z|<1/4$.
A logarithm of $G/G(0)$ vanishing at zero has real part at most
$L\log 2$. [`log_bound`](MandelbrotArea/SurgeryLogBound.lean)
combines Borel–Carathéodory on the circle of radius $1/8$ with
Cauchy's derivative estimate.

For completeness, [`Control.peel`](MandelbrotArea/SurgeryNear.lean)
lists all zeros $\alpha_i$ of modulus below $1/4$ with multiplicities.
Each [division](MandelbrotArea/SurgeryDeflate.lean) by $z-\alpha_i$
at most doubles the uniform norm but increases the base value by at
least a factor of four. Hence there are at most $L$ terms on the list.
The logarithmic derivative of the remainder contributes coefficients
of modulus at most $2Lm\,8^m$ by the preceding estimate. Under failure
of the test,
$$
 \left|\sum_i\alpha_i^{-m}\right| \le 4Lm\,8^m \qquad(1\le m\le10L).
$$
Choose $\alpha$ of smallest modulus. If $|\alpha|\le1/32$,
$t_i=\alpha/\alpha_i$ satisfy $|t_i|\le1$, one equals $1$, and
$|\sum_i t_i^m|\le4Lm\,4^{-m}\le4L\,2^{-m}$.
This contradicts [`geometric_peak`](MandelbrotArea/SurgeryGeometric.lean).
Indeed for $N=10L$ the contribution of $t_i=1$ alone to
$\sum_i|\sum_{j=0}^{N-1}t_i^j|^2$ is $N^2$. The
[Fejér estimate](MandelbrotArea/ContactFejer.lean) and the geometric
bound on the power sums give an upper bound of $N(L+8L)$.

### Critical orbit application

For a parameter disk $F$ based at a nonattracting $c$, analytic on
the closed unit disk, let $G(z)=D_n(F(z))$. If $|G|\le2^b$, the
[cubic estimate](Cubic.md) gives a valid budget
$$
  L=b+3\lceil\log_2(n+1)\rceil .
$$
[`finds` and `detects`](MandelbrotArea/SurgeryObserve.lean) specialize
the preceding implications with this logarithmic budget. This tests
for zeros of **any** period through $n$. For a univalent disk in
$\Omega_n(2^b)$ such a detection supplies an actual parameter chart
by the preceding section.

[`test_correct` and `test_prefix`](MandelbrotArea/SurgeryReadout.lean)
express the test by finite arithmetic. Use [`Jet.step`](MandelbrotArea/Jets.lean)
with both initial functions equal to $F$. The two rows give $P_i\circ F$
and $D_i\circ F$, using only convolutions through degree $10L$.
If $d_i=[z^i]G$, then
$$
 h_m=\frac{m d_m-\sum_{i=1}^{m-1}h_i d_{m-i}}{d_0}.
$$
The formal recurrence does not require factoring a polynomial.

### Verifying the contour hypotheses

For a polynomial $F$ set $N(F)=\sum_i |[z^i]F|$.
Take polynomials $V_i,W_i$ approximating $P_i\circ F$ and
$T_{n,i}\circ F$ with proposed error bounds $e_i,d_i$. The
[residual checks](MandelbrotArea/SurgeryResidual.lean) are
$$
\begin{aligned}
 N(F-V_0)&\le e_0,\qquad N(1-W_n)\le d_n,\\
 N(V_i^2+F-V_{i+1})+(2N(V_i)+e_i)e_i&\le e_{i+1},\\
 N(2V_i W_{i+1}-W_i)+2((N(V_i)+e_i)d_{i+1}+e_i N(W_{i+1}))&\le d_i,\\
 N(W_i)+d_i&\le 2^b .
\end{aligned}
$$
The two recursive inequalities use $i<n$. The last one includes $i=n$.
The degrees of all approximants are free. Forward and backward induction
in [`Tape.Correct.region`](MandelbrotArea/SurgeryTape.lean) prove
$F(\overline{\mathbb D})\subseteq\Omega_n(2^b)$.
For affine $F(z)=c+xz$, $x\ne0$,
[`passes.price` and `finite_coverage`](MandelbrotArea/SurgeryCertificate.lean)
give $|c-a|J\le4\cdot 2^b$ for a center of period at most $n$ after a
successful test, and coverage if this happens at unbounded times
with $b$ fixed.

There is also a [more sensitive test](MandelbrotArea/SurgeryTuned.lean)
$|h_m|>4Lm\,2^m$ using the same orders. A zero of modulus at most
$1/32$ still suffices. Detection now guarantees a zero inside $3/4$.
Here one estimates the logarithm on the circle of radius $1/2$ in
the hypothetical zero-free disk of radius $3/4$. In addition to
affine maps, [`certified`](MandelbrotArea/SurgeryPolynomial.lean)
accepts polynomial maps $F$ with $F(0)=c$ and
$N(F'-a)<|a|$ for some $a\in\mathbb C$. This derivative condition
implies injectivity by the mean value estimate on $F(z)-az$.
[`certified.price`, `certified_charts` and `certified_coverage`](MandelbrotArea/SurgeryPolynomial.lean)
give the respective conclusions $|c-a_H|J_H\le49\cdot 2^b$,
infinitely many actual charts of fixed radius $1/(196\cdot 2^b)$
and total distortion at most $16\pi$, and coverage. The two infinitary
conclusions require certificates for a fixed $b$ at unbounded times.

## Uniform movement of the entire finite orbit

For an infinitely renormalizable $c$, fix $B\ge1$, $0\le s<1$ and
$\epsilon>0$. [`phases_small`](MandelbrotArea/SurgeryCollapse.lean)
proves the following with one $\eta>0$ for **all** lengths $n$.
Whenever $F$ is univalent on $\mathbb D$, $F(0)=c$ and
$F(\mathbb D)\subset\Omega_n(B)\cap B(c,\eta)$,
$$
  \sup_{0\le j\le n}\ \sup_{|z|\le s}
  |P_j(F(z))-P_j(c)|\le\epsilon .
$$
This includes the terminal value $P_n$, even though the last factor
of $D_n$ only sees $P_{n-1}$. For $c\in\partial M$,
[`frontier_phases`](MandelbrotArea/SurgeryLocalDisk.lean) removes
$B(c,\eta)$ for all sufficiently large $n$. Neither statement assumes
absence of centers in the image or failure of coverage.

Here are the quantitative and compactness steps.

1. [`all_phases`](MandelbrotArea/SurgeryBounded.lean) bounds
   $|P_j(t)|\le B+2$ for $t\in\Omega_n(B)$, $j<n$. A larger value
   would force monotone escape past the last factor $2P_{n-1}$.
2. [`image_or_small`](MandelbrotArea/SurgeryOmitted.lean) shows that
   any analytic map bounded by $B+2$ with variation at least
   $\epsilon$ from its central value inside radius $s$ contains an
   open ball of uniform radius about that value. The proof uses the
   positive harmonic function $\log(A/|f-y|)$ for a nearby omitted
   value $y$. This applies to the parameter map itself. A fixed ball
   about a point of $\partial M$ contains a parameter at which $D_n$
   eventually exceeds $B$, proving the shrinkage used above.
3. At $c$ all $P_j(c)$ lie on the Julia set. Every such ball contains
   a dynamical point escaping beyond $B+2$ for all nearby parameter
   values in at most $N$ steps, by
   [`uniform_targets`](MandelbrotArea/SurgeryNearEscape.lean).
   Applying step 2 to $P_j\circ F$ now proves the
   [early estimate](MandelbrotArea/SurgeryEarly.lean) for $j+N<n$.
4. Write $v_j=(P_j\circ F)'$. The exact relation
   $v_{i+1}=2(P_i\circ F)v_i+F'$ gives
   [`diskAt.speed`](MandelbrotArea/SurgeryTransport.lean) for $i\le j\le n$,
   $$
   |(T_{n,j}\circ F)v_j|\le B\bigl(|v_i|+(j-i)|F'|\bigr).
   $$
   Apply the [Cauchy bound](MandelbrotArea/SurgeryEarlySpeed.lean)
   on a slightly larger subdisk to the early estimate. For each $j$,
   use $i=\max(0,j-N-1)$. This makes all transported speeds uniformly
   small as $\eta$ goes to zero, with a further reduction in $\eta$
   to bound $(N+1)|F'|$. At $j=n$ the tail equals one. Integration
   gives the [terminal estimate](MandelbrotArea/SurgeryTerminal.lean).
5. Work backward a fixed number of steps from $P_n$.
   [`unsquare`](MandelbrotArea/SurgeryUnsquare.lean) uses connectedness
   to show that $|g^2-a^2|<(\epsilon/4)^2$ and $g(0)=a$ imply
   $|g-a|<\epsilon$. This avoids dividing by a critical orbit value.
   First choose $N$ for the early estimate with the desired error.
   Then choose $\eta$ using the terminal estimate at the accuracy
   required for those $N$ backward steps.

## A criterion on any fixed renormalization level

Fix a genuine [`Level c q U W`](MandelbrotArea/Renormalizations.lean),
write $K$ for its little filled Julia set, and set $x_i(t)=f_t^{iq}(0)$.
[`Tower.gate`](MandelbrotArea/SurgeryGate.lean) gives $\delta>0$
such that the $\delta$-neighborhood of $K$ lies in $U$ and
$$
  |f_t^r(y)|\ge\delta
  \quad(0<r<q,\ |t-c|<\delta,\ {\rm dist}(y,K)<\delta).
$$
Indeed an intermediate zero on $K$ would place zero in a nontrivial
overlap of the tiles, forcing $f_c^q(0)=0$. The uniform version follows
from compactness. Independently, the [tower labels](MandelbrotArea/SurgerySeparation.lean)
of orbit points distance less than $3\delta$ apart at $c$ agree.
Thus on any orbit staying within $\delta$ of that at $c$, critical hits
occur only at times divisible by $q$. A tracked center of period at
most $n$ has period divisible by $q$.

A [`Frame`](MandelbrotArea/SurgerySplit.lean) of length $m$ at $t$
requires $|t-c|<\delta$ and only the following return checks,
$$
  {\rm dist}(x_i(t),K)<\delta,\qquad |T_{mq,iq}(t)|\le B
       \quad(0\le i\le m).
$$
[`Tower.frequent`](MandelbrotArea/SurgeryReturnFrames.lean)
proves **unconditionally** that $c$ itself satisfies a fixed bound
$B$ at arbitrarily large $m$, for this $q$. Round an ordinary derivative
record down to $m=\lfloor n/q\rfloor$. The lost factors are bounded below
by $\delta^q$ because no intermediate label is zero.
Conversely, [`Frame.region`](MandelbrotArea/SurgerySplit.lean)
bounds every tail of length at most $mq$ by $B/\delta^q$.

[`Tower.return_iff`](MandelbrotArea/SurgeryLanding.lean) proves the
following equivalence for each fixed level and gate.

* For some $B\ge1$ and $0<s<1$, at arbitrarily large $n$, a univalent
  $F:\mathbb D\to\Omega_n(B)$ with $F(0)=c$ satisfies $D_n(F(w))=0$
  at some $|w|<s$.
* For some $B\ge1$ and $0<s<1$, at arbitrarily large $m$, a univalent
  $F$ with $F(0)=c$ has the frame property throughout the disk and
  $x_i(F(w))=0$ at some $1\le i\le m$, $|w|<s$.

The constants can change with the chosen level. The forward direction
works even without assuming $c\in\partial M$. A disk reaching a center
must meet the frontier on the path to $c$. A uniform Koebe estimate
then gives [shrinkage on compact subdisks](MandelbrotArea/SurgeryCrossing.lean).
The full-orbit estimate puts every return inside the prescribed
neighborhood of $K$. [`Tower.equivalent`](MandelbrotArea/SurgeryFrameDisk.lean)
rounds the time down while retaining the center on a smaller disk.
The reverse direction uses the intermediate-phase bound above.
At arbitrarily large times this criterion yields coverage by
[`region_coverage`](MandelbrotArea/SurgeryRegion.lean). Existence of
the required off-center contact is still open.

## One bound simultaneously for all towers

[`Tower.uniform_frames`](MandelbrotArea/SurgeryUniform.lean) strengthens
`Tower.frequent`. There is **one absolute** $B\ge1$, independent of $c$,
$q$ and $\delta$, such that every gate on every fixed level admits
unboundedly many $m$ with the frame property at $c$ itself. More
generally, [`Tower.uniform_records`](MandelbrotArea/SurgeryUniform.lean)
proves for each offset $r\ge0$ that
$$
   |T_{mq+r,iq+r}(c)|\le B\quad(0\le i\le m)
$$
for arbitrarily large $m$. The times may depend on the offset.

The first input is [`Carve.uniform_return`](MandelbrotArea/UniformReturn.lean).
Large enough returns sufficiently near zero must have time divisible
by $q$ by the postcritical partition. Thus all the return copies needed
in the proof of derivative records can be made at multiples of $q$.
[`Tower.copies`](MandelbrotArea/SurgeryCopies.lean) proves more. For
every $\epsilon>0$ and $M$, at unboundedly many $m$,
$$
  |x_m(c)|<\epsilon,\quad |D_{mq}(c)|<K,\quad
  |D_{j+mq}(c)/D_{mq}(c)-D_j(c)|<\epsilon |D_j(c)|\quad(0\le j\le M).
$$
The constant $K$ is absolute. This follows by continuity of the
finite derivative block started at $f_c(x_m(c))$. Apply the copy
estimate to a minimum over an initial time interval in the chosen
residue class and take a new minimum farther along that class.

There is also a price bound independent of the tower. For a univalent
$F$ as in the second criterion above, put $a=F(w)$ and let $p$ be its
exact period. By [`Frame.divides`](MandelbrotArea/SurgeryLanding.lean),
$q\mid p$. Then $mq\bmod p$ is a multiple of $q$. A single full-block
tail at this index suffices. The Koebe estimate places
$B(a,\kappa(s)|a-c|)$ inside the parameter image, where
$\kappa(s)=(1-s)^4/64$. Apply the tail estimate to a concentric disk
of half this radius. [`one_tail`](MandelbrotArea/SurgeryOneTail.lean)
and [`mobile.price`](MandelbrotArea/SurgeryMobile.lean) yield
$$
  |a-c|J(a)\le 2B/\kappa(s).
$$
Consequently [`mobile.charts` and `mobile.coverage`](MandelbrotArea/SurgeryMobile.lean)
allow the tower period $q$ to grow without any lower bound on the
width $\delta$. They require a contact at each selected period by
radius $s<1$ with $B$ uniform.

## One scalar derivative suffices for orbit continuity

The conclusion about all critical phases admits a stronger form.
[`Slope.variation`](MandelbrotArea/SurgeryScalar.lean) needs only
$|D_n(F(z))|\le B$ throughout $\mathbb D$, $F(0)=c$, and the image
in a small ball about $c$. The parameter map need only be analytic.
The same estimate extends through $j=n+L$ for any fixed $L$, after
choosing the ball small enough. At $c\in\partial M$,
[`frontier_variation`](MandelbrotArea/SurgeryScalar.lean)
again removes the small ball requirement for sufficiently large $n$.

Here the key step is pointwise, before introducing a parameter disk.
For every fixed $B\ge1$ and $K$, [`Slope.all`](MandelbrotArea/SurgeryProlong.lean)
gives $\eta>0$ such that
$$
  |t-c|<\eta,\quad |D_n(t)|\le B
  \ \Longrightarrow\quad |P_j(t)|<6\quad(0\le j\le n+K).
$$
To see the mechanism, suppose $n>0$ and $|P_n(t)|\ge6$. Every earlier
critical orbit value has modulus at most $|P_n(t)|/2$. Therefore the
inverse of $f_t^n$ taking $P_n(t)$ to $t$ exists on the ball of this
radius centered at $P_n(t)$. Its image omits zero. The quarter theorem
gives [`far_value`](MandelbrotArea/SurgeryEscapeLift.lean),
$|P_n(t)|\le8|t||D_n(t)|$. The image also contains a ball about $t$
of radius $3/(4B)$ if $|D_n(t)|\le B$. But at $c$ there is a dynamical
point arbitrarily close to $c$ escaping beyond $40B$. It escapes
uniformly for all nearby parameters. For $|t|\le3$ the pullback
forces this same point to have $n$th image of modulus below $40B$,
an impossibility for large $n$. This is
[`Slope.nearby`](MandelbrotArea/SurgeryDelay.lean).
Repeat for the next iterate with bound $12B$ and absorb the finite
initial interval by continuity. This pointwise result followed by
the uniform escaping-target argument controls the entire orbit on
a compact parameter subdisk.

## Following a return all the way to a center or a width obstruction

A fixed level $f_c^q:U\to W$ persists in a useful form.
[`Perturb.persists`](MandelbrotArea/SurgeryPersist.lean)
finds a single open $S$ containing the old little filled Julia set
with $\overline S\subset U$. For every $|t-c|<\eta$ the actual
polynomial $f_t^q:S\to D_t$ is quadratic-like,
$\overline U\subset D_t$. Start from the original source chart
$\phi$ and write $g(z^2)=f_c(\phi(z))$. The new target chart on a
smaller disk is $w\mapsto f_t^{q-1}(g(w)+t-c)$.
[`Perturb.injective`](MandelbrotArea/SurgeryMovedInjective.lean)
uses compactness to exclude antipodal pairs at every intermediate
stage. The boundary stays outside $\overline U$.
[`Perturb.restriction`](MandelbrotArea/SurgeryRestriction.lean)
proves properness in these coordinates.

Write $x_i(t)=f_t^{iq}(0)$. On **any connected parameter set** $E$
containing $c$ in this neighborhood, if $x_m(E)\subset U$ then
$x_i(E)\subset S$ for every $i<m$. Indeed, properness excludes
$x_i(E)$ crossing $\partial S$ when $x_{i+1}(E)\subset U$.
[`Perturb.Fixed.no_exit`](MandelbrotArea/SurgeryNoExit.lean)
applies inductively without any assumption about orbit variation
inside $E$. At a zero of $x_m$ this produces a genuine level of the
new parameter. The center period $p$ satisfies $q\mid p\mid mq$
by [`Terminal.Trace.contact`](MandelbrotArea/SurgeryContact.lean).

Here is the exact parameter-plane alternative.
Take $x_m(c)$ small enough that the disk of this radius about zero
lies in $U$. Prescribe $L>0$ and an open neighborhood
$K\subset B(c,\eta)$ with $|D_{mq}|\le B$ there, $B\ge1$.
[`Terminal.lift_width`](MandelbrotArea/SurgeryLiftWidth.lean)
finds a compact connected $E\subset K$, $c\in E$, such that
$$
 x_m(E)\subset[x_m(c),0],\qquad
 x_i(E)\subset S\ (i<m),\qquad
 B(t,|t-c|/L)\subset K\quad(t\in E).
$$
The lift either contains a zero $a$ of $x_m$ or reaches a point
$t$ where the displayed ball touches the complement of $K$.
To see this, restrict to $|t-c|<L\,d(t,K^c)$ and lift the
closed line segment in the component of $c$. Any relatively clopen
neighborhood of $c$ in its compact preimage that misses the
parameter frontier has relatively open and closed image in the
target by the open mapping theorem. It must attain zero. Intersecting
these neighborhoods gives [`Terminal.lift`](MandelbrotArea/SurgeryClopen.lean).
This is a connected lift. A single continuous inverse branch is
unnecessary.

In the zero case [`Terminal.Trace.chart`](MandelbrotArea/SurgeryTraceChart.lean)
constructs an actual affine chart with
$|a-c|J\le2BL$, inner radius $1/(8BL)$ and integral $16\pi$.
This requires control of $D_{mq}$ only in the single ball at $a$.

In particular [`Terminal.recurrent_passages`](MandelbrotArea/SurgeryPassages.lean)
gives an absolute $A\ge1$. Suppose an infinitely renormalizable $c$
fails coverage. For every $B\ge A$ and $L>0$, every sufficiently
high level has a fixed $S,\eta$ as above, with arbitrarily late $m$
where $|x_m(c)|$ is arbitrarily small, $|D_{mq}(c)|<A$ and the
following holds **simultaneously for all** $0<r\le\eta$.
Take $K=B(c,r)\cap\{|D_{mq}|<B\}$. The connected lift has no zero
and reaches $t$ with some $z$ satisfying
$$
 0<|t-c|=L|z-t|,\qquad |z-c|\le r,\quad |D_{mq}(z)|\le B,
 \qquad |z-c|=r\quad\text{or}\quad |D_{mq}(z)|=B.
$$
Ruling out these contacts for some fixed $B,L$ at arbitrarily
high levels would yield coverage. Compactness alone permits both
boundary contacts.

## Remaining work

The construction is in the dynamical plane. To apply it one must produce
parameter selections on the fixed annulus, put the inner disk into an
actual attracting component and match its center and the prescribed
parameter. The source area estimates apply to the indicated orbit
encounters. It remains to show that the high distortion of the
parameter selection is confined to these encounters with the stated
pointwise cost, or give another bound for its integral.

The direct disk test leaves a different gap. At the derivative record
times, the tails are controlled at the single parameter $c$. One must
still find a uniform $s<1$ and disks reaching a zero by radius $s$,
or exclude the zero-free case by a separate dynamical argument.
