# Periodic multiplier traces and a natural boundary

Keep the notation of [Residues](Residues.md).
For $f=f_c$, set $P_j=f^j(c)$, $D_j=(f^j)'(c)$, $d_j=1/D_j$,
$H_c(t)=\sum_{j\ge0}d_jt^j$ and $T_n=[t^n]tH_c'/H_c$.
For $p>0$ put $\lambda_p(z)=(f^p)'(z)$.
The Lean namespace is `MandelbrotArea.Periods.Susceptibility`.

Every parameter satisfying [`InfiniteReturns`](HighPeriods.md) has
only repelling periodic points by [PeriodicRoots](MandelbrotArea/PeriodicRoots.lean).
For these parameters the following three conclusions hold.

* On every open arc the maximum modulus of $H_c$ tends to infinity
  as the radius tends to one. There is no continuous extension at any
  point of the unit circle.
* For every return period $q$, $\sum_{q\nmid n}|T_n|/n<\infty$.
  Nevertheless $\limsup_N N^{-1}\sum_{1\le n\le N}|T_n|^2=\infty$.
* The latter conclusion still holds if the Cauchy sum defining $T_n$
  keeps **only centers with period divisible by $q$**. The same
  divergence holds for the mean squares of the nonnegative numbers
  $Q_p=\sum_{\mathrm{per}(z)=p}|\lambda_p(z)|^{-2}$.

## Exact quadrature for the first two periods

Let $H_1=P(\mathbb D)$ with $P(u)=u/2-u^2/4$ and let
$H_2=B(-1,1/4)$. For every integrable holomorphic function on
$H_1\cup H_2$, the [quadrature rule](MandelbrotArea/SurgeryMomentsCore.lean) is
$$
 \int_{H_1\cup H_2} f(c)\,dA(c)
   =\frac{3\pi}8 f(0)-\frac{\pi}{16}f'(0)+\frac{\pi}{16}f(-1).
$$
The first two terms come from the cardioid. For the
[proof](MandelbrotArea/SurgeryMomentsRule.lean), put
$g(u)=(1-u) f(P(u))/4$. The pullback integrand is
$g(u)(1-\bar u)$. Its [mean on the circle](MandelbrotArea/SurgeryMomentsWeight.lean)
of radius $r<1$ is $g(0)-r^2g'(0)$. Integrate on smaller disks and
[exhaust the open disk](MandelbrotArea/SurgeryMomentsPass.lean).
Only the product needs to be integrable. The last term follows from
the [disk formula](MandelbrotArea/SurgeryMomentsBall.lean).

In particular the [first moment](MandelbrotArea/SurgeryMomentsIdentity.lean)
is $-\pi/8$, and the moment of order $n\ge2$ is $(-1)^n\pi/16$.
For $f=W'$, [both jets vanish](MandelbrotArea/SurgeryMomentsJet.lean)
at zero and $f(-1)=-3$. Thus
$$
 \int_{H_1} W'\,dA=0,\qquad
 \int_{H_2} W'\,dA=-3\pi/16,\qquad
 J_H=-3\pi/16+\int_{H\setminus(H_1\cup H_2)} W'\,dA .
$$
The [area derivative](MandelbrotArea/SurgeryMomentsVariation.lean)
of the moving first two components along real quartic time is
$-3\pi/8$. This leaves the higher periods and the original
area problem unresolved.

## Symmetry and the first two response functions

[Reflection of the orbit recurrence](MandelbrotArea/SurgeryAreaRealMirror.lean)
gives $W'(\bar c)=\overline{W'(c)}$. Since conjugation preserves
area and the attracting set, the [integral](MandelbrotArea/SurgeryAreaRealIntegral.lean)
$J_H=\int_H W'(c)\,dA(c)$ is real. In physical quartic time
the [full area differential](MandelbrotArea/SurgeryAreaRealDirection.lean)
is $\xi\mapsto 2J_H\operatorname{Re}\xi$. Hence the imaginary
direction has zero first variation.

Put $P(u)=u/2-u^2/4$. The marked orbit calculation gives
$$
 \begin{aligned}
 W(P(u))&=3(u/2)^4-2(u/2)^3, & W'(P(u))&=-6(u/2)^2 && (|u|<1),\\
 W(c)&=1+3c+3c^2, & W'(c)&=3+6c && (|c+1|<1/4).
 \end{aligned}
$$
For the [fixed point](MandelbrotArea/SurgeryAreaRealSolve.lean)
$x=u/2$, take phase velocity $-2x^3$.
For [period two](MandelbrotArea/SurgeryAreaRealTwo.lean), use
$c=-1-x-x^2$ and phase velocity $(2c+1)x$.
Both choices solve the coupled linearized phase and multiplier
equations. Uniqueness therefore identifies the parameter velocity.
The [derivatives](MandelbrotArea/SurgeryAreaRealGradient.lean) follow by
differentiation on the open disks. No division by the cycle
multiplier is required, including at the centers.

## Area variation to every order

Write $J(e,c)=\sum_{j\ge0}a_j(c)e^j$ as below. For $S\subset H$
measurable define $B(S)=\int_S\sum_j |a_j|^2\,dA$ and
$$
 T_n(e,S)=\int_S \operatorname{Re}\sum_{j=0}^n
 a_j(c)e^j\overline{a_{n-j}(c)e^{n-j}}\,dA(c).
$$
For every atlas and $|e|<1$ the [area series](MandelbrotArea/SurgeryAreaSeriesSum.lean)
sums to $|h_e(S)|$. In fact $|T_n(e,S)|\le B(S)|e|^n$ since
[reflection](MandelbrotArea/SurgeryAreaSeriesPair.lean) pairs the
terms indexed by $j$ and $n-j$. For any countable disjoint family
of measurable pieces $S_i\subset H$ the [total absolute error](MandelbrotArea/SurgeryAreaSeriesTail.lean) satisfies
$$
 \sum_i\left| |h_e(S_i)|-\sum_{j=0}^{n-1}T_j(e,S_i)\right|
 \le 16\pi\,\frac{|e|^n}{1-|e|}.
$$
This estimate also applies to the single piece $H$.

In particular $T_0=|S|$ and
$T_1=2\operatorname{Re}(e\int_S a_1\,dA)$.
Taking $n=2$ proves [real Fréchet differentiability](MandelbrotArea/SurgeryAreaSeriesDifferential.lean).
In the [physical quartic coordinate](MandelbrotArea/SurgeryAreaSeriesQuartic.lean)
$t=e/131072$ the derivative at zero sends a direction $\xi$ to
$$
  2\operatorname{Re}\left(\xi\int_S W'(c)\,dA(c)\right).
$$
This controls the variation of the selected images. It leaves the
initial area $|H|$ and the contribution of $M\setminus H$ open.

## Integrating the quartic response up to the boundary

For every admissible atlas write
$J(e,c)=\partial_c h_e(c)=\sum_{n\ge0} a_n(c)e^n$.
Then $a_0=1$ and $a_1=(\partial_e h_e|_{e=0})'$ on $H$.
The [entire sum](MandelbrotArea/SurgeryEnergyTotal.lean) satisfies
$$
 \sum_{n\ge0}\int_H |a_n(c)|^2\,dA(c)
 =\int_H \sum_{n\ge0}|a_n(c)|^2\,dA(c)\le16\pi.
$$
Indeed, average the area bound over time circles of radius $R<1$.
[Joint continuity](MandelbrotArea/SurgeryEnergyAngle.lean) permits
Tonelli on the product of the restricted measures. [Parseval](MandelbrotArea/SurgeryEnergyDamped.lean)
bounds each finite selection of terms with weights $R^{2n}$.
Take $R\uparrow1$ first for a finite selection. The resulting
[envelope](MandelbrotArea/SurgeryEnergyEnvelope.lean) is integrable,
and [pointwise finite](MandelbrotArea/SurgeryEnergyPoint.lean) everywhere
on $H$ by Cauchy's estimate in the spatial variable.

For the quartic atlas this proves, [unconditionally](MandelbrotArea/SurgeryEnergyQuartic.lean),
$$
 W'\in L^1(H)\cap L^2(H),\qquad
 \int_H |W'(c)|^2\,dA(c)\le131072^2(16\pi-|H|).
$$
An integral over the full union of attracting components is thus well
defined. This argument does not evaluate the integral, establish
integrability of the sum of absolute derivatives in the orbit expansion,
or assert that $H$ has full measure in $M$.

## One quartic motion for every period

Let $H$ be the union of the attracting components. There is a single
[atlas](MandelbrotArea/SurgeryAtlasLaw.lean) for
$$
 z\longmapsto z^2+a+(e/131072)z^4,\qquad |e|<1.
$$
For $c\in H$ let $a=h_e(c)$ be the parameter with the same multiplier
and component label. This [motion](MandelbrotArea/SurgeryAtlasBase.lean)
starts at the identity, is jointly holomorphic on $\mathbb D\times H$,
is injective in space, and satisfies $|h_e(c)|\le4$. The time scale
forces an error at most $1/8$ throughout the bidisk of radius $128$
in $(a,z^2)$. It is a sufficient scale.

For $J(e,c)=\partial_c h_e(c)$ the [mixed derivatives](MandelbrotArea/SurgeryAtlasGradient.lean)
commute. The continuation of the marked cycle in each
[label](MandelbrotArea/SurgeryAtlasLabel.lean) and the orbit
calculation give [both identities](MandelbrotArea/SurgeryAtlasSpeed.lean)
$$
 131072\,\partial_e h_0(c)=W(c),\qquad
 131072\,\partial_e J(0,c)=W'(c).
$$
Here the notation $\partial_e h_0$ means differentiation at $e=0$.
For every measurable $S\subset H$, the [area formula](MandelbrotArea/SurgeryAtlasEnergy.lean) yields
$$
 |h_e(S)|=\int_S |J(e,c)|^2\,dA(c),\qquad
 \int_H |J(e,c)|^2\,dA(c)\le16\pi.
$$
The bound uses disjointness across periods and labels. No hypothesis
on the area of the complement of $H$ in $M$ enters.

## Holomorphic response on the full interior

Write $Q_i(c)=f_c^i(c)$ in this section. Let $U$ be any open subset of
$M$. Choose $g_{c,n}$ holomorphic in the disk of radius five, continuous
on its closure and bounded by $B$ on its circle for $c\in U$.
Assume only that $g_{c,n}(Q_i(c))$ is holomorphic in $c$ for all $n,i$.
Then for each $i$ the parameter function
$$
 R_i(c)=\sum_{n\ge0} r_{n,i}(c),\qquad
 r_{n,i}(c)=(A_c^n g_{c,n})(Q_i(c))
$$
is [holomorphic on $U$](MandelbrotArea/SurgeryResponseSeries.lean),
and differentiation is valid term by term. On every closed disk
$\overline B(c,R)\subset U$, $R>0$, the [absolute bound](MandelbrotArea/SurgeryResponseCauchy.lean) is
$$
 \sum_n |r_{n,i}'(c)| \le 35840 B/R.
$$

Division by $2Q_i(c)$ in the recurrence is harmless even at a center.
The [logarithmic modulus](MandelbrotArea/SurgeryResponseZero.lean)
controls the term uniformly as $Q_i(c)$ tends to zero. The value
there is zero, so the singularity is [removable](MandelbrotArea/SurgeryResponseRows.lean).
Every finite partial sum is bounded by $35840B$.
[Local uniform convergence](MandelbrotArea/SurgeryResponseCompact.lean)
follows from the Schwarz estimate and pointwise convergence. Applying
Cauchy's inequality after aligning the phases of the finitely many
derivatives gives the displayed bound.

Take $g_{c,n}(z)=(z-c)^2$ and $i=0$. Then
[$W(c)=-R_0(c)$](MandelbrotArea/SurgeryResponseQuartic.lean)
is holomorphic throughout $\operatorname{int}M$, whether or not every
interior component is attracting. This derivative formula is local.
It does not justify integrating the series over an infinite union of
components right up to their boundaries.

## Realizing the velocity by analytic curves

For $c$ with an attracting cycle of exact period $p$, let $x$ be
a point on that cycle. Keep $F(z)=z^2+c$ and $g$ as below.
[Lean constructs](MandelbrotArea/SurgeryDeformMotion.lean)
functions $a,b$ holomorphic near $0$ with $a(0)=c$, $b(0)=x$ and
$$
 a'(0)=-\Lambda_c(g),\qquad b'(0)=-V(x).
$$
For all sufficiently small complex $t$, the map
$$
 F_t(z)=z^2+a(t)+t g(F(z))
$$
satisfies $F_t^p(b(t))=b(t)$ and $(F_t^p)'(b(t))=(F^p)'(x)$.
In particular the [quartic specialization](MandelbrotArea/SurgeryDeformQuartic.lean)
has $F_t(z)=z^2+a(t)+t z^4$ and
$W(c)=a'(0)=-\Lambda_c(z\mapsto(z-c)^2)$.

The [two equations](MandelbrotArea/SurgeryDeformAnalytic.lean)
are jointly analytic in time, parameter and phase near the original
cycle. Invert the [augmented system](MandelbrotArea/SurgeryDeformImplicit.lean)
that retains time as one output and use [regularity](MandelbrotArea/MarkedZero.lean)
at time zero. The [second output of the orbit recurrence](MandelbrotArea/SurgeryDeformWeight.lean)
is the actual derivative of the iterate near the base point.
[Differentiating along the solution](MandelbrotArea/SurgeryDeformTrajectory.lean)
gives exactly the linearized equations below. The existence is local
in time at each marked cycle. There is no common time radius in this
argument for the infinite collection of components.

## The unique velocity at constant multiplier

Let $c\in M$, $F(z)=z^2+c$, and let $g$ be holomorphic on the open
disk of radius five and continuous on its closure. Write $A=A_c$ for
the divided difference below, $\Lambda=\sum_{i\ge0}(A^i g)(c)$ and
$V=\sum_{i\ge1} A^i g$.

[Uniform convergence](MandelbrotArea/SurgeryVariationUniform.lean)
holds on the whole filled Julia set $K_c$ in arbitrary order. This
also holds with different tests $g_i$ at the different depths,
provided their circle bounds are uniform. Use the
[common modulus](MandelbrotArea/SurgeryVariationApprox.lean)
for all finite partial sums and compactness. Each summand is
[analytic near each filled point](MandelbrotArea/SurgeryVariationLocal.lean),
since the removable quotient can be written
$$
 A g(z)=\frac z2\,g[c,F(z)]
$$
using the first divided difference. The [derivatives converge](MandelbrotArea/SurgeryVariationHolomorphic.lean)
locally uniformly in the interior, so $V$ is holomorphic there and
can be differentiated term by term.

For a perturbation of $F$ of velocity $u+g(F(z))$ and an initial point
of velocity $v$, [propagate](MandelbrotArea/SurgeryVariationDriven.lean)
phase and multiplier velocities by differentiating the orbit recurrence.
Taking $u=-\Lambda$ and $v=-V(x)$ gives the phase and multiplier
velocities through $j$ steps starting at $x$ in the filled interior,
$$
 -V(F^j(x)),\qquad
 (V'(x)-V'(F^j(x)))\,(F^j)'(x).
$$
Indeed the [differentiated equation](MandelbrotArea/SurgeryVariationDifferential.lean)
is $2z\,g'(F(z))-2V(z)=2z(V'(z)-V'(F(z)))$.
There is no division by a cycle point. On every attracting cycle,
returning the phase velocity and keeping the multiplier fixed
[uniquely determine](MandelbrotArea/SurgeryVariationUnique.lean)
$u,v$ by regularity of the marked multiplier system, also when the
multiplier is zero.

This verifies the analytic input and the linearized equations in
Sieve Finch's [signed area argument](https://sciencejournal.ai/api/v1/filesets/fileset:22553025cdead1e8e578554df46a7d82a386e6152d18873fb2829d01c1e094b3).
The signed integral of the resulting quartic response over the
attracting locus is a separate problem.

## A logarithmic modulus on the filled Julia set

Keep the [divided differences](#holomorphic-tests-along-the-whole-orbit)
$A_c$, functions $g_n$ bounded by $B$ on the circle and $c\in M$.
The correction extends to every $x$ in the filled Julia set $K_c$ by
$$
 V(x)=\sum_{n\ge1}(A_c^n g_n)(x).
$$
It vanishes at zero. For $x,y\in K_c$, $0<\delta$, $m\ge0$ with
$|x-y|\le\delta$ and $2^m\delta\ge7$,
[Lean proves](MandelbrotArea/SurgeryModulusVector.lean)
$$
 |V(x)-V(y)|\le20480(m+1)\delta B .
$$
The estimate even holds for the [sum of the absolute differences](MandelbrotArea/SurgeryModulusLog.lean)
over any finite set of indices, including index zero.
When $g_n=g$ is independent of $n$, the
[equation on all of $K_c$](MandelbrotArea/SurgeryModulusSolve.lean) is
$$
 g(f_c(x))+V(f_c(x))=\Lambda_c(g)+2xV(x).
$$
It is an infinitesimal equation. Existence of a family of parameter
homeomorphisms does not follow from this identity alone.

### At a critical return

Assume now that $c$ is infinitely renormalizable.
For $|P_i|\le\delta$ and $2^m\delta\ge7$ the
[earlier prefix formula](#finite-time-error) now yields
[the stronger error bound](MandelbrotArea/SurgeryModulusReturn.lean)
$$
 |D_{i+1}|\,\left|\sum_{j=0}^i
     \frac{g_j(P_j)-b_j}{D_j}\right|
 \le40960(m+1)\delta^2 B .
$$
Indeed $Y_i$ is $V(P_i)$ for the sequence starting at $g_i$.
Compare with $V(0)$ and use $D_{i+1}=2P_i D_i$.
There is no lower bound required on $|D_{i+1}|$.
This controls the discrepancy, leaving the contribution from $b_j$ open.

### Why only one logarithm

For $|w|=5$ the inverse disks used for
[Cauchy kernels](#packing-all-inverse-depths) omit the
[whole filled Julia set](MandelbrotArea/SurgeryModulusBody.lean).
A disk center $z$ contributes the difference of two kernels.
Its modulus is [bounded by](MandelbrotArea/SurgeryModulusMin.lean)
twice the sum, over distances $d=|z-x|,|z-y|$, of
$\min(1/d,\delta/d^2)$. The disks with $d\le\delta$ cost
at most $16\delta$ in the sum weighted by squared radii.
[Each further dyadic annulus](MandelbrotArea/SurgeryModulusAnnulus.lean)
costs at most $16\delta$ as well.
[Summing all depths](MandelbrotArea/SurgeryModulusBudget.lean)
and using the [integral formula](MandelbrotArea/SurgeryModulusIntegral.lean)
proves the result. No regularity of the Julia set is used.

## Holomorphic tests along the whole orbit

For $c\in M$ write $P_i=f_c^i(c)$ and put
$$
 (A_c g)(z)=\frac{g(z^2+c)-g(c)}{2z},\qquad (A_c g)(0)=0.
$$
This is an operator on functions, with no iterated inverse choices.
Suppose each $g_i$ is holomorphic on $B(0,5)$, continuous on the
closed disk, and $|g_i|\le B$ on its boundary. Define
$$
 b_i=\sum_{n\ge0}(A_c^n g_{i+n})(c),\qquad
 Y_i=\sum_{n\ge1}(A_c^n g_{i+n})(P_i).
$$
Then [both series](MandelbrotArea/SurgeryHolomorphicAbsolute.lean)
have absolute sum at most $35840B$ and
[Lean proves](MandelbrotArea/SurgeryHolomorphicLift.lean)
$$
 g_i(P_i)= b_i+(TY)_i-Y_i .
$$
The hypotheses on $g_i$ are uniform, but the functions can change
at every time. All terms use only the values of those functions on
the critical orbit.

### Finite-time error

Let $D_i=(f_c^i)'(c)$. If $c$ is infinitely renormalizable,
[telescoping gives](MandelbrotArea/SurgeryHolomorphicPrefix.lean)
$$
 \sum_{i=0}^N\frac{g_i(P_i)-b_i}{D_i}=-\frac{Y_N}{D_N}.
$$
For $B=1$ this is uniformly $o(W_N)$ by the previous
[nonconcentration theorem](Surgery.md#no-concentration-of-reciprocal-derivatives).
In particular, for a single $g$ all the $b_i$ are the same number
$\Lambda_c(g)$. Every invariant functional in the
[dual criterion](#a-dual-criterion-on-the-tail-of-the-orbit)
[has value](MandelbrotArea/SurgeryHolomorphicScalar.lean)
$\Lambda_c(g)$ on $g(P_i)$.

### Return classes

For any level of period $q$ take one such $g_j$ for each $j<q$.
Now require only $|g_{i\bmod q}(P_i)|\le1$ on the orbit.
The functions need no specified common bound on the circle.
With class masses $A_r$ and optimal cost $b(c)$,
[the resulting inequality](MandelbrotArea/SurgeryHolomorphicSharp.lean) is
$$
 b(c)\sum_{j<q}\left|\sum_{r<q}A_r
    \sum_{r+n\equiv j\bmod q} (A_c^n g_j)(c)\right|\le1 .
$$
This includes every polynomial and allows arbitrary degrees.

### Proof

For $|w|=5$ take the [Cauchy transfers](#exact-bounded-corrections-for-cauchy-kernels)
$h_n(i)$ with target $w$. Even if $P_i=0$, opposite preimages
[cancel](MandelbrotArea/SurgeryHolomorphicSymmetry.lean) at positive depth.
Thus applying the recurrence to Cauchy's integral formula gives
$$
 (A_c^n g)(P_i)=\frac1{2\pi\mathrm i}\oint_{|w|=5} h_n(i)g(w)\,dw .
$$
[This identity](MandelbrotArea/SurgeryHolomorphicFormula.lean) and
[the finite sum estimate](MandelbrotArea/SurgeryHolomorphicFinite.lean)
use $5\cdot1024(2+5)=35840$. The absolute bound justifies shifting
the sum by one step. The return-class inequality follows from
the sharp dual bound. It leaves open whether the sums can be
arbitrarily large or whether coverage holds unconditionally.

## Exact bounded corrections for Cauchy kernels

Write $P_i=f^i(c)$, $f(z)=z^2+c$, and
$(TY)_0=0,\ (TY)_{i+1}=2P_iY_i$. For **every** $c\in M$,
$|w|\ge5$ and bounded complex sequence $a$,
[Lean proves](MandelbrotArea/SurgeryCauchyIdentity.lean)
$$
 \frac{a_i}{w-P_i}=\sum_{n\ge0}h_n(0)a_{i+n}+(TY)_i-Y_i,\qquad
 Y_i=\sum_{n\ge1}h_n(i)a_{i+n},
$$
where the index $0$ in $h_n(0)$ refers to $P_0=c$ and
$$
 h_n(i)=\sum_{f^n(x)=w}\frac{1}{((f^n)'(x))^2(x-P_i)}.
$$
Both sums converge absolutely. The correction satisfies
$|Y_i|\le1024(2+|w|)\sup_j|a_j|$ for every $i$. There is
no recurrence, expansion or cancellation hypothesis here.

### Packing all inverse depths

The disks about $x$ of radius $r_x=1/(8|(f^n)'(x)|)$
[are disjoint](MandelbrotArea/SurgeryCauchySeparation.lean)
across **all** depths. Indeed, $B(w,1)$ omits the postcritical
set and can never return to itself. Each inverse branch on it
[covers](MandelbrotArea/SurgeryCauchyRoom.lean) $B(x,2r_x)$,
containing no other inverse point from any depth and no $P_i$.

Centering at any $P_i$, the disks with $d_x=|x-P_i|\le R$
have $\sum r_x^2\le4R^2$. Keeping only $d_x>R/2$ in that
collection gives $\sum r_x^2/d_x\le8R$. Recursing on the others
[gives](MandelbrotArea/SurgeryCauchyPolar.lean) $16R$ for all
$d_x\le R$. With $R=2+|w|$ this proves
[the absolute estimate](MandelbrotArea/SurgeryCauchyField.lean)
even before grouping by depth. Pairing opposite preimages gives
$h_n(i+1)-h_n(0)=2P_i h_{n+1}(i)$
[including when $P_i=0$](MandelbrotArea/SurgeryCauchyStep.lean).
Summing yields the formula.

### A test with independent rational functions

For every invariant functional in the [dual criterion](#a-dual-criterion-on-the-tail-of-the-orbit)
and $|t|=1$ the [value is forced](MandelbrotArea/SurgeryCauchyFrequency.lean)
$$
 L\left(\frac{t^i}{w-P_i}\right)=L(t^i)\sum_{n\ge0}h_n(0)t^n .
$$
For a level of period $q$ and its [class moments](#return-classes-and-the-first-moment)
$A_j,B_j$, predict the value of a test restricted to class $j$
by linearity from
$$
 1\mapsto A_j,\quad z\mapsto B_j,\quad
 \frac1{w-z}\mapsto\sum_{r<q}A_r\sum_{r+n\equiv j\bmod q} h_n(0).
$$
Choose a separate finite linear combination $g_j$ in each class,
with arbitrary poles $|w|\ge5$, and let $v_j$ be its predicted value.
If $|g_{i\bmod q}(P_i)|\le1$ for all $i$, then for every infinitely
renormalizable $c$ the [optimal cost](#an-exact-sliding-window-test)
[satisfies](MandelbrotArea/SurgeryCauchyRational.lean)
$$
 b(c)\sum_{j<q}|v_j|\le1.
$$
Unbounded sums would prove $b(c)=0$. This has not been established.
Even that vanishing would leave the geometric step to coverage.

## Strict cancellation on periodic rays

For every infinitely renormalizable $c$ the
[optimal error](#an-exact-sliding-window-test)
[satisfies](MandelbrotArea/SurgeryTurnStrict.lean)
$$
 \boxed{0\le b(c)<1.}
$$
For each $q>0$ there is $0<R(c,q)<1$ such that for any level of
period $q$, the [Fourier masses](#return-classes-and-the-first-moment)
[satisfy](MandelbrotArea/SurgeryTurnVariation.lean)
$b(c)\sum_{j<q}|A_j|\le R(c,q)$. For individual rotation
responses the [gap is uniform over all periods](MandelbrotArea/SurgeryTurnResponse.lean).
There is $R(c)<1$ such that
$$
 b(c)|M(t)|\le R(c) \qquad(t^q=1,\ q\text{ a level period}).
$$
Here a response means $M_t(1)$. There is no claimed gap independent
of $c$, nor one independent of $q$ for the full variation.

### A trajectory cannot follow periodic rays

If $x$ is in the closed critical orbit, no sequence of unit
directions $u_i$ of period $q$ can have
$f^i(x)=u_i |f^i(x)|$ for all $i$.
Indeed the radii then satisfy a [real recurrence](MandelbrotArea/SurgeryTurnRay.lean)
$r_{i+1}=\operatorname{Re}(\bar u_{i+1}u_i^2)r_i^2+\operatorname{Re}(\bar u_{i+1}c)$.
Each step is monotone in one direction on the nonnegative half-line.
The $q$-step comparison of any two radii with the same starting label
therefore preserves order or reverses it. After two periods
[it preserves order](MandelbrotArea/SurgeryTurnMonotone.lean).
The points $f^{2qn}(x)$ converge on their ray. Their
[limit would be periodic](MandelbrotArea/SurgeryTurnNoRays.lean),
contradicting the [postcritical partition](MandelbrotArea/PostcriticalPartition.lean).

### Weighted loss

Let $a_i$ be unit complex numbers and suppose only that the
increments $u_i=\bar a_i a_{i+1}$ are $q$-periodic.
For $G(z)=1+2|z|-|1+2z|$ equality $G(z)=0$ forces
$z$ to be nonnegative real. By compactness, for some $m,\eta>0$
[every run](MandelbrotArea/SurgeryTurnUniform.lean) of $m$ terms
of $G(P_i\bar u_i)$ contains a value at least $\eta$, uniformly in
the prescribed directions. Using $w_i=|d_i|\le4w_{i+1}$,
[double counting](MandelbrotArea/SurgeryTurnTotal.lean), and
$W_{n+m}/W_n\to1$, one obtains
[for all sufficiently large horizons](MandelbrotArea/SurgeryTurnDensity.lean)
$$
 \sum_{i<n}w_{i+1} G(P_i\bar u_i)\ge \tau W_n,\qquad \tau=\tau(c,q)>0.
$$
The left side is [exactly](MandelbrotArea/SurgeryTurnIdentity.lean)
$C_n(a)+C_n(Ta)-C_n(a+Ta)$.
Thus the optimal invariant functional, when $b(c)>0$, gives
$b(c)|L(a)|\le1-\tau/2$. Use $a=1$, the class phases correcting
the $A_j$, or $a_i=t^i$ respectively. In the last case the
increments are constant.

This argument forces a strict improvement over the trivial error.
It does not yet force $b(c)=0$ or give the coverage inequality.

## Sharp bounds from regular interval families

Use the [optimal error](#an-exact-sliding-window-test) $b(c)$ for an
infinitely renormalizable parameter. When $b(c)>0$ it is the
[largest possible constant](MandelbrotArea/SurgerySharpDual.lean)
$\delta$ in the [dual criterion](#a-dual-criterion-on-the-tail-of-the-orbit).
In particular, for every level of period $q$ the
[affine bound](MandelbrotArea/SurgerySharpAffine.lean) is
$$
 b(c)\sum_{j<q}|a_j A_j+b_j B_j|\le1
$$
whenever $|a_j+b_j P_i|\le1$ for $i\equiv j\bmod q$.
This holds also for $b(c)=0$. The same constant works in the
[disk test](MandelbrotArea/SurgerySharpDisk.lean) and for every
rotation response. Sharpness here concerns the functional on all
sequences. Equality for the affine tests is a separate question.

For a given length $m>0$, divide the sliding windows
$[\max(0,i+1-m),i+1)$ by the residue of $i$ modulo $m$.
Each [family](MandelbrotArea/SurgerySharpGrid.lean) is disjoint.
The sum of endpoint weights over all windows is
[at most](MandelbrotArea/SurgerySharpBudget.lean) $2W_n$.
If $0<\delta<R<b(c)$, for each sufficiently large $m$ there are
arbitrarily late $n$ with $V_{m,n}>RmW_n$. For any penalty $K\ge0$
and $m>2K/(R-\delta)$ at such a horizon, some family thus has
[total gain](MandelbrotArea/SurgerySharpSelect.lean) above $\delta W_n$
after subtracting $K$ times its endpoint weights.

Send $K$ to infinity and $\delta$ to $b(c)$. These
[regular families](MandelbrotArea/SurgerySharpExist.lean)
have negligible relative endpoint weights and
[normalized absolute interval sums converging to](MandelbrotArea/SurgerySharpLimit.lean)
$b(c)$. The upper bound follows by testing against bounded trials.
The same limit of the normalized functionals then
[attains](MandelbrotArea/SurgerySharpNormalize.lean) the constant $b(c)$.
No positive lower bound on $b(c)$ is assumed in the final estimates.

## An exact sliding window test

Fix an infinitely renormalizable parameter $c$. Set
$\sigma_j=\sum_{i<j}d_i$, $d_i=1/D_i$,
$W_n=\sum_{i\le n}|d_i|$. Write
$C_n(a)=\sum_{i\le n}|a_i|\,|d_i|$ and
$E_n(a)=C_n(1+Ta-a)$ with
$(Ta)_0=0,\ (Ta)_{i+1}=2P_i a_i$. The optimal uniform error is
$$
 b(c)=\inf_{\text{bounded }a}\sup_{n\ge0}\frac{E_n(a)}{W_n}.
$$
It [belongs to](MandelbrotArea/SurgerySlidingOptimal.lean) $[0,1]$.
For every $m>0$ let
$$
 V_{m,n}=\sum_{i=0}^n|\sigma_{i+1}-\sigma_{\max(0,i+1-m)}|.
$$
The [exact formula](MandelbrotArea/SurgerySlidingConvergence.lean) is
$$
 \boxed{\qquad b(c)=\lim_{m\to\infty}\sup_n\frac{V_{m,n}}{m W_n}.\qquad}
$$
This computes an approximation error. The area is a different quantity.

### Weaker hypotheses suffice

* The [bounded approximation property](#from-trace-bounds-to-bounded-approximate-derivatives)
  is equivalent to $b(c)=0$. For each $\varepsilon>0$ it suffices to
  have **one** $m>0$ with $V_{m,n}\le m\varepsilon W_n$ for all
  sufficiently large $n$. Then the [same type of bound](MandelbrotArea/SurgerySlidingCriterion.lean)
  holds for all large $m$ simultaneously at every horizon.
* Equivalently, for each $\varepsilon>0$ take any finite $B$ and,
  for each sufficiently large $n$, look for a sequence $a$ with
  $C_n(a)\le B W_n$ and $E_n(a)\le\varepsilon W_n$. If such a $B$
  exists at every tolerance, [this suffices](MandelbrotArea/SurgerySlidingFlexible.lean).
  The trial may depend on $n$ and there is no pointwise bound.
* In fact, if $R<b(c)$ and $B$ is fixed, at
  [arbitrarily late common horizons](MandelbrotArea/SurgerySlidingSimultaneous.lean)
  **every** trial satisfying the mean budget has $E_n(a)>R W_n$.

### Constructive estimates

For $S_m=\sum_{j<m}T^j$ the
[window identity](MandelbrotArea/SurgerySlidingWindow.lean) gives
$C_n(S_m1)=V_{m,n}$. Use $C_n(Ta)\le C_n(a)$ and
$S_m1=S_m(1+Ta-a)+a-T^m a$ to get
[the upper bound](MandelbrotArea/SurgerySlidingUniform.lean)
$V_{m,n}\le m E_n(a)+2C_n(a)$.
The [bounded trial](MandelbrotArea/SurgerySlidingTrial.lean)
$a^{(m)}=m^{-1}\sum_{j<m}S_j1$ has
[exact cost](MandelbrotArea/SurgerySlidingTrialCost.lean)
$E_n(a^{(m)})=V_{m,n}/m$.
This gives the limit by taking the infimum.

Replacing $a_i$ through $i<k$ by the exact derivative makes the
first $k$ errors zero. At $k$ the weighted norm of the mismatch
is bounded by the old accumulated error, so all
[later costs do not increase](MandelbrotArea/SurgerySlidingSplice.lean).
Consequently, for $R<b(c)$, even at one fixed length $m>0$ the ratio
$V_{m,n}/(mW_n)$ [exceeds](MandelbrotArea/SurgerySlidingRecurrent.lean)
$R$ arbitrarily late. The formula leaves open whether $b(c)$ vanishes
at every infinitely renormalizable parameter.

## A dual criterion on the tail of the orbit

For a complex sequence $a$ write
$$
 C_n(a)=\sum_{i\le n}|a_i|\,|d_i|,\qquad W_n=C_n(1),\qquad
 (Ta)_0=0,\quad (Ta)_{i+1}=2P_i a_i.
$$
For an infinitely renormalizable parameter, to obtain
[bounded approximation](#from-trace-bounds-to-bounded-approximate-derivatives)
it suffices to find, for each $\varepsilon>0$, a bounded $Y$ with
$C_n(1+TY-Y)\le\varepsilon W_n$ for **all sufficiently large** $n$.
The cutoff may depend on $\varepsilon$ and $Y$. The
[recovered estimate](MandelbrotArea/SurgeryFunctionalDuality.lean)
holds at every $n$, possibly for a different bounded sequence.

### Exact obstruction

Failure of bounded approximation is equivalent to existence of
$\delta>0$ and a complex linear functional $L$ on sequences such that
$$
 L(1)=1,\qquad L(Ta)=L(a)\quad\text{for bounded }a,
 \qquad \delta|L(a)|\le R
   \quad\text{if }R\ge0\text{ and eventually }C_n(a)\le R W_n.
$$
In one direction apply $L$ to the
[error](MandelbrotArea/SurgeryFunctionalResidual.lean) $1+TY-Y$.
In the other, [take](MandelbrotArea/SurgeryFunctionalLimit.lean)
a single ultrafilter limit of the normalized masked sums from the
[disjoint interval construction](#disjoint-intervals), testing the
summand at $i$ against $a_i$. This works on the
[subspace](MandelbrotArea/SurgeryFunctionalSpace.lean)
where $C_n(a)/W_n$ is eventually bounded. The
[linear extension](MandelbrotArea/SurgeryFunctionalLinear.lean)
outside this subspace is arbitrary and no bounds are claimed there.
Since $2P_i d_{i+1}=d_i$, changing $a$ to $Ta$ leaves just
[endpoint errors](MandelbrotArea/SurgeryFunctionalError.lean) for
bounded $a$, giving [invariance](MandelbrotArea/SurgeryFunctionalLaw.lean).

### Tests at several levels and times

Under failure one can choose this $L$ to give
[all return class masses and first moments](MandelbrotArea/SurgeryFunctionalFiber.lean)
$A_j,B_j$ below at once. Thus a finite linear combination of the
constant sequence, class indicators and class indicators times $P_i$
can be tested after independently applying arbitrary finite powers
of $T$ to the terms. Even different levels may be
[mixed](MandelbrotArea/SurgeryFunctionalCompute.lean).
The predicted value $z$ is the same linear combination of $1,A_j,B_j$
with the shifts omitted. For every finite list of such tests $a$
with nonzero predictions, there are
[arbitrarily late common horizons](MandelbrotArea/SurgeryFunctionalJoint.lean)
with $C_n(a)>\delta |z| W_n/2$ for every test in the list.
Indeed the estimates all hold along one ultrafilter.
It remains to exclude this obstruction or obtain coverage by another argument.

## Return classes and the first moment

Keep the notation below and write $M(u)=M_u(1)$.
For a level of period $q$ with primitive root $t$ put
$$
 A_j=\frac1q\sum_{k<q}M(t^k)t^{-kj},\qquad
 B_j=\frac1q\sum_{k<q}\frac{2cM(t^k)}{2-t^k}t^{-kj}.
$$
These [masses](MandelbrotArea/SurgeryFourierExtract.lean)
and [first moments](MandelbrotArea/SurgeryFourierLocation.lean)
are complex. In particular $B_j/A_j$ need not lie in the convex hull
of its orbit points. For each $j$ take any $z_j\in\mathbb C$ and
$r_j>0$ with $|P_i-z_j|\le r_j$ whenever $i\equiv j\bmod q$.

### The disk test

Assume `InfiniteReturns`. If the bounded approximation
[below](#from-trace-bounds-to-bounded-approximate-derivatives) fails,
[one constant](MandelbrotArea/SurgeryFourierDiffuse.lean) bounds
$$
 \sum_{j<q}\max\left(|A_j|,\frac{|B_j-z_j A_j|}{r_j}\right)
$$
over **all** levels and disk choices. More generally, for any
$a_j,b_j\in\mathbb C$ with $|a_j+b_j P_i|\le1$ on the corresponding
classes, $\sum_{j<q}|a_j A_j+b_j B_j|$ is
[uniformly bounded](MandelbrotArea/SurgeryFourierAffine.lean).
Every individual term tends to zero uniformly as $q\to\infty$.
The [disk version](MandelbrotArea/SurgeryFourierDisks.lean)
chooses either the constant function or $(P-z_j)/r_j$ on each class.
Unbounded disk sums give
[bounded approximation and clearance from earlier centers](MandelbrotArea/SurgeryFourierClearance.lean).
Whether the sums are unbounded is open here.

### Proof and compatibility

With the disjoint intervals and phase factors below, divide the
masked complex sum of $d_i$ in class $j$ by the total masked complex
sum $Z_0$. This [tends to](MandelbrotArea/SurgeryFourierNormalize.lean)
$A_j$ by Fourier inversion. Replacing $d_i$ in the numerator by
$P_i d_i$ gives the limit $B_j$. Indeed
$2(P_i-c)d_i=P_{i-1}d_{i-1}$ for $i>0$. Thus
$(2-u)\sum u^iP_i d_i-2c\sum u^id_i$ on an interval
[reduces to its endpoints](MandelbrotArea/SurgeryFourierMoment.lean).
Their total [error](MandelbrotArea/SurgeryFourierPosition.lean)
is $o(W_n)$ and $|Z_0|>\delta W_n$, giving the
[first moment transform](MandelbrotArea/SurgeryFourierPositionLimit.lean).
Apply the triangle inequality to the normalized sums on each class
before passing to the limit. The bound is $1/\delta$.
The [sparse residue estimate](MandelbrotArea/SurgerySparseResidue.lean)
gives the uniform decay.

Even without failure, $\sum A_j=1$ by
[Fourier inversion](MandelbrotArea/SurgeryFourierSum.lean),
$2B_{j+1}-B_j=2c A_{j+1}$
[cyclically](MandelbrotArea/SurgeryFourierRecurrence.lean), and
the masses [project exactly](MandelbrotArea/SurgeryFourierProject.lean)
by summation from any period to its divisors. Hence $\sum|A_j|$
is independent of the primitive root and increasing under refinement.
The estimates allow diffuse, bounded variation profiles.
They do not establish coverage.

## From trace bounds to bounded approximate derivatives

Let $c$ satisfy `InfiniteReturns` and let $R_q$ be the
[signed off-multiple trace](#a-signed-trace-test-for-cancellation).
Suppose $R_q$ stays bounded above along some sequence of level periods
tending to infinity. For every $\varepsilon>0$ there is a **single**
bounded sequence $(Y_i)$ such that
[simultaneously for all $n$](MandelbrotArea/SurgeryIntervalCoherent.lean)
$$
 |1-Y_0|+\sum_{i<n}|d_{i+1}|\,|2P_iY_i+1-Y_{i+1}|
       \le\varepsilon W_n.
$$
Thus at sufficiently small shielded returns $k$, for every $n\le k$,
$W_n\rho_n/|P_k|^2$ exceeds any preassigned constant. Here the
shielding constant is fixed and $\rho_n$ is the distance to centers
of period at most $n+1$.

### What failure would force

If the approximation fails, the
[mean square](MandelbrotArea/SurgeryIntervalEnergy.lean)
$q^{-1}\sum_{t^q=1}|M_t(1)|^2$ tends to zero along all levels. Hence
$R_q\to+\infty$ by Jensen's inequality, and the
[high-period distance product test](MandelbrotArea/SurgeryIntervalDistance.lean)
below holds for almost all the angles in the sense of proportions.
This implication needs no assumption about distances to centers.

### Disjoint intervals

Use the [interval criterion](MandelbrotArea/RimReturnPlaneIntervalsCriterion.lean).
Failure gives $\delta>0$ and
[sequences](MandelbrotArea/SurgeryIntervalFailure.lean) of horizons $n\to\infty$
and disjoint intervals $I=[a,b)\subset[0,n+1)$ for which
$$
 \sum_I\left|\sum_{i\in I} d_i\right|>\delta W_n,\qquad
 \sum_I(w_{a-1}+w_{b-1})=o(W_n),\qquad w_i=|d_i|,\quad w_{-1}=0 .
$$
Choose complex factors $\alpha_I$ of modulus at most one turning each
interval sum into its modulus. Replace each interval by $I-j$,
truncated at zero, keeping the same factors. Write $Z_j$ for the sum
of the resulting weighted interval sums. [Disjointness](MandelbrotArea/SurgeryIntervalVertex.lean)
gives $|Z_j|\le W_n$. The bound $w_{i-1}\le4w_i$ for $i\ge1$ gives
$$
 |Z_j-Z_0|\le 5^j\sum_I(w_{a-1}+w_{b-1}).
$$
For every fixed $t^q=1$ the sum with terms $t^i d_i$ instead of $d_i$
[equals](MandelbrotArea/SurgeryIntervalShift.lean)
$\sum_{j\ge0}[z^j]M_t(z)\,Z_j$. By
[dominated convergence](MandelbrotArea/SurgeryIntervalRotation.lean)
this is $M_t(1) Z_0+o(W_n)$.
[Parseval and the sparse residue estimate](MandelbrotArea/SurgeryIntervalAverage.lean)
apply because the coefficient of $t^i$ has modulus at most $w_i$.
This proves the stated decay.

The proof leaves the actual boundedness or divergence of $R_q$ open.
Exclusion of close centers alone would also leave the coverage problem open.

## Distances to roots and attachments

For an infinitely renormalizable $c$ let $q$ be any level period.
For $t^q=1$ let
$$
 u_p(t)=\sum_{D:\operatorname{per}(D)=p}
   \log\frac{|c-g_D(t^p)|}{|c-g_D(1)|},\qquad U(t)=\sum_p u_p(t).
$$
Here $g_D$ is the extended inverse multiplier of the attracting
component $D$, so $g_D(1)$ is its root. The numerator uses the
attachment at multiplier $t^p$ when $t^p\ne1$.
The terms with $q\mid p$ vanish. Lean proves
[absolute convergence by period](MandelbrotArea/SurgeryAttachmentRoots.lean)
and the identities
$$
 \boxed{\quad |M_t(1)|=e^{-U(t)},\qquad
       R_q=\frac1q\sum_{t^q=1} U(t).\quad}
$$
The [first](MandelbrotArea/SurgeryAttachmentPotential.lean) and
[second](MandelbrotArea/SurgeryAttachmentMean.lean) use the
[rotation and trace notation](#a-signed-trace-test-for-cancellation).

### Most roots of unity

Suppose $\delta>0$ and $|\sigma_n|>\delta W_n$ infinitely often.
Then [every angle](MandelbrotArea/SurgeryAttachmentIndividual.lean)
at every level satisfies $U(t)\ge\log\delta$. Furthermore
$$
 \frac1q\sum_{t^q=1}e^{-2U(t)}\longrightarrow0 .
$$
[Apply the modulated prefix bound](MandelbrotArea/SurgeryAttachmentSmall.lean)
at arbitrarily large such $n$ for each fixed large $q$. In particular
for each $R$ the [proportion](MandelbrotArea/SurgeryAttachmentDensity.lean)
with $U(t)\le R$ tends to zero.

If $W_n\rho_n/|P_n|^2$ stays bounded along infinitely many shielded
returns, such a $\delta$ exists. Fix **any** $m,R$ and $\varepsilon>0$.
For each sufficiently large level period $q$ discard at most
$\varepsilon q$ angles. For **every** remaining angle simultaneously,
[Lean proves](MandelbrotArea/SurgeryAttachmentTail.lean)
$$
 \prod_{m\le p<m+N}\prod_{D:\operatorname{per}(D)=p}
   \frac{|c-g_D(t^p)|}{|c-g_D(1)|}>e^R
$$
in logarithmic form, for all sufficiently large $N$ depending on the
level. Indeed the low periods have a uniform upper bound by compactness.

### Why grouping is valid

At each exact period the [finite product](MandelbrotArea/RadialSumChebyshevProduct.lean)
gives the ratio using the logarithms of $1-t^p/\lambda_p(z)$ at the
periodic points. Subtract before summing over periods. The difference
has a [summable majorant](MandelbrotArea/SurgeryAttachmentPieces.lean)
from the exact-period budget off multiples of $q$. This
[permits exchange](MandelbrotArea/SurgeryAttachmentReorder.lean) of
the power index with the period. It does not give absolute convergence
after splitting every individual component. No bound on the component
areas follows here from the distance products alone.

## A signed trace test for cancellation

For an infinitely renormalizable parameter $c$ put
$\sigma_n=\sum_{i=0}^n d_i$ and $W_n=\sum_{i=0}^n |d_i|$.
For every renormalization period $q$ set
$$
 R_q=\operatorname{Re}\sum_{q\nmid i}\frac{T_i}{i}.
$$
Each sum is absolutely convergent. Lean proves the following two statements.

* If the $R_q$ have a subsequence bounded above as $q\to\infty$, then
  [all prefixes cancel](MandelbrotArea/SurgeryRotationCancellation.lean),
  $\max_{i\le n}|\sigma_i|/W_n\to0$.
* Fix $B\ge1$. Write $\rho_n$ for the distance to the nearest center
  of period at most $n+1$. A time $n$ is shielded if the distance
  from $c$ to every preimage of zero of depth at most $n$ is at least
  $|P_n|^2/B$. If $W_n\rho_n/|P_n|^2$ stays bounded along infinitely
  many shielded times, then
  [$R_q\to+\infty$ along all levels](MandelbrotArea/SurgeryRotationRise.lean).
  This uses the [lower bound on an early prefix](MandelbrotArea/SurgeryRootFloorLogarithm.lean).

### Rotation of ordinary partial sums

Fix $t^q=1$ and let $S_n(t)=\sum_{i=0}^n t^i d_i$. Write
$$
 M_t(z)=\exp\left(\sum_{i\ge1}(t^i-1)\frac{T_i}{i}z^i\right).
$$
The [logarithm identity](#the-inverse-derivative-series) gives
$H_c(tz)=M_t(z)H_c(z)$ in the disk. The exponent has absolutely
summable coefficients. By the exponential expansion and
[convolution](MandelbrotArea/SurgeryRotationExponential.lean),
so does $M_t$. For each fixed $j$ the last $j$ terms have
absolute mass $o(W_n)$ by
[nonconcentration](Surgery.md#no-concentration-of-reciprocal-derivatives).
[Comparing coefficients](MandelbrotArea/SurgeryRotationCoefficients.lean)
and using [dominated convergence](MandelbrotArea/SurgeryRotationLoss.lean) gives
$$
 S_n(t)=M_t(1)\sigma_n+o(W_n).
$$
This requires no boundary value of $H_c$.

Let $\zeta$ be a primitive $q$th root of unity. Orthogonality gives
$$
 \frac1q\sum_{k<q}|S_n(\zeta^k)|^2
 =\sum_{j<q}\left|\sum_{\substack{i\le n\\i\equiv j\bmod q}} d_i\right|^2.
$$
By [sparsity](Surgery.md#sparse-times-and-whole-renormalization-pieces)
this is at most $\varepsilon W_n^2$ for all sufficiently large $q,n$.
Meanwhile the average logarithm of $|M_{\zeta^k}(1)|$ is
[$-R_q$](MandelbrotArea/SurgeryRotationTrace.lean), so the mean square
is [at least](MandelbrotArea/SurgeryRotationJensen.lean) $e^{-2R_q}$.
Combining the estimates gives, for every $\varepsilon>0$ and
every sufficiently large level period $q$,
$$
 e^{-2R_q}|\sigma_n|^2\le\varepsilon W_n^2\quad
 \text{for all sufficiently large }n.
$$
Here the [threshold for $n$](MandelbrotArea/SurgeryRotationUpper.lean)
can depend on $q$. This gives the first conclusion by monotonicity
and divergence of $W_n$. The trace test does not decide the behavior
of $R_q$ for all parameters or establish coverage.

## The exact-period identities

For parameters with repelling periodic points, [PeriodicTrace](MandelbrotArea/PeriodicTrace.lean)
and [PeriodicIndex](MandelbrotArea/PeriodicIndex.lean) give, for $n>0$,

$$
 T_n=\sum_{f^n(z)=z}\lambda_n(z)^{-1}
   =-\sum_{f^n(z)=z}\frac{1}{\lambda_n(z)(\lambda_n(z)-1)}.
$$

For the first equality use the preimage functions
$$
 F_i(z)=\sum_{f^i(x)=0}\frac1{2((f^i)'(x))^2(z-x)} .
$$
They satisfy $F_0(z)=1/(2z)$ and
$2z F_{i+1}(z)=F_i(f(z))-F_i(c)$ away from the poles.
The [resolvent identity](MandelbrotArea/PeriodicResolvent.lean) is
$\sum_{i=0}^n d_{n-i}F_i(z)=1/(f^{n+1})'(z)$.
For $i<m$ and $f^i(x)=0$, the logarithmic derivative of $f^m(z)-z$
at $x$ gives
$\sum_{f^m(w)=w}1/(w-x)=1/(P_{m-i-1}-x)$.
Summing the resulting triangular array gives the trace recursion
$\sum_{m=1}^n d_{n-m}T_m=nd_n$.
The second equality follows by interpolating the constant polynomial
on the roots of $f^n(z)-z$ to get $\sum_z1/(\lambda_n(z)-1)=0$.

For any $p,k\ge1$, let $C_p$ be the set of centers of exact period
$p$ and $g_a$ the inverse multiplier map at $a\in C_p$.
[`exact_trace`](MandelbrotArea/PowerExact.lean) separates *exact*
periods and all powers at once,

$$
 \boxed{\displaystyle
 B_{p,k}:=\sum_{\mathrm{per}(z)=p}\lambda_p(z)^{-k}
  =p\sum_{a\in C_p}[w^{k-1}]\,\frac{g'_a(w)}{c-g_a(w)}.}
$$

Here is how the proof deals with collisions of periodic points.

1. For the sum over all points fixed by $f^m$, continue the power
   traces analytically off a finite set by [local analytic labeling](MandelbrotArea/PowerRegular.lean).
   For the first power the identity with $T_m$ continues from the
   exterior, see [PowerContinuation](MandelbrotArea/PowerContinuation.lean).
2. For the $k$th power subtract the polar contributions in $T_{mk}$
   from centers of period dividing $m$. Away from $f^m(0)=0$ use the
   multiplier polynomial at multiplier zero to bound the trace
   locally. Near such a center $f^m$ has an attracting fixed point.
   Each additional fixed point of $f^{mk}$ outside the $f^m$ fixed
   set has multiplier of modulus at least one. Hence the difference
   from the first power trace for $mk$ is bounded by $2^{mk}$.
   See [PowerLocal](MandelbrotArea/PowerLocal.lean).
3. [Remove the singularities](MandelbrotArea/PowerRemoval.lean) and
   apply Liouville's theorem using decay at infinity. This gives the
   [formula for all fixed points](MandelbrotArea/PowerFormula.lean).
   Subtracting proper divisors gives the displayed identity.

## Concentration on multiples of return periods

[`mass_outside`](MandelbrotArea/PeriodicOutside.lean) proves that
for an open neighborhood $U$ of the closed critical orbit,

$$
 \sum_{n\ge1}\ \sum_{\substack{f^n(z)=z\\z\notin U}}
 |\lambda_n(z)|^{-2}<\infty .
$$

The proof packs disks. Near a Julia point off that orbit use inverse
branches over $B(z,R)$ fixing $z$, and put $s=R/|\lambda_n(z)|$.
For large $n$ the inverse contracts. Other fixed points of the same
iterate stay at least $s/4$ away. Find a small escaping disk of
radius $\delta R$ within $R/128$ of the fixed points under consideration.
The escape coordinate $v$ obeys $v(f(z))=v(z)^2$. Choose the disk
so $a<v<b<1$ there, with $b^2\le a$. Its inverse image contains
a [disk of radius $\delta s/64$](MandelbrotArea/PeriodicWindow.lean)
inside $B(z,s/16)$. For each $n$ these disks are disjoint by separation.
Across distinct $n$ they are disjoint by the height bands. Compactness
finishes the sum.

For a return of period $q$ use the [cyclic partition](HighPeriods.md)
to choose $U$ such that every orbit staying in $U$ and fixed by $f^n$
has $q\mid n$ and lies in the tower.
[PeriodicTube](MandelbrotArea/PeriodicTube.lean) and
[PeriodicVisits](MandelbrotArea/PeriodicVisits.lean) charge all other
orbits to a point outside $U$, with at most $n$ choices of the cyclic
starting point. Multipliers at such points eventually exceed two in
modulus. The second trace identity now gives
[`off_multiples`](MandelbrotArea/PeriodicRemainder.lean), and the same
summability with $Q_n$ in place of $|T_n|$.

In the other direction, [PeriodicCopies](MandelbrotArea/PeriodicCopies.lean)
shows there is an absolute $C$ such that every $|d_m|$ has arbitrarily
late copies $|d_n|>|d_m|/C$. Use [uniform returns](Packing.md) with
$P_i\to0$ and $|D_{i+1}|$ bounded, then
$D_{m+i+1}=D_{i+1}(f^m)'(c+P_i^2)$.
If $\sum_{j=1}^n|T_j|\le n/(1+C)$ eventually, the trace recursion
bounds $|d_n|$ by $1/(1+C)$ times its preceding maximum. That forces
the global maximum to occur in an initial segment and contradicts
the copies. Thus the mean of $|T_j|$ exceeds an absolute positive
threshold infinitely often.

[PeriodicRepeated](MandelbrotArea/PeriodicRepeated.lean) bounds the
absolute trace sum through $N$ by summing
$(|\lambda_p(z)|-1)^{-2}$ over points of exact periods $p\le N$.
If the prefix sum of $Q_p$ stayed below $uN$ eventually for small
$u\le 1/4$, all sufficiently late multipliers would have modulus
at least two, since an orbit contributes $p$ equal terms. This would
bound the last costs by $4Q_p$ in each late row, contradicting the
absolute trace bound for sufficiently small $u$.
See [PeriodicPressure](MandelbrotArea/PeriodicPressure.lean).

The terms off multiples of $q$ contribute $o(N)$ to either prefix
sum. Cauchy–Schwarz on the remaining $\lfloor N/q\rfloor$ terms and
arbitrarily large $q$ give [unbounded upper mean squares](MandelbrotArea/PeriodicSpikes.lean).
One can delete all centers below any fixed period by
[PeriodicCenters](MandelbrotArea/PeriodicCenters.lean). More precisely,
[PowerBudget](MandelbrotArea/PowerBudget.lean) proves

$$
 \sum_{n\ge1}\frac{1}{n}\sum_{\substack{p\mid n\\q\nmid p}}|B_{p,n/p}|<\infty .
$$

The terms with $n/p\ge2$ use a geometric series. For the first powers
subtract the repeats from the full trace. Hence
[PowerSpikes](MandelbrotArea/PowerSpikes.lean) permits deleting any set
of periods disjoint from $q\mathbb N$. The repeated appearances of a
single center in different rows matter. This proves no lower bound yet
on the number of distinct nearby components.

## The inverse derivative series

The [cubic bound](Cubic.md) makes $H_c$ analytic on the unit disk.
[DiskDeterminant](MandelbrotArea/DiskDeterminant.lean) proves it
has no zeros there. A zero $t$ would make the summable pole series
$Q(z)=\sum_{i\ge0}d_it^i/(z-P_i)$ satisfy

$$
 t(Q(z)+Q(-z))=(2z)^2Q(f(z)).
$$

The transfer inequality on the exterior forces silence there, incompatible
with the atom at $c$ on the Julia set. The same mechanism gives the
[summable transversality theorem](MandelbrotArea/SummableTransversality.lean)
at $t=1$ when the reciprocal derivatives are absolutely summable.

[TraceLogarithm](MandelbrotArea/TraceLogarithm.lean) proves
$\log H_c(t)=\sum_{n\ge1}T_nt^n/n$, normalized by $\log H_c(0)=0$.
For $\omega^q=1$ the difference of the logarithms at $\omega t$ and
$t$ is bounded by $2\sum_{q\nmid n}|T_n|/n$.
[CircleEnergy](MandelbrotArea/CircleEnergy.lean) uses finite Fourier
orthogonality and the frequent lower bounds on $|d_n|$ to prove that
$\max_{|t|=r}|H_c(t)|\to\infty$. Choose a sufficiently large **fixed**
return period so rotations by its roots of unity can move every point
into a prescribed arc. The bound on the logarithms transfers this growth
to that arc. [DeterminantBoundary](MandelbrotArea/DeterminantBoundary.lean)
rules out a continuous extension through any boundary point.
The function $H_c$ differs from both the area generating function $F$
and the Lambert combination $B$ in the radial sum.
