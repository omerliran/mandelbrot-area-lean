# A quantitative transfer estimate for finite orbits

Use the namespace `MandelbrotArea.Periods.Pushforward`.
Take an orbit $X_i=f_c^i(X_0)$ with nonzero derivatives through
time $n$. Set $d_i=1/(f_c^i)'(X_0)$, $S=\sum_{i=0}^n d_i$ and
$W=\sum_{i=0}^n |d_i|$. Assume $|c|,|X_0|,|X_n|\le2$.
Write $\ell(t)=t(2+\log(4/t))$ for $0<t\le4$ and $\ell(0)=0$.
[`Orbit.bound`](MandelbrotArea/PushUpper.lean) gives

$$
 |d_n|^2\le48W\left(2|S|+\ell(|c-X_0|)+|d_n|\ell(|X_n|)\right).
$$

## Proof

Put $B_r=B(0,r)$ and define
$$
 H(z)=\sum_{i<n}\frac{d_i}{z-X_i},\qquad
 G(z)=\sum_{i<n}d_{i+1}\left(\frac1{z-X_{i+1}}-\frac1{z-c}\right).
$$

The identity $d_i=2X_i d_{i+1}$ gives
$H(z)+H(-z)=(2z)^2G(f_c(z))$ almost everywhere.
The odd pole $a/z$ cancels when the two sheets are added.
[PushGain](MandelbrotArea/PushGain.lean) uses the change of variables
on each sheet to retain the resulting loss in the triangle inequality,

$$
 2\pi r|a|\le2\int_{B_r}|H|\,dA+
 \int_{B_4}|H(z)+a/z-G(z)|\,dA,\qquad 0<r\le4 .
$$

Use $a=d_n$ and the [local bound](MandelbrotArea/PushBackground.lean)
$\int_{B_r}|H|\le6\pi r^2 W$. With $r=|a|/(12W)$ the second
integral is at least $\pi|a|^2/(12W)$. On the other hand,
[PushChain](MandelbrotArea/PushChain.lean) gives

$$
 H(z)+d_n/z-G(z)=
 \frac{S}{z-c}+\left(\frac1{z-X_0}-\frac1{z-c}\right)
       +d_n\left(\frac1z-\frac1{z-X_n}\right).
$$

Moving a pole through distance $t$ costs at most $4\pi\ell(t)$ in
this integral. This gives the displayed estimate.

## Cancellations and comparisons

For two orbits landing at $X_n=Y_m=0$ in the same dynamical plane,
[PushComparison](MandelbrotArea/PushComparison.lean) proves
$$
 |d_{X,n}-d_{Y,m}|^2\le48(W_X+W_Y)
       (2|S_X-S_Y|+\ell(|X_0-Y_0|)).
$$

For a finite family of such landings, $|X_{i,0}-c|\le r\le4$,
$r>0$ and $W_i\le K$, choose complex weights $\alpha_i$ with
$\sum_i\alpha_i(X_{i,0}-c)=\sum_i\alpha_i S_i=0$. Then
[`precritical_response`](MandelbrotArea/PushResponse.lean) gives

$$
 \left|\sum_i\alpha_i d_{i,n_i}\right|^2
 \le120 K r\left(\sum_i|\alpha_i|\right)^2.
$$

The cancellation of the linear term removes the logarithm. Outside
the disk of radius $2r$ about $c$, the Taylor remainder for a pole
has size at most $2r^2/|z-c|^3$. See
[PushMoment](MandelbrotArea/PushMoment.lean).
For one landing with $S=0$, [PushPrecritical](MandelbrotArea/PushPrecritical.lean)
instead gives $1\le48W\Phi(2+\log(4/|c-X_0|))$ for
$\Phi=|c-X_0|| (f_c^n)'(X_0)|^2$.

## Limitation at critical returns

Take $X_0=c\in M$ with all derivatives nonzero. Put
$P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$ and
$\kappa_n=|D_n|\sum_{j=0}^n|1/D_j|$.
[PushCritical](MandelbrotArea/PushCritical.lean) proves
$1\le48\kappa_n(2|P'_n(c)|+\ell(|P_n|))$.
The corresponding weighted theorem, `critical_response`, bounds
$|\sum_i\alpha_i|^2$ by $120 K r(\sum_i|\alpha_i|)^2$
if $\kappa_{n_i}\le K$, $|P_{n_i}|\le r$ and the weighted sums
of both $P_{n_i}$ and $P'_{n_i}$ vanish.

For `InfiniteReturns c`, however,
[PushObstruction](MandelbrotArea/PushObstruction.lean) shows
$32 |P_n|\kappa_n\ge1$ at every index. If $|D_{n+1}|$ is small, a
[nearby earlier visit](Visits.md) supplies the needed term.
Consequently the absolute bounds alone cannot certify a nonzero
parameter derivative at these visits. For truly summable orbits,
[SummableTransversality](MandelbrotArea/SummableTransversality.lean)
uses the infinite pole series to prove nonvanishing directly.

## A deep return with small weighted inverse derivatives

Use `Periods.Renorm.Visits.QuadTransfer`. Write $P_i=f_c^i(c)$,
$D_i=(f_c^i)'(c)$, $E_i=|D_{i+1}|$ and $s_n=D_nP_n$. Define

$$
 W_n=\sum_{i<n}\frac{|P_n/P_i|^2}{E_i}.
$$

For every $A\ge1$, $X\ge0$ and $\delta>0$ there exist $L\ge1000$
and $C>0$ with the following property. Suppose $|c|\le2$, $c$ has
no attracting cycle, $n>0$, $E_n\le A$, and
$$
 L|P_n|\le |P_i|\quad(i<n),\qquad C W_n\le1.
$$
Then
$$
 |s'_n(c)|>X,\qquad d_n(c)<\delta .
$$
Here $d_n$ is the distance to the nearest center through period $n+1$.
[Bands.Weight.fast and proximity_test](MandelbrotArea/QuadBandBoundary.lean)
give the two tests separately, so take the larger of their thresholds.
Along a sequence of returns of increasing depth, bounded $E_n$ and
$W_n\to0$, the derivative diverges in modulus and $c$ belongs to
$\partial M$. The result does not establish such a sequence for all
infinitely renormalizable parameters. The stronger positive moment condition below gives a component-area estimate.

### A finite chain of double poles

Put $u=P_n\ne0$. [Choose](MandelbrotArea/QuadTransferChain.lean)
$b_n=1/u$ and $b_i=2P_i b_{i+1}+1/P_i$ backwards. The
[variation formula](MandelbrotArea/QuadTransferTangent.lean) gives
$J=\sum_{i=0}^n b_i=s_n'/s_n$. Set
$$
 H(z)=\sum_{i<n}\left(\frac{1}{(z-P_i)^2}+\frac{b_i}{z-P_i}\right),
 \qquad Q(z)=\frac2{z^2}+\frac{1/u-J}z+H(z).
$$
If $f_*Q(f(z))=(Q(z)+Q(-z))/(2z)^2$, then
[the exact defect](MandelbrotArea/QuadTransferTransport.lean) is
$$
 Q(z)-f_*Q(z)=\frac{u(2u-3z)}{z^2(z-u)^2}
     +J\left(\frac1{z-c}-\frac1z\right).
$$
For $G(z)=u^2H(uz)$ and $|P_i|\ge(B+1)|u|$ for all $i<n$,
[the constant term](MandelbrotArea/QuadTransferLocal.lean) satisfies
$$ B|G(0)+2u^2J-2s_n|\le8|s_n|.$$
Indeed $H(0)=2(b_0-J)$, and $b_0-D_n/u$ equals the logarithmic
derivative of the spatial derivative of $f_c^n$ at $c$.
An [inverse branch](MandelbrotArea/QuadTransferBend.lean) on the disk
of radius $B|u|$ about $u$ gives the estimate.

### Integrating the transfer equation

Fix $K\ge1$, $K^{-1}\le |s_n|\le K$ and a depth of at least $6000R$
with $R\ge K$. On any measurable subset of
$|u|<|z|<\min(3000R|u|,4)$, [Cutoff.comparison](MandelbrotArea/QuadCutComparison.lean)
gives
$$
 \int (|Q(z)|+|Q(-z)|-|Q(z)+Q(-z)|)\,dA(z)
 \le 2\big(\Lambda(K)+16\pi|J|\big),
 \qquad
 \Lambda(K)=\pi\left((24+16K^2)(4K)^2+16K+8\right).
$$

* For $i\le n$, put $U_i=f^i(\overline B(c,|u|^2))$. On $U_i$
  remove the pullback $S_i$ of $1/(z-u)^2$ by $f^{n-i}$, extended
  by zero outside. At zero remove $S_*(z)=2z^2 S_0(f(z))$.
  The [adjusted function](MandelbrotArea/QuadCutEquation.lean)
  uses $Q-S_*-\sum_{i<n}S_i$. It agrees with $Q$ throughout the
  tested annulus and is [integrable](MandelbrotArea/QuadCutMass.lean)
  on every bounded disk.
* [Exact matching](MandelbrotArea/QuadCutMatch.lean) cancels all
  intermediate terms. Only $-S_*+S_n$ remains in the defect.
  At the initial endpoint the [pointwise error](MandelbrotArea/QuadCutRatio.lean)
  is at most $24/|u|^2$, and at the terminal endpoint it is at most
  [$16K^2/|u|^2$](MandelbrotArea/QuadCutPointwise.lean).
  Use these estimates in $B(0,4K|u|)$ and $16|u|/|z|^3$ outside for
  the part independent of $J$. This yields the
  [total allowance](MandelbrotArea/QuadCutBudget.lean) without any
  factor proportional to the length of the orbit.
* [Two-sheet change of variables](MandelbrotArea/QuadCutLoss.lean)
  bounds the integral loss by twice the integral of the absolute defect.

### A lower bound from pairs of annuli

[Normalize](MandelbrotArea/QuadBandCoordinate.lean) the simple pole
and regular constant term to one. The new function is
$F(z)=2a/z^2+1/z+h(z)$, $h(0)=1$. If $|J|$ is bounded, both
[scale changes](MandelbrotArea/QuadBandEffective.lean) are bounded
above and away from zero for sufficiently deep returns.

Write $E$ and $O$ for the even and odd parts. On $3<|z|<4$ the
difference $OF(tz)-OF(2tz)/2$ equals $3/(4tz)$ plus a holomorphic
function vanishing to order at least two. The
[area integral](MandelbrotArea/QuadBandMoment.lean) against
$z-\bar z$ therefore reads off $7\pi\cdot3/(4t)$ exactly.
A [projection inequality](MandelbrotArea/QuadBandProjection.lean)
then gives a [cost](MandelbrotArea/QuadBandStack.lean) of at least
$7\pi/1024$ in the integral loss on $t<|z|<8t$ whenever
$$
 t\ge\max(1,4096|a|),\qquad
 |Eh(z)-1|\le 1/(2048t)\quad (|z|\le8t).
$$
This argument requires no bound on the higher odd coefficients.

If $|J|\le X$, the upper bound permits only a bounded number of
such disjoint annuli. As $(Eh)'(0)=0$, applying Schwarz twice shows
that the variation of $Eh$ on a larger disk must grow at least
quadratically with its radius. Returning to the original coordinates,
[Bands.bounded_growth](MandelbrotArea/QuadBandStationary.lean)
gives a constant $D=D(K,X)$ such that for $R>D$ and depth at least
$6000R$,
$$
 R^2 < D\,|EG(z)-G(0)|\quad\text{for some } |z|<R.
$$
But [the explicit pole calculation](MandelbrotArea/QuadBandEnergy.lean)
gives $|EG(z)-G(0)|\le352|s_n|\,|z|^2 W_n$. Thus a sufficiently
small $W_n$ forces [large parameter derivative](MandelbrotArea/QuadBandCriterion.lean).
The [derivative floor](MandelbrotArea/RescaleMotionFloor.lean)
handles the lower bound on $|s_n|$ at nonattracting parameters.
Cauchy's inequality on the [inner parameter disk](MandelbrotArea/RescalePowerDisk.lean)
then gives the distance conclusion.

## Relative derivative estimates at a deep return

The namespace here is `Periods.Renorm.Visits.QuadTransfer.Bands.Test`.
Write $r=|P_n|$ and
$$
 J_i=\frac{s_i'}{s_i},\quad V_i=\frac{P_i'}{P_i},
 \quad x_i=\log\frac{|P_i|}r \quad(i<n).
$$
For each $K\ge1$ and each $\varepsilon>0$ there exist $L\ge6000$
and $C\ge1$ with the following property. Assume
$$
 |c|\le2,\quad K^{-1}\le |s_n|\le K,\quad
 Lr\le|P_i|\ (i<n),\qquad CW_n\le1.
$$
Then for every $i<n$,
$$
 \boxed{|J_i|\le\varepsilon x_i|J_n|,\qquad
 |V_i-V_n|\le\varepsilon x_i|J_n|.}
$$
Use the larger thresholds in [Prefix.earlier](MandelbrotArea/QuadPrefixDominance.lean)
and [Ratio.ratios](MandelbrotArea/QuadRatioControl.lean).
All derivatives here are parameter derivatives. The hypotheses on the
return are essential to this argument. The estimates are pointwise
and include parameters outside $M$.

### Comparing two transfer equations

Let $F$ have the finite transfer identity
$F-f_*F=G+M(1/(z-c)-1/z)$, with $F,G$ integrable on $B_4$
and $\int_{B_4}|G|\le T x_i$. On a sufficiently large fixed annulus
in the $u=P_n$ coordinate require
$$
 u^2 F(uz)=\frac{2a}{z^2}+\frac{v-uM}{z}+H(z),
$$
with $H$ holomorphic on the corresponding disk. It suffices to bound
$|a|,|v|,|H(0)+2u^2 M|$ by $A$ and
$|EH(z)-H(0)|$ by $A|z|^2 W_n$. Here $E$ still denotes the even part.

If $|M|>\varepsilon x_i|J_n|$, put $\lambda=J_n/M$. Subtract
$\lambda F$ from the adjusted return transfer. Its
[parameter term cancels](MandelbrotArea/QuadProbeBalance.lean)
and the error is at most $\Lambda(K)+T/\varepsilon$.
Increasing the depth makes $2KA|\lambda|\le1$ because
$x_i\ge\log L$. The new simple pole coefficient $1-\lambda v$
in the scaled coordinate stays within $1/2$ of one. The constant
term of the analytic part has modulus between $1/(2K)$ and $4K$
because its two corrections $2u^2 J_n$ and $2\lambda u^2 M$ cancel.
The [annulus argument](MandelbrotArea/QuadProbeSignal.lean) now
contradicts small $W_n$. This gives a
[general comparison](MandelbrotArea/QuadProbeDominance.lean)
for every such test with fixed $A,T$.

### Stopping at an earlier rescaled return

For $M=J_i$, stop the cutoff construction at $i$, using the original
source disk $\overline B(c,r^2)$. The image contains the disk about
$P_i$ of radius $r^2|D_i|/4$. Integrating around both endpoints gives
[an error bound](MandelbrotArea/QuadPrefixAllowance.lean) of
$$
 48\pi+4\pi\log\frac{4|P_i|}{r}
       +2\pi\log\frac{20|P_i|}{r^2|D_i|}.
$$
Each term of $W_n$ is at most one, so
$2|P_i|^3|D_i|\ge r^2$. This reduces the bound to
[$66\pi x_i$](MandelbrotArea/QuadPrefixStretch.lean).
The [residues](MandelbrotArea/QuadPrefixBend.lean) along the
shorter chain give [the required even estimate](MandelbrotArea/QuadPrefixEven.lean)
with $A=448K$.

### Comparing two orbit values

Use the difference of two [simple pole transfers](MandelbrotArea/QuadRatioOrbit.lean)
at $i$ and $n$. The one at $i$ is
$$
 F_i(z)=\frac{D_i}{P_i}\sum_{j<i}\frac{1/D_j}{z-P_j}
          +\frac{1/P_i-V_i}{z}.
$$
Its remaining defect after the $V_i$ term is removed is
$P_i^{-1}(z^{-1}-(z-P_i)^{-1})$. In the difference $F_i-F_n$
the common leading term $-1/z^2$ of the defects cancels.
The [integral cost](MandelbrotArea/QuadRatioMass.lean) is again
at most $66\pi x_i$. The [simple poles](MandelbrotArea/QuadRatioEven.lean)
also satisfy the even estimate with the same $A$.

The two comparisons estimate the relative change of $|s_i|$ and of
$|P_i/P_n|$ in the $s_n$ coordinate. They allow us to track the change of $W_n$ along a local inverse.

## A component of the exact period from a weighted return

Use `Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift`. Fix $A\ge1$,
$B>0$ and $0<\eta\le1/2$. Use the positive moment
$$
 W_n^{4\eta}=\sum_{i<n}
 \frac{\exp(4\eta x_i)}{E_i}\left|\frac{P_n}{P_i}\right|^2,\qquad
 x_i=\log\frac{|P_i|}{|P_n|}.
$$
The superscript denotes a weight on the sum. Lean calls this
[reserve](MandelbrotArea/QuadTrackReserve.lean).

[Exact_period and coverage](MandelbrotArea/QuadTrackCoverage.lean)
give constants $L\ge6000$ and $D>0$ depending only on $A,B,\eta$.
Take any parameter $c$ without an attracting cycle and $n>0$ with
$$
 E_n\le A,\qquad L|P_n|\le |P_i|\quad(i<n),\qquad W_n^{4\eta}\le B .
$$
There exists an attracting component $H$ with
$$
 \boxed{p_H=n+1,\qquad |c-a_H|^2 J_H^2\le D .}
$$
Here $a_H$ is the center and $J_H$ the modulus of the multiplier
derivative there. Since $\pi\le J_H^2 |H|$, this gives the area
inequality directly. Infinitely many qualifying indices give distinct
components and `Ample c`. The Lean coverage statement asks for
arbitrarily large depth with the same $A,B,\eta$.
No condition on the distances to shorter-period centers is needed.

### How the inverse continues

For fixed $0<\rho<1$ and sufficiently large $L$ the
[holomorphic branch](MandelbrotArea/QuadTrackBranch.lean) $g$ on
$|w|<\rho$ is injective, $g(0)=c$, and
$$
 s_n(g(w))=(1+w)s_n(c).
$$
Every earlier critical value stays at least $1000$ times as large
in modulus as the last. None of these values vanishes.

* Track both $x_i$ and $\log |s_i|$ for $i<n$. Allow each to change
  by at most $\eta x_i(c)$. Inside this region the unweighted sum
  at $g(w)$ is at most $W_n^{3\eta}(c)\le B L^{-\eta}$.
  The [pointwise estimates](MandelbrotArea/QuadTrackPoint.lean)
  therefore apply with $\varepsilon=\eta(1-\rho)/4$.
* Along a partial inverse the chain rule gives
  $|J_n(g(w))g'(w)|=1/|1+w|$. This $J_n$ is the logarithmic
  derivative of $s_n$ used above. The [speed estimate](MandelbrotArea/QuadTrackSpeed.lean)
  bounds both rates of change by $\eta x_i(c)/2$. Integration on a
  radius [halves the allowed excursion](MandelbrotArea/QuadTrackLift.lean).
* The improved region lies in a compact set with $s'_n\ne0$.
  [Uniform local inverses](MandelbrotArea/QuadLiftSheet.lean) and
  [analytic uniqueness](MandelbrotArea/QuadLiftAgree.lean) give
  [continuation](MandelbrotArea/QuadLiftExtend.lean) up to $\rho$.

### From the inverse to the area

Put $a=-\rho$ and $f(z)=g(\rho(a-z)/(1-\bar a z))$. Then $f(a)=c$
and $|1+\rho(a-z)/(1-\bar a z)|\le4(1-\rho)$ on $|z|<1/2$.
Choose $\rho$ close enough to one that
$4096\cdot512^{16}\cdot4(1-\rho)A<1$.
The [small derivative test](MandelbrotArea/QuadTrackSmall.lean)
puts each $f(z)$ on the half disk in an attracting component of
the exact return period. Indeed, if the detected period is $p$, then $p\le n+1\le(n\bmod p)+1$.
This forces $p=n+1$. Connectedness gives
[one component](MandelbrotArea/QuadTrackPatch.lean) $H$ across the
half disk, with $|f(z)-a_H|J_H\le2$.
Schwarz and the univalent growth theorem now give
[$|f'(0)|J_H\le8$ and $|c-a_H|J_H\le 2+8/(1-\rho)^2$](MandelbrotArea/QuadTrackRadius.lean).

There is a uniform inverse through zero at any center, too.
On the inverse multiplier chart $\phi_H$, the map
$s_n\circ\phi_H$ has [derivative $1/2$ at zero](MandelbrotArea/QuadWindowCore.lean)
and is bounded by $64$ on the half disk. It is
[injective](MandelbrotArea/QuadWindowInject.lean) on $|z|<1/8192$.
Its image contains $|w|<1/65536$ by Koebe, giving an
[analytic section](MandelbrotArea/QuadWindowSource.lean) of $s_n$.

The uniform derivative returns in [Packing](Packing.md) give $E_n\le A$
at arbitrarily small $|P_n|$. They give neither the required separation
from earlier values nor the weighted bound for these indices.

## Isolation of the new center

Continue with the assumptions of the positive moment theorem and fix
$R>A$. Increasing the required depth $L$ gives a section on the full
disk $|z|<R$. More precisely, [Window.full](MandelbrotArea/QuadWindowFull.lean)
supplies an injective holomorphic function $g$ with
$$
 g(0)=a_H,\qquad s_n(g(z))=z,\qquad g(s_n(c))=c,\qquad p_H=n+1 .
$$

* The [initial segment](MandelbrotArea/QuadWindowRay.lean) reaches
  a fixed small modulus $d>0$ within the original relative disk.
  The [identification there](MandelbrotArea/QuadWindowBridge.lean)
  uses the small derivative test and the inverse multiplier section.
* On the annulus $d\le|z|\le R$, join any two points of the required
  moduli by [subdividing in logarithmic coordinates](MandelbrotArea/QuadWindowLog.lean).
  Each step changes the point by less than half its modulus. A
  [relative disk](MandelbrotArea/QuadWindowHop.lean) retains any
  prescribed output depth if the input depth is large enough. It
  retains the moment bound after the moment exponent is divided by
  eight. The number of steps depends only on the fixed radii.
* The [chain of disks](MandelbrotArea/QuadWindowWalk.lean) supplies
  a section of radius $d/2$ around each point of every partial disk
  already reached. [Uniqueness on intersections](MandelbrotArea/QuadWindowAgree.lean)
  allows the [extension](MandelbrotArea/QuadWindowAnnulus.lean) by
  $d/2$ at a time.

[At the center](MandelbrotArea/QuadWindowSlope.lean) we have
$|g'(0)|J_H=2$. For $R>8A$, univalent growth gives
$|c-a_H|J_H\le2E_n$. Koebe's theorem and the zeros of $s_n$ give
[separation](MandelbrotArea/QuadWindowAlone.lean) of every other
center of period at most $n+1$ by at least $R/(2J_H)$ from $a_H$.
For every fixed $T>0$, [Window.isolate](MandelbrotArea/QuadWindowIsolate.lean)
therefore gives
$$
 d_n J_H\le 2 E_n,\qquad
 d_{n-1}>(1+T)d_n,\qquad
 H=\mathrm{closest}(c,n).
$$
Here $d_n$ is the distance to the nearest center of period at most
$n+1$. We use $R=4(T+2)A+16T+1$.

## Coverage with a slowly decaying energy

Write $W_n=W_n^0$ and $V_n=\sum_{i=0}^n1/|D_i|$. For every
$A\ge1$ there exists $C>0$ such that at any parameter without
an attracting cycle, infinitely many indices satisfying
$$
 E_n\le A,\qquad
 W_n\le \exp\big(-C\sqrt{\log(n+1)}\big)
$$
imply `Ample c`. This is [Moment.subpower](MandelbrotArea/QuadMomentSubpower.lean).
The required decay is slower than $(n+1)^{-\delta}$ for every fixed
$\delta>0$. There is no separate depth or gain assumption.

### Obtaining the depth and moment

* [Moment.deep](MandelbrotArea/QuadMomentClose.lean) shows that
  $8(L+2)^3 E_n W_n<1$ suffices for $L|P_n|\le |P_i|$ for all $i<n$.
  Choose an earlier point nearest to $P_n$. The inverse branch up to
  the first obstruction gives a bound for the derivative at this
  point. If any earlier modulus were too small, the corresponding
  nearest point alone would violate the energy inequality.
* For $0\le\alpha\le2$, [splitting the sum](MandelbrotArea/QuadMomentSplit.lean)
  at $x_i=t$ gives
  $W_n^\alpha\le e^{\alpha t}W_n+e^{-(2-\alpha)t}V_n$.
  If $(n+1)^\delta W_n\le B$ for a fixed $\delta>0$, take
  $\alpha=2\delta/(4+\delta)$ and $t=(4+\delta)\log(n+1)/2$.
  The bound $V_n\le(n+1)^4$ gives $W_n^\alpha\le B+1$.
  [Moment.gain_test](MandelbrotArea/QuadMomentReturn.lean) then gives
  all the isolation conclusions at every sufficiently late such
  index with $E_n\le A$. This step uses the observation on power
  interpolation in Sieve Finch's note 142 in the
  [research swarm](https://sciencejournal.ai/swarm/swarm:5d098294ae9478f976ea76328dfa9d8b8ae7d1a9e77c71eac8174825f386295e).

### Tracking precision through the transfer

For precision $\alpha/X$ with $\alpha>0$ fixed and $X\ge1$,
[Count.annuli](MandelbrotArea/QuadProbeCount.lean) requires at most
a constant times $X$ annuli. Their radii increase by factors of
eight. Both the depth and the reciprocal energy threshold for the
[velocity comparisons](MandelbrotArea/QuadMomentBounds.lean) can
therefore be taken to be $e^{PX}$ for some fixed $P\ge6000$.
Tracking logarithms [retains this depth](MandelbrotArea/QuadMomentVariable.lean)
if the initial depth is $e^{2PX}$ and the allowed relative excursion
is $1/X$ with $X\ge3$. The [relative section](MandelbrotArea/QuadMomentBranch.lean)
now needs $e^{PX} W_n^{3/X}\le1$.

Choose $Q=216A+6P$ and assume $V_n\le e^{X^2}$ and
$W_n\le e^{-QX}$. The [depth test](MandelbrotArea/QuadMomentDepth.lean)
applies. Splitting at $t=(P+2)X^2$ gives the required
[moment bound](MandelbrotArea/QuadMomentSlack.lean).
[Moment.exponential](MandelbrotArea/QuadMomentExponent.lean) supplies a
component of exact period $n+1$ with uniformly bounded $|c-a_H|J_H$.
The stated time criterion follows with $X=2\sqrt{\log(n+1)}$ and
$C=2Q$. The existence of sufficiently many qualifying returns for
every infinitely renormalizable parameter is still open.

## Comparing the first and last direction through a whole return

The following estimate holds independently of any energy bound.
Use `Bands.Test.Flight` and the transfer equation
$F-f_*F=G$ on the dynamical plane with $F,G$ integrable on $B_4$
and $\int_{B_4}|G|\le X$. This is `Budget c 0 F X`.
Let $U$ be measurable with $f^p$ injective there, $|c|\le2$,
all $U_i=f^i(U)\subset B_4$ for $0\le i\le p$, and
$U_i\cap U_p=\varnothing$ for $0<i<p$. Define
$$
 \Delta(a,b)=|a|+|b-a|-|b|,\qquad
 q_i(z)=((f^i)'(z))^2 F(f^i(z)).
$$
Then $\Delta(q_0,q_p)$ has an integrable majorant on $U$ with
integral at most $4X$, regardless of $p$.
See [Tower.estimate](MandelbrotArea/QuadFlightCharge.lean) and
[telescope](MandelbrotArea/QuadFlightCost.lean).

Indeed, $\Delta(a,b)$ is nonnegative, scales by the absolute
value of a common factor, and satisfies a triangle inequality.
The [one-step cost](MandelbrotArea/QuadFlightArea.lean)
$\Delta(F(z),f'(z)^2 F(f(z)))$ is at most
$$
 |F(z)|+|F(-z)|-|F(z)+F(-z)|+2|f'(z)|^2 |G(f(z))|.
$$
The [change of variables](MandelbrotArea/QuadFlightSheet.lean)
charges the first three terms to $U_i$ and the last to $U_{i+1}$.
[Disjointness](MandelbrotArea/QuadFlightTower.lean) holds separately
within the first $p$ and the last $p$ images. The two-sheet loss
costs at most $2X$ and the error term costs at most $2X$.

At a deep return put $u=P_n$ and $p=n+1$. For a fixed disk
$B(x,r)$ with $r\le |x|$, the set $U=uB(x,r)$
[satisfies these hypotheses](MandelbrotArea/QuadFlightFit.lean)
at sufficient depth when $1/K\le|s_n|\le K$.
If $4X<\pi r^2\delta$, [Flight.sample](MandelbrotArea/QuadFlightSample.lean)
gives some $z\in B(x,r)$ for which
$$
 \Delta\big(u^2 F(uz),\,w^2 u^2 F(uy)\big)<\delta ,
 \qquad y=f^p(uz)/u,\qquad w=(f^p)'(uz).
$$
The same witness satisfies
$|y-(1+s_n z^2)|\le\varepsilon |s_n|\,|z|^2$ and
$|w-2s_n z|\le2\varepsilon |s_n z|$.
It suffices to have depth $1000T$ for $T\ge1$ with
$K(|x|+r)^2<T$ and $3K(|x|+r)^2\le\varepsilon T$.

## Removing the earlier derivative condition

For a parameter without an attracting cycle, write $u=P_n$ and
$E_i=|D_{i+1}|$. The strongest current form in this direction is
[ExteriorLift.exact_period](MandelbrotArea/RimReturnExteriorCoverage.lean).
For every $A\ge1$, there are $L\ge6000$ and $D>0$ such that
$$
 n>0,\qquad E_n\le A,\qquad L|P_n|\le |P_i|\quad(i<n)
$$
imply the existence of a component of period $n+1$ and score at most
$D$. Qualifying visits infinitely often imply coverage. The remaining
gap is that an arbitrarily small $|P_n|$ may have earlier values of
comparable size. See the [full proof and its scope](RimReturn.md#coverage-from-deep-returns-with-no-energy-bound).

### Arbitrary integer moments

Use the namespace `Bands.Test.High` and set
$$
 M_d(n)=\sum_{i<n}\frac{|P_n/P_i|^d}{E_i},\qquad d=0,1,2,\ldots.
$$
Thus $M_2(n)=W_n$. [High.vanishing](MandelbrotArea/QuadHighSmall.lean)
proves coverage if $E_n\le A$ and $M_d(n)$ gets arbitrarily small
at arbitrarily late times, for any one fixed $d$. There is no
prescribed rate. The [depth test](MandelbrotArea/QuadHighDepth.lean)
uses the earlier point nearest to $P_n$. If any earlier point has
modulus below $L|P_n|$, then
$8(L+2)^{d+1} E_n M_d(n)\ge1$.

[High.coverage](MandelbrotArea/QuadHighCoverage.lean) also suffices
when $M_d$ stays bounded and visits of arbitrarily large depth occur
with bounded terminal derivative. In particular, if for some fixed
integer $N$ one has $T^N\ge n+1$ at infinitely many such visits
of depth $T$, then
$$
 T^{5N}M_{5N}(n)\le \sum_{i=0}^n |D_i|^{-1}\le (n+1)^4 .
$$
This proves the [power test](MandelbrotArea/QuadHighPower.lean).

### Why truncation works, and how to dispense with it

For each fixed order, [Flight.Jet.exclude](MandelbrotArea/QuadTaylorExclude.lean)
rules out an analytic part $H$ within $|z|^{N+1}/R$ of a degree
$\le N$ polynomial on a sufficiently large fixed disk of radius $R$.
It assumes the bounded transfer error, scale and pole conditions in
that theorem, including $2K|H(0)|\ge1$. After normalization of the
coefficient vector, a [limit argument](MandelbrotArea/QuadTaylorTraces.lean)
would produce a nonzero polynomial. At large radius the leading
power of order $k$ can be tested in a direction $\theta$ with
$(s\theta)^{k+2}=-1$. The two limiting directions in the
[whole-return estimate](#comparing-the-first-and-last-direction-through-a-whole-return)
would then be opposite.

For the orbit differentials the [double](MandelbrotArea/QuadHighDouble.lean)
and [simple](MandelbrotArea/QuadHighSimple.lean) poles give explicit
Taylor remainders controlled by $M_{N+1}$. Two extra powers
[stabilize the estimates](MandelbrotArea/QuadHighMargin.lean)
while continuing the parameter inverse. The subsequent
[first-return proof](MandelbrotArea/RimReturnExteriorShell.lean)
controls growth on the annulus itself. It supplies a finite order
for the truncation without using $M_d$ at all.
