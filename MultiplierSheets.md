# Extending the center gap to parameter estimates

**Conditional theorem, December 26, 2026.** The [uniform gap at centers](CenterMultiplierGap.md) is proved. Here is how to use it for component shape and pointwise coverage. A separate critical-value estimate is required. This argument alone does not prove coverage for arbitrary infinite returns.

## What Lean verified

* [Core separation](MandelbrotArea/SheetCore.lean) and [omission](MandelbrotArea/SheetShape.lean) are unconditional. The former separates same-period repelling competitors throughout the inner half of every component. The latter applies to any sheet satisfying the stated fiber equations. Its existence on a common larger disk needs a separate argument.
* The [compact lift](MandelbrotArea/SheetBasis.lean), [marking bounds](MandelbrotArea/SheetDomain.lean), [analytic sectors](MandelbrotArea/SheetSectors.lean) and [sector lifts](MandelbrotArea/SheetLift.lean) give [extension and the converse](MandelbrotArea/SheetExtension.lean) under the hypothesis `Regular R` for some $R>1$. The converse identifies **every** exact marked solution away from multiplier 1, without assuming the parameter is already in $M$.
* The [growth estimate](MandelbrotArea/SheetGrowth.lean) and [control theorem](MandelbrotArea/SheetShape.lean) give uniform component shape and distance bounds in a smaller common disk under that same hypothesis. There is no condition on the degree of the extension or how often it folds.
* [Unbounded periods](MandelbrotArea/SheetWeak.lean) and [pointwise coverage](MandelbrotArea/SheetCoverage.lean) give two conditional routes. With regularity as above, arbitrarily weak repelling returns suffice. For parameters with infinite returns, relative attracting disks also suffice. If coverage fails under regularity, the final theorem gives a positive lower bound on the dynamical derivative along shielded visits of comparable size.

All statements are in `MandelbrotArea.Periods.Sheets`. The proof does not use a conclusion from the preprint as a Lean axiom. The precise missing hypothesis can be seen in [the definition of regularity](MandelbrotArea/SheetBasis.lean).

## Input to be proved

For $p=n+1$ write $\lambda=(f_c^p)'(z)$ and consider the marked equations
$$
 (c,z)\longmapsto (f_c^p(z)-z,\lambda).
$$
The required estimate is a single $R_0>1$ such that the derivative of this map is invertible at every exact $p$-cycle with $1<|\lambda|<R_0$, for every $p$. Equivalently, since $\lambda-1\ne0$, the multiplier has nonzero derivative along the locally moving cycle. This is the repelling part of the critical-value exclusion in [Jaswal, Corollary 1.5](https://hexagonmath.org/2612.06494v1). We treat this as an open obligation in Lean.

The [proposed proof and verification record](CriticalValues.md) start by assuming critical multipliers approaching the unit circle and form the invariant rational quadratic differential of the cycle. Compare masses in the different local charts. A packing argument should supply a chart with a large circle separated from the first two periods of critical values. If transfer of mass saturates for an inverse, any different continuation around the circle contributes positive extra mass, which should be impossible. A single closed inverse on an annulus then extends across its disk. Indeed, if $J$ is the forward polynomial, $G$ its inverse and $m\ge0$, the change of variable $z=G(w)$ gives
$$
 \oint G(w)w^m\,dw=\oint zJ(z)^mJ'(z)\,dz=0.
$$
The negative Laurent coefficients vanish. After rescaling at a closest pair of orbit points the continued inverses would force an affine limit. The case of a limiting multiplier 1 still requires a separate argument using the normalized displacement and its winding. The transfer and the circle theorem have now been checked. Forcing the lift to close, the limiting arguments and the winding computation remain to be proved in Lean.

## From this input to extended inverse multipliers

1. **Two coverings.** Use the [compact marking domain](MandelbrotArea/CoverDomain.lean). When $\lambda\ne1$ the secant between two different points fixed by $f_c^p$ equals 1, whereas the diagonal secant equals $\lambda$. This distinguishes exact periods and puts them in the interior of the secant constraints. If $|\lambda|<2$, some point of the cycle has modulus below 1. Its successor and a point of maximal modulus $r$ give $|c|<1+r$ and $r^2\le r+|c|$, so $r<3$ and $|c|<4$. These are strict interior bounds. Over an attracting component all periodic points lie in the filled set, giving the other needed bound.
2. Apply the [compact-domain covering argument](MandelbrotArea/MultiplierCover.lean) to the marked equations with target $(0,w)$ on a disk $D_R$ of radius $1<R<\min(2,R_0)$ punctured at 1. Attracting markings and [exact neutral markings](MandelbrotArea/EveryAngle.lean) have regularity already. In the repelling region use the input above. Separately, over a component $H$ of period $p$, use the map $(c,z)\mapsto(f_c^p(z)-z,c)$. It is regular because [no neutral cycle occurs in an attracting component](MandelbrotArea/RadialSumQuadraticIndex.lean). Thus competing exact cycles lift analytically over the original unit disk parametrizing $H$.
3. **Glue only the parameter.** Cover $D_R\setminus\{1\}$ by its intersections with the three half-planes $\Re w<1$, $\Re w+\Im w>1$, $\Re w-\Im w>1$. Each meets the unit disk arbitrarily close to 1. Each nonempty pairwise overlap approaches 1. Over each convex set lift from a marking of $H$ inside the unit disk. Its parameter agrees with the inverse multiplier $g_H$ throughout the inner lens by analytic uniqueness. The existing [local root chart](MandelbrotArea/EveryAngle.lean) also agrees there. Thus the projections agree near 1 and, again by uniqueness, on the whole overlaps. This gives an analytic $\psi_H$ on $D_R$, even at satellite roots where a chosen marked point may change after a loop. Global injectivity on $D_R$ is unnecessary and fails for the main cardioid.
4. Conversely, lift any exact marked solution with multiplier $w\in D_R\setminus\{1\}$ back into the inner lens. There the parameter belongs to a component of the right period and is identified with its inverse multiplier by [the inner-value lemma](MandelbrotArea/ParentArc.lean). Analytic uniqueness carries the identification back to $w$. Strictly repelling target multipliers suffice for the application below.

## Two harmonic estimates

Let $a_H=g_H(0)$ and $s_H=|g'_H(0)|=1/J_H$. Let $\epsilon>0$ be the absolute center gap. A competing exact cycle of period $p$ repelling at $g_H(u)$ remains repelling along the entire lift over the unit disk by the absence of neutral cycles in $H$. Harnack applied to its log multiplier modulus gives a lower bound of $\log(1+\epsilon)/3$ for $|u|\le1/2$. This is unconditional and does not require the new critical-value estimate.

Shrink $R$ below $(1+\epsilon)^{1/3}$. Then for $1\le|w|<R$, the parameter $\psi_H(w)$ cannot be in $g_H(D_{1/2})$, even at $w=1$. Koebe quarter gives $|\psi_H(w)-a_H|\ge s_H/8$ there. Inside the unit disk univalent growth gives $|g_H(w)-a_H|\ge s_H |w|/4$. Apply [Harnack](MandelbrotArea/PerturbHarnack.lean) to the logarithm of $32J_H$ times the modulus of the divided difference $(\psi_H(w)-a_H)/w$, extended analytically at zero. This harmonic function is positive and has value $\log32$ at zero. With $S=(1+R)/2$ it follows that
$$
 |\psi_H(w)-a_H|\le D s_H\qquad(|w|\le S)
$$
for an absolute $D$. This supplies the shape input to [coverage by disks](MandelbrotArea/InfiniteCoverageDisks.lean).

## Direct pointwise application

Suppose $c$ admits, for every $\eta>0$, a positive iterate fixing a point with multiplier modulus strictly between $1$ and $1+\eta$. Passing to the minimal period preserves those inequalities since the original multiplier is a positive integral power of the shorter one. Bounded periods give only finitely many repelling points, so exact periods are unbounded. The preceding estimate places $c$ within $D s_H$ of centers of infinitely many different components. The center area bound $\pi s_H^2\le|H|$ gives the desired coverage inequality for arbitrarily many components, even with no factor $N$ on the right.

The [weak-cycle criterion from shielded visits](MandelbrotArea/RimReturnGapNearLabels.lean) provides one possible source of these returns. Producing them for every infinitely renormalizable parameter has not been shown. In particular, bounded combinatorics may require independent parameter geometry. See the [full coverage argument](InfiniteCoverage.md). Neither result evaluates the area sum.
