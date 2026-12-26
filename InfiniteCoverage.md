# From return maps to pointwise coverage

**December 26, 2026.** [The coverage inequality](KurikPort/KB/SwarmCoverage.lean#L179) and [nullity](KurikPort/KB/SwarmCoverage.lean#L186) are proved in Lean for every parameter with infinite returns. [The proof](KurikPort/README.md) combines the [primitive](#primitive-coverage-and-nullity), [unbounded satellite](KurikPort/KB/Coverage.lean#L109) and [bounded satellite](KurikPort/KB/AttractingDisks.lean) cases. The last uses [finite cancellation](KurikPort/Cancellation.md) and [a backward critical orbit](KurikPort/Backward.md). The alternative argument below describes an earlier approach through parameter copies.

## Target and notation

Write $H$ for an attracting component, $a_H$ for its center, and $s_H$ for the conformal radius at $a_H$, equivalently the absolute derivative of the inverse multiplier at zero. Write $A_H=\sqrt{|H|/\pi}$. The [multiplier argument](Towers.md) gives $s_H=1/J_H\le A_H$. This last inequality follows by retaining the first term of the area expansion. It is sharper than the inscribed Koebe disk estimate.

Given $c$ with [arbitrarily large quadratic-like returns](MandelbrotArea/InfiniteReturns.lean), the [coverage goal](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/work) asks for some $K>0$ and, for every sufficiently large $N$, $N$ distinct $H$ satisfying $\pi|c-a_H|^2\le KN |H|$.

## Argument

1. **Extract nested restrictions.** Every grouping period above one is [realized in Lean](MandelbrotArea/SimpleGrouped.lean). The input is an arbitrary parameter with infinitely many genuine returns. Removing the contacts leaves each translated filled set connected. The [classification](MandelbrotArea/SimpleDichotomy.lean) gives either arbitrarily deep primitive restrictions or a tail of satellite contacts with exact predecessor periods. The construction below addresses the dynamical extraction problem for this input, related to [McMullen, Theorems 8.4 and 8.5](https://people.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=132).

2. **Identify the parameter geometry.** To apply the copy estimates directly, match the realized levels to the small copies in [Dudko and Lyubich, §§2.2.3–2.2.5](https://arxiv.org/pdf/2309.02107#page=10) and [Lyubich, §§5.1–5.2](https://arxiv.org/pdf/math/9903201#page=45). The parameter cannot be a root since [all cycles repel](MandelbrotArea/PeriodicRoots.lean). For satellites the exact periods matter. Passing to a sparse subsequence could turn bounded ratios into unbounded ones. An alternative would be to prove the parameter estimates directly from the realized restrictions.

3. **Find attracting disks.** Use only the disk assertion in [Jaswal, Theorem 1.2 and §5](https://hexagonmath.org/2612.06189v1). There are $\kappa>0$, arbitrarily small $R>0$, a component $H$ and a point $y$ such that $B(y,\kappa R)\subset H\cap B(c,R)$. Neither the location of $y$ relative to $a_H$ nor its being a center is assumed. The proof splits as follows.
   * At infinitely many primitive levels, [the primitive estimate, Theorem 1.1](https://hexagonmath.org/2612.06496v1) puts $c$ within $C_{\rm pr}s_H$ of the main center of each such level. One can skip the disk argument here.
   * For an eventually satellite nest with unbounded ratios, remove the last primitive prefix by tuning. For the residual nest, use the two complementary record estimates in [the satellite paper, Theorems 1.2–1.3](https://hexagonmath.org/2612.06501v1). The child copy lies within $s_H$ of its root at all sufficiently large records, with $H$ the parent. The root lies within $C_{\rm sat}s_H$ of the parent center. A fixed primitive prefix can be put back by local quasisymmetry of its tuning map. Its distortion may depend on the prefix.
   * For bounded ratios, use the complex bounds of [Dudko and Lyubich](https://arxiv.org/pdf/2309.02107) and the [unstable disks of Lyubich, §8](https://arxiv.org/pdf/math/9903201). In an unstable disk find an open subdisk of attracting germs near a horseshoe germ using local straightening and a nearby center. Pull it back by contracting inverse branches of renormalization. Univalence gives a definite relative radius, and a uniformly quasiconformal straightening transfers that radius to the parameter plane. Jaswal's Proposition 5.4 includes every scale. Only a sequence is needed here.

4. **Move to centers.** The Lean [shape theorem](MandelbrotArea/StationaryRegularity.lean) supplies one absolute $D$ bounding distance to the center throughout each attracting component by $D s_H$. The disk assertion gives $\kappa R\le A_H$. Consequently
$$
 |c-a_H|\le |c-y|+|y-a_H|\le R+D s_H\le (\kappa^{-1}+D)A_H .
$$
It suffices to have this shape estimate on components supplying the disks.

5. **Get distinct witnesses.** A fixed $H$ has a fixed positive period $p$. A limit of its parameters has a point fixed by the $p$th iterate with derivative of modulus at most one, by compactness of the orbit points and continuity. The least period may drop, which is harmless. This contradicts repulsion at $c$. So $c\notin\overline H$, and any finite collection can be avoided by taking $R$ small enough. There are infinitely many witnesses to $\pi |c-a_H|^2\le (\kappa^{-1}+D)^2|H|$. Select $N$ of them. This proves the requested inequality even with the factor $N$ omitted.

6. **Area consequence.** [The multiplicity argument](MandelbrotArea/AreaDisks.lean) proves nullity of the parameters in $M$ satisfying the coverage test. Nonescape at each return implies bounded critical orbit for the original polynomial, so the entire infinite-return locus is null under these inputs. Alternatively, Step 3 alone after Steps 1–2 gives nullity by density, since a disk of relative radius $\kappa$ omits the locus. This bypass does not give pointwise center control. The remaining area calculation also needs the other exceptional cases and an independent finite evaluation of the attracting sum.

## Verification plan and risks

* Step 1 uses only the given genuine returns, together with the high-period, expansion and landing theorems proved in this project. For Step 2 the new proof supplies the entire ordered list of grouping periods and the exact contact structure. Identifying these with the required parameter copies remains a separate task.
* For Step 3 check the primitive paper's bounded overlap in the covering argument and its parameter transfer estimate, then the satellite paper's loop and barrier bounds. These are independent, substantial new claims. The bounded route needs the compactness and transversality assertions on unstable disks, including the satellite domains. The preprints are recent and unrefereed. Treat their claims as obligations, never as Lean axioms.
* Step 4 can fail for general simply connected domains. A disk in one end of a very thin elongated domain need not control distance to a marked point in the other end. The multiplier extension or an argument locating the actual centers is essential. Mere decay of the component areas also does not identify the parameter at the intersection of a nest. The Lean proof of Steps 4 and 5 uses the shape estimate to move to centers and repulsion to exclude every fixed component.
* The finite expression for the area remains independent of this argument. Neither nullity nor the sum identity evaluates the sum.

## What the new Lean proof establishes

The [contact theorem](MandelbrotArea/InfiniteCoverageContact.lean) starts with any connected return of period $q$. Write $K$ for the central filled set and $T_i=f^i(K)$. Suppose $T_i$ and $T_j$ touch $K$ at $x$ and $y$, with $0<i,j<q$. When $(i+j)\bmod q\ne0$, the three translates at indices $i,(i+j)\bmod q,j$ form a connected union through $f^i(y)$ and $f^j(x)$. Its intersection with $K$ is finite and connected by the existing solid intersection theorem. Thus $x=y$. In the wraparound case $f^i(y)$ lies in $K\cap T_i$, so $f^i(y)=x=f^i(x)$. Applying the remaining $q-i$ iterates and using that both contacts are fixed by $f^q$ again gives equality.

If a contact exists, let $d$ be its least period. Then $d\mid q$. Translate a pair of intersecting pieces until one is central. The contact theorem implies equality of the indices modulo $d$. Conversely all translates of residue $i$ contain $f^i(x)$. If there are no contacts take $d=q$. The [grouping proof](MandelbrotArea/InfiniteCoverageGroups.lean) therefore constructs $d$ disjoint compact connected subsets of the filled Julia set which contain 0 in the first piece and map cyclically into each other. The high-period theorem gives arbitrarily large $d$ under the exact hypothesis of infinite returns. The next section proves realization under these actual return hypotheses.

At the other end the [disk theorem](MandelbrotArea/InfiniteCoverageDisks.lean) proves Steps 4–5 given the disk and shape estimates. The exact scale of the shape estimate is the reciprocal of the center Jacobian. The theorem `uniform` also works if the shape bound holds only at the points $y$ used in the disk assertion, with $s_H$ replaced by $A_H$. The [center multiplier argument](CenterMultiplierGap.md) proves a uniform multiplier gap at all centers in Lean. The [regularity theorem](MandelbrotArea/StationaryRegularity.lean) now supplies the missing input to the uniform shape bound.

For the separate constant question, [the period argument](ComponentPeriods.md) explains why finite collections of components of periods at least three cannot be evaluated by algebraic multiples of $\pi$. It uses theorems on abelian periods external to this Lean development.

The [multiplier extension argument](MultiplierSheets.md) proves Step 4 using [uniform marked regularity](CriticalValues.md). The [weak-cycle theorem](MandelbrotArea/StationaryRegularity.lean) bypasses Steps 1–3 wherever the parameter already admits arbitrarily weak repelling returns.

## Realizing the group periods

The construction uses the original return and its contact data. Write $f(z)=z^2+c$, $g=f^d$ and $E_i$ for the disjoint groups. For $q=d$ keep the original restriction. For $q>d$, the tiles in $E_i$ meet at a single point $a_i$, fixed by $g$. The return $g$ cycles the $q/d$ tiles through that point.

Let $D_n$ be the component through zero of $g^{-n}(E_0)$, put $A=\bigcup_n D_n$ and $K=\overline A$. The components are increasing and connected. Both $A$ and $K$ are forward invariant under $g$. The first issue is that disjointness from $E_i$ for $i>0$ at every finite stage need not survive taking the closure.

### Excluding a contact in the closure

The [fan exclusion](MandelbrotArea/SimpleFan.lean) rules out a connected forward invariant subset of the filled Julia set approaching a repelling fixed point $a$ of $g$ that it omits, if a nontrivial compact arm $S$ through $a$ returns after $r>1$ steps and its other images can meet it only at $a$. Here is the proof.

1. Choose a normalized [linearizing coordinate](MandelbrotArea/SimpleLinearize.lean) $\chi$ near $a$, so $\chi(gz)=\lambda\chi(z)$ and $|\lambda|>1$. Use a [periodic landing ray](MandelbrotArea/RadialSumAccessLanding.lean) of period $p$ under $g$ and its first image. For each, lift $\gamma(t)-z$ through the exponential with $0\le t\le1$, where $t$ is potential and $z$ lies in the filled Julia set. Only $(0,a)$ is omitted. The [joint lift](MandelbrotArea/SimpleArc.lean) starts at $t=1$ and works without local connectivity.
2. Correct each logarithm by the logarithm of the secant of $\chi$ near $(a,a)$. The [comparison](MandelbrotArea/SimpleCompare.lean) between successive rays has a constant increment in this coordinate. Indeed its exponential is $\lambda$. Establish the increment at fixed small positive potential by continuity through $a$, then propagate to zero along the potential interval. On $A$ the original two logarithms at zero differ by one constant, by connectedness. Compare one step on $A$ with the whole ray period on the local filled Julia set. A single point of $A$ sufficiently close to $a$ identifies the two increments. This gives [a continuous logarithm](MandelbrotArea/SimpleCocycle.lean) $F$ on the punctured local filled Julia set with
$$
\exp F(z)=-\chi(z),\qquad F(g^p z)=F(z)+p L,\qquad \exp L=\lambda .
$$
3. Put $b=2\pi i/(rL)$. Project a small closed neighborhood in $S$, punctured at $a$, by $P(z)=\exp(bF(z))$. The image is compact. Near $a$, [advancing $rp$ steps](MandelbrotArea/SimplePush.lean) preserves the projection and increases $|\chi|$. [Maximizing the radius](MandelbrotArea/SimpleProjection.lean) on each fiber truncated away from $a$ shows that a single compact shell gives the whole image.
4. The image misses its rotations by every nontrivial $r$th root of unity. A coincidence would identify two coordinates up to $\lambda^j$ with $r\nmid j$. Swap points if necessary. The [inverse coordinate](MandelbrotArea/SimpleOrbit.lean) turns this into a genuine positive iterate of the smaller point reaching the other point in $S$, a contradiction. A [rotation lemma](MandelbrotArea/SimpleRotation.lean) now supplies a continuous logarithm $H$ of the identity on the compact projection. If zero lay in the hull of the union of the rotations, a connected rotation-invariant outer boundary would be contained in the disjoint cycle of compact sets.
5. On a nontrivial subcontinuum of $S$ through $a$ in this neighborhood, the function $-\chi(z)\exp(-H(P(z))/b)$ extends continuously by zero at $a$. Away from $a$ its values belong to $\{\exp(2\pi i n/b):n\in\mathbb Z\}$. Its norm would have to contain a nondegenerate interval and have countable range. This [contradiction](MandelbrotArea/SimpleCollapse.lean) proves the exclusion.

If $K$ meets $E_i$ with $i>0$, connected intersection with the union of a tile it meets and that tile's successor forces $a_i\in K$. Apply the fan exclusion with $A$ as above and the tile as arm. Consequently the [saturation](MandelbrotArea/SimpleSaturation.lean) $K$ misses every other group.

### Obtaining strict containment

[Choose a chart disk](MandelbrotArea/SimpleSeparate.lean) $Z$ around $K$ missing the other groups. Take two smaller concentric chart disks $W_0\Subset W\Subset Z$ enclosing $K$. For a target $B$ let $U_n(B)$ denote the component of $g^{-n}(B)$ through zero. The [regular lift followed by squaring](MandelbrotArea/SimpleLift.lean) gives the degree-two chart for one pullback. At all depths the [protected fiber theorem](MandelbrotArea/SimpleLadder.lean) identifies $U_n(Z)\cap g^{-n}(E_0)$ with $D_n$. Thus every central lift of $a_0$ belongs to $K$.

The postcritical closure omits $a_0$ because there are arbitrarily high levels excluding points of period $d$. Its complement in $\overline W$ [connects the vertex with the entire frontier](MandelbrotArea/SimpleAvoid.lean). Uniform inverse contraction [propagates the estimate](MandelbrotArea/SimpleTransfer.lean) from the vertex to the frontier. The boundary of $U_n(W)$ consists of lifts in $U_n(Z)$ over that frontier. The maximum principle and the chart disk hull property imply that $\overline{U_n(W)}$ is [eventually contained](MandelbrotArea/SimpleShrink.lean) in every chart disk containing $K$.

Pick $N\ge2$ giving containment in $W_0$. Interpolate disks $W_0\Subset W_1\Subset\cdots\Subset W_{N-1}=W$. The component $V$ through zero of $\bigcap_{j<N}g^{-j}(W_j)$ has a [disk chart](MandelbrotArea/SimpleWindow.lean). The [central component](MandelbrotArea/SimpleNesting.lean) $U$ of $g^{-1}(V)$ has closure in $V$. The shifted disk constraints give all positive-time inclusions, and the deep pullback bound gives the time-zero inclusion. Thus $g:U\to V$ is [quadratic-like](MandelbrotArea/SimpleLevel.lean). Its filled set contains $K$ by forward invariance and is contained in all $U_n(W)$ by connectedness. Separating any point outside $K$ by another chart disk proves [equality](MandelbrotArea/SimpleRealization.lean).

### Keeping every group period

The dense connected set $f^i A$ in the new $i$th tile misses all other tiles. Indeed each of its points eventually enters $E_i$ under $g$, and $E_i$ misses the other tiles by forwarding each of those tiles to $K$. Thus [removing any subset of the contacts](MandelbrotArea/SimpleArms.lean) preserves connectedness.

For grouping periods $d<e$, the four orbit times $0,d,e,d+e$ give the corners of a forbidden crossing unless $d\mid e$. Even the [full period](MandelbrotArea/SimpleSuccessor.lean) of any return grouped at $d$ divides $e$. Otherwise the central $e$-group meets two different tiles at that return, forcing the common $d$-periodic vertex into the central $e$-group. This contradicts the disjoint $e$-cycle. Now realize [every group period above one](MandelbrotArea/SimpleChain.lean) in order. A contact at a successor must have [exactly the preceding group period](MandelbrotArea/SimpleContact.lean). This gives the [dichotomy](MandelbrotArea/SimpleDichotomy.lean) without an assumption about parameter copies or a lower bound on the moduli of the restrictions.

## A finite parameter test

The [finite window estimate](MandelbrotArea/WindowTransferControl.lean) and its [coverage consequence](MandelbrotArea/WindowTransferRegions.lean) implement the parameter transfer argument for primitive returns. This part uses ideas from Manvir Jaswal's [primitive preprint](https://hexagonmath.org/2612.06496v1), in particular Sections 6, 7.2 and 8. The geometric construction of the windows remains open here.

Write $f_x(z)=z^2+x$, $z_i=f_x^i(0)$ and $p=m+1$. Use the [polynomials](MandelbrotArea/WindowTransferPolynomial.lean)
$$
A=\prod_{i=1}^{p-1}2z_i,\qquad h_j=A z_{pj},\qquad B=h_1 .
$$
Fix $L,\delta>0$ and a starting depth $k\ge1$. **There is a finite $N\ge k$ independent of the period.** For $p>1$, suppose the following windows exist through $c$ for $k\le n\le N$.

* The bounded open connected neighborhoods $D_n$ are nested in decreasing order. At every $x\in D_n$ there is a [quadratic-like restriction](MandelbrotArea/WindowTransferItinerary.lean) $f_x^p:U\to V$. The intermediate images of $U$ at steps $1,\dots,p-1$ are disjoint from one another and from $V$. The source contains $z_{pj}$ through $j=n$ and $|Az|\le L$ on the source.
* In $D_n$ there are [paths](MandelbrotArea/WindowTransferLiftDefs.lean) from $z_p$ to zero avoiding $z_1,\ldots,z_{p-1}$, constant at centers. On the frontier, $|h_n-h_i|\ge\delta$ for $0\le i<n$. There are [paths](MandelbrotArea/WindowTransferRatio.lean) there from zero to $h_1$ avoiding $h_j$ for $2\le j\le n$, and from zero to $h_i$ avoiding $h_n$ for $2i\le n$. Each path condition allows local continuous choices agreeing up to endpoint-fixed homotopy in the indicated complement.

Then there is an exact period-$p$ center $a\in D_k$ satisfying $|c-a|\,|\rho'(a)|\le C(L,\delta,k)$ for the multiplier $\rho$. Consequently the existence of such windows at arbitrarily high periods implies coverage. There is no need to choose a center beforehand, know the topology of $D_n$ beyond the hypotheses or assume that the disks move continuously.

### The degree estimate inside the windows

For uniqueness, start with the marks $z_1,\ldots,z_{p-1},z_p$ and move only the last mark to zero along its path. [Lift the moving tuple](MandelbrotArea/WindowTransferLiftPaths.lean) by squaring after subtraction of the first entry. Each new tuple starts at the preceding endpoint, and its last entry stays zero. The endpoint entries are unchanged under homotopy of the original path. Their squares at each new stage are differences of the preceding endpoints. This gives [holomorphic endpoint functions](MandelbrotArea/WindowTransferLiftHolomorphic.lean) throughout the window. They preserve every label at every center. A finite shift makes them uniformly bounded by eight. Apply convergence of marked lifts along an analytic disk joining two centers to get [uniqueness](MandelbrotArea/WindowTransferLift.lean).

The frontier paths give logarithms of $1-h_1/h_j$ and $1-h_i/h_n$. A [winding argument](MandelbrotArea/WindowTransferWind.lean) turns these into equalities of interior root counts, including multiplicity, even for irregular frontiers. In the source the equation $f_x^p(z)=z_p$ has only the double solution zero. Its [analytic cofactor](MandelbrotArea/WindowTransferSquare.lean) therefore gives doubling at every step. With center simplicity this proves the [count](MandelbrotArea/WindowTransferCount.lean)
$$
\#_{D_n}(h_n-h_i)=\#_{D_n}h_n=2^{n-1}\#_{D_n}B\le 2^{n-1}\qquad (2i\le n).
$$

### Two finite lists of times

For any starting depth, use enough successive doublings to force a [collision](MandelbrotArea/WindowTransferCollide.lean) $|h_n-h_i|<\delta/2$ with $2i\le n$ at each point of the last window. Take two such lists back to back, meeting at depth $M$. The second list at $c$ forces a root of the difference in its window by the minimum principle, so the count [locates a center](MandelbrotArea/WindowTransferLocate.lean) in $D_M$.

Take a conformal chart of the component of $|B|<2L$ containing $D_k$, centered at this $a$. For the first list, divide the product of disk Blaschke factors at the interior roots by $h_n-h_i$. The maximum principle bounds the quotient by $1/\delta$. Thus each collision forces [one small factor](MandelbrotArea/WindowTransferTest.lean). The count bounds both the number and radii of the resulting disks uniformly in $p$. Connectedness and a [finite chain argument](MandelbrotArea/WindowTransferChain.lean) put all of $D_M$ within chart radius $t<1$ independent of $p$. Since $\rho'(a)=2B'(a)$, [Cauchy and Koebe](MandelbrotArea/WindowTransferDisk.lean) give the desired estimate with $C=4L/(1-t)^2$.

The outstanding step for the primitive branch is to produce these windows, including the uniform frontier inequality and path compatibilities, from the disjoint filled sets of the actual returns. The eventual satellite branch and the finite evaluation of the area series are separate questions.

## Constructing the parameter windows

There is now a [canonical choice of window](MandelbrotArea/ReturnFramePatch.lean) for any specified disk bounds, return period and depth. The construction gives openness, nesting and boundary compactness. It does not yet give uniform bounds at the parameter of interest.

Use the notation above and put $R_x(Z)=A f_x^p(Z/A)$, where $A\ne0$. The [disk conditions](MandelbrotArea/ReturnFrameBasic.lean) use injective holomorphic charts $\psi,\phi$ on the unit disk with
$$
\psi(0)=0,\qquad R_x(\psi(w))=\phi(w^2).
$$
Write $E,V$ for the images of $\psi,\phi$ respectively. In the physical plane the first $p-1$ positive iterates of $E/A$ must be pairwise disjoint and miss $V/A$. Fix positive $L,T,\sigma$ and $0<r<1$. The strict conditions are $|x|<4$, $|\psi'(0)|,|\phi'(0)|>\sigma$, both $|Z|<L$ and $|Z|<T|A|$ on $\overline V$, $\overline E\subset\phi(D_{r^2})$, and $h_j\in E$ for $0\le j\le n$. Here $D_a$ denotes the open disk of radius $a$ about zero in chart coordinates. These tests [supply a proper quadratic-like return](MandelbrotArea/ReturnFrameDisk.lean) with the required itinerary.

### Why the conditions are open

The parameter window is the connected component of the strict set through $c$. To prove [openness](MandelbrotArea/ReturnFrameOpen.lean), choose $t<1$ close to one with all margins still strict after two successive reductions by factors $t$ in the source and $t^2$ in the target. In the first reduction [move the target chart](MandelbrotArea/ReturnFrameLift.lean) by
$$
w\longmapsto \phi(t^2 w)+B(y)-B(x).
$$
The closed reduced target misses all earlier critical values in physical coordinates at $x$, so this persists at nearby $y$. Lift it through the polynomial return with initial point zero. These lifts are bounded. Under any converging ultrafilter, [a limiting lift](MandelbrotArea/ReturnFrameMoving.lean) agrees with $\psi(tw)$ up to sign by [local inversion and analytic continuation](MandelbrotArea/ReturnFrameUnique.lean). Either sign gives the same subdisk images. The second reduction places the closures inside the domains of convergence. Compact images remain disjoint and [the interior inclusions persist](MandelbrotArea/ReturnFrameNest.lean).

### What survives at the frontier

At fixed $p,n$ each point of the [closure](MandelbrotArea/ReturnFrameClosed.lean) has weak charts. Derivatives stay bounded away from zero. The physical bound rules out $A=0$, and [disjointness of open images persists](MandelbrotArea/ReturnFrameStable.lean) because any common interior value would be covered by both nearby images. The last mark may have left $E$, but it belongs to $\phi(\overline D_{r^2})$. Every earlier mark belongs to $\psi(\overline D_r)$ by the squaring equation.

Here is the [finite replacement test](MandelbrotArea/ReturnFramePatch.lean). At a frontier parameter, if a weak witness keeps $h_0,\dots,h_{n+J}$ in its open source, show that there is a strict witness at depth $n$. Such a witness would place the parameter back inside the component, which forces an exit among $h_n,\dots,h_{n+J}$.

Lean proves [uniform separation from this exit](MandelbrotArea/ReturnFrameShadow.lean). There is a common radius $\rho>0$ about every earlier mark inside $E$ and a common bound $C$ on expansion relative to that mark on the disk. If $|h_n-h_i|<\rho/(C+1)^J$ for some $i<n$, the next $J$ steps shadow earlier marks. Whenever the reference orbit reaches $h_n$, restart it at $h_i$. The error grows by at most a factor $C+1$ in the inductive bound. This contradicts exit, including when $i=n-1$.

Thus [coverage follows](MandelbrotArea/ReturnFrameAmple.lean) from a strict witness at $c$ of the final finite depth at arbitrarily high periods, the replacement test with common $J$, and the path comparisons of the preceding section. The next two sections discharge the path comparisons.

## Comparing different return disks

The [central path condition](MandelbrotArea/CommonReturnCarry.lean) in the finite parameter test now follows from weak disk witnesses alone at sufficiently large depth. The depth depends only on the chart bounds. The argument applies on any set of parameters carrying those witnesses, including the whole closure of a window.

### One survival depth

The main [uniform comparison](MandelbrotArea/CommonReturnDepth.lean) concerns two arbitrary weak witnesses for the same parameter, return period and depth. There exists $k$ depending only on the bounds such that if the depth is at least $k$, **every** point surviving its first $k$ source tests for the first return belongs to the component of $E\cap E'$ containing zero. Here the first test is at time zero. Reversing the two witnesses gives the converse inclusion of the other surviving set in that component.

Argue by contradiction, allowing both the periods and depths to vary. Take [simultaneous limits](MandelbrotArea/CommonReturnLimit.lean) of both pairs of charts. On the open limiting sources the same sequence of normalized polynomials converges to the two maps $f$ and $g$. Given a converging sequence of input points with limit inside a source, the [inverse chart coordinates converge](MandelbrotArea/CommonReturnAlong.lean) there. The squaring equation gives convergence of the images. No estimate on the polynomial outside these sources is needed. After any fixed number of steps, a long surviving orbit is still in a common smaller chart disk. Thus [any limiting initial point](MandelbrotArea/CommonReturnSurvive.lean) belongs to the limiting filled set, in particular zero. The two limiting filled sets $K,K'$ are compact and [connected](MandelbrotArea/CommonReturnConnected.lean), by taking nested compact pullbacks through the square charts.

### Why the two limiting filled sets coincide

Let $H$ be the hull of $K\cup K'$ cut out by inequalities for entire functions. For $z\in H$ outside $K$, take the first iterate $j$ exiting the first limiting source. The exit value still belongs to $H$. Indeed the original $j$-fold polynomial iterates converge at $z$ up to and including this exit. Applied to the two filled sets they eventually take values in any neighborhood of those sets. Compose with any entire test function and apply the [hull inequality](MandelbrotArea/CommonReturnHull.lean) before passing to the limit.

The hull of $K$ alone lies in the first source by the disk chart. The part of $H$ outside that source is compact. Thus we may choose an entire test $F$ bounded by one on $K$, exceeding two in modulus at the exit value, and bounded by a common constant on $H$. For a sufficiently late normalized polynomial $R$, the function $(F\circ R^j)^2/2$ [separates](MandelbrotArea/CommonReturnTests.lean) $z$ from $K$ with a uniform bound on $H$. The last bound follows by checking $K\cup K'$ first. Repeat for $K'$. The earlier theorem on [unions of tested sets](MandelbrotArea/SolidUnions.lean) excludes a hole in the union and gives [connectedness of the intersection](MandelbrotArea/CommonReturnJoint.lean).

On this intersection $L$ the two maps agree. Its image is compact and relatively open in $L$ by the local openness of the return. Thus it is all of $L$. The two preimages differ only by sign, so [backward invariance](MandelbrotArea/CommonReturnShared.lean) holds inside each filled set. The points of $K$ staying in a small closed neighborhood of $L$ within both sources are precisely $L$. Inverse histories over disks outside $L$ have [uniform local lifts](MandelbrotArea/CommonReturnLifts.lean). The isolated invariant set theorem, [applied after continuous extension](MandelbrotArea/CommonReturnIsolate.lean) from $K$, gives $K\subseteq L$. By symmetry this proves [equality](MandelbrotArea/CommonReturnEquality.lean).

A small closed ball about the limiting point of any long surviving trajectory, together with this common filled set, is connected and contained in the two limiting sources. Both moving sources eventually contain that compact set. This [contradicts failure of the finite comparison](MandelbrotArea/CommonReturnCommon.lean).

### Transporting the classes

For sufficiently deep itineraries both zero and $B$ survive the comparison depth. After undoing the scaling, the two physical sources therefore contain [a common path](MandelbrotArea/CommonReturnCenter.lean) between $z_p$ and zero. They miss the earlier marks. All paths between these endpoints in either source are homotopic to that path in the punctured plane. Local transport follows by [adjusting the endpoints](MandelbrotArea/CommonReturnTrailShiftJoin.lean) of an entire compact homotopy and [passing to a limit of weak witnesses](MandelbrotArea/CommonReturnTrailMove.lean) along any converging ultrafilter. The same argument works at a center with the constant path. This first application of the comparison theorem concerns the physical marked orbit. The paths on the frontier for the two root counts involve additional avoidance of later marks.

## A disk replacement criterion

Lean now proves [coverage from two disk tests](MandelbrotArea/BoundaryTrailAutomatic.lean). Fix bounds $b$, a finite allowance $J$ and any minimum depth $l$. There are depths $l\le k\le N$ such that $\mathrm{Ample}(c)$ follows if, for arbitrarily large periods $p$, the following both hold.

1. At $c$ there is a strict disk witness of depth $N$.
2. At every depth $k\le n\le N$, on the frontier of the open component through $c$, a weak witness whose critical orbit stays in its open source through time $n+J$ can be replaced by a strict witness of depth $n$ at that same parameter.

The second test forces exit from every weak source by time $n+J$. The two path comparisons on the frontier follow from that exit. In particular, one need not choose the disks continuously in the parameter. The test still requires uniform geometric estimates to apply it to primitive returns.

### Paths to the first return

Write $P Y=E\cap R^{-1}(Y)$ and $C_i(Y)=\bigcap_{t=0}^i R^{-t}(Y)$. Use open disks $Y\subseteq E$ with $P Y\subseteq Y$. Let $d$ be the first index with $h_d\notin Y$. When $d\ge2$, [the terminal disk](MandelbrotArea/BoundaryTrailFirst.lean) $C_{d-2}(Y)$ contains $0,h_1$. The square chart gives the disk property by [successive pullbacks](MandelbrotArea/BoundaryTrailCuts.lean). If $2d\ge n+J+2$ this disk misses every $h_j$ with $2\le j\le n$. Indeed for $j\le d$ the tests reach the first failure. For $j>d$ they reach the forced exit from $E$.

Whenever $P Y\subseteq Y'\subseteq Y$, [the two first failures differ by at most one](MandelbrotArea/BoundaryTrailFirstCompare.lean). Equal failures give inclusion of terminal disks in the original order. A difference of one gives reverse inclusion. Either way paths between the same endpoints agree up to homotopy avoiding all the later marks.

For two sources $E,E'$ take the component $D$ of $E\cap E'$ through zero. For some fixed $a$ the comparison above gives $C_a(E),C_a(E')\subseteq D$. In particular $D$ contains both endpoints at sufficiently large $n$. [Both pullbacks](MandelbrotArea/BoundaryTrailCross.lean) of $D$ stay in $D$. In the first source take the [chain](MandelbrotArea/BoundaryTrailChain.lean)
$$
 Y_i=\operatorname{cc}_0(D\cap C_i(E)),\qquad 0\le i\le a .
$$
It runs from $D$ to $C_a(E)$ with $P Y_i\subseteq Y_{i+1}\subseteq Y_i$. Each first failure is at least $n-a$, so $n\ge 2a+J+2$ suffices. The terminal disk for $C_a(E)$ is identical to that for $E$ because the failure index drops by $a$. Repeating in the second source gives the same class through the terminal disk for $D$.

To move paths, use a slightly smaller source $\psi(D_s)$ with $r<s<1$. It contains $P E$. Choose $s$ [avoiding all tested inverse radii](MandelbrotArea/BoundaryTrailAvoid.lean) through time $n+J$. The first failure is then stable under convergence of the charts. Compact paths persist with the endpoint adjustments used above. This gives [local compatibility](MandelbrotArea/BoundaryTrailWitnessMove.lean) even when a mark lies on the original source boundary.

### Paths to earlier marks

For $2i\le n$, [the disk](MandelbrotArea/BoundaryTrailSecond.lean) $C_J(E)$ contains $0,h_i$ for sufficiently large $n$, and omits $h_n$ by forced exit. The two choices contain the common disk $C_{a+J}(E)$ with the same endpoints. This handles the second family of paths. Together with the central comparison this removes every path hypothesis in the finite replacement test.

## Finite disks in the physical plane

Lean now constructs a finite family of return disks for both inputs to the replacement criterion. The result for a [primitive restriction](MandelbrotArea/DiskSystemApplication.lean) allows the requested accuracy to depend on its initial chart bounds. For a weak boundary frame with fixed bounds, a uniform number of additional steps places the entire earlier itinerary in one of the smaller physical disks. These results leave open the upgrade from this finite geometry to strict charts with common bounds.

### Starting at the original parameter

Given a primitive restriction, choose an [open neighborhood](MandelbrotArea/DiskSystemSeparate.lean) of its filled continuum whose first $p$ translates are pairwise disjoint. Shrink the restriction inside this neighborhood by [consecutive pullbacks](MandelbrotArea/CollarGermInner.lean). The whole new target can be taken inside the radius-five disk, and the filled continuum is unchanged. The [normalized charts](MandelbrotArea/DiskSystemOriginal.lean) then satisfy the strict bounds for all depths at once, with constants that can depend on $p$.

### A common choice for eight turns

In a weak frame choose $r<s<1$ and define
$$
 W_0=\phi(\overline D_{s^2}),\qquad W_{j+1}=E\cap R^{-1}(W_j).
$$
Then $W_1=\psi(\overline D_s)$. Each set is compact and contained in the interior of its predecessor. Its [interior is a disk](MandelbrotArea/DiskSystemNest.lean) through depth $n$, since $h_i$ belongs to the interior of $W_j$ whenever $i+j\le n$. Let $T_j=\mathbb D\cap\phi^{-1}(W_j)$.

For each residue $0<i<p$ there is a [univalent chart](MandelbrotArea/DiskSystemLegs.lean) $G_i$ on the unit disk with image $f^i(E/A)$ satisfying $f^{p-i}(G_i(w))=\phi(w)/A$. The first quadratic step already identifies every pair identified by the full return. Set $G_0(w)=\phi(w)/A$ and $B_{i,j}=G_i(T_j)$. These [physical disks](MandelbrotArea/DiskSystemPiece.lean) satisfy
$$
 f^{-1}B_{1,j}=B_{0,j+1},\qquad
 fB_{i,j}=B_{(i+1)\bmod p,j}\quad (0<i<p).
$$
The first identity uses the entire inverse image, including both signs. At different residues the pieces are disjoint even when their depths differ.

For every $\epsilon>0$ there is a [bounded choice of $k$](MandelbrotArea/DiskSystemCompare.lean) that works simultaneously at every residue. Whenever the frame is deep enough, for $k\le j\le k+8$,
$$
 B_{i,k}\subset\bigcup_{y\in B_{i,j}}D(y,\epsilon\operatorname{diam} B_{i,j}).
$$
The size bound on $k$ depends on the weak constants and $\epsilon$ only. To prove this, first bound the diameter of $W_j$ from below for $j<n$. Put $u=\min(1,\sigma/(32L))$ and $d=u\sigma/16$. If $|h_1|\ge d$, use $0,h_1$. Otherwise Koebe puts the closed $2d$-disk in $\psi(D_u)$ and the squaring equation and Schwarz bound keep it [trapped there](MandelbrotArea/DiskSystemThick.lean). A Cauchy bound for $\phi'(0)$ and [two-point distortion](MandelbrotArea/DiskSystemUniform.lean) now give
$$
 \operatorname{diam} B_{i,j}\ge a|G_i'(0)|\quad(1\le j<n)
$$
for a common $a>0$. The nested $T_j$ lie in the closed radius-$r^2$ disk from $j=1$ on. If each block $k=1,9,17,\ldots$ fails a fixed closeness test on $T_k,T_{k+8}$, choose a point from each larger set far from the smaller one. They are [pairwise separated](MandelbrotArea/DiskSystemPack.lean) in a compact disk. At the successful block the upper distortion estimate transfers the closeness to every $G_i$ and the preceding lower bound absorbs its derivative.

### The two applications

Take $n\ge k+20$. All critical values through time $8p$ are [interior to the smallest pieces](MandelbrotArea/DiskSystemBlock.lean) in their indicated residues. At positive residue $i$ the corresponding target coordinate uses $h_{l+1}$ for $z_{lp+i}$. At zero it uses $h_l$. The [primitive construction](MandelbrotArea/DiskSystemApplication.lean) puts every $z_{jp}$ in $B_{0,k+1}$. For a weak frame, choose $J$ at least one more than the largest allowed $k$. If the orbit survives through $n+J$, every $z_{jp}$ through $j=n$ belongs to $B_{0,k+1}$. At sufficiently large periods [escape](MandelbrotArea/DiskSystemEscape.lean) also puts this disk inside the physical radius-five disk.

The relative closeness concerns a nested sequence at each residue. It does not give a lower bound on the relative distance between two different residues. That distinction matters for the missing uniform geometric estimates.

## A Euclidean estimate for primitive coverage

Lean proves [primitive_ample](MandelbrotArea/PhysicalRoomAmple.lean) conditional on a single [physical improvement](MandelbrotArea/PhysicalRoomImprove.lean). The estimate is open. It applies to the actual finite disks of the previous section.

Fix a primitive period $p$ at $c$. At $c$ start with a full frame, meaning one pair of charts carrying the entire marked orbit. Use the same bounds $b$ on its parameter windows. At $c$ itself or on the frontier of a depth-$n$ window, take a weak frame with those bounds and the block of disks above. Let $K=B_{0,k+1}$ in the physical plane, $d=\operatorname{diam}K$. It lies in the radius-five disk in both applications. We need a separated quadratic-like restriction $f_x^p:U\to V$ such that
$$
 K\subseteq U,\qquad D(0,\alpha d)\subseteq U,\qquad
 V\subseteq D(0,Cd),\qquad D(y,\alpha d)\subseteq V\quad(y\in\overline U).
$$
Here separated means that the images $f_x^i(U)$ for $0<i<p$ are pairwise disjoint and miss $V$. The constants $\alpha,C>0$ must be common across periods and initial bounds. The required accuracy of the block and minimum depth can depend on $b$. It suffices that this assertion hold at arbitrarily large primitive periods for the given parameter.

### Why a physical gap gives the chart bounds

The [normalized radius calculation](MandelbrotArea/PhysicalRoomBounds.lean) puts the source radius $a$ and target radius $a^2$ between $\alpha d_0/2$ and $2Cd_0$, where $d_0=|A|d$. Indeed $0,z_p$ belong to $K$. Apply Cauchy or Schwarz to the two physical charts and their inverses at their respective centers. Their normalized derivatives satisfy the square relation by the return equation. Hence
$$
 a\ge\alpha/(4C),\qquad d_0\le 8C/\alpha^2.
$$
The radius-five bound gives $d\le10$.

For the [subdisk bound](MandelbrotArea/PhysicalRoomCollar.lean) write $F$ for the inverse physical target chart and $H=1-|F|$ on $\overline U$. Then $H(z_p)=1$. For $|y-w|<\alpha d/2$ apply [Harnack](MandelbrotArea/PhysicalRoomLocal.lean) to the real part of $1-\overline{F(w)}F(z)$ on $D(y,\alpha d)$. This gives $H(y)\le6H(w)$. If $H$ were arbitrarily small, connectedness would give arbitrarily many levels $8^{-j}$. Points realizing different levels are separated by at least $\alpha d/2$. After dividing by $d$ this contradicts [packing in a fixed disk](MandelbrotArea/PhysicalRoomPacked.lean). Thus one strict inner radius works for every chart.

### Where uniformity enters

At $c$, the initial full frame permits as many steps as desired. The geometric estimate gives a new full frame with [common bounds](MandelbrotArea/PhysicalRoomSizes.lean). Fixing these bounds now gives a single allowance $J$ for every frontier test. Survival through $n+J$ keeps the whole itinerary through $n$ in $K$, so the same geometric estimate gives a strict frame through $n$. This is exactly the replacement criterion. In particular there is no assumption on escape time, path choices or parameter derivatives in the geometric estimate. Obtaining the requisite physical separation from the primitive dynamics is the remaining problem along this route.

## Finite lifetime for primary lifts

At a full separated return of period $p=m+1>1$, Lean proves [Tower.lifetime](MandelbrotArea/PrimaryLiftLifetime.lean). Fix any path with endpoints among $z_0,\ldots,z_{p-1}$ and interior missing all these marks, where $z_j=f^j(0)$. Endpoints may coincide. Push $z_p$ to zero by a homeomorphism $P$ supported compactly in the interior of the initial central piece. A [primary lift](MandelbrotArea/PrimaryLiftMarked.lean) takes a class to any marked class with some representative projecting to the original class by $P\circ f$. Homotopies fix endpoints, and only the open path has to miss the marks.

For every such starting class there is a threshold after which **all** chains end at a [peripheral class](MandelbrotArea/PrimaryLiftPeripheral.lean). That means the final class has a representative in every neighborhood of its initial endpoint. The threshold works for all these pushes, and may depend on the starting path and return.

* Intersect the nested compact pieces at each residue. The union $C$ of these cores is [forward invariant and contains the critical orbit](MandelbrotArea/PrimaryLiftInvariant.lean). Keep short endpoint intervals in the respective initial disks and [clear the cores](MandelbrotArea/PrimaryLiftPrepare.lean) from the compact middle by radial deformations away from the single mark in each disk.
* [Change the push](MandelbrotArea/PrimaryLiftChange.lean) using contraction of the quotient in the central chart. [Lift a homotopy](MandelbrotArea/PrimaryLiftRepresentative.lean) by squaring, using continuity at zero to handle critical endpoints. At each stage a [deeper push](MandelbrotArea/PrimaryLiftDeep.lean) fixes the preceding compact middle path and preserves the pieces already used. Thus the next middle really lifts the preceding one by $f$. The resulting [chain](MandelbrotArea/PrimaryLiftChain.lean) lifts one fixed middle path by $f^n$. The two tails gain at least one level of depth every $p$ steps.
* In a disk missing $C$ the branch of the inverse iterate through any lifted point is univalent and omits $C$. On a short subinterval beginning there, [omitted value distortion](MandelbrotArea/PrimaryLiftLocal.lean) bounds the change in distance to any chosen point of $C$ by a factor of four. Connectedness and compactness give a [common starting depth](MandelbrotArea/PrimaryLiftConfined.lean) at which the entire lifted middle stays in the initial disk, independently of $n$.
* [Disjointness](MandelbrotArea/PrimaryLiftEnclosed.lean) now places the second tail in the same disk as the first. Scaling by an arbitrarily small positive factor in its chart centered at the label gives the peripheral representatives.

This argument uses only the original polynomial for the middle of each lift. Its conclusion is qualitative. A width bound for the finite disk systems, and hence the uniform physical estimate in the preceding section, remains open.

## Transport to the closed window

Lean proves [closed_lifetime](MandelbrotArea/PrimaryMotionWindow.lean). Fix chart bounds $b$ and a full separated return at $c$, of period $p=m+1>1$. For all depths $n$ above a threshold depending only on $b$, take any $x$ in the closure of the depth-$n$ parameter window through $c$. Every weak frame there, with any push supported compactly in its physical target carrying $z_p(x)$ to zero, has finite primary lifetime.

1. The frame targets each contain $0,z_p$ and miss the other marks. At one parameter two sufficiently deep weak frames have a [common push](MandelbrotArea/PrimaryMotionWeak.lean) by the connected intersection result. Contraction in a centered disk chart shows [independence of the push](MandelbrotArea/PrimaryMotionPocket.lean).
2. For a weak limit at $x$, choose a push with compact support in the limiting target. Include a small closed ball about $z_p(x)$ in the chosen support bound. The enlarged compact set [persists](MandelbrotArea/PrimaryMotionCompact.lean) in the nearby targets along the convergent family. Move $z_p$ back inside that ball, composing with the fixed push. Move the ordered marks themselves using disjoint local rotations. The resulting family of positions $A_t$ and pushes $P_t$ along a short segment $x_t$ requires frames only at the endpoints.
3. To transport the projection of an upstairs path $\rho$, [lift the square root](MandelbrotArea/PrimaryMotionLift.lean) of
   $$
   P_t^{-1} A_t P_0 f_{x_0}(\rho(u))-x_t
   $$
   starting at $\rho(u)$. The zero set is fixed because the critical value of the pushed map is a label. Extension by zero is continuous. Each endpoint follows its assigned label, since the ratio to a nonzero label has constant sign. Undoing $A_t$ gives a marked homotopy, so [the primary relation transfers](MandelbrotArea/PrimaryMotionStep.lean). Reversing the segment gives equivalence.
4. [Local constancy](MandelbrotArea/PrimaryMotionConnected.lean) follows by applying this construction along every convergent ultrafilter. Connectedness of the window closure now suffices. No path to a prescribed boundary point inside the window is required.

The [remaining estimate](MandelbrotArea/PrimaryMotionGeometry.lean) can now be stated for a **single polynomial** with a finite block, and a push compactly supported inside its smallest central disk closing the marked orbit with finite primary lifetime. One must still construct a separated quadratic-like restriction with the uniform Euclidean bounds above. If this holds for all sufficiently large periods, [ample_of_finite](MandelbrotArea/PrimaryMotionGeometry.lean) proves the original coverage inequality in the primitive branch. The geometric estimate, the satellite branch and the closed-form area remain open.

## One closing push for the finite exterior maps

For a block as above let $N=8p$ and let $D_i^u$ be the closed disk at residue $i$ after $u$ primary inverse steps. Its depth is $k$ plus the number of departures from residue zero. Write $D^u$ for their union and $M$ for the original $p$ marks. Choose a push $P$ supported in $K\subset\operatorname{int}D_0^N$ and put $F=P\circ f$. [Lean verifies](MandelbrotArea/FiniteExteriorAgree.lean)
$$
 F^{-t}D^u=f^{-t}D^u,\quad F^{-t}\operatorname{int}D^u=f^{-t}\operatorname{int}D^u,\quad F^t=f^t\text{ off }f^{-t}\operatorname{int}D^u
 \qquad(t+u\le N).
$$
Indeed $f^j K\subset\operatorname{int}D^u$ for every $j<t$. Any first encounter with $K$ forces both iterates inside the removed region, by induction. Thus all geometric tests use the polynomial even on the boundary.

Before filling additional disks the one-step inverse marks are exactly $M\cup(-M)$. Each [inverse disk](MandelbrotArea/FiniteExteriorFibers.lean) contains just its designated inverse mark. [Homotopy lifting](MandelbrotArea/FiniteExteriorRepresentative.lean) keeps every inverse mark for an arbitrary iterate of $F$, including when endpoints are extra inverse marks.

A path between distinct labels has [no return](MandelbrotArea/FiniteExteriorRaw.lean) to its marked class by a positive primary lift. Such a return could be repeated, contradicting finite lifetime. At time $p$ a lift with primary endpoints has the same two endpoints as its projection. Thus in a family with at most one class per distinct ordered pair, the projection and its primary lift cannot both belong to that [family](MandelbrotArea/FiniteExteriorChord.lean). Constructing an appropriate family from the geometric tests and proving the uniform room estimate are still required.

## Disjoint rays at all sufficiently late times

Lean proves [MarkedBlock.has_slits](MandelbrotArea/LateAccessSeed.lean). Write $F=P\circ f$ for the marked closing map. There is a sequence of rays $a_j$ satisfying $F a_{j+1}=a_j$, starting at marks and missing all marks thereafter. Every sufficiently late group of $p$ consecutive rays is disjoint, simple, escapes to infinity and starts at all $p$ marks. The [same conclusion](MandelbrotArea/LateAccessWindow.lean) holds from any prescribed simple seed that starts at a mark, misses the other marks and never returns to its initial mark, with $a_0(t)=-t$ for large $t$. The general seed used for existence starts at a leftmost mark. Avoiding a particular diagram of arcs requires a suitable choice of seed.

Here is why the waiting time exists.

1. [Lift one ray at a time](MandelbrotArea/LateAccessSequence.lean) from the predecessor of its marked start. The square root extends by modulus at a critical endpoint. Projection back to the seed gives simplicity and escape to infinity.
2. For $0<d<p$, the [meeting parameters](MandelbrotArea/LateAccessCompact.lean) of $a_0,a_d$ lie in a compact set away from the starting ends. For large $t$, the real part of $F^d(-t)$ tends to positive infinity, ruling out escaping meetings with the negative tail.
3. At a meeting, join the two initial portions by reversing the second. The resulting marked class is [locally constant](MandelbrotArea/LateAccessNear.lean). Move both endpoints slightly and bridge the tips by a straight segment inside a ball free of marks. Compactness makes the [lifetime bound uniform](MandelbrotArea/LateAccessUniform.lean) over this whole family, even with infinitely many crossings.
4. A meeting of $a_i,a_{i+d}$ would project to one of those initial meetings. Its joined prefixes give an $i$-step primary chain. They have distinct endpoints and cannot be peripheral. Thus [all such meetings cease](MandelbrotArea/LateAccessApart.lean) after a finite time. Take a common threshold over the finitely many offsets.

The waiting time can exceed the duration of the finite exterior tests. Only the marked map is used for these late rays. No equality with polynomial iterates beyond the proved range is needed.

## Joining lifted paths and doubling walk lengths

Write $M_j=F^{-j}M$ with $F=P\circ f$. Let $X$ consist of horizontal paths whose class can avoid the open ray $a_i$ for every sufficiently large $i$. Each test can use a different representative. The [join theorem](MandelbrotArea/MarkedJoinJoins.lean) in Lean gives two closure properties.

* If a family avoids the seed and every member has a representative obtained by joining lifts of family members at points in $M_1\setminus M$, it is contained in $X$.
* A finite join of $j$-step lifts of members of $X$, at points of $M_j\setminus M$, belongs to $X$ if the two outer endpoints are primary.

To test against $a_{i+j}$, lift each witness for $a_i$ while retaining every inverse mark and both actual endpoints. The intermediate joining points are off the test ray by projection, so the [new representatives splice](MandelbrotArea/MarkedJoinSkips.lean). The threshold in the second assertion need only dominate finitely many thresholds.

An edge at depth $j$ joins distinct points by a path projecting under $F^j$ to a member of $X$. **Assume** that any two members of $X$ with the same ordered endpoints are homotopic relative to those endpoints off the marks in the open interval. This includes coincident endpoints. Lean proves that every walk at depth $j p$ between distinct primary marks has [at least $2^j$ steps](MandelbrotArea/MarkedJoinDoubling.lean), hence at least 32 after five periods.

1. No edge at depth $t+p$ joins two distinct points of $M_t$. Project it by $F^t$. This gives a path in $X$ by the join theorem. It has the same endpoints as its projection by $F^p$, which is also in $X$. Uniqueness and finite lifetime make that last projection peripheral. [Lifting a peripheral class](MandelbrotArea/MarkedJoinPeripheral.lean) keeps it peripheral even relative to all the inverse marks, so the original edge would have equal endpoints.
2. A run between points of $M_t$ with no internal visit to $M_t$ [collapses](MandelbrotArea/MarkedJoinCollect.lean) to one depth-$t$ edge if its endpoints differ. Project the actual paths by $F^t$ and join through $M_p\setminus M$. Discard runs that return to the same vertex. The [shortened walk](MandelbrotArea/MarkedJoinShorten.lean) uses at most half as many edges. No chosen sheet needs to survive filling.

Lean also [counts](MandelbrotArea/MarkedJoinSize.lean) $(p-1)2^t+1$ inverse marks and $2^t$ inverse images of each unmarked point. Uniqueness for the late family, geometric realization of the joins, compulsory sets of edges for the metric argument, and the width estimate remain to be proved.

## From separate slit tests to a single class

Lean proves [MarkedBlock.unique_late](MandelbrotArea/SlitFoldUnique.lean) assuming a local construction, [Foldable](MandelbrotArea/SlitFoldLocal.lean), for each sufficiently late ray. It suffices to work with one ray at a time. In any open neighborhood of its image including its initial mark, find a continuous plane map $D_i$ fixing the marks and sending the unmarked plane off this open ray and all marks. It stays in the neighborhood on points there and is the identity elsewhere. Off the open ray require a deformation from the identity to $D_i$ with the same support and preserving marked points and the unmarked complement of the ray separately. No condition at infinity is imposed.

Choose a disjoint window past the thresholds of two paths of $X$. Write $Y=\mathbb C\setminus M$ and $U$ for $Y$ minus the open slits of this window.

1. For the current ray, take as neighborhood the complement of all the other closed rays. [Apply the deformation](MandelbrotArea/SlitFoldPass.lean) to the witness avoiding this ray. Postcompose its marked homotopy by $D_i$ to get $\gamma\sim D_i\gamma$ for the original path. [Composition](MandelbrotArea/SlitFoldComposite.lean) gives one map $D$ taking $Y$ into $U$ and preserving the class of each path that passes the individual tests.
2. For any two horizontal paths with the same endpoints, [bridge the original paths](MandelbrotArea/SlitFoldCaps.lean) near each common endpoint $a$. Interpolate continuous logarithms of their differences from $a$ along the open tail interval and exponentiate. Distance to $a$ never exceeds the larger of the two original distances. This gives joint continuity at the endpoint even with unbounded winding. Choose sufficiently short tails to miss all other marks.
3. Apply $D$ to the bridges and the two middle paths. These four sides form a compact continuum in $U$. Its [entire hull](MandelbrotArea/SlitFoldHull.lean) misses the excluded rays, since each escapes to infinity without meeting the frontier. Intersect with a large ball and take the component containing the continuum. The hull criterion there gives one disk chart. [Extend](MandelbrotArea/SlitFoldExtension.lean) from the four sides across the middle rectangle in this chart by Tietze extension and [paste](MandelbrotArea/SlitFoldPaste.lean) to the two folded bridges.

This identifies the two folded paths and hence the two original classes. It also works for loops. Constructing the local deformations, finding a seed for the geometric family and the subsequent width argument are separate tasks.

## A lifted strip with a detour around the mark

Lean proves [Rays.ribbon](MandelbrotArea/RayStripInduction.lean). Suppose the original ray is the centerline of an open strip in the unmarked plane, with coordinates $(s,v)\in(0,L)\times(-L,L)$. It extends continuously to the initial mark at $(0,0)$ and escapes to infinity at $(L,0)$. Require a continuous family of paths from $(r,-r)$ to $(r,r)$ in physical coordinates for $0<r\le\epsilon<L$, missing all marks and the open ray, collapsing to the mark at radius zero. The paths can leave the strip. Then every prescribed successive lifted ray has such a strip and such a detour, even at critical steps.

* Write $C$ for the old chart. [Lift the strip](MandelbrotArea/RayStripLift.lean) through $F(z)=P(z^2+x)$, choosing the branch $C'$ matching one point on the prescribed next ray. Nonzero square roots have constant relative sign on the connected open axis, so the entire centerline matches. At a critical end use the modulus to extend continuously by zero.
* [Lift the detour](MandelbrotArea/RayStripBypass.lean) starting at $C'(r,-r)$. The lift $K_r$ ends at $\pm C'(r,r)$ with [one sign](MandelbrotArea/RayStripSide.lean) for all positive radii. In the positive case this is already a new detour.
* In the negative case continuity forces the new mark to equal its own negative. It is zero. [Concatenate](MandelbrotArea/RayStripRepair.lean) $K_r$, the vertical path from $-C'(r,r)$ to $-C'(r,-r)$ in the opposite strip, and $-K_r$. All three collapse continuously. The middle segment projects across the old slit, but it cannot hit the new one. Such a hit would [identify opposite points](MandelbrotArea/RayStripOpposite.lean) over the same chart coordinate by injectivity of $C$, forcing a zero inside the unmarked strip.

This argument works one quadratic step at a time. It requires no bound on how often the negative case occurs. The next task is to turn one such strip into a deformation supported inside an arbitrary neighborhood of the ray.

## Removing the rays one at a time

Lean proves [Ribbon.foldable](MandelbrotArea/RayFoldRibbon.lean). Thus [MarkedBlock.unique_of_ribbon](MandelbrotArea/RayFoldRibbon.lean) needs the strip and bypass only on the simple seed. With seed avoidance and the lift-and-join realization of the family, the same file proves the 32-step bound without a separate hypothesis about uniqueness or later rays.

Fix any open neighborhood $O$ of the entire ray, including its initial mark. [Narrow the strip](MandelbrotArea/RayFoldTaper.lean) to closed intervals of transverse half-width $w(s)$. Use the minimum of $s$, $L-s$ and half the distance in coordinates to the points outside $O$ together with $(L,0)$. This width is positive for $0<s<L$ and equals $s$ near zero. Include a whole collapsed interval at $s=0$. The [resulting map](MandelbrotArea/RayFoldPanel.lean) to the plane is proper since the far end escapes. Its only multiple fiber is the initial interval.

For a sufficiently small $\delta>0$ the bypasses of radii at most $\delta$ lie entirely in $O$ and $w(r)=r$ there. At level $s$, replace the transverse interval by the path down one edge to $r=\min(s,\delta)$, around the bypass at $r$, and back along the other edge. This [replacement](MandelbrotArea/RayFoldConnect.lean) fixes the two side edges and all values on the collapsed end. Off the slit, [slide](MandelbrotArea/RayFoldSlide.lean) each point transversely to the side on which it lies and then trace the replacement path from that end back to the specified parameter. This never encounters the open slit, and the homotopies on both sides agree all along the collapsed end.

[Closed-map descent](MandelbrotArea/RayFoldDescent.lean) extends the replacement continuously by the identity to the plane, and the deformation to the complement of the open slit, including all marks. The resulting plane map need not extend continuously to infinity. The lift of a geometric diagram to this setting, the compulsory edge sets and the analytic width comparisons still remain to be proved.

## Starting from a framed diagram

[MarkedBlock.steps_of_diagram](MandelbrotArea/SeedStripSteps.lean) derives the distance of at least 32 at depth $5p$ from the same lift-and-join realizations and the following diagram hypothesis. The diagram $K$ contains the marks and some representative of each required class. After inversion $z\mapsto 1/(z-A)$ about a real point outside $K$, the diagram is [framed](MandelbrotArea/SeedStripRadial.lean).

* It is compact. Through any nonmarked point runs a connected portion away from the marks, with a mark in its closure.
* Near a nonmarked point the complement is covered by two connected sides, both of whose closures contain the nearby diagram.
* Near a mark there is a coordinate with nonzero derivative, centered there and with continuous local inverse. Contracting a nearby point of the complement radially by any positive factor at most one in this coordinate keeps it in the complement.

Lean now [constructs the seed](MandelbrotArea/SeedStripDiagram.lean) with its strip and local detour.

1. The component containing the inverted infinity touches the diagram. Contact at an ordinary point propagates to nearby points of the diagram along a side meeting the component. Thus contact is open and closed on each connected portion away from the marks and [reaches a mark](MandelbrotArea/SeedStripContact.lean).
2. In the local coordinate choose a point of this component near that mark. A small ball about its coordinate value, and every contraction of the ball toward zero, stay in the component in these coordinates. The [derivative test](MandelbrotArea/SeedStripSegment.lean) now puts a short straight segment in the component, apart from its marked end.
3. Inside that component [move the other end](MandelbrotArea/SeedStripMove.lean) to the inverted infinity with a translation and rotation near the end. Invert back and change time to obtain exactly the negative real tail. A thin rectangle around the segment gives the chart. The local [V-shaped detour](MandelbrotArea/SeedStripDetour.lean) uses coordinates $r(2|u|-1,u)$ for $-1\le u\le1$. It crosses the axis at the negative coordinate $-r$, missing the open ray.

The explicit hypotheses on the diagram still need to be supplied by the metric construction. The theorem does not assume disjointness of arbitrary chosen representatives or of all the lifted strips.

## Separating fibers with one cut

Let $M$ be the primary marks, $M_j=F^{-j}M$, and $G_j$ the [graph](MandelbrotArea/SingleCutBasic.lean) on $M_j$ obtained by lifting the full family of paths passing all sufficiently late tests. Edges have distinct endpoints. Even if the projected ends are initially allowed to coincide, Lean [proves they differ](MandelbrotArea/SingleCutInject.lean).

For a finite walk in $G_{j+1}$ off zero, choose one late ray whose $j$-th successor starts at $P(x)$. For each edge lift the homotopy to its avoidance witness through all $j+1$ steps. The resulting one-step image misses the successor ray, including its start. This uses both the open-path condition and avoidance of zero at the vertices. The compact one-step image of the concatenation has entire-function hull missing $P(x)$, since the ray escapes. A [continuous square root](MandelbrotArea/SingleCutHull.lean) of $P^{-1}(z)-x$ on this hull therefore separates opposite points. Equal one-step images force equal endpoints.

Two consequences will be useful.

* [A fixed pair of distinct endpoints](MandelbrotArea/SingleCutFixed.lean) determines at most one class relative to **all** the marks of $M_j$, given uniqueness at the base. Prescribing just one endpoint can allow branching at intermediate visits to zero.
* [Diagonals pull back](MandelbrotArea/SingleCutDown.lean). Suppose two distinct neighbors of a vertex can reach one another off that vertex. The desired conclusion is an edge between them with different base labels. It suffices to show this in $G_0$. To transfer one step, retain the component of the middle vertex after deleting zero, adjoin zero, and [send all other vertices to zero](MandelbrotArea/SingleCutRetract.lean). An edge stays an edge or collapses to a point. On the retained set projection is injective and reflects adjacency by lifting from a nonzero end. When the middle vertex is zero, use the component containing the detour itself.

These arguments require no assumption on how all edges lift together. The diagonal at the base, the use of disjoint groups of forced crossings and the analytic width estimates are separate steps.

## Forced groups of crossings

The [base diagonal](MandelbrotArea/BaseDiagonalMain.lean) is proved. Take a two-edge route through a mark and a detour avoiding that mark. Fix a common late window for the finitely many edges. For each later test ray, use the two-edge route if its middle mark differs from the ray's start and use the detour otherwise. Every internal join of the chosen route is now away from the closed test ray.

To [bypass](MandelbrotArea/BaseDiagonalBypass.lean) such a join we need two representatives in the same marked class. One runs in the complement of the window and the other misses the test ray. Fold the first once more, preserving its class. Near the join choose a trim time so the corresponding points of the marked homotopy all stay off the test ray. While moving the trimmed path along the homotopy, append its trim track back to the initial position. The new endpoint stays fixed and is the folded image of an unmarked point near the join. Do the same on the other side, in reverse. Apply the fold to a small punctured-disk path to [connect](MandelbrotArea/BaseDiagonalConnect.lean) the two new ends inside the window complement and off the test ray. Uniqueness for the fixed window identifies the resulting classes across all late tests. This proves the diagonal without requiring simultaneous avoidance of all those rays.

[MarkedBlock.crossings](MandelbrotArea/ForcedCrossingMain.lean) now gives the following result under the same hypotheses on the finite diagram and its realizations as the distance estimate. Suppose a walk at depth $jp$ joins distinct primary marks $a,z$. Then there are at least $2^j$ **disjoint finite groups of edges**, with these properties.

* Every walk in that family from $a$ to $z$ uses an edge in each group. The [positions can be chosen distinct](MandelbrotArea/ForcedCrossingSelect.lean), even on walks with repetitions.
* Each group consists of edges from one center. Their images have a common initial label and distinct terminal labels different from that initial one. Two groups cannot share even an unoriented edge.
* Prescribing the two distinct lifted endpoints determines the marked class before any extra marks are filled.

Choose a shortest walk in the full late graph. Each of its vertices except the target is [compulsory](MandelbrotArea/ForcedCrossingCount.lean). A bypass of an internal vertex would give a diagonal shortening the walk. The group at a compulsory vertex consists of possible last departures toward $z$. Any two distinct neighbors in that group are joined off the vertex through $z$, giving distinct labels by the lifted diagonal. A shared edge in opposite directions would give a walk missing one of the two compulsory vertices. Finally restrict the groups to edges actually in the family being tested. No diagonal hypothesis is needed on the restricted graph.

For $j=5$ this supplies 32 groups. The result handles marked classes. Applying it to strips of positive width still requires the physical disk correspondence, the diagram and realizations, and analytic estimates of mass and width.

## A holomorphic covering of the whole exterior

The width argument takes place in the exterior with infinity deleted. It needs a covering of the unbounded exterior, since adding an auxiliary outer boundary can introduce another boundary interval. Lean now proves [Surface.disk_cover](MandelbrotArea/DiskCoverMain.lean). If $U\subset\mathbb C$ is open, connected and omits a ball of positive radius, and $x\in U$, there is a holomorphic $P$ on the open unit disk with $P(0)=x$, image exactly $U$, and the topological covering property. It admits holomorphic sections on every simply connected open subdomain through every point above it. Neither smoothness nor a finite number of complementary components is required.

1. Invert about the center of an omitted ball, translate and scale to arrange $0\in U\subset\mathbb D$.
2. Consider disk self-maps fixing zero with the stated section property, temporarily allowing values outside $U$. The identity qualifies. [Minimize the derivative norm](MandelbrotArea/DiskCoverCompact.lean) at zero by Montel. For each individual section test at $z$ take the limit of sections through $z$ using the same ultrafilter as for the projections. Moving evaluation keeps both the right inverse equation and the chosen point. At zero that equation rules out derivative zero.
3. If $P(a)\notin U$ and $c^2=a$, insert the [degree-two disk map](MandelbrotArea/DiskCoverImprove.lean) $T(z)=m_a(m_c(z)^2)$ where $m_c$ is the disk involution interchanging zero and $c$. Each section misses $a$ and lifts through $T$ by a holomorphic square root with the required sign. But $T$ fixes zero with derivative norm $2|c|/(1+|c|^2)<1$. Thus a minimizer maps into $U$.
4. Any small ball in $U$ meeting the image is in the image, so connectedness gives surjectivity. Undo the normalization. Two sections on the same connected patch whose images meet agree by local injectivity and the identity principle. Their distinct images give the [open sheets](MandelbrotArea/DiskCoverEven.lean) of a covering.

The next steps for measuring spans require the transformations between sheets and continuation through analytic collars at the finite ends.
## Changing sheets on the disk

For the covering $P:\mathbb D\to U$, [Projection.lift](MandelbrotArea/DiskLiftRaise.lean) lifts a holomorphic map from any simply connected open domain into $U$ through a prescribed point of a fiber. A continuous lift obtained by covering theory is analytic because $P$ has analytic local inverses. On a connected open patch, [two lifts agreeing at one point](MandelbrotArea/DiskLiftUnique.lean) agree everywhere.

This gives the [deck transformations](MandelbrotArea/DiskLiftDeck.lean) without a classification of the fundamental group. Lift $P$ through itself. Lifting again with the initial values reversed produces the inverse, by uniqueness in each order of composition. The resulting maps act freely and transitively on each fiber. At any fixed interior point a sufficiently small displacement forces the identity by local injectivity of $P$.

Each such map on the disk is a [rotation times a disk involution](MandelbrotArea/DiskLiftForm.lean). Recenter at the preimage of zero and apply Schwarz to the map and its inverse. [ClosedDeck](MandelbrotArea/DiskLiftBoundary.lean) includes the analytic continuation to a neighborhood of the closed disk, with bijectivity on the closed disk and preservation of its circle. For two lifts on a connected open domain, one such map takes the first to the second on the whole domain. This makes the change of sheet available on boundary arcs without claiming that $P$ itself continues across the entire circle.
## Unrolling a collar

Let $C$ be a univalent chart of a disk on $|z|<R$ with $R>1$. Suppose $C(\overline{\mathbb D})$ misses $U$ and a full annulus immediately outside it lies in $U$, in the sense of [Port](MandelbrotArea/EndStripBasic.lean). For a small positive $\varepsilon$ lift
$$
 s\longmapsto C(w(s)),\qquad w(s)=\exp(-2\pi i s),\qquad 0<\Im s<\varepsilon
$$
to the disk through $P$. Lean proves [injectivity of the lift](MandelbrotArea/EndStripUnroll.lean), denoted by $u$. Indeed choose continuous logarithms $L$ of $P-C(0)$ on the disk and $B$ of the divided difference $(C(z)-C(0))/z$ on the chart, including zero. The function $L(u(s))+2\pi i s-B(w(s))$ has exponential one, so is constant on the strip. Equal values of $u$ give equal values of $w$ by injectivity of $C$, then equal arguments $s$ by this identity.

The [stabilizer of this lifted collar](MandelbrotArea/EndStripShift.lean) acts by precisely the integral shifts of $s$. If two lifts meet, their arguments there differ by an integer. The shift relates the two lifts everywhere by uniqueness. Conversely each integral translate is another lift, so one closed deck map realizes the shift. A nonzero shift cannot fix an interior point.

At every real $x$, $\lvert u(s)\rvert\to 1$ as $s\to x$ in the strip. The projection of each compact subdisk stays away from the omitted point $C(w(x))$. To get an actual arc on the unit circle one still needs analytic continuation of the lift through its lower boundary.
## Recovering the boundary from the modulus

[Port.reflect](MandelbrotArea/EdgePoissonReflect.lean) proves that the lifted collar extends analytically through each real point $x$. On a ball centered at $x$ its extension $g$ agrees with $u$ above the real line and satisfies $g(z)\overline{g(\bar z)}=1$. Consequently $|g|=1$ on the diameter and $|g|>1$ on the lower half. The proof does not assume any control of the boundary argument.

Translate $x$ to zero. On a small closed disk put $h=\log |u|$ above the real line and zero elsewhere. The [modulus limit](MandelbrotArea/EdgePoissonPatch.lean) makes this continuous after shrinking to avoid zeros. Form an analytic function $G$ on the open disk whose real part extends continuously to $V$ with the given values $h$ on the circle. To prove this [Dirichlet result](MandelbrotArea/EdgePoissonTrace.lean), bound the data at a point $b$ of the circle by
$$
  h(b)\pm\left(\delta + A\,2(R^2-\Re(z\bar b))\right).
$$
On the circle the multiplier of $A$ is $|z-b|^2$, so for any positive $\delta$ a large enough $A$ works. These real affine functions are harmonic. Positivity and reproduction transfer both inequalities to the Poisson integral in the disk. This gives unrestricted convergence at $b$.

Put $q(z)=G(z)-\overline{G(\bar z)}$. The modulus of $u\exp(-q)$ extends to the closed upper half disk by $\exp(h(z)+V(\bar z)-V(z))$, with boundary value one on both the semicircle and the diameter. By the [maximum and minimum principles](MandelbrotArea/EdgePoissonRigid.lean), the zero-free analytic function $u\exp(-q)$ is constant there in the interior. Thus $u=b_0\exp q$ with $|b_0|=1$, providing the required extension. The radius is local because zeros on the upper side could give reflected poles farther below.
## Open arcs of lifted ends

Use [EndLift](MandelbrotArea/LiftedArcEnd.lean) to keep an unrolled collar together with its analytic continuation. The map on the real line is forced by continuity. Its image $I$ lies in the unit circle and is called $\mathrm{shore}(u)$ in Lean. It is connected and relatively open there.

To see this, fix a point on the line and any neighborhood $V$ of that point. The lift is analytic there and cannot be locally constant since the modulus is one on the line and smaller above it. Its [open image](MandelbrotArea/LiftedArcOpen.lean) contains a neighborhood of the boundary value, with the disk side covered by $u(V\cap S_\varepsilon)$ and the circle covered by $u(V\cap\mathbb R)$. The strict modulus inequality below the line comes from reciprocal reflection. This proves relative openness. The disk side can be restricted to an arbitrarily thin band by shrinking $V$.

If two traces meet on the circle, the two image neighborhoods intersect inside the disk. The [overlap on the upper sides](MandelbrotArea/LiftedArcMeet.lean) gives these conclusions.

* Two disjoint lifted collars have disjoint open arcs.
* The parametrization of each arc is one-to-one. Otherwise disjoint neighborhoods at two distinct real arguments would contradict the injectivity upstairs.
* By reflection and the three modulus ranges, each local continuation is injective on a smaller neighborhood, so its derivative is nonzero on the line.

Each integral period acts on the boundary by the [same shift](MandelbrotArea/LiftedArcPeriod.lean) as on the interior. Conversely, if a deck translate meets the arc of a lift of the same collar, its action between the two parametrizations must be a single integral shift. In particular these two arcs coincide after the translation. Disjoint physical annuli give disjoint lifted open arcs for different labels. Disjointness of the **closures** needs another argument.
## Endpoints in a finite chart

Cut the circle at a point $b$ of a third open arc. This pole is outside the closures of the first two, by their disjointness and relative openness. Lean uses the [Cayley coordinates](MandelbrotArea/ShoreChartBasic.lean)
$$
 C_b(z)=i\frac{b+z}{b-z},\qquad B_b(t)=b\frac{t-i}{t+i}.
$$
The first map carries the disk to the upper half-plane. The restriction to the circle minus $b$ has inverse $B_b$ on the real line. The [real image of each arc](MandelbrotArea/ShoreChartSegment.lean) is a bounded open interval $(l,r)$, by compactness of the closure away from the pole and connectedness of the arc. Its two endpoints on the circle are exactly $B_b(l)$ and $B_b(r)$.

Any deck transformation fixing three distinct points on the circle is the identity on the closed disk. For the form $v(a-z)/(1-\bar a z)$, the [fixed point equation](MandelbrotArea/ShoreChartFixed.lean) is quadratic. Comparing the three equations forces $a=0$ and $v=-1$. These observations allow us to test whether endpoints can coincide across different lifted ends.
## Disjoint closures

Suppose two open arcs $I$ and $J$ belonging to lifts of analytic collars are disjoint, with a third lifted arc disjoint from both. Lean proves their [closures are disjoint](MandelbrotArea/ClosedShoreMain.lean). This statement includes two different lifts of the same physical hole.

Take a pole on the third arc and let $g$ be the one-period deck shift of $I$. It maps $I$ and its closure to themselves, so $g^2$ fixes each endpoint. A contact $a$ of the two closed arcs would be an endpoint of both. In the finite chart the two open intervals then fill a punctured neighborhood of $a$ on the circle.

Now $g^2J$ is disjoint from $I$ and approaches $a$. Hence it [meets](MandelbrotArea/ClosedShoreOverlap.lean) $J$ and is equal to $J$ by the lift dichotomy at that end. Thus $g^4$ fixes every endpoint of both arcs. There are at least three different endpoints, which forces $g^4$ to be the identity. But $g^4$ acts on $I$ by a shift of four in an injective parametrization. This contradiction excludes the contact.

The conclusion is pairwise. It asserts no positive lower bound on the distances across an infinite collection of different pairs.
## A dilation for one turn around a hole

For a lifted arc $I$ write $L=B_b(l), R=B_b(r)$ as in the finite chart above. With $R$ itself as pole, let
$$
 M(z)=C_R(z)-C_R(L).
$$
This sends the disk bijectively to the upper half-plane, with inverse $w\mapsto B_R(w+C_R(L))$. In the original real coordinate the [formula on the circle](MandelbrotArea/ShoreAxisLine.lean) becomes
$$
 M(B_b(t))=\frac{(r^2+1)(t-l)}{(r-t)(r-l)}.
$$
Consequently $I$ maps onto the positive axis. Points of the circle outside its closure map to the negative axis, including the whole closed arc of any different lift under the disjointness hypotheses.

Let $g$ act on the lifted collar by adding one to the unrolled coordinate. This deck map [fixes both endpoints](MandelbrotArea/ShoreAxisFixed.lean). Interchanging them would give a fixed point on the open arc by the intermediate value theorem, impossible for a nonzero shift. The coordinate $M$ is a constant multiple of $(z-L)/(z-R)$. Taking the ratio of the differences from the two fixed points in the fractional linear formula for $g$ cancels the denominator depending on $z$. Thus
$$
 M(gz)=k M(z).
$$
Evaluation at coordinate one gives $k>0$ and $k\ne1$. [EndLift.has_circuit](MandelbrotArea/ShoreAxisCircuit.lean) proves this with any second disjoint open arc to provide a pole for the initial finite chart. Taking a logarithm will turn this scaling into a translation.

## A height-one strip with positive period

Define $Z(z)=\log(M(z))/\pi$ on the disk using the logarithm of argument in $(0,\pi)$ on the upper half-plane. The [strip and inverse](MandelbrotArea/ShoreStripMaps.lean) are conformal and inverse between the disk and $0<\Im w<1$. On the chosen ideal arc the chart is analytic and bijective to the real axis. On the circle beyond the two endpoints the [opposite arc](MandelbrotArea/ShoreStripAxis.lean) has imaginary coordinate one. This last assertion is a boundary value, with no analyticity claim for the principal logarithm there.

For the unrolled physical collar $u$ the composite $f=Z\circ u$ maps the real line into itself, the upper band into the strip, and has
$$
 f(s+1)=f(s)+\log(k)/\pi .
$$
To determine the sign, take the [difference quotient from above](MandelbrotArea/ShoreStripSign.lean) at real $x$. Its real part is $\Im f(x+iy)/y>0$. Hence $\Re f'(x)\ge0$ on the real line. The restriction is nondecreasing and $k\ne1$, so [the period is strictly positive](MandelbrotArea/ShoreStripPositive.lean). This fixes the orientation needed when comparing a thin band in the physical collar to one in the normalized strip.

## Comparing thin collars in both coordinates

Put $F(s)=Z(u(s))$. For every $\delta>0$, the preimage of the strip $0<\Im z<\delta$ inside the unrolled collar contains a sufficiently low **whole** band. And the image of any $0<\Im s<\delta$ inside the original collar contains a whole band in strip coordinates.

For the first assertion, continuity at the base gives inclusion in a neighborhood on the upper side. For the second, use the analytic inverse of the strip coordinate and the fact that the lift covers a disk-side neighborhood of each point of its open boundary arc. In either direction the desired set is invariant under one positive real period. [Compactness over one period](MandelbrotArea/StripCollarCompact.lean) and reduction by integer translations give [uniform heights](MandelbrotArea/StripCollarMain.lean). These heights depend on the end and the requested band.

At a point of the open arc the projection has an [analytic extension with nonzero derivative](MandelbrotArea/StripCollarOpen.lean). Compose the local inverse of $u$ with $s\mapsto C(\exp(-2\pi i s))$. The disk side is covered by that local lift, so this extension agrees there with the projection. On the real line of the normalized strip the inside limits therefore parametrize exactly the [physical boundary circle](MandelbrotArea/StripCollarFace.lean) in its chart.

Write $w=\log k/\pi>0$ and let $\Pi$ denote the physical projection in the normalized strip. It is periodic on the open strip. On some band $0\le\Im z<\eta$ one has the [exact fiber criterion](MandelbrotArea/StripCollarFiber.lean)
$$
 \Pi(x)=\Pi(y)\quad\Longleftrightarrow\quad x-y\in w\mathbb Z .
$$
Indeed every point there comes from $F$, the chart $C$ is injective, and a full turn in the annulus translates $F$ by $w$. This is a local embedding of the cylinder at the end. Embedding the whole lower half of the cylinder requires separation from all other lifted arcs.

## Comparing two ideal intervals

Let $I,J$ be two lifted arcs with disjoint closures and let $M_I,M_J$ be the half-plane coordinates from their ordered endpoints. There are [positive real numbers](MandelbrotArea/OppositeSpanExist.lean) $0<a<b$ and $k>0$ such that $J$ occupies $(-b,-a)$ in the first chart. For $w=M_I(z)$,
$$
 M_J(z)=-k\frac{w+b}{w+a}.
$$
The [identity](MandelbrotArea/OppositeSpanChange.lean) follows by multiplying through and canceling differences in the Cayley maps. The sign of the imaginary part inside the disk proves $a<b$. Reversing the arcs replaces $a,b$ by $k,kb/a$. A deck change scales both radii by one positive constant. Thus the opposite interval has the same horizontal length $\log(b/a)/\pi$ in the strip under [reversal](MandelbrotArea/OppositeSpanSwap.lean) and [deck translation](MandelbrotArea/OppositeSpanSlide.lean).

At any point of the open disk compare the ratios $q_I=\mathrm{Re}(M_I)/\mathrm{Im}(M_I)$. Their ordering is independent of the sheet. In the first coordinate the [exact comparison](MandelbrotArea/OppositeSpanRank.lean) is
$$
 q_I>q_J\quad\Longleftrightarrow\quad |w|^2+2b\mathrm{Re}(w)+ab>0.
$$
In particular if $q_I\ge0$ then $q_J<0$.

The [stabilizer of an unordered pair](MandelbrotArea/OppositeSpanFree.lean) is trivial. A deck map preserving both arcs individually fixes their ordered endpoints, hence at least three boundary points. A map interchanging them has square the identity. A disk involution would fix an interior point, which forces the identity by uniqueness of lifting. This applies also to two different lifts above the same hole.

## Embedded lower half-cylinders

Take at least three analytic holes with disjoint physical collars. For the end of label $i$ write $F_i$ for the normalized strip projection and $w_i$ for its positive period. The exact physical covering and collar data give [a family of strip charts](MandelbrotArea/HalfCylinderBuild.lean). In particular, the following properties hold without a width bound.

* The physical images $\Omega_i=F_i(\{0<\Im z<1/2\})$ are [pairwise disjoint](MandelbrotArea/HalfCylinderMatch.lean).
* The map $F_i$ is [bijective](MandelbrotArea/HalfCylinderEmbed.lean) from $0\le\Re z<w_i,\ 0<\Im z<1/2$ onto $\Omega_i$. Its derivative is nonzero on the open height-one strip.

For the first claim, pull any coincidence to the covering disk by one deck change. The ratio for each chosen arc is $\cot(\pi\Im z)>0$ at the corresponding strip point. This is impossible for distinct arcs by the preceding comparison. Hence the labels agree and the deck change preserves the arc when we started from one chosen lift. For the second claim, a deck change preserving its arc fixes the ordered endpoints and therefore [translates the whole strip](MandelbrotArea/HalfCylinderShift.lean). Evaluating at a single sufficiently low point and using the thin-collar criterion forces this translation to be an integer multiple of $w_i$. A half-open period has just one representative.

This proves that the lower cylinders can be removed disjointly when estimating the area of the remaining region in the covering metric. The measure estimate on that region is a separate step.

## Weak cycles through one fixed dynamical straightening

Take an infinite-return parameter $c$, a connected quadratic-like restriction of $Q_c^n$ for $n>0$, and one principal straightening $h$ to $Q_w$. There is [a single constant](MandelbrotArea/WeakPullbackNear.lean) $C\ge1$ for the inverse chart that works for every period. If a point of $Q_w$ returns after $m>0$ turns with multiplier $\mu$ of norm less than two, then its preimage returns after $nm$ turns of $Q_c$ with multiplier norm at most $C$.

Indeed $|Q_w^m(y)-p|\le2|y-p|$ near that point $p$. The conjugacy holds on a neighborhood through this finite number of turns. Apply the distortion estimate for triples to $h^{-1}$ and pass to the [limit of the difference quotients](MandelbrotArea/WeakPullbackBasic.lean). This step includes boundary points of the filled sets. It uses no derivative of the straightening.

For a desired excess $\eta>0$ choose $N$ with $(1+\eta)^N>C$. If $|\mu|$ is sufficiently close to one, then $|\mu|^N<2$. Apply the same estimate for $mN$ turns. The physical multiplier for $nm$ turns has norm at most $C^{1/N}<1+\eta$ and is strictly repelling by infinite returns. This gives [one threshold for every period](MandelbrotArea/WeakPullbackPower.lean). Therefore [arbitrarily weak cycles in this one straightened quadratic give coverage at the original parameter](MandelbrotArea/WeakPullbackMain.lean).

The [joint proof with the straightening construction](swarm/straightening/WeakJoint.lean) gives the contrapositive directly for every connected restriction. If coverage fails, the restriction has a straightening with a uniform positive lower bound on the excess of **all** periodic multiplier norms above one. The bound can depend on the restriction. See the [replay instructions](swarm/straightening/README.md#weak-repellers-after-straightening).

This removes any need to transport parameter disks back through a fixed prefix when weak cycles are available. Existence of the required cycles in a general satellite nest remains open in this proof.

## The covering metric in the plane and on strips

On the unbounded exterior $U$ take the holomorphic disk projection $P$. Define the density by
$$
 \lambda(P(z))|P'(z)|=2/(1-|z|^2).
$$
The [disk Schwarz inequality in both directions](MandelbrotArea/CoverMetricPick.lean) makes every disk automorphism an isometry for this density. Applying this to a deck map between any two preimages proves [independence of the preimage and strict positivity](MandelbrotArea/CoverMetricPull.lean).

At each point $a$ we get a [local analytic coordinate](MandelbrotArea/CoverMetricLocal.lean) $v$ with $v(a)=0$, $v'(a)\ne 0$ and $\lambda=2|v'|/(1-|v|^2)$ on a neighborhood. This is a local inverse of $P$ followed by a disk automorphism. A [test disk](MandelbrotArea/CoverMetricTest.lean) $f$ with image in $U$ satisfies $\lambda(f(0))|f'(0)|\le 2$ by lifting it to the disk. When $U^c$ is compact the affine test centered at $z$ of radius $|z|/2$ gives $\lambda(z)\le4/|z|$ for all sufficiently large $|z|$.

For an end strip $F$ the [exact pullback](MandelbrotArea/CoverMetricStrip.lean) on $0<\Im s<1$ is
$$
 \lambda(F(s))|F'(s)|=\pi/\sin(\pi\Im s).
$$
Indeed the [Cayley transform](MandelbrotArea/CoverMetricCayley.lean) carries the disk density to $1/\Im Z$ and $Z=\exp(\pi s)$. The logarithm of the strip density has [zero differential on the middle line](MandelbrotArea/CoverMetricExp.lean). These are local identities needed for a global estimate on core area.

## Curvature and the middle line

For $h=\log\lambda$ write $A=h_x-i h_y$. Then $dh_z(w)=\Re(A(z)w)$. In a local disk coordinate $v$ differentiating $\log 2+\log|v'|-\log(1-|v|^2)$ gives the [field formula](MandelbrotArea/MetricFieldFormula.lean)
$$
 A=\frac{v''}{v'}+\frac{2\overline v v'}{1-|v|^2}.
$$
We can choose $v$ with $v(z)=0$. The first term is holomorphic, the numerator of the second vanishes at $z$ and the denominator there is one. Thus the [derivative of the field](MandelbrotArea/MetricFieldSmooth.lean) recovers the exact area density
$$
 (\partial_x+i\partial_y)A(z)=4|v'(z)|^2=\lambda(z)^2 .
$$
This uses the convention for the complex differential operator in [FaberPolar](MandelbrotArea/FaberPolar.lean). On any strip $F$ the [middle line calculation](MandelbrotArea/MetricFieldTop.lean) gives
$$
 A(F(s))F'(s)=-F''(s)/F'(s),\qquad \Im s=1/2,
$$
because the real differential of $h(F(s))+\log|F'(s)|$ is zero there. The next question is the period of a logarithm of $F'$ along this line.

## The signed contribution from a middle line

For the end projection $F$ of period $w$ take a [logarithm](MandelbrotArea/StripWindingLog.lean) $L$ of $F'$ on the full strip. Its increment $L(s+w)-L(s)$ is constant since $F'$ is periodic. To determine it use the adjusted lift $D$ of the physical chart $C$, writing $c=-2\pi i$. They satisfy
$$
 F(D(t))=C(\exp(ct)),\qquad D(t+1)=D(t)+w .
$$
On the real axis $D'$ is nonzero and has nonnegative real part. Thus over one [sufficiently low horizontal segment](MandelbrotArea/StripWindingAxis.lean) of length one, the principal logarithm of $D'$ is continuous. Choose a logarithm $J$ of $C'$ on the enlarged physical disk. Differentiating gives
$$
 L(D(t))+\log D'(t)-J(\exp(ct))-ct-\log c
$$
with constant exponential one. Comparing the endpoints proves [the exact increment](MandelbrotArea/StripWindingJump.lean) $L(s+w)-L(s)=-2\pi i$ everywhere.

Let $B$ agree with the differential field $A$ of the preceding section on the projected middle line. There, $B(F(s))F'(s)=-L'(s)$. Integration over one period gives the [signed flux](MandelbrotArea/StripWindingFlux.lean)
$$
 i\int_0^w B(F(x+i/2)) F'(x+i/2)\,dx = -2\pi .
$$
Only the behavior on this line enters the formula. The planar integral over the removed region still needs a cutoff near the physical boundary and a change of variables.

## The flux of a removed half-cylinder

Let $B$ be a complex field on the plane, once continuously differentiable over the reals. For the chosen end $i$ suppose it vanishes on the image of some low band $0<\Im s<\eta$ and agrees with the log density field on the projected middle line. Write $D=\partial_x+i\partial_y$. Then the [total signed integral](MandelbrotArea/StripFluxMain.lean) over the open lower half-cylinder $\Omega_i$ satisfies
$$
 \int_{\Omega_i} DB\,dA = -2\pi .
$$
The [holomorphic change of variables](MandelbrotArea/StripFluxPull.lean) sends the integral to that of $DG$ on one half-open period for $G=(B\circ F_i)F_i'$. The factor $|F_i'|^2$ is exactly the Jacobian. The [trim](MandelbrotArea/StripFluxTrim.lean) to a strictly positive lower height removes only points where the integrand is zero.

We can now [include the seams](MandelbrotArea/StripFluxSeam.lean) in the source rectangle. The real [divergence theorem](MandelbrotArea/StripFluxTile.lean) applied to $G$ and $iG$ gives the four boundary integrals. The bottom vanishes and the vertical integrals cancel by periodicity. The surviving top integral is exactly the signed contribution from the previous section. This uses no injectivity on the middle line.

## Area of the full core

For a finite layout of $p$ holes let $K$ be the part of the exterior left after removing all open lower half-cylinders, and let $\lambda$ be the covering metric of curvature $-1$. Lean proves [integrability and the bound](MandelbrotArea/CoreCutoffMain.lean)
$$
 \int_K \lambda(z)^2\,dA(z)\ \le\ 2\pi p .
$$
The estimate is independent of the periods, the sizes of the holes and the sizes of their collars. It concerns hyperbolic area on the exterior.

The two collar comparisons do different jobs. The images of sufficiently thin physical collars lie in the lower cylinders, so [the core is closed in the plane](MandelbrotArea/CoreCutoffNear.lean). Conversely a sufficiently low strip at each end lands where [the inner cutoff vanishes](MandelbrotArea/CoreCutoffLow.lean). Choose this smooth cutoff $\chi$ equal to one near $K$ and all projected middle lines.

Given a compact $T\subseteq K$, let $h=\log\lambda$ and $A=h_x-i h_y$. Take a smooth nondecreasing transition $b$ from zero to one and shift it far enough that $b(h-s)=1$ near $T$ and all middle lines. This gives [one plane field](MandelbrotArea/CoreCutoffAssembly.lean) $B=\chi b(h-s)A$. It is zero outside some large disk by the test disk estimate at infinity. For $D=\partial_x+i\partial_y$, the [product rule on the core](MandelbrotArea/CoreCutoffSign.lean) gives
$$
 \Re DB=b(h-s)\lambda^2+b'(h-s)|A|^2\ge0 ,
$$
with equality to $\lambda^2$ on $T$. The integral of $DB$ on the plane is [zero by Green's formula](MandelbrotArea/CoreCutoffCompact.lean). It vanishes on the holes, while the removed half-cylinders each contribute $-2\pi$. Their [finite sum](MandelbrotArea/CoreCutoffRegion.lean) leaves $2\pi p$ on $K$. Thus every such $T$ has area at most $2\pi p$. [Exhaustion by balls](MandelbrotArea/CoreCutoffExhaust.lean) gives the full statement, including the end at infinity.

This supplies the area budget for a counting argument. To count long opposite intervals one still has to put disjoint regions of sufficient area inside $K$.

## Identifying passages under the covering

An [ordered passage](MandelbrotArea/CorePassageBasic.lean) consists of two distinct lifted ends $I,J$. They may belong to one physical hole. Its span is $\log(q/p)/\pi$ when the opposite interval in the $I$ half-plane is $(-q,-p)$. A change of [deck representative](MandelbrotArea/CorePassageRel.lean) preserves the span, as does reversal.

At a point of the covering disk suppose $I$ has strictly larger rank than every competing arc and this rank is negative. A point of a removed half-cylinder has a lift with positive rank. Since deck changes transport all the arcs, this proves [membership in the core](MandelbrotArea/CorePassageCore.lean).

There is a convenient way to identify the second arc as well. For the $I$ coordinate $Z$, take the boundary point whose coordinate is $-|Z|$. This choice is [equivariant](MandelbrotArea/CorePassageFoot.lean) because the half-plane coordinate changes only by positive scale. Require this boundary point to belong to $J$. Now any coincidence of projections gives a deck transformation matching $I$ by the unique maximum, then $J$ by the boundary point. The stabilizer of the pair is trivial.

Consequently the [whole selected region embeds](MandelbrotArea/CorePassageMatch.lean) and distinct ordered classes give disjoint images. The [two directions](MandelbrotArea/CorePassageDirection.lean) of each unoriented representative give different ordered classes even in the case of a return to the same physical hole.

## A charge for every opposite interval

Let the opposite interval be $(-q,-p)$ with $0<p<q$, put $a=\log p/\pi$, $b=\log q/\pi$ and $r=e^{\pi x}$. In the starting strip take the [open column](MandelbrotArea/CoreColumnBasic.lean)

$$
a<x<b,\qquad 0<y-\tfrac12<h(x)=\frac{r+pq/r}{2\pi(p+q)} .
$$

Since $(r-p)(q-r)>0$, we have $\pi h(x)\le 1/2$. Write $t=\pi(y-1/2)$. The inequality $2qr\sin t<2(p+q)r\pi h(x)=r^2+pq$ gives the [strict rank comparison](MandelbrotArea/CoreColumnScore.lean) with this opposite interval. Every other opposite interval misses the radius $r$, so $2\sin t<1$ suffices there. Thus [every point selects this pair](MandelbrotArea/CoreColumnGeo.lean), and the preceding injectivity and disjointness results apply.

The [area between the graphs](MandelbrotArea/CoreColumnArea.lean) and an [exponential primitive](MandelbrotArea/CoreColumnPrimitive.lean) give the exact Euclidean area scaled by $\pi^2$,

$$
\pi^2\int_a^b h(x)\,dx=\frac{q-p}{q+p}.
$$

When $b-a>2$ we have $q>200p$. The [scaled area](MandelbrotArea/CoreColumnQuantity.lean) then exceeds $99/100$ for each direction. This charge concerns the region near midheight. The full-height rectangles need a separate embedding argument.

## Counting all long passages

For a layout with $p$ physical holes, let $E$ be the number of passages of span greater than two, modulo deck transformations and reversal. The result is

$$
E\ \le\ \frac{16}{5}\,p.
$$

The proof needs no preliminary finiteness or bound on the strip periods. For any finite list of inequivalent passages, [use both directions](MandelbrotArea/CorePassageDirection.lean). Their projected columns are [disjoint measurable subsets of the core](MandelbrotArea/ColumnBudgetPatch.lean). Under the strip map the area density pulls back to $\pi^2/\sin^2(\pi y)$. [Integrability after the change of variables](MandelbrotArea/ColumnBudgetPull.lean) justifies comparison with the constant $\pi^2$. Thus each direction [uses more than $99/100$](MandelbrotArea/ColumnBudgetCost.lean) of hyperbolic area.

For a list of size $m$ the [combined charge](MandelbrotArea/ColumnBudgetCount.lean) gives $2m(99/100)\le 2\pi p$. The [quotient of all long passages](MandelbrotArea/ColumnBudgetLanes.lean) cannot be infinite since that would give finite lists of arbitrary size. Taking the whole quotient gives [the claimed bound](MandelbrotArea/ColumnBudgetFinite.lean).

This uses the covering and analytic collar data in the layout. It does not assume that the parameter family already realizes such a layout or that the long passages account for most of its horizontal length. Those questions are separate from the counting estimate.

## Counting each interval in one period

For each physical hole choose the first lift in the layout. All lifts of this hole are [deck equivalent](MandelbrotArea/BaseShiftCanon.lean) by matching a point in the thin collar. The [horizontal shifts](MandelbrotArea/BaseShiftPeriod.lean) that preserve the chosen end are exactly the integer multiples of its positive period. A change of scale in the half-plane moves the [logarithmic endpoint of a passage](MandelbrotArea/BaseShiftCarry.lean) by the same amount as every interior point in strip coordinates.

A period window $[s,s+w)$ therefore contains [exactly one left endpoint](MandelbrotArea/BaseShiftFrame.lean) per ordered orbit starting at this hole. Also, among points where the starting end wins, the [whole window projects injectively](MandelbrotArea/BaseShiftMatch.lean). Any collision would identify the physical labels and then give an integer shift inside one window.

Choose $s$ to be a left endpoint of any opposite interval. Then $s+w$ is another such endpoint. Neither can lie inside any open interval because distinct opposite intervals are disjoint. Thus [no interval is cut](MandelbrotArea/BaseShiftSeams.lean). The [normalized occurrences](MandelbrotArea/BaseShiftEntry.lean) correspond exactly to the two directions of each long passage. Their lengths are independent of all choices.

## How much length the long passages retain

Remove one unit from each end of every long interval, keeping its open middle. In a finite layout let $G_i$ be the part of the chosen period window of end $i$ outside the retained intervals. These sets are measurable. Writing $w_i$ for the periods and $u_j$ for the spans, the [exact decomposition](MandelbrotArea/WindowLengthDecomp.lean) is

$$
\sum_i w_i=\sum_i |G_i|+2\sum_j (u_j-2).
$$

Each unoriented class $j$ contributes [once in each direction](MandelbrotArea/WindowLengthCharge.lean). For any $x\in G_i$ no opposite interval can contain $x$ in its buffered middle, by [completeness of the list](MandelbrotArea/WindowLengthOccur.lean). Thus with $r=e^{\pi x}$, every opposite interval $(-q,-p)$ has either $p/r\ge e^{-\pi}$ or $r/q\ge e^{-\pi}$.

Charge the flat region with $x\in G_i$ and $0<\pi(y-1/2)<e^{-\pi}/2$. The [strict rank test](MandelbrotArea/WindowLengthReady.lean) holds against every competitor, including at horizontal endpoints. These regions project injectively into the core with disjoint images. Each uses at least $\tfrac12\pi e^{-\pi}|G_i|$ of hyperbolic area. The $2\pi p$ core budget gives both [length bounds](MandelbrotArea/WindowLengthLimit.lean)

$$
\sum_i |G_i|\le 4e^\pi p,\qquad
\sum_j (u_j-2)\ge \frac12\sum_i w_i-2e^\pi p
$$

for $p$ physical holes. These are statements about horizontal length. The embedding of the entire height above each retained interval needs a second rank comparison.

## Disjoint full-height rectangles

For each long unoriented passage, use one representative with opposite interval $(-q,-p)$. Above its buffered base take **all** heights $0<y<1$. The [full rectangles](MandelbrotArea/WideBandResult.lean) project injectively to the physical region with pairwise disjoint images. Their combined ordinary area in strip coordinates is at least $\tfrac12\sum_i w_i-2e^\pi p_{\rm holes}$.

Here is the distinction from the smaller regions used to count passages. The starting side need no longer win. Instead the [two largest ranks](MandelbrotArea/WideBandTop.lean) determine the unordered pair. Put $Z=e^{\pi(x+iy)}$, $r=|Z|$, $X=\Re Z$ and $Y=\Im Z$. On the [slightly larger base](MandelbrotArea/WideBandWide.lean) given by $4p<r$ and $4r<q$, both ranks multiplied by $Y$ [exceed $-2r$](MandelbrotArea/WideBandRank.lean). For an additional interval $(-b,-a)$ the rank times $Y$ is
$$
-\frac{r^2+(a+b)X+ab}{b-a}.
$$
Either $b\le p$ or $a\ge q$. In both cases this is [strictly below $-2r$](MandelbrotArea/WideBandOutside.lean), even using $X\ge-r$ throughout.

A collision identifies these two largest ranks as an unordered pair. The trivial pair stabilizer then [forces injectivity](MandelbrotArea/WideBandInject.lean). The argument permits equal ranks within the distinguished pair. It handles open strips and leaves the passage to the physical boundary for a separate argument.

## Reaching both physical boundaries

The same chosen passages have [pairwise disjoint compact images](MandelbrotArea/EndAccessBox.lean) on the **closed** buffered rectangles. This includes the endpoints of each vertical segment, both outer verticals and the four corners. The map is a continuous injection and has a [local analytic extension of nonzero derivative](MandelbrotArea/EndAccessRegular.lean) at every point, agreeing on the strip side.

Here is how to exclude new identifications along the two horizontal faces. At a boundary point of the lifted collar, the physical limit is $C(\operatorname{wind}(x))$ on the rim of a hole. The physical chart composed with winding is [locally open](MandelbrotArea/EndAccessRim.lean). All sufficiently close exterior points come from positive heights since the image of the closed unit disk misses the exterior. Thus the images of arbitrarily small interior neighborhoods contain a relative neighborhood on the physical side.

Both the lower line of the strip and the [appropriate part of its upper line](MandelbrotArea/EndAccessLid.lean) correspond to lifted collar arcs. The strip lift [has nonzero derivative](MandelbrotArea/EndAccessLift.lean) there, and near the strip only [interior points lift to the disk](MandelbrotArea/EndAccessSide.lean). We can therefore use the relative neighborhood property on both faces. If two boundary points had the same image, the two corresponding [interior images would meet](MandelbrotArea/EndAccessMeet.lean) in every pair of neighborhoods. This contradicts the open-rectangle result above. The strict horizontal enlargement is what makes the same argument work at the corners.

## Starting with analytic disks alone

[Holes.rectangles](MandelbrotArea/HoleLayoutMain.lean) takes a finite family of at least three disjoint closed disks, each given by a holomorphic injection on a slightly larger disk. It constructs a layout with the **same physical charts and exterior**. This supplies the finite set of long unoriented passages, the bound $16p/5$ on their number, the lower bound on their total buffered length and the disjoint continuous injections of the closed rectangles.

The two key input steps are elementary. By compactness and finiteness there is [room to enlarge all the charts](MandelbrotArea/HoleLayoutRoom.lean) without overlaps. The exterior stays connected as disks are removed. In a putative separation after one more removal, the [connected surrounding annulus](MandelbrotArea/HoleLayoutShell.lean) lies on one side. Adjoining the enlarged open disk to this side would [separate the previous domain](MandelbrotArea/HoleLayoutRemoval.lean).

The exterior now meets the hypotheses of the disk projection theorem. The enlarged charts [supply disjoint collars](MandelbrotArea/HoleLayoutPort.lean), so the lifted ends and circuits exist. The argument never requires a uniform positive lower bound on how much the input charts can be enlarged. It remains to implement the analytic parametrizations of the particular finite return disks and to compare the resulting layouts under the polynomial maps.

## Closed analytic disks under degree two

Suppose a quadratic-like map $f:U\to V$ has critical point $0$ and $K\subset V$ is a closed disk with a holomorphic chart injective past the rim. If $f(0)$ lies in the interior of $K$, [ClosedChart.pull](MandelbrotArea/ClosedChartMain.lean) parametrizes all of $U\cap f^{-1}(K)$ by a chart of the same kind centered at $0$.

First [recenter the target chart](MandelbrotArea/ClosedChartCenter.lean) at the critical value, then [pass into the target coordinate](MandelbrotArea/ClosedChartFactor.lean) in which the map is squaring. The resulting chart $g$ sends $0$ to $0$. On a slightly enlarged disk, $g(w)/w$ extends to a nonvanishing analytic function with an analytic square root $b$. The new chart $d(z)=zb(z^2)$ satisfies $d(z)^2=g(z^2)$. Equality of two values forces the arguments to be equal or opposite. Oddness and the unique zero give injectivity. Oddness also supplies [both preimages on the closed disk](MandelbrotArea/ClosedChartSquare.lean). Composing with the source coordinate [preserves this identity through the rim](MandelbrotArea/ClosedChartPull.lean).

Only an interior critical value is needed at each step. The radius of analytic continuation may decrease with depth.

## Disjoint rectangles for the primary return disks

[Block.rectangles](MandelbrotArea/AnalyticPieceMain.lean) applies to a finite return block with $p=m+1\ge3$ labels. For each stage $0\le u\le8p$ it uses precisely the holes of [FiniteExteriorBasic](MandelbrotArea/FiniteExteriorBasic.lean) at that stage. The disk at label $i$ has chart center $f_x^i(0)$, where $f_x(z)=z^2+x$. The layout covers the complement of the union of these disks.

The resulting family of long passages is finite with size at most $16p/5$. Its closed rectangles map continuously and injectively, with pairwise disjoint images. Their buffered intervals retain total length at least

$$
\frac12\sum_{i=0}^{p-1} w_i-2e^\pi p,
$$

where $w_i$ is the horizontal period in the strip of height one at that label.

The base layer uses a scaled chart. For each successive layer the [marked itinerary puts the critical value in the previous interior](MandelbrotArea/AnalyticPieceBasic.lean), so the complete pullback has an enlarged analytic chart. The [physical branches transport these charts](MandelbrotArea/AnalyticPiecePointed.lean), with distinct labels disjoint even at different depths. The [stage bound](MandelbrotArea/AnalyticPieceSystem.lean) ensures there are enough turns to mark all centers. No independent layout or rectangle hypothesis remains in this step. The estimates apply stage by stage. They leave open the comparison of periods at different stages and the polynomial crossing estimates needed for uniform separation.

## Comparing widths by integration

Let $f$ be analytic on $0<\Im z<h$ and satisfy $f(z+p)=f(z)+q$, where $p>0$ and $q$ is real. Write $I(t)$ for the integral of $\Im f(x+it)$ over $0\le x\le p$. Integrating around a [rectangle between heights $s,t$](MandelbrotArea/StripMeanRect.lean) gives

$$
I(t)-I(s)=(t-s)q.
$$

The two vertical integrals cancel except for the translation increment. If the image lies in $0<\Im z<H$, then [taking interior heights to the two ends](MandelbrotArea/StripMeanIdentity.lean) gives $hq\le pH$. If the image height tends uniformly to zero at the bottom, $q>0$ since $I(h/2)>0$.

Two [consequences for lifts](MandelbrotArea/StripMeanMain.lean) use strips of height one.

* An injective lift with $q>0$ whose image contains the full strip $a<\Im z<b$ satisfies $(b-a)p\le q\le p$. For the first inequality apply the same bound to the [inverse on this smaller strip](MandelbrotArea/StripMeanInverse.lean).
* If the lift sends the lower end to the lower end and the increment is an integer multiple of a positive target period, that integer is positive. Thus the target period is at most $p$ even before computing the exact degree.

These facts require no continuous extension to the boundary. In applications to primary disks it remains to construct the appropriate lifts and verify their hypotheses.

## From a periodic physical strip to a width bound

The lower bands of a layout [approach the corresponding closed disk](MandelbrotArea/LowCollarGrow.lean) in the following uniform sense. The image of a sufficiently low band lies in any given open neighborhood of the disk. Conversely, adjoining the disk to the image of a positive lower band gives an [open neighborhood of the disk](MandelbrotArea/LowCollarOpen.lean). The proof uses the physical collar and the change of strip coordinates in both directions.

Now let $F$ be holomorphic on $0<\Im z<h$, periodic of period $p>0$, with values in the physical exterior. Suppose $F$ approaches the disk at label $i$ in the same sense. [Approaches.width](MandelbrotArea/LowCollarMain.lean) gives
$$
h\,w_i\le p.
$$
In particular $F$ need not be injective.

Choose a low representative of one point and [lift the map](MandelbrotArea/LowCollarBasis.lean) through the strip of this end. A low connected band stays below height $1/4$ since the lower-half fibers are exactly horizontal translations and no height $1/4$ can occur there. The same fiber property then gives the uniform lower-end condition on the lift. A translation by $p$ on the source gives an integer multiple of $w_i$ on a low fiber. [Uniqueness propagates that translation](MandelbrotArea/LowCollarPeriod.lean) to the entire strip. The integral comparison forces the integer to be positive, which suffices for the inequality.

## Quadratic width comparison along the return cycle

Write $p=m+1\ge3$ for the period. Let $w_i^{(u)}$ be the width of the primary disk at label $i$ after $u$ inverse steps. For a marked finite block and $u+\ell\le8p$, [AtStage.transfer](MandelbrotArea/ReturnWidthTransfer.lean) proves

$$
w_i^{(u+\ell)}\le 2^{N(i,\ell)} w_{i+\ell\bmod p}^{(u)},
$$

where $N(i,\ell)$ counts occurrences of label zero in the $\ell$ visits starting at $i$. For [one full turn or less](MandelbrotArea/ReturnWidthCycle.lean) the factor is at most two. The statements allow independent choices of covering and analytic parametrizations at every stage. The proof uses the actual quadratic map.

For [one step](MandelbrotArea/ReturnWidthMain.lean), write $K$ for the source disk and $J$ for its image. On the entire target strip take an analytic root $g$ with $g^2+c$ equal to the projection. The strip misses $c$. The root takes values in the source exterior because all source disks map into target disks. The full preimage of $J$ is $K\cup(-K)$. For any open neighborhood $V$ of that union, the image of $V\cap(-V)$ is open, contains $J$ and [all roots above it lie in $V$](MandelbrotArea/ReturnWidthNear.lean).

At the central disk $K=-K$. One target turn can change the sign of the root, so use two turns. Away from the central disk $K$ and $-K$ are disjoint. One sign of the root approaches $K$ by connectedness of low bands. Changing sign would force a sufficiently low band to meet both separated neighborhoods. Thus [a single turn suffices](MandelbrotArea/ReturnWidthBound.lean). Applying the preceding strip estimate gives the claimed factors.

This controls how much the widths can grow under inverse steps. It leaves the lower comparison for nearly coincident nested holes open.

## A period bound from the outer disk charts

[AtStage.initial_width](MandelbrotArea/AnnulusTurnWeak.lean) gives, for each stage $0\le u\le8p$ of a finite block of period $p\ge3$,
$$
\frac{\log(1/R)}{2\pi}\,w_i^{(u)}\le1,\qquad R=b.r^2<1.
$$
Here $b$ denotes the initial weak geometry. The bound holds for every choice of stage layout, every label and every admissible slice.

Each closed hole is contained in $G_i(\overline D_R)$ inside its open leg chart $G_i(\mathbb D)$, which [misses all the other holes](MandelbrotArea/AnnulusTurnLeg.lean). The round annulus $R<|z|<1$ therefore maps into the exterior. The point requiring proof is that one turn around this annulus represents exactly one period of the specified end.

Recenter the inner chart $C$ at $G_i(0)$. On a slightly enlarged disk the map $G_i^{-1}C$ has the form $z\exp B(z)$ with [a continuous logarithm of the divided difference](MandelbrotArea/AnnulusTurnChart.lean). In these coordinates the thin collar loop can be deformed into a round loop by [interpolating the exponents](MandelbrotArea/AnnulusTurnExp.lean). The homotopy avoids the center. Its compact image can be [pushed off the entire hole](MandelbrotArea/AnnulusTurnFill.lean) while both loops stay fixed. [Lifting the resulting square](MandelbrotArea/AnnulusTurnMove.lean) shows that one turn is preserved even though the basepoint may move. [The strip mean estimate](MandelbrotArea/AnnulusTurnMain.lean) now applies.

The width bound is uniform in the period. Its dependence on $b$ is still present. The remaining improvement seeks an absolute constant after taking enough returns.

## Uniform containment at later stages

[choose_clearance](MandelbrotArea/StripEndUniform.lean) fixes a height tolerance $\varepsilon>0$ and weak geometry $b$ **before** the block is chosen. There are $a>0$ and $0<r\le1/2$ such that in every block of accuracy $r$ and period $p\ge3$, for every $u\le8p$, every layout at $u$ and every label $i$,
$$
a w_i^{(u)}\le\min(\varepsilon,1/4),\qquad
K_i^{(0)}\subset V_i^{(u)}(a w_i^{(u)}).
$$
Here $V(t)$ is the union of the closed hole $K$ and the projection of the open strip of heights between zero and $t$. Thus the original holes are covered by thin neighborhoods of the later ones. There is no lower bound on $w_i^{(u)}$ in this argument.

For $0<t<1/2$ the [frontier of the filled strip](MandelbrotArea/StripEndMain.lean) is exactly the projected line at height $t$. Period reduction controls compactness away from height zero. In a slightly enlarged chart the shell outside $K$ is connected. It misses that level and meets the open strip image, which is relatively closed in the shell. This proves openness across the rim without requiring a continuous boundary parametrization of the strip projection.

At height $t=a w$, choose $0<a\le1/2$ with $4t\le1$. Balls of radius $t$ about the line lie in the embedded half, and their interiors do not overlap their own nonzero period translates. For $N a\ge3$, a [chain of at most $N$ steps](MandelbrotArea/StripEndRatio.lean) bounds the ratio of distances to any point of $K$ by $4^N$ along the level. The [maximum modulus principle](MandelbrotArea/StripEndMax.lean) then puts the open ball of radius $\operatorname{diam}(K)/(2\cdot 4^N)$ about each point of $K$ inside $V(t)$. Use this fraction as the block accuracy and the preceding period bound to choose $a$. This is physical containment. The comparison of the lifted regions requires a further argument.

## The exact image of a lifted inclusion

Suppose the later disks $D_i$ lie in the pairwise disjoint original disks $B_i$ with the same chart centers. This is [automatic for the centered stage layouts](MandelbrotArea/NestedLiftStage.lean). Write $\Omega_B\subseteq\Omega_D$ for the two exteriors and $P_B,P_D$ for their disk coverings. [NestedEnds.disk_map](MandelbrotArea/NestedLiftMain.lean) gives an analytic lift $P_D F=P_B$ and proves that $F$ maps the unit disk bijectively onto
$$
\{z\in\mathbb D\mid P_D(z)\in\Omega_B\}.
$$
In particular, the image contains every lift of every point of $\Omega_B$.

The [deformation lemma](MandelbrotArea/NestedLiftClear.lean) moves a compact trace avoiding the centers off all the closed disks while fixing a prescribed compact subset of the exterior. At every time the moving trace still avoids the centers. For [injectivity](MandelbrotArea/NestedLiftInj.lean), project a contraction of the image of a segment whose endpoints have the same $F$ value. Move that projected contraction into $\Omega_B$ fixing the boundary and lift again through $P_B$. Uniqueness on the four edges identifies the segment endpoints.

For surjectivity, project a segment from $F(0)$ to the desired point through $P_D$. [Move the path into $\Omega_B$](MandelbrotArea/NestedLiftDeform.lean) fixing both endpoints. During this motion it could cross some $D_i$. Move the whole square off those smaller disks with the boundary fixed, then lift the final path through $P_B$ and the square through $P_D$. The resulting endpoints agree. This second deformation avoids any assumption of radial nesting in the outer chart.

## A full horizontal band in the lift

For a pair of nested systems, suppose each $B_i$ is contained in the later filled strip of height $\alpha_i$ with $0<\alpha_i\le\varepsilon<1/4$. [choose_thin_ends](MandelbrotArea/NestedBandStage.lean) ensures this for centered stage comparisons at one block accuracy depending only on $\varepsilon$ and the weak data.

[ThinEnds.full_strip](MandelbrotArea/NestedBandMain.lean) gives an analytic injection $f$ of the height-one strip into itself matching the two projections for label $i$. Its image contains the entire horizontal band
$$
\alpha_i\le\Im z\le 1-\varepsilon .
$$
Near the bottom $\Im f<\alpha_i$. A source period translates $f$ by an integer multiple of the target period.

The geometric input is a [dichotomy for equal physical images](MandelbrotArea/NestedBandHeight.lean). Two strip representatives either share a label and height or their heights sum to more than one. Indeed, bring the two representatives to one disk point by a deck transformation. This preserves rank and hence height, since the rank at height $t$ is $\cot(\pi t)$. For distinct lifted ends with opposite radii $p<q$ and first coordinate $x+iy$, the [rank identity](MandelbrotArea/NestedBandRank.lean) gives
$$
(q-p)y(R_1+R_2)=-(x+p)^2-y^2-p(q-p)<0.
$$
It follows that no point of the specified band projects to an original hole. The exact image result then gives every representative in that band, by [conjugating the lift with the strip coordinates](MandelbrotArea/NestedBandImage.lean).

The integer translation factor still needs to be determined before this gives a two-sided comparison of the physical widths.

## Two-sided width and height control

The translation factor in the preceding construction is **one**. With original horizontal period $p$ and later period $q$, [ThinEnds.window](MandelbrotArea/StripBarrierMain.lean) gives a matched analytic injection $f$ with $f(z+p)=f(z)+q$. Write $a=\alpha_i$, $b=1-\varepsilon$. The [pointwise bounds](MandelbrotArea/StripBarrierBounds.lean) and [width comparison](MandelbrotArea/StripBarrierMain.lean) are
$$
 b\Im z\le \Im f(z)<a+\Im z,\qquad
 (1-2\varepsilon)p\le(b-a)p\le q\le p.
$$

To determine the integer, first write $f(z+p)=f(z)+nq$. Injectivity gives $n\ne0$. The inverse of one [compact segment at height $b$](MandelbrotArea/StripBarrierLine.lean) stays below some height strictly less than one. [Integer translation](MandelbrotArea/StripBarrierCap.lean) extends this bound to the whole line, regardless of sign. On a connected upper tail, the image is therefore entirely above or entirely below that line.

A [strict upper bound](MandelbrotArea/StripBarrierStrict.lean) for the imaginary part of an analytic function with real increment holds throughout the strip if it holds on both horizontal tails. A counterexample gives a global maximum on the remaining compact rectangle by periodicity. Apply maximum modulus to the exponential of the function times $-i$. Thus the image near the top [must be above height $b$](MandelbrotArea/StripBarrierHigh.lean), since $b$ is attained and the lower tail is below $a$. The horizontal mean then gives $n>0$. The same argument applied to $f(z)-z$ and $bz-f(z)$ gives the pointwise inequalities.

Finally take two target points at height $1/4$ separated by $q$. Both have inverse points, and both inverse heights are below $1/2$. They project to the same physical point. Their difference is $mp$ for an integer $m$, so [one target turn](MandelbrotArea/StripBarrierTurn.lean) gives $mn=1$. This proves $n=1$. The width bounds follow by integration on the strip and on the part covered by the inverse.

## Relative mass through eight returns

[choose_relative_mass](MandelbrotArea/StageMassMain.lean) gives the following estimate with a single accuracy chosen from the weak data and any $0<\varepsilon<1/4$. For a marked block of period $p\ge3$, let $W$ be the largest initial width. At **every** stage $u\le8p$, the disjoint physical rectangles constructed above have total horizontal length at least
$$
p\left(\frac{(1-2\varepsilon)^2}{4}W-2e^\pi\right).
$$
There are at most $16p/5$ rectangles. The estimate applies to the same closed charts that are continuous, injective and pairwise disjoint.

Indeed, [compare any two labels](MandelbrotArea/StageMassRelative.lean). Given an initial label $i$ of width $W$ and another label $j$, take $\ell\le p$ with $i+\ell=j\bmod p$. Nesting gives $w_i^{(\ell)}\ge (1-2\varepsilon)W$, and the inverse cycle estimate gives $w_i^{(\ell)}\le2w_j^{(0)}$. Nesting once more gives $2w_j^{(u)}\ge(1-2\varepsilon)^2W$. [Sum over $j$](MandelbrotArea/StageMassSum.lean) and apply the retained-length bound. The argument works for any initial layout and uses no compatibility between its covering and the later coverings.

For $\varepsilon=1/100$ the coefficient of $pW$ is $2401/10000$. To bound $W$ absolutely, an upper estimate for the very same rectangles is still needed.

## Testing a passage at a single point

[ThinEnds.base_lane](MandelbrotArea/MatchedSideMain.lean) gives a threshold comparison. If $\varepsilon\le 1/100$, every passage of span at least six at a later stage matches a passage of span **greater than two** in the original system. The latter belongs to the finite collection counted above. This threshold suffices for selecting the long classes. The physical path interpretation of the correspondence still requires a proof.

Use the same disk lift $F$ at both ends. Two sides match when the normalized heights at $z$ and $F(z)$ differ by at most $\varepsilon$ throughout the disk. The canonical strip comparison and the exact image of $F$ give matches [in both directions](MandelbrotArea/MatchedSideAlign.lean). Two distinct ends cannot both match a given one, by testing a source point of height $1/4$ and using the strict sum of heights. This also [preserves and reflects passage equivalence](MandelbrotArea/MatchedSideRel.lean) for both orders, even when the representatives use different inclusion lifts.

Let $P,Q$ be the later radii, so $Q/P\ge e^{6\pi}>10^6$. In the first half-plane coordinate [test the point](MandelbrotArea/MatchedSideProbe.lean) $1000P\,\mathrm i$. The first height is $1/2$, so this point has a preimage under $F$. Its two ranks are
$$
0,\qquad -\frac{(1000P)^2+PQ}{(Q-P)1000P}.
$$
Both have absolute value below $1/400$. By the [cosine difference bound](MandelbrotArea/MatchedSideCos.lean), both original ranks exceed $-1/25$ at that preimage. Write $p,q$ for the original radii and $x+iy$ for its first coordinate. The other rank formula gives
$$
x^2+y^2+pq < 2qy/25.
$$
[Completing the square](MandelbrotArea/MatchedSideLarge.lean) yields $q>625p$. Since $e^{2\pi}<625$, the original span exceeds two.

## Keeping the two end neighborhoods separate

For $0<r<1/2$ use the open filled strip $V_i(r)$ at each physical disk. In the covering disk use $L_X(r)$, the points of height less than $r$ on a specified lifted side $X$. The neighborhoods of distinct physical disks are disjoint. Each contains just its own mark and has a disk chart centered there.

Every exterior point over $V_i(r)$ [lies in a low band](MandelbrotArea/OpenCollarLift.lean) at a side of label $i$. The side is unique. A [connected lift](MandelbrotArea/OpenCollarStay.lean) remaining over that neighborhood cannot change to another such band, since it could not cross height $r$. The bands are [path connected](MandelbrotArea/OpenCollarPaths.lean). For matched sides, the inclusion lift sends $L_X(r)$ into $L_Y(r+\varepsilon)$, and [the corresponding inclusion](MandelbrotArea/OpenCollarNested.lean) holds for the physical neighborhoods.

A [relative clearance map](MandelbrotArea/OpenCollarClear.lean) moves any compact trace missing the marks into the open exterior. It fixes a prescribed compact part of the exterior while mapping every $V_i(r)$ into itself. Choose disjoint, smaller neighborhoods avoiding the fixed part and clear the disks one at a time. This additional control keeps the two ends of a trimmed homotopy in their own neighborhoods.

## Straightening a cap with unrestricted winding

A cap runs from a marked point to an unmarked tip inside a chart disk containing no other mark. Its direction at the mark need not exist. In disk coordinates write the path as $a(t)$ with $a(0)=0$. For $v=\max(u,t)>0$ use the deformation
$$
H(u,t)=\frac{t}{v} a(v).
$$
Set $H(0,0)=0$. The [norm bound](MandelbrotArea/OpenCapOrigin.lean) $|H|\le |a(v)|$ gives continuity even at the exceptional corner. At every positive path time the factor is positive. Both endpoints remain fixed.

[OpenCap.straighten](MandelbrotArea/OpenCapMain.lean) transports this deformation through the chart. Any two caps with the same tip are homotopic with fixed endpoints and open parts disjoint from all marks. The [radial cap](MandelbrotArea/OpenCapRay.lean) depends continuously on its tip, so one can use it when the tip moves.

## Moving the middle between the two caps

[CapJoin.moving](MandelbrotArea/CapJoinMain.lean) joins the first cap, a compact middle and the reverse of the final cap. Suppose the middle varies continuously and avoids all the marks, including at its two tips. Each tip can move in its own chart disk. Then the two resulting paths between marks are homotopic with fixed endpoints, for **any** allowed choices of caps at the beginning and end of the motion.

First [replace each cap](MandelbrotArea/CapJoinFixed.lean) with a radial one at the same tip. Then [splice the moving paths](MandelbrotArea/CapJoinTravel.lean) as a continuous family. The two marks can be equal. The proof fixes the seams at $1/4$ and $1/2$. [Changing time](MandelbrotArea/CapJoinReparam.lean) by a continuous map preserving the endpoints and the open interval preserves the marked homotopy class.

## The class determined by two lifted ends

Fix a continuous map $G$ of the open unit disk into the physical plane avoiding all marks. Suppose $G$ sends the two low bands $L_X(r)$ and $L_Y(r)$ into specified chart disks, each with a single centered mark. A [witness](MandelbrotArea/LowTipsBasic.lean) for a path class consists of a representative with caps in those chart disks and a compact middle of the form $G\circ v$, with the two tips of $v$ in the indicated low bands. Other paths in the class may leave the chosen neighborhoods.

For $0<r\le1$ there is [exactly one marked homotopy class](MandelbrotArea/LowTipsMain.lean) with such a witness. Straighten $v$ to the chord of its tips. Join corresponding tips inside each band, using the strip coordinates, and [slide the chord](MandelbrotArea/LowTipsSlide.lean) between them. The motion of the middle can be projected and capped by the preceding theorem. Neither convexity of the low bands in the disk nor a boundary extension of $G$ is required. The statement includes $X=Y$.

[Changing the lift](MandelbrotArea/LowTipsChange.lean) by a disk map preserves the witness when the two tips and the neighborhoods map appropriately and the physical projection agrees. The physical projection matters when there are several inverse sheets.

## Long path classes come from the initial finite list

For a physical layout of disjoint closed disks choose the indicated projection of its universal cover. The predicate [ByEnds](MandelbrotArea/ByEndsBasic.lean) allows any cutoff $0<r<1/2$ at the two lifted ends. The class is [independent of this choice](MandelbrotArea/ByEndsUnique.lean). Enlarge two cutoffs to their maximum and use uniqueness there. To reduce a cutoff, choose a fresh representative at the smaller height.

For nested layouts with the same marks and thin ends, [ThinEnds.by_ends](MandelbrotArea/ByEndsMain.lean) proves that a matched ordered pair specifies exactly the same set of marked paths in both layouts. Transfer a witness at height $1/4$ to the later layout at height $1/4+\varepsilon$ using the same physical path and the inclusion lift. Apply uniqueness in the later layout for the reverse implication.

Consequently, for $\varepsilon\le1/100$, **every later passage of span at least six specifies the same marked path class as an oriented member of the initial finite list**. This combines the one-point geometric test with invariance under a [common deck transformation](MandelbrotArea/ByEndsDeck.lean). Distinctness of the classes of inequivalent pairs, and the tests on actual paths that reach the boundary circles, require further arguments.

## Recovering the exact compact middles

Suppose two capped paths with the same marked endpoints are homotopic through marked paths. Write the homotopy as $H(u,t)$. The ends of the two paths are capped in the same two open sets $U,V$. A cut parameter $s$ is good at $u$ when
$$
H(u,s/4)\in U,\qquad H(u,1-s/2)\in V .
$$
These conditions hold for $s=0$ at every $u$, and for every $s$ at $u=0,1$. The [tube lemma](MandelbrotArea/TipCutTube.lean) gives a common positive $s_0$ and a neighborhood of the two ends in which every $s$ works. [Interpolate continuously](MandelbrotArea/TipCutChoice.lean) from $s_0$ to one in that neighborhood, taking value one at both ends.

[CapJoin.cut](MandelbrotArea/TipCutMain.lean) uses the resulting moving cuts to produce a square avoiding all marks. Its initial and final paths are exactly the two original compact middles. The two tips stay in their respective open sets. [Relative clearance](MandelbrotArea/TipCutClear.lean) moves this square into the exterior when the end neighborhoods are filled strips and the two middles already lie in the exterior. Both middles remain fixed.

## Detecting the equivalence of ordered passages

For a finite layout with pairwise disjoint closed islands, [Passage.related_iff_same](MandelbrotArea/TipLiftMain.lean) proves the converse. Given paths represented by two ordered passages, they are homotopic in the marked plane with fixed endpoints **if and only if** a single deck transformation carries both lifted ends of one passage to their counterparts.

Choose a common cutoff and read the two physical labels from the endpoints. The moving-cut construction and clearance give an exterior square between the chosen compact middles. [Lift it](MandelbrotArea/TipLiftStart.lean) starting with the full first middle lift. At the far side [one deck map](MandelbrotArea/TipLiftFinish.lean) translates the second lift onto the lifted square. Both tips [remain in their original low bands](MandelbrotArea/TipLiftTracks.lean) throughout. This identifies the two sides under that same map. The argument with arbitrary ordered pairs also shows whether the two lifted ends coincide is independent of the representative.

This result concerns the full marked plane of the original layout. For an inverse covering one still has to identify the physical sheet while all additional marks are retained.

## Cutting the original path at any two interior times

The path class defined using fixed seams also applies to paths supplied with two interior cut times $a,b$. Use the affine clock from zero to $a$, then $a$ to $b$, then $b$ to one. The clock [keeps all interior times interior](MandelbrotArea/CapClockMain.lean), including when $a=b$ and the middle is constant. Interpolation with the identity preserves the marked path class.

In particular, [cap_witness_parts](MandelbrotArea/CapClockMain.lean) accepts an original path avoiding the marks at interior times, whose initial and final tails lie in the two given neighborhoods. A lift of the closed middle with the specified low tips suffices to identify its class. The lift need only be defined on that middle.

## Reversal and peripheral paths

Reversing a capped path exchanges its two sides. [Changing its clock](MandelbrotArea/EndReversalWitness.lean) handles the shift of the two seams to $1/2$ and $3/4$. Consequently two passages are paired without regard to order exactly when the corresponding marked classes agree, possibly after reversing one.

A path is called peripheral when its class has representatives in every neighborhood of the initial mark. For any path represented by two lifted sides in the finite layout, the following are [equivalent](MandelbrotArea/EndReversalMain.lean).

* The path is peripheral.
* It is homotopic to its reversal in the marked plane.
* Its two lifted sides coincide.

A peripheral path has a representative inside one centered chart disk. There it agrees with its reversal up to homotopy by [comparing two caps](MandelbrotArea/EndReversalLoop.lean). An exchange of distinct sides cannot preserve a class since no deck transformation can flip a passage. For equal sides choose a constant exterior middle at a low point and identical radial caps. The resulting loop lies inside one disk with a single mark and shrinks there by positive factors. The two physical endpoint marks can agree even for distinct lifted sides.

## Projecting a path with all inverse marks retained

Let $Q$ be the iterate of the pushed quadratic and $M$ the target marks. Retain $Q^{-1}M$ in the physical plane. A [physical sheet](MandelbrotArea/PhysicalSheetBasic.lean) is a continuous $G$ on the open disk with $Q\circ G$ equal to the target projection. For the caps use the full preimages of the two target neighborhoods. They need not be connected.

[FullClass.project](MandelbrotArea/PhysicalSheetMain.lean) sends the complete witness to the target at the same height. When the marks form the indicated nontrivial cycle, peripheral status is equivalent to equality of the two target sides even upstairs. One direction projects the homotopy. In the other direction a small representative lifts into a prescribed neighborhood by the [finite-fiber argument](MandelbrotArea/MarkedJoinPeripheral.lean).

Two inverse caps over the same marked chart disk with the same unmarked tip are homotopic with fixed endpoints. Project the caps, straighten and lift the resulting homotopy. On positive times the lift is [unique from its tip](MandelbrotArea/PhysicalSheetTip.lean), by [induction through the quadratic signs](MandelbrotArea/PhysicalSheetUnique.lean). Continuity gives agreement at the initial mark. In particular the initial inverse marks must be equal.

## Clearing the first tip track

The first tip of a moving middle traces a path between two exterior points. A clearance map preserving the pools could in principle change the homotopy class of that path. [Two successive constructions](MandelbrotArea/TipTraceBuild.lean) ensure it stays in its original class.

First move the compact square off the disks, keeping both end paths fixed. This motion avoids the marks. Next clear the whole trace of that motion by a map preserving every pool. Require the map to fix both end paths and the entire final image of the first motion. The original tip track and its image under the map are now [both homotopic to the same path](MandelbrotArea/TipTraceCompare.lean) with fixed endpoints.

[TipSquare.clear_project](MandelbrotArea/TipTraceMain.lean) applies this to a projected square. The first tip track in the cleared target square lifts through the pushed iterate with exactly its original two physical endpoints. This needs the homotopy lifting result for a single path, even when the inverse neighborhoods have several components.

## Recovering the physical inverse sheet

The two target sides do not record which inverse sheet carries the compact middle. [FullClass.compare](MandelbrotArea/SheetMatchMain.lean) proves that a homotopy avoiding **all** inverse marks determines both the ordered pair and the sheet up to a single target deck transformation.

Lift the cleared target square starting at the specified first middle. Its final row matches the second middle lift by a deck transformation $g$. The two low bands match under that same $g$. Following the first tip track in the first physical sheet $G$ gives a lift through the pushed iterate. By uniqueness it ends at the original second physical tip. Consequently $G\circ g$ and the second sheet agree at one disk point. [Uniqueness on the disk](MandelbrotArea/SheetMatchUnique.lean) gives equality everywhere.

If the two ordered pairs already coincide and their sides are distinct, [the stabilizer is trivial](MandelbrotArea/SheetMatchBasic.lean). Thus the physical sheets are identical on the open disk. This conclusion is useful for charging a forced group of paths to just one sheet.

## Comparing inverse classes in both directions

[FullClass.same_iff](MandelbrotArea/FollowTipMain.lean) now proves the exact criterion. Assume a finite layout with disjoint closed disks and the given nontrivial cycle of marks. Two paths with full inverse witnesses, possibly at different positive cutoffs below $1/2$, are homotopic relative to the full inverse marks **if and only if** there is one target deck transformation $g$ matching their ordered side pairs and their physical sheets, with $G\circ g=R$ on the open disk.

For the new direction align the second witness using $g$. Move the two lifted middles inside the disk with tips staying in the same low bands. Project that motion by the common physical sheet. At each time [append the two tip tracks](MandelbrotArea/FollowTipMotion.lean) up to that time to the original caps. This gives a continuous family of paths. At its initial and final rows, [the fixed-tip argument](MandelbrotArea/FollowTipFixed.lean) compares the appended caps with the given caps. This uses the [complete preimages](MandelbrotArea/FollowTipPreimage.lean) of the two target neighborhoods, with no assumption that an inverse neighborhood is itself a disk.

Only classes admitting witnesses are being compared. The argument retains every inverse mark. Forgetting extra marks can identify different classes.

## Counting the possible tips of a lifted cap

Fix the starting point $a$ upstairs and a path downstairs avoiding the target marks at every positive time. Let $D$ be the pushed quadratic and $E_j(a)$ the terminal values of its exact lifts through $D^j$. [The count](MandelbrotArea/TipCountMain.lean) is
$$
\#E_j(a)\ \le\ 2^{\#\{0\le k<j:D^k(a)=0\}} .
$$
After one application of $D$, the tips lie in $E_{j-1}(D(a))$. Each image has at most two inverse values. When $a\ne0$, two lifts with the same image tip have identical projected paths by uniqueness from that tip. Then [the quadratic sign](MandelbrotArea/TipCountInject.lean) is fixed by the initial point. Thus only a visit to zero can cost a factor two.

For a marked cycle of period $p$, successive visits to zero are [at least $p$ steps apart](MandelbrotArea/TipCountGap.lean). Hence for $j\le np$ the bound is $2^n$, including when the specified starting point is an extra inverse mark.

## A uniform count of accessible sheets

At a prescribed inverse mark $a$ and lifted target side $X$, consider the sheets for which a cap from $a$ reaches some low point over $X$. [Extend this cap](MandelbrotArea/SheetCountPath.lean) along a low path to a common test point $w$. In the target chart take one radial path to the projection of $w$. By [fixed-tip comparison and lifting](MandelbrotArea/SheetCountLift.lean), each sheet's value at $w$ is a tip of an exact lift of that path starting at $a$. Those values distinguish the restrictions of the sheets to the entire disk.

[The resulting bound](MandelbrotArea/SheetCountMain.lean) is $2^n$ over at most $n$ periods. It holds simultaneously for all cutoffs below $1/2$. Indeed the sets increase with cutoff and their cardinalities have a finite upper bound. A cutoff realizing the largest cardinality contains every other set. The count also permits [all changes of lift fixing the initial side](MandelbrotArea/SheetCountMove.lean). The initial inverse mark and target side must stay fixed, and the count does not require every possible sheet to occur.

## When the two endpoints determine the sheet

Suppose two lifts reach the same initial and final inverse marks through the same two lifted target sides. If the inverse marks never visit zero simultaneously before time $j$, then [the lifts agree on the disk](MandelbrotArea/SheetEndsBasic.lean). Project both lifts one step, apply induction and recover the previous sign by testing a cap at whichever endpoint is nonzero. The proof works even when this choice of endpoint changes at each step. No homotopy between the two inverse paths is assumed.

In particular, distinct projected endpoints imply disjoint critical visit times. For capped witnesses with those distinct images, [the full inverse marked classes agree](MandelbrotArea/SheetEndsMain.lean) exactly when the actual inverse endpoints agree in order and a single target deck transformation identifies the two ordered pairs of sides. For coincident projected endpoints the general comparison with a sheet still applies.

## Actual paths approaching the rims

Suppose a physical segment is continuous on the closed interval and its lift into the covering disk is continuous on just the open interval. Its projected endpoints belong to the two specified islands. Then the lift [approaches one uniquely determined side at each end](MandelbrotArea/RimLiftMain.lean), simultaneously for every positive cut height. The projected physical path enters an open neighborhood of the island. Its lift stays in a single low band on a connected tail. Any two such tails overlap, so shrinking the height cannot change the side.

For distinct sides, in the strip coordinate of the first side the [height limits are zero and one](MandelbrotArea/RimLiftLimit.lean). Near the far end even the real coordinate [lies inside the base interval](MandelbrotArea/RimLiftBase.lean), by the sign of the opposite rank. These statements hold along the original segment. They make no assumption about an endpoint limit for the lift in the disk or about a limiting real coordinate.

## Cutting a capped segment on its open part

Suppose the two caps lie in the full preimages of their target islands, start at inverse marks and reach the two physical endpoints. Their positive parts and the entire physical segment avoid all inverse marks. If this segment has a lift on its open part, then [one pair of lifted sides witnesses the original marked path at every positive height](MandelbrotArea/RimWitnessMain.lean).

Take a short tail at each end where the lift is low. Attach each tail to the corresponding cap, inside the full preimage of the target pool. The intervening compact segment now has a continuous lift with both tips low. The [affine change of time](MandelbrotArea/RimWitnessBasic.lean) recovers the original path up to marked homotopy. In particular the representative works for the sheet comparison and for arbitrarily low tests on the same physical segment.

## Constructing the lift for an actual block

Let $u$ be the target stage and take $u+j\le8p$ in a marked block of period $p$. Choose the layout with the actual critical orbit labels. If the open part of a physical segment projects under the true polynomial iterate into the stage exterior, [there are a disk path and one regular holomorphic sheet for the entire open segment](MandelbrotArea/RimExistMain.lean). This same sheet solves the lifting equation for the pushed iterate. No boundary values for the disk path are needed.

First lift the projected path [on the open interval](MandelbrotArea/RimExistPath.lean). At one interior point, prescribe the physical value and [lift the whole covering disk by successive square roots](MandelbrotArea/RimExistSheet.lean). The switched sign is ruled out by the prescribed value. Connectedness gives agreement on the path. At each shorter time the pushed and polynomial inverse exteriors agree. The pushed orbit of zero stays marked, so [all critical values of the true iterate stay outside the exterior](MandelbrotArea/RimExistStage.lean). Consequently [the same lift is analytic with nonvanishing derivative](MandelbrotArea/RimExistAnalytic.lean), using the polynomial equation there. The argument never needs complex differentiability of the push.

## A compact crossing in the enlarged band

For a passage between distinct lifted sides, enlarge the interval on the far edge by one on each side. For every $0<d<1$, [the original lift travels distance $d$](MandelbrotArea/UnitCrossMain.lean) on a compact interior subinterval while staying in the resulting open band.

Take two interior times where the end heights are below $(1-d)/2$. In the strip of the starting end their separation in height exceeds $d$, and the later point lies over the far interval. By continuity the distance to that point is exactly $d$ at some intermediate time. The [last such time](MandelbrotArea/UnitCrossBasic.lean) exists by compactness. All subsequent points through the later time stay within distance $d$, so their horizontal coordinates remain in the enlarged interval. This avoids any loss from choosing a fixed height for a cut or from a boundary extension.

## Energy of disjoint physical crossings

Take a real analytic vertical path $F$ on $(0,1)$ and a common nonnegative squared density $V$ with integrable energy $W(t)=V(F(t))|F'(t)|^2$. Let $H$ map a test band to the physical plane. The metric requirement is pointwise,
$$
V(H(z)) |H'(z)|^2 \ge 1.
$$
For a tested segment, [return to physical time in either orientation](MandelbrotArea/StripTraceReal.lean), writing $F=H\circ Z$ on the segment. On compact portions inside the band the [local inverse and chain rule](MandelbrotArea/StripTraceSpeed.lean) give $|Z'|^2\le W$. For every $k>0$, integrate $2k |Z'|\le W+k^2$ on a compact portion that travels distance $d<1$. The integral of $W+k^2$ on the entire open segment is at least $2kd$. Taking $d$ up to one gives $2k$ with no endpoint term.

If $k$ disjoint open time segments are tested, possibly by different strip charts, [their total cost](MandelbrotArea/StripTraceMain.lean) gives
$$
2k^2\le\int_0^1 (W+k^2),\qquad \int_0^1 W\ge k^2 .
$$
The disjointness is in time. Counting different certificates of the same passage would not justify this estimate. A separate area bound on the common density is needed to use the estimate over many leaves.

## A physical density for overlapping strip maps

Let $H_i$ be finitely many regular holomorphic maps on the open strip. For $z$ in an open test set $A$, assign the value $|H'_i(z)|^{-2}$ to $H_i(z)$. Include zero everywhere and take the [pointwise supremum](MandelbrotArea/StripBudgetSpectrum.lean) $V$ over all witnesses. If every map lifts the same target chart through a holomorphic map $Q$, the [strip metric identity](MandelbrotArea/StripBudgetBound.lean) bounds the supremum over each individual physical point. The strict superlevels are [open](MandelbrotArea/StripBudgetOpen.lean), so $V$ is measurable and meets the metric requirement at every witness.

Suppose each witness can be moved into a measurable subset $D$ of the strip without changing its physical image or reducing its assigned value. Then [the area bound](MandelbrotArea/StripBudgetMain.lean) is
$$
\int_{\mathbb C} V\,dA \ \le\ \#\{i\}\,|D|.
$$
Indeed, for positive $t$, the superlevel of $V$ is covered by the images of the corresponding superlevels in $D$. The [Jacobian inequality](MandelbrotArea/StripBudgetImage.lean) bounds the outer areas of those images. [Integrating in $t$](MandelbrotArea/StripBudgetLayer.lean) leaves a product of the assigned weight and the Jacobian. [Their product is one](MandelbrotArea/StripBudgetMeasure.lean) on $D$. This permits overlaps and allows the cost to be measured on a fundamental interval even when the test includes all windings.

## One area cost for an entire marked class

Fix a normalized passage of span $u$ with a sheet for a marked block. The open strip over its base interval enlarged by one at each end has flat area $u+2$. [Use this one chart as the family](MandelbrotArea/SingleTestOne.lean) in the preceding area estimate.

On the actual stage, [one integrable squared density of integral at most $u+2$](MandelbrotArea/SingleTestMain.lean) tests **every** capped segment in the indicated marked class, including its reversal. Each segment supplies a lift, its two sides and a witness at a low height. A marked homotopy before filling gives a simultaneous identification of both sides and of the physical sheet. [Changing the disk lift](MandelbrotArea/SingleTestMove.lean) places the original segment in the fixed test chart. This argument allows the traversal times, end caps and number of representatives to vary.

To pay for several classes, [sum their squared densities](MandelbrotArea/SingleTestSum.lean). The resulting integral is bounded by the sum of the class costs and every pointwise test remains valid. Reusing a class does not increase the cost. The time intervals must still be disjoint to obtain the quadratic energy estimate.

## Bounding total transverse width by area

Let $V$ be a nonnegative measurable squared density of integral at most $r$. For each lane $l$ take any subset $K_l$ of the horizontal middle. Suppose each selected vertical admits $n$ disjoint tested time intervals. Lean proves
$$
 n^2 \sum_l |K_l|^* \le r
$$
for **outer** length. In particular, choices of crossings can vary from leaf to leaf without a measurable selection.

[Change variables on each physical rectangle](MandelbrotArea/LeafMassJacobian.lean), then [integrate along verticals](MandelbrotArea/LeafMassFubini.lean). The squared speed on a vertical is [the chart Jacobian](MandelbrotArea/LeafMassDerivative.lean). Almost every vertical has finite energy, so the disjoint crossing estimate bounds the energy below by $n^2$ on the selected set outside a null set. [Restrict the lower bound](MandelbrotArea/LeafMassOuter.lean) and [sum over disjoint physical rectangles](MandelbrotArea/LeafMassMain.lean). This uses the one global area budget just once. Constructing the required disjoint crossings in the general dynamical setting remains a separate step.

## Using one period for all unprescribed departures

Choose any set $R$ of directed lanes. At a fixed starting label $i$ remove the open middles of the selected entries from a half-open period of width $w_i$. Write $D_i$ for what remains. [Its exact length](MandelbrotArea/OmitBandMeasure.lean) is $w_i$ less the sum of the removed lengths.

For the test, use the **open union** of enlarged strips for every unprescribed passage starting at the chosen lift of $i$. [Translate a point into the period](MandelbrotArea/OmitBandFrame.lean). Its passage translates with it. The translated passage has ordered base disjoint from each prescribed base, so the enlargement by one unit still misses each prescribed open middle. The translated point therefore lies over $D_i$.

[The same translation reindexes the accessible sheets](MandelbrotArea/OmitBandPeriod.lean) at a fixed inverse mark. [Both the physical value and the Jacobian are preserved](MandelbrotArea/OmitBandCover.lean), even at the seam. Thus [the common cost for all these passages](MandelbrotArea/OmitBandMain.lean) is at most $d\,|D_i|$ for $d$ accessible sheets satisfying the indicated regularity and projection hypotheses. There is no cost per winding or per omitted class.

## Omission cost for actual capped segments

Let $j$ cover at most $N$ periods of the marked block, with the stage and lift within the eight-period window. Fix one inverse mark over label $i$ and the prescribed directed lanes $R$. The [departure condition](MandelbrotArea/OmitRunBasic.lean) asks for a nonperipheral capped class in the full inverse mark set whose ordered projection realizes none of $R$.

Lean [recovers the starting label from the endpoint](MandelbrotArea/OmitRunWitness.lean), [normalizes the entire physical class](MandelbrotArea/OmitRunMove.lean) and [counts the accessible sheets](MandelbrotArea/OmitRunStage.lean). At most $2^N$ are needed. The resulting [single squared density](MandelbrotArea/OmitRunMain.lean) tests every such actual segment with integral at most $2^N|D_i|$. No lift data are required from the caller.

[Summing the residual widths over starting labels](MandelbrotArea/OmitRunRest.lean) gives exactly the sum of the geometric gaps plus the buffered lengths of the omitted directed lanes. Each orientation counts separately.

## Selecting lanes by buffered width

Retain both directions of every lane whose span less two is at least $\theta>0$. For $p$ labels the [sum of the remaining widths](MandelbrotArea/LaneSelectBudget.lean) is bounded by
$$
 p\big(4e^\pi + \tfrac{32}{5}\theta\big).
$$
If a label has width at most $q\theta$, [at most $q$ directed lanes enter and at most $q$ leave](MandelbrotArea/LaneSelectDegree.lean). The outgoing estimate sums disjoint open middles within its period. [Reversing a path](MandelbrotArea/LaneSelectEnds.lean) interchanges the endpoint labels and preserves the selected width, giving the incoming estimate even for loops.

For up to $b$ possible inverse marks per label and at most $N$ periods, [one common density](MandelbrotArea/LaneSelectMain.lean) tests every rejected departure at cost at most $b\,2^N p(4e^\pi+32\theta/5)$. If all label widths are at most $W$, testing every nonperipheral departure from those marks costs at most $b\,2^N pW$. These bounds leave the count of possible inverse marks as a separate task.

## Counting physical choices at a fixed departure

Fix a directed lane, an inverse starting mark and $j$ iterates within $N$ periods. The projected class fixes the target pair of ends. [Use a simultaneous deck transformation](MandelbrotArea/LaneRecordMove.lean) to put both lifted ends of an actual capped path at that exact pair. Its inverse sheet restricted to the open disk then belongs to the finite set of sheets accessible from the starting mark at height $1/4$.

[Two paths with the same restriction](MandelbrotArea/LaneRecordMatch.lean) represent the same class with **all** inverse marks retained. Choosing just one path from each used restriction therefore gives [at most $2^N$ representatives and at most $2^N$ terminal marks](MandelbrotArea/LaneRecordMain.lean). Each representative can itself be [tested at the cost of the span plus two](MandelbrotArea/LaneRecordCost.lean). One needs neither a global choice of homotopies nor a bound on the number of path parametrizations.

## Reachable marks after a new disk is visited

Fix a schedule of width thresholds. Begin with one primary mark over each label. At step $s$ keep all earlier marks and [adjoin every possible arrival](MandelbrotArea/LaneReachBasic.lean) from them along the selected directions. A selected [actual capped segment](MandelbrotArea/LaneReachAdvance.lean) from an accessible mark has accessible endpoint at the next step. When the endpoint has already been seen it is still in the old pool, so a revisit needs no enlargement.

Suppose at most $q_s$ directions enter any label and put $d=2^N$ for the bound on physical classes per direction and starting mark. Each incoming direction fixes its source label. The [uniform bound on the size of each pool](MandelbrotArea/LaneReachMain.lean) is therefore
$$
 R_0=1,\qquad R_{s+1}=(1+dq_s)R_s.
$$
Each label holds at most $R_s$ marks independently of the number of labels. [The rejection test](MandelbrotArea/LaneReachMetric.lean) applies to all nonperipheral capped departures from the resulting pools at once.

## Finite representatives for entire words

Suppose a width threshold allows at most $q$ outgoing directions per label and the map uses at most $N$ periods. At a fixed inverse mark, take [representatives for the possible first steps](MandelbrotArea/LaneWordsChoices.lean) and continue separately from the terminal mark of each representative. A marked homotopy preserves that mark, so the choices at the next step agree.

[The recursive construction](MandelbrotArea/LaneWordsCodes.lean) includes an option to stop. It gives at most $(1+q\,2^N)^b$ [representatives for all words of length at most $b$ per initial mark](MandelbrotArea/LaneWordsMain.lean), independently of the total number of labels. [Two realizations of one code](MandelbrotArea/LaneWordsMatch.lean) have the same initial and terminal marks at every position and the same physical classes in order. This is a count of possible words. To use it for a leaf one must still extract the actual traversals and control their length.

## Simultaneous loss for rejected and frequent departures

Fix $h$ thresholds $\theta_s$ and bounds $q_s$ with each target width at most $q_s\theta_s$ and at most $W$. With $d$ and $R_s$ as above, the total outer width of leaves with **either** of the following properties is bounded in Lean.

* Some nonperipheral capped departure from the pool at step $s<h$ has no selected direction at that step.
* At least $b>0$ disjoint nonperipheral capped intervals start at marks accessible in the pool after $h$ enlargements.

The [combined estimate](MandelbrotArea/PathRejectMain.lean) for $p$ labels is
$$
 dp \sum_{s<h} R_s (4e^\pi+32\theta_s/5)
    + dR_h pW/b^2.
$$
For rejection, [sum one common test for each step](MandelbrotArea/PathRejectShort.lean). For repeated departures [take the empty prescription at all accessible marks](MandelbrotArea/PathRejectLong.lean). Both are tested on [the same family of physical leaf rectangles](MandelbrotArea/PathRejectOuter.lean), even when the starting layout differs from the target of the tests. The hypotheses concern only actual intervals, with no need to construct a word on every leaf first.

## A uniform loss at the chosen thresholds

Fix a positive stopping count $h$ and $d=2^N$. [Choose the schedule](MandelbrotArea/PathScaleBasic.lean) recursively, starting with $R_0=1$.
$$
 q_s=1400dhR_s,\qquad R_{s+1}=(1+dq_s)R_s,\qquad
 \theta_s=W/q_s,\qquad b=200dR_h.
$$
Each threshold has the required width bound and [decreases with the step](MandelbrotArea/PathScaleSchedule.lean). In each rejection estimate $dR_s\theta_s=W/(1400h)$. The $h$ variable terms therefore [sum to at most $pW/200$](MandelbrotArea/PathScaleRejected.lean). The [frequent-departure term](MandelbrotArea/PathScaleFrequent.lean) is at most another $pW/200$.

Thus [Lean bounds the total outer width of the union](MandelbrotArea/PathScaleMain.lean) by
$$
 p\left(\frac{W}{100}+4e^\pi d\sum_{s<h}R_s\right).
$$
The additive term per label is independent of the actual widths. The estimate is uniform even when the leaf and target rectangles come from distinct layouts. This accounts for rejected and frequent departures. It leaves paths reaching many different disks in a bounded number of traversals.

## Stopping an actual word at new disks

Start with a consecutive list of nonperipheral capped segments on a leaf, with disjoint original open time intervals. The initial point is a primary mark. If the list has more than $h$ distinct departing marks, [stop immediately on reaching the first mark outside the first $h$](MandelbrotArea/TraceScanStop.lean). Otherwise use the complete list. The last new mark of the stopped list makes no departure.

Outside the rejected family, [induct on the ordered list](MandelbrotArea/TraceScanInduction.lean) with the set of marks seen so far. The pool index is the size of that set less one. Each new arrival advances the index, while every revisit keeps the old certificates. The final threshold is small enough to keep all accepted directions. Outside the frequent family the [stopped list is shorter than the visit limit](MandelbrotArea/TraceScanStopped.lean).

For the $N$-period map and $d=2^N$, [a single finite set of at most $(1+dq_h)^b$ representatives](MandelbrotArea/TraceScanCodes.lean) now covers all these stopped lists per primary. The time intervals belong to the particular realization. This assumes the consecutive list of actual traversals is given. Constructing such lists from the disk contacts, and controlling the case of many distinct disks, are separate problems.

## Taking preimages of the marked disks

For a fixed marked block, consider one closed analytic disk containing its specified mark. At a primary mark use the prescribed disk. Every other disk must be disjoint from the primary disks at this stage.

* At a primary, [the unique primary predecessor](MandelbrotArea/DiskPairPredecessor.lean) specifies [the correct preimage disk](MandelbrotArea/DiskPairPrimary.lean). Its negative gives the other sign, with a single symmetric disk at the critical predecessor.
* A nonprimary disk [avoids the support of the push and the critical value](MandelbrotArea/DiskPairSupport.lean). On a slightly enlarged parameter disk one can [take an analytic square root](MandelbrotArea/DiskPairRoot.lean). Both signs give injective charts with disjoint closed images.

[One choice over each target](MandelbrotArea/DiskPairMain.lean) thus suffices. [Selecting a sign by its inverse mark](MandelbrotArea/DiskPairSigns.lean) gives [the exact preimage](MandelbrotArea/DiskPairCover.lean) for both maps. The pushed map supplies the mark labels. The polynomial sends the disks onto the specified disks even when its value at the chosen center differs from the pushed center.

## Simultaneous preimages for both maps

[The initial layer](MandelbrotArea/DiskLayerBase.lean) contains the prescribed analytic disks. From any layer containing those primary marks, [select a pair over each mark](MandelbrotArea/DiskLayerSelection.lean). The [two signs remain disjoint](MandelbrotArea/DiskLayerApart.lean) whenever their marks differ. [Both preimage tests](MandelbrotArea/DiskLayerLink.lean) give the same union.

Thus [the next layer](MandelbrotArea/DiskLayerMain.lean) preserves the specified primary disks and has one disjoint disk per inverse mark. On each child disk, [the preimage of any finite set](MandelbrotArea/DiskLayerSize.lean) has at most one point per value in the parent, with a factor of two allowed on the disk marked by zero. This estimate includes critical values.

## One physical filtration for all iterates

Fix a marked block of period $p=m+1$, with polynomial $f$, pushed map $F$, and primary marks $c_i=f^{[i]}(0)$ for $0\le i<p$. [At any depth](MandelbrotArea/DiskDepthMain.lean) $h\le 8p$ there is one family of pairwise disjoint closed analytic disks $Y_a$, indexed by the marks $a\in (F^{[h]})^{-1}(\{c_0,\ldots,c_m\})$. Each mark is interior to its own disk, [which contains no other mark](MandelbrotArea/DiskDepthInside.lean).

For every $j\le h$, the inverse image of the stage $h-j$ primary disk at $i$ is the union of exactly the $Y_a$ with $F^{[j]}a=c_i$. [The same disks work](MandelbrotArea/DiskDepthCut.lean) for the two choices of map, $f$ and $F$. The chosen family does not depend on $j$.

[For any finite target set](MandelbrotArea/DiskDepthCount.lean) $U$, the number of points in $Y_a$ mapping into $U$ under $f^{[j]}$ is at most $2^v |U|$, where $v$ counts visits of the pushed mark to zero at times $0,\ldots,j-1$. Through eight periods [each fiber therefore has at most 256 points per disk](MandelbrotArea/DiskDepthDegree.lean). The polynomial is used for the fibers even where a center moves under the push.

## Exceptional points above critical values

Write $N=8p$ and $V=\{f^{[r]}(0):1\le r\le N\}$. [A critical value at time $r$](MandelbrotArea/DiskPostLocate.lean) lies strictly inside the primary disk with index $r\bmod p$. [Each residue occurs at most eight times](MandelbrotArea/DiskPostResidues.lean) in this range, so every base disk contains between one and eight distinct values from $V$.

[Localizing the count](MandelbrotArea/DiskPostLocal.lean) to the one base disk hit by a terminal disk gives

$$
\#(Y_a\cap (f^{[N]})^{-1} V)\le 8\cdot 256=2048 .
$$

[This bound](MandelbrotArea/DiskPostMain.lean) is independent of the period. [Outside the finite exceptional set](MandelbrotArea/DiskPostRegular.lean) the raw iterate has nonzero derivative. These facts supply local data for path lifting. The count of overlapping families of paths is a separate problem.

## Agreement on every physical rim

For $j\le h$, retain the disks whose marks reach the primary labels after $j$ pushed steps. [Their union is the preimage of the target obstacles](MandelbrotArea/DiskRimBasic.lean) for both maps. [Every other disk](MandelbrotArea/DiskRimOuter.lean) maps entirely into the exterior. [The preimages of all raw critical values](MandelbrotArea/DiskRimBad.lean) at that time are interior to the retained union.

A point on a retained rim [lies outside this interior](MandelbrotArea/DiskRimPoint.lean). There [the two iterates agree pointwise](MandelbrotArea/DiskRimAgree.lean), project to the same target rim and have [a nonzero polynomial derivative](MandelbrotArea/DiskRimMain.lean). Agreement and polynomial regularity hold on all terminal rims at every earlier time. [Interiors project into interiors](MandelbrotArea/DiskRimInside.lean), where pointwise equality is unnecessary.

## Choosing caps through all stages

[Fix a centered chart](MandelbrotArea/DiskCapChosen.lean) for every terminal disk and use [its inverse on the closed disk](MandelbrotArea/DiskCapBasic.lean). For a tip with chart coordinate $z$, take the radius with coordinate $tz$ for $0\le t\le1$. [The radius is interior before the tip](MandelbrotArea/DiskCapInterior.lean) and [avoids every terminal mark](MandelbrotArea/DiskCapMiss.lean) at positive times if the tip differs from its center.

The same choice works at every earlier stage where that disk remains. We can [drop marks and enlarge the target neighborhoods](MandelbrotArea/DiskCapChange.lean) while keeping the actual path. In particular [a traversal between retained disks](MandelbrotArea/DiskCapMain.lean) can use its two fixed caps even when its middle passes through a mark that has already been filled.

## From consecutive contacts to actual traversals

[Record two contact times](MandelbrotArea/DiskGapBasic.lean) with their disk marks and assume that the open time interval between them misses the retained disks. The times may include either endpoint of the leaf. [One-sided continuity puts both tips on the rims](MandelbrotArea/DiskGapRim.lean), and the closed middle misses all retained marks. [The projected open segment lies in the layout exterior](MandelbrotArea/DiskGapChange.lean).

With the fixed radial paths, [each such gap realizes the traversal used in the area tests](MandelbrotArea/DiskGapMain.lean) on its original open interval. [Two distinct gaps have disjoint interiors](MandelbrotArea/DiskGapApart.lean). This construction makes no finiteness assumption on the contact set.

## Finitely many significant intervals

Fix any continuous leaf on the closed unit interval. [An enlarged chart around a retained disk](MandelbrotArea/DiskShortCollar.lean) avoids every other retained disk. [By uniform continuity](MandelbrotArea/DiskShortUniform.lean), a sufficiently short gap starting on that disk [returns to the same disk and stays in that chart with both caps](MandelbrotArea/DiskShortContained.lean).

[Multiplication by a positive scalar in the chart](MandelbrotArea/DiskShortShrink.lean) gives representatives in arbitrarily small neighborhoods of the mark. Open times stay unmarked throughout the homotopy. Such a gap is peripheral.

Thus [the significant gaps have a positive lower bound on length](MandelbrotArea/DiskShortMain.lean) for the fixed leaf and finite family. [Disjointness gives finiteness](MandelbrotArea/DiskShortFinite.lean) even when the full contact set and the collection of peripheral gaps are infinite. This argument requires no bound on the number of contacts across different leaves.

## Every change of disk produces a significant gap

[Contact times with any subset of the disks are compact](MandelbrotArea/DiskGapContact.lean). If the two ends of a closed interval meet different disks, take [the first contact with a different disk](MandelbrotArea/DiskVisitFirst.lean), then [the last preceding contact with the original disk](MandelbrotArea/DiskVisitLast.lean). [The intervening open interval is a significant gap](MandelbrotArea/DiskVisitMain.lean) because a peripheral traversal has equal endpoint marks.

Consequently every contact between consecutive significant gaps has the same mark. [The first significant gap](MandelbrotArea/DiskVisitLeast.lean) leaves an interval with [strictly fewer significant gaps](MandelbrotArea/DiskVisitFewer.lean). These conclusions also apply when the contact set has accumulation points.

## The ordered list of actual traversals

[Strong induction on the number of significant gaps](MandelbrotArea/DiskWordExists.lean) records the original capped paths in time order. [Consecutive paths have matching marks](MandelbrotArea/DiskWordLinked.lean). The list includes [every significant gap](MandelbrotArea/DiskWordAll.lean), and [the marks it visits](MandelbrotArea/DiskWordVisit.lean) are exactly the departure marks together with the final mark.

[The original intervals are ordered and disjoint](MandelbrotArea/DiskWordTimes.lean). For any continuous leaf with marked disk contacts at its two ends, [the resulting finite list satisfies the traversal and linking requirements](MandelbrotArea/DiskWordMain.lean) of the stopped-code estimate at each stage with the indicated layout. Compatibility of the lists across different stages is a further topological question.

## Splitting a capped path at a filled disk

When the center of an intermediate disk is removed from the mark set, the entire cap avoids the remaining marks. [Following that cap backwards and forwards cancels](MandelbrotArea/SewClockUndo.lean) up to homotopy with the required avoidance. The proof uses [a change of clock](MandelbrotArea/SewClockBasic.lean) that can pause at an unmarked endpoint and [a homotopy within the retraced path](MandelbrotArea/SewClockReturn.lean).

[The middle segment can be split](MandelbrotArea/SewClockMiddle.lean) even at coincident contact times. [The resulting capped paths splice back to the original marked class](MandelbrotArea/SewClockMain.lean). This requires the intermediate center to be absent from the remaining mark set.

[Compact propagation](MandelbrotArea/SewClockCompact.lean) reduces a statement on a compact set of real times to its value at the least time, local constancy, and a forward implication across consecutive times.

## Comparing subintervals through forgotten centers

[A closed piece](MandelbrotArea/SewPieceBasic.lean) may run between contacts at marks that have been removed. Its entire middle, including both tips, must miss the retained marks. If a tip is a forgotten center, its cap can be constant at that center. [An actual gap gives the same path](MandelbrotArea/SewPieceGap.lean) in this description.

[Cutting at a forgotten center](MandelbrotArea/SewPieceSplit.lean) splits the path up to homotopy. In a chart disjoint from the retained marks [a loop contracts to its base](MandelbrotArea/SewPieceLoop.lean). [A peripheral extension at a forgotten center leaves the prefix class unchanged](MandelbrotArea/SewPieceMain.lean) even if the original loop leaves the chart, because a small representative suffices.

## Contracting all intervening excursions

A connector between significant gaps can contain infinitely many contacts and peripheral excursions. Once its contact mark is removed, [the entire segment avoids every retained disk](MandelbrotArea/SewContactClear.lean).

At each contact time, take the path along the connector up to that time with its two fixed caps. [For nearby times the intervening piece contracts in the chart](MandelbrotArea/SewContactNear.lean), so the statement that this prefix contracts is locally constant. [Consecutive contact times](MandelbrotArea/SewContactSet.lean) bound a genuine gap, where [peripherality gives the same contraction](MandelbrotArea/SewContactJump.lean).

[Propagation on the compact set of contact times](MandelbrotArea/SewContactPropagate.lean) now carries the assertion from the initial constant middle to the entire connector. [The proof](MandelbrotArea/SewContactMain.lean) handles accumulation points and contacts at the removed center without constructing an infinite concatenation.

## Matching blocks of paths

[Cutting at specified contact times](MandelbrotArea/SewBlockCut.lean) splits the physical word, even if a cut falls on the endpoint of a recorded gap. Conversely [a split in the list](MandelbrotArea/SewBlockList.lean) can be realized by a cut on the original path. Applying these operations twice [identifies contiguous blocks on matching leaves](MandelbrotArea/SewBlockMain.lean).

On an interval with no interior contact with a retained disk, [a nonempty block can be joined](MandelbrotArea/SewBlockClear.lean) because each internal junction is a mark that disappears. The outer endpoints are unrestricted. [Letterwise comparison lifts to the joined paths](MandelbrotArea/SewBlockTransfer.lean) and [projection puts the result in the one-step sewing family](MandelbrotArea/SewBlockProject.lean). The next question is whether this formal joining represents the corresponding original path after its end connectors have been removed.

## Realizing the joined path on the original interval

A joined block describes a path only up to homotopy after intermediate marks are removed. To recover a physical interval, [retain its first and last gap endpoints](MandelbrotArea/SewTrimBasic.lean) and leave the outer connectors untouched. [Each internal connector is clear of all surviving disks](MandelbrotArea/SewTrimClear.lean). Its contraction allows the first gap to be joined to the trimmed tail. Induction gives [the path on the entire intervening span](MandelbrotArea/SewTrimMain.lean).

For a significant gap at the coarser level, [the fine word cannot be empty](MandelbrotArea/SewTrimSignificant.lean). Otherwise the gap would already be peripheral at the fine level and stay peripheral after filling. Since the two endpoint labels survive, [the trimmed ends are exactly the original gap ends](MandelbrotArea/SewTrimPin.lean). This proves the required block identity even for a nonperipheral return to the same label.

## Carrying gaps across levels and between paths

[One-step projection](MandelbrotArea/SewStageProject.lean) now realizes a significant gap at depth j by a nonempty sewing of lifts from depth j+1. Each interior joint projects to an extra inverse mark. The finer paths use the additional projection separately, so the joints are never marked inside the assembled path. [Reversing the order and direction](MandelbrotArea/SewStageReverse.lean) preserves these joints.

For two matching fine words, [transfer an entire significant coarse gap](MandelbrotArea/SewStageMain.lean) by cutting out its block, finding the matching block and trimming the latter in physical time. [The partner has the same ordered endpoints and marked class](MandelbrotArea/SewStageMatch.lean). For a collection with distinct starting marks the [partner intervals have disjoint interiors](MandelbrotArea/SewStageBasic.lean). This does not assert disjointness for arbitrary repeated starts.

The recorded gaps [give a walk](MandelbrotArea/SewStageWalk.lean), and [each used edge has an actual occurrence](MandelbrotArea/SewStageEdge.lean). A common initial mark and matching words also force identical terminal marks, including the empty-word case.

## Closing the family of projected paths

Let p be the number of labels. Record the unoriented base lanes used by projected paths through each depth. Since there are at most 16p/5 lanes, [there is a level between 4p and 8p at which the next step adds none](MandelbrotArea/LaneHistoryStable.lean). This is a single equality of successive sets. Nothing is assumed about still later levels.

Take both orientations and every representative carried by these lanes. [Each has an earlier witness up to orientation and marked homotopy](MandelbrotArea/LaneHistoryEarlier.lean). Given a base lane for each projection and a one-step sewing at every preceding depth, [one equality suffices to realize this family by its own lifts](MandelbrotArea/LaneHistoryMain.lean). [Reversal preserves the lift construction](MandelbrotArea/LaneHistoryReverse.lean).

If a framed diagram depicts the family, [ordered endpoints determine its marked classes](MandelbrotArea/LaneHistoryUnique.lean). A loop would have the same class as its reversal, contradicting [distinct lifted sides](MandelbrotArea/LaneHistoryDistinct.lean). The diagram and lane membership are separate geometric requirements.

## Sixteen crossings on actual paths

Start with a fixed collection of physical leaves and keep the same disk frames at all depths. [The gap projection theorem supplies each lift-and-join step directly](MandelbrotArea/PathHistoryLift.lean). If every significant gap through depth 8p projects to a base lane and a framed diagram depicts the base lanes, [the lane argument gives one realized family containing the projected gaps through 4p](MandelbrotArea/PathHistoryMain.lean).

[This family has no loops](MandelbrotArea/PathHistoryDiagram.lean), so [each recorded edge gives a strand](MandelbrotArea/PathHistoryEdge.lean). At depth 4p one walk between distinct initial labels now gives at least sixteen crossing centers common to **all** such walks between those same labels. [Each center has a genuine gap departing from it](MandelbrotArea/PathHistoryMain.lean). Distinct starts are what allow the transferred crossing intervals to be used together.

The conclusion still requires the geometric input for the base lanes and an area budget for the selected tests.

## Paying once for a physical class

[One density can test a class on many leaves](MandelbrotArea/RunChargeBasic.lean). For a significant gap, [normalize the side pair and its physical sheet together](MandelbrotArea/RunChargePassage.lean). If the span is at most six, the common test costs at most eight. Otherwise [there are directed lanes at both the original and the current stage](MandelbrotArea/RunChargeLanes.lean). The later lane has exactly the required span.

[The resulting alternative](MandelbrotArea/RunChargeMain.lean) keeps the test cost equal to the later span plus two. [On a matching complete word](MandelbrotArea/RunChargeTransfer.lean), the test applies to a real interval in the same class, with identical ordered physical labels. This makes it possible to reject a whole code at the expense of one short test.

## One width budget per crossing center

Fix a crossing center and choose one exit per representative. Take the **set** of these exits. [Ordered physical endpoints determine their classes](MandelbrotArea/ExitChargeLabels.lean) by uniqueness upstairs, and the injectivity condition on the crossing makes distinct exits use different directed lanes.

All these lanes have the same source label. [Their buffered spans sum to at most the width of that label](MandelbrotArea/ExitChargeWidth.lean). The cost of a lane is its buffered span plus four. Thus [one density costing at most W + 4C](MandelbrotArea/ExitChargeMain.lean) works for the whole center when the width is at most W and there are at most C representatives. Repeated exits cost nothing extra.

[Different starting marks supply disjoint testing intervals](MandelbrotArea/ExitChargeCount.lean) on any leaf where the selected exits are realized.

## A single departure for each complete code

[Match a full word to a code](MandelbrotArea/CodeLeafBasic.lean) by comparing physical paths before filling. The code itself can be an abstract list. A shared test at any significant gap of the representative [transfers to all matching leaves](MandelbrotArea/CodeLeafTest.lean) with the same initial mark. It preserves the ordered labels at the ends of the tested interval.

Consequently [one gap with a test costing eight suffices for the whole code](MandelbrotArea/CodeLeafMain.lean). Outside these codes every significant occurrence has the two lane witnesses. At a selected depth [record the word on the surviving marks](MandelbrotArea/CodeLeafWord.lean). For each prescribed center a single departure on the representative suffices for all matching leaves. Summing densities over distinct centers [gives the corresponding number of disjoint tested intervals](MandelbrotArea/CodeLeafCenters.lean).

## Sixteen tests for an occupied pair

[Group complete leaves by the two ordered primary labels](MandelbrotArea/CenterFamilyBasic.lean). Exclude the codes admitting a shared test costing eight. A single walk from the group then [selects sixteen centers that work for every representative](MandelbrotArea/CenterFamilyCross.lean) when the diagram and the projection conditions hold.

At each center choose just one representative per occupied code and one of its departures. [A single density tests all these choices](MandelbrotArea/CenterFamilyOne.lean), including any repetitions of the same exit. [Transporting back to all matching leaves and summing over the centers](MandelbrotArea/CenterFamilyMain.lean) gives sixteen disjoint tests on each leaf for a total cost at most 16(W + 4C). No measurable selection is required.

[The excluded codes cost at most 8C per initial mark](MandelbrotArea/CenterFamilyCheap.lean), independently of the number of possible terminal marks.

## Transverse measure of complete codes

Let W bound the later widths and let C bound the number of codes per initial mark. Suppose the significant projections of the remaining leaves lie in the realized family at depth 4p and each remaining pair has distinct endpoints. [The squared test inequality](MandelbrotArea/PairMassSingle.lean) divides the common cost 16(W + 4C) by 16². This gives (W + 4C)/16 per ordered pair, even for a nonmeasurable choice of representatives.

[Sum the inexpensive codes separately](MandelbrotArea/PairMassCheap.lean) at cost at most 8C per initial mark. [Finite subadditivity](MandelbrotArea/PairMassUnion.lean) over at most p initial marks and 16p/5 ordered pairs now gives [the complete-code bound](MandelbrotArea/PairMassMain.lean)

$$
  8pC+\frac{16p}{5}\frac{W+4C}{16}
     =p\left(\frac W5+\frac{44C}5\right).
$$

This is a bound for the complete words. It does not include the threshold deletions or the paths stopped by an abundance of distinct marks.

## Reducing the geometric input to two constructions

[Keep the leaves outside the inexpensive codes](MandelbrotArea/PairGeometryBasic.lean). At each depth use [a centered layout supplied by the uniform comparison theorem](MandelbrotArea/PairGeometryStage.lean). [Every significant gap on a retained leaf now has a base lane](MandelbrotArea/PairGeometryLane.lean). A gap lacking this witness would yield a cost-eight test shared by its entire code.

[The initial primary gap determines the actual endpoints](MandelbrotArea/PairGeometryDistinct.lean). Once the realized family is available, they must be distinct on retained leaves. The theorem [primary_code_budget](MandelbrotArea/PairGeometryMain.lean) therefore needs two geometric constructions for this part of the estimate, a framed diagram for the original lanes and an essential primary gap on each actual leaf. The separate assumptions on the number of initial marks, occupied pairs and codes remain explicit.

## The class of a capped vertical

Each closed box includes its two outer verticals and the two rim intervals. [Use the original strip lift on the entire vertical](MandelbrotArea/VerticalRim.lean). [Its endpoints lie on the two prescribed arcs](MandelbrotArea/VerticalEnds.lean), and [continuity gives the required low tails](MandelbrotArea/VerticalLow.lean). This identifies the two lifted sides independently.

For any compatible caps, [the identity projection now identifies the marked class](MandelbrotArea/VerticalSides.lean). A peripheral path would have equal lifted sides, contrary to the definition of a passage. [One fixed label at each end works throughout the closed box](MandelbrotArea/VerticalMain.lean), by taking [the point on the shore in a single side chart](MandelbrotArea/VerticalPort.lean). The two island labels need not be different.

## Essential primary gaps for actual leaves

[At the primary stage the disk and layout data agree](MandelbrotArea/VerticalGapStage.lean) on the marked centers and their closed islands. [There is a single gap spanning the full time interval](MandelbrotArea/VerticalGapHit.lean). Its vertical arc is the original strip vertical, so [any disk caps give a nonperipheral path](MandelbrotArea/VerticalGapClass.lean), even if the disk charts differ from the layout charts.

[The same two primary labels work throughout each closed box](MandelbrotArea/VerticalGapMain.lean). This supplies the primary-leaf input for the counting argument. The construction of the simultaneous framed diagram is a separate step.

## Open images at the seams

[A continuous injection on the closed unit disk maps it onto a neighborhood of the image of its center](MandelbrotArea/OpenSeamMain.lean). This is useful where a vertical is joined to a cap, since the crossing need not have a derivative there.

Set $\lambda(z)=\max(0,2|z|-1)$ and $b(z)=-\lambda(z)z$. [The back map](MandelbrotArea/OpenSeamBasic.lean) fixes only zero. On the outer half-annulus [compactness gives a positive minimum](MandelbrotArea/OpenSeamMin.lean) of $|f(z)-f(b(z))|$. For $y$ closer than this to $f(0)$, the continuous function

$$H_y(z)=f(z)-f(b(z))-(1-\lambda(z))(y-f(0))$$

[cannot vanish on that annulus](MandelbrotArea/OpenSeamAvoid.lean). It [is odd on the unit circle and equals $f-y$ on the inner disk](MandelbrotArea/OpenSeamDiff.lean). If $H_y$ never vanished, its continuous logarithm would have [equal imaginary parts at some antipodal pair](MandelbrotArea/OpenSeamSphere.lean). [The ratio there would be positive and equal to $-1$](MandelbrotArea/OpenSeamOdd.lean). Thus $y$ has a preimage on the inner disk.

## Interior neighborhoods on the parameter square

[Rescaling the disk lemma](MandelbrotArea/SeamSquarePlane.lean) gives openness for a continuous injection on an open subset of the plane. [Clipping both coordinates to the unit interval](MandelbrotArea/SeamSquareBasic.lean) is surjective onto the square and injective over its interior.

[Every open subset of the interior has open image](MandelbrotArea/SeamSquareMain.lean) for a continuous square map injective on the interior. Thus the image of the full interior is a neighborhood at each interior time, even if the end edges collapse to marked points.

## Two sides of simultaneous strips

[Use one closed square per strip](MandelbrotArea/SweepFrameBasic.lean). At interior times the maps avoid the marks and the strip, transverse parameter and time are jointly determined by the point. Both end edges can map to the same mark. Keep all marks and one common interior transverse coordinate in each strip.

[Each unmarked point lies on an open arc reaching a mark in its closure](MandelbrotArea/SweepFrameArc.lean). In its strip the open square supplies a neighborhood. [The two open halves avoid the entire trace and cover the remaining points](MandelbrotArea/SweepFrameSides.lean). [Both closures contain every central point there](MandelbrotArea/SweepFrameHalves.lean). Hence [the trace has the required local sides](MandelbrotArea/SweepFrameMain.lean).

For finitely many strips [one can choose a real pole outside the full squares and any given compact set](MandelbrotArea/SweepFrameCompact.lean). [An injective change of coordinates continuous on the squares transports the trace](MandelbrotArea/SweepFramePush.lean). [Applying inversion first](MandelbrotArea/SweepFrameInvert.lean) leaves just the radial condition at the marks to check.

## Radial charts at the marks

In each closed island assume [every noncentral point of the trace in its open chart lies on a full radius in the trace](MandelbrotArea/SweepRadialBasic.lean). If a positive contraction landed on such a radius, [it would still be a nonzero disk point](MandelbrotArea/SweepRadialPoint.lean) and [cancellation would recover the original direction and radius](MandelbrotArea/SweepRadialCancel.lean). Thus the chart complement is stable under positive contraction.

[The inverse on the open disk supplies the local derivative and inverse data](MandelbrotArea/SweepRadialInverse.lean). [Choose a real pole avoiding every closed island and strip](MandelbrotArea/SweepRadialPole.lean). [Composition with inversion preserves the closed charts](MandelbrotArea/SweepRadialInvert.lean). [This gives a framed inverted diagram from the strip and radius conditions](MandelbrotArea/SweepRadialMain.lean), allowing isolated marks and loops.

## Simultaneous capped verticals

[Traverse the full closed base interval of each long passage](MandelbrotArea/LaneSquareBasic.lean). [The physical rectangles identify the lane and both coordinates](MandelbrotArea/LaneSquareJoint.lean), including both rims. [Each entire rim has a continuous unit direction in one fixed chart](MandelbrotArea/LaneSquareGate.lean).

[The verticals miss every mark](MandelbrotArea/LaneSquareRegion.lean). [The outward radial caps vary continuously on the square](MandelbrotArea/LaneSquareCap.lean). A cap collision at positive radius [identifies the radius and direction](MandelbrotArea/LaneSquareUnit.lean) by taking norms, hence [the physical rim points, transverse coordinates, lanes and faces coincide](MandelbrotArea/LaneSquareCollision.lean). This still identifies the face when both labels agree.

[Joining the caps and verticals gives a continuous square per lane with the required marked class](MandelbrotArea/LaneSquareMain.lean). The separate time classification is needed to turn this into injectivity across the whole family.

## The framed diagram exists

**[Every finite layout with pairwise disjoint closed islands has a framed diagram representing all its lanes in both orientations](MandelbrotArea/LaneTraceDiagram.lean).** This supplies the diagram assumed in the complete-code estimate without choosing a new representative for each word.

[Use the exact cap clocks](MandelbrotArea/LaneTraceBasic.lean), assigning the joins at times $1/4$ and $1/2$ to radius one. [Only the two endpoint times meet marks](MandelbrotArea/LaneTraceEnds.lean). [Joint injectivity at all interior times](MandelbrotArea/LaneTraceJoint.lean) follows from the disjoint physical rectangles, the cap collision lemma and separation of the open vertical from the closed islands. A collision on a cap determines the face before the time is recovered.

[A noncentral disk point avoids all marks](MandelbrotArea/LaneTraceUnmarked.lean). If it belongs to a central path, [it is on a cap in that very disk](MandelbrotArea/LaneTraceDisk.lean), so [the full radius in its chart is on the path](MandelbrotArea/LaneTraceDirection.lean). [These are the simultaneous strips and radial segments needed for the framed diagram](MandelbrotArea/LaneTraceMain.lean). Reversing the same central paths does not change the trace.

## Full codes on physical leaves

**[Full-code mass bound](MandelbrotArea/BoxCodeMain.lean).** For $p=m+1$, base widths at most $W$, and at most $C$ complete codes per primary starting mark, the transverse mass represented by those codes at stage $8p$ is at most

$$
p\left(\frac W5+\frac{44 C}5\right).
$$

The hypotheses are the marked block, a layered disk family with frames, centered base and final layouts, and the uniform stage fit with tolerance at most $1/100$. [The diagram follows from the base layout](MandelbrotArea/BoxCodeDiagram.lean). [Every physical leaf has an essential primary gap](MandelbrotArea/BoxCodePrimary.lean). There are [exactly $p$ possible starting marks](MandelbrotArea/BoxCodeCount.lean) and [at most $16p/5$ physical ordered pairs](MandelbrotArea/BoxCodeEndpoint.lean), since both labels are fixed across a box. [Uniqueness of the contact labels](MandelbrotArea/BoxCodeCover.lean) puts every complete code under the earlier pair estimate [on precisely the measured leaves](MandelbrotArea/BoxCodeBasic.lean).

## How much mass must reach new disks

**[The lower bound for stopped prefixes](MandelbrotArea/BoxStopFloor.lean)** uses a marked block, its centered base layout and the uniform stage fit at tolerance $1/100$. Write $p=m+1$. Choose the layout at depth $8p$, the entire disk filtration and the frames **before** choosing a positive stopping count $h$. For each $h$ one can select a bounded list of codes per starting mark such that for **every** base width $W_i$ the mass of the corresponding stopped prefixes is at least

$$
p\left(\frac{301}{10000}W_i-E(h)\right),
\qquad E(h)=2e^\pi+\operatorname{cutoffCost}(256,h)
  +\frac{44}{5}\operatorname{codeLimit}(256,h).
$$

[Each such prefix](MandelbrotArea/BoxStopBasic.lean) has fewer than $\operatorname{visitLimit}(256,h)$ letters, exactly $h$ distinct departure labels and a new last arrival. [The code list](MandelbrotArea/BoxStopPool.lean) therefore controls two kinds of leaves. Outside [the two measured losses](MandelbrotArea/BoxStopLoss.lean), [the physical word is either complete or stops on discovering that last new disk](MandelbrotArea/BoxStopClass.lean).

[The rectangle areas give the total transverse mass](MandelbrotArea/BoxStopArea.lean). [Outer subadditivity](MandelbrotArea/BoxStopSplit.lean) and [the complete-code estimate](MandelbrotArea/BoxStopMain.lean) charge at most $21pW/100$ plus additive terms for the complete words and losses, with $W$ the maximum width. The earlier area lower bound contributes $2401pW/10000$ before additive terms. Their difference gives the coefficient above.

The missing upper estimate has to control many new arrivals simultaneously. For any fixed $h$, a bound $p(\lambda W+C)$ with $\lambda<301/10000$ and uniform $C$ on these stopped prefixes would force a uniform bound for $W$.

## First contact with the stopping disk

[A stopped code determines the terminal label and the entire set of visited disks](MandelbrotArea/FirstArrivalMain.lean). With $h$ distinct departure labels the set has exactly $h+1$ members. [Matching a code preserves the relevant labels and length](MandelbrotArea/FirstArrivalLabels.lean).

[Cut the physical word at the end of its last recorded gap](MandelbrotArea/FirstArrivalCut.lean), before any further connector. [The earlier half-open time interval visits exactly the departure labels](MandelbrotArea/FirstArrivalEarlier.lean). In particular [the last disk was not touched earlier](MandelbrotArea/FirstArrivalBasic.lean), including at a tangency. [The resulting time is unique](MandelbrotArea/FirstArrivalUnique.lean) and [the endpoint lies on the frontier of that disk](MandelbrotArea/FirstArrivalEdge.lean). The endpoint may be the very end of the vertical.

## Excluding points by square roots on a trace

[If a compact planar set $K$ misses $a$ and carries a continuous square root of $z-a$, then $a$ lies outside its filled hull](MandelbrotArea/SquareHullMain.lean). The root must be single-valued on the set. A choice along a parametrization alone would allow a circle traversed twice.

If the hull contained $a$, [take the component containing zero](MandelbrotArea/SquareHullBasic.lean) in its preimage under $z\mapsto z^2+a$. [It is compact](MandelbrotArea/SquareHullCompact.lean). Its connected outer boundary [maps into the frontier of the hull](MandelbrotArea/SquareHullFrontier.lean), hence into $K$, and [is invariant under negation](MandelbrotArea/SquareHullSign.lean). [The root would give incompatible choices at two opposite points](MandelbrotArea/SquareHullSplit.lean).

[Excluding one point excludes its entire connected set disjoint from the trace](MandelbrotArea/SquareHullAvoid.lean). Thus for a finite set of exceptional points, it suffices to test one mark per unvisited disk and the remaining exceptional points directly. The resulting continuous map on the plane fixes the trace and omits all exceptional points.

## The whole prefix relative to omitted marks

[Two stopped prefixes with matching physical words and the same initial and final labels are homotopic after capping, relative to all unvisited marks at once](MandelbrotArea/UnvisitedMain.lean). The homotopy fixes the endpoints. This reduces the square-root comparison at each unvisited mark to lifting one homotopy square.

[The two prefixes miss all the omitted disks](MandelbrotArea/UnvisitedBasic.lean), since [the lists of visited labels agree](MandelbrotArea/UnvisitedHit.lean). [Transfer the splice of the significant gaps](MandelbrotArea/UnvisitedBlock.lean). [Restoring the last connector preserves its class](MandelbrotArea/UnvisitedTrim.lean). [Restoring the first connector on both paths](MandelbrotArea/UnvisitedSplit.lean) gives the full capped paths. The connector argument allows infinitely many contact times.

## Root transport at omitted marks

[At an unvisited mark, matching stopped words determine identical square-root transitions between the two endpoint disks](MandelbrotArea/RootStepArrival.lean). Each disk may use any fixed continuous branch.

[Prescribe the two endpoint values](MandelbrotArea/RootStepBasic.lean). Along a path avoiding the mark [a root lifts from the initial value](MandelbrotArea/RootStepLift.lean), and [that value determines its terminal value](MandelbrotArea/RootStepUnique.lean). [Lift the homotopy square](MandelbrotArea/RootStepSame.lean) to transfer both endpoint values. [Joining](MandelbrotArea/RootStepJoin.lean) and [restricting](MandelbrotArea/RootStepParts.lean) at the exact cap times show that [the caps do not change the transition relative to the fixed branches](MandelbrotArea/RootStepMain.lean). This is why the comparison requires no separate sign information at unvisited marks.

## Square roots on a pair of stopped paths

[Two matching prefixes with disjoint sides and compact connectors in the endpoint disks admit a continuous square root relative to every unvisited mark](MandelbrotArea/RailRootArrival.lean). In fact the whole unvisited disk misses their trace. This statement includes the original physical endpoints.

[Each side is injective and meets the connectors only at its two ends](MandelbrotArea/RailRootBasic.lean). [A root along such a side descends to its image](MandelbrotArea/RailRootArc.lean). Choose [branches on both endpoint disks](MandelbrotArea/RailRootChart.lean). If both transitions are negative, [reverse the terminal branch](MandelbrotArea/RailRootSign.lean). Now [the four pieces agree on every intersection](MandelbrotArea/RailRootMeet.lean). [Paste the branches on closed pieces](MandelbrotArea/RailRootGlue.lean) to get [a single root on the trace](MandelbrotArea/RailRootMain.lean). This last step matters because a parametrization that goes twice around a circle admits a closed square-root lift even when the circle encloses the puncture.

## A finite sign test for the actual punctures

[At depth $8p$, two paths matching the same stopped word can be compared using at most $2^{2048(h+1)}$ sign patterns](MandelbrotArea/RailAvoidRaw.lean) when the word visits $h+1$ different disks. Write $g=f^{8p}$ for the iterate, $V$ for the first $8p$ critical values and $Z=g^{-1}(V)$. This bound does not depend on $p$.

[Record the positive signs only for points of $Z$ in visited disks](MandelbrotArea/RailAvoidBasic.lean). The [finite union and power set bounds](MandelbrotArea/RailAvoidCount.lean) use the earlier estimate of at most 2048 such points per disk. On the paired trace, [equal signs give roots for these punctures](MandelbrotArea/RailAvoidRoot.lean). Each remaining puncture lies in a disjoint connected disk whose mark already has a root. [The plane therefore admits a continuous map agreeing with the identity on the trace and missing every puncture](MandelbrotArea/RailAvoidMain.lean).

This statement assumes disjoint sides, compact connectors, a trace avoiding $Z$, and fixed branches on the connectors. [The bottom branches exist on any injective arc missing $Z$](MandelbrotArea/RailAvoidBottom.lean). [First contact](MandelbrotArea/RailAvoidPrefix.lean) and [the physical ranges](MandelbrotArea/RailAvoidRange.lean) allow the side hypotheses to be checked in a closed rectangle.

## Terminal connectors with finitely many excluded tips

[Every closed disk chart admits one system of radial connectors and branches for a finite puncture set](MandelbrotArea/SpokeMain.lean). [Move the center to an interior point off the punctures](MandelbrotArea/SpokeCenter.lean). [Radii from distinct rim tips can meet only at that center](MandelbrotArea/SpokeDistinct.lean), so [only finitely many tips give a radius meeting a puncture](MandelbrotArea/SpokeFinite.lean).

For each puncture [prescribe the same starting root on every usable radius](MandelbrotArea/SpokeBranch.lean). [A single function agrees with the individual branches](MandelbrotArea/SpokeFamily.lean). Continuity on each radius suffices for continuity on each two-radius union, by compactness. [Such a union is a compact path connected connector inside the disk](MandelbrotArea/SpokeRoof.lean). The construction excludes [bad tips](MandelbrotArea/SpokeBasic.lean) and imposes no restriction on earlier crossings of any radial cuts.

## The physical comparison on a closed rectangle

[Two distinct verticals with the same starting mark, stopped code and restricted signs now admit a common plane map fixing their trace and avoiding the punctures](MandelbrotArea/LaneRoofAvoid.lean). It fixes the **entire** bottom, both stopped sides and their common roof. For a marked block the uncut bottom misses every inverse critical value, by the rim formula.

[Choose the terminal connectors on all disks once](MandelbrotArea/LaneRoofBasic.lean). [Exclude the punctures and the finitely many unusable tips](MandelbrotArea/LaneRoofTip.lean). Closed box injectivity means that [the surviving open set loses only finitely many transverse parameters](MandelbrotArea/LaneRoofTrim.lean). [The bottom is compact, connected and carries fixed branches](MandelbrotArea/LaneRoofBottom.lean) on [a single primary rim](MandelbrotArea/LaneRoofEdge.lean). [The retained sides meet either connector only at their prescribed endpoints](MandelbrotArea/LaneRoofArm.lean). [Together these give the hypotheses of the finite sign test](MandelbrotArea/LaneRoofMain.lean). A stop exactly at the far edge of the box is allowed.

## Lift the comparison to a punctured ball

[The comparison trace now lifts through a holomorphic projection with a prescribed value over any one point](MandelbrotArea/PunctureTrace.lean). Take the projection onto the ball of radius $2R$ minus the finitely many punctures, with the punctures inside radius $R$. Assume the polynomial image of the trace stays within radius $R$.

[Radial clipping fixes that smaller closed ball](MandelbrotArea/PunctureCut.lean). [The complement of the punctures is connected](MandelbrotArea/PunctureConnect.lean). Increasing the clipping radius just enough to fix any two prescribed points proves [connectedness of the punctured ball and gives the projection](MandelbrotArea/PunctureMain.lean). Compose the earlier plane extension with the polynomial, then clip and [lift the resulting continuous map from the whole plane](MandelbrotArea/PuncturePlane.lean). On the trace it still projects to the original polynomial. [Lifts agree on connected pieces once they agree at one point](MandelbrotArea/PunctureUnique.lean). [Analyticity and nonvanishing derivatives transfer on open pieces](MandelbrotArea/PunctureAnalytic.lean) where the original function has these properties.

## One lift of all retained verticals

[All retained verticals and the entire bottom admit a single continuous lift through the auxiliary projection](MandelbrotArea/LaneDeformMain.lean). This includes both endpoints of each retained vertical. The bottom must avoid the inverse punctures, and the projected box must fit inside the smaller closed ball.

The [parameter set](MandelbrotArea/LaneDeformBasic.lean) can fail to be open or closed. Starting at a fixed point of the bottom, [move horizontally to the foot of each segment and then vertically to the chosen height](MandelbrotArea/LaneDeformAcross.lean). Each motion stays in the retained set, whose [physical image misses the punctures](MandelbrotArea/LaneDeformOff.lean). [Lift these two homotopies](MandelbrotArea/LaneDeformLift.lean) and [pass through the embedding of the closed box](MandelbrotArea/LaneDeformImage.lean). The physical image is [connected because the bottom meets every retained vertical](MandelbrotArea/LaneDeformConnect.lean). Thus the lift stays coherent across the deleted parameters along the bottom.

## Recover a whole lane by one analytic inverse

[One analytic map from the auxiliary disk recovers every point of a lifted physical lane](MandelbrotArea/RawSheetRecover.lean). In particular the single continuous lift on the retained set is injective. It can be moved so that any chosen point lies at a specified lift of its polynomial image. [Move the analytic inverse by the inverse deck transformation at the same time](MandelbrotArea/RawSheetMove.lean).

To obtain the inverse, [take successive analytic square roots through one prescribed point](MandelbrotArea/RawSheetSquare.lean). A zero in an intermediate step would force an omitted critical value. [Agreement at the one starting point propagates over the connected physical set](MandelbrotArea/RawSheetUnique.lean), which gives [the same inverse on all the surviving verticals](MandelbrotArea/RawSheetMain.lean). It is [regular and locally injective](MandelbrotArea/RawSheetRegular.lean) on the auxiliary disk. On open subsets of the retained physical set, [the forward lift is regular, analytic and open](MandelbrotArea/RawSheetLift.lean).

## A common lifted terminal component

[Two retained verticals in a lane with matching stopped words and sign sets reach the same lifted component over the terminal target disk](MandelbrotArea/RailLiftLane.lean). Here the raw polynomial must take the physical terminal disk into that target and the projected sets must fit the chosen clipping radius. The comparison uses the one lift of the lane, with a single arbitrary choice of starting value.

[The bottom together with the two sides is connected](MandelbrotArea/RailLiftCommon.lean). [Lift the comparison trace from one point on this connected set](MandelbrotArea/RailLiftExtend.lean). Uniqueness gives the given lift on both sides. The [original analytic inverse also recovers the new connector](MandelbrotArea/RailLiftRecover.lean). [Its image joins the two terminal lifts](MandelbrotArea/RailLiftJoin.lean) within the preimage of the target. [Thus the two path components coincide](MandelbrotArea/RailLiftMain.lean), even though the two sides could have followed very different paths before arriving.

## A uniform number of terminal components per lane

[Fix a lane, the auxiliary projection, the terminal connectors and a word budget $N$ per initial mark](MandelbrotArea/SignedStopMain.lean). Assume the projection radius includes the critical values, projected box and all target islands as specified there. If the paths stop on reaching $h$ new physical disks, the retained paths require at most

$$
 N\,2^{2048(h+1)}
$$

[signed records in that lane](MandelbrotArea/SignedStopLane.lean). Every such record determines one actual terminal component over the corresponding target island. Different transverse coordinates may stop at different times.

[The starting mark is fixed by the bottom](MandelbrotArea/SignedStopStart.lean). [Each early path supplies a record](MandelbrotArea/SignedStopChoose.lean) and [the sign count is uniform across its possible words](MandelbrotArea/SignedStopCount.lean). [The target label is read from the pushed orbit](MandelbrotArea/SignedStopTarget.lean), while it is the raw polynomial that maps the entire disk into that target. [The first-arrival information](MandelbrotArea/SignedStopVisits.lean) and [terminal component comparison](MandelbrotArea/SignedStopIsland.lean) hold for any two witnesses of the same record.

## The full early mass in one auxiliary cover

[Under the same marked block, fitted stages and centered base hypotheses as the early mass bound, one can now choose a single auxiliary cover for all lanes and stopping counts](MandelbrotArea/SignedBoxMain.lean). The radius, projection, disks, labels and terminal connectors in the preceding arguments are supplied by this construction.

[One radius contains all projected boxes, all critical values and the pools up to height $2/5$](MandelbrotArea/SignedBoxRadius.lean). [Each target island contains between one and eight distinct punctures in its interior](MandelbrotArea/SignedBoxPost.lean). [The pushed orbit fixes the primary labels at depth $8p$](MandelbrotArea/SignedBoxOrigin.lean). [The finite deletion leaves transverse mass unchanged](MandelbrotArea/SignedBoxMass.lean), even for arbitrary membership tests.

For every $h>0$, [choose one lift for each lane](MandelbrotArea/SignedBoxLayout.lean). The surviving early paths have mass at least $p(301W/10000-E(h))$ for each base width $W$. In each lane they use at most $\mathrm{codeLimit}(256,h)2^{2048(h+1)}$ signed records. [Each realized record gives an actual first arrival after a bounded physical word](MandelbrotArea/SignedBoxVisit.lean) and determines the terminal lifted component. Controlling all the earlier lifted components and their simultaneous transverse cost is still required.

## How a comparison arc meets its filled region

[Let a compact connected set contain both ends of an injective continuous arc. At every interior point of the arc outside that set, newly enclosed points accumulate](MandelbrotArea/HullArcMain.lean). Here the enclosed points are the [solid hull minus the original trace](MandelbrotArea/HullArcBasic.lean). This conclusion does not require the remaining part of the trace to be a simple arc.

Otherwise [cut out a short middle subarc](MandelbrotArea/HullArcLocal.lean) disjoint from the closure of the newly enclosed region and the original connecting set. [The remaining trace is compact and connected](MandelbrotArea/HullArcConnect.lean). [Adjoin the closure of the newly enclosed region to it](MandelbrotArea/HullArcTrim.lean). Its frontier is still in the remaining trace, so it stays connected. Its union with the middle arc is the full hull. Connected intersection now applies, yet [the intersection consists of the two cut endpoints](MandelbrotArea/HullArcIntersection.lean), [which are distinct](MandelbrotArea/HullArcPair.lean).

## Local geometry above the rim

[Each path component above a closed target disk is open and closed relative to its full inverse image in the covering disk](MandelbrotArea/IslandLocalMain.lean). At a rim point [intersect a ball in chart coordinates with the closed unit disk](MandelbrotArea/IslandLocalPatch.lean) and [lift the resulting connected patch by a local inverse](MandelbrotArea/IslandLocalSheet.lean). Thus [a sufficiently close point projecting into that disk belongs to the same component](MandelbrotArea/IslandLocalBasic.lean). This also proves [compactness on intersection with each compact subset of the covering disk](MandelbrotArea/IslandLocalClosed.lean).

[The open interior of the target disk is connected and dense in it](MandelbrotArea/IslandLocalDisk.lean). In the covering plane [the solid hull of a compact trace in the unit disk stays in the disk](MandelbrotArea/IslandLocalHull.lean) by applying the defining estimate to the identity function. These two facts let us test each lifted component by its compact projected image.

## A missing interior point excludes an entire lifted component

[Fix one component above a closed disk and suppose the trace meets it only over the rim](MandelbrotArea/IslandHullMain.lean). If the projection omits even one interior point, filling the trace adds no points of that component. In particular a component disjoint from the trace misses its full hull. Other components above the same disk can meet the trace freely.

Indeed the part of the hull on this component has compact projected image. [Every newly enclosed point on the component gives a relative neighborhood in that image](MandelbrotArea/IslandHullBasic.lean). Its intersection with the open disk interior is therefore open and closed there. [The omitted point forces that intersection to be empty](MandelbrotArea/IslandHullImage.lean). Even a new rim contact would give an interior point by density. [The marked target disks have the required omitted points](MandelbrotArea/IslandHullOmit.lean).

At a starting point [all the other physical holes can be excluded locally](MandelbrotArea/IslandHullSide.lean), so the new points near that start recover into the exterior. [Local injectivity transfers a relative neighborhood to the cover](MandelbrotArea/IslandHullRecover.lean), and [connected subsets missing the trace stay on the side they enter](MandelbrotArea/IslandHullPrefix.lean).

## Entry between two connected starting points

[Consider a retained vertical starting strictly between the two feet of a compact connected set](MandelbrotArea/HullEntryMain.lean). Close the set with the intervening bottom arc. Suppose the middle foot misses the connector, and near that foot the newly enclosed points recover into the physical exterior. Every positive prefix of the middle vertical missing the trace then lies wholly in the newly enclosed region.

[The bottom remains continuous and injective](MandelbrotArea/HullEntryFloor.lean) even when some verticals have been deleted. [A small open half-ball over the retained foot fits in the chart](MandelbrotArea/HullEntryBall.lean), where the recovering map is injective and the connector is absent. [Its lift contains a relative neighborhood on the exterior side](MandelbrotArea/HullEntryPatch.lean). [The lifted patch is connected and avoids the bottom](MandelbrotArea/HullEntryMiddle.lean). Accumulation of newly enclosed points therefore puts the whole patch inside. [Every positive prefix meets the patch](MandelbrotArea/HullEntryShort.lean), so connectedness gives the conclusion up to the indicated time.

## One enclosing trace for all the intervening paths

[Fix two retained verticals ending on the same path-connected lifted set](MandelbrotArea/HullRailsBasic.lean). [Choose one compact connector in that set](MandelbrotArea/HullRailsRoof.lean), [attach the two closed vertical segments](MandelbrotArea/HullRailsTrace.lean) and close the trace with the bottom. [The trace stays in the covering disk](MandelbrotArea/HullRailsBase.lean) and [no middle vertical meets the two flanks](MandelbrotArea/HullRailsSeparate.lean).

[The same trace encloses every intervening positive prefix](MandelbrotArea/HullRailsMain.lean) for which the local exterior condition holds and the closed prefix avoids the terminal set. The prefix need not have the earlier itinerary of either flank. [Flanks starting outside another hull stay outside until their stops if they avoid its trace before those stops](MandelbrotArea/HullRailsPrior.lean). The final contact can be on the other trace.

## One physical disk for each lifted component

[The target layout and the punctured cover define a family of nonempty path components](MandelbrotArea/LiftedFamilyBasic.lean). [They are disjoint](MandelbrotArea/LiftedFamilyApart.lean), and [their union inside the covering disk is the preimage of the complement of the exterior](MandelbrotArea/LiftedFamilyOutside.lean). [The marked construction supplies the required omissions and the actual physical preimage identity](MandelbrotArea/LiftedFamilyMarked.lean).

[Each component recovers into one physical disk under a given inverse sheet](MandelbrotArea/LiftedFamilyMain.lean). Indeed [a connected set in a finite union of disjoint compact disks remains in the disk it meets](MandelbrotArea/LiftedFamilyMap.lean). The lifted family itself may be infinite. [Its compact intersections and the hull exclusion apply component by component](MandelbrotArea/LiftedFamilyCompact.lean).

## The starting island and the correct side of the trace

[The entire lifted bottom starts on one component over the target rim](MandelbrotArea/StartIslandMain.lean). This uses [the target label and rim of the initial primary](MandelbrotArea/StartIslandTarget.lean), [path connectedness along the full bottom](MandelbrotArea/StartIslandFoot.lean) and [recovery of that component into the same primary](MandelbrotArea/StartIslandConstruct.lean). These choices work after changing the lift and its inverse together.

[Positive flank times before the stopped ends cannot meet this component](MandelbrotArea/StartIslandAvoid.lean), since they recover into the physical exterior. If the roof is on a different component, all remaining contacts are over the rim. [The compact image argument gives the required local side](MandelbrotArea/StartIslandSide.lean). Consequently the enclosing trace contains every positive middle prefix whose closed prefix has avoided the terminal component.

## Two flanks bound the entire set of visits

[If three retained verticals stop at their respective first arrivals on one lifted component, every component seen by the middle prefix is seen by one of the outer two](MandelbrotArea/LiftedVisitMain.lean). This includes all contacts, even tangencies. It does not require that the three earlier itineraries agree.

[The shared component differs from the start and the shorter prefixes miss it](MandelbrotArea/LiftedVisitStop.lean). A positive contact before arrival lies inside the common hull, so its lifted component must meet the trace. [Each component meeting the trace occurs on a flank](MandelbrotArea/LiftedVisitTrace.lean), including [the bottom and terminal components](MandelbrotArea/LiftedVisitEnds.lean). [The marked layout supplies the shared lane geometry](MandelbrotArea/LiftedVisitLane.lean).

Consequently if each closed prefix visits at most $b$ components, the union of all visits has size at most $2b$. [For a finite sample take its two extreme parameters](MandelbrotArea/LiftedVisitOrder.lean). If the assertion failed for any group, finitely many witness parameters would already violate the finite bound. No measurability, closedness or attained extrema of the full group are needed. The bound per individual prefix still has to be proved for the stopped codes.

## Matching first stops and distinct discoveries

[The physical disk system is the full inverse image of the target holes](MandelbrotArea/VisitMatchActual.lean). [Every physical contact along a retained path produces a lifted component](MandelbrotArea/VisitMatchContact.lean). Under the chosen inverse sheet the entire component returns to the same physical disk. [Choosing a component for each visited mark is therefore injective](MandelbrotArea/VisitMatchCount.lean).

[Every signed stopped record discovers at least as many distinct lifted components as distinct physical marks](MandelbrotArea/VisitMatchMain.lean), provided the lifted list is finite. [The final stop lies over its specified target](MandelbrotArea/VisitMatchEnd.lean). [The physical first arrival is the first visit to that component](MandelbrotArea/VisitMatchFirst.lean), even if a different lift of the same target label appeared earlier.

## What an overlap forces between starting components

[Consider two pairs of flanking paths with the same terminal lifted component and intervening witnesses passing through the same point](MandelbrotArea/TracePairMain.lean). Each witness avoids the terminal component through that point. Suppose the two pairs of flanks are disjoint before arrival. Then the starting components agree, or one pair has already visited the other starting component. [This tests only the earlier visits of the selected flanks](MandelbrotArea/TracePairLists.lean). The central paths may have different itineraries.

[The compact traces need only the properties recorded here](MandelbrotArea/TracePairBasic.lean). If neither starting component occurred on the opposite trace, each would miss the opposite hull. [The second pair of flanks would also remain outside the first hull until arrival](MandelbrotArea/TracePairFlanks.lean). [The first middle prefix](MandelbrotArea/TracePairPrefix.lean) would therefore avoid the second trace. [It could never reach the common point inside that hull](MandelbrotArea/TracePairOpposite.lean). No disjointness of the two connectors on the terminal component is required.

## A change of lifted component gives a physical gap

[If a closed leaf segment starts on one lifted component and later meets another, it contains an open physical gap whose ends are on different components](MandelbrotArea/VisitChangeMain.lean). [Contact times with the first component are compact](MandelbrotArea/VisitChangeClosed.lean). [Local separation](MandelbrotArea/VisitChangeNear.lean) makes [the set of all other contact times compact too](MandelbrotArea/VisitChangeOther.lean), without requiring finitely many lifted components.

[Take the first of the other contacts, then the last contact with the starting component before it](MandelbrotArea/VisitChangeGap.lean). No contact of either kind lies between. [The preimage identity turns this into a gap for the physical disks](MandelbrotArea/VisitChangeHit.lean).

## Counting lifted visits in a physical word

[A signed record bounds the number of lifted components on its closed prefix by the word length plus one](MandelbrotArea/VisitWordMain.lean), assuming [each peripheral gap ends on the lifted component where it began](MandelbrotArea/VisitWordBasic.lean). The lower bound is the number of distinct visited physical marks.

For the upper bound, [a part of the word containing no significant gap stays on one component at all its contact times](MandelbrotArea/VisitWordQuiet.lean). Otherwise the change lemma gives a gap contradicting the peripheral return assumption. [A significant gap contributes no open-time contacts](MandelbrotArea/VisitWordSplit.lean). [Induction counts one component per intervening part](MandelbrotArea/VisitWordCount.lean), including the final one. [The actual word and the recorded word have the same length](MandelbrotArea/VisitWordRealize.lean). [The first hit of each visited component is attained](MandelbrotArea/VisitWordFirst.lean).

The peripheral return assumption requires comparing an ordinary lift of the gap with the lift in the common punctured cover.

## Enlarging a target disk preserves its lifted components

[Two lifts above the original disk that can be joined over a sufficiently small enlargement were already joined over the original disk](MandelbrotArea/LiftRetractionMain.lean). [Choose the larger chart to contain no new punctures](MandelbrotArea/LiftRetractionGrow.lean). The original punctures are all strictly interior.

[In chart coordinates](MandelbrotArea/LiftRetractionInverse.lean) [clip to a radius decreasing continuously from the enlarged radius to one](MandelbrotArea/LiftRetractionContinuous.lean). [All exterior points stay outside the old interior and the closed old disk stays fixed](MandelbrotArea/LiftRetractionClip.lean). The projected path therefore deforms without crossing any puncture. [Lifting with both ends fixed](MandelbrotArea/LiftRetractionSquare.lean) places the new path above the original disk.

## A unique component at the low end of a lifted strip

[Fix one ordinary target strip and lift it into the auxiliary cover](MandelbrotArea/StripAnchorExists.lean), clipping the projection outside the radius used by the physical boxes. [There is a sufficiently thin lower band inside a grown target chart](MandelbrotArea/StripAnchorRoom.lean). [Its lifted image is path connected over the enlargement](MandelbrotArea/StripAnchorJoin.lean).

[All points over the original closed target that attach to this band are on the same lifted component](MandelbrotArea/StripAnchorMain.lean). Indeed their connecting paths concatenate over the enlargement, so the retraction applies. [A terminal tail supplies such a connection by continuity of the physical lift](MandelbrotArea/StripAnchorTail.lean). [Agreement at one open time fixes the comparison along the whole open path](MandelbrotArea/StripAnchorMatch.lean). This requires neither a limiting horizontal coordinate at the rim nor periodicity of the auxiliary strip lift.

## How a physical gap meets the terminal edge

[Normalize the inverse sheet at the arrival side](MandelbrotArea/StripArcNormalize.lean) and [take coordinates on its ordinary strip](MandelbrotArea/StripArcPlace.lean). [A departure on the same side starts at height zero. Every different side starts at height one](MandelbrotArea/StripArcHeight.lean). [Integer period shifts preserve both alternatives](MandelbrotArea/StripArcShift.lean), and [a crossing contains a pair of points at any prescribed distance strictly between zero and one](MandelbrotArea/StripArcWidth.lean).

[For a return along the low edge, any continuous auxiliary lift over the closed path has both endpoints on the same component above the target](MandelbrotArea/StripArcMain.lean). Choose a common anchor at one interior time. Both tails then attach to its thin band. Only the height has to converge at either end.

## Peripheral gaps preserve the lifted component

[Use one ordinary lift on the actual gap for the pushed iterate and the polynomial](MandelbrotArea/GapStripLift.lean). [Joining the two recorded caps identifies its end sides and gives the full class at cutoff $1/4$](MandelbrotArea/GapStripEnds.lean). [Testing for peripherality relative to the entire inverse mark set now gives the two strip alternatives](MandelbrotArea/GapStripClass.lean). A peripheral gap starts low and has identical target labels at its ends. A nonperipheral one crosses from high to low.

[The auxiliary lift is defined on the closed segment](MandelbrotArea/GapStripPhysical.lean). [Its endpoints project into the specified islands, whose rims avoid the punctures](MandelbrotArea/GapStripRoom.lean). Thus [every peripheral gap on a recovered lane returns to its original lifted component](MandelbrotArea/GapStripMain.lean). This supplies the return hypothesis used in counting visits on quiet connectors. In particular every change of component requires a crossing, even when the projected labels coincide.

## A finite set of lifted components for each lane

[For a signed record with stopping count $h$, every realizing prefix meets between $h+1$ and $b$ components](MandelbrotArea/VisitPoolCount.lean), where $b$ is the visit limit. The lower estimate comes from the different physical marks. The upper estimate counts only changes across the recorded gaps. [The stops are first hits of one fixed lifted component](MandelbrotArea/VisitPoolTerminal.lean).

[Two flanks suffice to cover the components of all such prefixes](MandelbrotArea/VisitPoolGroup.lean). The relation between base coordinates and stopping times needs no continuity. [Taking the union over the possible records](MandelbrotArea/VisitPoolMain.lean) gives at most $2b$ times the signed record limit, depending only on $h$. Every retained leaf admits a prefix with at least $h$ new components drawn from this one set. This bounds the number of possible targets on a lane even when the lane meets infinitely many contact times.

## Selecting first targets without ordering a whole group

[Take the earliest contact time of each lifted component met on a closed prefix](MandelbrotArea/FirstVisitTimes.lean). They are distinct since two lifted components cannot share a point. [Select the first $h+1$ components](MandelbrotArea/FirstVisitSelect.lean) and remove the initial one. [The prefix to each selected target meets at most $h+1$ components](MandelbrotArea/FirstVisitSmall.lean). Thus [there are at least $h$ possible first targets on this leaf, and each has a physical gap immediately before it](MandelbrotArea/FirstVisitMain.lean). [Take the last contact with any other component](MandelbrotArea/FirstVisitPrevious.lean), which exists even for infinitely many contacts.

[Grouping all the first hits of a target that satisfy this prefix bound](MandelbrotArea/FirstVisitGroup.lean) uses at most $2(h+1)$ components over the whole group. Earlier visits on different leaves need not agree in order or number.

## Disjoint tests at first arrival

[The gap before a first hit changes component](MandelbrotArea/HitGapBasic.lean). Thus [its capped path cannot be peripheral](MandelbrotArea/HitGapChange.lean) when the return property holds. [Gaps for two distinct first targets have disjoint open time intervals](MandelbrotArea/HitGapDisjoint.lean), since an end contact inside another gap violates the latter's defining condition. Coincident arrival times would put one point in both components.

[Pull the high-to-low strip crossing back to real leaf time](MandelbrotArea/HitGapTrace.lean). [Domination of the inverse squared speed along that strip arc](MandelbrotArea/HitGapTest.lean) suffices for the energy test. [A single density with this property for the selected targets yields the required number of tests](MandelbrotArea/HitGapMain.lean). Constructing such a density with controlled area cost is still required.

## Leaving room to choose paths on both sides

For each first target, consider all bases with a first hit visiting at most $h+1$ components. [Their cumulative outer length is continuous](MandelbrotArea/BaseBufferCont.lean), since moving a cut by $\delta$ changes it by at most $|\delta|$. [The two sides add to the original length](MandelbrotArea/BaseBufferCut.lean). The singleton at a cut has measure zero.

[At a cost of at most 20 in outer length](MandelbrotArea/BaseBufferQuantiles.lean), keep only positions with separated sets of length 10 on the left and on the right. [The allowed positions form an open set](MandelbrotArea/BaseBufferOpen.lean) even when the bases are nonmeasurable. [The two sets fit together in an open subset of the good bases of length at most 24](MandelbrotArea/BaseBufferCover.lean). [Deleting across all candidate targets](MandelbrotArea/BaseBufferMain.lean) therefore costs at most 20 times the size bound on the lane's finite set of components.

## Choosing four paths from an area bound

Compare two families, each with a buffer of length 10 on either side of its chosen point. Suppose the outer area of the pairs of bases whose open paths intersect is at most 48. [In each buffer of the first family some base excludes less than 5 in the second family](MandelbrotArea/RailSelectionRow.lean). Otherwise a measurable envelope of the bad pairs has area at least 50 by integration over its sections. [The two chosen bases together cannot exhaust either of the second family's buffers](MandelbrotArea/RailSelectionAvoid.lean). This [selects two paths from each family with no intersections across families at open times](MandelbrotArea/RailSelectionMain.lean).

[In comparing two first arrivals, it suffices to exclude intersections at open times](MandelbrotArea/RailSelectionEnds.lean). The two short paths of each witness end strictly before their first hit. If a path meets a second path at its initial point, its starting component already occurs among the other witness's visits. This is one of the allowed conclusions of the comparison.

## Bounding the area of intersecting pairs

Let $f$ be an injective holomorphic transition between the two strips where their images overlap. [Every intersecting pair of open verticals occurs among the values of $z\mapsto(\Re z,\Re f(z))$ on this overlap](MandelbrotArea/RailJacobianPairs.lean). The same pair can arise from arbitrarily many intersection points.

[The real differential in the direction $w$ is $(\Re w,\Re(w f'(z)))$](MandelbrotArea/RailJacobianDerivative.lean). [Its absolute determinant is bounded by $1+|f'(z)|^2$](MandelbrotArea/RailJacobianDet.lean). [Use the upper image inequality for the two labels and injective change of variables for the transition](MandelbrotArea/RailJacobianArea.lean). For boxes of area at most 24 each, [the pairs have outer area at most 48](MandelbrotArea/RailJacobianMain.lean), below the threshold 50 in the selection argument.

## Comparing two actual lanes at a common point

[Each recovered lane is injective and holomorphic on the open strip of any good open base](MandelbrotArea/RailChartAnalytic.lean). [The inverse is analytic on the image](MandelbrotArea/RailChartInverse.lean). Hence the transition on the overlap satisfies the pair area estimate, and [two paths on each side can be selected with all four cross-family intersections excluded at open times](MandelbrotArea/RailChartMain.lean).

Suppose two intervening paths pass through the same auxiliary point while their closed prefixes avoid a common terminal. For each lane take the set of components visited by all short first arrivals at this terminal. [Either the starting components agree, or one belongs to the other lane's visit set](MandelbrotArea/RailChartCompare.lean). Indeed, if neither start occurs in the other's set, [each misses the other's selected short paths](MandelbrotArea/RailChartShort.lean). The paths are then disjoint through their initial endpoints. The filled trace comparison gives the result. Neither intervening path is required to reach the terminal.

## A single multiplicity bound across all arrival ranks

At one point of the auxiliary disk fix a common terminal. [A buffered witness supplies a starting component and a set of at most $2(h+1)$ visits](MandelbrotArea/BufferedLaneAlternatives.lean). [Select one witness per distinct start](MandelbrotArea/BufferedLaneStarts.lean). For every pair of distinct starts one belongs to the other's set. [Counting the ordered pairs in both directions and adding the diagonal](MandelbrotArea/BufferedLanePairs.lean) gives at most $4h+5$ distinct starts.

For a single start, [evaluate the inverse maps at any one point of that component](MandelbrotArea/BufferedLaneStart.lean). All their values lie in the same primary disk and the same raw fiber, with at most 256 possibilities. [Equality there implies equality on the auxiliary disk](MandelbrotArea/BufferedLaneValue.lean), hence at the point under consideration. [The total number of distinct physical positions in any finite such family is at most $256(4h+5)$](MandelbrotArea/BufferedLaneMain.lean). This includes all first-arrival ranks at once.

## The open patch before a terminal

Allow all intervening good bases, whether their own leaves reach the terminal or not. [A physical point qualifies if its open-time position lies between buffers and its entire closed prefix avoids the terminal](MandelbrotArea/BufferedLaneBasic.lean). [The complement of the lifted component is open relative to the auxiliary disk](MandelbrotArea/BufferedPatchMiss.lean). [Parametrize each closed prefix on the same compact time interval](MandelbrotArea/BufferedPatchClock.lean). [Its lift depends continuously on the candidate position and normalized time](MandelbrotArea/BufferedPatchContinuous.lean).

[The avoidance condition is open by the tube lemma](MandelbrotArea/BufferedPatchMain.lean). [The physical chart maps these positions to an open set](MandelbrotArea/BufferedPatchOpen.lean). This avoids taking a measurable selection of stopping times or assuming regularity of the set of paths that reach the terminal.

## An open active set on each ordinary strip sheet

[Fix one lift of the radially clipped strip and one thin band at its lower edge](MandelbrotArea/AnchoredBandExists.lean). [All attached terminals agree for this choice](MandelbrotArea/AnchoredBandUnique.lean). Use [a window of twice the period width](MandelbrotArea/AnchoredBandWindow.lean) to include a representative of every horizontal class strictly inside the window.

At a coordinate in this window require that the projection is inside the clipping radius and the sheet lands in a buffered patch whose lift agrees with the fixed lift there. [Agreement persists locally by local injectivity of the auxiliary covering](MandelbrotArea/AnchoredBandOpen.lean). Thus [the active set is open](MandelbrotArea/AnchoredBandMain.lean) even after taking all possible buffered witnesses. [The pointwise multiplicity bound applies to the active sheets whenever their values at that coordinate are distinct](MandelbrotArea/AnchoredBandCount.lean).

## Finite sheet families on the ordinary strip

[Choose one inverse sheet through every preimage over the center of the ordinary disk](MandelbrotArea/StripFamilyIndex.lean). [Their values remain distinct and exhaust the fiber at each disk point](MandelbrotArea/StripFamilyEval.lean). [Composing with the ordinary strip lift gives regular maps](MandelbrotArea/StripFamilyMap.lean). [Agreement at one strip coordinate forces agreement on the whole band](MandelbrotArea/StripFamilyUnique.lean) by uniqueness for the polynomial away from its critical values.

[Charge each sheet separately, using a family with one member](MandelbrotArea/StripFamilyCost.lean). The cost is the area of its own open active set. [The resulting domination extends from the finite family to any physical sheet over this strip](MandelbrotArea/StripFamilyMain.lean). The global degree of the polynomial does not multiply this cost.

## A common density for all active strips

[Count the open sheets using indicators](MandelbrotArea/ActiveMassCount.lean) and [integrate the count](MandelbrotArea/ActiveMassIntegral.lean). At each coordinate the family of active sheets has cardinality at most $256(4h+5)$. Thus [their total coordinate area](MandelbrotArea/ActiveMassBound.lean) is at most this factor times [twice the label width](MandelbrotArea/ActiveMassWidth.lean). [Combine their physical tests](MandelbrotArea/ActiveMassSum.lean) and [sum over the labels](MandelbrotArea/ActiveMassTotal.lean).

[The common density](MandelbrotArea/ActiveMassMain.lean) has squared integral at most $2pW \cdot 256(4h+5)$ for $p$ labels of width at most $W$. This linear dependence on the visit budget $h$ is essential when comparing with a lower bound quadratic in $h$. One still has to show that the physical passages to the selected first hits are tested by this density.

## Changing lift preserves the entire buffered group

[A deck transformation carries every lifted island onto a lifted island](MandelbrotArea/MoveHitIsland.lean), by mapping paths in both directions. It [preserves first arrivals](MandelbrotArea/MoveHitFirst.lean) and transports [the entire set of visits](MandelbrotArea/MoveHitMet.lean) with [the same cardinality](MandelbrotArea/MoveHitCard.lean). The [inverse on the disk](MandelbrotArea/MoveHitLane.lean) supplies the new recovery map.

[The base set of early first hits therefore stays identical](MandelbrotArea/MoveHitMain.lean). No measurability of this set is required. Both cuts defining the buffer are unchanged, so the new patch contains every original open prefix position of each buffered early first hit.

## Charging each actual first arrival

[Align the recovered gap to the chosen anchor at one open point](MandelbrotArea/PaidArcAlign.lean). By uniqueness of lifts the paths agree throughout the open gap. [Their terminal component attaches to the low band](MandelbrotArea/PaidArcEligible.lean). [Invariance of the buffers](MandelbrotArea/PaidArcPatch.lean) places [the same physical point in the active patch](MandelbrotArea/PaidArcActive.lean).

For every point choose an integer period putting it strictly inside the doubled window. [Translate the physical inverse in the opposite direction](MandelbrotArea/PaidArcShift.lean). [Its weight is unchanged](MandelbrotArea/PaidArcCost.lean), so [the one physical density dominates along the original gap](MandelbrotArea/PaidArcTest.lean). No continuity of the chosen integer is needed. [An actual gap to a different lifted component departs high and arrives low](MandelbrotArea/PaidArcMain.lean), giving the full energy test.

## An absolute ceiling on initial widths

[First select the targets along one retained vertical](MandelbrotArea/VisitWidthTest.lean). They have disjoint open gaps, each tested by the same density. [Cut buffers for the whole finite pool in each lane](MandelbrotArea/VisitWidthBuffer.lean) and [sum the losses](MandelbrotArea/VisitWidthSum.lean). With $p=m+1$ and $C(h)$ the pool bound, this costs at most $64pC(h)$ in transverse length.

Let $V$ be the remaining length and $W$ the largest initial width. [Disjoint tests on the retained verticals and disjoint physical lane rectangles](MandelbrotArea/VisitWidthBound.lean) give
$$
   Vh^2\le 2pW\cdot 256(4h+5),
   \qquad p(301W/10000-E(h))\le V+64pC(h).
$$
[Take $h=500\cdot256$](MandelbrotArea/VisitWidthCoefficient.lean). Now $V\le pW/50$. [Cancel the period](MandelbrotArea/VisitWidthCancel.lean) to obtain
$$
    W \le (10000/101)(E(h)+64C(h)).
$$
The constants are intentionally left [symbolic](MandelbrotArea/VisitWidthBasic.lean).

[The estimate applies to every initial label for periods at least three](MandelbrotArea/VisitWidthMain.lean). [The width ceiling is chosen before any weak sizes or any finer strip tolerance](MandelbrotArea/VisitWidthUniform.lean). The required accuracy of the marked block is allowed to depend on them. This gives the width input of the physical room argument. It leaves the construction of the return disk with a uniform collar to be proved.

## Exactly one turn at a physical end

[A low band of the physical strip has open image under the lift](MandelbrotArea/ExactTurnOpen.lean). If this image meets its translate by $k$ ordinary periods then [the integer increment divides $k$](MandelbrotArea/ExactTurnCollision.lean), because equal physical values have exactly the source period fibers. In that case [the two open images coincide](MandelbrotArea/ExactTurnSlide.lean).

[These translates cover a sufficiently low ordinary band](MandelbrotArea/ExactTurnCover.lean) since the filled source strip is open around the island. [Connectedness puts the entire ordinary band in the original image](MandelbrotArea/ExactTurnConnect.lean). In particular it contains two points one ordinary period apart. [The positive integer increment must therefore equal one](MandelbrotArea/ExactTurnMain.lean). This compares the strip coordinates. The degree of the physical polynomial return is a separate matter.

## Height loss from the period ratio

[A strip lift with vanishing lower height cannot increase height](MandelbrotArea/HeightDeficitBarrier.lean). Apply the maximum principle to the lift minus the identity with periodic imaginary part. For the opposite difference, the height is nonnegative and [its mean is bounded below by the ratio of the period loss to the original period, times the height](MandelbrotArea/HeightDeficitMean.lean).

[Rescale a disk](MandelbrotArea/HeightDeficitDisk.lean) and [use the real-part inequality with a vanishing positive perturbation](MandelbrotArea/HeightDeficitRatio.lean). [Periodicity](MandelbrotArea/HeightDeficitPeriod.lean) and [a chain of at most $N$ steps](MandelbrotArea/HeightDeficitChain.lean) bound the mean by $4^N$ times the value anywhere on the horizontal line.

[For target period at most half the source period, the whole band up through height $h$ maps below or onto $(1-1/(2\cdot4^N))h$](MandelbrotArea/HeightDeficitMain.lean), provided $h\le1/2$ and $Nh\ge6$ times the source period. Intermediate images need only the first, nonincrease estimate.

## Separating the boundary levels

[Fix the constants](MandelbrotArea/RoomScaleExist.lean) once the width ceiling $B$ is known. Choose $0<s\le1/10$ with $sB\le1/10$, then $N$ with $Ns\ge12$. Write $\delta=1/(2\cdot4^N)$. Choose $L$ with $L\delta s/4\ge3$. For actual initial width $w$ take [the height $h=sw$ and comparison radius $r=\delta h/4$](MandelbrotArea/RoomScaleCut.lean). [The same clearance index $L$ works for the inner ball](MandelbrotArea/RoomScaleInside.lean) and for [the outer disk measured in its own diameter](MandelbrotArea/RoomScaleBall.lean).

At tolerance $\epsilon\le\delta/4$, [the matched image of any height within $r$ of $h$ is strictly above $(1-\delta)h$ and below $1/2$](MandelbrotArea/RoomScaleDrop.lean). [The closed source with doubled period reaches at most $(1-\delta)h$ in the same strip](MandelbrotArea/RoomScaleMain.lean), using exactly one turn and the last-stage width comparison. This only compares heights between the initial and final layouts.

## Euclidean clearance of the folded source

[Compare the two heights in the same ordinary strip](MandelbrotArea/FoldedRoomAvoid.lean). The lower fibers have equal height, so the closed folded source misses every test disk projected from the boundary of the initial strip. [Its connectedness puts it inside the outer disk](MandelbrotArea/FoldedRoomInclude.lean). [Apply the boundary comparison](MandelbrotArea/FoldedRoomGap.lean) at each of its points to get [a Euclidean margin proportional to the diameter of the final island](MandelbrotArea/FoldedRoomMain.lean).

[Intermediate images approaching a different island are separated from the base](MandelbrotArea/FoldedRoomIntermediate.lean) using the height bound without any fractional drop. [Applying the remaining iterates then separates the entire tower](MandelbrotArea/FoldedRoomTower.lean). These are geometric statements for a specified folded end. Constructing that end for the distinguished inverse of the actual iterate is a further step.

## Bounding the outer radius

A very large centered disk inside the initial pool would contain [a round annulus of height one and period one](MandelbrotArea/RoundBoundAnnulus.lean) outside the island. [Lift to the ordinary strip starting low](MandelbrotArea/RoundBoundLift.lean). Equal low fibers force the lift to stay below the height of the pool. [The height estimate in both orientations then forces zero increment](MandelbrotArea/RoundBoundIncrement.lean).

[Compose a logarithm of the strip projection with this lift](MandelbrotArea/RoundBoundCompose.lean). [The explicit round annulus changes its logarithm by a nonzero turn](MandelbrotArea/RoundBoundLog.lean), [a contradiction](MandelbrotArea/RoundBoundTest.lean). Together with the inner ball measured in the pool's own diameter and the original diameter comparison, [this bounds the outer radius by $2e^{2\pi}/\mathrm{clearance}(L)$ times the final island diameter](MandelbrotArea/RoundBoundMain.lean).

## The distinguished pullback cycle

[Identify the two central pieces](MandelbrotArea/ReturnIslandsBasic.lean) at depths $k$ and $k+1$. [For a noncentral label $i$ the pullback stage $p-i$ still has exactly the initial island at that label](MandelbrotArea/ReturnIslandsTurn.lean). [The last central piece maps onto the initial one](MandelbrotArea/ReturnIslandsForward.lean) and [their diameters differ by at most the required factor](MandelbrotArea/ReturnIslandsCenter.lean).

[The base pool avoids the critical values of the last $p-1$ steps](MandelbrotArea/ReturnIslandsBase.lean). [Pulling back the exterior avoids every obstacle at the corresponding stage](MandelbrotArea/ReturnIslandsRegion.lean). [Together these facts describe the return pair](MandelbrotArea/ReturnIslandsMain.lean), including the full quadratic preimage of the first noncentral island.

## The inverse chosen by the critical value

[Take the regular inverse $H$ of the last $p-1$ steps over the base pool $V$](MandelbrotArea/ChosenReturnExist.lean), selecting the value $x$ over $f^p(0)$ for $f(z)=z^2+x$. [Uniqueness on the connected physical central piece $K$](MandelbrotArea/ChosenReturnIdentify.lean) gives $H(f^p(z))=f(z)$ there. [The source $U=f^{-1}(H(V))$ contains $K$ and its intersection with the inverse of the initial central island is exactly $K$](MandelbrotArea/ChosenReturnFull.lean).

[Properness follows by pulling compact sets back through the translated square](MandelbrotArea/ChosenReturnProper.lean). [A square chart supplies the degree](MandelbrotArea/ChosenReturnChart.lean). [The result is a quadratic-like return once compact inclusion is established](MandelbrotArea/ChosenReturnMain.lean). The geometric estimates require a representation of this particular source by a full physical end.

## Why the inverse branches switch

[Select a lift of the full iterate over the ordinary disk at one low strip point](MandelbrotArea/ReturnStripSelect.lean). [Its quadratic image agrees with the regular inverse on the entire low band](MandelbrotArea/ReturnStripAgree.lean), [is periodic on the full strip](MandelbrotArea/ReturnStripPeriodic.lean) and [determines the lift up to a single sign](MandelbrotArea/ReturnStripSign.lean). [The lifted strip approaches the actual physical piece](MandelbrotArea/ReturnStripNear.lean).

[The sign must be negative](MandelbrotArea/ReturnStripMain.lean). If the lift had the original period, its filled low band would be open around the symmetric piece. Negatives of sufficiently low points would lie in the same band outside the piece. Equal projections would then differ by an integer period and would give the same lifted value. A point and its negative could coincide only at zero, which the lift omits.

## The physical domain and intermediate images

[The period doubles exactly](MandelbrotArea/DoubleReturnFibers.lean). Two lifted values agree precisely at an even number of the original periods. [The full quadratic preimage of the regular inverse disk](MandelbrotArea/DoubleReturnSource.lean) is the filled low strip, including its entire central island. Both signs occur by the one-turn switch.

[Push the end forward](MandelbrotArea/DoubleReturnIterate.lean) and [locate it in the region at the appropriate remaining depth](MandelbrotArea/DoubleReturnIntermediate.lean). [The image of the filled end](MandelbrotArea/DoubleReturnWindow.lean) uses exactly the island indexed by the elapsed time. [The separation estimate now applies to the actual intermediate domains](MandelbrotArea/DoubleReturnMain.lean), including their islands. It uses the comparison with the layout at that depth.

## Building the separated return

[At each intermediate time](MandelbrotArea/PhysicalReturnBasic.lean), choose the comparison layout at the remaining depth. Thin ends there give disjointness from the target. Pushing a putative overlap forward until the later image returns gives pairwise disjointness. Compact inclusion of the filled end gives an actual quadratic-like map via the chosen inverse.

[Choose the physical cut only from the ceiling](MandelbrotArea/PhysicalReturnMain.lean). For an initial width $w\le W$ use height $tw$ with $0<t\le1/10$ and $tW\le1/10$. Write $d_j=1/(2\cdot4^j)$, take $Nt\ge12$, then $L(d_N/4)t\ge3$. Compare layouts at tolerance $d_N/4$. The source contains the piece $K$ at depth $k+1$ and the ball about zero of radius $d_L\operatorname{diam}K$. The distance from the entire closed source to the outside of the target is at least that radius. The target lies inside the ball about zero of radius $(2e^{2\pi}/d_L)\operatorname{diam} K$.

## Primitive coverage and nullity

**Proved in Lean.** [Primitive coverage and nullity](MandelbrotArea/PrimitiveCoverageMain.lean) hold for the exact [nested primitive restrictions](MandelbrotArea/QuadraticLike.lean) of this project. The periods strictly increase and divide their successors. At each level the compact connected filled set contains zero and its translates up to the return are pairwise disjoint. The estimates require no lower bound on the gaps between the translates and no control of period ratios.

* [Uniform finite room](MandelbrotArea/PrimitiveCoverageBasic.lean) fixes the width ceiling before choosing the tolerance, then uses the separated return. Its two constants are universal and only the accuracy depends on the weak sizes. It works for every period at least three.
* [The passage through parameter windows](MandelbrotArea/PrimaryMotionGeometry.lean) applies this at the initial and frontier parameters. [Recovery](MandelbrotArea/PhysicalRoomAmple.lean) gives the [area inequality](MandelbrotArea/AreaDisks.lean). For some $K>0$ and all sufficiently large $n$, there are $n$ distinct attracting components $H$ with $\pi|c-a_H|^2\le Kn |H|$ for each one.
* [The nullity theorem for the coverage test](MandelbrotArea/CoverageFrontier.lean) now gives zero planar measure for the entire infinitely primitive locus.

By [the primitive or satellite alternative](MandelbrotArea/SimpleDichotomy.lean), a failure of coverage at an infinitely renormalizable parameter must have a tail of direct satellite contacts. Such a tail may have unbounded period ratios. General coverage for that case and a finite expression for the attracting sum remain open.

## Satellite contacts and quadratic growth

**Proved in Lean.** [Remaining satellites](MandelbrotArea/SatelliteOrderMain.lean) gives a universal $C>0$ such that every parameter with infinite returns that fails the center inequality has a satellite tail with $Q_{i+1}\le C Q_i^2$ for all sufficiently large $i$. Equivalently for the application, arbitrarily late jumps above that threshold in any satellite nest give the center inequality at the parameter. This covers unbounded $Q_{i+1}/Q_i^2$. An unbounded sequence of ratios $Q_{i+1}/Q_i$ alone need not meet this test.

1. [The fixed ray argument](MandelbrotArea/SatelliteOrderBasic.lean) uses a logarithm based on a single landing ray and local linearization. A fixed ray rules out a nontrivial cyclic family of compact arms with only the landing point in common. Apply it to the [central filled set of a level](MandelbrotArea/SatelliteOrderDivides.lean) of period $q$. If an iterate fixes a point in the set and a ray landing there, its time must be divisible by $q$. Otherwise the time to come back to the central tile yields the forbidden cycle.
2. At a [contact between positions](MandelbrotArea/SatelliteOrderArm.lean) $i<j<q$ there is a marked point of exact period $d$ in the central filled set, with $d$ dividing both $q$ and $j-i$. A landing angle of orbit length $h$ under the degree $2^d$ map satisfies $q\mid dh$. The [radial packing bound](MandelbrotArea/SatelliteOrderPower.lean) therefore gives $q\log|\lambda_d|\le 256\,\mathrm{rate}\,d^2$ for the multiplier there.
3. [Weak repulsion gives nearby centers](MandelbrotArea/SatelliteOrderGap.lean). If coverage fails, every such multiplier at sufficiently high levels has modulus at least a universal $R>1$. The [resulting separation estimate](MandelbrotArea/SatelliteOrderSeparation.lean) gives $q\le C\gcd(q,j-i)^2$ with $C=256\,\mathrm{rate}/\log R$. Apply it at $i=0$, $j=Q_k$ and $q=Q_{k+1}$.

The remaining case includes tails with bounded period ratios. This argument supplies no coverage conclusion for that whole class.
