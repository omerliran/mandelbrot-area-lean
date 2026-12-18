# Large return periods and the critical orbit

For $f(z)=z^2+c$, take the full condition
[`InfiniteReturns c`](MandelbrotArea/QuadraticLike.lean). There are
arbitrarily large $q$ for which a degree-two quadratic-like restriction
of $f^q$ keeps $0$ in its filled set $K_q$. Put $K_{q,i}=f^i(K_q)$
and $T_q=\bigcup_{0\le i<q} K_{q,i}$. In the statements about a single
restriction, $q>1$. The proofs here concern **complex** parameters.

## Uniform exclusion of short periods

[`high_periods`](MandelbrotArea/HighPeriods.lean) gives the following
conclusion at every infinitely renormalizable parameter $c$. Given
$m$, there is a neighborhood $W$ of $c$ and an $N$ such that for every
$a\in W$, every restriction at $a$ of period $q\ge N$, and every
$x\in T_q(a)$, one has $f_a^i(x)\ne x$ for $0<i\le m$. The parameters
$a$ need only have that one restriction.

Here are the main steps. For comparison see
[McMullen, *Complex Dynamics and Renormalization*, Chapters 7 and 8](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=113).
The formal proofs use paths in the escaping set and local analytic
inverses. No theorem on landing of periodic external rays is assumed.

* [`level` and `infinite_iff`](MandelbrotArea/AutomaticLevels.lean)
  show that the intersection condition in `Level` follows from the
  quadratic-like hypothesis. A central set meets any of its nontrivial
  translates in at most one point. This uses
  [connected intersections](MandelbrotArea/SolidIntersections.lean)
  and [isolation](MandelbrotArea/IsolatedInvariant.lean).
  [TileContacts.lean](MandelbrotArea/TileContacts.lean) extends this to
  each pair of distinct indices. Every contact is fixed by $f^q$.
* The [chain estimate](MandelbrotArea/UniformRate.lean) gives an absolute
  $L$ valid throughout $M$. Follow a finite set of escaping points
  to $5$ by chains in the complement of the filled Julia set. For a
  $k$-fold preimage, the cost is at most $B+kL$, with the fixed initial
  cost $B$ allowed to depend on the chosen points and parameter.
  The estimate uses lifting and compactness of
  $\{(c,z):c\in M,\ z^2+c=5\}$.
* Suppose $f^m(p)=p$ and $|(f^m)'(p)|>2$. Take an
  [inverse branch](MandelbrotArea/RepellingChart.lean) fixing $p$
  with contraction factor $1/2$. When $p$ is a contact, the pieces
  through $p$ are individually invariant under $f^q$. The
  [arm estimate](MandelbrotArea/ArmBound.lean) bounds their number
  even if the contracting branch permutes them. Take $N=q(B+1)$
  and pull the separating points back by $2N$ inverse steps. The
  resulting chains cross $N$ annuli and cost at most $B+2NmL$
  apiece. The [crossing count](MandelbrotArea/CrossingBudget.lean)
  and packing of disjoint disks give the bound
  $2(8(2(1+2mL)))^2$, independent of $q$ and of the initial geometry.
  [`rotation_bound`](MandelbrotArea/BoundedRotation.lean) gives
  $q\le m\cdot 2(8(2(1+2mL)))^2$ by considering the labels spaced
  $m$ apart.
* Raising a multiplier of modulus greater than $1+\epsilon$ to a fixed
  power now proves `small_multiplier`. For every fixed $i>0$,
  sufficiently large $q$ forces $|(f^i)'(p)|\le1+\epsilon$ for every
  $f^i$-fixed point of $T_q$, uniformly in the parameter.
  At the infinitely renormalizable parameter all periodic points
  repel. Compactness excludes these small multipliers locally.

## A cofinal nested sequence

If $q<n$ are periods and $q\nmid n$, then $K_n$ contains an
$f^q$-fixed point. [PeriodCrossing.lean](MandelbrotArea/PeriodCrossing.lean)
uses the four orbit times $0,n,q,n+q$ to force an intersection, and
[ContactPaths.lean](MandelbrotArea/ContactPaths.lean) identifies the
period by joining translates up to the first wrap around the labels.
Hence every fixed finite list of periods divides every sufficiently
large period. The bound is again local in parameter space.
[`cofinal_chain`](MandelbrotArea/ReturnDivisibility.lean) selects
strictly increasing periods $q_j$ with $q_j\mid q_{j+1}$,
each period eventually dividing all $q_j$. Their central sets and their
towers are nested. Pairwise comparability of *all* periods is unnecessary.

The [postcritical partition](MandelbrotArea/PostcriticalPartition.lean)
splits the critical orbit closure into $q$ nonempty disjoint compact sets
by the labels $i$. The map advances the labels cyclically. In fact the
closure lies in every $T_q$ and contains no periodic point. An orbit
with bounded derivatives can accumulate only on the Julia set by
[`limit_boundary`](MandelbrotArea/OrbitLimits.lean). An interior disk
meeting a tile lies in it, so two visits to the disk would force a
fixed positive time difference divisible by arbitrarily large periods.

## Recurrence and inverse derivatives

[`often`](MandelbrotArea/CriticalRecurrence.lean) proves that
$P_i=f^i(c)$ returns arbitrarily close to zero at unbounded times.
The critical point lies on the Julia set. To see how the argument
works, suppose first there is a positive lower bound on $|P_i|$.

1. Every connected set joining $c$ to $P_{i+1}$ meets the Julia set
   by [`bridge`](MandelbrotArea/OrbitLimits.lean). Choose escaping
   points close to the Julia set, with all their forward orbits
   missing a suitable neighborhood of the filled Julia set.
2. A [disk pullback](MandelbrotArea/FoldCharts.lean) with at most
   one critical passage admits an injective coordinate in which
   the map is affine or given by a disk automorphism applied to $z^2$
   followed by an affine map. [TwoDisks.lean](MandelbrotArea/TwoDisks.lean)
   uses pseudohyperbolic distance to compare distances to omitted
   points inside small target disks. A [finite cover](MandelbrotArea/PunctureCover.lean)
   propagates the comparison. A second critical passage would
   contradict the separation of $c$ and $P_{i+1}$, since the joining
   set comes near an omitted point.
3. Pullbacks shrink, using an escaping test point and growth of
   derivatives. [InteriorExpansion.lean](MandelbrotArea/InteriorExpansion.lean)
   rules out interior by applying expansion to a limit of orbit points
   with bounded future derivatives. [JuliaInjectivity.lean](MandelbrotArea/JuliaInjectivity.lean)
   now forces the small filled sets to shrink, since $f^{q-1}$ is
   injective on $K_{q,1}$. This contradicts the positive lower bound.

For background on the pullback method see
[Shishikura and Tan Lei, Section 2](https://math.univ-angers.fr/~tanlei/papers/mane.pdf).

There is a quantitative conclusion which survives recurrence. Set
$D_i=(f^i)'(c)$, using the dynamical derivative. Call $i$ eligible when
$f^i$ has a univalent inverse branch over some open disk centered at
$0$ whose image contains $c$. There is an absolute $C>0$ such that
for arbitrarily small $\rho>0$ there is a finite set $I$ of eligible
times with
$$
 \rho/2<|P_i|\le\rho\quad(i\in I),\qquad
 \sum_{i\in I}\frac{1}{|D_{i+1}|}>C.
$$
This is [`annular_mass`](MandelbrotArea/AnnularMass.lean). In particular
[`local_divergence` and `divergence`](MandelbrotArea/ComplexDivergence.lean)
give, for every $\epsilon>0$,
$$
 \sum_{\substack{i\ \mathrm{eligible}\\|P_i|\le\epsilon}} |D_{i+1}|^{-1}
 =\infty,\qquad
 \sum_{i\ge0}\frac{1}{1+|P_i'(c)|}=\infty.
$$
The derivative in the second sum is in parameter space. That implication
uses [DerivativeSeries.lean](MandelbrotArea/DerivativeSeries.lean).

### Proof of the annular estimate

For comparison with backward contraction methods see
[Rivera-Letelier, Appendix A](https://arxiv.org/pdf/math/0602390#page=34).
The following proof uses the eligibility condition above.

* Assume all finite sums of $|D_i|^{-1}$ over eligible $|P_i|\le r$
  are at most $r/(2L)$ for sufficiently small $r$, where $L$ is a
  large absolute constant. For small $R$ start with $F_0=128R$.
  [Subtract](MandelbrotArea/InverseSchedule.lean) $L/|D_i|$ at the
  indicated times with $r=128R$. All $F_i$ stay above $64R$.
* For a univalent inverse $g$ normalized by $f^i(g(z))=F_i z$
  on the unit disk and containing $c$ in its image, the
  [distortion bound](MandelbrotArea/InverseLoss.lean) gives
  $$(F_i-|P_i|)|g(z)-c|\le 3F_i^2/|D_i|,\qquad |z|\le1/64.$$
  If the smaller branch over the disk of radius $F_{i+1}$ still
  contains $c$, the displayed inequality places the inner image
  within $\tau R^2$ of $c$ for a small absolute $\tau$.
* [FirstEncounter.lean](MandelbrotArea/FirstEncounter.lean) thus
  splits a connected pullback of $B(0,R)$ into a univalent part
  and, if necessary, an earlier pullback of $B(0,R/2)$.
  [ReturnComparison.lean](MandelbrotArea/ReturnComparison.lean)
  shows that a pullback containing $c$ lies within $\tau R^2$ of $c$.
  [CriticalShrinking.lean](MandelbrotArea/CriticalShrinking.lean)
  proves shrinking of the pullbacks.
* To extend to the full Julia set, [LocalComparison.lean](MandelbrotArea/LocalComparison.lean)
  compares $|x-c|+\tau R^2$ across small pieces and
  [BoundaryPullbacks.lean](MandelbrotArea/BoundaryPullbacks.lean)
  uses a nearby escaping point. This forces empty interior and
  shrinking everywhere. Hence $K_q\subset B(0,R)$ for some large
  $q$. Apply the estimate to $K_{q,1}$, which contains $c$ and
  maps into $K_q$. Since $f(x)-c=x^2$ it follows that
  $K_q\subset B(0,R/2)$. Iterating with the same $q$ gives
  $f^q(0)=0$, impossible.
* [`inverse_mass`](MandelbrotArea/InverseMass.lean) therefore gives a
  sum greater than $r/(2L)$ at arbitrarily small scales. Extracting
  a dyadic annulus and using $D_{i+1}=2P_iD_i$ proves the estimate.

These conclusions are necessary conditions on every infinitely
renormalizable parameter. The annular estimate alone allows arbitrarily
many small summands. The [coverage test](Towers.md) needs control of
areas and distances in parameter space.
