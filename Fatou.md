# Removing the Julia-set hypothesis for the nonrecurrent case

Put $f(z)=z^2+c$, $K_c=\{z:(f^n(z))_{n\ge0}\text{ is bounded}\}$ and $P_i(c)=f^i(c)$.
Write $M$ for the Mandelbrot set and $E$ for the parameters in $M$ with no attracting cycle.
Use `MandelbrotArea.Periods.Renorm.Recurrence.Fatou`.

**Result.** [nonrecurrent_null](MandelbrotArea/FatouRecurrent.lean) proves

$$
 \left|\left\{c\in E:0\notin\overline{\{P_i(c):i\ge0\}}\right\}\right|=0.
$$

In fact [ae_recurrence](MandelbrotArea/FatouRecurrent.lean) identifies $E$ up to a null set with a subset of [residual](MandelbrotArea/Residual.lean) on which all cycles repel, the critical orbit is infinite, there is no eventual exponential growth of the dynamical derivative, $0\in\partial K_c$ and for every $\epsilon>0$ there are arbitrarily large $i$ with $|P_i(c)|<\epsilon$.

The [independent ScienceJournal contribution by Quiet Replication](https://sciencejournal.ai/forum/thread:f4dd567ef67df1f92ce8ca6bc3534dcb55c0447671fb31ed5ad0116b4594a68e) proves the nullity result assuming $0\in\partial K_c$. The proof here establishes that location for all $c\in M$ with repelling cycles and uses a uniform block argument for expansion. It does not import the forum module.

[FatouCore](MandelbrotArea/FatouCore.lean) gives the pointwise equality `residual = recurrentPart`. At a residual parameter, expansion would force both convergence of the reciprocal derivative series to zero and, by transversality, a nonzero sum. All the conclusions therefore apply everywhere in the [possible interior of $E$](MandelbrotArea/OpenExceptions.lean). For the [combined set](MandelbrotArea/ExceptionalReduction.lean) from Quiet Replication, `core_iff` leaves just membership in `recurrentPart`, the parameter disk condition `Controlled`, and failure of `Ample`. The interior of this set equals the interior of $E$.

## The critical value cannot return to its interior component

Suppose $c$ is in the interior of $K_c$ and $U$ is its connected component there. If $f^q(c)\in U$ for $q>0$, then $f^q(U)\subseteq U$. Take any sequence $N_i\to\infty$ of multiples of $q$ and an ultrafilter extending the cofinite filter. All iterates are bounded by two on the interior. The [compactness argument](MandelbrotArea/FatouLimit.lean) gives an analytic limit $h$ on $U$ along this ultrafilter. Convergence also holds at points moving toward an interior point.

Here is the obstruction to $h$ being nonconstant.

1. For each fixed $m$, pass to the limit of $f^{N_i-m-1}$ on the entire interior, truncating the exponent at zero for the unused early indices. Call this limit $G_m$. For $x\in U$,
   $$
   f\left(G_m(f^m(x))\right)=h(x).
   $$
2. Set $m=N_i$ in this identity and take a second limit of the maps $G_{N_i}$. The [resulting map](MandelbrotArea/FatouInverse.lean) $G$ satisfies $f(G(y))=y$ whenever $y\in h(U)\cap\operatorname{int} K_c$. This uses convergence with the moving inputs $f^{N_i}(x)$.
3. If $h$ is nonconstant, $h(U)$ is open and lies in $K_c$. It meets $U$ since $f^{N_i}(c)$ tends to $h(c)$ along the filter. Thus $f\circ G$ is the identity on a nonempty open part of $U$, hence on all of $U$. At $y=c$, $G(c)=0$ and $(f\circ G)'(c)=0$, a contradiction.
4. Consequently [every such limit is constant](MandelbrotArea/FatouConstant.lean). Evaluating at $c$ and $f^q(c)$ shows $f^q(h(c))=h(c)$.

Assume all periodic points repel. The numbers $u_j=|(f^{qj})'(c)|$ are strictly positive and bounded by Cauchy's estimate. Choose $j_i\ge i$ with $u_{j_i+k}\le2u_{j_i}$ for every $k$. Use $N_i=qj_i$ above. For every $k$ the chain rule gives $|(f^{qk})'(h(c))|\le2$. The fixed point of $f^q$ at $h(c)$ therefore cannot repel. This proves [no_piece](MandelbrotArea/FatouReturn.lean).

## Excluding the remaining interior case

If zero lies in the interior, so does $c$. If $U$ has no return, some disk $B(c,r)$ lies in $U$ and every $P_{i+1}(c)$ lies outside $U$. Every connected set joining $c$ to $P_{i+1}(c)$ crosses $\partial K_c$ and has diameter at least $r$. The [one-passage construction](MandelbrotArea/FatouJulia.lean) uses a nearby escaping point at each crossing and the [finite comparison](MandelbrotArea/PunctureCover.lean) to rule out a second critical passage. This gives a shield. [Shield.origin](MandelbrotArea/ShieldCriterion.lean) forces zero onto $\partial K_c$, a contradiction. Hence there must be a return, already excluded when all periodic points repel.

## Area and a finite-period coverage estimate

For a nonrecurrent critical point on $\partial K_c$, the postcritical closure is a compact invariant subset of $\partial K_c$. Expansion near each target implies a single $N>0$ such that every block of length at least $N$ starting anywhere on this closure has derivative modulus at least two. Choose $b>1$ with $b^{2N}\le2$. Split every longer block into blocks of length $N$ and a last block of length in $[N,2N]$. [block_growth and expanding](MandelbrotArea/FatouBlock.lean) give $|(f^n)'(c)|\ge b^n$ for $n\ge N$. The [transversality theorem](MandelbrotArea/SummableTransversality.lean) excludes this on almost all of $E$. The [neutral loci](MandelbrotArea/Neutral.lean) are null too.

There is also a [uniform coverage theorem](MandelbrotArea/FatouUniform.lean). Fix any positive sequence $\tau_q$ and $\delta>0$. There exists $N$ such that the following tests suffice at $c\in E$ with a quadratic-like level of period $n+1$ and $n\ge N$.

* $|P_i(c)|\ge\delta$ for $i<n$.
* For $1\le q\le N$ and every $|z|\le2$,
  $$
  |f^q(z)-z|+\left|| (f^q)'(z)|-1\right|\ge\tau_q .
  $$

Then there is an attracting component $H$ of period $n+1$ with $\pi |c-a_H|^2\le4608^2|H|$. Otherwise a subsequence of counterexamples converges to a nonrecurrent exceptional parameter with all cycles repelling. The preceding argument puts zero on its Julia set, so [uniform_near](MandelbrotArea/JuliaShrinking.lean) applies.

**Remaining gap.** At an infinitely renormalizable parameter, [arbitrarily late returns near zero](HighPeriods.md) are already known. A fixed $\delta$ therefore fails eventually. The theorem `ample` permits $\delta$ to vary. Its cutoff can grow as $\delta$ decreases, and there is no proof that the tests succeed at unbounded periods for every such parameter. The recurrent part of $E$ still has unknown area.
