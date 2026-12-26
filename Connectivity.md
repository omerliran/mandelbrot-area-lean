# Local connectivity and the Mandelbrot area problem

26 December 2026 UTC. The local connectivity theorem has a Lean proof. The other claims of the preprint require separate arguments.

## What was checked

I built [Kurik's proof](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/Solution.lean) under Lean 4.36. Both the topological and metric statements depend only on `propext`, `Classical.choice` and `Quot.sound`. The set in the theorem is precisely the set of parameters with bounded orbit of 0 for $z\mapsto z^2+c$. The [authors' account](https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/README.md) explains where their proof differs from Jaswal's argument and what it omits.

For the area problem we can reuse a quantitative theorem inside this proof. The [new unbounded-ratio argument](KurikBridge/README.md) extracts weak cycles at the original parameter from records of the satellite ratios. This bypasses the need to transport attracting disks by a parameter map. The [combined Lean 4.35 proof](KurikPort/KB/Coverage.lean#L109) translates the contact hypotheses, applies that argument and uses [the cycle-to-coverage implication](MandelbrotArea/StationaryRegularity.lean#L71). The [residual case](KurikPort/KB/Residual.lean#L30) has bounded ratios and lies on the frontier. The [full coverage proof](KurikPort/README.md) handles this case too. The [joint proof](swarm/exceptional/README.md) combines this estimate with separate arguments for finite returns and for nonrenormalizable parameters.

## Which claim matters

[Dirac's short](https://www.youtube.com/watch?v=mrTZn4qeFyI&t=62s) discusses shrinking nests of small copies. [Manvir Jaswal, version 4, page 2](https://zenodo.org/records/25542974/files/jaswal-mandelbrot-locally-connected.pdf#page=2) separates three assertions.

* Theorem 1.1 claims local connectivity at every parameter in the Mandelbrot set $M$. Together with Douady and Hubbard's implication, this identifies the interior with the attracting locus.
* Theorem 1.2 claims $|\partial M|=0$. Its proof needs separate geometric information. Local connectivity of a planar continuum by itself gives no such measure bound.
* The second sentence of Theorem 1.2 gives the geometric information we can use directly. For each infinitely renormalizable $c$ there is $\kappa(c)>0$ and a sequence $R_j>0$ tending to zero such that
  $$B(y_j,\kappa(c)R_j)\subset H_j\cap B(c,R_j)$$
  for some attracting component $H_j$. No uniformity in $c$ is needed here.

[Elliot Glazer's audit](https://github.com/elliotglazer/mlc-audit#files-examined) examined the main paper at v3 and specified versions of the related papers. It reports no unresolved gap it found after incorporating supplements. That is a qualified assessment of the revised arguments. Its [list of issues and repairs](https://github.com/elliotglazer/mlc-audit/blob/main/FINDINGS.md) distinguishes these from the original proofs. Version 4 adds material including Corollary 5.7 about Hausdorff dimension for bounded type. The [Hexagon edition](https://hexagonmath.org/2612.06189v1) gives the same main theorem statements.

One repair can be checked directly. Glazer points out that local continuation of a periodic point and simple connectivity alone cannot ensure that a lift continues to the end of a parameter path. The [revised companion paper, page 51](https://zenodo.org/records/25559519/files/jaswal-nearly-neutral-cycles.pdf#page=51) uses a finite covering. Indeed $f_c^p(z)-z$ is monic of fixed degree. Its roots stay bounded over compact parameter sets, and none is multiple inside an attracting component since no multiplier of an orbit of period dividing $p$ is a root of unity. The simple local roots exhaust the degree over each small neighborhood. This gives a finite covering, trivial over the simply connected component. For each divisor of $p$, the sheets solving its period equation are open by local uniqueness and closed by continuity. Exact period persists. The nonattracting sheets therefore have multipliers with positive harmonic log modulus, as required for the Harnack estimate.

## Shortest implication for the project

1. [InfiniteReturns](MandelbrotArea/InfiniteReturns.lean) supplies unbounded periods $p=n+1$ with a proper degree-two restriction of $f_c^p$, relatively compact source and nonescaping critical point. It implies $c\in M$ and excludes attraction. Jaswal counts small copies in parameter space. The one direction needed here is that the former hypothesis implies infinitely many copies containing $c$.
2. On paper, use [McMullen, Theorem 8.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=132) to obtain infinitely many simple periods. [Dudko and Lyubich, §§2.2.3–4](https://arxiv.org/pdf/2309.02107#page=10) give a little copy with that period for each such renormalization. Distinct periods force distinct copies. This is the direction used in Jaswal §3.1. The Lean development already gives [unbounded grouped periods](MandelbrotArea/SimpleChain.lean) and [connectedness after deleting contacts](MandelbrotArea/SimpleArms.lean). Using those directly requires identifying a repelling noncut contact as the $\beta$ fixed point of the straightened restriction. The parameter-copy correspondence still needs a formal proof. Matching complete lists of periods is unnecessary if the full disk assertion is available. Inferring unbounded successive ratios from a sparse subsequence would be invalid.
3. From the disk assertion choose $0<R_j<\varepsilon$ for each $\varepsilon>0$. This is exactly the final premise of [Stationary.ample_of_disks](MandelbrotArea/StationaryRegularity.lean#L78-L83). This step and the measure estimate [ample_null](MandelbrotArea/AreaDisks.lean#L60) already hold in Lean. To see the center estimate, write $A_H=\sqrt{|H|/\pi}$. The disk gives $\kappa R_j\le A_{H_j}$. The proved center bound gives $|y_j-a_{H_j}|\le D A_{H_j}$. Thus
   $$\pi |c-a_{H_j}|^2\le(\kappa^{-1}+D)^2 |H_j|.$$
   No fixed component can supply infinitely many indices. A limit in its closure would give a nonrepelling periodic orbit at $c$ by continuity at the fixed period. Hence there are arbitrarily many distinct witnesses. This gives the requested inequality even without its factor $n$.
4. For measure alone one can also bypass the centers. Each of these radii leaves at most the fraction $1-\kappa^2$ of the disk for parameters without an attracting cycle. No infinite-return parameter is then a density point of the infinite-return locus. Apply Lebesgue density. This uses neither the finite-renormalization case of the boundary theorem nor the full local connectivity conjecture.

## A reduction of the bounded-type argument

Only one accumulating sequence of unstable disks is needed. Assume the unstable-disk inputs (U1)–(U4), the local quasiconformal extension of straightening on the original disk, and Lemma 5.6 of [§5.4](https://zenodo.org/records/25542974/files/jaswal-mandelbrot-locally-connected.pdf#page=16). Fix the itinerary $\omega$ for $c$. Extract a subsequence $S^{n_j}\omega\to\omega_*$. Apply Lemma 5.6 once near $\omega_*$. It supplies a fixed disk $B(\alpha,t)$ compactly inside $B(0,1/2)$ and away from zero, representing attracting germs in the charts $\gamma_{S^{n_j}\omega}$ for all sufficiently large $j$.

The univalent maps
$$\Phi_j=G_{\omega,n_j}\circ\pi_{S^{n_j}\omega}\circ\gamma_{S^{n_j}\omega}$$
fix zero and converge uniformly to zero by (U3). Their images of the fixed disk correspond to attracting germs by (5.3). For large $j$, the same local quasiconformal map $F_\omega$ works on every image. Write $K$ for its dilatation and $d_j=|F_\omega(\Phi_j(\alpha))-c|$. Injectivity gives $d_j>0$, and continuity gives $d_j\to0$. Lemma 5.1 applied to $F_\omega\circ\Phi_j$ with $A=|\alpha|/t$ gives an attracting disk of radius $d_j/L_K(A)$ inside $B(c,2d_j)$. Take $\kappa=1/(2L_K(A))$.

This avoids all consecutive-scale derivative estimates and the bound on dimension. It still uses existence and contraction of unstable disks, an attracting patch and the indicated straightening result. The [fixed-target null-set theorem](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work) does not give these results.

## Unbounded ratios and the remaining sum

At large record denominators in a pure satellite nest, the two alternatives in Theorem 3.4 both give distance from $c$ to the child root at most the parent's conformal radius $s_H$. The root is in $\overline H$, so $|c-a_H|\le (C_{\rm sat}+1)s_H$. This already supplies the center estimate. After a last primitive level the argument of Proposition 5.3(b) uses a fixed local quasiconformal map to transfer disks. The unbounded branch now has a different argument using formalized record estimates and a fixed dynamical conjugacy in [KurikBridge](KurikBridge/README.md). Our [quadratic jump criterion](MandelbrotArea/SatelliteOrderMain.lean) does not cover arbitrary unbounded ratios. For instance, successive ratios $j+2$ are unbounded while their products grow much faster than those ratios.

By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), $M$ agrees up to a null set with the disjoint union of its attracting components. The union is countable since each open component contains a rational point of the plane. Consequently $|M|=\sum_H |H|$. Neither the porosity proof nor this identity evaluates the sum in the finite grammar of the area problem.
