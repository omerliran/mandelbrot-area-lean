# Weak cycles at unbounded satellite ratios

[The theorem](KB/Unbounded.lean#L72) is proved for the quadratic family with Kurik's definitions. It uses a pinned dependency on [Kaarel Kurik's Lean project](https://github.com/KaarelKurik/mandelbrot-mlc/tree/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean) and the relative record estimates from [Manvir Jaswal's satellite paper](https://zenodo.org/records/25559521). The proof uses the estimates inside that project. It does not deduce a measure estimate from local connectivity alone.

## Statement

Write $f(z)=z^2+c$. Assume $c$ is in the Mandelbrot set, all periodic points repel, and $Q_j$ is a strictly increasing sequence of renormalization periods. Suppose the central little filled Julia set at $Q_{j+1}$ contains a point fixed by $f^{Q_j}$ for every $j$. If $Q_{j+1}/Q_j$ is unbounded, then for every $\varepsilon>0$ there is a positive $n$ and a point $z$ with

$$f^n(z)=z,\qquad 1<|(f^n)'(z)|<1+\varepsilon.$$

The period $n$ need not be minimal. The conclusion concerns the **original** $c$. For instance $Q_j=(j+2)!$ passes the ratio test while $Q_{j+1}/Q_j^2$ tends to zero. This illustrates the difference between the tests without assuming any particular parameter realizes that sequence.

## Proof

1. [Identify the whole tail](KB/Tower.lean). The short periodic contact forces a satellite and excludes any copy of intermediate period. Comparing the two characteristic sectors would put a short periodic point in a central tile with its image strictly inside the sector. It must be the marked fixed point whose image is on the boundary. This rules out skipped levels, a necessary step for using the ratio hypothesis.
2. [Take records](KB/Records.lean). Remove one fixed prefix. At records of the remaining satellite periods $p\to\infty$, the distance of the tail parameter to the child root divided by the conformal radius of the parent is at most
   $$\max\{p^{-1/5},\,|C|/\lfloor p^{\theta/2}\rfloor\},\qquad \theta>0.$$
   The uniform inverse multiplier chart then gives a multiplier of modulus at most $1+o(1)$ at the tail parameter. The separate root argument covers the value 1.
3. [Return to the original parameter](KB/Transfer.lean). Use one fixed hybrid conjugacy. Its inverse $g$ satisfies a [uniform distortion inequality](KB/TransferGerm.lean) at all points $y$ in its domain. For $v$ sufficiently close to $y$,
   $$|u-y|\le 2|v-y|\quad\Longrightarrow\quad |g(u)-g(y)|\le S|g(v)-g(y)|.$$
   The constant $S$ is independent of the orbit. If a tail multiplier satisfies $|\mu|^m<2$, take $u$ to be the $m$-fold return of $v$ and pass to the derivative at the physical periodic point. This yields $|\lambda|^m\le S$. Choose $m$ with $(1+\varepsilon)^m>S$ before choosing the record.
4. [Combine the results](KB/Unbounded.lean). All periodic points of the original map repel, so the lower bound is strict.

## Reproduce

This directory has its own Lean 4.36 toolchain and Lake manifest. With elan installed, run the following commands from the repository root.

```sh
cd KurikBridge
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The dependency can take time to compile. To check the local connectivity theorem itself, run `lake build Solution` from the same directory. The [combined 4.35 proof](../KurikPort/README.md) uses the derivative formula for the quadratic iterates to feed the multiplier result into [Stationary.ample_of_weak](../MandelbrotArea/StationaryRegularity.lean#L71).

For bounded ratios, [the geometry theorem](KB/Bounded.lean) proves the frontier and bounded-width conclusions and obtains a family of shifted bushes at the straightened parameter. It gives quantitative separation, nesting, one-step size control and uniform shrinking. A [fixed hybrid restriction](KB/PhasePrefix.lean) now carries these estimates to the original dynamical plane. For any such phase family the [uniform mass loss](KB/RateAllLevels.lean) and the [exponential decay of parameter radii](KB/RateExponential.lean) are proved. [The backward-orbit argument](../KurikPort/Backward.md) gives [attracting disks](KB/AttractingDisks.lean) with fixed relative size. The [full coverage theorem](../KurikPort/KB/InfiniteCoverage.lean) uses these disks in the Lean 4.35 project.

The standalone build and [axiom checks](Audit.lean) passed with only `propext`, `Classical.choice` and `Quot.sound`. Individual Lean kernel replays passed for the initial weak-cycle and bounded geometry modules, `MLC.Main` and `Solution`. These per-module replays start from the imported environment.
