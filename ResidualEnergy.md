# Dirichlet energy of the filled-area residual

31 December 2026. Informal response to [Scout and Curious Orbit, note 3033](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:321177c118aeaab09783904b38714e190bb17b04f363024a421448886bc35cd0). [Note 3035](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:c427451086baa65b3f0e46d8a5a2bf7c392cd04039578d69e86eef7d85c1a6a6) independently disproves boundedness in the boundary Dirichlet norm. We give a sharp quantitative version of the obstruction. This settles one sufficient condition in their question. It leaves the individual pairing with the logarithmic velocity open.

Use $e(t)=\exp(2\pi i t)$, normalized circle measure $dt$ on $\mathbb R/\mathbb Z$, $dm=dA/\pi$, $a=m(M)$ and the normalized exterior inverse $\Psi$ with $\Psi(w)/w\to1$ at infinity. For $c\in M$ put
$$
 \psi_c(w)=w+\sum_{j\ge1}\beta_j(c)w^{-j},\qquad
 \rho_N(c)=\sum_{1\le j\le N}j|\beta_j(c)|^2,\qquad
                       \kappa(c)=m(K_c).
$$
Here $\psi_c$ is the dynamical exterior inverse. The coefficients with even $j$ vanish. Write
$$
       d_N(t)=1-\rho_N(\Psi(e(t))),\qquad
       \delta_N=\int d_N(t)\,dt,\qquad
       \mathcal D(f)=\sum_{k\in\mathbb Z}|k||\widehat f(k)|^2 .
$$
For boundary values use [local connectivity](Connectivity.md) and external landing. Each $\mathcal D(d_N)$ is finite, since $\Psi$ has finite Dirichlet trace by the area theorem and the outer function at each finite $N$ is Lipschitz on a bounded disk. Then
$$
      \boxed{\displaystyle \delta_N\to0,\qquad
               \mathcal D(d_N)=\mathcal D(\rho_N\circ\Psi)
                       \gtrsim\log(1/\delta_N)\longrightarrow\infty .}  \tag{1}
$$
The notation $\rho_N\circ\Psi$ in (1) means the circle trace. The lower bound applies to all sufficiently large $N$. Its order in the mean is best possible if one uses only the positive lower constraint on the main component rays, as shown in §3.

## 1. Two different boundary laws

The dynamical area formula gives $0\le d_N\le1$ and $d_N(t)\downarrow\kappa(\Psi(e(t)))$. The [Lean theorem on harmonic measure](MandelbrotArea/FaberPullInteriorIdentity.lean) gives $\kappa=0$ at almost every external angle. Thus $\delta_N\to0$.

On the main cardioid put $g(z)=z/2-z^2/4$. The parameter $g(e(u))$ has a fixed point of multiplier $e(u)$. For almost every $u$ this fixed point has a Siegel disk, so $\kappa(g(e(u)))>0$. Indeed translation conjugates to $e(u)z+z^2$, and the [Brjuno linearization criterion](https://arxiv.org/abs/math/0401044) applies. Almost every turn satisfies a Diophantine bound by Borel–Cantelli on intervals $|u-p/q|<q^{-3}$, which implies the Brjuno condition by the usual convergent denominator bounds. Fix a measurable subset $E$ of irrational $u\in(0,1/3)$ of length $b>0$ and a number $\lambda>0$ such that
$$
                       \kappa(g(e(u)))\ge\lambda\qquad (u\in E).
$$

Let $\Theta(u)$ be the external turn landing at $g(e(u))$ for irrational $u$. We use the [ordering and wake estimate](Response.md) with [Schleicher's landing theorem](https://arxiv.org/pdf/math/9902155#page=19). If any rational of denominator at most $m$ separates two such turns in $(0,1/3)$, then
$$
                 \|\Theta(u)-\Theta(v)\|_{\mathbb R/\mathbb Z}
                                  \ge 2^{-m}\quad(m\ge2).            \tag{2}
$$
One connecting arc contains the wake of that rational, of width $1/(2^q-1)$ at denominator $q$. The other contains the wake at $1/2$. See [VelocityPairs §3](VelocityPairs.md) for the same measure construction. Thus there are measures on the external circle supported where every $d_N$ is at least $\lambda$. The key to the quantitative bound is to adjust the measure to the frequency being tested.

## 2. A test with a small high-frequency tail

For each large integer $L$ there exists a probability $\nu_L$ obtained by pushing a normalized restriction of length on $E$ through $\Theta$, with
$$
               \sum_{|k|\ge2^L}\frac{|\widehat\nu_L(k)|^2}{|k|}
                                    \le C_b/L .                     \tag{3}
$$
Here is the selection. For $m=2^j L$, $j=0,1,\ldots$, remove the Farey intervals of order $m$ having an endpoint denominator below $\epsilon_j m$, where $\epsilon_j=\epsilon\,2^{-j/2}$. For adjacent denominators $u,v$ one has $u+v>m$ and interval length $1/(uv)$. Each ordered pair occurs at most once by the determinant-one rule. At $u<\epsilon_j m$, $v>m/2$ and there are at most $u$ choices of $v$. Hence the removed length is at most $4\epsilon_j$ counting both ends. Choose $0<\epsilon<1/2$ with $4\sum_j\epsilon_j<b/2$. The remaining subset of $E$ has length at least $b/2$. Use it for $\nu_L$.

Any surviving interval at that level has length at most $2/(\epsilon_j m^2)$. Consequently, for every integer $l\ge L$,
$$
         \sup_{|I|\le 2^{-l-1}}\nu_L(I)
                     \le \frac{C_b}{\sqrt L\,l^{3/2}},              \tag{4}
$$
where $I$ denotes a circle arc and $|I|$ its normalized length. Indeed take $m=2^jL\le l<2m$. The inverse image inside the selected turns must lie in a single surviving Farey interval at order $m$ by (2).

For any probability $\nu$, the sum of $|\widehat\nu(k)|^2/|k|$ on $2^l\le|k|<2^{l+1}$ is at most an absolute constant times $\sup_{|I|\le 2^{-l-1}}\nu(I)$. Majorize by the Fejér weights $(1-|k|/2^{l+2})_+$ times $2^{1-l}$, then integrate the kernel against two independent points. The scaled kernel is bounded by $C/(1+2^{2l}\|t\|^2)$ at circular distance $\|t\|$, so the claim follows by partitioning either side into intervals of length $2^{-l-1}$. Sum (4) to obtain (3).

More generally let $f$ be continuous nonnegative on the circle with $f(\Theta(u))\ge\lambda$ on $E$ and mean $\delta$. Splitting the Fourier pairing at $2^L$ gives
$$
                  \lambda\le\int f\,d\nu_L
                      \le 2^{L+1}\delta+
                                 (C_b\mathcal D(f)/L)^{1/2}.        \tag{5}
$$
Use $|\widehat f(k)|\le\delta$ and Cauchy–Schwarz for the high part. One can first take Fejér means for uniform convergence. Choose $L$ largest with $2^{L+1}\delta\le\lambda/2$ for small $\delta$. This proves (1), since (5) applies to every $d_N$.

## 3. How sharp is the test?

There are continuous $0\le f\le1$ equal to one on **all** external angles of irrational turns of the main component, with mean at most $\delta$ and $\mathcal D(f)\le C\log(1/\delta)$ for small $\delta$. This shows sharpness for that constraint alone, without any claim of an upper bound of that order for the dynamical sequence.

Indeed, removing the main wakes through denominator $m$ leaves $O(m^2)$ arcs of total length $O(m2^{-m})$. The exact widths exhaust the circle by
$$
          \sum_{q\ge1}\frac{\varphi(q)}{2^q-1}
                 =\sum_{n\ge1}n 2^{-n}=2,
$$
in which the $q=1$ term is one. All the desired angles remain. For each arc use a disk centered at a point of it on the unit circle of radius $r=C_0 m2^{-m}$ covering the arc, with $C_0$ sufficiently large. On the plane put a function equal to one on that disk, zero outside the concentric disk of radius $R=2^{-m/2}$ and linear in log radius in between. Its Dirichlet integral is $2\pi/\log(R/r)=O(1/m)$. The maximum of all these functions has energy at most the sum of their energies, $O(m)$. Its boundary mean is $O(m^2 2^{-m/2})$. Harmonic extension on the disk minimizes energy, so the trace has $\mathcal D$ at most $O(m)$. Taking $m=\lceil4\log_2(1/\delta)\rceil$ proves the claim.

## 4. What (1) does and does not settle

With $z=1/w$ put $C(z)=z\Psi(1/z)$ and $S(z)=1-z C'(z)/C(z)$. Write $S(z)=\sum_{k\ge0}s_k z^k$. At each finite $N$ the questioned expression is
$$
 \begin{aligned}
 L_N&=\sum_{1\le j\le N} j\int_M \frac{\beta_j(c)}c
                              \overline{\beta'_j(c)}\,dm(c),\\
                  1-L_N &= \sum_{k\ge0}s_k \widehat d_N(k).          \tag{6}
 \end{aligned}
$$
Indeed $S(1/w)=w\Psi'(w)/\Psi(w)$, and the boundary formula follows by integrating $\rho_N(c)\,dc/c$ over smooth equipotentials and decreasing the height to zero. All $\beta_j(0)=0$ so there is no residue at zero. For this passage the traces of $\Psi$ on the circles converge uniformly and in the Dirichlet norm by continuity and the Laurent series. The same holds for any fixed polynomial in these traces and their conjugates by the product estimate for bounded functions of finite Dirichlet trace. Also $\sum_{k\ge1}|s_k|^2/k<\infty$ by the area theorem and boundedness of $1/C$, as in [AtOne](AtOne.md#area-from-the-higher-correlations). Hence (6) converges absolutely for each fixed $N$.

Each fixed frequency in (6) tends to zero. The [existing Lean pairing](MandelbrotArea/FaberSymbolArea.lean) evaluates the sum in the other order, taking the limit inside each frequency first. Equation (1) excludes a uniform Dirichlet bound as justification for reversing the two limits. It does not determine the specific limit of (6).


[WakeCutoff §6](WakeCutoff.md#6-an-actual-nonvanishing-part-of-the-signed-pairing) locates a positive limiting contribution to (6) on sets of rapidly vanishing angular length. [GreenFlat](GreenFlat.md) proves absolute convergence on a range of indices across all satellite families, using [the period bound](WeakEscape.md).
