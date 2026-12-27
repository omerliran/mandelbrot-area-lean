# Multiplier residues at one, and a periodic measure

Informal argument, 27 December. Write $A$ for ordinary attracting area, hence $|M|$ by exceptional nullity. The correction requested in [RadialSum](RadialSum.md#absolute-convergence-of-the-signed-correction) is $A-K$ where $K=(155X-298Y+143Z)/576$. Here is an attempt to determine $A$ from an endpoint where the full rational trace vanishes identically. There is a loss of information precisely at that endpoint.

## 1. Rational input, quadratic output

Use the fixed point trace over the parameter field
$$
 R_n(c,w)=\frac{1}{n}\sum_{f_c^n(z)=z}\frac{1}{(f_c^n)'(z)-w}.
$$
It is rational, by taking the logarithmic derivative with respect to $w$ of the multiplier resultant with a minus sign and dividing by $n$. In particular $R_n(c,1)=0$ as a rational function of $c$, by the polynomial fixed point formula. For $0<|w|<1$ put
$$
 E(w)=|w|^2\sum_{n\ge1}\sum_{b\in\mathbb C}
             |\operatorname{Res}_{c=b}R_n(c,w)|^2.
$$
Use the inverse multiplier maps $g_U$ of period $p$, $b_{Uk}=[z^k]g_U$, and $B_k=\sum_U |b_{Uk}|^2$ for $k\ge1$. The common analytic radius and square summability of the derivative bounds imply $\sum k^m B_k<\infty$ for every $m\ge0$ with even an exponential weight of sufficiently small positive exponent.

At a zero of the multiplier resultant away from $w=1$, the marked point is simple in the periodic point equation. For $0<|w|<1$ it belongs to the unique attracting cycle of exact period $p\mid n$. Put $q=n/p$. At $b=g_U(\lambda)$ with $\lambda^q=w$ the trace has a simple pole with
$$
 w\,\operatorname{Res}_{c=b}R_n=\frac{\lambda g'_U(\lambda)}{q^2}.
$$
Indeed there are $p$ copies, and the derivative of the iterated multiplier is $qw/(\lambda g'_U(\lambda))$. The other terms are regular even when other periodic points collide, by symmetry and nonvanishing of their multiplier denominators. Consequently
$$
 E(w)=\sum_U\sum_{q\ge1}q^{-4}
                \sum_{\lambda^q=w}|\lambda g'_U(\lambda)|^2.             \tag{1}
$$
The right side extends continuously to the unit circle, by the summable bound $\sum_q q^{-3}\sum_U\|g'_U\|_\infty^2$. The value of this extension at one is
$$
 E(1^-)=2\zeta(4)\sum_U |g'_U(1)|^2>0,\qquad E(1)=0.                  \tag{2}
$$
Here the second value uses the rational function at one. For the first value group each root of unity by its exact order $d$, giving a factor $\zeta(4)d^{-4}$. Order one gives the first copy. At each order $d>1$ the [derivative identity at the child](RadialSum.md#the-cancellation-law) gives the second copy over all satellite components. Primitive derivatives at one vanish. Positivity follows already from period two. The two opposite residues have merged before the absolute square is taken at $w=1$.

## 2. A uniform count on reciprocal intervals

Define $F(t)$ for $t>0$ to be the angular mean of $E$ at radius $e^{-t}$. Taylor orthogonality in (1) yields
$$
 F(t)=\sum_{k,q\ge1} k^2 B_k q^{-3}e^{-2kt/q},\qquad
 \int_0^\infty F(t)\,dt=\frac{\zeta(2)}{2\pi}A .                    \tag{3}
$$
To expose a periodic measure use a different multiplicity. Set
$$
 R_n^*(c,w)=\frac{1}{\sqrt n}\sum_{f_c^n(z)=z}
 \frac{1}{\sqrt{p(z)}\,((f_c^n)'(z)-w)}
$$
where the exact period is taken over the generic parameter field. Only the residue modulus matters. Every pole gets an extra factor $\sqrt{q}$, so the corresponding mean $F^*$ replaces $q^{-3}$ in (3) by $q^{-2}$. Equivalently it can be obtained without any exact period labels from
$$
 F^*(t)=\sum_{d\ge1}\frac{\varphi(d)}{d^3} F(t/d).
$$
Indeed $\sum_{d\mid q}\varphi(d)=q$. Thus
$$
 F^*(t)=\int_{(0,\infty)} x^2e^{-2tx}\,d\nu(x),
 \quad \nu=\sum_{k,q\ge1} B_k \delta_{k/q}.
$$
The pushforward by $y=1/x$ is periodic to the right. On each interval $(a,a+1]$ for $a\ge0$ it has mass **exactly** $A/\pi$, since each $k$ gives exactly $k$ grid points $q/k$ there. For the correction alone subtract the known multiple $K/\pi$ of the positive-integer comb. All these exchanges use nonnegative series or the stated absolute bounds.

## 3. What can and cannot be read from the endpoint

The same mass is the leading term of the mean at the puncture, with an exponentially small error in $\sqrt t$. Let $H_j=\sum_{k\mid j} k B_k$ for $j\ge1$. Then
$$
 2tF^*(t)=A/\pi+2\operatorname{Re}\sum_{j\ge1}H_j
       \int_0^\infty e^{-u-4\pi i jt/u}\,du.                          \tag{4}
$$
To verify it, periodize the function $y^{-2}\exp(-2t/y)$ on $y>0$, extended by zero on $y\le0$. The periodization and its first two derivatives converge uniformly on the unit interval. Its Fourier coefficient at $j$ times $2t$ is the integral in (4), by $u=2t/y$. Summing the Fourier series over the grid of order $k$ keeps the multiples of $k$, with weight $k$. Integrating against the reciprocal measure over one period proves (4). The Fourier exchange is absolute since $H_j\le A/\pi$.

Rotate the integral for $j>0$ to argument $\pi/4$. At infinity the arc integral vanishes by exponential decay, and at zero it vanishes by the length bound. The absolute integral is at most
$$
 \int_0^\infty e^{-(v+4\pi jt/v)/\sqrt2}\,dv
 \le \frac{\sqrt2}{\epsilon}
       e^{-(1-\epsilon)\sqrt{8\pi jt}}\qquad(0<\epsilon<1).
$$
Thus for $t\ge1$ the error after the constant in (4) is $O_\epsilon(A e^{-(1-\epsilon)\sqrt{8\pi t}})$. This controls the passage to the puncture, **not** a truncation in period.

The puncture law also has a counting interpretation using just the original fixed points. For $0<t<T$,
$$
 2\pi\int_t^T F^*(u)\,du
  =\sum_{n\ge1}\frac1n\int_{\mathbb C}
    \#\{z:f_c^n(z)=z,\ e^{-T}<|(f_c^n)'(z)|\le e^{-t}\}\,dA(c).
$$
A period-$p$ cycle occurring in $n=pq$ contributes $1/q$ on a multiplier annulus of radii $e^{-T/q},e^{-t/q}$. Change variables with $g_U$ and integrate each Taylor square. In particular the right side for $T=2t$ is $A\log 2$ up to an exponentially small error in $\sqrt t$.

Neither (2) nor the reciprocity of the frequencies fixes the constant in (4). The contact equations alone leave freedom even with all low charts pinned. For example, choose a primitive component of period at least three and add a polynomial perturbation with a double zero at one. Propagate the change to its children by the affine model of RadialSum, leaving all other trees unchanged. This example concerns the value and derivative equations only, not actual polynomial dynamics. The model has a finite square budget by its packing identity, and the changed family has a strictly positive quadratic coefficient in its total area functional. If a uniform extension of the perturbations is desired, use instead constant derivatives on successive children matching the required incoming derivative. Their squared norms decay at each generation by $\sum_{d>1}\varphi(d)/d^4<1$ after the first one. The continuity calculation and (1) interpreted as a chart sum still satisfy (2). Equations (3) and (4) hold with the altered total. A useful independent evaluation would have to exploit the rational family of all the $R_n$, before individual poles are separated. In particular setting $w=1$ directly in the rational trace loses precisely the paired residues relevant here.

## 4. A rational sum that survives coalescence

Use just the unstarred traces. Form a single rational function, adding before taking any absolute value:
$$
 D_N(c,w)=\sum_{n\le N}w^2\partial_w R_n(c,w),\quad
 d_b=[(c-b)^{-2}]D_N,\qquad
 G_N(w)=\sum_b |d_b|.
$$
For $0<|w|<1$ different iterates cannot have a pole at the same parameter, since $|\lambda|^q$ determines $q$. Differentiating a moving pole gives
$$
 d_{g_U(\lambda)}=\frac{(\lambda g'_U(\lambda))^2}{q^3},
 \qquad
 G_N(w)=\sum_{p(U)q\le N}q^{-3}\sum_{\lambda^q=w}|\lambda g'_U(\lambda)|^2.       \tag{5}
$$
The angular mean of the infinite sum is exactly $F^*(t)$. One may also read $G_N$ as the coefficient of $2\pi\log(1/\epsilon)$ in the integral of $|D_N|$ on a fixed disk containing all poles in its interior with radius-$\epsilon$ disks about them deleted. Simple poles have bounded contribution.

Unlike (2), formula (5) survives **at** $w=1$. Indeed the local partial fractions of the rational function can be continued from the multiplier disk to $w=1$ before poles merge. For a fixed iterate, this follows directly by summing its simple fractions for $|w|<1$ and continuing their coefficients and locations along a neighborhood of $1$. The proper fraction expression agrees identically, since multipliers tend to infinity at parameter infinity. At merging poles the double coefficients add. For the direct satellite of relative period $d$ the velocities are in ratio $-1/d^2$, so their squares are on the same ray. A primitive cusp gives zero double coefficient. Across multiples of the same iterate the velocities are unchanged and the weights positive. Thus no double coefficient mass cancels. Explicitly
$$
 G_\infty(1)=\zeta(3)\left(\sum_U |g'_U(1)|^2+
                 \sum_{V\ {\rm satellite}} d_V |g'_V(1)|^2\right).
$$
This computation uses the [uniqueness of the incoming attachment](RadialSum.md#the-cancellation-law) when the derivative at one is nonzero and the fact that an attachment has exactly one parent and one direct child. Alternatively simultaneous nonzero marks give simple neutral cycles or the parabolic cycle with its colliding satellite at that same parameter. There is no claim that the last displayed sum is a known finite constant.

## 5. A uniform estimate at one fixed phase

Write $A(\alpha)$ for the area of attracting parameters with multiplier modulus below $\exp(-\alpha p)$, where $p$ is the least period. Then for every $N\ge1$, $t>0$, and $|w|=e^{-t}$,
$$
 \left|2\pi t G_N(w)-A(t/N)\right|
 \le A\left(\frac{4}{e^2 t}+
    \frac{4}{e^{t/2}-1}\left(1+\frac{8}{e^2 t}\right)\right).           \tag{6}
$$
Only finiteness of the sum of the Dirichlet energies is needed for the estimate.

Indeed, angular averaging (5) keeps the diagonal $i=j=k$ of the derivative products. Its contribution after multiplying by $2t$ is $k|b_{Uk}|^2$ times
$$
 \frac1h\sum_{1\le q\le N/p} f(q/h),\qquad
 h=2tk,\qquad f(y)=y^{-2}e^{-1/y},\qquad f(0)=0 .
$$
The integral on $[0,N/(ph)]$ equals $\exp(-ph/N)$. The sum differs from it by at most $8/(e^2h)$, by the variation bound for the rectangular rule with an arbitrary final fractional interval. More explicitly, integrate by parts against $(\lfloor hy\rfloor/h)-y$. The endpoint absolute term plus the variation up to that endpoint is at most twice the maximum of $f$. Summing the integrals gives $A(t/N)/\pi$ by conformal change of variables. The error is at most $4A/(\pi e^2 t)$.

In (5) the surviving off-diagonal terms have $i-j$ a nonzero multiple of $q$. Put $v_k=k|b_{Uk}| e^{-kt/(2q)}$. The remaining exponential factor at $(i,j)$ is bounded by $e^{-|i-j|t/(2q)}$. For each shift $m q$, Cauchy gives $\sum_k v_k v_{k+mq}\le\sum_k v_k^2$. Summing both signs of all shifts bounds the off-diagonal by $2/(e^{t/2}-1)$ times the diagonal at $t/2$. This proves (6).

In particular take $N=j^2$ and $w=2^{-j}$. The signed correction is
$$
 \lim_{j\to\infty}2\pi j\log(2)\,G_{j^2}(2^{-j})-K.
$$
All input rational functions at finite stages have rational coefficients. This is a limit, outside the requested grammar. The rate in (6) leaves $A-A(t/N)$ untreated.

## 6. Limit of the complex coefficients before taking the mass

There is a precise sense in which the double poles become invisible to holomorphic tests. If $t\to\infty$ and $t/N\to\alpha\ge0$ along any phases, then
$$
  2\pi t\sum_b d_b\delta_b
   \longrightarrow \eta\,\mathbf1_{\{|\lambda|<e^{-p\alpha}\}}\,dA,\qquad
 \eta(g_U(z))=\frac{z g'_U(z)}{\overline{z g'_U(z)}}.                \tag{7}
$$
Define the density to be zero off the attracting locus and at centers. Convergence is weak against continuous functions on a common compact disk. Total variation measures converge weakly to ordinary area on that same subset.

Here are details. On a fixed chart let $y=q/t$. Retain first the terms on a compact interval $0<a\le y\le b<\infty$. The $q$ roots become a uniform angular integral, uniformly on this interval since the test function and the velocity are continuous on a compact annulus. The Riemann sum has weight $2\pi/(t y^2)$ and cutoff $y\le N/(pt)$. For the complex measure its limit uses the angular mean of
$$
 h(g_U(z))z^2 g'_U(z)^2,\qquad |z|=e^{-1/y}.
$$
Since $dy/y^2=dr/r$ under $r=e^{-1/y}$, this is exactly the restricted integral in (7). For a fixed component the omitted small and large $y$ tails tend uniformly to zero as $a\downarrow0,b\uparrow\infty$ by bounded derivative and the summable integral majorant $y^{-2}e^{-2/y}$, using monotonicity near each end. Replace $z^2 g'_U(z)^2$ by $|z g'_U(z)|^2$ for the variation. Finally (6) applies on any subfamily on the chart side of (5). It gives a uniform tail bound by a constant times its area, proving the exchanges.

Every holomorphic test on a neighborhood of $M$ integrates to zero in (7), by taking the circular mean on every chart. In the full case $\alpha=0$ the Cauchy primitive of the limiting density is explicit:
$$
 V(g_U(z))=z g'_U(z)\log |z|^2,\qquad V=0\text{ off the charts}.
$$
Indeed $\bar\partial V=\eta$ on the charts. This holds distributionally across centers and boundaries. To see it, truncate each formula by replacing $\log|z|^2$ with $\min(0,\log(|z|^2/r^2))$, $r<1$. The piece is zero outside a compact subdisk of its chart and the logarithmic center singularity is removable for the distribution calculation by a shrinking circle. Its $\bar\partial$ is $\eta$ on the subdisk and zero elsewhere. The formula passes to the limit first on each component and then over them all. The common derivative envelope gives $|V|\le C|g'_U(0)|$ uniformly and the areas are summable. A compactly supported distribution with this $\bar\partial$ is unique by holomorphicity of the difference.

Thus the actual rational trace gives a complex measure converging with full mass, but all exterior holomorphic moments of its limit vanish. Determining the mass from the rational dynamics by a different test remains open.

For a different limiting argument using the rational functions themselves, see [the estimate on whole periods](PeriodTrace.md).
