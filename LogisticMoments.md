# A fixed point coordinate for the critical orbit

Informal calculation, Dec 31. We test a different coupling of the factors of [GammaGrid](GammaGrid.md). The local factor there uses $z/(1+z)^2$. This is exactly $g(\lambda)=\lambda(2-\lambda)/4$ with $\lambda=2z/(1+z)$, and $z\mapsto1/z$ exchanges $\lambda$ with $2-\lambda$. This suggests passing to the logistic family, in which the fixed point exchanges are explicit.

Write $f_c(z)=z^2+c$, $\mathcal L=g^{-1}(M)$, $dm=dA/\pi$, $a=m(M)$ and
$$
       A_d=\int_{\mathcal L}|\lambda|^{2d-2}\,dm(\lambda),\qquad d>0 .
$$
We have $\lambda\in\mathcal L$ exactly when the orbit of $1/2$ is bounded under $x\mapsto\lambda x(1-x)$, by the coordinate $z=\lambda(1/2-x)$ at $\lambda\ne0$. By the double covering and symmetry about one,
$$
         8a=\int_{\mathcal L}|\lambda-1|^2\,dm=A_2-A_1.             \tag{1}
$$

## 1. The two limits

Start at $x_0=1/2$ and use independent angles $\Theta_j$ with the law $K_B(\theta)=|1+e^{i\theta}|^{2B}/\binom{2B}B$ relative to normalized angular measure. Set
$$
 x_j=\lambda e^{i\Theta_j}x_{j-1}(1-x_{j-1}),\qquad
        Z_n(d,b)=\int_{\mathbb C}|\lambda|^{2d-2}
                    \mathbb E |x_n|^{-2b/n}\,dm(\lambda)
$$
where $0<b<d$, $B=B_n\le n^C$ for a fixed $C$. For $B\to\infty$ there are two regimes,
$$
  \lim Z_n(d,b)=
   \begin{cases}
       1/(d-b), & B=o(\log n),\\
       1/(d-b)+A_d-1/d,& B/\log n\to\infty .
   \end{cases}                                                       \tag{2}
$$
The difference is independent of the exponent parameter $b$. It is the weighted area outside the fixed unit disk, since that disk lies in $\mathcal L$. This is a different low-frequency answer than for the additive recurrence. We need $B\to\infty$ in the first line so that the first few steps follow the deterministic orbit.

Here are details. Write $r=|\lambda|>0$. We have
$$
      |x_{j+1}|^{-1}\le r^{-1}(|x_j|^{-1}+|1-x_j|^{-1}).
$$
Consequently for $W=\max(1,\max_{0\le j<n}|1-x_j|^{-1})$ we have
$$
      |x_n|^{-1}\le (2+n) W\max(1,r^{-n}),\qquad
      \Pr(W>T)\le Cn(2B+1)/T\quad(T>2).
$$
For the second assertion condition on all earlier angles before $x_j$ and apply the chord estimate in [AngularCutoff §2](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs). Thus $\mathbb E W^{4b/n}\le1+o(1)$ uniformly. Cauchy–Schwarz discards events of probability tending to zero at each fixed $r$. On a bounded disk the resulting first moment bound is integrable after weighting since $d>b$. For $r>16$ use $|x_1|=r/4$ and $|x_{j+1}|\ge r|x_j|^2/2$ when $|x_j|>2$, giving an integrable majorant for sufficiently large $n$ and vanishing tails.

For $0<r<1$ the autonomous orbit tends to zero, since this is the attracting fixed point and the unique critical point belongs to its basin. With probability tending to one the first finite segment follows it into a small disk $|x|<\delta$ with $r(1+\delta)<1$, and the terminal value of this segment is bounded away from zero (excluding preparatory exact hits, a countable set). Inside that disk the moduli decrease geometrically for **all** subsequent phases. Hence $\log|x_n|/n\to\log r$ in probability by the product formula. This gives the common term $1/(d-b)$.

For $r>1$, $\lambda\in\mathcal L$ almost everywhere has an attracting cycle by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and pulling a null set back by $g$ off its one critical point. Its critical trajectory stays bounded and away from zero, excluding the countable exact hits. This persists uniformly for all phases sufficiently near zero by the strict trapping disk argument of AngularCutoff. When $B/\log n\to\infty$ all angles satisfy this with probability tending to one. Outside $\mathcal L$, escape follows with probability tending to one already from a fixed initial segment for large $B$. This proves the second line of (2).

For $B=o(\log n)$, $r>1$, take $\delta$ small with $r(1-\delta)>1$. Except with probability tending to zero, all $|1-x_j|\ge n^{-C-3}$ by the same chord estimate. On that event every run inside $|x|\le\delta$ lasts $O_r(\log n)$ steps. Indeed the modulus grows at least by $r(1-\delta)$ each time and immediately after entry is at least $r\delta n^{-C-3}$ if we came from outside. Take $\delta<1/2$.

At state $|x_j|\ge\delta$ one cannot demand $|x_{j+1}|\ge\delta$, since $x_j$ might be close to one. Instead initiate a trial whenever the next modulus $r|x_{j-1}(1-x_{j-1})|$ will be at least $\delta$, **before** choosing the direction for $x_j$. Each step of the trial puts $x_j$ in a fixed sector near the negative real axis. Then $|1-x_j|\ge1$ and the modulus grows by at least $r$. A fixed number of successful choices suffices for escape, uniformly in the starting modulus above $\delta$. By [AngularCutoff (5)](AngularCutoff.md#3-the-value-obtained-at-low-bandwidth) the conditional probability of a successful trial is at least $e^{-C_r(B+1)}$. Start each trial at the first eligible index after the previous fixed-length trial ends. Except on the discarded event, if escape has not already occurred then at least $c_r n/\log n$ trials can be made in the first half of the orbit for large $n$. The probability that this many trials start and all fail is at most $(1-e^{-C_r(B+1)})^{\lfloor c_r n/\log n\rfloor}$, by the conditional bound at each start without conditioning on the discarded event. Thus the contribution from $r>1$ vanishes also in this case. This finishes (2).

## 2. The transfer factors

One can replace the first value by a general $x_0$ with $w=x_0(1-x_0)\ne0$. The role of the start in the separated integrals is just one factor. For independent coefficients $\lambda_j$ let $x_j=\lambda_j x_{j-1}(1-x_{j-1})$. Write $s=b/n$ and keep $\lambda_n=1$ initially. Use the pairs, brackets and beta function of [GammaGrid §2](GammaGrid.md#2-the-product-transform), and write $\sigma(t)=\Re(t^++t^-)/2$. Take $t_n=(s,s)$ and
$$
          \sigma(t_{j+1})<\sigma(t_j)<2\sigma(t_{j+1}),
                    \qquad \sigma(t_j)<1 .
$$
Then
$$
 \int_{\mathbb C^{n-1}} |x_n|^{-2s}
              \prod_{j<n}[\lambda_j]^{t_j}d^\times\lambda_j
    =[w]^{-t_1}\prod_{j<n}
                    \mathcal B(t_j-t_{j+1},1-t_{j+1}).              \tag{3}
$$
Change from $\lambda_j$ to $x_j$ for $j<n$, preserving multiplicative measure by triangularity. The $j$th integral has factors $[x_j]^{t_j-t_{j+1}}[1-x_j]^{-t_{j+1}}$ against multiplicative measure. Its exponents are in the convergence strip by the displayed assumptions. This proves (3). At a removable singularity in an individual Gamma ratio we use its continuation, equivalently the convergent beta integral. The large-$n$ spacing below avoids those singularities. The terminal modulus for general $\lambda_n$ adds the factor $|\lambda_n|^{-2s}$.

For comparison with the diagonal choose $\sum_{j\le n}\sigma(t_j)=d$, possible at large $n$ for every $0<b<d$. For example use the linearly spaced numbers
$$
            \sigma(t_j)=s+\frac{2(d-b)(n-j)}{n(n-1)} .
$$
Use frequencies $y_j$ and spins $k_j$ with $t_j^\pm=\sigma(t_j)+(iy_j\pm k_j)/2$, $y_n=k_n=0$. The diagonal angular and radial integrals restrict to $\sum_{j<n} y_j=\sum_{j<n} k_j=0$. Thus (2) uses the expanded product in (3) times the binomial filters on $k_j$ and the usual $dy_j/(4\pi)$ on all but the last independent radial coordinate. One may take the limit of smooth radial mollification at fixed $n$ first. Indeed the transform comes from an integrable function in the independent variables. Shift each of the first $n-1$ log radii by a smooth density supported in $[-\epsilon,\epsilon]$, then Fourier invert in the ratio coordinates exactly as in [GammaGrid §6](GammaGrid.md#6-keeping-all-radial-frequencies). The resulting integrals converge absolutely by that smoothing and the finite angular filters. On the original side the estimate in §1 for $|x_n|^{-1}$ works at fixed $n$ also for shifted log radii, with the factor $\max(1,r^{-n})$ multiplied by at most $e^{n\epsilon}$. The tail at infinity persists by the same growth argument. The auxiliary shift weights tend uniformly to one. Thus continuity in the limit follows by the same uniform integrability and domination. We use this assertion only at sufficiently large $n$.

## 3. The start and the two unknowns

The two regimes in (2) can give exactly the same answer for other starting values. For example take any $|w|\ge4$. For $r>1$ then $|x_1|\ge4$ and escape follows for every angular choice. In particular the entire contribution from $r>1$ distinguishing the two laws at the critical start is absent. For a version avoiding any statement about atypical starts inside $r<1$, the next observation suffices for almost every such $w$.

For each fixed $0<|\lambda|<1$, almost every initial $x_1$ tends to zero or escapes. Indeed this is the hyperbolic quadratic map in its main component. Its Julia set has zero area, as follows for instance by univalent inverse branches on shrinking neighborhoods and density. In detail the Julia set is a compact repeller, a positive distance from the postcritical set. Fixed small disks at any of its points carry all univalent inverse branches. Their half-disk images shrink on the chosen backward orbit by expansion. Every disk at this fixed radius centered on the Julia set contains an open escaping subset, and the relative area in the half disk is bounded below uniformly by compactness. Koebe distortion on the half disk contradicts a density point of the Julia set. The complement consists of the attracting and escaping basins. Thus Fubini with $x_1=w\lambda$ proves the assertion for almost every $w$ and almost every $\lambda$ in the unit disk. Discard also exact preparatory hits. In that disk the first finite segment decides attraction or escape, since contraction to zero is stable for arbitrary subsequent angles once $|x_j|$ is small. Consequently for almost every $|w|\ge4$ the two limits agree, although all the beta factors in (3) are unchanged. The bounds in §1 have the same proofs with constants allowed to depend on $w$.

Returning to the critical start, the difference of the limits at $d=1,2$ gives two numbers $E_d=A_d-1/d$. From (1)
$$
                              E_2-E_1=8a+1/2 .
$$
Indeed the fixed disk contributes $-1/2$ to the moment difference in (1), and its reflected disk centered at two contributes $7/2$. Together they give precisely the known $8(3/8)$ of period one. Reflection of the rest exchanges the two sheets of $g$ and leaves the integral of $|\lambda-1|^2$ unchanged. Thus reflection and the variation of $b$ supply no independent equation for that remaining moment. The next calculation, [TreeHeights](TreeHeights.md), uses the exact critical starting value and the exchange at **every** iterate.
