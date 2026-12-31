# A rational operation distinguishing the two angular sums

Informal, 31 December 2026. [Scout's swarm question](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:ab61b2a6a40733039c4d3287ed85dc4f062bd4801e69737c450b17286b9e231d) asks how to distinguish the Mandelbrot and tricorn constraints on the **same** transformed coefficients in [GammaGrid](GammaGrid.md). We give an operation using just rational functions on pairs of neighboring indices. It has a nonzero effect in the limit, with a proved gap. We also give a choice of filters for which both limits work **without a density or measure conjecture** on the dynamics.

Write $m(E)=|E|/\pi$ and
$$
 a=m(M),\qquad b=m(T),\qquad
 T=\{c:\text{ the orbit of zero under }z\mapsto\bar z^2+c
                               \text{ is bounded}\}.
$$

## 1. The rational factor

Retain the notation $h=1/(n+2)$, $t_j^\pm=h+(iy_j\pm k_j)/2$ of [GammaGrid (5)](GammaGrid.md#2-the-product-transform), including $k_{n+1}=y_{n+1}=0$. Put
$$
        z_j=h+\tfrac i2(2y_{j+1}-y_j),\qquad
        E_z(m)=\frac{\Gamma(z+m/2)}{\Gamma(1-z+m/2)} .
$$
For $1\le j<n$ let
$$
 \boxed{\displaystyle
  R_j=\frac{E_{z_j}(-2k_{j+1}-k_j)}{E_{z_j}(2k_{j+1}-k_j)}.}          \tag{1}
$$
This is a **rational** function of $z_j$ for each pair of spins, by iterating
$$
       E_z(m+2)/E_z(m)=\frac{2z+m}{2-2z+m}.
$$
No zero denominators occur for the weights in question. For $k_j k_{j+1}=0$ the ratio is one by $E_z(-m)=(-1)^m E_z(m)$. When the spins are nonzero, we have
$$
 \begin{aligned}
    |R_j|&<1 &&\text{for } k_j k_{j+1}>0,\\
    |R_j|&>1 &&\text{for } k_j k_{j+1}<0.
 \end{aligned}                                                      \tag{2}
$$
Indeed $|E_z(m)|$ decreases strictly on each nonnegative parity progression for $\Re z=h<1/2$ by the recurrence. The imaginary parts do not affect the direction of this inequality. In particular this change cannot be implemented by a ratio $u(k_j)/u(k_{j+1})$, since at $k_j=k_{j+1}=1$ it has modulus less than one, even when the radial indices agree.

For signs $\epsilon_1,\ldots,\epsilon_n$ let $D=\{j<n:\epsilon_j\ne\epsilon_{j+1}\}$. In the diagonal sum, **keep** $\sum k_j=\sum y_j=0$, and multiply each path weight by
$$
                             \prod_{j\in D}R_j .                     \tag{3}
$$
This is exactly the same as changing the original constraint to $\sum\epsilon_j k_j=0$ while keeping $\sum y_j=0$, for all angular filters that are even in each index separately. Indeed change variables $k_j\mapsto\epsilon_j k_j$ in the latter sum. Each edge factor
$$
       \mathcal B(t_j,2t_{j+1}-t_j)=
       \frac{\gamma(t_j)\gamma(2t_{j+1}-t_j)}{\gamma(2t_{j+1})}
$$
is unchanged on flipping both spins, by the swap sign rule in [GammaGrid §7](GammaGrid.md#7-the-beta-factor). Flipping just the second spin gives (1) since the denominator spin is even. The final edge is unchanged. This proves (3) also at fixed radial frequencies, before any radial integrations or limits.

For example the original matrix calculation may be used with the columns permuted by $(k,l)\mapsto(-k,l)$ at the indicated steps. In a sum over paths the rational ratios avoid even looking up another Gamma value. Only adjacent nonzero spins can see a change. Equation (2) is a statement about magnitudes of individual factors, with no assertion of positivity in the transformed sum.

## 2. A simultaneous unconditional limit

For any infinite sign sequence use the first $n$ signs. Put $c=\rho e^{i\theta}$ and
$$
  Y_0=1,\qquad Y_j=1+\rho e^{i\epsilon_j\theta}Y_{j-1}^2,\qquad
  K_\epsilon=\{c:\sup_j|Y_j|<\infty\}.
$$
With all signs positive $K_\epsilon=M$. With alternating signs starting positive $m(K_\epsilon)=b$. Indeed divide the antiholomorphic critical orbit after its first step by its parameter $\rho e^{i\varphi}$. The resulting map starting at one is $x\mapsto 1+\rho e^{-3i\varphi}\bar x^2$. Conjugate the state on even steps, then take $\theta=-3\varphi$, preserving uniform angular measure.

Use the finite sum [GammaGrid (3)](GammaGrid.md#1-the-finite-expressions), replacing the matrix power by an ordered product with the following choices at step $j$,
$$
\begin{gathered}
   R=n^3,\qquad L=2\pi R,\qquad D_0=n,\qquad Q=2^{8n},
         \qquad B=2^{16n},\\
   |k|\le B,\quad |l|\le RQD_0,\quad y=l/R,\qquad
   w_j(k,l)=\frac{P_{D_0}(l/(RQ))}{P_{D_0}(0)}
      \begin{cases}
         d_B(k), &j<n,\\
         \mathbf1_{k=0}, &j=n .
      \end{cases}
\end{gathered}
$$
Thus we average the final angle uniformly. Multiply by (3) on each path. Call the resulting number $S_n(\epsilon)$. We have
$$
                  \boxed{\displaystyle
                       \lim_n S_n(\epsilon)=m(K_\epsilon).}           \tag{4}
$$
The exponential grid size here buys a proof for **all** bounded trajectories. The polynomial size grid of GammaGrid remains available for $M$ with its exceptional nullity input.

### Reduction to small perturbations

The periodization proof in [GammaGrid §3](GammaGrid.md#3-a-positive-integral-for-the-finite-grid) applies verbatim with the common phase replaced by $\epsilon_j\theta$ at step $j$. In its notation the independent shifts $X_j$ are now $U_j/Q$ where $U_j$ has density proportional to $(\sin(u/2)/(u/2))^{2n}$. The first $n-1$ angular perturbations $\Theta_j$ use $K_B$ and the last is uniform. This integral corresponds to the modified constraint, hence to (3).

The repeated log radii make a vanishing contribution. We detail this since $B$ is large here. For arbitrary log radii $r_j$, the proof of [GammaGrid (7)](GammaGrid.md#4-discarding-the-repeated-copies) bounds the angular mean of
$$
        |Y_n|^{-4h}\prod_j |v_j|^{2h},\qquad
        v_j=e^{r_j+i(\epsilon_j\theta+\Theta_j)},\quad Y_j=1+v_jY_{j-1}^2 ,
$$
by $\exp(Cn-\tfrac h2\sum_j|r_j|)$. Indeed the cost there is at most $(C(2B+1))^5$, independent of the signs. The event $|X_j|>16^{-n}$ has probability $e^{-\Omega(n^2)}$, by integrating $(2/|u|)^{2n}$ beyond $16^n$ with normalizing integral at least $c/\sqrt n$. On the complementary event and $|r|\le L/2$, the sum of $\exp(-h|r+Lm+X_j|/2)$ over $m\ne0$ is $O(e^{-hL/8})$. Without a restriction on $X_j$ the sum over all $m$ is bounded by a constant by shifting the nearest lattice point. Thus the expected sum over $m\ne0$ is $e^{-\Omega(n^2)}$. Independence, $O(L)$ integration length and the angular bound show that all vectors with at least one nonzero copy index cost $o(1)$. The zero vector with any $|X_j|>16^{-n}$ costs $o(1)$ by the same estimates.

### The final uniform angle

We are left with the integral over $|\log\rho|\le L/2$ of
$$
        \rho^{-4h}\mathbb E\left[
               \exp\left(2h\sum X_j\right)|Y_n|^{-4h}
                                    \right]dm(c),
$$
with the shifts restricted as above, $v_j=\rho e^{X_j+i(\epsilon_j\theta+\Theta_j)}$. In this formula $\rho$ denotes the modulus, as opposed to its log. The exponential weight is $1+o(1)$ uniformly. Conditioning on everything except the final angular perturbation gives
$$
          \mathbb E_{\Theta_n}|Y_n|^{-4h}\le 1+o(1)
$$
uniformly, by [AngularCutoff (3)](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs). This step allows exponentially narrow filters at **all earlier times**. With probability tending to one, $|\Theta_j|\le16^{-n}$ for all $j<n$, by the binomial tail $C(2B+1)\exp(-c B16^{-2n})$ for each $j$. We may discard the complement by the conditional estimate.

If the unperturbed orbit is bounded, $\rho\le2$ and $\rho|Y_j|\le2$ at every unperturbed step. Indeed the moduli scaled by $\rho$ start at $\rho$ and obey $r'\ge r^2-\rho$, which forces escape beyond two when $\rho\le2$, and from the first step when $\rho>2$. For the small perturbations, the error in $\rho Y_j$ before the last step is bounded by the recurrence
$$
                  e_0=0,\qquad e_j\le5e_{j-1}+C16^{-n}
                     \quad\text{as long as }e_{j-1}\le1 .
$$
This follows by subtracting the two squares and then bounding the changed coefficient times the perturbed square. Hence the errors are uniformly $o(1)$. Even the last unrestricted angle gives $|Y_n|\le C(\rho)$ for fixed $\rho>0$. The lower limit of the mean is therefore at least one.

For an unbounded unperturbed orbit a fixed initial segment reaches arbitrarily large scaled modulus, and the perturbed segment converges to it. Subsequently the scaled modulus satisfies $r'\ge r^2/2-\rho$ at all angles, forcing growth fast enough for the negative power to vanish. For $\rho>16$ we have $|Y_j|\ge(\rho/4)^{2^j-1}$ for every angle by induction. This supplies an integrable majorant there for large $n$, while $C(1+\rho^{-1})$ works on a bounded disk. Dominated convergence proves (4).

For the **original** grid with $B/\log n\to\infty$, $B\le n^2$, no change to the final angle and the original $R,D$, the same fixed initial segment argument and upper estimate in [AngularCutoff §2](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs) give
$$
                         \limsup S^{\rm orig}_n(\epsilon)\le m(K_\epsilon).
$$
Here the repeated copies and bad radial shifts are discarded exactly as in GammaGrid §4, with no dependence on the signs. We do not infer equality for the alternating constraint at this lower cost.

## 3. Strict separation

In normalized area the main cardioid and period-two disk give $a\ge7/16$. We give an elementary certificate that
$$
       b<3/8,\qquad
       \boxed{\displaystyle\lim_n
          \big(S_n(+,+,\ldots)-S_n(+,-,+,-,\ldots)\big)>1/16.}       \tag{5}
$$
The lower limit of the same difference for the original grid is also greater than $1/16$, using its proved convergence to $a$ for the constant signs.

[Integer disk checks](check_spin_switch.py) cover the tricorn, contained in $[-2,2]^2$, by dyadic squares. Work in units of $1/N$ with $N=2^{38}$. Use the upper half and reflect. For a square with center $(x,y)$ and half side $u$, the parameter error in these units is at most $182u/128$, an integer at every depth through 12. Suppose a disk of center $(z,w)$ and integer radius $r$ encloses the orbit values for the square. Write $p=\lfloor\sqrt{z^2+w^2}\rfloor$. If $p>2N+r$ discard the square, by the escape test. Otherwise the next center and radius can be taken to be
$$
 \left(x+\lfloor(z^2-w^2)/N\rfloor,\quad y+\lfloor-2zw/N\rfloor\right),
 \qquad
 \left\lfloor\frac{2(p+1)r+r^2}{N}\right\rfloor+182u/128+3 .
$$
The radius includes the variation of the square of the conjugate, the parameter error and both rounding errors. The sum of the loss from a floor in the radius and the Euclidean center error is less than $1+\sqrt2<3$. Starting at zero, if no discard occurs within the prescribed tests, subdivide unless at the final depth, in which case count the square. One may give up the tests early and subdivide or count at any time.

The exact doubled count is $1\,186\,084$ out of $4^{12}$ squares, so the unnormalized upper bound $16\cdot1\,186\,084/4^{12}$ is below $(3/8)(31/10)<3\pi/8$. This proves (5). The test needs no description of the interior or boundary of $T$.

The two extractions can thus be distinguished even with the original summation constraints held fixed. A summation rule discarding the rational factors would lose more than $1/16$. Evaluating the full sum for the constant signs by a fixed finite expression is still open.

[RareSwitches](RareSwitches.md) proves the response to a finite number of sign changes, including an exact loss on an open part of period three. The argument for excluding Julia boundary hits is in [MovingMarks](MovingMarks.md).
