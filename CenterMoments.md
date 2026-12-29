# Joint moments of the transversality polynomial with conjugated labels

Informal proof for review, 29 December 2026. We calculate finite Laurent coefficients that give the joint moments with exponentially small error. The argument applies to products of a holomorphic test and a conjugated test. It also explains an obstacle to using the estimate at the particular weight in the [first multiplier formula](LinearPhase.md).

Write $z_i(c)=f_c^i(0)$, $f_c(z)=z^2+c$, $D_j=\prod_{i=1}^j2z_i$, $D_0=1$ and $G$ for the Green function of $M$. As in [ReciprocalBounds](ReciprocalBounds.md) put
$$
 T_c(t)=\sum_j t^j/D_j(c)
$$
with $0\le j<n$ at an exact period-$n$ center, and $j\ge0$ on the exterior. For $|t|\le1$ use the logarithm $L_c(t)$ with $L_c(0)=0$. In particular at a center $b$,
$$
                   T_b(1)=z_n'(b)/D_{n-1}(b).
$$
Use $\mathbb E_n$ for the uniform mean over exact period-$n$ centers. Let $\Psi(w)=w-1/2+\sum_{j\ge1}b_j w^{-j}$ be the inverse exterior map of $M$.

## 1. Estimates

Fix $0<\delta\le1/2$. A test is a function
$$
       F(c)=Q(c)\exp\Big(\sum_i \alpha_i L_c(t_i)\Big)
$$
with any finite list of $|t_i|\le1$, complex exponents $\alpha_i$, and a polynomial satisfying
$$
  \max_M |Q|\le2,\qquad \deg Q\le 2^{(1-\delta)n},\qquad
  \sum_i\left(|\Re\alpha_i|\log^2(2n)+|\Im\alpha_i|\log^3(2n)\right)
                          \le \epsilon_\delta n                    \tag{1}
$$
for a sufficiently small fixed $\epsilon_\delta>0$. Write $F_j=[w^j]F(\Psi(w))$ using the germ at infinity. Let $H$ be another such test, independently chosen.

With $J=\lfloor2^{(1-\delta/2)n}\rfloor$ there is $c_\delta>0$ such that uniformly in the above data
$$
 \boxed{\begin{aligned}
   \mathbb E_n F(b)&=F_0+O_\delta(e^{-c_\delta n}),\\
   \mathbb E_n F(b)\overline{H(b)}
        &=\sum_{j=-J}^J F_j\overline{H_j}
                                       +O_\delta(e^{-c_\delta n}).
 \end{aligned}}                                                    \tag{2}
$$
In fact every larger truncation in the second line also works, as shown in §5. The displayed main terms are finite algebraic calculations on the inputs, rational for rational data. The coefficients of $\Psi$ are rational, and $1/D_j(\Psi(w))$ starts at degree $1-2^j$. The Taylor expansion in these reciprocals at any prescribed Laurent order is finite. This says nothing about a small bit cost.

For example $Q=1$ gives main term one on the first line. With $Q(c)=c$ the main term is $-1/2+\sum_i\alpha_i t_i/2$. Taking one exponent $-1$ and $t=1$ gives
$$
       \mathbb E_n\, b D_{n-1}(b)/z_n'(b)=-1+O(e^{-c n}).
$$
With $Q=z_r$ for $2\le r\le (1-\delta)n+1$ one gets just the coefficient of index $-2^{r-1}$ in the exponential factor composed with $\Psi$, by the leading expansion $z_r(\Psi(w))=w^{2^{r-1}}+O(w^{1-2^{r-1}})$.

## 2. One exterior circle

Write $\nu_n$ for the center probability and $\mu_s$ for the law of $\Psi(e^{s+i\theta})$ with uniform angle. Take $s=2^{-n}$, $p=\lfloor n/2\rfloor$. For the rest of the proof assume $n$ sufficiently large. Under either $\nu_n$ or $\mu_s$, except on a set of probability at most $C e^{-cn}$, one has
$$
                \sum_{j\ge p}|D_j|^{-1}\le C e^{-c n},             \tag{3}
$$
stopping at $n-1$ at the centers. The same holds at $\nu_{n+1}$ with this choice of $p$.

Here and below use [CenterMeans §§2–3](CenterMeans.md#2-direct-comparison-with-any-exterior-circle) for the following estimates. For $\nu_n$ and $\nu_{n+1}$, (7)–(8) there and their proof give exponentially large $|z_{j+1}'|$ over this entire terminal block on the good set. Use
$$
          z_{j+1}'=D_j\sum_{i=0}^j D_i^{-1},\qquad
          \sum_{i=0}^j|D_i|^{-1}\le (j+1)^4
$$
from [the cubic estimate](Cubic.md). For $\nu_{n+1}$ the first derivative index needed is $p+1\ge\lfloor(n+1)/2\rfloor$.

For $\mu_s$ and $p+1\le k\le (1-\eta)n$ with a small absolute $\eta>0$, compare to $\mu_{2^{-m}}$ for $m=\lceil16k/15\rceil$. The argument of CenterMeans (7) applies with energy cost $C(2^{-n/2}+2^{-m/2})$ times the Dirichlet norm, by the exterior energy identity there. Thus $|z_k'|$ is exponentially large simultaneously on the good set. For $(1-\eta)n<k\le n+1$ use CenterMeans (5)–(6) on the circle itself with $m=n$, taking $\eta<1/16$. This proves the bound through $j=n$.

For the remaining terms the dynamical Green function satisfies $g_c(z_{n+1})=1$ and doubles thereafter, while $g_c(0)=s/2$. Hence $|z_j|$ is bounded below by an absolute positive constant for $j\ge n+1$ on this circle. This follows from continuity on the bounded parameter and dynamical disks, or the uniform Hölder bound of [MarkedStability §3](MarkedStability.md#3-a-power-estimate-on-adjacent-circles). After a bounded number of steps those moduli exceed ten forever. The tail costs $O(1/|D_n|)$, proving (3).

Put $P(c,t)=\sum_{j<p}t^j/D_j(c)$. By (3) it differs from $T_c(t)$ by $O(e^{-c n})$ uniformly for $|t|\le1$ on the good sets. By [ReciprocalBounds (3)](ReciprocalBounds.md),
$$
      |\Re L_c(t)|\le C\log^2(2n),\qquad
      |\Im L_c(t)|\le C\log^3(2n)                                  \tag{4}
$$
on the entire supports. Thus on the good sets $P$ is also zero-free on this disk and its log normalized at zero differs from $L_c$ by $O(e^{-c'n})$. Indeed $P/T_c$ is uniformly close to one, so its logarithm near zero gives the difference.

## 3. A bounded test on the whole plane

Choose smooth functions $\alpha,\beta$ on the sphere. Let $\alpha(w)=w$ up to radius $C_1 n^5$ and zero beyond twice that radius. Let $\beta(w)=1/w$ outside radius $e^{-C_2\log^2(2n)}$ and zero below half that radius. Use rescaled smooth radial cutoffs in the transitions. Both the sup norms and the ordinary Lipschitz and Dirichlet norms cost $\exp(O(\log^2(2n)))$. With large absolute constants $C_1,C_2$ set
$$
 V(c,t)=\int_0^1 t\,
        \alpha(\partial_2 P(c,rt))\,\beta(P(c,rt))\,dr .            \tag{5}
$$
Each function of $c$ inside a cutoff is rational of degree at most $2^p$ for fixed $r,t$, with common factors canceled. On the good sets this gives the normalized log of $P$, by the cubic bound on $\partial_2 P$ and the preceding lower bound.

By dominated convergence this is continuous in $c$. The rational Dirichlet norm rule, the product rule and averaging give
$$
                \|\nabla_c V(\cdot,t)\|_2
                              \le 2^{p/2}\exp(O(\log^2(2n))).       \tag{6}
$$
Equivalently, use the bound on finite averages and weak compactness for the integral. If the rational expressions are filled in at removable singularities for individual values of $r$, the integrands are still measurable, for instance by limits from nearby $c$.

To define a test $\widetilde F$ on the whole plane, replace the logs in $F$ by $V$ and $Q$ by a smooth bounded clipping of $Q$ that agrees with it for $|Q|\le3$ and is zero for $|Q|\ge4$. Also cut off the exponential as a function of its complex argument $u$ to agree with $\exp u$ for $\Re u\le C_3\epsilon_\delta n$ and vanish for $\Re u\ge C_3\epsilon_\delta n+1$, with a fixed smooth transition. Its value and derivative are bounded by $\exp(C_3\epsilon_\delta n+O(1))$. By the exterior maximum principle
$$
              |Q(c)|\le 2\exp((\deg Q)G(c)),
$$
so $|Q|\le3$ on both supports for large $n$. Thus (1), (4) and the exponential log comparison show that for sufficiently large absolute $C_3$ these outer clippings are inactive on the good sets. In particular, on $\nu_n$, $\nu_{n+1}$ and $\mu_s$ alike, with small enough $\epsilon_\delta$,
$$
 \|F-\widetilde F\|_2\le C e^{-c n},\qquad
          \|F\|_\infty+\|\widetilde F\|_\infty
                                  \le C\exp(C\epsilon_\delta n).
                                                                    \tag{7}
$$
The norms here are for the indicated probabilities. We used the uniform bounds also on the exceptional sets to pass to the mean square.

For $\widetilde F$ alone and for $\widetilde F\,\overline{\widetilde H}$ the global Dirichlet norm is at most
$$
       (2^{p/2}+2^{(1-\delta)n/2})
                              \exp(C\epsilon_\delta n+o(n)),        \tag{8}
$$
by (6) and rational change of variables for the clipped polynomials. This is uniform since only the sum of absolute exponents enters the derivative estimate.

The atom smoothing in CenterMeans §2 is valid here. On disks of radius $e^{-A n}$ about the centers, for large fixed $A$, the reciprocal-sum expressions through $p$ and their first derivatives in $c$ cost $\exp(O(n))$ by the recursions and lower bounds there. By $G(c)\le C\sqrt{\operatorname{dist}(c,M)}$ near $M$ and the polynomial maximum bound above, Cauchy gives $|Q'|\le C(1+\deg Q)^2$ on the tiny disks, using radii comparable to $(1+\deg Q)^{-2}$. Hence all the local Lipschitz constants are at most $e^{O(n)}$ with the implied coefficient fixed before choosing $A$. Increasing $A$ gives exponentially accurate unsmoothing.

The discrepancy against $\mu_s$ therefore costs (8) times $C\sqrt n\,2^{-n/2}$ up to an exponentially small additive term. By (7) and a sufficiently small $\epsilon_\delta$ we obtain
$$
    \mathbb E_j F(b)\overline{H(b)}
       =\int F(c)\overline{H(c)}\,d\mu_s(c)
                         +O_\delta(e^{-c_\delta n}),\quad j=n,n+1. \tag{9}
$$
In the case $H=1$ the integral equals $F_0$. Indeed $T_c(t)$ is holomorphic in escaping $c$ by locally uniform escape and is nonzero for $|t|\le1$. For the boundary of this $t$ disk use [MarkedStability (7)](MarkedStability.md#a-reciprocal-series-on-the-exterior) at small heights and the same layer argument with $|t|\le1$ at larger heights. Explicitly, on a bounded sublevel choose $l$ with $2^{-l}B_0<G(c)/2$ in that argument. If $T_c(t)=0$, iteration forces the entire mass of $Q_t$ there onto this inner sublevel, impossible since the outer open layer has positive mass. For $|c|>2$ also use $|T_c(t)-1|\le 1/(2|c|-1)<1$. Thus the normalized log, defined by integrating the logarithmic derivative from zero, is holomorphic in the exterior. The integral is the Laurent mean at infinity.

## 4. Retaining a conjugated test

The cost of the negative Fourier tail cannot be inferred just from holomorphicity at infinity. We use the energy of the **clipped** function in the exterior of the chosen circle. Write $f(\theta)=F(\Psi(e^{s+i\theta}))$ and $\tilde f$ for the corresponding $\widetilde F$. Conformal change of variables and the Dirichlet principle give
$$
       \sum_{j\in\mathbb Z}|j|\,|\widehat{\tilde f}(j)|^2
                    \le \frac1{2\pi}
                    \int_{\mathbb C}|\nabla\widetilde F|^2\,dA.   \tag{10}
$$
Indeed the harmonic extension of the boundary data to the exterior disk has no more energy than $\widetilde F\circ\Psi$ there. Its modes have radial factors $(e^s/|w|)^{|j|}$, giving the left side by integration. One can first invert the disk and use continuous smooth approximation in the Dirichlet norm.

By (7)–(8) and (10), the $L^2$ norm of the tail $|j|>J$ of $f$ costs at most
$$
     C e^{-cn}+ C J^{-1/2} 2^{(1-\delta)n/2}
                                      \exp(C\epsilon_\delta n+o(n)).
$$
This is exponentially small, even multiplied by the norm of the other test, for $\epsilon_\delta$ small. The use of $p=\lfloor n/2\rfloor$ works here since $\delta\le1/2$.

The true Fourier coefficients are $F_j e^{sj}$. Thus Parseval on the right of (9) gives the sum in (2) with an extra factor $e^{2sj}$ at each index. We can replace these factors by one with total cost
$$
               O(sJ)\|f\|_2\|H\|_{L^2(\mu_s)}
                           \le C 2^{-\delta n/2} e^{C\epsilon_\delta n}
$$
by (7). This proves the second estimate in (2), and works for any truncation index between $J/2$ and $2J$.

## 5. Longer truncations and the limiting moments

For fixed data satisfying (1) at $n$, the same conditions hold for every larger period once $n$ is sufficiently large, since $n/\log^j(2n)$ is then increasing for $j=2,3$. The two comparisons in (9) bound the consecutive differences of the mixed means by an exponentially summable tail. For any integer $J'\ge J$, choose $n'\ge n$ so $J'$ lies between $\lfloor2^{(1-\delta/2)n'}\rfloor$ and twice that value. Such a choice exists by the consecutive ratio for large $n$. Use §4 there and telescope back to $n$. This proves the assertion about all larger truncations. For any fixed tests the coefficient lists are square summable, since the diagonal case $F=H$ gives bounded partial sums by the same argument. Thus all limiting mixed moments for these tests equal the full square-summable pairings.

## 6. A uniform tail for the whole log

Let $Y_b=\sup_{|t|\le1}|L_b(t)|$. There are constants $c,C>0$ independent of the period such that
$$
         \mathbb P_n(Y_b>R)\le C\exp(-c e^{c R^{1/3}}),\qquad
         \mathbb P_n\Big(\sup_{|t|\le1}|\Re L_b(t)|>R\Big)
                              \le C\exp(-c e^{c \sqrt R}).         \tag{11}
$$

To see this take a real test $h$ bounded by one with Lipschitz constant at most one. The derivative of the log at a center has modulus $\le C n^{12}$ on the closed disk by factoring its polynomial and using the zero exclusion of [OrbitSpectrum](OrbitSpectrum.md). The maximum over a mesh of $\lceil e^{\eta n}\rceil$ equally spaced boundary points therefore suffices up to $O(n^{12}e^{-\eta n})$, also for absolute real parts by the harmonic maximum principle. Apply $h$ to the maximum of $|V(c,t)|$ on this mesh, or of $|\Re V(c,t)|$. On good centers the result agrees with the desired test to exponentially small error. The exception costs only its probability. The Dirichlet norm is bounded by the sum over the mesh in (6), by Lipschitz composition and the finite maximum rule. For small fixed $\eta>0$, the comparison with $\mu_s$ on both center lists therefore gives
$$
              |\mathbb E_n h(Y_b)-\mathbb E_{n+1}h(Y_b)|
                         \le C e^{-c n},
$$
and likewise for the real-part supremum.

Take $h$ to rise linearly from zero to one between $R-1$ and $R$. By (4), for large $R$ the first test vanishes for all periods up to $\lfloor e^{c_0 R^{1/3}}\rfloor$ and the second up to $\lfloor e^{c_0\sqrt R}\rfloor$, with $c_0$ sufficiently small. Telescoping gives (11). In particular every fixed positive moment of each of $\sup|T_b|$ and $\sup|1/T_b|$ on the closed disk is bounded uniformly in $n$.

## 7. The evaluation beyond the test disk

Here is how close the test family gets to the area weight. For $n\ge2$ define two polynomials in $t$,
$$
 \begin{aligned}
    C_n(t)&=\mathbb E_n |b|^2 T_b(t)/T_b(1),\\
    P_J(t)&=\sum_{j=-J}^1
       \overline{[w^j]\Psi(w)}\,
       [w^j]\left(\Psi(w) T_{\Psi(w)}(t)/T_{\Psi(w)}(1)\right).
 \end{aligned}
$$
By (2), $\sup_{|t|\le1}|C_n(t)-P_J(t)|\le C e^{-c n}$, for example with $\delta=1/2$. Every Laurent coefficient in $P_J$ is evaluated at infinity, so this is literally a polynomial even outside that disk. Yet
$$
           C_n(2)=0,\qquad P_J(2)=1-\sum_{k=1}^J k b_k^2
                                                \longrightarrow a,
                  \quad a=|M|/\pi .                                \tag{12}
$$
Indeed at a center, telescoping gives $T_b(2)=2^{n-1}z_n(b)/(bD_{n-1}(b))=0$. In the exterior the [log derivative identity](CenterResidues.md) gives
$$
             \frac{\Psi(w) T_{\Psi(w)}(2)}{T_{\Psi(w)}(1)}
                                      = w\Psi'(w),
$$
giving the second expression by the area theorem. There is no contradiction because (2) requires $|t|\le1$. Even the highest coefficient of $C_n$ illustrates the difference,
$$
                  [t^{n-1}]C_n(t)=\mathbb E_n |b|^2/z_n'(b).
$$
Exponential accuracy inside a disk with this unspecified exponent cannot be used by itself to extrapolate through the factor $2^{n-1}$. Evaluating the sharp change in (12) independently of the exterior area series remains open.
