# Ordinary convergence for the moving-mark series

Informal proof for review, December 29, 2026. We prove a uniform limit for **sharp cutoffs** in the rational rows of [MarkContact](MarkContact.md). For $0\le\alpha\le A$ with $A$ any finite constant, including the endpoint zero,
$$
        \boxed{\displaystyle \sum_{j\ge0}\Lambda_j(\alpha)=L_1(\alpha)
                     \quad\text{uniformly on }[0,A].}              \tag{1}
$$
Here $L_1(\alpha)=\int_M\int_{K_c}\alpha |z-c|^{2\alpha-2}dm_z\,dm_c$ at $\alpha>0$, $dm=dA_{\rm plane}/\pi$, and $L_1(0)=a=m(M)$. In particular,
$$
      \lim_{\alpha\downarrow0}\sup_{N\ge0}
         \left|\sum_{j=0}^N\left(\Lambda_j(\alpha)
                                  -(1-j)C_j^2\right)\right|=0.       \tag{2}
$$
We can also choose the worst subinterval in every dyadic block and sum the absolute errors over blocks. The proof controls the change from a column cutoff to a row cutoff. A strict power gain comes from integral means on two different planes. The unknown is still the sum of the $(1-j)C_j^2$.

## 1. Quantities to compare

Write $J=j-1$ and use $A_{jL},p_L,V,C$ from [MarkContact §§1–2](MarkContact.md#2-two-area-calculations). At $\alpha>0$ put
$$
 \begin{aligned}
    t_{jL}&=\frac{L-\alpha}{\alpha(L+1-j)}A_{jL}^2,\qquad
          e_{jL}=\frac{L|A_{jL}|^2}{\alpha(j+1)}
                          &&(L\ge1),\\
    Z_j&=\Lambda_j-(1-j)C_j^2=-\sum_{L\ge1}t_{jL},\qquad
    c_L=\sum_{j\ge0}t_{jL}=(L/\alpha-1)\int_M |p_L|^2\,dm .
 \end{aligned}                                                       \tag{3}
$$
The entry with $j=L+1$ is zero. At $\alpha=0$ put $Z_j,t_{jL},c_L=0$. We use the opposite sign to $z_{jL}$ in MarkContact. At every positive exponent the columns in (3) are absolutely convergent by Green's formula and the finite number of modes on one side of $j=L+1$. The same is true of the individual rows by §2 of that note. Moreover $\sum_{L\ge1} c_L=a-L_1(\alpha)$, using the Green identity there at the limiting dynamic radius as in §9. For $\alpha\ge1$ keep the finitely many exceptional columns $L\le\alpha$ separate.

The difference between the two cutoffs satisfies
$$
 \left|\sum_{j\le N}Z_j+\sum_{L+1\le N}c_L\right|
 \le \sum_{\min(j,L+1)\le N<\max(j,L+1)}|t_{jL}|.                    \tag{4}
$$
For $0<\alpha\le1$ there is equality, since crossing contributions have one sign. We prove that the right side tends to zero as $N\to\infty$ uniformly on $[0,A]$.

The two vectors
$$
          \left(\sum_{L\ge1} e_{jL}\right)_{j\ge0},
                            \qquad(c_L)_{L\ge1}                     \tag{5}
$$
extend continuously to $[0,A]$ in $\ell^1$, the first using the limit in [MarkContact (23)](MarkContact.md). To check the first assertion for exponents above zero it suffices by positivity to check continuity of each row and of the total. For the total use $Y_s(t)=T_{\Psi(1/s)}(st)$ from that proof. On $|t|<1$ one has $|Y_s|\le4$ by the normalized exterior map $uY_s(1/u)$ omitting zero and the disk growth theorem applied to $t/Y_s(t)$. On a compact interval of positive exponents the normalized squared derivative of $Y_s^\alpha$ is dominated by a constant times that at a fixed smaller positive exponent below one. Thus the Dirichlet integral proves continuity. Individual rows are continuous by the explicit polynomial formula times $(1-t)^\alpha$. For the second assertion each $c_L$ is continuous through zero because $p_L=O_L(\alpha)$ for $L\ge1$ on bounded sets. The total is continuous since $L_1$ is continuous, at zero using [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Apart from $L\le A$ the signs agree, proving the assertion.

Fix a sufficiently small constant $c_0>0$. On the far range $|L+1-j|\ge c_0(j+1)$,
$$
            |t_{jL}|\le (1+A)\frac{j+1}{|L+1-j|} e_{jL}.           \tag{6}
$$
The full array there is continuous in $\ell^1$ including at zero. Indeed (5) gives uniformly small tails at large $j$, and the ratio in (6) tends to zero as $L\to\infty$ at each of the remaining finitely many $j$. The contribution of far crossings therefore tends uniformly to zero in (4). We still have to treat near crossings, whose ratio in (6) can be as large as $j+1$.

## 2. Two-scale estimates for all sharp cuts

Write $\mathcal U(\beta)$ for the uniform statement
$$
  \int_{0}^{2\pi}|F'(re^{i\theta})|\,\frac{d\theta}{2\pi}
    \le C(1-r)^{-\beta}\operatorname{diam} F(\mathbb D)
       \quad(1/2<r<1)                                              \tag{7}
$$
for all bounded univalent functions. The argument below uses (7) for $\beta<1/4$ in the parameter plane, and only $\beta=1/4$ in the dynamical plane. The uniform version of [BIPS §§2–3](https://arxiv.org/pdf/2610.23853v2#page=12) is proved in [PositiveMeans (2)](PositiveMeans.md). Uniformity matters because the charts vary with both indices. Write $\beta_p,\beta_d$ for the two exponents and take $0<\beta_p<1/4$, $\beta_d=1/4$.

For large integers $N$, $m_0\le m\le N/m_0$ with $m_0$ a sufficiently large fixed number, set $X=N/m$, $b=1+\log X$. Use boundary coordinates $z=e^{-u+i\theta}$ at $u=1/N$, and cells $I$ of lengths between $1/(2m)$ and $1/m$ with centers $\theta_I$. In these coordinates write
$$
  T_I=\{|\,\theta-\theta_I\,|<4/m,\ 1/(2N)<u<4/m\},
$$
and use enlarged tents $T_I^+$ with constants $8,1/4$ replacing $4,1/2$. They have bounded overlap. For a holomorphic function $f$ on the enlarged tent,
$$
   (\operatorname{osc}_{T_I} f)^2
        \le C b\int_{T_I^+}|f'|^2\,dm_z .                            \tag{8}
$$
For each point go up the vertical line in logarithmic coordinates through successive dyadic heights to $u=2/m$ (or back down by a bounded distance from larger heights), then traverse horizontally to the cell center. On each of $O(b)$ steps the oscillation is bounded by the square root of the derivative energy on an enlarged disk by submean. Use a fixed finite subdivision of each step so the disks stay in $T_I^+$ and have bounded overlap along the path, and apply Cauchy–Schwarz. Conformal change of coordinates preserves the energy. This proves (8) without controlling the geometry of the image.

For $f$ univalent on $T_I$, (7) yields the line estimate
$$
       \int_I |f'(e^{-1/N+i\theta})|\,d\theta
                     \le C X^\beta\operatorname{osc}_{T_I} f.       \tag{9}
$$
Use the fixed right half-disk in the variable $v=m(u-1/(2N)-i(\theta-\theta_I))$ of radius two and its Riemann map. The line is at distance $1/(2X)$ from the straight edge and the relevant angular segment is strictly inside that edge. Apply submean on disks of comparable radius, integrate along the segment, and pull the resulting strip to an annulus of thickness comparable with $1/X$. This gives (9), since all chart factors are bounded above and below near the compact subedge.

For any function $H$ on the fine circle and any frequency window $J$ of length $O(m)$,
$$
       \sum_{k\in J}|\widehat H(k)|^2
              \le C m\sum_I\left(\int_I |H|\right)^2 .             \tag{10}
$$
This follows by a nonnegative smooth cutoff majorizing the frequency window, with inverse kernel bounded by $C m/(1+m\operatorname{dist}(\theta,0))^2$ by two finite differences. The kernel between cells, divided by $m$, has bounded row sums.


### 2.1. A uniform dynamic window

At fixed $|s|=e^{-1/N}$ put $c=\Psi(1/s)$, $Y(z)=Y_s(z)=z h(z)$ with $h(z)=s(Z_c(1/(sz))-c)$. The map $h$ is univalent and nonzero on the punctured disk. It has a pole at zero and its modulus is bounded above absolutely on the near-boundary tents. This follows directly by scaling the exterior area theorem or the escape bound in [MarkContact](MarkContact.md) §6. In particular
$$
       \sum_I E_I\le C\alpha,\qquad
       E_I=\int_{T_I^+}\alpha^2|h|^{2\alpha-2}|h'|^2\,dm_z,           \tag{11}
$$
by bounded overlap and injectivity, integrating the weight on a fixed target disk. The fractional power of $h$ is used only on individual tents and the modulus of its derivative is branch independent for real $\alpha$.

Use $\mathcal U(\beta_d)$ in (9) for a holomorphic branch of $\log h$, univalent on each tent. Its oscillation on $T_I$ is $O(b)$ by the quarter theorem and omission of zero, which give $|h'/h|\lesssim1/u$. More precisely,
$$
         \alpha\sup_{T_I}|h|^\alpha\,
                        \operatorname{osc}_{T_I}\log h
                    \le C b^{3/2}\sqrt{E_I}.                        \tag{12}
$$
If the logarithmic oscillation is at most $1/(1+A)$, choose two points nearly realizing this oscillation and use $|e^v-1|\gtrsim |v|$ for $|v|\le1$ on their logarithmic difference times $\alpha$. This bounds the left side by a constant times the oscillation of $h^\alpha$, controlled by (8). Otherwise start at a point near the largest modulus. There is a point with logarithmic distance at least $1/(3+3A)$ from it. Follow a path in the tent until that distance first equals $1/(3+3A)$. The same exponential estimate bounds $\alpha\sup|h|^\alpha$ by $C\operatorname{osc}_{T_I}h^\alpha$. Now use the $O(b)$ bound for the remaining factor. Constants may depend on $A$. Thus (12) works also when the logarithmic image winds.

From $z(Y^\alpha)'=\alpha Y^\alpha(1+z h'/h)$, (9), (11), (12) and (10), for frequencies $L\asymp N$, $|L-N|\le C m$,
$$
 \begin{aligned}
 \sum_L L^2|[z^L]Y^\alpha|^2
   &\lesssim m\sum_I
          \left(\frac{\alpha}{m}+ X^{\beta_d} b^{3/2}\sqrt{E_I}\right)^2\\
   &\lesssim \alpha m X^{2\beta_d} b^3 .
 \end{aligned}                                                       \tag{13}
$$
The fine-circle weights $e^{-L/N}$ cost at most a fixed factor. Crucially this is uniform in the moving parameter $s$.


### 2.2. A parameter window and the gain in relative width

Apply (10) again, now to $V(s)[z^L]Y_s(z)^\alpha$ on $|s|=e^{-1/N}$ and $j$ in the parameter window $|j-N|\le C m$. Sum over the dynamic window of (13), using Minkowski to take the $\ell^2_L$ norm inside each integral of absolute values. By (13), dropping fixed fine-circle factors on both windows,
$$
 \sum_{\substack{|j-N|\le Cm\\|L-N|\le Cm}}
                  |A_{jL}|^2
        \lesssim \frac{\alpha m}{N^2} X^{2\beta_d}b^3
                        \cdot m\sum_I\left(\int_I |V(s)|\right)^2 .
$$
Here and below the windows may be intersected with $N/2\le j,L\le 2N$. For $P(s)=\Psi(1/s)$ one has $|V(s)|=|s|^2|P'(s)|$. Use (9) with $\beta_p$ on each parameter tent for $P$, then (8). Write
$$
       \mathcal A(N,m)=
         \int_{1/(4N)\le-\log|s|\le8/m}|V(s)|^2\,dm_s .
$$
As $m\ge m_0$ the factors of $|s|$ cost only a uniform constant. The resulting estimate is
$$
 \boxed{\displaystyle
    \sum_{\substack{|j-N|\le Cm,\ |L-N|\le Cm\\N/2\le j,L\le2N}} e_{jL}
       \lesssim_C X^{-1-\gamma} b^4\,\mathcal A(N,m),
       \qquad \gamma=1-2\beta_p-2\beta_d>0 .}                       \tag{14}
$$
Both applications of (9) concern bounded univalent functions on each local disk after subtracting a constant. The bound is uniform for $0<\alpha\le A$.


## 3. Convergence at the actual boundary

Take any near crossing of $N$ in (4). Choose $m_0$ a sufficiently large power of two. At large $N$, set $m$ to the smallest power of two above or equal to $|L+1-j|$ and at least $m_0$. Choose $c_0$ in §1 sufficiently small. Then $N/2\le j,L\le2N$, $m\le N/m_0$ and the crossing fits both windows in (14). On this part $|t_{jL}|\le C_A X e_{jL}$ allowing dependence on $m_0$ for the first block. Thus the sum of the absolute near crossings is bounded by
$$
       C_A\sum_{\substack{m_0\le m\le N/m_0\\m\ {\rm dyadic}}}
         (m/N)^\gamma(1+\log(N/m))^4\mathcal A(N,m).                 \tag{15}
$$
This tends to zero uniformly in the exponent. In fact all $\mathcal A$ are bounded by the disk area integral of $|V|^2$. The terms at arbitrarily large $X=N/m$ are uniformly summable by geometric decay. For $X$ in a bounded interval the integration regions shrink to the rim, so the remaining terms tend to zero by absolute continuity of the integral.

Combining with (4)–(6) proves (1). Uniform convergence and continuity of each row at zero prove (2). The crossing estimate handles the order of summation without assuming absolute convergence of the double series.

## 4. Simultaneous control of sharp intervals

For $p>1/\gamma$ define
$$
       D_q(Z)=\sup_{\mathcal I}
          \left(\sum_{I\in\mathcal I}
                    \left|\sum_{j\in I}Z_j\right|^p\right)^{1/p}.
$$
The supremum is over families of disjoint integer intervals inside $[2^q,2^{q+1})$. The vector $Z(\alpha)$ from (3) is continuous on $[0,A]$ in the norm
$$
                       |Z_0|+\sum_{q\ge0} D_q(Z).                   \tag{16}
$$
In particular the sum over dyadic scales of the largest absolute interval error in each scale tends to zero at $\alpha\downarrow0$.

Compare the row sum over each interval with the column sum using the same indicator on $k=L+1$. The column array in (5) and the far contributions on either side are continuous in $\ell^1$, which dominates (16). This leaves the discrepancy for near pairs.

Fix a dyadic block with $N=2^q$ large. Group the near pairs with at least one endpoint in the block by $m$ as in §3. All indices are comparable with $N$. Formula (14) works unchanged for windows of side $O(m)$ centered anywhere from $N/2$ to $3N$ with comparable frequencies, using the same fine radius $e^{-1/N}$. Indeed (10) allows any frequency center and the factors $e^{-L/N},e^{-j/N}$ stay bounded below. Decrease $c_0$ so that $m\le N/m_0$ throughout.

At a single gap size the absolute discrepancy for one interval costs at most
$$
                 C_A X^{-\gamma}b^4\mathcal A(N,m)
$$
from the windows around its endpoints. Across disjoint intervals each pair enters at most twice, and the full strip can be covered with $O(X)$ windows of side $O(m)$. Thus the sum of the absolute discrepancies costs at most $C_A X^{1-\gamma}b^4\mathcal A(N,m)$. Combining these bounds gives an $\ell^p$ cost at most
$$
                  C_A X^{1/p-\gamma}b^4\mathcal A(N,m).
$$
Sum by Minkowski. For a fixed dyadic $X$ the sum of $\mathcal A(N,N/X)$ over dyadic $N$ is bounded by $C b\int_{\mathbb D}|V|^2dm$ by radial overlap. This costs one more logarithm, so the resulting series over $X$ converges by the strict inequality on $p$. At fixed $N,m$ only finitely many near pairs occur, each continuous through zero. Thus this part too is continuous in (16), by uniform summability. The bounded initial blocks cost only finitely many near pairs.

The result also applies to $h_j(\alpha)-(1-j)C_j^2$ using $d(0)=1$ and the absolute summability of the origin terms. For the polynomial replacement $g_jN_j$ of [MarkContact §8](MarkContact.md#8-removing-every-pole-and-all-nonzero-frequencies-outside-a-thin-band), the vanishing of the norm at $\alpha\downarrow0$ follows from (24) there. The conclusions concern ordinary cutoffs for real exponents. No complex neighborhood of the endpoint is required or proved.
