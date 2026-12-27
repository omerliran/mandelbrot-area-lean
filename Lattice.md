# A uniform spectral distribution on fine masks

Informal proof, 27 December 2026. Use [Transfer](Transfer.md), [TransferPick](TransferPick.md) and [Graph](Graph.md), with $dm=dA/\pi$. Tile the plane by squares of side $1/N$. Fix $0<r<1/2$, and place a concentric disk of radius $r/N$ in each selected square. Write $K_N$ for their union. Suppose the union of the selected squares converges in area to a bounded compact $K$ with null boundary. Put $a=m(K)$ and
$$
                       f=\pi r^2,\qquad d=\min(f,1-f).
$$
For $0<\delta<1$ we have
$$
     \boxed{\quad\lim_{N\to\infty} b(N^{\delta-1}\mathbf1_{K_N})
                      = a\min(\delta/2,d).\quad}                       \tag{1}
$$
For $f\le1/2$ the same holds for every $\delta>0$. More precisely the positive measures of [TransferPick](TransferPick.md) obey
$$
  \boxed{\quad
     \left(v\mapsto-\frac{\log v}{2\log N}\right)_*
                  \mu_{\mathbf1_{K_N}}\ \longrightarrow\
       \frac a2\mathbf1_{[1-2d,1]}(x)\,dx
                     + a(f-d)\,\delta_0 .\quad}                         \tag{2}
$$
Here convergence is weak against bounded continuous functions. The interval is determined by the area fraction, and the scale of the measure by the area of the limiting region.

For the Mandelbrot instance take $P_0(c)=c$, $P_{h+1}(c)=P_h(c)^2+c$ and select a square with center $c$ exactly when $|P_{h(N)}(c)|\le2$, where $h(N)\to\infty$ arbitrarily slowly or quickly. All points of $M^\circ$ eventually belong to selected squares. Every point off $M$ is eventually outside them, by local uniform escape. The squares stay bounded, so nullity of $\partial M$ gives convergence in area. In particular $r=1/\sqrt{2\pi}$ gives a uniform distribution on the entire interval $[0,1]$, of density $|M|/(2\pi)$.

## 1. A scalar comparison in four dimensions

For an indicator transfer $t\mathbf1_E$ let $D=w-A$ in the balanced realization and take the scalars $\alpha,\beta$ and operators $U,V$ from Graph §§2–4. We can assume $\alpha=\beta$. Indeed use a realization obtained by a Gram limit of rational realizations as in Transfer §2. In finite dimension
$$
 1+\alpha=\frac{\det(DD^*+ii^*+s)}{\det(DD^*+s)}
          =\frac{\det(D^*D+jj^*+s)}{\det(D^*D+s)}=1+\beta
$$
by balance. For fixed $s>0$ both sides pass to the Gram limit by polynomial approximation of the regularized inverses on a common compact spectral interval.

Set $u(w,s)=\log(1+\alpha)$, $e=-s\partial_s u=s\operatorname{Tr}U=s\operatorname{Tr}V$. Then
$$
 \begin{aligned}
 (\partial_w\partial_{\bar w}+\partial_s s\partial_s)u&\le0,\\
 \int_{|w|\le R} u(w,s)\,dm &\le b(t\mathbf1_E)(1+\log(R^2/s))
                                               \quad(0<s\le R^2),\\
 e(w,s)&\ge \min(p,1-p)-2\sqrt{s}\,(e^{u(w,s)}-1)/t,\qquad
          p=\int_E\frac{s\,dm(z)}{(s+|z-w|^2)^2}.
 \end{aligned}                                                         \tag{3}
$$
The first and second statements are Graph (7) and (9), respectively. For the third, in Graph (5)–(6) the term $q$ bounds $\operatorname{Tr}P Q(B_\infty)P$ from above. This term can be replaced by $e$, since $Q(B_\infty)=s(V-U)$. At least one of the two denominators in the remaining angle terms is at least $t/2$. If $s=|\xi|^2$, the first line states that $u$ is superharmonic on $\{(w,\xi)\in\mathbb C^2:\xi\ne0\}$.

## 2. Lower bound on a filled grid

We first take selected squares forming a finite list of disjoint lattice blocks approaching fixed positive side lengths, with limiting union $K$ of closed squares with disjoint interiors. Put $t=N^{\delta-1}$, $s_0=N^{-2}(\log N)^2$. Then
$$
                        p(w,s_0)\longrightarrow f
$$
uniformly on compact subsets of $K^\circ$ away from the block edges. Indeed for the infinite grid each cell has the exact mean $f$. On each cell the ratio of maximum to minimum of the convolution kernel tends uniformly to one, since its logarithmic gradient is at most $2/\sqrt{s_0}$. The omitted tail past any fixed distance contributes $O(s_0)$.

Choose $0<c<\min(\delta/2,d)$ and let $K'$ be a union of smaller closed squares strictly inside the limiting blocks. Compare $u$ on $s\ge s_0$ to
$$
                     W(w,s)=c\int_{K'}\frac{dm(z)}{s+|z-w|^2}.
$$
This is harmonic in four dimensions there. We claim $u\ge W-C$ with $C$ independent of $N$. Indeed $W$ is uniformly bounded outside a fixed small neighborhood of $K'$ in the plane. Also $W$ tends to zero at infinity in four dimensions. If $u-W$ falls below the negative of that bound, it has a negative minimum on $s=s_0$ by superharmonicity, somewhere in that neighborhood. There $u\le W\le 2c\log N+O(1)$ by integration over a fixed disk. Consequently
$$
      2\sqrt{s_0}(e^u-1)/t=O((\log N) N^{2c-\delta})=o(1).
$$
At this minimum, (3) yields $-s_0\partial_s u\ge d-o(1)$, whereas the inward derivative implies $-s_0\partial_s u\le-s_0\partial_s W\le c$. This contradiction proves the claim for large $N$.

Integrating over a fixed disk containing $K'$ in its interior gives a lower bound $c\,m(K')\log(1/s_0)-O(1)$ for the integral of $u$. By (3), on exhausting the blocks and letting $c$ increase,
$$
             \liminf b(N^{\delta-1}\mathbf1_{K_N})
                              \ge a\min(\delta/2,d).                    \tag{4}
$$
This holds for any fixed $\delta>0$.

## 3. A sharp trial on one block

Take an $n$ by $n$ block with $n/N$ tending to a positive length. Translate and scale it first to the unit square. In the scaled variables the amplitude $t'=N^{\delta-1}N/n$ is bounded by a constant times $n^{\delta-1}$. Use the normal quadrature of Graph §6 at amplitude one on this unit block. On the points $a_p+i a_q+r\omega/n$ put $a_p=(p+1/2)/n$, $0\le p<n$, and use a uniform probability on both the indices and the $L$th roots of unity $\omega$, for any $L\ge3$. The coordinate multiplication matrix $M$ and vectors
$$
                         x=\sqrt{nr},\qquad y=-\sqrt{nr}\,\bar\omega
$$
give the desired transfer at amplitude one as $L\to\infty$.

Write $0<\delta<1$ and $\gamma=\delta/2$. In each grid coordinate take the orthonormal basis
$$
          c_k(p)=\sqrt{2-\mathbf1_{k=0}}\cos(\pi k a_p),
                         \qquad 0\le k<n ,
$$
and in the remaining coordinate use powers of $\omega$. Put
$$
    R_{kl}=(1+k^2+l^2)^{1/2},\qquad v_{kl}=\gamma\log(n/R_{kl}).
$$
Take the invertible diagonal operator $G$ with entries $e^{-v_{kl}}$ at frequency zero, $e^{v_{kl}}$ at frequency $-1$, and one elsewhere. The marked cost $t'(\|Gx\|^2+\|G^{-*}y\|^2)=2t'nr\,n^{-2\gamma}$ is bounded.

As in Graph §6, the angular shift contribution to the unmarked norm difference is bounded by
$$
      \frac C{n^2}\sum_{k,l} |v_{kl}|^2 e^{4|v_{kl}|}=O_\gamma(1)
$$
since $4\gamma<2$, by grouping $R_{kl}$ in dyadic intervals. For the contribution of the first coordinate let $a_{k,k+d}$ denote matrix entries of multiplication by $a_p$. Its exact cost counting both changed angular modes is
$$
       8\sum_{d\ge1}\sum_{\substack{k+d<n\\0\le l<n}}
          |a_{k,k+d}|^2\sinh^2\left(\gamma \log(R_{k+d,l}/R_{kl})\right).
                                                                         \tag{5}
$$
These entries do not overlap the changed entries of the second coordinate. The factor eight uses both orientations of the entry and the two angular modes.

The finite geometric sum gives
$$
 \frac1n\sum_p a_p\cos(\pi d a_p)=
 \begin{cases}
 0 & d\ \text{even},\\
 -\cos(\pi d/(2n))/(2n^2\sin^2(\pi d/(2n)))& d\ \text{odd}
 \end{cases}
$$
for $1\le d<2n$, by differentiating before specializing the angle. By the cosine product formula $|a_{k,k+d}|\lesssim d^{-2}$, since $2k+d$ and $2n-2k-d$ are at least $d$. For fixed odd $d$ the entries tend to $-2/(\pi^2 d^2)$ as $k$ and $n-k-d$ tend to infinity. For even $d$ they vanish. For all $d$,
$$
         \sinh(\gamma\log(R_{k+d,l}/R_{kl}))\le\gamma d/R_{kl}
$$
by convexity of $\sinh$ on the positive axis. After dividing (5) by $\gamma^2\log n$, we have a summable majorant $C/d^2$. For each fixed $d$, removing a fixed number of endpoint rows costs $o(1)$ after normalization by the summability of $(1+l^2)^{-1}$. The Taylor formula
$$
    \gamma^{-1}\sinh(\gamma\log(R_{k+d,l}/R_{kl}))
              =d k/R_{kl}^2+O_d(R_{kl}^{-2})
$$
has bounded total error after squaring and summing, since $\sum R_{kl}^{-3}$ is finite over the quadrant. Also
$$
                  \sum_{k+d<n,\,l<n} k^2/R_{kl}^4
                                 =(\pi/4)\log n+O_d(1)
$$
by comparison with the integral over unit squares using a gradient bound $O((1+k+l)^{-3})$. The angular integral of $\cos^2$ on the quadrant gives the coefficient. Consequently (5) divided by $\gamma^2\log n$ tends to
$$
                 8\cdot\frac4{\pi^4}\cdot\frac\pi4
                         \sum_{d\ge1,\ d\ \text{odd}}\frac1{d^2}
                           =\frac1\pi .
$$
The second coordinate contributes equally. The whole cost on the unit block is therefore at most $(\delta^2/(2\pi)+o(1))\log n$, uniformly in $L$.

## 4. Matching the integrated lower bound

On returning to side length $n/N$ the costs scale by $(n/N)^2$. Indeed rescale $M$ by $n/N$, translating by a scalar as needed, and rescale both marks by $\sqrt{n/N}$ for a transfer with unchanged amplitude. The extra cross term from translation vanishes by trace invariance. For a union of blocks use the direct sum and a block diagonal trial. The combined realization is minimal since the nodes are all distinct and all marked entries are nonzero. Just as in Graph (12), integrate the derivative of the optimized cost between amplitudes $N^{-1}$ and $N^{\delta-1}$. Let the quadrature size tend to infinity using positivity, pointwise convergence and Fatou. Writing $b_N(x)=b(N^{x-1}\mathbf1_{K_N})$ gives
$$
      \limsup_{N\to\infty} 2\int_0^\delta b_N(x)\,dx
                           \le a\delta^2/2 \quad(0<\delta<1).           \tag{6}
$$
For $\delta\le 2d$ the lower bound (4) attains this value after integration. By monotonicity this proves pointwise convergence to $a x/2$ throughout $0<x<2d$. Indeed bound $b_N(x)$ above by its average immediately to the right, subtracting the integrals in (6) at two points where the limits are known, and shrink the interval.

We always have $b_N(x)\le m(K_N)\to af$. For $x<1$ we also have $\limsup b_N(x)\le a(1-f)$ by subtracting the indicator of the fixed union of limiting blocks. Its own mass at the given amplitude tends to zero by continuity. The difference is supported on area tending to $a(1-f)$ in normalized units, so the metric inequality proves the assertion. This gives (1) on the rest of the range, including $\delta=2d$ if it is less than one.

For $x>1$ the limit is $af$ regardless of $f$. Here is an elementary uniform estimate, useful because $K_N$ is changing. For any fixed $E$ as in §1, put $b=b(t\mathbf1_E)$, and let $P$ be the span projection of $(z-A)^{-1}i$ on $E^\circ$. This is the analytic eigenfamily of $B=A+ij^*/t$ there. JetTrace (1) gives $m(E)\le\operatorname{Tr}[C,C^*]$ for $C=B|_P$. We have $C=PAP$ up to a finite-rank term on its space, so their self-commutators have the same trace. The block $(I-P)AP$ equals $-(I-P)ij^*P/t$ by invariance. The compression formula now gives
$$
 m(E)\le \operatorname{Tr}P[A,A^*]P
                   +\|(I-P)AP\|_F^2-\|PA(I-P)\|_F^2
                \le b+b^2/t^2 .
$$
All squares are trace class by this same formula and the finite rank of the exiting block. This proves uniform saturation for bounded areas. If $f\le1/2$, monotonicity and the left limit as $x\uparrow1$ settle $x=1$ too. For $x\le0$ the limit is zero by the right limit in (1) at zero.

For general $K$, approximate it in area by a finite union of squares with disjoint interiors and realize each by blocks converging in area to those squares, rounding inwards. The area of the symmetric difference of the two disk masks is $f$ times that of the two selected grid regions. The square roots of the two balanced masses differ by at most the square root of this normalized area, uniformly in amplitude by Transfer (1) and (5). This proves all the asserted scalar limits for general selections.

Finally let $\nu_N$ denote the measures on the left of (2). Their masses tend to $af$, and
$$
               b_N(x)=\int\frac{d\nu_N(y)}{1+N^{2(1-x-y)}}.
$$
At a continuity point of the claimed tail, use $x-\epsilon$ and $x+\epsilon$ to bound $\nu_N((1-x,\infty))$ below and above up to $O(N^{-2\epsilon})$, by inspecting the integrand on the two half-lines. Letting $\epsilon\downarrow0$ gives (2), including tightness since the limiting tails exhaust the total mass. For $f>1/2$ no convergence at the atom itself is needed for this argument.

## 5. Using any fixed shape in a cell

Instead of disks one may take the same copy in each selected cell of any fixed subset of the unit square with null boundary and area fraction $0<f<1$. The lower proof only uses that fraction. Here are the changes for the upper proof.

First take a finite union of disjoint closed disks contained in the open unit cell. Write $r_j$ for their radii, $\lambda_j$ for their centers and $r_*=\sum_j r_j$. In §3 use the within-cell probability with weights $r_j/r_*$ on the circles and equal probabilities on the $L$ phases on each one. Take $x=\sqrt{n r_*}$ and $y=-\sqrt{n r_*}\,\bar\omega$. Multiplication by $(\lambda_j+r_j\omega)/n$ supplies the within-cell part of the coordinate measured from the cell center, using centered coordinates. The angular means recover the claimed transfer and these two marks are orthogonal. Give the directions $1,\bar\omega$ the two cosine weights in §3, and give all their orthogonal complement weight one.

The center coordinate cost is unchanged. The within-cell operator is independent of the grid position, so it preserves cosine indices. On each such block its norm is $O(1/n)$. Only entries meeting one of the two changed directions contribute to the increase and their summed squares before reweighting are $O(1/n^2)$, uniformly in quadrature size. There is no changed entry common to the within-cell and center parts. The bound $O(n^{-2}\sum_{k,l} |v_{kl}|^2 e^{4|v_{kl}|})$ therefore still holds by linear cancellation as in Graph §6. This proves the same limiting formula.

Finally approximate the given shape in area by such finite unions, using disjoint interior balls covering almost all its interior by the Vitali covering theorem. The normalized area error over all cells is uniformly bounded by a constant times the per-cell area error in the unit square. Use the metric estimate of §4 and continuity in $f$. This proves the assertion. In particular half-square cells give the same uniform spectral law using only rational grid coordinates.

The formula locates an entire interval of spectral mass starting from an orbit test at one time per resolution. Its density still involves $a$, and we have no evaluation of that density from a finite expression in the permitted class.
