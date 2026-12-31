# When replacing rational turns by angular averages loses the area

31 December 2026. Informal. Use $dm=dA/\pi$, $a=m(M)$, $f_c(z)=z^2+c$ and $x_j=f_c^j(0)$. For a period-$p$ attracting component $U$, write $g_U$ for its inverse multiplier chart, $b_U=g_U(0)$ and $s_U=|g_U'(0)|$. For each primitive root $\zeta$ of order $q>1$ write $V$ for the direct child of $U$ at
$$
        c_V=g_V(1)=g_U(\zeta),\qquad n=pq,\qquad
        g'_V(1)=-\zeta g'_U(\zeta)/q^2 .
$$
We use [UniformContacts](UniformContacts.md), in particular $\sup|g'_U|\lesssim s_U$ on a common enlarged disk and $\sum_U s_U^2\le a$. Let $z(v)$ be the phase of the parent cycle with $z(0)=0$. Define
$$
 T_{U,q}(v)=1-\frac{x_{pq}(g_U(v))}{z(v)}
     =\prod_{j=0}^{pq-1}(f_{g_U(v)}^j(z(v))+x_j(g_U(v))).          \tag{1}
$$
This follows by factoring the difference of the two iterates. The apparent singularity at zero is removable.

For **each denominator tending to infinity**, with $\varphi$ Euler's totient,
$$
 \boxed{\displaystyle
 -\frac{q^2}{\varphi(q)}
       \sum_U\sum_{\operatorname{ord}\zeta=q}
       (\bar c_V-\bar b_U)g'_V(1)T_{U,q}(\zeta)\longrightarrow a .}   \tag{2}
$$
Yet replacing the primitive-root averages in (2) by angular averages gives
$$
 \boxed{\displaystyle
 \sum_U \int_0^1 \overline{(g_U(v)-b_U)}\,v g'_U(v) T_{U,q}(v)\,dt
                 \longrightarrow 0,\qquad v=e^{2\pi i t}.}         \tag{3}
$$
The sampling error is the **entire** normalized area. We also give a positive replacement theorem for a common observation over a band of child periods in §4, and a consequence for the dynamical area pairing in §5.

## 1. The sampled product

The simple phase $z(v)$ continues throughout the open disk and locally across each turn different from 1. Put $R=x_{pq}/z$ in this coordinate. We claim a uniform bound
$$
                   |R(\zeta)|\le C                                 \tag{4}
$$
even when $|z(\zeta)|$ is tiny. Continue the parent phase to a cap $|w-1|<d$ in the child chart as in [CriticalRepeats §2](CriticalRepeats.md). It avoids parent multiplier 1 by $|1-\zeta|\ge4/q$. Continue also through $|w|<1$. The old period-$p$ roots are repelling and simple there, so the continuations agree. Call the phase $Z(w)$.

On this disk with its cap, $Z(w)$ cannot vanish and $x_n(g_V(w))/Z(w)$ omits both $1$ and $-1$. A hit or a zero denominator gives a finite critical orbit with at most $n+p+1$ positive images. In the child interior the only possible finite orbit is at the center, where the critical orbit has exact period $n>p$, so such a hit is impossible. At $w=1$ use parabolicity. On the rest of the cap [PhaseCusps (2)](PhaseCusps.md) applied to the child of period $n$ excludes such a collision after decreasing $d$ by an absolute factor. The ratio vanishes at the child center, so Schwarz–Pick into $\mathbb C\setminus\{1,-1\}$ gives (4) on the fixed disk-plus-cap domain.

At a fixed parent, for any primitive turns tending to an irrational turn, the centers of the corresponding children approach its nonparabolic boundary parameter. By [CriticalRepeats (5)](CriticalRepeats.md), $x_{pq}(c_V)\to0$. The parent phase has nonzero limit. Thus $T_{U,q}(\zeta)\to1$ along all such sequences.

The primitive turns of order $q$ equidistribute as $q\to\infty$, by the Ramanujan sum formula at every fixed nonzero frequency. Together with (4) this implies
$$
       \frac1{\varphi(q)}\sum_{\operatorname{ord}\zeta=q}
                            |T_{U,q}(\zeta)-1|\longrightarrow0 .
$$
Indeed for any fixed positive threshold the closed set of subsequential limit points of bad samples contains only rational turns. It has measure zero. Cover this compact set by finitely many arcs of arbitrarily small total length. All bad samples eventually lie in the cover.

## 2. The two limits

At fixed $U$, the term in (2) tends by §1 and equidistribution to
$$
 \int_0^1\overline{(g_U(v)-b_U)}\,v g'_U(v)\,dt
       =\frac1{2\pi i}\oint_{\partial U}(\bar c-\bar b_U)\,dc=m(U).
$$
The uniform summable majorant $C s_U^2$ follows from (4) and the contact derivative. The [joint exceptional-set theorem](swarm/exceptional/ZeroExceptional.lean) now gives (2). One may replace $b_U$ by the arithmetic mean of the same parent's order-$q$ roots. The difference tends to zero for each parent by equidistribution, and is $O(s_U)$.

For (3), in the open parent disk $z$ has a simple zero at 0 by the multiplier product. In (1) the factors at $j=0,p,\ldots,(q-1)p$ vanish there, so $T_{U,q}=O(v^q)$. In fact
$$
         [v^q]T_{U,q}=\frac12 .
$$
Divide (1) by $v^q$ using $v=\prod_{i=0}^{p-1}2f^i(z)$. At zero all normalized factors tend to one except at $j=0$, which gives $1/2$. For each positive multiple of $p$ this uses the vanishing just proved with that shorter length.

The ratio $R$ has $R(0)=1$ and omits $0,-1$ in the parent disk, since a hit off zero forces a finite critical orbit in the component away from its center. Lift it to the universal disk of $\mathbb C\setminus\{0,-1\}$ with the lift zero at 0. This lift has order at least $q$ by (1). Schwarz's lemma followed by the fixed covering map gives
$$
          |T_{U,q}(v)|\lesssim_r r^q\qquad(|v|=r<1).               \tag{5}
$$
Reflect the first factor of (3) as $\overline{g_U(1/\bar v)-b_U}$ and move the contour to a fixed circle $r<1$ within its annulus. For each $U,q$ radial passage is valid since the phases stay bounded away from zero near 1, a parabolic parameter. The integral is $O_r(s_U^2r^q)$ by (5). This proves (3) with exponential decay. The constant term $\bar b_U$ in the continuous version integrates to zero component by component by holomorphy. Discarding that term in the **discrete** sum would require an additional argument.

## 3. A band of child periods

Let $\sum_X$ mean summation over all direct children of all parents with $X<n\le2X$. Write
$$
               K=\frac{\log 2}{\zeta_{\mathrm R}(2)},\qquad
               d_V=-(\bar c_V-\bar b_U)g'_V(1).
$$
Then (2) also gives $\sum_X d_V T_{U,q}(\zeta)\to Ka$. Indeed at fixed $U$ the sum of coefficients $\varphi(q)/q^2$ over $Q<q\le2Q$, $Q=X/p$, tends to $K$ by Möbius inversion. It is uniformly bounded for all $Q$ with $q>1$. Again $\sum_X |d_V|$ is bounded by $C\sum_U s_U^2$.

For comparison let $P$ be a fixed polynomial and choose arbitrary integers $N_V\ge1$. Put
$$
  Y_V(w)=\frac1{nN_V}\sum_{j=0}^{nN_V-1}P(x_j(g_V(w))),\quad
  S_U(c)=\frac1p\sum_{i=0}^{p-1}P(Z_i(c)),
$$
where $Z_i$ are the parent cycle. Then for arbitrary $|w_V|\le1$,
$$
                 \sum_X d_V Y_V(w_V)
                     \longrightarrow K\sum_U\int_U S_U(c)\,dm(c).   \tag{6}
$$
Indeed [NeutralMeans](NeutralMeans.md) gives $Y_V(w_V)-S_U(c_V)\to0$ uniformly as $n\to\infty$. At the root $w_V=1$ the total absolute weighted error is $O_P(\sqrt{\log\log(16X)/X})$ by its rate. Equidistribution and Green give the result since $S_U$ is bounded and analytic.

For the next argument we also record how to handle **individual** marks through any fixed multiple of $n$. Spread the weight $q^{-2}$ of each fraction uniformly on an interval of radius $1/Q^2$ about its turn. The total density is bounded by separation of distinct reduced fractions by $1/(4Q^2)$. At each fixed irrational turn the largest difference between the child and parent marks on covering intervals tends to zero by [CriticalRepeats (4)](CriticalRepeats.md). Bounded convergence and the summable majorant over parents now allow replacing the samples by these local averages with error tending to zero.

## 4. A common observation may be averaged

Use one depth $j_X\le BX$ for all children, and at each parent use the same bounded observation
$Y_{U,X}(c)=F_{U,X}((x_l(c))_{0\le l\le j_X})$ for every turn in the band. Require uniform boundedness and a common modulus of continuity for the maximum norm on these segments. Then
$$
 \sum_X d_V Y_{U,X}(g_V(w_V))
  -K\sum_U\frac1{2\pi i}\oint_{\partial U}
                     (\bar c-\bar b_U)Y_{U,X}(c)\,dc\to0.             \tag{7}
$$
For a holomorphic observation such as $x_{j_X}$ the contour gives the ordinary component area integral of that observation. Conjugates are allowed in (7) itself.

Here are details of the additional discrepancy estimate. Write
$\nu_Q=\sum_{Q<q\le2Q}q^{-2}\sum_{(a,q)=1}\delta_{a/q}$ on the circle, with one representative of each reduced residue. For $0<s<1$, $L\ge1$ and $Q\ge1$,
$$
       \sum_{k=1}^L |\widehat\nu_Q(k)|^2
                   \lesssim_s L/Q^2+(L/Q^2)^s .                    \tag{8}
$$
Indeed $\widehat\nu_Q(k)=\sum_{d\mid k}b_d$ with $b_d=d\sum_{Q<q\le2Q,\ d\mid q}\mu(q/d)/q^2=O(1/Q)$ supported on $d\le2Q$. In the square replace the counts of common multiples by $L/\operatorname{lcm}(d,e)$. The main term equals $L\sum_{Q<q\le2Q}\varphi(q)/q^4$ by the mean over an exact common period of the distinct exponentials. The error is bounded by
$$
    C Q^{-2} L^s\sum_{d,e\le2Q}\operatorname{lcm}(d,e)^{-s}
       \lesssim_s (L/Q^2)^s
$$
by writing $d=gu,e=gv$ with $g$ the gcd and summing $g^{-s}(Q/g)^{2-2s}$.

Convolve with a smooth probability bump of radius $A/Q^2$ for fixed large $A$. By Parseval, (8) on successive doublings and rapid Fourier decay, the squared $L^2$ distance of the density from its mass is $O_s(A^{-s})$ for $Q\to\infty$. The mass tends to $K$. For fixed $A$ the density is uniformly bounded by separation. The same argument as in §3 now permits replacing the child observation by the moving parent observation at every turn of the bump with integrated error tending to zero. The factor $\overline{(g_U(v)-b_U)}\,v g_U'(v)$ is continuous as well. Use the $L^2$ estimate, then send $A$ to infinity and use domination over parents. This proves (7). In (2) the time $pq$ depends on the sampled denominator, so this argument does not apply to it.

## 5. A centered dynamical area pairing across all parents

Use the [dynamical exterior expansion](ResidualEnergy.md),
$F_N=(\sqrt j\,\beta_j)_{1\le j\le N}$ padded by zeros in $\ell^2$,
$R_N=1-\|F_N\|^2$ and $\kappa(c)=m(K_c)=1-\|F_\infty(c)\|^2$ for $c\in M$. Let $N_V\to\infty$ with $n$, $N_V\le\exp(Bn)$ for any fixed finite $B$, and choose **any** $|w_V|\le1$. Then
$$
 \sum_X\frac{d_V}{|c_V|^2}R_{N_V}(g_V(w_V))
 \longrightarrow K\sum_U\frac1{2\pi i}
            \oint_{\partial U}\frac{\bar c-\bar b_U}{|c|^2}
                                          \kappa(c)\,dc.            \tag{9}
$$
All roots are bounded away from zero since zero is interior to the main component. This is a centered version of the pairing with $dc/c$.

For completeness, as in [WakeCutoff](WakeCutoff.md), the vector $F_\infty\circ g_U$ is bounded by one and has strong nontangential boundary limits equal to $F_\infty(g_U(v))$ almost everywhere. Indeed use the Poisson integral of the bounded measurable vector of boundary values, first coordinatewise then Lebesgue differentiation in norm.

Fix an admissible turn $v$ and a window $|\zeta-v|\le A/Q^2$, $Q<q\le2Q$. In the rectangles of [CriticalRepeats §1](CriticalRepeats.md) the vector $F_{N_V}\circ g_U$ is uniformly bounded after decreasing the imaginary margin in terms of $B$. Apply Bernstein–Walsh to unit scalar projections of degree at most $N_V$, using WeakEscape to ensure $N_VG\le1$. This also works on a common enlarged child disk. In the part of the rectangle mapping strictly inside the parent disk, nontangential approach and the increasing cutoffs give norm convergence to $F_\infty(g_U(v))$. It extends on compact subsets of the whole rectangle, then via the child cap to the closed child disk. For either step if norm convergence failed, choose unit linear functionals witnessing the failure on the differences and apply scalar normality and the identity theorem.

Now spread the samples as in §4. At almost every fixed turn the vector errors tend to zero uniformly over the covering samples, even with different cutoffs and $w_V$. Use the smoothed density estimate against the bounded measurable limiting integrand, then the majorant $C s_U^2$ over parents. This gives (9). The same proof works for bounded uniformly continuous functions of the vector.

Neither (9) nor (2) removes the parent subtraction in the discrete sum. The estimates do not justify discarding the tail beyond every fixed exponential cutoff at arbitrary points of the closed child. They give no finite evaluation of $a$.
