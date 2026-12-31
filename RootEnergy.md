# The finite part of the logarithmic root energy

Informal argument, 31 December 2026. Use $dm=dA/\pi$, $f_c(z)=z^2+c$, $H_p$ the period-$p$ attracting locus, $H[n]=\bigcup_{p\mid n}H_p$, $a_p=m(H_p)$, $d_n=m(H[n])$ and $a=m(M)=\lim_j d_{j!}$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Write $P_n(c,t)$ for the monic squarefree part in $c$ of the resultant of $f_c^n(y)-y$ and $(f_c^n)'(y)-t$ in $y$, as in [SingleTarget](SingleTarget.md). Write $x=x(t)$ for a root, $r_x=t x'(t)$ and $X(t)$ for the set of all these roots, suppressing $n$. Put
$$
           b_n(t)=\sum_{x\in X(t)}|r_x|^2 .
$$
For any fixed compact annulus $0<r\le|s|,|t|\le R<1$ and $s\ne t$,
$$
 \boxed{\displaystyle
   -\sum_{x\in X(t),\,y\in X(s)}
            r_x\overline{r_y}\log|x-y|^2
             =d_n+b_n(t)\log\frac1{|s-t|^2}+o(1).}                \tag{1}
$$
Here $r_y=sy'(s)$. The error tends to zero **uniformly in the separation**, however small. In particular
$$
 \boxed{\displaystyle
   -\sum_{\substack{x,y\in X(t)\\x\ne y}}r_x\overline{r_y}\log|x-y|^2
           -\sum_{x\in X(t)} |r_x|^2\log|x'(t)|^2=d_n+o(1).}       \tag{2}
$$
The second term identifies the correction needed when deleting the diagonal. We will recover the area without derivatives or velocity weights as well.

## 1. Strong powers at one period

The following extra estimate is useful for working with products. For a fixed least period $p$, $\rho>1$, $A\ge\rho$, on any bounded parameter disk away from the null exceptional sets of [PowerPacking](PowerPacking.md),
$$
     \boxed{\displaystyle
       \#\{C:p_C=p,\ A\le|\mu_C|<2A\}\le C_\rho A^2\log^2(2A).}   \tag{3}
$$
We count cycles once and write $\mu_C$ for their multiplier. The bound is uniform in $c$ within the disk and in $p$. This version needs only the single-period argument in the long annuli. In particular it contains no loss from encounters with other periods.

Here are the details. We can assume $A$ large, using [CyclePacking (1)](CyclePacking.md) and division by $p$ on bounded bands away from one. Work with all phases of the cycles. Use the nets and occupied pairs of [PowerPacking §3](PowerPacking.md#3-counting-over-space-and-time) with $N=p$. At a pair $(j,t_0)$ of scale $R_0=2^{-j}$ all assigned phases lie within $2R_0$ of $t_0$ and are at distance at least $R_0/2$ from the critical values of $f_c^p$. They have separation at least $\epsilon R_0/A$. Indeed an inverse branch fixing one phase has derivative of modulus at most $1/A$, is univalent on its disk of radius $R_0/2$, and its image on a small concentric disk contains the disk of radius $\epsilon R_0/A$ by quarter. Any other phase in that image would be a second fixed point of the same contracting inverse, impossible. Thus each pair holds $O(A^2)$ phases. Phases at distance larger than one from the critical values likewise cost $O(A^2)$ in total.

Use the beginning of [PowerPacking §7](PowerPacking.md#7-long-annuli-cost-only-a-logarithmic-loss) with $M=A$. For each pair choose an associated mark $v$ of the critical orbit through time $p$, within $R_0/128$ of $t_0$. Let $D$ be the largest logarithmic half-width of an annulus about $v$ of central radius $R_0$ missing the first $2p$ marks. Pairs with no repeller inside $D(v,R_0/10)$ cost $O(p)$ pairs, and the others have $D\le C A$ by the empty-annulus lemma. Here $D(v,r)$ denotes a disk. The number of pairs with $D\le S$ is $O(p(1+S))$ by the witness-net count there. These arguments do not require the condition on early marks used for comparing different periods. This handles $D<C_1\log(2A)$ at cost $O(p A^2\log(2A))$ phases.

In a dyadic range $L\le D<2L$ above this threshold set $\ell=L/(C_2\log(2A))$, with the constants from that section. Increase $C_1$ so that $\ell\ge10$. For each assigned $x$ the lift
$$
  f_c^p(H_x(u))=v+(x-v)e^u,\qquad H_x(0)=x
$$
is univalent on $|u|<\ell$ by [PowerPacking §§4 and 7](PowerPacking.md#4-a-normalized-empty-annulus). Indeed the margins apply directly since $R_0/3\le|x-v|\le2R_0$ and $f_c^p(v)$ is among the first $2p$ marks. Also $|H_x'(0)|\asymp R_0/A$. Cover the pair by $O((A/\ell)^2)$ clusters of diameter $\epsilon_0\ell R_0/A$. Take one $x$ in a cluster. For $\epsilon_0$ sufficiently small, quarter puts every phase $y$ of this cluster in $H_x(D(0,\ell/2))$. If $y=H_x(u)$, the fixed point condition gives
$$
                    e^u=(y-v)/(x-v),\qquad |\Re u|\le\log 6 .
$$
Thus all these $u$ lie in a rectangle coverable by $O(\ell)$ disks of a small fixed radius. By distortion their images have diameter smaller than $\epsilon R_0/A$ if the radius is small enough, so each holds at most one phase. The resulting cost $O(A^2/\ell)$ per pair multiplied by $O(p L)$ pairs gives $O(p A^2\log(2A))$ phases per dyadic range. There are $O(\log(2A))$ ranges. Divide by $p$ to get (3).

Consequently, with $s>2$, on a fixed parameter disk $B$,
$$
 \left\|\sum_{C:p_C=p,\ |\mu_C|\ge\rho}|\mu_C|^{-s}\right\|_{L^q(B)}
              \longrightarrow0\qquad(1\le q<\infty).              \tag{4}
$$
Indeed (3) gives a uniform summable dyadic majorant, and for almost every parameter there are only finitely many cycles in each band, by [CyclePacking §4](CyclePacking.md#4-the-tail-for-cycles) and exceptional nullity. This argument concerns one period. A whole doubling interval would need a bound on the sum over different periods.

## 2. The repelling part tends to zero in all finite means

Fix $1<\rho$ within the common multiplier sheet disk. Let $S_{p,j}$ sum $\mu_C^{-j}$ over **all repellers** of exact period $p$. On $1<|\mu_C|<\rho$ even the total count for that period tends to zero in every finite $L^q$. Its $L^1$ norm is $O(a_p)$ by [PeriodTrace (5)](PeriodTrace.md#2-all-the-weak-multipliers-together) and the full collar count over all periods belongs to all finite $L^q$ by [Periods (10)](Periods.md#5-all-finite-means). Hence $S_{p,j}\to0$ in each such norm for fixed $j\ge3$ by (4).

The same conclusion holds for $j=1,2$. To see this apply [PeriodBands (6)](PeriodBands.md#3-a-uniform-approximation-in-every-finite-mean) with cutoff $X=3n/4$ and weight supported at the single index $n$ with value one. Its assertion for the repelling part gives, writing $K=n/p$,
$$
        \sum_{p\mid n,\ K\le5}\frac1K\sum_{l=1}^{\lfloor5/K\rfloor}
                        S_{p,Kl}=o_{L^q}(1).
$$
Indeed the comparison function $J$ there has $q$th power integral $\sum_{p\mid n}a_p/K^q=o(1)$. On the other hand
$$
                  \sum_{p\mid n}\frac1K S_{p,K}=o_{L^q}(1)
$$
by [SingleTarget §1](SingleTarget.md#1-two-estimates-for-signed-powers) using the [projected trace estimate](ProjectedTrace.md). Its tail for $K>5$ tends to zero. For the strong repellers use (4) with exponent three and a summable factor $\rho^{3-K}$. On the collar use the bound by the full collar count and pointwise convergence for hyperbolic parameters, where the collar contains only finitely many cycles. Subtraction now leaves $S_{n,2}=o_{L^q}(1)$, since all fixed powers at least three have already been handled. Then the second equation gives $S_{n,1}=o_{L^q}(1)$ too.

Define
$$
  F_n(t,c)=t\partial_t\log P_n(c,t)
     =-\sum_{x\in X(t)}\frac{r_x}{c-x}
     =\sum_{p\mid n}\sum_{C:p_C=p}\frac{t}{t-\mu_C^K}.
$$
Let $A_n(t,c)$ be the single attracting summand on $H[n]$, zero elsewhere. On a fixed parameter disk,
$$
              \sup_{r\le|t|\le R}\|F_n(t)-A_n(t)\|_q\to0
                                  \qquad(1\le q<\infty).          \tag{5}
$$
For the strong part use the first two powers of $\mu_C^{-K}$ as in [SingleTarget §2](SingleTarget.md#2-the-target-may-even-vary-with-the-iterate), then (4) for the cubic remainder. On the collar use the full count divided by $1-R$ and pointwise convergence. The bounds hold on the whole plane for large $n$. Indeed $F_n$ is holomorphic outside $M$ and $O(|c|^{-n/2})$ at infinity for fixed $n$ by the cycle formula. On $|c|=6$ use the mean value inequality on disks disjoint from $M$, followed by the maximum principle for $c^4 F_n$ on the exterior.

## 3. Coalescing targets

For distinct $s,t$ the left side of (1) is exactly
$$
                \int_{\mathbb C} F_n(t,c)\overline{F_n(s,c)}\,dm(c).
                                                                    \tag{6}
$$
The two root sets are disjoint, so all local poles in the integrand are integrable. To check the sign integrate each pair of simple fractions on a disk of radius $L$ tending to infinity. The integral of $1/((c-x)\overline{(c-y)})$ is $2\log L-\log|x-y|^2+o(1)$ by integrating the $\partial_c$ derivative of $\log|c-x|^2/\overline{(c-y)}$ off small disks. The divergent term cancels since each residue sum is zero for $n>2$.

By (5), Hölder with exponents $3$ and $3/2$, and the uniform $L^{3/2}$ bound on $A_n$ in [SingleTarget §2](SingleTarget.md#2-the-target-may-even-vary-with-the-iterate), (6) equals
$$
  \int_{|u|<1}\frac{t}{t-u}\,\overline{\left(\frac{s}{s-u}\right)}
                          W_n(u)\,dm(u)+o(1),\qquad
          W_n(u)=\sum_{x\in X(u)}|x'(u)|^2 .                       \tag{7}
$$
Use $W_n$ almost everywhere and at $|u|=1$ count continued inverse sheets with multiplicity. On the period-$p$ components use $u=v^K$ with $v$ the first-return multiplier. This pushes forward their area measures, counting inverse sheets, and $\int W_n\,dm=d_n$. In addition,
$$
    \int_{|u|<1}|u| W_n(u)\,dm(u)
       \le C\sum_{p\mid n}a_p/K=o(1),\qquad
    \|W_n\|_{C^1(r/2\le|u|\le1)}\le C_r\sum_{p\mid n}a_p/K=o(1).    \tag{8}
$$
For the first inequality integrate $|v|^K |g_b'(v)|^2$ and use [the common derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together). For the second, the $K$ branches per chart are $x=g_b(v)$ with $v'=v/(Ku)$, $v''=(1/K-1)v/(Ku^2)$, so $|x'|+|x''|\le C_r|g_b'(0)|/K$ on the annulus by the same bound and Cauchy.

For $|u|<r/2$ the kernel in (7) differs from one by $O_r(|u|)$, giving $d_n+o(1)$ there by (8). On the rest replace $W_n(u)$ by $W_n(t)$ at cost $o(1)$ uniformly. Indeed the difference is $o(1)|u-t|$, canceling one of the poles, and the other is uniformly integrable. Restoring the smaller disk in the constant-density term costs $o(1)$ too. Finally
$$
       \int_{|u|<1}\frac{dm(u)}{(u-t)\overline{(u-s)}}
                    =-\log|t-s|^2+O_R(1)
$$
by the same boundary integration as in (6). Replacing $t\bar s$ by $|t|^2$ in the logarithmic term has cost $o(1)$ since $W_n(t)=o(1)$ and $d|\log d|$ is bounded on $0<d\le2$. This proves (1) with $b_n(t)=|t|^2W_n(t)$. Let $s\to t$ for each fixed $n$. For each diagonal pair $x(s)-x(t)=(s-t)x'(t)+O_n(|s-t|^2)$ with $x'(t)\ne0$. The uniform error therefore gives (2).

## 4. What happens on dropping the diagonal entirely?

For fixed $t$ in the annulus define
$$
            L_n(t)=\sum_{x\in X(t)}|r_x|^2 \log(1/|x'(t)|^2).
$$
One has $\sup_x |x'(t)|\to0$ uniformly in the annulus by (8). Thus $L_n(t)\ge0$ eventually. We have
$$
        \sup_t |L_n(t)| \le C\sum_{p\mid n}
                         \frac{a_p}K\big(1+p+\log K\big) .           \tag{9}
$$
Indeed on a period-$p$ chart put $\sigma_b=|g_b'(0)|$. Each of the $K$ derivatives is bounded by $C_r\sigma_b/K$. For $0\le h\le M$,
$h^2|\log h^2|\le M^2(1+|\log M^2|)$, by scaling and continuity at zero. At the center the multiplier derivative formula gives
$$
 \frac1{\sigma_b}=\left|2^p\prod_{j=1}^{p-1}f_b^j(0)
                              \cdot \partial_c f_c^p(0)|_{c=b}\right|
                           \le 16^p .
$$
Indeed the continued cycle point through zero has derivative $\partial_c f_c^p(0)$ there because the spatial derivative vanishes. Differentiate the product for its multiplier. The orbit stays in the disk of radius two, and the orbit derivative in the parameter is bounded by $(4^p-1)/3$. Together with $\sigma_b\le2$ and $\sum_{b:p}\sigma_b^2\le a_p$ this proves (9).

The right side of (9) has mean tending to zero through $n\le X$. This is immediate for the first and third terms by dominated convergence over $p$ already at a single $n$. For the second one use
$$
                \sum_{p\le X} a_p\,\frac pX\sum_{K\le X/p}\frac1K
                                      \longrightarrow0 .
$$
The factor after $a_p$ is bounded and tends to zero for fixed $p$. The same zero-mean assertion holds on the multiples of each fixed integer. Therefore for each $j$ one may choose an arbitrarily large $n_j$ divisible by $j!$ with $|L_{n_j}(t)|\le1/j$. For algebraic fixed $t$ this selection needs no prior knowledge of $a$. Search the multiples above $j!$ using certified upper bounds with error $<1/(2j)$ for the finite logarithmic sum until one passes. Thus the first sum alone in (2) tends to $a$ on this sequence. We have not proved that the diagonal can be omitted on every factorial sequence.

## 5. Removing all derivative weights

For a fixed finite list of nonzero targets $|t_i|<1$ and real numbers $\alpha_i$ with $\sum_i\alpha_i=0$ set
$$
       h=\sum_i\alpha_i\log|t_i|,\qquad
       U_n(c)=\sum_i\alpha_i\log|P_n(c,t_i)|.
$$
Then for every finite $q\ge1$,
$$
               \|U_n-h\mathbf1_{H[n]}\|_{L^q(\mathbb C)}\to0 .     \tag{10}
$$
Indeed integrate $\Re(F_n(t,c)\,dt/t)$ between one base target and each of the others along fixed piecewise smooth paths in a compact annulus. Almost every $c$ avoids all moving poles by the chart description. Minkowski and (5) give the estimate for the repelling part. For the attracting part use $u=\mu_C^K$ and the measure $W_n(u)\,dm(u)$ of §3. The kernel $\sum_i\alpha_i\log|u-t_i|$ is $h+O(|u|)$ near zero and has only logarithmic singularities elsewhere, so (8) gives the claim.

Write $Z_n$ for the combined root list with each root assigned its target weight $\alpha_x$. For simplicity take distinct target values. Then
$$
 \boxed{\displaystyle
     \frac14\sum_{x,y\in Z_n}
       \alpha_x\alpha_y|x-y|^2\log|x-y|^2
                      = h^2 d_n+o(1).}                           \tag{11}
$$
Use the continuous value zero at coincident roots. In particular two root sets of respective weights $1,-1$ at $2/3,1/3$ give $a\log^2 2$ along factorial lengths, without any matching or derivative.

Here the left side is exactly $\|U_n\|_2^2$. To check this put $V_n(z)=\sum_{x\in Z_n}\alpha_x|z-x|^2\log|z-x|$. Because $\sum\alpha_x=0$,
$$
            \Delta V_n=4 U_n,\qquad
            \Delta U_n=2\pi\sum_{x\in Z_n}\alpha_x\delta_x .
$$
At infinity $U_n=O(|z|^{-n/2})$ by the polynomial ratio identity and the escape bound, and its gradient gains one more power. The growth $V_n=O(|z|^2\log |z|)$ and $\nabla V_n=O(|z|\log |z|)$ therefore suffices for Green's identity with no term at infinity for $n>4$. Equivalently work on a punctured disk, send all inner radii to zero using that $V_n$ is $C^1$, then send the outer radius to infinity. This proves the identity and (11) follows from (10).

## 6. Translation and scale

Use $h\ne0$. For $\lambda\ne0$ let
$$
 C_n(b,\lambda)=\int U_n(z)U_n((z-b)/\lambda)\,dm(z).
$$
The proof of (11) gives, for $n>4$,
$$
 C_n(b,\lambda)=\frac14\sum_{x,y\in Z_n}\alpha_x\alpha_y
       |x-b-\lambda y|^2\log|x-b-\lambda y|^2.                       \tag{12}
$$
The second potential has roots $b+\lambda y$, as the added scale constant cancels. This extends by zero at $\lambda=0$. Cauchy–Schwarz and (10) imply, along factorial lengths, uniformly in $b$ and locally uniformly in $\lambda$,
$$
        C_n(b,\lambda)\to h^2 m(M\cap(b+\lambda M)).
$$
In distributions,
$$
       \Delta_b C_n=\sum_{x,y}\alpha_x\alpha_y\log|x-b-\lambda y|^2.
$$
The product over each pair of target lists is an ordinary resultant up to known leading factors. In the limit, for sufficiently small fixed nonzero $\lambda$, both strict containment of $b+\lambda M$ in the main cardioid and disjointness from $M$ give open regions of zero Laplacian. The values of the potential differ by $h^2|\lambda|^2a$.

Instead differentiate in $\lambda$ at zero with $b$ outside the finite lists. Direct calculation in (12) using $\sum\alpha_x=0$ gives
$$
      \Delta_\lambda C_n(b,0)=2U_n(b)\sum_y\alpha_y|y|^2 .
$$
This restores precisely the mixed moment in [SingleTarget](SingleTarget.md). There is no passage of a derivative through a limit here.

## 7. A derivative at one

With the same lists define the entire function
$$
       Z_n^*(s)=\sum_{x\ne y}\alpha_x\alpha_y|x-y|^{2s}.
$$
Then $Z_n^*(1)=0$ by $\sum\alpha_x x=0$ from the decay at infinity. For $\Re s>1$, locally uniformly along factorial lengths,
$$
 \boxed{\displaystyle Z_n^*(s)\to Z^*(s)=4s^2(s-1)^2h^2
         \int_M\!\int_M|z-w|^{2s-4}\,dm(z)\,dm(w).}                \tag{13}
$$
In particular, still on factorials,
$$
 \lim_n (Z_n^*)'(1)=4h^2a,\qquad
 \lim_{s\downarrow1}\frac{Z^*(s)}{s-1}=4h^2a,\qquad Z^*(2)=16h^2a^2 .
$$
The first identity follows from (11). For the second write the integral against the overlap $m(M\cap(M+u))$, continuous in $u$ with value $a$ at zero. The mass of $(s-1)|u|^{2s-4}dm(u)$ tends to one in every fixed disk about zero and to zero on each fixed annulus.

To justify (13), apply $\Delta_b$ twice to $C_n(b,1)$. This gives $4\pi\sum\alpha_x\alpha_y\delta_{x-y}$ by (12). On the other side the distributional identity
$$
        \Delta_b^2 |b|^{2s}=16s^2(s-1)^2|b|^{2s-4}
$$
holds for $\Re s>1$ by integration off a small disk. For a smooth compact cutoff equal to one near all the differences, pair the first identity with the cutoff times $|b|^{2s}$. This pairing is valid by mollification since the test function is continuous and its bi-Laplacian is locally integrable. Use uniform convergence from §6 after moving the derivatives. The limiting overlap vanishes wherever the cutoff varies, and the singularity has an integrable majorant on compact subsets of the indicated strip. This gives (13), including its factor four.
