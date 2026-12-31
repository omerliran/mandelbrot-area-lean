# Elimination of the component labels in a single iterate

31 December 2026. This is an informal sequel to [OneMultiplier](OneMultiplier.md). It uses only the existing inverse cubic estimate and chart bounds for the main formula. With a new [signed trace estimate](ProjectedTrace.md) we can go further and remove the filter entirely, see [SingleTarget](SingleTarget.md). Our measure is $dm=dA/\pi$. For $f_c(z)=z^2+c$ let $H_p$ be the parameters with an attracting cycle of exact period $p$, $a_p=m(H_p)$ and $a=m(M)=\sum a_p$, using the [joint Lean proof of exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Write
$$
        H[L]=\bigcup_{p\mid L} H_p,\qquad d_L=\sum_{p\mid L} a_p .
$$
In particular $d_{n!}\to a$, but $d_L\to3/8$ along prime $L$.

For $0<|\eta|<1$ define
$$
 P_L(c,\eta)=\operatorname{monic\,squarefree}_c\operatorname{Res}_y
   \big(f_c^L(y)-y,\ (f_c^L)'(y)-\eta\big),\qquad
 E_L(\eta)=\sum_{P_L(x,\eta)=0}|x|^2 .
$$
Here the prime on the iterate is its spatial derivative. Take each **distinct** root just once. There are no period labels or orbit multiplicities in this statistic. The following formula only compares three real numbers for each $L$. For fixed $0<t<1/\sqrt{11}$,
$$
 \boxed{\displaystyle
   2 E_L(2t)-E_L(t)-E_L((3+i\sqrt2)t)
                     =\log(16/11)\,d_L+o(1) .}                     \tag{1}
$$
The error goes to zero as $L\to\infty$ without any divisibility assumption. One can take $t=1/4$. There is also a single-target version, with derivatives of the polynomial roots as functions of the target,
$$
 \boxed{\displaystyle
 \frac12\sum_{P_L(x,\eta)=0}\bar x\,\eta^3 x'''(\eta)=d_L+o(1).}    \tag{2}
$$
For example $\eta=2^{-96}$ uses exactly the same roots as both bounds in [OneMultiplier](OneMultiplier.md). We give a first derivative version in §4 and a reduction to two real targets at different depths in §5.

## 1. The polynomial ratio

For generic $c$ let $C$ run over exact cycles of $f_c$, with periods $p_C$ and first-return multipliers $\mu_C$. In any sum involving such a period $p\mid L$, write $K=L/p$. Then
$$
   \frac{P_L(c,\eta)}{P_L(c,\xi)}
       =\prod_{p\mid L}\prod_{C:p_C=p}
                    \frac{\mu_C^K-\eta}{\mu_C^K-\xi} .             \tag{3}
$$
Indeed, by the [period multiplier polynomial](PeriodTrace.md#2-all-the-weak-multipliers-together) the right side is the ratio of products of $c-g_b(v)$, over centers $b$ of period $p$ and $v^K=\eta$ or $v^K=\xi$, where $g_b$ is the inverse multiplier map. Those are exactly the roots on the left, all distinct within one target. An attracting cycle is unique when it exists, and the multiplier inside each component is a conformal coordinate. This proof explains the squarefree convention. Keeping the original resultant would weight each component by $p$. The polynomial $P_L$ can be formed over the rational function field of the target since the symmetric products have coefficients polynomial in $\eta$ and constant leading coefficient in $c$. All its roots are simple throughout the punctured unit disk, so local differentiation is unambiguous.

We use three estimates, with a fixed large parameter disk $B$ containing $M$ in its interior. Let $1<\rho<R$ be strictly inside the [common extension disk](MultiplierSheets.md), $s_b=|g_b'(0)|$, and write $g_b(v)=b+\sum_{j\ge1}u_{b,j}v^j$. The [sheet bounds and area formula](PeriodTrace.md#2-all-the-weak-multipliers-together) give
$$
 \sup_{|v|\le R}|g_b'(v)|\le C s_b,\qquad
 \sum_{b:p}s_b^2\le a_p,\qquad
 \int_B\sum_{C:p_C=p,\ |\mu_C|<\rho}F(\mu_C)\,dm
      \le C^2 a_p\int_{|v|<\rho}F(v)\,dm(v)                        \tag{4}
$$
for any nonnegative measurable $F$. From [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss),
$$
    I_p=\int_B\sum_{C:p_C=p,\ |\mu_C|\ge\rho}|\mu_C|^{-3}\,dm
                         \longrightarrow 0.                        \tag{5}
$$
In particular $\sup_p I_p<\infty$. We repeatedly use
$$
   \epsilon_L=\sum_{p\mid L}\frac{a_p}K+
               \sum_{K\mid L}\rho^{-3(K-1)} I_{L/K}
                       \longrightarrow0 .                          \tag{6}
$$
Use dominated convergence over $p$ for the first sum and over $K$ for the second. Missing divisors contribute zero.

## 2. The potential converges before integration

Let $w_i$ be finitely many real weights and $\eta_i$ fixed targets in the punctured unit disk with
$$
    \sum_i w_i=\sum_i w_i\eta_i=\sum_i w_i\eta_i^2=0,\qquad
    h=\sum_i w_i\log|\eta_i|.
$$
Then
$$
 \boxed{\displaystyle
   \left\|\sum_i w_i\log|P_L(\cdot,\eta_i)|-h\,\mathbf1_{H[L]}
                     \right\|_{L^1(B,dm)}\le C\epsilon_L .}        \tag{7}
$$
To see this, by (3) sum the kernel $Q(z)=\sum_i w_i\log|z-\eta_i|$ at $z=\mu_C^K$. For $|z|\ge1$ the expansion of $\log(1-\eta_i/z)$ starts in the sum at degree three. Thus $|Q(z)|\le C|z|^{-3}$. The strong repellers give the second term in (6). On $1<|\mu_C|<\rho$ use (4) and $2\int_1^\rho r^{1-3K}dr=O(1/K)$.

For $|\mu_C|<1$ the desired contribution per cycle is $h$. By (4) it suffices to use
$$
 \int_{|v|<1}|Q(v^K)-h|\,dm(v)
   =\frac1K\int_{|u|<1}|Q(u)-h|\,|u|^{2/K-2}dm(u)=O(1/K).
$$
Indeed $Q(u)-h=O(|u|)$ at zero and the other singularities are logarithmic. This proves (7). There is convergence in $L^s$ for $1\le s<2$, possibly with a different error. Indeed the attractive term has at most one summand at each parameter and any fixed finite power of the logarithm remains integrable. The weak repelling terms are bounded by a constant times the number of cycles in the collar, bounded in every finite $L^q$ by [Periods (10)](Periods.md#5-all-finite-means). Interpolate with their $L^1$ convergence. For strong repellers use the $L^s$ version of [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss) directly in (6).

For $F$ of class $C^2$ compactly supported in the interior of $B$, the distributional Laplacian of $\log|c-x|$ gives
$$
        \sum_i w_i \sum_{P_L(x,\eta_i)=0} F(x)
            =\frac h2 \int_{H[L]} \Delta F\,dm
                   +O(\epsilon_L\|\Delta F\|_\infty).              \tag{8}
$$
Set $F(c)=|c|^2$ near $M$ and cut it off outside. The main term is $2h\,d_L$. Use
$$
  (\eta_i)=t(2,1,3+i\sqrt2,3-i\sqrt2),\qquad
  (w_i)=(2,-1,-1/2,-1/2).
$$
The first two powers cancel since $4=1+3$ and $8=1+9-2$. The two conjugate targets give the same $E_L$, and $2h=\log(16/11)$, proving (1).

In particular the calculation is sensitive to the radial part of the positions. For each fixed harmonic polynomial the left hand side of (8) actually vanishes for all sufficiently large $L$. At infinity each $\mu_C^K$ has modulus comparable to $|c|^{L/2}$ for fixed $L$, by escape. The potential on the left in (7) is $O(|c|^{-3L/2})$. Expanding the logarithms at infinity gives exact cancellation of all holomorphic moments of degrees below $3L/2$.

## 3. What survives without filtering the targets

Put
$$
 \begin{aligned}
 B_{p,j}&=-\sum_{b:p}\bar b\,u_{b,j},\\
 C_L&=\sum_{p\mid L}K\sum_{b:p}
                    \left(|b|^2+\sum_{j\ge1}|u_{b,j}|^2\right),\\
 U_L&=B_{L,1}+2\mathbf1_{2\mid L}B_{L/2,2},\qquad V_L=B_{L,2}.
 \end{aligned}
$$
The sums $B_{p,j}$ are real by conjugation. Locally on $0<|\eta|<1$, with all fixed orders of real derivatives,
$$
 \boxed{\displaystyle
   E_L(\eta)=C_L-2 U_L\Re\eta-2 V_L\Re(\eta^2)
                      +2d_L\log|\eta|+O(\epsilon_L^*).}              \tag{9}
$$
The constants in the error may depend on the compact set and the derivative order. No assumption on $U_L,V_L$ is needed.

Indeed, average $|g_b(v)|^2$ over the $K$ roots of $v^K=\eta$ and multiply by $K$. Each pair of indices $(j,k)$ occurs only for $j-k$ divisible by $K$, with factor $K |\eta|^{(j+k)/K} e^{i(j-k)\arg\eta/K}$. The diagonal with $j=k\ge1$ gives
$$
 K\sum_{b:p}\sum_{j\ge1}|u_{b,j}|^2 |\eta|^{2j/K}
   = K\sum_{b:p}\sum_{j\ge1}|u_{b,j}|^2+2 a_p\log|\eta|+O(a_p/K).
$$
Use Taylor in $\log|\eta|$ and $\sum_{b:p}\sum j|u_{b,j}|^2=a_p$. All derivatives of the remainder through a fixed order $r$ cost at most $C_r K^{-1}\sum_{b:p}\sum (1+j)^{r+2}|u_{b,j}|^2=O_r(a_p/K)$ by (4). Off the diagonal with both indices positive we have $j+k\ge K$, so by the same exponential coefficient bound the cost is $O_r(K\rho^{-K} a_p)=O_r(a_p/K)$.

The terms of positive degree paired with a center give
$$
              -2 K\Re\sum_{q\ge1}B_{p,qK}\eta^q.
$$
For $j\ge3$ we have
$$
     j|B_{p,j}|\le \rho^{3-j} I_p+C R^{-j}a_p
$$
by [LinearPhase (5)](LinearPhase.md#2-from-a-cycle-trace-to-a-taylor-coefficient). The bound there uses the analytic derivative estimate on a slightly larger disk, as arranged in §1. For $K=1,2$ the terms with $qK\ge3$ therefore cost $O_r(I_p+a_p)$, and for $K\ge3$ they cost $O_r(\rho^{3-K}(I_p+a_p))$. On summing over divisors the bound used in (9) is therefore
$$
          \epsilon_L^*=\sum_{p\mid L}a_p/K+
                          \sum_{K\mid L}\rho^{1-K} I_{L/K}=o(1).   \tag{10}
$$
The indices $qK\le2$ give precisely $U_L,V_L$ in (9).

Since $\partial_\eta=\tfrac12(\partial_{\Re\eta}-i\partial_{\Im\eta})$ differentiates $x$ but kills $\bar x$, (9) proves (2) by $\partial_\eta^3(2\log|\eta|)=2/\eta^3$. At $\arg\eta=\pi/4$ it also proves
$$
             -\Re\sum_{P_L(x,\eta)=0}\bar x\,\eta^2 x''(\eta)
                         =d_L+o(1)
$$
since $\Re(\eta^2)=0$. At algebraic $\eta$ every root derivative here is algebraic by implicit differentiation.

With no derivatives, three targets are minimal for eliminating the whole space spanned by $1,\Re\eta,\Re(\eta^2)$ while retaining a logarithm. Two would have equal real parts and equal squared imaginary parts, hence equal modulus. This is minimality for cancellation against that space only.

## 4. One first derivative and its limitation

Use instead the monic squarefree polynomial
$$
       P_{q,L}(c,\eta)=\prod_{\xi^q=\eta}P_L(c,\xi)
$$
for a fixed integer $q\ge3$. Equivalently raise the spatial derivative of the iterate to the power $q$ in the resultant. Its logarithmic derivative is
$$
  F_{q,L}(c,\eta)=\eta\partial_\eta\log P_{q,L}(c,\eta)
     =-\sum_x\frac{\eta x'(\eta)}{c-x}
     =\sum_{p\mid L}\sum_{C:p_C=p}
                    \frac{\eta}{\eta-\mu_C^{qK}} .                  \tag{11}
$$
For each fixed target as above,
$$
      \left\|F_{q,L}(\cdot,\eta)-\mathbf1_{H[L]}\right\|_{L^s(B)}
                           \to0\qquad(1\le s<2).                   \tag{12}
$$
For repellers the kernel is $O_\eta(|\mu_C|^{-3K})$, as in §2. In the attracting case the error becomes $u/( \eta-u)$ with $u=v^{qK}$. The integral of its absolute $s$th power against $|u|^{2/(qK)-2}\,dm(u)$ on the unit disk is uniformly bounded, by its zero at zero and $s<2$ at the simple pole. The change of variables adds $1/(qK)$, giving convergence as before.

Apply $\partial_{\bar c}(c-x)^{-1}=\pi\delta_x$ with area measure $dA$. For $h$ compactly supported of class $C^1$ in the interior of $B$ this gives
$$
  \boxed{\displaystyle
      \sum_{P_{q,L}(x,\eta)=0}\eta x'(\eta)h(x)
           =\int_{H[L]}\partial_{\bar c}h(c)\,dm(c)+o(1).}          \tag{13}
$$
With $h=\bar c$ near $M$ the right side is $d_L+o(1)$. As in §2, the holomorphic power sums with these weights vanish exactly in degrees $j$ with $j+1<qL/2$, by the decay of (11) at infinity.

**Test for a second equation.** Take distinct targets $\eta,\xi$, and $q\ge5$. Both factors in $F_{q,L}(\cdot,\eta)F_{q,L}(\cdot,\xi)$ recover the same indicator. So does their product in $L^1$. Indeed the repelling parts converge to zero in $L^3$ by [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss), since $q\ge5$, and by (4) with interpolation as in §2 on the weak collar. For products with the attracting part use Hölder and (12) at $s=3/2$. For two attracting terms there is just one cycle to consider. For its $z=\mu_C^{qK}$ one has
$$
   \frac{\eta}{\eta-z}\frac{\xi}{\xi-z}
       =\frac{\xi}{\xi-\eta}\frac{\eta}{\eta-z}
                 +\frac{\eta}{\eta-\xi}\frac{\xi}{\xi-z} .
$$
Thus even the surviving product is a linear combination of the two original terms with coefficients summing to one. The cross terms from different cycles disappear. This particular product construction gives no independent normalization of the area.

## 5. Two real targets by a doubling cancellation

The index identity used to obtain the exterior logarithm also acts on the **mixed** terms $U_L,V_L$ in (9). In fact
$$
 \boxed{\displaystyle
              U_L=-2V_L+\mathbf1_{2\mid L}V_{L/2}+o(1).}          \tag{14}
$$
To see this, multiply each period's contribution to $E_L$ by $1/K$, calling the result $E_L^{\rm w}$. This is the weight in [OneMultiplier (1)](OneMultiplier.md#1-a-finite-identity). Continue the sum by its chart expressions up to $\eta=1$, with multiplicities at collisions. The polynomial index identity gives exactly
$$
    \left.\eta\partial_\eta E_L^{\rm w}(\eta)\right|_{\eta=1}
     =\int_B\frac1L\sum_{f_c^L(y)=y}
                \frac1{1-(f_c^L)'(y)}\,dm(c)=0.
$$
Indeed the same partial fractions as (11), now with $q=1$, apply per period, using $\int_B(c-x)^{-1}dm(c)=-\bar x$ for $x\in B$. The disk $B$ is centered at zero. At $\eta=1$ the fractions are still sums of simple poles by chart continuation. The identity holds at generic $c$ before integration.

Repeat (9) with those weights. The estimates hold up to $|\eta|=1$ by the exponential coefficient bounds. The logarithm now contributes $\sum_{p\mid L} a_p/K=o(1)$ to this derivative. The coefficient $V_L$ is unchanged. The coefficient $U_L$ changes to $U_L-\mathbf1_{2\mid L}V_{L/2}$. This proves (14). We can consequently write
$$
  \frac{E_L(2/3)-E_L(1/3)}2
       =(\log2)d_L+\tfrac13\left(V_L-\mathbf1_{2\mid L}V_{L/2}\right)
                         +o(1).                                  \tag{15}
$$
The sum of the two real targets equals one, giving exactly a first difference.

For $n\ge2$ take $m=n!$ and $J=n^2$. Then
$$
 \boxed{\displaystyle
    \lim_{n\to\infty}
     \frac{\sum_{j=1}^{J}\big(E_{2^jm}(2/3)-E_{2^jm}(1/3)\big)}
                   {2J\log 2}=a.}                                 \tag{16}
$$
Indeed $V_k=o(\log k)$ by [LinearPhase (4)](LinearPhase.md#1-the-result), extracting the $k$th cosine coefficient of the term with index two at cutoff $2k$. Thus $(V_{2^Jm}-V_m)/J\to0$. The errors in (15) are uniformly small since $L\ge m\to\infty$, and $d_m\le d_{2^jm}\le a$. No estimate of the area tail is required. For either target one could equally take a single root list of the product over those depths, since no root repeats. A shared root would raise one of the real targets in $(0,1)$ to a higher power and preserve its value.

The index identity has given a genuine cancellation between different lengths. In (14) it also suppresses the area itself by the weight $1/K$. Once this weight is removed, (1), (2), (13) and (16) all retain the same unweighted sum. None supplies a finite expression for it.
