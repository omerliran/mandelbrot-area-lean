# Two multiplier polynomials at the same iterate

Informal proof, December 29, 2026. Write $f_c(z)=z^2+c$, $M$ for the Mandelbrot set, $dm=dA/\pi$ and $a=m(M)$. Form two resultants using the **same** iterate and the two constants $i$ and $1$,
$$
  Q_{n,w}(c)=\operatorname{Res}_z\big(f_c^n(z)-z,(f_c^n)'(z)-w\big),
  \qquad J(P)=\sum_{P(b)=0}|b|^2.
$$
Count roots with multiplicities, without choosing a matching. Then
$$
 \boxed{\displaystyle
   a=\lim_{X\to\infty}\frac1{2X}
            \sum_{X<n\le 2X}\big[J(Q_{n,i})-J(Q_{n,1})\big].}      \tag{1}
$$
The second polynomial is the ordinary discriminant up to sign. One can work entirely with integer polynomials by replacing the summand by
$$
 \tfrac12 J\big(\operatorname{Res}_z(f_c^n(z)-z,((f_c^n)'(z))^2+1)\big)
       -J(Q_{n,1}).
$$
The new input is the [absolute cubic estimate](PowerPacking.md). It reduces the number of required phase tests in [Periods §7](Periods.md#7-a-fixed-combination-works-on-a-single-band) and gives a fixed repetition factor in the [crossing integral](Displacement.md#3-the-area-from-a-fixed-width-in-log-radius). Section 4 gives a version using residues at the discriminant alone. Section 5 computes the first surviving holomorphic moment. The finite evaluation of the area remains open.

## 1. A comparison on one band

Let $U$ range over attracting components, $p_U$ their least periods, and put $a_p=\sum_{p_U=p}m(U)$. We use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), so $\sum_p a_p=a$. Put
$$
   T_n=\sum_{p\mid n}p\,a_p,\qquad
   I_n(c)=\sum_{p_U\mid n}p_U\,\mathbf1_U(c).
$$
We claim the stronger statement
$$
   \boxed{\displaystyle
     \sum_{X<n\le2X}\frac1n
       \left|\tfrac12\big[J(Q_{n,i})-J(Q_{n,1})\big]-T_n\right|
                 \longrightarrow0.}                                \tag{2}
$$
This implies (1), since $X^{-1}\sum_{X<n\le2X}p\,\mathbf1_{p\mid n}$ is bounded by two and tends to one for fixed $p$. It also permits arbitrary bounded weights on the band.

For a generic parameter write $v_z=(f_c^n)'(z)$ for $f_c^n(z)=z$. We will use the following rule. Suppose $D$ is a complex-valued function on the multiplier plane, locally integrable, with
$$
         D(v)=O(|v|^\delta)\quad(v\to0),\qquad
         D(v)=O(|v|^{-s})\quad(v\to\infty)
                  \quad\text{for some }\delta>0,\ s>2,                \tag{3}
$$
and bounded on $|v|\ge r$ for every $r>1$. On any bounded parameter disk $B$,
$$
   \int_B\sum_{X<n\le2X}\frac1n
              \sum_{f_c^n(z)=z}|D(v_z)|\,dm(c)\longrightarrow0.        \tag{4}
$$
Indeed each cycle $C$ of least period $p$ and multiplier $\mu$ contributes $|D(\mu^l)|/l$ when $n=pl$. Choose $\rho>1$ smaller than the common radius in the [multiplier sheet estimate](PeriodTrace.md#2-all-the-weak-multipliers-together). For $|\mu|\ge\rho$ use
$$
       \frac1l|D(\mu^l)|\le C_\rho\,\frac{\rho^{-s(l-1)}}l |\mu|^{-s}.
$$
For fixed $l$ the integral of the sum of the last power over $X/l<p\le2X/l$ tends to zero by [PowerPacking (19)](PowerPacking.md#8-result-and-remaining-loss) and is uniformly bounded for all endpoints. Sum by domination.

For $|\mu|<\rho$, the integral summed over **all** periods and repetitions is finite. In fact
$$
    \int_{|v|<\rho}|D(v^l)|\,dm(v)
     =\frac1l\int_{|u|<\rho^l}|D(u)|\,|u|^{2/l-2}dm(u)\le \frac{C}l
$$
by (3) and local integrability. The multiplier sheet estimate (5) there bounds the integral over parameters for period $p$, including the factor $1/l$, by $C' a_p/l^2$. This proves (4).

## 2. Why a quarter turn works

Set
$$
      L(v)=\frac12\log\left|\frac{1+v^2}{(1-v)^2}\right|,
      \qquad
      D(v)=L(v)-\operatorname{Re}\frac1{v-1}-\mathbf1_{\{|v|<1\}}.
$$
Near zero, $D(v)=O(|v|)$. Its singularities consist of logarithms and a simple pole bound. At infinity
$$
     L(v)=\operatorname{Re}(v^{-1}+v^{-2})+O(|v|^{-3}),
$$
so (3) holds with $s=3$. This determines the phase among single conjugate pairs on the unit circle compared with $1$. Indeed for a pair $e^{\pm i\theta}$ the two coefficients would be $1-\cos\theta$ and $(1-\cos 2\theta)/2$. Equality at a nonzero value forces $\cos\theta=0$.

The sum of $1/(v_z-1)$ over the fixed points of $f_c^n$ vanishes by the residue theorem for $1/(f_c^n(z)-z)$. The indicator sum equals $I_n(c)$. Thus (4) gives
$$
   \int_B\sum_{X<n\le2X}\frac1n
       \left|\sum_{f_c^n(z)=z} L(v_z)-I_n(c)\right|dm(c)\longrightarrow0 .
                                                                   \tag{5}
$$

Take $B=D(0,R)$ with $R>2$. The sum of $L$ is
$$
       \tfrac12\log|Q_{n,i} Q_{n,-i}|-\log|Q_{n,1}|.
$$
The three polynomials have the same degree $d=n2^{n-1}$ and leading coefficient of modulus $4^d$. Indeed the first argument of the resultant is monic in $z$ with $2^n$ roots. As $|c|\to\infty$ every point on an orbit of such a root has modulus asymptotic to $\sqrt{|c|}$ by the escape bound, so each $|v_z-w|\sim 2^n|c|^{n/2}$. All roots in parameter space are neutral parameters and lie in $M$. Now
$$
    \int_B\log|c-b|\,dm(c)=R^2(\log R-1/2)+|b|^2/2
                                 \qquad(|b|<R)
$$
by circle integration. The constant terms cancel, and $Q_{n,i}$ and $Q_{n,-i}$ have conjugate coefficients. Thus the integral of the sum of $L$ is $\tfrac12[J(Q_{n,i})-J(Q_{n,1})]$. This proves (2).

## 3. The crossing limit with a fixed repetition

Let $b\ge3$ be any **fixed integer**. Define
$$
       K_{n,b}(c)=\sum_{f_c^n(z)=z}\frac1{1-v_z^b}.
$$
Apply (4) directly to $D(v)=(1-v^b)^{-1}-\mathbf1_{\{|v|<1\}}$. There are only integrable simple poles. This gives
$$
    \int_B\sum_{X<n\le2X}\frac1n |K_{n,b}-I_n|\,dm(c)\longrightarrow0.
                                                                   \tag{6}
$$
For the inverse multiplier map $g_U$ of $U$ define
$$
    s_p(q)=\frac1q\sum_{p_U=p}\sum_{\zeta^q=1}
                           \zeta g'_U(\zeta)\overline{g_U(\zeta)}.
$$
The integral of $K_{n,b}$ on $B=D(0,R)$, $R>2$, equals exactly
$$
      V_{n,b}=\sum_{p\mid n} p s_p(bn/p)
$$
of [Displacement (5)](Displacement.md#3-the-area-from-a-fixed-width-in-log-radius). Indeed the contribution of period $p\mid n$, $q=bn/p$, is
$$
    -\frac p q\sum_{\zeta^q=1}\zeta\sum_{p_C=p}\frac1{\mu_C-\zeta}
       =-\frac p q\sum_{\zeta^q=1}\zeta\sum_{p_U=p}
                                     \frac{g'_U(\zeta)}{c-g_U(\zeta)}
$$
by partial fractions and [PeriodTrace (4)](PeriodTrace.md#2-all-the-weak-multipliers-together). The integral of $(c-d)^{-1}$ is $-\bar d$ for $|d|<R$. Consequently
$$
    \boxed{\displaystyle
        \sum_{X<n\le2X}\frac{|V_{n,b}-T_n|}n\longrightarrow0,
         \qquad
         a=\lim_{X\to\infty}\frac1X\sum_{X<n\le2X} V_{n,b}.}          \tag{7}
$$
The estimates in (6) and (7) hold even for arbitrary choices $b=b_n\ge3$. The strong terms are bounded by $C_\rho|\mu|^{-3l}$. On the weak terms change variables by $u=v^{bl}$, now with integrand $|(1-u)^{-1}-\mathbf1_{\{|u|<1\}}|$. The radial majorant at infinity is $O(r^{-2+2/(bl)})$, integrable uniformly for $bl\ge3$. Thus the bound on the multiplier disk is $C/(bl)$ and the summable parameter bounds still hold.

The restriction $b\ge3$ in this proof arises at infinity in (3). For $b=2$ one needs a different argument.

## 4. Using only poles at multiplier one

The quarter turn can be replaced by a local operation at the discriminant. For each fixed integer $k\ge3$, put
$$
 \begin{aligned}
    R_{n,k}(c)&=\sum_{f_c^n(z)=z}(v_z-1)^{-k}
              =-k[t^k]\log\frac{Q_{n,1+t}}{Q_{n,1}},\\
    B_{n,k}&=\sum_{b:\,Q_{n,1}(b)=0}
               \bar b\,\operatorname{Res}_{c=b} R_{n,k}(c).
 \end{aligned}
$$
The sum in the second line runs over **distinct** roots, since the residue already includes the multiplicities. The identity in the first line holds over the rational function field by expanding the product at generic $c$. Then
$$
  \boxed{\displaystyle
     \sum_{X<n\le2X}\frac1n
        \left|B_{n,k}-(-1)^{k+1}T_n\right|\longrightarrow0 .}         \tag{8}
$$
For $k=3$ this gives
$$
 \boxed{\displaystyle
    a=-\lim_{X\to\infty}\frac1{2X}
        \sum_{X<n\le2X}\sum_{b:\,Q_{n,1}(b)=0}\bar b\,
        \operatorname{Res}_{c=b}
             \frac{\left.\partial_w^3 Q_{n,w}\right|_{w=1}}{Q_{n,1}} .}  \tag{9}
$$
Indeed $\partial_w Q_{n,w}|_{w=1}=0$ by the same fixed point residue identity as in §2.

One cannot integrate the higher pole formula absolutely as it stands. To justify the coefficient extraction, use a small fixed $0<r<1/2$ so that $1+2r$ is within the multiplier chart radius. Label the roots of $Q_{n,1+t}$ on $|t|\le r$ by
$$
        b_j(t)=g_U\big(\zeta(1+t)^{1/l}\big),
        \qquad p=p_U,\quad pl=n,\quad\zeta^l=1
$$
with $p$ copies per label and the branch equal to one at $t=0$. This follows from [PeriodTrace (4)](PeriodTrace.md#2-all-the-weak-multipliers-together) by factoring $\mu^l-(1+t)$ for each cycle. The roots at $t=0$ are in $M$, and all these functions take values in one bounded disk by the derivative bound on the charts. In particular
$$
     |b_j(t)-b_j(0)|\le C |t|\,|g_U'(0)|/l.
$$
Expanding $\log(1-(b_j(t)-b_j(0))/(c-b_j(0)))$, only the linear term gives a residue. Thus
$$
                B_{n,k}=k\sum_j\overline{b_j(0)}[t^k]b_j(t).
$$

Write $[\,\cdot\,]_k$ for the coefficient of $e^{ik\theta}$ on $t=r e^{i\theta}$. Expand each $|b_j(t)|^2$ at the base value. The squared differences contribute an error bounded using $\sum_{p_U=p}|g_U'(0)|^2\le a_p$, so
$$
       [J(Q_{n,1+t})]_k
          =\frac{r^k}k B_{n,k}
             +O\left(\sum_{pl=n}\frac p l a_p\right).
$$
After division by $n$, these errors are absolutely summable over all $n$ by $\sum a_p<\infty$ and $\sum l^{-2}<\infty$.

Alternatively use circle integration as in §2 on a fixed disk $B$ containing every $b_j(t)$ in its interior. The leading coefficient of $Q_{n,w}$ in $c$ is independent of $w$ by the large-parameter argument there. Hence
$$
 \begin{aligned}
  [J(Q_{n,1+t})]_k
    &=2\int_B\sum_{f_c^n(z)=z} [\log|v_z-1-t|]_k\,dm(c)\\
    &=-\frac{r^k}k\int_B\sum_{f_c^n(z)=z} G_k(v_z)\,dm(c),\\
  G_k(v)&=
    \begin{cases}
      (v-1)^{-k},&|v-1|\ge r,\\
      (\bar v-1)^k/r^{2k},&|v-1|<r .
    \end{cases}
 \end{aligned}
$$
The absolute logarithm is integrable in the two variables for each $n$, since all roots stay bounded and the logarithm of distance is uniformly locally integrable under translation. The coefficients follow by expanding on the two sides of the circle, with the same value at equality by continuity in the angular integral. Now $G_k(0)=(-1)^k$. Apply (4) to $D(v)=G_k(v)-(-1)^k\mathbf1_{\{|v|<1\}}$. Comparing the two formulas proves (8).

There is still a relation at order two. Define $B_{n,2}$ by the same residue formula. The comparison with $-\int_B\sum G_2$ remains valid. In (4) use
$$
         D(v)=G_2(v)+(1-v^2)^{-1}-2\mathbf1_{\{|v|<1\}},
$$
whose two quadratic tails cancel. The result is
$$
        \sum_{X<n\le2X}\frac1n
                |V_{n,2}-B_{n,2}-2T_n|\longrightarrow0 .
$$
Thus the $b=2$ version of the first limit in (7) and the $k=2$ version of (8) are equivalent. This does not establish either one.

In (9) every rational function is defined over $\mathbb Q$. The complex conjugates in the residue pairing still matter. Dropping them in favor of holomorphic power sums would give a different quantity. The [exact algebra checks](check_quarter_turn.py) test the resultants, the low-period traces and the residue signs. The convergence arguments above are informal.

## 5. Why ordinary power sums miss the difference

For $P_k(Q)=\sum_{Q(b)=0} b^k$ counting multiplicities, define
$$
      M_{n,k}=\tfrac12[P_k(Q_{n,i})+P_k(Q_{n,-i})]-P_k(Q_{n,1}).
$$
We have the exact cancellation
$$
  M_{n,k}=0\quad(0\le k<2n),\qquad
  M_{n,2n}=\frac{2n}{3}\big(2(-1)^n4^{-n}+8^{-n}\big).              \tag{10}
$$
Thus for $n\ge2$ we can also replace the half difference of $J$ in (2) by the difference of the sums of $(\operatorname{Re} b)^2$, or by the difference of the sums of $(\operatorname{Im} b)^2$. The first uncancelled holomorphic moment alone does not compute these quantities.

To prove (10), put $c=-\epsilon^{-2}$ near infinity. For a sign vector $\sigma\in\{\pm1\}^n$, take the analytic solutions near zero of the cyclic equations
$$
       Y_j=x_j(1+Y_{j+1})^{1/2},\qquad x_j=\epsilon\sigma_j ,
$$
with square roots one at the origin. These exist by the implicit function theorem. The $Y_j/\epsilon^2$ give a periodic orbit with distinguished initial point and the $2^n$ choices give all fixed points of $f_c^n$, since the coordinates determine the signs. For $S_k=\sum_z v_z^{-k}$ this gives
$$
    S_k=(\epsilon/2)^{kn}\sum_\sigma
        \big(\prod_j\sigma_j\big)^k
                  \prod_j(1+Y_j(\epsilon\sigma))^{-k/2}.
$$
For $k$ even the leading term is $2^{(1-k)n}\epsilon^{kn}$. For $k$ odd only powers odd in each $x_j$ survive. The coefficient at $x_1\cdots x_n$ in the last product is
$$
 [Y_1\cdots Y_n]\prod_j(1+Y_j)^{(1-k)/2}
       \left(1-\prod_j\frac{Y_j}{2(1+Y_j)}\right)
             =\left(\frac{1-k}2\right)^n-2^{-n}.
$$
Indeed substitute $x_j=Y_j(1+Y_{j+1})^{-1/2}$ in the coefficient integral, with the displayed cyclic determinant for the logarithmic Jacobian. The image of a small product torus can be deformed to the original torus through nonzero coordinates by varying the exponent from $-1/2$ to zero. Thus
$$
  S_3=4^{-n}\big((-1)^n-2^{-n}\big)\epsilon^{4n}
                +O(\epsilon^{4n+2}),\qquad
  S_4=8^{-n}\epsilon^{4n}+O(\epsilon^{4n+2}).
$$
Use the logarithm vanishing at infinity and subtract $\sum_z (v_z-1)^{-1}=0$. This gives
$$
 \begin{aligned}
 -\sum_{k\ge1}\frac{M_{n,k}}{k c^k}
   &=\frac12\log\frac{Q_{n,i}Q_{n,-i}}{Q_{n,1}^2}\\
   &=\sum_{k\ge1}\left(\frac{1-\cos(k\pi/2)}{k}-1\right)S_k
     =-\frac23 S_3-S_4+O(\epsilon^{4n+2}).
 \end{aligned}
$$
Here $k=5$ uses the same odd-power argument and the sum from $k=6$ costs $O(\epsilon^{6n})$ at fixed $n$. Comparing coefficients proves (10).
