# A bounded holomorphic family with an explicit logarithmic limit

Informal argument, 29 December 2026. Use $dm=dA/\pi$, with $A$ ordinary Euclidean area. Let $a=m(M)$ and let $U$ run over the attracting components of the quadratic polynomial parameter plane of periods $n\ge2$. Write $g_U$ for the inverse multiplier on the disk. We construct a bounded holomorphic function $E$ on the disk with
$$
       \boxed{\displaystyle
       E(0)=a-\frac38,\qquad
       \lim_{\substack{t\to1\\ |t|<1}}\frac{E(t)}
                {(1-t)\log(1/(1-t))}=\frac{1}{16\zeta(2)}.}           \tag{1}
$$
The logarithm uses the principal branch. There is no restriction on the angle of approach. The coefficient comes from summing over the growing periods **before** passing to the limit. Each fixed period contributes zero to this coefficient.

The result comes from a stronger statement about the individual inverse multiplier derivatives in a Hilbert space. Their leading vector has explicit coordinates on specified sheets, constant in the multiplier variable. The proof uses only the fixed point of the limiting parabolic map. It needs no residual-set hypothesis on that family. The [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) enters at $t=0$. The logarithmic coefficient and bounded holomorphy alone leave $E(0)$ undetermined.

## 1. A disk of products

Mark a fixed point of a quadratic rational map by its attracting multiplier $\lambda$. Require a second attracting cycle of exact period $n\ge2$ and multiplier $w$. Write $\nu,\mu$ for the two remaining fixed multipliers, **using both orderings**. They are repelling and distinct. By the bidisk charts recalled in [RootMotion](RootMotion.md#1-a-strip-and-a-boundary-point), both are holomorphic functions of $(\lambda,w)$ on each sheet $U$. These charts use [Bassanelli and Berteloot, Theorem 5.2](https://arxiv.org/pdf/0801.2590#page=16). The product $\nu\mu$ at $\lambda=0$ is $4g_U(w)$.

Fix
$$
         t=\lambda\nu,\qquad X=(1-t)\mu=2-\lambda-\nu,\qquad
                 C=\frac{X(2-X)}4.                                  \tag{2}
$$
The middle equality is the fixed-point index identity. On each ordered sheet solve
$$
                     \lambda=t/\nu_U(\lambda,w).
$$
For every $|t|<1$ there is exactly one solution with $|\lambda|<1$, counted with multiplicity. This follows by Rouché on any circle of radius strictly between $|t|$ and one since $|\nu|>1$. Thus the solution and (2) are holomorphic on the full bidisk $(t,w)$.

At each $t$ the maps $w\mapsto X$ are injective with disjoint images across both orderings, all $U$ and all periods. Indeed $X$ gives both the sum and product of $\lambda,\nu$, and they are distinguished by $|\lambda|<1<|\nu|$. The fixed multipliers determine the conjugacy class and hence the period and multiplier and the ordered sheet. There is also a common bound for $X$. If $|\lambda|\ge1/2$, then $|\nu|\le2$. Otherwise apply Harnack to $\log|\nu\mu|$ in $\lambda$. This positive harmonic function is bounded at zero by $\log 8$, since $M$ lies in the disk of radius two. Thus $|\nu|\le|\nu\mu|\le8^3$. Consequently
$$
                \sup_{|t|<1}\sum_{U,\nu}
                   \int_{\mathbb D}|C_w(t,w)|^2\,dm_w <\infty .      \tag{3}
$$
Use disjointness in $X$ and boundedness of the derivative of the quadratic in (2). At zero $X=\mu$, $2-X=\nu$, so both copies of $C$ give $g_U$.

For $0<|t|<1$ we can integrate directly in $\lambda$ instead. It too is injective across the charts at fixed $t$. The full integration set $L_t$ in the $\lambda$ disk is where
$$
                  f(z)=\lambda z\frac{1-z}{1-t z}                    \tag{4}
$$
has a second attracting cycle of period at least two. The multiplier at infinity is $t/\lambda$, which must be repelling there. The normal form follows by marking $0,\infty$ and the second preimage of zero, as in [RationalSlices](RationalSlices.md#1-coordinates-and-elementary-exceptions). Conversely every map of (4) on this locus belongs to one of the ordered charts. Null singular coordinates may be discarded. In these coordinates
$$
       C_\lambda=\frac{1-X}{2}(t/\lambda^2-1),\qquad
                         X=2-\lambda-t/\lambda.                     \tag{5}
$$
Here $C_\lambda$ means differentiation at fixed $t$.

## 2. The holomorphic weight

Take square roots with positive real part and put
$$
\begin{aligned}
 \rho&=\sqrt{1-t},\qquad \epsilon=|\rho|,\qquad Z_n=(1-\lambda^n)/\rho,\\
 P_n(\lambda)
    &=\prod_{\substack{\ell\mid n\\ \ell\ {\rm prime}}}
       \frac{1-\lambda^{n/\ell}}
            {1-(1-n^{-1/2}/\ell)\lambda^{n/\ell}},\\
 B_n(t,\lambda,w)
    &=P_n(\lambda)\left(\frac{2+2Z_n-t w}{(1+Z_n)^2}\right)^2\sqrt{1-t w}.
\end{aligned}                                                        \tag{6}
$$
The three factors do different jobs. The first removes returns near nonprimitive roots. The middle factor localizes to $|\lambda^n-1|=O(\epsilon)$ with integrable tails and tends to one on the surviving returns. The last cancels the square-root derivative of their inverse multiplier.

In all three disks $|\arg Z_n|<3\pi/4$ and for $0<d<1$,
$$
     \sup_{|v|<1}\left|\frac{1-v}{1-(1-d)v}\right|=\frac2{2-d}.
$$
There are at most $\log_2 n$ distinct prime factors. Thus the product over any subset is bounded by $\exp(O(n^{-1/2}\log n))$. In particular
$$
         |B_n|\lesssim(1+|Z_n|)^{-2},\qquad B_n(0,0,w)=1 .
$$
All are holomorphic weights. Set
$$
       J_{U,\nu}(t,w)=B_n(t,\lambda,w)C_w(t,w),\qquad
       \|J(t)\|^2=\sum_{U,\nu}\int_{\mathbb D}|J_{U,\nu}(t,w)|^2\,dm_w.
$$
These vectors are bounded by (3) in the direct sum of Bergman spaces on the multiplier disk. They are holomorphic there by testing against finite sums of point evaluations, whose representing vectors have dense linear span, and using local boundedness.

For every bounded measurable $F$ on the multiplier disk put
$$
           E_F(t)=\frac12\sum_{U,\nu}
                 \int_{\mathbb D} F(w) J_{U,\nu}(t,w)
                             \overline{J_{U,\nu}(\bar t,w)}\,dm_w.   \tag{7}
$$
Use the same ordered sheet and the same $w$ in both factors. This is bounded holomorphic by Cauchy–Schwarz and holomorphy of the two vector factors, the second in the conjugate Hilbert space. On the real interval it uses the genuine squared modulus.

We prove
$$
 \begin{aligned}
 E_F(0)&=\sum_U\int_{\mathbb D} F(w)|g'_U(w)|^2\,dm_w,\\
 \lim_{\substack{t\to1\\ |t|<1}}\frac{E_F(t)}{(1-t)\log(1/(1-t))}
          &=\frac1{16\zeta(2)}\int_{\mathbb D} F(w)\,dm_w .           \tag{8}
 \end{aligned}
$$
The first identity follows from (2) and (6). With $F=1$ it gives (1) at zero by exceptional nullity and the area $3/8$ of the fixed-point component, whose inverse is $(2w-w^2)/4$.

## 3. The limiting vector and the cost of long periods

For every primitive $n$th root $\zeta=e^{i\theta}$ with $n\ge2$, we will identify one ordered sheet of period $n$. Use $e_\zeta$ for the vector equal to the constant function one on that sheet and zero elsewhere. They are orthonormal. Define
$$
  b_\zeta=\frac{(\zeta+\bar\zeta-1)(\bar\zeta-\zeta)}4,\qquad
  V_N=\sum_{2\le n\le N}\frac1n
                   \sum_{\operatorname{ord}\zeta=n} b_\zeta e_\zeta .
$$
The stronger claim, with an integer cutoff $N=\lfloor1/\epsilon\rfloor$, is
$$
          \boxed{\displaystyle
    \|J(t)-\rho V_N\|^2=o\left(\epsilon^2\log(1/\epsilon)\right).}    \tag{9}
$$

First, $|\lambda|$ is bounded below uniformly on $L_t$ near $t=1$ by §1 since $\lambda=t/\nu$. Thus $|C_\lambda|$ in (5) is uniformly bounded. For an exact period $n$ let $J_n$ denote the subvector of that period. Since (4) has at most one nonfixed attractor, (5) gives
$$
 \|J_n(t)\|^2=\int_{L_{t,n}} |B_n|^2 |C_\lambda|^2\,dm_\lambda,
$$
where $L_{t,n}$ are disjoint.

On $r^n\le1/2$, $r=|\lambda|$, the density is $O(\epsilon^4)$. This part costs $O(\epsilon^4)$ even summed over all periods. Elsewhere write, with $\zeta$ the nearest $n$th root by angle,
$$
       \lambda=\zeta e^{-\rho T/n},\qquad
        0<\Re(\rho T)<\log 2,\qquad |\Im(\rho T)|\le\pi .             \tag{10}
$$
Throughout (10), $|Z_n|\asymp|T|$ by compactness of the rectangle in $\rho T$. Moreover $dm_\lambda=r^2\epsilon^2\,dA_T/(\pi n^2)$. Hence each of the $n$ windows costs $O(\epsilon^2/n^2)$ by the integrability of $(1+|T|)^{-4}$. In particular
$$
      \|J_n(t)\|^2\lesssim\epsilon^2/n+\epsilon^4 .                   \tag{11}
$$
For $n>N$, on $r^n>1/2$ one has
$$
      |Z_n|\ge(1-r^n)/\epsilon
                 \ \gtrsim\ n(1-r)/\epsilon\ \ge\ (1-r)/\epsilon^2.
$$
Integrating the bound $O((1+(1-r)/\epsilon^2)^{-4})$ just once over the disk by disjointness gives
$$
                    \sum_{n>N}\|J_n(t)\|^2\lesssim\epsilon^2.         \tag{12}
$$
No assumption on the growth or distribution of the large periods is used.

## 4. The surviving windows

Work first in the joint limit
$$
                n\to\infty,\qquad
                \epsilon n\log(2n)\to0 .                            \tag{13}
$$
Use (10) with bounded $T$. If $\zeta$ has order strictly below $n$, there is a prime $\ell\mid n$ with $\zeta^{n/\ell}=1$. Its factor in (6) is $O_T(\epsilon\sqrt n)$, by bounding the numerator by $O_T(\epsilon/\ell)$ and the denominator below by $n^{-1/2}/\ell$. For a primitive root, $|1-\zeta^{n/\ell}|\ge4/\ell$, so each factor differs from one by $O_T(1/\sqrt n)$. We have proved the uniform limits
$$
                   P_n\to0\text{ or }1
$$
respectively. Thus only the primitive case needs dynamical analysis.

### One return

Put $G_T(Y)=Y+1/Y+T$. Uniformly for bounded $T$ and on compact sets of $Y\ne0$,
$$
              \frac{1-f^n(1-\rho Y)}{\rho}\longrightarrow G_T(Y),     \tag{14}
$$
including derivatives on smaller compact sets. This estimate holds for all $n\ge2$ as $\epsilon n\log(2n)\to0$, even at fixed $n$. It does not require $|\lambda|<1$ if the expression in (10) is used for local holomorphic calculations.

Indeed the first step gives
$$
           \frac{1-f(1-\rho Y)/\lambda}{\rho}
                      =\frac{Y^2+1-\rho Y}{Y+\rho-\rho^2Y}.
$$
For $z_j=f^j(1-\rho Y)$ and $U_j=z_j/\lambda^j$,
$$
           U_{j+1}-U_j=-\rho^2 U_j\frac{z_j}{1-z_j+\rho^2 z_j}.       \tag{15}
$$
Starting at $j=1$ we have $|U_j-1|\le C\epsilon$ by induction. In fact while this holds for earlier steps, $|z_j-\zeta^j|\lesssim_C\epsilon$ for $1\le j<n$. The distances $|1-\zeta^j|$ are at least $4/n$ and their reciprocals sum to $O(n\log(2n))$ by permutation of residues. Thus the total of all further increments in absolute value is $O(\epsilon^2 n\log(2n))=o(\epsilon)$, closing the estimate with $C$ large enough. Intermediate points stay at distances $\gtrsim1/n\gg\epsilon$ from one. Finally $\lambda^n=e^{-\rho T}$ proves (14), with the derivative statement by local uniform holomorphic convergence.

### The exact-period converse

For fixed $T\ne0$ with $|1-T^2|\ne1$ consider a sequence of primitive windows in (13) with $|\lambda|<1$. If $G_T$ has an attracting fixed point, then its finite fixed point $-1/T$ persists by (14). The intermediate separation gives exact period $n$ for (4). Its multiplier tends to $1-T^2$. Conversely, if an attracting cycle of period $n$ exists along a subsequence, then $|1-T^2|<1$.

To prove the converse, any visit $z$ of such a cycle with $Y=(1-z)/\rho$ tending to a finite nonzero limit suffices. Indeed by (14) the limit must be $-1/T$ and the multiplier tends to $1-T^2$. Suppose there is no such subsequence. Call a visit marked if $|1-z|\le\epsilon$. Uniformly on marked visits $|Y|\to0$ and on the rest $|Y|\to\infty$, since otherwise we could choose the excluded subsequence. All points are finite and nonzero since zero and infinity are fixed.

Start a consecutive run of at most $n$ unmarked inputs at $z_0$. For $U_j=z_j/(\lambda^j z_0)$ we still have (15), now starting at $j=0$. On a prefix with $|U_j-1|\le\epsilon$, $z_j=z_0\zeta^j(1+O_T(\epsilon))$. In a full rotation of $z_0\zeta^j$ omit the one residue nearest in angle to the positive real ray. Its actual increment if present is $o(\epsilon)$ by the unmarked separation. For $1/2\le|z_0|\le2$, the remaining distances to one are bounded below in increasing order by $c j/n$ for ranks $j=1,\ldots,n-1$. The same holds for the true denominators in (15), since $\epsilon n\to0$. The other increments in absolute value thus sum to $O(\epsilon^2 n\log(2n))$. Outside that range of moduli the fraction in (15) is bounded uniformly. Thus $U_j=1+o(\epsilon)$ by induction through the whole run including its output.

If the whole cycle were unmarked, we would have $\lambda^n=1+o(\epsilon)$, contradicting $T\ne0$. Otherwise on each unmarked run the product of $|f'/\lambda|$ is at least $1/2$ for sufficiently large indices. Indeed
$$
       f'(z)/\lambda-1
         =\frac{\rho^2((1-\rho^2)z^2-2z)}{(1-z+\rho^2 z)^2}.
$$
The absolute sum of these deviations over the run is $O(\epsilon^2 n^2)+o(1)$ by the same distance estimate with squared reciprocals and the exceptional residue separated out. At a marked visit $|f'/\lambda|=|(Y^2-z^2)/(Y+\rho z)^2|$ tends uniformly to infinity. The marked visits cannot be poles, which map to the fixed point at infinity. There are at most as many unmarked runs as marked visits on the cyclic list. Thus the multiplier diverges in modulus since $|\lambda|^n\to1$. This contradicts attraction.

### The contribution of one primitive window

In the limit let $\arg\rho\to\beta\in[-\pi/4,\pi/4]$ along a subsequence. The condition in (10) tends almost everywhere to $\Re(e^{i\beta}T)>0$. Of the two lobes $|1-T^2|<1$, this half-plane contains precisely
$$
             \mathcal A_1=\{\Re T>0,\ |1-T^2|<1\}.
$$
Indeed the right lobe lies in $|\arg T|<\pi/4$. Thus the preceding argument gives convergence of the period-$n$ indicator in the primitive window to that of $\mathcal A_1$ almost everywhere. The only boundaries involved are a line and a lemniscate.

On the right lobe, $Z_n\to T$ and $w\to1-T^2$, so the quotient inside the square in (6) tends to one and $|B_n|^2\to |T|^2$. By (5),
$$
          |C_\lambda|^2=4|b_\zeta|^2+o(1).
$$
Use dominated convergence with (10) and the majorant of §3. The contribution from each primitive window to $\|J_n(t)\|^2$ is
$$
 \frac{\epsilon^2}{n^2}
       \left(4|b_\zeta|^2\int_{\mathcal A_1}|T|^2\,dm_T+o(1)\right)
       =\frac{\epsilon^2}{n^2}(|b_\zeta|^2+o(1)).
$$
The equality uses the bijection $w=1-T^2$ to the disk with Jacobian $4|T|^2$. A nonprimitive window contributes $o(\epsilon^2/n^2)$ by (6) and the same domination. The errors are uniform, since every sequence has a subsequence with a limiting $\arg\rho$ and root position. Summing and including the $O(\epsilon^4)$ part gives
$$
         \|J_n(t)\|^2=
          \frac{\epsilon^2}{n^2}
              \sum_{\operatorname{ord}\zeta=n}|b_\zeta|^2
                   +o(\epsilon^2/n)                                  \tag{16}
$$
in (13).

## 5. The ordering and the multiplier derivatives

The same ordered sheet works for each given root regardless of the direction from which $t$ approaches one. To see this, take $w=0$. Near $T=1$ the persisting fixed point of the return in (14) has multiplier $1-T^2+o(1)$ with first derivative $-2T+o(1)$ as $\epsilon n\log(2n)\to0$. Indeed the original fixed point is simple, since its multiplier differs from one. These estimates are uniform by (14) and Cauchy estimates on a slightly larger compact set.

Rouché therefore gives a unique nearby center $T=1+o(1)$ for all allowed angles. Here $\Re(\rho T)\gtrsim\epsilon$ and $1-|\lambda|\gtrsim\epsilon/n\gg\epsilon^2\ge1-|t|$, giving $|\lambda|<|t|$. It varies continuously and lies on a unique ordered sheet of §1. At each $n$,
$$
          |t|<1,\qquad \epsilon n\log(2n)<c
$$
defines a connected region for any sufficiently small constant $c>0$. Hence the label is constant by continuity and disjointness of the finitely many sheets at this period. Distinct roots have angular separation at least $2\pi/n$, larger than the $O(\epsilon/n)$ displacements of their centers. This defines $e_\zeta$.

On the same sheet, uniformly on compact subdisks in $w$ as $\epsilon n\log(2n)\to0$,
$$
              T(w)=\sqrt{1-w}+o(1),\qquad
              T'(w)=-1/(2\sqrt{1-w})+o(1).
$$
Indeed the same simple fixed point construction works on a compact neighborhood of all these $T$ in the right lobe. There the real part of $e^{i\beta}T$ stays uniformly positive for all allowed $\beta$. Apply Rouché on small disks centered at $\sqrt{1-w}$ using a uniform lower bound on its modulus and separation from the other square root. This yields the inverse, and continuation from zero identifies its sheet. Use Cauchy estimates for derivatives on smaller disks.

In (13), differentiation of (10) together with (5) and (6) gives on the specified sheet
$$
  \frac n\rho J_{U,\nu}(t,w)
       = -B_n C_\lambda\lambda\, T'(w)
       = b_\zeta+o(1)                                                \tag{17}
$$
uniformly on compact subdisks. Here $B_n=\sqrt{1-w}+o(1)$ and $\zeta C_\lambda=2b_\zeta+o(1)$. This retains the phase as well as the magnitude.

## 6. Hilbert space convergence and the scalar coefficient

The inner product of a holomorphic multiplier function with the constant one is exactly its value at zero. Hence (17) at the centers gives the cross term needed with (16) to conclude
$$
         \left\|J_n(t)-\frac{\rho}{n}
                \sum_{\operatorname{ord}\zeta=n}b_\zeta e_\zeta
                            \right\|^2=o(\epsilon^2/n)
$$
in (13). In particular no boundary control of the inverse in the multiplier variable was assumed.

Sum first for $\log^2 N\le n\le N/\log^2 N$ where (13) holds uniformly. The bounds (11) and $|b_\zeta|\le 3/2$ handle the remaining $n\le N$ with cost $O(\epsilon^2\log\log N)$. Use (12) above $N$. This proves (9).

It remains to sum the elementary weights. We have
$$
         4|b_\zeta|^2=H(\theta)=(2\cos\theta-1)^2\sin^2\theta.
$$
This trigonometric polynomial has mean one and degree four, so
$$
 \sum_{\operatorname{ord}\zeta=n} H(\arg\zeta)=\varphi(n)+O(1),\qquad
   \sum_{n\le N}\varphi(n)=\frac{N^2}{2\zeta(2)}+O(N\log(2N)).
$$
Indeed the nonconstant modes give $\sum_{d\mid(n,j)}d\,\mu_{\rm ar}(n/d)$ for $1\le j\le4$ by Möbius inversion. The second estimate follows by counting coprime pairs, using $\sum \mu_{\rm ar}(d)/d^2=1/\zeta(2)$. Partial summation gives
$$
             \|V_N\|^2=\frac{\log N}{4\zeta(2)}+O(1).
$$

Substitute (9) at both $t$ and $\bar t$ in (7), using Cauchy–Schwarz. Both approximations have the same $V_N$. Since its nonzero entries are constant in $w$,
$$
       E_F(t)=\frac{\rho^2}{2}\|V_N\|^2
                      \int_{\mathbb D}F(w)\,dm_w
                    +o(\epsilon^2\log(1/\epsilon))\|F\|_\infty .
$$
The error is uniform over bounded tests. As $\log(1/(1-t))=2\log N+O(1)$, this proves (8).

## 7. What this limit does and does not recover

For real $t$ near one, the probability distribution of $w$ using the weights in (7) converges to normalized planar measure in total variation by (8) and the uniform error above. Its second absolute moment tends to $1/2$. The polynomial starting distribution has strictly larger second moment. Indeed for $F=|w|^2-1/2$,
$$
      E_F(0)=\sum_U\sum_{j\ge2}
                  \frac{j(j-1)}{2(j+1)}|[w^j]g_U(w)|^2>0 .
$$
Use orthogonality of powers on the disk. No inverse multiplier of period $n\ge3$ is affine. Otherwise its inverse $w(c)$ is affine, and the resultant in $z$ of $f_c^n(z)-z$ and $(f_c^n)'(z)-w(c)$ vanishes identically, where $f_c(z)=z^2+c$. Yet at large $|c|$ all periodic points have modulus comparable to $\sqrt{|c|}$. Points of larger modulus than $2\sqrt{|c|}$ escape, and the lower bound follows by applying $z^2=f_c(z)-c$ on the orbit. Hence all return multipliers have modulus comparable to $|c|^{n/2}$ for fixed $n$, a contradiction. Period three already occurs, for example at any root of $c(c+1)^2+1=0$.

Thus a scalar rescaling that preserved the multiplier distribution would fail even on these two tests. Also, one may drop any fixed finite set of periods without changing the coefficient in (1), by (11). What needs an additional identity is the transfer of the total mass from the explicit leading vector in (9) to the actual vector at zero.

## 8. Algebraic checks

The [exact checker](check_multiplier_product.py) verifies the fixed and critical points, the first return step, the weight at the two endpoints and the angular sums through order 96. It also checks the multiplier equations at periods two and three independently of the asymptotic proof.

Let $s_1,s_2$ be the elementary symmetric sums of orders one and two of the three fixed multipliers. Put
$$
 R=s_1+s_2,\qquad D=R^2-3R+9,\qquad N_3=3+2s_1+s_2 .
$$
The period-two multiplier is $s_2+2s_1$. The two exact period-three multipliers are the roots of
$$
       Q=(w-1)^2+N_3(D-s_1(w-1)).
$$
Here is the computation for generic maps, sufficient for the polynomial identities. Apply the fixed-point index identity to the second and third iterates. The sum over the original fixed points of $1/(1-m^j)$ for $j=2,3$ and multipliers $m$ is the average of $zP'(z)/P(z)$ over $z^j=1$, with $P(z)=z^3-s_1 z^2+s_2 z-s_1+2$. The checker takes the constant term modulo $z^j-1$. Subtracting this sum from one gives $2/(1-s_2-2s_1)$ or $-3s_1/D$ respectively.

For the extra product needed at period three use the conjugate form $g(z)=(z+v+1/z)/l$ where $l$ is a fixed multiplier and the other two have product $((2-l)^2-v^2)/l^2$ as in [RationalSlices](RationalSlices.md). Write $\Phi_3=(P_3-zQ_3)/(P_1-zQ_1)$ using homogeneous iterates $P_j,Q_j$ of $g$. Then $\Phi_3(0)=1$. Since $g'(z)=(1-z^{-2})/l$, the product over the two cycles is $l^{-6}\Phi_3(1)\Phi_3(-1)=1+(s_1+D)N_3$. The index identity now gives their sum $2+s_1 N_3$.

In (2) these symmetric sums are $s_1=2+tX/(1-t)$ and $s_2=t+(2-X)X/(1-t)$. The period-two equation gives $(X-1-t)^2=5-t-(1-t)w$. For period three at $X=3+\rho v$, $t=1-\rho^2$ the checker finds
$$
            (1-t)^3 Q = 9\rho^2(3v^2+1-w)+O(\rho^3).
$$
This agrees with the expansion from (10) at a primitive cube root. Indeed $v\to(\zeta-\bar\zeta)T/3$ and $T^2=1-w$. The two roots give $\sum_{\operatorname{ord}\zeta=3}|b_\zeta|^2/(2\cdot3^2)=1/12$ before the finite-order factor from $P_3$ in (6). The full limit (1) uses growing orders, where the prime factors on primitive windows tend to one.
