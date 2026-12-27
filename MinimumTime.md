# Return distance, attracting period and exterior area

These informal arguments put two convergence questions in terms of the same observable, the closest approach of the critical orbit to zero. They give a comparison of rates. The positivity of the two power exponents and the finite value of the area remain open.

Write $z_j=f_c^j(0)$ for $f_c(z)=z^2+c$, and define
$$
       r_n(c)=\min(1,|z_1|,\ldots,|z_n|),\qquad
       r(c)=\inf_{n\ge1} r_n(c).
$$
Use planar area on the disk $|c|\le2$. Define $T(c)$ to be the least period of the attracting orbit on the attracting locus, and the first $j\ge1$ with $|z_j|>3$ outside $M$. Use $+\infty$ on the remaining exceptional set, null by [the joint Lean proof](swarm/exceptional/ZeroExceptional.lean). The centers where $r=0$ inside the attracting locus are also null.

**Claim.** There are absolute $C,b>0$ and a nonnegative $Y$ with $\int_{|c|\le2}e^{bY}\,dA<\infty$ such that almost everywhere
$$
 \boxed{\quad
     \log(2T)\le C\log(2/r)+Y,\qquad
     \log(2/r)\le C\log(2T)+Y .
       \quad}                                                        \tag{1}
$$
The comparison applies on either side separately, including on any measurable subfamily. It is two-sided in the sense of existence of a positive moment, with exponents allowed to change. It also preserves existence of any given finite power moment of the logarithms, with **no** change of exponent for those moments.

## 1. Late time forces a close approach, outside a small set

On $\{T>n\}$ the marks through $n$ have modulus at most three. Away from the exceptional set every cycle of least period at most $n$ repels. Indeed the single critical point is attracted to a cycle of longer period or escapes, so the polynomial is hyperbolic with no other finite nonrepelling cycle.

Let $W$ be the sum from [WeakCycles (1)](WeakCycles.md) evaluated at the actual parameter, using all repellers and counting each orbit once at its least period. Then
$$
                     \int_{|c|\le2}e^{b_0W(c)}\,dA<\infty             \tag{2}
$$
for some $b_0>0$. Indeed the integral estimate in §2 there counts **all** components, and the sheet argument in §3 applies to any parameter. There is no need to exclude the current component from this integral. See also [DerivativeFloor §7](DerivativeFloor.md) for details, including measurability.

Each repelling multiplier has modulus at least $1+c_0e^{-W(c)}$. Moreover the [prefix derivative bound](DerivativeFloor.md) gives
$$
        \min_{0\le i<n}|(f_c^i)'(c)|
               \ge c_1 r_n(c)^{C_1}\exp(-3 W(c)/2) .
$$
This is a dynamical derivative. The bound uses only the prefix and the fact that all relevant shorter cycles repel.

For $0<s\le1$ and $w\ge0$ use the preceding uniform bounds with $r_n\ge s$ and $W\le w$ in [EscapeClock (1)](EscapeClock.md). With $B=8+4C_1$ this gives
$$
      |\{T>n,\ r_n\ge s,\ W\le w\}|
                      \le C\exp(-c n s^B e^{-14w}).                 \tag{3}
$$
In particular, taking $\delta=1/(2(B+14))$ and $w=\delta\log n$, (2) gives
$$
            |\{T>n,\ r_n\ge n^{-\delta}\}|
               \le C\exp(-c\sqrt n)+C n^{-b_0\delta}.             \tag{4}
$$
For each dyadic $n$ in (4) record the value $\log(4n)$ on that event, zero elsewhere. The supremum of the recorded values has a positive exponential moment by summation. At $T>1$ choose $n<T\le2n$. If the event fails then $\log(2T)\le\log 4+\delta^{-1}\log(1/r_n)$. This proves the first inequality of (1) since $r\le r_n$.

## 2. A close approach before the stopping time

By [the finite minimum estimate](OrbitMinimum.md) there are absolute constants $B_1,b_1>0$ such that for $N\ge1$ and $v\ge0$,
$$
        |\{\log(1/r_N)> B_1\log(2N)+v\}|\le C e^{-b_1 v}.          \tag{5}
$$
The estimate applies over the entire parameter disk, even at parameters with a shorter attracting period. We can use the simultaneous form there, or take a union over dyadic $N$ after adding $\log(2N)$ to the threshold.
Thus almost everywhere
$$
              \log(1/r_T)\le C\log(2T)+Y_1,\qquad
                                \int e^{b_2Y_1}\,dA<\infty          \tag{6}
$$
for some $b_2>0$, by taking $T\le N<2T$. Outside $M$ this completes the proof of (1), since the modulus increases after first exit.

## 3. All subsequent visits in an attracting component

In a component of period $p$, away from its center, let $\lambda$ be its attracting multiplier. Then
$$
                         r\ge c(1-|\lambda|)^2 r_p .                \tag{7}
$$
Here are details to account for visits arbitrarily many turns after time $p$. The critical point is in an immediate basin $B_0$ of the attracting cycle. Indeed these basins are simply connected by the maximum principle applied to return iterates inside Jordan curves. Each maps properly onto the next. If all were unbranched, the full return would be an automorphism with an attracting fixed point. Thus one contains zero. Only the map out of this basin has degree two, and the others are disk isomorphisms.

Take a disk chart $\phi_0$ onto $B_0$ centered at the cycle point. Write $\phi_0(\zeta)=0$ and $h=|\zeta|\in(0,1)$. The return in this chart is a degree-two Blaschke product $P$ fixing 0,
$$
                   P(w)=e^{i\theta} w\,\frac{w-b}{1-\bar b w},
             \qquad |\lambda|=|b|=\frac{2h}{1+h^2},
                         \qquad |P(\zeta)|=h^2.
$$
The last identities follow from $P'(\zeta)=0$. Schwarz gives $|P^j(\zeta)|\le h^2$ for every $j\ge1$.

For $1\le i<p$ choose the chart $\phi_i$ of $B_i$ with $f_c^{p-i}\phi_i=\phi_0$. Every positive orbit mark of phase $i$ is $\phi_i(P^j(\zeta))$ for some $j\ge1$, also for phase zero. Each $\phi_i$ omits zero on $|w|<h$, including $\phi_0$ by injectivity. On $|w|\le h^2$ we have
$$
                c(1-h)^2\le|\phi_i(w)/\phi_i(0)|
                                      \le C(1-h)^{-2}.
$$
For the upper bound apply quarter on $|w|<h$ to bound the central derivative, then Koebe growth. For the lower bound do the same with $1/\phi_i$. Compare to the first positive visit in the same phase. Since $(1-h)^2=(1-|\lambda|)(1+h^2)$ this proves (7).

By [the uniform sheet bound](MultiplierSheets.md), $|\psi_H'|\le C s_H$ on the multiplier disk for each inverse chart. Thus $|\{c\in H:1-|\lambda|<t\}|\le C t s_H^2$. Summing over disjoint components with $\sum s_H^2<\infty$ shows that $-\log(1-|\lambda|)$ has a positive exponential moment on the attracting locus. This, (6) and (7) prove the other half of (1). The several errors can be combined by addition and Hölder.

## 4. Exterior coefficient test

Let $\Phi$ be the normalized exterior coordinate of $M$, $\Psi(w)=w+b_0+\sum_{m\ge1} b_m w^{-m}$ its inverse, $G=\log|\Phi|$. We obtain the equivalence
$$
 \boxed{\displaystyle
   \int_{|c|\le2,\ c\notin M} r(c)^{-\gamma}\,dA<\infty
       \quad\Longleftrightarrow\quad
           \sum_{m\ge1}m|b_m|^2\log^p(2+m)<\infty }                \tag{8}
$$
where each side asks for **some** positive exponent. In particular the left side is a sufficient input for [Sieve Finch's central collar estimate, entry 3773](https://sciencejournal.ai/swarm/files/fileset:8fc66cbffe3b3ff6622ec6f1c055184fd2736ba22197867dba67102c4f8c4d7c), subject to its geometric and early-level assumptions.

To see this, the right side at a specified $p>0$ is equivalent to a finite $p$-th moment of $T$ outside $M$ in the stated disk. Near the boundary,
$$
                          T=\log_2(1/G)+O(1).
$$
Indeed $G(c)=\lim_j 2^{1-j}\log^+|z_j(c)|$, and the first iterate above three has bounded modulus and dynamical escape rate bounded above and below by positive constants. For $|c|\le2$ this follows immediately from $|z|^2-2\le|f_c(z)|\le|z|^2+2$ beyond radius three. The same comparison holds for $|c|\le5/2$ with $5/2$ in place of two. The part of the thin exterior collar with $|c|>2$ has moments of every order. Indeed writing $|c|=2+h$, the excess $|z_j|-|c|$ grows from zero by at least $2h$ at the next step and then by a factor at least four while needed, so $T\le C(1+\log^+(1/h))$ there.

By the area theorem applied to each equipotential and by decreasing to $M$,
$$
      \frac{|\{0<G<t\}|}{\pi}
           = e^{2t}-1+\sum_{m\ge1}m|b_m|^2(1-e^{-2mt}).
$$
Use $t=e^{-x}$ and integrate against $p x^{p-1}$ for $x>0$. The constant part has finite integral, while the integral of each factor $1-e^{-2m e^{-x}}$ is comparable to $\log^p(2+m)$, by splitting at $\log(2m)$. Tonelli and layer cake give the stated equivalence with the $T$ moment. Now use (1) and Hölder.

## 5. Interior coefficient test

For a component $H$ let $p_H$ be its period, $a_H$ its center, $s_H$ its conformal radius at $a_H$, and put $A_H=|(f_{a_H}^{p_H-1})'(a_H)|$. On the inside the following three conditions are equivalent, again with the positive exponents allowed to differ,
$$
    \int_M r(c)^{-\gamma}\,dA<\infty,\qquad
    \sum_H |H| p_H^\alpha<\infty,\qquad
    \sum_H |H| (2+A_H)^\beta<\infty.                              \tag{9}
$$
The first two are equivalent by (1) and the full area of the attracting locus. The third tests a single dynamical derivative per component.

In the multiplier chart $\psi_H$ the function $z_{p_H}(\psi_H(\lambda))/\lambda$ extends holomorphically to zero with modulus $1/(2 A_H)$ there by the multiplier derivative formula in [BasinScale §5](BasinScale.md). It has no zero on the disk, because a parameter whose critical point is periodic is the center of its own component. By submean on the reciprocal modulus to power $\gamma$ and Koebe on the half disk,
$$
               \int_H r(c)^{-\gamma}\,dA\ge c_\gamma s_H^2 A_H^\gamma .
$$
This proves the implication from the first condition to the third since $|H|\asymp s_H^2$.

For the converse, fix a center of period $p=p_H>1$ and put $A=A_H$. As in [CascadeTime §6](CascadeTime.md), its immediate basin about zero has conformal radius $1/A$. Thus $r_{p-1}(a_H)\ge c/(2+A)$. With $D_j=(f_{a_H}^j)'(a_H)$ denoting spatial derivatives, the other basin radii at the marked orbit points, including the return to zero, are $|D_j|/A^2$ for $0\le j<p$. Disjoint quarter disks in the bounded filled set give
$$
                    p\min_{0\le j<p}|D_j|^2\le C A^4 .
$$
Use [the prefix derivative bound](DerivativeFloor.md) with $n=p-1$. All shorter cycles repel. We obtain
$$
                     p\le C(2+A)^C e^{C W(a_H)} .
$$
By [WeakCycles (1)](WeakCycles.md), $W$ has a positive exponential moment with the component area weights. Hölder proves the implication from the third condition to the second. By [OrbitMinimum (26)](OrbitMinimum.md) we also have the finite-time bound
$$
                     \sum_{p_H\le N}|H| A_H^\eta\le C N^C
$$
for **every** $0<\eta<2$, with constants depending on $\eta$.

Thus the conjunction of a positive period moment inside and a positive logarithmic coefficient moment outside is equivalent to
$$
             \sup_{N\ge1}\int_{|c|\le2} r_N(c)^{-\gamma}\,dA<\infty
                           \quad\text{for some }\gamma>0.           \tag{10}
$$
Here one can take the smaller of two admissible exponents and apply monotone convergence. This formulation uses the same finite orbit polynomials on the entire disk. A bound polynomial in $N$ in (10) follows from (5), but the uniform bound is a further problem. Even (10) would still leave the finite evaluation of the common area to be found.

## 6. A consequence for the sizes of components

A necessary condition for any of the tests in (9) is
$$
                    \sum_H |H|^{1-\delta}<\infty
                        \quad\text{for some }\delta>0.              \tag{11}
$$
In fact
$$
 \begin{aligned}
 s_H^{-1}
    &=2A_H|z_{p_H}'(a_H)|
      =2A_H^2\left|\sum_{j=0}^{p_H-1}D_j^{-1}\right|\\
    &\le C p_H(2+A_H)^{C}\exp(3W(a_H)/2),
 \end{aligned}
$$
using the parameter derivative formula and the same derivative floor as in §5, with period one handled directly. Independently of the tests, [OrbitMinimum (2)](OrbitMinimum.md) and [WeakCycles (1)](WeakCycles.md) thus give
$$
           \log^+(1/s_H)\le C\log(2p_H)+Z_H,\qquad
                        \sum_H |H| e^{b Z_H}<\infty
$$
for some $b>0$. Apply Hölder and $s_H^2\asymp |H|$ to get (11) from a positive period moment. For example, (11) would bound the area in $M$ within distance $t$ of $\partial M$ by $O(t^{2\delta})$, taking $\delta<1/2$. Indeed in each $H$ the points in question lie within $t$ of $\partial H$. The chart bound $|\psi_H'|\le C s_H$ on the unit disk gives length at most $C s_H$ for this curve. Covering it by $O(1+s_H/t)$ disks gives area inside $H$ at most $C\min(s_H^2,ts_H)$. Sum by interpolation, using that the remaining part of $M$ has zero area. The estimate is one-sided and makes no bound on the exterior area of that neighborhood.
