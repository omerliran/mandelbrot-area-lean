# All exterior Faber moments at the boundary radius

1 January 2027. Informal proof. With $R_n$ and $m_{j,n}$ from [FilteredMoments](FilteredMoments.md), the following holds without damping,
$$
 \boxed{\displaystyle
     \lim_{n\to\infty}\sum_{j\ge1}\frac{|m_{j,n}|^2}{j}=0.}          \tag{1}
$$
Thus for every list $w_{j,n}$ with $\sum j|w_{j,n}|^2\le1$, even varying with $n$, the sum $\sum_{j\ge1} w_{j,n}m_{j,n}$ tends to zero absolutely by Cauchy–Schwarz. This includes the reflected coefficients of the exterior map with arbitrary rotations or deletions by the area theorem. The input will be a gain over [SingleTarget](SingleTarget.md) in the exterior parameter domain. For each fixed large centered disk $B$ and $dm=dA/\pi$,
$$
 \boxed{\displaystyle
     \|R_n\|_{L^s(B\setminus M,dm)}\longrightarrow0
                    \qquad(1\le s<3).}                             \tag{2}
$$
The restriction to the exterior matters. On a disk containing a simple pole the square integral diverges.

## 1. Counting one exact period

Fix $\rho>1$ and use a bounded parameter disk. Write $\lambda_C$ for the multiplier at the least period of $C$. Uniformly for an escaping parameter and $T\ge\rho$,
$$
 \#\{C:\operatorname{per}(C)=p,\ T\le|\lambda_C|<2T\}
                       \le C_\rho T^2\log^2(2T).                    \tag{3}
$$
The constant can also depend on the disk. The improvement over [PowerPacking (18)](PowerPacking.md) here uses the fact that all points being counted have the **same** period.

Put $F=f_c^p$ and $V_j=\{f_c^i(0):1\le i\le j\}$. No periodic point being counted is a critical orbit mark. The inverse of $F$ fixing a counted point $x$ exists throughout the disk of radius $\operatorname{dist}(x,V_p)$ centered there. On a sufficiently small fixed fraction of the disk its derivative has norm at most some $\kappa<1$ by distortion, using $|\lambda|\ge\rho$. If two such points have distances from $V_p$ in $(R/2,R]$, they are separated by at least $c_\rho R/T$. Otherwise Koebe quarter puts the second point inside the inverse image of that small disk, and since it too is fixed by $F$ the same contracting branch would fix both points. At distances larger than one, using radius one and boundedness of periodic points gives $O_\rho(T^2)$ points.

Here are details at smaller distances. Use $R=2^{-j}$, $j\ge0$, and the nested maximal $R/128$-separated nets $P_j$ of $V_{2p}$ in [PowerPacking §3](PowerPacking.md), with indices also extended to negative integers. Assign each counted point at this scale to a nearest mark in $V_p$ and to a net point $t\in P_j$ within $R/128$ of that mark. For a group $(j,t)$ pick one of its assigned nearest marks $v$. Every point in it lies in $D(t,2R)$ and satisfies $R/3\le |x-v|\le2R$.

Groups for which $D(v,R/10)$ contains no repelling periodic point number $O(p)$. Indeed a later group at the same retained $t$ at least six levels finer would put such a point in this disk. Otherwise let $L_*$ be the largest logarithmic half-width of an annulus of middle radius $R$ about $v$ missing $V_{2p}$, taking zero if necessary. The number of these groups with $L_*\le S$ is $O((1+S)p)$. To see this, a second mark lies between distances $Re^{-S}$ and $Re^S$ from $v$. Put $J=\lceil S/\log 2\rceil+12$. At level $j$ charge any $t$ absent from $P_{j-J}$ to the increase in net size. For a retained $t$, approximate the farther of the two marks from $t$ by a representative in $P_{j+J}$. This representative differs from $t$ and lies in $D(t,(e^S+2)R)$. These disks for retained points are disjoint and contain no other old net point. Thus the new charges are bounded by $|P_{j+J}|-|P_{j-J}|$. Summing over $j$ proves the count by telescoping.

The terminal groups and those with $L_*\le C_1\log(2T)$ cost $O_\rho(T^2)$ points per group by equal-period separation. For longer widths use the normalized annulus and lift estimates in [PowerPacking §§4,7](PowerPacking.md). The critical values of $F$ are in $V_p$, $F(v)\in V_{2p}$ and there is a repelling point within $R/10<|x-v|/3$ of $v$. These are precisely the hypotheses after translating by $v$ and scaling by $x-v$. Thus $L_*\le C_\rho T$. In a dyadic window $L\le L_*<2L$, put $\ell=L/(C_2\log(2T))$, with $C_2$ large, then $C_1$ large enough that $1\le\ell\le T$. The lift $H$ through any counted point $x$,
$$
                 H(0)=x,\qquad F(H(u))=v+(x-v)e^u,
$$
is univalent on $|u|<\ell$ by that estimate. The fixed loss $\log 3$ in logarithmic margin is absorbed by these constants.

Cover the group by $O(T^2/\ell^2)$ disks of small diameter $c R\ell/T$. In each occupied disk use one counted $x$ as reference. Since $|H'(0)|\asymp R/T$, Koebe quarter on the half-radius disk gives $y=H(u_y)$ with $|u_y|\le\ell/2$ for all counted points in this disk. The common fixed point equation gives $e^{u_y}=(y-v)/(x-v)$, hence $|\Re u_y|\le\log 6$. This part of the strip takes $O(\ell)$ bounded-size pieces. Their images have diameter $O(R/T)$ by distortion, each containing $O_\rho(1)$ points by separation. The cost per group is $O_\rho(T^2/\ell)$. Each window has $O(Lp)$ groups. There are $O(\log(2T))$ windows. Summing and dividing by $p$ for the points on each cycle proves (3).

In particular
$$
 I_p=\sum_{C:\,\operatorname{per}(C)=p,\ |\lambda_C|\ge\rho}|\lambda_C|^{-3}
$$
is uniformly bounded, by dyadic summation. It tends to zero at each escaping parameter by [OrbitOrders (11)](OrbitOrders.md), hence in every finite $L^s(B\setminus M)$.

## 2. The narrow exterior region near a multiplier contact

Take $1<\rho$ strictly inside the common analytic collar and use $g_U$ for the inverse multiplier chart with $s_U=|g'_U(0)|$. On a slightly larger disk we have
$$
 |g'_U(v)|\asymp
 \begin{cases}
 s_U,&U\text{ a satellite},\\
 s_U|v-1|,&U\text{ primitive}.
 \end{cases}                                                       \tag{4}
$$
We include the main cardioid in the primitive case. Here is the uniformity argument as in [UniformContacts (2)](UniformContacts.md) and [Satellite §6](Satellite.md). By [MultiplierSheets](MultiplierSheets.md) and [PeriodTrace](PeriodTrace.md) the derivatives divided by $g'_U(0)$ are locally uniformly bounded on the common disk. Off $v=1$ the derivative cannot vanish. Indeed a periodic point giving the multiplier $v$ continues locally in $c$ by the implicit function theorem. Its multiplier composed with the chart is the identity. At a collision of labels the same conclusion follows by taking a converging sequence of generic labeled points, extracting a converging subsequence of periodic points, and using the identity theorem at the limit. At $v=1$ the [contact law](MultiplierPoles.md) gives nonzero derivative for a satellite and a critical point for a primitive cusp. The latter has local degree two, since higher degree contradicts univalence on the inward side by rescaling to a half-plane. For primitive charts divide also by $1-v$, removing the singularity at one. The resulting derivatives after normalization are nonvanishing, locally bounded and one at zero. Normal families and Hurwitz give (4).

Let $K\ge1$ and $\eta^K=1$. Put $v=\eta(1+t)$ and $A=|g'_U(\eta)|$. When $A>0$ there is a second tangent chart $V$ with turn $\xi$ at the same parameter, and
$$
       \eta g'_U(\eta)=-Q\xi g'_V(\xi).
$$
For $\eta\ne1$ of order $q$ the second chart is the child with $\xi=1$, $Q=q^2$. At $\eta=1$ with $U$ a satellite, use its parent with $\xi$ of order $q$, $Q=q^{-2}$. These identities are the contact derivative law.

The number
$$
          L=1+Q+s_U/A+Q^2s_V/A
$$
satisfies $L\le C K^2$ in **both** cases. For the outgoing contact $s_U/A\lesssim q$ and $s_V/A\lesssim q^{-2}$ by (4), and $q\le K$. At the incoming contact $s_U/A\lesssim1$ and $s_V/A\lesssim q^3$, so $L$ stays bounded independently of the parent denominator.

For $|t|\le c_0/L$ the equation $g_V(\xi(1+w))=g_U(v)$ has a local solution
$$
                 w=-Qt+O(QL|t|^2),\qquad |w|\lesssim Q|t|.
$$
Indeed the two chart Taylor remainder bounds are $C s_U |t|^2$ and $C s_V |w|^2$ by Cauchy. On the disk of radius $c_1\min(1,A/(Q s_V))$ in $w$, the derivative of the second chart differs from its central value by less than half its modulus, for small enough $c_1$. Thus it is univalent by segment integration and its image contains a disk of radius comparable to $(A/Q)c_1\min(1,A/(Q s_V))$. This contains the desired first displacement for sufficiently small $c_0$. The inverse bound and substitution into the two Taylor formulas give the expansion.

If $g_U(v)$ is exterior, both $|1+t|$ and $|1+w|$ are at least one, so
$$
                  -|t|^2/2\le\Re t\le C L |t|^2 .
$$
At radius $r=|t|$ the allowed angular length is at most $C\min(1,K^2 r)$, increasing the constant to cover radii outside the inverse neighborhood. This is the extra factor at the simple poles.

## 3. Integrating the weak terms

Fix $2<u<3$. For each chart we claim
$$
 \int_{\substack{1<|v|<\rho\\g_U(v)\notin M}}
           \frac{|g'_U(v)|^2}{|1-v^K|^u}\,dm(v)
                          \le C_u K^{u-3}s_U^2.                     \tag{5}
$$
In disjoint neighborhoods $|v-\eta|<c_2/K$ of the $K$ roots, $|1-v^K|\gtrsim K|t|$ by the binomial expansion for small $c_2$. Use $|g'_U(v)|^2\lesssim A^2+s_U^2|t|^2$. The second term costs $O_u(s_U^2 K^{-4})$ per root and accounts for everything at a primitive cusp. For $A>0$, §2 bounds the first term by
$$
 C_u K^{-u} A^2\int_0^{c_2/K} r^{1-u}\min(1,K^2 r)\,dr
                              \le C'_u K^{u-4} A^2 .
$$
This follows by splitting at $K^{-2}$ or extending the upper limit to infinity. Sum over the roots and use $A\lesssim s_U$. Away from those neighborhoods, the denominator is bounded below for $0\le K\log|v|\le1$ and grows exponentially in $K\log|v|$ beyond that. The cost there is $O_u(s_U^2/K)$, proving (5).

By [PeriodTrace (5)](PeriodTrace.md), summing (5) over $U$ of period $p$ gives a bound by $C_u K^{u-3}a_p$ for the integral of the $u$th powers over the weak period-$p$ cycles, since $\sum_{U:p}s_U^2\le a_p$. Summed over $pK=n$ this tends to zero. Indeed the weights are bounded and tend to zero for each fixed $p$, and $\sum a_p<\infty$. The number of weak cycles over all periods belongs to every finite parameter $L^v$ by [Periods (10)](Periods.md). Thus by Hölder first in the cycle list and then over parameters as in [SingleTarget (4)](SingleTarget.md),
$$
 \left\|\sum_{pK=n}\sum_{\substack{C:p\\1<|\lambda_C|<\rho}}
               |1-\lambda_C^K|^{-1}\right\|_{L^s(B\setminus M)}
               \longrightarrow0\qquad(1\le s<u).                    \tag{6}
$$
Here $C:p$ denotes exact period $p$. This use of Hölder works above two since the only extra input it needs is the finite moment of the weak count.

## 4. The signed term and the area norm

Define
$$
 Q_m(c)=\frac1m\sum_{f^m(z)=z}\frac1{(f^m)'(z)}
       =[t^m]\log S^{[2]}(t,c)
$$
using [OrbitOrders (1)](OrbitOrders.md). Write $Q_{n/2}=0$ for odd $n$. We have
$$
 \begin{aligned}
 R_n&=\tfrac12 Q_{n/2}+C_n+W_n,\\
 |C_n|&\le C_\rho\sum_{pK=n,\ K\ge2}\rho^{3-K} I_p,\\
 |W_n|&\le\sum_{pK=n,\ K\ge2}\sum_{\substack{C:p\\1<|\lambda_C|<\rho}}
                                 |1-\lambda_C^K|^{-1}.
 \end{aligned}                                                      \tag{7}
$$
Indeed use [TraceProjection (1)](TraceProjection.md) in its totient form. For the summand with $k=2$ and $x=1/(f^{n/2})'(z)$ use the identity
$$
                  -\frac{x^2}{1-x^2}
                   =x-\frac{x}{1-x}+\frac{x^3}{1-x^2}.
$$
The sum of the middle terms vanishes by the fixed point index. The first terms give $Q_{n/2}/2$ after the factor $1/n$. For an exact period $p$ and $K=n/p$, the cycle weights for $k>1$ dividing $K$ are $\varphi(k)/K$, of total at most one. In the remaining fractions with common denominator $1-\lambda_C^{-K}$, the numerator moduli are $|\lambda_C|^{-K}$ for $k\ge3$ and $|\lambda_C|^{-3K/2}$ for the remainder at $k=2$. This proves the asserted bounds by splitting at $\rho$.

By [ProjectedTrace (1)](ProjectedTrace.md) the signed $Q_m$ are uniformly bounded. They tend to zero at each escaping parameter by the zero index and the decay of the absolute squared inverse sum in [OrbitOrders (11)](OrbitOrders.md), as in [SingleTarget §1](SingleTarget.md). Section 1 gives boundedness and pointwise convergence to zero of $C_n$ by geometric domination in $K$. Now use (6) for $W_n$ and let $u$ increase to three. This proves (2).

At infinity we give a uniform estimate directly from the quadratic. Let $r=|c|\ge2$ and $b\ge2$ satisfy $b^2-b=r$. Every periodic point has modulus at most $b$. For $|z|\le b$,
$$
 b^2-|f_c(z)|^2
 \le b^2-(r-|z|^2)^2
 =(b^2-|z|^2)(|z|^2-(r-b))\le (b^2-|z|^2)|z|^2 .
$$
If a periodic orbit reaches the boundary then every point has modulus $b$. Otherwise multiplying around the cycle gives $\prod |z_i|^2\ge1$. Hence $|(f^m)'(z)|\ge 2^m$ at each fixed point of $f^m$. The proper-divisor formula gives
$$
 \sup_{|c|\ge2}|R_n(c)|
        \le \frac{2^{n/2}/n+2^{n/3}}{2^n-1}.
$$
The term with $k=2$ uses weight $1/n$ and the other terms have a combined weight at most one. For $n\ge3$ we have $R_n=O(c^{-2})$ by [TraceProjection (3)](TraceProjection.md). Apply the exterior maximum principle to $c^2R_n(c)$ to get the further factor $(2/|c|)^2$. Thus $\|R_n\|_{L^2(\mathbb C\setminus M)}\to0$.

Finally change variables by $\Psi$ in this square integral and use [FilteredMoments (3)](FilteredMoments.md) with $m_{0,n}=0$ for $n\ge3$. Integrating the angular squares and then using monotone convergence in the radius gives
$$
              \int_{\mathbb C\setminus M}|R_n|^2\,dm
                          =\sum_{j\ge1}\frac{|m_{j,n}|^2}{j}.
$$
This proves (1). Neither (1) nor (2) requires exceptional nullity on the interior side of the boundary.

## 5. The endpoint at three

In fact $R_n$ is uniformly bounded in weak $L^3(B\setminus M)$. For the weak sum on the last line of (7), collect the terms of each chart $U$ into a nonnegative function $h_U$, extended by zero off the exterior. There is a uniform bound for the number of preimages in the smaller collar in any one chart by [WeakCycles §3](WeakCycles.md), from compactness of the normalized family. Also the chart image and $U$ lie in a disk $B_U$ of area at most $C m(U)$ by the derivative bound. For large $t$ we have
$$
 m\{h_U>t\}\le C m(U)\min(1/(K t^2),1/t^3).
$$
Indeed a preimage must lie within $C/(Kt)$ of some $\eta^K=1$. With the notation of §2 integrate $A^2\min(1,K^2 r)r+s_U^2r^3$ up to that radius and sum over $K$ roots, using $s_U^2\le m(U)$. For bounded $t>0$ the $t^{-3}$ estimate holds by support.

For a measurable test set $E$ of finite area let $\mathcal M$ denote the planar Hardy–Littlewood maximal operator. Integrate the distribution bound to get
$$
 \int_E h_U\,dm
 \le C m(U)^{1/3}m(E\cap B_U)^{2/3}
 \le C'\int_U(\mathcal M\mathbf1_E)^{2/3}\,dm .
$$
The last bound follows since $B_U$ contains $U$ and has comparable area. Sum using disjointness of the components. The maximal weak $(1,1)$ estimate gives $C a^{1/3} m(E)^{2/3}$ by integration over a set of measure at most $a$. This proves the asserted weak bound since the first two terms of (7) are uniformly bounded there.

For even $n$ the strong cube integral actually diverges. At $b=-3/4$ the period-two child has chart $v\mapsto-1+v/4$. By [MultiplierPoles (4)](MultiplierPoles.md) the residue of $R_n$ is $1/(2n)$. Use the fixed passage at this contact in [SingleWindow (6)–(7)](SingleWindow.md). There the limit $L_\sigma(0)$ is nonconstant entire in the phase $\sigma$, so choose a closed disk of positive radius less than $1/4$ on which $|L_\sigma(0)|>4$. Uniform passage convergence implies $|f_{b+h_N(\sigma)}^{2N}(0)|>3$ there for all sufficiently large $N$, hence these parameters are exterior. The phase images are disjoint by the exact identity $T_{h_N(\sigma)}=N-\sigma-i\pi C$ of that calculation. They have area comparable to $N^{-4}$ at distance comparable to $N^{-1}$ from $b$, by the expansion and derivative in that same formula. On them $|R_n|\ge c_n N$ for all large $N$ by the simple pole, with $n$ fixed. The contributions to the cube integral dominate a positive multiple of $\sum_N 1/N$.

This endpoint behavior uses the given quadratic family at a single contact. The vanishing in (1) rules out a bounded weighted square norm for any successful linear combination of these moments. It does not evaluate the surviving conjugate pairing.
