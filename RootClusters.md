# What a nonvanishing derivative remainder would require

Informal argument for review, 30 December 2026. Take the domains, Green functions, normalized area and torsion convention of [GreenChannels](GreenChannels.md),
$$
  P_0=c,\quad P_{j+1}=P_j^2+c,\quad F=P_n\ \text{or}\ cP_n,\quad R=F',
  \qquad V=V_n=\{|P_n|<4\},\quad g=g_V.
$$
Write $d$ for curvature $-1$ hyperbolic distance on $V$, $B_d$ for its balls and $h(z)=\operatorname{dist}(z,\partial V)$. All the roots of $R$ lie in $V$ for large $n$ by [CriticalShell §4](CriticalShell.md). Define
$$
  \Pi_Z(z)=\sum_{\alpha\in Z}g(z,\alpha),\qquad
  U(Z)=\int_V\Pi_Z\,dm=\sum_{\alpha\in Z}u_V(\alpha)
$$
for any sublist $Z$ of the roots with their multiplicities. We use the positive remainder formula of GreenChannels, and specifically two consequences of its proof.

* Integrating $\Pi_Z$ over any fixed finite family of attracting components costs $o(n)$. This is uniform in $Z$ by positivity and (20) of GreenChannels. Thus $U(Z)=o(n)$ if $\|\Pi_Z\|_{L^2(dm)}=O(n)$, by Cauchy–Schwarz on the remainder, exhaustion, the decreasing domains and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean).
* Uniformly on $V$ we have $\Pi_Z\le C n+\log^-|R|$. For any fixed $T$ the total torsion of all the roots within distance $T$ of the family $\mathcal U_n$ in (22) of GreenChannels is $o(n)$.

## 1. A local interaction bound and packing

For a nonempty list $Z$ put
$$
  s_Z(z)=\sum_{\alpha\in Z} e^{-d(z,\alpha)},\qquad
  m_Z(z)=\#(B_d(z,1)\cap Z),\qquad N=\#Z.
$$
We have
$$
  \boxed{\displaystyle
      U\big(\{\alpha\in Z:s_Z(\alpha)\le C n\}\big)=o(n)
                      \qquad(C\text{ fixed}) .}                    \tag{1}
$$
In particular for $1\le M\le N$ allowed to vary with $n$,
$$
  \boxed{\displaystyle
    M\log(eN/M)=O(n)
    \quad\Longrightarrow\quad
    U\big(\{\alpha\in Z:m_Z(\alpha)\le M\}\big)=o(n).}             \tag{2}
$$

To prove (1) let $Y$ denote the retained list and $K=\max_{\alpha\in Y}s_Y(\alpha)$ when it is nonempty. Then
$$
                       \|\Pi_Y\|_{L^2(dm)}\le C K.                 \tag{3}
$$
Indeed $s_Y\le e K$ within distance one of $Y$ by the triangle inequality. Since $\min(1,g(z,\alpha))\asymp e^{-d(z,\alpha)}$, on the boundary of that neighborhood $\Pi_Y\le C K$. Outside, the same holds by the maximum principle. Inside, all terms at distance at least one cost at most $C K$ in sum. At most $C K$ terms are at distance below one. Their squared sum in the sense of the square of their total is bounded by $C K\sum_{\alpha\in Y}g(z,\alpha)^2\mathbf 1_{d(z,\alpha)<1}$ by Cauchy–Schwarz. For each pole the integral in the last sum is $O(h(\alpha)^2)$ by disk coordinates and Koebe, comparable as an upper bound to the area of the corresponding unit hyperbolic ball. These balls overlap at most $C K$ times. Thus (3) and (1) follow.

For (2) put $Y=\{\alpha\in Z:m_Z(\alpha)\le M\}$. Each disk of radius $1/3$ contains at most $M$ of its entries, by comparing to the unit disk about any one of them. A ball of radius $l+1$ can be covered by $C e^l$ disks of radius $1/3$ by disjoint packing of radius $1/6$ disks and hyperbolic area. Thus
$$
       s_Y(z)\le \sum_{l\ge0} e^{-l}\min(N,C M e^l)
                     \le C' M\log(e N/M).
$$
Use (3).

## 2. Oscillation at a pole

For $z\in V$, take $f_z:\mathbb D\to V$ conformal, $f_z(0)=z$. Define the positive quantity
$$
    Q(z)=1+\log\left(
           64\big/\max_{|v|\le1/8}|F(f_z(v))-F(z)|\right).
$$
The definition is independent of the rotation of $f_z$. It is enough to have small oscillation loss at individual poles, even if other poles are arbitrarily close. More precisely
$$
    \boxed{\displaystyle
       U\big(\{\alpha\in Z:Q(\alpha)\le C n\}\big)=o(n)
                       \qquad(C\text{ fixed}).}                    \tag{4}
$$
In fact write $h_n^+$ for the positive harmonic extension used in GreenChannels. Then
$$
                  s_Z(z)\le C\big(Q(z)+h_n^+(z)\big)              \tag{5}
$$
at every point, so (4) follows by (1) since $h_n^+\le C n$. To prove (5), integrate on a radius to a maximizing point. At some $|v|\le1/8$ one gets $|(F\circ f_z)'(v)|\ge c e^{-Q(z)}$. Here $|f_z'|$ is bounded by an absolute constant by Cauchy, so $x=f_z(v)$ satisfies $|R(x)|\ge c'e^{-Q(z)}$. Since $d(z,x)$ is bounded,
$$
     s_Z(z)\le C s_Z(x)\le C'\Pi_Z(x)
                 \le C'\big(h_n^+(x)+\log^-|R(x)|\big).
$$
Now use Harnack.

For the full list $\mathcal Z$, a reverse bound is available,
$$
  Q(z)\le C\big(1+s_{\mathcal Z}(z)+\log^+(1/h(z))\big).             \tag{6}
$$
Indeed on $\partial V$ we have $|R|\ge1$ for large $n$ by the uniform exclusion for bounded targets in [CriticalShell §4](CriticalShell.md). At those boundary points $2^nG(c)$ stays uniformly positive, since $|P_n|=4$ while $|c|\le 3$ for large $n$. Hence
$$
                 \log|R|=h_n^+-\Pi_{\mathcal Z}.
$$
In disk coordinates the mean over $|v|<1/16$ of $g(f_z(v),\alpha)$ is at most $Ce^{-d(z,\alpha)}$. For poles at distance at least one this follows from Harnack, and for nearby poles integrate the translated logarithm on a bounded disk. At some $v$ in this range we therefore have $|R(f_z(v))|\ge e^{-C s_{\mathcal Z}(z)}$. Now $|f_z'(v)|\gtrsim h(z)$ by Koebe. Cauchy on the concentric disk of radius $1/8$ gives (6).

At every pole $h(\alpha)\ge e^{-Cn}$, since $|P_n(\alpha)|\le3$ for large $n$ by the same shell proof and $|P_n'|\le C^n$ throughout $V$ by the recurrence. Integrate on the shortest segment to its boundary. Consequently
$$
           n+Q(\alpha)\asymp n+s_{\mathcal Z}(\alpha).              \tag{7}
$$

### 2.1. A quantitative refinement

Let $\epsilon_n=m(V\setminus\mathcal U_n)=o(1)$ and
$$
   A_n=\int_{\mathcal U_n}\Pi_{\mathcal Z}\,dm=o(n).
$$
The latter follows from (20) of GreenChannels and its estimates on the selected components. For $Y\subseteq Z$,
$$
  U(Y)\le C\left(A_n+\epsilon_n \max_{\alpha\in Y}s_Y(\alpha)\right).
                                                                    \tag{8}
$$
Indeed integrate $\sum_{\alpha\in Y}\min(1,g(z,\alpha))$, which dominates a fixed multiple of $U(Y)$ after integration by the unit-ball estimate in (3). The integrand is at most $\Pi_{\mathcal Z}$ on $\mathcal U_n$ and is uniformly $O(K)$ elsewhere by the maximum principle argument for (3). Thus (1), (2) and (4) remain true with $O(n)$ replaced by $o(n/\epsilon_n)$ as the cutoff on $s$, $M\log(eN/M)$ or $Q$, respectively.

## 3. A common critical value to very high precision

Here is a necessary condition involving ordinary polynomial lemniscates. It does not require pairing the roots with centers.

Suppose $U(Z)\ge\delta n$ along a subsequence, with $\delta>0$ fixed. Choose a sufficiently small $\eta=\eta(\delta)>0$ and put
$$
             T=\eta n/\epsilon_n,\qquad T/n\longrightarrow\infty.
$$
We have $T\le N$ for large $n$ by (8), decreasing $\eta$ if necessary. The entries with $s_Z(\alpha)>T$ carry total torsion at least $3\delta n/4$, again by (8). For each such entry and **every regular level** $t$ between $T/16$ and $T/8$, the component $W$ of
$$
                       \{z:|R(z)|<e^{-t}\}
$$
containing the entry has the following properties, with $Y=Z\cap W$.
$$
 \boxed{\displaystyle
    B_d(\alpha,1)\subset W\Subset V,\qquad
    s_Y(\alpha)\ge T/2,\quad
    \#Y\ge T/2,\qquad
    \operatorname{diam} F(W)\le e^{-t/2}.}                          \tag{9}
$$
Regular levels omit only finitely many $t$. More explicitly $g(x,y)=\log\coth(d(x,y)/2)\ge2 e^{-d(x,y)}$. Throughout that unit ball we have $\Pi_Z\ge 2T/e$ and $h_n^+\le Cn$, so $\log|R|\le Cn-2T/e<-t$. The outer boundary of $V$ has $|R|\ge1$. The nonnegative potential $\Pi_{Z\setminus Y}$ is harmonic on $W$ and on its boundary is at most $\Pi_{\mathcal Z}\le Cn+t$. Use the maximum principle and $2s_{Z\setminus Y}\le\Pi_{Z\setminus Y}$ at $\alpha$.

For the diameter assertion each regular polynomial level is a finite union of smooth Jordan curves. Every bounded interior of a curve lies in the strict sublevel by maximum modulus, so $W$ has one boundary curve. Its length is at most $C\deg R$ since $V$ is bounded. Indeed each real coordinate has total variation bounded by its range times $2\deg R$, as every horizontal or vertical line meets the polynomial level in at most $2\deg R$ points by restriction. Integrate $F'=R$ around the curve and use maximum modulus on $F$ minus one boundary value. This proves (9) since $\log\deg R=O(n)$.

Put $w=F(\alpha)$. Take any regular radius $\rho$ for $F-w$ with $e^{-t/2}<\rho<e^{-t/3}$. The component of $\{|F-w|<\rho\}$ containing $W$ is compactly contained in $V$. Indeed at any $b\in\partial V$ we have $|F'(b)|\ge1$. On a disk of radius $e^{-C_1n}$ about $b$ all iterates through $P_n$ are bounded by five, by induction on the difference of two orbits starting with a displacement smaller than $12^{-n-2}$. Cauchy then bounds $|F''|$ on the half disk by $e^{C_2 n}$. On a smaller disk of radius $e^{-C_3 n}$ the derivative varies by at most $1/4$ from its central value. This gives injectivity there and $|F-F(b)|\ge e^{-C_3n}/2$ on its boundary. If $|F(b)-w|\le\rho$ any component whose closure meets $b$ therefore has no critical point and cannot contain $W$. This proves containment for both choices of $F$.

The polynomial maps the component containing $W$ properly onto the disk, with degree at least $1+T/2$ by Riemann–Hurwitz since the component is a Jordan disk. Thus one gets high degree on a single inverse component of an extremely small disk, in addition to closeness of the critical values.

### 3.1. Retaining large groups simultaneously

The following strengthens (9) using only positivity. Suppose
$$
                   \#Z\le \exp(L),\qquad 1\le L=O(n).
$$
One can first pass to a sublist of torsion at least $7\delta n/8$ on which
$$
    d(\alpha,\mathcal U_n)\longrightarrow\infty,\qquad
    h(\alpha)\ge e^{-C L}                                          \tag{10}
$$
uniformly. The distance condition follows by (22) of GreenChannels and a diagonal choice. For the boundary thickness use $u_V(\alpha)\lesssim\sqrt{h(\alpha)}$. Indeed inside the unit hyperbolic ball the integral is $O(h(\alpha)^2)$ by Koebe. Outside it, write $z=f_\alpha(v)$. Then $g(z,\alpha)\lesssim 1-|v|$ and $|z-\alpha|\lesssim h(\alpha)/(1-|v|)^2$ by growth. Integrate the bound $C\sqrt{h(\alpha)/|z-\alpha|}$ in a bounded disk. Discarding all $h<e^{-4L}$ therefore costs $O(e^{-L})$.

Use $Z$ henceforth for the resulting sublist, reducing $\eta$ as needed. Fix a regular level $T/16<t<T/8$ and partition $Z$ by the components $W$ of (9). We can retain a list $S\subseteq Z$ of torsion at least $\delta n/2$ satisfying the following assertions simultaneously.
* Every member has $s_Z(\alpha)>T$. Every occupied $W$ contains at least $cT$ entries **of $S$**.
* Every unit disk about an entry contains at least $cT/(1+L)$ entries **of $S$**. They all belong to the same $W$.
* In particular, with $L=C\log^3(2n)$ as in [ReturnDomains](ReturnDomains.md), the two counts are $\gtrsim n/\epsilon_n$ and $\gtrsim n/(\epsilon_n\log^3(2n))$, respectively. Every group has its common-value estimate (9).

Here is a deletion argument to keep both local counts valid at the end. First delete entries with $s_Z\le T$. Their torsion is at most $C(A_n+\epsilon_n T)$ by (8). On the rest successively delete a single entry if its current unit disk count is below $T/(1+L)$ or its current component count is below $T$. Stop when no deletion is possible. Let $Y_1,Y_2$ be the lists deleted by the two tests in that order of priority. A disk of radius $1/3$ contains at most $T/(1+L)$ entries of $Y_1$, since the earliest deleted one saw all later entries in that disk. The packing argument of (2) gives $s_{Y_1}\le CT$. Each $W$ contains at most $T$ entries of $Y_2$, by the same earliest deletion argument. On $W$ the contribution to $s_{Y_2}$ from outside $W$ is at most $(Cn+t)/2$ by the maximum principle as in (9), so $s_{Y_2}\le CT$ at all its entries too. By (8) the total cost is still at most $C'(A_n+\epsilon_n T)$. This proves the assertions on taking $\eta$ sufficiently small.

At every retained entry, $W$ contains a Euclidean disk of radius at least $e^{-C L}$ about the entry by (9), (10) and Koebe. On half this disk all derivatives of $F$ from order one through $\lfloor c_0 T/L\rfloor$ have modulus $\le e^{-t/2}$. This follows by Cauchy on $R$ and $\log T\le L$, with $c_0>0$ sufficiently small.

## 4. The consequence for the area limit

Let $a=m(M)$ and $J$ be the sum of the squared moduli of the roots with multiplicity. In our notation [CriticalShell (10)](CriticalShell.md) gives
$$
   \frac{J(P_n)-J(R)}{2n\log 2}
                 =a+\frac{U(\mathcal Z)}{n\log 2}+o(1).               \tag{11}
$$
Indeed $|R|\ge1$ off $V$ for large $n$ by the same boundary estimate and the absence of exterior roots. Inside $V$, $\log^-|R|=\Pi_{\mathcal Z}-h_n^++\log^+|R|$. The two correction integrals are $o(n)$ by GreenChannels and CriticalShell.

Put $\Lambda=\log(2n)$. If the left side of (11) fails to converge to $a$, along a subsequence $U(\mathcal Z)\ge2\delta n$ for some fixed $\delta>0$. By [ReturnDomains (1)](ReturnDomains.md) the hypotheses of §3 hold for $Z=E$ with $L=C\Lambda^3$. Thus there are sets of entries carrying at least $\delta n/2$ in total torsion, with every such entry satisfying all of the following for positive constants $c,C$.

* Its unit hyperbolic disk contains at least $c n/(\epsilon_n\Lambda^3)$ other retained entries, allowing multiplicities. Its distance to $\mathcal U_n$ tends to infinity.
* Its group contains at least $c n/\epsilon_n$ retained entries. They all lie in a common component of $\{|R|<e^{-t}\}$, with $t\ge c n/\epsilon_n$. Their values under $F$ differ by at most $\exp(-c n/\epsilon_n)$. The same component fits into a single inverse component of a disk of that order of radius under $F$, with mapping degree at least $c n/\epsilon_n$.
* On a Euclidean disk about the entry of radius $\exp(-C\Lambda^3)$, all derivatives of $F$ of orders one through $\lfloor c n/(\epsilon_n\Lambda^3)\rfloor$ are at most $\exp(-c n/\epsilon_n)$ in modulus.

Here $\epsilon_n=m(V_n\setminus\mathcal U_n)\to0$. In particular for a sufficient test independent of its rate, it would suffice to prove that **each** component of $\{|R|<e^{-A n}\}$ contains $O(n)$ roots of $R$, for one fixed $A>0$. Indeed all the groups above then lie in such components. It would also suffice to exclude the stated simultaneous derivative bounds on the indicated disks for a fixed sufficiently large $C$. Neither assertion is proved here. Eliminating the remainder would justify (11) with just $a+o(1)$ on the right. A finite evaluation of the resulting limit is a separate problem.

## 5. All components up to a nearly linear period cutoff

Set $s=1$ in [ReturnDomains](ReturnDomains.md), let $\mathcal B_n$ be the union of its open $U_b$, and keep the same $E$ as in its proof. For every fixed $\nu>1$,
$$
      \boxed{\displaystyle
      \sum_{\alpha\in\mathcal Z} e^{-\nu d(\alpha,\mathcal B_n)}
                                      u_V(\alpha)=o(n).}            \tag{12}
$$
Furthermore for every attracting component $H$ of period $q$ and center $a$,
$$
    \boxed{\displaystyle
          q\le n,\quad \log|D_{q-1}(a)|\ge C\Lambda^3
                \quad\Longrightarrow\quad
                    \overline H\subset\mathcal B_n .}                \tag{13}
$$
Here $D_j=\prod_{i=1}^j 2x_i$, $x_i=f_c^i(0)$. In particular, with $\mathcal A_n$ the union of all components of period $\le c_1 n/\Lambda^3$ for a sufficiently small absolute $c_1>0$, we have
$$
       \sum_{\alpha\in\mathcal Z} e^{-2d(\alpha,\mathcal A_n)}
                                      u_V(\alpha)=o(n).             \tag{14}
$$
Indeed for the remaining centers at these periods, $L_H=O(\Lambda^3)$ by [OrbitMinimum §8](OrbitMinimum.md), [FirstEntry (2)](FirstEntry.md) and the cubic bound. For $1\le i<q$ one has $1/|x_i(a)|\le C n^C |D_{q-1}(a)|$ by the prefix and suffix estimates. The last mark divided by the multiplier has modulus $1/(2|D_{q-1}(a)|)$ at the center. These components belong to $\mathcal U_n$, so combine (12) and GreenChannels (22).

For (12), the list outside $E$ costs $o(n)$ even without the weight. On each outer boundary of a return domain, (11)–(12) of ReturnDomains give
$$
        |R|\gtrsim |A/D|\,|D_{r-1}(b)|\,n^{-3}\sqrt R_*/Q_*
             \gtrsim n^{-6}\sqrt R_*/Q_*^2>1
$$
for large $n$, with notation there and $R_*=Q_*^{12}$ for its outer level. Thus $\Pi_E\le h_n^+$ on each such boundary, and throughout $\mathcal B_n$ by the maximum principle since no pole of $E$ is there. In particular $s_E(z)\le C n e^{d(z,\mathcal B_n)}$. Group the poles of $E$ by $j\le d(\alpha,\mathcal B_n)<j+1$. By (8) each group has torsion at most $C(A_n+\epsilon_n n e^j)$. Sum with weights $e^{-\nu j}$. Also every retained entry in §4 has distance at least $\log(1/\epsilon_n)-O(1)$ from $\mathcal B_n$, by the lower bound on $s_Z$.

For (13), use the base $b$ of period $p\mid q$ assigned to $a$ by ReturnDomains (7). At $a$ the scaled coordinate $u$ and **all** scaled returns $W_i=D x_{ip}$ have modulus at most 101 by periodicity. Join $a$ to any point of $H$ by a compact arc in $H$. The scaled returns converge periodically to a finite list of continuous phases uniformly along the arc. Indeed locally a fixed critical iterate enters a trapping disk on which $f_c^q$ is a strict contraction, uniformly on a neighborhood, and we can take a finite cover. Hence the supremum of the moduli including the limiting phases is attained and continuous on this arc.

A first crossing of 200 by this supremum while $|u|\le300$ is impossible. At $|w|=200$ the return $F_u(w)=w^2+u+E(u,w)$ has modulus greater than 200, so the next mark or limiting phase already violates the bound. And a first crossing of $|u|=300$ is impossible since $W_1=u+E(u,0)$. These bounds therefore hold on $H$, and by continuity on the closure for every finite mark. Since $R_*>300$, (6) of ReturnDomains gives (13).
