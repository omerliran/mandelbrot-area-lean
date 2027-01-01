# A Gaussian identity between two different orbit depths

1 January 2027. Informal proof. Let $P_0(c)=c$, $P_{r+1}=P_r^2+c$, $f_c(z)=z^2+c$, $dm=dA/\pi$ and
$$
 I_r(t)=\int_{\mathbb C} e^{-t|P_r(c)|^2}dm(c),\qquad
 A(v)=m\{G\le v\},\qquad a=A(0)=|M|/\pi .
$$
Here $G$ is the parameter Green function, zero on $M$. Put
$$
 T=3\pi^2/8,\qquad h=4^{-m},\qquad
 Q_m(c)=\frac{1-P_m(c)/2}{c+2},\quad m\ge1 .
$$
This is a polynomial. In fact $Q_1=(1-c)/2$ and $Q_{m+1}=(P_m+2)Q_m-1/2$.

## 1. The two scales

Let $m\to\infty$ and $D=K(m+1)$ with $K$ a positive integer, $K=o(m)$. For every fixed $\tau>0$,
$$
 \boxed{\displaystyle
 h\int_{\mathbb C} Q_m(c)^5
   \exp\left(-\frac{4\tau}{\pi^2 h^2}|P_{D-1}(c)|^2\right) dm(c)
     =\frac1{T^3}\sum_{\substack{q\ge1\\q\ {\rm odd}}}
             \frac{I_{K-1}(q^2\tau)}{q^6}+o(1).}                    \tag{1}
$$
Thus an integral at depth $K(m+1)-1$ recovers the ordinary Laplace transform at depth $K-1$, up to a fixed invertible average in the temperature. It works also when $K$ is fixed. The proof allows $K$ to vary all the way from one up to $o(m)$. The factor multiplying the Gaussian involves the **same** critical polynomials at the intermediate depth $m$.

For a second result assume $K\ge\log_2 m-C$, still with $K=o(m)$. Define
$$
 L_{m,D}(t)= h\int_{\mathbb C} Q_m(c)^5 e^{-t|P_{D-1}(c)|^2}dm(c).
$$
For any $t=t_m\ge1$ with $th^2\to0$ one has
$$
 \boxed{\displaystyle
 (1+\tfrac14\partial_t)L_{m,D}(t)
      =\frac8{405}\,A\left(\frac{4m\log2-\log t}{2^K}\right)+o(1).}    \tag{2}
$$
The derivative is evaluated at $t_m$ with the polynomial fixed. When $t_m\to\infty$, it may be omitted. For example
$$
 a=\frac{405}8\lim_{m\to\infty} L_{m,(m+1)^2}(m)
   =\frac{405}8\lim_{m\to\infty}
           \left(L_{m,(m+1)^2}(1)+\tfrac14 L'_{m,(m+1)^2}(1)\right).
                                                                      \tag{3}
$$
Here the square depth is an additional choice outside $K=o(m)$. The proof uses its exact remainders on division by $m+j+1$.

All the identities use real integrals by conjugation symmetry. For $K\ge3$ and $m$ sufficiently large, $5\deg Q_m\le 2^{D-1}-2$, so $L$ is a rational linear combination of entries of the first column of the [finite heat system](HeatSystem.md). Its temperature derivative is available from the same system. The constants in (1) and (2) are explicit, and in §7 we check the normalization and what remains to evaluate.

## 2. Stopping at a finite small value

We give the estimates controlling the parts of the parameter plane away from the selected centers. The two uses of a finite stopping time are different. For (1) the last value is already small. For (2) we also need to exclude trajectories which remain bounded up to the specified depth but have no sufficiently small return.

Write $\delta=4^{-l}$, $\xi=\sqrt\delta$ and take $|c+2|\le C_0\delta$ with $l$ sufficiently large. All constants in this section can depend on $C_0$. On the portion of the orbit used below we have
$$
            |\Im P_i|\lesssim\xi,\qquad |P_i|\le2+O(\xi^2).           \tag{4}
$$
Indeed the comparison function
$$
       R(u)=\operatorname{arccosh}\frac{|u-2|+|u+2|}{4}
$$
satisfies $|R(f_c(u))-2R(u)|\lesssim\xi$ as in [TipMass §1](TipMass.md#1-the-orbit-is-forced-to-visit-a-very-small-disk). Thus (4) holds up to and including a final mark $|P_n|\le B_0\xi$ for fixed $B_0$ since $R(P_n)=O(\xi)$. If $|P_n|\le 3$, it holds up to time $n-l$ instead.

Here are the cell bounds from [TipMass §§1–2](TipMass.md) with the thresholds made explicit. Choose a large $B$ and call a mark of modulus at most $B\xi$ small. An ordinary block starting at $c$ or immediately after a small mark begins within $O_B(\delta)$ of $-2$. Its first $l_0=l-C_B$ marks, when available, follow $-2,2,2,\ldots$ to within $1/10$. The allowed radius $2+O(\xi^2)$ only changes the elementary comparison over these $l_0$ steps by a bounded factor. Use the signs of the real parts of any extra ordinary marks and sectors of width $\pi/2$ at each nonterminal small mark.

For a pair $c,c'$ in a common cell, the product of $|P_i(c)+P_i(c')|$ over an ordinary block of length $l_0+j$ ending just before a small visit is at least $b\delta^{-1}\lambda^j$, and every ordinary prefix of length $u$ gains at least $b'\lambda^u$, where $\lambda>\sqrt 2$ and $b,b'>0$. To recall the proof, for the fixed point $\beta$ close to two use the metric factor $|z^2-\beta^2|^{1/2}$. The derivative in this metric is $2|z|/|z^2+c+\beta|^{1/2}$. It exceeds $1.9$ on ordinary marks and is at least $2(1-O_B(\xi^2))$ on the forced part. The initial metric factor is $O_B(\xi)$ and the terminal one is bounded below. For prefixes use the last mark of modulus at most $3/2$ if present, gaining a factor of order $\xi^{-1}$ up to it. Its derivative costs at most the reciprocal of $2B\xi$ in the lower estimate, and the following ordinary derivatives have modulus at least three. Pairing the products by geometric means costs cosines of angles $O_B(\xi)$ on the forced part and at most $\arcsin(C/B)$ on the remaining marks, by (4). Discard the null algebraic coincidences with $\pm\beta$.

If all preceding small visits exceed $D_0\delta$ for sufficiently large constant $D_0$, the reciprocal bracket in
$$
 P_k(c)-P_k(c')=(c-c')H_k\left(1+\sum_{i=1}^k H_i^{-1}\right),
      \qquad H_i=\prod_{v<i}(P_v(c)+P_v(c'))
$$
is bounded away from zero at every terminal $k\ge l_0$. On the first block the bracket tends to $2/3$ by the prefix estimates and termwise convergence. After small visit $i$ the total absolute cost of the reciprocals up to the next visit is at most $C_B(bD_0)^{-i}$ by the sector and product bounds.

Stop at the first small visit $s$ of size at most $D_0\delta V_s$, where $V_i\ge1$ are prescribed thresholds. If the successive ordinary lengths are $l_0+j_i$ and $J_*=\sum j_i$, the diameter and number of cells are bounded respectively by
$$
 C_B D_0\delta^2\frac{V_s}{(bD_0)^{s-1}\prod_{i<s}V_i}
                      \lambda^{-J_*},\qquad 4^{s-1}2^{J_*}.           \tag{5}
$$
Use either $V_i=E$ for all $i$, or $V_1=E$, $V_{i+1}=2V_i^2$, with $E\ge1$. In both cases $V_s/\prod_{i<s}V_i\le 2^{s-1}E$. Squaring diameters and summing, with $D_0$ increased once, gives area $O(E^2\delta^4)$. For fixed $E$ the part with $j_1>j_*$ has the further saving $(2/\lambda^2)^{j_*}$. If the first small mark exceeds $L\delta$ with $L>D_0 E$, the first sector factor improves by $L/(D_0E)$, so the area improves by the square of that factor.

In particular whenever $0<y\le B_0\sqrt\delta$ we have, **at any time $n$**,
$$
 m\{|c+2|\le C_0\delta,\ |P_n(c)|\le y\}
                   \lesssim \delta^4+y^2\delta^2 .                   \tag{6}
$$
Choose $B>B_0$ and $E=\max(1,y/(D_0\delta))$ in the constant case. There is a stop by time $n$. If $y/\delta$ is bounded we can confine the first small mark, up to arbitrarily small area in units of $\delta^4$, to $|P_{l+j}|\le L\delta$ with $|j|\le j_*$ for fixed $L,j_*$.

### When the terminal value is only bounded

For $n\ge l(\log_2l-C_1)$ we obtain
$$
    m\{|c+2|\le C_0\delta,\ |P_n(c)|\le3\}
                           \lesssim_{C_1}\delta^4                    \tag{7}
$$
and the same finite selection as after (6). If $n\ge (l/4)\log_2 l$ the bound $O(\delta^4 e^{2l^{7/8}})$ suffices.

To prove these assertions, use the growing thresholds through time $n-l$ and let $r$ be the first index with $D_0\delta V_r\ge B\xi$. A small visit of this index would force a stop. If no stop occurs, count the $s<r$ small visits before time $n-l$ and let $u$ count the final ordinary marks among $P_0,\ldots,P_{n-l-1}$. Then
$$
 J_*+u=n-l-s(l_0+1).
$$
At fixed lengths there are at most $4^s 2^{J_*+u}$ cells, of diameter at most $C_B(bD_0)^{-s}\lambda^{-J_*-u}$ by the prefix estimates and the bounded terminal value at time $n-l$. For $J_*+u\ge H l$, choose $2/\lambda^2<\theta<1$, factor $\theta^{Hl}$ out of the area sum and sum the remaining geometric bounds over all lengths. Increase $D_0$ once for this choice of $\theta$. Choose $H$ with $\theta^{Hl}=o(\delta^4)$.

Now $\log V_i=2^{i-1}\log(2E)-\log2$. For the first regime take $E$ a sufficiently large constant so that $r\le\log_2l-C_1-H-3$ eventually. For the second take $E=\exp(l^{7/8})$, giving $r\le(\log_2 l)/8+O(1)$. In either case the required $J_*+u\ge Hl$ follows. Adding the stopped part proves the estimates.

## 3. The surviving parameters in one chart

Work first on each compact annulus $0<c_0\le |x|\le c_1$, $x=(c+2)/h$. By [TipMass §3](TipMass.md#3-the-centers-that-carry-the-mass),
$$
 P_{m+j}(-2+hx)\longrightarrow 2\cos(2^j\sqrt{2x/3})
$$
locally uniformly for fixed integer $j$. The roots of the limiting function are simple and occur at $x_{jq}=Tq^2 4^{-j}$, $q$ positive odd. They are distinct over all the labels. For a fixed label put
$$
 \begin{gathered}
 p=m+j+1,\qquad b=-2+h(x_{jq}+o(1)),\qquad P_{p-1}(b)=0,\\
 J=(f_b^{p-1})'(b),\qquad
 \Delta=(J P_{p-1}'(b))^{-1},\qquad c=b+\Delta w.
 \end{gathered}
$$
Use the real zero $b$ near the indicated point. The derivative limits in that reference give
$$
 Jh\longrightarrow (-1)^{(q+1)/2}\frac{2\cdot4^j}{\pi q},\qquad
      \Delta/h^2\longrightarrow x_{jq}4^{-j}.                       \tag{8}
$$
Thus the finite selection of §2 with $\delta=h$ gives a finite list of these disks with $|w|$ bounded, up to arbitrarily small normalized area. This follows by local inversion at the simple zeros. Distinct disks in any fixed finite list are eventually disjoint.

Put $Z_i=J f_c^{ip}(0)$. By the same orbit expansion as [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape), for every $\eta>0$ on bounded $w$-disks we have
$$
 \mathcal T_w(Y)=J f_c^p(Y/J)
       = Y^2+w+O\big(h(1+|Y|^4)\big)
                   \quad (|Y|\le 2^{(1-\eta)m}).                     \tag{9}
$$
For detail, the first input after squaring differs from $b$ by $\Delta w+Y^2/J^2$. Successive discrepancies up to step $s\le p$ are $O(4^s h^2(1+|Y|^2))$, by the derivative bound four at the central marks, summing the parameter increments and quadratic errors. This closes by induction since $4^p h^2(1+|Y|^2)=o(1)$. At the final step the two linear contributions after multiplying by $J$ are $w$ and $Y^2$. The quadratic remainders sum to the stated error. In particular for fixed $i\ge1$, $Z_i=\mathcal T_w^i(0)\to P_{i-1}(w)$ locally uniformly with its first derivative.

There are two further consequences.

* For $w\in M$ and $1\le i=o(m)$ we have $Z_i=P_{i-1}(w)+o(1)$ uniformly. While the difference is below one, its next value is bounded by five times itself plus $O(h)$ by (9). For almost every $w\in M$ this convergence holds uniformly over **all** $i$. Indeed by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) it suffices to take an attracting parameter. Choose a disk in the basin around one point of its cycle on which the return is a strict contraction into the disk, reached by a finite critical prefix. The perturbed return satisfies the same bounds with a common contraction constant by convergence on compact sets. The differences there are controlled by a geometric series, and the finitely many intermediate maps converge uniformly.
* For every fixed $L$, if $D/p\to\infty$, the area in $w$ on a compact subset of the exterior of $M$ for which $|P_{D-1}(c)|\le Lh$ tends to zero. Here $D$ need not be a multiple of $p$. This is the finite terminal version of the restart in TipMass §4. Fix a large $i$ first and $d=2^{i-1}$. On the compact subset $P_{i-1}(w)=\Phi(w)^d(1+o(1))$ where $\Phi$ is the exterior map. Thus $O(d^2)$ disks of radius $c_*/d$ suffice, with $c_*$ small, on each of which $Z_i$ has values in a sector of width $\pi/2$, modulus at least $e^{\gamma d}$ and lower Lipschitz bound $e^{\gamma d}$ for some $\gamma>0$ and all sufficiently large $m$. This follows by the local uniform convergence at fixed $i$ and the same estimates for values and derivatives of $\Phi^d$ as in that proof. At time $ip$ the mark $u=Z_i/J$ is small for large $m$. Immediately after it the difference quotient of the new marks in the parameter variable is
$$
       1+\frac{Z_i(w)+Z_i(w')}{J^2\Delta}
                    \frac{Z_i(w)-Z_i(w')}{w-w'} .
$$
Its modulus is at least $c e^{2\gamma d}$ since $J^2\Delta\to3/2$. Restart (5) after this mark with constant $E\ge\max(1,L/D_0)$. Estimate (4) is available all the way through the terminal mark, which guarantees the stop. The absolute sum of the subsequent reciprocals is bounded independently of $i,m$, while the initial one in the bracket has been replaced by this large quotient. Hence the sum of squared diameters improves by $O(e^{-4\gamma d})$. Divide the area by $|\Delta|^2$ to return to $w$. The upper limit is $O(d^2 e^{-4\gamma d})$, which tends to zero as $i$ grows.

## 4. Proof of the identity between depths

On any of these disks $h Q_m(c)$ tends to
$$
             \frac{1-\cos(\pi q\,2^{-j-1})}{x_{jq}} .
$$
For $j=0$ this is $1/(Tq^2)$. First limit the terminal value to $|P_{D-1}|\le Lh$ by a continuous cutoff which is one up to $Lh/2$. On a subsequence where $K$ is bounded take $K$ fixed. On one where $K\to\infty$ discard the exterior of $M$ in bounded $w$-disks by the restart above, exhausting it by compact subsets.

If $j=0$ then $D=Kp$, so on the part retained we have
$$
                 P_{D-1}(c)/h=Z_K/(Jh),
               \qquad Z_K=P_{K-1}(w)+o(1).
$$
If $j\ne0$ then $p\nmid D$ eventually since $D-Kp=-Kj$, nonzero of modulus $o(m)$. At any nonzero remainder $1\le s<p$ the orbit starting at a bounded $Z_i/J$ differs from $f_b^s(0)$ by $O(4^s h^2)$ by the discrepancy estimate in (9). The central values for $1\le s<p$ are bounded away from zero for each fixed label. Indeed up to $s\le m-C_2$ they track $-2,2,\ldots$ within $1/10$ for large fixed $C_2$. In the remaining bounded set of offsets use the nonvanishing of the earlier cosine values. Thus the cutoff gives no contribution from $j\ne0$. For fixed $K$ the same argument uses the bounded finite list of $Z_i$ on the whole compact disk, including $Z_0=0$.

The measure factor is $h^{-4}|h Q_m|^5 dm(c)$ in absolute value. At $j=0$ the change to $w$ gives a limiting factor
$$
           (Tq^2)^{-5}(Tq^2)^2=\frac1{T^3q^6}.
$$
The sign of $J$ disappears in the Gaussian. When $K\to\infty$ the elementary escape bound gives
$$
    \int_{\mathbb C\setminus M} e^{-q^2\tau |P_{K-1}(w)|^2}dm(w)\to0
$$
by dominated convergence. Thus the full integral over $w$ is valid in both cases. For fixed $q$ the cutoff can be removed by sending $L\to\infty$. All $I_r(q^2\tau)$ are bounded uniformly in $r,q$ since $|P_r(w)|\ge |w|$ for $|w|\ge 2$.

### Tails for (1)

For $|c+2|\le h$ we have $|h Q_m(c)|\lesssim1$ by the locally uniform cosine limit and analyticity at $-2$. For $|c+2|\ge h$ and $|P_{D-1}|\le2$, all earlier marks have modulus at most two by escape, so
$$
               |h Q_m(c)|\le 2h/|c+2| .
$$
Take $1\le L\le h^{-1/4}$ and consider $|P_{D-1}|\le Lh$. On annuli $\delta/4\le |c+2|\le\delta$ from $\delta=h$ up to a fixed small radius, (6) bounds the normalized absolute integral without the Gaussian by
$$
        C h^{-4}(h/\delta)^5(\delta^4+L^2 h^2\delta^2)
              \le C(1+L^2)h/\delta .
$$
Outside the fixed small disk the bound is $O(h)$. Inside $|c+2|\le h$ the bound is $O(1+L^2)$, and for any fixed $0<\epsilon<1$ inside $|c+2|\le\epsilon h$ it is $O(\epsilon^4+L^2\epsilon^2)$ by (6), rounding $\delta$ up by at most a factor four. These estimates give tightness in $x$ at fixed $L$. Summing the terminal bands with $L$ dyadic and using the Gaussian on each band makes their tails uniformly small. For $h^{3/4}\lesssim |P_{D-1}|\le2$, even the bound $O(h^{-4})$ is sufficient before Gaussian suppression. For $|P_{D-1}|>2$ all earlier marks are at most its modulus, and the area through modulus $R\ge2$ is at most $R^2$ by escape. The bound $|hQ_m|\lesssim1+|P_{D-1}|$ gives the remaining tail.

These bounds justify the passage from any finite list to the full series. More explicitly, on a fixed compact annulus and with the terminal cutoff in force, §2 discards arbitrarily little normalized mass by retaining a finite list of bounded disks. One may enlarge this list and the disk radii before passing to the limit. The resulting model tails are summable by the uniform bound on $I_r(q^2\tau)$ and $\sum q^{-6}<\infty$. This proves (1). It also proves (1) for $K=m+1$ since division of $(m+1)^2$ by $m+j+1$ has fixed remainder $j^2$ eventually, and the all-time estimate of §3 applies almost everywhere on $M$.

## 5. Where bounded terminal values stop

We prove (2) and (3) with a common calculation. Put $n=D-1$,
$$
          g_m=4m(\log 2)2^{-K},\qquad
          s_m=g_m-2^{-K}\log t,\qquad
          B_t(y)=(1-|y|^2/4)e^{-t|y|^2}.
$$
Here $g_m$ stays bounded and $0\le s_m\le g_m$ eventually. Take a subsequence where $g_m\to g$ and $s_m\to s$. On each fixed chart of §3, write $E_n=\{|P_n(c)|\le3\}$. We show on bounded $w$-disks, in $L^1(dm(w))$,
$$
 \begin{aligned}
   \mathbf1_{E_n}&\longrightarrow\mathbf1_{\{G(w)\le g\}},\\
   \mathbf1_{E_n} B_t(P_n(c))
            &\longrightarrow \mathbf1_{\{j=0\}}\mathbf1_{\{G(w)\le s\}} .
 \end{aligned}                                                       \tag{10}
$$
The first line holds also with $n$ decreased by $o(m)$ steps. For $t\to\infty$ the factor $1-|y|^2/4$ in the second line can be omitted.

We use the following relative form of (9). Let $R_i=\exp(2^{i-1}G(w))$. For fixed $\eta>0$, uniformly where $i=O(\log m)$ and $R_i\le 2^{(2-\eta)m}$,
$$
                    Z_i=P_{i-1}(w)+o(R_i).                          \tag{11}
$$
Indeed $|P_{a-1}(w)|\le4R_a$, and outside $M$ the difference from $\Phi(w)^{2^{a-1}}$ has modulus at most three. See [TipLattice §1](TipLattice.md#1-many-consecutive-returns). Until the last step $R_a\le R_i^{1/2}$, so (9) applies with smaller margin as long as the relative errors are at most one. These errors start at $O(h)$ and the next is at most nine times the previous plus $C h R_i$ since $R_{a+1}=R_a^2$. The cost of iteration is polynomial in $m$ and $hR_i$ is exponentially small. This proves (11).

### Above the cutoff

Suppose first $g>0$ and $G(w)>g$. Then $K=\log_2 m+O(1)$. Except at the countably many level circles of equality choose an integer $b_*>0$ so that at $i=K-b_*$,
$$
       \log 2<\lim\frac{\log R_i}{m}
                =2^{-b_*}(2\log 2)G(w)/g<\log4 .
$$
If $g=0$ and $G(w)>0$, pass to a further subsequence on which $m2^{-\lfloor\log_2m\rfloor}$ converges. Choose $i=\lfloor\log_2m\rfloor+b$ for a fixed integer $b$ to get the same strict bounds, excluding again countably many circles. Now $K-i\to\infty$. Work on compact subsets of the strict shells.

By (11) the mark $u=Z_i/J$ is $(1+o(1))\Phi(w)^{2^{i-1}}/J$ there, with $|u|$ exponentially small but exponentially larger than $2^{-m}$. At least $m-o(m)$ steps remain even if the horizon was shortened by $o(m)$. If the terminal mark has modulus at most three, the comparison preceding (4) implies
$$
       |\Im u|\lesssim R(u)\lesssim 2^{-m}+2^{-(D-ip-o(m))}=o(|u|).
$$
The last estimate uses the strict margin above $\log 2$. Since $J$ is real, this forces $|\sin(2^{i-1}\arg\Phi(w))|=o(1)$. In the exterior coordinate the angular fraction tends to zero uniformly in the frequency, and the inverse Jacobian is bounded on these compact annuli. Exhaust the shells and use zero area of each positive equipotential. This gives the upper exclusion in (10), including the case $g=0$ by the subsequence principle.

### Below the cutoff

When $g>0$, first work on compact sublevels strictly below $g$. At $i=K$ we have $R_K\le 2^{(2-\eta)m}$ for some $\eta>0$. Thus $Z_K/J$ tends to zero exponentially by (11), and $|Z_{K-1}|\lesssim 2^{(1-\eta/2)m}$. The exact time $D=Kp-Kj$ gives three cases.

* For $j=0$ the mark is $Z_K/J$. On $M$ its modulus is $O(h)$, so $B_t$ tends to one. For $0<G(w)<g$ fixed, the exponent $t|Z_K/J|^2$ is
$$
            (1+o(1))(\pi q/2)^2
                         \exp(2^K(G(w)-s_m)).
$$
Thus the second cutoff is at $s$, with the zero level included even when $s=0$.
* For $j<0$ advance $-Kj=o(m)$ steps from $Z_K/J$. The initial exponential smallness and $c+2=O(h)$ give convergence to two, since $-Kj\to\infty$.
* For $j>0$ advance $p-Kj$ steps from $Z_{K-1}/J$. By the discrepancy estimate of (9) the error relative to the central orbit is $O(4^p h^2(1+|Z_{K-1}|^2))=o(1)$. This central mark tends to two as its distance in time before the return goes to infinity and it is long past the first step. Equivalently the error relative to the orbit at $-2$ is $O(4^{p-Kj}h)=o(1)$.

In the last two cases $B_t$ tends to zero uniformly for $t\ge1$. A horizon shift of $o(m)$ still gives a bounded surviving mark of modulus at most $2+o(1)$. Indeed just after the return the same comparison with the orbit at $-2$ applies, and just before it use the central orbit of $b$, all of whose marks have modulus at most two.

When $g=0$ the lower inclusion is needed only on $M$. The all-time bound of §3 handles almost every $w$ there. All the partial blocks then follow the corresponding central marks to $O(h)$ after the first step, by (9). For $D=(m+1)^2$, $D\bmod p=j^2$ for every fixed $j$ eventually. The central mark for remainder one tends to $-2$, and for any fixed remainder at least two it tends to two. Both give $B_t\to0$. At remainder zero ($j=0$) use $th^2\to0$ again. This proves (10) by bounded convergence off negligible sets. In particular no statement about the time taken to approach the attracting cycle uniformly in $w$ was needed.

## 6. Summing the disks

On $\{|P_n|\le3\}$ the same bounds on $|hQ_m|$ as in §4 hold up to constants. To control the tails in $x$, take annuli $\delta/4\le|c+2|\le\delta$ with $\delta=4^{-l}$.

* For $l$ sufficiently large and $l\le m+m/\log m$ use (7) with one fixed $C_1$, as follows by evaluating $n/l-\log_2 l$ at the upper end. The resulting bound for the normalized absolute integral is $O(h/\delta)$ for $\delta\ge h$ and $O((\delta/h)^4)$ for $\delta<h$.
* For $m+m/\log m<l\le3m$ use the cruder estimate after (7). The sum of $(\delta/h)^4 e^{2l^{7/8}}$ here tends to zero. Inside distance $4^{-3m}$ use the trivial disk area and bounded $hQ_m$. Outside a fixed neighborhood of the tip the cost is $O(h)$.

These estimates remain valid for a horizon shortened by $o(m)$, still using $Q_m$. Thus we may apply the finite selection of (7) and then (10) as in §4. For the second line of (10) only $j=0$ remains and it gives
$$
          \frac{A(s)}{T^3}\sum_{q\ {\rm odd}}q^{-6}=\frac8{405}A(s)
$$
by $\zeta(6)=\pi^6/945$. For the first line, even with the absolute weight $|hQ_m|^5$, the leading integral is unchanged on shortening the horizon by $o(m)$ since the chart limit and $g$ are unchanged. To see this comparison directly, on any compact annulus use one common finite list of charts enlarged to capture all but arbitrarily small normalized area at both horizons. Integrate the difference on the fixed disks by (10). The tails just estimated are uniform.

For $3<|P_n|\le m$ we are in $\{|P_{n-r}|\le3\}\setminus E_n$ with $r=O(\log\log m)$ by repeated escape. Indeed once $|P_i|>3$ it is at least $|c|$, and the next modulus is at least $|P_i|^2/2$. The difference therefore costs $o(1)$ by the first line of (10) and the comparison just proved. For $|P_n|>m$ use $|hQ_m|\lesssim1+|P_n|$, the area bound $R^2$ through modulus $R$ and exponential suppression. This completes the summation for (2) and (3). The derivative under the integral is justified by the Gaussian tails at each fixed depth. The subsequence notation can be removed since $A$ is continuous on $[0,\infty)$, by continuity from above at zero and zero area of positive equipotentials.

## 7. Recovering the previous temperature

Call the left side of (1) $V_{m,K}(\tau)$. For $\tau\ge \tau_0>0$ it is uniformly bounded by the proof of §4 in absolute weight at $\tau_0$. The model series has the same property. Möbius inversion now gives
$$
   I_{K-1}(\tau)= T^3\sum_{q\ {\rm odd}}\frac{\mu(q)}{q^6}
                                      V_{m,K}(q^2\tau)+o(1).          \tag{12}
$$
Apply (1) for each fixed $q$, use the common bound for the tail and use $\sum_{q\mid n}\mu(q)=\mathbf1_{n=1}$. The filter after dividing by $8/405$ and its inverse have absolute operator norms bounded respectively by one and $(\sum_{q\ {\rm odd}}q^{-6})^2$. In particular the first test at $K=1$ has the fully evaluated limit
$$
          \lim_m V_{m,1}(\tau)=
               T^{-3}\tau^{-1}(1-2^{-8})\zeta(8),
$$
because $I_0(t)=1/t$. This checks the extra two powers of $q$ from the Gaussian.

There is a direct independent check at a positive argument of (2). For $\Psi(u)=u-1/2+\sum_{j\ge1}b_j u^{-j}$ the exterior area theorem gives
$$
            A(s)=e^{2s}-\sum_{j\ge1}j b_j^2 e^{-2js}.
$$
The $b_j$ are rational and the tail beyond $J$ is at most $e^{-2(J+1)s}$ when $s>0$. Taking $K=\log_2m+O(1)$ and varying $\log t$ gives a transition from this positive-height profile to $A(0)$.

The collapse of the entire grid to one index $j=0$ uses the exact return time in $P_{D-1}$ and the cosine limit of the same recurrence at time $m$. For example the monomial iteration $c\mapsto c^{2^r}$ does not cancel the pole at $-2$ in $Q_m$. In (12) we can invert the average. Its evaluation remains open. When $K$ grows, (1) still requires integrals at growing depths. At zero height (2) still requires the endpoint of the exterior area series. We have no independent finite evaluation of that endpoint.
