# Distinct groups of roots for large complex times

Informal argument for review, 29 December 2026. Use the notation of [ClockTrace](ClockTrace.md). Write $s=t/2$ and
$$
       \Pi_{i,j}=\prod_{i\le k<j}P_k,\qquad
       R_m(s,c)=2^{-m}Q_m(2s,c)=\sum_{i=0}^m s^i\Pi_{i,m}.
$$
The normalization makes $R_m$ monic in $c$. The following conclusions hold, for example, for $|s|>2^{20}$. The threshold is chosen for convenient inequalities.

* Each root in $c$ is simple. The roots come in $m$ disjoint groups, of sizes $1,2,\ldots,2^{m-1}$ with successive sizes doubled.
* The convergence $V_m(2s)\to\ell+a\log|2s|$ is locally uniform with **every fixed derivative**. In particular
$$
   \boxed{\displaystyle
    \lim_{m\to\infty}
         -\frac1m\sum_{\xi:R_m(s,\xi)=0}
                \bar\xi\,\frac{s\,\partial_s R_m(s,\xi)}
                              {\partial_c R_m(s,\xi)}
          =a.}                                                       \tag{1}
$$
* Each individual group at large index recovers the area after circular averaging. The proof does not use the exceptional-nullity result for this last assertion.

We identify the contribution of the negative Laurent powers. Section 5 gives a sharper version of (1). Up to $O(1/m)$ its left side is the average of the first $m$ outer areas $m\{|P_k|<4\}$.

## 1. Finding every root on one of the sheets

Fix $s_0$ of modulus $R\ge2^{20}$. Vary $s$ in $|s-s_0|<R/8$. At each $k$, $0\le k<m$, take the $d_k=2^k$ inverse branches of $P_k$ over the disk
$$
                         |z+s_0|<R/2,\qquad z=P_k(c).
$$
These exist and are disjoint by [the critical value bound](DerivativeList.md). Recall that for a level larger than two, the connected set $M$ contains all roots in one sublevel component. The proper polynomial map of that component onto the disk has full degree and all the critical points, by simple connectivity and Riemann–Hurwitz. Thus all critical values have modulus at most two.

Within each branch we have
$$
   |c|\le 2R,\quad |P_i|\le 2\sqrt R\ (i<k),\quad
                    |P_i|\ge R^2/8\ (i>k).
$$
Indeed once the modulus exceeds four the orbit grows at least by squaring and dividing by two, since the first such point already has modulus at least $|c|$. Use $R/2<|P_k|<3R/2$. In particular the regions for different $k$ are also disjoint.

After division by $s^k\Pi_{k+1,m}$, the root equation becomes
$$
   0=z+s+E,\qquad
   E=z\sum_{j=1}^k\frac{\Pi_{k-j,k}}{s^j}
      +s\sum_{j=1}^{m-k-1}\frac{s^j}{\Pi_{k+1,k+1+j}} .           \tag{2}
$$
Even for $|s-s_0|\le R/4$ the geometric sums give $|E|\le10\sqrt R$, using ratios $8/(3\sqrt R)$ and $10/R$. Rouché on the $z$ disk for $|s-s_0|<R/8$ gives one simple root, varying holomorphically in $s$. The sum of the counts is $2^m-1$, the full degree. Moreover at fixed $z$ in a branch, $|\partial_s E|\le80/\sqrt R<1$ in the smaller $s$ disk by Cauchy. Hence two distinct $s$ there cannot give the same $c$. All of the root functions are univalent and have disjoint images on the same disk.

## 2. Why the first derivative converges at a fixed time

Label the roots locally by $\xi_i(s)$. From the disjointness and the change of variables just proved,
$$
             \int_{|s-s_0|<R/8}\sum_i|\xi_i'(s)|^2\,dm(s)
                         \le4R^2.                                  \tag{3}
$$
In particular the sum of the squared moduli of every fixed positive order of derivative is bounded independently of $m$ on the disk of half this radius, by submean and Cauchy. Put $\delta_i(s)=\xi_i(s)-\xi_i(s_0)$. Integration on straight segments gives the same local bound on $\sum_i|\delta_i|^2$. Thus
$$
 V_m(2s)=V_m(2s_0)+\Re\left(\frac1m\sum_i\overline{\xi_i(s_0)}
                     \delta_i(s)\right)+\frac1{2m}\sum_i|\delta_i(s)|^2.
$$
The last term and every fixed derivative are locally $O_R(1/m)$ by Cauchy–Schwarz. The remaining function of $s$ is harmonic and converges in local $L^1$ to $\ell+a\log|2s|$ by [ClockTrace (2)](ClockTrace.md). Interior estimates for harmonic functions prove the stated convergence with derivatives.

Apply $2s\partial_s$ with the Wirtinger derivative to get (1) by implicit differentiation. Also, locally at $s_0$,
$$
    \frac1m\sum_i\overline{\xi_i(s_0)}
                (\xi_i(s)-\xi_i(s_0))
              \longrightarrow a\log(s/s_0)                         \tag{4}
$$
with the branch zero at $s_0$, since the holomorphic function is determined by its real part and the value at the base point. No assertion of uniform control for $s_0$ approaching a critical time is used.

## 3. A single group after angular averaging

For each $k<m$ there is one univalent map $X_{m,k}$ of $|\eta|>(2^{20})^{1/d_k}$, with leading term $\eta$, such that the roots in group $k$ are
$$
                 X_{m,k}(\eta),\qquad \eta^{d_k}=-s.              \tag{5}
$$
In detail let $Y_k$ be the exterior inverse of $P_k^{1/d_k}$, normalized by $Y_k(u)/u\to1$ at infinity. It exists for modulus greater than $2^{1/d_k}$ by the connected-sublevel argument. For each $\eta$ in (5) take the inverse sheet in §1 that has $c=Y_k(\eta)$ at $z=-s$, and then take its unique perturbed root. This defines a single holomorphic function by local uniqueness and continuity of the sheet. The estimate
$$
                 |P_k(X_{m,k}(\eta))+s|\le 10\sqrt{|s|}            \tag{6}
$$
identifies its leading term using $Y_k$ at infinity. Moreover if two arguments yield the same $c$, then their $s$ values differ by at most $20\sqrt{\max |s|}$, less than one eighth of the larger modulus. Use that larger value as base point in §1. The parameter has the same $z=P_k(c)$ and lies in just one sheet over the $z$ disk, so injectivity there gives the same $s$. The labeling of the inverse sheets then gives the same $\eta$.

For $r>2^{20}$ let $A_{m,k}(r)$ be the normalized area enclosed by $X_{m,k}(|\eta|=r^{1/d_k})$ and write $J_{m,k}(s)$ for the sum of the squared moduli within that group. If $X_{m,k}(\eta)=\eta+\sum_{l\ge0}x_l\eta^{-l}$, then
$$
 \begin{aligned}
    \tfrac12 r\partial_r\operatorname{avg}_{|s|=r}J_{m,k}(s)
       &=r^{2/d_k}-\sum_{l\ge1}l|x_l|^2r^{-2l/d_k}\\
       &=A_{m,k}(r)\longrightarrow a\qquad(k\to\infty)
 \end{aligned}                                                      \tag{7}
$$
uniformly in $m>k$ at fixed $r$. Indeed the mean is $d_k$ times the circle mean of $|X_{m,k}|^2$ at radius $r^{1/d_k}$. Parseval and Green's area formula give the two equalities. By (6) the enclosed domain contains $\{|P_k|<r/2\}$ and is contained in $\{|P_k|<2r\}$. For the first inclusion use connectedness and the winding of $P_k$ on the curve, equal to $d_k$ by (6). For the second use the maximum principle. Both sublevels shrink to $M$, proving (7).

Consequently in (7) the leading power tends to one and the sum of the terms subtracted tends to $1-a$. Just retaining the growing term of every group would give the wrong answer. Even after averaging over the $m$ groups this loss persists.

## 4. Independence from the interior classification

In fact (1) and (4) also require no exceptional-nullity hypothesis. Work on any fixed small $s$ disk of §2 and choose the parameter disk $B$ as in ClockTrace §3. In the weak gradient of that integral each $c$ contributes the mean of the gradients of $\log|2s-\tau|$, which is bounded in $L^b$ on the disk uniformly in all $c,m$, $1\le b<2$. For every escaping $c$, the roots leave compact sets in proportion by entire convergence, so this mean tends to zero in these norms. For every $c\in M$ off the countable set of centers, all time roots have modulus at most eight and the normalized positive power sums tend to zero by Newton's identities. Thus on the disk
$$
        \frac1m\sum_\tau \frac{2s}{2s-\tau}\longrightarrow 1
$$
by geometric expansion. Dominated convergence of the gradient in the $c$ integral now gives convergence of the weak gradient to that of $a\log|s|$ on the disk. By §2 the gradient differs from that of a harmonic function by a term locally $O_R(1/m)$ with all fixed derivatives. Interior estimates applied to the components of the harmonic gradient suffice for (1) and (4). This argument leaves the additive constant of $V_m$ undetermined.

The same gradient argument before using §1 proves convergence of the weak gradients in local $L^b$ wherever $|t|>8$, with no assertion here of pointwise derivative convergence throughout that larger region. At $t=2$ even the geometric expansion is unavailable, and the separation in (2) relies on the two adjacent time coefficients dominating the others. Thus these proofs do not give a pointwise result for the derivative in ClockTrace (8).


### Anchoring the difference at $2$

The additive constant cancels in
$$
  \boxed{\displaystyle
      V_m(2s)-V_m(2)
       =\frac{J(R_m(s))-J(P_m)}{2m}
                   \longrightarrow a\log|s|.}                        \tag{8}
$$
There is local convergence in the same finite $L^q$ and $W^{1,b}$ spaces for $|s|>4$, and with all derivatives for $|s|>2^{20}$. No exceptional-nullity theorem, classification of the area of the interior, or inverse multiplier chart is needed. For this comparison we use the critical minimum estimate of [WeakSquare (2)](WeakSquare.md).

Indeed on $M$ off the centers the reverse expansion gives
$$
 \log\left|\frac{Q_m(2s,c)}{Q_m(2,c)}\right|
     =m\log|s|+\log|c|-\log|P_m(c)|+
                 \log\left|1+\sum_{j=1}^m\Pi_{m-j,m}s^{-j}\right|.
$$
The last log is bounded uniformly on compact subsets of $|s|>4$, since the sum of moduli is at most $2/(|s|-2)<1$. The integral of $|\log|P_m||$ on $M$ is $O(\log(m+2))$ by integrating the minimum estimate in logarithmic scale and using $|P_m|\le2$. Thus after division by $m$ the integral over $M$ differs from $a\log|s|$ by $O(\log(m+2)/m)$, uniformly there. Off $M$ both terms of the difference tend to zero after division by $m$, in the indicated norms for the varying argument by ClockTrace §3, and for the second term by ClockTrace §5. Their dominating constants off $M$ are uniform using the plain cubic estimate. Finally the gradient argument of §4 and the $L^1$ convergence give smooth convergence for its large $s$ range. This result does not identify the constant of $V_m(2)$ without further information on $M$.

## 5. Comparison with the usual outer areas

There is an estimate stronger than the convergence of the gradients. Put
$$
     A_k=m\{|P_k|<4\},\quad
     \mathcal D_m(s)=
          -\frac1m\sum_{\xi:R_m(s,\xi)=0}
             \bar\xi\,\frac{s\partial_sR_m(s,\xi)}{\partial_cR_m(s,\xi)} .
$$
Then for every fixed $j\ge0$, on the large-time exterior $|s|>2^{20}$,
$$
 \boxed{\displaystyle
    \mathcal D_m(s)=\frac1m\sum_{k=1}^m A_k+O_{\mathrm{loc},C^j}(1/m).}      \tag{9}
$$
In particular all the time dependence beyond this scalar has order $1/m$. This gives (1) and (4) without ClockTrace, the cubic estimate, exceptional nullity, or any assumptions about almost every parameter in $M$. Thus the remaining error up to this order comes from the Cesàro mean of ordinary outer areas. This does not evaluate the limiting constant.

### A residue with an integer comparison

Fix $S=|s|>2^{20}$, $T=S^{3/2}$, $E_k=\{|P_k|<T\}$, $L_k=E_k\setminus\overline E_{k+1}$ and $f=s\partial_s R_m/R_m$. The $E_k$ are nested, $E_0$ is the disk of radius $T$, and all the roots in the parameter are inside that disk. The rational function $f$ is proper with residues $-s\xi'(s)$. Integrating on $E_0$ gives
$$
          m\mathcal D_m(s)=\int_{E_0} f\,dm .                        \tag{10}
$$
Here the leading $m$ on the left is the depth. This follows immediately by integrating the kernels $(c-\xi)^{-1}$ on a centered disk. Compare the integrand to $\sum_{j=1}^m\mathbf1_{E_j}$, equal to $k$ on $L_k$ for $0\le k<m$, and $m$ on $E_m$.

We claim
$$
      \int_{L_k}|f-k|\,dm\le C m(L_k),\qquad
                     |f-m|\le C \text{ on }E_m .                   \tag{11}
$$
For the first assertion divide by $s^k\Pi_{k+1,m}$ as in (2), writing the quotient as $z+s+E$, $z=P_k(c)$. Throughout $L_k$, all earlier marks satisfy $|P_i|\le2S^{3/4}$ by escape, and all later ones satisfy $|P_i|\ge S^{3/2}$. The geometric ratios for the two sums are therefore at most $1/16$ and $1/1024$. Thus
$$
    |E|\le |z|/15+S/1023,\qquad
    |sE_s|\le (16/225)|z|+S/500,\qquad
    f-k=\frac{s(1+E_s)}{z+s+E}.
$$
When $|z+s|\ge S/4$, $|z|\le5|z+s|$, so the last fraction is bounded. The points with $|z+s|<S/4$ all lie on the inverse sheets of $P_k$ over $|z+s|<S/2$. The entire larger sheets are in $L_k$ because $S/2<|P_k|<3S/2$ there. On each sheet the quotient $z+s+E$ has a unique zero $z_i$ in the smaller disk. The quotient $(z-z_i)/(z+s+E)$ is bounded there by the maximum principle and the lower bound on its denominator on the small circle. Consequently $|f-k|\le CS/|z-z_i|$ there. Distortion on the concentric half disk bounds the integral in the $c$ plane by a constant times the area of that smaller sheet, since the average of $S/|z-z_i|$ is bounded on the $z$ disk. Sum over the disjoint sheets to prove (11). On $E_m$ divide by $s^m$. The resulting sum $1+\sum_{j=1}^m\Pi_{m-j,m}s^{-j}$ uses just the first geometric ratio, giving the other assertion.

Summing (11) costs $O(T^2)$, independent of $m$. The difference between $\sum_{k=1}^m m(E_k)$ and $\sum_{k=1}^m A_k$ is also bounded locally in $s$ because each orbit spends a bounded number of steps between 4 and $T$ by escape, and these parameters lie in the disk of radius $T$. Thus (9) holds in degree zero. For all fixed orders use the harmonic decomposition of §2. Its normalized error and derivatives are locally $O(1/m)$ by the inverse image estimate. The gradient of the harmonic part, multiplied by $2s$, is holomorphic, and its difference from the constant in (9) has sup norm $O(1/m)$ on each smaller disk. The remaining estimates follow by Cauchy.

There is a second consequence. At $s$ in this range and along positive changes of the modulus within a fixed compact subinterval,
$$
   V_m(2s_2)-V_m(2s_1)
       =\left(\frac1m\sum_{k=1}^m A_k\right)\log|s_2/s_1|
                                         +O_{\rm loc}(1/m).
$$
Paths in any fixed compact annulus give the same conclusion by taking the real part of the integral against $ds/s$.


## 6. The same error against rational numbers

Write $\Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n}$ for the inverse exterior map. The estimate (9) gives a comparison with rational numbers. For $m\ge1$ let
$$
  U_m=1-\frac1m\sum_{1\le n<2^m}
                       \big(m-\lfloor\log_2 n\rfloor\big)\,n b_n^2 .
$$
No real logarithm is needed to assign the integer weights. Equivalently $U_m$ is the mean of the first $m$ dyadic truncations $1-\sum_{n<2^k} n b_n^2$. All input coefficients can be obtained from the formal inverse of $P_{m+1}^{1/2^{m+1}}$ at infinity with rational arithmetic. Then
$$
      \boxed{\displaystyle
                \mathcal D_m(s)=U_m+O_{\mathrm{loc},C^j}(1/m)
                   \quad(j\ge0,\ |s|>2^{20}).}                     \tag{12}
$$
Indeed by the orbit recursion the first change from $P_j(c)^{1/2^j}$ to $P_{j+1}(c)^{1/2^{j+1}}$ is $O(c^{2-2^{j+1}})$ near infinity. This same order holds for the normalized inverses. Local convergence identifies the stabilized coefficients.

For the proof put $A(x)=m\{G<x\}$ for $x>0$. We have
$$
       A(2^{-k}\log2)\le A_k\le A(2^{-k}\log8).
$$
If a mark first reaches modulus four the subsequent growth is at least by squaring and dividing by two. Conversely if $|P_k|<4$ then $|c|<4$ and $|f_c(z)|+3\le(|z|+3)^2$, giving $2^kG\le\log7$. The normalized area theorem gives
$$
     A(x)=e^{2x}-\sum_{n\ge1} n b_n^2 e^{-2nx}.
$$
For any fixed $\sigma>0$,
$$
 \sum_{k\ge1}
  \left|A(\sigma/2^k)-\left(1-\sum_{n<2^k}n b_n^2\right)\right|<\infty .
$$
Indeed the exponential leading errors are summable. For fixed $n$, the sum over $2^k>n$ of $1-e^{-2\sigma n/2^k}$ is bounded independently of $n$ by a geometric series, and the sum over $2^k\le n$ of $e^{-2\sigma n/2^k}$ has a uniform doubly exponential bound. Now sum against $n b_n^2$. Apply this on both sides of the sandwich and use (9). No regularity of $\partial M$ or classification of its interior enters.

A useful exact consequence of (12) is
$$
    m(\mathcal D_m(s)-a)
        =\sum_{n\ge1}n b_n^2\,\min(m,\lfloor\log_2 n\rfloor)+O_{\rm loc}(1).
$$
Thus the error prior to division by $m$ stays bounded if and only if the ordinary logarithmic moment $\sum n b_n^2\log(n+1)$ is finite. This criterion makes no assertion that the moment converges.
