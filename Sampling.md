# A signed resolvent sampling all angular moments

Informal mathematics, December 2026. Compare [the swarm's negative samples](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:118522a59122c8de48d05ab0a760eccb385a799d6197af5b2fb236f5d8f8b684). We obtain a joint statement including every off-diagonal entry in trace norm. Two applications are a failure of the ordinary endpoint correction in quadrature at every dyadic level and recovery of the area from a logarithmically weighted block. Section 7 gives a different recovery formula using two short intervals of Laurent indices. Sections 8 and 10 test how much the sample positions determine. Section 9 gives an exact sum with value $\pi/e$ and characterizes the linear combinations that eliminate all sufficiently high residues separately. Their coefficients have zero sum, so this strategy also eliminates the area constant. Its finite value remains open.

Write $d=2^n$, $n\ge2$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $dm=dA/\pi$, $a=m(M)$. Use $G$ for the Green function with pole at infinity, $\Phi$ for the exterior map normalized at infinity and $\Psi$ for its inverse. We use $\psi_c$ for the inverse exterior map in the dynamical plane and $\omega$ for normalized Lebesgue measure on the unit circle. Put
$$
       \Psi(w)=\sum_{k\ge-1}b_k w^{-k},\quad
       J(w)=w\Psi'(w)=\sum_k A_k w^{-k},\qquad A_k=-k b_k,
$$
where $b_{-1}=1$ and missing lower terms are zero. Define the meromorphic function
$$
        H(z)=\sum_{\substack{k\ge-1\\A_k\ne0}}
                   \frac{A_k^2}{z-k}.
$$
This converges locally normally away from its stated simple poles by the area theorem. Then $H(0)=a$, and $a-H(-s)=\int_{\mathbb C}\exp(-2sG)\,dm$ for $\Re s>1$ by changing variables on the exterior. For $0\le p,q\le d$ define
$$
     K_{pq}(d)=\sum_{j\in\mathbb Z\setminus\{0\}}
           \frac{A_{pd-j}A_{qd-j}}{j \,p_* q_*},\qquad
                   p_*=\max(1,p).
$$
For other nonnegative $p,q$ set the entries to zero.

For $c\in M$ let $V_0(c)=1$ and $V_p(c)=F_p^c(P_n(c))/p$ for $p\ge1$, with $F_p^c$ the dynamical Faber polynomials. The dependence on $n$ is suppressed. Use trace norm on $\ell^2(\mathbb N_0)$. Then
$$
 \boxed{\displaystyle
     K_{pp}(d)=H(pd)/p_*^2\quad(0\le p\le d),\qquad
     \left\|K(d)-\int_M V(c)V(c)^*\,dm(c)\right\|_{\rm tr}\to0.}     \tag{1}
$$
In particular the negative part of $K$ vanishes in trace norm. No orbit convergence or assumption on the boundary is needed.

## 1. A loss confined to the far negative frequencies

Write $F_m$ for the parameter Faber polynomials with $F_0=1$. Put $R_0=0$ and
$$
       R_p(w)=\frac{F_{pd}(\Psi(w))-w^{pd}}p\quad(1\le p\le d).
$$
By [CompanionTrace §§6,11](CompanionTrace.md), the vector $R$ is bounded in $\ell^2$ uniformly on the exterior disk and all its nonzero modes have exponents at most $-d/2$. Also $V_p=F_{pd}/p_*$ through $p=d$. Thus the vector
$$
      \big(J(w) F_{pd}(\Psi(w))/p_*\big)_{0\le p\le d}
        =\sum_{j\in\mathbb Z} x_j w^j+J(w)R(w),
        \qquad (x_j)_p=A_{pd-j}/p_*
$$
has no constant term since it is $w\,d/dw$ applied to polynomial primitives composed with $\Psi$. Hence $x_0=0$, proving the scalar claims including removal of the apparent poles. Write $JR=\sum_{l\ge d/4} y_l w^{-l}$. The area identity for the primitives shows that the difference between the leading $(d+1)$-square of the Gram matrix and $K$ is precisely
$$
    -\sum_{l\ge d/4}
        \frac{(x_{-l}+y_l)(x_{-l}+y_l)^*-x_{-l}x_{-l}^*}{l}.        \tag{2}
$$
Indeed one first integrates over a smooth equipotential and then lets its radius decrease to one. Positive terms involve finitely many frequencies, so the negative squared norms converge by positivity of the area integral.

Set $E_d=\sum_{k\ge d/4} k|b_k|^2$ and $S_d=d^{-1}(1+\sum_{1\le k< d/4} k^2 |b_k|^2)$. Then
$$
             \sum_{l\ge d/4}
              \frac{\|x_{-l}\|^2+\|y_l\|^2}{l}
                         \le C(E_d+S_d).                            \tag{3}
$$
For the first term, at fixed $k=pd+l$ with $p>0$, put $t=k/d$. The sum of multipliers of $k|b_k|^2$ is bounded by
$$
          \sum_{1\le p\le t-1/4}\frac{t}{p^2(t-p)}\le C .
$$
Indeed $p\le t/2$ costs at most $2\sum p^{-2}$ and larger $p$ cost $O(\log(2+t)/t)$ when present. The row $p=0$ costs one. For $y$ repeat the Bergman estimate from CompanionTrace §11.3 at radius one. Multiplication by $R$ on the power series in $1/w$ has bounded norm for the squared coefficient weight $1/(k+1)$. This handles $k\ge d/4$ of $J$. Apply the ordinary circle bound on the finite lower part and divide by $d/4$ using output support. This proves (3).

A rank-one outer product has trace norm equal to the product of the Euclidean norms of its factors. Thus (2) costs at most $C(E_d+S_d)$ in trace norm. The omitted rows or columns of the actual Gram matrix cost $O(\sqrt{\log(2d)/d})$ by Cauchy–Schwarz and the uniform dynamic tail [CompanionTrace (20)](CompanionTrace.md). This proves (1), including a tail bound in terms of the original exterior energy. In fact $E_d+S_d\le C(-H(-d))$ for $d\ge4$ by direct comparison.

## 2. The complete trace and an error in the trapezoid rule

Let $H^\circ(m)$ mean $H(m)$ with the term $k=m$ discarded if it is a pole. For any integer $d\ge4$ define
$$
           S(d)=\sum_{p\ge1}
                 \frac{H^\circ(pd)+H^\circ(-pd)}{p^2}.
$$
For dyadic $d\to\infty$,
$$
      S(d)=\int_M\sum_{p\ge1}
                    \frac{|F_p^c(P_n(c))|^2}{p^2}\,dm(c)+o(1).
                                                                        \tag{4}
$$
Indeed the portion with negative arguments costs at most $\zeta(2)|H(-d)|$ in absolute value. The positive arguments through $p=d$ are treated by (1). For $p>d$ estimate absolutely after summation at fixed $k$. The $k=-1$ term is harmless. For positive $k$ put $t=k/d$. The cost on $k|b_k|^2$ is bounded by
$$
         \sum_{p>d,\ p\ne t}\frac{t}{p^2|p-t|}.
$$
For $p\notin[t/2,2t]$ this is $O(1/d)$. On that interval $t>d/2$ and the cost is at most $C(d+\log(2+t))/t$ since the distance to a different integer is at least $1/d$. Thus the total cost tends to zero by dominated convergence. These bounds also give absolute convergence for each $d$.

Define the autocorrelation and its weighted imaginary part by
$$
  C(t)=\int_{\mathbb T}\Psi(w)\overline{\Psi(e^{2\pi\mathrm i t}w)}
                               d\omega(w)=\sum_k b_k^2 e^{2\pi\mathrm i kt},
        \qquad g(t)=(1-2t)\Im C(t),\quad 0\le t\le1.
$$
Both functions are continuously differentiable on the closed interval. Extend $g$ periodically. It is continuous and even, and $g'(0+)=-2\pi a$, $g'(1-)=2\pi a$. Put
$$
      \mathcal E(d)=\pi d^2
           \left(\int_0^1g(t)\,dt-\frac1d\sum_{j=0}^{d-1}g(j/d)\right).
$$
Then
$$
 \boxed{\displaystyle
    \mathcal E(d)=S(d)-\frac{\pi^2}3 a
                  -2d^2\sum_{k\ge1,\ d\mid k}\frac{b_k^2}k .}       \tag{5}
$$
In fact at each $m\ge2$ one has
$$
    -2\pi m^2\widehat g(m)
             =H^\circ(m)+H^\circ(-m)-2a-2m b_m^2 .                 \tag{6}
$$
Direct integration of the sine times the sawtooth gives
$$
    \widehat g(m)=\frac1{2\pi}
           \sum_{k\ge-1} b_k^2
               \left(\frac1{k-m}+\frac1{k+m}\right)
$$
using zero for an omitted denominator. Multiply by $-2\pi m^2$. For $k\ne m$ rewrite $-m^2/(k\pm m)=-k^2/(k\pm m)+(k\mp m)$. At $k=m$ the missing term costs exactly the correction in (6). This proves (6). Since $g$ has a square integrable weak first derivative on the circle, its Fourier coefficients are absolutely summable. Filtering (6) at multiples of $d$ proves (5).

By (20) of CompanionTrace and boundary limits, the excess over the ordinary endpoint correction has the following full expression at every sufficiently large dyadic scale,
$$
 \boxed{\displaystyle
        \mathcal E(2^n)+\frac{\pi^2}3 a
        =\int_M\int_{\mathbb T}
            \left|\log\frac{\psi_c(s)-P_n(c)}s\right|^2
                         d\omega(s)\,dm(c)+o(1).}                   \tag{7}
$$
Use the analytic branch normalized by zero at infinity. The last sum of (5) costs at most $2\sum_{k\ge d}k|b_k|^2\to0$. In fact the integral on the right is at least $31/360$ for odd $n$ and $49/360$ for even $n$. Keep only the terms $p=2^r$ in (4), with $F_{2^r}^c(P_n)=P_{n+r}$ by the dynamical Faber identity. On the main cardioid write $c=h(\lambda)=\lambda/2-\lambda^2/4$ with $|\lambda|<1$. Since
$$
       P_{n+r}(h(\lambda))h'(\lambda)
          =\lambda/4-\lambda^2/4+O(\lambda^3),
$$
the integral of $|P_{n+r}|^2$ on this component is at least $5/96$. On the period-two disk of radius $1/4$ at $-1$, it is at least $1/16$ when $n+r$ is even, by the center value. Sum with weights $4^{-r}$. Thus the endpoint formula fails by an amount bounded away from zero on **every** large dyadic grid.

## 3. The endpoint formula does hold in density

For every $\epsilon>0$,
$$
      \frac1N\#\{d\in[N,2N]\cap\mathbb N:
             |\mathcal E(d)+\pi^2a/3|>\epsilon\}\longrightarrow0 .    \tag{8}
$$
This part uses only the finite area energy. We prove $S(d)\to0$ in this density sense. The negative terms are uniformly small as in §2, and the $k=-1$ term at positive arguments is harmless. Use $w_k=k b_k^2$ for $k\ge1$. The relevant sum is
$$
                 \sum_{p\ge1}\sum_{k\ne pd}
                         \frac{k w_k}{p^3(d-k/p)} .
$$
For $k\notin[pN/2,4pN]$ the contribution tends uniformly to zero by domination by $C w_k/p^2$ and termwise convergence. In the remaining range let $j=j(k,p)$ be a nearest integer to $k/p$, breaking ties downwards. Write
$$
     u_j=\sum_{\substack{pN/2\le k\le4pN\\j(k,p)=j}}
                             \frac{k w_k}{p^3}.
$$
Here and below $k,p$ run over positive integers.

Replace each $1/(d-k/p)$ by $1/(d-j)$, again omitting a zero denominator. Away from $d=j$ the difference is $O(1/(d-j)^2)$. At $d=j$ it costs at most $p$. Thus the sum of the absolute errors over all $d\in[N,2N]$, plus the total mass $\sum u_j$, is bounded by
$$
        C\sum_{p\ge1}\sum_{pN/2\le k\le4pN}
                      \frac{k w_k}{p^2}
          \le C'N\sum_{k\ge N/2}w_k=o(N).
$$
In the last step sum $1/p$ over the indicated range at fixed $k$.

It remains to control the discrete transform $\sum_{j\ne d}u_j/(d-j)$. For completeness, set $R(x)=\sum_{j:u_j>0} u_j/(x-j)$. For $t>0$ the length of $\{R(x)>t\}$ is $\sum u_j/t$. Indeed there is one crossing to the right of each pole before the next pole, counting the last interval to infinity. The sum of the crossings minus the sum of the pole positions is $\sum u_j/t$ by comparing coefficients in the cleared equation $R(x)=t$. The negative set has the same bound by reflection. For $x\in[d+1/4,d+1/2]$ the difference between $R(x)$ and the discrete transform is bounded by
$$
               4u_d+C\sum_{j\ne d}\frac{u_j}{(d-j)^2}.
$$
These bounds have sum $O(\sum u_j)$ over $d$, and the intervals are disjoint. Chebyshev's inequality and the length formula prove (8).

One consequence of (7) and (8) together is that $g'$ on $[0,1]$ is not absolutely continuous. Otherwise the ordinary second-order trapezoid rule would give the limit $-\pi^2a/3$ on the full sequence. Directly, integrate the cosine coefficient twice by parts. The endpoint term is $(g'(1)-g'(0))/(4\pi^2 m^2)$ and the remaining coefficient is $o(1/m^2)$ by the Riemann–Lebesgue lemma for $g''$. The sum with weights $1/p^2$ over the sampled harmonics then gives the stated ordinary limit.

## 4. A quantitative obstruction to the regularity shortcut

In fact $C'$ does not have bounded variation, as a complex valued function. The lower bound comes from the main cardioid alone in the moment estimate. Write
$$
       W(z)=\sum_{k\ge1} k^2 b_k^2 z^k .
$$
For some absolute $c_0>0$ and all $r<1$ sufficiently close to one,
$$
       \boxed{\displaystyle
          \int_0^1 |W(re^{2\pi\mathrm i t})|\,dt
                  \ \ge\ c_0\sqrt{\log(1/(1-r))}.}                  \tag{9}
$$
Thus no estimate using finite total variation of the second distributional derivative of the complex autocorrelation applies here. Indeed smoothing such a finite measure by the Poisson kernel would give a uniform bound on the left, after removing its single negative mode and dividing by $4\pi^2$.

For the proof let
$$
       D_d(r)=\sum_{1\le k,\ k\ne d}\frac{A_k^2 r^k}{d-k}.
$$
The sign of $(r^k-r^d)/(d-k)$ gives
$$
           D_d(r)\ge r^d\left(H(d)-\frac1{d+1}\right).
$$
Here $d=2^n\ge4$. By (1) the expression in parentheses is bounded below by a positive absolute constant on all sufficiently large dyadic $d$. Further,
$$
       \frac2d\sum_{1\le k<d/2} A_k^2=o(1)
$$
by dominated convergence with majorant $k b_k^2$. The terms at $k>3d/2$ are nonpositive. Thus for all sufficiently large dyadic $d\le(1-r)^{-1}$ and $r\ge1/2$,
$$
            \sum_{0<|d-k|\le d/2}\frac{A_k^2 r^k}{d-k}\ge c_1>0.    \tag{10}
$$

Factor $W(rz)=u(z)v(z)$ with $u,v$ analytic in the unit disk and
$\|u\|_2^2=\|v\|_2^2=\|W(r\,\cdot)\|_1$ in the Hardy norms. Indeed divide by the finite Blaschke product of the zeros in the disk, take an analytic square root, and restore the Blaschke product in one factor. The function extends past the circle before taking the square root, so the norm identity follows by absolute values and radial limits.

The left side of (10) is the pairing of the product with
$$
              \sum_{0<|m|\le d/2}\frac{e^{-2\pi\mathrm i(d-m)t}}{m},
$$
uniformly bounded by an absolute constant. For example, pair opposite indices to obtain a sine sum and split at the reciprocal distance from $t$ to the nearest integer. On the initial segment use $|\sin x|\le|x|$ and afterwards sum by parts using the geometric sum. Only indices $i,j\in[0,3d/2]$ of $u,v$ occur, and at least one is in $I_d=[d/4,3d/2]$. Let $u_I$ denote Taylor projection onto $I$. Splitting according to whether $i\in I_d$ therefore bounds the pairing by
$$
        C\big(\|u_{I_d}\|_2\|v\|_2+\|u\|_2\|v_{I_d}\|_2\big).
$$
Square and sum over the indicated $d$. Each positive index belongs to boundedly many of the intervals, so the squared left sides sum to at most $C'\|W(r\,\cdot)\|_1^2$. There are order $\log(1/(1-r))$ levels with lower bound (10), proving (9).

## 5. Even the real derivative in the quadrature is not of bounded variation

We give a short Fourier argument to separate this from the complex obstruction. Call a finite measure on the circle decaying if its Fourier coefficients tend to zero in both directions. We use two facts.

* If a measure is decaying, so is any finite measure absolutely continuous with respect to its total variation. Approximate the density relative to the original measure in $L^1$ of its total variation by trigonometric polynomials.
* If the Fourier coefficients of a finite measure $\mu$ belong to $\mathrm i[0,\infty)$ at all sufficiently large positive indices and to $-\mathrm i[0,\infty)$ at all sufficiently large negative indices, then $\mu$ is decaying. To see this, take any sequence $n_j\to+\infty$. On a subsequence the functions $u_j=e^{-2\pi\mathrm i n_j t}$ converge weakly in $L^2(|\mu|)$ to some $u$. For each fixed integer $m$,
$$
      \lim_{j\to\infty}\lim_{k\to\infty}
        \int e^{-2\pi\mathrm i m t}u_j\overline{u_k}\,d\mu
             =\int e^{-2\pi\mathrm i m t}|u|^2d\mu
$$
and reversing the iterated limits gives the same value. Indeed pass to the weak limit of one factor at a time, using the bounded density of $\mu$ relative to its variation. The two orders put this common value on opposite closed rays. Hence all Fourier coefficients of $|u|^2\mu$ vanish. This gives $u=0$ almost everywhere for $|\mu|$, proving decay at positive indices by the subsequence criterion. The conjugate weak limits give the other direction.

Let $f=\Im C$. If $g'$ were of bounded variation on $[0,1]$, then the distributional second derivative of $g$ on the open interval would be a finite measure $\nu$, with no atoms by continuity of $g'$ there. In particular
$$
       (1-2t)f''=\nu+4f'(t)\,dt \quad(0<t<1).
$$
Multiply by $(1+\cos(2\pi t))/(1-2t)$, extending the smooth quotient at $1/2$. It follows that $\mu=(1+\cos(2\pi t))f''$ is a finite measure on the circle. There is no endpoint term since $f'$ is continuous and periodic and is of bounded variation near the endpoints under the hypothesis.

For $m\ge2$ we have $\widehat{f''}(m)=2\pi^2\mathrm i A_m^2$, and at the corresponding negative indices the sign is reversed. Multiplication by $1+\cos(2\pi t)$ convolves these coefficients with the three nonnegative weights $1/2,1,1/2$. Thus $\mu$ is decaying by the second fact. It follows that $\nu$, viewed as a measure with zero endpoint mass on the circle, is decaying as well. Indeed off $1/2$ and the endpoints it is absolutely continuous with respect to $|\mu|+dt$, and there are no missing atoms. The latter dominating measure is decaying by the first fact.

Now integrating the cosine coefficient of $g$ twice by parts with the measure $\nu$ in place of $g''(t)\,dt$ gives
$$
       4\pi^2m^2\widehat g(m)=4\pi a-\int_{(0,1)}
                                      \cos(2\pi mt)\,d\nu(t).
$$
The right side tends to $4\pi a$. This contradicts (6) at $m=d=2^n$, since $H(d)$ is eventually bounded below by a positive constant, $H(-d)\to0$ and $b_d=0$. This proves the asserted failure of bounded variation even for $g'$ alone.

## 6. Recovering the constant from just one block of negative samples

Use $\mathcal F(s)=a-H(-s)$, initially the integral of $e^{-2sG}$. Its meromorphic expression with **no area input** is
$$
            \mathcal F(s)=\frac{s}{s-1}
                    -s\sum_{k\ge1}\frac{k b_k^2}{s+k},
$$
using zero when $b_k=0$. In (1) each resolved sample has a nontrivial dynamical correction. There is an averaging in the index that removes that correction, without assuming any decay rate in the area series. Put $L_P=\sum_{p=1}^P 1/p$. For every sequence of integers $1\le P=P(n)\le d$ tending to infinity we have
$$
         \boxed{\displaystyle
           \frac{1}{L_P}\sum_{p=1}^P
             \frac{|\mathcal F(-pd)-a|}p\longrightarrow0 .}          \tag{11}
$$
In particular the ordinary area is recovered as the logarithmically weighted mean of the meromorphic values at the $d$ samples $-d,-2d,\ldots,-d^2$. This argument uses the [joint exceptional nullity result](swarm/exceptional/ZeroExceptional.lean). The previous sections did not require it.

### 6.1. Estimate for every block

On $1\le p,q\le P$ replace $p_*,q_*$ in the denominator of $K_{pq}$ by $\sqrt p,\sqrt q$ and $V_p$ by $F_p^c(P_n)/\sqrt p$. The trace norm difference between the resulting finite matrices is at most
$$
                      C(E_d+S_d)L_P                              \tag{12}
$$
where $S_d$ denotes the low-frequency cost in (3). For the term $x$ in (3) the changed multiplier at fixed $t=k/d$ is at most
$$
    \sum_{\substack{1\le p\le P\\p\le t-1/4}}\frac{t}{p(t-p)}
    =\sum_{\substack{1\le p\le P\\p\le t-1/4}}
           \left(\frac1p+\frac1{t-p}\right)\le C L_P.
$$

For $y$ the vector $((F_{pd}(\Psi)-w^{pd})/\sqrt p)_{p\le P}$ has norm at most $C\sqrt{L_P}$ on the exterior disk. Indeed [CompanionTrace §6](CompanionTrace.md#6-what-the-coefficients-approximate-after-summing) proves
$$
            \sum_{p\le P}\frac{|F_p^c(z)|^2}p\le C L_P
                \qquad(c\in M,\ z\in K_c).
$$
Apply this at cluster points on the inner circle, include the monomials, and take the maximum principle as in §1. This gives (12). Taking absolute values of the diagonal differences and summing costs at most the trace norm. Hence
$$
   \sum_{p=1}^P\frac1p
     \left|H(pd)-\int_M |F_p^c(P_n(c))|^2dm(c)\right|
                \le C(E_d+S_d)L_P=o(L_P).
$$

### 6.2. The role of attraction

For almost every $c\in M$, $P_n(c)$ eventually stays in a compact subset of the interior of $K_c$. Indeed almost every parameter has an attracting cycle, which attracts the critical orbit. At each such parameter
$$
                 \sup_n\sum_{p\ge1}\frac{|F_p^c(P_n(c))|^2}p<\infty .
$$
The entire orbit has closure in that interior, because every point of the basin is interior. Apply the Dirichlet integral proof of the logarithmic estimate of CompanionTrace §6 with the actual positive distance to the boundary in place of its growth bound. Dividing the partial sums by $L_P$ thus gives pointwise convergence to zero almost everywhere, and the uniform bound from §6.1 gives convergence after integration. This proves (11).

Equivalently, by (6),
$$
       \frac{\pi}{L_P}\sum_{p=1}^P
          \frac{(pd)^2\,\widehat g(pd)}p\longrightarrow a.           \tag{13}
$$
All reflected terms $H(-pd)$ tend uniformly to zero in this formula. This is a different use of the same dyadic grids from simply trusting their quadrature errors.

## 7. A signed area formula using only two high intervals

One can remove all small coefficient indices from the **pairing**, use a finite rational calculation at each level and remove the harmonic weights in the sample choice. The following uses a product of two critical returns and a quadratic pairing. As before the joint exceptional nullity theorem is used for the final limit.

Let $2\le n<m$, $d=2^n$, $D=2^m$. For any fixed $0<\delta<1/2$ and $0<|j|\le\delta D$ put
$$
      T_j=[c^0]\Phi(c)^{2D-j}-[c^0]P_n(c)\Phi(c)^{D-j}.
$$
All coefficients use Laurent expansion at infinity. Then, as $n\to\infty$ with $m-n$ eventually divisible by every positive integer,
$$
  \boxed{\displaystyle
   \sum_{j=1}^{\lfloor\delta D\rfloor}
          \frac{T_j^2-T_{-j}^2}{j}\longrightarrow a .}             \tag{14}
$$
For example take $m=n+h$ with $h$ the largest factorial at most $n$. Neither $T_j$ contains a conjugated value at a root, and no low Laurent index occurs as a separate factor in this pairing. The computation of each high index may still require lower coefficients.

Put
$$
   X(c)=\frac{P_{m+1}(c)-P_m(c)P_n(c)}c
        =1+P_m(c)\frac{P_m(c)-P_n(c)}c
$$
with the polynomial convention at zero. On $M$ this is uniformly bounded since $|P_n|\le2$ and $|P_n|\le2|c|$ on $|c|\le1/4$. On every attracting component $P_m-P_n\to0$ by the divisibility choice. Thus $\int_M |X|^2dm\to a$. With $c=\Psi(w)$ set
$$
        D_0(w)=J(w)/\Psi(w),\qquad
        L(w)=D_0(w)\big(w^{2D}-w^D P_n(\Psi(w))\big).
$$
Changing variables in the residue gives $T_j=[w^j]L$.

Use $R_l^0(w)=P_l(\Psi(w))-w^{2^l}$, so $|R_l^0(w)|\le 3|w|^{1-2^l}$ by the exterior gap and the maximum principle. Also $|P_n(\Psi(w))|\le 2 |w|^d$ and $1/\Psi(w)=O(1/|w|)$ uniformly, since the omitted set contains a disk about zero. Hence
$$
   X(\Psi(w))J(w)-L(w)
     =J(w)\,\frac{R_{m+1}^0(w)-R_m^0(w)P_n(\Psi(w))}{\Psi(w)}
$$
has exponents at most $1+d-D\le1-D/2$. The multiplier of $J$ here is uniformly bounded in the exterior and starts at order $w^{d-D}$. Consequently $T_j$ agrees with the coefficient of $X(\Psi(w))J(w)$ throughout the prescribed range when $m$ is sufficiently large.

The cutoff avoids an exact correction at the leading exponent of the remainder. The coefficient of $w^{1+d-D}$ in $X(\Psi)J-L$ is $1/2$, since $R_m^0$ starts with $-\tfrac12w^{1-D}$ by squaring in the recurrence. In particular, with $m=n+1$, taking $j=1-D/2$ before letting the indices grow would miss this term.

It remains to show that the coefficients outside this range cost $o(1)$ even after taking absolute values of the energy terms. We provide the details to handle arbitrarily slow decay of the area energy. The following elementary rules apply to Laurent series with at most one positive power $w^1$. Say a family has uniformly small tails when the norms
$$
                 \|f\|_b^2=\sum_{k\ge-1}\frac{|[w^{-k}]f|^2}{2+k}
$$
are bounded and the tails in this norm tend uniformly to zero.
* A single $J$ has this property. So does $D_0$, by multiplying $J/w$ by the bounded analytic function $w/\Psi(w)$ in the disk variable $1/w$ and using the disk area norm.
* If a fixed such series is multiplied by uniformly bounded exterior analytic functions vanishing to orders tending to infinity, the products tend to zero in the norm. Indeed after division by $w$ the norm is the disk area norm. The multipliers tend pointwise to zero by Schwarz's lemma and dominated convergence applies.
* If $f$ is from such a family and $0\le N\le 2D$, the contribution of $w^N f$ outside $|j|\le\delta D$ to $\sum |[w^j]w^N f|^2/|j|$ is uniformly $o(1)$. In fact
$$
         \frac{k+2}{|N-k|}\mathbf1_{|N-k|>\delta D}\le C_\delta
$$
with an omitted zero denominator, and this weight vanishes in the limit for each fixed $k$ uniformly over such $N$. Split off finitely many terms before applying the tail bound.

Apply these rules to $w^{2D}D_0$, $w^{D+d}D_0$, $w^D D_0R_n^0$ and the displayed remainder in $J$. Their signed combination is $X(\Psi(w))J(w)$. The last two unshifted factors containing the high-order multipliers tend to zero in the norm, so the third rule applies to them too. The sum of the omitted absolute terms is therefore $o(1)$. The primitive identity used in §1 gives (14). The same proof without the remainder bounds the omitted terms of $L$ itself. Thus any larger truncation also works if one retains the defining formula for $T_j$. Conversely one can take $\delta\to0$ sufficiently slowly by a diagonal choice of cutoffs. The latter observation supplies no effective rate.

At fixed $n,m$ both defining coefficients of $T_j$ can be calculated with rational polynomials by substituting
$$
                  \Phi(c)=P_{m+2}(c)^{1/(4D)}(1+O(c^{1-8D}))
$$
at infinity. The error is below constant order even with the indicated powers and the factor $P_n$. The binomial expansion after removing the leading monomial is triangular with constant one. Another exact identity in this range is
$$
       T_j=[c^0]\Phi(c)^{-j}\big(P_{m+1}(c)-P_m(c)P_n(c)\big).
$$
It follows by the same gap or from the coefficient of $X(\Psi(w))J(w)$ above. This form exposes one difficulty in collapsing the interval to fixed indices. If one replaced $X$ by its pointwise limit one inside that coefficient, the positive part would have just $T_1=1$ and the negative part would have $T_{-j}=-j b_j$. Their signed difference summed in $j$ reproduces the original area series. Such an interchange is not used in (14).

## 8. What the sample positions miss

Sampling $H$ at positive multiples of four and sampling $\mathcal F$ at the corresponding negative points are different problems. After reversing the sign their sum is the very constant being sought. Here is a test with explicit beta functions, including a reason why it fails for the full quadratic data.

For $a_0=1,3$, put $\alpha=a_0/4$, $C_*=\pi/(2\sqrt2)$, and use the rising factorial $(x)_j$. Define for integers $l\ge0$
$$
  R_{a_0,l}(z)=-\tfrac14 B(\alpha-z/4,l+1-\alpha)
       =\sum_{j\ge0}\frac{(\alpha-l)_j/j!}{z-4j-a_0}.
$$
Expand $(1-t)^{l-\alpha}$ in the beta integral and use absolute integrability of the series for $\Re z<a_0$. The partial fractions then give normal convergence on compact sets off the poles, since the numerators are $O((1+j)^{\alpha-l-1})$. Put
$$
                Q=-R_{1,1}-R_{3,1}+4R_{1,2}-4R_{3,2}.
$$
Then
$$
             Q(4m)=0\quad(m=1,2,\ldots),\qquad Q(0)=-C_* .         \tag{15}
$$
Indeed the reciprocal gamma factor kills each term when $m>l$. For $0\le m\le l$ the gamma reflection formula gives
$$
        R_{a_0,l}(4m)=(-1)^{m+1} C_*
                  \frac{(1-\alpha+m)_{l-m}}{(l-m)!}.
$$

At $k=4j+a_0$ the residue is
$$
     \gamma_k=-\frac{(\alpha-1)_j}{j!}
         \left(1-\epsilon_{a_0}\frac{4(\alpha-2)}{j+\alpha-2}\right),
        \qquad \epsilon_1=1,\quad\epsilon_3=-1 .
$$
It is positive for $j\ge7$ and is $O((1+k)^{-5/4})$. All residues are dyadic rationals. In the product for $(\alpha-l)_j$ the odd prime factors of $j!$ cancel after counting multiples of every odd prime power among $j$ consecutive terms in a progression of step four. The denominator exponent at two of the quotient is $2j+\nu_2(j!)\le3j$.

Consequently $H+tQ$ with any sufficiently small positive dyadic $t$ has the same poles as $H$, positive dyadic residues and precisely the same samples at **all** positive multiples of four, including the regular part at an actual pole. Here we use nonvanishing of the odd coefficients, recalled below. Its value at zero has moved by $-t C_*$.

The positive-index block of (1) is insensitive to this modification in trace norm as $d\to\infty$. In defining the modified matrix choose signed square roots of the modified residues, keeping the signs of the $A_k$. The squared changes are bounded by $t|\gamma_k|$, taking $\gamma_k=0$ at even $k$ and at $-1$. Thus the change of the row with $p\ge1$ in the factor with entries $(x_j)_p/\sqrt{|j|}$, $j\ne0$, has squared norm at most
$$
     \frac{C}{p^2}\sum_{k\ge1,\ k\ne pd}
                  \frac{(1+k)^{-5/4}}{|pd-k|}
       \le \frac{C'}{dp^3}.
$$
Split at $pd/2$ and $2pd$ for the bound. The change thus has Hilbert–Schmidt norm $O(d^{-1/2})$. The original positive-index factor has squared Hilbert–Schmidt norm $o(d)$. Indeed divide its squared norm by $d$. The term at $k=-1$ tends to zero. For $k\ge1$ the multiplier of $k b_k^2$ with $u=k/d$ is at most
$$
                \frac1d\sum_{p\ge1,\ p\ne u}\frac{u}{p^2 |p-u|}.
$$
Outside $[u/2,2u]$ the sum before division is bounded. Inside it, if nonempty, the cost before division is at most $C(d+\log(2+u))/u$ by spacing as in §2. Thus the divided expression is bounded uniformly and tends to zero for each fixed $k$. Now use dominated convergence and the trace norm bound for a product of two Hilbert–Schmidt operators, with the intervening diagonal of signs having norm one. This proves stability of the block with $p,q\ge1$. It makes no assertion for the row containing the area.

### 8.1. Why the actual squares exclude this perturbation

The odd coefficients satisfy
$$
             -\nu_2(A_k)=v_k=2(k+1)-s_2(k+1)
                       \qquad(k\ge1\text{ odd}),                    \tag{16}
$$
where $s_2$ denotes the number of ones in binary. See [the discussion of the coefficient valuations in *New approximations for the area of the Mandelbrot set*](https://msp.org/involve/2017/10-4/involve-v10-n4-p02-s.pdf#page=4). For a direct verification put $p_r(x)=x^{2^r}P_r(1/x)$. Residue substitution and the critical recurrence give
$$
          A_k=[x^{k+1}](x\Phi(1/x))^k
             =[x^{k+1}]\prod_{r\ge0}
          \left(1+\frac{x^{2^{r+1}-1}}{p_r(x)^2}\right)^{k/2^{r+1}} .
$$
In fact the first expression on the right is $[w^0]w^k J(w)$. The product follows by telescoping, and every $p_r$ is integral with constant one. The binomial coefficients are dyadic by the odd prime argument above. In the term using only $r=0$ the power of two in the denominator is $(k+1)+\nu_2((k+1)!)=v_k$, by counting factors of two. For any other contribution with selections $i_r$ the exponent is at most
$$
               \sum_r (r+1)i_r+\sum_r\nu_2(i_r!) < v_k .
$$
Indeed $\sum_r(2^{r+1}-1)i_r\le k+1$, and $2^{r+1}-1>r+1$ for $r\ge1$. For the factorials use the integral multinomial coefficient. This proves (16).

Suppose a change $\eta_k$ to $A_k^2$ on odd indices is dyadic, grows at most polynomially and has denominator dividing $2^{h_k}$ with
$$
               h_k\le v_k-\epsilon k
$$
for some fixed $\epsilon>0$ at all large odd indices. Then **at every sufficiently large odd index where $A_k^2+\eta_k$ is a rational square, the change must be zero**. Write $A_k=2^{-v_k}N$, $N$ odd. The rational square condition gives an integer $B$ with
$$
            B^2=N^2+2^{2v_k}\eta_k,
        \qquad B^2\equiv N^2\pmod{2^{2v_k-h_k}} .
$$
Indeed the rational square root of an integer is integral when rational. Since $B,N$ are odd, one of $B-N,B+N$ is divisible by $2^{2v_k-h_k-1}$. Their magnitudes are at most $2^{v_k}$ times a polynomial in $k$ by the area theorem and the assumed growth. Thus one is zero at large $k$.

This rules out $tQ$ for any fixed nonzero dyadic $t$ as a perturbation preserving rational squares. More generally it rules out any nonzero finite dyadic linear combination of the $R_{a_0,l}$ preserving rational squares and vanishing at the sampled points. In fact the exponent bound $3j+O(1)$ gives eventual vanishing of the change. The resulting finite partial fraction sum vanishes identically by its infinitely many zeros.

Thus the beta calculation distinguishes two kinds of information. Positive dyadic residues and all the sampled values of $H$ in (15) can miss a multiple of $\pi/\sqrt{2}$ even with the positive block asymptotic. The quadratic square data eliminate this particular ambiguity. A finite evaluation from those stronger data remains open.

### 8.2. Infinite interpolation

The finite restriction matters. [OddSamples](OddSamples.md) gives an infinite interpolation preserving every reduced denominator of the original $b_k$, all their signs, $b_1$, all even coefficients, and all positive samples of $H$ at multiples of four. The possible values at zero include an interval. A test at the parameter ray $3/7$ shows that none of those modified series is univalent. Section 10 here gives a contrasting uniqueness result at twice the sampling frequency.

## 9. An exact summation on the entire integer lattice

Return to the actual $H$. At integers $s$ use the finite part $\mathcal F^\circ(s)=a-H^\circ(-s)$, including the constant term of the Laurent expansion at $s=1$. This can be computed from the meromorphic expression in §6 without supplying $a$. In particular $\mathcal F^\circ(0)=0$.

Here is an exact sum with **positive** weights. For $|z|<1$ define
$$
   B_0(z)=\exp\left(-\frac1\pi\int_0^\infty
                    \frac{\log(1-ze^{-\pi u})}{1+u^2}\,du\right),
  \qquad
   W(z)=\frac{\sqrt{1-z}}{B_0(z)}=1-\sum_{j\ge1}w_j z^j,
  \qquad
    \frac1{W(z)}=\sum_{j\ge0}r_j z^j.
$$
Begin the logarithm at zero and the square root at one. Let $r_j=0$ for negative $j$. Then $w_j>0$, $\sum w_j=1$ and
$$
 \boxed{\displaystyle
 \mathcal F^\circ(s)-\sum_{j\ge1}w_j \mathcal F^\circ(s-j)
   =\frac{\pi}{e}\sum_{-1\le k\le 1-s}
          A_k^2\big(r_{1-s-k}-r_{-1-s-k}\big)
        \qquad(s\in\mathbb Z).}                                      \tag{17}
$$
In particular
$$
  \mathcal F(2)-\sum_{j\ge1}w_j \mathcal F^\circ(2-j)=\frac{\pi}{e},
  \qquad
    \sum_{j\ge1}w_j \mathcal F^\circ(-j)
               =\frac{\pi}{e}\big(1-b_1^2-r_2\big).
$$
For $s\ge3$ the recurrence has zero right side. We prove below that **every** absolutely summable one-sided linear combination eliminating all but finitely many independent residues must also cancel the constant term $a$ in $\mathcal F^\circ(s)=a-H^\circ(-s)$.

### 9.1. Positivity and summability

Set $a_j=[z^j]\,z(1/W)'/(1/W)$ for $j\ge1$, and $a_0=1$. Then
$$
     a_j=\tfrac12+\frac1\pi\int_0^\infty
                        \frac{e^{-\pi j u}}{1+u^2}\,du .
$$
These are the moments of a nonconstant probability distribution on $[0,1]$. Thus $a_j/a_{j-1}$ strictly increases by strict Cauchy–Schwarz. Logarithmic differentiation gives $w_1=a_1$ and
$$
              n w_n=a_n-\sum_{i=1}^{n-1}w_i a_{n-i}.
$$
If the earlier weights are positive, bound $a_{n-i}$ for $i\le n-2$ by $(a_n/a_{n-1})a_{n-1-i}$. It follows that
$$
        n w_n\ge\big((n-1)a_n/a_{n-1}-a_1\big)w_{n-1}>0.
$$
The sum of the weights equals one by letting $z$ increase to one.

Write $c_j=[z^j]\log B_0=(a_j-1/2)/j$ for $j\ge1$. We have $0<c_j\le1/(\pi^2j^2)$. It follows that $B_0$ and its reciprocal have coefficients $O((1+j)^{-2})$. Indeed the convolution of the bound $(1+j)^{-2}$ with itself is at most a constant times that bound, by splitting at half the index. Sum the exponential series with this estimate. Convolving with the respective binomial series gives
$$
                  w_j=O(j^{-3/2}),\qquad r_j=O((1+j)^{-1/2}).
$$
In particular the sum on the left of (17) and its expanded double sum with $H^\circ$ converge absolutely. For fixed $s$ and large $k$,
$$
     \sum_{\substack{j\ge1\\j\ne k+s}}
                \frac{w_j}{|j-k-s|}=O(1/k).
$$
Split outside and inside $[(k+s)/2,2(k+s)]$ and use the weight bound inside. The area energy suffices after multiplying by $A_k^2$.

### 9.2. Factoring the sawtooth

In this section write $z=e^{\mathrm i t}$, $0<t<2\pi$. Use the Fourier coefficient convention $[z^n]$ with measure $dt/(2\pi)$. The function $K_0(t)=\mathrm i(\pi-t)$ has coefficient $1/n$ for $n\ne0$ and zero mean. Put
$$
                  v(t)=\frac{\pi-t}{2\cos(t/2)}
$$
with the continuous value at $\pi$. It is strictly positive and continuous on the circle. We have
$$
                v(t)=\frac{\pi}{e}|B_0(z)|^2.                    \tag{18}
$$
For details, the mean of $\log v$ is $\log\pi-1$, using the zero mean of $\log|1+z|$. For $j\ge1$ the coefficient of $\log v$ is
$$
    (-1)^j\left(\frac1{2j}
           -\frac{1}{\pi j}\int_0^{j\pi}\frac{\sin x}{x}\,dx\right)
         =\frac1{\pi j}\int_0^\infty\frac{e^{-j\pi u}}{1+u^2}\,du=c_j .
$$
Indeed integrate the cosine coefficient of $\log|\pi-t|$ by parts and subtract that of $\log|1+z|$ from the ordinary logarithm series. For the second equality use
$$
       \int_0^\infty\frac{\sin x}{x+b}\,dx
                =\int_0^\infty\frac{e^{-bu}}{1+u^2}\,du
                        \qquad (b\ge0).
$$
Insert $e^{-\epsilon x}$ on the left, use the Laplace integral for $1/(x+b)$, then let $\epsilon$ decrease to zero by dominated convergence on the right and the Dirichlet test on the left. With $b=0$ this gives $\pi/2$ and $b=j\pi$ gives the translated tail. This proves (18).

Using $\sqrt{1-\bar z}/\sqrt{1-z}=\mathrm i e^{-\mathrm i t/2}$ in (18) yields
$$
          K_0(t) W(z)=\frac{\pi}{e}(1+z)
                    \overline{\frac{1-z}{W(z)}} .                 \tag{19}
$$
The left side of (17) cancels the constant part $a$ since $W(1)=0$. The multiplier of $A_k^2$ in what remains is
$$
    \sum_{\substack{j\ge0\\j\ne k+s}}\frac{[z^j]W}{k+s-j}
          =[z^{k+s}](K_0 W)
          =\frac{\pi}{e}(r_{1-k-s}-r_{-1-k-s}).
$$
This proves (17), including the finite part convention.

### 9.3. Which linear combinations can have a finite right side?

Fix $s\in\mathbb Z$. Suppose $f(z)=\sum_{j\ge0}f_j z^j$ has absolutely summable coefficients. Consider the combination $\sum_{j\ge0} f_j H^\circ(j-s)$ first on arbitrary finitely supported residues. It eliminates every residue at each sufficiently large $k$ if and only if
$$
                         f(z)=W(z)P(z)
$$
for a polynomial $P$. In particular every such combination has $\sum f_j=0$. Replacing $H^\circ(j-s)$ by $\mathcal F^\circ(s-j)$ then cancels the area term too. This class includes arbitrary signed summable coefficients and any initial shift. It concerns cancellation that works separately at each large pole. It allows further cancellations specific to the quadratic map to remain possible.

For the proof the hypothesis says $K_0 f$ has Fourier support bounded above. Divide it by $\overline{(1-z)/W(z)}$. The reciprocal of this divisor has integrable boundary values and Fourier support in the nonpositive integers, since up to conjugation it is $(1-z)^{-1/2}/B_0(z)$. Indeed the analytic function converges radially in $L^1$ by domination by $C|1-z|^{-1/2}$ on the circle. Approximate the reciprocal divisor in $L^1$ by antianalytic polynomials, using first radial dilation and then Taylor sums. Since $K_0 f$ is bounded the product retains its upper support bound.

By (19) the result is also $(\pi/e)(1+z)f(z)/W(z)$. This belongs to $L^1$ and has only nonnegative modes, by the same radial argument. Hence $(1+z)f(z)/W(z)$ equals a polynomial in the disk. It vanishes at $-1$ since $W(-1)\ne0$ and $f$ is continuous there. Cancel $1+z$. The converse follows directly from (19). The coefficient bounds show absolute convergence also for the actual quadratic data after this classification.

### 9.4. How the constant at infinity escapes the recurrence

View (17) for $s\ge2$ as a descending random walk with positive integer steps of probabilities $w_j$. Start at $s$ and stop at the first state $1-j\le1$, with $j\ge0$. The probability of visiting state $s-l$ before stopping, for $0\le l\le s-2$, equals $r_l$ by the geometric series for $1/W$. Consequently
$$
  \mathcal F(s)=\frac{\pi}{e}r_{s-2}
       +\sum_{j\ge0}p_s(j)\mathcal F^\circ(1-j),
       \qquad
  p_s(j)=\sum_{l=0}^{s-2} r_l w_{s-1-l+j}.                          \tag{20}
$$
The process takes at most $s-1$ steps. The first term accounts for the only nonzero source at state two. The other coefficients are probabilities of the respective final states and sum to one.

By (18), $B_0(1)=\sqrt{e/2}$. Convolution with the binomial series as in §9.1 now gives
$$
           w_j\sim\frac{j^{-3/2}}{\sqrt{2\pi e}},\qquad
             r_j\sim\sqrt{\frac{e}{2\pi j}}.
$$
Indeed, for the factor $B_0$ or its reciprocal, keep indices at most $j/2$ and use dominated convergence after scaling by the binomial coefficient. Larger indices cost $O(j^{-2})$ in $W$ and $O(j^{-3/2})$ in its reciprocal by the coefficient bounds.

In particular the explicit source in (20) disappears as $s\to\infty$. For $x>0$ the limiting density of final distances is
$$
     \lim_{s\to\infty} s\,p_s(\lfloor sx\rfloor)
       =\frac1{2\pi}\int_0^1\frac{dt}{\sqrt t(1+x-t)^{3/2}}
       =\frac{1}{\pi(1+x)\sqrt x}.
$$
For the Riemann sum, terms with $l\le\epsilon s$ cost $O_x(\sqrt\epsilon+s^{-1/2})$ after scaling, and away from zero use the uniform asymptotics. The density integrates to one by $x=y^2$. Thus the piecewise constant densities converge even in $L^1$, by integrating the minimum with the limiting density. In particular any fixed finite set of final states has vanishing probability. This distributional statement alone does not justify substituting a limiting density against unbounded moving data.

We know $\mathcal F(s)\to a$ by the original area identity. The exactly evaluated $\pi/e$ in (17) makes zero contribution to this limit in (20). The limit is fixed by a weighted tail of negative samples. The argument identifies the tail that has to be evaluated and excludes a universal summable cancellation of its independent residues as a way to retain $a$.

### 9.5. Even cancellation just on the odd poles forces zero sum

There is a stronger conclusion about the constant alone. Allow a two-sided sequence $f_j$ whose sums converge separately on the two half-lines, including conditional convergence. Absorb any integer shift into the indexing. Put
$$
       T(k)=\sum_{j\in\mathbb Z,\ j\ne k}\frac{f_j}{k-j}.
$$
If $T(k)=o(1/k)$ just for **positive odd** $k\to\infty$, then $\sum_j f_j=0$. This already applies if the cancellation is required only at the actual large poles of $H$, by (16). It also prevents gaining any fixed extra power of absolute decay in the multiplier on every odd pole while keeping the constant.

For a proof take a smooth nonnegative nonzero function $\chi$ supported inside $(1,2)$. Then
$$
       \sum_{k\ {\rm odd}}\chi(k/N)T(k)
          \ \longrightarrow\
     \frac12\int_1^2 \frac{\chi(x)}x\,dx\ \sum_j f_j.                  \tag{21}
$$
The left side vanishes in the limit under the hypothesis. For (21) the multiplier of $f_j$ is
$$
   L_N(j)=\sum_{\substack{r>0\\j+r\ {\rm odd}}}
          \frac{\chi((j+r)/N)-\chi((j-r)/N)}{r}.
$$
On $|j|\le4N$ it is within $O(1/N)$ of
$$
     \frac12\int_0^7\frac{\chi(j/N+u)-\chi(j/N-u)}u\,du .
$$
Indeed the integrand has bounded derivatives there after extending smoothly at zero. This is the mesh $2/N$ Riemann sum with one of two choices of offset. In particular $L_N$ tends to the required factor at each fixed $j$, stays bounded, and changes by $O(1/N)$ per step in this range. Outside the range, use directly the denominators $k-j$ in the original sum. The bounds are $O(N/|j|)$ for its size and $O(N/j^2)$ per step. Thus $L_N$ has uniformly bounded total variation on the integers. Summation by parts makes each tail of $\sum_j f_j L_N(j)$ uniformly small by the Cauchy criterion on the respective half-line. This proves (21).

## 10. What changes when sampling twice as often

There is a precise distinction between the interval of possible normalizations in [OddSamples](OddSamples.md) and sampling at **every** positive even integer. Write
$$
             1-\sqrt{1-z}=\sum_{m\ge1}\beta_m z^m .
$$
The $\beta_m$ are positive, sum to one and are $O(m^{-3/2})$. With $\psi=\Gamma'/\Gamma$ one has
$$
\begin{aligned}
 a-\sum_{m\ge1}\beta_m H^\circ(2m)
   &=\sum_{m\ge1}\beta_m\mathcal F^\circ(-2m)\\
   &=\frac{31\pi}{128}
       -\frac12\sum_{l\ge1}\beta_l A_{2l}^2
                  \big(\psi(l+1)-\psi(l-1/2)\big).                \tag{22}
\end{aligned}
$$
In particular $b_1$, the even coefficients and the even samples suffice to fix $H(0)$ uniquely. The formula holds for arbitrary finite-energy real coefficient data with $b_{-1}=1$, $b_1=1/8$ and $a$ interpreted as $H(0)$.

Indeed the multiplier on $A_k^2$ on the left is the finite part at $z=k$ of
$$
   -\frac1z-\sum_{m\ge1}\frac{\beta_m}{2m-z}
             =\tfrac12 B(-z/2,3/2).
$$
Use the binomial expansion for $\Re z<0$ and continue. Absolute convergence after taking finite parts follows as in §9.1. The multipliers at $-1,1$ are $\pi/4,-\pi/2$ respectively, and those at every odd $k\ge3$ vanish. At $2l>0$ expand the gamma quotient to constant order and use $\psi(3/2-l)=\psi(l-1/2)$ by reflection. This gives (22). The digamma difference is elementary by the half-integer formulas, and it is $O(1/l)$ by the recurrence and monotonicity of $\psi$.

The even-residue series on the right has gained decay in its weights. The left is precisely a difference in which the area cancels if one uses only the full-plane samples. An additional evaluation using the critical recurrence is still needed.

The [exact checks](check_sampling.py) verify (6) on finite lists, the coefficient substitutions in §7 including the edge correction, and finite instances of the beta and denominator identities. They do not test convergence.
