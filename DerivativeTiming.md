# The derivative over all return times

1 January 2027. Informal proof. Let $P_i=f_c^{i+1}(0)$, $f_c(z)=z^2+c$, $J_i=(f_c^i)'(c)$, $dm=dA/\pi$, $a=m(M)$ for the Mandelbrot set $M$. Thus
$$
 P_0=c,\qquad J_0=1,\qquad P_{i+1}=P_i^2+c,\qquad J_{i+1}=2P_i J_i .
$$
Use $p=m+1$, $h=4^{-m}$, $\xi=2^{-m}$ and $X=X_m=J_p/2$. Use [the interpolation polynomial](BranchProjector.md#4-an-anchor-whose-entire-orbit-is-known) at $-2$,
$$
  l=20m,\qquad
  K_l=(X+2/h)^l\operatorname{pp}_{-2}(X+2/h)^{-l},\qquad
  V=K_l\left(1-\frac{h^2 X^2}{16}\right)^l .
$$
The notation $\operatorname{pp}_{-2}$ means the principal part at $c=-2$. Both $K_l$ and $V$ are rational-coefficient polynomials. Write $X'$ for parameter differentiation of the whole product. For each attracting component $U$ of period $d_U$ use its multiplier $\lambda_U$ and inverse chart $g_U(v)=\sum_{j\ge0}g_{U,j}v^j$. Define
$$
  \mathcal A(s)=\sum_{\ell\ge1}E_\ell\,16^{-s\ell},\qquad
          E_\ell=\sum_{U,j:\ d_U j=\ell}j|g_{U,j}|^2 .
$$
Then $\mathcal A(0)=a$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and angular integration on the multiplier disks. We also use $\mathcal A(\infty)=0$. This series occurs in [ClockMellin](ClockMellin.md).

## 1. A single temperature

Let $m\to\infty$, $N=kp+r$ with integers $k\ge1$ and $0\le r\le m$. For every fixed $t>0$ put
$$
     U_k(t)=\int_{\mathbb C} e^{-t|J_k(w)|^2}dm(w).
$$
Uniformly over **all** such $k,r$ we have
$$
 \boxed{\begin{aligned}
   \int_{\mathbb C}|V X'|^2 e^{-t|J_N|^2}dm
                    &=U_k(16^r t)+o(1),\\
   \int_{\mathbb C} V (X')^2 e^{-t|J_N|^2}dm
                    &=U_k(16^r t)+o(1).
 \end{aligned}}                                                       \tag{1}
$$
Here $U_1(16^r t)=1/(4\cdot16^r t)$, and whenever $k\to\infty$,
$$
                     U_k(16^r t)=\mathcal A(r/k)+o(1)
$$
uniformly over the offsets. For example either integral at $N=(m+1)^2$ tends to $a$. In the second integral the polynomial factor is holomorphic, of degree at most $(3l+2)(2^{m+1}-1)$. One can also use $V|X'|^2$. Only one real branch at the first return contributes to these limits.

Here is a stronger comparison that explains why the timing ratio matters. Take the inverse of $X$ near $-2+h\,3\pi^2q^2/8$ for any fixed positive odd $q$, called $c=Z_m(w)$ in [BranchProjector §2](BranchProjector.md#2-a-rational-choice-for-the-critical-orbit). On every fixed disk in the $w$ plane it is defined for all large $m$. Use the chordal metric $\chi$ on the sphere, and put
$$
   L_{m,0}=1,\qquad
   L_{m,r}=-4^r\frac{\sin(\pi q\,2^{r-p})}{\pi q\,2^{r-p}}
                                     \quad(1\le r\le m).
$$
Then for almost every $w$,
$$
  \boxed{\displaystyle
    \sup_{k\ge1,\ 0\le r\le m}
    \left[\chi\left(\frac{J_{kp+r}(c)}{L_{m,r}},J_k(w)\right)
     +\chi\left(\left|\frac{J_{kp+r}(c)}{L_{m,r}}\right|^{2/k},
                              |J_k(w)|^{2/k}\right)\right]\to0 .}      \tag{2}
$$
The assertion also holds with the respective complex arguments $J_{kp+r}(c)$ and $L_{m,r}J_k(w)$, with their corresponding absolute powers. For $r\le p/2$, $r>0$, one may replace $L_{m,r}$ by $-4^r$ throughout. There is no lower bound on $k$ beyond $k\ge1$ in (2).

## 2. The exact derivative in the return coordinate

Write $t_q=3\pi^2q^2/8$ and $\gamma_q=(-1)^{(q+1)/2}2/(\pi q)$. By [ReturnCoordinates (10)](ReturnCoordinates.md#inverse-branches-and-their-error), on a fixed disk,
$$
 \begin{aligned}
    (c+2)/h&=t_q+O(mh),\quad |\Im c|\lesssim h^2,\quad
                    |Z_m'|\asymp h^2,\\
    J&=J_m(c)=h^{-1}\gamma_q(1+O(mh)),\qquad P_m(c)=w/J .
 \end{aligned}                                                       \tag{3}
$$
The imaginary bound uses the real center $Z_m(0)$. The estimates extend to $|w|\le2^{m/64}$ with $O(mh)$ replaced by $O(mh+h|w|)$ and $|\Im c|\lesssim h^2|w|$. Indeed use local inversion of $hX(-2+hu)$ with bounded derivatives at $t_q$ and the convergence with derivatives there. Throughout this larger disk all $P_i(c)$, $0\le i\le m$, have modulus at most two since $|P_m|<2$ and escape is irreversible. They lie within $O(h|w|)$ of the real segment $[-2,2]$ by comparison from the center over at most $m$ steps. All except possibly the last are bounded away from zero by the product lower bound on $|J|$.

The partial product is uniformly
$$
                   J_r(c)/L_{m,r}=1+O_q(mh+h|w|).                  \tag{4}
$$
Indeed for $1\le i<m$ compare $P_i$ with $2\cos(\pi q\,2^{i-p})$. In the argument for [ReturnCoordinates (9)](ReturnCoordinates.md#the-growing-list-of-real-centers), the adjusted error through step $i$ is $O((i+1)4^i h^2)$, with the adjustment $O(h)$. The change from $(c+2)/h$ to $t_q$ costs $O_q(4^{i-m}(mh+h|w|))$. At $i=0$ use the negative cosine. These errors sum to $O_q(mh+h|w|)$ and the cosine factors are separated from zero since $q$ is fixed and odd. Multiply and use the double angle identity. In particular $|L_{m,r}|\asymp_q4^r$.

For fixed $w$, consider
$$
   S(Y)=J f_c^p(Y/J),\qquad y_i=S^i(0),\qquad d_i=[Y^2] S^i(Y),
                  \qquad v_i=f_w^i(0) \quad(i\ge1).
$$
Exactly
$$
  y_1=w,\quad d_1=1,\quad d_{i+1}=S'(y_i)d_i,\qquad
  J_{ip}(c)=2y_i d_i,\qquad J_i(w)=2v_i J_{i-1}(w).                  \tag{5}
$$
Indeed $S^i(Y)=J f_c^{ip}(Y/J)$, so $d_i=J_{ip-1}(c)/J$. For $h|Y|^2$ sufficiently small,
$$
 \begin{aligned}
   S(Y)&=w+Y^2+O_q(h|Y|^4),\qquad S'(Y)=2Y(1+O_q(h|Y|^2)),\\
   (f_c^r)'(c+Y^2/J^2)&=J_r(c)(1+O_q(h|Y|^2)),\qquad 0\le r\le m.
 \end{aligned}                                                       \tag{6}
$$
For the first line propagate the initial displacement $\delta=Y^2/J^2$ at $c$. It stays $O(4^i|\delta|)$ for $i\le m$ by summing the squares in the difference recurrence while $4^m|\delta|$ is small. The final nonlinear error is $O(4^{2m}|\delta|^2)$ before multiplication by $J$. Differentiate on a disk of radius comparable to $|Y|$ by Cauchy's estimate. For the second line, sum relative errors in the individual derivative factors using the lower bounds after (3).

## 3. Inside attracting components

Fix $w$ in an attracting component off its center. The model marks $v_i$ are bounded and separated from zero. By (6) one has $\sup_i|y_i-v_i|=O_w(h)$. Indeed a finite prefix enters a trapping disk for a contracting iterate of $f_w$. On that disk and the finitely many intermediate images the corresponding maps stay $O_w(h)$ apart, with a common strict contraction bound for a full turn. Sum the geometric errors. By (4)–(6),
$$
      \frac{J_{kp+r}(c)}{L_{m,r} J_k(w)}
             =(1+O_w(mh))\prod_{i=1}^k(1+O_w(h)).                   \tag{7}
$$
The logarithm of the modulus of the quotient is $O_w(mh+kh)$, proving the assertions about the powers. For the complex comparison the relative error tends to zero for $k\le C_w m$. For larger $k$ use $|J_k(w)|\asymp_w\beta^k$, $\beta=|\lambda_U(w)|^{1/d_U}<1$, by exponential convergence along each phase. Taking $C_w$ large makes $4^m\beta^k\exp(O_w(kh+mh))$ uniformly small in this range. This proves (2) and its version with $L_{m,r}$ multiplied back in.

In particular if $k\to\infty$ and $r/k\to s$ in $[0,\infty]$, then
$$
      e^{-|J_{kp+r}(c)|^2}\longrightarrow
                      \mathbf1_{\{\beta<4^{-s}\}}                   \tag{8}
$$
except possibly when $\beta=4^{-s}$. For each fixed $s$ the equality sets have zero area by the multiplier charts. We may discard the countable centers and the part of $M$ outside attracting components by exceptional nullity.

## 4. Exterior control through every later iterate

We give the estimates also on a growing disk for a second use in §6. Fix $g_0>0$ and take $G(w)\ge g_0$, $|w|\le 2^{m/64}$, where $G$ is the parameter Green function. Write
$$
    \Phi(w)=\exp(G(w)+i\theta),\qquad R_j=\exp(2^{j-1}G(w)).
$$
Here $\Phi$ is the direct exterior map. Uniformly in this region, with constants depending on $g_0$,
$$
       |v_j|\asymp R_j,\qquad |J_j(w)|\asymp 2^j R_j^2/R_1,\qquad
       v_j=\Phi(w)^{2^{j-1}}(1+O(|w|/R_j^2))                       \tag{9}
$$
in the last relation once $R_j$ is large. To verify these bounds, on compact exterior annuli the orbit escapes uniformly and all finite prefixes avoid zero. For large $|w|$ start directly with $v_1=w$. On the escape tail use the convergent product for the exterior coordinate, whose logarithmic correction from $v_j$ is bounded by $C|w|/|v_j|^2$ by repeated squaring. In particular $R_1\asymp1+|w|$. The errors are absolutely summable in the product of the $v_j$, and $\prod_{a=1}^j R_a=R_j^2/R_1$.

Let $i$ be the first index with $R_i\ge\xi^{-7/10}$. Thus
$$
    i=O_{g_0}(\log m),\qquad
       \xi^{-7/10}\le R_i\le\xi^{-7/5},\qquad hR_i\le\xi^{3/5}.
$$
Through this index the last input to (6) has size $O(R_{i-1})$. As long as $\epsilon_j=|y_j-v_j|/R_j\le1$, (6) gives
$\epsilon_{j+1}\le C\epsilon_j+C hR_{j+1}$ for $j<i$. Starting at zero the total amplification is at most polynomial in $m$, justifying the bound through $i$. Equations (5)–(6) then give relative errors
$$
     y_k/v_k=1+O(\xi^{1/2}),\qquad
          J_{kp}(c)/J_k(w)=1+O(\xi^{1/2})\quad (k\le i).            \tag{10}
$$
For $k<i$ the same error holds for $J_{kp+r}(c)/(L_{m,r}J_k(w))$ by (4) and (6). At $i$ we have $|J_{ip}(c)|\gtrsim \xi^{-7/5+1/64}$ by (9).

### A small angular exception

Exclude $|\sin(2^i\theta)|<\xi^{1/20}$. The excluded $w$-area is at most
$$
                   C_{g_0}(1+\log m)\xi^{1/20-2/64}.
$$
Indeed the inverse exterior derivative is bounded on $G\ge g_0$, the exterior annulus has area $O_{g_0}(\xi^{-2/64})$, and we may sum over the possible indices. These areas are summable in $m$.

Set $u=f_c^{ip}(0)=y_i/J$. By (3), (9), (10),
$$
 u=(h/\gamma_q)R_i e^{i2^{i-1}\theta}(1+O(\xi^{1/2})),\qquad
                \xi^{13/10}\lesssim |u|\lesssim \xi^{3/5}.
$$
Thus $|\Im(u^2)|\gtrsim \xi^{1/20}|u|^2$. In this subsection write $z_0=c+u^2$, $z_j=f_c^j(z_0)$, $H=h+|u|^2$. Then $|z_0+2|\lesssim H$ and $|\Im z_0|\gtrsim \xi^{1/20}|u|^2$ since $|\Im c|\lesssim h^2\xi^{-1/64}$. Take $t$ maximal with $4^t H\le c_0$ for small fixed $c_0>0$, so $0\le t<m$, $4^t\asymp1/H$. Following the orbit $-2,2,\ldots$ gives
$$
 |z_j-2|\lesssim4^j H\quad(1\le j\le t),\qquad
   \left|\prod_{j<b}2\Re z_j\right|\asymp |(f_c^b)'(z_0)|\asymp4^b
                   \quad(0\le b\le t).
$$
Indeed the deviations satisfy the quadratic error bound with linear factor four and additive error $O(h)$, and their sum is $O(c_0)$. Divide the imaginary-part recurrence by the real product. The accumulated forcing costs $O(|\Im c|)$ after division. Hence
$$
 |\Im z_t|\gtrsim 4^t \xi^{1/20}|u|^2
             \gtrsim \xi^{1/20}|u|^2/(h+|u|^2)\gtrsim\xi^{13/20}.
$$
For the dynamical Green function $g_c$ one has $|g_c-\mathcal C|\lesssim \xi$ by telescoping the one-step bound in [BranchProjector §3](BranchProjector.md#3-the-error-over-the-entire-fiber). On bounded disks the Chebyshev height $\mathcal C$ dominates a constant times the absolute imaginary part. Thus $g_c(z_t)\gtrsim \xi^{13/20}$.

### Lower bounds on all subsequent derivatives

For every $b\ge0$ put $Y=f_c^b(z_t)$. Then
$$
             |(f_c^b)'(z_t)|\gtrsim4^b\xi^{13/10}.                  \tag{11}
$$
Indeed $g_c(Y)\gtrsim 2^b \xi^{13/20}$. For $Y$ in a fixed large disk this forces $b\le (13/20)m+O(1)<m$. We also have $\mathcal C(Y)\gtrsim 2^b\xi^{13/20}$, so the distance from $Y$ to $[-2,2]$ is at least a constant times $4^b\xi^{13/10}$ by the square-root modulus of $\mathcal C$. All critical values of $f_c^b$ lie within $O(h\xi^{-1/64})$ of this segment by (3). Thus there is a holomorphic inverse taking $Y$ to $z_t$ on a disk of comparable radius. Its image is bounded by elementary escape. Cauchy's derivative estimate on this inverse proves (11).

If $|Y|$ is large, the preceding mark has square $Y-c$ and all earlier ones are bounded by the maximum of two and its modulus. In particular all critical values of $f_c^b$ have modulus $O(\sqrt{|Y|})$. Use the inverse on the disk of radius $|Y|/2$. Its image is again bounded, since $|Y|\le C^{2^b}$ from the bounded input and sufficiently large inputs satisfy $|f_c^b(v)|\ge2(|v|/2)^{2^b}$. The derivative is therefore bounded below by a constant times $|Y|$, which is $\gtrsim\exp(g_c(Y))\gtrsim 4^b\xi^{13/10}$. The case $b=0$ is immediate.

Combining (10), the products up to $t$ and (11) gives
$$
       |J_{ip+n}(c)|\gtrsim \xi^{-1/10+1/64}4^n
                                              \qquad(n\ge0).       \tag{12}
$$
For all $k\ge i$ this divided by $|L_{m,r}|$ at $n=(k-i)p+r$ grows uniformly to infinity even after the $2/k$ power, since $i=O(\log m)$. The model product in (9) does too. For $k<i$ use the relative comparison in (10). The summable exceptional areas and a countable exhaustion of the exterior prove (2), including its variant with the factor $L_{m,r}$ restored. On $1\le r\le p/2$ the sine quotient is $1+O_q(\xi)$, sufficient for both comparisons.

## 5. A small derivative forces a small mark

Write $Y=J_N(c)$ and $s=hX(c)$. On $|c|\le4$ we have $|P_N|\lesssim 1+|Y|$ by the large-target inverse argument in (11) applied to $f_c^N(c)$. This also bounds all earlier marks up to an absolute factor. On $|c|>4$ every derivative factor has modulus greater than eight and each earlier mark is bounded by $|Y|$. Thus
$$
                  |X|\le[C(1+|Y|)]^{m+1}.
$$
By [BranchProjector (10)](BranchProjector.md#4-an-anchor-whose-entire-orbit-is-known) and $l=20m$, on each band $j\le |Y|<j+1$ for integers $j\ge m^2$ the absolute integral with any of the three weights in §1 is at most
$$
                   \exp(-tj^2+C m^2\log(j+2)).
$$
Indeed change variables under $X$ to the disk just bounded and use $|1-s^2/16|\le 1+|s|^2$. This sum tends to zero independently of $N$.

### Stopping on a fixed scaled disk

Work first on $|c+2|\le C_0 h$. For $1\le B_0\le m^2$,
$$
 m\{|c+2|\le C_0 h,\ |J_N(c)|\le B_0\}
                         \lesssim_{C_0} h^4 B_0^2 .                  \tag{13}
$$
To see why the derivative suffices, call a mark small if $|P_i|\le B\xi$ for a large fixed $B$. Take $\beta$ the fixed point near two and $\Delta(z)=|z^2-\beta^2|^{1/2}$. Along an ordinary block the factor
$$
    |2z|\frac{\Delta(z)}{\Delta(f_c(z))}
                =\frac{2|z|}{|z^2+c+\beta|^{1/2}}
$$
exceeds $1.9$ since $c+\beta=O(h)$. The first $m-C_B$ marks starting at $c$ or just after a small mark follow $-2,2,\ldots$ within $1/10$ by induction. The factor on these is at least $2(1-O_B(h))$. Each whole ordinary block ending just before a small mark contributes at least $b/h$ to the product of the moduli of $2P_i$, with $b>0$ fixed. Indeed the initial $\Delta$ is $O_B(\xi)$ and at the small mark it is bounded below. Any ordinary prefix of length $j$ contributes at least $b'(1.9)^j$. If a mark of modulus at most $3/2$ occurs in the prefix, apply the metric estimate up to the last such mark, gaining a factor of order $\xi^{-1}$. Its own derivative has modulus at least $2B\xi$ and subsequent factors have modulus above three. Otherwise use the larger factors directly. One may discard a null set of degeneracies.

In the absence of small visits the derivative already exceeds $m^2$. If every small visit through index $N-1$ had modulus greater than $D_0 B_0 h$, each completed block including that mark would contribute at least $2bD_0 B_0$. The remaining ordinary prefix has a fixed positive lower bound. Choose $D_0$ sufficiently large. This proves existence of a mark at most $D_0 B_0 h$ whenever $|Y|\le B_0$. Now apply the constant-threshold stopping estimate of [DepthBlock §2](DepthBlock.md#2-stopping-at-a-finite-small-value) with $\delta=h$, $E=B_0$. The area bound there sums over **all** lists of visit lengths up to the first stop, proving (13) with no factor $N$. In particular, at fixed $B_0$, up to arbitrarily small area in units of $h^4$, the first small visit satisfies
$$
                |P_{m+j}|\le C_1 h,\qquad |j|\le C_2                \tag{14}
$$
for fixed constants. This uses the savings for a long first block and a large first small mark in that estimate.

There is also uniform angular control. On $|Y|\le m^2$ in this scaled disk, with $u=(c+2)/h$,
$$
              \Re u\ge0,\qquad |\Im u|+|\Im s|\lesssim_{C_0}\xi.     \tag{15}
$$
Indeed the forced prefix has length $m-O(1)$, and the small mark just obtained is $O(m^2 h)=O(\xi)$. At $j=m-C_3$ with a sufficiently large fixed $C_3$ the Chebyshev comparison backwards to $j$ gives $|\Im P_j|\lesssim \xi$ as in DepthBlock (4). The functions $P_j(-2+hu)$ converge with derivative to $2\cos(2^{-C_3}\sqrt{2u/3})$. Take $C_3$ large enough for the real part of the derivative to be strictly negative on the entire fixed disk, bounded away from zero. Integrating vertically from the real axis gives $|\Im u|\lesssim\xi$, and bounded derivatives of $H_m$ give the same bound for $|\Im s|$. The small mark forces $|c|\le 2$, proving the first inequality.

### Large values of the first product

On $|Y|\le m^2$ and $|s|\ge1/100$ we have $|c+2|\lesssim h$. Here is a proof. We must have $N>p$, since $J_p=2X$. All marks through $P_{m+1}$ have modulus at most two. Otherwise the escape bound forces every subsequent modulus above two and $|Y|\ge2|X|4^{N-p}$. Hence
$$
              |s|=2\prod_{i=0}^m(|P_i|/2)\ge1/100
$$
implies a uniform positive lower bound for all these factors. Also $c\to-2$ uniformly. Indeed $|c|\le2-\delta_0$ for any fixed deficit $\delta_0>0$ would give $|P_i|^2\le 4-\delta_0$ for every $i\le m$, contradicting the product bound. Thus $|c|\to2$, and $|c||c+1|\le2$ forces the claimed limit.

Let $\delta=|c+2|$. With the fixed point and metric above, $\Delta(c)\asymp\sqrt\delta$ since $c+\beta$ has a simple zero at $-2$. The exact product formula gives
$$
 |J_{m+1}(c)|\Delta(c)
    =2^{m+1}\Delta(P_{m+1})
         \prod_{i=0}^m\frac{|P_i|}{|P_i^2+c+\beta|^{1/2}}
        \lesssim 2^{m+1}\exp(Cm\delta).
$$
Here each denominator is bounded below and $c+\beta=O(\delta)$. Since $|J_{m+1}|\ge 1/(50h)$, we get $\sqrt\delta\lesssim 2^{-m}\exp(Cm\delta)$. First use $\delta=o(1)$ to deduce $\delta=O(2^{-m})$, then substitute to obtain $\delta=O(h)$.

By (15) and compact convergence, $s$ is now within $o(1)$ of $[-2,\rho_*]$ from [BranchProjector §4](BranchProjector.md#4-an-anchor-whose-entire-orbit-is-known). On the portion with $|s|\ge1/100$, the factor $|1-s^2/16|$ is uniformly below one for large $m$. Apply (12) there from BranchProjector with $\eta$ small enough to get $|V|\le C\alpha^l$ for a constant $\alpha<1$. Here $|X'|\lesssim h^{-2}$ by boundedness of $H_m'$ on the scaled disk. Even (13) at $B_0=m^2$ now proves negligible contribution.

### The small first targets and the limiting integral

For $|s|\le1/100$, by (11) of BranchProjector we can discard all but the first branch at cost
$$
     O\left(h^{-2}[(5/6)(1+10^{-4}/16)]^l\right)=o(1).
$$
Indeed the summed error bound applies also to the absolute weights on the discarded roots. The area factor here is in the $w=X$ plane by change of variables. On the first branch $u$ remains bounded. When $|Y|\le m^2$, (15) gives $|1-s^2/16|\le1+C\xi^2$, so $V$ stays bounded there. As $|X'|\lesssim h^{-2}$, (13) on successive unit bands with the Gaussian permits restriction to $|Y|\le B_0$ with arbitrarily small integral error by taking fixed $B_0$ large.

Use (14). On the retained bounded $u$ disk, each of the finitely many functions $P_{m+j}$ converges in that coordinate with derivative to $2\cos(2^j\sqrt{2u/3})$. Its zeros there are simple, at $u=t_{q'}4^{-j}$ for $q'>0$ odd. Thus only finitely many disks of radius $O(h^2)$ about the corresponding moving centers in $c$ are needed up to arbitrarily small error. On each, $s\to H(t_{q'}4^{-j})$. A nonzero limit makes $(1-s^2/16)^l\to0$. A zero limit on the first branch requires $t_{q'}4^{-j}=t_1$ by uniqueness in the rectangle of BranchProjector. This means $q'=1$, $j=0$. On that disk $|P_m|=O(h)$ so $|X|$ is bounded. This proves tightness in the first target for all the weighted integrals. The finite selection matters since other nonzero limiting values of $H$ can approach zero.

On each fixed disk in $w$ the selected branch now has $V\to1$ and $h^2 X'\to1/t_1$ uniformly. Thus after change of variables the same result holds for the complex polynomial weight $V(X')^2$ as for the positive weight. For fixed $k$ and fixed $r$ use (5)–(6) to compare with $e^{-16^r t|J_k(w)|^2}$. For fixed $k$ and $r\to\infty$, both functions tend to zero off the finite zero set of $J_k$. For $k\to\infty$, take any subsequence with $r/k\to s_*\in[0,\infty]$. Both functions tend almost everywhere to the indicator in (8) inside $M$ and to zero outside by §4. Apply bounded convergence on the disk. The model tails are uniformly small since $|J_k(w)|\ge2|w|$ for $|w|>2$. These alternatives after subsequence extraction prove the uniform assertion (1).

Finally, angular integration of $|g_U'|^2$ on the multiplier disk of radius $4^{-s_* d_U}$ gives the contribution of $U$ to $\mathcal A(s_*)$. Continuity of the series on $[0,\infty]$ follows from summability at zero. This proves the growing-$k$ assertion too.

## 6. Exact normalization at the first observation

The weight $V$ in (1) has a nonconstant sum on the first fibers because of the last factor in its definition. A slightly modified polynomial restores the sum to one **exactly**, with all conclusions of (1) preserved. Put
$$
 \begin{aligned}
  d&=\lceil\sqrt m\rceil,\qquad L=2^{\lceil\log_2(20m)\rceil},
     \qquad y=s^2/16,\qquad s=hX(c),\\
  t_L&=\sum_{X(b)=0}(b+2)^L,\qquad T(c)=(c+2)^L/t_L,\\
  F(s)&=(1-y)^l\sum_{j=0}^{d-1}\binom{l+j-1}j y^j,\qquad
  V_*(c)=K_l(c)F(s)+T(c)(1-F(s)).
 \end{aligned}                                                       \tag{16}
$$
For all sufficiently large $m$, this is a polynomial over $\mathbb Q$, of degree less than $(3l+2d)(2^{m+1}-1)$. Then
$$
   \sum_{X(c)=w}V_*(c)=1,\qquad
   \int_{\mathbb C} V_*(c)|X'(c)|^2 e^{-\tau |X(c)|^2}dm(c)=1/\tau   \tag{17}
$$
for every target, counting multiplicities, and every $\tau>0$. In fact the first Gaussian may be replaced by any function of $X$ with absolute integrability, giving its ordinary plane integral.

To check the denominator, $X/2^m=\prod_{i=0}^m P_i$ is monic integral, so its shifted power sums are integers by Newton's identities. The first shifted sum is odd. The contributions at $i=0,1$ are two and three, and for $i\ge2$ the second leading coefficient of $P_i$ is $2^{i-1}$ by the recurrence. Hence each later contribution is even. Reduce the polynomial modulo two, keeping root multiplicities in an algebraic closure. Since $L$ is a power of two, the $L$th sum is the $L$th power of the first there. Newton's identities commute with this reduction. Thus $t_L$ is odd. Since $L<\deg X$ eventually, only leading coefficients are used and the sum is unchanged when $X$ is replaced by $X-w$. This proves (17) using (2) of BranchProjector and change of variables.

We give the error checks needed to use $V_*$ in (1). The identity
$$
      1-F(s)=y^d\sum_{j=0}^{l-1}\binom{d+j-1}j (1-y)^j             \tag{18}
$$
follows by congruences at $y=0,1$ and the degree bound $l+d-1$. Thus $0\le F\le1$ on $[-2,\rho_*]$. The short sum in (16) and its first derivative on fixed disks cost at most $\exp(O(\sqrt m\log m))$. The large-$Y$ estimate in §5 still applies since all new degrees in $c$ outside $X$ and in $s$ are $O(m)$, $|t_L|\ge1$, and $|c|\lesssim 1+|Y|$.

On $|Y|\le m^2$, $s$ is uniformly within $o(1)$ of $[-2,\rho_*]$ by the large-first-product argument of §5 with any fixed positive cutoff. Thus $|F|\le e^{o(m)}$. For $|c+2|\le1/2$ the second term of $V_*$ is at most $2^{-20m}e^{o(m)}$. For $|c+2|\ge1/2$ we have $|s|\lesssim e^{-\delta m}$ for some fixed $\delta>0$. Indeed either $|X|\le m^2$ or the marks through $P_{m+1}$ have modulus at most two by the escape argument. In the latter case $|c|,|P_1|\le2$ imply a fixed deficit of $|c|$ from two away from that half-disk, giving the exponential product bound as before. Now (18) gives $|1-F|\le\exp(-c_1m^{3/2})$ there. On the entire region $|c|\le4$ for large $m$, and the first target has modulus at most $3/h$. These errors absorb the change-of-variables cost $9h^{-2}(2^{m+1}-1)$ even in absolute first moment. They also give vanishing squared error.

For $K_l F$, the discarded branches on $|s|\le1/100$ cost at most an extra $\exp(o(m))$ factor in the exponentially decaying bound of §5. On the retained branch use (15) and integrate the derivative of $F$ along a vertical segment to the real axis. The derivative there is $\le\exp(o(m))$ since $|1-y|\le1+O(\xi^2)$. Thus $|F|\le1+o(1)$ on this branch. It tends to one on each fixed $w$ disk by (18). On every retained chart with nonzero limiting $s$, and on the part $|s|\ge1/100$, $F$ decays exponentially by (16). On the latter part choose $\eta$ small in BranchProjector (12) as before. This gives exactly the same tightness and limits for $K_l F$. The second term of $V_*$ is negligible for both signed tests by the absolute first moment, and for the positive test by the triangle inequality in the weighted $L^2$ space. This proves (1) with $V_*$.

The distinction between the two observations remains essential. At the first one the Gaussian integral (17) is exactly known. At the later one the polynomial $J_N$ is evaluated at the separate inverse images of $X$, and (17) gives no identity replacing that observation by the first. Already the limiting models at $k=1$ and offsets $r=0,1$ differ by a factor of sixteen. For growing $k$ the limiting values give every $\mathcal A(s)$, including $a$ at zero. A finite evaluation of that endpoint is still missing.
