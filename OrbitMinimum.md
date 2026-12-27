# A power bound for the minimum of the critical orbit

Let $f_c(z)=z^2+c$ and $z_i(c)=f_c^i(0)$. Write $|E|$ for planar area and $\log^+ t=\max(0,\log t)$. At a zero of $z_i$ we give $\log^+(1/|z_i|)$ the value $+\infty$.

**Theorem.** There are absolute constants $B,C$ such that for every $N\ge1$ and $u\ge0$,
$$
 \boxed{\quad
 \left|\left\{ |c|\le2:
  \max_{1\le i\le N}\log^+\frac1{|z_i(c)|}
                          > B\log(2N)+u \right\}\right|
       \le C e^{-u/2} .\quad}                                      \tag{1}
$$
In fact, the same bound holds for the area where
$$
 Y(c)=\sup_{i\ge1}\left(\log^+\frac1{|z_i(c)|}-B\log(2i)\right)^+
$$
exceeds $u$, with $x^+=\max(0,x)$. Thus almost every parameter in the disk satisfies $|z_i(c)|\ge e^{-Y(c)}(2i)^{-B}$ simultaneously for all positive times, and $e^{bY}$ is integrable there for every $0<b<1/2$. The exponent $1/2$ is chosen for convenience. Section 9 shows that any exponent below two works with a suitable $B$.

At a center $a$ of least period $J$ put $A(a)=|(f_a^{J-1})'(a)|$, with a spatial derivative. Section 8 deduces the stronger form of the [estimate at centers](BasinScale.md)
$$
 \log^+ A(a)\le B\log(2J)+Y_a,\qquad
 \sum_a m(a)e^{bY_a}<\infty\quad(0<b<1/2),                         \tag{2}
$$
where $m(a)$ denotes the area of the component. Neither estimate assumes a tail bound on the periods.

This is an informal argument. The proof of (1) uses a Lean bound for a spatial derivative in terms of the first visit to a larger disk. We check its multiplier hypothesis even on attracting components. The main issue is cumulative loss. We track the logarithm of the reciprocal minimum at dyadic times and subtract a linear function of the dyadic index. Each large rise in the running maximum of this difference gives a small area fraction in a parameter disk. To multiply these fractions over many intervals we need control of **ratios** of earlier orbit points, including very small ones. We obtain this by pairing opposite inverse branches and bounding the overlap of their intermediate images.

## 1. Selecting the return and its scale

Write $y_i=|z_i|$ and $s_j=\min_{1\le i\le j}y_i$. Initially omit the countable union of the finite zero sets of the polynomials $z_i$, $i\ge1$. A zero at the final time will be allowed when we vary the parameter. For integers $p\ge0$ define
$$
 F_p=-\log s_{2^p},\quad E_p=F_p-128p\log 2,\quad
 M_p=\max_{0\le v\le p}E_v,\quad \Delta_p=E_{p+1}-M_p.
$$
Consider a parameter $c_*$ and a band $n=2^p$ with $\Delta_p\ge d_*$, where the absolute constant $d_*$ will be chosen sufficiently large. Take the first $g$ attaining $s_{2n}$. Then $n<g\le2n$. For $K=\exp(M_p-E_p)$ and every dyadic $\ell\le n$ we have
$$
 \frac{s_\ell}{y_g}\ge e^{\Delta_p}
                \max\{K,(n/\ell)^{128}\},\qquad
 \frac{s_\ell}{s_n}\ge (n/\ell)^{128}/K .                           \tag{3}
$$
These follow by comparing $F_{p+1}$ and $F_p$ with $F_{\log_2\ell}$, and using $s_\ell\ge s_n$ for the term with $K$.

Put $\ell_b=2^{-b}n$ for $0\le b\le p$ and $\lambda_q=2-1/(q+1)$. Fix a small absolute $\delta>0$. Choose the **largest** $q\in\{0,\ldots,p\}$ for which there are times
$$
 n<J_0<\cdots<J_q=g,\qquad J_b-J_{b-1}\le\ell_b\quad(1\le b\le q),
$$
satisfying
$$
 y_{J_b}\le \frac{\delta\lambda_q}{(1+b)^2}s_{\ell_b}
                       \qquad (0\le b<q).                          \tag{4}
$$
The choice $q=0$ always works. The increase from $\lambda_q$ to $\lambda_{q+1}$ leaves room to transfer the inequalities to a nearby parameter in Section 6.

Fix one such list and an index $h\le\ell_q$ attaining $s_{\ell_q}$. Write
$$
 \sigma=y_h,\quad x=z_g,\quad U=z_g/z_h.
$$
Choose a dyadic number $X$ at $c_*$ by
$$
 X^{64}\le \sigma/y_g <(2X)^{64}.
$$
By (3),
$$
   X\ge \tfrac12 e^{d_*/64},\qquad
   K\le(2X)^{64},\qquad 2^q\le(2X)^{1/2},\qquad
   \Delta_p\le64\log(2X).                                         \tag{5}
$$
We keep the indices and $X$ fixed as $c$ varies. In particular $\sigma=|z_h(c)|$ is now a moving scale.

**Claim.** The map $U$ has a holomorphic right inverse through $c_*$ on $|u|<R=X^{-16}$. Its image is in $|c|\le2$ and the parameter over zero has exact period $g$.

For the estimates leading to the claim, assume at a running parameter that $y_i>0$ for $1\le i<g$, and put $S_b=s_{\ell_b}$. Our other running assumptions are
$$
 \begin{aligned}
 & |U|\le 2R,\qquad S_q\le\sigma\le2S_q,\qquad
 y_{J_b}\le \frac{4\delta}{(1+b)^2}S_b\quad(0\le b<q),\\
 & \frac{y_i}{S_0}\ge\frac14
       \left(\frac{n}{2i}\right)^{64}(2X)^{-64}\quad(1\le i\le n).
 \end{aligned}                                                     \tag{6}
$$
The endpoint inequality also holds for $b=q$, since $y_g\le4R S_q$ and $q=O(\log X)$ by (5). At $c_*$, (3) with the first dyadic integer at least $i$ gives the stronger lower bound $\max\{1,(n/(2i))^{128}/K\}$ in the second line. All positive-time marks through $g$, including $c$, have modulus at most two under (6). Indeed if $|c|>2$ their moduli increase strictly from time one, and if $|c|\le2$ their moduli increase strictly after crossing two. Either would contradict $|x|<y_h$.

All implicit constants below are absolute. The constants used to choose $\delta$ will be uniform for sufficiently small $\delta$. We then take $d_*$ large enough to satisfy all lower bounds on $X$.

## 2. A multiplier bound and a sum over visits

Put $f=f_c$ and
$$
 A_i=(f^{i-1})'(c),\qquad D_i=2z_i A_i=(f^i)'(c)=A_{i+1}.
$$
We first prove that for some absolute $C_0$, every point fixed by $f^j$ for $1\le j<g$ has multiplier modulus at least $\exp(-C_0j/g)$. It suffices to check attracting cycles of least period $l<g$ and then take powers.

The immediate basin components of such a cycle are simply connected. On a Jordan curve in one of them the returns converge uniformly to the corresponding cycle point. By the maximum principle this holds throughout the enclosed region. The maps to successive components are proper and onto. Indeed a limit point over a compact subset of the next component belongs to the basin, hence to the same component as the approximating sequence. Polynomial properness then gives properness of the restriction, whose image is both open and closed in its target. An unbranched map between these disks is an isomorphism. There must be one component containing the critical point, since a disk automorphism fixing an interior point cannot attract. Only the map from that component has degree two.

Choose a Riemann map $\phi_0$ from the unit disk onto that component, taking the origin to its cycle point. Let $\zeta=\phi_0^{-1}(0)$ and $r_0=|\zeta|$. The return in this coordinate is a proper degree two disk map fixing zero, hence
$$
 P(w)=e^{i\theta}w\frac{w-d}{1-\bar d w},\qquad
 |\lambda|=|P'(0)|=|d|=\frac{2r_0}{1+r_0^2},\qquad
 |P(\zeta)|=r_0^2 .
$$
The form follows by dividing out the two Blaschke factors and using the maximum principle on the quotient and its reciprocal. The identities follow from $P'(\zeta)=0$. Here $r_0>0$, since $z_l\ne0$. For $0<j<l$ choose the maps $\phi_j$ onto the subsequent components by $f^{l-j}\phi_j=\phi_0$. In phase $j=v\bmod l$ the mark $z_v$, $v>0$, equals $\phi_j(P^{\lceil v/l\rceil}\zeta)$.

By Schwarz, the successive moduli $|P^k\zeta|$ decrease. We also have
$$
                         |P^k\zeta|\le |\lambda|^k .               \tag{7}
$$
Indeed all critical values of $P^k$ lie among $P^a\zeta$, $1\le a\le k$. If the left side is positive, the inverse fixing zero on the disk of that radius exists by properness and has derivative of modulus $|\lambda|^{-k}$. Apply Schwarz.

Take the first $b$ with $J_b>l$. There is an $i\le\ell_b$ of the same phase, $i>0$, with $\lceil i/l\rceil\ge g/(4l)$. For $l>n$ use $i=J_b-l$, which is at most $\ell_b$ by the lag bound if $b>0$ and by $J_0\le2n$ if $b=0$. For $l\le n$ we have $b=0$. Take the last index of this phase through $n$, so $i>n-l$, and distinguish $l\ge n/2$ from $l<n/2$. In all cases (6) gives $y_{J_b}/y_i\le4\delta$.

If $r_0\le1/4$, both positive-time coordinates have modulus at most $r_0^2$. In a nonzero phase $\phi_j$ omits zero, so Koebe quarter and growth make the two image moduli comparable. In phase zero compare the distances to $\zeta$ before applying $\phi_0$. They are between $r_0-r_0^2$ and $r_0+r_0^2$, and Koebe distortion on a compact subdisk again gives comparability. This contradicts the small ratio. If $r_0>1/4$ and $|\lambda|^{\lceil i/l\rceil}<1/100$, both coordinates are within $1/100$ of zero by (7). Every $\phi_j$ now omits zero on the disk of radius $1/4$, with the same contradiction. Thus $|\lambda|^{\lceil i/l\rceil}\ge1/100$, proving the multiplier bound.

With $\theta_0=e^{-C_0/g}$ the bound is exactly [the multiplier condition](MandelbrotArea/LocalCubicRatePick.lean) through $g-1$. Use [OrbitPower.rate_return](MandelbrotArea/OrbitPowerReturn.lean) with time $i$, so that the Lean index of the terminal critical mark is $i-1$. The [adjusted derivative](MandelbrotArea/LocalCubicRateSpeed.lean) is $|D_i|/\theta_0^i$ and the [exponent](MandelbrotArea/OrbitPowerExponent.lean) is less than three. As $\theta_0^{-i}$ is bounded, we obtain
$$
 |D_i|^{-1}\lesssim(i/m)^3
 \quad\text{if }1\le m\le i<g,\quad y_j\ge16y_i\ (1\le j<m).       \tag{8}
$$

We will repeatedly use the following inverse estimate. If $i<k$ and $D(z_k,d)$ misses $z_1,\ldots,z_{k-i}$, the inverse of $f^{k-i}$ through $z_i$ exists on the disk by omission of the critical values. It omits zero, whose image would be $z_{k-i}$. Hence quarter gives
$$
                         d |A_i/A_k|\le 4y_i .                     \tag{9}
$$

Put $r=\min_{1\le i<g} y_i$. We claim
$$
 \sum_{1\le i<g}\frac{(r/y_i)^2}{|D_i|}\lesssim X^4,\qquad
                  |D_i|^{-1}\lesssim X^3\quad(y_i=r,\ i<g).       \tag{10}
$$
For a nonempty shell $Lr\le y_i<2Lr$ with $L\ge1$ dyadic, let $m$ be the first visit below $128Lr$. If $m\le n$, use (6) and $r\le S_0$ to get $g/m\lesssim X L^{1/64}$. For $m>n$ this is immediate. Equation (8) gives $|D_i|^{-1}\lesssim (g/m)^3$ throughout the shell. In an interval of $m$ consecutive integers, two shell visits $i<j$ have $j-i<m$. The disk of radius $64Lr$ at $z_j$ misses the required critical values in (9), so $|A_j/A_i|\ge8$ and $|D_j/D_i|\ge4$. The reciprocal sum in the interval is bounded by a geometric series starting at $O((g/m)^3)$. There are $O(g/m)$ intervals. Multiply by $L^{-2}$ and sum the shells to obtain (10).

## 3. A common inverse disk and an overlap bound

Set $W_i=\sigma |A_i/A_g|$ for $1\le i\le g$. We will prove
$$
 W_i\lesssim y_i\quad(i<g),\qquad
 W_{J_b}/S_b\le 2\cdot 2^{-(q-b)},\qquad W_1\lesssim X^3 r^2.      \tag{11}
$$
We also need simultaneous univalent inverses through all the marks on a fixed fraction of the final scale $\sigma$.

### The first block

Write $S=S_0$. For any $n<j\le J_0$ with $y_j\le S/128$ we have
$$
                  \max_{1\le i<j}|A_i|/y_i\lesssim |A_j|/S.        \tag{12}
$$
Here is the record argument from [the estimate at centers](BasinScale.md). Put $r'=\min_{1\le i<j}y_i$. If $r'>S/32$, apply (9) with target $z_j$ and radius $S/64$. Otherwise take the strict decreases of the running minimum truncated above by $2r'$, ending at $r'$. Their times $t_1<\cdots<t_k$ exceed $n$ and the decreases $d_a$ sum to $r'$. At each $t_a$ the open disk of radius $d_a$ misses all earlier marks. Between successive listed times $t,v$, including $j$ as the last destination, the lag is at most $n$, so (9) with radius $S/2$ gives
$$
               |A_v/A_t|\ge S/(8y_t)\ge S/(16r')\ge2.
$$
Some $a$ satisfies $2^{k-a}d_a\ge r'/2$, by summation. For $i<t_a$, use (9) at $t_a$ and retain $k-a$ doublings and the final gain $S/(16r')$. This gives $|A_i|/y_i\le4|A_{t_a}|/d_a\lesssim |A_j|/S$. For $t_a\le i<j$ use radius $S/2$ at $j$ directly.

Now write $k=J_0$. Start on $D(z_k,d S)$ with $d>0$ a small absolute constant, and descend from the identity by taking successive square roots. Choose $d,\delta$ so that $d+4\delta<1/128$. Suppose we have the inverse $H_{i+1}$ of $f^{k-i-1}$ through $z_{i+1}$ on the current disk of radius $\rho\le d S$. The only obstruction to the next square root would be $H_{i+1}=c$, necessarily over $z_j$ with $j=k-i$. We only need to allow a loss of radius when $y_j\le S/128$. Then $j>n$, $i<j$ and (12) applies. Koebe growth on the disk of radius $(1-\alpha)\rho$ gives
$$
 \frac{|H_{i+1}(w)-z_{i+1}|}{|z_{i+1}-c|}
 \le \frac{2\rho |A_i|}{\alpha^2 |A_k| y_i}
 \lesssim \frac{d}{\alpha^2}|A_j/A_k|.
$$
Take $\alpha=C\sqrt{d|A_j/A_k|}$ with $C$ large. The right side is less than one. The indicated visits $j<k$ and the endpoint $k$ are all small, with consecutive lags at most $n$. Therefore (9) with radius $S/2$ gives at least a doubling of $|A_j|$ between them. The sum of the losses $\alpha$ is $O(\sqrt d)$, less than $1/2$ for small $d$. This constructs every inverse through the first block on $D(z_k,d S/2)$. Each square root is chosen at the indicated mark and is univalent since it is a right inverse.

### Composition and overlap

For $1\le b\le q$, every inverse through a time $J_{b-1}\le i<J_b$ is available on $D(z_{J_b},S_b/2)$ since its lag is at most $\ell_b$. By (9) and (6),
$$
 \frac{|A_i|}{y_i}\le 8\frac{|A_{J_b}|}{S_b},\qquad
 \frac{|A_{J_{b-1}}|}{S_{b-1}}\le 32\delta\frac{|A_{J_b}|}{S_b}.
$$
Together with (12) and $\sigma\le2 S_q$ these prove the first two bounds of (11). At a time $i$ of the minimum $r$ we have
$W_1=W_i/|A_i|=2W_i r/|D_i|\lesssim X^3r^2$ by (10).

For any sufficiently small $a>0$, the inverse to $J_{b-1}$ sends the disk of radius $aS_b$ at $z_{J_b}$ into the disk of radius $64\delta a S_{b-1}$ at $z_{J_{b-1}}$, by growth. Compose the inverses backwards, choosing $a\le d/2$ and $64\delta<1$. As $\sigma\le2S_q$, a common disk $|w|<a/2$ suffices for the univalent maps $\psi_i$ defined by
$$
 \psi_g(w)=x+\sigma w,\qquad \psi_i(0)=z_i,\qquad
 f\circ\psi_i=\psi_{i+1}\ (i<g),\qquad \psi_i'(0)=\sigma A_i/A_g .
$$
After shrinking the fixed disk, Koebe gives
$$
 |\psi_i(w)-z_i|\le2W_i|w|,\qquad |\psi_i'(w)|\asymp W_i .         \tag{13}
$$

Put $\tau=X^{-8}$. From $D(0,\tau)$ we can delete a common set of area at most $C\tau^2(\delta^2+\tau^2)$ such that on the remaining set the images by $\psi_1,\ldots,\psi_g$ have multiplicity at most $q+1$.

To see this, divide the indices into the first block $[1,J_0]$ and the blocks $(J_{b-1},J_b]$. In one block ending at $J=J_b$, suppose $\psi_i(w)=\psi_j(w')$ for $i<j$ in that block. Applying $f^{J-j}$ gives $\psi_v(w)=\psi_J(w')$ for $v=J-(j-i)<J$ in the same block. Equations (6), (11) and (13), absorbing $2\tau W_v\lesssim\tau y_v$, give
$$
 y_v\le C S_b d_b,\qquad
 d_b=\frac{\delta}{(1+b)^2}+\tau W_J/S_b .
$$
List all such small $v<J$ in the block. In the first block these times exceed $n$. In every block, successive lags including the last step to $J$ are at most $\ell_b$. By (9) each step increases the derivative modulus by a factor at least $1/(8C d_b)\ge2$. In particular $\sum_v(W_v/W_J)^2\lesssim d_b^2$.

For each listed $v$ delete every $w'$ with $\psi_J(w')\in\psi_v(D(0,\tau))$. By (13) this costs at most $C\tau^2(W_v/W_J)^2$, regardless of how many pairs $i,j$ give the same $v$. Sum over the blocks using $\sum_b d_b^2\lesssim\delta^2+\tau^2$ from (11). After this deletion the images within each block are disjoint, proving the assertion.

## 4. Opposite branches and the dual estimate

For $a\in\mathbb C$ write $q_a(z)=1/(z-a)$. A cancellation used twice below is
$$
 \left\|q_{c+a}-q_c-\frac{a}{b}(q_{c+b}-q_c)\right\|_{L^1(\mathbb C)}
 \lesssim |a|\left(1+\left|\log\frac{|a|}{|b|}\right|\right)
                        \qquad (ab\ne0).                          \tag{14}
$$
In the variable $w=z-c$, the absolute value divided by $|a|$ is
$|a-b|/(|w|\,|w-a|\,|w-b|)$. Outside twice $M=\max(|a|,|b|)$ it is $O(M/|w|^3)$. Inside, bound it by the sum of $1/(|w|\,|w-d|)$ for $d=a,b$. The integral for $|w|\le2|d|$ is bounded by scaling, and the remaining annulus costs $O(\log(M/|d|))$.

Let $\|\cdot\|$ denote area $L^1$ norm on $D=D(0,4)$. With standard basis vectors $e_i$ indexed from 1 to $g$, set
$$
 \begin{aligned}
 \mathcal Q(v)&=\sum_{i=1}^g v_i q_{z_i},\\
 \mathcal L e_i&=(e_{i+1}-e_1)/(2z_i)\quad(i<g),\qquad
 \mathcal L e_g=x(e_{h+1}-e_1)/(2z_h^2),\\
 p'&=(I-\mathcal L)v,\qquad
 \mathcal P(p')=\|\mathcal Q(p')\|+\sum_i W_i |p'_i|.
 \end{aligned}
$$
The last column is chosen for the ratio $U$. We keep the indices separate even if two marks coincide. The key estimate is
$$
                 \sigma |v_g|\lesssim(q+1)X^8 \mathcal P(p').     \tag{15}
$$

Suppose $\sigma v_g=1$ and $\mathcal P(p')\le c_1\tau/(q+1)$, for a sufficiently small absolute $c_1>0$. Write $\beta=x/\sigma$ and $Q=\mathcal Q(v)$. Summing the rows from $g$ down through row 2 gives
$$
 \frac{\sigma A_i v_i}{A_g}
  =1-\sum_{j>i}\frac{\sigma A_j p'_j}{A_g}
        -\mathbf{1}_{i\le h}\frac{A_h}{A_g}\frac{x}{z_h}
  =1+O(\mathcal P(p')+|\beta|).                                   \tag{16}
$$
Here $|A_h/A_g|=W_h/\sigma\lesssim 1$ by (11).

Push a quadratic differential forward by the almost-everywhere formula
$$
 TQ(y)=\sum_{f(w)=y}\frac{Q(w)}{f'(w)^2}.
$$
Since $f^{-1}D\subset D$, change of variables gives contraction of the norm. Direct addition of the two terms gives
$Tq_a=(q_{c+a^2}-q_c)/(2a)$ for $a\ne0$, and $Tq_0=0$. Thus only the last column contributes to $TQ-\mathcal Q(\mathcal L v)$. Use (14) with $a=x^2$, $b=z_h^2$ and multiply by $|v_g/(2x)|$ to obtain
$$
 e:=\|Q-TQ\|\le\mathcal P(p')+
             C|\beta|(1+\log(1/|\beta|)).                          \tag{17}
$$
At $x=0$ the correction is zero. The pointwise loss in the triangle inequality,
$$
 \Lambda(y)=\sum_{f(w)=y}\frac{|Q(w)|}{|f'(w)|^2}-|TQ(y)|,
$$
is nonnegative with $\int_D\Lambda\,dA\le\|Q\|-\|TQ\|\le e$.

### The first pole

On $\tau/4<|z|<\tau/2$ let $w=z-\beta$ and put
$$
                 \Phi_i(z)=Q(\psi_i(w))\psi_i'(w)^2 .
$$
We claim that
$$
                        |z \Phi_1(z)-1|\le 1/10 .                    \tag{18}
$$
Indeed $\psi_1(w)=c+(\sigma/A_g)(w+O(w^2))$ and $\psi_1'(w)=(\sigma/A_g)(1+O(|w|))$ by Koebe on the fixed disk. By (16) the pole at $c$ contributes $1+O(\mathcal P(p')+\tau+|\beta|/\tau)$ to $z\Phi_1$. Every other pole $z_{i+1}$ has distance $y_i^2\ge r^2$ to $c$. Since $W_1\tau\lesssim X^3\tau r^2\ll r^2$, their total contribution in absolute value is at most
$$
 C\tau W_1^2\sum_{i<g}\frac{|v_{i+1}|}{y_i^2}
 \lesssim \tau\frac{W_1}{r^2}
           \sum_{i<g}\frac{(r/y_i)^2}{|D_i|}
 \lesssim \tau X^7=X^{-1}.
$$
We used (16), (10) and (11). This proves (18) for large $X$.

### Following both branches

For complex numbers write $\mathcal D(a,b)=|a|+|b|-|a+b|$. We estimate the integral of $\mathcal D(\Phi_1(z),\Phi_1(-z))$ by following the two terms through successive pushes. For $i<g$ put
$$
 B_i(z)=Q(-\psi_i(w))\psi_i'(w)^2,\qquad
 \mathcal E_i(z)=(Q-TQ)(\psi_{i+1}(w))\psi_{i+1}'(w)^2 .
$$
Then, almost everywhere,
$$
 \begin{aligned}
 \Phi_{i+1}&=\Phi_i+B_i+\mathcal E_i,\\
 \mathcal D(\Phi_i,B_i)&=\Lambda(\psi_{i+1}(w))|\psi_{i+1}'(w)|^2.
 \end{aligned}
$$
Pointwise we have
$$
 \begin{aligned}
 \mathcal D(\Phi_1(z),\Phi_1(-z))
 &\le\mathcal D(\Phi_g(z),\Phi_g(-z))\\
 &\quad+\sum_{\pm}\sum_{i<g}
    \big(\mathcal D(\Phi_i(\pm z),B_i(\pm z))+2|\mathcal E_i(\pm z)|\big).
 \end{aligned}                                                     \tag{19}
$$
Indeed $|\Phi_i|+|B_i|\le |\Phi_{i+1}|+\mathcal D(\Phi_i,B_i)+|\mathcal E_i|$. Sum for both signs and use the recurrence to bound $|\Phi_g(z)+\Phi_g(-z)|$ by $|\Phi_1(z)+\Phi_1(-z)|$ plus the sum of the $|B_i|$ and $|\mathcal E_i|$.

Restrict to a half annulus of angular width $\pi$ and retain only points where both $z-\beta$ and $-z-\beta$ survive the deletion of Section 3. Those two arguments are in $D(0,\tau)$ by $|\beta|\le2X^{-16}$. The remaining area is at least $c_2\tau^2$ for small $\delta$ and large $X$. All $\psi_i$ images here lie in $D$ by (11) and (13). For each fixed sign, the terms summed over $i<g$ have integral at most
$$
     (q+1)\int_D\big(\Lambda+2|Q-TQ|\big)\,dA\le3(q+1)e
$$
by the overlap bound and change of variables. Finally $\psi_g(z-\beta)=\sigma z$, so $\Phi_g(z)$ and $\Phi_g(-z)$ are precisely the two contributions over $c+\sigma^2 z^2$ pulled back to $z$. The first term on the right of (19) is $\Lambda(c+\sigma^2z^2)|2\sigma^2z|^2$. Its integral is at most $e$ by injectivity on the half annulus.

By (18) the left side of (19) is at least $1.6/|z|$, so $\tau\lesssim(q+1)e$. Equation (17) contradicts this for small $c_1$ and large $X$, since $(q+1)X^{-16}(1+\log X)=o(\tau)$ by (5). This proves (15) by homogeneity. The use of overlap in (19) is essential here. A bound by $g e$ would depend on the length of the orbit.

## 5. Motion of ratios and continuation

If $p'=0$, (15) gives $v_g=0$ and the rows from $g$ down to 2 give $v=0$. Thus we can solve
$$
                 (I-\mathcal L)^T V=z_h e_g .
$$
The equations are $V_{i+1}=2z_i V_i+V_1$ for $i<g$ and $V_g-U V_h=z_h$. In particular $V_1\ne0$, and $V_i=V_1 z_i'(c)$ with parameter derivatives. Hence $V_1 U'(c)=1$ and $V_i=dz_i/du$ on the local inverse of $U$. By complex bilinear pairing, (15) gives
$$
           \left|\sum_i p'_i V_i\right|\lesssim(q+1)X^8\mathcal P(p')
$$
for every vector $p'$. Taking $p'=e_1$ bounds $|dc/du|$ by $C(q+1)X^8$ since $W_1\lesssim y_1\le2$. For $1\le i,j<g$ take
$$
           p'=e_{i+1}-e_1-(z_i/z_j)^2(e_{j+1}-e_1).
$$
The pairing is $2z_i^2\,d\log(z_i/z_j)/du$. Its pole norm is bounded by $C y_i^2(1+|\log(y_i/y_j)|)$ by (14). The weights cost $O(X^3y_i^2)$ by $W_{i+1}=2y_i W_i\lesssim y_i^2$ and (11). Thus
$$
 \left|\frac{d}{du}\log(z_i/z_j)\right|
          \lesssim (q+1)X^{11}\big(1+|\log(y_i/y_j)|\big).          \tag{20}
$$

For clarity, set $L=\log(y_i/y_j)$ and $\chi(L)=\operatorname{sgn}(L)\log(1+|L|)$. Along any lifted segment of length at most $2R$, the variation of $\chi(L)$ is at most $C(q+1)X^{-5}$. Inverting this increasing function shows that any starting lower or upper threshold $L_0$ on $L$ persists with an error of at most
$$
                     C(q+1)X^{-5}(1+|L_0|)                       \tag{21}
$$
in the unfavorable direction, even if the starting value is far beyond the threshold.

Lift segments from $U(c_*)$ to any point of $|u|<R$. We check that (6) persists with room to spare.

* Compare $y_h$ with every $y_i$ through $\ell_q$, starting with $y_h/y_i\le1$. This keeps $\sigma<2S_q$.
* Compare every $y_{J_b}$, $b<q$, with each $y_i$ through $\ell_b$, using (4). The logarithmic thresholds have modulus $O(1+|\log\delta|+\log(q+1))$. Thus (21) permits the constant $4$ in (6) with strict margin.
* Fix an index $j$ attaining $S_0$ at $c_*$. For $i\le n$, start with $L_0=\max(0,128\log(n/(2i))-\log K)$. By (21) we keep $L\ge L_0/2-\log 2$. Using $K\le(2X)^{64}$ and the running bound $S_0\le y_j$ gives the second line of (6) with strict margin.

There is no loss of an earlier nonzero mark at an endpoint. Indeed $r/4^g\le \sigma/|A_g|=W_1\lesssim X^3r^2$ bounds $r$ away from zero for the fixed chart. The bound for $dc/du$ gives a limit at every endpoint of a maximal lift, where the local inverse still exists. Thus the whole segment lifts. These lifts vary holomorphically with the endpoint, since a finite chain of compatible inverse germs covering any lifted segment works for all sufficiently close endpoints. This proves the claim in Section 1. The inverse is injective as a right inverse, and at zero the earlier marks remain nonzero. On its entire disk (20) and (21) are available between arbitrary points along straight segments.

## 6. Multiplicity for one band

Group the original parameters $c_*$ by $(p,q,X)$. Each gives an inverse over $|u|<R$ with an exact period $g$ center over zero. Take one representative for each resulting center. There are only finitely many in the group, since $n<g\le2n$ and the centers are zeros of the corresponding polynomials. Call the image over $|u|<R/16$ the full image $\Omega$ of its representative, with normalized coordinate $v=16u/R$. It is a unit disk in that coordinate.

First consider two charts with the same $g$. If their full images meet, their denominator marks $z_h,z_{h'}$ have ratio in modulus between $1/2$ and $2$ at the contact by (6). By (21) the ratio stays between $1/4$ and $4$ throughout the first chart. On $|u|<R/8$ of that chart the transition $u\mapsto u z_h/z_{h'}$ stays inside the second coordinate disk of radius $R$. Composing with the second inverse agrees with the first inverse near the contact by local inversion, and everywhere on $|u|<R/8$ by identity. Evaluating at zero gives the same center. Conversely, for two charts with the same center this argument applies at the center itself. Taking the original chart first and the representative second, we see that every $c_*$ in the group belongs to a representative image with
$$
                         |u|\le4X^{-64}<X^{-60}.                   \tag{22}
$$

We next show that the full images in the group have multiplicity at most $C2^q$. Suppose full images of periods $j<k$ meet, with $k-j\le\ell_q/2$. Necessarily $q<p$. Transfer the list for $j$ to the original parameter of the representative for $k$, first moving to the meeting point and then along the second chart. All marks occurring in (4) have times strictly below $j$. For each $b<q$ apply (21) twice to the ratios with $y_i$ for every $i\le\ell_b$. The increase in the logarithmic upper threshold is at most
$$
             C(q+1)X^{-5}(1+|\log\delta|+\log(q+1)).
$$
For large $X$ this is less than $\log(\lambda_{q+1}/\lambda_q)$, since $\lambda_{q+1}-\lambda_q=1/((q+1)(q+2))$ and $q=O(\log X)$. At the meeting point the additional mark satisfies $y_j/S_q\le R/8$ by the first chart. Starting from the weaker upper threshold $\delta/(2(1+q)^2)$ there, (21) on the second chart gives $y_j/S_q\le\delta\lambda_{q+1}/(1+q)^2$ at its original parameter. Appending the time $k$ to the first list now satisfies (4) at length $q+1$, since $k-j\le\ell_{q+1}$. This contradicts maximality for the second parameter. Thus distinct periods at a common point are separated by more than $\ell_q/2$. They belong to an interval of length $n$, proving the multiplicity bound.

## 7. Multiplying the area fractions

Fix an increasing list $p_1<\cdots<p_k$ of band indices and groups $(q_i,X_i)$ at those bands. At each band take the union of its representative images restricted to $|u_i|<X_i^{-60}$. Inside $|c|\le2$ the area of the intersection of these $k$ unions is at most
$$
                     4\pi C^k\prod_{i=1}^k 2^{q_i}X_i^{-64}.       \tag{23}
$$
Only the order of the bands is needed. We prove this by removing the last band repeatedly, keeping track of slight enlargements of the earlier restrictions.

Suppose first that one full image $\Omega_i$ has been chosen from each of the first $b$ bands and there is a common point with all $|u_i|\le X_i^{-48}$. Subscripts on $U_i,g_i,h_i$ now refer to these choices. For $i<j\le b$ we have $g_i<g_j$, so $U_i=z_{g_i}/z_{h_i}$ is defined and nonzero throughout $\Omega_j$. By (21) for chart $j$ at threshold $-48\log X_i$, throughout $\Omega_j$ we have
$$
             |U_i|\le X_i^{-40},\qquad
             |16U_i/R_i|\le16 X_i^{-24}<1/4.
$$
The inverse defining $\Omega_i$, composed with $U_i$, is the identity near the common point and hence on $\Omega_j$. Thus $\Omega_j\subset \Omega_i$. Moreover each transition $v_j\mapsto v_{j-1}$ between successive normalized disks has hyperbolic Lipschitz constant at most $1/4$. Indeed its image lies in the disk of radius $1/4$, so apply Schwarz–Pick after multiplying it by four, then scale back.

For $i<b$, put $L_i=-\log|U_i|>0$ on $\Omega_{i+1}$. Equation (20) on that chart gives the Euclidean gradient bound
$$
    \left|\nabla_{v_{i+1}}\log(1+L_i)\right|
                     \le C(q_{i+1}+1)X_{i+1}^{-5}.
$$
It follows that the oscillation of $\log(1+L_i)$ on $\Omega_b$ is at most
$$
                       \epsilon\,4^{-(b-i-1)},                    \tag{24}
$$
where $\epsilon$ is as small as desired for large $d_*$. For $b=i+1$ use the Euclidean diameter two. For $b\ge i+2$, the first transition maps the disk inside radius $1/4$, of bounded hyperbolic diameter, and each further transition contracts that diameter by $1/4$. The constant in (24) absorbs the first step.

Start at $b=k$ with the restrictions $1+L_i>1+60\log X_i$, interpreting $L_i=+\infty$ at the center in its own chart. When removing band $b$, multiply the threshold for $1+L_i$, $i<b$, by $\exp(-\epsilon\,4^{-(b-i-1)})$. Each threshold stays above $1+48\log X_i$ since the total factor is at least $\exp(-4\epsilon/3)$ and $X_i$ is large. This justifies using (24) at every step. In particular, if the restricted image of a last representative meets the current earlier restrictions, its **full** image lies in the relaxed earlier restrictions. To see this, take one choice of earlier representatives at a common point and apply (24) for that choice.

By Koebe growth and quarter, the restricted image of the last representative has area at most
$$
       C(16 X_b^{-48}/R_b)^2 |\Omega_b|\le C' X_b^{-64}|\Omega_b|.
$$
Sum over participating last representatives. Their full images lie inside the relaxed earlier intersection and have multiplicity at most $C2^{q_b}$ by Section 6. This proves the desired factor at each removal. All full images lie in $|c|\le2$, so the induction gives (23).

### Summation

For $|c|\ge1/8$ we have $F_0\le\log8$. For each $P\ge1$, list every band $0\le p<P$ with $\Delta_p\ge d_*$. Since $M_{p+1}-M_p=\max(0,\Delta_p)$, equation (5) gives
$$
 F_P\le128P\log2+M_P\le C_3 P+64\sum_{i=1}^k\log X_i .
$$
The parameters with any such list and groups are covered by (22) and (23). For $H\ge0$, summing over all lists and groups with $64\sum_i\log X_i\ge H$ gives an area bound
$$
                              C_4^P e^{-H/2}.                     \tag{25}
$$
Indeed, $e^{-H/2}\prod_i X_i^{32}\ge1$ for each such list. Multiply (23) by this factor. At each of the $P$ bands allow the empty choice or sum over dyadic $X\ge1$ and $q\ge0$ with $2^q\le(2X)^{1/2}$. The one-band sum is finite since $\sum_X X^{-32}(2X)^{1/2}<\infty$. This counts all bands with large positive increases, with no separation required between them.

If $2^{P-1}<i\le2^P$ and $\log^+(1/y_i)>B\log(2i)+u$, then $F_P>BP\log2+u$. Use (25) with $H=(B\log2-C_3)P+u$ and sum over $P\ge1$, choosing $B$ sufficiently large. The case $i=1$ is immediate for $|c|\ge1/8$. On $|c|<1/8$ the disk of radius $2|c|$ is invariant, giving $y_i\ge |c|-4|c|^2\ge|c|/2$ for every $i\ge1$. Its contribution is $O(e^{-2u})$. This proves the bound for $Y$, and hence (1). Integration of the tail proves the exponential moments asserted above.

## 8. Passing to centers

Let $H$ be a hyperbolic component, $a$ its center and $J$ its period. Use the [inverse multiplier](MandelbrotArea/CenterSeries.lean) $c=\varphi(\lambda)$ on the unit disk with $\varphi(0)=a$. Write $\rho=|\varphi'(0)|$. The [uniform component estimate](MultiplierSheets.md), in particular [center_control](MandelbrotArea/StationaryRegularity.lean) and the [derivative identity](MandelbrotArea/PerturbRadius.lean), gives $m(a)\lesssim\rho^2$.

For $1\le i<J$ put $G_i(\lambda)=z_i(\varphi(\lambda))$ and put
$$
                G_J(\lambda)=z_J(\varphi(\lambda))/\lambda
$$
with the removable value at zero. These functions have no zeros in the disk. Indeed any positive critical return to zero gives a superattracting cycle, possible here only at the center and at a multiple of $J$. At $a$ the periodic point moving from zero has parameter derivative $z_J'(a)$, by the fixed point equation and the zero spatial derivative of the return. Differentiating its multiplier in the parameter gives $2 A_J(a)z_J'(a)$. Thus
$$
                      |G_J(0)|=1/(2A(a)).
$$

Set
$$
 Y_a=\max\left(0,\ \max_{1\le i\le J}
            \left\{\log\frac1{|G_i(0)|}-B\log(2i)\right\}\right).
$$
In particular $\log^+ A(a)\le B\log(2J)+Y_a$. For $0<b<1/2$, the function
$$
       \max\left(1,\ \max_{1\le i\le J}
                   (2i)^{-bB}|G_i(\lambda)|^{-b}\right)
$$
is subharmonic, equals $e^{bY_a}$ at zero and is bounded by $e^{bY(\varphi(\lambda))}$ almost everywhere. Here dividing the last mark by $\lambda$ only increases its modulus. Apply submean on the half disk and use $|\varphi'|\gtrsim\rho$ there by distortion. This gives
$$
                     m(a)e^{bY_a}\lesssim\int_H e^{bY(c)}\,dA(c).
$$
The components are disjoint in $|c|\le2$. Summing proves (2), including period one.

## 9. The sharp range for exponential moments

For each fixed $0<b<2$ there is a finite $B_b$ with
$$
   \int_{|c|\le2}\sup_{i\ge1}(2i)^{-b B_b}|z_i(c)|^{-b}\,dA(c)
         + \sum_a m(a)(2J)^{-bB_b} A(a)^b <\infty.               \tag{26}
$$
The first integral diverges for $b\ge2$ regardless of $B_b$, already at $i=1$. Here are the changes to the proof that give the full open range. They do not improve the conclusion to a uniform bound with the time weight removed.

Fix $b<b'<2$ and an integer $D\ge64$ large enough that
$$
                        2(D-32)-b'D>1.
$$
Use slope $2D\log 2$ in $E_p$ in place of $128\log 2$. Use $X^D\le\sigma/y_g<(2X)^D$. Thus in (3) the powers become $2D$, and (5) becomes
$$
 X\ge\tfrac12 e^{d_*/D},\qquad K\le(2X)^D,\qquad
       2^q\le(2X)^{1/2},\qquad \Delta_p\le D\log(2X).
$$
In the last line of (6) use the powers $D,-D$ in place of $64,-64$. This costs nothing in (10), since $L^{1/D}\le L^{1/64}$ for the shell variable. All geometric radii, including $\tau=X^{-8}$ and $R=X^{-16}$, are unchanged. The argument for (21) with the initial threshold $\max(0,2D\log(n/(2i))-\log K)$ still preserves half the threshold up to $\log 2$, as required. In particular the inverse and multiplicity arguments have exactly the same estimates. Here and below $d_*$ may depend on $D$.

For (22) use $4X^{-D}<X^{-(D-4)}$. In the nesting argument replace the exponents $60,48,40$ respectively by $D-4,D-16,D-24$. Indeed the error at threshold $-(D-16)\log X_i$ in (21) can be made less than $8\log X_i$ by taking $d_*$ large. The normalized image is then in the disk of radius $16 X_i^{-(D-40)}\le1/4$. In (24) take $\epsilon$ so small that
$$
                  e^{-4\epsilon/3}(D-4)>D-16 .
$$
This permits exactly the same relaxation. The area factor from the last disk is now $C X_b^{-2(D-32)}$, where the subscript here is the band position as in Section 7.

In the summation $F_P\le C_D P+D\sum_i\log X_i$. To estimate the event where the last term is at least $H$, multiply the new intersection bound by $e^{-b'H}\prod_i X_i^{b'D}$. The one-band sum converges by the choice of $D$ and the unchanged multiplicity estimate. This proves (25) with $e^{-b'H}$ and a new base. The small disk at zero already has a bound $O(e^{-2u})$. Taking $B_b$ sufficiently large and using the same sum over $P$ and the same submean argument as in Section 8 proves (26).

In particular let $\mathcal Z_J$ be the centers of exact period $J$. The derivative identity $|\varphi'(0)|=(2A(a)|z_J'(a)|)^{-1}$ and quarter give the following weighted sum over simple roots, with primes now denoting parameter derivatives,
$$
       \sum_{J\ge1}(2J)^{-C_\eta}
        \sum_{a\in\mathcal Z_J}
               \frac{1}{A(a)^\eta |z_J'(a)|^2}<\infty
                      \qquad(0<\eta<2) .                          \tag{27}
$$
Take $b=2-\eta$, $C_\eta=bB_b$. No assertion about the endpoint $\eta=0$ in (27) follows from the divergence of the area integral at $b=2$.
