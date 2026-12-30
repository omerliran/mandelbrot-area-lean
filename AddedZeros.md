# Adding zeros at the origin before differentiation

Informal proof for review, December 30, 2026. Put $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $dm=dA/\pi$, $a=m(M)$. Let $J$ be the sum of squared absolute values of the complex roots of a polynomial, counted with multiplicities. For positive integers $k$ write
$$
       Q_{n,k}(c)=cP_n'(c)+k P_n(c).
$$
These are integer polynomials of degree $d$. Their zeros are the critical points of $c^kP_n$ with $k-1$ zeros at the origin removed.

**Claim.** For any sequence of positive integers with
$$
                  n\sqrt d=o(k),\qquad k=o(d),
$$
we have
$$
    \log\left|\frac{Q_{n,2k}}{Q_{n,k}}\right|
         \longrightarrow (\log 2)\mathbf1_M
                 \quad\text{in local } L^1(dm),                      \tag{1}
$$
and therefore
$$
    \boxed{\displaystyle
          a=\lim_{n\to\infty}
               \frac{J(Q_{n,2k})-J(Q_{n,k})}{2\log 2}.}             \tag{2}
$$
For example $k=2^{\lceil3n/4\rceil}$ works. The two polynomials use the same iterate and the same derivative. The perturbation in the unnormalized logarithmic derivative grows with $n$. Thus (2) makes no assertion at $k=0$.

## 1. A small-value estimate

Take $P=P_n$, $E=\{|P|\le4\}$. The sets $E$ lie in $|c|\le4$ by escape, contain $M$, and their indicators converge to $\mathbf1_M$ pointwise. For all large $n$,
$$
              m\{|P|<e^{-20n}\}\le d^{-10}.                         \tag{3}
$$
Here is a direct argument sharpening the multiplier bound used for [orbit samples](OrbitSamples.md#a-bound-at-the-centers). Write $s=e^{-20n}$. If $|P|<s$ then the critical orbit through time $n+1$ is bounded by 2. Starting in $|z|\le 2s$, after one step the discrepancy from the critical orbit is at most $4s^2$. The next $n$ steps multiply it by at most $5$ each, by induction since $4s^2 5^n<s$. Consequently $f_c^{n+1}$ sends that disk strictly into itself with derivative bounded by $4s6^n<1$. It has a fixed point $\alpha$ there, with exact period $p\mid n+1$ under $f_c$. Every point of this cycle has modulus at most 2 since $|c|\le2$. Its first-return multiplier satisfies
$$
         |(f_c^p)'(\alpha)|\le 4s\,4^{p-1}\le 4^{n+1}s.
$$
In particular it suffices to use just **one** traversal of this cycle. In each attracting component the set with multiplier modulus at most $\delta<1$ has at most $\delta^2$ times the component area, by the area formula for the inverse multiplier chart. Summing with $\delta=4^{n+1}s$ proves (3).

For $k$ as in the claim put
$$
          r=\frac{1000n}{k},\qquad H_k=Q_{n,k}/k.
$$
For every $c\in E$ one has
$$
               \sup_{|w-c|\le r}|H_k(w)|\ge e^{-30n}.                \tag{4}
$$
Indeed take the disk of radius $r/8$ centered at $c+(r/2)c/|c|$, using direction 1 if $c=0$. Every $w$ there has $|w|\ge|c|+3r/8$. Integrating the polynomial derivative on the segment from $c$ to $w$ gives
$$
    P(w)=(c/w)^k P(c)+k w^{-k}\int_c^w t^{k-1}H_k(t)\,dt.
$$
On the segment $|t|\le|w|$. If (4) fails, the right side is bounded in modulus by
$$
         4 e^{-kr/20}+ 4 k e^{-30n}<e^{-20n}
$$
for large $n$, since $k\le d$ and $r<1$. But the disk has normalized area $r^2/64>d^{-10}$, contradicting (3).

## 2. Removing the denominator on the sublevel

We show
$$
           \int_E\left|\log|H_k/P|\right|dm=o(1).                   \tag{5}
$$
Let $B$ be the subset of $E$ where $|cP'/P|> k/2$, including the roots of $P$. Changing variables under the degree $d$ polynomial gives
$$
     \int_{e^{-20n}\le|P|\le4}|P'/P|^2dm
                          =2d(20n+\log 4),
      \qquad m(B)\le d^{-10}+O(d n/k^2).
$$
Off $B$, $|\log|H_k/P||\le 2|cP'/P|/k$. Thus off $B$ and above the small cutoff its integral is $O(\sqrt{dn}/k)$ by Cauchy–Schwarz. Below the cutoff and off $B$ the integrand is bounded, so (3) suffices there.

To treat $B$, for $u=\log|F|$ or $u=\log^+|F|$ with $F$ a degree $d$ polynomial write $\bar u_R$ for its circle mean at radius $R$ about the variable parameter. Jensen's formula gives
$$
       \bar u_R-u\ge0,\qquad
       \int_{\mathbb C}(\bar u_R-u)\,dm=\tfrac12 dR^2.               \tag{6}
$$
For an ordinary logarithm sum $\log^+(R/|c-b|)$ over the roots $b$. For the positive part first average the formula for $F-e^{i\theta}$ in $\theta$, using the angular logarithmic potential of the unit circle.

For $c\in E$ put $L(c)=\sup_{|w-c|\le3r}\log^+|P(w)/4|$. Poisson majorization on the disk of radius $6r$, followed by (6) and vanishing of $\log^+|P/4|$ on $E$, gives
$$
                  \int_E L(c)\,dm(c)\lesssim d r^2.
$$
For either $F=H_k$ or $F=P$, the upper bound $\log^+|F|\le C+L(c)$ holds throughout $|w-c|\le 2r$. For $H_k$ this uses Cauchy's derivative estimate with radius $r$ and $kr\ge1$. Both functions have supremum at least $e^{-30n}$ on $|w-c|\le r$, by (4) or (3). Apply Poisson majorization for $u=\log|F|$ on the $2r$ disk at a point attaining that lower bound on the smaller disk. Since the Poisson kernel is between $1/3$ and $3$, the circular average of $u^-=\max(-u,0)$ is at most $90n+9(C+L(c))$. Consequently on $E$
$$
        u^-(c)\le(\bar u_{2r}-u)(c)+90n+9(C+L(c)).
$$
Integrating over $B$ and applying (6) bounds the integral there of $|\log|F||$ by $O(d r^2+n m(B))=o(1)$. This finishes (5). In particular on $E$ the logarithm in (1) differs from $\log2$ by $o(1)$ in $L^1$.

## 3. The exterior coordinates

Let $\Psi$ be the exterior map of $M$, normalized by $\Psi(w)\sim w$ at infinity. On $|w|>1$ define $\Psi_n$ by
$$
              P(\Psi_n(w))=4w^d,\qquad
              \Psi_n(w)\sim 4^{1/d} w .
$$
The open sublevel $|P|<4$ contains $M$ and every component contains a root by properness. All roots belong to $M$ since the critical orbit is periodic there. Connectedness of $M$ implies that of the sublevel, and there are no bounded complementary regions by the maximum principle. The normalized exterior map is therefore well defined. For example take the Riemann map onto the exterior of the closed sublevel. Composing $P/4$ with it gives $w^d$, since the logarithm of the modulus divided by $d$ is the Green function.

The nested sets $E$ decrease to $M$, and $\Psi_n\to\Psi$ locally uniformly on $|w|>1$ by kernel convergence. Moreover
$$
        \Psi_n'-4^{1/d}\longrightarrow\Psi'-1
                        \quad\text{strongly in }L^2(|w|>1,dm).
$$
Indeed the squared norms on the left are $4^{2/d}-m(E)$ by the exterior area formula. These tend to $1-a$, the squared norm for the limit. Local convergence and bounded norms give weak convergence, hence strong convergence.

On every fixed annulus $1<|w|<R$ put
$$
         F_n(w)=\frac{w\Psi_n'(w)}{\Psi_n(w)}.
$$
It is analytic on the exterior with value 1 at infinity. The denominator is bounded away from zero since the disk $|c|\le1/4$ lies in $M$, and bounded above on the annulus uniformly in $n$, by polynomial escape at large $|c|$. For instance $|c|\ge4$ gives $|P_n(c)|\ge2(|c|/2)^{2^n}$ by induction. Thus $|F_n|^2$ is uniformly integrable on the annulus by the preceding strong convergence. Differentiating $P(\Psi_n(w))=4w^d$ gives
$$
          \frac{Q_{n,k}(\Psi_n(w))}{\Psi_n(w)P'(\Psi_n(w))}
                        =1+t F_n(w),\qquad t=k/d .
$$

## 4. A weighted Jensen estimate

For $t\to0^+$, with no condition on its rate, we prove
$$
     \int_{1<|w|<R}
        \left|\log\left|\frac{1+2tF_n(w)}{1+tF_n(w)}\right|\right|
                                |\Psi_n'(w)|^2dm(w)\to0 .            \tag{7}
$$
We treat the difference as a single expression for large $|t F_n|$. This avoids asking for a logarithmic moment of the derivative energy.

Define
$$
     B(u)=\log|1+u|-\Re(u-u^2/2).
$$
For an absolute constant $C$,
$$
          B^+(u)\le C|u|^2\min(1,|u|).
$$
This follows by the Taylor series on $|u|\le1/2$ and the elementary upper bound on its complement. Hence on the annulus
$$
        \int B^+(t F_n)\,dm=o(t^2)
$$
by uniform integrability of $|F_n|^2$ and pointwise convergence of $tF_n$ to zero. On each circle the mean of $B(t F_n)$ is at least $B(t)$ by subharmonicity in $1/w$ and the value at infinity. Since $B(t)=O(t^3)$ we also have
$$
        \int B^-(t F_n)\,dm=o(t^2).
$$
On $1/4\le|tF_n|\le 2$ the area of this subset of the annulus is $o(t^2)$ by the same uniform integrability. There $|\Psi_n'|^2\le C_R/t^2$ and the subtracted polynomial is bounded. Thus the integral of $|\log|1+tF_n||$ with that weight over this subset tends to zero. The same calculation for $2t$ holds on the very same subset, now using $1/2\le|2tF_n|\le4$.

On the rest of the annulus the absolute logarithm of the ratio in (7) is bounded by an absolute constant and converges to zero pointwise. Uniform integrability of $|\Psi_n'|^2$ gives (7). The part of the exterior in any fixed parameter disk pulls back into such a fixed annulus, by the bounded escape estimate or by direct induction bounding $|P_n|^{1/d}$ on that disk. Therefore (7) proves convergence to zero in local $L^1$ on the varying exterior. Combining with §2 and $m(E\setminus M)\to0$ proves (1).

## 5. The root formula

All the roots of both $Q$ polynomials lie in $|c|\le2$ by Gauss–Lucas applied after multiplying $P$ by the indicated power of $c$. Integration over $|c|<3$ gives exactly
$$
  \int_{|c|<3}\log\left|\frac{Q_{n,2k}}{Q_{n,k}}\right|dm
       =9\log\frac{d+2k}{d+k}
            +\tfrac12\big(J(Q_{n,2k})-J(Q_{n,k})\big).
$$
This follows by factoring and using the circle mean $\log\max(r,|b|)$ for the individual terms $\log|c-b|$. The leading contribution tends to zero, which proves (2).

## 6. Which root sums survive

For a polynomial $R$ write $T_R(h)=\sum_{R(b)=0}h(b)$ with multiplicity. Applying the distributional Laplacian to (1) gives, for any smooth function $h$ on the plane,
$$
     T_{Q_{n,2k}}(h)-T_{Q_{n,k}}(h)
               \longrightarrow \frac{\log 2}{2}\int_M\Delta h\,dm. \tag{8}
$$
One can multiply $h$ by a compactly supported cutoff equal to one on a neighborhood of the closed radius-two disk. Here we used $\Delta\log|c-b|=2\pi\delta_b$ for ordinary area. In particular for $h(c)=c^j\bar c^\ell$, $j,\ell\ge1$, the answer is
$$
           2j\ell\log2\int_M c^{j-1}\bar c^{\ell-1}\,dm .
$$
Every harmonic test has limit zero. This includes all ordinary power sums.

In fact the latter cancellation is elementary at fixed degree of the test. Write $M_j(R)=T_R(c^j)$ and
$$
             G_k(x)=1+\frac1{d+k}\sum_{j\ge1}M_j(P_n)x^j .
$$
The formal Laurent series for $Q_{n,k}/((d+k)P_n)$ at $c=1/x$ is $G_k$. Logarithmic differentiation gives exactly
$$
       M_j(P_n)-M_j(Q_{n,k})=[x^j]\frac{xG_k'(x)}{G_k(x)} .
$$
The $M_j(P_n)/d$ are eventually constant at fixed $j$, since $P_{n+1}/P_n^2=1+O(c^{1-2d})$ at infinity. The right side is then a fixed polynomial in $d/(d+k)$. Comparing $k$ and $2k$ costs only $O_j(k/d)$, while the mixed quadratic difference in (2) stays bounded away from zero.

The original recurrence also gives
$$
         Q_{n+1,2k}=2P_n Q_{n,k}+(2k+1)c .
$$
It even factors at $k=-1/2$. This value lies outside the growing positive range used above. The [exact checks](check_added_zeros.py) verify the finite derivative, recurrence and Newton identities through $d=256$, including the signed factorization. They use rational coefficients without approximating any of the roots.

## 7. A logarithmic slope with a common reference

There is a corresponding one-sided formula. With the same restrictions on $k$, put $\delta=k/(d+k)$. Then
$$
            \frac{J(P_n)-J(Q_{n,k})}{2\log(1/\delta)}
                         \longrightarrow a.                        \tag{9}
$$
To see this, take the logarithm of the modulus of the monic quotient $Q_{n,k}/((d+k)P_n)$. On $E$ this is $\log\delta+\log|H_k/P_n|$ and (5) applies. In the exterior coordinates the quotient becomes
$$
              \frac{1+t F_n}{(1+t)F_n},\qquad t=k/d .
$$
Divide the logarithm by $\log(1/\delta)$. On $|tF_n|<1/4$ the numerator contributes a bounded logarithm. The quantity $\log^+|F_n|$ there is at most $\log(1/t)$, and the quotient of this positive part by $\log(1/\delta)$ tends pointwise to zero. Its integral with weight $|\Psi_n'|^2$ thus tends to zero by uniform integrability. The negative part of $\log|F_n|$ times that weight is uniformly bounded pointwise since $|\Psi_n'|\le C_R |F_n|$. On $1/4\le |tF_n|\le2$ use §4 on the numerator and $|\log|F_n||\le\log(1/t)+O(1)$. The weighted mass there tends to zero. Finally on $|tF_n|>2$ the quotient has log modulus $\log\delta+O(1)$ and the weighted mass again tends to zero. Integrating on the radius-three disk and using §5 proves (9).

For example, the slope in (9) has a matrix interpretation. Let $D$ be diagonal with the $d$ roots of $P_n$ as entries and $e$ the unit column with entries $1/\sqrt d$. Define
$$
           A_\delta=D(I-ee^*+\delta ee^*) .
$$
The rank-one determinant formula gives
$$
 \det(c I-A_\delta)
      =P_n(c)\left(1+\frac{1-\delta}{d}
                    \left(cP_n'(c)/P_n(c)-d\right)\right)
      =\frac{Q_{n,k}(c)}{d+k}.
$$
By unitary triangularization the sum of squared absolute values strictly above the diagonal in a Schur form is
$$
 \begin{aligned}
   N(\delta)&=\|A_\delta\|_{\mathrm F}^2-J(Q_{n,k})\\
             &=J(P_n)-J(Q_{n,k})-(1-\delta^2)J(P_n)/d .
 \end{aligned}
$$
The correction in the last line is bounded since every root of $P_n$ has modulus at most two. Thus $N(\delta)/(2\log(1/\delta))\to a$. If $\delta'=2k/(d+2k)$, (2) gives the finer difference $N(\delta)-N(\delta')\to 2a\log2$. There is no divergent contribution from the change in the squared Frobenius norm itself.

## 8. The same area law at complex weights

For the next comparison it is useful to let $k$ tend to infinity on any ray, even a varying one. Formulas (1), (2) and (8) continue to hold for complex $k$ with
$$
                  n\sqrt d=o(|k|),\qquad |k|=o(d).
$$
Only three adjustments are needed.

First, the bad set in §2, now using threshold $|k|/2$, avoids $|c|\le1/16$ for large $n$. Indeed $P_n/c$ is uniformly bounded in a larger disk and bounded away from zero in the smaller disk by $P_{n+1}/c=1+c(P_n/c)^2$ and induction, so use Cauchy's estimate. At other points of $E$ replace (4) by the same assertion with $r=1000n/|k|$. In logarithmic coordinates use
$$
 P(ce^u)=e^{-ku} P(c)+ku\int_0^1 e^{-ku(1-v)}H_k(ce^{vu})\,dv .
$$
Take the $u$-disk centered at $r\bar k/(16|k|)$ with radius $r/64$. Then $\Re(ku)\ge3|k|r/64$, and all paths stay within distance $r$ of $c$. Failure of (4) bounds $|P(ce^u)|$ by $4e^{-3|k|r/64}+|k|r e^{-30n}<e^{-20n}$. The image disk under $u\mapsto ce^u$ has area at least a constant times $r^2$ since $1/16\le |c|\le4$. This contradicts (3), and §2 now applies on the bad set.

Second, in §4 take $t=k/d$ complex and use $B(t)=O(|t|^3)$, with $|t|^2$ in place of $t^2$ in the integral estimates. Third, the determinant formula of §7 works over $\mathbb C$ and $|\delta|<1$ for large $n$. The matrix factor after $D$ is a contraction, so all roots are in $|c|\le2$. Take the logarithm of the absolute value in the leading term of §5. This proves the extension.

## 9. A cut with an exact answer

For positive $k\to\infty$, $k=o(d)$, omit the common zero at zero. With the principal branch, locally uniformly in $\nu\in\mathbb C$,
$$
 \lim_{n\to\infty}\left(
       \sum_{Q_{n,2k}(b)=0}(-b)^\nu-\sum_{Q_{n,k}(b)=0}(-b)^\nu\right)
       =(\log 2)\,4^{-\nu}\frac{\sin\pi\nu}{\pi}.                  \tag{10}
$$
For example the change in the sum of $\sqrt{(|b|-\Re b)/2}$ is $(\log2)/(2\pi)$ in the limit.

Indeed there are no positive real roots by positivity of the coefficients. On the positive axis $V=xP'(x)/P(x)$ is the mean exponent in $P(x)$ with probabilities proportional to the individual terms. Its derivative in $\log x$ is the variance, so
$$
             h(x)=\log\frac{V+2k}{V+k}
$$
decreases. For $0<x<1/4$ the critical orbit converges locally uniformly to an attracting fixed point, so $V$ stays bounded. For $x>1/4$ the exterior limit of $V/d$ is $x\Phi'(x)/\Phi(x)\ne0$, where $\Phi=\Psi^{-1}$. This follows by differentiating the converging logarithmic potentials locally away from $M$. Thus $-dh$ concentrates with mass $\log2$ at $1/4$.

Use the argument principle on a slit annulus with a small inner circle about zero and outer radius 4, integrating $(-c)^\nu d\log(Q_{n,2k}/Q_{n,k})$. The inner circle lies in the trapping disk of §8, with no enclosed nonzero roots. The two circle terms tend to zero by local uniform convergence of the logarithmic derivatives. The lips of the slit give $-(\sin\pi\nu)/\pi$ times the integral of $x^\nu dh(x)$ between the circles, proving (10). The same proof applied to $k/(V+k)$ by differentiating before taking the limit gives $4^{-\nu}\sin(\pi\nu)/\pi$ for the limit of the single trace differentiated in $\log k$.

The dependence on $\nu$ in (10) is entire, yet all these values use just the first exit on one ray. The [height comparison](RootHeights.md) gives another exact answer on the whole real line and a discontinuity that obstructs extrapolation from it to (2).

## 10. Matching the two lists

Fix the sequence $k$ of §8 and write $S_n(t)=J(Q_{n,tk})$ for complex $t\ne0$. On compact subsets of $\mathbb C^*$,
$$
                S_n(t)-S_n(1)\longrightarrow 2a\log|t|
                         \quad\text{uniformly}.                     \tag{11}
$$
Indeed (5) applies at each weight with $|t|$ bounded above and below. In (7) the two small coefficients are now $tk/d,k/d$. For any sequence of $t$ in the compact set the same large-value band argument applies with its inner and outer thresholds adjusted by fixed factors. On the rest the absolute log ratio is bounded uniformly and tends to zero pointwise. The leading coefficient contribution again disappears. This proves (11) by the sequential criterion.

Take lists $b_i(t)$ of roots with multiplicity. For $t=1,2$ there are permutations $\pi_n$ with
$$
           \sum_i |b_{\pi_n(i)}(2)-b_i(1)|^2\longrightarrow0.       \tag{12}
$$
There is no division by degree in this assertion. To see it, suppress the fixed zero and use the rational function
$$
                         h(c)=-cP_n'(c)/(kP_n(c)).
$$
The polynomial $P_n$ is simple by reduction modulo two. After cancelling $c$, the other $d-1$ entries are exactly the fiber of $h$ above $t$ for large $n$ on any fixed compact set. In fact $h(0)=-1/k$, $h(\infty)=-d/k$ eventually lie outside such a compact subset of $\mathbb C^*$.

Take a round disk $D$ containing $1,2$ with closure in $\mathbb C^*$. Choose its radius to avoid all branch values on its boundary, excluding only countably many radii. For a fiber $b_i$ over $t\in D$, count multiplicity by repeating each point. Write $\Omega=h^{-1}(D)$, bounded for large $n$ since $h(\infty)=-d/k$. On $\partial D$ let $z_j(s)$ enumerate the fiber over $s$. A measurable choice suffices. Harmonic measure of $\partial\Omega$ from $b_i$ pushes forward under $h$ to harmonic measure $\omega_t$ on $\partial D$, by lifting harmonic functions. Disintegrating among the finite sheets gives weights $W_{ij}(s)$ with nonnegative entries and row sums one. The column sums are also one. In fact, given continuous data on $\partial\Omega$, harmonically extend it to $\Omega$ and sum the extension over the fibers. The result is harmonic on $D$, by removability at the finitely many critical values, and has the corresponding trace on $\partial D$. This proves that the sum of the lifted harmonic measures over $i$ is exactly $\omega_t$ on each boundary sheet.

Because the coordinate $c$ is harmonic and bounded on $\Omega$,
$$
 \int_{\partial D}\sum_{i,j} W_{ij}(s)|z_j(s)-b_i|^2\,d\omega_t(s)
             = \int_{\partial D} S_n(s)\,d\omega_t(s)-S_n(t).
$$
This is an equality with no division by the degree. By (11) the right side is $o(1)$, since $2a\log |t|$ is harmonic on $D$. Compare the fibers at $t_1=1,t_2=2$ on a compact subdisk. Use their two couplings to the same boundary sheet at $s$, now integrating the product $W^{(1)}(s)(W^{(2)}(s))^T$ against uniform angular probability on $\partial D$. This is doubly stochastic. Its squared transport cost is bounded by a fixed multiple of the sum of the two right sides of the last display by the triangle inequality and the lower bound on the Poisson densities. There is a permutation with at most this cost by the doubly stochastic decomposition.

Restoring the fixed zero proves (12). With $\delta_i=b_{\pi_n(i)}(2)-b_i(1)$ the limiting identity becomes
$$
          \lim_n \Re\sum_i\overline{b_i(1)}\,\delta_i=a\log2 .
$$
This holds for every matching satisfying (12), by expanding the squared absolute values. Thus the squares of the individual movements disappear but the position times displacement still carries the entire answer.
