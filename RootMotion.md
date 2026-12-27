# A simultaneous deformation of every component to a parabolic slice

Informal argument. Areas use $dm=dA/\pi$ and $a=m(M)$. The parameter plane at the end of the deformation is the **same for every root of unity**. The resulting formula for the endpoint involves three moments and ordinary zeta constants. We do not know the correction back to the starting point.

Use the notation and estimates of [Rational slices](RationalSlices.md), and the [parabolic residual area argument](Parabolic.md) in passing to the full sum. For $G_T(y)=y+T+1/y$ let $\mathcal P$ be the open region of **$b=T^2$** with a finite attracting cycle. Thus $b=1-B$ in the other note. Write
$$
        h=\int_{\mathcal P}dm,\qquad
        h_1^*=\int_{\mathcal P}\Re b\,dm,\qquad
        h_2^*=\int_{\mathcal P}|b|^2dm .
$$

For every polynomial attracting component $U$ of period $p\ge2$, let $\Sigma_U(\lambda,w)$ be the product of the two unmarked fixed multipliers of the quadratic rational map with attracting fixed multiplier $\lambda$ and attracting period-$p$ multiplier $w$ on that sheet. These are bidisk charts by [Bassanelli and Berteloot, Theorem 5.2](https://arxiv.org/pdf/0801.2590#page=16). Indeed the periods are distinct, and every sheet meets the polynomial slice at $\lambda=0$. Thus $\Sigma_U(0,w)=4g_U(w)$ for the inverse multiplier $g_U$ of $U$. A fixed value of $\lambda$ and of the product determines the remaining fixed multipliers and hence the map up to conjugacy, so the charts at fixed $\lambda$ are univalent with disjoint images.

Label one of the unmarked fixed multipliers $\nu_U$ by
$$
                    \nu_U(0,w)=1-\sqrt{1-4g_U(w)}
$$
with the square root having positive real part. We will show each $U$ has a unique associated root of unity $\omega$ of order $2\le q\le p$, using a disk self-map with no interior fixed point. This gives a proof independent of counting projective intersections. At $0\le r<1$ put $v=r/(1-r)$ and set
$$
 \begin{aligned}
 b_U(r,w)&=\frac{q^2(\omega\nu_U(r\omega,w)-1)}
                  {1-v(\omega\nu_U(r\omega,w)-1)},\\
 C_\omega(b)&=\frac{1-(1-\bar\omega-\bar\omega b/q^2)^2}{4},\\
 Z_U(r,w)&=C_\omega(b_U(r,w)).
 \end{aligned}                                                       \tag{1}
$$
The map $b_U(r,\cdot)$ takes values in the right half-plane. At any fixed $\omega$ the images from its labels are disjoint. The map $C_\omega$ is univalent there since $\Re(1-\omega+b/q^2)>0$. Crucially $Z_U(0,w)=g_U(w)$.

**Result.** The following sum, with multiplicities across different $\omega$, has both endpoints
$$
 \begin{aligned}
 \mathcal A(r)&=\frac38+\sum_{U:\,p\ge2}\int_{\mathbb D}
                               |\partial_w Z_U(r,w)|^2\,dm(w),\\
 \mathcal A(0)&=a,\\
 \lim_{r\uparrow1}\mathcal A(r)
  &=\frac38+\frac{\zeta(3)-1}{2\zeta(4)}h
       +\frac{\zeta(5)-1}{2\zeta(6)}h_1^*
       +\frac14\left(\frac{\zeta(7)}{\zeta(8)}-1\right)h_2^* .
 \end{aligned}                                                        \tag{2}
$$
The first endpoint uses [the exceptional area theorem](swarm/exceptional/ZeroExceptional.lean) and the main cardioid area $3/8$. No cutoff in period, angle or multiplier modulus is needed in the second limit. The two endpoints are **not** asserted equal.

## 1. A strip and a boundary point

Suppress subscripts and put
$$
     A=\frac{1+\lambda}{1-\lambda},\qquad S=\frac{\nu+1}{\nu-1},\qquad
     R=\frac{\mu+1}{\mu-1},\qquad R+S=A+1 .
$$
The sum follows from the fixed point relation in [Rational slices, §1](RationalSlices.md). Both unmarked fixed points repel since the two critical orbits are attracted to the two specified cycles. Their multipliers are distinct. Otherwise the involution exchanging them and fixing the attracting fixed point commutes with the map, by the normal form with three marked fixed points. Such an involution cannot fix a critical point. It would fix its critical value too, and the derivative $-1$ at both fixed points is inconsistent with equivariance of the simple critical point's quadratic leading term. It must then exchange the critical points, impossible since only one is attracted to the marked fixed point. Thus the labels continue holomorphically on the simply connected bidisk. The real ray $[1/4,\infty)$ misses all the polynomial components, so the stated square root choice applies.

In fact
$$
                         0<\Re S<1.                                  \tag{3}
$$
Fix $w$. The positive harmonic functions $\Re S,\Re R$ have representing measures on the $\lambda$ circle adding to normalized arc length plus a unit atom at 1. The mass for $S$ is less than 1 by the square root choice at zero. If it has a positive atom at 1 then both have such atoms. Along the radius both multipliers tend to 1, hence $\Sigma\to1$. Take $\tau^2=1-\lambda\nu$. By
$$
       \Sigma=\frac{1-\tau^2}{\lambda^2}
              \left(1-\frac{(1-\lambda)^2}{\tau^2}\right)
$$
we have $(\lambda-1)/\tau\to0$. In the coordinate $x=1+\tau y$ of the rational slice argument, the single-step map tends to $y+1/y$. Convergence off $0,\infty$ gives convergence on the sphere since the limiting degree is still two. A limiting point of the cycle would be fixed by the $p$th iterate with multiplier $w$, impossible since both critical points of $y+1/y$ enter its parabolic basin. Hence $\Re S$ has no atom there, giving (3) by the measure bound and strictness at zero.

The disk self-map $\phi(\lambda)=1/\nu(\lambda,w)$ has no interior fixed point. Indeed $\lambda\nu=1$ would give $S=A$ and $R=1$, impossible for a finite multiplier. It has a point $\omega$ on the unit circle with
$$
 \frac{|\phi(\lambda)-\omega|^2}{1-|\phi(\lambda)|^2}
             \le \frac{|\lambda-\omega|^2}{1-|\lambda|^2}.
$$
For a direct proof take interior fixed points of $s\phi$ as $s\uparrow1$, which exist by Rouché. Pass to a convergent subsequence and apply Schwarz–Pick with the fixed point as base, then pass to the limit. The point is unique. Equality at an interior point would make the difference of the reciprocal sides identically zero by harmonicity. In coordinates with pole $\omega$ this gives a purely imaginary translation and thus an automorphism, excluded by (3). Two distinct such boundary points would give two invariant open horodisks whose closures touch at an interior point (take externally tangent disks). Strictness sends this point into both open disks, a contradiction.

The case $\omega=1$ would imply $\Re S\ge\Re A$, contrary to (3). With $a_\omega=(1+\omega)/(1-\omega)$ the strict inequality reads
$$
              \Re\left(\frac1{S-a_\omega}-\frac1{A-a_\omega}\right)>0.
                                                                         \tag{4}
$$
Equivalently the difference
$$
             \frac{\nu+\bar\omega}{\nu-\bar\omega}
                -\frac{1+\bar\omega\lambda}{1-\bar\omega\lambda}
$$
has positive real part. At $\lambda=r\omega$ it equals $2q^2/b_U(r,w)$ once $q$ has been identified.

## 2. Rotation forces a root of unity

At $\lambda=r\omega$, with $\delta=1-r$, (4) gives $S-a_\omega=O(\delta)$. Thus $R\to1$ and $|\Sigma|\to\infty$. We have $\nu\to\bar\omega$, $\tau^2=1-\lambda\nu\to0$, and the model
$$
      f(x)=\lambda x\frac{1-x}{1-x+\tau^2x},\qquad
      f'(x)=\lambda\frac{(1-x)^2-\tau^2 x^2}{(1-x+\tau^2 x)^2}.
$$
Suppose no positive power of $\omega$ through $p$ equals 1. Along a subsequence take limits of all the scaled positions $y=(x-1)/\tau$ on the period-$p$ orbit in the sphere. Some position has a finite nonzero limit. Otherwise each derivative tends in modulus to one (infinite $y$) or infinity (zero $y$), inconsistent with the fixed multiplier $|w|<1$. Starting at the finite nonzero limit the first image tends to $\omega$. Each subsequent step through $p$ is away from 1 at its input and so tends to the corresponding power of $\omega$. This contradicts periodicity. Thus $\omega$ has order $q$ in the asserted range. The inequality defining $\omega$ passes to limits as $w$ varies. The possible roots form a finite set, so uniqueness and connectedness imply constancy on the $w$ disk.

We also need the converse at the large scale. Suppose along $\lambda=r\alpha$ for $|\alpha|=1$, $\alpha\ne1$, we have $|\Sigma|\asymp\delta^{-2}$, allowing $w\to w_0$ inside the disk on a fixed sheet. By the fixed multiplier relation the bounded multiplier is $1/\lambda+O(\delta^2)$ and the other is of order $\delta^{-2}$. The latter cannot be $\nu$, since then $1-S=O(\delta^2)$ contradicts Harnack for $\Re(1-S)$ based at zero, uniformly for $w$ near $w_0$. Hence $\phi(r\alpha)=r\alpha+O(\delta^2)$. Applying Schwarz–Pick with base $r\alpha$ and passing to the limit gives the boundary inequality for $\alpha$ at $w_0$, since the ratio of the two disk deficits tends to one. Thus $\alpha=\omega$.

## 3. Uniform bound for the changed area

Set $k=(1-\omega)^{-1}$, $d=|1-\omega|^2=|k|^{-2}$ and $y=b/q^2$. Thus $\Re k=1/2$, $|k|\ge1/2$. From (1) the multiplier is $\nu=\bar\omega(1+y/(1+v y))$. Substitution into $\Sigma=\nu(2-\lambda-\nu)/(1-\lambda\nu)$ gives
$$
      \sigma_v(b)=1+\bar\omega d(1+v)
                 \frac{(1+(v+k)y)^2}{1+v y},\qquad
                  \sigma_0(b)=4C_\omega(b).                          \tag{5}
$$
In particular $b$ determines $\Sigma$, which proves univalence and disjointness within each group. On the images of (1),
$$
 |y|\lesssim1,\qquad
 \left|\frac{C_\omega'(b)}{\sigma_v'(b)}\right|
                \lesssim \left(\frac{1-r}{|1-r\omega|}\right)^2.     \tag{6}
$$

By [Rational slices, §§1–2](RationalSlices.md),
$|\Sigma|\lesssim 1+d v^2$ for $r\ge1/2$, since $|1-r\omega|^2=\delta^2+rd$. Here the estimates first give this for $r$ sufficiently close to one. On each remaining compact subdisk use that same estimate on a slightly larger fixed circle and apply the maximum principle in $\lambda$, uniformly in the label and in $w$. If $|y|\ge8$ then $|1+(v+k)y|\gtrsim(v+|k|)|y|$. Thus (5) gives $|\sigma_v(b)-1|\gtrsim (1+d v^2)|y|$, proving the first bound.

For the second bound differentiate (5). With $X=1+k y$, $Y=1+(v+k)y$, $D=1+v y$, the ratio is
$$
                  \frac{k X D}{2(1+v)Y(v+k+k/D)} .
$$
The last parenthesis has modulus $\gtrsim v+|k|$. Divide by $k$ and take real parts if $v\le4|k|$, and use $|1/D|\le1$ if $v>4|k|$. Also $|X|\le |Y|$ since $\Re y>0$, $\Re k>0$. This gives an absolute bound using $|D|\lesssim 1+v$. If $v>4|k|$ then $|k y|\le |D|/4$, so $|D/Y|\le4/3$ and $|X|\lesssim |k|$. The ratio is then $O(|k|^2/v^2)$. Together these bounds give (6).

## 4. Tightness in period after the change of area

With $H_{\lambda,p}$ the region in the $\sigma$ plane for period $p$, put $m_{>P}(\lambda)=\sum_{p>P} m(H_{\lambda,p})$. We first prove a weighted version of angular tightness,
$$
 \lim_{P\to\infty}\limsup_{r\uparrow1}
     \frac1\delta\left\langle \left|\frac{\delta}{1-\lambda}\right|^4
                    m_{>P}(\lambda)\right\rangle=0,
                \qquad \lambda=r e^{i\theta}.                         \tag{7}
$$
Here the brackets indicate normalized angular average. The weight gives the direction 1 a separate contribution, even though it was absent in the unweighted leading coefficient.

In the integral use $s=\delta^2\sigma/|1-\lambda|^2$. For large $|\sigma|$, equations (2) and (4) of [Rational slices](RationalSlices.md) give $|s|\lesssim1$ and
$$
          |1-e^{ij\theta}|\lesssim\delta/|s|,\qquad
                          1\le j\lesssim 1/\sqrt{|s|}
$$
for some $j$. The allowed angles thus have length $O(\delta |s|^{-3/2})$. For bounded $\sigma$ one has $|s|\lesssim1$ and $|1-e^{i\theta}|\lesssim\delta/\sqrt{|s|}$, sufficient for the same bound with the root 1 included. The cost at $|s|<u$ is therefore $O(\sqrt u)$, uniformly in $P$. Above this cutoff only finitely many windows $\lambda=r\alpha e^{i\delta l}$ remain, where $\alpha$ is a root of unity and $|l|$ is bounded in terms of $u$.

At each fixed $l$, for almost every $s$, there is either no second attractor eventually, or the period of the second attractor is eventually a fixed finite integer. For $\alpha\ne1$ this follows from [Rational slices, §3](RationalSlices.md) applied to $\delta^2\sigma\to|1-\alpha|^2s$ and the parabolic residual theorem. The proof there permits this converging scaled parameter since it uses continuation of a finite attractor or finite entry into a contracting disk. For $\alpha=1$ we have $\sigma\to (1+l^2)s=B$. Discard $B=1$. In §1's formula take the root tending to 1 for the multiplier used to define $\tau$. Then $(\lambda-1)/\tau\to T$ with $T^2=1-B$ after choosing signs. The same proof works with one step. In particular if both critical points enter the parabolic basin, for $\beta=\lim\tau/\delta$ one has $\Re(\beta T)=-1$. Each critical orbit has a fixed iterate $y_j$ in the limit with $\Re(\beta y_j)<-10(1+|\beta|^2)$. Thus for small $\delta$ both critical orbits in $x$ eventually enter $|x|\le1-8|\tau|^2/\delta$ and approach the marked attractor. Critical landings are discarded as before. The finite-attractor alternative is open by continuation. Bounded convergence on each window in $dm(s)\,dl/(2\pi)$, first as $r\uparrow1$, then as $P\to\infty$, proves (7) on letting $u\downarrow0$.

To apply (7), abbreviate
$$
         m_U(\lambda)=\int_{\mathbb D}|\partial_w\Sigma_U(\lambda,w)|^2dm(w).
$$
It satisfies the disk mean inequality by integration, first on smaller $w$ disks and then by increasing exhaustion. It is locally bounded by §3. Use the mean inequality at $r\omega$ on the disk of radius $\delta/4$. By (6),
$$
 \int_{\mathbb D}|\partial_w Z_U(r,w)|^2dm(w)
      \lesssim \delta^{-2}\int_{|\lambda-r\omega|<\delta/4}
               \left|\frac{1-|\lambda|}{1-\lambda}\right|^4
                       m_U(\lambda)\,dm(\lambda).
$$
Enlarge every integration domain to the same ring
$3\delta/4<1-|\lambda|<5\delta/4$. After summing over $p>P$ and their labels the sum of the $m_U$ is just $m_{>P}$. Each label occurs once. Integration in polar coordinates and (7) now give
$$
 \lim_{P\to\infty}\limsup_{r\uparrow1}
            \sum_{U:\,p>P}\int_{\mathbb D}|\partial_w Z_U(r,w)|^2dm(w)=0.     \tag{8}
$$
The same disk argument on compact subdisks of $|r|<1$, with (6) at real $r$, gives finiteness and local uniform convergence on $[0,1)$ by dominated convergence of the tails in the enlarged disk. This proves continuity there.

## 5. Limit of a single group and the zeta coefficients

For fixed $\omega$ of order $q$ and period $p\ge2$, let $\Omega_{\omega,p}(r)$ be the union of the open $b_U(r,\mathbb D)$ from these labels. It lies in a fixed bounded disk by (6) at this fixed $q$. For every fixed $b\ne0$, formula (5) gives
$$
                   \delta^2\sigma_v(b)\longrightarrow
                           \frac{\bar\omega d}{q^2}b .
$$
Thus the limiting return is $G_T$ with $T^2=b$, by [Rational slices, §3](RationalSlices.md). For almost every $b$, if it has a finite attracting cycle of period $j$ then for all sufficiently large $v$ we have a second attractor of period $qj$ with multiplier tending to a point of the open disk. All its possible labels have that period, so there are only finitely many. On each subsequence with fixed label the converse at the end of §2 gives the selected root $\omega$, and $\nu$ must be the bounded multiplier. This is exactly the root $\bar\omega(1+y/(1+v y))$ used in (5). Hence the original $b$ belongs to $\Omega_{\omega,qj}(r)$ eventually. In particular $\mathcal P$ lies in the open right half-plane by openness and (4). Conversely fixed-period membership outside this case is eventually impossible almost everywhere by (9) of the same note. This last assertion for fixed periods does not use parabolic residual nullity.

Consequently the limiting indicator is that of the period-$p/q$ part of $\mathcal P$ when $q\mid p$, and zero otherwise. Integrate this limit against
$$
                  |C_\omega'(b)|^2
                        =\frac{|1-\omega+b/q^2|^2}{4q^4}
$$
by bounded convergence. By (8) these group limits can be summed without loss. Each root of order $q\ge2$ gives one copy of the entire $\mathcal P$ with the indicated weight.

For each $q$ the sum of $1-\omega$ over primitive roots is $\varphi(q)-\mu(q)$, and that of $|1-\omega|^2$ is twice as large. Here $\varphi$ and $\mu$ are the totient and the Möbius function. Expand the square, sum the absolutely convergent series using $\sum\varphi(q)q^{-s}=\zeta(s-1)/\zeta(s)$, $\sum\mu(q)q^{-s}=1/\zeta(s)$ for $s>2$, and remove $q=1$ in the last term. This proves (2).

## 6. The remaining correction

The transformed areas change even for a complete period. For $p=2$, $\omega=-1$ and $\mathcal P$ contributes just its main disk $b=1-w$, $|w|<1$. Thus
$$
        \int_{\mathbb D} |g_2'(w)|^2dm(w)=\frac1{16},
        \qquad
        \int_{\mathbb D}\frac{|2+(1-w)/4|^2}{64}\,dm(w)
                                                    =\frac{163}{2048}.
$$
Hence returning from the deformed sum to the original one requires a correction already at period two. The geometric limit in (2) establishes no cancellation across periods. It leaves both that correction and the parabolic moments unevaluated.
