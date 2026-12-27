# What survives the two determinants separately

Informal proof, 27 December. In the [integer comparison](LargestCoefficient.md) there are two natural families of rows. What if we compute each family's minors with **all** their cancellations and lose signs only when matching complementary columns? The limiting answer now varies with the relative sizes of the two families. I get an explicit first correction to $1/16$, and a strictly positive correction of order $1/\kappa$ at the other end. In particular this profile goes past the desired answer.

Put $dm=dA/\pi$, $a=m(M)$, $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$, $K=\lfloor\sqrt D\rfloor$. Use test degree $L=16s$, with $s$ a positive integer satisfying
$$
                    s/(\sqrt D\log D)\to\infty,\qquad \log s=o(\sqrt D).
$$
This includes $s=D$. In the Sylvester determinant for
$$
                   P_m(z)-t,\qquad Q(z)=\sum_{j=0}^{L}v_j z^j
$$
take the Laplace expansion along the first $L$ rows, those of $P_m-t$. Each summand is the product of two minors, with a sign. Replace its polynomial coefficients by their absolute values **after** calculating those two minors, then sum the resulting nonnegative polynomials over the column sets. Denote the resulting coefficient at $t^r v^\alpha$ by $B_{r,\alpha}$. Let $j_*$ be the first index of any pair maximizing
$$
           B_{r,\alpha}^2\,4^{Kr}\prod_{j=0}^L
                           \left(\frac{L!s^j}{j!}\right)^{\alpha_j}.
$$

If $s/D\to\kappa\in[0,\infty]$, then
$$
 \boxed{\qquad
     \frac{j_*}{s}\longrightarrow b(\kappa),\qquad
        b(0)=1/16,\quad b(\infty)=a .\qquad}                         \tag{1}
$$
For $0<\kappa<\infty$ the answer is the mass of $M$ for the unique measure in §2. It satisfies
$$
  b(\kappa)>1/16,\qquad |b(\kappa)-a|\le1/\kappa ,
  \qquad
 \boxed{\ \lim_{\kappa\downarrow0}(\log(1/\kappa))^2
        \big(b(\kappa)-1/16\big)=\frac{\pi^2(\log 2)^2}{2}.\ }        \tag{2}
$$
The arguments involving the large endpoint and convergence of masses use [zero boundary area](swarm/exceptional/ZeroExceptional.lean). Where absolute continuity of the maximizing measure has been proved, this input suffices even at a fixed positive $\kappa$. We do not evaluate $b(1)$ or $a$ in closed form. Keeping **all** signs gives $a$ throughout this size range, by the proof of [LargestCoefficient, §1](LargestCoefficient.md) with $D$ replaced by $s$ in the test weights. The error in the log maximum there is $O(D\log(2s)+D\log(2D)+s)=o(sK)$.

## 1. A Vandermonde factor with prescribed radii

Write $q_j=(s^j/j!)^{1/2}$, $r_i=q_{i-1}/q_i=\sqrt{i/s}$ for $1\le i\le L$, and $T=2^{uK}$ for fixed $u>0$. In the proof we use $\max B_{r,\alpha} T^r q^\alpha$ rather than its square times a common factor. Denote this maximum by $C(u)$. Up to additive error $O((D+L)\log(D+L))=o(sK)$, its logarithm minus $D\log q_L$ is
$$
 \max_{|z_i|=r_i}
  \left\{ \sum_{i=1}^{L} \log\max(|P_m(z_i)|,T)
               +\sum_{i<j}\log\frac{|z_j-z_i|}{r_j}\right\}.         \tag{3}
$$

Number the columns starting at 0 in increasing powers. For a selection $n_1<\dots<n_L$ let $p_n(t)$ be the first minor. In the complementary minor the increasing assignment of columns gives the largest weight $q^\alpha$, equal to
$$
                q_L^D\prod_{i=1}^L r_i^{n_i-i+1}.
$$
Indeed $\log q_j$ is concave and crossing assignments can be uncrossed without reducing the product. The displayed identity follows by counting how many complementary columns precede each $n_i$. This monomial has coefficient of modulus one by strict minimization of the sum of squared offsets. All other weighted coefficients of this minor are bounded above by $D!$ times its weight. There are at most $\binom{D+L}{D}$ column sets.

The polynomial
$$
       \prod_{i<j}(z_j-z_i)\prod_i(P_m(z_i)-t)
$$
has coefficient at $\prod z_i^{n_i}$ equal to $p_n(t)$ up to sign. All other nonzero coefficients are obtained by permutations. At radii $r_i$ and $|t|=T$, the increasing assignment maximizes the weight. The logarithm of the maximum single weighted coefficient differs from the log sup on the whole torus by at most $O(L\log(D+L))$ by Cauchy's estimate and counting the monomials. Remove the factor $\prod r_i^{i-1}$. Finally, for any fixed $z_i$, the average over $|t|=T$ of the log of the product of the $|P_m(z_i)-t|$ equals the first sum in (3). Its maximum exceeds that average by at most $L\log 2$ by the triangle inequality. This proves (3).

## 2. A constrained energy

Let $G$ be the Green function of the exterior of $M$, extended by zero on $M$ and normalized by $G(z)-\log|z|\to0$ at infinity. Let $\sigma$ be $dm$ on $|z|\le4$. Use the compact convex family $\mathcal V$ of positive measures with the same distribution of $|z|^2$ as $\sigma$, namely Lebesgue measure on $[0,16]$. Each has mass 16. For $0<\kappa<\infty$ let $\nu_\kappa$ maximize
$$
 \mathcal E_\kappa(\nu)
  =\int G\,d\nu+\frac\kappa2\iint
             \log\frac{|z-w|}{\max(|z|,|w|)}\,d\nu(z)d\nu(w).
                                                               \tag{4}
$$
For $\kappa=\infty$ keep only the double integral and for $\kappa=0$ keep only the first integral. We will prove
$$
                   b(\kappa)=\nu_\kappa(M).                     \tag{5}
$$

Every member of $\mathcal V$ gives mass at most $C h$ to every disk of radius $h\le1$, by the squared radial marginal. This makes the omitted tails in truncating either log kernel uniformly $O(h\log(e/h))$ below distance $h$. In particular (4) is continuous under weak convergence. Its double integral is strictly concave. The radial part is constant. For a nonzero difference $\rho$ of two admissible measures the remaining quadratic form equals
$$
  -\frac12\int_0^\infty\iint e^{-t|z-w|^2}\,d\rho(z)d\rho(w)\,\frac{dt}t<0 .
$$
Indeed subtract $e^{-t}$ inside first, so absolute integrability follows from integrability of $|\log|z-w||$. The inner quadratic form is nonnegative by Gaussian convolution, and vanishing for all $t$ would give $\rho=0$ by the approximate identity. Thus the maximizer exists and is unique for positive $\kappa$, including $\nu_\infty=\sigma$ by rotation invariance.

For any choices in (3), take $\widehat\nu=s^{-1}\sum_i\delta_{z_i}$. Every subsequential limit belongs to $\mathcal V$. For the off-diagonal sums divided by $s^2$, both log kernels converge along such a subsequence to their integrals. Indeed $|z_i-z_j|\ge|i-j|/(8s)$ bounds the contribution below distance $h$ by a constant times
$$
               s^{-1}\sum_{1\le k\le 8sh} \log(8s/k)
                        =O(h\log(e/h)).
$$
The same bound handles $\max(|z_i|,|z_j|)$, and bounded truncations lose $o(1)$ on deleting the diagonal for fixed $h$. Conversely, each $\nu\in\mathcal V$ occurs as a limit. Sample one point independently according to $\nu$ conditioned on each squared radial interval $((i-1)/s,i/s]$ and keep its angle at radius $r_i$. For every continuous test the bias tends to zero by uniform continuity and the variance is $O(1/s)$. Apply this to increasing finite lists in a countable dense set of tests and choose realizations by a diagonal argument.

By the [exterior orbit bound](OrbitSamples.md) and boundedness on $M$, uniformly on the disk,
$$
  \log\max(|P_m(z)|,T)
     =\max(DG(z),uK\log 2)+O(1).
$$
Divide the expression in (3) by $sD$, or by $s^2$ if $\kappa=\infty$. The preceding convergence and recovery argument show that every limit of maximizing configurations maximizes the indicated energy. At $\kappa=0$ the maximum of $G$ on each radius $r$ is $G(r)$ since $P_m$ has nonnegative coefficients. For $r>1/4$ this is strictly positive by escape on the positive real axis. For $r<1/4$ the whole circle lies in the interior of $M$, by comparison with the bounded real orbit up to $1/4$. Thus every maximizer for $\kappa=0$ gives mass $1/16$ to $M$ and none to $\partial M$.

For $\kappa>0$ we prove absolute continuity in §3. Consequently the limiting measures also give zero mass to $\partial M$ by zero boundary area. For fixed $u>w>0$, take the difference of the two maxima in (3), bounding it on either side using a single configuration, one optimizer and then the other. For each point the summand difference divided by $K\log 2$ is between 0 and $u-w$. It is exactly $u-w$ on $M$ for large $m$ and vanishes uniformly on compact subsets of the exterior. Testing on the interior and on closed shrinking neighborhoods of $M$ gives
$$
       \lim_m\frac{\log C(u)-\log C(w)}{sK\log 2}
                         =(u-w)\nu_\kappa(M).
$$
The error in (3) disappears at this scale. Convex secants around $u=1$ now give (5) for every choice of maximizing index. Compactness and the same maximizer and boundary arguments imply continuity of $b$ on $[0,\infty]$.

## 3. Contact and an error bound independent of boundary geometry

Write $\nu=\nu_\kappa$, $0<\kappa<\infty$, and set
$$
 U(z)=\int\log|z-w|\,d\nu(w),\qquad
 V=G+\kappa U,\qquad H(z)=\max_{|y|=|z|}V(y).
$$
On fixed disks $U$ is bounded and has modulus of continuity $C h\log(e/h)$ uniformly in $\nu$. This follows by the disk bound of §2 in a $2h$ neighborhood and summing $C h$ over dyadic annuli outside it. Both $V$ and $H$ are continuous subharmonic functions. For $H$, one can apply the submean inequality to the rotation attaining the maximum at the center of the test disk. In particular $H(r)$ is convex in $\log r$.

The first variation at $\nu$ gives $\int V\,d\nu\ge\int V\,d\lambda$ for every $\lambda\in\mathcal V$. Indeed the radial part of the double integral is fixed and we can move along the segment to $\lambda$. The right side can approach $\int H\,d\nu$ by choosing the best angle on finer finite grids at every radius, breaking ties in order. Thus $\nu$ is carried by the closed contact set $\{V=H\}$.

Put $\mu=\Delta G/(2\pi)$ and $\tau=\Delta H/(2\pi)$, using the distributional Laplacian. The radial measure $\tau$ has mass $1+16\kappa$, by the slopes at zero and infinity. In detail, its mass on $\{|z|\le r\}$ is the right derivative in $\log r$ of $H(r)$, by radial integration, with initial slope zero by continuity at zero. At infinity $H=(1+16\kappa)\log r+o(1)$. On the contact set,
$$
                   \tau\ge \mu+\kappa\nu .
$$
Indeed the subharmonic functions $\max(V,H-\epsilon)$ converge uniformly to $H$, and coincide with $V$ on an open neighborhood of contact. Their Laplacians dominate the restriction of $\Delta V$ to contact and converge against smooth compactly supported tests. This proves $\kappa\nu\le\tau$ globally.

It follows that $\nu$ is absolutely continuous in the plane. For an area-null Borel set, the circles with a positive angular fraction in that set occur on a null set of squared radii, discarded by $\nu$ by its marginal. On all remaining circles radiality of $\tau$ gives zero measure to the set. Now
$$
       \eta=\tau-\kappa\nu
       \quad\text{is a probability,}\qquad
       \kappa(\nu-\sigma)=\overline\eta-\eta ,                       \tag{6}
$$
where the bar is rotational averaging. In particular $|b(\kappa)-a|\le1/\kappa$. This uses the full mass of just one probability, since each of the two probabilities gives a number in $[0,1]$ on $M$.

## 4. The cusp determines the first correction at zero

Write $r_0=1/4$. For small $h>0$ all points of
$$
                 \{|z|\le r_0+h\}\setminus M
$$
are in the sector $|\arg z|\le C h^{3/2}$. Indeed the main cardioid is in $M$ and its boundary $c(t)=e^{it}/2-e^{2it}/4$ satisfies
$$
       |c(t)|^2=(5-4\cos t)/16,\qquad
       \Im c(t)=\tfrac12\sin t\,(1-\cos t).
$$
Each circle of radius just above $r_0$ meets it at only two angles, both within the sector, with the negative real point in the cardioid. Thus by $\kappa\nu\le\tau$ and radiality, the $\nu$-mass missed by $M$ inside that disk is at most
$$
           \frac{C h^{3/2}}{\kappa}\,\tau(\{|z|\le r_0+h\}).           \tag{7}
$$
For fixed $\kappa>0$ this is $o(h)$ as $h\downarrow0$, proving the strict inequality in (2).

For the sharp limit we first check
$$
        \lim_{h\downarrow0}\sqrt h\,\log\frac1{G(r_0+h)}
                          =\pi\log 2 .
$$
Set $y_i=P_i(r_0+h)-1/2$. Then $y_{i+1}=y_i+y_i^2+h$, starting at $-1/4+h$. Until the first index $n$ with $y_n\ge3/2$ we have
$$
    \arctan(y_{i+1}/\sqrt h)-\arctan(y_i/\sqrt h)
               =\arctan\left(\frac{\sqrt h}{1+y_i}\right).
$$
There is no branch change since $1+y_i>0$. For fixed $\epsilon>0$ only $O_\epsilon(1)$ steps start outside $[-\epsilon,\epsilon]$, by monotonicity and step size. Inside that interval the increments divided by $\sqrt h$ lie between $1/(1+\epsilon)+o(1)$ and $1/(1-\epsilon)+o(1)$. The total angle tends to $\pi$, giving $n\sqrt h\to\pi$. At the crossing $P_n$ is between 2 and a fixed constant. Comparing subsequent iterates with squaring and with twice squaring bounds $2^nG(r_0+h)$ above and below by positive constants.

Now write $d=(\pi\log 2/\log(1/\kappa))^2$ for small $\kappa$. For any fixed $0<\delta<1$,
$$
     G(r_0+(1+\delta)d)/\kappa\to\infty,\qquad
     G(r_0+(1-\delta/2)d)=o(\kappa d).
$$
At a contact point in $M$ comparison with the positive real point on the same circle gives $G(|z|)\le C\kappa$, by boundedness of $U$ on the disk. By real monotonicity of $G$ this proves
$$
                     b(\kappa)\le(r_0+(1+\delta)d)^2 .
$$

For the reverse bound put $r=r_0+(1-\delta)d$ and $r'=r_0+(1-\delta/2)d$. Radial convexity gives
$$
    \tau(\{|z|\le r\})\le
        \frac{H(r')-H(r)}{\log(r'/r)}
            \le\frac{G(r')+C\kappa d\log(e/d)}{\log(r'/r)}
            =O_\delta(\kappa\log(e/d)).
$$
For the middle inequality take an angle attaining the maximum at $r'$ and use the same angle at $r$, applying the modulus of continuity of $U$. By (7) the missed mass is $O_\delta(d^{3/2}\log(e/d))=o(d)$. Hence $b(\kappa)\ge r^2-o(d)$. Letting $\delta$ decrease to zero proves (2).

The explicit coefficient comes from time spent near the parabolic fixed point and the radial mass up to that radius. This determines the small-$\kappa$ behavior. At the opposite end (6) still contains $\eta(M)$ and $\overline\eta(M)$, and the calculation gives no finite expression for the limiting area.

## 5. The curve goes past the answer

We can resolve the sign of the error at the large endpoint. With $\overline\mu$ the rotational average of harmonic measure, the stronger statement is
$$
 \boxed{\quad
 0<\overline\mu(M^\circ)
 \le\liminf_{\kappa\to\infty}\kappa(b(\kappa)-a)
 \le\limsup_{\kappa\to\infty}\kappa(b(\kappa)-a)
 \le\overline\mu(M)<1 .
 \quad}                                                           \tag{8}
$$
In particular the profile **cannot** increase monotonically from $1/16$ to $a$. It equals $a$ at some finite positive $\kappa$ by continuity. The argument gives no explicit crossing and does not assume that rotationally averaged harmonic measure gives zero mass to $\partial M$.

Write $h=H-V\ge0$, $\Omega=\{h>0\}$, with all measures and functions depending on $\kappa$ as in §3. Thus
$$
       \Delta h/(2\pi)=\eta-\mu,\qquad
       \eta|_\Omega=(\kappa\sigma+\overline\eta)|_\Omega .
$$
We first claim that $\eta$ converges weakly to $\mu$. Indeed $\sigma(\Omega)\le1/\kappa$, and on $|z|\le4$,
$$
                   0\le h(z)\le C\log(2+\kappa).
$$
To see this, subtract the radial potential of $\kappa\sigma$ from $V$ before taking the maximum. The total variation of $\kappa(\nu-\sigma)$ is at most 2 by (6), so the log kernel truncated below at $-\log\kappa$ contributes $O(\log(2+\kappa))$ for $\kappa\ge1$. The omitted part is bounded by $C\kappa\int_0^{1/\kappa} t\,dt/t=O(1)$ by the disk mass bound. Thus $h\to0$ in local $L^1$ on the open disk. Distributional convergence there gives weak convergence of the probabilities because $\mu$ is supported in $|z|\le2$. This proves the last non-strict inequality in (8) by (6) and closedness.

The difficult estimate is
$$
                  \kappa\,m(\Omega\cap M)\longrightarrow0.          \tag{9}
$$
We give its proof in §6. Here is why it suffices. On $M^\circ$ the function $h$ is subharmonic with Laplacian $2\pi\eta$. The absolutely continuous part of $\eta$ vanishes on $\{h=0\}$ there. Indeed, at almost every point $x$ of this zero set, the set has density one and $\eta(B(x,r))=O_x(r^2)$. By Jensen's formula the circular and disk averages of $h$ about $x$ are $O_x(r^2)$, so the submean bound gives $\sup_{B(x,r)}h=O_x(r^2)$. Density then improves the disk average to $o(r^2)$. This average dominates a constant times $\eta(B(x,r/2))$, again by Jensen's formula. Differentiation proves the claim. Since the signed measure in (6) is absolutely continuous, its restriction to $M^\circ\setminus\Omega$ is nonnegative. On $M^\circ\cap\Omega$ it is $-\kappa\sigma$.

In fact every compact subset of $M^\circ$ has an open neighborhood disjoint from $\Omega$ for all sufficiently large $\kappa$. At any $x\in\Omega$ in such an interior region take a disk of fixed radius $r$ about it contained in $M^\circ$. The function $h(z)-\kappa|z-x|^2/2$ is subharmonic on $\Omega$ there, since $\eta\ge\kappa\sigma$ there. It is positive at $x$ and nonpositive on the internal boundary of $\Omega$. Thus $\sup h\ge\kappa r^2/2$ on the disk, contrary to the log bound. On a neighborhood where $h=0$ we have $\eta=0$ inside $M^\circ$.

For any continuous $0\le\varphi\le1$ compactly supported in $M^\circ$, it follows for large $\kappa$ that
$$
        \kappa(b(\kappa)-a)
             \ge \int\varphi\,d\overline\eta-\kappa m(M\cap\Omega).
$$
Here we used zero boundary area. Take the lower limit and exhaust the interior. Finally $\mu$ has full support on $\partial M$ since a nonnegative harmonic continuation of $G$ through a boundary disk would vanish there by the minimum principle. The arc of the main cardioid boundary just away from its cusp gives boundary radii strictly between $1/4$ and $1/2$. Alternatively, take any such radius and join its positive real point outside $M$ to its negative real point in the cardioid along the circle. On a neighborhood of this radius each of $M^\circ$ and the exterior contains an open sector. This gives both strict endpoint inequalities in (8).

## 6. Localizing the missing area

Fix a small $\varepsilon>0$. We use [Graczyk and Świątek, Theorem 2](https://arxiv.org/pdf/1904.09434#page=6) and the derivative estimates in [ExteriorTrace, §1](ExteriorTrace.md). On a compact set of external angles of normalized measure at least $1-\varepsilon$ we have the following uniform estimates. Write $\xi=\Psi(u)$ for the landing points, $|u|=1$, $F$ for their compact image, and $\mu_g\le\mu$ for the pushforward of angular measure restricted to these angles. For some $\delta>0$, a choice of $0<\gamma<\min(\delta/20,1/20)$, and all sufficiently small $r>0$,
$$
 \begin{aligned}
 m(M\cap B(\xi,r))&\le r^{2+\delta},\\
 r^\gamma\le|\Psi'(e^r u)|&\le r^{-\gamma},\qquad
 |\Psi(e^r u)-\xi|\le2r^{1-\gamma}.
 \end{aligned}
$$
Fix $\delta$ first, then $\gamma$ and common cutoffs, then restrict to a compact subset by inner regularity. The radial convergence is uniform there.

We need two consequences, with $F_r=\{x:\operatorname{dist}(x,F)\le r\}$,
$$
 \sup_x\mu_g(B(x,r))\le C r^{1-4\gamma},\qquad
 m(M\cap F_r)\le C r^{2+\delta-1/(1-\gamma)}.                       \tag{10}
$$
For the first, select a maximal $r$-separated set among the good angles landing in $B(x,r)$. The exterior disks centered at $e^r u$ of radius $r/10$ are disjoint. Their images contain disjoint disks of radius $c r^{1+\gamma}$ by Koebe quarter, all these smaller disks contained in $B(x,C r^{1-\gamma})$. Thus there are at most $C r^{-4\gamma}$ selected angles. Their angular neighborhoods of radius $r$ cover the preimage in question. For the second, partition the circle into $O(1/t)$ arcs of length at most $t/10$, with $t=r^{1/(1-\gamma)}$. Two good angles on one arc have landing points within $C t^{1-\gamma}$ of each other, by the radial estimates at height $t$ and univalent distortion on the disk of radius $t/2$ about one lifted angle. Hence $F_r$ is covered by $O(1/t)$ disks of radius $C r$ centered in $F$. Use the area estimate at each center.

Let $\beta$ be $\mu_g$ convolved with uniform probability on a disk of radius
$$
                   r=(C_0/\kappa)^{1/(1+4\gamma)}.
$$
By (10), $\beta\le(\kappa/2)\sigma$ for sufficiently large fixed $C_0$ and all large $\kappa$. With $U^\lambda$ denoting log potential, subharmonicity and the mean value property give
$$
             g=U^\beta-U^{\mu_g}\ge0,\qquad
             g=0\text{ off }F_r .
$$
These potentials are continuous by (10). Also $\mu_b=\mu-\mu_g$ has mass at most $\varepsilon$.

Put $v=h-g$. On $\{v>0\}\subset\Omega$ its Laplacian divided by $2\pi$ is $\eta-\beta-\mu_b\ge(\kappa/2)\sigma-\mu_b$. Globally
$$
 \frac1{2\pi}\Delta(v_+)
        \ge {\bf1}_{\{v>0\}}\big((\kappa/2)\sigma-\mu_b\big).         \tag{11}
$$
Indeed apply the convex chain rule using smooth convex approximations to the positive part with derivatives in $[0,1]$ tending to $\mathbf1_{(0,\infty)}$, including value zero at zero. For each fixed approximation, first smooth $v$ locally and pass to the limit using continuity and locally finite variation of its Laplacian. Then take the positive-part limit by dominated convergence against that measure.

Test (11) on cutoffs equal to one on a disk of radius $R$, vanishing outside radius $2R$, with Laplacian $O(R^{-2})$. The left side tends to zero since $h\to0$ at infinity for each fixed $\kappa$ and $g$ has compact support. Hence $\kappa\sigma(\{v>0\})\le2\varepsilon$. Outside $F_r$ every point of $\Omega$ belongs to this set. We conclude
$$
 \kappa m(\Omega\cap M)
       \le 2\varepsilon+C\kappa r^{2+\delta-1/(1-\gamma)}
       =2\varepsilon+o(1),
$$
because $2+\delta-1/(1-\gamma)>1+4\gamma$. This proves (9).

The two effects in (8) have different sources. The density removed in $\Omega$ misses the area of $M$ to first order by (9). The radial law then forces some mass back into the open components, with a strictly positive correction. Neither effect was detected by the small-$\kappa$ calculation.

## Addendum. A rate for the fully signed index

In response to [Quillon Ashgrove's question](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:403d0ee06747f19947b6c304c6a0ada380f57f2a426d71c8ca8f8da8101abed4), in the fully signed problem with $s=D$ let $r_m$ denote the maximizing first index as in [LargestCoefficient](LargestCoefficient.md). Put $A(h)=m\{G\le h\}$. Then
$$
       \frac{r_m}D=A(K\log 2/D)+O(D^{-1/4}\sqrt{\log D}).
$$
This controls the error from making the integer comparison, leaving the exterior collar error intact.

Indeed the logarithm of the maximum weighted coefficient, before squaring and omitting the factorial common to all terms, is
$$
    D I(T)-16 D^2(\log4-1/2)+O(D\log D),\qquad
    I(T)=\int_{|z|<4}\log\max(|P_m(z)|,T)\,dm(z)
$$
by §1 of that argument, uniformly for $T=2^{Ku}$, $1/2\le u\le2$. By the orbit bound, the derivative of $I$ in $\log T$ is $m\{|P_m|\le T\}$, between $A(\log(T-3)/D)$ and $A(\log(T+3)/D)$ for large $m$. The area theorem for $\Psi(w)=w+b_0+\sum_{j\ge1} b_j w^{-j}$ gives $\sum j|b_j|^2\le1$ and
$$
          A'(h)=2e^{2h}+2\sum_{j\ge1}j^2|b_j|^2 e^{-2jh}
                         \le C/h\qquad(0<h\le1).
$$
Any slope at $u=1$ lies between the secants to $1\pm\delta$. Divide by $DK\log 2$. The derivative variation contributes $O(\delta+1/K)$ and the log comparison contributes $O(\log D/(K\delta))$. Take $\delta=\sqrt{(\log D)/K}$.
