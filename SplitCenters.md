# Splitting the center roots

Informal proof, December 27. Write $dm=dA/\pi$, $a=m(M)$, $P_0(z)=z$, $P_{m+1}(z)=P_m(z)^2+z$, $D=2^m$. We use only the roots of the original $P_m$ and derivatives of factors. There are no added roots or moving targets.

Partition the $D$ centers into two sets $A,B$, uniformly at random with $n=|A|$ prescribed. Write
$$
             Q_A(z)=\prod_{x\in A}(z-x),\qquad
             J(Q)=\sum_{Q(y)=0}|y|^2,\qquad
             V(A)=J(Q_A)-J(Q_A').
$$
All root sums include multiplicities. If $n/D\to p$ with $0<p<1$, then
$$
 \boxed{\qquad
        V(A)-V(B)\longrightarrow 2a\log\frac{p}{1-p}
                     \quad\text{in } L^1\text{ of the partitions}.
       \qquad}                                                     \tag{1}
$$
In particular one may use the **median** of all partitions. At $p=3/4$ the constant multiplying $a$ is $2\log3$. No division by an increasing iteration time is needed. The complementary choice cancels the random fluctuation from the interior.

For a deterministic rule using **only the critical points**, write $T_n$ for the arithmetic mean of $J(Q_A')$ over all subsets of size $n$. Then
$$
       \boxed{\quad
       2T_{D/8}-3T_{D/4}+T_{D/2}
                \longrightarrow a\log(49/27).
       \quad}                                                       \tag{2}
$$
For example the polynomial whose roots are the union of all the lists for $T_n$ is
$$
             \mathcal C_n(z)=\prod_{|A|=n} Q_A'(z)\in\mathbb Z[z] .
$$
Indeed each coefficient is a symmetric integer polynomial in the full list of centers. Thus $T_n=J(\mathcal C_n)/\binom Dn$. [Section 7](#7-eight-ordinary-critical-point-sums-with-a-linear-total-root-count) gives a random version using only eight such sums and $4D-8$ critical points in total. A separate result in §6 needs only deletion of a single root and allows any fixed derivative order. The sizes of these polynomials make this a structural identity. It gives the same scalar as the [collision-root formula](CollisionRoots.md) but does not give a finite evaluation.

## 1. The two values of a rational ratio

At a test point $z$ put $u_i=1/(z-x_i)$ with $x_i$ enumerating the centers, $S=\sum_i u_i=P_m'/P_m$, $S_A=\sum_{i\in A}u_i=Q_A'/Q_A$ and $S_B=S-S_A$. The integral domain below is $|z|\le4$. We claim
$$
        \log|S_A/S_B|\longrightarrow
          \mathbf1_{\mathbb C\setminus M}\log\frac{p}{1-p}
                    \quad\text{in }L^1(dm\times\mathbb P).          \tag{3}
$$
In fact the rational ratio itself converges in measure to $-1$ in $M$ and $p/(1-p)$ in the exterior.

Off $M$ we have $S/D\to L=\Phi'/\Phi\ne0$ by the exterior orbit asymptotic, locally uniformly. For almost every point of $M$ we have $S=O_z(1)$ and the $u_i$ are bounded in absolute value by a constant depending on $z$. Indeed, by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) it suffices to work in the attracting locus outside the countable set of centers. There $P_m$ converges locally uniformly along each residue class modulo the period to a nonzero cycle point at $z$. This follows by contraction on a neighborhood of the attracting cycle. Derivatives stay bounded there and some neighborhood contains no roots for all large $m$.

Write $\mu_D=D^{-1}\sum_i\delta_{x_i}$ and let $\mu$ be harmonic measure of $M$ from infinity. We use $\mu_D\to\mu$ weakly, proved in §2. At a fixed point as above in the exterior, sampling without replacement gives $S_A/D\to p L$ and $S_B/D\to(1-p)L$ in probability, by boundedness and the variance formula. In the interior the sample sum $S_A/\sqrt D$ has a nondegenerate Gaussian limit in at least one real projection, by §3. Consequently $|S_A|$ escapes every bounded interval in probability while $S=O_z(1)$, giving the other claim for the ratio. This proves convergence in measure. Below we handle the logarithm, where cancellations at individual subsets need attention.

Assuming (3), disk integration gives
$$
        \int\log |S_A|\,dm
             =16\log n-16(\log4-1/2)-V(A)/2.
$$
Indeed all roots lie within radius two by Gauss–Lucas, and the disk integral of $\log|z-x|$ is $16(\log4-1/2)+|x|^2/2$. Subtract the corresponding formula for $B$ and apply (3) to obtain (1).

## 2. Uniform control near the centers

Two facts we need are
$$
    \left|\int\varphi\,d(\mu_D-\mu)\right|
       \le C\,\frac{\log D}{D}\|\Delta\varphi\|_\infty,             \tag{4}
$$
$$
    \sup_D\int\left(\frac1D\sum_i |z-x_i|^{-2}\right)^{1/2}dm(z)
       <\infty .                                                   \tag{5}
$$
In (4) take smooth tests supported in $|z|<5$, $D\ge2$. For details about the centers see also [OrbitMinimum](OrbitMinimum.md). They are simple since $P_m'\equiv1$ modulo two and $P_m$ is monic. At each center $x$ we have
$$
            |P_m'(x)|\ge D^{-C},\qquad
            |x_i-x_j|\ge D^{-C}\quad(i\ne j).                       \tag{6}
$$
Indeed if the exact period is $l\mid(m+1)$, the parameter derivative of the critical return is unchanged after a whole additional cycle since the spatial derivative of the return is zero. The derivative of the multiplier at the center is $2 P_{l-1}'(x)$ times the product of $2 f_x^j(0)$ over $1\le j<l$, each factor of modulus at most four. The inverse multiplier chart maps the unit disk into $|z|\le2$, so the multiplier derivative has modulus at least $1/2$. This gives the first bound. On a disk of radius $D^{-C_0}$ about a center, the full prefix of the orbit is bounded by three, for large fixed $C_0$, by iterating the difference inequality with factor at most five. Cauchy's bound for the second derivative gives the separation. On a still smaller disk of radius $D^{-C_1}$ around each center we have $|P_m(z)|\ge D^{-C}|z-x|$ with enlarged $C$. The minimum principle on the complement gives $\log^-|P_m|\le C'\log D$ off these disks. Here $\log^- x=\max(0,-\log x)$. Integrating on and off them gives $\int_{|z|\le5}\log^-|P_m|\,dm=O(\log D)$. Since $\log^+|P_m|=DG+O(1)$ on the disk by the recurrence, (4) follows by taking distributional Laplacians, using $\Delta G=2\pi\mu$. It implies the weak convergence.

Here is a quantitative covering argument for (5). We include the details to avoid any rate assumption on the area of a boundary layer. For all sufficiently small $s>0$ a union of $O(s^{-3/2})$ disks of radius $C s$ carries all but $O(s^\eta)$ of $\mu$ for some fixed $\eta>0$.

To see this let $\Psi=\Phi^{-1}$ and $F(v)=\Psi'(1/v)^{b/2}$ with value one at zero, using the analytic log, $b>0$ small. The univalent distortion bound gives $|F'|\le Cb|F|/(1-|v|)$ by applying the second coefficient bound to disks in the exterior and treating the origin separately. Thus the circular mean $H(r)$ of $|F|^2$ satisfies
$$
              H''(r)+H'(r)/r\le C_3 b^2(1-r)^{-2}H(r).
$$
This follows by averaging the Laplacian $4|F'|^2$. Hence $H(r)\le(1-r)^{-C_3b^2}$ after increasing $C_3$ if needed. The right side is a supersolution starting at one with positive derivative, while $H'(0)=0$. Integrating the inequality for $(rH')'$ gives the comparison up to any first crossing.

At height $t$ we therefore have $|\Psi'(e^tu)|\le t^{-1/4}$ off a set of angles $|u|=1$ of measure $O(t^{b/4-C_3 b^2})$. Fix $b$ with positive exponent. Require this estimate at each height $t/2^j$, $j\ge0$, losing at most a constant times the same power of $t$. Distortion on each intervening segment bounds the radial distance to the landing point by $C t^{3/4}$. Two retained angles within $t/10$ of each other thus land within $C t^{3/4}$ of one another by distortion at height $t$. Partition into $O(1/t)$ such arcs and take $t=s^{3/2}$. The claimed covering follows by the radial description of harmonic measure.

Now put $W_r(z)=r^{-2}\mu_D(B(z,r))$. Always $\int W_r\,dm\le1$. If $r<D^{-1}$, the support has area at most $D r^2\le r$ in normalized units. Otherwise use $s=r^{1/4}$ in the covering and enlarge the disks by $O(s)$. By (4) the enlarged set carries all but $O(s^\eta+(\log D)/(D s^2))=O(r^{\eta'})$ of $\mu_D$ for some $\eta'>0$. One can test with the indicator of the $s$-neighborhood of the original covering convolved with a smooth probability supported in a disk of radius $s/2$. Its Laplacian is bounded by $C s^{-2}$. Another enlargement by $r$ has area $O(s^{1/2})$. The integral of $W_r$ outside this last set is $O(r^{\eta'})$. Cauchy–Schwarz on the set and on its complement in $|z|\le4$ gives $\int W_r^{1/2}\,dm\le C r^{\eta''}$ for some $\eta''>0$, in both cases. Summing at dyadic scales proves (5).

## 3. Sampling the poles

We give the required probability estimates for $p_D=n/D$ in a fixed compact subinterval of $(0,1)$. First, at each fixed interior point of §1 the $u_i$ are uniformly bounded for all large $m$, and their empirical law converges to that of $U=1/(z-X)$ for $X\sim\mu$. It has mean zero because $S=O_z(1)$. It is nonconstant since $\mu$ is nonatomic and $x\mapsto1/(z-x)$ is injective. Nonatomicity follows for instance from continuity of its log potential $G$.

Let $\Sigma_z$ denote the real two-dimensional covariance of $U$. Then
$$
               S_A/\sqrt D\ \Longrightarrow\
                         \sqrt{p(1-p)}\,Y_z,                       \tag{7}
$$
where $Y_z$ is a centered real two-dimensional Gaussian of covariance $\Sigma_z$. Here are details. Take independent Bernoulli variables of parameter $p_D$ conditioned to have sum $n$. In a fixed real projection write $v_i$ for the projected values centered by their empirical mean. With $\chi$ the characteristic function of a centered Bernoulli, the conditional characteristic function at $\xi$ of the centered scaled sum is
$$
       \frac{\int_{-\pi}^{\pi}\prod_i\chi(t+\xi v_i/\sqrt D)\,dt}
            {\int_{-\pi}^{\pi}\chi(t)^D\,dt}
$$
by Fourier inversion of the count. Put $t=y/\sqrt D$. On compact $y$ sets the Taylor expansion of the log gives the exponent $-p(1-p)(y^2+\xi^2\lim D^{-1}\sum v_i^2)/2$ in the numerator. The tails have a Gaussian majorant since $|\chi(t)|^2=1-4p_D(1-p_D)\sin^2(t/2)$ and the $v_i$ are uniformly bounded. The mean removed contributes $O_z(D^{-1/2})$. This proves (7).

Second, uniformly for $|z|\le4$ off the poles, any $w\in\mathbb C$ and $r\ge0$,
$$
             \mathbb P(|S_A-w|\le r)\le C(r+1)/\sqrt D .            \tag{8}
$$
Indeed take two disjoint separated disks of positive $\mu$-mass. For large $D$ they supply $cD$ disjoint pairs $(i,j)$ with $|u_i-u_j|=|x_i-x_j|/(|z-x_i||z-x_j|)\ge c'$ uniformly. In at least half the pairs a common real projection, horizontal or vertical, has separation $\ge c'/2$. Fix those pairs. With probability $1-O(1/D)$ at least $c''D$ of them have exactly one member selected. The mean count is of order $D$ and the variance is $O(D)$, since two disjoint pairs have joint selection probabilities differing from independence by $O(1/D)$ by the falling-factorial formula. Conditional on the counts per pair and the choices elsewhere, each split pair supplies an independent fair choice. Order each choice by the selected projection. In an interval of length $<c'/2$ the admissible sets of upper choices form an antichain. Its probability is at most $C/\sqrt D$, since a random maximal chain meets the antichain at most once and the largest binomial probability is $O(D^{-1/2})$. Cover the projected interval by $O(r+1)$ such intervals to prove (8).

## 4. Logarithms at exceptional pairs

The additive $D^{-1/2}$ in (8) prevents direct integration all the way to zero. In fact
$$
                 \mathbb E\int\log^-|S_A|\,dm=o(1).                 \tag{9}
$$
To prove this first choose $n-2$ of the indices uniformly, then choose the last two from the remaining pool of size $N=D-n+2\asymp D$. Condition on the first choices. We are adding $u_i+u_j$ to a fixed rational function of $z$. We will bound the integrated mean of the excess $(\log^-|S_A|-T)_+$ for large fixed $T>0$.

For each possible first index $i$ of the pair, set aside a closest partner $j_0$ giving the smallest modulus, with ties broken deterministically. For all other partners we have
$$
                 |S_A|\ge\tfrac12|u_j-u_{j_0}|
                                    \ge |x_j-x_{j_0}|/72 .
$$
The mean excess for these choices vanishes uniformly as first $D\to\infty$ and then $T\to\infty$. Indeed for $\delta=72 e^{-T}$ we need only bound, uniformly in $l$,
$$
     \frac1D\sum_{j\ne l}\log^+\frac{\delta}{|x_j-x_l|}
       =\int\log\max(\delta,|x-x_l|)\,d\mu_D(x)
                           -\frac{\log\delta+\log|P_m'(x_l)|}{D}.
$$
The derivative term is bounded below before subtraction by (6). For fixed $\delta$ the integral converges uniformly in the center in $M$ to that for $\mu$ by compactness. These latter continuous functions decrease uniformly to $G|_M=0$ as $\delta\downarrow0$ by monotone compact convergence.

For the set-aside partners, except for the single closest **unordered** pair overall, the modulus is at least half the minimum separation $\Delta_z$ of distinct unordered pair sums. We claim
$$
                         \int\log^-\Delta_z\,dm=O(\log D).
$$
A difference of two such sums, after canceling common terms, has denominator a product of at most four linear factors and numerator of bounded degree. At a remaining pole the numerator has modulus at least $D^{-C}$ by (6). Hence on the test disk the difference is bounded below by $D^{-C'}$ times the product of $\min(1,|z-y|)$ over the numerator zeros $y$. This follows by normalizing each linear factor by its value at the chosen pole. Over all comparisons there are $O(D^4)$ zeros counted with multiplicities. The log of the reciprocal of the distance to the nearest one, cut off below at zero, has integral $O(\log D)$ by a union bound on disks. This gives the claim. Only $O(N)$ pairs were set aside, so the resulting cost is $O(\log D/N)$.

Finally partition the test disk into regions $E_{ij}$ according to the closest unordered pair. On its own region integrate the full negative log of $Q_A'/Q_A$ for that pair. The denominator is at most $6^n$, and the numerator has degree $n-1$ with leading coefficient $n$. Integrating the negative log of each linear factor on a centered disk of the same area gives cost at most $C n\, m(E_{ij})\log(16e/m(E_{ij}))$. By concavity the mean over the pairs costs $O(n\log D/N^2)=o(1)$. This finishes the excess estimate uniformly in the conditioning. For fixed $T$ the part truncated at $T$ tends to zero by (8) at $r=1$, proving (9).

## 5. The common term and the exact log ratio

Let
$$
      H_D(z)=\sqrt D+|S(z)|,\qquad
      R_A=\log|S_A|-\log H_D,\qquad
      X_A=|S_A-p_D S|/\sqrt D .
$$
By the variance formula for a fixed-size random subset and (5),
$$
        \int\mathbb E X_A\,dm\le
           C\int\left(D^{-1}\sum_i|u_i|^2\right)^{1/2}dm\le C .
$$
Thus $\log(1+X_A)$ has uniformly bounded second moment. It controls $R_A^+$ directly. Also
$$
       H_D\le C\big(|S_A|+\sqrt D(1+X_A)\big),
       \qquad
       R_A^-\le C'+\log(1+X_A)+\log^+(\sqrt D/|S_A|).
$$
The last term is uniformly integrable. Indeed integrate (8) at $r=e^{-t}\sqrt D$ for $T<t<\log\sqrt D$ to get an excess bound $O(e^{-T}+D^{-1/2}\log D)$ on this range. Beyond it use (9). This proves uniform integrability of $R_A$, and likewise of $R_B$. Since their difference is the log in (3), this proves (3) and (1). In particular the logarithmic limit is insensitive to rare subcollections with a nearly exact cancellation.

For the critical-point-only statement (2), the same bounds and (7) give, for some finite constant $C_M$ independent of $p$,
$$
    \int\mathbb E R_A\,dm
       =(16-a)\log p+\tfrac a2\log(p(1-p))+C_M+o(1).                 \tag{10}
$$
Indeed the limiting log in the exterior is $\log p$, while in the interior it has law $\log |Y_z|+\tfrac12\log(p(1-p))$. Apply bounded continuous truncations to the log on the compactified half-line before using dominated convergence, then remove them by uniform integrability. The term $C_M$ is the integral of $\mathbb E\log|Y_z|$ over $M$. The variance need not have a positive lower bound uniform at the boundary for this step.

Since $\mathbb E J(Q_A)=p_D J(P_m)$, disk integration and (10) give
$$
      T_n=p_D J(P_m)+C_D-a\log\frac p{1-p}+o(1),                   \tag{11}
$$
where $C_D=2\int\log H_D\,dm-32\log D+32(\log4-1/2)+2 C_M$ is independent of $p$. For $n=D/8,D/4,D/2$, the weights $2,-3,1$ cancel both the constant and the linear term exactly. The remaining coefficient is $2\log 7-3\log3=\log(49/27)$, proving (2).

The function of the sampling fraction in (11) is determined on the entire open interval after removing a common affine function. Nothing here continues it to a fixed subset size, where the critical points could be summed by elementary formulas. The limiting formula becomes singular at both endpoints.

## 6. Even a single deletion

At the endpoint one can recover the leading term with a separate argument. Remove just one uniformly chosen root $x_i$ and write $Q_i=P_m/(z-x_i)$. For **every fixed** integer $k\ge1$,
$$
      \boxed{\quad
           \frac{J(Q_i)-J(Q_i^{(k)})}{2k\log D}
                       \longrightarrow a\quad\text{in }L^1(i).
            \quad}                                                  \tag{12}
$$
This gives a different way to avoid an auxiliary polynomial in the [small-order calculation](DerivativeArc.md). The exceptional event here has probability $O(1/D)$ at a fixed test point, too large for the last estimate in §4 by itself.

Put $B_i=Q_i^{(k)}/k!$ and $R_i=B_i/Q_i$. The identity
$$
       R_i(z)=\sum_{j=0}^k(-u_i)^j
                   \frac{P_m^{(k-j)}(z)}{(k-j)!\,P_m(z)}
$$
holds by differentiation and has leading coefficient $(-1)^k$ in $u_i$. For each $z$, set aside the closest index to each of the $k$ roots of this polynomial in $u$, with any measurable tie rule. For all remaining indices $\log^-|R_i|$ is bounded by a sum of $k$ terms of the form $\log^+(72/|x_i-x_l|)$, by the same argument as in §4. Their mean is bounded uniformly by (6) and the product formula for $P_m'(x_l)$. Denote by $E_i$ the set where index $i$ has been set aside. Then $\sum_i m(E_i)\le16k$.

The zeros of $B_i$ are uniformly nonconcentrated in the following sense. For each $\epsilon>0$ there is $r>0$ such that every disk of radius $r$ contains at most $\epsilon D$ zeros for all sufficiently large $D$ and all $i$. Otherwise there is a subsequence with an atom in a weak limit $\rho$ of the zero measures weighted by $1/D$, using the common root bound. In the exterior, $D^{-1}\log|B_i|\to G$ locally uniformly. In fact $R_i/D^k\to L^k/k!$ locally uniformly there by differentiating the exterior leading term, with the factor $(z-x_i)^{-1}$ and its derivatives bounded on compact sets. Hence there are no exterior atoms and the log potential of $\rho$ is $G$ in the exterior, as the leading coefficient contributes $o(1)$. Upper semicontinuity makes the potential at least zero on $\partial M$, excluding atoms there.

On any disk compactly inside $M$, the $Q_i$ are locally bounded by the maximum principle, using a surrounding circle separated from $x_i$ after taking $x_i\to x$. The bound on the surrounding circle follows from $|P_m|\le2$ there. Pass to a convergent subsequence. There is an attracting subdisk by exceptional nullity, and after passing to a fixed residue modulo its period the limit of $(z-x_i)Q_i$ satisfies a periodic point equation there. This limit cannot be a polynomial, since $f_z^l(h(z))=h(z)$ has no polynomial solution $h$ for $l>0$, by degrees. Thus the limiting $Q_i$ has nonzero $k$th derivative as an analytic function. The zeros of that derivative on smaller disks are locally bounded in number under convergence of the derivatives, by taking circles free of limiting zeros. This excludes every interior atom.

Now put $s_i=m(E_i)$. The integral of $\log^- |R_i|$ on $E_i$ is bounded by
$$
        C_r D s_i+C\epsilon D\,s_i\log(16e/s_i).
$$
Indeed the denominator and all factors down to scale $r$ cost only the first bound. Below scale $r$ the integral of the number of numerator zeros within distance $t$ over $E_i$ is at most $\min(\epsilon D s_i, D t^2)$ in normalized units. Integrate $dt/t$ to get the claim, taking $r<1$. Averaging over $i$ gives $O_{r,k}(1)+O_k(\epsilon\log D)$ by concavity. Let $\epsilon\downarrow0$ after dividing by $\log D$ and passing to the upper limit. This proves that the integrated mean negative log is $o(\log D)$.

For the positive log note that $|R_i|\le(\sum_j |u_j|)^k$ by the elementary symmetric expansion. The sum divided by $D$ has uniformly bounded integral, so $\log^+|R_i|/(k\log D)$ is uniformly integrable. At fixed points of the exterior it tends to one, and at the interior points used in §1 it tends to zero uniformly in $i$, by local boundedness of all derivatives and the lower bound on $|P_m(z)|$. Disk integration as in §1, with leading coefficient $\binom{D-1}k$ and degree change $k$, proves (12).

For $k=1$ the integer polynomial of all these critical points has a compact formula. With $N(z)=z-P_m(z)/P_m'(z)$ the Newton map,
$$
            \mathcal C_{D-1}(z)
                 =P_m'(z)^D\,P_m(N(z))/P_m(z)^2.
$$
Indeed $Q_i'(z) = P_m'(z)\,(N(z)-x_i)/(z-x_i)^2$. Thus the right side is understood by polynomial cancellation. In particular (12) expresses the same coefficient as a difference of $J(P_m)$ and a normalized sum over the additional preimages of the centers under their own Newton map. It does not justify omitting the deletion in (12).

## 7. Eight ordinary critical-point sums with a linear total root count

The averaging in (2) is avoidable if one permits convergence in $L^1$ as in (1). Uniformly partition the list into four labeled blocks $I,H,K,L$ of sizes $D/8,D/8,D/8,5D/8$. Set
$$
       A=I\cup H,\qquad B=I\cup K,\qquad U=I\cup H\cup K,\qquad
       W(E)=J(Q_{E^c}')-J(Q_E').
$$
Then
$$
 \boxed{\quad
      W(A)+W(B)-W(I)-W(U)
                  \longrightarrow 2a\log(35/27)
                         \quad\text{in }L^1 .
       \quad}                                                       \tag{13}
$$
Indeed $V(E)-V(E^c)=2J(Q_E)-J(P_m)+W(E)$. Combine (1) for these four choices, which are marginally uniform. Every original center cancels, since $\mathbf1_A+\mathbf1_B=\mathbf1_I+\mathbf1_U$. The four odds are $1/3,1/3,1/7,3/5$. No independence between the four tests is required. Each of the four differences uses $D-2$ critical points with multiplicities.

Equivalently, form the rational function
$$
       Z=\frac{Q_A' Q_B' Q_{I^c}' Q_{U^c}'}
                {Q_{A^c}' Q_{B^c}' Q_I' Q_U'}.
$$
The identity of indicators cancels all factors from logarithmic differentiation. In particular with $i,h,k,l$ the sums of simple poles on $I,H,K,L$ respectively we have
$$
              Z-1=\frac{h k(l-i)S}{(k+l)(h+l)i(i+h+k)} .
$$
This is the identity $(i+h)(i+k)=i(i+h+k)+hk$ applied at $i$ and $l$. It exhibits the full sum $S$ as a factor of the departure from one. By (3), $\log|Z|$ converges in $L^1$ on the test disk times the partition space to zero on $M$ and to $\log(35/27)$ outside. This gives a short expression for the step being integrated. Its contribution still depends on exactly how much area is on either side.
