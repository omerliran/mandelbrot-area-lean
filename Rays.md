# Satellite tests at the radial endpoint

Informal proof for review, December 28, 2026. We show that the derivative-free part of [Beta](Beta.md) has divergent Dirichlet energy at the critical mark, both in sectors and in measure on shrinking angular intervals. The argument uses a simple parabolic passage only at one **fixed primitive parent**. No estimates uniform in the petal geometry of high-period satellites are needed.

## 1. Claim

Write $f_c(z)=z^2+c$, $W=1/x$, $c=\Psi(W)$, $C=xc$, $v=e^{-t}$. Put
$$
 Y_t(c)=\psi_c(e^t W),\qquad
 F_t(x)=e^{-t}xY_t(c),\qquad R_t(x)=C/\sqrt{B(x,e^{-t})}.
$$
Use the ordinary parameter and dynamical exterior maps, so $\psi_c(W)=c$ and $\psi_c(W^2)=f_c(c)$. The dynamical map is holomorphic and univalent above log height $\log|W|/2$. By the divided difference in [Beta](Beta.md) §5,
$$
 R_t(x)^2=\frac{(1-e^tx)c^2}{c^2-(Y_t(c)-c)}.                       \tag{1}
$$
At $x=e^{-t}$ take the removable value. The square root is fixed by $R_t(0)=1$. These are functions in $x$, with $x=z^2$ in the earlier time convention.

For each $0<\eta\le1$, **uniformly as $t\to0$ in $\Re t\ge\eta|t|>0$**, both $H_t=F_t$ and $H_t=R_t$ satisfy
$$
 \lim\int_{\mathbb D}|H_t'|^2\,\frac{dA}{\pi}
 =\lim\sum_{n\ge2}(n-1)|[x^n]H_t|^2=+\infty .                     \tag{2}
$$
Nevertheless $F_t\to C$ and $R_t\to\sqrt{1-x}$ locally uniformly with all derivatives. Indeed the exterior charts extend past each marked point for fixed $|x|<1$, with the normalizations at zero as in [Beta](Beta.md). Thus the two signed energies tend to $-\infty$, though their endpoint values are $|M|/\pi$ and $3/\pi$ respectively. In particular no ordinary radial passage of the signed energy of the angular interpolation $F_t$ to $v=1$ is valid. Returning to $z$ doubles the Dirichlet integral.

The integrals are finite at each fixed $\Re t>0$. On a sufficiently thin annulus at the unit circle the point with log height $\log|W|+\Re t$ is uniformly above the critical level. The corresponding inverse and its partial derivatives in $c,W$ are bounded by joint holomorphy and compactness, including the limiting parameters on $\partial M$. For (1) the denominator stays away from zero there, since a limiting $f_c(c)$ has escape rate zero whereas the other mark has rate $\Re t>0$. The numerator stays away from zero there as well, by $0\in\operatorname{int}M$ and $|e^t|>1$. The $x$ derivatives are consequently bounded by a fixed multiple of $1+|C'(x)|$. The latter is square integrable by the exterior area theorem. The remaining part of the disk is compact.

## 2. One simple parent and a uniform return gap

Fix any primitive component $U$ of period $p>1$ with root $b$. One may take the [real period-three primitive root](https://arxiv.org/pdf/math/9905169#page=27) $b=-7/4$. Let $g_U$ be the inverse multiplier of $U$ and
$$
 a_q=g_U(e^{2\pi i/q}),\qquad Q=Q_q=2^{pq},\qquad q=2,3,\ldots .
$$
The parameter $a_q$ is the root of the satellite of period $pq$, with a parabolic orbit of exact period $p$. Pick either characteristic parameter ray $\omega_q$ at $a_q$, using unit complex numbers for angle labels. Then
$$
 a_q\to b,\quad \omega_q^Q=\omega_q,\quad
 \omega_q\ne\omega_{q'}\ (q\ne q'),\qquad |1-\omega_q^{-1}|\ge m>0 . \tag{3}
$$
These are the usual boundary multiplier and characteristic ray facts, see Schleicher's [Corollary 5.4](https://arxiv.org/pdf/math/9711213#page=28) and [ray theorem](https://arxiv.org/pdf/math/9711213#page=2), together with [Milnor's satellite and primitive descriptions](https://arxiv.org/pdf/math/9905169#page=27). In particular the parent cycle at multiplier different from one cannot have dropped period since a collision of periodic points would give multiplier one for its $p$th iterate. The $q$th root multiplier gives ray period $pq$. For the last bound both rays lie in the parent wake, a fixed closed angular subarc missing angle zero. Indeed the characteristic rays at $b$ separate the component from the zero ray. The rest of its boundary, and rays landing there, stay between them. No continuity of $\Psi$ on the whole closed exterior is assumed.

There are $\delta\in(0,1]$ and $q_0$ depending only on this parent such that
$$
                       |f_{a_q}^{pq}(0)|\ge\delta
                       \qquad(q\ge q_0).                            \tag{4}
$$
Here are the passage details. Write $T_c=f_c^p$. At any chosen point of the primitive parabolic cycle the usual local parameter $c=\mathfrak c(r^2)$ puts $T_c$ in the form
$$
 u\longmapsto u+(u^2+r^2)(1+O(|u|+|r|^2)),
$$
with fixed points $\pm ir$. This is [RationalTurns §6, (9)](RationalTurns.md#6-local-passage-and-normalization), using [the simple parabolic unfolding for quadratics](https://arxiv.org/pdf/math/9905169#page=24). Take the point to which $T_b^j(0)$ converges. The critical point belongs to its attracting basin, since the parabolic cycle attracts the unique finite critical orbit. At $a_q$ choose the sign $r_q$ for which $+ir_q$ represents the continued parent cycle. Its multiplier is
$$
                   1+2ir_q+O(r_q^2)=e^{2\pi i/q}.
$$
In particular $r_q=\pi/q+O(q^{-2})$ and $\sigma_q=q-\pi/r_q$ stays in a fixed complex disk. In fact $\sigma_q$ converges, by analytic inversion of the multiplier as a function of $r$ near zero. Only boundedness is needed.

Let $A,B_{\rm out}$ be the attracting and repelling Fatou coordinates for $T_b$ in that same normalization. For $x_0$ in a small closed disk about $0$ and $|\sigma|\le S$ containing all $\sigma_q$, choose a fixed integer $L$ large enough that
$$
                 A(x_0)+\sigma-L
$$
is in the univalent outgoing chart. This follows directly from its form $B_{\rm out}=W_0-\kappa\log(-W_0)+O(1/|\Re W_0|)$ on a far left half-plane in $W_0=-1/u$. On $|W_0+L|=L/2$ the difference from $W_0$ is $O(\log L)$, while the desired target differs from $-L$ by $O(1)$, so Rouché applies. With $N=q-L$ one has exactly $r_q=\pi/(N-(\sigma_q-L))$. By [RationalTurns (10)](RationalTurns.md#6-local-passage-and-normalization),
$$
 T_{a_q}^{q-L}(x_0)
   =B_{\rm out}^{-1}\big(A(x_0)+\sigma_q-L\big)+o(1).
$$
The error is uniform on the closed disk by the local statement and compactness of the phase set. The passage requires a simple inverse on the outgoing side only. There is no requirement that $A'(0)$ be nonzero. Applying the fixed remaining $L$ iterates gives constants $r_0>0$ and $M_0\ge1$ with
$$
             \sup_{|z|\le r_0}|T_{a_q}^q(z)|\le M_0
$$
for all sufficiently large $q$.

For $H=T_{a_q}^q$ one has $H'(0)=0$. By Cauchy's coefficient bounds,
$$
       |H(z)-H(0)|\le 2M_0|z|^2/r_0^2\qquad (|z|\le r_0/2).
$$
Take $r_*=\min(1,r_0/2,r_0^2/(8M_0))$. If $|H(0)|\le r_*/2$ then $H$ carries the disk of radius $r_*$ strictly inside itself, into the disk of radius $3r_*/4$. This gives an attracting periodic point of $f_{a_q}$, impossible since its parabolic orbit already attracts the only finite critical orbit. Thus (4) holds with $\delta=r_*/2$.


## 3. Two tests on each direction

Fix $q\ge q_0$ and set
$$
 \omega=\omega_q,\quad x(\lambda)=\omega^{-1}e^{-\lambda t},
 \quad c_\lambda=\Psi(\omega e^{\lambda t}),\quad
 D_\lambda=Y_t(c_\lambda)-c_\lambda .
$$
The endpoint choices will be $\lambda_0=(Q-1)^{-1}$ and a constant $K>1$ independent of $q$. For either fixed positive $\lambda$, $c_\lambda\to a_q$ uniformly in the stated sector. Indeed rational ray landing gives this for positive real $t$, and the bounded holomorphic functions $\zeta\mapsto\Psi(\omega e^{h\zeta})$, $h\downarrow0$, converge locally uniformly on $\Re\zeta>0$ by Montel and the identity theorem. Their local bounds follow from the elementary escape bound below.

The first test is exact before passage to the limit. Since $(\omega e^{\lambda_0t})^Q=\omega e^{(\lambda_0+1)t}$ one has
$$
 Y_t(c_{\lambda_0})=f_{c_{\lambda_0}}^{pq}(c_{\lambda_0}),\qquad
 D_{\lambda_0}=\big(f_{c_{\lambda_0}}^{pq}(0)\big)^2 .               \tag{5}
$$
For the second equality use $c_\lambda=f_{c_\lambda}(0)$ and commute the iterates. Thus $|D_{\lambda_0}|\ge \nu=\delta^2/2$ for all sufficiently small $|t|$ at this $q$.

At the other endpoint, $|D_K|\le16/(\eta K)$ for $(2K+2)|t|<1$. For a verification put $s=Kt$ and consider $\zeta\mapsto\psi_{c_K}(\omega e^\zeta)$ along $[s,s+t]$. Each disk of radius $\Re s/4$ about the segment is above the critical height $\Re s/2$ and below height one. The map is bounded by $4$ there. Indeed $\log|W|\le1$ implies $|c|\le4$ since for $|c|>4$ the critical value and all later iterates satisfy $|f_c(z)|\ge (3/4)|z|^2$ and $g_c(c)\ge\log(3|c|/4)>1$. For $|c|\le4$ the same inequality holds whenever $|z|\ge4$, giving $g_c(z)>1$ there. Cauchy's derivative estimate and integration along the segment prove the stated upper bound. The same argument gives $|c_\lambda|,|Y_t(c_\lambda)|\le4$ at both tests.

Here is one explicit common choice for the separation constants. Increase $q_0$ so that $|a_q|\ge 3|b|/4$, set $d=|b|/2$, reduce $m$ in (3) to at most one and choose $K>1$ so large that
$$
 E=\frac{16}{\eta K}\le\min\left(\frac\nu4,\frac{d^2}2,
                                    \frac{m\nu d^2}{2304}\right).
$$
At fixed $q$ we can require $|c_\lambda|\ge d$ at both tests by taking $|t|$ sufficiently small. One has
$$
 F_t(x(\lambda))=\omega^{-1}(a_q+D_\lambda)+o(1).
$$
Thus $|F_t(x(\lambda_0))-F_t(x(K))|\ge\nu/2$.

For $R_t$ write $U=1-\omega^{-1}$ and $U_\lambda=1-e^t x(\lambda)$. By (1),
$$
                R_t(x(\lambda))^2-U_\lambda
                    =\frac{U_\lambda D_\lambda}{c_\lambda^2-D_\lambda}.
$$
At $\lambda_0$ the denominator has modulus at most $24$ and $|U_{\lambda_0}|\ge m/2$. Since $U_\lambda\to U$, the distance of the square from $U$ is at least $m\nu/96$ for small $|t|$. At $K$ the denominator has modulus at least $d^2/2$ and $|U_K|\le3$, so the distance to $U$ is at most $6E/d^2+o(1)\le m\nu/192$ for small $|t|$. This also gives $|R_t(x(K))|\le2$. If $|R_t(x(\lambda_0))|\ge3$ we already have a difference at least one. Otherwise divide the difference of squares by a sum of modulus at most five. For both choices $H_t$ we have proved
$$
        |H_t(x(\lambda_0))-H_t(x(K))|\ge\epsilon,\qquad
                       \epsilon=m\nu/960 .                          \tag{6}
$$
The constants here are independent of $q$. The permitted upper threshold for $|t|$ can depend arbitrarily on $q$.

## 4. Energy across the long segment

Use the logarithmic variable $u$ and the map
$$
 x=\omega^{-1}\exp(-t e^u),\qquad
 I_q=[-\log(Q-1),\log K],\qquad h=\eta/4.
$$
On the $h$-neighborhood of $I_q$ it is conformal with image inside the disk, for all sufficiently small $|t|$. Indeed $\Re(te^u)>0$ and $|te^u|\le|t|Ke^h<1$ there, with $|\Im u|<h$. Write $\Omega_q(t)$ for this image and $J(u)=H_t(\omega^{-1}\exp(-te^u))$. Submean on the radius $h$ disks centered on $I_q$ and integration over their centers give
$$
 \int_{I_q}|J'(u)|^2\,du
   \le \frac{2}{h}\int_{\Omega_q(t)} |H_t'(x)|^2\,\frac{dA(x)}{\pi}.
$$
Each point belongs to disks with centers in an interval of length at most $2h$, and the change of variables preserves Dirichlet energy. By Cauchy–Schwarz on the real segment and (6),
$$
 \int_{\Omega_q(t)} |H_t'|^2\,\frac{dA}{\pi}
   \ge \frac{h\epsilon^2}{2\log(K(Q-1))}
   \ge \frac{h\epsilon^2}{2(\log K+p\log2)}\,\frac1q .              \tag{7}
$$
For any **fixed finite** set of $q$ these regions are disjoint when $|t|$ is sufficiently small, being within $O(K|t|)$ of their respective distinct points $\omega_q^{-1}$. Summing (7), taking the lower limit, and only then increasing the finite set proves divergence by the harmonic series. No density or uniform rate of landing enters this step. Parseval gives
$$
 \sum_{n\ge2}(n-1)|[x^n]H_t|^2
 \ \ge\ \tfrac12\left(\int_{\mathbb D}|H_t'|^2\,\frac{dA}{\pi}
                       -|[x]H_t|^2\right).
$$
The subtracted term stays bounded by local uniform convergence. This proves (2).


## 5. Angular limits in measure

The same phenomenon persists on the circle of marks in [Marks](Marks.md). Set
$$
 \mathcal E_h(f)=\int_{|x|<e^{-h}}|f'(x)|^2\,\frac{dA(x)}\pi
        =\sum_{n\ge1}n e^{-2hn}|[x^n]f|^2 .
$$
Here $h\ge0$ and the value $+\infty$ is allowed. Fix $b_0>0$. As $T\downarrow0$ and $0\le h=o(T)$, for every fixed finite $N$,
$$
 \boxed{\ \sup_{0\le \xi\le b_0}
  \left|\left\{y\in[-b_0,b_0]:
      \min\big(\mathcal E_h(F_{T(\xi+iy)}),
                      \mathcal E_h(R_{T(\xi+iy)})\big)\le N
     \right\}\right|\ \longrightarrow0.\ }                        \tag{8}
$$
Vertical bars around a set of real numbers denote its length. In particular both energies diverge in measure for the **purely imaginary** displacement $t=iTy$. The mean of their minimum tends to infinity even on arbitrary measurable subsets of $[-b_0,b_0]$ of length at least a prescribed positive number. This follows by letting $N$ increase after using (8). All these assertions hold with $n$ replaced by $n-1$ in the definition of the energy, by the last estimate of §4. For $F$ this occurs despite integrability over the full circle proved in Marks (1).

To prove (8) let $L=b_0+1$ and fix $q$. Use the **same** parameter for a whole range of displacements,
$$
 x_0=\omega^{-1} e^{-LT/(Q-1)},\qquad
 g(\lambda)=F_{T\lambda}(x_0)-C(x_0).
$$
For small $T$, $|g|\le8$ throughout the right half-plane. Indeed $F_{T\lambda}$ as a function of $v=e^{-T\lambda}$ is analytic for $|v|\le1$ at this $x_0$, with modulus at most four on the circle by §3. The exponential normalization is relevant here. By (5) for the real displacement $LT$, $|g(L)|\ge\nu/2$ when $T$ is sufficiently small at that $q$.

The Poisson inequality for the bounded analytic function $g/8$ on $\Re\lambda>\xi$, at $L$, gives
$$
 \frac1\pi\int_{\mathbb R}
   \frac{L-\xi}{(L-\xi)^2+y^2}
   \log\frac8{|g(\xi+iy)|}\,dy
     \le\log\frac8{|g(L)|}\le\log\frac{16}\nu.
$$
This is also immediate by sending the disk center to $L$, using the circle submean bound for $\log|g/8|$, then Fatou's lemma for its negative. For each prescribed $\gamma>0$ there is therefore a number $\rho\in(0,1)$, independent of $q,T,\xi$, such that
$$
   |\{y\in[-b_0,b_0]: |g(\xi+iy)|<2\rho\}|\le\gamma .
$$
Indeed the Poisson density on this interval is at least $1/(\pi(L^2+b_0^2))$. Outside this exceptional set the difference $Y_{T(\xi+iy)}(c)-c$ at $x_0$ has modulus at least $\rho$ for all sufficiently small $T$, by the boundedness of both terms and $e^{-T(\xi+iy)}\to1$.

At $x_1=\omega^{-1}e^{-KT}$ the same difference has modulus at most $16\sqrt2 b_0/K$ by the Cauchy estimate of §3, since the log height along the segment is at least $KT$. Choose $K>L$ so large that this bound meets the conditions on $E$ in §3 with $\rho$ replacing $\nu$. Both parameters approach $a_q$. The argument of (6) now gives separation at $x_0,x_1$ of at least $m\rho/960$ for both functions, outside the same exceptional set. Use §4 with the real scale $LT$ and far-end multiplier $K/L$. The regions for these tests are included in $|x|<e^{-h}$ for small enough $T$ for each fixed $q$, since their log heights are bounded below by a positive constant times $T/(Q-1)$. Each good index contributes at least $c_\rho/q$ to **both** energies, with $c_\rho>0$ independent of $q$.

Take a finite set of indices with $S=\sum_q1/q>2N/c_\rho$. For sufficiently small $T$ the estimates hold for this whole set and the regions are disjoint. The sum of $1/q$ over bad indices at $y$ has integral at most $\gamma S$. The set where this sum is at least $S/2$ thus has length at most $2\gamma$. Elsewhere both energies exceed $N$. This proves (8), since $\gamma$ is arbitrary.

## 6. A necessary condition for simultaneous limits

The sector divergence (2) also applies to $\mathcal E_h$ if $h=o(|t|)$ by the same disjoint-region argument. There is a further restriction even without a sector. Suppose $h\downarrow0$, $t\to0$ in $\Re t\ge0$ and $|t|\ge\delta_0 h$ for a fixed $\delta_0>0$. For $H=F,R$ one has
$$
 \liminf \mathcal E_h(H_t)>\mathcal E_0(H_0),\qquad
                 F_0=C,\quad R_0=\sqrt{1-x}.                       \tag{9}
$$

Use just one fixed satellite $q\ge q_0$. Put $s=K_0|t|$, with $K_0>4/\delta_0+2$, and $W=\omega e^s$. At $c=\Psi(W)$ consider
$$
          d_s(u)=\psi_c(W e^{su})-c,\qquad \Re u>-1/2 .
$$
On each compact set these functions are bounded by eight for small $s$. They are injective on each fixed bounded subdomain for small $s$ by univalence and the period $2\pi i/s$. Any subsequential local uniform limit has value zero at $u=0$, and nonzero value at $u=Q-1$ by (5), applied to displacement $(Q-1)s$. Thus each such limit is univalent by Hurwitz. Consequently on the compact right semicircle $|u|=1/K_0$ the modulus of $d_s(u)$ stays bounded away from zero. This applies to $u=t/s$, including at pure imaginary displacements.

Use the far point at height $Ks$ with $K>1$ sufficiently large. As in §3 the displacement there is at most $16/(K K_0)$. The same comparison as (6) gives positive separation between the two tests for both functions. The log strip of §4 over $[0,\log K]$ with scale $s$ and width $1/4$ is inside the cutoff, since throughout it the log heights are at least $s e^{-1/4}\cos(1/4)>h$. Its contribution is bounded below by a fixed positive number, and the region shrinks to a boundary point. Local uniform convergence gives the energy of $H_0$ on each fixed compact subdisk disjoint from that region. Increasing those subdisks proves (9). For the signed sum one must also track the unweighted norm. The strict gap persists for the sum weighted by $n-1$ since the finite coefficients converge and the two weights are comparable on the tails.

For comparison a sufficient condition for convergence of both signed sums is $|t|=o(h^{3/2})$. On $|x|=e^{-h/2}$, §3 bounds $|Y_t(c)-c|$ by a constant times $|t|/h$. Here $|c|$ is bounded below since $0$ is interior to $M$. In (1) the factor $(1-e^t x)/(1-x)$ differs from one by $O(|t|/h)$, as does $c^2/(c^2-(Y_t-c))$. By continuity from $t=0$, $R_t/\sqrt{1-x}=1+O(|t|/h)$ there. Hence $|H_t-H_0|=O(|t|/h)$ on this circle for both choices. The inequality $\sup_{n\ge1} n e^{-hn}\le 1/h$ gives
$$
              \mathcal E_h(H_t-H_0)=O(|t|^2/h^3).
$$
This proves the stated convergence by the triangle inequality and finiteness of the endpoint energies. The two conditions leave a range of scales undecided. Taking such a coupled limit does not by itself give an independent value for $\mathcal A(C)$.
