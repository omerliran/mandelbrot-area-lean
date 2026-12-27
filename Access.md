# No signed planar measure for the exterior observable

Informal supplement to [BoundaryMeasure](BoundaryMeasure.md), December 27, 2026. We strengthen the result to exclude cancellation, even at finite amplitude.

**Theorem.** For every sufficiently large finite $t$, there is no compactly supported finite complex measure $\nu_t$ on the plane such that
$$
 \log(1+\|(z-A_t)^{-1}i_t\|^2)
                    =\int\frac{d\nu_t(w)}{|z-w|^2}
$$
near infinity, for the balanced transfer $t\mathbf1_M$. This holds with no prior bound on the variation of any of the measures.

We keep the notation of [BoundaryMeasure](BoundaryMeasure.md). Two features let us dispense with a variation bound. First the reciprocal kernel rules out orthogonal subspaces invariant under $Z^*$. Second the contact argument applies to a local resolvent even without a representing measure. We use two pairs of parameter rays to test the determinant before passing to the large amplitude limit.

## 1. An irreducibility property of the squared kernel

If $E,F\subset\mathcal H$ are closed, $Z^*$-invariant and orthogonal, then one is zero. Indeed for $X\subset D_R\setminus M$ at positive distance from $M$, let $\mathcal A_X$ be the bounded map of bounded operators into themselves given by
$$
 \mathcal A_X(B)=2\int_X(Z-\xi)^{-1}B(Z-\xi)^{-*}\,dm(\xi).
$$
For every $\xi\notin M$, the adjoint resolvent preserves $E,F$ by analytic continuation from infinity, since $M$ is full. Thus $P_E BP_F=0$ implies $P_E\mathcal A_X(B)P_F=0$. In particular $B_X=\exp(-\mathcal A_X)(I)$ has zero such block.

For any bounded $B$ its kernel is $\langle BK_w,K_z\rangle$, where $K_z=K(\cdot,z)$. Passing to kernels in the norm convergent exponential shows that $B_X$ has kernel
$$
         \frac1{(R^2-z\bar w)^2}
       \exp\!\left(2\int_{D_R\setminus(M\cup X)}
          \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}\right).
$$
It is a positive contraction because this kernel and its difference from $K$ in the larger-minus-smaller order are positive. Exhaust $D_R\setminus M$ by such sets $X$. The operators converge weakly by boundedness and pointwise convergence on sections. The weak limit has kernel $(R^2-z\bar w)^{-2}$ and still has zero block from $F$ to $E$. Kernel multiplication by any polynomial in $z,\bar w$ preserves this property by invariance. Multiplying by $(R^2-z\bar w)^2$ gives the operator $v\mapsto\langle v,1\rangle 1$. Hence one of $E,F$ is orthogonal to $1$, and therefore to every polynomial. Polynomials are dense by the tensor quotient description and polynomial density in each factor. This proves the assertion.

## 2. Local spectrum of the constant

Let $G$ be the closed invariant span of $1$ under $Z^*$ and $S=Z^*|_G$. We claim that
$$
       \bar c\in\sigma(S)\qquad
       \text{for every attracting component boundary point }c.         \tag{1}
$$
As in §1 the spectrum is contained in $\overline M$ (here the bar means complex conjugation). Suppose (1) fails and choose an open disk $U$ about $c$ whose conjugate closure misses $\sigma(S)$ and whose closure lies in $D_R$. Separate the points $X=U\setminus M$ from the rest of the exponential in (2) of [BoundaryMeasure](BoundaryMeasure.md). Call the kernel with just the rest $K_{\rm out}$. It is defined and positive also on $O\cup U$, and the sections
$$
                   e_z=K_{\rm out}(\cdot,z)|_O,\qquad z\in U
$$
belong to $\mathcal H$ and are anti-holomorphic there in norm. Indeed, on $O$ the kernel is dominated by $K$, so restriction of the space on $O\cup U$ maps contractively into $\mathcal H$. The diagonal bounds on compact subsets and anti-holomorphy on testing against sections give the norm assertion.

For $z\in U$ put
$$
     B(z)=2\int_X\frac{(S-\bar\xi)^{-1}}{z-\xi}\,dm(\xi),\qquad
     h_n(z)=\left\langle(\bar z-S)^{-n}\exp(B(z))1,e_z\right\rangle,
                                   \quad n\ge0 .
$$
The resolvents here are uniformly bounded. Hence $B$ is locally Hölder of each exponent less than one, with $\bar\partial B=2\mathbf1_X(S-\bar z)^{-1}$. All these operators on $G$ commute. The same chain rule as in [BoundaryMeasure](BoundaryMeasure.md) gives
$$
                  \bar\partial h_n=-(n+2\mathbf1_X)h_{n+1}.
$$

For $z\in U\cap O$, $h_0(z)=1$. To see this, first use $X_j=X\cap\{\operatorname{dist}(\xi,M)>1/j\}$ in the integral. On taking the adjoint of the exponential on the full space and applying it to $e_z$, one gets exactly the section with $X_j$ added back to the exponential of $K_{\rm out}$. This follows because the full-space resolvents of $Z$ multiply by the scalar resolvent functions, while their adjoints restrict on $G$ to those of $S$. Those sections converge in $\mathcal H$ to $K_z$ by the positive contraction argument of [BoundaryMeasure](BoundaryMeasure.md) §2. The operator integrals on $G$ converge in norm, so the limit pairing is $\langle 1,K_z\rangle=1$.

The Stokes argument of [BoundaryMeasure](BoundaryMeasure.md) §2 now gives $h_n(c)=0$ for all $n>0$ and $h_0(c)=1$. But $0$ lies in the unbounded component of the complement of the spectrum of $(\bar c-S)^{-1}$. Indeed $\bar c$ is outside $\sigma(S)$ on the boundary of the full compact conjugate of $M$. Polynomials without constant term in this inverse approximate the identity in operator norm by Runge approximation of the reciprocal near its spectrum and holomorphic calculus. This contradicts the pairings at $c$ and proves (1).

## 3. Two contour tests

Use the parameter rays of angles $9/56$ and $15/56$. They land together at a nonreal Misiurewicz parameter $r$, with exactly one further angle $11/56$. See [Schleicher, Rational parameter rays, §4](https://smf.emath.fr/system/files/filepdf/AST_2000__261__405_0.pdf#page=28). Take the parts of the two rays from $r$ to a fixed positive Green level, connected by the equipotential arc over the shorter angle interval. This gives a Jordan curve $\Gamma$ oriented positively. Take also the conjugate curve $\Lambda$ with positive orientation. They have disjoint closed interiors by the exterior coordinate and the distinct landing points. Both enclose a point of an attracting component boundary. For example the periodic angle $1/5$ in the first interval lands at a parabolic root, strictly inside $\Gamma$, by the rational parameter ray theorem.

Here are the elementary estimates we need on an approaching ray $z=z(u)$, $u=G_M(z)\downarrow0$ in the normalization $\Phi(z)=e^{u+2\pi i\theta}$. For some $\alpha>0$,
$$
  |z-r|\lesssim u^\alpha,\qquad d(z)=\operatorname{dist}(z,M)
                          \gtrsim u^2,\qquad |z'(u)|\lesssim 1/u.     \tag{2}
$$
The second follows by Koebe distortion and the quarter theorem applied to the inverse exterior map, using first a Möbius change at a point in $M^\circ$ to work in the disk. The last follows from Cauchy on the exterior.

For the first, let $k$ be the preperiod and $p$ the subsequent period of the angle. In the dynamical plane at $r$ the ray of angle $2^k\theta$ lands at the repelling periodic point $f_r^k(r)$ by the rational ray theorem. Write $a(c)$ for its holomorphic continuation near $r$.
 The periodic ray approaches $a(c)$ at a uniform power rate in its potential for the small potentials used below. Indeed the local inverse branch of $f_c^p$ fixing $a(c)$ is a strict contraction with common constant $\rho<1$ on a sufficiently small disk, uniformly near $r$. Choose a low fixed fundamental segment of the periodic ray at $r$ within that disk. This segment and the next pullback persist by continuity of the dynamic rays on a fixed positive potential interval. The lower endpoint is the image of the upper endpoint under the contracting branch, by uniqueness. Repeated pullback gives segments at potentials scaled by $2^{-p}$ successively with distances $O(\rho^n)$ after $n$ pullbacks. This constructs the ray by unique continuation wherever its Böttcher coordinate is univalent. For $c=z(u)$ the point $f_c^k(c)$ lies on exactly this ray at potential $2^k u$, above the critical level $u/2$. Hence $|f_c^k(c)-a(c)|\lesssim u^\beta$ for some $\beta>0$. The holomorphic function on the left before taking absolute value is not identically zero, since that would make $f_c^{k+p}(c)=f_c^k(c)$ an identity of polynomials of distinct degrees. Its finite vanishing order gives the first estimate of (2), with no transversality assumption.

Choose $m$ with $m\alpha>4$ for both rays. For $P(z)=(z-r)^m$ define
$$
        L_\Gamma=\frac1{2\pi i}\int_\Gamma P(z)(z-Z)^{-1}\,dz .
$$
Define $L_\Lambda$ in the same way with the conjugate landing point. Both converge absolutely in norm. Indeed $\|(z-Z)^{-1}\|\le1/d(z)$ because it is induced from the resolvent of the hyponormal pure sector $T$. An invertible hyponormal operator has hyponormal inverse by inversion of its defining inequality, and its norm equals its spectral radius by logarithmic convexity. Estimate (2) now suffices.

We have $L_\Gamma^*1\ne0$. Otherwise $L_\Gamma^*|_G=0$ by commutation. For any $v$ strictly inside the curve,
$$
 (v-Z)\frac1{2\pi i}\int_\Gamma
       \frac{P(z)}{z-v}(z-Z)^{-1}\,dz=P(v)I-L_\Gamma .
$$
This holds also with the factor $v-Z$ on the right. The ordinary Cauchy integral here is valid by closing truncations with short segments near $r$, since the winding at $v$ is unchanged. Both adjoints preserve $G$. Thus $\bar v-S$ is invertible on $G$ for every such $v$ since $P(v)\ne0$, contrary to (1). Likewise $L_\Lambda^*1\ne0$. By §1 these vectors generate invariant subspaces under $Z^*$ which cannot be orthogonal. Consequently some polynomials $p,q$ satisfy
$$
 \left\langle L_\Lambda^*q(Z)^*1,L_\Gamma^*p(Z)^*1\right\rangle
                                                   \ne0 .              \tag{3}
$$

## 4. Passing to the limit on both contours

Write $R_z=(z-T_t)^{-1}$, $J_z=R_z^*C_t$ for $z\notin M$. The exterior determinant in [BoundaryMeasure](BoundaryMeasure.md) §1 gives the following polarization of $t^2(X_M-U_t)$ near infinity.
$$
  H_t(z,w)=t^2\sum_{k\ge1}\frac{\operatorname{Tr}((J_z^*J_w)^k)}k .
$$
In fact it is holomorphic in $z,\bar w$ on the entire exterior product. As with $T$ we have $\|R_z\|\le1/d(z)$, since $T_t$ is hyponormal and has spectrum in $M$. Moreover
$$
   J_z J_z^*\le R_z^*[T_t^*,T_t]R_z
         =I-((z-T_t)^*R_z)^*((z-T_t)^*R_z)
         \le\left(1-\frac{d(z)^2}{(|z|+2)^2}\right) I .
$$
The last inequality uses $\|T_t\|\le2$ and the inverse bound. As $t\|C_t\|_{\rm HS}\le a$, on bounded parts of the exterior product this implies
$$
    |H_t(z,w)|\lesssim
                 \frac{1+\log^+(1/d(z))}{d(z)d(w)} .                 \tag{4}
$$
Indeed bound the trace norm of the first factor by $a^2/(t^2d(z)d(w))$ and all other factors by the operator norm of $J_z$. This argument also gives local uniform convergence of the defining series for each $t$. By (3) of [BoundaryMeasure](BoundaryMeasure.md) and normal families, as $t\to\infty$ the limit throughout the exterior product is
$$
           H(z,w)=\langle (w-Z)^{-*}1,(z-Z)^{-*}1\rangle .
$$

Test $H_t$ by integrating against
$$
    p(z)P(z)\frac{dz}{2\pi i}\quad\text{on }\Gamma,\qquad
    \overline{q(w)(w-\bar r)^m\frac{dw}{2\pi i}}
                                      \quad\text{on }\Lambda .
$$
The integral tends to (3) by (2), (4), and dominated convergence. Here a polynomial in the contour variable can be moved to the operator by polynomial division, since the integral of every polynomial vanishes.

If $U_t$ has the proposed representing measure, it is supported on $M$ by [BoundaryMeasure](BoundaryMeasure.md) §4. By polarization and analytic continuation the kernel $H_t$ must then be
$$
        \int_M\frac{d\sigma_t(x)}{(z-x)(\bar w-\bar x)},\qquad
        \sigma_t=t^2(\mathbf1_M\,dm-\nu_t).
$$
Fubini is justified at each fixed $t$ by (2) and finiteness of the measure. The two contour tests on the scalar resolvents vanish in product for every $x\in M$ since the interiors are disjoint. At a landing point its own test vanishes by the factor of order $m$. Thus this integral is zero, impossible for all sufficiently large $t$ by (3). This proves the theorem.
