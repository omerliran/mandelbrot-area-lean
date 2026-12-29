# A natural boundary for area moments, with independent power substitutions

Informal proof, 29 December 2026. Put $dm=dA/\pi$, $a=m(M)$, and let $H_*$ be the union of attracting components of periods at least two. The inverse multiplier chart of a component $V$ is $g_V$. The special case of interest is
$$
   L(t)=\int_{H_*}\frac{dm(c)}{1+tc/2}
       =\sum_{k\ge0}u_k t^k,\qquad
   u_k=\int_{H_*}(-c/2)^k\,dm(c).
$$
In particular $L(0)=a-3/8$ by the [exceptional-set theorem](swarm/exceptional/ZeroExceptional.lean) and the main cardioid formula. This is the function obtained at zero deformation in [MultiplierProduct](MultiplierProduct.md) by inserting the extra weight $1/(1+tg_V(w)/2)$ in the multiplier integral. Here $t$ varies the **test function**, not the rational map.

I get the following conclusions.

* The exterior Cauchy transform of $H_*$ cannot be continued through **any** point of $\partial M$, even from just one local exterior region. The same assertion holds for $M$ itself, without the exceptional-set theorem.
* The germs $L(t),L(t^2),L(t^3),\ldots$ are algebraically independent even with coefficients built from the variable, arbitrary complex constants and the operations in the finite formula grammar, interpreted as analytic germs. The same proof excludes a linear differential relation mixing the different powers with those coefficients.
* A separate calculation at the nearest singularity gives the leading oscillation of the actual moments. Every Fourier coefficient of this oscillation is an explicit nonzero multiple of $a$.
* No polynomial recurrence in the index and a fixed number of consecutive moments can hold on a set of positive upper natural density.

These conclusions concern the function and the full moment sequence. They leave the possibility of a special formula for $L(0)$ entirely open.

## 1. Small components near each boundary point

Every disk meeting $\partial M$ contains the closure of an attracting component of arbitrarily large period. Here are details that avoid any global shrinking assumption for the Mandelbrot set.

First, centers accumulate on every boundary point. Otherwise take a small disk about that point without centers, omitting zero. The marked iterates of $f_c(z)=z^2+c$ starting with $c$ would omit $0$ and both square roots of $-c$ on that disk. After division by a holomorphic choice of $\sqrt{-c}$, Montel's theorem gives normality. This is impossible since the iterates tend to infinity on an open subset and stay bounded at the boundary point.

Recall why each attracting component $V$ is a component of $\operatorname{int}M$. On the component $W$ of the interior containing it the critical iterates form a bounded normal family. Taking multiples of the period gives a holomorphic limit on $W$ by convergence on $V$ and the identity theorem. Its return multiplier, computed for that period, cannot exceed one in modulus anywhere. Otherwise on an open set convergence to the repelling fixed point of the return forces eventual equality. This would cover an open set by countably many finite zero sets of differences of distinct critical iterates. The maximum principle now gives strict attraction throughout $W$, and the period is locally constant by simplicity of the periodic point for the return and for its least period. Thus $V=W$. In particular $\partial V\subset\partial M$.

In the proposed disk take a center near the boundary point. A segment between them gives a point of the boundary of its attracting component there. Denote the resulting point by $p$. By [Schleicher, Corollary 5.3](https://arxiv.org/pdf/math/9902155#page=18) it has trivial fiber.

Take distinct centers tending to $p$ and their components $V_j$. The components are distinct by uniqueness of a center. If their closures did not shrink to $p$, we could take $x_j\in V_j$ tending along a subsequence to $x\ne p$. A [separation line](https://arxiv.org/pdf/math/9902155#page=9) separates $p$ and $x$ and avoids both. It meets at most one component of the interior. This contradicts connectedness of the $V_j$, which eventually contain points on both sides. There are only finitely many centers of bounded period by the polynomial equations. This proves the claim.

## 2. A local continuation would surround a whole component

Let $E=M$ or $E=H_*$ and
$$
                       T_E(z)=\int_E \frac{dm(c)}{z-c}.
$$
This is continuous in the plane by uniform integrability of the kernel on small disks. It is holomorphic off $M$ and $\bar\partial T_E=1$ inside every attracting component of period at least two, by the fundamental solution for $\bar\partial$.

Suppose that on a disk $B$ meeting $\partial M$ there is a holomorphic function $f$ agreeing with $T_E$ on some component $O$ of $B\setminus M$. With $G$ the Green function and $\mu=\Delta G/(2\pi)$ the harmonic probability from infinity, set $u=G$ on $O$ and zero elsewhere on $B$. Both $u$ and $G-u$ are subharmonic. They are continuous, harmonic off $\partial M$ and nonnegative with value zero there. Hence $\Delta u/(2\pi)\le\mu$ in $B$. This smaller measure is supported on $\partial O\cap B$ and is nonzero by the minimum principle, since $u$ is positive in $O$ and vanishes somewhere in $B$.

[Zakeri, Theorem 1(iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1) supplies $q\in\partial O\cap B$ in exactly one parameter ray impression, itself the singleton $\{q\}$. Let $\xi$ be its angular coordinate on the unit circle. The normalized exterior map $\Psi$ sends all points in a sufficiently small connected exterior neighborhood of $\xi$ into $B$ by the singleton property. Conversely all exterior points close enough to $q$ have inverse images there. Otherwise a subsequential limiting angle would have $q$ in its impression and differ from $\xi$. This connected image meets $O$, so **all** exterior points near $q$ belong to $O$.

By §1 choose a period-at-least-two component $V$ with closure in that neighborhood. Continuity gives $T_E=f$ on $\partial V$. For any $z_0\in V$ the function
$$
          (z-z_0)\big(T_E(z)-f(z)-\overline{z-z_0}\big)
$$
is holomorphic in $V$ and continuous on its closure. Its real part is strictly negative on the whole boundary, where the function equals $-|z-z_0|^2$, but vanishes at $z_0$. This is impossible. The proof uses no boundary length estimate.

In particular there is no continuation of the exterior germ even along a path that reaches $\partial M$ from only one local region. At first contact one could take a disk for the continuing element and an exterior tail of the path in one component. The proof also allows omission of any fixed finite number of attracting components and multiplication of the area density by a nonzero polynomial $h(c)$. In the latter case choose the small component avoiding the finitely many zeros and apply the same test after division by $h(z)$. If necessary choose $q$ outside that finite set, since $\mu$ is atomless by continuity of its logarithmic potential.

## 3. What coefficients are allowed in the next test

Use a common base point in the open unit disk and analytic germs there. Allow the variable, arbitrary complex constants, arithmetic, elementary functions from the grammar, powers, $\Gamma$ and $\zeta$, on valid local branches. We work over the field generated by these germs. One may move the base point a little to avoid isolated poles. More generally the proof works for coefficients with the following property.

*After exclusion of a countable set of points, a chosen element continues holomorphically along every remaining path in the prescribed domain.*

For the coefficient expressions above the prescribed domain is the plane. This follows by induction. A germ has only countably many disks of analytic elements needed to cover its possible continuations. Indeed one can track any continuation through a finite chain of disks from a countable basis. A given chain fixes its elements by uniqueness on overlapping disks. A nonconstant continued input therefore attains a specified countable exceptional set at only countably many projected points, since on each disk the preimages are discrete for each specified value. This permits exclusion of zeros of denominators, zeros of logarithm arguments and preimages of poles of the two meromorphic functions. Constant inputs are treated directly. At any stage the exceptional set may include projections from a different branch at the starting point. Move slightly inside the initial elements to start outside the union.

These claims apply to analytic germs. A formula on an open domain using principal branches can be restricted to a smaller disk of analytic branches by successive restriction at each operation. A nonconstant holomorphic input does not take only values on the cut. A principal value taken at a single specified number has no such implication.

## 4. Power substitutions

The functions $L(t^j)$ for distinct positive integers $j$ are algebraically independent over this field. More precisely, for any finite selection there is no nonzero polynomial relation on a common open disk of definition inside $|t|<1$. They also satisfy no nontrivial **linear** differential relation over this field, even with an inhomogeneous term.

In the algebraic case take a minimal dependent subcollection, let $N$ be its largest index, and take the minimal polynomial for $L(t^N)$ over the field enlarged by the other members. Its discriminant is a nonzero germ by characteristic zero. In the linear differential case take the largest index occurring with nonzero coefficient and move the smaller-index terms to the right.

At any primitive $N$th root of unity $\eta$ the lower-index functions are analytic. Indeed for $t\ne0$
$$
     L(t^j)=z T_{H_*}(z),\qquad z=-2/t^j,
$$
and $-2$ is the only point of $M$ with modulus two. The latter follows from $|c^2+c|\le2$ there. The point $-2$ itself belongs to $\partial M$ by its orbit and escape to its left.

Choose a small disk about $\eta$ such that the lower-index functions extend to the union of this disk and the open unit disk. In this domain §3 permits continuation of all the coefficients, including the lower-index contributions, off a countable set. Also remove the projected zeros of the leading coefficient and, for the algebraic case, of the discriminant. The alleged relation now continues $L(t^N)$ along every remaining path. This uses the ordinary simple-root continuation for polynomials or existence for a linear analytic differential equation on disks.

The map $t\mapsto -2/t^N$ is locally invertible at $\eta$. There are points in the added disk mapping to $\operatorname{int}M$ by §1. Join the initial germ to such a point, avoiding all excluded points including zero. This is possible because deleting countably many points from an open connected plane domain leaves it path connected, as seen by two-segment detours in disks. Up to first contact with $\partial M$ the continued function agrees with $z T_{H_*}(z)$ by uniqueness. At that contact local inversion gives the forbidden continuation of §2.

In particular this rules out a polynomial Mahler equation for $L$ and any linear recurrence with polynomial coefficients for the full moment sequence. The latter would give a linear differential equation by summation against $t^k$, using $t\,d/dt$ for the moment index. These are conclusions for the indicated moment function only.

## 5. What the large moments actually contain

This section uses the local area limit [TipMass (1)](TipMass.md) and hence the exceptional-area result, independently of §§1–4. Put $T=3\pi^2/8$. The normalized moments are eventually strictly positive. More precisely,
$$
 \boxed{\displaystyle
  k^4u_k=a\,F(\log_4 k)+o(1),\qquad
  F(v)=\frac1{T^2}\sum_{\substack{q\ge1\\q\ {\rm odd}}}q^{-4}
              \sum_{j\in\mathbb Z} x_{qj}^4 e^{-x_{qj}/2},
   \quad x_{qj}=Tq^2\,4^{v-j}.}                                      \tag{1}
$$
Indeed the omitted cardioid has $|c|\le3/4$ and costs exponentially little. Put $n=\lfloor\log_4 k\rfloor$, $s=k/4^n$, $x=4^n(c+2)$. On compact $x$ sets,
$$
              (-c/2)^k=e^{-s x/2}+o(1)
$$
uniformly for $1\le s\le4$. Near $-2$ we have $\Re(c+2)/|c+2|\to1$ within $M$ by [Extremum (8)](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors). Thus $|c/2|^k\le e^{-b|x|}$ there with some $b>0$. Away from this tip there is strict exponential decay by compactness and the unique maximum. The tip mass bound $m(M\cap B(-2,r))=O(r^4)$ controls the tails uniformly by summation on doubling annuli. Apply the vague limit along any subsequence where $s$ converges. An atom at $t=Tq^2 4^{-j}$ has weight $a t^2 16^{-j}=a t^4/(T^2 q^4)$. Multiplication by $s^4$ gives (1). The inner sum is bounded independently of $q,v$ by geometric spacing. Thus $F$ is continuous, strictly positive and periodic of period one, justifying the subsequence argument. Conjugation symmetry gives real $u_k$.

For $\omega_\ell=2\pi\ell/\log4$ the Fourier coefficients with the negative sign in the integral are
$$
   \widehat F_\ell=
     \frac{2^{4-i\omega_\ell}T^{-2+i\omega_\ell}}{\log4}
       \Gamma(4-i\omega_\ell)
       (1-2^{-4+2i\omega_\ell})\zeta(4-2i\omega_\ell).
                                                                    \tag{2}
$$
Unfold the sum in $j$ to the real line, use $x=Tq^2 4^v$, and sum the absolutely convergent odd Dirichlet series. These quantities belong to the finite grammar for each integer $\ell$ and are nonzero by the gamma function and Euler product. In particular $\widehat F_0=64/(9\log4)$.

Thus the asymptotic along **every** Fourier mode can also be written as a moment identity
$$
    \lim_{N\to\infty}
     \frac1{\log N}\sum_{k=1}^N k^{3-i\omega_\ell}u_k
                 =a\,\widehat F_\ell .                              \tag{3}
$$
Indeed the logarithmic means of any continuous periodic function of $\log_4 k$ converge to its mean by comparing each interval $[k,k+1]$ with its left endpoint under $dx/x$ and using uniform continuity. The error in (1) vanishes in the same mean.

For example, the divergence of the third derivative on the positive radius has the exact leading coefficient
$$
    \lim_{r\uparrow1}\frac{L'''(r)}{\log(1/(1-r))}
                        =\frac{64a}{9\log4}.
$$
The lower powers of $k$ in $k(k-1)(k-2)$ give bounded contributions by (1). In the remaining series replacing $r^k$ by the cutoff at $k\le1/(1-r)$ costs $O(1)$, using $k^3 u_k=O(1/k)$.

## 6. A nonlinear test on the scaling function

There is a stronger restriction on attempts to evaluate $u_0$ by a recurrence in the moment index. We first prove it for the function
$$
     A(s)=\sum_{j\in\mathbb Z} a_j^4
          \sum_{q\ge1\ {\rm odd}}q^4 e^{-s a_j q^2},
       \qquad a_j=4^{-j},\qquad \Re s>0 .
$$
The series with any fixed number $r$ of derivatives converges locally normally. For $j$ positive the absolute bound on compacta is $O_r(a_j^{3/2})$ by Gaussian summation. For $j$ negative it is exponentially small in $a_j$. We have $A(4s)=4^{-4}A(s)$ and $F(\log_4 x)=T^2 x^4 A(Tx/2)$.

**Claim.** The derivatives $A,A',\ldots$ are algebraically independent over the coefficient field of §3, with the countable-set continuation property in the plane. This claim is about $A$, not its individual values.

For $b=2\pi i m/4^k$ with integers $m$ and $k\ge0$, and $r\ge0$, the terms $j\le-k$ of $A^{(r)}(b+\epsilon)$ agree with those at $\epsilon$. For the rest use
$$
        y^{5/2+r}\sum_{q\ge1}q^{4+2r} e^{-yq^2}\le C_r
        \qquad(y>0)
$$
by comparison with the Gaussian integral and the maximum when $y\le1$, and exponential decay afterwards. Hence the difference is $O_{b,r}(\epsilon^{-5/2-r})$ for real $\epsilon\downarrow0$.

Suppose there is a nonzero polynomial relation in the $A^{(r)}$ and choose one of minimal ordinary total degree over that field. Continue the coefficients first to a disk crossing the imaginary axis, using a path in the right half-plane to a regular point of the axis. Give the variable $X_r$ for $A^{(r)}$ weight $4+r$. Within that disk choose $b$ of the above form at which a coefficient at highest weight is nonzero, possible by density. The continued coefficients on this disk are all that is required at $b$.

Take $\epsilon=4^{-n}s$ with fixed $s>0$ and divide the relation at $b+\epsilon$ by $4^{nW}$, where $W$ is its highest weight. The scaling identity and the error estimate give a nonzero constant-coefficient polynomial $Q$, homogeneous of weight $W$, satisfying $Q(A,A',\ldots)=0$. Its ordinary degree is at most the minimal degree. The identity holds throughout the right half-plane.

At $b=2\pi i$ the first correction can be found explicitly:
$$
 \lim_{\epsilon\downarrow0}
   \epsilon^{5/2+r}\big(A^{(r)}(2\pi i+\epsilon)-A^{(r)}(\epsilon)\big)
       =C\,(-1)^r(5/2)_r,\qquad
 C=-\frac{\Gamma(5/2)}4\left(\frac17+\frac i8\right),                \tag{4}
$$
where $(x)_r$ is the rising factorial. For fixed $j\ge1$ the odd residue classes modulo $4^j$ give ordinary Riemann sums with variable $q\sqrt{\epsilon a_j}$. Their contribution is
$$
   (-1)^r a_j^{3/2}\frac{\Gamma(5/2+r)}4\,(M_j-1)
$$
where $M_j$ is the average of $\exp(-2\pi i q^2/4^j)$ over the odd classes. It equals $-i$ at $j=1$, and vanishes at $j\ge2$ by translation by $4^{j-1}$. The earlier uniform bound allows summation, giving (4).

Evaluate $Q$ at $2\pi i+4^{-n}s$. By homogeneity divide each input by $4^{n(4+r)}$, giving
$$
       A^{(r)}(s)+4^{-3n/2}C\,(-1)^r(5/2)_r s^{-5/2-r}
                                      +o(4^{-3n/2}).
$$
Subtract $Q(A,A',\ldots)=0$ and take the first variation. As $C\ne0$,
$$
        \sum_r (-1)^r(5/2)_r s^{-r}\,Q_{X_r}(A,A',\ldots)=0.
$$
This is a nonzero formal polynomial relation of strictly lower ordinary total degree. Indeed the partial derivatives have constant coefficients, at least one is nonzero, and the powers $s^{-r}$ are distinct. This contradicts minimality.

## 7. A consequence for the exact sequence

Take any nonzero complex polynomial $P(n,u_n,\ldots,u_{n+d})$ in the indicated formal variables. Rewrite it by the invertible binomial change in $n$ and the forward differences $\Delta^r u_n$ for $0\le r\le d$. Give $n$ weight one and $\Delta^r u_n$ weight $-4-r$. Let $w$ be its largest weight after collecting like terms. Then
$$
  P(n,u_n,\ldots,u_{n+d})=n^w\big(H(\log_4 n)+o(1)\big)               \tag{5}
$$
for some **nonzero** real-analytic complex-valued periodic function $H$ of period one. In particular the left side cannot be $o(n^w)$ on a set of positive upper natural density.

Indeed the moment integral for $\Delta^r u_n$ has the additional factor $(-(c+2)/2)^r$. Thus the proof of (1) applies with one extra polynomial in the rescaled variable, giving for $n=4^m s$, $1\le s<4$,
$$
  4^{m(4+r)}\Delta^r u_n
        =aT^2 (T/2)^r A^{(r)}(Ts/2)+o(1)
$$
uniformly. Substitute these formulas into the highest weight part of the rewritten polynomial, putting $s$ in the position of $n$, and multiply by $s^{-w}$. This gives $H(\log_4 s)$, periodic by scaling. It cannot vanish identically by §6 since $a\ne0$ and the substitutions in the formal variables are invertible. This proves (5).

There are only finitely many zero phases in a period. For any fixed finite union of intervals of length $\delta$ around those phases, the count in $[4^m,4^{m+1})$ is $O(\delta4^m+1)$ by taking the exponential. Sum over the geometric blocks and let $\delta$ decrease to zero. This proves the upper density assertion.

The [companion recovery rule](MomentTail.md) uses a growing set of moment orders, so it is not a recurrence of this type. Its exact arithmetic checks and its error test address separate issues. No result here excludes any particular value of $a$.
