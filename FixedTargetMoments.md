# One fixed target for the area

This is an informal argument. It uses the [Lean proof of exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and gives an exact limit for the normalized area without having to order the attracting components, choose branches of inverse multipliers, or perform angular averaging. The limit still needs a finite evaluation.

Let $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$. For $n\ge2$ let $r_n$ be the largest factorial at most $n/2$. Define the monic integer polynomial
$$
 Q_n=P_n-P_{n-r_n}.
$$
There are exactly $2^n$ roots of $Q_n(c)=64$. All are simple and outside $M$. I get
$$
 \boxed{\qquad
 a=\frac{|M|}{\pi}
 =\lim_{n\to\infty}\sum_{Q_n(b)=64}\frac{64\overline b}{Q_n'(b)} .
 \qquad} \tag{1}
$$
The derivative is in the parameter. Each finite sum is real algebraic by conjugation symmetry. The conjugation on the **label** $b$ is essential. For instance replacing $\overline b$ by $b$ makes the sum zero for every $n$ by partial fractions at infinity.

In fact with $dm=dA/\pi$, for every $1\le s<2$,
$$
 V_n(c)=\frac{64}{64-Q_n(c)}
 \ \longrightarrow\ \mathbf 1_M(c)\qquad\text{in } L^s(\mathbb C,dm).
 \tag{2}
$$
This gives a version for moments, a version involving only squared distances, and a way to test the formula against the exterior series. The choice 64 is for explicit separation in the first proof. A [shorter proof](#every-fixed-target-outside-the-disk-of-radius-four) allows any fixed target of modulus greater than 4.

## Inside the Mandelbrot set

For every parameter of $M$ we have $|P_i|\le2$, hence $|Q_n|\le4$. In an attracting component of period $p$, the critical orbit tends to its cycle. Eventually $p$ divides $r_n$, and both indices in $Q_n$ tend to infinity. Thus the two orbit points approach the same phase of the cycle and $Q_n\to0$. The [exceptional set](swarm/exceptional/ZeroExceptional.lean) is null. Bounded convergence proves (2) on $M$. The argument works with any positive integers $r_n<n$ divisible eventually by each fixed positive integer, provided $n-r_n\to\infty$.

## Outside the Mandelbrot set

Write $\Phi$ for the exterior map with leading coefficient 1 and $\Psi=\Phi^{-1}$. For every $j$,
$$
 |P_j(\Psi(w))-w^{2^j}|\le3,\qquad |w|>1. \tag{3}
$$
Indeed $\Phi(c)^{2^j}=P_j(c)+O(1)$ near infinity. The product correction to $P_j(c)$ is $\prod_{i\ge j}(1+c/P_i^2)^{2^{j-i-1}}$ with factors near 1, by the escape-coordinate limit. Thus the difference in (3) is bounded at infinity. At the unit circle its upper limiting modulus is at most 3 since all cluster values of $\Psi$ there lie in $M$. Apply the maximum principle. This is the [exterior polynomial approximation](AtOne.md) in the normalization used here.

Put $d=2^n$ and $u=w^d$. Since $2^{n-r_n}\le d/2$, (3) gives
$$
 |Q_n(\Psi(w))-u|\le 6+\sqrt{|u|}. \tag{4}
$$
Use the $d$ distinct analytic determinations $w_k(u)$ of $u^{1/d}$ on the disk $D(64,48)$. The maps $C_k(u)=\Psi(w_k(u))$ are univalent with disjoint images. On $|u-64|=32$, the error in (4) is at most $6+\sqrt{96}<16$. Rouché gives exactly one simple root $u_k$ in $D(64,32)$ for each $Q_n(C_k(u))-64$. These account for the entire degree. Also $|u_k-64|<16$.

For $|u-64|\ge32$ the right side of (4) is at most $|u-64|/2$. This follows from $6+\sqrt{64+x}\le x/2$ for $x\ge32$. Thus $|V_n|\le4$ outside the small images and $V_n\to0$ at each fixed exterior parameter. On $|c|\ge8$ the estimate $|\Phi(c)|\ge|c|-3$ gives $|V_n(c)|\le C |c|^{-4}$ uniformly since $d\ge4$. Hence the $L^s$ contribution outside those images tends to zero by dominated convergence.

Inside each disk the holomorphic quotient
$$
 \frac{u-u_k}{Q_n(C_k(u))-64}
$$
has modulus at most $3$ by the boundary estimate and the maximum principle. Consequently $|V_n(C_k(u))|\le192/|u-u_k|$. The derivative of $C_k$ has uniformly bounded distortion on $D(64,32)$ by the Koebe distortion theorem applied on $D(64,48)$. Changing variables therefore gives
$$
 \int_{C_k(D(64,32))}|V_n|^s\,dm
 \le C_s m(C_k(D(64,32))),
$$
since $|u-u_k|^{-s}$ has uniformly bounded integral on the disk for $s<2$. The disjoint images all lie in $0<\log|\Phi(c)|<(\log96)/d$, whose area tends to zero by continuity from above. This proves (2). The endpoint $s=2$ fails at each simple pole.

## Every fixed target outside the disk of radius four

Here is a shorter proof that works for any fixed complex $t$ with $|t|>4$ in place of 64. It needs only connectedness of $M$, elementary polynomial properties and the interior result above. Convergence is uniform on compact subsets of this target region.

All zeros of $Q_n$ lie in $M$, since equality of two orbit points gives a finite orbit. For any regular radius $R>4$ the set $\{|Q_n|<R\}$ is connected. Every component contains a zero by properness and surjectivity onto the disk, and all zeros belong to its connected subset $M$. The exterior is connected by the maximum principle. Thus the restriction is a proper map of simply connected domains of degree $d=2^n$. Riemann–Hurwitz gives $d-1$ critical points there with multiplicities, accounting for all finite critical points. Let $R$ decrease to 4. Every finite critical value has modulus at most 4.

Choose $D(t,2\delta)$ disjoint from the closed disk of radius 4. On it there are $d$ disjoint analytic inverse branches $c_j$. Put $L_n(u)=\sum_j|c_j'(u)|^2$. Then
$$
 \int_{D(t,2\delta)} L_n\,dm=m\{c:Q_n(c)\in D(t,2\delta)\}\longrightarrow0.
$$
Indeed these preimages avoid $M$, stay uniformly bounded, and $|Q_n|\to\infty$ at each exterior point by escape. The submean inequality gives $\sup_{D(t,\delta)}L_n\to0$. On the preimage of that smaller disk, the integral of $|t/(t-Q_n)|^s$ is bounded by
$$
 |t|^s\sup_{D(t,\delta)} L_n\int_{D(t,\delta)}|t-u|^{-s}dm(u),
$$
which tends to zero for $1\le s<2$. Elsewhere use dominated convergence with the same fourth-power tail bound at infinity. Compact target sets allow a common $\delta$ and a common bounded target region avoiding the closed disk of radius 4.

## The residue and its sign

For a disk of radius $D>|b|$ centered at 0, direct angular integration gives
$$
 \int_{|c|<D}\frac{dm(c)}{c-b}=-\overline b .
$$
Indeed the angular mean is $-1/b$ on circles of radius below $|b|$ and zero above, with the case $b=0$ immediate. The coefficient of $(c-b)^{-1}$ in $V_n$ is $-64/Q_n'(b)$. Integrate the finite partial fraction expansion over a fixed disk enclosing $M$ and all the poles. Equation (2) now gives (1). One must integrate individual fractions on a bounded disk before passing to the full plane.

More generally, for a fixed polynomial $q$ and large $n$ the product $q V_n$ is proper. The identical calculation gives
$$
 \int_M q(c)\,dm(c)
 =\lim_{n\to\infty}\sum_{Q_n(b)=64}
                  \frac{64 q(b)\overline b}{Q_n'(b)}.
 \tag{5}
$$

In fact replacing $q$ in the integral by $q(c)\overline c^{\,k}$ just replaces $\overline b$ by $\overline b^{\,k+1}/(k+1)$ on the right. This follows by integration of $\overline c^{\,k}/(c-b)$ on the same disk. The good behavior of all these moments leads to a fairly sharp test of attempts to get a finite expression.

## Why a trace of bounded degree misses information

Suppose one could replace $\overline b$ in (5) by rational functions $R_n(b)$ of uniformly bounded degree, with no poles at the labels, and retain the limit for every polynomial $q$. The coefficients could even depend arbitrarily on $n$. This is impossible.

Write $R_n=A_n/D_n$ and normalize the coefficient vector of $D_n$ to have norm one. Along a subsequence $D_n\to D$ for a nonzero polynomial $D$. For each fixed $q$ the sum in the proposed replacement, tested with $qD_n$, is eventually zero by partial fractions at infinity for $q A_n/(Q_n-64)$. On the other hand it tends to $\int_M q D\,dm$ by finite linear combination of the assumed moment limits. Thus every such integral vanishes. In particular the exterior Cauchy transform
$$
 C_M(z)=\int_M\frac{dm(c)}{z-c}
$$
would be rational. Indeed $D(z) C_M(z)$ is a polynomial at infinity by subtracting $D(c)$ from $D(z)$ under the integral and expanding $1/(z-c)$ there.

Here is the contradiction. $C_M$ is continuous on the plane, by local integrability of $1/z$ and continuity of translations in local $L^1$. In the interior of $M$ the function $C_M(z)-\overline z$ is holomorphic, for example by separating a small disk about each point and directly integrating on it. Suppose the exterior boundary values of $C_M$ agree with a holomorphic function $H$ on the boundary of a bounded interior component $U$, with $H$ defined on a neighborhood of $\overline U$. Then $h=C_M-\overline z-H$ is holomorphic in $U$, continuous up to its boundary, and equals $-\overline z$ there. Choose $z_0\in U$. The holomorphic function
$$
 (z-z_0)(h(z)+\overline{z_0})
$$
has boundary values $-|z-z_0|^2$ but vanishes at $z_0$, contradicting the maximum principle on its real part. A rational continuation would give precisely such an $H$ by choosing a small component missing the finitely many poles.

For clarity, attracting components are components of the interior. On a connected open subset of $M$ meeting a period $p$ component, the sequence $f_c^{kp}(0)$ is normal and has a unique limit by analytic uniqueness from the intersection. This continues the periodic point throughout the open set. If the continued multiplier had modulus greater than 1 on an open subset, convergence there would require eventual equality with the repelling point at every parameter in that subset. This is impossible since preperiodic parameters form a countable set. The maximum principle then makes the multiplier strictly attracting throughout. Moreover [centers accumulate at every boundary point](MandelbrotArea/Centers.lean#L67), and the diameters of distinct components tend to zero by the [uniform shape bound](MultiplierSheets.md) and the summability of squared conformal radii. Thus each boundary neighborhood contains the closure of a whole component.

## A natural boundary for the moment function

There is a stronger conclusion. The exterior germ $C_M$ cannot be analytically continued across **any** point of $\partial M$, even by matching one local part of the exterior.

Use [local connectivity](Connectivity.md) to extend $\Psi$ continuously to the unit circle. Suppose continuation exists in a disk at a boundary point from one component of the exterior intersection accumulating at that point. Choose approaching points in this component with inverse images tending to a point of the unit circle. Continuity gives an open angular interval $I$ and $\epsilon>0$ such that the image of the connected sector $1<|w|<1+\epsilon$, $\arg w\in I$, lies in the disk and meets the chosen component. Thus on this image the continuation agrees with $C_M$.

By [Zakeri, Theorem 1(iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1) there is an angle in $I$ whose landing point has no other external access. Indeed harmonic measure is the image of normalized angular measure. Every exterior point sufficiently close to that landing point must have its inverse image in the sector, by compactness and uniqueness of the access. The continuation therefore agrees on the entire exterior portion of a smaller disk about the landing point. This disk contains the closure of an attracting component, contradicting the maximum-principle argument.

In particular the holomorphic moment generating series
$$
 \sum_{k=0}^\infty t^k\int_M c^k\,dm(c)=\frac1t C_M(1/t)
$$
cannot satisfy a nonzero linear differential equation over $\mathbb C(t)$. Such an equation has only finitely many possible singular points. This result concerns a function whose constant coefficient is $a$. It does not decide the arithmetic nature of that coefficient.

The bounded-degree test also has an important limitation. With only $q=1$, the replacement $R_n(b)=x/b$ gives exactly $x$ for every $n$, since $Q_n(0)=0$ and partial fractions give $V_n(0)=1$. Such a replacement would need an independent reason for choosing $x$. The obstruction above concerns a method that works across all polynomial tests.

### Finite expressions in a varying parameter

This same natural boundary excludes a finite **analytic germ** for the moment generating series made from the variable and constants by arithmetic, exponentiation, logarithms, sine, cosine, Gamma and ordinary Riemann zeta. Here each operation has to define a nonsingular analytic germ on the chosen branch. In fact the constants may be arbitrary complex numbers for this statement.

To check the claim, each such finite expression can be continued along every path avoiding a countable exceptional set, apart from allowing the starting point itself on the initial branch. Induct on the expression. Each constituent germ has at most countably many continuation charts needed to represent all its analytic elements. One can use finite chains of overlapping disks with rational centers and radii, shrinking a chain along a continuation path if necessary. On each chart singular inputs to the next operation form a discrete or countable set. For division and logarithms exclude zeros, and for Gamma and zeta exclude preimages of their poles. There is no identically forbidden input on a continued chart by uniqueness back to the nonsingular starting germ. Union over charts and operations gives a countable set of points in the base plane. Along a path avoiding them, logarithms of the resulting nonvanishing germs continue by lifting, and powers are treated using these logarithms.

Apply this argument to the resulting germ of $C_M$ at a finite exterior point. One can choose a landing ray ending at a point of unique access such that neither the point nor the exterior ray meets that countable set. Indeed each exterior point excludes at most one angle, as does each landing point of unique access, and the latter accesses have full angular measure. Join to the ray in the exterior avoiding the countable set, which is possible by small polygonal detours in open disks. Continuation along the ray up to and including its endpoint contradicts the natural boundary.

This still leaves evaluation at a single input open, including the constant coefficient of the series.

## Two squared-distance sums

An alternative dispenses with all derivatives in (1). Write $J_n(t)=\sum_{Q_n(b)=t}|b|^2$. For $64\le t\le128$ the same estimates hold uniformly with 64 replaced by $t$, using the two radii $t/2$ and $3t/4$. In particular the moment formula is uniform on this interval. Each root moves locally with derivative $1/Q_n'(b)$, so
$$
 \frac{t}{2} J_n'(t)
   =\sum_{Q_n(b)=t}\frac{t\overline b}{Q_n'(b)}\longrightarrow a.
$$
The sum is real by conjugation. Integrating on the interval,
$$
 \lim_{n\to\infty}\big(J_n(128)-J_n(64)\big)=2a\log2.
$$
Both sums are algebraic integers because the defining polynomials are monic and integral. There is no cutoff factor in the difference. This version arose from a [two-input calculation](OrbitSamples.md) in which the difference does require division by the cutoff.

## A single integer and two consecutive depths

There is also a formula using the single input $5$ in both sums. With $J_n$ as above,
$$
 \boxed{\displaystyle a=\lim_{n\to\infty}\frac{2J_{n-1}(5)-J_n(5)}{2\log5}.}       \tag{6}
$$
In particular the numerator is a real algebraic integer. The same formula holds for any fixed complex input $t$ of modulus greater than four, with denominator $2\log|t|$.

To check this, put $G=\log|\Phi|$ on the exterior and zero on $M$. In local $L^1(dm)$ we have
$$
      \log|Q_n-t|-2^n G\ \longrightarrow\ (\log|t|)\mathbf1_M .
$$
The assertion on $M$ follows by the synchronized return and $|Q_n|\le4$. Off $M$, write $v=\Phi^{2^n}$. By (4) one has $|Q_n-v|\le6+\sqrt{|v|}$. For $|v|$ greater than a sufficiently large constant depending on $t$, the difference of the logarithms is bounded and tends pointwise to zero. The remaining exterior layer has shrinking area, and $2^nG$ and $|Q_n|$ are bounded on it. To handle the negative logarithm near $Q_n=t$, apply the submean estimate in the [short proof](#every-fixed-target-outside-the-disk-of-radius-four) with the integrable weight $|\log|u-t||$ on the small disk about $t$.

Integrate over a fixed disk $|c|<D$ containing all roots at all depths. Each root $b$ contributes
$$
 \int_{|c|<D}\log|c-b|\,dm(c)=D^2\log D-D^2/2+|b|^2/2
$$
by angular averaging. Take twice the integral for $n-1$ minus the one for $n$. Both the Green function term and the constant per root cancel exactly because the degrees double. The limit is $a\log|t|$, proving (6).

The operation of complex conjugation is still essential. Replacing $|b|^2$ by $b^2$ produces the same holomorphic second moment at every sufficiently large depth after dividing by the degree. Indeed the leading three coefficients agree with those of $P_n$, and squaring doubles the sum of squared roots while the low-degree perturbation leaves it unchanged. The resulting difference is zero.
