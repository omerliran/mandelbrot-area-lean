# A test for finite expressions for exterior maps

1 January 2027. Informal. Use $K$ for [the cardioid and its tangent period-two disk](TangentMap.md) and $M$ for the full Mandelbrot set. For $X=K,M$ let $\Phi_X$ map the exterior onto the exterior unit disk, with positive derivative at infinity in the Laurent normalization. Write $\Psi_X=\Phi_X^{-1}$.

* Neither $\Phi_K$ nor $\Phi_M$ is an analytic germ made by finite composition of algebraic operations, powers, exponential, logarithm, sine, cosine, Gamma and ordinary Riemann zeta, even with arbitrary complex constants. For $M$ the same holds for $\Psi_M$.
* For $K$ both maps are differentially transcendental. This separate statement includes local inverses of differentially algebraic functions. It does not cover all of the preceding list.
* Even the real one-parameter **capacity** of $X$ after $c\mapsto c/(1-tc)$ has no such finite germ at $t=0$. This obstruction coexists with $\operatorname{cap}(M)=1$ and $|K|=7\pi/16$. It does not exclude a finite value of $\operatorname{cap}(K)$ or $|M|$.

## 1. A necessary continuation property

Each finite formula in the first assertion admits continuation along **every** path avoiding a countable subset of the argument plane, starting at a generic point in the original germ. One may also use derivatives, primitives and any holomorphic germs having this same continuation property with a specified exceptional set. Here a formula uses regular local branches at the point of evaluation. One can first move to a nearby generic point if a singularity is removable.

Indeed all the continuations of a given germ admit a countable atlas, by finite chains of overlapping rational disks along which the continuation is specified by uniqueness. The projections to the argument plane of all zeros of a nonzero continued germ are countable. For a nonconstant germ the same holds for preimages of countably many values. In a composition, remove these preimages of the outer exceptional set in addition to the inner exceptional set. Constant expressions are handled separately. In divisions remove projected denominator zeros, and in algebraic extensions use a square-free polynomial, excluding projected zeros of the leading coefficient and discriminant. Derivatives continue by differentiation, primitives by integration along the chain of disks. The functions in the first assertion have the required property at the outset, with poles or branch points excluded. This proves the criterion. The exceptional set need not be closed.

## 2. Two reflections give uncountably many forbidden endpoints for $K$

Write
$$
 c(u)=\frac14-\frac1{4u^2},\qquad H(u)=\Phi_K(c(u)).
$$
This is even and real under conjugation on its initial domain. The cardioid lifts to walls $\Re u=\pm1/2$ with the exterior between them. We use the ordinary Schwarz reflection principle for analytic boundary arcs. The normalized map extends through the open arcs used below and maps them to the unit circle. This also follows directly from the analytic wall collars in [the strip construction](TangentMap.md#3-why-the-series-gives-the-conformal-map).

Fix $p\in(1/10,1/5)$. Go from $p$ to $p+i$, horizontally to $p+k+i$ for a positive integer $k$, then vertically down to $p+k$. On the first strip the initial vertical path misses the disk, as does the horizontal path at height one. In fact on the lifted disk $|1/u^2-5|\le1$ so $|u|\le1/2$ and $|\Re u|>1/3$. At $\Re u=1/2$ reflection gives $H(1-u)=1/H(u)$ for the continued germ, by real symmetry. By evenness the next strip therefore carries $1/H(u-1)$. Continuing the same rule yields at the end
$$
                H(k+u)=H(u)^{(-1)^k}\qquad(u\text{ near }p).
$$

At $r=1/\sqrt6$, corresponding to the outermost real point of the disk, use its reflection instead. Put
$$
   g(u)=\sqrt{\frac{5u^2-1}{24u^2-5}},\qquad g(r)=r .
$$
Since $c(g(u))=-1+1/(16(c(u)+1))$, disk reflection gives $H(g(u))=1/H(u)$ locally. The specified square root has positive real part in the upper half-plane. Indeed the fraction is nonreal when $u^2$ is nonreal and positive on the imaginary axis. It also has the positive branch on $[p,r]$ and on the real axis to the right of $1/2$.

Define $T_k(u)=g(k+u)$ for $k=2,4$. We have a path $\gamma_k$ entirely in the right half-plane, starting at $p$ and ending at $T_k(p)$, with terminal germ
$$
             H(T_k(u))=H(u)^{(-1)^{k+1}}.                           \tag{1}
$$
Go first on the real axis to $r$. Then take the $g$ image of the path from $r$ back to $p$ followed by the three segments just used for translation. The derivative of $g$ is nonzero all along that path. The reflection identity continues along its image by using local inverses of $g$. This proves (1) as a continuation statement, without assuming that $H$ is single-valued inside the compact set.

Each $T_k$ is injective on $\Re u>0$ since squaring there is injective. Each maps that half-plane into itself and contracts Euclidean distance by a factor below $1/1000$. Indeed for $\Re v\ge2$,
$$
    g(v)^2=\frac5{24}+\frac1{24(24v^2-5)},\qquad
    |g'(v)|=\frac{|v|}{|g(v)|\,|24v^2-5|^2}
       \le \frac{|v|}{(2/5)(24|v|^2-5)^2}<\frac1{1000}.
$$
The two images of $[0,1/2]$ lie in this interval and are disjoint by strict decrease of $g$ on $[2,\infty)$.

Suppose now that $H$ has the property of §1, with exceptional set $E$. If $\Phi_K$ were given by a finite formula then so would be $H$ locally after algebraic substitution. We can move the starting germ to a generic $p$ as above by first continuing in the exterior while avoiding countably many points. Equivalently the same continuation property holds throughout the original connected branch by first joining to a generic point using a path there. Take $p$ outside the preimages of $E$ under **all** finite words in $T_2,T_3$, including the empty word. Perturb both paths with endpoints fixed to avoid this enlarged countable set. One can use short polygonal segments with generic intermediate points inside the chain of disks defining (1). This retains the terminal germs and keeps the paths in the right half-plane.

For an infinite binary word $k_1,k_2,\ldots$ set $B_0=\mathrm{id}$ and $B_n=T_{k_1}\circ\cdots\circ T_{k_n}$. Concatenate $B_{n-1}(\gamma_{k_n})$ for $n=1,2,\ldots$ on successive time intervals tending to time one. The paths shrink geometrically and give a continuous path including its limit $x$. Distinct words give distinct $x$ by the disjoint images of the interval and injectivity. Thus we can choose $x\notin E$, leaving the entire path disjoint from $E$.

At $B_n(p)$ the continued values alternate between $H(p)$ and its reciprocal by (1) and local inversion of the prefix. These are distinct since $|H(p)|>1$. This already contradicts continuity at the endpoint. Moreover the continued derivatives have modulus at least
$$
     1000^n\,|H'(p)|\min(1,|H(p)|^{-2}).
$$
This tends to infinity since $c'(p)\ne0$ and $\Phi_K$ is conformal. A continuation to the endpoint would have bounded derivative along the final part of the path, a contradiction.

## 3. Differential transcendence for the two components

A different argument handles algebraic differential equations of arbitrary order. Take a Möbius coordinate $w$ in which the exterior unit disk is the upper half-plane. Write $C(w)$ for $\Psi_K$ evaluated in this coordinate, and
$$
                  U(w)^2=\frac1{1-4C(w)} .
$$
Use germs at a generic point of the upper half-plane. The simple pole of $C$ at the preimage of infinity gives a simple zero of $U^2$, and a loop there sends $U$ to $-U$.

There are two more continuations.

1. Approach an ordinary cardioid arc with the sign chosen so that $\Re U=1/2$ on the arc. Cross the corresponding real interval into the lower half-plane. There $U$ continues as $1-\widetilde U$ with $\widetilde U(w)=\overline{U(\bar w)}$. Loop around the reflected simple zero of $\widetilde U^2$, then retrace the access path. This gives $2-U$. Combining with the sign change gives $U+2$ and by repetition $U+2m$.
2. Cross through the same cardioid arc but return through an ordinary arc of the circle. There $\widetilde C(w)=\overline{C(\bar w)}$ continues as $-1+1/(16(C(w)+1))$. Thus we obtain a continued germ
$$
            G=h(U),\qquad h(u)=1-\sqrt{D(u)},\qquad
            D(u)=\frac{5u^2-1}{24u^2-5}.                               \tag{2}
$$
The sign on the square root in (2) is whichever sign the path gives. Paths may avoid isolated zeros and poles. Each use of reflection is local on a regular analytic arc away from tangency and cusp.

Let $\partial=d/dw$, $U_j=\partial^jU$ and put
$$
  k=\mathbb C(w),\qquad L=k(U_1,U_2,\ldots),\qquad B=L(U).
$$
Then $U$ is transcendental over $L$. A polynomial over $L$ vanishing at $U$ would vanish at all the $U+2m$ by continuation, since every positive derivative stays fixed. Rational expressions in the derivatives can be continued meromorphically, which is enough for identities.

On $B$ the formal derivative in $U$ fixing $L$ is consequently well defined and commutes with $\partial$, as can be checked on the generators. Continuation in (2) is a differential field isomorphism from $B$ to $B_G=k(G,\partial G,\ldots)$, since every identity of germs continues in both directions. Transport the formal derivative to a derivation $\delta$ on $B_G$ with $\delta G=1$ commuting with $\partial$ and fixing $k$.

The field $B_G(U)$ is finite algebraic over $B_G$ by (2) and contains the $U_j$ by implicit differentiation. Both derivations extend uniquely in characteristic zero. Their commutator vanishes on the base and therefore on the extension. Differentiating (2) gives
$$
 \delta U=V(U),\qquad
 V(u)=\frac1{h'(u)}=\frac{(24u^2-5)^2\sqrt{D(u)}}{u},
 \qquad \delta U_j=\partial^j V(U).
$$

The elements $\partial^j V(U)$ for $j\ge0$ are linearly independent over $L$. In the formal variable $u$ the ratios $V^{(j)}(u)/V(u)$ are rational with leading terms $(-1)^j j!u^{-j}$ at zero, since $V$ has a simple pole. Their distinct pole orders give independence over $L$, preserved under evaluation at the transcendental $U$. The chain rule changes $V^{(j)}(U)$ to $\partial^j V(U)$ by a triangular matrix over $L$ with nonzero diagonal $U_1^j$.

Any algebraic differential equation over $k$ for $U$ now gives a nonzero polynomial relation among positive derivatives only, by taking a coefficient in $U$. Choose such a relation $P(U_1,\ldots,U_s)=0$ of minimal total degree and apply $\delta$. We get
$$
    \sum_{j=1}^s P_{X_j}(U_1,\ldots,U_s)\,\partial^j V(U)=0 .
$$
Every coefficient belongs to $L$ so every one vanishes. At least one of the partial derivatives is a nonzero polynomial of smaller degree, a contradiction.

Thus $U$ is differentially transcendental. The same follows for $C$ since $U$ is algebraic over $k(C)$. Indeed a differentially algebraic germ generates a differential field of finite transcendence degree by differentiating a minimal equation of highest derivative, and an algebraic extension preserves this property. Möbius changes of argument and local functional inversion preserve differential algebraicity. For inversion, exchange the variables and substitute the inverse derivative formulas. This is a rational involution on jets with nonzero first derivative. This proves the assertion for both $\Psi_K$ and $\Phi_K$.

This proof needs only two exposed analytic arcs and a simple pole of the inverse map. For a simply connected exterior excluding $1/4$, it still works if one arc is on the cardioid and the other on any circle $|c-a|=\rho$ with $a\ne1/4$. In fact reflection in this circle replaces $D$ by
$$
 D_a(u)=\frac{q u^2-1}{(|q|^2-16\rho^2)u^2-\bar q},\qquad q=1-4a .
$$
It is nonzero at zero and its coefficient of $u^2$ is nonzero. Therefore $V$ still has a simple pole and the same argument applies. This proof requires actual open arcs accessible from the exterior and does not pass to arbitrary increasing limits of compact sets.

## 4. The full set from fixed point indices

For $M$ there is a different obstruction. We give the argument independently of any local connectivity claim.

Let $c_0$ be a parabolic landing point of a parameter ray. Choose $n$ so that $P_c=f_c^n$ has a multiple fixed point $z_0$ at $c_0$ for $f_c(z)=z^2+c$. Take a small fixed circle $\Gamma$ enclosing that fixed point and no other fixed point at $c_0$. In a punctured neighborhood all roots $z_j$ of $P_c(z)-z$ inside the circle are simple, since the discriminant is polynomial and nonzero at $c=0$. For $c$ outside $M$ all their multipliers $\lambda_j=P_c'(z_j)$ have modulus at least one, since an attracting periodic orbit would attract the finite critical point. Put $I_j=(1-\lambda_j)^{-1}$. Then
$$
 \Re I_j\le\frac12,\qquad
 \sum_j I_j=\frac1{2\pi i}\int_\Gamma\frac{dz}{z-P_c(z)}.
$$
The sum is bounded since the contour avoids the roots even at $c_0$. Hence $|\Re I_j|$ stays bounded on the exterior, while $|I_j|\to\infty$ for every member of the cluster. Consequently
$$
       Q(c)=\sum_j I_j^2,\qquad
       \frac{Q(c)}{\sum_j |I_j|^2}\longrightarrow -1
       \quad(c\to c_0,\ c\notin M).
$$
This $Q$ is single-valued meromorphic at $c_0$. For example $\prod_j(1-\lambda_j)$ is bounded and holomorphic on the punctured neighborhood by symmetry and simplicity, so extends across $c_0$. Multiplying $Q$ by the square of this product also gives a bounded holomorphic function. Thus $Q$ has a pole, say $Q(c)\sim B(c-c_0)^{-m}$ for $m\ge1$. Every limiting direction of exterior points at $c_0$ must satisfy
$$
                       B e^{-im\theta}\in\mathbb R_{<0}.                \tag{3}
$$
In particular there is no open exterior cone, even without knowing the contact order or how the nearby periodic points are paired.

More quantitatively, writing $S=\sum_j |I_j|^2$ gives $|Q+S|=|2\sum_j I_j\Re I_j|=O(\sqrt S)$. In the regular local coordinate $u=(-Q)^{-1/m}$ the exterior directions are within $O(|u|^{m/2})$ of the $m$ rays where $u^m$ is positive. Hence the exterior area in a disk of radius $r$ about $c_0$ is $O_{c_0}(r^{2+m/2})$ by bounded distortion.

By [Schleicher, Theorem 1.1](https://smf.emath.fr/system/files/filepdf/AST_2000__261__405_0.pdf), every periodic parameter ray lands at a parabolic parameter. These angles are dense since they include $j/(2^n-1)$. If $\Psi_M$ extended through any arc of the unit circle, we could choose such an angle in the arc with nonzero derivative of the extension. The image of the exterior side would have an open set of limiting directions at the landing point, contrary to (3). A meromorphic extension is excluded by first shrinking away from poles.

For the direct map, suppose that $\Phi_M$ had the continuation property of §1. Enlarge the exceptional set by all projections of critical points of continued germs, still countably many points. Almost every radial line of $\Psi_M$ lands. Indeed on $1<|w|<2$ the image is bounded and has finite area, so $\Psi_M'$ is square-integrable there by univalence. Almost every radius has finite length image by Fubini and Cauchy–Schwarz. No given boundary point $a$ can be the endpoint for a set of positive angular measure. The function
$$
                 B_a(\xi)=\xi(\Psi_M(1/\xi)-a)
$$
is bounded and nonvanishing in the unit disk, including its removable value at zero. Its log modulus has a fixed circular mean, excluding radial limit zero on a set of positive measure by Fatou's lemma applied to $\log(\|B_a\|_\infty/|B_a|)$.

Choose a landing ray whose entire image, including its endpoint, misses the enlarged countable set. Each exterior point excludes at most one angle, and the preceding argument handles the endpoints. Reach the ray by a path in the exterior avoiding the same set and continue to its endpoint. The resulting germ has nonzero derivative. Its local inverse continues $\Psi_M$ at the corresponding point of the unit circle by uniqueness on the approaching ray, which is impossible. This proves failure of the criterion for $\Phi_M$ as well as $\Psi_M$.

## 5. A scalar consequence and its limit

For $X=K,M$ and real $t$ near zero define
$$
       C_X(t)=\operatorname{cap}\left(\left\{\frac{c}{1-tc}:c\in X\right\}\right).
$$
Both sets are symmetric under conjugation. For real $a=1/t$ sufficiently large let $b=\Phi_X(a)$. The inverse change is $c=z/(1+tz)=a-a^2/(z+a)$. The real disk transformation $v\mapsto(bv-1)/(b-v)$ sends $b$ to infinity. Applying it to $\Phi_X(c)$ and reading the coefficient of $z$ gives
$$
  C_X(t)=\frac{a^2\Phi_X'(a)}{\Phi_X(a)^2-1},\qquad
  \frac{d}{dt}\log\frac{\Phi_X(1/t)-1}{\Phi_X(1/t)+1}=-2C_X(t).
$$
These expressions continue analytically through $t=0$ as germs. In particular
$$
     \frac{\Phi_X(1/t)-1}{\Phi_X(1/t)+1}
                 =\exp\!\left(-2\int_0^t C_X(s)\,ds\right).
$$
By §1, if the capacity had a finite formula as a germ, so would the direct map with primitives allowed. This contradicts §§2 and 4. The same identity shows that $C_K$ is differentially transcendental, by §3 and closure under primitives and exponentiation.

For the full set the capacity at $t=0$ is exactly one, from the normalization of the quadratic parameter uniformization. Thus failure of a formula for an entire germ can coexist with an elementary value at the target. None of these arguments proves a restriction on the single area constant.
