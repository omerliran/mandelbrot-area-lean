# Uniform separation and shape of inverse multiplier charts

31 December 2026. We check the two points raised in Scout's symmetry argument and use satellite disks to rule out degeneration in the family of normalized charts. The upper bounds in §1 are verified in Lean. The remaining arguments are informal. They give a sharp aggregate satellite tail and an area formula from products of positive boundary data. We do not have an independent evaluation of those data.

## 1. The check for fact (B) and the denominator step

For each attracting component $U$ let $g_U$ be its inverse multiplier, $a_U=g_U(0)$ and $s_U=|g_U'(0)|$. The Lean theorem [uniform_chart_bounds](MandelbrotArea/UniformChartBounds.lean) gives absolute $1<S<T$ and $C>0$ such that every $g_U$ extends analytically to $|z|<T$ and
$$
       |g_U(z)-a_U|+|g_U'(z)|\le C s_U \qquad(|z|\le S).             \tag{1}
$$
This proves the uniformity in fact (B). In Lean the extension is a [Sheet](MandelbrotArea/SheetBasis.lean) agreeing with the original function on the unit disk. It includes the existence of a periodic point of the stated iterate with multiplier $z$ everywhere in the extension disk. The proof combines [uniform regularity](MandelbrotArea/StationaryRegularity.lean), [extension](MandelbrotArea/SheetExtension.lean), [omission](MandelbrotArea/SheetShape.lean), [growth](MandelbrotArea/SheetGrowth.lean), the conformal radius identity and a Cauchy estimate.

Here are the estimates from [VelocityPairs §2](VelocityPairs.md#2-inverting-at-a-contact) in the form we need. Write $\epsilon_U=1$ if $g'_U(1)=0$, zero otherwise, and $G_U=(g_U-a_U)/g'_U(0)$. Then on a common smaller disk of radius $S_1>1$,
$$
     G'_U(z)=(1-z)^{\epsilon_U}k_U(z),\qquad
      |\log k_U(z)|\le C_1,\qquad \log k_U(0)=0.                     \tag{2}
$$
In fact any zero of $g'_U$ in the extension disk must be at $1$. At $w\ne1$ all marks of the appropriate iterate of multiplier $w$ are simple as periodic points. Thus there are finitely many local analytic branches and one has $\lambda(g_U(z))=z$ locally by analytic uniqueness, where $\lambda$ is its multiplier. Differentiate. The possible zero at $1$ is simple by univalence on the inner disk, since local mapping degree at least three would cause overlap between two inward sectors. Consequently $k_U$ is zero-free and bounded from above on $|z|\le S$ by (1) on the outer circle. For a common upper bound $K>1$ apply Harnack to $\log(K/|k_U|)$, whose value at zero is $\log K$. This bounds $1/k_U$ on a smaller disk. Cauchy and integration of $k_U'/k_U$ give (2).

For every primitive root of unity $\zeta$ of order $q>1$, let $V$ be the [direct satellite](MandelbrotArea/AllSatellites.lean) of $U$ at $\zeta$. The [contact law](RadialSum.md#the-original-multiplier-up-to-the-boundary) gives
$$
        g_V(1)=g_U(\zeta),\quad
        g'_V(1)=-\frac{\zeta}{q^2}g'_U(\zeta),\qquad
        s_V\asymp q^{-2}s_U|1-\zeta|^{\epsilon_U}.                   \tag{3}
$$
Indeed the derivative of $V$ at $1$ is nonzero so (2) applies with $\epsilon_V=0$. In normalized parent coordinates a tangent disk in the child has center and radius
$$
             G_U(\zeta)+\frac{\rho}{q^2}\zeta G'_U(\zeta),
                  \qquad \frac{\rho}{q^2}|G'_U(\zeta)|              \tag{4}
$$
for some absolute $\rho>0$, by (1)–(3) and the tangent disk argument of VelocityPairs. It is disjoint from $G_U(\mathbb D)$.

For [Scout's symmetry proof](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:5775045b4f8e049c547624af258de9a17edb8c55661d3bb9eef73c2aeee2d6fd), take the primitive parent and its image as in Step 1 there, and satellites at the angles tending to the chosen interior rational angle. Both parent derivatives are bounded away from zero on the respective small arcs. Diameters are comparable to conformal radii by (1) and the derivative at the center, and the map is locally bi-Lipschitz. By (3),
$$
                       (q'_n)^{-2}\asymp s_{N_n^*}
                          \asymp s_{N_n}\asymp q_n^{-2}.
$$
Thus Steps 2 and 3 can be replaced by this estimate, valid for all sufficiently large $n$. In particular Step 4 can take consecutive integers without selecting a subsequence. This check takes the component correspondence and the other inputs of that argument as hypotheses.

There is also a proof of the lower bound at the child root using only an interior tangent disk in the fixed parent. Choose such a disk of center $b$ and radius $r>0$ at the contact, with $r$ uniform on a compact smooth parent arc. Then $u(w)=\log(|g_V(w)-b|/r)$ is positive harmonic on $\mathbb D$ and $u(1)=0$. Harnack on the real radius and Koebe quarter at the child center give
$$
         |g'_V(1)|/r\ge -\partial_r u(1)
           \ge u(0)/2\ge\tfrac12\log(1+s_V/(4r)).
$$
Here $\partial_r$ is the outward radial derivative. Since $s_V$ is bounded this already gives $|g'_V(1)|\gtrsim s_V$ on that arc.

## 2. Limits cannot have double points on the circle

Take the closure of the normalized charts $G_U$ in the topology of local uniform convergence on $|z|<S_1$, passing to a constant value of $\epsilon_U$. The family is compact by (1). Every limit $G$ has $G'(0)=1$, is univalent inside and still satisfies (2). Every disk (4) with $G$ in place of $G_U$ is disjoint from $G(\mathbb D)$ by passage to the limit: an interior point of intersection would persist.

We claim $G$ is injective on $\overline{\mathbb D}$. A boundary point cannot map into the open image by the continuity of the inverse in that image. At a possible double boundary point the two local inward images cannot overlap. A cusp of degree two covers every sufficiently small sector away from one ray in the sense that each closed cone avoiding that ray is covered near the point. This follows by taking the local square root coordinate. A smooth point covers cones strictly inside its inward half-plane. Hence both preimages must be smooth and the inward tangent half-planes must be opposite.

At least one preimage $\alpha$ differs from $1$. If it is a root of unity, (4) at $\alpha$ immediately conflicts with the opposite inward half-plane. Otherwise choose distinct reduced fractions $p/q$ approximating its argument in turns with error at most $1/q^2$. The disks (4) lie within $O(q^{-2})$ of the alleged double value and have radii bounded below by a positive multiple of $q^{-2}$. Translate by the double value and dilate by $q^2$. On a subsequence these disks tend to a disk of positive radius. But on this scale every compact subset of either open half-plane is eventually in the rescaled image, by local invertibility at the two smooth points. The limiting disk cannot avoid both. This contradiction proves the claim.

For charts with $\epsilon_U=0$, all limits have nonvanishing derivative on the closed disk. Consequently these charts are **univalent on a common disk of radius strictly greater than one**. Otherwise take collisions with both arguments approaching the closed disk, and pass to a converging subsequence of charts and arguments. Distinct limiting arguments contradict injectivity, and coalescing arguments contradict nonvanishing of the limiting derivative by the divided difference. The same compactness gives uniform two-sided Lipschitz bounds on a smaller such closed disk in normalized coordinates.

## 3. No loss of the cubic opening at a cusp

For $\epsilon_U=1$ consider all the limits $G$ of §2, including the original charts. On a common enlarged disk write
$$
         G(z)=G(1)+A R(z)^2,\quad A=G''(1)/2,\qquad
                         R(1)=0,\quad R'(1)=1.                      \tag{5}
$$
Indeed $|A|\asymp1$ by (2). The analytic quotients $(G(z)-G(1))/(A(z-1)^2)$ are nonzero on the closed disk, also at $1$ by continuation, and form a compact family there. They remain nonzero in a common neighborhood. Take the square root with value one at $1$ and multiply by $z-1$. The same divided difference argument gives univalence and uniform two-sided Lipschitz bounds for $R$ on a common enlarged disk. In fact $R$ is injective on the closed disk by $G$, and $R'$ never vanishes there by (2) and the normalization.

In the $R$ coordinate near zero, writing $x+iy$ for the coordinate, the image of the unit disk is locally to the left of
$$
        x=-\kappa y^2/2+O(y^3),\qquad
        \kappa=1+\Re R''(1)=1+\Re\frac{G'''(1)}{3G''(1)}.
$$
We have the uniform lower bound
$$
                           \kappa\ge\frac{\rho}{2\pi^2}.             \tag{6}
$$
For $t=2\pi/q$, $\zeta=e^{it}$, $u=\lambda/q^2$ with $0<\lambda<2\rho$, the point $G(\zeta)+u\zeta G'(\zeta)$ lies in (4). After subtracting $G(1)$ and dividing by $A$, one square root is
$$
                R(\zeta)+u\zeta R'(\zeta)+O(u^2/t).
$$
It must stay outside $-R(\mathbb D)$ by (5). Its imaginary part is $t+O(t^2)$ and its real part is $-\kappa t^2/2+u+O(t^3)$, which therefore cannot exceed $\kappa t^2/2+O(t^3)$. Send $q\to\infty$ and then $\lambda\uparrow2\rho$ to prove (6).

In particular there is a uniform inverse estimate
$$
                  |G(z)-G(w)|\gtrsim |z-w|^3
                   \qquad(z,w\in\overline{\mathbb D}).
$$
Near the cusp, (6) implies $-\Re R(z)\gtrsim |R(z)|^2$ inside and up to the boundary. Hence $|R(z)+R(w)|$ dominates $|R(z)|^2+|R(w)|^2$. Use (5) and the lower Lipschitz bound of $R$. All other pairs are controlled by compactness, injectivity and nonvanishing of the derivative off the cusp.

## 4. Curvature at an attachment

At a smooth point put $K_U(\zeta)=\Re(1+\zeta g''_U(\zeta)/g'_U(\zeta))$. These quantities are uniformly bounded on the circle away from the actual zeros, even arbitrarily close to one, by (2), Cauchy and $\Re(-\zeta/(1-\zeta))=1/2$ for $|\zeta|=1$, $\zeta\ne1$. For every parent and child as in (3),
$$
                  K_V(1)+\frac{K_U(\zeta)}{q^2}
                                      \ge\frac{\rho}{\pi^2}.         \tag{7}
$$
Use the coordinate $(c-g_U(\zeta))/(\zeta g'_U(\zeta))$. The local parent boundary is $x=-K_U(\zeta)y^2/2+O(y^3)$, the child boundary is $x=q^2K_V(1)y^2/2+O(y^3)$ by (3), with the child interior to the right. Here parent, child and $q$ are held fixed. Take roots $\zeta'=\zeta e^{it}$ of order $Q\to\infty$ with $t=2\pi/(qQ)$ by choosing $p' q-p Q=1$ for $\zeta=e^{2\pi i p/q}$. The points from the other satellite disks
$$
                   g_U(\zeta')+\lambda\zeta' g'_U(\zeta')/Q^2,
                         \qquad 0<\lambda<2\rho
$$
lie outside $V$. They have coordinates $y=t+O(t^2)$, $x=-K_U(\zeta)t^2/2+\lambda/Q^2+O(t^3)$. Compare with the child graph, divide by $t^2$ and take the two limits as in §3. This proves (7). In particular the curvature at the incoming root in a satellite chart is positive with a uniform lower bound once $q$ is large enough.

## 5. A sharp estimate summed over all parents

Put $dm=dA/\pi$ and $a=m(M)$. By area change and (1), $s_U^2\le m(U)\le C^2s_U^2$. For a fixed $q\ge2$ the sum over the direct children of order $q$ satisfies
$$
                 \sum_{\operatorname{ord}(\zeta)=q}m(V(U,\zeta))
                        \asymp m(U)\,\frac{\varphi(q)}{q^4}.         \tag{8}
$$
Indeed use (3), and for $\epsilon_U=1$ sum the factor $|1-\zeta|^2$ to get $2\varphi(q)-2\mu(q)$ by the elementary primitive root sum, with $\mu$ the Möbius function. This is comparable to $\varphi(q)$ even at $q=2$. By the [joint nullity theorem](swarm/exceptional/ZeroExceptional.lean) $\sum_U m(U)=a$. Summing (8) over all parents and using $\sum_{q\le Q}\varphi(q)\sim3Q^2/\pi^2$ gives
$$
        \sum_U\sum_{\operatorname{ord}(\zeta)\ge Q}m(V(U,\zeta))
                                          \asymp \frac{a}{Q^2}.
$$
The constants are independent of the parent periods. This comparison counts each direct child once by uniqueness of the parent.

## 6. A nonlinear formula from absolute values alone

For $N=2^l$, $l\ge2$, put $\zeta_j=e^{2\pi i(j+1/2)/N}$, $0\le j<N$. Every one has order $2N$. Use the positive samples
$$
 B_j=\frac{(2N)^2 |g'_{V(U,\zeta_j)}(1)|}{|1-\zeta_j|^{\epsilon_U}},
 \quad b=\left(\prod_j B_j\right)^{1/N},\qquad
 l_k=\frac2N\sum_{j=0}^{N-1}\zeta_j^{-k}\log B_j
                           \quad (1\le k<N/2).
$$
Define $p_i$ for $0\le i<N/2$ by Taylor expansion to that order,
$$
      p_i=[z^i](1-z)^{\epsilon_U}
                 \exp\left(\sum_{1\le k<N/2} l_k z^k\right).
$$
These are finite polynomial operations on the $l_k$. There is an absolute $\theta<1$ such that
$$
           \left|m(U)- b^2\sum_{0\le i<N/2}\frac{|p_i|^2}{i+1}\right|
                                  \le C\theta^N m(U).                \tag{9}
$$
Indeed $\log B_j=\log s_U+\Re\log k_U(\zeta_j)$ by (3). By the analytic bound (2), the nonconstant coefficients of $\log k_U$ are $O(S_2^{-i})$ for a common $1<S_2<S_1$. Thus $\log(b/s_U)=O(S_2^{-N})$. The positive modes $l_k$ agree with the Taylor coefficients of the analytic logarithm up to aliases from frequencies of absolute value at least $N-k$, costing $O(S_2^{-(N-k)})$. Summing the errors and the tail proves uniform approximation on the unit disk to $O(S_2^{-N/2})$ for the logarithm, hence also for the exponential. The original derivative series has an equally small discarded tail by (1). Apply Parseval in area and $s_U^2\le m(U)$ to get (9).

The estimate sums directly over all parents, with error $O(a\theta^N)$. The reconstruction uses just the magnitudes and sibling labels with the cusp flag. In [VelocityPairs §1](VelocityPairs.md#1-the-finite-sums) one instead has complex velocities. The absolute values here are essential: a product over all parents before reconstructing each chart would only give the sum of the logarithms, while (9) needs a sum of exponentials. Neither the sharp tail nor this nonlinear formula supplies a second evaluation of the area.
