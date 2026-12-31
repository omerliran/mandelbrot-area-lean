# A dynamical transfer average and the parameter metric

Informal argument for review, 31 December 2026. Put $f_c(z)=z^2+c$, $dm=dA/\pi$, $a=m(M)$. Take $|c|\le3$ and $D=\{|z|<4\}$. On $L^1(D,dm)$ consider the contraction
$$
           T_c q(z)=\sum_{f_c(y)=z}\frac{q(y)}{(2y)^2}
$$
defined almost everywhere. The norm bound follows by change of variables since $f_c^{-1}D\subset D$. In particular $T_c1(z)=1/(2(z-c))$.

Define the functions on the parameter disk
$$
         v_N(c)=\frac1N\int_D
                   \left|\sum_{k=0}^{N-1}T_c^k 1(z)\right|\,dm(z),
       \qquad v(c)=\inf_{N\ge1}v_N(c).                              \tag{1}
$$
The terms **inside** the absolute value are rational functions of $c,z$. The result is
$$
 \boxed{\begin{gathered}
          v_N\longrightarrow v\quad\text{uniformly},\\
          v(g_b(\lambda))
                =|\lambda g_b'(\lambda)|\log(1/|\lambda|)
                              \qquad(0<|\lambda|<1),\\
          v=0\quad\text{elsewhere},\qquad
          a=2\int_{\mathbb C}|\nabla v|^2\,dm .
 \end{gathered}}                                                     \tag{2}
$$
Here $b$ ranges over the superattracting centers, $g_b$ is the inverse multiplier there, and we extend $v$ by zero outside the parameter disk. In the second line $v$ is the reciprocal of the curvature $-1$ hyperbolic density of the component with its center removed. The vanishing on $\partial M$ holds **pointwise**, including when the dynamical Julia set has positive area. No assertion that $v_N$ converge in energy is needed. Below we also give a version with a unit complex phase in the sum in (1).

## 1. What the average measures

For $|t|=1$ let $v_N(t,c)$ be (1) with $T_c^k$ replaced by $t^kT_c^k$, and put $v(t,c)=\inf_N v_N(t,c)$. Use the bilinear pairing between $L^1$ and $L^\infty$. The dual action of $T_c$ is
$$
          U_c\mu(y)=
            \frac{\overline{2y}}{2y}\,\mu(f_c(y)),
$$
where $\mu$ is extended by zero off $D$. Then
$$
 \begin{aligned}
 v(t,c)&=\lim_N v_N(t,c)\\
       &=\max\left\{\left|\int_D\mu\,dm\right|:
                \|\mu\|_\infty\le1,\quad tU_c\mu=\mu\right\}.        \tag{3}
 \end{aligned}
$$
In fact for any contraction $T$ on a Banach space and vector $x$, the norms of $\sum_{k<N} T^kx$ are subadditive. Their quotients by $N$ tend to the distance from $x$ to the closure of $(I-T)X$. Every average equals $x$ modulo this subspace and the averages of elements of the subspace tend to zero by telescoping and approximation. Apply Hahn–Banach for (3). Any admissible $\mu$ is supported in the dynamical filled set $K_c$ up to null sets, by iteration. In particular
$$
                         v(t,c)\le m(K_c).
$$

There is a useful exact rule for changing the input $1$ to any polynomial $P$. Define a linear functional on polynomials by
$$
 \Lambda(1)=1,\qquad
 \Lambda(z^{2j+1})=0,\qquad
 \Lambda(z^{2j})=\frac{t}{2}\Lambda((z-c)^{j-1})\quad(j\ge1).
$$
This is recursion in strictly decreasing degree. Then
$$
       \left|\frac1N\left\|\sum_{k<N} t^k T_c^k P\right\|_1
                         -|\Lambda(P)|v_N(t,c)\right|=O_P(N^{-1})   \tag{4}
$$
uniformly for $|t|=1, |c|\le3$. Indeed $T_c z^{2j}=(z-c)^{j-1}/2$ for $j\ge1$ and $T_c z^{2j+1}=0$. Thus $P-\Lambda(P)$ is $(I-tT_c)R$ for a polynomial $R$ with uniformly bounded coefficients, and the error is at most $2\|R\|_1/N$. For example $\Lambda(z^2)=t/2$ and $\Lambda(z^4)=-tc/2$. Testing by holomorphic polynomials therefore leaves only one unknown norm at each $t,c$.

## 2. Exact evaluation at phase one

Take $\mu$ in (3) at $t=1$. For $|s|<1$ let $h_s$ be the principal solution for the Beltrami coefficient $s\mu$. We use the [measurable Riemann mapping theorem with parameter dependence](https://www.math.uni-bonn.de/ag/ana/WiSe2223/summer_school/Kopp2022.pdf#page=115). Since $U_c\mu=\mu$, $h_s f_c h_s^{-1}$ is holomorphic, first off the critical point by the chain rule, then everywhere by removability of an isolated bounded singularity. At infinity $h_s(z)=z+\beta_s/z+O(z^{-2})$, so the conjugate is $f_{c_s}$ with
$$
                 c_s=c-2\beta_s,\qquad
                    \frac{dc_s}{ds}(0)=-2\int_D\mu\,dm.            \tag{5}
$$
For the derivative use $\bar\partial h_s=s\mu(1+\mathcal B\bar\partial h_s)$ with the unitary plane Beurling transform $\mathcal B$. Inverting by the geometric series in $L^2$ gives holomorphic dependence and $\beta_s=\int_D\bar\partial h_s\,dm$ by the Cauchy transform.

If $c\in\partial M$ then $c_s\in M$ since conjugacy preserves the bounded critical orbit. Hence $c_s$ is constant by the open mapping theorem. At a center the same conclusion follows from the finite set of parameters where the critical point returns at its given time. For $c\notin M$ the filled set has zero area, so (3) gives zero as well. For this last standard fact one can also argue directly. Choose a fixed positive Green level below the critical point's level and unequal to any iterated pullback of that level. Its open sublevel is a finite union of disks, by pulling back from a high equipotential without a point of branching on the curves. Each inverse component one step lower maps univalently onto a disk, since the critical value is above our level. Each closure is compactly contained in its parent disk. Iterating the inverse branches gives uniform exponential contraction on the lower disks in their parent hyperbolic metrics by Schwarz's lemma. On each of these finitely many compact sets the distortion of the iterated inverse branches is uniformly bounded by univalent distortion on the parent disk. Each lower disk loses a positive area fraction at the following step, since its closure lies below a regular level and the next level is strictly lower. The uniform distortion propagates a fixed loss to all deeper stages, proving zero area.

It remains to evaluate (3) on a component at $c=g_b(\lambda)$, $0<|\lambda|<1$. Use the analytic chart and the full attracting basin in $K_c$ as in [FilledTip §2](FilledTip.md#2-the-area-in-a-returning-family). The center is never reached along the conjugacy $h_s$, and the attracting cycle persists since attraction on an open neighborhood and its exact period are preserved. Thus $s\mapsto\lambda(c_s)$ is holomorphic to the punctured unit disk. Apply the half-plane Schwarz lemma to a logarithm and use (5) to obtain
$$
         \left|\int_D\mu\,dm\right|
                    \le |\lambda g_b'(\lambda)|\log(1/|\lambda|).
$$

For equality take a local linearizing coordinate $w$ at a point of the attracting cycle, so the period return acts by $w\mapsto\lambda w$. On a small invariant disk in that coordinate use the coefficient $w/\bar w$, with arbitrary value at zero. It is preserved by the return. Extend by pullback along first entries to this disk and by zero off the basin. This gives a measurable invariant $\mu$ of norm one. In the coordinate the solution for $s\mu$ agrees up to a conformal postcomposition with
$$
                      w\longmapsto w|w|^{2s/(1-s)}.
$$
This follows by differentiating, since the real part of $(1+s)/(1-s)$ is positive. It changes the multiplier to $\lambda|\lambda|^{2s/(1-s)}$. The resulting equality in (5) proves the second line of (2).

To see that these cases cover the disk, the [exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean) implies that each connected component of $\operatorname{int} M$ contains an attracting parameter. The entire component then belongs to the same attracting component. Here are details. The critical orbit functions are uniformly bounded there. Along iterates with any fixed residue modulo the period they converge locally uniformly on the component by normal families and uniqueness from the initial attracting neighborhood. The limits give a holomorphic cyclic list. Its multiplier for this return has modulus at most one. Otherwise on a subdisk with modulus strictly larger than one the orbit could converge to that list only by landing exactly, by local expansion. Countably many finite sets of eventually periodic critical parameters cannot contain this subdisk. Hence the multiplier has modulus strictly below one by the maximum principle. The points of the list cannot merge, by local uniqueness of the fixed point of the return and the identity theorem. This proves the assertion.

## 3. Uniformity of the limit and its energy

The parameter dependence of $T_c$ is particularly simple. Apply $T_0$ to the zero extension of the input on the whole plane, translate the result by $c$ and restrict to $D$. This proves strong continuity on $L^1$ by translation continuity, so each $v_N$ is continuous. The limit is continuous too. Within each component use its formula in (2), including the zero limit at its center. The formula tends to zero at the boundary of each fixed component by [extension of the inverse multiplier](MultiplierSheets.md). For a sequence of distinct components the same conclusion follows from
$$
        |\lambda|\log(1/|\lambda|)\le (1-|\lambda|^2)/2,\qquad
        (1-|\lambda|^2)|g_b'(\lambda)|\le\sqrt{m(g_b(\mathbb D))}.
$$
The second estimate follows by centering the chart at $\lambda$ and retaining its linear term in the area formula. Disjointness makes the right side tend to zero. The dyadic subsequence $v_{2^n}$ decreases to $v$ by subadditivity, hence converges uniformly by compactness. Splitting any long average into blocks of a fixed dyadic size and a bounded remainder gives uniform convergence of all $v_N$.

On each punctured component the formula for $v$ gives
$$
        \Delta\log v=-v^{-2},\qquad |\nabla v|^2-v\Delta v=1 .      \tag{6}
$$
Indeed $\log|g_b'|$ is harmonic, and the Laplacian of $\log(|\lambda|\log(1/|\lambda|))$ on the punctured disk is $-1/(|\lambda|\log(1/|\lambda|))^2$. Integrating (6) by parts gives
$$
                   2\int_{g_b(\mathbb D)}|\nabla v|^2\,dm
                                =m(g_b(\mathbb D)).
$$
To verify the boundary terms, in the multiplier coordinate $v$ is $O(1-r)$ with bounded gradient as $r=|\lambda|\uparrow1$, including near any zero of the extended derivative because the modulus has bounded first derivatives from within. At $r\downarrow0$ it is $O(r|\log r|)$ with gradient $O(1+|\log r|)$. The integrated normal flux of $v\nabla v$ is conformally invariant, so both boundary terms vanish. These estimates also allow cutoff on the two ends with vanishing Dirichlet cost, using transition widths comparable to the distance to the end. Thus the zero extension from each component is in $W^{1,2}$, and the sum converges in that space by disjointness and the finite total area. Exceptional nullity proves (2).

## 4. What changes with a complex phase

Fix $c=g_b(\lambda)$ with $0<r=|\lambda|<1$ and let $p$ be the period. Put
$$
     K(t,c)=\sum_{l\ge0} t^l
                \sum_{f_c^l(z)=0}\frac1{((f_c^l)'(z))^2}.
$$
The series is absolutely convergent on the closed unit disk, even with the absolute values taken before the inner summation, by [OrbitPhase §2](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle). In fact a small disk about zero is disjoint from all its forward images and misses the postcritical set. Its inverse disks are disjoint over all depths. Use submean for squared derivatives of the inverse branches. The same reference gives $K(t,c)=1/S(t,c)$ as germs, where
$$
                S(t,c)=\sum_{l\ge0}\frac{t^l}{(f_c^l)'(c)} .
$$

Use the linearizer $L$ of $f_c^p$ at the attracting point approached by $f_c^{np}(c)$, continued to $c$ by the functional equation $L\circ f_c^p=\lambda L$. Both $L(c)$ and $L'(c)$ are nonzero. Indeed the critical orbit does not hit the cycle at a noncentral parameter. On the immediate basin containing the critical point the return in disk coordinates with fixed point zero is a proper disk map of degree two. Only the critical component contributes degree two on the immediate cycle, by the unique critical point. Equivalently use the two-disk inverse description of [BasinWelding](BasinWelding.md) on the cycle, taking the bounded Fatou domains, which are simply connected for connected filled set. The return is $e^{i\gamma}z(z-a)/(1-\bar a z)$ with $|a|=r$ by factoring its two zeros and using properness. Its critical point has modulus $r/(1+\sqrt{1-r^2})<r$. The moduli decrease strictly away from zero, so that point cannot hit the other preimage of zero. The assertion for $L'$ also follows, since no iterate of $c$ is critical. Write
$$
                  \beta=L(c)/L'(c),\qquad \eta=t^p .
$$

For $|t|=1$ and $\eta\ne1$ define
$$
     \mathcal F_{\lambda,\eta}(w)=
        \sum_{n\in\mathbb Z}
              \frac{1-\eta}{\lambda^n-\eta}\,w^n
                 \quad (r<|w|<1),\qquad
     A_t=\frac{t\eta\,\beta K(t,c)}{2(1-\eta)} .                     \tag{7}
$$
The series is normally convergent on this open annulus and its constant term is 1. Then
$$
 \boxed{\displaystyle
     v(t,c)= |A_t|\int_{r<|w|<1}
                   |\mathcal F_{\lambda,\eta}(w)|
                            \frac{dm(w)}{|w|^2}.}                  \tag{8}
$$
At every $p$th root of unity, $K(t,c)=0$ and $A_t$ extends continuously on the unit circle. In (8) use the constant function 1 at these roots. At $t=1$ specifically,
$$
                      A_1=\lambda g_b'(\lambda)/2 .                \tag{9}
$$
In particular $K$ has a nonzero angular derivative there. We give the proof, including the phase in (9).

### The projection to an annulus

Write $u=L/L(c)$ near its zero on the chosen immediate component. Outside the preimages of the cycle, almost every $z\in K_c$ has a unique integer $k$ and $w$ in the annulus $r<|w|<1$ such that
$$
                  u(f_c^{k+pn}(z))=\lambda^n w
                              \quad(n\text{ sufficiently large}) . \tag{10}
$$
Indeed take the times in the correct phase, then shift by whole periods to put the modulus in range. We discard the null set where there is equality at a radius and the null Julia boundary. The integer is locally constant and the coordinate is locally holomorphic, apart from the discarded sets. It changes under $f_c$ by $k\mapsto k-1$, $w\mapsto w$.

For a small open disk in $\mathbb C^*$ one can omit the annulus restriction, considering all possible integers in (10) with $w$ in this disk. Replacing $w$ by $\lambda w$ adds $p$ to $k$. Define the pushforward of the constant differential with phase by
$$
                J_t(w)=\sum_{z,k} t^k\left(\frac{dz}{dw}\right)^2,
                   \qquad Q_t(w)=w^2 J_t(w).                       \tag{11}
$$
The maps in (10) are used locally at the indicated points $z$. The inverse-branch assertion and behavior at branching points are justified below. It follows directly that $Q_t(\lambda w)=\eta Q_t(w)$.

On the annulus the integral of the absolute majorant for $J_t$ is $m(K_c)$ by change of variables, since almost every $z$ occurs once. Hence the $J_t$ are continuous in $t$ on the unit circle in that $L^1$ space. The norm is exactly $v(t,c)$ by (3). To see this, take a bounded measurable function $\nu$ on the annulus. In (10) put
$$
                 \mu(z)=t^k\frac{\overline{dw/dz}}{dw/dz}\nu(w)
$$
and set it to zero off the basin. It satisfies $tU_c\mu=\mu$. Conversely every such coefficient is obtained in this way almost everywhere. Indeed first take its expression on one sufficiently late annular shell in the linearizing disk using $u=\lambda^n w$, and divide out the phase and derivative factors. All subsequent shells give the same $\nu$ by the return equation. Pullback from a sufficiently late shell then gives the formula at almost every $z$, since there are only countably many possible times. In particular $\int\mu\,dm=\int J_t\nu\,dm$ on this annulus, proving the norm assertion.

### The pole and the Laurent coefficients

To verify (11) take a disk $B$ in $\mathbb C^*$ whose closure is disjoint from its distinct translates $\lambda^j\bar B$ and contains no point of the list $\lambda^\mathbb Z$ except possibly its center. Lift it for all large $n$ by the local inverse of $u$ at the cycle point, using argument $\lambda^n w$. The postcritical values on this lift can occur only over $w\in\lambda^\mathbb Z$. Indeed the sufficiently late critical orbit in this phase has coordinate $\lambda^l$ by $u(c)=1$, and any finite initial segment is disjoint from the shrinking disks eventually. Over a disk avoiding the list the inverse germs of (10) therefore extend univalently across the disk. For each germ take $n$ so large that $k+pn\ge0$ and invert this iterate there. The different choices agree by analytic continuation and the functional equation. The images in the $z$ plane are disjoint, since a point fixes its coordinate modulo powers of $\lambda$, and equality at a point gives the same inverse by local uniqueness. This gives at most countably many sheets. Summability of their areas gives local uniform convergence by submean on their derivatives.

For a disk centered on a listed point take the same lifts, with at most one critical value. Every ramification is simple since the critical point never returns to itself. Inverse germs over the punctured disk lie on sheets of degree one or two over the disk. Indeed inversion of a sufficiently long finite iterate gives this continuation, with the two branches interchanged at a simple critical point, and increasing the time gives the same sheets. Again different sheets have disjoint images. The absolute majorant is integrable, so $J_t$ has at most a simple pole. The integral over a compact circle around the pole can be taken termwise by the inverse-branch estimate off that point.

At $w=1$ the branching points are precisely $f_c^l(z_*)=0$, $l\ge0$, with $k=l+1$. The map near $z_*$ has expansion
$$
             w=1+\frac{((f_c^l)'(z_*))^2}{\beta}
                     (z-z_*)^2+O((z-z_*)^3).
$$
Each inverse pair contributes $t^{l+1}\beta/(2((f_c^l)'(z_*))^2)$ to the residue of $J_t$, hence also of $Q_t$. The total is $t\beta K(t,c)/2$.

Let $a_n$ be the Laurent coefficients of $Q_t$ on $r<|w|<1$. On $1<|w|<1/r$ the corresponding coefficients are $\eta^{-1}\lambda^n a_n$. Crossing the intervening circle and using the residue at 1 gives
$$
              (\eta^{-1}\lambda^n-1)a_n=t\beta K(t,c)/2
                      \qquad(n\in\mathbb Z).                       \tag{12}
$$
This proves (7)–(8) for $\eta\ne1$. When $\eta=1$, (12) at $n=0$ gives $K(t,c)=0$ and the other equations give a constant. Its continuous dependence follows from the $L^1$ continuity already shown, by extracting the constant coefficient with annular integration.

Finally at $t=1$ use $\nu(w)=w/\bar w$ in (11). The resulting $\mu$ is precisely the coefficient of the radial stretch of §2 in the $u$ coordinate. Thus
$$
       2A_1\log(1/r)=\int_D\mu\,dm=\lambda g_b'(\lambda)\log(1/r)
$$
by (5). This proves (9). The sign and factor also agree with the double-pole coefficient obtained by normalizing [Levin's transfer identity (9)](https://arxiv.org/pdf/math/0702011#page=5) to right hand side 1 after adding the constant differential.

## 5. The singularity in the phase at every resonance

There is a logarithmic second difference in the **norm**, even after the singular factors in the analytic functions have canceled. At every $\zeta^p=1$,
$$
 \boxed{\displaystyle
     \lim_{s\to0}
     \frac{\log v(\zeta e^{is},c)+\log v(\zeta e^{-is},c)
                            -2\log v(\zeta,c)}
          {s^2\log(1/|s|)}
                  =\frac{p^2}{2\log(1/|\lambda|)} .}               \tag{13}
$$
The same limit holds with logs replaced by the values divided by $v(\zeta,c)$.

First $S(t,c)$ continues meromorphically through the unit circle with at most simple poles there at $t^p=1$. Indeed for $0\le j<p$ let $\psi_j=f_c^j\circ L^{-1}$ using the inverse at the attracting cycle. For large $n$,
$$
       \frac1{(f_c^{np+j})'(c)}
              =\frac{\lambda^{-n}}{L'(c)}
                  \frac1{\psi_j'(\lambda^n L(c))}
              =b_{-1,j}\lambda^{-n}+b_{0,j}+O(r^n).
$$
Taylor expansion at zero proves this, with the derivatives $\psi_j'(0)$ nonzero. The reciprocal $K$ continues meromorphically as well and has no poles on the circle by boundedness from within. Since $K$ vanishes at every $p$th root by §4, these zeros are simple. Thus $A_t$ in (7) is holomorphic and nonzero near each such root.

Put $\delta=1-\eta$, with $|\eta|=1$. We claim that as $\eta\to1$,
$$
     \int_{r<|w|<1} |\mathcal F_{\lambda,\eta}(w)|
                           \frac{dm(w)}{|w|^2}
        =2\log(1/r)+\tfrac12|\delta|^2\log(1/|\delta|)
                               +O_\lambda(|\delta|^2).               \tag{14}
$$
Write $\mathcal F=1+\delta G$ so $G$ has zero constant Laurent coefficient. On the annulus,
$$
               G(w)=\frac{\eta^{-1}}{w-1}
                            +\frac{\lambda}{w-\lambda}+O_\lambda(1).
$$
Indeed subtract $-\eta^{-1}$ in the coefficients at positive degrees and $\lambda^j$ in those at degrees $-j<0$. The differences give uniformly summable series up to both boundary circles. In particular the integral of $G$ in (14) with its complex values is zero.

Remove disks of radii $C_\lambda|\delta|$ about the two poles, with a sufficiently large constant. In these disks the integral of $|1+\delta G|-1-\Re(\delta G)$ is $O_\lambda(|\delta|^2)$ by the simple pole bounds. Elsewhere use
$$
           |1+u|-1-\Re u=\tfrac12(\Im u)^2+O(|u|^3).
$$
The cubic error integrates to $O_\lambda(|\delta|^2)$. In the quadratic term only the squared pole at each end contributes a logarithm, since the cross errors are locally integrable after dividing by $|\delta|^2$. At either pole $w_0$ its residue has modulus $|w_0|$, canceling the weight there after squaring. At distance $d$ from the pole in a small fixed neighborhood, the angles inside the annulus form a half circle up to errors of length $O_\lambda(d)$. The integral of the squared sine on a half circle with **any** phase shift is $\pi/2$. With $dm=dA/\pi$ and the Taylor factor $1/2$, each end therefore contributes $|\delta|^2\log(1/|\delta|)/4$. Variation of the area weight over distance $d$ gives only the error term. This proves (14).

Now $|\delta|=p|s|+O_p(|s|^3)$, and the contribution of $\log|A_t|$ to the symmetric second difference is $O_c(s^2)$. This proves (13) and the assertion for the values.

## 6. What can be recovered by summing

By (2), for a unit direction $e$ define $I_N(h,e)=\int |v_N(c+he)-v_N(c)|^2\,dm(c)$ with zero extensions. Then
$$
                a=2\lim_{h\downarrow0}\lim_{N\to\infty}
                        \frac{I_N(h,1)+I_N(h,i)}{h^2}.              \tag{15}
$$
Indeed first use uniform convergence on a bounded disk, and then $L^2$ convergence of difference quotients for $W^{1,2}$ functions. This order of limits avoids differentiating rational functions at moving poles.

The derivative in (9) and the singularity (13) are distinct data. Formula (9) implies
$$
       v(1,c)=\frac{|\beta|}{p}\log(1/r)\,|\partial_t K(1,c)|.
$$
In contrast (13) depends only on the period and multiplier modulus. The logarithm in (14) comes from the two sides of **one pole modulo scaling**. The proof is for a fixed parameter. In fact the coefficient in (13) is not even integrable in parameter area on the main component, by using any closed angular arc away from $1$ and taking $r\uparrow1$ in $dm(c)=|g_0'(\lambda)|^2dm(\lambda)$. So simply averaging those second differences as an integrable asymptotic is invalid.

One can recover the same metric from this singularity. Write $C(c)=p^2/(2\log(1/|\lambda|))$ for (13). On every punctured component
$
                     v(c)|\nabla\log C(c)|=1
$
by differentiating in the multiplier coordinate. Hence this recovery also needs the variation of the phase coefficient with the parameter.

Finally (6) holds on any disjoint collection of conformally parametrized disks with the same metric construction and boundary regularity. It gives their own area by the same integration. The specific information of the quadratic family in (15) resides in (1) and the simultaneous dependence of $T_c$ on $c$. Formula (4) eliminates the other polynomial inputs but does not give an independent normalization for the energy in (15). No finite evaluation of this energy or Lean verification of these arguments is claimed.

[PhaseTimes](PhaseTimes.md) uses (8) to bound the continuation of an orbit series and locate the remaining error in two root averages.
