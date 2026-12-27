# A boundary obstruction to positive area at finite amplitude

Informal proof, December 27, 2026. Write $dm=dA/\pi$, $a=m(M)$ and take the balanced realization of $t\mathbf1_M$ in [Transfer](Transfer.md) with operator $A_t$, marks $i_t,j_t$ and mass $b_t$. Write
$$
 X_M(z)=\int_M\frac{dm(w)}{|z-w|^2},\qquad
 U_t(z)=\log(1+\|(z-A_t)^{-1}i_t\|^2).
$$
We only ask for identities at sufficiently large $|z|$. At the pure endpoint $t\to\infty$, $U_t\to X_M$. For disks, $U_t$ is exactly the corresponding potential of an annulus at every finite amplitude, and the annular area computes $b_t$.

**Theorem.** For $M$ and all sufficiently large finite $t$, there is no measurable compactly supported density $0\le g\le1$ with
$$
                     U_t(z)=\int\frac{g(w)\,dm(w)}{|z-w|^2}.            \tag{1}
$$
In fact $X_M-U_t$ is not the potential of any compactly supported positive measure. The limit $D(z)=\lim_{t\to\infty}t^2(X_M(z)-U_t(z))$ exists and is not the potential of any compactly supported finite complex measure.

This excludes an evaluation by removing a region of area $a-b_t$ from $M$ while matching the exterior observable. The proof combines the crossing equation of [Crossing](Crossing.md) with the quadratic opening between two attracting components. It gives no exclusion of a closed form for $a$.

## 1. The kernel of the limiting defect

Use inner products linear in the first slot. Let $R>2$, $O=M^\circ$, and on $O\times O$ put
$$
 L(z,w)=\frac1{R^2-z\bar w}
       \exp\!\int_{D_R\setminus M}
            \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)},\qquad K=L^2 .       \tag{2}
$$
Here $D_R$ is the open disk of radius $R$ centered at zero. Write $\mathcal H$ for the Hilbert space with reproducing kernel $K$ and $Z$ for multiplication by the coordinate on it. We use the endpoint identities in [Crossing §§4–6](Crossing.md). In particular $L$ is the kernel for the pure endpoint sector, with constant $1$ corresponding to the mark $i$, and coordinate multiplier $T$ of spectrum contained in $M$. The space $\mathcal H$ is the quotient of the tensor square by the kernel of restriction to the diagonal. Hence $1\in\mathcal H$ and $Z$ is bounded, with spectrum contained in $M$. For the latter assertion the resolvents of $T$ on the first factor preserve the kernel of diagonal restriction because they multiply by resolvent functions.

The coefficient law at infinity is
$$
       D(z)=\|((z-Z)^{-1})^*1\|_{\mathcal H}^2.                       \tag{3}
$$
Here are details of that passage to the limit. In the triangular splitting of $A_t$ at its exterior cyclic space put $T_t$ for the first diagonal block, $C_t$ for the crossing from the second to the first, and $D_t=z-T_t$. Then
$$
 [T_t^*,T_t]=i_t i_t^*+C_t C_t^*,\qquad \|C_t\|_{\rm HS}^2=a-b_t.
$$
The exterior determinant in [Crossing §5](Crossing.md) reads
$$
 e^{X_M(z)}=\det(I+(D_tD_t^*)^{-1}[T_t^*,T_t]).
$$
The ratio after removing the $C_t C_t^*$ term is
$$
             e^{U_t(z)-X_M(z)}=\det(I-C_t^*(D_t^*D_t)^{-1}C_t).
$$
By [Crossing (1)](Crossing.md), $t^2\|C_t\|_{\rm HS}^2\to\|1\|_{\mathcal H}^2\le a^2$. The normalized crossings $-t C_t$ are the minimum norm vectors for the function $1$ in the analogous two-factor model at finite $t$. In more detail, they pair to $1$ with all tensors of the two normalized evaluation vectors at the same point, by (4) there. The Gram matrices of these pairs and of their images by words in the two operators and adjoints converge to the pure ones. This follows by the subsequence extraction of §5 there, including that the limiting evaluation spans reduce the limiting operators and the pure sectors are identified by their polynomial Gram matrices. For any fixed finite linear combination of the diagonal tensors approximating $1$ at the endpoint, the squared error of the corresponding approximation to $-t C_t$ therefore tends to the endpoint squared error, by the pairings and convergence of norms. This proves convergence also after applying the adjoint first-factor resolvent at large $z$, by the uniformly convergent geometric series. In the limit this adjoint on the diagonal span represents $((z-Z)^{-1})^*$. Expanding the trace log to first order gives (3), since the other terms are $O(t^{-4})$ before rescaling. All convergence here also holds on polarizing near infinity, hence coefficientwise.

If $D$ were the potential of a finite complex measure $\nu$ supported on $M$, expansion would give, for all polynomials $p,q$,
$$
       \langle q(Z)^*1,p(Z)^*1\rangle_{\mathcal H}
                         =\int p\bar q\,d\nu .                        \tag{4}
$$
In particular $\langle p,1\rangle_{\mathcal H}=\int p\,d\nu$. By uniqueness of mixed moments on a compact plane set $\nu$ is real, possibly signed.

## 2. What representing the constant forces near the boundary

Here it suffices to have a finite complex measure $\eta$ on $M$ with
$$
                    \langle p,1\rangle_{\mathcal H}=\int p\,d\eta
                        \quad\text{for polynomials }p .                \tag{5}
$$
Such an identity extends to functions holomorphic on a neighborhood of $M$. Indeed approximate on a slightly larger closed equipotential by polynomials. Convergence in $\mathcal H$ follows by applying the holomorphic calculus at $Z$ to the constant and using an intermediate equipotential contour.

Enlarge $M$ to nested closed exterior equipotentials $M_l\downarrow M$, inside $D_R$. Define $K_l$ by (2) with $M_l$ in place of $M$. The kernels increase in positive kernel order on $O$ to $K$. In fact the quotient $K/K_l$ is an exponential of a positive kernel and dominates $1$ in that order. The corresponding positive contractions $B_l$ on $\mathcal H$ satisfy
$$
       B_l K(\cdot,w)=K_l(\cdot,w),\qquad B_l\longrightarrow I
                      \text{ strongly}.
$$
Define their forms on finite sums of sections. Kernel inequalities give the contractions, and convergence of forms on the dense span implies strong convergence since $(I-B_l)^2\le I-B_l$. The sections on the right are holomorphic past $M$. For fixed $z\in O$, $K_l(z,\cdot)\to K(z,\cdot)$ uniformly on $M$ by (2), since $z$ is at positive distance from the shrinking difference and $1/|w-\xi|$ has uniformly absolutely continuous integrals on bounded sets. The same holds uniformly on any pair of separated compact subsets of $M$, by splitting the integration near the two points. Thus
$$
                   \int K(w,z)\,d\eta(w)=1\qquad (z\in O) .           \tag{6}
$$

Suppose an open patch $U$ disjoint from the support of $\eta$ contains a boundary point of an attracting component. Take $U$ inside $D_R$. For $z\in U$ and $n\ge0$ define
$$
     h_n(z)=\int \frac{K(z,w)}{(\bar z-\bar w)^n}\,d\bar\eta(w).
$$
Use (2) also for $z$ outside $M$. Away from the support, these functions are locally Hölder of every exponent $\gamma<1$. In the exponent, on compact subpatches split the $\xi$ integral near $z$ and near $w$ where the points are separated. Subtracting two Cauchy kernels a distance $d$ apart on the first part costs $O(d\log(2/d))$ in $L^1$ by splitting at $2d$. On the other part the cost is $O(d)$ after integration. In distributions,
$$
    \bar\partial h_n=-(n+2\mathbf1_{\mathbb C\setminus M})h_{n+1},
                      \qquad h_0=1\quad\text{on }O\cap U .             \tag{7}
$$
Indeed $\bar\partial_z(1/(z-\xi))=\pi\delta_\xi$, giving the second term by differentiating (2). The chain rule follows by local mollification, since the exponent is continuous with locally bounded $\bar\partial$ uniformly on the separated pairs. Equation (6) gives the constant. Stokes on disks or piecewise smooth domains compactly in $U$ is valid by mollification, using uniform convergence of the functions and local $L^1$ convergence of their $\bar\partial$ derivatives.

We first show that $h_1(c)=0$ at every satellite attachment $c\in U$. Write $V(r)$ for the ordinary area of $B(c,r)\setminus M$. One has $0<V(r)=O_c(r^3)$ since $c$ is a boundary point with two opposed interior tangent disks. The two smoothly touching components supply these disks. Suppose $h_1(c)\ne0$. By continuity and (7), Stokes applied to $h_0-1$ gives
$$
            V(r)\lesssim\int_{\partial B(c,r)}|h_0-1|\,|dz|
                         \lesssim V'(r)^{1+\gamma}
$$
for almost every small $r$ and any fixed $1/2<\gamma<1$. For the first inequality rotate the value of $h_1(c)$ to the positive real axis. For the second, $h_0-1$ vanishes on $\overline O$ in the patch, so on each complementary arc it is bounded by a constant times the arc length to the power $\gamma$. The arcs have total length $V'(r)$ for almost every $r$ since $M\setminus O$ is null. Each small circle meets $O$. Integrating the lower bound for the derivative of $V^{\gamma/(1+\gamma)}$ yields $V(r)\gtrsim r^{1+1/\gamma}$, contradicting the cubic upper bound.

Consequently $h_1$ vanishes on all the attracting component boundaries in $U$ by density of rational attachments. Inductively suppose $h_n$ vanishes there for some $n\ge1$. Every point of such a boundary is approached by distinct satellites with diameters tending to zero. On each such component $G$ with closure in $U$, Stokes gives
$$
               n\int_G h_{n+1}\,dm=-\int_G\bar\partial h_n\,dm=0.
$$
Taking averages shows $h_{n+1}$ vanishes at the given point. Thus $h_n(c)=0$ for every $n>0$ at any of these boundary points, whereas $h_0(c)=1$.

This is impossible. The support of $\bar\eta$ is compact in $M$ and avoids $c$. The point $c$ belongs to the unbounded component of the complement of the support, since $M$ is full and $c\in\partial M$. Hence zero is in the unbounded component of the complement of the compact image under $w\mapsto1/(\bar c-\bar w)$. Approximate the reciprocal on that image by polynomials and multiply by the coordinate. Positive powers then approximate $1$ uniformly. Applying the integrals defining $h_n(c)$ gives $h_0(c)=0$, a contradiction.

We have proved that the support of **every** measure in (5) contains the boundaries of all attracting components.

## 3. A contradiction between two limbs

Choose two disjoint closed limbs $A,B$ attached to the main cardioid, for instance at turns $1/3,2/3$. Write $c_A,c_B$ for their root points. The limb minus its root is open in $M$. For every polynomial $q$ vanishing at $c_A$, the function $q\mathbf1_A$ is continuous on $M$ and holomorphic on $O$. Approximate uniformly on $M$ by polynomials $q_j$ using Mergelyan. By (4) the vectors $q_j(Z)^*1$ are Cauchy since
$$
 \|(q_j-q_k)(Z)^*1\|^2\le
                \|\nu\|_{\rm TV}\sup_M|q_j-q_k|^2.
$$
Write $V_{A,q}$ for their limit. Define $V_{B,p}$ similarly when $p(c_B)=0$. The disjoint supports and (4) give
$$
 \langle V_{A,q},V_{B,p}\rangle=0,\qquad
           \langle f,V_{A,q}\rangle=\int_A f q\,d\nu                  \tag{8}
$$
for every $f$ holomorphic on a neighborhood of $M$, again by approximation and the calculus of §2.

By testing against the sections of $K_l$, (8) gives
$$
             (B_l V_{A,q})(z)=\int_A K_l(z,w)\overline{q(w)}\,d\nu(w).
$$
The right hand side extends holomorphically past $M$, so pairing with $V_{B,p}$ and taking limits gives
$$
                0=\int_B\int_A K(z,w)\overline{q(w)}p(z)
                                                  \,d\nu(w)d\nu(z).
$$
Strong convergence and uniform convergence on the separated product justify the two sides. On $B\times A$ the reciprocal of $K$ is a uniform limit of polynomials in $z,\bar w$. Indeed this first holds for every $1/K_l$ by (2), approximating the integral by finite sums of products of rational functions with poles off $M$, then using Runge and the exponential series. It follows for $1/K$ by uniform convergence and nonvanishing on the compact product. Multiplying by these polynomial approximants, which preserves the vanishing requirements in (8), yields
$$
                  \overline{\int_A q\,d\nu}\int_B p\,d\nu=0
$$
for all the indicated $p,q$.

Thus on one of the limbs, say $A$, integration of every polynomial is evaluation at $c_A$ times $\nu(A)$. The measure
$$
                \eta=\mathbf1_{M\setminus A}\nu+\nu(A)\delta_{c_A}
$$
then still satisfies (5). It misses all boundary points of the satellite component inside $A$ other than its root, contrary to §2. Thus (4) is impossible even for finite signed measures.

## 4. Support and conclusion

Suppose the potential of a finite compactly supported complex measure agrees near infinity with a real analytic function on $\mathbb C\setminus M$. Then the measure is supported in $M$. Here is a proof allowing cancellation. On the component reaching infinity where both functions are defined off the two compact sets they agree by analytic continuation. Near any fixed point of $\mathbb C\setminus M$, the real analytic function has Taylor coefficients in $z,\bar z$ at nearby centers bounded by $C\delta^{-j-k}$, uniformly in a smaller neighborhood. Thus at any center $z$ there in the component, for $v=(z-w)^{-1}$,
$$
             \left|\int v^{j+1}\bar v^{k+1}\,d\nu(w)\right|
                          \le C\delta^{-j-k}\quad(j,k\ge0).
$$
For each integer $h\ge0$ the image under $u=|v|^2$ of $|v|^2 v^h\,d\nu$ has moments bounded in absolute value by $C_h\delta^{-2k}$. It is supported in $[0,\delta^{-2}]$, since its Cauchy transform continues through $(\delta^{-2},\infty)$ by the moment series. Indeed on the upper and lower sides the transform equals that series and the distributional $\bar\partial$ of the locally integrable transform detects the measure. The same holds with $\bar v^h$. Testing against functions of the radius and all angular modes now excludes any support with $|v|>\delta^{-1}$. Thus the component cannot approach a point of the support outside $M$. Connectedness of the exterior proves the assertion.

Apply this fact first to (3), which is real analytic off $M$, concluding the claim about $D$. Next apply it to $X_M-U_t$, real analytic off $M$ by the original resolvent. If positive representing measures existed along $t\to\infty$, multiplication by $t^2$ would give positive measures on $M$ of masses $t^2(a-b_t)\le a^2$. A weak subsequential limit would represent $D$, impossible. Finally apply the support fact to $U_t$ in (1). Then $(\mathbf1_M-g)dm$ would represent $X_M-U_t$ by a positive measure, again impossible. More generally the total variations of any signed measures representing $t^2(X_M-U_t)$ must tend to infinity along any unbounded sequence of amplitudes where they exist.

## 5. Geometric inputs

We used the [null boundary and full attracting area](swarm/exceptional/README.md), the [multiplier parametrization and smooth satellite attachments](https://arxiv.org/pdf/math/9905169#page=27), and [separation by rational root ray pairs](https://smf.emath.fr/system/files/filepdf/AST_2000__261__405_0.pdf). At a nontrivial rational internal angle the parent boundary and the child boundary are analytic with nonzero derivative at the contact. Disjointness forces opposite tangent disks after taking the radii small enough. For the shrinking satellites in §2 one may use continuity of the landing map from [local connectivity](https://zenodo.org/records/25542974). The [angular width](TraceMatch.md) of a direct satellite wake tends to zero with its denominator, and the boundary of the limb is covered by the landing image of the closed wake interval. A compact plane set has the same diameter as its boundary. Alternatively the multiplier sheet estimates in [MultiplierSheets](MultiplierSheets.md) suffice for the component diameters used there.

## 6. A finite test for positivity

There is a fixed real polynomial $Q\in\mathbb Q[x,y]$, with $z=x+iy$, for which the moment functional extracted at infinity from $D$ is negative at $Q^2$. The same holds for $t^2(X_M-U_t)$ for all sufficiently large $t$, by coefficientwise convergence. The argument is existential and gives no degree cutoff.

Indeed let $\ell$ be the functional given by the left side of (4) on $p\bar q$. It respects conjugation. If it were nonnegative on real squares it would give a positive semidefinite form $\ell(f\bar g)$ on mixed polynomials. Multiplication by $z$ has seminorm bound $\|Z\|$ there. To see this, decompose $|f|^2$ as a finite sum of $p_j\bar q_j$ with analytic $p_j,q_j$. Then
$$
    0\le \ell(|z^n f|^2)\le C_f \|Z\|^{2n}
$$
by (4)'s left side. These values are log-convex in $n$ by Cauchy–Schwarz on $z^{n-1} f$ and $|z|^2 z^{n-1}f$. This proves the seminorm bound including on null vectors. The same bound holds for multiplication by $\bar z$. Passing to the quotient and completion gives a bounded normal operator of multiplication by $z$ whose spectral measure at $1$ represents $\ell$. That would contradict §4. Thus a fixed real square has negative value, and approximating its finitely many coefficients gives the rational assertion.
