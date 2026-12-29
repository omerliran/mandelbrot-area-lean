# Matching every conjugate pair to a real collision

Informal proof for review, 29 December 2026. Take $P_0(X)=X$, $P_{m+1}=P_m^2+X$, $D=2^m$ and either $Q=P_m+jD^2$ for $j=1,2$. As in [the complex collision law](HeatCurve.md), put
$$
 h_k(x,t)=e^{-t\partial_x^2/(2N)}x^k,\qquad
 F_N(x,t)=e^{-t\partial_x^2/(2N)}(x^N Q(x)).
$$
Here we count just the positive real times $\tau$ with a multiple **real** root $b$ of $F_N(\cdot,\tau)$. Give such a point multiplicity $\lfloor k/2\rfloor$ if its root multiplicity is $k$.

For all sufficiently large $m$ and every integer $N\ge D^6$, these points are in one-to-one correspondence with the upper-half-plane roots $\lambda$ of $Q$. Each has multiplicity one in this counting convention. In particular define
$$
             w(b,\tau)=\frac b2+i\sqrt{\tau-\frac{b^2}{4}} .
$$
Then $|b|<2\sqrt\tau$ and the matching satisfies
$$
 \boxed{\displaystyle |w(b,\tau)-\lambda|\le C N^{-1/3},\qquad
                      |\tau-|\lambda|^2|\le C N^{-1/3}.}           \tag{1}
$$
The constant is independent of $m,N$ and $j$. The proof uses winding on small circles around the original roots in the $w$ plane. This also handles clusters of arbitrarily close squared radii.

If $S_{m,j,N}$ is the sum of the positive times just specified, then
$$
 \left|2 S_{m,j,N}-\sum_{Q(\lambda)=0}|\lambda|^2\right|
       \le C D N^{-1/3},\qquad
 \boxed{\displaystyle\frac{|M|}{\pi}=\lim_m
      \frac{S_{m,2,D^6}-S_{m,1,D^6}}{\log 2}.}                   \tag{2}
$$
The second equality follows from the [shifted root comparison](RotatedRoot.md). The $O(1/D)$ estimate at this choice of $N$ concerns only the comparison with the finite root sums. It does not give that error for the area limit. The scalar in (2) remains unevaluated.

## 1. Total number of events

Both $Q$ are positive on the real axis. For $c\in[-2,0]$ the interval $[c,-c]$ is forward invariant. The polynomial has nonnegative coefficients on the positive axis, and for $c<-2$ its orbit after the first step stays positive. At any real collision $(b,\tau)$ of multiplicity $k$, in coordinates $x=b+\sqrt{t-\tau}\,u$ the leading polynomial after division by $(t-\tau)^{k/2}$ is a nonzero multiple of $h_k(u,1)$. This follows by applying the heat operator for time $t-\tau$ to the Taylor polynomial at the collision. The recurrence
$$
                h_{l+1}=x h_l-(t l/N)h_{l-1}
$$
gives simple real roots of $h_k(\cdot,1)$ by its symmetric tridiagonal matrix with positive off-diagonal entries. Thus on the right all $k$ branches are real by conjugation and uniqueness. On the left all nonzero leading terms give nonreal branches, and if $k$ is odd the unique remaining branch is real. Exactly $2\lfloor k/2\rfloor$ new real roots appear. Collisions off the real line do not affect the count.

For small positive time the cluster at zero contributes $N$ real roots and all the other roots are nonreal. For sufficiently large positive time the same Hermite scaling at infinity gives $N+D$ simple real roots, so there are only finitely many collision times and the total increase of the real count is $D$.

## 2. Exterior spacing at the two targets

We use that the roots of $Q$ have the exterior representation $\lambda_i=\Psi(w_i)$, where $\Psi=\Phi^{-1}$ is the normalized exterior map and each $w_i$ is within $O(D^{-3})$ of its own point of the grid $w^D=-j D^2$. This follows by Rouché from $P_m(\Psi(w))=w^D+O(1)$ near the grid, as in [the exterior comparison](RotatedRoot.md). In particular all roots are simple, have modulus in a compact subinterval of $(0,\infty)$ and their exterior coordinates have mutual distances at least $c/D$.

The derivative estimate $|\Psi'(w)|\gtrsim |w|-1$ for $1<|w|\le2$ follows from disk distortion applied to $1/\Psi(1/z)$, since the disk of radius $1/4$ around zero is in $M$. The quarter theorem applied in disjoint disks of radius $c'/D$ about the $w_i$ gives
$$
        |\lambda_i-\lambda_l|\gtrsim(\log D)/D^2\quad(i\ne l).
                                                                    \tag{3}
$$
This holds for conjugate pairs in particular.

Uniformly in complex centers $z$ and $r>0$, the number of roots of $Q$ in a disk satisfies
$$
         \#\{\lambda:|\lambda-z|\le r\}\ \le\ C(1+D\sqrt r).         \tag{4}
$$
To prove this write $s=(\log(jD^2))/D$, $K_s=\{G\le s\}$ and $\mu_s$ for harmonic measure on its outer equipotential, the image of uniform angle by $\Psi(e^{s+i\theta})$. Its Green function $(G-s)_+$ is bounded by $C\sqrt{\operatorname{dist}(\cdot,K_s)}$ on bounded sets, uniformly for the $s$ in use. Indeed at $|w|>e^s$ Koebe's quarter theorem gives
$$
 \operatorname{dist}(\Psi(w),K_s)\ \gtrsim\
                (|w|-e^s)|\Psi'(w)|\ \gtrsim\ (|w|-e^s)^2
$$
near the circle by the lower distortion estimate above. By Jensen centered at a support point in a disk of radius $r$, integrating the circle means out to radius $4r$, this implies $\mu_s(D(z,r))\le C\sqrt r$. Large radii use total mass one.

The preimages $w_i=\Phi(\lambda_i)$ are within $O(D^{-3})$ of the regular grid on $|w|=e^s$. The disks of radius $c/D$ about them are disjoint and in the domain of $\Psi$. If a disk in the parameter plane contains at least two roots, then for each contained root $\lambda_i$ the quarter theorem gives $|\Psi'(w_i)|\le CDr$ because the image of its small disk omits the other root at distance at most $2r$. By distortion the arc of angular length $c'/D$ about the corresponding grid point maps inside $D(z,C'r)$. The arcs are disjoint for small fixed $c'$, so the preceding harmonic measure bound gives (4).



## 3. Reading the real roots on the upper half-plane

Write $F_N=A_N(x)h_N+B_N^*(x)h_{N+1}$ by reducing each $h_{N+k}$ with the Hermite recurrence. The coefficients depend on $t$. For $t>0$, $0<\theta<\pi$ let
$$
 w=\sqrt{t}\,e^{i\theta},\quad x=w+t/w=2\sqrt t\cos\theta,\qquad
 U=h_{N+1}-\bar w h_N,\quad L=A_N(x)+w B_N^*(x),\quad H=UL .
$$
The factor $U$ never vanishes in the upper half-plane, since consecutive Hermite polynomials have no common root. A direct multiplication gives
$$
                 \Im H=(\Im w) F_N(x,t).                         \tag{5}
$$
For the derivative at fixed $t$ scale to $t=1$ using homogeneity of the Hermite polynomials. Write $y=h_{N+1}/h_N-\cos\theta$ when $h_N\ne0$. Since $h_N'=N(xh_N-h_{N+1})$ at $t=1$, differentiation gives $U_\theta=iw h_N+Nx_\theta\bar w U$ and
$$
  \partial_\theta\arg U=2N\sin^2\theta+
     \frac{\cos\theta\, y+\sin^2\theta}{y^2+\sin^2\theta}
       \ \ge\ 2N\sin^2\theta-\frac{1}{2\sin\theta}.               \tag{6}
$$
Use continuity at zeros of $h_N$. The bound is independent of $t$.


## 4. A local relative estimate

Let $p=N^{-1/3}$ and let $K$ be a large fixed constant. For fixed $t$ in a compact subinterval of $(0,\infty)$ extend $L$ to an analytic function of $w\ne0$ by setting $x=w+t/w$. If $w_0$ is on $|w_0|=\sqrt t$ and at distance at least $Kp$ from the roots of $Q$, then for large enough $D$ depending on $K$,
$$
  |L(w_0)-Q(w_0)|\le \tfrac12 |Q(w_0)|,\qquad
  |L'(w_0)|\le \frac{C}{Kp}|Q(w_0)| .                             \tag{7}
$$
Here the same distance bound holds for the second base node $\bar w_0$ by conjugation.

For the proof use the rows defining $L$ as a linear functional $L_N$ on polynomials. At the nodes $w$ and $w_-=t/w$ one has $L_N(Q)=L(w)$. $L_N(1)=1$, $L_N(X)=w$ and on monomials the three-term recurrence gives
$$
 L_N\big((X-w)(X-w_-)U\big)
             =-\frac tN L_N\big((XU)'\big).
$$
Let $\mathcal D Q$ be the quotient after division by $(X-w)(X-w_-)$ with the remainder the linear interpolant, interpreted by Hermite interpolation if the nodes coincide. With $\mathcal B Q=(X\mathcal D Q)'$, iteration gives
$$
          L_N(Q)=\sum_{j\ge0}(-t/N)^j\,(\mathcal B^j Q)(w).
$$
This is finite since the degree drops by at least two.

For either base node $\zeta$ and center radius $L_0>0$, factor $Q$ to obtain
$$
        \frac{\sup_{|u-\zeta|\le L_0}|Q(u)|}{|Q(\zeta)|}
                       \le\prod_i (1+L_0/d_i),
           \qquad d_i=|\zeta-\lambda_i|\text{ in increasing order.}
$$
We have $d_1\ge Kp$ and $d_i\ge c i^2/D^2$ for $i\ge2$ by (4) and its proof. Also $d_i\gtrsim(\log D)/D^2$ for $i\ge2$. For $L_0=C_1Kp(j+1)^2$, the first factor costs at most $1+C_1(j+1)^2$. The remaining product is bounded by $\exp(C_2\sqrt K(j+1))$ uniformly, by comparison with $\prod_{i\ge1}(1+C K(j+1)^2/i^2)$ or by integrating its log. For each fixed $K,j$ this remaining product tends uniformly to one by the improved separation and the same summable log bound.

For $|w-w_0|\le Kp$ we have $|t/w-\bar w_0|\le C Kp$. For the node pair $w,t/w$ at which $L$ is evaluated use the union of their two disks of radius $s_i=Kp(i+1)^2$, with sup norm $\|\cdot\|_i$ there. These disks lie in the corresponding enlarged base disks just used, since $t/w$ has bounded derivative in these neighborhoods. A divided difference at either node costs at most $2/s_i$ in that norm. Use the maximum principle on its own disk and the difference quotient directly outside. Two such differences give $\mathcal D$. For $1\le i\le D/2$ the two divided differences and Cauchy on the smaller disks give
$$
       \|\mathcal B U\|_{i-1}
       \le \frac{C(1+K)}{s_i^2(s_i-s_{i-1})}\|U\|_i
       \le \frac{C(1+K)}{(Kp)^3 i^5}\|U\|_i .
$$
Here $|X|\le C(1+K)$ since $p\le D^{-2}$. Consequently the $j$th correction in the exact terminating expansion of $L(w)$ has absolute value at most
$$
          \frac{1}{(j!)^5}
          \left(\frac{C(1+K)}{K^3}\right)^j\|Q\|_j .
$$
For fixed $K$ the exponential bound on the products makes these terms summable after division by $|Q(w_0)|$. In the upper limit $D\to\infty$ one can therefore replace the product after its first factor by one, for each fixed $j$. Summing from $j=1$ gives an upper limit $O(K^{-2})$ with a constant independent of $K$. The $j=0$ term itself is bounded by a constant independent of $K$ by the same argument. Thus $|L(w)-Q(w)|\le\tfrac12|Q(w_0)|$ throughout the disk, with $|L(w)|\le C|Q(w_0)|$. This proves (7) by Cauchy in the node variable.

## 5. Net outward crossings

Around an upper-half-plane root $\lambda$ of $Q$ take a circle of radius $r$ between $Kp$ and $2Kp$. By (3) these closed disks are disjoint, stay in the upper half-plane, and lie over a fixed compact interval of positive times. Every point of their boundaries satisfies (7) with $t=|w|^2$. The straight segment from $L$ to $Q$ avoids zero there, even though $t$ varies around the circle. Thus $L$ winds once and $U$ has winding zero since it never vanishes on the disk. So $H$ winds once. The orientation is the one in the $w$ plane, since $d\Re w\wedge d\Im w=\tfrac12 dt\wedge d\theta$.

On the same boundary $\sin\theta\gtrsim D^{-2}\log D$, so $\sin\theta/p$ tends uniformly to infinity. At **fixed** $t$ the bound (7) gives $|\partial_\theta\arg L|\le C/(Kp)$. By (6), the term $2N\sin^2\theta=2(\sin\theta/p)^2/p$ dominates both errors. Thus
$$
                      \partial_\theta\arg H>0.
$$
The useful identity is $\Im H=(\Im w)F_N(x,t)$. In particular every real-root crossing on the boundary has nonzero $\partial_\theta F_N$.

Take a generic radius in the stated range. The time discriminant is nonzero as a polynomial by the eventual Hermite limit. There are finitely many multiple-root points in this disk, whose distances from its center can be excluded. On the simple real-root locus use ordinary one-dimensional Sard for the squared distance to the center to exclude tangencies. Equivalently one can use that the locus is semialgebraic in $\Re w,\Im w$. The crossings are then isolated and finite by compactness.

At a crossing let $\alpha$ be a local argument of $H$, and write the root curve as $\theta=\theta(t)$ by the implicit function theorem. On this curve $\alpha$ is constant modulo $\pi$. For the positively oriented boundary tangent $(\dot t,\dot\theta)$,
$$
 \dot\alpha=\alpha_\theta\big(\dot\theta-\theta'(t)\dot t\big)
           =\alpha_\theta\det\begin{pmatrix}1&\dot t\\
                                          \theta'(t)&\dot\theta\end{pmatrix}.
$$
The sign is positive precisely when the forward root curve is pointing out of the disk, since the boundary has the interior on its left. Each of the two regular rays of the real axis therefore gives net outward crossings equal to the winding number $+1$. The total number of exits minus entries is exactly two.

Slice the disk in increasing $t$ and count the real roots inside, beginning and ending with zero. A crossing contributes one to the count on entry and minus one on exit. At an interior real multiple root of multiplicity $k$ the local Hermite expansion gives $2\lfloor k/2\rfloor$ newly real roots, including a continuing real branch for odd multiplicity. This contribution is nonnegative. The same accounting holds for simultaneous events by taking disjoint neighborhoods. Therefore each disk contains exactly one multiple-root event, of multiplicity two or three. Since the $D/2$ disks already supply all $D$ real emissions, no other real multiple-root event occurs at positive time. Several disks may give the same time.

This proves (1) since $|w|^2=t$ and all these disks lie in a bounded set. Summing over the conjugate pairs proves (2).
