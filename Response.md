# The first Grunsky column sees both ends of the spectrum

Informal mathematics, December 27, 2026. Use $dm=dA/\pi$, $a=m(M)$ and write $\Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n}$ for the exterior map. In the normalization of [ExteriorTrace](ExteriorTrace.md), the Grunsky operator $C$ is a self-adjoint contraction with real entries, and
$$
     F_n(\Psi(w))/\sqrt n=w^n/\sqrt n+
                 \sum_{m\ge1} C_{mn} w^{-m}/\sqrt m .
$$
Here $F_n$ is the $n$th Faber polynomial. For the spectral probability $\rho$ of $C$ on $e_1$, consider the one-variable function
$$
   B(\lambda)=\int_{[-1,1]}\frac{t+\lambda}{1+\lambda t}\,d\rho(t).
$$
The elementary identities are
$$
      B(0)=b_1=1/8,\qquad
      B'(0)=1-\|C e_1\|^2=a,\qquad
      B'(\lambda)=\int\frac{1-t^2}{(1+\lambda t)^2}\,d\rho(t).
$$
The following statements concern the actual parameter set.

* Both $\rho(\{1\})$ and $\rho(\{-1\})$ are positive. Each endpoint eigenspace projects onto every finite set of coordinates.
* **Even after removing both atoms**, the support accumulates at both endpoints. In fact
$$
   \boxed{\quad \int_{(-1,1)}\frac{d\rho(t)}{1-t}
       =\int_{(-1,1)}\frac{d\rho(t)}{1+t}=\infty .\quad}                \tag{1}
$$
Consequently $B$ is continuous on $[-1,1]$ with derivative growing at least as fast as $\log(1/(1-|\lambda|))$ at each end. It cannot be rational. No finite sum of spectral point masses gives the same response, even when tested only on the first coordinate.

The two statements have different proofs. Paired rays give exact eigenvectors. For (1), a bounded derivative would give a continuous limit of plane homeomorphisms collapsing several adjoining components onto a single line. The contradiction uses the connectedness of point preimages in the limit. Neither argument evaluates $B'(0)$ independently.

## 1. Exact endpoint eigenvectors

Let $e(t)=\exp(2\pi i t)$. For a finite real signed measure $\eta$ on turns assume the logarithmic energy of its total variation is finite, almost every ray for $|\eta|$ lands, and pushing $\eta$ forward by landing gives zero. Define
$$
            x_m=\int e(mt)\,d\eta(t)/\sqrt m,\qquad m\ge1.
$$
The vector belongs to $\ell^2$ by the Fourier series of the logarithmic kernel. Insert the damping factor $r^m$ with $1/2\le r<1$ and use $|1-r e(t)|\ge\sqrt r\,|1-e(t)|$. The kernel is bounded below by $-\log2$, so the damped energies stay bounded. Integrating $F_n(\Psi(R e(t)))/\sqrt n$ against $\eta$ and taking $R\downarrow1$ now gives
$$
                             x+C\bar x=0 .                           \tag{2}
$$
The functions on this annulus are bounded for fixed $n$ and the Fourier sum on passage to the limit is absolutely convergent by Cauchy–Schwarz. Thus a measure invariant under $t\mapsto -t$ produces an eigenvector for $-1$, and an antisymmetric one gives an eigenvector for $+1$ after removing the factor $i$.

By [Zakeri, Theorem 1.2](https://arxiv.org/pdf/math/0210382#page=2) the set of turns of rays landing on the real slice has Hausdorff dimension one. By reflection and Frostman's lemma choose a probability $\nu$ there on $(0,1/2)$, omitting dyadic turns, with $\nu(I)\le C_0 |I|^\alpha$ for intervals and some $\alpha>0$. The landing condition is Borel by the radial Cauchy criterion and continuity on open rays. We can restrict and normalize to a compact subset.

Fix an initial coordinate block of length $N$. Choose a component of period $p>1$ with root angles $a_0<b_0$ such that $n(a_0+b_0)\notin\frac12\mathbb Z$ for $1\le n\le N$. Such components exist because the open wakes of the infinitely many direct satellites of the main cardioid have disjoint angle intervals, hence distinct midpoints. Let $A$ denote angle tuning by this component. For $t$ in the above set put $\alpha_t=A(t)$, $\beta_t=A(1-t)$. By [Zakeri, (2.2)](https://arxiv.org/pdf/math/0210382#page=6) and [the tuning rule for landing](https://arxiv.org/pdf/math/0210382#page=15), the two rays land together, and
$$
     \alpha_t<\beta_t,\qquad \alpha_t+\beta_t=a_0+b_0 .
$$
Indeed each bit is replaced by the corresponding root block of length $p$. The two expansions use complementary choices of blocks. A dyadic interval of length $2^{-p k}$ fixes the first $k$ input bits if the preimage is nonempty, so both pushes of $\nu$ have a Frostman bound with exponent $\alpha/p$. In particular they have finite logarithmic energy.

Take the difference of the pushes of $g\,d\nu$ by these two maps for any bounded real $g$, then add or subtract its reflection. Each measure satisfies the hypotheses of (2). Up to nonzero constants for each coordinate and the factor $i$ for the antisymmetric choice, its first $N$ coefficients are the integrals against $g\,d\nu$ of
$$
                     \sin\big(\pi n(\beta_t-\alpha_t)\big),
                          \qquad 1\le n\le N .
$$
The other trigonometric factors are respectively $\sin(\pi n(a_0+b_0))$ and $\cos(\pi n(a_0+b_0))$. The listed functions are linearly independent in $L^2(\nu)$. A trigonometric polynomial vanishing almost everywhere for the nonatomic distribution of $\beta_t-\alpha_t$ must vanish identically. Its distribution is nonatomic because $A$ is strictly increasing on nondyadic turns. Inverting the finite Gram matrix proves surjectivity onto the first $N$ coordinates for both signs.

In particular the orthogonal projections $E_\pm$ onto the respective eigenspaces satisfy $\|E_\pm e_1\|^2>0$. More generally $\|E_\pm v\|>0$ for every nonzero finitely supported vector $v$.

## 2. The two sides of the boundary

Put $\Omega=\mathbb C\setminus M$, $\Phi=\Psi^{-1}$ and let $K u=\mathcal B\bar u$ where $\mathcal B$ is the Beurling transform, with the sign convention $\partial_z=\mathcal B\partial_{\bar z}$ on gradients of compactly supported smooth functions. On $L^2(dm)$ this is an antilinear isometric involution by the Fourier multiplier formula. Define
$$
   H e_n=\mathbf1_\Omega\sqrt n\,\Phi'\Phi^{-n-1},\qquad
   J e_n=\mathbf1_M F'_n/\sqrt n .
$$
Thus $H$ is an isometry by conformal change of variables, and $J^*J=I-C^2$ by the Faber area formula. In particular on **real** vectors we have
$$
                  K H=-J+HC,\qquad
                  K J=-JC-H(I-C^2).                                 \tag{3}
$$
Here is a justification that avoids any boundary derivative of the exterior map. First work on $M_R=\{G\le\log R\}$, $R>1$, where $G$ is the parameter Green function. The potential equal to $-F_n(z)/\sqrt n$ on $M_R$ has a continuous extension given on the outside, in coordinate $w=\Phi(z)$, by
$$
         -R^{2n}\bar w^{-n}/\sqrt n-\sum_{m\ge1} C_{mn}w^{-m}/\sqrt m.
$$
The two definitions match along the analytic curve. Its $\bar\partial$ derivative is $R^{2n}\overline{H e_n}$ restricted to that exterior, and its $\partial$ derivative is $-F_n'/\sqrt n$ on $M_R$ and $HC e_n$ on the exterior. The derivatives are related by $\mathcal B$ since the function is continuous across the curve, has square-integrable gradients and decays at infinity. One can first cut off on a large annulus. Pass to $R\downarrow1$ in $L^2$ to get the first identity. Applying $K$ again yields the second.

## 3. A family of plane homeomorphisms

For real $|\lambda|<1$ let
$$
   u=(I+\lambda C)^{-1}e_1,\qquad h=J u,\qquad
   f_\lambda(z)=z+\lambda\int_M \frac{\overline{h(\xi)}}{z-\xi}\,dm(\xi).
$$
Use the Cauchy transform initially as a locally integrable function. By (3) and $J e_1=\mathbf1_M$,
$$
 \bar\partial f_\lambda=\lambda\bar h,\qquad
 \partial f_\lambda=1+\lambda K h,\qquad
 \mathbf1_M\partial f_\lambda=h,\qquad
 \|h\|_2^2=B'(\lambda).                                               \tag{4}
$$
The map has a quasiconformal homeomorphic representative. Indeed for $\mu=\lambda\bar h/h$ where $h\ne0$ and zero elsewhere, its derivatives solve $\bar\partial f=\mu\partial f$, with $\|\mu\|_\infty<1$ and compact support. The principal solution of this Beltrami equation agrees with the displayed formula. Both normalized maps have derivatives differing from the identity in $L^2$ and the $\bar\partial$ derivative is uniquely determined by $v=\mu(1+\mathcal B v)$ by contraction. The normalization at infinity fixes the additive constant. Real symmetry follows from the real Faber polynomials and real $u$. The map is conformal outside $M$.

The first negative Laurent coefficient of $f_\lambda\circ\Psi$ is
$$
 b_1+\lambda\int_M \bar h\,dm
      = b_1+\lambda\langle (I-C^2)u,e_1\rangle=B(\lambda).
$$
In fact the whole vector of coefficients of $w^{-m}$ multiplied by $\sqrt m$ equals
$(C+\lambda I)(I+\lambda C)^{-1}e_1$, by (3) on $\Omega$ and integration. The squared norm of that vector is $1-(1-\lambda^2)B'(\lambda)$. This also follows by changing variables in the area of $f_\lambda(M)$, which is $\pi(1-\lambda^2)B'(\lambda)$ by (4).

## 4. A component cannot collapse to a point

For each hyperbolic component $U$ of period $p$ there is a probability on external angles landing on $\partial U$ of finite logarithmic energy. We give the argument, based on [Sieve Finch's angle estimate, §1](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:497e9f1ccbeaa083b6a7daefb206a53317e26b282b16eacbdeb126c6bb11a538). Only a lower bound on wake widths is needed here.

Use the inverse multiplier chart $g_U$ on the closed disk. For irrational $t\in(0,1/3)$ let $\Theta(t)$ be the angle of the ray landing at $g_U(e(t))$. Such rays exist and are unique by [Schleicher, Corollary 5.5](https://arxiv.org/pdf/math/9902155#page=19). At reduced internal turns $b/q$ with $q\ge2$ the two external rays enclose a satellite wake of width at least $2^{-p q}$, by [the subwake formula (1)](https://amj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=13) and the spacing of period-$p$ angles. For the main component the parent width is one. Use [Milnor, §6](https://arxiv.org/pdf/math/9905169#page=28) for the boundary charts and satellite attachments.

These angles are cyclically ordered as the internal turns, as one sees by joining external rays to the corresponding internal radii. If $Q$ is the least denominator of a rational strictly between two such irrational turns, one intervening arc of the external circle contains the corresponding satellite interval. The other contains the interval at internal turn $1/2$. Thus their circular distance is at least $2^{-p Q}$.

Push normalized length on $(0,1/3)$ through $\Theta$. The expectation of $Q$ is finite. It suffices to use two uniform turns on $(0,1)$ before restriction. The probability that $Q>k$ is the sum of squared lengths of intervals of the Farey sequence of order $k$. An interval between reduced neighbors of denominators $u,v$ has length $1/(uv)$, and occurs at orders $\max(u,v)$ through $u+v-1$. There is at most one interval for each ordered denominator pair, by the determinant-one condition. Therefore
$$
       \mathbb E Q\le 1+\sum_{u,v\ge1}\frac{\min(u,v)}{u^2v^2}<\infty .
$$
This proves the assertion by the lower bound on circular distance.

Here is a useful uniform consequence. Suppose $f$ is continuous on the plane, conformal and one-to-one on $\Omega$, with $f(z)=z+O(1/z)$ at infinity. Then
$$
                       \operatorname{diam} f(\overline U)\ge c_U>0     \tag{5}
$$
independently of $f$. To see this let $D=f\circ\Psi$ in $|w|>1$. Take a point $y$ of the form $f(g_U(e(t)))$ as above. Since $D$ is normalized with constant term $b_0$, the area theorem bounds $|D(w)-w-b_0|$ uniformly for $|w|\ge2$. Thus $y$ lies in a fixed disk, being a radial limit inside the curve $D(\{|w|=2\})$. For some fixed large $R$, $|D(w)-y|\ge 1$ on $|w|=R$.

If the diameter is at most $0<d<1$, compose $D$ on $1<|w|<R$ with the function
$$
       z\longmapsto \max\left(0,\min\left(1,
                         \frac{\log(1/|z-y|)}{\log(1/d)}\right)\right).
$$
The composed function $v$ is zero on the outer circle. Its Dirichlet energy is at most $2\pi/\log(1/d)$ by conformal change of variables. Its radial limits equal one almost everywhere for the probability $\nu_U$ just constructed. For $1<r<2$,
$$
 \left|\int v(r e(t))\,d\nu_U(t)\right|^2
       \le C_R\left(1+\sum_{n\ge1}\frac{|\widehat\nu_U(n)|^2}{n}\right)
           \int|\nabla v|^2\,dA .
$$
In logarithmic radius, each nonzero coefficient $v_n$ costs at least $|n|\,|v_n(\log r)|^2$ in its one-dimensional energy, by integrating the derivative of $|v_n|^2$ up to the outer boundary. The constant mode is bounded by Cauchy–Schwarz on the fixed interval. Apply Fourier Cauchy–Schwarz and if necessary use Fejér approximation on the inner circle. Let $r\downarrow1$ by dominated convergence. This proves (5).

## 5. Why the derivative must diverge

Suppose that $\lambda_j\to1$ or $\lambda_j\to-1$ inside the real interval with bounded $B'(\lambda_j)$. Write $f_j=f_{\lambda_j}$. By (4) and the isometry of $K$, the maps have uniformly bounded Dirichlet energy on every fixed disk. They are locally equicontinuous. Indeed, writing $E$ for an energy bound on the unit disk about $z$ and $0<r<1$, polar integration and Cauchy–Schwarz give a circle of radius between $r$ and one whose image has length at most $(2\pi E/\log(1/r))^{1/2}$. Since the maps are homeomorphisms the same bound controls the diameter of the image of $B(z,r)$. The integral formula and the bound on $\|h\|_2$ give $f_j(z)=z+O(1/z)$ uniformly near infinity.

After extraction the maps converge uniformly on the sphere to a continuous surjection $f$, conformal and one-to-one on $\Omega$ by normalization and locally uniform convergence. Every point preimage is connected. If the preimage of $y$ were separated into two nonempty compact sets with disjoint open neighborhoods, the image of the compact remainder would miss a small closed disk about $y$. For large $j$ the $f_j$-preimage of that disk would be contained in the two neighborhoods and meet both, impossible. Moreover $f^{-1}(y)\subset M$ whenever $y\in f(M)$, since any point of the fiber in $\Omega$ would be isolated in the fiber.

On a hyperbolic component $U$ the functions $h$ in (4) are holomorphic by the Faber definition. In a simply connected chart the map $f_j$ there has the form
$$
                    v_j+\lambda_j\overline{v_j}+\text{constant},
                         \qquad v_j'=h .
$$
For convergence to $1$ the imaginary part of $f_j$ has gradient tending to zero in $L^2(U)$ by (4). Hence the limit has constant imaginary part on $\overline U$. For convergence to $-1$ it has constant real part there. The image of each closed component is thus a nontrivial compact interval on a line, by (5).

Take the main cardioid and three distinct direct satellites, for example those at turns $1/3,1/2,2/3$. Each satellite meets the closed main component at its root. The respective images are nontrivial intervals on one common line. The two rays at each root separate the corresponding satellite from the main component and the other satellites. In particular any connected subset of $M$ meeting that closed satellite and another of the four closed components must contain its root. See [Milnor, §§6 and 9](https://arxiv.org/pdf/math/9905169#page=28) for the wake description and [Schleicher, §5](https://arxiv.org/pdf/math/9902155#page=19) for separation.

By connected fibers a satellite image can meet the main interval only in the image of its own root. It must therefore extend outward from an endpoint of that interval. Two of the three satellite intervals must extend from the same endpoint in the same direction. They then overlap in more than one point, contradicting connected fibers once again. This argument applies to both signs.

We have proved $B'(\lambda)\to+\infty$ at both ends. The integrand for the derivative vanishes on the endpoint atoms. On $(-1,1)$, for $0<r<1$,
$$
  \frac{1-t^2}{(1-r t)^2}
     \le \begin{cases}2/(1-t)&t\ge0,\\1&t<0.\end{cases}
$$
The reflected bound applies at the other end. This proves (1).

## 6. Quantitative growth

In fact
$$
                  B'(\lambda)\gtrsim \log\frac1{1-|\lambda|}
                            \quad\text{as }|\lambda|\to1.            \tag{6}
$$
The proof uses the same four components as in §5. All implicit constants can depend on this fixed choice. Write $\delta=1-|\lambda|$, $S=1+B'(\lambda)$, $f=f_\lambda$. Call the coordinate that becomes constant in §5 the short coordinate, and the other the long coordinate. The circle argument there gives
$$
  |f(z)-f(z')|\lesssim \sqrt{S/\log(1/|z-z'|)}
                         \quad(z,z'\in B(0,4),\ 0<|z-z'|<1/2).       \tag{7}
$$

### A narrow strip on each component

In the chart $g_U$ write
$$
     f(g_U(v))=f(g_U(0))+A(v)+\lambda\overline{A(v)},\qquad
          A(0)=0,\qquad \sum_{n\ge1}n|A_n|^2=\int_U |h|^2dm\le S.
$$
The chart extends holomorphically past the closed disk, by [Milnor, Theorem 6.5](https://arxiv.org/pdf/math/9905169#page=29). At $|v|=1-e^{-L}$, $L\ge1$, the short coordinate differs from the central one by at most $\delta\sqrt{SL}$ by the series and Cauchy–Schwarz. At $|v|=1$ add at most $O(\sqrt{S/L})$ by (7), as the radial chart displacement is $O(e^{-L})$. Taking $L=1/\delta$ and using the maximum principle gives oscillation $O(\sqrt{\delta S})$ on the closed component.

Since the four closed components are joined, their images together lie in one strip of width $q=C\sqrt{\delta S}$. We can assume $S\le \delta^{-1/2}$, since otherwise (6) already holds, so $q\to0$. By (5) the projection of each image onto the long coordinate is an interval of length at least $d>0$ uniformly for small $\delta$. Each satellite interval meets the main interval.

Two of the four intervals overlap in length at least $d/4$. Indeed if none of the three satellite intervals meets the main interval in that much length, each protrudes by at least $3d/4$ past one endpoint. Two then protrude past the same endpoint. Choose a satellite in the overlapping pair and denote its root by $p$. Removing from the overlap all coordinates within $d/16$ of the long coordinate of $f(p)$ leaves length at least $d/8$.

### The two rays at the attachment

For either angle $\theta$ of the ray pair landing at $p$, we have, with some $\alpha>0$,
$$
          |\Psi(e^{s}e(\theta))-p|\lesssim(\log(1/s))^{-\alpha}
                                   \qquad(s\downarrow0).              \tag{8}
$$
To see this use the side of $\theta$ outside the chosen satellite wake. Write $P/Q$ for its internal angle on the main cardioid. On the corresponding side of $P/Q$ take a Farey neighbor $u/v$ with $|Qu-Pv|=1$ and $2^{-v}\asymp_Q s$. Such denominators occur in an arithmetic progression of step $Q$.

The main subwake at $u/v$ has angular width $1/(2^v-1)$ and distance $O_Q(s)$ to $\theta$. Indeed the subwake widths exhaust the circle in their internal order, by
$$
          \sum_{k\ge2}\frac{\varphi(k)}{2^k-1}=1,
$$
which follows by summing $\sum_{k\mid n}\varphi(k)=n$ against $2^{-n}$. The intervening fractions have denominator $k\ge v+Q$ with at most $1+k/(vQ)$ possibilities at each $k$. Summing their widths proves the distance bound.

Almost every angle in that subwake lands in the corresponding limb. By [the Yoccoz parameter inequality (3)](https://arxiv.org/pdf/1505.05422#page=9) the limb has diameter $O(1/v)$, and its root is within $O_Q(1/v)$ of $p$ by the main cardioid chart. Apply the subharmonic upper bound for the logarithm of the modulus of $\xi(\Psi(1/\xi)-p)$ at $\xi=e^{-s}e(-\theta)$. This analytic disk function is bounded, and has radial modulus $O(1/v)$ almost everywhere on the reflected subwake interval. That interval has Poisson probability bounded below, since its length is comparable to $s$ and its distance is $O(s)$. This gives (8).

### Crossing the overlap

For each long coordinate in the remaining overlap connect two matching image points by a short segment, of length at most $q$. Neither point is $f(p)$. By separation the segment crosses one of the two image rays
$$
                    Y_\theta(s)=f(\Psi(e^s e(\theta))),\qquad s>0.
$$
The crossing is within $q$ of $f(M)$ and at least $d/16$ from $f(p)$. All such crossings have $s\le s_0$ uniformly, by the normalization and area theorem used in §4. At every point on either ray within $q$ of $f(M)$, Koebe's quarter theorem on the disk of radius $e^s-1$ in the external coordinate gives
$$
                    |Y_\theta'(s)|\le \frac{4e^s q}{e^s-1}
                                      \lesssim q/s,\quad s\le s_0.
$$
The long projection of these portions of both rays together for $s_*\le s\le s_0$ has length at most $C' q\log(s_0/s_*)$. Choose $s_*=s_0\exp(-c/q)$ with $c$ sufficiently small that this is less than $d/8$.

There is therefore a crossing with $s<s_*$. At its preimage $z=\Psi(e^s e(\theta))$, (8) gives $|z-p|\lesssim q^\alpha$, whereas $|f(z)-f(p)|\ge d/16$. By (7),
$$
                   S\gtrsim\log(1/q)\gtrsim\log(1/\delta),
$$
since $q\le C\delta^{1/4}$. This proves (6).

One consequence for each sign $\sigma\in\{-1,1\}$ is
$$
        \int_{0<1-\sigma t<1/2}
             \frac{d\rho(t)}{(1-\sigma t)\log(e/(1-\sigma t))}=\infty .
$$
Indeed integrate (6) at $\lambda=-\sigma(1-\delta)$ against $d\delta/(\delta\log^2(e/\delta))$ for $0<\delta<1/2$. Off the indicated range the integrated kernel is bounded, including zero at the endpoint atom. At $x=1-\sigma t\in(0,1/2)$ the integrand before weighting is at most $8x/(x+\delta)^2$. Its weighted integral is $O(1/(x\log(e/x)))$, by splitting at $\delta=x$ and $\sqrt x$, truncating at $1/2$. Tonelli gives the claim.

## 7. Why even both complete endpoint operators miss the area

With $E_\pm$ as in §1, the spectral theorem gives strong limits
$$
     \frac{C+\lambda I}{I+\lambda C}
          \longrightarrow
               \begin{cases} I-2E_- &\lambda\uparrow1,\\
                             -I+2E_+ &\lambda\downarrow-1.
               \end{cases}
$$
The quotient denotes multiplication by the inverse. Thus $B(\pm1)$ depends only on the two endpoint masses. In fact one can preserve both complete operators in this display, the landing identifications and an arbitrary finite prefix of the Laurent expansion, while changing the area.

Let $\phi$ be a reflection-symmetric bi-Lipschitz homeomorphism equal to $z+O(1/z)$ at infinity and conformal on $\Omega$. Use exterior coordinates for the new compact set $\phi(M)$ via $\widetilde\Psi=\phi\circ\Psi$. For real $x$ with $Cx=\sigma x$, (3) gives $J x=0$ and $K Hx=\sigma Hx$. Let $V$ be a homogeneous Sobolev primitive with
$$
              \bar\partial V=\overline{Hx},\qquad
              \partial V=K Hx=\sigma Hx .
$$
Existence follows from the Fourier relation of the derivatives, or by completion of the finite primitives in §2 modulo constants. Its gradient vanishes almost everywhere on $M$. Up to a constant $V$ is real when $\sigma=1$ and purely imaginary when $\sigma=-1$.

The function $V\circ\phi^{-1}$ has square-integrable gradient, the same reality condition and zero gradient almost everywhere on $\phi(M)$. Its $\bar\partial$ derivative is exactly $\overline{\widetilde Hx}$ by the conformal chain rule outside, since $\widetilde\Phi=\Phi\circ\phi^{-1}$. Thus $K\widetilde Hx=\sigma\widetilde Hx$ and (3) gives $\widetilde Cx=\sigma x$. Applying the argument to the inverse proves equality of both endpoint subspaces. This suffices also for complex vectors by taking real and imaginary parts.

Choose a closed disk $|z|\le r$ inside the main cardioid, an integer $k$ beyond the specified prefix, and real $\epsilon$ with $|\epsilon| k r^{-k-1}<1$. Put
$$
   \phi_\epsilon(z)=z+\epsilon
          \begin{cases}
               z^{-k}& |z|\ge r,\\
               r^{-2k}\bar z^k& |z|\le r .
          \end{cases}
$$
The added function is continuous and has Lipschitz constant below one by the derivative bound on either side. The contraction principle gives a global inverse. If $\Psi(w)^{-k}=\sum_{j\ge k} d_j w^{-j}$ then $d_k=1$ and $\sum j d_j^2<\infty$ by conformal change of variables. The area formula applied to $\Psi+\epsilon\Psi^{-k}$ now gives
$$
  m(\phi_\epsilon(M))=a-2\epsilon\sum_{j\ge k} j b_j d_j
                        -\epsilon^2\sum_{j\ge k} j d_j^2 .
$$
The quadratic coefficient is strictly negative. This comparison concerns deformed domains. They need not obey the full critical recurrence. It leaves the arithmetic of the isolated value $B'(0)$ open.
