# A linear system for the exterior parameter coordinate

Informal proof for review, December 28, 2026. The equations below use only the sign of a real sine at known angles. They ask for a vector in a fixed Hilbert space, with one prescribed angular Fourier coefficient. They have exactly one solution. The quadratic recurrence enters in proving existence. No dynamical coefficient or parameter coordinate enters the data.

Give $\Omega=\{\pm1\}^{\mathbb N_0}$ fair product probability. All angles are in radians with normalized measure on the circle. Write
$$
     \sigma_t(u)_j=\operatorname{sgn}\sin(2^j u-t),\qquad j\ge0 .
$$
Ignore all ties. For every fixed $t$ the signs are independent and fair under uniform $u$. Indeed the two inverse choices for doubling differ by $\pi$ and thus have opposite current signs with the same future. Consequently
$$
     (\mathcal U X)(t,u)=X(e^{it},\sigma_t(u))
$$
is an isometry on $L^2(dt/(2\pi)\times\Omega)$. Write $P_{\ge0}$ for projection to the nonnegative Fourier modes in $u$ only. Solve
$$
   \boxed{\quad X(w,\sigma)=\sum_{l\ge-1}x_l(\sigma)w^{-l},\qquad
              P_{\ge0}\mathcal U X=e^{iu} .\quad}                  \tag{1}
$$
The coefficients are square summable in $L^2(\Omega)$ and the boundary value is understood in $L^2$. No reality or parity needs to be imposed.

There is a unique solution over $\mathbb C$, and for $|w|>1$ the normalized exterior parameter map is
$$
                   \Psi(w^2)=-\mathbb E_\sigma X(w,\sigma)^2 .       \tag{2}
$$
[FiniteCuts](FiniteCuts.md) gives a separate finite construction with an exponentially small residual. In that construction each depth $m$ gives the first $m$ positive Taylor degrees of $x\Psi(1/x)$ exactly.

Thus the area target is a scalar of an explicitly known **linear** projection problem. Its independent evaluation remains open.

## 1. Uniqueness by reflection

For the homogeneous problem let $F^\star(w,\sigma)=\overline{F(-\bar w,\sigma)}$. Since $\sigma_{\pi-t}(-u)=\sigma_t(u)$, the angular boundary function of $F^\star$ is the conjugate of the angular boundary function of $F$ with $(t,u)$ replaced by $(\pi-t,-u)$. Thus both angular functions have only strictly negative frequencies. Their product has zero angular mean almost everywhere. Independence of the signs gives
$$
          \mathbb E F(e^{it},\sigma)F^\star(e^{it},\sigma)=0 .
$$
The scalar function $\mathbb E F(w)F^\star(w)$ has at most a double pole at infinity and has the indicated $L^1$ boundary value, by Cauchy-Schwarz. It vanishes identically by Laurent coefficient uniqueness. At $w=iR$ for every $R>1$ its value is $\mathbb E|F(iR)|^2$. Analytic uniqueness now gives $F=0$.

The same argument gives a useful estimate at an imaginary parameter. Write $\|F\|_2$ for the full boundary norm. The integral of the absolute value of the displayed expectation in $t$ is at most $2\|F\|_2\|P_{\ge0}\mathcal U F\|_2$, since the product of the two strictly negative parts has mean zero. The Cauchy kernel for the scalar function divided by $w^2$ therefore gives
$$
           \mathbb E|F(iR)|^2\le
             \frac{2R^3}{R-1}\|F\|_2\|P_{\ge0}\mathcal U F\|_2      \tag{3}
$$
for any $F$ of the permitted time frequencies.

## 2. Existence via the critical cuts

Take $X=Z_\sigma$ from [PairLog](PairLog.md) §2, with $c=\Psi(w^2)$. The growth bound there gives the required $L^2$ coefficients. We claim at almost every $(t,u)$ that
$$
              (\mathcal U X)(t,u)=\psi_{\Psi(e^{2it})}(e^{iu}),    \tag{4}
$$
in terms of the dynamical exterior inverse. This implies (1) by its Laurent expansion. The sign equation $Z_\sigma^2+c=Z_{S\sigma}$ and the initial sign flip give (2).

Here are details establishing (4) without an assumption about how a Julia set is parametrized at an arbitrary landing. Put $w=R e^{it}$, $R>1$. In the dynamical plane start the inverse Böttcher map at $\rho e^{iu}$ near infinity and continue down that ray as long as $\rho>1$. Except when $2^j u=t\bmod \pi$ for some $j\ge0$, it never encounters a precritical point. Indeed the critical value $c$ has external coordinate $\Phi(c)=w^2$, on the level $2\log R$ above the top critical height $\log R$. One can construct the continuation at each finite depth by repeatedly taking the branch of
$$
             z(\rho,u)^2=z(\rho^2,2u)-c
$$
from infinity. A zero on the right forces the stated angle equality by the height and the coordinate of the critical value. Off the excluded ray segments the inverse is single valued locally and these unbroken rays are mutually disjoint. To check injectivity, iterate forward until both coordinates are in the original exterior chart. Any two angles giving the same point then coincide after finitely many doublings. At their last disagreement the lifts must be opposites, which cannot agree off the excluded cuts.

The ray tends to a point of the Cantor Julia set as $\rho\downarrow1$. Its accumulation set is a connected subset of that set. For fixed $t,u$ avoiding the cuts this point varies continuously with $R>1$. At a given parameter take a sufficiently deep finite sublevel with arbitrarily small disjoint disk components at a regular height. Such components shrink by the inverse contractions used in PairLog §2. Their boundaries vary continuously for nearby parameters by the regular level condition. The ray point at a slightly smaller positive height varies continuously by the finite inverse construction, hence remains inside the designated component, as does the rest of the ray. This proves continuity at height zero.

For each $R$ the continuous injection $\sigma\mapsto Z_\sigma(w)$ covers the whole Julia set since its law has that support. The inverse label of the landing just constructed varies continuously in $R$ by compactness of the sign space and joint continuity of $Z_\sigma$. It is constant since the sign space is totally disconnected.

To identify the label let $R\to\infty$. Uniformly on unbroken rays one has $z(\rho,u)=\rho e^{iu}+O(R)$ for $\rho\ge1$. For $\rho\ge2R$ this follows from the area theorem for the exterior inverse on $|\zeta|>R$ by rescaling. For $1\le\rho\le2R$ it follows from $|c|=O(R^2)$ and escape. For example an input $|z|\gg R$ has $|f_c(z)|\ge |z|^2/2$ and hence $e^{g_c(z)}\ge |z|/2$. Consequently
$$
        z(\rho,u)^2=\rho^2e^{2iu}-R^2e^{2it}+O(R) .
$$
For $u-t\notin\pi\mathbb Z$ the main term has modulus at least $c_{u,t}(\rho^2+R^2)$ with $c_{u,t}>0$. Its square root continued from $\rho=\infty$ at $\rho=1$ is asymptotic to $i w\operatorname{sgn}\sin(u-t)$ by the branch of $\sqrt{x^2-1}$ asymptotic to $x$ off $[-1,1]$. The relative error $O_{u,t}(1/R)$ in the square leaves the branch unchanged. This identifies the first sign. Applying the same argument to the images gives all the asserted signs. Thus $z(1,u)=Z_{\sigma_t(u)}(R e^{it})$.

It remains to take the limit $R\downarrow1$. For $1<R\le2$ and $0<h<1$,
$$
    \int |z(e^h,u)-z(1,u)|^2\,\frac{du}{2\pi}\le C h.              \tag{5}
$$
Apply Cauchy-Schwarz in the log radius and then integrate the squared derivative in log radius and angle. The resulting area integral is bounded by the area of a common disk by injectivity on the slit cylinder. The critical cuts form a finite collection above each fixed positive height and a null set in the full cylinder. This proves (5) uniformly. The same argument applies for a connected filled set, with the radial values at almost every angle.

For fixed $h>0$, once $R<e^h$ the ray point at height $h$ is in the univalent exterior chart. It converges to $\psi_{c_0}(e^{h+iu})$ at each parameter landing $c_0=\Psi(e^{2it})$ by continuity there at that height. One can see this directly from the finite square roots from high up, since $g_{c_0}(0)=0$. Uniform boundedness and (5), first with fixed $h$ and then $h\downarrow0$, give the asserted convergence in the joint $L^2$ norm. The left side converges in this norm also by isometry of $\mathcal U$ and the Laurent expansion. This proves (4).

## 3. Recovery of the first coefficient

In fact the recovery from $X$ is also linear. For $Y=\mathcal U X$ we have $Y=e^{iu}+\sum_{j\ge1}y_j(t)e^{-iju}$ and hence
$$
       \Psi(e^{2it})=-2\int Y(t,u)e^{iu}\,\frac{du}{2\pi}.
$$
Indeed the angular mean of $Y^2$ is $2y_1$. Write $\Psi(v)=v+b_0+\sum_{j\ge1} b_j v^{-j}$. Thus
$$
      b_j=-2\iint Y(t,u)e^{iu+2ijt}\,\frac{du\,dt}{(2\pi)^2},
                    \quad j\ge0,\qquad
      a=1-\sum_{j\ge1} j |b_j|^2 .                                 \tag{6}
$$
No rate of exterior convergence is needed for the area identity.

The linear uniqueness also forces the nonlinear orbit relation on any bounded solution, without appealing to (4). Indeed $\sigma_t(u+\pi)$ flips the initial sign only. The even part of the solution for this flip is a homogeneous solution and therefore vanishes. Thus $Y$ has only odd angular frequencies. Also $\sigma_t(2u)=S\sigma_t(u)$. The vector with bounded boundary values
$$
     X^2-\mathbb E X^2-X(w,S\sigma)
$$
has at most a double pole and its angular representation has zero nonnegative part, since $Y^2$ has only $e^{2iu}$ in positive frequencies. Section 1 works with a pole of any fixed order. Hence the displayed vector vanishes. Boundedness here refers to the boundary values and gives square integrability for the products.

## 4. Explicit entries and solution operator

Use the orthonormal products $W_S(\sigma)=\prod_{j\in S}\sigma_j$ for finite $S\subset\mathbb N_0$, and $w^{-l}W_S$ with $l\ge-1$ as domain basis. In the output basis $e^{ipt+iku}$, $p\in\mathbb Z$, $k\ge0$, the entry of $A=P_{\ge0}\mathcal U$ is
$$
    A_{p,k;l,S}=\iint e^{-i(p+l)t-iku}
                      \prod_{j\in S}\operatorname{sgn}\sin(2^j u-t)
                                      \,\frac{dt\,du}{(2\pi)^2}.
$$
For $k\in\mathbb Z$ this also gives the entries before projection. Every entry lies in $\overline{\mathbb Q}+\pi^{-1}\overline{\mathbb Q}+\pi^{-2}\overline{\mathbb Q}$. Indeed in coordinates divided by $2\pi$ cut the unit square into rational polygons by $2^j u-t\in\frac12\mathbb Z$. Triangulate. On a rational triangle, after an affine parametrization of the standard simplex the exponential has two rational frequencies. Two elementary integrations give the assertion, including a constant or a linear factor in the degenerate cases.

Put $e=e^{iu}$. An exact prescribed iteration is
$$
    X^{(0)}=0,\qquad
    X^{(n+1)}=X^{(n)}+A^*(e-A X^{(n)}).
$$
Then $X-X^{(n)}=(I-A^*A)^nX\to0$ in norm since $A$ is injective and contractive. This follows from the spectral theorem and absence of an eigenvalue one for $I-A^*A$. In particular (6) holds coefficient by coefficient with $Y$ replaced by the limit of $\mathcal U X^{(n)}$. Norm convergence alone does not justify bringing the limit outside the weighted area sum.
