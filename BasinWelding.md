# The same disk calculation in every attracting component

Informal proof, 31 December 2026. Use $f_c(z)=z^2+c$, filled set $K_c$, $m=dA/\pi$, $A(c)=m(K_c)$ and $a=m(M)$. Let $b$ range over all centers, once each, and write $g_b$ for the inverse multiplier on the attracting component through $b$. In particular $g_0(\lambda)=\lambda/2-\lambda^2/4$. We use the multiplier parametrization as in [MultiplierSheets](MultiplierSheets.md) and the [full attracting area theorem](swarm/exceptional/ZeroExceptional.lean).

A single holomorphic operator $S(\lambda)$, the dynamical Grunsky matrix at $g_0(\lambda)$, gives all the other $g_b$. For each $b$ the extra data are a vector $X$ and a symmetric contraction $L$ from the **fixed** dynamical plane at $b$. Let $\Gamma$ be a direct sum of copies of $S(\lambda)$, one for each bounded Fatou component there. We show
$$
 \boxed{\begin{aligned}
       x&=(I-L\Gamma)^{-1}X,\qquad y=\Gamma x,\\
       g_b(\lambda)&=b-2 X^t y,\\
       A(g_b(\lambda))&=\|x\|^2-\|y\|^2,\qquad \|X\|^2=A(b),\\
       g_b'(\lambda)&=-2x^t\Gamma'(\lambda)x .
 \end{aligned}}                                                     \tag{1}
$$
All transposes are bilinear, with **no** conjugation. We obtain in particular
$$
       (1-|\lambda|^2)|g_b'(\lambda)|\le 2 A(g_b(\lambda)).
                                                                        \tag{2}
$$
The special sparse matrix at zero gives a stronger estimate there. The end of this note tests what happens on summation over centers.

## 1. The two operators

For $v=g_0(\lambda)$ take the dynamical exterior inverse $\psi_v(w)\sim w$ and its monic Faber polynomials $F_n$. Define $S=S(\lambda)$ by
$$
       F_n(\psi_v(w))/\sqrt n
         =w^n/\sqrt n+\sum_{m\ge1} S_{mn} w^{-m}/\sqrt m .
$$
This convention gives $S_{11}=-v/2$. The matrix is a symmetric contraction by the Faber area identity in [AtOne](AtOne.md#orthogonality-on-the-dynamical-fibers), and $S(0)=0$. The entries are polynomials in $v$ by the exterior recursion and polynomial part construction. The weakly holomorphic bounded operator family is norm holomorphic by Cauchy's formula for scalar pairings. Scalar Schwarz on those pairings gives $\|S(\lambda)\|\le|\lambda|$.

At the center $b$, index the connected components of the attracting basin by $i$, starting with $U_0$ containing 0. Use charts $\phi_i:\mathbb D\to U_i$ for which
$$
       f_b\phi_i=\phi_{\sigma i}\circ p_i,
        \qquad p_0(z)=z^2,\qquad p_i(z)=z\quad(i\ne0).
$$
On the cycle these are the disk coordinates in [OrbitSpectrum §2](OrbitSpectrum.md#2-inner-annuli-and-the-cost-of-moving-poles). Every other component eventually maps onto a cycle component, and the intervening maps are conformal isomorphisms. Indeed take inverse components successively over disks. Off the unique disk containing the critical value there are two ordinary sheets, and over that disk there is just the critical disk. The attracting basin has full area in $K_b$ by [FilledTip §2](FilledTip.md#2-the-area-in-a-returning-family).

Let $\mathcal H=\bigoplus_i\ell^2(\mathbb N_{>0})$, and define
$$
   X_{i,n}=\sqrt n\,[z^n]\phi_i,\qquad
   (D_+u)(\phi_i(z))\phi_i'(z)=\sum_{n\ge1}\sqrt n\,u_{i,n}z^{n-1}.
$$
Here $D_+u$ is extended by zero off the union of the $U_i$. Use $D_-u=\overline{D_+\bar u}$. Both maps into $L^2(dm)$ are isometries by change of variables. In particular $D_+X$ is the indicator of $K_b$ almost everywhere. For the plane Beurling transform $\mathcal B=\partial\bar\partial^{-1}$ put
$$
                   L=D_+^*\mathcal B D_-,\qquad
                   \Gamma=\bigoplus_i S(\lambda).
$$
The transform is unitary and symmetric under bilinear integration since its Fourier multiplier has unit modulus and is even. Thus $L$ is a contraction and $L^t=L$, using $\int (D_+u)(D_-v)\,dm=u^t v$. The operator $I-L\Gamma$ is invertible by norm convergence for every $|\lambda|<1$.

## 2. Matching the boundaries

Use a quasiconformal homeomorphism $h_v$ of the plane which equals $\psi_v$ on the exterior disk. This follows from the [holomorphic motion extension theorem](https://arxiv.org/pdf/1304.7502#page=12). Indeed these exterior maps together with infinity form a holomorphic motion based at $\lambda=0$. Holomorphic dependence holds near infinity by the Böttcher recursion, then on the exterior disk by taking successive inverse branches, noncritical there. Thus $h_v(\mathbb D)=\operatorname{int}K_v$ and the exterior conjugacy extends continuously to the circle. In particular $f_v$ is a proper self-map of this interior of degree two with an attracting fixed point of multiplier $\lambda$.

On $U_i$ use the Beltrami coefficient of $h_v\circ\phi_i^{-1}$. Their union has one common dilatation bound, and we use zero elsewhere. By the [measurable Riemann mapping theorem, Theorems 4–6 here](https://www.math.uni-bonn.de/ag/ana/WiSe2223/summer_school/Kopp2022.pdf#page=115), there is a quasiconformal principal solution
$$
                  h(z)=z+\beta/z+O(z^{-2}).
$$
We use the usual Sobolev chain rule and area formula for quasiconformal homeomorphisms. In particular, composition preserves finite Dirichlet energy up to the dilatation bound, by change of variables and the bound on squared derivative divided by the Jacobian. Now
$$
             H_i=h\circ\phi_i\circ h_v^{-1}:
                   \operatorname{int}K_v\to h(U_i)
$$
is conformal.

For a finite energy function on the disk write its boundary trace in the form
$$
       \text{constant}+\sum_{n\ge1}
           (x_n z^n+y_n z^{-n})/\sqrt n .
$$
We use the trace modulo constants. The positive and negative coefficient vectors are in $\ell^2$, since the harmonic extension minimizes energy with a given trace, and their squared norms are the holomorphic and antiholomorphic energies of that extension. Equivalently they are the coefficients of the projections of the two derivatives onto the holomorphic and antiholomorphic Bergman spaces respectively, since the zero-trace remainder has both projections zero by integration by parts. These assertions follow first for smooth functions by Fourier series and then by density in $W^{1,2}$. In particular for $Z_i=h\circ\phi_i$ these vectors together define $x,y\in\mathcal H$, since the $U_i$ are disjoint and bounded in a common disk.

We have
$$
                              y=\Gamma x.                          \tag{3}
$$
Indeed the boundary integral of $Z_i$ against $d(F_n\circ h_v)/\sqrt n$ vanishes. Interpret the integral as the bilinear boundary pairing of the two traces with one derivative. Stokes gives this pairing as the integral of the wedge of the two differentials, by density and the energy bound. The wedge is zero almost everywhere in the disk, since there both functions are holomorphic functions of $h_v$ alone. The known trace $F_n\circ\psi_v$ has the Fourier expansion in §1, by continuity up to the circle. Thus the integral divided by $2\pi i$ reads $y_{i,n}-\sum_m S_{mn}x_{i,m}$. Symmetry proves (3). This does not assume boundary smoothness of any $U_i$.

Put $\omega=\bar\partial h$, compactly supported in $K_b$. Its antiholomorphic projection on the disks is $D_-y$. In fact
$$
                \omega=D_-y+\bar\partial u,\qquad
                D_+^*\partial u=0
$$
for a $W^{1,2}$ function $u$ supported in $K_b$. On each disk take the zero-trace remainder of $Z_i$ and return to $U_i$ by the conformal chart. This is in $W^{1,2}_0(U_i)$ by compactly supported approximation and conformal invariance of Dirichlet energy. For the $L^2$ part use the Poincaré bound on a fixed larger disk for the zero extensions. The squared gradient norms of these remainders are summable by energy minimization and disjointness. Hence their zero extensions sum to the required $u$.

By the principal normalization, $\partial h=1+\mathcal B\omega$ and $\beta=\int\omega\,dm$. These formulas follow from the Cauchy transform of $\omega$, since the entire difference after subtracting $z$ tends to zero at infinity. Projecting on the disks, using $\mathcal B\bar\partial u=\partial u$ and $\int\bar\partial u=0$, yields
$$
       x=X+Ly,\qquad
       \beta=\int (D_+X)(D_-y)\,dm=X^t y .                          \tag{4}
$$
Also
$$
            m(h(K_b))=\|x\|^2-\|y\|^2 .
$$
Indeed integrate the Jacobian on the disks and use area nullity on the rest. In each disk the zero-trace part has integrated Jacobian zero by approximation, and its cross terms vanish by the projection identities.

## 3. Verifying the new polynomial

Off $h(U_0)$ use the map $h\circ f_b\circ h^{-1}$, and inside use
$$
                        H_{\sigma 0}\circ f_v\circ H_0^{-1}.
$$
We verify that this piecewise description gives a polynomial up to the immaterial choice of representative on a null set. On the exterior of $h(K_b)$ the first formula is holomorphic, and on $h(U_i)$ for $i\ne0$ it is $H_{\sigma i}H_i^{-1}$. We must still check weak differentiability across the replacement.

In disk coordinates let $P=h_v^{-1}\circ f_v\circ h_v$ on $\mathbb D$. It has finite distortion bounded by the product of the two quasiconformal bounds, covers the disk twice apart from branching and agrees continuously with $z^2$ on the circle. Write $Z=Z_{\sigma 0}$. Then
$$
                       Z\circ P-Z(z^2)\in W^{1,2}_0(\mathbb D).
$$
Indeed approximate $Z$ by $Z(rz)$ as $r\uparrow1$. Each difference for this approximation is continuous up to the circle, has zero trace, and has finite Dirichlet energy by the chain rule. The differences converge in energy by the composition bound with the degree factor two. Here $Z$ is quasiconformal onto its image, so the chain rule applies off the branch point. Alternatively this follows by composing in local inverse charts away from that point and using the finite energy bound. Poincaré and interior convergence identify the limit. Conformal transport by $\phi_0^{-1}$ and zero extension give a $W^{1,2}$ correction on the original plane, as in §2. Precomposing that correction by $h^{-1}$ preserves local Sobolev regularity. This proves the claimed regularity of the new map, since the unmodified map is locally quasiregular.

The map is holomorphic almost everywhere on the open pieces, whose complement is null. The weak Cauchy–Riemann equation therefore gives an entire representative. It agrees everywhere on the open pieces by continuity there. Expansion at infinity gives
$$
                 h\circ f_b\circ h^{-1}(z)=z^2+b-2\beta+O(1/z),
$$
so the representative is $f_{b-2\beta}$. Its filled set is $h(K_b)$. Exterior orbits escape by conjugacy, every $h(U_i)$ has bounded orbits by the cycle description, and the same holds on $h(\partial K_b)$ by continuity of the original conjugacy there from the exterior. On the critical cycle of domains the first return is conjugate to $f_v$ on $\operatorname{int}K_v$, giving an attracting cycle of the prescribed period and multiplier. Finally $b-2\beta$ is a holomorphic function of $\lambda$ by (3)–(4) and the norm-convergent inverse in §1. It starts at $b$, so remains in the original attracting component and equals $g_b(\lambda)$.

This proves the first three lines of (1). Differentiating $y=\Gamma(X+Ly)$ gives $y'=(I-\Gamma L)^{-1}\Gamma'x$. Since $X^t(I-\Gamma L)^{-1}=x^t$, the last line follows.

## 4. A derivative estimate on the whole multiplier disk

For completeness here is the form of Schwarz's lemma needed for (2). Fix $\lambda$ and put $T=\Gamma(\lambda)$, $Z=\Gamma(\zeta)$, $D=(I-T^*T)^{1/2}$, $E=(I-TT^*)^{1/2}$. The operator function
$$
          Q(\zeta)=E^{-1}(Z-T)(I-T^*Z)^{-1}D
$$
vanishes at $\lambda$ and is contractive. Indeed
$$
 I-Q^*Q=D(I-Z^*T)^{-1}(I-Z^*Z)(I-T^*Z)^{-1}D ,
$$
by expansion using $ET=TD$. Scalar Schwarz on the disk with basepoint $\lambda$ yields
$$
       \|E^{-1}\Gamma'(\lambda)D^{-1}\|\le (1-|\lambda|^2)^{-1}.
$$
Since $E^t=D$ by symmetry of $T$, (1) gives
$$
       (1-|\lambda|^2)|g_b'(\lambda)|
          \le2\|Dx\|^2=2 A(g_b(\lambda)).
$$
In particular this holds even at the superattracting center.

## 5. The first derivative at any center

Define the single-disk matrix
$$
             B_{mn}=\frac{\sqrt{mn}}{m+n}\,
                        \mathbf1_{\{m+n\text{ a power of two}\}}
                   \qquad(m,n\ge1).
$$
Then
$$
       \boxed{\displaystyle
       g_b'(0)=X^t\Big(\bigoplus_i B\Big)X,\qquad
       |g_b'(0)|\le\sqrt{8/3}\ A(b).}                                \tag{5}
$$
Indeed differentiating the dynamical Grunsky matrix at $v=0$ gives $-B$ by [DynamicalDeficit §7](DynamicalDeficit.md#7-does-one-scalar-recover-the-other). Since $g_0'(0)=1/2$, we obtain (5) from (1) once the norm is bounded.

Group positive integers by the exponent of two dividing them. Only indices in the same group are connected, and deleting the common power of two gives identical matrices on the positive odd integers. On this last set 1 has a diagonal entry $1/2$. Each odd $n>1$ has a unique smaller neighbor, the next power of two minus $n$. For any odd $n$ put $D$ equal to the first power of two strictly larger than $n$, $r=n/D$. Its larger neighbors are $2^kD-n$ for $k\ge1$, with sum of squared entries
$$
                  \sum_{k\ge1} r2^{-k}(1-r2^{-k})
                              =r-r^2/3\le 2/3 .
$$
For every pair with $m>n$ use
$$
             2B_{mn}|u_m u_n|
                  \le\alpha |u_m|^2+B_{mn}^2|u_n|^2/\alpha
$$
with $\alpha=\sqrt{2/3}$. At 1 the diagonal costs at most $\alpha$ in place of the absent smaller-neighbor term. Summing proves the norm bound on finite vectors and hence on the full space.

For comparison with the critical orbit, let $p$ be the period, $J=(f_b^{p-1})'(b)$ and $r=(d/dc)f_c^p(0)|_{c=b}$. Differentiating the cycle equation at its zero point gives derivative $r$ of that periodic point, since the spatial multiplier vanishes. Hence differentiation of the multiplier gives $g_b'(0)=1/(2rJ)$. At the centers $b_n$ in [FilledTip §2](FilledTip.md#2-the-area-in-a-returning-family), (5) thus satisfies
$$
                    \frac{g_{b_n}'(0)}{A(b_n)}\longrightarrow\frac12.
$$
There is a geometric reason for this limit. At these centers the entire vector, divided by $\sqrt{\Delta_n}$ in that notation, concentrates in the first coordinate on each of finitely many disks up to arbitrarily small error. The next argument makes that assertion precise.

## 6. A limit with an arbitrary disk operator

Use a fixed $j,q$ from FilledTip, $b=b_n$, $p=n+j+1$, $\Delta_n=1/(r_nJ_n)$. For any operator $Z$ on a single copy of $\ell^2$ with $\|Z\|<1$ set $G=\bigoplus_i Z$ and let $L,X$ be the data at $b_n$. Then
$$
 \boxed{\begin{aligned}
       \frac{X^tG(I-LG)^{-1}X}{\Delta_n}
                         &\longrightarrow Z_{11},\\
       \frac{\|(I-LG)^{-1}X\|^2-\|G(I-LG)^{-1}X\|^2}{\Delta_n}
                         &\longrightarrow 1-\|Ze_1\|^2 .
 \end{aligned}}                                                     \tag{6}
$$
Both limits are uniform if $\|Z\|\le r_*<1$ and the set of first columns is relatively compact in norm. Thus for the specific $Z=S(\lambda)$ they recover $g_0(\lambda)$ after multiplication of the first line by $-2$, and $A(g_0(\lambda))$ in the second. No dynamics need be associated with $Z$ in (6).

Indeed take a fixed $k\ge0$ and $f_{-2}^k(x_*)=0$. For all sufficiently large $n$ put $x_n$ equal to the nearby root for $b_n$ and let $i$ be its basin component. These roots are real by local uniqueness. The components for any finite list of distinct such pairs are disjoint for large $n$. In fact $k<p$, and every step in the pullback of $U_0$ to depth $k$ is conformal since the critical value is first encountered at backward depth $p-1$ and its further pullback would be step $p$. No earlier component can be $U_0$, and different depths less than $p$ have different cycle phases. Consequently
$$
       \phi_i(0)=x_n,\qquad
       \alpha_n:=\phi_i'(0)
           =\frac1{J_n(f_{b_n}^k)'(x_n)},\qquad
       \frac{\alpha_n^2}{\Delta_n}\to
                     \frac23 |(f_{-2}^k)'(x_*)|^{-2}.
$$
This uses $\phi_0'(0)=1/J_n$ from the quadratic term in the return map. The limiting fractions sum to one by [FilledTip (8)](FilledTip.md#starting-away-from-zero), while $\|X\|^2/\Delta_n\to1$. Thus up to arbitrarily small norm errors $X/\sqrt{\Delta_n}$ is supported on these first coordinates for a sufficiently large finite list. Moreover $(\phi_i-x_n)/\alpha_n$ tends to the identity in Dirichlet norm and locally with derivatives, since all its terms of degree greater than one have squared norm $o(1)$.

For each fixed such label $i$ and positive integer $m$,
$$
                             \|L e_{i,m}\|\longrightarrow0 .         \tag{7}
$$
Scale by $z=x_n+\alpha_n w$ with the corresponding isometry on differentials. In this plane the indicators of $K_{b_n}$ tend locally in $L^1$ to that of the unit disk. Indeed each compact subdisk lies eventually in the corresponding scaled $U_i$ by local convergence and Rouché. On any bounded test disk the upper limit of the area is at most one, by subtracting the contributions of any fixed finite list of **other** labels. For each of these use compact subdisks in its own coordinates, whose images approach other points in the original plane, and then exhaust all the other fractions in the preceding sum. In the scaled plane $D_-e_{i,m}$ converges in $L^2$ to $\sqrt m\,\bar w^{m-1}\mathbf1_{\mathbb D}$ by local convergence inside the disk and equality of the total norms. The Beurling transform of this last function vanishes in the disk because its Cauchy potential equals $\bar w^m/\sqrt m$ inside and $w^{-m}/\sqrt m$ outside. Translation and real dilation respect the Beurling transform, and restricting the output to the scaled filled sets now gives a norm tending to zero. This follows by truncating the fixed limiting $L^2$ output at a large radius and using local convergence of the indicators and absolute continuity of its squared integral. Projection can only decrease that norm, proving (7).

Approximate the first columns by a fixed finite coordinate projection and use (7) on the finite list. We get $\|LGX\|=o(\sqrt{\Delta_n})$ uniformly under the stated hypotheses. The inverse has norm at most $1/(1-r_*)$, so $(I-LG)^{-1}X=X+o(\sqrt{\Delta_n})$. The first coordinates retained above are real. Substitution proves (6).

## 7. The entire exterior matrix

For a general $w\in M$ let $\mathcal S_w$ denote its dynamical Grunsky operator, so $\mathcal S_{g_0(\lambda)}=S(\lambda)$. Write $F_n^w$ for the corresponding Faber polynomial. At the center $b$ define
$$
    V e_n=D_+^*\big(\mathbf1_{K_b}(F_n^b)'/\sqrt n\big),
                 \qquad V e_1=X.
$$
The two blocks combine to give a symmetric unitary operator
$$
                \mathcal U_b=\begin{pmatrix}
                   \mathcal S_b & V^t\\
                   V & L
                   \end{pmatrix}.                                 \tag{8}
$$
The off-diagonal map $V$ is bounded by the Faber area identity. For finite vectors $u,y$ take the function
$$
            H=\sum_n u_n F_n^b/\sqrt n+\mathcal C D_-y
$$
with $\mathcal C$ the plane Cauchy transform vanishing at infinity. On the exterior in the $\psi_b$ coordinate its positive Laurent vector is $u$, and its negative one is $\mathcal S_bu+V^ty$. Indeed the generating function
$$
          \frac1{\psi_b(w)-z}=\sum_{n\ge1}\frac{(F_n^b)'(z)}n w^{-n}
$$
at infinity gives the second term directly. On the basin disks $H$ is harmonic since $\bar\partial H$ there is antiholomorphic. The derivative vectors in the two coordinates are $Vu+Ly$ and $y$, with no zero-trace correction. Integrate the signed Jacobian inside $|\psi_b^{-1}|=R$ for $R>1$ and take $R\downarrow1$. The exterior collar has vanishing contribution in the limit by local square integrability of the derivatives. The boundary formula for the signed area, with multiplicity, gives
$$
           \|Vu+Ly\|^2-\|y\|^2
                            =\|u\|^2-\|\mathcal S_bu+V^ty\|^2.
$$
The negative vector is square summable since the negative Laurent part has finite Dirichlet energy on the exterior disk. The boundary formula follows by Stokes, for instance smoothing inside the analytic equipotential and leaving a neighborhood of the boundary fixed. Thus (8) is isometric. Transpose symmetry makes its adjoint an isometry too, giving unitarity.

Now with $c=g_b(\lambda)$,
$$
       \boxed{\displaystyle
          \mathcal S_c=\mathcal S_b+V^t\Gamma(I-L\Gamma)^{-1}V.}    \tag{9}
$$
In fact $h\circ\psi_b=\psi_c$ by the exterior conjugacy and normalization. In §2 use $F_n^c\circ h/\sqrt n$ in place of $h$. On the exterior its positive vector is $e_n$. Its difference from $F_n^b/\sqrt n$ vanishes at infinity. Its traces on the disks obey (3) by the same wedge identity, and the zero-trace remainders have vanishing Cauchy contribution outside $K_b$. Thus the input $X$ becomes $Ve_n$ and the output negative vector at infinity is $\mathcal S_b e_n+V^t y$, proving (9). The $(1,1)$ entry agrees with (1).

### Exact compatibility with degree two

Write $E e_n=e_{2n}$ for the doubling isometry and $D$ for the isometry on $\mathcal H$ given by
$$
            (Du)_0=E u_{\sigma0},\qquad
            (Du)_i=u_{\sigma i}/\sqrt2\quad (i\ne0).
$$
Indeed the total degree of the components over each target component is two. Then
$$
                \mathcal U_b(E\oplus D)=(E\oplus D)\mathcal U_b .   \tag{10}
$$
For a proof take $H$ in the verification of (8) and compose with $f_b$, dividing by $\sqrt2$. On the exterior the positive and negative coefficient vectors are both acted on by $E$. In disk coordinates they are both acted on by $D$, since the maps between disks are $p_i$. The new function remains locally Sobolev, by the finite degree Dirichlet energy bound and composition, or by smoothing first. It is harmonic in the disks. It therefore has the new description in §7 with inputs $Eu,Dy$ up to a constant. Indeed the antiholomorphic derivative agrees almost everywhere, and the exterior positive Laurent vectors agree, so the difference is entire and bounded at infinity. This proves (10) first on the finite inputs and then by density.

By unitarity, (10) also holds with the adjoints of the two isometries. The inputs $\ker E^*\oplus\ker D^*$ therefore give an invariant block. In $\ker E^*$ we have exactly the odd modes, and $\ker D^*$ consists of odd modes on the critical disk and opposite vectors on each pair of sibling disks. In particular when $\Gamma$ and $\Gamma^*$ commute with $D$, as they do for $\Gamma$ in (1) by doubling of the Faber polynomials, only this block is needed to compute (1).

The transfer
$$
            \mathcal R_b(Z)=\mathcal S_b+V^t G(I-LG)^{-1}V,
                         \qquad G=\bigoplus_i Z,
$$
commutes with $E$ whenever $\|Z\|<1$ and $ZE=EZ$. It is a contraction since (8) takes the input $(u,Gx)$ to $(\mathcal R_b(Z)u,x)$ with $x=(I-LG)^{-1}Vu$. It is symmetric when $Z$ is symmetric. These conclusions alone do not make it the Grunsky matrix of an exterior map. Already at $b=0$ the transfer is $Z$ itself. For $0<t<1$ the matrix $tI$ satisfies all three conditions, whereas the first column would force an exterior map $w+\text{constant}+t/w$ with second diagonal entry $t^2$.

## 8. Testing the area calculation

The exact squared norm that would have to be evaluated using (1) is
$$
          a=4\int_{\mathbb D}\sum_b
                 |x_b(\lambda)^t\Gamma_b'(\lambda)x_b(\lambda)|^2
                    \,dm(\lambda).                                \tag{11}
$$
Here $x_b,\Gamma_b$ denote the data for each indicated center. This follows by change of variables in each component and full attracting area. In particular the sum is of the squared absolute values of **separate** responses. It cannot be replaced by taking a signed sum before squaring.

For instance for period three the three center values are the roots of $c^3+2c^2+c+1$. At such a center $b$ the derivative of the return in the parameter is $r=b(3b^2+4b+1)$ and $J=4b^2(b+1)$. Hence
$$
         g_b'(0)=\frac{-1}{8 b^2(3b^2+4b+1)}
                         \,(b+1)
$$
using $b(b+1)^2=-1$. On these three roots $(b+1)/b^2=-b-2$ by the same cubic. The sum therefore vanishes by partial fractions. The individual squares of moduli sum to a positive number. More generally see [CenterResidues](CenterResidues.md) for the cancellations of the signed traces.

There is a separate problem with using (2) or the channel norms in (1) for summation. For each fixed $\lambda\in\mathbb D$ and **every** $s>0$,
$$
             \sum_b A(g_b(\lambda))^s=\infty .                       \tag{12}
$$
In fact the summands stay bounded away from zero on one sequence of centers, uniformly for $\lambda$ in compact subdisks, although the corresponding $|g_b'(0)|$ tend to zero at an explicit rate.

First, (1) and $\|y\|\le|\lambda|\|x\|$ imply
$$
   \frac{1-|\lambda|}{1+|\lambda|} A(b)
              \le A(g_b(\lambda))
              \le\frac{1+|\lambda|}{1-|\lambda|} A(b).
$$
For the lower bound use $\|X\|\le\|x\|+\|y\|$, and for the upper bound $\|X\|\ge\|x\|-\|y\|$.

We exhibit a sequence of centers near $1/4$. Put $f=f_{1/4}$, and choose a point $y_*$ in a repelling petal with $f^k(y_*)=0$ for some fixed $k$, with nonzero derivative. To check existence take $y_1=i/2$ and $y_{j+1}=\sqrt{y_j-1/4}$ in the first quadrant. The formula for the square root gives $\Re y_2>1/4$, $\Im y_2>1/2$ and then $\Re y_3>1/2$. The latter inequality persists. For $w_j=1/(y_j-1/2)$ one has
$$
                  w_j=w_{j+1}-1+1/(1+w_{j+1}).
$$
Thus $\Re w_j$ increases to infinity, with increments bounded below by a positive constant for $j\ge3$. This proves entry into the petal, and no earlier point equals zero.

Take the attracting and repelling coordinates $A_-,B_+$ of [RationalTurns §6](RationalTurns.md#6-local-passage-and-normalization) at this parabolic fixed point. In its notation $u=z-1/2$, $f_c$ in the new coordinate is $u\mapsto u+u^2+c-1/4$. With
$$
             c_N(\tau)=1/4+\pi^2/(N-\tau)^2,\qquad
             \tau_*=B_+(y_*)-A_-(1/4),
$$
the local passage there gives
$$
       f_{c_N(\tau)}^{N+k}(z)
                 \longrightarrow f^k(B_+^{-1}(A_-(z)+\tau))
$$
locally uniformly near $(1/4,\tau_*)$. The limit vanishes there with both partial derivatives nonzero. Indeed the incoming orbit of $1/4$ misses the critical point, the attracting coordinate has nonzero derivative on the eventual petal, and the outgoing derivative is nonzero by construction.

Insert $z=c_N(\tau)$ and apply local inversion or Rouché. This gives a zero $\tau_N\to\tau_*$ and a center $b_N=c_N(\tau_N)$ of period $N+k+1$. The spatial derivative $J$ through $N+k$ steps starting at $b_N$ tends to a nonzero finite limit by derivative convergence. This also proves exact period, since a shorter return would force a zero in that derivative. The parameter derivative $r$ has modulus comparable to $N^3$ since $|c_N'(\tau_N)|\asymp N^{-3}$. Therefore $|g_{b_N}'(0)|\asymp N^{-3}$. On the other hand $A(b_N)\ge|\phi_0'(0)|^2=|J|^{-2}$ by the first disk term alone. This proves (12).

Thus summing the available norms even at a single interior multiplier loses arbitrarily large factors. Formula (11) retains the bilinear pairing with a common operator on every component, including its phases. An evaluation of the sum of those squared pairings in finite form is still missing.

### The remaining response near the cusp

There is also a limit for the whole inverse multiplier function on this sequence. Define
$$
            R_\tau(z)=f^k(B_+^{-1}(A_-(z^2+1/4)+\tau))
$$
for $\tau$ near $\tau_*$ and $z$ near zero. It has a critical fixed point at $(\tau_*,0)$ in parameter and point coordinates. Let $\Lambda(\tau)$ be the multiplier at the nearby fixed point of $R_\tau$. Let $Q$ be the local inverse of $\Lambda$ with $Q(0)=\tau_*$. Then $Q$ extends holomorphically to a disk of radius greater than one, and
$$
 \begin{aligned}
        N^3(g_{b_N}(\lambda)-b_N)&\longrightarrow
                           2\pi^2(Q(\lambda)-\tau_*),\\
        N^6 m(g_{b_N}(\mathbb D))&\longrightarrow
                            4\pi^4\int_{\mathbb D}|Q'|^2\,dm .
 \end{aligned}                                                       \tag{13}
$$
The first convergence holds with derivatives uniformly on the closed disk.

Indeed $R_\tau$ is the locally uniform limit of $f_{c_N(\tau)}^{N+k+1}$ near the indicated pair. At the critical fixed point both $\partial_\tau R_\tau$ and $\partial_z^2 R_\tau$ are nonzero by the preceding derivative checks. Thus the continued fixed point has nonzero parameter derivative, and so does its multiplier, using $\partial_z R_\tau(0)=0$ identically. The multipliers of the fixed points of the finite returns converge locally uniformly by the implicit function theorem, and their local inverses $Q_N$ converge to $Q$ near zero. Since $g_{b_N}=c_N\circ Q_N$ there, expansion of $c_N$ proves the first limit near zero. The [uniform shape bound](MultiplierSheets.md) gives a common disk of radius $S>1$ on which $|g_{b_N}-b_N|\le C|g_{b_N}'(0)|=O(N^{-3})$. Normal families and uniqueness of analytic continuation prove the extension and convergence, then the area formula gives the second limit. By (1), the paired quantity in (11) before absolute squaring, multiplied by $N^3$, tends to $-\pi^2 Q'$. This cancellation occurs even though the two norms in (1) retain a positive difference on compact subdisks.
