# What projection onto an attracting component measures

Informal argument, 1 January 2027. Write $dm=dA/\pi$, $a=m(M)$, $M^+=M\cap\mathbb H$. We use [the measure on pairs](ChordalKernel.md)
$$
       dK(x,y)=\frac1{2\pi^2}\log
          \frac{|f(x)-\overline{f(y)}|}{|f(x)-f(y)|}\,dx\,dy,\qquad
       f(x)=F(x+i0),\quad F(z)=\Psi(W(z)),\quad W+1/W=z,\quad |W|>1 .
$$
Here $\Psi$ is the inverse exterior map of $M$, and $F$ takes $\mathbb H$ onto $\mathbb H\setminus M$. Complete the complex polynomials for the positive form
$$
      \langle h,g\rangle_{\mathcal K}=
          \iint\overline{h(x)}g(y)\,dK(x,y).
$$
For a polynomial $P$ in the parameter write $H_P=[P(F)]_+$ for the polynomial part at infinity. The assignment $P\mapsto H_P'$ is bijective modulo constants by triangularity. There is a contraction
$$
                 \mathcal V:H_P'\mapsto P'|_{M^+}
$$
into $L^2(M^+,dm)$. The constant $h=\mathbf1$ corresponds to $P(c)=c$ and
$$
             \|\mathbf1\|_{\mathcal K}^2=\tfrac78,\qquad
             \|\mathcal V\mathbf1\|^2=a/2 .
$$
Let $\Pi_j$ be the orthogonal projection onto the orthogonal complement of the kernel of observing $\mathcal Vh$ on the upper part of the real component of period $j=1,2$. We get
$$
  \boxed{\begin{aligned}
           \|\Pi_1\mathbf1\|^2 &=\frac{\pi^4}{240},
               &\|\Pi_2\mathbf1\|^2 &=\frac1{16},\\
           \langle\Pi_2\mathbf1,\Pi_1\mathbf1\rangle
              &=\frac1{16}\left(1-\frac{\pi^3}{5^{3/2}}
                     \frac{\cos(\pi/\sqrt5)}{\sin^3(\pi/\sqrt5)}\right).
  \end{aligned}}                                                        \tag{1}
$$
These squared norms are **half-plane capacities**. The normalized areas of the full components are $3/8$ and $1/16$. Even the exact projection for one component includes a contribution from the exterior. [CardioidPeriod](CardioidPeriod.md) and [ProjectedOrbit](ProjectedOrbit.md) compute the projection for the actual quadratic sequence.

## 1. The two parts of a polynomial test

Put $R_P=H_P-P(F)$, $J=F^{-1}$, and write $A^2(D)$ for the square integrable holomorphic functions on $D$ using $dm$. The function $R_P$ is holomorphic on $\mathbb H$, tends to zero at infinity and has square integrable derivative. For the latter assertion use the expansion at infinity and the area change under $F$ on bounded regions. Define an isometry on the polynomial inputs by
$$
    (\mathcal W H_P')(c)=
     \begin{cases}
        P'(c),& c\in M^+,\\
        P'(c)-(H_P\circ J)'(c),& c\in\mathbb H\setminus M.
     \end{cases}                                                      \tag{2}
$$
Indeed for polynomials $P,Q$
$$
     \langle H_P',H_Q'\rangle_{\mathcal K}
       =\int_{\mathbb H}\overline{R_P'}R_Q'\,dm
                            +\int_{M^+}\overline{P'}Q'\,dm .           \tag{3}
$$
The first integral is the exterior term in (2) by substitution. In particular the form is definite since $M^+$ has interior.

Here are details including the imaginary part. Use the real basis of parameter Faber polynomials $P_j$ temporarily in this paragraph, defined by
$$
     P_j(\Psi(w))=w^j+\sum_{l\ge1}u_{jl} w^{-l},\qquad H_{P_j}=L_j,
           \qquad L_j(w+w^{-1})=w^j+w^{-j}.
$$
Then $k u_{jk}=j u_{kj}$ by taking the zero residue of $P_j\,dP_k$ at infinity. The left side of (3) at $P_j,P_k$ is $j\mathbf1_{j=k}-k u_{jk}$ by [the polynomial kernel identity](ChordalKernel.md#1-getting-the-logarithm-including-boundary-landings), pairing the Cauchy transform $R_{P_j}$ with $L_k'$ and using $z=w+w^{-1}$. Twice the real part of the first term on the right is
$$
    \sum_{l\ge1} l(\mathbf1_{l=j}-u_{jl})(\mathbf1_{l=k}-u_{kl})
$$
by reflection and the exterior disk Dirichlet integral. Twice the real part of the second is $j\mathbf1_{j=k}-\sum_l l u_{jl}u_{kl}$ by the polarized area formula. For the latter, integrate $\overline{P_j}\,dP_k/(2\pi i)$ on $\Psi(|w|=R)$ and send $R\downarrow1$. Adding gives the required real part.

For real polynomials $P,Q$ the imaginary parts cancel. Use
$d\Im U\wedge d\Im V=-\Im(\overline{U'}V')\,dA$ and Stokes first on the upper exterior of the ellipse $z=w+1/w$, $|w|=R>1$, for $U=R_P$, $V=R_Q$. The real boundary contributes zero and the closing semicircle at infinity contributes zero in the limit. On the upper half ellipse replace the imaginary parts of the residuals by $-\Im P(\Psi(w))$ and $-\Im Q(\Psi(w))$. The error tends to zero as $R\downarrow1$, since $\Im H_P,\Im H_Q$ and their tangential derivatives are $O(R-1)$ on the ellipse. The other factors are uniformly bounded, and one can integrate by parts if necessary, as the endpoint imaginary parts vanish. The image arc has the opposite orientation to the boundary of the bounded upper region inside the equipotential. A second Stokes calculation on that region proves the cancellation in the limit, using finite energy and decrease of the bounded regions to $M^+$. Sesquilinearity now proves (3).

## 2. The full range

Let $\mathcal P$ be the polynomial closure in $L^2(M^+,dm)$ and $\Omega=\mathbb H\setminus M$. Under restriction to the two regions we claim
$$
    \boxed{\displaystyle
       A^2(\Omega)\oplus\mathcal P
               = A^2(\mathbb H)\ \oplus^\perp\ \mathcal W\mathcal K.} \tag{4}
$$
Here the half-plane space is embedded by restricting each function to both regions. Its second restriction lies in $\mathcal P$. Indeed the map
$$
       (\mathcal D h)(z)=\int_0^\infty \sqrt t\, e^{itz}h(t)\,dt
$$
is unitary from $L^2(0,\infty)$ to $A^2(\mathbb H)$ by Plancherel and the Cauchy–Riemann equation on horizontal lines. For surjectivity see also [the half-plane Fourier argument](ChordalTime.md#7-the-scale-of-the-orders-that-escape).
 Compact smooth inputs supported away from zero give entire functions uniformly approximable on $M$ by polynomials.

For such inputs $h$, put $u=\mathcal D h$. Orthogonality follows from
$$
       \int_{\mathbb H}\bar u\, P'\,dm
             -\int_{\mathbb H}\overline{u(F)F'}\, H_P'\,dm=0 .
$$
Each term is zero separately. The analytic factors $u$ and $u(F)F'$ decay faster than every power at infinity by integration by parts and the exterior expansion. On bounded sets use the local square integral of $F'$. On every horizontal line close the contour upward after conjugating the integral and replacing the conjugated polynomial on that line by the appropriate polynomial reflection.

For completeness identify $A^2(\Omega)$ with $A^2(\mathbb H)$ by pullback under $F$, including multiplication by $F'$, and then with positive frequencies by $\mathcal D$. Restriction from the half-plane to $\Omega$ becomes the operator $C$ of [FlowDeterminant](FlowDeterminant.md#2-two-positive-operators) with a unitary modulation on the right to account for the translation by $-1/2$. The first coordinate of $\mathcal W$ becomes $-S$ where
$$
       S h(t)=\sqrt t\iint e^{-itx}h(y)\,dK(x,y).
$$
This is because $R_P$ is the Cauchy transform of the corresponding signed density by [ChordalKernel (3)](ChordalKernel.md#1-getting-the-logarithm-including-boundary-landings). We have
$$
                   SS^*=L,\qquad CC^*+SS^*=I,                         \tag{5}
$$
with $L(t,s)=\sqrt{ts}\iint e^{-itx+isy}\,dK(x,y)$. Indeed the first formula is the Gram of the vectors $\sqrt t\,e^{itx}$ in $\mathcal K$, which belong to the completion by polynomial approximation. One can integrate them against compactly supported inputs first. The second formula is the triangular identity of FlowDeterminant.

Consequently the orthogonal projection onto the right side of (4) has first diagonal block $I$. Since it is a projection, the off-diagonal blocks vanish. Its second-coordinate range contains all polynomials by (2), and is closed. This proves (4).

We use the [joint exceptional-area proof](swarm/exceptional/ZeroExceptional.lean) for the nullity of $\partial M$. It follows that $\mathcal P$ is the full Bergman space of the interior of $M^+$. Here is a proof to address contacts between components. More generally, for a compact planar set $X$ with connected complement and null boundary, let $h$ be square integrable and holomorphic on the interior and orthogonal to polynomials. The Cauchy transform $g$ of $\bar h\mathbf1_X\,dm$ vanishes on the complement by the expansion at infinity and connectedness. It belongs to $W^{1,2}$ with $\bar\partial g=\bar h\mathbf1_X$. Indeed it is locally square integrable by the locally integrable convolution kernel, and the other derivative has the same square norm by the Fourier multiplier of modulus one.

For a boundary point $z$ every circle centered there meets the open complement in an arc by connectedness and unboundedness. Almost every circular slice of $g$ is Sobolev and zero on such an arc, so integration of the angular derivative gives
$$
      \int_{B(z,\epsilon)} |g|^2\,dm
                 \le C\epsilon^2\int_{B(z,\epsilon)}|\nabla g|^2\,dm .
$$
Using a maximal $\epsilon$-separated net of boundary points and balls of radius $3\epsilon$ gives bounded overlap. Thus the integral of $|g|^2/\epsilon^2$ within distance $\epsilon$ of the boundary tends to zero by boundary nullity and absolute continuity of the gradient integral. Distance cutoffs and mollification approximate $g$ in $W^{1,2}$ by smooth functions supported compactly in the interior. Integrating their $\bar\partial$ derivatives against $h$ proves $\int_X|h|^2dm=0$.
 Apply this to $X=M\cap\overline{\mathbb H}$. Its complement is connected since $\Omega$ is connected and can be joined to the lower half-plane through the exterior real rays.

## 3. A spectral contribution at exactly one

Use $v(t)=\sqrt t\,\phi(t)$ and the finite measure $\omega$ in [FlowDeterminant (12)](FlowDeterminant.md#6-a-common-measure). There is an exact power relation
$$
           \int x^k\,d\omega(x)
              =\langle\mathbf1,(I-\mathcal V^*\mathcal V)^k
                                        \mathbf1\rangle_{\mathcal K}
                        \qquad(k\ge0).                               \tag{6}
$$
Indeed $v=S\mathbf1$, $S^*S=I-\mathcal V^*\mathcal V$ by (3), $SS^*=L$, and the spectral measure of $L$ at $v$ is $x\,d\omega(x)$. This proves (6) for positive $k$, and the total masses agree.

In particular
$$
       \omega(\{1\})=\|\operatorname{proj}_{\ker\mathcal V}
                                       \mathbf1\|_{\mathcal K}^2>0 .    \tag{7}
$$
To see positivity use the real symmetric normalized Grunsky matrix $C_M$ of $\Psi$ with entries $\sqrt{k/j}\,u_{jk}$. In the notation of §1, for $P=\sum x_j P_j/\sqrt j$ the polynomial input norm squared is $\langle x,(I-C_M)x\rangle$ by (3) and its proof. Its full physical norm squared on $M$ is $\langle x,(I-C_M^2)x\rangle$ by the area formula. Thus the identification with $(I-C_M)^{1/2}x$ extends to the orthogonal complement of the $+1$ eigenspace. The $-1$ eigenspace lies in the kernel of the full physical map, hence in that of $\mathcal V$.
 By [the paired-ray argument of Response §1](Response.md#1-exact-endpoint-eigenvectors), if $E_-$ projects onto this eigenspace then $E_-e_1\ne0$. In fact it projects onto arbitrary finite coordinates. This gives $\omega(\{1\})\ge2\|E_-e_1\|^2>0$ and infinite multiplicity at one in $L$, since $S$ is isometric on $\ker\mathcal V$.

This mass is smaller than $m_0-a/2$, the first moment of $\omega$. Indeed $\int x(1-x)\,d\omega(x)>0$ by [FlowDeterminant §6](FlowDeterminant.md#6-a-common-measure), since the integral of the exponential over $M^+$ tends to $a/2>0$ at zero frequency. In particular, if $b(\lambda)$ denotes the infinite-cutoff endpoint response of that section, then
$$
           \lim_{\lambda\uparrow1}(1-\lambda)b(\lambda)
                          =\omega(\{1\})
$$
by dominated convergence. This term survives arbitrarily high powers, even though every finite frequency compression has norm strictly below one.

## 4. Projection onto one attached component

Consider $U$ equal to the upper part of the main cardioid or the period-two disk. Write $J_U$ for the conformal map of $\Omega_U=\mathbb H\setminus\overline U$ onto $\mathbb H$ with $J_U(c)=c+O(1/c)$ at infinity, $F_U=J_U^{-1}$ and $A_P=[P(F_U)]_+$. Write $\Pi_U$ for the corresponding projection in (1). We claim
$$
     \boxed{\displaystyle
       (\mathcal W\Pi_U H_P')(c)=
        \begin{cases}
             P'(c),&c\in U,\\
             P'(c)-(A_P\circ J_U)'(c),& c\in\Omega_U .
        \end{cases}}                                                 \tag{8}
$$

The proposed vector is square integrable by its expansion and change of variables, as in §1. It is holomorphic on $\Omega$ and in the interior of $M^+$ since $U$ is a whole component there. One can see the component assertion directly from the two multiplier charts in §5. A point where the multiplier has modulus one cannot belong to the same interior component as the attracting patch. Otherwise convergence of the critical orbit along the relevant multiples of the period would extend to that component by normality and the identity theorem. The limiting periodic branch would be nonrepelling throughout since locally uniform convergence to a repelling cycle would force an exact preperiodic relation at each such parameter. The countably many polynomial equations for these relations cannot cover an open set. The multiplier would attain its maximum modulus in the component, a contradiction. The proposed vector is orthogonal to $A^2(\mathbb H)$ by the same argument as in §2 using $F_U$. Thus (4) puts it in the range of $\mathcal W$.

It agrees with (2) on $U$. Every vector in $\mathcal W\mathcal K$ vanishing on $U$ is orthogonal to the restrictions of $A^2(\mathbb H)$ on $\Omega_U$. These restrictions are dense in $A^2(\Omega_U)$. Indeed after a Möbius map of the half-plane to a disk the image of $\Omega_U$ is a Jordan domain with null boundary, and the polynomial density proof in §2 applies to its closure. Pull back the polynomials as holomorphic differentials. The proposed vector is holomorphic on $\Omega_U$, so it is orthogonal to every such vanishing vector, proving minimality and (8).

For $P=c$ the norm squared in (8) is
$$
       m(U)+\int_{\Omega_U}|1-J_U'|^2dm=[c^{-1}]J_U(c).              \tag{9}
$$
This follows from [the half-plane area calculation](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density) by change of variables. For general capacity, translate and dilate first to normalize the exterior at infinity, then scale both sides back by the square of the dilation.
 More generally with
$\ell_U(P)=\langle\Pi_U\mathbf1,H_P'\rangle$ we get
$$
               \ell_U(P)=[c^{-1}]P'(c)(J_U(c)-c).                   \tag{10}
$$
For a direct check apply the real-part and imaginary-part argument of §1 to the two fields in (8) with the hull $\overline U$. In the real basis normalized on its true exterior circle $|w|=R$ use the inverse map $w+b+\sum_{l\ge1}b_l w^{-l}$ and slit parameter $w+b+R^2/w$. The constant input pairs with the $j$th polynomial of leading mode $w^j$ to give $R^2\mathbf1_{j=1}-u_{j1}$, since the negative modes have weights $lR^{-2l}$. Equivalently this is $-[z^{-1}]P(F_U(z))$ in the slit coordinate, as $H_{P_j}$ pulls back to $w^j+R^{2j}w^{-j}$. The latter expression equals (10) by integration by parts and substitution. This calculation uses only the smaller hull.

The orthogonal complement in (8) has physical derivative $(A_P\circ J_U)'$ on $M^+\setminus\overline U$, and zero on $U$. At $P=c$ this gives the exact split
$$
       m_0-\|\Pi_U\mathbf1\|^2=
             \int_{M^+\setminus\overline U}|J_U'|^2\,dm
              +\int_{\mathbb H}|1-(J_U\circ F)'|^2\,dm .             \tag{11}
$$
Thus removing a known projection leads to a transformed residual set with a Jacobian in its area integral.

## 5. Two explicit maps

The multiplier charts from the unit disk are $c_1(z)=z/2-z^2/4$ and $c_2(z)=-1+z/4$ by solving the fixed and period-two equations. Let $U_1,U_2$ denote the upper parts. Their exterior maps normalized as in §4 are
$$
   \boxed{\begin{aligned}
       J_1(c)&=\frac14+\frac{\pi^2}{12}
                     -\frac{\pi^2}{4\sin^2(\pi/\sqrt{1-4c})},\\
       J_2(c)&=c+\frac1{16(c+1)}.
   \end{aligned}}                                                      \tag{12}
$$
Indeed $u=1/\sqrt{1-4c}$ maps $\Omega_{U_1}$ onto $0<\Re u<1/2$, $\Im u>0$. The two fixed multipliers are $1\pm1/u$ and both must have modulus greater than one. The function $\sin^2(\pi u)$ maps this half-strip conformally onto $\mathbb H$ by reflection or the Joukowski map on an exterior semicircle. The affine constants after inversion give $J_1(c)=c+O(1/c)$. The second formula is the Joukowski map for the translated semicircle.

The $1/c$ coefficients in (12) now give the two norms in (1). For the mixed term, (10) at the second component gives $\ell_{U_2}(P)=P'(-1)/16$. The evaluation extends continuously to all inputs. Indeed $P'$ is controlled on the **full** disk of period two by $\|P'\|_{L^2(M)}\le\sqrt2\|H_P'\|_{\mathcal K}$ from the two Grunsky forms in §3. Apply (8) for the first component, using holomorphic continuation from the upper half of the period-two disk, to get $(1-J_1'(-1))/16$ as claimed.

One can verify more than the constant inputs. For any orthonormal basis $(h_l)$ of polynomial inputs with $h_l=H_{Q_l}'$, put $U_{j,l}(z)=(Q_l\circ c_j)'(z)$. Then throughout the unit bidisk
$$
 \begin{aligned}
  \sum_l U_{1,l}(z)\overline{U_{1,l}(w)}
         &=\frac1{(1-z\bar w)^2}-\frac1{(2-z-\bar w)^2},\\
  \sum_l U_{2,l}(z)\overline{U_{2,l}(w)}
         &=\frac1{(1-z\bar w)^2},\\
  \sum_l U_{1,l}(z)\overline{U_{2,l}(w)}
         &=\frac{c_1'(z)\overline{c_2'(w)}}{(c_1(z)-\overline{c_2(w)})^2}.
 \end{aligned}                                                        \tag{13}
$$
In fact (4) gives $\mathcal V\mathcal V^*=I-P$ with $P$ restriction followed by its adjoint as in FlowDeterminant. On the interior the kernel of $P$ is the half-plane Bergman kernel $-1/(c-\bar b)^2$. On each separate component the kernel of $I$ is its own Bergman kernel, with zero cross-component entries. On the two upper half disks use $-z-1/z$ as the chart to the upper half-plane and subtract the pulled-back half-plane kernel to obtain (13). The full-disk norm bound above makes each vector of evaluations locally bounded in $\ell^2$ on the full disk. Holomorphic continuation gives (13) there.

For example at physical centers $0,-1$ this realizes the rational Gram matrix
$$
                 \begin{pmatrix}3&1\\1&16\end{pmatrix}.
$$
Orthogonalizing the monomials using the rational moments of $K$ gives rational entries in every finite partial matrix because the normalization enters squared. In the main chart the second term of (13) is the kernel of
$$
       (Df)(z)=\frac1{(2-z)^2}f\left(\frac1{2-z}\right).
$$
For $u=c_1'=(1-z)/2$ we have
$$
       D^l u=\frac{1-z}{2(1+l(1-z))^3},\qquad
       \langle u,D^l u\rangle_{A^2(\mathbb D)}
                    =\frac{3}{8(l+1)^4}.
$$
The first identity follows by iteration and the second by the constant and linear coefficients. Thus the squared norm of the least input producing $u$ is $\sum_{l\ge0}\langle u,D^l u\rangle=3\zeta(4)/8=\pi^4/240$, consistently with the direct conformal calculation. Indeed the observation operator $T$ for this chart has $TT^*=I-D$ by (13), and $D$ is positive since $(2-z-\bar w)^{-2}=\int_0^\infty t e^{-2t}e^{tz+t\bar w}\,dt$. For $u\in\operatorname{ran}T$ the least squared norm is $\lim_{\epsilon\downarrow0}\langle u,(TT^*+\epsilon I)^{-1}u\rangle$ by polar decomposition. Expand this inverse and use monotone convergence.

[Exact finite checks](check_component_projection.py) verify the elementary factors. Even at the main component, dropping every $l>0$ in the last sum gives the full component area in units of $\pi$, whereas the projection uses every term. The unknown first moment for the whole Mandelbrot set in (6) is still required.
