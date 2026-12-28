# What the full signed sum measures

Informal proof, December 28. This gives every fixed mixed moment
for the same signed weights as [Spin](Spin.md). The Gaussian
calculation distinguishes the area term from the one surviving
the restriction to one choice per pair in [Disk](Disk.md).
The complex weights do not define a probability law.

Take disjoint simple sets $E,O$ of $D$ points each. Use the normalized signed Vandermonde products in alternating order as in Spin §1, write $\langle\cdot\rangle$ for the functional, and put
$$
 \sigma_x={\bf1}_{x\in E}-{\bf1}_{x\in O},\qquad
 s_x=2{\bf1}_{x\in S}-1,\qquad X=\tfrac12\sum_x x s_x.
$$

## 1. Exact order of first appearance

Write $U=R\cap E$, $V=R\cap O$, $r=|U|$, $s=|V|$ for any insertion set $R$. Take $r\ge s$, $k=r-s$, and put
$$
 A=(E\setminus U)\cup V,\qquad B=(O\setminus V)\cup U.
$$
Thus $|B|=D+k$, $|A|=D-k$. Write $\epsilon(B,A)$ for the sign to group the rows as $B,A$ with induced order in each. The leading term of $\langle e^{tX}\prod_{x\in R}s_x\rangle$ is exactly
$$
 \boxed{t^{k^2}\,(-1)^{k(D-k)}\frac{\epsilon(B,A)}{\epsilon(O,E)}
 \frac{\Delta(B)\Delta(A)}{2^k\Delta(O)\Delta(E)}
 \prod_{j=0}^{k-1}\frac{j!}{(j+k)!}.}                            \tag{1}
$$
For $s>r$ exchange the halves throughout. In particular even the insertion of all $D$ spins of one half starts at $t^{D^2}$.

Use the determinant with rows
$$
 [p(x)^T\mid \eta_x e^{tx}p(x)^T],\qquad
 p(x)=(1,x,\ldots,x^{D-1})^T,\qquad
 \eta_x=\sigma_x(-1)^{{\bf1}_{x\in R}} .
$$
Laplace expansion on the last $D$ columns gives the desired expectation after dividing by the determinant for $R=\varnothing$, $t=0$, and multiplying by $(-1)^{|R|}\exp(-t\sum_x x/2)$. Add the first block of columns to the second and group the rows as $B,A$. On $B$ the second block is $(1-e^{tx})p(x)^T$, on $A$ it is $(1+e^{tx})p(x)^T$.

In the expansion on the $D+k$ rows of $B$, every nonzero monomial determinant needs $D+k$ distinct nonnegative degrees. At least $k$ are $\ge D$. They all come from the second block, whose $k$ largest starting degrees are $D-k,\ldots,D-1$. Their shifts therefore cost at least $k^2$ powers of $t$. Any further column from that block costs at least one more power. Equality forces all $D$ first columns and exactly the last $k$ columns, shifted to degrees $D,\ldots,D+k-1$ in some order. The coefficient on $B$ is
$$
 (-1)^k\Delta(B)\det_{0\le i,j<k}(1/(k+i-j)!)
 =(-1)^k\Delta(B)\prod_{j=0}^{k-1}\frac{j!}{(j+k)!}.
$$
Multiply row $i$ by $(k+i)!$ and take the Vandermonde of ascending monic polynomials to verify the determinant. The complementary coefficient on $A$ is $2^{D-k}\Delta(A)$. The column shuffle has sign $(-1)^{k(D-k)}$, and $(-1)^k$ cancels $(-1)^{|R|}$. This proves (1).

## 2. Opposite levels give a complete Gaussian Wick law at every fixed order

Now take $Q=P_m$ monic real of degree $D=2^m$, $h>0$, $E=\{Q=ih\}$, $O=\{Q=-ih\}$ assumed simple. Write
$$
 v_x=Q(x)/Q'(x),\qquad \Omega=\{|Q|<h\},\qquad \Gamma=\partial\Omega,
 \qquad a_\Omega=m(\Omega),\qquad
 dm=dA/\pi .
$$
Use either $h=2^{\lceil\sqrt D\rceil}$ as in Spin, or the
choice in Disk. Both satisfy $(\log h)/D\ge c_0/\sqrt D$
and $R=h^{1/D}\to1$. Define $\mathcal C_\Omega(z)=\int_\Omega (z-u)^{-1}dm(u)$ and
$$
 B_\Omega=-\int_\Omega \partial_z\mathcal C_\Omega(z)\,dm(z).
$$
At every fixed order, coefficientwise,
$$
 \boxed{\log\langle\exp(tX+s\bar X)\rangle
    =ts\,a_\Omega+s^2 B_\Omega+O(e^{-c\sqrt D}).}               \tag{2}
$$
One may take an absolute $c>0$ with the threshold depending on the order. Thus all mixed moments obey Wick's rule to exponential accuracy, with covariances $0,a_\Omega,2B_\Omega$ for $XX,X\bar X,\bar X\bar X$ respectively. The covariance for two barred currents need not be zero. More generally, if $f$ is a finite linear combination of fixed polynomials in $z,\bar z$ with formal parameters and no constant term in those parameters, then
$$
 \log\left\langle\exp\left(\tfrac12\sum s_x f(x)\right)\right\rangle
 =\frac1{2\pi i}\oint_\Gamma q\,dp+O(e^{-c\sqrt D}),
 \quad p=Pf,\quad q=(I-P)f.                                     \tag{3}
$$
Here $P$ is the interior Cauchy projection along the positively oriented analytic curve $\Gamma$. Its complementary projection $N=I-P$ gives exterior analytic functions vanishing at infinity. Both act on the analytic germs along the curve. All expansions below are formal at the origin of the parameters.

### 2a. Why every trace becomes a cycle of divided differences

Write $M_j(F)=V_j^{-1}\operatorname{diag}(F(x):x\in j)V_j$ in the Vandermonde frame for $j=E,O$, and $D_F=M_E(F)-M_O(F)$. With $F=e^f$ and $G=e^{-f}$ the square of the centered expectation on the left of (3) is exactly
$$
 \det\left[I-\tfrac14D_FD_G\right].
$$
Indeed the statistic changes sign by spin complement. Multiply the two determinants in Spin (2) at $F,G$ and use $M_j(F)M_j(G)=I$.

Write $\Delta H(x,y)=(H(x)-H(y))/(x-y)$ with the diagonal filled by differentiation on the analytic collar. The matrix $V_E D_H V_O^{-1}$ has entries $-2v_y\Delta H(x,y)$ for $x\in E,y\in O$ by Lagrange interpolation. The reversed frame $V_O D_H V_E^{-1}$ has entries $2v_y\Delta H(x,y)$ for $x\in O,y\in E$. Consequently
$$
 \operatorname{Tr}(-D_FD_G/4)^n
 =\sum_{\substack{x_{2j-1}\in E\\x_{2j}\in O}}
       \prod_{j=1}^{2n} v_{x_j}\Delta H_j(x_j,x_{j+1}),              \tag{4}
$$
where $H_j$ alternates $F,G$ and $x_{2n+1}=x_1$. Only $2n$ up to the desired total degree are needed, since every factor of divided differences has positive degree.

### 2b. Quadrature on alternating nodes

Let $Z=(Q^{1/D})^{-1}$ be the exterior inverse as in Spin §2. Set $R=h^{1/D}$, $\lambda=\log R\ge c_0/\sqrt D$. Along the sample circle $z=Z(w)$, $v_z=wZ'(w)/D$. Each sum against $v_z$ thus gives the $D$-point trapezoid rule for $dz/(2\pi i)$, with the appropriate rotation. Continue $\bar z$ on this circle analytically as
$$
 S(Z(w))=\overline{Z(R^2/\bar w)} .
$$
On the collar $|\log(|w|/R)|\le3\lambda/4$, $Z$ and the reflected function are bounded, and $Z'$ has polynomial bounds above and away from zero. For example Cauchy gives $|Z'|\le C/\lambda$, and Koebe distortion on the disk applied to $1/Z(C_0^{1/D}/\zeta)$ gives $|Z'|\ge c\lambda$ for any fixed exterior starting level $C_0>2$. In this collar $|Z|\ge1/4$ by the critical orbit bound on $|c|\le1/4$. Koebe's quarter theorem then puts a disk of radius $c\lambda^2$ about each point of the half-width collar inside the larger collar.

All the divided differences are holomorphic in the two independent collar variables after filling the removable diagonal, since $Z$ is univalent. They have at most polynomial growth on the half-width collar at every fixed coefficient. For adjacent points use the disk just obtained and Cauchy estimates for $f$, and for separated points divide the bounded numerator by at least $c\lambda^2/2$. Thus the integrand of (4) in angular coordinates has at most polynomial growth for each fixed coefficient. The trapezoid rule keeps only Fourier indices divisible by $D$ in every variable. Moving the contours by $\lambda/2$ according to the signs of those indices bounds the total error by $O(e^{-c\sqrt D})$ at fixed order. The remaining constant coefficient is the cycle integral with measures $dx_j/(2\pi i)$.

### 2c. Evaluating all continuum traces

The commutator $K_H=[P,H]$ with multiplication by $H$ has kernel $\Delta H(x,y)$ against $dy/(2\pi i)$. For rigor one may parametrize $\Gamma$ by $Z(Re^{i\theta})$ and work on $L^2(d\theta)$. The difference between $P$ and the ordinary circle projection has a smooth kernel because the singularities cancel. The commutators are smooth kernels as well. These are trace class, by absolute summability of their double Fourier coefficients, and their trace is the integral of the diagonal. The Cauchy formula gives the stated two ranges and $P^2=P$. No operator norm uniformity in $D$ is needed here.

By (4) and the preceding quadrature, twice the left side of (3) equals, up to the indicated error, the formal trace-log of $I+K_FK_G$. With respect to $P,N$ this operator is block diagonal, with blocks
$$
    PFP\,GP,\qquad NFN\,GN.
$$
Indeed $K_F=PFN-NFP$ and $FG=1$. Since multiplication by $p$ preserves the interior space and multiplication by $q$ preserves the exterior one, the first block is
$$
 e^{U}e^{V}e^{-U}e^{-V},\qquad U=PqP,\quad V=PpP
$$
on the interior space. The second has the same form with $U=NpN$, $V=NqN$. For example $Pe^{p+q}P=Pe^qPe^pP$ and both compressed exponentials are exponentials of the compressions.

For completeness, the trace-log of such a multiplicative commutator equals $\operatorname{Tr}[U,V]$ whenever $[U,V]$ is trace class. Insert a scalar parameter $u$ in front of $U$. The commutator of exponentials differs from the identity by a series of trace class coefficients since one may commute $U,V$ modulo trace class. Differentiate the trace-log in $u$ and use cyclicity to obtain
$$
 \operatorname{Tr}(U-e^V Ue^{-V})=\operatorname{Tr}[U,V],
$$
by expanding the conjugation, since further commutators with trace class have zero trace. Integrate from 0 to 1. This is a coefficientwise proof and needs no choice of a logarithm.

The first additive commutator is $PpNqP$, and the second is $NqPpN$. Both have trace $\operatorname{Tr}([P,p]q)=\oint_\Gamma q\,dp/(2\pi i)$ since $[P,p]=PpN$ and its diagonal kernel is $p'$. This proves (3). On the boundary the two parts of $\bar z$ are the interior trace of $\bar z-\mathcal C_\Omega$ and the exterior trace of $\mathcal C_\Omega$. This follows from $\bar\partial\mathcal C_\Omega=\mathbf1_\Omega$ and continuity of the Cauchy transform. Therefore
$$
 \frac1{2\pi i}\oint_\Gamma q\,dp
 =\frac1{2\pi i}\oint_\Gamma s\bar z\,d\big(tz+sP\bar z\big)
 =ts\,a_\Omega+s^2 B_\Omega
$$
by Green's formula. This proves (2). The estimate is relative to the moving area and moving $B_\Omega$, without any claim of exponential convergence of those two scalars to their limits. The limits are $a$ and $B_M$ since $\Omega$ eventually agrees pointwise with $M$ at each point, stays bounded, and $\partial\mathcal C$ is the $L^2$ isometry with Fourier multiplier of modulus one given by the quotient of the symbols of $\partial,\bar\partial$.

## 3. What the Gaussian projection says about conjugate pairs

Write $Z(Rw)=Rw+b_0+\sum_{n\ge1} b_n R^{-n}w^{-n}$, $|w|=1$. Let $C$ be the symmetric real Grunsky matrix of the normalized exterior map at this radius, with
$$
 \log\frac{Z(Rw)-Z(Rv)}{R(w-v)}
 =-\sum_{n,m\ge1}\frac{C_{nm}}{\sqrt{nm}}w^{-n}v^{-m}.
$$
In particular $C_{n1}=\sqrt n\,b_n R^{-n-1}$. If $u_n=\sqrt n [w^n]f$ and $v_n=\sqrt n [w^{-n}]f$ for boundary functions in this coordinate, the quadratic in (3) is
$$
 \mathcal Q(f)=u^t v-u^t C u .                                    \tag{5}
$$
Indeed the Faber polynomials with positive parts $w^n/\sqrt n$ have negative Fourier vectors $C e_n$, by expansion of $\log((Z(Rv)-z)/(Rv))$. Thus $Pf$ has negative vector $C u$, and $Nf$ has negative vector $v-Cu$. The constant term is immaterial. The Grunsky contraction also follows here by integrating the squared derivative of Faber combinations over $\Omega$, giving $I-C^*C\ge0$. At fixed finite $D$ the norm is strictly below one by first applying this argument on a slightly smaller regular radius, then scaling both indices by the corresponding diagonal powers. The Faber expansions used in (5) converge for analytic boundary data since the positive Fourier coefficients decay exponentially and the Faber boundary traces have uniformly bounded Dirichlet norm. Alternatively all calculations follow by truncation and continuity of the Cauchy projection on smooth curves.

For $f=z$ the two vectors are $R e_1,R C e_1$ respectively. For $f=\bar z$ they are interchanged. In particular
$$
 a_\Omega=R^2(1-(C^2)_{11}),\qquad
 \boxed{B_\Omega=b_1-R^2(C^3)_{11}},\qquad R^2 C_{11}=b_1=1/8.
$$
This uses the coefficients of $Z$ at infinity, with $D\ge2$.

To project the formal Gaussian on all even functions under $w\mapsto1/w$, write $u=x+y$, $v=x-y$. The even variables are $x$ and the odd ones are $y$. Then
$$
 \mathcal Q=x^t(I-C)x-2x^t C y-y^t(I+C)y .
$$
Eliminating $x$ by the Schur complement gives $-y^t(I-C)^{-1}y$. For $f=\Im z$ one has $y=R(I-C)e_1/(2i)$. The projected mixed covariance is therefore
$$
                 (R^2-b_1)/2\longrightarrow 7/16.                 \tag{6}
$$
There is a direct verification avoiding inverse operators. The function
$$
         g=-i\big(z-b_0-R(w+w^{-1})/2\big)
$$
differs from $\Im z$ by an even function. Its two Cauchy projections satisfy $d(Pg-Ng)=R\,d(w+w^{-1})/(2i)$. Polarizing (3) against any $f$ gives the covariance $\oint f\,d(Pg-Ng)/(2\pi i)$, by integration by parts and analyticity of like projections. This vanishes for every even $f$. Against $f=\Im z$ it gives exactly (6).

This argument projects the limiting Gaussian quadratic form. Proving the variance for the microscopic law proportional to $|\Delta|^2$ needs more than convergence of every fixed moment. The event conditions all even modes simultaneously. The separate
Pfaffian proof in [Disk](Disk.md) establishes that step at
the specified slow sequence of radii. Neither argument provides
a finite expression for the unrestricted coefficient
$R^2(1-(C^2)_{11})$ in the limit.
