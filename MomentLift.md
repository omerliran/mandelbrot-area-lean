# Completing the quadratic shift on the positive measures

Informal proof, 1 January 2027. Use [RieszOrbit](RieszOrbit.md) and [RieszStep](RieszStep.md). We write $dm=dA/\pi$, $K_q(z)=|z|^{2q-2}$, $\gamma(q)=\Gamma(q)/\Gamma(1-q)$. For a monic polynomial $P$ of degree $d\ge2$ put $\beta=1/d$.

Squaring alone acts on $\kappa_P$ by an independent random multiplier. Adding $c$ to $P(c)^2$ uses the dependence on the input. Here we derive a positive matrix of measures, an explicit update of **every row** for squaring and a closed transport equation in the shift variable. The update for the last part has a limitation explained below. Positivity of the matrix does not justify transporting the individual entries by ordinary random scalar velocities.

## 1. The matrix measure

For polynomials $f,g$ of degrees at most $d-2$ define
$$
         \nu_P[f,g]=P_*(f\bar g\,dm).
$$
There is a unique matrix of locally finite measures $M_P[f,g]$, linear in $f$, antilinear in $g$, satisfying
$$
 \boxed{\displaystyle
     \nu_P[f,g]=\beta K_\beta*M_P[f,g],\qquad M_P[f,f]\ge0.}           \tag{1}
$$
We impose $\int_{|v|>1}|v|^{2\beta-2}\,d|M_P[f,g]|(v)<\infty$. In particular $M_P[1,1]=\kappa_P$. These matrix entries need not have finite total mass.

For the construction let $T$ be a monic polynomial with the same degree and define
$$
            \mathcal U(T)=\frac d2\,\mathbb E\log V_W(a(T))
$$
as in [the variance potential](RieszOrbit.md#1-a-logarithm-of-inverse-root-variance), using the roots of $T$. This function is plurisubharmonic. For smooth compactly supported test functions use
$$
 \begin{aligned}
 T_\beta\phi&=-\frac1{4\beta} K_{1-\beta}*\Delta\phi,\\
     \int\phi\,dM_P[f,g]
        &=\int f(c)\overline{g(c)}(T_\beta\phi)(P(c))\,dm(c).         \tag{2}
 \end{aligned}
$$
The kernel $T_\beta\phi$ is smooth and $O_\phi((1+|w|)^{-2-2\beta})$ by moving the derivatives to the power at infinity. This gives absolute convergence. For the diagonal, (2) equals
$$
        2\partial_t\partial_{\bar t}\bigg|_{t=0}
           \int \mathcal U(P+t f-w)\phi(w)\,dm(w).                    \tag{3}
$$
To see it, use (4) of [RieszOrbit](RieszOrbit.md) with $P+t f$ and with $P$, and subtract before letting $s\downarrow\beta$. This gives
$$
     \mathcal U(P+t f-w)-\mathcal U(P-w)
        =-\frac d2\int
         \left(|P(c)+t f(c)-w|^{-2\beta}
                        -|P(c)-w|^{-2\beta}\right)dm(c)
$$
for every $w$ regular for both polynomials. On compact $w$-sets the difference in the integrand decays as $O(|c|^{-4})$ at infinity. On compact $c$-sets both terms are locally integrable in $w$, uniformly in $c$ and bounded $t$. Integrate in $w$ first and differentiate. The first and mixed second derivatives are integrable at infinity by moving derivatives to the power far from the origin. This proves (3), including at polynomials admitting a full collision for one target value. The integral of $\mathcal U(P-w)$ is finite against the test by the potential formula.

For $\phi\ge0$ the function integrated in (3) is subharmonic in $t$ after averaging, by the displayed identity and the submean inequality. Thus (2) defines a positive distribution on the diagonal, hence a locally finite measure. Polarization gives the other entries. For $f$ of degree at most $j$,
$$
  \nu_P[f,f](B_R)=O(R^{2(j+1)/d}),\qquad
  M_P[f,f](B_R)=O(R^{2j/d})\qquad(R\ge1).
$$
The first estimate uses $|P(c)|\gtrsim |c|^d$ at infinity. For the second, majorize the unit disk indicator by a smooth nonnegative compactly supported function $\phi$ and apply (2) to $\phi_R(w)=\phi(w/R)$. We have $T_\beta\phi_R=R^{-2\beta}(T_\beta\phi)(w/R)$. Apply the first estimate in dyadic shells. This also proves the required weighted tail bound since $j\le d-2$.

To prove (1) use a smooth compactly supported $h$ and insert $\phi=K_\beta*h$ in (2). Here $T_\beta\phi=h/\beta$ by (6) of [RieszOrbit](RieszOrbit.md). To justify removing the compact-support condition, decompose the tail by smooth dyadic cutoffs. Each piece at scale $R$ is $R^{2\beta-2}$ times a rescaled test on a fixed annulus with uniformly bounded derivatives of every fixed order. Its contribution to each side of (2) is $O(R^{2\beta-2+2j/d})$ on the diagonal, by the preceding estimates. The series is summable. Convolution with the differentiated dyadic pieces also converges locally uniformly, by the same power estimates. This proves (1).
For uniqueness, from $\nu=\beta K_\beta*M$ test against $T_\beta h$ and use $K_\beta*T_\beta h=h/\beta$. The interchange follows from the weighted tail assumption since
$$
                 K_\beta*|T_\beta h|(w)\le C_h(1+|w|)^{2\beta-2},
$$
by splitting at distance $|w|/2$ from $w$ and using the decay in (2). This recovers (2) on the diagonal and then by polarization.

## 2. The one null direction

At any regular value $w$, the density matrix of $M_P$ is positive semidefinite of rank $d-2$. Its kernel consists of multiples of
$$
       h_w(c)=(c-b)P'(c)-d(P(c)-w),\qquad
              b=-[c^{d-1}]P/d.                                     \tag{4}
$$
Indeed under the variation $P+t f$, the inverse roots $a_i$ have derivatives $v_i=-f(a_i)/P'(a_i)$. Write $u=(\sqrt{W_iW_j}(a_i-a_j))_{i<j}$ and $\dot u=(\sqrt{W_iW_j}(v_i-v_j))_{i<j}$. At regular points (3) gives
$$
       \frac{dM_P[f,f]}{dm}(w)=
          d\,\mathbb E\frac{\|u\|^2\|\dot u\|^2-
                         |\langle\dot u,u\rangle|^2}{\|u\|^4}.
$$
All differentiations are locally uniform after division by the variance as in the analyticity argument in [RieszStep §1](RieszStep.md). Since the weights are strictly positive, this density vanishes exactly for $v_i=\alpha a_i+\eta$ with $\alpha,\eta$ independent of $i$. The centroid is fixed for the allowed $f$, so $\eta=-\alpha b$. Interpolation then gives $f=-\alpha h_w$. Polynomial (4) has degree at most $d-2$ and is nonzero at a regular fiber.

There is no hidden atomic contribution to the null identity. If the largest multiplicity at $w_0$ is $m<d$, the measure $\nu_P[f,f]$ on a disk of radius $r$ there is $O(r^{2/m})$ by local coordinates at the roots. An atom of $M_P[f,f]$ would give a lower bound by a positive multiple of $r^{2/d}$ from (1), a contradiction. At a full collision (4) vanishes identically. Thus the row identity against (4), with the coefficients of $h_w$ multiplying the measures in the target variable, holds on the whole plane.

## 3. All rows of the square step

Put $Q=P^2$, $\epsilon=\beta/2$, and
$$
     C_\beta=\frac1{\gamma((1-\beta)/2)\gamma(\beta/2)}.
$$
Index a basis for degree $\le 2d-2$ by the polynomials
$$
     c^i,\quad P c^i\quad(0\le i\le d-2),\qquad P' .
$$
Indeed their leading degrees are all distinct. Define the following $2$ by $2$ matrix of measures $L_v$ on the $w$-plane, with row and column indices $0,1$. For $v\ne0$, let $w=v^2 T$, with $T$ as in [RieszStep (1)](RieszStep.md). Set
$$
 \begin{aligned}
     L_v^{a,b}(dw)&=(w/v)^a\,\overline{(w/v)^b}\,
                                    \Pr\{v^2T\in dw\},\\
     L_0&=\operatorname{diag}\big(\delta_0,\ C_\beta |w|^{-1}dm(w)\big).
 \end{aligned}                                                       \tag{5}
$$
For $f,g$ of degrees at most $d-2$ we have
$$
 \boxed{\begin{aligned}
     M_Q[P^a f,P^b g](dw)&=\int L_v^{a,b}(dw)\,dM_P[f,g](v),\\
     M_Q[P',P^b g]&=0,\\
     M_Q[P',P']&=d^2 C_\beta |w|^{-1-\beta}dm(w).
 \end{aligned}}                                                       \tag{6}
$$
The first identity retains a complex correlation that the scalar square rule would discard. For example the two diagonal updates alone do not keep the phase of $w/v$.

### The two-dimensional calculation

For a fixed $v$ take $P_*(c)=c^d+v$ in place of $P$ and $Q_*=P_*^2$, where the subscript here denotes a model polynomial. The top left entry of the model pair $1,P_*$ is $\operatorname{Law}(v^2 T)$ by [RieszStep (1)](RieszStep.md). When $v\ne0$ its null polynomial (4) is
$$
                 c Q_*'-2d(Q_*-w)=2d(w-v P_*).
$$
This proves the whole matrix (5) for those $v$. When $v=0$, change variables by $z=c^d$ and then $w=z^2$. The mixed entry of the image measure is zero by cancellation of the two square roots, and the second diagonal entry is $\epsilon |w|^{-1+\beta}dm$. Since
$$
      K_\epsilon*(C_\beta |w|^{-1})=|w|^{-1+\beta}
$$
by the complex beta integral, uniqueness proves (5) also at zero.

### Lifting to the full polynomial

By (1) the base measure $\nu_P[f,g]$ is a mixture of the model images under $c\mapsto c^d+v$, with measure $M_P[f,g]$ on the $v$-plane. Multiply the images in the intermediate variable $z$ by $z^a\bar z^b$ and send them through $z\mapsto z^2$.
For each model these operations give $\epsilon K_\epsilon* L_v^{a,b}$. On both diagonal cases use Tonelli. The convolutions have locally integrable densities, so the two diagonal measure integrals in (6) are locally finite and satisfy the tail condition. Indeed their convolution masses on the unit disk bound the weighted masses on the plane from below by a fixed positive multiple. For the off-diagonal terms apply Cauchy–Schwarz to the positive matrices, first with compactly supported nonnegative tests and then with the same tail weight. Uniqueness gives the first line of (6).

On every regular fiber of $P$ the mixed image with $P'$ vanishes because
$$
                  \sum_{P(c)=z}\frac{g(c)}{P'(c)}=0
$$
by interpolation, using $\deg g\le d-2$. The image with the pair $P',P'$ is $d\,dm(z)$. On squaring $z$ this becomes $\tfrac d2|w|^{-1}dm(w)$. The complex beta integral gives
$$
 \epsilon K_\epsilon*\big(d^2 C_\beta |w|^{-1-\beta}\big)
                                =\tfrac d2|w|^{-1}.
$$
This proves the two remaining lines.

## 4. The parameter shift

Let $Q_\tau(c)=P(c)^2+\tau c$, $D=2d$ and $M_{ij}=M_{Q_\tau}[c^i,c^j]$ for $0\le i,j\le D-2$. For complex $\tau$,
$$
       \partial_\tau M_{ij}=-\partial_w M_{i+1,j},\qquad
       \partial_{\bar\tau} M_{ij}=-\partial_{\bar w} M_{i,j+1}         \tag{7}
$$
whenever the indicated indices exist. These are distribution identities. Use (2) at degree $D$ and differentiate inside the integral. The chain rule supplies the factor $c$ or $\bar c$. The operator $T_{1/D}$ commutes with derivatives, giving the signs in (7) by distributional integration by parts.
For bounded $\tau$ the convergence is uniform at infinity. Each derivative of the kernel gives one additional inverse power of $|Q_\tau|$.

Now take $P=P_n$ of degree $d=2^n\ge2$. In the coordinate $x=c+1/2$,
$$
       Q_\tau(c)=x^D-\frac D8 x^{D-2}+O(x^{D-3}) .
$$
Indeed $P_1=x^2-1/4$ and the coefficient doubles at each squaring. At degree at least four the final linear shift does not affect either displayed term. Consequently (4) gives
$$
       (c+1/2)Q_\tau'(c)-D(Q_\tau(c)-w)
                    =\tfrac D4 c^{D-2}+\sum_{l=0}^{D-3} h_l(w,\tau)c^l.
$$
Each $h_l$ is affine in $(w,\tau)$. It follows that
$$
              M_{D-2,j}=-\frac4D\sum_{l=0}^{D-3}h_l(w,\tau)M_{lj}     \tag{8}
$$
and the conjugate identity eliminates the last column. Thus (7) on $0\le i,j\le D-3$ closes, with initial matrix (6). No derivatives of rational functions singular at a finite $w$ are required to close the equation.

### Evaluating the shift, including uniqueness

A partial differential equation only gives a recurrence if its solution can be recovered from the initial data in an appropriate class. Here we can do this on a separating family of tests with an absolutely convergent series. Write
$$
       \phi_a=D^{-1}K_{1/D}*e^{-|\cdot-a|^2},
                           \qquad a\in\mathbb C.
$$
Then (1) gives
$$
       \int\phi_a\,dM_{ij}
         =\int c^i\bar c^j e^{-|Q_\tau(c)-a|^2}dm(c).                 \tag{9}
$$
For real $\tau$ the right side extends to an entire function of a single complex variable by replacing the square by
$$
           (P^2+\tau c-a)(\bar P^2+\tau\bar c-\bar a).
$$
On every compact $\tau$-set the exponential decays as $O(e^{-|c|^{2D}/2})$ at infinity, giving the claim by domination.

For a matrix of tests $u=(u_{ij})$ on indices $0,\ldots,D-3$, let $\langle u,M\rangle=\sum\int u_{ij}\,dM_{ij}$. In the rest of §4 take $\tau$ real. The ordinary derivative $d/d\tau$ on the path differentiates both the parameter and its conjugate. Define $A_\tau$ as follows. For entry $(i,j)$ send $\partial_w u_{ij}$ to entry $(i+1,j)$ and $\partial_{\bar w} u_{ij}$ to $(i,j+1)$. If either destination would have index $D-2$, distribute it using the multipliers in (8) or their conjugates. Add the resulting terms. Then
$$
             \frac{d}{d\tau}\langle u,M\rangle
                      =\langle(\tfrac{d}{d\tau}+A_\tau)u,M\rangle
                                                \quad(\tau\text{ real}).
$$
The rule holds for compactly supported smooth tests by (7). It also holds for smooth tests with $k$th spatial derivatives $O_k((1+|w|)^{2/D-2-k})$ for every $k$, and likewise for any needed $\tau$ derivatives, locally uniformly in time. Indeed multiply by radial cutoffs at scale $R$. Each derivative of a cutoff costs $O(R^{-1})$ and each multiplier costs at most $O(R)$ on the annulus. The tail errors tend to zero by the shell bounds in §1, uniform on compact time intervals. Equivalently, integrate the rule between two times and pass to the limit there. The extended class is preserved by $d/d\tau+A_\tau$.

The indicated bounds for $\phi_a$ follow by moving derivatives to the power away from its singularity and using Gaussian decay in the remaining part. For $u^{[0]}$ with just the entry $(i,j)$ equal to $\phi_a$, form
$$
          u^{[m+1]}=(\tfrac{d}{d\tau}+A_\tau)u^{[m]} .
$$
Thus for $0\le i,j\le D-3$
$$
 \boxed{\displaystyle
     \int\phi_a\,dM_{ij}\big|_{\tau=1}
          =\sum_{m\ge0}\frac{\langle u^{[m]}|_{\tau=0},M(0)\rangle}{m!}.}    \tag{10}
$$
Absolute convergence follows from (9) and entireness. At every step only the matrix (6) and explicit test operations are required. The resulting functions of $a$ determine the matrix. Indeed (9) convolves $\nu_{Q_1}$ entrywise with a Gaussian. The measures have polynomial growth, and the Gaussian Fourier multiplier never vanishes. Test first on compact frequency sets for injectivity, then use (2). The last row and column follow from (8).

This proves uniqueness in the class with these growth bounds and entire Gaussian pairings (9), and supplies the actual solution in this class without assuming any power series in the untested measure. A pointwise Taylor expansion of the density across moving critical values would require a separate argument.

### A direct algebraic check of the reduction

For a rapidly decreasing smooth $g$ and $\epsilon=1/D$, set $Sg=\epsilon K_\epsilon*g$. The elementary commutations are
$$
     \partial_w Sg=S(\partial_wg),\qquad
     w\partial_w Sg=S(w\partial_wg+\epsilon g).                       \tag{11}
$$
To see the second identity apply integration by parts in the convolution to the factor $(w-v)\partial_v g(v)$. The derivative of $(w-v)K_\epsilon(w-v)$ in $v$ is $-\epsilon K_\epsilon(w-v)$, including at the origin since the boundary term has size $O(r^{2\epsilon})$. Thus if the inputs are $Sg$, the terms of the recursion (10) can all be evaluated using only ordinary differentiated Gaussians against image measures. In particular the reduction (8) on a derivative test is exactly the elementary integration by parts
$$
 \begin{aligned}
  &\int\bar c^j\left[(c+1/2)Q_\tau'(c)\,(\partial_wg)(Q_\tau(c))
                                      + g(Q_\tau(c))\right]dm(c)\\
      &\hspace{8mm}=\int\partial_c\big((c+1/2)\bar c^j
                                       g(Q_\tau(c))\big)dm(c)=0 .
 \end{aligned}
$$

## 5. Two tests for lost information

### No nonnegative distribution of scalar velocities

Suppose one tried to replace the matrix at each regular $w$ by a positive measure $\sigma_w$ on input velocities $z$, so that
$$
               \frac{dM_{ij}}{dm}(w)=\int z^i\bar z^j\,d\sigma_w(z)
                                    \qquad(0\le i,j\le 2).             \tag{12}
$$
This fails at **every sufficiently large target** for the true step, including the starting time, intermediate times and the endpoint. In fact the proof works for every monic polynomial $Q$ of degree $D\ge4$.

Let $m_i=dM_{ii}/dm$. The claimed moment representation implies $m_1^2\le m_0m_2$ by Cauchy–Schwarz. In fact
$$
           m_0=O_Q(|w|^{-2-4/D}),\qquad
           m_1\gtrsim_Q |w|^{-2+2/D},\qquad
           m_2=O_Q(|w|^{-2+4/D}).
$$
The first estimate follows from (11) of [RieszOrbit](RieszOrbit.md). For the other two use the variance derivative in §2. Write $w=u^D$ and take the roots $a_j/u\to\zeta_j$, where $\zeta_j$ are the distinct $D$th roots of unity. For $f(c)=c^i$ the velocities satisfy
$$
          u^{D-1-i}v_j=-u^{D-1-i}a_j^i/Q'(a_j)\ \longrightarrow\
                                                       -\zeta_j^{i+1}/D .
$$
The ratios of velocity differences to root differences are uniformly $O_Q(|u|^{i-D})$ over pairs. This proves the upper bound for $i=2$. For $i=1$, after the indicated rescaling the two difference vectors in §2 have strictly positive Gram determinant whenever all weights are positive, since $\zeta_j^2$ is not affine in $\zeta_j$. Restrict to weights $W_j\ge1/(2D)$, a compact set of positive probability on which the limiting lower bound is uniform. Scaling back proves the lower estimate.

Consequently $m_0m_2/m_1^2=O_Q(|w|^{-4/D})\to0$, contradicting (12). Even the three diagonal entries cannot be moments of one nonnegative scalar velocity distribution. This test does not exclude an update for the first entry alone.

### Reflection preserves the whole input law

For $P=P_n$ of degree $d=2^n\ge4$ put $\widetilde P(c)=P(-1-c)$. Both are monic, with the same root center $-1/2$, the same first inverse Laurent coefficient $1/8$ and the same **whole** $\kappa$, by (1). Yet for
$$
            Q=P^2+c,\qquad \widetilde Q=\widetilde P^2+c
$$
the scalar probabilities differ even after radial averaging.

Write $m=2d-2$ and $B=b_m(P)$ for the inverse coefficient. The first possible change in a positive Laurent index caused by adding $c$ is at $m$, by the residue identity of [LaplaceStep §1](LaplaceStep.md). The change there is $-1/(2d)$ because the term linear in $c$ in the binomial expansion of $Q^{m/(2d)}$ has leading power $c^{-1}$. The inverse for $\widetilde P$ is $-1-X_P(-z)$, so at the even index $m$ the coefficient is $-B$. It follows that
$$
     b_m(Q)=B-1/(2d),\qquad b_m(\widetilde Q)=-B-1/(2d).             \tag{13}
$$
Here $B\ne0$. To see this let $J=\lfloor(2d-1)/3\rfloor$. By stabilization $b_m(Q)=b_m(\Psi)$, in the sense of the coefficient of the limiting exterior map. Use [Valuations §1](Valuations.md#1-the-restricted-analytic-function) with index $N=m$, output power $-1$ and $h=1$. The remainder $e=(2d-1)-3J$ is zero or one, so the correction is odd by (4) there. Thus
$$
                  v_2(b_m(Q))=-1-J-v_2(J!)< -1-n
$$
because $J\ge n$ and $J\ge2$. This differs from $v_2(1/(2d))$, proving the assertion. In the first case $n=2$, the two coefficients in (13) are $-1/16$ and $-3/16$.

Their squares differ. The multiplier for $m$ in (13) of [RieszOrbit](RieszOrbit.md) is strictly positive at degree $2d$, while all earlier squares agree. Thus the radial tails differ for all sufficiently large radii. The normalization in [LaplaceStep](LaplaceStep.md) also fixes the sign at index two, resolving exactly this ambiguity for the true sequence.

## 6. An alternative shift valid for all monic parents

There is a simpler linear transport if we keep one extra row and column. It works even when the centered coefficient of degree $D-2$ vanishes. Keep indices $0\le i,j\le D-2$, so the last ones are included. Define the $(D-1)$ by $(D-1)$ matrix $B_\tau$ by
$$
          c^{i+1}\equiv\sum_{j=0}^{D-2} (B_\tau)_{ij} c^j
                                              \pmod{Q_\tau'(c)} .
$$
These are the usual shift rows, except that the final row contains the lower coefficients of $-Q_\tau'/D$. In particular there is no dependence on $w$.

For a smooth compact test $\phi$, use (2) at degree $D$ directly. In the derivative $\partial_\tau$ one can subtract $Q_\tau'/D$ from $c^{D-1}$ because
$$
       \int Q_\tau'(c)\overline{c}^j(T_{1/D}\partial_w\phi)(Q_\tau(c))
                           \,dm(c)=0                    \quad(j\le D-2).
$$
The integral is absolutely convergent. On each regular fiber this is the same interpolation cancellation as in §3. Thus
$$
     \partial_\tau M=-B_\tau\partial_w M,\qquad
     \partial_{\bar\tau}M=-(\partial_{\bar w}M)B_\tau^*.                \tag{14}
$$
On the real path $\tau=s$ this gives
$dM/ds=-B_s\partial_w M-(\partial_{\bar w}M)B_s^*$.

### Fourier solution

Use the Fourier convention of (8) in [RieszOrbit](RieszOrbit.md). Let $Z_s(\lambda)$ be the fundamental matrix
$$
              \frac{dZ_s}{ds}=i\lambda B_s Z_s,\qquad Z_0=I.
$$
For real $s$ the exact answer is
$$
 \boxed{\displaystyle
       \widehat M(s,\xi)=Z_s(\bar\xi)\widehat M(0,\xi)Z_s(-\bar\xi)^*.}  \tag{15}
$$
The minus sign on the right preserves the plus sign of the second term after Fourier transformation of (14). This is an identity on compactly supported smooth frequency tests. Multiplication by the displayed smooth matrices is then legitimate, regardless of their growth at infinity. It follows by differentiation, or by differentiating the reverse expression with both matrices inverted. This also proves uniqueness for differentiable tempered-distribution solutions of (14) with prescribed initial data. The argument uses existence from (2) for the initial data (6). It does not claim that arbitrary tempered initial data propagate as tempered distributions.

Each matrix $Z_s$ can be computed by the ordinary ordered integral series with factorial convergence on bounded parameter and frequency sets. In fact $\operatorname{tr} B_s=(D-1)b$, where $b$ is the root center of $Q_s$. Hence the determinant of $Z_s$ is $\exp(i\lambda(D-1)bs)$. The whole first row still matters for extracting the new scalar characteristic function.

### A scalar differential equation

With independent Wirtinger derivatives again, for $\xi\ne0$ one has
$$
             Q_\tau'\left(\frac{\partial_\tau}{i\bar\xi}\right)
                           \widehat\kappa_{Q_\tau}(\xi)=0 .            \tag{16}
$$
Here the coefficients of $Q_\tau'$ stand on the left of the derivatives. Indeed the first $D-2$ derivatives give the successive entries in column zero of the Fourier transform, times $(i\bar\xi)^j$. The next derivative uses exactly the final row of $B_\tau$. There is a conjugate equation with the conjugated coefficients, $\partial_{\bar\tau}$ and $\xi$. Off the origin these identities hold at least on compact frequency tests. The initial mixed derivatives through order $D-2$ in each variable are exactly the entries of (6) after the indicated change of basis, Fourier transformation and frequency factors. Thus (16) specifies what data are missing if one tries to use just a scalar differential equation.

## 7. Direct Gaussian tests with a uniform bound

One can skip deconvolution in (10). For $G_a(w)=e^{-|w-a|^2}$, the actual integral
$$
                 \int G_a\,dM_{ij}
$$
is itself entire in the real displacement variable continued to the complex plane. Either (7)–(8) or the constant-in-space system (14) gives the successive Taylor coefficients by the adjoint rule of (10) with initial test $G_a$. For $P=P_n$ and $i=j=0$ the absolute value of the term of order $k\ge1$ at displacement one is at most
$$
                         C_a(C_a k^{-3/8})^k                         \tag{17}
$$
with $C_a$ independent of $n\ge1$. These tests separate all the measures here by the same Fourier argument as in §4.

Indeed with $\epsilon=1/D$,
$$
  T_\epsilon G_a(z)=\frac1{\Gamma(1+\epsilon)}
       \int_0^1 t^\epsilon(1-t)^{-\epsilon}
                              (1-tL)e^{-tL}\,dt,\qquad L=|z-a|^2.
$$
Use the Gaussian calculation of [RieszOrbit §4](RieszOrbit.md), with the kernel parameter $1-\epsilon$, then apply $-\Delta/(4\epsilon)$. Formula (2) holds on this test by rapid approximation, for instance with the bounds of §1 applied on successive dyadic annuli.

Insert $Q_\tau$ and complexify the time variable as in §4. For $\tau=u+iv$, $u,v$ real, take
$$
 L=(P_n^2+\tau c-a)(\bar P_n^2+\tau\bar c-\bar a),\qquad
 A=|P_n^2+u c-a|^2 .
$$
Then $\Re L=A-v^2|c|^2$ and $|L|\le A+v^2|c|^2$. If $|\tau|\le R$, put $S=8(1+R+|a|)^{1/(D-1)}$. Outside $|c|\le S$ we have
$$
         |P_n|^2\ge4(|c|/2)^D,\qquad R|c|+|a|\le |P_n|^2/4 .
$$
Hence $\Re L\gtrsim |P_n|^4$ and $|L|\lesssim |P_n|^4$. Integration in $t$, splitting at $1/2$, costs $O(|P_n|^{-4(1+\epsilon)})$ uniformly for $D\ge4$. This is integrable even with the powers $c^i\bar c^j$ because $i+j\le2D-4$. For the scalar the exterior bound after integration in $c$ is independent of $D$.

Inside the disk the two inequalities for $L$ give
$$
         |(1-tL)e^{-tL}|\le C(1+R^2 S^2)e^{R^2S^2}
$$
by bounding $tAe^{-tA}$. These estimates give uniform domination on compact parameter sets, proving entireness. For the scalar they give the bound
$$
         C_a\exp(C_a(1+R)^{2D/(D-1)}).
$$
Cauchy's inequality with $R=k^{3/8}$ now proves (17), since $2D/(D-1)\le8/3$.

**Scope.** Equations (6) and (15), or (6) and the entire series, supply an exact evolution. The number of initial entries grows with depth. The uniform bound (17) concerns one step and a fixed test width. It gives no uniform interchange at the atom of [RieszStep (4)](RieszStep.md), which is the unresolved area evaluation.

The [rational checks](check_riesz_orbit.py) compare both adjoint updates to direct differentiation after reducing by ordinary integration by parts. They also check the reflection coefficients, model binomial series and radial multiplier recurrence. They do not test the analytic interchanges.
