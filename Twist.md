# Moving the angular exponent

Informal proof for review, December 28, 2026. The spectral shift of [Phase](Phase.md) can be varied continuously. Its dependence on the external angle is explicit in the following sense. In sign coordinates the difference of *any two* of the resulting operators extends analytically in the exterior parameter variable, with a rank-one value at infinity. The resolvent average is a beta integral. One of its scalar residues gives the desired coordinate directly. [Spectrum](Spectrum.md) uses this family to isolate the area as one weighted sum, which remains unevaluated.

Keep the notation of Phase with $W=w^2$ and $c=\Psi(W)$. Use the **whole** Hilbert space of the signs, with constant unit vector $\mathbf1$ and $P=\mathbf1\mathbf1^{\mathsf T}$. Under the code at $w=e^{it}$ take angular coordinate
$$
      -\pi<\theta<\pi,\qquad e^{iu}=-W e^{i\theta}.
$$
On $|w|>1$ put $q_\sigma=(c-X_\sigma)/W$. This is holomorphic and nonzero including infinity, with $q_\sigma(\infty)=1$, by escape of the critical value. We use its log $\ell_\sigma$ with value zero at infinity.

For $0<\alpha\le1$ define
$$
 \mathcal L_\alpha(\xi)=\sum_{n\ge0}\frac{\xi^{n+\alpha}}{n+\alpha},\qquad
 H(v)=\frac{c-\psi_c(-Wv)}{W}.
$$
At a boundary landing $H$ is a univalent normalized exterior map. It omits zero and $H(v)=v+c/W+O(1/v)$. Fractional powers are initially defined by a choice of $\log v$ and the log of $H(v)/v$ at infinity. The kernel of $M_\alpha$ in angular variables is
$$
    \mathcal L_\alpha(H(e^{i\theta})/H(e^{i\phi})).                   \tag{1}
$$
The series here only defines a germ. We specify the continuation below.

## 1. Fixed spectrum

Write $p\in\alpha+\mathbb N_0$. For $0<\alpha<1$ let $d\in1-\alpha+\mathbb N_0$, and at $\alpha=1$ take $d\in\mathbb N_0$. On log lifts of exterior variables one has
$$
 \mathcal L_\alpha(H(v)/H(u))-\mathcal L_\alpha(v/u)
     =\sum_{p,d} h^\alpha_{pd} u^{-p}v^{-d}.                         \tag{2}
$$
For clarity, start at $|u|\gg|v|\gg1$. Put $x=1/u$, $y=1/v$, $J(x)=xH(1/x)$. The difference is
$$
       (x/y)^\alpha\int_1^{J(y)/J(x)}
                     \frac{r^{\alpha-1}}{1-rx/y}\,dr .
$$
On the straight path the factor $y-x$ in the differential cancels the same factor of the denominator, leaving $x^\alpha y^{1-\alpha}$ times a regular series. The germ continues on the universal covering of the product exterior. Indeed after the coincident point pole is removed on matched lifts by subtraction, at shifts of $2\pi i$ the residues also agree because $H(v)/v$ has a single-valued log. The derivatives in both log variables are holomorphic, so give a primitive on the cover. The series at infinity gives the correct monodromy under each period and thus, after extracting the two powers, a holomorphic function in the bidisk. One can see removability at the axes by the double Laurent series since there are no negative powers at the origin.

Define $P_p(y)$ by taking $p$ times the coefficient of $u^{-p}$ in $\mathcal L_\alpha(y/H(u))$. It is $y^\alpha$ times a monic polynomial of degree $p-\alpha$. Then
$$
       P_p(H(v))=v^p+p\sum_{d} h^\alpha_{pd} v^{-d}.               \tag{3}
$$

The matrix with entries $\sqrt{pd}\,h^\alpha_{pd}$ for $d>0$ is contractive. Take a finite sum $f(y)=\sum_p a_p P_p(y)$. Integrate $|f'(y)|^2dm(y)$ over the interior of the curve $H(|v|=r)$, $r>1$. Green's formula applies on removing a small disk about zero since the boundary products are single valued and the small circle contributes $O(\epsilon^{2\alpha})$. Thus
$$
        \sum_{d>0} d r^{-2d}\left|\sum_p a_p p h^\alpha_{pd}\right|^2
                   \le \sum_p p r^{2p}|a_p|^2 .
$$
Decrease $r$ to one. For $0<\alpha<1$ this proves a uniform square-sum bound at fixed $\alpha$ on all of the $h^\alpha_{pd}$ by Cauchy-Schwarz with the row and column bounds,
$$
    \sum |h^\alpha_{pd}|^2\le
       \Big(\sum_p p^{-2}\Big)^{1/2}\Big(\sum_d d^{-2}\Big)^{1/2}.
$$
At $\alpha=1$ the same works for $d>0$. The remaining column is the log of $H(u)/u$ by (2). Its squared boundary norm is twice the squared norm of its real part, bounded uniformly at landings by the small-disk estimate in PairLog §1 on the dynamic equipotentials and the bound on $|c|$.

Define (1) by the angular series from (2) in $L^2$. The bare sum at equal radii is the Fourier series in $\theta-\phi$ with shift $\alpha$. This also gives the limit by continuation from infinity at a common decreasing radius. Indeed the correction series converges in norm, and the bare term is continued radially from smaller ratio. Against the basis $e^{i(n+\alpha)\theta}$ for integers $n$ one has
$$
 M_\alpha e^{ip\theta}=P_p(H(e^{i\theta}))/p,\qquad
 M_\alpha e^{-id\theta}=0.                                         \tag{4}
$$
In particular $M_\alpha$ is Hilbert-Schmidt with nonzero eigenvalues precisely $1/p$. For $0<\alpha<1$, (2) for complementary exponents is transposed, by the log derivatives or by inversion in the integral. Therefore
$$
 M_\alpha-M_{1-\alpha}^{\mathsf T}
   = M_{1/2}-M_{1/2}^{\mathsf T}+\pi\cot(\pi\alpha)P .             \tag{5}
$$
Indeed the bare difference is the kernel of the inverse on all modes $n+\alpha$ with multiplier $1/(n+\alpha)$. Its derivative in $\theta$ vanishes off the diagonal and its jump is $2\pi i$. Quasiperiodicity gives $\pi\cot(\pi\alpha)+i\pi\operatorname{sgn}(\theta-\phi)$ on the open square off the diagonal.

## 2. Analytic differences in sign coordinates

Take $0<\alpha,\beta\le1$. We claim
$$
 \boxed{\quad M_\alpha-M_\beta\ \text{extends holomorphically in sign coordinates},
 \qquad (M_\alpha-M_\beta)(\infty)=d_{\alpha\beta}P,\quad}            \tag{6}
$$
with bounded Hilbert-Schmidt norm, where
$$
 d_{\alpha\beta}=\sum_{k=0}^\infty
                   \left(\frac1{k+\alpha}-\frac1{k+\beta}\right).
$$
Write $F(s)=\mathcal L_\alpha(e^s)-\mathcal L_\beta(e^s)$ as a germ at zero. It is regular there since $F(0)=d_{\alpha\beta}$ by convergence from below and
$$
                     F'(s)=\frac{e^{\alpha s}-e^{\beta s}}{1-e^s}.
$$
Consider
$$
                F(\ell_\sigma-\ell_\tau)                            \tag{7}
$$
continued from infinity. For distinct sign sequences the argument never meets $2\pi i\mathbb Z$ at finite $|w|>1$ by PairLog §2. Thus continuation is single valued on the exterior including infinity. It is bounded on compact subdisks in $z=1/w$ uniformly in the two signs. Indeed $q_\sigma,q_\sigma'$ and their logs are uniformly bounded on these compact sets by joint continuity, and for pairs with long common prefix the log difference stays close to zero uniformly. For the other pairs use compactness away from the diagonal and continuation along radii.

The kernel (7) has an $L^2$ boundary value in time and the two signs. First $\ell_\sigma$ has such a boundary value by the uniform log-square bound on $|X_\sigma-c|$ in the sign measure and the analytic log with mean zero in time. Next let $\delta=\ell_\sigma-\ell_\tau$. In $1/2<|z|<1$,
$$
 |(F(\delta))'|\le
       2|\delta'|+2|(\log(1-e^\delta))'|.
$$
The last derivative is $L'_{\sigma,\tau}+(1+b)/z-\ell_\tau'$ by the gap expression in PairLog. Thus the squared derivative of (7) is integrable against $\log(1/|z|)dm(z)$ and the sign measures. This follows for each analytic term from the power-series identity
$$
 \int_{\mathbb D}|f'(z)|^2\log(1/|z|)\,dm(z)=
                        \tfrac12\sum_{j\ge1}|[z^j]f|^2.
$$
Apply the same identity back to (7).

To verify that (7) gives precisely the boundary difference, start on the unbroken ray at $w=R e^{it}$, $R>1$. The motion of the scaled difference $(c-z_R(\rho,u))/W$ has log lift starting asymptotically at $\log(\rho/R^2)+i\theta$, since $e^{iu}=-e^{2it+i\theta}$. At large $R$ the model $1+(\rho/R^2)e^{i\theta}$ has relative error $O_\theta(1/R)$ uniformly along the ray by LinearCuts. Its log stays in the open strip $|\Im s|<\pi$, a positive distance from the edges for fixed $\theta\in(-\pi,\pi)$. It ends near zero. Thus at all $R>1$ the terminal log is precisely $\ell_\sigma$ by continuity. For two rays the difference of the log lifts at large $R$ stays in the open strip $|\Im s|<2\pi$. The continuation of $F$ from $i(\theta-\phi)$ then ends on the germ at zero for sufficiently large $R$. Unbroken distinct rays avoid collisions and do not pass through $c$ off the discarded cuts. Continuity in $R$ gives the same determination as (7) throughout the exterior.

The passage to the boundary uses the same stopped-ray argument as Phase §2. At any fixed stopping height $h>0$ the limiting values as $R\downarrow1$ are those of (2), by univalent continuation above the critical level and convergence on compact radial portions including the end at infinity. As $h\downarrow0$ they tend in joint norm to the kernel difference in (1). To compare with the terminal values, discard pairs where any of the terminal distances to $c$ or between the two landings are below $\epsilon$. This costs uniformly vanishing measure by PairLog. Where both motions after stopping are below $\epsilon^2/8$, the logarithm lifts move by $O(\epsilon)$, and so does (7). For the latter use the displayed derivative bound above, integrated along a short straight interpolation of the two points within these disks, homotopic to the given motion. The probability of larger motions is $O(h/\epsilon^4)$ by LinearCuts §2. Thus we obtain (1) in probability at the terminal value and identify its difference with the $L^2$ trace of (7). Since the differences are bounded in Hilbert-Schmidt norm on the boundary, the same holds inside by the Poisson formula. This proves (6). It also proves the agreement of the log used for $q_\sigma$ with the angular lift at the landing.

## 3. A beta integral with a moving pole

For $0<\alpha<1$ let $Q_p(w,\sigma)=P_p(q_\sigma)$ using the analytic log of $q_\sigma$ and the continuation of the polynomial factor. Here $H$ in the definition of $P_p$ is given at exterior parameters by the same formula near infinity. Its coefficients are analytic in $z=1/w$ at zero by the degree bound in LinearCuts, and $H(v)$ tends there to $1+v$. Thus $Q_p$ is bounded and analytic in exterior time for each fixed $p$. Its boundary value is the angular one by §2. At infinity,
$$
 Q_{n+\alpha}(\infty)=\sum_{j=0}^n (-1)^j\binom{n+\alpha}j
                 =(-1)^n(\alpha)_n/n!,                             \tag{8}
$$
where $(\alpha)_n$ is the rising factorial. Indeed for $H(v)=1+v$ take $y^\alpha$ times the polynomial part of $(y-1)^{n+\alpha}/y^\alpha$. The uniqueness in (3) is immediate by the successive leading powers.

The Fourier coefficient of $\mathbf1$ at $p=n+\alpha$ in these coordinates is $(-1)^n\sin(\pi\alpha)/(\pi p)$. Since $M_\alpha Q_p=Q_p/p$ by (3), on a disk about $\lambda=0$ we have
$$
 (I-\lambda M_\alpha)^{-1}\mathbf1
 =\mathbf1+\frac{\lambda\sin(\pi\alpha)}{\pi}
     \sum_{n\ge0}\frac{(-1)^n Q_{n+\alpha}}{(n+\alpha)(n+\alpha-\lambda)} .
$$
The series is norm convergent locally uniformly off the poles since $\|Q_p\|_2^2\le1+p/(1-\alpha)$ by §1. Each of its time coefficients is therefore obtained by termwise integration, and at infinity the resolvent column equals $r_\alpha(\lambda)\mathbf1$, where
$$
    r_\alpha(\lambda)=\frac{\sin(\pi\alpha)}{\pi}
       \int_0^1 s^{\alpha-\lambda-1}(1-s)^{-\alpha}\,ds
       =\frac{\Gamma(\alpha-\lambda)}
                   {\Gamma(\alpha)\Gamma(1-\lambda)} .              \tag{9}
$$
Indeed the integral converges for $\Re\lambda<\alpha$. Expand $(1-s)^{-\alpha}$, use (8) and subtract the value one at $\lambda=0$ to obtain the series. The equality off this half-plane is by meromorphic continuation.

Define
$$
 u_{\alpha,\lambda}=
    (I-\lambda M_\alpha)^{-1}\mathbf1/r_\alpha(\lambda).
$$
This vector is analytic in exterior time wherever defined meromorphically in $\lambda$. The pole at $\lambda=\alpha$ cancels, giving the exact value $u_{\alpha,\alpha}=q^\alpha$. Also
$$
                u_{1-\alpha,-\lambda}^{\mathsf T}
                    u_{\alpha,\lambda}=1.                           \tag{10}
$$
Indeed
$(I-\lambda M_\alpha)(I+\lambda M_{1-\alpha}^{\mathsf T})
=I-\lambda B_\alpha$
for $B_\alpha=M_\alpha-M_{1-\alpha}^{\mathsf T}$ by (4). The inverse of the right side applied to $\mathbf1$ is
$\sin(\pi\alpha)e^{i\lambda\theta}/\sin(\pi(\alpha-\lambda))$
by its angular Fourier series. Its mean is $r_\alpha(\lambda)r_{1-\alpha}(-\lambda)$ by the gamma reflection formula. This proves (10) first at the boundary, hence by holomorphy throughout the exterior.

In particular
$$
           \mathbb E_\sigma u_{1/2,1/2}^2
                      =\mathbb E q_\sigma=\Psi(w^2)/w^2 .
$$
As in Phase §5 the time-weighted product is missing. The relation with complementary exponents in (10) has opposite spectral signs, so it does not directly supply that product.
