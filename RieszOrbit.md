# A probability measure for the Laplace transform of a polynomial

Informal research, 1 January 2027. Throughout, $dm=dA/\pi$, $P$ is monic of degree $d\ge2$ with complex coefficients, $\beta=1/d$ and $I_P(t)=\int e^{-t|P(c)|^2}dm(c)$. Write $K_q(w)=|w|^{2q-2}$ and $\gamma(q)=\Gamma(q)/\Gamma(1-q)$. We use a star for convolution, taking a function as a density against $dm$.

There exists a unique **probability** $\kappa_P$ on the complex plane such that
$$
 \boxed{\displaystyle
   \sum_{P(c)=w}\frac1{|P'(c)|^2}
                 =\beta\int |w-v|^{2\beta-2}\,d\kappa_P(v).}           \tag{1}
$$
This is an identity of locally integrable densities for the image of plane area under $P$. In particular if $Y$ has the ordinary beta distribution with parameters $1-\beta,\beta$ and $V$ independently has law $\kappa_P$, then
$$
 \boxed{\displaystyle
            \frac{t^\beta I_P(t)}{\Gamma(1+\beta)}
                      =\mathbb E e^{-t Y |V|^2}.}                     \tag{2}
$$
So the normalized transform is completely monotone at positive arguments. The probability also recovers the angular information in translates of the polynomial. The [unscaled transform](LaplaceStep.md) is completely monotone immediately from its definition. The factor $t^\beta$ is the substantial change.

The [quadratic step](RieszStep.md) explains how the probability behaves for the critical recurrence $P_0(c)=c$, $P_{n+1}=P_n^2+c$. In particular the normalized Mandelbrot area is the limiting mass inside any fixed circle of radius greater than two, and appears as an atom after rescaling. We have no finite evaluation of this mass.

## 1. A logarithm of inverse root variance

Write $a_1,\ldots,a_d$ for the roots of $P(c)=w$, with multiplicities. Let $W_i=X_i/\sum_j X_j$ for independent Gamma variables $X_i$ of common shape $\beta$ and rate one. This is the Dirichlet distribution with all parameters $\beta$. Define
$$
    V_W(a)=\sum_{i<j} W_iW_j |a_i-a_j|^2,\qquad
    U_P(w)=\frac d2\,\mathbb E\log V_W(a),\qquad
    \kappa_P=\frac{\Delta U_P}{2\pi}.                                \tag{3}
$$
Here $\Delta$ is the ordinary plane Laplacian and the distributional derivative uses $dA$. We first show that (3) gives a probability.

If $P(c)=(c-b)^d+A$, the function $U_P(w)$ equals $\log|w-A|$ plus a constant. Thus $\kappa_P=\delta_A$ and (1) follows by direct substitution. In every other case the inverse roots can coincide but never all at once. On compact sets the maximal pair distance is bounded above and away from zero by continuity of the unordered roots. The variance is bounded above there and bounded below by a positive constant times $(\min W_i)^2$. The logarithm of this minimum is integrable since the marginal weights have beta distributions. Therefore the permutation-invariant expectation in (3) is continuous. Away from critical values the roots are locally holomorphic, and $\log V_W$ is subharmonic as the logarithm of a sum of squares of absolute values of holomorphic functions. The mean inequality persists after averaging and across the finite set of critical values by removability. Thus $\kappa_P$ is positive and has no atoms, since the potential is continuous.

At infinity put $\zeta_j=e^{2\pi i j/d}$ and take $w^{1/d}$ locally. Then $a_j=w^{1/d}(\zeta_j+O(|w|^{-1/d}))$ after ordering them. Each pair distance has the same relative accuracy. Hence
$$
       U_P(w)=\log|w|+c_d+O_P(|w|^{-1/d}),\qquad
       c_d=\frac d2\,\mathbb E\log V_W(\zeta).
$$
Jensen's formula and monotonicity of the mass in disks now give total mass one.

The same construction gives a plurisubharmonic function in the coefficients and $w$ jointly. On holomorphic disks away from the multiple-root locus the same mean argument works. At a multiple root different from a full collision use continuity, removing isolated points on lines and taking parallel limits on any line in the locus. At a full collision the function tends to $-\infty$ by the upper bound on the diameter. This gives the extension by the upper limit.

## 2. The potential as the constant term of a moment

For regular $w$ let
$$
       J_s(w)=\int |P(c)-w|^{-2s}dm(c),\qquad \beta<s<1 .
$$
The [Dirichlet variance identity](DirichletVariance.md) gives
$$
      J_s(w)=\frac1{ds-1}\mathbb E_s V_W(a)^{1-ds},
$$
where the expectation uses Dirichlet parameters $s$ in place of $\beta$. Consequently
$$
       J_s(w)=\frac1{ds-1}-\frac2d U_P(w)+O_w(ds-1)
                                      \qquad(s\downarrow\beta).       \tag{4}
$$
Indeed for fixed $w$ the variance has the same lower bound in the weights as in §1, so a small negative power times any fixed log power is integrable uniformly in $s$ near $\beta$. Differentiating the normalized probability density against the constant one contributes zero. Its derivative is bounded by the density times a constant multiple of $1+\sum_j |\log W_j|$.

Write $\nu=P_*dm$. It has density on the left side of (1) by the change of variables formula. For $s$ sufficiently close to $\beta$, (4) holds with locally uniform error wherever the inverse roots cannot all coincide. Indeed the Dirichlet formula applies also with repeated roots by Tonelli and by the same lower bound on the variance. We already handled a full collision separately. At infinity $\nu$ has density $O(|w|^{2\beta-2})$. On compact sets the truncated integrals for $J_\beta$ over bounded $c$-disks are uniformly bounded, by comparison with $1+|P(c)-w|^{-2s_0}$ for some fixed $s_0>\beta$ close enough to $\beta$.

Subtract at zero before passing to the limit. This gives
$$
   -\frac2d \big(U_P(w)-U_P(0)\big)
          = \int \big(K_{1-\beta}(w-v)-K_{1-\beta}(-v)\big)\,d\nu(v).
                                                                       \tag{5}
$$
The difference is integrable at infinity by one extra power of decay. The integral of its absolute value is $O_P(1+\log(2+|w|))$. To see this for $|w|=R$ large, use the derivative bound on $|v|>2R$. Inside, the term with $-v$ costs $O_P(1+\log R)$ and the term with $w-v$ is bounded. For the latter, on $|v|<R/2$ use $\nu(B_{R/2})=O_P(R^{2\beta})$. On $R/2\le|v|\le2R$ use the density bound and integrate the translated kernel.

## 3. Inverting (5)

For smooth compactly supported $f$, put $\phi=K_\beta*f$ and $g=-\Delta\phi/4$. The function $\phi$ is smooth and decays as $O(|w|^{2\beta-2})$ with an additional inverse power per derivative. In particular $g$ has integral zero, and
$$
                             K_{1-\beta}*g=f .                       \tag{6}
$$
Indeed apply the [complex beta integral](GammaGrid.md) in
$$
      K_{1-\beta}*K_{\beta-\epsilon}
          =\frac{\gamma(1-\beta)\gamma(\beta-\epsilon)}
                    {\gamma(1-\epsilon)}K_{1-\epsilon},
                            \qquad 0<\epsilon<\beta.
$$
Convolve with $-\Delta f/4$ and use Fubini, valid by the same identity with $|\Delta f|$. On the left let $\epsilon\downarrow0$ by domination, placing the two derivatives on $K_{\beta-\epsilon}*f$ for the bound at infinity. On the right the scalar factor is asymptotic to $1/\epsilon$. The constant term of $K_{1-\epsilon}$ integrates to zero against $\Delta f$, and the first derivative at zero is $-\log|w|^2$ in local $L^1$. The limit is $f$ since $\Delta\log|w|^2=4\pi\delta_0$ for plane Lebesgue area.

Multiply (5) by $g$ and integrate with $dm$. The bound following (5) justifies interchanging integrations with the subtraction still inside. Use $\int g\,dm=0$ and (6) to obtain
$$
      \int f\,d\nu=-\frac2d\int U_P g\,dm
              =\frac1d\int \phi\,d\kappa_P .
$$
The last integration by parts follows first with a smooth cutoff at radius $R$ vanishing outside $2R$. Its error is $O(R^{2\beta-2}\log R)$ by the bounds above. This proves (1). Uniqueness follows from the companion of (6) with $\beta$ and $1-\beta$ exchanged.
Indeed integrate the potential of a finite signed measure against $-\Delta(K_{1-\beta}*f)/4$. The convolution of $K_\beta$ with the absolute value of this last function is bounded, by integrability of the kernel near zero and boundedness and integrability of the function. Thus the order of integration can be exchanged and the result is the original measure tested on $f$.

## 4. Consequences for the transforms

Integrate (1) against $e^{-t|w|^2}$. For $v$ fixed,
$$
   \int e^{-t|w|^2}K_\beta(w-v)\,dm(w)
       =\frac1{\Gamma(1-\beta)}
         \int_0^\infty \frac{u^{-\beta}}{t+u}
                  e^{-tu|v|^2/(t+u)}du .
$$
This uses the real Gamma integral and the translated plane Gaussian. Put $y=u/(t+u)$. The density factor becomes $t^{-\beta} y^{-\beta}(1-y)^{\beta-1}/\Gamma(1-\beta)$. This proves (2). In particular for every integer $l\ge0$ and $t>0$,
$$
                  (-1)^l\partial_t^l(t^\beta I_P(t))\ge0,              \tag{7}
$$
and equality for any $l>0$ is possible only for $P(c)=(c-b)^d$. Indeed $\kappa_P$ must be concentrated at zero, so §1 applies.

The Fourier version is also useful. For $\widehat\nu(\xi)=\int e^{2i\Re(\bar\xi w)}d\nu(w)$ in the distributional sense,
$$
        \widehat\kappa_P(\xi)=\frac{|\xi|^{2\beta}}{\beta\gamma(\beta)}
                                 \widehat\nu(\xi)\quad(\xi\ne0).      \tag{8}
$$
Indeed the Fourier transform of $K_\beta$ is $\gamma(\beta)|\xi|^{-2\beta}$, by the same real Gamma integral and the Fourier transform $e^{-|\xi|^2/u}/u$ of $e^{-u|w|^2}$. Both superpositions converge locally in $L^1$ and against rapidly decreasing test functions. Translation and averaging against the probability are legitimate by the uniform convolution bound on test functions. Thus (8) normalizes the oscillatory transform to a characteristic function extending continuously to one at zero. This gives positive semidefinite matrices on all choices of finitely many frequencies.

For a further translation identity, put $0<q<1-\beta$. From (1) and the same complex beta integral,
$$
   J_{\beta+q}(w)=
      \beta\frac{\gamma(\beta)\gamma(1-\beta-q)}{\gamma(1-q)}
                    \int |w-v|^{-2q}d\kappa_P(v).                    \tag{9}
$$
This includes infinite values if present, by positivity.

## 5. A random polynomial description

Choose $W$ as in §1 and, independently, standard complex Gaussian $G_1,\ldots,G_d$ of density $e^{-|z|^2}dm(z)$. Use complex coefficients
$$
     Z_i=\sqrt{W_i}\,G_i-W_i\sum_j\sqrt{W_j}\,G_j.
$$
They sum to zero. The symmetric product over the permutation group
$$
      Q_Z(w)=\prod_{\sigma\in S_d}
                   \left(\sum_{i=1}^d Z_i a_{\sigma(i)}(w)\right)
$$
is polynomial in $w$ by the fundamental theorem of symmetric polynomials. With probability one its degree is $(d-1)!$. Indeed divide each factor by $w^{1/d}$ at infinity. In the limit each is a complex Gaussian of nonzero variance conditional on $W$, using the $d$ distinct directions at infinity. Thus the leading coefficient is nonzero almost surely.

For each permutation the sum in parentheses conditional on the weights has variance $V_W(a_\sigma)$. Hence
$$
       \frac1{(d-1)!}\mathbb E\log|Q_Z(w)|
                         = U_P(w)+d\,\mathbb E\log|G_1|.
$$
The logarithms are locally integrable also in expectation by §1 and finiteness of $\mathbb E|\log|G_1||$. For a full collision include the integrable logarithm at its value. Taking the distributional Laplacian proves
$$
 \boxed{\displaystyle
      \kappa_P=\mathbb E\left(\frac1{(d-1)!}
                         \sum_{Q_Z(v)=0}\delta_v\right),}            \tag{10}
$$
including multiplicities. In particular the potential in §1 can be calibrated at infinity by the expected logarithm of the leading coefficient. Since that expectation is finite in absolute value, factoring the polynomial at one regular point shows log integrability of the root distances there. More explicitly the logarithm of the sum of the absolute values of the coefficients, with its negative part removed, is integrable by Gaussian moments. The elementary bound for roots in terms of this sum and the leading coefficient gives a finite logarithmic moment for $\kappa_P$. Thus
$$
       U_P(w)-c_d=\int\log|w-v|\,d\kappa_P(v).
$$

## 6. On the exterior the density is a sum of squares

Let $R_*$ be the largest modulus of a critical value. Write $X$ for the inverse at infinity,
$$
          P(X(z))=z^d,\qquad X(z)=\sum_{m\ge-1} b_m z^{-m},\qquad
                      b_{-1}=1 .
$$
This expansion converges for $|z|>R_*^{1/d}$. Indeed continuation along exterior loops in the value plane permutes the inverse roots by the $d$-cycle at infinity. The substitution $z^d$ kills this permutation, giving a single-valued branch. By summing over rotations one gets $b_m=0$ for all positive multiples of $d$.

For $|w|>R_*$, write $x=m/d$ in summands and use the Euler beta function $\mathrm B$. We claim
$$
 \boxed{\displaystyle
  \frac{d\kappa_P}{dm}(w)
   =\frac{\sin\pi\beta}{\pi}\sum_{r=1}^{d-2}
        \frac{\sin\pi(\beta+r/d)}{\sin(\pi r/d)}
           \left|\sum_{\substack{m>0\\m\equiv r\bmod d}}
                m b_m(\beta+x)\mathrm B(\beta+x,1-\beta)
                         w^{-1-\beta-x}\right|^2 .}                   \tag{11}
$$
Powers use a common branch. Changing it has no effect on the squares. The series are normally convergent locally, since the beta factors have at most polynomial growth with $m$.

### The slit integral

Use the $d$ cuts in the parameter plane above the ray $w(1+t)$, $t\ge0$. Index them by $j$ cyclically in counterclockwise order at infinity,
$$
     a_j(t)=X(\zeta_j w^{1/d}(1+t)^{1/d}),\qquad
     I_j=\int_0^\infty t^{-s} a_j'(t)\,dt,\qquad \beta<s<1 .
$$
The cuts form a tree on the sphere, joined only at infinity. On their simply connected complement let $F$ be a primitive of $(1-P(c)/w)^{-s}$ using the principal power. Write $A_j$ for the limiting value of $F$ at the finite end of the $j$th cut and $S_j$ for its limiting value in the sector between that cut and the next at infinity. These limits exist since the finite ends have integrable singularities and $F'=O(|c|^{-ds})$ at infinity. Then
$$
              S_j=A_j+e^{i\pi s}I_j,\qquad
              S_{j-1}=A_j+e^{-i\pi s}I_j .
$$
Indeed the upper side in the coordinate $P/w$ has argument $-\pi$ for $1-P/w$. The upper and lower banks have opposite orientations in the positive boundary of the domain. By Stokes,
$$
    |w|^{2s}J_s(w)=\frac1{2\pi i}\oint \bar F\,dF
                      =\frac{\sin(\pi s)}{\pi}\sum_j\bar A_j I_j .
$$
In the boundary integral the two terms involving the product of the partial integral along the cut with its conjugate differential cancel. The end arcs vanish by the same estimates as for the limits. One can truncate at both ends and approach the two banks first.

Use the finite Fourier transform $\widehat I_r=d^{-1}\sum_j\zeta_j^r I_j$ and similarly for $A,S$. Then $\widehat I_0=0$, and for $1\le r<d$,
$$
        \widehat A_r
        =\left(\frac{2i\sin\pi s}{1-e^{2\pi ir/d}}-e^{i\pi s}\right)
                  \widehat I_r
        =-\frac{\sin\pi(s+r/d)}{\sin(\pi r/d)}\,\widehat I_r.
$$
Thus the sign of each summand is explicit. Using the Laurent series in $I_j$ and evaluating the beta integrals gives
$$
 J_s(w)=-\frac{\sin\pi s}{\pi d}\sum_{r=1}^{d-1}
       \frac{\sin\pi(s+r/d)}{\sin(\pi r/d)}
         \left|\sum_{\substack{m\ge-1\\m\equiv r\bmod d}}
                    m b_m\mathrm B(s+x,1-s)\,w^{-s-x}\right|^2 .     \tag{12}
$$
The interchange follows by absolute convergence at the initial radius and the integrability of $t^{-s}(1+t)^{-1+\beta}$. Only the final row includes $m=-1$. In particular when $1<ds<2$ this is the difference of one positive square and $d-2$ nonnegative squares, up to positive rescaling of the functions.

### Removing the pole

Apply $-d\partial_w\partial_{\bar w}$ to (12) and take $s\downarrow\beta$. By (3) and (4) this gives $\kappa_P$ as a density relative to $dm$, at first distributionally. Each derivative replaces the power by $-(s+x) w^{-s-x-1}$. In the last row $(s-\beta)\mathrm B(s-\beta,1-s)$ has a finite limit whereas the sine multiplier vanishes. Thus this **entire row** disappears. All the differentiated series converge locally uniformly, with uniform bounds as $s\downarrow\beta$ by the same beta estimates. This proves (11).

The value of $\kappa_P$ on the exterior determines the complete nonconstant radial tail. Put
$$
              g(t)=\frac{\Gamma(1+t)}{\Gamma(1-t)},\qquad
              h_d(m)=\frac{g((m+1)/d)}{g(1/d)\,g(m/d)}
                                                      \quad(d\nmid m).
$$
Use zero for $g$ at positive integers. Then for $R>R_*$,
$$
 \boxed{\displaystyle
         \kappa_P\{|v|>R\}
          =\sum_{\substack{m\ge1\\d\nmid m}}m |b_m|^2 h_d(m)
                                  R^{-2(m+1)/d}.}                    \tag{13}
$$
Indeed after angular averaging and radial integration the multiplier on $m |b_m|^2 R^{-2(x+\beta)}$ is
$$
       \frac{\sin\pi\beta}{\pi}
       \frac{\sin\pi(x+\beta)}{\sin\pi x}
                m(x+\beta)\mathrm B(x+\beta,1-\beta)^2 .
$$
Use $m=x/\beta$, $\mathrm B(x+\beta,1-\beta)=\Gamma(x+\beta)\Gamma(1-\beta)/\Gamma(1+x)$ and Gamma reflection to get $h_d(m)$. The radial integration of nonnegative terms needs no uniformity down to $R_*$. For $R_*>0$, (13) also holds with $R=R_*$ by increasing limits.

In particular all the multipliers are nonnegative, and the only zeros are $m\equiv-1\bmod d$. This is a different weighting from the [jump on the negative axis](PositiveJumps.md). The gamma quotients do not require complex continuation of a measured Laplace transform.

### The angular mean of the pole limit

To check the normalization at infinity use $P(c)=c^d$. Then (9) reads
$$
      J_{\beta+q}(w)=
           \beta\,\frac{\gamma(\beta)\gamma(1-\beta-q)}{\gamma(1-q)}
                          |w|^{-2q}\qquad(w\ne0).
$$
In particular if $\psi=\Gamma'/\Gamma$, (4) gives
$$
               c_d=\tfrac12\big(\psi(\beta)+\psi(1-\beta)-2\psi(1)\big).
$$
For a general $P$, the angular mean of $U_P$ at $R>R_*$ equals
$$
        c_d+\log R+\frac d2\sum_{\substack{m\ge1\\d\nmid m}}
          \frac{m}{m+1}|b_m|^2 h_d(m)R^{-2(m+1)/d}.
$$
This follows by integrating (13) against $dR/R$ and using the asymptotic from §1. In particular a term of the inverse Laurent series can be absent from the whole exterior density. For quadratic $P$ all terms are absent and the measure is a point mass as in §1.
