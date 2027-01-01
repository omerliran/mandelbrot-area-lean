# A positive variance law for the critical Laplace recurrence

Informal research, 1 January 2027. Write $dm=dA/\pi$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$ and $a=m(M)$. We use $G$ for the Green function of the Mandelbrot set, zero on $M$, and $\mu$ for its harmonic measure from infinity. The exterior inverse and its coefficients are
$$
        \Psi(w)=w+b_0+\sum_{j\ge1}b_j w^{-j},\qquad
        e_j=j b_j^2,\qquad \sum_{j\ge1} e_j=1-a .
$$
The normalized area of $\{G\le t\}$ is
$$
         \mathcal A(t)=e^{2t}-\sum_{j\ge1}e_j e^{-2jt}\qquad(t\ge0).
$$
We will pass from a product of positive Laplace integrals to a variance of randomly weighted centers, and then to the equilibrium law. The order of the negative moment and the law of the weights will vary together.

## 1. The centers at finite depth

Take $n\ge1$, and write $a_1,\ldots,a_d$ for the roots of $P_n$. These centers are simple, since reduction modulo two gives derivative one. For $\theta>0$, take independent positive variables $X_j$ with density
$$
          \frac{x^{\theta/d-1}e^{-x}}{\Gamma(\theta/d)}
                    \qquad(x>0).
$$
Write
$$
       W_j=X_j/\sum_k X_k,\qquad
       B=\sum_jW_j a_j,\qquad
       V=\sum_j W_j|a_j|^2-|B|^2
         =\sum_{i<j} W_iW_j|a_i-a_j|^2.
$$
In particular $0<V\le4$ almost surely. The joint distribution of the $W_j$ is the Dirichlet law with all parameters $\theta/d$.

Use $I_n(t)=\int_{\mathbb C} e^{-t|P_n(c)|^2}\,dm(c)$ from [LaplaceStep](LaplaceStep.md). For $1<\theta<d$,
$$
 \boxed{\displaystyle
   \frac1{\Gamma(\theta/d)}\int_0^\infty I_n(t)t^{\theta/d-1}\,dt
      =\int_{\mathbb C}|P_n(c)|^{-2\theta/d}\,dm(c)
      =\frac{\mathbb E V^{1-\theta}}{\theta-1}.}                      \tag{1}
$$
In fact at each point $c$,
$$
             |P_n(c)|^{-2\theta/d}
          = \mathbb E (|c-B|^2+V)^{-\theta}.                          \tag{2}
$$
Change from the $X_j$ to their sum and the first $d-1$ weights. The Jacobian is the sum raised to $d-1$, so this sum is independent of the weights with Gamma density of shape $\theta$. For any $h_j>0$,
$$
    \mathbb E \left(\sum W_j h_j\right)^{-\theta}
      =\mathbb E\exp\left(\sum X_j(1-h_j)\right)
      =\prod h_j^{-\theta/d}.
$$
Use $h_j=|c-a_j|^2$, or add a positive constant and then let it go to zero. This proves (2). Tonelli, the integral for Gamma and the radial integral around $B$ prove (1). The conditions are exactly integrability at infinity and at the simple zeros.

This is also a probabilistic representation of the normalized spatial law. Bias the weights by $V^{1-\theta}$, that is, multiply their probability density by this quantity and renormalize. Given those weights sample
$$
          C=B+\sqrt{V}\,Z,\qquad
   Z\ \text{of density}\quad(\theta-1)(1+|z|^2)^{-\theta}
                     \quad\text{with respect to }dm .
$$
Then $C$ has density proportional to $|P_n|^{-2\theta/d}$. Given $C=c$, the conditional law of the biased weights is the law of
$$
                 \frac{X_j/|c-a_j|^2}{\sum_k X_k/|c-a_k|^2}          \tag{3}
$$
with fresh, independent variables of the original Gamma laws. Indeed the change to the normalized vector of these independent rescalings multiplies the Dirichlet density by
$\prod h_j^{\theta/d}/(\sum W_j h_j)^\theta$. This follows by integrating out the sum just as above.

## 2. One moving moment gives uniform area measure

Let $n$ grow and choose $\theta=\theta_n$ so that
$$
                   \theta_n\longrightarrow\infty,\qquad
                   n\theta_n/2^n\longrightarrow0.
$$
Then
$$
  \boxed{\begin{aligned}
       |P_n|^{-2\theta_n/d}&\longrightarrow\mathbf1_M
                         &&\text{in } L^1(dm),\\
    \frac{\mathbb E V^{1-\theta_n}}{\theta_n-1}
               &\longrightarrow a.
  \end{aligned}}                                                       \tag{4}
$$
This uses the actual critical orbit near zero. In [CenterGreen §2](CenterGreen.md) the small-value argument of [AddedZeros §1](AddedZeros.md) gives
$$
        m\{|P_n|<e^{-t}\}\le 4\cdot16^{n+1} e^{-2t}
                                      \qquad (t\ge20n).
$$
In brief, a return of size $e^{-t}$ gives a trapping disk of radius $2e^{-t}$ at zero for $f_c^{n+1}$, where $f_c(z)=z^2+c$. The multiplier of the attracting cycle is bounded by $4^{n+1}e^{-t}$. The area of the subdisk of multiplier modulus at most $r$ in any inverse multiplier chart is at most $r^2$ times the full component area by the area series.

Put $s=\theta_n/d$. On $M$ with $|P_n|\ge e^{-20n}$ we have $2^{-2s}\le |P_n|^{-2s}\le e^{40ns}$, both limits one. On the omitted set, layer integration bounds the integral by
$$
             \frac{4\cdot16^{n+1}}{1-s} e^{-40n(1-s)} .
$$
Off $M$, $d^{-1}\log|P_n(c)|\to G(c)>0$ gives the pointwise limit zero. On any fixed disk use the same cutoff and bound. For $|c|\ge4$ the orbit satisfies $|P_{j+1}|\ge |P_j|^2/2$, hence $|P_n|\ge 2(|c|/2)^d$. This controls the unbounded tail. This proves (4) without assuming boundary nullity.

Consequently the law of $C$ in §1 converges in total variation to uniform area probability on $M$. The biased $B$ converges weakly to the same law, since
$$
        \Pr(|C-B|>\delta)\le(1+\delta^2/4)^{1-\theta_n}.
$$
Replacing the center set by any collection of $d$ points in a bounded disk would retain the finite variance identity, counting multiplicities wherever integrable. The normalization, escaping asymptotics and small values used in this passage constrain the points.

## 3. An exact formula before taking the area limit

Write $\mu_n=d^{-1}\sum_j\delta_{a_j}$. These measures tend weakly to $\mu$. Indeed the potentials $d^{-1}\log|P_n|$ converge to $G$ in local $L^1$ by the same small-value cutoff as in §2, and the measures are their distributional Laplacians divided by $2\pi$. Their supports stay in one compact disk.

At fixed $\theta>0$, the limiting pair $(B,V)$ also has a direct construction. Draw independent $Y_i$ with law $\mu$ and independent $U_i$ with density $\theta(1-u)^{\theta-1}$ on $(0,1)$, the two lists being independent. Use
$$
   p_i=U_i\prod_{j<i}(1-U_j),\qquad
   B=\sum_{i\ge1} p_i Y_i,\qquad
   V=\sum_{i\ge1}p_i|Y_i|^2-|B|^2.
$$
The expected unused mass after $l$ draws is $(\theta/(1+\theta))^l$, so the weights sum to one almost surely. With $\mu_n$ replacing $\mu$ this gives exactly the finite law of §1. To see it, if $W$ has the stated Dirichlet law, add an independent Gamma variable of shape one to the $X$ entry of a uniform random index. The normalized vector is distributed as $U_1\mathbf e_j+(1-U_1)W$, with $\mathbf e_j$ the $j$th coordinate vector. Its conditional density given $j$ relative to the Dirichlet law equals $d W_j$ at an argument $W$. Averaging restores the original law. Iterate and let the unused mass go to zero. The construction then passes to the limit by truncation and weak convergence of the samples. It applies in exactly the same way to any fixed finite list of bounded continuous test functions in place of the coordinates of $Y_i$ and $|Y_i|^2$.

For $h$ continuous and positive on the closed disk of radius two, the identity of §1 now reads
$$
        \mathbb E\left(\sum_i p_i h(Y_i)\right)^{-\theta}
                  =\exp\left(-\theta\int\log h\,d\mu\right).          \tag{5}
$$
Take $h(y)=|c-y|^2+\epsilon$ and let $\epsilon\downarrow0$. By the equilibrium potential formula $\int \log|c-y|\,d\mu(y)=G(c)$, this gives
$$
        \mathbb E (|c-B|^2+V)^{-\theta}=e^{-2\theta G(c)}.             \tag{6}
$$

For $\theta>1$, integrate over $c$ and use the area formula for $\{G\le t\}$ to get
$$
 \boxed{\displaystyle
   D(\theta)=\frac1\theta\,\mathbb E V^{1-\theta}
       =a+\sum_{j\ge1}\frac{j+1}{j+\theta}e_j .}                    \tag{7}
$$
In detail the integral equals
$$
    2\theta\int_0^\infty e^{-2\theta t}\mathcal A(t)\,dt
      =\frac{\theta}{\theta-1}-\sum_{j\ge1}\frac{\theta}{\theta+j}e_j .
$$
Multiplication by $(\theta-1)/\theta$ proves (7). This calculation does not follow by simply assuming the negative moment is continuous under the weak convergence. For fixed $\theta>1$ convergence of the finite moments follows from the proof of (4) with exterior limit $e^{-2\theta G}$.

There is an elementary extension to $0<\theta<1$. Differentiate no integrals at infinity. For each $b$ in the disk of radius two and $0<v\le4$, the mean over $|c|<R$ with respect to $dm$ satisfies
$$
   \int_{|c|<R}(|c-b|^2+v)^{-\theta}\,dm(c)
       = \frac{R^{2-2\theta}-v^{1-\theta}}{1-\theta}
                    + O_\theta(R^{-2\theta}).
$$
Indeed the centered formula is immediate. Moving the center changes only an annulus of bounded width in the shifted disk integral. Subtract the constant value of the integrand at radius $R$, which integrates to zero in the difference of the two disks. The remaining change is bounded by area $O(R)$ times $O_\theta(R^{-1-2\theta})$.
The same replacement of a disk by $\{G<\log R\}$ changes the integral of $e^{-2\theta G}$ by $O_\theta(R^{-2\theta})$. The symmetric difference is confined to an annulus of bounded width by the exterior expansion, and the net area difference is $O(R^{-2})$ by the area series. In this annulus $e^{-2\theta G}=R^{-2\theta}+O_\theta(R^{-1-2\theta})$. On the Green sublevel the integral is
$$
        a+\frac{R^{2-2\theta}-1}{1-\theta}
         +\sum_{j\ge1}\frac{j}{j+\theta}
                           (1-R^{-2(j+\theta)})e_j.
$$
Use (6), take the expectation of the shifted disk formula and compare constant terms. This proves (7) throughout $0<\theta<1$, and $\theta=1$ is immediate. Here $V>0$ almost surely since the equilibrium law has no atoms.

Thus $D(1)=1$, $D(+\infty)=a$, and
$$
             D(0+)=1+\sum_{j\ge1} b_j^2
                  =\int |y-b_0|^2\,d\mu(y).
$$
The last equality follows from harmonic measure and the Laurent coefficients. In particular (7) has a meromorphic continuation in $\theta$ with only simple poles at $-j$ where $b_j\ne0$. The residue there is $(j+1)e_j$. For $\theta>1$ it is strictly decreasing to $a$. The decay is slow, since the [cusp test](BinaryPeriod.md#11-which-weights-can-give-fast-convergence) gives
$$
                  D(\theta)-a\gtrsim (\log\theta)^{-5}
                            \quad(\theta\to+\infty).
$$
