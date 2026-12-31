# The second Taylor coefficient and large stopping times

Informal proof for review, 31 December 2026. The [period-doubling correction](DoublingCorrection.md) left a single order in the original root average. We show where that order can contribute, using the same operator as in [TransferMean](TransferMean.md). The last section gives a related exact formula joining its phase dependence to the multipliers of **all** fixed points of the iterate.

Use $f_c(z)=z^2+c$, $x_j=f_c^j(0)$, $dm=dA/\pi$, $a=m(M)$ and $D=\{|c|<3\}$. Use the time $T(c)$ from [MinimumTime](MinimumTime.md), equal to the attracting period inside the attracting locus, the first $j$ with $|x_j|>3$ outside $M$, and infinity on the remaining null set. Set
$$
                  d(L)=m\{c\in D:T(c)>L\}.
$$
For $\lambda$ in the unit disk let $g_b(\lambda)$ be the inverse multiplier at the component with center $b$. Define
$$
            B_{n,2}=-\sum_{b:\ {\rm period}\ n}
                              \bar b\,[\lambda^2]g_b(\lambda).
$$
For $Y\to\infty$ and the two weights below we obtain, for some absolute $\epsilon>0$,
$$
 \boxed{\displaystyle
   \left|\sum_{n\le Y}(n/Y)^2 w(n/Y) B_{n,2}\right|
              \le C (\log Y)^\alpha d(Y^\epsilon)+o(1),}            \tag{1}
$$
where $\alpha=1$ for $w(u)=6(1-u^2)^2$ and $\alpha=2$ for $w(u)=2$. In particular
$$
             (\log L)^\alpha d(L)\longrightarrow0                   \tag{2}
$$
is sufficient for convergence of the corresponding **uncorrected** root average to $a$, by [DoublingCorrection (3)](DoublingCorrection.md). Finiteness of the corresponding moment of $\log(2T)$ would suffice, but (2) is weaker. We have no proof of (2). The corrected averages already converge without this condition.

## 1. The analytic function

Put $D_j=(f_c^j)'(c)$ with the derivative in the dynamical plane and let
$$
     S(t,c)=\sum_{j\ge0}t^j/D_j,\qquad
     U(t,c)=
     \begin{cases}
          (1-t^p)(1-t^p/\lambda)S(t,c)& c=g_b(\lambda),\quad
                                              {\rm period}(b)=p,\\
          S(t,c)& c\notin M .
     \end{cases}
$$
Exclude the centers and the exceptional null set. The series for $S$ is initially a germ. By [OrbitPhase §§2–3](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle), $U$ continues holomorphically without zeros through the closed unit disk for each such $c$. Write
$$
                    h_n(c)=[t^n]\log U(t,c)
$$
with the logarithm zero at zero. We need two different bounds.

First for $|t|=\exp(-1/Y)$ and a measurable $E\subset D$ of measure $m(E)=\sigma$, $Y\ge2$,
$$
 \int_E\left|\log|U(t,c)|\right|\,dm(c)
              \le C\sigma\big(\log Y+\log(C/\sigma)\big).          \tag{3}
$$
The interpretation for $\sigma=0$ is zero. Indeed the domination in [OrbitPhase §3](OrbitPhase.md#3-a-uniform-logarithmic-limit) bounds the absolute integrand by $C\log Y$ plus a variable with a uniformly bounded positive exponential moment. For the additional term $\log^-|\lambda-t^p|$ use $|g_b'|\le C|g_b'(0)|$ and the summability of squared conformal radii, as there. The $|c|>2$ range satisfies the same bound by immediate growth of the critical orbit. Apply Jensen on $E$.

Second there are absolute $C,\delta>0$ and a measurable $B(c)\ge2$ with
$$
 \boxed{\begin{aligned}
       B(c)&\le (2T(c))^C e^{Z(c)},\qquad \int_D e^{\delta Z}\,dm<\infty,\\
       |h_n(c)|&\le C\log B(c)\exp(-n/B(c)^C).
 \end{aligned}}                                                     \tag{4}
$$
The pointwise exponential estimate in OrbitPhase alone gives no size control for the exceptional values of its constants.

## 2. Controlling the continuation

Write $d_c=\inf_{j\ge1}\min(1,|x_j|)$. Take
$$
            B(c)=\frac{10 T(c)}{d_c}
             \begin{cases}
               1/(r(1-r)) & c=g_b(\lambda),\quad r=|\lambda|,\\
               1          & c\notin M .
             \end{cases}
$$
The first line of (4) follows from [MinimumTime (1)](MinimumTime.md), the same derivative bound on the charts and Hölder. Outside the radius-two disk the minimum is 1, and $T$ is bounded away from that circle. Our task is to prove a polynomial upper bound for $U$ in a neighborhood of polynomial width and a reciprocal polynomial bound on the unit circle. In this section implicit exponents are absolute.

On escape, $|1/D_j|\le(j+1)^3$ by the [cubic bound](Cubic.md). After the time $T$ each new factor in $D_j$ has modulus above six. Thus $S$ is bounded by $B^C$ on $|t|\le1+1/T$. We claim that its reciprocal on the circle satisfies
$
                         |K(t,c)|\le C T^3 d_c^{-2}.
$
One must allow returns of the disk of radius $d_c$ even though its center never returns to the open disk.

Indeed in $|z|<d_c/2$ take $u(z)=\log^+(2|f_c^T(z)|/5)$. This nonnegative subharmonic function is at least $\log(6/5)$ at zero and at most $C 2^T$ everywhere on the disk by iteration. Its positivity set $E$ has measure $\sigma\ge c_1 d_c^2/T^2$. For the elementary growth argument as in [EscapeClock](EscapeClock.md), the mean on any disk of radius $2\sqrt{\sigma}$ inside the given disk is at most a quarter of the supremum there. Thus starting at zero we can at least double the value at each step of length at most $2\sqrt{\sigma}$ until within this distance of the boundary. The number of steps is at most $C T$, proving the estimate.

Every inverse branch of $f_c^j$ over $|z|<d_c$ exists by the critical-value list. By Koebe distortion its image of $E$ has measure at least a constant times $\sigma$ times the squared modulus of its derivative at zero. These images are contained in $|z|<4$ and have multiplicity at most $T$ over all branches and times. In fact images at one time are disjoint, and a point of $E$ has escaped radius $5/2$ by time $T$ and stays outside that radius by $|c|\le3$. Therefore visits to $E$ cannot be separated by $T$ or more steps. Summation gives the claim even with absolute values inside the inverse series of [TransferMean §4](TransferMean.md#4-what-changes-with-a-complex-phase), giving the lower bound on $S$.

Inside an attracting component use the inverse linearization of [SignedCount §1](SignedCount.md#1-the-coefficients-at-the-moving-poles). In its notation we have
$$
    S(t,c)=\sum_{l\ge0}
        \frac{\lambda^l\sum_{j=0}^{p-1}t^j B_{j,l}(\lambda)}
             {1-t^p\lambda^{l-1}},\qquad
         |B_{j,l}|\le C p^3(1-r)^{-3}(1+l)^2.
$$
On $|t|\le1+(1-r)/(4p)$ one has $|t|^p r\le 1-c_0(1-r)$ for an absolute $c_0>0$. Multiplication by the two factors of $U$ removes the first two denominators. In all remaining terms the denominator is bounded below by $c_0(1-r)$. Summing the polynomially weighted geometric series gives the desired upper bound there.

For the lower bound write $\beta=L(c)/L'(c)$ as in [TransferMean §4](TransferMean.md#4-what-changes-with-a-complex-phase). For $|t|=1$ put $\eta=t^p$. Equations (3), (7), (8) there and angular averaging of the unit constant coefficient in (7) give
$$
        m(K_c)\ \ge\,
         |\beta|\log(1/r)\frac{|1-\eta/\lambda|}{|U(t,c)|}.          \tag{5}
$$
Use $K(t,c)/(1-\eta)=(1-\eta/\lambda)/U(t,c)$ and continuity at $\eta=1$.

The same inverse linearization $\psi_1$ from SignedCount has $\psi_1(\lambda)=c$ and $\beta=\lambda\psi_1'(\lambda)$. By univalent growth and distortion,
$$
    |\beta|\ge\frac{(1-r)^3}{(1+r)^3}
                    |c-\psi_1(0)|\ge\frac{(1-r)^3}{8}d_c^2.
$$
For the last step the periodic predecessor $u$ of $\psi_1(0)$ is the limit of a subsequence of the critical orbit, so $|c-\psi_1(0)|=|u|^2\ge d_c^2$. Now $m(K_c)\le4$, $\log(1/r)\ge 1-r$ and $|1-\eta/\lambda|\ge(1-r)/r$. This proves $|U|\ge B^{-C}$ on the circle.

In both cases, Cauchy's estimate gives derivative at most $B^C$ on a slightly smaller neighborhood. Enlarging $C$, we have $B^{-C}\le |U|\le B^C$ on $|t|\le1+B^{-C}$ by the minimum principle inside and the derivative estimate outside. Extract the positive Fourier coefficients of $\Re\log U$ on that circle to obtain (4).

## 3. The coefficient at each period

The connection of $h_n$ with the second Taylor coefficient is
$$
        \frac1X\sum_{n\le X} n
          \left|\int_D h_n(c)\,dm(c)+2B_{n,2}\right|
                                             \longrightarrow 0 .    \tag{6}
$$
In fact let $a_p$ denote the total normalized area of exact period $p$, write $B_{p,j}$ for the corresponding center pairing with coefficient $j$, and use
$$
         A_n^*=\sum_{p\mid n}p a_p,\qquad
         H_n=-\Re\sum_{b:\ {\rm period}\ n}
                              \overline{g_b(1)}g_b'(1).
$$
By [OrbitPhase (11)](OrbitPhase.md#4-a-bounded-error-from-all-the-charts-together),
$$
        \int_D h_n\,dm=\sum_{pk=n}B_{p,k}-A_n^*/n-e_n,
                         \qquad \sum_n|e_n|<\infty.
$$
We use $\sim$ here to mean equality up to a sequence $r_n$ with $\sum_{n\le X}n|r_n|=o(X)$. All absolutely summable errors qualify. [DoublingCorrection (6)](DoublingCorrection.md#3-consequence-for-individual-periods-in-the-average) gives
$$
        H_n\sim A_n^*/n-\mathbf1_{2\mid n}B_{n/2,2}.
$$
The [order-three estimate there](DoublingCorrection.md#2-a-bound-with-a-single-exception) gives $k|B_{p,k}|\le C\rho^{-k} E_p$ for $k\ge3$, with $\rho>1$ and $\sum_{p\le X}p E_p=o(X)$. Thus
$$
     \sum_{pk=n}B_{p,k}\sim B_{n,1}+\mathbf1_{2\mid n}B_{n/2,2},
           \qquad H_n\sim B_{n,1}+2B_{n,2}.
$$
For the first relation sum $p E_p$ over $p\le X/k$ with the geometric weights. For the second replace $g_b(1)$ by its center in the conjugated factor, costing $O(a_n)$, and bound the higher terms by the same estimate. All the sums of center pairings are real by conjugation. These relations prove (6).

## 4. Estimating the smoothed and sharp sums

It now suffices to bound
$$
            \int_D \sum_{1\le n\le Y}(n/Y)^2 w(n/Y) h_n(c)\,dm(c).
$$
Write $C_1$ for the exponent of $B$ in the second line of (4) and take $0<\gamma<1/(4C_1)$. Where $B(c)\le Y^\gamma$, the integral is $O(Y^{-5/4}\log Y)$ by bounding $\sum n^2 e^{-n/Y^{1/4}}=O(Y^{3/4})$. The remaining set $E$ has measure
$$
              \sigma\le d(Y^\epsilon)+O(Y^{-\epsilon})
$$
for sufficiently small fixed $\epsilon>0$ by the first line of (4).

For this set extract the coefficients by integrating twice the real part of the logarithm on $|t|=e^{-1/Y}$ against
$$
          \sum_{1\le n\le Y} F(n/Y)e^{-in\theta},\qquad
          F(u)=e^u u^2 w(u)\quad (0\le u\le1)
$$
and normalized angular measure. The kernel has $L^1$ norm $O(1)$ in the smooth case and $O(\log Y)$ in the sharp case. Indeed in the sharp case take the minimum of $O(Y)$ and $O(1/|\theta|)$ by one difference, for $|\theta|\le\pi$. In the smooth case $F$ extends by zero as a continuously differentiable function with Lipschitz derivative, so two differences give $O(1/(Y\theta^2))$ for the second bound. Thus by (3) the cost is
$$
               O\big((\log Y)^{\alpha-1}\sigma
                                (\log Y+\log(C/\sigma))\big).
$$
This is $O((\log Y)^\alpha \sigma)+o(1)$ by splitting at $\sigma=1/Y$, which proves (1).

There is also a useful implication without (2). If the root average has an error bounded away from zero on a subsequence, then on corresponding scales either the exterior or the attracting locus must carry at least $c(\log Y)^{-\alpha}$ area with $T>Y^\epsilon$. By [MinimumTime (1)](MinimumTime.md) one can replace $T>Y^\epsilon$ in this conclusion by $d_c<Y^{-\epsilon'}$ for some $\epsilon'>0$, up to an error polynomially small in $Y$.

## 5. Reflection of all the multipliers of an iterate

For a parameter as in §1, let $\mu_x=(f_c^n)'(x)$ at each finite fixed point of $f_c^n$, and put
$$
       u_x=\begin{cases}1/\mu_x&|\mu_x|>1,\\
                         \bar\mu_x&|\mu_x|<1.\end{cases}
           \qquad
       R_n(c)=\frac1n\sum_{f_c^n(x)=x}\frac{u_x^2}{1-u_x}.
$$
There are no neutral cycles in the cases under consideration. Then
$$
 \begin{aligned}
  R_n(c)&=-h_n(c)+\mathbf1_{p\mid n}\frac1k
       \left(\frac{\lambda^k}{1-\lambda^k}
                          +\frac{\bar\lambda^{2k}}{1-\bar\lambda^k}\right),
                            \qquad k=n/p ,\\
  \frac1X\sum_{n\le X} n\left|\int_D R_n\,dm-2B_{n,2}\right|
                                                   &\longrightarrow 0 .
 \end{aligned}                                                       \tag{7}
$$
Omit the indicated term entirely on escape. Indeed $n h_n$ is the sum of $1/\mu_x$ over the repelling points minus $p\mathbf1_{p\mid n}$ by [OrbitPhase (10)](OrbitPhase.md#4-a-bounded-error-from-all-the-charts-together). Use $1/(\mu(\mu-1))=1/(\mu-1)-1/\mu$ and the vanishing total fixed point index $\sum_x 1/(\mu_x-1)=0$. This proves the first formula. After integration, the extra terms have absolutely summable coefficients in $n$. On a component of period $p$, integrate in $\lambda$ against $|g_b'(\lambda)|^2$. Each positive power $\lambda^j$ or its conjugate has integral of modulus at most $C|g_b'(0)|^2 \rho^{-j}$ for a fixed $\rho>1$ by the [common extension](MultiplierSheets.md) and angular integration. To expand the fractions one can insert a radial factor approaching one in the argument $\lambda$ and then use local domination by constant multiples of the reciprocal distances to the $k$th roots, integrable for each $k$. Sum the exponential bounds and use (6).

In particular (7) identifies the part surviving from the powers $2,3,\ldots$ after reflection. There is a direct way these powers enter the transfer calculation. In the attracting case use $Q_t(w)$ from [TransferMean (11)](TransferMean.md#the-projection-to-an-annulus). For every $r<R<1$ and $|t|=1$,
$$
 \boxed{\displaystyle
 \int_0^{2\pi}\log |Q_t(R e^{i\theta})|\,\frac{d\theta}{2\pi}
       =\log\left|\frac{\beta}{2\lambda}
                       \prod_{l\ge1}(1-\lambda^l)^2\right|
                             +\Re\sum_{n\ge1}R_n(c)t^n .}            \tag{8}
$$
Thus these are the angular harmonics in the phase variable after taking a geometric mean in the dynamical coordinate. The series is absolutely convergent by (4) and the first line of (7).

To verify this define
$$
       \Theta(w)=(1-w)\prod_{l\ge1}(1-\lambda^l w)(1-\lambda^l/w).
$$
This product converges normally on $\mathbb C^*$ and satisfies $\Theta(\lambda w)=-\Theta(w)/w$. At $\eta=t^p\ne1$ one has on the annulus
$$
 \mathcal F_{\lambda,\eta}(w)=
       \frac{\Theta(w/\eta)}{\Theta(w)}
        \prod_{l\ge1}
             \frac{(1-\lambda^l)^2}
                      {(1-\lambda^l/\eta)(1-\lambda^l\eta)} .
$$
Indeed the right side has factor $\eta$ under $w\mapsto\lambda w$ and its residue at 1 is $(1-\eta)/\eta$. The Laurent jump computation in [TransferMean (12)](TransferMean.md#the-pole-and-the-laurent-coefficients) gives exactly the series there. For $\eta=1$ use the constant 1.

The log modulus of the theta quotient has angular mean zero by rotation. The remaining mean is obtained by adding the log modulus of the product to $\log|A_t|$. Use
$$
                 |A_t|=\frac{|\beta|}{2r}
                                  \frac{|1-\bar\lambda\eta|}{|U(t,c)|}.
$$
The positive-degree terms from the denominator products and $1-\bar\lambda\eta$ have coefficients
$$
       \frac1k\left(
           \frac{\lambda^k}{1-\lambda^k}+
           \frac{\bar\lambda^k}{1-\bar\lambda^k}-\bar\lambda^k\right)
$$
inside a real part at degree $pk$. This proves (8) by (7). In particular taking a geometric mean over the phase as well removes every nonconstant term at a fixed parameter. That mean still involves $\beta$ and $\lambda$. Neither (8) nor the concentration in (1) supplies the independent evaluation of $a$.

The [rational check](check_phase_times.py) compares (7) for individual parameters against the full fixed-point polynomials through iterate six. It uses Lagrange interpolation for the sum over all fixed points and a separate calculation from the orbit series. The two centers use the specialization in [OrbitPhase (8)](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle) and removal of the superattracting orbit before division. All the finite test multipliers are real. These checks do not test convergence or the area.
