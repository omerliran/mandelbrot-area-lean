# Closed root sums when the starting point varies near the negative tip

Informal argument, December 27. We use normalized area $dm=dA/\pi$, $f_c(z)=z^2+c$, $P_m(c)=f_c^m(c)$, $D=2^m$ and the two targets $D,D^2$ from [the root comparison](CollisionDeterminant.md). Here are limits for **matched dynamical roots** at precisely these two targets. We also calculate the entire limiting frequency distribution and its Mellin transform. The distinction between a varying starting point and a varying parameter is essential.

Take $c,d\in M$ and $\epsilon\downarrow0$ with
$$
        (c+2)/\epsilon^2\to u,\qquad
        (d+2)/\epsilon^2\to v.
$$
The finite limits $u,v$ are automatically real nonnegative. Allow the parameters to vary along any sequences with these properties. Use $D\to\infty$ simultaneously with $D\epsilon/\log D\to\infty$. For $t=D,D^2$ let
$$
     J_t(c,d)=\sum_{j=0}^{D-1}|x_{c,j}(t)-x_{d,j}(t)|^2,\qquad
                 f_c^m(x_{c,j}(t))=t .
$$
Label the roots by continuation down the positive target ray from infinity, where $x_{c,j}(t)\sim t^{1/D} e^{2\pi i j/D}$. Then
$$
 \boxed{\displaystyle
       \frac{J_D(c,d)-J_{D^2}(c,d)}
                       {2\epsilon^2\log D}\ \longrightarrow\ |u-v|,
 \qquad
       \frac{J_D(c,-2)}{D\epsilon^3}\ \longrightarrow\
                \frac{28}{27\pi}\sqrt{\frac23}\,u^{3/2}.}             \tag{1}
$$

In the original question the roots satisfy $P_m(c)=t$, imposing equality of the starting point with the parameter. The sum over starting points in (1) does not impose this. We explain at the end how the same angular scales do locate the masses in the original problem and which factor is still missing.

## 1. An exact matrix at the base parameter

Write $\psi_c$ for the inverse dynamical Böttcher map from the exterior disk onto the complement of the filled Julia set $K_c$, with leading coefficient one. Thus
$$
       \psi_c(w^2)=\psi_c(w)^2+c,\qquad
       X(w)=\psi_{-2}(w)=w+w^{-1}.
$$
For arbitrary complex $c$ the Laurent expansions at infinity still make sense coefficient by coefficient, with polynomial dependence on $c$. Define the dynamical Grunsky coefficients by
$$
     \log\frac{\psi_c(w)-\psi_c(z)}{w-z}
          =-\sum_{m,n\ge1}\frac{A_{mn}(c)}{\sqrt{mn}}w^{-m}z^{-n}.
$$
In particular $A(-2)=I$. Put $|j|_2=2^{-\operatorname{ord}_2(j)}$ for a nonzero integer and $|0|_2=0$. Then
$$
       \boxed{\displaystyle
       -A'_{mn}(-2)=\sqrt{mn}\big(|m+n|_2-|m-n|_2\big).}            \tag{2}
$$
For the odd principal block on $1,3,\ldots,2N-1$ let $H_N(c)$ be its determinant. In particular there is an exact finite root sum
$$
                  \sum_{H_N(b)=0}\frac1{b+2}=\frac{N^2}2
$$
by its logarithmic derivative at $-2$. The roots are counted with multiplicity.

Here and below, index angles in $(0,\pi)$ by
$$
  \theta=\pi q/2^r,\quad r\ge1,\quad 0<q<2^r,\quad q\ {\rm odd},
    \qquad
  \gamma_r=\sqrt{2/3}\,2^{-r},\qquad
  \nu_\theta=2\gamma_r^2\sin^2\theta .
$$
The function $h(w)=\partial_c\psi_c(w)|_{c=-2}$ has the two expansions
$$
   h(w)=-\sum_{r\ge1}\frac{w-w^{-1}}{2^r(w^{2^r}-w^{-2^r})}
           =-\sum_\theta \frac{\nu_\theta}{X(w)-2\cos\theta}.        \tag{3}
$$
The first follows by solving $h(w^2)=2X(w)h(w)+1$. For the second, the ratio $(w^{2^r}-w^{-2^r})/(w-w^{-1})$ is a monic polynomial in $X$, with simple zeros $2\cos(\pi k/2^r)$ for $1\le k<2^r$. At such a zero the residue of its negative reciprocal divided by $2^r$ is $2(-1)^k4^{-r}\sin^2(\pi k/2^r)$, by differentiation in the angle. For an odd numerator the first sign is negative, and every repeated occurrence has positive sign. The resulting geometric sum gives (3). The residues are absolutely summable, and $\sum\nu_\theta=1/2$ by the first coefficient.

Differentiate the Grunsky expansion at $-2$ and use
$$
         \frac1{X(w)-2\cos\theta}
            =\sum_{m\ge1}\frac{\sin(m\theta)}{\sin\theta} w^{-m}.
$$
Thus $-A'_{mn}/\sqrt{mn}$ there is the sum of $\frac43 4^{-r}\sin(m\theta)\sin(n\theta)$ over all the angles. The contribution after writing the sine product as a cosine difference is $B(m-n)-B(m+n)$, where
$$
   B(l)=\frac13\sum_{r\ge1,\ 2^r\mid l} 2^{-r}(-1)^{l/2^r}
        =\frac13-|l|_2\quad(l\ {\rm even}),\qquad B(l)=0\quad(l\ {\rm odd}).
$$
This gives (2) for both parities. The [finite polynomial check](check_tip_matrix.py) uses the square recurrence independently.

## 2. Energy on shrinking neighborhoods

Write $Q_c=\psi_c-X=\sum_{k\ge1} q_k(c)w^{-k}$ and
$$
    \|Q\|_{\mathcal D}^2=\int_{|w|>1}|Q'(w)|^2\,dm(w)=\sum_{k\ge1}k|q_k|^2 .
$$
Since the coefficient of $w^{-1}$ in $\psi_c$ is $-c/2$, the area theorem gives
$$
     \boxed{\qquad \|Q_c\|_{\mathcal D}^2=\Re(c+2)-m(K_c) .\qquad}    \tag{4}
$$
This follows also by computing the signed area along $|w|=s$ and letting $s\downarrow1$. In particular the energy is at most $|c+2|$. In estimates on the exterior disk we use
$$
   |Q_c(w)|\le \|Q_c\|_{\mathcal D}\sqrt{-\log(1-|w|^{-2})},
   \qquad
   |Q_c'(w)|\le\frac{\|Q_c\|_{\mathcal D}}{|w|^2-1}
$$
by Cauchy–Schwarz.

For $\Re z>0$ and $u\ge0$ set
$$
           H_b(z)=\sqrt{z^2+b^2}-z,\qquad b=\gamma_r\sqrt u ,
$$
choosing the root positive on the positive real axis. We claim, locally uniformly in the right half-plane, for each of the two signs,
$$
    \epsilon^{-1} Q_c(\exp(\pm i\theta+\epsilon z))
                   \longrightarrow \pm 2i\sin\theta\, H_b(z).        \tag{5}
$$
We also prove $u\ge0$ without an advance tangency assumption.

First $Q_c(e^{\epsilon z})/\epsilon^2\to-u/3$ locally uniformly. To see this, use
$$
    Q_c(w)=\frac{Q_c(w^2)-(c+2)}{2X(w)+Q_c(w)} .
$$
Double the argument $\epsilon z$ until it first has a fixed small modulus or larger. On that last annulus in a closed sector inside the right half-plane, $Q_c=O(\epsilon^2)$ by analytic dependence on $c$ near $-2$. For this dependence one may first use the convergent Böttcher product at infinity and the inverse function theorem, then lift back through finitely many square roots. All the base values $X(w)$ in these lifts are nonzero on the relevant compact sets. On the preceding steps the denominators have modulus at least three by the displayed bounds and the choice of small modulus. On each fixed initial segment they tend to four. Dividing by $\epsilon^2$ and summing proves the assertion. By oddness,
$$
        \psi_c(-e^{\epsilon z})=-2+\epsilon^2(u/3-z^2)+o(\epsilon^2).
$$

Take $w=\exp(\pm i\theta+\epsilon z)$. Since $w^{2^r}=-\exp(2^r\epsilon z)$, the square of $f_c^{r-1}(\psi_c(w))$ divided by $\epsilon^2$ tends to $-4^r z^2-2u/3$. The unsquared quotient by $\epsilon$ is a locally bounded holomorphic family. If $u\notin[0,\infty)$ its limiting square would have a simple zero in the right half-plane, which is impossible for the square of any subsequential limit. This proves the tangency assertion.

By (4) and the value bound, $\psi_c(w)\to 2\cos\theta$. The derivative $(f_{-2}^{r-1})'$ at this point is $2^{r-1}\sin(2^{r-1}\theta)/\sin\theta$, by cosine doubling. Local inversion now gives the limits
$$
        \epsilon^{-1}(\psi_c(w)-2\cos\theta)
                       \ \longrightarrow\ \pm 2i\sin\theta\sqrt{z^2+b^2}
$$
up to the choice of sign of the square root on a subsequence. The displayed sign is forced. The derivative with respect to $z$ of the scaled $Q_c$ is bounded in the limit by $C/(2\Re z)$ from (4). The other sign would give a derivative tending to a nonzero constant as $z\to+\infty$. This proves (5).

## 3. Every part of the leading energy is accounted for

The map $H_b$ for $b>0$ sends the right half-plane conformally onto the right half of $|y|<b$, by its inverse $z=(b^2-y^2)/(2y)$. Consequently
$$
      \int_{\Re z>0}H_a'(z)\overline{H_b'(z)}\,dm(z)
                               =\frac12\min(a^2,b^2)                \tag{6}
$$
for $a,b\ge0$ (here these letters denote radii). For $0<a\le b$ substitute $y=H_b(z)$. The integrand with the area change is $(H_a\circ H_b^{-1})'(y)$. The composition extends to an odd holomorphic function on $|y|<b$ with derivative $a^2/b^2$ at zero. Indeed the radicand after substitution has a pole of order two at zero and zeros only on $|y|=b$, and the singularity in the difference cancels at zero. The derivative is even and integrable by Cauchy–Schwarz, so its half-disk integral is half the full integral, which is given by the mean property. This proves (6).

On any finite list of signs and angles, the images of a fixed compact subset of the half-plane under the changes of variable in (5) are disjoint for small $\epsilon$. Dirichlet integrals are invariant under the change. The limiting contribution of a whole half-plane to $\epsilon^{-2}\|Q_c\|_{\mathcal D}^2$ is
$$
                     4\sin^2\theta\,\gamma_r^2 u/2=\nu_\theta u.
$$
Both signs together, over all angles, give exactly $u$, the upper bound in (4) after scaling. Thus exhaustion by finite lists and compact sets leaves arbitrarily small energy. In particular $m(K_c)=o(|c+2|)$ as $c\to-2$ through $M$, by choosing $\epsilon=\sqrt{|c+2|}$ and extracting subsequences. Also, by Cauchy–Schwarz on the remainder and (6),
$$
    \epsilon^{-2}\langle Q_c,Q_d\rangle_{\mathcal D}\to\min(u,v),
    \qquad
    \epsilon^{-2}\|Q_c-Q_d\|_{\mathcal D}^2\to|u-v|.                  \tag{7}
$$
In the limit disjoint increments along the real parameter axis are orthogonal.

## 4. A gamma formula for the frequencies

For $u=1$ the finite positive measures
$$
       \Lambda_\epsilon
       =\epsilon^{-2}\sum_{k\ge1}k|q_k(c)|^2\delta_{\epsilon k}
$$
tend weakly to a probability $\Lambda$. For $-2<\Re s<1$ we have
$$
 \boxed{\begin{aligned}
   \int x^s d\Lambda(x)
     &=\frac{2^s\Gamma(1-s)\Gamma(1+s/2)}
             {\Gamma(1-s/2)^2\Gamma(2-s/2)}
        \left(\frac32\right)^{s/2}
        \frac23\left(2^s+\frac{2^{2s-2}}{1-2^{s-1}}\right).
 \end{aligned}}                                                        \tag{8}
$$
Moreover the moments of $\Lambda_\epsilon$ converge to (8) for $-2<\Re s\le0$. At a general $u>0$ the limiting measure is $u$ times the pushforward by $x\mapsto x/\sqrt u$. For $u=0$ it is zero. This scaling also applies to the convergent moments.

For the proof, the Laplace transform at $2h\ge0$ is precisely the scaled energy on $|w|>e^{\epsilon h}$. The same exhaustion as in §3 gives the sum of the limiting energies on $\Re z>h$. We compute these by one-dimensional Plancherel. Write $J_1$ for the Bessel function
$$
        J_1(y)=\sum_{k\ge0}\frac{(-1)^k(y/2)^{2k+1}}{k!(k+1)!}.
$$
Then
$$
        -H_b'(z)=\int_0^\infty e^{-zx} b J_1(bx)\,dx .
$$
For $\Re z>b$ this follows by integration of the series and the binomial formula. For continuation, the Fourier transform of the indicator of the unit disk at frequency of length $x$ is $2\pi J_1(x)/x$, by integrating its power series in polar coordinates with kernel $e^{-i\langle\xi,y\rangle}$. This already gives a polynomial bound on the positive line. In fact $J_1(x)=O(x^{-1/2})$ at infinity. For example the divergence theorem gives $J_1(x)$ up to a constant as the integral of $\cos\theta\,e^{-ix\cos\theta}$ on the circle. Remove intervals of radius $x^{-1/2}$ at the two stationary points and integrate by parts once on the rest, using total variation $O(\sqrt x)$ of the cotangent there.

It follows that
$$
      \int_{\Re z>h}|H_b'(z)|^2\,dm(z)
                = b^2\int_0^\infty e^{-2hx}J_1(bx)^2\,\frac{dx}{x}.
$$
For $h=0$ take monotone limits. Hence (6) shows that $2J_1(x)^2dx/x$ is a probability. The limiting measure for $u=1$ is the law of $X/\gamma_r$, where $X$ has this density and the independent index $r$ has probabilities
$$
        p_1=2/3,\qquad p_r=(2/3)2^{-r}\quad(r\ge2).
$$
Indeed $p_r$ sums $2\nu_\theta$ at level $r$ by the elementary sine-square sum. This also proves the claimed scaling in $u$. For weak convergence one may push forward by $x\mapsto e^{-2x}$ and use polynomial approximation on $[0,1]$. The limit has no mass at the added endpoint.

Here is a calculation of the first factor of (8). With $\mathbb D$ the unit disk, the law of $X$ is the radial part of $|\widehat{\mathbf1_{\mathbb D}}(\xi)|^2\,dA(\xi)/(4\pi^3)$. For $0<\alpha<2$ write
$$
   |\xi|^{-\alpha}=\frac1{\Gamma(\alpha/2)}\int_0^\infty
                     t^{\alpha/2-1}e^{-t|\xi|^2}\,dt .
$$
By the Fourier integral of the Gaussian the expectation of $X^{-\alpha}$ becomes
$$
       \frac{\Gamma(1-\alpha/2)}{\pi^2 2^\alpha\Gamma(\alpha/2)}
              \int_{\mathbb D^2}|z-y|^{\alpha-2}\,dA(z)dA(y).
$$
One can first integrate the Gaussian at fixed $t$, with all integrations absolutely convergent, then use positivity. The ordinary overlap area of two unit disks a distance $l$ apart has derivative $-\sqrt{4-l^2}$ for $0<l<2$, by circular segments, and vanishes at two. Integration by parts therefore gives the last double integral as
$$
           \frac{2\pi}{\alpha}2^{\alpha+1}
                    \mathrm B((1+\alpha)/2,3/2).
$$
Duplication gives the first factor of (8) at $s=-\alpha$. The estimates at zero and infinity extend it to the full strip by analyticity. Summing $\sum p_r\gamma_r^{-s}$ gives the remaining factors.

We justify the negative moments at finite scale. If $A\epsilon\le h\le1$ for a sufficiently large constant $A$, then
$$
    \int_0^{2\pi}|Q_c(e^{h+i\theta})|^2\,\frac{d\theta}{2\pi}
                                    \le C\epsilon^4/h .              \tag{9}
$$
Indeed the recurrence gives the exact expansion
$$
  Q_c(w)=-\sum_{r\ge1}
        \frac{w-w^{-1}}{2^r(w^{2^r}-w^{-2^r})}
                       \left(c+2+Q_c(w^{2^{r-1}})^2\right).
$$
This follows by iteration, since $Q_c$ decays at infinity. The sum of the absolute prefactors on $|w|=e^h$ is at most $C/h$ for $h\le1$, and at most $C e^{-h}$ for $h\ge1$. Thus $\sup_{|w|\ge e^h}|Q_c|\le C'\epsilon^2/h$ for $h\ge A\epsilon$. In detail, the outer supremum $B(h)$ satisfies $B(h)\le (C/h)(C_0\epsilon^2+B(h)^2)$ with $|c+2|\le C_0\epsilon^2$. Starting at infinity it cannot reach $2CC_0\epsilon^2/h$ by continuity if $A$ is large. The circle $L^2$ norm of each reciprocal denominator without $2^r$ is $(2\sinh(2^{r+1}h))^{-1/2}$ by the geometric series. Summing proves (9).

For $\epsilon\le x\le 1/A$ take $h=\epsilon/x$ in (9). Parseval then gives $\Lambda_\epsilon([0,x])\le C x^2$. Below $\epsilon$ the mass is zero. This proves uniform integrability at zero for the indicated negative powers, and finishes the moment assertion.

## 5. Back to the two finite root sums

Let $\phi_c$ be the inverse of $\psi_c$. Under the labeling in (1),
$$
             x_{c,j}(t)=\psi_c(\phi_c(t)^{1/D}e^{2\pi i j/D}).
$$
Use the branch of the power positive for real positive $\phi_c(t)$. This formula follows by iteration, and continuation along the target ray encounters no critical value since the critical orbit stays in $|z|\le2$. For both lists we may replace the input radius with $r_t=\phi_{-2}(t)^{1/D}$ at the following cost. The convergent expansion at infinity, with analytic dependence near $-2$ and no constant term, gives
$$
        \log\phi_c(t)-\log\phi_{-2}(t)=O(\epsilon^2/t^2).
$$
On the connecting arc and radial segment the logarithmic-coordinate derivative of $\psi_c$ is $O(D/\log D)$ by (4) and the derivative bound. Thus each displacement changes by at most $C\epsilon^2/(D^2\log D)$. The orbits being compared are bounded at this first step, so the error in the **mean square** is also at most that order.

Put $q_k=q_k(c)-q_k(d)$ for the rest of this section. The difference of the discrete mean square on $|w|=r_t$ from its continuous mean is at most
$$
       2\sum_{l\ge1}r_t^{-lD}\sum_{k\ge1}|q_k q_{k+lD}|
                \le C\epsilon^2 D^{-3/2}.
$$
Indeed $\sum k|q_k|^2=O(\epsilon^2)$ and $r_t^D\ge D/2$. Both errors are $o(\epsilon^3)$ and $o(\epsilon^2\log D/D)$ under the simultaneous hypothesis in (1).

For $d=-2$ the continuous mean divided by $\epsilon^3$ is
$$
        \int_0^\infty x^{-1}\exp(-2x\log r_t/\epsilon)\,d\Lambda_\epsilon(x).
$$
By the negative moment control this tends to $u^{3/2}$ times (8) at $s=-1$. The first factor there is $8/(3\pi)$ and the others give $7\sqrt{2/3}/18$, as required.

Finally for the first formula in (1), the continuous comparison after normalization is
$$
      \epsilon^{-2}\sum_{k\ge1} k |q_k|^2
          \frac{D(r_D^{-2k}-r_{D^2}^{-2k})}{2k\log D}.
$$
The last factor is bounded uniformly and tends to one uniformly on $\epsilon k\le C$ for each fixed $C$, since $D\log r_t=\log t+O(t^{-2})$. The measures of the differences are tight by those for the two individual lists. Thus (7) proves the first formula.

## 6. What the atoms determine in the parameter problem

For $\theta=\pi-\pi q/2^r$ with fixed positive odd $q$ and $r\to\infty$, write $x_\theta=2\cos\theta$. With $r=n+j+1$ and $j$ fixed these are precisely the indices of the copies used in [TipThreshold](TipThreshold.md). Write $b_n$ for the associated center and $\Delta_n$ for the linear scale of its parameter copy. Directly from [TipMass (6)](TipMass.md#3-the-centers-that-carry-the-mass),
$$
        b_n+2\sim\frac32(x_\theta+2),\qquad
        \Delta_n\sim\frac92\,\nu_\theta .
$$
Indeed $x_\theta+2\sim\pi^2 q^2/4^r$, and $\nu_\theta\sim4\pi^2 q^2/(3\cdot16^r)$. Therefore for any fixed $R>2$,
$$
        \lim_n\frac{m(M\cap B(b_n,R\Delta_n))}{\nu_\theta^2}
                          =\frac{81}{4}\,\frac{|M|}{\pi}.
$$
The first variation at the Chebyshev parameter thus predicts both the horizontal scale and the squared weights in the parameter sum. In the dynamical calculation the half-disks exhaust the leading energy by (4). On the parameter side one still needs the fraction of each rescaled region occupied by the return model.
