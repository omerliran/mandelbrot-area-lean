# Close pairs, complex velocities and the collision law

Informal proof for review, December 2026. Start with **any** monic complex polynomial $P$ of degree $n\ge2$ and write
$$
 Q(t,X)=\exp\left(-\frac{t}{2n}\partial_X^2\right)P(X),\qquad
 d_{ij}=z_i(t)-z_j(t),\qquad v_i=z_i'(t),
$$
where the $z_i$ are its roots, labeled locally away from collisions. Use $dm=dA/\pi$. Root multiplicities are included everywhere. The discriminant is a polynomial of degree $\binom n2$, as follows by the Hermite leading term.

[Schubr, The limit law of the collision times of zeros of polynomials under the heat flow](https://research.luminaryoddities.org/LO-2026-0737/v/1/read), Theorem 1.2 and §3, uses a triangle estimate to control small distances in the logarithmic energy. Below we use a different triangle identity with a monotone cutoff. It gives a linear estimate at all scales, including over disks far away from initial time. The exponent is sharp. It also gives strong convergence of averaged velocity approximations, which permits passing quadratic expressions in the velocities to weak polynomial limits.

For $m_i(r)=\#\{j\ne i:|d_{ij}|\le r\}$, every disk $B=B(t_0,\rho)$ in complex time and every $r>0$,
$$
 \boxed{\displaystyle
  \int_B\frac1{n^2}\sum_i m_i(r)\,dm\ \le C\rho^{3/2}r,\qquad
  \int_B\frac1{n^3}\sum_i m_i(r)^2\,dm\ \le C\rho r^2 .}         \tag{1}
$$
The constant is absolute. No radius bound on the original zeros is necessary. By translating time to $t_0$ and scaling the zeros by $1/\sqrt\rho$ it is enough to work on $B(0,1)$. All estimates in §§1–3 use that normalization.

## 1. Two integral identities for gaps

At a simple time implicit differentiation gives $v_i=n^{-1}\sum_{j\ne i}1/d_{ij}$. Thus $J=n^{-1}\sum|z_i|^2$ satisfies
$$
 |\nabla J|=\frac{2}{n^2}\left|\sum_{i<j}\frac{\overline{d_{ij}}}{d_{ij}}\right|
       \le1,\qquad
 \Delta J=\frac4n\sum_i|v_i|^2.
$$
The Lipschitz estimate extends across collisions by continuity, and the Laplacian identity holds distributionally by removal across a finite set and the absence of point masses for a continuous subharmonic function. Hence
$$
 \int_B\sum_i |v_i|^2\,dm\le Cn,\qquad
 \int_B\sum_{i<j}|d_{ij}'|^2\,dm\le Cn^2 .                       \tag{2}
$$
For example, use a fixed smooth cutoff equal to one on the unit disk and subtract $J(0)$ before testing the Laplacian.

There is also an exact integral over the full time plane. For every nonnegative Borel $f$,
$$
 \int_{\mathbb C}\sum_{i<j}\frac{|d_{ij}'|^2}{|d_{ij}|^2}f(|d_{ij}|)\,dm
      =\binom n2\int_0^\infty f(s)\,\frac{ds}{s}.                 \tag{3}
$$
Indeed the polynomial $\prod_{i<j}(Y-d_{ij}^2)$ has polynomial coefficients in $t$ by symmetry. As $|t|\to\infty$, after scaling by $\sqrt{t/n}$ the roots approach distinct Hermite roots. Thus the product has degree $\binom n2$ in $t$ with leading coefficient constant and nonzero. For almost every $Y$ there are exactly $\binom n2$ inverse points counted with multiplicity. To see this on ordinary sheets, discard the values at the finitely many collisions and the critical values of the countably many local charts, all of which are nonconstant by continuation to infinity. Identical branches are counted separately. Changing variables on each sheet with $Y=d_{ij}^2$ gives (3), since the remaining integral per sheet is $\int f(\sqrt{|Y|})/(4|Y|^2)\,dm(Y)$.

## 2. A positive triangle formula

For any nonnegative nondecreasing $\varphi$ on the positive reals put $h(d)=\varphi(|d|)/\bar d$. At simple times
$$
 \Re\sum_{i<j}(v_i-v_j)h(d_{ij})
   =\frac2n\sum_{i<j}\frac{\varphi(|d_{ij}|)}{|d_{ij}|^2}
     +\frac1n\sum_{i<j<k}S_\varphi(i,j,k).
                                                                    \tag{4}
$$
For a triangle with ordered side lengths $a\le b\le c$, opposite angles $A,B,C_0$ and circumradius $R$, the last summand is
$$
 \begin{aligned}
 S_\varphi
 &=\sum_{\rm cyc}\cos A\,\frac{\varphi(b)+\varphi(c)}{bc}\\
 &=\frac{\varphi(a)+\varphi(b)}{2R^2}
   +\frac{\cos A}{bc}\big(\varphi(c)-\varphi(a)\big)
   +\frac{\cos B}{ac}\big(\varphi(c)-\varphi(b)\big)\ \ge0.
 \end{aligned}                                                     \tag{5}
$$
Here $R=\infty$ in the collinear case. The first line follows by grouping the terms in the velocity formula at each of the three vertices. The second uses the cosine rule $\sum_{\rm cyc}\cos A/(bc)=1/(2R^2)$, and that the first two angles are at most $\pi/2$.

For $\varphi(s)=s$ we have $S_\varphi\ge 1/(8c)$. Indeed if $a\le3c/4$ use $\cos A\ge1/2$ and the first difference in (5). Otherwise all angles have cosine at least $1/16$, by the cosine rule. Either case suffices.

## 3. Two applications give the linear bound

First use $\varphi(s)=s$. The integral of the left hand side of (4) is $O(n^2)$ by (2) and Cauchy–Schwarz. Each pair of distance at most $r$ contributes at least $2/(nr)$ on the right. Each triangle with two neighbors at distance at most $r$ from a common vertex has longest side at most $2r$, and contributes at least $1/(16nr)$. Each such triangle is counted at most six times by $\sum_i m_i(r)(m_i(r)-1)$. Consequently
$$
 \int_B\sum_i m_i(r)^2\,dm\le C n^3r,\qquad
 \int_B\sum_i m_i(r)\,dm\le C n^2\sqrt r .
$$
On a shell $s/2<|d_{ij}|\le s$ with $s\le1$, Cauchy–Schwarz on the pair and time space and (3) now give
$$
 \int_B \sum_{\rm shell} |d'_{ij}/d_{ij}|\,dm\le Cn^2 s^{1/4}.
$$
Summing dyadically, and using (2) above unit distance, gives $\int_B\sum_{i<j}|d'_{ij}/d_{ij}|\,dm\le Cn^2$.

Now take $\varphi(u)=\min(u/(2r),1)$. The left hand side of (4) has the same integral bound just proved. Pairs of distance at most $r$ and triangles of longest side at most $2r$ contribute at least a constant times $1/(nr^2)$. Repeating the counting proves (1). The shell argument with (1) improves to
$$
 \frac1{n^2}\int_B\sum_{i<j,\ |d_{ij}|\le r}
                |d'_{ij}/d_{ij}|\,dm\le C\sqrt r .                \tag{6}
$$
For sharpness take $P=X^n$. At each $|t|\le1$ the scaled Hermite roots lie on a segment of length at most four. Partitioning it into intervals of length at most $r\le1$ shows that at least $c n^2 r-n$ ordered pairs are close, by Cauchy–Schwarz. This proves sharpness of both exponents as $r\downarrow0$ with $nr\to\infty$.

One consequence is the uniform logarithmic error
$$
  \frac1{n^2}\int_{B(t_0,\rho)}\sum_{i\ne j}
                 \log^+\frac{r}{|d_{ij}|}\,dm\le C\rho^{3/2} r.   \tag{7}
$$
Indeed integrate the first part of (1) in $du/u$ from $0$ to $r$.

## 4. Recovering the full velocity in mean square

Normalize inner products of lists by averaging in the index, taking the real part of the Hermitian product and integrating over the unit time disk. Fix a nondecreasing Lipschitz function $\psi$ on the positive line, zero up to $1$ and one from $2$ onward. Put
$$
 k_r(d)=\frac{\psi(|d|/r)}{d},\qquad
 v_{r,i}=\frac1n\sum_{j\ne i}k_r(d_{ij}),\qquad k_r(0)=0.
$$
Then for $0<r\le1$
$$
 \|v_r\|^2\le C,\qquad |\langle v,v-v_r\rangle|\le C\sqrt r .       \tag{8}
$$
The second assertion is (6) after antisymmetrizing, since the difference kernel is supported on distances at most $2r$. To see the first, initially take the sharp cutoff $\varphi=1_{[r,\infty)}$. We have $\|v_r\|^2\le2\langle v,v_r\rangle$. In fact in the squared norm the pair contributions are unchanged from (4) divided by $n$. A triangle now has numerator $2\sum_{\rm cyc}\cos A\,\varphi(b)\varphi(c)/(bc)$ instead of $S_\varphi$. With all sides retained this equals $S_\varphi$, and with fewer than two it vanishes. With precisely $b,c$ retained it is $2\cos A/(bc)$ whereas $S_\varphi=1/(2R^2)+\cos A/(bc)$. This proves the inequality, giving the bound by (2). The smooth cutoff is an average of sharp ones, so Jensen gives the bound.

For $0<r\le s\le1$, $k_s$ has Lipschitz constant at most $C/s^2$. Thus $|v_{s,i}-v_{s,j}|\le C|d_{ij}|/s^2$. Using (1) after antisymmetrizing again,
$$
   |\langle v_s,v-v_r\rangle|\le C(r/s)^2 .
$$
It follows that for $V_L=L^{-1}\sum_{\ell=1}^L v_{2^{-\ell}}$,
$$
            \boxed{\quad \|v-V_L\|^2\le C/L .\quad}                 \tag{9}
$$
Indeed for each pair of scales $r\le s$ the inner product of the errors is bounded by $C(\sqrt r+(r/s)^2)$, and the double sum is $O(L)$. This works on unit disks centered at arbitrary complex times with no condition on $n$ or the initial configuration.

## 5. No missing velocity term in weak limits

Suppose $n\to\infty$, the initial roots are uniformly bounded, and on almost every time slice $\mu_{n,t}=n^{-1}\sum_i\delta_{z_i(t)}$ converges weakly to $\mu_t$. The roots stay bounded locally in time. For $P=\prod(X-a_i)$ let $Q_S$ be the evolution with the same denominator $n$ of the product over a subset $S$. The recurrence
$$
 Q_{S\cup\{i\}}=(X-a_i)Q_S-(t/n)\sum_{j\in S}Q_{S\setminus\{j\}}
$$
shows inductively $|Q_{S\cup\{i\}}|\ge\sqrt{|t|}|Q_S|$ if every initial distance is at least $2\sqrt{|t|}>0$. Divide by $Q_S$ and use the inequality for the smaller sets.

Write $V_L(\mu_t,x)$ for the convolution with $\mu_t$ of the average of the first $L$ kernels in (9). For fixed $L$ this expression is bounded continuous in the probability measure and $x$. Thus (9) and weak convergence imply a Cauchy estimate for $V_L(\mu_t,x)$ in local $L^2(dm(t)d\mu_t(x))$, with
$$
 \int_B\int |V_L(\mu_t,x)-v(t,x)|^2\,d\mu_t\,dm(t)\le C/L          \tag{10}
$$
for its limit $v$ and every unit time disk $B$. For continuous bounded functions of $(t,x)$ with compact time support one may pass to the limit against the velocity moments $1,v_i,\bar v_i,|v_i|^2,v_i^2$ with averaging by $1/n$, obtaining the respective moments of $v$ against $d\mu_t\,dm(t)$. Indeed, replace $v_i$ by the fixed continuous truncation average, using (2), (9) and Cauchy–Schwarz to bound each integrated error by $O(L^{-1/2})$. Pass to the weak limit and use (10).

Write $J(t)=\int |x|^2d\mu_t(x)$ for the limiting moment and $I(t)=\iint\log|x-y|d\mu_t(x)d\mu_t(y)$ for the logarithmic energy. Then distributionally
$$
 \boxed{\displaystyle
    \tfrac14\Delta J(t)=\int |v(t,x)|^2\,d\mu_t(x),\qquad
       \partial_t I(t)=\int v(t,x)^2\,d\mu_t(x) .}                 \tag{11}
$$
Here $\partial_t$ is the Wirtinger derivative. For $J$ use §1. For $I$, first note that $I_n=n^{-2}\log|\mathrm{Disc}\,Q|$ converges in local $L^1$ to $I$ by (7), truncating log distance below at $\log r$ before passing to the weak limit. The diagonal contribution to the truncated energy is $(\log r)/n$. Sending $r\downarrow0$ is justified for the limit by monotone convergence of the nonnegative truncation errors. At ordinary times
$$
 \partial_t I_n=n^{-2}\sum_{i<j}\frac{v_i-v_j}{z_i-z_j}
                 =n^{-1}\sum_i v_i^2 .
$$
This also holds distributionally because the discriminant is polynomial and its logarithmic derivative is locally integrable with simple poles. Now use the velocity limit. In particular the two right sides in (11) are locally integrable functions, and the measures $n^{-2}\sum_\tau\delta_\tau$ of complex collision times converge locally to $\Delta I/(2\pi)$ as in Schubr's theorem.
