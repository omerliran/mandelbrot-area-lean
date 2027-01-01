# The quadratic step on the polynomial probability measures

Informal research, 1 January 2027. Use [the probability formula](RieszOrbit.md) with $dm=dA/\pi$. For monic $P$ of degree $d\ge2$, $\beta=1/d$, write $\kappa_P$ for the unique probability satisfying
$$
        P_*dm=\beta K_\beta*\kappa_P,\qquad K_\beta(z)=|z|^{2\beta-2}.
$$
We give an exact random update for squaring, explain the issue with the parameter shift, and determine the law on the scale of the Green function. We also give a deterministic recurrence that keeps the dependence on that parameter.

## 1. An independent random factor for squaring

If $V$ has law $\kappa_P$, then
$$
 \boxed{\displaystyle
          \kappa_{P^2}=\operatorname{Law}(T V^2),\quad
          T\ \text{independent of }V,\quad
          \frac{d\Pr_T}{dm}(t)=
             \frac{|t|^{-1-\beta}|1-t|^{-2+\beta}}
              {\gamma((1-\beta)/2)\gamma(\beta/2)}.}                  \tag{1}
$$
Here $\gamma(x)=\Gamma(x)/\Gamma(1-x)$. The distribution of $T$ is a complex beta law. For a constant $b$, $\kappa_{P^2+b}$ is therefore the law of $TV^2+b$.

To prove (1) it suffices to compute the probability for $(c^d+1)^2$. In fact, $P_*dm$ is the mixture over $V$ of the images under $c\mapsto c^d+V$ by the defining formula above. Squaring the values gives a mixture of the images under $c\mapsto(c^d+V)^2$. For $V\ne0$ change variables by $c=V^{1/d}u$. The area factor $|V|^{2/d}$ is exactly the factor from scaling the measure $\tfrac{\beta}2 K_{\beta/2}*\kappa$ by $V^2$ in the probability argument.
For $V=0$ the new probability is concentrated at zero. Uniqueness proves the reduction.

Set $D=2d$, $b=1/D=\beta/2$. For $(c^d+1)^2$ the inverse at infinity is $X(z)=z(1-z^{-d})^{1/d}$. The Laurent coefficients at indices $m>0$ occur only at $m=dk-1$, with
$$
                     b_m=(-1)^k\binom{2b}k.
$$
In (11) of the probability formula all even $k$ are omitted. The odd $k=2j+1$ are in a single row, $r=d-1$. Here $b+m/D=k/2$, and
$$
 \begin{aligned}
 m b_m\frac k2\,\mathrm B(k/2,1-b)
    &=-\frac{\Gamma(k+1-2b)\Gamma(1+k/2)\Gamma(1-b)}
             {\Gamma(1-2b)\Gamma(k+1)\Gamma(1+k/2-b)}\\
    &=-\frac{\sqrt\pi\,\Gamma(1-b)}{\Gamma(1/2-b)}
                  \frac{(1-b)_{\overline j}}{j!}
 \end{aligned}
$$
by duplication, where the factorial in the numerator of the last fraction is rising. Summing the binomial series gives a constant times $w^{-3/2}(1-1/w)^{-1+b}$. Squaring and including the sine factor $\tan(\pi b)/\pi$ gives precisely the density in (1) for $|w|>1$, by reflection.

This identity extends to $\mathbb C\setminus\{0,1\}$. Indeed the density in (3) of [the probability formula](RieszOrbit.md) is real analytic away from critical values. At a regular point all pair differences of the inverse branches are nonzero. In a sufficiently small neighborhood the variance divided by its central value is within $1/2$ of one uniformly in the weights, even after complexifying the conjugate variable independently.
Expand the logarithm there. Local uniform convergence after averaging proves real analyticity. As the only possible singularities in this example are $0,1$ and there are no atoms, this proves (1) everywhere as an identity of measures.

### The factor approaches one rapidly

For each $0<q<1$ there is a constant $C_q$ such that
$$
                \mathbb E |T-1|^q\le C_q\beta .
$$
Indeed the normalizing constant multiplying the density in (1) is $O(\beta)$ as $0<\beta\le1/2$. Near one use $|1-t|^{q-2}$, near zero use $|t|^{-3/2}$ and near infinity use $|t|^{q-3}$. The same argument with local behavior $O(|t-1|)$ gives $\mathbb E|\log|T||=O(\beta)$. More precisely, the complex beta integral gives
$$
        \mathbb E|T|^{2u}=
        \frac{\gamma((1-\beta)/2+u)}
                    {\gamma((1-\beta)/2)\gamma(1/2+u)}
                      \qquad (-\tfrac{1-\beta}2<\Re u<\tfrac12).      \tag{2}
$$
By the ordinary beta integral and Fourier uniqueness on the logarithmic line this also gives
$$
          |T|^2\ \stackrel{\rm law}=\ Y'/X',\quad
      Y'\sim\mathrm{Beta}((1-\beta)/2,\beta/2),\qquad
      X'\sim\mathrm{Beta}(1/2,\beta/2)
$$
with independent real variables. The arguments at the first two gamma factors in (2) retain the shift by $1/2$ even as $\beta$ decreases.

## 2. The scale invariant under squaring

Write $A_P(v)=m\{|P|^2\le v\}$. Take independent $V,Y,X$ with laws $\kappa_P$, $\mathrm{Beta}(1-\beta,\beta)$ and $\mathrm{Beta}(1,\beta)$ respectively. Then
$$
   L_P=\frac{\log |V|^2+\log Y-\log X}{2d},\qquad
     \boxed{\displaystyle
        \Pr(L_P\le x)= e^{-2x} A_P(e^{2dx}).}                         \tag{3}
$$
Use $\log 0=-\infty$. In fact (2) of [the probability formula](RieszOrbit.md) and uniqueness of the real Laplace transform give
$$
                  A_P(v)=\mathbb E(v-Y|V|^2)_+^\beta .
$$
To see this, both sides have ordinary Laplace transform $I_P(t)/t$ by Tonelli. Both functions are continuous since the level curves have area zero. Divide by $v^\beta$ and use $\Pr(X\ge u)=(1-u)^\beta$ for $0\le u\le1$ to obtain (3).

The right side of (3) stays unchanged for $P^2$, with its new degree $2d$. Thus $L_{P^2}$ and $L_P$ have identical laws, exactly. The mean absolute cost of removing the two independent corrections in $L_P$ when $V\ne0$ is $O(d^{-2})$. Indeed
$$
             \mathbb E|\log X|+\mathbb E|\log Y|=O(\beta).
$$
Use the two densities, both with prefactor $O(\beta)$, bounding the remaining integrals by $\int_0^1 u^{-1/2}|\log u|/(1-u)\,du$.

## 3. The limiting mass for the critical orbit

Now use the actual $P=P_n$ with $d=2^n$, $n\ge2$. It cannot be a translated power since the inverse Laurent coefficient at index one is $1/8$ by [LaplaceStep](LaplaceStep.md). Write $a=|M|/\pi$ and $G$ for the Green function extended by zero on $M$. For the exterior inverse $\Psi(w)=w+b_0+\sum_{m\ge1} b_m w^{-m}$ put $e_m=m b_m^2$. Then
$$
 \boxed{\displaystyle
       L_{P_n}\ \longrightarrow\
          a\,\delta_0+\sum_{m\ge1}e_m\,\operatorname{Exp}(2(m+1)),}    \tag{4}
$$
where the exponentials have the displayed rates. The Wasserstein distance of order one is $O(n/2^n)$. The same statement holds for $\log|V|/d$ using $V\sim\kappa_{P_n}$. In particular for **every fixed $R>2$**,
$$
         \boxed{\displaystyle \kappa_{P_n}\{|v|\le R\}\to a.}        \tag{5}
$$
The weak limit alone would not justify (5), because the threshold moves to the atom.

To prove (4) let $F$ be the distribution function of the measure on the right. It is zero for $x<0$, and for $x\ge0$ the area formula gives
$$
    F(x)=1-\sum_{m\ge1}e_m e^{-2(m+1)x}
                  =e^{-2x} m\{G\le x\}.
$$
Write $F_n$ for the distribution function in (3) and $G_n=d^{-1}\log^+|P_n|$. The integral of $|F_n-F|$ on the nonnegative axis is bounded by
$$
                   \frac12\int_{\mathbb C}|e^{-2G_n}-e^{-2G}|\,dm .
$$
This follows by Tonelli applied to the two nested half-lines for each fixed parameter.

On $|c|\le4$, the estimate $|\log^+|z^2+c|-2\log^+|z||\le C$ gives $|G_n-G|=O(1/d)$ by telescoping. On $|c|\ge4$, $|P_j|\ge 2(|c|/2)^{2^j}$ and $|P_j|\ge|c|$. The difference at each step before the degree scaling is now $|\log |1+c/P_j^2||\le C/|c|$. Hence $|G_n-G|\le C/(d|c|)$ there, and both exponentials are $O(1/|c|^2)$. This proves the bound $O(1/d)$ on the positive half-line. On the negative half-line the integral of $F_n$ is exactly
$$
           \frac12\int_{|P_n|<1}(|P_n|^{-2/d}-1)\,dm
                         =O(n/d).
$$
Use the cutoff $e^{-20n}$ and small-value bound as in [the variance argument](DirichletVariance.md#2-one-moving-moment-gives-uniform-area-measure). The integral of absolute differences of distribution functions equals the expected absolute difference in the increasing quantile coupling, by integrating the mismatch of the two threshold indicators. This gives the claimed Wasserstein bound. The correction estimate after (3) proves the version for $\log|V|/d$.

For (5), first (3) gives $F_n(\log r/d)\to a$ for every fixed $r>2$. Indeed $\{|P_n|\le r\}$ decrease to $M$, and the factor $r^{-2/d}$ tends to one. Choose $2<r_1<R<r_2$. By the estimate after (3) and Markov's inequality the removal of the correction changes the threshold by less than $\min(\log(R/r_1),\log(r_2/R))/d$ except with probability $O_{r_1,R,r_2}(1/d)$. The two limiting bounds prove (5).

### A second check using the exterior series

For $P_n$ all critical values have modulus at most two by [Heat §2](Heat.md#2-continuation-and-the-area). With the inverse coefficients $b_{n,m}$ from [LaplaceStep](LaplaceStep.md), (13) of [the probability formula](RieszOrbit.md) reads
$$
       1-\kappa_{P_n}\{|v|\le R\}
          =\sum_{d\nmid m} m |b_{n,m}|^2 h_d(m) R^{-2(m+1)/d}.
$$
Here and in this sum $m>0$. The two sides agree in the limit by a separate argument. Write $x=m/d$. By reflection, the factor $h_d(m)$ equals
$$
    \frac{\Gamma(1+x+\beta)\Gamma(x+\beta)}
         {\Gamma(1+x)\Gamma(x)}
           \frac{\sin\pi(x+\beta)}{\sin\pi x}\frac1{g(\beta)} .
$$
The trigonometric quotient is between zero and two since the arguments are consecutive points of the grid modulo $\pi$. The gamma quotients are bounded by $C(1+x)^{2\beta}$ in product by logarithmic convexity, and $g(\beta)$ stays bounded away from zero. For every fixed $m$, $h_d(m)\to1$ directly by continuity at zero. With $2<R_0<R$, the terms $m|b_{n,m}|^2 R_0^{-2m/d}$ converge in $\ell^1$ to $(e_m)_m$ by the area formula as in [Heat](Heat.md). The factor $h_d(m)(R_0/R)^{2m/d}$ is uniformly bounded. Thus the sum on the right tends to $\sum e_m=1-a$ without using any cancellation.

## 4. Restoring the added parameter

The [matrix update](MomentLift.md) gives exact propagation through both parts of the step. Its first entry also has the following direct correction formula. For $P=P_n$, $n\ge1$, put $D=2d$, $\epsilon=1/D$. Take $\phi$ smooth of compact support and $\phi_R(w)=\phi(w/R)$ with $R\ge1$. Then
$$
 \begin{aligned}
    \int\phi_R\,d\kappa_{P^2+c}
      &= \mathbb E\phi_R(TV^2)+\mathcal E_R,\\
    \mathcal E_R&=\int\left[
           (T_\epsilon\phi_R)(P(c)^2+c)-(T_\epsilon\phi_R)(P(c)^2)
                                                 \right]dm(c),\\
             |\mathcal E_R|&\le C_\phi R^{-1+\epsilon},              \tag{6}\\
    T_\epsilon\phi&=-\frac{1}{4\epsilon}K_{1-\epsilon}*\Delta\phi .
 \end{aligned}
$$
Here $T_\epsilon$ is a test operator, distinct from the random variable $T$ in (1). The identity follows from [MomentLift (2)](MomentLift.md) and (1).

For the estimate, $T_\epsilon\phi_R(w)=R^{-2\epsilon}(T_\epsilon\phi)(w/R)$ and
$$
          |\nabla T_\epsilon\phi(z)|\le
                         C_\phi(1+|z|)^{-3-2\epsilon}.
$$
This is uniform in $0<\epsilon\le1/4$. On bounded sets subtract one from the power before dividing by $\epsilon$, since the differentiated test has mean zero. A constant times $(1+|z|^{-1/2})|\log |z||$ majorizes the difference quotient near the origin. At infinity move derivatives to the power and use the factor $\epsilon$ from the first derivative.

On $|c|\le4R^\epsilon$ use the mean-value bound $C_\phi R^{-1-2\epsilon}|c|$ and integrate. On the complement write $|c|=4R^\epsilon u$, $u>1$. The escape lower bound gives $|P(c)^2+s c|/R\ge u^D$ for $0\le s\le1$, so the bound gains an additional factor $u^{-3D}$. Both contributions are $O_\phi(R^{-1+\epsilon})$.

Thus at each fixed positive logarithmic radius $x$, setting $R=e^{Dx}$ makes the last shift error exponentially small in $D$. This estimate degenerates as $x$ approaches the atom at zero. It does not justify omitting all the shifts to find that atom.

For example the monic family $P(c)=(c-b)^d$ gives an atom of mass one in (3), located at $-\infty$. With $P(c)=(c-b)^d+A$ and fixed $A\ne0$, the atom in the weak limit of (3) is at zero with mass one. These families obey the general positive law at every degree. They fail the $+c$ iteration already in the centered coefficients. Multiplying by a free leading constant as in $(c/b)^d$ changes the normalization of (1) as well. The [reflection test](MomentLift.md#reflection-preserves-the-whole-input-law) shows why even the centering and leading coefficients of the actual family need care in the shift.
