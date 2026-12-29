# Averaging a fixed edge over all depths

Informal proof, 29 December 2026. In [EdgeMotion](EdgeMotion.md) the terminal edge varied on a scale comparable to its squared length. Here we take a fixed number $t$ of the much smaller steps between the two spectra of [TwoSheets](TwoSheets.md). For a monic polynomial $E$ let $J(E)$ be the sum of squared moduli of its roots with multiplicity. Set
$$
  \mathcal L_N(t)=\frac1{2N}\sum_{m=1}^N
                  \big(J(E_{m,t})-J(E_{m,0})\big),\qquad
         E_{m,t}=4^{-L}Y_t(s)Y_t(-s),\qquad L=2^{m-1}.
$$
Include $Y_t=s-1-2t$ at the first depth. Use $dm=dA/\pi$ in the $c$ plane and $a=m(M)$. There is a closed average for the original step.
$$
            \boxed{\displaystyle
           \lim_{N\to\infty}2\mathcal L_N(1)=5/16 .}                \tag{1}
$$
It comes entirely from the main cardioid. Taking $t$ to infinity after the average gives a logarithmic coefficient with contributions from every attracting period.

## 1. The original step

With $P=P_{m-1}$, $s^2=1-4c$, $\Re s>0$ and $\alpha,\beta=(1\mp s)/2$ we have
$$
       E_{m,1}=H_m(P+\beta),\qquad E_{m,0}=(P+\alpha)/H_m.
$$
This follows directly from the factorization, also at $m=1$. Hence
$$
 \prod_{m=1}^N\frac{E_{m,1}}{E_{m,0}}
    =\left(\frac{\alpha}{\beta}\right)^2
      \frac{P_N-\beta}{P_N-\alpha}\prod_{m=1}^N H_m^2                 \tag{2}
$$
by [TwoSheets (11)](TwoSheets.md#3-summing-over-all-depths).

On a fixed parameter disk the log modulus of (2) divided by $N$ tends in every finite $L^v$, $v\ge1$, to $-\mathbf1_{H_1^{\rm att}}\log|2\alpha|$, where $H_1^{\rm att}$ denotes the main cardioid. Indeed on the exterior the orbit ratio tends to one. On a higher attracting component the limiting phases avoid both fixed points. In the main cardioid $P_N\to\alpha$ and the consecutive error ratio tends to $2\alpha$ away from the countable set of finite collisions. This accounts for almost all parameters by the [joint nullity proof](swarm/exceptional/ZeroExceptional.lean).

When $|P_N|$ is large the orbit log ratio is bounded. Otherwise its absolute value is at most a constant plus
$$
            \log^-|P_{N+1}-P_N|,\qquad
       P_{N+1}-P_N=(P_N-\alpha)(P_N-\beta).
$$
Use [CollisionRoots (9)](CollisionRoots.md#6-uniform-integrability) with exponent $2v$ for uniform integrability after division by $N$. By the positive Stieltjes representations in [TwoSheets (2)](TwoSheets.md#1-the-ratio-in-the-right-half-plane), whose two nonlogarithmic densities have mass $\delta_m$ by their leading coefficients,
$$
       \int (|H_m-1|+|1/H_m-1|)\,dm\le C\delta_m\qquad (m\ge2)
$$
on the disk. Indeed the kernels $1/(1-4c+r^2)$ have uniformly bounded $L^1$ norms there. This controls every fixed finite power of $|\log|H_m||$ using $|\log|z||^v\le C_v(|z-1|+|1/z-1|)$. The remaining fixed factors have the same local log integrability. This proves the asserted norm limit using $\sum_{m\ge2}\delta_m=3$.

For two monic polynomials of equal degree with roots in a common centered disk, twice the integral of their log modulus ratio over that disk is the difference of their $J$ values. This follows by taking circular means first. Thus with $\lambda=2\alpha$ and $c=\lambda/2-\lambda^2/4$ on the main cardioid, the limit of $\mathcal L_N(1)$ is
$$
          \int_{|\lambda|<1}\frac{|1-\lambda|^2}4
                         (-\log|\lambda|)\,dm(\lambda)
            =\frac14\left(\frac12+\frac18\right)=\frac5{32}.
$$
This proves (1).

## 2. The limiting potential for a fixed step

Conditionally on a parameter with an attracting cycle, write $O(c)$ for the cycle and $p(c)$ for its exact period. These are defined almost everywhere on $M$ by the same nullity theorem. We obtain, in every finite $L^v$ on compact real intervals,
$$
 \boxed{\displaystyle
   \mathcal L_N(t)\longrightarrow\mathcal L(t)=\int_M
       \frac1{p(c)}\sum_{z\in O(c)}
                   \log\left|\frac{z+\alpha+s t}{z+\alpha}\right|
                   dm(c).}                                         \tag{3}
$$
In particular one gets convergence of slopes in distributions on real intervals. This does not assert pointwise convergence at every prescribed real $t$.

To prove (3), choose a common parameter disk for the roots, possible by the Laurent estimate at infinity on both branches for bounded $t$. Jensen's circle mean integrated in the disk gives
$$
 \mathcal L_N(t)=\int_D\frac1N\sum_{m=1}^N
           \left(\log|1+t A_m|+\log|1+t C_m|\right)\,dm(c).           \tag{4}
$$
In fact the integral of $\log|c-r|$ on a centered disk of radius $D_0>|r|$ is $D_0^2(\log D_0-1/2)+|r|^2/2$. At each fixed exterior point both $A_m,C_m$ tend to zero. On a noncentral attracting parameter, $A_m\to0$ and $C_m$ tends phase by phase to $s/(z+\alpha)$. A cycle cannot contain $-\alpha$ unless it is the fixed orbit at $\alpha=0$. Thus the mean in (4) has the asserted pointwise limit for almost every pair $(c,t)$.

Here $A_m,C_m$ are the functions of [EdgeMotion (4)](EdgeMotion.md#2-the-logarithmic-derivative-in-the-edge-variable).

For uniform integrability, on a fixed compact interval $I$ and for $1\le v<\infty$,
$$
 \|\log|1+tq|\|_{L^v(I)}\le C_{I,v}(1+\log^+ |q|).
$$
For small $q$ this is immediate. Otherwise write the log as $\log|q|+\log|t+1/q|$ and use integrability of the logarithm at the projection of its possible pole. The positive Stieltjes representation of $A_m$ in $s^2$ has total mass $\delta_m$ for $m\ge2$. Since $s^2=1-4c$, this gives $\int_D |A_m|dm\le C_D\delta_m$ by the locally integrable Cauchy kernel. It bounds $\log^+|A_m|$ and $\log^+|H_m|$ in every finite $L^v$ norm. The elementary first level has no effect.

It remains to control the mean of $\log^-|P_i+\alpha|$ for $0\le i<N$. Fix a large escape threshold depending on $D$, and stop at the first $l\le N$ with $|P_l|$ above it, or at $N$ if there is no such index. The terms at and after escape have zero negative part. Before stopping, the positive parts are bounded, and
$$
 \prod_{i=0}^{l-1}(P_i+\alpha)=\frac{P_l-\alpha}{P_0-\alpha}.
$$
The mean of the negative parts is therefore at most $C_D+N^{-1}\log^-|P_N-\alpha|$. On the support of this last negative part, $P_N-\beta$ is bounded, and
$$
      (P_N-\alpha)(P_N-\beta)=P_{N+1}-P_N .
$$
Hence [CollisionRoots (9)](CollisionRoots.md#6-uniform-integrability) with $k=1$ bounds that mean in every finite $L^v(D)$. By $C_m=A_m+H_m s/(P_{m-1}+\alpha)$ and the triangle inequality in $L^v(I)$, this bounds the full integrand of (4), including its mean in $m$, in $L^v(D\times I)$ for every finite $v$. Use the bound at a larger exponent than the one sought and almost everywhere convergence. This proves (3).

## 3. Two contributions in closed form

Write $\ell_j$ for the contribution of period $j$ in (3). At period one use $\lambda=2\alpha$, $c=\lambda/2-\lambda^2/4$. Then
$$
 \ell_1(t)=\int_{|\lambda|<1}
       \frac{|1-\lambda|^2}{4}\log\left|
              \frac{t+(1-t)\lambda}{\lambda}\right|dm(\lambda).
$$
For real $t$ the explicit value is
$$
 \ell_1(t)=
 \begin{cases}
 \frac38\log t-\frac{1-t}{8t}+\frac5{32},& t\ge1/2,\\[2pt]
 \frac38\log(1-t)+\frac{u}{4}+\frac{u^2}{8}-\frac{u^3}{8}
                       +\frac{u^4}{32},\quad u=-t/(1-t),&t\le1/2 .
 \end{cases}                                                        \tag{5}
$$
For the first line only the mean and the first angular mode of the logarithm enter. For the second, the disk integrals of $\log|\lambda-u|$ times $1,|\lambda|^2,\lambda$ are respectively $(u^2-1)/2$, $(u^4-1)/8$, $-u/2+u^3/4$. These follow by splitting circular means at radius $|u|$ and keeping the first two Fourier modes. The denominator contributes $5/32$ before cancellation of constants.

At period two use $c=-1+\lambda/4$, $F_O(z)=z^2+z+c+1$. One finds
$$
 \frac{F_O(-\alpha-st)}{F_O(-\alpha)}
     =1+s^2t(t-1)=1+(5-\lambda)t(t-1).
$$
Writing $h=t(t-1)$ and $A=1+5h$, the same disk mean gives
$$
 \ell_2(t)=\frac1{32}
  \begin{cases}
     \log|A|,& |A|\ge|h|,\\[2pt]
     \log|h|+\frac12(|A/h|^2-1),&|A|\le |h|.
  \end{cases}                                                       \tag{6}
$$
For instance the first two contributions at $t=1/2$ sum to $1/32-(7/16)\log2$. This value belongs to those two terms of the limiting potential. Formula (3) alone does not assert convergence at the single point $t=1/2$.

## 4. The exact mass still missing

Push forward $dm(c)$ on the union of the higher components $p>2$ by the phase probability measure at
$$
              \tau(c,z)=-\frac{z+\alpha}{s},\qquad z\in O(c),
$$
and denote the resulting measure by $\nu_{>2}$. Then
$$
 \boxed{\displaystyle
 \mathcal L(t)-\ell_1(t)-\ell_2(t)
     =\int\log|t-\tau|\,d\nu_{>2}(\tau)
           +\int_{\{p>2\}}\log|s|\,dm(c),\qquad
 \|\nu_{>2}\|=a-\frac7{16}.}                                         \tag{7}
$$
Indeed $(z+\alpha)(z-\alpha)=f_c(z)-\alpha$, so the product over the denominators in (3) is one for each such orbit. The cardioid and the period-two disk have normalized areas $3/8$ and $1/16$. The mass tail is $O(R^{-5})$ for $|\tau|>R$. The numerator of $\tau$ is bounded, so that $|c-b|=O(R^{-2})$. Here $b=1/4$. A point outside the main cardioid at distance $d$ from $b$ lies in an angular interval of length $O(\sqrt d)$ by the radial equation $d=\sin^2(\arg(c-b)/2)$ of its boundary. This proves the stronger tail exponent compared with the full disk estimate $O(R^{-4})$.

For example, on each compact interval $I\subset(0,\infty)$, writing $M_j=\int\tau^j d\nu_{>2}$ and $C=\int_{\{p>2\}}\log|s|dm(c)$, one has
$$
 (\mathcal L-\ell_1-\ell_2)(Tr)
   =(a-7/16)\log(Tr)+C
       -\sum_{j=1}^4\frac{\Re M_j}{j(Tr)^j}
       +O_{L^v(I)}(T^{-5}\log T)
$$
for each finite $v\ge1$. On $|\tau|<T\min I/2$, use the logarithm series and the truncated fifth absolute moment $O(\log T)$. On the remaining tail its first four moment errors after scaling are $O(T^{-5})$. The $L^v(I)$ norm of $\log|1-\tau/(Tr)|$ is bounded by $C_{I,v}(1+\log^+(|\tau|/T))$, whose tail integral is also $O(T^{-5})$. This exhibits the unevaluated part as the mass of the higher-period logarithmic potential.
