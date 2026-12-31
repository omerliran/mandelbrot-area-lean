# The area in a Mellin residue and a high-frequency mean square

Informal mathematics, December 2026. Put $dm=dA/\pi$, $a=m(M)$, $f_c(z)=z^2+c$, $P_0(c)=c$ and $P_{j+1}=P_j^2+c$. Use the inverse exterior map $\psi_c$ in the dynamical plane. Throughout this calculation $c\in M$. Write
$$
 -\log\frac{\psi_c(w)-x}{w}
    =\sum_{q\ge1}\frac{F_q^c(x)}q w^{-q},
       \qquad x\in K_c,\quad |w|>1
$$
with zero logarithm at infinity. Here $K_c$ is the filled Julia set. Define the following weighted orbit averages and their real variance
$$
 L_q(c)=\sum_{j\ge0}2^{-j-1}\frac{F_q^c(P_j(c))}{q}
       \quad(q>0\text{ odd}),\qquad
 v(c)=\tfrac12\sum_{q>0\text{ odd}}|L_q(c)|^2 .
$$
The two integrals under study are
$$
         Z(T)=\int_M e^{-T v(c)}\,dm(c),\qquad
         I(s)=\int_M v(c)^{-s}\,dm(c).
$$
In particular $Z(0)=I(0)=a$. The calculation below singles out a second place where the area enters. It uses [TipPeriods](TipPeriods.md) and the [exceptional area theorem](swarm/exceptional/ZeroExceptional.lean).

There are computable rationals $C_m$ with $C_1=2$, $C_2=4/3$, $C_3=-916/105$, and an explicit nonconstant positive function $P$ of period one, such that for some $\epsilon>0$,
$$
 \boxed{\displaystyle
     Z(T)=\sum_{m=1}^8 C_m T^{-m}+aT^{-8}P(\log_2 T)
                           +O(T^{-8-\epsilon})\quad(T\to+\infty).}       \tag{1}
$$

It follows that $I(s)$, initially holomorphic for $\Re s<1$, extends meromorphically to $\Re s<8+\epsilon$. Its poles there are simple at $1,\ldots,7$ and at every
$$
                s_k=8+2\pi\mathrm i k/\log2 \qquad(k\in\mathbb Z).
$$
In particular
$$
   \boxed{\displaystyle
        -\operatorname{Res}_{s=8} I(s)
             =\frac{C_8}{7!}+\frac{24576}{\pi^8\log2}\,a .}          \tag{2}
$$
The first term comes from the regular zero at the center. It is a rational number between $-1719$ and $-1718$. The second term comes from the other zero, at the tip. There is no cancellation at eight. The calculation does not give the residue independently. A second way to recover the area uses values **to the right** of this pole line. At high imaginary arguments a common shift on each copy gives the product of an Euler factor and a two-sided series in powers of two. Equation (21) evaluates its logarithmic mean square up to $a^2$. Section 9 shows that no algebraic differential equation over the rational functions and complex exponentials relates finitely many distinct vertical translates of $I$. This leaves the single value $I(0)$ open.

## 1. Identifying the zeros

Let $\mu_c$ be harmonic probability measure of $K_c$ as viewed from infinity. For all $x\in K_c$ the logarithms $\log|z-x|$ have uniformly bounded $L^2(\mu_c)$ norms, and the same bound holds for the measures on positive Green levels of height at most one. Here are useful details. Write $g_c$ for the dynamical Green function. We have $g_c(z)\le C\sqrt{|z-x|}$ near $x\in K_c$ uniformly in $c\in M$. For $d=|z-x|$ small, successive distances between their orbits satisfy $d_{j+1}\le(4+d_j)d_j$, since $K_c\subset\{|z|\le2\}$. As long as $4^j d\le1/8$ we have $d_j\le 2\cdot 4^j d$ by multiplying $1+d_i/4$ over the earlier steps. At the last such $j$ the image of $z$ is bounded, so the assertion follows by the scaling of $g_c$. Jensen's formula applied to $(g_c-u)^+$ at $x$ now gives the uniform ball bound $C\sqrt r$ at radius $r$ for the measures on levels $u\ge0$. The logarithm bound follows by summing annuli.

For $z=\psi_c(w)$ the real part of $\sum_{q\ {\rm odd}} L_q(c) w^{-q}$ is $A_c(z)-A_c(-z)$ where
$$
                A_c(z)=\sum_{j\ge1}2^{-j-2}
                          \log\left|\frac{z+c}{z-P_j(c)}\right|.
$$
Indeed take the odd part of the logarithm series, using $\psi_c(-w)=-\psi_c(w)$, then distribute the $j=0$ term over $j\ge1$. Parseval and passage to the unit circle give
$$
          v(c)=\int (A_c(z)-A_c(-z))^2\,d\mu_c(z).                \tag{3}
$$
For this passage one first truncates the logarithms below and the sum at a finite index. The ball bound gives uniform control of the discarded parts in $L^2$, also when the parameters vary. The truncated integrals converge by weak continuity of the measures, which follows by taking distributional Laplacians of $(g_c-u)^+$ and using joint continuity. The latter follows from uniform convergence of the normalized escape rates on compact sets. This also proves continuity of $v$ on $M$.

At zero and $-2$ the difference in (3) is zero almost everywhere, by inspection of the orbit. Conversely $L_1(c)=\sum_{j\ge0}2^{-j-1}P_j(c)$ alone suffices. We claim
$$
          \Re\frac{L_1(c)}{c}>0\qquad(c\in M\setminus\{0,-2\}).    \tag{4}
$$
Put $r=|c|$ and let $\beta\ge1$ satisfy $\beta^2-\beta=r$. The escape test gives $|P_j(c)|\le\beta$. If $r\le1/4$, induction also gives $|P_j(c)|\le2r$, hence $|L_1(c)-c|\le2r^2$.

For $1/4\le r\le 2-\sqrt2$, take the first three terms of $8L_1(c)$. Their sum is $c(7+3c+2c^2+c^3)$ and the remainder has magnitude at most $\beta\le\sqrt2$. The concave lower bound $r(7-3r-2r^2-r^3)$ exceeds $\sqrt2$ at both endpoints. For $2-\sqrt2<r<2$ take the first two terms of $4L_1(c)$, with sum $c(3+c)$ and remainder bounded by $\beta$. Now
$$
                   r(3-r)-\beta=\beta(2-\beta)(\beta^2-2)>0 .
$$
At $r=2$, $|P_1|\le2$ forces $c=-2$. These estimates prove (4).

## 2. All center coefficients by finite rational operations

Use independent variables $X,Y$ near zero in place of $c,\bar c$. Write
$$
            V(X,Y)=\frac{\sum_{q\ {\rm odd}}L_q(X)L_q(Y)}{XY},
                 \qquad v(c)=\tfrac12|c|^2 V(c,\bar c).
$$
This $V$ is analytic in a bidisk about zero and $V(0,0)=1$.

For details put $U(X,x)=x\psi_X(1/x)-1$. It obeys
$$
        U(X,x)=\phi(U(X,x^2)-Xx^2),\qquad \phi(u)=\sqrt{1+u}-1 .
$$
On a small ball about zero in the space of continuous functions on the closed unit disk holomorphic in its interior, this is a strict contraction for $|X|$ sufficiently small. Indeed the derivative of $\phi$ at zero is $1/2$. Iteration from zero gives analytic dependence on $X$ by uniform convergence. The fixed point has zero constant coefficient, and agrees by the Laurent recursion with the inverse exterior coordinate after normalization.

Define $S_k(X)=\sum_{j\ge0}2^{-j-1}P_j(X)^k$. From the odd logarithm,
$$
       \sum_{q\ {\rm odd}}L_q(X)x^q
       =\sum_{k\ {\rm odd}}\frac{x^k S_k(X)}{k(1+U(X,x))^k}.       \tag{5}
$$
For small $X$ this converges in the same space by the $2|X|$ bound on the orbit. Its first term in $X$ is $xX$. Take the constant coefficient in $x$ of the product of (5) with its version at $(Y,1/x)$ to obtain $XYV(X,Y)$. This proves the analytic assertion including normalization. For expansion of $S_k$ through degree $n$, only finitely many distinct $P_j$ are needed since $P_{j+1}-P_j$ vanishes to order $j+2$ and the remaining weights sum geometrically.

The apparent difficulty is the constant coefficient of a pair of infinite series in the circle variable. We give a terminating recursion. Write
$$
        B(a,b,i,j,k)=[X^aY^b x^0]\,
               x^k U(X,x)^i U(Y,1/x)^j .
$$
The coefficient $g_{i,m}=[u^m]\phi(u)^i$ is the Kronecker delta at $m=0$ for $i=0$, zero for $m<i$, and otherwise, by inverting $u=2\phi+\phi^2$,
$$
        g_{i,m}=\frac{i}{m}(-1)^{m-i}
                    \binom{2m-i-1}{m-i}2^{-(2m-i)} .
$$
For $i=j=0$ take $B=1$ exactly when $a=b=k=0$ and zero otherwise. Also $B=0$ for $i>a$ or $j>b$, or if $k$ is odd. For even $k$ the recurrence is
$$
 \begin{aligned}
 B(a,b,i,j,k)
 &=\sum_{p+l\le a,\ q+h\le b} d(i,p,l)d(j,q,h)
       B(a-l,b-h,p,q,k/2+l-h),\\
 d(i,p,l)&=(-1)^l\binom{p+l}l g_{i,p+l}.
 \end{aligned}                                                     \tag{6}
$$
All summation indices are nonnegative. Expand the two powers using $\phi$ and then average in $x^2$ to prove (6). At fixed $a+b$, a nonzero term requires $l=h=0$ and $p\ge i,\ q\ge j$. Thus terms with $p+q>i+j$ need smaller $a+b-i-j$. When $p=i,q=j$ the absolute value of $k$ decreases except at zero. At zero the repeated term has multiplier $2^{-i-j}<1$ outside the base case. Move that term to the left and divide. This proves termination and rationality.

## 3. Local Mellin continuation and Laplace expansion

In a sufficiently small closed disk $|c|\le r_0$ about zero contained in $M$, the entire contribution to the Mellin integral equals
$$
       2^s\sum_{j\ge0}
          [X^jY^j]V^{-s}
                  \frac{r_0^{2j+2-2s}}{j+1-s}.
$$
Use the analytic logarithm of $V$ vanishing at zero. The series continues meromorphically to the entire plane with normal convergence on compact sets away from the displayed poles, by taking $r_0$ smaller than the common Taylor radius. Define
$$
       C_m=2^m(m-1)!\,[X^{m-1}Y^{m-1}]V^{-m}.
$$
Then the coefficient of $1/(m-s)$ at $s=m$ in this disk contribution is $C_m/(m-1)!$.

For the Laplace expansion, at $c=re^{it}$ invert
$$
          u=r\sqrt{V(re^{it},re^{-it})}.
$$
This is a regular analytic change near zero, uniformly in $t$. The inverse $r=r_t(u)$ has
$$
      [u^{2m}]r_t(u)^2
        =\frac1m [r^{2m-2}]V(re^{it},re^{-it})^{-m}.
$$
The circular average kills every odd power of $u$ by the corresponding inversion formula, and retains precisely the diagonal in the displayed coefficient. Thus, in the small disk, the area of $\{v\le y\}$ near zero is the convergent series $\sum_{m\ge1} C_m y^m/m!$ by taking $u=\sqrt{2y}$. Integration against $T e^{-Ty}$ gives a Laplace expansion to every fixed finite order with coefficients $C_m$, the error after order $M_0$ being $O(T^{-M_0-1})$ by the convergent Taylor bound. For example the initial matrix of $[X^iY^j]V$, $0\le i,j\le2$, is
$$
    \begin{pmatrix}
           1&1/2&1/2\\
           1/2&7/12&59/84\\
           1/2&59/84&356/315
    \end{pmatrix}.
$$
The [exact calculations](check_variance_integral.py) give the first eight coefficients, including the comparison $-1719<C_8/7!<-1718$.

## 4. The other zero

For $c\to-2$ within $M$ put $\delta=|c+2|$ and $\kappa=\sqrt{2/3}$. We need the leading behavior with some positive power saving
$$
           v(c)=\frac{\pi\kappa}{4}\sqrt\delta
                         +O(\delta^{1/2+1/32}).                    \tag{7}
$$
The following proof keeps track of the small spatial scales to justify its later use in a meromorphic continuation.

### 4.1. The Green function at the positive fixed point

Now denote by $\beta$ the fixed point near $2$, so $2\beta=4+O(\delta)$. For $1\le R\le\delta^{-1/4}$ and $|y|\le2R$ one has
$$
      G_\delta(y):=\delta^{-1/2}g_c(\beta+\delta y)
             =|\Re\sqrt y|
               +O\!\left(\sqrt{R(\delta R+\delta\log(1/\delta))}\right). \tag{8}
$$
To see this, in the shifted coordinate the dynamics are $X\mapsto dX+X^2$ with $d=2\beta$. Choose $m$ with $1\le4^m\delta R<4$. Compare the shifted iterates from $\delta y$ with
$$
                     X_j=2\cosh\sqrt{4^j\delta y}-2,
$$
which obey the same recurrence with $d=4$. They are $O(4^j\delta R)$ up to time $m$. The initial discrepancy is $O((\delta R)^2)$ and the extra discrepancy injected at step $j$ by the linear coefficient is $O(\delta\,4^j\delta R)$. As long as the discrepancy at each preceding step $i$ is bounded by $4^i\delta R$, the product of propagation bounds on any $l$ consecutive steps is at most $C4^l$ since $\sum_{i\le m}(4^i\delta R+\delta)$ is bounded. Hence the discrepancy at time $j$ is $O(4^j\delta R(\delta R+j\delta))$ and the induction closes. Including the shift from $\beta$ to $2$ the terminal discrepancy is $O(\delta R+m\delta)$.

The explicit function
$$
       g_{-2}(z)=\operatorname{arcosh}\left((|z-2|+|z+2|)/4\right)
$$
is globally $1/2$-Hölder by the derivative bound for $\operatorname{arcosh}(1+x)$ at $x>0$. Comparing the escape functions by telescoping gives $\|g_c-g_{-2}\|_\infty\le C\sqrt\delta$, since each one-step discrepancy in $g_{-2}$ is at most $C\sqrt\delta$ before the geometric weighting. Apply $g_{-2}(2\cosh u)=|\Re u|$ and undo $m$ steps with $2^{-m}/\sqrt\delta\le\sqrt R$. This proves (8).

Since $-c\in K_c$ and $(-c-\beta)/\delta=-\kappa^2(c+2)/\delta+O(\delta)$, (8) at fixed $R$ implies
$$
                (c+2)/\delta=1+O(\sqrt{\delta\log(1/\delta)}).
$$
Indeed a square root of the scaled point has small real part and modulus tending to $\kappa$. The measures $\nu_\delta=(2\pi)^{-1}\Delta G_\delta$ are $\delta^{-1/2}$ times the pushforwards of $\mu_c$ by $y=(z-\beta)/\delta$. The limit $\nu_0=(2\pi)^{-1}\Delta|\Re\sqrt y|$ is the pushforward of $dt/\pi$ on $t>0$ by $y=-t^2$, by the normal derivatives on the slit. All these measures satisfy the same ball bound $\nu(B(x,r))\le C\sqrt r$, now for arbitrary centers by doubling a ball that meets the support.

### 4.2. Passing the logarithms through the scaling

For any measure satisfying this ball bound we use
$$
       \|\log|\cdot-x|-\log|\cdot-y|\|_{L^2(\nu)}
                                  \le C'|x-y|^{1/4}.
$$
Indeed bound the absolute difference by the sum of $\log(1+|x-y|/|\cdot-x|)$ and its counterpart at $y$. Integrating the squares over dyadic annuli centered at each point proves the estimate.

Set $R=\delta^{-1/4}$. Since $|P_j(c)+c|\le C4^j\delta$ by comparison with the orbit at $-2$, the terms with $4^j>\sqrt R$ in $A_c(\beta+\delta y)$ cost $O(R^{-1/8})$ in $L^2(\nu_\delta)$, by summing $O(2^{-j/2})$. For the retained terms,
$$
 \begin{aligned}
 (-c-\beta)/\delta&=-\kappa^2+O(\sqrt{\delta\log(1/\delta)}),\\
 (P_j-\beta)/\delta&=-4^j\kappa^2+
 O(4^j\sqrt{\delta\log(1/\delta)}+16^j\delta).
 \end{aligned}
$$
For the second expansion start at $-c$ and use $f_c(-c)=P_1$, propagating with the shifted recurrence using $|P_j-\beta|\le C4^j\delta$. By the logarithm bound, replacing the poles by their leading positions costs at most
$$
       O\big((R^{1/2}\sqrt{\delta\log(1/\delta)}+\delta R)^{1/4}\big)
$$
in the scaled $L^2$ norm. Outside $|y|\le R$ the retained sum with these leading positions has norm $O(R^{-1/2})$ for either $\nu_0$ or $\nu_\delta$. In fact each unweighted logarithm difference is $O(4^j/|y|)$ there, and the weighted norm bound is $O(R^{-3/4}\sum_{4^j\le\sqrt R} 2^j)$.

Use a fixed smooth cutoff dilated to equal one on radius $R$ and vanish beyond $2R$. In the original plane its support and its reflection across zero are disjoint for small $\delta$. The two squares in (3) therefore give equal contributions after cutoff and the mixed term vanishes there, by symmetry. The cost of the approximations in the integral divided by $\sqrt\delta$ is at most $O(\delta^{1/32})$ since the scaled norms stay bounded.

To replace $\nu_\delta$ by $\nu_0$, smooth each logarithm to $\frac12\log(|y-x|^2+\delta^2)$. The cost in either norm is $O(\delta^{1/4})$ by the same annulus estimate. On the cutoff disk the smoothed logarithms are $O(\log(R/\delta))$, have squared gradient integral $O(\log(R/\delta))$ and Laplacian of bounded $L^1$ norm in planar measure, by direct radial integration. The weighted sum has bounded total coefficients. By the product rule the square of the cutoff sum has Laplacian of $L^1$ norm $O(\log^2(R/\delta))$, including the cutoff derivative terms. Two integrations by parts using (8) therefore bound the change of measure error by $O(\delta^{1/4}\log^2(1/\delta))$. Undo the smoothing, cutoff and truncation under $\nu_0$ as above. We obtain
$$
 \frac{v(c)}{\sqrt\delta}
  =\frac2\pi\int_0^\infty
    \left(\sum_{j\ge1}2^{-j-2}
               \log\left|\frac{t^2-\kappa^2}{t^2-4^j\kappa^2}\right|\right)^2dt
                 +O(\delta^{1/32}).
$$
The unweighted logarithms at $i,j$ have inner product $\pi^2\kappa(2^{\min(i,j)}-1)$ on the positive half-line. Indeed each is $\pi$ times the Hilbert transform of the indicator of $[\kappa,2^j\kappa]$ minus its reflection, by elementary integration. Apply the $L^2$ isometry on the line and evenness of the logarithms. Finally $\sum_{i,j\ge1}2^{-i-j}(2^{\min(i,j)}-1)=2$, by expanding $2^k-1=\sum_{l=1}^k2^{l-1}$. This proves (7).

## 5. The parameter area term

Write $T_0=3\pi^2/8$, $\alpha=\pi^2/8$, $B=[T_0/2,2T_0]$ and $\delta=|c+2|$. For odd $q\ge1$ take the unique $j(q)\ge0$ such that $x_q=T_0 q^2 4^{-j(q)}$ is interior to $B$. No endpoint is possible. The estimate we need from [TipPeriods §§1–5](TipPeriods.md) is
$$
       \int_{c\in M,\ 4^n\delta\in B} b(4^n\delta)\,
                          \frac{dm(c)}{\delta^4}
        =a\sum_{q\ge1\ {\rm odd}}\frac{b(x_q)}{T_0^2 q^4}
                  +O(2^{-\eta n}\|b\|_{C^1(B)})                  \tag{9}
$$
for some $\eta>0$.

To detail the use of those estimates, take $n$ in place of $m$ there, and retain $j(q)\le\lfloor n/10^4\rfloor$. Each selected disk has $4^n\delta=x_q+O(2^{-n})$ throughout by (3) there and the stated rescaled disk radius $2^{3\lfloor n/10^4\rfloor}$. The weighted areas of the attracting charts are $a_d/(T_0^2 q^4)$ up to errors whose sum over component periods $d$ is $O(2^{-n/3}q^{-4})$, by (9) and (10) there. Here $a_d$ is the normalized area of exact period $d$. Freezing $b$ on each disk costs $O(2^{-n}\|b'\|_\infty)$ in total. The complementary weighted area is exponentially small by (7) and (13) there, together with exceptional nullity for the original parameter set. The omitted $q^{-4}$ sum is exponentially small as well. Use $\sum_d a_d=a$ to obtain (9).

Set $K=\pi\kappa/4$ so $K\sqrt{T_0}=\alpha$. In the $n$th annulus of (9), put $u=T2^{-n}$. By (7) we may replace $e^{-Tv(c)}$ by $e^{-u K\sqrt{4^n\delta}}$ with pointwise error $O(2^{-n/16}u e^{-c_0 u})$ for all large $n$ and some $c_0>0$. Apply (9) with $b(x)=x^4e^{-u K\sqrt x}$, whose norm is $O((1+u)e^{-c_0 u})$ after decreasing $c_0$. The annulus contributes to $Z(T)$
$$
       a\,2^{-8n}\sum_{q\ge1\ {\rm odd}}\frac{x_q^4}{T_0^2 q^4}
                    e^{-uK\sqrt{x_q}}
           +O\big(2^{-(8+\epsilon)n}(1+u)e^{-c_0u}\big)
$$
where $0<\epsilon<\min(1/16,\eta)$. The errors sum to $O(T^{-8-\epsilon})$ by splitting at $2^n=T$. Extend the leading model sum to all integers $n$ at exponentially small cost in $T$. Outside the two neighborhoods of the zeros the integral is exponentially small by continuity and (4).

In the model sum write $j=n+j(q)$ separately for every $q$. This proves (1) with the function
$$
       P(y)= T_0^2\sum_{q\ge1\ {\rm odd}}\sum_{j\in\mathbb Z}
                  q^4\,2^{8(y-j)}\exp(-\alpha q 2^{y-j}).          \tag{10}
$$
The convergence is absolute and uniform for $y$ in a bounded interval. At fixed $q$ factor out $q^{-4}$ and sum the bounded dyadic profile with argument $q2^{y-j}$. The same estimate holds after any fixed number of derivatives.

## 6. All poles through the first nonreal line

With $\tau_k=2\pi k/\log 2$ and $s_k=8+\mathrm i\tau_k$,
$$
  p_k=\int_0^1 P(y)e^{2\pi\mathrm i k y}\,dy
       =\frac{T_0^2}{\log 2}\Gamma(s_k)\alpha^{-s_k}
                     (1-2^{4-s_k})\zeta(s_k-4).                   \tag{11}
$$
Indeed unfold the $j$ sum and put $x=q2^{y-j}$. None vanishes by the absolutely convergent Euler product and the absence of gamma zeros. In particular $P$ is nonconstant. Its mean is $7!\cdot24576/(\pi^8\log 2)$ by the value of $\zeta(4)$.

The initial integral $I$ exists for $\Re s<1$ by §§1–5. In $0<\Re s<1$,
$$
           \Gamma(s)I(s)=\int_0^\infty T^{s-1}Z(T)\,dT .
$$
Split at one and subtract the explicit terms of (1) at infinity. The remainder is holomorphic up to $\Re s<8+\epsilon$ in the positive half-plane. The subtracted terms yield
$$
               \sum_{m=1}^8\frac{C_m}{m-s}
                            +a\sum_{k\in\mathbb Z}\frac{p_k}{s_k-s}
$$
by the absolutely converging Fourier series with the sign convention in (11). This proves (2) and the other pole statements. All the initial seven rational coefficients are nonzero. The two terms at eight cannot cancel since $0<a\le1$ by the area theorem and $24576/(\pi^8\log2)<8$.


## 7. The displacement on the pieces carrying the area

We need more than (7) at large imaginary arguments. In the $n$th annulus set $e=2^{-n}$ and call the union of the transferred attracting charts at a retained label $q$ its core. By [TipPeriods §§1–3](TipPeriods.md) it lies in $c=b+\Delta w$, $|w|\le3$, where $b$ is real and $\Delta=O(e^4)$ uniformly. Put $m=n+j(q)$, $S=\pi q/2$. We will show
$$
    \frac{v(c)}{\alpha q 2^{-m}}=1+O(e)
          \quad\text{on all cores},\qquad
    \frac{v(c)}{\alpha q 2^{-m}}=1-\frac{2^{-m}}4+o_q(2^{-m})
          \quad\text{for each fixed }q .                           \tag{12}
$$
Both estimates are uniform in the point of the indicated pieces. The relative displacement in the second formula depends only on the iteration index $m$. This will separate the odd primes in the limit.

### 7.1. A single logarithm and its correlations

As before $\beta$ is the fixed point near two. Set $a_*=c+\beta$, $r=\sqrt{|a_*|}$, $\xi=a_*/r^2$. On the cores
$$
  r\asymp e,\qquad \xi=1+O(r^2),\qquad r=\kappa\sqrt\delta(1+O(\delta))
$$
by the Taylor expansion of the fixed point and the bound on $\Im c$. Write $\mu=\mu_c$ and take
$$
    X(z)=\log|z|,\quad Y(z)=\tfrac12\log|z^2-\beta^2|,\quad
    B_c(z)=X(z)+Y(z)-Y(f_c(z))
         =\tfrac12\log\left|\frac{z^2}{z^2+a_*}\right|.
$$
The last equality uses $f_c(z)^2-\beta^2=(z^2-\beta^2)(z^2+a_*)$. All three functions are square integrable by §1. The transfer $\mathcal P$ averaging over the two inverse images preserves the integral under $\mu$, by taking Laplacians in $g_c\circ f_c=2g_c$. The means of $X$ and $B_c$ are zero by the logarithmic potential formula for $g_c$.

The series $D=\sum_{j\ge0}\mathcal P^j X$ converges in $L^2(\mu)$ since transfer of a logarithm at $y$ is half a logarithm at $f_c(y)$. Its odd part $D-(\mathcal P D)\circ f_c$ has square norm $v$ by (3). Indeed $X$ is even and the rest of $D$ sums $2^{-j-1}\log|z-P_j|$ for $j\ge0$, giving the negative of the odd logarithm in §1 after projection. The successive compositions of the odd part with $f_c$ are orthogonal because its transfer vanishes. Both $X$ and $B_c$ differ from it by a term $h-h\circ f_c$ with $h\in L^2$. Thus the squared norm of the sum of $N$ successive compositions of $B_c$, divided by $N$, tends to $v$. Expansion gives
$$
 \begin{aligned}
 v&=\int B_c^2\,d\mu+2\sum_{j\ge1}\int B_c\,\mathcal P^j B_c\,d\mu,\\
 \mathcal P^j B_c(z)
   &=2^{-j}\big(\log|z-P_{j-1}|-\log|z-f_c^{j-1}(-\beta)|\big).
 \end{aligned}                                                     \tag{13}
$$
Indeed $B_c(z)=\tfrac12\log|(f_c(z)-c)/(f_c(z)+\beta)|$. This transfer formula also proves absolute convergence of the correlations.

We will use the bounds
$$
    \int (|B_c|+B_c^2)\,d\mu\lesssim r,\qquad
    \int |B_c(z)|\left|\log\frac{|z-y|}{r+|y|}\right|d\mu(z)\lesssim r
                         \quad(y\in\mathbb C).                     \tag{14}
$$
For the first use the expression through $f_c(z)$ and the square-root ball bound, scaling about $-\beta$ by $a_*$. The two logarithms and their squares are integrable on the scaled disk of radius two and the difference decays as the inverse radius on outer annuli. For the second note that
$$
                  \mu(B(y,h))\lesssim \sqrt{h(h+|y|)}
$$
by mapping the ball forward and using invariance. For $|y|\le4r$ the squared logarithm on $|z|\le10r$ has integral $O(r)$ by this estimate, so apply Cauchy–Schwarz. Beyond that disk use $|B_c|\lesssim r^2/|z|^2$ and sum dyadic annuli. For $|y|>4r$ use the first bound on $|z|\le|y|/2$, and on $|y|/2\le|z|\le2|y|$ use $|B_c|\lesssim r^2/|y|^2$ and an $O(|y|)$ estimate for the log integral. The outer annuli again sum geometrically up to a linear factor.

For all $j$ with $2^j r\le c_0$ for a small fixed $c_0$, both targets in (13) are separated from $|z|\le1$ and their distance is $O(4^j r^2)$ by orbit comparison. On this disk use (14) and a pointwise bound $O(4^j r^2)$ for the log difference. Outside use $B_c=O(r^2)$ and an $O(2^j r)$ bound for the integrated difference, from the same annulus proof as in §4.2 with first powers. With the weights $2^{-j}$ the cost through $j=J$ in this range is at most $C(2^J+J)r^3$. The later terms cost $O(2^{-J}r)$ by subtracting the constants in (14) since $\int B_c=0$. Thus all the correlations together cost $O(r^2)$.

### 7.2. The diagonal integral

Use the scaled variable $u$ and write
$$
    U(u)=r^{-1}g_c(-\beta+a_*u),\quad U_0(u)=|\Im\sqrt u|,
          \quad E=U-U_0,\quad b_0(u)=\log|(u-1)/u|.
$$
Then $\int B_c^2d\mu=(r/4)\int b_0^2\Delta U/(2\pi)$. For $U_0$ instead of $U$ the value is $\pi r/4$, using the pushforward of $dt/\pi$ for $t>0$ by $t\mapsto t^2$ and the Hilbert transform calculation of §4.2 with interval $[0,1]$.

We record the following improvement of the Green comparison for $|z-z'|\le C r^2$,
$$
      |g_c(z)-g_{-2}(z')|\lesssim
             \min\left(r,\frac{r^2}{g_{-2}(z')}\right).             \tag{15}
$$
Use the first bound from §4.1 unless $g_{-2}(z')$ exceeds a large multiple of $r$. Then $g_{-2}(f_c^j(z))$ is bounded below by a constant times $2^j g_{-2}(z')$ by the same comparison. Along the initial displacement and the segments from $f_{-2}(f_c^j(z))$ to $f_c^{j+1}(z)$ this lower bound persists by the half-Hölder estimate. Apply $|\nabla g_{-2}|\le1/(2\sinh g_{-2})$ off the interval and sum with the geometric Green weights.

Use the linearizer $h_c$ at $\beta$, normalized by $h_c(0)=\beta$, $h_c'(0)=1$, $f_c(h_c(w))=h_c(2\beta w)$. It depends holomorphically on both variables for $c$ near $-2$ and $w$ on any fixed compact. Indeed the local inverse $l_c$ of $x\mapsto2\beta x+x^2$ satisfies $|l_c(x)|\le|x|/3$ on a common small disk. The sequence $(2\beta)^j l_c^{\circ j}$ converges uniformly there by summing geometric differences. Invert the limit near zero, add $\beta$ and extend by the functional equation. At $c=-2$ this gives $h_{-2}(w)=2\cosh\sqrt w$.

For $r^4\le R\le 2/r$, choose $k$ with $4^k r^2R$ between two small positive constants. On $|u|\le2R$ put
$$
   w=(2\beta)^k h_c^{-1}(\beta-a_*u)
        =-4^k a_*u\left(1+O(r^2(k+R))\right).
$$
By symmetry and (15), using $h_c(w)-h_{-2}(w)=O(r^2)$,
$$
  U(u)=\frac{|\Re\sqrt w|}{2^k r}
      +O\left(\sqrt R\,\min\left(r,\frac{r^2}{|\Re\sqrt w|}\right)\right).
                                                                    \tag{16}
$$
It follows that $|E(u)|\lesssim r\sqrt R$ on these disks, since $\xi=1+O(r^2)$. Below radius $r^4$ use $|E(u)|\lesssim\sqrt{|u|}$ by the zero at the scaled endpoint. At every fixed $u$ off the positive real ray, $E(u)/r\to0$ by (16).

Two estimates near the other pole will be useful. With $d\sigma$ normalized angular measure, for $r\le h\le1/4$,
$$
    \int |E(1+h e^{i\theta})|\,d\sigma
       \lesssim r^2(1+|\log r|)
                  +\frac{r^2}{h}\big(1+\log(h/r)\big).             \tag{17}
$$
Indeed the first term in (16) at $R=1$ differs from $U_0$ by $O(r^2(1+|\log r|))$. Where $h|\sin\theta|>C r$ we have $|\Re\sqrt w|\gtrsim h|\sin\theta|$. Integrate the two bounds in (16).

For $h<r$ we have $|E(1+h e^{i\theta})|\lesssim r(h/r)^\gamma$ for some $\gamma>0$. The bound for $U_0$ is immediate. For $U$, (16) gives a bound $Cr$ on $B(1,4r)$ and $U$ vanishes on the connected scaled filled set containing zero and one. At any $d\le r$ choose a probability on this set with uniform radial projection on $[d/4,d/2]$ about one, by finite approximation and weak compactness. Its potential
$$
          P(z)=\int\log(2d/|z-u|)\,d\nu(u)
$$
is continuous and bounded above by a universal $C_1$ on $B(1,4d)$, since a ball of radius $t$ has mass at most $8t/d$. It is negative on the outer circle and at least $\log(4/3)$ on $B(1,d)$. Off the scaled filled set compare $U$ with $(1-P/C_1)\sup_{B(1,4d)} U$ by the maximum principle. Iterating the resulting fixed contraction gives the claim.

Off the poles $\Delta b_0^2=2/(|u|^2|u-1|^2)$. We obtain
$$
 \int B_c^2\,d\mu-\frac{\pi r}4
   =\frac r{4\pi}\int_{|u-1|<1/4}
                \frac{E(u)\,dA(u)}{|u|^2|u-1|^2}+o(r^2)
   =O(r^2).                                                        \tag{18}
$$
To justify integration by parts against $E$, cut off $b_0^2$ at radii $1/r,2/r$. The omitted cost before the prefactor is $O(r^{3/2})$ by the square-root mass bound and decay $b_0=O(1/|u|)$. Derivatives of this cutoff cost $O(r^2\sqrt r)$ in the integral against $E$ by (16). Inner cutoffs at radius $\varepsilon$ about the poles cost $O_r(\sqrt\varepsilon\log^2\varepsilon)$ using both zeros and §1. Away from the pole at one, (16) gives an integrable majorant for $|E|\Delta b_0^2/r$ on $r^4\le |u|\le 2/r$, and the part below radius $r^4$ costs $O(r)$ after the division by $r$. Dominated convergence removes those terms. The integral at one is $O(r)$ by (17) and the small-radius estimate. Its part at $|u-1|/r$ outside $[\lambda,1/\lambda]$ divided by $r$ has limsup $O(\lambda^\gamma+\lambda(1+|\log\lambda|))$ as $\lambda\downarrow0$.

Together with (13)–(14) this proves the uniform bound in (12), since $r=S2^{-m}(1+O(e))$ by §5.

### 7.3. Resolving a fixed label

Fix $q$. On the core, $P_m=O_q(r^2)$ by the first return estimate [TipPeriods (8)](TipPeriods.md). For bounded $u$ the linearizer gives
$$
   f_c^m(-\beta+a_*u)
          =2\cos(2^m r\sqrt{\xi u})+O_q(mr^2).
$$
Indeed this uses the argument of (16) before taking Green values, now allowing a fixed larger compact. At $u=1$ we know $2^m r\to S$. Since cosine has a simple zero there and $\xi=1+O(r^2)$, we have $2^m r=S+O_q(mr^2)$. Hence
$$
  f_c^m(-\beta+a_*(1+rw))/r\to -S\sin(S)w .
$$
Also $g_c(rz)/r=U(1+z^2/\xi)/2\to|\Im\sqrt{1+z^2}|/2$ locally uniformly. It follows that
$$
  E(1+rw)/r\ \longrightarrow\
          \frac1{2S}\big(|\Im\sqrt{1+S^2 w^2}|-|\Im(Sw)|\big).
$$
Use the tail bounds following (18) and then change variable $z=Sw$. The result is
$$
  \lim \frac{\int B_c^2d\mu-\pi r/4}{r^2}
      =\frac{1}{8\pi S}\int_{\mathbb C}
           \frac{|\Im\sqrt{1+z^2}|-|\Im z|}{|z|^2}\,dA(z)
      =-\frac{\pi}{16S}.                                          \tag{19}
$$
For the last equality, the integral converges absolutely by expansion at zero and infinity. In the first quadrant the radial integral at angle $\theta$ is the imaginary increment of
$$
          \sqrt{1+z^2}-z+\log\frac{z}{1+\sqrt{1+z^2}},
$$
which is $-\theta$. Thus the planar integral is $-4\int_0^{\pi/2}\theta\,d\theta=-\pi^2/2$.

The off-diagonal terms in (13) are $o_q(r^2)$ in sum. By the estimates after (14) we need only the range $m-L\le j\le m+L$, up to limsup cost $O_q(2^{-L})$ after division by $r^2$. Fix an offset $j-m$. The targets tend to $2\cos(2^{j-m-1}S)$ and two. For any target $y$ with nonzero limit,
$$
                  \int B_c(z)\log|z-y|\,d\mu(z)=o(r).
$$
Subtract $\log|y|$ and use the uniform smallness of the resulting difference near zero with (14), then use $B_c=O(r^2)$ outside a fixed neighborhood of zero.

The sole exceptional target is $P_m$ at $j=m+1$. Reflection symmetry and the change of variable $u=(f_c(z)+\beta)/a_*$ give
$$
 \begin{aligned}
   \frac1r\int B_c(z)\log|z-P_m|\,d\mu(z)
    &=\frac14\int b_0(u)\log|u-1-P_m^2/a_*|\,\frac{\Delta U}{2\pi}\\
    &\longrightarrow
      \frac1{8\pi}\int_0^\infty b_0(x)\log|x-1|\frac{dx}{\sqrt x}=0 .
 \end{aligned}
$$
The discarded constant $\log r$ integrates to zero against $B_c$. For passage to the limit use (16), $P_m^2/a_*\to0$, the uniform square-root mass bound to truncate the logarithms at their poles and the summable annular majorant from $O(\log|u|/|u|)$ at infinity. To compute the last integral write $\log|x-1|=b_0(x)+\log x$. The square gives $2\pi^2$ by §7.2. For the other term differentiate
$$
      \int_0^\infty b_0(x)x^{s-1}dx=\frac{\pi\cot(\pi s)}s
                    \qquad(0<s<1)
$$
at $s=1/2$ to get $-2\pi^2$. The identity follows by splitting at one, expanding $\log(1-x)$ or $\log(1-1/x)$ on each side and using the partial fractions of cotangent. Now let $L\to\infty$ to finish the off-diagonal estimate.

Combining (19) and (13) gives $v=\pi r/4-\pi r^2/(16S)+o_q(r^2)$. Inserting $2^m r=S+O_q(mr^2)$ proves (12).


## 8. A vertical limit and an exact mean square

The sizes of $I(s)$ high up in a vertical strip can be calculated even though the initial integral is divergent there. For sufficiently small $\eta>0$ write
$$
              \mathcal S=\{s:8<\Re s<8+\eta\},\qquad 0<\eta<1.
$$
For $s\in\mathcal S$, $|\omega|=1$ and $u>0$ define
$$
   K(s,\omega,u)=\sum_{\ell\in\mathbb Z}
            (\omega 2^{s-8})^\ell
               \left(\exp(\mathrm i u 2^{-\ell}/4)-1\right).
$$
Both tails are locally uniformly absolutely convergent. For $t>0$, $u=t/2^N\in[1,2]$, as $N\to\infty$ we get
$$
 \boxed{\displaystyle
  2^{-N(s+\mathrm i t-8)} I(s+\mathrm i t)
   = a T_0^2 \alpha^{-s-\mathrm i t}
       \prod_{p\text{ odd prime}}(1-p^{4-s-\mathrm i t})^{-1}
               K(s,2^{\mathrm i t},u)+o(1) .}                     \tag{20}
$$
The error is uniform in $u$ and locally uniform in $s$. Thus one can also differentiate the normalized formula any fixed number of times in $s$.

### 8.1. Summing the phase changes

The center contribution to $I(s+\mathrm i t)$ is bounded on each closed substrip separated from the edges. Indeed on $0<v<y_0$ in the center disk use the convergent density of §3, subtracting finitely many powers and integrating each explicitly. The rest of that disk is bounded away from zero variance.

At the tip let $z=s+\mathrm i t$. First replace $v$ on every core by the reference value $v_0=\alpha q 2^{-m}$. After the replacement we have a bounded meromorphic contribution on the indicated substrips. To check this, recall the estimates underlying (9). For the $n$th annulus the ordinary areas of its cores differ in sum of absolute errors from
$$
               a T_0^2 q^4 2^{-8(n+j(q))}
$$
by $O(2^{-(8+\eta_0)n})$ for some $\eta_0>0$, counting missing cores as zero. The remaining area is of that order too. Indeed multiply the estimates in §5 by the fourth power of $\delta$, frozen on each core up to relative error $O(2^{-n})$. Both $v$ and $v_0$ are comparable to $2^{-n}$ on the respective sets by (7) and the shell choice. Thus the omitted and error integrals converge absolutely if $\eta<\eta_0$, with bounds independent of the imaginary part. The reference sum is a geometric series in $2^{z-8}$ continued from $\Re z<8$. Its first-shell coefficient is uniformly bounded in this range by the summable $q^{-4}$ bound.

It remains to add back $v^{-z}-v_0^{-z}$ on the cores. Initially this is an ordinary subtraction to the left of eight. It converges locally normally across the line by the uniform bound in (12), since
$$
        |(v/v_0)^{-z}-1|\lesssim\min(1,|z|2^{-n}).
$$
After the normalization in (20), the bound for the entire shell is
$$
       C\,2^{(\Re s-8)(n-N)}\min(1,2^{N-n}).
$$
This is summable in $n-N$ uniformly on compact substrips. At fixed $n-N$ we can also truncate the labels uniformly by the mass estimate above.

For a fixed retained pair $n-N,q$, write $\ell=n-N+j(q)$. Formula (12) now gives
$$
            (v/v_0)^{-z}-1
                    =\exp(\mathrm i u2^{-\ell}/4)-1+o(1)
$$
uniformly. The corresponding normalized reference weight is
$$
       aT_0^2 \alpha^{-z} q^{4-z} 2^{(z-8)\ell}.
$$
For each $q$ the index $\ell$ exhausts the integers as the shell window increases. Factoring the absolutely convergent sums and taking the Euler product proves (20).

### 8.2. Averaging high imaginary arguments

Fix $0<d<\eta$, $x=8+d$. The resulting exact quadratic statistic is
$$
 \boxed{\displaystyle
 \begin{aligned}
 \lim_{Y\to\infty}\frac1{\log Y}
     \int_1^Y \frac{|I(x+\mathrm i t)|^2}{t^{1+2d}}\,dt
     &=a^2 T_0^4\alpha^{-2x}
            (1-2^{8-2x})\zeta(2x-8)\\
     &\qquad{}\cdot
       \frac{\pi 4^{-2d}}{\log 2\,\Gamma(1+2d)\sin(\pi d)} .
 \end{aligned}}                                                    \tag{21}
$$
Indeed on a dyadic interval put $t=2^N u$ in (20), expanding the odd prime product as a sum over odd $q$. Each pair $(\ell,q)$ has frequency $\log(2^\ell/q)$, and these are all distinct. The common factor $\alpha^{-\mathrm i t}$ disappears under the squared modulus. All mixed terms vanish on integration in $u\in[1,2]$ in the limit by the Riemann–Lebesgue lemma and uniform absolute convergence. The $q$ diagonal gives the displayed zeta factor. In the other diagonal unfold the intervals with $y=u2^{-\ell}$.
 The required integral is
$$
   \int_0^\infty |e^{\mathrm i y/4}-1|^2\frac{dy}{y^{1+2d}}
    =\frac{2\cdot 4^{-2d}}{\Gamma(1+2d)}
                         \int_0^\infty\frac{v^{2d-1}}{1+v^2}\,dv ,
$$
by inserting the gamma integral for $y^{-1-2d}$ and using Tonelli. The beta integral gives (21) after averaging the dyadic intervals. The final incomplete interval has bounded cost before division by $\log Y$.

The mean square measures the **square** of the area amplitude. At a fixed offset $n-N$, (12) gives a single phase throughout the core, so all the area inside that core was summed before taking the square. Replacing this by the integral of the squared area indicator would give a linear dependence on $a$. That interchange would need another argument.

## 9. Testing equations in the Mellin variable

The same calculation tests a proposed way of finding the missing residue. Consider the field
$$
          \mathcal K=\mathbb C\big(s,\exp(\lambda s):\lambda\in\mathbb C\big)
$$
where each expression uses finitely many exponentials.

**Claim.** For distinct shifts $b_1,\ldots,b_h\in\mathbb C$ with $\max\Re b_i-\min\Re b_i<\eta$, the functions $I(s+b_i)$ and all their derivatives are algebraically independent over $\mathcal K$. In particular this applies to arbitrary finite sets of vertical translations. The statement is on a common half-plane of meromorphic continuation.

### 9.1. Choosing phases

Suppose there were a polynomial relation. After clearing denominators write it as
$$
   \sum_{\lambda,j,\mathbf d}
        e^{\lambda s}s^j Q_{\lambda,j,\mathbf d}(\mathbf X)=0,
       \qquad X_{i,r}=I^{(r)}(s+b_i),\quad 0\le r\le R.             \tag{22}
$$
Combine like terms, omitting zero polynomials. Each $Q$ has constant coefficients and is separately homogeneous of degree $d_i$ in the list for shift $i$. We may take a nonempty list because exponential polynomials with distinct exponents are linearly independent over the polynomials, for instance by applying powers of $\partial_s-\lambda$.

We take $s=x+\mathrm i t_N$ with $x$ real and all $x+b_i\in\mathcal S$. Choose $2^N\le t_N\le 2^N+2^{N/2}$, so $u\to1$. We can require
$$
      2^{\mathrm i t_N}\to1,\qquad \alpha^{-\mathrm i t_N}\to1,\qquad
      e^{\mathrm i t_N\Re\lambda}\to1,
      \qquad p^{-\mathrm i t_N}\to g_p
$$
with arbitrary unit $g_p$ outside a fixed finite list of odd primes and $g_p=1$ on that list. Indeed the logarithms of primes are rationally independent. Intersect their rational span with the finite dimensional rational span of $\log 2,\log\alpha,\Re\lambda$. A basis of the intersection involves only finitely many prime logs. Excluding those leaves all other prime logs independent modulo the finite span enlarged by the excluded logs. Use a basis for that enlarged span divided by a common denominator for the specified finite frequencies. Every finite list of these basis frequencies and free prime logs gives a dense torus flow on intervals of growing length uniformly in the initial time. Each nonconstant character has mean tending to zero, so this follows by approximation with trigonometric polynomials. Now use diagonal selection.

Consequently the holomorphic functions
$$
    F_N(s)=2^{-N(s+\mathrm i t_N-8)} I(s+\mathrm i t_N)
$$
converge locally uniformly on $\mathcal S$, with all derivatives, to
$$
    F(s)=aT_0^2\alpha^{-s}K(s,1,1)
                 \prod_{p\ {\rm odd\ prime}}(1-g_p p^{4-s})^{-1}.  \tag{23}
$$

### 9.2. Keeping a nonzero polynomial

Under translation by $\mathrm i t_N$, at the point $x$ each input in (22) equals
$$
    2^{N(x+b_i+\mathrm i t_N-8)}
       \sum_{l=0}^r\binom rl (N\log2)^{r-l} F_N^{(l)}(x+b_i).
$$
Treat the sums here as a triangular change of formal variables with parameter $N$. It is invertible even at $N=0$. For each $Q$ let $h_Q$ be its resulting degree in $N$, and $Q^*$ its nonzero leading coefficient polynomial. It still has the same separate degrees $\mathbf d$.

Retain the terms with largest triple in lexicographic order
$$
         \left(-\Im\lambda,\
                j+\sum_i d_i(x+\Re b_i-8),\
                h_Q\right).
$$
Avoid the finitely many intersections between distinct affine functions in the second slot. Then all retained terms have the same total degree $d_*=\sum d_i$ by equality of slopes. Divide (22) by the common growth factor
$$
       e^{-t_N\Im\lambda}
       2^{N(j+\sum_i d_i(x+\Re b_i-8))} N^{h_Q}
       2^{\mathrm i t_N N d_*}.
$$
All lower terms tend to zero. Take a fixed subsequence of $N$ along which $2^{\mathrm i N\Im b_i}$ tend to unit numbers $\rho_i$. The phase choice works along this subsequence for every choice of the $g_p$. Thus we get a polynomial vanishing on the lists of derivatives of (23) at $x+b_i$, for every choice of the free phases. The polynomial is
$$
        \sum_{\rm retained}
           e^{\lambda x}\mathrm i^j\left(\prod_i \rho_i^{d_i}\right)Q^*.
$$
It is nonzero for generic $x$ in an open interval where the selection is fixed. Indeed different $\mathbf d$ give disjoint monomials, and at fixed $\mathbf d$ the index $j$ is fixed. The distinct exponentials in $x$ are linearly independent. Choose such an $x$ also avoiding zeros of $K(x+b_i,1,1)$, possible because $K(s,1,1)$ has strictly negative real part for real $s$ in the strip.

### 9.3. Independent jets from odd primes

Choose $h(R+1)$ free odd primes. We may require at each chosen $p$ that $c_{i,p}=p^{4-x-b_i}$ be distinct in $i$. Each pair with equal real part excludes at most one prime by irrationality of the ratio of logarithms of different primes. Set the remaining phases to one. The polynomial identity extends from the torus to the open polydisk in the selected phase variables, by the identity theorem in each variable. Each product is holomorphic on a neighborhood of the closed polydisk.

The map from those variables to the derivatives of (23) has full rank somewhere in the polydisk. To check rank use derivatives of local logarithms of $F$ instead of those of $F$, an invertible local change since the values are nonzero. The column for one prime, at $g_p=z$, has entries
$$
   \left.
   \partial_s^r\left(\frac{p^{4-s}}{1-zp^{4-s}}\right)
   \right|_{s=x+b_i},
          \qquad 1\le i\le h,\quad 0\le r\le R .
$$
For fixed $i$ the sole pole in $z$ is at $1/c_{i,p}$ and the orders are $1,\ldots,R+1$, with nonzero leading coefficients. Hence these rational functions are linearly independent. The column spans the whole space as $z$ varies in the disk. Choose the columns successively outside the spans of their predecessors. The inverse function theorem now gives an open image, contradicting the nonzero polynomial obtained in §9.2.

This proves the claim. It rules out polynomial differential equations of the specified kind as a way to obtain the missing residue. Neither this claim nor the mean square excludes a finite expression for the single value $I(0)$.
