# Extending a radial polynomial on two residue classes

Informal proof for review, 29 December 2026. This is the analytic estimate for the approximation on successive systems of rays. It is useful to give the construction with the two congruence classes visible because replacing them by one class changes the leading exponent.

Let $M\ge2$ be an integer. Unless indicated the constants below are absolute. Let $d\ge4$ be a power of two and $0<k<d/2$ odd. Take real $L,U$ with $U\ge4L$ and $L/d\ge C_0 M^6$ for a sufficiently large absolute constant $C_0$. Use the set
$$
             \Lambda=\{\lambda\in\mathbb N:
                L\le\lambda\le U,\quad\lambda\equiv\pm k\bmod d\}.
$$
In the ordered set $\Lambda$ mark every $M$th entry. Also mark the entire first interval $[L,2L]$. Define
$$
 \begin{aligned}
   F(z)&=\prod_{\lambda\ {\rm marked}}\frac{\lambda}{\lambda+z}
            \prod_{\lambda\ {\rm unmarked}}\frac{\lambda-z}{\lambda+z},
   &\tau&=-F'(0).
 \end{aligned}
$$
The number of entries in any subinterval of $[L,U]$ differs from twice its length divided by $d$ by an absolute constant. Outside the first interval the marked entries have proportion $1/M$ with additive counting error bounded by one. Summation by parts gives
$$
 \boxed{\displaystyle
       \tau=\frac{4-2/M}{d}\log(U/L)-\frac{2-2/M}{d}\log 2+O(1/L).}                      \tag{1}
$$

Let $f(y)=\sum_{\lambda\in\Lambda}b_\lambda e^{-\lambda y}$ where $b_\lambda$ are the residues of $F$ at $-\lambda$. Thus $F$ is its Laplace transform on $\Re z>-L$. For $|n|<L$, including complex indices, write
$$
       H_n(y)=\frac1{F(-n)}\int_0^y e^{nt}f(t)\,dt .
$$
In particular
$$
 e^{-ny}H_n(y)=e^{-ny}
            -\sum_{\lambda\in\Lambda}
                 \frac{b_\lambda}{(\lambda-n)F(-n)}e^{-\lambda y}.
                                                                  \tag{2}
$$
The coefficients in this identity are real for real $n$. We will use it also for a fixed negative index. The aim is to alter a sum of low powers by adding high powers, exploiting the two estimates $H_n\approx0$ before time $\tau$ and $H_n\approx1$ after time $\tau$.

## 1. Bounds for the rational function

Write $K(z)=e^{\tau z}F(z)$. For $|z|\le L/2$ the power series of the logarithms and $\sum_{\Lambda}\lambda^{-2}\le C/(dL)$ give
$$
                 |\log K(z)|\le C |z|^2/(dL)                     \tag{3}
$$
with the logarithm zero at zero. For real $\sigma,\omega$ with $|\sigma|\le c_0 L/M$ and $c_0>0$ sufficiently small we have
$$
 |K(\sigma+i\omega)|
   \le C\exp\left(\frac{C\sigma^2}{dL}
           -\frac{c}{d} B(\omega)\right),\qquad
 B(\omega)=
 \begin{cases}
    |\omega|^2/L,&|\omega|\le L,\\
    |\omega|/M,&L<|\omega|\le 2U,\\
    (U/M)(1+\log(|\omega|/(2U))),&|\omega|>2U.
 \end{cases}                                                     \tag{4}
$$
The constants $c,C$ may change between bounds.

Indeed the absolute value of a marked factor divided by its value at $\sigma$ is $(1+\omega^2/(\lambda+\sigma)^2)^{-1/2}$. For $|\omega|\le L$, use all the entries between $L$ and $2L$. For $L<|\omega|\le 2U$ use the marked entries between $b$ and $2b$, with $b=\max(L,|\omega|/4)$. For $|\omega|>2U$ use those between $U/2$ and $U$. Each selected interval of length $b$ in the last two cases has at least $c b/(dM)$ marked entries. This gives the negative exponent in (4) for the marked factors. For an unmarked factor the logarithm of this absolute ratio is at most
$$
             C\frac{|\sigma|}{\lambda}
                      \frac{\omega^2}{\lambda^2+\omega^2},
$$
by differentiating $\log(1+\omega^2/x^2)$ for $x$ between $\lambda-\sigma$ and $\lambda+\sigma$. The sum is at most $C|\sigma|\log(1+\omega^2/L^2)/d$, by comparison with the decreasing integral and the first term of each progression. This is absorbed into half the marked gain for $|\sigma|\le c_0 L/M$. Use (3) at $\sigma$ to finish.

## 2. Concentration of the exponential sum

For $y\ge0$ one has
$$
 |f(y)|\le C\sqrt{dL}\,
       \exp\left(-c\min(dL(y-\tau)^2,L|y-\tau|/M)\right).            \tag{5}
$$
In detail, on the vertical line $\Re z=\sigma$ we integrate $e^{zy}F(z)$ with measure $dz/(2\pi i)$. The result is $f(y)$ by Fourier inversion, or by residues. Indeed $F$ is proper of relative degree the number of marked entries, which is at least two. The continuous extension of $f$ by zero to $y<0$ is valid since $\sum b_\lambda=0$. The integral of the last exponential factor of (4) over $\omega$ is $O(\sqrt{dL})$, by its Gaussian, exponential and power tails, since $dM\le\sqrt{dL}$. Thus the bound before optimization is
$$
       C\sqrt{dL}\exp(\sigma(y-\tau)+C\sigma^2/(dL)).
$$
Take $\sigma$ of sign opposite to $y-\tau$ and magnitude a sufficiently small constant times $\min(dL|y-\tau|,L/M)$.

We will need a bound at complex arguments a short distance from the real line. There are constants $B_0>1$, $b_0,c_1>0$ such that
$$
 \begin{split}
   \Re y\ge B_0/d,\quad |\Im y|\le b_0/(Md),\quad
             \tau-\Re y\ge B_0/d
   \quad\Longrightarrow\quad
     |f(y)|\le C\sqrt{dL}\exp(-c_1 L(\tau-\Re y)/M).                 \tag{6}
 \end{split}
$$
Here is the extra contour argument. Fix $\sigma=c_0 L/(2M)$, and on $|\omega|>2U$ replace the two tails of the line by
$$
              z=\sigma-(|\omega|-2U)+i\omega .
$$
There are no poles crossed. For real $y>0$ the deformation follows by closing horizontally at large heights, where $F(z)=O_{L,U,d}(|z|^{-2})$ and the real part of $z$ is bounded above. It extends to $\Re y>|\Im y|$ by holomorphy and the exponential decay on the new tails.

On the horizontal segment at height $|\omega|\ge2U$ the logarithmic derivative of $F$ is bounded by $2\#\Lambda/|\omega|\le C/d$. Thus moving the real part to the left by $|\omega|-2U$ increases the bound for $|F|$ by at most $\exp(C(|\omega|-2U)/d)$. This is absorbed by the gain in $\Re y$ on these tails, even allowing $|\Im y|(|\omega|-2U)$ in the exponent. The remaining $2U|\Im y|$ is absorbed by part of (4) for $b_0$ sufficiently small. On $L\le|\omega|\le2U$ absorb $|\omega| b_0/(Md)$ the same way. For $|\omega|<L$ use
$$
       |\omega|b_0/(Md)\le c\omega^2/(2dL)+C b_0^2 L/(M^2d) .
$$
Overall there remains a factor at most $\exp(C L/(M^2d))$ multiplying $C\sqrt{dL}\exp(\sigma(\Re y-\tau))$. Taking $B_0$ large proves (6). Marking entries at spacing $M$ through the whole range up to $U$ is useful precisely here.

## 3. The change to a single low power

There are constants $a,b,c>0$, $B>1$ such that the following bounds hold. For real $y\ge0$ and complex $|n|\le a L/M$,
$$
      |H_n(y)|+(dL)^{-1/2}|H_n'(y)|
              \le C\exp(C|n|^2/(dL)).                             \tag{7}
$$
For real $|n|\le aL/M$ we have
$$
 \begin{aligned}
 (|H_n(y)-1|+(dL)^{-1/2}|H_n'(y)|)\,e^{|n|(y-\tau)}
       &\le C e^{-c L(y-\tau)/M}
            && (y\ge\tau+B/d,\ y\text{ real}),\\
 (|H_n(y)|+(dL)^{-1/2}|H_n'(y)|)\,e^{|n|(\tau-\Re y)}
       &\le C e^{-c L(\tau-\Re y)/M}
            &&(0\le\Re y\le\tau-B/d).
 \end{aligned}                                                    \tag{8}
$$
In the second estimate take $y$ real, or allow $|\Im y|\le b/(Md)$ if also $\Re y\ge B/d$.

Indeed $(F(-n))^{-1}=\exp(-\tau n)/K(-n)$. The Gaussian part of (5) absorbs $e^{|n||t-\tau|}$ at cost $\exp(C|n|^2/(dL))$ and the exponential part absorbs it for small $a$. Integrate to get (7) using (3), or evaluate the integrand for the derivative. For (8) integrate over $[0,y]$ before $\tau$, and use $1-H_n(y)$ as the analogous integral over $[y,\infty)$ after $\tau$. Absorb the two linear factors in $|n|$ in the tail bound, and then $C|n|^2/(dL)$ by the size of the gap $B/d$. For complex $y$ add the vertical segment from $\Re y$, using (6). Its additional factor $O(\sqrt{L/d})$ is absorbed by reducing $c$ in (8), since $L/d\ge C_0 M^6$. These estimates justify all the single-power claims without a positivity assumption on $f$.

## 4. Keeping cancellations during the change

Suppose that at a real number $y\ge0$ an exponential polynomial
$$
                 h(t)=\sum_{|n|\le D} a_n e^{-nt}
$$
with integer indices has
$$
  \sup_{|t-y|\le\gamma/(Md)}|h(t)|\le\epsilon,
     \qquad \sum_n |a_n| e^{-ny}\le e^{C_*D/d} ,                    \tag{9}
$$
where $\gamma,C_*>0$ are fixed. Take $L=K_0 M^4 D$ for a sufficiently large constant $K_0$ depending only on $\gamma,C_*$. Assume $D/d\ge C_0 M^2$. Write
$$
                      h^+(t)=\sum_n a_n e^{-nt}H_n(t).
$$
We claim
$$
       |h^+(y)|+(dL)^{-1/2}|(h^+)'(y)|
                       \le C\epsilon+C e^{-cL/(M^2d)}.                 \tag{10}
$$
This is why we require a short **complex** neighborhood for the input. Merely estimating individual coefficient moduli throughout would lose cancellations in $h$.

For a proof expand either multiplier $H_n(y)$ or $(H_n'(y)-nH_n(y))/\sqrt{dL}$ as $\sum_{l\ge0}m_l n^l$. Both satisfy (7) as bounds on the absolute value after increasing the exponential constant. For $1\le l\le J=\lfloor\kappa L/(M^2d)\rfloor$ Cauchy's estimate on $|n|=\sqrt{l d L}$ gives
$$
              |m_l|\le C\left(\frac{C}{\sqrt{l d L}}\right)^l .
$$
Here $\kappa$ is small enough that the radii are allowed. Using $\sum a_n e^{-ny}n^l=(-1)^l h^{(l)}(y)$ and (9), the terms through $J$ contribute at most
$$
               C\epsilon\left(1+\sum_{l=1}^J
                         (CM\sqrt{ld/L}/\gamma)^l\right)\le C'\epsilon
$$
by further decreasing $\kappa$. For the tail take a single Cauchy radius $\sqrt{\kappa}\,L/M$. Its contribution is at most
$$
         C\exp(C_* D/d+C\kappa L/(M^2d))
                       \sum_{l>J}(K_0 M^3\sqrt{\kappa})^{-l}.
$$
Once $\kappa$ is fixed we may take $K_0$ sufficiently large so that this is $O(e^{-cL/(M^2d)})$. This proves (10).

The two classes occur because $\sin(2\pi n l/d)$ agrees with $\pm\sin(2\pi k l/d)$ on the integers $l$ for $n\equiv\pm k\bmod d$. Hence the new powers in (2) can be used with the appropriate signs in a single polynomial that meets all these angular equations together.

## 5. Absolute coefficients after the change

We will also need a bound without any cancellation. Each residue has
$$
             |b_\lambda|\le C\lambda^3
                       \exp(\tau\lambda+C\lambda/d).                \tag{11}
$$
To check it, the factor carrying the pole has residue of absolute value at most $2\lambda$. For factors with other indices $m<2\lambda$ use $(m+\lambda)/|m-\lambda|$. Along the progression of $\lambda$ the distances on either side are $d,2d,\ldots$ and the product on each side is bounded by $e^{3\lambda/d}$ by the exponential series. For the other progression first omit the nearest index on each side at cost at most $(3\lambda)^2$ and then use the same argument. For $m\ge2\lambda$ the logarithm of a factor at $-\lambda$ is bounded above by $\alpha_m\lambda/m+C\lambda^2/m^2$, where $\alpha_m=1$ on the marked set and $2$ otherwise. The first terms sum to at most $\tau\lambda$ and the errors cost $O(\lambda/d)$ by integral comparison since $\lambda\ge L\ge d$. This proves (11).

Consider the powers added by (2) in $e^{ns}H_n(T-s)-e^{ns}$. For real $|n|\le a L/M$, by increasing $B$ in (8) we have
$$
  \sum_{\lambda\in\Lambda}
        (1+\lambda)\left|\frac{b_\lambda e^{(n-\lambda)T}}
                     {(\lambda-n)F(-n)}\right| e^{\lambda s}
  \le C (1+U)^5 e^{n(T-\tau)} e^{-c L/d}
                \qquad(s\le T-\tau-B/d,\ s\text{ real}).          \tag{12}
$$
Indeed (3) and (11) leave the exponent $n(T-\tau)-\lambda (T-\tau-s)+C\lambda/d+C n^2/(dL)$. The negative term absorbs both errors for sufficiently large $B$.
