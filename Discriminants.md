# Recovering area from the ordinary discriminants

Informal proof for review, December 28, 2026. Let $f_c(Y)=Y^2+c$, $M$ the Mandelbrot set, $dm=dA/\pi$ and $a=m(M)$. We use only the discriminants of the fixed point polynomials as input to the final root sum. Define
$$
 \Delta_n(c)=\operatorname{Disc}_Y(f_c^n(Y)-Y),\qquad
 d_n=n2^{n-1},\qquad
 J(P)=\sum_{P(\alpha)=0}|\alpha|^2,\qquad H_n=J(\Delta_n)/n .
$$
Use multiplicities throughout. For each fixed point $y$ of $f_c^n$ put $v_y=(f_c^n)'(y)$. The discriminant is an integer polynomial of degree $d_n$ with leading coefficient of absolute value $4^{d_n}$. Write $g_c$ for the dynamical escape potential and put $G(c)=g_c(c)$ for the escape potential with $G(c)\sim\log|c|$, and let $E$ be the second moment of harmonic probability on $M$ from infinity. Then
$$
 \boxed{\displaystyle
     \frac1N\sum_{n=1}^N\left(H_n-2^{n-1}E\right)\longrightarrow
                                     -2a\log 2.}                  \tag{1}
$$
In particular
$$
 \boxed{\displaystyle
      a=\lim_{N\to\infty}\frac{H_{N+1}-\sum_{n=1}^N H_n}{2N\log2}.} \tag{2}
$$
One can even avoid the varying $1/n$ weights. For $N\ge4$ set
$$
     P_N=\Delta_N^3,\qquad
     Q_N=\Delta_1^4\,\Delta_{N+1}\prod_{3\le n<N}\Delta_n.
$$
These have exactly the same degree and absolute leading coefficient. On any fixed parameter disk and for $1\le q<\infty$,
$$
 \boxed{\displaystyle
   \frac{2}{N^2}\log|P_N/Q_N|\longrightarrow(\log2)\,\mathbf1_M
           \quad\text{in }L^q,\qquad
     a=\lim_{N\to\infty}\frac{J(P_N)-J(Q_N)}{N^2\log 2}.}          \tag{3}
$$
Thus the linear correction in the logarithm of the full neutral discriminant is an unweighted area statistic. The dynamical quantity removed in (1) is the integrated attracting Lyapunov exponent. It cancels before one needs to compute it. The following proof also gives an additional logarithmic correction at each fixed hyperbolic parameter. The limiting area has no finite evaluation here.

## 1. Separating the two dynamical terms

Take a disk $B$ containing $M$ in its interior. Write $x_n=f_c^n(0)$ and put $L(c)=\log^-|\lambda|/p$ on an attracting component of period $p$ and multiplier $\lambda$, zero elsewhere. Here $\log^-t=\max(0,-\log t)$. By the [common multiplier chart bound](PeriodTrace.md) and $\sum_b |g_b'(0)|^2<\infty$ for the inverse multiplier charts $g_b$, $L$ has every finite moment. We discard the centers, the finite collision sets at all iterates and the exceptional null set.

As a polynomial identity,
$$
       \prod_{f_c^n(y)=y}(f_c^n)'(y)=2^{n2^n}x_n^n .
$$
Indeed the iterate permutes these roots generically and their product is $x_n$. Consequently
$$
 W_n:=\frac1n\log|\Delta_n/4^{d_n}|-2^{n-1}G
      =\underbrace{\log|x_n|-2^{n-1}G}_{A_n}
       +\underbrace{\frac1n\sum_{f_c^n(y)=y}\log|1-v_y^{-1}|}_{B_n},
       \qquad v_y=(f_c^n)'(y).                                   \tag{4}
$$
At infinity each multiplier grows in modulus, so this also verifies the degree and leading coefficient.

First,
$$
   \frac1N\sum_{n\le N} A_n
             \longrightarrow-(\log2)\mathbf1_M-L
                       \qquad\text{in every finite }L^q(B).       \tag{5}
$$
On a noncenter attracting component the orbit approaches its cycle by phases, so the assertion is the product rule for its multiplier. In the escaping locus $A_n\to0$ by the normalization of $G_c$ at infinity. Here and below we use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) for the remaining parameters.

To dominate the averages, the telescoping estimate
$|\log^+|x_n|-2^{n-1}G|\le C_B$ is uniform, by boundedness of
$\log^+|f_c(z)|-2\log^+|z|$ on $B\times\mathbb C$. Let $m$ be the last time $\le N$ with $|x_m|\le1$. If none exists there is nothing to bound. Otherwise every $|x_j|$ for $1\le j\le m$ is at most a fixed escape radius $R_B$. Take $\theta=e^{-L}$. Every period-$j$ return has multiplier modulus at least $\theta^j$ by uniqueness of the attracting cycle. Apply the existing spatial derivative bound [OrbitPower.rate_return](MandelbrotArea/OrbitPowerReturn.lean) with its first-visit parameter equal to one, where that visit hypothesis is empty. It gives
$$
       \prod_{j=1}^m |2x_j|=|(f_c^m)'(c)|\ge\theta^m/(256m^3).
$$
This is the same adjusted-speed normalization as in [OrbitMinimum §2](OrbitMinimum.md). Therefore
$$
 \sum_{j\le N}\log^-|x_j|
  =\sum_{j\le m}\log^-|x_j|
  \le m\log(2R_B)+mL+\log(256m^3).
$$
This proves the required domination and (5).

## 2. The mean multiplier correction

The other half of the cancellation is
$$
        \frac1N\sum_{n\le N} B_n\longrightarrow L
                      \qquad\text{in every finite }L^q(B).        \tag{6}
$$
For an attractor with $p\mid n$ write $l=n/p$. Its contribution is
$$
        \log^-|\lambda|+\frac1l\log|1-\lambda^l|.
$$
The first term, restricted to $p\mid n$, has average tending to $L$ and bounded by $L$. The second, even summed absolutely over all $l$, is controlled by the following majorant at $t=|\lambda|$.
$$
 \sum_{l,h\ge1}\frac{t^{lh}}{lh}
          \le \left(\sum_{l\ge1}t^{l/2}/l\right)^2
          =\log^2(1-\sqrt t),\qquad 0<t<1 ,
$$
since $lh\ge(l+h)/2$. This square logarithm has all finite moments under the multiplier chart estimate.

For the repellers write
$Q_{n,h}=n^{-1}\sum_{y\ {\rm repelling},\,f_c^n(y)=y}v_y^{-h}$.
With $\omega_L(n)=(1-n/L)_+$, at each $n$ their contribution is $-\sum_{h\ge1}\Re Q_{n,h}/h$. For $h\le5$ use [OrbitOrders (5)](OrbitOrders.md) with cutoff $2N$ and $q\ge2$. The indicator terms there have size $O(\log(2N))$ even pointwise. Parseval in the phase, followed by the triangle inequality in $L^{q/2}(B)$ and $\omega_{2N}\ge1/2$ up to $N$, gives
$$
 \left\|\left(\sum_{n\le N}|Q_{n,h}|^2\right)^{1/2}\right\|_q
                 \le C_q\log(2N).
$$
Only a real-part phase estimate is needed, because the frequencies are positive. Thus the Cesàro mean of the absolute errors from these five powers has $L^q$ norm $O_q(N^{-1/2}\log(2N))$.

For $h\ge6$ split at $1<\rho$ inside the common collar. A strong cycle with $|\mu|\ge\rho$ contributes at most $C_\rho|\mu|^{-6}$ over all $(h,l)$ with $h\ge6,l\ge1$, by the same power expansion with the $1/(hl)$ factor. By [CyclePacking (3)](CyclePacking.md) the $L^q$ norm of this cost up to period $N$ is $O_q(\log(2N))$ on summing dyadic bands. A weak repeller $1<|\mu|<\rho$ costs at most $C\log^2(1-|\mu|^{-1/2})$ by the preceding square-log bound. Summed over all weak cycles this belongs to every finite parameter $L^q$ by [Periods (10)](Periods.md). Briefly, pull back a nonnegative test function to the multiplier disk, use the common normalized derivative and valence bounds, then apply maximal-function duality on the disjoint Koebe disks. The square logarithm belongs to every finite multiplier $L^r$. This proves (6) first for $q\ge2$ and hence for all finite $q\ge1$.

## 3. Equal degrees and root moduli

Equations (5)–(6) prove convergence of the ordinary prefix averages of $W_n$ to $-(\log2)\mathbf1_M$ in every such norm. By subtracting consecutive prefix sums one gets $W_N=o_{L^q}(N)$, and by partial summation
$$
      \sum_{n\le N} nW_n
           =-\tfrac12 N^2(\log2)\mathbf1_M+o_{L^q}(N^2).
$$
The degree sequence $d_n$ satisfies $d_{n+1}-4d_n+4d_{n-1}=0$. Summing this recurrence for $2\le n\le N$ proves the degree match in (3), including the absent $\Delta_2$ factor. The $G$ terms and leading coefficients cancel. Thus
$$
   \log|P_N/Q_N|=3N W_N-(N+1)W_{N+1}
                    -4W_1-\sum_{3\le n<N} n W_n .
$$
This proves the function assertion in (3).

All roots of the discriminants belong to $M$. On a centered disk large enough, the parameter integral of $\log|c-\alpha|$ is a constant plus $|\alpha|^2/2$ for $\alpha$ in the disk. Also $G$ is the logarithmic potential of harmonic probability, with zero capacity constant in this normalization. Hence
$$
          2\int_B W_n\,dm=H_n-2^{n-1}E
$$
on choosing $B$ centered. This proves (1). Its ordinary prefix asymptotic implies $H_{N+1}-2^N E=o(N)$ and hence (2). Integrating the product assertion gives the final equality in (3).


## 4. A second correction at a fixed parameter

In the escape locus $\sum |W_n|<\infty$. At a fixed attracting parameter,
$$
           \sum_{n\le N} W_n=-N\log 2-\log N+O_c(1).
                                                                    \tag{7}
$$
The pointwise remainder is even a periodic function of $N$ plus a term tending to zero. The argument gives no uniform integrable majorant for that remainder.

To see this first work off the centers. The inverse squares of the derivatives at repelling fixed points of all iterates are summable by [OrbitOrders (11)](OrbitOrders.md). Thus up to an error absolutely summable over $n$, their contribution to $B_n$ is
$$
      -\frac1n\Re\sum_{y\ {\rm repelling},\ f^n(y)=y}
                          \frac{1}{v_y-1}.
$$
This follows by expansion at infinity and treating finitely many small multipliers separately. By the fixed point formula this is zero for escaping parameters, and for attracting parameters it is
$-\mathbf1_{p\mid n}\,(p/n)$ up to another absolutely summable error. Indeed when $n=pl$ the removed attracting cycle contributes $p/(\lambda^l-1)$ before multiplication by $-1/n$.

In the escape locus the $A_n$ are absolutely summable as well by the Laurent expansion of the dynamical Böttcher map at infinity along the escaping orbit. On an attracting component let $y_j$ be the limit of $x_n$ as $n\to\infty$ through the residue class $j\bmod p$. Convergence is geometric and $y_j\ne0$. Up to an absolutely summable error the remainder of $W_n$ after the repelling term is the periodic sequence
$$
        \log|y_{n\bmod p}|+\mathbf1_{p\mid n}\log^-|\lambda| .
$$
It has average $-\log 2$ by $\prod_{j=0}^{p-1}|2y_j|=|\lambda|$. Summing this and the repelling term proves (7).

At a center $b$ of period $p$ use the repelling expansion directly. The terms $\log|v_y-1|$ for the superattracting cycle vanish. When $p\mid n$ the contribution from the product of the repelling multiplier moduli after leading normalization is
$$
     \lim_{c\to b}\log |x_n(c)/\lambda(c)|
              =-\log|2(f_b^{p-1})'(b)|.
$$
Indeed the periodic branch $z(c)$ near zero satisfies $z(c)=x_p(c)+O(z(c)^2)$ by evenness and $x_n(c)=x_p(c)+O(x_p(c)^2)$ for fixed $n$ divisible by $p$. Also $\lambda(c)=2z(c)(f_c^{p-1})'(f_c(z(c)))$, with the second factor nonzero at $b$. For the other residue classes the product term is $\log|x_n(b)|$. These $p$ terms again have mean $-\log 2$. This proves the assertion at the centers too.

The [exact checks](check_single_trace.py) verify the discriminant normalizations and the finite degree cancellation. Passing from (7) to a second-order integrated asymptotic would require separate error control. Even the leading identity (3) still involves root sets of increasing degree.


## 5. A quadratic formula with vanishing moments

We can remove all the small iterates as well. Take $L=\lfloor N/2\rfloor$, $N\ge6$, and set
$$
       U_N=\Delta_N^3,\quad
       V_N=\Delta_L^4\,\Delta_{N+1}\prod_{L+2\le n<N}\Delta_n,
       \quad u=\log|U_N/V_N|,\quad T=N^2-L^2 .
$$
Let $m_x$ be the signed multiplicity at $x$, numerator minus denominator. Then
$$
 \begin{aligned}
   \sum_x m_x x^j&=0\qquad(0\le j<L),\\
   \frac{2u}{T}&\longrightarrow(\log 2)\mathbf1_M
                           \qquad\text{in }L^2(\mathbb C,dm),\\
   \boxed{\displaystyle a(\log 2)^2
         =\lim_{N\to\infty}\frac1{T^2}\sum_{x,y}m_xm_y
                                   |x-y|^2\log |x-y|^2.}
 \end{aligned}                                                        \tag{8}
$$
At zero use $t\log t=0$. In particular the quadratic expression needs no regularization at shared roots.

Indeed sum the degree recurrence from $L+1$ through $N$. Now §3 over the same interval gives the local limit with $T$ as stated. To handle infinity, for fixed $n$ one has $A_n=O_n(|c|^{1-2^n})$ by telescoping $\log|1+c/x_j^2|$ from $j=n$ onward. Each $1/v_y=O_n(|c|^{-n/2})$. The term of first order in $1/v_y$ in (4) can be replaced by $1/(v_y-1)$ up to $O_n(|c|^{-n})$, and the latter sum is zero by the fixed point formula. Thus $W_n=O_n(|c|^{-n})$. This proves the moment statement by expanding $u$ at infinity. The constants in these big O estimates need no uniformity in $n$. Indeed for $r>2$ only the decaying Fourier modes $r^{-j}$ with $j\ge L$ occur in $u$. By orthogonality its squared integral on $r>4$ is bounded by that on $3<r<4$ since $L\ge3$. This proves convergence on the full plane.

Finally let
$$
        v(c)=\tfrac18\sum_x m_x |c-x|^2\log|c-x|^2.
$$
The real Laplacian gives $\Delta v=u$ and $\Delta u=2\pi\sum_x m_x\delta_x$. The zero mass and first moment give $v=O_N(\log |c|)$ and $|\nabla v|=O_N(1/|c|)$ at infinity. Green's formula, first excluding small circles about the roots and then sending the outer radius to infinity, gives
$$
    \int u^2\,dm=2\sum_x m_x v(x).
$$
This proves (8). The leading coefficient can therefore be obtained from distances alone. Evaluating the weighted sum over distinct roots is still an open step.
