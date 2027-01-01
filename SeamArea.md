# A zeta value from the two critical inverse disks

Informal calculation, 1 January 2027. In [OrbitSeam](OrbitSeam.md), let
$$
           M_{n,+}(B)=m\{V(B+Rz):|z|<1\},\qquad
           R=B-y_*,\quad dm=dA/\pi.
$$
Here $Y_n$ has degree $d=2^n$, $V$ is its rightmost inverse and $y_*$ is its leftmost critical value. The following combination has a finite evaluation.
$$
   \boxed{\displaystyle
       \lim_n d^4\big(4M_{n,+}(0)-M_{n,+}(2)\big)=63\zeta(3).}         \tag{1}
$$
The large component of the preimage remains separate. In particular, if $S_N(B)$ are the signed sums of [OrbitSeam §5](OrbitSeam.md#5-two-lattices-isolate-the-larger-component), their **difference** $S_{d+1}(B)-S_{d-1}(B)$ is twice $M_{n,+}(B)$, while their average tends to $a=m(M)$ at either fixed center.

## 1. Scaling the entire inverse disk

For any fixed $B\ge0$,
$$
       \lim_n d^4 M_{n,+}(B)=I(B)
       =\frac94\int_{\mathbb D}
          \left|\frac{d}{dz}\arccos^2\!\left(\frac{B+(B+2)z}{2}\right)
                    \right|^2\,dm(z).                               \tag{2}
$$
Use the branch of the square of arccosine continued from the interval $(-1,1)$ through the removable point 1. The [scaled polynomials of Collar](Collar.md#the-limiting-polynomial-chart) obey $Y_n(2-v/d^2)\to 2\cos\sqrt{2v/3}$ locally uniformly in the entire plane.
Consequently
$$
                  d^2(2-V(y))\longrightarrow
                                \tfrac32\arccos^2(y/2)
$$
with derivatives on compact subsets of $\mathbb C\setminus(-\infty,-2]$. Start at the simple inverse over 2, then use uniform simple local inversion along any finite chain of compact neighborhoods in the slit plane. At the moving point $y_*$ the first critical point of the scaled map tends to the simple critical point $3\pi^2/2$ of the limit. Factoring the difference from the critical value into the square of displacement times a nonvanishing analytic factor on a common neighborhood gives a uniform square root chart. Thus on bounded sets with $\Re y>y_*$,
$$
             d^2|V'(y)|\le C\big(1+|y-y_*|^{-1/2}\big).
$$
Indeed outside the chart the relevant closures lie in compact subsets of the limiting slit plane for large $n$. The integral of the squared majorant over a disk of radius $\epsilon\le1$ about $y_*$ is $O(\epsilon)$. This proves (2) up to and including the moving boundary, by changing variables to the target disk.

## 2. A common moment expansion

Put $b=B/2$. For $v$ in the slit plane cut at $-1$ to the left,
$$
      \arccos^2 v=-2\int_0^\infty
                         \log\frac{v+\cosh x}{1+\cosh x}\,dx .
$$
Use the logarithm zero at $v=1$. Differentiate at $v>1$ and substitute $\tanh(x/2)$ to obtain the integral of $1/(v+\cosh x)$ as $\operatorname{arcosh}(v)/\sqrt{v^2-1}$. The value at one and analytic continuation give the claim.

Expand at $v=b+(b+1)z$, $|z|<1$. With
$$
    C_k(b)=\int_0^\infty \left(\frac{b+1}{b+\cosh x}\right)^kdx,
$$
the Dirichlet norm in (2) now gives
$$
               I(B)=9\sum_{k\ge1}\frac{C_k(b)^2}{k}.                  \tag{3}
$$
The coefficient integrals are justified on compact subdisks by exponential decay in $x$, and $C_k(b)=O_B(k^{-1/2})$ by comparison with $(1+c_B x^2)^{-k}$.

For $b=1$ the base is $\operatorname{sech}^2(x/2)$, so $C_k(1)=\mathrm B(k,1/2)=4^k/(k\binom{2k}k)$. The elementary series
$$
           2\arcsin^2\sqrt v=\sum_{k\ge1}
                         \frac{4^k v^k}{k^2\binom{2k}k}
$$
follows by inserting the power series into $(1-z^2)f''-z f'=4$ for $f(z)=2\arcsin^2 z$. Multiply one copy by the beta integral in (3). By positivity and $v=\sin^2\theta$,
$$
 \begin{aligned}
        I(2)/9
          &=\sum_{k\ge1}\frac{16^k}{k^3\binom{2k}k^2}
           =2\int_0^1\frac{\arcsin^2\sqrt v}{v\sqrt{1-v}}\,dv\\
          &=4\int_0^{\pi/2}\frac{\theta^2}{\sin\theta}\,d\theta
           =8\pi G-14\zeta(3),
 \end{aligned}                                                       \tag{4}
$$
where $G=\sum_{k\ge0}(-1)^k/(2k+1)^2$ is Catalan's constant.
For the last equality integrate by parts with $\log\tan(\theta/2)$. Its cosine series is $-2\sum_{m\ge1,\ m\ \mathrm{odd}}\cos(m\theta)/m$, obtained by subtracting the two logarithm series with radial parameter and passing in $L^2$. The resulting sum is
$$
        16\sum_{m\ge1,\ m\ \mathrm{odd}}
                 \left(\frac{\pi\sin(m\pi/2)}{2m^2}-\frac1{m^3}\right).
$$

For $b=0$ the base is $\operatorname{sech}x$. Thus
$$
       C_{2k}(0)=C_k(1)/2,\qquad
       C_{2k+1}(0)=\frac\pi2\,4^{-k}\binom{2k}k.
$$
The odd sum reduces by binomial expansion and integration in both orders to
$$
 \begin{aligned}
      \sum_{k\ge0}\frac{\binom{2k}k^2}{16^k(2k+1)}
         &=\frac2\pi\int_0^1\int_0^{\pi/2}
                \frac{d\theta\,dr}{\sqrt{1-r^2\sin^2\theta}}\\
         &=\frac2\pi\int_0^{\pi/2}\frac{\theta}{\sin\theta}d\theta
          =\frac{4G}{\pi}.
 \end{aligned}
$$
The same cosine series gives the last equality. Consequently
$$
       I(0)=I(2)/8+9\pi G
          =18\pi G-\frac{63}4\zeta(3),\qquad
       I(2)=72\pi G-126\zeta(3).
$$
The Catalan terms cancel in $4I(0)-I(2)$, proving (1). This argument makes no assumption about expressing $G$ in the permitted constants. The cancellation is for the small inverse disks. It does not evaluate the limit of the averages of the two lattices.
