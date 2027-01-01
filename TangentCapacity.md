# Computing the capacity from multiple zeta values

1 January 2027. Informal companion to [the exterior map](TangentMap.md). Replace the period-two disk by the disk centered at $-3/4-r$ with radius $r$, keeping the cardioid. Denote the union by $K_r$. A parameter that simplifies the answer is
$$
       e=\frac1{3/4+1/(2r)},\qquad x_*=\frac\pi4,\qquad
       C(e)=\frac{16}{\pi^2}\operatorname{cap}(K_r).
$$
The case of interest is $r=1/4$, or $e=4/11$. We obtain
$$
 \boxed{\displaystyle
      C(e)=\sum_{n\ge0} c_n e^n,\qquad |c_n|\le4\cdot2^n,\qquad
      c_n\in\mathbb Q[\pi^2,\{\zeta(s_1,\ldots,s_k):s_j\ge2\}].}       \tag{1}
$$
Every coefficient takes only finitely many operations in this ring. Thus the error in the normalized series through degree $N$ at $4/11$ is at most $4(8/11)^{N+1}/(1-8/11)$. This version requires neither a Fourier integral nor a determinant. It remains an infinite sum and does not give a finite value for the area of $M$.

## 1. Analytic dependence on the radius

Make the change $Y=1-1/(c+3/4)$, so the new disk has $\Re Y\ge1+1/(2r)$. In the notation of [the wall computation](TangentMap.md#1-the-two-walls), $Y=2X+3$. The rescaled channel $2e W$ has straight left wall and right wall parametrized by $Z_e(1+iy)$, where
$$
 \begin{aligned}
 Y&=\frac14+\frac{\xi}{e},\qquad B_k=\frac14+\frac1{4k(k+1)},\\
 Z_e(\xi)
 &=\frac{\pi e}{4}\sec\left(\frac{\pi}{2}\sqrt{1-\frac1Y}\right)
   =\xi+4e^2\sum_{k\ge1}\frac{(-1)^{k+1}d_k}{\xi+eB_k}\\
 &=\xi+\sum_{j\ge2}a_j e^j\xi^{1-j},\qquad
      d_k=\frac1{64}\left(\frac1{k^2}-\frac1{(k+1)^2}\right).
 \end{aligned}                                                        \tag{2}
$$
The constants $a_j$ are in $\mathbb Q[\pi^2]$. To compute them take $\xi=1$ and replace the secant by the cosecant of $(\pi/2)(1-\sqrt{1-e/(1+e/4)})$. The initial factor $\pi e/4$ cancels.

For real $0<e\le1/2$ let $V_e$ send this channel to the unit-width strip as in the [Fourier construction](TangentMap.md#2-a-fourier-series-for-the-correction), real on the real axis and zero at zero. Infinity maps under $2eW$ to $t=e x_*$. By the same expansion at infinity,
$$
             C(e)=\frac{V_e'(t)}{V_e(t)/t}\,
                    \frac{\pi V_e(t)}{\sin(\pi V_e(t))}.              \tag{3}
$$
The normalization at zero is unambiguous. A strip automorphism fixing both ends acts by imaginary translation and the wall point zero removes that translation.

Here are the analytic bounds including complex $|e|\le1/2$. Use strip width one, $b=1/2$, $d=1/64$, $\Delta=1-d-b=31/64$. In the interpolation replace the perturbation in (4) of the companion by $Z_e(\xi)-\xi$ with $\xi=\max(x,1-d)+iy$. Since $B_k\le3/8$, the bounds on this perturbation and its derivative are
$$
     \frac1{64\sqrt{s^2+y^2}},\qquad \frac1{64(s^2+y^2)},\qquad
            s=1-d-3/16=\frac{51}{64}.
$$
This follows term by term from (2). For complex $e$ we only need the analytic continuation of the solve. On the reflected half of the cylinder use $\mu_e(-\bar z)=\overline{\mu_{\bar e}(z)}$. This is holomorphic in $e$ as are the coefficients on the original half, by the convergent denominator series with the given bounds.

Specifically (5) in the companion holds with $D=(\Delta^{-1}+s^{-1})/(128s)$, $q=D/(1-D)<1/29$ and $\|\mu_e\|_2\le q\sqrt{2\Delta\pi s}$. This proves holomorphic dependence in $L^\infty$ and $L^2$ by normal convergence, also on a slightly larger parameter disk. The Fourier series likewise converges in $L^2$ uniformly in this parameter, and its derivative correction $u$ is analytic on $|\Re \xi|<1/2$. The mean value bound gives
$$
      \sup_{|\xi|\le\pi/8}|u(\xi)|
       \le \frac{q\sqrt{2\Delta s}}{(1-q)(1/2-\pi/8)}<\frac13 .
$$
Hence $V_e(\xi)=\xi+\int_0^\xi u(z)\,dz$ on this disk gives a holomorphic extension of the required germ in $e$. In (3) the first factor has modulus at most two and $|V_e(t)|\le\pi/6$. The Euler product bounds the second factor by $(\pi^2/6)/\sin(\pi^2/6)<2$, using $\sin x\ge x-x^3/6$ there. This proves the coefficient bound in (1) by Cauchy's estimate.

## 2. Computing the coefficients by poles

Write $v_0(\xi)=\xi,\ v_1=0$. Seek $V_e=\sum e^n v_n$ with each $v_n$ odd and real under conjugation. Since $Z_e(2-\xi)=-Z_{-e}(\xi-2)$, the right wall condition on $\Re\xi=1$ asks formally for
$$
           V_e(Z_e(\xi))-V_e(Z_{-e}(\xi-2))=2 .
$$
For $2\le j\le n$ define
$$
 \begin{aligned}
 D_{jq}&=\frac1{q!}[s^j]\left(\sum_{\ell\ge2} a_\ell s^\ell\right)^q,\\
 R_{j,n}(\xi)&=\sum_{q=1}^{\lfloor j/2\rfloor}
          D_{jq}\xi^{q-j}v_{n-j}^{(q)}(\xi).
 \end{aligned}
$$
Here $R_{n,n}=a_n\xi^{1-n}$. Equating the coefficients of $e^n$ gives the difference equation
$$
       v_n(\xi)-v_n(\xi-2)=
            \sum_{j=2}^n\left((-1)^jR_{j,n}(\xi-2)-R_{j,n}(\xi)\right).
                                                                         \tag{4}
$$

Let $r_{j,n}(k,m)$ be the coefficient of $(\xi-2k)^{-m}$ in $R_{j,n}$, for $k\ge0,m\ge1$. For $k\ge1$ put
$$
 \begin{aligned}
 p_n(k,m)&=\sum_{j=2}^n\left((-1)^j r_{j,n}(0,m)-r_{j,n}(k,m)
       +\big((-1)^j-1\big)\sum_{l=1}^{k-1}r_{j,n}(l,m)\right),\\
 v_n(\xi)&=\sum_{m=1}^{n-1}\sum_{k\ge1} p_n(k,m)
       \left((\xi-2k)^{-m}+(-1)^{m+1}(\xi+2k)^{-m}\right).
 \end{aligned}                                                           \tag{5}
$$
The first line solves the recurrence for principal parts at $2k$, with zero principal part at zero. The second enforces oddness.

For the induction, the pole orders of $R_{j,n}$ at zero are at most $j-1$ by analyticity of the earlier $v$ there. At $2k\ne0$ differentiating a pole of order $m'$ in $v_{n-j}$ and multiplying by $\xi^{q-j}$ contributes at order $1\le m\le m'+q$ the term
$$
    D_{jq}(-1)^q\frac{(m'+q-1)!}{(m'-1)!}
    \binom{q-j}{m'+q-m}\frac{p_{n-j}(k,m')}{(2k)^{j+m'-m}}.           \tag{6}
$$
Thus $m\le n-2$ there. The exponent $j+m'-m$ is at least $j-q\ge1$, and at least two for odd $j$. Only odd $j$ introduce a prefix sum in (5), so by induction all $p_n(k,m)$ are bounded in $k$ for fixed $n$.

The paired series converges normally off its poles, including for $m=1$ by pairing. It is bounded on $|\Re\xi|\le3/2$, where the $m=1$ pair is bounded by a constant times $|\xi|/(k^2+|\Im\xi|^2)$. Off disks of radius $1/4$ about the lattice $2\mathbb Z$ its growth is at most logarithmic. For this estimate use individual absolute values through $k\le2|\xi|+2$ and pair the remaining tail. Fixed derivatives obey the same growth bound by Cauchy estimates with slightly smaller excluded disks.

Subtract the two sides of (4). All poles at $2k$ for $k\ge1$ cancel by (5), and the others cancel by symmetry under $\xi\mapsto2-\xi$. The difference is therefore entire, with at most logarithmic growth by the maximum principle on the omitted disks. It is constant. On a vertical strip at large imaginary height each $v_n'$ for $n\ge2$ is $O(1/|\Im\xi|)$ by direct summation. Thus both sides of (4) tend to zero and the constant is zero.

## 3. Why the formal answer is the actual germ

Take positive $e$ tending to zero. At any fixed $N$, equations (2) and (4) show that $V_{e,N}=\sum_{n\le N} e^n v_n$ has real part $1+O_N(e^{N+1})$ on the right wall, uniformly in height by Taylor expansion inside $|\Re\xi|\le3/2$. On the left wall it has real part zero. The difference in real part from $V_e$ is bounded on the channel. The maximum principle propagates the error throughout it. To justify the unbounded domain add the positive barrier $\delta\cos(\Re\xi)\cosh(\Im\xi)$ to either upper bound on truncated channels, send the height to infinity and then $\delta$ to zero. The cosine is uniformly positive here.

Reflect across the left wall and apply the interior gradient estimate to this difference in real part. On a fixed disk about zero the derivative error is $O_N(e^{N+1})$. Both maps vanish at zero, so the same holds for the error after division by $\xi$. This proves that (5) gives the actual coefficients in (3) by uniqueness of the expansion in §1.

For odd $\ell\ge1$ the required Taylor coefficients for $n\ge2$ are
$$
 [\xi^\ell]v_n(\xi)=
 2\sum_{m=1}^{n-1}\frac{(-1)^m}{2^{m+\ell}}\binom{m+\ell-1}{\ell}
                           \sum_{k\ge1}\frac{p_n(k,m)}{k^{m+\ell}}.     \tag{7}
$$
Even powers vanish. The coefficients $r_{j,n}(0,m)$ use only finitely many derivatives of earlier functions at zero.

By (5) and (6), $p_n(k,m)$ is a sum of terms proportional to
$$
       k^{-b}\!\sum_{k>l_1>\cdots>l_d\ge1} l_1^{-s_1}\cdots l_d^{-s_d}
               \qquad(b\ge0,\ s_j\ge2).
$$
Indeed only an odd $j$ can introduce a new inner index, and then its exponent in (6) is at least two. The proportionality constants use the $a_j$ and earlier Taylor coefficients. Formula (7) simply attaches a new first index $m+\ell+b\ge2$ and gives a convergent multiple zeta value with strictly decreasing summation variables. Both $V_e'$ and $V_e(\xi)/\xi$ are even, so only even powers of $x_*$ occur in (3). This proves (1).

## 4. Low orders and a nested term

Write $A=a_2=(\pi^2-6)/96$ and $a_3=-1/64$ from (2). The first nonzero rows are $p_2(k,1)=A$ and $p_3(k,2)=-a_3$. Thus
$$
 \begin{aligned}
 v_2(\xi)&=-A\left(\frac{\pi^2}{12}\xi+\frac{\pi^4}{720}\xi^3\right)+O(\xi^5),\\
 v_3(\xi)&=-a_3\left(\frac{\zeta(3)}2\xi+\frac{\zeta(5)}4\xi^3\right)+O(\xi^5).
 \end{aligned}
$$

Substitution into (3) gives
$$
 \begin{aligned}
 C(e)={}&1+\frac{\pi^2 x_*^2}{6}e^2
     +\frac{\pi^4}{360}(7x_*^4-11A x_*^2)e^4\\
    &+\frac{x_*^2}{384}\big(3\zeta(5)+\pi^2\zeta(3)\big)e^5+O(e^6).
 \end{aligned}
$$
In the physical radius this starts with $1+(\pi^4/24)r^2-(\pi^4/8)r^3+O(r^4)$.

One can see explicitly why a product ansatz using only ordinary zeta values needs further justification. In the computation of $c_8$, separate the terms from nonempty inner sums in (7) before any zeta reductions. The only relevant prefix in (5) is $j=3,n=6$ acting on $p_3(k,2)$. Indeed prefixes start in $v_5$ and the linear coefficient of $v_n$ first affects (3) at order $n+2$. The $v_5$ terms first affect order seven, with no contribution at order eight since there is no order-one correction.

For this prefix (6) gives
$$
        r_{3,6}(k,m)=2a_3^2\,\frac{(-1)^{3-m}(4-m)}{(2k)^{5-m}},
           \quad 1\le m\le3,\quad k\ge1.
$$
The prefix contributes $a_3^2 Z_6/8$ and $a_3^2 Z_8/32$ to the linear and cubic coefficients of $v_6$, respectively, where
$$
 \begin{aligned}
    Z_6&=3\zeta(2,4)+4\zeta(3,3)+3\zeta(4,2),\\
    Z_8&=3\zeta(4,4)+8\zeta(5,3)+10\zeta(6,2).
 \end{aligned}
$$
The contribution to $c_8$ is therefore
$$
                    x_*^2 a_3^2\left(\frac{\pi^2}{24} Z_6+
                                      \frac1{16} Z_8\right).           \tag{8}
$$
In fact $Z_6$ reduces to products of single zeta values by splitting product sums into two strict orders and the diagonal. For $Z_8$, expand $\zeta(4)^2$ both by splitting and by partial fractions. This gives
$$
    8\zeta(5,3)+20\zeta(6,2)+40\zeta(7,1)=\zeta(8).
$$
For the partial fractions one uses
$$
 \frac1{m^4 n^4}=\sum_{j=0}^3\binom{3+j}{3}
        \frac{m^{j-4}+n^{j-4}}{(m+n)^{4+j}}
$$
and sums over positive $m,n$. Also $\sum_{k=2}^7\zeta(k,8-k)=\zeta(8)$. Indeed summing first in $k$ gives $(n^{-1}m^{-6}-n^{-7})/(n-m)$ for $n>m$, and the two sums give $\sum_m H_m/m^7-\sum_n H_{n-1}/n^7$ with $H_j$ the harmonic numbers. Thus $\zeta(7,1)$ reduces to ordinary zeta products by pairing complementary indices in the other five terms.

With $\mathcal A=\mathbb Q[\pi^2,\zeta(j):j\ge2]$ this proves
$$
                  \boxed{\displaystyle
                 c_8-\frac{\pi^2}{2^{18}}\zeta(5,3)\in\mathcal A.}   \tag{9}
$$
This statement gives no linear independence claim about real zeta values. Even such a claim at one Taylor order would not decide the sum at $e=4/11$.

[Exact checks](check_tangent_map.py) use rational arithmetic, treating the multiple zeta values as formal generators before reduction.
