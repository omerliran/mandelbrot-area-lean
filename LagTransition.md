# A transition in the rational Fourier formula for Mandelbrot area

Informal proof, January 2027. The [integer inversion](OrbitCharacter.md) of one nonzero character works at any fixed positive shift. What if we skip that inversion and use the Laurent coefficients directly as in [CuspCharacter](CuspCharacter.md)? The answer changes abruptly with the shift. The relevant scale is linear in the iteration time $n$, although the degree $d=2^n$ grows exponentially.

Put $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $b=1/4$, $p(u)=b-1/(4u^2)$, $H_n(u)=P_n(p(u))-P_n(b)$. At shift $\ell\in\mathbb N$ with $\ell>0$ form
$$
 D_n(u)=\frac{H_n(\ell+u)+H_n(\ell-u)}{2H_n(\ell)},\qquad
 Q_{n,\ell}(c)=\big[P_n(c)D_n(u)\big]_{>0},\qquad c=p(u).
$$
Take strictly positive powers of $c-b$ in the Laurent expansion at infinity. This rational monic polynomial is exactly the normalized principal part in [OrbitCharacter (2)](OrbitCharacter.md#1-selecting-one-translate-difference). Define the real rational numbers
$$
      z_{k,\ell}=-\frac1k[c^{-1}]Q_{n,\ell}(c)^{k/d},\qquad
        A_{n,\ell}=1-\sum_{k=1}^{d-2} k z_{k,\ell}^2 .
$$
We take the branch starting with $c^k$ at infinity.

## 1. Statement

For $x>0$ define the real function
$$
          f(x,y)=\Re\left(z\coth z-1\right),\qquad z=\frac{\pi}{x+iy}.
$$
There is a unique positive $x_*$ such that $f(x_*,1)=0$. It satisfies $2/7<x_*^2<1/3$. Put $\lambda_*=x_*/(2\pi)$. For any fixed $\lambda>0$ and integer shifts $\ell=\lambda n+O(1)$,
$$
       \boxed{\displaystyle
       \lim_{n\to\infty}A_{n,\ell}
       =\begin{cases}
           |M|/\pi & \lambda\ge\lambda_* ,\\
           -\infty & 0<\lambda<\lambda_* .
         \end{cases}}                                               \tag{1}
$$
The negative divergence also holds for **every** positive integer sequence $\ell=o(n)$, including $\ell=1$. Away from equality it suffices that $\ell/n\to\lambda$. If $\ell/n\to+\infty$ the area limit holds as well.

An exact exponent measures the failure below the threshold. For $0<x<x_*$ let $Y(x)$ be the **first** positive $y$ with $f(x,y)=0$, and let $Y(0)=0$. For $\ell=\lambda n+O(1)$ with $0<\lambda<\lambda_*$, or $\ell=o(n)$ with $\lambda=0$,
$$
       \boxed{\displaystyle
         \lim_{n\to\infty}\frac{\log\log(-A_{n,\ell})}{\log d}
                                      =1-Y(2\pi\lambda).}            \tag{2}
$$
The logarithms are well defined for large $n$ by (1). The threshold and rates concern the unrounded area formula. A finer analysis gives [the response at one algebraic zero](LagRecovery.md) and a [three-sample formula](LagRecovery.md#6-three-rational-evaluations). These limits still require an independent evaluation.

## 2. Locating the transition

First consider $y=1$. Write $s=x^2$ and $t_j=j(j+1)$. The partial fraction expansion of the hyperbolic cotangent gives
$$
 \begin{aligned}
 f(x,1)
     &=2\Re\sum_{j\ge1}\frac{1}{1+j^2(x+i)^2}\\
     &=\sum_{j\ge1}\left(\frac{j+1}{j^2s+(j+1)^2}-
                           \frac{j}{(j+1)^2s+j^2}\right)\\
     &=\sum_{j\ge1}
         \frac{(3t_j+1)s-t_j}{(1+s)^2t_j^2+s(4t_j+1)} .
 \end{aligned}                                                       \tag{3}
$$
The first line follows, for example, by logarithmic differentiation of Euler's product for $\sinh z/z$. The next line splits $2/(1+w^2)$ as $(1/(w-i)-1/(w+i))/i$ and shifts one index at finite cutoff. The endpoint term vanishes in the limit. The last series converges absolutely.

For $s\le 2/7$ every numerator is nonpositive and some are negative. For $s\ge1/3$ all are positive. On the intervening interval **each term** is strictly increasing. Indeed with $t=t_j$ the numerator of its derivative over the squared denominator is
$$
          (3t+1)(1-s^2)t^2+t\big(2(1+s)t^2+4t+1\big)>0 .
$$
Both terms and derivatives are $O(1/t_j)$ there. This proves the assertions about $x_*$ and gives $f_x(x_*,1)>0$.

Write $z=u-iv$, with $u>0$ and $v\ge0$ in the region $0\le y\le1$. Direct calculation gives
$$
 \begin{aligned}
     f(x,y)&=\frac{A(u)-C(v)}{\cosh(2u)-\cos(2v)},\\
     A(u)&=u\sinh(2u)-\cosh(2u)+1,\qquad
     C(v)=1-\cos(2v)-v\sin(2v).
 \end{aligned}                                                       \tag{4}
$$
Here $u,v$ are real coordinates of the argument of $\coth$, separate from the strip variable used in $p$. We have $A'>0$ on the positive axis since $A'(0)=0$, $A''(u)=4u\sinh(2u)>0$. For $u\ge v$, equivalently $x\ge y$, the first line of (3) at $x+iy$ has only terms of positive real part, so $f>0$.

Suppose $x\ge x_*$ and $u<v$. Then $x=\pi u/(u^2+v^2)\le\pi/(2v)$ implies $v<\pi$. Also $y\le1$ implies $u^2\ge v(\pi-v)$, hence $v>\pi/2$. Set $v_*=\pi/(1+x_*^2)$ and $u_*=x_*v_*$. Then $3\pi/4<v_*<\pi$. For $\pi/2<v\le v_*$ the smallest allowed $u$ under $y\le1$ is $\sqrt{v(\pi-v)}$, at the endpoint with $x=\sqrt{(\pi-v)/v}\ge x_*$. The endpoint result and monotonicity of $A$ give positivity, with equality only at $(u_*,v_*)$.

For $v_*<v<\pi$ we must have $u>u_*$. Otherwise the formula $x=\pi u/(u^2+v^2)$, increasing in $u$ for $u<v$ and decreasing in $v$, gives $x<x_*$. Since $C'(v)=\sin(2v)-2v\cos(2v)<0$ here, again $A(u)>C(v)$.

At $(x_*,1)$ both $u_y$ and $v_y$ are negative and $C'(v_*)<0$, so $f_y<0$. Radial differentiation at this zero also gives
$$
       x_*f_x(x_*,1)+f_y(x_*,1)
             =\frac{-u_* A'(u_*)+v_* C'(v_*)}
                    {\cosh(2u_*)-\cos(2v_*)}<0 .                    \tag{5}
$$
This proves both sign conditions required at equality.

## 3. The area dichotomy

At and above $\lambda_*$ we can now apply [LagProfile §§3–4](LagProfile.md#3-the-sign-test). At equality the effective time $n+\log n$ of the attracting orbit exceeds the time $n+O(1)$ available outside the cusp. The strict sign (5) puts the full integration contour on the convergent side even after rounding the shift to an integer. For a finite ratio strictly above the threshold, a positive margin in (4) of LagProfile permits any $\ell/n\to\lambda$.

For completeness suppose $\ell/n\to\infty$. By the derivative bounds in [CuspCharacter §2](CuspCharacter.md#2-uniform-error-on-the-full-indicated-block),
$$
       H_n(t)= -\frac{P_n'(b)}{4t^2}+O(n^3/|t|^4)
                       \qquad (|t|\ge2(n+1)),\qquad P_n'(b)\asymp n .
$$
It follows that $D_n$ is uniformly bounded on $|u|\le\ell/2$ and $D_n=1+O(|u|^2/\ell^2)$ on $|u|\le\ell/4$ by evenness. On the region used in LagProfile, $|u|=O(n)$, which gives the logarithm estimates there and proves the same convergence.

Below the threshold (3) gives $f(x,1)<0$ when $0<x<x_*$. The [exterior zero argument](LagInstability.md) applies at every limiting ratio $0\le x<x_*$, including shifts growing sublinearly. This completes (1).

## 4. The exact double logarithmic rate

Fix $x=2\pi\lambda\in(0,x_*)$ and write $Y=Y(x)$. We have $0<Y<1$ by the endpoint signs. In [LagInstability (1)](LagInstability.md#1-a-zero-for-positive-limiting-ratio) we may take any $y_0$ just above $Y$, when $\ell=\lambda n+O(1)$. For a crossing this follows by choosing a point with negative sign between $Y$ and $y_0$. To handle all other cases it suffices to examine a zero where $f_y(x,Y)=0$.

At such a zero, $u<v$ as above. Holding $v$ fixed while varying $u$, the derivative of (4) at the zero is positive, as is $\partial x/\partial u=\pi(v^2-u^2)/(u^2+v^2)^2$. Because $f_y=0$ we conclude $f_x>0$. For the scaled test of LagProfile we have
$$
       x_n=x-x\frac{\log n}n+O(1/n),\qquad
       f(x_n,Y)=-x f_x(x,Y)\frac{\log n}n+O(1/n)<0 .
$$
Thus (4) of LagProfile gives a sign change for the actual amplitude at or before the strip height $N Y/(2\pi)$, where $N=n+\log n$. Eventually this is below $n y_0/(2\pi)$, as required.

Now [LagInstability (6)](LagInstability.md#5-a-contradiction-from-extending-the-truncated-inverse) gives
$$
 \liminf_n\frac{\log\log(-A_{n,\ell})}{\log d}\ge s-y_0
                      \qquad(y_0<s<1).
$$
Taking $s$ up to one and $y_0$ down to $Y$ proves the lower bound. At $\lambda=0$ exactly the same lower bound follows from [the sublinear argument](LagInstability.md#2-a-zero-for-every-sublinear-lag) for every $0<y_0<1$.

For the upper bound, let $0<t<Y$. On $|w|\ge r=\exp(d^{-t})$ the escape comparison in LagProfile gives $2\pi |u|\le tn+O(1)$, now using $u$ for the strip variable. By the first-zero definition, (4) of LagProfile implies $\Re D_n$ is bounded below by a fixed positive constant there. Also $|D_n|$ is uniformly bounded.

Consequently the residue calculation of [LagProfile §4](LagProfile.md#4-convergence-with-a-linear-lag) gives
$$
   k |z_{k,\ell}|=\left|[w^{-k-1}]\Psi'(w)D_n(w)^{k/d}\right|
          \lesssim d^t r^{k+1},\qquad 1\le k\le d-2 .
$$
Here $\sup_{|w|=r}|\Psi'|\lesssim d^t$ follows by Cauchy on disks in the exterior. Thus the upper limit in (2) is at most $1-t$. Take $t$ up to $Y$. For $\ell=o(n)$ one can use a sufficiently large constant $r$ instead by the uniform estimate near infinity in [LagInstability §1](LagInstability.md#1-a-zero-for-positive-limiting-ratio). This gives upper limit at most one and proves (2) in all cases.

The distinction between the two operations is essential. The inverse in [OrbitCharacter](OrbitCharacter.md) recovers each integer before taking fractional powers. Applying fractional powers directly to the measured polynomial can amplify a zero outside $M$ by the amount in (2). Neither operation supplies an independent evaluation of the final convergent area sum.
