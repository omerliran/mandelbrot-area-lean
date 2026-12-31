# Positive jumps of the Laplace transforms at all depths

31 December 2026, informal. Use $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $d=2^n$,
$$
 I_n(t)=\int_{\mathbb C} e^{-t|P_n|^2}\,dm,\qquad A_n(v)=m\{|P_n|^2\le v\}.
$$
In [LaplaceStep](LaplaceStep.md) the gamma factors in the series for $I_n$ change sign at every integer power. Taking the difference of the two continuations to the negative axis makes **every coefficient positive or zero**. This permits summing over all depths. The result has a nonconstant periodic leading term in $\log_2\log(1/t)$, with a mean proportional to $1-a$. We calculate its individual masses by finite rational operations and control the error exponentially in $\log(1/t)$ after one smoothing. The mean itself still needs evaluation.

## 1. One positive function per depth

Let $X_n(w)=w+b_{n,0}+\sum_{m\ge1}b_{n,m} w^{-m}$ denote the inverse branch at infinity with $P_n(X_n(w))=w^d$. Put $e_{n,m}=m b_{n,m}^2$ for $m>0$ and write $e_m=m b_m^2$ for the corresponding quantity of the inverse exterior map $\Psi$ of $M$. Thus $\sum e_m=1-a$ and $e_{n,m}=e_m$ if $m\le2d-3$. The known coefficients $b_1=1/8$ and $b_2=-1/4$ will enter below.

For $u>0$, $n\ge1$ subtract the elementary leading term from the normalized jump,
$$
 J_n(u)=\frac{I_n(ue^{-i\pi})-I_n(ue^{i\pi})}{2\pi i}
                   -\frac{u^{-1/d}}{d\,\Gamma(1-1/d)} .
$$
Use the indicated arguments on the logarithm surface. The gamma reflection formula and [LaplaceStep (2)](LaplaceStep.md#1-the-transform-at-zero) give
$$
       J_n(u)=\sum_{m\ge1}e_{n,m}\frac{u^{m/d}}{\Gamma(m/d)}\ge0.        \tag{1}
$$
In particular $J_n(e^x)$ is absolutely monotone on the real line. The terms at integral exponents vanish. For $v>4$ the exterior area formula gives
$$
       v\int_0^\infty e^{-vu}J_n(u)\,du
            =v A'_n(v)-\frac{v^{1/d}}d
            =\sum_{m\ge1}e_{n,m}\frac{m}{d}v^{-m/d}.                 \tag{2}
$$
Here $A_n(v)=v^{1/d}-\sum_{m\ge1}e_{n,m}v^{-m/d}$ since $X_n$ is univalent at $|w|>2^{1/d}$, as in [Heat §2](Heat.md#2-continuation-and-the-area).

## 2. Absolute convergence of the sum over all levels

For fixed $R>2$, put
$$
                     C_n=\sum_{m\ge2d-2} e_{n,m}R^{-2m/d}.
$$
Then $\sum_{n\ge1}C_n<\infty$. To see this, the maximum principle applied to $P_n(\Psi(w))/w^d$ gives a bound of two in the exterior. The function tends to one at infinity and every cluster value of $\Psi$ at the circle belongs to $M$, where $|P_n|\le2$. Thus the Green sublevel with radius $(R/2)^{1/d}$ is contained in $|P_n|\le R$. Consequently
$$
   A_n(R^2)\ge (R/2)^{2/d}-\sum_{m\ge1}e_m(R/2)^{-2m/d}.
$$
With $x=m/d$ subtract the stabilized terms to get
$$
 C_n\le R^{2/d}-(R/2)^{2/d}
    +\sum_{m\ge1}e_m\left((R/2)^{-2x}-R^{-2x}\right)
    +\sum_{m\ge2d-2}e_m R^{-2x}.
$$
The first difference is $O_R(1/d)$. The second weight is bounded by $2(\log 2) x(R/2)^{-2x}$ and in the last sum $x\ge1$. For any $b>0$, $\sum_{n\in\mathbb Z} m2^{-n}\exp(-b m2^{-n})$ is bounded independently of $m>0$ by reducing $m$ to $[1,2]$. This proves the claim.

Now define
$$
       J(u)=\sum_{n\ge1} J_n(u),\qquad
       S(L)=e^L\int_0^\infty e^{-e^L u}J(u)\,du,\quad L>\log 4 .
$$
Both quantities are finite, and $J(e^z)$ is entire in $z$. Indeed on compact sets of $z$, $e^{xz}/\Gamma(x)=O(x)$ on $0<x\le2$ and $O_R(R^{-2x})$ on $x\ge1$. Thus the stabilized range sums by the geometric estimate for $m/d\le2$ and the other terms sum by the $C_n$ bound. For $S$ use (2), choosing $2<R<e^{L/2}$. This proves absolute convergence without interchanging differences of divergent sums.

## 3. Each exponent has finite multiplicity

Write $\mathcal D$ for the positive dyadic rationals and define
$$
     W_\alpha=\sum_{\substack{n\ge1\\ 2^n\alpha\in\mathbb Z}}
                                  e_{n,2^n\alpha}\qquad(\alpha\in\mathcal D).
$$
Then
$$
     J(u)=\sum_{\alpha\in\mathcal D}W_\alpha\frac{u^\alpha}{\Gamma(\alpha)},
    \qquad S(L)=\sum_{\alpha\in\mathcal D}\alpha W_\alpha e^{-L\alpha}.    \tag{3}
$$
Integer $\alpha$ have weight zero. For $\alpha=q/2^h$ with $q$ odd and $h\ge1$, write $n=h+r$. Only
$$
                              2^r\le (q+3)/2                          \tag{4}
$$
can contribute, regardless of $h$. In particular $W_\alpha$ is a finite nonnegative rational number.

Indeed give $c$ weight two and $z$ weight one. The polynomial $f_c^h(z)$ for $f_c(z)=z^2+c$ is monic of degree $2^h$ in $z$ and has weighted degree $2^h$. Consequently
$$
           (f_c^h(z))^{q/2^h}=\sum_{j\ge0}D_j(c)z^{q-j},
                \qquad \deg D_j\le\lfloor j/2\rfloor .
$$
This follows by the generalized binomial theorem after removing the leading monomial. Substitute $z=P_r(c)$. The polynomial part in $z$ cannot contribute to the coefficient of $c^{-1}$. For $j=q+l$, $l\ge1$, the largest power of $c$ is at most $(q+l)/2-l2^r$. This is less than $-1$ whenever (4) fails. By [LaplaceStep §1](LaplaceStep.md#1-the-transform-at-zero),
$$
        -q2^r b_{h+r,q2^r}=[c^{-1}]P_{h+r}(c)^{q/2^h}=0
$$
in that case. This also proves the same cutoff for $b_{q2^r}$ by stabilization.

In particular the low exponents are an exact repetition. For odd $q$ put
$$
             U_q=\sum_{r\ge0}e_{q2^r},\qquad
             \sum_{q\ {\rm odd}} U_q=1-a.
$$
For $q/2^h<1$ we have $W_{q/2^h}=U_q$ exactly, since $m<d$ is in the stabilized range. The $U_q$ are finite rational sums by (4). This calculation uses diagonal squares. The [earlier dyadic sums](DyadicSquares.md) involved ordinary Laurent products.

## 4. The periodic function and the first two corrections

Extend the repetition to every positive dyadic exponent by setting $\widetilde W_{q2^j}=U_q$ for odd $q$, $j\in\mathbb Z$. Put
$$
       T(L)=\sum_{\alpha\in\mathcal D} \alpha\widetilde W_\alpha e^{-L\alpha},
       \qquad \mathcal P(y)=2^y T(2^y).
$$
This series converges locally normally in $\Re L>0$ by the dyadic sum estimate. We have
$$
 \boxed{\displaystyle
       S(L)=\frac{\mathcal P(\log_2 L)}{L}
           -\frac9{64}e^{-L}-\frac{63}{1024} e^{-3L/2}
                         +O(e^{-7L/4}).}                             \tag{5}
$$
Here $\mathcal P$ is real analytic, one-periodic and nonconstant. Moreover
$$
             \int_L^{2L} T(x)\,dx
                 =(\log 2)\int_0^1\mathcal P(y)\,dy=1-a.           \tag{6}
$$
In fact $T(2L)=T(L)/2$, and the integral telescopes for each $q$ by positivity. Equivalently, each half-open interval $[b,2b)$ contains one copy of each $U_q$. In particular the sum of the original $W_\alpha$ for $1/2\le\alpha<1$ is exactly $1-a$.

To check nonconstancy, the $k$th Fourier coefficient, $\omega_k=2\pi k/\log 2$, is
$$
       \widehat{\mathcal P}(k)=\frac{\Gamma(1-i\omega_k)}{\log 2}
                          \sum_{q\ {\rm odd}} U_q q^{i\omega_k}.       \tag{7}
$$
This follows by unfolding each positive dyadic sum, using $x=q2^{y+j}$. The gamma function has no zeros. The remaining factors are Fourier coefficients of the finite measure of masses $U_q$ at $-\log_2 q$ modulo one. This measure has an atom of mass $U_1=1/64+1/8=9/64$ at zero by (4). Its Fourier coefficients cannot all vanish away from zero, by uniqueness of Fourier coefficients of finite measures.

For (5) the difference $W_\alpha-\widetilde W_\alpha$ vanishes below one and equals $-9/64$ at one. Between one and two it vanishes except possibly at
$$
                         \alpha=2-2^{-h},\qquad h\ge1 .
$$
Indeed if $q<2^{h+1}-1$ is odd it is at most $2^{h+1}-3$, and stabilization applies for every $r$. At $q=2^{h+1}-1$ only $r=0,1$ may differ. In fact for $d=2^h$ the exact correction here is
$$
 W_{2-1/d}-U_{2d-1}
     =(2d-1)\left(\frac{b_{4d-2}-b_{2d-1}/2}{d}+\frac{3}{16d^2}\right).
$$
Indeed at index $2d-1$ equation (5) of LaplaceStep adds $1/(4d)$ to the inverse coefficient, using $[u]H(u)^{-1/d}=-1/2$. At index $4d-2$ and degree $2d$ it adds $-1/(4d)$. Both resulting values are stabilized. Squaring at these two positions proves the correction. In particular at $3/2$ the difference is
$$
 3\big((-1/128)^2-(15/128)^2\big)+6\big((1/16)^2-(-1/16)^2\big)
                      =-21/512.
$$
This uses the first two inverse steps in [LaplaceStep §4](LaplaceStep.md#4-reconstruction-and-a-rule-between-successive-transforms). All remaining terms have exponent at least $7/4$. Their total is $O(e^{-7L/4})$ by absolute convergence at any fixed $L_0>\log 4$. This proves (5).

## 5. Removing the extra Laplace integration

The positive sum itself obeys the same leading law. Let $g(z)=1/\Gamma(1+z)=\sum_{j\ge0}g_j z^j$ and $N=\lfloor L\rfloor$. Then
$$
 \begin{aligned}
 J(e^{-L})={}&\sum_{j=0}^{N}g_j(-1)^j T^{(j)}(L)
                   -\frac9{64}e^{-L}\\
             &-\frac{63}{1024\,\Gamma(5/2)}e^{-3L/2}
                   +O(e^{-7L/4}).                                    \tag{8}
 \end{aligned}
$$
In particular $J(e^{-L})=\mathcal P(\log_2 L)/L+O(L^{-2})$. These statements concern the sum over all levels, with no regularity hypothesis on the boundary of $M$.

Indeed replace $W$ by $\widetilde W$ in (3) and use the same two corrections and tail bound as in (5), with the bounded factor $g(\alpha)$ on the positive real axis. On $\alpha\le3$, Cauchy's estimate on the circle of radius four gives Taylor remainder $O((\alpha/4)^{N+1})$. Since
$$
 \sup_{\alpha>0}(\alpha/4)^{N+1} e^{-(L-1)\alpha}
       =\left(\frac{N+1}{4e(L-1)}\right)^{N+1}
       =O(e^{-2L}),
$$
its integrated contribution is at most $O(e^{-2L}) T(1)$. On $\alpha>3$, both $g$ and its Taylor polynomial are bounded by $C(N+1)\max(1,(\alpha/4)^N)$. The same estimate with $N$ in place of $N+1$ treats the second term and $e^{-3(L-1)}$ treats the first. Differentiating $T$ a finite number of times is justified by absolute convergence. The leading law also follows directly from $g(\alpha)=1+O(\alpha)$ and $-T'(L)=O(L^{-2})$.

## 6. One exact integral of the summed displacement

There is no limit over scales in the following identity. For real $R>2$ put $J^{[R]}(u)=J(u/R^2)$ and define the positive operator
$$
        (C H)(u)=\frac1{\sqrt{\pi}}\int_0^\infty e^{-z^2} H(2z\sqrt u)\,dz .
$$
This is the effect on jumps of the pure-square step. Duplication of gamma gives
$$
                C\!\left(\frac{u^x}{\Gamma(x)}\right)
                              =\frac{u^{x/2}}{\Gamma(x/2)}
                    \qquad (x>0).
$$
For the scaled function the exact identity is
$$
 \boxed{\displaystyle
        1-a=\int_0^\infty e^{-u}
                \left(J^{[R]}(u)-(C J^{[R]})(u)\right)\frac{du}{u}.}    \tag{9}
$$
Here the two integrals taken individually diverge. The difference converges absolutely. In fact the coefficient of $u^\alpha/\Gamma(\alpha)$ in the difference is
$$
              W_\alpha R^{-2\alpha}-W_{2\alpha}R^{-4\alpha}.         \tag{10}
$$
For $0<\alpha<1/2$ we have $W_{2\alpha}=W_\alpha$, so the absolute sum of these coefficients is bounded by $2(\log R)\sum_{\alpha<1/2}\alpha W_\alpha<\infty$. For $\alpha\ge1/2$ the absolute sum is finite by (3) at $L=2\log R$. Thus the integral is the sum of (10). Along $\alpha=q2^j$ it telescopes to $U_q$, since the terms at the high end tend to zero. This proves (9). The unpaired integral diverges already from $q=1$.

More precisely let $J^{[R]}_n(u)=J_n(u/R^2)$ and $J_0=0$. Then
$$
       \sum_{n\ge0}\int_0^\infty e^{-u}
              |J^{[R]}_{n+1}(u)-(C J^{[R]}_n)(u)|\frac{du}{u}
                       <\infty .                                   \tag{11}
$$
At the shared exponent $\alpha=m/(2d)<1/2$ the coefficients differ only by the scaling factor for $d\ge2$, since $m<d$. For the remaining terms absolute convergence follows from (3), as in (10). Thus one can sum the **actual changes between successive transforms** before integration. In contrast, integrating each within-level difference $J^{[R]}_n-CJ^{[R]}_n$ gives zero, and that rearrangement cannot be made absolutely.

To test independence, evaluate an entire increment in (11) without the absolute value. It equals
$$
       R^{1/d}-A_{n+1}(R^2)-R^{2/d}+A_n(R^2)
$$
by (2) or the univalent area formula. These increments telescope to $1-a$, since the filled lemniscates decrease to $M$. This also shows exactly where this use of the recurrence fails to determine its own scalar. The infinite sum in (9) is essential to this derivation.

[Exact tests](check_laplace_jumps.py) check the cutoff, stabilized weights and first exceptional corrections by rational arithmetic.
