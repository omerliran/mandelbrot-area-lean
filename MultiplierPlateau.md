# A fixed change at the half iterate and a two-scale limit

1 January 2027. Informal proof. With $M_{r,k},R_n,A_n$ from [TraceProjection](TraceProjection.md), make a change to one summand at even indices,
$$
 R_n^\circ=R_n+\frac{\mathbf1_{2\mid n}}n
       (M_{n/2,4}-M_{n/2,2}),\qquad A_n^\circ=\int_B R_n^\circ\,dm .
                                                                    \tag{1}
$$
The parenthesis is unused at odd $n$. Only the derivative power changes. Both terms use fixed points of $f_c^{n/2}$. As in [DoublingCorrection §1](DoublingCorrection.md), their integrals are algebraic mixed sums at roots of unity. In this version the first discrete Fourier mode of [TraceSpectrum](TraceSpectrum.md) gives an ordinary difference at two scales.

## 1. Absolute control on each doubling interval

Use $a_p,a,B_p(k),C_{p,j}$ as in [TraceSpectrum §1](TraceSpectrum.md). Define
$$
 A_n^0=\sum_{pk=n}(1-1/k)a_p,\qquad
 \delta_n=A_n^\circ-A_n^0 .
$$
For every $p\mid n/2$ a period-$p$ cycle gives $p$ pointed terms at both powers in (1). Its two denominators involve exponents $2k,k$ where $k=n/p$. Thus
$$
 A_n^\circ=\sum_{pk=n}\left((1-1/k) B_p(k)
                  +\frac{\mathbf1_{2\mid k}}k(B_p(2k)-B_p(k))\right).
$$
At $k=2$ just $B_p(4)/2$ remains. The constant-mode approximation is still $(1-1/k)a_p$ for every $k$. All nonzero weights have quadrature order at least three. By [DoublingCorrection (5)](DoublingCorrection.md) the absolute error per term is $O(\tau^{-k} W_p)$ for $\tau>1$, with $\sum_{Y<p\le2Y}W_p$ bounded and tending to zero as $Y\to\infty$. Summing first with $Y=X/k$, then using geometric domination, gives
$$
 \boxed{\displaystyle
           \lim_{X\to\infty}\sum_{X<n\le2X}|\delta_n|=0.}            \tag{2}
$$

## 2. Compact weights and Laplace weights

Let $\xi$ be a root of unity of order $d$. Write $L_d=\sum_{d\mid p}a_p$ for the resonant mass. Suppose $\chi$ on $[0,\infty)$ is continuous, piecewise $C^2$ with finitely many pieces, bounded one-sided derivatives through order two and exponential decay of the function and both derivatives at infinity. Assume
$$
             \chi(0)=0,\qquad \int_0^\infty\chi(u)\,du=0 .
$$
Then
$$
 \boxed{\displaystyle
 \lim_{X\to\infty}\sum_{n\ge1}\chi(n/X)\xi^n A_n^\circ
          =-L_d\int_0^\infty\chi(u)\frac{du}{u}.}                    \tag{3}
$$
The error $\delta_n$ disappears by splitting $n/X$ into dyadic intervals and using (2). The suprema of $|\chi|$ on these intervals are summable by vanishing at zero and decay at infinity.

For $A_n^0$ use $Y=X/p$. The test on a single period is
$$
            \sum_{k\ge1}\chi(k/Y)\xi^{pk}(1-1/k).
$$
The term without $1/k$ tends to zero. To see it, split $k$ into residue classes modulo $d$. On each class the sum is $(Y/d)\int\chi+O_{\chi,d}(1/Y)$ for $Y\ge1$. Indeed the shifted trapezoid formula has error $O((d/Y)^2)$ before dividing by the mesh, by bounded variation of the derivative. Extend by zero on the negative line to include the initial endpoint. The $1/k$ term is an ordinary Riemann sum for $\chi(u)/u$ using the same classes. It contributes the integral precisely at $\xi^p=1$ and zero otherwise. Both terms are bounded uniformly at $Y\ge1$ by these estimates, and at $Y<1$ by exponential decay. Dominated convergence against $a_p$ proves (3).

In particular the following purely algebraic sums have a limit with no growing normalization other than the polynomial weight itself,
$$
 \boxed{\displaystyle
       a=\lim_{N\to\infty}\frac6{N^3}
                   \sum_{n<N}n(N-n)(2n-N)A_n^\circ .}              \tag{4}
$$
Indeed $\chi(u)=6u(1-u)(2u-1)$ on $[0,1]$, zero elsewhere, has integral zero and $\int\chi(u)du/u=-1$.

For an integer $m\ge1$ let $\phi(u)=(1-u)_+\cos(2\pi m u)$ and $S(X)=\sum_{n\ge1}\phi(n/X)A_n^\circ$. Each $\lambda>1$ gives
$$
             S(N)-S(\lfloor\lambda N\rfloor)\longrightarrow
                    a\log\lambda .                                 \tag{5}
$$
Apply (3) to $\phi(u)-\phi(u/\lambda)$. Both ordinary integrals vanish by integer frequency. The integral against $du/u$ is $-\log\lambda$ by cancellation away from zero and $\phi(0)=1$. The estimates hold uniformly for $\lambda$ in a compact subset of $(1,\infty)$ since the derivative variations and decay bounds are uniform and the Riemann sums have uniform errors. Thus one may replace $\lambda$ by $\lfloor\lambda N\rfloor/N$.

For $H^\circ(z)=\sum_{n\ge1}A_n^\circ z^n$ and $F_\xi(t)=H^\circ(\xi e^{-t})$ use the weights $u(u-2)e^{-u}$ and $e^{-u}-3e^{-2u}+2e^{-4u}$ respectively. They have zero ordinary integral, and (3) yields
$$
 \boxed{\begin{aligned}
 \lim_{t\downarrow0}(t^2 F_\xi''(t)+2t F_\xi'(t))&=L_d,\\
 \lim_{t\downarrow0}(F_\xi(t)-3F_\xi(2t)+2F_\xi(4t))&=L_d\log2.
 \end{aligned}}                                                     \tag{6}
$$
At $\xi=1$ all the periods contribute. The differential operator kills both the simple pole and an arbitrary additive constant. It takes $\log t$ to one.

## 3. What the unmodified Laplace trace gives

Set $H(z)=\sum_{n\ge1}A_n z^n$. At a root of unity $\xi$ of order $d$, write $D_d=\sum_{d\mid p}a_p/p$. Then
$$
 \boxed{\displaystyle
 \Re H(\xi e^{-t})=\frac{D_d}{t}+L_d\log t+o(\log(1/t)).}           \tag{7}
$$
Indeed the series for $A_n^0$ is
$$
      \sum_p a_p\left(\frac{z^p}{1-z^p}+\log(1-z^p)\right).
$$
For $d\mid p$ the first kernel at $z=\xi e^{-t}$ differs from $1/(pt)$ by at most one. Otherwise it is bounded in terms of $d$. The real logarithm divided by $\log t$ tends to one for the resonant periods and zero otherwise, with a uniform bound since $1-e^{-t}\le |1-z^p|\le2$. Apply dominated convergence. The residual has real part $o(\log(1/t))$ uniformly in the argument by [TraceSpectrum (2)](TraceSpectrum.md). In fact $r^n$ is a convex combination of $(1-n/N)_+$ with weights $N(1-r)^2r^{N-1}$, and the weighted mean of $\log(2N)$ is $O(\log(1/t))$ at $r=e^{-t}$ by Jensen. This proves (7). The real expansion alone cannot be differentiated to infer (6).

The two coefficients satisfy the exact relation
$$
 \boxed{\displaystyle L_d=d\sum_{r\ge1}\varphi(r)D_{dr},
          \qquad a=\sum_{r\ge1}\varphi(r)D_r .}                      \tag{8}
$$
To check it insert $D_{dr}$ and use $\sum_{r\mid p/d}\varphi(r)=p/d$ for $d\mid p$. The terms are nonnegative. Thus the coefficient at one is the total of the leading pole coefficients at all roots of unity, counting each root once. Every $D_d>0$ since there are components of every period, so $H$ has a natural boundary. For existence, $f_c^p(0)$ is monic in $c$ of degree $2^{p-1}$, simple-rooted by reducing its derivative modulo two. For $p\ge2$ even counting all degrees up to $\lfloor p/2\rfloor$ gives fewer roots than this, so some have exact period $p$.

For the unmodified sequence the difference between the left side of (3) with $A_n$ and its predicted limit is precisely
$$
       -\sum_{p\ge1}\chi(2p/X)\xi^{2p} C_{p,2}+o(1)
$$
by [TraceSpectrum (3)](TraceSpectrum.md). The signed estimate there need not by itself force this expression to vanish. The change in (1) removes the obstruction. Evaluating the surviving coefficient by (8) still asks for a sum over all orders.
