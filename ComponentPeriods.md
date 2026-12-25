# Why a finite block of higher-period components cannot give an algebraic multiple of π

**Informal result, December 25, 2026.** Let $U_1,\ldots,U_k$ be attracting components of the Mandelbrot set of periods $p_j\ge3$. For any $\alpha_j\in\overline{\mathbb Q}$ put
$$
 S=\sum_{j=1}^k\alpha_j |U_j| .
$$
Then either $S=0$ or $S\notin\overline{\mathbb Q}+\pi\overline{\mathbb Q}$. In particular every nonempty finite sum of these areas divided by $\pi$ is transcendental. This argument uses a deep theorem on periods that has not been formalized here. It says nothing about passage to an infinite sum.

## Proof

For a component $U$ of period $p$ let $g_U$ be the inverse multiplier, holomorphic on a neighborhood of the closed disk by the [analytic collar](MandelbrotArea/AnalyticCollar.lean). Its image of the open disk is $U$ and it is injective there. The radius may depend on $U$. Let $N$ count all components of this period. For every positive integer $j$ the power sum
$$
 s_j(w)=\sum_{\operatorname{per}(U)=p}g_U(w)^j
$$
is a rational-coefficient polynomial in $w$ of degree at most $\lfloor 2j/p\rfloor$. See [the formal power-sum identity](MandelbrotArea/RadialSumMovingPower.lean). Newton's identities give
$$
 Q_p(w,X)=\prod_{\operatorname{per}(U)=p}(X-g_U(w))
        =X^N+\sum_{j=1}^N a_j(w) X^{N-j}
$$
with $a_j\in\mathbb Q[w]$ and $\deg a_j\le\lfloor 2j/p\rfloor$. Indeed $j a_j=-\sum_{i=1}^j a_{j-i}s_i$ with $a_0=1$. These identities extend across a common collar by analyticity. Monicity rules out a pole over a finite $w$. At infinity each root is $O(|w|^{2/p})$ since the polynomial made monic after setting $X=|w|^{2/p}Y$ has bounded coefficients.

Consider the component traced by the annulus around the unit circle in the finite cover of $\mathbb G_m$ given by
$$
 Q_p(w,c)=0,\qquad Q_p(1/w,d)=0,\qquad
 c=g_U(w),\quad d=\overline{g_U(1/\bar w)}
$$
where the final two equations select the branch. Take its smooth projective normalization $C$ over $\overline{\mathbb Q}$. The polynomial equations are rational and each irreducible component is defined over $\overline{\mathbb Q}$. The analytic annulus graph lies in one component by analytic continuation and lifts to the normalization. Over the nonsingular part this lift is unique, and isolated punctures extend by finiteness. The $w$ coordinate ensures that the lifted unit circle is a closed loop $\gamma$.

On $C$ the algebraic differential $\omega=d\,dc$ is of the second kind, meaning that every residue vanishes.

* At $w=\infty$ of order $e$, $c$ has pole order $m\le 2e/p<e$, taking $m=0$ when $c$ is regular. Since every branch of $Q_p$ at zero is holomorphic, $d=d_0+O(t^e)$ for a local parameter $t$. Thus $\omega$ is the sum of an exact differential $d_0\,dc$ and a regular differential $(d-d_0)\,dc$.
* Over $w=0$ of order $e$ one has $c=c_0+O(t^e)$ and $d$ has pole order at most $\lfloor2e/p\rfloor<e$. The differential is regular.
* At any finite nonzero $w$ both $c$ and $d$ are regular, even at ramification points.

Branch collisions at $w=0$ cause no problem. The factorization into holomorphic germs forces any root germ on the normalization to equal one of the $g_U(w)$ since the ring of holomorphic germs on a smooth curve has no zero divisors.

The change of variables formula on the open disk and Green's formula, or equivalently the power series area formula, give
$$
 \int_\gamma \omega=\int_{|w|=1}\overline{g_U(w)}g'_U(w)\,dw=2i|U| .
$$
The residue exact sequence places the de Rham class of $\omega$ in $H^1_{\rm dR}(C)$ of the proper curve. Hence the integral is an ordinary period of its Jacobian up to algebraic coefficients, by the Abel–Jacobi isomorphism in degree one. For a finite collection of components take the product $A$ of the associated Jacobians. Then $2iS$ belongs to the $\overline{\mathbb Q}$-span of the periods of $H^1(A)$.

By [Huber and Wüstholz, Theorem 16.2 and its proof](https://arxiv.org/pdf/1805.10104#page=164), applied to $[\mathbb Z\to0]\times[0\to\mathbb G_m]\times[0\to A]$, the algebraic, Tate and abelian period spaces form a direct sum. The first two supply $\overline{\mathbb Q}$ and $2\pi i\overline{\mathbb Q}$. The abelian space therefore meets $\overline{\mathbb Q}+\pi\overline{\mathbb Q}$ only in zero. This proves the assertion.

## Scope

The strict pole inequality is where $p\ge3$ enters. The cardioid and period-two disk have areas $3\pi/8$ and $\pi/16$. Adding them to a nonzero block from higher periods preserves the obstruction. This rules out a term-by-term evaluation by algebraic multiples of $\pi$ and any finite grouping that produces such multiples. It does not rule out cancellations involving infinitely many periods, linear dependence among different component areas, or evaluations involving other constants such as special values of Gamma and zeta. No degree of confidence about nonexistence of a closed form for the full sum follows from this theorem.

## The same obstruction on the outside

Let $P(c)=f_c^n(0)$ for $n\ge2$ and $R>0$ such that $R^2$ is an algebraic integer, for example $R=2$. Then the area of $\{|P|\le R\}$ belongs to the same abelian period space and its ratio to $\pi$ is transcendental.

The polynomial $P$ is monic of degree $D=2^{n-1}$ with integer coefficients and $P'\equiv1\bmod 2$. Indeed $P_{n+1}=P_n^2+c$. All its roots are simple, since a common root of $P$ and $P'$ would be an algebraic integer annihilating a polynomial congruent to 1 modulo 2. Moreover no critical value has complex modulus $R$. If $P'(a)=0$, work in a number field containing $a,\bar a,R^2$ and take any valuation above 2. Neither $a$ nor $\bar a$ can be integral at this place by the derivative congruence. By monicity, both $P(a)$ and $P(\bar a)$ have negative valuation. Their product $|P(a)|^2$ therefore cannot be $R^2$. Thus the boundary is smooth.

On the projective normalization of $P(c)P(d)=R^2$, as $c\to\infty$ one has $d=d_0+O(c^{-D})$ with $d_0$ a simple root of $P$. The same estimate holds with $c,d$ reversed. It follows just as above that $d\,dc$ has zero residues. The boundary with $d=\bar c$ is a closed oriented cycle in the smooth locus, so its integral gives twice $i$ times the area. If the algebraic curve has several components, take the product of their Jacobians. The abelian period theorem applies once again. This conclusion concerns smooth polynomial lemniscates. It makes no assertion about grid approximations or the limit as $n\to\infty$.
