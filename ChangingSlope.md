# Varying the parameter at every level without crossing the slope gap

Informal proof, December 29, 2026. We use the rational recurrence (5) of [Orders](Orders.md). In the constant-slope family there is a gap between $1/2$ and $1$ where the inverse has infinite Dirichlet energy. Here is a path through a larger family. It gives a summation at the desired parameter using the recurrence, with a precise limitation on what it buys.

## 1. A summable array of rational numbers

Consider two complex inputs $\alpha,\delta$. For $d_j=2^j$ put
$$
      a_j=\alpha^{2d_j-1}+\delta,\qquad
      R_0(x)=x,\qquad R_{j+1}(x)=R_j(x)^2+a_j x.
$$
Let $X(w)=w+\sum_{n\ge0}b_n(\alpha,\delta)w^{-n}$ be the inverse germ of the normalized limit of $R_j^{1/d_j}$. Its individual coefficients are polynomials, obtained by finitely many expansions at infinity. For small $\delta$ at fixed $|\alpha|<1$ put
$$
                  B(\alpha,\delta)=\sum_{n\ge1}n b_n(\alpha,\delta)^2 .
$$
There is no conjugation here. With $a=|M|/\pi$ and the usual Laurent coefficients $b_n$ of $\Psi$, one has
$$
     X(w)|_{\delta=0}=\alpha\Psi(w/\alpha),\qquad
     B(\alpha,0)=\sum_{n\ge1} n b_n^2\,\alpha^{2n+2}.                \tag{1}
$$
Indeed $R_j(x)=\alpha^{d_j}P_j(x/\alpha)$ at $\delta=0$, where $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$. Take the removable values at $\alpha=0$.

Let
$$
 \alpha(t)=t(1+t)/2,\qquad
 \delta(t)=\epsilon t\exp(1-(1-t)^{-1/2})
$$
with any sufficiently small positive rational $\epsilon$. Define $e_m=[t^m]B(\alpha(t),\delta(t))$. Then
$$
   \boxed{\displaystyle
    \sum_{m\ge0}|e_m|<\infty,\qquad \sum_{m\ge0}e_m=1-a.}           \tag{2}
$$
Every $e_m$ is rational and can be computed by a finite recurrence. At any fixed order, the large levels all have the **same** nonzero formal input $\delta(t)$, so infinitely many Laurent frequencies can enter before summing at that order. For example
$$
                  e_2=\epsilon^2/3
$$
because the change in $\alpha$ at order one affects only the constant Laurent term.

In fact let $e_m^0=[t^m]B(\alpha(t),0)\ge0$. For every fixed $k\ge0$ we have
$$
 e_m-e_m^0=O_k((1+m)^{-k}),\qquad
                       \sum_{m\ge0}m^k(e_m-e_m^0)=0,               \tag{3}
$$
using weight one for $k=0$. Thus the signed change from the ordinary smoothed area series has all polynomial moments zero. The procedure controls all late levels at once. It leaves the part (1) carrying the unknown total mass.

## 2. The estimate needed for convergence

Here are details proving that for some absolute $b>0$, $\eta>0$, the coefficient vector
$$
          V(\alpha,\delta)=(\sqrt n\, b_n(\alpha,\delta))_{n\ge1}
$$
is bounded and holomorphic into $\ell^2$ on
$$
        |\alpha|<1,\qquad |\delta|<\eta(1-|\alpha|)^b .              \tag{4}
$$
We need polynomial control in $h=1-|\alpha|$ as the collar shrinks. Constants in the proof are absolute. We write $O(h^{-C})$ for a polynomial bound, allowing the exponent to increase between uses.

On a late tail $j\ge l$ where $|a_j|\le1/256$, and for $|x|\le4$, define
$$
 U_j(x,u)=\sqrt{U_{j+1}(x,u^2)-a_j x u^2},\qquad |u|\le1 .
$$
The solution in $\sup_j\|U_j-1\|_\infty\le1/8$ exists uniquely by the contraction in [Orders §3](Orders.md#3-convergence-and-the-distinction-between-the-two-orders-of-summation). One can iterate from the constant sequence one. The functions are holomorphic in the parameters, continuous in $u$ up to the boundary, uniformly Hölder of exponent $3/4$ and analytic inside. The same estimates for parameter derivatives on smaller parameter disks follow by Cauchy's formula. In particular
$$
                U_j(x,u)=1+O(\sup_{k\ge j}|a_k|).
$$
Indeed one applies the strict contraction to the difference from the constant sequence.

Choose $D=2^l$ with $20/h\le D<40/h$. For $|w|=1$ solve
$$
       F(x,w)=R_l(x)-w^D U_l(x,w^{-D})=0.                            \tag{5}
$$
At $\delta=0$ a solution is $x_0=\alpha\Psi(w/\alpha)$ with $x_0=w$ for $\alpha=0$. We give the bounds justifying this identity and a uniform inverse.

For $|w|\ge1$ and $\alpha\ne0$, $|P_j(\Psi(w/\alpha))|\le1+|w/\alpha|^{d_j}$. In fact once $|c|>2$ the orbit starting at $c$ is increasing in modulus. For $|c|\le2$ and $|P_j|>2$ one has $|P_j|\ge |c|$ as well. In either case after exceeding two, $|P_{j+1}|-1\ge(|P_j|-1)^2$, which gives the bound by taking escape rates. Thus
$$
               |R_j(x_0)|\le|\alpha|^{d_j}+|w|^{d_j}.
$$
In particular on the circle $|x_0|,|R_j(x_0)|\le2$ and $|x_0'(w)|\le C/h$ by Cauchy's formula on the disk of radius $h/2$ (use $|x_0|\le |\alpha|+|w|$ for all $|w|>|\alpha|$). For $\delta=0$ equation (5) at $x_0$ holds first near infinity by the inverse germ, then throughout $|w|\ge1$ by continuation. The tail construction at $x=x_0(w)$ is valid even there, since $|x_0(w) w^{-2d_j}|\le2$.

At $\delta=0$ and $|x|\le4$, $U_l(x,u)$ actually extends to $|u|\le2$ with $|U_l-1|<10^{-6}$. In the contraction use the successive radii $2^{d_j/D}$, since
$$
 |a_j x|2^{2d_j/D}\le4\exp\big(1-(40-2\log 2)d_j/D\big).
$$
Thus $\partial_u U_l$ is small at $|u|=1$. Differentiating (5) along $x=x_0(w)$ gives
$$
  |F_x(x_0,w)x_0'(w)|=
       D|U_l-u\,\partial_u U_l|\ge D/2,\quad u=w^{-D}.
$$
In particular $|F_x(x_0,w)|$ has a uniform positive lower bound.

For $|\delta|,|x-x_0|\le c h^C$ with $C$ sufficiently large and $c$ small, all $R_j(x)$ stay within one of their unperturbed values through $j=l$. Indeed up to the first failure the errors satisfy $e_{j+1}\le5e_j+|x-x_0|+3|\delta|$, and $5^l$ is bounded by a fixed power of $40/h$. Cauchy's inequalities thus bound the first and second derivatives of $F$ in $x,\delta$ by $O(h^{-C})$ on a half-size neighborhood, increasing $C$ if needed.

Take a radius $\rho=c_2 h^{C_2}$ small enough for $F_x$ to differ from its base value by less than one quarter of the lower bound throughout $|x-x_0|,|\delta|\le\rho$. Then on $|x-x_0|=\rho$ and $|\delta|\le c_3 h^{C_3}$, after a further polynomial reduction of the latter radius, the linear term $F_x(x_0,w)|_{\delta=0}(x-x_0)$ dominates the remaining terms by a factor of two. Rouché's theorem gives a single nearby solution $x(w)$, holomorphic in $\delta$ and locally in $\alpha$. These solutions agree for overlapping choices of $l$. Indeed a solution at one index satisfies the next equation after squaring, and uniqueness of the germ at zero and continuation in $\delta$ identify them. The estimates also work on open neighborhoods of the dyadic cutoffs, by allowing $19/h<D<41/h$ and slightly enlarging constants.

The solution has $3/4$ Hölder norm $O(h^{-C})$ on the circle. For instance with $y=x-x_0(w)$, use the argument principle to recover $y$ as the integral of
$$
             \frac{y F_x(x_0(w)+y,w)}{F(x_0(w)+y,w)}
                                    \,\frac{dy}{2\pi i}
$$
on $|y|=\rho$. The denominator has modulus at least a fixed constant times $\rho$. The numerator and denominator have polynomial Hölder bounds by the bounds just proved and $|w^D-v^D|\le D|w-v|$. More explicitly, for $|w-v|$ small enough that the two base points are within one quarter of the original Cauchy radius, use the parameter derivative bounds and the tail Hölder bound at fixed $x$. For larger distances the supremum bound suffices, since $|x_0'|\le C/h$.

For both inputs near zero we can solve the tail equations all the way back to index zero, obtaining $x=w U_0(x,w^{-1})$. More precisely put $u=1/w$, $x=w y$ and replace $a_j x u^{2d_j}$ by $a_j y u^{2d_j-1}$ in the recursion for the normalized tail values. On $|u|\le1$, $|y|\le2$ they are close uniformly to one. The equation $y=U_0$ in these variables then has a unique near-one solution by Rouché's theorem. It is analytic in $u$ inside the disk and continuous on its closure. This gives the actual inverse germ since the iterated values are $w^{d_j}$ times bounded factors close to one. On $|w|=1$ it solves (5), so the solutions agree by their germs when both parameters are small. All Fourier coefficients of $x(w)$ are holomorphic in the connected parameter domain just constructed. Thus they are the Laurent coefficients of $X$ throughout by the identity theorem. Here the coefficients of the inverse germ are polynomial because the tail insertion at level $j$ carries $u^{2d_j-1}$, as the same recursion shows.

The Hölder estimate and [Orders §3](Orders.md#3-convergence-and-the-distinction-between-the-two-orders-of-summation) give $\|V\|\le C h^{-C}$ in this domain. Holomorphy follows from local boundedness and coordinatewise holomorphy, or Cauchy's formula with finite projections. At $\delta=0$ the bound is one by (1) and the area theorem. Cauchy's estimate in $\delta$ now gives a uniform bound of two on reducing the radius once more by a fixed power of $h$ and a constant. This proves (4).

## 3. Evaluating the coefficients and the endpoint

For $|t|\le1$, $t\ne1$, write $d=|1-t|$. Then
$$
  1-|\alpha(t)|\ge 1-|(1+t)/2|\ge d^2/8,\qquad
  |\delta(t)|\le e\epsilon\exp(-1/\sqrt{2d}).
$$
The second estimate also holds for every fixed derivative after multiplication on the right by a constant and a power of $d^{-1}$. Choose $\epsilon$ small enough that the curve stays in the half-size $\delta$ disks of (4). The function
$$
              J(t)=B(\alpha(t),\delta(t))-B(\alpha(t),0)
$$
is analytic past the unit circle except possibly at one. In fact all derivatives of $J$ tend to zero there faster than any power of $d$. To see this, factor the difference as $\delta(t)$ times a holomorphic divided difference. This divided difference and its derivatives have polynomial bounds in $h^{-1}$ by Cauchy's estimates on polydisks of radii comparable to $h$ in the first variable and $h^b$ in the second, with sufficiently small absolute proportionality constants. Use the bound $|B|\le4$ from (4).

Consequently $J$ has smooth boundary values, with all derivatives zero at one. Repeated integration by parts gives the rapid coefficient decay in (3). Applying $(t\partial_t)^k$ at one gives the moment identities by absolute convergence. By (1) the series for $B(\alpha(t),0)$ has nonnegative coefficients and converges at one to $1-a$. This proves (2).

To compute $e_m$ without an infinite frequency sum use $Y(x,w)=wU_0(x,w^{-1})$ on $|w|=1$, with the parameters near zero. Lagrange inversion in the equation $X=Y(X,w)$ gives
$$
         X=\sum_{q\ge0}\frac1{q+1}[x^q]Y(x,w)^{q+1}.
$$
For instance first solve $X_v=Y(v X_v,w)$ and set $v=1$. This is legitimate near $\alpha=\delta=0$ since the equation is uniformly near the constant equation $X_v=w$ even for $|v|\le 3/2$. Each power of $x$ costs at least one order in $t$, so only $q\le m$ is necessary. In the pairing (7) of [Orders](Orders.md), for each $q,r\ge1$ with $q+r\le m$ and $q-r$ even, use (5) there with the extra weight $a_i(t)^{j+k}$ at step $i$ starting at $i=0$. Each recursive call advances to the next step even if $j=k=0$. These weights follow by expanding the square root with $a_i x$ in place of the dynamical parameter. All operations are in the ring of polynomials in $t$ modulo $t^{m+1}$. From the first $i$ with $2d_i-1>m$ onward the $a_i$ reduce to $\delta(t)$. At such a stage the answer for remaining orders $q',r'$ and offset $m'$ is exactly
$$
                    \delta(t)^{q'+r'} B_{q',r',m'}(p)
$$
with the polynomial from [Orders §2](Orders.md#2-a-polynomial-recurrence). Use the normalization in (7) there, sum the results and extract $[t^m]$. The pairing is valid termwise because $V$ is holomorphic in a neighborhood of zero and the bilinear form on $\ell^2$ is continuous. Moreover the absolute bound before (4) in [Orders §1](Orders.md#1-two-coefficients-before-summing) is still valid for weighted lists at fixed $q,r$ since $|a_i(t)|\le1$ for small $t$. All required input coefficients are rational. The [exact checks](check_slope_orders.py) compare the first six orders using the constant tail at two different switching indices.

In this particular summation, (3) shows why evaluating only the net change due to the common late perturbation cannot give the area. Its entire contribution to the sum is zero. No closed expression for (2) follows from convergence.
