# An area series with an interior evaluation point

Informal proof, December 30, 2026. Write $a=|M|/\pi$ and let $\Psi$ denote the exterior inverse of the Mandelbrot set.

Changing [the pruning probability](PruneFlow.md) makes the inverse area series diverge in every sufficiently small nonzero direction. Here we use the same tree to change **the reciprocal of the displacement from the tip**. The [sharp exterior estimate](SchurBound.md) gives a strict contraction after division by the factor vanishing there.

We obtain a two-variable Taylor series converging absolutely on a neighborhood of the closed unit bidisk, with three special values
$$
       \mathcal A(0,0)=0,\qquad
       \mathcal A(1,0)=\frac89,\qquad
       \mathcal A(1,1)=a .
$$
The first two inputs give a slit and a rational exterior map. We use a signed analytic pairing throughout. We do not assume univalence at intermediate inputs. There is an important cost to this construction. Some low coefficients are themselves infinite pairings. Section 4 determines the entire first variation and shows exactly how much information it contains.

## 1. A bounded analytic function from the positive tree correction

For $|z|<1$ put
$$
 c=\Psi(-1/z)=-1/z-f(z),\quad
 L(z)=\frac{(1-z)^2}{z},\quad H(z)=-\frac{c+2}{L(z)}
                =\frac{1-2z+z f(z)}{(1-z)^2}.
$$
Use removable values as appropriate. The [tip expansion](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) gives $H(z)\to3/2$ as $z\to1$ from the full disk. In particular $H$ is bounded. By [the displacement estimate](SchurBound.md#7-the-global-bound-and-a-half-plane-version),
$$
     1-|f(z)|^2\ge |1-z|^2/100,\qquad
     2\Re H(z)\ge101/100+|(1-z)H(z)-1|^2.                           \tag{1}
$$
Define the analytic function
$$
     h(z)=\frac{2}{H(z)}-2+z
          =z\,\frac{1-(2-z)f(z)}{1-2z+z f(z)} .
$$
Since $f(z)=1/2+z/8+O(z^2)$, $h(z)=z^2/4+O(z^3)$. On the unit circle almost everywhere,
$$
       1-|h(z)|^2=\frac{2(1-|f(z)|^2)}
                              {|1-z|^2 |H(z)|^2}.
$$
This follows by subtracting the squared moduli of the numerator and denominator. The bounded function $h$ therefore satisfies
$$
          \boxed{\displaystyle
          \|h\|_\infty\le\rho:=\sqrt{1-\frac1{50\|H\|_\infty^2}}<1.} \tag{2}
$$

### 1.1. Computation using only positive input laws

Use the [fair tree and its correction](PruneFlow.md#1-two-operations-on-the-same-tree) on the diagonal,
$$
   D(x)=D_{1/2}(x,x),\qquad B(x)=\frac{x}{2-D(x)},\qquad
   V(x)=\frac{(1-D(x))^2}{1-x}-1 .
$$
All three have nonnegative coefficients with respective sums $1,1,1/3$. They are determined by the positive recursions (1) and (3) there. At $z=B(x)$ we have $c=-2/x$, so
$$
  f(B(x))=\frac{D(x)}x,\qquad
  \boxed{\displaystyle h(B(x))=\frac{V(x)}{2-D(x)}.}                \tag{3}
$$
The second identity follows either by substitution or by using
$$
      \frac{1+zf}{1-zf}-\frac z{1-z}
           =\frac1{1+h},\qquad
      \frac1{1-D}-\frac B{1-B}=\frac{2-D}{2-D+V}.
$$
The identities hold near zero and hence throughout the input disk by the probability laws and analytic continuation. In particular $3h(B(x))$ is a probability generating function. Formula (3) gives every Taylor coefficient of $h$ by **finite rational operations**, by reverting $B$ at zero. The estimate (2) controls its continuation on the entire output disk, far beyond the part reached with $|x|<1$.

## 2. The two parameters

Put
$$
   g(z)=\frac{\lambda z-\mu h(z)}2,\qquad
   c_{\lambda,\mu}=-2-\frac{L(z)}{1-g(z)}
               =-\frac1z-f_{\lambda,\mu}(z),\qquad
   f_{\lambda,\mu}(z)=z+L(z)\frac{g(z)}{1-g(z)} .                 \tag{4}
$$
Then $c_{0,0}=-1/z-z$, $c_{1,0}=-2/(z(2-z))$ and $c_{1,1}=c$. Along each straight line in $(\lambda,\mu)$ the function $1/(c_{\lambda,\mu}+2)$ is affine. In particular taking $\lambda=1$ and varying $\mu$ interpolates between the terminal-tree comparison and the actual exterior in this coordinate.

For another description, write $x_\mu=-2/c_{1,\mu}$, and put $U(x)=x V(x)/(2-D(x))^2$. At $z=B(x)$,
$$
    x_\mu=\frac{z(2-z+\mu h(z))}{1+\mu z h(z)},\qquad
    1-x_\mu=\frac{(1-z)^2}{1+\mu z h(z)}
           =(1-x)\frac{1+U(x)}{1+\mu U(x)}.                        \tag{5}
$$
Thus one can scale the correction $U$ of mass $1/3$ in the denominator while keeping the underlying tree fixed. Changing the probability in (1) of [PruneFlow](PruneFlow.md) would change $z$ as well.

## 3. Convergence including both area parameters

For analytic series $u,v$ write $[u,v]=\sum_{n\ge1}n u_n v_n$ with no conjugation, and $\|u\|_{\mathcal D}^2=|u_0|^2+\sum_{n\ge1}n |u_n|^2$. The latter sum without the constant term equals the integral of $|u'|^2$ on the disk with normalized area. We claim that
$$
   \mathcal A(\lambda,\mu)=1-[f_{\lambda,\mu},f_{\lambda,\mu}]
$$
is holomorphic throughout
$$
                   |\lambda|+\rho|\mu|<2.                           \tag{6}
$$
Indeed $f$ has finite Dirichlet norm by the area theorem. We also have
$$
           \int_{\mathbb D}|L(z) h'(z)|^2\,dA(z)<\infty .          \tag{7}
$$
Near zero use $h=O(z^2)$. For $|z|\ge1/2$, differentiate $(1-z)^2 H=1-2z+zf$ to obtain $|(1-z)^2 H'|\le C(1+|f'|)$ by boundedness. Apply (1) and $h=2/H-2+z$ to conclude. This step retains the factor at the tip. Boundedness of a general analytic function by itself would not imply a finite Dirichlet integral.

More explicitly, for $j+k=n\ge1$ we have
$$
   \|L z^j h^k\|_{\mathcal D}\le C(n+1)\rho^k .                    \tag{8}
$$
On $|z|\ge1/2$ differentiate the product and apply (7), allowing the fixed extra factor $1/\rho$ in the constant when $k>0$. On the remaining disk use Cauchy's estimate from $|z|=3/4$, noting removability at zero. Now insert the binomial expansion in
$$
 f_{\lambda,\mu}
     =z+\sum_{n\ge1}2^{-n}\sum_{j+k=n}
                \binom nj\lambda^j(-\mu)^k L z^j h^k .             \tag{9}
$$
The sum of the norms at level $n$ is at most $C(n+1)((|\lambda|+\rho|\mu|)/2)^n$. This gives (6) and proves absolute convergence after taking **both** copies of (9) and summing all their matched frequencies. Indeed each sum of absolute frequency products with the Dirichlet weights is bounded by the product of the norms. In particular the two-parameter Taylor coefficients of $\mathcal A$ have a geometric tail by total degree at $(1,1)$.

We get $\mathcal A(1,1)=a$ by the ordinary exterior area formula. For complex parameters we use the bilinear extension above. Even for real inputs the value represents signed area unless one also shows the corresponding exterior map is univalent. None of these estimates asserts a geometric rate in the frequency of an individual Dirichlet pairing.

## 4. The entire first variation is explicit

Write $r=\lambda/2$, $k(z)=h(z)/z$. For $|r|<1$,
$$
  \boxed{\begin{aligned}
         \mathcal A(2r,0)&=\frac{4r}{(1+r)^2},\\
         \partial_\mu\mathcal A(2r,0)
            &=\frac{1-r}{1+r}\frac{d}{dr}
                         \left(\frac{1-r}{1+r}k(r)\right).
  \end{aligned}}                                                      \tag{10}
$$
In particular all the Taylor coefficients through degree one in $\mu$, at **every** order in $\lambda$, are rational and obtainable by finite series arithmetic. The linear term at the origin is $2\lambda+\mu/4$.

Indeed
$$
    f_{2r,0}=r+(1-r)^2\frac z{1-rz},\qquad
    \left.\partial_\mu f_{2r,\mu}\right|_{\mu=0}
            =-\frac12\frac{(1-z)^2}{(1-rz)^2} k(z) .
$$
Use $[f_{2r,0},v]=(1-r)^2 v'(r)$ and differentiate **in $z$ with $r$ fixed** before substituting $z=r$. Conversely
$$
      h(z)=z\frac{1+z}{1-z}\int_0^z\frac{1+r}{1-r}
                                \partial_\mu\mathcal A(2r,0)\,dr.    \tag{11}
$$
So the first variation alone determines the entire exterior map by (4). Its integral on the real radius with weight $(1+r)/(1-r)$ is zero, with the integral interpreted as a limit. Indeed $k(0)=0$ and $k(1)=1/3$ by the tip expansion.

The next term already contains an infinite square norm,
$$
        [\mu^2]\mathcal A(0,\mu)=-\frac14[Lh,Lh].                   \tag{12}
$$
The term pairing $z$ with $Lh^2$ vanishes by order at zero. More generally the whole column has just one new norm at each $r$,
$$
 [\mu^2]\mathcal A(2r,\mu)
  =-\frac14\left[\frac{Lh}{(1-rz)^2},\frac{Lh}{(1-rz)^2}\right]
    -\frac{(1-r)^2}2
              \left.\partial_z\frac{L(z)h(z)^2}{(1-rz)^3}\right|_{z=r}.
$$
The first pairing is bilinear for complex $r$. The remaining term uses only the first variation by (11).

## 5. Which data are insufficient?

The positivity in (3), the total mass $1/3$, the strict contraction (2), an arbitrarily long prescribed initial segment and the convergence region near the physical point can all persist while the area changes. Here the positivity refers to the law on the diagonal, without asserting any tree representation of the perturbed law.

Use the [controls in ReturnProcess §7.2](ReturnProcess.md#72-a-control-retaining-the-tip-asymptotic),
$$
    \Psi^\epsilon(z)=\Psi(z)+\epsilon R_0(\Psi(z)),\qquad
    R_0(c)=\frac{(c+2)^j}{c^m},\qquad j\ge3,\quad m\ge j+2.
$$
For sufficiently small real $\epsilon$ these are univalent. They keep $B^\epsilon,D^\epsilon$ positive probability generating functions, agree through arbitrarily many initial coefficients by choosing $m$ large and have nonconstant normalized area as a function of $\epsilon$. The displacement estimate (1) persists with $1/100$ decreased to $1/200$ and $101/100$ decreased to $201/200$. In fact $|c|$ is bounded below away from zero, and near $z=1$ the perturbation of $f$ is $O(|\epsilon||1-z|^{2j})$. The same boundary argument as before gives uniform strict contraction, possibly with $\rho$ closer to one.

To check the extra positivity, on a fixed sector $|\arg(1-x)|\le\vartheta$ with $\pi/2<\vartheta<2\pi/3$ near one the inverse at $-2/x$ changes its input by $O(|\epsilon||1-x|^j)$. The expansion $1-D=O(|1-x|^{1/2})$ and Cauchy's estimate on a slightly larger sector give
$$
    D^\epsilon-D=O(|\epsilon||1-x|^{j-1/2}),\qquad
    V^\epsilon-V=O(|\epsilon||1-x|^{j-1}).
$$
Consequently the coefficient change in $V$ at $n$ is $O(|\epsilon|n^{-j})$ by the indented Cauchy contour of ReturnProcess §7.2. In detail, use $|1-x|=1/n$ for the small arc and integrate $v^{j-1}e^{-cnv}$ on the rays $1-x=v e^{\pm i\vartheta}$. A remaining compact outer arc costs exponentially little, using analytic continuation and uniform $O(|\epsilon|)$ change there. But [the positive recursion (3)](PruneFlow.md#2-a-positive-recursion-for-the-entire-gap-law) gives coefficientwise
$$
      V(x)\ \succeq\ \frac{x^2}8\left(1+\frac{D(x)}4\right).
$$
The coefficients of $D$ are strictly positive above zero and asymptotic to $n^{-3/2}/\sqrt{3\pi}$ as in ReturnProcess. Hence the coefficients of $V^\epsilon$ remain nonnegative for small $|\epsilon|$, taking $m$ large enough to preserve the leading terms. Its total mass stays $1/3$ by the same sector estimate.

Thus absolute summation across $(1,1)$ handles a convergence problem. Evaluating (12) and its higher analogues, or finding an identity after their summation, still needs information such as the specific recursion for the binary tree. No finite evaluation of $a$ follows from these bounds alone.


[Exact checks over the rationals](check_prune_flow.py) compare (3), (5) and the variation in (10) through degree 96. They test the coefficient identities. The convergence statements use the analytic estimates above.
