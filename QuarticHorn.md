# A quartic Horn representation of the unweighted sum

Write $R(w)$ for the scaled radial limit in [Towers](Towers.md).
Let $H$ be the attracting locus. Use the broad
[Horn convention](https://mathworld.wolfram.com/HornFunction.html)
in which every ratio of adjacent coefficients must be a rational
function of the indices. For an integer polynomial $Q$ of total degree
at most four in $d$ variables put
$$
 \mathcal H_Q(z)=\sum_{x\in\mathbb N^d}
      \frac{\prod_{j=1}^d z_j^{x_j}}{Q(x)^{4d+2}} .
$$
Here $\mathbb N$ includes zero. The data in Lean require $Q$ to be
strictly positive on that lattice and the series to converge absolutely
at $\mathbf 1=(1,\ldots,1)$.

[QuarticEndpoint.lean](MandelbrotArea/QuarticEndpoint.lean) gives specific
data `radialData` with polynomial $Q$ and `exteriorData` with polynomial
$Q_F$. In the namespace `MandelbrotArea.LatticeTheta.Quartic.Zeta` it proves
$$
 \boxed{\displaystyle\sum_{|w|=1}R(w)=-\mathcal H_Q(\mathbf 1)},\qquad
 |H|=\lim_{t\uparrow1}(2L(t)-4L(t^2))=\frac{\mathcal H_Q(\mathbf 1)}2,
$$
$$
 F(1)=\frac{\mathcal H_{Q_F}(\mathbf 1)}{128},\qquad
 |M|=\pi\left(1-\frac{\mathcal H_{Q_F}(\mathbf 1)}{128}\right).
$$
These identities are unconditional. Both special values are positive real
numbers. No unproved coverage or null-set hypothesis enters either one.

**Scope.** This is a finite prescription for one special-function value
under a broad convention. It uses an arithmetic program encoded in a
polynomial of very large dimension. It has no effective bound here for
the error of numerical truncation. The proof gives no reduction to
elementary constants, to a classical fixed list of hypergeometric
functions, or even to the more restrictive [Lauricella formulas](Lauricella.md)
available for individual periods. A hypergeometric representation of
this kind also applies to many other increasing limits.

## The function and its differential equation

With $s=4d+2$ and $h_x=Q(x)^{-s}$, the adjacent ratios are
$$
 \frac{h_{x+e_i}}{h_x}=\left(\frac{Q(x)}{Q(x+e_i)}\right)^s .
$$
[QuarticHorn.lean](MandelbrotArea/QuarticHorn.lean) constructs the
translated polynomial and proves the ratio formula and absolute
convergence throughout the closed unit polydisk.

For $E_i=z_i\partial/\partial z_i$, [QuarticEquation.lean](MandelbrotArea/QuarticEquation.lean)
proves continuity on the closed polydisk and the equation
$$
 Q(E_1,\ldots,E_d)^s\mathcal H_Q(z)
       =\prod_{i=1}^d(1-z_i)^{-1}\qquad(|z_i|<1).
$$
The power means repeated composition. The formal coefficient equation
$Q(x)^s h_x=1$ determines the coefficients uniquely.
[Coordinate dilation](MandelbrotArea/QuarticDilation.lean) implements
$E_i$ by differentiating at $t=1$ after multiplying just $z_i$ by $t$.
On every smaller polydisk, [geometric bounds](MandelbrotArea/QuarticRays.lean)
justify differentiation under the sum. An [operator](MandelbrotArea/QuarticOperator.lean)
with symbol $Q$ is built from constants, addition and such derivatives.
[Iteration](MandelbrotArea/QuarticGeometric.lean) multiplies the coefficient
at $x$ by $Q(x)^s$, leaving the geometric series. No derivative at the
boundary is assumed.

## Finite prescription for the polynomial

Choose the numerator $f_n$ in [DirectPrograms](MandelbrotArea/DirectPrograms.lean).
For $Q$ take twice the count of certified attracting grid squares.
For $Q_F$ take $128$ times `countF`. Then $f_n/4^n$ is bounded above
by its limit $S$, respectively $2|H|$ and $128 F(1)$. Both targets are
at least $2$. The rest of the construction is the same for either input.

1. Let $u_n$ be the [upper integer bound](MandelbrotArea/IntegerPi.lean)
   on $4^n\pi$. Set
   $$
     g_n=\max\left(0,f_n-\left\lfloor
            \frac{u_n^2}{6\cdot4^n}\right\rfloor-1\right),\quad
     B_n=\max\left(\{0\}\cup\{4^{n-j}g_j: j<n\}\right),
     \quad c_n=B_{n+1}-4B_n.
   $$
   [Rounding](MandelbrotArea/QuarticBasel.lean) and
   [telescoping](MandelbrotArea/AreaIncrements.lean) give
   $\sum c_n/4^{n+1}=S-\pi^2/6$ with every $c_n\ge0$.
2. Put $a_{4^{j+1}-1}=c_j$ and $a_n=0$ elsewhere.
   [QuarticPowers](MandelbrotArea/QuarticPowers.lean) implements the
   index test by bounded arithmetic. Use the [quartic circuit](Quartic.md)
   with $D$ original registers and $d=2D+2$ total registers. The polynomial is
   $Q(x)=1+x_0+(3+20d)T(x)$, with $T$ the specified sum of squares of
   quadratic residuals. The desired number of assignments with $Q(x)=n+1$ is
   $$
       C_n=(n+1)^{4d}+(n+1)^{4d+1}a_n .
   $$
3. Use the arithmetic interpreter to count assignments with $T>0$ at
   that value. Write their number as $b_n$. Each coordinate is less
   than $(5T)^4\le(n+1)^4$, so [the reserve bound](MandelbrotArea/QuarticReserve.lean)
   gives $b_n\le(n+1)^{4d}$. Compile the demand $\max(0,C_n-b_n)$,
   taking $d$ and the gate list from the seed. Substituting the code of
   this template as its seed yields exactly $C_n-b_n$ successful
   assignments. The compiler uses [single-fold representation](MandelbrotArea/SingleFold/SOURCE.md).
   All failed assignments contribute too. [QuarticMultiplicity](MandelbrotArea/QuarticMultiplicity.lean)
   proves that the total count is exactly $C_n$.

Finally [QuarticReciprocal](MandelbrotArea/QuarticReciprocal.lean) groups
the nonnegative terms by $n$, giving
$$
 \mathcal H_Q(\mathbf 1)=\sum_{n\ge0}
       \frac{C_n}{(n+1)^{4d+2}}
   =\sum_{n\ge0}\frac1{(n+1)^2}+\sum_{j\ge0}\frac{c_j}{4^{j+1}}=S .
$$
This also proves convergence at the point required for the formula.
