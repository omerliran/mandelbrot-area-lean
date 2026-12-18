# Removing mixed terms from the radial sum

Write $H$ for the attracting locus, $M$ for the Mandelbrot set and
$E=M\setminus H$. For the exact-period areas $A_q$, use the same
radial limits as in [Towers](Towers.md),

$$
R(w)=\lim_{r\uparrow1}(1-r)B(rw),\qquad
B(z)=\sum_{q\ge1}2 A_q z^q/(1+z^q).
$$

The [Lean endpoint theorems](MandelbrotArea/SquareRadial.lean)
in `MandelbrotArea.Factors.Separated` give

$$
\boxed{\displaystyle\sum_{|w|=1}R(w)=-2 Z_{\rm in}},\qquad
|H|=\lim_{x\uparrow1}(2L(x)-4L(x^2))= Z_{\rm in},
$$
$$
|M|=36-Z_{\rm out},\qquad F(1)=1-\frac{36-Z_{\rm out}}{\pi},
\qquad |E|=36-Z_{\rm out}-Z_{\rm in}.
$$

Each $Z$ is given by a product of factors of the form

$$
c+\sum_i (a_i n_i+b_i n_i^2),
\qquad a_i,b_i,c\in\mathbb Z.
$$

The individual factors have no mixed quadratic terms. There are two
finite lists of factors, specified below. Each sum runs over the full
nonnegative integer lattice. Signs can vary. Every term is defined,
and the two series converge absolutely. This reduces the evaluation
to a restricted family of multiple zeta values. **A finite evaluation
in familiar functions is still open.** In particular the factors need
not be positive on the real orthant.

## Formula

The data consist of an index $i_0$, a list of $m$ integer polynomials
$D_j$ as above in $u\in\mathbb N^b$, and a positive integer $r$.
For $k\in\mathbb N^{m\times 2r}$ the formula is

$$
Z=\left(\frac8{\pi^2}\right)^{2rm}
\sum_{u,k}\frac{1}{1+u_{i_0}}
\prod_{j=1}^m\prod_{\ell=1}^{2r}
\frac{1}{(2k_{j\ell}+1+2D_j(u))(2k_{j\ell}+1-2D_j(u))}.
$$

The parentheses are odd integers.
[SquareDenominator](MandelbrotArea/SquareDenominator.lean) proves the
factorization and nonvanishing. [SquareForms](MandelbrotArea/SquareForms.lean)
defines the expression language `Expr`, whose primitives are integer
constants, individual variables and individual squares. Expressions
may be added, subtracted, and multiplied by integer constants.

## The finite prescription

Start from [Circuit.inside and Circuit.outside](MandelbrotArea/CompiledSlots.lean).
At stage $n$, the grid certifies counts of attracting or escaping
squares. For either count $a_n$ set
$B_n=\max(\{0\}\cup\{4^{n-j}a_j:j<n\})$, $d_n=B_{n+1}-4B_n$.
The initial polynomial has a unique auxiliary solution for each
$(n,j,b-1)$ with $j<d_n$ and $b=4^{n+1}$, and no solutions at other
triples. The sum of $1/b$ over these solutions is the corresponding
area by [telescoping](MandelbrotArea/AreaIncrements.lean).
The outside area is measured in the square of side six.

1. Compute the positive and negative parts of the polynomial by a
   [register graph](MandelbrotArea/ThetaQuadratic.lean), requiring their
   outputs to agree. Include the auxiliary equations of
   [the quartic construction](Quartic.md#which-polynomial) with seed
   zero to keep inaccurate assignments under control. Take the signed
   differences before squaring. The result is a list of $m_0$ ordinary
   quadratic tests $d_j(x)$ in $a$ variables with distinguished coordinate
   $x_{i_0}=b-1$. Every solution extends uniquely.
   See [QuadraticRows](MandelbrotArea/QuadraticRows.lean) and
   [FactorRegisters](MandelbrotArea/FactorRegisters.lean).
2. Keep $x$ and add one origin $h$, two variables $A_i,C_i$ for each
   index, and three variables $B_{ij},U_{ij},V_{ij}$ for each ordered
   pair. Write $u$ for this entire tuple. Use the following differences
   as tests, with $P_{ij}=B_{ij}^2+h^2-A_i^2-A_j^2$.

   $$
   \begin{gathered}
   h-100(1+\textstyle\sum_i x_i^2),\qquad
   A_i-h-x_i,\qquad C_i-A_i^2+h^2,\\
   B_{ij}+h-A_i-A_j,\qquad U_{ij}-P_{ij},\qquad U_{ij}+V_{ij}-h.
   \end{gathered}
   $$

3. Double the original test polynomials and in the expansion replace
   $2x_ix_j$ by $P_{ij}$ and $x_i$ in the linear terms by $A_i-h$.
   Append these tests to those in step 2, giving the final $D_j$.
   Use $m=m_0+1+2a+3a^2$ and $r=20a+4$.
   [SquareTests](MandelbrotArea/SquareTests.lean) and
   [SquareValues](MandelbrotArea/SquareValues.lean) give these operations
   as Lean definitions for both input polynomials.

At zero error $A_i=h+x_i$, $B_{ij}=h+x_i+x_j$, $P_{ij}=2x_i x_j$.
The nonnegative slack variables are forced and always exist because
$2x_i x_j\le h$. Thus solutions keep the same multiplicities.

## Why the cancellations may be used

For $t\in\mathbb Z$ let $K(t,k)=((2k+1)^2-4t^2)^{-1}$ and
$W(t)=\sum_{k\ge0}|K(t,k)|$. The identities in
[OddKernel](MandelbrotArea/OddKernel.lean) and the estimate in
[OddDecay](MandelbrotArea/OddDecay.lean) are

$$
\sum_{k\ge0}K(t,k)=\frac{\pi^2}{8}\mathbf1_{t=0},
\qquad
(1+|t|)W(t)^2\le (\pi^2/8)^2+\pi^2.
$$

For $t\ne0$ the negative terms are exactly the first $|t|$ terms.
The absolute sum is twice the magnitude of that finite sum. Apply
Cauchy-Schwarz and use $\sum_k K(t,k)^2=\pi^2/(64t^2)$.
The product calculation in [FactorRow](MandelbrotArea/FactorRow.lean)
and [FactorSum](MandelbrotArea/FactorSum.lean) thus needs only

$$
\sum_u\frac{1}{(1+u_{i_0})\,\prod_j (1+|D_j(u)|)^r}<\infty .
$$

Here are the bounds proving this condition.

* On the original variables let $G(x)=\prod_j(1+|d_j(x)|)$.
  Off the solution set, every coordinate plus one is at most
  $(5\sum_j d_j(x)^2)^4\le(5m_0)^4 G(x)^8$. Hence $G(x)^{-16a}$
  there is bounded by a constant times $\prod_i (x_i+1)^{-2}$.
  On the solution set the weight $1/(1+x_{i_0})$ is summable.
  This gives the first [convergence theorem](MandelbrotArea/FactorBudget.lean)
  with exponent $r_0=16a+1$.
* Let $e$ be the vector of errors in step 2 and
  $s=\prod_i(1+|e_i|)$. If $h\ge50s^2$, the nonnegativity of $C_i$
  forces $A_i\ge h$. Set $X_i=A_i-h$. The first two errors give
  $10 X_i^2\le h$. Also $-s\le P_{ij}\le h+2s$.
  If $B_{ij}$ differs from $h+X_i+X_j$, their squares differ by at
  least $2h-1$, impossible since the difference equals
  $P_{ij}-2X_i X_j$. Thus the polarization is exact.
  [SquareRigidity](MandelbrotArea/SquareRigidity.lean) proves these bounds.
* Whenever that polarization and nonnegativity hold, the additional
  tests equal $2d_j(X)$ and $1+X_{i_0}\le s(1+x_{i_0})$. The tuple $u$
  is [determined by $X,e$](MandelbrotArea/SquareInjection.lean).
  The new summand in the convergence test is bounded by
  $s^{-2}/((1+X_{i_0})G(X)^{r_0})$.
  Otherwise $h<50s^2$ implies $1+x_i\le s^2$ for every $i$.
  Now $x,e$ determine $u$ and the bound is
  $s^{-2}\prod_i(1+x_i)^{-2}$. Both are summable since
  $\sum_e s^{-2}$ factors into finitely many convergent series.
  See [SquareCharge](MandelbrotArea/SquareCharge.lean) and
  [SquareExpansion](MandelbrotArea/SquareExpansion.lean).

This justifies summation in the $k$ variables first. The resulting
zero tests and normalization leave exactly the weighted solution sum.
