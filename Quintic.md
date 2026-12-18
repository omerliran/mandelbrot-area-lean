# One polynomial for the area and the unweighted radial sum

For $B(z)=\sum_{q\ge 1}2A_q z^q/(1+z^q)$, let $R(w)$ be the limit of
$(1-r)B(rw)$ as $r\uparrow 1$. Here $A_q$ is the area of the exact-period
$q$ attracting locus, $H$ is their union, and $E=M\setminus H$.
The sum of $R(w)$ over the unit circle is unordered. In particular
it includes no weights depending on the order of $w$.

For an integer polynomial $P$ on a nonnegative integer lattice write
$$\Theta_P(q)=\sum_{x\in\mathbb N^D} q^{P(x)},\qquad
\mathbb N=\{0,1,2,\ldots\}.$$
A single positive integer-valued $P$ of total degree at most five gives

$$
\boxed{\Theta_P(i/4)=|M|+i\sum_{|w|=1}R(w)=|M|-2i|H| .}
$$
$$
\Theta_P(-1/4)=F(1),\qquad \Theta_P(1/4)=16-4|E|.
$$

Thus the Lambert limit is $-\operatorname{Im}\Theta_P(i/4)/2$ and
the grid gap tends to $(16-\Theta_P(1/4))/4$. The assertion
$\Theta_P(1/4)=16$ remains unproved. None of these identities requires
an assumption on coverage, density of hyperbolicity or boundary area.

The [values](MandelbrotArea/ThetaValues.lean) and
[polynomial](MandelbrotArea/ThetaChannels.lean) are in the Lean
namespace `MandelbrotArea.LatticeTheta`. The expressions
`at_quarter`, `at_negative` and `at_imaginary` are `HasSum` theorems,
so evaluation is by absolute convergence. The
[radius theorem](MandelbrotArea/ThetaRadius.lean) proves convergence
exactly for $|q|\le 1/4$. The sum of absolute values on the circle is
$16-4|E|$. The [left slope](MandelbrotArea/ThetaSlope.lean) of
$x\mapsto \operatorname{Re}\Theta_P(x/4)$ tends to infinity at one.

**Scope.** This is an exact generating function representation.
The symbol $\Theta$ denotes the series just defined. The usual
identities for positive definite quadratic theta functions need
not hold for it. A finite degree bound allows very large dimensions,
coefficients and complicated arithmetic in the level sets. This
construction still leaves an infinite sum to evaluate. It does not
establish a closed form in familiar constants.

## A finite prescription

Write $I_n$ and $O_n$ for the [integer grid counts](MandelbrotArea/DirectPrograms.lean)
for attracting parameters and escaping parameters. Use the [integer
enclosures](MandelbrotArea/IntegerPi.lean) $\ell_n,u_n$ of $4^n\pi$,
$Q_n(a)=\lfloor 4^n a / u_n\rfloor$, $U_n=36\cdot 4^n-O_n$,
and $V_n=Q_n((\ell_n+O_n)\dotminus(36\cdot4^n))$, where
$\dotminus$ truncates negative results at zero. Put
$D_n=(4O_n+Q_n(U_n))\dotminus(129\cdot4^n)$.

The four programs $f_j(n)$ and limits of $f_j(n)/4^n$ are as follows.
Use $a=|M|$, $b=|H|$, $f=F(1)$ in the right column only.

| $j$ | $f_j(n)$ | $s_j$ |
|---|---|---|
| 0 | $(2O_n+4I_n+V_n)\dotminus(56\cdot4^n)$ | $16-2a+4b+f$ |
| 1 | $D_n$ | $16-4a-f$ |
| 2 | $(6O_n+4I_n+V_n)\dotminus(200\cdot4^n)$ | $16-6a+4b+f$ |
| 3 | $D_n+8I_n$ | $16-4a-f+8b$ |

All four limits exceed one and the estimates are from below. The
negative copy of $f$ in the odd entries uses $a/\pi=1-f$. Indeed,
$U_n/4^n\ge a$ and $u_n/4^n\ge\pi$, so
$$
4O_n/4^n+Q_n(U_n)/4^n
\le 144-(4-4^n/u_n)U_n/4^n
\le 4(36-a)+a/(u_n/4^n).
$$
See [ThetaGrid.lean](MandelbrotArea/ThetaGrid.lean).

For each $j$, take $g_j(n)=f_j(n)\dotminus 4^n$ and let
$B_j(k)=\max_{m<k}4^{k-m}g_j(m)$, with an empty maximum of zero.
The nonnegative digits $d_j(k)= B_j(k+1)-4B_j(k)+2^{k+1}$ sum to
$s_j$ when weighted by $4^{-k-1}$. Prescribe the following numbers
of points at level $n$, meaning exponent $n+1$.
$$
c_0=c_1=c_2=0,\qquad c_{4k+j+3}=4^{3k+j+2}\,d_j(k)\quad(0\le j<4).
$$
Then $c_n\ge 2^{n-3}$ whenever $n\ge3$, and for $w^4=1$,
$$
\sum_n c_n(w/4)^{n+1}=\tfrac14\sum_{j=0}^3 s_j w^j .
$$
[ThetaDigits.lean](MandelbrotArea/ThetaDigits.lean) and
[ThetaFour.lean](MandelbrotArea/ThetaFour.lean) prove these statements.
Substitution gives the three evaluations. The slack in the upper
estimate for pi forces a [divergent first moment](MandelbrotArea/ThetaLoss.lean)
even after the maximum is taken.

## How to realize the coefficients on the full lattice

The general result `exact_levels` in
[ThetaMultiplicity.lean](MandelbrotArea/ThetaMultiplicity.lean)
applies to **any** sequence of natural numbers given by a fixed
arithmetic expression with the lower bound above.

* A template is a finite list of equations $a+b=cd$ with entries
  chosen from literal natural numbers, an input integer $s$ and
  the $D$ coordinates of $x=(n,j,y)$. Its energy $E_s(x)$ is the
  sum of the squared residuals. Define
  $$P_s(x)=1+n+(3+D\sum_i x_i)E_s(x).$$
  The expression has [degree at most five](MandelbrotArea/ThetaQuintic.lean).
  A point is a success if its energy is zero.
* A failed point with $P_s(x)=m+1$ has $m\ge3$ and every coordinate
  is at most $\lfloor(m-3)/D\rfloor$. The whole box contains at most
  $2^{m-3}$ points by $(v+1)^D\le 2^{vD}$ for $v=\lfloor(m-3)/D\rfloor$.
* There is a fixed [arithmetic interpreter](MandelbrotArea/ThetaInterpreter.lean)
  for the number $b(s,m)$ of failures at level $m$. Read $s$ as
  a [description](MandelbrotArea/ThetaEncoding.lean) of a template,
  enumerate the box as base-$(v+1)$ digit strings and test the two
  conditions $E_s(x)\ne0$ and $P_s(x)=m+1$. The input to the template
  in this test is the same integer $s$. Reading a finite list of
  equations requires no further call to the interpreter.
* Form the arithmetic expression $c_n\dotminus b(s,n)$, with $s$
  still free. [Compile it](MandelbrotArea/ThetaTemplate.lean) to a
  template having exactly one successful $y$ for each $j$ strictly
  below this number, and none otherwise. The single-witness
  [arithmetic compiler](MandelbrotArea/CircuitPrograms.lean) and the
  [quadratic reduction](MandelbrotArea/ThetaQuadratic.lean) guarantee
  uniqueness at both stages.
* Only now take $s$ to be the integer description of the resulting
  template. The count of failures at level $m$ is exactly $b(s,m)$.
  Since $b(s,m)\le c_m$, adding successes and failures gives $c_m$
  with no correction term. This defines $P=P_s$ by finite operations.
  [ThetaSeries.lean](MandelbrotArea/ThetaSeries.lean) proves that
  grouping by levels preserves both convergence and the value.

The order of the monomials in a finite support can be taken arbitrarily.
It affects the template and its integer code, but the resulting counts
are the same for every such ordering. No unknown area, stopping bound
or oracle for membership in $M$ is used.
