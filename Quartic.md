# A degree-four lattice sum for the radial limits

Write $A_q$ for the area of the exact-period $q$ attracting locus,
$H$ for the union of these loci, and $E=M\setminus H$. On the unit
circle let
$$
R(w)=\lim_{r\uparrow1}(1-r)B(rw),\qquad
B(z)=\sum_{q\ge1} 2A_q z^q/(1+z^q).
$$
For an integer polynomial $Q$ in $d$ variables put
$\Theta_Q(z)=\sum_{x\in\mathbb N^d} z^{Q(x)}$, with zero allowed in every
coordinate. [QuarticRadial.lean](MandelbrotArea/QuarticRadial.lean)
proves the following identity for an explicit $Q$ of total degree
at most four, positive on the entire nonnegative integer lattice.
$$
\boxed{\displaystyle \sum_{|w|=1}R(w)=-\Theta_Q(1/4)
      =-\sum_{x\in\mathbb N^d}4^{-Q(x)}.}
$$
The sum on the left is unordered and unweighted. Both sums are
absolutely convergent. Also
$$
\lim_{r\uparrow1}(2L(r)-4L(r^2))=|H|=\tfrac12\Theta_Q(1/4),
\quad F(1)=\tfrac1{128}\Theta_{Q_F}(1/4).
$$
All of these equalities are unconditional. The Lean namespace is
`MandelbrotArea.LatticeTheta.Quartic`.

One can also use a single quartic $A$ to recover the previous
[three boundary values](Quintic.md) simultaneously.
[QuarticCombined.lean](MandelbrotArea/QuarticCombined.lean) proves
$$
\Theta_A(i/4)=|M|+i\sum_{|w|=1}R(w),\qquad
\Theta_A(-1/4)=F(1),\qquad\Theta_A(1/4)=16-4|E|.
$$
Convergence is exactly on $|z|\le 1/4$. The left difference quotient
of $\operatorname{Re}\Theta_A(r/4)$ at $r=1$ tends to infinity.
The proposition $\Theta_A(1/4)=16$ is still open in this work.

## Which polynomial?

For $Q$ start with $f(n)=2I_n$, twice the [integer count](MandelbrotArea/DirectPrograms.lean)
of grid squares certified to be attracting. For $Q_F$ start with
$f(n)=128 V_n$ with $V_n$ as in the [grid formulas](Quintic.md#a-finite-prescription).
In either case $f(n)/4^n$ converges from below to a number $S>1$.
Put
$$
g(n)=\max(0,f(n)-4^n), \quad
B_n=\max\big(\{0\}\cup\{4^{n-j}g(j): j<n\}\big),\quad
c_n=B_{n+1}-4B_n+2^{n+1}.
$$
Then $\sum c_n4^{-(n+1)}=S$ by [telescoping](MandelbrotArea/ThetaDigits.lean).
For $A$ use the four interleaved coefficient sequences in [Quintic.md](Quintic.md).
In each case the integers $c_n$ have a finite arithmetic expression
and $c_n\ge 2^{n-3}$ for $n\ge3$.

Use the following construction for any such sequence. A
[template](MandelbrotArea/ThetaTemplate.lean) tests a finite list
of gates $a+b=cd$ on registers $x=(n,j,\ldots)\in\mathbb N^D$.
An operand may also be a constant or the integer seed $s$.
Introduce registers $y\in\mathbb N^D$ and two nonnegative integers
$v,u$. Set $B=1+\sum_i x_i$, $Y=v+\sum_i y_i$. In a gate, write
$\tilde a$ for $y_i$ if $a=x_i$, or $v a$ if $a$ is a literal or the
seed. Form the following [sum of squares](MandelbrotArea/QuarticEnergy.lean).
$$
\begin{aligned}
T={}&(v-B^2)^2+(u-v^2)^2+(vY-uB)^2+(u-BY)^2\\
&+\sum_i((y_i-vx_i)^2+(vy_i-u x_i)^2)\\
&+\sum_{a+b=cd}(\tilde a+\tilde b-\tilde c d)^2.
\end{aligned}
$$
The final [polynomial](MandelbrotArea/QuarticPolynomial.lean) in $d=2D+2$
variables is
$$
1+n+(3+20d)T.
$$
Each squared residual has degree at most two before squaring. The
construction below fixes the gate list and seed.

## Why small errors cannot hide large registers

If $T=0$, every gate holds and the extra coordinates are forced to be
$v=B^2$, $u=v^2$, $y_i=v x_i$. Conversely this extension works at
every successful assignment. The [integer rigidity argument](MandelbrotArea/QuarticSelection.lean)
proves that $B>4T$ already implies $T=0$.

Indeed each absolute error is at most $T$. If $B>4T$, then
$v>T+BT$, so
$$v|y_i-v x_i|\le T+x_iT<v.$$
Thus $y_i=v x_i$ and $Y=vB$. The next two errors give
$B|u-v^2|\le T$ and then $v|v-B^2|\le T$. All gates now have error
at most $T/v<1$ before scaling.

Consequently $T>0$ implies $B\le4T$ and every coordinate is smaller
than $(5T)^4\le 2^{20T}$. At polynomial value $m+1$ such a failure
has $m\ge3$, and its coordinates are less than
$2^{\lfloor(m-3)/d\rfloor}$. The [whole box](MandelbrotArea/QuarticBox.lean)
has at most $2^{m-3}$ points.

## Fixing the seed

An [arithmetic interpreter](MandelbrotArea/QuarticRead.lean) counts
$b(s,m)$ failures in this box for the template encoded by $s$, using
that very integer as its input seed. Only the gates are interpreted.
Compile the expression $\max(0,c_n-b(s,n))$ into a template that has
one successful assignment for each $j$ below this expression, and none
for any other $j$. Take $s$ to be the integer description of this
template. The [counting proof](MandelbrotArea/QuarticCounts.lean)
and [diagonal substitution](MandelbrotArea/QuarticDiagonal.lean) give
exactly $c_n$ points at level $n+1$. The two occurrences of $b(s,n)$
cancel since $b(s,n)\le c_n$. The underlying single-witness compiler
is documented in [SOURCE.md](MandelbrotArea/SingleFold/SOURCE.md).

This construction gives a special-value representation. It still
requires evaluating an infinite series. The degree bound permits
very large dimensions and complex level counts, so the usual evaluation
formulas for positive definite quadratic theta series do not follow.
