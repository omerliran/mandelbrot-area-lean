# A sharp bound with sines of polynomials

[Single.unweighted](MandelbrotArea/SingleValues.lean) and
[Differential.values](MandelbrotArea/SingleDifferential.lean) prove
$$
\boxed{\displaystyle
\sum_{|w|=1}\lim_{r\uparrow1}(1-r)B(rw)=-\sup_{t\in\mathbb R} P(t)}
$$
where $P$ is a finite expression in $t$, natural numbers, $\pi$,
addition, subtraction, multiplication, division by $2\pi$ and
**sines of polynomials**. The sine arguments contain no sines.
The series $B$ and its radial limits use the convention in [Towers](Towers.md).
The namespace is `MandelbrotArea.Sharp`.

The function $P$ extends to an entire function. On the real line it
satisfies a differential equation
$$
\sum_{j=0}^d p_j(t) P^{(j)}(t)=0
$$
for real polynomials $p_j$ that are not all zero. The supremum is
unchanged if $t$ is restricted to any right half-line. Two other
functions $P_F,P_U$ of the same form give
$$
 F(1)=\sup P_F,\qquad |M|=\pi(1-\sup P_F),\qquad
 |E|=36-\sup P_U.
$$
These functions are quite different from $F(x)$ itself, for which
[no such differential equation exists](Research.md).
The total area of all attracting components and the left limit of
$2L(x)-4L(x^2)$ are both $(\sup P)/2$.

**The supremum is still unevaluated.** A linear differential equation
for the auxiliary function does not evaluate the global optimization
problem. The following construction uses only the finite program
for the lower approximations, so it can also encode other suprema.

## The finite expression

Retain the [integer equations](Sharp.md) $a+b=cd$ and the special
registers $m,b$ employed there. Each natural register is now represented
by a sum of four squares of signed integer variables. This works in
both directions by [Lagrange's four-square theorem](MandelbrotArea/SingleSquares.lean).
With an extra free variable $s$, form the integer polynomial
$$
 Q=128\left[m(2s-(m+b+1)s^2)-\sum_{\rm gates}(a+b-cd)^2\right].
$$
The letters in each gate refer to its own four operands.
[SingleProgram](MandelbrotArea/SingleProgram.lean) proves that for any
integer assignments and any real $s$, the value is bounded above by
$2|H|$ with $H$ the attracting locus. Illegal assignments give
a penalty of at least one and $m(2s-(m+b+1)s^2)\le1$.
Legal assignments can attain each grid approximation, with
$s=1/(m+b+1)$.

Number the $D$ scalar variables including $s$ from $0$ to $D-1$
by `Fintype.equivFin`. Assign index $i$ the exponent
$e_i=2D+5+2i$. Put $u=t^2$,
$$
 A_e=(e+1)u^e,\qquad C_e=e u^{e+1},\qquad
 w(x)=\frac{\sin(2\pi x)}{2\pi},\qquad r(x)=\sin(\pi x).
$$
Replace every variable by a pair consisting of a value and an error.
For the free variable the pair is $(u w(A_e),0)$.
For each integer variable use
$$
\begin{aligned}
 v &= u w(A_e)-w(C_e),\\
 h &= (8u+1)r(A_e)^2+8r(C_e)^2+
       (1+e(e+1)(u+1)^e)r(u)^2 .
\end{aligned}
$$
Evaluate the [polynomial](MandelbrotArea/SingleFormula.lean) on these
pairs. Constants have error zero. Add errors under addition and
subtraction. For multiplication use
$$
 (v,h)(y,k)=(vy,(v^2+1)k+(y^2+1)h+hk).
$$
Finally $P(t)$ is the value minus the error of the resulting pair.
[SingleSyntax](MandelbrotArea/SingleSyntax.lean) checks the sine depth.

## Why it works

Write $[x]$ for the nearest integer and $N=[u]$.
The leading error cancels in the two adjacent powers,
$$
 |C_e-NA_e+N^{e+1}|\le e(e+1)(u+1)^e(u-N)^2.
$$
Using $|x-[x]|\le|r(x)|$ and
$|x-w(x)-[x]|\le8r(x)^2$ for $x\ge0$ gives
[the integer estimate](MandelbrotArea/SinglePulse.lean)
$$
 \left|v-\big([C_e]-N[A_e]+N^{e+1}\big)\right|\le h .
$$
Thus for every real $t$ there is a signed integer assignment whose
polynomial value bounds $P(t)$ from above.

For the reverse inequality take any required vector $x_i$ of
nonnegative integers with the one extra coordinate $s$ a positive
rational. Take $N$ through multiples of a common denominator of all
$y_i=x_i/(e_i(e_i+1))$. Set
$$
                   u=N+\sum_i y_i N^{-e_i}.
$$
After multiplying by $N$, the contribution of the $j$th term to the
linear part of $A_{e_i}$ is $e_i(e_i+1)y_jN^{e_i-e_j}$.
When $j<i$ this is a multiple of $N$, since $e_i-e_j\ge2$.
It is $x_i$ when $j=i$ and tends to zero when $j>i$. The exponents
also satisfy $\max e_i<2\min e_i-1$, so the quadratic remainder
tends to zero even after multiplication by $N$.
[SingleSimultaneous](MandelbrotArea/SingleSimultaneous.lean) thus
gives integers $k_i$ for which $N(A_{e_i}-k_i)\to x_i$ simultaneously.

Now $u w(A_{e_i})\to x_i$. For the integer coordinates the adjacent
power estimate gives $C_{e_i}-(Nk_i-N^{e_i+1}+x_i)\to0$, hence
$w(C_{e_i})\to0$ and [the errors vanish](MandelbrotArea/SingleAccuracy.lean).
The pair operations are continuous. Along the resulting sequence
$t=\sqrt u$ each grid approximation is therefore a limit of $P(t)$.
This proves the [least upper bound](MandelbrotArea/SingleSupremum.lean).

## The differential equation

[SingleSystems](MandelbrotArea/SingleSystems.lean) uses the two functions
$\sin p,\cos p$ for each polynomial phase $p$. Their derivatives are
polynomial multiples of each other. Direct sums and products of these
finite systems handle all the arithmetic operations. Every derivative
of $P$ is therefore a polynomial linear combination of a fixed finite
list of functions. If the list has $d$ entries, the $d+1$ polynomial
vectors for derivatives of order zero through $d$ have a nontrivial
[linear dependence](MandelbrotArea/SingleRelation.lean) over
$\mathbb R[t]$. This gives the claimed equation.
