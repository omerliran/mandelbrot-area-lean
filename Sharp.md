# An exact sharp bound with two nested sines

[Sharp.unweighted](MandelbrotArea/SharpValues.lean) proves
$$
\sum_{|w|=1}\lim_{r\uparrow 1}(1-r)B(rw)
   = -\sup_{t\in\mathbb R} P(t).
$$
Here $P$ is a single finite expression. Its only operations are $+,-,\times$,
division by $2\pi$ and sine. Its only constants are natural numbers and
$\pi$. The [syntax proof](MandelbrotArea/SharpEntire.lean) bounds the
sine nesting depth by **two**. The function extends to an entire function.
The [sharp bound](MandelbrotArea/SharpPath.lean) is unchanged on any
right half-line.

**The supremum is unevaluated.** The proof compiles a sequence of rational
lower bounds into a single optimization problem. It does not show that
the value is an elementary constant or supply an efficient numerical
method for computing it. The expression can be very large.

## Constructing the function

Let $m(n)$ be twice the number of certified attracting grid cells at level
$n$ in the [integer program](MandelbrotArea/DirectPrograms.lean).
Then $m(n)/4^n\le S=2|H|<128$ and $m(n)/4^n\to S$, where $H$ is the
attracting locus. The [finite test](MandelbrotArea/SharpMachine.lean)
converts the program into gates $a+b=cd$. The letters are nonnegative
integral registers or natural constants. Four input registers must contain
$$
n,\quad m=m(n),\quad b=128\cdot4^n-m-1,\quad D=4^n.
$$
The theorem `test_spec` is an equivalence, including existence of all the
auxiliary registers.

For real nonnegative register values let
$$
r(x)=\sin(\pi x),\qquad h(x)=x-\sin(2\pi x)/(2\pi).
$$
Charge each gate
$$
8\big[(a+b-cd)^2+r(a)^2+r(b)^2+c^2 r(d)^2+d^2 r(c)^2+r(c)^2r(d)^2\big].
$$
Let $L$ be the sum of these charges. The
[objective](MandelbrotArea/SharpTop.lean) with one additional free real variable $s$ is
$$
128\big[h(m)(2s-(h(m)+h(b)+1)s^2)-8(r(m)^2+r(b)^2)-L\big].
$$
The function $P(t)$ is obtained by assigning a distinct index $j$ to
every register and to $s$, as in `Sharp.path`. Put
$$
v_j(t)=t\sin(t^{2j+1}).
$$
Substitute $v_j(t)^2$ into the register with index $j$ and $v_j(t)$
into $s$ at its own index.

## Why the upper bound is exact

1. Let $[x]$ be a nearest integer. The [rounding inequalities](MandelbrotArea/SharpSnap.lean)
   give $|x-[x]|^2\le r(x)^2$ and $|h(x)-[x]|\le 8r(x)^2$.
   Each [gate charge](MandelbrotArea/SharpGate.lean) dominates the squared
   error in its equation after rounding. Hence $L<1$ guarantees an
   accepted integer assignment.
2. Completing the square in $s$ and using the second rounding inequality
   [bounds the reward](MandelbrotArea/SharpObjective.lean) before $L$
   by $[m]/([m]+[b]+1)\le 1$. When $L\ge1$ the objective is nonpositive.
   Otherwise the rounded registers certify the upper bound $m(n)/4^n$
   after the factor $128$. At an accepted integer assignment and
   $s=(m+b+1)^{-1}$ equality holds.
3. [Dense trajectories](MandelbrotArea/SharpDense.lean) approximate all
   registers simultaneously. Starting at $t\ge\max(1,|y|)$,
   [tune](MandelbrotArea/SharpWave.lean) the $j$th wave to any prescribed
   $y$ by increasing $t^{2j+1}$ by at most $4\pi$. The
   [effect](MandelbrotArea/SharpDrift.lean) on each earlier wave is at most
   $8\pi/t$. Induction and continuity let the single variable approach
   every accepted value, even with $t$ arbitrarily large.

## Other values

`Sharp.layers` and `Sharp.lambert` give $\sup P/2$ for the attracting area
and for the left limit of $2L(x)-4L(x^2)$ in the Lambert notation.
Changing the integer program to `programF` or `programUnion` gives
two other functions of the same form, $P_F$ and $P_U$. Lean proves
$$
F(1)=\sup P_F,\qquad |M|=\pi(1-\sup P_F),\qquad |E|=36-\sup P_U.
$$
Here $P_U$ counts both certified attracting and escaping cells.
The equivalence $|E|=0\iff \sup P_U=36$ leaves the lower estimate
on that supremum open.
