# Computing both area series from the same finite tables

The [residue formula](Residues.md) gives the attracting area using
ordinary residues. One can also recover the exterior area from the
same entries. The table has a characterization using only the roots
of the polynomials $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$ and finite
arithmetic. Lean checks the entire construction in the namespace
`MandelbrotArea.Periods.Susceptibility.Recovery`.

Write $C_n$ for the set of roots of $P_{n-1}$ when $n\ge1$. Each
$a\in C_n$ has a first occurrence $p(a)$, the least period of zero,
and occurs precisely when $p(a)\mid n$. There are $2^{n-1}$ distinct
roots. Let $r_{n,a}$ denote the entry of row $n$ at $a$.

## Constructing the rows

For any proposed entries form the series
$$
 X_a(w)=a+\sum_{k\ge1}\frac{r_{kp(a),a}}{kp(a)}w^k.
$$
Define $V_j$ and $U_j$ by $V_0=0$, $U_0=1$ and, for $j>0$,
$$
 V_j(z)=\sum_{m\ge1}\frac{j}{m}z^m
         \sum_{a\in C_j}[w^{j/p(a)}]X_a(w)^m,\qquad
 jU_j(z)=\sum_{i=0}^{j-1} U_i(z)V_{j-i}(z).
$$
These series are shorthand for finite coefficient recursions.
Impose just the equations
$$
 [z^{m+1}]U_j(z)=
 \begin{cases}
 1/2 & j=1,\\
 0 & j>1
 \end{cases}
 \quad(0\le m<2^{j-1}).
$$
[RecoverUnique](MandelbrotArea/RecoverUnique.lean) proves these constraints
through row $N$ characterize exactly the ordinary residues in those rows.
There is no constraint on entries outside the sets $C_j$.

To see why, use the [power trace identity](MandelbrotArea/TraceMoments.lean).
For the true residues $X_a$ is the Taylor series of the inverse multiplier
map. [RecoverMoments](MandelbrotArea/RecoverMoments.lean) and
[RecoverInverse](MandelbrotArea/RecoverInverse.lean) then give
$$
 V_j(z)=T_j(1/z),\qquad U_j(z)=1/D_j(1/z),
 \qquad D_j(c)=(f_c^j)'(c).
$$
The order of $U_j$ at zero is $2^j-1$, with leading coefficient $2^{-j}$.
This [proves all the constraints](MandelbrotArea/RecoverZeros.lean).
Conversely, if earlier rows are fixed, the exact change under arbitrary
replacements in row $j$ is
$$
 j\,[z^{m+1}]\Delta U_j=\sum_{a\in C_j} a^m \Delta r_{j,a}.
$$
This follows by [isolating the last term in a power](MandelbrotArea/RecoverDifference.lean).
The square matrix is Vandermonde on distinct points.

[RecoverBuild](MandelbrotArea/RecoverBuild.lean) provides an explicit
recursion. Append a zero row and compute $U_j^0$ from that provisional
table. Let $t_m=j(\mathbf1_{j=1}/2-[z^{m+1}]U_j^0)$. The new entries are
$$
 r_{j,a}=\sum_{m=0}^{2^{j-1}-1}t_m[x^m]
 \prod_{b\in C_j\setminus\{a\}}\frac{x-b}{a-b}.
$$
For example, row one consists of $1/2$ at zero. In row two
$t_0=0$ and $t_1=-1/2$, giving $-1/2$ at zero and $1/2$ at $-1$.

## Reading the exterior coefficients

Let $b_s$ be the coefficient of $w^{-s}$ in the inverse exterior
coordinate. From the first $N$ rows form
$$
 W_N(z,t)=\sum_{j=0}^N U_j(z)t^j,\qquad
 S_N(z)=1-\frac{W_N(z,1)}{W_N(z,2)}.
$$
For $s\ge1$ compute $q_0=1$ and
$$
 q_m=\frac{s}{m}\sum_{i=0}^{m-1} q_i [z^{m-i}]S_N(z)
       \qquad(1\le m\le s+1).
$$
[RecoverExterior](MandelbrotArea/RecoverExterior.lean) proves $q_{s+1}=-s b_s$
for $s+1<2^N$. [RecoverRange](MandelbrotArea/RecoverRange.lean) checks
the precise dependence on the table.

Here are the two identities behind the formula. At $z=1/c$,
[TraceEndpoints](MandelbrotArea/TraceEndpoints.lean) gives
$$
 W_N(z,1)=\frac{P_N'(c)}{D_N(c)},\qquad
 cW_N(z,2)=\frac{2^NP_N(c)}{D_N(c)}.
$$
For the exterior coordinate $\Phi$ normalized at infinity write
$G(z)=z\Phi(1/z)$. The [slope estimate](MandelbrotArea/SlopeError.lean)
gives $z(G^s)'=sS_NG^s+O(z^{2^N})$, exactly the coefficient
recursion through degree $2^N-1$. [Series reversion](MandelbrotArea/TraceCoordinate.lean)
gives $[z^{s+1}]G^s=-s b_s$.

[RecoverCutoff](MandelbrotArea/RecoverCutoff.lean) gives more. Put
$h=2^{N+1}-1$. Adding row $N+1$ changes $S_N$ first at degree $h$,
by $1-2^{-(N+1)}$. Consequently, for $s+1\le h$,
$$
 \boxed{ -s b_s=q_{s+1}
      +\mathbf1_{s+1=h}\frac{s}{s+1}(1-2^{-(N+1)}) . }
$$
For instance, ten rows suffice for $b_1$ through $b_{2045}$ directly,
and for $b_{2046}$ with the displayed correction.

## The two energies

The attracting energy in row $j$ is
$$
 I_j=\sum_{a\in C_j}\frac{|r_{j,a}|^2}{j p(a)} .
$$
For the exterior energy $O_s$ take $N=1+\lfloor\log_2(s+1)\rfloor$
and put $O_s=|q_{s+1}|^2/s=s b_s^2$. Use $I_0=O_0=0$.
[RecoverSums](MandelbrotArea/RecoverSums.lean) proves
$$
 |M|=\pi(1-\sum_s O_s),\qquad
 |H|=\lim_{x\uparrow1}(2L(x)-4L(x^2))=\pi\sum_j I_j,\qquad
 \sum_{|w|=1}R(w)=-2\pi\sum_j I_j.
$$
It also proves the [coverage test](Towers.md) is equivalent to
using these entries in the [finite center inequalities](Residues.md).
For a finite table define
$$
 B_N=\sum_{s+1<2^N}O_s+\sum_{j\le N}I_j .
$$
[RecoverBudget](MandelbrotArea/RecoverBudget.lean) proves the strict bound
and the limit
$$
 B_N<1-\frac{|E|}{\pi},\qquad
 \lim_{N\to\infty}B_N=1-\frac{|E|}{\pi}.
$$
Thus $|E|=0$ if and only if these finite sums tend to one.
The interpolation result does not establish this limit value, evaluate
the unweighted sum in finite terms, or prove that the coverage
inequalities hold at every infinitely renormalizable parameter.
