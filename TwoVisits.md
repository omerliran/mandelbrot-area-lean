# Sharper estimates from two earlier visits

Put $P_j=f_c^j(c)$ and $D_j=(f_c^j)'(c)$ for $f_c(z)=z^2+c$. Suppose
no cycle of period at most $n$ attracts. The following bounds hold up to
that time, and for all $n$ if `InfiniteReturns c`.

$$
 1\le(n+1)^\alpha |D_n|,\qquad
 \alpha=\begin{cases}
 \log_2(27/4) & c\in\mathbb C,\\
 28/13 & c\in\mathbb R .
 \end{cases}
$$

See [Optimal.bound](MandelbrotArea/OptimalOrbit.lean) and
[Diametric.bound](MandelbrotArea/DiametricOrbit.lean) in
`MandelbrotArea.Periods.Renorm.Visits`. The first exponent optimizes
one scalar comparison below. Sharpness for the family is open here.

## Complex parameters

Suppose $n$ is a first failure and write $y=P_n$. No earlier $P_i$
equals $y$ since that cycle would have to attract. Fix $i<n$ and
$R>0$ such that $|P_k-y|\ge R$ for $k<n-i$. With $u=|P_i-y|/R$,
[the inverse disk estimate](Cubic.md) gives
$$
 \frac{|D_i|}{|D_n|}\le (1+b)^2\frac{u+b}b,\qquad 0<b\le1.
$$
Choose $2b^2/(1-b)=u$. Put $\kappa=4/(3\alpha)$. The
[scalar bound](MandelbrotArea/OptimalVisit.lean) gives
$$
 \frac{(1+b)^3}{1-b}\le(1+u^\kappa)^\alpha.
$$
At $u=1$ the minimum on the right side of the inverse disk estimate
is $27/4$ at $b=1/2$. This forces $\alpha\ge\log_2(27/4)$ for such
a comparison.

For the proof take the log of the proposed upper bound divided by
the lower expression. This function vanishes at $0$ and $1/2$.
Its derivative has the [sign](MandelbrotArea/OptimalEnvelope.lean)
of $P(b)=\kappa\log u-\log(3b/(2-b))$. In turn $P(1/2)=0$ and
$P'$ has the sign of the increasing function
$\kappa(4+b^2/(1-b))-2$, positive at $1/2$.
Thus the log ratio increases after $1/2$, and on the first half
its minimum is at an endpoint.

By the first failure,
$$
 (n+1)R^\kappa<(i+1)(R^\kappa+|P_i-y|^\kappa).
$$
Take $j<n$ minimizing $r=|P_j-y|$ and $i<n-j$ minimizing
$R=|P_i-y|$ on that prefix. Apply the inequality at $i$ with
radius $r$ and at $j$ with radius $R$. Adding contradicts
$(i+1)+(j+1)\le n+1$.

## Real parameters

For $A<y<B$ with $(A,B)$ clear of the first $m$ positive iterates
of zero, take any real preimage $x$ of $y$ at time $m$. Write
$\mathcal D(A,B)$ for the open disk of diameter $(A,B)$.
[Diametric.pull](MandelbrotArea/DiametricPull.lean) constructs an
inverse $g$ of $f_c^m$ taking $y$ to $x$ throughout that disk and proves
for $w\ne y$ in the disk, with $D=(f_c^m)'(x)$,
$$
 \frac1{w-y}-\frac1{D(g(w)-x)}
 \in\mathcal D\left(\frac1{A-y},\frac1{B-y}\right).
$$
Indeed take the last inverse square root, sending $w,y$ to $v,u$
in the disk with real endpoints $L,U$ lifting the two endpoints.
If $E$ is the reciprocal difference for the shorter chain, the new
difference is $(E-1/(v+u))/(2u)$. Negative inversion of a disk away
from zero gives a disk. Add the two disks and divide by $2u$.
The endpoint calculation uses
$(1/(L-u)-1/(L+u))/(2u)=1/(L^2-u^2)$ and likewise at $U$.
[Diametric.step](MandelbrotArea/DiametricStep.lean) handles both signs.

For $A=y-R$, $B=y+R$, the image of the smaller disk of radius
$bR$, $0<b<1$, therefore contains the disk of radius
$bR/((1+b)|D|)$ about $x$. This [improves the estimate](MandelbrotArea/DiametricSegment.lean)
to $(1+b)(u+b)/b$ via the same attracting disk argument.
The endpoint $b=1$ follows by continuity.

Use the two earlier visits $i,j$ above and put $x=\sqrt{r/R}$,
$h=13x/14$. The bounds with $b=x,1$ respectively give
$$
 \frac{|D_j|}{|D_n|}\le(1+x)^2\le(1+h)^{28/13},\qquad
 \frac{|D_i|}{|D_n|}\le2(1+x^2)/x^2\le(1+1/h)^{28/13}.
$$
[DiametricBalance](MandelbrotArea/DiametricBalance.lean) uses Bernoulli's
inequality and
$$
 2^{13}(13/14)^{28}x^2\left(\frac{1+x^2}{(1+x)^2}\right)^{13}\le1.
$$
The [maximum argument](MandelbrotArea/DiametricMaximum.lean) checks
the endpoints and the zeros of $x^3+14x^2-12x+1$ in $(0,1)$
by rational inequalities. Now $n+1<(j+1)(1+h)$ and
$(n+1)h<(i+1)(1+h)$ are incompatible.

## Coverage and the unweighted sum

Let $q=n+1$, $k=4\lceil\log_2q\rceil+1$, $W=\sum_{j=0}^n|D_j|^{-1}$,
and $B=\min_{j<n}|P_j|$ for $n>0$. If `InfiniteReturns c` and, for
unbounded $q$, both $|D_q|$ and
$$
 k^8q^4W^2 |P_n|/B^5
$$
are bounded, then `Ample c`. [PushRingWeights](MandelbrotArea/PushRingWeights.lean)
retains the measured $W$ in the [escaping area argument](EscapeMass.md).
By [OptimalMass](MandelbrotArea/OptimalMass.lean), $W\le q^{1+\alpha}$.
Thus [PushRingPowers](MandelbrotArea/PushRingPowers.lean) permits
replacing $q^4 W^2$ by $q^{6+2\alpha}$. For real parameters at
renormalization levels $|D_q|$ is already uniformly bounded, and
$6+2\alpha=134/13$. The remaining ratio condition is unproved in general.

For complex $c$ the [sublevel theorem](MandelbrotArea/OptimalSublevel.lean)
uses the rational threshold
$$
 U_m=\{c:27^m|D_{2^m-1}(c)|<4^m\}.
$$
Each $U_m$ lies in the attracting locus and each attracting parameter
belongs to every sufficiently late $U_m$. In the convention of
[the radial sum](Towers.md),
$$
 \sum_{|w|=1} R(w)=-2\lim_{m\to\infty}|U_m|.
$$
This equality is unconditional. A finite evaluation remains open.
