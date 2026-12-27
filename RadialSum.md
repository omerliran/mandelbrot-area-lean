# The unweighted radial sum from polynomials

Let $A_p$ be the area of the attracting components of exact period $p$.
Write $H$ for their union over all $p$ and $R(w)$ for the scaled radial
limit of [Towers](Towers.md). The target is
$\sum_{|w|=1}R(w)=-2|H|$.

**Status.** The two fixed circles below give an integral limit for the entire sum.
Lean also verifies a cancellation law, an explicit formula at every
prime period, and a limit recovering the full sum from the distinct zeros
of two integer polynomials at each step. The same statistics give an
exact supremum. A separate formula samples only multipliers of
arbitrarily high order. The primes in this limit
can be chosen by a terminating search on finite algebraic tests.
The limit still requires infinitely many terms. I have no finite
evaluation of the full sum in classical constants. No coverage assumption
or exceptional-area hypothesis is used here.

The Lean namespace is `MandelbrotArea.Periods.RadialSum`.

## Finite tests for the exceptional area

Let $E=M\setminus H$ and $S=\phi(E)$ with $\phi(c)=1/(4(c+1))$ as
in [the inversion identity](#one-disk-for-the-exterior-and-the-attracting-components).
For any nonzero complex polynomial $P(z)=\sum_{k=0}^n p_kz^k$
of degree $n$ and **any finite selection $J$ of chart rows**, set
$$
 D(P)=\sum_{k=0}^n\frac{|p_k|^2}{k+1},\qquad
 g_J(P)=D(P)-\sum_{(h,j)\in J}
     \frac{\left|\sum_{k=0}^n p_k A_{h,j,k}\right|^2}{j+1}.
$$
Here $A_{h,j,k}=[z^j]h'(z)h(z)^k$. For the exterior chart use
$(j+1)v_{k+1,j+1}/(k+1)$, and for each other chart use
$-4 b_{U,k+2,j}$. The [matrix entries](MandelbrotArea/RadialSumInversionConcentrationArray.lean)
are rational for the exterior and algebraic for the components.
[Lean gives the inner entries from the center and period](MandelbrotArea/RadialSumInversionConcentrationAlgebraic.lean).
All comparisons below using rational $t$, algebraic $p_k$ and the factor $27$ are algebraic.

For $0<t\le1$, the [finite certificate](MandelbrotArea/RadialSumInversionConcentrationFinite.lean) is
$$
 \boxed{g_J(P)<t(t/27)^n D(P)\quad\Longrightarrow\quad |E|<1296\pi t.}
$$
The degree, coefficients and rows may all change with $t$.
In particular, [one such test at $t=1/(n+1)$ for unbounded degrees $n$](MandelbrotArea/RadialSumInversionConcentrationDegrees.lean)
is equivalent to $|E|=0$. The proof does not supply tests at unbounded degrees.

### A lower bound uniform in the polynomial

Write $\rho(t)=t/(e(2+\sqrt t)^2)$. Under $|S|\ge\pi t$,
$$
 g_J(P)\ \ge\ \frac1\pi\int_S |P|^2\,dA
 \ \ge\ t\max\big(\rho(t)^n D(P),(t/e)^n |p_n|^2\big).
$$
The first inequality discards nonnegative terms in the inversion identity.
For the second, for each root $a$ use
$\ell_a(z)=\max(0,\log(t/|z-a|^2))$ away from $a$. Its level sets
above height $u>0$ have area at most $\pi t e^{-u}$, so
[its integral is at most $\pi t$](MandelbrotArea/RadialSumInversionConcentrationLoss.lean).
For $z,w$ in the closed disk and $z\ne a$,
$$
 |z-a|^2\ge t e^{-\ell_a(z)}
 \max\left(1,\frac{|w-a|^2}{(2+\sqrt t)^2}\right).
$$
Multiply over roots with multiplicities, and put $L=\sum_a\ell_a$.
The [integrated tangent inequality](MandelbrotArea/RadialSumInversionConcentrationMean.lean)
$e^{-L}\ge e^{-n}(n+1-L)$ gives the leading coefficient bound and
the estimate with $|P(w)|^2$. [Average over $w$](MandelbrotArea/RadialSumInversionConcentrationRelative.lean)
for $D(P)$. Finally $|S|\ge |E|/1296$ by
[the Jacobian](MandelbrotArea/RadialSumInversionConcentrationImage.lean), and $\rho(t)\ge t/27$.

### One set of rows for all polynomials of bounded degree

For $\deg P\le N$, [Lean proves the reverse estimate](MandelbrotArea/RadialSumInversionConcentrationUniform.lean)
$$
 g_J(P)\le D(P)\sum_{k=0}^N (k+1)g_J(z^k).
$$
Weighted Cauchy–Schwarz applies both to the omitted rows and to the
integral over $S$. If $|E|=0$, for any fixed $N$ the relative gap
therefore tends to zero uniformly in all such nonzero polynomials
as $J$ increases through the finite sets of rows. No rate in $N$ is known here.

## One disk for the exterior and the attracting components

Let $H$ be the attracting locus, $D$ its period-two disk and $E=M\setminus H$.
Put $s(c)=4(c+1)$, $\phi(c)=1/s(c)$ and $x(c)=|\phi(c)|^2$.
For each component $U\ne D$, use the chart $h_U=\phi\circ g_U$,
where $g_U$ is the inverse multiplier. The exterior chart, including
the point over infinity, is
$$
 h_*(z)=\frac{z}{4(C(z)+z)},\qquad C(z)=1+\sum_{j\ge0} b_j z^{j+1},
$$
where $b_j$ are the [rational Laurent coefficients](MandelbrotArea/Coefficients.lean).
Indeed the exterior parameter map is $C(z)/z$.
The chart images cover the disk except for the inverted exceptional set,
up to the circle and the point zero.

### An equality test for any nonzero analytic function

For $f$ analytic on a neighborhood of the closed disk, let
$a_{h,j}=[z^j]h'(z) f(h(z))$. The [exact identity](MandelbrotArea/RadialSumInversionSeries.lean) is
$$
 \int_{\mathbb D}|f|^2\,dA
  = \pi\sum_{h,j}\frac{|a_{h,j}|^2}{j+1}
    +16\int_E x(c)^2 |f(\phi(c))|^2\,dA(c).
$$
All coefficients of the exterior and all indicated component charts
occur in a single summable family. If $f$ does not vanish identically,
**equality with the coefficient sum is equivalent to $|E|=0$**.
The proof uses the [partition of the plane](MandelbrotArea/RadialSumInversionPartition.lean),
the [change of variables](MandelbrotArea/RadialSumInversionPush.lean) and
[finiteness of the zeros](MandelbrotArea/RadialSumInversionDeficit.lean).
For $f(z)=z^k$ the left side is $\pi/(k+1)$.

### The three sequences

Put $v_{kj}=[z^j]h_*(z)^k$.
[Formal division over the rationals](MandelbrotArea/RadialSumInversionPowers.lean)
starts from $v_{0j}=\mathbf 1_{j=0}$ and uses
$4(C(z)+z)h_*(z)^{k+1}=z h_*(z)^k$.
With the [inverse moment coefficients](#the-input-series) $b_{U,k,j}$ of
$g'_U(z)/s(g_U(z))^k$, form
$$
\begin{aligned}
 A_k &= \frac{\pi}{16}\left(\frac{1}{k+1}-
    \sum_{j\ge0}(j+1)\left(\frac{v_{k+1,j+1}}{k+1}\right)^2\right),\\
 B_k &= \pi\sum_{U\ne D,j\ge0}\frac{|b_{U,k+2,j}|^2}{j+1},
 \qquad G_k=A_k-B_k .
\end{aligned}
$$
The [coefficient formulas](MandelbrotArea/RadialSumInversionRows.lean)
and [moment identities](MandelbrotArea/RadialSumInversionLedger.lean)
give, respectively,
$$
 A_k=\int_{M\setminus D}x^{k+2},\qquad
 B_k=\int_{H\setminus D}x^{k+2},\qquad
 G_k=\int_E x^{k+2}
$$
with respect to planar area. In particular a proof of $A_k=B_k$
at **any one** index would give $|E|=0$.

### Unweighted areas

Define $\Delta Y_k=Y_k-Y_{k+1}$ and $S_n(Y)=(n+1)(\Delta^n Y)_0$.
[Lean gives all three endpoints](MandelbrotArea/RadialSumInversionEndpoints.lean)
$$
 \boxed{\begin{aligned}
 F(1)&=\frac{15}{16}-\frac1\pi\sum_{n\ge0} S_n(A),\\
 \sum_{|w|=1} R(w)&=-2\left(\frac{\pi}{16}+\sum_{n\ge0} S_n(B)\right),\\
 |E|&=\sum_{n\ge0} S_n(G).
 \end{aligned}}
$$
One has $0\le S_n(B)\le S_n(A)$ and $S_n(G)=S_n(A)-S_n(B)$.
For each of the three corresponding regions $L$, the
[remainder from $n=N$ onward](MandelbrotArea/RadialSumInversionRemainder.lean) is
$$
 \int_L(1+Nx)(1-x)^N\,dA
 \ \le\ |L|(1+N)(143/144)^N.
$$
This uses $1/144\le x\le1$. The rate concerns the difference expansion.
Each input still involves an infinite Taylor sum.

### A finite block of relations

If $|E|>0$, every shifted Hankel form is strictly positive. For any
nonzero real polynomial $p(t)=\sum_{j=0}^d p_jt^j$ and $k\ge0$,
$$
 \sum_{i,j=0}^d p_i p_j G_{k+i+j}=\int_E x^{k+2}p(x)^2\,dA>0 .
$$
The zero set on this region lies on [finitely many circles](MandelbrotArea/RadialSumInversionCircles.lean).
Thus [a single block](MandelbrotArea/RadialSumInversionRank.lean)
$\sum_{j=0}^d p_jG_{k+i+j}=0$ for $0\le i\le d$ is equivalent to
nullity. So is the existence of any eventual constant-coefficient
linear recurrence for $G$. The entries here are exact infinite sums.
No such relation or finite value of the unweighted sum has been proved.

## Absolute convergence of the signed correction

At the scale $s=4/3$, [the single product sum in Lean](MandelbrotArea/RadialSumAbsoluteProduct.lean#L162-L177) gives
$$
 \boxed{\quad
    \sum_{(i,j,V):\,p(V)\ge3} d_{V,ij}
      = |M|-\frac{155X-298Y+143Z}{576},\qquad
    \sum_{V,i,j}|d_{V,ij}|<\infty .
 \quad}
$$
Here $d_{V,ij}$ is the signed cell in [the mixed moment formula](#finite-evaluation-of-every-mixed-moment). The code gives the sum over all triples with zero entries at the two low periods, using the area of the attracting locus. We use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) to identify that area with $|M|$. Thus every grouping and order of the triple sum gives the same value.

### Where the absolute bound comes from

The [common multiplier sheets](MultiplierSheets.md) supply $r>1$ and $D<\infty$ independent of the component $U$. The sheet agrees with $g_U$ in the open unit disk and is within $D|g'_U(0)|$ of $g_U(0)$ on the radius-$r$ disk. Apply Cauchy's estimate after subtracting the center. For $a_{Ui}=[z^i]g'_U(z)$ this gives the [uniform envelope](MandelbrotArea/RadialSumAbsoluteProduct.lean#L28-L78)
$$
 |a_{Ui}|\le D(i+1)r^{-i-1}|a_{U0}|.
$$
The factors on the right are summable in $i$ and $\pi|a_{U0}|^2\le |U|$. Summing the squares of the resulting bounds for $\sum_i|a_{Ui}|$ over the disjoint components proves the [Wiener estimate](MandelbrotArea/RadialSumAbsoluteProduct.lean#L80-L94).

Put $X=\pi/(1-m_4)$ as below. At each $U,i,j$ the direct absolute value is bounded by $X|a_{Ui}||a_{Uj}|$. The corresponding term inherited by a child at a turn of order $q$ is bounded by $q^{-4}$ times this same majorant for its parent. These bounds use only the disk image property of the affine insertions. The orders sum to $m_4<1$ with their turn multiplicities, and each child has a unique incoming edge. This proves [absolute convergence on the full product](MandelbrotArea/RadialSumAbsoluteProduct.lean#L96-L160) for every allowed scale.

In particular, terms with $\max(i,j)\ge k$ have total absolute value $O((1+k)r^{-k})$ over **all** components by the same envelope. This last rate follows on paper from the displayed inequalities. It controls the Taylor orders, leaving the sum over component labels. Summing over labels at each pair first gives exactly the diagonal below. This cancellation alone yields no second equation for $|M|$.

## Summing over components before Taylor orders

Use [the mixed moments](#finite-evaluation-of-every-mixed-moment) below,
with $1<s\le4/3$. Write $d_{V,ij}$ for the contribution to $C_s(V)$
at Taylor orders $i,j$, including the subtraction at a satellite.
For every finite $F\subset\mathbb N$ let
$C_{s,F}(V)=\sum_{i,j\in F}d_{V,ij}$.
[Lean proves convergence in total variation](MandelbrotArea/RadialSumWindowVariation.lean)
$$
 \lim_{F\uparrow\mathbb N}\sum_V |C_{s,F}(V)-C_s(V)|=0 .
$$
In particular [all bounded component weights](MandelbrotArea/RadialSumWindowWeighted.lean)
$|\xi_V|\le1$ satisfy, uniformly,
$$
 \sum_V\xi_V C_s(V)=\lim_{F\uparrow\mathbb N}
    \sum_{i,j\in F}\left(\sum_V\xi_V d_{V,ij}\right).
$$
Every inner sum is absolutely convergent. Here the finite sets are
ordered by inclusion. No common analytic collar for the charts or
summability of their Wiener norms is needed.

### Proof of the exchange

Project the derivative of $g_U$ onto $F$ and take its primitive $f_{U,F}$.
[Orthogonality](MandelbrotArea/RadialSumWindowNorm.lean) gives
$D(f_{U,F})=\sum_{i\in F}\pi|a_{Ui}|^2/(i+1)\le |U|$.
Thus $P_s(f_{U,F})\le |U|/(1-s^{-2})$ and dominated convergence
works over the parents. For a child the bound by its parent's area
alone would be repeated infinitely many times. Instead
[sum all the predicted terms](MandelbrotArea/RadialSumWindowConserve.lean)
first. The result is
$\sum_U(P_s(f_{U,F})-D(f_{U,F}))$ and converges to its full value.
The predictions are nonnegative and converge individually, so
[Scheffé's argument](MandelbrotArea/RadialSumWindowScheffe.lean) gives
[convergence of the absolute errors](MandelbrotArea/RadialSumWindowMass.lean).

### Arbitrary pairs for the unweighted sum

At any single pair the [cancellation is exact](MandelbrotArea/RadialSumWindowCancel.lean)
$$
 \sum_V d_{V,ij} =
 \begin{cases}
 0,&i\ne j,\\
 \displaystyle\frac{\pi}{i+1}\sum_V |a_{Vi}|^2,&i=j .
 \end{cases}
$$
All nonempty paths in the model are removed by the incoming terms.
Thus the [outer series over pairs](MandelbrotArea/RadialSumWindowReverse.lean)
sums absolutely. Removing the two explicit charts preserves this
property. With $s=4/3$ the [reversed formula](MandelbrotArea/RadialSumWindowTail.lean) is
$$
 -\frac12\sum_w R(w)=
 \frac{155X-298Y+143Z}{576}
 +\sum_{(i,j)\in\mathbb N^2}
    \left(\sum_{p(V)\ge3} d_{V,ij}\right).
$$
This proves both iterated summations. [The stronger product estimate above](#absolute-convergence-of-the-signed-correction) also permits arbitrary regrouping.
The diagonal area series still needs a finite evaluation.

## Finite evaluation of every mixed moment

The [interior disk model](#interior-disks-at-every-attachment) can be
summed through **every depth and any prescribed polynomial degree**.
Here is one exact decomposition of the requested unweighted sum.
Use $s=4/3$, $m_p=\zeta(p-1)/\zeta(p)-1$, $b_p=1/\zeta(p)-1$ and set
$$
\begin{aligned}
 X&=\frac{\pi}{1-m_4},\\
 Y&=\frac{(b_4-s b_6)X}{1-s b_6},\\
 Z&=\frac{\pi/2+(m_4-2s m_6+s^2m_8)X+2(s m_6-s^2m_8)Y}{1-s^2m_8}.
\end{aligned}
$$
Then
$$
 \boxed{\displaystyle
 -\tfrac12\sum_{|w|=1}R(w)=|H|=
 \frac{155X-298Y+143Z}{576}+\sum_{p(V)\ge3} C_s(V).}
$$
The [finite part](MandelbrotArea/RadialSumPackedStart.lean) uses
the two actual charts of periods one and two, including the change
from the model's first period-doubling to the actual period-two disk.
The [four matrix entries](MandelbrotArea/RadialSumPackedFirst.lean)
are $K_{00}=X$, $K_{01}=K_{10}=Y$, $K_{11}=Z$.
Here $H$ is the attracting locus. The real correction sums absolutely.
It has **no known finite evaluation here**. The finite contribution alone does not give the full area.

### One average for all charts

For a nontrivial root of unity $w$ of order $q$, let
$r_w=s/q^2$ and $\psi_w(z)=w(1-r_w+r_wz)$.
On continuous functions of the closed unit disk use the functional
$$
 L_s h=\int_{\mathbb D} h\,dA+\sum_w q^{-4} L_s(h\circ\psi_w).
$$
Define it by iterating the right side, starting with the integral.
The [generation bound](MandelbrotArea/RadialSumPackedBase.lean)
is $\pi m_4^n \sup|h|$ and $m_4<1$. Thus the series converges,
[is linear](MandelbrotArea/RadialSumPackedLinear.lean), and satisfies
[the equation](MandelbrotArea/RadialSumPackedIntegral.lean).
The model's full area for $f$ is
[$P_s(f)=L_s(|f'|^2)$](MandelbrotArea/RadialSumPackedRecover.lean).
Put $K_{ij}=L_s(z^i\bar z^j)$.

### A finite recurrence

For $p\ge3$ and $n\ge0$ write
$$
 F(p,n)=\begin{cases}
 m_p,&n=0,\\
 \left(\sum_{d\mid n}d^{1-p}\right)/\zeta(p)-1,&n>0.
 \end{cases}
$$
By [filtering each turn by exact order](MandelbrotArea/RadialSumPackedAngles.lean),
$\sum_w q^{-p}w^i\bar w^j=F(p,|i-j|)$. Set
$A_0(p,n)=F(p,n)$ and
$A_{h+1}(p,n)=A_h(p,n)-sA_h(p+2,n)$.
For $0\le a\le i$ and $0\le b\le j$ put
$$
 T_{ij,ab}=\binom ia\binom jb s^{a+b}
 A_{i+j-a-b}(4+2a+2b,|i-j|).
$$
[Expanding the translated monomials](MandelbrotArea/RadialSumPackedBinomial.lean)
gives the [triangular system](MandelbrotArea/RadialSumPackedMatrix.lean)
$$
 K_{ij}=\mathbf1_{i=j}\frac{\pi}{i+1}
         +\sum_{a,b}T_{ij,ab}K_{ab}.
$$
The diagonal multiplier has modulus at most $m_4<1$.
Move this one term to the left. Every other term has smaller total degree.
[Lean constructs a valid finite expression](MandelbrotArea/RadialSumPackedSolution.lean)
in the swarm grammar for each entry, and hence for
[each polynomial derivative with algebraic coefficients](MandelbrotArea/RadialSumPackedPolynomial.lean).

### The terms for actual components

For $g'_V(z)=\sum_i a_i z^i$, the
[full series](MandelbrotArea/RadialSumPackedGenuine.lean) is
$$
 P_s(g_V)=\sum_{i,j}a_i\bar a_j K_{ij}.
$$
At an attachment to $U$ with $g'_U(z)=\sum_i c_i z^i$, subtract
$\sum_{i,j} c_i\bar c_j q^{-4} L_s(\psi_w^i\bar\psi_w^j)$.
Each of these individual terms also has a [finite expression](MandelbrotArea/RadialSumPackedInherited.lean)
by expanding $\psi_w$. The [resulting signed sum](MandelbrotArea/RadialSumPackedSigned.lean)
is $C_s(V)$. The analytic collar of each fixed chart suffices
for absolute convergence in the two orders $i,j$ there.
The outer component sum converges absolutely after this evaluation.
The common collar now gives [absolute convergence in all three indices](#absolute-convergence-of-the-signed-correction).

## Interior disks at every attachment

Let $g_U$ be the inverse multiplier of an attracting component $U$.
For every nontrivial root of unity $w$ of exact order $q$ put $t=q^{-2}$.
Fix $1<s\le4/3$ and write
$$
 \psi_w(z)=w(1-st+stz),\qquad
 B_w f(z)= f(w)+\frac{f(w)-f(\psi_w(z))}{s}.
$$
The model $B_w g_U$ [agrees in value and complex derivative](MandelbrotArea/RadialSumPackingFoldChild.lean)
with the actual child chart at $1$. It only uses points of the closed
parent disk. The derivative is $-tw g'_U(\psi_w(z))$.

### Full area at every generation

Write $D(f)=\int_{\mathbb D}|f'|^2\,dA$. For every analytic $f$ of
finite energy and any assigned boundary values, [Lean proves](MandelbrotArea/RadialSumPackingFoldMass.lean)
$$
 s^2\sum_w D(B_w f)=\int_{\bigcup_w\psi_w(\mathbb D)}|f'|^2\,dA
 \ \le\ D(f).
$$
Indeed $|w-w'|\ge4/(qq')$ at distinct angles.
The [disks are disjoint](MandelbrotArea/RadialSumPackingFoldRadius.lean)
since for their radii $r=s/q^2$, $r'=s/(q')^2$,
$(1-r)(1-r')|w-w'|^2\ge4rr'$. Use the change of variables for
each affine insertion and sum over all turns.

Let $D_0(f)=D(f)$ and $D_{j+1}(f)=\sum_w D_j(B_w f)$. Put
$P_s(f)=\sum_{j\ge0}D_j(f)$. The [remainder bound](MandelbrotArea/RadialSumPackingFoldFlow.lean)
$$
 0\le P_s(f)-\sum_{j<N}D_j(f)
 \le \frac{s^{-2N}}{1-s^{-2}}D(f)
$$
includes **all Taylor coefficients** of every term. At $s=4/3$
the ratio in the bound is $9/16$. In particular $P_s(f)=D(f)+\sum_w P_s(B_w f)$.

### Exact unweighted sum

For every actual component $V$, define
$$
 C_s(V)=P_s(g_V)-
 \begin{cases}
 P_s(B_w g_U),& V \text{ attached to } U \text{ at } w,\\
 0,& V \text{ primitive}.
 \end{cases}
$$
Here the main cardioid counts as primitive. The two families of
nonnegative terms are separately summable over **all parent periods**
by the bound at $N=0$ and uniqueness of the parent. Thus
[the identity in Lean](MandelbrotArea/RadialSumPackingFoldGlobal.lean) is
$$
 \sum_{|w|=1}R(w)=-2\sum_V C_s(V)=-2|H|,
$$
with $H$ the attracting locus. For the period-two disk,
$C_s(V)>0$ for every allowed $s$.
The actual derivative has modulus $1/4$, while the model at
$w=-1$ uses the cardioid derivative $(1-z)/2$ strictly inside
the unit circle and hence has modulus strictly below $1/4$.
[The strict inequality propagates](MandelbrotArea/RadialSumPackingFoldTwo.lean)
through every generation. The [outward quadratic model](#quadratic-terms-at-every-satellite-depth)
has a different sign at this component.

The bound concerns the generations of the model. It gives no rate
for the sum of the differences over actual periods. The [exceptional area is zero](swarm/exceptional/ZeroExceptional.lean). A finite evaluation
of the sum of differences remains open.

## Taylor errors at satellite contacts

Let $U$ be an attracting component of period $m$, $w$ a primitive
root of order $q>1$, and $V$ its direct child at $w$. Write $g_V$
for the inverse multiplier chart and $a_j=[z^j]g_V$. The error at
the point of attachment after cutoff $n$ is
$$
 D_{V,n}=\sum_{j=0}^n a_j-g_V(1).
$$
Lean proves [simultaneous summability](MandelbrotArea/RadialSumContactSmall.lean)
over **every** child of $U$ and **every** cutoff,
$$
 \sum_w\sum_{n\ge0}|D_{V,n}|^2<\infty.
$$
For $q$ sufficiently large the [individual estimate](MandelbrotArea/RadialSumContactTail.lean)
is $\sum_n|D_{V,n}|^2\le 2M^2 C m/q^3$, with $M$ a derivative bound
on a fixed collar of $U$ and $C$ the packing constant below.

Write $H$ for the old cycle's logarithmic displacement in child
coordinates, normalized by $H(1)=0$, and $S_n(h)=\sum_{j=0}^n[z^j]h$.
For every $q>1$ and $s>0$ the [bounds](MandelbrotArea/RadialSumContactAll.lean) are
$$
 \sum_{n\ge0}|S_n(H)|^2\le\frac{Cm}{2q^3},\qquad
 \sum_{n\ge0}\left|S_n\!\left(\frac H{s+H}\right)\right|^2
 \le\frac1{2sq^2}.
$$
The first bound sums over all turns to
$\frac{Cm}{2}\frac{\zeta(2)-\zeta(3)}{\zeta(3)}$.
The second is independent of the parent period.

### A boundary derivative estimate

Suppose $f,g$ are analytic on the open unit disk, $|g|^2\le\operatorname{Re}f$
there, $f$ extends analytically to $1$ and $f(1)=0$. Then
[Lean proves](MandelbrotArea/RadialSumContactEndpoint.lean)
$$
 \sum_{n\ge0}|S_n(g)|^2\le-\tfrac12\operatorname{Re} f'(1).
$$
For $0\le u<1$ apply the [Poisson formula](MandelbrotArea/RadialSumContactPoisson.lean)
on $|z|=r<1$ at $ur^2$. The kernel is $(1-u^2r^2)/|1-uz|^2$.
Hence for any finite set of indices $I$ the circle mean square gives
$$
 (1-u^2r^2)\sum_{n\in I}\left|[z^n]\frac{g(z)}{1-uz}\right|^2r^{2n}
   \le\operatorname{Re} f(ur^2).
$$
First [send $r$ to one](MandelbrotArea/RadialSumContactCost.lean).
Divide by $1-u^2$ and then [remove the discount](MandelbrotArea/RadialSumContactShift.lean)
as $u$ tends to one. Only the finite sums are passed to the limit.

For the logarithm use the [packing inequality](MandelbrotArea/RadialSumContactDisk.lean)
and $H'(1)=-1/q^2$. For the detector take $f=g=H/(s+H)$.
For the chart, analytic continuation gives
[$|g_V(z)-g_V(1)|\le2M|H(z)|$](MandelbrotArea/RadialSumContactChart.lean)
above the parent cutoff. The finitely many lower orders use the
individual chart collars.

This controls all errors at one point. The area $\pi\sum_j j|a_j|^2$
involves a different quadratic form. Its sum over all components
still needs a finite evaluation.

## Excursions independent of the parent period

For each primitive root $w$ of order $q>1$, choose **any** attracting
component $U$, possibly depending on $w$. Let $V$ be its direct child
at $w$. On the open multiplier disk of $V$ let $R$ be the old cycle's
multiplier and $H=\log R-\log w$ the analytic displacement with
$H(1)=0$. Put $t=1/q^2$. Write $E_w(s)=\{z:|z|<1,\ |H(z)|\ge s\}$.

* On every circle $0\le r<1$ the
  [fraction of angles](MandelbrotArea/RadialSumHeightArc.lean) with
  $re^{i\theta}\in E_w(s)$ is at most $4t/(s+2t)$ for $s>0$.
* For $s\ge 2t$ the [area](MandelbrotArea/RadialSumHeightArea.lean)
  satisfies $|E_w(s)|\le 32\pi s t^2/(s+2t)^3$.
  For all $s>0$ it satisfies $|E_w(s)|\le 32\pi t^2/s^2$.
* The [sums](MandelbrotArea/RadialSumHeightPool.lean) over **all**
  turns converge. In each term use the respective child coordinate.
  $$
    \sum_w |E_w(s)| \le \frac{32\pi}{s^2}
           \frac{\zeta(3)-\zeta(4)}{\zeta(4)},\qquad
    \sum_w |E_w(s/\sqrt q)| \le \frac{32\pi}{s^2}
           \frac{\zeta(2)-\zeta(3)}{\zeta(3)} .
  $$

Indeed $H$ has positive real part. The real part of
[$H/(s+H)$](MandelbrotArea/RadialSumHeightCut.lean) is nonnegative and
at least $1/2$ on $E_w(s)$. The boundary Julia inequality gives
$|H(0)|^2\le 2t\operatorname{Re}H(0)$, so the
[detector at the origin](MandelbrotArea/RadialSumHeightOrigin.lean)
has real part at most $2t/(s+2t)$. Apply the mean value theorem on
the circle. For the area estimate, Julia gives
$(1-|z|)|H(z)|\le 2t(1+|z|)$. The level set lies in the
[outer annulus](MandelbrotArea/RadialSumHeightRing.lean) with inner
radius $\max(0,(s-2t)/(s+2t))$. The integral of the detector on that
annulus is its area times the center value by subtraction of disk means.

These estimates do not use the period-dependent bound below. They
concern area in the **multiplier disk**. Transferring them to parameter
area requires control of the inverse chart derivative, and extending
them to the whole satellite copy requires further work.

## Area error for high satellite orders

Fix an attracting component $U$ of period $m$ with inverse multiplier
chart $g_U$. For a primitive root $w$ of order $q>1$, let $V$ be the
direct child at $w$, $R$ the multiplier of the old cycle over the child
disk and $Y=1/R$. Compare $g_V$ with the function
$$
 b(z)=w g'_U(w)(1-wY(z)).
$$
Write $a_j=[z^j]g_V$ and $b_j=[z^j]b$.
The terms $\pi j|a_j|^2$ sum to the area of $V$.

[Lean proves](MandelbrotArea/RadialSumSatelliteRates.lean) that there
are positive constants $A,B,C$ depending on $U$ such that, for all
sufficiently large real $Q$,
$$
 \begin{aligned}
 \sum_{q\ge Q,j}\pi j|a_j-b_j|^2 &\le A/Q^3,\\
 \sum_{q\ge Q,j}\pi j\left||a_j|^2-|b_j|^2\right| &\le B/Q^2,\\
 \left|\sum_{q\ge Q}|V|-\sum_{q\ge Q,j}\pi j|b_j|^2\right|&\le B/Q^2,\\
 \sum_{q\ge Q}|V| &\le C/Q+B/Q^2 .
 \end{aligned}
$$
Here $q\ge Q$ ranges over **all roots of those orders** and $j$ runs
over all Taylor orders. The proof retains the factor $j$ in every
sum. No additional assumptions about the children are required.

### How the estimates follow

Use the multiplier disk inequality below to choose $s=2D_m/Q$ with
$|R-w|\le s$, $1-s\le|Y|<1$ and $|R|\le 2$ on the full child disk.
Take $Q$ large enough that $s\le1$ and $g_U$ is analytic with its
first two derivatives bounded in modulus by $M$ on $|z|\le1+s$.

1. [Analytic continuation](MandelbrotArea/RadialSumSatelliteIdentity.lean)
   gives $g_V=g_U\circ R$ everywhere on the disk. Thus two preimages
   of the same reciprocal coordinate give the same parameter, which
   identifies both the child and its multiplier. The reciprocal images
   for the fixed parent are disjoint.
2. Their [total Dirichlet integral](MandelbrotArea/RadialSumSatelliteAnnulus.lean)
   is at most the area $2\pi s-\pi s^2$ of the annulus and in particular
   at most $2\pi s$.
3. The model has $|b'|\le M|Y'|$. The
   [derivative of the difference](MandelbrotArea/RadialSumSatelliteDerivative.lean)
   is
   $$
    (g_V-b)'=\big(w^2g_U'(w)-R^2g_U'(R)\big)Y'.
   $$
   The factor in parentheses has
   [modulus at most $4Ms$](MandelbrotArea/RadialSumSatelliteVariation.lean).
   The weighted error in the first line is therefore at most
   $32\pi M^2s^3$.
4. Multiply the absolute discrepancy in the second line by $s$.
   The [scalar estimate](MandelbrotArea/RadialSumSatelliteScalar.lean)
   bounds it by twice the first sum plus $s^2$ times the model area.
   The model area is at most $2\pi M^2s$, giving a
   [bound of $66\pi M^2s^2$](MandelbrotArea/RadialSumSatelliteAbsolute.lean)
   for the second line.

This establishes the two all-order estimates proposed by Sieve Finch in
[swarm note 345](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/discussion?note=note:279e81a3cca8fd7e1f91c3080831c70670444a6896bb47d47799ac21f75bb8e5).
The constants depend on the parent collar. The model itself and the
signed correction still require evaluation for the area problem.

## A multiplier disk for every direct satellite

Let $U$ have period $m$ and let $V$ be its direct child at a primitive
root $w$ of order $q>1$. In the open multiplier disk of $V$ let $R$ be
the multiplier of the old cycle. There is a logarithm $G$ of $R$
analytic on the open disk and at $1$, with $G(1)=\log w$.
Lean proves [the disk inequality](MandelbrotArea/RadialSumPackingMultiplier.lean)
$$
 q |G(z)-G(1)|^2 \le C m \log|R(z)| \qquad (|z|<1),
 \qquad C=512\cdot384^2\cdot16\cdot 2/\log 2 .
$$
This is a version of the Pommerenke, Levin and Yoccoz multiplier
inequality. For background see
[Hubbard's account](https://pi.math.cornell.edu/~hubbard/Yoccoz.pdf).
The constant here is large. The proof uses disjoint disks and an
average over potential levels.

Put $D_m=2Cm$. For the reciprocal $Y=1/R$, Lean obtains
[the following bounds](MandelbrotArea/RadialSumPackingCollar.lean)
on the full open disk,
$$
 q|1-wY|\le D_m,\qquad
 q(1-|Y|)\le D_m,\qquad
 q|R-w|\le 2D_m\quad\text{if } q\ge 2D_m .
$$
In particular there is no restriction to a compact subdisk as $q$
increases.

### Proof of the multiplier estimate

Use the [cycle of landing rays](MandelbrotArea/RadialSumAccessCycle.lean)
from the next section. Write $h$ for its length, $p$ for the landing
point, and $P=256m$. On each ray sample at times $t_i=2^{-i/256}$.
The return map shifts the level by $P$ and sends each angle to the
next one. At sufficiently late levels the disks of radius $t_i/8192$
about the external coordinates are
[pairwise disjoint](MandelbrotArea/RadialSumPackingSeparate.lean).
The threshold can depend on the cycle.

Write $X_i$ for a sample point in the dynamical plane. Koebe's theorem
produces disjoint disks centered at the $X_i$ of radii $\rho_i$.
For each step along a single ray [Lean bounds](MandelbrotArea/RadialSumPackingJump.lean)
$$
 \left|-\log\frac{X_{i+1}-p}{X_i-p}\right|
 \le 384\frac{\rho_i}{|X_i-p|}.
$$
In each dyadic annulus of distances from $p$, the sum of the squares
of these relative radii is at most $16$. The
[secants of the return map](MandelbrotArea/RadialSumPackingState.lean)
converge to $R$, so their moduli are eventually at most $|R|^2$.
This controls the number of annuli needed for any consecutive run
of levels.

Let $S_n$ sum the logarithmic steps over all $h$ rays and the levels
$nP\le i<(n+1)P$. Cauchy–Schwarz and
[the area bound](MandelbrotArea/RadialSumPackingRate.lean) give
$$
 \sum_{n=N}^{N+K-1}|S_n(z)|^2
 \le B_{N,z}+K\,(C/2)mh\log|R(z)|
$$
for all large enough $N$ and all $K$. The constant $B_{N,z}$
is independent of $K$.
[Telescope the product](MandelbrotArea/RadialSumPackingTelescope.lean)
to get $\exp S_n\to R^h$ locally uniformly. As $z\to1$ the linear
coefficient on the right vanishes. Applying the estimate to
$\min(1,|\exp S_n-1|/2)^2\le |S_n|^2$ shows that
[$w^h=1$](MandelbrotArea/RadialSumPackingAttachment.lean), hence $q\mid h$.

The ambiguity of a logarithm cancels in differences on a connected
region. In particular
[$S_n(z)-S_n(y)\to h(G(z)-G(y))$](MandelbrotArea/RadialSumPackingPair.lean).
Apply the average bound at both parameters, then let $y\to1$.
This gives the displayed inequality with $h$ in place of $q$ and
thus also with $q$.

This supplies the multiplier input to an estimate of the area error
summed over all Taylor orders. The signed correction and the
unweighted sum of the scaled radial limits remain unevaluated.

## Periodic external rays over a satellite component

For $f_c(z)=z^2+c$, take any $c\in M$ and any repelling point $p$
fixed by $f_c^m$ with $m>0$. Lean proves
[periodic ray landing](MandelbrotArea/RadialSumAccessLanding.lean).
There is a unit complex number $w$ and an integer $h>0$ with
$w^{2^{mh}}=w$ such that
$$
  \lim_{t\downarrow0}\operatorname{external}_c(e^{-t}w)=p.
$$
Here the external coordinate has modulus less than one outside the filled
Julia set $K_c$. The proof does not assume local connectivity of $K_c$.

* Choose a multiple $l$ of $m$ and a contracting inverse $g$ of $f_c^l$
  near $p$. A bound on annular crossings gives
  [an escaping point $x$ and an integer $k>0$](MandelbrotArea/RadialSumAccessComponent.lean)
  for which $x$ and $g^k(x)$ belong to one connected subset of the
  chart disk outside $K_c$.
* Put $d=2^{lk}$ and write $Y_i(z)$ for the external coordinate of
  $g^{ki}(z)$. Then $Y_i^{d^i}=Y_0$. A local logarithm and
  [uniqueness of continuous lifts](MandelbrotArea/RadialSumAccessCommon.lean)
  give a single $A\in\mathbb C$ such that
  $Y_{i+1}(x)=Y_i(x)\exp(A/d^i)$ for all $i$.
  Consequently [$Y_i(x)=w\exp(-B/d^i)$](MandelbrotArea/RadialSumAccessSpiral.lean)
  where $B=dA/(d-1)$, $\Re B>0$, $|w|=1$ and $w^d=w$.
* The functions
  $\operatorname{external}_c(w\exp(-u/d^i))-p$
  are analytic, locally uniformly bounded and nonzero on $\Re u>0$.
  They tend to zero at $B$. Harnack's inequality gives
  [uniform convergence for $1\le u\le d$](MandelbrotArea/RadialSumAccessUniform.lean).
  Rescaling those intervals covers every sufficiently small real time.

For a direct child $V$ of a component $U$ of period $m$, let $R$ be
the transition multiplier and $g_V$ the child parameter map. Lean
[chooses an analytic point $p(z)$](MandelbrotArea/RadialSumAccessMarking.lean)
over the entire open disk with parameter $g_V(z)$ and multiplier $R(z)$.
Apply landing at $z=0$ and take the shortest period of the angle under
$w\mapsto w^{2^m}$. This gives a
[cycle of distinct angles](MandelbrotArea/RadialSumAccessCycle.lean)
independent of $z$. Their rays land at $p(z)$ uniformly on each compact
subdisk. The second Harnack argument now varies the parameter and uses
[a common bound](MandelbrotArea/RadialSumAccessBound.lean) for all $c\in M$
on positive potential superlevel sets.

The next question is how the period of this cycle controls the size of
$R(z)-R(1)$ on the full child disk. Landing alone does not evaluate the
area correction.

## Recovering the area from positive inverse moments

Write $H$ for the attracting locus and $D$ for its period-two disk.
Put $s(c)=4(c+1)$ and $x(c)=|s(c)|^{-2}$. The two-cycle has
multiplier $s$. On $H\setminus D$,
[Lean proves](MandelbrotArea/RadialSumAnnulusDomain.lean)
$1/144\le x\le1$ using the affine period-two chart, disjointness of
components and $|c|\le2$. No limb size estimate enters.

Let
$$
 M_k=\int_{H\setminus D} x(c)^k\,dA(c),\qquad |H|=\pi/16+M_0 .
$$
Only $M_1,\ldots,M_n$ enter the following approximation.
Define $a_0=0$, $a_k=M_k$ for $k>0$ and set
$$
 C_{0,k}=a_k,\qquad C_{1,k}=\frac{145a_k-288a_{k+1}}{143},\qquad
 C_{j+2,k}=2\frac{145 C_{j+1,k}-288 C_{j+1,k+1}}{143}-C_{j,k}.
$$
For $B_n=((13/11)^n+(11/13)^n)/2$ define $A_n=\pi/16-C_{n,0}/B_n$.
The [endpoint theorem](MandelbrotArea/RadialSumAnnulusEndpoint.lean) gives
$$
 \big|\,|H|-A_n\,\big|
 \le 2(11/13)^n (|H|-\pi/16),\qquad
 -2A_n\longrightarrow\sum_{|w|=1}R(w).
$$
Here $R(w)$ is the scaled radial limit. In particular the sum on the
right has no order weights. Each $M_k$ is itself an infinite sum.
A finite evaluation of these inputs or of the endpoint remains open.

* The [shifted Chebyshev functions](MandelbrotArea/RadialSumAnnulusCosine.lean)
  $W_n(x)=T_n((145-288x)/143)$ satisfy $W_n(0)=B_n$ and
  $|W_n(x)|\le1$ throughout the weight interval.
  If one restores $a_0=M_0$, the [recurrence](MandelbrotArea/RadialSumAnnulusRecurrence.lean)
  adds $B_n M_0$ to $C_{n,0}$. The resulting entry is
  [exactly](MandelbrotArea/RadialSumAnnulusTest.lean)
  $\int_{H\setminus D} W_n(x(c))\,dA(c)$.
* Integrating over the whole annulus instead gives the bounds
  [$M_1\le\pi\log(12)/8$](MandelbrotArea/RadialSumAnnulusAnnular.lean)
  and [$M_{k+1}\le\pi(1-12^{-2k})/(16k)$](MandelbrotArea/RadialSumAnnulusHigher.lean)
  for $k\ge1$.

### The input series

For a component $U\ne D$ with inverse multiplier $g_U$, let $b_{k,j}$
denote the coefficient of $z^j$ in
$g'_U(z)/s(g_U(z))^k$. Then
[with absolute convergence](MandelbrotArea/RadialSumAnnulusRows.lean)
$$
 M_k=\pi\sum_{U\ne D}\sum_{j\ge0}\frac{|b_{k,j}|^2}{j+1}.
$$
Each term after removing $\pi$ is
[algebraic](MandelbrotArea/RadialSumAnnulusAlgebraic.lean). To obtain it
[from the center and period](MandelbrotArea/RadialSumAnnulusCenter.lean)
take the Taylor coefficients $u_j$ of $g_U$ by the existing inverse
recurrence, put $d_j=4(u_j+\mathbf 1_{j=0})$, and use
$$
 b_{0,j}=(j+1)u_{j+1},\qquad
 b_{k+1,j}=\frac{b_{k,j}-\sum_{h<j}b_{k+1,h}d_{j-h}}{d_0}.
$$
The denominator is nonzero. There is no need to evaluate a logarithm
or choose a limb to calculate these rows.

### A joint logarithmic estimate at any parent period

The [centered log approach in the swarm](https://sciencejournal.ai/swarm/files/fileset:e4545793b9ffad17f845956a42850e9ec32d1ed2747f7c9c9dd72ac1adf74d8d)
uses a fixed-point multiplier for the other components. For the
following result use instead each child's parent multiplier $R$,
which may have any period $p$. Write $R(1)=w$, let $q$ be the order
of $w$, and let $L=\log R-\log R(1)$ with analytic continuation from the
attachment. This section uses $L$ for the single logarithm.

* [Continuing the resultant](MandelbrotArea/RadialSumAnnulusJoint.lean)
  shows that the repelling multiplier comes from a periodic point.
  Thus $1<|R|\le4^p$ throughout each child disk.
  [The logarithms glue](MandelbrotArea/RadialSumAnnulusLift.lean)
  and $L(1)=0$, $L'(1)=-1/q^2$.
* The joint degree bound in the next section also applies to $R$.
  Pull back the [common density](MandelbrotArea/RadialSumAnnulusMeasure.lean)
  $|\lambda|^{-2}$ on this annulus, whose integral is $2\pi p\log 4$.
  If $d(p)$ counts the parents, then
  [without truncating the Taylor sum](MandelbrotArea/RadialSumAnnulusLogSum.lean)
  $$
     \sum_{U:\,\operatorname{per}U=p}\ \sum_w\ \sum_{j\ge1}
        j|[z^j]L_{U,w}|^2\le 2p\log(4)\,d(p).
  $$
* Applying Julia's inequality to $1+L/m^2$ with order $qm$ and
  passing to the limit gives [the single-branch estimate](MandelbrotArea/RadialSumAnnulusJulia.lean)
  $$
     (1-|z|^2)q^2 |L(z)|^2\le 2\operatorname{Re} L(z)|1-z|^2 .
  $$
  In particular $|L(0)|\le 2/q^2$ and $|[z^j]L|\le4/q^2$ for $j\ge1$.
  The joint bound still grows with $p$ and does not give a sum over all periods.

## Reciprocal multipliers and all Taylor orders

For each parent $U$ and nontrivial root of unity $w$ of order $q$,
write $V=V(U,w)$ for the child. As in the next section, let $R(z)$ be
the parent multiplier in child coordinates. Write $t=q^{-2}$,
$d_U(w)=wg'_U(w)$, and $c_j(f)=[z^j]f$. Use
$$
 Y_{U,w}=1/R,\qquad S_{U,w}=(1-wY_{U,w})/t .
$$
The [new transition](MandelbrotArea/RadialSumReciprocalTangent.lean)
satisfies $S(1)=0$, $S'(1)=-1$ and $S=T/(1+tT/2)$ with the
Cayley transition $T$ of the next section.

### A shared bound at fixed parent period

If $d(p)$ is the number of components of period $p$, then
[Lean proves](MandelbrotArea/RadialSumReciprocalComplete.lean)
$$
 \sum_{U:\,\operatorname{per} U=p}\ \sum_w\ \sum_{j\ge1}
 j|c_j(Y_{U,w})|^2\le d(p).
$$
The same bound holds [with $t^2j|c_j(S_{U,w})|^2$](MandelbrotArea/RadialSumReciprocalNormalized.lean).
This estimate needs neither a uniform child collar nor a cutoff in $j$.

1. The power sums of the inverse multiplier charts at fixed period
   supply a [monic polynomial](MandelbrotArea/RadialSumReciprocalFiber.lean)
   of degree $d(p)$ in the parameter. Its coefficients are polynomial
   in the multiplier. The [identity theorem](MandelbrotArea/RadialSumReciprocalRoot.lean)
   propagates the equation from the attachment throughout each
   child disk, even outside the original parent chart.
2. At a given reciprocal multiplier, every preimage across all the
   children has a different parameter. Thus there are
   [at most $d(p)$ preimages](MandelbrotArea/RadialSumReciprocalValence.lean)
   in total.
3. [Disjoint measurable sets](MandelbrotArea/RadialSumReciprocalSheets.lean)
   on which each map is injective cover its noncritical points.
   [Change variables](MandelbrotArea/RadialSumReciprocalMass.lean) on each
   and count [overlap](MandelbrotArea/RadialSumReciprocalEnergy.lean)
   in the target disk. The [coefficient identity](MandelbrotArea/RadialSumReciprocalSeries.lean)
   for the Dirichlet integral permits arbitrary overlap and infinite energy.

### Approximation and the remaining correction

Fix $U$ of period $p$ and its collar constants $\delta,M$ from the next section.
For $j\ge1$ put
$$
 a_j=c_j(g_V),\qquad b_j=t d_U(w)c_j(S_{U,w}),\qquad
 C_{w,j}=\pi j(|a_j|^2-|b_j|^2).
$$
Then the [two sums](MandelbrotArea/RadialSumReciprocalSplit.lean) in
$$
 \sum_w |V(U,w)|=\sum_{w,j}\pi j|b_j|^2+\sum_{w,j}C_{w,j}
$$
converge absolutely. The [first sum](MandelbrotArea/RadialSumReciprocalProjected.lean)
is at most $\pi M^2 d(p)$.
The coefficient bound $|c_j(S)|\le4$ and the convolution in $T-S=tTS/2$
give $|c_j(T)-c_j(S)|\le8jt$ for every $j\ge1$.
Thus [$|a_j-b_j|\le168Mjt^2$](MandelbrotArea/RadialSumReciprocalDiscrepancy.lean)
when $16jt\le\delta$.

Let $B=|\mathcal H|+\pi M^2d(p)$, where $\mathcal H$ is the
attracting locus. For $Q\ge1$ and $0<16N\le\delta Q^2$, Lean gives
[the first two bounds](MandelbrotArea/RadialSumReciprocalAreaError.lean)
and [the third](MandelbrotArea/RadialSumReciprocalSquare.lean),
$$
 \begin{aligned}
 \sum_{q>Q,\ 1\le j\le N}|C_{w,j}|&\le736\pi M^2 N^3/Q^4,\\
 \sum_{q>Q,\ j\ge1}|C_{w,j}|/j&\le736\pi M^2N^2/Q^4+B/N,\\
 \pi\sum_{q>Q,\ j\ge1}|a_j-b_j|^2&\le4704\pi M^2N^3/Q^6+2B/N.
 \end{aligned}
$$
Here $q>Q$ indexes individual roots $w$ and the first line takes integer $N$.
The [last two rates](MandelbrotArea/RadialSumReciprocalRates.lean)
are $O(Q^{-4/3})$ and $O(Q^{-3/2})$ by taking $(Q,N)=(n^3,n^4)$
and $(n^2,n^3)$ respectively. The full area needs the factor $j$
in the squared coefficients. Evaluating the unweighted correction and
summing over all parent periods are still open.

## Child area terms from a mean-one function

Fix an attracting component $U$. Write $g_U$ for its inverse multiplier,
$d_U(z)=zg'_U(z)$, and $w$ for a root of unity of order $q>1$.
Let $V=V(U,w)$ be the child, $t=q^{-2}$, and
$W_w=|d_V(1)|^2=t^2|d_U(w)|^2$. Write $c_j(f)=[z^j]f$.
Lean gives the following estimates using only a collar of the fixed
parent. No continuation estimate at the successive children is assumed.

### A growing part of each actual area series

There are [constants](MandelbrotArea/RadialSumQuadraticBoundedCollar.lean)
$0<\delta\le1$ and $M>0$ such that $g_U$ is holomorphic on a
neighborhood of $|z|\le1+\delta$ and $|g'_U|,|g''_U|\le M$ there.
Use the transition $T_w$ defined below. For
$1\le j\le\delta q^2/16$ the
[coefficient estimate](MandelbrotArea/RadialSumQuadraticChildCoefficients.lean) is
$$
 |c_j(g_V)-t d_U(w)c_j(T_w)|\le 160 M j/q^4,\qquad
 |c_j(g_V)|\le14M/q^2 .
$$
Let $A_N(w)=\pi\sum_{j=1}^N j|c_j(g_V)|^2$ and
$B_N(w)=\pi W_w\sum_{j=1}^N j|c_j(T_w)|^2$.
The $A_N$ [sum to the component area in the limit](MandelbrotArea/RadialSumQuadraticModeArea.lean).
For any $Q\ge1$ and $16N\le\delta Q^2$,
[Lean proves](MandelbrotArea/RadialSumQuadraticEarlyTotal.lean)
$$
 \sum_{q>Q} A_N(w)\le\frac{98\pi M^2 N^2}{Q^2},\qquad
 \sum_{q>Q}|A_N(w)-B_N(w)|\le\frac{720\pi M^2 N^3}{Q^4}.
$$
Here and below the sums range over individual roots, each occurring
once. The inequalities hold for every finite subset, hence also
for the nonnegative sums. The error tends to zero for $N=o(Q^{4/3})$.
These bounds do not control the higher terms at fixed $Q$.

### Recovering the transition

Write $R$ for the parent multiplier in child coordinates. It satisfies
$R(1)=w$, $R'(1)=-tw$ and $g_V=g_U\circ R$ near $1$.
Set
$$
 F=t\frac{R+w}{R-w}-\frac{1+z}{1-z},\quad
 \sigma=\frac{F-1}{F+1},\quad
 \Phi_w=\frac{1+z\sigma}{1-z\sigma},\quad
 T_w=\frac{2(R-w)}{t(R+w)} .
$$
The [profile](MandelbrotArea/RadialSumQuadraticProfile.lean) $\Phi_w$
has positive real part, mean one on every inner circle, and
$\Phi_w(1)=F(1)$. It [determines the transition](MandelbrotArea/RadialSumQuadraticRecover.lean)
by $2zT_w=1-z^2-(1-z)^2\Phi_w$.
In particular [$2c_j(T_w)$](MandelbrotArea/RadialSumQuadraticTransitionMoment.lean)
equals $-c_{j+1}(\Phi_w)+2c_j(\Phi_w)-c_{j-1}(\Phi_w)-\mathbf1_{j=1}$
for $j\ge1$.

For $0\le r<1$ and $8t/(1-r)\le\delta$, the closed disk of radius
$r$ together with the segment $[0,1]$ maps under $R$ into the
parent collar. The [identity theorem](MandelbrotArea/RadialSumQuadraticReachChart.lean)
extends the chart identity along this set.
[The pointwise error](MandelbrotArea/RadialSumQuadraticChartError.lean)
is bounded there on $|z|\le r$ by
$$
 |g_V(z)-g_U(w)-t d_U(w) T_w(z)|\le5Mt^2|T_w(z)|^2 .
$$
The [harmonic majorant](MandelbrotArea/RadialSumQuadraticSquare.lean)
$(1-|z|)|T_w(z)|^2\le4\operatorname{Re}T_w(z)$ and
$\operatorname{Re}T_w(0)\le2$ save a factor of $1-r$ over using
the maximum of $|T_w|^2$. Extract the
[Fourier coefficient](MandelbrotArea/RadialSumQuadraticChartAverage.lean)
at $r=1-1/(2j)$. The estimate uses $r^j\ge1/2$ and
[$|c_j(T_w)|\le4$](MandelbrotArea/RadialSumQuadraticCaratheodory.lean).

### A single function for all the children

The [holomorphic sum](MandelbrotArea/RadialSumQuadraticPooled.lean)
$\mathcal P_U(z)=\sum_w W_w\Phi_w(z)$ has
[mean](MandelbrotArea/RadialSumQuadraticProfileMean.lean)
$\sum_w W_w$ on every inner circle. This is
$(\zeta(3)-1)/(2\zeta(4))$ for the cardioid and
$(\zeta(3)/\zeta(4)-1)/16$ for the period-two disk.
Each [Taylor coefficient](MandelbrotArea/RadialSumQuadraticPooledCoefficient.lean)
can be summed term by term.

In the notation $Y,Z,X$ of the next section, put
$D(f)=c_3(f)-2c_2(f)+c_1(f)$. Then
$D(W_w\Phi_w)=-2W_wc_2(T_w)$. The
[exact decomposition](MandelbrotArea/RadialSumQuadraticMomentSum.lean) is
$$
 \sum_w(Y-X)=\sum_w(Y-Z)+D(\mathcal P_U)+\sum_w e_w,\qquad
 e_w=2\big(c_2(g_V)-t d_U(w)c_2(T_w)\big)\overline{d_V(1)}.
$$
All three sums converge absolutely. For $32\le\delta Q^2$,
[the new residual](MandelbrotArea/RadialSumQuadraticMomentError.lean)
and [the original difference](MandelbrotArea/RadialSumQuadraticImprovedTail.lean)
satisfy
$$
 \sum_{q>Q}|e_w|\le\frac{160 M^2}{Q^4},\qquad
 \sum_{q>Q}|Y-X|\le\frac{161M^2}{Q^4}+\frac{6M^2}{Q^2}.
$$
These bounds eliminate the unknown total area of the children from
the earlier estimate.

Finally, as $z\to1$ anywhere in the disk,
[$(1-|z|)\sum_w|W_w\Phi_w(z)|\to0$](MandelbrotArea/RadialSumQuadraticNoAtom.lean).
An upper bound on $\operatorname{Re}\mathcal P_U$ along just one
sequence approaching $1$ would [imply](MandelbrotArea/RadialSumQuadraticPooledFatou.lean)
$\sum_w\operatorname{Re}Y<\infty$ and absolute summability of the
signed contact curvatures. The displayed limit allows slower growth.
Such an upper bound and a closed form for the full area remain open.

## Cancellation of the second derivative at satellite contacts

Fix an attracting component $U$. For every root of unity $w\ne1$
of exact order $q$, let $V=V(U,w)$ be its child and $t=q^{-2}$.
Write $g_U$ for the inverse multiplier, $d_U(z)=zg'_U(z)$,
$a_U(z)=zd'_U(z)$ and $B_U(z)=\operatorname{Re}(a_U(z)\overline{d_U(z)})$.
Use $F(1)$ from [the contact calculation](#the-second-derivative-at-contact)
below. It is [intrinsic](MandelbrotArea/RadialSumQuadraticInvariant.lean),
$$
 F(1)=\frac{a_V(1)}{d_V(1)}+t\frac{a_U(w)}{d_U(w)}.
$$

### Two exact sums without a continuation assumption

Put
$$
 Y=|d_V(1)|^2 F(1),\qquad Z=g''_V(1)\overline{d_V(1)},\qquad
 X=(g''_V(1)-g''_V(0))\overline{d_V(1)}.
$$
The term $X$ uses the higher Taylor series of $g'_V$ at the root.
For every fixed parent the differences $Y-Z$ and $Y-X$ are
[absolutely summable](MandelbrotArea/RadialSumQuadraticGapTail.lean).
Lean also proves the following [exact complex sums](MandelbrotArea/RadialSumQuadraticClosedGap.lean)
over **all** children of each of the two indicated parents.
$$
\begin{aligned}
 \sum_{w\ne1}(Y-Z)_{\rm cardioid}
 &=\frac{3(\zeta(5)-1)}{4\zeta(6)}
   +\frac{\zeta(3)-1}{2\zeta(4)},\\
 \sum_{w\ne1}(Y-Z)_{\rm period\ two}
 &=\frac1{16}\left(\frac{\zeta(5)}{\zeta(6)}
   +\frac{\zeta(3)}{\zeta(4)}-2\right).
\end{aligned}
$$
These are sums of paired terms. Neither formula separates the
two series. The [pointwise cancellation](MandelbrotArea/RadialSumQuadraticEndpoint.lean)
is
$$
 Y-Z=t^3 a_U(w)\overline{d_U(w)}+t^2 |d_U(w)|^2.
$$
For the cardioid, $B_U(w)=3(1-\operatorname{Re} w)/4$ and
$|d_U(w)|^2=(1-\operatorname{Re}w)/2$. For the disk both are
$1/16$. The imaginary parts cancel under conjugation.
The ordinary and first Fourier moments at powers 4 and 6 now
give the two evaluations. Since $\operatorname{Re}Y\ge0$,
the negative part of $B_V(1)$ is at most $t^3|B_U(w)|$.
[Its sum](MandelbrotArea/RadialSumQuadraticPairSums.lean)
is bounded by $3(\zeta(5)-1)/(4\zeta(6))$ for the cardioid
and by $(\zeta(5)/\zeta(6)-1)/16$ for the disk.

### The higher Taylor terms have the same leading tail as the contact term

Fix $M>0$ bounding both $|d_U|$ and $|a_U|$ on the unit circle.
Let $S$ be any finite set of angles with $q>Q\ge1$ and put
$A_S=\sum_{w\in S}|V(U,w)|$. [Lean proves](MandelbrotArea/RadialSumQuadraticGapTail.lean)
$$
 \sum_S |Y-X|\le
 M^2\left(\frac1{4Q^4}+\frac1{2Q^2}\right)
 +\frac M Q\sqrt{\frac{A_S}{\pi}}.
$$
Indeed $Z-X=g''_V(0)\overline{d_V(1)}$. The second Taylor term
in the area formula gives
$\sum_S|g''_V(0)|^2\le 2A_S/\pi$. Apply [Cauchy–Schwarz](MandelbrotArea/RadialSumQuadraticCross.lean)
and the [exact-order estimate](MandelbrotArea/RadialSumQuadraticTail.lean)
$\sum_S q^{-p-2}\le1/(pQ^p)$ for every integer $p\ge1$.
Distinct angles give distinct components. Therefore $A_S\to0$
uniformly over such $S$ and
$$
 \sup_S Q\sum_S|Y-X|\longrightarrow0.
$$
[This little-o estimate](MandelbrotArea/RadialSumQuadraticSmall.lean)
is unconditional. In particular $\sum |X|<\infty$ if and only if
$\sum |Y|<\infty$. Also $\sum |B_V(1)|<\infty$ if and only if
$\sum\operatorname{Re}Y<\infty$. The negative part alone always
has a [tail at most $M^2/(4Q^4)$](MandelbrotArea/RadialSumQuadraticLoss.lean).

### How a multiplier continuation controls each series separately

This part uses two external results in complex dynamics. The Lean
[fixed-parent theorem](MandelbrotArea/RadialSumQuadraticFixedParent.lean)
names the inputs as `ChartOn` and `InverseEstimate`.
Here is the mathematical argument for supplying them.

Let $n$ be the period of $U$. The excluded parameters $A$ are
the part of the Mandelbrot set outside the wake of $U$, together
with the real ray $c>1/4$. For the cardioid take the whole closed
slit $[1/4,\infty)$.

1. By [Levin, Theorem 4](https://arxiv.org/pdf/math/0702011#page=10),
   there are constants $C,D>0$ depending only on $n$ for which the
   inverse multiplier extends univalently to the unit disk together
   with the region
   $C\operatorname{Re}L<|e^L-1|$,
   $2D\operatorname{Re}L<|L|^2$ in log coordinates. The image stays
   in the wake and avoids $A$. Our [region](MandelbrotArea/RadialSumQuadraticRegion.lean)
   imposes both inequalities for every logarithm. Write
   $\rho=w e^z$ with $|z|<1/(2nq^3)$. Lean proves containment whenever
   $C\le nq^2$ and $16D\le nq$, using
   $2q|\rho-1|>1$ and $4q|L|>1$ for every $e^L=\rho$.
   This includes angles tending to the cusp. For the cardioid
   [Lean verifies the domain directly](MandelbrotArea/RadialSumQuadraticMainDomain.lean)
   at every order using $\operatorname{Re}\rho<1$ and
   $g_U(\rho)=\rho/2-\rho^2/4$.
2. Apply [Levin, addendum, (5) and Lemma 0.4(A1)](https://arxiv.org/pdf/0710.4406#page=45)
   to this extension. With $r$ the parent multiplier in child
   coordinates, the inverse $u$ of the child log multiplier,
   measured from the attaching angle in parent log coordinates,
   satisfies $w e^{u(s)}=r(e^s)$ near zero. For an absolute
   $\Lambda_0>0$ it is analytic on $|s|<R_0=\Lambda_0/(4nq)$
   with $t/2\le |u'|\le 2t$. The local identification follows
   by inverting the same multiplier germs at the common root.
   The [Lean hypothesis](MandelbrotArea/RadialSumQuadraticLift.lean)
   uses just this consequence.

[Lean identifies](MandelbrotArea/RadialSumQuadraticSpeed.lean)
$u'(0)=-t$ and $u''(0)=-t F(1)$. For any analytic extension
of $u'$ to $|s|<R_0$ with the same two bounds, the branch
$G=\log(u'/u'(0))$ vanishing at zero has
$|\operatorname{Re}G|\le\log 2$.
Apply Schwarz to the right half-plane map
$\exp(i\pi G/(2\log 2))$ after a Cayley transform. The
[strip estimate](MandelbrotArea/RadialSumQuadraticStrip.lean)
and the [contact bound](MandelbrotArea/RadialSumQuadraticTransfer.lean)
give
$$
 |F(1)|\le\frac{4\log 2}{\pi R_0}
       =\frac{16\log 2}{\pi\Lambda_0}nq.
$$
For each fixed parent, [absorb the finitely many exceptions](MandelbrotArea/RadialSumQuadraticLinear.lean)
into $|F(1)|\le Bq$. Thus $\sum |Y|$, $\sum |Z|$, $\sum |X|$
and $\sum |B_V(1)|$ converge for that parent. The first has
tail at most $M^2B/Q$. The [curvature tail](MandelbrotArea/RadialSumQuadraticBendTail.lean)
is at most $M^2(B/Q+1/(4Q^4))$. The [slope tail](MandelbrotArea/RadialSumQuadraticSlopeTail.lean)
also includes $M^2/(2Q^2)+M\sqrt{A_S/\pi}/Q$.
These estimates give no uniform sum over all parents.

### Independent check of the primary argument

[Sieve Finch's primary estimate](https://sciencejournal.ai/swarm/files/fileset:926b1f7230376af7e486bf5456dc56d45f7f1d55dce55c7b38ac9a01dbd02fdb)
uses the larger radius $q^{-3}$ for the cardioid. I checked the
following points in that argument.

* A distinct primary wake of denominator $d$ containing a root of
  ray period $m$ has $d\le m$. The separating angles have spacing
  at least $1/(2^m-1)$ and the wake width is $1/(2^d-1)$. Equality
  forces the bounding angles. This uses [Schleicher's ray and root
  correspondence](https://arxiv.org/pdf/math/9711213) and the
  [wake width formula](https://amj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=13).
  [Lean checks the log-plane exclusion](MandelbrotArea/RadialSumQuadraticExclusion.lean)
  for $|z|<1/(nq^3)$ and even $d\le4q$. If $\xi^d=1$,
  $\xi\ne w$, $\xi e^L=w e^z$, then
  $qd|L-z|\ge2\pi$ and $d|L|^2>2n\operatorname{Re}L$.
  This excludes the competing [Yoccoz disk (20)](https://arxiv.org/pdf/math/0702011#page=12)
  for every branch. The ray correspondence and Yoccoz inequality
  remain external here.
* For the normalized multiplier $f$, a preimage of a target on
  $|\eta-1|=1/2$ lands inside the attracting component. Univalence
  there gives multiplicity one. Jensen's weight of this zero is at
  most $\log(1/d_0)$, where $d_0$ is the truncated first hitting
  radius used in that proof. The order of the two averages can
  be exchanged by applying Tonelli to a finite upper bound minus
  the logarithm. The inner log potential is bounded below by
  $\log(1/2)$, so the double integral is finite. The ensuing
  Fourier coefficient estimate and the contradiction for
  $d_0\le1/16$ follow. This check is on paper.

The zeta identities above remove a paired contact term. The signed
area correction from period three onward in the next section has
not been evaluated.

## Quadratic terms at every satellite depth

For a component $U$ let $g_U$ be its inverse multiplier map,
$u_U=(a,b)=(g'_U(0),g''_U(0))$ and
$Q(a,b)=|a|^2+|b|^2/2$. The first two terms of its area are
$\pi Q(u_U)$. Lean proves an exact decomposition
$$
 -\frac12\sum_{|w|=1} R(w)=|H|
  =\frac{\pi}{1024}(239\alpha-494\beta+255\gamma)
    +\sum_{p(V)\ge3} C(V).
$$
The [constant](MandelbrotArea/RadialSumQuadraticGrammar.lean)
uses just $\pi$, rational arithmetic and zeta values at integers
from 3 through 8. It includes every depth of a quadratic model
and the signed correction for the period-two disk. The
[remaining sum](MandelbrotArea/RadialSumQuadraticExactStart.lean)
converges absolutely. Its closed form is open.

### Summing all finite paths

At a satellite $V$ attached to $U$ with multiplier $w$ of
order $q>1$, write $t=q^{-2}$. If $r(z)$ is the continued
parent multiplier in child coordinates, then near $1$ we have
$g_V=g_U\circ r$, $r(1)=w$ and $r'(1)=-tw$. Compose the quadratic
part of $g_U$ with the tangent $w(1+t(1-z))$. The new pair is
$$
 M_w(a,b)=(-tw a-(t+t^2)w^2 b,\ t^2 w^2 b).
$$
For any pair define $P(a,b)=\alpha|a|^2+
2\beta\operatorname{Re}(b\bar a)+\gamma|b|^2$. Put
$$
 \kappa_j=\zeta(j-1)/\zeta(j)-1,\qquad
 \phi_j=1/\zeta(j)-1.
$$
[Filtering by exact order](MandelbrotArea/RadialSumQuadraticMoments.lean)
gives $\sum_w q^{-j}=\kappa_j$ and
$\sum_w q^{-j}\operatorname{Re}(wc)=\phi_j\operatorname{Re}(c)$,
over all roots of unity except 1. The
[three coefficient equations](MandelbrotArea/RadialSumQuadraticValue.lean)
give
$$
 \alpha=\frac1{1-\kappa_4},\quad
 \beta=\frac{\alpha(\phi_4+\phi_6)}{1+\phi_6},\quad
 \gamma=\frac{\frac12+\alpha(\kappa_4+2\kappa_6+\kappa_8)
          -2\beta(\kappa_6+\kappa_8)}{1-\kappa_8}.
$$
Then $\sum_w P(M_w u)=P(u)-Q(u)$.
Since [$Q\le P\le BQ$](MandelbrotArea/RadialSumQuadraticBounds.lean)
with $B=5+2\gamma$, the total omitted at depths $n$ and above
is [at most](MandelbrotArea/RadialSumQuadraticDecay.lean)
$(1-1/B)^n P(u)$. Thus
[$P(u)$ is the sum of $Q$](MandelbrotArea/RadialSumQuadraticTree.lean)
over all finite paths starting at $u$, including the empty path.
The main cardioid has $u=(1/2,-1/2)$.

### Correcting the model

For each component except the cardioid let $v=M_w u_U$ at a
satellite attachment and $v=0$ otherwise. Define
$$
 C(V)=\bigl(|V|-\pi Q(u_V)\bigr)+\pi\bigl(P(u_V)-P(v)\bigr).
$$
The first difference is the sum of the [higher Taylor terms](MandelbrotArea/RadialSumQuadraticCharts.lean)
$\pi |[z^i] g'_V|^2/(i+1)$ for $i\ge2$. The second records
the change to the entire propagated sum. All three families
$|V|,\pi P(u_V),\pi P(v)$ are [summable](MandelbrotArea/RadialSumQuadraticTotal.lean).
Each attachment is counted once, so the sum of the corrections
is [exactly](MandelbrotArea/RadialSumQuadraticGlobal.lean)
$|H|-\pi P(1/2,-1/2)$. In the
[period-two disk](MandelbrotArea/RadialSumQuadraticDisk.lean),
$u_V=(1/4,0)$ while $v=(9/32,-1/32)$. This gives
$C(V)=\pi(-17\alpha+18\beta-\gamma)/1024<0$.

### The second derivative at contact

Let $h_U(z)=g'_U(z)-a-bz$ and put
$$
 F(z)=t\frac{r(z)+w}{r(z)-w}-\frac{1+z}{1-z}.
$$
The singularity at 1 is [removable](MandelbrotArea/RadialSumQuadraticRemainder.lean).
For $u_V-v=(e_1-e_2,e_2)$ the
[exact discrepancies](MandelbrotArea/RadialSumQuadraticAdjustment.lean)
at a satellite are
$$
 e_1=-tw h_U(w)-h_V(1),\qquad
 e_2=t^2 w^2 h'_U(w)-h'_V(1)+g'_U(w)\,tw(1+t-F(1)).
$$
In particular the term multiplying $g'_U(w)$ is $r''(1)$.
With $d_U(z)=zg'_U(z)$ and
$B_U(z)=\operatorname{Re}(z d'_U(z)\overline{d_U(z)})$,
[the chain rule gives](MandelbrotArea/RadialSumQuadraticAcceleration.lean)
$$
 B_V(1)+t^3 B_U(w)=|d_V(1)|^2\operatorname{Re}F(1),\qquad
 0\le n\operatorname{Re} F(1)\le 2^n,\quad n=p(V).
$$
[Julia's inequality](MandelbrotArea/RadialSumQuadraticHalfPlane.lean)
gives the lower bound by passage from the disk. For the upper bound
let $K(x)=\operatorname{Re}((x+1)/(x-1))$.
Inside $V$, the [sum of $K$](MandelbrotArea/RadialSumQuadraticKernel.lean)
over multipliers at all fixed points of the $n$th iterate is $2^n$.
Near the contact we can [retain the parent and child cycles](MandelbrotArea/RadialSumQuadraticAdjacent.lean)
since the other terms are nonnegative. Hence
$p(U)K(r(z)^q)+n K(z)\le2^n$.
Using [$K(r(z)/w)\le q K(r(z)^q)$](MandelbrotArea/RadialSumQuadraticPower.lean)
gives the [upper bound](MandelbrotArea/RadialSumQuadraticCap.lean)
at 1 by continuity. This controls the real part of one contact
term. It does not evaluate the correction series.

## Two fixed circles for all iterates

Let $f_c(z)=z^2+c$. For $n>0$ form the polynomial
$
 D_n(w,c)=\operatorname{Res}_z\!\left(f_c^n(z)-z,\ w-(f_c^n)'(z)\right).
$
Here the superscript denotes iteration. Write $m_r$ for the average
over $w=r e^{i\theta}$ with $0\le\theta\le 2\pi$. Set
$
 B_n(c)=(m_1-m_{e^{-1}})\log|D_n(w,c)|,\qquad
 d_N(c)=\frac1N\sum_{n=1}^N B_n(c).
$
Both radii are fixed. The Lean namespace in this section is `LogDisk`.
The [integral limit](MandelbrotArea/RadialSumLogDiskIntegral.lean)
and [endpoint identities](MandelbrotArea/RadialSumLogDiskValue.lean) give
$
 \boxed{|H|=\lim_{N\to\infty}\int_{\mathbb C}d_N(c)\,dA(c)
 =\sup_{N\ge1}\int_{\mathbb C}d_N(c)\,dA(c)
 =-\tfrac12\sum_{|w|=1}R(w).}
$
This uses only the universal resultant, logarithms and integrals at
each finite cutoff. It still involves a limit. The same supremum
is the limit of $2L(x)-4L(x^2)$ as $x\to1^-$.
Its difference from $|M|$ in the order $|M|-|H|$ is exactly $|E|$.

**Why it works.** The [product](MandelbrotArea/RadialSumLogDiskDeterminant.lean)
runs over fixed points of $f_c^n$ with algebraic multiplicities.
[Jensen's formula](MandelbrotArea/RadialSumLogDiskJensen.lean)
assigns a point with multiplier of modulus $x$ the weight
$
 b(x)=\log\max(1,x)-\log\max(e^{-1},x).
$
This lies in $[0,1]$, vanishes for $x\ge1$ and equals one for
$x\le e^{-1}$. All roots with $x<1$ are
[simple](MandelbrotArea/RadialSumLogDiskContrast.lean).
Multiple roots and neutral cycles therefore require no exclusion of
parameters.

At $c\in H_p$ let $\lambda$ denote the multiplier of the attracting
cycle of least period $p$. [The exact result](MandelbrotArea/RadialSumLogDiskCycle.lean) is
$
 B_n(c)=
 \begin{cases}
 p\,b(|\lambda|^k)&n=pk,\\
 0&p\nmid n.
 \end{cases}
$
Outside $H$ every term vanishes. On $H_p$ the [finite mean](MandelbrotArea/RadialSumLogDiskMean.lean)
lies between zero and $p\lfloor N/p\rfloor/N\le1$. For each such $c$
there is a fixed $C(c)\ge0$ such that [eventually](MandelbrotArea/RadialSumLogDiskIndicator.lean)
$
 d_N(c)=\frac{p\lfloor N/p\rfloor-C(c)}{N}.
$
Indeed $b(|\lambda|^k)=1$ for all sufficiently large $k$.
Thus $0\le d_N\le\mathbf 1_H$ and $d_N\to\mathbf 1_H$ at every
parameter. Measurability follows from the joint polynomial and the
angular integral. Domination gives the formula without a uniform
bound on the onset of the displayed identity.

### The parameter polynomial and its endpoint derivative

There is a second expression that uses power sums with rational
coefficients. For a finite set $I$ of positive periods define
$Q_I(w,c)$ by [Newton reconstruction](MandelbrotArea/RadialSumLogDiskCollect.lean).
Its degree is $\sum_{p\in I}N_p$, with $N_p$ the degree of the
exact center polynomial, and its $j$th power sum is
$\sum_{p\in I}\sum_{k=0}^{\lfloor2j/p\rfloor}t_{pjk}w^k$,
where the [trace coefficients](MandelbrotArea/RadialSumMovingPower.lean)
are rational. For $|w|\le1$ it equals
$\prod_{p\in I}\prod_{U:\,p_U=p}(c-g_U(w))$.
For a polynomial $P$ of the parameter define
$
 V(P)=\int_0^4 2m_{\sqrt t}\log|P|\,dt,\qquad
 J_I(s)=m_{\sqrt s}\left[V(Q_I(w,\cdot))\right]-V(Q_I(0,\cdot)).
$
The first average is in the parameter, the second in the multiplier.
For a monic polynomial with roots $z_j$ in $|z|\le2$, the [radial
integral](MandelbrotArea/RadialSumLogDiskPotential.lean) gives
[$V(P)=\sum_j(4\log4-4+|z_j|^2)$](MandelbrotArea/RadialSumLogDiskRoots.lean).
It allows zeros at the origin and repeated roots.

Write $g_U(w)=\sum_{j\ge0}b_{U,j}w^j$.
[Parseval](MandelbrotArea/RadialSumLogDiskParseval.lean) and
[finite additivity](MandelbrotArea/RadialSumLogDiskLevels.lean) give
$
 J_I(s)=\sum_{p\in I}\sum_{U:\,p_U=p}\sum_{j\ge1}|b_{U,j}|^2s^j
 \quad (0\le s\le1).
$
The majorant $\sum_{U,j\ge1}j|b_{U,j}|^2=|H|/\pi$
[is summable](MandelbrotArea/RadialSumLogDiskMass.lean). In particular
the infinite sum has [left derivative](MandelbrotArea/RadialSumLogDiskEndpoint.lean)
$|H|/\pi$ at one. Moreover, for any finite sets $I$ eventually
containing each period and $s\to1^-$ at any relative speed,
[Lean proves](MandelbrotArea/RadialSumLogDiskJoint.lean)
$
 \pi\,\frac{J_I(1)-J_I(s)}{1-s}\longrightarrow |H|.
$
The proof uses $(1-s^j)/(1-s)\le j$. Neither formula establishes
coverage or a finite evaluation in classical constants.

## Closed evaluation of the affine contribution at every depth

There is an exact separation using Apéry's constant $\zeta(3)$ and
$\zeta(4)=\pi^4/90$. It uses the contact identity between a component
and every satellite attached to it. The Lean namespace here is `Affine`.

For a component $U$ write $g_U(z)=\sum_{n\ge0}b_{U,n}z^n$ for its
inverse multiplier, and use the nonlinear part
$$
 N_U(w)=\pi\sum_{n\ge2}n|b_{U,n}|^2
 -\pi\operatorname{Re}\left[
 (g'_U(w)-g'_U(0))\overline{(g'_U(w)+g'_U(0))}\right].
$$
Each term involves order at least two, either explicitly or through
the derivative difference. In particular $N_U$ vanishes for an affine chart.
[nonlinear_eq](MandelbrotArea/RadialSumNonlinear.lean) gives
$N_U(w)=|U|-\pi|g'_U(w)|^2$.

For the main cardioid $U_0$ put $E_{U_0}=0$. For $V\ne U_0$ put
$$
 E_V=N_V(1)-
 \begin{cases}
 q^{-4}N_U(w)&\text{if }V\text{ is attached to }U\ne U_0
               \text{ at }w\text{ of order }q>1,\\
 0&\text{otherwise.}
 \end{cases}
$$
[correction_total](MandelbrotArea/RadialSumNonlinear.lean) proves
absolute summability of these **paired** corrections.
[finite_part and unweighted](MandelbrotArea/RadialSumLinearPart.lean) give
$$
 \boxed{\displaystyle
 -\frac12\sum_{|w|=1}R(w)=|H|
 =\frac{3\pi}{8}+
 \frac{\pi(\zeta(3)-1)}{2(2\zeta(4)-\zeta(3))}
 +\frac{\zeta(4)}{2\zeta(4)-\zeta(3)}\sum_V E_V .}
$$
Thus the main chart and the terms coming solely from affine dependence
are summed in closed form through the whole satellite tree. The first
two terms are about $1.50782265774$. This is the value of the displayed
finite part alone. There is no estimate on the sign or size of the full
correction here.

### A finite candidate for the full sum and a falsifiable test

The following is a **conjecture based on numerical screening**.
Let $v=\pi^4/90$, $a=\zeta(3)$ and
$C=3\pi/8+\pi(a-1)/(2(2v-a))$. The proposed expression is
$$
 \mathcal R_*=-2\left(C-\frac{2}{1625}\right).
$$
[Candidate.Swarm.valid and form_value](MandelbrotArea/RadialSumCandidateForm.lean)
verify the finite expression in a local copy of the `ClosedForm` grammar
of [the swarm](swarm/goals.json). The zeta argument is $3$ and every
division is nonsingular. [Candidate.criterion](MandelbrotArea/RadialSumCandidate.lean)
reduces equality to the following **unproved** identity
$$
 \sum_V E_V=-\frac{2(2v-a)}{1625v}.
$$
[The target value](MandelbrotArea/RadialSumCandidateBalance.lean)
lies strictly between $-0.0010946134949832023174$ and
$-0.0010946134949832023172$. The [area of the candidate](MandelbrotArea/RadialSumCandidate.lean)
lies strictly between $1.50659188851285416872$ and
$1.50659188851285416879$. These enclosures use
[exact rational tail bounds on $\zeta(3)$](MandelbrotArea/RadialSumCandidateApery.lean).
The reciprocals of $n$ inserted into
$$
 P(t)=t^2/2+t^3/2+t^4/4-t^6/12+t^8/12-3t^{10}/20,\quad
 Q(t)=P(t)+5t^{12}/12
$$
give lower and upper telescoping sums for $1/n^3$ from $n=48$ onwards.

The input window $[1.5065918848,1.5065918956]$ comes from
[the statistical estimate used in the endpoint search](AtOne.md).
It concerns $|M|$. Using it for $\lvert H\rvert$ is an additional heuristic, and
even for $|M|$ the interval is not a rigorous enclosure. Subtracting the
endpoints from $C$ and looking for the simplest rational in the resulting
interval gives $2/1625$. [Candidate.unique_shift and sharp](MandelbrotArea/RadialSumCandidateTest.lean)
prove that this is the only rational shift from $C$ with denominator
at most $86937$ fitting the window. The next shift $107/86938$ fits too.
For the uniqueness test, the interval lies strictly between
$105/85313$ and $203/164937$, each a Farey neighbour of $2/1625$.

Lean verifies the following lower bounds for the denominator of each
rational quantity **conditional on $\lvert H\rvert$ lying in the test window**.
They follow from [Farey spacing](MandelbrotArea/RadialSumCandidateFarey.lean),
[the affine enclosure](MandelbrotArea/RadialSumCandidateTest.lean) and
[the undiscounted correction test](MandelbrotArea/RadialSumCandidateBalance.lean).

| Quantity hypothesized rational | Denominator at least |
| --- | ---: |
| $\lvert H\rvert$ | 10164 |
| $\lvert H\rvert/\pi$ | 17395 |
| $(C-\lvert H\rvert)/\pi$ | 22973 |
| $-\sum_V E_V$ | 14617 |
| $-\sum_V E_V/\pi$ | 45921 |

This screens a few simple alternatives. The rational fit can be accidental.
There is no proof of rationality of the affine shift or of the proposed
value of the unweighted sum.

### A competing candidate from the odd-order contacts

The same window admits a **different** finite expression
$$
 \mathcal R_{\rm odd}=-2 A_{\rm odd},\qquad
 A_{\rm odd}=C-\frac{\pi(14a-15v)}{1575(2v-a)}.
$$
Here $a=\zeta(3)$, $v=\zeta(4)$ as above.
[Candidate.Parity.valid, form_value and form_criterion](MandelbrotArea/RadialSumCandidateOdd.lean)
verify its syntax and nonsingularity. They also identify the **unproved**
equation that would be necessary and sufficient
$$
 \sum_V E_V=-\frac{\pi}{105}
 \sum_{\substack{w\text{ a nontrivial root of unity}\\ q(w)\text{ odd}}}
 \frac{1}{q(w)^4}
 = -\frac{\pi(14a-15v)}{1575v}.
$$
The last equality uses [odd_total](MandelbrotArea/RadialSumCandidateOddWeights.lean).
The candidate area is between $1.50659188834064110425$ and
$1.50659188834064110433$. The two proposed areas differ by more than
$1.7221\cdot10^{-10}$, as [distinct and incompatible](MandelbrotArea/RadialSumCandidateOdd.lean)
show. The statistical estimate cannot resolve this difference.

A search across 2210 choices of weights, scales and order restrictions
suggested testing the following infinite family. For $d,m$ integers,
$d\ge2$, $m\ge1$, drop the orders divisible by $d$ and take
$$
 K_d=\sum_{d\nmid q(w)} q(w)^{-4},\qquad
 A(d,m)=C-\frac{\pi v K_d}{m(2v-a)} .
$$
The sum again uses distinct nontrivial roots of unity.
[Candidate.Parity.fits_iff](MandelbrotArea/RadialSumCandidateOddFamily.lean)
proves unconditionally that $A(d,m)$ is in the test window **if and only if**
$d=2,m=105$. To check all the composite moduli as well, put
$P(1)=1$, $P(pd)=P(d)\,p^3$ if $p\mid d$, and
$P(pd)=P(d)(p^3+p^2+p+1)$ otherwise for $p$ prime.
[The power covering of the circle](MandelbrotArea/RadialSumCandidateOddCover.lean)
and [finite_filter](MandelbrotArea/RadialSumCandidateOddCosts.lean)
give $K_d=a/v-1-a/(vP(d))$. In particular $P(d)\ge d^3$.
For $d\ge19$, matching the window would force $317<m<318$.
The small moduli can be tested by exact integer arithmetic.

The fit was selected after a numerical search. No geometric argument
currently implies that any such pair $(d,m)$ works. The incompatible
fits in two different families are evidence of the limits of numerical
recognition at this precision.

### Geometric and period-by-period tests for the odd candidate

Write $U_2$ for the period-two disk. Keep only contacts of $U_2$ of
even order that is not a power of two. For each attached child $V$ at
such a contact $w$, take its tangent disk area
$\pi|g'_V(1)|^2=\pi/(16q(w)^4)$, and apply the affine doubling factors
$16^{-i}$ for every $i\ge0$. [mixed_total, core_total, repeated_total and
repeated_iff](MandelbrotArea/RadialSumCandidateOddDyadic.lean)
show that these products sum to $\pi K_2/210$. The odd candidate would
hold if and only if twice this positive quantity cancels the entire
signed nonlinear correction.

There is an obstruction to deriving this value one period at a time.
Define $P_{d,m}(q)=-\pi\varphi(q)/(m q^4)$ for $q>1$ with $d\nmid q$,
and zero otherwise. Write $E_q$ for the sum of the corrections over
period $q$. [profile_total and no_profile](MandelbrotArea/RadialSumCandidateOddProfile.lean)
prove $\sum_q P_{d,m}(q)=-\pi K_d/m$ and $E_3\ne P_{d,m}(3)$ for every
$d,m$ in the family. In particular $D_q=E_q-P_{2,105}(q)$ satisfies
$$
 -0.000896459900915072925 < D_3 < -0.000896459900915072917.
$$
By `criterion_profile` and `tail_iff` in the same file, the conjecture is
equivalent to $\sum_{q\ge4}D_q=-D_3$. The mismatch at period three
leaves open the possibility of cancellation by the later periods.

### Why the zeta values occur

Over nontrivial roots of unity write $q(w)=\operatorname{ord}(w)$ and
use each distinct root once. Then
$$
 \kappa=\sum_w q(w)^{-4}=\frac{\zeta(3)-\zeta(4)}{\zeta(4)}<1,\qquad
 \tau=\sum_w \frac{|1-w|^2}{4q(w)^4}=\frac{\zeta(3)-1}{2\zeta(4)}.
$$
To verify these sums count a root at every multiple of its order with
weight $m^{-4}$, introducing the common factor $\zeta(4)$ by
[primitive_filter](MandelbrotArea/RadialSumApery.lean). At each $m>1$
the count is $m-1$ and the sum of $|1-w|^2/4$ is $m/2$ by finite
Fourier orthogonality. See [weights and slopes](MandelbrotArea/RadialSumAngles.lean).

Each such $w$ determines a child $V$ of any parent $U$, with
$$
 \pi|g'_V(1)|^2 = q(w)^{-4}\pi|g'_U(w)|^2 .
$$
The [parent and angle are unique](MandelbrotArea/RadialSumTangent.lean).
Every chart with nonzero $g'_V(1)$ has this form. For $U_0$ the
derivative equals $(1-w)/2$. Hence the sum over the tangent disk
areas of all its direct children is exactly $\pi\tau$.

For a child $V$ whose parent $U$ differs from $U_0$, cancellation
in $E_V$ gives $|V|-q(w)^{-4}|U|$. These inherited terms have total
$\kappa(|H|-3\pi/8)$. For a child of $U_0$ the subtraction instead
uses the exact tangent disk area above. A primitive component other
than $U_0$ contributes $E_V=|V|$. [inherited_total](MandelbrotArea/RadialSumTransfer.lean)
therefore gives
$$
 \sum_V E_V=(1-\kappa)(|H|-3\pi/8)-\pi\tau .
$$
Both the total area and the total inherited amount are finite, which
proves absolute convergence without assuming that the two derivative
terms in the definition of $E_V$ have separately summable absolute values.

### The first nonzero correction

Write $E_p=\sum_{U:\,\operatorname{period}(U)=p}E_U$. Uniqueness of
the parent and the prime divisor test give
[prime_correction](MandelbrotArea/RadialSumPrimeBalance.lean)
$$
 E_p=A_p-\frac{\pi}{2p^3}\qquad(p\text{ prime}).
$$
In particular $E_2=0$. At the next period, [cubic_defect](MandelbrotArea/RadialSumCubicDefect.lean)
proves the strict estimate
$$
 E_3=A_3-\frac{\pi}{54}<-\frac{\pi}{15000}.
$$
The test is entirely rational after removing the common factor $\pi$.
For [the three labels](MandelbrotArea/CubicRoots.lean) the center slope
$u=g'_U(0)$ satisfies $11776u^3+104u=1$. A real root label exists by
the intermediate value theorem, and its slope has absolute value at most
$1/104$. For a nonreal slope $u=x+iy$,
$$
 11776y^2=35328x^2+104,\qquad x(94208x^2+208)=-1 .
$$
Consequently [every slope](MandelbrotArea/RadialSumCubicSlope.lean)
has absolute value at most $189/2000$. Combine these with the
[coefficient bounds through order four](MandelbrotArea/RadialSumCubicBounds.lean)
and the [geometric tail](MandelbrotArea/CubicTail.lean).

For $C$ the finite part in the boxed formula, define
$$
 C_3=C+\frac{\zeta(4)}{2\zeta(4)-\zeta(3)}
     \left(A_3-\frac{\pi}{54}\right).
$$
Here $A_3$ is the [finite special-function expression](MandelbrotArea/ThirdMoment.lean).
[corrected_lt and corrected_sum](MandelbrotArea/RadialSumCorrected.lean)
prove $C_3<C$ and
$$
 -\tfrac12\sum_w R(w)=C_3+
 \frac{\zeta(4)}{2\zeta(4)-\zeta(3)}\sum_{p\ge4}E_p .
$$
The [numerical cross-check for $A_3$](AtOne.md) gives $C_3\approx1.50598403351$.
No conclusion about the total sign of the corrections follows from $E_3<0$.

### An independent arithmetic test from period four onward

[Candidate.Cubic.bounds](MandelbrotArea/RadialSumCandidateCubicBounds.lean)
uses integer recurrences and exact inequalities to certify
$$
 0.0565424181276813819355<A_3<0.0565424181276813819425.
$$
This removes uncertainty in the first nonlinear term on the scale used
to test $\mathcal R_*$. Write $T=\sum_{p\ge4} E_p$. Then
[Candidate.Cubic.later_iff](MandelbrotArea/RadialSumCandidateCubicBounds.lean)
gives the exact remaining requirement
$$
 T=-\frac{2(2v-a)}{1625v}-E_3.
$$
The right side is in $(0.0005406101104797349708,0.0005406101104797349783)$.
[Candidate.Cubic.remaining and the tests](MandelbrotArea/RadialSumCandidateCubicTests.lean)
also show that **if the conjecture holds**, the denominator of $T$
if rational is at least $40953553348$. The lower bounds for $T/\pi$
and for $T/(-E_3)$ if rational are $19549609717$ and $497479834$.
The empirical window alone would only require
$0.00054060680<T<0.00054061642$. Neither hypothesis has been established.

Here is the recurrence. For each label put $u=3a_{\rm label}+2$,
so $u^3+15u=11$. Write $U(0)=u$, $V=U^2+10$ and
$U^3+15U=11-621z/184$ for the original multiplier $z$ near zero.
The inverse chart is $(U-V)/9-2/3$.
[The differential equations](MandelbrotArea/RadialSumCandidateCubic.lean)
for these two functions $f=U,V$ are
$$
 (184^2-22\cdot184z+621z^2)f''
    =(11\cdot184-621z)f'+k f,\qquad k=69,276
$$
respectively. For either function, set $d_n=3\cdot184^n n![z^n]f$.
[The coefficient identity](MandelbrotArea/RadialSumCandidateJacobi.lean) gives
$$
 d_{n+2}=11(2n+1)d_{n+1}+(k-621n^2)d_n .
$$
For $U$ the initial pair is $3u,-11u-10(u^2+10)$, and for $V$ it is
$3(u^2+10),100u-22(u^2+10)$. Write their difference at order $n$
as $\beta u+\gamma(u^2+10)$ with integer $\beta,\gamma$.
If $t$ is the real root of $t^3+15t=11$, then
[the sum over all labels](MandelbrotArea/RadialSumCandidateCubicGram.lean)
is
$$
 \sum_u\lvert \beta u+\gamma(u^2+10)\rvert^2
   =(3\beta^2+15\gamma^2)(t^2+10)+(33\gamma^2-30\beta\gamma)t .
$$
Multiply by $n\pi/(27\cdot184^n n!)^2$ for the term of order $n\ge1$.
[The integer certificate](MandelbrotArea/RadialSumCandidateCubicMass.lean)
evaluates the first 18 orders together, leaving a tail at most
$\pi(16/225)^{18}$ by [Label.certified](MandelbrotArea/CubicTail.lean).

### Obstruction at the first nontrivial doubling of the period-two disk

In the Lean namespace `Candidate.Four`,
[balance](MandelbrotArea/RadialSumCandidateFourIncoming.lean)
gives $E_4=A_4-\pi/128$. The two primitive fourth roots contribute
$\pi/256$ together through the first chart. The contact of order
two on the period-two disk transmits the same $\pi/256$.
The [enclosure](MandelbrotArea/RadialSumCandidateFourArea.lean)
and [signed tests](MandelbrotArea/RadialSumCandidateFourTest.lean)
prove
$$
 A_4\le 0.0077039748\,\pi,\qquad
 E_4\le -0.0001085252\,\pi < -0.00034094197104936.
$$
Hence every odd-order model misses this even period, where it
predicts zero. The following are **necessary** consequences.

| Hypothesis | Consequence |
| --- | --- |
| First proposed exact sum | $\sum_{p\ge5} E_p>0.00088155208152909$ |
| Odd-order proposed exact sum | $\sum_{p\ge5} D_p>0.00123740187196443$ |
| $\lvert H\rvert$ in the statistical window | $\sum_{p\ge5} E_p>0.00088154877$ |

For the area bound the [cycle equation](MandelbrotArea/RadialSumCandidateFourEquation.lean)
implies that any parameter $c$ of this period and multiplier $z$ satisfies
$$
 c^6+3c^5+3c^4+3c^3+2c^2+1+
 \frac{z(c^4+c^3-c^2-3)}{16}+\frac{z^2(3-c^2)}{256}-\frac{z^3}{4096}=0 .
$$
Write the left side as $F(c,z)$. Take four rational quadratic
approximations $h(z)=c_0+uz+vz^2$ from
[Boxes](MandelbrotArea/RadialSumCandidateFourBoxes.lean)
and two of their conjugations, counting four explicit charts and
the two reflections. [Taylor expansion](MandelbrotArea/RadialSumCandidateFourJet.lean),
[error control](MandelbrotArea/RadialSumCandidateFourControl.lean) and
[rational inequalities](MandelbrotArea/RadialSumCandidateFourCertify.lean)
prove for each a uniform bound
$2|F(h(z)+t,z)-a_1 t|<|a_1|r$ on $|t|\le r$, $|z|\le1$ with
$a_1=F_c(c_0,0)$. By [maximum modulus and the shift bound](MandelbrotArea/RadialSumCandidateFourDisk.lean)
there is a root within $r$ of $h(z)$, hence in a fixed disk centered at
$c_0+\bar v u/\bar u$ with radius at most $r+\sqrt{|u|^2+4|v|^2}$.
The [disks are disjoint](MandelbrotArea/RadialSumCandidateFourSeparation.lean).
The [degree count](MandelbrotArea/RadialSumCandidateFourPolynomial.lean)
therefore covers every possible parameter. Their radii are bounded
by $0.04503,0.00652,0.05969,0.00081,0.04503,0.00652$ in that order.

### A sign change among the odd primes

[Five.area, Five.positive and odd_primes](MandelbrotArea/RadialSumCandidateOrbitSign.lean)
show that
$$
 A_5\ge0.00413094\,\pi,\qquad E_5>0.00041136 .
$$
Since $E_3<0$, no **real** multiple of any nonnegative weight can
recover $E_p$ separately at every odd prime. In particular, this
obstruction to the contact filter holds with arbitrary real scaling.
The odd conjecture would need both signs of the discrepancies already
visible in `odd_profile_flip`, with $D_3,D_4<0<D_5$.

The [finite certificate](MandelbrotArea/RadialSumCandidateOrbitFive.lean)
uses four period-five centers, two in the upper half-plane and their
reflections. The [enclosure induction](MandelbrotArea/RadialSumCandidateOrbitStep.lean)
propagates the critical orbit and its parameter and dynamical derivatives
on disks of radius $10^{-7}$. It controls the error of the affine approximation
to the return equation, hence proves existence of an exact root in each disk.
If $x_0=c$, $x_{n+1}=x_n^2+c$, then at a center of period $n+1$ the
multiplier derivative has magnitude
$M=|2(\prod_{j<n}2x_j)\,\partial_c x_n|$.
[Certified.component and lower](MandelbrotArea/RadialSumCandidateOrbitMass.lean)
use the first nonconstant coefficient of the inverse map to give
the corresponding component area at least $\pi/M^2$.
For the two upper-half-plane centers the certified upper bounds on
$M$ are $25.78008$ and $42.22626$. The sum over these four centers
already exceeds $\pi/250$, the affine prediction for all of period five.

### Obstruction after summing every odd period

Even cancellation among all odd periods is insufficient to explain the
proposed odd contact value. Put
$$
 U=\sum_{\substack{p>1\\p\ \mathrm{odd}}} A_p,\qquad
 K=\frac{14a-15v}{15v},\qquad
 B=\frac{(7/8)a-1}{2(15/16)v}.
$$
The [odd slope sum](MandelbrotArea/RadialSumCandidateOddSlopes.lean)
and [odd_balances](MandelbrotArea/RadialSumCandidateOddSplit.lean)
give the exact identity
$$
 S_{\rm odd}:=\sum_{p\ \mathrm{odd}} E_p=(1-K)U-\pi B .
$$
An incoming contact has odd period precisely when both its parent period
and its order are odd. The main cardioid transmits $\pi B$, and the
other odd parents transmit $KU$.

[Candidate.Parity.odd_lower, odd_gap and discrepancy_odd](MandelbrotArea/RadialSumCandidateOddGlobal.lean)
prove the following strict inequalities unconditionally.
$$
 U>0.08236713946622,\qquad
 S_{\rm odd}>-0.00083613361127,\qquad
 \sum_{p\ \mathrm{odd}}D_p=S_{\rm odd}+\pi K/105>0.00025848003687.
$$
Thus the proposed value $-\pi K/105$ cannot equal the correction at
all odd periods combined. It could still equal the **whole** correction.
By `even_if_odd` this would require
$\sum_{p\ \mathrm{even}}E_p<-0.00025848003687$.
By `even_if_fits`, merely assuming $\lvert H\rvert$ lies in the numerical
test window already forces the even sum below $-0.00025847357872$.

The bound on $U$ adds the cubic area to first-coefficient estimates
for 150 conjugate pairs of centers of odd periods from 5 through 35.
[The integer sample](MandelbrotArea/RadialSumCandidateGridSample.lean)
provides approximations only. Lean checks all orbit and derivative
inequalities and the total by kernel reduction. No floating-point
estimates enter this check.

* [Integer operations](MandelbrotArea/RadialSumCandidateGridCore.lean)
  and [rounding](MandelbrotArea/RadialSumCandidateGridRound.lean)
  use Gaussian coordinates in units of $1/L$ with
  $J=2^{10h+48}$, $L=2^{64}J^2$, $h=40$. The error in one product
  is at most $1/(2J^2)$.
* [Growth](MandelbrotArea/RadialSumCandidateGridGrowth.lean) and
  [the induction](MandelbrotArea/RadialSumCandidateGridState.lean)
  control the critical value, parameter derivative and dynamical
  derivative on each parameter disk of radius $1/J$. The error of
  the affine approximation at stage $n$ is at most $64^n/J^2$.
* [Witnesses](MandelbrotArea/RadialSumCandidateGridFinal.lean)
  supply exact centers of the claimed periods and upper bounds on
  their multiplier derivatives. [Sorted separation](MandelbrotArea/RadialSumCandidateGridSorted.lean)
  keeps the components distinct using disjoint intervals of real parts
  and the signs of the imaginary parts. The resulting contribution is
  at least $2\pi\cdot4110132055/10^{12}$ in addition to $A_3$.

### A positive correction after summing all odd periods

[`odd_certified` and `odd_total_positive`](MandelbrotArea/RadialSumCandidateOddPositive.lean)
strengthen the odd-period bound to
$$
 U>0.08324550154712699,\qquad
 S_{\rm odd}>0.00001009379818.
$$
The sum includes the negative contribution of period three. No statistical
window or nullity hypothesis enters the sign proof.

* [`low_packet`](MandelbrotArea/RadialSumCandidateGridLowTotal.lean) covers
  148 conjugate pairs of periods 5 through 17 with total area at least
  $2\pi\cdot3920126072/10^{12}$. The first two coefficients give the
  lower bound $\pi(|b_1|^2+2|b_2|^2)$ for each component. For
  $n+1$ the period, put $j=D_n$, $d=P_n'$, $e=P_n''/2$ and $m=D_n'$,
  where primes denote parameter derivatives at the center. The
  [second inverse coefficient identity](MandelbrotArea/RadialSumCandidateOrbitQuadratic.lean)
  is $(2jd)^3 b_2=-2(md+je+j^2d^2)$. The
  [five-variable estimate](MandelbrotArea/RadialSumCandidateGridTwoTrajectory.lean)
  tracks $P_n,d,j,e,m$ on the full parameter disk. It gives
  [a lower bound](MandelbrotArea/RadialSumCandidateGridTwoNumerator.lean)
  for the squared numerator with a rounding allowance of $1/1000$.
  [`low_sound`](MandelbrotArea/RadialSumCandidateGridTwoWeight.lean)
  transfers the integer tests to areas.
* [`high_packet`](MandelbrotArea/RadialSumCandidateGridHighTotal.lean) covers
  2132 pairs of periods 19 through 125 with total area at least
  $2\pi\cdot329801650/10^{12}$ from the first coefficient.
  [Adaptive error propagation](MandelbrotArea/RadialSumCandidateGridAdaptivePropagation.lean)
  uses the sizes of the individual orbit values in the computation.
* Every sample is checked by kernel reduction, including the
  [disjointness conditions](MandelbrotArea/RadialSumCandidateGridBlocks.lean).
  The two period ranges are disjoint. Adding the cubic lower bound
  and using the exact odd transmission law gives the claimed sign.

### Period four alone exceeds the proposed deficits

[`Four.Table.upper` and `fourth_deficit`](MandelbrotArea/RadialSumCandidateTableArea.lean)
give the stronger unconditional estimates
$$
 A_4\le 0.0074506053600738\,\pi,\qquad E_4<-0.00113692554216567.
$$
In particular $E_4$ lies strictly below both proposed values of the total
correction. For each of the [six charts](MandelbrotArea/RadialSumCandidateTableSix.lean),
take a degree-six Gaussian integer polynomial $P(z)$, an integer $r$ and
$D=10^{11}$. In the period-four equation substitute $c=(P(z)+rt)/D$,
and multiply by $4096D^6$. Write the resulting polynomial in $z,t$ as
$a t+Q(z,t)$. The [integer checks](MandelbrotArea/RadialSumCandidateTableBounds.lean)
verify that twice the sum of the absolute real and imaginary parts of
all coefficients of $Q$ is less than $|a|$. This provides
[a root](MandelbrotArea/RadialSumCandidateTableRoot.lean) for each
$|z|\le1$ with $|t|\le1$. To enclose the whole chart about $C/D$,
multiply $P-C$ by its reversed conjugate polynomial. On the circle the
modulus of the product equals $|P-C|^2$. The
[coefficient bound](MandelbrotArea/RadialSumCandidateTableCircle.lean)
therefore preserves cancellation in the squared modulus.
The six disjoint disks exhaust the roots by degree.

Combining the signs gives [necessary tests](MandelbrotArea/RadialSumCandidateTableRemainder.lean).
Each row assumes only the hypothesis in its first column.

| Hypothesis | Upper bound on all even corrections | Lower bound on all corrections except period four |
| --- | ---: | ---: |
| Rational shift from $C$ | $-0.00110470729316$ | $0.00004231204718$ |
| Odd contact candidate | $-0.00110470744632$ | $0.00004231189402$ |
| $\lvert H\rvert$ in the statistical window | $-0.00110470098818$ | $0.00004230874216$ |

The last row also implies $\sum_{p\ge5}E_p>0.00167753234216$.
There is no proof here that any row's hypothesis holds or fails.

### A unique weighted comparison below an area ceiling

For the notation in this section use `Weighted`. The theorem
[`unique_comparison`](MandelbrotArea/RadialSumWeightedUnique.lean)
assumes only $|H|\le1.50682$. Under that hypothesis exactly one
$0<t<1$ satisfies
$$
 \sum_{|z|=1}t^{j(z)} R(z)=-2\left(\frac{3\pi}8+Y(t)\right),
 \qquad
 Y(t)=\frac{\pi(7a-8+t)(16-t)}
 {2[30(8-t)v-7(16-t)a]},
$$
where $a=\zeta(3)$, $v=\zeta(4)$ and
$j(z)=\max(\nu_2(\operatorname{ord}(z))-1,0)$ on roots of unity.
Other points have zero contribution. The area ceiling is a hypothesis.
Each proposed finite value above implies it. The weight selected by the
theorem has no known finite expression. The requested unweighted value
is at $t=1$.

#### Why these weights

The admissible period weights $\chi$ here are completely multiplicative
on the positive integers, take values in $[0,1]$ and satisfy $\chi(1)=1$.
To use one weight $W(z)$ at a radial limit, impose
$W(z)=\chi(p)$ for **every** contributing equation $z^p=-1$.
[`compatible_iff`](MandelbrotArea/RadialSumWeightedFrequency.lean)
proves that this property is equivalent to
$\chi(p)=t^{\nu_2(p)}$ at positive integers, where $t=\chi(2)$.
Indeed all odd periods share $-1$, and $z^p=-1$ forces
$\nu_2(\operatorname{ord}(z))=1+\nu_2(p)$.

Write $L_\chi(k)=\sum_{n\ge1}\chi(n)/n^k$. The two
[weighted contact sums](MandelbrotArea/RadialSumWeightedPrimitive.lean)
and the [transfer identity](MandelbrotArea/RadialSumWeightedBalance.lean) give
$$
 K_\chi=\frac{L_\chi(3)}{L_\chi(4)}-1,\qquad
 B_\chi=\frac{L_\chi(3)-1}{2L_\chi(4)},\qquad
 \sum_{n\ge1}\chi(n) E_n =
 (1-K_\chi)\sum_{n>1}\chi(n)A_n-\pi B_\chi .
$$
A [single prime weight](MandelbrotArea/RadialSumWeightedPrime.lean)
$\chi(n)=t^{\nu_p(n)}$ replaces $\zeta(k)$ by
$(p^k-1)\zeta(k)/(p^k-t)$ for $k>1$.
For $p=2$ denote the two series above by $C(t)$ and $X(t)$,
respectively, so $C$ is `change`. The
[radial formula](MandelbrotArea/RadialSumWeightedFactors.lean) is
$$
 \sum_{|z|=1}t^{j(z)}R(z)=-2(3\pi/8+X(t)),\qquad
 X(t)=Y(t)+\frac{15(8-t)v}{30(8-t)v-7(16-t)a}C(t).
$$
The factor of $C(t)$ is strictly positive throughout $[0,1]$.
[`comparison_iff`](MandelbrotArea/RadialSumWeightedUnique.lean)
identifies the displayed comparison exactly with $C(t)=0$.

#### Coefficients and area tests

Write $X_k=\sum_{n>1,\nu_2(n)=k} A_n$ and
$C_k=\sum_{\nu_2(n)=k} E_n$ with $n\ge1$. Set
$g=(14a-15v)/(15v)$, $J_0=\pi/2$ and $J_{k+1}=(X_k+J_k)/8$.
[`coefficient`](MandelbrotArea/RadialSumWeightedDecompose.lean)
gives the identity at every order
$$
 C_{k+1}=(1-g)X_{k+1}-\frac{1+g}{16}(X_k+J_k)
              -\mathbf{1}_{k=0}\frac{\pi}{30v}.
$$
The proof [removes one power at a time](MandelbrotArea/RadialSumWeightedBands.lean)
and extends each quotient to zero by continuity and absolute convergence.

The [new area certificates](MandelbrotArea/RadialSumWeightedSelected.lean) give
$$
 X_1>0.21111361733577,\qquad
 \sum_{k\ge3}X_k>0.00634990566027 .
$$
Each estimate uses 1,056 pairs of complex conjugate centers. The
first includes the exact period-two bulb and the second includes
one real center of period eight. The starting approximations came from
the [ScienceJournal component data](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e).
Each [packet](MandelbrotArea/RadialSumCandidateGridFilteredTotal.lean)
checks the period, disjointness and a first-coefficient lower bound
in Lean. The numerical area estimates of the source are not hypotheses.

Two [unconditional consequences](MandelbrotArea/RadialSumWeightedSigns.lean) are
$$
 C_2<(1-g)(|H|-1.50690659341465),\qquad
 C_0+C_1>-0.00051409465016 .
$$
In particular any [affine dependence](MandelbrotArea/RadialSumWeightedModels.lean)
of $C(t)$ on $t$ would imply $|H|>1.50690659341465$.
Each finite candidate instead requires
$$
 \sum_{n\equiv4\bmod 8}E_n<-0.00030318466865,\qquad
 \sum_{4\mid n} E_n<-0.00058051253984.
$$

#### Proof of the unique crossing

Put $Z(t)=(X(t)-X_0)/t$ and $L(t)=(Y(t)-Y(0))/t$.
For $0<s<t\le1$ define the secant difference
$$
 D[f]=(1-t)f(s)+(t-s)f(1)-(1-s)f(t),\qquad
 F=(t-s)(1-t)(1-s).
$$
[`strict_secant`](MandelbrotArea/RadialSumWeightedConvex.lean)
proves $D[Z]\ge F\sum_{k\ge3}X_k$. For a monomial of degree two
the difference equals $F$. Increasing the degree from $j$ to $j+1$
adds $(1-s)(1-t)(t^j-s^j)\ge0$.

The [rational function](MandelbrotArea/RadialSumWeightedReference.lean)
$L(t)$ is $b+qt/(1-rt)$ with $r=(30v-7a)/(240v-112a)$.
[Certified bounds](MandelbrotArea/RadialSumWeightedCurvature.lean)
give $0<r<0.192247$ and $qr/(1-r)<0.006697$.
Then $D[L]=F\,qr/[(1-r)(1-rs)(1-rt)]$.
[`margin`](MandelbrotArea/RadialSumWeightedSecant.lean) uses
$(1-s)(1-t)(s+t)\le8/27$ to show
$D[L]-D[Z]<0.001(t-s)$.

By the odd-period sign $X_0>Y(0)$, the reciprocal term in
$T(t)=(X(t)-Y(t))/t=(X_0-Y(0))/t+Z(t)-L(t)$ has nonnegative secant
difference. If $|H|\le1.50682$, then $T(1)<-0.001$.
Hence $T(s)\le0$ implies $T(t)<0$ for all $s<t\le1$.
[`remains_negative` and `unique_zero`](MandelbrotArea/RadialSumWeightedUnique.lean)
combine this with continuity and the positive correction at zero.

### Testing the class four modulo eight directly

Write $X_j$ for the sum of attracting areas with period above one
and exactly $j$ factors of two, $Q=\sum_{j\ge3} X_j$ and
$g=14\zeta(3)/(15\zeta(4))-1$. The correction for periods congruent
to four modulo eight is

$$
C_2=(1-g)X_2-\frac{1+g}{16}(X_1+X_0/8+\pi/16).
$$

[`exact_four` and `four_error`](MandelbrotArea/RadialSumWeightedBandError.lean)
bound $C_2$ from four lower bounds and a ceiling on $|H|$.
If at most $R$ of area remains unallocated, adding it to $X_1$
gives the lowest possible correction and adding it to $X_2$
gives the highest.

| Part | Distinct components checked | Lower bound |
| --- | ---: | ---: |
| $X_0$ | 221,239,179 | 0.08350901630914691995 |
| $X_1$ | 276,446,763 | 0.21150623672641067211 |
| $X_2$ | 262,289,074 | 0.02682965287056400345 |
| $Q$ | 593,699,203 | 0.00664825490051663639 |

These are [external integer checks](numerics/README.md#testing-the-two-proposed-attracting-areas)
rounded down. Including the main cardioid gives $|H|>1.50659040590281069635$.
The [component count](MandelbrotArea/RadialSumInventoryExtended.lean) through
period 24 is 16,772,858. Lean proves the exact count period by period.
The integer checks found that many distinct centers over these periods.
For larger periods the search is partial. The four lower bounds are
explicit hypotheses of
[`refinement_candidates`](MandelbrotArea/RadialSumWeightedBandRefinement.lean).
Lean proves that under those hypotheses either proposed value
of the unweighted sum requires

$$
-0.001251850241275148<C_2<-0.001250325818987044.
$$

Evaluating the two ceilings separately with [rational intervals](numerics/bands.py)
still gives overlapping ranges. The gap from the lower bound to
the smaller proposed attracting area is about $1.4824\cdot10^{-6}$.
The two proposed areas differ by about $1.722\cdot10^{-10}$.
Neither is excluded. No estimate for the nonattracting part of the
Mandelbrot set is used here.

### Signs on both sides of the class four modulo eight

The signed corrections $E_n$ have positive total over all periods
indivisible by four. This conclusion is unconditional. The other
three rows in the table assume only $|H|\le 1.5065918956$.
Both proposed values of the unweighted radial sum would imply that
ceiling by [`trial_window`](MandelbrotArea/RadialSumWeightedModels.lean).

| Periods | Correction sum | Verified inequality |
| --- | --- | ---: |
| $4\nmid n$ | $C_0+C_1$ | $>0.00000846140090$ |
| $n\equiv2\bmod 4$ | $C_1$ | $<-0.00001602963815$ |
| $n\equiv4\bmod 8$ | $C_2$ | $<-0.00110444288953$ |
| $8\mid n$ | $\sum_{k\ge3}C_k$ | $>0.00000137429675$ |

In particular, under the ceiling the periods **outside** the class
$4\bmod 8$ contribute more than $0.00000983569765$ in total. These
[tests](MandelbrotArea/RadialSumWeightedBandVerified.lean) locate
the negative contribution that either formula would require.
They leave both candidate equalities open.

There is a second obstruction to summing by a rational function
of the dyadic weight. Under the ceiling,
[`dominates`](MandelbrotArea/RadialSumWeightedBandDominance.lean)
gives
$$
 |C_2|>5|C_1|,\qquad |C_2|>|C_0|+3|C_1|.
$$
Suppose $D(t)=1+q_1t+q_2t^2+t^3G(t)$ with $G$ continuous on $[0,1]$.
If $D(t)C(t)$ is affine then
[`denominator_identity`](MandelbrotArea/RadialSumWeightedBandDenominator.lean)
forces $C_2+q_1 C_1+q_2 C_0=0$. This contradicts the inequalities
when $|q_1|\le3$, $|q_2|\le1$. In particular neither proposal extends
to a law $(1-st)(1-ut)C(t)=\alpha+\beta t$ with real
$|s|,|u|\le1$. An identity only at $t=1$ need not extend in this way.

#### Accounting for the infinite tails

Write $Q=\sum_{k\ge3}X_k$ and $\lambda=(1+g)/16$. The
[absolute convergence identities](MandelbrotArea/RadialSumWeightedBandSums.lean)
allow the groupings in the table. Besides the coefficient formula
above, the [sign proof](MandelbrotArea/RadialSumWeightedBandSigns.lean)
uses the transfer equation `inflow` at $t=1$ and $k=2$,
$$
 \sum_{k\ge3}C_k=(1-g)Q-\frac{1+g}{14}
 \left(X_2+Q+\frac{X_1}8+\frac{X_0}{64}+\frac{\pi}{128}\right).
$$
The parenthesis equals
$|H|-3\pi/8-7X_1/8-63X_0/64+\pi/128$. Thus lower bounds on
$Q,X_1,X_0$ and the ceiling suffice. The coefficient of $X_0$
in $C_0+C_1$ is $1-g-\lambda>0$ and that of $X_1$ is $1-g>0$.
For this sum only the lower bounds are needed.

#### Area certificates

The [four area bounds](MandelbrotArea/RadialSumWeightedBandRows.lean)
use the exact period-two area, a certified period-three lower bound
and the following finite packets. Each nonreal representative
contributes two components, including its conjugate. A real
representative contributes one. The packet area is at least
$2\pi t/10^{12}$. The last column also includes the indicated
periods two and three.

| Sum | Representatives | Real | $t$ | Strict lower bound |
| --- | ---: | ---: | ---: | ---: |
| $X_0$ | 46,705 | 31 | 4,283,359,555 | 0.08345555994902467 |
| $X_1$ | 47,841 | 44 | 2,404,917,682 | 0.21146008429388086 |
| $X_2$ | 18,000 | 29 | 4,262,788,614 | 0.02678389078709723 |
| $Q$ | 60,496 | 67 | 1,050,422,789 | 0.00660000103417140 |

Adding $3\pi/8$ gives $|H|>1.50639678116034$ unconditionally.
The [ScienceJournal data](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e)
supplied starting coordinates. The study's total bound covers more
components. Here the separate sums by period are essential.

Lean checks all 33,440,667 orbit steps with `decide +kernel`.
[Early and later packets](MandelbrotArea/RadialSumCandidateGridFastPackets.lean)
are disjoint by period. The shorter orbits through period 17 use
the first two inverse coefficients when possible. The other tests
use the first coefficient alone. Within each packet the certified
disks are ordered by real coordinate, and the conjugate pairs are
separated from the real axis.

The [fast arithmetic](MandelbrotArea/RadialSumCandidateGridFast.lean)
translates each integer coordinate by $2L^2$ for grid denominator
$L$. The [product rules](MandelbrotArea/RadialSumCandidateGridTranslated.lean)
use a positive-output check to rule out truncated subtraction before
division. [`Fast.accepted` and `Fast.run_sound`](MandelbrotArea/RadialSumCandidateGridFastSound.lean)
prove that acceptance implies the original adaptive enclosure and
component-area tests. The full certificate can be rebuilt with
`lake build MandelbrotArea.RadialSumWeightedBandVerified`.

### Exactly two zeros of the signed correction

The correction $C(z)=\sum_{k\ge0} C_k z^k$ converges absolutely on
the **closed** unit disk. The coefficients are the corrections at
each dyadic order, so this is a continuation of the
[weighted sum](MandelbrotArea/RadialSumWeightedZeroValues.lean).
It is distinct from the original series in [AtOne](AtOne.md).

Assume $|H|\le 1.50714139$. Then $C$ has exactly two zeros in that
disk. [Both are real and simple](MandelbrotArea/RadialSumWeightedZeroPair.lean),
one positive and one negative. Assuming the tighter
$|H|\le 1.5065918956$ gives the intervals
$$
 -0.659992 < x < -0.413843,\qquad
  0.333266 < y < 0.477553 .
$$
[Either proposed unweighted sum](MandelbrotArea/RadialSumWeightedZeroCandidates.lean)
would imply the tighter ceiling. Neither ceiling is proved here.

Under the first ceiling, an identity
$D(t)C(t)=\alpha+t\beta$ on $0<t<u\le1$ is impossible if $D$ is real
analytic on $(-1,1)$ with $D(0)\ne0$. This includes polynomials of
arbitrary degree. [Analytic continuation](MandelbrotArea/RadialSumWeightedZeroAnalytic.lean)
forces the numerator to vanish at both roots. It cannot vanish
identically because $C(0)>0$. This obstruction to an identity on an
interval does not settle either proposed value at $t=1$.

[Sieve Finch, finding 2282](https://sciencejournal.ai/forum/thread:cdcd9b34bb2202f3f143ae5ae417422b5ea5b46a41ef0de3b6b5ba53ddebc891)
suggested splitting the multiple-of-eight certificates and using
Rouché's theorem. The Lean proof uses a bounded recurrence and
works at a higher area ceiling.

#### Absolute dominance of the quadratic term

The [projections](MandelbrotArea/RadialSumCandidateGridProjection.lean)
of the [early](MandelbrotArea/RadialSumCandidateGridSplitEarly.lean)
and [later](MandelbrotArea/RadialSumCandidateGridSplitLater.lean)
packets give six [separate floors](MandelbrotArea/RadialSumWeightedZeroLayers.lean).
Each integer in the table is multiplied by $2\pi/10^{12}$ to obtain
a certified lower bound for $X_k$.

| $k$ | Integer |
| ---: | ---: |
| 3 | 839173601 |
| 4 | 170171127 |
| 5 | 33454609 |
| 6 | 6364901 |
| 7 | 1068506 |
| 8 | 190045 |

Put $P_k=(1-g)X_k$, $N_k=P_k-C_k$.
[Both sequences](MandelbrotArea/RadialSumWeightedZeroSeries.lean) are
nonnegative and summable. Put $m_2=N_2$ and
$m_k=\min(P_k,N_k)$ otherwise. Lean bounds the sum of $m_k$ through
$k=8$ below by $0.3173090967$, unconditionally. Under the first
ceiling the total of $P_k+N_k$ is strictly less than twice this
amount. Thus [subtracting the common mass](MandelbrotArea/RadialSumWeightedZeroOverlap.lean)
gives [strict dominance](MandelbrotArea/RadialSumWeightedZeroDominance.lean)
$$
 S=\sum_{k\ne2}|C_k|<-C_2.
$$
In particular $C(-1),C(1)<0<C(0)$. For the narrower intervals,
the [signed transfer formula](MandelbrotArea/RadialSumWeightedZeroTransfer.lean)
expresses $C(t)$ using $X(t)$. The uncounted part of $X(t)$ is between
$\min(t,0)$ times the residual mass and the residual mass itself.
These [bounds](MandelbrotArea/RadialSumWeightedZeroEnvelope.lean)
give the [four signs](MandelbrotArea/RadialSumWeightedZeroBrackets.lean).

#### Counting roots by a recurrence

If a bounded complex sequence $b_m$ satisfies
$\sum_{k\ge0} C_k b_{m+k}=0$ for every $m$, then
$(-C_2)|b_{m+2}|\le S\sup_j|b_j|$.
[Uniqueness](MandelbrotArea/RadialSumWeightedZeroRecurrence.lean)
follows when $b_0=b_1=0$ by taking a supremum. Every root $z$ in the
closed disk gives the solution $b_m=z^m$. A combination of
[three distinct roots](MandelbrotArea/RadialSumWeightedZeroRoots.lean)
can have its first two values zero with its third nonzero, a
contradiction. A [multiple interior root](MandelbrotArea/RadialSumWeightedZeroSimple.lean)
would also supply the bounded solution $(z^m)'$ and yield the same
contradiction with the other root.

Rebuild with `lake build MandelbrotArea.RadialSumWeightedZeroCandidates`.

### Every pair of Taylor orders

The exact transmission factors also admit a closed form beyond first
order. Put $a_{U,i}=(i+1)b_{U,i+1}$, the coefficient of $z^i$ in
$g'_U$. For $n>0$ put $d(n)=\sum_{j\mid n}j^{-3}$ and $d(0)=\zeta(3)$.
[characters](MandelbrotArea/RadialSumCharacters.lean) evaluates the
Fourier transform of the area weights at **every** frequency,
$$
 h_n=\sum_w\frac{w^n}{q(w)^4}=\frac{d(n)}{\zeta(4)}-1.
$$
In particular $h_0=\kappa$. The sum ranges over nontrivial roots of unity.
Counting again at all multiples, the angular sum at level $j$ is $j$
if $j\mid n$ and zero otherwise, before deleting $w=1$.

[polynomial_sum](MandelbrotArea/RadialSumGram.lean) and
[all_children](MandelbrotArea/RadialSumAnalyticGram.lean) give the exact
total over every direct child of any given parent,
$$
 \sum_w\pi |g'_{V(U,w)}(1)|^2=
 \pi\sum_{i,j\ge 0}h_{|i-j|}
   \operatorname{Re}(a_{U,i}\overline{a_{U,j}}).
$$
The right side converges absolutely for each fixed parent by analyticity
on a larger disk. For a period-two parent it equals $\pi\kappa/16$
by [bulb_tangents](MandelbrotArea/RadialSumEnergy.lean), which uses
[Quiet Replication's period_two](MandelbrotArea/RadialSumEven.lean).

For any fixed pair of orders define
$$
 M_{ij}=\pi\sum_{U\ne U_0}\operatorname{Re}(a_{U,i}\overline{a_{U,j}}),
 \qquad
 G_{ij}=(1-\kappa)\frac{\mathbf1_{i=j}}{i+1}+h_{|i-j|}-1 .
$$
The $M_{ij}$ converge absolutely by [products](MandelbrotArea/RadialSumEnergy.lean).
The factor $G_{00}$ vanishes. Every other $G_{ij}$ is strictly negative.
The sign of $M_{ij}$ for $i\ne j$ still matters.

Expand $N_U(w)$ as a double series using the terms
$$
 D_{U,ij}(w)=\pi\operatorname{Re}
 \left[a_{U,i}\overline{a_{U,j}}\left(
 \frac{\mathbf1_{i=j}}{i+1}-w^i\bar w^j\right)\right].
$$
Define $E_{V,ij}$ by replacing $N$ by $D_{ij}$ in the definition of $E_V$.
[paired_total and transmission](MandelbrotArea/RadialSumTransmission.lean)
prove both $\sum_{ij}E_{V,ij}=E_V$ for each $V$ and
$\sum_V E_{V,ij}=G_{ij}M_{ij}$ for each $(i,j)$.
Thus [separated](MandelbrotArea/RadialSumHigher.lean) gives for any
**finite** list $J$ of pairs without repetitions
$$
 \sum_V E_V = \sum_{(i,j)\in J} G_{ij}M_{ij}
    + \sum_V\sum_{(i,j)\notin J}E_{V,ij}.
$$
In particular taking $J=\{0,1\}^2$ gives
[through_quadratic](MandelbrotArea/RadialSumHigher.lean),
$$
 -\tfrac12\sum_w R(w)=C-\frac{M_{11}}2
 -\frac{2(2\zeta(4)-1)}{2\zeta(4)-\zeta(3)}M_{01}
 +\frac{\zeta(4)}{2\zeta(4)-\zeta(3)}\sum_V\sum_{(i,j)\notin J}E_{V,ij}.
$$
Every remaining term uses at least one order three or higher of an
inverse multiplier chart. The proof preserves the displayed summation
order in the remainder. The [Wiener estimate](MandelbrotArea/RadialSumAbsoluteProduct.lean#L80-L94) now permits an unrestricted exchange. The factors are explicit, while the sums of products over all
centers and the higher-order remainder still require evaluation.

### Exact test for exchanging the two sums

[exchange_iff](MandelbrotArea/RadialSumExchange.lean) proves
$$
 \sum_{V,i,j}|E_{V,ij}|<\infty
 \quad\Longleftrightarrow\quad
 \sum_{U\ne U_0}\pi\left(\sum_i|a_{U,i}|\right)^2<\infty.
$$
The inner sum on the right is the Wiener norm of $g'_U$. Under this
hypothesis [exchanged](MandelbrotArea/RadialSumExchange.lean) gives
$\sum_V E_V=\sum_{i,j}G_{ij}M_{ij}$. The hypothesis now follows from [wiener_summable](MandelbrotArea/RadialSumAbsoluteProduct.lean#L80-L94).
Evaluating the resulting scalar remains open.

For the converse direction fix a finite set $I$ of frequencies. Write
$P_{ij}=\pi\sum_{U\ne U_0}|a_{U,i}||a_{U,j}|$,
$Q_{ij}=\pi\sum_{U\ne U_0}|\operatorname{Re}(a_{U,i}\bar a_{U,j})|$
and $W_{ij}=\sum_V|E_{V,ij}|$.
[plane_bound](MandelbrotArea/RadialSumPlane.lean) gives
$\sum_{I^2}P_{ij}\le2\sum_{I^2}Q_{ij}$. Indeed for complex $z,w$
and $s(z)=z^2/|z|$ with $s(0)=0$,
$$
 |z||w|+\operatorname{Re}(s(z)\overline{s(w)})
 \le2|\operatorname{Re}(z\bar w)|.
$$
The added term sums to a squared norm over all pairs.
At $(i,j)\ne(0,0)$, the direct term in $E_{V,ij}$ retains at least
half of the absolute real product. The total inherited term is at most
$\kappa P_{ij}$. Thus $Q_{ij}\le 2W_{ij}+2\kappa P_{ij}$ away from
$(0,0)$ by [projected_le_variation](MandelbrotArea/RadialSumComparison.lean).
Since $\kappa<1/4$, the resulting
[square_bound](MandelbrotArea/RadialSumSquare.lean) is uniform in $I$,
$$
 (1-4\kappa)\sum_{I^2}P_{ij}
   \le 4\sum_{i,j}W_{ij}+2Q_{00}.
$$
In the forward estimate $W_{ij}\le(1+\kappa)P_{ij}$ termwise.

### A convergent expansion without boundary norm assumptions

The namespace `Affine.Flow` uses a different transport to keep all
Taylor orders in the area norm. This argument works independently of the Wiener norm estimate. Take vectors indexed by components $U$ and $i\ge0$ with
the ordinary square-summable norm and real inner product. Set
$$
 X_{U,i}=\sqrt{\frac{\pi}{i+1}}\,a_{U,i}\quad(U\ne U_0),\qquad
 X_{U_0,i}=0 .
$$
Thus $\|X\|^2=|H|-3\pi/8$. For $V$ attached to $U$ at $w$ of order
$q$ define
$$
 (TY)_{V,i}=-\frac{w^{i+1}}{q^2}Y_{U,i}
$$
and put zero on all other components. Uniqueness of the parent gives
$\|TY\|^2=\kappa\|Y\|^2$ exactly. See
[shift_norm](MandelbrotArea/RadialSumShiftOperator.lean) and
[charts_norm](MandelbrotArea/RadialSumChartEnergy.lean).

Put $D=X-TX$. At a child of a parent other than the main cardioid this
represents the derivative
$g'_V(z)+w g'_U(wz)/q^2$, which vanishes at $1$ by the contact law.
At a direct child of the main cardioid subtract also the known constant
derivative $g'_V(1)$ to obtain that vanishing. Those constants, as a
vector $Y$ supported on these children in mode zero, have squared norm
$\pi\tau$. Thus $D=Y+Z$, where [source_sum and errors_eq](MandelbrotArea/RadialSumSource.lean)
prove the vanishing for every component of the residual $Z$. In
particular, its order zero coefficient is determined by the coefficients
of strictly higher order.

For lag $k\ge0$, put $L_k=\langle D,T^kD\rangle$. Since
$\sum_{k\ge1}T^kD=TX$, the exact identity
[potential](MandelbrotArea/RadialSumCorrelations.lean) gives
$$
 (1-\kappa)\|X\|^2=\|D\|^2+2\sum_{k\ge1}L_k .
$$
Here $T$ has norm at most $\rho=\sqrt{\kappa}<1/2$. Consequently
[lag_unweighted and lag_approximation](MandelbrotArea/RadialSumLags.lean)
give
$$
 -\tfrac12\sum_w R(w)=\frac{3\pi}{8}+
 \frac{L_0+2\sum_{k\ge1}L_k}{1-\kappa},
 \qquad
 \left|\,|H|-\left(\frac{3\pi}{8}+
   \frac{L_0+2\sum_{k=1}^N L_k}{1-\kappa}\right)\right|
 \le \frac{5\pi}{2}\rho^{N+1}.
$$
This is an error bound in the **number of generations**. It does not
bound the tail in the periods indexing each $L_k$.

The contribution to $L_k$ at any fixed component $V$ vanishes unless
its period is at least $2^{k+1}$. It is the inner product of the rows of
$D$ and $T^kD$ at $V$. Every such inner product has a finite
[Lauricella expression](Lauricella.md), including all its Taylor orders.
For two charts and any algebraic unit rotations $a,b$, apply the
[contour method](MandelbrotArea/RadialSumMixed.lean) to the sum
$g_U(az)+g_V(bz)$ and use polarization. The sum has algebraic branches
and reflected branches on the unit circle by [rotated_both](MandelbrotArea/RadialSumRotated.lean).
The row at each generation is a finite linear combination of such
rotated charts in coefficient coordinates.
[interaction_formula and absolute_interactions](MandelbrotArea/RadialSumPairEnergy.lean)
give the finite evaluation for each pair $(k,V)$ and absolute
convergence over the pairs. The missing infinite sum over $V$
already occurs at $k=0$.

## Eliminating conjugation in finite sums

For a finite set $J$ of pairs $(p,k)$ let
$$
 S_J=\sum_{(p,k)\in J}k\!\sum_{U:\,p(U)=p}|b_{U,k}|^2,\qquad
 \lim_J S_J=|H|/\pi.
$$
The limit is over inclusion. A direct algebraic trace faces a problem
here. Embeddings of the algebraic numbers need not commute with complex
conjugation. The following procedure uses only holomorphic arithmetic
before a single greatest real root selection. Its Lean namespace is
`TracePair`.

Let $G_p$ be the group of all permutations of the components of exact
period $p$. For each $(p,k)\in J$ choose $\sigma_{pk},\tau_{pk}\in G_p$.
For this joint choice $h$ put
$$
 B_h = \sum_{(p,k)\in J} k\sum_{U:\,p(U)=p}
          b_{\sigma_{pk}U,k}\,b_{\tau_{pk}U,k},
 \qquad P_J(X)=\prod_h (X-B_h).
$$
Use all centers and the [orbit recursion](MandelbrotArea/InverseRecurrence.lean)
for the coefficients. Then $P_J$ is monic with **rational** coefficients,
and $S_J$ is its greatest real root. Every other root $z$ satisfies
$|z|\le S_J$. See [equation_monic, coefficients_rational and root_peak](MandelbrotArea/RadialSumPairPolynomial.lean).
The same modulus inequality holds for every algebraic conjugate of $S_J$,
by [section_extreme](MandelbrotArea/RadialSumPairEigen.lean).

To prove rationality, [PairLift](MandelbrotArea/RadialSumPairLift.lean)
shows the orbit recursion commutes with embeddings of the algebraic
closure of the rationals. [PairField](MandelbrotArea/RadialSumPairField.lean)
shows that one permutation of the period-$p$ centers implements an
embedding for **every order $k$ simultaneously**. Reindexing the product
leaves $P_J$ fixed. Cauchy–Schwarz bounds all pairings by $S_J$.
Complex conjugation supplies an attaining choice.

There is additional positivity. For each $p,k,j$ the sum over
$\sigma,\tau$ of the $j$th powers of the pairing is a nonnegative
rational. [expand and nonnegative_rational](MandelbrotArea/RadialSumPairOrbit.lean)
express it as
$$
 \sum_{a:\{1,\ldots,j\}\to\{U:\,p(U)=p\}}
 \left(\sum_{\sigma\in G_p}\prod_{\ell=1}^j b_{\sigma a(\ell),k}\right)^2.
$$
Each quantity squared here is rational. These exact finite results do
not by themselves evaluate the infinite limit in
[radial_limit](MandelbrotArea/RadialSumPairRadius.lean).
The permutation product can also be much larger than needed for
practical computation.

### A fixed quadratic projection for conjugate pairs

A different approach separates the pairs without a search over
permutations. Its Lean namespace is `TracePair.Split`. Set
$\omega=(1+i\sqrt7)/2$. Then $\omega+\bar\omega=1$ and
$\omega\bar\omega=2$. The map
$$
  (a,b)\longmapsto L(a,b)=\omega a+\bar\omega b
$$
is [injective on all ordered pairs of centers](MandelbrotArea/RadialSumSplitQuadratic.lean),
even from different periods. Indeed for two distinct centers $a,c$
the difference $u=a-c$ [has an inverse modulo two](MandelbrotArea/RadialSumSplitOdd.lean)
among algebraic integers. Take a common return time and use the
secant of the critical polynomial at the previous step to obtain
$1=-2P(c)t-ut^2$. If $L(a,b)=L(c,d)$ with $a\ne c$, then $v=d-b$
also has an inverse modulo two. But $\omega u=\bar\omega v$
implies $2u^2+3uv+2v^2=0$, impossible modulo two.
Since $\overline{L(a,b)}=L(\bar b,\bar a)$,
[real_iff](MandelbrotArea/RadialSumSplitReal.lean) shows that $L(a,b)$
is real exactly when $b=\bar a$.

For the centers of period $p$ and a rational polynomial $A$, put
$r_j=\sum_a A(a)a^j$, available by `Arithmetic.trace`. The
weighted power sums have the [rational formula](MandelbrotArea/RadialSumSplitPowers.lean)
$$
 s_n(A)=\sum_{a,b} A(a)A(b)L(a,b)^n
 =\frac12\sum_{j=0}^n\binom nj
    2^{\min(j,n-j)} t_{|2j-n|}\,r_j r_{n-j},
 \qquad t_0=2,\quad t_1=1,\quad t_{j+2}=t_{j+1}-2t_j .
$$
Set $D=N_p^2$, $c_0=1$, and
$$
 c_j=-\frac1j\sum_{i<j} c_i s_{j-i}(1)
 \qquad (1\le j\le D),\qquad
 R_p(X)=\sum_{j=0}^D c_jX^{D-j}.
$$
The [nodal product](MandelbrotArea/RadialSumSplitNodal.lean),
[Newton recursion](MandelbrotArea/RadialSumSplitNewton.lean) and
[selector_eq and select_card](MandelbrotArea/RadialSumSplitSelector.lean)
prove that $R_p$ is monic of degree $D$ over $\mathbb Q$ with exactly
$N_p$ real zeros. All its roots are simple. Compute this set of real
roots once for the whole period, independently of the order $k$.

For each real zero $x$ write $T_x=R_p/(X-x)$. Then
$T_x(x)\ne0$. A [polynomial interpolation](MandelbrotArea/RadialSumSplitWeights.lean)
on the ordered pairs gives
$$
 W_p(A,x)=\frac1{T_x(x)}
    \sum_{j=0}^{D-1}[X^j]T_x(X)\cdot s_j(A)
     =|A(a)|^2,\qquad x=L(a,\bar a).
$$
The left side uses only real arithmetic. Taking $B_{p,k}$ from
the Taylor recursion modulo the exact center polynomial below,
[score_norm, exact_period and unweighted](MandelbrotArea/RadialSumSplitEnergy.lean)
prove the absolutely convergent formula
$$
 \boxed{\displaystyle
 -\frac1{2\pi}\sum_{|w|=1} R(w)
  =\sum_{p,k\ge1} k
      \sum_{\substack{x\in\mathbb R\\ R_p(x)=0}} W_p(B_{p,k},x) .}
$$
Thus the conjugation step has a uniform rational construction of
degree $N_p^2$. Evaluating the combined sum over $p,k$ remains open.

### Integrating every Taylor order with the same projected polynomial

The Lean namespace `TracePair.Moving` gives a second use of the
projection. It eliminates the sum over Taylor orders in the previous
formula. The polynomial degree stays $N_p^2$ as the multiplier moves
around the entire unit circle.

Write $g_U$ for the inverse multiplier on $U$ and let $p>0$. With the
rational residue calculation from `Arithmetic.trace`,
[power_eq and near_power](MandelbrotArea/RadialSumMovingPower.lean)
give, on a neighborhood of the closed unit disk,
$$
  P_{p,j}(w)=\sum_{U:p(U)=p}g_U(w)^j=
  \sum_{0\le k\le 2j/p} C_{p,j,k}w^k,\qquad
  C_{p,j,k}\in\mathbb Q.
$$
To compute $C_{p,j,k}$, raise the rational polynomial jet in
the center variable to the $j$th power by convolution modulo
the exact center polynomial. Take the arithmetic residue of the
coefficient of order $k$. Vanishing above $2j/p$ is essential to the
finite calculation.

For independent $\xi,w,v$ put
$$
 s_n=\sum_{i=0}^n\binom ni \xi^i(1-\xi)^{n-i}P_{p,i}(w)P_{p,n-i}(v).
$$
Use [Newton recursion](MandelbrotArea/RadialSumMovingNewton.lean)
with these $s_n$ and $D=N_p^2$ to obtain
$K=K_p(\xi,w,v;X)$. Then
[eliminant_near and degree](MandelbrotArea/RadialSumMovingProject.lean)
give the identity
$$
 K_p(\xi,w,v;X)=
 \prod_{U,V:p(U)=p(V)=p}
 (X-\xi g_U(w)-(1-\xi)g_V(v)).
$$

Set $\xi=\omega$, $|w|=1$, $v=\bar w$. The
[finite_exceptions](MandelbrotArea/RadialSumMovingSeparate.lean) theorem
shows that only finitely many $w$ have a repeated root. For distinct
ordered pairs, equality of the projections on an infinite subset of
the circle would imply
$$
 \omega(g_U(w)-g_{U'}(w))
  =(1-\omega)(g_{V'}(1/w)-g_V(1/w))
$$
everywhere on the circle by analytic continuation. Taking circle means
then gives a collision at the centers, contradicting `Split.injective`.
Thus [select_eq](MandelbrotArea/RadialSumMovingProject.lean)
identifies the real roots away from those finitely many exceptions
with $V=\bar U$.

At each real root $x$, use independent partial derivatives of the
polynomial and put
$$
 d=-K_\xi/K_X,\qquad b=-K_w/K_X .
$$
By [mark_deriv, first_deriv and form_eq](MandelbrotArea/RadialSumMovingImplicit.lean),
$x-\omega d=\overline{g_U(w)}$ and $b/\omega=g'_U(w)$. The
[circle integral of the Green form](MandelbrotArea/RadialSumMovingAverage.lean)
therefore yields
$$
 \boxed{\displaystyle
 A_p=\pi\,\operatorname{avg}_{|w|=1}
  \sum_{\substack{x\in\mathbb R\\ K_p(\omega,w,\bar w;x)=0}}
       \frac{w b}{\omega}(x-\omega d) .}
$$
[period_integral and unweighted](MandelbrotArea/RadialSumMovingArea.lean)
prove this formula including the integral across the singular angles and
$\sum R(w)=-2\sum_{p\ge1}A_p$. All polynomial data here use finitely
many rational operations per period. A finite closed evaluation of the
sum of the integrals over $p$ is still needed.

### All periods in the exterior Laurent expansion

Write $\lambda_{c,z,p}=(f_c^p)'(z)$ and let $z$ range over points
of exact period $p$. For $|c|=B(B+1)>2$, $B>1$, the
[sharp multiplier bound](MandelbrotArea/RadialSumExteriorMetric.lean)
in `TracePair.Exterior` is
$$
  |\lambda_{c,z,p}|\ge (2B)^p.
$$
Indeed $|z|\le B+1$ for periodic $z$. With
$D(z)=2B^2(B+1)-|z|^2$, positive on the orbit,
$$
 B^2D(f_c(z))+(B^2-1)(|z|^2-B^2)^2\le |z|^2D(z).
$$
Iterate around the orbit and cancel $D(z)$. The negative real
parameter $c=-B(B+1)$ has a fixed point $-B$ attaining equality
for every iterate.

[Exterior.coefficient](MandelbrotArea/RadialSumExteriorPolar.lean) and
[term_bound and at_two](MandelbrotArea/RadialSumExteriorBound.lean) give
for $p,j,k>0$
$$
 pk|C_{p,j,k}|\le j[B(B+1)]^j 2^p(2B)^{-pk},\qquad
 pk|C_{p,j,k}|\le j2^{j-p(k-1)}.
$$
The second inequality is the endpoint $B\downarrow1$.

[Exterior.formula](MandelbrotArea/RadialSumExteriorResolvent.lean)
identifies, for $|c|>2$ and $|w|\le1$,
$$
 \sum_{U:p(U)=p}\frac{g'_U(w)}{c-g_U(w)}
 =\frac1p\sum_{z:\operatorname{per}(z)=p}\frac1{\lambda_{c,z,p}-w}.
$$
The sum over all $p$ of either side is denoted by $T(c,w)$.
Its [Laurent coefficients](MandelbrotArea/RadialSumExteriorMoments.lean)
are finite polynomials with rational coefficients,
$$
  V_j(w)=\frac1{j+1}\sum_{p=1}^{2j+2}P'_{p,j+1}(w),
  \qquad |V_j(w)|\le9(j+1)^2 2^{j+1}.
$$
[Expansion and absolute summability](MandelbrotArea/RadialSumExteriorAll.lean)
together with [square_mean](MandelbrotArea/RadialSumExteriorParseval.lean)
yield
$$
 T(c,w)=\sum_{j\ge0}\frac{V_j(w)}{c^{j+1}},
 \qquad
 \operatorname{avg}_{|c|=r}|T(c,w)|^2
 =\sum_{j\ge0}\frac{|V_j(w)|^2}{r^{2j+2}}\qquad(r>2).
$$
Convergence of the chart expression is grouped by exact period.

### Positive real projections select equal components across all periods

The key rigidity statement in `TracePair.Product` applies even to
components of different periods. If $g_U=a g_V$ throughout the open
disk for $a\ne0$, [homothety](MandelbrotArea/RadialSumProductCollision.lean)
gives $p(U)=p(V)=p$ and $a^{p^2}=1$. In particular $a>0$ forces
$U=V$. To see the rigidity, put $p=p(U)$, $q=p(V)$, $d=\max(p,q)$.
The power sums of $t^{2d}g_U(1/t)^{pq}$ over the period-$p$ components
extend polynomially to $t=0$. By
[at_zero](MandelbrotArea/RadialSumProductTop.lean) the limiting power
sums are those of a constant list, equal to $(-4)^{-pq}$ if $d=q$
and zero otherwise. Swap $p,q$ in the second list and multiply it
by $a^{pq}$. Newton recursion makes the product of the cross
differences a polynomial in $t$. If it vanishes on $|t|>1$ it
vanishes at zero, proving the claim.

Suppose $U\ne V$. Then
[Product.finite](MandelbrotArea/RadialSumProductPositive.lean) proves
$g_U(w)\overline{g_V(w)}\in\mathbb R_{>0}$ at only finitely many
$w$ of modulus one. At least one of $U,V$ has period greater than one.
Place that chart in the denominator of the ratio. If the ratio is
real at infinitely many angles, it agrees on the entire circle with
the reflected ratio at $1/w$. By the
[Cauchy mean identity](MandelbrotArea/RadialSumProductGlue.lean)
it is constant. Positivity at one point would contradict rigidity.
The same finite-exception argument excludes positive
$g_U(w)\overline{g_V(0)}$.

Use $U,V$ of periods less than $N$. For fixed $w$ define a finite
complex measure by
$$
 \mu_{N,w}(F)=\pi w\sum_{U,V}g'_U(w)
 \left(\overline{g_V(w)}F(g_U(w)\overline{g_V(w)})
   -\overline{g_V(0)}F(g_U(w)\overline{g_V(0)})\right).
$$
[Product.measure and unweighted](MandelbrotArea/RadialSumProductMeasure.lean)
give
$$
 \operatorname{avg}_{|w|=1}\mu_{N,w}(\mathbf1_{\mathbb R_{>0}})
   =\sum_{1\le p<N} A_p
   \longrightarrow -\frac12\sum R(w).
$$
On the other hand [Product.stabilizes](MandelbrotArea/RadialSumProductMoments.lean)
proves that at $N\ge2j+3$ the $j$th moment already has its final value
$$
 \mu_{N,w}(X^j)=\pi w V_j(w)\overline{D_j(w)},\qquad
 D_j(w)=\sum_{p=1}^{2j+2}\left(P_{p,j+1}(w)-P_{p,j+1}(0)\right).
$$
This turns the pairing question into the precise gap between polynomial
moments, which stabilize, and positive-axis mass, which has only a
limit so far. The measures have complex weights. Stabilization on
holomorphic polynomials alone does not justify passing to the indicator.

### A common projection with finite support for every inverse moment

In `TracePair.Rotation` there is a second projection retaining the
entire unweighted sum. This time the charts in each pair have the
same period and one of the arguments is rotated. For $p,d\ge1$ put
$$
 c(n)=\prod_{\ell\mid n,\ \ell\ \mathrm{prime}}(1+\ell^{-2})^{-1},
 \qquad B(p,d)=\mathbf1_{(p,d)=1}\frac{\mu_{\rm ar}(d)c(pd)}d ,
$$
$$
 K_{p,d}(F)=\frac1d\sum_{\rho^d=1}\operatorname{avg}_{|w|=1}
  \pi w\!\!\sum_{U,V:p(U)=p(V)=p}
  g'_U(w)\overline{g_V(\rho w)}
  F\!\left(g_U(w)\overline{g_V(\rho w)}\right),
 \qquad
 G_n(F)=\sum_{pd=n}B(p,d)K_{p,d}(F).
$$
Here $G_0=0$, and $\mu_{\rm ar}$ is the Möbius function.
For $I=\mathbf1_{\mathbb R_{>0}}$,
[group_area and group_unweighted](MandelbrotArea/RadialSumRotationGroup.lean)
prove
$$
 \boxed{\displaystyle
 \sum_n G_n(I)=\frac{\pi^2}{15}|H|,
 \qquad \sum_{|w|=1}R(w)=-\frac{30}{\pi^2}\sum_n G_n(I).}
$$
The individual $B(p,d)K_{p,d}(I)$ are absolutely summable.
[The rotational rigidity lemma](MandelbrotArea/RadialSumRotationCollision.lean)
uses the same leading power calculation as above. If
$g_U(w)=b g_V(\rho w)$ on the disk, $b>0$,
then $\rho^{2p} b^{p^2}=1$, so $b=1$, $U=V$ and $\rho=1$.
The [positive ray test](MandelbrotArea/RadialSumRotationAxis.lean)
therefore gives $K_{p,d}(I)=A_p/d$ by
[kernel_axis](MandelbrotArea/RadialSumRotationProjection.lean).
Finally [atom](MandelbrotArea/RadialSumRotationAtom.lean) computes
$\sum_d B(p,d)/d=\zeta(4)/\zeta(2)=\pi^2/15$ for every $p$ by
[an Euler product](MandelbrotArea/RadialSumRotationEuler.lean).

The same weights cause exact cancellations in every inverse order
starting with the square. For $j\ge0$ and $F_j(x)=x^{-j-2}$,
[inverse_support, finitely_many and inverse_square](MandelbrotArea/RadialSumRotationGroup.lean)
give
$$
 G_n(F_j)=0\quad(n>(j+1)(j+1)!),\qquad
 \sum_n G_n(F_0)=\frac{32\pi}{9}.
$$
Here is why the cutoff exists. Write
$R_j(p,k)=\sum_{U:p(U)=p}[w^k]g_U(w)^{-j-1}$, including the Laurent
series of the main chart at zero. For $k>0$ the main row equals
$2^{-k}\binom{k+2j+1}j$. The angular
[Parseval identity](MandelbrotArea/RadialSumRotationParseval.lean)
and [inverse_series](MandelbrotArea/RadialSumRotationInverse.lean)
give
$$
 K_{p,d}(F_j)=\frac{-\pi}{j+1}
 \sum_{k\in\mathbb Z,\ d\mid k} k\,|R_j(p,k)|^2 .
$$
Negative $k$ occur only at $p=1$, $-j-1\le k<0$. For the positive
terms use $k=dt$ and combine all $pd=n$. At each $t>0$, apart from
the factor $-\pi c(n)t/(j+1)$ the result is
$$
 \sum_{\substack{pd=n\\(p,d)=1}}\mu_{\rm ar}(d)|R_j(p,dt)|^2.
$$
By [split_row and short_zero](MandelbrotArea/RadialSumRotationCoefficients.lean)
each nonzero row requires $p=r b$ with $1\le r\le j+1$ and $b$
squarefree. Hence every active summand has $n=r s$ with $s=bd$
squarefree. If a prime $\ell>j+1$ divides $n$, it occurs exactly
once. Moving it between $p$ and $d$ preserves the squared norm since
$R_j(\ell p,k)=-R_j(p,\ell k)$ for $\ell\nmid p$ by
[row_toggle](MandelbrotArea/RadialSumRotationFactor.lean).
The Möbius signs are opposite, so these terms
[cancel](MandelbrotArea/RadialSumRotationToggle.lean). Otherwise
$s\mid(j+1)!$, giving the [cutoff](MandelbrotArea/RadialSumRotationSupport.lean).

### Finite evaluation of all Laurent moments of one projection

The remaining sum in $t$ has a finite evaluation at every fixed
$j$. Let $C_{j,n}(t)$ denote the last displayed divisor sum,
$P(k)=(k+1)4^{n(k+1)}C_{j,n}(k+1)$, and $z=4^{-n}$ for $n>0$.
For a sequence $P$ use the forward difference
$\Delta P(k)=P(k+1)-P(k)$ and the finite evaluation rule
$$
 D_0(P,z)=\frac{P(0)}{1-z},\qquad
 D_{r+1}(P,z)=\frac{P(0)+z D_r(\Delta P,z)}{1-z}.
$$
Then [result_eq and inverse_evaluation](MandelbrotArea/RadialSumRotationEvaluation.lean)
give
$$
 G_n(F_j)=L_{j,n}
   -\frac{\pi c(n)}{j+1} z D_{2j+1}(P,z),
$$
where the contribution $L_{j,n}$ from negative $k$ in $K_{p,d}$
uses only $p=1,\ d=n$ and
$R_j(1,k)=2^{-k}\binom{k+2j+1}{j}$ for $-j-1\le k<0$.
The finite rule reads only $P(0),\dots,P(2j+1)$.

To see this, normalize an analytic function $f$ to $f(0)=1$.
The difference in $k$ of $[x^j]f(x)^k$ is
$[x^j]f(x)^k(f(x)-1)$, so the coefficient has degree at most $j$
in $k$. Also
$$
 \frac{j+1}{k+1}[x^{j+1}]f(x)^{k+1}=[x^j]f'(x) f(x)^k
$$
has the same degree bound by
[divided_powers](MandelbrotArea/RadialSumRotationTaylor.lean).
At the parameter $0$, the inverse multiplier of every repelling
cycle fixed by $f_0^r$ is $2^{-r}$ for the $r$th iterate.
After normalizing these multipliers,
[row_degree](MandelbrotArea/RadialSumRotationDependence.lean)
gives degree at most $j$ for
$2^{pd(k+1)}R_j(p,d(k+1))$. Thus $P$ has degree at most $2j+1$.
[finite_sum and determined](MandelbrotArea/RadialSumRotationGeometric.lean)
sum the resulting geometric series by forward differences.

The [nonnegative orders](MandelbrotArea/RadialSumRotationPositive.lean)
are simpler. For $j\ge0$,
$$
 K_{p,d}(X^j)=\frac{\pi}{j+1}
 \sum_{1\le k\le 2(j+1)/(pd)}
   dk\,|C_{p,j+1,dk}|^2 ,
 \qquad G_n(X^j)=0\quad(n>2(j+1)).
$$
For a single formula that also handles $X^{-1}$,
[center the rotation average](MandelbrotArea/RadialSumRotationCentering.lean)
by subtracting from $K_{p,d}$ the same average with $\rho$
uniform on the full circle. Write $\widetilde G_n$ for $G_n$ with
this subtraction made before summing. It preserves every displayed
moment and the mass on the positive ray. For $X^{-1}$ the integrand
is independent of $\rho$ and the centered value is zero. Now
[all_moments, rational_moment and selected_unweighted](MandelbrotArea/RadialSumRotationLaurent.lean)
give
$$
 \sum_n\widetilde G_n(X^m)\in\pi\mathbb Q\quad(m\in\mathbb Z),
 \qquad
 -\frac{30}{\pi^2}\sum_n\widetilde G_n(I)=\sum_{|w|=1} R(w).
$$
Each Laurent moment has a finite expression. The positive-axis
indicator $I$ is discontinuous on the support, and no limit rule
here evaluates the last sum from those moments.

### What the full Laurent data miss at prime orders

`TracePair.Deform` extends the same centered tests by replacing
$w$ with $a^p w$ and $\rho w$ with $\rho v^p a^p w$ in each period
$p$, including the velocity factor in the first argument.
Write $\widetilde G_n(F;a,v)$ for this version, with $0<|a|\le1$
and $|v|=1$. The [Laurent evaluation](MandelbrotArea/RadialSumDeformLaurent.lean)
now holds as an identity of functions
$$
 \sum_n \widetilde G_n(X^m;a,v)=\pi D_m(|a|^2\bar v),
 \qquad D_m\in\mathbb Q(s),\quad m\in\mathbb Z .
$$
Each $D_m$ is analytic on $0<|s|<4$.
For negative orders below $-1$, [inverse_evaluation](MandelbrotArea/RadialSumDeformEvaluation.lean)
replaces $4^{-n}$ in the forward differences with $(s/4)^n$
and multiplies each polar term of frequency $k<0$ by $s^k$.
[Rationality](MandelbrotArea/RadialSumDeformRational.lean)
follows term by term. The
[nonnegative orders](MandelbrotArea/RadialSumDeformPositive.lean)
give polynomials by inserting $s^{pdk}$ into the finite sum above.

The positive ray responds differently. Put
$$
 A_p(s)=\pi\sum_{U:p(U)=p}\sum_{k\ge1}
  k\,|[w^k]g_U(w)|^2 s^{pk},\qquad A(s)=\sum_p A_p(s).
$$
These functions are [continuous on the closed disk and analytic
inside](MandelbrotArea/RadialSumDeformRadius.lean), with $A_p(1)=A_p$
and $A(1)=|H|$. The [rotational selector](MandelbrotArea/RadialSumDeformMean.lean)
gives $\widetilde G_n(I;a,v)=\mathbf1_{v^n=1}\widetilde G_n(I;a,1)$.
If $r_p$ denotes the order of $v^p$ and the coefficient is zero
for infinite order, [axis_evaluation](MandelbrotArea/RadialSumDeformArea.lean)
gives
$$
 \sum_n\widetilde G_n(I;a,v)=\frac{\pi^2}{15}
 \sum_p \mathbf1_{(p,r_p)=1}
 \frac{\mu_{\rm ar}(r_p)}{r_p^2}\,A_p(|a|^2).
$$
Indeed the [Möbius factorization](MandelbrotArea/RadialSumDeformFilter.lean)
reduces $\sum_{r_p\mid d} B(p,d)/d$ to the Euler product at $pr_p$.

For $q$ prime, take $v$ of order $q$. The coefficient is $1$
if $q\mid p$ and $-1/q^2$ otherwise. Since
$|A_p(s)|\le A_p |s|^p$ on the closed disk,
[prime_error](MandelbrotArea/RadialSumDeformPrime.lean) bounds
the effect of the exceptional periods after multiplication by $q^2$
by $(q^2+1)|s|^q |H|$. Take $a_q=q^{-2/q}$ and define
$$
 T_q(F)=\frac{30q^2}{\pi^2}\sum_{q\mid n}
            \widetilde G_n(F;a_q,1).
$$
The [explicit path](MandelbrotArea/RadialSumDeformPath.lean) gives
$|T_q(I)+2A(q^{-4/q})|\le 2(q^{-2}+q^{-4})|H|$.
For $0<j<q$, the power trace gives
$C(1,q,j)+C(q,1,j)=0$. Thus their squared magnitudes cancel
in the $n=q$ projection, and every larger multiple of $q$
already exceeds $2j$. Combining this with the prime cancellation
for inverse orders, [full_gap](MandelbrotArea/RadialSumDeformGap.lean)
and [axis_limit](MandelbrotArea/RadialSumDeformNull.lean) prove
$$
 \boxed{\displaystyle
 T_q(X^m)=0\quad(-q\le m\le q-2),\qquad
 \lim_{q\to\infty,\ q\ {\rm prime}}T_q(I)=\sum_{|w|=1}R(w)\ne0.}
$$
Even [$q$-dependent linear combinations](MandelbrotArea/RadialSumDeformGap.lean) of these exact Laurent
responses miss the entire limit. This rules out that range of
orders for this filter. To evaluate the limit by moments one
would need information beyond that range, or a different test.
A finite evaluation of the axis limit remains open.

### The first nonzero positive moments of the prime filter

For every odd prime $q$, the first positive mode beyond the gap
is nonzero. The [first response](MandelbrotArea/RadialSumDeformEdge.lean)
and [scaled_eq and scaled_error](MandelbrotArea/RadialSumDeformEdgeRate.lean)
give
$$
 \boxed{\displaystyle
 \frac{\pi}{30} q^3 4^q T_q(X^{q-1})
   = -1+\frac{1+(1/2-2^{1-q})/q^2}{q^2+1}.}
$$
The correction to $-1$ lies strictly between $0$ and $q^{-2}$.

The [fixed-point index formula](MandelbrotArea/PeriodicIndex.lean)
gives a second cancellation. Define
$H_{q,k,m}=\sum_{p\mid q} C(p,qk/p,m)$ using the chart power
coefficients below. For every $m,q>0$,
[index_moments](MandelbrotArea/RadialSumDeformIndex.lean) gives
$$
 \sum_{k\ge1} k H_{q,k,m}=0.
$$
Indeed at $|c|=6$ the series in inverse powers of each multiplier
converges absolutely and uniformly. Sum over the fixed points of
$f_c^q$ and take the coefficient at $c^{-m}$. The terms with
$qk>2m$ vanish. Thus $H_{q,1,m}=-2H_{q,2,m}$ if $2m<3q$.

For $q<m<3q/2$, let $H=H_{q,1,m}$,
$A=C(1,2q,m)$, and $D=C(2,q,m)$. These admit the
[finite evaluations](MandelbrotArea/RadialSumDeformTrace.lean)
$$
 H=\frac{m}{(-2)^{q-1}}U_{m-q,q-1},\qquad
 A=(-1)^m 4^{-q}\binom m{2q-m},\qquad
 D=(-1)^{m+q}4^{-q}\binom mq,
$$
where the polynomial $U$ is given in the Laurent diagonal
section below. The only other contributing traces are
$C(q,2,m)=-H/2-A$ and $C(2q,1,m)=H/2-D$.
Combining them, [excess and finite_response](MandelbrotArea/RadialSumDeformExcess.lean)
give
$$
 T_q(X^{m-1})=\frac{30q^2 c(q)}{\pi m}
  \left[\frac{H^2}{q^4}
   +\frac{H^2/2+H(6A/5-4D/5)}{q^8}\right].
$$
The [pole numerator](MandelbrotArea/RadialSumDeformNumerator.lean)
satisfies $N_r(1)=(-1)^{r-1}$ for every $r\ge1$ in the notation of the
Laurent diagonal section below. This follows by reducing the recurrence
for the cleared numerator modulo $1-t$, since $A_1(t)=t^2$.
Consequently the [leading term](MandelbrotArea/RadialSumDeformModel.lean)
of $U_{r,q-1}$ is $(-1)^r q^{r-1}/(2r!)$ for each fixed $r>0$.
For all $r\ge0$ the [fixed offset limit](MandelbrotArea/RadialSumDeformBand.lean) is
$$
 \lim_{q\to\infty,\ q\ {\rm prime}}
 \frac{\pi q^3 4^q}{30q^{2r}}T_q(X^{q+r-1})
   =\begin{cases}-1&r=0,\\1/(r!)^2&r>0.\end{cases}
$$
These are finite evaluations beyond the growing zero range.
They do not yet determine the response to $I$.

### A closed form for the exterior Cauchy transform limit

The preceding coefficient limits can be summed without a formal
interchange. Write $S_{q,r}$ for the scaled response on the left
in the fixed offset limit. For odd primes $q$ the estimates
[uniform_bound](MandelbrotArea/RadialSumDeformMajorant.lean) and
[upper_tail](MandelbrotArea/RadialSumDeformCoarse.lean) give
$$
 |S_{q,r}|\le\begin{cases}
 (2^{25})^r/(r-1)! & 0<2r<q,\\
 (16^9\,4^5/q^2)^r & 2r\ge q.
 \end{cases}
$$
The first bound comes from the degree of the cleared numerator and
a factorial estimate on its convolution with a binomial series.
The second uses absolute values of chart traces. Together they
give [generating_limit](MandelbrotArea/RadialSumDeformTail.lean) for
every complex $z$. The series also sums to a single geometric test.
This requires absolute convergence across both chart coefficients and
return times, as shown in
[absolutely](MandelbrotArea/RadialSumDeformSeriesBound.lean) and
[geometric_test](MandelbrotArea/RadialSumDeformGeometric.lean).
The result [resolvent_limit](MandelbrotArea/RadialSumDeformGeometric.lean) is
$$
 \boxed{\displaystyle
 \lim_{q\to\infty,\ q\ {\rm prime}}\frac{\pi}{30}q^3 4^q
 T_q\!\left(\frac{X^{q-1}}{1-zX/q^2}\right)
  ={}_0F_1(\,;1;z)-2.}
$$
Here [bessel_formula](MandelbrotArea/RadialSumDeformHypergeometric.lean)
identifies the Mathlib function `Complex.regularizedHGFun 0 {1} z`
with $\sum_{r\ge0} z^r/(r!)^2$.

For $z\ne0$, put $b_q=q^2/z$ and $\Theta_q(b)=T_q((b-X)^{-1})$.
Lower powers in the geometric expansion vanish by the moment gap.
Consequently [transform_identity and exterior_limit](MandelbrotArea/RadialSumDeformCauchy.lean)
give the same closed form for
$$
 \lim_{q\to\infty,\ q\ {\rm prime}}
 \frac{\pi}{30}q^3(4b_q)^q\Theta_q(b_q).
$$
The evaluation is for centers tending to infinity. It does not
determine the jump on the positive real axis needed to recover
the unweighted area sum.

### A closed form at the first nonzero inverse order

The inner expansion of the Cauchy transform involves the reciprocal
multipliers. In `TracePair.Forward` let $n>0$ and let
$\lambda_z(c)$ be the multiplier of $f_c^n$ at the moving branch
from $z$ with $z^{2^n-1}=1$. For $k\ge0$,
[reciprocal_trace](MandelbrotArea/RadialSumForwardReciprocal.lean) proves
$$
 \boxed{\displaystyle
 [c^n]\sum_z\lambda_z(c)^{-k}
   =2^{-nk}\left((2k+2)^n-(k+2)^n\right).}
$$
The coefficients in orders $1$ through $n-1$ vanish by the binary
gap below. This fills in its first missing coefficient for every
power. In particular, for $k>0$ define
$S_j(n,nk)=\sum_{p\mid n}R_j(p,nk/p)$. By
[short_coeff, short_wall and row_wall](MandelbrotArea/RadialSumForwardShort.lean),
$$
 S_{n-1}(n,nk)=\frac{(2k+2)^n-(k+2)^n}{k\,2^{nk}}.
$$
For prime $n$ this gives the exact row $R_{n-1}(n,k)$ on subtracting
$2^{-nk}\binom{nk+2n-1}{n-1}$. The formulas concern the first
inverse order beyond the cancellation range. Summing the full
response to $I$ remains open.

The proof starts with *positive* multiplier powers. For a
nonnegative integer $p$ define the weighted transfer operator by
$$
 (L_p h)(y)=\sum_{w^2=y-c}(2w)^p h(w)
$$
counting both roots with multiplicity. On $X^m$ its value is zero
for $m+p$ odd, and $2^{p+1}(X-c)^{(p+m)/2}$ otherwise. It therefore
preserves polynomials of degree below $2^n$ for $p<2^n$. For a
regular parameter, [trace_eq](MandelbrotArea/RadialSumForwardTrace.lean)
evaluates the trace on this space as
$$
 \mathrm{tr}\,L_p^n
   =\sum_{z:f_c^n(z)=z}\frac{\lambda_z^{p+1}}{\lambda_z-1}.
$$
Indeed the [Lagrange basis](MandelbrotArea/RadialSumForwardLagrange.lean)
at the fixed points has value $-1/(\lambda_z-1)$ at every
other preimage of $z$ under $f_c^n$. The extra term involving
$L_p^n1$ disappears by its degree bound. Taking the difference
of successive traces gives the sum of $\lambda_z^p$.

In the trace coefficient at $c^n$, the only possible initial
monomial is $X^{p-2}$. In a surviving closed sequence of
monomials, each exponent $m$ is at most $p-2$ and
$p+m$ is even. A step to exponent $i$ contributes degree
$(p+m)/2-i$ in $c$. The sum around the sequence is
$\sum (p-m)/2$, which can equal $n$ only at constant exponent
$p-2$. [Edge and off_order](MandelbrotArea/RadialSumForwardWeight.lean)
formalize this argument. For $1\le p<2^n$ the trace coefficient
is $[2^{p+1}(1-p)]^n$.

The [small fixed point](MandelbrotArea/RadialSumForwardBranches.lean)
contributes $2^n$ for $p=1$ and zero for larger powers in degree $n$.
After removing it and dividing the multipliers by $2^n$,
[scaled](MandelbrotArea/RadialSumForwardPower.lean) gives
$(2-2p)^n-(2-p)^n$ for $0\le p<2^n$. Each normalized multiplier
equals $1$ at $c=0$. Hence the coefficient of its $p$th power
at $c^n$ is polynomial of degree at most $n$ in $p$.
[Finite differences](MandelbrotArea/RadialSumForwardDifference.lean)
extend the evaluation to $p=-k$.

### The sharp support of every inverse response

The original factorial cutoff can be replaced throughout by
$(j+1)^2$. The improvement uses all pairs of divisors.
For the coefficient $C_{j,n}(k)$ of the inverse response let
$H_r=\mu_{\rm ar}(n/r)S_j(r,nk)$. Then
[autocorrelation](MandelbrotArea/RadialSumForwardAutocorrelation.lean)
proves
$$
 C_{j,n}(k)=\sum_{\substack{r,s\mid n\\n\mid rs}} H_r\overline{H_s}.
$$
To see the divisibility constraint, expand each $R_j$ by Möbius
inversion. For fixed $r,s\mid n$, the coefficient of
$S_j(r,nk)\overline{S_j(s,nk)}$ is
$$
 \mu_{\rm ar}(n/r)\mu_{\rm ar}(n/s)
   \sum_{\substack{d\mid n/r\\(d,s)=1}}\mu_{\rm ar}(d).
$$
If the prefactor is nonzero, $n/r$ is squarefree. The inner sum
is one precisely for $n/r\mid s$ and is zero otherwise.
See [pair_weight and pair_sum](MandelbrotArea/RadialSumForwardMobius.lean).

For $k>0$ the binary gap forces $r,s\le j+1$. Hence
[sharp_support and evaluation](MandelbrotArea/RadialSumForwardSupport.lean)
give
$$
 \widetilde G_n(X^{-j-2};a,v)=0\qquad(n>(j+1)^2).
$$
This threshold is attained for every squarefree $m=j+1>1$.
Only $r=s=m$ survives at $n=m^2$. Put
$Z(m,k)=((2k+2)^m-(k+2)^m)/(k\,2^{mk})$ for $k>0$.
For every $0<|a|\le1$,
[extreme_sum and strict_negative](MandelbrotArea/RadialSumForwardSharp.lean)
give the strictly negative value
$$
 \Re \widetilde G_{m^2}(X^{-m-1};a,1)=
 -\frac{\pi c(m^2)}m
 \sum_{k\ge1}|a|^{2m^2k} k\, Z(m,mk)^2 <0.
$$
The sum on the right is also covered by the finite forward difference
rule given earlier.

### The inner coefficient at the prime threshold

For a prime $q$, all $k,d>0$ and $j+1<2q$, the
[prime_link and doublet](MandelbrotArea/RadialSumForwardPrime.lean)
identities restrict the active pairs $(r,s)$ in $C_{j,qd}(k)$ to
$(q,q),(q,d),(d,q)$. Indeed $q\mid rs$, so at least one index
is $q$. The other is a multiple of $d$ dividing $qd$.

Put $B_q=\binom{3q-1}{q-1}$ and $Z_q=Z(q,1)=2^q-(3/2)^q$.
The [first pair](MandelbrotArea/RadialSumForwardHead.lean)
is
$$
 C_{q-1,q}(1)=Z_q^2-2\left(1-(3/4)^q\right)B_q.
$$
The remaining pairs with $dk>1$ satisfy
[remainder_bound](MandelbrotArea/RadialSumForwardRemainder.lean)
$$
 |C_{q-1,qd}(k)|\le 2^d(20 q)6^q.
$$
This uses $0<Z(q,dk)\le(3/2)^q$ and the chart estimate
$|S_{q-1}(d,qdk)|\le 2^d(5q)4^q$.
At the prime radius the factor $q^{-4dk}$ makes the remainder
summable. The [polar contribution](MandelbrotArea/RadialSumForwardPolar.lean)
appears only at $d=1$.
[Exact_response](MandelbrotArea/RadialSumForwardResponse.lean) gives
$$
 T_q(X^{-q-1})=-\frac{30q}\pi\left[
 c(q)\left(4^q q^4+q^{-4} C_{q-1,q}(1)\right)+E_q\right],
 \qquad |E_q|\le 40q^2 6^q.
$$
Since $B_{q+1}\ge(25/4)B_q$ for $q\ge10$ by
[growth_step](MandelbrotArea/RadialSumForwardChoose.lean), the
[inner_limit](MandelbrotArea/RadialSumForwardLimit.lean) is
$$
 \boxed{\displaystyle
 \lim_{q\to\infty,\ q\ {\rm prime}}
 \frac{\pi q^3}{60 B_q}\,T_q(X^{-q-1})=1.}
$$
Thus the first nonzero coefficients beyond both ends of the Laurent
gap are evaluated asymptotically. The jump of the Cauchy transform
between these expansions still needs to be determined.

### What the Cauchy transform detects at the origin

For all primes $q$ the transform above has an absolutely
convergent expansion
$$
 -\Theta_q(b)=\sum_{m\ge q} b^m T_q(X^{-m-1})
 \qquad (|b|<1/256).
$$
[Annulus](MandelbrotArea/RadialSumInnerRadius.lean) shows
$|X|^{-1}\le256$ at all sampled points. The smallest uniform
chart bound used here is $|g_U|\ge1/16$ for period one.
[Circles, rotations and channel_series](MandelbrotArea/RadialSumInnerAverage.lean)
justify both angular integrations. For the infinite sum across
periods, the positive Fourier terms in
[combined_bound](MandelbrotArea/RadialSumInnerEnergy.lean)
use the short autocorrelations and $n\le m^2$. The negative ones
use only the [main polar term](MandelbrotArea/RadialSumInnerPolar.lean).
The resulting [absolute estimate](MandelbrotArea/RadialSumInnerBounds.lean)
is
$$
 \sum_{q\mid n}|\widetilde G_n(X^{-m-1};a_q,1)|
 \le104\pi m^8\,256^m.
$$
[Absolutely and series_offset](MandelbrotArea/RadialSumInnerSeries.lean)
then give the expansion.
[Vanish](MandelbrotArea/RadialSumInnerTail.lean) proves
$q^d\Theta_q(b_q)\to0$ for every fixed nonnegative integer $d$,
uniformly for $|b_q|\le r<1/256$.

A more precise scale is accessible close to zero.
[Normalized_limit](MandelbrotArea/RadialSumInnerLimit.lean)
proves for every sequence with $0<|b_q|\le C(3/128)^q$ eventually
$$
 \boxed{\displaystyle
  \lim_{q\to\infty,\ q\ {\rm prime}}
   \frac{-\pi q^3 \Theta_q(b_q)}{60 B_q b_q^q}=1.}
$$
Indeed after the first surviving term the normalized remainder is
bounded by $104\cdot65536\, Cq^{13}6^q/B_q$, which tends to zero.
The origin and exterior expansions give no evaluation yet at the
positive-ray discontinuity.

### A binomial trace across a full band of inverse orders

The previous single inverse coefficient admits an extension to
all $n\le m<2n$ with $3m<2^n$. The following identities use
positive integer transfer sums in `TracePair.Transfer`.
For a cyclic sequence $i_1,\ldots,i_n$ of positive integers with
$i_{n+1}=i_1$, consider
$$
  F_k(n,m)=
   \sum_{\substack{\sum i_\nu=m\\ i_\nu\le2i_{\nu+1}}}
   \prod_{\nu=1}^n
   \binom{k+2i_{\nu+1}-1}{2i_{\nu+1}-i_\nu}
   \qquad(k\ge1).
$$
[Walk](MandelbrotArea/RadialSumTransferWalk.lean) implements this
by recursion, with `trace k n m` indexing $F_{k+1}$.
[Short_formula](MandelbrotArea/RadialSumTransferDifference.lean)
gives, for every $k\ge1$,
$$
 S_{m-1}(n,nk)=
 \frac{m}{nk\,2^{nk}}\left(2^n F_k(n,m)-F_{k+1}(n,m)\right).
$$
The first trace has a closed form. Put
$D(n,m)=\binom{2m-n-1}{m-n}$. Then
[first_band](MandelbrotArea/RadialSumTransferCatalan.lean)
and [trace_bound](MandelbrotArea/RadialSumTransferWalk.lean) give
$$
 m F_1(n,m)=2^n nD(n,m),\qquad
 0\le m F_{k+1}(n,m)\le(k+2)^n nD(n,m)2^{k(m-n)}.
$$

Each edge $i\to j$ has degree $2j-i$ in $k$ and carries the
coefficient of that order in $c$. The closed paths have total degree
$m$. At $k=-p$ with $2m\le p<2^n$, the
[corresponding matrix entries](MandelbrotArea/RadialSumTransferEntry.lean)
are exactly the normalized polynomial transfer entries on the
monomials of degree $p-2i$.
[Diagonal_coeff](MandelbrotArea/RadialSumTransferDiagonal.lean)
sums them. The attracting point contributes zero at this order
by [local_vanish](MandelbrotArea/RadialSumTransferIndex.lean).
Writing $\lambda_z$ for the continuing repelling multipliers,
[inverse_index](MandelbrotArea/RadialSumTransferInterpolation.lean)
extends the identity from $m+1$ consecutive values of $p$ to give
$$
 2^n F_k(n,m)=[c^m]\sum_z
   \left(\frac{2^n}{\lambda_z}\right)^k
   \frac{\lambda_z}{\lambda_z-1}.
$$
Taking adjacent differences proves the short trace formula. At $k=1$
the [fixed point index](MandelbrotArea/RadialSumTransferAttracting.lean)
reduces $F_1(n,m)$ to $[c^m](1-\sqrt{1-4c})^n$ because $m<2n$.
Lagrange inversion supplies the binomial. The bound for all higher
traces follows by comparing consecutive exponents edge by edge.
It makes the error in $S_{m-1}(n,n)$ relative to $2^n D(n,m)$
at most $(3/4)^n2^{m-n}$.

### A closed exponential limit at $b=z/q$

The first full band gives a larger scale for the interior
Cauchy transform. For fixed $z\ne0$,
[inner_limit](MandelbrotArea/RadialSumBandExponential.lean)
proves
$$
 \boxed{\displaystyle
 \lim_{q\to\infty,\ q\ {\rm prime}}
 \frac{-\pi q^3\,\Theta_q(z/q)}
      {60 B_q (z/q)^q}
   =\exp(9z/2).}
$$
The removable form
[exponential_limit](MandelbrotArea/RadialSumBandExponential.lean)
works at $z=0$ as well.

Here is the error control. Assume $q\ge5$ is prime and $4r\le q$.
Write $m=q+r$, $D=D(q,m)$ and $A=\binom{3q+2r-1}{q+r-1}$.
[Main_short and high_bound](MandelbrotArea/RadialSumBandCoefficients.lean)
show
$$
 0\le2^q D-S_{m-1}(q,q)\le(3/2)^q2^rD,\qquad
 |S_{m-1}(q,qk)|\le(3/2)^q2^rD \quad(k\ge2).
$$
The polar term is explicit in
[polar_eq](MandelbrotArea/RadialSumBandPolar.lean).
[Pair_error](MandelbrotArea/RadialSumBandHead.lean)
bounds $|C_{m-1,q}(1)+2DA|$ by $3\cdot6^q8^rD$.
[All remaining pairs](MandelbrotArea/RadialSumBandPairs.lean)
satisfy $|C_{m-1,qd}(k)|\le 2^d(20m)6^q8^rD$ for $dk>1$.

With $U_{q,r}=\pi q^3 T_q(X^{-q-r-1})/(60B_q q^r)$,
[normalized_error](MandelbrotArea/RadialSumBandSum.lean) gives
$$
 \left| U_{q,r}-\frac q{q+r} c(q)\frac A{B_q}\frac D{q^r} \right|
 \le\frac{405}2\frac{q^{11}6^q}{B_q}\,8^r\frac D{q^r}.
$$
For fixed $r$ the ratios
[$A/B_q$](MandelbrotArea/RadialSumBandRatio.lean)
and [$D/q^r$](MandelbrotArea/RadialSumBandBinomial.lean)
converge to $(9/2)^r$ and $1/r!$. In the window they are bounded
by $6^r$ and $2^r/r!$. Outside it, the
[coarser estimate](MandelbrotArea/RadialSumBandTail.lean)
$|U_{q,r}|\le52(16^{13}256^5/q)^r$ suffices for dominated
convergence. This identifies the interior scaling law directly.
Its evaluation point still tends to zero. Computing the integrated
discontinuity along the positive ray remains necessary.

### The full disk up to the first positive product

There is a useful estimate for **all** offsets. Drop the restriction
$m<2n$ and assume $3m<2^n$, $n,m\ge1$.
[Trace_step](MandelbrotArea/RadialSumDiskOrder.lean)
gives $F_{k+1}(n,m)\le2^nF_k(n,m)$ term by term in the
normalized transfer matrix comparison.
[Local_sum](MandelbrotArea/RadialSumDiskLocal.lean)
retains every power of the small multiplier.
With $P_i=2^i\binom{2m-i}{m}$ for $i\le m$ and zero thereafter,
[trace_stair and trace_central](MandelbrotArea/RadialSumDiskCentral.lean)
give the finite formula
$$
 F_1(n,m)=\sum_{j=1}^m(P_{nj}-P_{nj+1})
   \le\binom{2m}m.
$$
Here the $P_i$ decrease because their differences equal coefficients
of powers of $1-\sqrt{1-4c}$. Thus
$|S_{m-1}(n,nk)|\le m4^m$.
For $2^n\le3m$ the old chart bound instead gives $15m^24^m$.

Put $\nu_q=16/a_q^2$. The
[autocorrelation](MandelbrotArea/RadialSumDiskEnergy.lean)
and [polar estimate](MandelbrotArea/RadialSumDiskBoundary.lean)
give the [sharper absolute bound](MandelbrotArea/RadialSumDiskBounds.lean)
$$
 \sum_{q\mid n}|\widetilde G_n(X^{-m-1};a_q,1)|
 \le904\pi m^{10}\nu_q^m.
$$
The [Cauchy expansion](MandelbrotArea/RadialSumDiskSeries.lean)
holds for $|b|\nu_q<1$. For every integer $d\ge0$, every
$|w|\ge1$ and $|w b_q|\le R<1/16$, [decay](MandelbrotArea/RadialSumDiskLimit.lean)
proves
$$
 \lim_{q\to\infty,\ q\ {\rm prime}} w^q q^d\Theta_q(b_q)=0 .
$$
This reaches the exact obstruction for the pointwise geometric method.
[Product_min, attained, minimum_limit and obstruction](MandelbrotArea/RadialSumDiskMinimum.lean)
prove that the smallest sampled modulus is
$[a_q(2-a_q)/4]^2$, realized on the positive ray at the main
chart with both angles zero. This tends to $1/16$ from below.
At any $|b|$ at least this large the inverse geometric expansion
already fails to converge at that sampled point.
Other methods of continuation could still reach the unknown jump.

### A balanced hypergeometric expression at fixed arguments

The binomial part has an exact finite special function expression. Put
$$
 H_q(b)={}_4F_3\!\left(
 \begin{matrix}q/2,(q+1)/2,3q/2,(3q+1)/2\\ q,q+1,2q+1\end{matrix};16 b\right).
$$
[Model](MandelbrotArea/RadialSumHyperModel.lean) uses mathlib's
regularized function divided by its value at zero.
[Representation](MandelbrotArea/RadialSumHyperCoefficient.lean)
computes
$$
 H_q(b)=\sum_{r\ge0}\frac q{q+r}
   \frac{\binom{3q+2r-1}{q+r-1}}{B_q}
   \binom{q+2r-1}{r}\, b^r
$$
where the defining series converges.

For any sequence $0<|b_q|\le1/1024$ eventually, the
[transform_limit](MandelbrotArea/RadialSumHyperLimit.lean)
is an absolute error statement
$$
 \boxed{\displaystyle
  \frac{-\pi q^3 \Theta_q(b_q)}{60 B_q\,b_q^q}
      - c(q)H_q(b_q)\ \longrightarrow\ 0.}
$$
The removable version `Hyper.approximation` allows $b_q=0$.
The [near orders](MandelbrotArea/RadialSumHyperNear.lean)
use $D\le(49/48)^q(49^2/48)^r$, so their summed error is
$O(q^{11}(49/8)^q/B_q)$. For $4r>q$ the
[far orders](MandelbrotArea/RadialSumHyperFar.lean) use
$\nu_q\le65/4$ eventually and the sharper disk estimate.
The absolute error estimate concerns the stated range. A relative
estimate below reaches every fixed positive argument below $1/16$.

### Finite evaluation at the first singular argument of the model

At $16b=1$ the defining hypergeometric series still converges. For
every positive integer $q$ set
$$
 d_{q,j}=[u^j](1-u)^{q+1}(1+u)^{3q-1},\qquad
 h_{q,j}=
 \begin{cases}
   1/2 &j=q,\\[2pt]
   -\sin(\pi(j-q)/2)/(\pi(j-q)) &j\ne q.
 \end{cases}
$$
[Endpoint.finite](MandelbrotArea/RadialSumEndFinite.lean)
proves the following elementary evaluation with just $4q+1$ terms.
$$
 \boxed{\displaystyle H_q(1/16)=\frac{4^q}{B_q}
     \sum_{j=0}^{4q}d_{q,j}\,h_{q,j}.}
$$
Thus the model endpoint is a rational linear combination of
$1$ and $1/\pi$.

The proof uses $W(t)=1-\sqrt{1-t}$ and $J(t)=1+\sqrt{1-t}$.
[Branch coefficients](MandelbrotArea/RadialSumEndCoeff.lean)
from Lagrange inversion give the two binomial factors. The
[Parseval identity](MandelbrotArea/RadialSumEndParseval.lean)
uses $W(t)J(t)=t$ and gives the $B_q b^q H_q(b)$ series at
$b=x^2/16$, $0<x<1$, as the circular average at $|t|=x$ of
$$
 G_q(t)= -\frac{t}{2\sqrt{1-t}}W(t)^{q-1}
      \overline{(W(t)^{-q}-1)}.
$$
Subtracting $1$ inside the conjugate has zero effect on the average.
It [removes the unbounded factor](MandelbrotArea/RadialSumEndControl.lean)
near the cusp. [Dominated convergence](MandelbrotArea/RadialSumEndAverage.lean)
and [positivity of the coefficients](MandelbrotArea/RadialSumEndAbel.lean)
yield the endpoint equality. On $t=e^{i\theta}$ for $0<\theta<2\pi$,
the [arc](MandelbrotArea/RadialSumEndPath.lean)
$u=-\sqrt{1-t}+i e^{i\theta/2}$ runs from $i$ to $-i$, with
$W(t)=(1+u)^2/(2u)$ and $1/\overline{W(t)}=(1-u^2)/2$.
Consequently [the differential](MandelbrotArea/RadialSumEndSpeed.lean) is
$$
  i G_q(t)\,d\theta=
     \frac{(1-u)^{q+1}(1+u)^{3q-1}}{4^q u^{q+1}}\,du+
     \frac{d(W(t)^q)}q .
$$
The [finite primitive](MandelbrotArea/RadialSumEndLaurent.lean)
uses $\log(-u)$ for $j=q$. The endpoint terms from $W(t)^q$ cancel.
This evaluates the hypergeometric model alone. The discrepancy
between that model and the full Cauchy transform at the discontinuity
is still unknown, as is the unweighted radial sum.

### The actual transform up to a shrinking distance from the cusp

Put $w_q=\lfloor q^{1/4}\rfloor$, $\nu_q=16/a_q^2$ and
$\rho_q=\nu_q^{-1}e^{-56/w_q}$. In `TracePair.Compare`,
[domain_limit](MandelbrotArea/RadialSumCompareRadius.lean)
proves $\rho_q\to1/16$. For **every** sequence $0<b_q\le\rho_q$
eventually, [transform_limit and approaching](MandelbrotArea/RadialSumCompareAverage.lean)
prove
$$
 \boxed{\displaystyle
 \frac{-\pi q^3\Theta_q(b_q)}
      {60B_q b_q^q H_q(b_q)}\ \longrightarrow\ 1
 \qquad(q\to\infty\text{ through primes}).}
$$
In particular `fixed_limit` covers all $0<b<1/16$.
For complex $|b_q|\le\rho_q$ the error of the removable normalized
transform against $c(q)H_q(b_q)$, divided by $H_q(|b_q|)$,
tends to zero by `relative`.

The key improvement comes from retaining the dependence of each
transfer edge on its destination $j$. The factor in the second trace
relative to twice the first, after telescoping along the walk, is
$1-1/(2(j+1))$. For any $a>0$ this is at most
$\exp((j+1)/(2a^2)-1/a)$. Taking $a=(m+q)/q$ gives
[trace_bound](MandelbrotArea/RadialSumCompareWalk.lean)
$$
 F_2(q,m)\le 2^q e^{-q^2/(4m)} F_1(q,m),\qquad q\le m.
$$
For $P_i=2^i\binom{2m-i}{m}$ and $P'_i=2^{-i}\binom{2m+i}{m}$,
the [lower](MandelbrotArea/RadialSumCompareStair.lean)
and [upper](MandelbrotArea/RadialSumCompareRise.lean) staircases satisfy
$$
 P_q\le P_0 e^{-q(q-1)/(4m)},\qquad
 P_0\le P'_q e^{q(q+1)/(4m)-q^3/(18m^2)}.
$$
The extra cubic term produces an
[exponential gap](MandelbrotArea/RadialSumCompareDiscount.lean)
in the [nonleading channels](MandelbrotArea/RadialSumCompareShort.lean)
and the [polar terms](MandelbrotArea/RadialSumComparePolar.lean).

More precisely, let $C_{q,r}$ be the coefficient of $b^r$ in $H_q$,
$m=q+r$, $q\ge5$ prime, $3m<2^q$ and $m\le Lq$.
[Relative_bound](MandelbrotArea/RadialSumCompareCoefficient.lean)
gives
$$
 \left|\frac{\pi q^3 T_q(X^{-m-1})}{60B_q}-c(q)C_{q,r}\right|
 \le 2500\, q^{4L+4}m^{12}e^{-q^3/(18m^2)} C_{q,r}.
$$
The loss $q^{4L}$ includes the negative frequencies from the main chart.
[Widening](MandelbrotArea/RadialSumCompareWidth.lean) shows that the
coefficient of $C_{q,r}$ on the right tends to zero uniformly with
$L=2w_q$. For $r>w_q q$, the
[far estimates](MandelbrotArea/RadialSumCompareFar.lean)
bound the summands including $b_q^r$ by $(452\cdot2^{10}+1)/r^5$.
Finally [mass_one](MandelbrotArea/RadialSumCompareMass.lean)
gives $H_q(|b_q|)\ge1$, so the comparison survives summation.
The estimate concerns the inner side of the cusp. A calculation
of the positive-ray discontinuity remains necessary for the area.

### A finite elementary rate for the full transform on the inner interval

For $0<s<1$ put
$$
 b(s)=\frac{1-s^2}{(4-s^2)^2},\qquad
 \lambda(s)=\frac{(2+s)(1-s)}{(2-s)(1+s)}.
$$
The [actual_rate and actual_log_rate](MandelbrotArea/RadialSumSaddleTransform.lean)
theorems in `TracePair.Saddle` give
$$
 \boxed{\displaystyle
 \lim_{q\to\infty,\ q\ {\rm prime}}
     |\Theta_q(b(s))|^{1/q}=\lambda(s).}
$$
The argument uses binomial maxima and avoids a saddle point expansion.
For $m=q+r$ set $A=\binom{2m+q-1}{m-1}$,
$D=\binom{2m-q-1}{m-q}$ and
$P(x,n,m)=\binom{n}{m}x^{n-m}/(1+x)^n$.
The [exact factorization](MandelbrotArea/RadialSumSaddleScale.lean) is
$$
 \frac q m A D\, b(s)^m =
 \frac{qm}{(2m+q)(2m-q)}
 \lambda(s)^q P(1+s,2m+q,m) P(1-s,2m-q,m).
$$
The two probabilities are [simultaneously maximal](MandelbrotArea/RadialSumSaddleBounds.lean)
in their respective distributions at $m=\lfloor q/s\rfloor$.
Since each distribution has at most $4m$ entries, [lower and upper](MandelbrotArea/RadialSumSaddleMass.lean)
prove for any $L$ with $(16b)^L\le\lambda$
$$
 \left(\frac{s}{4q}\right)^4\lambda^q
 \le B_q b^q H_q(b)
 \le q\left(L+\frac1{1-16b}\right)\lambda^q.
$$
Taking logarithms and applying the relative comparison establishes
the rate. It gives exponential behavior up to the inner end of the
unknown jump. The area requires evaluating the jump itself.

### The first singularity of the full transform

The first sampled point gives the exact convergence threshold,
even after all angular averages and Möbius cancellations. For every
prime $q$ set $a=a_q$, $f=a(2-a)/4$ and $b_0=f^2$.
[Series and summable_iff](MandelbrotArea/RadialSumCuspSeries.lean)
and [blowup](MandelbrotArea/RadialSumCuspBlowup.lean) in `TracePair.Cusp`
prove
$$
 \boxed{\begin{aligned}
 -\Theta_q(b)&=\sum_{m\ge0} b^m T_q(X^{-m-1}) &&(|b|<b_0),\\
 \sum_{m\ge0}|b^m T_q(X^{-m-1})|&<\infty \quad\Longleftrightarrow\quad |b|<b_0,\\
 \lim_{b\uparrow b_0}\Re\Theta_q(b)&=+\infty .
 \end{aligned}}
$$

Here is the sign and divergence argument. For $1\le j\le m$ put
$$
 p_{j,m}=\frac{j}{m}\frac{2^j f^m}{a^j}\binom{2m-j-1}{m-j},
 \qquad
 w_{q,j}=-\sum_{q\mid n\mid j}\frac{\mu_{\rm ar}(n)c(n)}{n}.
$$
Set $p_{j,m}=0$ outside that range. For fixed $j\ge1$,
[prob_sum and mean_sum](MandelbrotArea/RadialSumCuspCoin.lean)
prove $\sum_m p_{j,m}=1$ and
$\sum_m m p_{j,m}=2fj/((1-a)a)$ using the same
square-root branch as the balanced model. The [arithmetic factor](MandelbrotArea/RadialSumCuspLevy.lean)
and [filtered divisor sum](MandelbrotArea/RadialSumCuspWeight.lean)
give $w_{q,j}\ge0$ and $w_{q,qp}\ge c(q)/(2q)$ for all primes $p$.
The exact [splitting](MandelbrotArea/RadialSumCuspSplit.lean) is
$$
 b_0^m T_q(X^{-m-1})=
 \frac{30q^2}{\pi^2}\left(D_m-\pi\sum_{j=1}^m
        w_{q,j}\frac{m}{j}p_{j,m}^2\right),
 \qquad |D_m|\le900\pi m^{10}(16b_0)^m .
$$
The [regular error](MandelbrotArea/RadialSumCuspObstruction.lean)
is summable because $b_0<1/16$. If $L$ is an integer exceeding
$4f/((1-a)a)$, [Markov and Cauchy–Schwarz](MandelbrotArea/RadialSumCuspMarkov.lean)
give $\sum_{m<Lj}(m/j)p_{j,m}^2\ge 1/(4Lj)$.
Summing on $j=qp$ and using divergence of the sum of prime reciprocals
proves [divergence](MandelbrotArea/RadialSumCuspDivergence.lean).
The [uniform angular estimates](MandelbrotArea/RadialSumCuspChannel.lean)
justify the full series up to the threshold. This detects the
first singularity of the transform. It does not yet integrate the
whole discontinuity.

### Relative singular coefficient

For each prime $q$ and $0<x<1$ consider
$$
 H_j(x)=\sum_{m\ge j}x^{2m}\frac{m}{j}p_{j,m}^2,\qquad
 H(x)=\sum_{j\ge1}H_j(x).
$$
In `TracePair.Cusp` the [exact limits](MandelbrotArea/RadialSumCuspResidue.lean)
`combined_limit` and `relative` are
$$
 \lim_{x\uparrow1}\frac{\sum_j w_{q,j}H_j(x)}{H(x)}
     =\frac{\pi^2}{15q^2},\qquad
 \boxed{\lim_{x\uparrow1}\frac{\Re\Theta_q(b_0x^2)}{H(x)}=2\pi}.
$$
The arithmetic filter therefore disappears in the leading singularity.
[Parseval](MandelbrotArea/RadialSumCuspMode.lean) and the
[positive logarithmic derivative](MandelbrotArea/RadialSumCuspOrder.lean)
give $H_{j+1}\le H_j$.
[Grouping into blocks](MandelbrotArea/RadialSumCuspStride.lean)
of length $n$ proves
$$
 0\le H/n-\sum_{k\ge1}H_{nk}\le H_1\le 2f/((1-a)a).
$$
The [absolute double sum](MandelbrotArea/RadialSumCuspPair.lean)
and [finite remainder limit](MandelbrotArea/RadialSumCuspCoefficient.lean)
show $H\to+\infty$. Dominated convergence now applies to the arithmetic
sum because $|B(1,n)|/n\le 1/n^2$. These identities describe the
inner endpoint of the cut. The full jump needed for the area remains open.

### Elementary evaluation at the first singularity

Let $K_q(b)$ denote the single principal-cardioid diagonal kernel
at deformation radius $a$. The [summable difference](MandelbrotArea/RadialSumCuspDiagonal.lean)
and [normalization](MandelbrotArea/RadialSumCuspNormal.lean) identify
$\Re K_q(b_0x^2)=\pi H(x)+O_q(1)$. Consequently
[cardioid_limit](MandelbrotArea/RadialSumCuspParametric.lean)
gives $\Re\Theta_q(b)/\Re K_q(b)\to 2$ as $b\uparrow b_0$.
For $0<s<1$ put $b(s)=b_0-a^3(1-s)^2/(8s)$. Then
[Poisson summation on the circle](MandelbrotArea/RadialSumCuspPoisson.lean)
and [evaluate](MandelbrotArea/RadialSumCuspEvaluate.lean)
give the following elementary expression.
$$
 \Re K_q(b(s))=\frac{\pi s}{a}
       \left(2+\frac{(s-a)(2s-a)}{1-s^2}\right).
$$
In particular $(1-s)\Re\Theta_q(b(s))\to\pi(1-a)(2-a)/a$ by
[parametric](MandelbrotArea/RadialSumCuspParametric.lean).
Inverting this substitution proves the exact coefficient in
[TracePair.Cusp.radical](MandelbrotArea/RadialSumCuspRadical.lean).
$$
 \boxed{\lim_{b\uparrow b_0}\sqrt{b_0-b}\,\Re\Theta_q(b)
    =\sqrt{\frac{a^3}{8}}\frac{\pi(1-a)(2-a)}{a}}.
$$
The coefficient is positive at each fixed prime. This local calculation
does not identify the integrated discontinuity or the unweighted sum of
the scaled radial limits.

### Absolute error after removing the first singularity

The full complex transform has a finite limit after one subtraction.
For $a,b_0$ as above let $C_q=\sqrt{a^3/8}\,\pi(1-a)(2-a)/a$.
[TracePair.Cusp.subtract](MandelbrotArea/RadialSumCuspSubtract.lean)
and [finite_part](MandelbrotArea/RadialSumCuspFinitePart.lean) prove
$$
 \lim_{b\uparrow b_0}\big(\Re\Theta_q(b)-2\Re K_q(b)\big)=E_q,\qquad
 \lim_{b\uparrow b_0}\left(\Theta_q(b)-\frac{C_q}{\sqrt{b_0-b}}\right)
    =E_q+3\pi .
$$
Here $E_q$ is given by the convergent expression `regularTerm q 1`.
In particular $3\pi$ is the contribution from the principal kernel
alone. The remaining constant has no finite evaluation here.

To control the arithmetic error, the [angular estimate](MandelbrotArea/RadialSumCuspSlope.lean)
and [Poisson average](MandelbrotArea/RadialSumCuspBound.lean) yield the
[uniform envelope](MandelbrotArea/RadialSumCuspDecay.lean)
$$
 H_j(x)\le \frac{1+(1-a)^{-1}}{2\sqrt{1+2jf}}\le\frac{B_q}{\sqrt j}
 \qquad (0<x\le1),\qquad
 B_q=\frac{1+(1-a)^{-1}}{2\sqrt{2f}}.
$$
The [block differences](MandelbrotArea/RadialSumCuspBlocks.lean)
$$
 D_n(x)=\sum_{k\ge0}\left(\sum_{i=1}^n H_{nk+i}(x)-nH_{n(k+1)}(x)\right)
$$
are nonnegative. Each summand is bounded by the difference between two
consecutive block sums, so the series has a
[finite continuous extension](MandelbrotArea/RadialSumCuspDrop.lean)
to $x=1$ and $D_n(x)\le 2B_q\sqrt n$. Removing the principal term
therefore leaves the divisor error bounded by
$|B(1,n)|D_n(x)/n\le 2B_q n^{-3/2}$. This justifies the subtraction
even at contact. The earlier continuous remainder then gives $E_q$.

### The discontinuity itself with one inverse factor

Working with a test discontinuous on the positive real axis now
gives one exact value. In `TracePair.Jump` let $J(X)=I(X)/X$,
where $I$ is the positive-ray indicator. The
[winding identity](MandelbrotArea/RadialSumJumpWinding.lean)
and [marked_sum and exact_jump](MandelbrotArea/RadialSumJumpAxis.lean)
prove for every $0<|a|\le1$ and every prime $q$
$$
 \boxed{\displaystyle
 \sum_n\widetilde G_n(J;a,1)=\frac{\pi^3}{15},
 \qquad T_q(J)=-2\pi.}
$$
For each chart on the surviving diagonal the new integrand is
$\pi w g_U'(w)/g_U(w)$. Remove the simple zero at zero for the
main chart. All remaining logarithmic derivatives are analytic
on the closed disk. Their contributions vanish by the mean value
formula. Only the main chart gives $\pi$, so the prime filter is
elementary here.

Equivalently the discontinuity is measured by the imaginary part of
a complex logarithm. Let $L(X)=\operatorname{Log}(-X)$ on the
principal branch with argument in $(-\pi,\pi]$. Reflection sends
$f$ to $f^\#(X)=\overline{f(\bar X)}$ and $L-L^\#=2\pi i I$.
[Reflected velocities](MandelbrotArea/RadialSumJumpReflection.lean)
and the [centered reflection law](MandelbrotArea/RadialSumJumpMirror.lean)
give
$\overline{\widetilde G_n(f;a,1)}=\widetilde G_n(f^\#;\bar a,1)$.
[Integrability](MandelbrotArea/RadialSumJumpBorel.lean) follows
from a continuous majorant off the origin. The
[difference lemma](MandelbrotArea/RadialSumJumpDifference.lean)
and [imaginary](MandelbrotArea/RadialSumJumpLog.lean)
then apply to both $L$ and $L/X$.

For
$$
 Y_q(f)=\frac{30q^2}{\pi^3}
     \sum_{q\mid n}\Im\widetilde G_n(f;a_q,1),
$$
[log_over_exact and ordinary_limit](MandelbrotArea/RadialSumJumpSignal.lean)
give
$$
 Y_q(L/X)=-2\pi,\qquad
 \lim_{q\to\infty,\ q\ {\rm prime}} Y_q(L)=\sum_{|w|=1}R(w).
$$
Without the prime filter, the same module gives
$$
 \sum_n\Im\widetilde G_n(L/X;1,1)=\frac{\pi^4}{15},\qquad
 \sum_n\Im\widetilde G_n(L;1,1)=\frac{\pi^3}{15}|H|.
$$
These series of imaginary parts converge absolutely. The remaining
gap is evaluation of the latter quantity. Omitting the factor
$1/X$ changes each diagonal contour integral from a winding
number to an area.

### A uniform limit on the entire positive cut

The principal logarithm can be tested on every initial interval
at once. For $r\ge0$, write
$$
 L_r(X)=\frac{\min(r,\sqrt{|X|})^2}{X},\qquad
 S_q(r)=Y_q(L L_r),\qquad P(r)=|B(0,r)\cap H|.
$$
Only nonzero $X$ occur in these circle integrals. The jump
[calculation](MandelbrotArea/RadialSumCutRows.lean) gives
$S_q(r)=T_q(I L_r)$, where $I L_r$ equals $1$ on $(0,r^2]$,
$r^2/X$ on $(r^2,\infty)$ and zero off the positive ray.
Both sums converge absolutely.
The [support theorem](MandelbrotArea/RadialSumCutSupport.lean) gives
$$
 S_q(r)=-2\pi r^2 \quad(0\le r\le f),
 \qquad S_q(r)=Y_q(L)\quad(r\ge2)
$$
for each prime, where $f=a_q(2-a_q)/4$.

The [potential identity](MandelbrotArea/RadialSumCutPotential.lean)
$\int_{|c|<r}(z-c)^{-1}\,dA(c)=\pi\min(r,|z|)^2/z$,
[exchange of integrals](MandelbrotArea/RadialSumCutSwap.lean)
and [winding count](MandelbrotArea/RadialSumCutTurn.lean) prove
[TracePair.Cut.disk_area](MandelbrotArea/RadialSumCutArea.lean).
For a map $g$ analytic on the closed unit disk and injective in its interior,
$$
 \operatorname{avg}_{|w|=1}
    \pi w g'(w)\frac{\min(r,|g(w)|)^2}{g(w)}
    =|g(\mathbb D)\cap B(0,r)|.
$$
The quotient is extended by zero at a zero of $g$. For $0<a\le1$
put $A_p(a,r)=\sum_{p(U)=p}|g_U(a\mathbb D)\cap B(0,r)|$.
The [prime sieve](MandelbrotArea/RadialSumCutSieve.lean)
and [component decomposition](MandelbrotArea/RadialSumCutProfile.lean)
give
$$
 S_q(r)=\sum_p(-2+2(q^2+1){\bf1}_{q\mid p}) A_p(a_q^p,r),
 \qquad P(r)=\sum_p A_p(1,r).
$$

In particular $D_q(r)=S_q(r)+2P(r)$ is **nonnegative and nondecreasing**,
since every difference $A_p(1,r)-A_p(a_q^p,r)$ is the area in the
disk of the part removed from the components of period $p$.
The [uniform theorem](MandelbrotArea/RadialSumCutUniform.lean)
proves
$$
 0\le D_q(r)\le Y_q(L)+2|H|\longrightarrow0
$$
uniformly over the entire half-line. This controls the errors of all
annular differences by the same quantity.
The [inner and outer limits](MandelbrotArea/RadialSumCutCore.lean) yield
$$
 \lim_{q\to\infty,\ q\ {\rm prime}} S_q(r)
 =\begin{cases}
    -2\pi r^2 & 0\le r\le 1/4,\\
    \sum_{|w|=1}R(w) & r\ge2 .
  \end{cases}
$$
The function $S_q(r)+2\pi r^2$ is nondecreasing at each prime.
The inner evaluation fixes the contribution $-\pi/8$ at $r=1/4$.
A finite evaluation of the increment across $1/4<r<2$ remains open.

### Elementary prime response through the first contact

For $0<y<x$ define
$$
 u=\arccos\frac{x^2+y^2-r^2}{2xy},\qquad
 B_\ell(x,y,r)=\big(\ell(x^2+y^2)+y^2\big)u-(2\ell+1)xy\sin u
   +r^2\left(\ell(\pi-u)+\arctan\frac{y\sin u}{x-y\cos u}\right).
$$
Here $\arccos t$ is $0$ above $1$ and $\pi$ below $-1$.
For each prime $q$ and $a=a_q$, [TracePair.Cut.ArcArea.initial](MandelbrotArea/RadialSumCutArcContact.lean)
proves the exact finite formula
$$
 S_q(r)=-2 B_1(a/2,a^2/4,r)\qquad(0\le r\le1/4).
$$
This includes the part $f<r\le1/4$ beyond the first singularity at
$f^2$. For every $r\ge0$ the first two terms of the prime sieve are
$$
 -2 B_1(a/2,a^2/4,r)
 +(-2+2(q^2+1){\bf1}_{q\mid2})B_0(1,a^2/4,r).
$$
[First and second](MandelbrotArea/RadialSumCutArcJets.lean) evaluate
the chart contributions at arbitrary radius. On the unit circle
write $g(w)=c(x-yw)$ and $wg'(w)=c(\ell(x-yw)-yw)$ with $|c|=1$.
The [real flux](MandelbrotArea/RadialSumCutArcDensity.lean) at
$w=e^{i\theta}$ is $\ell X+y^2-xy\cos\theta$, where
$X=x^2+y^2-2xy\cos\theta$. When $X\ge r^2$ multiply the flux
by $r^2/X$. The [phase derivative](MandelbrotArea/RadialSumCutArcPhase.lean)
and [split integration](MandelbrotArea/RadialSumCutArcIntegral.lean)
give $B_\ell$ by integrating up to $u$ and then from $u$ to $\pi$.
For $r\le1/4$ every higher period contributes zero by disjointness
from the main component. The theorem `remainder` keeps the exact
sum starting at period three on the full half-line.

### Recovering the actual Cauchy jump on the whole segment

There is a way to take the integrated jump without assuming that
a neighborhood of the ray is free of complex support. Use $m\ge0$,
$\delta=(m+1)^{-1}$ and $c_t=t/2+im$ for $t\ge0$. Define
$$
 B_{t,m}(F)=\frac{1}{\pi\delta}
 \int_{|c_t|^2\le |z|^2<|c_t|^2+\delta} z F(c_t+z)\,dA(z),
 \qquad
 J_{t,m}(F)=B_{t,m}(F)-B_{0,m}(F).
$$
[TracePair.Cut.Tube.inversion](MandelbrotArea/RadialSumCutTubeLimit.lean)
applies to every finite complex distribution of bounded support.
Specifically for a measurable bounded $X$ and an integrable measurable
density $D$ on a $\sigma$-finite space, put
$F(b)=\int D(w)/(b-X(w))\,d\mu(w)$. Then
$$
 \lim_{m\to\infty} J_{t,m}(F)
   =\int D(w)\mathbf1_{X(w)\in(0,t]}\,d\mu(w).
$$
The interval is on the **real** axis and includes its right endpoint.
The integral defining $B$ is implemented as a difference of two
disk integrals. Their values are unchanged by modifications of
$F$ on any set of planar measure zero.

For one pole at $X$, let $v_t=2m\Im X+t\Re X-|X|^2$.
The [disk calculation](MandelbrotArea/RadialSumCutTubePotential.lean)
gives $B_{t,m}((\,\cdot-X)^{-1})=((v_t+\delta)_+-(v_t)_+)/\delta$.
This belongs to $[0,1]$. The two steps agree eventually for every
nonreal $X$. For real $X$ their difference is eventually the desired
[interval indicator](MandelbrotArea/RadialSumCutTubeWindow.lean).
[Absolute integrability](MandelbrotArea/RadialSumCutTubeSwap.lean)
on each product with a disk permits Fubini, followed by dominated
convergence.

For prime $q$ put
$$
 \Theta_{q,N}(b)=\frac{30q^2}{\pi^2}
     \sum_{\substack{n<N\\ q\mid n}}
       \widetilde G_n((b-X)^{-1};a_q,1).
$$
[The angular averages](MandelbrotArea/RadialSumCutTubeMeans.lean)
include the continuous centering term. By
[finite, sieve and unweighted](MandelbrotArea/RadialSumCutTubeSieve.lean)
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)
   =\lim_{q\to\infty,\ q\ \mathrm{prime}}\lim_{N\to\infty}
     \lim_{m\to\infty}J_{4,m}(\Theta_{q,N}).}
$$
For each fixed $N$ the inner limit replaces $(b-X)^{-1}$ by $I(X)$
in the same finite sum. The resulting sum over $n$ converges absolutely.
The truncated resolvents themselves [converge](MandelbrotArea/RadialSumCutTubeRegions.lean)
to $\Theta_q$ for $|b|<b_0$ and for $b=q^2/z$ with $z\ne0$
in the region `Deform.Wide q z`.
Interchanging the $m,N$ limits in the region of complex support
would need additional estimates. This inversion identifies the full
integrated jump in the indicated order of limits. Its finite evaluation
remains open.

### A single critical orbit calculation with finite polynomial tests

The construction above requires a Taylor inversion for each period.
It is possible to avoid these inversions and compute all contributions
of a fixed return time from one trace at infinity. This gives a finite
sum over *all* return times when tested on a fixed polynomial. The
weighted diagonal needed for area still involves varying tests.

Use the [critical trace](MandelbrotArea/CriticalTrace.lean)
$$
 T_m(c)=[t^m]t\frac{\partial}{\partial t}
   \log\left(\sum_{i\ge0}\frac{t^i}{(f_c^i)'(c)}\right).
$$
For $m=n+1$ define
$$
 s_{n,j}=\frac1{n+1}[z^{j+1}]T_{n+1}(1/z),\qquad
 q_{n,j}=\sum_{i=0}^j\binom ji \omega^i\bar\omega^{j-i}
          s_{n,i}s_{n,j-i}, \qquad
 Q_n(P)=\sum_j [X^j]P\,q_{n,j}.
$$
All operations here are finite for a polynomial $P$. In particular
[early, first and finite](MandelbrotArea/RadialSumProjectFinite.lean)
give
$$
 q_{n,j}=0\ (j<2n),\qquad q_{n,2n}=
 \frac{\binom{2n}{n}}{4\cdot2^n(n+1)^2},\qquad
 \sum_{n\ge0}Q_n(P)=\sum_{n=0}^{\lfloor\deg(P)/2\rfloor} Q_n(P).
$$
The vanishing follows from the [order at infinity](MandelbrotArea/TraceInfinity.lean)
of $T_{n+1}$. Write $C_n$ for the zeros of $f_c^{n+1}(0)$, let
$\ell_x$ be the Lagrange basis polynomial on $L(C_n,C_n)$ at $x$,
and form the [Hermite test](MandelbrotArea/RadialSumProjectHermite.lean)
$$
 I_{n,x}=\left(1-(1-\ell_x)^{2n+1}\right)^{2n+1}.
$$
By [split_pairs](MandelbrotArea/RadialSumProjectTest.lean) the sequence
$q_n$ is a sum over ordered pairs of centers. If $E$ acts by shift
in $j$, then $(E-L(a,b))^{2n+1}$ annihilates the summand at $(a,b)$ by
[evolution](MandelbrotArea/RadialSumProjectShift.lean) and
[pair_order](MandelbrotArea/RadialSumProjectConvolution.lean).
Consequently $I_{n,x}(E)$ isolates that summand for $x=L(a,b)$.
For $a$ of exact period $p\mid n+1$ and $b=\bar a$,
[selected_trace](MandelbrotArea/RadialSumProjectExact.lean) proves
$Q_n(I_{n,x})=|b_{U,(n+1)/p}|^2$. Summing the selected entries,
[TracePair.Project.unweighted](MandelbrotArea/RadialSumProjectRows.lean)
proves
$$
 \boxed{\displaystyle
 -\frac1{2\pi}\sum_{|w|=1} R(w)=
 \sum_{n\ge0}\sum_{p\mid n+1}\frac{n+1}{p}
      \sum_{\substack{x\in\mathbb R\\ R_p(x)=0}}
            \Re Q_n(I_{n,x}).}
$$
To apply the finite evaluation above to this formula would require
controlling the tests as their degrees grow with the return time.

### Eliminating every period and center from the selection

There is a stronger recovery theorem. It uses only a rational Hankel
matrix per return and the real poles of a rational function constructed
from this matrix. In particular the Taylor order is recoverable from a
pole multiplicity. All the following results belong to `TracePair.Project`.

Here are finite rational instructions for $q_{n,j}$. For the calculation
of a row, use formal power series in $z$ truncated to the highest index
needed. Start $G_0=B_0=1$, $h_0=0$ and compute
$$
 h_{i+1}=2h_i+1,\qquad G_{i+1}=G_i^2+z^{h_{i+1}},\qquad
 B_{i+1}=\frac{z^{h_i}}{2G_i}B_i,\qquad
 V_m=mB_m-\sum_{i<m} V_i B_{m-i}.
$$
Then $s_{n,j}=[z^{j-n}]V_{n+1}/(n+1)$ with negative indices zero.
In the expression for $q_{n,j}$ one can replace
$\omega^i\bar\omega^{j-i}$ with
$2^{\min(i,j-i)}t_{|2i-j|}/2$ from the quadratic projection.
See [division](MandelbrotArea/RadialSumProjectDivision.lean),
[traceJet_eq](MandelbrotArea/RadialSumProjectJets.lean) and
[data_eq](MandelbrotArea/RadialSumProjectRational.lean).

Set $B=(2n+1)4^n$, write $q_j=q_{n,j}$, and take $d$ maximal
among $1\le r\le B$ with
$\det H_r\ne0$, $H_r=(q_{i+j})_{0\le i,j<r}$. Solve
$$
 H_d v = -(q_{d+i})_{0\le i<d},\qquad
 P(X)=X^d+\sum_{i=0}^{d-1} v_i X^i,\qquad
 A(X)=\sum_{0\le j<i\le d}q_j [X^i]P(X)\cdot X^{i-j-1}.
$$
Call the quotient $W_n=A/P$. Then
[unweighted_residues](MandelbrotArea/RadialSumProjectRealResidues.lean)
proves
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)=
 -\pi\sum_{n\ge0}\ \sum_{\substack{x\in\mathbb R\\ P(x)=0}}
       (r_x+1)\operatorname{Res}_{z=x} W_n(z),\qquad
 r_x=\operatorname{mult}_x P .}
$$
Count each distinct real root once. The pole order $r_x$ is odd.
The residue is nonnegative and can be evaluated by ordinary finite
division as $[z^{r_x-1}]A(x+z)/(P(x+z)/z^{r_x})$. The numerator
and denominator are over $\mathbb Q$. The outer series converges
absolutely. As a check, $W_0(X)=1/(4X)$. At $n=1$ the real poles
are $0,-1$ of orders $3,1$ with residues $1/16,1/16$.

To verify the reconstruction, take a root $a\in C_n$ with period
$p_a$ and let $k_a=(n+1)/p_a$. The component sequence $s^a$ at $a$
satisfies $(E-a)^{k_a}s^a=0$, whereas
$$
 \big[(E-a)^{k_a-1}s^a\big]_0=\frac{g'_U(0)^{k_a}}{k_a}\ne0.
$$
This [exact order](MandelbrotArea/RadialSumProjectMultiplicity.lean)
implies the [order of the pair](MandelbrotArea/RadialSumProjectDisplacement.lean)
at $L(a,b)$ is $k_a+k_b-1$. Only one term survives in the top
binomial convolution. The [annihilator](MandelbrotArea/RadialSumProjectAnnihilator.lean)
and [minimal recurrence](MandelbrotArea/RadialSumProjectMinimal.lean)
therefore give
$$
 P(X)=\prod_{a,b\in C_n}(X-L(a,b))^{k_a+k_b-1}.
$$
The [order at a real root](MandelbrotArea/RadialSumProjectCount.lean)
is $2k_a-1$, and [zeros](MandelbrotArea/RadialSumProjectReality.lean)
lists all the real roots. The recurrence has
[$4^n\le d\le B$](MandelbrotArea/RadialSumProjectLength.lean).
[Finite determination](MandelbrotArea/RadialSumProjectWindow.lean)
gives the [last nonzero minor](MandelbrotArea/RadialSumProjectHankel.lean)
and the [linear solve](MandelbrotArea/RadialSumProjectLinear.lean)
over $\mathbb C$. The corresponding
[rational solve](MandelbrotArea/RadialSumProjectSolve.lean) produces
exactly the same polynomial. These steps also recover the Hermite
test formula from the first $2B$ samples by
[reduction modulo $P$](MandelbrotArea/RadialSumProjectShort.lean).

For the residue evaluation, if $s$ is the pair summand at $x=L(a,b)$,
the principal part equals
$$
 \sum_{j<r_x}\frac{[(E-x)^j s]_0}{(z-x)^{j+1}}.
$$
Indeed $A(z)$ is obtained by testing $q_n$ on
$(P(X)-P(z))/(X-z)$. Factor $P=(X-x)^{r_x}D$. The summands from
other pairs are annihilated by $D(E)$, so their contributions to
$A(z)/D(z)$ vanish through order $r_x-1$. For the pair at $x$,
$(E-x)^{r_x}$ vanishes and the geometric series formula gives the
displayed principal part. See
[difference_product](MandelbrotArea/RadialSumProjectQuotient.lean),
[form_eval](MandelbrotArea/RadialSumProjectNumerator.lean),
[complement_recurs](MandelbrotArea/RadialSumProjectPieces.lean),
[principal](MandelbrotArea/RadialSumProjectPrincipal.lean) and
[genuine_pole](MandelbrotArea/RadialSumProjectFraction.lean).
Thus no pole cancels. At a real pole, the residue is
$s_0=|b_{U,k_a}|^2$. The unresolved step is the sum of these
real residues over $n$. The rational functions have exponentially
growing degree even after full cancellation.

### Closed sums on all Laurent diagonals of the rational functions

Every fixed Laurent diagonal can be summed across **all** return
times. The Lean namespace is `TracePair.Offset`. The
[expansion at infinity](MandelbrotArea/RadialSumOffsetInfinity.lean) of
$W_n$ is
$$
 W_n(w)=\sum_{j\ge 2n}q_{n,j}w^{-j-1},\qquad |w|>4\sqrt 2 .
$$
Write $x=2u(1-u)$, $0<|x|<1/2$, $\Re u<1/2$, and put
$B_r(x)=\sum_{n\ge0}q_{n,2n+r}x^n$. The
[first two sums](MandelbrotArea/RadialSumOffsetInitial.lean) and
[all_higher](MandelbrotArea/RadialSumOffsetAll.lean) give
$$
 \boxed{\begin{aligned}
 B_0(x)&=\frac{2u+\log(1-u)}{2x},\\
 B_1(x)&=\frac14+\frac{\log(1-u)}{2x},\\
 B_r(x)&\in\mathbb Q(u) \qquad(r\ge2).
 \end{aligned}}
$$
In the last line, the theorem supplies a single numerator and
denominator over $\mathbb Q$ for each $r$, with the denominator
nonzero throughout the stated domain. The
[boundary values](MandelbrotArea/RadialSumOffsetEndpoint.lean) are
ordinary convergent sums
$$
 B_0(1/2)=1-\log 2,\qquad B_1(1/2)=\frac14-\log 2,\qquad
 \sum_{n\ge0}(n+1)q_{n,2n}2^{-n}=\frac12 .
$$
The proof uses [monotone convergence](MandelbrotArea/RadialSumOffsetAbel.lean)
on the real interval. For $128|x|<1$ and $|w|>4\sqrt 2$ the
[uniform estimate](MandelbrotArea/RadialSumOffsetMajorant.lean)
$|q_{n,2n+r}|\le4\cdot128^n(4\sqrt2)^r$ justifies the
[joint expansion](MandelbrotArea/RadialSumOffsetJoint.lean)
$$
 \sum_{n\ge0}(xw^2)^n W_n(w)=\sum_{r\ge0} B_r(x) w^{-r-1}.
$$
The real pole operation is the missing step. The joint expansion
holds outside the disk containing the poles. Extracting the weighted
real residues of all rows inside that disk remains unresolved.

Here is a finite procedure for the higher sums. Using the $B_i(z)$
of the reversed critical orbit calculation above, set
$$
 A_j(t)=\sum_i(-2t)^i[z^j]B_i(z).
$$
These are [polynomials](MandelbrotArea/RadialSumOffsetOrbit.lean)
of degree at most $j+1$, with $A_0(t)=1-t$.
For $j\ge1$ let
$$
 D_j(t)=[z^j]z\partial_z\log\Big(\sum_{\ell\ge0}A_\ell(t)z^\ell\Big),
 \qquad N_j(t)=(1-t)^jD_j(t).
$$
By [commuting the Euler derivatives](MandelbrotArea/RadialSumOffsetSwitch.lean)
and [clearing the denominator](MandelbrotArea/RadialSumOffsetDenominator.lean),
$\deg N_j\le 2j$ and
$$
 U_{j,n}:=(-2)^n s_{n,n+j}
 =-\frac{1}{2j}[t^{n+1}]D_j(t),\qquad U_{0,n}=\frac{1}{2(n+1)}.
$$
The [rational expansion](MandelbrotArea/RadialSumOffsetExpansion.lean)
and [eventual](MandelbrotArea/RadialSumOffsetPolynomial.lean) give the
following exact polynomial in $n$ as soon as $n+1\ge2j$,
$$
 U_{j,n}=-\frac{1}{2j}\sum_{i=0}^{2j}[t^i]N_j(t)
       \binom{j+n-i}{j-1}.
$$
Thus $U_{j,n}$ has degree at most $j-1$ there. The correlation is
$$
 2^n q_{n,2n+r}=\frac12\sum_{i+j=r}
      2^{\min(i,j)}t_{|i-j|}\binom{2n+r}{n+i}U_{i,n}U_{j,n}.
$$
For $r\ge2$, the generating functions at $y=u(1-u)$ needed after
[finite corrections](MandelbrotArea/RadialSumOffsetCorrections.lean)
reduce to
$$
 \sum_{n\ge0}\binom{2n+r}{n} y^n
    =\frac{1}{(1-2u)(1-u)^r},\qquad
 \sum_{n\ge0}\binom{2n+r}{n}\frac{y^n}{n+1}
    =\frac{(1-u)^{1-r}-1}{(r-1)y}.
$$
These follow from [series reversion](MandelbrotArea/RadialSumOffsetCatalan.lean)
and [integration](MandelbrotArea/RadialSumOffsetDivided.lean).
[Shifting by $\min(i,j)$](MandelbrotArea/RadialSumOffsetClosed.lean)
covers the binomial with both offsets positive. Powers of $n$ act
by $y\partial_y=u(1-u)\partial_u/(1-2u)$, which
[preserves rationality](MandelbrotArea/RadialSumOffsetRationalOn.lean).
The [exceptional two cases](MandelbrotArea/RadialSumOffsetFirst.lean)
use $U_{1,0}=0$, $U_{1,n}=-1/2$ for $n\ge1$, and the
[logarithmic primitive](MandelbrotArea/RadialSumOffsetLog.lean).

### Which coefficient is needed at a real pole

Fix $U$ of period $p$ and let $x=L(a_U,\bar a_U)$,
$e=|g'_U(0)|^2$. At return $p(k+1)$ write the principal part of
$W_{p(k+1)-1}$ at $x$ as
$\sum_{d=0}^{2k} c_{k,d}(w-x)^{d-2k-1}$. In `TracePair.RealPole`,
[head and actual](MandelbrotArea/RadialSumRealPoleTop.lean) prove
$$
 c_{k,0}=\binom{2k}{k}\frac{2^k e^{k+1}}{(k+1)^2},\qquad
 c_{k,2k}=|b_{U,k+1}|^2 .
$$
Thus the leading coefficients really are a rescaling of the
initial Laurent diagonal at infinity. The
[closed sums](MandelbrotArea/RadialSumRealPoleSummed.lean) are
$$
 \sum_{k\ge0}\frac{c_{k,0}}{(8e)^k}=4e(1-\log 2),\qquad
 \sum_{k\ge0}(k+1)\frac{c_{k,0}}{(8e)^k}=2e .
$$
Area requires $\sum_k (k+1)c_{k,2k}$, which moves to the opposite
end of the principal part as $k$ grows.

### Removing the greatest-root selection

A limit of **positive rational moments** now gives the full sum.
It uses no choice among the roots of a polynomial and no conjugate
products to define the input numbers.

Use `Nat.unpair` to enumerate pairs $(p_i,k_i)$ of nonnegative
integers, starting at $i=0$. Each index has independent choices
$h_i=(\sigma_i,\tau_i)\in G_{p_i}^2$. Define
$$
 C_i(h_i)=k_i\sum_{U:\ p(U)=p_i}
       b_{\sigma_i U,k_i}\,b_{\tau_i U,k_i},\qquad
 D_{i,j}=\sum_{h_i} C_i(h_i)^j.
$$
These $D_{i,j}$ are nonnegative rationals by the square formula.
Use the [binomial recursion](MandelbrotArea/RadialSumPairBinomial.lean)
$$
 J_{0,j}=1,\qquad
 J_{n+1,j}=\sum_{\ell=0}^j
   \binom{j}{\ell}D_{n,\ell} J_{n,j-\ell}.
$$
In particular $J_{n,j}=\sum_h (1+\sum_{i<n}C_i(h_i))^j$.
[area_quotient and radial_quotient](MandelbrotArea/RadialSumPairRational.lean)
prove
$$
 \boxed{\displaystyle
 -\frac1{2\pi}\sum_w R(w)=\frac{|H|}{\pi}
  =\lim_{n\to\infty}\left(\frac{J_{n+1,n+1}}{J_{n+1,n}}-1\right).}
$$
For fixed $n$ the normalized moments $Q_{n,j}=J_{n,j}/J_{n,0}$
are averages. Every base $1+\sum_{i<n}C_i$ is in the closed
disk centered at $1$ of radius
$S_n=\sum_{i<n} k_i\sum_{U:\ p(U)=p_i}|b_{U,k_i}|^2$.
The positive real point $1+S_n$ occurs and is the unique value of
greatest modulus. Thus
[concentration](MandelbrotArea/RadialSumPairConcentration.lean)
gives a positive limit for $Q_{n,j}/(1+S_n)^j$ at fixed $n$.
Since $Q_{n,j}$ increases with $n$, the diagonal
$G_n=Q_{n,n}^{1/n}$ tends to $1+|H|/\pi$
by [rate](MandelbrotArea/RadialSumPairGrowth.lean).

To remove even the $n$th root, put $d_n=J_{n,n-1}/J_{n,n}$.
Replace the constant $1$ in every base by a variable $x$.
All coefficients of the resulting polynomial are nonnegative.
The sum of the coefficients is $J_{n,n}$ and their first moment
is $nJ_{n,n-1}$. Evaluate at $x=e^t$. The exponential tangent
inequality gives the following bound for all real $t$ and $n>0$
by [tangent_line](MandelbrotArea/RadialSumPairTangent.lean),
$$
 G_n(1+t d_n)\le e^t+|H|/\pi.
$$
Let $n$ grow and then use the two one-sided secants at $t=0$.
This forces $G_n d_n\to1$ and proves the quotient formula.

### Removing the algebraic centers

The [arithmetic recursion](MandelbrotArea/RadialSumPairMethod.lean)
computes the input moments $D_{i,j}$ by finite operations on rational
numbers. Neither the centers nor the permutations of components are
inputs to this recursion. The Lean proofs use noncomputable Mathlib
polynomial operations. They specify the arithmetic and prove the
identities without providing an optimized executable.

For period $p=n+1$, put $P_0=X,\ P_{m+1}=P_m^2+X$,
$G_0=1,\ G_{m+1}=2P_mG_m$. Form the monic polynomial
$$
 Q_p=P_n/\gcd(P_n,G_n), \qquad N_p=\deg Q_p.
$$
Use the monic gcd and set $Q_0=1$. Its zeros are exactly the centers
of period $p$, each with multiplicity one, by
[primitive_iff and simple](MandelbrotArea/RadialSumPairPrimitive.lean).
Carry out the [Taylor recursion](MandelbrotArea/InverseRecurrence.lean)
at $X$ modulo $Q_p$ to obtain $B_{p,k}$. Its two denominators are
$2G_n$ and $P_n'$, both units modulo $Q_p$. The
[extended Euclidean algorithm](MandelbrotArea/RadialSumPairInverse.lean)
implements the divisions. Period zero has no centers and all power
traces vanish there.

For $d\ge0$ put
$$
 r(d)=[X^{N_p-1}]\big(Q_p' B_{p,k}^d\bmod Q_p\big).
$$
Here a negative-index coefficient is zero. By
[Lagrange interpolation](MandelbrotArea/RadialSumPairTrace.lean)
and [power_trace](MandelbrotArea/RadialSumPairJet.lean),
$r(d)=\sum_{U:\,p(U)=p} b_{U,k}^d$. The following recursion eliminates
all products with distinct labels. Start with $T(\varnothing)=1$ and
use
$$
 T(h_0,\ldots,h_m)=
 r(h_0)T(h_1,\ldots,h_m)-
 \sum_{t=1}^m T(h_1,\ldots,h_t+h_0,\ldots,h_m).
$$
The subtracted terms remove collisions with the $m$ distinct labels
already assigned, by [eliminate](MandelbrotArea/RadialSumPairDistinct.lean).
For $p=p_i,\ k=k_i$ this gives
$$
 D_{i,j}=k^j\!\!\sum_{a:\{1,\ldots,j\}\to\{1,\ldots,N_p\}}
 T\big(|a^{-1}(1)|,\ldots,|a^{-1}(N_p)|\big)^2.
$$
Together [Arithmetic.area_ratio and Arithmetic.radial_ratio](MandelbrotArea/RadialSumPairMethod.lean)
prove the displayed quotient limit using only these inputs. The exact
asymptotic quotient remains open. No uniform error bound in $n$ is
proved here.

### Exact means at the critical Taylor order

A calculation at infinity gives a closed form for a family of complete
sums over **every period separately**. Write
$$
 C(p,k,m)=\sum_{U:\,p(U)=p}[w^k]g_U(w)^m,\qquad p,k,m>0.
$$
Let $D_p$ in this paragraph denote the sum $N_{p/2}+N_{p/4}+\cdots$
over the successive integer halvings of $p$. It is zero for odd $p$.
The results [Means.above](MandelbrotArea/RadialSumPairAverages.lean)
and [Means.critical_mean](MandelbrotArea/RadialSumPairCritical.lean)
are
$$
 C(p,k,m)=
 \begin{cases}
 0 & pk>2m,\\
 (-4)^{-m} N_p & pk=2m,\ k\ {\rm even},\\
 -(-4)^{-m} D_p & pk=2m,\ k\ {\rm odd}.
 \end{cases}
$$
[PairInfinity](MandelbrotArea/RadialSumPairInfinity.lean) proves
$\lambda^2/c^p\to(-4)^p$ uniformly over the fixed points of $f_c^p$
at infinity, where $\lambda$ is the multiplier of that iterate.
The [exact-point count](MandelbrotArea/RadialSumPairCycleCount.lean)
for large $c$ is $2N_p$. In the range $pk\ge 2m$, the inverse multiplier
power sum over these exact points, multiplied by $c^m$, tends to
$(pk/m) C(p,k,m)$. The [residue recursion](MandelbrotArea/RadialSumPairMixed.lean)
proves this one degree at a time, using the vanishing limit at all
lower degrees. This evaluates the subcritical degrees and the even
critical powers. For odd powers [PairOdd](MandelbrotArea/RadialSumPairOdd.lean)
reduces the limit to the first inverse power. Then
[PairWall](MandelbrotArea/RadialSumPairWall.lean) separates the
divisors in the known sum across all periods and gives the recurrence
$D_{2p}=N_p+D_p$.

### Exponential period estimate for fixed moments

The first instance $m=1$ centers the coefficient list
$v_U=b_{U,k}$, meaning $\sum_U v_U=0$ whenever $pk>2$.
For $p=p_i,\ k=k_i$ denote the normalized moments of the pairing by
$W_{i,j}=D_{i,j}/D_{i,0}$. Then for $p\ge3,\ k>0$,
[Means.local_one and local_two](MandelbrotArea/RadialSumPairStatistics.lean)
give
$$
 W_{i,1}=0,\qquad W_{i,2}=
 \frac{(k\sum_U v_U^2)^2}{N_p-1}.
$$
The sum $\sum_U v_U^2$ is a rational residue coefficient as above.
The same [permutation covariance](MandelbrotArea/RadialSumPairCovariance.lean)
gives the average of $|C_i|^2$ as $s_i^2/(N_p-1)$, with
$s_i=k\sum_U|v_U|^2$. Since $|C_i|\le s_i$, for every $j>0$
$$
 0\le W_{i,j}\le s_i^j/(N_p-1)\le 2^{2-p}s_i^j
$$
by [PairGap](MandelbrotArea/RadialSumPairGap.lean).

The [normalized recursion](MandelbrotArea/RadialSumPairNormalized.lean)
uses $W$ in place of the unnormalized local moments.
Let $Q_j$ be the limit of $Q_{n,j}$ for fixed $j$ and let $Q_{P,j}^*$
be the same limit with only periods $p<P$. For $L=1+|H|/\pi$ and
$P\ge3$, [Means.period_error and growth_rate](MandelbrotArea/RadialSumPairComplete.lean)
prove
$$
 0\le Q_j-Q_{P,j}^*\le 2^{2-P}(L^j-1),
 \qquad \lim_j Q_j^{1/j}=L.
$$
The [cutoff estimate](MandelbrotArea/RadialSumPairCutoff.lean)
also holds at every finite stage. The exponential factor controls
the omitted periods at fixed moment degree. Extracting the limiting
growth rate still requires the large-$j$ asymptotic.
[Means.slope_lower](MandelbrotArea/RadialSumPairSlope.lean) gives
$s_{(p,1)}\ge 2^{-10p}$ for every $p\ge3$ by bounding the derivative
of the critical relation and the multiplier denominator.

### Testing a hypergeometric evaluation of the growth rate

For either $a_j=Q_j$ or $a_j=Q_{j,j}$, the normalized sequence
$b_j=a_j/L^j$ has two exact properties.
For every $0<x<1$, eventually $x^j<b_j$. Nevertheless
[Means.summable and diagonal_summable](MandelbrotArea/RadialSumPairSuppression.lean)
give
$$
 \sum_{j=1}^\infty j^q b_j<\infty
 \qquad\text{for every integer }q\ge0.
$$
For the proof, select $r$ distinct first-order rows of periods
$P+2,\ldots,P+1+r$ with $r+2\le P$. Each row has energy at least
$2^{-20P}$. Its positive moments have the extra factor $2^{-P}$.
Expanding the binomial recursion, terms using all $r$ rows receive
all $r$ factors. Terms omitting any one of the rows lose its energy.
[Means.period_model](MandelbrotArea/RadialSumPairPeriods.lean)
therefore gives
$$
 Q_j\le 2^{-Pr} L^j + r(L-2^{-20P})^j.
$$
Take $P=\lfloor\log_{2^{21}}j\rfloor$. For each fixed $r$ and all
large $j$ this gives $b_j\le (r+1)2^{-Pr}$. Taking $r$ arbitrarily
large proves the stated summability.

A proposed evaluation from a hypergeometric term ratio now has a
specific obstruction. [Means.full_not_hypergeometric and diagonal_not_hypergeometric](MandelbrotArea/RadialSumPairHypergeometric.lean)
prove there are **no** real polynomials $P,Q$ with $Q\ne0$ such that
$Q(j)a_{j+1}=P(j)a_j$ eventually. Indeed, the ratio for $b_j$ would
also be rational. Comparing [leading terms](MandelbrotArea/RadialSumPairRatio.lean)
would give either an eventual geometric upper bound or
$b_{j+1}\ge j b_j/(j+d)$ for a fixed natural $d$.
Then $j^d b_j$ would be eventually nondecreasing.
[PairEnvelope](MandelbrotArea/RadialSumPairEnvelope.lean) excludes
both options. This rules out that particular term-ratio calculation.
It says nothing about which constants could occur as $L$.

## A second mean from the center of the main cardioid

Write $g_U$ for an inverse multiplier chart and $N_p$ for the number of
components of exact period $p$. Lean proves the following exact identity
for every $p\ge2$ and $k\ge1$ in
[LogMean.log_sum](MandelbrotArea/RadialSumLogResidue.lean).

$$
 p\sum_{U:p(U)=p}[w^{k-1}]\,\frac{-g_U'(w)}{g_U(w)}
 =2N_p\,2^{-pk}.
$$

At parameters sufficiently close to $0$, a cycle of exact period $p>1$
cannot intersect $|z|\le1/3$, where $z^2+c$ contracts. Thus the
product of $2z_i^2/z_{i+1}=2(1-c/z_{i+1})$ tends uniformly to $2^p$.
[LogLocal](MandelbrotArea/RadialSumLogLocal.lean) proves the multiplier
estimate. [LogRegular](MandelbrotArea/RadialSumLogRegular.lean) passes
to the sum over exact periodic points while excluding finitely many
parameters. The exact-period partial fractions extend to $c=0$ because
no period-$p$ center equals $0$.

### A complete dilogarithm contribution

Use $\theta(c)=1/2-3/(8c)$. For any $c$ outside the main cardioid
write $v^2=1-4c$. The conditions $|1\pm v|\ge1$ imply
$|4c-3|\le|8c|$, hence $|\theta(c)|\le1$.
[LogDisk](MandelbrotArea/RadialSumLogDisk.lean) verifies the inequality.

For $p(U)\ge3$ define
$$
 h_{U,k}=\frac1k[w^{k-1}]\,\theta(g_U(w))g'_U(w),\qquad k\ge1.
$$
[LogSchur](MandelbrotArea/RadialSumLogSchur.lean) and
[Schur.contract](MandelbrotArea/RadialSumLogContraction.lean) prove that
multiplying a power series by any analytic Schur function contracts the
sum of squared coefficients over every initial segment with any decreasing
nonnegative weights. The proof uses the Schwarz lemma on the next Schur
iterate. For weights $\pi/k^2$ it gives the nonnegative remainder
$$
 E_U=|U|-\pi\sum_{k\ge1}|h_{U,k}|^2\ge0
$$
by the [chart area estimate](MandelbrotArea/RadialSumLogChart.lean).
Set $E_U=0$ for periods one and two.

For $p\ge3$, the earlier zero means and the formula for the logarithmic
derivative give the
[exact block sum](MandelbrotArea/RadialSumLogProjection.lean)
$\sum_{p(U)=p}h_{U,k}=N_p\mu_{pk}$ with
$\mu_n=3/(4n2^n)$.
[LogRows](MandelbrotArea/RadialSumLogRows.lean) groups the pairs
$(U,k)$ by $p(U)k=n$. The row size is
$2^{n-1}-1-\mathbf1_{2\mid n}$. Write $V_n$ for the sum of
$|h_{U,k}-\mu_n|^2$ on that row, setting $V_0=0$.

[LogMean.masses](MandelbrotArea/RadialSumLogDilog.lean) evaluates the
sum of the squared means with the full row multiplicities as
$$
 D=\frac9{64}\left(2\operatorname{Li}_2(1/2)
    -4\operatorname{Li}_2(1/4)-\operatorname{Li}_2(1/16)\right).
$$
The Lean definition of the dilogarithm uses its classical power series
$\sum_{n\ge1}x^n/n^2$ at arguments in $(0,1)$.

Finally [LogMean.unweighted_sum](MandelbrotArea/RadialSumLogRemainder.lean)
gives the exact identity
$$
 -\frac12\sum_{|w|=1} R(w)=\frac{7\pi}{16}+\pi D
      +\pi\sum_{n\ge1}V_n+\sum_U E_U.
$$
Both remaining series converge and have nonnegative terms. The computed
contribution $\pi D$ is about $0.0134152055963$. A finite evaluation of
the combined remainders is still missing.

### The first variation and a larger closed contribution

The first variation distinguishes periods with the classical Möbius
function $\mu_{\rm ar}$. For all $p>1$ and $k\ge1$,
[LogMean.double_sum](MandelbrotArea/RadialSumLogDouble.lean) gives
$$
 \sum_{U:p(U)=p}[w^{k-1}]\,\frac{g'_U(w)}{g_U(w)^2}
      =-k\,2^{-pk}\mu_{\rm ar}(p).
$$
The identity follows by taking the first difference of the Cauchy
kernel at $c=0$. [LogVieta](MandelbrotArea/RadialSumLogVieta.lean)
proves that the sum of the reciprocals of the exact period-$p$ points tends
to $\mu_{\rm ar}(p)$ by logarithmic differentiation of the periodic
polynomial and divisor inversion. Then
[LogFirst](MandelbrotArea/RadialSumLogFirst.lean) and
[LogLinear](MandelbrotArea/RadialSumLogLinear.lean) expand the product
of multiplier factors uniformly on these periodic points. The resulting
first variation is $pk\,2^{-pk}\mu_{\rm ar}(p)$.

Replace $\theta$ throughout the preceding construction with
$$
 J(c)=-\frac{27}{44c}+\frac9{88c^2}.
$$
[LogLens](MandelbrotArea/RadialSumLogLens.lean) proves $|J|\le1$ outside
the cardioid. A useful sharper geometric inequality is
$2|1-4c|\le|4c|^2-1$. For $|4c|\le3$ it gives
$|2-3(4c)|^2\le(3|4c|^4-1)/2$. For $|4c|\ge3$ the triangle inequality
suffices.

Write $r_n=2^{n-1}-1-\mathbf1_{2\mid n}$ for $n\ge1$.
[LogMean.lens_mean](MandelbrotArea/RadialSumLogLensMean.lean) gives the
new mean on every nonempty row as
$$
 M_n=\frac{18}{11}\mu_n
       +\mathbf1_{2\nmid n}\,\frac{9}{88\,2^n r_n}.
$$
The odd term remains because the sum of $\mu_{\rm ar}(p)$ over divisors
$p\ge3$ of $n>1$ is $-1+\mathbf1_{2\mid n}$.

The new sum $D_J=\sum_{n\ge3}r_n M_n^2$ has a finite closed form.
The [cross term](MandelbrotArea/RadialSumLogOdd.lean) gives a logarithm,
and the [squared odd correction](MandelbrotArea/RadialSumLogPsi.lean)
uses the classical $q$-digamma function in its Lambert expansion,
[Yang and Tian, equation (4)](https://www.pmf.ni.ac.rs/filomat-content/2025/39-3/39-3-25-24323.pdf#page=2).
Indeed $\sum_{n\ge3\,\mathrm{odd}}4^{-n}/r_n$ equals
$\frac14\sum_{k\ge1}q^{3k}/(1-q^k)$ at $q=1/4$.
With $D$ the earlier dilogarithm expression, this yields
$$
 D_J=\frac{324}{121}D+
 \frac{243}{968}\left(\frac12\log\frac53-\frac14\right)+
 \frac{81}{30976}\,\frac{\psi_{1/4}(3)+\log(3/4)}{\log(1/4)}.
$$
[LogMean.lens_unweighted_sum](MandelbrotArea/RadialSumLogPsi.lean) proves
$$
 -\frac12\sum_{|w|=1}R(w)
   =\frac{7\pi}{16}+\pi D_J+\pi\sum_{n\ge3}V_n(J)+\sum_U E_U(J).
$$
Here $V_n(J)$ and $E_U(J)$ use $J$ and $M_n$ in place of $\theta$ and
$\mu_n$. [LogTest](MandelbrotArea/RadialSumLogTest.lean) supplies
convergence and nonnegativity. The evaluated part $\pi D_J$ is about
$0.0403638053369$. This replaces the earlier $\pi D$ contribution.
Evaluating the within-row variance and the loss from the test still
requires new identities.

### All higher Laurent moments

Put $B(c)=-1/c$. For every $j\ge0$ and $n>j+1$,
[LogMean.Gap.laurent_sum](MandelbrotArea/RadialSumLogGapChannel.lean)
gives a finite formula for the complete row sum
$$
 \sum_{\substack{p(U)\ge3,\,k\ge1\\p(U)k=n}}
   \frac1k[w^{k-1}] B(g_U(w))^{j+2}g'_U(w)
 =
 \frac{2^{-n}}{j+1}
 \left((-1)^j\binom{n+2j+1}{j}
       -\mathbf1_{2\mid n}\binom{n/2+j}{j}\right).
$$
Thus for each fixed pole order, every sufficiently high row has a known
mean. The power of $B$ and the lower bound on $n$ are both essential in
the argument.

Here is the cancellation behind this formula.

1. At $c=0$ the nonzero solutions of $f_c^n(z)=z$ are indexed by
   $\zeta^{2^n-1}=1$, with initial value $\zeta^{-1}$.
   [Motion](MandelbrotArea/RadialSumLogGapMotion.lean) continues these
   points analytically. After scaling the $i$th point by
   $\zeta^{2^i}$ the recurrence becomes
   $x_{i+1}=x_i^2+c\zeta^{2^{i+1}}$, with $x_i(0)=1$ and $x_n=x_0$.
2. [Orbit](MandelbrotArea/RadialSumLogGapOrbit.lean) solves the cyclic
   recurrence on Taylor coefficients. Coefficients of order $q$ lie
   in the span of characters $\zeta^{2^{i_1}+\dots+2^{i_q}}$.
   [Product](MandelbrotArea/RadialSumLogGapProduct.lean) gives the
   same property for the inverse multiplier.
3. For $0<q<n$ no such exponent is divisible by $2^n-1$. Indeed
   cyclically rotate the $q$ binary positions modulo $n$ in all $n$
   ways. If the original sum were divisible, each rotated sum would
   be at least $2^n-1$, whereas the total equals $q(2^n-1)$.
   [Binary](MandelbrotArea/RadialSumLogGapBinary.lean) and
   [Fourier](MandelbrotArea/RadialSumLogGapFourier.lean) justify the
   resulting [trace cancellation](MandelbrotArea/RadialSumLogGapTrace.lean).
4. Subtract the [repelling fixed point](MandelbrotArea/RadialSumLogGapCatalan.lean)
   by Lagrange inversion and the [period-two disk](MandelbrotArea/RadialSumLogGapBulb.lean)
   by the binomial formula. The
   [Cauchy coefficients](MandelbrotArea/RadialSumLogGapCoefficient.lean)
   and [exact-period decomposition](MandelbrotArea/RadialSumLogGapCycles.lean)
   give the displayed result.

A row sum determines the projection onto its constant vector. It leaves
the squared norm of the component orthogonal to that vector unknown.
Recovering this second moment from the higher Laurent data is the next
step toward the variance term.

### An elementary contribution inside the quadratic variance

The affine test $A(c)=(2c+1)/3$ has $|A(c)|\le1$ on the Mandelbrot
set since $|(2c+1)^2|=|4(c^2+c)+1|\le9$. Its trace over exact period
$p\ge3$ has a particularly simple form. The constant coefficient is
$\mu_{\rm ar}(p)/3$ and the positive-order coefficients all vanish.
[Variance.multiplier_sum](MandelbrotArea/RadialSumLogVarianceCenter.lean)
uses Viète's formula on the centers and the holomorphic zero means.

Take the actual fluctuation $x_{U,k}=h_{U,k}(J)-M_{p(U)k}$ from the
quadratic projection. Define $T$ by multiplying the derivative of
$\sum_{k\ge1}x_{U,k} w^k$ by $A(g_U(w))$ and integrating with zero
constant term. [Variance.transform_le](MandelbrotArea/RadialSumLogVarianceTransform.lean)
proves this operation contracts the sum of squares over each initial
segment. This works on arbitrary coefficient sequences using finite
truncations. Grouping by $p(U)k=n$ preserves the
[initial-segment inequality](MandelbrotArea/RadialSumLogVarianceBound.lean).

[Variance.image_sum](MandelbrotArea/RadialSumLogVarianceRow.lean)
evaluates the sum $B_n$ of $(Tx)_{U,k}$ over row $n\ge3$,
$$
 B_n=\frac4{11}r_n\mu_n+\mathbf1_{2\nmid n}
       \left(\frac3{88}2^{-n}+\frac{M_n}3\right).
$$
Use the direction $d_n=r_n4^{-n}$ at each entry of this row.
Its [squared norm](MandelbrotArea/RadialSumLogVarianceCost.lean)
is $Q=\sum_n r_n d_n^2=79/4760$.
With $L(t)=-\log(1-t)$ and $O(t)=\frac12\log((1+t)/(1-t))$,
the [coefficient in this direction](MandelbrotArea/RadialSumLogVarianceLinear.lean)
is
$$
 C=\sum_{n\ge3}d_n B_n=\frac3{44}\left(
 L(1/2)-8L(1/4)+16L(1/8)+7O(1/4)-18O(1/8)\right)+\frac1{3520}.
$$
Here $L$ is local to this calculation. The projected contribution is
$\pi C^2/Q\approx0.00300317577274$ and is strictly positive.

[LogMean.Variance.unweighted](MandelbrotArea/RadialSumLogVarianceLinear.lean)
incorporates this contribution into the exact unweighted identity,
$$
 -\frac12\sum_{|w|=1}R(w)=
 \frac{7\pi}{16}+\pi(D_J+C^2/Q)+\sum_n W_n+\sum_U E_U(J),
$$
where $W_n=\pi(V_n(J)-2(C/Q)d_nB_n+(C/Q)^2r_nd_n^2)$ for $n\ge3$,
and zero at lower orders.
Every initial sum of $W_n$ is nonnegative. The individual terms need
not have that property. The finite part from periods at least three
now totals about $0.0433669811096$. Evaluating the two remaining
convergent sums is open.

### A trilogarithm inside the chart loss

A nonlinear constraint on the Taylor coefficients recovers a new
contribution from $E_U(J)$. Write $c=g_U(0)$, $v=g'_U(0)$ and
$X=1/(4c)$. Schwarz's lemma applied after a disk automorphism gives
[the two derivative bounds](MandelbrotArea/RadialSumLogCubicPick.lean)
$$
  |J'(c)v|\le1-|J(c)|^2,\qquad
  4|X|^2|v|\le1-|X|^2.
$$
Since $J(c)=9X(2X-3)/11$ and $J'(c)=-36X^2(4X-3)/11$, these imply
$$
  |J(c)|^3 |v|\le2(1-|J(c)|^2).
$$
For $|4X-3|\ge1/3$, compare $|J(c)|^2$ with $2|J'(c)|$. For
$|4X-3|\le1/3$, the reciprocal bound gives $|v|\le5/16$, and the
quadratic identity $88J(c)/9=(4X-3)^2-9$ gives $|J(c)|\le41/44$.
See [Cubic.first_derivative](MandelbrotArea/RadialSumLogCubicDefect.lean).

Take $h_k=h_{U,k}(J)$. Apply Schur contraction to $g'_U$ with weight
$\pi/3$ at the constant coefficient and $4\pi/(3k^2)$ at order
$k-1>0$. The omitted weight at zero is $2\pi/3$. Its contribution to
the difference of the two squared norms is at least $\pi |h_1|^3/3$
by the derivative estimate. For $k>1$, use $|h_k|\le1$ and
$4/(3k^2)\le1/k$. For all $N$ the result is
$$
  \pi\sum_{k=1}^N\left(|h_k|^2+\tfrac13|h_k|^3\right)\le |U|.
$$
[Cubic.bound](MandelbrotArea/RadialSumLogCubicEnergy.lean) proves the
finite inequality. [Cubic.losses](MandelbrotArea/RadialSumLogCubicRows.lean)
gives the convergent sum over all components of period at least three.

Put $a=27/22$, $b=9/88$, $m_n=a/(n2^n)$ and
$\delta_n=b2^{-n}\mathbf1_{2\nmid n}$ for $n\ge3$. The exact sum of
the tangent terms $3m_n^2\Re h_k-2m_n^3$ on row $n$ is
$P_n=r_nm_n^3+3m_n^2\delta_n$. Subtracting this from
$\sum_{\mathrm{row}\,n}|h_k|^3$ gives a
[nonnegative remainder](MandelbrotArea/RadialSumLogCubicTangent.lean).
The new [trilogarithm](MandelbrotArea/RadialSumLogCubicTrilog.lean)
and dilogarithm contribution is
$$
 D_3=\frac13\sum_{n\ge3}P_n
 =\frac{a^3}{3}\left(\frac12\operatorname{Li}_3(1/4)
   -\operatorname{Li}_3(1/8)-\frac18\operatorname{Li}_3(1/64)\right)
 +a^2b\left(\operatorname{Li}_2(1/8)-\frac14\operatorname{Li}_2(1/64)-\frac18\right).
$$
[LogMean.Cubic.unweighted](MandelbrotArea/RadialSumLogCubicValue.lean)
therefore yields
$$
 -\frac12\sum_{|w|=1}R(w)
 =\frac{7\pi}{16}+\pi(D_J+C^2/Q+D_3)
  +\sum_n W_n+\sum_n Z_n+\sum_U Y_U ,
$$
where $Z_n=\frac\pi3(\sum_{\mathrm{row}\,n}|h_k|^3-P_n)$ and
$Y_U=E_U(J)-\frac\pi3\sum_k|h_k|^3$. Both are nonnegative, with
terms outside the indicated periods and rows set to zero. The
increase $\pi D_3\approx0.00057832919269$ comes from the previous
chart loss, independently of the variance contribution. The finite
part from periods at least three is now about $0.0439453103023$.
The three convergent residual sums remain open.

## Two rational identities for moving the centers of every period

A change of multiplier gives an **exact rational sum and product**
of displacements and ratios of actual parameters, simultaneously over
all periods $p>1$. This uses the coefficients at and immediately before
the end of the Laurent moment gap. It does not require an exceptional-set
hypothesis. The Lean namespace is `LogMean.Post`.

For $|u|<1/40$ set $z=2u(1-u)^2$. Write $a_U=g_U(0)$ and continue
each center along the analytic solution
$$
  y_U(0)=a_U,\qquad
  y_U(z)=g_U\!\left((z/y_U(z))^{p(U)}\right).
$$
Equivalently the new multiplier times $y_U(z)^{p(U)}$ is $z^{p(U)}$.
Then [all_displacements and all_ratios](MandelbrotArea/RadialSumLogPostParametric.lean)
give
$$
 \boxed{\quad
  \sum_{p(U)>1}(y_U(z)-a_U)=u^2(1-u),\qquad
  \prod_{p(U)>1}\frac{y_U(z)}{a_U}=
     \frac{1-2z}{(1-3z/2)(1-u)}.
 \quad}
$$
The sum and the sum of the local logarithms converge absolutely.
The main chart contributes zero displacement and a factor one by
convention. [Post.charts and on_component](MandelbrotArea/RadialSumLogPostImages.lean)
ensure $y_U(z)\in U$ on the whole common disk $|z|<1/16$.

### Removing the fixed multiplier

Let $x^2+c=x$, $x\ne0$. As in [Residues](Residues.md), put
$P_i=f_c^i(0)$, $d_n=1/(f_c^n)'(c)$ and $H_c(t)=\sum_{n\ge0}d_nt^n$.
For $P_i\ne0$ at every $i>0$, [Post.factorization](MandelbrotArea/RadialSumLogPostSeries.lean)
proves the following formal series identity.
$$
 (1-t)(1-t/(2x))H_c(t)
   =(1-t/2)\sum_{n\ge0}d_n(1-P_n/x)^2t^n .
$$
Indeed, $x-P_{n+1}=(x-P_n)(x+P_n)$ and $d_{n+1}=d_n/(2P_{n+1})$.
Choose $x$ near zero and set $Y_i=P_i/c$, $r=x/c$.
After dividing the $n$th coefficient of the series on the right by $c^n$,
the [recurrence](MandelbrotArea/RadialSumLogPostScale.lean) becomes
$$
 J_0=1,\quad J_{n+1}=J_n\,\frac{(r+Y_n)^2}{2Y_{n+1}},
 \quad Y_0=0,\quad Y_{n+1}=1+cY_n^2 .
$$
All coefficients [extend analytically](MandelbrotArea/RadialSumLogPostAnalytic.lean)
to zero. At $c=0$ the [scaled series](MandelbrotArea/RadialSumLogPostOrigin.lean)
is $(1-3t/2)/(1-2t)$.

Denote by $S_n(c)$ the sum of $(f_c^n)'(v)^{-1}$ over periodic points
continuing the nonzero fixed points of $f_0^n$. The
[marked fixed point](MandelbrotArea/RadialSumLogPostMark.lean) and
[Post.identity, leading and wall](MandelbrotArea/RadialSumLogPostBoundary.lean)
give, for $n\ge1$,
$$
 \begin{aligned}
 S_n(c)&=1-2^{-n}
       + c^n[t^n]\,t\frac{d}{dt}\log\!\left(\sum_{j\ge0} J_j(c)t^j\right),\\
 [c^n]S_n(c)&=2^n-(3/2)^n.
 \end{aligned}
$$
Thus the first coefficient after the zero gap is explicit.

### Summing across the periods

[Local inversion](MandelbrotArea/RadialSumLogPostRevert.lean) at $w=0$
of $w g_U(w)^p$ gives a function $G_U$ with $G_U(z^p)=y_U(z)$
near zero. Put $B_{U,0}(t)=\log(G_U(t)/a_U)$ and
$B_{U,m}(t)=G_U(t)^m/m$ for $m>0$.
For $n>0$ take
$$
 T_{m,n}=\sum_{1<p\mid n}\sum_{p(U)=p}
   [t^{n/p}] B_{U,m}(t).
$$
[Lagrange inversion](MandelbrotArea/RadialSumLogPostPrimitive.lean)
expresses $T_{m,n}$ at $n>m$ by the Laurent test of order $n+1-m$.
The [diagonal formulas](MandelbrotArea/RadialSumLogPostDiagonal.lean)
are
$$
 \begin{aligned}
 T_{m,n}&=\frac{2^{-n}}{n-m}\binom{3n-2m-1}{n-m-1}
                     &&(n>m>0),\\
 nT_{0,n}&=2^{-n}\binom{3n-1}{n-1}-2^n+(3/2)^n .
 \end{aligned}
$$
The algebraic function with $C(0)=1$ and $C=1+(z/2)C^3$ sums
these coefficients. [Post.model_tail](MandelbrotArea/RadialSumLogPostMotion.lean)
identifies $T_{m,n}$ with $[z^n]((z/2)C)^m/m$ for all $n>m>0$.
The full displacement and logarithm near zero are
$z(C-1)/2$ and
$\log C+\log(1-2z)-\log(1-3z/2)$ respectively.
For $z=2u(1-u)^2$ the branch is $C=1/(1-u)$.

The [coefficient bound](MandelbrotArea/RadialSumLogPostBound.lean)
$|[t^k]B_{U,m}|\le4^{pk+1-m}$ for $m=0,1$, $k>0$, gives
[absolute convergence](MandelbrotArea/RadialSumLogPostGrid.lean) for
$|z|<1/8$. [Aggregate](MandelbrotArea/RadialSumLogPostAggregate.lean),
[Disk](MandelbrotArea/RadialSumLogPostDisk.lean) and
[Closed](MandelbrotArea/RadialSumLogPostClosed.lean) continue the
identities to the common disk and justify both infinite operations.

These identities determine holomorphic sums over all periods. The
area still needs a pairing with complex conjugation within each
component. In particular the squared norm of a sum of the
displacements has cross terms between distinct components. It cannot
be used as the sum of their squared norms.

## Moving the reciprocals of every center

The same deformation gives a second **rational sum** from the next
coefficient of the critical trace. In `LogMean.Post.Inverted`,
[all_reciprocals](MandelbrotArea/RadialSumLogInvertedParametric.lean)
proves that for $|u|<1/40$ and $z=2u(1-u)^2$,
$$
 \boxed{\displaystyle
 \sum_{p(U)>1}\left(\frac1{a_U}-\frac1{y_U(z)}\right)
   =\frac1{(1-u)^2}-1-
      \frac{z(1-2z+2z^2)}{(1-2z)(1-3z/2)} .}
$$
In particular the singular terms of the test $J$ used in the
dilogarithm and variance formulas now both have explicit primitives
summed over the moving centers. The logarithmic term comes from the
product of ratios before translation.

Here is how to get the next trace coefficient. For the scaled
critical coefficients above,
[jet_deriv](MandelbrotArea/RadialSumLogInvertedJet.lean) gives
$J_n'(0)=nJ_n(0)+\frac12\mathbf1_{n=1}$. Thus with
$A_n(c)=[t^n]t\partial_t\log\sum_j J_j(c)t^j$, the difference
$B_n=A_n'(0)-nA_n(0)$ satisfies $B_1=1/2$, $B_2=-1/2$ and
$$
 B_{n+1}=\tfrac32B_n-\tfrac14(3/2)^{n-1}\quad(n\ge2),\qquad
 B_n=-\tfrac n4(3/2)^{n-2}\quad(n\ge2).
$$
See [excess_rec, step and closed](MandelbrotArea/RadialSumLogInvertedExcess.lean).
For the trace of the nonzero branches at the origin,
[trace_deriv](MandelbrotArea/RadialSumLogInvertedTrace.lean) gives
$[c^{n+1}]S_n(c)=n(2^n-(3/2)^n)+B_n$.
Removing the repelling fixed point and using
[full_channel and first_channel](MandelbrotArea/RadialSumLogInvertedChannel.lean)
gives the reciprocal sum as
$C(z)^2-1-\sum_{n\ge1}(2^n-(3/2)^n+B_n/n)z^n$.
[Rational summation](MandelbrotArea/RadialSumLogInvertedRational.lean)
and continuation to the motion disk give the formula displayed above.

More generally for every $m\ge1$ the sums
$\sum_{p(U)>1}(a_U^{-m}-y_U(z)^{-m})/m$ converge absolutely on
$|z|<1/16$, and their $n$th coefficient for $n>0$ is
$-[c^{n+m}]K_n(c)/n$, with $K_n$ as defined below. See
[Motion](MandelbrotArea/RadialSumLogInvertedMotion.lean) and
[Sum](MandelbrotArea/RadialSumLogInvertedSum.lean).

### A finite formula for every negative power

The preceding calculation extends to all $m\ge1$ simultaneously.
Its Lean namespace is `LogMean.Post.Laurent`. Keep $z=2u(1-u)^2$,
$|u|<1/40$, and let $P_m$ be the Taylor polynomial through degree
$m$ of $-C(z)^{-m}/m$ at zero. Then
[all_negative_powers](MandelbrotArea/RadialSumLogLaurentAll.lean)
proves
$$
 \boxed{\displaystyle
 \sum_{p(U)>1}\big(a_U^{-m}-y_U(z)^{-m}\big)=
 \left(\frac2z\right)^m\!\left(-(1-u)^m-mP_m(z)\right)-B_m(z).}
$$
The value at $z=0$ is zero. Here $B_m$ is rational and uses a finite
recursion given below. Both sides depend on $m$. The Lean argument
to `all_negative_powers` is $m-1$.

Use the scaled coefficients $J_n(c)$ above and $r=1+cr^2$, $r(0)=1$.
With $r_j=[c^j]r$ define polynomials of degree at most $j+1$ by
$$
 N_j(z)=[c^j]\left(1+\sum_{n=0}^j
  (J_{n+1}(c)-2r(c)J_n(c))z^{n+1}\right).
$$
The two finite recursions are
$$
 \begin{aligned}
 U_j(z)&=\frac{N_j(z)+2z\sum_{i<j}r_{j-i}U_i(z)}{1-2z},\\
 B_j(z)&=\frac{jU_j(z)-\sum_{i<j} B_i(z)U_{j-i}(z)}{U_0(z)},
 & U_0(z)&=\frac{1-3z/2}{1-2z}.
 \end{aligned}
$$
In particular only the first $m+1$ steps of the scaled critical
orbit are needed, independent of the infinitely many periods in
the sum. The powers of $(1-2z)$ and $(1-3z/2)$ in the denominators
do not vanish on the indicated disk.

To verify the truncation, $Y_n-r$ vanishes to order at least $n$
at $c=0$. Thus $J_{n+1}-2rJ_n$ also vanishes to order at least $n$.
See [stable](MandelbrotArea/RadialSumLogLaurentScale.lean) and
[part_coeff](MandelbrotArea/RadialSumLogLaurentNumerator.lean).
Write $\mathcal J(c,z)=\sum_{n\ge0}J_n(c)z^n$ as a bivariate formal
series. Then $U_j=[c^j]\mathcal J$ and
$B_j=[c^j](c\partial_c\mathcal J)/\mathcal J$ with coefficient
extraction applied to the whole quotient.
[Commuting Euler derivatives](MandelbrotArea/RadialSumLogLaurentEuler.lean),
[response_eq](MandelbrotArea/RadialSumLogLaurentBivariate.lean) and
[trace_coeff](MandelbrotArea/RadialSumLogLaurentDual.lean) give
$m[c^m]A_n(c)=n[z^n]B_m(z)$.
Finally [main_fixed](MandelbrotArea/RadialSumLogLaurentCubic.lean)
removes the fixed-point branch by inversion of the cubic, and
[formula and sum_identity](MandelbrotArea/RadialSumLogLaurentFormula.lean)
prove the coefficient identity and sum it. The proof of
[rational_expression and quotient](MandelbrotArea/RadialSumLogLaurentQuotient.lean)
also gives $P,D\in\mathbb Q[X]$ for each $m$ such that the sum is
$P(u)/D(u)$ with $D(u)\ne0$ on $0<|u|<1/40$. This closes a family of
all-period holomorphic evaluations. The squared norms still need a
diagonal selection within each period.

## The original multiplier up to the boundary

The displacement sums can also be evaluated at the original
multiplier, including the actual attachment points. Write
$$
 D_{j,p}(w)=\sum_{U:p(U)=p}
       \big(g_U(w)^{-j-1}-a_U^{-j-1}\big)
 \quad (p>1,\ j\ge0).
$$
The two lowest [endpoint evaluations](MandelbrotArea/RadialSumLogCommonExamples.lean)
are
$$
 \sum_{p>1}D_{0,p}(1)=-\frac12,\qquad
 \sum_{p>1}D_{1,p}(1)=-\frac54.
$$
Every such endpoint is rational. The series converge absolutely after
grouping each exact period. We do not claim absolute convergence over
individual components at the boundary.

Here is a finite formula for all orders in the Lean namespace
`LogMean.Common`. Use $J_m(c)$ from the scaled critical orbit above.
Calculate $T_m(c)$ through order $j+1-m$ by truncating the recursion
$$
 T_m=mJ_m-\sum_{i<m}T_iJ_{m-i}.
$$
Let $A_{j,0}=0$. For $m>0$ set
$$
 A_{j,m}=
 \frac{j+1}{m}[c^{j+1-m}]T_m(c)-
 2^{-m}\binom{m+2j+1}j
$$
with the first term zero if $m>j+1$. With $x=z/2$,
[response](MandelbrotArea/RadialSumLogCommonEndpoint.lean) and
[arithmetic](MandelbrotArea/RadialSumLogCommonArithmetic.lean) give,
for $0<|z|\le1$,
$$
 \boxed{\displaystyle
 \sum_{p>1}D_{j,p}(z^p)=
 \sum_{m=1}^{j+1} A_{j,m} z^m-
 \frac{(1-x)^{-j-1}-\sum_{i=0}^{2j+2}\binom{i+j}j x^i}{x^{j+1}} .}
$$
At zero the sum vanishes. This reads the entire family directly from a
finite Taylor calculation at the center of the main component.

A stronger cancellation makes the endpoint argument possible. Define
$R_j(p,k)=[w^k]D_{j,p}(w)$ and, for $n\mid m$,
$A_j(n,m)=\sum_{p\mid n,\,p>1}R_j(p,m/p)$.
Then $A_j(m,m)=A_{j,m}$ and the earlier return $n$ already gives the
full answer as soon as $n>j+1$. Namely
[powers](MandelbrotArea/RadialSumLogCommonInverse.lean) gives
$$
 A_j(n,m)=-2^{-m}\binom{m+2j+1}j,\qquad j+1<n,\quad n\mid m .
$$
The [binary gap](MandelbrotArea/RadialSumLogCommonPowers.lean) applies
to the $(m/n)$th power of every inverse multiplier. Subtracting the
repelling fixed point leaves the same Taylor coefficients as at
return $m$. The [period filter](MandelbrotArea/RadialSumLogCommonFiltered.lean)
implements that subtraction.

For $n\le j+1$ only finitely many families of repelling points occur.
At $c=0$ the inverse multiplier for return $n$ is $2^{-n}$.
[Local Cauchy estimates](MandelbrotArea/RadialSumLogCommonShrink.lean)
therefore bound $|A_j(n,m)|$ by $B_j(3/4)^m$ uniformly for all
$n\mid m$. At larger $n$ the same estimate follows by the preceding
cancellation and the single fixed-point branch. [Möbius inversion](MandelbrotArea/RadialSumLogCommonDivisor.lean)
gives
$$
 R_j(p,k)=\sum_{n\mid p}\mu_{\rm ar}(p/n)A_j(n,pk),
 \qquad |R_j(p,k)|\le p B_j(3/4)^{pk}.
$$
In particular every $R_j(p,k)$ vanishes when
$\mu_{\rm ar}(p/n)=0$ for each divisor $n\le j+1$ of $p$.
The estimate gives [absolute convergence](MandelbrotArea/RadialSumLogCommonAbsolute.lean)
and hence [summation on the closed disk](MandelbrotArea/RadialSumLogCommonBoundary.lean).
This controls the sums of chart coefficients, including those at the
boundary. It still leaves their squared magnitudes to determine.

### Rational contact sums at every attachment order

There is a separate finite formula after averaging each period at
**all** the $q$th roots, with $q$ fixed independently of $p$. Put
$$
 H_{j,q}(z)=\frac{1}{q}\sum_{p>1}\sum_{w^q=1}D_{j,p}(z^p w).
$$
For $q\ge1,\ |z|\le1$ define $x=z/2$ and
$$
 \begin{aligned}
 B_0(r)&=1/(1-x^q),\\
 B_{i+1}(r)&=\frac{\binom r{i+1}+x^q\sum_{a=0}^{q-1}B_i(r+a)}
 {1-x^q}.
 \end{aligned}
$$
By [rotations](MandelbrotArea/RadialSumLogCommonTurns.lean),
$$
 H_{j,q}(z)=\sum_{m=1}^{j+1} A_j(m,qm) z^{qm}
       -x^{q(j+2)} B_j\big(q(j+2)+2j+1\big).
$$
The first term uses only periods through $j+1$.
[Polynomial division](MandelbrotArea/RadialSumLogCommonRows.lean)
computes every $R_j(p,k)$ rationally by applying the inverse-power
operation in $\mathbb Q[X]/(P_p)$ to the multiplier chart jets.
[Rotation averaging](MandelbrotArea/RadialSumLogCommonRotations.lean)
keeps Taylor orders divisible by $q$. The
[filtered series](MandelbrotArea/RadialSumLogCommonFilteredSeries.lean)
and the earlier trace cancellation leave a tail of binomial terms on
an arithmetic progression. The [recursion for $B_i$](MandelbrotArea/RadialSumLogCommonBinomial.lean)
sums this tail.

Take $q>1$, restrict $w$ to exact order $q$ and write $V=V(U,w)$ for
the corresponding satellite child of $U$. For each $p>1$ use the sum
over $U$ of period $p$ and all these $w$, denoted $\sum_{U,w}$.
[contacts](MandelbrotArea/RadialSumLogCommonContacts.lean) and
[incoming_sum](MandelbrotArea/RadialSumLogCommonIncoming.lean) give
$$
 \begin{aligned}
 \sum_{p>1}\sum_{U,w} \big(g_V(1)^{-j-1}-a_U^{-j-1}\big)
 &=\sum_{d\mid q}\mu_{\rm ar}(q/d)d H_{j,d}(1),\\
 I_j(q):=\sum_{p>1}\sum_{U,w}
      \frac{p(V)g'_V(1)}{g_V(1)^{j+2}}
 &=\frac{\sum_{d\mid q}\mu_{\rm ar}(q/d)d H'_{j,d}(1)}{q(j+1)} .
 \end{aligned}
$$
The formulas use $g_V(1)=g_U(w)$ and
$q^2 g'_V(1)=-w g'_U(w)$. They are rational, including the
[differentiated expression](MandelbrotArea/RadialSumLogCommonRates.lean).
The derivative exchange uses
[normal convergence](MandelbrotArea/RadialSumLogCommonDerivative.lean)
of the compressed coefficient series past $1$ and the
[absolute sum](MandelbrotArea/RadialSumLogCommonWeighted.lean)
after grouping periods. The [angular derivatives](MandelbrotArea/RadialSumLogCommonVelocity.lean)
are taken at the original multiplier.

For example [at the first order](MandelbrotArea/RadialSumLogCommonReciprocalSpeed.lean)
$$
 H_{0,d}(1)=-\frac1{2^d(2^d-1)},\qquad
 H'_{0,d}(1)=-\frac{d(2^{d+1}-1)}{2^d(2^d-1)^2}.
$$
The order variable has its own cancellation. Set
$I_j(1)=H'_{j,1}(1)/(j+1)$. The
[divisor identity and bound](MandelbrotArea/RadialSumLogCommonDecay.lean)
give
$$
 \sum_{q\mid n}q(j+1)I_j(q)=n H'_{j,n}(1),\qquad
 |H'_{j,n}(1)|\le C_j n(3/4)^n \quad(n>0).
$$
This yields a finite value after [Lambert summation](MandelbrotArea/RadialSumLogCommonLambert.lean)
and [taking the limit](MandelbrotArea/RadialSumLogCommonDamped.lean).
For each fixed $q>1$ the factor in front of $I_j(q)$ tends to one,
and
$$
 \lim_{\substack{z\to1\\|z|<1}}
 \sum_{q>1} \frac{q(1-z)z^q}{1-z^q}\,I_j(q)
 =-\frac{H'_{j,1}(1)}{j+1}.
$$
For $j=0$ the limit is $3/2$. [The series of absolute values diverges](MandelbrotArea/RadialSumLogCommonDivergence.lean)
whenever $H'_{j,1}(1)\ne0$, since on prime $q$ one has
$(j+1)I_j(q)=H'_{j,q}(1)-H'_{j,1}(1)/q$.
The limit thus specifically concerns these Lambert weights.

While these formulas use the genuine contact locations and velocities,
they give signed sums. Squaring a summed velocity would introduce all
off-diagonal pairs absent from the area.

### Pairings of the complete traces

Some quadratic sums across all periods are rational as well. For
$j,i\ge0$, $q,d>0$ and $P\in\mathbb Q[X]$ consider
$$
 \mathcal E=\sum_{m\ge0}P(m) A_j(m,qm)\overline{A_i(m,dm)} .
$$
Let $\rho=2^{-q-d}$ and
$$
 G(X)=P(X)\binom{qX+2j+1}j\binom{dX+2i+1}i .
$$
Above $m=\max(i,j)+1$ the summand equals $G(m)\rho^m$.
The [power sums](MandelbrotArea/RadialSumLogCommonPairBasis.lean)
are finite combinations of
$\sum_{\ell=0}^k S(k,\ell)\ell!\rho^\ell/(1-\rho)^{\ell+1}$
for the Stirling numbers of the second kind. The
[energy_sum, energy_rational and dirichlet](MandelbrotArea/RadialSumLogCommonPairEnergy.lean)
theorems give a rational value for $\mathcal E$, including each
Dirichlet norm $\sum_m qm|A_j(m,qm)|^2$. For example
$$
 \sum_{m\ge0}qm\,|A_0(m,qm)|^2
 =q\left(\frac{4^{-q}}{(1-4^{-q})^2}-4^{-q}\right),
$$
which is $7/36$ at $q=1$. These are the norms of $H_{j,q}$, the
period sums of the displacements. They include products of entries from
different components in the same row. The area computation requires
isolating the diagonal terms.

## A rational product at the endpoint $-2$

The periods can also be combined after translating every parameter
by $2$. In the namespace `LogMean.Post.Potential`,
[all_tip_ratios](MandelbrotArea/RadialSumLogPotentialTipProduct.lean)
proves that for $|u|<1/300$, $z=2u(1-u)^2$,
$$
 \boxed{\displaystyle
 \prod_{p(U)>1}\frac{y_U(z)+2}{a_U+2}
   =\frac{1+u(1-u)/2}{(1+z/2)(1-z/4)}.}
$$
The local logarithms are absolutely summable. The proof needs
uniform control since $-2$ is an accumulation point of centers.

For a pole $\xi$ distinct from every center, write $K_n(\xi)$ for
the sum of the inverse multipliers of period dividing $n$, excluding
the two fixed points, with meromorphic continuation at collisions.
For $n\ge1$, put
$$
 Q_n(\xi)=\sum_{1<p\mid n}\sum_{p(U)=p}
  [t^{n/p}]\log\!\left(\frac{\xi-G_U(t)}{\xi-a_U}\right).
$$
Taking a [divided difference](MandelbrotArea/RadialSumLogPotentialDifference.lean)
and using [inversion](MandelbrotArea/RadialSumLogPotentialMovement.lean),
[coefficient](MandelbrotArea/RadialSumLogPotentialResolvent.lean) yields
$$
 nQ_n(\xi)
  =n[z^n]\log\!\left(1-\frac{zC(z)}{2\xi}\right)
    +\xi^{-n}(1-2^{-n}-K_n(\xi)).
$$
With $x^2+\xi=x$ and $x\ne1-x$, the same module gives
$K_n(\xi)=[t^n]tH_\xi'(t)/H_\xi(t)-(2x)^{-n}-(2(1-x))^{-n}$.
At $\xi=-2$ the critical orbit is $0,-2,2,2,\dots$,
so [tip_series and tip_coeff](MandelbrotArea/RadialSumLogPotentialTip.lean)
give
$$
 H_{-2}(t)=\frac{1-t/2}{1-t/4},\qquad
 K_n(-2)=-2^{-n}-(-2)^{-n},\qquad
 Q_n(-2)=[z^n]\log\!\frac{1+zC(z)/4}{(1+z/2)(1-z/4)} .
$$
For every $|\xi|\ge2$ avoiding the centers,
[Schwarz's lemma](MandelbrotArea/RadialSumLogPotentialSchwarz.lean)
gives $2|y_U(z)-a_U|\le|\xi-a_U|$ for $|z|<1/16$.
[Cauchy's estimate](MandelbrotArea/RadialSumLogPotentialDisk.lean)
bounds the $n$th logarithmic coefficient in absolute value by $32^n$.
[Only periods dividing $n$ contribute](MandelbrotArea/RadialSumLogPotentialLacunary.lean),
at most $2^n$ centers. [Absolute convergence](MandelbrotArea/RadialSumLogPotentialSeries.lean)
and [summation by degree](MandelbrotArea/RadialSumLogPotentialFull.lean)
hold for $|z|<1/64$. Analytic continuation of the cross-multiplied
identity to $|z|<1/128$ proves the displayed product. The dependence
on $\xi$ still gives holomorphic traces. Recovering the area requires
pairing the two factors belonging to the same component.

### Original multipliers at every point of the closed disk

The next evaluation in `TracePair.Chebyshev` uses the actual charts
$g_U$, including their values at roots of unity. Let $q\ge1$,
$|z|\le1$, and set
$$
 A=4^{-q},\quad C=2^{-q},\quad D=\mathbf1_{2\mid q}\,2^{1-q},
 \qquad J(t)=\frac{t}{1-t}.
$$
For each period $p$ write $u=z^p w$ in the product and sum over
$w^q=1$. [all and roots_product](MandelbrotArea/RadialSumChebyshevEndpoint.lean)
and [rates](MandelbrotArea/RadialSumChebyshevRate.lean) give
$$
 \boxed{\displaystyle
 \prod_{p\ge1}\prod_{w^q=1}\prod_{U:p(U)=p}
   \frac{2+g_U(u)}{2+a_U}
 =\frac{(1-Az^q)(1-Dz^q)}{1-Cz^q},}
$$
$$
 \frac1q\sum_{p\ge1}\sum_{w^q=1}\sum_{U:p(U)=p}
   \frac{p\,u\,g'_U(u)}{-2-g_U(u)}
 =J(Az^q)-J(Cz^q)+J(Dz^q).
$$
The logs and rates converge absolutely after grouping by period and
averaging over the roots. At $z=1$ the product equals $(1+C)(1-D)$.
For $q=z=1$ the product is $3/2$ and the sum is $-2/3$.

Here is the mechanism behind the finite answers. For $n>0$ put
$S_{n,q}(c)=\sum_{f_c^n(x)=x}((f_c^n)'(x))^{-q}$.
The [orbit calculation](MandelbrotArea/RadialSumChebyshevOrbit.lean)
at $c=-2$ gives
$$
 ((f_c^n)'(x))^2(x^2-4)=4^n(x^2-4),\qquad
 S_{n,q}(-2)=A^n-C^n+D^n.
$$
The exceptional fixed point $2$ has multiplier $4^n$. For the odd
powers the inverse first moment fixes the signed count of the other
multipliers. The [resolvent formula](MandelbrotArea/RadialSumChebyshevResolution.lean)
above extends to every $|c|\ge2$, where all multipliers have modulus
at least $2^n$, including on the boundary. Use
[primitive_deriv and primitive_series](MandelbrotArea/RadialSumChebyshevLog.lean)
with [product](MandelbrotArea/RadialSumChebyshevProduct.lean) to write
the normalized logarithm of the period-$p$ product at $u$ as
$$
 \frac1p\sum_{x:\operatorname{per}(x)=p}
    \log\left(1-\frac{u}{(f_c^p)'(x)}\right).
$$
After [projection](MandelbrotArea/RadialSumChebyshevAngular.lean)
onto multiples of $q$, the coefficient of $z^{qn}$ over all periods
is $-S_{n,q}(c)/n$. The velocity sum similarly has coefficient
$S_{n,q}(c)$. To justify reordering even on $|z|=1$, write
$S_{n,q}(c)=\sum_{p\mid n}S^{\rm exact}_{p,nq/p}(c)$ using only
exact period $p$ in the smaller trace.
[divisor_bound](MandelbrotArea/RadialSumChebyshevIndex.lean) bounds
the sum of the moduli on the right by $2(n+1)(3/4)^n$.
Now [sum_logs](MandelbrotArea/RadialSumChebyshevTotal.lean) gives the
product and [rotation_series](MandelbrotArea/RadialSumChebyshevRotations.lean)
gives the velocity sum. The kernel $(-2-g_U(u))^{-1}$ in this sum
is holomorphic in $g_U(u)$. Evaluating the corresponding sum for
$\overline{g_U(u)}$ weighted as in the area quadrature remains open.

## A finite mean across all Taylor orders

The following is a different decomposition from the affine one.
It separates the part computed by holomorphic traces from two
nonnegative residuals. Its Lean namespace is `Tip`.

For $n\ge0$ take $m=n+3$ and form a row with $2^{m-1}$ entries,
one per component $U$ whose period $p$ divides $m$. For $k=m/p$
write
$$
 Z_{n,U}=\frac{1}{k\,4^{n+1}}[w^{k-1}]
       g_U(w)^n(g_U(w)+2)g'_U(w).
$$
The trace calculation [trace_zero and channel_zero](MandelbrotArea/RadialSumTipTrace.lean)
gives $\sum_U Z_{n,U}=0$. It uses the two degrees $n,n+1$ in
[the power moments](MandelbrotArea/TraceAssembly.lean).
The factor $c+2$ has a specific purpose. For the period-two chart
$g(w)=-1+w/4$ one needs the middle coefficient of
$(-1+w/4)^n(1+w/4)$ with $n$ odd. It vanishes by binomial symmetry.
The main cardioid contributes $(n-1)/(32\cdot 8^n)$ by extracting
a coefficient of $g(w)=w/2-w^2/4$. Both are proved in
[TipPowers](MandelbrotArea/RadialSumTipPowers.lean), using
[Quiet Replication's period-two formula](MandelbrotArea/RadialSumEven.lean).

Put $z_{n,U}=Z_{n,U}$ for $p\ge3$ and $z_{n,U}=0$ otherwise. The
mean $\mu_n$ of this whole row and the sum of squared norms of
all its constant projections are therefore
$$
 \mu_n=\frac{1-n}{128\cdot16^n},\qquad
 \sum_{n\ge0}2^{n+2}\mu_n^2
 =\sum_{n\ge0}\frac{(n-1)^2}{4096\cdot128^n}
 =\frac{4001}{8\cdot127^3}.
$$
This evaluates one projection which involves every period $p\ge3$
and every order $k\ge1$ in the tested derivatives. See
[signals, decompose and masses](MandelbrotArea/RadialSumTipMean.lean).

For a component with $p\ge3$ put
$B_U=|U|-\pi\sum_{n:\ p\mid n+3}|Z_{n,U}|^2$, and put $B_U=0$
otherwise. The inequality
$$
 \pi|Z_{n,U}|^2\le \frac{9}{16}\,4^{-n}|U|
$$
follows by Cauchy estimates and Cauchy–Schwarz in the Taylor
convolution. Here $|c+2|\le3$ on $M$ follows from $|c(c+1)|\le2$.
See [channel_bound](MandelbrotArea/RadialSumTipUpper.lean).
In particular $B_U\ge |U|/4$ for $p\ge3$. Write
$V_n=\sum_{U:\ p\mid n+3}|z_{n,U}-\mu_n|^2$.
[unweighted_sum and variance_tail](MandelbrotArea/RadialSumTipVariance.lean) give
$$
 -\tfrac12\sum_w R(w)
 =\frac{7\pi}{16}+\frac{4001\pi}{8\cdot127^3}
    +\pi\sum_{n\ge0} V_n +\sum_U B_U,\qquad
 \pi\sum_{n\ge N} V_n\le
 \frac{3}{4^{N+1}}\left(|H|-\frac{7\pi}{16}\right).
$$
Both remainders are absolutely summable. Every variance is a finite
sum using finitely many Taylor coefficients. A finite evaluation still
requires the variations within the rows and the remaining chart
energies. The geometric estimate only controls the former.

## A formula using only two integer polynomials

A particularly simple sequence uses neither the choice of primes
nor the grid search. For $m\ge1$ and $d\in\{16,256\}$ form
$$
 P_{m,d}(c)=\operatorname{Res}_z\left(
 f_c^m(z)-z,\ \big[d(f_c^m)'(z)\big]^m-1\right),\qquad f_c(z)=z^2+c .
$$
Starting from $Z=z,V=1$, repeat $(Z,V)\gets(Z^2+c,2ZV)$ simultaneously
$m$ times to get the two inputs $Z-z$ and $(dV)^m-1$.
In the next statistic count every **distinct** complex zero once,
regardless of multiplicity.
$$
 D_m=\frac1m\left(
 \sum_{P_{m,16}(c)=0}|c|^2-\sum_{P_{m,256}(c)=0}|c|^2\right).
$$
In the nested namespace `Spectrum`,
[normalized and unweighted](MandelbrotArea/RadialSumProfile.lean) prove
$$
 \boxed{\displaystyle |H|=\frac{\pi}{2\log 16}\lim_{n\to\infty}D_{n!},
 \qquad \sum_{|w|=1}R(w)=-\frac{\pi}{\log 16}\lim_{n\to\infty}D_{n!}.}
$$
Only the two polynomial recursions, resultants and roots enter $D_m$.
Each $D_m$ is algebraic. No unknown parameters or analytic continuation
widths enter the sequence. Its growth in polynomial degree makes direct
evaluation expensive.

For $T_m=\{c:\exists z,\ f_c^m(z)=z,\ |(f_c^m)'(z)|<1\}$, the
[stronger approximation](MandelbrotArea/RadialSumUniform.lean) is
$$
 D_m-\frac{2\log 16}{\pi}|T_m|\longrightarrow0
 \quad (m\to\infty).
$$
In particular, for fixed $a>0$ along $m=aq$ with $q$ tending to infinity
through primes, the limit of $D_m$ is $(2\log16)|T_a|/\pi$.
More generally, [profile](MandelbrotArea/RadialSumProfile.lean)
only needs $m\to\infty$ and eventual agreement with the divisibility
pattern of $a$ at each fixed positive integer. Factorials similarly
select all positive periods.

### Proof of the approximation

For $p\mid m$ set $k=m/p$. Every component $U$ of period $p$ contributes
exactly $km$ parameter roots
$$
 g_U(\rho_k(x)w),\qquad w^{km}=1,\qquad
 x=\log d,\quad \rho_k(x)=e^{-x/k}.
$$
Indeed the multiplier of the $m$-fold iterate is the $k$-th power of the
cycle multiplier. Since $d>1$ the cycle attracts. The component and
multiplier are unique. These facts prove the distinct-root count in
[Fibers](MandelbrotArea/RadialSumFibers.lean),
[Resultant](MandelbrotArea/RadialSumResultant.lean) and
[scatter_eq](MandelbrotArea/RadialSumNodes.lean).

Write $g_U(z)=\sum_i b_i z^i$. Replacing the discrete mean of
$|g_U(\rho_k(x)w)|^2$ by its angular mean gives
$\sum_i|b_i|^2e^{-2ix/k}$, where $i$ is a nonnegative integer.
For $x\ge\log16$ the total error after multiplying each mean by $k$
and adding all components is at most $288m^3/2^m$. To see this, only
terms with $i+j\ge km$ can contribute an error in the double series.
Insert the weight $s=e^{(\log 4)/k}$ so that $s^{km}=4^m$.
Each $|b_i|\le6$, and
$\sum_i(s\rho_k(x))^i\le2k$. The error per component is thus
at most $2\cdot6^2 k(2k)^2/4^m$. At most $2^{m-1}$ components occur,
by counting the centers among the zeros of $f_c^m(0)$. See
[alias_bound](MandelbrotArea/RadialSumParseval.lean) and
[mesh_error](MandelbrotArea/RadialSumAliasing.lean).

For $x=\log16$ the component's contribution to the difference of
the angular means, including the factor $k$, is
$$
 \sum_{i\ge1}|b_i|^2 k\big(e^{-2ix/k}-e^{-4ix/k}\big).
$$
Each term is between $0$ and $2ix|b_i|^2$, and tends to the latter
as $k\to\infty$. The sum of the upper bounds is $2x|U|/\pi$.
[Dominated convergence](MandelbrotArea/RadialSumMellin.lean) first applies
over $i$, then over all components. In the second application put the
error equal to zero if $p\nmid m$. At every fixed $p$ the error tends
to zero whether or not $p\mid m$ eventually. This proves the stronger
approximation even for sequences of $m$ along which the areas oscillate.

### Exact supremum with no correction term

For every positive $m$, [below_test](MandelbrotArea/RadialSumDiscount.lean)
proves the strict inequality
$$
 D_m < \frac{2\log16}{\pi}|T_m|
       \le \frac{2\log16}{\pi}|H|.
$$
Combining this with the factorial subsequence gives
[supremum and unweighted_sup](MandelbrotArea/RadialSumDiscount.lean),
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)=-\frac{\pi}{\log16}\sup_{m\ge1}D_m .}
$$
Lean takes the supremum from $m=0$ with $D_0=0$, which has no effect.
The supremum still ranges over unbounded degrees.

For the sharper estimate, use $|b_i|\le2$. This follows from
$g_U(\overline{\mathbb D})\subseteq M$ and Cauchy's estimate. Set
$q=km$ and $\rho=d^{-1/k}$. The diagonal terms are exact and the
remaining error is at most
$$
 4\sum_{i,j\ge0}\rho^{i+j}
   (\mathbf1_{i\ge q}+\mathbf1_{j\ge q})
     =\frac{8\rho^q}{(1-\rho)^2}.
$$
For $d\ge16$ one has $(1-\rho)^{-1}\le9k/8$. Including the factor $k$
and counting all components, the error in the difference is bounded by
$$
 2^{m-1}\,11m^3(16^{-m}+256^{-m})<\frac6{m+4}.
$$
These estimates are [exact_alias](MandelbrotArea/RadialSumSharp.lean) and
[sharp_mesh, paired_error](MandelbrotArea/RadialSumGap.lean).
On the other hand the deficit of the angular means relative to
$(2\log16)|T_m|/\pi$ is at least
$$
 (1-e^{-2(\log16)/m})\frac{2\log16}{\pi}|T_m|
 \ \ge\ \frac4{m+4}\cdot\frac32 .
$$
The first inequality uses $k\le m$ and $i\ge1$ in the exponential
weight. The second uses $\log16>2$ and the main cardioid
$T_1\subseteq T_m$ of area $3\pi/8$. This deficit absorbs the entire
quadrature error.

### Every direction is visible in the same data

For $|w|=1$, let
$$
 C_N(w)=\frac1N\sum_{m=0}^{N-1}D_m\bar w^m,\qquad
 I(w)=\sum_{p:\,w^p=1}\frac{A_p}{p}.
$$
Here $D_0=0$, and the series for $I$ uses $p\ge1$.
[listen_limit and all_radii](MandelbrotArea/RadialSumExtract.lean) prove
$$
 \lim_N C_N(w)=\frac{2\log16}{\pi}I(w),\qquad
 R(w)=\frac{\pi}{\log16}\lim_N(C_N(w)-C_N(w^2)).
$$
In fact $|T_m|=\sum_z I(z)z^m$ for $m>0$ by the finite root filter.
The sum is absolutely convergent and $\sum_z I(z)=|H|$
by [expansion and intensity_total](MandelbrotArea/RadialSumTones.lean).
[Frequency extraction](MandelbrotArea/RadialSumFourier.lean) uses
the Cesàro mean of $(z\bar w)^m$ and dominated convergence.
The replacement of $(2\log16)|T_m|/\pi$ by $D_m$ in this mean
is valid by the vanishing discrepancy proved above.

There is an obstruction to summing these algebraic numbers by finding
a linear recurrence. For any finite set $J$ and complex polynomials
$P_j$, [no_polynomial](MandelbrotArea/RadialSumIndependent.lean) proves
$$
 \sum_{j\in J} P_j(m)D_{m+j}\longrightarrow0
 \quad\Longrightarrow\quad \forall j\in J,\ P_j=0.
$$
After dividing by the largest power of $m$, write $b_j$ for the limit
of the normalized coefficient at each shift. The shifted Fourier
means show that $\sum_j b_j w^j=0$ at every root of unity, since
$I(w)>0$ at each one. Infinitely many zeros force all $b_j$ to vanish.
This contradicts the choice of the degree for any nontrivial relation.

### Nonlinear recurrences face the same obstruction

For distinct nonnegative shifts $J_i$ let $x_m=(D_{m+J_i})_i$.
If $G_0,\ldots,G_d$ are real analytic on the entire coordinate space,
[no_analytic_recurrence](MandelbrotArea/RadialSumDifference.lean) proves
$$
 \sum_{k=0}^d m^k G_k(x_m)\longrightarrow 0
 \quad\Longrightarrow\quad G_0=\dots=G_d=0.
$$
In particular no fixed finite polynomial recurrence can generate
$D_m$, even after discarding finitely many terms.

For the proof write $v(a)=(2\log16)|T_a|/\pi$. Call a positive integer
tuple $(a_i)_i$ attained if along some $m\to\infty$, the divisibility
pattern of each $m+J_i$ eventually agrees with that of $a_i$ at every
fixed positive divisor. Such a sequence gives $x_m\to(v(a_i))_i$ by
[Attained.limit](MandelbrotArea/RadialSumAccumulation.lean). Dividing
by $m^d$ shows that $G_d$ vanishes at every such vector.

* The tuple $a_i=1+J_i$ is attained along $m=n!+1$.
* For any sufficiently large prime $q$, multiply just one entry
  $a_j$ by $q$. The new tuple remains attained. To preserve all
  divisibility tests prime to $q$, keep the old residue modulo the
  product of the numbers through $n$ prime to $q$. Also impose
  $m+J_j\equiv q\pmod{q^2}$. The Chinese remainder theorem allows
  both conditions, and $q$ can divide no other $m+J_i$.
  See [enlarge](MandelbrotArea/RadialSumResidue.lean).
* As these primes tend to infinity, $v(a_jq)\to v(a_j)$.
  The additional exact-period layer of period $a_jq$ has positive
  area, so each value is strictly larger. By one-variable analytic
  uniqueness $G_d$ still vanishes if this coordinate is changed
  arbitrarily. [propagate](MandelbrotArea/RadialSumRigidity.lean)
  repeats this argument until every coordinate is free.

Now descend on the degree. This rules out a family of strategies
for summing $D_m$. It leaves open a closed form for its supremum.

## One fixed multiplier in every prime-period component

Write $g_U$ for the inverse multiplier map of a component $U$, continued
across the unit circle. Put $r_U=g_U(1)$ and $v_U=g'_U(1)$. For **every
prime $q$**, [prime](MandelbrotArea/RadialSumPrime.lean) gives
$$
 \boxed{\displaystyle \sum_{\mathrm{period}(U)=q}
                   \overline{r_U}\,v_U=-\frac{3}{8q}.}
$$
The Lean sum includes a factor $\pi$ on both sides. In particular the
series of these incoming terms over all components fails to converge
absolutely, even if each entire period is summed first.
[roots_diverge and shells_diverge](MandelbrotArea/RadialSumDivergence.lean)
use Euler's divergence of the prime reciprocal sum.

## The cancellation law

A mark is a component $U$ of period $p\mid n$ and a multiplier
$w^{n/p}=1$. To it attach a point $g_U(w)$ and the scaled velocity
$p^2 w g'_U(w)$. Then for $n>0$ and any $h:\mathbb C\to\mathbb C$,
[cancellation](MandelbrotArea/RadialSumPairing.lean) says
$$
 \boxed{\displaystyle
 \sum_{p\mid n}p^2\sum_{\mathrm{period}(U)=p}
       \sum_{w^{n/p}=1} w g'_U(w)h(g_U(w))=0.}
$$

1. When $w\ne1$ has order $d$, the [attached satellite](MandelbrotArea/AllSatellites.lean)
   $V$ has period $pd$. The mark $(V,1)$ has the same point and opposite
   velocity, by [the derivative identity](MandelbrotArea/SatelliteContact.lean).
2. Conversely, if $g'_V(1)\ne0$, a shorter cycle occurs at that point.
   If the period did not drop, differentiating the periodicity equation
   would give $g'_V(1)\sum_{i=1}^{\mathrm{period}(V)}1/(f^i)'(z)=0$
   with nonzero sum at the marked parabolic point $z$. Thus every such
   mark has a parent, by [incoming](MandelbrotArea/RadialSumPrimitive.lean).
3. A point and a nonzero scaled velocity determine the entire mark.
   For small $t>0$, follow the straight line from the point in the
   direction opposite to that velocity. Its image under a local inverse
   of $g_U$ has derivative $-p^2w$ at zero, so lies inside the multiplier
   disk. Two marks with identical data give overlapping components.
   Injectivity there and continuity to the boundary identify both
   multipliers. See [unique](MandelbrotArea/RadialSumOrientation.lean).
   This makes the above pairing an involution after fixing zero velocities.

## The area quadrature

Define
$$
 S_p(q)=\frac{\pi}{q}\sum_{\mathrm{period}(U)=p}
   \sum_{w^q=1} w g'_U(w)\overline{g_U(w)} .
$$
Taking $h(c)=\pi\bar c$ gives $\sum_{p\mid n}pS_p(n/p)=0$.
For the cardioid $g_U(w)=w/2-w^2/4$, the summand without $\pi$ is
$(3-2w-\bar w)/8$ on the unit circle. Hence $S_1(q)=3\pi/8$ for $q>1$.
Taking $n$ prime proves the incoming formula above.

For each fixed $p$, [shell_limit](MandelbrotArea/RadialSumDivergence.lean)
gives $S_p(q)\to A_p$. Expand $g_U(w)=\sum_i c_i w^i$. The finite
[root average](MandelbrotArea/RadialSumGrid.lean) selects only $i=j$
when $i,j<q$. The diagonal contributes $\pi\sum_i i|c_i|^2=|U|$.
All remaining terms have $i+j\ge q$ and the analytic collar makes
their total [geometrically small](MandelbrotArea/RadialSumFlux.lean).
[exact_sample](MandelbrotArea/RadialSumChildren.lean) expresses the result
using just the incoming values $\pi\bar r_V v_V$ of $U$ and its children
at these angles.

For a prime $q>m$, define
$$
 D_m(q)=-q\sum_{p\mid m} p S_{qp}(m/p).
$$
The [prime shift](MandelbrotArea/RadialSumShift.lean) separates the
divisors of $qm$ into those with and without $q$. This gives
$$
 D_m(q)=\sum_{p\mid m}pS_p(qm/p)\longrightarrow\sum_{p\mid m}p A_p.
$$
The first expression samples only periods at least $q$.

## One sequence giving the full unweighted sum

At each $N$ choose a common continuation width $r>0$ through period $N$
as in [Collar](MandelbrotArea/AnalyticCollar.lean). It may be rational.
Put
$$
 s=1+r/2,\qquad x=s/(1+r),\qquad L=72\pi x/(1-x)^3.
$$
For $b_p$ the count of components of period $p$, choose any prime $q_N>N$
with
$$
 s^{q_N}\ge L\sum_{m=1}^N\sum_{p\mid m}p\, b_p .
$$
The [budget estimate](MandelbrotArea/RadialSumBudget.lean) is
$|S_p(q)-A_p|\,s^q\le b_p L$ for $p\le N$. It follows from
$|c_i|\le6/(1+r)^i$ and the product of the two geometric sums
$\sum i x^i$ and $\sum x^j$.

[available, readout_error and unweighted](MandelbrotArea/RadialSumWindows.lean)
prove existence of these choices and
$$
 \boxed{\displaystyle
 \sum_{|w|=1}R(w)=
 \lim_{N\to\infty}\frac{-2}{N}\sum_{m=1}^N D_m(q_N).}
$$
The mean of $D_m(q_N)$ differs by at most $1/N$ from
$$
 \frac1N\sum_{m=1}^N\sum_{p\mid m}p A_p
 =\sum_{p=1}^N\frac{p\lfloor N/p\rfloor}{N}A_p.
$$
The [counting proof](MandelbrotArea/RadialSumMean.lean) uses that the
last weights lie between zero and one and tend to one at each fixed
positive period. Dominated convergence gives $|H|$. **The $1/N$ bound
concerns only the quadrature error.** It gives no effective rate for
the remaining area tail. The finite choices here are existence results.

## Eliminating components, inverse functions and derivatives

For $p>0$ and a nontrivial root of unity $w$, let $X_{p,w}$ consist of
the solutions $(c,z)$ of
$$
 f_c^p(z)=z,\quad f_c^j(z)\ne z\ (0<j<p),\quad (f_c^p)'(z)=w.
$$
Here $f_c(z)=z^2+c$ and $(f_c^p)'$ differentiates in $z$. Set
$$
 J_p(c,z)=\det\frac{\partial(f_c^p(z)-z,\,(f_c^p)'(z))}{\partial(c,z)},
 \qquad
 T_p(w)=\frac1p\sum_{(c,z)\in X_{p,w}}
          \frac{w(1-w)\bar c}{J_p(c,z)}.
$$
All entries of the determinant are polynomial evaluations, by
[the tangent recurrence](MandelbrotArea/RegularCycle.lean).
The equations have exactly $p$ marks per component at this angle.
An analytic inverse at a mark gives an attracting cycle on the
inside of the multiplier disk. Its component determines the parameter
and [the derivative](MandelbrotArea/RadialSumVelocity.lean)
$(1-w)/J_p(c,z)$. The determinant is nonzero. All $p$ shifts of a
periodic point occur. To exclude extra marks for the same component,
take interior multipliers tending to $w$. The attracting cycle is
unique there, and the finite set of possible shifts survives in the
limit. The nonzero scaled velocity determines the component uniquely.

See [Realizes](MandelbrotArea/RadialSumRealizes.lean),
[labeling](MandelbrotArea/RadialSumMarked.lean) and
[count_marks, trace_eq](MandelbrotArea/RadialSumTrace.lean). The result
is $T_p(w)=\sum_{\mathrm{period}(U)=p}w g'_U(w)\overline{g_U(w)}$.
Both $c$ and $\bar c$ are algebraic over $\mathbb Q$ by elimination at
$w$ and $\bar w$, and $z$ is integral over the field of algebraic
numbers by the periodicity equation. Thus these traces are
[algebraic](MandelbrotArea/RadialSumAlgebraic.lean).

[Exact-order cancellation](MandelbrotArea/RadialSumMinimal.lean)
restricts each mark in the cancellation law to $p\,\mathrm{ord}(w)=n$.
Consequently even the singular multiplier $1$ is unnecessary, since
$$
 \frac{S_n(1)}\pi=
 -\frac1{n^2}\sum_{p\mid n}p^2
   \sum_{\substack{\mathrm{ord}(w)=n/p\\ w\ne1}}T_p(w),\qquad
 \frac{qS_n(q)}\pi=\frac{S_n(1)}\pi+\sum_{\substack{w^q=1\\w\ne1}}T_n(w).
$$

## A limit using only roots of large order

For the same primes $q=q_N$ as above, put
$$
 C(N,q)=\frac1{Nq}\sum_{m=1}^N\sum_{pk=m}\frac{p}{k}
              \sum_{\substack{w^{qk}=1\\ w^k\ne1}} T_p(w).
$$
All sampled multipliers have order divisible by $q$. Every $C(N,q)$
is algebraic. For the proof, subtract $S_p(k)/q$ from $S_p(qk)$.
Only the new angles remain, and the amounts subtracted sum to zero
after weighting each $p$ by $p$. This gives
$\pi C(N,q)=N^{-1}\sum_{m=1}^N D_m(q)$ exactly.
[large_order, rootsOnly_eq, algebraic and unweighted_roots](MandelbrotArea/RadialSumRemote.lean)
prove
$$
 \boxed{\displaystyle \sum_{|w|=1}R(w)=-2\pi\lim_{N\to\infty} C(N,q_N).}
$$

## Choosing the primes without continuation widths

[unweighted_explicit](MandelbrotArea/RadialSumControl.lean) proves the
same formula using $q_N=$ `resolution N`. No analytic data appear in this
choice. The proof of termination uses convergence from the analytic
argument above. Here are the exact tests for $N>0$.

1. Subdivide $[-3,3)^2$ into half-open squares of side $2^{-k}$.
   Set $r=2^{1-k}$. For each parameter corner $a$, dynamical corner $b$
   and $p\le N$, iterate $z_0=b$, $v_0=1$, $e_0=r$ and
   $$
    z_{j+1}=z_j^2+a,\quad v_{j+1}=2z_jv_j,\quad
    e_{j+1}=(2+|z_j|^2+|v_j|^2+2e_j)e_j+r .
   $$
   With $p>0$, certify the square at $a$ if **no** corner $b$ satisfies
   both $|z_p-b|\le e_p+r$ and $\big||v_p|-1\big|\le e_p$.
   A possible neutral periodic point would have norm at most $2$
   and would force both tests at some corner. The
   [orbit error bound](MandelbrotArea/Certificate.lean) and
   [detection lemma](MandelbrotArea/RadialSumDetect.lean)
   therefore exclude neutral parameters throughout a certified square.
2. The [boundary inclusion](MandelbrotArea/RadialSumBarrier.lean)
   $\partial H_p\subseteq\{c:\exists z,\ f_c^p(z)=z,\ |(f_c^p)'(z)|=1\}$
   makes the label of $a$ valid throughout this square. To label $a$
   as inside $H_p$, check that $f_a^p(z)-z$ has a root with multiplier
   of modulus less than $1$ and that none of the shorter positive
   periods passes that test. Write $L_p(k)$ for the sum of areas certified
   inside, and $\Delta_p(k)$ for the total uncertified area.
   [enclose and deficit_limit](MandelbrotArea/RadialSumLabels.lean)
   give $0\le A_p-L_p(k)\le\Delta_p(k)\to0$. In fact any point outside
   the neutral locus is eventually in certified squares, by compactness
   in $b$ and continuity as $r\to0$. The neutral locus has
   [area zero](MandelbrotArea/Neutral.lean).
3. With $\alpha_p=p\lfloor N/p\rfloor/N$, set
   $T=\sum_{p=1}^N\alpha_p L_p(k)$, $D=\sum_{p=1}^N\alpha_p\Delta_p(k)$.
   Use the [rational enclosures](MandelbrotArea/IntegerPi.lean)
   $l_k\le\pi\le u_k$ from `lowerPi` and `upperPi` divided by $4^k$.
   Take the first $k$ admitting a prime $N<q\le k$ for which
   $$
     D+|T-l_k C(N,q)|+(u_k-l_k)|C(N,q)|<\frac1N+\frac1{N+1},
   $$
   then the smallest such $q$.
   [sound, found and accuracy](MandelbrotArea/RadialSumControl.lean)
   prove termination and the bound
   $$
     \left|\pi C(N,q_N)-\sum_{p=1}^N\alpha_p A_p\right|
       <\frac1N+\frac1{N+1}.
   $$

The Lean definitions use noncomputable sets of algebraic solutions and
`Nat.find`. The result specifies finite tests and proves that a successful
depth exists. It supplies no optimized numerical implementation.

## Actionable gaps

The principal unresolved task is a finite evaluation of the paired nonlinear
corrections above, or equivalently the polynomial supremum.
The certified error controls quadrature through $N$ and leaves the
area tail open. Summing all incoming velocities first would require
controlling the divergence exhibited by the prime-period terms.
