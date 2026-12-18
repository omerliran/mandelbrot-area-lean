# The unweighted radial sum from polynomial roots

Let $A_p$ be the area of the attracting components of exact period $p$.
Write $H$ for their union over all $p$ and $R(w)$ for the scaled radial
limit of [Towers](Towers.md). The target is
$\sum_{|w|=1}R(w)=-2|H|$.

**Status.** Lean verifies a cancellation law, an explicit formula at every
prime period, and a limit recovering the full sum from the distinct zeros
of two integer polynomials at each step. The same statistics give an
exact supremum. A separate formula samples only multipliers of
arbitrarily high order. The primes in this limit
can be chosen by a terminating search on finite algebraic tests.
The limit still requires infinitely many terms. I have no finite
evaluation of the full sum in classical constants. No coverage assumption
or exceptional-area hypothesis is used here.

The Lean namespace is `MandelbrotArea.Periods.RadialSum`.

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

The principal unresolved task is evaluation of the resulting limit.
The certified error controls quadrature through $N$ and leaves the
area tail open. Summing all incoming velocities first would require
controlling the divergence exhibited by the prime-period terms.
