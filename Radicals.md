# A coefficient test for coverage on the real line

Fix a real infinitely renormalizable parameter $c$ and a real return
[`Row c q`](MandelbrotArea/ReturnOrder.lean). Let $a>c$ be its marked
center of period $q$. The namespace below is
`MandelbrotArea.Rigidity.Segment.Radical`.

**What is proved.** A comparison of consecutive integers, depending on
the signs of the critical orbit, suffices for [coverage](Towers.md).
The comparison holds unconditionally through an initial range whose
length grows at least linearly with $q$ for fixed $c$. The remaining
orders have no known uniform bound here. This does not settle coverage
on the real line or in the complex plane.

## The test

For $Q_j(t)=f_t^j(0)$, take the $q-1$ signs
$\epsilon_i=\operatorname{sgn}Q_{q-1-i}(a)$ in reverse order.
The [integer recurrence](MandelbrotArea/RadicalInteger.lean) can be
written using formal series in $x$. Start with $\Delta_0=P_0=1$.
Use the equations

$$
 H_i=x\Delta_i+H_i^2,\qquad H_i(0)=0,\qquad
 \Delta_{i+1}=1-\epsilon_i+2\epsilon_i H_i,\qquad
 P_{i+1}=P_i+4x\Delta_i P_{i+1}.
$$

The last step needs only $P_q$. Write $p_k=[x^k]P_q$ and
$\beta(a)=(1+\sqrt{1-4a})/2$. The comparison is

$$
 p_{k+1}\ \ge\ 4\beta(a)\,p_k. \tag{1}
$$

* At a given return, (1) for all $k\ge0$ gives a component of period
  $q$ with score at most $65536$. The score is $\pi|c-a_C|^2/|C|$.
  [`ratio_coverage`](MandelbrotArea/RadicalTest.lean) gives `Ample`
  when the test holds at arbitrarily large return periods.
* It is sufficient that all $p_k>0$ and $p_k p_{k+2}\le p_{k+1}^2$
  for every $k$. This is an integer test without $a$ once the word
  is known. See [`turan_coverage`](MandelbrotArea/RadicalTuran.lean).
* Fix any earlier row of period $d>1$. At every later row, (1) holds
  strictly for $10d(k+1)<q$. In fact $p_{k+1}\ge40p_k>0$ throughout
  this range. [`tail_coverage` and `tail_obstruction`](MandelbrotArea/RadicalLength.lean)
  isolate the remaining orders $10d(k+1)\ge q$.

## Why a coefficient comparison controls area

Write $s=1/\beta(t)$, $t=(s-1)/s^2$, and $R=1/\beta(a)$.
Start at $X_0(t)=0$ and pull back by the prescribed real square roots
$X_{i+1}(t)=\epsilon_i\sqrt{X_i(t)-t}$. The same signs work at every
$t<a$. To prove this, [continuation](MandelbrotArea/RadicalContinue.lean)
uses transversality at each possible first contact $X_i(t)=t$. The
function $X_i(t)-t$ crosses strictly downwards there, so induction
on the prefixes rules out a prior crossing.

Put $y_i=s X_i$, $b_i=1-s+s y_i$, $U=\prod_{i<q}b_i$ and
$A(s)=(1-s/R)/U(s)$. Each $b_i$ is positive and analytic for
$0\le s<R$. Its last factor vanishes at $R$. At $s=4x$ the Taylor
expansion of $1/U$ is exactly $P_q$. The proof extracts the
[quadratic recurrence](MandelbrotArea/RadicalCatalan.lean) from the
germs at zero. Thus (1) says that every Taylor coefficient of $A$
is nonnegative. [Propagation](MandelbrotArea/RadicalPositive.lean)
continues nonnegativity of all derivatives along the real interval.
It does not assume in advance that the Taylor series at zero reaches
the endpoint.

For $n=q-1$ put $D_n=\prod_{1\le i\le n}2X_i$ and
$\Phi(t)=D_n^2(X_n(t)-t)$. Then

$$
 \frac{a-t}{\Phi(t)}=
 \frac{s^{2n}}{4^n}(1+s/R-s)A(s).
$$

The right side is nondecreasing. At $c$, the real
[shadow estimate](MandelbrotArea/ShadowBound.lean) gives $\Phi(c)\le128$.
At $a$, the limit of $\Phi(t)/(a-t)$ is half the absolute multiplier
derivative at the center. The [endpoint comparison](MandelbrotArea/RadicalCoverage.lean)
and the disk area estimate give the stated score.

For the integer test, [`frequently_above`](MandelbrotArea/RadicalBarrier.lean)
proves that $p_{k+1}>4r p_k$ infinitely often whenever $r<\beta(a)$.
Otherwise $(rs-1)/U$ has eventually nonnegative Taylor coefficients,
so it is [bounded below](MandelbrotArea/RadicalTail.lean) on $[0,R)$
by real induction on the number of excluded orders. But $U$ tends
to zero through positive values and $rR-1<0$. If $p_k>0$ and the
ratios decrease weakly, this contradiction proves (1) at every index.

## Why the unconditional range grows

Let $D=1+2\#\{i:\epsilon_i=-1\}$, and write $T=-U'/U$ with
derivative in $s$. Then $T(0)=D$. The [truncated norm](MandelbrotArea/RadicalMass.lean)
is the sum of absolute Taylor coefficients through a finite order,
weighted by $(1/10)^j$ in the variable $s$. The
[majorant](MandelbrotArea/RadicalMajorant.lean) bounds the norm of
$H_i(s/4)$ by $1/10$ and the sum of the norms of $\Delta_i(s/4)$ by
$18D/17$. Applying the [factor identities](MandelbrotArea/RadicalForce.lean)
bounds the norm of $T$ by $3D/2$, at **every** truncation order.

Write $T(4x)=\sum L_j x^j$. Then
$\sum_{1\le j\le k}|L_j|40^{-j}\le D/2$ and the
[differential recurrence](MandelbrotArea/RadicalNewton.lean) is

$$
 (k+1)p_{k+1}=4\left(Dp_k+\sum_{j=1}^k L_jp_{k-j}\right).
$$

If all previous ratios were at least $40$, the right side is at
least $2Dp_k$. Thus [`initial_entries`](MandelbrotArea/RadicalPrefix.lean)
gives $p_{k+1}\ge40p_k>0$ for $20(k+1)\le D$. Every index $1+dj<q$
in the forward orbit has negative sign by the real return order.
Taking $j<10(k+1)$ proves the linear range.

## Reproducing finite checks

Run `python radical_test.py 19 256` with `python-flint` installed.
With `python-flint` 0.9.0 this checked 29,350 candidate words through
period 19 and degree 256. It found no failure of either test.
[The script](radical_test.py) enumerates sign strings with the critical
value smallest in signed lexicographic order. It uses integer power
series and encloses the radicals at $s=4p_k/p_{k+1}$ for the smallest
ratio. [`Enclosure.certify`](MandelbrotArea/RadicalEnclosure.lean)
proves that the integer inequalities used in such an enclosure imply
a strict comparison for a center with that word. The script is
independent of Lean. Its enumeration, arithmetic, and output do not
serve as proof of an infinite family of comparisons.
