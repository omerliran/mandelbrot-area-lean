# Real returns and sign changes of integer coefficients

For a real infinitely renormalizable parameter $c$, let $q$ be a
[return period](MandelbrotArea/ReturnOrder.lean) and $a_q>c$ its
[designated real center](MandelbrotArea/RecordCenter.lean).
Write $Q_i(x)=f_x^i(0)$ for $f_x(y)=y^2+x$. Use the reversed signs
$\sigma_i=\operatorname{sgn}Q_{q-1-i}(a_q)$ and the integer
[radical recurrence](Radicals.md). Let $P_{n,k}$ denote the coefficient
at degree $k$ of the reciprocal product with the first $n$ factors.
The entry in Lean is `entries (letters w.record.root q) n k` for
`w : Row c q`.

## What follows from failure of coverage

Fix $\epsilon>0$ and a positive integer $N$.
Suppose the [coverage inequality](Towers.md) fails at $c$.
For **every sufficiently large** return $q=2p$ with $p$ also a
return and
$$
   a_p-c\ \ge\ (1+\epsilon)(a_q-c), \tag{1}
$$
[`doubling_oscillation`](MandelbrotArea/DiskJetOscillation.lean) proves
that **for every $1\le j\le N$**,
$$
  P_{q-j,k}>0\ \text{infinitely often in }k,\qquad
  P_{q-j,k}<0\ \text{infinitely often in }k.
$$
In particular, arbitrarily late doublings satisfying (1) with an
eventual weak sign for **one** fixed $j$ suffice for coverage.
There is no prescribed sign, cutoff order or ratio test.
[`sign_coverage`](MandelbrotArea/DiskJetOscillation.lean) permits
$p\le q$ and $q-j<2p$ more generally.

This test leaves two issues. I have not proved the exclusion of
such oscillations at arbitrarily late qualifying returns. Even that
exclusion by itself would leave towers lacking those returns. The
complex parameter problem is broader still.

The results about the orbits and coverage are in
`MandelbrotArea.Periods.Ramified.Landing` and the coefficient
arguments in `MandelbrotArea.Rigidity.Segment.Radical`.

## A coherent sequence of preimages

[`on_row`](MandelbrotArea/LandingReal.lean) gives $z_q>0$ with
$$
 f_c^q(z_q)=0,\quad z_q\le |Q_q(c)|<|f_c^i(z_q)|\ (0<i<q),
 \qquad |(f_c^q)'(z_q)|\le32.
$$
Indeed $f_c(z_q)$ is the [distinguished inverse](MandelbrotArea/ShadowTiles.lean)
in $[c,c+Q_q(c)^2]$. All intermediate marks lie outside the central
interval by real separation. The [derivative estimate](MandelbrotArea/ShadowBound.lean)
for the last $q-1$ steps times $|Q_q(c)|$ is at most $16$.
The first step contributes $2z_q$. Recurrence and the strict record
property give $|Q_q(c)|\to0$ along the levels. This proves `Supply c 32`,
so the first alternative of [the general analysis](Landing.md)
is necessary on the real line if coverage fails.

Put $x_i=f_c^{q-i}(z_q)$ for $0\le i<q$ and let $\rho_j$ be the
[continuation radius](Radii.md) of the preimage starting at
$f_c^j(z_q)$ and ending at zero in $q-j$ steps. For a second return
$p\le q$ one has $p\mid q$ and the $x_i$ for $i<p$ are **identical**
to the marks of that return. This follows from the critical signs at
indices equal modulo $p$ away from zero. The point $f_c^{q-p}(z_q)$
may differ from $z_p$ by a sign. Thus even its radius is exactly the
initial radius for the shorter return. See
[`same_mark` and `drop_level`](MandelbrotArea/LandingConsistent.lean).

The initial radius satisfies
[$\rho_0\le a_q-c$](MandelbrotArea/LandingInterval.lean).
A disk reaching beyond the center would give a holomorphic preimage
through the parameter at which the preimage becomes zero. An earlier
landing at zero is impossible for a holomorphic branch by transversality.
If a first obstacle is real it must be $a_q$ itself, with exact period $q$.

## Which real obstacles are possible?

A contact of mark $i$ at a real $s$ means a holomorphic preimage
$g$ of depth $i$ on a disk centered at $c$ that contains $s$,
with $g(c)=x_i$ and $g(s)=s$. Its period is $i+1$. Then $i$ is a
[strict record minimum](MandelbrotArea/LandingContact.lean) of the
backward marks, since $g(s)$ is the critical value, and the order
cannot change along the real interval without an earlier landing.

If $p\le i+1$ is a return period then
[$p\mid i+1$](MandelbrotArea/LandingDivisor.lean).
Indeed $x_{p-1}$ lies between the two critical values of orders
$q-p+1,2q-p+1$. If $p\nmid i+1$, both are smaller than both endpoints
of the corresponding interval for $x_i$, by strict separation of all
visits at multiples of $p$ and the other visits. This would contradict
the record.

For $j+p\le q$ a real first obstruction after $j$ steps has period
at least $p$. Otherwise it would also stop the depth $p$ branch on
its initial disk, forcing period $p$. [`nested_period` and `doubling`](MandelbrotArea/LandingCutoff.lean)
therefore show that when $q=2p$ and $1\le j\le p$, any real first
obstruction after $j$ steps is exactly $a_p$.

Under failure of coverage, for each fixed $j>0$ one eventually has
$\rho_j\le(1+\epsilon/2)\rho_0$. In the doubling case, at every radius
$(1+\epsilon)(a_q-c)\le R\le\min(2,a_p-c)$ there is a conjugate pair
of nonreal contacts of the same mark with period $\le q-j$, at
distances in $[R/10^{940},R)$. The disk is centered at $c$ itself.
See [`paired_gap`](MandelbrotArea/LandingRemove.lean), using $j-1$
as its integer argument. The statement concerns the particular inverse
branches. Other center locations are unrestricted.

## Why a complex obstruction forces integer oscillation

1. For $n<2p$ and $n\le q$, [`twice_valid`](MandelbrotArea/DiskJetOrder.lean)
   proves the first $n$ radicals have strictly positive radicands
   for **every** real $t<a_p$. Up to $p$ this follows from agreement
   with the shorter word. For $p\le i<2p-1$, $p\nmid i+1$ gives
   $x_{p-1}<x_i$ at $c$. Inductively the order persists on
   $t<a_p$, keeping the next radicand positive.
2. In the coordinate $s=1/\beta(t)$, $\beta(t)=(1+\sqrt{1-4t})/2$,
   the reciprocal $F$ of this product of $n$ scaled radicands is
   real analytic on $[0,1/\beta(a_p))$. Its Taylor coefficients at
   zero are $4^{-k}P_{n,k}$. If these have one weak sign eventually,
   [`pringsheim`](MandelbrotArea/DiskJetExtension.lean) extends $F$
   holomorphically to the corresponding disk. To prove this, remove
   a finite polynomial and choose the sign to get nonnegative Taylor
   coefficients. Even after subtracting one individual Taylor term,
   all coefficients stay nonnegative. [Propagation](MandelbrotArea/DiskJetPositive.lean)
   along the interval bounds each term by the function value.
3. For $\operatorname{Re}w<a_p$ the [complex coordinate](MandelbrotArea/DiskJetCoordinate.lean)
   $s=2/(1+\sqrt{1-4w})$ satisfies $|s|\le1/\beta(\operatorname{Re}w)$.
   Consequently [$G(w)=s^{2n}F(s)$](MandelbrotArea/DiskJetRadical.lean)
   is holomorphic there. For the preimage branch $g$ with $g(c)=x_n$
   the product $G(w)((f_w^n)'(g(w)))^2$ equals $4^n$ near $c$ by
   [the real identity and analytic continuation](MandelbrotArea/DiskJetIdentity.lean).
4. [`protected_reach`](MandelbrotArea/DiskJetCritical.lean) proves
   $\rho_{q-n}\ge a_p-c$. If a first contact occurred earlier,
   a point on the orbit could be made arbitrarily close to zero
   inside its disk. All orbit points have modulus at most four,
   forcing the derivative product arbitrarily close to zero for
   this fixed $n$. The extension of $G$ is bounded on the closed
   disk, contradicting the identity.
5. When $n=q-j$, (1) and the radius estimate in case of failure
   give $\rho_j<a_p-c$. Thus neither eventual sign is possible.
   The [general version](MandelbrotArea/DiskJetOscillation.lean)
   works with any right endpoint $D\le0$ up to which the real
   radicands stay positive.
