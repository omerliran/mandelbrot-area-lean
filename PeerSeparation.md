# Separating centers of the same period using only shorter periods

Write $f_x(z)=z^2+x$, $P_i(x)=f_x^i(x)$, $D_i(x)=(f_x^i)'(x)$.
Suppose $a$ is a center of exact period $p=n+1$, and $J>0$ is
the modulus of its multiplier derivative. Set
$$
 K(A)=1+\max\{\operatorname{gapCost}(\exp(\max(64,8\log A))),
                    2\cdot10^8 e^{120} A\},\qquad A>0.
$$
The function [gapCost](MandelbrotArea/AllReturnGaps.lean) comes from
the [earlier return estimate](ReturnGaps.md).

**Theorem.** Suppose $B(a,R)$ contains no center of period strictly
less than $p$. Then
$$
 RJ\ge K(A)\quad\Longrightarrow\quad
 \{b:P_n(b)=0,\ |b-a|J\le A\}=\{a\}.
$$
There is no hypothesis on the number of centers of any period at least
$p$. The Lean statements are [separate and same_period](MandelbrotArea/PeerSeparation.lean)
in `MandelbrotArea.Periods.Renorm.Visits.Punctures.Peers`.
In particular, if $RJ\to\infty$ along a sequence with this shorter-period
exclusion, the distance to the nearest *other* center of the same period,
multiplied by $J$, tends to infinity too.

## Proof

The period-one case is immediate. For $n>0$ choose $j<n$ minimizing
$u=|P_j(a)|$, write $M=|D_n(a)|$ and put $L=\log(uM)$.
The earlier return estimate gives $RJ\le\operatorname{gapCost}(uM)$.
Hence $L\ge64$ and $A\le e^{L/8}$.

Suppose there is a second zero in the specified disk and let $b$
be a closest other zero, $d=|b-a|$. Then $dJ\le A$ and
$2de^{120}\le R/10^8$. Continue the root $g(a)=a$ of
$f_x^n(g(x))=0$ on $B(a,R)$. Set $X(x)=f_x^{j+1}(g(x))$ and
$$
 W(x)=\frac{x-g(x)}{X(x)-g(x)}.
$$
The marks $g$ and $X$ are distinct. We have $|X(a)-a|=u^2$.
Differentiating the identity for $g$ gives
$P_n'(a)=D_n(a)(1-g'(a))$, so
$$
 2e^{2L}|W'(a)|=J,\qquad
 0<d|W'(a)|\le e^{-15L/8}.
$$
The only zero of $W$ in the open disk $B(a,d)$ is $a$ since every
such zero is also a zero of $P_n$.
See [PeerSlope](MandelbrotArea/PeerSlope.lean).

### A bound on the larger disk

A second mark $Y=f_x^{i+1}(g(x))$ with $i<n$ satisfies
$$
 |P_i(a)|\le256u^2 M,\qquad 1024M^2|X(a)-Y(a)|\ge1.
$$
The proof in [PeerMotion](MandelbrotArea/PeerMotion.lean) combines
the two-return and halfway-return estimates. The isolated halfway
case would imply $uM\le9/4$.

The functions $(x-X)/(Y-X)$ and $(g-X)/(Y-X)$ omit zero and one.
They agree at $a$, where the absolute value of the logarithm of their
modulus is at most $\log(1+65536e^{2L})$.
On $B(a,R/10^8)$ the logarithms of both moduli change by at most $L/4$,
by [PeerControl](MandelbrotArea/PeerControl.lean). Their quotient is
$1-W$. Consequently $|W|\le e^L$ on this larger disk.
See [PeerQuotient](MandelbrotArea/PeerQuotient.lean).

### Passing beyond the closest zero

Schwarz's lemma bounds $d W(x)/(x-a)$ by $e^L$ on $B(a,d)$.
Its analytic logarithm exists there. Borel–Carathéodory applied
to the logarithm, with the bound at $a$, gives
$|W|\le e^{-7L/4}$ on $B(a,d/128)$ in [PeerInner](MandelbrotArea/PeerInner.lean).

For $|x-a|<2d$ use the three-lines theorem on
$z\mapsto W(a+(x-a)e^z)$ with $-8\le\operatorname{Re} z\le120$.
On the left use the inner bound, and on the right the larger disk
bound. At zero the weights are $15/16$ and $1/16$.
[PeerAnnulus](MandelbrotArea/PeerAnnulus.lean) yields
$$
 |W(x)|\le e^{-3L/2}\qquad (|x-a|<2d).
$$

### Distinguishing all preimages at once

The inverse branch of $f_a^n$ over $B(0,u)$ through $a$ contains
$B(a,u/(4M))$ in its image. Every other preimage of zero of depth
$\le n$ lies outside that disk. Shorter preimages would have zero
derivative for the full iterate. For a moving preimage $Y$ of any
such depth with $Y(a)\ne a$ we obtain
$$
 \frac{|g(a)-X(a)|}{|g(a)-Y(a)|}\le 4e^L.
$$
Unless $Y=X$ the corresponding quotient omits zero and one.
[PeerGuard](MandelbrotArea/PeerGuard.lean) bounds its modulus by
$e^{5L/4}$ on $B(a,R/10^8)$. The product of the last two bounds
is less than $1/2$. Thus on $B(a,2d)$,
$$
 2|x-g(x)|<|g(x)-Y(x)|.
$$
Taking the moving preimage through $b$ proves $g(b)=b$.
Taking each positive iterate of $g$ through depth $n$ verifies
the hypotheses of [marked orbit rigidity](MandelbrotArea/LinearBridge.lean).
It forces $a=b$, a contradiction. See [PeerGap](MandelbrotArea/PeerGap.lean).

## Consequences

* [PeerWindow](MandelbrotArea/PeerWindow.lean) gives the linear approximation
  to $D_p$ on each fixed multiplier disk under the shorter-period exclusion.
  [PeerExtraction](MandelbrotArea/PeerExtraction.lean) transfers the
  [scaled area and radial limit theorems](ScaledArea.md) to arbitrary sequences
  satisfying that exclusion with $RJ\to\infty$.
* [Sublevel](Sublevel.md) applies the linear approximation to entire
  connected regions where $|D_p|$ is bounded.
* The earlier [CrowdWindow](MandelbrotArea/CrowdWindow.lean) gives a
  complementary selection estimate. In a disk without shorter periods,
  a sufficiently large product of center derivative and distance to
  the rim supplies a round window at a center of the same period.
  Two sufficiently close zeros also suffice. The chosen center may
  differ from the given one. The theorem above works at the specified
  center itself.
