# How far can a center be from all shorter periods?

Write $P_i=f_a^i(a)$, $f_a(z)=z^2+a$, $D_i=(f_a^i)'(a)$. Suppose $a$
is the center of an attracting component $H$ of period $p=n+1\ge2$.
Thus $P_n=0$ and $P_j\ne0$ for $j<n$. Put $M=|D_n|$ and let $J$ be
the absolute derivative of the multiplier at $a$.

## Gap theorem

If $B(a,R)$ contains no center of strictly smaller period, then for
**every** $j<n$, with $t=|P_j|M$,

$$
 RJ\le\max\{C,\ 4224t^2(12+\log(1+65536t^2))\}.
$$

Here $C=8\cdot10^8(1+3\cdot10^{14}(1+128(9/4)^2)^2)(9/4)^2$.
One can drop $C$ whenever $2(j+1)\ne p$ or $t>9/4$.
See [center_gap](MandelbrotArea/AllReturnGaps.lean),
[center_return_gap](MandelbrotArea/ReturnGap.lean) and
[mid_bound](MandelbrotArea/MidpointClear.lean) in
`MandelbrotArea.Periods.Renorm.Visits`. The large constants are
sufficient for the following consequences.

* Suppose there are centers of unbounded period, each with some
  $t\le B$ and a gap radius $R$ satisfying $|c-a|\le LR$, for fixed
  $B,L>0$. Then $c$ satisfies the [coverage inequality](Towers.md).
* More generally, for every sufficiently large $N$ it suffices to find
  $N$ distinct such components with $t\le B$ and $|c-a|^2\le LNR^2$.

Both follow from $\pi\le J^2|H|$. See
[gap_coverage and gaps_finite](MandelbrotArea/ReturnGapCoverage.lean).
The gap theorem is unconditional. Existence of enough such centers for
arbitrary infinitely renormalizable parameters remains unproved.

## Two nearby returns

Put $A=|P_j|$. [CenterClearance](MandelbrotArea/CenterClearance.lean)
gives $4AM\ge1$. Pull back the dynamical disk about zero of radius
$T=256 A^2 M$ along the periodic orbit. This process must encounter
the critical value $a$ at an inverse depth $i<n$. Otherwise the
univalent inverse of $f_a^n$ at zero has image containing
$B(a,T/(4M))$ by Koebe. This contains $P_{j+1}$, a critical point
of $f_a^n$. At the encounter $|P_i|<T$. If $i=j$, we have $T\ge64A$
and [near_encounter](MandelbrotArea/OrbitEnclosure.lean) gives
$7|P_{n-j-1}|^2\le T^2$. This uses exclusion of short attracting cycles
to bound the size of the inverse disk. So there is a second return
of modulus at most $T$ unless $2(j+1)=p$.

If a second return exists, [choose_mark](MandelbrotArea/CenterCompanion.lean)
selects $i<n$ with $|P_i|\le T$ and
$1024M^2|P_{i+1}-P_{j+1}|\ge1$. The selection uses the earliest visit
of modulus at most $T$. If the visit has modulus less than $2A$,
every preceding visit has at least twice its modulus. Then its derivative
after one more step is at least $1/8$ by
[first_visit](MandelbrotArea/CenterFirstVisit.lean). Koebe separation
from all later critical orbit marks gives the stated estimate.

On $B(a,R)$ move the inverse orbit $g$ with $g(a)=a$ and
$f_z^n(g(z))=0$. This is possible because no shorter critical relation
holds. Write $X(z)=f_z^{j+1}(g(z))$, $Y(z)=f_z^{i+1}(g(z))$.
The quotients $(z-X)/(Y-X)$ and $(g-X)/(Y-X)$ both omit zero and one.
Apply the [Schottky estimate](MandelbrotArea/LogarithmicLift.lean) and
subtract the derivatives at $a$. The derivatives of $X,Y$ cancel.
Since $J=2M^2|1-g'(a)|$, [two_marks](MandelbrotArea/MovingReturnGap.lean)
gives

$$
 RJ\le4224t^2\left(12+
    \left|\log\frac{A^2}{|P_{i+1}-P_{j+1}|}\right|\right).
$$

Use the separation above and $|P_{i+1}-P_{j+1}|\le A^2+T^2$.

## The isolated halfway return

Now $n=2j+1$ and every other return has modulus greater than $T$.
The encounter is at depth $j$. The inverse of $f_a^j$ over $B(0,T)$
takes $0$ to $P_{j+1}$ and $P_j$ to $a$. Since $A/T\le1/64$, Koebe
growth applied at both points, which are mapped a distance $A^2$ apart,
gives $A|D_j|,A|(f_a^j)'(P_{j+1})|\le21/20$. Therefore
$t\le2(21/20)^2<9/4$. See [double_growth](MandelbrotArea/MidpointRatio.lean).

Keep the moving mark $X$ and write $Z(z)=f_z^j(g(z))$, so $X=Z^2+z$.
At $a$, every preimage of zero at depth $j<k\le n$ is at least
$1/(128M^2)$ from $X(a)$. Indeed an inverse disk at $X(a)$ for $f_a^j$
over $B(0,1/(4M))$ has at least this Koebe radius since $8|D_{j+1}|\ge1$.
One more iterate takes the disk into $B(a,1/(16M^2))$, where an
inverse for $f_a^n$ excludes shorter preimages. See
[PrecriticalBuffer](MandelbrotArea/PrecriticalBuffer.lean).

For $|z-a|<R/(4\cdot10^8)$ every preimage of the same depths is at
least

$$
 S=\frac{|g(z)-X(z)|}{3(1+128t^2)^2}
$$

from $X(z)$. Continue that preimage to $a$ and apply the
[logarithmic variation bound](MandelbrotArea/OmittedTransfer.lean)
to its ratio with the two marks. A branch equal to $g$ needs no estimate.
See [mobile](MandelbrotArea/MobileExclusion.lean).

On $B(X(z),S)$ every $f_z^i$ for $0\le i\le j$ omits $\pm Z(z)$.
Hitting either would produce an excluded preimage at depth $i+j+1$.
If $S>10^{14}|Z|^2$, this forces $f_z^{j+1}$ to send
$B(z,S/(2\cdot10^8))$ into $\overline B(z,49|Z|^2)$. Also every fixed
point there of any $f_z^q$, $1\le q\le j+1$, has multiplier of modulus
at most $1/2$. To see this, normalize the two omissions to zero and
one. At a fixed point $w$ we have $|f_z^{q-1}(w)|^2=|w-z|$, so the
normalized iterate has modulus at most four. Use local boundedness
and the Schwarz derivative estimate. See [TwinTrap](MandelbrotArea/TwinTrap.lean).

The trap forces attraction, and some phase of the attracting cycle is
in the smaller closed disk because the critical value keeps returning
there. Thus the exact attracting period also has multiplier at most
$1/2$. Distortion in its multiplier chart puts the corresponding center
within $9|z-a|$ of $a$, contradicting the gap. See
[TrapChart](MandelbrotArea/TrapChart.lean) and
[TrapExclusion](MandelbrotArea/TrapExclusion.lean).

Therefore $S\le10^{14}|z-X(z)|$. On the parameter disk of radius
$R/(4\cdot10^8)$ the function $(z-g(z))/(z-X(z))$ is bounded by
$1+3\cdot10^{14}(1+128t^2)^2$ and vanishes at $a$.
[LateSlope](MandelbrotArea/LateSlope.lean) applies Schwarz to finish.
