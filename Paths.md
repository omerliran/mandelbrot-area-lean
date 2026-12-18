# A path criterion for the coverage inequality

Here $f_t(z)=z^2+t$ and $P_n(t)=f_t^n(t)$.
Suppose $c$ has no attracting cycle. Fix $\delta,A>0$.
[`Route.path_estimate`](MandelbrotArea/PathCoverage.lean) proves the following.
Take any $T>0$ and any 1-Lipschitz path $\gamma:[0,T]\to\mathbb C$ starting
at $c$. Suppose there is a continuous $Z:[0,T]\to\mathbb C$ such that

* $f_{\gamma(s)}^n(Z(s))=0$ for all $s$, and $Z(T)=\gamma(T)$.
* Every open disk $B(\gamma(s),\delta T)$ is free of centers of periods
  at most $n$.
* $\Phi(c,n,Z(0))=|Z(0)-c|\,|(f_c^n)'(Z(0))|^2\le A$.

Then there is a component $H$ of period $n+1$ with
$|c-a_H|^2J_H^2\le K(\delta,A)$ where $a_H$ is its center and
$J_H$ the modulus of its multiplier derivative there. The bound is
independent of $n,T,c$. The component need not be the one at the end
of the path. The namespace is
`Periods.Renorm.Visits.Punctures.Contacts.Route`.

If these conditions hold along an unbounded sequence of indices with
fixed $\delta,A$, [`path_coverage`](MandelbrotArea/PathCoverage.lean)
gives [`Ample c`](Towers.md). Only a neighborhood of the chosen path
is tested. There is no condition on shorter centers outside it.
The existence of such paths for every infinitely renormalizable $c$
is open in this project.

## Continuing just one branch

[`tube_estimate` and `tube_coverage`](MandelbrotArea/PathCoverage.lean)
give both conclusions under a weaker second hypothesis. For each $s$
there must be a holomorphic function $g$ on $B(\gamma(s),\delta T)$ with
$g(\gamma(s))=Z(s)$ and $f_t^n(g(t))=0$ on that disk. Other branches
may be singular there. This uses the [one-branch estimates](Marked.md).

[`continues_iff`](MandelbrotArea/RouteObstruction.lean) characterizes
failure at a base point $t_0$. For some $0<j\le n$ there is a holomorphic
$h$ on the disk with $h(t_0)=f_{t_0}^j(Z(s))$, $f_t^{n-j}(h(t))=0$
and $h(z)=z$ somewhere in the disk. One direction follows by taking
successive square roots until a zero prevents the next lift. In the
other direction the matching tail of a full lift would have to be $h$.
At the contact the crossing is simple, which precludes a square root.

## Real specialization

Take a [real row](MandelbrotArea/ReturnOrder.lean) of period $q$ with
canonical real center $a>c$. The path is the segment $[c,a]$, $n=q-1$,
and the real inverse orbit [continues on the segment](MandelbrotArea/RealSegment.lean).
The [initial bound](MandelbrotArea/ShadowBound.lean) is $A=128$.
If coverage fails, then for each $\delta>0$, at every sufficiently
large such period there must be a $t\in[c,a]$ and a **complex** center
$z$ of strictly smaller period with
$$
 |z-t|<\delta(a-c).
$$
See [`Segment.corridor_obstruction`](MandelbrotArea/RealCorridor.lean).
This is stronger than finding a shorter center somewhere in
$B(c,(1+\delta)(a-c))$.

There is a more specific obstruction. [`scale_obstacles`](MandelbrotArea/CollisionScales.lean)
gives a **single** $t$ on the segment such that every radius
$\delta(a-c)\le R\le 2$ has a contact $z$ of one of the proper tails
described above, of exact period $i+1<q$. Either $z$ is real and strictly
to the right of $a$, or both $z$ and its conjugate are contacts of that
tail and $R/10^{940}\le |z-t|<R$. In the nonreal case, a new contact
at a radius $S\ge 10^{940}R$ with $S\le 2$ must have strictly smaller
period. This argument does not bound the number of such radius changes
independently of $q$.

## Proof

1. [Discretize](MandelbrotArea/RouteCurve.lean) with step bound $D$,
   taking $W D=\delta T$ with a large fixed $W$. At most
   $\lceil W/\delta\rceil$ steps suffice. At a step based at $x$, a
   root $g(x)$ extends holomorphically on $B(x,WD)$. On the path it
   [agrees with the given continuous choice](MandelbrotArea/RouteContinuous.lean).
   At each step, [propagate](MandelbrotArea/PhaseRoute.lean) the
   [relative distance bound](BranchTransport.md) backwards from the last
   point to get $|g(t)-Y|\le B|t-Y|$ for every earlier preimage $Y$ in
   a neighborhood of that step. The constant depends only on the
   number of steps.
2. Use $\Psi(t)=(t-g(t))((f_t^n)'(g(t)))^2$. Its modulus is $\Phi$.
   Outside the multiplier disks of modulus at most $\epsilon\le 1/2$
   of periods through $n+1$, [`Near.phase_floor`](MandelbrotArea/NearPhaseFloor.lean)
   gives $\epsilon\le10^{121}B|\Psi(t)|$. Here is the additional argument
   beyond [two-sided packing](CuspPacking.md). Write $d=|g(t)-t|$.
   If every preimage through depth $n$ is at distance at least $d/(2B)$
   from $t$, use the separation theorem at depth $n+1$, with a square
   root of $g(t)-t$ and with zero as the earlier point. Otherwise the
   closer point has depth exactly $n$. Apply the
   [same-depth separation estimate](MandelbrotArea/CuspSeparation.lean)
   and the lower bound obtained using a nearest earlier point.
3. If $g$ has no contact $g(t)=t$ on a small disk, the floor holds
   at its center even inside the exceptional multiplier disks, after
   choosing $\epsilon$ sufficiently small. Indeed, $c$ lies outside
   every component, so distortion on the inverse multiplier map puts
   the whole multiplier disk of radius $2\epsilon$ inside the small disk.
   On its boundary the lower bound in step 2 applies. Apply the
   [minimum principle](MandelbrotArea/PhaseReciprocal.lean) to $\Psi$
   in the multiplier coordinate. See [PhaseBarrier](MandelbrotArea/PhaseBarrier.lean).
4. On a step where $B(x,3D)$ contains no contact, the resulting floor
   holds throughout $B(x,2D)$. Harnack applied to a shifted log modulus
   transports the upper bound at $x$ to the next point.
   When a contact $a$ occurs within $3D$, there is
   [only one](MandelbrotArea/RouteDisk.lean) in $B(a,16D)$.
   Apply the same argument to $16D\Psi(t)/(t-a)$, continued at $a$.
   Its modulus there is $8D J_H$. On the circle of radius $8D$,
   step 3 applies, so another minimum principle gives the floor
   for the regularized function throughout the disk. Unless $x$ is
   the initial point the previous step ensures $|a-x|\ge D$.
   Thus the bound on $\Phi$ at $x$ gives one on the quotient, and
   [Harnack bounds $D J_H$](MandelbrotArea/RouteTransport.lean).
   For a very close contact at the initial point use the
   [disk estimate](BranchTransport.md).
5. [The induction](MandelbrotArea/RouteCoverage.lean) must stop since the
   last point is a contact. The distance from $c$ to a contact encountered
   along the way is bounded by the number of steps plus three, times $D$.
   This gives the required score.
