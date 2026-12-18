# Two real inverse orbits and a fourth power of the gap

Use the notation of [Records](Records.md). At a parameter $t$ put
$x_i=\mathrm{mark}(q,i,t)$, $v_i=x_i'(t)$,
$D_i=\prod_{k=1}^i 2x_k$,
$U_i=v_i/x_i$ for $i>0$, $U_0=0$, and
$S_i=-\frac12\sum_{k=1}^i U_k$. The points and velocities come
from a real inverse orbit ending at zero. The Lean proofs require
`Shadow t q z`. This holds along the closed interval from a real
tower parameter to its marked center.

For another such orbit at $t$ write $y_j,w_j,E_j,V_j,T_j$
for the corresponding quantities. Their lengths and signs may
differ. Put
$$
 G_{ij}=(x_i-y_j)^2(S_i+T_j)-(x_i-y_j)(v_i-w_j).
$$
For $i,j>0$ the exact identity
[`recurrence`](MandelbrotArea/GapVelocityIdentity.lean) is
$$
 4(x_i^2+y_j^2)G_{ij}
 =2G_{i-1,j-1}+(x_i-y_j)^4(2S_i-U_i+2T_j-V_j).
$$
It follows by inserting $x_{i-1}=x_i^2+t$,
$v_{i-1}=1+2x_iv_i$, $S_{i-1}=S_i+U_i/2$ and their
counterparts on the other orbit.

The tests $U_k\le S_k$ through $i$ imply $S_k\ge0$ there by
induction. With these tests on both orbits all the $G_{ij}$ are
nonnegative. Conversely $G_{i0}=x_i^2(S_i-U_i)$, so for one orbit
the one-point tests are **equivalent** to the whole family of
two-point tests on that orbit. This includes repeated marks without
any division by their separation.

[`differential` and `compare`](MandelbrotArea/GapVelocityComparison.lean)
use the identity
$$
 \frac{d}{dt}\big[D_i^2E_j^2(x_i-y_j)^4\big]
 =-4D_i^2 E_j^2 (x_i-y_j)^2 G_{ij}.
$$
Thus the product on the left is nonincreasing on any interval on which
the tests hold in the interior and both orbits exist up to the endpoints.
The namespace is `MandelbrotArea.Rigidity.Segment.GapVelocity`.

I have not proved $U_k\le S_k$ on general return intervals. The conclusion
controls the separation of two moving inverse images. The
[coverage comparison](MandelbrotArea/SegmentCoverage.lean) also involves the
motion of the critical value itself and an acceleration term.
