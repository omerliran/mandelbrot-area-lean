# Continuation radii of consecutive preimages

Let $c$ be infinitely renormalizable and $f_t(z)=z^2+t$.
Suppose $f_c^n(z)=0$. Put $z_i=f_c^i(z)$ and
$\Lambda_n(c,z)=(f_c^n)'(z)$. For $0\le i<n$, let $\rho_i$
be the supremum of $R$ for which $z_i$ moves as a holomorphic
root of $f_t^{n-i}(Z(t))=0$ on $B(c,R)$.
Use the namespace `MandelbrotArea.Periods.Ramified`.

## A test with no exclusion of periods

Fix $A,\epsilon>0$ and a positive integer $j$. Suppose there are
arbitrarily small preimages $z$ of any depths $n>j$ with
$$
 |\Lambda_n(c,z)|\le A,\qquad \rho_j>(1+\epsilon)\rho_0 .
$$
Then [`from_change`](MandelbrotArea/RamifiedSynchronization.lean)
proves [the coverage inequality](Towers.md) at $c$. There is
no assumption about other centers, or about how close the rest
of this orbit comes to zero. Equivalently, if coverage fails,
[`radius_ratio`](MandelbrotArea/RamifiedSynchronization.lean) gives
$$
 \frac{\rho_j}{\rho_0}\longrightarrow1
 \quad\text{as }z\longrightarrow0,\quad f_c^n(z)=0,\quad n>j,\quad
 |\Lambda_n(c,z)|\le A .
$$
This holds for every **fixed** $j$. I have not proved the existence
of preimages satisfying the two inequalities at every tower.

## Where the first change occurs

The radii are nondecreasing since the orbit maps are polynomials.
At a [first obstruction](Ramified.md) $H$ of period $p$ and center
$a$, the depth-$(p-1)$ root through $z_{n-p+1}$ extends on a **larger**
disk and equals $a$ at $t=a$. Thus
$$
 \rho_0=\cdots=\rho_{n-p}=|c-a|,\qquad
 \rho_{n-p}<\rho_{n-p+1}\quad (p>1).
$$
The equality follows since the same contact would obstruct any
extension through this parameter at the earlier indices. At $p=1$
the equalities run all the way to the last radius. In particular all
simultaneous first obstructions have the same period, even when there
is more than one center. See [`unique_period`](MandelbrotArea/RamifiedSuffixRadius.lean).

If coverage fails and $n-p\le N$ for fixed $N$, then for all sufficiently
small $z$ with $|\Lambda_n|\le A$, [`next_stop`](MandelbrotArea/RamifiedSynchronization.lean)
identifies a new obstruction $G$ on the **same** backward orbit.
It is the first obstruction for $z_{n-p+1}$, with
$$
 p_G<p,\qquad |c-a|<|c-a_G|\le(1+\epsilon)|c-a| .
$$
This compares distances to $c$. The [other result](Ramified.md)
gives proximity to $a$ and a gap of more than $N$ periods under
different assumptions.

## Proof

1. **First step.** Suppose $\rho_1>(1+\epsilon)\rho_0$. Then $p=n$.
   The root $F$ through $z_1$ extends to this larger disk and
   $F(a)=a$. Set $R=\min(\epsilon,1/2)\rho_0$. On the segment
   from $a$ to $c$ take $x$ with $|x-a|=\rho_0/L$. Fix $L$ sufficiently
   large depending only on $\epsilon$. The root $Z$ through $z$
   extends beyond $x$, with $Z(x)^2=F(x)-x$. The
   [marked orbit estimate](MandelbrotArea/MarkedSchwarz.lean)
   puts $|Z(x)|$ below every subsequent nonterminal modulus.
   On the original disk all ratios $f_t^i(Z(t))/Z(t)$ for
   $0<i<n$ omit zero and one. [Reverse comparison](MandelbrotArea/RamifiedOpenStep.lean)
   bounds $|z|/|z_i|$ uniformly at $c$. Thus the derivative upper
   bound travels from $c$ to $x$ and the quadratic opening argument
   of [Ramified](Ramified.md) bounds the score of **this** center.
   See [`jump_score`](MandelbrotArea/RamifiedJumpScore.lean).
   Infinitely many bounded scores suffice for coverage.
2. **Later steps.** Fix $i>0$. Throughout the closed disk of radius
   $\operatorname{dist}(c,M^c)$ there is no zero of $f_t^i(0)$ by
   [exterior comparison](MandelbrotArea/RamifiedExact.lean#L87). Compactness
   gives a [uniform separation](MandelbrotArea/RamifiedFixedImages.lean)
   for small perturbations of the starting point and parameter, even
   as $c$ ranges over the exceptional set. We know
   $\rho_0-\operatorname{dist}(c,M^c)\to0$. For each fixed $\delta>0$,
   Harnack on $\log(5/|Z|)$ gives uniform smallness of $Z(t)$ for
   $|t-c|<(1-\delta)\rho_0$. Thus $|f_t^i(Z(t))|>\eta_i>0$
   on that disk for all sufficiently small $z$. The lower bound
   $\eta_i$ is independent of $\delta$. See [`deep_images`](MandelbrotArea/RamifiedInside.lean).
3. Suppose now $\rho_{i+1}>(1+\epsilon)\rho_i$. Use the segment
   construction at the first obstruction $a_i$ for $z_i$, with
   $|x-a_i|=\rho_i/L$. The branch through $z_{i+1}$ takes the
   value $a_i$ at $a_i$. By Schwarz's lemma on the larger disk,
   at $x$ this branch has distance at most
   $9/(L\min(\epsilon,1/2))$ from $x$. Choose $L$ large so this
   is at most $\eta_i^2$. If $\rho_i\le(1+1/(2L))\rho_0$, then
   $|x-c|<(1-1/(2L))\rho_0$. The distance just bounded is
   $|f_x^i(Z(x))|^2$, contradicting step 2. This proves
   [`late_change`](MandelbrotArea/RamifiedLateChange.lean).
4. [`change_test`](MandelbrotArea/RamifiedSynchronization.lean)
   applies step 3 inductively. For fixed $j,\epsilon$ there are
   absolute $\delta,b>0$ such that $\rho_j>(1+\epsilon)\rho_0$
   with $|z|<b$ implies $\rho_1>(1+\delta)\rho_0$.
   Finally apply step 1.
