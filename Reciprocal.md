# Signed sums along a critical orbit

Use $f_a(z)=z^2+a$, $P_i=f_a^i(a)$, $D_i=(f_a^i)'(a)$ and
$M=|D_n|$. Here the derivatives are spatial. For $i<n$ put

$$
 w_i=\frac{D_i}{2P_i},\qquad
 V(Y)=\sum_{i<n}|Y_i-Y_{i-1}|,\quad Y_{-1}=0 .
$$

The Lean namespace is `MandelbrotArea.Periods.ReturnJet.Reciprocal`.
The moment estimates below are unconditional under the stated finite
orbit hypotheses. Their applications to [coverage](Towers.md) still
need estimates at unbounded periods.

## Two bounds independent of the number of terms

At a center $a$ where zero first returns at $q=n+1$,
[center_intervals and center_tail](MandelbrotArea/ReciprocalCenter.lean) give

$$
 \left|\sum_{i\le k<j}w_k\right|\le4M^2,\qquad
 \left|\sum_{i\le k<j}w_k^2\right|\le2M^4,\qquad 0\le i\le j\le n .
$$

For $j=n$ the first bound improves to $2M^2$. At any parameter $a$
with $R>0$ and $|P_i-P_n|\ge R$ for $i<n$,
[round_tail](MandelbrotArea/ReciprocalRound.lean) gives

$$
 R\left|\sum_{i\le k<n}w_k\right|\le 2M,\qquad
 R^2\left|\sum_{i\le k<n}w_k^2\right|\le M^2 .
$$

To see why, lift a terminal univalent disk through the orbit. Write
$g_i=f_a^i\circ g_0$, $g_i(0)=P_i$ and $b=g_0'(0)$. Set

$$
 p_i(z)=\frac{z g_i'(0)}{g_i(z)-g_i(0)}=1+l_i z+h_i z^2+\cdots .
$$

The [linear coefficient](MandelbrotArea/ReciprocalOne.lean) has
$|l_i|\le2$ by the second Bieberbach inequality. For $|z|>1$ the
function $z p_i(1/z)$ is univalent, so the [area theorem](MandelbrotArea/ReciprocalDisk.lean)
gives $|h_i|\le1$. The [exact recurrence](MandelbrotArea/ReciprocalStep.lean)
$p_{i+1}(p_i+zb w_i)=p_i^2$ gives
$l_{i+1}=l_i-bw_i$ and $h_{i+1}=h_i+b^2w_i^2$.
[Summing](MandelbrotArea/ReciprocalChain.lean) proves the estimates.
For a round terminal disk $g_n(z)=P_n+Rz$ we have $l_n=h_n=0$ and
$M|b|=R$. At a center the symmetric terminal disks in `chain_close`
give $l_n=0$ and $M^2|b|>r$ for any prescribed $r<1$.

## A real and a complex return test

Put $S_i=\sum_{j=0}^i 1/D_j$, $W_i=1+2|S_i/S_n|$, and suppose
$S_n\ne0$. At a **real** parameter the second moment is a sum of
squares of absolute values. Hence $R^2\sum_{i<n}|w_i|^2\le M^2$.
By [Cauchy–Schwarz](MandelbrotArea/ReciprocalTest.lean), the condition

$$
 |P_n|^2 \sum_{i<n} W_i^4 < R^2
$$

suffices for the Newton test at a nonzero return. With $2|P_n|\le B$
and $B$ a lower bound for $|P_i|$, $i<n$, take $R=B/2$.
This replaces $12800\log(1+4/B^2)$ in the [packing test](Separation.md)
by $4$. By [real_levels](MandelbrotArea/ReciprocalCoverage.lean),
the displayed inequality and $S_n\ne0$ at arbitrarily large real
renormalization periods $n+1$ imply coverage.

For **complex** parameters choose $Y_i\in\mathbb C$ and $b_i>0$
satisfying $\operatorname{Re}(w_i^2Y_i)\ge |w_i|^2 b_i^2$.
[Summation by parts](MandelbrotArea/ReciprocalAbel.lean) gives
$R^2\sum |w_i|^2 b_i^2\le M^2 V(Y)$. Thus it suffices to have

$$
 V(Y)|P_n|^2 \sum_{i<n}\frac{W_i^4}{b_i^2}<R^2 .
$$

One choice is $b_i=1$, $Y_i=\overline w_i/w_i$. The test also permits
a common direction on any interval with positive projections.
[projected_coverage](MandelbrotArea/ReciprocalPhase.lean) proves
coverage at an infinitely renormalizable parameter if such tests pass
at arbitrarily large $n$ with $|D_{n+1}|$ bounded. The [uniform return
theorem](Packing.md) supplies a subsequence of bounded derivatives.
It does not supply the projected inequalities.

## Using an auxiliary orbit at a center

Now let $a$ be a center and $c,z$ any complex numbers. Define
$t_i=D_n^2(f_c^i(z)-P_i)/D_i$ and $J(a)=2 D_n P_n'(a)$, where
$P_n'$ denotes the parameter derivative. The [displacement identity](MandelbrotArea/ReciprocalError.lean)
is

$$
 (c-a)J(a)/2=D_n f_c^n(z)+D_n^2(c-z)-T,\qquad
 T=\frac{1}{D_n^2}\sum_{i<n} w_i t_i^2.
$$

The [two estimates](MandelbrotArea/ReciprocalWitness.lean) give
$|T|\le2V(t^2)$ and
$|T|^2\le2V(\overline w/w)\sum_{i<n}|t_i|^4$.
For a real center the variation in the second bound is $1$ when
$n>0$. If $M|f_c^n(z)|+M^2|z-c|\le B$ and either estimate bounds
$|T|$ by $B$, then the score at $c$ is at most $16B^2$. Choosing
$z=c$ removes one endpoint, while $f_c^n(z)=0$ removes the other.
[ReciprocalAmple](MandelbrotArea/ReciprocalAmple.lean) proves coverage
for fixed $B>0$ at unbounded periods and states the obstruction
at every sufficiently large period if coverage fails.
