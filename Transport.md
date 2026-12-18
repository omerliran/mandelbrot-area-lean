# A return test with signed partial sums

Write $P_i=f_a^i(a)$ and $D_i=(f_a^i)'(a)$ for $f_a(z)=z^2+a$.
Assume $D_n\ne0$. Set
$$
 d_j=1/D_j,\quad s_i=\sum_{j<i}d_j,\quad S=|s_{n+1}|,\quad
 W=\sum_{j\le n}|d_j|,\quad
 C=\sum_{j\le n}|d_j|(|s_j|+3|d_j|+S).
$$

Let $g_i=f_a^i\circ g_0$ be a chain of univalent disks, with
$g_0(0)=a$, and write $R=|g_n'(0)|$. The namespace is
`MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation`. At a
nonzero return, [PrefixTest.center](MandelbrotArea/TransportTest.lean)
uses the condition

$$
 \boxed{S>0,\qquad 640|P_n| C\le R S^2.}
$$

There is then a component $H$ of exact period $n+1$ with center $b$
satisfying
$$
 |b-a|\le 2|P_n|/|P_n'(a)|,\qquad |b-a|J_H\le48|D_{n+1}|.
$$
Here $P_n'$ differentiates with respect to the parameter.
The [cost bounds](MandelbrotArea/TransportCost.lean) are
$WS\le C\le4W^2$. In particular this includes the earlier
[depth test](MandelbrotArea/DeepReturn.lean)
$4096|P_n|W^2<RS^2$, even when there is very little cancellation.
When signed partial sums are small the new cost can save a further
factor relative to $W^2$.

## From disks to coverage

* For an infinitely renormalizable $a$, assume that the test holds at
  arbitrarily large indices with bounded $|D_{n+1}|$. Then [coverage](Towers.md)
  follows. This includes the case $|P_n-P_j|\ge R$ for $j<n$, since
  we can take the terminal disk $P_n+Rz$.
* For a quadratic-like return of period $n+1$, use the target disk of
  the restriction in the normalized charts. The test implies
  $640|P_n|\le R$. [TransportDepth](MandelbrotArea/TransportDepth.lean)
  gives $|D_{n+1}|\le65$ automatically. Hence the set of parameters
  satisfying the test on restrictions of unbounded period has area zero.
  See `levels`, `null` and `failure` in
  [TransportCoverage](MandelbrotArea/TransportCoverage.lean).

The open step is finding enough such disks with the signed inequality,
or controlling the remaining parameters by a different argument.

## Why the cost is linear in the partial sums

For a univalent $g$ in the unit disk take $3|\delta|<s|g'(0)|$
and $|z|+s<1/4$. There is $w$ with $g(w)=g(z)+\delta$,
$|w-z|\le s$ and
$$
 |w-z-\delta/g'(0)|\le 6s(|z|+s).
$$
Indeed [ReciprocalTranslate](MandelbrotArea/ReciprocalTranslate.lean)
applies disk distortion to $G(t)=g^{-1}(g(tz)+t\delta)-tz$.
For $|t|<1/(4(|z|+s))$, this is analytic, $|G(t)|\le s|t|$ and
$G'(0)=\delta/g'(0)$. Apply Schwarz to the divided difference
in [ReciprocalScale](MandelbrotArea/ReciprocalScale.lean).

Put $T=4|P_n|/(RS)$ and use $|\delta|<T|g_0'(0)|$.
Then $160TC\le S$ and $TW\le1/160$.
At step $j$ the orbit at the perturbed parameter is obtained by
adding $\delta$ to the output of $g_j$ at the preceding coordinate.
Use the disk estimate with $s=3T|d_j|$.
[TransportStep](MandelbrotArea/TransportStep.lean) proves that after
step $i$ the coordinate differs from $\delta s_{i+1}/g_0'(0)$
by at most $18T^2 C_{i+1}\le TS/8$, where $C_{i+1}$ retains $j\le i$.
This bounds the accumulated error even on the disk of twice the
stated center distance. The [terminal estimate](MandelbrotArea/TransportTaylor.lean)
gives a parameter Taylor error at most $7RTS/32=7|P_n|/8$.

Finally [TransportUniform](MandelbrotArea/TransportUniform.lean)
allows the starting point to vary in the disk of radius $1/8$ in the
initial coordinate. Cauchy's estimate gives $|D_n(a+\delta)|\le8|D_n|$.
[TransportLocation](MandelbrotArea/TransportLocation.lean) combines
the two bounds with a zero comparison and a second Cauchy estimate.
