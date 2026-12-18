# A quantitative transfer estimate for finite orbits

Use the namespace `MandelbrotArea.Periods.Pushforward`.
Take an orbit $X_i=f_c^i(X_0)$ with nonzero derivatives through
time $n$. Set $d_i=1/(f_c^i)'(X_0)$, $S=\sum_{i=0}^n d_i$ and
$W=\sum_{i=0}^n |d_i|$. Assume $|c|,|X_0|,|X_n|\le2$.
Write $\ell(t)=t(2+\log(4/t))$ for $0<t\le4$ and $\ell(0)=0$.
[`Orbit.bound`](MandelbrotArea/PushUpper.lean) gives

$$
 |d_n|^2\le48W\left(2|S|+\ell(|c-X_0|)+|d_n|\ell(|X_n|)\right).
$$

## Proof

Put $B_r=B(0,r)$ and define
$$
 H(z)=\sum_{i<n}\frac{d_i}{z-X_i},\qquad
 G(z)=\sum_{i<n}d_{i+1}\left(\frac1{z-X_{i+1}}-\frac1{z-c}\right).
$$

The identity $d_i=2X_i d_{i+1}$ gives
$H(z)+H(-z)=(2z)^2G(f_c(z))$ almost everywhere.
The odd pole $a/z$ cancels when the two sheets are added.
[PushGain](MandelbrotArea/PushGain.lean) uses the change of variables
on each sheet to retain the resulting loss in the triangle inequality,

$$
 2\pi r|a|\le2\int_{B_r}|H|\,dA+
 \int_{B_4}|H(z)+a/z-G(z)|\,dA,\qquad 0<r\le4 .
$$

Use $a=d_n$ and the [local bound](MandelbrotArea/PushBackground.lean)
$\int_{B_r}|H|\le6\pi r^2 W$. With $r=|a|/(12W)$ the second
integral is at least $\pi|a|^2/(12W)$. On the other hand,
[PushChain](MandelbrotArea/PushChain.lean) gives

$$
 H(z)+d_n/z-G(z)=
 \frac{S}{z-c}+\left(\frac1{z-X_0}-\frac1{z-c}\right)
       +d_n\left(\frac1z-\frac1{z-X_n}\right).
$$

Moving a pole through distance $t$ costs at most $4\pi\ell(t)$ in
this integral. This gives the displayed estimate.

## Cancellations and comparisons

For two orbits landing at $X_n=Y_m=0$ in the same dynamical plane,
[PushComparison](MandelbrotArea/PushComparison.lean) proves
$$
 |d_{X,n}-d_{Y,m}|^2\le48(W_X+W_Y)
       (2|S_X-S_Y|+\ell(|X_0-Y_0|)).
$$

For a finite family of such landings, $|X_{i,0}-c|\le r\le4$,
$r>0$ and $W_i\le K$, choose complex weights $\alpha_i$ with
$\sum_i\alpha_i(X_{i,0}-c)=\sum_i\alpha_i S_i=0$. Then
[`precritical_response`](MandelbrotArea/PushResponse.lean) gives

$$
 \left|\sum_i\alpha_i d_{i,n_i}\right|^2
 \le120 K r\left(\sum_i|\alpha_i|\right)^2.
$$

The cancellation of the linear term removes the logarithm. Outside
the disk of radius $2r$ about $c$, the Taylor remainder for a pole
has size at most $2r^2/|z-c|^3$. See
[PushMoment](MandelbrotArea/PushMoment.lean).
For one landing with $S=0$, [PushPrecritical](MandelbrotArea/PushPrecritical.lean)
instead gives $1\le48W\Phi(2+\log(4/|c-X_0|))$ for
$\Phi=|c-X_0|| (f_c^n)'(X_0)|^2$.

## Limitation at critical returns

Take $X_0=c\in M$ with all derivatives nonzero. Put
$P_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$ and
$\kappa_n=|D_n|\sum_{j=0}^n|1/D_j|$.
[PushCritical](MandelbrotArea/PushCritical.lean) proves
$1\le48\kappa_n(2|P'_n(c)|+\ell(|P_n|))$.
The corresponding weighted theorem, `critical_response`, bounds
$|\sum_i\alpha_i|^2$ by $120 K r(\sum_i|\alpha_i|)^2$
if $\kappa_{n_i}\le K$, $|P_{n_i}|\le r$ and the weighted sums
of both $P_{n_i}$ and $P'_{n_i}$ vanish.

For `InfiniteReturns c`, however,
[PushObstruction](MandelbrotArea/PushObstruction.lean) shows
$32 |P_n|\kappa_n\ge1$ at every index. If $|D_{n+1}|$ is small, a
[nearby earlier visit](Visits.md) supplies the needed term.
Consequently the absolute bounds alone cannot certify a nonzero
parameter derivative at these visits. For truly summable orbits,
[SummableTransversality](MandelbrotArea/SummableTransversality.lean)
uses the infinite pole series to prove nonvanishing directly.
