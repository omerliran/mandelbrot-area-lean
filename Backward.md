# Derivatives along backward orbits of zero

Write $f(z)=z^2+c$, $P_j=f^j(c)$, $D_j=|(f^j)'(c)|$,
$W_n=\sum_{j=0}^n D_j^{-1}$ and $\Lambda_n(z)=|(f^n)'(z)|$.
All the derivatives in this note are with respect to the dynamical
variable. Unless otherwise specified, assume there is no attracting
cycle of period at most the length of the orbit under consideration.
This holds for `InfiniteReturns c` by [the short period exclusion](MandelbrotArea/DiskSegment.lean).

## What holds for every infinitely renormalizable parameter?

[`infinite_bound`](MandelbrotArea/BackwardExponent.lean) in
`MandelbrotArea.Periods.Backward` proves
$$
 f^n(z)=0\quad\Longrightarrow\quad
 \boxed{\,1\le 24\cdot4^{1+\lfloor\sqrt{14n}\rfloor}\Lambda_n(z)\,}.
$$
The same estimate holds for $|c|\le2$ under the finite exclusion above.
There is no assumption on which preimage is chosen.
Compare the subexponential estimate of
[Levin, Przytycki and Shen, Section 4](https://arxiv.org/pdf/1304.6178#page=11).
The proof here gives a rate uniform in the parameter.

There is also a bound independent of the number of steps if the starting
point is closest to zero among the nonterminal points. In fact, if
$f^{n+1}(z)=0$ and $|f^j(z)|\ge r>0$ for $1\le j\le n$, then
[`record_bound`](MandelbrotArea/BackwardRecords.lean) gives
$$
 \boxed{\Lambda_{n+1}(z)\ge \frac{r}{r+C_n |z|}},\qquad
 C_n=\min\{8(2+\lfloor\log_2 n\rfloor)^2,10^{59}\}
$$
with integer log at zero taken to be zero.
This requires distance information on one orbit only.

A unit lower bound would be false. In [`tower_obstruction`](MandelbrotArea/BackwardFailures.lean),
the set of parameters on $\partial M$ with `PrimitiveInfinite`,
`InfiniteReturns`, `Ample` and at least one preimage with
$$
 f^5(z)=0,\qquad \Lambda_5(z)<1999/2000
$$
has Hausdorff dimension at least $1/57$.
This rules out a possible shortcut to coverage and is compatible with
[the coverage inequality](Towers.md) itself.

### The five-step certificate

Put $F(t,x)=f_t^5(x)-x$ on the real plane. On the rectangle
$$
 [-1.624397,-1.62439696]\times[-0.02525,-0.02488]
$$
the left edge has a positive value at $x_*=-0.025065$. The two
horizontal edges have negative values. On the right edge,
$F(t,x_*)<-3\cdot 10^{-7}$. The secant product gives
$$
 F(t,x)-F(t,x_*)=-D(x-x_*)^2+(-2x_*D-1)(x-x_*),
 \qquad 19.94\le D\le19.955.
$$
Hence the right edge is negative throughout. At a maximal parameter
where a nonnegative value occurs, there is an interior tangency in
the $x$ variable. It supplies a neutral cycle and thus a boundary
parameter. See [contact](MandelbrotArea/BackwardContact.lean),
[secants](MandelbrotArea/BackwardInterval.lean),
[rational intervals](MandelbrotArea/BackwardBounds.lean) and
[neutrality](MandelbrotArea/BackwardNeutral.lean).

The [inverse steps](MandelbrotArea/BackwardLanding.lean) from zero have
real signs $-,-,+,-$ followed by a positive imaginary square root.
The upper bounds on the five moduli are
$1.274518341,0.591505433,1.01631277,1.62502609,0.025084$.
[Multiplying by $2^5$](MandelbrotArea/BackwardObstruction.lean) proves
the strict derivative bound uniformly on the parameter interval.
All decimals here denote exact rationals. The
[persistence argument](MandelbrotArea/BackwardPersistence.lean) chooses
one of the two square roots of $u$ so that $|w-z|^2\le|u-z^2|$.
Hence the strict bound persists in an open complex neighborhood of
the tangency. Apply [the local dimension theorem](Boundary.md).
The same transfer works for a strict failure at any fixed depth.

## Joining first entries

A first entry of length $m$ into radius $r$ means
$|f^j(z)|\ge r$ at $0\le j<m$ and $|f^m(z)|\le r$.
If $p$ of $P_0,\ldots,P_{m-1}$ have modulus below $2r$, then
[`post_inverse`](MandelbrotArea/BackwardPostCount.lean) supplies an
inverse through $z$ over the disk of radius $r/32^p$ about the endpoint.
Thus $r\le4\cdot32^p|z|\Lambda_m(z)$ for $m>0$ by Koebe's quarter theorem.

Start with radius $r$ and lift one step at a time. A post outside the
disk costs nothing. At a possible encounter the current univalent
inverse $g$ on the normalized disk omits some $p_*$ within $(9r/4)^2$
of $c$. Otherwise the next forward iterate sends $B(0,9r/4)$ into
$\overline B(0,2r)$, forcing an attracting cycle. As
$|g(0)-c|\ge r^2$, the [growth estimate](MandelbrotArea/BackwardSparse.lean)
relative to $p_*$ excludes $c$ on the concentric disk of radius $1/32$.

Suppose every trip of positive length at most $n$ from
$\overline B(0,2r)$ back to it takes at least $T$ steps.
The [post count](MandelbrotArea/BackwardSeparation.lean) for any segment
of length $m\le n$ is at most $\lfloor m/T\rfloor$.
After reaching modulus at most $r$, take first entries at the new
radius repeatedly until landing. The product of the losses for the
remaining segments is bounded by $128^{\lfloor n/T\rfloor}$, since a
factor four is charged at most once per $T$ steps. Including the
initial entry yields [`Quiet.all`](MandelbrotArea/BackwardCascade.lean)
$$
 r\le 12\cdot128^{\lfloor n/T\rfloor}\Lambda_n(z)
 \qquad (|z|\le3,\ r\le3).
$$

For $|c|\le H^2/4-H/2$ with $4\le H\le6$, take $r=1/(2H^T)$.
A shorter trip of length $m+1<T$ would map $B(0,4r)$ into
$\overline B(0,3r)$. Indeed the first-step error relative to the trip
is at most $20r^2$, and the remaining errors are bounded by
$u_j(1+u_j)$ for $u_j=20H^j r^2$, $j\le m$.
This follows from the recurrence $e_{j+1}\le e_j(H+e_j)$ and
$u_m\le5r/8$. See [growth](MandelbrotArea/BackwardGrowth.lean) and
[return time](MandelbrotArea/BackwardGap.lean).
With $H=4$ take $L=1+\lfloor\sqrt{14n}\rfloor$ and $T=\lceil L/2\rceil$.
Then $2T+7\lfloor n/T\rfloor\le 2L$.

## Two estimates for individual entries

**Any first entry.** If $f^n(z)=w$ and no critical derivative through
time $n$ or derivative along the segment vanishes, put
$$
 A=8\sum_{i=1}^n \frac{1}{D_i|f^{n-i}(z)|^2}.
$$
[`account_inverse`](MandelbrotArea/BackwardCapacity.lean) proves that
$R(|w|+R)A<1$ suffices for an inverse on $B(w,R)$ through $z$.
For a first entry with $n>0$, take $R=r/(8W_n)$. This gives
[`first_entry`](MandelbrotArea/BackwardEntry.lean)
$$
 r\le32 W_n |z|\Lambda_n(z)
 \le32(n+1)^{1+\alpha}|z|\Lambda_n(z),
$$
with $\alpha=\log_2(27/4)$ or $28/13$ for real parameters by
[the forward estimate](TwoVisits.md).

To see the summation rule, let $g$ pull back the radius $R$ disk
$i$ steps, with the domain of $g$ normalized to the unit disk.
If $g(v)=c$, shrink the radius by $t=|v|$. Koebe growth recentered
at $v$ gives
$$
 (1-t)|g(0)-c|\le t(1+t)|g'(v)|,\qquad |g'(v)|D_i=R .
$$
Since $|P_i|\le |w|+Rt$ and $D_{i+1}=2|P_i|D_i$, we have
$$
 \frac{1}{Rt(|w|+Rt)}-\frac{1}{R(|w|+R)}
 \le \frac{8}{D_{i+1}|g(0)-c|}.
$$
Now $|g(0)-c|=|f^{n-i-1}(z)|^2$.
[Adding the losses](MandelbrotArea/BackwardAccount.lean) starting
with arbitrary finite radius proves the claim.

**Deep first entry.** Assume $n<2^\ell$ and set
$R_\ell=r/[4(\ell+1)^2]$.
If $|w|\le R_\ell/3$, [`inverse`](MandelbrotArea/BackwardDoubling.lean)
gives an inverse over $B(w,R_\ell)$.
In the induction the old radius is $R=r/a^2$ with $a=2(\ell+1)$.
The reduced radius is $dR$ with $d=a^2/(a+2)^2$.
The omitted-value growth factor $((1+d)/(1-d))^2$ is at most
$3a^2/4$. For $m=2^\ell-1$, one may increase the length from $m$
to $2m+1$. Start with the last $m$ steps and extend until the first
$i\ge m$ with $P_i\in B(w,R)$. If such an $i$ occurs,
[the restricted inverse](MandelbrotArea/BackwardBarrier.lean) of depth
$i$ now omits $c,P_1,\ldots,P_{n-i-1}$.
Indeed, [omission of $c$](MandelbrotArea/BackwardOmission.lean)
follows from disk attraction as before. For $0<k<n-i$ the occurrence
of $P_k$ would give the value $P_i$ on the restricted inverse of
depth $k$ by applying $f^{i-k}$. This inverse omits zero and starts
at modulus at least $r$, impossible since $|P_i|<4R/3$.
That proves the doubling step.

A second estimate replaces $R_\ell$ by $127r/10^{60}$ when
$|w|<r/10^{60}$. It extends [the packing construction](CuspPacking.md)
to an arbitrary start and a nonzero endpoint. An omitted point close
to $c$ prevents a deep encounter on a chart, while the earlier
nonterminal points on the chosen orbit imply two-sided omission.
See [`rim`](MandelbrotArea/BackwardProtected.lean) and
[`uniform_trace`](MandelbrotArea/BackwardUniform.lean).

**Using the initial square.** Apply either inverse estimate after the
first quadratic step. Suppose $f^{n+1}(z)=0$ and $g$ is the inverse
of $f^n$ over $B(0,R)$ through $f(z)$. Koebe's sharp lower growth and
[absence of disk attraction](MandelbrotArea/BackwardQuadratic.lean)
give, for $0<b\le1$,
$$
 2|z|bR\le (1+b)^2(|z|^2+b^2R^2)\Lambda_{n+1}(z).
$$
The [choice](MandelbrotArea/BackwardLinear.lean)
$b=|z|/(R+|z|)$ gives $R\le(R+2|z|)\Lambda_{n+1}(z)$.
This proves the record estimate above.

## The coverage question

For $x=f_c(z)$ with $f_c^n(x)=0$, the quantity in the
[path criterion](Paths.md) is
$\Phi(c,n,x)=\Lambda_{n+1}(z)^2/4$.
The results give lower bounds at the base parameter and relate a loss
to earlier visits. Coverage also requires control of the moving
preimage in the parameter plane. The proof here does not produce the
required paths or a coverage estimate for every tower.
