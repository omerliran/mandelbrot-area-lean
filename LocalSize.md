# Detecting centers by finite arithmetic at one parameter

Let $P_n(c)=f_c^n(c)$ and $D_n(c)=(f_c^n)'(c)$, where $f_c(z)=z^2+c$.
Write $a$ for a center of period $q$, $J$ for the absolute derivative
of the multiplier there and $d=|c-a|$. The results here are in
`MandelbrotArea.Periods.Renorm.Visits.LocalSize`.

## From two local data to area

If $P_{p-1}(a)=0$, $d<R$ and $|D_p|\le B$ on the circle about $c$
of radius $R$, [orbit_bound](MandelbrotArea/OrbitBlaschke.lean) gives

$$
 ((R^2-d^2)J)^{p/q}\le R^{p/q} B.
$$

Indeed $q\mid p$ and $D_p(z)/(z-a)^{p/q}$ has removable value of
modulus $J^{p/q}$ at $a$. Multiply by
$(R^2-\overline{(a-c)}(z-c))^{p/q}$. On the circle the modulus of the
added factor is $(R|z-a|)^{p/q}$. The estimate follows by the maximum
modulus principle. The Lean theorem also treats arbitrary $p$ by
retaining a final incomplete circuit.

Consequently, if $B\ge1$ and $dR\le L(R^2-d^2)$, then $dJ\le LB$.
For a parameter $c$ without an attracting cycle, if such disks exist
with fixed $L>0,B\ge1$ for unbounded $p$, then $c$ satisfies the
[coverage inequality](Towers.md). See
[local_coverage](MandelbrotArea/ContactCoverage.lean). A fixed center
cannot account for arbitrarily large $p$. Its open disk $B(c,d)$ must
contain a point outside $M$. Otherwise this disk, which meets the
component, would force attraction at $c$ by continuation. At an
escaping point $|D_p|$ eventually exceeds $B^p$, contradicting the
circle bound. See [ContactEscape](MandelbrotArea/ContactEscape.lean).

## A sufficient test with no center locations as inputs

At the parameter $c$ construct three polynomials in $z$ by setting
$V_0=c-z$, $W_0=G_0=1$ and

$$
 V_{j+1}=V_j^2+c-z,\qquad W_{j+1}=2V_j W_j+1,\qquad
 G_{j+1}=2V_jG_j.
$$

Thus $V_n=P_n(c-z)$, $W_n=P'_n(c-z)$ with the parameter derivative,
and $G_p=D_p(c-z)$. Put $p=n+1$ and $N=2^n$.
[check_coverage](MandelbrotArea/ContactCoverage.lean) proves coverage
if for some fixed $B\ge1$ and unbounded $n$ one can find $r>0$ with

$$
 \sum_{j\ge0}|[z^j]G_p|(2r)^j\le B,\qquad
 r^m |[z^{m-1}](W_n/V_n)|>N
 \quad\text{for some }m\in(n+2)\{1,\ldots,4N\}.
$$

Both tests are finite. Compute the quotient coefficients in increasing
order using [divide](MandelbrotArea/ContactDivision.lean). The first
test bounds the circle with $R=2r$. The second locates a root $d<r$
by the [power sum identity](MandelbrotArea/ContactMoments.lean)

$$
 [z^{m-1}](W_n/V_n)=\sum_{a:P_n(a)=0}(c-a)^{-m}.
$$

In fact the second test **must pass** if any root has $d\le r/2$.
Choose a nearest root $a$ and set $t_b=((c-a)/(c-b))^{n+2}$ over all
roots $b$. The $N$ values lie in the closed unit disk, with $t_a=1$.
[ContactFejer](MandelbrotArea/ContactFejer.lean) gives
$|\sum_b t_b^i|>1/4$ for some $1\le i\le4N$ by summing the squared
moduli of geometric sums. Multiplication by $(r/d)^{(n+2)i}\ge4N$
proves the claim. If all positive $m$ are allowed, detection is
equivalent to a root in the open disk of radius $r$ by
[moment_iff](MandelbrotArea/ContactResolution.lean).

This is a sufficient test. A degree exponential in $n$ makes full
coefficient lists costly. The proof does not show that the circle
bound holds at the required scales for every infinitely renormalizable
parameter. A separate [return and gap test](ReturnGaps.md) uses
finite orbits at the centers instead.
