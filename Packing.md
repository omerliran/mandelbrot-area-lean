# A uniform bound at critical returns

Put $f(z)=z^2+c$, $P_i=f^i(c)$ and $D_i=|(f^i)'(c)|$, with the
derivative taken in the dynamical variable. The superscript denotes
iteration. The following result is proved in
[UniformReturn.lean](MandelbrotArea/UniformReturn.lean).

**Theorem (`Carve.uniform_return`).** There is an absolute $K>0$ such
that, for every infinitely renormalizable parameter $c$ and every
$\delta>0$, infinitely many $i$ satisfy
$$
\boxed{|P_i|<\delta,\qquad D_{i+1}<K.}
$$
Equivalently, there are arbitrarily deep returns $f^q(0)$ with
$|(f^q)'(c)|$ uniformly bounded. In particular the derivative sequence
cannot tend to infinity. There is no restriction on the combinatorics.

Here infinite renormalizability means
[`InfiniteReturns`](MandelbrotArea/InfiniteReturns.lean), the existence
at unbounded periods of degree-two quadratic-like restrictions with
the critical point retained in the little filled Julia set. At **each**
[level](MandelbrotArea/Renormalizations.lean) of period $q$, put
$R=\max_{z\in K_q}|z|$. The companion theorem `Carve.level_return`
gives $i<q$ with
$$
 |P_i|<2048R,\qquad R D_i<K,\qquad D_{i+1}<K .
$$
The constants in the two versions can be different. The namespace
before `Carve` is `MandelbrotArea.Periods.Renorm.Contraction`.

For context, this obstructs the large derivative condition in
[Li and Shen, Definition 2](https://arxiv.org/pdf/0911.0464#page=2).
Their Theorem A assumes at most finite renormalizability and hyperbolic
periodic points. The argument below is internal to the Lean proof.

## The two packing estimates

Write $\mathbb D$ for the unit disk. The first estimate concerns
a finite ordered family of univalent maps $F_i:\mathbb D\to\mathbb C$
omitting $0$ and $F_j(0)$ for each earlier $j$. Suppose $|F_i(0)|\le 2$.
Use the radial coordinate $\chi(t)=(t-1)/(t+1)$. If $W_i\ge 0$ and for
each $i$ there is a $t\ge 1$ with
$$
 |F_i(\chi(t))|\ge 40,\qquad 2W_i t^2\le |F_i(\chi(t))|,
$$
then there are absolute constants $1<p<2$ and $C$ with
$\sum_i W_i^p\le C$. In particular $\sum_i W_i^2$ is uniformly bounded.
**The images can overlap.** See
[SheetPacking.lean](MandelbrotArea/SheetPacking.lean) and
[CutArea.lean](MandelbrotArea/CutArea.lean).

The second estimate uses the area of a single decreasing family of
domains. Suppose $h:\mathbb D\to B(0,1024R)$ is univalent, $h(0)=0$ and
$1/2\le |v|<1$. Put $a=1-|v|$. There is a univalent $\phi:\mathbb D\to
\mathbb D$ fixing zero and missing $B(v,a/8)$, with
$$
 |\phi'(0)|=\frac{1-a^2}{1+a^2}\ge\frac12 .
$$
Indeed, put $T(z)=(1-z)/(1+z)$ and
$J_a(z)=(z+\sqrt{z^2+4a^2})/2$, with the principal square root.
Then
$$
 \phi(z)=\frac{v}{|v|}T\left(J_a((1-a^2)T(z))\right).
$$
The identity $J_a(z)-a^2/J_a(z)=z$ shows that $J_a$ maps the
right half-plane outside the disk of radius $a$ and is injective there.
See [OuterHalf](MandelbrotArea/OuterHalf.lean),
[OuterScale](MandelbrotArea/OuterScale.lean) and
[RoundCut](MandelbrotArea/RoundCut.lean).
Koebe's quarter theorem implies that the replacement $h\gets h\circ\phi$
retains the image of $B(0,1/64)$ and removes at least the ball centered
at $h(v)$ of radius $a|h'(v)|/32$. Hence, at successive cuts,
$$
 T_i=\frac{a_i|h_i'(v_i)|}{32R},\qquad
 \sum_i T_i^2\le 1024^2,\qquad
 |h_i'(0)|-|(h_i\circ\phi_i)'(0)|\le 2048R\, a_i^2.
$$
[CutImage.lean](MandelbrotArea/CutImage.lean) proves the containments.
The area estimate telescopes in [CutArea.lean](MandelbrotArea/CutArea.lean).

## Following a connected pullback

The starting point is a [first wide pullback](MandelbrotArea/FirstLarge.lean).
For some absolute $0<\tau\le1/8$ at arbitrarily small $R$ there is
a connected set $S$ containing $c$, with $f^n S\subset B(0,R)$ and
some $y\in S$ satisfying $|y-c|>\tau R^2$. Take $n$ minimal among
all such sets for this $R,\tau$. This input follows from
[critical recurrence and failure of shrinking](HighPeriods.md).
For the level version use $S=f(K_q)$, $n=q-1$, radius $2R$ and
$\tau=1/8$ before minimizing $n$. No assertion that all $K_q$ shrink
enters the proof.

Start with $h=g=1024R\,z$. At step $i$ require univalent charts with
$$
 f^i\circ g=h,\quad h(0)=0,\quad |h'(0)|\ge256R,\quad
 h(\mathbb D)\subset B(0,1024R),\quad f^{n-i}S\subset g(\mathbb D).
$$
Koebe's theorem applied on the disk of radius $1/64$ shows that
$f^{n-i}S\subset g(B(0,1/64))$. Some point of this trace has distance
at least $\tau R^2$ from $c$. Otherwise, for $i<n$, the preceding
trace lies in $B(0,\sqrt\tau R)$, contradicting minimality of $n$.
For $i=n$ this follows from the width of $S$ itself. See
[CarvedTrace.lean](MandelbrotArea/CarvedTrace.lean).

Suppose $c=g(v)$ and $\tau R D_i\ge 1048576$. Then
$(1-|v|)|h'(v)|\le2048R$ by the Schwarz estimate and
$|h'(v)|=D_i|g'(v)|$. Distortion from $v$ to the inner trace gives
$|v|\ge1/2$ and $2|g(0)-c|\ge\tau R^2$. In this case make the cut
above in **both** charts, then lift $g\circ\phi$ through the quadratic
map, using the sign containing the preceding trace. When $c$ is absent,
lift without cutting. The square roots exist on the disk and the two
images are disjoint. See [CarvedChart](MandelbrotArea/CarvedChart.lean),
[CarvedLift](MandelbrotArea/CarvedLift.lean) and
[CarvedMark](MandelbrotArea/CarvedMark.lean).

Apply the first packing estimate at all cuts with
$$
 F_i(z)=\frac{\tau R^2}{g_i(v_i z)-c},\qquad
 W_i=\frac{\tau R^2 a_i}{32|g_i'(v_i)|}.
$$
For $j<i$ the point $g_j(0)$ maps to zero after $j$ steps. It is a
critical point of $f^i$, hence absent from $g_i(\mathbb D)$. This
proves the ordered omission condition.
[InvertedSheet.lean](MandelbrotArea/InvertedSheet.lean) verifies the
radial growth condition by taking $\chi(t)=|v_i|$. Thus the
[sum of squares](MandelbrotArea/CarvedSum.lean) is bounded by an
absolute $C$. The product identity is
$$
 \tau R D_i a_i^2=1024 W_i T_i.
$$
Consequently, as long as $\tau R D_i\ge L=1048576(C+1048576)$ at
every encounter, the total decrease of $|h'(0)|$ is bounded by
$$
 \frac{2048\cdot1024 R}{L}\sum_i W_iT_i
 \ \le\ \frac{1048576 R}{L}(C+1048576)=R .
$$
[CarvedBalance.lean](MandelbrotArea/CarvedBalance.lean) keeps this
bound inductively, including the remaining area. The conformal
radius therefore stays well above $256R$. But at step $n$ the
inner trace contains $c$. No disk removal retaining that trace can
omit $c$. This [contradiction](MandelbrotArea/CarvedDescent.lean)
gives an encounter with $\tau R D_i<L$ and $|P_i|<1024R$.
Now use $D_{i+1}=2|P_i|D_i$. Since the critical orbit never lands
on zero, the indices obtained as $R\to0$ are unbounded.

## Why the first estimate has an exponent below two

For an omitted point $p$, the quantity
$|F(\chi(t))-p|/t^2$ is [nonincreasing](MandelbrotArea/RadialSheet.lean)
for $t\ge1$. This follows from Koebe's growth and quarter theorems
after a disk automorphism. Normalize at one time so that the current
point is $1$ and the omitted point is $0$. Equality on doubling time
forces the [slit map](MandelbrotArea/SlitExtremal.lean)
$((1+z)/(1-z))^2$. By [compactness](MandelbrotArea/SlitCompactness.lean)
and [rigidity](MandelbrotArea/SlitRigidity.lean), omitting a second
point $Q$ with $|Q|\le 2$ and $|Q|+\operatorname{Re}Q\ge 1/100$ gives a
[uniform factor](MandelbrotArea/SlitGap.lean) $\gamma<1$ on doubling.

Choose the nearest earlier point $p_i$ to each $F_i(0)$, allowing $0$.
Split a square of side $H$ into $64^2$ children of side $h=H/64$.
Points at distance greater than $2h$ from $p_i$ occur at most once
per child. For the others, there is one child that is empty or has
the uniform saving $\gamma$. Use the last of the corner squares to
receive its first point. Two earlier corners give two omitted points
and the [angle estimate](MandelbrotArea/CornerGap.lean) forces one
of them away from the excluded ray when the radial distance to
$p_i$ first reaches $H$. There is time to double before reaching $4H$.
Thus the induction for this child can use $W_i/\gamma$.
[PackingExponent.lean](MandelbrotArea/PackingExponent.lean) selects
$p<2$ close enough to two that $4095+\gamma^p<64^p$. The child bounds
now leave room for the points removed at this stage.
[PackingDepth.lean](MandelbrotArea/PackingDepth.lean) justifies finite
induction for any given family.

## Implications for coverage

The result concerns dynamical derivatives. The [coverage inequality](Towers.md)
involves the parameter derivatives of attracting multipliers and distances
to their centers. In particular, bounded $D_{i+1}$ would suffice along
infinitely many returns passing [the Newton test](MandelbrotArea/SingleReturn.lean).
The proof above gives no such distortion test. It also uses variable target
shapes, so a round inverse disk containing both $0$ and $P_i$ is not
asserted for these returns.

For **round** inverse disks there is a separate result, with its own
choice of return times. [PowerAnnulus.lean](MandelbrotArea/PowerAnnulus.lean)
proves that there are absolute $\beta>2$ and $\kappa>0$ such that at
arbitrarily small radii $\rho$ a finite set of eligible returns satisfies
$\rho/2<|P_i|\le\rho$ and $\sum D_{i+1}^{-\beta}>\kappa$.
[RankAnnulus.lean](MandelbrotArea/RankAnnulus.lean) extracts $N$ of
these with $D_{i+1}\le K N^\theta$ for some fixed $\theta<1/2$.
[CenterPotential.lean](MandelbrotArea/CenterPotential.lean) proves
that for almost every $c$ and each fixed $\beta>2$,
$$
 \sum_{U}\left(1+\sqrt{\pi/|U|}\,|c-a_U|\right)^{-\beta}<\infty .
$$
The sum ranges over attracting components. Scaling an integrable
kernel makes its integral proportional to each component's area.
[MissedReturns.lean](MandelbrotArea/MissedReturns.lean) compares the
two estimates. Any positive-area family of infinitely renormalizable
parameters would have to exhibit arbitrarily deep groups of returns
whose matching periods lack nearby centers on the indicated scales.
