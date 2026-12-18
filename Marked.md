# Spacing from continuation of one critical preimage

Write $f_t(z)=z^2+t$ and $P_n(t)=f_t^n(t)$. Let $g$ be holomorphic
on $B(a,R)$ with $f_t^n(g(t))=0$ and $g(a)=a$. This already forces
$a$ to be a center of exact period $n+1$. Let $J$ denote the modulus
of the multiplier derivative at $a$. For any $x\ne a$ with $P_i(x)=0$
for some $i\le n$, [`Marked.separation`](MandelbrotArea/MarkedSpacing.lean)
gives
$$
 R\ \le\ C\,|x-a|^2J,\qquad C=10^{1190}.
$$
Only $g$ needs to extend. The statement makes no assumption on the
locations of other centers or which inverse branches they affect.
All the constants below are deliberately generous.

## Proof outline

1. If there is a competing center, $n>0$ and $R\le |a|\le 2$.
   Indeed the preimage cannot continue across $t=0$. Set
   $D=10^{-940}R$, $d=|x-a|$. The Koebe quarter theorem on the
   inverse multiplier branch gives $4dJ\ge1$, which suffices for
   $DJ\le2$. Otherwise there is a parameter outside the attracting
   locus within distance $D$ of $a$.
2. The [comparison on the marked orbit](MandelbrotArea/MarkedControl.lean)
   bounds $8|t-g(t)|$ strictly by the distance from $g(t)$ to each
   of its subsequent iterates through zero on a fixed smaller disk.
   This yields [uniqueness of the contact](MandelbrotArea/MarkedControl.lean)
   there. For $R\le1$ it also gives a [return gap estimate](MandelbrotArea/MarkedGap.lean)
   $RJ\le 10^{916}(|P_i(a)|\,|(f_a^n)'(a)|)^2$ for $i<n$.
3. Write $\Phi(t)=|t-g(t)|\,|(f_t^n)'(g(t))|^2$. If
   $10^{120}d<D$, [Schwarz estimates](MandelbrotArea/MarkedSchwarz.lean)
   and [separation by inverse branches](MandelbrotArea/ApproachSpacing.lean)
   at the competing center give
   [the lower bound](MandelbrotArea/MarkedCollision.lean)
   $D\le10^{120}d\Phi(x)$.
4. If $D>10^{250}d^2J$, then $10^{120}d<D$ and
   $4d\log(8KDJ)\le D$ for the constant $1\le K\le10^{129}$ in
   [the upper bound](MandelbrotArea/MarkedUpper.lean).
   The holomorphic function with modulus $16D\Phi(t)/|t-a|$ extends
   across $a$ with modulus $8DJ$ there. Its uniform positive lower
   bound follows by excluding small multiplier disks and applying
   the [minimum principle](MandelbrotArea/MarkedBarrier.lean).
   Applying Harnack to the shifted logarithm gives $\Phi(x)\le 2dJ$.
   [Combining the two inequalities](MandelbrotArea/MarkedComparison.lean)
   contradicts $D>10^{250}d^2J$.

## Consequences for areas

The [window](MandelbrotArea/MarkedWindow.lean) of radius
$\rho=\sqrt{R/(CJ)}/8$ has no competing center within $8\rho$.
Since $\rho J=\sqrt{RJ/C}/8$, any sequence of such continuations
with $RJ\to\infty$ satisfies the hypotheses of the
[scaled area results](ScaledArea.md). [`Marked.radial`](MandelbrotArea/MarkedRadial.lean)
gives uniform convergence of the individual radial limits and
the formula summing the limiting areas at fixed multiples of the period.

For the coverage problem, [the path argument](Paths.md) only tests
whether the chosen branch continues on each disk. Finding sufficiently
many such paths for every infinitely renormalizable parameter is still open.
