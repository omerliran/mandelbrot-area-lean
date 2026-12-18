# A single real integral for the unweighted sum

[AnalyticValues.lean](MandelbrotArea/AnalyticValues.lean) proves
$$
\boxed{\displaystyle
\sum_{|w|=1}\lim_{r\uparrow1}(1-r) B(rw) =
-\int_0^1 \Phi_Q(t)\,dt.}
$$
As in [Quartic.md](Quartic.md), $B(z)=\sum_{q\ge1} 2A_q z^q/(1+z^q)$,
where $A_q$ is the exact-period attracting area. There is no weight
on $w$. The same construction gives
$$
\begin{aligned}
\lim_{x\uparrow1}(2L(x)-4L(x^2))
 &=\sum_q A_q=\frac12\int_0^1 \Phi_Q(t)\,dt,\\
 F(1)&=\frac1{128}\int_0^1 \Phi_{Q_F}(t)\,dt,\qquad |M|=\pi(1-F(1)),\\
 \lim_{n\to\infty}(u_n-a_n)&=|E|=4-\frac14\int_0^1 \Phi_A(t)\,dt .
\end{aligned}
$$
The last identity and the equivalence of $|E|=0$ with the value $16$
for the third integral are in [ExceptionalIntegral.lean](MandelbrotArea/ExceptionalIntegral.lean).

Each $\Phi$ is absolutely integrable, real analytic at every point of
$[0,1)$, and has a finite elementary expression. Lean checks all three
properties. The [expression grammar](MandelbrotArea/FiniteExpressions.lean)
uses a variable, integers, $\pi$, $i$, arithmetic, principal square roots,
exponentials and principal logarithms, followed by taking the imaginary
part. There are no infinite series, limits, searches or floor operations
in the integrand. The positive integer coefficients, dimensions and other
fixed integers can be extremely large. No practical numerical convergence
claim is made. **The definite integral remains unevaluated.** This is an
exact quadrature and leaves the conventional closed form open.

## A formula for the integrand

Take the corresponding [integer polynomial](Quartic.md#which-polynomial)
$P$ in $d>0$ variables. We need an analytic function $D$ on the real
line such that $D(0),D(1),\ldots$ enumerates the values of $P$ on
$\mathbb N^d$, including all multiplicities.

First put
$$
\begin{aligned}
T(y)&=y(y+1)/2,\\
U(y)&=\sin^2(\pi y)+\cos^2(\pi T(y)),\\
V(y)&=\sin(\pi y)\cos(\pi y),\\
S(y)&=y-\tfrac12+
\frac{\log(U(y)+iV(y))-\log(U(y)-iV(y))}{2\pi i},\\
W(x)&=\sqrt{\sqrt{(2x+1)^2+\sin^2(\pi x)}+1/4}-1/2,\\
K(x)&=S(W(x)),\qquad X(x)=x-T(K(x)),\qquad Y(x)=K(x)-X(x).
\end{aligned}
$$
For $d=1$ use the coordinate $x$. For $d>1$ use $X(x)$ as the first
coordinate and the $d-1$ coordinate formula applied to $Y(x)$ for the
remaining coordinates. Substitute these functions into $P$ to get $D(x)$.
All formulas are continued to nearby complex points by the same expressions.

For integers $n\ge0$, $T(W(n))=n+1/2$. If $m<W(n)<m+1$, the cosine in
$U$ vanishes and the argument of $U+iV$ is $\pi/2-\pi(W(n)-m)$. Thus
$S(W(n))=m$. In particular, at $n=T(a+b)+a$ the two outputs are exactly
$a,b$. [DiagonalPair.lean](MandelbrotArea/DiagonalPair.lean) proves the
bijection, and [LatticeCode.lean](MandelbrotArea/LatticeCode.lean) iterates it.
The [guard estimate](MandelbrotArea/TriangleGuard.lean) gives
$32R^2 U(y)\ge1$ for real $|y|\le R$, $R\ge2$, so the logarithms stay
regular between the samples.

Let $H(z)=-(\log 4)D(z)$ and let $k$ be the positive integer in
`(formula (Code.ofPos p) P).scale.k`, where `p` proves $0<d$. The
[bound](MandelbrotArea/AnalyticEnvelope.lean) is constructed from the
formula by [arithmetic](MandelbrotArea/EnvelopeRing.lean) and
[logarithm and square root](MandelbrotArea/EnvelopeLog.lean) rules.
It guarantees local holomorphy and $|H(z)|\le R^k$ whenever
$R\ge2$, $|x|\le R$, $x$ real and $|z-x|R^k<1$. Any positive integer
with this property works. Now set
$$
\begin{aligned}
b &= 3+\log(100(3k+1)!),\qquad c=\exp(b-1/2),\\
y(z)&=\log z-b,\qquad u(z)=z\sin(\pi y(z)),\\
G(z)&=\pi\cos(\pi y(z))\exp(H(y(z))-u(z)^2)/u(z),\\
r(t)&=c+t/(1-t),\\
\Phi_P(t)&=\frac{1}{2\pi}\operatorname{Im}\left[
\frac{G(r(t)-i)-G(r(t)+i)}{(1-t)^2}
-2i\,G(c+i(2t-1))\right].
\end{aligned}
$$
The three terms come from the bottom, top and left edges of the half
strip $\operatorname{Re}z\ge c$, $|\operatorname{Im}z|\le1$.

## Convergence and the residue computation

Partition the half strip by the cuts $c_n=\exp(b+n-1/2)$.
In the $n$th cell write $p_n=\exp(b+n)$ and $R=n+2$.
[ContourCells.lean](MandelbrotArea/ContourCells.lean) gives
$\operatorname{Re}z\ge 100R^{3k+1}$, using a single term of the
exponential series. The [log estimates](MandelbrotArea/LogCells.lean)
and [sine estimates](MandelbrotArea/SineControl.lean) give
$$
|y(z)-n|\le2/3,\quad |\operatorname{Im}u(z)|\le19,\quad
|z-p_n|\le2|u(z)|.
$$
The only zero of $u$ in the cell is $p_n$. If $|u|<R^k$ the
[local lower bound](MandelbrotArea/WaveGap.lean) gives
$|y-n|R^{2k+1}<1$, and Schwarz's lemma gives $|H(y)-H(n)|<1$.
In the complementary case $|H(y)-H(n)|\le2R^k\le2|u|$.
Since $\operatorname{Re}(u^2)=|u|^2-2(\operatorname{Im}u)^2$, the
[Gaussian estimate](MandelbrotArea/ContourWeight.lean) on the boundary is
$$
|G(z)|\le \frac{192e^{725}e^{H(n)}}{1+(\operatorname{Re}z-p_n)^2}.
$$
Its integral over each edge is at most a universal constant times
$e^{H(n)}$. These samples are summable by the [lattice proof](MandelbrotArea/PolynomialSamples.lean).

At $p_n$ we have $u'(p_n)=\pi\cos(\pi n)$, so the residue is $e^{H(n)}$.
[CellResidue.lean](MandelbrotArea/CellResidue.lean) removes the simple pole
using divided differences, applies the rectangle theorem to the regular
part, and integrates the pole by logarithms. The [strip theorem](MandelbrotArea/StripIntegral.lean)
cancels the shared vertical edges using absolute convergence. The
[change of variables](MandelbrotArea/UnitPaths.lean) produces $\Phi_P$.
[AnalyticQuadrature.lean](MandelbrotArea/AnalyticQuadrature.lean) checks
regularity and [ElementaryIntegral.lean](MandelbrotArea/ElementaryIntegral.lean)
checks the finite expression. All theorem names in this construction
are in `MandelbrotArea.AnalyticSum`.
