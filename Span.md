# Continuation radii on growing prefixes

Use the [continuation radii](Radii.md) $\rho_i$ at an infinitely
renormalizable parameter $c$. Thus $f_t(x)=x^2+t$, $f_c^n(z)=0$,
and $\rho_i$ is the largest disk radius at $c$ up to which
$f_c^i(z)$ extends as a holomorphic preimage of depth $n-i$.
Write $P_i=f_c^i(c)$ and $D_i=(f_c^i)'(c)$.
The Lean namespace is `MandelbrotArea.Periods.Ramified.Span`.

## A test with a variable number of steps

Fix $0<\epsilon\le1/4$ and an integer $k\ge8$ with $k\epsilon\ge400$.
Take $j+1<n$ and any $L$ with
$$
 L\ge16,\qquad L\ge(j+1)^3,\qquad L\ge\max_{0\le i\le j}|D_i|.
$$
[`Control.change`](MandelbrotArea/SpanChange.lean) and
[`of_upper`](MandelbrotArea/SpanUniversal.lean) give
$$
 \left.\begin{aligned}
   |z|L^{4k}&\le1,\\
   2\rho_0 L^{2(k+2)}&\le1,\\
   \rho_{j+1}&>(1+3\epsilon)\rho_0
 \end{aligned}\right\}
 \quad\Longrightarrow\quad
 \rho_1>(1+\epsilon)\rho_0 .
$$
With a fixed upper bound on $|(f_c^n)'(z)|$ and arbitrarily small
$|z|$, the [first-step theorem](MandelbrotArea/RamifiedSynchronization.lean)
then proves the [coverage inequality](Towers.md). The index $j$ and
the bound $L$ may vary with the preimage. No comparison between
$|z|$ and later moduli is required. The existence of such preimages
at all infinitely renormalizable parameters remains open here.

Conversely, if coverage fails and the derivative is bounded,
[`synchronize`](MandelbrotArea/SpanSynchronization.lean) says that
for all sufficiently small preimages, all indices $j$ obeying the
first two inequalities simultaneously satisfy
$$
 \rho_0\le\rho_i\le (1+3\epsilon)\rho_0\quad(0\le i\le j+1).
$$
In particular $L=16\cdot8^j$ always works as a derivative and length
bound. This gives logarithmically growing prefixes when $|z|$ and
$\rho_0$ both tend to zero. The [fixed-prefix result](Radii.md) also
covers hypothetical interior points at which $\rho_0$ would be bounded
away from zero.

## Proof

Put $u=1/L$. More generally, [`Control`](MandelbrotArea/SpanControl.lean)
asks for $0<u\le1/16$, $ju\le1$ and $u\le|D_i|\le 1/u$ for
$0\le i\le j$. The [cubic lower bound](Cubic.md) supplies the lower
estimate for the choice of $L$ above.

1. For $l\ge8$, $|t-c|\le u^{2l}$ and $|w-c|\le u^l$ put
   $e_i=f_t^i(w)-P_i$. Then
   $e_{i+1}=2P_i e_i+e_i^2+t-c$. [Induction](MandelbrotArea/SpanLinear.lean)
   gives
   $$ |e_i-D_i(w-c)|\le i u^{l+2}|D_i|,\qquad |e_i|\le2u^l|D_i|. $$
   For $l=8$ and $|w-c|=u^8$ this puts $|e_j|$ strictly above
   $u^{10}$. Also $2|P_i|=|D_{i+1}/D_i|\ge u^2$ for $i<j$.
   Hence [every earlier modulus](MandelbrotArea/SpanWall.lean) is at
   least $u^2/4$ for starting points throughout the disk.
2. Suppose the third inequality holds and write $r=\rho_0$.
   Let $F$ be the extension from step $j+1$ on the disk of radius
   $(1+3\epsilon)r$. On the disk of radius $r/2$ use the extension
   $g$ from step zero. [Harnack's inequality](MandelbrotArea/SpanHalf.lean)
   on $\log(5/|g|)$ gives $|g|\le u^{k+2}$ on the closed quarter disk.
   Apply step 1 with $w=f_t(g(t))$ and $l=k+2$.
   [Uniqueness of the continuation](MandelbrotArea/SpanInterior.lean)
   gives $|F(t)-P_j|\le u^k$ on that quarter disk.
3. On the closed disk of radius $(1+2\epsilon)r$, $|F-P_j|\le8$ by
   escape. For $|t-c|\le(1+\epsilon)r$ apply [Hadamard's three lines
   theorem](MandelbrotArea/SpanStrip.lean) to
   $F(c+(t-c)e^\zeta)-P_j$ on $-8\le\operatorname{Re}\zeta\le\epsilon/4$.
   The exponent of $u^k$ in the bound at $\zeta=0$ is
   $\epsilon/(32+\epsilon)$. [`transfer`](MandelbrotArea/SpanTransfer.lean)
   yields $|F(t)-P_j|\le u^{10}$.
4. Suppose $\rho_1\le(1+\epsilon)r$. On any disk of radius less
   than $\rho_1$, let $Y$ be the extension from step one.
   Since $f_t^j(Y(t))=F(t)$, the [edge estimate](MandelbrotArea/SpanExtension.lean)
   in step 1 and continuity give $|Y(t)-c|<u^8$ throughout.
   But $\rho_1<\rho_{j+1}$ forces a [first contact](MandelbrotArea/SpanContact.lean)
   in the next $j$ steps. Approaching its parameter from inside
   the disk makes $|f_t^i(Y(t))|$ arbitrarily small for some $i<j$.
   This [contradicts](MandelbrotArea/SpanExclude.lean) step 1.
