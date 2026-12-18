# A spacing theorem using only the doubled period

Let $a$ be the center of a period $p$ component and let $J_a$ be
the modulus of the multiplier derivative there. Write
$f_t(z)=z^2+t$, $P_i(t)=f_t^i(t)$, $n=p-1$ and
$M_t=|(f_t^n)'(t)|$.

**Theorem.** If $B(a,R)$ contains no center of period less than $p$
and no center of period $2p$, then
$$
  R J_a\le C,\qquad
  C = 4\cdot65536\max(163840,32\,\mathrm{gapCost}(1024)).
$$
Here [gapCost](MandelbrotArea/AllReturnGaps.lean) is the explicit function
in the [earlier return bound](ReturnGaps.md).
There is no restriction on the number of centers of the same period, or
on any higher period other than $2p$. This strengthens the period
exclusions in [FourReturns](FourReturns.md).

The [Lean statement](MandelbrotArea/DoubleSpacing.lean) is
`MandelbrotArea.Periods.Renorm.Visits.Punctures.Double.Spaced.bound`.
In particular `Double.witness` gives a shorter-period or doubled-period
center within $(C+1)/J_a$ of every center.

## A local analytic estimate

Let $h$ be analytic on a neighborhood of $\overline B(a,r)$. Suppose
$\operatorname{Re}h(a)=0$ and put
$$
 d(z)=r-|z-a|,\qquad N_h=\max_{\operatorname{Re}h(z)=0,\,d(z)\ge0}
                          d(z)|h'(z)|.
$$

If $N_h\ge163840$, choose a maximizer $z$. Write $P=|h'(z)|$.
[LevelContacts](MandelbrotArea/LevelContacts.lean) gives distinct $b,c$
in $B(z,80/P)$, both satisfying
$$
 e^{h(b)}=1,\quad |h'(b)|\ge P/2,\quad d(b)|h'(b)|\ge N_h/4.
$$
The same estimates hold at $c$. Thus bounds on the derivative at the
preimages of one control the whole level set.

Here is the argument. If $u=\operatorname{Re}h$ is positive on
$B(y,s)$ and vanishes at a boundary point $v$, apply
Borel–Carathéodory to $1/(h(y)-h(v))-1/(h(w)-h(v))$. It gives
$u(y)(s-|y-w|)\le2s|h(w)-h(v)|$. Approach $v$ radially to get
$u(y)\le 2s|h'(v)|$ in [BoundarySlope](MandelbrotArea/BoundarySlope.lean).
Choose $v$ nearest to $y$ on the zero level. If $u(z)=0$ and
$|h'|\le B$ just on that level in $\overline B(z,2s)$, then
$u\le 2sB$ on $B(z,s)$. A second application gives
$|h(w)-h(z)|\le 8B|w-z|$ for $|w-z|\le s/2$ in
[LevelBound](MandelbrotArea/LevelBound.lean).

At the maximizer take $s=d(z)/4$, $B=2P$. Cauchy's estimate and
Schwarz's lemma give $|h'(w)-h'(z)|\le P/2$ for $|w-z|<d(z)/2048$.
The function is injective there. Koebe's quarter theorem puts
$B(h(z),20)$ in the image of $B(z,80/P)$ in
[LevelScreen](MandelbrotArea/LevelScreen.lean). Two different
multiples of $2\pi i$ lie in that image.

## Application to the two returns

Set $r=R/2$. Continue the preimage $g$ satisfying $f_t^n(g(t))=0$,
$g(a)=a$ on $B(a,R)$. Put $X_i=f_t^i(g(t))$, $Y_i=X_{i+1}$ and
let $\sigma$ be the divided difference of $f_t^n$ at $t,g(t)$.
Take analytic logarithms
$$
 e^K=1+P_n\sigma=1+(t-g)\sigma^2,\qquad
 e^{H_i}=\frac{t-Y_i}{g-Y_i}\quad(i<n).
$$
A zero of the first exponential's defining expression forces a center
of exact period $2p$ by [LimitedSlope](MandelbrotArea/LimitedSlope.lean).
Earlier periods are excluded, so both differences in the ratio are
nonzero. At any regular preimage of one for $e^K$ the square factor
forces $t=g(t)$. The preimages of one for $e^{H_i}$ are precisely
these branch contacts. At a contact $b$,
[the derivative identities](MandelbrotArea/DoubleMark.lean) give
$$
 |K'(b)|=J_b/2,\qquad
 |K'(b)|=(|P_i(b)|M_b)^2 |H_i'(b)|.
$$

Suppose $N_K\ge C/4$. Put $T=|P_i(b)|M_b$. The lower bound $4T\ge1$
holds at every contact. If $T\le1024$ then $rJ_b\le
\mathrm{gapCost}(1024)$ by the return bound, since $B(b,r)\subset B(a,R)$.
For larger $T$ use the derivative ratio directly.
[DoubleComparison](MandelbrotArea/DoubleComparison.lean) and the local
estimate give $N_{H_i}\le N_K/65536$ for all $i<n$.

Use the two regular contacts $b,c$ for $K$. Both have $g(b)=b$ and
$g(c)=c$. The [increment bound](MandelbrotArea/LevelComparison.lean)
for the $H_i$ on $B(b,160/P)$ gives $2|e^{H_i}-1|<1$ there. Equivalently,
$$
  2|t-g(t)|<|g(t)-Y_i(t)|\qquad(i<n).
$$
Thus the analytic deformation moving $g(t)$ linearly to $t$ misses
the other orbit marks. [Rigidity](MandelbrotArea/LinearBridge.lean)
forces $b=c$, contradicting distinctness. The case $p=1$ uses $g=0$
directly. This gives [the bound](MandelbrotArea/DoubleConflict.lean)
since $RJ_a/4\le N_K$.

## Coverage

[DoubleCoverage](MandelbrotArea/DoubleCoverage.lean) proves
[coverage](Towers.md) for a nonattracting parameter $c$ if these
exclusions hold with $R=\delta|c-a|$, $\delta>0$ fixed, for centers
of unbounded periods. There is also a finite-family version for $N$
distinct centers satisfying $|c-a|^2\le LNR^2$ for fixed $L$ and
every sufficiently large $N$. The proofs use $\pi\le J_a^2|U_a|$,
where $U_a$ is the component.

Failure of coverage forces a shorter-period or doubled-period neighbor
within $\delta |c-a|$ at every sufficiently late nearest center, for
every fixed $\delta>0$. The proof does not exclude this kind of
crowding at infinitely renormalizable parameters.
