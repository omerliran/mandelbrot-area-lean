# A gap estimate from preimages of zero

Write $f_z(w)=w^2+z$, $P_i(z)=f_z^i(z)$ and $D_i(z)=(f_z^i)'(z)$.
At a center $a$ of exact period $p=n+1>1$ put $M=|D_n(a)|$.
Let $J$ be the modulus of the multiplier derivative at $a$.
Suppose the parameter disk $B(a,R)$ contains no center of period
less than $p$. In the dynamical plane put
$$
 r=\min\{|y-a|:f_a^i(y)=0,\ 0\le i<n\}.
$$

[PreimageGap](MandelbrotArea/PreimageGap.lean) proves
$$
 \frac1{16}\le rM^2,\qquad
 RJ\le C r M^2 \le C |P_j(a)D_n(a)|^2 \quad (j<n),
 \qquad C=10^{99}+32\,\mathrm{gapCost}(4096).
$$
The last inequality uses $y=P_{j+1}(a)$, which is an earlier
preimage at distance $|P_j(a)|^2$ from $a$.
The result removes the logarithmic factor from the
[earlier estimate](ReturnGaps.md). All theorem names here are under
`MandelbrotArea.Periods.Renorm.Visits.Punctures.Preimages`.

## Uniform motion relative to every earlier preimage

Continue the root $g(a)=a$ of $f_z^n(g(z))=0$ in the parameter disk.
Set $S=R/2$. For any branch $Y$ of an earlier preimage, if
$SJ>\mathrm{gapCost}(4096)$ then on $B(a,S/(10^{17}\cdot1024))$,
$$
 S|z-g(z)| \le 10^{97}|z-a|\,|Y(z)-g(z)|.
$$
See [movement](MandelbrotArea/PreimageSlope.lean). Here are the main steps.

1. [PreimageScale](MandelbrotArea/PreimageScale.lean) gives the lower
   bound on $rM^2$. The inverse branch over the disk of radius $1/(4M)$
   about zero through $a$ has image containing $B(a,1/(16M^2))$ by Koebe.
   An earlier preimage would be a critical point of $f_a^n$ there.
2. If two earlier preimages within $10^{10}r$ of $a$ are more than
   $r/1024$ apart, [PreimagePair](MandelbrotArea/PreimagePair.lean)
   uses their moving branches as coordinates. Schottky estimates bound
   the relative displacement of $z$ and $g(z)$ using these two marks.
3. In the other case, suppose $|P_j(a)|^2\le10^{10}r$ for some $j<n$.
   Take the first such $i$ and put $v=|P_i(a)|$. Then $v^2\le2r$ and
   all prior moduli exceed $16000v$. A univalent inverse provides an
   earlier preimage at depth $i$ within $\rho=16v/|D_i(a)|$ of $a$.
   It is within $r/1024$ of $P_{i+1}(a)$. Univalence and distortion
   give $2i+1=n$ and $vM\le4096$. See
   [PreimageChoice](MandelbrotArea/PreimageChoice.lean) and
   [PreimageMidpoint](MandelbrotArea/PreimageMidpoint.lean).
   This contradicts the assumed lower bound on $SJ$.
4. We can therefore use a nearest earlier preimage $Y(a)$ with
   $100r\le |P_j(a)|^2$ for every $j<n$. Write
   $e^h=(z-Y)/(g-Y)$. By [PreimageRatio](MandelbrotArea/PreimageRatio.lean)
   and [PreimageLog](MandelbrotArea/PreimageLog.lean), on any connected
   open region of the smaller disk where $\operatorname{Re}h<1$, the
   straight segment from $g(z)$ to $z$ avoids all the other orbit marks
   with room to spare. [Rigidity](MandelbrotArea/RoutedMotion.lean)
   gives at most one solution of $e^h=1$ there.
   [LevelDomain](MandelbrotArea/LevelDomain.lean) and
   [LevelUniqueness](MandelbrotArea/LevelUniqueness.lean) turn this into
   the bound $2|e^h-1|<1$ on a fixed concentric subdisk. A large
   derivative on the zero level of the real part would give a univalent
   disk covering two multiples of $2\pi i$, joined in the indicated
   half-plane.
5. [PreimageBound](MandelbrotArea/PreimageBound.lean) transfers the
   estimate to all earlier branches, giving $|z-g|\le10^{75}|Y-g|$.
   Schwarz's lemma gives the stated motion estimate. Differentiation
   and $J=2M^2|1-g'(a)|$ give the gap bound. When $SJ$ is smaller,
   the lower bound on $rM^2$ suffices.

## Comparing distinct centers

Let $b\ne a$ be any other zero of $P_n$. If $B\ge1$ and
$$
 \big(10^{100}B+8\,\mathrm{gapCost}(4096)\big)|b-a|<R,
$$
then [convert](MandelbrotArea/PreimageSeparation.lean) gives a root
$x\ne a$ of $f_a^n(x)=0$ with $B|x-a|<r$. The branch through $b$
cannot equal $g$ by the motion estimate and rigidity. Comparing it to
a nearest earlier branch gives the distance inequality.

A sufficient condition for excluding such $x$ is that, for each
$i+1<n$, there is a nonzero $y$ with $f_a^j(y)=0$ for some $j<n-i$
and $|\log(|P_i(a)|/|y|)|\le L$. Each $f_a^i/y$ omits zero and one
on $B(a,r)$. The logarithmic estimate controls its modulus relative
to the base value on a disk of radius $r/(10^8(L+12))$.
[PreimageModuli](MandelbrotArea/PreimageModuli.lean) deduces univalence
on a smaller disk and exclusion for $B=10^{11}(L+12)$.
Taking $y=P_{i+1}(a)$ gives $L=\log(8M)$ unconditionally by
$1/(4M)\le |P_i(a)|\le2$ for $i<n$. In particular
[log_spacing](MandelbrotArea/PreimageLogSpacing.lean) proves
$$
 R\le\big(10^{111}(12+\log(8M))+8\,\mathrm{gapCost}(4096)\big)|b-a|.
$$

The logarithm here can depend on the period. The separate
[contact argument](Contacts.md) avoids this dependence by working with
each moving branch individually.
