# When a bounded number of critical visits gives an inverse on a neighborhood

Research argument, 26 December 2026. This note is informal. It uses a recent result on wandering domains. The existence of the required scales for arbitrary satellite sequences is open here.

## The criterion

Write $f(z)=z^2+c$. Suppose that for some $\Lambda>1$ every solution of $f^m(z)=z$, $m\ge 1$, satisfies $|(f^m)'(z)|\ge\Lambda$. A failure of the center estimate for an infinite return has this property by [repulsion of every periodic orbit](MandelbrotArea/LevelExpansion.lean) and [the weak-cycle argument](MandelbrotArea/StationaryRegularity.lean).

Let $q_i>1$ tend to infinity and take nondegenerate compact connected sets $K_i$ with
$$
 0\in K_i,\qquad f^{q_i}(K_i)=K_i,\qquad
 \#(K_i\cap f^jK_i)\le 1\quad(0<j<q_i).
$$
For example, one can use a central filled set, or the union of all the child tiles at the central contact of a direct satellite step. In the latter case $q_i$ is the parent period, and different translates of the union are disjoint. Write $r_i=\max_{K_i}|z|$.

**Claim.** Suppose for fixed $\rho>1$ and $N<\infty$ that
$$
 \#\{1\le j<q_i: |f^j(0)|<\rho r_i\}\le N.
 \tag{1}
$$
Then for some $\delta>0$ and every sufficiently large $i$ there is a univalent inverse of $f^{q_i-1}$ on the $\delta r_i$ neighborhood of $K_i$, sending $f^{q_i}(0)$ to $c$ and taking $K_i$ onto $f(K_i)$. The same conclusion holds if (1) is replaced by uniform boundedness of $f^{q_i}(r_i z)/r_i$ on a fixed-radius neighborhood of $K_i/r_i$.

The degree bound in (1) allows several folds. The proof rules out every extra fold approaching the marked continuum. It then checks that the selected inverse extends over a common neighborhood. The degree over the entire round disk in (1) may be larger than two.

## 1. Compactness from counting

Put $H_i=K_i/r_i$, $M_{i,j}(z)=f^j(r_i z)/r_i$ and $F_i=M_{i,q_i}$. Pull back the disk of radius $\rho r_i$ one quadratic at a time along the component containing $K_i$. Each component is a disk. A pullback has degree two precisely when the target contains $c$ and otherwise has degree one on each component. A doubling at the step with $j-1$ subsequent images requires $f^j(0)$ in the original disk. Including the critical step, the degree is at most $D=2^{N+1}$.

In rescaled coordinates let $\phi_i$ be a Riemann map from the unit disk to this pullback component, taking 0 to 0. Then $F_i\circ\phi_i/\rho$ is a finite Blaschke product of degree at most $D$. At every point of $\phi_i^{-1}(H_i)$ one factor has modulus at most $\rho^{-1/D}$. This connected set containing 0 is covered by at most $D$ closed hyperbolic balls of fixed radius about the zeros. A chain of intersecting balls puts the whole set in a fixed smaller disk $|w|\le t<1$. Since $H_i$ reaches radius 1, Koebe growth gives $|\phi_i'(0)|\ge(1-t)^2/t$. Distortion and quarter at points of $|w|\le t$ give a uniform positive distance from $H_i$ to the component boundary. Hence $F_i$ is uniformly bounded on a fixed neighborhood.

Pass to a subsequence with $H_i\to H$ in Hausdorff distance and $F_i\to F$ locally uniformly on a neighborhood of $H$. The limit is a continuum through 0 reaching radius 1, and $F(H)=H$. Thus $F$ is nonconstant. We have $F'(0)=0$ and $t_0=F(0)\ne0$, since a superattracting fixed point would persist with a nearby multiplier of modulus less than one. It suffices to prove the conclusion on a further subsequence of every subsequence, by contradiction with a sequence of failed widths tending to zero.

## 2. A persistent intersection

A full compact set in the plane is one with connected complement.

**Lemma.** Suppose $G_i\to G$ locally uniformly and holomorphically near $R\cup T$, where $R,T$ are full continua of empty interior. Suppose $R_i\to R$ and $T_i\to T$ are Hausdorff limits of continua mapped into themselves by $G_i$. If $I=R\cap T$ is connected and nondegenerate, and every periodic point in $I$ repels, then for each fixed $k$ and all sufficiently large $i$ there are at least $k$ distinct periodic points of $G_i$ in $R_i\cap T_i$.

We first find a fixed point of $G$ in $I$ with two distinct local approaches from the exterior that persist under approximation. The set $I$ is full since its complement is a union of two connected open sets meeting near infinity. The sets $I,R,T$ are forward invariant.

### Exterior domains at a repelling point

Let $Z$ be any of $I,R,T$, and let $x\in Z$ be a repelling fixed point. Use a linearizing coordinate $\phi$ with derivative 1 at $x$, sending it to 0 and conjugating $G$ locally to multiplication by $\lambda=G'(x)$. Use the same coordinate for all three sets. For a small closed coordinate disk let
$$
 K=\{u: |u|\le r,\ \phi^{-1}(u)\in Z\},\qquad
 S_Z=\{w:\lambda^{-n}w\in K\text{ for all sufficiently large }n\}.
$$
On every bounded disk the closed sets $\lambda^n K$ eventually decrease, by forward invariance. Thus $S_Z$ is closed, lies in $K$ inside the chart, is invariant under both dilations and meets every circle centered at 0 by connectedness and compactness. It has empty interior, by scaling into the chart. Every compact subset of its complement eventually avoids $\lambda^nK$. Call the complementary components channels. Replacing $G$ by a power gives the same $S_Z$.

For a channel $W$ and $w_0\in W$, the domains $\Omega_n=\lambda^n((\widehat{\mathbb C}\setminus Z)-x)$ have pointed kernel $W$. Indeed $\eta_n(w)=\lambda^n(\phi^{-1}(\lambda^{-n}w)-x)$ and the local inverses converge to the identity on compact sets. Each compact subset of $W$ eventually belongs to $\Omega_n$ and every finite point of $S_Z$ is approximated by omitted points. Conformal maps of $\Omega_n$ to the right half-plane sending $\eta_n(w_0)$ to 1 converge subsequentially to a conformal bijection $V$ from $W$ to that half-plane. To justify this, use normality on $W$ and normality of the inverse maps, which omit three points converging to three distinct points of $S_Z$. At the basepoints the derivative products are 1, so both limits are nonconstant. The inverse limit omits all of $S_Z$ by Hurwitz and cannot take infinity by openness and unboundedness of $S_Z$. Its image lies in $W$. Both inverse identities pass to the limit.

### Periodicity of channels

Let $\chi$ map the exterior of $Z$ conformally to $|z|>1$ with infinity fixed, and extend $g=\log|\chi|$ by zero on $Z$. This extension is continuous and subharmonic at all finite points. On a small collar the maximum principle applied to $g\circ G$ gives
$$
 g(Gz)\le Cg(z),\qquad C>1.
 \tag{2}
$$
Indeed both vanish on $Z$, and one can choose $C$ by compactness on the outer level curve. For $z_n=\phi^{-1}(\lambda^{-n}w_0)$ the heights $h_n=g(z_n)$ are eventually positive, tend to zero and satisfy $h_{n-1}\le Ch_n$. The hyperbolic distance from $z_n$ to infinity in the exterior is $\log\coth(h_n/2)=O(n)$.

In the chart the initial part of a geodesic to infinity lies in $\lambda^{-n}W$ until exiting a fixed small disk, since $S_Z$ lies in $K$ there. It crosses $n+O(1)$ successive shells $b|\lambda|^{-j-1}\le |u|\le b|\lambda|^{-j}$ for fixed small $b$. Take the last hit of each inner radius before the first hit of its outer radius. These crossings have disjoint parameter interiors. At least half have uniformly bounded hyperbolic length. In this chart the exterior density is bounded below by a fixed positive constant divided by distance to $K$. This follows from Koebe quarter after moving a point of $Z$ away from $x$ to infinity by a Möbius map and using local bi-Lipschitz bounds. Each short crossing has Euclidean length at least $b(1-|\lambda|^{-1})|\lambda|^{-j}$, so somewhere on it a disk of radius $d|\lambda|^{-j}$ misses $K$, with fixed $d>0$ small. That disk lies in $\lambda^{-n}W$. Multiplying by $\lambda^j$ gives disks of one fixed radius in a bounded region, in the channels $\lambda^{j-n}W$. These cannot all be distinct for arbitrarily large $n$. Every channel is therefore periodic.

If $p$ is a period of $W$, multiplication by $\lambda^p$ is a hyperbolic automorphism of $W$. The hyperbolic distance from $w$ to $\lambda^{kp}w$ is at least $kp\log|\lambda|/2$ by Koebe quarter and $0\notin W$. This excludes elliptic and parabolic automorphisms by the disk normal forms. Its axis has compact fundamental segments, and inverse powers of a segment converge to zero.

### Counting fixed points in a collar

Take $Z=I$ and let $m$ be its number of fixed points. All are isolated and simple. Take an outer equipotential $g=b$ so small that its closed interior lies in the analytic domain, satisfies (2) and contains no other fixed points. For small $\epsilon>0$ consider
$$
 G(z)-\chi^{-1}(e^\epsilon\chi(z)).
 \tag{3}
$$
On the positively oriented outer equipotential the difference winds $m$ times about zero, by uniform approximation to $G(z)-z$. On the positively oriented inner equipotential $g=a=\epsilon/(2C)$ the first term stays in the disk bounded by the curve traced by the second, since $Ca<a+\epsilon$. Contracting the first term inside this disk gives winding one. The argument principle gives precisely $m-1$ zeros counted with multiplicity in the intervening annulus. In particular $m\ge1$.

An invariant channel $W$ at $x$ accounts for at least one zero near $x$. Take any sequence of $\epsilon$ decreasing to zero. Choose the first sufficiently late $n$ with $h_n\le\epsilon<h_{n-1}$, so $n\to\infty$ and $1\le\epsilon/h_n\le C$. Extract a limit $c_*\in[1,C]$ of the ratios. Set $\zeta_n=\chi(z_n)/|\chi(z_n)|$. Use the normalized maps
$$
 V_n(w)=\frac{1}{\tanh(h_n/2)}
 \frac{\chi(x+\lambda^{-n} w)/\zeta_n-1}{\chi(x+\lambda^{-n}w)/\zeta_n+1}.
$$
They send $\eta_n(w_0)$ to 1. Extract the limit $V$ as above. On compact subsets of $W$ we have
$$
 U_n(w)=\frac1{h_n}\log\!\left(\frac{\chi(\phi^{-1}(\lambda^{-n}w))}{\zeta_n}\right)
 \ \longrightarrow\ V(w)
$$
since the local logarithm near 1 equals $2\operatorname{artanh}(\tanh(h_n/2)V_n(\eta_n(w)))$.

By (2), $J=V\circ(\lambda\,\cdot)\circ V^{-1}$ satisfies $\Re J(v)\le C\Re v$. A finite pole of this half-plane automorphism contradicts the inequality on the inward normal. Thus $J(v)=A v+iB$ with $A>0$ and $B$ real. At $w_0$ one has $A=\lim h_{n-1}/h_n\ge1$. Hyperbolicity rules out $A=1$. Now $V(\lambda w)-V(w)=c_*$ has a simple solution since $(c_*-iB)/(A-1)$ belongs to the right half-plane. Rouché on a small disk gives a solution of $U_n(\lambda w)-U_n(w)=\epsilon/h_n$. Exponentiating gives a zero of (3) tending to $x$. Its height is at least $\epsilon/(C-1)>a$ by (2). This extraction works on every input sequence, proving the assertion for all sufficiently small $\epsilon$ in any fixed neighborhood of $x$.

If every fixed point had an invariant channel, disjoint neighborhoods of them would give $m$ zeros, exceeding the count. Some fixed point has no invariant channel. As $S_I$ has empty interior its complement is nonempty, and this point has at least two channels.

### Passing back to the finite sets

At that point $S_I\subset S_R$, and each channel for $I$ contains a channel for $R$ by empty interior of $S_R$. The same applies to $T$. Work separately with $Z=R,T$ and $Z_i=R_i,T_i$.

On a fixed small closed disk about $x$ the inverse germ $g_*$ of $G$ fixing $x$ and its continuations $g_i$ for $G_i$ are contractions into that disk, with a common Lipschitz bound $b_0<1$. This follows by convergence on a larger neighborhood and the inverse theorem. Their fixed points $x_i\to x$ are the unique nearby continuations of $x$.

Choose axes in two distinct periodic channels of $Z$. After a common large inverse dilation the fundamental segments lie in this physical disk and avoid $Z$ by the decreasing-set property. Their entire inward tails avoid $Z$ by forward invariance. The two tails are simple and disjoint except at the added endpoint $x$. Join their exterior ends by a simple path off $Z$ by fullness. Trim it at its first hit of the second tail and last preceding hit of the first. Its union with the remaining inward tails is a Jordan curve through $x$ and otherwise off $Z$. Both open sides meet $Z$. An empty side near $x$ would give a connection between the two tails off $Z$ inside the chart, using a half-disk in a Jordan–Schoenflies coordinate, contrary to the distinct channels. Choose one witness in $Z$ on each side.

From the new outer endpoint $z$ of each tail use its segment to $g_*^p(z)$, where $p$ is the channel period. Append a short straight segment to $g_i^p(z)$, avoiding $Z_i$ by compact clearance. Generate subsequent segments by $g_i^{kp}$. They miss $Z_i$ because their forward images miss it. The loops with the old outer joining path converge uniformly to the original one, using a common parametrization with a pause for each added segment. Indeed
$$
 \sup_{k\ge0}\|g_i^k-g_*^k\|\le\frac{\|g_i-g_*\|}{1-b_0}
$$
on the disk. Each loop avoids $Z_i$ except possibly at $x_i$. Points of $Z_i$ approximating the two witnesses have distinct winding numbers for all large $i$. Connectedness forces $x_i\in Z_i$. Simplicity of the approximating loops is unnecessary.

Uniqueness gives the same $x_i$ for $R_i,T_i$. For a second point pass to a power with an invariant channel at $x$ for $I$. The count now selects a different point. Repeating with successive multiples preserves all the previous invariant channels. Each fixed power converges near the invariant compacta on shrinking the neighborhood. Take disjoint neighborhoods of the finitely many selected points and one common large index. This proves the lemma.

## 3. Excluding an earlier preimage of zero

Return to $F_i$ and $H$ of §1. We claim that a fixed neighborhood $W$ of $H$ misses all zeros of all $M_{i,\ell}$ with $0<\ell<q_i$ for large $i$. Otherwise there are $\ell_i$ in that range and $u_i\to u\in H$ with $A_i(u_i)=0$, where $A_i=M_{i,\ell_i}$. Take a connected neighborhood of $H$ on which $|F_i|\le B$ for some fixed $B>0$. The remaining iterate $P_i=M_{i,q_i-\ell_i}$ has $|P_i(v_i)|>B$ somewhere on $|v_i|=2B$. Otherwise the closed disk of radius $2B$ maps strictly inside itself, giving an attracting fixed point by Schwarz's lemma and the argument principle. Since $P_i$ is even and $P_i A_i=F_i$ under composition, $A_i/v_i$ omits both signs of 1 there. Montel and the moving zero give a holomorphic subsequential limit of $A_i$ after also extracting $v_i$. Indeed any pole of a nonconstant spherical limit is excluded by Hurwitz applied to the reciprocal on a small disk there. A constant limit must be zero, again giving an attracting fixed point for the approximants. Write $A$ for the nonconstant limit.

The sets $T_i=A_i(H_i)$ converge to a nondegenerate continuum $T=A(H)$. The commutation identity $F_i\circ A_i=A_i\circ F_i$ gives convergence of $F_i$ near $T$ after extraction. For each $h\in H$ choose a small disk at $h$ whose images by $F_i$ stay compactly in the convergence neighborhood of $A_i$. The compositions are bounded on the disk. Its images by $A_i$ cover a common disk about $A(h)$ for large $i$ by Rouché. Use a finite covering of $T$ and normality. Thus $F(T)=T$ and the intersection $H\cap T$ contains both $0=A(u)$ and $t_0=F(0)\ne0$.

### Fullness and empty interior

Put $K=H\cup T$, or simply $K=H$ if no such preimage sequence is being tested. It is a continuum. Its fill $\widehat K$ is $K$ with all bounded complementary domains added. The entire functions $F_i$ converge also on a neighborhood of the fill. Indeed on the boundary of a sufficiently small filled metric neighborhood of $K$ they converge uniformly, so apply the maximum principle to their differences. The fill is forward invariant by the maximum principle for polynomial compositions with $F$ and the polynomial hull description of the planar fill. For each $m>0$ the component of the domain of $F^m$ containing $\widehat K$ cannot have $F^m$ equal to the identity, since $(F^m)'(0)=0$. Every fixed point of $F^m$ there is isolated and repels by Rouché, convergence of iterates near its orbit, and the original gap $\Lambda$.

Choose a bounded Jordan disk $V_0$ compactly contained in the analytic domain and containing $\widehat K$ in its interior. The interior of the set trapped forever in $V_0$ has simply connected components. In fact a Jordan curve there has all iterated images in the disk. Inductively its interior does too, since a holomorphic map on and inside the curve maps the interior into the fill of the boundary image. Each component maps into a component by openness.

If $\widehat K$ had interior, a point in that interior would have orbit compactly contained in $V_0$. By [Prochorov, Rempe and Waterman, Theorem 1.3(1)](https://arxiv.org/pdf/2609.28279#page=3), the orbit must eventually enter a periodic trapped component $B$ of some period $m$. This component meets $\widehat K$ and lies in the preceding component of the $m$-step domain. An interior fixed point of $F^m:B\to B$ contradicts Schwarz–Pick and repulsion. Denjoy–Wolff then gives escape from compact subsets of $B$.

Successive points of the return orbit have bounded hyperbolic distance by Schwarz–Pick, hence Euclidean steps tending to zero by Koebe distortion and the vanishing distance to the boundary of $B$. The cluster set is connected and contained in the finite set of fixed points of $F^m$ on $\widehat K$. This would give convergence to a repelling fixed point, impossible unless it were hit, which would force it into $B$. Thus $\widehat K$ has empty interior and equals $K$.

For $K=H\cup T$, each of the two pieces is therefore full of empty interior. Their intersection is connected by plane unicoherence, also expressed in [the solid intersection lemma](MandelbrotArea/SolidIntersections.lean). The lemma of §2 applies since $0$ and $t_0$ are distinct common points. It gives two distinct periodic points in $H_i\cap T_i$ for large $i$, contradicting the contact bound at $\ell_i$. In the disjoint case one such point already suffices. This proves the claimed exclusion.

## 4. Identifying the inverse sheet

Shrink $W$ into the convergence domain. For $\eta>0$ let $V_\eta$ be the complement of the unbounded component of $\{z:\operatorname{dist}(z,H)\ge\eta\}$. It is a bounded simply connected open set. Each point joins a nearest point of $H$ by a segment inside $V_\eta$. Indeed until the segment first enters the open metric neighborhood it lies in one bounded component of the closed complement. The remaining segment stays in the neighborhood. Also
$$
 e_\eta=\sup_{z\in V_\eta}\operatorname{dist}(z,H)\to0.
$$
A contrary limit point off the full continuum $H$ would have a compact path off $H$ to a large circle, placing its whole neighborhood in the unbounded component for small $\eta$. The same filled neighborhoods used for $K$ in §3 contain its fill and have boundary at distance $\eta$ from $K$, even before fullness is known.

For sufficiently small fixed $\eta$ put $V=V_\eta$. For large $i$ one component $C_i$ of $F_i^{-1}(V)$ contains $H$ and $H_i$, since a common connected neighborhood of $H$ maps into $V$. We need the local surjectivity
$$
 F_i(C_i\cap W)=V.
 \tag{4}
$$

For each $u_0\in H$ choose a disk $D$ about it compactly in $W$ whose boundary image under $F$ avoids a disk of radius $4a$ about $F(u_0)$, with $a>0$. Choose $D'$ about $u_0$ compactly in $D$ with $F(D')$ in the concentric disk of radius $a$. Use a finite cover of $H$ by the smaller disks. Take $e_\eta$ less than the smallest $a$, and then $i$ so large that $\|F_i-F\|_H<\min(\eta,\min a)$ and each boundary image for $F_i$ still avoids the disk of radius $3a$.

For $v\in V$ join it to a nearest $h\in H$. Choose $u\in H$ with $F(u)=h$, and a smaller disk $D'$ containing $u$. Append the short segment from $h$ to $F_i(u)$. The resulting path lies in one component $O$ of $V\cap B(F(u_0),3a)$. The component through $u$ of $D\cap F_i^{-1}(O)$ maps properly and openly onto $O$, by the boundary avoidance and relative closedness of the component. It lies in $C_i\cap W$, proving (4).

Start with $\psi_{q_i}(z)=r_i z$ on $V$. Descend from $\ell=q_i-1$ to 1, retaining the identity
$$
 \psi_{\ell+1}(F_i(u))=f^{\ell+1}(r_i u)\qquad(u\in C_i).
$$
If $\psi_{\ell+1}(v)=c$ for some $v\in V$, lift $v$ using (4). The identity then gives $f^\ell(r_i u)=0$ for some $u\in W$, contrary to §3. Take an analytic square root $\psi_\ell$ of $\psi_{\ell+1}-c$ on $V$, choosing its sign for agreement after composition at $u=0$. The identity with $f^\ell(r_i u)$ holds on the whole of $C_i$ by connectedness, since the quotient takes only the two signs. Consequently
$$
 f^{q_i-1}(\psi_1(z))=r_i z,\qquad
 \psi_1(F_i(0))=c,\qquad \psi_1(H_i)=f(K_i).
$$
Here the final equality uses $F_i(H_i)=H_i$. Thus $z\mapsto\psi_1(z/r_i)$ is the required univalent inverse on $r_i V$, which contains the $(\eta/2)r_i$ neighborhood of $K_i$ for large $i$. This proves the criterion.

## 5. Earlier critical values

The same hypotheses force a common gap between the earlier critical values and the entire continuum. For some $d>0$ and all large $i$,
$
  \operatorname{dist}(f^s(0),K_i)\ge d r_i\qquad(1\le s<q_i).
  \tag{5}
$
In particular, every inverse branch of $f^{q_i-1}$ extends over a common simply connected neighborhood in the rescaled plane.

First, $F(t_0)\ne t_0$. Take $W$ bounded in §4 and set $P_i(v)=(\psi_1(v)-c)/r_i^2$ on $V$. By the descent identity, $P_i(F_i(u))=u^2$ on $C_i$. Every $v\in V$ has such a lift in $W$ by (4), so $|P_i|\le\sup_W |u|^2$. A holomorphic subsequential limit satisfies $P(F(u))=u^2$ on $H$. In particular $P(t_0)=0$ and $P(F(t_0))=t_0^2\ne0$.

Suppose now that $w_i=M_{i,s_i}(0)\to w\in H$, $0<s_i<q_i$. Set $A_i=M_{i,q_i-s_i}$ and $B_i=M_{i,s_i}$. On the same small connected neighborhood of $H$ we have
$
 F_i=A_i\circ B_i=B_i\circ A_i.
$
The omitted pairs of §3 give holomorphic subsequential limits $A,B$ there. Boundedness of $B_i(0)=w_i$ and $A_i(w_i)=F_i(0)$ excludes escape to infinity. On a small neighborhood of 0, $F=A\circ B$ since $B(0)=w\in H$. Thus both limits are nonconstant.

Apply the extension and filling arguments of §3 with $T_i=A_i(H_i)$ and $T=A(H)$. This time $H\cap T$ contains $t_0=A(w)$ and hence $F(t_0)\ne t_0$. The persistent intersection lemma again gives two common periodic points at finite stages, contrary to the contact bound at $q_i-s_i$. This proves (5). All critical values of $f^{q_i-1}$ belong to this list by the chain rule. Properness and simple connectivity on a sufficiently small filled tube now give the branch assertion.

## 6. A test involving just the nearest earlier preimage

Suppose $c$ satisfies `InfiniteReturns` and fails `Ample`. For $q>1$ define
$
  a(q)=\min\{|x|: f^j(x)=0,\quad 1\le j<q\}.
$
This is a minimum over a finite nonempty set. The critical point is not periodic by repulsion. At a sequence of returns as in the criterion, the following are equivalent.

1. $\liminf_i a(q_i)/r_i>0$.
2. For each fixed $\rho>1$ the count in (1) is bounded uniformly in $i$. The bound may depend on $\rho$.
3. The count is bounded for some fixed $\rho>1$.
4. The normalized returns are uniformly bounded on a fixed-radius neighborhood of $H_i$ for all large $i$.

For the first implication, take $b>0$ with $a(q_i)\ge b r_i$ eventually. Apply [visits_before_return](MandelbrotArea/ReturnVisitBound.lean) with $n=q_i-1$, radius $b r_i$ and enlargement $\max(1,\rho/b)$. The finite set of indices consists of $j-1$ for the visits at times $j$ in (1). A finite prefix can be included by increasing the bound. The second implication is immediate and the third is §1. The last property implies the first by §3, since $0\in H_i$.

Only the estimate used in the first implication is proved here in Lean. Its proof selects the last counted visit. Each preimage of zero through the corresponding time, when written after one quadratic step, has distance at least $(b r_i)^2$ from $c$. This gives the shield condition at that visit. The nearest-root comparison bounds the scale by a constant times the size of the last visit. Uniform regularity then gives the lower separation needed for the existing counting theorem. There is no assumption on preimages at time $q_i$.

## Limits of the argument

The nondegeneracy in §2 matters. For $a_i\uparrow3\sqrt3/2$ from below set $G_i(z)=a_i z(1-z^2)$, $b_i=2a_i/(3\sqrt3)$ and $s_i=G_i(b_i)$. For large $i$ the disjoint intervals $[s_i,b_i]$ and $[-b_i,-s_i]$ both map onto themselves. On the positive interval the maximum occurs at $1/\sqrt3$, while $G_i(s_i)>s_i$ and $G_i(b_i)=s_i$. The two limits meet only at the repelling fixed point 0. In §3 the two distinct points in the intersection come from the actual preimage of zero and its image.

The remaining [satellite obstruction](InfiniteCoverage.md#satellite-contacts-and-quadratic-growth) allows slowly growing periods. We have not deduced (1) at arbitrarily large genuine periods from the growth bound or from recurrence. A bound on visits at an arbitrary shrinking scale does not compare that scale to the radius of the entire chosen continuum. The criterion supplies a dynamical inverse. Producing attracting components in the parameter plane is a further step.
