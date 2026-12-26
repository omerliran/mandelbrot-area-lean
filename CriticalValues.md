# Stationary multipliers and one closed inverse

**Proposed mathematical argument, December 26, 2026.** This is a plan for proving the missing regularity assumption in [the coverage argument](MultiplierSheets.md). The implication from that assumption to coverage in the two stated cases has passed Lean verification. The argument for the assumption below still needs verification. The existence of the requisite disks or weak cycles at every infinitely renormalizable parameter and the value of the area sum are separate questions.

The reference is Manvir Jaswal, [*Nearly neutral cycles of unicritical polynomials*](https://hexagonmath.org/2612.06494v1), especially §§6 and 10.3. The main changes here are a choice of two different charts, a single closed inverse lift around one circle, the normalization of the displacement and a primitive argument on the images of a single segment. We give the details because these changes and their interaction with the limit are potential sources of error. No assertion from this preprint is used as a Lean axiom.

## What Lean verifies so far

**Unconditional regularity away from 1.** Fix $\varepsilon>0$. There exists $R>1$ such that for every parameter and every exact cycle with $1<|\mu|<R$ and $|\mu-1|\ge\varepsilon$, the derivative of the marked system is invertible. See [regular_away](MandelbrotArea/StationaryUniform.lean). In particular a counterexample sequence to the full estimate must have **complex** multipliers tending to 1. The proof does not yet exclude this last possibility.

The code follows §§1–4 and the first part of §5, with several changes to the argument.

* Starting with singularity of the exact marked equations, [the transfer calculation](MandelbrotArea/StationaryTransfer.lean) supplies the invariant differential via the cyclic residue recurrence. This works for parameters outside the connectedness locus too. [The second derivative identity](MandelbrotArea/StationarySecond.lean) identifies the simple coefficients.
* [The shrinking disks](MandelbrotArea/StationaryHoles.lean) and [the global source-plane estimate](MandelbrotArea/StationaryTotal.lean) give $\int \Delta\le 4\pi(|\mu|^4-1)$. This weaker version of the small-mass bound in §1 suffices. [The exact path identity](MandelbrotArea/StationaryPath.lean) and [integrated bounds](MandelbrotArea/StationaryComparison.lean) give the estimates for one or two inverse branches, counting the final node. By [the identity criterion](MandelbrotArea/StationaryIdentity.lean), if the mass of a second lift exceeds the first lift's transport error plus both defect budgets, the lifts agree on the connected chart.
* [The frame](MandelbrotArea/StationaryFrame.lean) uses successive doublings of the radii. At the selected scale doubling fails somewhere, either by encountering another mark or by failure of the inverse. This gives a factor of two when locating the first neighboring mark. [The scale ratios](MandelbrotArea/StationaryRatios.lean) are exact.
* Work at a mark of least radius. [The profile](MandelbrotArea/StationaryProfile.lean) normalizes the differential by a quarter-circle maximum and controls the simple coefficients. A [uniform mass bound from below](MandelbrotArea/StationaryFloor.lean) follows by clearing finitely many nearby poles and controlling the distant part up to an affine function. This avoids taking a global meromorphic limit in §4.
* On the principal two-turn inverse, [the integral budget](MandelbrotArea/StationaryBudget.lean) bounds the normalized triangle defect by twice the total loss. [Saturation](MandelbrotArea/StationarySaturation.lean) uses compactness and the maximum principle to show that the absolute error tends to zero on every compact subset of the punctured inner disk. [One error bound](MandelbrotArea/StationaryPatch.lean) then applies to every moving subpatch.
* [The finite choice of tracks](MandelbrotArea/StationaryTracks.lean) fixes both the path clearance and distortion bound uniformly in the period. A [closed lift](MandelbrotArea/StationaryCircle.lean) gives an inverse on the full disk. Otherwise [the competing lift](MandelbrotArea/StationaryAlternate.lean) is spliced into the two-turn inverse on the original input chart. It has [bounded overlap](MandelbrotArea/StationaryCrowding.lean) and [positive normalized mass](MandelbrotArea/StationaryAlternateMass.lean). Thus the comparison forces [closure and univalence](MandelbrotArea/StationaryClosure.lean).
* [Propagation](MandelbrotArea/StationaryPropagate.lean) gives injective disks of every prescribed enlargement at every mark once the multiplier excess is sufficiently small. [Failed doubling](MandelbrotArea/StationaryNearby.lean) now supplies a second fixed point within twice some frame radius. [Linear approximation](MandelbrotArea/StationaryAffine.lean) at that pair yields $|\mu-1|\le512/R$ for a common injectivity enlargement $R\ge64$. The limit argument is uniformized by testing arbitrary contrary sequences.

**Reduction at multiplier 1.** The [main conditional theorem](MandelbrotArea/StationaryKey.lean), `regular_of_limits`, reduces the remaining problem to two conclusions about any sequence of these singular cycles. Use a complex chart taking the smallest mark and its nearest neighbor to $0,1$ respectively. Write $F_n$ for the full return in that chart. Let $q$ be a nonzero locally uniform limit off the marks of the pulled-back differential divided by $M_n$, and let $d$ be the limit of $1/M_n$. The limits are taken along one ultrafilter. Lean constructs such a $q$ and $d$. The two conclusions still required are

1. The displacements $v_n=(F_n-\mathrm{id})/(\mu_n-1)$ converge locally uniformly to an entire $v$.
2. The identity $v^2 q=d$ holds away from the limiting marks.

The theorem includes the possibility $d=0$. In that case the product identity forces $v$ to vanish identically, contradicting $v'(0)=1$. For $d>0$ Lean proves the contradiction by the primitive described in §8. Neither limiting conclusion is an axiom of the development. Both appear explicitly in the hypothesis of the conditional theorem.

* [Closest coordinates](MandelbrotArea/StationaryFocus.lean) have scale between one and sixteen times the smallest frame radius, so their marks are $1/16$-separated. The second selected mark is at unit distance and there is no closer one. [The limiting marks](MandelbrotArea/StationaryMarks.lean) are closed and discrete. The [nonzero differential limit](MandelbrotArea/StationaryModel.lean) comes from compactness on every compact subset avoiding them. No global convergence near poles is assumed.
* [Bounded returns](MandelbrotArea/StationaryContact.lean) yield [affine isometries](MandelbrotArea/StationaryIsometry.lean) by using the derivative of the complementary iterate at the image of a point. Both factors are asymptotically bounded below by one and the product approaches one. This avoids first identifying the preimages of moving marks in all charts. [Composition and commutation](MandelbrotArea/StationaryCompose.lean) hold also when the labels cross a full period.
* [Forward comparison](MandelbrotArea/StationaryForward.lean) yields a [scaled defect bound](MandelbrotArea/StationaryScaledBudget.lean) of $60\pi N|\mu-1|/M$ on every eligible compact set. Here $N$ bounds the overlap of the forward images at times $0,\ldots,p-1$. It can be chosen for [any fixed compact](MandelbrotArea/StationaryZoomOverlap.lean). For [finite limiting marks](MandelbrotArea/StationaryFiniteOverlap.lean) their cardinality works independently of the compact. For integer marks acting by translations the [open strip](MandelbrotArea/StationaryStripOverlap.lean) has overlap at most one on every fixed compact subset.
* [Transport](MandelbrotArea/StationaryNormalized.lean) gives the same limiting normalized differential through any sequence of intermediate iterates. The [cubic growth bound](MandelbrotArea/StationaryPolynomialGrowth.lean) is uniform at every fixed clearance from the marks. Lean also proves the [first variation formula](MandelbrotArea/StationaryVariation.lean) under convergence of the rescaled displacements and a [moving-pole lemma](MandelbrotArea/StationaryMovingPole.lean).
* Given the displacement limit, [equivariance](MandelbrotArea/StationaryEquivariant.lean) and unit derivatives at the marks follow. The product identity rules out [rotations](MandelbrotArea/StationaryNoRotation.lean). The remaining [translation case](MandelbrotArea/StationaryPeriods.lean) has exactly the integers as limiting marks. The [reciprocal calculation](MandelbrotArea/StationaryReciprocal.lean) uses [periodicity and polynomial growth](MandelbrotArea/StationaryPowerGrowth.lean). [The entire test](MandelbrotArea/StationaryTest.lean) and the [periodic contradiction](MandelbrotArea/StationaryPeriodicEnd.lean) implement §8, including the divided differences at poles.

The endpoint argument in the code only requires cubic growth at the two ends. The periodic difference of reciprocals then has polynomial growth, hence is a polynomial and is constant by periodicity. The stronger estimates in the informal argument are used in the proposed proof of the product identity.

## Target

For $P(z)=z^2+c$, there exists $\eta>0$ such that at every exact $p$-cycle with $1<|\mu|<1+\eta$ the locally continued multiplier has nonzero parameter derivative. At a marked root of $P^p(z)-z$, the derivative in $z$ is $\mu-1$. Thus the determinant of the marked equations is, up to sign, $(\mu-1)\mu'(c)$. For $p=1$ the derivative is $2/(1-\mu)$.

Assume a contrary sequence, with $p\ge2$, $B=\{b_i\}_{i\bmod p}$ an exact cycle, $P(b_i)=b_{i+1}$, $F=P^p$, $\mu=F'(b_i)$, $|\mu|>1$, $|\mu|\to1$, and $\mu'(c)=0$. All data may vary. Extract subsequences as specified below. Only elementary complex analysis, finite packing, the mass identities proved below, and the elementary topology of simple polygons are used.

## 1. Mass of the differential

Set
$$
 a_i=\frac{F''(b_i)}{\mu(1-\mu)},\qquad
 Q(z)=\sum_i\left(\frac1{(z-b_i)^2}+\frac{a_i}{z-b_i}\right).
$$
A quadratic differential pulls back by $G^*Q=(G')^2 Q\circ G$. Its absolute mass is the integral of $|Q|$ in plane area. For $G=P^l$ with $G(b_i)=b_j$, differentiating $FG=GF$ twice gives
$$
 a_j G'(b_i)=a_i-\frac{G''(b_i)}{G'(b_i)}.
$$
Hence $a_i=1/b_i+2b_i a_{i+1}$. Differentiating the moving points gives $2b_i b_i'=b_{i+1}'-1$. Multiply the cyclic identity by $b_i'$ and sum to get $\sum a_i=\sum b_i'/b_i=\mu'/\mu=0$. Multiplying instead by $b_i$ gives $\sum b_i a_i=-p$. Thus $Q=O(z^{-3})$ at infinity.

The pushforward $P_*Q(w)$ sums inverse pullbacks. Near $b_{i+1}$ the branch through $b_i$ contributes principal coefficients $1,(a_i-1/b_i)/(2b_i)=a_{i+1}$. Its other preimage is regular. The only possible pole of $P_*Q-Q$ is at $c$, at worst simple by the explicit two-square-root formula (the critical point is off $B$). At infinity $P_*Q=O(|w|^{-5/2})$. Liouville applied after multiplication by $w-c$ yields $P_*Q=Q$.

Put $\vartheta=P_*|Q|-|Q|\ge0$, using squared absolute derivatives. Its total mass is
$$
 \Theta=2\pi\log|\mu|.
$$
Indeed remove radius-$t$ disks about $B$ in the target. The integral on the remainder is the difference of masses on its full preimage and on itself. At $b_i$ the preimage hole has radii $t/|P'(b_i)|$ up to relative $O(t)$. Integrating the pole $|z-b_i|^{-2}+O(|z-b_i|^{-1})$ gives $2\pi\log|P'(b_i)|+o(1)$. All the other holes cost $o(1)$. For this limit fix each polynomial first. Monotone convergence gives the claim. This is the special case of Jaswal Lemmas 6.1–6.2.

For a compact disk $V$ avoiding $B$ and any selected distinct inverse branches of $P^m$ on a neighborhood, let the nodes at depth $j$ be $P^{m-j}I(V)$, counting coincident branches once at each depth. The node images at one depth are identical or disjoint by local inverse uniqueness and connectedness. No node contains any pole since $P(B)=B$. Write $m_Q(W)=\int_W|Q|$. If depths $0\le j<m$ have total overlap at most $\nu$, then
$$
 \sum_I m_Q(I(V))\le m_Q(V)+\nu\Theta. \tag{1}
$$
Each parent has selected children with total mass at most its own mass plus the integral of $\vartheta$ over the parent. Sum, cancel interior nodes, and use the overlap. For a single branch, the omitted child at every step also gives
$$
 \int_V |Q-I^*Q|\le m_Q(V)-m_Q(I(V))+\nu\Theta,\qquad
 \int_V (|I^*Q|+|Q-I^*Q|-|Q|)\le\nu\Theta. \tag{2}
$$
In detail, telescope the pullbacks of $Q$ by the successive partial branches. At a step the difference is the pullback along the other square root by invariance. Its absolute integral equals that omitted child's mass. These single-branch estimates work for any compact $V$ in the branch domain avoiding poles, including annuli. All statements scale by the same positive normalization. Compare Lemma 6.3. It matters that the last depth is excluded.

**A weaker bound suffices and avoids singular integrals at infinity.** Here is the version planned for Lean. Set $m=|\mu|>1$. Integrate over any compact target away from the poles. Enlarge it to a disk centered at zero so large that its preimage is inside it, and remove small open disks of radii $t r_i$ centered on the marks. Use $r_0=1$ and $r_{i+1}=(2|b_i|+\sigma)r_i$ with $\sigma>0$ so small that $r_p<m^2$. Choose $t$ small enough that $t r_i\le\sigma$ throughout. Then $P$ sends each removed disk into the next, except at the last step where the disk of radius $t r_{p-1}/m^2$ still maps inside the first one. Hence the excess of preimage mass over target mass is bounded by the mass of a single annulus. With $a=t r_{p-1}/m^2$, the annulus has radii $a,m^2a$. Since the double coefficient is one, $|Q|\le 2/a^2$ there when $t$ is sufficiently small. This gives the upper bound $2\pi(m^4-1)$, which is $O(|\mu-1|)$ as $m\to1$.

One can work solely in the source plane. The nonnegative function
$$
 \Delta(x)=|Q(x)|+|Q(-x)|-|Q(x)+Q(-x)|
$$
has integral over the full preimage of the trimmed target equal to twice the excess by the Jacobian formula. Thus its integral on each compact set whose forward image avoids the marks is bounded by $4\pi(m^4-1)$. At each inverse step the error in the triangle inequality is exactly $\Delta$ at the new node multiplied by the squared absolute derivative of the inverse up to that node. One may therefore count depths $1$ through the last instead, including that last depth in a bounded-overlap estimate. For a second lift, at the first differing node its mass is the omitted child's mass and all later gains are bounded by the same error integral. This gives (1) for the two branches used below without a general tree construction. The extra final node costs at most one more copy of the error bound. In §7 on a fundamental region, the exact constant $2\pi$ can accordingly be replaced throughout by a fixed finite constant. Only integrability there is used.

## 2. Comparable charts and a nonzero model

Let $s_i$ be the nearest-neighbor distance in $B$, $R_i$ the supremum of radii admitting the holomorphic inverse of $F$ fixing $b_i$, and $D_i=|(P^i)'(b_{\rm start})|$ in one initial numbering. Put
$$
 r_i=D_i\min_j\frac{\min(s_j,R_j)}{D_j}.
$$
Inverses on increasing open disks agree by uniqueness, so the open disk of radius $r_i$ is allowed even at equality. At some label $r_i=s_i$ or $r_i=R_i$. Renumber to have $r_0=\min_i r_i$, leaving the assigned lengths in place. For $0\le l\le2p$, the modulus $|(P^l)'(b_i)|r_i/r_{i+l}$ is a power $0,1,2$ of $|\mu|$ counted across the original cut. Hence all these ratios approach 1 uniformly.

Write $\Psi_i(x)=b_i+r_i x$. The primary inverse of $F$ on the unit disk in each chart has slope $1/\mu$. Each shorter partial inverse is obtained by composing with a forward iterate and is injective because it has a left inverse. For lengths up to $2p$, compose twice on a smaller uniform disk by Koebe growth. The centered slopes in the corresponding charts have moduli tending uniformly to 1. Koebe growth, distortion and quarter therefore give uniform small source disks for every partial forward and inverse map, with bounded derivatives and lower bounds on their moduli on smaller disks. The coefficient identity in §1 applied to $P^i:b_0\to b_i$ gives $r_i |a_i|\le C(1+r_0|a_0|)$.

In chart 0 the marked points $E_n=\Psi_0^{-1}(B)$ are 1-separated. Divide $\Psi_0^*Q$ by $A_n=\max(1,r_0|a_0|)$. Both principal coefficients are bounded at every pole and one coefficient at zero has modulus 1. Extract a locally convergent discrete configuration $E$ by diagonal compactness on bounded disks, choosing boundary radii avoiding the limit when reading off counts. Subtract the constant and linear Taylor terms at 0 from each principal part based at a nonzero mark. For $|x|\le R$ the far remainder at $e$, $|e|>2R$, is $O_R(|e|^{-3})$. Area packing gives $O(T^2)$ points through radius $T$, so the tails from $|e|>T$ are uniformly $O_R(T^{-1})$ by geometric summation. Divide again by the maximum of 1 and the two absolute summed Taylor coefficients, then extract the coefficient limits. The result is
$$
 q_n=\Psi_0^*Q/N_n\longrightarrow q\ne0
$$
locally uniformly off $E$, with $N_n\ge1$ the product of the two normalizations. Indeed if the second divisor diverges one normalized affine coefficient survives and the remainders vanish. Otherwise the pole at zero survives. The limiting function is the sum of these regularized principal parts and an affine polynomial. In particular, if $r_0|a_0|$ stays bounded and $N_n\to\infty$, the limit is affine. This proves the compactness statement needed from Lemma 6.4.

Extract a limit $I$ of the primary inverse at 0 on a small disk. It fixes 0 and $|I'(0)|=1$. Choose a much smaller punctured disk. For each compact subdisk there, all nodes through one lap at distinct labels are in disjoint disks $D(b_i,r_i/3)$. By (2), after normalization and passage to the limit, the triangle defect of $I^*q$ and $q-I^*q$ vanishes. Thus $I^*q/q$ is meromorphic with values in $[0,1]$ wherever defined, and is a constant by the open mapping theorem. Comparing leading terms at 0 gives modulus $|I'(0)|^{\operatorname{ord}_0 q+2}=1$. Therefore $I^*q=q$, also $(I^2)^*q=q$ locally. No nonzero pole at 0 is required in this argument.

## 3. One accessible circle

Fix any large $R\ge2$ and a much smaller absolute $\eta>0$ in the common initial disk from §2. Choose $\eta$ small enough that for $|x|\le 4\eta$ all the principal maps below and their relevant inverses take values in the small charts of §2. Take $T=\{P^j(0):1\le j\le2p\}$, so $\#T\le2p$. The following finite variant of CenterGapPacking is needed. For fixed $L=2R+1$, let $\delta=\eta/(10M)$. For some $M=M(R,\eta)$ and some $k$, the marks of $T$ within $Lr_k$ of $b_k$ have no $M$-tuple separated by $\delta r_k$.

Here is its proof. Greedily process all pairs $(i,t)$ in order of decreasing $r_i$, keeping one unless an earlier survivor is within strict distance $a r_i$ of its mark, $a=\delta/2$. The survivors are separated by $a$ times the smaller scale. No mark occurs twice. If every label has the forbidden tuple, each tuple maps injectively to $M$ survivors of scale at least $r_i$ lying within $K r_i$ of $b_i$, $K=L+1$. Pick an integer $n$ with $a2^n\ge2K$. At most one such survivor has scale $\ge2^n r_i$. Conversely a survivor of scale $s$ can be counted by only $C_K n$ labels with $s/2^n<r_i\le s$, splitting successively at $s/2,s/4,\ldots$. In each band $(d,2d]$ the centers lie within $2Kd$ of the mark and are $d$-separated. Thus $p(M-1)\le2p C_K n$. Choosing $M=2^j$, $n=j+n_0(K,\eta)$ and $j$ large contradicts this inequality. The [generalized finite packing estimate](MandelbrotArea/CenterGapPacking.lean) allows twice as many marks and an arbitrary fixed outer radius.

In chart $k$, choose $u$ from $M$ evenly spaced heights in $[\eta,2\eta)$, and $v$ from $M$ evenly spaced radii in $[R,2R)$. At least one height and one radius each stay more than $3\delta$ from all relevant imaginary parts and moduli, respectively. Otherwise a mark at each excluded value gives an $M$-tuple by the 1-Lipschitz bound and spacing at least $10\delta$. All external marks are at least 1 from the closed disk of radius $2R$. Start at $y=iu$, follow the horizontal segment to its right intersection with the circle of radius $v$, traverse that circle once and return along the access segment. The segment except its endpoint is strictly inside the disk. This loop has fixed positive clearance from the first $2p$ critical values. The grid is finite, so one loop suffices after passage to a subsequence.

## 4. Monodromy and filling the disk

Take the principal $L=P^{-(p+k)}$ from chart $k$ to chart 0, and $\phi=P^{-(p-k)}$ from chart 0 to chart $k$, following the cycle. Locally $L\phi=I_n^2$ with $I_n$ the inverse in chart 0. Denote the normalized mass in chart $i$ by $m_i$, using $N_n$ throughout. Continue $L$ and each partial branch along the loop. Disks avoiding the critical values lift because the map is a polynomial. On a fixed finite chain with overlaps chosen well inside the disks, Koebe distortion and growth propagate bounded values and upper and positive lower derivative bounds for every partial branch in its own input and output coordinates. Constants may depend on the loop but are independent of length through $2p$ and of the sequence index. The initial bounds come from §2. In particular the continued endpoint germ has a nonconstant subsequential limit near $y$.

Choose a small closed disk $V$ at $y$, with a concentric enlargement in the last disk and disjoint from $\Psi_k^{-1}(B)$. This is possible since only 0 is marked in the unit disk. Each partial endpoint image in the original plane is within $C r_i$ of its assigned $b_i$ and stays at least $c_1 r_i$ away from $B$. For the latter, the enlarged image omits $B$ by forward invariance. Koebe quarter centered at every point of $V$ with the derivative lower bound supplies the distance. At a common image point of distance $d$ from $B$, all corresponding $d/C\le r_i\le d/c_1$. The distinct $b_i$ are $d/C$-separated within $Cd/c_1$ of the point. Flat packing bounds their number. Each label appears at most twice among depths $0\le j<m\le2p$ per branch, hence at most four times across the two branches. This gives uniform overlap for (1).

Shrink $V$ so the principal preimage $W=\phi^{-1}(V)$ lies in the tiny punctured chart at 0. All three sets $W,I_n(W),I_n^2(W)$ are uniformly away from 0 and in a disk with no other limiting marks, by local bounds and the fixed choice $u\ge\eta$. The nodes for $\phi$ on $W$ lie in disjoint small disks by §2. Therefore
$$
 m_k(V)\le m_0(W)+o(1)=m_0(I_n^2(W))+o(1)=m_0(L(V))+o(1).
$$
The middle equality follows by integrating the locally uniform convergence of the normalized pullbacks, using $(I^2)^*q=q$. This works for the moving $W$ since they lie in a fixed compact subset and have bounded area. If the continued branch differs infinitely often, (1) applied to the two branches on $V$ forces its normalized image mass to vanish. But a nonconstant univalent limit contains a fixed small disk away from the discrete $E$ with positive $|q|$-mass. A smaller disk is contained in the images eventually by local inversion, a contradiction. This uses no compactness of $Q$ in chart $k$.

Consequently the lift closes for large indices. Reverse continuation on the access path is injective on germs, so the circle alone closes at its starting germ. By local inverse uniqueness and a finite cover, there is a single inverse $G$ on a thin annulus about that circle for the normalized entire forward polynomial $J=\Psi_k^{-1}P^{p+k}\Psi_0$.

Here the proof uses the polynomial hypothesis directly. For every integer $m\ge0$, on any concentric circle in the collar,
$$
 \oint G(w)w^m\,dw=\oint zJ(z)^m J'(z)\,dz=0.
$$
The right integral follows the closed lifted curve and the integrand has an entire primitive. Thus all negative Laurent coefficients vanish and $G$ extends to the disk. Alternatively, for inner radius $a<|w|$ in the collar put $M_j=\oint_{|z|=a} z^j G(z)/(z-w)\,dz$. Then $M_{j+1}=wM_j$ and $|M_j|\le C a^j$, so $M_0=0$. Apply the annular integral identity to the removable slope $(G(z)-G(w))/(z-w)$. The outer Cauchy integral equals $2\pi i G(w)$, giving the extension without Laurent series.

The identity $JG=\mathrm{id}$ extends as well. The inverse inside the circle agrees with the principal germ by following the access path backwards inside the disk, then continuing in the small initial chart to 0. In particular $G(0)=0$ and $|G'(0)|\to1$. Koebe quarter gives univalence of $J$ on $D(0,R/8)$ in chart 0. All $P^i$, $i\le p$, are univalent there by factorization. For each prescribed disk this holds eventually along the original extracted sequence. Failure would give a subsequence on which to repeat the argument with $R$ eight times larger than the prescribed radius, plus a margin.

## 5. Affine transport, limits of marks, overlap

The normalized $P^i$ in their output charts are uniformly linear on every fixed disk up to $o(1)$, by Koebe distortion for normalized univalent functions on growing disks. Their slopes have moduli tending uniformly to 1. Their images contain every prescribed disk eventually. By $FP^i=P^iF$, the return in every chart is uniformly $\mu z+o(1)$ on fixed compact disks. Every inverse radius $R_i/r_i\to\infty$ uniformly, using derivative convergence on slightly larger disks and image inclusion. Thus some $s_i=r_i$. This nearest neighbor is fixed by the return and has normalized modulus 1, forcing $\mu\to1$. Carrying it forward to every other label by a partial iterate yields $s_i/r_i\to1$ uniformly. For this transport starting at any label, conjugate by $P^i$ from chart 0. The resulting forward iterate is $P^h$ or $P^hF$ with $0\le h<p$, both controlled on fixed disks.

Use a nearest neighbor $b_j$ of $b_0$, put $\ell=b_j-b_0$, $\ell_k=\ell(P^k)'(b_0)$, and change charts to $\Psi_k(x)=b_k+\ell_k x$. Then $|\ell_k|/r_k\to1$ uniformly. After extracting the phase of $\ell$, the previous compactness result remains true in the new chart 0, with the corresponding transformed $q,E$. The limiting configuration contains 0 and 1, with mutual distances at least 1. Write $\Psi=\Psi_0$, $\tilde F=\Psi^{-1}F\Psi$, $T_k=\Psi_k^{-1}P^k\Psi$. Uniformly in $k\le p$,
$$
 T_k\longrightarrow\mathrm{id},\qquad \tilde F\longrightarrow\mathrm{id}
$$
on fixed disks, with derivatives and local inverses there.

**A necessary detail about marks.** On fixed bounded sets the marked configuration in chart $k$ is exactly the transport of that in chart 0, with a small buffer in the source. Indeed a bounded target mark has a bounded preimage $z$ under $T_k$. Then $\tilde F(z)$ belongs to the source marked set by applying $P^{p-k}$ to the target mark. This marked point is fixed by $\tilde F$, so injectivity on a larger disk containing both $z,\tilde F(z)$ implies $z=\tilde F(z)$. In particular $z$ itself is marked. Consequently all bounded configurations in chart $k$ have local spacing at least $1-o(1)$. Forward invariance alone would not justify the inverse assertion.

Let $G_h=\Psi^{-1}P^h\Psi=A_h+d_h T_h$, with $A_h=\Psi^{-1}(b_h)$, $d_h=\ell_h/\ell$. If it maps some bounded point to another bounded point, then $|d_h|\ge1-o(1)$ and $A_h/d_h$ is bounded. Hence $b_0,b_j$ both lie in a bounded disk in chart $h$, giving $1/|d_h|\ge1-o(1)$ by the preceding spacing. Thus $|d_h|\to1$ and $A_h$ is bounded. This applies also if $A_h$ itself is bounded.

For each $a\in E$, the label $h_n(a)$ with $A_h\to a$ is eventually unique locally by spacing. Extract phases diagonally. The $G_h$ along these labels converge on compact sets to isometries $g_a(z)=a+\chi_a z$. They form an abelian group acting transitively on $E$. For compositions add labels modulo $p$, with the possible extra factor $\tilde F$ tending to the identity. The composed value at 0 identifies the limiting label uniquely. Inverses are obtained from $p-h$ since $G_{p-h}G_h=\tilde F$ and the images of bounded disks under $G_h$ exhaust compacta as source radii increase. The label of 0 is the identity. Any element fixing an orbit point fixes 0 by commutation and transitivity. Thus nonidentity elements fix no orbit point.

For compact $V$, the images $P^k\Psi(V)$, $0\le k<p$, have bounded overlap depending only on the compact. Indeed an equality of images for $k>j$ implies
$$
 G_{k-j}(\tilde F(x))=\tilde F(y),\qquad x,y\in V
$$
by applying $P^{p-j}$. The previous bounded-return observation bounds $A_{k-j}$, and distinct differences from the smallest label give distinct separated marks. If $V$ is disjoint from all its nonidentity translates the overlap is eventually one, by subsequence compactness and the limiting group description. This also applies to the nodes of the inverse $I_n=\tilde F^{-1}$ on $V$. They lie in the images with labels $1,\ldots,p-1$ of $I_n(V)$ and the depth-zero set $V$ itself. The source sets all approach $V$.

## 6. Transport, first-order displacement and normalization

The convergence
$$
 \Psi_k^*Q/N_n\longrightarrow q
 \quad\text{locally off }E
 \tag{3}
$$
is uniform in $k$. Indeed, take a fixed closed disk $V$ off $E$ in chart 0 and the full inverse $I_n$ near the identity. Write $U_k=P^k\Psi(I_n(V))$, $U_p=\Psi(V)$, and let $M_k$ be its normalized mass. The omitted-child argument gives
$$
 M_0\le M_k+o(1),\qquad
 \int_V |q_n-(T_k I_n)^*(\Psi_k^*Q/N_n)|\le M_p-M_k+o(1).
$$
Use the uniform overlap above and $\Theta\to0$. Since $M_p-M_0\to0$, the integral tends to zero uniformly. The holomorphic mean bound on smaller disks and $T_k I_n\to\mathrm{id}$ with local inverses prove (3). For labels tending to a bounded mark, transforming back to chart 0 now proves $g_a^*q=q$. In particular the limiting differential is periodic when these maps are translations.

Put $\tau=\mu-1$. We show that $(\tilde F-\mathrm{id})/\tau$ has a subsequential entire limit $v$. Take any annulus $A$ avoiding the discrete poles, marks and zeros of $q$. Its center is 0 and its radii can be taken arbitrarily large. Define
$$
 u=I_n-\mathrm{id},\qquad \zeta=I_n^*q_n/q_n-1.
$$
Since $|1+\zeta|\ge1+\Re\zeta$, (2), the uniform overlap and uniform lower bound on $|q_n|$ imply
$$
 \int_A(|\zeta|+\Re\zeta)\le C_A\log|\mu|/N_n\le C_A|\tau|.
$$
Fix a circle of interior radius $\rho$ in the annulus and let $\epsilon=\max_{|z|\le\rho}|u|$. If $\epsilon/|\tau|\to\infty$, Cauchy estimates on a smaller circle still in $A$ give $\zeta=O(\epsilon)$ there. The circular mean is independent of radius, as follows by integrating $\zeta(z)/z$. Thus the area mean of $\Re\zeta$ is $O(\epsilon)$ and $\int_A|\zeta|=O(\epsilon)$. Holomorphic mean bounds imply $\zeta/\epsilon$ has locally convergent subsequences with real nonpositive constant limit $\gamma$. The exact identity
$$
 (1+u')^2=(1+\zeta)\,q_n(z)/q_n(z+u)
$$
gives $u'=O(\epsilon)$ on the chosen circle, since $u'\to0$ and $q_n$ and their derivatives are uniformly controlled there. By maximum modulus and equicontinuity, $u/\epsilon$ converges along a subsequence uniformly on the closed disk to a nonzero $w$, with $w(0)=w'(0)=0$. Expanding to first order on the inner portion of $A$ now gives
$2w'q+wq'=\gamma q$, extending meromorphically to the disk. Order at 0 forces $\gamma=0$, then $w^2q$ is constant and zero at 0, impossible. This proves $\epsilon=O(|\tau|)$. Exhaust the plane and invert near the identity to get the claimed $v$, with $u/\tau\to-v$.

At every $a\in E$ the moving fixed points and their derivatives give $v(a)=0,\ v'(a)=1$. The simple coefficient at the corresponding point in the unnormalized chart is $\tilde F''/(\mu(1-\mu))\to-v''(a)$. In particular $r_0|a_0|$ is bounded. Put $S=2v'q+vq'$ and extract $\tau/|\tau|\to\theta$. On fixed compacts away from $E$ and the zeros of $q$, the integrand of (2) divided by $|\tau|N_n$ in the original coordinates has, in the normalized coordinates, limit
$$
 D=|S|-\Re(\theta S\overline q/|q|)\ge0.
$$
If $N_n\to\infty$, the bound tends to zero, so $S/q$ is constant. Here $q$ is a nonzero affine polynomial by §2. A constant $q$ makes $v'$ constant. With $q$ proportional to $z-z_0$, the Taylor coefficients $v_j$ about $z_0$ satisfy $(2j+1)v_j=0$ for $j\ne1$. Again $v$ is affine, contradicting its zeros at 0 and 1 and $v'(0)=1$.

Hence we can extract bounded $N_n$ tending to a finite value, then remove the normalization altogether. Use $q,S,D$ for the resulting limits. The principal parts of $q$ at $a\in E$ are $(z-a)^{-2}-v''(a)(z-a)^{-1}$. Direct expansion cancels both poles in $S$, so $S$ is entire. The commutation of $G_h$ with $\tilde F$ divided by $\tau$ yields $v(g_a z)=\chi_a v(z)$.

### A shorter displacement argument from one regular point

This is a proposed replacement for the annulus step of §6. We use the forward return $F_n$ in the normalized chart, $u_n=F_n-\mathrm{id}$, $\tau_n=\mu_n-1$, and write $q_n$ for the differential divided by $M_n\ge1$. By §5 and the transport step, $F_n\to\mathrm{id}$ including derivatives, while $q_n\to q$ locally uniformly with derivatives away from $E$, and $q$ is nonzero. All limits may be taken along one ultrafilter. Let $\Omega=\mathbb C\setminus(E\cup q^{-1}(0))$, taking zeros only off $E$. The complement is countable by separation of $E$ and analytic uniqueness on its connected complement. Thus $\Omega$ is open and connected.

On every compact subset of $\Omega$ the function
$$
 \phi_n=F_n^*q_n/q_n-1
$$
is eventually analytic and tends uniformly to zero. With $\Delta_n=|q_n|+|F_n^*q_n-q_n|-|F_n^*q_n|$ we have $\int_K\Delta_n\le C_K|\tau_n|$ from the forward comparison and the bounded multiplicity. In a fixed closed regular disk $D$, use $|q_n|\ge c>0$ and
$$
 \Delta_n=|q_n|\frac{2(|\phi_n|-\Re\phi_n)}{1+|\phi_n|+|1+\phi_n|}.
$$
Consequently $\int_D(|\phi_n|-\Re\phi_n)\le C_D|\tau_n|$. If a disk of radius $2r$ around $y$ lies in $D$, the area mean of the real part there is its central value. A submean bound on the inner disk gives
$$
 \sup_{\overline B(y,r)}|\phi_n|\ \le\ C_{D,r}(|\tau_n|+|\phi_n(y)|).
$$
Only the larger disk must be regular. All constants work simultaneously over these centers.

On $D$ one also has $|u_n'|\le C_D(|u_n|+|\phi_n|)$. Indeed $(F_n'^2-1)q_n(F_n)=\phi_n q_n+q_n-q_n(F_n)$, the derivative of $q_n$ is bounded on a slightly enlarged regular disk, $q_n(F_n)$ stays away from zero, and $|F_n'+1|\ge1$. Taking $r C_D<1/2$, the segment estimate from $y$ absorbs the supremum of $|u_n|$ on the right. Thus
$$
 \sup_{\overline B(y,r)}(|u_n|+|\phi_n|)
 \le C'_{D,r}(|\tau_n|+|u_n(y)|+|\phi_n(y)|).
$$

Fix a single $x_*\in\Omega$ and let $d_n=|\tau_n|+|u_n(x_*)|+|\phi_n(x_*)|$. The points with a neighborhood where $|u_n|+|\phi_n|=O(d_n)$ form an open and relatively closed subset of $\Omega$ containing $x_*$. For closedness take $D$ around the point in question and a good center $y$ within $r/2$ of it. Hence every compact subset has this bound, by a finite subcover. Around any fixed disk choose a larger circle inside $\Omega$, possible because the excluded radii are countable. Apply maximum modulus to $u_n/d_n$ on that circle. Thus these entire functions are locally bounded throughout the plane.

If $|\tau_n|/d_n\to0$, take the entire limit $w$ of $u_n/d_n$. It satisfies $w(0)=w'(0)=0$. Dividing the pullback difference by $d_n$ gives $\phi_n/d_n\to g=2w'+wq'/q$ locally on $\Omega$. The integral estimate implies $|g|-\Re g=0$ throughout $\Omega$, so $g$ is constant. At zero, $z^2q$ extends holomorphically by the maximum principle and local convergence on a small circle, since $z^2q_n$ has a removable singularity there and no other nearby pole. The extension is nonzero as a germ. Factoring the finite order at zero shows that $zq'/q$ remains bounded. Since $w(z)/z\to0$, the constant $g$ is zero. Now $(w^2q)'=0$ on $\Omega$ and $w^2q\to0$ at zero, forcing $w=0$. This contradicts the normalization
$$
 |\tau_n|/d_n+|u_n(x_*)|/d_n+|\phi_n(x_*)|/d_n=1.
$$
The ratio lies in the compact unit interval, so its ultralimit must instead be positive. It follows that $u_n/\tau_n$ is locally bounded on all of $\mathbb C$ and converges along the same ultrafilter to the required entire $v$.

The new proof depends on the mean identity on disks, propagation on the connected regular set and first variation. In particular it uses no first-order control of $F_n$ before the bound on $d_n$ has been proved. The sign in the defect formula is for the forward return.

## 7. The product is constant

If some $g_a$ has a nontrivial rotation, all elements fix its center by commutation. The orbit is discrete and bounded, hence a finite regular polygon. Otherwise the maps are translations by a discrete subgroup. Two independent periods would make $v$ bounded and constant. Since the subgroup contains 1 and has minimum spacing 1, the remaining case is $E=\mathbb Z$.

In the finite case take an open angular sector fundamental for the rotations. In the translation case take $0<\Re z<1$. Any compact contained in this region and away from poles and zeros has overlap one in §5, so (2) gives $\int D\le2\pi$ there after division by $|\tau|$ and passage to the limit. Exhaust the region. Discarded discrete sets and boundary rays or lines have zero area. In the finite case the same argument on all sectors implies integrability over the plane. This removes the need for a period-dependent multiplicity estimate on large disks. If $\log|\mu|=o(|\tau|)$, already $D=0$, so $S/q$ is constant and the poles of $q$ give $S=0$.

For the general finite case, $q$ is rational by the expansion of §2, with $q(z)\sim c z^m$ at infinity for $c\ne0$, $m\le1$. Let $H(t),D(t)$ denote circular means of $|S|,D$ respectively at radius $t$. The phase of $\overline q$ differs by $O(1/t)$ from a constant times $e^{-im\arg z}$. Hence
$$
 (1-O(1/t))H(t)\le D(t)+|\gamma_m|t^m,
$$
where $\gamma_m$ is the Taylor coefficient of $S$, zero if $m<0$. Integrability gives arbitrarily large $t$ with $D(t)\le1/t$. If $m<0$, all Taylor coefficients vanish by the circle bounds. Otherwise $S$ is a polynomial of degree at most $m$. Along each ray at large radii integrate $(v\sqrt q)'=S/(2\sqrt q)$. Uniform bounds on a fixed starting circle and $|q|\asymp |z|^m$ imply $v=O(|z|)$, impossible.

In the translation case $v,q,S$ are 1-periodic. The expansion in §2 gives
$$
 |q''(x+iy)|\le C\sum_{j\in\mathbb Z}|x+iy-j|^{-3}=O(|y|^{-2})\qquad(|y|\ge1).
$$
The bound uses bounded simple coefficients from periodicity. Integrating twice gives $q=O(1+|y|)$ uniformly over one period. Thus in $w=e^{2\pi iz}$ it has removable singularities at both ends, since logarithmic growth excludes every negative Laurent coefficient. Near the upper end $q=c w^h(1+O(w))$, $h\ge0,\ c\ne0$. Now take horizontal means over one period, corresponding to circles $|w|=t$. With $\gamma_h$ the Laurent coefficient of $S$, the same phase estimate gives
$$
 (1-O(t))H(t)\le D(t)+|\gamma_h|t^h.
$$
Strip integrability gives a sequence $t\to0$ with $D(t)\to0$. All negative coefficients of $S$ vanish and the constant coefficient vanishes if $h>0$. Apply the same argument at the lower end in $1/w$. Consequently $S$ is constant and is zero if $q$ tends to zero at either end. If $q$ has a nonzero limit at the upper end, choose a periodic square root there. Integrating $(v\sqrt q)'=S/(2\sqrt q)$ over one period and taking the upper limit gives $S=0$ as well.

In all remaining cases $S=0$. Thus $(v^2q)'=vS=0$ and the value at 0 yields $v^2q=1$. All zeros of $v$ are exactly $E$. The finite case is impossible since the rotation fixes its center, where equivariance forces a zero of $v$, whereas a nonidentity group element cannot fix any orbit point.

## 8. A primitive on the whole plane

The last remaining case has $E=\mathbb Z$, $v$ entire and periodic with period 1, $v'(m)=1$ at every integer and $v^2q=1$. Write $\lambda=2\pi i$, $w=e^{\lambda x}$. The difference
$$
 \frac1{v(x)}-\frac{\lambda}{w-1}
$$
has removable singularities at the integers because both residues are 1. It is periodic and bounded on the middle strip by compactness of one period cell. At both ends it is $O(\sqrt{1+|x|})$ by $|1/v|^2=|q|$ and §7. Cauchy's derivative estimate makes the difference a constant $B$. If $B\notin\{0,\lambda\}$, take $w=1-\lambda/B$, a nonzero value different from 1. Then $1/v=0$ at a noninteger, impossible. Thus $v=(w-1)/\lambda$ or $v=(1-w^{-1})/\lambda$. In either case
$$
 qv(v'-1)=(v'-1)/v=A,\qquad A\in\{\lambda,-\lambda\}.
$$
The same nonzero constant works for the whole limiting configuration. The growth estimate for $q$ is essential here.

Return to the finite cycle and set $V=(F-\mathrm{id})/\tau$. At every mark $b$ one has $V(b)=0$ and $V'(b)=1$. Thus
$$
 J=Q V (V'-1)
$$
extends to an entire polynomial. Explicitly one may sum
$$
 (1+a_b(z-b))\frac{V(z)-V(b)}{z-b}\frac{V'(z)-V'(b)}{z-b}
$$
over the marks, using the analytic values of the divided differences at $z=b$. This avoids any convention for the value of $Q$ at its poles. Take a primitive $L$ of $J$ on the plane.

Use the maps $Y_k=P^k\Psi=b_k+\ell_k T_k$, so $Y_k(0)=b_k$ and $Y_k(1)=P^k(b_j)$ is another mark. Write $v_n=(\tilde F-\mathrm{id})/\tau$ and $U_k=V(Y_k)/\ell_k$. Commutation gives
$$
 U_k(x)=\frac{T_k(x+\tau v_n(x))-T_k(x)}{\tau}.
$$
Because $v_n\to v$ and $T_k'\to1$ locally uniformly, integration on the short segment gives $U_k\to v$ locally uniformly, uniformly in $k$. The derivatives converge as well. Use (3) after removing the normalization. On the circle $|x|=3/2$, which stays away from the integer poles, the identity
$$
 Y_k' J(Y_k)=(\Psi_k^*Q)(T_k)\,U_k\,(U_k'-T_k')
$$
gives uniform convergence to $A$. The left side is entire, so the bound $|Y_k'J(Y_k)/A-1|\le1/2$ holds throughout the closed disk for every $k$ once the sequence index is large. Integrating along $[0,1]$ yields
$$
 \Re(L(Y_k(1))/A)\ \ge\ \Re(L(b_k)/A)+1/2 .
$$
Choose a mark maximizing $\Re(L(b_k)/A)$. The other endpoint is also a mark, a contradiction. There is no topological assumption on the curves $Y_k([0,1])$.

## Scope and checks still needed

The proposed contradiction yields a common $R>1$ in [the marked regularity statement](MandelbrotArea/SheetBasis.lean). The proofs of [extension and its converse](MandelbrotArea/SheetExtension.lean), [shape control](MandelbrotArea/SheetShape.lean) and [coverage](MandelbrotArea/SheetCoverage.lean) then apply. The covered parameters include all those admitting arbitrarily weak repelling returns, and those with infinite returns admitting arbitrarily small relative attracting disks. No assertion that these two cases exhaust infinite returns is used here.

The two remaining tasks for this route are the displacement bound and the product identity as specified at the beginning. For the first, the one-point argument in §6 is the current plan. For the second, one needs to take the scaled first variation through the mass inequality, identify the singular coefficients and prove the consequences of the integral bound in §7. Establishing the closed-lift estimate, the compactness of the normalized differential, the transport identity, the isometry structure and the last contradiction no longer requires any new formal assumption beyond the two stated ones.
