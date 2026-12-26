# Local straightening and inverse images of null sets

The [fixed-target theorem](#the-fixed-target-theorem) is proved in Lean. The [joint replay](swarm/straightening/README.md) checks the full argument with the pinned MRMT sources. It yields the original parameter radius. The earlier sections record the proof plan, its changes, and the hypotheses in force at each stage. The proof does not provide estimates uniform over infinitely many returns or an evaluation of the area.

## The exact statement and the mismatch

The relevant [fixed-target goal](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work) feeds [local straightening](https://sciencejournal.ai/swarm/goal/goal:a51c28236c2fe0d9d3ef550e53302bc3f75b88fe5b373a00f67bafa75538e8b4/work), which feeds the finite-renormalization part of the exceptional-set argument. Fix $q=n+1$ with $n>0$, $f_c(z)=z^2+c$, $F_c=f_c^q$. On a parameter ball $D$, let $U_c=W\cap F_c^{-1}(V)$, with $W$ open, $\overline W$ compact inside $V$, $\overline{U_c}\subset W$ and $F_c:U_c\to V$ quadratic-like throughout. Let $A$ be the set of $c\in D$ with $0\in K_c=\{z:F_c^j(z)\in U_c\ \forall j\ge0\}$. It contains the given base point.

We need a smaller ball, a function $\chi$ on the plane, a straightening on the **specified domains** at each member of $A$ in that ball, and
$$
 |A\cap D'\cap\chi^{-1}(S)|=0\qquad\text{for every planar null set }S.
$$
Only this restricted inverse-null property is requested. A single quasiconformal extension across the whole ball is unnecessary. The stated hypotheses give neither a full unfolded family nor an assumed transverse intersection with each hybrid class. One cannot apply Lyubich's Theorem 4.26 directly. Also, the predicate in the goal requires conformality on the interior of the filled set. That is weaker than vanishing Beltrami coefficient almost everywhere on the filled set. We **choose** genuine Douady–Hubbard hybrid straightenings throughout, and invoke uniqueness only for that stronger choice.

## End-to-end argument

1. **Identify and normalize the germs.** The two disk coordinates in the Lean definition identify the restriction with $z\mapsto z^2$ up to separate biholomorphic source and target coordinates. In particular the sole critical point is 0, it is simple, and the leading coefficient $a(c)=F_c''(0)/2$ is nonzero. The disk target is bounded since it is $F_c(U_c)\subset F_c(\overline W)$, a subset of a compact set. Consequently $0\in K_c$ gives connected filled set by the polynomial-like connectedness criterion. Use [Douady and Hubbard, Theorem 1](https://www.numdam.org/articles/10.24033/asens.1491/) to set $\chi(c)$ to the unique monic centered quadratic parameter in the hybrid class, and assign 0 elsewhere. The usual plane surgery provides a plane homeomorphism. Conjugacy sends the marked critical point to 0, identifies filled sets, and its zero dilatation on their interiors gives the required holomorphy. No dependence on the parameter of this chosen conjugating homeomorphism is needed.

   Near any $c_*\in A$, use $a(c)F_c(z/a(c))$ to normalize the quadratic coefficient. Work in a common Banach space of holomorphic maps on a slightly shrunken neighborhood of the normalized filled set as in [Lyubich, §§3 and 5.3](https://arxiv.org/pdf/math/9903201#page=45). This is a holomorphic curve of germs since the polynomial coefficients depend holomorphically on $c$. To justify the common neighborhood, if $c_j\to c_*$ and $x_j\in K_{c_j}$ converge to $x$, then every $F_{c_*}^i(x)$ lies in $\overline W\subset V$. Hence each belongs to $F_{c_*}^{-1}(V)$. To see it lies in $W$, a boundary point of $W$ in that open inverse image would be in $\overline{U_{c_*}}\subset W$, a contradiction. Thus $x\in K_{c_*}$, which proves upper semicontinuity by compactness. A disk around $K_{c_*}$ compactly inside $U_{c_*}$ persists for nearby parameters by compactness and continuity. In this sentence disk means a topological disk, obtainable by pulling a disk in the target back by the degree two coordinates.

2. **No open piece of this parameter curve lies in a single connected hybrid class.** A useful precise input is that for fixed $q$ and $w$, there are at most countably many $c$ admitting a connected period-$q$ renormalization with genuine hybrid straightening $w$. For simple renormalizations use the finite list of period-$q$ copies and the injectivity of straightening on each, omitting the root of a satellite copy when necessary [Lyubich, §§5.1–5.2, equation (5.2)](https://arxiv.org/pdf/math/9903201#page=44). For crossed renormalizations use [Riedl and Schleicher, §§2.4, 3.3–3.4 and Theorem 8](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1042-2.pdf). In the immediate case their straightening is a homeomorphism onto a limb, and the construction exhausts the possibilities. The general case reduces by a simple tuning of period dividing $q$ to the immediate case. Restricting a genuine hybrid conjugacy to the smaller renormalization and composing preserves zero dilatation on that smaller filled set. Use [McMullen, Theorem 7.1 and Corollary 7.7](https://people.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=103) for uniqueness at fixed period and nesting at dividing periods. The definition in §2.4 requires precisely a connected quadratic-like restriction of the iterate. There is **no** disjointness condition in the Lean target. Even the weaker conclusion that a fiber contains no open disk suffices here.

3. **Replace any blanket transversality assumption by isolated exceptions.** Use the hybrid foliation and its local extension in [Lyubich, Theorems 4.11, 4.13, 4.18 and 4.19](https://arxiv.org/pdf/math/9903201#page=38). Write nearby plaques as disjoint graphs $y=h_u(x)$ over a common Banach ball with scalar coordinate $y$, and the parameter curve as $(x(t),y(t))$, where $t=c-c_*$. Label the central plaque by 0. For the central plaque $b(t)=y(t)-h_0(x(t))$ is analytic and has a zero of finite order $m$ at 0 by step 2. Every point on that plaque represents a connected quadratic-like germ of the same hybrid class, so local containment is indeed excluded.

   Here is a direct tangency check. For every other plaque let $d_u(t)=h_u(x(t))-h_0(x(t))$. On a fixed disk $|t|<r$ these are zero-free holomorphic functions bounded strictly by one common $B>0$. On $|t|<r/2$ the half-plane Schwarz lemma for a logarithm of $B/d_u$ gives
   $$
   |d'_u(t)/d_u(t)|\le (4/r)\log(B/|d_u(t)|).
   $$
   At an intersection $b(t)=d_u(t)$ the right side is $O(1+\log(1/|t|))$, uniformly in the plaque. But $b(t)=t^m v(t)$, $v(0)\ne0$, so $|b'(t)/b(t)|\ge m/(2|t|)$ for small nonzero $t$. Thus $b'(t)\ne d'_u(t)$. There are no other local zeros of $b$ itself. Every sufficiently close intersection except possibly the base point is transverse. This also handles a vanishing derivative of the original parameter curve at the base point.

4. **Pull back the null set.** At each transverse point the analytic parameter is a local coordinate on the curve. [Lyubich, Corollary 4.20](https://arxiv.org/pdf/math/9903201#page=39) gives local quasiconformal straightening by holonomy to the quadratic family. Its inverse has Lusin's $N$ property and therefore sends any null set to a null set. Shrink the original ball as in step 3 and cover its punctured connectedness locus by countably many such charts using second countability. The omitted base point is null. This proves the exact restricted inverse-null quantifier, including arbitrary nonmeasurable subsets of null sets. The existing conditional swarm reduction then transfers nullity to the finitely renormalizable exceptional locus.

## What remains to be proved in Lean

* Reuse the swarm's polynomial-like surgery for existence. For uniqueness and composition, retain the zero-dilatation-on-the-filled-set conclusion of the surgery construction. The weak output predicate by itself does not supply it.
* Prove the no-open-fiber lemma. The cited classification supplies a literature route, with substantial combinatorics and topology to formalize. Look for an analytic proof of the weaker lemma before importing all of that theory.
* Supply the local holomorphic plaque construction and quasiconformal holonomy. The literature goes through Banach slices, hybrid deformations and the holomorphic motion lemma. A lighter substitute would construct only the plaques over the parameter disk with a single scalar transverse coordinate. The already shared motion and Beltrami theory do not by themselves construct these plaques.
* Once there are plaques, the scalar estimate above, the countable subcover and inverse-null argument are small. They cannot take the place of either of the two substantial missing inputs.

**Scope.** This argument treats a single fixed period at a time. Its constants may degenerate arbitrarily with the period. It supplies neither pointwise center coverage for infinite renormalization nor a finite expression for the total radial sum.

## A finite-dimensional alternative to the Banach foliation

This alternative uses the classical finite-dimensional family theorems in [Douady and Hubbard, II §6–7, IV §1–3 and IV §5](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=27). It is intended to replace the entire foliation step. The no-open-fiber input in step 2 is still needed. The argument is proposed for review.

Here are the family results used, with their roles made explicit.

* For a local analytic family of quadratic-like restrictions, a continuous choice of tubing gives a continuous extension of straightening. The inverse image of $M$ consists exactly of the parameters with connected filled set. On this locus the straightening is independent of the tubing.
* For each fixed $w\in M$, the fiber is a complex analytic subset of the parameter domain (II, Proposition 13, Corollary 2). Only the existence of local holomorphic equations is used.
* On a one-dimensional connected parameter domain with nonconstant straightening, each preimage of $w\in M$ is isolated with positive local topological degree for the continuous extension (IV, Theorem 4). All but a discrete set of connected parameters have degree one (Proposition 17 and its corollary).

Fix a regular point $c_*\in A$ of degree one, and $w_*=\chi(c_*)$. Take a genuine plane hybrid conjugacy $h$ from $F_{c_*}$ near its filled set to $Q(z)=z^2+w_*$. Normalize $h_s$ to integrate $s\mu_h$ with $h_0=\mathrm{id}$, $h_1=h$, and $h_s(0)=0$. For instance use a fixed second marking and multiply the normalized solution by a nonvanishing exponential interpolation to recover $h$ at 1. This is holomorphic in $s$ on a disk of radius greater than one. The pulled-back coefficient is invariant near the filled set by the conjugacy, and scaling it preserves invariance. Hence
$$
 H_s=h_s\circ F_{c_*}\circ h_s^{-1}
$$
is holomorphic in the dynamical coordinate on a moving neighborhood of the filled set, and hybrid equivalent to $Q$ there. It is jointly holomorphic. Indeed $H_s(h_s(x))=h_s(F_{c_*}(x))$ is analytic in $s$. To differentiate at fixed $z=h_{s_0}(x)$, subtract the change along the moving point $h_s(x)$. The difference quotient in the dynamical coordinate converges to $H_{s_0}'(z)$ by local uniform continuity and Cauchy's formula. This gives separate holomorphy and then joint holomorphy.

On this moving neighborhood form the explicit two-variable perturbation
$$
 G_{s,t}=H_s+(1-s)(F_{c_*+t}-F_{c_*})+s\,t .
$$
At $s=0$ this is the given return family and at $s=1$ it is $z^2+w_*+t$. At $t=0$ every member straightens to $w_*$. To realize the germs as an analytic family, take a deeper quadratic-like restriction within the conjugacy neighborhood. The targets and buffers may move by $h_s$, with the source cut out by inverse image of the target inside the buffer. After shrinking $|t|$ uniformly on a compact disk of $s$'s containing $[0,1]$ in its interior, compact containment persists. Degree two follows from the argument principle on the buffer boundary, and the continued simple critical point and properness give a disk source. Local analytic family charts suffice, with agreement of connected parameters on overlaps by further restriction around the moving filled sets. At the endpoints these restrictions have the original filled sets for nearby connected parameters by upper semicontinuity. No uniform modulus across different $q$'s is asserted.

**How to avoid branching.** Let $Z$ be the fiber of $w_*$ in this two-parameter family. It contains $t=0$, and has empty interior by analyticity, connectedness, and the slice at $s=1$. Let $B$ consist of $s$ such that $(s,0)$ is approached by points of $Z$ with $t\ne0$. Locally choose any nonzero analytic equation for $Z$, factor out the largest power of $t$, and call the result $a(s,t)$. Then $a(s,0)$ is not identically zero locally, and $B$ is locally contained in its discrete zero set. Thus $B$ is closed and discrete. This argument needs no regularity of the whole analytic set.

The endpoints are outside $B$. In each case take a small circle in $t$ around zero on which the continuous straightening extension misses $w_*$ and winds once around it. For nearby $s$ the same holds, hence the slice is nonconstant. The positive local degrees inside add to one. As $t=0$ is always a preimage, it is the only one there. On the complement of $B$ the local degree at $t=0$ is locally constant by the same winding argument on a circle isolating that branch. A disk with a closed discrete set removed is path connected. Take a path in it from 1 to 0. The local degree is one all along it. Use one continuous tubing on a contractible parameter neighborhood where possible. Equivalently the degree along overlapping charts is intrinsic, as it may be computed at nearby attracting parameters on which the maps coincide, or by homotopy of tubings.

**Holomorphic motion on the label set.** Near each $s_0$ on the path choose one such isolating circle. For all nearby $s$ and all $w\in M$ sufficiently near $w_*$, the winding is still one, so exactly one $t=T_s(w)$ inside the circle straightens to $w$. The solution is continuous by compactness and uniqueness, and is injective in $w$. For each fixed $w$ its graph is analytic by the analytic fiber result, hence $s\mapsto T_s(w)$ is holomorphic. One may use a local holomorphic equation that is not identically zero in $t$ at the base point and the removable singularities theorem for the isolated branch values of the reduced curve. Overlaps agree close to $w_*$ by uniqueness and continuity at $T_s(w_*)=0$. A finite chain covers the path and a common neighborhood of $w_*$ suffices.

The holomorphic motion lemma and Lusin's $N$ property transfer planar null sets between the images of any two slices in a link of the chain. We start with $T_1(w)=w-w_*$ and end with $c_*+T_0(w)$. This gives inverse-null straightening on a neighborhood of each regular point. Take a countable subcover and discard the discrete exceptional parameters. This gives the exact fixed-target conclusion.

**Remaining checks.** This construction still needs the no-open-fiber result, the analytic-family and tubing facts, the fixed-fiber analyticity theorem, positive local degree and the null-set property of holomorphic motions. It avoids the existence of an analytic foliation in an infinite-dimensional function space. A shortcut that merely postulates the motion of inverse branches would assume the essential conclusion of this construction.

### Checks on the interpolation

* A single bidisk is possible. Take $K\subset U'\Subset B\Subset V'$ deep inside the conjugacy domain, with $F:U'\to V'$ quadratic-like and the buffer $B$ a Jordan disk. Move the target and buffer by $h_s$. The buffer boundary maps outside the closed target with a uniform positive distance on a compact $s$-disk. Uniformly small $t$ preserves the winding number, so the perturbed proper preimage has degree two. The critical point stays at zero since all terms of the perturbation are even in the dynamical variable near zero or constant, and $H_s'(0)=0$. Its second derivative stays nonzero. The target is topologically a product. Parametrize it by $h_s$ applied to a fixed disk coordinate with a disk automorphism to center the critical value. Lift the square of this coordinate through the proper family off the critical value, starting at $t=0$ and moving radially in $t$. The initial two sheets stay distinct. Extension over 0 follows from properness and the double root. This gives the source product, and the family meets the topological product and properness requirements of DH II §1. Choose a continuous tubing over the whole bidisk (DH II, Proposition 8), possibly after shrinking. This removes internal changes of tubing.
* The endpoint at $s=0$ may use a different tubing or restriction from the one that identified $c_*$ as regular. Use injectivity on the connected locus, which is independent of that choice. For a local positive degree $d$ at the isolated preimage of $w$, lift $\chi-w$ to a continuous $d$-th root on a small punctured disk by winding, and extend by 0. Its degree is one. For each sufficiently close $w'\in M\setminus\{w\}$, every one of the $d$ distinct roots of $w'-w$ is realized inside. Thus local injectivity on the connected locus forces $d=1$. Here $M$ has no isolated points. At the quadratic endpoint the same argument applies to the identity straightening.
* The graph step has an elementary one-variable proof. A continuous selected root $T(s)$ of an analytic equation $p(s,t)=0$ is analytic if $p(s_0,\cdot)$ is not identically zero near the selected root. Induct on its multiplicity $m$ at $s_0$. A fixed isolating contour contains exactly $m$ roots counted with multiplicity at nearby $s$, with analytic mean $a(s)$ by the integral of $t\,p_t/p$. If all the first $m$ Taylor coefficients about $a(s)$ vanish identically, then $T=a$ locally. Otherwise one such coefficient has only isolated zeros. Off them the selected root has smaller multiplicity, so induction applies. Use continuity to remove the isolated singularities.

## Ruling out a constant disk without classifying renormalizations

An alternative developed during independent review. The key is to prove, for a **single** return, that Lebesgue almost every dynamical Julia point eventually visits the corresponding little filled set. The argument allows the little filled sets to overlap. This is a statement about the dynamical plane of a fixed polynomial, with no implication by itself for area in the parameter plane.

### Exit argument for a fixed return

Fix $f=f_c$, $F=f^q:U\to V$, $K_0=K(F,U)\ni0$, and $K_i=f^i(K_0)$, $0\le i<q$. Every $K_i$ is compact and invariant under $F$, and their union contains the entire postcritical set. Each $K_i$ has a proper degree two restriction of $F$ with all its critical values in $K_i$. For $0<i<q$ put $V_i=f^i(U)$ and $g_i=f^{q-i}$ on $V_i$. The two factors are proper by compactness of preimages under their composition. The first factor has local degree at least two at 0, hence has degree two, and $g_i$ has degree one. It is a biholomorphism onto $V$. Take $U_i=g_i^{-1}(U)$. The map on this source is $f^i\circ g_i$ and $K_i=g_i^{-1}(K_0)$, since $F(K_0)=K_0$. For $i=0$ use the given source and target.

Suppose $z\in J(f)$ never enters the union. Take integers $n_j\to\infty$ with $x_j=f^{n_j}(z)\to x$. Retain the indices $S=\{i:x\in K_i\}$. We construct arbitrarily long univalent inverse branches through $z$ on disks of one fixed positive radius.

1. If $S\ne\varnothing$, choose $\delta>0$ such that each closed $\delta$-neighborhood of $K_i$ for $i\in S$ lies inside $U_i$. Start at $x_j$ and iterate $F$ until the first time $k_j$ at which the distance to **some** $K_i$ in $S$ is at least $\delta$. Infinite residence inside $U_i$ would put $x_j\in K_i$, so this time is finite. It tends to infinity by continuity and $F$-invariance.
2. Pass to a subsequence with a fixed lost index $i$ and exit points $y_j=F^{k_j}(x_j)\to y$. The point $y$ lies in $V_i\setminus K_i$ because the preceding point belongs to the compact $\delta$-tube inside $U_i$. Keep only $S'=\{\ell\in S:y\in K_\ell\}$. This is a strict subset. Repeat starting at $y_j$, tracking **only** the remaining indices. After at most $q$ exits the retained set is empty.
3. Pull a small disk around the final limit back through these stages, in reverse order. In each stage the endpoint is in $V_i\setminus K_i$ for its lost index $i$. A disk avoiding $K_i$ lifts univalently through as many iterates as needed by properness, because all the restricted critical values belong to $K_i$ and all the earlier orbit points used by this branch lie in $U_i$. The pullback maps shrink uniformly on compact subdisks to the limiting starting point of the stage. In fact their images are bounded, and for every fixed ordinary iterate $f^r$ its values on the images are bounded by a common escape bound once $q k_j>r$. Any nonconstant subsequential limit would map an open set into the global filled set while taking an interior argument to a Julia point, which is impossible. One may center all the inverse maps at the actual moving orbit points and translate the input disks to 0 before taking limits.
4. Therefore the smaller pulled disk lies in the required endpoint disk for the preceding stage. At each endpoint choose the disk small enough to avoid all labels dropped there, including those other than the chosen index. Each such label is avoided at that endpoint, and is also avoided on pullback to any previous stage by $F$-invariance. Near $x$ the labels omitted at the beginning are avoided by compactness. Only finitely many restrictions of the original disk radius are necessary. If $S$ was empty, start directly with a disk about $x$ avoiding all the $K_i$.
5. The disk image at $x_j$ now avoids every critical value of $f^{n_j}$. Pull it back univalently to $z$. This gives a branch for the **entire** orbit segment on a fixed-radius disk at its terminal point. It shrinks at $z$ by the same normal-family argument. Every small fixed-radius inner disk at the terminal points contains an escaping subdisk of fixed relative size after passing to the convergent subsequence, since the limit lies in $J(f)$. Koebe distortion pulls it back to holes of definite relative size at arbitrarily small scales around $z$. Such $z$ cannot be a density point of $J(f)$.

The density theorem gives
$$
 \left|J(f)\setminus\bigcup_{m\ge0} f^{-m}(K_0)\right|=0 ,
$$
since $f^{q-i}(K_i)=K_0$ for $i>0$. This argument needs no simple/crossed classification, no wandering-domain theorem and no exclusion of periodic points from the postcritical closure.

### From this dynamical fact to the parameter claim

Suppose the genuine straightening were constant on a parameter disk. Every parameter there lies in $M$. If some parameter has an attracting cycle, its unique critical orbit converges to it, so the return has an attracting cycle in $K_0$. Hybrid equivalence preserves its multiplier. Thus $f_c^{qr}$ has a fixed point of the same multiplier for a fixed $r$ and all parameters on the disk. A resultant gives a polynomial condition, nonidentical since all multipliers of fixed period grow at infinity. This is impossible.

Choose $c$ and arbitrarily nearby $c'\ne c$ with every cycle repelling, using nullity of the indifferent locus. By the [classification of bounded Fatou components and absence of wandering domains](https://math.uchicago.edu/~dannyc/courses/complex_dynamics_2022/complex_dynamics_notes.pdf#page=15) the global filled sets of both polynomials have empty interior. An alternative for this classical input is below. The normalized inverse Böttcher maps of the global polynomials give a holomorphic motion of the exterior on the whole disk in $M$. At these two parameters the exterior is dense. The [holomorphic motion lemma](https://www.math.stonybrook.edu/~bishop/classes/math627.S22/papers/holomorphic_motions.pdf#page=7) extends the correspondence to a quasiconformal plane homeomorphism $H$. The conjugacy holds globally by continuity. It tends to the identity locally uniformly as $c'\to c$, as does its inverse. Thus $H(K_0(c))=K_0(c')$. For one inclusion use compact containment and persistence inside $U_{c'}$, and for the other use upper semicontinuity and $H^{-1}$.

The two genuine hybrid straightenings give a second conjugacy $\phi$ near $K_0(c)$ with zero dilatation almost everywhere there. They agree on the little Julia set. To see this, in the straightened coordinate their difference is an orientation-preserving self-conjugacy of $z^2+w$ near its connected filled set. In exterior logarithmic Böttcher coordinates the lift $L$ satisfies $L(u+2\pi i)=L(u)+2\pi i$ and can be translated by a deck transformation so $L(2u)=2L(u)$. Bounds on one compact fundamental rectangle and repeated doubling give $|L(u)-u|\le C\operatorname{Re}u$ and $\operatorname{Re}L(u)\ge a\operatorname{Re}u$, $a>0$. With $\Psi$ the inverse exterior coordinate, take $\Psi(\exp u_j)\to x$ on the Julia set and $t_j=\operatorname{Re}u_j\downarrow0$. The maps $v\mapsto\Psi(\exp(u_j+t_jv))$ on $\operatorname{Re}v>-1$ are locally bounded. All limit maps take values in the boundary of the filled set, so are constant $x$. The arguments $(L(u_j)-u_j)/t_j$ remain in a compact subset, proving that the self-conjugacy fixes $x$. This needs no boundary extension of $\Psi$.

Here $K_0\subset K(f)$ has empty interior, so the two maps agree on all of $K_0$. Their differentials agree almost everywhere on this set by density. Pulling back through $f$ shows $H$ is conformal almost everywhere on its grand orbit. The exit argument covers the rest of the Julia set up to a null set. As $H$ is already conformal outside, it is affine, and the monic centered normalization forces $c=c'$. This excludes a constant disk.

### A proposed replacement for the wandering-domain input

Use the [previous Lean result](Fatou.md) that 0 is on the Julia set when every cycle repels. Bounded Fatou components are simply connected and each maps conformally to the next, since there are no critical points in them. A periodic component would have an automorphic first return. A fixed point inside contradicts repulsion. Otherwise its disk model converges to the boundary with bounded hyperbolic step. Koebe's theorem makes the Euclidean steps tend to zero. Every cluster point is a fixed point of the return. The cluster set is connected since the steps shrink, so it is a single repelling fixed point, again impossible.

If $U$ wanders, put $\mu=a+b\bar z$ on it and propagate the coefficient invariantly to its grand orbit, using the conformal isomorphisms, and zero elsewhere. There is no ambiguity because there are no repetitions. For small $a,b$ solve the Beltrami equation with principal normalization $h(z)=z+o(1)$ at infinity. Then $hfh^{-1}=z^2+c(a,b)$ by invariance and normalization. The parameter is holomorphic in the two variables. There are arbitrarily small nonzero choices with $c(a,b)=c$, since a scalar holomorphic function in two variables has no isolated zero. The corresponding $h$ fixes the exterior by normalized Böttcher uniqueness and thus fixes $\partial U$. Integrate $\partial_{\bar z}[(h-z)\overline{\mu}]$ on $U$ using absolute continuity on lines and zero boundary values. This gives
$$
 0=\int_U|\mu|^2 h_z\,dA .
$$
But $h_z\to1$ in $L^2(U)$ as the coefficients tend to zero, and all norms on the two-dimensional space of these $\mu$'s restricted to $U$ are equivalent. The error is $o(\|\mu\|_2^2)$, a contradiction. This avoids classification of wandering domains but still requires the indicated Beltrami theory.

**Status.** The arguments in this section have passed an informal check. They have not been checked in Lean. The exit argument is a concrete, independently useful target for formalization, and is also the step most reliant on keeping the two planes distinct.

### Shorter replacement using a Cauchy integral

A subsequent review simplifies the last paragraph. No solution of a Beltrami equation is required to exclude wandering components here. Define the invariant coefficient $\nu$ as above, supported in the bounded filled set. Choose a nonzero pair $(a,b)$ in the kernel of the one complex linear functional $(a,b)\mapsto \int\nu\,dA$. Put
$$
 v(z)=\frac1\pi\int\frac{\nu(t)}{z-t}\,dA(t).
$$
This is continuous by integrability of the local singularity, and $v(z)=O(|z|^{-2})$ at infinity. Invariance means $\nu(t)=\nu(f(t))\bar t/t$ almost everywhere, so $\nu$ is even. Substitution $w=t^2+c$ counted twice and evenness give, for $z\ne0$,
$$
 \pi v(f(z))=2\int\frac{t^2\nu(t)}{z^2-t^2}\,dA(t),\qquad
 2\pi z\,v(z)=2\int\frac{z^2\nu(t)}{z^2-t^2}\,dA(t).
$$
Their difference is zero by the choice of $\nu$. Hence $v(f(z))=2zv(z)$ everywhere. On every escaping orbit the derivative product tends to infinity, so $v$ vanishes on the exterior and its closure. On $U$, $v-a\bar z-b\bar z^2/2$ is holomorphic. Indeed on an interior disk one integrates the two monomials in polar coordinates and the integral over its complement is holomorphic. Thus $v$ is harmonic on $U$ and is zero on its boundary. The maximum principle forces $v=0$ there and $a=b=0$, impossible.

### Where the family theorems might be shortened

* For a fixed $w$, transfer a horizontally analytic tubing from the reference $Q_w$ to the varying return. Pull the tubing coefficient back down the exterior annuli of $Q_w$, and set it to zero on the reference filled set. This is a holomorphic family of coefficients on a **fixed** plane. Ahlfors–Bers integration gives moving coordinates. The tubing becomes holomorphic in these coordinates. Its holomorphic extendibility across the bounded hole is equivalent to hybrid equivalence, by the gluing argument in DH II, Proposition 13. Vanishing of the negative Laurent moments gives local holomorphic equations for the fiber. This is the part that must establish genuine equivalence, including the gluing direction.
* On a parameter disk of connected maps the tubing lifts through the unbranched exterior annuli. The resulting holomorphic motion extends by the motion lemma. Composing with the two straightenings gives a normalized exterior map $L_t$ between the two straightened quadratics, with a quasiconformal filling whose coefficient on the reference filled set comes from the moving conjugacy and fixed initial coordinate. The coefficient vanishes outside and depends holomorphically on $t$. The Laurent coefficient $b_1(t)$ of $1/z$ in $L_t$ thus depends holomorphically on $t$. Comparing the constant coefficients of $L_tQ_0=Q_tL_t$ outside gives $\chi(t)=\chi(0)-2b_1(t)$.
* For a horizontal tubing, the index on the escaping locus is positive wherever the parameter map is locally nonconstant. At a fixed exterior parameter value, fixing a lift of its Böttcher coordinate to the landing annulus turns the inverse equation into equality between a holomorphic critical iterate and a horizontal section of the tubing. The local index is the vanishing order, since the tubing preserves orientation. To carry this argument to a boundary point one must also prove continuity of the extension, rule out locally constant exterior patches and justify the choice of lift near seams. DH IV, Proposition 20 instead supplies quasiregularity on the exterior.

### A direct null-set proof for the bounded motions in the interpolation

Normalize a motion $h_s$ of a subset of a bounded disk at $s=0$, with all images uniformly bounded for $|s|\le\rho<1$. Fix $|\sigma|<\rho$. For a null subset $E$ of the starting configuration, choose disjoint open disks $B(x_j,r_j)$ centered on $E$ inside an open cover of arbitrarily small area, with the fivefold disks covering $E$. Discard the at most countably many pieces meeting $E$ in a singleton. Choose $y_j\in E\cap5B_j$ at least half as far from $x_j$ as the supremum, and write $d_j(s)=h_s(y_j)-h_s(x_j)$. By the Schottky bound for triples,
$$
 |d_j(s)|\le C|h_s(x_i)-h_s(x_j)|\quad (i\ne j),\qquad
 \operatorname{diam} h_s(E\cap5B_j)\le C'|d_j(s)|.
$$
Indeed the initial ratios are bounded by 5 and 2, respectively, and coincident marks require only the trivial bound. The disks about $h_s(x_j)$ of radii $|d_j(s)|/(2C)$ are disjoint, hence $\sum_j|d_j(s)|^2\le L$ for one common $L$. For any nonempty finite subcollection and positive probabilities $p_j$ on it,
$$
 u(s)=\log L-\sum_j p_j\log\big(|d_j(s)|^2/p_j\big)
$$
is nonnegative and harmonic by the arithmetic-geometric mean inequality and nonvanishing. Apply Harnack $u(\sigma)\ge\alpha u(0)$, $\alpha=(\rho-|\sigma|)/(\rho+|\sigma|)$, with $p_j$ proportional to $|d_j(\sigma)|^2$. This gives
$$
 \sum_j |d_j(\sigma)|^2\le L^{1-\alpha}\left(\sum_j |d_j(0)|^2\right)^\alpha .
$$
Take the supremum over finite subcollections. Since $\sum_j |d_j(0)|^2\le25\sum_j r_j^2$ is arbitrarily small, the image of $E$ has area zero. This needs no measurable label set, global extension of the motion or general quasiconformal area theorem.

### A uniform proof of the exit argument for formalization

The following improvement to the preceding dynamical argument avoids phase charts and nested subsequences. Fix the return once. Write $X=J(f)\setminus\bigcup_{m\ge0} f^{-m}(K_0)$, a forward invariant set, and say an orbit at $x\in X$ avoids $A$ on scale $r>0$ if for some $n\ge0$ there is a holomorphic branch $g$ on the unit disk with $g(0)=x$, $f^n g(u)=f^n(x)+r u$ and image disjoint from $A$. All scales below are at most 1. Such branches have modulus bounded by 3, since the terminal disk is bounded by 3 and $|c|\le2$.

1. There is a common positive scale for avoiding $K_0$. If $x\notin U$, use the identity branch. Otherwise iterate $F=f^q$ to the **last** point in $U$ before the first exit. That point lies in $\overline U\setminus F^{-1}(U)$, a compact subset of $V\setminus K_0$. A disk with one fixed radius therefore avoids $K_0$ and stays in $V$. Pull it back through $F$ in $U$. In the two disk coordinates this requires just a holomorphic square root on the unit disk, since the only critical value belongs to $K_0$. Each pullback still avoids $K_0$ by invariance.
2. If $0<i<q$, then $0\notin K_i$. Indeed a preimage of 0 in $K_0$ at time $i$ would be an additional critical point of $F$, or give local degree at least four at 0. Work backwards from $K_q=K_0$. For $x$ near zero an identity branch misses $K_i$. Away from zero, take a branch avoiding $K_{i+1}$ at $f(x)$, shrink its argument by a fixed factor so its image misses $c=f(0)$, and lift by a single square root to $x$. This now misses $K_i$. Schwarz applied to $(g-g(0))/6$ justifies each uniform shrink. Finiteness gives a single scale for each individual label.
3. Induct on the length of a list of labels. First avoid one label via a branch of length $n$ and radius $r$. At $f^n(x)$ avoid the remaining labels advanced by $n$ modulo $q$, using the induction hypothesis. Shrink this second disk by at most a fixed factor (for instance use $r/12$) to fit inside the target of the first. Composition still misses the first label, and misses the remaining ones by forward invariance of their union with the corresponding phase shift. This gives one radius for avoiding all $q$ sets. No separation assumption on different phases is needed.
4. For every $N$, apply the result at $f^N(x)$. As the branch image misses the entire postcritical set, lift it back a further $N$ times. This gives univalent inverse disks of one fixed radius along unbounded times. Koebe quarter forces the radii of the images at $x$ to tend to zero, or a fixed neighborhood of the Julia point would avoid escape for arbitrarily many iterates. The escaping holes and density argument finish the proof as above.

Uniformity is within one dynamical plane. The loss in step 3 grows with the number of phases. Nothing here gives a lower bound uniform over periods or parameters.

## Lean result for a fixed return

[CaptureDensity.ae_captured](MandelbrotArea/CaptureDensity.lean) proves the following statement for every $q>0$ and every quadratic-like restriction $F=f_c^q:U\to V$ with $0\in K(F,U)$.
$$
 \text{For planar almost every } x\in J(f_c),\quad
 \exists m\ge0,\quad f_c^m(x)\in K(F,U).
$$
Here planar area is restricted to the original Julia set. In particular the implication remains valid if that Julia set has area zero. There is no condition on simple or crossed renormalization.

* [Simultaneous avoidance](MandelbrotArea/CaptureBranches.lean) composes inverse disks for arbitrary lists of moving forbidden sets.
* [The return proof](MandelbrotArea/CaptureReturn.lean) treats the central and shifted little filled sets. The theorem `disks` gives a common positive radius of inverse disks at arbitrarily late times for every bounded orbit that avoids $K(F,U)$ forever.
* [The density argument](MandelbrotArea/CaptureDensity.lean) proves that no such Julia point is thick for the global filled set. The uniform proof immediately above gives the mathematical details.

This discharges the dynamical capture step in the proposed no-constant-disk argument. It does not prove the whole straightening statement or measure zero in parameter space.

## Lean result on the bounded-orbit interior

[FatouOrbitJulia.lean](MandelbrotArea/FatouOrbitJulia.lean) proves `Recurrence.Fatou.empty_interior` and `Recurrence.Fatou.filled_eq_frontier`. For $c\in M$ where **every periodic cycle is repelling**, the global bounded-orbit set $K(f_c)$ has empty interior, hence $K(f_c)=J(f_c)$. Combined with the fixed-return theorem above, almost every point of the whole filled set is then eventually in the little filled set. This is a special case of classical Fatou theory. The Lean proof uses the following direct argument.

* [The orbit of a periodic component](MandelbrotArea/FatouOrbitCluster.lean) stays a positive distance from its boundary. A boundary limit would force a constant limit of iterates by openness. It would therefore be fixed by the return. Any predecessor in the orbit closure would also lie on the boundary and be fixed, hence equal that point. Repulsion then forces visits close to the point to have even closer predecessors, contradicting the distance of the initial point.
* [Differences of return times](MandelbrotArea/FatouOrbitIdentity.lean) produce positive powers approaching the identity locally uniformly with their derivatives. The argument evaluates a normal limit at moving arguments, then applies analytic uniqueness.
* For a sufficiently close return with displacement $d(z)$, [an entire primitive](MandelbrotArea/FatouOrbitSeparator.lean) satisfies $|dA'-1|\le 1/8$ on a compact neighborhood of the orbit. Every root of $d$ lies outside its entire hull, since a new hull point is interior and the global filled set is full. For a root $a$, choose an entire separator $h$ with $h(a)=1$ and small modulus on the compact set. The divided difference $(1-h(z))/(z-a)$ is entire. Multiply these approximants for all roots and take a primitive. The derivative bound $|d'|\le1/4$ makes the [real increment](MandelbrotArea/FatouOrbitPeriodic.lean) at least $1/2$ along every step. This is impossible on a compact invariant set.
* By the [critical point theorem](MandelbrotArea/FatouJulia.lean), $0$ is on the Julia set. A continuous square root of $w-c$ on the entire hull of a path image proves [injectivity on each component](MandelbrotArea/FatouOrbitUnivalent.lean). Thus two forward images of the same open component can meet only at equal times, with equal starting points.
* [Transport](MandelbrotArea/FatouOrbitTransport.lean) the indicator of a small annulus inside the component to a bounded measurable coefficient $\nu$ supported in the interior, satisfying $\nu(f(z))=\nu(z)z/\bar z$ away from 0. The [Cauchy transform](MandelbrotArea/FatouOrbitCauchy.lean) $v(z)=\int\nu(t)/(t-z)\,dA(t)$ is bounded and continuous on the filled set. [Changing variables on both sheets](MandelbrotArea/FatouOrbitEquation.lean) gives
$$
  v(f(z))=2zv(z)+2\int\nu(t)\,dA(t).
$$
  When the integral vanishes, boundedness forces $v$ to vanish on the escaping set, hence on the Julia set.
* [The contribution from the annulus](MandelbrotArea/FatouOrbitResidue.lean) to the transform at a boundary point is its area divided by the center minus the argument. The contribution from outside the component is holomorphic inside. Thus the boundary values have a meromorphic extension with just one simple pole, at the chosen center. Its coefficient has nonzero integral, or clearing the pole and applying the maximum principle gives a contradiction. For two distinct centers, take a linear combination of zero integral. The same argument after clearing both poles forces one nonzero residue to vanish.

The argument gives no estimate on the **parameter** area of the set of maps with all periodic points repelling. In the constant-disk argument we still need the motion and rigidity steps.

## Lean result on moving null sets

[HolonomyNull.null_slices](MandelbrotArea/HolonomyNull.lean) proves this general form of the Lusin property. If $F(t,i)$ is holomorphic in $t$ on an open connected plane domain for each $i$ in an arbitrary label set $Z$, and for each $t$ the values are pairwise distinct, then
$$
   |F(a,Z)|=0 \quad\Longleftrightarrow\quad |F(b,Z)|=0
$$
for any two parameters in the domain. Neither measurability of $Z$ nor a uniform bound is required. The proof first handles bounded motions and then relabels and exhausts each smaller disk by subfamilies with bounded images.

Here is a simplification of the finite packing argument. By [Schottky comparison](MandelbrotArea/HolonomyRatio.lean), chords $d_i$ marking the fourfold enlargements of disjoint disks satisfy a common [squared norm bound](MandelbrotArea/HolonomyTransport.lean) $\sum|d_i(t)|^2\le L$ on an inner parameter disk. Put $p_i=|d_i(b)|^2$. For any real $A$,
$$
 A p_i + p_i\log\frac{|d_i(t)|^2}{p_i}\le e^A |d_i(t)|^2.
$$
An identically zero chord contributes zero to both sides. Subtract the sum of the logarithmic terms from $L+1$. The result is positive harmonic by the inequality at $A=0$, with value $L+1$ at $b$. [Harnack](MandelbrotArea/HolonomyWeights.lean) gives the following bound if $a$ is the center and $b$ is in the concentric half-disk.
$$
 A\sum |d_i(b)|^2\le 2(L+1)+e^A\sum|d_i(a)|^2.
$$
It holds for every finite subfamily. Choose large $A$ first and then a sufficiently small open cover at the source. [The countable covering argument](MandelbrotArea/HolonomyCover.lean) allows zero chords for isolated labels.

This proves the null-set step once the inverse graphs have been constructed. It does not assume or construct those graphs for a given family.

## Direct proof for a continuous branch of an analytic equation

The graph construction in the interpolation can avoid Weierstrass preparation and Rouché estimates for a family of roots. Use the following uniform isolation test. Write $P_j$ for the $j$th complex derivative in the second coordinate. Suppose $P_m(s_0,t_0)=C\ne0$. In a product of small balls, $\operatorname{Re}(P_m/C)>0$. For fixed $s$ and any $v$ in the second ball with $P_j(s,v)=0$ for all $j<m$, it is impossible to have $P(s,w)=0$ at another point of the ball. Indeed put $d=w-v$ and apply Rolle's theorem successively to
$$
 u\longmapsto\operatorname{Re}\frac{d^j P_j(s,v+ud)}{C d^m},\qquad 0\le j\le m.
$$
Each derivative is the next function. The first vanishes at both endpoints, and at every subsequent step one endpoint can be taken to be zero. The last function is strictly positive everywhere, a contradiction. This also proves persistence of isolation at all $s$ where the first generically nonzero vertical coefficient at $t=0$ is nonzero, the ingredient needed for the discrete set of bad interpolation parameters.

For a continuous selected zero $T(s)$, suppose $P_m(s_0,T(s_0))\ne0$. Induct on $m$. A nonzero lower jet at the selected point permits immediate induction. Otherwise solve $P_{m-1}(s,A(s))=0$ by the simple implicit function theorem at that point. If all lower jets on this analytic branch vanish identically nearby, the isolation test forces $T=A$. If some lower jet on the branch is not identically zero, it has at most an isolated zero in a sufficiently small disk about the parameter. Throughout the punctured disk, $T$ must have a nonzero lower jet, since otherwise the test with the two zeros of $P_{m-1}$ forces $T=A$. Use induction there and continuity at the center to remove the singularity. This proves holomorphy of the selection without assuming it commutes with any other branch. A local description of the fiber by analytic equations and a unique solution on the central slice gives the finite-order hypothesis by analytic uniqueness on that slice.

[GraphVertical](MandelbrotArea/GraphVertical.lean) and [GraphChoice](MandelbrotArea/GraphChoice.lean) verify this argument. [GraphLocus](MandelbrotArea/GraphLocus.lean) proves `analytic_fiber_transfer` for any family of continuous, disjoint selections from locally analytic loci with isolated vertical fibers. It also proves that a marked horizontal sheet can fail to admit a locally isolating bidisk only at isolated parameters, as long as its locus does not fill any neighborhood along it. [GraphThrough](MandelbrotArea/GraphThrough.lean) proves the latter condition follows from a single isolating bidisk on a connected axis, and that the parameters admitting isolating bidisks form a connected open set. An isolating bidisk by itself does not count the roots for a nearby label.

For the family application we still need to prove the existence and continuity of appropriate selections, and the analytic equations defining the hybrid fibers. The conditions in this paragraph have not been verified for the Mandelbrot family in Lean.

## Removing the use of an exterior quasiregularity theorem

A revision after independent review on 25 December. Retain the basic analytic-family inputs from [Douady and Hubbard, II §6–7](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=27). We need a continuous local extension $\chi$ whose inverse image of $M$ is the connectedness locus $A$, holomorphic straightening on $\operatorname{int}A$, and local analytic equations for each fixed hybrid fiber. The last and second inputs are closely related. The graph of straightening over a connected open patch is the equivalence locus of the families $F_t$ and $z^2+w$ in the parameter pair $(t,w)$. Proposition 13 makes this graph analytic. The continuous-section result above yields holomorphy. These facts still require formal proof for the actual families. We can then derive the positive-degree and discrete branching statements by the following shorter argument.

### Centers approach every connectedness boundary parameter

Take an analytic quadratic-like family on a small disk, with marked critical point and uniformly bounded moving domains. Suppose no marked critical point is periodic in the restriction. All preimages of the critical point within the restriction form disjoint holomorphic graphs over this disk, including depth zero. There are two choices at every step. A collision with a critical value would give a critical return, and local properness prevents loss of a preimage through the boundary. The parameter disk is simply connected.

Suppose one member has connected filled set. Its Julia set is a connected continuum accumulated by arbitrarily deep preimages of the critical point. This follows by conjugating to the straightening. In the quadratic coordinate, a neighborhood not hit by deep preimages would have all sufficiently high iterates omitting the same two distinct preimages of 0, contradicting nonnormality at a Julia point. Without periodicity of 0 the preimages have distinct labels. The bounded holomorphic motion of the preimages extends continuously and injectively to their closure. Every moved Julia point belongs to the new filled set. Indeed the closure of one more level of survival is contained in the preceding survival set by properness. Take the limit for each finite level. Choose two distinct Julia preimages of a common Julia point different from the critical value. Continuity of the maps on the resulting filled set, applied to their approximating precritical graphs and parent graphs, preserves the equality of their images.

At an escaping parameter take a deep survival set not containing the critical value. Its components are disks, by induction pulling a disk back through a proper two-sheeted map with just one simple critical point. On each such component the two inverse branches are disjoint. The moved Julia continuum lies over a single component since its forward image is connected, so it cannot contain those two distinct preimages. Hence a disk without a center cannot meet both $A$ and its complement. This proves the assertion. The argument needs no extension of a motion to any bounded component of the Fatou set.

### From centers to integer degrees

Work on a one-complex-dimensional slice. Consider a point of $A$ isolated in its own fiber and a small disk isolating it with boundary missing the target. A nonconstant holomorphic function has positive local winding at an isolated preimage. This handles interior points. For a boundary point take nearby centers tending to it. Their labels converge to the original one by continuity. Every preimage of such a label is itself a center because $\chi^{-1}(M)=A$ and hybrid conjugacy respects the critical point. These preimages are interior points by persistence of a trapping disk. All are isolated since an analytic fiber on a connected slice with a nonisolated point would be the whole slice. For a sufficiently close center the degree on the isolating circle remains unchanged. It is the sum of finitely many positive local windings, with at least one preimage. This proves positivity without a conclusion about external derivatives of $\chi$.

For an isolated preimage of degree $d>0$, a continuous $d$th root of $\chi-w$ exists on a small disk and has degree one. One construction factors $\chi(z)-w=(z-c)^d\exp(L(z))$ on the punctured disk, takes the root and assigns value 0 at the center. For every nearby $w'\in M$ other than $w$, all $d$ distinct roots of $w'-w$ are attained inside. The positive degree sum is $d$, hence all those preimages are simple. The only nonsimple points in $A$ are therefore isolated. In the interpolation this argument applies with one continuous extension on the bidisk. At the endpoints, local injectivity on the connected locus guarantees the degree is one even with a different tubing, since there are other parameters of $M$ arbitrarily near the target. Transport the degree along the good region and invert on each small tube as above.

This revision keeps the no-open-fiber step, the analytic family inputs and the construction of the interpolation. It avoids the exterior quasiregularity and branching results of DH IV. The no-center proof and application of the analytic family inputs remain informal.

## Lean result on the degree argument

The relative branching step above now has a proof for a continuous map $f$ on any open subset of the plane and any selected target set $E$. Write $w=f(x)$. The index $n$ at $x$ is represented by a continuous logarithm of
$$
\frac{f(z)-w}{(z-x)^n}
$$
on a small punctured closed disk. This definition suffices for nonnegative indices, and uniqueness follows by lifting one loop. It avoids a general degree theory.

* [power_sum](MandelbrotArea/DiskIndexRemove.lean) proves additivity over the zeros. To remove one zero of order $n$, divide out its power away from a small disk. Extend the logarithm of the quotient from the circle by Tietze extension, then exponentiate. This preserves the remaining zeros and their indices.
* [positive_of_centers](MandelbrotArea/DiskIndexCenters.lean) assumes isolated fibers over $E$. If $f$ is analytic over a target subset $S\subseteq E$, then the index is positive at each point over $E$ where $f$ is analytic or which belongs to the closure of $f^{-1}(S)$. This is where the center accumulation property enters.
* [Power.split](MandelbrotArea/DiskIndexBranch.lean) shows that every sufficiently close distinct target with positive indices over it has exactly $n$ preimages on the isolating disk, all simple. For the lower bound, [Power.root](MandelbrotArea/DiskIndexRoot.lean) constructs a continuous root of degree one. It attains all $n$ rotations of a root of each small nonzero number. Additivity and positivity then give equality. The same file on branching proves that a map injective over $E$ has index one at any positive-index point whose value is accumulated by $E$. Finally, if indices over $E$ are all positive, the nonsimple points there are isolated and countable.

In this result $E$ can be very thin, and no condition is imposed on indices outside $E$. The application still requires continuity, isolation and the analytic or accumulation alternatives for the actual families.

## Lean result on local interpolation

[interpolation_pullback](MandelbrotArea/TransversePullback.lean) now proves the measure conclusion of the interpolation argument under explicit hypotheses. Let $f:X\to E$ for arbitrary plane subsets $X,E$, using an arbitrary extension of $f$ off $X$. At each $c\in X$ assume a family $B(s,t)$ with the following properties.

1. It is continuous on a product $U\times V$ of connected plane domains, with $0,1\in U$ and $0\in V$. The mark is fixed, $B(s,0)=f(c)$. Near $t=0$, $B(0,t)\in E$ iff $c+t\in X$, and then it equals $f(c+t)$. At the other end $B(1,t)=f(c)+t$ whenever $B(1,t)\in E$ and $t$ is sufficiently small.
2. The fibers over $E$ are cut out locally by holomorphic equations in $(s,t)$. On each fixed slice, $B(s,\cdot)$ is analytic over the interior of $E$. Every point mapping into $E$ is either a point of analyticity on the slice or in the closure of the preimage of the interior of $E$. This alternative includes constant slices mapping to the boundary.
3. No open disk contained in $X$ has $f$ constant.

Then for **every** planar null set $T$,
$$
  |X\cap f^{-1}(T)|=0.
$$
The hypotheses are [Surface](MandelbrotArea/TransverseSlice.lean) and [Interpolates](MandelbrotArea/TransverseInterpolate.lean). In particular they require neither inverse motions nor degree bounds. The proof constructs [an isolating disk](MandelbrotArea/TransverseTube.lean), [continuous inverse selections](MandelbrotArea/TransverseSelect.lean) and [transfer along the whole interpolation](MandelbrotArea/TransverseTransport.lean). The nonsimple points are handled by proving that failure of local injectivity relative to $X$ occurs only on a countable set. Different choices of the exterior extension are allowed in every chart.

For the intended application $B$ is the extended straightening of $G_{s,t}$, $E=M$, and $X$ is the selected connectedness locus. Existence of these families with the stated properties and exclusion of a constant open disk for the original return family still require proof.

## A direct route through the regularity needed for constant disks

The motion used to exclude a constant disk need not be extended from a nondense set of dynamical labels. At the chosen repelling parameters, both exteriors are dense by the empty-interior result. Take the continuous extension between their closures. Separation and equicontinuity follow from Schottky for triples and the normal family theorem. The extension is bijective by the reverse correspondence. For each triple the Schottky bound gives a uniform number $C$ with
$$
 |H(y)-H(x)|\le C |H(z)-H(x)| \quad (|y-x|\le |z-x|).
$$
This holds also for the straightening homeomorphisms from principal solutions by moving the Beltrami coefficient from zero to its final value. Both directions of null preservation follow from the proved holomorphic motion theorem. The following steps replace the use of a general quasiconformal extension theorem.

For a homeomorphism with this triple bound let $\nu(A)=|H(A)|$. The disk about $H(x)$ of radius $|H(x+t)-H(x)|/C$ lies in the image of the disk about $x$ of radius $|t|$. Hence
$$
 \pi |H(x+t)-H(x)|^2 \le C^2 \nu(\overline{B}(x,|t|)).
$$
By differentiation of measures the upper pointwise Lipschitz constant is finite almost everywhere. On each closed set of points where the bound $|H(y)-H(x)|\le n|y-x|$ holds for $|y-x|<1$, use Rademacher locally. At a density point of the set, approximate $y$ by a point $z$ of the set with $|y-z|=o(|y-x|)$ and use the Lipschitz bound centered at $z$. This gives real differentiability without restriction. The reversed motion has this property too. Null preservation and the chain rule give invertible differentials almost everywhere.

Integrating the disk bound in $x$ on a compact set and interchanging the integrals gives a uniform local square integral bound on the difference quotients. The quotients therefore converge in local integral norm to the a.e. derivatives. One way to identify the derivatives of the principal solutions on the little filled sets is the circle moment formula described below. On that set the exterior motion $H$ agrees with the composition of the two straightenings. At density points its differential must agree with that composition, so $H$ has vanishing $\bar\partial$ a.e. there. Pull back by the conjugacy and use capture. The disk average argument below then gives global rigidity.

There is also a shorter orientation check. The self-conjugacy $S$ in the straightened plane is global with $S(z)/z\to a\ne0$ at infinity. In exterior coordinates let $W=\Phi S\Psi$. Then $W(u)/u$ is continuous and nonzero on the exterior including infinity, so it has a continuous log $A$ by inversion to a disk. On a connected collar $A(u^2)-2A(u)$ is an integer multiple of $2\pi i$, constant throughout the collar. Add that constant to $A$ to obtain exact doubling. Bounds on a compact annulus give $|A(u)|\le C\log|u|$ and $\log|W(u)|\ge b\log|u|$ with $b>0$, precisely the bounds in the preceding normal-family argument for agreement on the little Julia set.
## Lean result on rigidity from a single return

[captured_rigidity](MandelbrotArea/PlaneMotionCapture.lean) proves parameter equality from the following data. The first parameter is all-repelling with a quadratic-like return containing the critical orbit of the return. A whole-plane conjugacy of the global quadratics, obtained between two surjective slices of a holomorphic motion, has bounded displacement and is complex differentiable outside the global filled set. It maps the little filled set into the target of a pair of charts. The charts agree through the conjugacy there and are complex differentiable almost everywhere on their respective filled sets. The second chart also comes from a motion. The proof uses the capture and empty-interior results above.

A direct [smoothing argument](MandelbrotArea/PlaneMotionSmooth.lean) now avoids the use of weak derivatives for the exterior motion. If $H$ is complex differentiable almost everywhere, for each $R>0$
$$
 z\longmapsto \int_{|w-z|\le R}H(w)\,dA(w)
$$
is entire. Indeed the difference quotient is the integral of the difference quotients of $H$ on a fixed disk. The uniform square bound and a.e. convergence give convergence of these integrals by bounded truncations. Subtract $\pi R^2 z$ and apply Liouville, then let $R$ shrink. Thus bounded displacement implies translation, and comparing the quadratic conjugacy at 0 and 1 gives equality of the parameters.

For the principal solutions $P(z)=z+\pi^{-1}\int \nu(t)/(z-t)\,dA(t)$ we can test a real differential by taking the circle average of $(z-x)P(z)$ and dividing by $r^2$. Cauchy's formula and Fubini identify the result with the disk average of $\nu$. At a point of real differentiability the limit picks out the coefficient of $\overline{z-x}$. Hence the derivative is complex linear almost everywhere on $\{\nu=0\}$. This last paragraph, construction of the exterior motion and identification on the little filled set are separate from the rigidity theorem.

## Lean result on the zero set of the principal source

[PrincipalOn.conformal](MandelbrotArea/MomentDbarPrincipal.lean) proves the preceding circle moment argument. Its hypotheses are a translated principal solution with source $\nu\in L^1\cap L^p$ for some $p>2$, obtained as the endpoint of a holomorphic motion, with $\nu=0$ a.e. on $S$. It gives complex differentiability almost everywhere on $S$, including the boundary. [moment_transform](MandelbrotArea/MomentDbarMoments.lean) proves the circle identity and [normalized_moment](MandelbrotArea/MomentDbarLinear.lean) identifies its limit. The sign of the principal integral is $-\pi^{-1}\int \nu(w)/(w-z)\,dA(w)$.

The input fits the construction using a compactly supported Beltrami coefficient $\mu$ which vanishes on the filled set. The integral source is the principal solution of $\nu=\mu(1+\mathcal B\nu)$, where $\mathcal B$ is the Beurling transform. Hence it vanishes on the same set almost everywhere. One must retain this fact and the principal integral representation when extracting the straightening witness. A hypothesis about differentiability only on the **interior** would be insufficient here.

## Lean result transporting an isolated return

[Outside.nearby](MandelbrotArea/PlaneExteriorBuffer.lean) gives a full-plane motion between a base $a$ and all sufficiently nearby $c$ in an open disk of parameters in $M$, with all cycles repelling at both endpoints. It is a global conjugacy of the quadratics, analytic off the filled set, with a uniform bound on its displacement. It sends the given little filled set **onto** the corresponding set for $c$. The theorem uses the fixed open buffer $U$, target $V$, and actual sources $U\cap F_c^{-1}V$ of the local problem, where $F_c=f_c^n$ and $n>0$.

The motion comes from equating Böttcher coordinates, extending over larger and larger bounded sets of labels by the lambda lemma and using density at the endpoints. [Uniform displacement](MandelbrotArea/PlaneExteriorUniform.lean) follows from the expansion at infinity and compactness. Reversing the base gives its inverse.

There is a short test for the exact sets. If $x\in\overline U$ and $F_a x\in\overline U$, then $x$ belongs to the closure of the source since $F_a^{-1}V$ is open. Hence $x\in U$ by the buffer hypothesis. By joint continuity and compactness of the full filled set, for nearby $c$ every pair $x,H_c x$ on the two full filled sets lies together inside $U$, lies together outside $U$, or has both first returns outside $U$. Applying the test at each return proves equivalence of staying forever. This does not use continuity of the little Julia sets in Hausdorff distance.

The next step is pointwise agreement of the two straightening charts after transport. Equality of the image sets alone does not give this.

## A boundary argument using a single disk estimate

Let $S$ be the transported self-conjugacy of the straightened quadratic. It preserves the full filled set $K$, has bounded displacement and commutes on a neighborhood of $K$. Write $\psi$ for the inverse exterior coordinate on $0<|u|<1$, and $W(u)=\psi^{-1} S\psi(u)$. Then $1/W(u)-1/u$ is bounded, since $\psi(u)-1/u$ is bounded. The quotient $u/W(u)$ extends by $1$ at zero and has a continuous logarithm $L$. Near $|u|=1$, $W(u^2)=W(u)^2$. On that connected annulus $L(u^2)-2L(u)$ is constant with exponential one. Adding this constant to $L$ gives exact doubling there.

Write $D(u)=1-|u|^2$. The ratio $|L(u)|^2/(D(u)D(W(u)))$ at $u$ is bounded above by the same ratio at $u^2$, since $D(u^2)\le 2D(u)$. Iterating to a fixed compact annulus gives a bound throughout the collar. Since $|u-W(u)|\le 2|L(u)|$, the pseudohyperbolic distance between $u$ and $W(u)$ is uniformly less than one. For $x\in K$, $g_x(u)=u(\psi(u)-x)$ is bounded and holomorphic without zeros on the unit disk, taking the value $1$ at zero. Harnack applied to $\log(A/|g_x|)$ gives $g_x(W(u))\to0$ whenever $\psi(u)\to x$. This proves $Sx=x$ on the whole boundary without any assertion on individual external rays.

Lean verifies the [normalized lift](MandelbrotArea/LittleBoundaryLift.lean), [collar estimate](MandelbrotArea/LittleBoundaryGrowth.lean), [nonvanishing test](MandelbrotArea/LittleBoundaryTest.lean), [limit at a boundary point](MandelbrotArea/LittleBoundaryPoint.lean) and [fixes_frontier](MandelbrotArea/LittleBoundaryRigidity.lean). The last theorem only assumes continuity, bounded displacement, preservation of the exterior in the forward direction, and commutation on a neighborhood of $K$.

## Lean result excluding constant disks

[no_constant](MandelbrotArea/LittleBoundaryConstant.lean) excludes a constant straightening on any open disk with the pointwise data [Straight](MandelbrotArea/LittleBoundaryConstant.lean). For the stated buffer and a fixed positive return time these data consist of quadratic-like restrictions, the critical point in each little filled set, a common $w\in M$ and [principal charts](MandelbrotArea/LittleBoundaryAgreement.lean) carrying those sets onto $K_w$. There is no hypothesis of regularity of the charts **in the parameter**.

If any member has an attracting cycle, its critical point approaches a specified phase at multiples of the period, so a periodic point belongs to the interior of the little filled set. Chart conjugacy preserves the multiplier of the repeated return there. All members would then have a cycle of the same multiplier modulus and period dividing the same integer. [The corresponding level has measure zero](MandelbrotArea/LittleBoundaryCycle.lean), including the case of multiplier zero. Neutral cycles are excluded inside $M$ by the neutral boundary theorem. Thus every cycle repels.

Take the global motion $H$ between two sufficiently close members. For their individual straightening charts $h_1,h_2$, the map $S=h_2 H h_1^{-1}$ satisfies the boundary argument above. Since all cycles repel, the first little filled set has empty interior, and so does $K_w$. The charts therefore agree through $H$ on the whole little set. [same_parameter](MandelbrotArea/LittleBoundaryAgreement.lean) applies the single-return rigidity theorem, forcing the parameters to coincide.

[Rim.pullback](MandelbrotArea/LittleBoundaryConstant.lean) removes the no-constant-disk hypothesis of interpolation_pullback for this application. To use it unconditionally one must still produce the individual charts with their principal data and construct the analytic interpolation family with the properties in Interpolates. Neither conclusion follows from the bare interior-only straightening predicate.

## Lean connection to the individual principal construction

The [joint verification](swarm/straightening/README.md) with the public MRMT construction proves [Gluing.realize and Gluing.on_family](swarm/straightening/Connect.lean). There is now a principal chart for every quadratic-like restriction. Its filled-set image is the full set of bounded orbits, and $0$ belongs to the original filled set iff the straightened parameter belongs to $M$. Both connected and disconnected maps are covered. The proof retains the underlying Beltrami solution and exterior dynamics in the [construction](swarm/straightening/Retain.lean.in). Outside the gluing source every step increases the norm in the exterior coordinate by at least one. [The escape lemma](MandelbrotArea/PrincipalSurgeryEscape.lean) rules out a bounded straightened orbit with any such step.

For the actual family of restrictions, these charts exclude a constant open disk with value in $M$. The remaining hypothesis in the inverse-null implication is the construction of an interpolation for a compatible choice of parameter function. Arbitrary pointwise choice supplies no continuity by itself. The external proof has its own replay because the public MRMT source lives in the originating fileset.

## Fixed-plane test for analytic fibers

25 December, 19:54 UTC. This is an informal replacement for the complex-structure extension step in [Douady and Hubbard, II §6](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=26). It was checked in a separate critical review. The proof below still needs formalization. Its input is a locally analytic family of quadratic-like germs, for example the interpolating family above.

**Setup near a connected member.** Write $F_0^\#$ for the exterior gluing of the base member and $D$ for the smaller source. The exterior marking $\Phi$ gives $D=\{|\Phi|<2\}$ and $F_0^\#=\Phi^{-1}((\Phi z)^2)$ off $D$. Near infinity $F_0^\#(z)=z^2$. On a collar of $\partial D$, $F_0$ is unramified. For nearby parameters $\lambda$, take the lift $j_\lambda$ close to the identity satisfying $F_\lambda j_\lambda=F_0$ there. Local uniqueness plus compactness gives this on one collar. Choose a smooth cutoff $\rho$ equal to one on a thinner collar and zero outside the first one. Arrange that $F_0(\partial D)$ is outside the support with a positive margin. Define $J_\lambda(z)=z+\rho(z)(j_\lambda(z)-z)$, equal to the identity elsewhere. This is holomorphic in $\lambda$ at each label, smooth in $z$, and close to the identity in $C^1$. Use $F_\lambda$ inside $D_\lambda=J_\lambda D$, and $J_\lambda F_0^\# J_\lambda^{-1}$ outside. The seam matches, the exterior still escapes and the exterior marking is $\Phi J_\lambda^{-1}$. All maps must be defined on a common buffer containing $\overline D$ and the small movements of this compact set.

Let $h_\lambda$ be the principal gluing solutions. They conjugate these global maps to $Q_{\chi(\lambda)}$. Since the maps agree with squaring at infinity, the translation used to center the resulting monic polynomial is zero, by comparing terms linear in $z$. The conjugacies have expansion $z+O(1/z)$.

**Fixed parameter plane for the Beltrami equation.** Put the coefficient of $J_\lambda$ on the exterior of $D$. Pull it back by the *fixed* map $F_0$ to its first exit, and set it to zero on $K_0$. It is compactly supported, uniformly bounded by a constant less than one and holomorphic in $\lambda$ for almost every fixed label. The moving-parameter derivative of a conjugate is avoided here. The denominator and numerator are the two derivatives of $J_\lambda$ in the dynamical coordinate, both holomorphic in $\lambda$. The only pullback factor involving complex conjugation is independent of $\lambda$. The MRMT3 theorem on holomorphic dependence, restricted to lines then combined with joint holomorphy, gives principal solutions $B_\lambda$ varying holomorphically at every fixed label.

For $w=\chi(0)$, the following system consists of holomorphic equations in the parameter, one per fixed label. It is enough to shrink the parameter domain so $B_\lambda(\overline D)$ stays in the common buffer.
$$
 B_\lambda(z)=J_\lambda(z)\quad(z\notin D),\qquad
 B_\lambda(F_0 z)=F_\lambda(B_\lambda z)\quad(z\in D).
$$
We claim its solution set is precisely the fiber over $w$. The Lean predicate CutAt allows an arbitrary collection of local equations.

* In the fiber, $Y=h_\lambda^{-1}h_0$ is a conjugacy. It is the identity near infinity by normalized Böttcher uniqueness. Hence $Y=J_\lambda$ off $D$. Indeed their coincidence set there is closed and relatively open. From an equality point iterate to the far exterior, then use the unique nearby inverse of the iterate along the escaping orbit. No critical point is on that orbit. The connected exterior propagates equality. The coefficient of $Y$ is the prescribed pullback off $K_0$ by the chain rule, since $Y$ now maps $D$ onto $D_\lambda$. On $K_0$ it is zero by the two principal charts and null transfer for their inverses. Uniqueness of normalized solutions gives $Y=B_\lambda$.
* Conversely the equations give a conjugacy of the global maps, since $B_\lambda(D)=D_\lambda$. Thus $h_\lambda B_\lambda h_0^{-1}$ conjugates the quadratics. It is conformal almost everywhere on the filled set by the zero coefficients, and holomorphic on the escaping basin by pulling back from infinity. The source is connected, so no critical point escapes. The conjugacy is globally conformal and normalized at infinity, hence the parameters agree.

The analytic-fiber test avoids finding coordinates on a varying complex manifold. Its hard analytic inputs are the local construction with a common buffer, uniqueness and the chain rule for the principal solutions, and a comparison of different exterior gluings on the connected locus.

### Continuity and the interior

Use uniform compactness of the normalized quasiconformal gluings and their inverses. At a boundary point of the connectedness locus, first take a sequence of disconnected parameters. Any subsequential limit conjugates the base gluing to $Q_v$, with $v\in M$ by boundedness and $v\in\partial M$ by approximation from outside. Its comparison with $h_0$ is a quasiconformal conjugacy of two quadratics, conformal near infinity. Scaling its invariant Beltrami coefficient over a disk of radius greater than one gives a holomorphic disk of conjugate quadratics in $M$. Their labels are holomorphic, for instance by evaluating the critical value in the normalized charts. This disk passes through $v$ at an interior time, hence is constant by openness. Thus $w=v$ lies on the boundary and every other subsequential limit agrees by the same argument through $w$. The reasoning applies at any $w\in\partial M$ once the limit conjugacies exist. No area continuity of the filled sets is being assumed.

For $w$ attracting, the persisting cycle and its multiplier give the label by the inverse multiplier coordinate. At nonattracting interior $w$, all cycles repel by the boundary theorems for neutral cycles and the attracting locus. The Julia set has empty interior in the sense $K_w=J_w$. At an interior connectedness parameter, lift the horizontal motion $J_\lambda$ through escaping orbits, using that the critical point never escapes. Density and the lambda lemma give a motion $H_\lambda$ on the full plane, equal to the identity near infinity. Onto-ness follows, for instance, by degree on a large circle. The normalized quadratic conjugacy $h_\lambda H_\lambda h_0^{-1}$ is conformal on the exterior. On $K_w$ its coefficient is the coefficient of $H_\lambda$ transported by the fixed chart $h_0$, since the other charts are conformal almost everywhere there.

For a one-dimensional parameter slice, take the ratio of the increments of $H_\lambda$ along $ir$ and $r$. It is holomorphic in the parameter and locally uniformly bounded by the Schottky triple estimate. For almost every base point in the plane it converges on a countable dense set of parameters, by real differentiability and nonsingularity there. Normal families give a holomorphic limit $R$ for all parameters. The coefficient $(i-R)/(i+R)$ then agrees almost everywhere at each parameter with the Beltrami coefficient, and its norm is bounded strictly below one on a smaller parameter disk by the motion distortion estimates. Holomorphic dependence of principal solutions yields holomorphic dependence of the quadratic label. For continuity in several variables the same bounds apply on disks along arbitrary lines through the base.

**Remaining issues.** The joint family must be built, including the transfer between the chosen exterior surgeries in overlapping charts. The fixed-label test is local, and the statement Interpolates asks for a single continuous extension on a parameter product. Piecewise choices outside the connected locus need not agree there. That gluing issue, analytic dependence, and center accumulation still need proofs. None of this establishes the infinite-return estimate or evaluates the area.

### Avoiding compatibility of the extensions off the connected locus

A local cover suffices for the interpolation. Fix the common mark $w$ and a null target $T\subset M$. For each horizontal parameter $s$ consider only a germ at the transverse point $t=0$, recording which points are connected and their labels. Each point $s$ is in a disk $U$ admitting an Axis on $U\times V$ representing these germs at every $s'\in U$. The transverse radii of agreement may depend on $s'$. Different extensions off the selected loci can disagree. The endpoint germs are the translated original and quadratic families.

Call a germ good if it is locally injective over $M$ and its local preimage of $T$ is null. These two properties are independent of the representative. In any chart containing a good parameter, local injectivity at that parameter forces degree one since $w$ accumulates other labels in $M$. The existing analytic-sheet result propagates degree one to every parameter with an isolating bidisk, and the exceptional set is locally discrete. The existing transfer theorem propagates nullity to all these parameters, so good parameters are dense in the chart. Moreover, if a different parameter in that chart has local injectivity, it too has degree one and receives nullity.

The closure of the good set is thus relatively open as well as relatively closed along the connected horizontal path. It contains the quadratic end. Consequently it contains the other end, where local injectivity suffices for nullity by a final chart. The previous punctured-neighborhood argument at each original parameter discards only a discrete set, using just one representative there. This eliminates the entire global tubing compatibility requirement off the connected locus.

## Lean result for a cover by local charts

[Overlap.Chain.transfer](MandelbrotArea/TransverseCoverChain.lean) implements the argument with a preconnected set of horizontal parameters. In [Overlap.principal_pullback](MandelbrotArea/TransverseCoverCovered.lean) the pointwise charts on the original family and a local cover by interpolation charts imply the required inverse-null property. It also handles an isolated mark in an arbitrary target set. No choice of a common transverse radius is needed, even on overlaps. The constructions of these open local charts and their agreement on the selected locus are outstanding.

## Comparing two surgeries on the same filled set

25 December, 20:09 UTC. The following argument for the connected case was independently reviewed. It gives a direct way to verify the uniqueness conclusion of [Douady and Hubbard I §5](https://pi.math.cornell.edu/~hubbard/PolyLikeMaps.pdf#page=16) using the square-integral estimates already available here. It addresses the agreement part of the local cover. Equality of the actual filled sets has to be checked separately when shrinking a restriction.

Suppose $h_i$ are principal charts of the same map near the same filled set, with labels $a,b\in M$. Let $H=h_2h_1^{-1}$ and $K_a,K_b$ be the bounded-orbit sets. Then $H$ has bounded displacement, conjugates near $K_a$, is conformal almost everywhere there and has the following distortion bound. For each $L\ge1$ there is an $A$ such that $|x-y|\le L|x-z|$ implies $|Hx-Hy|\le A|Hx-Hz|$. This follows by applying the Schottky estimate for each of the two motions successively. It also bounds $|Hx-Hy|^2$ by a constant times the area of the image of the closed disk of center $x$ and radius $|x-y|$, via the inverse inclusion of a round disk.

Write $u$ for the inverse Böttcher coordinate of $z$ outside $K_a$ with values in the punctured disk, and $W$ for the coordinate of $Hz$ outside $K_b$. The existing logarithm argument, with different source and target parameters, bounds the pseudohyperbolic separation of $u,W$ by some $C<1$ near the rim. Set $G=H$ on $K_a$ and $Gz=\psi_b(u)$ elsewhere with $\psi_b$ the exterior parametrization. Then
$$
 |Gz-Hz|\le B|Hz-Hk|\qquad(k\in K_a).
$$
Indeed take $C<\lambda<1$ and work close enough to the rim that $|W|>\lambda$. Compose $\psi_b$ with the disk involution interchanging 0 and $W$, on the disk of radius $\lambda$. This univalent function omits $Hk$ and takes 0 to $Hz$. Apply the quarter theorem and the growth theorem at relative radius at most $C/\lambda$. Away from the rim, both maps have bounded displacement and $Hz$ stays a positive distance from $K_b$ by compactness and properness. The estimate proves continuity at every point of $K_a$ and gives a plane homeomorphism by bounded displacement and bijectivity.

Let $r=|x-y|>0$. When the disk of radius $2r$ at $x$ meets $K_a$, use its mark $k$ above and the distortion bound for $H$ at ratios 2 and 3. This bounds $|Gx-Gy|$ by a uniform multiple of $|Hx-Hy|$. Otherwise $G$ is univalent on this double disk. Growth and the quarter theorem bound $|Gx-Gy|^2$ by $256/\pi$ times the area of the image of the radius-$r$ disk. The sum of the two image measures therefore gives a square bound for $G$. It follows that $G$ is differentiable over the reals almost everywhere and has the same real derivative as $H$ almost everywhere on $K_a$ by density. It is holomorphic on the complement. The moving-disk proof of rigidity now shows $G$ is a translation. The quadratic conjugacy equation implies $a=b$.

## Lean uniqueness theorem

[Bridge.compare_charts](MandelbrotArea/HybridUniqueUnique.lean) proves the comparison when the two maps agree up to a local conjugacy by a change of coordinates with the stated geometric and almost-everywhere properties. This also covers different principal choices on the same filled set. [Bridge.straight and Bridge.ordinary](MandelbrotArea/HybridUniqueUnique.lean) give single-valuedness at the original isolated return and the precise quadratic endpoint. There is no assumption about area or local connectivity of either Julia set.

The proof compares [two exterior coordinates](MandelbrotArea/HybridUniqueRim.lean), derives [the relative bound](MandelbrotArea/HybridUniqueBound.lean), constructs [the global map](MandelbrotArea/HybridUniqueGlue.lean), then proves [the square estimate](MandelbrotArea/HybridUniqueEnergy.lean) and [rigidity](MandelbrotArea/HybridUniqueRigid.lean). This proves the label agreement required on overlaps once both choices have been shown to represent the same local dynamics with the same filled set. Family continuity, analytic fibers and construction of the interpolation charts are still needed.

## A short center-accumulation argument via a continuous square root

25 December, 20:20 UTC. Here is the precise version of the center argument for a disk of quadratic-like maps $F_t:U_t\to V_t$ in chart coordinates. Assume uniform boundedness of the sources, openness of the total source, joint analyticity there and a principal chart for each member. On a disk with no critical periodic point in the restriction, move the finite preimages of zero. For each analytic moving target at the preceding depth the two preimages are distinct, since hitting the critical value would give a center. Both preimages vary analytically locally by the implicit-function theorem and remain inside the source by openness. Their sum and squared difference are thus globally holomorphic. The latter is nowhere zero, so an analytic square root labels the sheets over the entire disk. This avoids any auxiliary trivialization of the family. Distinct labels at the same depth never collide. Different depths cannot meet without a center.

At a connected member with label $a$, use its chart to identify the critical tree with the preimages of zero for $Q_a$. Every preimage is in the filled set by complete invariance and every polynomial preimage is represented. The Julia boundary $J_a$ lies in the closure of every tail of this tree. Otherwise on a ball meeting $J_a$ the sufficiently late iterates omit 0 and $a\ne0$, and Schottky's estimate from the bounded point there gives a uniform bound on a smaller ball. The boundary is connected, as seen by taking closures of images of nested exterior annuli. It contains two points $x,-x$ with $x\ne0$, for instance by maximizing modulus. Both have the same forward image.

The motion of the tree extends to its closure by the bounded lambda lemma. At every other member its images of limit points of arbitrarily deep preimages belong to the filled set. One extra step of survival puts them in the preceding compact pullback. The equality of the forward images of the two marks persists, using sequences approaching each mark and continuity of the extended motion on the common parent labels.

In the target chart of label $b$, the moved boundary is therefore a connected subset of $K_b$ on which $Q_b$ is not injective. If $b\notin M$, then $b\notin K_b$ and $K_b$ is compact and full. The [continuous square root lemma](MandelbrotArea/SolidRoots.lean) supplies a branch $s(z)^2=z-b$ on $K_b$. The sign in $y=\pm s(Q_b y)$ is constant on every connected subset of $K_b$, contradicting the two distinct preimages. This replaces any need for a general theorem on Cantor Julia sets. Thus a disk with both a connected and a disconnected member contains a center.

## Lean result for disks of returns

For an analytic [panel](MandelbrotArea/CenterDiskBranch.lean), the formal proof uses local inverse branches, a motion of the critical preimages, and the [two marked points](MandelbrotArea/CenterDiskCollision.lean). The [accumulation result](MandelbrotArea/CenterDiskAccumulation.lean) uses no assumption on continuity of the chosen straightening labels. At the [original return](MandelbrotArea/CenterDiskReturn.lean) we get actual nearby quadratic centers, with the critical orbit staying in the little filled set at return times, whose straightening labels are also centers.

The [joint replay](swarm/straightening/README.md) with Curious Orbit's principal solutions removes the hypotheses of chart existence. In [Connect.lean](swarm/straightening/Connect.lean), `panel_centers` requires only the analytic panel and the crossing of the connectedness locus. In `on_disk` the original restrictions give canonical labels on the connected locus and simultaneous center accumulation at its relative boundary. The chart conclusion `Principal.hybrid_fields` uses precisely the bounded-orbit image and conjugacy on a neighborhood inside the given source. For null transfer the same theorem `on_disk` still needs `Overlap.Covered`. Proving the existence of these local interpolation patches remains the main issue.

## Keeping the exact filled set when charts change

The interpolation only needs agreement at the level of germs. Here is a Lean proof that the overlap and the endpoint identifications themselves cost no regularity of the straightening.

Let $U$ be a fixed open buffer with compact closure. Require joint continuity of $F_t(z)$ along $t=0$, $z\in\overline U$, and assume $z,F_0(z)\in\overline U$ implies $z\in U$. [The limit proof](MandelbrotArea/CollarGermBuffer.lean) shows that an accumulation point of nearby filled sets has all its iterates in $\overline U$ and thus in $U$. The same argument with an open condition in the product space lets us move into another buffer on which the maps agree. Applied both ways it gives [equality of the filled sets](MandelbrotArea/CollarGermAgree.lean), including at disconnected parameters. Principal comparison then gives equality of labels whenever the critical point survives.

[Collar.same](MandelbrotArea/CollarGermMark.lean) proves the germ relation required by the local cover. [Collar.first](MandelbrotArea/CollarGermReturn.lean) matches the original return and its selected parameters. [Collar.last](MandelbrotArea/CollarGermQuadratic.lean) gives exactly $w+t$ on the connected locus of the opposite end. It uses the radius-three buffer and uniqueness against the ordinary quadratic. These statements allow different principal choices and leave the maps outside the selected germs unrestricted.

There is also an [actual smaller restriction](MandelbrotArea/CollarGermInner.lean) at every connected base member, with the closure of its target in any prescribed open neighborhood of its filled set. Use $U_0=U$, $U_{j+1}=U_j\cap F_0^{-1}(U_j)$ and keep the same iterate. [The disk charts](MandelbrotArea/CollarGermPull.lean) come from factoring through the old target chart and lifting a square root. The filled sets are unchanged. The decreasing compact closures have intersection the original filled set, proving the neighborhood assertion.

It remains to produce the moving family on local buffers and prove regularity in the respective charts. These restriction and overlap arguments do not assume a global tubing.

## Constructing the central family of the interpolation

The [joint Lean replay](swarm/straightening/README.md) now constructs the central family through the prescribed return. For a connected restriction and any principal straightening label $w$, [Gluing.marked](swarm/straightening/Deform.lean) produces a family of plane homeomorphisms $H_s$, for $|s|<r$ with $r>1$, holomorphic in $s$ at each fixed point. They fix zero and $H_0$ is the identity. The maps $H_s f H_s^{-1}$ are holomorphic on the moving neighborhood $H_s S$. At $s=1$ the map equals $z^2+w$ there. One inner restriction $X\Subset Y$ works for the entire central family after transport by $H_s$. Every transported return has filled set $H_s K$ and principal label $w$. The [deformation statement](MandelbrotArea/UniformizePath.lean) is also available separately from the external proof.

The proof uses the retained invariant coefficient $\mu$. For $r>1$ small enough the family $s\mu$ has a common bound below one, preserves the local invariance equation and is zero on $K$. The external local Stoilow conjugacy theorem gives holomorphy on each moved neighborhood. The external Ahlfors–Bers theorem gives analytic dependence at each fixed label. Translation to fix zero recovers the chosen construction exactly at time one. [The comparison proof](MandelbrotArea/UniformizeAxis.lean) identifies labels with the original principal choice even if that choice came from a different construction.

### Why the moved restrictions still have disk coordinates

The definition requires *holomorphic* disk charts that reduce the map to a square. A homeomorphic image of the source comes with topological coordinates. Here is how the Lean proof obtains the required charts.

* [Riemann mapping](MandelbrotArea/UniformizeRiemann.lean) for the bounded simply connected source uses a two-point extremum. Among injective holomorphic maps to the disk taking the first point to zero, maximize the norm at a second point. [A bounded limit](MandelbrotArea/UniformizeOptimal.lean) attains the maximum. The [separation argument](MandelbrotArea/UniformizeSeparation.lean) applies a zero-free root estimate to the differences from a prospective collision. If the image omits a point, send it to zero, take a square root and recenter. The identity $\rho(u^2,v^2)=\rho(u,v)\rho(u,-v)$ for pseudohyperbolic distance [strictly improves](MandelbrotArea/UniformizePair.lean) the extremum, a contradiction.
* In this source coordinate, the homeomorphic images of the original pairs define a continuous involution preserving the transported holomorphic map. [Local inversion](MandelbrotArea/UniformizeDeck.lean) makes it analytic away from zero and continuity removes the singularity. By [Schwarz equality](MandelbrotArea/UniformizeFlip.lean) it is negation. The transported function [descends through squaring](MandelbrotArea/UniformizeDescend.lean), giving an injective holomorphic target coordinate.
* [Transport](MandelbrotArea/UniformizeTransport.lean) now gives every field of the quadratic-like restriction including compact containment, properness and the image of the full filled set.

The remaining family steps include holomorphy with the dynamical coordinate held fixed, persistence under the transverse perturbation and the local analytic-fiber and continuity arguments. This theorem constructs the axis of the proposed two-variable family. It does not yet give null transfer.

## Joint holomorphy and the transverse perturbation

For a fixed return $F=Q_c^{n+1}$ define $F_s=H_sFH_s^{-1}$. Use the actual open subset of the parameter and dynamical planes given by $|s|<r$ and $H_s^{-1}(z)\in S$. The [joint holomorphy proof](MandelbrotArea/MovingGermTube.lean) works on this open set, where the base conjugacy is available. For all $t\in\mathbb C$ put
$$
 G(s,t,z)=F_s(z)+(1-s)\left(Q_{c+t}^{n+1}(z)-Q_c^{n+1}(z)\right)+st.
$$
[Lean verifies the formula](MandelbrotArea/MovingGermBlend.lean) and the three-variable analyticity. At $t=0$ it gives the central family. At $s=0$ it gives exactly the original return family and at $s=1$ it is $Q_{w+t}$ on $H_1 S$. The [critical point](MandelbrotArea/MovingGermCritical.lean) stays at zero throughout.

The proof uses [joint continuity in both directions](MandelbrotArea/MovingGermJoint.lean) by a single local bound on the distortion of triples. Joint continuity of $F_s(z)$ and its holomorphy in $z$ yield [joint continuity of its vertical derivative](MandelbrotArea/MovingGermVertical.lean) by locally uniform convergence. At $(a,x)$ take $u=H_a^{-1}(x)$. Put $A(s)=H_s(u)$, $B(s)=H_s(Fu)$ and $D=F_a'(x)$. The [moving increment estimate](MandelbrotArea/MovingGermTangent.lean) gives
$$
 F_s(y)=B(s)+D(y-A(s))+o(|y-A(s)|).
$$
Since $A,B$ are analytic, this gives the joint derivative. [The general graph criterion](MandelbrotArea/MovingGermGraph.lean) only requires one such choice of $A,B$ through each point. The passage from differentiability to analyticity in two variables uses Ray's Osgood theorem.

### Persistence plan

What is left for the existence of quadratic-like restrictions is a local stability assertion at each $(s,0)$. In source and target disk coordinates $\phi,\psi$ from the central member, $u_p=\psi^{-1}G_p\phi$ is close to $z^2$ on any fixed smaller closed disk. Here $p$ ranges near the marked parameter, the critical point stays at zero and $u_p(0)=a_p$ can move. Take $r<R<R'<1$ so that $\psi(\{|z|<r^2\})$ already contains the closure of the original source. Divide $u_p-a_p$ by $z^2$, using two analytic divided differences. The quotient tends uniformly to one on the required disk by Schwarz estimates. Then
$$
 L_p(z)=z\sqrt{(u_p(z)-a_p)/z^2},\qquad u_p(z)=a_p+L_p(z)^2
$$
is close to the identity on the radius-$R'$ disk. It is injective on the radius-$R$ disk by the derivative bound. Its image contains the closed radius-$r$ disk by the index of the linear map on the outer circle. Hence the preimage of the target $\psi(a_p+\{|z|<r^2\})$ in the fixed buffer $\phi(\{|z|<R\})$ has exactly the required disk coordinates. Compact containment and openness in the total space use the margins. The remaining tasks include establishing this stability and the local regularity results for straightening.

## A common target for all nearby parameters

[Folding.persistence](MandelbrotArea/PerturbSquareFamily.lean) establishes stability and strengthens the preceding plan. Suppose $F_s:U\to V$ is quadratic-like and $0\in K(F_s,U)$. Near $\{s\}\times U$, suppose the family is continuous, holomorphic along the dynamical variable, and has $F_t'(0)=0$ for nearby parameters. The parameter space may be any topological space. Then a single open $W$ satisfies
$$
 K(F_s,U)\subset W\Subset U,\qquad J_t=W\cap F_t^{-1}U\Subset W,\qquad F_t:J_t\to U\ \text{quadratic-like}
$$
throughout a neighborhood of $s$. Both $W$ and $U$ are fixed. Joint continuity and dynamical analyticity hold on the closure of $W$ there.

The [square coordinate](MandelbrotArea/PerturbSquareRoot.lean) is constructed by dividing twice with Schwarz estimates and inverting the square near one. The [index and derivative estimates](MandelbrotArea/PerturbSquareCover.lean) give coverage and injectivity. Thus the [whole preimage in the buffer](MandelbrotArea/PerturbSquareStability.lean) is one disk in these coordinates, separated from the outer circle. [Properness and the degree-two chart](MandelbrotArea/PerturbSquareRestore.lean) follow in the original plane.

To obtain a common target, choose the margins so that the auxiliary moving target contains $\overline U$. The old source disk $U$ contains the new critical value since $F_s(0)\in U$. It also contains the whole new buffer. [Pull back that fixed disk](MandelbrotArea/CollarGermPull.lean) through the auxiliary cover using a lifted square root. The auxiliary target drops out of the preimage formula. At the center, $F_s(K)\subset U$ and the original square relation imply $K\subset W$.

The next step is to apply the theorem along the analytic interpolation and compare the marked sets on overlaps. Continuity, analytic fibers and interior analyticity of the straightening labels are still needed.

## From local regularity to the fixed-target null assertion

[Corridor.track](MandelbrotArea/CommonDiskTrack.lean) now supplies actual neighborhoods of the marked axis. The two compact inclusions
$$
 H_sK\subset W,\qquad \overline W\subset H_s X
$$
persist by joint continuity of the motion and of its inverse. The first inclusion keeps all of $K$ and the second rules out additional invariant sets. Hence the filled set of the new return at $(s,0)$ is exactly $H_sK$ on each neighborhood. Its principal label is the same $w$.

Here is the precise missing analytic input [Corridor.Regularity](MandelbrotArea/CommonDiskLabel.lean). Take any [Region](MandelbrotArea/CommonDiskFamily.lean) in two complex parameters $p=(s,t)$. It has a fixed buffer $W$ and fixed target $T$, a jointly holomorphic return $P_p$ on a neighborhood of the closed buffer, and a quadratic-like restriction $W\cap P_p^{-1}T\to T$ with source compactly contained in $W$. At a connected member $(a,0)$, one needs principal labels $J(s,t)$ on a smaller open bidisk with three properties.

1. The labels vary continuously on the bidisk.
2. For every label in $M$, its fiber is locally cut out by holomorphic equations.
3. On the interior of the connectedness locus of each vertical disk the label is holomorphic in $t$.

There is no assumption of transversality. For a boundary point on a vertical slice the [center accumulation result](MandelbrotArea/CenterDiskAccumulation.lean) supplies the missing alternative in the degree argument. [Germ agreement](MandelbrotArea/CommonDiskChain.lean) compares independent local choices and [the two ends](MandelbrotArea/CommonDiskEnd.lean) are identified in the given coordinates.

The joint proof [Gluing.regular_disk](swarm/straightening/Regular.lean) uses this regularity hypothesis and the public MRMT input to obtain principal charts on the given domains and the desired null pullback on the *whole* input disk. Its hypothesis is still open here. The earlier informal fixed-plane argument describes how to try to prove it.

## A holomorphic variation of the gluing seam

[Seam.prepare](MandelbrotArea/SeamLiftPrepare.lean) and [Gluing.moving_frames](swarm/straightening/Round.lean) construct the varying annulus needed by the fixed-plane argument. In a two-parameter region let $U_p=W\cap P_p^{-1}T$. Use the original annulus diffeomorphism at a connected member $p$. Its inner disk $S$ and exterior coordinate $\Phi$ satisfy
$$
 K_p\subset S\Subset U_p,\qquad \Phi(S)=D_2,\qquad
 \Phi(P_pz)=(\Phi z)^2\quad(z\in\partial S),\qquad
 \Phi(\overline{U_p})\subset D_4.
$$
The last inclusion permits a cutoff supported inside $U_p$ and disjoint from every boundary image. It also avoids a fixed open core containing $K_p$.

For $t$ close to $p$, select a [nearest preimage](MandelbrotArea/SeamLiftNearest.lean) of $P_p(z)$ under $P_t$ in the closed buffer. On the regular collar this agrees locally with the unique holomorphic inverse through $(p,z)$ by the triangle inequality. The resulting choice therefore patches around the entire seam. Multiply the displacement by the smooth cutoff and add it to the identity, obtaining $J_t$. Its displacement is small in the uniform $C^1$ norm. It is a global $C^2$ diffeomorphism, and at each fixed dynamical point both its value and its real derivative applied to any fixed vector are holomorphic in $t$.

By [compact containment](MandelbrotArea/SeamLiftGuard.lean), $J_tS$ lies in $U_t$ and contains the entire nearby filled set. The [transported marking](MandelbrotArea/SeamLiftFrame.lean) $\Phi J_t^{-1}$ gives the square relation on its boundary, even if the critical point escapes. The next step is to solve the Beltrami equations for this specific family and identify their labels.

## Normalizing the prescribed exterior

[Gluing.solve_frame](swarm/straightening/Solve.lean) solves the Beltrami equation for the supplied marking $\Phi$. The coefficient agrees with that of $\Phi$ outside $S$, pulls back by $f$ inside $S$ and vanishes on the filled set. The [global map](MandelbrotArea/MarkedPlaneExtension.lean) agrees with $f$ on $S$ and with $\Phi^{-1}((\Phi z)^2)$ off $S$. The two formulas agree on the boundary. The principal solution $H$ satisfies $H(z)-z\to0$ at infinity. The MRMT conjugation theorem makes the conjugated map $g$ entire.

For the [normalization](MandelbrotArea/MarkedPlaneEntire.lean), $g(H z)=H(z^2)$ holds near infinity. Thus $(g(w)-w^2-g(0))/w$ is entire after removing the singularity at zero and tends to zero at infinity by writing $w=H z$. Liouville gives $g(w)=w^2+g(0)$. The two preimages in the original degree-two chart map to opposite points. Taking them to the critical point gives [the pinning identity](MandelbrotArea/MarkedPlanePin.lean) $H(0)=0$. This identifies $g(0)=H(f(0))$.

The resulting [model](MandelbrotArea/MarkedPlaneModel.lean) records both the hybrid chart and the global conjugacy with its normalization. This establishes existence with the chosen exterior for each parameter. Common bounds, regularity of the parameter labels and identification of the fibers are separate steps.

## Two different Beltrami equations

[Gluing.markings](swarm/straightening/Fixed.lean) makes the estimates uniform over an open neighborhood. For smooth frames $X,Y$ write $a_X=\partial X$ and $b_X=\bar\partial X$. The chain rule gives
$$
 \mu_{XY^{-1}}(Yz)=\frac{a_Yb_X-b_Ya_X}{\overline{a_Y}a_X-\overline{b_Y}b_X}.
$$
The denominator is the product of the positive Jacobian of $Y$ with the nonzero holomorphic derivative component of $XY^{-1}$ at $Yz$. Joint continuity of the derivatives and a common compact support give a common bound below one, first for $X=\Phi$, $Y=J_t$ and then for $X=J_t$, $Y=J_q$ locally at each $q$. The first pair gives uniformly controlled normalized global straightenings $H_t$. The second pair has the extra feature that the conjugates in the quotient are independent of $t$.

For this second equation fix $q$ and its gluing disk $S_q=J_q S$. Put the coefficient of $J_t J_q^{-1}$ off $S_q$, pull back by the *fixed* first exit of $P_q$ on $S_q$, and set it to zero on the filled set. It is holomorphic in $t$ at every spatial point, including those on the boundaries of the exit levels. [Gluing.fixed_plane](swarm/straightening/Fixed.lean) applies Ahlfors–Bers on the coordinate lines and [Hartogs](MandelbrotArea/FixedMotionJet.lean) to obtain normalized auxiliary solutions $L_t$, holomorphic at each fixed label, with $L_q=\mathrm{id}$. The next problem is to compare $L_t$ with $H_t^{-1}H_q$ on an equal-label fiber. No holomorphic dependence for $H_t$ on the whole parameter neighborhood is asserted.

## Comparing normalized solutions at almost every point

The auxiliary solution and the comparison of straightening charts arise from different constructions. [Spatial.identify](MandelbrotArea/WeakSpatialIdentify.lean) identifies the holomorphic derivative component of a continuous function $F$ with its locally integrable weak derivative $g$ at almost every real differentiability point. Subtract its affine tangent, test on a disk of radius $r$ with a smooth cutoff equal to one on the concentric half disk, and use the derivative bound $C/r$. If the tangent error is bounded by $\varepsilon r$ on this disk, [the estimate](MandelbrotArea/WeakSpatialScale.lean) is
$$
 \tfrac14|\partial F(x)-g(x)|\le C\varepsilon+
 \frac{1}{\pi r^2}\int_{D(x,r)} |g(z)-g(x)|\,dA(z).
$$
Lebesgue differentiation suffices. This avoids a continuous differentiability hypothesis on the Cauchy integral.

[The joint proof](swarm/straightening/Spatial.lean) applies the result to the Beurling transform and uses the circle-moment calculation for the other component. The principal solution therefore satisfies the classical Beltrami equation almost everywhere. Two maps with the same coefficient have a complex-differentiable comparison almost everywhere, by the chain rule for the inverse at points where both real derivatives exist and null sets pull back. If the second map satisfies the geometric, bounded-displacement and null-pullback conditions of a change of charts, the square integral estimate forces the comparison to be a translation. Decay of both displacements at infinity makes the translation zero. The outstanding fiber step is to recover this coefficient for the comparison of two actual straightening charts with the same label.

## The fixed-plane fiber test is now proved

[Gluing.analytic_fibers](swarm/straightening/Fiber.lean) proves the equations field of [Corridor.Labels](MandelbrotArea/CommonDiskLabel.lean) for the same family of marked normalized straightenings constructed above. No continuity hypothesis on the label is used. For each nearby $q$ with $\chi(q)\in M$ and for $t$ close to $q$, put $A_t=J_t J_q^{-1}$ and let $L_t$ be the auxiliary solution on the fixed $q$ plane. [Gluing.fit_iff](swarm/straightening/Fiber.lean) gives
$$
 \chi(t)=\chi(q)\quad\Longleftrightarrow\quad
 \begin{cases}
 L_t(z)=A_t(z) & z\notin S_q,\\
 L_t(P_q z)=P_t(L_t z) & z\in S_q .
 \end{cases}
$$
For necessity, write both global straightening maps in their round exterior coordinates. Their values $u,v$ tend to the identity and intertwine squaring with the same quadratic. The difference satisfies $|u(z^2)-v(z^2)|=|u(z)-v(z)|\,|u(z)+v(z)|$, with the last factor at least one near infinity. [Backward induction](MandelbrotArea/ExteriorSquareFar.lean) gives equality there. Equality of squares propagates down each [closed ray](MandelbrotArea/ExteriorSquareRay.lean), since the two continuous branches never vanish and agree far out. Thus $Y=H_t^{-1}H_q$ agrees with $A_t$ on the exterior. It intertwines the returns inside. Its differential has the prescribed coefficient there by the chain rule and [induction over exit levels](MandelbrotArea/ExteriorSquarePull.lean), with exceptional null sets pulled back by regular local inverses. On the nonescaping set $Y$ is conformal almost everywhere by the two principal charts. Normalized uniqueness gives $Y=L_t$.

Conversely, [Fits.equal](MandelbrotArea/ExteriorSquareTest.lean) proves that the equations carry the gluing disk and the filled set onto their counterparts. The degree-two local form pins the critical point and the hybrid comparison gives equality of labels. Finally [uniform distortion on complex lines](MandelbrotArea/ExteriorSquareJoint.lean) keeps all of the moving inner disk in the common buffer. A failed equation is therefore a [holomorphic separator](MandelbrotArea/ExteriorSquareCut.lean) on one fixed bidisk, exactly as required by CutAt.

The remaining conditions here are continuity of the label and analyticity on vertical disks inside the connected locus. This result concerns the finite-renormalization reduction. It supplies neither a covering theorem for infinite renormalization nor an evaluation of the area.

## A fixed-label theorem for the boundary and the escape locus

[Gluing.rigid_change](swarm/straightening/Rigid.lean) treats a homeomorphism $G$ conjugating $Q_a$ to $Q_b$ on the plane, with $G(z)-z\to0$ at infinity. It requires the geometric control [Change](MandelbrotArea/HybridUniqueRigid.lean), a nonzero holomorphic derivative component almost everywhere, a uniform bound below one for the dilatation, and conformality near infinity. If either $a$ or $b$ is outside $\operatorname{int} M$, then $a=b$. There is no assumption about the measure of a Julia set.

Here are the analytic details that make this applicable to limits. For an injective holomorphic motion of the plane based at the identity, take the ratio of the increments in the directions $i$ and $1$ with the same step. A fixed ultrafilter as the step tends to zero gives an [analytic ratio](MandelbrotArea/PlaneCoefficientMotion.lean) in the motion parameter. Almost everywhere in the plane it stays in the [upper half-plane](MandelbrotArea/PlaneCoefficientSide.lean) throughout the parameter disk. The proof uses nondegenerate differentials at countably many dense times and a uniform lower bound on the absolute imaginary part on compact subdisks. Thus the [Cayley transform](MandelbrotArea/PlaneCoefficientEquation.lean) is a single holomorphic representative of the complex dilatation. The [chain rule for two such motions](MandelbrotArea/PlaneCoefficientTransfer.lean) yields the required nondegeneracy and strict bound for a change of charts.

The a.e. chain rule in the conjugacy gives
$\mu_G(Q_a z)\overline{Q_a'(z)}=\mu_G(z)Q_a'(z)$.
Integrate $s\mu_G$ on a disk of radius greater than one in principal normalization. Each solution $L_s$ conjugates $Q_a$ to an entire map. The normalization at infinity forces a monic centered quadratic, and the unique critical point gives $L_s(0)=0$. Its parameter is $L_s(a)$, holomorphic in $s$. Normalized uniqueness identifies $L_1=G$.

The extra step for the escape locus is [critical orbit comparison](MandelbrotArea/PlaneCoefficientEscape.lean). Write $p(c)$ for the reciprocal parameter potential, equal to one on $M$. If $p(a)<p(c)$, the orbit $x_n=Q_a^n(a)$ escapes, with $p(a)^{2^n}|x_n|\to1$. Bounded displacement of the conjugacy gives the same limit with $y_n=Q_c^n(c)$ in place of $x_n$. But $y_n$ also escapes, and multiplying $p(c)^{2^n}|y_n|\to1$ by $(p(a)/p(c))^{2^n}\to0$ contradicts this. Therefore all parameters $L_s(a)$ have the same potential. Outside $M$ the level has empty interior by injectivity of the Böttcher coordinate. On $M$ an open image misses its boundary. [Open mapping and analytic continuation](MandelbrotArea/PlaneCoefficientLevel.lean) now give the result.

This supplies the uniqueness step for limiting charts. Compactness of the normalized family, passage to the limiting conjugacy, and regularity inside the connected locus still need to be proved.

## Continuity at boundary and escaping parameters

[Gluing.boundary_regular](swarm/straightening/Compact.lean) now supplies continuity of the same marked straightening at every point outside the interior of the connected locus. This includes the boundary, without assuming local connectivity. It also retains the analytic fiber test.

The coefficient bound $k<1$ permits a single radius $r>1$ with $rk<1$. Scaling each coefficient on that disk gives principal solutions with a common support disk for their coefficients. Choose $p>2$ with $rk\|T\|_{p}<1$ using the available Beurling bound. The uniform $L^p$ estimate on the solutions of the integral equation gives a bound on the displacements and a common modulus of continuity with exponent $1-2/p$ for the displacements.

Take an ultrafilter converging to a parameter $q$. The [limit of the whole disk](MandelbrotArea/NormalFamilyLimit.lean) is again a holomorphic motion by homeomorphisms. Bounded displacement keeps inverse images bounded. [Evaluation at varying points](MandelbrotArea/NormalFamilyControl.lean) then proves surjectivity. Collapse of any pair would collapse every triple by the [uniform distortion inequality](MandelbrotArea/NormalFamilyInject.lean), contradicting surjectivity. The exterior limit is conformal. To pass the equation through the seam, evaluate at $J_t z$ with $z$ fixed. Membership in the moving disk is exactly $z\in S$. Outside, the next point is $J_t(\Phi^{-1}((\Phi z)^2))$. This gives [the full limiting equation](MandelbrotArea/NormalFamilyGlue.lean).

The limiting chart $H$ still has bounded displacement. Its equation near infinity reads $H(z^2)=H(z)^2+v$. Thus $|H(z)-z|\,|H(z)+z|$ is bounded, so the [normalization](MandelbrotArea/NormalFamilyAsymptotic.lean) follows. Comparing with the base chart and applying [rigid_change](swarm/straightening/Rigid.lean), the limit label $v$ equals $\chi(q)$ whenever either is outside $\operatorname{int} M$. This proves continuity at every such base label. If $\chi(q)\in\operatorname{int} M$, the same conclusion about cluster labels rules out any sequence approaching $q$ from outside the preimage of $\operatorname{int} M$. Hence [only continuity inside the connected locus](MandelbrotArea/NormalFamilyBoundary.lean) remains, together with holomorphy on the appropriate complex slices.

This removes a regularity assumption in the finite-renormalization route. The infinite-renormalization coverage and closed-form evaluation are independent of this step and remain unresolved.

## Why a connected slice cannot vary only along the boundary

Here is a topological way to handle a possible disk of boundary labels. Take a continuous map from an open disk to a closed plane set $E$, locally analytic over its interior. Suppose all fibers are locally isolated. If a whole subdisk lands in the frontier, choose a smaller closed disk with different values at the endpoints of a diameter. Normalize the endpoints to $-1,1$ and the corresponding values to $0,1$.

By [Baire's theorem](MandelbrotArea/BoundarySliceBaire.lean) some vertical line of abscissa $t\in(0,1)$ contains no interval of the normalized frontier. Indeed for each vertical interval with rational endpoints, its possible abscissas form a closed set without interior. The preimage of this line in the closed disk is totally disconnected. A connected subset would have constant image, then be a point by local isolation.

Separate its traces on the upper and lower semicircles by a clopen partition. Extend the values $1$ and $-1$ on the two parts to a continuous real function $h$ on the disk. The map $\operatorname{Re} f-t+ih$ avoids zero, yet has [boundary winding number one](MandelbrotArea/BoundarySliceCross.lean). First replace the real coordinate of the identity by $\operatorname{Re} f-t$, then replace the imaginary coordinate by $h$. The signs at the ends of the diameter and on the two traces respectively prevent a zero on the boundary. This is impossible.

Thus points over the interior are dense. Holomorphy and isolation there give positive local degree. The [local index argument](MandelbrotArea/BoundarySlicePositive.lean) forces all values into the interior. For the straightening label, the analytic fiber equations already give local isolation on each nonconstant transverse disk. With the cluster theorem, [separate analyticity and Hartogs](MandelbrotArea/BoundarySliceLabels.lean) reduce the regularity test to the two coordinate axes through points labeled in $\operatorname{int} M$. No measure hypothesis on $\partial M$ is involved.

## Attracting labels including centers

Retain the entire [holomorphic disk joining the base and cluster labels](swarm/straightening/Compact.lean). Its potential is constant. If the base is attracting, every cluster label therefore lies in the same attracting component by saturation of that component. Since it is open, the [actual nearby labels](MandelbrotArea/AttractingLabelPath.lean) stay in it.

Pull back the attracting orbit using the principal chart. The return is analytic in the two parameters and the orbit point. The multiplier has norm less than one, so the derivative of the fixed point equation is nonzero even at a center. Continue the orbit by the [implicit function theorem](MandelbrotArea/AttractingLabelPersist.lean). A finite trapping neighborhood keeps the orbit in the interior of the filled set, where the original hybrid charts preserve its multiplier. The inverse multiplier coordinate of the fixed component now [recovers the straightening label analytically](MandelbrotArea/AttractingLabelSelect.lean). This calculation never differentiates a limiting chart.

[Gluing.axes_regular](swarm/straightening/Attracting.lean) isolates the remaining case in the actual marked family. For a nonattracting interior label all cycles repel, since neutral parameters are on the boundary. The filled set at the base has empty interior, and nearby labels stay in $M$. It remains to prove holomorphy in the two coordinate directions in this case. The argument concerns local straightening. Infinite renormalization and evaluation of the area remain separate questions.

## Constructing a motion when the filled set has empty interior

The critical point stays in the filled set at every parameter. Write $S_t$ for the moving gluing disk and $\Phi_t$ for the exterior coordinate mapping it to the disk of radius two. The global map $F_t$ agrees with the return $P_t$ on $S_t$. Its exterior expression is $\Phi_t^{-1}((\Phi_t z)^2)$. The principal chart conjugates it to a quadratic.

[The first exit has a uniform description](MandelbrotArea/ExitMotionCore.lean). If $\lvert\Phi_t y\rvert\ge4$, both square roots of $\Phi_t y$ give distinct exterior preimages. The quadratic has no third preimage. Thus $P_t(S_t)$ lies inside the disk of radius four in that coordinate. Conversely a noncritical value in that disk has two distinct global preimages in $S_t$. [They exhaust the relative fiber](MandelbrotArea/ExitMotionPreimages.lean) by the degree-two hypothesis.

Start with the exterior paths $t\mapsto\Phi_t^{-1}(\Phi_0 z)$. Continue both inverse branches of each eligible path over the parameter disk. The first parent stays within radius four and later parents are within radius two. No parent is a critical value because it escapes. [Every escaping point occurs](MandelbrotArea/ExitMotionLift.lean), and [any two paths that meet coincide](MandelbrotArea/ExitMotionCollision.lean). Compare their parents and then use uniqueness on the two distinct analytic sheets.

The escaping set at the base is dense. Restrict the motion to large disks whose exteriors are fixed and apply the bounded lambda lemma. [The extensions agree](MandelbrotArea/ExitMotionDense.lean) since near each point the filter defining the limit is independent of the chosen large disk. The maps are onto by the index on a large circle, and proper because of the fixed exterior. This gives [a holomorphic motion by homeomorphisms](MandelbrotArea/ExitMotionConjugacy.lean) $X_t$ of the entire plane. The return equation extends from escaping points by continuity.

## The fixed-target theorem

Let $H_t$ be the principal chart for $P_t$ and $K_0$ the original filled set. Set $G_t=H_t\circ X_t$. The map $G_t\circ H_0^{-1}$ conjugates the two quadratics and is conformal near infinity. Conformality [propagates backwards](MandelbrotArea/HybridDiskCompare.lean) throughout the escaping basin. The critical point cannot obstruct that propagation. Therefore the Beltrami coefficients of $G_t$ and $H_0$ agree almost everywhere off $K_0$.

On $K_0$ the coefficient of $G_t$ is that of $X_t$, since $X_t(K_0)=K_t$, the chart $H_t$ is conformal almost everywhere on $K_t$, and the motion pulls null sets back to null sets. This makes no assumption on the measure of $K_0$. The [piecewise coefficient](MandelbrotArea/HybridDiskBlend.lean) depends holomorphically on $t$ for almost every base point. On a half-radius parameter disk its essential bound is at most $\max(k,1/2)<1$, with $k$ the base chart bound. Normalized uniqueness identifies its principal solution with $G_t$. The Ahlfors–Bers theorem now proves analyticity of the actual label $G_t(P_0(0))$.

[The integrated Lean proof](swarm/straightening/Straighten.lean) applies this to every complex line and then uses the attracting, boundary and fiber arguments. It proves the previously missing `Corridor.Regularity`. Consequently `Gluing.null_pullback` gives a principal chart at every parameter in the input disk and inverse-null transfer on its connectedness locus. The last theorem, `Gluing.fixed_target`, uses the [exact fixed-target statement](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work). The original radius works. See the [replay instructions](swarm/straightening/README.md) for the pinned external sources.

[ScienceJournal proof 3085](https://sciencejournal.ai/swarm/goal/goal:14efe3a8cbce1c0a551c3baddddb7e2b7f505a39aa39654530f18c3e2a13ada9/work) passed both independent checks on December 26, 2026 with no assumed goals. The [replay guide](swarm/straightening/README.md) links all the inputs and the two dependent goals this settled.

The theorem concerns one specified return family. Constants may depend on the family. It does not give a uniform distortion estimate over infinitely many returns, a null set of all infinitely renormalizable parameters, or a finite evaluation of the area.
