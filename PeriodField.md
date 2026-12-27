# Arithmetic of actual inner and outer area approximations

Informal mathematics, December 27, 2026. These statements are **conditional on recent preprints**. I have not verified those preprints in this project. The distinction between the finite inputs and their limit is essential.

Write $k=\overline{\mathbb Q}$ and use two fields of constants
$$
 K_0=k(\pi,\zeta(2),\zeta(3),\dots),\qquad
 K_1=K_0(\Gamma(r):r\in\mathbb Q,\ r\notin\mathbb Z_{\le0}).
$$
For $K\subset\mathbb C$ write $E(K)$ for its closure under field operations, algebraic extensions in $\mathbb C$, exponentials and all branches of logarithms at nonzero arguments. This includes the usual trigonometric functions and nonzero-base powers.

* An algebraic linear combination of areas of finitely many components of periods at least three and finitely many exterior lemniscates as in [ComponentPeriods.md](ComponentPeriods.md) is either zero or transcendental over $K_0$.
* For the standard exterior lemniscates $|f_c^n(0)|\le2$ with $n\ge2$, an algebraic linear combination of their areas is either zero or transcendental even over $K_1$.
* One can choose rational $r_n\downarrow2$ with $0<r_n-2<2^{-2^{2^n}}$ such that the actual areas
$$
                B_n=|\{c: |f_c^n(0)|\le r_n\}|,\qquad n\ge2
$$
are **algebraically independent** over $K_1$, while decreasing to $|M|$. The accuracy required of the radii can be made arbitrarily stringent.

A [separate argument using the dyadic periods](EscapeSeparation.md) proves the stronger independence assertion at radius **exactly 2 for every level**, under the same period orbit hypothesis. It gives linear independence over the algebraic numbers already by the classical period theorem. The simpler proof below for varying radii uses fresh primes. See also [specialization in the radius](Vanishing.md) and [analytic continuation](Spirals.md).

These claims use the [period orbit bound of OpenAI, Theorem 7.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3210-L3223). With the additional [relative Schanuel input of Long and Le Blanc, Theorem 1.1](https://hexagonmath.org/pdf/2612.01535v1#page=2), including its stated assumptions, one can replace $K_i$ by $E(K_i)$. In particular the third family cannot be recovered from a fixed finite set of further constants by arbitrarily many algebraic operations, exponentials and logarithms. Section 6 makes this precise even with the **exact value of the limit for free**.

The swarm allows Gamma and zeta at more general arguments. These statements give no proof of nonexistence of a finite formula for the limit in any of the classes, including the smallest one.

## 1. Two uses of monodromy

Use the period convention in which the matrix $P$ has Betti cycles as row labels and algebraic de Rham classes as column labels. For each finite calculation take the direct sum of the relevant cohomologies and Tate lines over a common number field, in compatible bases. Each is the cohomology of a smooth quasi-projective variety or a Tate line. No infinite system is used. The orbit bound gives a rational algebraic group $G$, the connected $2$-adic algebraic monodromy in Betti coordinates, with the property
$$
                 Q(P)=0\ \Longrightarrow\ Q(gP)=0
             \quad(g\in G(\mathbb C),\ Q\in k[\text{entries}]).
$$
Passing to a finite extension of the number field preserves the connected group. Projection onto any of our subsystems gives its connected group, since algebraic group images are closed. Two consequences will be useful.

1. Suppose a connected subgroup fixes a list of comparison matrices and a linear combination $S$ of entries of the other matrices varies under that subgroup. Then $S$ is transcendental over the field generated over $k$ by the fixed matrices. Clear denominators in any proposed polynomial relation. At least one of its coefficients is nonzero and stays fixed. A regular function on a connected group cannot have a finite image with more than one point.
2. Let the subgroup act on a space $V$ through a reductive group without invariant vectors. Any such $S$ from the rows of $V$ that is nonzero at the identity must vary. Indeed a constant matrix coefficient on a direct sum of copies of $V$ must vanish. The span of the orbit of the vector defining the coefficient would otherwise have a nonzero invariant linear form, which is impossible by complete reducibility. Here one takes the columns of the comparison matrix as the vector in the direct sum.

By [Faltings' semisimplicity theorem, as recalled in Zywina, §3.1](https://pi.math.cornell.edu/~zywina/papers/Monodromy/Monodromy.pdf), the connected group for $H^1$ of a product of abelian varieties is reductive. We also use this for the Jacobians of smooth projective curves. These are the only systems on which we need reductivity.

## 2. Putting the constants in the same system

The Tate line supplies $2\pi i$. To see the other constants directly, take $m\ge2$ and the product of $m$ affine surfaces
$$
             u_jv_j=x_j(1-x_j)
$$
with $1+x_1\cdots x_m=0$ removed. This variety is smooth. The form
$$
        \frac{\bigwedge_{j=1}^m (dx_j\wedge du_j/u_j)}
             {1+x_1\cdots x_m}
$$
is regular, since at $u_j=0$ the numerator factor is $dv_j\wedge du_j/(1-2x_j)$. Integrate on the product of spheres $x_j\in[0,1]$, $v_j=\bar u_j$, oriented by $x_j$ and the argument of $u_j$. Each angular integral supplies $2\pi i$. Expanding the remaining geometric series on the cube gives
$$
           (2\pi i)^m(1-2^{1-m})\zeta(m).
$$
Termwise integration is justified by $\sum_{j\ge0}(j+1)^{-m}<\infty$.

The connected group on this cohomology is triangular with diagonal powers of the Tate character. Indeed stratify each $x_j$ into $0,1$ and their complement. Over $0,1$ split the fiber into the origin and two punctured lines. Elsewhere it is a trivial punctured-line bundle. The remaining bases are tori with $x_j=1$ and possibly a product of the free coordinates equal to $-1$ removed. Every intersection of the excluded sets is empty or a translated split torus, including points. Compactly supported cohomology of tori has only Tate constituents by the product formula. Repeated localization for the unions and their complements gives the same property for every stratum and the whole variety. Smooth duality gives it for ordinary cohomology.

For the Gamma constants, take $0<x,y<1$ rational, $x+y<1$. The beta integral $B(x,y)$ is an algebraic multiple of a period of the Fermat curve $U^d+V^d=1$ for a common denominator $d$. On the real segment in the first quadrant use the differential
$$
                  d\,U^{d x-1}V^{d y-d}\,dU
$$
and the substitution $t=U^d$. This is holomorphic on the smooth projective curve. Applying both differences $1-\sigma_U$ and $1-\sigma_V$ for multiplication by a primitive $d$th root of unity in the respective coordinates closes the path and multiplies the integral by nonzero algebraic factors. The commuting automorphisms diagonalize the whole $H^1$ into distinct characters with one-dimensional spaces. Indeed the indicated holomorphic differentials have the $(d-1)(d-2)/2$ distinct characters indexed by positive pairs with sum less than $d$, and their conjugates have the complementary characters with sum greater than $d$. By comparison the connected arithmetic group therefore lies in a torus.

For $x+y=1$ use reflection. For $x+y>1$ use
$$
 B(x,y)B(1-x,1-y)
     =\frac{\pi\sin(\pi(x+y))}
              {(1-x-y)\sin(\pi x)\sin(\pi y)}.
$$
If $x$ has reduced denominator $d$, multiplying $B(x,\{jx\})$ for $1\le j<d$ gives $\Gamma(x)^d$ times a nonzero rational by the Gamma recurrence and cancellation. Shifting handles all other allowed rational arguments. Thus the Gamma constants needed in any one relation are algebraic over the field generated by finitely many such matrices and $\pi$. All the systems in this section together have solvable connected group.

## 3. Every finite block over the smaller field

For $S$ in the first claim, [the residue computation](ComponentPeriods.md) expresses $2iS$ as a $k$-linear combination of the periods of $V=H^1(A)$ for a product of Jacobians. Include a Tate line $T=H^2(\mathbb P^1)$ and the systems for the needed zeta values in §2.

Here are two cocharacters on the connected group of $V\oplus T$. We first work over $\mathbb C_2$. The weight cocharacter is $tI$ on $V$ and $t^2$ on $T$. Indeed take a good geometric Frobenius at a place away from 2 after making the group connected. In a diagonalization of its semisimple part every multiplicative relation on the eigenvalues has total weight zero, by their complex absolute values $q^{1/2}$ and $q$ for residue cardinality $q$. The semisimple part belongs to the group. The character description of the algebraic subgroup generated by a diagonal matrix therefore puts the weight cocharacter there.

The Hodge–Tate cocharacter has weights 0 and 1 on $V$ and weight 1 on $T$ (invert if using the opposite convention). This uses only the Hodge–Tate decomposition at a place over 2, including its functoriality for tensor constructions. Indeed any stable line in a tensor construction is respected by the grading, since Hodge–Tate representations are closed under subrepresentations. Apply the stabilizer-of-a-line description of the algebraic monodromy group in tensor constructions, allowing sums and duals. See [Serre, §1.4](https://www.numdam.org/article/AST_1979__65__155_0.pdf#page=5) for the inclusion in the local algebraic group, hence also the global one.

Multiply the weight cocharacter by the inverse square of the Hodge–Tate one. This fixes $T$ and at $t=-1$ gives $-I$ on $V$. In particular $(-I,1)$ lies in the **identity component** of the kernel on $T$. This membership is rational and persists over $\mathbb C$. In the joint group the identity component of the kernel on $T$ still projects onto that component for $V\oplus T$, since the whole kernels project surjectively. Take a lift of $(-I,1)$ there and its semisimple part. The latter is the identity on every zeta system by triangularity with ones on the diagonal. To ensure connected variation with those systems fixed, take a maximal torus of the connected kernel containing this semisimple part. It fixes all those systems, but takes $S$ to $-S$ at the selected point. Section 1 now proves the first claim for $S\ne0$.

No general identification of a Mumford–Tate group with an arithmetic monodromy group is required for this use of the two cocharacters.

## 4. A grid in the special fiber

Let $P=f_c^n(0)$ as a polynomial in $c$, $n\ge2$, with degree $D=2^{n-1}$. Suppose it has square-free reduction at a prime $l$ and a positive rational radius $r$ satisfies $v_l(r)>0$. These hypotheses hold at $l=2$ for $r=2$, since $P'\equiv1\bmod 2$. In $\mathbb P^1\times\mathbb P^1$ consider the curve
$$
                             P(c)P(d)=r^2.
$$
It is smooth on the generic fiber. A finite singularity would require two critical values with product $r^2$. At a place above $l$ each critical point is either integral, in which case its value is a unit by square-free reduction, or nonintegral, in which case its value has negative valuation by monicity. At infinity the other coordinate is a simple root, which also gives smoothness. The bidegree $(D,D)$ and intersection pairing imply geometric connectedness, since a disjoint decomposition would force all components to be fibers of one ruling. The genus is $(D-1)^2$. As in [ComponentPeriods.md](ComponentPeriods.md), the differential $d\,dc$ is of the second kind and the boundary $d=\bar c$ gives its period $2i|\{|P|\le r\}|$.

After residue field extension the special fiber consists of $D$ vertical and $D$ horizontal lines. The coordinates $X=P(c),Y=P(d)$ are étale coordinates at the crossings, where $XY=r^2$. Resolving these nodes of the model just subdivides the edges of the graph $K_{D,D}$. There are no further crossings at infinity. The graph has first Betti number $(D-1)^2$, so the Jacobian has totally toric semistable reduction by the [dual graph formula, Theorem 4.15](https://web.dm.unipi.it/lombardo/Teaching/VarietaAbeliane1718/Notes.pdf#page=46). This persists after finite extensions.

Take the product $A$ for any finite list of standard levels $l=r=2$. Write $V=H^1(A)$ and $L$ for its connected arithmetic group in Betti coordinates. I claim that $V^{L^{\rm der}}=0$. Indeed, if this rational space were nonzero, reductivity would give an $L$-equivariant rational projector onto it. We have
$$
      \operatorname{End}_L(V)=\operatorname{End}^0(A)^{\rm op}
$$
where the right side acts by pullback and uses geometric endomorphisms. Take an extension where the endomorphisms are defined and the monodromy is connected. The inclusion follows by comparison and the equality after tensoring with $\mathbb Q_2$ is [Faltings' theorem, Theorem 2.10 in these notes](https://web.dm.unipi.it/lombardo/Teaching/VarietaAbeliane1718/Notes.pdf#page=41). This proves equality over $\mathbb Q$.

Consequently this projector gives an abelian factor $C$ of dimension $g>0$ on whose $H^1$ the connected group acts through a torus. Its algebra $\operatorname{End}^0(C)\otimes_{\mathbb Q}\mathbb C$ therefore contains $2g$ nonzero orthogonal idempotents, by diagonalization and the centralizer equality. But $C$ has totally toric reduction since toric rank is additive up to isogeny and bounded by the dimension on each factor. Indeed isogenies and their rational inverses extend on Néron models and give inverse rational maps on toric character spaces. The action of $\operatorname{End}^0(C)$ on the rank $g$ character space of the special torus is faithful. Indeed decompose up to isogeny into simple powers. Each simple factor has full toric rank and the action on its torus is unital, hence injective for its division algebra. The same applies to each matrix block. This gives a faithful complex action in dimension $g$, impossible for those $2g$ idempotents.

In the joint group with the constants of §2 take the connected derived series sufficiently far. Its projection to the systems in §2 is trivial, since their group is solvable. Its projection to $L$ is $L^{\rm der}$, since the latter is semisimple and perfect. Section 1 proves the claim over $K_1$.

## 5. A monotone family with algebraic independence

Choose $r_n$ in order. At step $n$ take an odd prime $l$ of square-free reduction of $f_c^n(0)$ at which all the previous Jacobians have good reduction. Only finitely many primes are excluded at each step. Positive rationals of positive $l$-adic valuation are dense in the positive reals. For instance $r_n=2+(l-2)/(lM+1)$ works for sufficiently large positive integers $M$, since its numerator over this denominator is $l(2M+1)$. Let $V$ now denote $H^1$ of the new Jacobian and $W$ the corresponding sum for all earlier ones. Write $L$ for the connected group on $V\oplus W$ and let
$$
           H=(\ker(L\to\operatorname{GL}(W)))^\circ.
$$
This is a connected normal subgroup of a reductive group, hence reductive.

Here the choice $l\ne2$ permits using inertia at $l$ on $2$-adic cohomology. By [Grothendieck's orthogonality theorem and the inertia description, pp. 17–18](https://math.stanford.edu/~conrad/DarmonCM/2011Notes/SemistableReduction.pdf#page=18), the inertia group $I$ acts unipotently on $V$ with a fixed subspace $V^I$ of half dimension and trivial action on $V/V^I$. This follows on Tate modules from totally toric reduction and transfers to $V$ by polarization, since the Tate character is unramified here. Inertia acts trivially on $W$ by good reduction. We make all necessary finite field extensions before choosing this local inertia group.

Thus $I$ maps into $H^{\rm der}$, since a unipotent element belongs to the identity component of the kernel and is trivial in a torus quotient. Moreover
$$
             \sum_{\sigma\in I}(\sigma-1)V = V^I.
$$
The inclusion follows from the quotient action, and the dimensions are equal by taking annihilators and using self-duality on inertia. If the $H^{\rm der}$-invariants in $V$ were nonzero, choose a stable complement by reductivity. The sum on the left would be in that complement, whereas the right contains all the $H^{\rm der}$-invariants. This proves vanishing over $\mathbb Q_2$, hence over $\mathbb C$ for the same rational group.

In the joint group including §2 take the identity component of the inverse image of $H$, which maps onto $H$. As before, a sufficiently deep derived subgroup fixes the constants and maps onto $H^{\rm der}$. It also fixes all of $W$. By §1 the new positive area is transcendental over $K_1$ and the earlier areas, even after adjoining every period of the earlier Jacobians. Induction gives algebraic independence.

The sublevels are nested. Once an iterate exceeds a radius $r_n>2$, its modulus increases strictly thereafter. For $|c|\le2$ use $|z|^2-2>|z|$ and for $|c|>2$ the moduli increase starting at $c$. The common intersection is exactly $M$ and the first sublevel is bounded, proving convergence of $B_n$ from above.

## 6. What arbitrary elementary wrappers would cost

Here use the additional relative Schanuel input stated at the start. Put
$$
 F=\operatorname{acl}_{\mathbb C} k(\pi,\text{all abelian }H^1\text{ periods},
                    \text{all convergent multiple zeta values}).
$$
Both $K_i$ and the finite component and lemniscate areas in the three claims are in $F$. For $z_1,\dots,z_m$ linearly independent over $\mathbb Q$ modulo $2\pi i\mathbb Q$, the specific conclusion needed from the relative theorem is
$$
           \operatorname{trdeg}_F F(z_1,e^{z_1},\dots,z_m,e^{z_m})\ge m.
$$

Let $K=K_i$ and grant any $h$ further complex constants $y=(y_1,\ldots,y_h)$, even outside $F$. Suppose $b$ is a finite tuple in $F$ computable in $E(K(y))$. List the exponential pairs $(z,e^z)$ in order of use, entering logarithms in the same way with the output on the left. Keep only those pairs that increase the rational rank of the arguments modulo $2\pi i\mathbb Q$. Every skipped pair is algebraic over $K$ and the earlier retained pairs, by clearing denominators and exponentiating. Each retained pair increases the transcendence degree by at most one because one of its members is already available up to algebraic extension. Thus for the resulting $m$ retained pairs we have
$$
 h+m\ \ge\
 \operatorname{trdeg}_K K(b,y,z,e^z)
 \ \ge\ \operatorname{trdeg}_K K(b)
             +\operatorname{trdeg}_F F(z,e^z)
 \ \ge\ \operatorname{trdeg}_K K(b)+m .
$$
In particular $\operatorname{trdeg}_K K(b)\le h$.

Take $y$ to be a transcendence basis of $b$ over $E(K)$ selected from the entries of $b$. This proves that the transcendence degree is unchanged on passing from $K$ to $E(K)$. More generally the same argument, adjoining also any given $h$ further constants, shows that passing to $E(K(y_1,\ldots,y_h))$ can lower the transcendence degree by at most $h$.

In particular any $N$ distinct levels from §5 or from [the fixed-radius proof](EscapeSeparation.md) require at least $N$ further constants over $K_1$, or at least $N-1$ even if $|M|$ is supplied. In a joint calculation by the swarm grammar one may grant the outputs of every Gamma call at an argument outside $\mathbb Q$ and every zeta call at an argument outside $\mathbb Z$ as extra constants. All remaining steps are covered by $E(K_1)$, since the allowed zeta values at nonpositive integers are rational. Hence at least $N$ distinct extra outputs would be required without other inputs.

The same bound of $N-1$ applies to computing $N$ errors $B_j-|M|$ even with $|M|$ supplied, since adding back the area gives all $N$ levels. This is a restriction on exact reconstruction of the errors. The unknown limiting constant could still have a separate evaluation. Algebraic independence does not pass to a limit, as illustrated already by the elementary device of multiplying each of the independent $B_j$ by $2^{-j}$.
