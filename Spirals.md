# Monodromy of the area as a function of escape radius

Informal mathematics, December 27, 2026. Write $P_j(c)=f_c^j(0)$, $f_c(z)=z^2+c$. Thus $P_1(c)=c$. Fix $n\ge2$, put $P=P_n$, $D=2^{n-1}$ and $g=D(D-1)/2$. Consider
$$
           C_t:\quad P(x)P(y)=t,\qquad
           B_n(r)=|\{c:|P_n(c)|\le r\}|,\quad r>2.
$$
Use the smooth projective fibers and the involution $\sigma(x,y)=(y,x)$.

**Geometric result.** On $H_1(C_t,\mathbb Q)^{\sigma=-1}$, of dimension $2g$, the Zariski closure of complex topological monodromy is the full symplectic group. This holds for every $n$, without any period conjecture. We need no general distinctness of critical values or their products.

One consequence concerns the full finite grammar with arbitrary Gamma and zeta calls and even arbitrary complex constants. For any finite list of distinct levels $n$, the functions
$$
               \frac{d^j}{dr^j} B_n(r),\qquad 0\le j< D(D-1)
                                                               \tag{1}
$$
are jointly algebraically independent over the field of germs from that grammar, on any open interval of regularity. In particular no nontrivial algebraic combination linking the levels with such coefficients can give an identity in the radius. This assertion concerns analytic germs. It makes no claim about a single value.

There is a separate arithmetic consequence under additional hypotheses, stated at the end. Neither part evaluates $\lim_n B_n(2)$.

## 1. The branch permutations and one distinguished branch

The roots of $P$ are simple because $P'\equiv1\bmod 2$ and $P$ is monic integral. All $D-1$ critical points are also simple. For this, work at a fixed dyadic embedding with $v(2)=1$. In
$$
         P'=1+\sum_{k=1}^{n-1} 2^k P_{n-1}P_{n-2}\cdots P_{n-k}
$$
the monic products have increasing degrees $D-2^{n-1-k}$. The Newton polygon has exactly the vertices $(D-2^{n-1-k},k)$, $0\le k\le n-1$, since the intervening coefficients contributed by each term are at least as divisible as its leading one. Its segments have width $2^l$ and slope $1/2^l$, $0\le l\le n-2$. A root of valuation $-1/2^l$ has local degree at least $2^l$ by ramification. Thus each segment gives one orbit of that size with multiplicity one.

For any such critical point $c$ the valuation of $\beta=P(c)$ is $-D/2^l$. There is a unique critical value $\beta_*$ of valuation $-D$, from one critical point. Every product $\beta_*\gamma$ with a finite critical value $\gamma$ has valuation strictly below $-D$, whereas all products avoiding $\beta_*$ have valuation at least $-D$. Thus each product involving $\beta_*$ determines its unordered pair of critical values.

We will also need the full symmetric permutation group on the $D$ sheets of $P$. First $P$ is indecomposable as a polynomial. Otherwise normalize $P=A\circ Q$ with both factors monic, $Q(0)=0$, $b=\deg Q=2^{j-1}>1$, $a=\deg A=D/b>1$. The first squaring after $P_j$ adds $c$, and subsequent squarings give
$$
                 P-P_j^a=\tfrac a2 c^{D-2b+1}
                               +\text{lower degree terms}.
$$
Thus $Q^a-P_j^a$ has degree at most $D-b$. This forces $Q=P_j$, since a nonzero difference $Q-P_j$ has degree at least one. But $D-2b+1$ is not divisible by $b$, a contradiction.

A nontrivial block system would give a proper intermediate cover. Compactifying, the intermediate curve has genus zero by Riemann–Hurwitz applied to the map from the sphere. There is just one point over infinity, so both maps can be made polynomials. Thus the group is primitive. It contains a transposition from $\beta_*$. The graph of the conjugates of this transposition is connected by primitivity, giving the full symmetric group.

Choose a real number $h$ so that the phases $\arg z-h\log|z|$ modulo $2\pi$ separate the distinct members of the finite set of nonzero critical values, and also separate their distinct products. Only countably many $h$ must be avoided. Join zero to each finite critical value $\beta$ by the arc
$$
              u=\beta s^{1+ih},\qquad 0<s\le1 .
$$
These are disjoint except at zero. They are the images of ordinary radial arcs by the homeomorphism $z\mapsto z|z|^{ih}$ extended at zero. Loops along these arcs about the branch points generate the permutation group, using the root labels at zero. Each branch permutation $\tau_\beta$ is a product of disjoint transpositions, one per critical point over $\beta$.

All the transpositions together give a connected graph of $D-1$ edges on $D$ labels, hence a tree. For each edge $i$ set $e_i$ equal to a difference of its two coordinate vectors, with either orientation. The $e_i$ are a basis of $V=\{v\in\mathbb Q^D:\sum v_a=0\}$. On $V$ let
$$
      B_\beta=I-\tau_\beta=\sum_{i\ \mathrm{over}\ \beta} e_i e_i^{\mathsf T}.
$$
Their images form a direct sum. They act irreducibly as a collection even over $\mathbb C$, since the permutations generate the full symmetric group. Write $e$ for the single vector over $\beta_*$, so $B_{\beta_*}=ee^{\mathsf T}$.

## 2. The cycles near zero

In $\mathbb P^1\times\mathbb P^1$ use the closure of $P(x)P(y)=t$. There are no singularities at infinity for finite $t$, by simplicity of the roots on the other factor. For $t\ne0$ the only singular fibers occur at products of two finite critical values. They have one ordinary node per ordered pair of critical points giving that product. This follows from the nondegenerate diagonal Hessian there. The fiber at zero consists of the two rulings through the roots with local equations $uv=t$, $u=P(x),v=P(y)$, at their $D^2$ intersections.

A nearby fiber joins $2D$ punctured spheres by annuli indexed by the edges $(a,b)$ of the complete bipartite graph. Its genus is $(D-1)^2$. Orient crossings from the side with $y$ near root $b$ to the side with $x$ near root $a$. The map $\rho$ taking signed crossing numbers has values in
$$
           L=V\otimes V=
       \{D\times D\text{ matrices of zero row and column sums}\}.
$$
It is onto since every graph cycle can be lifted by paths in the punctured spheres. Its kernel consists of the span of the core circles, a Lagrangian. In detail let $\delta_{ab}$ be oriented cores so that $u\cdot\delta_{ab}=\rho(u)_{ab}$ for the intersection pairing. The pairing with a linear combination of the cores is determined by the dot product with $\rho$. Thus their span has dimension $\dim L$ by nondegeneracy, and the cores are disjoint. Identify that span with $L$ via $v\mapsto\sum v_{ab}\delta_{ab}$, using the nondegenerate dot product on $L$.

A positive loop about zero acts by $I+N_0$, with
$$
                  N_0 u=\pm\sum_{a,b}\rho(u)_{ab}\delta_{ab}.
$$
This follows by interpolating one twist across each $uv=t$ annulus. Each oriented crossing contributes its signed core and all twist signs agree. The induced map from the quotient to the core space is the identity up to sign in the above coordinates. Swapping the factors reverses the crossing direction. On both copies of $L$ it is minus transpose. Thus in the anti-invariant space $H$ both the quotient and the core span identify with $\operatorname{Sym}^2 V$, of dimension $g$. The symplectic form on $H$ is nondegenerate since the two swap eigenspaces are orthogonal.

## 3. Transport of a nodal circle

At $z=\beta\gamma$ take a critical point with edge $i$ over $\beta$ and one with edge $j$ over $\gamma$. Approach this node in the base along $t=z p^{1+ih}$, $0<p<1$. This arc avoids every singular value until its endpoint by the choice of $h$. Use the path
$$
       P(x)=\beta s^{1+ih},\qquad
       P(y)=\gamma(p/s)^{1+ih},\qquad p\le s\le1.
$$
In each factor lift from the two sheets of the indicated transposition. There are four choices of paired lifts on the open arc. At one end the two $x$ choices meet, and at the other the two $y$ choices meet. The four arcs form a simple closed curve shrinking to the node as $p\uparrow1$. This is a vanishing cycle, traversed once. For instance take local coordinates in which the logarithms of $P(x)/\beta$ and $P(y)/\gamma$ are squares, by the simple critical points. The lifted arcs there are the four quadrants of the circle after dividing the two coordinates by the same square root of $(1+ih)\log p$.

For small $p$ each arc crosses the middle of one annulus exactly once, since $|P(x)|$ increases strictly and $|P(y)|$ decreases. The crossings have alternating signs. Hence the resulting vanishing cycle $a_{ij}$ satisfies
$$
                         \rho(a_{ij})=\pm e_i\otimes e_j .
$$
One can take a common small base point for all products by first moving in a punctured disk about zero. The core labels and the quotient by core circles are constant there, even when the connecting path winds.

A loop at $z$ transported this way acts by $I+N_z$ on the full first homology, with
$$
               N_z u=\pm \sum_{i,j:\,\beta_i\beta_j=z}
                                      (u\cdot a_{ij})a_{ij}.
$$
Use the local twist formula in disjoint neighborhoods of the nodes. The sign is common and reversing any one cycle does not change its term. On the core space the product $N_0N_z$ is consequently, up to one common sign,
$$
          K_z=\sum_{\beta\gamma=z} B_\beta\otimes B_\gamma.     \tag{2}
$$
Here $\beta_i$ denotes the value of the point indexed by $i$ and the sum in (2) is over ordered pairs of distinct-value labels, allowing equality between the two entries. This action preserves symmetric tensors. In particular at $z=\beta_*^2$ there is just one node. Its class $a_*$ is anti-invariant, as is seen either from the swap on the local circle or from its nonzero symmetric projection and invariance of the cycle line. It gives a genuine transvection on $H$.

## 4. Generating the symplectic group

The orbit of $e\otimes e$ under the operators (2) spans the symmetric tensors. To prove this, let $W$ denote that span and write $e\odot v=e\otimes v+v\otimes e$. First $W$ contains all $e\odot V$. Indeed, $K_{\beta_*^2}$ is $B_{\beta_*}\otimes B_{\beta_*}$, and at $\beta_*\gamma$ with $\gamma\ne\beta_*$ the only two terms are the two orders. Thus
$$
 K_{\beta_*\gamma}(e\odot v)=e\odot B_\gamma(2v+(e^{\mathsf T}v)e).
$$
Starting at $v=e$ gives $e\odot B_\gamma e$. Subtracting multiples of these tensors shows that the space of available $v$ is stable under all $B_\gamma$, including $B_{\beta_*}$. Use irreducibility from §1.

Identify symmetric tensors with symmetric matrices on $V$. Since each $K_z$ is self-adjoint, $W^\perp$ is stable under them. Every $A\in W^\perp$ kills $e$. If $v$ is killed by every such matrix, then
$$
                0=K_z(A)v=\sum_{\beta\gamma=z} B_\beta A B_\gamma v .
$$
The summands have images in independent subspaces, since $\beta$ determines $\gamma$ for a given $z$. Thus $B_\beta A B_\gamma v=0$ for every pair. The kernels of the $B_\beta$ intersect in zero, so $A B_\gamma v=0$ for all $\gamma$. The common kernel is invariant, hence equals $V$. This proves $W^\perp=0$.

Let $G$ denote the identity component of the Zariski closure on $H_\mathbb C$. The unipotents above lie in $G$ along with their one-parameter groups by taking the Zariski closure of the integer powers. The linear span of $G a_*$ is stable under each $N$ and contains $N_0 a_*$. Hence by (2) it contains the whole anti-invariant core space. Its image under $\rho$ is also full. Indeed for a core vector $v$ the quotient of $N_z v$ is $\pm K_z v$, and the images of the $K_z$ span the symmetric tensors. Their sum as operators is $(\sum B_\beta)\otimes(\sum B_\beta)$, invertible by positive definiteness on the real space.

In particular $G a_*$ spans $H_\mathbb C$. The Lie algebra of $G$ contains the transvection directions for every vector in that orbit, by conjugation. Under $\mathfrak{sp}(H_\mathbb C)\simeq\operatorname{Sym}^2 H_\mathbb C$ these are the squares. The bracket of two squares is a nonzero multiple of the mixed tensor whenever the two vectors have nonzero intersection. Such pairs are Zariski dense in the square of the orbit by connectedness and the spanning assertion. Hence all mixed tensors belong to the Lie algebra, which proves the geometric result.

## 5. Why Gamma or zeta cannot produce an identity in the radius

Use the algebraic differential $\omega=y\,dx$ on the fibers. It represents an ordinary de Rham class since at $x=\infty$ one has $y=b+O(x^{-D})$ for a simple root $b$ and at $y=\infty$ the form is regular. It is anti-invariant modulo $d(xy)$. For the real radius take the cycle $(x,\bar x)$ with $|P(x)|=r$, oriented as the boundary of the sublevel. Its period is $2i B_n(r)$ by Green's formula. For $r>2$ the boundary is regular. Indeed at any regular radius above 2 the sublevel contains connected $M$, every component contains a root and there are no bounded holes by the maximum principle. Thus the proper map of the open sublevel to its disk has all $D-1$ critical points inside by Riemann–Hurwitz. Let regular radii decrease to 2. The period is analytic near the given real interval using transported cycles. As a function of complex $r$ it admits continuation away from a finite set, by pullback along $t=r^2$.

The monodromy closure is unchanged by this degree-two pullback, since the image has finite index and the group is connected. Use the same punctured line for any finite set of levels. The simultaneous connected monodromy is the full product. It surjects onto each factor, and their simple Lie algebras are pairwise nonisomorphic by dimension. On adding the last factor the kernel over the preceding factors projects to an ideal of the last simple algebra. If this were zero the last simple algebra would be a quotient of the preceding product, which is impossible.

At each level the map taking anti-invariant cycles to the corresponding germs of periods of $\omega$ is injective. Its kernel is monodromy invariant by continuation, and the map is nonzero by the area period. The standard symplectic representation is irreducible. Thus the periods of a basis have nonzero Wronskian as an analytic function, by linear independence of analytic germs in characteristic zero. Away from isolated zeros, taking a cycle to the vector of its period derivatives of orders $0$ through $2g-1$ is a linear isomorphism.

Consider finitely many regular expressions in $r$ using arbitrary constants, the field operations, logarithms, powers at nonzero bases and single-valued meromorphic functions on the plane, including Gamma and zeta. Use local analytic branches, writing powers via log and exp. There is a countable additional exceptional set such that along paths avoiding it all the initial germs can be continued, and the permutation group on the resulting branches of the entire tuple of subexpressions is solvable.

Here are the details even for nested calls. Adjoin the subexpressions successively. Single-valued operations do not enlarge the group. A logarithm, over a fixed tuple of lower branches, has choices differing by $2\pi i$ times an integer, and continuation around loops fixing every lower branch acts by translations on each such fiber. The new kernel embeds in a product of abelian groups. To arrange continuation, on the connected surface of the lower tuple remove zeros of denominators or log arguments and preimages of poles for the next call. These are discrete by the identity theorem and regularity of the chosen germ. Logarithms are obtained by pulling back the exponential covering and taking the component of the chosen germ. Each such surface is second countable, so the projections of the removed points are countable. A path avoiding all projections lifts step by step. One may move the base point slightly in the initial disk before taking loops.

Now suppose there were a polynomial relation on (1) with these expressions as coefficients. Choose a base point outside the exceptions, the zeros of the Wronskians and the zeros of one nonzero coefficient. Loops avoiding the extra countable set still realize the whole topological monodromy on the periods. Indeed finitely many polygonal generator loops can be perturbed off any countable set within their homotopy classes in the finitely punctured plane. On taking a sufficiently deep derived subgroup all coefficient branches return. The projection to the period groups is still Zariski dense, since each symplectic group is perfect and taking commutators preserves density in the derived group.

Continue the relation around those loops and evaluate at the base point. It then holds for all symplectic translates of the area cycles by density. Each nonzero vector has the whole punctured vector space as its symplectic orbit. The Wronskian isomorphisms therefore force a nonzero polynomial to vanish on a dense open set, which is impossible. This proves (1). An algebraic extension at the end is harmless by invariance of transcendence degree.

Even nested local algebraic choices may be included. At an algebraic step use the separable minimal polynomial over the lower germs, avoiding poles, leading-coefficient zeros and discriminant zeros by the same countable deletion argument. Move the base point within the initial disk as needed. Instead of solvability of the whole permutation group, inductively keep a subgroup of loops fixing the selected lower tuple and projecting densely on the period group. At degree $b$ the selected fiber has at most $b$ sheets. Pass to the subgroup generated by the $b!$-th powers, still dense in the period group by dominance of the power map on a connected algebraic group in characteristic zero (its derivative at the identity is invertible). For a logarithm take commutators, and for single-valued operations keep the subgroup. This proves the stronger assertion.

## 6. Individual algebraic radii, with hypotheses

Let $K=\overline{\mathbb Q}(\pi,\Gamma(\mathbb Q),\zeta(\mathbb Z))$, omitting poles, and $y$ any fixed finite tuple of further complex numbers. Denote by $E$ the field closure under taking algebraic elements, exponentials and logarithms as in [PeriodField.md](PeriodField.md).

* With the **period orbit** hypothesis of [PeriodField.md](PeriodField.md), fix finitely many distinct levels $n\ge2$ and a degree bound. Outside a finite set of real algebraic $r>2$ of that bounded degree, the full list (1) evaluated at $r$ is algebraically independent over $K(y)$.
* For levels **$n\ge3$** the conclusion holds outside a finite set of real algebraic $r>2$ **with no degree bound**, assuming additionally the [Zilber–Pink theorem, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L197-L229) and the [Mumford–Tate theorem for abelian varieties](https://github.com/openai/math/blob/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L90-L109) of the December 11 preprints.
* With the further **relative Schanuel** hypothesis of [PeriodField.md](PeriodField.md) and its dependencies, one may replace $K(y)$ by $E(K(y))$ in both conclusions.

These are conditional uses of those results, without independent verification of the preprints. The finite sets may depend on the chosen levels and on $y$. It is essential that the levels are fixed before varying the radius.

### 6.1. What is needed from specialization

At each level the anti-invariant space comes from the abelian variety $A_n$ given by the image of $1-\sigma$ on the Jacobian, of dimension $g$. Use the associated abelian families on the common smooth locus. The periods of (1) use the same nonzero row at a given level, paired with successive derivatives of the de Rham class of $\omega$ under the algebraic Gauss–Manin connection in $r$. These classes form a basis off a finite set. Indeed their exterior product is an algebraic section nonzero by the Wronskian argument in §5. Here $\omega$ is algebraic over the parameter function field and is of the second kind. One may remove finitely many further points to work with regular sections.

Fix also an arbitrary abelian variety $D_0$ over $\overline{\mathbb Q}$, considered constant in $r$. We want the connected dyadic group of the specialization, on the factors $A_n$ and $D_0$, to contain the product of the moving symplectic groups acting trivially on $D_0$. In the bounded-degree case the open image theorem and comparison in [Vanishing.md, §3](Vanishing.md#3-specialization) give this directly outside a finite set. The full product already occurs in the Zariski closure of topological monodromy and the constant family has trivial topological monodromy.

### 6.2. Removing the degree bound when $n\ge3$

Use a product of Siegel moduli spaces for the moving factors and the constant one. If needed pass to a finite cover and to principally polarized isogenous varieties. One can choose maximal isotropic subgroups in the finite polarization kernels after finite base change and take the quotients. The rational symplectic spaces and connected monodromy are unaffected. One may add a finite level structure throughout.

Write $S_0$ for the smallest special subvariety through the constant point. The moduli image has closure an irreducible curve $Y$ after choosing a connected cover. Its special closure has dimension
$$
                    m=\dim S_0+\sum_n g_n(g_n+1)/2 .
$$
Indeed [connected monodromy is contained in the generic Mumford–Tate group](https://benjamin-bakker.github.io/andre.pdf#page=6). The product of the moving symplectic groups from §5 generates all the moving Siegel directions independently. Projection to the constant Mumford–Tate group is onto, since its Hodge structure is a summand. The constant special closure therefore contributes its full dimension as well. This also proves nonconstancy, since an isotrivial polarized family would have finite monodromy.

For a point of this curve use the Mumford–Tate group of its tuple. Recall the tangent description of its special closure. In the symmetric domain at the point the complex tangent is the $(-1,1)$ piece of the complexified Lie algebra under the adjoint Hodge structure. This follows by differentiating the orbit of the Hodge filtration, whose stabilizer has Lie algebra the pieces of nonnegative first index. Projection to the constant group is again onto and preserves these types. Thus the difference from $m$ in dimension is the codimension of the $(-1,1)$ part of the kernel on the constant factor in
$$
                  \bigoplus_n\operatorname{Sym}_{g_n}(\mathbb C).
$$
For each summand use unitary coordinates for the polarization. The kernel tangent is closed under
$$
                        (U,V,W)\longmapsto U\bar V W+W\bar V U
$$
componentwise. In symplectic block matrices these operations are double brackets with the conjugate tangent block in the middle, up to a common sign.

No hyperplane is so closed here. Otherwise intersect a summand on which the defining functional is nonzero, obtaining such a hyperplane in $\operatorname{Sym}_{g}(\mathbb C)$ with $g\ge3$. By unitary congruence diagonalize the symmetric matrix of its linear functional. For an index $i$ with nonzero coefficient choose distinct $j,k$ different from $i$. The three symmetric off-diagonal matrices supported on $ij,jk,ki$ with entries one are in the hyperplane. The displayed operation gives $2E_{ii}$, a contradiction. If the kernel tangent is full, the Lie algebra contains all moving symplectic Lie algebras independently by taking the tangent and conjugate blocks and their brackets.

It follows that a point failing this containment has special closure of dimension at most $m-2$. Its defect, the dimension of the special closure minus the dimension of the point, is strictly below the curve's defect $m-1$. It is therefore an optimal point of $Y$. The cited Zilber–Pink result gives only finitely many. A nonconstant algebraic map of curves has finite fibers, so there are just finitely many exceptional parameter values after projecting back from the finite cover. At an algebraic parameter use the cited Mumford–Tate result for the product abelian variety to obtain the required dyadic containment.

### 6.3. From the group to the area derivatives

Include comparison systems for any finite list of constants from $K$ as in [PeriodField.md, §2](PeriodField.md). Apply the period orbit bound to all systems together. In the joint group take the identity component of the inverse image of the product of moving symplectic groups acting trivially on $D_0$, then take sufficiently many derived subgroups. The projection remains onto that product by perfectness, and the auxiliary solvable groups disappear. This argument adds the constants **after** the exceptional set has been chosen. The dyadic subgroup inclusion transfers to the complex group by the rational descent in the period orbit theorem.

All polynomial relations over $K$ and the periods of $D_0$ would therefore persist under independent symplectic changes of the marked rows, after clearing denominators and using the algebraic extension for Gamma values. Just as in §5, the dual action on the marked Betti row at each level runs through all nonzero rows and its de Rham columns form a basis. This proves algebraic independence over $K$ and those periods.

Finally, suppose adding $h$ arbitrary constants $y$ caused failures at infinitely many permitted radii. Choose a first failing radius outside the finite set with trivial $D_0$. Then use the product of all the preceding anti-invariant abelian varieties for $D_0$ at each further choice. Choose $h+1$ failing tuples this way, each outside the then current finite exceptional set. Their union is algebraically independent over $K$, but over $K(y)$ the transcendence degree would drop by at least $h+1$, which is impossible. The same contradiction holds for $E(K(y))$ by [the exponential pair count](PeriodField.md#6-what-arbitrary-elementary-wrappers-would-cost), since all the values belong to the abelian period field up to algebraic coefficients.

The degree-free conclusion would fail at $n=2$, as shown by the dense algebraic exceptions in [Vanishing.md](Vanishing.md). The estimates here neither identify every exceptional radius nor take a limit in $n$.
