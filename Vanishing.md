# Almost every algebraic radius of bounded degree

This is an informal application of the same recent preprints as in [PeriodField.md](PeriodField.md). Assume the period orbit bound for the arithmetic claims through §4. Sections 5 and 6 do not use these preprints. The statements involving exponentials additionally assume the relative Schanuel input and its dependencies.

Let $U$ be **any** attracting component of period at least three, with inverse multiplier $g_U$. Put
$$
     A_U(r)=|g_U(\{|w|<r\})|,\quad 0<r<1,\qquad
     B_n(r)=|\{c:|f_c^n(0)|\le r\}|,\quad r>2,\quad n\ge2.
$$
Write $k=\overline{\mathbb Q}$, $K=k(\pi,\Gamma(\mathbb Q),\zeta(\mathbb Z))$ omitting poles, and use $E$ for the field closure under algebraic extensions, exponentials and all logarithms.

**Claim.** Fix a positive integer $d$, a finite list of components $U$, and a finite list of further arbitrary complex constants $y$. For all but finitely many real algebraic $r\in(0,1)$ of degree at most $d$, **every algebraic linear combination with nonzero value** of the $A_U(r)$ is transcendental over $E(K(y))$. The same statement holds on $(2,\infty)$ for any fixed finite list of the $B_n(r)$. The two assertions have separate exceptional sets. One may take $y$ to include $|M|$ and the finitely many complete component areas under consideration. Without the relative Schanuel input the assertions hold over $K(y)$.

In particular the exceptions are absent **sufficiently close to** the respective endpoints 1 and 2 while keeping the degree bound. This specialization argument gives no effective cutoff and by itself does not cover the endpoints. See [the fixed exterior calculation](EscapeSeparation.md) for radius 2 without arbitrary extra constants.

## 1. The family of curves

Work over a number field of definition. For $A_U$ take the normalized projective multiplier curve $X$ carrying $\lambda:X\to\mathbb P^1$ and $c:X\to\mathbb P^1$, with branch $c=g_U(w)$ at $\lambda=w$. This is the irreducible factor through that branch of the polynomial in [ComponentPeriods.md](ComponentPeriods.md). On the second curve $Y$ use the conjugate branch and maps $\mu,c'$. Every point over zero is unramified for the multiplier map, since the monic polynomial splits there into distinct holomorphic germs. Indeed the centers are distinct. The same analytic splitting holds locally throughout a collar of the closed disk, taking the normalization at any branch crossings.

Inside $X\times Y$ use the cross-multiplied projective equation
$$
                    \lambda(x)\mu(y)=t.                         \tag{1}
$$
For $A_U$ take $t=r^2$. The marked circle is the pair of branches at $(r e^{i\theta},r e^{-i\theta})$. For $B_n$ use $X=Y=\mathbb P^1$ with coordinates $c,c'$, and take $\lambda=\mu=1/P$ with $P(c)=f_c^n(0)$ and $t=1/r^2$. Here the circle means the actual boundary $c'=\bar c$. For each regular $r>2$ the sublevel contains connected $M$. Every component maps properly onto the disk, hence contains a root. The sublevel is connected with no bounded holes by the maximum principle. Riemann–Hurwitz puts all finite critical points inside. Let regular $r$ decrease to 2. This proves regularity and a single boundary for every $r>2$. In fact no finite critical value of $P$ has modulus exactly 2 by [the argument at 2](ComponentPeriods.md).

This gives a smooth proper family on the multiplicative line excluding the products of two finite nonzero branch values. Off the base points this follows by differentiation. At a zero paired with a pole the equation has local form $u^a=t v^b$ with $a=1$ or $b=1$. In the inner case all zeros are simple, and in the exterior case the poles of $1/P$ are simple. Thus these points are smooth for $t\ne0$ too. The deleted products have modulus greater than 1 in the inner case, and greater than $1/4$ in the exterior case. The fibers are geometrically connected. Indeed their divisor line bundle is the exterior tensor product of the pullbacks of $\mathcal O(1)$ by $\lambda$ and $\mu$. Its inverse has vanishing $H^0,H^1$ by Künneth and negative degree on each factor, so the divisor sequence gives only constant global functions on each fiber.

The class of $\omega=c'\,dc$ belongs to ordinary $H^1_{\rm dR}$ of the smooth projective curve. At a pole of $c$ where the associated multiplier has pole order $b$, the pole order of $c$ is smaller than $b$ by the growth exponent $2/p<1$ from [ComponentPeriods.md](ComponentPeriods.md). Here $c'-c'_0=O(v^b)$ for its limiting value $c'_0$, so subtracting $c'_0\,dc$ leaves a regular form. At the opposite end the form is already regular. In the exterior case at $c=\infty$ one has $c'-c'_0=O(c^{-\deg P})$ and similarly at the other end. By Green's formula the period on the marked circle is $2i$ times the corresponding area.

The marked circles vary continuously, so their homology classes are parallel along the indicated real intervals. For the outer family this can also be seen by integrating $\dot c=P(c)/P'(c)$ in real time on compact subintervals of radii above 2, multiplying $P(c)$ by the corresponding positive scale.


## 2. Why these particular periods move

In the inner family write $e=1$ and in the exterior family write $e=\deg P$. At each zero of either map choose a coordinate in which that map is the $e$th power. For small $\epsilon>0$, the sets $|\lambda|\le\epsilon$ and $|\mu|\le\epsilon$ consist of these coordinate disks. Split a small fiber $0<|t|<\epsilon^2$ into the regions $|\lambda|\ge\epsilon$, $|\mu|\ge\epsilon$, and the remaining annuli.

Under the base change $t=s^e$ each of the first two regions has a constant normalization with boundary. For example on $|\lambda|\ge\epsilon$ write $\mu=v^e$ and $v=sV$. This gives $V^e=1/\lambda$, independent of $s$, including normalized points over poles of $\lambda$. On the remaining part the equations are
$$
                       uv=\xi s,\qquad \xi^e=1.
$$
The boundary in the first region is parameterized by $u$ independently of $s$, and in the second by $v$ independently of $s$. One turn of $s$ therefore performs one twist in each annulus, all of the same sign. This follows directly by holding one boundary coordinate fixed and interpolating the change $2\pi$ in the other angular coordinate across the annulus. The marked inner circle is a core of its annulus. For the exterior circle use conjugate coordinates at infinity, so $v=\bar u$ and $uv=s>0$ on it for real $s>0$. In fact $u$ there is the coordinate $(1/P)^{1/e}$ near infinity, asymptotic to $1/c$. The exterior circle traverses its core once.

Let $\delta_j$ be the oriented cores. On rational homology the turn acts by $T$ with
$$
           (T-I)x=\pm\sum_j(x\cdot\delta_j)\delta_j,\qquad
           (T-I)^2=0.
$$
Indeed each transverse crossing contributes one signed copy of its core, and the cores are disjoint. The image is the entire span of the $\delta_j$, even if they are dependent. Intersecting the right side with $x$ gives up to sign a sum of real squares, so the kernel is exactly the orthogonal complement to the cores under the nondegenerate intersection form. Rank gives the assertion.

Consequently **every cohomology class fixed by this local monodromy annihilates the marked circle**. The same holds for every positive power of the turn, and after transporting back to the chosen parameter. For a finite list take a common multiple of the required turn counts.

## 3. Specialization

Fix also any abelian variety $D$ over $k$ and include its constant $H^1$. Use one common number field. Over an open subset of the $t$-line use the direct sum of the $2$-adic $H^1$ systems of the families and this constant system. It comes from a smooth proper morphism, by taking the fiber product and using Künneth in degree one. Its integral lattice in degree one is free over $\mathbb Z_2$. Apply [Cadoret and Tamagawa, Theorem 1.1 and the examples immediately following](https://webusers.imj-prg.fr/~anna.cadoret/UOI2.pdf#page=2). Outside a finite set of closed points of degree at most $d$, the specialized arithmetic image is open in the image of the arithmetic fundamental group. This applies to the indicated $r$, since $t=r^2$ or $1/r^2$ has degree at most $d$ even before extending the number field, and there are only finitely many $r$ over an exceptional point.

Thus the connected algebraic group $L$ acting on the specialized $H^1$ spaces is unchanged under specialization, with base points identified by a path. In particular it contains the geometric unipotent from §2. Here we use [comparison of topological and étale monodromy](https://webusers.imj-prg.fr/~anna.cadoret/l-IndepMAMA.pdf#page=15) in the Betti bases at the specialized point. The turn is rational, belongs to the connected group since it is unipotent, and fixes the constant system. The rational descent in the orbit theorem puts that same matrix in $L(\mathbb C)$.

Write $H$ for the identity component of the kernel of the action of $L$ on the constant system. It is reductive by normality and reductivity of $L$. The unipotent lies in $H^{\rm der}$ because it fixes the constant system and its projection to a torus is trivial. On each specialized cohomology space the marked row annihilates the $H^{\rm der}$-fixed part by §2. Remove those fixed parts by choosing equivariant complements over $\mathbb C$ in the matrix-coefficient argument. Apply the orbit bound to the original full systems. The area periods on the remaining spaces have unchanged values.

Now include the finite systems for the constants of $K$ as in [PeriodField.md, §2](PeriodField.md). In the joint group take the connected inverse image of $H$ (the identity component of the preimage), then a sufficiently deep derived subgroup. It fixes those solvable systems and the constant system and still projects onto $H^{\rm der}$. By the two observations of [PeriodField.md, §1](PeriodField.md) every nonzero algebraic linear combination under consideration is transcendental over $K$ with **all periods of $D$** adjoined. The finite exceptional set can depend on $D$ but is independent of the constants from $K$ used in any putative relation. Cadoret and Tamagawa was applied before adding their systems.

## 4. Finite extra constants and the actual endpoint

If there were infinitely many failures with the same list $y$ of $h$ constants, select a failing nonzero combination at one such radius outside the finite exceptional set for trivial $D$. Put all its Jacobians in $D$. Select another failure outside the new finite exceptional set, and continue with the growing product. After $h+1$ choices these combinations would be algebraically independent over $K$, by §3. This is impossible for $h+1$ elements algebraic over $K(y)$. Under the relative Schanuel input the same contradiction holds for $E(K(y))$ by [the degree calculation](PeriodField.md#6-what-arbitrary-elementary-wrappers-would-cost), since the selected numbers are abelian periods up to algebraic coefficients. This proves the claim.

As an example, for a single higher-period component the area lost by restricting its multiplier modulus to $1-1/j$ is transcendental over $E(K(|M|,|U|))$ for all sufficiently large integers $j$, under both inputs. A finite expression for $|U|$ alone would still not evaluate these errors.

Conversely, the argument gives independent approximations from **both** sides. At step $n\ge3$ use the sum of all $A_U(r)$ for periods from 3 through $n$ plus the first two complete areas, $7\pi/16$. Take a rational $r<1$ larger than all previous inner radii and arbitrarily close to 1. For the outer approximation use $B_n(r')$ with rational $r'>2$ smaller than all previous outer radii and arbitrarily close to 2. At each choice put all earlier Jacobians, including any just chosen, in $D$. The resulting two sequences together are algebraically independent over $K$ by §3, and over $E(K)$ under the additional hypothesis. The lower values increase to $|M|$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). The upper values decrease to the same number by escape. Neither independence result determines whether that number belongs to either field.

In fact we may grant $|M|$ here as well. By the same degree bound, adjoining this one constant and taking the indicated closure drops the transcendence degree of each finite part by at most one. In order of construction retain a term precisely when it is transcendental over the field generated by the enlarged base and all retained terms. At most one term can be lost in the entire list. This still leaves two sequences converging monotonically to the same endpoint. Their respective errors are jointly algebraically independent even over the field containing that endpoint.


## 5. Why an unrestricted degree statement fails at level two

There is a dense set of real algebraic $r>2$ with $B_2(r)\in K$, independently of the preprints. Put $x=2c+1$, $y=2c'+1$, $b=\sqrt{16r^2-1}$ and $Y=(x^2-1)y$. Our smooth projective model becomes the elliptic curve
$$
                 Y^2=(x^2-1)(x^2+b^2).
$$
Take $(1,0)$ as origin. Two periods of $dx/Y$ are, up to signs, $4iI$ and $4J$ with
$$
 I=\int_0^1\frac{dx}{\sqrt{(1-x^2)(x^2+b^2)}},\qquad
 J=\int_1^\infty\frac{dx}{\sqrt{(x^2-1)(x^2+b^2)}} .
$$
Lift the two real projective arcs connecting $-1$ to $1$ and return on the opposite sheet. On the outer arc $Y/x^2$ keeps its sign through infinity. The two periods span a sublattice of finite index since one is real and one purely imaginary. Differentiating in $b$ gives
$$
             I'/I<-b/(1+b^2)<J'/J
$$
by averaging $-b/(x^2+b^2)$ on the respective intervals. The ratio $I/J$ is strictly decreasing and continuous, so the radii giving a rational ratio are dense.

At each such radius the lattice is homothetic to one commensurable with $\mathbb Z[i]$. The curve is therefore isogenous to $V^2=1-U^4$, which has multiplication by $i$ via $U\mapsto iU$ fixing $(0,1)$. By [complex uniformization](https://math.mit.edu/classes/18.783/2025/LectureNotes16.pdf#page=4) and [quotients by finite subgroups](https://math.mit.edu/classes/18.783/2025/LectureNotes5.pdf#page=5) it has an algebraic model, since an isogeny from this last curve has algebraic torsion kernel. The branch points of the quotient by negation thus have algebraic cross-ratio. Negation on the displayed $x,Y$ curve is $Y\mapsto-Y$, and one cross-ratio is $((1-ib)/(1+ib))^2$. This forces $b$ and $r$ algebraic. The isogeny may now be taken over $k$, since the quotient and the $x,Y$ model are isomorphic over the algebraically closed field $k$.

The two forms $dU/V$ and $U^2dU/V$ on the square curve have zero residues, including at both infinities. On the doubled arc from $-1$ to $1$ their periods are $B(1/4,1/2)$ and $B(3/4,1/2)$. Rotating the cycle by $U\mapsto iU$ multiplies these by $i$ and $-i$ respectively. The period matrix is invertible, so the forms and cycles are bases. Its entries lie in $K$ by the beta formula. The isogeny transfers the full $H^1$ period space over algebraic coefficients. This proves $B_2(r)\in K$ for the indicated radii, including examples arbitrarily close to 2.

For levels at least three, [the symplectic monodromy argument](Spirals.md) removes the degree restriction under additional preprint hypotheses. Neither assertion controls a limit over the levels.

## 6. A restriction on whole functions without preprint hypotheses

For the inner areas take any finite list of components $U_i$ of periods at least three and any positive integers $e_i$. On $0<r<1$ consider
$$
                       S(r)=\sum_i h_i(r) A_{U_i}(r^{e_i}).
$$
Allow coefficients $h_i$ from the field of regular expression germs in [Spirals.md, §5](Spirals.md#5-why-gamma-or-zeta-cannot-produce-an-identity-in-the-radius), including arbitrary constants, exponentials, logarithms and unrestricted regular Gamma and zeta calls. If $S$ is a nonzero germ it is transcendental over the same field. This statement uses only classical results. For instance it applies to the area sum over any finite range of periods from three onward, with multiplier cutoff $r^p$ in each period $p$.

To prove it, pull back each family under $t=r^{2e_i}$ and take the direct sum of the $H^1$ systems on the common smooth open curve. By [Deligne's semisimplicity theorem](https://www.math.stonybrook.edu/~mde/AnnArborLectures.pdf#page=102) its algebraic monodromy has reductive identity component. Indeed the representation is semisimple by smooth projectivity and the acting algebraic group is the Zariski closure in that representation. A small loop about zero gives in each family a positive power of the unipotent in §2. Thus the joint unipotent lies in the connected derived group, and every marked row kills the corresponding fixed space.

At a regular base point with $S\ne0$, its value is a nonzero matrix coefficient on the remaining semisimple part. It must vary under that derived group by the argument in [PeriodField.md, §1](PeriodField.md#1-two-uses-of-monodromy). In a proposed algebraic relation choose the base point also away from zeros of a nonzero coefficient and from the countable exceptions of the continuation argument in [Spirals.md](Spirals.md). The loops returning all coefficient branches have Zariski closure containing the whole connected derived group by that same argument. The relation would force finitely many values on this group, contradicting variation.

This does not cover the infinite sum by that argument. In particular the simultaneous system used here is finite, and all its periods can be transported on a common finitely punctured line.
