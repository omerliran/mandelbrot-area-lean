# Separation of the escape curves at radius 2

Let $f_c(z)=z^2+c$ and $P_n(c)=f_c^n(0)$, so $P_1(c)=c$ and $P_{n+1}=P_n^2+c$. For $n\ge 2$ put
$$
 B_n=\operatorname{area}\{c\in\mathbb C:|P_n(c)|\le 2\},
 \qquad C_n:\ P_n(x)P_n(y)=4,\qquad J_n=\operatorname{Jac}(C_n).
$$
We take the closure in $\mathbb P^1\times\mathbb P^1$. The number $2i B_n$ is a period of $H^1(C_n)$. We prove that each level has a part of its arithmetic monodromy that acts nontrivially on every irreducible constituent at that level and acts trivially at every other level in any given finite list.

**Theorem 1.** Let $I$ be any nonempty finite set of indices at least 2. Write $V_j=T_2J_j\otimes_{\mathbb Z_2}\mathbb Q_2$. Let $G$ be the identity component of the Zariski closure of the image of the absolute Galois group of $\mathbb Q$ on $\bigoplus_{j\in I}V_j$. For $n\in I$ put
$$
 H_n=\left(\ker\left(G\longrightarrow
              \operatorname{GL}\left(\bigoplus_{j\in I\setminus\{n\}}V_j\right)
              \right)\right)^\circ .
$$
Then
$$
                  (V_n)^{H_n^{\mathrm{der}}}=0.                       \tag{1}
$$
In particular $\operatorname{Hom}_{\overline{\mathbb Q}}(J_m,J_n)=0$ for every $m\ne n$.

**Classical period consequence.** Even without the recent preprints, $1,\pi,B_2,B_3,\ldots$ are linearly independent over the algebraic numbers. See §11.

**Conditional consequence.** Use the field of constants from [PeriodField.md](PeriodField.md),
$$
 K_1=\overline{\mathbb Q}\bigl(\pi,\ \zeta(j)\ (j\in\mathbb Z_{\ge 2}),\quad
                \Gamma(r)\ (r\in\mathbb Q\setminus\mathbb Z_{\le 0})\bigr).
$$
Assume the [period orbit bound, Theorem 7.3 of OpenAI's *Monodromy and algebraic relations among periods*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3210-L3223). Then **all the areas $B_n$ for $n\ge2$ are algebraically independent over $K_1$**. More generally, any algebraic linear combination of $H^1(C_n)$ periods whose value is nonzero is transcendental over $K_1$ with the full $H^1$ period matrices of **all other levels** adjoined.

Theorem 1 is unconditional. Its proof uses the reduction of the curves at 2. We compute two digits of a logarithm of the transition factors on the curves, recover simultaneous Galois actions from torsion line bundles, and use the two digits to separate a higher level from a lower one. A Lie algebra argument then removes the ordering restriction. The period orbit hypothesis first enters in the last section.

## 1. The curve and the area

Fix $n$ and put $P=P_n$, $D=2^{n-1}=\deg P$. Since $P'\equiv1\bmod2$, every critical point has dyadic absolute value greater than 1. By monicity so does its critical value. Thus no two critical values have product 4. This proves smoothness in the affine chart. At $x=\infty$ or $y=\infty$ the other coordinate is a simple root of $P$, and $(\infty,\infty)$ is absent. A smooth curve of bidegree $(D,D)$ is geometrically connected here. Indeed two components of bidegrees $(a,b)$ and $(a',b')$ have intersection number $ab'+a'b$, so a disjoint decomposition would force all components to lie in one ruling. Adjunction gives genus $g=(D-1)^2$.

There are no critical points on $|P(x)|=2$, since a critical point there and its conjugate would give a forbidden pair. Lift the positively oriented boundary of the sublevel set to a cycle $\gamma$ on $C_n$ by $y=\bar x$. Green's formula gives
$$
                  \int_\gamma y\,dx=2i B_n .
$$
At $x=\infty$ we have $y=r+O(x^{-D})$ for a root $r$ of $P$, so $y\,dx$ has zero residue. At $y=\infty$ it is regular. Hence it is a differential of the second kind and defines a class in algebraic de Rham $H^1$ over $\mathbb Q$. The involution $\iota(x,y)=(y,x)$ acts on this class by $-1$, since $y\,dx+x\,dy=d(xy)$. We will treat both eigenspaces of $\iota$.

## 2. The dyadic cover and its transition factors

Let $K_n/\mathbb Q_2$ be the unramified extension of degree $n$, with ring of integers $\mathcal O$ and residue field $k=\mathbb F_{2^n}$. Normalize $v_2(2)=1$ and $|2|_2=1/2$. Reduction gives $P(z)\equiv\sum_{i=0}^{n-1}z^{2^i}\bmod 2$. The roots lift uniquely to $r_a\in\mathcal O$ indexed by
$$
                E=\{a\in k:\operatorname{Tr}_{k/\mathbb F_2}(a)=0\}.
$$
Their differences are units. Write $\xi_a(X)$ for the inverse power series of $P$ at $r_a$, and $\upsilon_b(Y)$ for the same construction in the other coordinate. They have integral coefficients, converge on the open unit disk and give all branches there. In fact $P(r_a+z)$ has unit linear term and integral higher coefficients, so the formal inverse is integral and the two compositions converge on $|z|_2<1$.

Use the Berkovich analytification over $\mathbb C_2$, the completed algebraic closure of $\mathbb Q_2$. With $t=4$, $X=P(x)$ and $Y=P(y)$ the equation is $XY=t$. Take the open sets
$$
 \begin{aligned}
 \mathcal U_b&:\quad |X|_2>|t|_2,\qquad y=\upsilon_b(t/X),\\
 \mathcal V_a&:\quad |Y|_2>|t|_2,\qquad x=\xi_a(t/Y).
 \end{aligned}
$$
The first includes its point over $x=\infty$, and the second its point over $y=\infty$. These sets cover. On $|Y|_2<1$ the branch condition in $y$ says $|y-r_b|_2<1$, and similarly for $x$, so the sets are open. On the overlap $X$ has inverse $X\mapsto(\xi_a(X),\upsilon_b(t/X))$, including over completed residue fields. Each is a projective line with disjoint closed disks of radius $|t|_2$ about the roots removed, hence connected. Indeed in the Berkovich projective line the paths from the remaining points to the Gauss point avoid the removed disks. The only overlaps are the annuli $\mathcal U_b\cap \mathcal V_a$ with $|t|_2<|X|_2<1$. Their incidence graph is the complete bipartite graph with $D$ vertices on each side. Orient the edges from the $\mathcal V$ side to the $\mathcal U$ side. Its integral cycle lattice is
$$
 \mathcal L=\{m\in\mathbb Z^{E\times E}:m\mathbf 1=m^\top\mathbf 1=0\},
 \qquad \mathbf 1=(1)_{a\in E}.
$$
Its rank is $g$, and $\iota$ acts by $m\mapsto-m^\top$.

For **every** integral matrix $m=(m_{ab})$ we construct functions
$$
 \begin{aligned}
 f_b(x)&=\prod_a(x-r_a)^{m_{ab}}
                  \left(1+\sum_{l\ge1}t^l f_{b,l}(x)\right),\\
 g_a(y)&=\prod_b(y-r_b)^{-m_{ab}}
                  \left(1+\sum_{l\ge1}t^l g_{a,l}(y)\right)
 \end{aligned}                                                     \tag{2}
$$
with $f_b/g_a=q_{ab}(m)\in K_n^\times$ constant on each overlap. The corrections are rational, vanish at infinity and have poles only at roots, of order at most $l$. For a cycle the functions in (2) are analytic units on the vertex sets. For general $m$ allow the orders at infinity prescribed by the products.

To construct them, first work formally with $t=XY$. Put
$$
 F_{ab}=P'(r_a)^{-m_{ab}}\prod_{c\ne a}(r_a-r_c)^{m_{cb}},
 \qquad
 G_{ab}=P'(r_b)^{m_{ab}}\prod_{c\ne b}(r_b-r_c)^{-m_{ac}} .
$$
Require the identity of power series in $X,Y$
$$
 \frac{f_b(\xi_a(X))X^{-m_{ab}}}{F_{ab}}=
 \frac{g_a(\upsilon_b(Y))Y^{m_{ab}}}{G_{ab}}
                 \left(1+\sum_{l\ge1}q_{ab,l}(XY)^l\right).           \tag{3}
$$
Both normalized leading products have constant term 1. Solve in increasing total degree. In the coefficient of $X^kY^l$ for $k<l$, the only new unknown is the coefficient of $X^{k-l}$ in $f_{b,l}(\xi_a(X))$, with multiplier 1. For $k>l$ solve instead for the coefficient of $Y^{l-k}$ in $g_{a,k}(\upsilon_b(Y))$. At $k=l>0$ solve for $q_{ab,l}$.

Indeed a regular term of a correction of index $j$ first occurs in total degree at least $2j$, whereas all its principal parts occur in degrees at most $2j-1$. Those principal parts at all roots determine the rational correction uniquely by partial fractions and vanishing at infinity. The change of local variable has unit linear coefficient, so principal parts can be prescribed independently and the recursion is integral.

For finite $x$ in $\mathcal U_b$ the resulting partial fractions give
$$
                  |f_{b,l}(x)|_2\le\max(1,|P(x)|_2^{-l}).
$$
In fact at most one root can have distance less than 1, in which case that distance equals $|P(x)|_2$. The same bound holds for $g_{a,l}$ in the other variable. Thus at $t=4$ the series converge uniformly on compact subdomains, the parenthesized factors in (2) have absolute value 1, and (3) converges on each annulus. We obtain
$$
        q_{ab}(m)=t^{m_{ab}}\frac{F_{ab}}{G_{ab}}
                         \left(1+\sum_{l\ge1}q_{ab,l}t^l\right),
        \qquad v_2(q_{ab}(m))=2m_{ab}.                              \tag{4}
$$
Products of normalized solutions still have the required pole bounds, so uniqueness gives multiplicativity in $m$. Exchanging the two variables gives $q_{ab}(-m^\top)=q_{ba}(m)^{-1}$. For $J=\mathbf 1\mathbf 1^\top$ the functions $P(x)$ and $1/P(y)$ work exactly, giving $q_{ab}(J)=t$.

For $m\in\mathcal L$ every row product and every column product of $q(m)$ is 1. Indeed $\prod_b f_b(x)$ extends over the disk $|x-r_a|_2<1$ by
$$
       \left(\prod_b q_{ab}(m)\right)\operatorname{Nm}_{P(y)=Y}g_a(y),
       \qquad Y=t/P(x).
$$
Here $g_a$ is an analytic unit on the full inverse image of $|Y|_2>|t|_2$ under the finite flat map $P$. Its norm, the determinant of multiplication on the finite locally free algebra, is an analytic unit with value $g_a(\infty)^D=1$ at $Y=\infty$. For example at $Y=\infty$, using $u=1/y$ and $s=1/Y$, the algebra has equation $u^D=s(1+p_{D-1}u+\cdots+p_1 u^{D-1})$ with $p_j$ the coefficients of $P$. In the basis of powers of $u$ the multiplication at $s=0$ is triangular with the stated diagonal. On the overlap the norm is the product over the $D$ branches, proving compatibility. The extension to the whole $x$-sphere is constant, equal to 1 by its value at infinity. Its value at $r_a$ gives the row product. Exchanging the roles gives the column products.

## 3. Torsion from the annuli

For $N=2^s$ constant edge labels in $\mu_N$ glue trivial line bundles on the vertex sets to an $N$-torsion line bundle. We use [analytic GAGA for proper varieties, Temkin, Fact 5.1.2.2](https://arxiv.org/pdf/1010.2235#page=34) to identify the analytic and algebraic Picard groups. For the general description of the constant cocycle map see also [Baker and Rabinoff, §4.5.2](https://arxiv.org/pdf/1308.3864#page=10). We compute the required torsion directly.

If a bundle given by $\mu_N$-labels is trivial, its trivializing units have $N$-th powers gluing to one global unit, hence a constant by properness. After division by a common $N$-th root of that constant, the units take values in $\mu_N$, so they are constant on each connected vertex set. Thus the only relations are changes of vertex labels. Use frames $e_{\mathcal V_a}=q_{ab} e_{\mathcal U_b}$ for edge labels $q$. A coboundary then has labels $h_b/k_a$ for vertex functions $h_b,k_a$. Normalizing on a spanning tree identifies the quotient with $\operatorname{Hom}(\mathcal L,\mu_N)$ by taking products around cycles. This gives an injection into $J_n[N]$.

For $m\in\mathcal L$ choose $N$-th roots of the labels $q_{ab}(m)$ and glue once more. The resulting bundle is $N$-torsion by (2). Modulo the subgroup just constructed, its class is independent of the choices and additive in $m$. It vanishes on $N\mathcal L$ by multiplicativity. Conversely, if it vanishes, we can adjust the roots by $\mu_N$-labels to obtain a trivial bundle. Its trivializing units $h_b,k_a$ satisfy
$$
             h_b^N=c f_b,\qquad k_a^N=c g_a
$$
for a common constant $c\ne0$, since the ratios glue globally. On the $ab$ annulus $|f_b|_2=|X|_2^{m_{ab}}$. On a closed subannulus of positive modulus with radii in the value group a unit has integral slope of its log norm against $\log|X|_2$. Indeed after rescaling it has the form $\alpha X^d(1+u)$ with $d\in\mathbb Z$ and $\|u\|<1$ by [Baker, Payne and Rabinoff, Proposition 2.2(1)](https://arxiv.org/pdf/1404.0279#page=4). Hence $N$ divides $m_{ab}$ on every edge, giving $m\in N\mathcal L$.

We have injected $\mathcal L/N\mathcal L$ into the quotient of $J_n[N]$ by $\operatorname{Hom}(\mathcal L,\mu_N)$. Both the injected group and the subgroup divided out have order $N^g$, accounting for the $N^{2g}$ torsion points in characteristic zero by [Milne, *Abelian Varieties*, I, Remark 7.3](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=40). These points over $\mathbb C_2$ are already algebraic over $K_n$ since the torsion scheme is finite. For equivariance, at each finite exponent glue over a finite Galois extension of $K_n$ containing the chosen roots of the labels. The cover is defined over $K_n$. Proper analytic GAGA over the extension and uniqueness of algebraization identify the bundle of the conjugate labels with the conjugate algebraic class. Thus the constructions commute with Galois over $K_n$ and with multiplication by 2 from exponent $2N$ to exponent $N$. Choosing compatible roots on a basis of $\mathcal L$ and passing to inverse limits gives
$$
 0\longrightarrow\operatorname{Hom}(\mathcal L,\mathbb Z_2(1))
   \longrightarrow T_2J_n
   \longrightarrow\mathcal L\otimes\mathbb Z_2
   \longrightarrow0 .                                               \tag{5}
$$
Here $\mathbb Z_2(1)=\varprojlim_s\mu_{2^s}$. The swap inverts and transposes the edge labels, so it acts by negative transpose on the lattice quotient and by the dual action on the submodule.

Fix a generator of $\mathbb Z_2(1)$ and a splitting as vector spaces after tensoring (5) with $\mathbb Q_2$. We may average the splitting under the swap. Identify both outer spaces with $L_n=\mathcal L\otimes\mathbb Q_2$ using the dot product
$$
                         m\cdot u=\sum_{a,b}m_{ab}u_{ab}.
$$
Its restriction is nondegenerate since it is positive definite over $\mathbb Q$ and we extend scalars. This identification is only rational. All integral reductions below use the original edge matrices. On both copies of $L_n$ the two swap eigenspaces are symmetric matrices for eigenvalue $-1$ and skew-symmetric matrices for eigenvalue $+1$.

## 4. Simultaneous valuation and logarithm directions

Take a finite index set $I$ as in Theorem 1. Choose one finite unramified extension $F/\mathbb Q_2$ containing all $K_j$ for $j\in I$. Use $\log 2=0$ for the dyadic logarithm, with $\log$ zero on Teichmüller units and given by its power series on $1+2\mathcal O_F$. Define for each level
$$
          \mathcal M_j(m)_{ab}=\tfrac12\log q_{ab}(m).
$$
This extends to a $\mathbb Q_2$-linear map on all dyadic matrices by multiplicativity. It is integral on integral matrices, since $\log(1+2\mathcal O_F)\subset 2\mathcal O_F$. It kills $J$, respects transpose, and sends $L_j$ into $L_j\otimes K_j$ by the row and column products.

For any $\mathbb Q_2$-linear functional $\lambda:F\to\mathbb Q_2$, let $\mathcal X$ and $\mathcal Y_\lambda$ act on the spaces $V_j$ of (5), submodule first, by
$$
 \mathcal X_j=\begin{pmatrix}0&I_{L_j}\\0&0\end{pmatrix},
 \qquad
 (\mathcal Y_\lambda)_j=\begin{pmatrix}0&\lambda\circ\mathcal M_j\\0&0\end{pmatrix}.       \tag{6}
$$
The functional acts entrywise and is the same at every level. We claim that the lines $1+z\mathcal X$ and $1+z\mathcal Y_\lambda$ lie in $G$.

To see this, use a dyadic decomposition group in the global Galois group and restrict to
$$
                 \Gamma=\operatorname{Gal}(\overline{\mathbb Q}_2/
                                     F(\mu_{2^\infty})).
$$
Here $\mu_{2^\infty}=\bigcup_s\mu_{2^s}$. Both outer terms of (5) are trivial on $\Gamma$. Thus each $\tau\in\Gamma$ acts as $1+N(\tau)$ with only an upper right block, independent of the splitting. For $m,u\in\mathcal L$, pairing the block on $m$ with $u$ gives the Kummer character on $\Gamma$ of
$$
                  Q_j(m,u)=\prod_{a,b}q_{ab}(m)^{u_{ab}} .
$$
Indeed the change of a lift under $\tau$ is represented by the ratios of the conjugated edge roots to the chosen roots. Multiplying these ratios around $u$ gives the asserted character. By (4) and the definition of the logarithm,
$$
              \tfrac12v_2Q_j(m,u)=m\cdot u,\qquad
              \tfrac12\log Q_j(m,u)=\mathcal M_j(m)\cdot u .          \tag{7}
$$

Here is the simultaneous linear algebra behind the claim. Take the finite list $q_i\in F^\times$ of all $Q_j(m,u)$ on integral cycle bases. Suppose a dyadic linear relation holds among their Kummer characters on $\Gamma$. Clear denominators to obtain coefficients $a_i\in\mathbb Z_2$. With compatible roots, the same combination of Kummer cocycles on $G_F=\operatorname{Gal}(\overline{\mathbb Q}_2/F)$ vanishes on $\Gamma$ and factors through $G_F/\Gamma$. This abelian quotient acts on $\mathbb Q_2(1)$ by the cyclotomic character $\chi$. Since $F$ is finite over $\mathbb Q_2$, it cannot contain all roots of unity of $2$-power order. Choosing $s$ with $\chi(s)\ne1$ and comparing $sg$ with $gs$ gives for the sum $c$
$$
                     (\chi(s)-1)c(g)=(\chi(g)-1)c(s).
$$
Thus $c$ is a coboundary over $\mathbb Q_2$. Multiplying every $a_i$ by a sufficiently large common power of 2 makes the cobounding element integral.

Modulo $2^b$, take integer representatives $a_{i,b}$ of these scaled coefficients. The product $\prod_i q_i^{a_{i,b}}$ has a $2^b$-th root in $F$, since the coboundary lets us correct the chosen root by a root of unity to make it Galois fixed. The valuation and logarithm of the product belong to $2^b\mathbb Z$ and $2^b\log F^\times$ respectively. The latter image shrinks to zero since $\log F^\times$ is bounded. Passing to the dyadic limit and undoing the scaling gives the same relation on the valuations and on the logarithms.

By finite-dimensional duality the valuation vector and each $\lambda$ applied to the logarithm vector therefore belong to the span of the vectors of Kummer values on $\Gamma$. By (7) this puts $\mathcal X$ and $\mathcal Y_\lambda$ in the span of the $N(\tau)$. The integer powers of $1+N(\tau)$ are $1+bN(\tau)$, so their Zariski closure contains the line through the identity, which lies in $G$. Products add the directions since $N(\tau)N(\tau')=0$. This proves the claim. In particular
$$
        \mathcal X,\mathcal Y_\lambda\in\operatorname{Lie}G^{\mathrm{der}},\qquad
        \mathcal X\mathcal Y_\lambda=0,\qquad \ker \mathcal X_j=\operatorname{im} \mathcal X_j.           \tag{8}
$$
Indeed $G$ for the product of the $J_j$ is reductive by [Faltings' semisimplicity theorem, recalled in Zywina, §3.1](https://davidzywina.github.io/papers/Monodromy.pdf#page=18), and each unipotent line has trivial image in the torus $G/G^{\mathrm{der}}$.

## 5. Two digits of the logarithm

Work at one level $n\ge3$, abbreviate $\mathcal M=\mathcal M_n$, and define a symmetric matrix
$$
 L_{ac}=\tfrac12\log(r_a-r_c)\quad(a\ne c),\qquad
 L_{aa}=-\tfrac12\log P'(r_a).
$$
Symmetry uses $\log(-1)=0$. Since $P$ is monic, $L\mathbf 1=0$. For all $m\in\operatorname{Mat}_E(\mathbb Z_2)$ we claim
$$
                     \mathcal M(m)\equiv Lm+mL\pmod{4\mathcal O}.     \tag{9}
$$

The leading factors in (4) give $Lm+mL$ exactly after taking half-logarithms. To estimate the correction, write
$$
 B_{ac}=\frac{1}{P'(r_a)(r_a-r_c)}\quad(a\ne c),\qquad
 B_{aa}=-\frac{P''(r_a)}{2P'(r_a)^2}.
$$
The coefficient of $X^2$ in $\xi_a(X)$ is $-P''(r_a)/(2P'(r_a)^3)$. Hence the coefficients of $X$ and $Y$ in the two normalized leading products in (3) are $A=Bm$ and $C=-mB^\top$ respectively. Matching these linear terms gives
$$
 f_{b,1}(x)=\sum_c\frac{C_{cb}}{P'(r_c)(x-r_c)},\qquad
 g_{a,1}(y)=\sum_c\frac{A_{ac}}{P'(r_c)(y-r_c)} .
$$
The constant Laurent coefficient of $1/(P'(r_c)(\xi_a(X)-r_c))$ is $-B_{ca}$, also when $a=c$ by the inverse expansion. Thus the constant coefficients of the two corrections on the edges are $-B^\top C$ and $-AB$. Comparing $XY$ in (3) cancels the mixed products $A_{ab}C_{ab}$ and leaves
$$
              (q_{ab,1})_{a,b}=-B^\top C+AB=B^\top mB^\top+BmB .
$$
This is even since $B^\top\equiv B\bmod2$. The factor in parentheses in (4) therefore belongs to $1+8\mathcal O$. Its half-logarithm lies in $4\mathcal O$, proving (9) first for integral $m$ and then by linearity.

Set $M=L\bmod2$, let $e$ be the coordinate vector at $0\in E$, and write $x_i$ for the function $a\mapsto a^{2^i}$ on $E$, with indices cyclic modulo $n$. We need
$$
 \begin{aligned}
  M_{ab}&=\frac{\sqrt{ab}}{a+b}\quad(a\ne b),&
  M_{aa}&=\sqrt a+a,\\
  Le&\equiv 2\eta\pmod{4\mathcal O},&
  \eta&=x_{-2}+x_{-1}.
 \end{aligned}                                                       \tag{10}
$$
We use arbitrary lifts when multiplying a residue by 2 modulo 4. In particular $M\mathbf1=Me=0$ and every entry of $M$ has trace zero.

For Teichmüller lifts $[a]$ the identities
$$
 [a]+[b]\equiv[a+b]+2[\sqrt{ab}]\pmod4,\qquad
 \tfrac12\log(1+2z)\equiv z+z^2\pmod2
$$
follow by squaring $[\sqrt a]+[\sqrt b]$ and expanding the logarithm, respectively. Since $r_a=-P_{n-1}(r_a)^2$, we have $r_a\equiv-[a]\bmod4$. For $a\ne b$, the ratio $([a]-[b])/[a+b]$ is $1+2z$ with $z\equiv\sqrt b/(\sqrt a+\sqrt b)\bmod2$. Thus $z+z^2$ gives the first expression in (10). Also $P'(r_a)\equiv1+2[\sqrt a]\bmod4$ by the differentiated recursion. This gives the diagonal and implies the trace assertion together with the off-diagonal calculation.

To compute the column at 0, take $a\ne0$ and $u=\sqrt a$. The recursion gives
$$
 P_{n-1}(r_a)\equiv [u+a]-[a]\equiv [u]+2[u\sqrt u]\pmod4,
$$
because $P_{n-2}(r_a)^2$ reduces to $u+a$ and $\sqrt{a(u+a)}+a=u\sqrt u$. Squaring yields
$$
                  -r_a/[a]\equiv 1+4(\sqrt u+u)\pmod8 .
$$
Taking the half-logarithm gives the last part of (10). At $a=0$ use $r_0=0$ and $P'(0)=1$.

## 6. The ordered test

**Lemma 2.** If $m,n\in I$ and $m<n$, no nonzero $\operatorname{Lie}G$-stable subspace of $V_n$ is annihilated by every $\mathcal Y_\lambda$ with $\lambda(K_m)=0$. This holds also after extending scalars to $\overline{\mathbb Q}_2$.

It suffices to prove the assertion over $\mathbb Q_2$. Indeed the largest stable subspace in the common kernel is the intersection of the kernels of $\mathcal Y_\lambda u$ for all these $\lambda$ and all products $u$ of Lie algebra elements, including the empty product. Products of rational basis elements suffice, and the span of the operators is finite dimensional. The intersection therefore commutes with scalar extension.

Suppose such a subspace exists. The swap commutes with the group, so we may project to one eigenspace where the projection is nonzero. Call the resulting space $V$. It is $G$-stable by connectedness and has a stable complement by reductivity. By (8) the equality of image and kernel for $\mathcal X_n$ restricts to $V$. Hence $\mathcal X_n V=V\cap\ker \mathcal X_n\ne0$. In (5) the image $R$ of $V$ in the quotient $L_n$ identifies via $\mathcal X_n$ with this same subspace in the first copy of $L_n$. Thus $R$ is nonzero, consists entirely of symmetric or entirely of skew-symmetric cycles, and
$$
 \mathcal M(R)\subset R\otimes_{\mathbb Q_2}K_n,\qquad
                  (\sigma^m-1)\mathcal M(R)=0,                       \tag{11}
$$
where $\sigma$ is arithmetic Frobenius on $F$, acting entrywise. Indeed $\mathcal Y_\lambda V\subset V\cap\ker \mathcal X_n$ for every $\lambda$, so every coordinate of $\mathcal M$ preserves $R$. Those coordinates vanishing on $K_m$ kill $R$, hence the entries lie in $K_m\cap K_n$ and are fixed by $\sigma^m$.

In the symmetric case put $R'=R+\mathbb Q_2J$, and in the skew case put $R'=R$. The two conclusions in (11) still hold with $R'$ as input and $R$ as output, since $\mathcal M(J)=0$. Form the lattices
$$
       \Lambda=R\cap\operatorname{Mat}_E(\mathbb Z_2),\qquad
       \Lambda'=R'\cap\operatorname{Mat}_E(\mathbb Z_2).
$$
They are saturated, hence direct summands of the ambient lattice. In particular integrality and (11) imply $\mathcal M(\Lambda')\subset\Lambda\otimes_{\mathbb Z_2}\mathcal O$. This follows also by expanding in an integral basis of $\mathcal O$. Write $\bar R,\bar R'$ for their reductions extended to $\bar k$, an algebraic closure of $k$. Their dimensions equal those of $R,R'$.

Every $Z\in\bar R'$ is symmetric in characteristic two and has constant row sums. In $\bar R$ the row sums are zero. Write $M_i$ for the matrix obtained by raising the entries of $M$ to the $2^i$-th power. Equation (9) gives
$$
      [M_i,Z]\in\bar R\quad\text{for all }i,\qquad
      [\Delta,Z]=0,\qquad \Delta=M_0+M_m .                           \tag{12}
$$
Indeed reduce first on a binary basis of $\bar R'$. The reduction of $\mathcal M$ there is $Z\mapsto MZ+ZM$. Applying Frobenius to its entries proves the first assertion, and applying $\sigma^m-1$ proves the second. Extend scalars only after these operations.

We will show that (12) forces every element of $\bar R'$ to commute with every $M_i$, with a very small space of possible matrices. The next digit of (9) will then contradict $R\ne0$.

## 7. Functions on the trace hyperplane

Use the ordinary dot product on $\bar k^E$ and put
$$
 T=\langle\mathbf 1,e\rangle,\qquad
 W=T^\perp=\{f:f(0)=0,\ \sum_{a\in E}f(a)=0\}.
$$
The pairing on $T$ is nondegenerate, since $\mathbf1\cdot\mathbf1=0$ and $\mathbf1\cdot e=1$. Thus $\bar k^E=T\oplus W$. The symmetric $M_i$ vanish on $T$ and preserve $W$.

The functions $x_i$ of (10) have exactly the one relation $\sum_i x_i=0$. A linearized polynomial of degree at most $2^{n-1}$ vanishing on $E$ must be a scalar multiple of the trace polynomial. Hence $U=\langle x_i\rangle$ is the full space of linear forms on the $(n-1)$-dimensional binary vector space $E$ after scalar extension. In binary coordinates every function is uniquely a square-free polynomial. A monomial sums to zero on $E$ unless it uses every coordinate. Consequently the functions of degree at most $l$ vanishing at 0 give a filtration
$$
           0=F_0\subset F_1=U\subset\cdots\subset F_{n-2}=W .
$$
The squares of linear generators vanish in the associated graded algebra of functions, giving
$$
        F_l/F_{l-1}\simeq\bigwedge^l U,\qquad
        F_l^\perp=F_{n-2-l}\quad\text{inside } W.                     \tag{13}
$$
The second identity follows by the monomial sum test and dimensions.

Define operators
$$
 D_i f(a)=\sum_{h\in E\setminus\{0\}} h^{-2^i}\bigl(f(a+h)+f(a)\bigr),
 \qquad E_i f=x_iD_i f .
$$
Then $M_i=E_i+E_{i-1}$, since $\sqrt{a(a+h)}/h=a/h+\sqrt a/\sqrt h$ and the rows of $M_i$ sum to zero. For $x_S=\prod_{j\in S}x_j$ with $|S|\le n-2$,
$$
 D_i x_S=\mathbf 1_{\{i\in S\}}x_{S\setminus\{i\}}+
               \sum_{[b,i)\subseteq S} x_{S\setminus[b,i)} .         \tag{14}
$$
The sum runs over nonempty cyclic intervals ending just before $i$. To verify it, expand under translation. For a nonempty subset $A\subseteq S$, the coefficient from the translated factors is the power sum over $E\setminus\{0\}$ with exponent $\sum_{j\in A}2^j-2^i$. The indicator of $E$ on $k^\times$ in characteristic two is $1+\sum_b h^{2^b}$. The sum over $k^\times$ of an integral power equals 1 for exponents divisible by $2^n-1$ and 0 otherwise. Thus the coefficient is 1 precisely when $\sum_{j\in A}2^j$ is $2^i$ or $2^i-2^b$ modulo $2^n-1$. Their nonempty bit patterns are the singleton and the indicated intervals.

The operators $E_i$ preserve the filtration. On $\bigwedge^l U$ their induced maps are the derivations obtained from
$$
 A_i=x_i\otimes l_i,\qquad
        l_i(x_j)=
        \begin{cases}
        1&j=i\text{ or }j=i-1,\\
        0&\text{otherwise}.
        \end{cases}
$$
Indeed only single-factor replacements contribute in top degree in (14). Here and below the induced derivation applies the given endomorphism to one factor at a time and sums. In particular $M_0 U\subset\langle x_0,x_{-1}\rangle$.

## 8. The commutant in characteristic two

Let $\mathfrak a$ be the Lie algebra generated by the $M_i$ and closed also under ordinary matrix squares. This preserves the action on $\bar R'$ by commutators because $[B^2,Z]=[B,[B,Z]]$ in characteristic two. On the associated graded of $W$, the action of each element is still the derivation induced by its action on $U$. This holds for brackets of derivations, and squaring a derivation in characteristic two gives the derivation of the squared linear map.

The image of $\mathfrak a$ on $U$ is $\mathfrak{sl}(U)$. The generators have trace zero there, and trace zero is preserved by squares since $\operatorname{tr}(B^2)=\operatorname{tr}(B)^2$. For the reverse inclusion, ordinary matrix multiplication on $U$ gives
$$
                   (M_i^2+M_i)|_U=x_i\otimes l_{i-1}.                \tag{15}
$$
Indeed $A_i,A_{i-1}$ are idempotent, $A_iA_{i-1}=x_i\otimes l_{i-1}$ and $A_{i-1}A_i=0$. Starting at $j=i-1$, bracketing $x_i\otimes l_j$ with $x_j\otimes l_{j-1}$ gives $x_i\otimes l_{j-1}$ as long as $j-1\ne i,i+1$, because the reverse product vanishes. Descending cyclically gives all $x_i\otimes l_j$ for $j\ne i,i+1$. The only relation among the $l_j$ is their sum, by evaluation on the $x_i$. Thus the indicated $n-2$ covectors span the annihilator of $x_i$. Using any $n-1$ of the $x_i$ as basis gives every off-diagonal matrix unit. Their brackets give all traceless diagonal matrices.

Let $\mathfrak b$ be the kernel of the commutator action of $\mathfrak a$ on $\bar R'$. It is an ideal containing $\Delta$ by (12). Write $\Delta=\sum_i c_i M_i$, so $c_0=c_m=1$ and the other $c_i$ are zero. For $d_i=c_i+c_{i+1}$,
$$
                \Delta x_j=d_jx_j+d_{j+1}x_{j+1}.
$$
This is nonscalar on $U$ because the $c_i$ are not constant and adjacent $x_i$ are independent.

For $n\ge4$ the image of $\mathfrak b$ on $U$ is all of $\mathfrak{sl}(U)$. To see this even when the algebra has a center, choose $v,\Delta v$ independent and use them as the first two basis vectors. In this basis $[e_{12},[e_{13},\Delta]]=e_{13}$ on $U$. This belongs to the image ideal. A single off-diagonal unit generates the whole traceless algebra as an ideal. For example $e_{13}$ gives $e_{i3}$ by bracketing with $e_{i1}$ for $i\ne1,3$. Each $e_{i3}$ then gives every $e_{ij}$ with $j\ne i,3$ by bracketing with $e_{3j}$. To get $e_{3j}$ itself use $[e_{3i},e_{ij}]$ with $i\ne3,j$.

For $n=3$, $\sum_i M_i=0$ by the trace assertion in (10). Thus $\Delta$ is the remaining $M_i$, and its Frobenius conjugates also commute with $\bar R'$ by the binary basis in (12). This again gives the full image.

It follows that the graded pieces in (13) are nontrivial, pairwise nonisomorphic simple $\mathfrak b$-modules. Here is a direct verification. In the exterior bases the composition of the actions $e_{ji}e_{ij}$ for $i\ne j$ projects onto the subsets containing $j$ and omitting $i$. These simultaneous tests distinguish every nonempty proper subset of the basis, even across different degrees. Products of the projections and their complements isolate single basis vectors. The off-diagonal actions connect all subsets of one size. This proves all three assertions.

Every $Z\in\bar R'$ commutes with $\mathfrak b$. It preserves $T,W$ because $T$ is trivial and $W$ has no trivial composition factor. It also preserves each $F_l$, since a map from $F_l$ to $W/F_l$ commuting with $\mathfrak b$ must vanish by disjointness of their composition factors. On each graded piece it acts by a scalar $z_l$ by Schur's lemma.

Consequently $[M_i,Z]$ vanishes on $T$ and strictly lowers the filtration on $W$. It commutes with $\mathfrak b$ by (12). A strictly lowering intertwiner on $W$ is zero. Inductively, if it vanishes on $F_{l-1}$, its restriction to $F_l$ factors through a map $F_l/F_{l-1}\to F_{l-1}$, which must vanish. We conclude that $Z$ commutes with every $M_i$.

### Linking the graded scalars

At $n=3$ there is only one scalar. At $n=4$ the two scalars agree by symmetry of $Z$ and the perfect pairing between $F_1$ and $W/F_1$ in (13). Suppose $n\ge5$. Consider
$$
        N=\sum_i[M_i,M_{i-1}]=\sum_i[E_i,E_{i-2}].
$$
The adjacent brackets cancel on substituting $M_i=E_i+E_{i-1}$. Each surviving bracket lowers degree by at least one since $A_i$ and $A_{i-2}$ commute.

We compute the induced map from degree $l$ to $l-1$. On a product of $l$ linear forms, $E_i$ replaces each single factor $u$ in turn by $A_i u$, then each unordered pair $u,v$ by the single factor
$$
                    Q_i(u,v)=x_i l_{i-1}(u)l_{i-1}(v),
$$
summing all these terms modulo $F_{l-2}$. Indeed this is the expansion under translation in $D_i$. The pair coefficient follows from (14) for two distinct $x_b,x_c$ and from $x_b^2=x_{b+1}$ for repeated factors. Replacing three or more factors lowers degree by at least two.

In the bracket, disjoint replacements cancel and single replacements on the same factor commute. Of the overlapping single and pair replacements, $A_i Q_{i-2}$, $A_{i-2}Q_i$ and $Q_{i-2}(A_i u,v)$ all vanish by the indices of the $l_j$. Thus $N$ from degree $l$ to $l-1$ replaces each pair by
$$
             \sum_i x_i\bigl(l_{i-2}(u)l_{i-1}(v)
                               +l_{i-2}(v)l_{i-1}(u)\bigr).          \tag{16}
$$
This map is nonzero for every $2\le l\le n-2$. Choose $S$ of size $l$ containing $b,b+2$ and omitting $b+3$ and another index $q$. Use all $x_i$ except $x_q$ as a basis. The pair $x_b,x_{b+2}$ gives exactly $x_{b+3}$ in (16), since $n\ge5$. Every other pair leaves at least one of $x_b,x_{b+2}$ as a factor. Even after expanding $x_q$ in the chosen basis, no such term contributes to the exterior monomial $x_{b+3}x_{S\setminus\{b,b+2\}}$. Its coefficient is therefore 1.

Since $Z$ commutes with $N$, these nonzero maps force $z_l=z_{l-1}$ throughout. Subtracting the common scalar on $W$ leaves a strictly lowering intertwiner, hence zero.

### The remaining matrices

Write $J_1=e\mathbf1^\top+\mathbf1 e^\top$ and $P_W=I+J+J_1$ in characteristic two. The latter kills $T$ and acts as the identity on $W$. Subtracting a scalar multiple of $P_W$ from $Z$ leaves a symmetric map supported on $T$, a combination of $J,J_1,ee^\top$. Constant row sums exclude $ee^\top$, and zero row sums further exclude $J_1$. We have proved
$$
            \bar R'\subset\langle P_W,J,J_1\rangle,\qquad
            \bar R\subset\langle P_W,J\rangle .                      \tag{17}
$$

## 9. The second digit rules out both eigenspaces

For $B\in\Lambda'$ the entries of $\mathcal M(B)$ are even by (9) and commutation with $M$. Since $\Lambda$ is saturated and $\mathcal M(B)\in\Lambda\otimes\mathcal O$, we have
$$
                  \tfrac12\mathcal M(B)\bmod2\ \in\bar R.             \tag{18}
$$

Suppose first that $R$ consists of symmetric matrices. By symmetry of $L$ and $B$, the diagonal of (18) is $\operatorname{diag}(M\bar B)$ by (9). If $\theta$ is the coefficient of $P_W$ in $\bar B$ as in (17), this diagonal equals $\theta\operatorname{diag}M$ since $M$ kills $T$. All diagonals in $\bar R$ are constant by (17), whereas $a\mapsto\sqrt a+a$ is nonconstant on $E$ for $n\ge3$. Thus $\theta=0$. We get $\bar R'\subset\langle J,J_1\rangle$. Since $J$ is not a cycle in characteristic zero, $\dim\bar R'=1+\dim R\ge2$, and equality holds. Take $B\in\Lambda'$ reducing to $J_1$.

In the skew-symmetric case the diagonal of every $B\in\Lambda$ is zero. The diagonal of $P_W$ is zero and that of $J$ is $\mathbf1$. Thus (17) and $R\ne0$ give $\bar R=\langle P_W\rangle$. Take $B\in\Lambda$ reducing to $P_W$. Both choices of lifts can be made over $\mathbb Z_2$ since the target matrices and the reduction spaces are defined over $\mathbb F_2$.

In the first case $Be=e+\mathbf1+2v_0$ for an integral column $v_0$, and in the second $Be=2v_0$. Evaluate (9) on $e$, divide by 2 and use (10). In both cases the result is
$$
             \left(\tfrac12\mathcal M(B)\bmod2\right)e
                      =\eta+Mv,\qquad v=\bar v_0\in\mathbb F_2^E.     \tag{19}
$$
Indeed $L\mathbf1=0$ and $\eta\in U\subset W$, so $J_1\eta=0$ and $P_W\eta=\eta$. The left side lies in $T$ by (17) and (18), while the right side lies in $W$. Therefore $Mv=\eta$.

Since $v$ is binary, Frobenius gives
$$
                       M_i v=x_{i-2}+x_{i-1}\in U
                       \quad\text{for all }i.
$$
The $W$ component of $v$ lies in $U$. Otherwise its image in $W/U$ would give a nonzero vector killed by all the $M_i$, hence by their brackets and squares, contradicting the absence of trivial factors proved in §8. For $n\ge4$ this contradicts $Mv=\eta$, since $M U\subset\langle x_0,x_{-1}\rangle$ and $\eta=x_{-2}+x_{-1}$ is outside that span. Indeed the only relation among the $x_i$ uses all $n$ indices. For $n=3$ the displayed right side is $x_i$. Writing $u$ for the $W$ component of $v$, the identity $(A_i+A_{i-1})u=x_i$ would require $l_i(u)=1$ and $l_{i-1}(u)=0$ for every $i$, again impossible. This completes the proof of Lemma 2.

## 10. Separation from every other level

Work over $\overline{\mathbb Q}_2$. Write $\mathfrak g=\operatorname{Lie}G$ and decompose its derived algebra as a direct sum of simple ideals. We claim that **each simple ideal on which $\mathcal X$ has nonzero projection acts nontrivially at only one level**.

Suppose such an ideal $\mathfrak s$ acts nontrivially on both $V_m$ and $V_n$, with $m<n$. Take any $\lambda$ with $\lambda(K_m)=0$ and put $\mathcal Y=\mathcal Y_\lambda$. It vanishes on $V_m$ by (6). The kernel of the representation of $\mathfrak g^{\mathrm{der}}$ on $V_m$ is a sum of simple ideals excluding $\mathfrak s$. Since $\mathcal Y$ belongs to this kernel by (8), it commutes with $\mathfrak s$.

Choose an irreducible $\mathfrak g$-submodule $W_0\subset V_n$ on which $\mathfrak s$ acts nontrivially. For $a\in\mathfrak s$,
$$
                      0=[a,\mathcal X\mathcal Y]=[a,\mathcal X]\mathcal Y
$$
as endomorphisms, by (8) and $[a,\mathcal Y]=0$. The set of $b\in\mathfrak s$ with $b\mathcal Y=0$ on $W_0$ is an ideal of $\mathfrak s$ because $\mathcal Y$ commutes with $\mathfrak s$. It contains $[\mathfrak s,\mathcal X]\ne0$, since the projection of $\mathcal X$ on $\mathfrak s$ is nonzero and $\mathfrak s$ has zero center. Hence $\mathcal Y W_0\subset W_0^{\mathfrak s}$. This invariant space is $\mathfrak g$-stable and therefore zero by irreducibility and the nontrivial action. Thus $\mathcal Y_\lambda W_0=0$ for every $\lambda$ killing $K_m$, contradicting Lemma 2.

Now every nonzero irreducible constituent of $V_n$ has nonzero $\mathcal X$-action, because $\ker \mathcal X_n=\operatorname{im}\mathcal X_n$ holds on each direct summand. At least one simple ideal with nonzero $\mathcal X$-projection acts nontrivially on that constituent. By the claim the ideal kills all other levels, so it lies in $\operatorname{Lie}H_n$ and, by its own perfectness, in $\operatorname{Lie}H_n^{\mathrm{der}}$. It has no fixed vectors on that constituent. Complete reducibility proves (1) for every $n$, including 2.

A geometric homomorphism $J_m\to J_n$ is defined over a finite extension of $\mathbb Q$. Passing to a finite extension preserves the connected monodromy group, since the Galois image then has finite index in the original image. Its induced map on Tate modules is therefore $G$-equivariant. For distinct levels its image is fixed by $H_n$ and vanishes by (1). The Tate module is faithful on homomorphisms, for example by comparison with integral homology over $\mathbb C$. This proves Theorem 1.

The argument separates the simple ideals detected by $\mathcal X$. It does not require a direct product decomposition of the full derived group.

## 11. Linear independence without the recent preprints

One consequence uses only [Wüstholz's classical abelian period theorem, Theorem 3 in this account](https://w3.impa.br/~hossein/myarticles/emf-2006-old.pdf#page=13). The numbers
$
                      1,\quad \pi,\quad B_2,\quad B_3,\quad\ldots
$
are linearly independent over $\overline{\mathbb Q}$. In particular every nonzero algebraic linear combination of the $B_n$ has transcendental value. This does not assert algebraic independence.

To see it, for an abelian variety $A$ write $\mathcal P(A)$ for the algebraic linear span of its algebraic de Rham $H^1$ periods. The classical theorem gives independent bases of these period spaces for distinct simple isogeny factors, independent also of $1,\pi$. For a finite product of the $J_n$ the dimension formula adds the contributions of the factors without repetition. By Theorem 1 the sets of simple factors of the different $J_n$ are disjoint. The nonzero $2iB_n$ of §1 belong to their respective period spaces. This proves the assertion, even after replacing each such period by an arbitrary nonzero member of its space.

## 12. Conditional independence of the areas

We now assume the [period orbit bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3210-L3223). We use it only for finite direct sums of cohomology of smooth quasi-projective varieties and Tate lines over a common number field. Let $\mathcal P$ be the matrix of periods, with rational Betti cycles as row labels and algebraic de Rham classes as column labels. This is the inverse of the Betti-to-de Rham comparison in the stated bound. In Betti coordinates the connected dyadic group descends to a group $\mathcal G$ over $\mathbb Q$, and for every polynomial $Q$ over $\overline{\mathbb Q}$,
$$
        Q(\mathcal P)=0\quad\Longrightarrow\quad
        Q(g\mathcal P)=0\quad\text{for every }g\in\mathcal G(\mathbb C).         \tag{20}
$$

### Constants with solvable connected group

We recall why each finite list of generators of $K_1$ is algebraic over the periods of finitely many systems with solvable connected group. The Tate line gives $2\pi i$.

For $j\ge2$ take the product of the $j$ smooth affine surfaces $u_a v_a=x_a(1-x_a)$, deleting $1+x_1\cdots x_j=0$. The form
$$
            \frac{\bigwedge_{a=1}^j(dx_a\wedge du_a/u_a)}
                         {1+x_1\cdots x_j}
$$
is regular. At $u_a=0$ the corresponding factor extends as $dv_a\wedge du_a/(1-2x_a)$. Integrate on the product of the spheres $0\le x_a\le1$, $v_a=\bar u_a$, oriented using $x_a$ and the argument of $u_a$. Each angular integral gives $2\pi i$. Expanding the denominator and integrating gives
$$
              (2\pi i)^j\sum_{s\ge0}\frac{(-1)^s}{(s+1)^j}
                    =(2\pi i)^j(1-2^{1-j})\zeta(j).
$$
The integrals of the absolute values of the expanded terms are summable since $j\ge2$.

For the cohomology, stratify each $x_a$ into $0,1$ and their complement. Above $0,1$ the fiber splits into the origin and two punctured lines. Elsewhere it is a trivial punctured-line bundle. The remaining free $x_a$ range over tori with coordinate equations $x_a=1$ and possibly one product equation $\prod x_a=-1$ removed. The intersections of these excluded sets are empty or translates of split tori, including points.

Compactly supported cohomology of split tori has only Tate constituents by the product formula. Localization for closed sets and their complements, applied to the excluded sets and then to the strata, gives the same assertion for the whole variety. Smooth duality gives it for ordinary cohomology. Thus the group on this cohomology is triangular with Tate characters on its diagonal.

For $0<x,y<1$ rational with $x+y<1$, let $d$ be a common denominator. On the smooth projective Fermat curve $U^d+V^d=1$ the form
$$
                      d\,U^{dx-1}V^{dy-d}\,dU
$$
is holomorphic and integrates to $B(x,y)$ on the positive arc with $U$ increasing, by $t=U^d$. Applying both differences $1-\sigma_U$ and $1-\sigma_V$ to the arc, where the automorphisms multiply the indicated coordinate by a primitive $d$-th root of unity, closes it and multiplies the integral by a nonzero algebraic factor.

The corresponding forms for all pairs of positive integers $dx,dy$ of sum less than $d$ have distinct characters and number $(d-1)(d-2)/2$, the genus. Their conjugates give the complementary characters on $H^1$. Over a field defining the automorphisms the Galois action commutes with them, so after scalar extension it preserves each one-dimensional character space. The connected group is therefore contained in a torus.

Reflection gives $B(x,1-x)=\pi/\sin(\pi x)$ and, for $1<x+y<2$,
$$
        B(x,y)B(1-x,1-y)
            =\frac{\pi\sin(\pi(x+y))}
                     {(1-x-y)\sin(\pi x)\sin(\pi y)}.
$$
For $x$ of reduced denominator $d$, multiply $B(x,\{jx\})$ for $1\le j<d$, with braces denoting fractional part. The Gamma recurrence cancels the shifted factors, leaving a nonzero rational multiple of $\Gamma(x)^d$. The same recurrence gives all other rational arguments away from the poles. This proves the assertion about the constants.

### Variation with the other matrices fixed

Take finitely many levels including $n$ and finitely many of the preceding systems. The Abel map based at $(\infty,0)$ identifies $H^1(J_j)$ with $H^1(C_j)$. First étale cohomology of $J_j$ is dual to its rational Tate module. Thus on the curve summands the connected group is the one of Theorem 1 acting on the dual representations. The absence of invariants in (1) passes to duals by complete reducibility for the semisimple group $H_n^{\mathrm{der}}$. It holds over $\mathbb C$ as well, since the connected groups in the Betti marking descend by the orbit hypothesis, and kernels, identity components and derived groups here commute with extension of characteristic-zero fields.

Projection of the joint connected group onto the curve group is surjective, since algebraic group images are closed and the identity component has finite index. The identity component of the preimage of $H_n$ still surjects onto $H_n$ by connectedness. Pass to a term of its derived series of positive index high enough to act trivially on the solvable systems. The resulting connected subgroup fixes every other curve matrix and all the added constant systems. It still projects onto $H_n^{\mathrm{der}}$, which is semisimple and perfect.

Let $S$ be an algebraic linear combination of entries of the $n$-th matrix with $S\ne0$. As the subgroup acts by left multiplication, this linear combination cannot be constant. Indeed regard the columns as a vector in a direct sum of copies of $H^1(C_n)$. If the linear functional took a constant nonzero value on the orbit, its restriction to the span of the orbit would be invariant and nonzero. This is impossible by complete reducibility and absence of invariants.

If $S$ were algebraic over the field generated by the fixed matrices, clearing denominators would give a polynomial relation in the entries whose coefficients as a polynomial in $S$ are not all zero at those matrices. By (20) it would hold throughout the relative orbit with exactly the same coefficients. A regular function on a connected group with values in a finite set is constant, a contradiction.

Algebraic extension of the coefficient field preserves transcendence, so we may include the required Gamma values. Any relation uses only finitely many constants and finitely many other levels. Thus $S$ is transcendental over the field asserted in the conditional consequence. Taking $S=2iB_n\ne0$ from §1 and adjoining the areas of any finite list one at a time proves their algebraic independence over $K_1$.

Finally the sublevel sets decrease to the Mandelbrot set $M$. For $|c|>2$ the orbit escapes starting at $P_1=c$. For $|c|\le2$, once $|P_j|>2$ the bound $|P_{j+1}|\ge |P_j|^2-2$ forces escape. Thus $B_n\downarrow\operatorname{area}(M)$ by continuity of measure. Algebraic independence of the finite-level values alone gives no arithmetic conclusion about this limit.
