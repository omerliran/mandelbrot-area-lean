# Two positive moment matrices give a full row of periods

Informal argument, December 27, 2026. Smoothed areas naturally live at **negative** product parameter, while the area of a polynomial sublevel lives at positive product parameter.

Let $P$ be a real monic polynomial of degree $D\ge2$ with simple roots and put $F=P(x)P(y)$. Take $R>0$ and $t=-R^2$ such that
$$
         C_t:\quad F=t\quad\text{in }X=\mathbb P^1\times\mathbb P^1
$$
is smooth. This holds if $R$ exceeds every critical modulus of $P$. Write $dm=dA/\pi$. For $1\le i<D$ put
$$
      A_i(x)=x^i-\frac1D\sum_{P(a)=0}a^i .
$$
The two real positive definite matrices of interest are
$$
 \begin{aligned}
  U_{ij}&=\int_{\mathbb C}
       \frac{A_i'(c)\overline{A_j'(c)}}{|P(c)|^2+R^2}\,dm(c),\\
  V_{ij}&=\int_{\mathbb C}
       \frac{R^2 |P'(c)|^2 A_i(c)\overline{A_j(c)}}
                       {(|P(c)|^2+R^2)^2}\,dm(c).
 \end{aligned}                                                    \tag{1}
$$
They converge by the degree bounds and are real symmetric by conjugation. Their upper triangles together are $2g=D(D-1)$ numbers. We show they are, up to signs, **all periods of a single nonzero rational cycle against a de Rham basis** on the anti-swap part of $C_t$. The basis is algebraic for algebraic data. Sections 5 and 6 apply the pair to the area limit and test whether a formula could follow by eliminating the smoothed moments algebraically.

## 1. Removing the ambient class

Let $S$ be the sphere $y=\bar x$, oriented via $x$. Consider also
$$
                 Z=\{(x,y):P(x)=P(\bar y)\},
$$
taking the sum of fundamental cycles with complex orientation in the variables $x,\bar y$. This is the image of a compact complex algebraic curve under reversal of the second complex coordinate. Singularities pose no problem, since one can push forward from its normalization. Both cycles are disjoint from $C_t$ for $t<0$, since $F$ is real nonnegative on their finite portions and $(\infty,\infty)\notin C_t$.

The classes in $H_2(X)$ are $(1,-1)$ and $(D,-D)$ by projection degrees. Thus with rational coefficients
$$
           [S]-[Z]/D=\operatorname{Tube}(\delta),\qquad
                       \delta\in H_1(C_t,\mathbb Q).              \tag{2}
$$
Indeed the relative homology sequence for $(X,X\setminus C_t)$ and the Thom isomorphism give
$$
 0=H_3(X)\longrightarrow H_1(C_t)
          \xrightarrow{\rm Tube} H_2(X\setminus C_t)
             \longrightarrow H_2(X).
$$
See [Nicolaescu, §§1–2](https://academicweb.nd.edu/~lnicolae/residues.pdf#page=2) for the tube construction. Orient each tube with the positive small normal circle first. The class $\delta$ is unique. Swapping the coordinates preserves the complex normal orientation and reverses both cycles, so $\delta$ is anti-invariant. In a smooth interval of negative parameters the same two surfaces give a locally constant cycle under transport.

Use any centered polynomials $A,B$ of degree at most $D-1$, so $\sum A(a)=\sum B(a)=0$ over the roots of $P$. The two forms
$$
   \frac{A'(x)B'(y)\,dy\wedge dx}{F-t},
       \qquad
   \frac{t A(x)B(y)P'(x)P'(y)\,dy\wedge dx}{(F-t)^2}             \tag{3}
$$
are holomorphic on $X\setminus C_t$ by their separate degree bounds. Both have integral zero on $Z$. In fact on a regular fiber $P(x)=u$ we have
$$
             \sum_x\frac{A'(x)}{P'(x)}=0,\qquad
             \sum_x A(x)=0 .
$$
The first equality follows by interpolation, and the second by Newton's identities since the sum is independent of $u$. Use $P(x)=u$, $P(y)=\bar u$ on $Z$ and sum over all ordered pairs of inverse branches. The omitted ramification fibers have measure zero on the normalization.

## 2. Evaluating the tubes

Put
$$
       H(A,B)=\frac{A'(x)B'(y)}{P(x)P'(y)}dx,\qquad
       W(A,B)=B(y)dA(x).
$$
On $S$, $dy\wedge dx=2\pi i\,dm$. Divide the integral in (2) by $2\pi i$ and compute on the tube using $F-t$ as normal coordinate at fixed $x$. The cycle may be represented away from the finite exceptional fibers. The first residue is $H(A,B)$ and the second is
$$
       \frac{t A(x)P'(x)B'(y)}{P(x)^2P'(y)}dx
             =-A(x)dB(y)\equiv W(A,B)\quad\bmod d(A B).
$$
This proves
$$
             \oint_\delta H(A_i,A_j)=U_{ij},\qquad
             \oint_\delta W(A_i,A_j)=-V_{ij}.                    \tag{4}
$$
In particular $U_{11}>0$ proves that $\delta$ is nonzero.

The $H$ are holomorphic by using also $dx/F_y=-dy/F_x$. At $x=\infty$, $y=b+O(x^{-D})$ for a root $b$ of $P$, so $W$ has polar primitive $B(b)A(x)$. At $y=\infty$ it is regular since $dx=O(y^{-D-1})\,dy$. Thus $W$ has no residues. For the residue convention $\langle \xi,\eta\rangle=\sum\operatorname{Res}((\int\xi)\eta)$ the pairing is
$$
 \langle W(A,B),H(C,E)\rangle=-Q(A,C)Q(B,E),\qquad
 Q(A,C)=\sum_{P(a)=0}\frac{A(a)C'(a)}{P'(a)}.                    \tag{5}
$$
Indeed at each point over $x=\infty$ the only contributing terms give $B(b)E'(b)/P'(b)$ times the residue of $A(x)C'(x)\,dx/P(x)$ there. This is minus the sum of all its finite residues. One can also use this as a direct independence test. If a combination of the $W$ is holomorphic up to a global meromorphic differential of a function, its pairing with all $H$ vanishes by the residue theorem.

Both maps $A\mapsto(A(a))_a$ and $C\mapsto(C'(a)/P'(a))_a$ are isomorphisms of centered polynomials onto the hyperplane of sum zero. The ordinary bilinear dot product on that hyperplane is perfect. Thus (5) is perfect as a pairing of tensor spaces. Since the smooth curve of bidegree $(D,D)$ has genus $(D-1)^2$, the $H$ and $W$ together give a full basis. Swap sends $H(A,B)$ to $-H(B,A)$ and $W(A,B)$ to $-W(B,A)$ modulo exact forms. Hence on the anti-part the symmetric tensors give a basis. Pairing the symmetrized classes with $\delta$ gives exactly the upper triangles in (4).

## 3. The area is a jump

Write $q=R^2$. A change of variables gives
$$
 V_{ij}(q)=\int_{\mathbb C}
          \frac{q}{(|u|^2+q)^2}
               \sum_{P(c)=u}A_i(c)\overline{A_j(c)}\,dm(u).
$$
The kernel is a probability density. In particular $V(0+)$ is the centered Gram matrix of the roots. More precisely
$$
 \begin{aligned}
 V_{ij}(q)&=V_{ij}(0+)+\int_{\mathbb C} A_i'(c)\overline{A_j'(c)}
                         \log(1+q/|P(c)|^2)\,dm(c),\\
 V_{ij}'(q)&=U_{ij}(q).
 \end{aligned}                                                    \tag{6}
$$
To verify (6), integrate by parts using
$\partial_c\partial_{\bar c}|A_i|^2=|A_i'|^2$ and its polarized version. The distributional complex Laplacian of the logarithm against $dm$ gives the density in (1) without the two polynomials, minus the sum of unit point masses at the roots. Boundary terms at infinity vanish since the logarithm and its radial derivative are $O(|c|^{-2D})$ and $O(|c|^{-2D-1})$, respectively.

With the principal logarithm this continues $V$ to the slit $q$-plane. For every $u>0$ we obtain
$$
    \frac{V_{ij}(-u+i0)-V_{ij}(-u-i0)}{2\pi i}
           =\int_{|P(c)|^2\le u} A_i'(c)\overline{A_j'(c)}\,dm(c).
                                                                    \tag{7}
$$
The imaginary parts of the logarithms are bounded, with their difference $O_u(|P|^{-2})$ near infinity for bounded imaginary displacements. The level has area zero. Even the individual limits exist by local integrability of the logarithm of the real polynomial $|P|^2-u$. To see this last point on a bounded box, factor that polynomial in the first real coordinate with the second fixed. It is monic, and each root contributes a uniformly integrable negative logarithm by comparison with the log distance to its real part.

Consequently $-V(-t)$ as a function of $t$ has derivative $U(-t)$, and the jump from the lower to upper side of positive $t$ is the real oval period of $W$. For a regular radius this follows by Green's formula. The normalization in (7) for $i=j=1$ is the sublevel area divided by $\pi$.

## 4. An exact sine weight and the cycle at large radius

There is a second evaluation of (1). Choose $R_0$ above every critical modulus and assume $R>R_0$. Write $P(\chi(w))=w^D$ with $\chi(w)\sim w$ for $|w|\ge R_0^{1/D}$, as in [Filter](Filter.md). Let
$$
               A_i(\chi(w))=\sum_{k\le i} c_{ik} w^k.
$$
These coefficients are real and $c_{ik}=0$ for every multiple of $D$, including zero. Indeed summing over all rotations by $D$th roots of unity gives zero by centering. Then
$$
        \boxed{\displaystyle
          V_{ij}(q)=\pi\sum_{D\nmid k}
                \frac{k c_{ik}c_{jk}}{\sin(\pi k/D)}\,q^{k/D}
                 \quad(q=R^2).}                                  \tag{8}
$$
One may differentiate for $U$. In particular there are no extra integer powers coming from the inner critical values. This last fact matters since the series at infinity cannot be used directly down to zero.

To prove (8), put $v_0=R_0^2$ and let $M_{ij}(v)$ be the circular average of $\sum_{P(c)=u}A_i(c)\overline{A_j(c)}$ for $|u|^2=v$. We have
$$
 M_{ij}(v)=D\sum_{D\nmid k}c_{ik}c_{jk}v^{k/D}\quad(v\ge v_0).
$$
For all integers $m\ge0$ the inner moments are
$$
 \begin{aligned}
 \int_0^{v_0} v^m M_{ij}(v)\,dv
   &=\int_{|P|^2\le v_0} A_i\overline{A_j}|P'|^2|P|^{2m}\,dm\\
   &=D\sum_{D\nmid k} c_{ik}c_{jk}
                  \frac{v_0^{m+1+k/D}}{m+1+k/D}.
 \end{aligned}                                                    \tag{9}
$$
For the last step use the polynomial primitive of $A_i P' P^m$. On composing with $\chi$ its coefficient at exponent $k+D(m+1)$ is $D c_{ik}/(k+D(m+1))$. Green's formula on the bounding circle for $\chi$ gives (9).

Expand $q/(v+q)^2$ for $v\le v_0$. For each $\nu=k/D$ the combined factor from both ranges is
$$
 \int_{v_0}^\infty\frac{q v^\nu}{(v+q)^2}\,dv+
        \sum_{m\ge0}(-1)^m (m+1)q^{-m-1}
                    \frac{v_0^{m+1+\nu}}{m+1+\nu}
             =q^\nu\frac{\pi\nu}{\sin\pi\nu}.
$$
This is the beta integral on $-1<\Re\nu<1$ and then meromorphic continuation in $\Re\nu<1$. Exchanges are absolutely convergent by exterior analyticity at the cutoff circle, $v_0/q<1$ and $|m+1+k/D|\ge1/D$. This proves (8).

Geometrically put $\zeta_h=\exp(2\pi i h/D)$ and take the $D$ loops
$$
 \gamma_h:\quad x=\chi(w),\qquad
 y=\chi\left(\zeta_h e^{i\pi/D}q^{1/D}/w\right),\qquad
 |w|=q^{1/(2D)}
$$
with counterclockwise orientation in $w$. We obtain the homological identity
$$
                   \delta=-\frac1D\sum_{h=0}^{D-1}h\,\gamma_h .
                                                                    \tag{10}
$$
Indeed the $W(A_i,A_j)$ periods of $\gamma_h$ are
$$
   2\pi i\sum_{D\nmid k} k c_{ik}c_{jk}
                            \zeta_h^k e^{i\pi k/D}q^{k/D}.
$$
Use $-D^{-1}\sum h\zeta_h^k=1/(1-\zeta_1^k)$ for $D\nmid k$. The combination in (10) gives exactly $-V$. Its $H$ periods also match by differentiation in $t=-q$, since differentiating $W$ at fixed $x$ gives $H$ on transported contours. Both sides are anti-invariant, since swap sends each $\gamma_h$ to itself with the reverse orientation. The de Rham basis proves (10). In particular, the cycle recovered from the plane integral lies entirely in the span of disjoint loops, and has zero intersection with all of them.


## 5. Returning to the critical orbit

At a regular positive target $t=u>0$, let $\Gamma$ be the sum of the oriented boundary curves of $|P|^2\le u$ lifted by $y=\bar x$. This is another anti-invariant cycle. Two sharp moment matrices are
$$
 \begin{aligned}
 B_{ij}(u)&=\int_{|P(c)|^2\le u} A_i'(c)\overline{A_j'(c)}\,dm(c)
           =\frac1{2\pi i}\oint_\Gamma W(A_i,A_j),\\
 C_{ij}(u)&=\int_0^{2\pi}\sum_{P(c)=\sqrt u\,e^{i\theta}}
        \frac{A_i'(c)\overline{A_j'(c)}}{|P'(c)|^2}\,\frac{d\theta}{2\pi}
           =\frac1{2\pi i}\oint_\Gamma H(A_i,A_j).
 \end{aligned}                                                    \tag{11}
$$
Use Green's formula in the first line. In the second, $P'(c)dc=iP(c)d\theta$. We have $B'=C$ by the area formula. Both are positive definite, and $B_{11}>0$ makes $\Gamma$ nonzero.

Now $P=P_n=f_c^n(0)$, $D=2^{n-1}$, $n\ge2$. Let $R_n\to\infty$ with $\log R_n=o(D)$ and $q_n=R_n^2$. Then
$$
        \lim_n q_n U_{11}(q_n)=
          \lim_n B_{11}(q_n)=a=\frac{|M|}{\pi}.                    \tag{12}
$$
Inside $M$ we have $|P_n|\le 2$. Outside, $\log|P_n|$ eventually grows at least as a positive multiple of $D$ by the escape estimate. To justify domination, take $R_n\le 2^D$ eventually. On $|c|\ge8$ induction gives $|P_n|\ge 2(|c|/2)^D$, so both scalar densities are bounded by $(4/|c|)^4$. This also gives (12) for every fixed polynomial moment, increasing the initial $n$ to handle the degree. Formula (12) does not replace $U(q_n)$ with $U$ at a fixed small argument. A bounded orbit can have a nontrivial contribution to the smoothing error in that case.

For large $R_n$ the two approximants admit the exact parallel formulas
$$
 \begin{aligned}
 B_{11}(q_n)&=\sum_{D\nmid k} k c_{1k}^2 q_n^{k/D},\\
 q_n U_{11}(q_n)&=\sum_{D\nmid k} k c_{1k}^2 q_n^{k/D}
                                    \frac{\pi k/D}{\sin(\pi k/D)}.
 \end{aligned}                                                    \tag{13}
$$
The first follows by (11) in the exterior coordinate, the second by differentiating (8). Every critical modulus is below $2$ by [Collar](Collar.md). The sine factor in the second line comes from using the entire plane.

In fact for $s=\log(q/4)\ge 2$, $s\le D$, there is a uniform bound
$$
          |qU_{11}(q)-B_{11}(q)|\le C/s^2.                        \tag{14}
$$
Put $b(s)=B_{11}(4e^s)$. Integrating by layers gives
$$
        qU_{11}(q)=\int_{\mathbb R} b(s+h)
                           \frac{e^h}{(1+e^h)^2}\,dh .
$$
This is an even averaging kernel of mass one. For $v\ge0$ formula (13) gives
$$
 b(v)=4^{1/D}e^{v/D}-\sum_{j\ge1} d_j e^{-jv/D},\qquad
 d_j=j c_{1,-j}^2 4^{-j/D}\ge0,\qquad\sum_j d_j\le4^{1/D}.
$$
On $[s/2,3s/2]$, $|b''|\le C(D^{-2}+s^{-2})$ by maximizing $x^2e^{-x s/2}$. Thus Taylor expansion and symmetry give (14) on $|h|\le s/2$. Outside this interval, monotonicity on the negative tail and the bound $4^{1/D}e^{(s+h)/D}$ on the positive tail give $O(e^{-s/4})$. This proves (14) without absolute estimates of the coefficients near the poles of the sine weight.

Choosing $q_n=4\exp(n^3)$, for example, makes (14) smaller than the $c n^{-5}$ excess in [Collar, §4](Collar.md#4-why-the-accuracy-does-not-transfer-to-the-limit). Even an exact removal of the smoothing error leaves an independent summation problem.

## 6. No algebraic elimination between the two sets of moments in the radius

For $P=P_n$ the following assertion about functions is unconditional. Take a finite list of distinct triples $(n,d,\lambda)$ with $n\ge2$, $d$ a positive integer and $\lambda\ne 0$ real. Put $t=\lambda r^d$ on a positive interval of $r$ with smooth fibers. For each triple include the upper triangles of
$$
          (B(t),C(t))\quad(t>0),\qquad
          (V(-t),U(-t))\quad(t<0).
$$
Then all the entries in this list are **jointly algebraically independent** over the field of regular expression germs of [Spirals, §5](Spirals.md#5-why-gamma-or-zeta-cannot-produce-an-identity-in-the-radius). This includes arbitrary complex constants, algebraic operations, exponentials, logarithms and unrestricted regular Gamma and zeta calls. This claim is about variation in $r$, allowing the constants to include $a$ itself.

Here are details to justify independence even at the same level. For one factor the monodromy closure is the full symplectic group by [Spirals](Spirals.md), unchanged by the finite covering away from zero and infinity. Among finite **nonzero** points of the $t$-line the set where local monodromy is nontrivial on the anti-part is exactly
$$
          S_n=\{\beta\gamma:\ \beta,\gamma
                          \text{ critical values of }P_n\}.
$$
Every product occurs since the map $K_z$ of [Spirals, (2)](Spirals.md#4-generating-the-symplectic-group) is nonzero on symmetric tensors. Indeed pair $K_z(v\otimes v)$ with $v\otimes v$ for a real $v$ outside the finitely many kernels of $B_\beta$. The result is strictly positive. In particular the monodromies there are nontrivial unipotents, so no finite positive power kills them.

Under the substitution the set has cardinality $d|S_n|$. At fixed $n,d$, equality of two such preimages would imply that the ratio of the two $\lambda$'s permutes $S_n$ by multiplication. It would be a root of unity. But the dyadic calculation of [Spirals, §1](Spirals.md) gives a unique member of $S_n$ of lowest dyadic valuation, namely $\beta_*^2$. This must be fixed, forcing the ratio to be one.

Thus for a pair with equal $n$ and distinct substitutions there is a loop acting by a nontrivial unipotent in one factor and trivially in the other. In particular even the connected simultaneous monodromy cannot link the two factors diagonally. Distinct $n$ have nonisomorphic simple Lie algebras. The connected group is the full product, by induction adding one simple Lie algebra at a time. Otherwise the new one would have to be a quotient of the preceding product, hence linked to one factor.

For each factor (4) or (11) is a nonzero row in a de Rham basis, up to signs and fixed scalar factors. Its orbit at a base point contains every nonzero row as the symplectic group acts transitively on nonzero vectors. Use the continuation argument of [Spirals, §5](Spirals.md) to keep all coefficients fixed while realizing a Zariski dense subgroup. This proves the assertion. It applies also if a row is replaced by the first $2g$ successive derivatives, starting in order zero, of one nonzero scalar period from that row, by the Wronskian argument there.

Thus no finite list of smaller sharp and smooth moment matrices at the indicated rescalings gives an algebraic recursion for a new matrix. The proof still allows analytic continuation, the jump in (7), and the integral transform used for (14).

The [differential equation and substitution test](Substitutions.md) give the initial data at zero and extend independence to arbitrary distinct nonconstant algebraic substitutions for $n\ge3$. At $n=2$ there is an explicit identity after a fractional linear change of parameter.
