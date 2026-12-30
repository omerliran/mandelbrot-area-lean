# A positive form from the critical values and a determinant

Informal proof for review, December 30, 2026. Let $P$ be a monic polynomial of degree $d\ge2$, $H=P'$, and $R>\max_{H(b)=0}|P(b)|$. Put $U=\{|P|<R\}$ and $dm=dA/\pi$. For functions holomorphic past $\overline U$ use
$$
 \mathcal B(f,g)=\int_U f\bar g\,dm
                   -\frac R{2\pi}\int_{\partial U}
                                     \frac{f\bar g}{|H|}\,|dz|.
$$
As in [QuotientBands §§2–3](QuotientBands.md),
$$
 \begin{aligned}
    \mathcal B(Hq,f)&=-\int_U P q'\bar f\,dm,\\
    \mathcal B(Hq,Hq)&=-\int_U (R^2-|P|^2)|q'|^2dm.                 \tag{1}
 \end{aligned}
$$
For the class of $f$ modulo $H$, specified by its Hermite data at the critical points, define
$$
         \boxed{\displaystyle
      \mathcal G_R(f,f)=\sup_q\mathcal B(f+Hq,f+Hq),}                \tag{2}
$$
taking the supremum over functions holomorphic past $\overline U$. The ambiguity of a representative is precisely addition of such an $Hq$.

The supremum is attained, and (2) defines a positive definite Hermitian form on the $d-1$ dimensional critical algebra. For its Gram matrix $G_R$ in **any monic basis in successive degrees $0,\ldots,d-2$**,
$$
                    \boxed{\displaystyle
             \det G_R=(R/d)^{d-1}.}                                 \tag{3}
$$
The proof uses an antilinear involution on the maximizing functions after integration.

Apply this to $P=P_n$, where $P_0(z)=z,\ P_{n+1}(z)=P_n(z)^2+z$, $d=2^n$. For any sequence $R_n\to\infty$ with $\log R_n=o(d)$,
$$
 \boxed{\displaystyle
      \lim_{n\to\infty}\mathcal G_{R_n}(1,1)=\frac{|M|}{\pi}.}        \tag{4}
$$
For example $R_n=d$ for large $n$ works. A complementary minor giving the entry itself is identified in §3. The determinant (3) alone does not give this minor.

## 1. The maximizing representatives

The domain $U$ is simply connected and bounded by an analytic Jordan curve. Indeed all critical values lie strictly inside the level, so its exterior is an unbranched cover of the exterior punctured at infinity. It is connected by the maximum principle, since a bounded component with $|P|>R$ is impossible. The cover of a circle has one component by connectedness of this covering of an annulus. The absence of branching through the level gives the assertion up to the boundary.

For a candidate representative $g$ choose a primitive $L$ in a neighborhood of $\overline U$. Consider the condition that
$$
              (\mathcal J L)(z)=P(z)\overline{L(z)}/R
                                \quad(z\in\partial U)                \tag{5}
$$
be the trace of a function holomorphic past $\overline U$. If so, the extension is unique, also denoted by $\mathcal J L$. Applying the operation twice is the identity, by the boundary values. For every $q$ as in (2),
$$
    \int_U P q'\bar g\,dm=\frac1{2\pi i}
                    \oint_{\partial U}q' P\bar L\,dz=0 .
$$
By (1) this makes $g$ a maximizer, unique up to addition of a constant times $H$.

Choose a conformal map $\phi$ of the unit disk onto $U$. It extends biholomorphically across the circle by analytic reflection. The proper map
$$
       b(v)=P(\phi(v))/R=\lambda N(v)/D(v),\qquad
       N(v)=\prod_{\nu=1}^d(v-a_\nu),\quad
       D(v)=\prod_{\nu=1}^d(1-\overline{a_\nu}v)
$$
is a Blaschke product of degree $d$, $|\lambda|=1$. In fact divide out the disk factors of the zeros and use the maximum principle on the quotient and its reciprocal. The condition (5) is exactly
$$
   L\circ\phi=p/D,\quad \deg p\le d,\qquad
       (\mathcal J L)\circ\phi=\lambda p^*/D,\quad
       p^*(v)=v^d\overline{p(1/\bar v)} .                            \tag{6}
$$
Indeed on the circle the numerator on the right is $\lambda v^d\overline{D(L\circ\phi)}$, and absence of negative frequencies is equivalent to the degree bound.

The $d+1$ dimensional space in (6) maps to the critical algebra by $L\mapsto[L']$. Its kernel is exactly the span of $1,P$. Both are in the kernel and if $L'=H q$ is a maximizer for the zero class then (1) gives $q'=0$. Thus this map is onto. This proves attainment for every class. The map $\mathcal J$ preserves the kernel, exchanging $1$ and $P/R$, so it induces an antilinear involution
$$
                       j[L']=[(\mathcal J L)'] .
$$
The maximizers give a Hermitian form by restriction of $\mathcal B$, since $H$ is orthogonal to everything by (1).

## 2. A bilinear residue and positivity

Use the symmetric complex bilinear pairing on classes
$$
    \eta(f,g)=\sum_{H(c)=0}\operatorname{Res}_{z=c}
                   \frac{f(z)g(z)}{H(z)}\,dz .
$$
Take one residue per distinct root with the full order in $H$. For any $f$ and maximizing $g=L'$,
$$
    \boxed{\displaystyle
          \mathcal G_R(f,g)=\mathcal B(f,g)
                  = R\,\eta(f,jg).}                                  \tag{7}
$$
The first equality holds by stationarity of $g$. To see the second, differentiate (5) on the boundary,
$$
        R(\mathcal J L)'\,dz=H\bar L\,dz+P\bar g\,d\bar z .
$$
Multiply by $f/H$ and integrate with factor $1/(2\pi i)$. The first term gives the area integral by Stokes, the second gives the subtraction since $P\,d\bar z=-iR H\,|dz|/|H|$.

For polynomial representatives $\eta$ extracts $[z^{-1}](fg/H)$ at infinity. In any of the stated monic bases its matrix $T$ vanishes before the antidiagonal and equals $1/d$ on the antidiagonal. Thus $|\det T|=d^{1-d}$. Write $jg=D_j\bar g$ in columns, so $D_j\overline{D_j}=I$. In the convention $\mathcal G_R(f,g)=f^t G_R\bar g$, (7) gives
$$
      G_R=R T D_j,\qquad
        G_R\overline T^{-1}\overline{G_R}=R^2 T,\qquad
               |\det G_R|=(R/d)^{d-1}.                              \tag{8}
$$

To determine the signature deform $P$ to $z^d$ by
$$
        P_t(z)=t^d P(z/t),\quad 0<t\le1,\qquad P_0(z)=z^d
$$
in this paragraph. All finite critical values scale by $t^d$, so $R$ stays admissible. We verify continuity in the fixed monomial basis, including at collisions.

Near each parameter $t_0$ choose an interior base point of $U_{t_0}$ and normalize the disk maps to take zero there with positive derivative. Here the subscript denotes the varying polynomial at fixed radius. They vary locally uniformly on the open disk. Indeed the domains are uniformly bounded, every compact subset of the limiting domain is eventually inside, and every point strictly outside its closure stays outside. Take normal limits of maps and inverses on compact subsets. The derivative of the maps at zero stays bounded below by the radius of a fixed inner disk at the base point by Schwarz's lemma. The open mapping and maximum principles place both limits inside the correct domains, so they are inverse by passage to the limit. Uniqueness identifies the limits.

It follows that $b$ varies locally uniformly, its $d$ zeros vary continuously as a multiset by Rouché's theorem, and hence $D,\lambda$ are continuous. Take the primitives (6) for $p=1,v,\ldots,v^d$. Their derivatives and those of their reflections vary continuously on compact subsets of the limiting domain in the $z$ coordinate. To get their class coordinates use $\eta$ against the monomials, evaluated on fixed small contours enclosing clusters of critical points inside that domain. This operation is continuous since the denominator stays nonzero on those contours, and $T$ is continuous and invertible. Select $d-1$ independent columns locally to obtain continuity of $D_j$ and $G_R$ by (7).

At $z^d$, the functions $z^{i-1}$ for $1\le i\le d-1$ already maximize by (6). Their Gram matrix is diagonal with entries $R^{2i/d}(1/i-1/d)>0$. By continuity and (8) no eigenvalue crosses zero. This proves positive definiteness and (3).

## 3. Complementary minors and a control

Let $G_R[k]$ denote the leading principal block of order $k$ and use $\det G_R[0]=1$. For $0\le k\le d-1$,
$$
       \boxed{\displaystyle
         \det G_R[d-1-k]=(R/d)^{d-1-2k}\det G_R[k].}                \tag{9}
$$
Indeed $G_R^{-1}=R^{-2}\overline T^{-1}\overline{G_R}T^{-1}$ by (8). The last $k$ rows of $T^{-1}$ are supported in the first $k$ columns, with antidiagonal $d$. By symmetry the last $k$ columns are supported in the first $k$ rows. Hence the last principal minor of order $k$ of the inverse is $(d/R)^{2k}\det G_R[k]$, using reality of each Hermitian determinant. Apply the complementary minor identity and (3). At $k=1$ this gives
$$
               \mathcal G_R(1,1)=(d/R)^{d-3}\det G_R[d-2].          \tag{10}
$$
When $R=d$ the full determinant is one and no prefactor is needed.

The full determinant is independent of $P$. The entry can vary even in the one-critical-point family $P=z^d+c$. Write $\alpha=c/R$, $C=(R(1-|\alpha|^2))^{1/d}$. A disk map and its Blaschke product are
$$
        \phi(v)=\frac{Cv}{(1+\bar\alpha v^d)^{1/d}},\qquad
        b(v)=\frac{v^d+\alpha}{1+\bar\alpha v^d}.
$$
Take the branch equal to one for the denominator at zero. The formula for $\phi^d$ shows injectivity up to a $d$th root of unity, then equivariance gives injectivity. The boundary and properness give surjectivity. The primitive with
$$
      L_i\circ\phi=\frac{C^i v^i}{i(1+\bar\alpha v^d)}
$$
has $[L_i']=[z^{i-1}]$, since its difference from $(\phi(v))^i/i$ vanishes to order at least $i+d$. The reflected numerator is $C^i v^{d-i}/i$, so $j[z^{i-1}]=((d-i)/i) C^{2i-d}[z^{d-i-1}]$. Thus the monomial matrix is diagonal with entries
$$
          \frac R d\frac{d-i}{i} C^{2i-d}.
$$
In particular for $d>2$ the first entry changes with $|c|$ even though the determinant and all identities (9) persist.

## 4. Uniform comparison with the area integral

Use $U_t=\{|P|<t\}$ and suppose now that $R/2>\max_{H(c)=0}|P(c)|$. We show for $f$ holomorphic past $\overline U_R$ and holomorphic on $U_{2R}$ that
$$
 \boxed{\displaystyle
  \left|\mathcal G_R(f,f)-\int_{U_R}|f|^2dm\right|
   \le C_0\left(
      \int_{U_{R/2}} |P/R|^2 |f|^2dm
         +\int_{U_{2R}\setminus U_{R/2}}|f|^2dm\right),}           \tag{11}
$$
with an **absolute** constant. The right side may be infinite. For the boundary cost apply submean on the annulus $1/2<|w|<2$ to
$$
               \sum_{P(z)=Rw} R^2 |f(z)/H(z)|^2 .
$$
The circle mean is the boundary cost, and its area integral on the annulus is the last integral in (11).

For the gain in (2), optimize first over scalar multiples of $q$. By (1),
$$
   \mathcal G_R(f,f)-\mathcal B(f,f)=
     \sup_{u\ne0}\frac{\left|\int_{U_R}(P/R)u\bar f\,dm\right|^2}
                           {\int_{U_R}(1-|P/R|^2)|u|^2dm},          \tag{12}
$$
where $u=q'$ can be any function holomorphic past $\overline U_R$. Over $U_{R/2}$ Cauchy–Schwarz gives the first bound in (11). It remains to bound the outer part of the numerator by the same denominator times the collar integral, up to an absolute factor.

Use the exterior inverse $Z$ defined by $P(Z(v))=Rv^d$ for $|v|>2^{-1/d}$. Put $s=d\log|v|$, $h=\log 2$ and expand on the relevant collars
$$
        u(Z(v))Z'(v)=\sum_{k\in\mathbb Z}u_k v^{k-1},\qquad
        f(Z(v))Z'(v)=\sum_{l\in\mathbb Z}f_l v^{l-1}.
$$
Angular integration pairs $u_k$ only with $f_{k+d}$. With $x=k/d$, the three radial weights for this term, the denominator on the inner collar, and the $f$ integral on the whole collar are respectively $2/d$ times
$$
 \begin{aligned}
       A_x&=\int_{-h}^0 e^{2(x+1)s}\,ds,\\
       B_x&=\int_{-h}^0 (1-e^{2s})e^{2xs}\,ds,\qquad
       C_x=\int_{-h}^h e^{2(x+1)s}\,ds .
 \end{aligned}
$$
We have $A_x^2\le C B_x C_x$ uniformly. For $x\le0$, at least half the mass of $e^{2xs}$ on the negative interval lies in $[-h,-h/2]$, so $B_x\ge c A_x$ and $C_x\ge A_x$. For $x\ge0$, $A_x\le1/(2(x+1))$, $B_x\ge c e^{-2xh}$ on integrating the first half, and $C_x\ge c e^{2xh}/(1+x)$ by direct integration. Applying Cauchy–Schwarz to the paired terms proves (11). All uses of Parseval follow first on interior circles and then by integration, with absolute convergence of the paired sum from the same estimate.

## 5. Passage to the parameter set

Take $P=P_n$, $R=R_n$ as in (4). All critical values have modulus at most two by [DerivativeList](DerivativeList.md). The sets $U_{2R}$ stay bounded for large $n$, since for $|z|\ge4$ the recursion gives $|P_{k+1}(z)|\ge |P_k(z)|^2/2$, so $|P_n(z)|\ge 2(|z|/2)^d$. At each fixed $z\notin M$ the same repeated estimate after escape past a sufficiently large threshold gives $\liminf d^{-1}\log |P_n(z)|>0$. Since $M\subset U_{R/2}$ for large $n$,
$$
        \delta_n=m(U_{2R}\setminus M)\longrightarrow0 .
$$
Consequently for every $|f|\le1$ holomorphic on $U_{2R}$,
$$
     \boxed{\displaystyle
   \mathcal G_R(f,f)=\int_M|f|^2dm+O\big(R^{-2}+\delta_n\big).}       \tag{13}
$$
Indeed in (11) use $|P|\le2$ on $M$ and $|P/R|\le1/2$ on the remainder of the inner domain. The same error applies to two such functions by polarization. This proves (4) and, taking $R=d$ for large $n$, gives
$$
                   \boxed{\displaystyle
             |M|=\pi\lim_{n\to\infty}\det G_d[d-2].}                \tag{14}
$$
This is a limit of positive minors. The reduction does not evaluate the remaining limit.

## 6. Algebraic entries at finite degree

If the coefficients of $P$ and the real number $R$ are algebraic, all entries of $G_R$ in the monomial basis are algebraic. The integrals in its definition might obscure this.

Choose an algebraic noncritical base point $z_0$ in $U$ whose image $P(z_0)$ is a regular value. Normalize $\phi(0)=z_0$, $\phi'(0)>0$. There are only finitely many Blaschke products of degree $d$ up to disk precomposition whose critical values belong to the finite prescribed set $S$ of values of $P/R$ at its critical points. Indeed over the punctured disk with $S$ removed the covering is specified up to equivalence by its permutations on finitely many generators. Equivalence there is holomorphic by local inverses. It extends in both directions across the finitely many missing points by removability. Each such class has finitely many representatives with
$$
        b(0)=P(z_0)/R,\qquad b'(0)/P'(z_0)>0\ \text{real},
$$
since we can choose any one preimage of this regular value and the derivative fixes rotation.

These conditions on $\lambda$, the ordered zeros in the open disk and the critical values are semialgebraic over the real algebraic numbers. For example the last condition on values reads
$$
     |v|<1,\quad N'(v)D(v)-N(v)D'(v)=0
           \quad\Longrightarrow\quad
                \prod_{s\in S}(\lambda N(v)-sD(v))=0
$$
for every complex $v$. Use real and imaginary parts and real closed field quantifier elimination. The resulting finite set has only algebraic coordinates, since each one-dimensional projection is finite and its members must be roots of defining polynomials. In particular this applies to the actual $b$.

At each zero $\xi$ of $b'$ in the disk the point $c=\phi(\xi)$ is algebraic. If $c$ has critical multiplicity $m$, then $\phi$ has algebraic jets there, in the sense of Taylor coefficients at $\xi$. Indeed compare $P(\phi)=Rb$ near $\xi$. The first nonconstant terms give an algebraic equation for the nonzero $\phi'(\xi)$ of degree $m+1$ and then successive coefficients enter linearly with nonzero multiplier. The inverse jets are algebraic as well. Formula (6) on a polynomial basis now gives algebraic Hermite data for the derivatives of all these primitives and their reflections. Solving the resulting finite linear systems proves the assertion by (7). This proof of algebraicity requires the correct branch matching. Prescribing the critical values alone need not specify it.

[Exact checks](check_critical_metric.py) use $P=(z^2-a)^m$, $R=1$, $a,b$ real rational with $b>0$, $a^2+b^2=1$ and $0<|a|<1$. Then
$$
          \phi(v)=bv/(1-av^2)^{1/2},\qquad
          P(\phi(v))=\left(\frac{v^2-a}{1-av^2}\right)^m.
$$
The calculation independently integrates the signed form on the disk by rational residues, changes to the physical monomial basis by jets, compares (7), checks positivity and tests (3), (8), (9). It includes repeated critical points. This supplies finite tests of the formulas only.
