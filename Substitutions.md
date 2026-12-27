# Which changes of variable can relate two area integrals?

Informal mathematics, December 27, 2026. Use the [two moment pairs](PlaneMoments.md) on $C_t:P_n(x)P_n(y)=t$, with $P_n(c)=f_c^n(0)$, $D=2^{n-1}$ and $g=D(D-1)/2$. At $t=q>0$ the sharp pair $B(q),C(q)$ gives sublevel moments and their derivatives. At $t=-q<0$ the smooth pair $V(q),U(q)$ gives weighted moments on the plane and their derivatives.

* There is a common differential equation, with initial data at zero given by algebraic numbers and logarithms.
* For $n=2$ an exact identity connects the sharp and smooth pairs via $q\mapsto q/(1+16q)$.
* For $n\ge3$ even arbitrary **algebraic** substitutions cannot give such a relation between different fibers as functions. More precisely, on a connected smooth compact complex curve take nonconstant meromorphic functions $f_i$ and levels $n_i\ge3$ with all pairs $(n_i,f_i)$ distinct. The simultaneous connected monodromy of the anti-swap systems of $C_{n_i,f_i}$ is the full product of symplectic groups. Use a nonconstant meromorphic coordinate on the compact base, or a local algebraic branch thereof. In particular, on a common regular subinterval away from critical products where each substitution is positive or negative real, all upper triangle entries of the corresponding sharp or smooth pairs are jointly algebraically independent over regular expression germs as in [Spirals, §5](Spirals.md#5-why-gamma-or-zeta-cannot-produce-an-identity-in-the-radius).

This is a statement about identities of functions on intervals. It does not exclude extra relations at isolated arguments or in the limit $n\to\infty$. No arithmetic period hypothesis is needed.

## 1. The differential equation

Put $P=P_n$. Let $\mathcal A$ be the space of polynomials of degree at most $D-1$ centered so their values at the roots of $P$ sum to zero. Use the two classes
$$
 H(A,B)=\frac{A'(x)B'(y)}{P(x)P'(y)}\,dx,\qquad W(A,B)=B(y)\,dA(x)
$$
from [PlaneMoments, §2](PlaneMoments.md#2-evaluating-the-tubes). Here $A,B\in\mathcal A$, and the classes are viewed as rows acting on tensor arguments. Define operators $T,R$ on $\mathcal A$ by division
$$
                       PA'=(TA)'+P'RA .
$$
Take $(TA)'$ to be the remainder and center its primitive. The quotient $RA$ is already centered since $RA(r)=-(TA)'(r)/P'(r)$ at roots $r$, and interpolation gives zero sum. In derivative coordinates $T$ is multiplication by $P$ modulo $P'$. On the tensors put
$$
           K=T\otimes T,\quad N=R\otimes I+I\otimes R,\quad L=R\otimes R .
$$
For example $WK$ at $A,B$ means $W(TA,TB)$. With $\nabla$ denoting differentiation in $t$ along transported cycles, we have
$$
 \boxed{\quad \nabla W=H,\qquad
       (\nabla H)(tI-K)=H(N-I)-t^{-1}WL .\quad}                   \tag{1}
$$
The exceptional finite parameters are zero and the products of two critical values of $P$. The system preserves symmetric tensors and hence describes the anti-swap periods.

To verify (1), set $u=P(x)$, $v=P(y)$, $A_u=A'(x)/P'(x)$ and $B_v=B'(y)/P'(y)$. Introduce
$$
                         J(A,B)=A(x)B(y)\,du/u .
$$
It has zero residues. At $x=\infty$ replace $B(y)$ by its value at the limiting root. The error cannot contribute by the degree bound, and $A(x)d\log P(x)$ has zero residue at infinity by centering. At $y=\infty$ use $du/u=-dv/v$. Differentiate at fixed $x$ on representatives avoiding the exceptional fibers of the projection. This gives $\nabla W=H$ and $\nabla J=W/t$ modulo exact forms. Also
$$
       W=(uA_u)B\,du/u\equiv A(v B_v)\,du/u,\qquad
       tH=(uA_u)(vB_v)\,du/u .
$$
The first equivalence follows by subtracting $d(AB)$. Multiplying out
$(uA_u-RA)(vB_v-RB)=(TA)_u(TB)_v$
and using these identities gives $tH=HK+WN-JL$. Differentiation proves (1).

## 2. Root data at zero

The cycle $\delta$ gives the rows $W_\delta=-V$ and $H_\delta=U$ at $t=-q$ for $q>0$ off the finite exceptional set. Take real algebraic test polynomials in $\mathcal A$.

Let $q>0$ tend to zero, with $r,s$ ranging over the complex roots of $P$. Set
$$
     a_r=\frac{A'(r)}{P'(r)},\qquad b_s=\frac{B'(\bar s)}{P'(\bar s)},\qquad
     C=\sum_r a_r b_r .
$$
Then
$$
 \begin{aligned}
 W_\delta(A,B;-q)&\longrightarrow -\sum_r A(r)B(\bar r),\\
 H_\delta(A,B;-q)&=-C\log q+\sum_r a_r b_r\log|P'(r)|^2
                         -\sum_{r\ne s}a_r b_s\log|r-s|^2+o(1).
 \end{aligned}                                                     \tag{2}
$$
For $W$, change variables to $P(c)$ with the $|P'|^2$ factor. The kernel $q/(|u|^2+q)^2$ has unit mass in $dm$ and concentrates at zero. The branch sum grows only as $O(1+|u|^{2-2/D})$, so the tail at any fixed distance from zero tends to zero.

For $H$ write the product of the two partial fractions of $A'/P,B'/P$ and multiply by $|P|^2/(|P|^2+q)$. Work first on a large disk of radius $R_0$. For $r\ne s$, domination applies. The integral of $1/((c-r)(\bar c-\bar s))$ there is
$$
                     \log R_0^2-\log|r-s|^2+o_{R_0\to\infty}(1),
$$
by applying the planar Cauchy formula to $\log|c-s|^2/(c-r)$ off small disks about the two points. For $r=s$, remove a small disk of radius $\epsilon$. Outside, the answer is $\log R_0^2-\log\epsilon^2+o_{R_0\to\infty}(1)$ after sending $q$ to zero. Inside, write $P(c)=(c-r)G(c)$. Replacing $|G(c)|^2$ by $|G(r)|^2$ changes the integral by $o_{q\to0}(1)$, by domination by a constant times $1/|c-r|$. The resulting radial integral gives $\log(\epsilon^2|P'(r)|^2/q)+o(1)$. All large-circle terms cancel because both partial fraction sums of coefficients vanish. The original tail is uniformly integrable by the bidegree estimate. This proves (2).

These data determine the whole slit solution of (1). Indeed $K$ is invertible as all critical values are nonzero. For the difference of two solutions with the same data, $H=o(1)$ and $W(t)=\int_0^t H(s)\,ds$ along the negative interval. The second equation bounds $\|H'(t)\|$ by a constant times $\sup_{s\in[t,0]}\|H(s)\|$. Integration on a sufficiently short interval forces the difference to vanish. Continuation then gives equality throughout. The coefficients in (2) involve only algebraic numbers and ordinary logarithms of positive algebraic numbers.

## 3. A change of variables that works

For $P=x^2+x$ use $A=x+1/2$. Here $RA=A/2$ and $TA=-A/4$. Thus (1) is the scalar equation
$$
                    W''(t)+\frac{4W(t)}{t(16t-1)}=0 .
$$
Use $B,C,V,U$ for the single entries, with $B'=C$ and $V'=U$. For every $q>0$ put $w=\sqrt{1+16q}$ and $p=q/w^2$. We have
$$
 \boxed{\displaystyle
   w^2U(q)B(p)+\big(V(q)-2q U(q)\big)C(p)=w .}                    \tag{3}
$$
Indeed $V''=-4V/(qw^2)$ and $B''(p)=4w^4B(p)/q$. Then $Y=wB(p)-2q C(p)/w$ satisfies $Y'=-C(p)/w$ and $Y''=-4Y/(qw^2)$. The Wronskian $UY-VY'$ is constant. At $q\downarrow0$, $V\to 1/2$, $U=O(1+|\log q|)$, $C\to2$ by (11) of [PlaneMoments](PlaneMoments.md), and $Y=O(q)$. Thus the constant is one. Multiplying by $w$ proves (3).

## 4. A matrix that detects the target parameter

Now take $n\ge3$. We will show that an isomorphism of two pulled-back anti-swap local systems, even on a finite cover, forces the substitutions to coincide. On the holomorphic subspace use the symmetric bilinear form with one-form values
$$
    \mathcal K(\alpha,\beta)=\langle\nabla\alpha,\beta\rangle\,dt,
$$
where the pairing is (5) of [PlaneMoments](PlaneMoments.md). The form is tensorial in the holomorphic frame since two holomorphic forms have zero pairing. Its symmetry follows by differentiating that zero pairing. This is the Kodaira–Spencer pairing.

Let $a,b$ range over the critical points of $P$, all simple by [Spirals, §1](Spirals.md). In the frame indexed by $H(A,B)$, identify a polynomial $A$ with $(A'(a))_a$. This is an isomorphism. Then $\mathcal K$ on the full ordered tensor space is diagonal in the corresponding interpolation basis, with entries
$$
            \frac{dt}{t P''(a) P''(b)(t-P(a)P(b))} .                \tag{4}
$$
On the anti-part use unordered pairs allowing repetitions. The entries change by constant factors depending only on symmetrization.

To prove this, use $Q(A,C)=\sum_{P(r)=0} A(r)C'(r)/P'(r)$ in the pairing from [PlaneMoments](PlaneMoments.md). The division in §1 gives
$$
 Q(RA,C)
 =-\sum_r\frac{(TA)'(r)C'(r)}{P'(r)^2}
 =\sum_{P'(a)=0}\frac{A'(a)C'(a)}{P''(a)}.
$$
Indeed sum the residues of $(TA)'C'\,dx/(P P')$, using $(TA)'(a)=P(a)A'(a)$ and zero residue at infinity. Now pair (1) with $H(C,E)$, using $\langle W,H\rangle=-Q\otimes Q$ in the indicated arguments. The operator $T$ is diagonal with entries $P(a)$, proving (4).

## 5. Frames up to the punctures

Use the symmetric averages
$$
      \alpha_{ij}=\frac{x^iy^j+x^jy^i}{2P(x)P'(y)}\,dx,
              \qquad 0\le i\le j\le D-2.
$$
They are global holomorphic frames on smooth finite fibers, by [PlaneMoments, §2](PlaneMoments.md#2-evaluating-the-tubes). We need the following two bounds in a sector of bounded argument near any puncture, in local coordinate $u$ on the base.

1. The periods of each specified local frame against flat cycles are $O(1+|\log |u||)$.
2. The largest eigenvalue of its squared Hodge norm matrix is $O(1+|\log|u||)$, and the smallest stays bounded below by a positive constant. The squared norm here is $i\int \alpha\wedge\bar\alpha$.

At finite targets use the $\alpha_{ij}$ themselves. The only singularities of the central curves are ordinary nodes. At zero use $P(x),P(y)$ as local coordinates, and at a nonzero critical product use the nondegenerate quadratic part since the critical points are simple. Points at infinity on these fibers are smooth since the roots of $P$ are simple. In plumbing coordinates $ab=\tau$ at a node, with $\tau$ the displacement from the singular parameter, the residue forms are holomorphic multiples of $da/a$. Indeed this is the residue of the local area form divided by $ab-\tau$, times a holomorphic factor. Away from the nodes they are uniformly regular. On the smooth locus of the central fiber they remain linearly independent, since a numerator of bidegree at most $(D-2,D-2)$ cannot vanish on the entire reduced divisor of bidegree $(D,D)$ unless it vanishes identically.

At infinity write $t=s^{-D}$ after a finite cover and use the local frame
$$
                      \widetilde\alpha_{ij}=s^{-(D-1-j)}\alpha_{ij}.
                                                                    \tag{5}
$$
Put $\widetilde P(a)=a^D P(1/a)$. For bounded $x$ and large $y$, take $v=1/(sy)$. The equation becomes
$$
                       v^D=P(x)\widetilde P(sv).
$$
At $s=0$ we obtain the smooth affine curve $v^D=P(x)$, a connected cover since a simple root has full cyclic ramification. On this chart the forms (5) limit, up to nonzero constants, to
$$
                         x^i v^{-1-j}\,dx .
$$
For $i<j$ the exchanged term vanishes by its extra power $s^{j-i}$. These forms are regular at finite branch points, since $dx$ vanishes to order $D-1$ there. This regularity holds in the family by solving for $x$ near $v=0$ and substituting the equation into $P(x)P'(y)$. The forms are independent by the distinct powers of $v$ over $\mathbb C(x)$ and independence of the powers of $x$. The exchanged chart has the same bounds.

At the corner take $a=1/x$, $b=1/y$ and $A=a/\widetilde P(a)^{1/D}$, $B=b/\widetilde P(b)^{1/D}$ with the roots equal to one at zero. Normalization separates $(AB)^D=s^D$ into $D$ charts $AB=\zeta s$ with $\zeta^D=1$. These give the annuli between the two preceding charts and exhaust the remaining region. In each one the ordered term of (5) is $A^{j-i}$ times a holomorphic unit times $dA/A$, and the exchanged term has the corresponding $B^{j-i}$ factor. This follows by replacing $P(x)P(y)$ by $s^{-D}$ before dividing by the power in (5).

In all these models the periods on the smooth pieces stay bounded. Flat cycles in a bounded-angle sector can be represented by finitely many paths there, core loops and bounded-winding crossings of the annuli. Indeed take a marking on the compact pieces with boundary by smooth local trivialization, and interpolate the arguments at the ends of each annular crossing, keeping a fixed winding number. Integrating the bounded multiples of $da/a$ on crossings costs at most logarithmic growth. Integrating their squared norms on the annuli has the same bound. The lower norm bound follows by restriction to finitely many smooth disks of the central fiber that already detect every linear combination, using finite dimensionality and independence on the smooth locus. All bounds persist after finite ramification. In particular every period of the **original** frame tends to zero at infinity by (5).

## 6. Recovering local data from the pairing

Take a nonconstant meromorphic target $t=f$ on a smooth compact base, passing to a cover with $s$ as above. At any point let $e$ denote the ramification index, with $e=1$ allowed. Write the matrix of the pulled-back pairing $\mathcal K$ in the local frame of §5, with the differential $du/u$ factored out. Consider the orders of its Smith factors, that is, the powers of $u$ left after invertible holomorphic row and column operations. Let $Z$ be the finite set of products of critical values. For $z\in Z$ let $r_z$ be the number of unordered critical point pairs giving $z$, allowing repetitions. The orders are
$$
\begin{array}{c|l}
 f & \text{orders}\\ \hline
 0 & 0\text{ repeated }g\text{ times}\\
 z\in Z & 0\text{ repeated }r_z\text{ times},\ e\text{ repeated }g-r_z\text{ times}\\
 \text{other finite nonzero} & e\text{ repeated }g\text{ times}\\
 \infty & (j-i)e/D \quad(0\le i\le j\le D-2).
\end{array}                                                        \tag{6}
$$

The finite cases follow directly from (4). There $0<r_z<g$ since there is more than one critical product by the dyadic valuations in [Spirals, §1](Spirals.md). At infinity first work in $s$ with $ds/s$ factored out. By (4) the determinant before frame change has order $Dg$. The frame change (5) reduces this by $2\sum_{i\le j}(D-1-j)$, leaving exactly $\sum_{i\le j}(j-i)=\binom D3$.

In fact row $(i,j)$ is divisible by $s^{j-i}$. For column $(k,\ell)$, expanding (4) after frame change gives the initial power $s^{2-D+j+\ell}$ followed by increments of $D$. Only the initial power can cause a problem. Its coefficient is proportional to
$$
       M_{ik}M_{j\ell}+M_{i\ell}M_{jk},\qquad
               M_{ik}=\sum_{P'(a)=0}\frac{a^{i+k}}{P''(a)} .
$$
But $M_{ik}=0$ when $i+k<D-2$ by interpolation on $P'$. Since $k\le\ell$, a nonzero coefficient requires $i+\ell\ge D-2$, giving the desired divisibility. Removing these row powers leaves an invertible holomorphic matrix by the determinant order. This proves the Smith orders in $s$. Pullback multiplies them by $e/D$ because $s$ has that order and $ds/s$ pulls back to a unit times $du/u$.

The four rows of the table are distinguishable. At infinity there are at least three distinct exponents since $D\ge4$. Moreover the table recovers $e$ at every point except those over zero.

## 7. From flat intertwiners to equality of functions

By [Spirals](Spirals.md) each individual connected monodromy group is the full symplectic group. Indeed each nonconstant substitution becomes a finite covering after deleting finitely many points, preserving the connected closure. A proper joint connected subgroup projecting onto all factors would identify two simple Lie algebras diagonally. This follows by induction, since the kernel over the earlier factors projects to an ideal of the last simple Lie algebra. In the graph case the quotient must come from one previous factor. The dimensions force equal $n$.

For that pair pass to a finite cover killing the component group and compactify. The two standard representations of the common symplectic Lie algebra are isomorphic, as type $C_g$ has no diagram automorphism. Thus there is an invertible flat intertwiner $T$ between the two anti-swap cohomology systems on the open base. One may take it rational, since the one-dimensional space of intertwiners over $\mathbb C$ is given by rational linear equations and every nonzero intertwiner is invertible. The alternating pairings agree under $T$ up to a nonzero constant by irreducibility. Pass to a further common cover to use the frames of §5 at all poles. Denote the two meromorphic substitutions there by $f,h$.

First $T$ maps the holomorphic subspace onto the holomorphic subspace. Indeed for any two **original** frame elements consider the scalar
$$
              \langle T\alpha_{ij}(f),\alpha_{k\ell}(h)\rangle .
$$
It is holomorphic and single-valued on the common smooth open. By §5 in flat frames it has at most squared logarithmic growth and tends to zero at any pole of $f$, even when the other target has a node. Thus it extends over each puncture, and on the compact base it vanishes identically. The holomorphic subspace is Lagrangian, proving the claim.

Since $T$ is real and respects the alternating form up to a constant, the Hodge norms are proportional. By both bounds of §5, the transition between the **local** frames and its inverse have growth at most $O(\sqrt{1+|\log |u||})$. Both extend holomorphically, so the local transition is invertible up to the puncture. Flatness identifies the two pairings $\mathcal K$ up to this invertible congruence and the constant factor. Therefore (6) is identical for the two maps at every point.

In particular $df/f$ and $dh/h$ have the same divisor. At zeros and poles they have simple poles. Elsewhere they have order $e-1$ with $e$ determined by (6). Their ratio is constant, and it is one by equality of the residues at a pole of $f$, where (6) also recovers $e$. Hence $f=\rho h$ for a nonzero constant $\rho$. The common preimage of $Z$ and surjectivity imply $\rho Z=Z$. As in [PlaneMoments, §6](PlaneMoments.md), the multiplier must be a root of unity and the unique element of lowest dyadic valuation in $Z$ must be fixed. Thus $\rho=1$, proving equality already on the original base.

This contradiction proves the full product assertion. The continuation argument of [Spirals, §5](Spirals.md#5-why-gamma-or-zeta-cannot-produce-an-identity-in-the-radius) works on the common algebraic curve as well. Begin away from the finitely many branch values of the chosen coordinate and the auxiliary algebraic maps, and perturb loops away from the countable exceptions in continuing the coefficient expressions. As in [PlaneMoments, §6](PlaneMoments.md), each full moment row is a nonzero period row in a basis, so its symplectic orbit contains every nonzero row. This proves the stated joint algebraic independence.
