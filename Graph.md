# A graph projection detects the two phases at every scale

Informal mathematics, 27 December 2026. We use [Transfer](Transfer.md) and [JetTrace](JetTrace.md). Put $dm=dA/\pi$. For compact $K$ with null boundary define
$$
     b_t=b(t\mathbf1_K),\qquad D_K(t)=\sup_{|u|\le t}
                                       m(K\mathbin\triangle(K+u)).
$$
If $K$ is contained in a disk of radius $R$, then for $0<t\le R$ and $L=2+\log(R/t)$
$$
  \boxed{\qquad c\,\frac{D_K(t)\log L}{L}
                    \le b_t \le C\,D_K(t) .\qquad}                     \tag{1}
$$
The constants are absolute. In particular the two quantities have the same upper and lower logarithmic power exponents, with no assumption on the areas of boundary neighborhoods or the sizes of disks on either side. The upper bound follows by a smoothing argument. The proof below gives a pointwise statement at every center and every positive scale.

## 1. The local trace of an eigenfamily

For a bounded operator $B$ put
$$
       Q(B)=(I+B^*B)^{-1}-(I+BB^*)^{-1}.
$$
Suppose $C$ has trace-class self-commutator, and is spanned in the closed linear sense by the values of a nowhere vanishing holomorphic eigenvector family with eigenvalue $z$ on a bounded open set $\Omega$. Then for $s>0$,
$$
  \operatorname{Tr} Q((w-C)/\sqrt s)
       \ \ge\ p_\Omega(w,s):=\int_\Omega\frac{s\,dm(z)}{(s+|w-z|^2)^2}.
                                                                         \tag{2}
$$
Equality holds if $\operatorname{Tr}[C,C^*]=m(\Omega)$. An extra reducing normal summand makes no difference.

Here are details proving the required moment version of JetTrace §§1–3. For $Y=w-C$ write
$$
 h_s(w)=\operatorname{Tr}\big(\log(YY^*+s)-\log(Y^*Y+s)\big),
 \qquad
 L(x^p\bar x^q)=\frac{\operatorname{Tr}[C^{p+1},C^{*(q+1)}]}
                              {(p+1)(q+1)}.
$$
By those sections $h_s\ge0$, $\liminf_{s\downarrow0} h_s/\log(1/s)\ge1$ on $\Omega$, and for large $s$ and bounded $w$
$$
                    h_s(w)=L\left(\frac1{s+|x-w|^2}\right)
$$
by expansion in $1/s$. Take $R_0>20(\|C\|+1)$. For every polynomial $f$ in $w,\bar w$ one has
$$
 \int_{|w|\le R_0} f(w,\bar w) h_s(w)\,dm(w)
                     = L(f)\log(1/s)+O_f(1) \quad(s\downarrow0).
$$
Indeed, first apply the large-$s$ expansion with the $w$ integral inside $L$. For the resulting scalar integral in the variable $x$ put $w=x+r e^{i\theta}$. The upper radial endpoint is
$$
  d=-v+\sqrt{R_0^2-xy+v^2},\qquad
             v=(x e^{-i\theta}+y e^{i\theta})/2,\quad y=\bar x .
$$
The integral in $r$ of
$$
        f(x+r e^{i\theta},y+r e^{-i\theta})\frac{2r}{s+r^2}
$$
from zero to $d$ is holomorphic with independent $x,y$ on the bidisk of radii $R_0/10$, by the straight segment formula since $\Re d^2$ is uniformly positive. It is real analytic in $s>0$. Uniformly on this bidisk the constant term of $f$ in $r$ gives $f(x,y)(\log(s+d^2)-\log s)$, and the higher terms are bounded as $s\downarrow0$. The Taylor evaluation by $L$ after angular averaging is continuous in the uniform norm there by the bound $|L(x^p\bar x^q)|\le\|[C,C^*]\|_1\|C\|^{p+q}$. Analytic continuation in $s$ gives the formula, using JetTrace's resolvent argument for the left side.

Consequently $h_s\,dm/\log(1/s)$ restricted to this large disk tends weakly to a finite positive measure $\nu$ representing $L$, by compactness and polynomial density. By Fatou $\nu\ge\mathbf1_\Omega\,dm$, with equality in the equal mass case. The large-$s$ expansion and continuation give $h_s(w)=\int(s+|x-w|^2)^{-1}d\nu(x)$ for all $s>0$. Applying $-s\partial_s$ gives (2).

## 2. Two elementary facts about graphs

Let $\Pi_B$ project orthogonally onto the graph of $B$ in the direct sum of two copies of the space. The sum of its diagonal blocks is $I+Q(B)$, by the formula with graph column $\binom I B$ and middle factor $(I+B^*B)^{-1}$. If $P$ projects onto an invariant subspace, with restriction $C$ of $B$, then
$$
  \operatorname{Tr}P Q(B)P=\operatorname{Tr}Q(C)
             +\operatorname{Tr}\big((P\oplus P)(\Pi_B-\Pi_C)(P\oplus P)\big).
                                                                         \tag{3}
$$
Here $\Pi_C$ is extended by zero. This is immediate by subtracting the diagonal blocks, provided the two $Q$'s are trace class. The last summand is nonnegative by graph inclusion. It is finite since both compressed diagonal blocks of the difference are positive and their sum is trace class.

Put $D=w-A$, with $i,j$ nonzero marked vectors. For a nonzero complex number $c$ set
$$
       B_\infty=D/\sqrt s,\qquad B_c=(D-ij^*/c)/\sqrt s,
$$
and write
$$
 \alpha=i^*(DD^*+s)^{-1}i,\qquad \beta=j^*(D^*D+s)^{-1}j,\qquad
                   r=j^*D^*(DD^*+s)^{-1}i .
$$
Then for **every** orthogonal projection $P$,
$$
 \left|\operatorname{Tr}P(Q(B_c)-Q(B_\infty))P\right|
           \le \frac{\sqrt{s\alpha\beta}}{\sqrt{|c-r|^2+s\alpha\beta}} .
                                                                         \tag{4}
$$
Indeed the graphs coincide on the codimension-one subspace of the first graph cut out by $j^*x=0$ on inputs. In its orthogonal complement the first graph is a line with vector
$$
        u=\binom{I}{B_\infty}(I+B_\infty^* B_\infty)^{-1}j ,
                  \qquad \|u\|^2=s\beta .
$$
The second graph there has line given by subtracting $\sqrt s\,\beta \binom0i/c$ from $u$, then projecting off the common subspace. Its component along $u$ is $(1-r/c)u$. Its component perpendicular to the first graph has squared norm $s^2\beta^2\alpha/|c|^2$, by the lower diagonal block of $I-\Pi_{B_\infty}$. Thus the difference of projections has eigenvalues $\pm$ the right side of (4), the sine of the angle, with zero elsewhere. Its trace against $P\oplus P$ proves (4).

## 3. Opposite phases

Take a balanced realization
$$
 [A^*,A]=ii^*-jj^*,\quad \sigma(A)\subset\partial K,\quad
     j^*(z-A)^{-1}i=t\mathbf1_K(z),\qquad \|i\|^2=\|j\|^2=b_t .
$$
Suppose $m(K)>0$, the other case being trivial. Set
$$
    H=(DD^*+ii^*+s)^{-1}=(D^*D+jj^*+s)^{-1},\quad
            q=i^*H i+j^*H j=\frac{\alpha}{1+\alpha}+\frac{\beta}{1+\beta}.
$$
The rank-one inverse formulas give $\|Q(B_\infty)\|_1\le q$. For example,
$$
 s\operatorname{Tr}\big((DD^*+s)^{-1}-H\big)
         =\frac{s\,i^*(DD^*+s)^{-2}i}{1+\alpha}\le\frac{\alpha}{1+\alpha}.
$$

For $c=t$, the operator $A+ij^*/t$ has the analytic eigenvectors $(z-A)^{-1}i$ on $K^\circ$. For their closed span projection $P$, the restriction has trace-class self-commutator by JetTrace (1), since the whole operator has finite-rank self-commutator. Use (2)–(4) with $p=p_{K^\circ}(w,s)$. We obtain
$$
        p \le q+\frac{\sqrt{s\alpha\beta}}{\sqrt{|t-r|^2+s\alpha\beta}}.
                                                                         \tag{5}
$$

For the other phase let $P$ now project onto the closed span of $(z-A)^{-1}i$ for $z\notin K$. This range contains $i$ by expansion at infinity, is orthogonal to $j$, and is invariant for $A$ and every $B_c$. Write $T$ for the restriction of $A$. It is hyponormal, with $[T^*,T]\ge ii^*$ and trace at most $m(K)$ by JetTrace §5 applied to the exterior resolvent vectors. Indeed the spectrum is in $K$ by resolvent invariance, and finite lists of these vectors have exiting rank at most one under $T$.
On $K^\circ$ the vectors $P(\bar z-A^*)^{-1}j$ are eigenvectors of $T^*$ with eigenvalue $\bar z$, with nonzero pairing $t$ against $i$. JetTrace (1) implies equality in the trace bound. Moreover the eigenfamily span reduces $T^*$ and the complement is normal. This follows by compression, since the positive commutator $[T^*,T]$ is compressed and a positive square subtracted, with no possible loss of trace. Thus (2) by conjugation gives
$$
         \operatorname{Tr} Q((w-T)/\sqrt s)=-p.
$$

As $c\to0$, the final term of (3) for $B_c$ and this $P$ has lower limit at least one. In fact the graph of $B_c$ contains $(cj,cB_c j)$ tending to $(0,-b_t i/\sqrt s)$, a nonzero vector inside the double range of $P$ and outside the graph of the fixed restriction. Subtract its projection onto that fixed graph and normalize. The resulting unit vectors in the difference of the graphs have squared projections onto the double range tending to one. This proves the asserted lower limit. From (3)–(4) we conclude
$$
        1-p \le q+\frac{\sqrt{s\alpha\beta}}{\sqrt{|r|^2+s\alpha\beta}} .
                                                                         \tag{6}
$$

## 4. A sharp integrated derivative estimate

There is a way to dispense with the logarithmic divergence of $q$ when estimating the first term in (5)–(6). Put
$$
 X=(DD^*+s)^{-1},\quad Y=(D^*D+s)^{-1},\quad
          U=X-H,\quad V=Y-H,\qquad \ell_i=\log(1+\alpha).
$$
Both $U$ and $V$ are positive of rank one. Then
$$
  \partial_w\partial_{\bar w}\ell_i
     =\partial_s(s\operatorname{Tr}U)
                     -s\operatorname{Tr}(UV)-\operatorname{Tr}(U D V D^*).
                                                                         \tag{7}
$$
In fact differentiating the rank-one determinant gives
$\partial_{\bar w}\ell_i=\operatorname{Tr}((H-X)D)$, also immediate by differentiating $\alpha$. Differentiating again and grouping the trace-class differences gives
$$
 \begin{aligned}
 \partial_w\partial_{\bar w}\ell_i
     &=\operatorname{Tr}\big(H(I-D^*HD)-X(I-D^*XD)\big)\\
     &=-s\operatorname{Tr}(UY)+\operatorname{Tr}(U D H D^*)\\
     &=\operatorname{Tr}U-s\operatorname{Tr}(U(X+Y))
                                         -\operatorname{Tr}(U D V D^*).
 \end{aligned}
$$
Use $D^*XD=I-sY$ and $DYD^*=I-sX$. Since $\partial_s\operatorname{Tr}U=-\operatorname{Tr}(U(X+H))$, this proves (7).

Consequently
$$
               \int_{\mathbb C} s\operatorname{Tr}U\,dm\ \le b_t,
        \qquad \int_{\mathbb C} s\operatorname{Tr}V\,dm\ \le b_t.       \tag{8}
$$
Indeed the integral of the left side of (7) is zero by Green's formula since the gradient is $O(|w|^{-3})$ at infinity. Differentiation inside the integral on the right is valid by the $O(|w|^{-4})$ decay of $U$ and its derivative in trace norm locally uniformly in $s>0$. The resulting integral of $s\operatorname{Tr}U$ is nondecreasing, and tends to $b_t$ as $s\to\infty$. To see the limit rescale $w=\sqrt s\,z$ and use
$$
        s^2\operatorname{Tr}U
          =\frac{s^2 i^* X^2 i}{1+\alpha}
               \longrightarrow\frac{b_t}{(1+|z|^2)^2},
$$
with a constant multiple of the latter as majorant for $\sqrt{s}\ge 2\|A\|+1$. Interchanging $i,j$ and passing to the adjoint gives the second bound.

Writing $\ell_s=\log(1+\alpha)+\log(1+\beta)$, we obtain for $0<s\le v$
$$
 \int_{\mathbb C}(\ell_s-\ell_v)\,dm\le 2 b_t\log(v/s),\qquad
         \int_{|w|\le R}\ell_s\,dm\le2b_t(1+\log(R^2/s))
                            \quad(s\le R^2).                           \tag{9}
$$
Indeed $-\partial_s\ell_s=\operatorname{Tr}(U+V)$, and $\ell_{R^2}\le2 b_t/R^2$.

## 5. A squared angle and the sharp bound

In (5) and (6) we may **square the angle term** and replace $q$ by $e_s=s\operatorname{Tr}(U+V)$. For (5), write $J=P\oplus P$, $W=\Pi_{B_\infty}$, $W'=\Pi_{B_t}$, and $E$ for the graph projection of the restriction. By (3) and trace class of $W-W'$, the compression $J W J-E$ is trace class. Its trace is at least
$$
        -\operatorname{Tr} E(I-W)E
                \ge-\operatorname{Tr} W'(I-W)W'
                =-\frac{s\alpha\beta}{|t-r|^2+s\alpha\beta}.
$$
Indeed $E\le J,W'$, and the complementary diagonal block is positive. The bound of $\|Q(B_\infty)\|_1$ by $e_s$ was proved in §3. For (6), $W'=\Pi_{B_c}$ has a norm limit as $c\to0$ by the two-line computation in §2, also in trace norm after subtracting $W$. The limiting projection contains $E$ and the vector $(0,i)$. Enlarge $E$ in the same argument by the one-dimensional orthogonal difference in their span. This adds one to its trace contribution. In particular for every $s$,
$$
                   \min(p,1-p)\le e_s + 4s\alpha\beta/t^2 .             \tag{10}
$$

Reduce by translation and scaling to $R=1$, using $b(t\mathbf1_{R K})=R^2 b((t/R)\mathbf1_K)$ by scaling $A,i,j$ together. Write $L=2+\log(1/t)$ and $h=t/\sqrt L$. The integral of $\ell_{h^2}$ over the disk of radius six is $O(b_t L)$ by (9). For every fixed $|u|\le t$ consider the points $z$ with $|z|\le2$ where $\mathbf1_K(z+u)\ne\mathbf1_K(z)$.

Take $L$ sufficiently large. Discard those $z$ for which some $w$ within $3t$ has $\ell_{t^2}(w)>(\log L)/10$. Their area is $O(b_t L/\log L)$. Indeed $D D^*+t^2$ at $w$ and $z$ are comparable within a factor $20$ by the triangle inequality, and likewise for $D^*D+t^2$. Thus $\ell_{t^2}$ differs by at most $2\log20$, and (9) applies at $z$.

For the remaining $z$ split the translation into $n=\lceil\sqrt L\rceil$ equal steps. At some step the endpoints $x,x+u/n$ have opposite values. For any $w$ in the disk of radius $h$ about $x$,
$$
           \ell_{t^2}(w)\le(\log L)/10,\qquad |w|\le 6 .
$$
Let $B$ denote this last region in $w$, and set $p_h(w)=p_{K^\circ}(w,h^2)$. For each step the area of such $x$ is bounded by
$$
                     C\int_B\min(p_h,1-p_h)\,dm .
$$
To see this, average over $w$ in the indicated disk and then integrate in $x$ with $w$ fixed. Both endpoints lie in the disk of radius $2h$ about $w$, so the allowed area in $x$ is at most twice the smaller phase area there. This is bounded by $C h^2\min(p_h(w),1-p_h(w))$ by the kernel lower bound, canceling the averaging factor.

On $B$ the portion where $\ell_{h^2}>(\log L)/5$ has area $O(b_t)$ by (9) with $v=t^2$, using the difference of the two logs. On the remainder, $\alpha\beta\le e^{\ell_{h^2}}-1\le L^{1/5}\ell_{h^2}$ at height $h^2$. Thus (8)–(10) bound the last displayed integral by
$$
                  C b_t + C L^{-4/5} b_t L .
$$
The factor $n$ for all steps gives $O(b_t L^{7/10})$, absorbed by $O(b_t L/\log L)$. For bounded $L$ one may use the single step and (5)–(6) directly at $s=t^2$, since $\min(p,1-p)\le 3q\le3\ell_s$ then. This follows from $\sqrt{\alpha\beta}\le q$ when $q\le1/2$, with the larger case immediate.

Take a nonnegative smooth unit-integral mollifier supported in the unit disk, applied at scale $t$. Its convolution $g$ with $\mathbf1_K$ satisfies $\|g-\mathbf1_K\|_1\le D_K(t)$ and $\|\nabla g\|_1\le C D_K(t)/t$, by the translation formula and the zero integral of the differentiated kernel. Thus a regular superlevel set $V=\{g>s\}$ for some $s\in[1/4,3/4]$ has boundary length at most $C D_K(t)/t$ by coarea and has symmetric difference of area at most $4D_K(t)$ in normalized units. Its indicator has Cauchy measure of variation $\operatorname{length}(\partial V)/(2\pi)$. Apply the triangle, (5) of Transfer on the difference and (9) there on $V$ to get the upper bound in (1).

## 6. The logarithmic exponent cannot be improved in general

Here the geometry varies with $t$. For $N=2^m$ let $K_m$ be the union of the $N^2$ closed disks of radius $t=1/(4N)$ at the centers of the $N$ by $N$ grid of subsquares of the unit square. Then
$$
               D_{K_m}(t)\gtrsim1,\qquad
               b(t\mathbf1_{K_m})\lesssim\frac{\log m}{m}
                              \qquad(m\ge3).                           \tag{11}
$$
For the first bound translate by one radius. Each disk loses a fixed fraction of its area and encounters no neighbor. In particular the factor $L/\log L$ implicit in the lower bound of (1) is optimal up to constants, even for sets with analytic boundary.

We give an explicit comparison using dyadic subspaces. Take $L\ge3$ equally spaced points on each circle, identified with the $L$th roots of unity $\omega$ by $z=a+t\omega$, $a$ the center. On functions of the grid index and $\omega$, with uniform probability, take $M$ to be multiplication by $z$. For $x=Nt$ and $y=-Nt\,\bar\omega$, the transfer $F_L=y^*(w-M)^{-1}x$ tends to $t\mathbf1_{K_m}$ off the circles locally uniformly as $L\to\infty$. In fact each circle contributes the angular mean of $-t^2\omega/(w-a-t\omega)$. This has precisely the required two values. The finite realizations are minimal since all points are distinct and all marked entries nonzero.

For any invertible $G$ and $u>1$ we have
$$
  2(\log u)b(F_L)\ \le\
     \|GMG^{-1}\|_F^2-\|M\|_F^2+u(\|Gx\|^2+\|G^{-*}y\|^2).             \tag{12}
$$
To check this, minimize the right side at variable $u$. Its derivative is $2b(uF_L)/u$, since at every minimum the marks scaled by $\sqrt u$ are balanced, giving that slope for a supporting line. Comparison at two neighboring values and continuity of the balanced mass give the derivative. The value is nonnegative by triangularization of any matrix similar to $M$. Now integrate from $1$ to $u$ and use monotonicity of $b(uF_L)$, which follows also from the positive integral representation in [TransferPick](TransferPick.md).

Decompose functions of the center into orthogonal spaces $V_0,\ldots,V_m$ so that the first $k+1$ together give the functions constant on the dyadic subsquares of side $2^{-k}$. Thus $V_0$ consists of constants. Combine with the angular Fourier basis. Set $\gamma=(\log m)/m$, $v_k=(m-k)\gamma$. Take $G$ diagonal in this decomposition, with entries $e^{-v_k}$ on $V_k$ at frequency zero, $e^{v_k}$ on $V_k$ at frequency $-1$, and one elsewhere. Take $u=m$ in (12). Then the two marked terms including $u$ cost $2m(Nt)^2 e^{-2v_0}=O(1/m)$.

The entries of $M$ consist of multiplication by $a$ preserving angular frequency and the shift of frequency by one with weight $t$. These occupy disjoint positions. With $g_j$ the logarithms of the entries of $G$, the increase in squared norm is
$$
        \sum_{j,k}\big(e^{2(g_j-g_k)}-1-2(g_j-g_k)\big)|M_{jk}|^2,
$$
since normality cancels the linear term. Bound the parentheses by $2|g_j-g_k|^2 e^{2|g_j-g_k|}$. The shift changes the logarithm only on at most three links per angular cycle, by at most $2v_k$. Its contribution is bounded by
$$
     C t^2 \sum_{k=0}^m 4^k v_k^2 e^{4 v_k}=O(\gamma^2)
$$
for all sufficiently large $m$, by summing in $m-k$.

For multiplication by $a$ the block between $V_k$ and $V_l$, $l>k$, has squared Frobenius norm at most $C 4^{k-l}$ in either direction. Indeed replace $a$ by its average on each dyadic square of side $2^{1-l}$. The new block vanishes by orthogonality and the error has norm $O(2^{-l})$ and rank at most $4^k$. Only two frequencies matter. Thus this part contributes at most
$$
 C\sum_{0\le k<l\le m}4^{k-l}(l-k)^2\gamma^2 e^{2(l-k)\gamma}
                      =O(m\gamma^2).
$$
The constants are independent of the number of angular nodes. Divide by $2\log m$ in (12) and let the number of nodes tend to infinity by compactness and uniqueness in Transfer §2–3. This proves (11).

For $K=M$ we now have a way of detecting fine geometric mixing through a single balanced scalar at each amplitude $t$. The universal comparison loses a factor of order $L/\log L$, and no equality for the area of $M$ in the permitted finite class follows from it.
