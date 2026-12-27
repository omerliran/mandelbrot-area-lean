# An area trace lower bound from analytic families of eigenvectors

Informal proof, 27 December 2026. Put $dm=dA/\pi$. Let $B$ be a bounded operator on a Hilbert space. Assume that
$$
       [B,B^*]\le Q,\qquad 0\le Q\text{ trace class}.
$$
Let $\Omega$ be any open set, with a nowhere vanishing holomorphic vector function $X$ there such that
$$
                   B X(z)=z X(z),\qquad z\in\Omega.
$$
There is no need for the range to be the whole eigenspace, closed range of $z-B$, invertibility off $\bar\Omega$, cyclicity, or a sign assumption on the self-commutator. For the restriction $C$ of $B$ to the closed span of these vectors, with $P$ the orthogonal projection onto the span, we prove
$$
 \boxed{\quad [C,C^*]\text{ is trace class},\qquad
   m(\Omega)\le\operatorname{Tr}[C,C^*]\le\operatorname{Tr}P Q P.\quad} \tag{1}
$$
In fact this is a multiplicity bound. One can take any finite or countable list of such families on possibly different open sets and sum the areas, provided the vectors at each point are linearly independent among families defined there. We give the one-vector proof first.

The application to balancing is that a region where the normalized determinant tends locally uniformly to zero forces at least its area into **one rank-one entry**. This detects the full supercritical side without requiring any rate of escape from the transition scale.

## 1. Positive logarithmic trace

Because $P$ has invariant range,
$$
     [C,C^*]=P[B,B^*]P-PB(1-P)B^*P\le P Q P.
$$
There is an increasing exhaustion by finite dimensional invariant spaces $V$, taking spans of a dense list of values of the families. With $P_V$ denoting the projection,
$$
       \operatorname{Tr} P_V[C,C^*]P_V=\|P_V C(1-P_V)\|_F^2\ge0.
$$
Consequently the positive operator $P Q P-[C,C^*]$ has trace at most $\operatorname{Tr}P Q P$. This proves the trace class assertion. We work on the space of $C$ from now on.

For $w\in\mathbb C$, $t>0$, put $D=C-w$ and
$$
    h_t(w)=\operatorname{Tr}\big(\log(DD^*+t)-\log(D^*D+t)\big).
$$
This is a trace of a difference. For positive $S,T$ with trace-class difference use
$$
     \log(S+t)-\log(T+t)
             =\int_t^\infty (S+v)^{-1}(S-T)(T+v)^{-1}\,dv .
$$
It follows by the trace norm bound $\|S-T\|_1/v^2$ and finite-rank approximation of $S-T$ that one may compute $h_t(w)$ as the limit with both positive operators compressed to $V$. Indeed $P_V(S-T)P_V\to S-T$ in trace norm and the compressed resolvents, extended by zero, converge strongly. This holds along any invariant exhaustion with $P_V\to I$ strongly.

Writing $D_V=D|_V$ and $L=P_V D(1-P_V)$, the two compressions are $D_VD_V^*+LL^*$ and $D_V^*D_V$. Hence
$$
 h_t(w)=\lim_V\log\det\left(I+
    (D_VD_V^*+t)^{-1/2}LL^*(D_VD_V^*+t)^{-1/2}\right)\ge0 .           \tag{2}
$$
Here we use equality of the determinants for $D_VD_V^*+t$ and $D_V^*D_V+t$ in finite dimension.

## 2. Put one Taylor expansion last

Let $w\in\Omega$ and take a disk about $w$ of radius strictly larger than $r>0$ in $\Omega$. Write
$$
           X(z)=\sum_{k\ge0} x_k(z-w)^k,\qquad
          D x_0=0,\quad D x_{k+1}=x_k .
$$
In particular $x_0\ne0$ and these vectors are linearly independent. Start with any space $F$ spanned by finitely many eigenvectors with eigenvalues different from $w$. Set
$$
     V_k=F+\operatorname{span}\{x_0,\ldots,x_k\},\qquad V_{-1}=F,
              \qquad d_k=\|(1-P_{V_{k-1}})x_k\|>0 .
$$
Positivity follows since $D$ is invertible on $F$ and nilpotent on the span of any initial list of Taylor coefficients. For this fixed $F$ there are arbitrarily large $k$ with
$$
                           d_k/d_{k+1}\ge r .
$$
Otherwise $d_k$ would eventually be bounded below by a positive multiple of $r^{-k}$, contradicting the Cauchy bound for $x_k$ on a larger circle.

Let $e_k=(1-P_{V_{k-1}})x_k/d_k$. Since $D V_k\subset V_{k-1}$,
$$
              D_{V_k}^*e_k=0,\qquad e_k^* D e_{k+1}=d_k/d_{k+1}.
$$
The determinant in (2) at $V_k$ is at least $1+r^2/t$ for the selected $k$, by evaluating the positive summand on $e_k$. Now take $F$ from increasing finite prefixes of a dense list of eigenvectors as in §1, omitting the single point $w$ in each family. Continuity still gives dense span. For each such $F$ choose an increasing sequence of indices, one suitable $k$ per prefix. The resulting spaces exhaust the full space. We conclude
$$
            h_t(w)\ge \log(1+r^2/t).                                    \tag{3}
$$

For $p$ independent families at $w$ take $p$ Taylor coefficients at each level and let $d_k$ be the volume of their projections onto $V_k\ominus V_{k-1}$. These projections are independent by applying $D^k$ to any relation modulo $V_{k-1}$. The determinant in absolute value of the map from level $k+1$ to level $k$ induced by $D$ equals $d_k/d_{k+1}$. For arbitrarily large $k$ this is at least $r^p$ by the same Cauchy argument, using a disk common to the $p$ families. The determinant in (2) is at least $r^{2p}t^{-p}$ by compressing to level $k$ and retaining the part of $L$ from level $k+1$. Consequently
$$
       \liminf_{t\downarrow0} h_t(w)/\log(1/t)\ge p.
$$
This is valid for any finite number of the families at that point.

## 3. Total mass by power series

Fix $R>2\|C\|+1$. We prove
$$
   \int_{|w|<R} h_t(w)\,dm(w)
        =\log(1/t)\operatorname{Tr}[C,C^*]+O(1) \qquad(t\downarrow0).     \tag{4}
$$
This part holds for every bounded $C$ with trace-class self-commutator. Define on polynomials a linear functional
$$
       L(x^j\bar x^k)=
       \frac{\operatorname{Tr}[C^{j+1},C^{*(k+1)}]}{(j+1)(k+1)} .
$$
Its values on these monomials are bounded by $\|[C,C^*]\|_1\|C\|^{j+k}$ by the product rule. For $l\ge1$,
$$
  \operatorname{Tr}\big((DD^*)^l-(D^*D)^l\big)
       =\frac1l \operatorname{Tr}[D^l,D^{*l}]
       =l L(|x-w|^{2l-2}).
$$
In fact on the left take the trace of $[D,D^*(DD^*)^{l-1}]$. Reordering within the second entry changes it by a commutator of a bounded operator with a trace-class operator, with trace zero. Then expand $[D^l,D^{*l}]$ by the product rule in the first power and use cyclicity. The last equality follows by the binomial theorem.

For $t>(R+\|C\|)^2$ expand the logarithmic difference and integrate. The last identity gives exactly
$$
       \int_{|w|<R} h_t(w)\,dm(w) = L\big(F_t(|x|^2)\big),\qquad
       F_t(|x|^2)=\int_{|w|<R}\frac{dm(w)}{t+|w-x|^2}.
$$
Here $L$ is applied termwise, justified by the monomial bound and geometric convergence. The angular mean followed by the radial integral gives
$$
 F_t(u)=\int_0^{R^2}\frac{ds}{\sqrt{(s+t-u)^2+4tu}}
    =\log\frac{R^2+t-u+\sqrt{(R^2+t-u)^2+4tu}}{2t}.
$$
This last function is analytic in $u$ for $|u|<R^2+t$, since the discriminant has roots $(R\pm i\sqrt t)^2$ and the numerator has no zero there. The positive branches at $u=0$ fix the continuation. Hence the Taylor evaluation by $L$ is real analytic in $t>0$ by the monomial bound, using a circle $\|C\|^2<|u|<R^2$ locally uniformly. So is the integrated trace by the resolvent formula in §1. The identity holds for every positive $t$. On the same circle $F_t(u)-\log(1/t)$ stays uniformly bounded down to zero, as it tends to $\log(R^2-u)$. This proves (4).

Now apply Fatou's lemma using (2)–(4), since $\Omega$ lies in $|w|\le\|C\|$. This proves (1), including the multiplicity statement.

## 4. A bound for arbitrary monic polynomials

Let $p_n$ be monic of degree $n\to\infty$ with all zeros in a fixed disk. Allow any subsequence of degrees. Let $r_n>0$ with $r_n^{1/n}$ bounded above. Use full balancing of its companion and rank-one terminal entry at $s_n=\log r_n$ as in [Balance](Balance.md) and [BalanceMoments §6](BalanceMoments.md#6-a-contraction-comparing-different-return-sizes). Write
$$
 U=\sqrt b\, u v^*,\qquad i=\sqrt b\,u,\qquad j=\sqrt b\,v,\qquad
                 [A^*,A]=ii^*-jj^*.
$$
We use $i,j$ for vectors in this part. Removing finitely many degrees permits $n\ge2$. Set $d_n=p_n/r_n$. The companion transfer identity is
$$
                  v^*(z-A)^{-1} i=\frac1{d_n(z)}.                       \tag{5}
$$
Indeed the rank-one determinant expansion gives $\det(z-A-\lambda U)=p_n(z)-\lambda r_n$.

We first prove the uniform estimate
$$
                   \sup_n(\|A\|_{\rm op}+b)<\infty .                    \tag{6}
$$
Take the larger radius $R^n$ with $R$ a sufficiently large **fixed** constant. Denote the corresponding optimum by $A_+,U_+$. For $|\lambda|=R^n$ all roots $w$ of $p_n-\lambda$ have $R-M\le |w|\le R+M$, where $M$ bounds the original roots. Taking $R>4M+1$ gives
$$
       |w p_n'(w)/p_n(w)|\ge n/2
$$
by summing $w/(w-\alpha)$ over those original roots $\alpha$. All the new roots are simple.

Choose $\lambda$ minimizing $\sum_w|w|^2$ over this circle. In the polynomial space modulo $p_n-\lambda$, diagonalize multiplication by $z$ using evaluation at the roots $w$. The original open matrix has form $N-E$ with $N=\operatorname{diag}(w)$ and
$$
                       E_{w,w'}=\lambda/p_n'(w').
$$
Indeed subtract $\lambda$ times the top coefficient, given by Lagrange interpolation. The closing matrix is $E$ up to a unit phase. In particular $\|E\|_1=\|E\|_F=O(1)$ by the derivative bound. The trial cost is $\sum_w|w|^2+O(1)$ by the operator bound on $N$. On the other hand the cost of the optimum is the phase mean of $\|A_++e^{i\theta}U_+\|_F^2$. By unitary triangularization it is the mean sum of squared moduli of roots plus the mean squared Frobenius norm of the strictly triangular part. Thus the latter is $O(1)$. On a set of phases of measure greater than half it is bounded by a fixed constant. Choose two opposite such phases to bound $\|A_+\|_{\rm op}$ and $\|U_+\|_{\rm op}=\sqrt{b_+}$ uniformly.

By (13) of [BalanceMoments](BalanceMoments.md), applied also to adjoints, there is now a fixed $L\ge1$ such that
$$
      \|A^k i\|,\ \|A^{*k} j\|\le L^{k+1}\quad (k\ge0),\qquad
                    \operatorname{spr}(A)\le L .
$$
For a unit vector $x$ set $a_k=\|A^kx\|$. By balance and Cauchy-Schwarz
$$
        a_{k+1}^2\ge\|A^*A^kx\|^2-|j^*A^kx|^2
                \ge a_k^4/a_{k-1}^2-L^{2k+2}
$$
whenever $a_{k-1}>0$. If $a_1>\sqrt3 L$, induction would give $a_k/a_{k-1}>\sqrt2 L$ for every $k\ge1$. Indeed the squared ratios lose at most $2^{-k}L^2$ at step $k$ under this bound. This contradicts the spectral radius formula, proving (6).

## 5. A two-sided area theorem

Write $O_0,O_\infty$ for the open sets where $d_n\to0$ or $1/d_n\to0$, respectively, locally uniformly. For the latter, compact subsets must eventually be free of poles. Then
$$
 \boxed{\quad m(O_0)\le\liminf b\le\limsup b\le m(\mathbb C\setminus O_\infty).\quad}  \tag{7}
$$
There is no hypothesis about the remaining points. In particular when the two open sets cover almost every point, we have convergence.

We give the details of the limiting construction. Suppress $n$ on vectors and matrices, and put
$$
      X_n(z)=d_n(z)(z-A)^{-1}i,\qquad W_n(z)=(z-A)^{-1}i .
$$
The first is polynomial. For $Y=X_n,W_n$ the balance gives
$$
       \|(\bar z-A^*)Y\|^2
         =\|(z-A)Y\|^2+|j^*Y|^2-|i^*Y|^2 .
$$
The right side is bounded above by $b(1+|d_n|^2)$ for $X_n$, and $b(1+|1/d_n|^2)$ for $W_n$, by (5). For holomorphic $Y$ on a closed disk of radius $l$ about $z_0$, the Fourier coefficient of order $-1$ of $(\bar z-A^*)Y$ on this circle is $lY(z_0)$. Thus $X_n$ are locally uniformly bounded on $O_0$ and $W_n$ are eventually locally uniformly bounded on $O_\infty$. We also have $\|W_n(z)\|\le C/|z|$ for large $|z|$ by (6).

Along any subsequence where $b\to b_*$, pass to a further subsequence realizing a common Hilbert space limit of these vectors and their word evaluations. More explicitly, include $i,j,u,v$ and the values of $X_n,W_n$ on countable dense subsets of their respective open sets, with all finite words in $A,A^*$ applied. Extract limits of the countably many pairings. These define a positive semidefinite Gram matrix, hence vectors in a Hilbert space by quotient and completion. Left multiplication by the letter $A$ gives a bounded operator $B$ by (6), and the starred letter gives its adjoint.
The Cauchy estimates give locally uniform continuity to extend the vector functions everywhere on the indicated open sets. Pairing against the dense list gives holomorphy by the scalar normal family theorem, hence strong holomorphy by local boundedness.

Retain notation $i,j,u,v$ for the limiting vectors. Passing to these limits gives
$$
 \begin{aligned}
   [B^*,B]&=ii^*-jj^*,\qquad \|i\|^2=\|j\|^2=b_* ,\\
   (z-B)X(z)&=0,\qquad v^*X(z)=1 &&(z\in O_0),\\
   (z-B)W(z)&=i,\qquad v^*W(z)=0 &&(z\in O_\infty).
 \end{aligned}
$$
In particular (1) with $Q=jj^*$ gives the required lower bound.

For the upper bound let $T$ be the restriction of $B$ to the closed span $H$ of the values of $W$. Since $zW(z)\to i$ at infinity, $H$ contains $i$ and is invariant. It is orthogonal to $j$, so compression gives
$$
                          [T^*,T]\ge ii^* .
$$
Indeed $T^*T$ is the compression of $B^*B$ and $TT^*$ is bounded above by the compression of $BB^*$. This proves hyponormality, i.e. $\|T^*x\|\le\|Tx\|$.

In fact $\sigma(T)\subset\mathbb C\setminus O_\infty$. Fix $z\in O_\infty$ and a closed disk about $z$ of radius $l>0$ in that open set. For every $x$ in the algebraic span of the $W(w)$ there is a holomorphic $H$-valued function $F$ there satisfying $(\zeta-T)F(\zeta)=x$. For $x=W(w)$ take
$$
                  F(\zeta)=\frac{W(w)-W(\zeta)}{\zeta-w},
$$
removing the singularity as needed. For $D=z-T$, the signed Taylor coefficients of $F$ thus give $x_0=x,\ D x_{k+1}=x_k,\ \|x_k\|=O_x(l^{-k})$. Hyponormality gives
$\|Dy\|^2\le \|y\|\|D^2 y\|$ by Cauchy-Schwarz. Thus if $x\ne0$ the ratios $\|x_{k+1}\|/\|x_k\|$ are nondecreasing and at most $1/l$. Also $\|x\|^2\le\|x_1\|\|Dx\|$, giving $\|Dx\|\ge l\|x\|$. By density $D$ is bounded below everywhere, and its range is dense by construction, so it is invertible.

[Putnam's inequality](https://jot.theta.ro/jot/archive/1980-004-002/1980-004-002-002.pdf) already gives $b_*=\|ii^*\|\le\|[T^*,T]\|\le m(\sigma(T))$. Here we can prove a **trace** upper bound directly. Exhaust $H$ by finite spans of the $W(w)$ with projections $P$. Then $L=(1-P)TP$ has rank at most one, since $TW(w)=wW(w)-i$. Thus
$$
        0\le\operatorname{Tr}P[T^*,T]P
          =\|L\|_F^2-\|PT(1-P)\|_F^2\le\|T\|_{\rm op}^2.
$$
This proves trace class. For $D=z-T$, write
$$
 k_t(z)=\operatorname{Tr}\big(\log(D^*D+t)-\log(DD^*+t)\big)\ge0 .
$$
Indeed $D^*D\ge DD^*$ and the logarithm is operator monotone by the resolvent formula. Compute this trace by compression as in §1, which only needs strong convergence of the projections. The numerator in the determinant ratio uses $D_P^*D_P+L^*L+t$ with $D_P=PDP|_{PH}$, and the denominator uses a matrix at least $D_PD_P^*+t$. Hence
$$
                 0\le k_t(z)\le\log(1+\|T\|_{\rm op}^2/t)
$$
by rank one. At every $z$ outside the spectrum, $k_t(z)=O_z(1)$ as $t\downarrow0$ by the resolvent estimate in §1 and invertibility. Apply (4) to $C=T^*$, conjugating the plane variable. The uniform bound permits reverse Fatou after division by $\log(1/t)$, giving
$$
          b_*\le\operatorname{Tr}[T^*,T]\le
                  m(\sigma(T))\le m(\mathbb C\setminus O_\infty).
$$
If $H=0$ then $b_*=0$ directly. This proves (7).

## 6. A strictly positive slope in the transition

The same method gives an inequality valid at each finite size. For two radii $r_-<r_+$ use notation (12) of [BalanceMoments](BalanceMoments.md), $c=\sqrt{b_-/b_+}$ and $q=r_-/r_+$. Put
$$
 \gamma_\pm(z)=r_\pm/p_n(z),\quad
 x_-=(z-A_-)^{-1}i_-,\qquad y_+^*=j_+^*(z-A_+)^{-1}.
$$
For $p_n(z)\ne0$ one has
$$
 \boxed{\displaystyle b_+-b_-\ge
    \frac{(1-q^2)b_+|\gamma_+(z)|^2}
         {|\gamma_+(z)|^2+\|x_-\|^2+\|y_+\|^2+\|x_-\|^2\|y_+\|^2}.}     \tag{8}
$$
Indeed, with the contraction $R$ of that proof, write
$$
 F=A_-^*R-RA_+^*,\qquad h=R^*i_--c^2 i_+,\qquad k=Rj_+-(q/c)j_- .
$$
The computation in §6 there, retaining the two squared losses, gives
$$
        \|F\|_F^2+\|h\|^2+\|k\|^2=(b_+-b_-)(c^2-q^2).
$$
Here $R i_+=i_-$ and $R^*j_-=qc j_+$, so the subtractions in $h,k$ are exactly orthogonal projections.

Pair $F^*=(z-A_+)R^*-R^*(z-A_-)$ with the two resolvent vectors. This gives
$$
        y_+^*F^*x_-=(q^2-c^2)\sqrt{b_+}\gamma_+(z)+k^*x_--y_+^*h.
$$
Cauchy-Schwarz with the preceding sum of squares gives
$$
 (c^2-q^2)b_+|\gamma_+|^2
   \le (b_+-b_-)(\|x_-\|^2+\|y_+\|^2+\|x_-\|^2\|y_+\|^2)
$$
after canceling $c^2-q^2$ when positive. It is nonnegative since the minimum energy is concave as a function of $r^2$, being an infimum of affine functions, so $b/r^2$ is nonincreasing. Rearrange to get (8).

On any disk of radius $l$ centered at $z$ free of zeros of $p_n$, let $M$ bound $|\gamma_+|$. The Fourier estimate of §5 applied to both the pair and its adjoint gives
$$
   \|x_-\|^2\le b_-(1+q^2 M^2)/l^2,\qquad
   \|y_+\|^2\le b_+(1+M^2)/l^2,\qquad
   b_+\ge l^2|\gamma_+(z)|^2/(1+M^2).                                  \tag{9}
$$
In the last bound use $|y_+^*u_+|=|\gamma_+(z)|$. Thus even the strict gap in (8) is effective on each window where $M$ and $1/|\gamma_+(z)|$ are bounded.

## 7. Sharp transition for the parameter derivatives

Set $P_0(z)=z,\ P_{h+1}=P_h^2+z,\ D=2^h,\ n=D-1,\ p_n=P_h'/D$. Write $a=m(M)$ for the Mandelbrot area in the normalization above. For $\log r_n=o(n)$ put $\lambda_n=D r_n$. Then
$$
 \boxed{\quad b_n\to a\ \Longleftrightarrow\ \lambda_n\to\infty,
       \qquad b_n\to0\ \Longleftrightarrow\ \lambda_n\to0 .\quad}         \tag{10}
$$
In fact for fixed $0<\lambda<\infty$ the functions $b_n(\lambda/D)$, with radius as argument, have strictly increasing subsequential limiting profiles with values strictly between $0$ and $a$. On every compact interval of $\log\lambda$ their slopes in the secant sense are bounded above and bounded away from zero uniformly for sufficiently large $n$.

All zeros of the monic $P_h$ lie in the radius-two disk by the escape test, hence so do those of $P_h'$ by Gauss-Lucas. On the exterior of $M$, $n^{-1}\log|p_n|\to G_M>0$ locally uniformly by [Balance §3](Balance.md#3-the-spectral-lower-estimate) and its Faber identity. Thus (7) always bounds the upper limit by $a$.

For the interior step we use the project's [full-area attracting locus](Connectivity.md). At any attracting parameter of period $l$, on a sufficiently small neighborhood $P_h$ along each residue class modulo $l$ converges locally uniformly to a branch $w(z)$ of the attracting cycle. This follows by taking a contracting disk for the return map with a finite iterate inside, both of which persist after a small change of parameter. The convergence passes to derivatives by Cauchy's formula.
No branch is constant, since for fixed $w$ the equation $f_z^l(w)=w$ with $f_z(t)=t^2+z$ has only finitely many solutions in $z$. The zeros of the limiting derivatives in a countable neighborhood cover are therefore a null set.

If $\lambda_n\to\infty$, $d_n=P_h'/\lambda_n$ tends to zero locally uniformly on the attracting locus. If $\lambda_n\to0$, its reciprocal tends to zero locally uniformly there away from the finitely many branch zero sets on each neighborhood. In the latter case $O_\infty$ covers almost every point of the plane. This proves both forward implications from the scales to the energies by (7).

Finally there is a fixed disk about zero on which $1/2\le |P_h'|\le 2$ for all sufficiently large $h$. Indeed the fixed-point branch has derivative one at zero and the convergence is locally uniform. Also $P_h'(0)=1$. Apply (8)–(9) on that disk with $\gamma_+(0)=\lambda_+$. On every compact positive window these inequalities give the uniform lower bound on secant slopes. The upper bound follows from monotonicity of $b/r^2$ and (6). Thus every subsequential profile, extracted by compactness on such windows, is strictly increasing, with values in $(0,a)$ by the universal upper and lower bounds. This also proves the converse implications of (10) by monotonicity. The following section refines this by fixing the limiting residues.

## 8. Uniqueness when the residues of the heights are fixed

One can resolve the subsequence issue in §7 after specifying the limiting residues of $h$. Here is a general form. Suppose on $\mathbb C\setminus N$, with $N$ compact of area zero, the functions
$$
                      \gamma_n=r_n/p_n
$$
converge locally uniformly to a finite holomorphic function $\gamma$. The hypotheses on zeros and radii from §4 remain in force. Then the limit of $b$ **exists and depends only on the transfer function** $\gamma$ off this null set.

First the whole inverse $L=(z-A)^{-1}$ is locally bounded uniformly there. Indeed, on any fixed compact disk in this open set the bounds for $L i$ and $L^*j$ follow from §5 on slightly larger disks. Write $D=z-A$. Then
$$
 \|Dx\|^2\le\|D^*x\|^2+|i^*x|^2
           \le(1+\|Li\|^2)\|D^*x\|^2
$$
and the reverse comparison holds with $L^*j$. Inverting the two positive matrix inequalities shows that $\|Lx\|$ and $\|L^*x\|$ are comparable uniformly, say within a factor $C$. Hence
$$
       \|L\|^2=\|L^* L\|\le C\|L^2\|=C\|L'\|.
$$
Maximize the product of $\|L\|$ and the distance $d$ to the edge of the disk. On a circle of radius $d/2$ around the maximizing point the norm is at most twice its value there. Cauchy's estimate bounds the maximum product by $4C$, proving the assertion.

Take any word limit as in §5. Both $z-B$ and its adjoint are bounded below for $z\notin N$ by passing the uniform inverse bounds to the dense word space. Hence $\sigma(B)\subset N$. Also
$$
  v^*(z-B)^{-1} i=\gamma(z),\qquad [B^*,B]+[U^*,U]=0,\qquad U=i v^*.
$$
The transfer identity follows from (5) by including the corresponding resolvent vectors in the extraction, or by uniformly approximating $D^{-1}=(D^*D)^{-1}D^*$ by words on the common spectral interval bounded away from zero.

Now take two possible data sets with the same transfer off a common compact $N$. Temporarily allow $m(N)>0$ and denote the two masses by $\beta_1,\beta_2$. Write $B=B_1\oplus B_2$, $U=U_1\oplus U_2$. For $t>0$ let $G$ be the closed span of the vectors
$$
       W(z)=(z-B)^{-1}e,\qquad e=(i_1,t i_2),\qquad z\notin N .
$$
It contains $e$ by expansion at infinity. It is invariant under $B$ and under $(w-B)^{-1}$ for $w\notin N$, by the resolvent identity and continuity. Its restriction $T=B|_G$ therefore has spectrum contained in $N$. Transfer equality gives
$$
            v_2^*x_2=t v_1^*x_1\qquad ((x_1,x_2)\in G),
$$
so $U$ maps $G$ into the span of $e$.

With $P$ the projection onto $G$,
$$
    [T^*,T]=-P[U^*,U]P+P B(1-P)B^*P
$$
on $G$. The trace upper argument at the end of §5 gives
$$
 \|P U(1-P)\|_F^2+\|P B(1-P)\|_F^2
                  =\operatorname{Tr}[T^*,T]\le m(N).
$$
Here are the details for the change of sign hypotheses. The negative part of the commutator has finite trace by the displayed formula. Exhaust by finite spans of the $W(z)$, so the exiting block for $T$ still has rank at most one. The same bound on the compressed traces proves trace class. The upper bound for $k_s$ by $\log(1+\|T\|^2/s)$ is unchanged. Positivity of $k_s$ is unnecessary for reverse Fatou, since there is a uniform integrable upper bound after division by $\log(1/s)$ on a fixed disk for $0<s<1/2$. The formula for the trace follows by $U$-invariance of $G$.

The unit vector $(t v_1,-v_2)/\sqrt{1+t^2}$ belongs to $G^\perp$. Pairing its image under $U$ with $e/\|e\|$ gives
$$
       \frac{t^2(\beta_1-\beta_2)^2}
          {(1+t^2)(\beta_1+t^2\beta_2)}\le m(N)
$$
unless both masses vanish. Optimizing in $t$, including the limiting choices if a mass vanishes, proves
$$
                  |\sqrt{\beta_1}-\sqrt{\beta_2}|^2\le m(N).           \tag{11}
$$
This proves uniqueness for a null set.

For the parameter derivatives take $h\to\infty$ through any sequence eventually fixed modulo each integer, say with limiting residues $\omega$. Take $D r_n\to\lambda\in(0,\infty)$. Then $\gamma$ vanishes outside $M$ and equals $\lambda/w_\omega'(z)$ in each attracting component off the zeros of the derivative, where $w_\omega$ is the branch selected by the residue for that period. The leftover set is compact and null by §7. We obtain a unique strictly increasing profile $\beta_\omega(\lambda)$ for each such choice of residues. Its limits at zero and infinity are $0,a$ by (10) and diagonal selection, choosing $h$ large enough compared to $|\log\lambda|$ at each step. If two choices agree modulo every integer at most $Q$, then (11) gives
$$
       |\sqrt{\beta_\omega(\lambda)}-\sqrt{\beta_{\omega'}(\lambda)}|^2
                       \le\sum_{q>Q} A_q ,
$$
where $A_q$ is the normalized total area of attracting components of exact period $q$. Indeed take $N$ to exclude the exterior and all low-period components except for their derivative zeros. We do not conclude that the profiles are independent of the residues. The endpoint still needs an evaluation in the permitted finite class.
