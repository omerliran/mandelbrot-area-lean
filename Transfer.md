# A metric on holomorphic transfer functions and its saturation by area

Informal proof, 27 December 2026. Let $\mathcal F$ consist of functions on the sphere holomorphic off a compact plane set $N$ of area zero and vanishing at infinity. Identify functions agreeing outside such a set. We may enlarge the exceptional set by a compact null set whenever useful. A principal example is the indicator of a bounded open set with null boundary, holomorphic with values zero and one on the respective sides. A second example is
$$
 F_\omega(z)=
 \begin{cases}
   1/w_\omega'(z)& z\in\text{an attracting component of } M,\\
   0& z\notin M,
 \end{cases}
$$
where the branch $w_\omega$ is the limiting value of $P_h$ along compatible residues of $h$, as in [JetTrace §8](JetTrace.md). Exclude the discrete derivative zeros as well.

For $F\in\mathcal F$ we define $b(F)\ge0$ by a balanced realization. The normalization differs from the transfer in JetTrace by a factor of $\sqrt b$. Our main identities are
$$
  d(F,G)=\sqrt{b(F-G)}\ \text{is a metric},\qquad
  \lim_{t\to\infty} b(tF)=m\{F\ne0\}
                 \quad\text{if } F=0\text{ near infinity}.               \tag{1}
$$
Here $m=dA/\pi$ denotes normalized plane area. The limit for both $\mathbf1_M$ and $F_\omega$ is $a=m(M)$. One can replace $F_\omega$ by any finite linear combination whose support covers the same area. We investigate whether the elementary operations on these functions yield computable laws for $b$, with the aim of evaluating this particular limit.

## 1. Realizations

We seek a bounded operator $A$ and two vectors $i,j$ such that
$$
 \sigma(A)\subset N,\qquad [A^*,A]=ii^*-jj^*,\qquad
 \|i\|^2=\|j\|^2=b,\qquad F(z)=j^*(z-A)^{-1}i.                         \tag{2}
$$
The zero function has the zero-dimensional realization. For any nonzero strictly proper rational $F=q/p$ with $p$ monic, $q,p$ relatively prime, use first multiplication by $z$ modulo $p$ with $i=1$ and $j^*f$ the top coefficient of $qf$ modulo $p$. Then $F=j^*(z-A)^{-1}i$ by the top-coefficient resolvent identity for the companion. More explicitly $(z-A)^{-1}i$ is represented at the polynomial variable $w$ by $(p(z)-p(w))/((z-w)p(z))$, and the top coefficient after multiplication by $q(w)$ is $q(z)/p(z)$. Both $A^k i$ and $A^{*k}j$ span the space as $k$ varies, the latter by invertibility of $q$ modulo $p$ and observability of the top coefficient.

Replace $(A,i,j)$ by $(GAG^{-1},Gi,G^{-*}j)$ minimizing the sum of the three squared Frobenius norms. A bounded sum bounds $G$ and $G^{-1}$ by applying the two cyclicity properties to the transformed vectors, so a minimum exists. Varying with $e^{tX}$ for Hermitian $X$ gives the balance in (2), including the equal norms by taking traces. Thus (2) is solvable for all such rational functions.

## 2. Compactness

The required estimates do not use finite dimension. Set $L(z)=(z-A)^{-1}$, $W(z)=L(z)i$. Then
$$
          \|(\bar z-A^*)W(z)\|^2+|i^*W(z)|^2=b+|F(z)|^2 .               \tag{3}
$$
On an exterior circle $|z|=R$ surrounding the spectrum the coefficient of $1/z$ in $i^*W$ is $b$. Consequently
$$
        b^2/R^2\le b+\max_{|z|=R}|F(z)|^2.
$$
On a closed disk of radius $l$ missing the spectrum, the Fourier coefficient of order $-1$ of $(\bar z-A^*)W$ on the boundary is $l$ times the value of $W$ at the center. We conclude that both $\|Li\|$ and $\|L^*j\|$ at the center are bounded by $\sqrt{b+\sup|F|^2}/l$. For the second use the adjoint triple with $i,j$ interchanged. These estimates give the following compactness statement.

Suppose a sequence of realizations has spectra in a fixed bounded disk, eventually disjoint from every compact set outside a fixed compact $N$. Suppose the transfer functions stay locally bounded outside $N$, including at infinity. Then the operators and marked vectors are uniformly bounded. The resolvents are eventually locally bounded outside $N$. To see the first assertion, use the exterior circle estimates on a fixed outer annulus. This bounds $b$ and by Cauchy gives a common estimate $\|A^{*k}j\|\le L_0^{k+1}$ for all $k\ge0$, where $L_0$ also majorizes the spectral radii.
The ratio argument in JetTrace §4 uses only the balance and these bounds to prove $\|A\|\le\sqrt3 L_0$. For the second assertion use the argument of JetTrace §8. The bounds on $Li,L^*j$ compare $\|Lx\|,\|L^*x\|$ for all $x$ locally uniformly. Thus $\|L\|^2\le C\|L^2\|=C\|L'\|$, and Cauchy on a circle of half the distance to the edge of a disk at a point maximizing distance times norm bounds that product by $4C$.

Taking subsequences for the two sets of marked word vectors gives a Hilbert space realization of each limit with spectrum in $N$. This uses the Gram construction of JetTrace §5. Invertibility at every point outside $N$ follows from the uniform lower bounds on $z-A$ and its adjoint there. Hence the word limit has the limiting transfer, by uniform polynomial approximation for the inverse of $(z-A)^*(z-A)$ on a fixed positive spectral interval for each $z$.

In particular every $F\in\mathcal F$ has a realization. Approximate locally uniformly on the complement of $N$ by strictly proper rational functions. For example, surround $N$ by finite unions of small grid squares with boundaries disjoint from $N$ and tending to it. Use the Cauchy integrals on these boundaries representing $F$ outside the squares, oriented for the exterior domain. Riemann sums approximate uniformly on successively larger compacta of the complement including infinity, and all their poles approach $N$. The compactness argument applies.

## 3. A linear relation gives a triangle

Take three triples as in (2) on individual spaces with spectra in a common compact null set $N$, and suppose $F_1+F_2=F_3$ there off $N$. Use $B=A_1\oplus A_2\oplus A_3$, the vectors $e=(i_1,i_2,i_3)$ and $f=(j_1,j_2,-j_3)$, with
$$
  G=\overline{\operatorname{span}}\{(z-B)^{-1}e:z\notin N\},\qquad
               P=P_G .
$$
Then $e\in G$, $f\perp G$. The space is invariant under the operator and all its resolvents off $N$, so $S=B|_G$ has spectrum in $N$. By JetTrace §8 the trace of $[S^*,S]$ exists and is nonpositive. The finite-rank term is now the compression of $\bigoplus(i_k i_k^*-j_k j_k^*)$, which suffices for that proof. Writing $b_k=\|i_k\|^2=\|j_k\|^2$ and embedding each vector in its own summand, we find
$$
 \sum_k b_k \ \ge
       \sum_k\big(\|P i_k\|^2+\|(1-P)j_k\|^2\big)+\|PB(1-P)\|_F^2
       \ \ge\ \frac{2\sum_k b_k^2}{\sum_k b_k} .                         \tag{4}
$$
The zero denominator case is trivial. By the elementary factorization of Heron's expression, $(\sum b_k)^2-2\sum b_k^2\ge0$ is exactly the triangle condition on the three numbers $\sqrt{b_k}$.

Taking the second triple zero proves uniqueness of $b$ for the same transfer. In particular $b(0)=0$, and $b=0$ in (2) forces $F=0$. Rotating $i$ by a unit scalar does not change $b$. This proves the metric assertion in (1). It also proves continuity under the locally uniform convergence hypothesis of §2 by uniqueness of every subsequential mass.

In fact the triangle inequality is strict when all three functions are nonzero. For equality in (4), $G$ reduces $B$ and each $Pi_k$ is $b_k e/\sum b_l$, whereas $(1-P)j_k$ is $\pm b_k f/\sum b_l$. In particular $P$ commutes with $D=[B^*,B]$. On the span of $i_k,j_k$ the square of $D$ acts by the scalar
$$
                  d_k=b_k^2-|j_k^*i_k|^2 .
$$
Since $Pi_k$ is a nonzero multiple of $e$, the three scalars coincide, say at $d$. If $d>0$, the six vectors are independent and $P$ restricted to their span has rank three, by the two projection formulas. Thus $PD$ has on its range three eigenvalues among $\pm\sqrt d$. This contradicts $\operatorname{Tr}PD=0$ forced by equality. If $d=0$, then $|j_k^* i_k|=b_k$ for all three. Taking the coefficient at $1/z$ of the transfer relation gives the triangle inequalities on $b_k$ themselves, making the triangle on their positive square roots strict.

## 4. Area and change of scale

If $F$ vanishes near infinity set $\Omega=\{z\notin N:F(z)\ne0\}$. Then
$$
                         b(F)\le m(\Omega).                             \tag{5}
$$
Indeed, on the residual open set where $F$ vanishes identically locally, span the vectors $(z-A)^{-1}i$. The resulting space is invariant under $A$, contains $i$ and is orthogonal to $j$. Its restriction $T$ has $[T^*,T]\ge ii^*$, and its spectrum is contained in the complement of that open set, by resolvent invariance. The trace upper argument from JetTrace §5 gives (5), since isolated zeros of $F$ on its nonzero branches have area zero.

For $F_t=tF$ with $t\to+\infty$, the spectra stay in $N$, and the operators are uniformly bounded by the estimates on a single large annulus from §2, where $F_t=0$. On $\Omega$ let $X_t(z)=(z-A_t)^{-1}i_t/F_t(z)$. Then $j_t^*X_t(z)=1$ and
$$
 \|(\bar z-A_t^*)X_t(z)\|^2\le 1+b(F_t)/|F_t(z)|^2 .
$$
The first Fourier coefficient argument gives local boundedness. Take a limiting Gram space as in JetTrace §5. The limiting $X$ satisfy $(z-A)X(z)=0$ and $j^*X(z)=1$ throughout $\Omega$. Thus the analytic eigenvector estimate there gives $m(\Omega)\le\|j\|^2$. This proves (1).

Here are exact test cases. With $D_R=\{|z|<R\}$, $k\ge0$, $t>0$ one has
$$
           b(t z^k\mathbf1_{D_R})=t(R^2-b)^{(k+1)/2},
                     \qquad 0<b<R^2 ,                                \tag{6}
$$
where $b$ on the right denotes the value on the left. On the bilateral basis $e_m$ take a forward shift of weight $R$ except for the $k+1$ edges from $e_{-k-1}$ up to $e_0$, with weight $r=\sqrt{R^2-b}$. Set $i=\sqrt b\,e_0$, $j=-\sqrt b\,e_{-k-1}$. This is similar to the constant shift by a bounded invertible diagonal since only finitely many positive weights changed. Its spectrum is the radius-$R$ circle. The self-commutator has just the two required entries. The transfer is zero outside the disk and inside it the inverse expansion in negative powers of the shift gives $b z^k/r^{k+1}$, proving (6) by taking the unique positive solution.

By contrast $b(t/z^k)=t^{2/(k+1)}$ for $k\ge1$, using the nilpotent shift of size $k$ and weight $\sqrt b$ with $i=\sqrt b\,e_0$, $j=\sqrt b\,e_{k-1}$. This includes a single pole. More generally $F(z)=\int (z-w)^{-1}d\mu(w)$ for a finite positive measure on $N$ gives $b(F)=\mu(N)$ by taking normal multiplication on $L^2(\mu)$ and $i=j=1$.

## 5. Multiplication

Suppose $F_3=c F_1F_2$ with $c\ne0$ and all three functions nonzero. Write $b_j=b(F_j)$. For $x,y>0$ we have
$$
 \frac{b_1^2+x^2 b_3^2}{b_1+x^2 b_3}+
 \frac{b_2^2+y^2 b_3^2}{b_2+y^2 b_3}
   \le b_1+b_2+b_3+|c|^2 x^2 y^2 b_1 b_2 .                            \tag{7}
$$
Take $B$ as in §3 and $T=B+E$ with $E=c x y\, i_2 j_1^*$. The lower block triangular operator $T$ has spectrum in $N$. Take $e=i_1+x i_3$, $f=j_2-y j_3$. Then $f^*(z-T)^{-1}e=cxy F_2F_1-xy F_3=0$. Construct $G,P$ as in §3 for $T$ in place of $B$. Thus $Pe=e$, $Pf=0$, and $T|_G$ has spectrum in $N$.

The trace argument applies since $[T^*,T]$ is finite rank. Also the trace of the self-commutator of $PBP|_G$ is the same as that for $T|_G$ since the difference has finite rank. The compression formula is
$$
 0\ge\operatorname{Tr}[ (PBP|_G)^*,PBP|_G]
   =\operatorname{Tr}P[B^*,B]P+\|PB(1-P)\|_F^2-\|(1-P)BP\|_F^2.
$$
Here $(1-P)BP=-(1-P)EP$ and $PB(1-P)$ is Hilbert-Schmidt by the same formula with $T$. Estimating by the two distinguished vectors as in (4) gives (7). In particular
$$
            b_3\le b_1+b_2+3 |c|^{2/3}(b_1b_2)^{2/3}.                  \tag{8}
$$
Indeed the two fractions are bounded below by $b_3-b_1/x^2$ and $b_3-b_2/y^2$. Equalize the last three error terms to obtain (8). In the case $F_1=F_2=t/z$ the value is exactly $b_3=|c|^{2/3}t^{4/3}$ with $b_1=b_2=t$, verifying the growth order as $t\to\infty$. There is no multiplicative law $b(FG)=b(F)b(G)$ even on the line of simple poles.

For any $k$ factors the same proof with a chain of $k-1$ directed links and one comparison summand gives an analogous bound. In compactly supported cases a simpler bound as $t\to\infty$ comes from (1), since multiplication just intersects supports up to null sets. The finite inequalities are more informative below saturation.

## 6. A measure law at the other end

For $F$ vanishing near infinity, put $V(F)$ equal to the total variation of the finite complex measure $\mu$ supported on $N$ with $F(z)=\int (z-w)^{-1}d\mu(w)$ there off $N$, or $+\infty$ if none exists. Such a measure is unique since the integral is locally integrable and $\bar\partial F=\pi\mu$ as distributions, with changes on a null set irrelevant. One has
$$
              b(tF)\le tV(F),\qquad
              \lim_{t\downarrow0} b(tF)/t=V(F) .                       \tag{9}
$$
Here $t>0$. The upper bound uses the graph argument again, comparing the realization for $tF$ with normal multiplication $M$ on $L^2(t|\mu|)$. Write $tF=y^*(z-M)^{-1}x$ where $\|x\|^2=\|y\|^2=tV(F)$, taking $x=1$ and $y$ the conjugate polar density. Use the direct sum with the balanced realization $(A,i,j)$, and apply (4)'s compression argument to the vector $(i,x)$. The subspace is orthogonal to $(j,-y)$. Normality removes the second block entirely from the self-commutator. Thus for $b=b(tF)>0$,
$$
        \frac{b^2}{b+tV(F)}\le \|P i\|^2\le\|P j\|^2
                        \le b-\frac{b^2}{b+tV(F)}.
$$
For a sequence $t\downarrow0$ with $b(tF)/t\to C<\infty$, take a limiting word space as in §2 but with marked vectors $i/\sqrt t,j/\sqrt t$. The operators remain uniformly bounded with resolvents locally bounded off $N$. The self-commutators tend to zero in norm, hence the limiting operator is normal, supported on $N$ in the spectral sense. Its two vectors give $F$ as a Cauchy transform by the spectral theorem, with variation at most $C$ by Cauchy-Schwarz on any finite spectral partition. This proves (9).

## 7. No universal Hilbert representation

Consider the real span of $F=\mathbf1_{D_1}$ and $G=\mathbf1_{D_2\setminus D_1}$, ignoring both circles. The metric in (1) does not admit an isometric embedding of even this plane in a real Hilbert space.

Indeed suppose such an embedding existed. For $t>0$ take the points $x=tF,y=tG$. On the integer subgroup they generate, the translations would act isometrically on the closed affine span, by affine extensions. This follows by polarizing distances at an origin in the image. This action has bounded orbits by (5), so it fixes the unique center of the smallest enclosing ball. For completeness, minimizing sequences of centers are Cauchy by the parallelogram identity on their midpoints, which also gives uniqueness. Take that fixed point for origin, write $U,V$ for the two commuting orthogonal operators, and $\xi$ for the image of the zero transfer. Then
$$
           b(kx+l y)=\|U^k V^l\xi-\xi\|^2 .
$$
Let $P,Q$ be the projections onto the fixed spaces of $U,V$. Averages of the first $n$ powers converge strongly to the respective projections, as one sees by telescoping on the ranges of $1-U,1-V$ and taking closures. The projections commute. Taking means on each axis and using (1) gives
$$
  2\|(1-P)\xi\|^2=1,\qquad 2\|(1-Q)\xi\|^2=3 .
$$
On the diagonal consider both $U V$ and $U V^{-1}$. The same argument gives $2\|(1-P_\pm)\xi\|^2=4$ with $P_\pm$ the corresponding fixed projections. They both contain $PQ$ in the projection order. Hence
$$
    4\le 2\|(1-PQ)\xi\|^2
           = 4-2\|(1-P)(1-Q)\xi\|^2 .
$$
Thus $\xi$ has no component moving under both groups. In particular $b(t(F+G))=b(tF)+b(tG)$, since the two moving parts are orthogonal.

But the variations in (9) are $V(F)=1$, $V(G)=3$, $V(F+G)=2$ by the boundary Cauchy integral on the circles. Dividing the proposed additivity by $t$ and letting $t\downarrow0$ contradicts (9). Thus (4) gives genuine triangles while the squared distance fails conditional negative definiteness. The same obstruction holds already on some finite-dimensional space of rational functions with common denominator: a Hilbert embedding on each such space would give the required positive Gram matrices by the approximation of §2, and hence an embedding on this plane.
