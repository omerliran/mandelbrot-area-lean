# A minimum norm problem for the loss of area

Informal proof, December 27, 2026. Use $dm=dA/\pi$. Let $K$ be a full compact set of area $a=m(K)>0$ with null boundary. Let $O$ be open in $K^\circ$ with $m(O)=a$. Use [Transfer](Transfer.md) for a function $F$ zero off $K$, holomorphic and nonzero on $O$, with exceptional set $K\setminus O$. We will compute the coefficient
$$
       \lim_{t\to\infty}t^2(a-b(tF)).
$$
For $K$ connected, $R$ large enough that $K\subset D_R=\{|z|<R\}$, put
$$
  L(z,w)=\frac{1}{R^2-z\bar w}\exp\!\int_{D_R\setminus K}
                 \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)},\qquad z,w\in O .
$$
Then
$$
 \boxed{\qquad 0\le t^2(a-b(tF))\le \|1/F\|_{L^2}^2,\qquad
     \lim_{t\to\infty}t^2(a-b(tF))=\|1/F\|_{L^2}^2 .\qquad}             \tag{1}
$$
The norm is that of the reproducing kernel Hilbert space with kernel $L(z,w)^2$, with $+\infty$ allowed. For $F=\mathbf1_K$, the coefficient is finite and at most $a^2$. The formula includes the unknown area moments of $K$, so does not by itself evaluate $a$ for the Mandelbrot set. The proof also gives an exact minimization at each finite amplitude and the pure operators needed for the other tests.

## 1. The trace lower bound with a perturbation

Suppose $[B,B^*]\le Q$ for a positive trace-class operator $Q$. If $B+E$ for a Hilbert–Schmidt perturbation $E$ has a nowhere zero analytic eigenfamily on $O$, then with $P$ the projection onto the closed span of that family, $A=P B|_{P\mathcal H}$,
$$
             m(O)\le\operatorname{Tr}[A,A^*]\le
                \operatorname{Tr}PQP+\|(1-P)E P\|_{\rm HS}^2 .         \tag{2}
$$
Here is the modification to [JetTrace §§1–3](JetTrace.md). Compression gives the indicated trace-class upper majorant since $(1-P)BP=-(1-P)EP$. On $P\mathcal H$ use the finite invariant exhaustions for $A+P E P$. For their projections $V$,
$$
        \|(1-V)A V\|_{\rm HS}=\|(1-V)P E P V\|_{\rm HS}\longrightarrow0.
$$
Thus the compressed traces of $[A,A^*]$ are bounded below by $-o(1)$, proving the trace class assertion and the upper bound. In the two compressed positive operators defining the trace log, the extra square in the denominator costs at most $\|(1-V)A V\|_{\rm HS}^2/s$ at fixed regularizer $s>0$. The numerator contributes the same positive determinant as in JetTrace (2) with the compression of $A-w$. At a last normalized Taylor residual $v$, the adjoint of $P E P$ applied to $v$ tends to zero by compactness and weak convergence to zero. Hence for any admissible disk radius $r$ at $w$, along the chosen exhaustion
$$
       \|V(A-w)^*v\|=o(1),\qquad
       \|(1-V)(A-w)^*v\|\ge r-o(1)
$$
on $P\mathcal H$. This proves the same lower bound $\log(1+r^2/s)$ on the trace log. Integration and Fatou give (2).

## 2. The crossing between the two sectors

Take a balanced realization of $tF$ with operator $B$ and marks $i,j$, $\|i\|^2=\|j\|^2=b=b(tF)$. Let $H_+$ be the closed span of the exterior vectors $(z-B)^{-1}i$, $H_-=H_+^\perp$. Write
$$
 B=\begin{pmatrix} T&C\\0&S\end{pmatrix},\qquad i\in H_+,\quad j\in H_- .
$$
The space $H_+$ is invariant for $B$ and all the exterior resolvents by the resolvent identity. It is cyclic for $T$ at $i$ by analytic continuation from infinity and fullness. The balance gives
$$
 [T^*,T]=ii^*+CC^*,\qquad [S,S^*]=jj^*+C^*C,\qquad T^*C=CS^* .
$$
The trace upper bound in JetTrace §5 gives $b+\|C\|_{\rm HS}^2\le a$, since $\sigma(T)\subset K$. For $z\in O$, define
$$
    x_z=\frac{P_-(z-B)^{-1}i}{tF(z)},\qquad
    y_z^*=\frac{j^*(z-B)^{-1}|_{H_+}}{tF(z)}.
$$
Then $S x_z=z x_z$, $y_z^* T=z y_z^*$ and $j^* x_z=y_z^*i=1$. The jet lower bound for $S$ gives the reverse trace inequality. Hence
$$
                      a-b=\|C\|_{\rm HS}^2.                           \tag{3}
$$

Moreover $C$ is the **unique minimum norm solution** of the linear equations
$$
                y_z^* E x_z=-1/(tF(z)),\qquad z\in O.                  \tag{4}
$$
Indeed $P_-(z-B)^{-1}|_{H_+}=tF(z)x_z y_z^*$ since both sides agree at $i$ and kill the range of $z-T$, hence agree on all powers at $i$. Apply this block to $-C x_z$ to get $x_z$ by the inverse identity. Conversely for any solution $E$ the vector
$$
                       X_z=(z-B)^{-1}(-E x_z,0)
$$
projects onto $x_z$ and is a nonzero eigenvector for $B$ with the additional upper right block $-E$. Apply (2) with $Q=jj^*$ to get $a\le b+\|E\|_{\rm HS}^2$. Strict convexity gives uniqueness. In particular $C$ belongs to the closed span of $y_z x_z^*$, the vectors representing the constraints.

Put $L_{x,t}(z,w)=x_w^*x_z,\ L_{y,t}(z,w)=y_z^*y_w$. Inner products will be linear in the first variable. The Gram matrix of the representing vectors gives
$$
                    t^2(a-b)=\|1/F\|_{L_{x,t}L_{y,t}}^2.               \tag{5}
$$
More explicitly the map $E\mapsto(z\mapsto y_z^*E x_z)$ on their closed span is unitary onto the function space on the right.

## 3. All trace moments at equality

Suppose $[D,D^*]\ge0$ has trace $a$ and $D$ has a nowhere zero analytic eigenfamily on $O$. The family spans a reducing space containing the range of $[D,D^*]$ by equality in JetTrace (1), with normal complement. Write
$$
  h_s(w)=\operatorname{Tr}\big(\log((D-w)(D-w)^*+s)
                               -\log((D-w)^*(D-w)+s)\big).
$$
We have
$$
              h_s(w)=\int_K\frac{dm(\xi)}{s+|w-\xi|^2}.              \tag{6}
$$
To see this use the functional
$$
      \mathcal L(x^j\bar x^k)=
              \frac{\operatorname{Tr}[D^{j+1},(D^*)^{k+1}]}
                   {(j+1)(k+1)} .
$$
The calculation in JetTrace §3 gives on the disk $|w|<R_0$, $R_0>4(\|D\|+1)$,
$$
       \int f(w,\bar w)h_s(w)\,dm(w)
                       =\mathcal L(f)\log(1/s)+O_f(1)
$$
for every polynomial $f$. For the extension from $f=1$, at large $s$ apply $\mathcal L$ to the power series in $x,\bar x$ of the integral of $f(w,\bar w)/(s+|w-x|^2)$. Expand the numerator around $x$. A factor $|w-x|^2$ reduces to a polynomial integral minus $s$ times an integral of lower degree. For a pure positive power use
$$
 \frac{(w-x)^p}{s+|w-x|^2}
  =\partial_{\bar w}\big((w-x)^{p-1}\log(s+|w-x|^2)\big)
$$
and similarly for conjugates.
 The boundary terms are uniformly analytic in independent $x,y$ replacing $x,\bar x$ on the bidisk of radius $\|D\|+1$ down to $s=0$, as $\Re((w-x)(\bar w-y))>0$ there on the integration circle. The constant numerator term is the explicit disk integral of JetTrace §3. This gives real analytic continuation on $s>0$ and uniform bounds after removal of $f(x,y)\log(1/s)$. The monomial bound for $\mathcal L$ justifies its application by Cauchy's inequalities.

By positivity, the jet lower bound and equality of total masses, $h_s/\log(1/s)$ tends in $L^1$ on this disk to $\mathbf1_O$. Indeed the negative discrepancy from the indicator has integral tending to zero by dominated convergence. Hence $\mathcal L(f)=\int_K f\,dm$. The unintegrated power series at large $s$, followed by continuation, now proves (6).

For invertible $w-D$ the limit at $s=0$ is a log determinant. In detail, for $Q=[D,D^*]$, $Y=(w-D)^*(w-D)$, it is
$$
                   \log\det(I+Y^{-1/2}Q Y^{-1/2}).
$$
Both sides vanish when $Q$ in the log difference is scaled to zero. After scaling it by $v$, both have derivative $\operatorname{Tr}(Q(Y+vQ)^{-1})$ by cyclicity in the resolvent integral. The determinant is the Fredholm determinant.

## 4. The pure sector and its spectral gaps

Suppose in §3 the family has dense span and $Q=j j^*$ has rank one, with $j^*X_z=1$. Then $\|j\|^2=a$. There are no eigenvectors of $D^*$, since one would be orthogonal to every $X_z$ except possibly at one point, hence to all of them by continuity. For $z\in O$ this also gives $\ker(z-D)=\mathbb C X_z$, since an eigenvector orthogonal to $j$ would be an adjoint eigenvector by the commutator.

Put $Y=(z-D)^*(z-D)$, $Z_1=Y+Q$. The rank-one determinant formula at $s>0$ reads
$$
   1+j^*(Y+s)^{-1}j=\exp\!\int_K\frac{dm(\xi)}{s+|\xi-z|^2}
                    =(1-j^*(Z_1+s)^{-1}j)^{-1}.                      \tag{7}
$$
For $z\in O$ take $\delta=\operatorname{dist}(z,\mathbb C\setminus O)$. Factoring out $(s+\delta^2)/s$ in the middle leaves a positive real analytic function down to $s>-\delta^2$. By Stieltjes inversion both spectral measures at $j$ vanish on $(0,\delta^2)$, with no zero mass for $Z_1$. In the exterior take $\delta=\operatorname{dist}(z,K)$ and both measures vanish on $[0,\delta^2)$. The spectral projections on each common gap for the two operators agree. Indeed the range for either operator is perpendicular to $j$, so the other one agrees there and preserves that range. The common projection reduces $D$ by $(z-D)Y=Z_1(z-D)$ and has normal restriction. A reducing normal part is impossible since the projections of the eigenfamily onto it would be adjoint eigenvectors or zero. Thus these gap projections vanish.

In particular $\sigma(D)\subset K$, and $z-D$ is surjective with one-dimensional kernel throughout $O$. Multiplying (7) by $s$ and sending $s$ down to zero gives
$$
       \frac1{\|X_z\|^2}=J_K(z):=
          \delta^2\exp\int_{K\setminus D(z,\delta)}
                                   \frac{dm(\xi)}{|\xi-z|^2}.          \tag{8}
$$
The vector $j$ is cyclic under $D^*$. Indeed the span of its powers is invariant under the exterior resolvents by connectedness and continuation from infinity. On restriction to this span the commutator $[D,D^*]$ in the hyponormal orientation for $D^*$ gains a positive square. The trace upper of JetTrace §5 with polynomial lists bounds the trace by $a$, so this square vanishes. The complement is reducing and normal, hence zero.

## 5. Limit of the constraints

Send $t\to\infty$ in §2. By Transfer §4, $b\to a$, so $\|C\|_{\rm HS}\to0$. The operators are uniformly bounded by the exterior estimates of Transfer §2. On each compact subset of $O$ so are $x_z,y_z$. For example, let $U_z=(z-B)^{-1}i/(tF(z))$ so that $P_- U_z=x_z$. The balance gives
$$
          \|(\bar z-B^*)U_z\|^2\le1+b/|tF(z)|^2.
$$
Taking the Fourier coefficient of order $-1$ on a small circle bounds $\|U_z\|$ at the center. Use the adjoint argument for $y_z$.

Extract subsequential limits of the Gram matrices of words in the operators and adjoints on the marks and evaluation vectors, using countable dense point lists and local analyticity as in JetTrace §8. Write $T_0,S_0$ for the limiting operators. The commutators $[T_0^*,T_0]$ and $[S_0,S_0^*]$ are now rank one of trace $a$ by (3). The limiting eigenfamilies for $T_0^*,S_0$ retain their normalizations and each spans a reducing subspace containing its mark by §3. Discard the normal complements. We have the pure sectors of §4, using the conjugate domain for $T_0^*$.

By polarizing the exterior determinant (7) at $s=0$ near infinity, the polynomial Gram matrix $W$ for the limiting mark $i_0$ of $T_0$ satisfies
$$
  \sum_{h,k\ge0}\frac{W_{hk}}{z^{h+1}\bar w^{k+1}}
       =\exp\!\int_K\frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}-1,\qquad
     W_{hk}=\langle T_0^h i_0,T_0^k i_0\rangle .                       \tag{9}
$$
Indeed use $D=T_0^*$ at $\bar z$. Thus the marked operator is unique up to unitary equivalence by cyclicity. The transpose gives the marked $S_0$ up to unitary equivalence. The polynomial space with norm $\|p(T_0)i_0\|$ has continuous point evaluations on $O$, since $(y_z^0)^*p(T_0)i_0=p(z)$ for the limiting evaluation vectors. Denote the kernel by $L$. The vectors are uniquely determined, and the transpose identifies the second family. Consequently
$$
                L_{x,t}\to L,\qquad L_{y,t}\to L
$$
pointwise, including between different components.

In fact $L_{x,t},L_{y,t}$ dominate $L$ in kernel order. Apply §3 at $s=0$ near infinity to $T^*$ (with conjugated variable) and $S$. With $D_0=(i,C)$ as a row of operators for the first case, the polarized determinant on $H_+$ is
$$
   \det(I+D_0^*(w-T)^{-*}(z-T)^{-1}D_0)
                 =\exp\!\int_K\frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}.
$$
Its expansion by exterior powers is a sum of positive kernels, as the products are Gram kernels of the Hilbert–Schmidt exterior powers of $(z-T)^{-1}D_0$. The first-order term contains the Gram kernel just of $(z-T)^{-1}i$. Extracting Laurent coefficients by circle integration gives
$$
                        \|p(T)i\|\le\|p(T_0)i_0\| .
$$
Hence there is a contraction from the latter polynomial completion to the former, taking polynomial vectors to their namesakes. Its adjoint sends $y_z$ to $y_z^0$, giving the desired domination. Use the same argument at $S^*$ with conjugation for the other inequality.

Thus $L_{x,t}L_{y,t}$ dominates $L^2$. For the squared norm of a function $g$ in a kernel $J$, use the supremum of
$$
       \frac{|\sum_l\bar c_l g(z_l)|^2}
                 {\sum_{l,k}\bar c_l J(z_l,z_k)c_k}
$$
over finite lists, by duality on the evaluation vectors (a nonzero numerator with zero denominator gives infinity). This proves (1) from (5), using domination for the upper bound and convergence on each list for the lower limit. The diagonal restriction of the tensor square realizes the space with kernel $L^2$ as a Hilbert space quotient. Applying it to the constant tensor $1\otimes1$ bounds $\|1\|_{L^2}^2$ by $a^2$.

## 6. Explicit formula for the kernel

Equation (8) gives $L(z,z)=1/J_K(z)$. The disk identity $J_{D_R}(z)=R^2-|z|^2$ follows from the weighted shift on the disk in (7) or by direct integration. Dividing the two formulas proves the claimed diagonal values of $L$. On a connected interior the off-diagonal values follow by polarization. In general take connected $K$ and nested closed exterior equipotentials $K_l\downarrow K$, each with analytic boundary and connected interior. Apply the pure construction to each of them. Their pure operators are uniformly bounded, since the norm of a hyponormal operator is its spectral radius by logarithmic convexity of the power norms on each vector. The evaluation vectors are locally bounded in $O$ by (8). Extracting their Gram limit as in §5 gives a pure sector for $K$ after removing a possible normal complement, since $m(K_l)\to a$ and the marks and eigenfamilies retain their normalizations. Its polynomial Gram matrix is (9), so its kernel is $L$ even across components. Passing to the limit in the integral for each pair in $O$ proves the formula in the introduction.

Only $K$ needs to be connected in this step. The formula is independent of the choice of $R$ by uniqueness. The case $O=K^\circ$ applies to the indicator, and deleting interior zeros or poles from that set does not change its area.

## 7. General domains and credit

[Sieve Finch, swarm 1360](https://sciencejournal.ai/swarm/files/fileset:476a2939db3c0c8900b5b417bef03034c66d33ce60230da73ff071873629d8a4) independently obtained (1) for general compactly supported transfers by comparing finite unions of separated disks and then exhausting in area. This covers holes and disconnected interiors. The kernel is the classical interior exponential transform of [Gustafsson and Putinar, equations (1.4)–(1.9)](https://web.math.ucsb.edu/~mputinar/laq4.pdf#page=2). A [direct extension of the proof above](Holes.md) replaces the equipotential argument by a regularized determinant that joins arbitrary components. That extension also sharpens the comparison in [Sieve Finch, swarm 1358](https://sciencejournal.ai/swarm/files/fileset:ece5cf312304a494bb5fff1d460f14d37f7d5833fe055f4f915926c3ac557682).
