# Removing a vector from the two pure sectors

Informal mathematics, 27 December 2026. Write $dm=dA/\pi$. Let $K$ be compact and full, with null boundary and $a=m(K)>0$. Use the transfer convention of [Transfer](Transfer.md) with squared mark norms $b(F)$. The ordinary Cauchy transform, the mean and variance are
$$
     C_K(z)=\int_K\frac{dm(w)}{z-w},\qquad
     m_0=\frac1a\int_K w\,dm(w),\qquad
     V=\frac1a\int_K |w-m_0|^2\,dm(w).
$$

The transfer
$$
 F_*(z)=\begin{cases}
   z-m_0&z\in K^\circ,\\
   z-m_0-a/C_K(z)&z\notin K
 \end{cases}
$$
has mass $V$. Omit $\partial K$ and exterior zeros of $C_K$. These are permissible exceptions since the Cauchy transform is analytic and not identically zero on the connected exterior, and its expansion shows that $F_*$ vanishes at infinity. When the Cauchy transform has a single simple pole and no other terms in the exterior formula, the exterior transfer vanishes.

More precisely, write $B,i,j$ for the balanced data of any transfer $F$ and $m$ for a complex number. For a prescribed interior $F(z)=z-m$, put
$$
            \lambda=\|(B^*-\bar m)i-(B-m)j\| .
$$
Then $\lambda\ge a$. If the exterior is also free to vary, the unique equality data $(m,F)$ are $(m_0,F_*)$. The unique exterior branch involves the Cauchy transform of exactly the unknown region. The result does not evaluate that transform or the minimum independently.

## 1. Construction of the exceptional exterior branch

Use the pure hyponormal sector $T$ of [Crossing §§3–5](Crossing.md) for $K$, with unit mark $u$ and $[T^*,T]=a uu^*$. Its transpose $T^\top$ acts on the conjugate Hilbert space. The marked scalar resolvent of either operator is $C_K(z)/a$ in the exterior, first by the exterior determinant taking the coefficient of $\bar w^{-1}$ and then by analytic continuation. With
$$
       D=T\oplus T^\top,\qquad
       e=(u,\bar u)/\sqrt2,\quad f=(u,-\bar u)/\sqrt2
$$
we have $[D^*,D]=a(ef^*+fe^*)$. Separate the first direction $e$ only, writing the resulting block form as
$$
                      D=\begin{pmatrix}m_0&j^*\\i&B\end{pmatrix}.
$$
Block multiplication gives $[B^*,B]=ii^*-jj^*$ and $\|i\|=\|j\|$. Moreover
$$
              \|i\|^2=\tfrac12(\|Tu\|^2+\|T^*u\|^2)-|m_0|^2=V .
$$
The second equality follows by the coefficient of $z^{-2}\bar w^{-2}$ in the exterior determinant, which gives $\|Tu\|^2=a^{-1}\int_K|w|^2\,dm(w)+a/2$, and the rank-one commutator.

In the exterior where $C_K(z)\ne0$, the inverse of $z-D$ has nonzero upper left entry $C_K(z)/a$. Hence $z-B$ is invertible and
$$
                     z-m_0-j^*(z-B)^{-1}i=a/C_K(z).
$$

For $z\in K^\circ$ the operator $z-D$ has closed range and a one-dimensional kernel and cokernel by the pure sector gaps. In detail, $z-T$ is injective with closed range, and the adjoint kernel is one dimensional by cyclicity and the normalized evaluation at $z$. Use the transposed assertion on the other factor. Both the kernel and the adjoint kernel have nonzero projection onto $e$. Consequently $z-B$ is invertible. Indeed for any target in $e^\perp$ there is a unique correction in the direction $e$ placing it in the range of $z-D$, and a unique preimage of that correction plus target orthogonal to $e$. Now the kernel of $z-D$ gives $j^*(z-B)^{-1}i=z-m_0$. This proves the realization and the mass assertion. The off-diagonal block of the commutator gives $\lambda=a$.

In the realization of $F_*$ the marked word moments are intrinsic by [Blaschke](Blaschke.md) §3. The uniqueness argument there uses only equality of transfers off a common compact null set, so also applies to nonzero exterior branches.

## 2. The variational characterization

Given any of the pairs $(m,F)$ in the introduction form
$$
       D=\begin{pmatrix}m&j^*\\i&B\end{pmatrix},\qquad
       d=\binom{0}{(B^*-\bar m)i-(B-m)j},\qquad e=\binom10 .
$$
Then $[D^*,D]=ed^*+de^*$ with $d\perp e$. At all regular points of the interior there is a nonvanishing holomorphic eigenfamily
$$
                    X_z=\binom{1}{(z-B)^{-1}i},\qquad D X_z=z X_z
$$
and similarly for $D^*$ over the conjugate interior. By the jet lower bound applied to the span of $X_z$,
$$
                     a\le\operatorname{Tr}[D,D^*]_+=\|d\|=\lambda .
$$

Suppose equality holds. Put $u_\pm=(e\pm d/a)/\sqrt2$. The invariant span of the eigenfamily reduces $D$, contains $u_-$ and is orthogonal to $u_+$. Indeed on compression to this span the trace is
$$
               a\|P u_-\|^2-a\|P u_+\|^2-\|P D(1-P)\|_{\rm HS}^2 ,
$$
and no term can lose anything. Apply the same proof to the adjoint family. The two spans are orthogonal, since eigenvectors against adjoint eigenvectors at distinct points pair to zero and the families are continuous. Their mark normalizations are $u_-^* X_z=\sqrt2$ and likewise for the adjoint. By the local trace at equality, or the rank-one determinant on the restricted sectors, the marked ordinary resolvents at both marks are $C_K(z)/a$ near infinity. Thus
$$
       \frac1{z-m-F(z)}=e^*(z-D)^{-1}e=\frac{C_K(z)}a
$$
near infinity. This gives $m=m_0$ and the indicated exterior germ.

To cover arbitrary exceptional sets inside the exterior, discard the reducing complement of the two families for $D$. It is orthogonal to $e$, so it contributes nothing to either mark of the compression $B$. By the same gap argument as in §1 both restricted sectors have spectra in $K$. The scalar resolvent identity thus continues throughout the exterior on their sum by connectedness, and the argument of §1 applies. This proves uniqueness up to the convention of omitting compact null sets.

## 3. Linear flags with zero exterior branch

For every $t>0$ and every $m$ off $\partial K$, a complementary estimate is
$$
  b=b\big(t(z-m)\mathbf1_K\big)\ \ge\ \frac{ta}{1+t}.                    \tag{1}
$$
Equality requires $K$ to agree up to area zero with the disk centered at $m$ of area $a$. This agrees with the exact power-one formula of [Transfer](Transfer.md) when $K$ is the disk. In particular (1) is strict for $M$.

Here is a proof by the minimum norm crossing. Write $R_z=(z-B)^{-1}$ and $F(z)=j^*R_z i$ in a balanced realization with spectrum contained in $\partial K$. Split at the closed exterior cyclic subspace $H_+$,
$$
 B=\begin{pmatrix}T&C\\0&S\end{pmatrix},\qquad
            i\in H_+,\quad j\in H_-=H_+^\perp .
$$
For $z\in K^\circ$, $F(z)\ne0$, use normalized vectors
$$
       x_z=P_- R_z i/F(z),\qquad y_z^*=j^*R_z|_{H_+}/F(z).
$$
Then $j^*x_z=y_z^*i=1$ and $S x_z=z x_z$, $y_z^* T=z y_z^*$. By [Crossing §2](Crossing.md) the crossing $C$ has squared Hilbert–Schmidt norm $a-b$ and is the minimum norm solution of
$$
                         y_z^* C x_z=-1/F(z) .
$$

For $v=R_m^*j$ the resolvent identity and $F(m)=0$ give $v\in H_-$ and $v^* x_z=-1/(z-m)$. Hence $i v^*/t$ is another solution. By orthogonality to the difference,
$$
        t(a-b)=i^* C v=i^*(B-m)v .
$$
The balance or (3) of [Transfer](Transfer.md) on the adjoint triple gives
$$
                \|(B-m)v\|^2+|j^*v|^2=b .
$$
Consequently we have the exact error formula
$$
              2\big((1+t)b-ta\big)=
                    \|(B-m)v-i\|^2+|j^*v|^2.                       \tag{2}
$$
At equality $(B-m)v=i$, so $v=-R_m i$ and $\|v\|^2=-j^*R_m^2 i=F'(m)$. Therefore $m$ is interior, $\|v\|^2=t$, and the trial $i v^*/t$ also has squared norm $a-b$. The minimum is unique, so $C=i v^*/t$. The off-diagonal balance $T^*C=CS^*$ and $Sv=m v$ give $T^* i=\bar m i$. Also
$$
                       [T^*,T]=ii^*+CC^*=\frac a b ii^* .
$$
The commutator gives the orthonormal basis $(T-m)^k i/(\sqrt b\,a^{k/2})$ by induction and cyclicity. Thus $T-m$ is a unilateral shift of weight $\sqrt a$. Since $y_z^*$ is a nonzero left eigenvector, $|z-m|<\sqrt a$ throughout the interior, proving the equality statement by area. The weak bound extends to $m\in\partial K$ by continuity.

## 4. Several simple poles in the reciprocal

Let $r_1,\dots,r_N$ be distinct off $\partial K$, $c_h\ne0$ complex and
$$
        g(z)=\sum_{h=1}^N\frac{c_h}{z-r_h},\qquad F=\frac{\mathbf1_K}{g}.
$$
Use the zero exterior branch even at any removable exterior exceptions. Then
$$
              \boxed{\quad b(F)\ge\frac{a}{1+\sum_h|c_h|} .\quad}       \tag{3}
$$
Indeed include just $\partial K$ and the interior poles of $F$ in the exceptional set. Each $r_h$ is regular for the transfer with value zero. For $v_h=R_{r_h}^*j$ the same trial gives
$$
    C=\operatorname{proj}\left(\sum_h c_h i v_h^*\right),\qquad
    a-b=\sum_h\bar c_h\,i^*(B-r_h)v_h .
$$
The projection is onto the closed linear span of the representing vectors of the crossing constraints. As before $\|(B-r_h)v_h\|\le\sqrt b$. This proves (3) and also gives the exact gap
$$
 2\left(\left(1+\sum_h|c_h|\right)b-a\right)=
    \sum_h |c_h|\left(
        \|(B-r_h)v_h-(c_h/|c_h|)i\|^2+|j^*v_h|^2\right).
$$

Equality can occur only when $N=1$. In fact at equality $v_h=-(c_h/|c_h|)R_{r_h}i$, so by the resolvent identity these vectors are orthogonal for distinct $h$. Also $\|v_h\|^2=(c_h/|c_h|)F'(r_h)$, forcing all points interior and $\|v_h\|^2=1/|c_h|$. The trial has the minimum norm, hence $C=i v^*$ with $v=\sum_h\bar c_h v_h$. Then $T^* C=C S^*$ implies $v$ is an eigenvector for $S$. But $Sv_h=r_h v_h$ by the equality formula, so their nonzero linear combination cannot be an eigenvector unless there is only one point.

For an interior polynomial transfer $tP(z)$ with simple roots off the boundary, (3) uses the finite sum $\sum_{P(r)=0}|P'(r)|^{-1}/t$. This includes each critical polynomial with simple centers. The estimate involves the unevaluated area $a$ and gives no uniform summation of those residues in the degree.
