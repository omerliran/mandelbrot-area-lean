# The crossing formula on sets with holes

Informal proof for review. Use $dm=dA/\pi$ and the notation of [Crossing](Crossing.md).

## 1. The problem of different components

[Sieve Finch, swarm 1360](https://sciencejournal.ai/swarm/files/fileset:476a2939db3c0c8900b5b417bef03034c66d33ce60230da73ff071873629d8a4) independently obtained the first moment formula for general compactly supported transfers by comparing finite unions of separated disks and then exhausting in area. This covers holes and disconnected interiors. The kernel is the classical interior exponential transform of [Gustafsson and Putinar, equations (1.4)–(1.9)](https://web.math.ucsb.edu/~mputinar/laq4.pdf#page=2). We give a direct proof using a regularized determinant joining arbitrary components. Polarization of a diagonal identity in one component alone misses these entries. We also sharpen the comparison from [Sieve Finch, swarm 1358](https://sciencejournal.ai/swarm/files/fileset:ece5cf312304a494bb5fff1d460f14d37f7d5833fe055f4f915926c3ac557682) and give a strict lower bound for a union from its pieces.

For a transfer $F$ holomorphic off a compact null set and zero near infinity, use its open nonzero set $\Omega$ away from the exceptional set and write $a=m(\Omega)>0$. With the positive measure in [TransferPick](TransferPick.md) we compute
$$
 M_1(F)=\int v\,d\mu_F(v)=\lim_{t\to\infty} t^2(a-b(tF)).
$$
The second equality is monotone convergence. The norm formula is (8) below. Even for an indicator the unknown area enters the kernel. These results do not supply a finite evaluation.

## 2. A regularized determinant joining two points

Use a bounded operator $D$ with positive trace-class commutator
$$
 [D,D^*]=JJ^*,
$$
where $J$ is Hilbert–Schmidt from an auxiliary space to the space of $D$. Assume the equal-trace log identity of Crossing §3 for the bounded measurable set $\Omega$,
$$
 \operatorname{Tr}\big(\log(A_z A_z^*+s)-\log(A_z^* A_z+s)\big)
       =I(z,s):=\int_\Omega\frac{dm(\xi)}{s+|z-\xi|^2},
      \qquad A_z=z-D,\quad s>0 .
 \tag{1}
$$
Here $dm=dA/\pi$. In this notation $D$ can be the lower sector of Crossing §2 or the adjoint of the upper one with reflected region.

Choose any $w$ where $A_w$ is onto, and set
$$
 \begin{aligned}
 X(z,s)&=(A_z A_z^*+s)^{-1}J,\qquad
 H(z,s)=A_z^* X(z,s),\\
 B(z,s)&=I-J^*X(z,s),\qquad H_w=H(w,0),\\
 U(z,s)&=I-H_w^*H(z,s).
 \end{aligned}
$$
The subscript on $H_w$ here means a zero regularizer. For $s>0$ we claim
$$
 \boxed{\displaystyle
 \det U(z,s)=
 \exp\!\left(-\int_\Omega
    \frac{\bar z-\bar\xi}
         {(s+|z-\xi|^2)(\bar w-\bar\xi)}\,dm(\xi)\right).}
 \tag{2}
$$
For the applications it suffices to take $w$ outside $\overline\Omega$ with $A_w$ invertible, or $w$ in the interior for a pure sector with one-column $J=j$. In the latter case surjectivity follows from Crossing §4.

Write $Y=A_z^* A_z$. The resolvent formula and (1) give
$$
 B=(I+J^*(Y+s)^{-1}J)^{-1},\qquad
 X=(Y+s)^{-1}JB,\qquad \log\det B=-I(z,s).
$$
All determinants are Fredholm determinants of trace-class perturbations of the identity. In particular $B$ is strictly positive and $H(z,s)^*H(z,s)\le I-B$, while $H_w^*H_w\le I$. Thus $U(z,s)$ is invertible for $s>0$.

As $H_w^*A_w^*=J^*$, we have
$$
 U=B-(\bar z-\bar w)H_w^*X.
$$
Direct differentiation at fixed $s$ gives
$$
 \partial_{\bar z}H
   =\big(I-A_z^*(A_z A_z^*+s)^{-1}A_z\big)X
   =s(Y+s)^{-1}X .
$$
Differentiating $X=(Y+s)^{-1}JB$ in $s$ gives
$$
 (Y+s)^{-1}X=-\partial_s X+X B^{-1}\partial_s B .
$$
Combining the last three equations yields the matrix identity, in the indicated order,
$$
 \big((\bar z-\bar w)\partial_{\bar z}+s\partial_s\big)U
                 =s U B^{-1}\partial_s B .
$$
Taking the logarithmic derivative of the determinant, with only local branches needed, gives
$$
 \big((\bar z-\bar w)\partial_{\bar z}+s\partial_s\big)\log\det U
                     =-s\partial_s I .
 \tag{3}
$$
The derivatives of $U-I$ and $B-I$ exist in trace norm by the Hilbert–Schmidt products. If $J_0(z,w,s)$ denotes the integral in (2) without its negative sign, direct differentiation gives
$$
 \big((\bar z-\bar w)\partial_{\bar z}+s\partial_s\big)J_0
                 =-\int_\Omega\frac{s\,dm(\xi)}
                                     {(s+|z-\xi|^2)^2}
                 =s\partial_s I.
$$
The single $|\xi-w|^{-1}$ singularity is locally integrable, so all these differentiations at positive $s$ are valid.

Fix any $\kappa>0$ and put $s=\kappa|z-w|^2$. Equation (3) and the chain rule now say that
$$
 \det U(z,\kappa|z-w|^2)\,
             \exp J_0(z,w,\kappa|z-w|^2)
$$
is holomorphic on the punctured plane. It tends to $1$ at infinity. Indeed $\|H(z,s)\|_2=O(|z|^{-1})$ there and the integral is bounded by $(2\sqrt s)^{-1}\int_\Omega|\xi-w|^{-1}\,dm(\xi)$. To remove the singularity at $w$, put $r=|z-w|$. Then
$$
 |J_0-I|\le
    r\int_\Omega\frac{dm(\xi)}{(s+|z-\xi|^2)|w-\xi|}
    \le\int_{\mathbb C}\frac{dm(\eta)}
                   {(\kappa+|1-\eta|^2)|\eta|}<\infty ,
$$
by $\xi=w+(z-w)\eta$. Since $A_w$ is onto, $A_z A_z^*$ is uniformly invertible near $w$, so $U$ extends smoothly there down to $s=0$ as a trace-class perturbation of the identity. If $A_w$ is also injective then (1) shows $I$ stays bounded near $(w,0)$, which suffices. In the other case choose $v\in\ker A_w$ nonzero and put $q=J^*v$. Then $Jq=A_w A_w^* v$, so $q\ne0$, $X(w,0)q=v$, and $B(w,0)q=0$. The exact scalar identity is
$$
 q^*U(z,s)q=(s+|z-w|^2)v^*X(z,s)q .
 \tag{4}
$$
Indeed $v^* A_w A_z^* X=v^*(A_z A_z^*+(w-z)A_z^*)X$ and $v^* A_z^*=(\bar z-\bar w)v^*$. This proves $q^*Uq=O_\kappa(r^2)$. Let $P$ project onto $q$. Since $U(w,0)=B(w,0)$ is self-adjoint and kills $q$, both off-diagonal blocks of $U$ are $O_\kappa(r)$. Consequently $(P/r+I-P)U(P/r+I-P)$ differs from the identity by a uniformly bounded trace-class term in trace norm. This proves $\det U=O_\kappa(r^2)$. Also $I\le\log(1+C/s)$ by a containing disk about $z$, so the product is bounded and the singularity removable.

Liouville's theorem makes the product identically one. Varying $\kappa$ proves (2) for every positive $s$ and $z\ne w$. At $z=w$ directly $U=B$ and $J_0=I$. For a one-column $J=j$ and normalized eigenvector $v_w$ the simpler case $q=1$ of (4) already gives the needed determinant bound.

## 3. Both kernels without filling a hole

For distinct $z,w$ outside $\overline\Omega$ such that $z-D,w-D$ are invertible, let $s\downarrow0$ in (2). The formula includes the diagonal by continuity there. Put $R_z=(z-D)^{-1}$. We obtain
$$
 \det(I-J^*R_w^*R_z J)
     =\exp\!\left(-\int_\Omega
        \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}\right).
$$
Since $A_z A_w^*-JJ^*=A_w^*A_z$, the inverse of the operator in this determinant is $I+J^*R_z R_w^*J$. Thus
$$
 \boxed{\displaystyle
 \det(I+J^*R_z R_w^*J)
     =\exp\!\int_\Omega\frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)} .}
 \tag{5}
$$
This holds across any two exterior components, including different bounded holes.

For distinct interior points in the pure case, take $v=v_w$ the normalized eigenvector with $j^*v_w=1$. Then $q=1$ and $X(z,0)=v_z$. Equation (4) and the same limit give
$$
 |z-w|^2 v_w^*v_z
     =\exp\!\left(-\int_\Omega
        \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}\right).
 \tag{6}
$$
Dominated convergence follows from $1/(|z-\xi||w-\xi|)$, locally integrable at either of two distinct points. Apply (6) also to the round disk $D_R$ containing $\overline\Omega$. For the backward shift of weight $R$ with mark $R e_0$ the normalized eigenvectors give kernel $1/(R^2-z\bar w)$. Equivalently integrate on the disk in polar coordinates. Dividing the formulas proves
$$
 v_w^*v_z=L_\Omega(z,w)
   =\frac1{R^2-z\bar w}
        \exp\!\int_{D_R\setminus\Omega}
              \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}
 \tag{7}
$$
on all interior pairs, with the diagonal by continuity. The calculation has used no connectedness or geometry approximation. The same formula for the opposite sector follows by reflection.

## 4. Changes to the direct crossing proof

For a compactly supported transfer off a compact exceptional null set $N$, let $\Omega$ be its nonzero locus off $N$. Take $K=\overline\Omega\cup N$, so $m(K)=m(\Omega)=a$, since the additional zeros on nonzero branches are discrete off $N$. Use the exterior set $U=\mathbb C\setminus K$, including every bounded hole. These are precisely the open regions where the transfer vanishes off the exceptional set.

Take $H_+$ to be the closed span of $(\lambda-B)^{-1}i$ over $\lambda\in U$. This span is invariant for $B$ and for every resolvent in $U$. Both block spectra are contained in $K$. The finite spans of resolvent columns have rank at most one on exit since $B(\lambda-B)^{-1}i=\lambda(\lambda-B)^{-1}i-i$. Consequently the trace upper argument of JetTrace §5 remains valid. All of Crossing §2 works. In the lower-left resolvent identity the two sides agree on $i$ and annihilate $(z-T)H_+$. Use
$$
 (\lambda-z)(\lambda-T)^{-1}i=i-(z-T)(\lambda-T)^{-1}i
$$
to obtain equality on the dense family in place of polynomial powers. The perturbed-family test and the minimum norm identity need no other change.

In Crossing §4 pure cyclicity is now under the resolvents of $D^*$ outside the reflected set. More explicitly for the upper sector take all $(\lambda-T_0)^{-1}i_0$ with $\lambda\notin K$. The closed span is invariant for $T_0$ and its resolvents in $U$, contains $i_0$ and has restriction spectrum in $K$. Its positive commutator gains the square of the incoming block. The trace upper bound by $a$ makes that square zero. The orthogonal complement would be reducing and normal, impossible in a pure sector. The lower adjoint sector works on the conjugated set. The spectral gap argument preceding cyclicity already applies to every hole since it is pointwise and uses just $\operatorname{dist}(\lambda,K)$.

Use the compactness step of Crossing §5 to extract the pure sectors. Formula (7) identifies both limiting evaluation kernels for every pair immediately, so that $L_{x,t},L_{y,t}\to L_\Omega$ pointwise. For kernel domination take $D=T^*$ in (5) and reflect and exchange the two variables. With $D_0=(i,C)$ in the notation of Crossing, for every $\lambda,\mu\in U$ one has
$$
 \det(I+D_0^*(\mu-T)^{-*}(\lambda-T)^{-1}D_0)
      =\exp\!\int_\Omega
                  \frac{dm(\xi)}{(\lambda-\xi)(\bar\mu-\bar\xi)}.
$$
This determinant acts on the auxiliary space. The exterior-power expansion gives a sum of positive kernels in all the labels $\lambda,\mu$. Its first-degree part contains the Gram kernel of $(\lambda-T)^{-1}i$. On the pure upper sector the entire determinant minus one is the Gram kernel of $(\lambda-T_0)^{-1}i_0$. Thus there is a contraction from the pure sector sending each resolvent column to its finite-amplitude counterpart in every exterior component. Its adjoint sends the finite evaluation vector $y_z$ to the pure one since evaluation on either column is $1/(\lambda-z)$. This proves $L_{y,t}\succeq L_\Omega$. Apply (5) to $S$ with the adjoint interpretation of its columns for $L_{x,t}\succeq L_\Omega$. This last step uses cyclicity only at the pure endpoint.

The Schur product and the finite-list norm formula in Crossing now prove
$$
 0\le t^2(a-b(tF))\le\|1/F\|_{\mathcal H(L_\Omega^2)}^2,\qquad
 \lim_{t\to\infty}t^2(a-b(tF))=\|1/F\|_{\mathcal H(L_\Omega^2)}^2
 \tag{8}
$$
for the full scope of Finch 1360, including the infinite case. The expression $t^2(a-b(tF))$ is the finite-amplitude minimum with kernel $L_{x,t}L_{y,t}$ exactly as in Crossing (5).

## 5. Independent short proof of the finite kernel domination

One can replace the exterior determinant part of §4 by the following monotonicity statement, using [TransferPick](TransferPick.md). For the input columns $W_t(\lambda)=(\lambda-B_t)^{-1}i_t$ of $tF$, every finite Gram quadratic form
$$
                    G_t=\Big\|\sum c_\lambda W_t(\lambda)\Big\|^2
$$
is increasing in $t>0$ and $G_t/t^2$ is decreasing. This applies to any fixed points off $N$, without requiring $F$ to vanish at those points.

For a rational minimal realization $(A,i,j)$ and metric $H(t)$ as in TransferPick put $x=\sum c_\lambda(\lambda-A)^{-1}i$. Then $G_t=t x^*H(t)x$. The right-half-plane argument for $i^*H(t)i$ there applies to every fixed $x$. In the removal of the regularizer, convergence of $t x^*H(t)x$ on the positive axis follows from the graph equality in Transfer §3. Indeed for two realizations the equality projection reduces their sum and sends the first input component to half the common input pair. Applying the resolvents proves equality of all their input Gram entries. The positive-measure step of TransferPick now gives a complete Bernstein function of $s=t^2$, permitting a nonnegative constant and linear term. Each nonnegative term of the representation is increasing and becomes decreasing after division by $s$. General transfers follow by rational approximation, Gram compactness and the same uniqueness, or just by passing the two inequalities for each pair of amplitudes.

For a finite linear combination of $x_z$ as in Crossing §2 the squared norm is
$$
 \inf_{d_\lambda}
   \frac1{t^2}\left\|\sum_z c_z W_t(z)/F(z)
                 -\sum_{\lambda\in U}d_\lambda W_t(\lambda)\right\|^2 ,
$$
with finite exterior lists and no restriction on the coefficients. Thus $L_{x,t}$ decreases in positive kernel order. The finite Gram tests of $y_z$ are suprema of squared linear combinations of the values $1/(\lambda-z)$ over the squared norm of the corresponding exterior column combination. Since those denominators increase, $L_{y,t}$ also decreases. Zero denominators correspond to zero numerators by the evaluation identity. Their limits are (7) by the pure Gram extraction. This gives a separate proof of domination, and strengthens it to monotonicity at every pair of positive amplitudes.

## 6. A stronger indicator comparison from the finite crossing

Let $F=\mathbf1_\Omega$, let $K=\overline\Omega$ with null boundary, write $d=\operatorname{diam}K$ and set
$$
 a=m(K),\quad c=a^{-1}\int_K z\,dm,\quad
 e=\int_K |z-c|^2\,dm-a^2/2,\quad b=b(tF).
$$
The following refinement uses the same $e$ as Finch 1358.
$$
 \boxed{\displaystyle
 b+b^2/t^2-a\ \ge\
 \frac{2e}{d^2(t^2/b+2+\sqrt3)}
 \ \ge\ \frac{2e}{d^2(t^2/a+3+\sqrt3)} .}
 \tag{9}
$$
In particular
$$
                        M_1(F)\le a^2-\frac{2ae}{d^2}.
 \tag{10}
$$
The diameter improves on twice a containing radius when these differ. With $d\le2R$, (9) also sharpens the finite-amplitude constants.

Work with the finite sectors $T,S,i,j,C$ of Crossing §2, and set $g=ij^*$, $\alpha=-tC$. On Hilbert–Schmidt operators put $\mathcal D E=TE-ES$. Since $\mathcal D^*\alpha=0$ and the evaluations of $\alpha,g$ agree, the minimum property proves
$$
 r=g-\alpha,\qquad
 k=\|r\|_2^2=b^2-t^2(a-b),\qquad
          \mathcal D^* g=\mathcal D^* r .
$$
Indeed $\alpha$ is the projection of $g$ to the span of the constraint vectors. There is no need to identify the whole intertwining kernel for this argument.

The operator $\mathcal D$ is hyponormal since
$$
 [\mathcal D^*,\mathcal D]E=[T^*,T]E+E[S,S^*].
$$
Its spectrum lies in $K-K$. To see this for $\lambda\notin K-K$, integrate
$$
 (z-T)^{-1}Y(\lambda-z+S)^{-1}\frac{dz}{2\pi\mathrm i}
$$
on a contour enclosing $K$ and excluding $\lambda+K$. This gives a two-sided inverse for $\lambda-\mathcal D$ on Hilbert–Schmidt operators by multiplication under the integral. Consequently $\|\mathcal D\|\le d$ by the spectral radius formula for hyponormal operators.

Let $u=i^*T i/b$, $A=T^*-\bar u$, $B=S^*-\bar u$. For each $z\in K$, $|u-z|\le\|T-z\|\le d$. Thus $\|A\|,\|B\|\le d$ by hyponormality of $T,S^*$. Put $D_T=ii^*+CC^*$ and $D_S=jj^*+C^*C$, both positive of trace $a$. By the second moment equality in Graph §1 for $T^*,S$,
$$
 \begin{aligned}
 2\int_K |z-u|^2\,dm
  &=2\|Ai\|^2+2\|AC\|_2^2+\operatorname{Tr}D_T^2\\
  &=2\|B^*j\|^2+2\|CB\|_2^2+\operatorname{Tr}D_S^2 .
 \end{aligned}
$$
For instance the first line uses $\operatorname{Tr}D_T(A A^*+A^*A)$ and $A A^*=A^*A+D_T$. Since the traces of squares are at most $a^2$, and $A\alpha=\alpha B$, addition gives
$$
 2e\le\|Ai\|^2+\|B^*j\|^2+2\|A\alpha\|_2^2/t^2 .
 \tag{11}
$$

Now $Ag,gB$ are orthogonal by $i^*A i=0$. Set
$$
 h=\|Ag-gB\|_2^2=b(\|Ai\|^2+\|B^*j\|^2)\le d^2 k .
$$
The parallelogram identity on $Ar,rB$ gives
$$
 \begin{aligned}
 2\|A\alpha\|_2
    &\le\|Ag+gB\|_2+\|Ar+rB\|_2\\
    &\le \sqrt h+\sqrt{4d^2 k-h}\le(1+\sqrt3)d\sqrt k .
 \end{aligned}
$$
The last scalar expression is increasing up to $h=2d^2 k$, beyond our interval. Substitution in (11) gives
$$
 2e\le d^2 k\left(\frac1b+\frac{2+\sqrt3}{t^2}\right).
$$
Since $k\ge0$ implies $t^2/b\le(t^2+b)/a\le t^2/a+1$, this proves (9). Sending $t$ to infinity gives (10).

For the actual Mandelbrot set, $|z^2+z|\le2$ implies $|z+1/2|\le3/2$. Equality in the latter forces $z^2+z=2$, leaving only $-2$ in the set. By compactness its diameter is strictly smaller than $3$. Since the shape defect is positive, this gives the purely symbolic application
$$
                      M_1(\mathbf1_M)<a^2-\frac{2ae}{9} .
$$
This improves the radius-$2$ substitution without any box enumeration. It does not evaluate the total mass $a$.

## 7. A second comparison using only low centered moments

The optimal one-direction correction to the endpoint tensor can also be written explicitly. Define
$$
 m_{20}=\int_K(z-c)^2\,dm,\qquad
 m_{22}=\int_K|z-c|^4\,dm .
$$
For $e>0$ it gives
$$
 M_1(\mathbf1_K)\le a^2-
    \frac{2a^2 e^2}{a m_{22}-a^4/3+2e^2+|m_{20}|^2}.
 \tag{12}
$$
This estimate is at least as strong as (10).

Use the pure upper model and $T$ now centered at $c$. Its endpoint space is the reproducing kernel space for (7). Indeed $x\mapsto(z\mapsto y_z^*x)$ is unitary onto it by density of the pure evaluation vectors, and the mark $i$ maps to $1$. On its tensor square set
$$
 \mathcal D=T\otimes I-I\otimes T,\qquad
 g=i\otimes i,\qquad q=T^*i,\qquad v=Ti .
$$
Diagonal restriction sends $g$ to $1$ and annihilates the range of $\mathcal D$ by the eigenrow property. Thus $g-\lambda\mathcal D\mathcal D^*g$ is an admissible lift for every $\lambda$. Its optimal squared norm is $a^2-\|\mathcal D^*g\|^4/\|\mathcal D\mathcal D^*g\|^2$. As in §6, $\|\mathcal D\|\le d$, which gives the comparison with (10).

The centered moments at infinity of (5) give
$$
 \begin{aligned}
  i^*v&=0,\qquad \|q\|^2=e,\qquad
  \|v\|^2=e+a^2,\qquad q^*v=m_{20},\\
  \|T^2i\|^2 &=m_{22}+a(e+a^2/2)+a^3/6 .
 \end{aligned}
$$
For the last identity take the coefficient of $z^{-3}\bar w^{-3}$ in the exponential. Also $\|T^2i\|^2=\|T^*Ti\|^2$ since $i^*v=0$. Hence $\|Tq\|^2=m_{22}-ae-a^3/3$ from $T^*Ti=Tq+a i$ and $i^*Tq=e$. Finally
$$
 \begin{aligned}
 \|\mathcal D^*g\|^2&=2ae,\\
 \mathcal D\mathcal D^*g&=Tq\otimes i+i\otimes Tq
                       -q\otimes v-v\otimes q,\\
 \|\mathcal D\mathcal D^*g\|^2
   &=2a\|Tq\|^2+2e^2+2e(e+a^2)+2|m_{20}|^2 .
 \end{aligned}
$$
These identities yield (12).

## 8. Omitting the pure spectral gap if desired

For the exterior contraction argument of §4, uniform exterior inverse bounds already follow from the finite operators. A hyponormal operator has hyponormal resolvent, by inverting its defining inequality at an invertible translate. Thus for both sectors the resolvent norm at $\lambda$ outside $K$ is at most the reciprocal distance to $K$. The two lower bounds on the translate and its adjoint pass to the Gram limit. Discarding a reducing normal complement preserves those bounds. Thus exterior rational cyclicity in §4 requires no separate spectral-gap theorem.

For the pure interior calculation there is also no need to assume surjectivity. Take $H_w=A_w^*v_w$ directly at the normalized eigenvector. Then $A_w H_w=j$ and $\|H_w\|=1$ by $A_w A_w^*v_w=j$. These two facts suffice in the positive-$s$ derivation of (2). In the scalar identity (4), $q=1$ and $\|X(z,s)\|\le\|v_z\|$ since $X(z,s)=(A_z A_z^*+s)^{-1}A_z A_z^*v_z$. The local bound on the analytic eigenvectors proves the needed $O_\kappa(r^2)$ estimate. Also $X(z,s)\to v_z$ since $\ker A_z^*=0$ by the dense analytic eigenfamily. This proves (6) directly. If using §5 for kernel domination, the entire endpoint cyclicity argument can be omitted as well.

## 9. Strict superadditivity across components

A consequence of the mixed interior and exterior formula is a comparison stronger than inclusion monotonicity. Let $A,B$ be two disjoint nonempty bounded open sets with null boundary. Put $\Omega=A\cup B$, $a_A=m(A)$, $a_B=m(B)$, and
$$
 d_{AB}=\sup\{|z-w|:z\in A,\ w\in B\}.
$$
For transfers $F_A,F_B$ equal to the restrictions of $F$ to the corresponding components, extended by zero, we have
$$
 \boxed{\displaystyle
 M_1(F)\ \ge\
    \frac{M_1(F_A)}{1-a_B/d_{AB}^2}
       +\frac{M_1(F_B)}{1-a_A/d_{AB}^2}.}
 \tag{13}
$$
Here $\Omega$ is the nonzero set of $F$ off its exceptional set. The statement persists for a partition after deletion of a null set. Both denominators are strictly between zero and one. For instance $B$ lies inside every disk of radius $d_{AB}$ centered at a point of $A$, while a neighborhood of that center is missing. The comparison strictly exceeds the sum of the two first moments whenever they are finite and positive.

For a region $A$ use its pure cohyponormal operator $D_A$, mark $j_A$ and analytic eigenvectors $v_A(z)$ as in §3. Set $h_A(z)=(z-D_A)^{-1}j_A$ outside $\bar A$ and $h_A(z)=(\bar z-D_A^*)v_A(z)$ inside $A$. Introduce the exponential
$$
 E_A(z,w)=\exp\!\left(-\int_A
        \frac{dm(\xi)}{(z-\xi)(\bar w-\bar\xi)}\right)
$$
when both points avoid $\partial A$, taking value zero on the interior diagonal. Formula (2) at $s\downarrow0$ gives
$$
 E_A(z,w)=1-h_A(w)^*h_A(z).
$$
This includes the mixed case $z\in A,w\in B$. For that case we get
$$
 E_A(z,w)=(\bar w-\bar z)h_A(w)^*v_A(z),\qquad
 E_B(z,w)=(z-w)v_B(w)^*h_B(z)
$$
from $(w-D_A)h_A(w)=j_A$ and its companion. In particular
$$
 L_\Omega(z,w)=
       -h_A(w)^*v_A(z)\,v_B(w)^*h_B(z)
                    \quad(z\in A,\ w\in B)
$$
by (6) and $E_\Omega=E_A E_B$. On $A\times A$ one has $L_\Omega=L_A E_B$, and conversely on $B\times B$.

Consequently the block diagonal kernel $D=L_A\oplus L_B$ satisfies $D-L_\Omega\succeq0$. An explicit Gram family for the difference is
$$
   z\longmapsto
     \begin{cases}
        v_A(z)\otimes h_B(z), & z\in A,\\
        h_A(z)\otimes v_B(z), & z\in B .
     \end{cases}
 \tag{14}
$$
To quantify the first diagonal block, the operator
$$
 \mathcal Z=D_A\otimes I-I\otimes D_B
$$
is cohyponormal and has spectrum in $\bar A-\bar B$ by the same contour argument as in §6. Hence its norm is at most $d_{AB}$. On each first-block vector in (14) it yields $v_A(z)\otimes j_B$. Thus $(D-L_\Omega)|_{A\times A}\succeq (a_B/d_{AB}^2)L_A$, and similarly for $B$.

With all kernel products pointwise, the Schur product theorem gives
$$
 D^2-L_\Omega^2=(D-L_\Omega)(D+L_\Omega)
            \succeq (D-L_\Omega)D
            \succeq \frac{a_B}{d_{AB}^2}L_A^2
                      \oplus\frac{a_A}{d_{AB}^2}L_B^2 .
$$
Taking norms in the resulting block comparison for $L_\Omega^2$ proves (13). No contact regularity is assumed. The same proof extends to a countable open partition up to a null set. First prove $L_\Omega\preceq\bigoplus_j L_{A_j}$ on finite lists by successive splitting. On each diagonal block of the difference apply the two-set estimate with the union of all the other pieces. This yields the sum of $M_1(F_{A_j})/(1-(a-a_j)/d_j^2)$, where $d_j$ is the maximal separation of piece $j$ from the rest.

## 10. A tangent pair and an exact application to the Mandelbrot indicator

Let $A=D(-r,r)$ and $B=D(q,q)$ be tangent disks, $r,q>0$. Put
$$
 a_0=1/(2r),\qquad b_0=1/(2q),\qquad
 \Lambda=1/r+1/q .
$$
Use on $A$ the coordinate $x=-1/z-a_0$ and on $B$ the coordinate $x=1/z-b_0$. Each maps its disk onto the right half-plane. Define
$$
 g_A(x)=\frac1{rq}\left(\frac{x+a_0}{x+a_0+1/q}\right)^2,
 \qquad
 g_B(x)=\frac1{rq}\left(\frac{x+b_0}{x+b_0+1/r}\right)^2 .
$$
In these coordinates divide the squared kernel by $g_j(x)\overline{g_k(y)}$ on block $(j,k)$. The resulting kernel has both diagonal blocks
$$
        \left(1+\frac{\Lambda}{x+\bar y}\right)^2
         =1+\int_0^\infty e^{-sx}e^{-s\bar y}
                            (2\Lambda+\Lambda^2s)\,ds
$$
and both cross blocks $1$. This follows by substitution in the single-disk formula multiplied by the other disk's exterior exponential, and the cross formula
$$
 L_{A\cup B}(z,w)=1/\big((z-q)(\bar w+r)\big)\qquad(z\in A,w\in B)
$$
from (6). In particular, for a function $p$ the squared norm is finite exactly when the two functions $p(z(x))/g_j(x)$ have the form
$$
                c+\int_0^\infty e^{-sx}f_j(s)\,ds
$$
with the same $c$ on both sides and
$$
      |c|^2+\sum_{j=A,B}\int_0^\infty
                    \frac{|f_j(s)|^2}{2\Lambda+\Lambda^2 s}\,ds<\infty .
$$
The displayed sum is the squared norm. Indeed the kernel is the Gram kernel of these three summands. The evaluation map is injective because the integrals tend to zero on the positive real ray by Cauchy–Schwarz and each $f_j$ is then determined by Fourier uniqueness on any vertical line. This gives the full compatibility condition at a contact in this geometry. In particular the deviations from the common limit are $o((\Re x)^{-1/2})$ as $\Re x\to\infty$, by first cutting the integrals off near $s=0$ and using Cauchy–Schwarz. Along a nontangential approach to the tangency the original values therefore differ from their common limit by $o(\sqrt{|z|})$.

For the indicator $p=1$ the two elementary Laplace inverses give
$$
 \boxed{\displaystyle
 M_1(\mathbf1_{A\cup B})=(rq)^2
 \left[1+\int_0^\infty
   \frac{(2/q+s/q^2)^2e^{-s/r}+(2/r+s/r^2)^2e^{-s/q}}
                       {2\Lambda+\Lambda^2s}\,ds\right].}
 \tag{15}
$$
In particular the two disks $D(-1,1/4)$ and $D(-1/4,1/2)$ are a translated pair of this type inside the Mandelbrot set. The first is the period-two disk. The second lies in the cardioid by the elementary test in Finch 1358 since $m+x-1/4=|z+1/4|^2-1/4$ there, with $m=|z-1/4|^2$. Substitution of $r=1/4$, $q=1/2$ into (15) gives
$$
 M_{\rm pair}=\frac{193}{2304}
         +\frac{E(4/3)+E(2/3)}{324},\qquad
 E(u)=\int_0^\infty\frac{e^{-s}}{s+u}\,ds .
$$
Indeed the two numerators after division by $12+36s$ become $(4/9)(s+5/3)+(16/81)/(s+1/3)$ and $(64/9)(s+2/3)+(16/81)/(s+1/3)$ before their exponentials. This is a first-moment formula involving the exponential integral. It is not a finite area formula in the requested grammar.

For the rest of the Mandelbrot interior discard the two boundary circles, which are null. The pair has normalized area $5/16$, the whole set has $a\ge7/16$ by the main cardioid and period-two disk, and $d_{AB}<3$ for this split by §6. Combining (13) and (15), then Jensen's strict inequality $E(u)>1/(1+u)$, gives the symbolic bounds
$$
 \boxed{\displaystyle
 a^2-\frac{2ae}{9}
     > M_1(\mathbf1_M)
     > \frac{72}{71}\,M_{\rm pair}
     > \frac{72}{71}\left(\frac{193}{2304}+\frac1{315}\right).}
$$
This uses no numerical fitting, finite box list or area approximation.
