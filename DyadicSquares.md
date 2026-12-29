# Finite residues for infinite sums of Laurent products

Informal argument, December 29, 2026. Let $M$ be the Mandelbrot set and $\Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n}$ the normalized inverse exterior map with $b_0=-1/2$. Put $\Phi=\Psi^{-1}$, $T=\Phi/\Phi'$, $J=w\Psi'=T\circ\Psi$, $dm=dA/\pi$ and $a=m(M)$. The [area theorem](AtOne.md) gives $a=1-\sum_{n\ge1} n b_n^2$.

Here is an exact evaluation of related infinite sums. For every integer $q\ge1$ and every polynomial $p$ with rational coefficients,
$$
       \Lambda_q(p)=\sum_{r\ge0}
          \frac{[w^{-q2^r}]J(w)^2 p(\Psi(w))}{q2^r}
                     \ \in\mathbb Q.                                \tag{1}
$$
The proof gives one residue and an explicit cutoff. For example,
$$
        \Lambda_1(1)=1,\qquad \Lambda_3(1)=-35/192 .
$$
The original sums do not need truncation estimates. The same computation covers every pair of Faber rows in §5, and rational functions with poles in attracting components in §6. The proof uses the actual critical recurrence and the zero area of the exceptional set. It does not assume any value for $a$.

These products group frequencies by **sum**. The area pairs each frequency with itself. Section 6 tests a way to extract area through the pole formula and identifies the term still missing. [The rescaling argument](PhaseSplit.md) examines whether a bounded combination of the rational sums can supply the right coefficients on just the first row.

## 1. The finite calculation

Let $f_c(z)=z^2+c$, $P_0(c)=c$ and $P_{r+1}=P_r^2+c$. For Laurent series at infinity write $[\,]_+$ for the polynomial part including constants, $[\,]_-$ for the proper part, and $\operatorname{res}$ for the coefficient of $c^{-1}$, using a positively oriented large circle. Let $\phi_c$ be the normalized dynamical Böttcher germ, $\phi_c(f_c)=\phi_c^2$. Thus $\phi_c(c)=\Phi(c)$ and $\phi_c(P_r)=\Phi^{2^r}$ as Laurent germs. Define
$$
 \rho_c(z)=\frac{\phi_c'(z)}{\phi_c(z)},\qquad
 G_q(z,c)=\left[\frac{z\phi_c(z)^{q+1}}{\phi_c'(z)}\right]_{+,z}.
$$
Here the primes are phase derivatives. With $d=2^r$ form the following germ coefficientwise,
$$
 \mathcal E_q(c)=\frac2q G_q(0,c)\rho_c(c)
   +\sum_{r\ge0}
     \frac{G_q(P_r,c)\rho_c(P_r)/P_r-\Phi(c)^{qd}}{qd}.
$$
If $\deg p=m$, the result is
$$
    \boxed{\displaystyle
        \Lambda_q(p)=-\operatorname{res}\,T(c)p(c)\mathcal E_q(c).} \tag{2}
$$
For odd $q$, $G_q(0,c)=0$ and only $d\le(q+2m+7)/6$ contribute. For even $q$ keep the initial term and use $d\le(q+2m+8)/8$. In particular both constant examples above use only $d=1$ on the right.

Let $B(y)=z^{-1}\phi_c(z)$ and $R(y)=z\rho_c(z)$ with $y=z^{-2}$. Then
$$
 B(y)^2=(1+cy) B(y^2/(1+cy)^2),\qquad
 R=1-2y B'/B,\qquad a_\ell(c)=[y^\ell]B^q/R .
$$
The derivatives here are in $y$, and all three series have polynomial coefficients of degree at most the index by the displayed triangular recurrence. The deleted phase tail starts at $\ell_*=\lfloor(q+2)/2\rfloor+1$. Consequently
$$
 \frac{G_q(z,c)\rho_c(z)}{z}-\phi_c(z)^q
 =-\sum_{k\ge\ell_*} z^{q-2k}
       \sum_{\ell=\ell_*}^k a_\ell(c)[y^{k-\ell}]R(y).
$$
An individual term after substituting $z=P_r$ has degree at infinity at most $qd-(2d-1)k$. Its largest possible order is $(q+3)/2-3d$ for odd $q$, $(q+4)/2-4d$ for even $q$. Since $Tp$ has order $m+1$, this proves both cutoffs. For each retained $d$ one needs only $k\le(qd+m+2)/(2d-1)$. No long Laurent expansions of $\Phi^{qd}$ are needed in (2).

## 2. A single velocity on all attracting components

Let $H$ be the union of the attracting components and $\mu$ the equilibrium measure of $M$. For a polynomial $G(z,c)$ let $U_G(c)$ be the parameter velocity that preserves the multiplier of the attracting cycle under the perturbation $f_c+tG(\cdot,c)$ at $t=0$. This is well defined and holomorphic in each component by the multiplier charts and the regularity of the cycle equations there.

Use the phase coboundary
$$
 \delta V(z,c)=V(f_c(z),c)-2z V(z,c).
$$
It is the derivative at zero of conjugation by $z\mapsto z+tV(z,c)$ on a bounded phase neighborhood, hence $U_{\delta V}=0$. Differentiating the regular cycle and multiplier equations shows that $U$ is linear over $\mathbb C[c]$, with $U_{A(c)}=-A(c)$.

To obtain uniform regularity, write $G=E(z^2,c)+z O(z^2,c)$. Taking $V=-O(z^2,c)/2$, one gets
$$
 G-\delta V=Q(z^2,c),\qquad Q(v,c)=E(v,c)+O((v+c)^2,c)/2.
$$
In particular the odd perturbations cause no new obstruction to the even-map atlas. Choose $\epsilon>0$ with $\epsilon\max_{|c|,|v|\le128}|Q(v,c)|\le1/8$. The family $\widetilde T(e,c,v)=v+c+\epsilon eQ(v,c)$ satisfies [Deformation](MandelbrotArea/PerturbFamily.lean) on the closed unit disk. This is a jointly analytic polynomial, agrees with the quadratic map at $e=0$, and differs by at most $1/8$ on the specified closed bidisk. See [the quartic verification](MandelbrotArea/SurgeryAtlasLaw.lean). Use [Deformation.atlas](MandelbrotArea/PerturbLabels.lean) with [local analyticity](MandelbrotArea/PerturbMotion.lean) and the [motion](MandelbrotArea/SurgeryAtlasBase.lean) on $H$. Divide the velocity by $\epsilon$. This realizes $U_G$ on all charts, and the $L^2$ bound on $U_G'$ follows from disjointness and the moving area theorem as in [Periodic](Periodic.md#integrating-the-quartic-response-up-to-the-boundary).

Adjoin $\infty$ as a fixed point and extend the motion to the sphere by the [holomorphic motion extension theorem](https://www.ma.imperial.ac.uk/~dcheragh/Teaching/2014-S-DS-TCC/DS-TCC.pdf#page=40). The velocity is continuous and locally $W^{1,2}$ on the plane with bounded $\bar\partial$, after irrelevant affine normalization. For example, on each compact set apply the time Cauchy formula to the extended maps. Their spatial derivatives have locally uniform $L^2$ bounds on compact time disks by quasiconformality and area change. The Beltrami coefficients vanish initially and depend holomorphically on time in the unit ball. Differentiation at zero gives bounded $\bar\partial U_G$. In particular $U_G$ is locally log-Lipschitz, by subtracting the Cauchy transform of a compactly supported cutoff of $\bar\partial U_G$ and estimating differences with the Cauchy kernel. The restriction to $M=\overline H$ is canonical. This follows from [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) for the interior and equidistribution of centers with full harmonic support for the boundary.

For the polynomial $G$ define
$$
 \mathcal L(U_G)(c)=\int\frac{U_G(c)-U_G(b)}{c-b}\,d\mu(b).
$$
The integral defines a continuous function on the plane. In fact the absolute kernel is $O(1+\log^-|c-b|)$ on bounded sets, and the tails of the latter have uniformly small integrals by continuity of the equilibrium potential and monotone convergence of its continuous truncations on compact sets.

Write $Z_q=-2U_{G_q}/q$ and $\mathcal C_q(c)=\int Z_q(b)/(c-b)\,d\mu(b)$ on the exterior. There
$$
             Z_q=T\big(\mathcal L(Z_q)+\mathcal C_q\big),             \tag{3}
$$
since the Cauchy transform of $\mu$ is $\Phi'/\Phi$. We will calculate both summands as angular traces.

## 3. Critical orbits and the endpoint term

Let $F_j=[\Phi^j]_+$ be the parameter Faber polynomial. For every fixed $l>0$ and sufficiently large $d=2^r$ we have
$$
       \Phi^{ld}-F_{ld}=O(c^{(l+1)/2-d}),\qquad
             \sup_M|F_{ld}|\le C_l .                               \tag{4}
$$
Indeed put $F_l^c(z)=[\phi_c(z)^l]_{+,z}$. In the discarded series a term with exponent $-j<0$ has polynomial coefficient of degree at most $(l+j)/2$ by §1. Substitution of $P_r$ proves the gap and $F_{ld}=F_l^c(P_r)$ for large $d$. Now use boundedness of the critical orbit on $M$. See also [the Faber cancellation](LogReturns.md#2-cancellation-of-the-infinite-faber-sums).

At fixed $c$ let $\dot P_h$ be the derivative under the perturbation $G_q$ of the critical value followed by $h$ more iterates. The continued critical point has derivative $-G_{q,z}(0,c)/2$. Thus
$$
 \dot P_0=G_q(0,c),\qquad
 \dot P_{r+1}=2P_r\dot P_r+G_q(P_r,c).
$$
Write $D=2^h$ and
$$
 R_h=\frac{2}{q}\frac{\dot P_h+G_{q,z}(0,c)/2}{D P_h},\qquad
 Y_h=\frac{2}{q}\frac{\dot P_h\,\rho_c(P_h)}D,\qquad
 S_h=\sum_{r<h}\frac{\Phi^{qd}}{qd}.
$$
By $P_r\rho_c(P_{r+1})=\rho_c(P_r)$,
$$
 Y_h-S_h=\frac2qG_q(0,c)\rho_c(c)+
    \sum_{r<h}\frac{G_q(P_r,c)\rho_c(P_r)/P_r-\Phi^{qd}}{qd}.
$$
So $Y_h-S_h$ tends to $\mathcal E_q$ coefficientwise, with eventual equality of the whole polynomial part.

Each root $b$ of $P_h$ is simple by reduction modulo two and is a center. Continuing the zero multiplier closes the orbit at the continued critical point, even if the period properly divides $h+1$. Differentiating shows $\operatorname{Res}_{b} R_h=Z_q(b)/D$. By [center equidistribution](CenterMeans.md#2-direct-comparison-with-any-exterior-circle), $[R_h]_-\to\mathcal C_q$ coefficientwise. Here the lower periods have vanishing proportion. For $c\in H$ away from centers,
$$
 \frac1D\sum_{P_h(b)=0}\frac{Z_q(c)-Z_q(b)}{c-b}
           = Z_q(c)\frac{P_h'(c)}{D P_h(c)}-R_h(c)+[R_h]_+(c).
$$
The left tends to $\mathcal L(Z_q)(c)$ since a neighborhood of $c$ contains no centers. Both $P_h'$ and $\dot P_h$ stay bounded by contraction of the return near the limiting cycle and $P_h$ stays away from zero for large $h$. Thus $[R_h]_+\to\mathcal L(Z_q)$ there.

The two endpoint estimates needed to transfer these assertions to $Y_h$ are
$$
       [R_h-Y_h]_-\to0\ \text{coefficientwise},\qquad
       [R_h-Y_h]_+\to0\ \text{uniformly on }M.
$$
Indeed $R_h-Y_h$ is
$$
     Y_h\sum_{\ell\ge1}e_\ell(c)\Phi^{-2\ell D}
                    +\frac{G_{q,z}(0,c)}{qDP_h},\qquad
     \deg e_\ell\le\ell,
$$
by expanding $1/(z\rho_c(z))$ in $1/\phi_c(z)$ at $z=P_h$. The degree bound follows from §1 by formal inversion since the leading term is one and a coefficient at index $\ell$ uses products of total index $\ell$. The isolated fraction has order tending to $-\infty$.

The series acts on $Y_h$ whose order is at most $qD/2+O_q(1)$. Large $\ell$ are negligible, as are the bounded-order terms of $Y_h$. For the remaining finitely many $\ell$ and positive powers $\Phi^{qd}$, split at $qd<\ell D$. Those below it lose order at least $\ell D$. Above it $d\ge D/q$, and $qd-2\ell D=ld$ with a bounded integer $l$. If $l<0$, the order tends to minus infinity. If $l=0$, the term is a polynomial. For $l>0$ the proper part starts at order at most $(l+1)/2-d+\ell$, tending to minus infinity. By (4) its polynomial part is $e_\ell F_{ld}$ with weight $1/(qd)$, uniformly $O_q(1/D)$ on $M$. The equality case has the same bound. Only boundedly many such dyadic $d$ are present.

Consequently
$$
 \begin{aligned}
 \mathcal C_q&=[\mathcal E_q]_-+
             \sum_d\frac{\Phi^{qd}-F_{qd}}{qd},\\
 \mathcal L(Z_q)&=[\mathcal E_q]_++
             \sum_d\frac{F_{qd}}{qd}\quad\text{on }M .
 \end{aligned}                                                       \tag{5}
$$
The first series is locally finite in Laurent coefficients by (4). The second converges uniformly on $M$ by the same estimate, so continuity extends it from the noncentral attracting parameters.

## 4. Passing to the trace and summing the square

Both $Z_q$ and $\mathcal L(Z_q)$ are continuous and locally $W^{1,2}$. For the second assertion use
$$
    \bar\partial\mathcal L(Z_q)(c)=
          \bar\partial Z_q(c)\int\frac{d\mu(b)}{c-b}.
$$
A cutoff at radius $s$ in the divided difference has error $O(s(1+|\log s|))$ for each $b$ by the log-Lipschitz estimate, so there is no point mass. The kernel $1/|c-b|$ is locally integrable in $c$ uniformly for bounded $b$. The transform is zero in the interior and $\Phi'/\Phi$ on the exterior, locally in $L^2$ by change of variables, and the boundary has area zero. Cut off on bounded disks and use equality of the two derivative norms to obtain the assertion. Composing with $\Psi$ preserves the Dirichlet integral on a round exterior collar. Translating in log coordinates after Sobolev extension and then taking the trace gives strong $H^{1/2}$ convergence on circles tending to the boundary. Continuity gives the correct radial values almost everywhere. We do not need continuity of $\Psi$ on the entire circle.

Let $W_q(w)=\sum_d w^{qd}/(qd)$ on the disk. By (5) the sum of the traces of $\mathcal L(Z_q)$ and $\mathcal C_q$, after composition with $\Psi$, has the same coefficients as
$$
                   W_q+\mathcal E_q(\Psi).
$$
Indeed the proper Faber tails cancel. For $\mathcal C_q$ only Laurent coefficients from the exterior are being used. Each coefficient there is a finite calculation by (4). For $\mathcal L(Z_q)$ use the uniform series on $M$. Substituting into (3) gives modewise
$$
             Z_q\circ\Psi= J W_q+ J \mathcal E_q(\Psi).              \tag{6}
$$
The second product has bounded upper degree, so each convolution is finite. For the first passage to the limit, $J$ converges strongly in $H^{-1/2}$ since it is an angular derivative of $\Psi$, and it pairs with the strongly converging $H^{1/2}$ trace of $\mathcal L(Z_q)$ times a fixed mode. The product with $\mathcal C_q$ has only finitely many terms at any fixed mode. These observations justify (6) without asserting an integrable pointwise square of $J$.

For the next pairing we need strong convergence in a stronger norm for the positive modes of $J W_q$. The matrix
$$
 K_q(n,m)=\frac{\sqrt{nm}}{n+m}
          \mathbf1_{\{n+m=q2^r\text{ for some }r\ge0\}},\qquad n,m>0
$$
has bounded row and column sums. In row $n$ sum the bounds $\sqrt{n/(q2^r)}$ for $q2^r>n$. For each $n>0$, the sum of absolute contributions to $\sqrt n [w^n]J W_q$ is bounded by
$$
 \sqrt n\sum_{r\ge0}\frac{\mathbf1_{n=q2^r+1}}{q2^r}
                +(K_q y)_n,\qquad y_m=\sqrt m\,|b_m|.
$$
This majorant is in $\ell^2$ by the Schur test and the area theorem. Dominated convergence gives strong convergence in $\dot H^{1/2}$ on the positive modes. Each fixed nonpositive coefficient converges absolutely by Cauchy–Schwarz.

Take the constant coefficient of (6) multiplied by $Jp(\Psi)$. This test has finite upper degree and belongs to $H^{-1/2}$ as the angular derivative divided by $i$ of a polynomial primitive of $p$ composed with $\Psi$. The majorant above gives absolute summability of the paired terms for $W_q$, with value (1). The remaining product gives $\operatorname{res}\,T p\mathcal E_q$ by changing variables in a Laurent coefficient. On the left we obtain
$$
  \lim_{R\downarrow1}\frac{1}{2\pi i}
               \oint_{\Psi(|w|=R)}p(c) Z_q(c)\,dc=0
$$
by Stokes. Indeed $\bar\partial Z_q$ is bounded and vanishes on $H$, which has full area in $M$ by the [joint exceptional-set theorem](swarm/exceptional/ZeroExceptional.lean). The part of the enclosed region outside $M$ has area tending to zero. This proves (2). For instance the $d=1$ term gives $\mathcal E_1=-3/(8c)-13/(16c^2)+O(c^{-3})$. Since $T=c+1/2+O(c^{-1})$, the residue gives $\Lambda_1(1)=1$.

## 5. Mixed Faber rows

Define the real symmetric Grunsky coefficients by $F_i(\Psi(w))=w^i+i\sum_{n>0}\beta_{in}w^{-n}$. Write $p_i=F_i'/i$ and $z_i(n)=(n+i)\beta_{in}/\sqrt n$. Each $z_i$ belongs to $\ell^2$ by the area theorem for $F_i$, and
$$
  F_i(\Psi)-Jp_i(\Psi)=\sum_{n>0}\sqrt n\, z_i(n)w^{-n}.
$$
Multiply two of these identities and sum their coefficients at $-qd$ with weights $1/(qd)$. The Schur bound justifies absolute summation, giving
$$
 \boxed{\begin{aligned}
 \langle z_i,K_q z_j\rangle
  ={}&-\operatorname{res}\,T p_i p_j \mathcal E_q\\
   &-\sum_{d\le i+j+(q+1)/2}
     \frac{\operatorname{res}\,\Phi^{qd}
       \left(p_i F_j+p_j F_i+(F_i F_j)'/(qd)\right)}{qd}.
 \end{aligned}}                                                     \tag{7}
$$
Here and throughout $d$ ranges over powers of two. Indeed $[w^{-Q}]Jp(\Psi)=\operatorname{res}\,\Phi^Q p$ and $[w^{-Q}]p(\Psi)=-\operatorname{res}\,\Phi^Q p'/Q$ by differentiation. The last sum stops by (4) since the multiplier has degree at most $i+j-1$. The first term stops by §1.

For $q=1,3$ respectively, (7) for $1\le i,j\le3$ gives
$$
 \begin{pmatrix}
  3/8&-15/32&15/64\\
  -15/32&1/2&-65/256\\
  15/64&-65/256&183/512
 \end{pmatrix},\qquad
 \begin{pmatrix}
  -25/96&121/384&-1/96\\
  121/384&-3/32&19/3072\\
  -1/96&19/3072&-223/6144
 \end{pmatrix}.
$$

The first row uses $z_1(n)=(n+1)b_n/\sqrt n$. Thus two sums of actual Laurent products have the values $3/8$ and $-25/96$. To recover $1-a$ from the same input one needs the quadratic value with the diagonal $H_n=(n/(n+1))^2$.

## 6. What changes when there are poles

The collapsed identity extends to any rational $p$ whose finite poles lie strictly inside attracting charts. It acquires precisely the ordinary residues at those poles,
$$
 \boxed{\displaystyle \Lambda_q(p)=
    \sum_b\operatorname{Res}_{c=b} p(c)Z_q(c)
                      -\operatorname{res}\,T p\mathcal E_q.}         \tag{8}
$$
In (6) the test $J p(\Psi)$ still has bounded upper degree and belongs to $H^{-1/2}$. For a simple pole $b$ use the angular derivative divided by $i$ of $\log((\Psi(w)-b)/w)$ plus the constant one. This primitive has finite Dirichlet integral on a collar because $b$ has positive distance from the exterior. Higher poles have ordinary rational primitives with the same property. The contour integral of $pZ_q$ is computed by removing small circles around the poles before applying Stokes, which proves (8). This gives algebraic answers for algebraic rational functions with algebraic poles in attracting charts, using the differentiated cycle and multiplier equations for the jets.

Set $A_q=[T\mathcal E_q]_+$. Then for every attracting $b$,
$$
        \Lambda_q((c-b)^{-2})= Z_q'(b)-A_q'(b).
$$
The left side is $\sum_d Q_{qd}(b)$ with
$$
      Q_N(b)=\frac1N[T\Phi^N]_+'(b)
       =\frac1N\sum_{k=1}^{N+1} V_{N+1-k} F_k'(b),
             \qquad V_j=[w^{-j}]\Psi'(w).
$$
The first equality with the pole test follows by changing variables and the Cauchy formula, and the Faber expansion by substituting $T(\Psi)=J$. The map $e_k\mapsto F_k'/\sqrt k$ is a contraction from $\ell^2$ to $L^2(M,dm)$ by [Green's formula](AtOne.md). Since $V_0=1$, $V_1=0$ and $V_{m+1}=-m b_m$, the sum of absolute input coefficients at each $k$ has the same $\ell^2$ majorant as in §4. Thus this series converges unconditionally in $L^2(M,dm)$, and the integrated scalar series converges absolutely.

For $q=1$ the polynomial $A_1$ is constant. But $A_3=-5c/48+\mathrm{constant}$, so
$$
         \boxed{\displaystyle
          \frac5{48}a=\sum_d\int_M Q_{3d}\,dm-\int_M Z_3'\,dm.}      \tag{9}
$$
The two quantities on the right still require independent evaluation. Dropping the residues of the physical poles would lose the entire last term.

## 7. Exact checks

The [checker](check_dyadic_squares.py) uses only rational arithmetic and the standard Python library. It checks the two constant tests and the two matrices by the short residue computation. Separately it differentiates the critical recurrence directly for $1\le q\le11$ and compares the proper coefficients through $c^{-6}$ at two consecutive dyadic degrees with (5). The endpoint matters. For $q=9$, at $D=32$ the coefficient at $c^{-6}$ differs by $1/144$ from its stabilized value, while $D=64$ and $128$ agree.

As a further control, deleting the first term of a chain requires
$$
           \Lambda_q(c^j)-\Lambda_{2q}(c^j)
                        =\operatorname{res}\,T c^j\Phi^q/q .
$$
All $1\le q\le9$, $0\le j\le6$ pass. These checks test the arithmetic. Convergence of the infinite sums uses the argument above.
