# Dyadic determinants of the dynamical Grunsky derivative

Informal argument, December 30, 2026. Put $f(z)=z^2+c$, $P_0=c$, $P_j=f^j(c)$ and $H_j=\partial_c P_j$. Superscript powers of $f$ denote iteration. Use $D_j=(f^j)'(c)$ for the spatial product, including $D_0=1$. For the normalized dynamical inverse $\psi_c(v)\sim v$ and its Faber polynomials use the symmetric convention
$$
 F_i(\psi_c(v))/i=v^i/i+\sum_{j\ge1}\gamma_{ij}(c)v^{-j},\qquad
  \psi_c(v^2)=\psi_c(v)^2+c .
$$
These are Laurent expansions at infinity, valid formally for any $c$. In particular $F_1(z)=z$, $F_{2k}=F_k\circ f$, and $\gamma_{11}=-c/2$.

For $m\ge1$, write $d=2^m$, $D=d/2$, $n=m-1$, $N=d-1$. The finite block
$$
                B=(-2\partial_c\gamma_{ij}(c))_{1\le i,j<d}
$$
satisfies
$$
 \boxed{\displaystyle
  \det B=(-1)^{N(N-1)/2}D^{-N}
               \prod_{j=0}^n H_j^{\,2^{n-j}}.}                      \tag{1}
$$
Writing $a_i=[v^{-i}]\,1/\psi_c(v)$, let $u=(a_i)_{1\le i<d}$ and let $J$ reverse the $N$ entries. Then
$$
       \boxed{\displaystyle BJu=(H_n/D)u,\qquad
              u^tJu=D_n/D .}                                       \tag{2}
$$

In fact with $A=(-(i+j)\gamma_{ij})_{1\le i,j<d}$ we have the full simultaneous formula
$$
 \boxed{\displaystyle
   \det(xI+yJA+zDJB)
         = \prod_{j=0}^n (x+yP_j+zH_j)^{\,2^{n-j}} .}              \tag{3}
$$
Both $JA$ and $JB$ commute and the same statement holds for their transposes. These are polynomial identities even at parameters with multiple critical points. Transpose here does not mean conjugate transpose. The distinction matters for the area.

The pencil (3) recovers all the derivative targets in [TiltLevels](TiltLevels.md) by adding a constant to the diagonal. In the other direction it permits replacing the dynamical matrices before any root pairing by matrices of size $m$. We will keep track of what is lost in this step.

## 1. Three forms

Put
$$
 R=f^m,\qquad W=R'/d,\qquad e_i=F_i'/i,\qquad
     \mathcal L_g(p,q)=[z^{-1}]\,p(z)q(z)g(z)/W(z).
$$
Expand at infinity and take polynomials $p,q$ of degree at most $d-2$. In the monic basis $e_1,\ldots,e_N$,
$$
      \mathcal L_1=J,\qquad \mathcal L_R=A,\qquad
      \mathcal L_{\partial_c R}=D B.                               \tag{4}
$$

For a proof write $\psi=\psi_c$ and
$$
     b_i(v)= e_i(\psi(v))\psi'(v)
            =v^{i-1}-\sum_{k\ge1} k\gamma_{ik}v^{-k-1}.
$$
The symmetry $\gamma_{ij}=\gamma_{ji}$ follows by taking the zero residue of $F_i\,dF_j$ after this substitution. From $R(\psi(v))=\psi(v^d)$ we get
$$
 W(\psi(v))\psi'(v)=v^{d-1}\psi'(v^d).
$$
Substituting $z=\psi(v)$ in the Laurent residue gives
$$
  \mathcal L_g(e_i,e_j)
    =[v^{-1}]\, b_i(v)b_j(v)v^{1-d}\frac{g(\psi(v))}{\psi'(v^d)}.
$$
For $g=1$ the quotient is $1+O(v^{-2d})$, leaving just $\mathbf1_{i+j=d}$. For $g=R$ the quotient is $v^d+O(v^{-d})$, leaving the two cross terms $-i\gamma_{ji}-j\gamma_{ij}$. The errors vanish since $i,j\le d-1$.

For $g=\partial_c R$, differentiate at fixed $v$ to get
$$
   g(\psi(v))=(\partial_c\psi)(v^d)-dW(\psi(v))(\partial_c\psi)(v).
$$
The first term is $O(v^{-d})$. Hence the residue equals
$$
    -d[v^{-1}]\, b_j(v)e_i(\psi(v))(\partial_c\psi)(v)
           = -d\,\partial_c\gamma_{ij}.
$$
Indeed add $(\partial_c F_i)(\psi(v))/i$ to $e_i(\psi(v))(\partial_c\psi)(v)$. Its product with $b_j$ has zero residue because it comes from a polynomial differential. Now the whole factor is the derivative of $F_i(\psi(v))/i$ with respect to $c$. This proves (4).

## 2. The algebra of the critical points

Work in $\mathcal R=\mathbb C[z]/(W)$. Changing a representative by a multiple of $W$ changes the residue by zero. Thus by (4) the matrices
$$
                  JA,\qquad DJB
$$
are multiplication by $R$ and $\partial_c R$ in the basis $(e_i)$. This already proves commutation. Also
$$
              W(z)=\prod_{l=0}^{m-1} f^l(z).
$$
On $f^l(z)=0$ the two multipliers take values $P_j,H_j$ respectively, with $j=m-1-l$. The derivative of the first $l$ steps drops out by the criticality of zero in the next step. There are $2^l$ roots at that label, counted with multiplicity. The determinant of multiplication is the product of the values over the roots of the monic polynomial $W$, also with multiplicity. For example, on each local algebra modulo $(z-b)^k$ the matrix in powers of $z-b$ is triangular. This proves (3), and setting $x=y=0$ gives (1).

Evaluation at zero in this basis is $u^t$. Indeed logarithmic differentiation in $z$ of the Faber generating function gives
$$
      \frac{1}{\psi(v)-z}=\sum_{i\ge1} e_i(z)v^{-i}.
$$
Thus $u^t$ is a left eigenvector of both multiplication matrices for $(P_n,H_n)$ even at collisions. The polynomial representing $Ju$ equals $W(z)/z$, because its pairing under $\mathcal L_1$ with $p$ is $[z^{-1}]p(z)/z=p(0)$. Its value at zero is $W'(0)=D_n/D$. This proves (2), as well as $AJu=P_nu$.

For any $\tau$ a rank-one change gives
$$
 \det(DJB-\tau Juu^t)
       =(H_n-\tau D_n/D)\prod_{j=0}^{n-1}H_j^{2^{n-j}}.              \tag{5}
$$
For example use the determinant lemma where the inverse exists and extend polynomially. Thus at $D_n\ne0$ changing one entry in the monomial version of the form shifts only the last factor by any desired amount. If $D_n=0$ the right side is independent of $\tau$. A shift of the whole diagonal in (3) has no such restriction.

## 3. One block step

Instead of the point basis, keep the Faber basis and descend a single level. Use subscripts $r$ on $J,A,B,\gamma$ for blocks of size $r-1$ at a power of two $r$. Let $d=2D$ with $D\ge2$ and put
$$
   N_D=\operatorname{diag}(1,\ldots,D-1),\qquad
        E=(I\ \ 0\ \ {-J_D\gamma_D N_D}).
$$
The central column is zero. Then
$$
   \boxed{\displaystyle
    A_d=cJ_d+E^t A_D E,\qquad
    B_d=D^{-1}J_d+E^t B_D E .}                                     \tag{6}
$$

Indeed let $R_D=f^{m-1}$ and $W_D=R_D'/D$. We have $R=R_D^2+c$, $W=R_D W_D$. The remainders modulo $W_D$ of the first $D-1$ basis elements stay unchanged, and $e_D=W_D$. For $1\le k<D$,
$$
       e_{D+k}-F_k W_D=-\sum_{j=1}^{D-1} k\gamma_{kj}\,e_{D-j}.
$$
To prove this multiply by $\psi'(v)$ after composition with $\psi(v)$. Compare all nonnegative Laurent powers, using $\psi'(v^D)=1+O(v^{-2D})$ and $k<D$. They determine each polynomial uniquely. Thus $E$ takes remainders. In (4), subtract the two multiples of the form at 1, cancel $R_D$ from the denominator and use this remainder map on both arguments. This proves (6).

In particular
$$
 E J_d E^t=J_D A_D J_D.
$$
This is also immediate from the displayed block formula for $E$. Write $X_r=J_r A_r$, $Y_r=(r/2)J_r B_r$. Then
$$
       E X_d=(X_D^2+cI)E,\qquad E Y_d=(2X_DY_D+I)E.                  \tag{7}
$$
On $\ker E$ the two operators are $cI,I$. No eigenvector selection is involved in this copy of the quadratic recurrence. The scalar recurrence discards the change of basis given by $E$.

## 4. Derivative after the exterior substitution

Let $c(s)=\Psi(1/s)$ on the punctured disk for the exterior parameter inverse. Put
$$
       T_{ij}(s)=s^{(i+j)/2}\gamma_{ij}(c(s)),\qquad
       \mathscr B=-2s T'(s).
$$
Opposite parities give zero, and the degree bound $\deg\gamma_{ij}\le(i+j)/2$ from [ParameterBands §5](ParameterBands.md) makes $T$ analytic throughout the disk. With $\Delta=\operatorname{diag}(s^{i/2})$ on any local branch,
$$
     \mathscr B=\Delta(A+s c' B)\Delta,\qquad
     J\mathscr B=s^D\Delta^{-1}J(A+s c' B)\Delta .
$$
Therefore by (3)
$$
  \boxed{\displaystyle
    \det(xI-J\mathscr B)=\prod_{j=0}^n(x-\lambda_{j,D})^{D/2^j},
   \qquad \lambda_{j,D}=\frac sD (s^D P_j(c(s)))'.}                 \tag{8}
$$
Primes on composed functions of $s$ denote derivatives in $s$. The determinant extends through zero. The shift by $(i+j)/2$ is forced by the reversal in this computation.

For $dm=dA/\pi$ put $\mathcal D(h)=\int_{\mathbb D}|h'|^2dm$. Use $\omega$ for harmonic measure of $M$ from infinity and set
$$
     M_j=\int |P_j|^2d\omega,\qquad
     E_j=\int_M |H_j|^2dm,\qquad E_0=a=m(M).
$$
For every polynomial $Q$ and integer $l\ge\deg Q$, the signed Green formula of [ParameterBands (8)](ParameterBands.md) yields
$$
  \mathcal D(s^l Q(c(s)))=l\int |Q|^2d\omega-\int_M |Q'|^2dm .        \tag{9}
$$
Integrate the squared eigenvalue moduli in (8) against $dm(s)/|s|^2$ with multiplicities. The result is
$$
   \sum_{j=0}^n 2^{-j}(M_j-E_j/D)
       \longrightarrow \sum_{j\ge0}2^{-j}M_j\le8 .                 \tag{10}
$$
Indeed $M_j\le4$ and $0\le E_j\le 2^j M_j$ by (9). In particular the term $-a/D$ in this trace goes to zero. The integrated squared singular values have a completely different order,
$$
   \boxed{\displaystyle
      \int_{\mathbb D}\|J\mathscr B(s)\|_F^2\frac{dm(s)}{|s|^2}
          =4\sum_{i,j<d}\mathcal D(T_{ij})\sim4\log d .}            \tag{11}
$$
Here $\|\cdot\|_F$ is the Frobenius norm. By unitary triangularization the difference between the left side of (11) and the finite sum in (10) is nonnegative. The entire leading term comes from the strictly triangular part.

## 5. Proof of (11)

Write $S_{ij}=\sqrt{ij}\,\gamma_{ij}$. By (9) and symmetry,
$$
   \sum_{i,j<d}\mathcal D(T_{ij})
     =\sum_{i<d}\frac1i\sum_{j<d}\int |S_{ij}|^2 d\omega
                  -\sum_{i,j<d}\int_M|\partial_c\gamma_{ij}|^2 dm .   \tag{12}
$$
We show the two terms are $\log d+o(\log d)$ and $o(\log d)$ respectively.

For the first, the row sums of squared moduli are one almost everywhere under $\omega$. We claim
$$
      \lim_{R\to\infty}\sup_{i\ge1}
          \sum_{j>Ri}\int |S_{ij}|^2d\omega=0 .                     \tag{13}
$$
Indeed by [OppositeShifts §§7–8](OppositeShifts.md) and [LandingRegular](LandingRegular.md) the map
$$
      x\longmapsto (U_b(x;\cdot))_b
$$
is norm continuous from $[1,2]$ to $\ell^2(\Lambda;L^2(d\omega))$, $\Lambda=\mathbb Z[1/2]$, using dominated convergence. Its images have norm one. At $x=i/L$ for a power of two $L\le i<2L$, the entire row is there at $b=(i+j)/L$. Compactness makes the tails outside finite sets of $b$ uniformly small, giving (13). In the first term of (12) use (13) up to $i<d/R$, then the trivial bound on the remaining harmonic sum of size $O(1+\log R)$. This proves the first estimate.

For the second term we always have
$$
     \int_M |\partial_c\gamma_{ij}|^2 dm
          \le\frac{i+j}{2ij}\int|S_{ij}|^2d\omega
$$
by (9). The part with $j>Ri$ or $i>Rj$ thus contributes arbitrarily little relative to $\log d$ for $R$ large, by (13) and symmetry. It suffices for fixed $\eta>0$ to show
$$
        \sum_{\eta L\le i,j\le 2L}
               \int_M |\partial_c\gamma_{ij}|^2dm=o_\eta(1)          \tag{14}
$$
as $L$ runs through powers of two. Indeed one can then sum over dyadic shells of the larger index.

On this square, the contribution with $(i+j)/L$ outside a fixed large finite set is uniformly small by the same compactness on $[\eta,2]$, since the prefactor is $O_\eta(1/L)$ and there are at most $2L$ rows. For fixed $b=(i+j)/L$ there are at most $2L$ entries. Their $S_{ij}$ are approximable in $L^2(d\omega)$ to any fixed accuracy $\epsilon$ by a finite list of fixed polynomials. Use continuity of $U_b$ on the portion of the line in question and take nearby dyadic samples. For large $L$ every difference from its approximant has degree at most $2L$, so its derivative has squared integral at most $2L\epsilon^2$ by (9). The finite list contributes bounded derivative norms. Dividing by $ij$ and summing on this line gives a limiting upper bound $O_\eta(\epsilon^2)$. This proves (14), hence (11).

Even for a finite diagonal contribution one cannot use the leading term of (12). The subseries in its second term at $i=j=2^k$ alone gives
$$
   \sum_{k=0}^{m-1} 4^{-k} a/4=(1-4^{-m})a/3,
$$
since $S_{2^k,2^k}=-c/2$. The remaining terms are nonnegative, and already $\gamma_{13}=-c(c+2)/8$ gives another physical moment.

## 6. The parameter block and its first correction

Now use the parameter map $\Psi(v)=v+\sum_{k\ge0} b_k v^{-k}$, with $b_{-1}=1$ and $b_k=0$ for $k<-1$. Write $\Gamma_{ij}$ for the parameter Grunsky coefficients in the same unnormalized convention, and use the following matrices of size $N=d-1$:
$$
 \begin{aligned}
      Z_d&=(b_{j-i})_{i,j},\qquad L_d=\operatorname{diag}(1,\ldots,d-1),\\
      A_d^M&=(-(i+j)\Gamma_{ij})_{i,j},\qquad X_d^M=J_d A_d^M,\qquad
      B_0=\mathbf e_1\mathbf e_{N}^t .
 \end{aligned}
$$
Here $\mathbf e_i$ is a coordinate vector. In this section write $P_m(z)$ for the **parameter** polynomial of degree $d=2^m$ with $P_0(z)=z$, $P_{m+1}(z)=P_m(z)^2+z$. Then
$$
                   X_d^M=P_m(Z_d).                                  \tag{15}
$$
Thus its eigenvalues are the critical values of the parameter polynomial, counting multiplicities of the critical points.

For $d=2D\ge4$ set
$$
        E_M=(I\ \ 0\ \ {-J_D\Gamma_D L_D})
$$
with $\Gamma_D$ the block of indices $<D$. We get
$$
 \boxed{\displaystyle
 X_d^M=Z_d+J_d E_M^t A_D^M E_M
               -\frac{[L_d,Z_d]}d+\frac{d-1}{d^2}B_0 .}             \tag{16}
$$
Write
$$
          Q_d=X_d^M-Z_d-J_d E_M^t A_D^M E_M .
$$
Then
$$
       \boxed{\displaystyle
       \|Q_d\|_F\longrightarrow0,\qquad
       -\operatorname{Tr}(Q_d Z_d^*)\longrightarrow a .}            \tag{17}
$$
Thus the exact area lies in a term that disappears even in the unnormalized Frobenius norm. The testing matrix has growing norm.

### 6.1. Residues in the parameter quotient

For every power of two $d\ge2$, [ParameterBands §5](ParameterBands.md) gives
$$
    P_m(\Psi(v))=v^d-\tfrac12 v^{1-d}+O(v^{-d}),\qquad
                   F_d^M=P_m .
$$
The expansion with the second term also holds for $d=1$, since $b_0=-1/2$. Take $e_i=(F_i^M)'/i$. By the generating identity $1/(\Psi(v)-z)=\sum_{i\ge1}e_i(z)v^{-i}$, multiplication by $z$ modulo $W_d=P_m'/d=e_d$ has matrix $Z_d$ in this basis, as in [Balance §1](Balance.md).

The proof of (4) with $P_m,W_d,\Psi$ gives the same first two forms $J_d,A_d^M$. Indeed
$$
   W_d(\Psi(v))\Psi'(v)=v^{d-1}
               (1+\tfrac{d-1}{2d}v^{1-2d}+O(v^{-2d})).
$$
In the second form the quotient after taking out $v^{1-d}$ is $v^d+O(v^{1-d})$. Even the largest remaining error after multiplication by the two basis differentials and $v^{1-d}$ is $O(v^{-2})$. Multiplication by $P_m$ is therefore $X_d^M$, proving (15).

In the descent from $d$ to $D$, the same comparison of nonnegative Laurent powers as in §3 gives the remainder matrix $E_M$ modulo $W_D$. Here the error in $W_D(\Psi(v))\Psi'(v)$ starts at $v^{-D}$, so multiplication by $F_k^M(\Psi(v))$ for $k<D$ creates no additional nonnegative powers.

### 6.2. The two corrections

Write $R=P_{m-1}$, $W=W_D$. Then
$$
       W_d=R W+1/d,\qquad
       \frac{P_m-z}{W_d}
           =\frac{R}{W}-\frac1{dW^2}
                  +\frac1{d^2 R W^3}+O(z^{-(3d-4)}).
$$
The bound follows from the next term $1/(R^2W^4)$ in the expansion at infinity. After multiplication by $e_i e_j$ the error contributes no residue. The first term gives $E_M^t A_D^M E_M$ and the third contributes just $1/d^2$ at $(N,N)$ by degrees and monicity.

For the second term take the residue of $e_i e_j/W^2$ by $z=\Psi(v)$. In each differential $e_i(\Psi(v))\Psi'(v)$ only $v^{i-1}$ contributes by degree. The desired residue is
$$
 [v^{-1}]\,v^{i+j-d}\Psi'(v)\left(
                  1-\frac{D-1}{D}v^{1-d}+O(v^{-d})\right).
$$
The part from 1 is $-(i+j-d)b_{i+j-d}$, and the correction is $-(D-1)/D$ at $(N,N)$ only. Left multiplication by $J_d$ changes the first part to $[L_d,Z_d]$. Combining with the preceding paragraph gives (16), since $(D-1)/(Dd)+1/d^2=(d-1)/d^2$.

Finally,
$$
 \begin{aligned}
 \frac1{d^2}\|[L_d,Z_d]\|_F^2
     &=\frac{N-1}{d^2}
         +\frac1{d^2}\sum_{k=1}^{N-1}(N-k) k^2|b_k|^2\to0,\\
 \frac1d\operatorname{Tr}([L_d,Z_d]Z_d^*)
     &=\frac{N-1}d-\frac1d\sum_{k=1}^{N-1}(N-k)k|b_k|^2\to a .
 \end{aligned}
$$
Both limits use dominated convergence with $\sum k|b_k|^2=1-a$. The corner in (16) contributes $O(1/d)$ or less in each test of (17). This proves (17). The last calculation uses the area theorem itself. An independent evaluation would need to use additional information from the recursion in (16).
