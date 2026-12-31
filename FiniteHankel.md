# From the exterior coefficients to all the component Hankel matrices

Informal proof for review, December 31, 2026. We construct a finite rational matrix $L_d$ using only the first $2d-2$ coefficients of the exterior map after its leading term and constant. Its limiting singular values, **with multiplicities and with convergence in square sum**, are those of the following direct sum over attracting components.
$$
 \mathcal H=\bigoplus_U (g_{U,i+j+1})_{i,j\ge0},
 \qquad g_U(t)=\sum_{j\ge0}g_{U,j}t^j .                              \tag{1}
$$
Here $g_U$ is the inverse multiplier chart. No components, critical points or multiplier derivatives have to be supplied to the matrix algorithm. The proof recovers the conformal radius at each interior point from the same construction.

Write $a=|M|/\pi$. The [joint Lean theorem](swarm/exceptional/ZeroExceptional.lean) and the change of variables on the charts give
$$
                    \|\mathcal H\|_{\mathrm{HS}}^2
                      =\sum_{U,j\ge1}j|g_{U,j}|^2=a.               \tag{2}
$$
The new argument is informal. It identifies the spectra on the two sides and rules out a missing contribution from the small singular values. It does **not** give a finite evaluation of (2). Section 8 describes why the determinant limit alone cannot do that. Section 9 gives the specific link with the quadratic recursion.

## 1. The finite algorithm

Write $c(w)=\Psi(w)=w+b_0+\sum_{k\ge1} b_k w^{-k}$, $b_{-1}=1$, $b_k=0$ for $k<-1$. The coefficients are real and rational for $M$. Use the **parameter** Grunsky coefficients
$$
 \log\frac{v-w}{\Psi(v)-\Psi(w)}
              =\sum_{k,r\ge1}\Gamma_{kr}v^{-k} w^{-r}.
$$
Compute them by truncation. Use the orthonormal Laurent basis $w^n$ on the unit circle with measure $d\sigma=d\theta/(2\pi)$.

For an integer $d\ge2$, put $I_d=\{-d+1,\ldots,d-1\}$ and form
$$
 C_d=(b_{j-i})_{i,j\in I_d},\qquad
 T_{kr}=-k\Gamma_{kr},\qquad
 K_{kr}=(1-k/d)T_{kr}(1-r/d),\quad 1\le k,r<d.
$$
Use the columns $u_r=w^r+\sum_{k=1}^{d-1}K_{kr}w^{-k}$, $1\le r<d$, to form the matrix $B_d$. With the star denoting conjugate transpose, set
$$
 \boxed{\quad P_d=B_d(B_d^*B_d)^{-1}B_d^*,\qquad
        L_d=(I-P_d)C_d^*P_d .\quad}                                \tag{3}
$$
The identity in the positive rows of $B_d$ ensures invertibility. In particular no extraction of roots is needed for the entries or for the polynomial $\det(I-t L_d^* L_d)$. With lists of singular values extended by zeros and ordered nonincreasingly we will prove
$$
 \sum_{j\ge1}\big(s_j(L_d)-s_j(\mathcal H)\big)^2\longrightarrow0.    \tag{4}
$$

## 2. A polynomial identity and its finite cutoff

Let $N$ be multiplication by the radial boundary value $c$ on the full circle. This is a bounded normal operator. Its symbol belongs to $\partial M$ almost everywhere. In fact radial limits exist almost everywhere by boundedness after removing the pole, and a limit in the open exterior would contradict continuity of the direct map there. Order the negative modes as $-1,-2,\ldots$, followed by zero and the positive modes. In this block notation
$$
  N=\begin{pmatrix}
          Z^t & b & H\\
          e_1^t & b_0 & b^t\\
          0 & e_1 & Z
      \end{pmatrix},
 \qquad Z_{ij}=b_{j-i},\quad H_{ij}=b_{i+j},\quad b=(b_i)_{i\ge1}.
$$
Here $e_j$ is a coordinate vector and $t$ means transpose. The area theorem gives $\sum_{j\ge1}j|b_j|^2=1-a$, so $H$ is Hilbert–Schmidt.

Use the untruncated array $T$ of §1. We only treat it entrywise before cutting it off. There are exact identities
$$
              Z^tT-TZ+H=0,\qquad e_1^t T+b^t=0.                    \tag{5}
$$
Indeed for the parameter Faber polynomials $F_r$ put $q_r=F_r'/r$. Differentiating the Faber expansion gives
$$
   w\Psi'(w) q_r(\Psi(w))=w^r-\sum_{k\ge1} k\Gamma_{kr}w^{-k}.
$$
Multiplication of the left side by $\Psi$ gives a linear combination of the same expressions because the $q_r$ are a monic polynomial basis. The positive modes give the matrix $Z$, and the constant and negative modes give (5). Every entry in (5) uses finite sums. The classical Grunsky inequality gives a contraction $G$ on $\ell^2$ with $G_{kr}=\sqrt{kr}\,\Gamma_{kr}$. Thus $T_{kr}=-\sqrt{k/r}\,G_{kr}$.

Extend $P_d$ to the projection $P$ acting as the identity on modes $\ge d$ and as zero on modes $\le-d$. It is the orthogonal projection onto the graph
$$
      \{(Kx,0,x):x\in\ell^2\},\qquad
      K=A T A,\qquad A_{kk}=\alpha_k=(1-k/d)_+ .
$$
We prove
$$
                    \delta_d:=\|(I-P)NP\|_{\mathrm{HS}}\to0.        \tag{6}
$$
Let $R=(I+K^*K)^{-1/2}$ and $S=(I+KK^*)^{-1/2}$. The map $x\mapsto(KRx,0,Rx)$ is an isometry onto the graph. The orthogonal complement is the constant mode plus the isometric image of $x\mapsto(Sx,0,-K^*Sx)$. In these coordinates the two blocks to estimate are
$$
 (b^t+e_1^t K)R,\qquad S(Z^tK-KZ+H)R .
$$
The first tends to zero by (5) and $b\in\ell^2$. The middle expression of the second is
$$
     [Z^t,A]T A + A T [Z,A]+H-AHA,\qquad [X,Y]=XY-YX .             \tag{7}
$$
The last difference tends to zero in Hilbert–Schmidt norm.

For the commutators put
$$
 D_{ij}=
 \begin{cases}
    b_{i-j}(1-\alpha_i/\alpha_j)&j<d,\\
    0&j\ge d .
 \end{cases}
$$
Then $[Z^t,A]=DA-d^{-1}e_{d-1}e_d^t$ and $[Z,A]=-[Z^t,A]^t$. In (7) the two exceptional terms have norms at most $d^{-1/2}$ and $d^{-1}$ since $\|(TA)_{d,*}\|_2\le\sqrt d$ and $\|(AT)_{*,d}\|_2\le1$. It remains to show
$$
               \|D K R\|_{\mathrm{HS}}+\|S K D^t\|_{\mathrm{HS}}\to0.
$$
Both $K R$ and $S K$ are contractions. On diagonal $i-j=n\ge1$ the squared norm of $D$ is bounded by
$$
             |b_n|^2\sum_{s\ge1}\min(1,n/s)^2\le 2n|b_n|^2 ,
                    \qquad s=d-j.
$$
On diagonal $-1$ use $\sum s^{-2}$ and on diagonal zero the entries vanish. Consequently one can retain just finitely many diagonals and then just $s\le s_0$ with uniformly small error in Hilbert–Schmidt norm. For each fixed $s$ the relevant row of $K R$ and column of $S K$ tend to zero, since
$$
  \|K_{d-s,*}\|_2\le (s/d)\sqrt{d-s},
             \qquad \|K_{*,d-s}\|_2\le(s/d)\sqrt{d/(d-s)} .
$$
This proves (6) with no logarithmic moment assumption on the Laurent coefficients.

## 3. The norm in the other direction

For $Y=(I-P)N^*P$ one has the exact identity
$$
                      \|Y\|_{\mathrm{HS}}^2=a+\delta_d^2 .          \tag{8}
$$
For the projection $P_+$ onto the strictly positive modes the two squared norms are $1$ and $\sum_{k\ge1} k|b_k|^2$, respectively. The difference stays the same under a finite rank change of projection. Indeed the difference of the squared norms is the trace on the range of $P$ of
$$
           (PNP)^*(PNP)-(PNP)(PNP)^*
$$
by normality of $N$. Both off-diagonal blocks are Hilbert–Schmidt for $P_+$ and hence for $P$. Extend the compressions by zero on the complement. Changing from $P_+$ to $P$ adds only commutators involving finite rank terms, all with trace zero. This proves (8).

Compressing $Y$ to $I_d$ gives $L_d$. In fact
$$
                 \|Y-L_d\|_{\mathrm{HS}}\to0                         \tag{9}
$$
after extension by zero. The lowest shift of $N^*$ is $-1$. From modes $\ge d$ the only contribution is therefore from $w^d$ to $w^{d-1}$ followed by $I-P$, of norm at most $\|K_{*,d-1}\|_2$. An output below $I_d$ can only come from $w^{-d+1}$ after projection by $P$, of norm at most $\|K_{d-1,*}\|_2$. Both bounds tend to zero by §2. This gives $\|L_d\|_{\mathrm{HS}}^2\to a$. The following steps identify the individual singular values.

## 4. A missing direction at each interior point

Fix $x$ in an attracting component $U$. Set $\rho=\operatorname{dist}(x,\partial M)>0$. We first show that $P(N-x)|_{\operatorname{ran}P}$ has Fredholm index $-1$.

For $P_+$ the compression is $Z-x$. Identify the strictly positive modes with the standard Hardy space by removing one power of $w$. The symbol factors as
$$
                c(w)-x=w\,h(1/w),\qquad
                h(s)=s(\Psi(1/s)-x).
$$
Both $h$ and $1/h$ are bounded holomorphic on the disk. For the reciprocal use the separation of the exterior from $x$ away from $s=0$, and $h(0)=1$. Thus $Z-x$ is the product of the invertible compression with symbol $h(1/w)$ and the unilateral shift, in this order. The first operator is invertible by taking the adjoint of multiplication by the reflected holomorphic function. The index follows. On adding the identity on the complementary space the change to $P$ is finite rank and preserves this index.

By (6), for vectors $v$ in the range of $P$,
$$
             \|P(N-x)v\|\ge(\rho-\delta_d)\|v\| .
$$
For all sufficiently large $d$ the range of this compression has codimension exactly one. Choose a unit vector $v=v_{d,x}$ in its orthogonal complement **within** the range of $P$. We use inner products linear in the first argument. Write
$$
       R_x=(N-x)^{-1},\qquad
       R_x v=z+t u,\qquad z=P R_x v,\qquad
       t=\|(I-P) R_x v\|,\qquad u\in\ker P,\quad\|u\|=1.
$$
The following identities justify the choice of $u$. Multiplying by $N-x$ and pairing with $v$ gives
$$
           t\langle(N-x)u,v\rangle=1 .
$$
Thus $t$ cannot vanish, $1/\|N-x\|\le t\le1/\rho$, and projecting the same identity into $\ker P$ gives
$$
            \|(I-P)(N-x)u\|\le \delta_d/(\rho t).
$$
The entire other part of $(I-P)R_x P$ is small. On the range of the compression $P(N-x)|_{\operatorname{ran}P}$ use
$$
      (I-P)R_x P(N-x)P=-(I-P)R_x(I-P)NP.
$$
Composing with the inverse on this range shows that
$$
   \left\|(I-P)R_xP-t\,u\langle\,\cdot\,,v\rangle\right\|_{\mathrm{HS}}
                  \le \frac{\delta_d}{\rho(\rho-\delta_d)}.         \tag{10}
$$

For any fixed polynomial $p$ we have
$$
 \begin{aligned}
    \langle p(N)v,v\rangle&\to p(x),&
    \langle p(N)u,u\rangle&\to p(x),\\
               t\langle p(N)u,v\rangle&=p'(x)+o(1).                \tag{11}
 \end{aligned}
$$
For the first two, replace $N$ by $N-(I-P)NP$ in the polynomial at cost $o(1)$ in operator norm. The new operator is upper triangular in the splitting into $\operatorname{ran}P$ and $\ker P$. On the first diagonal block $v$ is an exact adjoint eigenvector with eigenvalue $\bar x$. On the second, $u$ is an approximate eigenvector with eigenvalue $x$. For the last assertion write $p-p(x)=(c-x)q$. Pair $q(N)v=(p(N)-p(x))(z+t u)$ with $v$. The $z$ contribution is $o(1)$ by the first block calculation and $\|z\|\le1/\rho$. This gives $q(x)=p'(x)$ in the limit.

## 5. The conformal radius

Let $g$ be the inverse multiplier map of $U$ precomposed with a disk automorphism so that $g(0)=x$. We use continuity through the unit circle, available for instance from the [multiplier sheets](PeriodTrace.md#2-all-the-weak-multipliers-together). Let $\phi=g^{-1}$ and $r=|g'(0)|$.

Here are the topological details used below. Each $U$ is a component of the interior of $M$. In fact on any interior component meeting $U$, the iterates $f_c^{np}(0)$ for the period $p$ converge locally uniformly to an analytic phase of the cycle by normality and uniqueness on $U$. Its multiplier cannot have modulus greater than one on an open disk. There the converging orbit would eventually hit a repelling periodic point exactly, so some polynomial identity $f_c^{(n+1)p}(0)=f_c^{np}(0)$ would hold on an uncountable set, impossible by degrees. The maximum principle gives modulus less than one throughout the component. Period cannot drop there, by local uniqueness of the attracting fixed point of the $p$-th iterate and persistence of a smaller period if it occurs. This proves the assertion.

In particular $\partial U\subset\partial M$. Fullness of $M$ also shows that $g$ is one-to-one on the closed disk. Otherwise the image of a chord between two different boundary preimages of the same point $b$ is a Jordan curve contained in $U\cup\{b\}$. Its bounded side belongs to the interior of $M$, hence to $U$ since it meets $U$. Its preimage is one of the two open sides of the chord. The corresponding open arc would map to $b$, impossible. Thus $\phi$ extends continuously to $\overline U$. Two different component closures meet in at most one point. Two such points could be joined by arcs in the two open components apart from their endpoints, giving a Jordan curve whose bounded side in the interior of $M$ would meet both.

The two probability measures obtained by pushing $|v|^2d\sigma$ and $|u|^2d\sigma$ forward by $c$ converge weakly to $\mu_x=g_*d\sigma$. Indeed these measures are supported on $\partial M$. Equation (11) gives convergence on holomorphic polynomials, hence on real harmonic polynomials by reality of the measures. By the [Walsh–Lebesgue theorem](https://www.logicpress.ie/aof/preprint/1980towlt.pdf#page=1), these are uniformly dense in the real continuous functions on the boundary of a compact plane set with connected complement. The required values are exactly those of $\mu_x$ by the mean value formula.

We claim that
$$
                \boxed{\displaystyle\lim_{d\to\infty}t=1/r.}       \tag{12}
$$
For every polynomial $p$, $(I-P)p(N)v=o(1)$, so
$$
 \limsup_d t\le
         \left\|(c-x)^{-1}-p(c)\right\|_{L^2(\mu_x)} .
$$
The function $(c-x)^{-1}-1/(g'(0)\phi(c))$ extends across $x$ and is continuous on $\overline U$ and analytic inside. By polynomial approximation on the closed Jordan domain, the right side can approach $1/r$. Conversely, take the last formula of (11) and use
$$
           |p'(x)|\le \liminf_d t\,\|p\|_{L^2(\mu_x)} .
$$
Approximate $\phi$ uniformly on $\overline U$ by polynomials. The derivatives converge at $x$, giving the opposite bound $1/r$. The polynomial approximations here are the Jordan-domain case of Mergelyan's theorem. Equivalently use Walsh–Lebesgue on $\partial U$ for the real part, fixing the imaginary constant at $x$. The mean-square error for the full analytic function in disk coordinates is at most twice that for its real part by Parseval, which also suffices.

In particular (10)–(12) recover the reciprocal conformal radius as a limit of a single singular value. The next argument uses their phase information too.

## 6. The full singular value list

In each component take $x=g_U(0)$ and $g=g_U$. Choose a continuous extension $h$ of $\phi|_{\partial U}$ to $\partial M$, of modulus at most one, and write $h=h(c)$ on the circle. It need not be holomorphic off $\overline U$. Formula (11), polynomial approximation in §5 and weak convergence of the two measures give
$$
        \langle h u,v\rangle\to \frac{r}{g'(0)}=:\eta,\qquad
         |\eta|=1,\qquad \|h u-\eta v\|\to0.                       \tag{13}
$$
Indeed for fixed $p$ the upper limit of the norm of $(p-h)u$ is the $L^2(\mu_x)$ error. Use (11) before letting the approximation error decrease. Since $|h|\to1$ in the two weighted mean squares, we also have $u-\eta\bar h v\to0$ in norm.

For $i,j\ge0$ form the vectors
$$
                    v_i=P h^i v,\qquad
                    u_j=(I-P)\bar h^j u .
$$
Projection changes each by $o(1)$ for fixed indices, by polynomial approximation on the one component and (6), also applied in adjoint form on $\ker P$. Within each list the vectors are asymptotically orthonormal by the two limits of measures. Vectors from different components are asymptotically orthogonal. Their limiting measures are mutually singular by the intersection property in §5 and the absence of atoms. To see the implication, use a continuous cutoff close to one in the first limiting measure and close to zero in the second, then Cauchy–Schwarz for the two parts.

By (13) the matrix entries for this component have limit
$$
   \langle Y v_i,u_j\rangle
      \longrightarrow\bar\eta
             \int \overline{g(\zeta)}\,\zeta^{i+j+1}\,d\sigma(\zeta)
       =\bar\eta\,\overline{g_{U,i+j+1}} .                         \tag{14}
$$
The mixed entries between different components tend to zero by the same cutoff argument and boundedness of $c$.

Take finitely many components and finitely many indices from each. The vectors in each of the two resulting lists can be orthonormalized at cost $o(1)$ by their Gram matrices. Compress $Y$ between these two finite spaces. By (14) its singular values converge to those of the corresponding finite blocks of (1), because conjugation and component phases do not change them. The squared Hilbert–Schmidt norm of the difference between $Y$ and its compression is exactly the difference of the squared norms. By (2), (6) and (8) the limiting difference can be made arbitrarily small by increasing the finite selection. This is the place where the zero exceptional area matters.

For example one can now use the operator norm bound on the change of each singular value to obtain pointwise convergence. Convergence of the squared norms then gives convergence of the full lists in $\ell^2$, by first keeping a fixed finite initial segment. Finally (9) gives (4).

## 7. Finite matrices at an interior point

There is a finite version of (12) with entries polynomial in $x$. The Faber generating identity is
$$
                \frac1{\Psi(w)-x}=\sum_{k\ge1} q_k(x) w^{-k}.
$$
Take the lower shifts by $k$ with these coefficients in the window $I_d$. Call the resulting matrix $J_d(x)$, so its entry at $(i,j)$ is $q_{j-i}(x)$ for $j>i$ and zero otherwise. Then
$$
       \boxed{\displaystyle
       \|(I-P_d)J_d(x)P_d\|_{\mathrm{HS}}^2
              \longrightarrow \frac1{r_U(x)^2}.}                  \tag{15}
$$
Here $r_U(x)$ is the conformal radius at $x$, and all but the first singular value tend to zero together in square sum.

Indeed, $\sum k|q_k(x)|^2<\infty$ by change of variables in the Dirichlet integral, which gives $\int_{\mathbb C\setminus M}|c-x|^{-4}\,dm(c)$ with $dm=dA/\pi$. As in (9) the only discarded terms of $(I-P)R_xP$ are inputs at $\ge d$ crossing below $d$ and outputs at $\le-d$ crossing from above $-d$. For fixed shift $k$ the at most $k$ crossing modes per edge have vanishing contributions by the row and column estimates of §2. For all $k>k_0$ together the two crossing blocks before applying the contractions have squared norms at most $\sum_{k>k_0} k|q_k(x)|^2$ each. The projections commute with the cuts at the edges. Now use (10) and (12).

The limiting scalar in (15) is the diagonal Bergman kernel for $U$ with our area normalization. The corresponding two-point limit, using the Hilbert–Schmidt inner product of the two matrices, is
$$
 \begin{cases}
 \displaystyle\frac{\phi'(x)\overline{\phi'(y)}}
                 {(1-\phi(x)\overline{\phi(y)})^2}&x,y\in U,\\
 0&x,y\text{ in distinct components}.
 \end{cases}                                                       \tag{16}
$$
In this formula $\phi$ can be any fixed disk coordinate of $U$. In the first case the limits on the diagonal determine the holomorphic, antiholomorphic kernel by polarization. For local boundedness on compact interiors use (10) with $\rho$ bounded below and $t\le 1/\rho$, then take the compression. Normal families and uniqueness of the Taylor series in the two variables justify this polarization. For distinct components use (10) with mutual singularity of the limiting measures in §6. In particular the result recovers correlations, in addition to the value at a center.

There is also an exact pairing behind the constant function. Write $J=R_x$, $E=(I-P)J P$. Then
$$
 \langle E,Y\rangle_{\mathrm{HS}}-
     \operatorname{Tr}\big(PJ(I-P)NP\big)=1 .                     \tag{17}
$$
The difference is the trace of $[PJP,PNP]$, since $J$ and $N$ commute. Its trace is unchanged on replacing $P$ by $P_+$. For $P_+$ the second trace is zero, since $J$ has only downward shifts, and the first term equals $q_1(x)=1$. These computations use Hilbert–Schmidt off-diagonal blocks. For $J$ this also follows from $[J,P]=-J[N,P]J$. By (6) and (8) the subtracted trace tends to zero, and the finite compressions therefore satisfy
$$
        \langle (I-P_d) J_d(x) P_d,L_d\rangle_{\mathrm{HS}}\to1.
$$
This explains why the same matrices recover the constant function on every component.

## 8. The determinant and the missing value

In particular we have locally uniform convergence on the entire $t$-plane:
$$
 \det(I-t L_d^* L_d)\longrightarrow
       \mathcal D(t):=\prod_U\det(I-t\mathcal H_U^*\mathcal H_U).
                                                                    \tag{18}
$$
The determinants on the right use the blocks in (1). In fact the lists of squared singular values converge in $\ell^1$ by (4) and Cauchy–Schwarz. Telescoping products on $|t|\le R$ gives an error bounded by $R$ times that $\ell^1$ difference times the exponential of $R$ times the sum of the two $\ell^1$ norms.

The main cardioid and period two give the explicit factors
$$
              (1-3t/8+t^2/256)(1-t/16).
$$
Indeed their charts are $z/2-z^2/4$ and $-1+z/4$. The first nonzero block is
$\left(\begin{smallmatrix}1/2&-1/4\\-1/4&0\end{smallmatrix}\right)$
and the second is $(1/4)$. All higher factors have constant term one. Evaluating the area requires $-\mathcal D'(0)$, including the derivative of the entire product of higher factors.

The proof of (4) through §6 also works for an exterior map of a full compact set of capacity one whose interior components are Jordan domains with continuous disk charts, pairwise disjoint apart from possible single contacts of their closures, and whose boundary has zero area. For instance $\Psi(w)=w+\beta/w$, $0\le\beta<1$, gives a single ellipse and the squared norm tends to $1-\beta^2$. Thus the operator identities and the existence of (18) are insufficient for the scalar. They supply a test for new formulas for the determinant from the quadratic recurrence. The small singular values cannot be dropped at a fixed threshold on the strength of (4).

## 9. The dyadic lifting identity for the quadratic family

Put $p_0(c)=c$, $p_{m+1}(c)=p_m(c)^2+c$ to distinguish these polynomials from the projections. Write $d=2^m$, $d\ge2$. Here we remove both linear factors in $K$ temporarily. Define $B_d^0$ by the same columns as $B_d$ with $T$ in place of $K$. Then, denoting the upper left block of $Z$ of size $d-1$ by $Z_d$,
$$
          C_d B_d^0 - B_d^0 Z_d
                =-\frac1{2d}\, e_{-d+1}e_{d-1}^t .                \tag{19}
$$
Output indices on the right are in $I_d$ and input indices run from $1$ to $d-1$.

Here is a polynomial proof. The [dyadic gap](ParameterBands.md#5-exact-inputs-and-a-signed-recovery) gives
$$
         p_m(\Psi(w))=w^d-\tfrac12 w^{1-d}+O(w^{-d}),
               \qquad p_m=F_d .
$$
Identify the row indexed by $i\in I_d$ with $q_{d+i}$. In this basis the columns of $B_d^0$ are exactly $p_m q_r$. Indeed multiplication of the expansion in §2 by $p_m(\Psi)$ has positive modes obtained by shifting the displayed differential by $d$. The first possible correction has exponent $1-d+r\le0$. By the monic basis relation, $Z_d$ is multiplication by $c$ modulo $q_d$ and $C_d$ is multiplication by $c$ modulo $q_{2d}$. The only input column producing a $q_d$ term is the last, with coefficient one. Now use the exact recursion
$$
                 q_{2d}=p_m q_d+1/(2d).
$$
This proves (19). One can also check (19) directly in (5). It is the same polynomial multiplication underlying the transpose and reversal of the reduction matrix in [GrunskyPencil §6](GrunskyPencil.md#6-the-parameter-block-and-its-first-correction).

### 9.1. How this acts on changes in the recursion

Use $s=1/w$, $V=\Psi'(w)$, and $D_j=\prod_{i<j}2p_i(c)$ at $c=\Psi(w)$. Write
$$
         B_j(s)=\frac1{D_j\sum_{i\ge0}1/D_i}
               =\frac{Y_j(s)}{s\Psi(w)}
$$
for the normalized responses of [StepResponse §1](StepResponse.md#1-step-derivatives). The subscript on $B_j(s)$ refers to the response, distinct from the finite column matrix $B_d$ of (3). Use only series at zero here. For arbitrary scalars $\lambda_j$ set
$$
                 A(s)=\sum_{j\ge0}\lambda_j B_j(s).
$$
As $B_j$ starts at degree $2^j-1$ with coefficient $2^{-j}$, this is locally finite in degree. We get $A_0=\lambda_0$, $A_1=(\lambda_1-\lambda_0)/2$, and the following rule for $0\le k<d$.
$$
 \boxed{\displaystyle
 A_{d+k}=-k\sum_{r=1}^{d-1}\Gamma_{kr} A_{d-r}
       +\mathbf1_{k=d-1}\frac{\lambda_{m+1}-\lambda_0}{2d}.}        \tag{20}
$$
Use zero for the first term at $k=0$. Thus the entries at $d-r$ are lifted by $B_d^0$ with a single extra term at $2d-1$.

For $j\le m$ the product identity of StepResponse gives
$$
            B_j(s)\psi'_c(w^d)
                 =\frac{s^{d-1}}{d} V\,\frac{D_m}{D_j}.
$$
Here $\psi_c$ is the dynamical inverse and the prime differentiates its dynamical argument. The ratio on the right is a polynomial in $c$ of degree $d-2^j$. Multiply this identity by $s^{-d}$. The right side is now the differential of §2 for a polynomial combination of $q_1,\ldots,q_d$. The negative modes are obtained from the positive modes using $T$, and its constant mode vanishes. We have
$\psi'_c(w^d)=1+s^{2d-1}/2+O(s^{2d})$ by the first dynamical coefficient $-c/2$ and the degree bounds in the square root expansion. So at $k=d-1$ one subtracts $\lambda_0/2$ to remove this factor. The column $r=d$ contributes only there, by the dyadic gap, giving $(d-1)\lambda_0/(2d)$. Finally $j=m+1$ contributes just $\lambda_{m+1}/(2d)$ there and later steps contribute nothing. These are exactly the two terms combined in (20). The initial values follow from $\sum B_j=1$ and the leading terms.

For example $\lambda_j=2^j$ gives $A=V/(s\Psi(w))$. Formula (20) covers all responses, while (19) fixes the scalar in the last column for the actual map. The factors used in (3) are essential to the estimates of §2. The exact identity (19) alone does not evaluate (18).

## 10. Where the finite vectors go

In this family $P$ tends **strongly to zero** on the fixed circle, even though the norm in (8) has a positive limit. Here is the density argument.

Let $\mu=c_*d\sigma$. The functions $p_m$ tend weakly to zero in $L^2(\mu)$ by the dyadic gap and $|p_m|\le2$ on $M$. For $y\in M^\circ$, $y\ne0$, some subsequence of $p_m(y)$ converges to a nonzero number by the quadratic recurrence and boundedness. The divided differences
$$
                         \frac{p_m(c)-p_m(y)}{c-y}
$$
are polynomials. By weak closure they put $1/(c-y)$ in the closed polynomial span. For $y$ in the exterior the same holds by polynomial approximation on $M$, whose complement is connected. If an $L^2(\mu)$ function annihilates all polynomials, its associated finite measure has Cauchy transform zero off $\partial M\cup\{0\}$. The latter set has area zero by the exceptional-set theorem. The Cauchy transform is locally integrable, so distributional differentiation gives the zero measure. This proves polynomial density in $L^2(\mu)$.

By [Zakeri's uniqueness theorem for parameter rays](https://zakerimath.com/papers/mbiacc_new.pdf#page=1), the boundary map $c$ is one-to-one on a Borel set of full angular measure. Thus the conjugates of the Faber polynomials in $c$, together with one, span a dense subspace of the circle space. The constant is in $\ker P$. For each fixed $r>0$ the vector
$$
          w^{-r}-\sum_{j\ge1}\overline{K_{rj}}w^j\ \in\ \ker P
$$
tends in norm to $\overline{F_r(c)}$ by row square summability. This gives the strong convergence claimed. In particular $Y$ and $Y^*$ both tend strongly to zero by their definitions. By (9) the same holds for $L_d$ and $L_d^*$ in the fixed Laurent basis. The nonzero limits in (4) require vectors that vary with $d$.

[Exact rational tests](check_finite_hankel.py) check (5), the projections and the padded finite Laurent versions of (8) and (17) on the actual coefficients and an ellipse. They check (19) and (20) for the quadratic family through $d=16$ using a separate derivative of the orbit. The convergence and the identification with all components are mathematical arguments, outside Lean.
