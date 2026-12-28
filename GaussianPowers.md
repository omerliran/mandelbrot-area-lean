# Gaussian correlations and an algebraic growth rate for the ordered powers

Informal argument for review, 28 December 2026. Continue with (2) of [Cells](Cells.md) at zero bias on $N=2^n$ sites. Write $Y=Y_0$ for the strictly upper triangular matrix. I obtain a local analytic limit,
$$
 \begin{aligned}
 L(x)&=Y(I-xY)^{-1},\\
 \frac2{N^2}\operatorname{Tr}
       \left(L(\bar y/\sqrt n)^*L(x/\sqrt n)\right)
  &\longrightarrow e^{-3(x-y)^2/8}.                               \tag{1}
 \end{aligned}
$$
The convergence is locally uniform in the entire complex pair $(x,y)$. Consequently
$$
 \boxed{\displaystyle\lim_{n\to\infty}
 \frac{2\|Y^{m+1}\|_F^2}{N^2 n^m}=
 \left(\frac38\right)^m\frac{\binom{2m}{m}}{m!}\quad(m\ge0).}       \tag{2}
$$
The same calculation evaluates every bilinear cross term at this scale. The ordering of the signs enters through the full product. Section 5 evaluates the exponential growth of the sum over all powers weighted by $r^{2m}$ on $0<r<1/2$. It gives an algebraic equation for the base. Section 6 gives the growth law beyond that disk and isolates the angular average needed for the area. See also the [exact finite checks](check_cells.py).

## 1. Reduction to a two-dimensional average

For $x$ close to zero put
$$
 E=\sqrt{2+2x},\quad d=i\sqrt{2-2x},\quad
 u=(E+d)/2,\quad c=x-x^2,\quad \alpha=i\sqrt{1-x^2}.
$$
Use $U,G,H_j$ of [Chains](Chains.md) and [Cells](Cells.md) at this $u$. Set $g=G^{-1} e_1$, $\gamma=\det G$. For any analytic function $F$ of $x$ write $F^\#(x)=\overline{F(\bar x)}$, entrywise also for vectors and matrices. The positive choice of lifted energy has the same determinant kernel as in [Cells](Cells.md) §1 with $G$ and $A_b$ evaluated at $u(x)$ and the upper left transfer entry $\sqrt{1+x}-iv_j/\sqrt2$. For the negative choice conjugate the positive recurrence and change alternating signs.

Write $D_j$ for the product of the first $j$ physical letters of [Chains](Chains.md) §1, in increasing order, with $D_0=I$. The lifted vectors, after a common determinant-one change, are
$$
 v_j(x)=\delta_j U^n D_{j-1} R(\theta_j)g,\qquad 1\le j\le N,
$$
where $\theta_j$ is determined by the parity and sign at $j$ and $\delta_j=\pm1$ is independent of $x$. Indeed the rotations between successive physical letters differ from $-b_j\pi/4$ by a multiple of $\pi$. We have multiplied by a common $U^n R(\theta_1)$ from the left.

For $j<l$,
$$
 L(x)_{jl}=\frac{1}{2\sqrt{1+x}}\left(
 \gamma\det(v_j,v_l)+\gamma^\#\det(w_j,w_l)\right),\qquad
 w_j(x)=(-1)^j v_j^\#(x).
$$
This follows by partial fractions of $(T_0^2-1-x)^{-1}$ with the one-sided inverse convention. Products of strictly upper triangular kernels restrict exactly to subintervals, so the Taylor coefficients really are $Y^{m+1}$.

It suffices to prove
$$
 \begin{aligned}
 \frac1N\sum_{j=1}^N v_j(x/\sqrt n)v_j^\#(y/\sqrt n)^\mathsf T
   &\longrightarrow e^{-3(x-y)^2/16}I_2,\\
 \frac1N\sum_{j=1}^N v_j(x/\sqrt n)w_j^\#(y/\sqrt n)^\mathsf T
   &\longrightarrow 0.                                             \tag{3}
 \end{aligned}
$$
Indeed $\sum_{j<l}\det(a_j,a_l)\det(b_j,b_l)=\det\sum_j a_j b_j^\mathsf T$ by Cauchy–Binet. The other two choices follow by entrywise conjugation and $|\gamma(0)|=1$.

## 2. The constant transfer governing the average

Let $b_{l-1}$ temporarily denote bit $l-1$ of the reflected Gray code of $j-1$. Thus for the ordinary bits $e_0,\ldots,e_{n-1}$ with $e_n=0$, $b_i=e_i\mathbin{\mathrm{xor}}e_{i+1}$. Then
$$
 D_{j-1}=\prod_{l=n}^{1} H_l^{b_{l-1}},\qquad
 U^nD_{j-1}=\prod_{l=n}^{1}\left(U V_l^{b_{l-1}}\right),
 \qquad V_l=U^{l-1}H_l U^{1-l}.
$$
The products run from high to low indices. The reflected half of the word gives $D_{2^l+r}=H_{l+1}D_{2^l-1-r}$ for $0\le r<2^l$. This proves the formula by induction, since Gray order reverses on the second half. All strings of $n$ bits occur equally often.

On a neighborhood of zero $V_l\to V$ exponentially fast, uniformly and holomorphically. In fact the orbit $z_j=f_c^j(0)$ approaches $x$ geometrically there by $z_{j+1}-x=(z_j-x)(z_j+x)$. The diagonal entries use $A_l=E/2-z_{l-1}/d$. The upper off-diagonal entry $u^{2l-2}B_l$ is multiplied at each step by $u^2(z_{l-1}-\alpha)$, whose limit is one since $\alpha=x-u^{-2}$. The reflected entry follows identically. At zero $V_l(0)=X(0)=H_1(0)$ for every $l$. For real $x$ all the matrices are unitary, so $V^\#=V^{-\mathsf T}$ by analytic continuation.

The two limiting letters $U,W=UV$ satisfy
$$
 \operatorname{tr}U=E,\quad \operatorname{tr}W=1,\quad
 \operatorname{tr}(U W)=0,\quad \operatorname{tr}(U^{-1}W)=E.
$$
These follow by the two traces in [Chains](Chains.md) and Cayley–Hamilton. The averaged product acts on two by two matrices by
$$
 \mathcal A(x,y)P=\tfrac12\left(
   U(x)P U(y)^{-1}+W(x)P W(y)^{-1}\right).
$$
The same operator with $UV_l$ in place of $W$ is denoted by $\mathcal A_l$. At $(0,0)$ the eigenvalue one is simple, with projection $\mathcal P:P\mapsto\frac12\operatorname{tr}(P)I$. To check this and the local rate put $A=E(x)E(y)$, $B=E(x)^2+E(y)^2-2$. Then the characteristic polynomial of $2\mathcal A$ is
$$
 F(z)=z^4-(A+1)z^3+(B+A)z^2-(2A+B+2)z+2+2A+B .
$$
For example the traces of powers one through three are $A+1$, $A^2-2B+1$, $A(A^2-3B+3)+4+3+3A$, respectively, by multiplying the two letters with equal trace data in the two factors. The determinant follows by factoring out the first action and using $\operatorname{tr}(U^{-1} W)=E$. At zero $F=(z-2)(z^3-z^2+2z-4)$ and the cubic roots have modulus less than two. The projection follows by unitarity and invariance of $I$ and trace. Since $F(2)=3(E(x)-E(y))^2$, $F'(2)|_{x=y=0}=4$, the leading eigenvalue of $\mathcal A$ near zero is
$$
      \Lambda(x,y)=1-\frac{3}{16}(x-y)^2+O((|x|+|y|)^3).
$$
For the parity-signed average $\mathcal A^-$ with subtraction of the $W$ term, the norm at zero in the Hilbert–Schmidt metric is strictly less than one. Indeed the relative unitary action is conjugation by $X(0)$, with eigenvalues $1,i,-i$. These bounds also hold for the action using the second factor $U(y)^\mathsf T$ in place of $U(y)^{-1}$ and similarly for $W$, after identifying the two actions by the standard determinant form. The projection in this second action annihilates symmetric tensors.

## 3. Exact summation of the terminal signs

Use the two outer products $[a,b]=a(x)b^\#(y)^\mathsf T$ and $(a,b)=a(x)b(y)^\mathsf T$. Denote by $\mathcal B_l^-$ the parity-signed map with the second factor transposed instead of inverted. Put $e_q=U^qH_qg$, $d_q=Ue_q$. The two unscaled averages on the left of (3) are exactly
$$
 \begin{aligned}
 S_n(x,y)&=\sum_{q=0}^{n-1}2^{-q-1}
       \mathcal A_n\cdots\mathcal A_{q+2}[d_q,d_q]
       +2^{-n}[e_n,e_n],\\
 C_n(x,y)&=\sum_{q=0}^{n-1}\epsilon_q 2^{-q-1}
       \mathcal B_n^-\cdots\mathcal B_{q+2}^-(d_q,d_q)
       +2^{-n}(e_n,e_n),
 \qquad\epsilon_0=-1,\quad\epsilon_q=1\ (q\ge1).
 \end{aligned}
$$

Indeed, let $q$ be the exponent of two in $j<N$. Then the ordinary bits of $j-1$ end in a zero followed by $q$ ones. The low $q$ Gray bits vanish except for position $q-1$ if $q>0$. Bit $b_q=b$ is the parity of all higher Gray bits and records the sign of the physical letter at $j$. Higher bits are free. The input to the product of the higher letters is, up to a common sign,
$$
 U^{q+1}H_{q+1}^b H_q R(b\pi/2)g
  =U^{q+1}H_q U^b R(b\pi/2)g=(-i)^b d_q.
$$
For odd $j$, $H_0=R(\pi/4)$ supplies the terminal rotation up to sign. For even $j$ the $H_q$ comes from the unique low bit. The last equality uses $U R(\pi/2)g=-i g$ identically. This phase cancels in the first average. It inserts precisely the higher-bit parity sign in the second. The remaining index $j=N$ contributes the last terms above.

In a sufficiently small complex neighborhood of $(0,0)$, $S_n/\Lambda^n$ converges geometrically to an analytic matrix, and $C_n/\Lambda^n$ tends geometrically to zero. Here are details for uniformity. Divide the higher-bit operators by $\Lambda$. Their limits for the signed product have norm strictly below one near the origin. For the ordinary product the limiting operator is $P+D$ with $P$ the varying leading projection, $PD=DP=0$ and $\|D^j\|\le C\theta^j$ for some $\theta<1$. This follows from the spectral gap at zero by taking a contour inside the unit disk around the remaining eigenvalues. The error at level $l$ is $O(\theta^l)$ after increasing $\theta$ if necessary, by §2. Products are uniformly bounded by expanding in these summable errors and using the power bound between them. Applying $P$ to successive outputs, each increment costs $O(\theta^l)$ times the norm of the initial input. Projecting to the complement, a product of length $j$ decays geometrically by summing the errors with the intervening powers of $D$. A slightly larger $\theta<1$ absorbs a factor $j+1$.

Finally the norms of the last terms and of the individual weighted inputs divided by $\Lambda^{q+1}$ decay geometrically in their depth. Indeed $e_q=U V_q U^{q-1}g$ for $q\ge1$, $V_q$ are uniformly bounded, $U$ is unitary at zero, and the factors $2^{-q}$ dominate in a sufficiently small neighborhood. Convolution of these geometric estimates gives the claimed convergence. At zero all inputs $[d_q,d_q]$ have trace two by unitarity, so the limiting projected average there is $I_2$ (at zero $\mathcal A_l=\mathcal A$). Rescaling now gives (3) by the expansion of $\Lambda$. This proves (1), and extracting coefficients by Cauchy proves (2).

## 4. A growing window

A useful form of the argument gives a neighborhood of zero, $0<\theta<1$ and a holomorphic $a(x,y)$ with $a(0,0)=1$ such that
$$
      K_n(x,y)=\frac2{N^2}\operatorname{Tr}(L(\bar y)^*L(x))
       =\Lambda(x,y)^{2n}(a(x,y)+O(\theta^n)).                       \tag{4}
$$
Here there is no $1/\sqrt n$ scaling. This follows immediately by taking determinants of the normalized averages of §3 and using the other two conjugate choices as in §1. The factor $\Lambda^\#$ equals $\Lambda$ by uniqueness of the root and real coefficients of the Taylor series of $E$.

In particular (2) holds with relative error tending to zero uniformly when $m=o(n^{1/3})$. For $1\le m=o(n^{1/3})$ take circles $|x|=|y|=R=\sqrt{2m/3}$ in the scaled variables of (1). The quadratic approximation in (4) has multiplicative error $O((1+m)^{3/2}/\sqrt n)$ there by Taylor expansion. In the integral for the coefficient, the angular mean of the modulus of the Gaussian is at most $C e^m/m$. Indeed its exponent in modulus is $(3/8)((\Im x-\Im y)^2-(\Re x-\Re y)^2)$, bounded by
$m-(m/2)(\cos^2(\arg x)+\cos^2(\arg y))$.
Also the exact Gaussian coefficient times $R^{2m}$ is comparable to $e^m/m$ by Stirling. This gives the asserted relative estimate, including the uniform error for bounded $m$.

## 5. Summing the positive terms up to the full disk

Throughout $0<r<1/2$ define
$$
 H_n(r)=\frac{2}{N^2}\sum_{j\ge0}r^{2j}\|Y^{j+1}\|_F^2,\qquad
 Z(K)=\frac{K^3(K-2)(K-1)(K+1)}{4(K^2-K+1)^2}.
$$
Then
$$
 \boxed{\displaystyle
     \lim\frac1n\log H_n(r)=2\log\frac{K(r)}2,\qquad
                 Z(K(r))=r^2,\quad K(r)>2.}                          \tag{5}
$$
This evaluates the logarithmic growth of the entire positive sum, with only an algebraic equation. There is also an algebraic law for the contributing power. Under the probability weights in this sum,
$$
               j/n\ \longrightarrow\ \frac{2Z(K)}{K Z'(K)}          \tag{6}
$$
in probability, with exponentially small tails away from the indicated value.

First, $V_l$ still converge exponentially to $V$ locally uniformly on the disk $|x|<1/2$. Indeed $x$ is an attracting fixed point. Its basin must contain the critical point since otherwise iterates have inverse branches fixing $x$ on one common disk in that basin. These branches omit escape and stay bounded but have derivatives $(2x)^{-l}$, impossible when $x\ne0$. To see the branch claim all critical values of all iterates are on the critical orbit, avoiding this disk if zero is outside the basin. Geometric convergence now follows locally uniformly using a contracting disk at the fixed point. Both diagonal factors and both off-diagonal multiplications in §2 therefore have the same decay estimates on compact subsets. The two limiting off-diagonals are nonzero because the product $B_l B_l^\#$ tends to $1/2-x/(2-2x)$.

Fix $|x|=r$. Write $K_x$ for the spectral radius of the positive map on Hermitian matrices
$$
         P\longmapsto U P U^*+W P W^* .
$$
It has a positive definite eigenmatrix. Indeed apply the fixed point theorem to the trace-normalized map on positive semidefinite matrices of trace one. A singular fixed point would give a common invariant line, impossible by distinct diagonal entries of $U$ and nonvanishing off-diagonals of $W$. The order bounds by multiples of the fixed matrix show the eigenvalue is the spectral radius. Minkowski's determinant inequality, or the determinant formula in dimension two, gives $K_x\ge2$. The normalized eigenmatrices have uniformly bounded inverses on this circle by compactness and the same argument. The spectral radius is continuous by the characteristic polynomial.

The determinant Gram calculation in §§1–3 gives, uniformly in $|x|=r$,
$$
              \|R_+(x)\|_F^2\asymp_r K_x^{2n},                       \tag{6a}
$$
where $R_+$ is the one-sided inverse at the positive lift, before partial fractions. To justify the lower bound without an independence assumption on terminal rotations, replace the lifted vector at each vertex by the pair formed by this vector and its immediate successor. Away from the last vertex these pairs are obtained by the same initial product $U^nD_{j-1}$ acting on two vectors with determinant bounded away from zero and uniformly bounded norms. Indeed the determinant before multiplication by $\gamma$ is $1/\gamma$ by the adjacent-site formula. Thus their sum of outer products is comparable to the Gram term $(U^nD_{j-1})(U^nD_{j-1})^*$. The missing last product is comparable with the preceding one by bounded letter norms and inverses. Summing over the whole word now gives precisely the product of the unnormalized positive maps at levels $n,\ldots,1$ acting on the identity, up to positive order comparisons. At late levels each such map takes the fixed eigenmatrix between $K_x(1\pm C\theta^l)$ times itself with $0<\theta<1$. The finite initial factors are uniformly positive definite. Multiplying and taking determinants proves (6a).

The same estimate holds for $L(x)$. The upper bound follows by the two partial fractions, since $K_{\bar x}=K_x$ by the real-coefficient expression for the characteristic polynomial on this slice. For the lower bound use $R_+=(T_0+\sqrt{1+x})L(x)$ in rows $2,\ldots,N$ where no left endpoint is omitted and the last row vanishes. The first row of $R_+$ is bounded in norm by a constant times one plus the sum of the norms of the next two rows by the transfer recurrence. The additive constant can be absorbed by (6a).

By Parseval $H_n(r)$ is the angular average of $2\|L(x)\|_F^2/N^2$. Thus its logarithmic limit is determined by $\max_{|x|=r}K_x$. To compute it set $s=|1+x|$, so $A=2s$, $B=2s^2-2r^2$ in §2. Then
$$
 F(K)=2(K^2-K+1)\left[
   (s-s_*(K))^2+Z(K)-r^2\right],\qquad
 s_*(K)=\frac{(K-1)(K^2+2)}{2(K^2-K+1)}.
$$
For $K>2$ this $Z$ increases strictly from zero to infinity. Also $s_*>1$ and $(s_*-1)^2<Z$. Both inequalities and the derivative assertion follow on clearing positive denominators and expanding at $K=2$. Thus $K_x\le K(r)$ and equality is reached at $s=s_*(K(r))$ in the allowed interval $[1-r,1+r]$. This proves (5). Taking the ratio of (5) at $r e^{t/2}$ and $r$ and using exponential Markov bounds on both sides proves (6).

The statistic in (5) differs from the one in (7) of [Cells](Cells.md). It does see the actual order of the vectors, through the full Gray product. It measures the sum of squared entries of the powers. The displacement statistic uses minors of growing rank, at radii beyond this disk.
## 6. The change of scale and the angular average for area

We can use the same matrix of entries, without any higher minors, if we keep the angular information. Uniformly for $|x|\le2$,
$$
  \boxed{\displaystyle \log\|L(x)\|_F
      =\frac N4 G_M(x-x^2)+O(n).}                                   \tag{7}
$$
Here $G_M$ vanishes on $M$ and is normalized by $G_M(c)-\log|c|\to0$ at infinity. Thus for $1/2<r\le2$ the growth scale in (5) changes from $n$ to $N$,
$$
 \lim\frac1N\log H_n(r)=\tfrac12\max_{|x|=r}G_M(x-x^2)>0 .              \tag{8}
$$
Indeed apply Parseval as in §5 and take the logarithmic limit using continuity on the circle. At $x=1/2+i\sqrt{r^2-1/4}$ we have $x-x^2=r^2>1/4$, which escapes by the increasing real orbit.

For the proof of (7), set $G_*=G_M(x-x^2)$, $E^2=2+2x$. The estimate we need for any zero-bias scalar transfer over an interval $I$ in the prefix is
$$
         \|\mathcal T(I)\|\le\exp(Cn+|I|G_*/4).
$$
Here is a refinement of the argument for (9) in [Cells](Cells.md). First stay away from a fixed small disk around $x=1$, so $d=u-u^{-1}$ stays away from zero. Use the [uniform escape estimate](OrbitSamples.md) in the form
$$
          \big|\,|z_j(c)|-\exp(2^{j-1}G_*)\,\big|\le3\quad(j\ge1).
$$
Each full block $H_l^{\pm1}$ for $l\ge1$ has length $2^l-1$. Its diagonal entries are bounded by $C\exp(2^l G_*/4)$. The off-diagonal entries are signed copies of $B_l,B_l^\#$. Individually these have the bound $C^l\exp(2^lG_*/4)$ by the recurrence for $B_l$. The additional point is that for $l\ge j\ge1$,
$$
 \begin{aligned}
 B_l B_j^\# &=(B_jB_j^\#)\prod_{t=j}^{l-1}(z_{t-1}-\alpha),\\
 |B_l B_j^\#|+|B_l^\# B_j|&\le C^{l-j+1}\exp((2^l+2^j)G_*/4).
 \end{aligned}
$$
Indeed $B_jB_j^\#=1/2-z_j/\lambda$ with $\lambda=-d^2$, and
$2^{j-1}+\sum_{t=j}^{l-1}2^{t-2}=2^{l-2}+2^{j-2}$.

Each interval splits into a bounded number of lists of whole blocks with levels in monotone order and intervening single diagonal letters $U^{\pm1}$. At the first split between two children retain the suffix of the first and the prefix of the second and, where present, the central letter. A prefix is obtained by descending one branch, appending complete preceding children and single central letters. For a suffix use the reversed procedure. There are $O(n)$ blocks and single letters. In each summand of a matrix entry on one such list, successive off-diagonal choices alternate between the two types. Pair these choices consecutively. The sum of the level differences in the pairs is at most $n$, and there is at most one unpaired choice. This bounds all constant factors by $\exp(Cn)$ including the number of summands and the cost of counting a length $2^l-1$ as $2^l$. The endpoint changes to the scalar transfer cost only a constant by [Cells](Cells.md) §5. For $x$ in the omitted disk take it sufficiently small that $x-x^2\in M$. On its boundary we have the bound with $G_*=0$. The scalar transfer is polynomial in $E$, which has both analytic determinations on this disk. The maximum principle finishes the transfer estimate.

Write $R_\pm$ for the forward kernels of $T_0\mp\sqrt{1+x}$. Each entry at $(j,l)$, $j<l$, is a scalar continuant over the intervening indices and thus obeys the transfer bound. Since $L=R_+ R_-$, even at $x=-1$, this gives the upper bound in (7) by summing over the middle index.

For the lower bound, close the prefix with the plus sign at $N$ as in [Chains](Chains.md). Its discriminant is $z_{n-1}(c)-(1+x)$. The two end letters have bounded norm. The four entries of the transfer on $2,\ldots,N-1$ are up to signs the four continuants obtained by removing either, neither or both of the ends of this interval. Each occurs in $R_+$ on $1,\ldots,N$. Thus
$$
        \exp(NG_*/4)\le C(1+\|R_+\|_F)\le C'\|L\|_F,
$$
using the escape estimate, the row bound from §5 and the unit band of $L$ at distance two.

The maximum in (8) alone loses the angular information. But (7) also proves the following positive average using a polynomial threshold. For any sufficiently large fixed integer $B$, put
$$
                U_n(x)=\frac{N^B}{N^B+\|L(x)\|_F^2}.
$$
These functions converge pointwise to $\mathbf1_{\Omega}$ throughout $|x|\le2$, including on the boundary. The norm is polynomially bounded on $\Omega$ and exponentially large at each fixed point outside it. Consequently by the change of variables of [Cells](Cells.md) §4,
$$
 \boxed{\displaystyle
 a=-\frac1{16}+\lim_{n\to\infty}
       \int_{1/2}^2 r(4r^2-1)\int_{\mathbb T}
                   U_n(r\zeta)\,dm_{\mathbb T}(\zeta)\,dr.}           \tag{9}
$$
One may also use $N^n$ instead of $N^B$ to avoid choosing a constant. This needs no boundary-nullity result. The missing evaluation is the average **after** applying the reciprocal. The ordinary sum (5) averages before applying a nonlinear function. Neither (5) nor (8) evaluates (9).
