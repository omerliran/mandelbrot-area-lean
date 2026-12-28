# Spectrum for every angular exponent

Informal proof for review, December 28, 2026. We use [Phase](Phase.md) and [Twist](Twist.md). Let $0<\alpha<1$, $\beta=1-\alpha$. The exponent $\alpha$ can move over this whole interval while the compact spectrum below remains unchanged. Formula (11) in §7 recovers the normalized area from one entry of the backward shift on the resulting space. Its weighted square sum remains open.

Write $z=1/w$. Use Hardy spaces in $z$ on the sign space $\mathcal S$ (including the constant) and on $\mathcal N_\alpha=\ell^2(\alpha+\mathbb N_0)$. Use $p\in\alpha+\mathbb N_0$, $d\in\beta+\mathbb N_0$, and denote the operator with entries $1/p$ on the diagonal of $\mathcal N_\alpha$ by $D_\alpha$. In the notation of Twist define
$$
    Y_{\alpha,\bullet p}=Q_p/\sqrt p,\qquad
    E_{\alpha,pd}=\sqrt{pd}\,h^\alpha_{pd}.
$$
Thus $E_\beta=E_\alpha^{\mathsf T}$. Use sans serif for multiplication on the corresponding Hardy spaces, writing
$$
     T_\alpha=\mathsf{Y_\alpha^{\mathsf T}},\qquad
     L_\alpha=T_\alpha T_\alpha^*-D_\alpha,\qquad
     K_\alpha=H^2(\mathcal N_\alpha)\ominus
                       \mathsf E_\alpha H^2(\mathcal N_\beta).
$$

**Claim.** On $\mathsf E_\alpha H^2(\mathcal N_\beta)$ the action of $L_\alpha$ is a copy of $D_\beta$. On the reducing complement $K_\alpha$ it is compact with nonzero eigenvalues and multiplicities
$$
        \boxed{\displaystyle
           \pm\frac1n,\qquad n(1+\nu_2(n))
                  \quad\text{for each sign},\qquad n=1,2,\ldots .} \tag{1}
$$
There is no zero eigenvector, by §6.

## 1. The two Hardy spaces

The operators $Y_\alpha,E_\alpha$ are bounded and analytic in $z$. Indeed the coefficients of $H(v)=v+c/W+\cdots$ at infinity are bounded analytic in $z$ by the dynamical degree bounds. This gives the same for every matrix entry of $E_\alpha$ by (2) of Twist, and the entries of $Y_\alpha$ are bounded analytic by Twist §3. At almost every time the filled Julia set has zero area. In the proof of the contraction estimate of Twist §1, $|f'(y)|^2$ is locally integrable near zero since $\alpha>0$. Thus the integral on the interior of the shrinking equipotentials tends to zero, giving equality. The complementary transpose gives unitarity. In the angular basis with ordered blocks of frequencies $p,-d$,
$$
   Y_\alpha=\begin{pmatrix}D_\alpha^{1/2}\\D_\beta^{1/2} E_\beta\end{pmatrix},
   \qquad
   M_\alpha=\begin{pmatrix}
   D_\alpha&0\\D_\beta^{1/2} E_\beta D_\alpha^{1/2}&0
   \end{pmatrix}.                                                   \tag{2}
$$
The boundary bounds give the interior operator bounds by testing finite vectors. Bars below are conjugation in real signs and coordinate bases. The angular coordinates have opposite frequencies under conjugation so (2) implies
$$
     \overline{Y_\alpha} E_\alpha=Y_\beta,\qquad
     Y_\alpha^{\mathsf T}Y_\beta=D_\alpha E_\alpha+E_\alpha D_\beta,\qquad
     Y_\alpha^{\mathsf T}\overline{Y_\alpha}
                       =D_\alpha+E_\alpha D_\beta E_\alpha^*.
$$
Consequently $T_\alpha^*\mathsf E_\alpha=\mathsf Y_\beta$ and $L_\alpha\mathsf E_\alpha=\mathsf E_\alpha D_\beta$. This proves the first part and reduction.

There is an antiunitary map $J_\alpha:K_\alpha\to K_\beta$ given by
$J_\alpha f=E_\beta\bar z\,\overline f$. Indeed $E_\alpha^* f$ has strictly negative frequencies, and $J_\alpha f=\overline{z E_\alpha^* f}$, with $E_\beta^*J_\alpha f=\bar z\overline f$. The inverse is $J_\beta$. The strictly negative frequencies of $\overline{Y_\alpha} f$ account for the second norm in
$$
 \|T_\alpha^* f\|^2+\|T_\beta^*J_\alpha f\|^2
   =\|\overline{Y_\alpha} f\|^2
   =\langle D_\alpha f,f\rangle+
                     \langle D_\beta J_\alpha f,J_\alpha f\rangle.
$$
Thus $J_\alpha L_\alpha=-L_\beta J_\alpha$ on $K_\alpha$. It suffices to find the positive spectrum at every exponent.

## 2. A family of explicit columns

Write $B_\alpha=M_\alpha-M_\beta^{\mathsf T}$. It is the self-adjoint angular inverse with multipliers $1/(n+\alpha)$, $n\in\mathbb Z$. We need the following columns, common to all exponents,
$$
  W(\lambda)e_{\varnothing}=e^{i\lambda\theta},\qquad
  W(\lambda)e_S=e_S\exp(-i b\eta_j),\qquad
     j=\max S,\quad b=\lambda/2^j,\quad S\ne\varnothing .
$$
Here $e_\varnothing=\mathbf1$ and $\eta_j$ is from Phase. Each $W$ is the identity plus a Hilbert-Schmidt operator, entire in $\lambda$ in this sense, uniformly in boundary time on spectral compact sets. This follows by summing the squared bounds $O(4^{-j})$ on the $2^j$ columns ending at $j$.

For real $\lambda$ near zero the following operator is diagonal,
$$
 W(\lambda)^*(I-\lambda B_\alpha)W(\lambda)
             =\Delta_\alpha(\lambda)^{-1},\qquad
 \Delta_{\alpha,\varnothing}=
      \frac{\pi\lambda\sin\pi\alpha}{\sin\pi\lambda\,\sin\pi(\alpha-\lambda)},
 \qquad
 \Delta_{\alpha,S}=\frac{\pi b}{\sin\pi b}.                           \tag{3}
$$
In fact $W$ is lower triangular along initial segments of words by strict future dependence of $\eta_j$. The matrix $(I-\lambda B_\alpha)W$ is upper triangular along the same order. On the constant column the output is $\sin(\pi(\alpha-\lambda))/\sin(\pi\alpha)$ by Twist (10) and its proof. In the remaining columns $W$ has zero mean. The mean-zero compression of $B_\alpha$ is the operator $B=i(A-A^*)$ of Phase, by its kernel in Twist §1. In every subspace with minimum index $h$ this compression is the copy of its odd block scaled by $2^{-h}$, by doubling. The column rule for $W$ scales its parameter in exactly the same way.

In the odd block split the space as the line $\sigma_0$ and $\sigma_0$ times the mean-zero functions of the remaining signs. The compression of $B$ to the second summand is $B/2$, by the formula for $A^*$ in Phase §3. The corresponding compression of $W$ is its mean-zero block at $\lambda/2$. The first column $\sigma_0\exp(-i\lambda\eta_0)$ has angular coefficients $2\cos(\pi\lambda/2)/(\pi i(n-\lambda))$ at odd frequencies in the variable $u-t$ and no even frequencies, by integration on each half. Thus $I-\lambda B$ sends it to $\cos(\pi\lambda/2)\sigma_0$. Deleting successive first letters proves the upper triangular assertion with diagonal $\cos(\pi b/2)$ on every nonempty word.

The product in (3) is therefore upper triangular and self-adjoint, hence diagonal. The diagonal of $W$ is $\sin(\pi\lambda)/(\pi\lambda)$ in the constant column and $\sin(\pi b/2)/(\pi b/2)$ elsewhere. Multiplication proves (3).

## 3. Analyticity of the dressed columns

Define
$$
       F_\alpha(\lambda)=(I+\lambda M_\beta^{\mathsf T})W(\lambda).
$$
This is entire in $\lambda$ as an operator on boundary functions, with the difference from the identity locally bounded in the Hilbert-Schmidt norm, uniformly over boundary time. We prove that it is a bounded analytic time multiplier. It suffices to prove that every column has no negative powers of $z$ near $\lambda=0$, since then all forbidden time coefficients vanish identically by continuation in $\lambda$.

The constant column is handled by
$$
    (I-\lambda M_\alpha) F_\alpha(\lambda)e_\varnothing
       =(I-\lambda B_\alpha)e^{i\lambda\theta}
       =\frac{\sin\pi(\alpha-\lambda)}{\sin\pi\alpha}\mathbf1
$$
using Twist (4). This gives the claim by the resolvent in Twist §3. On all other columns $M_1^{\mathsf T}$ agrees with $M^{\mathsf T}$ from Phase. Indeed at exponent one the change from the ordinary log-gap kernel to the one marked at $c$ adds only a constant output row by (2) of Twist. Its transpose vanishes on every mean-zero input. We use this to split $M_\beta^{\mathsf T}$ as $M^{\mathsf T}$ plus a difference of the form in Twist (6).

For a nonempty $S$, put $j=\max S$. Use $\sigma,\tau$ for the sign variables of a kernel. Denote by $X_i,X_i'$ the two orbits at position $i$, and write $\sigma^{(i)},\tau^{(i)}$ for their tails. Take $p_i=\sigma_i\tau_i$ and $I_i=\prod_{k<i}(1+p_k)/2$. The real-basis symmetric part in Phase has the exact recursion
$$
 \Sigma(\sigma,\tau)
 = I_j\Sigma(\sigma^{(j)},\tau^{(j)})+
    \sum_{i<j} I_i p_i\log\frac{X_i+p_iX_i'}{iw\sigma_i}.             \tag{4}
$$
It follows by dividing differences by sums down to the first disagreement, with all the displayed logs having value $\log 2$ at infinity. In $(I+\lambda M^{\mathsf T})W e_S$, where $M^{\mathsf T}=\Sigma+iA^*$, combine the first term of (4) with $I+i\lambda A^*$. This gives
$$
 \left(\prod_{l\in S,\ l<j}\sigma_l\right)
     \left[(I+b M^{\mathsf T})
             (\sigma_0 e^{-ib\eta_0})\right](\sigma^{(j)}) .           \tag{5}
$$
Indeed a matching prefix has probability $2^{-j}$ and $A^*$ acts on a nonconstant tail after a fixed Walsh prefix as $2^{-j}A^*$. The bracket is
$$
        \cos(\pi b/2)(I-bM)^{-1}\sigma_0
$$
by the same angular computation as in §2. It is analytic in time by Phase (5). At $z=0$ it equals $k(b)^{-1}\sigma_0$, with
$$
              k(b)=\frac{\Gamma(1-b/2)\Gamma((1+b)/2)}{\sqrt\pi},
$$
by Phase (6) and gamma reflection.

Here is the lift needed for the remaining terms. Fix the $j$ signs $\tau_0,\ldots,\tau_{j-1}$ and integrate over the tail, represented by a uniform angle $\gamma$ with $\tau^{(j)}=\sigma_t(t+\gamma)$. The weight from $W e_S$ is the prescribed prefix times
$$
            \operatorname{sgn}\sin\gamma\,
                \exp[-ib(\pi/2-(\gamma\bmod\pi))].
$$
It is independent of $w$ and has mean zero. In exterior time replace $X_j'$ by $\psi_c(w e^{i\gamma})$ at the critical level and take the $j$ inverse lifts prescribed by the earlier signs. Use a hat on the resulting $\widehat X_i'$. For the final position one can use the square equation with the angular input $W e^{2i\gamma}$ strictly above the critical level. Its radicand is nonzero off $\gamma\in\pi\mathbb Z$ by the coordinate of $c$, and the branch selected from above is analytic after normalization by $w$. The preceding positions are analytic as well. They have heights $2^{i-j}\log|w|$, so never equal $c$. On compact subsets of the exterior the initial germs at infinity continue with no monodromy. The leading normalized values are
$$
 \widehat X_i'/w\to i\tau_i\quad(i<j),\qquad
 \widehat X_j'/w\to\sqrt{e^{2i\gamma}-1}
$$
with the last square root selected radially. The latter stays separated from $\pm i$, since the product of the two distances is one and both are bounded.

Every log in the sum in (4) with $I_i=1$ now has an analytic lift with no zero of the argument by the different heights and with value $\log 2$ at infinity. Also the difference kernel $M_\beta-M_1$ in Twist (6), with the lifted sign variable in the corresponding slot of its transpose, has an analytic lift by (7) there. Indeed both scaled differences from the critical value are nonzero and distinct in the exterior. Their log ratio tends to zero at infinity.

These lifts are in time $H^2$ with the remaining variables in $L^2$. For each log use the small-disk estimate in PairLog after dividing off the known leading power of $w$. For the shifted critical differences the lifted position has equipotential law after averaging over all prefixes. This holds since the last position has that law and each predecessor is a uniform lift. Prescribing a prefix costs only the fixed factor $2^j$. For gaps with the independent orbit use the disk estimate on that orbit. At position zero the gap between the two points has a nonzero leading coefficient uniformly bounded away from zero at fixed $j$, and order determined by the first disagreement before $j$, or by the model square root at $j$ if none. This follows by the product of the earlier sums as in PairLog. The bounds on the real logs therefore imply the analytic $H^2$ bounds by Parseval. For the difference kernel use the derivative estimate in Twist §2 with these log bounds. In a neighborhood of infinity all bounds are uniform by the leading terms and the regular germ in Twist (7).

To identify the traces, use the final unbroken ray segment at position $j$ between height zero and $\log R$, $R=|w|$, and its earlier lifts with the given signs. The inverse labels are those prescribed by the same large-$R$ comparison as in LinearCuts. Along this segment the earlier normalized positions approach $i\tau_i$ uniformly as $R\to\infty$, since their next positions are $O(R)$ and the branch cannot change. For the last position the $O(R)$ bound itself suffices for the normalized critical differences to tend to one. Thus all log lifts and the continuation in Twist (7) agree with continuation along this short final segment, first at large $R$ and then throughout by continuity. No argument collides on the segment, by the different heights in its interior and the noncollision almost surely at its landing. As $R\downarrow1$ the segment diameters at all the finitely many positions tend to zero in probability by the proof of LinearCuts (5). At each earlier step the density of the angular input for fixed prefix is at most $2^j$ times the uniform one. The small-disk estimate excludes small terminal arguments in probability, so the stopped-ray comparison of Twist §2 applies. This proves the asserted traces.

Integration against the weight depending only on prefix and $\gamma$ now gives analytic time functions, with zero value at $z=0$ by the zero mean of that weight. Together with (5) and analytic continuation in $\lambda$ this proves the multiplier assertion and
$$
              F_\alpha(\lambda)(0)e_S=e_S/k(b),\qquad S\ne\varnothing.
                                                                    \tag{6}
$$

## 4. The Hardy resolvent

For real $\lambda$ near zero the identity
$$
 \begin{aligned}
 U_\alpha(\lambda)&=F_\alpha(\lambda)\Delta_\alpha(\lambda)F_\alpha(\lambda)^*\\
   &=(I-\lambda M_\alpha)^{-1}(I-\lambda B_\alpha)(I-\lambda M_\alpha^*)^{-1}\\
   &= I+\lambda Y_\alpha(I-\lambda D_\alpha)^{-1}Y_\alpha^*
 \end{aligned}                                                       \tag{7}
$$
holds pointwise at the boundary. Indeed use (3) and $(I-\lambda M_\alpha)F_\alpha=(I-\lambda B_\alpha)W$. The last equality follows by multiplying out and using (2), which gives
$$
 M_\alpha+M_\alpha^*-B_\alpha=Y_\alpha Y_\alpha^*,\qquad
 M_\alpha M_\alpha^*=Y_\alpha D_\alpha Y_\alpha^*,\qquad
 M_\alpha Y_\alpha=Y_\alpha D_\alpha.
$$
Thus
$$
 U_\beta(\lambda)^{-1}
    = F_\beta(\lambda)^{-*}\Delta_\beta(\lambda)^{-1} F_\beta(\lambda)^{-1}
    = I-\lambda\overline{Y_\alpha}
                    (I+\lambda D_\alpha)^{-1}Y_\alpha^{\mathsf T}
$$
by the identities in §1 and the inverse formula for a product perturbation. For small $\lambda$ the analytic inverse of $F_\beta$ is bounded since the multiplier tends to identity in norm. Compressing both expressions to Hardy space is exact because they are in adjoint-times-analytic order. Inverting on that space gives
$$
 \boxed{\displaystyle
 I+\lambda T_\alpha^*(I-\lambda L_\alpha)^{-1}T_\alpha
       =\mathsf F_\beta(\lambda)\Delta_\beta(\lambda)
                   \mathsf F_\beta(\overline\lambda)^*.}             \tag{8}
$$
Indeed multiply the left side by $I-\lambda T_\alpha^*(I+\lambda D_\alpha)^{-1}T_\alpha$. The adjoint is written for continuation to complex $\lambda$.

The right side of (8) is meromorphic on the plane with only simple poles among $\mathbb Z\setminus\{0\}$ and $\beta+\mathbb Z$. Indeed the large-index diagonal entries in (3) are locally uniformly $1+O(4^{-j})$ as $j\to\infty$. The identity
$$
 (I-\lambda L_\alpha)^{-1}=(I+\lambda D_\alpha)^{-1}
  +\lambda (I+\lambda D_\alpha)^{-1}T_\alpha
   \big[I+\lambda T_\alpha^*(I-\lambda L_\alpha)^{-1}T_\alpha\big]
           T_\alpha^*(I+\lambda D_\alpha)^{-1}
$$
therefore continues the inverse off these possible poles. The two inverse identities hold there by analytic uniqueness. At any positive candidate $a$, the coefficient of $1/(a-\lambda)$ in (8) is $a^2 T_\alpha^*P_a T_\alpha$ where $P_a$ projects onto the eigenspace at $1/a$, possibly zero. Its rank equals that of $P_a$ because $T_\alpha^*$ is bounded below there by $1/\sqrt a$, using $T_\alpha T_\alpha^*=L_\alpha+D_\alpha$.

If $a=d\in\beta+\mathbb N_0$, only the constant column occurs. Its scalar coefficient in (3) is $d$. The column $F_\beta(d)e_\varnothing$ is $Q_d$ by (4) of Twist, since $I+dM_\alpha^{\mathsf T}$ applied to the single positive mode supplies exactly its negative angular correction. Hence this contribution is $d\,\mathsf Q_d\mathsf Q_d^*$, exactly accounted for by $\mathsf E_\alpha H^2(\mathcal N_\beta)$ by $T_\alpha^*\mathsf E_\alpha=\mathsf Y_\beta$. Positivity and the lower bound now exclude any further eigenspace in $K_\alpha$.

## 5. Finite rank after cancellation

Let $a=n=2^h q$ with $q$ odd and $h\ge0$. In the convention $1/(n-\lambda)$ the scalar coefficients of $\Delta_\beta$ are $-n$ on the constant column, $-n$ on all words of maximum $j<h$, $+n$ on all words of maximum $h$, and zero otherwise. Pair the empty word and each word $S$ of maximum $j<h$ with $S'=S\cup\{h\}$. Define $b_S=2n$ at the empty word and $b_S=n/2^j$ elsewhere. Then
$$
    F_\beta(n)e_S=e^{-i\pi(b_S-q)/2}\,z^{b_S-q} F_\beta(n)e_{S'} .     \tag{9}
$$
Indeed before applying $I+nM_\alpha^{\mathsf T}$ to the angular columns, the first one is $e^{-i\pi b_S/2}e^{inu-ib_S t}U_t e_S$ since $b_S$ is even, including the empty case by the definition of $\theta$. For $S'$ the odd $q$ cancels its last sign, giving $e^{-i\pi q/2}e^{inu-iqt}U_t e_S$. This proves (9).

Writing $f_{S'}=F_\beta(n)e_{S'}$ and $P_{[0,m)}$ for projection onto time degrees $0,\ldots,m-1$, the combined term in (8) is exactly
$$
                n\,\mathsf f_{S'} P_{[0,b_S-q)}\mathsf f_{S'}^* .
$$
Its range contributes the full $b_S-q$ dimensions even after summing, since $f_{S'}(0)=e_{S'}/k(q)$ by (6) and these vectors are independent. Take the lowest nonzero time coefficient in any putative relation. The total is
$$
          (2n-q)+\sum_{j=0}^{h-1}2^j(n/2^j-q)=n(1+h).
$$
This proves the multiplicity for the positive spectrum in (1). Reflection gives the negative spectrum, and compactness follows by the spectral theorem since all nonzero spectral points are isolated of finite multiplicity and can accumulate only at zero.

## 6. No kernel

Let $S$ denote the forward time shift on the channel Hardy space. Write $V$ for $T_\alpha$ on time constants and $L=L_\alpha$. The identity for a multiplier gives
$$
            L'=L-VV^*=S L S^*-P_0D_\alpha,
$$
where $P_0$ is the projection onto constants. Compress (8) to time constants on the sign side. The adjoint of an analytic multiplier on constants is its adjoint value at zero. Thus
$$
       I+\lambda V^*(I-\lambda L)^{-1}V=D(\lambda),\qquad
       I-\lambda V^*(I-\lambda L')^{-1}V=D(\lambda)^{-1}             \tag{10}
$$
where the second identity is obtained by multiplication, or the resolvent formula for $L-L'$. Here $D(\lambda)$ is diagonal, with entries
$$
 \frac{r_\beta(\lambda)}{r_\alpha(-\lambda)}
       \quad(S=\varnothing),\qquad
 \frac{r_{1/2}(b/2)}{r_{1/2}(-b/2)}\quad(S\ne\varnothing).
$$
These follow from (3), (6), the constant column in §3 and Twist (9) by gamma reflection. Both equalities in (10) continue along the imaginary axis. For $\lambda=it$ the nonempty entries have modulus one, and the empty entry and its reciprocal are $O((1+|t|)^{|\alpha-\beta|})$ by Stirling's formula. Hence both right sides grow sublinearly in operator norm.

Divide (10) by $\lambda=it$ and let $t\to+\infty$. The resolvents of both bounded self-adjoint operators converge strongly to their kernel projections by the spectral theorem. It follows that $V^*$ annihilates both kernels. They therefore agree by $L-L'=VV^*$. The direct sum for $L'$ above and injectivity of $D_\alpha$ give
$$
                       \ker L=\ker L'=S\ker L .
$$
Since the intersection of the ranges of all powers of $S$ is zero, $\ker L=0$.

## 7. Which entry would give the area?

The nonzero spectral zeta sum of the restriction is now explicit. For $s>2$,
$$
       \operatorname{Tr}_{K_\alpha}|L_\alpha|^s
           =2\sum_{n\ge1}(1+\nu_2(n))n^{1-s}
           =\frac{2\zeta(s-1)}{1-2^{1-s}}
$$
by writing $1+\nu_2(n)=\sum_{j\ge0}\mathbf1_{2^j\mid n}$. The desired scalar is a more specific matrix element.

Let $a_\alpha$ denote the constant input vector at the first channel $p=\alpha$, and put
$$
 b_\alpha=P_{K_\alpha}a_\alpha,\qquad
 c_\alpha=S^*\mathsf E_\alpha a_\beta=J_\beta b_\beta,\qquad
 A_\alpha=S^*|_{K_\alpha}.
$$
The last restriction is well defined since $\mathsf E_\alpha H^2$ is shift invariant. The expression for $c_\alpha$ follows by conjugating $P_-E_\beta^*a_\beta$, where $P_-$ keeps strictly negative powers of time, and multiplying by $\bar z$. From (3) of Twist with $p=\alpha$ one gets
$$
 (E_\alpha)_{\alpha,\beta}=\sqrt{\alpha\beta}\,C(z),
                 \qquad C(z)=z^2\Psi(z^{-2}).
$$
Thus with the scalar product linear in the second variable,
$$
 \begin{aligned}
    [z^{l+1}]C &= \frac{\langle b_\alpha,A_\alpha^l c_\alpha\rangle}
                      {\sqrt{\alpha\beta}}\qquad(l\ge0),\\
    \frac{|M|}{\pi}
       &=1-\frac1{\alpha\beta}\sum_{l\ge2}
                 \frac{l-1}{2}\,|\langle b_\alpha,A_\alpha^l c_\alpha\rangle|^2.
 \end{aligned}                                                       \tag{11}
$$

The two vectors in (11) have explicit spectral measures. On $K_\alpha$ let $P_n^\pm$ denote the projections at $\pm1/n$. Then
$$
 \boxed{\displaystyle
   \|P_n^- b_\alpha\|^2=
       \frac{n\alpha}{(n-\alpha)^2}
                   \left(\frac{(\beta)_n}{n!}\right)^2,\qquad
   \|P_n^+ b_\alpha\|^2=0 .}                                        \tag{12}
$$
For $c_\alpha$ switch the signs and use $\beta$ instead of $\alpha$. Indeed the resolvent in §4 on the vector $a_\alpha$ has scalar expectation
$$
       \frac1{1+\lambda/\alpha}
        +\frac{\lambda}{\alpha(1+\lambda/\alpha)^2}
                    \frac{r_\beta(\lambda)}{r_\alpha(-\lambda)}
$$
by (10) and $Q_\alpha(0)=\mathbf1$ in disk time. There is no pole at any positive integer. At $\lambda=-n$ the gamma quotient has residue $-n((\beta)_n/n!)^2$, by the gamma recurrence at integer shifts. Since the contribution of eigenvalue $-1/n$ to the resolvent has residue $n$ times its projection, this proves (12). All integer modes occur in $K_\alpha$.

For example this gives the exact vector norms
$
       \|b_\alpha\|^2=\frac{\Gamma(1+2\alpha)}{2\Gamma(1+\alpha)^2},
       \qquad
       \|c_\alpha\|^2=\frac{\Gamma(1+2\beta)}{2\Gamma(1+\beta)^2}.
$
Indeed the first weight in (12) is $\alpha((\beta)_{n-1}/(n-1)!)^2/n$. To sum, use the beta integral for $(\beta)_k/(k+1)!$ and $\sum_k(\beta)_k x^k/k!=(1-x)^{-\beta}$. The result is $\alpha\Gamma(2\alpha)/\Gamma(2-\beta)^2$. Both squared norms are $2/\pi$ at $\alpha=1/2$.

In particular (11) asks for transport from the positive to the negative spectral side under the backward shift. The ordinary spectral weights (12) give the complete input and output distributions for this transport. They do not evaluate its weighted square sum.
