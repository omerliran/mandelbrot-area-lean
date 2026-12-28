# Which marked point gives ordinary area?

Informal proof for review, December 28, 2026. [Spectrum](Spectrum.md) gives the same spectral laws at every angular exponent. We prove that the laws persist if we move the marked dynamical point through an entire circle. We also compute which mass averaging over these marks recovers, including for averages over finite preimage sets. It differs strictly from ordinary area. The singular behavior close to the critical mark is treated in [Rays](Rays.md).

## 1. The angular family

Use the indexing of [Spectrum](Spectrum.md) for arbitrary twists, including its constant sign coordinate. For every $|\eta|=1$ move the marked point from $c$ to
$$
 \mathcal W=W/\eta,\qquad Y_\eta=\psi_c(\mathcal W),\qquad
 H_\eta(v)=\frac{Y_\eta-\psi_c(-\mathcal W v)}{\mathcal W},
 \qquad q_{\eta,\sigma}=\frac{Y_\eta-X_\sigma}{\mathcal W}.
$$
The **underlying dynamics and parameter uniformization remain the actual ones**. At $\eta=1$ the mark is exactly $c$. In general the first angular entry of the twisted matrix becomes
$$
 (E_{\alpha,\eta})_{\alpha,\beta}=\sqrt{\alpha\beta}\,C_\eta(z),
 \qquad C_\eta=Y_\eta/\mathcal W,\quad z=1/w,\quad W=w^2,\quad
 \beta=1-\alpha .
$$
Write $\mathcal A(C)=\sum_{l\ge0}(1-l/2)|[z^l]C|^2$ whenever absolutely convergent.

For **every rotation** we have the following agreements with the critical case.

* For every twist the gamma factors, compact spectra, absence of kernel, spectral measures of constant-time inputs and endpoint spectral weights of Spectrum are unchanged.
* More strongly, for each twist there is a unitary identifying the operator $L_\alpha$, the map $V=T_\alpha|_{\text{constant time}}$ on the full sign space, and all the marked constant-time angular vectors simultaneously. In particular it identifies the pair $L_\alpha,L_\alpha-VV^*$ and the two resolvents in Spectrum (10). The unitary is allowed to depend on the twist.

Nevertheless the scalar varies, as the following angular average shows. Put $a=|M|/\pi$.
$$
 \boxed{\quad
 \int_{|\eta|=1}\mathcal A(C_\eta)\,\frac{|d\eta|}{2\pi}
       =\nu(M)\ \le\ \frac{503}{1152}
       <\frac7{16}\ \le\ \mathcal A(C_1)=a .
 \quad}                                                             \tag{1}
$$
Here $\nu(M)$ is the horizontal moment of [PairLog](PairLog.md) §6. In particular the full spectral statements above with all the twists and their constant-time data are insufficient. The nontrivial rotations need not satisfy the critical identity $Y_\eta=c$, and the identifying unitary need not intertwine the time shifts.

### 1.1. The rotated factorization

Use $e^{iu}=-\mathcal W e^{i\theta_\eta}$, so $\theta_\eta$ is the representative of $\theta+\arg\eta$ in $(-\pi,\pi)$. The sign coding of the dynamical point is unchanged. At exterior times, the marked point $Y_\eta$ has height $2\log|w|$, exactly as $c$ did. The large-radius expansion is $Y_\eta=\mathcal W+O(1)$ uniformly in $\eta$ by the area theorem for the chart above the top critical level (or the Laurent recurrence on that chart). Thus $q_{\eta,\sigma}(\infty)=1$ and $H_\eta(v)$ has the very same limiting function $1+v$. The formulas of [Twist](Twist.md) for the angular powers, the eigenvectors, and their values at infinity carry over unchanged with these substitutions. For each fixed $\eta$ the function $C_\eta$ is bounded analytic in disk time by the exterior chart and the escape bound. Thus $Y_\eta$ has a radial limit almost everywhere, and this limit belongs to the limiting filled set by continuity of the Green function and $g_c(Y_\eta)=2\log R$, $R=|w|$. This is all that is required for the limiting angular map $H_\eta$ to omit zero on the open exterior. In particular one need not identify a boundary value of the dynamical map along a prescribed exceptional ray.

In more detail, the kernel lifts of [Twist](Twist.md) §2 use the same large-$R$ model $1+(\rho/R^2)e^{i\theta_\eta}$, now by the expansion of $Y_\eta$. An unbroken ray avoids $Y_\eta$ off the single indicated angle. At small heights the same disk estimates against the independent dynamical point apply uniformly to this moving mark. For comparison at fixed stopping height, if the mark is also changing with $R$, work on the set of parameter angles where its just-identified radial limit exists, and use convergence on each compact ray segment above the motion, followed by the final short-segment estimate. No additional distribution of the limiting mark is needed. For the nonempty columns of Spectrum §3 the second dynamical point in the lifted kernel has height at most $\log R$, hence never equals $Y_\eta$. All the bounds on the two log lifts and on the normalized gap are unchanged. The difference of the exponent-one kernel and the ordinary gap kernel again has constant output, so its transpose again vanishes on the mean-zero inputs. Thus the nonempty columns have the same values at zero in disk time.

In the triangular computation of Spectrum §2 only the constant column of $W(\lambda)$ is changed, to $e^{i\lambda\theta_\eta}$. The mean-zero compression of the twisted inverse derivative remains exactly $B$, since moving the angular cut changes the ordered-sign kernel by a sum of a function of the first angle and a function of the second. The action on the constant column by $I-\lambda B_{\alpha,\eta}$ has the same constant value as before by the rotated angular basis. The twisted powers in the resolvent on the constant have their original values at zero by $q_{\eta,\sigma}(\infty)=1$ and $H_\eta(v)\to 1+v$ there. Thus all the diagonal factors and all the values of the dressed columns at disk time zero are unchanged. At an integer pole $n=2^h q$, $q$ odd, the paired relation (9) of Spectrum now has an additional factor $\eta^n$ on the right for the empty word, because $e^{in\theta_\eta}=\eta^n e^{in\theta}$. This is a unimodular scalar and drops out of the subtraction of the two Hardy projections. Consequently the whole multiplicity calculation, (10) and the proof of absence of kernel carry over. The endpoint weights in (12) there carry over as well.

### 1.2. Matching more than the eigenvalues

Let $H_0$ embed time constants into the angular channel Hardy space, and let $I_0$ denote the corresponding sign embedding. Suppress the subscript on $T=T_\alpha,L=L_\alpha$. Then $V=T I_0$. In addition to the compressed resolvent $V^*(I-\lambda L)^{-1}V$ from Spectrum (10), we know
$$
 \begin{aligned}
 V^*(I-\lambda L)^{-1}H_0
     &=D(\lambda)\,Y_\alpha(0)^{\mathsf T *}
                  (I+\lambda D_\alpha)^{-1},\\
 H_0^*(I-\lambda L)^{-1}H_0
     &=(I+\lambda D_\alpha)^{-1}
       +\lambda(I+\lambda D_\alpha)^{-1}Y_\alpha(0)^{\mathsf T}
           D(\lambda)Y_\alpha(0)^{\mathsf T *}(I+\lambda D_\alpha)^{-1}.
 \end{aligned}                                                       \tag{2}
$$
Here $D(\lambda)$ is the diagonal operator of Spectrum (10), and $Y_\alpha(0)^{\mathsf T *}$ means the adjoint of the transpose. Indeed use the resolvent formula for $(I-\lambda L_\alpha)^{-1}$ after (8) of Spectrum. The identity $T^* H_0=I_0 Y_\alpha(0)^{\mathsf T *}$ removes the time operator from the exterior factors. All these matrix-valued functions are independent of the rotation.

Taking residues gives the complete Gram matrices of the projections of the two sets of vectors onto each eigenspace. The corresponding projected spans therefore have an isometry sending every labeled vector to its counterpart. On the compact part, finite-dimensionality and equality of multiplicities give an extension to a unitary on every eigenspace. On the copy of $E_\alpha H^2$ each channel has infinite countable multiplicity. Its projection of $V$ has rank at most one by $\mathsf E_\alpha^*T=\mathsf Y_\beta^*$ on constants, and the same holds for $H_0$ because $\mathsf E_\alpha^*$ sends constants to constants. The complements on both sides are still countably infinite dimensional. There is no kernel. Taking direct sums gives the asserted joint unitary equivalence.

## 2. The strict scalar separation

Write $\psi_c(u)=u+\sum_{k\ge1}b_{2k-1}(c)u^{-(2k-1)}$ and
$$
       g_k(z)=z^{2k}b_{2k-1}(\Psi(z^{-2})),\quad
       S_k=\|g_k\|_{H^2}^2,\quad D(g)=\sum_l l|[z^l]g|^2,\quad
       h_k=\int_M|b_{2k-1}'|^2\,dm,\quad dm=dA/\pi .
$$
Then
$$
 C_\eta=1+\sum_{k\ge1}\eta^{2k}z^{2k}g_k,\qquad
 D(g_k)=2k S_k-2h_k,\qquad
 \sum_{k\ge1}(2k-1)S_k=1 .
$$
The first identity follows on compact time disks by the convergent exterior series. The second is the polynomial area formula (integrate the squared derivative over the interior of $\Psi(|W|=r)$ and let $r\downarrow1$) and the last is the dynamical area theorem with equality at almost every landing. In particular $\sum_k D(z^{2k}g_k)<\infty$. Parseval in $\eta$ thus gives finite time Dirichlet norm almost everywhere and
$$
   \int\mathcal A(C_\eta)
    =1+\sum_k \left((1-k)S_k-\tfrac12 D(g_k)\right)
    =\sum_k h_k=\nu(M),
$$
where the last equality is [PairLog](PairLog.md) §6.

For the strict inequality put $U=z X(w,\sigma)$ and $U_l=[z^l]U$. The radial potential formula for $\mathbb E|X|^2$ gives
$$
       2\nu(M)=\sum_{l\ge0}(1-l)\mathbb E|U_l|^2
              =1-\sum_{l\ge2}(l-1)\mathbb E|U_l|^2 .
$$
Here $X$ denotes the bounded orbit selected by the signs in [LinearCuts](LinearCuts.md). Indeed $\mathbb E|X|^2$ is the potential $K$ in [PairLog](PairLog.md) §6 with $\nu=\Delta K/(4\pi)$, and the angular radial mean of $K(\Psi(w^2))$ is $\sum_l\mathbb E|U_l|^2 R^{2-2l}$. Its derivative in $\log R$ tends to $4\nu(M)$ by Green's formula. The initial value is $U_0=i\sigma_0$, and from $U^2=zU(S\sigma)-C_1(z)$ the coefficient of the longest Walsh word $\sigma_0\cdots\sigma_l$ in $U_l$ has modulus $2^{-l}$. To see this, every lower coefficient uses only signs through its own index. Only $zU(S\sigma)$ on the right can supply the final sign after isolating $2i\sigma_0 U_l$. The coefficient at degree two is
$$
              U_2=-i\sigma_0/8-i\sigma_0\sigma_1\sigma_2/4
$$
by $C_1=1-z^2/2+O(z^4)$. Counting the shorter word there in addition yields
$$
    2\nu(M)\le1-\sum_{l\ge2}(l-1)4^{-l}-1/64
              =1-\frac19-\frac1{64}=\frac{503}{576}.
$$
The main cardioid and the period-two disk already give $a\ge3/8+1/16$. This proves (1).


## 3. Finite algebraic marks, and which scalar their averages actually sum

The rotation test in §1 can be made on exact finite algebraic covers. In fact if $D=2^m$, then
$$
 \boxed{\quad
 \lim_{m\to\infty}\frac1D\sum_{\eta^D=1}\mathcal A(C_\eta)
    =\lim_{m\to\infty}\frac1D\sum_{\eta^D=-1}\mathcal A(C_\eta)
    =\nu(M)<a .
 \quad}                                                             \tag{3}
$$
In particular the strict separation occurs among actual finite algebraic marks at every sufficiently high primitive dyadic order.

First, each Taylor coefficient of $C_\eta$ is a polynomial in $\eta$ by §2. The quantity $\mathcal A(C_\eta)=1-\sum_{\ell\ge3}(\ell/2-1)|[z^\ell]C_\eta|^2$ is therefore upper semicontinuous, possibly $-\infty$ at this stage. Already (1) gives a nonempty open arc on which it is strictly less than $a$. Taking any finite truncation, averaging on the $D$th roots and then taking the truncation to infinity proves that the upper limit of the first average in (3) is at most $\nu(M)$. No boundary regularity in $\eta$ is needed.

For $\eta^D=1$, in the exterior the points $Y_\eta$ are precisely the distinct roots of
$$
                       f_c^m(y)=P_m(c),\qquad P_m(c)=f_c^m(c).
$$
This uses the exterior chart at height $2\log|w|$ and the fact that raising the coordinate $\mathcal W$ to $D$ removes $\eta$. On the whole parameter plane define
$$
      K_m(c)=D^{-1}\sum_{f_c^m(y)=P_m(c)} |y|^2,\qquad
      \nu_m=\Delta K_m/(4\pi).
$$
The sum counts multiplicities. This is a continuous subharmonic function by the local analytic roots away from the finite discriminant and removable singularities for bounded subharmonic functions. In the exterior parameter coordinate $W$, the angular mean at radius $r>1$ is
$$
       \frac1D\sum_{\eta^D=1}\sum_{\ell\ge0} r^{2-\ell}|[z^\ell]C_\eta|^2.
$$
Its log-radius derivative tends to $2\nu_m(M)$ by Green's formula. The negative terms increase in absolute value as $r\downarrow1$ and the positive part is finite. Thus every individual Dirichlet sum is finite and
$$
                     \frac1D\sum_{\eta^D=1}\mathcal A(C_\eta)=\nu_m(M).  \tag{4}
$$

It remains to prove the lower limit. On the hyperbolic locus $\mathcal H$ we have $K_m\to K$ in local $L^1$, $K$ as in [PairLog](PairLog.md) §6. Here is an elementary proof which needs only attraction of the critical orbit and discards the countably many preperiodic parameters. For fixed such $c$ the closure of the forward orbit of $c$ is disjoint from its negative. Indeed the limit set is a nonzero cycle with no pair of opposite elements, by injectivity on that cycle. A finite orbit point equal to the negative of a cycle element would map to the cycle, and a pair of opposite finite orbit points would likewise give eventual periodicity. Thus all the numbers $-P_j(c)$ stay a common positive distance from all critical values of all the iterates, which are among the $P_k(c)$.

Each disk of sufficiently small fixed radius $\delta>0$ about $-P_j(c)$ therefore has $2^j$ analytic inverse branches under $f_c^j$, uniformly bounded by a common escape radius. On the concentric disk of half that radius the branch derivatives are bounded by a constant depending only on $c,\delta$ by Cauchy's estimate. Consequently
$$
 m_{\rm plane}\{y:|f_c^j(y)+P_j(c)|<\epsilon\}
                         \le C(c)\,2^j\epsilon^2,\qquad 0<\epsilon<\delta/2 .
$$
Use $\epsilon_j=\exp(-2^{j/2})$ and Borel-Cantelli. By
$$
       f_c^m(y)-P_m(c)=(y-c)\prod_{j=0}^{m-1}(f_c^j(y)+P_j(c))
$$
we obtain for almost every bounded-orbit $y$
$$
               2^{-m}\log|f_c^m(y)-P_m(c)|\longrightarrow0 .
$$
Indeed the lower bound before normalization is $-O(2^{m/2})$ up to a finite initial contribution, and the unnormalized log is bounded above there. On the escape set the limit is $g_c(y)$ directly. These normalized log potentials converge in local $L^1(dA_y)$ by uniform integrability, since each is an average of logarithms with poles in a common bounded disk, with uniformly bounded local squared integrals. Taking Laplacians gives weak convergence of the root probabilities to the equilibrium law. Their supports are uniformly bounded, so their second moments converge. Dominated convergence in the parameter gives the claimed local $L^1$ statement.

In particular $\nu_m\to\nu$ weakly against compactly supported tests in $\mathcal H$. Positivity implies $\liminf\nu_m(M)\ge\nu(\mathcal H)=\nu(M)$ by the no-residual assertion in [PairLog](PairLog.md) §6. This matches the preceding upper limit. Subtracting the average at $D$ from twice the average at $2D$ proves the second identity of (3). Thus an exact finite preimage average genuinely removes the angular interactions, but the discarded interaction is nonzero for this problem and the isolated mark cannot be replaced by that average.
