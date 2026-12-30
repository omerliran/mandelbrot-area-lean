# A polynomial determinant at interior points of the Mandelbrot set

Informal argument for review, December 30, 2026. Write $dm=dA/\pi$. The data are the same two center lists as in [CenterTrace](CenterTrace.md). One polynomial in $z,\bar w$ has two useful limits. Outside $M$ divide it by $Q(z)\overline{Q(w)}$. Inside an attracting component divide by the single scalar $R$. The two limits are related by an exact product with a kernel formed from the exterior Faber polynomials. The reciprocal transform in the first limit has leading coefficient $|M|/\pi$. The interior limit also contains information from the other components, even at the center of the main cardioid.

## 1. Notation and main result

Take $P_0(z)=z$, $P_{j+1}=P_j^2+z$, $P=P_n$, $Q=P_{n-1}$, $d=2^n$, $R\to\infty$, $\log R=o(d)$. Use the disk chart $\phi$ of $U=\{|P|<R\}$ based at zero with positive derivative, and let $\psi=\phi^{-1}$. Write $B=P(\phi)/R$ and let $L$ be the Blaschke product of the zeros of $Q(\phi)$ with real coefficients. Use the Hardy space, $\Pi$ the projection onto $K=H^2\ominus L H^2$, $T_f$ multiplication by $f$ and $\mathsf H_f$ the Hankel matrix of its divided difference. Form
$$
     X=R\Pi T_B|_K=\Pi T_\phi|_K,\qquad
     Y=R\Pi\mathsf H_B|_K=\Pi\mathsf H_\phi|_K .
$$
The equalities use $RB-\phi=Q(\phi)^2$, as in [CenterTrace §§3 and 6](CenterTrace.md#3-what-the-quadratic-step-does). The characteristic polynomial of $X$ is $Q$, since the adjoint has the evaluation kernels as eigenvectors at the distinct points of the earlier list. Define
$$
 \boxed{\displaystyle
  K_n(z,w)=\det\big((X-z)(X-w)^*+Y Y^*\big).}                      \tag{1}
$$
This is a positive semidefinite kernel of degree $d/2$ in each variable $z,\bar w$, by the determinant of a Gram matrix or Cauchy–Binet. Its coefficients are real and algebraic at algebraic $R$ by [CriticalProduct §7](CriticalProduct.md). The diagonal is strictly positive. If $Q(z)\ne0$, the first summand is already positive definite. Otherwise the kernel of $(X-z)^*$ is spanned by the evaluation kernel $k$ at $a=\psi(z)$. Its conjugate in the coefficient basis also belongs to $K$ by reality. The pairing $\langle Y\bar k,k\rangle=\phi'(a)\ne0$ by the divided difference, so $Y^*$ does not kill $k$.

Set
$$
       C_z=(X-z)(X-z)^*,\qquad D_z=C_z+Y Y^* .
$$
For any component $J$ of $\operatorname{int}M$ let $\gamma:J\to\mathbb D$ be a disk coordinate. Put
$$
 B_J(z,w)=\frac{\gamma'(z)\overline{\gamma'(w)}}
                     {(1-\gamma(z)\overline{\gamma(w)})^2},
 \qquad
 r_J(z)=\frac{1-|\gamma(z)|^2}{|\gamma'(z)|}.
$$
These are the normalized Bergman kernel and conformal radius. All such components have charts by the kernel convergence argument of [CenterTrace §6.1](CenterTrace.md#61-the-disk-charts-at-different-components), which applies to any connected component of the interior by openness of the limit image. We use $B_M(z,w)=B_J(z,w)$ within a component and zero between different components.

Let $\Psi$ be the inverse exterior map of $M$, normalized at infinity by $\Psi(u)=u+O(1)$. Define $F_j$ and the kernel $L_M$ by
$$
 \log\frac{\Psi(u)-z}{u}=-\sum_{j\ge1}\frac{F_j(z)}j u^{-j},
 \qquad
 L_M(z,w)=\exp\sum_{j\ge1}\frac{F_j(z)\overline{F_j(w)}}{j}
                                  \quad(z,w\in\operatorname{int}M).
$$
This $L_M$ is the interior exponential transform with the convention of [Crossing](Crossing.md). We will verify convergence below.

Write $O=\mathbb C\setminus\partial M$, and take $q_n(z)=\sqrt R$ in $\operatorname{int}M$, $q_n(z)=Q(z)$ in the exterior. Locally uniformly on $O\times O$,
$$
 \boxed{\displaystyle
 \frac{K_n(z,w)}{q_n(z)\overline{q_n(w)}}\longrightarrow
   \begin{cases}
    \exp\displaystyle\int_M\frac{dm(c)}{(z-c)(\bar w-\bar c)}
                 &z,w\text{ exterior},\\[4pt]
    B_M(z,w)/L_M(z,w)&z,w\text{ interior},\\
    0&\text{otherwise}.
   \end{cases}}                                                       \tag{2}
$$
Consequently on the full interior, including pairs in different components, the limiting kernel times $L_M$ is exactly the Bergman kernel. The first limit is the reciprocal of the usual exterior exponential transform. Neither this statement nor the limits below need an assumption about the measure of the boundary.

## 2. A single small eigenvalue

For $z\in\operatorname{int}M$ set $a=\psi(z)$,
$$
  b(v)=\frac{v-a}{1-\bar a v},\qquad G=\frac{\phi-z}{b},
       \qquad h=\frac{Q(\phi)}{L},\qquad A=\Pi T_G|_K .
$$
Write $\delta=\operatorname{dist}(z,\mathbb C\setminus M)>0$ and $k_a(v)=\sqrt{1-|a|^2}/(1-\bar a v)$. Both $G,h$ are zero-free. On the circle $|G|\ge\delta$ and $|h|^2=|P(\phi)-\phi|\in[R-3,R+3]$, so the same bounds hold inside by the minimum and maximum principles. The following identities are exact:
$$
 \boxed{\begin{aligned}
   C_z&=A(1-p p^*)A^*,\qquad p=\Pi k_a,\qquad
             1-\|p\|^2=|L(a)|^2,\\
   |\det A|^2&=|h(a)|^2,\qquad
   \frac{\det(C_z+\lambda)}{\det(A A^*+\lambda)}
       =|L(a)|^2+\lambda\langle (A^*A+\lambda)^{-1}p,p\rangle .
 \end{aligned}}                                                      \tag{3}
$$
For the first line apply $T_bT_b^*=1-k_a k_a^*$ and use adjoint invariance of $K$ for analytic multiplication. For the determinant of $A$ evaluate $G$ at the disk points $a_i$ of the zeros $\alpha_i$ of $Q$. The product of the moduli of the numerators is $|Q(z)|$ and that of the denominators is $|L(a)|$ by symmetry of pseudohyperbolic distance. Continue at the zeros. The final equality follows by the rank-one determinant lemma whenever the inverse exists.

The compression of $T_{1/G}$ inverts $A$, so $A A^*\ge\delta^2$. All but the smallest eigenvalue $\kappa_n(z)$ of $C_z$ are therefore at least $\delta^2$. Every eigenvalue of $D_z$ is at least $\delta^2-o(1)$. Indeed
$$
 \Pi T_{\phi-z}^*T_{\phi-z}|_K-D_z
       =\Pi\mathsf H_\phi(1-\Pi)\mathsf H_\phi^*|_K\ge0
$$
has trace $o(1)$ by [CenterTrace §§1–3](CenterTrace.md). The full multiplication is bounded below by $\delta$ on the circle.

Here and below the estimates are uniform on compact subsets of each component. Since $|L(a)|=|Q(z)/h(a)|\le 2/\sqrt{R-3}$, the first line of (3) gives $\kappa_n(z)=O(1/R)$ by a trial vector in the direction $(A^*)^{-1}p$. At zero regularizer,
$$
    \langle(A^*A)^{-1}p,p\rangle=\|(A^*)^{-1}p\|^2
               =r_U(z)^{-2}+O(R^{-1/2}).
$$
In fact $\|k_a-p\|=|L(a)|$ and $T_{1/G}^*k_a=\overline{1/G(a)}\,k_a$, with $|G(a)|=r_U(z)$. Replacing zero by $-\kappa_n(z)$ changes this quadratic form by $O(1/R)$. Substitute that value in (3) to get
$$
    \boxed{\displaystyle R\kappa_n(z)
          =r_U(z)^2|Q(z)|^2\big(1+O(R^{-1/2})\big).}                 \tag{4}
$$
If $Q(z)=0$, then $\kappa_n(z)=0$ exactly. Denote by $\det_{\rm rest} C_z$ the product omitting the smallest eigenvalue whether or not it is zero. Equations (3)–(4) give
$$
           \frac{\det_{\rm rest} C_z}{R}
               =\frac{1+O(R^{-1/2})}{r_U(z)^2}
                      \ \longrightarrow\ \frac1{r_J(z)^2} .         \tag{5}
$$
Here $r_U(z)\to r_J(z)$ by kernel convergence. At an old center use the derivative in (3) at zero, which gives $\det_{\rm rest} C_z=|h(a)|^2/r_U(z)^2$ exactly since $p=k_a$. In particular at $z=0$ this product is $1/|L'(0)|^2$, as $Q'(0)=1$.

## 3. The determinant after removing the smallest eigenvalue

Put
$$
 \mathcal P_z(M)=\lim_{\rho\downarrow0}
       \left(\int_{M\setminus D(z,\rho)}\frac{dm(c)}{|c-z|^2}
                                                       +2\log\rho\right)
$$
for interior $z$. We claim
$$
 \boxed{\displaystyle
          \log\frac{\det D_z}{\det_{\rm rest} C_z}
                            \longrightarrow \mathcal P_z(M).}       \tag{6}
$$
More generally for every bounded sequence $\tau_n\ge0$,
$$
  \log\frac{\det(D_z+\tau_n/R)}
           {\prod_{j\ge2}(\lambda_j(C_z)+\tau_n/R)}
                            \longrightarrow \mathcal P_z(M),         \tag{7}
$$
using the eigenvalues in increasing order.

Here is an elementary argument. With $\Omega_{n,z}$ from [CenterTrace §7.4](CenterTrace.md#74-weak-convergence-of-the-radial-distributions), we have for $\lambda>0$
$$
   \log\frac{\det(D_z+\lambda)}{\det(C_z+\lambda)}
                  =\int_0^\infty\frac{\Omega_{n,z}(x)}{x+\lambda}dx.
$$
Fix $0<\eta<\delta^2$. By §2, on $[0,\eta]$ the function $\Omega_{n,z}$ is precisely $\mathbf1_{[\kappa_n(z),\eta]}$ for all large $n$. Thus the log ratio omitting the smallest factor of $C_z+\lambda$ equals
$$
      \log(\eta+\lambda)+
            \int_{\eta}^\infty\frac{\Omega_{n,z}(x)}{x+\lambda}dx.     \tag{8}
$$
This holds at $\lambda=0$ by continuity. When $\lambda=\tau_n/R$, the right side tends by weak convergence to
$$
         \log\eta+\int_{M\setminus D(z,\sqrt\eta)}
                           \frac{dm(c)}{|c-z|^2}=\mathcal P_z(M).
$$
There is no mass of the limiting measure at $\eta$. The argument works along every sequence of $z$ converging in the interior, by the uniform moment estimates and a common $\eta$. This proves (6)–(7).

For example for fixed $\tau>0$ this gives
$$
 \begin{aligned}
   \log\frac{\det(D_z+\tau/R)}{\det(C_z+\tau/R)}-\log R
      &=\mathcal P_z(M)-\log(\tau+r_J(z)^2|Q(z)|^2)+o(1),\\
 \frac{\tau}R\operatorname{Tr}
     \big((C_z+\tau/R)^{-1}-(D_z+\tau/R)^{-1}\big)
      &=\frac{\tau}{\tau+r_J(z)^2|Q(z)|^2}+o(1).
 \end{aligned}                                                        \tag{9}
$$
For the second identity differentiate (8) at finite $n$. The derivative is bounded uniformly because $\int\Omega_{n,z}\le m(U)$ and $\eta>0$. At $z=-1$ the trace in (9) including its prefactor has two limits, $1$ and $\tau/(\tau+1/16)$, since $r_J(-1)=1/4$ and $Q(-1)$ alternates between zero and $-1$. Discarding the one small eigenvalue gives the same limit at both parities in (7).

## 4. Recovering the full kernel

### 4.1. Diagonals

At any exterior $z$, multiplication by $1/(\phi-z)$ has bounded norm uniformly for large $n$ by escape. Its compression inverts $X-z$, so the support of the shift measure stays separated from zero. The same weak convergence with $1/x$ on the support gives
$$
        \log\frac{\det D_z}{|Q(z)|^2}\ \longrightarrow\
                                  \int_M\frac{dm(c)}{|z-c|^2}.
$$
At interior $z$, (5) and (6) give
$$
            \frac{\det D_z}{R}\ \longrightarrow\
                          \frac{\exp\mathcal P_z(M)}{r_J(z)^2}.        \tag{10}
$$
To identify this kernel, note for interior $z,w$ that
$$
  \sum_{j\ge1}\frac{F_j(z)\overline{F_j(w)}}j
    =\lim_{A\to\infty}
       \left(\int_{D(0,A)\setminus M}
              \frac{dm(c)}{(c-z)(\bar c-\bar w)}-2\log A\right).
                                                                        \tag{11}
$$
In fact on $1<|u|<A$ the Laurent derivative of $\log((\Psi(u)-z)/u)$ is orthogonal to $1/u$. Adding $1/u$ to the two derivatives and changing variables gives the integral in (11) with the outer cutoff $|\Psi^{-1}(c)|<A$. Replacing that by $|c|<A$ costs $O(1/A)$ by the expansion at infinity. Parseval first on smaller annuli gives convergence of the positive diagonal sums by the gap from $z$ to the exterior. Cauchy–Schwarz gives the off-diagonal identity, with locally uniform convergence by the continuous limits on the diagonal. Taking $z=w$ in (11) gives $-\mathcal P_z(M)$ since the outer cutoff can also be centered at $z$. In general the right hand side is
$$
       -\log(A_0^2-z\bar w)
         +\int_{D(0,A_0)\setminus M}
              \frac{dm(c)}{(c-z)(\bar c-\bar w)}
$$
for any fixed $A_0>2$, by expanding on the outer annulus. Use the branch real on the positive axis. This verifies the convention for $L_M$ and the claimed interior diagonal.

### 4.2. A direct test for different components

Local boundedness of the normalized kernels follows from the diagonal estimates and Cauchy–Schwarz. By normal families and uniqueness from the diagonal on a connected open set, this proves (2) within each component of $O$. Polarizing on one component does not determine entries between different components.

Take $w$ in an interior component $J$ and $z$ exterior or in another interior component. Let $D_{zw}$ denote the matrix inside (1). Its normalized version
$$
                     D_z^{-1/2}D_{zw}D_w^{-1/2}
$$
is a contraction since the matrices form a positive block Gram. Both inverse square roots are bounded uniformly by §2 and the exterior estimate. We will find unit vectors on which $D_{zw}$ tends to zero. Then the least singular value of the normalized matrix tends to zero too, by testing with the same vectors multiplied by $D_w^{1/2}$ and renormalized. Since every singular value is at most one, its determinant tends to zero, proving the missing case.

For this test replace $D_{zw}$ by
$$
              \Pi T_{\phi-w}^* T_{\phi-z}|_K.
$$
The difference is the same $o(1)$ positive error as in §2. Indeed $[T_{\phi-w}^*,T_{\phi-z}]=\mathsf H_\phi\mathsf H_\phi^*$ and $T_{\phi-w}^*$ preserves $K$. Use weighted composition by the disk automorphism that rebases $\phi$ at $w$ with positive derivative. Denote the new chart by $\phi_n^w$, its limit by $g$, and the new projection by $\Pi^w_n$. The projection converges strongly to the identity. To see it, in this chart the inner function is $Q(\phi_n^w)$ divided by a function of modulus at least $\sqrt{R-3}$. On each compact subdisk the numerator has modulus at most two eventually, since the image lies in $J$. Thus its adjoint multiplication tends strongly to zero, first on evaluation kernels and then by uniform boundedness on all of $H^2$.

Multiplication by $\phi_n^w$ tends strongly to multiplication by $g$. Indeed local convergence and the uniform Dirichlet bound on the charts imply $H^2$ convergence by the coefficient tail bound. Test on polynomials and use the uniform supremum bounds. The adjoints converge strongly as well by testing kernels. The compressed operators extended by zero therefore tend strongly to
$$
                          T_{g-w}^* T_{g-z}.
$$
Since $z$ has positive distance to $J$, the function $1/(g-z)$ is bounded. It is a nonzero kernel vector of this limit, because $g(0)=w$. Project it by $\Pi_n^w$ and normalize. This gives the asserted test vectors and proves (2).

## 5. Two balances and the missing coefficient

For the main cardioid $J_1$ and the period-two disk $J_2$ the balances at their centers are
$$
 \begin{aligned}
    \log L_M(0,0)+\int_{M\setminus J_1}\frac{dm(c)}{|c|^2}
          &=\log 3,\\
    \log L_M(-1,-1)+\int_{M\setminus J_2}\frac{dm(c)}{|c+1|^2}
          &=\log16 .
 \end{aligned}                                                       \tag{12}
$$
Indeed $\log L_M(z,z)=-\mathcal P_z(M)$. For a disk of radius $r$ its finite part at its center is $2\log r$. For the cardioid use $g(v)=v(1-v/2)/2$. The logarithmic derivative $g'/g$ is the sum of $1/v$ and the derivative of $\log(1-v/2)$, orthogonal on circular annuli. The latter contributes $\sum_{k\ge1}4^{-k}/k=\log(4/3)$. The cutoff $|g(v)|>\rho$ can be replaced by $|v|>2\rho$ with $o(1)$ error, so $\mathcal P_0(J_1)=\log(4/3)-2\log2=-\log3$.

The coefficient of $z^{-1}\bar w^{-1}$ in the exterior limit is $m(M)$. At finite $n$ the corresponding coefficient of $K_n(z,w)/(Q(z)\overline{Q(w)})$ is $\operatorname{Tr}(YY^*)$ by factoring out both shifts. Thus (1) contains the two-list area trace. Formula (12) couples an exterior series to all the other components, but each balance still includes an unknown weighted integral. We have no independent evaluation of the area coefficient.

## 6. Testing a shortcut through the origin

Do the limiting data at $z=0$ suffice if we also impose an increasing number of genuine quadratic steps and agreement with every fixed Taylor coefficient at zero? The following two families give the same data there and different limiting areas. They have different starting polynomials from the actual Mandelbrot sequence.

Fix a rational $r$ with odd denominator, smaller than and sufficiently close to one. Use $l=2$ and $l=4$, separately. Set
$$
       a_l=\sqrt{1-r^l},\qquad A_l(z)=z^l-a_l,\qquad
                       K_l=\{|A_l|\le1\}.
$$
Take $d=2^n$, $R=d$, $h_n\to\infty$ integral with $2^{h_n}=o(\log R)$ and $N=d/(2^{h_n+1}l)$, eventually integral. Form
$$
   W_0=A_l^N+z-(-a_l)^N,\qquad W_{j+1}=W_j^2+z,\qquad
                       Q=W_{h_n},\qquad P=Q^2+z.
$$
The degrees are $d/2,d$ as required. Every $W_j$ vanishes at zero with derivative one. Since $W_0-P_{n-1-h_n}$ starts in degree at least two and each squaring increases the order of agreement by at least one, $Q-P_{n-1}=O(z^{h_n+2})$ at zero and $P-P_n=O(z^{h_n+3})$. These statements concern the unmodified $P_i$ on the subtracted side. The lists are simple since the coefficients are integral at primes above two and the derivatives reduce to one.

### 6.1. The upper domains

On $K_l$ we have $|W_j|\le\exp(C2^j)$ by induction from a uniform bound for $W_0$. Thus $K_l\subset U$ eventually and $\sup_{K_l}|Q|^2/R\to0$. On compact sets disjoint from $K_l$ the values of $|A_l|$ are uniformly separated above one, so $|P|$ grows exponentially in $d$. For $|z|\ge3$ the initial value and derivative are large by $|A_l|\ge |z|^l-1$ and subsequent values and derivatives grow by the recurrence. Hence $U$ lies in $|z|<3$.

On $|z|\le3$ with $|P|\ge R/2$, the modulus of $W_0$ tends uniformly to infinity. Indeed any bounded initial value gives $|P|\le\exp(C2^{h_n})=o(R)$. Thus $|A_l|>1$, $|z|\ge(1-a_l)^{1/l}$ there and
$$
             |W_0'|\ge N l |z|^{l-1}|A_l|^{N-1}-1\to\infty.
$$
The later derivatives and values remain large. This proves regularity and absence of critical points on and above the level, giving one chart by the polynomial covering at infinity. The domains converge in area and kernel at zero to $K_l$ and its interior.

The elementary projection estimate [CenterTrace (7)](CenterTrace.md#3-what-the-quadratic-step-does) works with the bound on $\sup_{K_l}|Q|^2/R$ in place of the bounded orbit estimate. In particular (4) of that note gives vanishing projection loss for every fixed polynomial of the chart, since its physical derivative is uniformly bounded on $U$. Thus the moment convergence in §7 there holds here too, using $o(1)$ instead of the quantitative error. The determinant argument above at zero now applies without change.

### 6.2. Matching all origin normalizations

The chart of $\operatorname{int}K_l$ at zero and its logarithmic energy are
$$
  \phi_l(v)=\frac{rv}{(1-a_l v^l)^{1/l}},\qquad
  \int_{\mathbb D}|(\log(\phi_l/v))'|^2dm
                   =-\frac1l\log(1-a_l^2)=-\log r .
$$
Indeed $A_l(\phi_l)=(v^l-a_l)/(1-a_l v^l)$ and rotation by $l$th roots of unity gives univalence and properness. The energy follows by power series. As in §5 the finite part at zero is $2\log r$ plus this energy, hence $\log r$. Both sets have capacity one by their monic lemniscates. We obtain the same four limits
$$
 \frac{\det D_0}{R}\to\frac1r,\qquad
 \frac{\det_{\rm rest} C_0}{R}\to\frac1{r^2},\qquad
 \frac{\det D_0}{\det_{\rm rest} C_0}\to r,\qquad
 \log L_{K_l}(0,0)=-\log r .
$$
Both regularized quantities in (9) also have identical limits at zero. In contrast, writing $r=1-\gamma$, the disk area formula gives
$$
 m(K_l)=r^2\sum_{j\ge0}(lj+1)
       \left(\frac{(1/l)_j}{j!}\right)^2 a_l^{2j}
        =1-(1-1/l)\gamma+O_l(\gamma^2).
$$
Here $(x)_j=x(x+1)\cdots(x+j-1)$ with empty product one. These areas differ for all sufficiently small positive $\gamma$. Thus even a growing final part of the recurrence, together with the local data tested above, leaves the limiting area undetermined among such families. This test imposes no obstruction on an identity specific to the full orbit from $P_0=z$.

### 6.3. Exact matrix checks

[The test script](check_center_trace.py) checks (3), the product with the zero eigenvalue omitted and the exterior leading coefficient for the univalent chart $v+v^2/3$ and rational old lists of sizes one through eight. The polynomial $Q$ for these algebra tests is monic with zeros the physical images of the list. They check the identities for the compressed chart and make no assumption that this example comes from the dynamical recurrence.
