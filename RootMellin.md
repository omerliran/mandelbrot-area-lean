# The Mellin matrix of the centers and the area

Informal mathematics, December 27, 2026. Write $P=P_n=f_c^n(0)$, $D=2^{n-1}$, $a=|M|/\pi$, $dm=dA/\pi$. Let $z_i$ be the $D$ roots of $P$. On mean-zero vectors use the matrix
$$
 E_n(\lambda)[u,v]=\frac{\lambda}{D^2}\int_\mathbb C
  |P(c)|^{2\lambda/D}
      \left(\sum_i\frac{u_i}{c-z_i}\right)
      \overline{\left(\sum_j\frac{v_j}{c-z_j}\right)}\,dm(c),
                  \qquad 0<\Re\lambda<1.                          \tag{1}
$$
The norm on these vectors is the mean square norm. Thus the identity pairing is $\sum_i u_i\bar v_i/D$. Matrix entries of forms are linear in the first input. We will also use the functions $\Psi(w)=w+b_0+\sum_{k\ge1} b_k w^{-k}$ mapping the exterior unit disk onto the exterior of $M$, and $g$ equal to $\log|\Psi^{-1}|$ there and zero on $M$.

**Result.** After matching the roots with external angles, $E_n-I$ converges in Hilbert–Schmidt norm to $E-I$ locally uniformly in the strip. In the ordered Fourier modes $+j,-k$ for $j,k\ge1$, the limiting matrix has the factorization
$$
 E(\lambda)=
 \begin{pmatrix}I&\lambda G\\0&I\end{pmatrix}
 \begin{pmatrix}I+\lambda S&0\\0&(I-\lambda S)^{-1}\end{pmatrix}
 \begin{pmatrix}I&0\\\lambda G&I\end{pmatrix},\qquad
 S_{jj}=\frac1j,                                                   \tag{2}
$$
where $S$ is diagonal and $G$ is the real symmetric Grunsky matrix in the normalization
$$
         F_j(\Psi(w))=w^j+j\sum_{k\ge1}G_{jk}w^{-k}
$$
for the Faber polynomials $F_j$. In particular $G_{1k}=b_k$.

We obtain
$$
 \lim_{T\to\infty}\frac{E_{+1,+1}(\sigma+iT)}{\sigma+iT}=a,
       \qquad 0<\sigma<1.                                         \tag{3}
$$
The issue is that the two triangular factors carrying the whole dependence on the shape cancel from the natural determinant. Even the complementary parameter identity holds for any real symmetric $G$ in (2). We make these cancellations explicit.

## 1. Estimates at the centers

The roots are simple by reduction modulo two. They are centers of periods dividing $n$, all in $M$. We use the estimates
$$
         |\log|P'(z_i)||\le C n,\qquad
          \min_{i\ne j}|z_i-z_j|\ge e^{-C n}.                     \tag{4}
$$
Indeed if $z_i$ has exact period $p\mid n$, $P_n'(z_i)=P_p'(z_i)$ by the zero dynamical derivative. The multiplier derivative there is
$$
             2 P_p'(z_i)\prod_{\ell=1}^{p-1}2P_\ell(z_i).
$$
The [inverse multiplier chart](MultiplierSheets.md) is bounded by 2 on the unit disk, so the derivative of the multiplier has modulus at least $1/2$. This gives the lower derivative bound. For $|c-z_i|\le 10^{-n}$ the difference of critical orbits through time $n$ is at most $6^n|c-z_i|$ by induction. Hence $P$ stays bounded there. Cauchy's estimate gives the upper bound and a second derivative bound $e^{Cn}$ on the half disk. Taylor's formula gives separation.

For $|c|\le 4$, put $g_n(c)=D^{-1}\log^+|P_n(c)|$. The bound
$|\log^+|x^2+c|-2\log^+|x||\le C$ gives uniform convergence to $g$ with error $O(D^{-1})$ by telescoping. The identification follows from the escape criterion and uniqueness of the Green function. For $z\in M$ we have
$$
       g(c)\le C|c-z|^\eta\qquad(|c-z|\le1),
                     \quad \eta=\log 2/\log 10 ,
$$
by using the orbit comparison above for the last $n$ with $|c-z|\le10^{-n}$. Thus for $0<r<1$ Jensen's formula applied to $P(c)/(c-z_i)$ on the disk of radius $r$ gives
$$
 \frac1D\#\{j\ne i: |z_j-z_i|<r/2\}
   \le C\left(r^\eta+\frac{n+|\log r|}{D}\right).                  \tag{5}
$$
In particular the squares of the logarithms of pair distances are uniformly integrable off the diagonal for the empirical measure, even with one root fixed. Indeed the log distance on the small side is at most $Cn$ by (4), and (5) bounds its tail at $s\ge1$ by $C(e^{-\eta s}+n/D)$ up to that cutoff.

Here is a quantitative matching to external angles. The untruncated potentials satisfy, on each fixed bounded disk,
$$
         \|D^{-1}\log|P|-g\|_{L^1}\le C n/D.                       \tag{5a}
$$
For the positive part use the preceding telescoping estimate, enlarging its fixed disk if needed. For the negative part take $r_n=\exp(-C_1n)$ with $C_1$ sufficiently large. On each disk of that radius about a root $z_i$, Taylor's formula gives
$$
       P(c)=(c-z_i)P'(z_i)(1+O(e^{-n})).
$$
A disk of values of radius $\exp(-C_2 n)$ for a larger $C_2$ has one inverse in each root disk by Rouché's theorem. All sheets are accounted for, so outside the disks $\log^-|P|\le C_2n$. Inside, the integrals of the pole logarithms contribute in total $O(D n r_n^2)$ before division by $D$.

Write $d\omega$ for probability arc measure and $\mu=\Psi_*\omega$ using radial boundary values. The logarithmic potential of $\mu$ is $g$ in local $L^1$. Indeed for $r>1$, Jensen's formula on the function $v(\Psi(1/v)-c)$ gives
$$
          \int\log|\Psi(rw)-c|\,d\omega(w)=\max(\log r,g(c)).
$$
Let $r$ decrease to one, using continuity of translations of the locally integrable logarithm and boundedness of $\Psi$ near the circle.

Consequently we can match the roots to the $D$ equal consecutive arcs of the circle so that the resulting step function $z^{(n)}$ satisfies
$$
              \int |z^{(n)}-\Psi|\,d\omega\le C\sqrt{n/D}.          \tag{5b}
$$
To see this, test the difference of the empirical root measure and $\mu$ on a function of Lipschitz constant one, taken zero at the origin. Cut it off outside radius 4 while preserving it inside radius 3, and smooth at radius $h<1$. This costs $O(h)$ on the supports and bounds its smoothed Laplacian by $C/h$. Apply (5a) by parts using $\Delta\log|c|=2\pi\delta_0$. The result is $O(h+n/(Dh))$. Take $h=\sqrt{n/D}$.

Replace $\Psi$ by its means on the arcs. The squared $L^2$ error is $O(1/D)$ by averaging the translation estimate
$$
        \|\Psi(e^{it}\cdot)-\Psi\|_2^2
              \le C |t|\left(1+\sum k |b_k|^2\right)
$$
over $|t|\le 2\pi/D$. Thus the two equal-weight lists of arc means and roots match on all unit Lipschitz tests up to $C\sqrt{n/D}$. By finite transport duality and the permutation description of doubly stochastic matrices, they admit a matching with that mean distance bound. Equivalently in the assignment dual with $u_i+v_j\le |x_i-y_j|$, the test $f(x)=\min_j(|x-y_j|-v_j)$ satisfies $f(x_i)\ge u_i$ and $f(y_j)\le-v_j$. This gives (5b) by the triangle inequality. The construction needs no uniqueness of external access.

## 2. The diagonal and the continuum operator

Use the root matching to identify vectors with step functions, and extend the difference from the identity by zero on the orthogonal complement. Take mean-zero bounded functions $u,v$. Put
$$
      f_u(c)=\int\frac{u(w)}{c-\Psi(w)}\,d\omega(w).
$$
The continuum formula is
$$
 E(\lambda)[u,v]=
       \int u\bar v\,d\omega+
          \lambda\int_{\mathbb C}e^{2\lambda g(c)}
                                f_u(c)\overline{f_v(c)}\,dm(c).    \tag{6}
$$
The identity in (6) is contributed by the diagonal terms, despite their support tending to a set of measure zero in the product of circles.

For the proof use
$$
       h_z(c)=\frac1{c-z}-\frac{\mathbf1_{|c|>4}}c,\qquad
 K_n(z,y)=\lambda\int_\mathbb C
            |P|^{2\lambda/D}h_z(c)\overline{h_y(c)}\,dm(c)
$$
at pairs of roots. The subtraction does not affect the form on mean-zero vectors. The step kernel of (1) is $K_n(z_i,z_j)$ before compression to mean zero. The tail at infinity is uniformly integrable locally in the strip since $|P(c)|^{1/D}\le |c|+2$ and $h_z(c)=O(|c|^{-2})$ for $|c|>4$.

In fact, for fixed $0<\sigma<1$ and $0<\Re\lambda\le\sigma$ there is a bound
$$
 \left\|\frac{E_n(\lambda)-I}{\lambda}
             -\frac{E(\lambda)-I}{\lambda}\right\|_{\rm HS}
       \le C_\sigma \left(\frac{n(1+|\lambda|)}D\right)^\kappa
              \quad\text{if } b=\frac{n(1+|\lambda|)}{D}\le1       \tag{6a}
$$
for an absolute $\kappa>0$. As above the finite difference from identity is extended by zero.

Here are details. For $i=j$ take the small ball of radius $r_n$ from (5a). Its contribution to $K_n(z_i,z_i)$ is
$$
     D |P'(z_i)|^{2\lambda/D}r_n^{2\lambda/D}+O(|\lambda| e^{-n})
          = D+O(n|\lambda|).
$$
For the first error use
$P(c)=(c-z_i)P'(z_i)(1+O(e^{-n}|c-z_i|/r_n))$
by the same Taylor bound. The extra linear factor in distance makes the error integral uniform even near $\Re\lambda=0$. The rest contributes $O(n|\lambda|)$ by the uniform bound for the weight on $|c|\le4$. After subtracting the identity kernel $D\mathbf1_{i=j}$ and dividing by $\lambda$, the diagonal cells contribute $O(n/\sqrt D)$ in Hilbert–Schmidt norm.

For $z\ne y$ on $M$ the normalized kernel satisfies
$$
          |K_n(z,y)/\lambda|\le C_\sigma(1+|\log|z-y||).
$$
Indeed integrate on disks of radius $|z-y|/2$ around the two poles. On the complement in a bounded disk use half the sum of the squared pole kernels. The same estimates hold for the limiting kernel with weight $e^{2\lambda g}$ and even with absolute values inside the integral. By (4) and (5), the off-diagonal step kernels are uniformly bounded in $L^4$ on the product of circles, since the fourth logarithmic moment of distances is $O(1+n^5/D)$. The same follows for the limiting kernel by (5b) and truncation.

Take $s=b^{1/32}$ small. Discard the diagonal cells, pairs of roots at distance $<4s$ and pairs where either matching error exceeds $s^8$. Their total measure is
$$
       O(D^{-1}+s^\eta+(n+|\log s|)/D+s^{-8}\sqrt{n/D})
                     =O(s^\eta)
$$
by (5) and (5b). The $L^2$ cost for the limiting and off-diagonal kernels on this exceptional set is $O_\sigma(s^{\eta/4})$ by the fourth moment bound.

For all other pairs compare the normalized kernels pointwise. In the disk $|c|\le4$, excise disks of radius $2s^2$ around the roots in that pair. In these disks one denominator is bounded below by $s$ and the other has a single integrable pole, costing $O(s)$ for both kernels. Elsewhere the change from moving the two poles by at most $s^8$ costs $O(s^8s^{-6})$. The change in weight costs $O_\sigma(b s^{-4})$ by (5a), using the uniform upper bound for the two real potentials and the mean value integral for the complex exponential.

For $|c|>4$ the telescoping error between $D^{-1}\log |P|$ and $g$ is uniformly $O(1/D)$ since $|c/P_j(c)^2|\le1/4$ for every $j$. Each subtracted Cauchy kernel and each derivative in its pole are $O(|c|^{-2})$. The change in the integral is therefore $O_\sigma(s^8+b)$ using the integrable majorant $C_\sigma |c|^{2\sigma-4}$. This proves (6a) with $\kappa=\eta/128$ after compression to mean zero. For $s$ bounded below use the uniform norms directly. The absolute kernel bounds also justify Fubini in (6).

## 3. Fourier factorization

Write $f_j=f_{w^j}$. The Faber expansion at infinity is
$$
    \log\frac{\Psi(w)-c}{w}=-\sum_{j\ge1}\frac{F_j(c)}{j}w^{-j}.
$$
Setting $c=\Psi(v)$ for $|w|>|v|>1$ and subtracting $\log(1-v/w)$ proves the stated form of $F_j(\Psi(v))$ and symmetry of $G$, by expanding the symmetric logarithm of the divided difference. Almost everywhere on $M$ we have
$$
           f_j=-F'_j/j,\qquad f_{-j}=0\qquad(j\ge1).
$$
In the exterior, at $c=\Psi(v)$ we have
$$
 \begin{aligned}
     f_j(\Psi(v))\Psi'(v)&=\sum_{k\ge1} kG_{jk} v^{-k-1},\\
     f_{-j}(\Psi(v))\Psi'(v)&= v^{-j-1}.
 \end{aligned}                                                     \tag{7}
$$
Indeed move the averaging contour in $w$ to a large radius and use the derivative of the Faber expansion. For a general mode $w^\ell$, crossing $w=v$ adds $v^{\ell-1}/\Psi'(v)$ to the outer answer. The computation for $c\in M$ on initial radii above one needs no crossing. Taking those radii down to one is legitimate even in local planar $L^1$, by continuity of translations of the locally integrable Cauchy kernel, boundedness near the circle and radial boundary convergence. Thus no boundary measure assertion is needed here.

On $M$ we get
$$
        \int_M f_j\overline{f_\ell}\,dm=
              \frac{\delta_{j\ell}}{j}
                        -\sum_{k\ge1}k G_{jk}G_{\ell k}
                    \qquad(j,\ell>0).                              \tag{8}
$$
Apply Green's formula to $F_j/j,F_\ell/\ell$ inside $\Psi(|w|=r)$ and let $r\downarrow1$, first for the diagonal and then by polarization. In particular for finite vectors
$$
                     G S^{-1}G\le S .
$$
By (7) the exterior positive block of the integral in (6) has entries
$$
            \sum_{k\ge1}\frac{k^2}{k-\lambda}G_{jk}G_{\ell k}.
$$
Adding (8) and multiplying by $\lambda$ gives
$\lambda S+\lambda^2G(I-\lambda S)^{-1}G$. The cross block is $\lambda G(I-\lambda S)^{-1}$, and the negative block, including the identity, is $(I-\lambda S)^{-1}$. This proves (2). In particular $G$ is Hilbert–Schmidt by the cross block and §2. Equivalently the inequality above gives $G=S^{1/2}TS^{1/2}$ with $T$ a contraction, which also suffices.

## 4. The finite determinant and the trace it misses

With $\Delta=\prod_{i<j}(z_i-z_j)^2$ one has exactly
$$
 \det E_n(\lambda)=|\Delta|^{2\lambda/D}
       \frac{\Gamma(1-\lambda)}{\Gamma(1+\lambda)}
       \left(\frac{\Gamma(1+\lambda/D)}
                  {\Gamma(1-\lambda/D)}\right)^D .                 \tag{9}
$$
The determinant uses an orthonormal basis on the mean-zero subspace. Here is a direct proof, allowing arbitrary distinct complex roots. Write $\alpha=\lambda/D$. Let $R_{ij}=(e_i-e_j)(e_i-e_j)^\top$ and define
$$
          \Omega=\sum_{i<j}R_{ij}\,d\log(z_i-z_j).
$$
In a fixed real orthonormal basis the differential under variation of the roots is
$$
            dE_n=\alpha(\Omega E_n+E_n\overline\Omega).
$$
To see this, write $h(c)=\sum_i u_i/(c-z_i)$. Differentiating with respect to $z_k$ replaces $h$ in the integrand by
$$
     \frac{u_k}{(c-z_k)^2}-\frac{\alpha h(c)}{c-z_k}.
$$
Integrating the first term by parts replaces it by $\alpha u_k(P'/P)/(c-z_k)$. The sum then equals
$\alpha\sum_{i\ne k}(u_k-u_i)((c-z_k)^{-1}-(c-z_i)^{-1})/(z_k-z_i)$.
The antiholomorphic differentiation is the transpose version. For rigor, excise small circles centered at the roots. At the moving circle the most singular integrand of size $O(\epsilon^{2\Re\alpha-2})$ has constant angular leading term, which integrates to zero against the first angular mode from motion of the circle. The next terms cost $O(\epsilon^{2\Re\alpha})$. The same cancellation controls the integration by parts boundary at $z_k$ and at other roots the bound follows directly. All errors are locally uniform away from collisions. The boundary at infinity vanishes by the mean-zero condition and $\Re\lambda<1$.

Thus $\det E_n/|\Delta|^{2\alpha}$ is constant on the connected configuration space since $\operatorname{tr}R_{ij}=2$. At $P=c^D-1$ take the orthonormal vectors $(z_i^k)_i$, $1\le k<D$. Since $h(c)=D c^{k-1}/P(c)$, rotation diagonalizes the form and the substitution $s=c^D$ gives eigenvalues
$$
 \alpha\int |s|^{2k/D-2}|1-s|^{2\alpha-2}dm(s)
   =\frac{\Gamma(k/D)\Gamma(1+\alpha)\Gamma(1-k/D-\alpha)}
            {\Gamma(1-k/D)\Gamma(1-\alpha)\Gamma(k/D+\alpha)} .
$$
This beta integral follows by writing the two inverse powers as Gamma integrals with variables $p,q>0$, performing the planar Gaussian integral and then using $p+q,p/(p+q)$. Multiplying by Gauss's multiplication formula, and using $|\Delta|=D^D$ at the test polynomial, proves (9).

The finite trace has the following precise limit in the strip:
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\left(\operatorname{tr}(E_n-I)
                  -\frac{2\lambda}{D}\log|\Delta|\right)
    =\lambda^2\left(
     \sum_{k\ge1}\frac1{k(k-\lambda)}
      +\sum_{j,k\ge1}\frac{k G_{jk}^2}{k-\lambda}\right).}         \tag{10}
$$
In particular, only **after** accounting for the trace contribution does the regularized determinant lose all the Grunsky coefficients.

For the proof use $\det_2(I+K)=\det((I+K)e^{-K})$ for a Hilbert–Schmidt operator $K$. This is continuous in that norm since the expression inside the determinant differs from identity by a series starting at $K^2$, converging locally uniformly in trace norm. For instance continuity of the determinant in trace norm follows by the exterior power expansion, whose terms are bounded by $\|A\|_1^m/m!$ for $\det(I+A)$. In finite dimensions this regularization simply multiplies the determinant by $e^{-\operatorname{tr}K}$.

Truncate $S,G$ to the first $N$ modes and form (2) with just those blocks. The result differs from identity by a sequence converging in Hilbert–Schmidt norm to $E-I$. Its determinant is the product of $(1+\lambda/k)/(1-\lambda/k)$ for $1\le k\le N$. The trace of its difference from identity is $2\lambda\sum_{k=1}^N1/k$ plus the right hand side of (10) with both indices at most $N$. Hence, writing $T(\lambda)$ for the infinite right hand side, Euler's product gives
$$
      \det{}_2 E=e^{-2\gamma\lambda}
           \frac{\Gamma(1-\lambda)}{\Gamma(1+\lambda)}e^{-T(\lambda)} ,
$$
where $\gamma$ is Euler's constant. Compute the same determinant from (9) by §2. Since $(\Gamma(1+\lambda/D)/\Gamma(1-\lambda/D))^D\to e^{-2\gamma\lambda}$, the two expressions prove (10) after exponentiation. Convergence before exponentiation follows by positivity at a real base point and analytic continuation of local logarithms of the locally uniformly converging nonzero expressions.

## 5. Exactly where the area remains

On the vertical line $\lambda=\sigma+iT$ the stronger limit is
$$
 \frac{E(\lambda)-I}{\lambda}
   \ \xrightarrow[|T|\to\infty]{\rm HS}\
 \begin{pmatrix}S-G S^{-1}G&0\\0&0\end{pmatrix}.                 \tag{11}
$$
The negative and cross blocks follow from (2) by dominated convergence. For the top block write $G=S^{1/2}T_0 S^{1/2}$ with $T_0$ bounded as above. The middle diagonal factor in $\lambda G(I-\lambda S)^{-1}G$ is $\lambda S(I-\lambda S)^{-1}$, uniformly bounded for large $|T|$ and converging entrywise to $-I$. The two outside factors $S^{1/2}$ are in the fourth Schatten class. Truncate them to finite rank and use the Schatten product inequality to obtain Hilbert–Schmidt convergence. The upper left entry in (8) is $a$ because $F'_1=1$, proving (3).

The same limit can be read from the centered root vector. Its limiting test function is $\Psi(w)-b_0=w+\sum b_k w^{-k}$ by the matching. In (11) all the negative modes disappear, so this vector also gives $a$. By (6a) the limit holds jointly, replacing $E$ by $E_n$ in (11) as $n,|T|\to\infty$ with $n|T|=o(D)$. For instance at $T=\sqrt D$ the operator approximation in (6a) is exponentially accurate in $n$. This estimate is for replacing the finite matrix by the continuum one. Convergence of (11) still involves the tail of the Laurent energy.

Let $J$ exchange the positive and negative blocks. Direct multiplication in (2) gives the meromorphic identity
$$
                         E(\lambda) J E(-\lambda) J=I.             \tag{12}
$$
This uses only the triangular factors and holds for arbitrary symmetric Hilbert–Schmidt $G$. The truncated determinants in §4, before removing traces, are likewise insensitive to $G$. In contrast, by (8) the selected entry of (11) is exactly $1-\sum k b_k^2$.

## 6. Even knowing the trace at every parameter need not give the area

The right hand side of (10) carries some geometric information. It determines exactly the sequence
$$
                        d_j=\sum_{k\ge1}G_{jk}^2                     \tag{13}
$$
by the poles of its meromorphic continuation, using symmetry. Here and below the Laurent coefficients are real. It is tempting to recover the missing area by further manipulating this trace.

**Counterexample.** There exist two real-symmetric analytic Jordan domains of capacity one, arbitrarily close to the unit disk, with identical $d_j$ for all $j$ and different areas. In particular their regularized determinants agree at every point in the strip, and their factorizations have the same diagonal blocks in (2). This concerns the continuum operators, which can be defined directly by (6) for these domains. We are not changing $M$ within the quadratic family.

To prove this, fix $0<\rho<1$, and put $w_m=\rho^m/m^4$ for $m\ge1$. Use signed real $\epsilon$ close to zero and parameters $u=(u_m)$ in a ball about $\mathbf1$ in real $\ell^\infty$. Prescribe
$$
             b_m=\epsilon w_m\sqrt{u_m},\qquad
             \Psi(v)=v+\sum_{m\ge1} b_m v^{-m}.
$$
These maps are univalent on $|v|\ge r$ for any fixed $\rho<r<1$ and all sufficiently small $|\epsilon|$. Indeed the divided difference differs from one by at most $\sum m|b_m|r^{-m-1}<1$. In particular the unit circles map onto analytic Jordan curves.

With $X=1/v$, $Y=1/w$, the Grunsky generating series is
$$
 \sum_{j,k\ge1}G_{jk}X^jY^k=-\log(1-H),\qquad
 H=\sum_{j,k\ge1}b_{j+k-1}X^jY^k.
$$

The coefficients are analytic in $\epsilon,u$ in the Banach space with norm $\sup |G_{jk}|/w_{j+k-1}$. Indeed multiplication of series is bounded bilinear. At total degree $L$, the weight convolution is at most
$$
           \sum_{h=2}^{L-2}\min(h,L-h)w_{h-1}w_{L-h-1}
                 \le C_\rho w_{L-1}
$$
by splitting at $L/2$. This proves convergence of the logarithm and its power series in a small ball. Also the operation $(A,B)\mapsto(\sum_k A_{jk}B_{jk})_j$ is bounded bilinear into the sequence space with norm $\sup |d_j|/w_j^2$, since $\sum_{k\ge1}w_{j+k-1}^2\le C_\rho w_j^2$.

Thus the map
$$
       (\epsilon,u)\longmapsto
           \left(\frac{d_j-d_{j+1}}{\epsilon^2 w_j^2}\right)_{j\ge1}
                                                              \tag{14}
$$
extends real analytically at $\epsilon=0$ with value $u$. Indeed the linear part of $G_{jk}$ is $b_{j+k-1}$ and the resulting tails telescope. Its derivative in $u$ at zero is the identity. By the implicit function theorem there is a real analytic $u(\epsilon)=\mathbf1+O(\epsilon)$ for which (14) equals $\mathbf1$. We obtain the identical values
$$
                        d_j=\epsilon^2\sum_{m\ge j} w_m^2
$$
at both signs of $\epsilon$, since $d_j$ tends to zero.

Finally $-\log(1-H)=H+H^2/2+O(\epsilon^3)$ in that norm, so
$$
  \sum_j d_j
      =\sum_{m\ge1}m b_m^2+
             \sum_{p,q\ge1}p q\, b_p b_q b_{p+q+1}
             +O(\epsilon^4).
$$
The cubic term pairs a coefficient of $H$ with one of $H^2$. There are $p q$ choices of ordered splits of total degrees $p+1,q+1$ into two positive indices each. Therefore the area divided by $\pi$ is
$$
     1-\sum_j d_j+
           \epsilon^3\sum_{p,q\ge1}p q\,w_p w_q w_{p+q+1}
                      +O(\epsilon^4).
$$
The cubic coefficient is strictly positive. This proves the counterexample. It leaves open an evaluation using information specific to the critical orbit, beyond the determinant, trace and complementary exponent identity.
