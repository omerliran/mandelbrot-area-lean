# A small remaining list of roots of the parameter derivative

Informal argument for review, 30 December 2026. Let $f_c(z)=z^2+c$, $x_i=x_i(c)=f_c^i(0)$ and
$$
 P_n=x_{n+1},\qquad D_j=\prod_{i=1}^j 2x_i,\quad D_0=1,\qquad
 \Lambda=\log(2n),\qquad V=\{|P_n|<4\}.
$$
Write $R_n=P_n'$ or $(cP_n)'$, and $\mathcal Z$ for its roots with multiplicity. For a list $Z$ in a domain $U$ let $\Pi_U^Z$ denote the sum of Green functions with poles in $Z$, extended by zero off $U$, using positive logarithmic poles. Write $dm=dA/\pi$ and $u_U(b)=\int_U g_U(z,b)\,dm(z)$.

For any fixed $1\le s<\infty$ there is a list $E\subset\mathcal Z$ such that
$$
   \boxed{\displaystyle
     \# E\le \exp(C_s\Lambda^3),\qquad
     \big\|\Pi_V^{\mathcal Z\setminus E}\big\|_{L^s(dm)}=o(n).}         \tag{1}
$$
In particular the sum of $u_V$ over all the other roots is $o(n)$. Moreover the list $\mathcal Z\setminus E$ can be matched to an equally long sublist of the roots of $D_n$ so the **sum** of absolute displacements is at most $\exp(C_s\Lambda^3)$. The same upper bound on the count applies to the unmatched roots of $D_n$.

The number of roots before deletion is of order $2^n$. The result requires no cancellation between positive and negative charges. The [consequences for clusters](RootClusters.md) leave open whether $E$ itself contributes $o(n)$, and the finite evaluation of the area is also open.

We use [ScaleCover](ScaleCover.md) to find a separated return at an exact center with little loss in the log derivative. We keep the **actual** return maps at every scale. In particular we do not iterate a small one-step error as an estimate of the difference between orbits. The only quasiconformal comparison is at a fixed parameter on the outer levels of a domain. A comparison of exit distributions then telescopes along the tree of domains. Here are the details.

## 1. The local computation

Work with $H=P_n'+kP_n/c$ for $k=0,1$. These polynomials have degree $2^n-1$, the degree of $D_n$. In the second case place the extra root of $cH$ at zero in $E$. All the roots are in $V$ for large $n$ by [CriticalShell §4](CriticalShell.md). Put
$$
       Q=\exp(C_0\Lambda^2),\quad R=Q^{12},\quad
       g=C_g\Lambda^2,\quad L_0=K_0\Lambda^3 .
$$
Choose $C_0$ sufficiently large for [ReciprocalBounds (3)](ReciprocalBounds.md) and polynomial factors below. Choose $C_g$ sufficiently large relative to $C_0$ and finally $K_0$ large relative to the other constants and $s$. Write $T=\min_{1\le i<p}|x_i(a)|$, $D=D_{p-1}(a)$ and $\tau_j(a)=\sum_{i=0}^{j-1}1/D_i(a)$. Assume $a$ has exact period $q\le n$, $2\le p\le q$, and
$$
             |D|T\ge e^g,\qquad |D x_p(a)|\le 100 .                  \tag{2}
$$
The disk $B(x_p(a),T/2)$ misses the critical values of $f_a^{p-j}$ for $1\le j<p$. The inverse taking $x_p(a)$ to $x_j(a)$ omits zero by univalence of the forward map on its image, so quarter gives
$$
                \frac{|D_{j-1}(a)|}{|D|}\le8|x_j(a)|/T .           \tag{3}
$$

For $v=D^2(c-a)$ and $|v|,|w|\le R^4$ we have, uniformly for $1\le j\le p$,
$$
 f_c^j(w/D)
   =x_j(a)+\frac{D_{j-1}(a)}{D^2}
            \big(w^2+\tau_j(a)v+O(e^{-g/2})\big).                  \tag{4}
$$
The partial marks $j<p$ agree with $x_j(a)$ to relative error $O(e^{-g/2})$. Indeed, for the normalized discrepancy $e_j$ in the parentheses the recurrence gives
$$
   e_j=w^2+\tau_j(a)v+
             \sum_{i=1}^{j-1}\frac{D_{i-1}(a)}{2D^2x_i(a)} e_i^2 .
$$
The coefficient sum in absolute value is $\le4n e^{-g}$ by (3). The [cubic bound](Cubic.md) gives $|\tau_j|\le C n^4$, so induction bounds $|e_j|$ by twice $R^8+C n^4 R^4$. This proves both claims. The holomorphic errors admit the corresponding partial derivative bounds on half the bidisk by Cauchy.

Call $b$ a base if it has exact period $2\le p\le n$ and
$$
       |D_{p-1}(b)|\ge e^{L_0},\qquad
       |D_{p-1}(b)|\min_{1\le i<p}|x_i(b)|\ge e^g .                 \tag{5}
$$
Use $a=b$ in the above formulas, write $A=x_p'(b)=D\tau_p(b)$ and $u=DA(c-b)$. By ReciprocalBounds, $|D/A|\le Q$. With $m=\lfloor n/p\rfloor$, $\ell=m+1$ define
$$
 \begin{aligned}
       F_u(w)&=D f_c^p(w/D)=w^2+u+E(u,w),\\
       W_i(u)&=F_u^i(0)=D x_{ip}(c),\\
       U_b&=\{c:|u|<R,\ |W_i(u)|<R\text{ for }1\le i\le\ell\}.
 \end{aligned}                                                      \tag{6}
$$
Here $E$ is even in $w$ and $O(e^{-g/2})$ on $|w|,|u|\le20R$, by (4). Throughout the closure all the partial marks agree with the base marks to the relative precision in (4). Hence $U_b\Subset V$ and its diameter is $\le2RQ/|D|^2$.

## 2. Covering and nesting

Every exact center $a$ of period $2\le q\le n$ with $L=\log|D_{q-1}(a)|\ge L_0+C_1\Lambda^3$ belongs to some $U_b$ with
$$
                       \log|D_{p-1}(b)|\ge L-C_1\Lambda^3             \tag{7}
$$
for a constant $C_1$ independent of $K_0$. Apply [ScaleCover (2)](ScaleCover.md) with gap $2g$ to get $p\mid q$ satisfying (2), $\log|D|\ge L-C'\Lambda^3$ and $|D x_{jp}(a)|\le 100$ for $0\le j\le q/p$. Partition the sum for $\tau_q(a)$ into groups of length $p$. In each, all its internal marks agree with the first group to relative error $O(e^{-g/2})$ by (4), setting $w=D x_{jp}(a)$ and $v=0$. By the cubic estimate for all prefixes,
$$
         \tau_q(a)
               =\tau_p(a)\sum_{0\le j<q/p}\frac1{D_{jp}(a)}
                        +O(n^{10}e^{-g/2}).
$$
The left side has modulus at least $1/Q$. Consequently $|\tau_p(a)|\gtrsim 1/(n^4 Q)$. At $w=0$, (4) gives
$$
      D x_p(a+v/D^2)=D x_p(a)+\tau_p(a)v+O(e^{-g/2}).
$$
Rouché on $|v|=Q^3$ gives a center $b$ of exact period $p$ by the partial nonvanishing. Its $D_{p-1}$ differs relatively from $D$ by $O(n e^{-g/2})$ and the mark bounds also transfer. Thus (5) and (7) hold by choosing $C_1>C'$ with room for constants. Cauchy in the same affine estimate gives
$$
                  |D_{p-1}(b)x_p'(b)(a-b)|\le 101 .
$$
Periodicity gives the same upper bound for the normalized complete marks at $a$ through $\ell p$, proving $a\in U_b$.

Distinct closed regions in (6) are disjoint or strictly nested. Suppose $c$ lies in two closures. Use primes for the second base and assume $|D'|\ge |D|$. Then $|D x_{p'}(c)|\le R$. Partial nonvanishing with separation at the first base implies $p'=h p$ with integer $h\ge1$. If $h=1$, then $|D^2(b'-b)|\le 2RQ$ by the coordinate bounds. Formula (4) at the first base and Rouché give just one zero of $x_p$ for $|v|\le R^3$, so $b=b'$.

Otherwise separation at the second base for the mark at $p$ gives
$$
                           |D'/D|\ge e^g/(2R).                       \tag{8}
$$
In particular $|D x_{hp}(c)|=o(1)$. The first $h$ iterates in the first coordinate have modulus below four. Indeed $|u|\ge 7/2$ would force escape by $W_1=u+O(e^{-g/2})$ and subsequent growth, and for $|u|<7/2$ an iterate of modulus at least four keeps increasing as long as it stays within the comparison disk.

For any $\tilde c$ in the second closure the variation of the first coordinate from its value at $c$ is $\le C n^4 R Q |D/D'|^2=o(1)$. At multiples of $p'$ the marks in the first normalization have modulus at most $R |D/D'|=o(1)$. At intervening multiples of $p$, compare each mark to the corresponding partial mark at $b'$ using (4), then compare that to the value at $c$ just bounded by four in the first normalization. The resulting bound is five. These comparisons extend through $\ell p$, since $\ell' p'$ is a multiple of $p$ larger than $n$. This proves $\overline U_{b'}\subset U_b$. Each proper inclusion at least doubles the period going inwards.

## 3. The outer levels of a return

We show $U_b$ is a Jordan disk and compare derivatives there. The argument applies along the real homotopy replacing $E$ in (6) by $\eta E$ with $0\le\eta\le1$. Denote the resulting maps still by $F_u,W_i$. For a level $\sqrt R\le L_*\le R$ take (6) with the bound $L_*$ on $|u|,|W_i|$. Its boundary must have $|W_\ell|=L_*$ and all other inequalities strict. Indeed an earlier mark of this size forces the next one out, and $|u|=L_*$ also forces escape by the first two steps. On the level we have $|u|\le C\sqrt{L_*}$ by the same test.

### 3.1. Estimate at one fixed map

Fix $u,\eta$ on the indicated level. We use the measurable Riemann mapping theorem with analytic dependence for scalar multiples of a compactly supported Beltrami coefficient, as in [LocalStraightening](LocalStraightening.md). Here is the construction to specify which dependence is needed.

Splice $F_u$ into $w^2+u$ by multiplying its holomorphic error by a smooth radial cutoff equal to one through $4R$ and zero from $8R$ on, with derivative $O(1/R)$. This is a degree two quasiregular map with sole critical point zero. Indeed evenness and Cauchy give $\partial_w F_u=2w(1+O(e^{-g/2}))$ on the inner disk, and on the annulus the perturbation is $O(e^{-g/2})$ in value and $O(e^{-g/2}/R)$ in first derivatives. The annulus maps outside radius $8R$ where every point escapes. Pull back the standard complex structure from there along all orbits eventually exiting the disk and keep the standard structure elsewhere. This is invariant almost everywhere since the only distortion occurs on the annulus and no orbit visits it twice. The coefficient $\mu$ is supported on the radius-$8R$ disk with norm $\epsilon=O(e^{-g/2})$.

The principal solution $h$ with $h(z)=z+O(1/z)$ at infinity conjugates the splice to $z^2+\hat u$, since the conjugate is holomorphic, polynomial of degree two, monic and centered. The unique critical point gives $h(0)=0$. For $0<|w|\le2R$,
$$
                 |\log(h(w)/w)|\le C\epsilon\log(CR/|w|).           \tag{9}
$$
If $\epsilon>0$, use the principal solution $h_\zeta$ for $\zeta\mu/(2\epsilon)$, $|\zeta|<1$. All images of the radius-$8R$ disk lie in a radius-$CR$ disk, by the exterior area theorem on the circle of radius $16R$ and the Jordan property. The ratio $(h_\zeta(w)-h_\zeta(0))/w$ is holomorphic and nonzero, equal to one at $\zeta=0$. Its analytic log starting at zero has real part at most $\log(CR/|w|)$. The half-plane Schwarz lemma at $\zeta=2\epsilon$ gives (9). The case $\epsilon=0$ is immediate.

Write $\hat X_i=f_{\hat u}^i(0)$. For $i\le\ell$, $\hat X_i=h(W_i)$. Thus $|\hat X_\ell|\asymp L_*$ and $|\hat u|\le C\sqrt{L_*}$ by (9) at the terminal and first marks. In particular $\hat u$ escapes. For $i<\ell$ the cubic lower bound for $\prod_{j=1}^i|2\hat X_j|$ gives $|\hat X_i|\ge \exp(-C n\log R)$ for $i\ge1$, since every factor is bounded by $C R$. The same bound with a larger constant holds for $|W_i|$ by (9), solving for $\log(CR/|W_i|)$. Therefore (9) and the derivative estimate, accumulating only $O(n)$ relative errors, give
$$
     B_i=\prod_{j=1}^i \partial_w F_u(W_j)
          =\big(1+O(e^{-g/3})\big)\hat B_i,\qquad
     \hat B_i=\prod_{j=1}^i2\hat X_j,\quad 0\le i\le m.              \tag{10}
$$
Both empty products are one. The cubic bound for large parameters also follows directly from escape. The comparison includes phase, and no parameter derivative of $h$ has been taken.

### 3.2. The derivative and the topology

Differentiate the actual recurrence in $u$. By (10), Cauchy on $E$ and the cubic estimate,
$$
   \frac{W_\ell'(u)}{B_m}
         =\sum_{i=0}^m\frac{\partial_u F_u(W_i)}{B_i}
         =\sum_{i=0}^m\frac1{\hat B_i}+O(e^{-g/4}).
$$
The partial derivative holds the argument of $F_u$ fixed. The last sum differs from the full escaping reciprocal sum by $O(n^3/L_*)$, since the next denominator includes $2\hat X_\ell$ and subsequent marks grow at least geometrically. The full sum is between $Q^{-1}$ and $Q$ in modulus by [ReciprocalBounds (3)](ReciprocalBounds.md). For clarity, its parameter is $\hat u$. When $G(\hat u)$ is small choose the index with $1\le 2^jG(\hat u)\le2$. This index is at most $\ell$ because the orbit has already escaped to size comparable to $L_*$ at $\ell$. On a compact subset of the exterior use continuity and nonvanishing from [CriticalShell §2](CriticalShell.md), and for large modulus use the first term and escape. Thus
$$
    (2Q)^{-1}\le |W_\ell'/B_m|\le2Q,\qquad
                  |B_m|\gtrsim n^{-3}\sqrt{L_*}.                   \tag{11}
$$
The second claim follows by $|W_m|\asymp\sqrt{L_*}$ from the last step, (10) and the cubic estimate through $m-1$.

Each such boundary is regular throughout the homotopy. In detail move points on the level by $du/d\eta=-(\partial_\eta W_\ell)/W_\ell'$, keeping $W_\ell$ fixed. The set of admissible level points over $[0,1]$ is compact with all other inequalities strict, so the flow exists in both directions, and no new boundary component can appear. At $\eta=0$ the boundary is one smooth Jordan curve and the map degree is $2^m$ by [the exterior covering](DerivativeList.md). This proves the same description at $\eta=1$. The interior is the region defined by the strict inequalities, by maximum modulus. In particular $W_\ell'$ has $2^m-1$ zeros there. Each $W_i$ for $1\le i\le m$ has $2^{i-1}$ zeros there as well, since a zero on the boundary would repeat the initial orbit and preclude a first hit at time $\ell$. These counts include multiplicity. The closed region between the levels $\sqrt R$ and $R$ is exhausted by the intervening levels since an earlier first hit of either bound forces strict growth thereafter.

## 4. Comparing exit distributions

Return to $\eta=1$. On the closed region between levels let $n=mp+r-1$ with $1\le r\le p$. The spatial product $B_m$ consists of factors $2x_j(c)$ for $p\le j\le(m+1)p-1$. Its ratio to $D_{mp}(c)$ differs from one by $O(n e^{-g/2})$ by comparing the partial blocks at the two ends. Consequently
$$
     D_n(c)=B_m D_{r-1}(b)\big(1+O(n e^{-g/2})\big).
$$
For the other derivative use (4) at $b$, $j=r$, $v=(D/A)u$, $w=W_m(u)$. Differentiate and use (6) at the last step to obtain
$$
 \begin{aligned}
  \frac{D H(c)}{A D_{r-1}(b)}
     =W_\ell'(u)+O(Q n^4)+O(e^{-g/3})(1+|W_m'(u)|).
 \end{aligned}                                                       \tag{12}
$$
In detail, the derivative of $W_m^2$ occurs on both sides. The remaining linear terms differ by $\tau_r(b)D/A-1$. The term involving $k$ costs $O(Q n^3)$ by cubic and $|c|\ge1/8$ on this region since $|b|\ge1/4$. Cauchy controls the two partial derivatives of each analytic error in the bidisk in (4). This also works for $r=p$.

Now $|W_m'|\le C(1+|W_\ell'|)/|W_m|$ by the chain rule. Formula (11) gives $|W_\ell'|\gtrsim n^{-3}R^{1/4}/Q$, dominating $Q n^4$. Thus the errors in (12) are less than half the leading term. There are no zeros of either $H$ or $D_n$ on the ring, and
$$
        \left|\log\left|\frac{D H}{A D_n}\right|\right|
                            \le C\log Q                              \tag{13}
$$
there. By Rouché in (12), $H$ has $2^m-1$ zeros inside. For $D_n$ only full marks $x_{ip}$ can vanish by (4), so the same count follows from §3.2.

Use $Z_B,Y_B$ for the lists of roots of $H,D_n$ in $B=U_b$. We claim
$$
       \sum_{\alpha\in Z_B}\omega_{B,\alpha}
                       \le C\sum_{\alpha\in Y_B}\omega_{B,\alpha}     \tag{14}
$$
as positive measures on $\partial B$, with $\omega$ harmonic measure. Indeed, on the inner level
$$
      |\Pi_B^{Z_B}-\Pi_B^{Y_B}|\le C'\log Q
$$
by (13), subtracting the log modulus from its harmonic extension from the outer boundary. The denominator potential is at least the potential of the roots of $x_{mp}$ in $B$. On the outer and inner levels respectively $\log|D x_{mp}|$ is $\frac12\log R+O(1)$ and $\frac14\log R+O(1)$ by (6) applied to the last step. Thus this smaller potential is at least $\frac14\log R-O(1)$ on the inner level. By the maximum principle $\Pi_B^{Z_B}\le C\Pi_B^{Y_B}$ on the entire ring. Both vanish on the smooth outer boundary. Taking inward normal derivatives gives (14).

## 5. Summing with one constant

Take the finite tree of all domains with root $V$, using inclusion. For each domain $B$ write $Z_B^0,Y_B^0$ for the lists left there after removing all its immediate children, and $N_B$ for their common size. The sizes agree by the counts in §4, also at $V$ by equality of degrees. We first prove
$$
       N_V\le\exp(C_{K_0}\Lambda^3),\qquad
       N_B\le\exp(C_2\Lambda^3)\quad(B\ne V),                       \tag{15}
$$
where $C_2$ is independent of $K_0$.

For $N_V$ use (7), since the remaining centers $a$ of period $q$ have $|D_{q-1}(a)|\le e^{L_0+C_1\Lambda^3}$. Each occurs at most $n$ times in $D_n$ because marks at their zeros are simple by reduction modulo two. The [center estimate (3)](WeakSquare.md) gives $\sum_a |D_{q-1}(a)|^{-2}\le C n^C$ over distinct centers of all periods $q\le n$, proving this count.

For $B=U_b$, take a center $a$ in $Y_B^0$ of exact period $q$. Then
$$
                      |D_{q-1}(a)|\le |D| e^{C_1\Lambda^3}.
$$
Otherwise (7) gives a domain containing $a$ whose base has strictly larger spatial derivative than $|D|$. By (8) and nesting that domain must be strictly inside $B$, contradicting the choice of $a$. The inverse multiplier chart at $a$ has derivative of modulus $(2|D_{q-1}(a)x_q'(a)|)^{-1}$ at zero. Since $|x_q'(a)/D_{q-1}(a)|\le C n^4$, its component contains a disk about $a$ of radius
$$
                       c n^{-4}|D|^{-2} e^{-2C_1\Lambda^3}
$$
by Koebe. Such disks are disjoint for distinct centers, which all lie within $2RQ/|D|^2$ of $b$. Comparing areas and allowing a factor $n$ for multiplicity proves the second estimate in (15). This uses the additive bound in [ScaleCover](ScaleCover.md).

For $B\ne V$ of parent $P$ the difference
$$
                E_B^Z=\Pi_P^{Z_B}-\Pi_B^{Z_B}
$$
is nonnegative. On $P$ it is the integral of $g_P(z,x)$ against $\sum_{\alpha\in Z_B}\omega_{B,\alpha}(dx)$ on the boundary of $B$. This follows by harmonic extension in the pole variable after canceling the logarithmic singularity in $B$, and holds off the boundaries and poles, which suffices. Thus $E_B^Z\le C E_B^Y$ by (14). For either list, summing these differences cancels one Green term at every intermediate vertex. With $Z_{\rm in},Y_{\rm in}$ the lists in the maximal proper domains, we have
$$
     \Pi_V^{Z_{\rm in}}
        =\sum_{B\ne V} E_B^Z+\sum_{B\ne V}\Pi_B^{Z_B^0}
        \le C\Pi_V^{Y_{\rm in}}+\sum_{B\ne V}\Pi_B^{Z_B^0}.          \tag{16}
$$
The comparison constant is used just once.

Every center in $Y_{\rm in}$ has period at least that of its containing top domain, by (4) and the nonvanishing of partial marks. These base periods tend uniformly to infinity since $4^{p-1}\ge|D|\ge e^{L_0}$. Consequently $\|\Pi_V^{Y_{\rm in}}\|_s=o(n)$ by [GreenChannels (5)](GreenChannels.md). Indeed, after division by $n$ the full sum for $D_n$ converges to $\chi$. Removing every fixed finite family of centers subtracts at least the corresponding intrinsic component potentials with coefficients $\lfloor n/p\rfloor/n$. These intrinsic contributions converge to $\chi$ on the chosen components. Exhaust the components, using positivity and $\chi\in L^s$.

A point belongs to at most $1+\log_2 n$ proper domains. For a single pole in $B$, the Green function is bounded by $\log(\operatorname{diam}(B)/|z-\alpha|)$. Thus
$$
 \begin{aligned}
  \left\|\sum_{B\ne V}\Pi_B^{Z_B^0}\right\|_s^s
   &\le C_s(1+\log n)^{s-1}\sum_{B\ne V} N_B^s\operatorname{diam}(B)^2\\
   &\le C_s(1+\log n)^{s-1}e^{sC_2\Lambda^3}
               (2 R Q)^2\sum_{b\ \mathrm{base}}|D_{p-1}(b)|^{-4}.
 \end{aligned}
$$
The last sum is at most $C n^C e^{-2L_0}$ by (5) and [WeakSquare (3)](WeakSquare.md). Choosing $2K_0>s C_2+1$ makes the displayed bound $o(1)$. With (16) this proves (1), taking the leftover entries at $V$ and the possible extra zero as $E$.

Finally match $Z_B^0$ with $Y_B^0$ arbitrarily within each proper domain. The total displacement is at most
$$
       \sum_{B\ne V}N_B\operatorname{diam}(B)
            \le 2 R Q e^{C_2\Lambda^3}\sum_{b\ \mathrm{base}}|D_{p-1}(b)|^{-2}
            \le \exp(C_3\Lambda^3).
$$
This proves the matching assertion as well.


[Exact checks](check_return_domains.py) verify the algebra in the normalized discrepancy, the chain rule and (12) through four returns at all centers of periods two through six, including every residual phase. The estimates and the limiting assertion (1) are paper arguments.
