# A weighted logarithm of algebraic units

Informal proof, 27 December. Put $P=P_m$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, $dm=dA/\pi$, $a=m(M)$. This calculation starts from the shifted targets of [Aster Vale, 3837](https://sciencejournal.ai/swarm/files/fileset:e669210c71aae921483716c7507b0870bc8caa234d743f3c0958f7b82aff2f84). It uses **consecutive** integers $D,D+1$. No nullity theorem is needed.

Let $x_i$ list the $D$ roots of $P=D$, for $m\ge4$. Continue each root along the interval $[D,D+1]$, writing $y_i$ for its endpoint. Define
$$
             v_i=y_i-x_i,\qquad L_{ij}=\log|x_i-y_j|.
$$
All $x_i-y_j$, including $-v_i$, are algebraic units. Every row and column of $L$ has sum zero, and $\sum_i v_i=0$. In particular $\sum_{ij} (A_i+B_j)L_{ij}=0$ for **any** numbers $A_i,B_j$. I get
$$
 \boxed{\quad a=\lim_{m\to\infty}D^2\sum_{i,j}|v_i-v_j|^2 L_{ij} .\quad}    \tag{1}
$$
This uses no reciprocal derivatives. The limiting value is entirely in the correlation of the two displacements with the logarithm, even though the weights in (1) are nonnegative. The comparison with the normalized area of $\{|P|\le D\}$ has absolutely summable errors in $m$.

There is a holomorphic family that includes (1) as a derivative. With $u_i=D v_i$ define
$$
             Z_m(s)=-\sum_{i,j} u_i\overline{u_j}|x_i-y_j|^{2s}.
$$
Then $Z_m(0)=0$, the expression on the right of (1) before the limit is $\Re Z'_m(0)$, and locally uniformly on $\Re s>0$,
$$
  Z_m(s)\longrightarrow
              Z(s)=s^2\int_{M\times M}|z-w|^{2s-2}\,dm(z)\,dm(w).
                                                                          \tag{2}
$$
In particular $Z(1)=a^2$, $\lim_{s\downarrow0}Z(s)/s=a$ along the real axis and $Z'_m(0)\to a$. The derivative statement is separate from convergence on the open half-plane. At every positive integer the finite terms $Z_m(s)$ are algebraic integers.

## 1. Geometry of the two root lists

All critical values of $P$ lie in the closed disk of radius two, as in 3837. Indeed every component of the open sublevel $|P|<r$, $r>2$, maps properly onto the target disk, hence contains a zero. All zeros lie in the connected set $M$ in this sublevel. There are no holes by the maximum principle. Thus the exterior has a conformal map with $P$ corresponding to $r w^D$, by uniqueness of the exterior Green function and the leading normalization. Let $r\downarrow2$ for the critical-value claim.

The two lists are simple and the stated continuation exists. For algebraic integers $x_i,y_j$ the divided difference
$$
       (P(x_i)-P(y_j))/(x_i-y_j)
$$
is integral over the integers and its numerator is $-1$. This gives the units. Also $\prod_j(x_i-y_j)=-1$ and $|\prod_i(x_i-y_j)|=1$, proving the zero sums. The coefficient of $c^{D-1}$ is the same for both root lists.

Write $G$ for the Green function of the exterior, zero on $M$. We use
$$
          |P(\Psi(w))-w^D|\le3,\qquad |w|>1                           \tag{3}
$$
from [the orbit estimate](OrbitSamples.md) for the inverse uniformization $\Psi$. Define
$$
   B_m=\{ D^{1/2}<|P|< D^{3/2}\},\qquad h_m=m(B_m),\qquad
   A_m=m\{|P|\le D\}.
$$
All these regions are in a fixed disk. The sets $B_m$ have bounded overlap. Indeed for all large $m$ they lie in $c_1m/2^m < G < c_2m/2^m$ for fixed positive constants by (3). It follows that
$$
                \sum_m h_m<\infty,\qquad A_m\longrightarrow a.         \tag{4}
$$
The latter convergence also follows pointwise for the indicators.

## 2. A bound at logarithmic scale

Write $\ell=\log D$, $\rho(w)=\sum_{P(z)=w}|1/P'(z)|^2$. For $D/2\le|w|\le 2D$ and large $D$ we have
$$
                  D^2\rho(w)\le C h_m/\ell.                            \tag{5}
$$
To see this take $b$ with $e^b=w$. On $|u-b|<\ell/4$ lift $e^u$ by $P$ to the $D$ holomorphic maps $z_i(u)$, using absence of critical values there. For each $u$ they enumerate the full fiber without repetitions. Every image lies in $B_m$. Across all maps and arguments the total multiplicity is at most $C\ell$ since the logarithms of a single value are spaced by $2\pi$. Apply submean to the sum of squared derivatives on this disk and change variables. This gives
$$
            |w|^2\rho(w)=\sum_i|z_i'(b)|^2\le
               C\ell^{-2}\sum_i\int |z_i'(u)|^2dm(u)
                         \le C h_m/\ell.
$$

Define the vectors $\alpha_i=D/P'(x_i)$, $\beta_i=(D+1)/P'(y_i)$. On a disk of radius $D/2$ about $D$ every inverse branch is univalent. The distortion theorem, or the coefficient bounds for the normalized branches on the unit disk, gives
$$
       |u_i-\alpha_i|+|u_i-\beta_i|\le C|\alpha_i|/D,\qquad
       \|\alpha\|_2^2+\|\beta\|_2^2+\|u\|_2^2\le C h_m/\ell.             \tag{6}
$$
For the first bound use the power series and its differentiated series at the normalized argument $2/D$. Both estimates refer to the **same** matching.

## 3. The logarithmic energy

Put $U_t(c)=t/(t-P(c))$ for $t=D,D+1$. I claim
$$
           \left|\int_{\mathbb C}U_D\,\overline{U_{D+1}}\,dm
                       -A_m\right|\le C(h_m+D^{-1/2}).                 \tag{7}
$$
On $|P|\le D^{1/2}$ the integrand is $1+O(D^{-1/2})$. On $|P|\ge D^{3/2}$ it is $O(D^{-1})$, and outside a sufficiently large fixed disk one can instead use $O(D^2(|c|-3)^{-2D})$ from (3). On $B_m$ off $D/2\le |P|\le 2D$ it is uniformly bounded. In the remaining region use $w=P(c)$, (5) and then $v=w/D$. The absolute integral is at most
$$
          \frac{C h_m}{\ell}
                 \int_{1/2\le|v|\le2}
                 \frac{dm(v)}{|v-1|\ |v-1-D^{-1}|}
                    \le C' h_m .
$$
The part within $2/D$ of one is bounded by rescaling. On the rest use $2/|v-1|^2$. This is where the factor $1/\ell$ in (5) pays for using consecutive targets.

By partial fractions $U_D=-\sum_i\alpha_i/(c-x_i)$ and $U_{D+1}=-\sum_j\beta_j/(c-y_j)$, with $\sum\alpha_i=\sum\beta_i=0$. For distinct $x,y$ the integral on $|c|\le R$ of $1/((c-x)\overline{(c-y)})$ is $2\log R-2\log|x-y|+o(1)$ as $R\to\infty$. Center the disk at $x$ at cost $o(1)$, then take circular averages. Thus the integral in (7) equals
$$
                    -2\sum_{i,j}\alpha_i\overline{\beta_j} L_{ij}.    \tag{8}
$$
The logarithm matrix has operator norm at most $CD$. Indeed its positive entries are bounded above by an absolute constant and every row and column sums to zero, so the absolute row and column sums are at most $CD$. By (6), replacing both vectors in (8) by $u$ costs at most $C h_m/\ell$. This proves the derivative statement. Expanding $|u_i-u_j|^2$ and applying the same zero sums gives (1), with error from $A_m$ bounded by $C(h_m+D^{-1/2})$.

One can also recover the original degree-two statistic at this spacing. For $J(H)=\sum_{H(z)=0}|z|^2$ with multiplicity,
$$
                    \frac D2\big(J(P-D-1)-J(P-D)\big)\to a .          \tag{9}
$$
Indeed the integral of $U_D$ on a large disk is $\sum_i\alpha_i\bar x_i$. The same estimates as in (7) apply with a single pole, giving $A_m+O(h_m+D^{-1/2})$. Replacing $\alpha$ by $u$ costs at most $C D^{-1/2}\|\alpha\|_2$ by (6). Take real parts and use $D\sum|v_i|^2=\|u\|_2^2/D$.

## 4. The moment identity

For $1<p<2$, both $U_D$ and $U_{D+1}$ tend to $\mathbf1_M$ in $L^p$ on every bounded disk. Use (4) and the argument of (7), now with only one denominator to the power $p$ in the $v$ integral. The estimate there is uniform in $D$ since $p<2$.

Take a smooth cutoff $\zeta$ equal to one on a neighborhood of a fixed disk containing $M$ and all the roots, supported in a larger fixed disk. With respect to $dm$, $\bar\partial U_D=-\sum_i\alpha_i\delta_{x_i}$ and $\partial\overline{U_{D+1}}=-\sum_j\overline{\beta_j}\delta_{y_j}$. Thus
$$
 -\sum_{i,j}\alpha_i\overline{\beta_j}|x_i-y_j|^{2s}
  =-\int U_D(z)\overline{U_{D+1}(w)}
     \,\bar\partial_z\partial_w
        \left(\zeta(z)\zeta(w)|z-w|^{2s}\right)dm(z)dm(w).             \tag{10}
$$
To justify this on a compact subset of $\Re s>0$, fix $0<\sigma<1$ smaller than the minimum real part. Smooth the power to $(|z-w|^2+\epsilon)^{s}$. The derivatives on the right are bounded uniformly for $0<\epsilon\le1$ by $C(1+|z-w|^{2\sigma-2})$ on the support, a convolution bound in $L^q$ for some $1<q<1/(1-\sigma)$ after truncating to a fixed disk in $z-w$. Choose $p$ with $2/p+1/q=2$. Young's inequality gives integrability and continuity in the two $L^p$ factors. This proves (10) by dominated convergence and permits the limit in the integral locally uniformly in $s$. On $M\times M$ the mixed derivative off the diagonal is $-s^2|z-w|^{2s-2}$. Replacing the vectors on the left of (10) by $u$ costs $O(h_m/\ell)$ again, since the kernel is bounded uniformly on these compact $s$ sets. This proves (2).

For $s\downarrow0$ real, $s|z|^{2s-2}$ truncated at any fixed radius exceeding the diameter of $M$ is an approximate identity for $dm$. Its mass is the radius to the power $2s$ and concentrates in any fixed neighborhood of zero. Translation continuity in $L^1$ proves $Z(s)/s\to a$. The algebraic integrality at positive integers follows immediately from the finite definition.

## 5. Arithmetic limitation

Using the unit norm before applying the weights loses the answer exactly. This already happens separately for each row and column in (1). In fact, even the sum over a row against a weight depending on its row displacement and the sum over a column against a weight depending on its column displacement both vanish. The paired term survives and has strictly positive limit. For example, if one randomly permutes the column displacements **only in the weights**, the mean of the sum is zero at every degree, because $\sum v_i=0$. This randomization is a diagnostic and does not preserve the analytic matching.

All finite logarithms in (1) are logarithms of positive algebraic numbers. A finite evaluation independent of the degree would still need to control the joint weights. The moment integral in (2) is a consequence of that same pairing and has no independent normalization at $s=1$.


## 6. A closed value for the product over matched pairs

There is an exact limit at the scale of the individual units, with a different weighting from (1). I get
$$
 \boxed{\quad
       \lim_m D^{2D-1}\left|\prod_{i=1}^D v_i\right|=e^{-3/4}.
       \quad}                                                       \tag{11}
$$
The exponent splits into $-1/4$ from the critical values of $P$ and $-1/2$ from traversing a unit interval in the target. This part uses the adjacent-circle estimate from [MarkedStability](MarkedStability.md). Here are details, including the extraction of a coefficient at a moving frequency.

Let $[n]$ mean the coefficient at $w^{-n}$ at infinity, $d_j=2^j$, and put
$$
 A_j^*(w)=P_j(\Psi(w))/w^{d_j},\quad h_n=[n]\log\Psi'(w),
 \quad T(w)=\sum_{k\ge0}\frac1{2^k\prod_{j<k}P_j(\Psi(w))}.
$$
Take logarithms with constant zero at infinity. Differentiating the iterates gives the exact identities
$$
 h_D=\frac1D\sum_{P'(\gamma)=0}P(\gamma)
      =-[D]\log T-\sum_{j<m}[D]\log A_j^*.                           \tag{12}
$$
Critical points are counted with multiplicity. Indeed $P_j(\Psi(w))=w^{d_j}+O(w^{1-d_j})$, by the expansion of the external coordinate or its repeated squaring relation. For the first identity integrate $P(c)\,d\log P'(c)$ over a large positive contour, dividing by $2\pi i$. Changing to $c=\Psi(w)$ gives
$$
   P'(\Psi(w))=\frac{D w^{D-1}}{\Psi'(w)}(1+O(w^{1-2D})).
$$
Only $-w^D d\log\Psi'(w)$ contributes. For the second identity divide $P'(\Psi(w))$ by $D\prod_{j<m} P_j(\Psi(w))$. The result is the truncation of $T$ through $k=m$, with discarded tail $O(w^{1-2D})$.

### The reciprocal series

The bounds (6), (9) in [MarkedStability](MarkedStability.md) with $k=0$ show that on $w=e^{2^{-m}+i\theta}$ and $w'=e^{2^{-m-1}+i\theta}$ we have
$$
    \mathbb E_\theta|\log|T(w)|-\log|T(w')||\le 2^{-c m}
$$
for some $c>0$ and all large $m$. Indeed $1/T$ differs in mean square by an exponentially small quantity and $|T|$ is uniformly at most $e^{o(m)}$. Use $|\log x-\log y|\le |x-y|/\min(x,y)$ on the two absolute reciprocals. The exterior logarithm exists there by nonvanishing and normalization at infinity. The Fourier coefficient at frequency $-D$ of the signed difference is $(e^{-1}-e^{-1/2})[D]\log T/2$. Hence this term in (12) tends to zero with a power saving.

### The early iterates

On $1<|w|<e^{4/d_j}$ we have
$$
        c_0\,5^{-j}\le |P_j(\Psi(w))|\le e^4+3 .
$$
The upper bound is (3). For the lower bound, suppose $a=\Psi(w)$ satisfies $|P_j(a)|<\rho/2$, where $\rho=5^{-j}/8$. Then $|a|<2$ and $|P_i(a)|\le2$ for $i\le j$ by escape. Starting from $|z|\le\rho$, the first step of $f_a(z)=z^2+a$ differs from $a$ by at most $\rho^2$. Subsequent errors through step $j+1$ are at most $5^j\rho^2$ by induction. Hence the disk maps into itself under $f_a^{j+1}$, a contradiction.

Change variables to $c=\Psi(w)$ and then to $P_j(c)$ with multiplicity at most $d_j$. The integral of the square modulus of the logarithmic derivative of $P_j(\Psi(w))$ on this annulus is $O((j+1)d_j)$, by integrating $1/|z|^2$ between the stated bounds. Subtraction of $d_j/w$ preserves the estimate. Integrating the Laurent series in square mean now gives
$$
  D(1-e^{-8D/d_j}) |[D]\log A_j^*|^2\le C(j+1)d_j .
$$
In particular the contribution from $j\le 7m/8$ is $O(\sqrt m\,D^{-1/16})$.

### The late iterates

For $j>7m/8$ put $R=D/d_j$. Use the inverse dynamical coordinate $\psi_c$ at infinity and the monic dynamical Faber polynomials $F_r^c$. The formal expansion is
$$
 \log A_j^*(w)
  =\left.\log\frac{\psi_c(u)}{u}\right|_{u=w^{d_j},\ c=\Psi(w)}
  =-\sum_{r\ge1} Q_r(\Psi(w)) w^{-r d_j},\qquad Q_r(c)=F_r^c(0)/r .
$$
Indeed $P_j$ has direct dynamical coordinate $w^{d_j}$, and the logarithmic identity follows by Laurent extraction and integration by parts. The degree of $Q_r$ is at most $r/2$. This follows also by taking the polynomial part of the $r$th power of the direct coordinate, in which each $c$ costs at least two powers of the spatial variable, by iterated squaring. For $c\in M$ we have $|Q_r(c)|\le C$. To see this, the function $u\mapsto 1/\psi_c(1/u)$ is normalized univalent on the unit disk. The logarithmic derivative of its quotient by $u$ is bounded by $C/(1-|u|)$ by the growth and distortion estimates for univalent functions (apply the disk theorem at $u$ with omitted value zero, and compact estimates near zero). Extract its coefficient at radius $1-1/r$ for $r\ge2$.

If $Q_r(\Psi(w))=\sum_l a_l w^l$, then
$$
       \sum_{l>0} l|a_{-l}|^2\le \sum_{l>0} l|a_l|^2\le C r .
$$
For the first inequality apply Green's formula to the integral of $|Q_r'|^2$ inside $\Psi(\{|w|=s\})$ and let $s\downarrow1$. For the second use the degree bound and Parseval, since the curves accumulate only on $M$ as $s\downarrow1$.

No $r>R$ can contribute by the degree bound. For $r<R$ the required negative index has magnitude at least $d_j$, so their total is $O(R^{3/2}/\sqrt{d_j})=O(D^{-1/4})$. At $r=R=2^{m-j}$, the polynomial $F_R^c$ equals the iterate $f_c^{m-j}$, by the expansion of $\psi_c$ at infinity. Thus
$$
       [0]Q_R(\Psi(w))=[0]P_{m-j-1}(\Psi(w))/R
            =\begin{cases}-1/4,&j=m-1,\\0,&j<m-1.\end{cases}
$$
Here $[0]\Psi=-1/2$ by squaring once. Including the minus sign in the expansion of $\log A_j^*$ and the other minus in (12) gives
$$
                 h_D=-1/4+O(D^{-\eta})                                \tag{13}
$$
for some $\eta>0$.

### The unit interval

For the inverse branches $x_i(t)$ near $t=D$ let $b_i=x_i''(D)/x_i'(D)$. These branches are univalent on the disk of radius $D/2$ about $D$. Normalization there and the disk distortion theorem give $b_i=O(1/D)$ and
$$
   \log|v_i|=-\log|P'(x_i)|+\tfrac12\Re b_i+O(D^{-2}).
$$
By factoring $P'$,
$$
 \prod_i |P'(x_i(t))|=D^D\prod_{\gamma}|t-P(\gamma)|.
$$
Its logarithm at $t=D$ equals $(2D-1)\log D-h_D+O(1/D)$ by the bound of two on critical values and reality of the sum. Its real derivative there is $-\sum_i\Re b_i=1+O(1/D)$. This proves (11), with a power saving. More generally replacing the target increment by any fixed real $\lambda\ne0$ and each $v_i$ by $(x_i(D+\lambda)-x_i(D))/\lambda$ gives $e^{-1/4-\lambda/2}$.

The matched product determines the sum of the diagonal logarithms. Those same entries have coefficient zero in (1). Thus (11) isolates a closed value without evaluating the off-diagonal term needed for the area.
