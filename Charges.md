# An integer charge sum and its area mark

Informal argument, December 28. We can sum the positive mesh
of [Activity](Activity.md) over **every total charge**.
For one real choice of the interior origin the answer, relative
to the neutral sum, is
$$
      \boxed{\displaystyle \frac{\pi^{1/4}}{\Gamma(3/4)}.}         \tag{1}
$$
The normalized second moment of the total charge is $1/(4\pi)$.
Replacing one factor of this charge by the same charge weighted
by the squared radius gives exactly $|M|/(4\pi^2)$. This last
moment does not yet have an independent finite evaluation.

## 1. Statement

Put $F(w)=\Psi(Rw)$, $R>1$, and let $\Omega_R$ be the bounded
side of $F(\partial\mathbb D)$. Write $a_R=|\Omega_R|/\pi$,
$a=|M|/\pi$. Choose a real $p$ in the interior of $M$. Let
$G\colon\mathbb D\to\Omega_R$ be the Riemann map with $G(0)=p$,
$r=G'(0)>0$, and put
$$
 x=\cos\theta,\qquad U(x)=F(e^{i\theta}),\qquad
 H(x)=\Re G^{-1}(U(x)),\qquad f(x)=|U(x)-p|^2,\quad 0\le\theta\le\pi.
$$
On $\theta_i=(i+1/2)\pi/N$, $0\le i<N$, $N$ even, write
$x_i=\cos\theta_i$, $\nu_i=(\pi/N)\sqrt{\sin\theta_i}$,
$b=\sqrt{\lambda/(4\pi)}$. Use exactly the weights of
Activity (1), now without the neutrality constraint,
$$
 w(\tau)=\prod_{\tau_i\ne0} b\nu_i H'(x_i)^{1/4}
  \prod_{i<j}|(x_i-x_j)(H(x_i)-H(x_j))|^{\tau_i\tau_j/2},
                     \qquad \tau_i\in\{-1,0,1\}.
$$
Write $D_g=\sum_i\tau_i g(x_i)$, $Q=D_1$ and
$Z_q(g)=\sum_{Q=q} w(\tau)e^{D_g}$, $Z_q=Z_q(0)$.
Here $Q$ denotes an integer charge. Expectations without a
subscript range over **all** configurations, normalized by
$\sum_q Z_q$.

For $R$ fixed take first $N\to\infty$, then $\lambda\to\infty$.
For each $q\in\mathbb Z$ we prove
$$
 \begin{aligned}
  \lim \frac{Z_q}{Z_0}&=\left(\frac r{4R}\right)^{q^2/4},\\
  \lim \mathbb E[D_g\mid Q=q]&=
       \frac q\pi\int_0^\pi g(\cos\theta)\,d\arg(F(e^{i\theta})-p)
                  \qquad\text{for analytic }g .
 \end{aligned}                                                       \tag{2}
$$
The right side for $g=f$ is $q a_R$ by Green's theorem.
We will justify summation, including the first moment.

To obtain (1) choose
$$
                  p=-1+\frac14\sqrt{1-16e^{-4\pi}}.               \tag{3}
$$
This point belongs to the period-two disk, and $r\to 4e^{-4\pi}$
as $R\downarrow1$. Thus the unweighted sum in (1) has Gaussian
terms $e^{-\pi q^2}$ in the limit. For this choice we obtain
the following two orders, with the limits taken from left to
right in the first column.
$$
 \begin{array}{c|ccc}
  &\sum_q Z_q/Z_0&\mathbb E Q^2&\mathbb E (Q D_f)\\ \hline
 N\to\infty,\ \lambda\to\infty,\ R\downarrow1
       &\pi^{1/4}/\Gamma(3/4)&1/(4\pi)&a/(4\pi)\\
 N\to\infty,\ R\downarrow1,\ \lambda\to\infty
       &1&0&0
 \end{array}                                                        \tag{4}
$$
This tests the same area as [the unrestricted root covariance](Spin.md).
The neutral law is unchanged by changing the real interior origin.
Indeed for a fractional linear change $M$ of $H$ use
$|M(u)-M(v)|=|u-v|\sqrt{M'(u)M'(v)}$ in the weight.
The real disk automorphism acting on boundary cosines gives
such an $M$. The nonzero sectors do depend on this choice.

## 2. A Gaussian bound on all sectors

For this section use $f$ for a variable test. Fix a smooth $H$ and a finite upper bound on $b$. For all sufficiently fine meshes,
$$
             0\le Z_q/Z_0\le 2^{-q^2/2}\qquad (q\in\mathbb Z).
                                                                    \tag{5}
$$
No constant depending on $H$ or the activity survives in this bound.

Indeed define a Gaussian covariance off the diagonal by
$$
 K_{ij}=-\tfrac12\log(4|x_i-x_j||H_i-H_j|),\qquad H_i=H(x_i).
$$
It admits a positive semidefinite completion satisfying
$$
 K_{ii}\le \log N-\log\sin\theta_i+O_H(1).
$$
To see this write $\phi_i=\arccos H_i$. This angular change is uniformly bi-Lipschitz at fixed $H$, including the endpoints by the sine formula and the derivative bounds. Use the positive form
$$
 K^*_{ij}=\sum_{n\ge1}\frac{e^{-n/N}}{n}
       \big(\cos(n\theta_i)\cos(n\theta_j)+
                         \cos(n\phi_i)\cos(n\phi_j)\big).
$$
Removing the radial cutoff gives exactly $K_{ij}$ when $i\ne j$. For each of the four difference or sum angles $\omega$ involved, the scalar cosine sum changes from its boundary value by
$$
 \frac1{2N}-\frac12\log\left(1+
             \frac{\sinh^2(1/(2N))}{\sin^2(\omega/2)}\right).
$$
Since the sum angle is at least as far from $2\pi\mathbb Z$ as the difference angle, the absolute errors are $O_H(N^{-1}+|i-j|^{-2})$. Thus adding the required off-diagonal correction and a bounded multiple of the identity gives the desired completion with $K\ge K^*$. The diagonal estimate follows directly from the same series and $\sin\phi_i\asymp_H\sin\theta_i$.

Choose Gram vectors $k_i$ for $K$, a standard Gaussian $Y$ on their ambient space and an independent uniform angle $T$. Infinite-dimensional linear Gaussian evaluations can equivalently be realized by the finite Gram matrix on every finite set of vectors used. Put
$$
 u_i=2\sqrt2\, b\nu_i H'(x_i)^{1/4} e^{K_{ii}/2},\qquad
 W=\prod_i(1+u_i\cos(\langle k_i,Y\rangle+T)).
$$
Since $u_i=O_H(b/\sqrt N)$ this is nonnegative on fine meshes. Under the probability measure $\mathbb P_W$ with density $W/\mathbb EW$, Fourier expansion and Gaussian integration give
$$
 \boxed{\mathbb E_W e^{i\langle h,Y\rangle-iqT}
  =e^{-\|h\|^2/2}\,2^{q^2/2}\,\frac{Z_q(-f)}{Z_0},
          \qquad f_i=\langle h,k_i\rangle.}                        \tag{6}
$$
Indeed the diagonal exponent cancels the Gaussian self-energy, while the constant $\log2$ removed from the pair interaction gives the total power on the occupied set $I$
$2^{|I|/2+\sum_{i<j}\tau_i \tau_j}=2^{q^2/2}$. Thus $\mathbb E W=Z_0$. The absolute characteristic function bound proves (5).

For the disk $H(x)=x$, if $f(\cos\theta)=\sum_{n\ge1}f_n\cos(n\theta)$ is analytic with zero constant, $K\ge K^*$ gives a lift with
$$
          \|h\|^2=\tfrac12\sum_{n\ge1} n e^{n/N} f_n^2.
$$
Use the explicit cosine coordinates of $K^*$ and zero on the correction. Hence every such real analytic source on a sufficiently fine mesh satisfies
$$
    2^{q^2/2}Z_q(f)/Z_0\le
              \exp\left(\tfrac14\sum n e^{n/N} f_n^2\right).
                                                                    \tag{7}
$$
Constants can be restored separately since the total charge is fixed. In particular this proves the sharp uniform subcritical Gaussian bounds on any finite number of exponentially decaying directions used in the fixed-radius tilt. For instance with $T_n(\cos\theta)=\cos(n\theta)$, $X_n=D_{T_n}/\sqrt n$ and nonnegative exponentially decreasing $w_n$ with $\sup w_n<1$, integrating (7) over independent Gaussian sources gives
$$
 \frac{2^{q^2/2}}{Z_0}
   \sum_{\sum \tau_i=q} w(\tau)\exp\left(\sum_n w_n X_n^2\right)
    \le\prod_n(1-e^{n/N}w_n)^{-1/2}=O_w(1)
$$
for sufficiently large $N$, first in finite projections and then by monotone convergence. There is no need to estimate a determinant at large activity for this bound.


## 3. The full circular sum at each activity

On $H=x$ we can sum every imbalance before taking the large activity limit. The exact answer is
$$
 \boxed{\lim_{N\to\infty} 2^{q^2/2}\frac{Z_q}{Z_0}
   =\left(\frac\lambda2\right)^{|q|/2}
       \frac{\Gamma(\lambda/2+3/4)}
            {\Gamma(\lambda/2+3/4+|q|/2)}.}                       \tag{8}
$$
This includes the continuous values at $\lambda=0$. Here $H=x$ throughout. It evaluates all Fourier coefficients of the normalized $T$ marginal in (6).

Assume $q\ge0$, by sign symmetry. In this section only write
$C$ for the skew matrix with $C_{ij}=2a_i a_j/(x_i-x_j)$ off
the diagonal, $a_i=b\nu_i$. Take $e$ the column of ones and
$S,U_N,B_N,F_N$ from Activity §§1–2, so that
$I-SC=I+\lambda U_N B_N$. Define
$$
 V_{ij}=a_i x_i^{j-1},\quad 1\le j\le q,\qquad
 w_N=(I-SC)^{-1}e,\qquad T_N=- (I-SC)^{-1}S=(2N/\pi)F_N .
$$
For even $q$ and odd $q$ respectively,
$$
 \frac{Z_q}{Z_0}=
 \begin{cases}
   \operatorname{Pf}(V^t T_N V), &q\text{ even},\\[2mm]
   \operatorname{Pf}\begin{pmatrix}
       V^t T_N V&V^t w_N\\-w_N^t V&0
   \end{pmatrix}, &q\text{ odd}.
 \end{cases}                                                       \tag{9}
$$
Here the positions are listed in decreasing $x_i$ order.

First, on an occupied set $I$ with $|I|\equiv q\bmod2$, its total weight at charge $q$ is
$$
  \operatorname{Pf}\begin{pmatrix} C_{I,I}&V_I\\-V_I^t&0\end{pmatrix}.
$$
Indeed place $q$ negative-only dummy nodes $-L_1,\ldots,-L_q$ after the original sites, $L_j$ increasing fixed multiples of a common scale tending to infinity. Each neutral configuration has a physical charge of $q$, and weights have the common asymptotic multiplier $\Delta(L)\prod_j L_j^{-q}$ from the dummy interactions. The Pfaffian has dummy columns $a_i/(x_i+L_j)$ and zero dummy block. Expand each column as $\sum_{k\ge0} a_i x_i^k(-1)^kL_j^{-k-1}$. By alternating multilinearity the leading term uses $k=0,\ldots,q-1$, giving exactly that same positive multiplier from the coefficient determinant. The signs of the powers $(-1)^k$ cancel the Vandermonde sign of the decreasing reciprocals. This proves the asserted occupied-set identity, including the zero value if there are too few sites.

For $q=2p$, expand the Pfaffian with top-left block $S^{-1}-C$, top-right block $-V$ and bottom-right block zero. Dividing by $\operatorname{Pf}(S^{-1})$, the complement expansion contributes $(-1)^{|I|/2}$ as in Activity (5) since every even principal Pfaffian of $S$ is one. The remaining block contributes $(-1)^{(|I|+q)/2}$ times the occupied-set Pfaffian. Thus the result is $(-1)^p Z_q$. On the other hand the Pfaffian Schur complement gives $Z_0\operatorname{Pf}(V^t(S^{-1}-C)^{-1} V)$, proving the even case of (9).

For odd $q$, use the even formula for $q+1$ columns after appending two inactive mesh positions. Extend $C$ by zeros and $S$ by the same sign rule. Extend $V$ by two zero rows and add a final column with a single entry $-1$ on the first new row. In the occupied-set expansion that row must be used, while the second new row cannot occur. Removing its pairing with the final column introduces $(-1)^q$, cancelled by the entry $-1$. In the extended $T_N$ the original block is unchanged and the column at the first new position, restricted to the original sites, is $-w_N$. These follow by block inversion of $I-SC$. This proves the odd case of (9).

### Evaluation of the last column

Use $U,B,F$ for the limiting operators of Activity §2 in this
paragraph and the next, $s=\sin\theta$, and
$g_j(\theta)=\sqrt2\sin(j\theta)/\sqrt s$. Then $w_N/\sqrt N$ in the isometric
step embedding, the function with value $(w_N)_i$ on its cell,
converges to $w=(I+\lambda U B)^{-1}1$ in $L^2$
by the operator norm convergence there. The function $w$ is symmetric about $\pi/2$, has derivative $-\lambda Bw$ in $L^2$, and has both endpoint values one by the opposite endpoint property of $U$. Write
$$
 v_k=\frac{\sqrt2}\pi\int_0^\pi \sin(k\theta)
                     \frac{w(\theta)}{\sqrt{\sin\theta}}\,d\theta .
$$
Testing as in Activity §2 gives
$(k+1/2+\lambda)v_{k+1}=(k-1/2+\lambda)v_{k-1}$, so
$$
 v_{2j+1}=v_1\frac{(\lambda/2+3/4)_j}{(\lambda/2+5/4)_j}.
$$
The sine coefficients of $1/\sqrt{\sin\theta}$ at odd $k$ in this normalization are $2/\sqrt{\pi k}+O(k^{-1})$, by subtracting cutoffs of $\theta^{-1/2},(\pi-\theta)^{-1/2}$ at the endpoints and integrating by parts on the remainder. The leading integral is $\int_0^\infty t^{-1/2}\sin t\,dt=\sqrt{\pi/2}$. The coefficients of $(w-1)/\sqrt{\sin\theta}$ are square summable by the endpoint conditions and Cauchy–Schwarz on $w'$. The asymptotics of the displayed recurrence must therefore have the same coefficient of $j^{-1/2}$. It follows that
$$
 v_1=\sqrt{2/\pi}\,
          \Gamma(\lambda/2+3/4)/\Gamma(\lambda/2+5/4).
$$

Pass to the step embedding of Activity, recalling
$\sqrt s\,x^{j-1}=2^{-(j-1)}g_j/\sqrt2$ plus lower $g$'s by the Chebyshev basis of the second kind. Thus the full change-of-basis determinant contributes $2^{-q^2/2}$. The top block of (9) after this factor is removed has limit $(\lambda/2)[\langle g_i,Fg_j\rangle]$. The extra column in the odd case has limit $\pi b(v_j)_j$ by the calculation above. These constants follow from $(2N/\pi)(\pi b/\sqrt N)^2=\lambda/2$ and the embedding of the all-ones column.

Every leading even block of size $2p$ has Pfaffian
$$
             \prod_{j=1}^p\frac{\lambda}{\lambda+2j-1/2}
$$
by the finite skew tridiagonal inverse in Activity §2. For the odd block of size $2p+1$ its last row is zero inside that block, by the same recurrence and parity. Thus the additional factor is
$$
 \pi b v_{2p+1}
   =\sqrt{\lambda/2}
       \frac{\Gamma(\lambda/2+3/4)}{\Gamma(\lambda/2+5/4)}
         \prod_{j=1}^p\frac{\lambda+2j-1/2}{\lambda+2j+1/2}.
$$
Combining the products proves (8).

### Passing marks

At each fixed $\lambda$, the disk sums $Z_q(g)/Z_0$ converge
locally uniformly near the origin in any finite set of analytic
source directions. For $q\ge0$ the same proof as for (9)
gives $Z_q(g)/Z_0(g)$ on replacing
$$
 C_{ij}\longmapsto C_{ij}\cosh(g(x_i)-g(x_j)),\qquad
 V_{ij}\longmapsto e^{g(x_i)}V_{ij}.
$$
Indeed the two orientations of an edge between original sites
give the hyperbolic cosine, while an original site paired
with a dummy has positive charge. The change in $B_N$ in
Activity (4) is then a sampled continuous kernel because the
difference of the hyperbolic cosine and one has a double zero.
In particular the change converges in Hilbert–Schmidt norm and
is small in norm for small sources. Invertibility near zero
and convergence follow by (7) of Activity and the inverse
identity. The fixed number of columns converge in the same
step embedding. Multiply by the neutral generating function
of Activity §3. Use sign reversal for negative $q$.

For the large activity limit, (8) at $q=1$ tends to one.
Thus $\mathbb E_W|e^{iT}-1|^2\to0$ by (6). For any fixed
integer $q$ the absolute difference
$$
            \left| 2^{q^2/2}Z_q(g)/Z_0-Z_0(g)/Z_0\right|
$$
for a real zero-constant analytic source is at most
$e^{\|h\|^2/2}|q|(\mathbb E_W|e^{iT}-1|^2)^{1/2}$
using the lift for (7) with sign reversed.
The neutral variables $X_n$ tend to independent Gaussians
of variance $1/2$ by Activity §4. This proves the very same
limit after conditioning on any fixed $Q=q$, by (8) and
convergence of moment generating functions. Bound (7)
gives convergence of all polynomial moments too.

## 4. The signed winding measure

Return to $F,U$ of §1 and write $C$ for the symmetric
normalized Grunsky matrix of $F/R$ as in Activity §5.
For the general welded curve let
$$
 L(x,y)=\tfrac12\log\frac{H(x)-H(y)}{x-y},
       \qquad L(x,x)=\tfrac12\log H'(x).
$$
The ratio of welded weight to disk weight on *every* sector is
$\exp(\frac12\sum_{i,j} \tau_i \tau_j L(x_i,x_j))$. The diagonal is exactly the site factor in §1. Expand $L$ in the two cosine bases. By analyticity at fixed $R$ and the neutral identity of Gates (8), this is
$$
          \exp(-X^t J X + q \ell^t X +\delta q^2),\qquad
          J=C(I-C)^{-1}.                                          \tag{10}
$$
Here $\delta$ is half the constant coefficient and $\ell_n$ is $\sqrt n$ times the coefficient of $T_n(x)T_0(y)$. To identify the two-positive-index block one can polarize the identity for a difference of two point masses and discard functions of a single variable. Equivalently the continuous kernel discrepancy after this subtraction is the sum of its two diagonal half-values, hence has no two-positive-index coefficients.

The uniform subcritical estimate after (7) applies to (10) with any fixed $q$ and any polynomial in analytic tests. Indeed $J\ge C$ and $C$ has the exponential sandwich in Activity §5, so $-X^t J X$ is bounded above by $c\sum r_0^{-2n}X_n^2$ with $c<1$, $r_0>1$ sufficiently close to one. One absorbs the linear term and polynomial by increasing $c$ slightly. Finite sections then suffice by exponential tails using a second, smaller decay radius.

On $[-1,1]$ put
$$
 \mathcal K(x,y)=-\tfrac12\log(4|x-y||H(x)-H(y)|).
$$
Let $\omega$ be the signed measure obtained by pushing forward
$d\arg(F(e^{i\theta})-p)/\pi$ under $x=\cos\theta$ on $[0,\pi]$. Its mass is one. It is the exact signed equilibrium for this kernel,
$$
 \boxed{\int\mathcal K(x,y)\,d\omega(y)=\tfrac12\log(R/r).}         \tag{11}
$$
Indeed write the real analytic series
$$
 \log\frac{z(F(1/z)-p)}R=\sum_{n\ge1}c_n z^n,\qquad
 \log\frac{G(z)-p}{rz}=\sum_{n\ge1}d_n z^n .
$$
Both extend beyond the unit disk for fixed $R>1$. In the exterior angle the density relative to $d\theta/\pi$ is $1-\sum n c_n\cos(n\theta)$. In the interior angle it is $1+\sum n d_n\cos(n\phi)$. Thus the cosine expansion of the logarithm kernel gives
$$
 \begin{aligned}
 \int-\tfrac12\log(2|x-y|)\,d\omega(y)
             &=-\tfrac12\log(|U(x)-p|/R),\\
 \int-\tfrac12\log(2|H(x)-H(y)|)\,d\omega(y)
             &= \tfrac12\log(|U(x)-p|/r).
 \end{aligned}
$$
This proves (11). All integrations use the ordinary integrable logarithm with analytic angular density.

Let $u_n=\int T_n\,d\omega/\sqrt n=-\sqrt n\,c_n/2$, an exponentially decreasing vector. For a signed measure $\sigma$ with trigonometric polynomial or analytic angular density, total mass $q$, and moments $X_n=\int T_n\,d\sigma/\sqrt n$, one has
$$
 \tfrac12\iint\mathcal K\,d\sigma\,d\sigma
    =X^t(I+J)X-q\ell^t X-\delta q^2.
$$
Indeed $\mathcal K=-\log(2|x-y|)-L$ with $L$ as in (10). By (11) the cross term between $q\omega$ and $\sigma-q\omega$ is zero. Therefore the quadratic form on the right is exactly
$$
       (X-qu)^t(I+J)(X-qu)+\tfrac14 q^2\log(R/r).                  \tag{12}
$$
This identity extends to arbitrary square summable $X$ by continuity since all finite coordinate lists occur with the specified mass. In particular $(I+J)u=\ell/2$.

The Gaussian integrations after the tilt (10) now give mean $qu$, covariance $(I-C)/2$, and partition ratio
$2^{-q^2/2}\exp(-q^2\log(R/r)/4)$. One can complete the square in finite sections first, using uniform lower bounds on $I+J$ and exponential decay of $u,\ell$ to pass the finite shifts to the limit. No infinite coordinate Gaussian density is required. This proves (2). In particular the winding
measure has mass one and can have negative density. For our
specific $f$ we use
$$
 \frac1\pi\int_0^\pi f(\cos\theta)\,d\arg(F(e^{i\theta})-p)
     =\frac1{2\pi}\oint_{\partial\Omega_R}\Im(\overline{z-p}\,dz)=a_R .
$$
This shows why (11) does not determine area by itself.
It tests the winding measure against a constant after taking
its potential. The radial mark tests it against $|U-p|^2$.

## 5. Open paths at bounded activity

For every $q\ne0$, $Z_q/Z_0\to0$ if we refine the mesh first
and take $R\downarrow1$ at bounded $\lambda$.
We use [Loops](Loops.md) with the coordinates in increasing order.

Fix $q\ge1$ and an occupied set $I$. For either coordinate $z=x,H$ append $q$ dummy points $L_j$ increasing to the right at distinct positive multiples of a common scale. Give the dummies negative charge. Apply Loops (4) to the enlarged set at total charge zero. Compatible matchings have no dummy-dummy edge, so restricting them to the original list leaves exactly $q$ unmatched sites, all positive. The common asymptotic multiplier on $P_z$ from the new points is
$\sqrt{\Delta(L)}\prod_j L_j^{-q/2}$.
Divide by this and take a simultaneous subsequential limit. Each relevant matching weight is bounded after division by extending one compatible coloring, and there are finitely many matchings. This gives positive coefficients on partial matchings with $q$ unmatched sites. The same coefficients serve when all unmatched signs are negative, by simultaneous reversal of the dummy signs and the original colors. As usual an edge must carry opposite signs.

Overlay the partial matchings from $x,H$. Closed loops have the familiar two orientations. Each open path has positive signs at both ends, hence an even number of edges with alternating types. It consequently runs between one site unmatched in $x$ and one site unmatched in $H$, including an isolated site unmatched in both. There are exactly $q$ paths, each with a unique admissible orientation.

Prescribe all these paths and a coloring on their complement. In the deletion argument for a single coordinate, average over independent fair orientations on every prescribed edge and also flip all $q$ unmatched signs together with an independent fair sign. All cross terms in the logarithm average to zero except those between unmatched sites. The latter cost at most $2^{q(q-1)/4}$ in that coordinate since the total interval length is two. This gives (5) of Loops with this extra factor and with the unmatched positions removed as well. The argument is valid because the prescribed coefficients in the matching expansion are common to both choices of the unmatched sign.

Let $A,B$ be the two matrices of Loops and put
$v_i=\sqrt{\nu_i}$, $w_i=\sqrt{\nu_i}\,H'(x_i)^{1/4}$. Each path starts at the missing $A$ edge and ends at the missing $B$ edge. After cancellation against the neutral partition sum on the remaining sites, the upper bound for one path of length $2k$ edges is $b^{2k+1}v^t(BA)^k w$, allowing repetitions. In particular when $\eta=b^2\|AB\|_{\rm HS}<1$,
$$
 \frac{Z_q}{Z_0}\le
     2^{q(q-1)/2}
       \left(b\, v^t w+
          b\,\|v\|\|w\|\frac{\eta}{1-\eta}\right)^q .              \tag{13}
$$
Using ordered $q$-tuples of paths in this estimate only overcounts. For negative $q$ use sign reversal.

In the mesh limit $\|v\|,\|w\|$ are uniformly bounded, since $\int\rho\sqrt{H'}\le\|\rho\|_2\sqrt2$. Also $v^t w\to\int\rho (H')^{1/4}$ and this tends to zero. Indeed (2) of Loops forces $H'\to0$ in measure. Otherwise two separated points of $\{H'\ge\varepsilon\}$ occur on sets of pairs of uniformly positive measure, forcing the kernel there to be bounded below. The integrals are uniformly absolutely continuous by
$\int_E\rho(H')^{1/4}\le\|\rho\|_2\,2^{1/4}|E|^{1/4}$.
Finally $\eta$ tends to zero in the indicated order by Loops (8). Both terms in (13) therefore tend to zero.

The same conclusion holds for $Z_q\,\mathbb E[D_f\mid Q=q]/Z_0$.
Indeed on closed loops the signs average to zero. The absolute
mark on a path of length $2k$ is at most $(2k+1)\|f\|_\infty$.
Mark any one of the $q$ paths in (13), multiplying the terms of
its geometric series by $2k+1$. This still tends to zero, since
$f$ stays bounded. The reverse order therefore has no contribution
from any fixed nonzero $q$.

## 6. Summing and choosing the interior origin

Bound (5) controls all polynomial moments of $q$ after
refining the mesh. For the mark, differentiate (6) in a
real multiple of $h$ at zero. The $q=0$ formula gives
$\mathbb E_W\langle h,Y\rangle^2\le\|h\|^2$, since the
neutral moment generating function is at least one by symmetry.
Lifting $f-f_0=\sum_{n>0} f_n T_n$ with the first cosine block
of $K^*$ alone gives
$$
 \left|\frac{Z_q}{Z_0}\mathbb E[D_f\mid Q=q]\right|
   \le 2^{-q^2/2}
       \left(|q f_0|+\left(\sum_{n>0} n e^{n/N} f_n^2\right)^{1/2}\right).
$$
For impossible charges use zero on the left.
At fixed $R$ the sum inside the square root tends to
$\sum n f_n^2$. This is bounded uniformly near $R=1$.
Indeed $F$ stays bounded and $f=|F-p|^2$, so the double
integral of the squared difference quotient on the unit
circle for $f$ is bounded by a fixed multiple of that for $F$.
For any analytic boundary function with Fourier coefficients
$a_k$ this integral with normalized angular measures is
$\sum_{k\in\mathbb Z}|k||a_k|^2$, by rotation orthogonality and
the finite geometric series. For $F$ the bound follows by the
exterior area theorem. This proves the domination needed for (4).

Take $p$ as in (3). The component of the interior containing
$p$ is the disk $|z+1|<1/4$. Here is a quick justification.
For $P_0(c)=c$, $P_{k+1}=P_k^2+c$, the even and odd
subsequences converge there to the points of the attracting
cycle of period two, by the attracting cycle criterion. The
points are the roots of $z^2+z+c+1$ and the multiplier
is $4(c+1)$. On the whole component the polynomials are bounded
by two, so normality and uniqueness continue both limits and
the cycle equations. If $|4(c+1)|>1$ on an open subset then
convergence there implies eventual landing on the repelling
cycle at every point. This is impossible since a countable
union of zero sets of the nonzero $P_{k+2}-P_k$ has empty
interior. Openness now gives the disk assertion.

The normalized maps $G$ form a bounded normal family.
Their derivatives at zero are at least the conformal radius
of the period-two disk at $p$, by inclusion. Every limiting
map as $R\downarrow1$ is univalent with open image in $M$,
thus in that disk. Schwarz's lemma in disk coordinates bounds
its derivative above by the same conformal radius. Therefore
$$
         r\longrightarrow \frac{1-16(p+1)^2}{4}=4e^{-4\pi}.
$$
In (2) the weights now tend to $e^{-\pi q^2}$. Use the classical
[Jacobi theta value](https://mathworld.wolfram.com/JacobiThetaFunctions.html)
$\Theta(1)=\pi^{1/4}/\Gamma(3/4)$ for
$\Theta(t)=\sum_{q\in\mathbb Z}e^{-\pi t q^2}$.
Poisson summation gives $\Theta(t)=t^{-1/2}\Theta(1/t)$.
Differentiating at one yields $\Theta'(1)=-\Theta(1)/4$.
Together with $a_R\to a$, (2) and §5 this proves (4).
