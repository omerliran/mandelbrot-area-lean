# Allowing a double choice and an empty pair

Informal proof, December 28. Use [Spin](Spin.md) and [Disk](Disk.md).
Here is a sharp difference between the circle and the actual
polynomial in an interpolation from the one-per-pair answer to
the full signed covariance. The first correction at its natural
scale is $1/3$ on the unit circle. On the orbit polynomial at
the radii of Disk it tends to **zero**. The rest of the
interpolation must account for the entire strict gap.

Use $D=2^m$, $k=\lceil m^{1/100}\rceil$, $R=1+1/k$, $s=\log R$,
$h=R^D$, $Q=P_m$ and $F(w)=X(Rw)$ for the inverse $X$ of
$Q^{1/D}$. Put $\theta_j=(j+1/2)\pi/D$, $x_j=\cos\theta_j$,
$s_j=\sin\theta_j$, $\sigma_j=(-1)^j$, $0\le j<D$. A pair means
$F(e^{\pm i\theta_j})$. As usual all $D$-subsets have weights
$\Delta(S)\Delta(S^c)$ with the roots ordered alternately by
$Q=ih,-ih$. Let $l(S)$ count pairs selected twice, which also
counts empty pairs. Multiply each weight by $(\lambda/D)^{l(S)}$
and normalize by the total. Write
$$
 L=\sum_{z\in S}z-\frac12\sum_{\rm all}z,\qquad
 V_D(\lambda)=\langle L\bar L\rangle_\lambda .
$$
This is a rational function regular at zero since the weights
there are proportional to $|\Delta|^2$. Complement symmetry gives
$\langle L\rangle_\lambda=0$. In this notation,
$$
 \lim V_D(0)=7/16,\qquad \lim V_D'(0)=0,\qquad
 \lim V_D(D)=a=|M|/\pi.                                             \tag{1}
$$
The first assertion is Disk and the last is Spin. We prove the
middle one. We also use a circular comparison with $F(w)=w$,
in which case $V_D'(0)\to1/3$.

Write $\gamma(x)=\Re F(e^{i\theta})$ for $x=\cos\theta$,
$0<\theta<\pi$. Let $j$ map the enclosed domain conformally to
the disk, preserving the real axis and its orientation, and
define $H(x)=\Re j(F(e^{i\theta}))$. This is an increasing smooth
bijection of $[-1,1]$ with positive derivative, by analytic
boundary reflection. Put
$$
 K_H(x,y)=\left(\frac{H'(x)H'(y)(x-y)^2}
                         {(H(x)-H(y))^2}\right)^{1/4}.
$$
This quantity is invariant under real fractional linear changes
of $H$, in particular under the remaining normalization freedom of
$j$. The intermediate formula, with $x=\cos\alpha$, $y=\cos\beta$,
is
$$
 \begin{split}
 V_D'(0)={}&\frac{R}{2\pi}\int_{0<\alpha<\beta<\pi}
   \sqrt{\sin\alpha\sin\beta}\ K_H(x,y)\\
 &\hspace{25mm}\cdot \big[2(\gamma(x)-\gamma(y))-R(x-y)\big]\,
       d\alpha\,d\beta+o(1).                                       \tag{2}
 \end{split}
$$
Use $R=1$ for the unit circle. Both $H$ and $\gamma$ change
with $D$ here. In particular the integrand is not assumed to
be bounded independently of $D$.

## 1. A two-position calculation on the circle

On any subset write $d_j$ for the number of choices from pair
$j$ minus one, and $\epsilon_j$ for the upper indicator minus
the lower indicator. Set
$$
  X_n=\sum_j d_j\cos(n\theta_j)/\sqrt n,\qquad
  Y_n=\sum_j\epsilon_j\sin(n\theta_j)/\sqrt n .
$$
In this note the capital letters with indices already include
normalization by $\sqrt n$.

On the circle the weight is positive, proportional to
$|\Delta(S)|^2$. Indeed in circular order all phases in the
product are independent of the subset by the sine difference
formula. A permutation preserving the alternating classes
changes the sign only by the overall sign of the permutation,
by comparing shuffles. The term choosing all roots of $w^D=i$
is positive in the conjugate-pair list. The two Vandermonde
moduli agree by multiplying the moduli of $(w^{2D}+1)'$ over
each half and cancelling the cross product.

Let $a_j=\tan(\theta_j/2)$ and let $A,B$ be the two skew
matrices in Disk (1). On the real nodes $\pm a_i$ the charges
are $d_i\pm\epsilon_i$. A distance between two nodes has power
$(1+\tau\tau')/2$ for charges $\tau,\tau'$, and the one-body
factors from the change of coordinates are independent of
the choices. Up to the same constant for every configuration
the circular weight is therefore
$$
 \prod_i(2a_i)^{d_i^2}\prod_{i<j}
       (a_j^2-a_i^2)^{d_i d_j}
       \left(\frac{a_j-a_i}{a_j+a_i}\right)^{\epsilon_i\epsilon_j}.
$$
For one double and one empty at positions $i<j$ both orientations
have equal weight. Given these positions the remaining signs
use exactly the split circular law on the remaining nodes.

Divide their combined weight by $D$ times the total split
weight, and call the result $w_{ij}$. By the Pfaffian in Disk §1,
$$
        w_{ij}=\frac{\sigma_i\sigma_j B_{ij}}D (A^{-1})_{ji}>0.      \tag{3}
$$
Indeed the two orientations give $8a_i a_j/(a_j^2-a_i^2)$.
The two missing signs cost a factor $1/4$, leaving $-B_{ij}$.
The Pfaffian minor ratio is $(-1)^{i+j+1}(A^{-1})_{ji}$.

For odd $f$ on the circle let $Z(f)$ be the split generating
function as in Disk, and $Z_{ij}(f)$ the one with $i,j$ deleted.
At points of invertibility the cofactor formula gives
$$
 w_{ij} Z_{ij}(f)=
       Z(f)\frac{\sigma_i\sigma_j B_{ij}}{D^2}(M_D(f)^{-1})_{ji},
       \qquad M_D(f)=\frac{C_f A C_f+S_f B S_f}{D}.                 \tag{4}
$$
Here $C_f,S_f$ denote diagonal $\cosh f,\sinh f$ on the nodes.

## 2. A uniform deletion estimate

Keep $s\asymp(\log D)^{-1/100}$ and put $A_*=\sup|f|$
in the strip $|\Im\theta|\le s/32$,
$S(f)=\sum n f_n^2/4$ for the sine coefficients $f_n$.
We will use
$$
\begin{aligned}
 \sum_{i<j}w_{ij}&=O(\log D),\\
 \sum_{i<j}w_{ij}|Z_{ij}(f)-e^{S(f)}|
    &\le D^{-1/2+o(1)}|e^{S(f)}| && (A_*\le(\log D)^{3/4}),\\
 \sum_{i<j}w_{ij}Z_{ij}(f)
    &\le D^{C}\exp\left(S(f)+\delta s^2 A_*^2+C_\delta s^{-4}\right)
                         &&(f\ \text{real},\ \delta>0).             \tag{5}
\end{aligned}
$$

To see the first line, take the half trace of $(A^{-1}\Sigma B\Sigma)/D$,
where $\Sigma=\operatorname{diag}\sigma_j$. In the orthonormal
cosine basis $A$ has subdiagonals
$(D-n-1/2)/2$ for $0\le n<D-1$ with the first one multiplied by
$\sqrt2$. The corresponding entries of $\Sigma B\Sigma$ are
$(n+1/2)/2$ with the same extra factor. Indeed multiplication
by $\sigma_j$ sends $\cos n\theta_j$ to $\sin(D-n)\theta_j$,
so use the odd action in Disk §2 with reversed order.
The Pfaffian of the sum is the product on the even links up to
sign. Its log derivative gives
$\sum_{n\ {\rm even},\,0\le n<D-1}(n+1/2)/(D(D-n-1/2))$,
as required.

For the second line we use the leading-section comparison of
Disk §7. Its small-source argument works unchanged through
$A_*\le(\log D)^{3/4}$ since $A_*/s=o(\log D)$. Work in
orthonormal cosine coordinates. Up to a skew perturbation
of norm $O(D^{-30})$, $M_D(f)$ differs from $L_D'=A/D$
only in its leading even block of size $b=D^{o(1)}$.
One can use the actual leading block and truncate the rest
of the difference. The leading block and its inverse have norm
$D^{o(1)}$. In fact by Disk (10) this block equals $L_bN_b$
plus an error $O(b/D+D^{-30})$, and $\|L_b^{-1}\|=O(b)$,
$\|N_b^{-1}\|=D^{o(1)}$ by (8) of Disk and its tail estimate.

The remaining tridiagonal block $T$ couples across a single
edge. Its inverse has norm $O(D^2)$ and the norm of its first
column is $O(\sqrt{D\log D})$. For the latter use the bidiagonal
inverse of Disk §7. The first column of the skew inverse has
nonzero moduli starting at $1/l_b$, then successively multiplied
by $l_{b+1}/l_{b+2},l_{b+3}/l_{b+4},\ldots$ for the entries
$l_n=(1-(n+1/2)/D)/2$. These products up to index $n$
are $O(\sqrt{D/(D-n)})$ by summing logarithms.

Block inversion gives the two diagonal blocks of the inverse
as the inverses of the blocks, since the two scalar Schur
corrections vanish by skew symmetry. The off-diagonal part
is an outer product of the two inverse columns at the link
times its scalar and its negative transpose. Restoring the
discarded perturbation costs $O(D^{-25})$ in the inverse.
Consequently $M_D(f)^{-1}-(L_D')^{-1}$ in node coordinates
is, apart from this error, a sum of $D^{o(1)}$ outer products
and their transposes. Each has one factor with sup norm at most
$D^{-1/2+o(1)}$ from the first $b$ modes and the other with
$1$-norm at most $D^{1+o(1)}$. Since
$|B_{ij}|\le C D/|i-j|$ by the sine difference formula, the
absolute entrywise sum against $B_{ij}/D^2$ is at most
$D^{-1/2+o(1)}$. Now apply (4) and the relative estimate for
$Z$ in Disk §7.

For the last line first take $A_*\le s^{-2}\sqrt D$. Add a
skew pair of entries $\pm u$ to $M_D(f)$ in node coordinates,
$|u|\le D^{-30}$. This merely increases the error allowance
in Disk (10) by a factor two. Thus the upper bound in Disk §7
for the absolute Pfaffian ratio is unchanged up to constants,
also for complex $u$, since the infinite matrix there still
comes from real $f$. The coefficient of $u$ gives the
normalized Pfaffian minor, at cost $D^{30}$ by Cauchy's
estimate. This bounds each weighted term of (5) up to polynomial
factors by (4) in cofactor form, without any invertibility
requirement. For larger $A_*$ use positivity on the circle
and bound the entire sector by the full discrete circular
ensemble with the same odd source, divided by the probability
of the split event. Disk §7 gives the required bound.

## 3. Integrating out the split signs

Let $C$ be the matrix in Disk (12), and set
$$
 p=R(I+C)e_1,\quad q=R(I-C)e_1,\quad K=C(I-C)^{-1}.
$$
Write $\ell$ for the vector with entries
$\ell_n=(\cos n\alpha-\cos n\beta)/\sqrt n$, where
$\alpha=\theta_i,\beta=\theta_j$. With one double and one empty,
$X=\pm\ell$. The ratio of the full image weight to its circular
weight, up to a single constant valid in every sector, is
$$
                 \exp\big((Y+iX)^t C(Y+iX)\big),\qquad
              L=p^tX+i q^tY,\quad \bar L=p^t X-i q^tY.             \tag{6}
$$
To check this use the Grunsky expansion for both selected
and complementary pairs. In each Fourier mode the two sums
are their common half total plus and minus $X_n-iY_n$ after
normalization. The diagonals omitted by the Vandermonde also
have fixed total. The common constant cancels. The two linear
identities follow from the first column.

Apply (5) to the ratio of generating functions for
$\exp(t L+u\bar L)$ in the one-double sector and the split
sector. Here the numerator includes the factor $1/D$ from
differentiation at zero. With unnormalized sums in the two
sectors let this ratio be $J_D(t,u)$. Uniformly on a fixed
complex bidisk about zero the result is
$$
 J_D(t,u)=\sum_{i<j} w_{ij}e^{-\ell^t K\ell}
 \cosh\left(t R(x_i-x_j)+u\big(2(\gamma(x_i)-\gamma(x_j))
                                      -R(x_i-x_j)\big)\right)+o(1).
                                                                    \tag{7}
$$
We detail the integral and errors since the bulk terms in this
ratio can grow with $D$.

Truncate to $n\le N=\lceil 20\log D/s\rceil$. The exponents
in (6) and the sources have uniform error $O(D^{-6})$ for
all sign strings by Disk (12). To bound the absolute cost of
this replacement note that the real part of the quadratic is
$Y^t C Y-X^t C X$. On these two sectors $\|\Lambda X\|^2\le
C_1(1+|\log s|)$, where $\Lambda_{nn}=e^{-sn/2}$. For the
$Y$ term use $Y^t C Y\le \|\Lambda Y\|^2$. The Gaussian
bound below with $C_0=I$ controls the integral of this majorant
with the real linear sources by $D^{o(1)}$ in the split law
and in its weighted deleted sum. This proves the required
absolute control.

For clarity use $b=\sqrt2\Lambda z$ with complex Gaussian $z$
as in Disk §8, so $\mathbb E bb^t=2C$ on the truncated space.
The integral representing (6) inserts
$$
       e^{i b^t X+(t+u)p^tX},\qquad
       f_n=\big(b_n+i(t-u)q_n\big)/\sqrt n
$$
as the outside factor and the sine source. With $W$ as in
Disk §8, $A_*\le C_1 s^{-1/2}(1+W)$ and the outside factor is
bounded by $\exp(C_1 s^{-1/2}(1+W))$. As there, the Gaussian
integral is controlled by an exponent
$(1/2-cs)W^2+C_1 s^{-4}$, plus $O(\log D)$ for the polynomial
in the last line of (5). This last allowance is only needed
on $A_*>(\log D)^{3/4}$, whose contribution is smaller than
any power of $1/D$ by the bound
$W^2\ge c s(\log D)^{3/2}$ there. On the smaller range, (5)
and the extended small-source estimate of Disk (6) give
integrated absolute error $D^{-1/2+o(1)}$ on replacing the split
or deleted generating functions by $e^{S(f)}$. The same argument
works for the real majorant above by taking $C_0=I$, omitting
the $X$ terms in the Gaussian integral and retaining only the
real linear sources.

The replacement is equivalent to using an independent real
$Y$ with covariance $I/2$ in (6). Gaussian interchange is
justified as in Disk §8. Relative to $X=0$, integrating $Y$
gives exactly
$$
 \exp\left(-X^t K X+(t+u)p^t X
                   -(t-u)q^t(I-C)^{-1} C X\right).
$$
The linear term is $t R e_1^t X+u(2p-R e_1)^t X$.
The common split integral equals
$\det(I-C)^{-1/2}\exp(-(t-u)^2 R^2(1-C_{11})/4)$, bounded
away from zero by $e^{-O(1/s)}$. The ratio after division
grows at most $D^{o(1)}$ by (5), (12) of Disk and
$\|(I-C)^{-1}\|\le C_1/s$. Extending $K$ and the sources
back to all modes has negligible cost since
$$
      K=C+C(I-C)^{-1}C
$$
has the same diagonal exponential factors as $C$, up to a
norm factor $O(1/s)$. The resolvent identity bounds the cost
of replacing the truncated inverse on the middle space by
$O(s^{-2}e^{-sN/2})$. Finally average the two orientations to
obtain (7).

By symmetry in the original subset and complement,
$V_D'(0)=\partial_t\partial_u J_D(0,0)$. This follows by
differentiating the logarithm of the full unnormalized
partition sum first in $\lambda$. Thus in (7) we retain the
product of the two coefficients in the hyperbolic cosine.

## 4. A continuum kernel for the last modes

Use $d\alpha/\pi$ in the sine basis $\sqrt2\sin n\alpha$,
$n\ge1$. The finite orthonormal grid basis uses that same
normalization for $1\le n<D$ and $\sin D\alpha$ for its last
member. As in §2, $\Sigma A\Sigma$ in this basis is $-G_D$,
where $G_D$ has subdiagonals $(n+1/2)/2$, $1\le n<D$,
with the last one multiplied by $\sqrt2$.
The infinite matrix with the ordinary factors represents
$$
      G=\sin\alpha\,\partial_\alpha+\tfrac12\cos\alpha.
$$
Every entry of $G_D^{-1}$ with both indices less than $D-1$
is exactly the corresponding sine coefficient of
$$
 U(\alpha,\beta)=
        \frac{\pi\,\operatorname{sgn}(\alpha-\beta)}
                    {2\sqrt{\sin\alpha\sin\beta}} .
$$
Indeed the kernel is integrable, skew, and $G_\alpha U$
is the identity kernel, by writing $G$ as the derivative
between two multiplications by $\sqrt{\sin\alpha}$. The
integration by parts against sine functions has no endpoint
term. Entries with both indices of the same parity vanish
by reflecting both angles about $\pi/2$. The matrix equation
on the odd rows of $G$ now determines each even row of the
inverse recursively, and skew symmetry determines the rest.
These same recursions hold in the finite matrix up to the
last link. No bounded inverse on the infinite Hilbert space
is required.

Use (3) for the sum obtained after differentiating (7).
In full-square form it is
$$
 \frac1{2D}\sum_{i,j} (\Sigma A^{-1}\Sigma)_{ji}
                  T(\theta_i,\theta_j),\qquad
 T(\alpha,\beta)=-R\sin\alpha\sin\beta\,
 e^{-\ell^t K\ell}
             [2(\gamma(x)-\gamma(y))-R(x-y)] .
$$
This kernel is odd separately in the two arguments and zero
on the diagonal. Its sine expansion can be cut off at $D/2$
in both variables at an error smaller than any inverse power
of $D$. In fact the first column expansion of $F$ and the
diagonal factors of $K$ extend it to strips of width $s/16$
with bound $\exp(O(s^{-2}))$. The inverse matrix has only
polynomial norm and $U$ is integrable. For the truncated
expansion the preceding exact coefficient identity gives
the double integral of $-U(\beta,\alpha)T(\alpha,\beta)/2$
with measures $d\alpha/\pi,d\beta/\pi$ by discrete sine
orthogonality. This is (2) with $\exp(-\ell^t K\ell)$ in place
of $K_H$.

## 5. Computing the exponential by the interior map

On the upper arc write
$j(F(e^{i\theta}))=e^{i\phi(\theta)}$. For $x=\cos\alpha$,
$y=\cos\beta$ the identity is
$$
                         e^{-\ell^t K\ell}=K_H(x,y).                 \tag{8}
$$
To prove it, prescribe the imaginary boundary function
$\sum_n\ell_n\sin(n\theta)/\sqrt n$. On the upper arc this
is $\pi/2$ on $(\alpha,\beta)$ and zero elsewhere, with
values at the endpoints immaterial. Use the odd extension
to the lower arc. On a disk its real harmonic conjugate,
using real plus $i$ times imaginary, is up to a constant
$$
  \sum_{n\ge1}\ell_n\cos(n\theta)/\sqrt n
       =\tfrac12\log\left|\frac{\cos\theta-y}{\cos\theta-x}\right|.
$$
These are the usual Fourier sums of the logarithm. In the
interior of the image domain use the disk coordinate $j$
instead. The real part is then the same formula with $H$
applied separately to the three cosines.

On the other hand the normalized Faber polynomials of Disk §8
give the relation between the real and imaginary traces in
the exterior angles. A real Faber vector $v$ has cosine
vector $(I+C)v$ and sine vector $(I-C)v$ in the indicated
normalization. Thus for sine vector $\ell$ the cosine vector
is $(I+C)(I-C)^{-1}\ell=\ell+2K\ell$. This use of the
nonsquare-summable vector is legitimate. First replace
$\ell_n$ by $r^n\ell_n$ for $0<r<1$. The Faber combination
with $v=r^{\bullet}\ell+K(r^{\bullet}\ell)$ then converges
on the closure by exponential decay and the bounded boundary
expansions. As $r$ increases to one the imaginary functions
converge in $L^2$ on the boundary, also in the interior disk
angle by the smooth diffeomorphism. Conjugation there is
continuous modulo constants by the Fourier formula. The
$K$ term converges uniformly by its diagonal factors.

Consequently up to a constant independent of $\theta$,
$$
 2\sum_{n\ge1}(K\ell)_n\cos(n\theta)/\sqrt n
    =\frac12\log
     \frac{[H(\cos\theta)-H(y)]/(\cos\theta-y)}
          {[H(\cos\theta)-H(x)]/(\cos\theta-x)} .
$$
Both sides extend continuously at the two marked angles.
Subtract the value at $\beta$ from the one at $\alpha$ to
get (8). This proves (2).

On the unit disk put $\gamma(x)=H(x)=x$. Then (2) gives
$$
 \frac1{2\pi}\int_{-1<y<x<1}
      \frac{x-y}{(1-x^2)^{1/4}(1-y^2)^{1/4}}\,dx\,dy =\frac13 .
$$
For example use symmetry, integrate the term with $x$
first in $x$ from $y$ to one, and then integrate
$(2/3)\sqrt{1-y^2}$ in $y$ and double the result.

## 6. Why the correction vanishes on the orbit sequence

First there is a uniform bound
$$
                  \int_{[-1,1]^2} K_H^2\,dx\,dy\le C_2.            \tag{9}
$$
In fact the integral over $x<y$ is that of
$(y-x)\sqrt{H'(x)H'(y)}/(H(y)-H(x))$. Write $y-x$ as
the integral of $\mathbf1_{x<t<y}$ in $t$. For each $t$ the
remaining integral is at most
$\pi\sqrt{(1+t)(1-t)}$. Change variables to $H(t)-H(x)$
and $H(y)-H(t)$ and use the $L^2$ bound $\pi$ of
$1/(u+v)$ on the positive half-line. The latter follows by
the Schur test with weight $u^{-1/2}$. The two input functions
are reciprocal square roots of $H'$ transported to these new
coordinates, which gives their stated norms.

We claim $K_H\to0$ in measure on the square. We will only use
the periodic ray pairing for $M$. By
[Schleicher's Theorem 1.1 and §3](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4),
every periodic angle of period $n>1$ pairs with a distinct angle
of the same period, and the corresponding rays land together.
Different pairs have distinct landing points. Each pair together
with its common endpoint and infinity is a Jordan curve. Thus
the chords in angle space do not cross.

**Separation of almost every pair of directions.** In turns,
the grid of nonzero angles $k/(2^p-1)$ for prime $p$ consists
of angles of exact period $p$. If one discards any finite set
of ray pairs, for all large primes every point in that grid
still has its mate on the grid at distance at least $1/(2^p-1)$.
Fix a nonperiodic angle. The set of angles on the same side
of every remaining chord as that angle has measure zero.
Indeed in an interval of radius $3/(2^p-1)$ about any point
one finds a grid point within $1/(2^p-1)$. On one of its
two sides the whole next grid spacing must be absent from
the set, apart from endpoints. This precludes density one
at any point. By Fubini and countably many finite exclusions,
almost every pair of angles is separated by infinitely many
chords.

Take three separating chords for two such distinct upper angles.
They are ordered between them by noncrossing. Choose compact
angular intervals about the two angles inside the two extreme
sectors. The corresponding closed plane sectors in any fixed
bounded disk avoid the middle ray pair and its landing point
$z_*$, since the different ray pairs are disjoint except at
infinity. Every path between the sectors must cross the middle
pair.

**The two boundary intervals separate in the interior chart.**
For all large $D$ the images by $F$ of the chosen arcs still
lie in the corresponding extreme sectors. Indeed the true
exterior coordinate $\Phi(c)$ of $M$ satisfies
$$
         \Phi(F(e^{i\theta}))=R e^{i\theta}
                           \exp\big(O(1/(D h^2))\big)
$$
uniformly. To see this put $c=F(e^{i\theta})$ and use the
tail of the product for $\Phi$ starting at $Q(c)$.
The logarithmic correction is the sum for $l\ge m$ of
$2^{-l-1}\log(1+c/P_l(c)^2)$, continued from infinity. The
parameters are bounded here and $|P_m|=h$, so the bound
follows from growth after time $m$. The formula holds by
analytic continuation in the exterior, where
$|c|\le 2|Q(c)|^{1/D}$ and all these logarithms use the small
branch. The product has the defining Green modulus and the
normalization at infinity.

Write $\Omega_D=\{|Q|<h\}$. These domains stay in a fixed
bounded disk and their closures eventually avoid every compact
set in the exterior of $M$ by uniform escape there. Consequently
the part of the middle ray pair meeting $\overline\Omega_D$
is inside a disk $B(z_*,r_D)$ with $r_D\to0$. Every path in
the upper part of $\Omega_D$ joining the two image arcs must
cross a round annulus about $z_*$ with inner radius $r_D$
and some fixed outer radius. The extremal length of this
family therefore tends to infinity, by testing the density
$|z-z_*|^{-1}$ in this annulus.

The conformal map $-(j+1/j)/2$ sends the upper part of
$\Omega_D$ onto the upper half-plane and the two arcs to
the negatives of $H(I),H(J)$, with $I,J$ the corresponding
cosine intervals. It follows that
$$
 \int_I\int_J \frac{H'(x)H'(y)}{(H(x)-H(y))^2}\,dy\,dx\to0.
$$
Indeed this integral is invariant under fractional linear
changes of the image intervals. Normalize them to
$[-1,-r],[r,1]$ with $0<r<1$. The semicircles centered at
zero of radii from $r$ to one give an extremal length upper
bound $\pi/\log(1/r)$ by Cauchy–Schwarz. Hence $r\to1$,
proving the claim.

This gives $K_H\to0$ in fourth mean on each such rectangle.
A countable family of these rectangles covers almost all
of the square, so we have convergence in measure. With (9)
we obtain weak convergence to zero in $L^2(dx\,dy)$. In (2)
the bracket is bounded, and the factor left on changing
variables to $x,y$ is
$(1-x^2)^{-1/4}(1-y^2)^{-1/4}$, in $L^2$. Positivity of
$K_H$ now gives the asserted zero limit.

In particular replacing the first correction by its circular
value would add $1/3$ instead of zero. The calculation does
not exchange a derivative at zero with evaluation at $\lambda=D$.
The full response in (1) is still open.
