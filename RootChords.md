# A test at a fixed nonzero input of the cyclic determinant

Informal argument, December 27. I tested using the divided differences of $P_{m+1}=P_m^2+z$ to compute [the cyclic determinant](CyclicRoots.md) at $\xi=1$. The precise loss comes from adding coefficients before squaring them. This test succeeds for all the ellipse examples there and fails for the Mandelbrot roots by a factor growing as a power of the degree.

Let $a=|M|/\pi$, $\Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n}$, $D=2^m$, $P_0(z)=z$. Write
$$
 \begin{aligned}
 B(s,t)&=\sum_{i,j\ge1} b_{i+j-1}s^it^j,\qquad
 Q(s,t)=\frac1{1-B(s,t)}=\sum_{i,j\ge0} q_{ij}s^it^j,\\
 Q(1/u,1/v)&=\frac{u-v}{\Psi(u)-\Psi(v)} .
 \end{aligned}                                                       \tag{1}
$$
For an ordered list $\gamma$ of pairs of strictly positive integers use $b(\gamma)=\prod_{(i,j)\in\gamma} b_{i+j-1}$ and let $s(\gamma)$ be its vector sum. Include the empty list. By [CyclicRoots (1)](CyclicRoots.md) and a geometric series,
$$
   \log(1+\lim_m\mathcal D_m(1))=\frac1a
               =\sum_\gamma |b(\gamma)|^2 .
$$
The desired independent evaluation is still missing. One tempting grouping is to apply the recurrence to all lists of a given sum. This gives $q_{ij}=\sum_{s(\gamma)=(i,j)}b(\gamma)$. Can we use its square in the sum? For $\Psi(u)=u-1/2+\lambda/u$ with $0\le\lambda<1$, the answer is yes, since only lists repeating $(1,1)$ contribute. For the actual $\Psi$,
$$
      \boxed{\displaystyle\sum_{i+j\le N}|q_{ij}|^2=N^{1+o(1)}.}     \tag{2}
$$
All coefficients through degree $D$ in (2) are already those of the inverse of $P_m^{1/D}$ at infinity, by the orbit recurrence. The same loss occurs **on the roots**, without truncating the series. Take $R=D^2$, $v_j=R^{1/D}\exp((2j+1)\pi i/D)$ and $x_j$ the corresponding roots of $P_m=-R$ as in CyclicRoots. Then
$$
     \boxed{\displaystyle \frac1{D^2}\sum_{i\ne j}
                 \left|\frac{v_i-v_j}{x_i-x_j}\right|^2
                     =D^{1+o(1)}.}                                  \tag{3}
$$
The upper bounds in (2), (3) are $O(N)$ and $O(D/\log D)$ respectively. The lower bounds hold with any exponent below one.

The relation to the orbit recurrence is explicit. Form $L_0(x,y)=1$ and
$$
              L_{k+1}(x,y)=(P_k(x)+P_k(y))L_k(x,y)+1 .
$$
This is the polynomial divided difference of $P_{k+1}$. At the distinct roots in (3) the reciprocal $1/(x_i-x_j)$ is exactly $\partial_x L_m(x_i,x_j)/P'_m(x_i)$. A way of preserving each ordered list separately would have to go beyond this computation.

## Upper estimates

For any univalent exterior map normalized like $\Psi$ and $|t|<1$,
$$
     \sum_{i\ge0}|[s^i]Q(s,t)|^2\le(1-|t|^2)^{-1}.                 \tag{4}
$$
Indeed write $\log Q(s,t)=\sum_{i\ge1} h_i(t)s^i$. The [Grunsky contraction](ExteriorTrace.md) gives $\sum i |h_i(t)|^2\le\sum |t|^{2i}/i$. For each $n$, expand the exponential over all multiplicity lists $(k_i)$ with $\sum i k_i=n$. By Cauchy–Schwarz the squared modulus of the coefficient is at most
$$
   \left(\sum \prod_i\frac{1}{i^{k_i}k_i!}\right)
   \left(\sum \prod_i\frac{(i|h_i(t)|^2)^{k_i}}{k_i!}\right).
$$
The first factor is $[s^n](1-s)^{-1}=1$. Summing the second over $n$ gives (4). At radius $e^{-h}$ in both variables, the mean square is therefore $O(1/h)$ for $0<h<1$. Take $h=1/N$ to obtain the first upper bound.

For (3) use (4) for the normalized map $2^{-1/D} f_m$ from [CyclicRoots §2](CyclicRoots.md#2-the-shorter-orbit-and-its-fourier-coefficients). At $h=D^{-1}\log(R/2)$ the quotient sampled on the two angular grids at radius $e^{-h}$ equals the one in (3). The discrete mean square is at most $(1-e^{-hD})^{-2}$ times the continuous mean square with $h$ replaced by $h/2$. Indeed, grouping both indices modulo $D$ as in the cyclic computation and applying Cauchy–Schwarz, the geometric sums of the squared extra damping factors give this bound. The diagonal can be omitted since all terms are nonnegative.

## A large family of short approaches

Use angular measure in radians and write $F(h,\theta)=\Psi(e^{h+i\theta})$. We need that for every $0<\alpha<1$ there is a probability $\nu$ on a compact subinterval of $(0,\pi)$, with $\nu(I)\le C |I|^\alpha$ for intervals, such that on its support, for every sufficiently small $h>0$,
$$
                         |\Im F(h,\theta)|\le C h^\alpha.             \tag{5}
$$
Choose $\beta\in(\alpha,1)$. By [Zakeri, Theorem 1.2](https://arxiv.org/pdf/math/0210382#page=2), reflection and Frostman's lemma we may start with the interval bound of exponent $\beta$ on a compact set of angles landing on the real slice. The landing condition is Borel by the radial Cauchy criterion. On the open upper strip $F$ takes values in the upper half-plane by symmetry and univalence. Put $Y=\Im F$.

For small $\epsilon>0$ one has
$$
  \int \frac{|\partial_h F(h,\theta)|^2}{Y(h,\theta)^{1-\epsilon}}
                     \,d\nu(\theta)\le C h^{\beta-2}.                \tag{6}
$$
To see this, use the submean inequality on disks of radius $h/2$ in the logarithmic coordinate, with Harnack comparison for $Y$ in each disk. A point is counted with weight at most $C h^\beta$. The remaining plane integral of $|F'|^2 Y^{-1+\epsilon}$ is bounded by change of variables, since the image is bounded in this collar and $y^{-1+\epsilon}$ is locally integrable up to the real axis.

Choose $\alpha(1+\epsilon)<\beta'<\beta$. Multiply (6) by $h^{1-\beta'}$ and integrate over a small fixed interval from zero. On a set of positive $\nu$-measure the resulting inner integral in $h$ is bounded uniformly. There $Y^{(1+\epsilon)/2}$ vanishes at zero and its change up to $h$ is at most $C h^{\beta'/2}$ by Cauchy–Schwarz. Restrict the probability to a compact subset of positive measure and normalize. This proves (5).

## Lower estimates

Fix $\alpha$ arbitrarily close to one and choose centers from (5) with disjoint intervals of radius $h/4$. A maximal such family has at least $c h^{-\alpha}$ members by the interval bound. Throughout the disk of radius $h/3$ around each $h+i\theta$ the image stays within $C h^\alpha$ of the real number $\Re F(h,\theta)$. Indeed Harnack comparison for $Y$ and the interior gradient estimate for a positive harmonic function give $|F'|\le C Y(h,\theta)/h$ there. Pair each interval with its reflection. In (1) the numerator stays bounded below and the denominator is at most $C h^\alpha$. The mean square on the two circles of radius $e^{-h}$ is at least
$$
                             c h^{2-3\alpha}.
$$
Take $h=(\log N)^2/N$. Terms of total degree larger than $N$ contribute at most $C e^{-h N}/h$ by the upper bound at $h/2$. This proves (2).

Finally take $h=D^{-1}\log R$. By the actual orbit recurrence, uniformly at $P_m(x_j)=-R$,
$$
                  \Phi(x_j)=v_j\exp(O(1/(DR^2)))
$$
for the exterior coordinate $\Phi=\Psi^{-1}$. Indeed $|x_j|\le3$ for large $m$ by escape, and the logarithm of the correction to $P_m^{1/D}$ is
$$
           \sum_{k\ge m} 2^{-k-1}\log(1+x_j/P_k(x_j)^2).
$$
The branches agree by continuation from infinity on the ray of targets, and the bound follows by squaring growth. Each interval of radius $h/4$ contains at least $c D h$ grid points. Even with the correction the corresponding roots therefore belong to the image disks estimated above. The reflected pair gives (3) with lower bound $c h^{2-3\alpha}$. This proves the divergence for the recurrence-based replacement only. It gives no obstruction to a finite expression for the desired value itself.
