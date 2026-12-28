# Uniform approximation of the noise threshold by finite words

A trap for $f_c(z)=z^2+c$ at noise $h\ge0$ is a nonempty compact $K\subset\mathbb C$ with $f_c(K)+h\overline{\mathbb D}\subset K$. Write $R=R(c)$ for the largest such $h$, as in the [area formula](Noise.md). This paper proof replaces the unrestricted perturbations by finite polynomial equations with a specified inverse branch. It gives a uniform bound for the radius and an integrated bound over positive noise levels. Neither bound gives an area error at zero.

## 1. The distinguished inverse branch

Suppose $f_c$ has a finite attracting cycle $\xi_0,\ldots,\xi_{p-1}$ of least period $p$. No assumption about the critical point under arbitrary perturbations is needed.

For any multiple $N$ of $p$ with cyclic indices, define

$$
 T(Z)_j=Z_{j+1}-Z_j^2-c,\qquad Z^0_j=\xi_{j\bmod p},
 \qquad \mathcal P_h=\{v\in\mathbb C^N:\|v\|_\infty<h\}.
$$

Let $R_N$ be the radius of the holomorphic inverse branch at $Z^0$ on centered polydisks. Equivalently, it is the supremum of $h$ for which there is a holomorphic $\Phi:\mathcal P_h\to\mathbb C^N$ with $T\circ\Phi=\mathrm{id}$ and $\Phi(0)=Z^0$. The following identities and estimates hold.

$$
 \begin{aligned}
 R_N&=\min_\gamma \max_{0\le t\le1}\|T(\gamma(t))\|_\infty,
       &&\gamma(0)=Z^0,\quad \prod_j2\gamma_j(1)=1,\\
 R&=\inf_{p\mid N,\ N\ge1}R_N,\qquad R_{kN}\le R_N,\qquad
 &&0\le R_N-R\le 2048/N.                         \tag{1}
 \end{aligned}
$$

The minimum is over continuous paths. A minimizing path can be chosen by lifting a straight radial line in the polydisk up to its first singularity. Every such singular endpoint on the inverse branch satisfies

$$
 |T(Z)_j|=R_N,\qquad n_{j+1}=\frac{T(Z)_j}{R_N},\qquad
 n_{j+1}=\frac{Z_j}{|Z_j|}n_j,\qquad \prod_j 2Z_j=1.           \tag{2}
$$

Thus the whole alphabet is active, with the same exact normal propagation as for the [explicit local branches](NoiseContacts.md). The choice of the accessible sheet in (1) is essential. An arbitrary singular switched orbit need not obstruct a trap.

### 1.1. Invertibility, connected components and the finite minimum

The map $T$ is proper with finite fibers. If $T(Z)=v$ then $M=\max|Z_j|$ satisfies $M^2\le M+2+\|v\|_\infty$. Also $Z_0$ solves the polynomial fixed point equation for the word with parameters $c+v_j$ and determines every other coordinate. Solving the cyclic linearization shows that the critical locus is $\prod_j2Z_j=1$. In particular the base point is regular. Inverse branches agree on nested polydisks by uniqueness and analytic continuation.

When $\Phi$ exists, its image is the whole connected component of $T^{-1}(\mathcal P_h)$ containing $Z^0$. It is open by the inverse theorem, and relatively closed there since $Z=\Phi(T(Z))$ is a closed condition. Conversely if that component contains no critical point, the restriction of $T$ is a proper local biholomorphism onto the polydisk, hence a connected covering of a simply connected domain. This gives the inverse. The radius is finite. Indeed $D\Phi(0)$ has a coordinate derivative of modulus at least $1/2$ by differentiating in the immediately preceding letter, whose coefficient is $1/(1-\prod_j2Z^0_j)$. The growth bound $M=O(1+\sqrt h)$ on the polydisk and Cauchy's inequality give $h\le C$. This also bounds all inverse coordinates and all letter costs in (1) absolutely.

The inverse extends continuously to the closed polydisk of radius $R_N$. At a boundary point $v$ its cluster set is the nested intersection of the compact connected closures of images of $\mathcal P_{R_N}$ intersected with shrinking balls about $v$. It is nonempty and lies in the finite fiber of $v$, hence is a singleton. At least one of these boundary values is critical. Otherwise local holomorphic inverses at every boundary point continue the branch across smaller balls centered on the boundary. These agree on overlaps by uniqueness, since the intersection of two overlapping balls centered in the closed polydisk meets its interior by convexity. Compactness would extend the branch to a larger polydisk.

Any path of cost strictly less than $R_N$ stays in the inverse component and therefore avoids critical points. Conversely a critical boundary value $Z=\Phi(v)$ is reached by the continuous path $\Phi(tv)$, $0\le t\le1$, of cost $R_N$. This proves the minimum formula. Repeating the path $k$ times in the cyclic coordinates proves $R_{kN}\le R_N$.

Every trap of radius $h>0$ contains the autonomous attracting cycle, by [the trap argument](Noise.md#1-traps-and-the-attracting-period). For a path starting at this cycle with letter costs strictly below $h$, every coordinate stays in the trap's interior. Indeed the set of times when all coordinates are in the compact trap is closed and each such time has all coordinates in its interior by the strict letter margin, so this set is open as well. A critical endpoint is impossible, because a fixed point of multiplier one for the word in the interior violates Cauchy estimates. The first nonlinear coefficient at such a fixed point grows linearly under iteration while the iterates stay in the compact trap. Hence $R\le R_N$.

### 1.2. All letters are active on the first singular sheet

Let $Z=\Phi(v)$ be a critical boundary value and let $I=\{j:|v_j|=R_N\}$. No direction $d$ can satisfy

$$
 \Re(\bar v_j(DT(Z)d)_j)<0\qquad (j\in I).                     \tag{3}
$$

Otherwise choose a small fixed $\sigma>0$. For every $Z'$ sufficiently close to $Z$ that lies over the open polydisk, the segment $Z'+td$, $0\le t\le\sigma$, stays over it. This follows by strict decrease of all active squared moduli in a neighborhood and slack for the others. Its endpoint lies in a ball about $Z+\sigma d$ entirely over the open polydisk. Consequently all nearby preimages lying over the open polydisk belong to the same component. This must be the inverse component since $Z$ is a limit of that component.

But the fixed point $Z_0$ has multiplicity at least two for the word with controls $v$. For all nearby letter vectors in the open polydisk, Rouché gives at least two roots counted with multiplicity near $Z_0$, whose remaining coordinates are near $Z$ by continuity of the successive letters. They cannot be multiple since the component is nonsingular, and cannot be distinct since $T$ is injective there. This contradiction proves the assertion.

The complex image of $DT(Z)$ is the hyperplane

$$
 \sum_j b_j\,\delta v_j=0,\qquad b_j=\prod_{\ell=j+1}^{N-1}2Z_\ell .
$$

All the $b_j$ are nonzero. A slack coordinate would allow arbitrary inward variation of the active ones, compensating in that coordinate. Thus all coordinates are active. By real linear separation of the image of $d\mapsto(\Re(\bar v_j(DT(Z)d)_j))_j$ from the open negative orthant, there are nonnegative weights $\lambda_j$, not all zero, with $\sum_j\lambda_j\Re(\bar v_j\delta v_j)=0$ on the hyperplane. As the hyperplane is complex this gives $\lambda_j\bar v_j=\gamma b_j$ for a common nonzero complex scalar $\gamma$. Every weight is positive, and the phases of the controls are a common unit times $\bar b_j/|b_j|$. Taking ratios gives (2), including the wrap-around by the unit multiplier.

For a fixed $N$ the minimum cost is algebraic at algebraic parameters. One way to see this uses semialgebraic connected components in the family $T^{-1}(\mathcal P_h)$ and quantifier elimination, or the finite trivialization theorem for semialgebraic families with marked base and critical subsets. Marking a different phase of the attracting cycle just renumbers the coordinates. These finite characterizations do not give a polynomial-time algorithm.

## 2. From a finite inverse to a one-step trap

Set $r=R_N$. To close up the images of the inverse branch under one new letter, reserve more margin in the older controls. The derivative estimates below show why moving those controls costs only $O(1/N)$, even as the new letter ranges over almost the entire disk.

Use absolute constants $M=4,\ C=8M=32$. On a polydisk of radius $h<r$ the maximum over all inverse coordinates has supremum $B$ satisfying $B^2\le B+2+h$. Differentiating the immediately preceding letter at zero gives a derivative of modulus at least $1/2$, so $h\le 2B$ by Cauchy. This gives $B<4$ and $r\le8$.

Suppose $r>2048/N$, since otherwise (1) already holds. For a point $v$ on the inverse branch write $Z=\Phi(v)$, $a_i=2Z_i$, $\mu=\prod_i a_i$, $\kappa=|\mu|$ and
$$
 P_{i,k}=\prod_{\ell=1}^k |a_{i-\ell}|,\qquad
 L_i=\sum_{k=1}^N b_{i-k}P_{i,k-1}
$$
for margins $b_i$ satisfying $C/N\le b_i\le r-|v_i|$. Indices are cyclic and $P_{i,0}=1$. The linear equations for the derivative and one-dimensional Cauchy estimates in aligned directions give
$$
 \partial_{v_{i-k}} Z_i=\frac{\prod_{\ell=1}^{k-1}a_{i-\ell}}{1-\mu},\qquad
 L_i\le M|1-\mu|,\qquad
 L_{i+1}=(1-\kappa)b_i+|a_i|L_i.                               \tag{4}
$$
If $\kappa=1$ some $i$ has all backward products $\ge1$ by choosing a cyclic maximum of the running prefix products. Then $L_i\ge C>2M$, impossible. By continuity along the line from zero, $\kappa<1$. Multiplication in (4) gives $\kappa\le\exp(-(1-\kappa)\sum_i b_i/(2M))$, excluding $1/2\le\kappa<1$ because $-\log\kappa\le2(1-\kappa)$ on this interval and $\sum b_i\ge C$. Thus
$$
 \kappa\le e^{-\sum b_i/(4M)},\qquad
 P_{j,K-1}L_{j-K+1}\le L_j e^{-\sum_{k<K}b_{j-k}/(4M)}.          \tag{5}
$$
The second claim follows by telescoping $|a_i|L_i/L_{i+1}\le\exp(-b_i/(4M))$. Both bounds allow zero derivatives.

For $k=1,\ldots,N$ let
$$
 d_k=\min\{r,C/(N+1-k)\},\qquad
 D_j=\{v:|v_{j-k}|\le r-d_k,\ 1\le k\le N\}.
$$
In $D_j$ the prospective outgoing control $v_j$ is zero because $d_N=r$. In $D_{j+1}$ that control may range up to $r-d_1$. Define $S=\bigcup_j\Phi_j(D_j)$, compact and nonempty. Given $x=\Phi_j(v)$ with $v\in D_j$, move each past control $v_{j-k}$, $1\le k<N$, to its radial projection onto the closed disk of radius $r-d_{k+1}$. Also move $v_j$ from zero to $w$ with $|w|\le r-d_1$. Denote the resulting vector by $v'(w)\in D_{j+1}$. During straight-line interpolation the fixed margins $b_{j-k}=d_k$ for $1\le k<N$ and $b_j=d_1$ satisfy (4).

At each point of that interpolation the derivative of $Z_j^2$ in $v_j$ is $\mu/(1-\mu)$. Its contribution to the total speed of $Z_j^2$ is bounded by $2r\kappa$. There is an unsaturated range $1\le k\le K_0<N$ with $d_k<r$. Put $q=\lfloor C/r\rfloor\ge1$, so $K_0=N-q$. By summing just this range,
$$
 2r\kappa\le 2r\exp\left(-\frac C{4M}\sum_{m=q+1}^{N}\frac1m\right)
 \le 2r\left(\frac{q+1}{N+1}\right)^2
 \le\frac{8C}{N}.                                               \tag{6}
$$
Here $q+1\le2C/r$ and $Nr>C$.

The past controls have speeds at most $d_{k+1}-d_k$, zero after $K_0$ and at most $d_k/(N-k)$ before or at $K_0$. Let
$$
 T_K=\sum_{k=K}^{K_0}d_k P_{j,k-1}.
$$
The sum is at most $P_{j,K-1}L_{j-K+1}$ by (4), hence by (5)
$$
 T_K\le2M\left(\frac{N+2-K}{N+1}\right)^2,\qquad 1\le K\le K_0.
$$
Summation by parts gives
$$
 \sum_{k=1}^{K_0}\frac{d_kP_{j,k-1}}{N-k}
 =\frac{T_1}{N-1}+\sum_{k=2}^{K_0}\frac{T_k}{(N-k)(N-k+1)}
 \le\frac{14 M}N,
$$
using $(l+2)^2/(l(l+1))\le5$ for $l\ge1$. The past controls thus contribute at most $56M^2/N$ to the speed of $Z_j^2$ by (4) and $|a_j|/|1-\mu|\le4M$. Combining with (6) and integrating,
$$
 |\Phi_j(v'(w))^2-x^2|\le(56M^2+8C)/N < 1500/N .
$$

If $|u|\le r-2048/N$, the circle $|w-u|=1500/N$ lies inside $|w|<r-d_1$. Rouché gives a $w$ inside this circle with $w-u+\Phi_j(v'(w))^2-x^2=0$. This proves $f_c(x)+u=\Phi_{j+1}(v'(w))\in S$. Thus $S$ is a compact trap at radius $r-2048/N$, proving (1).

## 3. The global error

Write $dm=dA/\pi$. For each positive integer $n$, define $E_n(c)$ by selecting $N=p\lfloor n/p\rfloor$ when $c$ has attracting period $p\le n$ and taking $R_N$ there, and setting $E_n(c)=0$ otherwise. Then
$$
 \sup_c |E_n(c)-R(c)|\le 4096/n .
$$
Indeed $N\ge n/2$ in the first case, and the [period bound](Noise.md#2-control-by-the-immediate-basins) $R(c)\le p^{-3/2}$ suffices in the second. The selected functions are semialgebraic over the rationals by connected components in the finite semialgebraic family in §1.1. For $A(h)=m\{R\ge h\}$ and $A_n(h)=m\{E_n\ge h\}$ it follows that
$$
 \int_0^\infty |A_n(h)-A(h)|\,dh\le 16384/n .
$$
Both functions come from radii supported in $|c|\le2$. This is an integrated error over thresholds. It gives no uniform error at $h=0^+$ where the area of long periods is precisely at issue.

## 4. Equality for the contact examples

For the [real main branch and the period-two center](NoiseContacts.md) we have $R_N=R$ for $N=2$ and $N=4$, respectively, and therefore for every multiple of those lengths. This also holds on their indicated complex neighborhoods.

Indeed choose the initial phase whose attracting point lies in the certifying disk. This does not change $R_N$ since cyclic shifts simply permute the controls. Let $v$ denote the certifying controls and $G_t$ the word at $tv$, $0\le t\le1$. It suffices that the disk is preserved by every full block at radius $R$ and the last letter varies through the full allowed disk. For $t<1$ the last letter has positive slack, so $G_t$ sends the closed disk strictly inside itself. The point of the inverse branch at $tv$ is thus a fixed point inside the disk, by continuity from zero. At $t=1$ there is a boundary fixed point of multiplier one.

Conjugate by the disk chart, write $x_t$ for the distinguished fixed point, and keep $G_t$ for the conjugated word. Schwarz–Pick with $x_t$ gives

$$
 \frac{|G_t(z)-x_t|^2}{1-|G_t(z)|^2}\ \le\
 \frac{|z-x_t|^2}{1-|z|^2}.
$$

Take a cluster limit $x$ as $t\uparrow1$ and iterate the resulting inequality for $G_1$. Since $G_1^n(z)$ tends to the contact by [the half-plane argument](NoiseContacts.md#1-an-upper-certificate-and-a-disk-calculation), its left side would diverge if $x$ differed from the contact. Therefore the selected sheet necessarily reaches that contact. This is a singular endpoint for the inverse since the multiplier is one. Thus $R_N\le R$, and the converse was proved in §1.


## 5. A forward test with a smaller error

If there is an attracting cycle of least period $p$ with $p^3\le N^2$, define $H_N(c)$ as the largest $h\in[0,1/4]$ such that from each cycle point all words of length at most $N$ with letters in $\overline D(c,h)$ stay in $|z|\le2$. This maximum exists by continuity. Otherwise put $H_N=0$. The test uses only polynomial inequalities and quantifiers over reals. Then
$$
                 \boxed{\sup_c |H_N(c)-R(c)|\le 18/N.}           \tag{7}
$$
Outside the selected periods this follows from [the period bound](Noise.md#2-control-by-the-immediate-basins). Inside them $h=H_N(c)\ge R(c)$ since every positive trap contains the attracting cycle and lies in $K_c\subset\{|z|\le2\}$. We build a trap at $h-18/N$ when $h>18/N$.

Use margins $b_i=\min(h,6/(i+1))$ for $0\le i<N$. Let $S$ be the set of endpoints $z_N$ of
$$
 z_0=\xi_j,\qquad z_{i+1}=z_i^2+c+v_i,\qquad |v_i|\le h-b_i
$$
over all initial phases $j$. This set is nonempty and compact. Since $v_0=0$, removing the first letter leaves a word starting at $\xi_{j+1}$. To prepare the shift, move each $v_i$ for $1\le i<N$ to its closest point in $|v_i|\le h-b_{i-1}$ along a straight segment in time one. All original bounds continue to hold.

At each time put $a_i=|2z_i|$, $L_0=0$ and $L_{i+1}=b_i+a_iL_i$. This is the sum of the moduli of the partial derivatives of $z_{i+1}$ weighted by the control margins. Cauchy's estimate on the unit disk with the margins aligned in phase gives $L_{i+1}\le2$ by the forward test. We claim
$$
                        |\dot z_i|\le \frac{3L_i}{2i},\qquad i\ge1 .
$$
This holds while all controls used so far are fixed. When $b_i<h$ we have $b_{i-1}-b_i\le b_i/i$. From the bound at $i$ we obtain
$$
 |\dot z_{i+1}|\le a_i\frac{3L_i}{2i}+\frac{b_i}{i}
  =\frac{3L_{i+1}}{2i}-\frac{b_i}{2i}
  \le\frac{3L_{i+1}}{2(i+1)}
$$
since $b_i=6/(i+1)\ge3L_{i+1}/(i+1)$. This proves the claim.

The endpoint moves from $x$ to $x'$ by at most $3/N$, so $|f_c(x)-f_c(x')|\le12/N$. After removing the first letter the remaining controls satisfy their new bounds. For $|u|\le h-18/N$ append $u+f_c(x)-f_c(x')$, of modulus at most $h-6/N=h-b_{N-1}$. Its endpoint is $f_c(x)+u\in S$, proving (7). The integrated area error of §3 for this test is therefore at most $72/N$.

## 6. Sharpness of the order for both tests

Choose an irrational bounded-type angle $\theta$, put $\lambda=e^{2\pi i\theta}$ and $c_*=\lambda/2-\lambda^2/4$. By [Siegel linearization](https://arxiv.org/pdf/math/0502354#page=5) there is a conformal chart $\phi$ near zero with $\phi(0)=\lambda/2$ and $f_{c_*}\phi(w)=\phi(\lambda w)$. Work on a closed disk of radius $2s>0$ compactly in this chart, with image inside $|z|<2$. A letter $c_*+v$ for sufficiently small $v$ acts there by $w\mapsto\lambda w+O(|v|)$, uniformly by the bounded derivative of the inverse on a neighborhood of the image.

Take $N$ with $|1-\lambda^N|\ge1$, an infinite sequence by density. If $|v_j|\le\epsilon/N$ at every step, words of length at most $N$ send $|w|\le s$ into $|w|<2s$ and deviate from the corresponding rotations by at most $C\epsilon<s/2$ for a fixed sufficiently small $\epsilon$. On $|w|=s$ the fixed point equation of the full word differs from $(\lambda^N-1)w$ by less than $s/2$. Rouché gives exactly one root inside, necessarily simple. It depends holomorphically on the controls by uniqueness and the implicit function theorem.

Now choose $c_N$ in the main cardioid by replacing $\lambda$ by $(1-N^{-2})\lambda$. The attracting fixed point lies in the smaller chart disk, and $|c_N-c_*|=O(N^{-2})$. Thus for large $N$ the preceding bounds apply to all perturbations of $c_N$ by at most $\epsilon/(2N)$. The simple root at zero perturbation is the attracting fixed point. Its holomorphic continuation and intermediate iterates give the inverse branch in §1. Both $R_N(c_N)$ and $H_N(c_N)$ are at least $\epsilon/(2N)$, whereas $R(c_N)=O(N^{-2})$ by [the multiplier bound](Noise.md#2-control-by-the-immediate-basins). Neither uniform error is $o(1/N)$.
