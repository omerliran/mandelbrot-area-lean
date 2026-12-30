# The Green function between centers

Informal mathematics for review, December 30, 2026. Put $dm=dA/\pi$, $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $d=2^n$, $a=m(M)$, and take
$$
    \lambda=n^2,\qquad E=E_n=\{|P_n|< e^\lambda\}.
$$
Let $z_1,\ldots,z_d$ be the roots of $P_n$. Write $G$ for the positive Green function of $E$, with logarithmic pole of coefficient one. Let $f:\mathbb D\to E$ be any Riemann map, $u_i=f^{-1}(z_i)$, $\ell_i=1-|u_i|^2$, and form the complex symmetric matrix
$$
   C_{ij}=\frac{\sqrt{\ell_i\ell_j}}{2\lambda}
          \frac{z_i-z_j}{u_i-u_j}.
$$
Use $f'(u_i)$ for the divided difference on the diagonal. The singular values are independent of the choice of $f$. A disk automorphism changes the matrix only by multiplying rows and columns by unit phases.

Our first claim is
$$
 \boxed{\displaystyle
   \lim_n \frac1{2\lambda^2}
      \sum_{i\ne j}|z_i-z_j|^2G(z_i,z_j)
     =\lim_n\sum_{i,j}|C_{ij}|^2=a.}                                \tag{1}
$$
All pairs are ordered. In both limits one may take $n=o(\lambda)$ and $\lambda=o(d)$. Neither equality in (1) needs any statement about the area of the residual set. Using [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) we will identify the limit of the entire singular value list, as well as the distribution on pairs of parameters. The evaluation of the squared norm in finite constants is still open.

## 1. The exact identity

Let $E$ be any bounded analytic Jordan disk, $\mu$ a finite linear combination of point masses with real weights inside it, $U=G\mu$, and $\Pi$ the holomorphic Bergman projection on $L^2(E,dm)$. For a function $h$ holomorphic near the closure put
$$
    T_G(h)=\iint |h(z)-h(w)|^2 G(z,w)\,d\mu(z)d\mu(w)
$$
with diagonal value zero. Then
$$
 \boxed{\displaystyle
  T_G(h)=4\|\Pi(h'U)\|_2^2-2\|h'U\|_2^2
        =2\|h'U\|_2^2-4\|(I-\Pi)(h'U)\|_2^2.}                     \tag{2}
$$
For a check on the signs, take one atom at zero in the unit disk and $h(z)=z$. Then $U=-\log |z|$, $\|U\|_2^2=1/2$, and $\Pi U=1/2$. Thus the whole expression vanishes.

To prove (2) write
$$
 W(z)=\int(\overline{h(z)}-\overline{h(w)})G(z,w)d\mu(w),\qquad
 V(z)=\int|h(z)-h(w)|^2G(z,w)d\mu(w).
$$
Both vanish on the boundary and the zeros multiplying the logarithms give $W\in W_0^{1,2}$, $V\in W^{2,2}$. In distributions,
$$
 \Delta W=4\partial(\overline{h'}U),\qquad
 \Delta V=8\Re(h'\bar\partial W)-4|h'|^2 U.
$$
In particular $\bar\partial W-\overline{h'}U$ is antiholomorphic. Also $\bar\partial W$ is orthogonal to the antiholomorphic Bergman space, by approximation of $W$ by smooth functions of compact support. Therefore
$\bar\partial W=\overline{h'}U-\overline{\Pi(h'U)}$.
Now $T_G(h)=\int V\,d\mu=-\tfrac12\int_E U\Delta V\,dm$ by Green representation at the atoms. Substitution proves (2).

## 2. The center charges

Take $\mu=\lambda^{-1}\sum_i\delta_{z_i}$ in $E_n$. The sublevel is a Jordan disk with analytic boundary. Indeed every component contains a root, all roots lie in the connected $M$, and there are no holes by the maximum principle. Applying the proper map degree formula at a regular level strictly between 2 and $e^\lambda$ accounts for all $d-1$ critical points. The roots are simple, for example by reduction modulo two where $P_n'=1$. On $E_n$,
$$
     U(z)=1-\frac{\log|P_n(z)|}{\lambda},\qquad
     \epsilon_n:=\|U-1\|_2\longrightarrow0.                          \tag{3}
$$
The formula follows by uniqueness from the logarithmic coefficients and boundary values. For large $n$ the domains are contained in $|z|<4$, contain $M$, and have indicators converging to $\mathbf1_M$ by escape and $\lambda=o(d)$. Up to the sublevel $|P_n|<e^{-20n}$, we have $0\le U\le1+20n/\lambda$ and on $M$ also $U\ge 1-(\log 2)/\lambda$. For $t\ge20n$ the proof in [AddedZeros §1](AddedZeros.md#1-a-small-value-estimate) with threshold $e^{-t}$ gives
$$
          m\{|P_n|< e^{-t}\}\le 4\cdot16^{n+1} e^{-2t}.
$$
Indeed one return already bounds the attracting multiplier by $4^{n+1}e^{-t}$. Layer integration proves (3). For each fixed $h$ holomorphic near the closed disk of radius four, (2) now gives
$$
           T_G(h)\longrightarrow2\int_M |h'|^2 dm,
$$
since $\|(I-\Pi)(h'U)\|_2\le\|h'\|_\infty\epsilon_n$. This proves the first equality with $a$ in (1).

## 3. Removing the logarithm

Here is a quantitative replacement for any finite sum of positive point masses in the disk of §1. Use disk coordinates $u,v$, $z=f(u)$, $w=f(v)$, write $\mu$ also for the measure in those coordinates, and put
$$
  \ell_u=1-|u|^2,\quad s_u=\ell_u |f'(u)|,\quad
  \rho=\left|\frac{u-v}{1-\bar u v}\right|,\quad
  t=1-\rho^2,\qquad dh(u)=\ell_u^{-2}dm(u).
$$
Use $T_G=T_G(\mathrm{id})$, $G=-\log\rho$. Replace $G$ by $L=t/2$ or $J=t/(2\rho^2)$, using the continuous diagonal value $s_u^2/2$ in $|z-w|^2J$. If $\epsilon=\|U-b\|_{L^2(E,dm)}$ for any constant $b$, then
$$
       T_L\le T_G\le T_J,\qquad
       T_J-T_L\le C_0\left(\epsilon\sqrt{T_G}+\epsilon^2\right).      \tag{4}
$$
The inequalities on the left follow by integrating $1/(1-t)$ from zero. For the other inequality we first prove
$$
                 \iint t\,s_us_v\,d\mu(u)d\mu(v)\le C_1\epsilon^2.      \tag{5}
$$
Write $B_x(r)=\{y:\rho(x,y)<r\}$. Test $-\Delta (U\circ f)=2\pi\mu$ on a smooth cutoff equal to one on $B_x(1/2)$ and supported in $B_x(3/4)$, transported from zero by an automorphism. One can subtract $b$. Cauchy–Schwarz and invariance of the hyperbolic Laplacian and measure give
$$
     \mu(B_x(1/2))^2\lesssim
              \int_{B_x(3/4)}|U\circ f-b|^2 dh .
$$
By Koebe distortion $s_y\asymp s_x$ on this larger disk. Fubini now gives
$\|A\|_{L^2(dh)}\lesssim\epsilon$ for $A(x)=s_x\mu(B_x(1/2))$.

Average over $x\in B_u(1/2)$ and $y\in B_v(1/2)$ separately with hyperbolic measure. These disks have fixed volume. By the triangle inequality $t(x,y)\asymp t(u,v)$, since $t=\operatorname{sech}^2(D/2)$ for hyperbolic distance $D=\log((1+\rho)/(1-\rho))$. Thus the left side of (5) is bounded by a constant times the quadratic form on $A$ with kernel $t$. The Schur test with $p(x)=\sqrt{\ell_x}$ finishes (5). In fact at $r=|x|$,
$$
  \frac1{p(x)}\int t(x,y)p(y)\,dh(y)
    =\sqrt{1-r^2}\int_0^1\frac{ds}{\sqrt{1-s}(1-r^2s)}
    =\frac{2\arcsin r}{r}\le\pi .
$$

For the remaining estimate apply Koebe growth from both ends of a geodesic. Distortion gives $e^{-2D}\le s_v/s_u\le e^{2D}$. Split at distance $X=D/2+\tfrac14\log(s_v/s_u)$ from $u$. Koebe growth on the two pieces gives
$$
 |z-w|\le\frac{s_u(e^{2X}-1)+s_v(e^{2(D-X)}-1)}4
       \le\frac{e^D-1}{2}\sqrt{s_us_v}
       \le\frac{2\rho}{t}\sqrt{s_us_v}.
$$
Consequently $|z-w|^2(J-L)\le2s_us_v$. For $\rho\le1/2$ apply (5) since $t\ge3/4$. On the remaining pairs also $J-L=t^2/(2\rho^2)\le4tG$. Take the geometric mean of the bounds and use Cauchy–Schwarz with (5). This proves (4). For the center measure, $T_J=2\sum |C_{ij}|^2$, proving (1). By positivity (4) also bounds total variation when replacing one weighted pair measure by either of the others.

## 4. Observing the roots from one component

Let $H$ be an attracting component with center $b_H$ and inverse multiplier $g_H:\mathbb D\to H$. Choose $f_{n,H}:\mathbb D\to E_n$ with value $b_H$ at zero and derivative having the argument of $g_H'(0)$. The kernel at $b_H$ is $H$. Indeed any common open connected subset through $b_H$ eventually contained on compacta has to lie in the interior of $M$. Its component there is $H$ by stability, or by the normality of the critical orbit and the boundary description of a multiplier chart. Thus $f_{n,H}\to g_H$ locally uniformly by the kernel theorem. Set $u_i^H=f_{n,H}^{-1}(z_i)$, $w_i^H=(1-|u_i^H|^2)/(2\lambda)$ and let $\sigma$ denote probability length on the circle. Then
$$
       \sum_i w_i^H\delta_{(u_i^H,z_i)}
          \ \longrightarrow\ (u\mapsto (u,g_H(u)))_*\sigma.            \tag{6}
$$
We use radial limits on the right. No global local connectivity assumption is needed.

For the proof abbreviate $f=f_{n,H}$ and $V=U\circ f$. For a polynomial $q$ in the real coordinates of its two arguments use the boundary-zero test
$$
          h_n(u)=(1-|u|^2)q(u,f(u)).
$$
The integral of $q$ on the left of (6) is $-\frac14\int_{\mathbb D}V\Delta h_n\,dm$. We may replace $V$ by the constant $1$ with error tending to zero. On each compact subdisk this is (3) by change of variables and local derivative convergence. Near the circle use
$$
     |\Delta h_n|\le C_q(1+|f'|+(1-|u|^2)|f'|^2).
$$
The integrals of $V|f'|$ on the annulus $r<|u|<1$ are $O(\sqrt{1-r^2})$ by Cauchy–Schwarz and $\int V^2|f'|^2dm=\|U\|_2^2$. The third term contributes $O(1-r^2)$ since $\int V|f'|^2 dm$ is bounded.

For the first term the circular averages of $V$ are uniformly bounded for $1/2\le r<1$. Indeed by Jensen the mean of $\log|P_n\circ f|$ is bounded below by the log modulus of its first nonzero coefficient plus at most one $\log r$ term. The nonzero orbit values of the center range over a fixed finite set. At returns the coefficient is $P_{p-1}'(b_H)f'(0)$ with $p$ the exact period, by the vanishing of the return derivative in the dynamical coordinate. This coefficient stays bounded away from zero. The same annulus estimates clearly hold with $V=1$.

With that replacement the divergence theorem gives exactly
$\int q(u,f(u))d\sigma(u)$. We have strong convergence $f\to g_H$ in $H^2$, by local convergence and the uniform bound on $\sum_{k\ge1} k|[u^k]f|^2=m(E_n)$. This proves (6) by polynomial approximation, including the mass test $q=1$.

## 5. The joint distribution and all singular values

Define the divided difference $D_H(u,v)=(g_H(u)-g_H(v))/(u-v)$ on the boundary off the diagonal. With $g_H(z)=\sum_{k\ge0}g_{H,k}z^k$ let
$$
         A_H=(g_{H,j+k+1})_{j,k\ge0},\qquad A=\bigoplus_H A_H.
$$
The claims, now using exceptional nullity, are
$$
\begin{aligned}
    \sum_{i,j}|C_{ij}|^2\delta_{(z_i,z_j)}
      &\ \longrightarrow\
       \sum_H(g_H\times g_H)_*(|D_H(u,v)|^2d\sigma(u)d\sigma(v)),\\
    \sum_{j\ge1}\big(\sigma_j(C)-\sigma_j(A)\big)^2
      &\ \longrightarrow\ 0 .                                      \tag{7}
\end{aligned}
$$
Here singular values are in decreasing order, with zeros appended. The first claim also applies to the Green weights in (1) by (4). Each $H$ contributes total mass $m(H)$ by Parseval for the divided difference,
$$
        \int |D_H|^2\,d\sigma d\sigma
        =\|A_H\|_{\rm HS}^2=\sum_{j\ge1}j |g_{H,j}|^2=m(H).
$$
Thus $\|A\|_{\rm HS}^2=a$.

Here are details of separation and approximation. Fix a finite list of components. Along any subsequence pass to a further subsequence so each relative disk automorphism
$f_{n,K}^{-1}\circ f_{n,H}$ for $H\ne K$ tends to a constant on the circle, uniformly away from one point of the closed disk. Indeed the image of zero must leave all compact subdisks by kernel convergence, so this follows from the disk formula. In each chart cut off a small neighborhood of all these exceptional points and all the limiting values incoming from the other charts. The retained indices $i$ then belong to disjoint sets for different charts.

On the square of each retained set, after unit changes of phase, the entry of $C$ is
$$
         \sqrt{w_i^Hw_j^H}\frac{z_i-z_j}{u_i^H-u_j^H}.
$$
Multiply by continuous cutoffs in $[0,1]$ supported on the retained square and away from $u_i^H=u_j^H$. The remaining kernel is continuous in both pairs of variables $(u,z),(v,w)$ on a fixed compact product. Hence by (6) its weighted squared masses converge against continuous tests to the corresponding cut versions in (7).

The singular values converge in $\ell^2$ for these cut kernels as well. To see this, approximate a continuous kernel uniformly by finite sums of products of continuous functions in the two variables separately. The errors in Hilbert–Schmidt norm are bounded by the uniform error times the total mass in (6). For a finite sum, the two finite Gram matrices of the factors converge by (6), which implies convergence of the finitely many singular values by taking positive matrix square roots. The inequality bounding squared $\ell^2$ distance of singular lists by squared Hilbert–Schmidt distance passes the assertion to the cut kernel. For the uncut limit kernel on the circle the nonzero singular values are those of $A_H$, by expansion in boundary powers on one side and conjugate boundary powers on the other.

Finally increase the finite list and shrink the discarded neighborhoods and the diagonal cut. The sum of the retained limiting squared norms can be made arbitrarily close to $a$ by absolute continuity on the product circles. The retained matrices form a block diagonal matrix. Their squared Hilbert–Schmidt distance from $C$ is at most the lost squared norm since $(1-x)^2\le1-x^2$ for $0\le x\le1$. By (1) the upper limit of this error can be made arbitrarily small. The same approximation works in the direct sum, proving both claims in (7). This argument on subsequences suffices for the entire sequence.
