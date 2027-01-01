# Two reciprocal targets and a strong area projection

1 January 2027. Informal. Let $dm=dA/\pi$, let $M$ be the Mandelbrot set, and let $a=m(M)$. The problem here is to choose a **single** algebraic fiber giving all the mixed moments, while controlling absolute values near that fiber. Our principal input will be the moving list of centers in [FirstFlux](FirstFlux.md). A second application to the derivative product uses a bound on its critical values. It complements [PairedRoots](PairedRoots.md), where the target is real.

## 1. Selection without a prescribed mass

Let $Y=Y_N$ be a nonconstant rational function with algebraic coefficients, and $D$ a fixed disk of radius $R_*>2$ centered at zero. Assume $\inf_{c\notin D}|Y_N(c)|\to\infty$, including the point at infinity, and that
$$
 \begin{aligned}
 Y_N(c)&\longrightarrow0\quad\text{on }M,\\
 |Y_N(c)|&\longrightarrow\infty\quad\text{on }D\setminus M
 \end{aligned}                                                       \tag{1}
$$
in measure. For $z\in\mathbb C$ near 1 define
$$
 J_N(z)=\sum_{Y_N(c)=z}|c|^2,\qquad
 B_N(z)=J_N(z)+J_N(1/z).
$$
Count roots with multiplicity. The use of the reciprocal makes $B_N$ nearly constant in a sense proved below. It removes the unknown area term **before** any target is chosen.

Take dyadic $h_N\to0$ with
$$
     h_N^2\left(1+
       \#\{c:Y_N'(c)=0,\quad 1/2\le|Y_N(c)|\le2\}\right)\to0.       \tag{2}
$$
For degree $d_N\to\infty$ the largest dyadic power at most $(d_N\lceil\log_2(2d_N)\rceil)^{-1/2}$ suffices.

Let $U=\{|z-1|\le1/4\}$. Among $y\in h_N\mathbb Z[i]\cap U$, $z,w\in U$ and $0\le e\le1$ choose a minimizer of
$$
                      e+|z-1|^2
$$
subject to
$$
 \begin{aligned}
  |z-y|&\le 2h_N,\qquad
       |u-y|,\ |u-1/y|\ge 8h_N\quad
                         \text{for every finite critical value }u,\\
  B_N(v)-e|v-w|^2&\le B_N(z)-e|z-w|^2
                                      \quad\text{for every }v\in U.
 \end{aligned}                                                       \tag{3}
$$
Choose the lexicographically first minimizing $y=y_N$ in real and imaginary parts. The conditions use only real algebraic comparisons since root lists can be specified by matching the coefficients of a factored polynomial. The feasible set is compact by continuity of root multisets, and is nonempty for large $N$ as proved below. Take $y_N=1$ in any initial exceptions.

**Result.** We have $y_N\to1$. At either $\eta=y_N$ or $\eta=1/y_N$, writing $K_{\eta}=\eta/(\eta-Y_N)$,
$$
 \boxed{\displaystyle
   \|K_\eta-\mathbf1_M\|_{L^{2,\infty}(D)}\to0,\qquad
   \sum_{Y_N(c)=\eta}\left|\frac1{Y_N'(c)}\right|^2\to0.}          \tag{4}
$$
Here the weak norm is $\sup_{\lambda>0}\lambda\,m\{|f|>\lambda\}^{1/2}$. In particular the kernels converge strongly in $L^q(D)$ for $1\le q<2$. For every pair of nonnegative integers $j,k$ the same targets give
$$
  \boxed{\displaystyle
      \sum_{Y_N(c)=\eta}
          \frac{\eta c^j\bar c^{k+1}}{(k+1)Y_N'(c)}
                     \longrightarrow \int_M c^j\bar c^k\,dm.}     \tag{5}
$$
In the first case $j=k=0$ this is the area, with a **vanishing** sum of squared inverse velocities. For the rational maps in §4 only a subexponential list of poles will be required. There is no claim of subexponential bit cost for the algebraic optimization.

## 2. A positive trace and the contact set

Write $\nu_N$ for the pushforward by $Y_N$ of $dm$ on $D$. On a neighborhood of $U$ and its reciprocal we have
$$
             \Delta J_N=4\pi\nu_N .                                \tag{6}
$$
In fact for $|z|\le2$, up to a constant independent of $z$,
$$
    J_N(z)=\int_D\log|Y_N(c)-z|^2\,dm(c)
                     - R_*^2\log|1-z/Y_N(\infty)|^2.               \tag{7}
$$
Write $Y_N$ as a reduced quotient and factor the numerator of $Y_N-z$. The leading coefficient changes by $1-z/Y_N(\infty)$ using $1/\infty=0$. All its roots lie in the disk and the mean integral of $\log|c-u|^2$ there is $|u|^2$ plus a constant for $u\in D$. This proves (7), and the logarithmic Laplacian gives (6).

Subtract from $J_N$ the constant in (7) and $\int_D\log^+|Y_N|^2\,dm$. The centered functions converge in $L^1$ on $1/2\le|z|\le2$ to $a\log|z|^2$. Moreover the positive part of their difference from this limit tends uniformly to zero. Indeed for a target argument $b$ the kernel
$$
               \log|z-b|^2-\log^+|b|^2
$$
is uniformly bounded above and continuous in $b$ into $L^1$ of the annulus by translation. At zero and infinity there is even uniform convergence to $\log|z|^2$ and zero respectively. Thus (1) gives both assertions by splitting the source into neighborhoods of those two values and a remainder of vanishing area. In particular $B_N$, after subtracting twice the same constant, tends to zero in $L^1(U)$ and its positive part tends uniformly to zero.

Fix $0<e<1$. For each $|w-1|\le1/16$ take **all** maxima $z$ of $B_N(v)-e|v-w|^2$ on $U$. Then $|z-w|\to0$ uniformly. Indeed a fixed small disk about $w$ contains a point where the centered $B_N$ is arbitrarily close to zero, by the uniform bound on its absolute integral. The upper estimate then excludes a maximum a fixed distance away. Hence all these points are interior for large $N$.

At any of the interior contacts within $|z-1|\le1/8$, averaging (3) on a circle of radius $2r$ centered at $z$ gives
$$
   \operatorname{avg}_{|v-z|=2r}B_N(v)-B_N(z)\le4er^2,
                              \qquad 0<r\le1/16.                  \tag{8}
$$
Both terms making up $B_N$ are subharmonic there. By (6) and the Jensen formula the contribution from $J_N$ is at least $2\log 2\cdot\nu_N(B(z,r))$. For $J_N(1/v)$ the same holds with the measure transported by inversion, since the latter is conformal on this disk. Its image of $B(z,r)$ contains a disk around $1/z$ of radius at least $r/4$. Consequently for some fixed $r_0>0$,
$$
   \nu_N(B(z,r))+\nu_N(B(1/z,r))\le C e r^2
                                      \quad(0<r\le r_0).           \tag{9}
$$
Neither $z$ nor $1/z$ can be a branch value. A root of multiplicity $l\ge2$ would contribute at least $c_N r^{2/l}$ to the left side at all sufficiently small radii.

Now fix $0<b\le1/16$ and let $Z$ be the compact set of contacts from $|w-1|\le b$. Near $Z$ the function $B_N$ is smooth by the preceding exclusion. The map
$$
                  z\longmapsto z-\frac{\nabla B_N(z)}{2e}
$$
in real coordinates sends $Z$ onto the disk of allowed $w$ by stationarity. Its differential on $Z$ is positive semidefinite by the maximum condition. The trace is at most two by subharmonicity, hence its Jacobian is at most one. The area formula yields $m(Z)\ge b^2$.

## 3. Moving to the grid

The nearest grid points to $Z$ number at least $c b^2/h_N^2$, by area. For all large $N$ they are inside $U$. Each critical value in (2) disqualifies only a bounded number of grid points in (3), using also the bounded distortion of inversion here. No other critical value can interfere in this smaller disk. Thus (2) leaves an admissible point. Its objective is at most $e+(b+o(1))^2$. Since $e,b$ were arbitrary, the minimum tends to zero.

For a minimizing tuple, (9) applies for large $N$. At $\eta=y_N$ or $1/y_N$ it gives
$$
          \nu_N(B(\eta,r))\le C e r^2
                              \qquad(2h_N\le r\le r_0/4).
$$
To include the smaller radii note that throughout $B(\eta,8h_N)$ the measure has subharmonic density relative to $dm$, equal to the sum of squared absolute derivatives of the inverse branches. The whole disk avoids critical values and the value at infinity. Submean bounds this density by $Ce$ on $B(\eta,2h_N)$ using the previous estimate on the disk of radius $4h_N$. This gives the second assertion of (4) and extends the displayed bound to zero radius.

For large $\lambda$ it follows that $m\{|K_\eta|>\lambda\}\le C e/\lambda^2$, uniformly in $N$ sufficiently large. For bounded thresholds use convergence in measure from (1), splitting off arbitrarily small thresholds by the finite area of $D$. This proves (4). Strong convergence below the weak exponent follows by integrating the distribution functions. Finally apply planar Stokes to $K_\eta c^j\bar c^{k+1}/(k+1)$ off the simple poles. The outer boundary contributes $o(1)$ by the assumed uniform escape there. Each inner boundary contributes the negative of the residue $-\eta/Y_N'(c)$ multiplied by $c^j\bar c^{k+1}/(k+1)$. This proves (5).

## 4. Only slowly expanding centers

Use the signed weights $W_b(N)$ and retained set $\mathcal B_N$ of [FirstFlux §§1–2](FirstFlux.md) with, for instance, $\alpha=1/12$. One can make the cutoff algebraic by bounding $|D_{p-1}|$ by $2^{K\lceil\sqrt p\rceil\lceil\log_2(2p)\rceil}$ with $K$ a sufficiently large integer. Define
$$
  R_N(c)=B^{[N]}(c),\quad
  \widetilde R_N(c)=1-\sum_{b\in\mathcal B_N}\frac{W_b(N)}{c-b},
    \qquad
  Y_N=N\widetilde R_N .                                           \tag{10}
$$
Then (1) holds, so (4)–(5) apply. All poles used in the input have periods between $N^{1/12}$ and $N$. Its degree is at most $\exp(O(\sqrt N\log N))$. It must tend to infinity, since (1) gives different limits on two sets of positive area. More directly, along any subsequence of bounded degree one could normalize the combined list of numerator and denominator coefficients of $Y_N$ to norm one and pass to a coefficient limit. The numerator would vanish identically by (1) on $M$ after taking an almost everywhere subsequence. The denominator would vanish identically by (1) off $M$, a contradiction.

For (1), at an attracting noncenter $c$ the reciprocal $B_c(t)$ from FirstFlux is analytic on a neighborhood of the closed unit disk in time, and vanishes at $t=1$. Indeed the regularization
$$
              (1-t^p)(1-t^p/\lambda(c)) T_c(t)
$$
is analytic and nonzero there for its period $p$ and multiplier $\lambda(c)$, as shown in [PhaseTimes §1](PhaseTimes.md). At an escaping point the reciprocal is likewise analytic past the circle and $B_c(1)\ne0$. Thus $R_N$ tends exponentially to the corresponding value at every such fixed parameter. The [joint exceptional-nullity theorem](swarm/exceptional/ZeroExceptional.lean) suffices for the almost everywhere statement. On any fixed disk
$$
   \int|R_N-\widetilde R_N|\,dm
       \le C\sum_{b\notin\mathcal B_N}|W_b(N)|
                         \le C e^{-c_0\log^2 N}
$$
by uniform local integrability of the first-order kernel, so multiplying by $N$ still gives convergence to zero in measure. On $|c|\ge8$ the same estimate on the difference holds uniformly. There $|R_N|\ge1/2$ by formal geometric expansion of $1/T_c$ since $\sum_{j\ge1}|1/D_j|\le1/4$ by escape. Thus one can use $R_*=8$.

The result also works with multiple prescribed frequencies. More precisely, for any fixed finite list of nonzero algebraic constants $a_i$, apply the construction to the maps $Y_N/a_i$ all at once, using the sum of their $B_N$ and excluding the union of the critical value lists. The hypothesis (2) is imposed on the combined list. Every summand is subharmonic, so (8) gives the mass bound for each one. The same proof yields (4)–(5) simultaneously for the targets $a_i y_N,a_i/y_N$ of the initial map. These are scalar multiples of the same dyadic number or of its reciprocal.

## 5. The critical values of the derivative product

There is an improvement to (2) when
$$
 Y_N(c)=D_N(c)=2^N\prod_{j=0}^{N-1}P_j(c),\qquad
 P_j=f_c^j(c),\qquad f_c(z)=z^2+c.
$$
There are absolute constants $\beta,\theta>0$ such that, counting multiplicity,
$$
 \boxed{\displaystyle
       \#\{c:D_N'(c)=0,\quad |D_N(c)|\le 2^{\theta N}\}
                  = O(2^{(1-\beta)N}).}                             \tag{11}
$$
In the fiber at **every** $|u|\le2^{\theta N}$ all but $O(2^{(1-\beta)N})$ roots lie on degree-one inverse sheets. On these sheets,
$$
                     \sum_c |1/D_N'(c)|=O(2^{-\beta N}),           \tag{12}
$$
decreasing $\beta$ if needed. In particular their entire contribution to (5) is negligible for bounded targets. This leaves only the smaller exceptional list.

To prove this, use the good exact-period $p$ centers $b$ of [CenterMeans §5.1](CenterMeans.md) with a small fixed tolerance $\gamma>0$. The excluded proportion is $O_\gamma(2^{-\sigma p})$ for some $\sigma>0$. Write
$$
        z_i=f_b^i(0),\quad D=D_{p-1}(b),\quad
        A=P_{p-1}'(b),\quad v=\frac{h}{D A},\quad c=b+v .
$$
We take $p\ge(1-\delta_0)N$ with $\delta_0$ a sufficiently small fixed positive constant. By CenterMeans (12)–(14), for fixed small $\epsilon>0$ and then small enough $\gamma$, on these centers
$$
 |D|,\ |A|\ge2^{(1-\epsilon)p},\qquad
 \max_{i<p}|D_i(b)|\le2^{(1+\epsilon)p},\qquad
 \min_{1\le i<p}|z_i|\ge2^{-\epsilon p}.
$$
We may take $\epsilon=1/100$. Uniformly on $|h|\le2^{p/20}$ the following comparison holds:
$$
         D_N(c)=2 h D_{N-p}(b)(1+O(2^{-p/2})).                     \tag{13}
$$
Here the comparison at $h=0$ is after dividing by $h$.

Indeed let $e_i=f_c^i(0)-z_i$. By the exact variation formula of CenterMeans §5.2 for the start at zero,
$$
 \frac{e_j}{D_{j-1}(b)}
   = v\sum_{i=0}^{j-1}D_i(b)^{-1}
      +\sum_{l=1}^{j-1}\frac{e_l^2}{D_l(b)}
                               \qquad(1\le j\le p).
$$
The first sum including its factor has modulus at most $p^4|v|$ by the cubic bound. Also
$$
  \sum_{l=1}^{p-1} |D_{l-1}(b)|^2/|D_l(b)|
                                \le p\,2^{(1+2\epsilon)p}.
$$
Since $|v|\le2^{-1.93p}$, induction gives $|e_j|\le2p^4 |vD_{j-1}(b)|$. At $j=p$ the main term after multiplication is $Av=h/D$. The relative error there is at most $4p^9|v|\,2^{(1+4\epsilon)p}$, so
$$
  f_c^p(0)=(h/D)(1+O(2^{-3p/4})),\qquad
  D_{p-1}(c)=D(1+O(2^{-3p/4})).
$$
For the product use the small relative errors $|e_i/z_i|$ at $i<p$.

After the return, $f_c^{p+1}(0)$ differs from $b$ by at most $2^{-1.8p}$ for large $p$. For the next $N-p$ marks the error compared with the original orbit of $b$ is at most $6^{N-p+1}2^{-1.8p}$ by the quadratic recursion, since the original marks have modulus at most two. For $\delta_0<1/100$ the product of their ratios to the original marks is $1+O(2^{-p})$. Multiplying the prefix, the return factor and this last product proves (13).

Take $\theta=1/100$ and a regular target radius $r$ between $2^{\theta N}$ and $2^{\theta N+1}$. On $|h|=2^{p/20}$ the main term of (13) dominates $r$ for large $N$ by $|D_{N-p}(b)|\ge(N-p+1)^{-3}$. Rouché gives one simple preimage in this disk for every target of modulus at most $r$. The component of $\{|D_N|<r\}$ containing $b$ stays in the disk and maps properly with degree one, since it contains a zero and there are no other zeros in the disk. These components are distinct for distinct good centers, even if the original comparison disks overlap. The inverse derivative has absolute value at most
$$
             C (N+1)^3 / |D A|
$$
by (13), since the solutions have $|h|\le 2^{p/20}/2$ and one can differentiate the holomorphic relative error on the smaller disk by Cauchy.

There are at most $2^{p-1}$ centers of each exact period $p$. Summing this inverse derivative bound gives (12). For the omitted degree, the identity
$$
               D_N=2^N\prod_{p=1}^N P_{p-1}
$$
shows that a center of period $p$ has multiplicity $\lfloor N/p\rfloor$, by separability of each factor modulo two. Thus the lower periods $p<(1-\delta_0)N$ together use $O(N2^{(1-\delta_0)N})$ degrees. The bad centers at the larger periods cost $O_\gamma(\sum_{p\le N} 2^{(1-\sigma)p})$. This leaves $O(2^{(1-\beta)N})$ degrees after a decrease of $\beta$.

At a regular radius the components of this polynomial sublevel are simply connected by the maximum principle. A component of degree $k$ contains $k-1$ critical points counted with multiplicity by Riemann–Hurwitz. Applying this to the remaining components proves (11).

On almost every point of $M$ the orbit tends to an attracting cycle, so $D_N\to0$ there. On the exterior $D_N$ tends to infinity in modulus by escape, uniformly outside $|c|<8$. Therefore (1) holds. By (11) we may use dyadic spacing $2^{-\lceil (1/2-\beta/4)N\rceil}$ in (2). This gives (4) and (5) on a coarser grid. A deterministic exponent avoiding the unknown $\beta$ is $-\lceil N/2-\sqrt N\rceil$ for all large $N$.

The exceptional sheets in (11)–(12) carry the entire limiting first moment despite accounting for an exponentially small fraction of the degree. The selector and those counts address convergence and localization. Neither fixes the value of that moment from the holomorphic coefficients at infinity.
