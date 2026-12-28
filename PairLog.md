# A logarithmic energy budget for two dynamical points

Informal proof for review, December 28, 2026. Use $f_c(z)=z^2+c$, its escape function $g_c$, harmonic probability $\mu_c=\Delta_z g_c/(2\pi)$, $G(c)=2g_c(0)$ and $a=m(M)$ with $dm=dA/\pi$. Here $M$ is the Mandelbrot set and $dA$ is plane area. If $Z,W$ are independent points with law $\mu_c$, put
$$
                 V(c)=\mathbb E\log^2 |Z-W| .
$$
This is the second moment of a centered random variable, since the capacity is one. The same construction works for $W=\pm f_c^r(Z)$ with $r\ge1$ and the plus sign meaning $W=f_c^r(Z)$. Write $V_{r,\pm}$ for the latter two functions.

The main finding is that each function is continuous subharmonic on the whole parameter plane and has **the same total energy formula**. In the independent case, writing $A_{jk}(c)$ for the unnormalized dynamical Grunsky coefficients, the formula is
$$
 \log 2 =
    \frac{a}{6}
   +\frac12\int_{\mathcal H}
          \sum_{(j,k)\notin\{(2^h,2^h):h\ge0\}} |A_{jk}'(c)|^2\,dm
   +\frac14\sum_{l\ge1} l\,\mathbb E|d_l|^2.                         \tag{1}
$$
Here $\mathcal H$ consists of the attracting parameters inside $M$, and $m(\mathcal H)=a$ uses the joint exceptional-null result. The exterior coefficients $d_l$ are explicitly determined by the sign recursion below. Section 6 proves the absence of any additional measure on $M\setminus\mathcal H$. This requires more than area nullity. For two distinct lags $r,s$ the total in (3) is $(\log 2)2^{2\gcd(r,s)-r-s}$, so the full matrix can be diagonalized exactly. The two contributions besides $a/6$ in (1) remain unevaluated.

## 1. No branch correction in subharmonicity

For $h>0$ approximate $\mu_c$ by the law of a random inverse image under $f_c^N$ of $e^{2^N h+i\theta}$, with uniform angle and uniform choice counting multiplicity. For two points use independent endpoints, or for a single orbit use the prescribed algebraic relation. On any fixed compact parameter disk and for large enough $N$ the endpoints escape. The first two lifts cannot collide when the endpoints are different. For the single-orbit case $Z=\pm f_c^r(Z)$ would imply that the endpoint is periodic since $N\ge1$, also impossible. Thus each log modulus for fixed angles is harmonic on branch charts. Squaring gives subharmonicity. The finite sum over all sheets extends continuously through parameter branch points by continuity of roots and the noncollision property, and is subharmonic by removal. The discriminant of $f_c^N$ minus a fixed nonzero endpoint is nonzero at $c=0$.

Here is a uniform bound justifying integration and the limits. The log potential of the approximating law is
$$
       \max\big(h,2^{-N}\log^+|f_c^N(z)|\big).
$$
These potentials are locally uniformly Hölder in $z$ for $0<h\le1$, and all supports are in a common disk at bounded $c$. Indeed with $L>\!2$ bounding $|2z|$ up to a large common escape radius, the Lipschitz bound for $2^{-N}\log^+|f_c^N|$ is $O(L^N)$. Up to escape use the chain rule, and beyond escape each factor in the derivative of the log is bounded after normalization by $|z_j^2/z_{j+1}|\le1+O(|z_j|^{-2})$ for $z_j=f_c^j(z)$. Their product is bounded by the escape growth. The potential differs from $\max(h,g_c)$ by $O(2^{-N})$ by telescoping. At distance $\delta<1$ truncate at $\lfloor\log(1/\delta)/\log(2L)\rfloor$ if $N$ is larger. This gives the asserted uniform Hölder bound.

Jensen's formula on twice the radius now bounds every disk mass by $C\delta^\alpha$ for some $\alpha>0$. For the independent pair this also bounds the probability of a gap below $\delta$. For the single orbit use the monic polynomial $f_c^r(z)\mp z$, whose small values force proximity within $\delta^{1/2^r}$ of one of at most $2^r$ roots. Thus all log squares have uniformly integrable tails. These arguments work also for the limiting measures by weak convergence of the potentials' Laplacians. Integrate the submean inequality and take $N\to\infty$, then $h\downarrow0$. Continuity in $c$ follows by the same bounds and weak continuity of $\mu_c$.

## 2. The same exterior contribution from infinity

Put $c=\Psi(w^2)$, $|w|>1$, where $\Psi$ is the normalized exterior parameter map. For a sequence $\sigma$ of iid fair signs, let $Z_\sigma(w)$ denote the orbit with
$$
    Z_\sigma=i\sigma_0 w+O(1),\qquad Z_\sigma^2+c=Z_{S\sigma},
$$
where $S$ deletes the initial sign. Its law is $\mu_c$. For completeness one can start with periodic words. On multiplying by $1/w$ the cyclic equations have invertible diagonal linearization at infinity at each chosen string of signs. No periodic solution can acquire a multiple root in the escape locus, since the inverse branches on a sufficiently deep preimage of a large escape disk contract its component hyperbolic metrics. The germs therefore continue on the exterior in $w$, with trivial monodromy from their original Laurent series. A coefficient through order $k$ of $Z_\sigma/w$ uses only signs through index $k$ by the square equation. Periodic approximations give the desired functions by normal convergence, since bounded orbits give a uniform bound for $Z_\sigma/w$. Negating the initial sign alone negates the value. This and the shift identity give balance of the law, hence the equilibrium probability. Distinct periodic strings give distinct roots throughout the exterior, since their germs differ at some iterate and the equation at a common period multiple has only simple roots there. Approximate any distinct pair by periodic pairs with the same first differing position. Hurwitz's theorem applied at this position gives a nonvanishing difference there, because the leading Laurent terms are opposite. Hence the original two points are distinct as well.

Take an independent $\tau$, or $\tau=S^r\sigma$ with its first sign negated in the minus case. Let $b$ be the length of the common prefix. In every case
$$
             \mathbb P(b=j)=2^{-1-j},\qquad
             \mathbb E(1-b)=0,\quad\mathbb E(1-b)^2=2 .
$$
For the latter cases the comparisons successively use the fresh signs $\sigma_{r+j}$, so the same geometric law holds even with overlap. At that first disagreement the gap is $2i\sigma_b w+O(1)$ at infinity. Before it, recover each gap by dividing the next gap by the sum of the two values. Thus there is a constant $\xi$ of modulus one and a holomorphic logarithm
$$
   L_{\sigma,\tau}(w)=
    \log\frac{Z_\sigma(w)-Z_\tau(w)}{\xi(2w)^{1-b}}
                     =\sum_{l\ge1}d_l(\sigma,\tau)w^{-l}.
$$
The quotient tends to one at infinity, so the logarithm means the branch with value zero there.

For any of these functions $V_*$ the mean over $|w|=R>1$ is consequently
$$
     2\log^2(2R)+\frac12\sum_{l\ge1} \mathbb E|d_l|^2 R^{-2l}.
$$
Here and below $\log^2(2R)=(\log(2R))^2$. The mean identity follows by integrating each real log square in angle and then using nonnegativity. The mass of $\Delta V_* /(4\pi)$ on $G\le 2\log R$ is one quarter of the log-radius derivative of this mean. This follows by Green's theorem for a smooth function on the level curves, or by integrating in log radius and approximating the continuous subharmonic function by smooth ones. The factor includes the double cover in $w$. In particular
$$
      \boxed{\frac1{4\pi}\int_M\Delta V_*
             +\frac14\sum_{l\ge1}l\,\mathbb E|d_l|^2=\log2.}       \tag{2}
$$
The passage to $R\downarrow1$ uses monotone convergence and retains any boundary mass.

## 3. The interior coefficient

For $c\in M$ write $\psi_c(u)$ for the inverse exterior dynamical map with leading term $u$. Use
$$
   \log\frac{\psi_c(u)-\psi_c(v)}{u-v}
                 =-\sum_{j,k\ge1}A_{jk}(c)u^{-j}v^{-k}.
$$
These coefficients are polynomials in $c$, by the expansion at infinity. On circles of radius greater than one the log of the bare difference has nonconstant frequencies with opposite signs, orthogonal to all the displayed frequencies and their conjugates. Take real parts, square and then decrease the radius to one. The same small-ball bound as in §1 holds on the equipotentials, by the potentials $\max(h,g_c)$. Thus
$$
              V(c)=\frac{\pi^2}{12}
                          +\frac12\sum_{j,k\ge1}|A_{jk}(c)|^2 .
$$
The bare term is the mean square of $\log|1-e^{i\theta}|$ from its Fourier expansion. The coefficients satisfy $A_{11}=-c/2$ and
$$
   A_{2j,2k}=A_{jk}/2,\qquad A_{2j,2k+1}=A_{2j+1,2k}=0
$$
by oddness and $\psi_c(u)^2+c=\psi_c(u^2)$. In fact the log kernels at $(u,v)$ and $(u,-v)$ add to the one at $(u^2,v^2)$. On $\mathcal H$ taking the distributional Laplacian is valid by local boundedness and monotone convergence, first for the squares and then for the derivative squares. The diagonal $j=k=2^h$ contributes $\frac12\sum_{h\ge0}4^{-h-1}=1/6$ to the density relative to $dm$. This proves (1) up to a possible additional summand $\Delta V(M\setminus\mathcal H)/(4\pi)$ on the right, removed in §6.

For a fixed lag $r$ and sign $\epsilon$ use $W=\epsilon f_c^r(Z)$, and set $d=2^r$. For $Z$ on the equipotential $Z=\psi_c(u)$ one has $W=\psi_c(\epsilon u^d)$. The log of the bare difference now has nonconstant Fourier terms at multiples of $d-1$. Their cross terms with the Grunsky series are harmonic in $c$ on $\mathcal H$. In detail, after subtracting $d\log|u|$ the analytic series has coefficients
$$
       C_l(c)=-\sum_{j+dk=l}\epsilon^k A_{jk}(c)
            -\sum_{p(d-1)=l,\ p\ge1}\epsilon^p/p .
$$
The limit of the square means is $\frac12\sum_{l\ge1}|C_l|^2$ by the same small-ball argument and Parseval. Thus the density on $\mathcal H$ is
$$
       \frac12\sum_{l\ge1}
                  \left|\sum_{j+dk=l}\epsilon^k A'_{jk}(c)\right|^2.
$$
By the dyadic identity, the row with $l=2^h(1+d)$ contains only $j=k=2^h$. Indeed any nonzero term has equal binary valuations for $j,k$ and that common valuation must be $h$. Thus the very same $a/6$ is present for every lag and either orientation.

## 4. All lags together give an explicit arithmetic matrix

The joint statement is more informative. Take the positive orientation $W=f_c^r Z$, put $L_r(Z)=\log|Z-f_c^r Z|$, and let $V_{r,s}(c)=\mathbb E L_r L_s$. For any real finite linear combination of the $L_r$, the mean of its square is continuous subharmonic by the same finite-sheet argument. Thus $\Delta V_{r,s}$ is a signed measure obtained by polarization and these measures form a positive semidefinite matrix on every common Borel set. Write $d_{r,l}$ for the logarithm coefficients in §2 for lag $r$. Then
$$
 \boxed{\displaystyle
 \frac1{4\pi}\int_M\Delta V_{r,s}
   +\frac14\sum_{l\ge1}l\,
            \Re\mathbb E[d_{r,l}\overline{d_{s,l}}]
       =(\log 2)\,2^{2\gcd(r,s)-r-s}.}                             \tag{3}
$$
The key is the overlap of the *same* Bernoulli sequence with its shifts. Put $b_r=\max\{k:\sigma_i=\sigma_{i+r}\ (0\le i<k)\}$. Since $\mathbb E b_r=1$, we need the covariance
$$
                  \mathbb E(1-b_r)(1-b_s)
                              =2^{1+2g-r-s},\qquad g=\gcd(r,s).     \tag{4}
$$
Indeed radial averaging exactly as in §2 gives half this covariance times $\log 2$ on the right side of (3).

For $p,q\ge1$ impose $b_r\ge p$ and $b_s\ge q$. Make the graph with $p$ edges $(i,i+r)$ starting at $i=0,\ldots,p-1$ and $q$ edges $(i,i+s)$ starting at $i=0,\ldots,q-1$. Retain parallel edges. Every connected component has one free sign. If $p\le s-g$ the graph has no cycle. Indeed the length-$s$ edges alone have none. Modulo $s$ the length-$r$ edges are a subset of the cycles of addition by $r$ with at least one edge missing in every residue class modulo $g$. They form a forest and project injectively as labeled edges. A cycle would give a closed trail using some of those edges just once, impossible. The same holds when $q\le r-g$.

At $p=s-g,q=r-g$ this forest on the first $r+s-g$ vertices has $r+s-2g$ edges, hence its components are precisely the $g$ residue classes. The assertion includes the case $r=s$ with no edges. If both parameters increase, each additional vertex is joined to a smaller vertex and no classes merge. Therefore for $p=s-g+i,q=r-g+j$, $i,j\ge1$, the joint probability of the two events is $2^{-(r+s-2g+\max(i,j))}$. Outside these ranges it is the product $2^{-p-q}$. Summing the covariance of the indicators yields
$$
  \operatorname{Cov}(b_r,b_s)
       =2^{2g-r-s}\sum_{i,j\ge1}
                    (2^{-\max(i,j)}-2^{-i-j})
       =2^{2g-r-s}(3-1),
$$
proving (4).

On $\mathcal H$ the first matrix in (3) comes from the real Gram matrix of the polynomial functions
$$
               D_{r,l}(c)=\sum_{j+2^r k=l} A'_{jk}(c)
$$
with prefactor $1/2$ and integration in $dm$. Each column $r$ has the constant entries $-2^{-h-1}$ in rows $l=2^h(1+2^r)$, $h\ge0$. These selected row sets are disjoint. But an earlier column can have other terms in a later column's selected rows. For example
$$
            D_{1,5}= A'_{31}+A'_{12}=-(1+c)/4,\qquad
            D_{2,5}= -1/2.
$$
Thus one cannot subtract $(a/6)I$ as a positive matrix merely because each diagonal contains $a/6$.

## 5. Exact orthogonalization of the total energy

Let $\mu$ denote the arithmetic Möbius function and set
$$
        Y_n=\sum_{d\mid n}\mu(n/d)2^d L_d,\qquad
        J_n=\sum_{d\mid n}\mu(n/d)4^d .
$$
Then the total inner product in (3) applied to $Y_n,Y_m$ is exactly
$$
                      (\log 2)\,\mathbf1_{m=n}J_n .                 \tag{5}
$$
Indeed $4^{\gcd(r,s)}=\sum_{j\mid r,\ j\mid s}J_j$, so this follows by applying divisor inversion to both indices. The numbers $J_n$ count words on four symbols of length $n$ and least period $n$ under cyclic shifts. When $L_d$ is written as the logarithm of a product over periods dividing $d$, the factor $2^d$ is essential in (5).

## 6. Removing the possible exceptional mass

Here we verify that $\Delta V_*$ gives no mass to $M\setminus\mathcal H$. This is stronger than area nullity. Write $dd^c=(i/\pi)\partial\bar\partial$, so in one variable $dd^c u=(\Delta u)dm/2$. We first use the much simpler moment
$$
         K(c)=\int |z|^2d\mu_c(z),\qquad \nu=\tfrac12 dd^c K .
$$
With $g(c,z)=g_c(z)$ the current $T=dd^c g$ in both variables is positive and closed by the locally uniform polynomial approximation. Its support is vertically bounded over compact parameter sets since the potential is pluriharmonic locally on the escape set. Integration by parts gives $\nu=\pi_{c*}(T\wedge dm(z))$, using $dd^c|z|^2=2dm(z)$ and projecting to $c$.

Let $K_h$ be the same moment with $dd_z^c\max(g_c,h)$ instead of $\mu_c$. By integration by parts in the compactly supported potential difference,
$$
      0\le K_h-K=2\int (h-g_c(z))_+\,dm(z)
                             \le 2h\,m\{g_c\le h\} .
$$
For $G(c)<2h$ we have the Laurent expansion $\psi_c(u)=u+\sum b_j(c)u^{-j}$ for the dynamical inverse on $|u|\ge e^h$. In fact the Böttcher inverse extends down to the first critical height $g_c(0)$ by successive square roots. Its recurrence shows that $b_j(c)$ are polynomials of degree at most $(j+1)/2$. Thus
$$
                     K_h=e^{2h}+\sum_{j\ge1} e^{-2jh}|b_j|^2 .
$$

For a continuous subharmonic $U$ near $\{G\le h\}$ write $\langle U\rangle_s$ for its angular mean over $\Psi(e^{s+i\theta})$, using radial limits at $s=0$. Green's formula gives
$$
    \langle U\rangle_h-\langle U\rangle_0
                  = \int_0^h dd^c U(\{G\le s\})\,ds .
$$
This follows first between positive heights for smooth functions, then by approximation and dominated convergence at zero. The [null filled Julia area for almost every landing angle](MandelbrotArea/FaberPullInteriorIdentity.lean) gives
$\langle K_h-K\rangle_s=o(h)$ at both $s=0$ and $s=h$. Indeed on almost every such ray the indicators of $g_c(z)\le h$ tend to zero for almost every $z$ by continuity and all supports are bounded. Thus both $K$ and $K_h$ yield the same limit of the difference quotient as $h\downarrow0$.

For a polynomial $p$ of degree $d$ with $p(\Psi(w))=\sum_{m\le d}\alpha_m w^m$ we have by the area integral on the level curve
$$
  \int_{G\le s}|p'|^2\,dm=\sum_{m\le d}m|\alpha_m|^2 e^{2ms}
                 \le d e^{2ds}\int |p|^2\,d\omega ,
$$
where $\omega$ is harmonic probability on $M$. The bound drops the negative frequencies. For $p=b_j$ and $0<s\le h$, the factor $e^{-2jh}$ absorbs $e^{2ds}$. The majorant is summable by the dynamical area theorem $\sum j|b_j|^2\le1$ on $M$. Consequently
$$
           \nu(M)=\sum_{j\ge1}\int_M |b_j'(c)|^2dm(c).
$$
On $\mathcal H$ the Laurent series for $K$ itself gives the same density by Parseval. Thus $\nu(M\setminus\mathcal H)=0$ by [area nullity](swarm/exceptional/ZeroExceptional.lean).

For any one of the gaps $U$ in §1, $\mathbb E\log|U|=0$ identically. For two independent points this is the equilibrium potential. For a single orbit the roots of $f_c^r(z)-\epsilon z$ all have bounded orbit, so factor the polynomial and apply the same potential formula. This also works for products of such gaps on one orbit.

Set $V_B=\mathbb E(\log|U|+B)_+^2$, $B>0$. By the square tail estimates, $V_B-B^2\to V_*$ locally uniformly. For $B<C$ on each compact set we claim
$$
             0\le dd^c V_B\le dd^c V_C,\qquad
             dd^c V_B\le C_0 e^{2B}(\nu+dm).                         \tag{6}
$$
Indeed convolve $g$ in both variables with a nonnegative smooth approximate identity giving $g_\delta$, $T_\delta=dd^c g_\delta$. The vertical slices are averages of translates of probability measures, so their mass is one. Write $\nu_\delta=\pi_{c*}(T_\delta\wedge dm(z))$. Let $\Omega_\delta$ be $T_\delta$ in the single orbit case, and $T_\delta(c,z)\wedge T_\delta(c,w)$ for the independent pair. Replace the measures in the expectation by the smoothed slices. The resulting $dd^c V_{B,\delta}$ is the projection of
$$
      dd^c (\log|U|+B)_+^2 \wedge\Omega_\delta
          =\mathbf1_{\{|U|>e^{-B}\}}\frac{dm(U)}{|U|^2}
                          \wedge\Omega_\delta .
$$
This follows by integration by parts with the closed forms and locally compact vertical support. There is no extra measure on the cutoff surface since the first derivative matches there.

The forms increase with $B$. On the single-orbit support, $dm(U)$ is bounded by a constant times $dm(c)+dm(z)$ because the derivatives of the fixed polynomial are bounded. In the independent case use $dm(z-w)\le2(dm(z)+dm(w))$, and the projections of $dm(z)\wedge\Omega_\delta$ and $dm(w)\wedge\Omega_\delta$ are each $\nu_\delta$ by the mass-one property. These are inequalities of positive forms. Weak convergence of the slices and boundedness of the truncated integrands on the supports give (6) by passage to the limit.

In particular $dd^c V_B$ increases setwise to $dd^c V_*$ by monotone convergence and the distributional limit. Each measure before passage gives zero mass to $M\setminus\mathcal H$. This proves the asserted vanishing, including in (1). Apply the result also to a product of two orbit gaps and subtract the diagonal terms to obtain vanishing in every entry of (3).
