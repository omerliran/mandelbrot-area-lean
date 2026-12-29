# The same polynomial in the orbit parameter and in time

Informal argument for review, 29 December 2026. Write $f_c(z)=z^2+c$, $P_i=f_c^i(c)$, $D_{i,m}=\prod_{i\le j<m}2P_j$, $D_m=D_{0,m}$, $dm=dA/\pi$, $a=m(M)$. For $m\ge1$ put
$$
 Q_m(t,c)=\sum_{j=0}^m t^jD_{j,m}(c),\qquad
 T_m(t,c)=Q_m(t,c)/D_m(c).
$$
$Q_m$ is monic of degree $m$ in $t$. Its degree in $c$ is $2^m-1$ with constant leading coefficient $2^m$. In the $c$ variable it joins three different root lists,
$$
 \boxed{\qquad Q_m(0)=D_m,\qquad Q_m(1)=P'_m,\qquad
                    Q_m(2)=2^m P_m/c .\qquad}                     \tag{1}
$$
These follow by induction from $Q_{m+1}=2P_m Q_m+t^{m+1}$ with $Q_0=1$. Write $J(H)=\sum_{H(c)=0}|c|^2$, counting multiplicity. Consider
$$
              V_m(t)=\frac{J(Q_m(t))-J(Q_m(0))}{2m}.
$$

## 1. Statement

On an attracting component $U$ of least period $p$, write $\lambda$ for the multiplier of the attracting cycle, $\theta(c)=|\lambda|^{1/p}$ and $g_U(w)=\sum_{j\ge0}u_{U,j}w^j$ for the inverse multiplier chart. We use the [joint Lean result](swarm/exceptional/ZeroExceptional.lean) to omit a null subset of $M$ and [the usual multiplier parametrizations](PeriodTrace.md#2-all-the-weak-multipliers-together). All limits here are paper arguments. Put
$$
 \ell=\int_M-\log\theta\,dm,\qquad
 V(t)=\int_M\log^+(|t|/\theta)\,dm,\qquad V(0)=0.
$$
We show local convergence
$$
       \boxed{\quad V_m\longrightarrow V
       \text{ in every finite }L^q\ \text{ and in }W^{1,b}
                        \ \ (1\le b<2) .\quad}                    \tag{2}
$$
In particular for $|t|\ge1$ the limiting function is exactly $\ell+a\log|t|$. There is a separate pointwise computation at the special input $t=2$. For sufficiently large $|t|$, [LargeTime](LargeTime.md) gives convergence of all derivatives and estimates the difference of the slope from the average of ordinary outer areas. At $2$, [SmallTime](SmallTime.md) recovers the slope on disks of radius $1/m$ and by two real interval maxima.

For $\mathcal V_m(r)$ the angular mean on $|t|=r$ we have uniformly on every bounded radius interval
$$
 \boxed{\displaystyle
    \mathcal V_m(r)\longrightarrow V(r),\quad
    r\partial_r^\pm\mathcal V_m(r)\longrightarrow
    F(r)=\sum_{p\ge1}\sum_{U:\,p}\sum_{j\ge1}
                     j |u_{U,j}|^2\min(r^{2pj},1).}               \tag{3}
$$
The logarithmic slopes at zero are taken to be zero. Thus the limiting slope is **exactly $a$ on the entire interval $[1,\infty)$**, including the transition. For $r<1$ the slope records the normalized area of the subdisks $|\lambda|\le r^p$ in all components. Here both sides arise from just the successive polynomials $Q_m$. We do not know a finite evaluation of the constant slope.

## 2. Time zeros

Write $\tau$ for a root of $Q_m(\cdot,c)$ counted with multiplicity. For almost every $c\in M$, the time roots have the weak limit
$$
        \frac1m\sum_\tau\delta_\tau
                \longrightarrow\text{uniform probability on } |t|=\theta(c).
                                                                    \tag{4}
$$
For $c\notin M$ the measures tend vaguely to zero. For this last statement use local uniform convergence of $T_m$ to an entire function of $t$, nonzero at zero, by escape. The count in any fixed disk is eventually bounded by the count in a slightly larger disk with zero-free boundary.

For (4) fix an attracting parameter away from the centers. Its orbit tends along each phase to a cycle point and $|D_m|^{1/m}\to\theta>0$. On $|t|<\theta$ there is again normal convergence, with value one at zero. At the other end look at
$$
        t^{-m}Q_m(t,c)=\sum_{j=0}^m D_{m-j,m}\,t^{-j}.
$$
On each subsequence with $m$ fixed modulo $p$, this converges locally uniformly on $|t|>\theta$, including infinity, to a function taking value one at infinity. Indeed the coefficients converge to the corresponding products on the cycle. For every $\eta>\theta$, each product is bounded by $C_{c,\eta}\eta^j$, since all sufficiently late products over $p$ consecutive times have modulus at most $\eta^p$. Thus each closed region a positive distance from the limiting circle on either side contains only a bounded number of roots. On $M$ all the roots satisfy $|\tau|\le8$ since $|D_{m-j,m}|\le4^j$. Also each fixed positive power sum $\sum_\tau\tau^k$ is bounded independently of $m$ by Newton's identities on the leading coefficients. Every weak limit is supported on the specified circle, with all positive moments zero. Real positivity gives the remaining Fourier coefficients by conjugation, proving (4).

## 3. The parameter integral

Fix $A>1$. For $|t|\le A$ take a disk $B$ about zero of radius $4(A+1)$. All parameter roots are in $B$, since for $c$ outside, $|P_i|\ge|c|$ and $|T_m-1|\le\sum_{i\ge1}(A/(2|c|))^i<1$. The disk mean of $\log|c-b|$ for $b\in B$ is a constant plus $|b|^2/2$ when integrated with $dm$. The leading coefficients cancel, giving
$$
                  V_m(t)=\frac1m\int_B\log|T_m(t,c)|\,dm(c).      \tag{5}
$$
For almost every $c$ in $M$ use the representation
$$
            m^{-1}\log|T_m(t,c)|=
       \frac1m\sum_{\tau}\log|t-\tau|-\frac1m\log|D_m(c)|.
$$
The map $\tau\mapsto\log|t-\tau|$ for bounded $\tau$, viewed as a function of $t$ on this disk, is continuous into every finite $L^q$ and every indicated Sobolev space. This follows by continuity of translations after truncating the kernel smoothly far away, since the local gradient has magnitude $|t-\tau|^{-1}$. Thus averaging against (4) converges in these norms. For example use a finite continuous partition of unity in $\tau$ to approximate the map uniformly in the relevant norm by a finite sum. The limit after subtraction is exactly $\log^+(|t|/\theta)$ by the circle mean formula.

On the exterior the limit is zero in the same spaces. In fact divide $T_m$ by its factors at zeros in a slightly larger disk whose boundary the limiting entire function avoids. The number of factors stays bounded and the monic products converge there by convergence of the zeros. The quotients converge on the boundary and hence throughout the disk to a zero-free limit. The logarithms of their moduli therefore have uniformly bounded first derivatives on the smaller disk. The bounded number of zero factors has uniformly bounded norms as just proved. Division by $m$ gives the claim.

For domination, extend $\theta$ by one outside $M$. By the rate version of [the cubic estimate](OrbitMinimum.md) one has $|D_j|\ge c_0 (j+1)^{-3}\theta^j$. Every finite cycle multiplier of an iterate of length $j$ has modulus at least $\theta^j$ by uniqueness of the attracting cycle. This gives
$$
                m^{-1}\log^+|T_m|\le C_A-\log\theta,\qquad
      \ell=\tfrac12\sum_{p,U}\tfrac1p\sum_{j\ge1}|u_{U,j}|^2\le a/2 .
$$
In the second formula change variables by $g_U$ and integrate $-\log|w|$ radially using Taylor orthogonality.
For the negative part use
$$
       \log^- |T_m|\le\sum_\tau\log^-|1-t/\tau|.
$$
For $|\tau|\le2A$ each term is bounded above by $\log^+(2A/|t-\tau|)$, with bounded $L^q$ norm uniformly in $\tau$. Otherwise it is at most $\log2$. The weak gradient of $m^{-1}\log|T_m|$ is bounded in $L^b$ uniformly in $c,m$ by the same kernel argument, using the mean of $|t-\tau|^{-1}$. All statements omit the countable set of centers. We can now use dominated convergence under the integral of the norms in (5), proving (2).

## 4. Angular means and their derivatives

Jensen's formula, since $T_m(0,c)=1$, gives
$$
   \mathcal V_m(r)=\frac1m\int_B\sum_\tau\log^+(r/|\tau|)\,dm(c),
   \qquad
   r\partial_r^+\mathcal V_m(r)=
              \frac1m\int_B\#\{\tau:|\tau|\le r\}\,dm(c).           \tag{6}
$$
The left slope uses strict inequality. The formulas hold for $0<r<A$ by the local bounds or by integration of the positive and negative parts first. For $r=0$ the mean is zero. The differentiation in $\log r$ has bounded one-sided difference quotients after division by $m$.

For each fixed $r>0$, $\theta=r$ has area zero within the attracting components by their multiplier charts. Hence (4), the escape case and dominated convergence give convergence of both slopes to $m\{c\in M:\theta(c)\le r\}$. Integrating $|g_U'|^2$ on the multiplier subdisks identifies this with $F(r)$ as in (3). The sum converges uniformly since $\sum_{p,U,j\ge1} j|u_{U,j}|^2=a$, with $U$ ranging over the components of period $p$. Therefore $F$ is continuous. Monotonicity in radius and continuity of the limit give uniform convergence of the slopes on compact intervals, including at zero.

The angular means themselves are nondecreasing by (6), continuous and zero at zero. They converge in $L^1$ with radial weight $r\,dr$ by (2). Monotonicity and continuity of $V$ identify the pointwise limit at every $r>0$ by squeezing between nearby interval averages, working inside a slightly larger bounded interval. This convergence is again uniform on compact intervals. We cannot apply (4) to moving disks of unbounded radii. Even with $B$ held fixed the escaping parameters would eventually contribute to the full count of time zeros.

## 5. A special value and the unresolved derivative

The exact pointwise conclusion at $t=2$ is
$$
             \frac{J(P_m)-\sum_{i<m}J(P_i)}{2m}
                      =V_m(2)\longrightarrow a\log2+\ell.          \tag{7}
$$
Indeed the left equality follows from (1). For $c$ on an attracting component off its center the orbit limits avoid zero, giving $m^{-1}\log|T_m(2,c)|\to\log2-\log\theta$. Outside $M$ the ratio of successive values is $1+c/P_m^2$, so the product converges to a finite nonzero limit. A lower bound for the integral follows as easily as the upper bound in §3. While $|P_i|\le 8$ up through time $m$, use $|D_m|\le16^m$ and
$$
        |P_m|=\frac{|D_{m+1}|}{2|D_m|}
              \ge c_0(m+2)^{-3}\theta^{m+1}/(2\cdot16^m).
$$
If the first exit comes earlier or at $m$, use (1) at the exit where $|P_i|>8$, and for later steps use a positive lower bound on $|1+c/P_i^2|$. Here one may take $|c|\le 8$ in (5) at $t=2$. This gives an integrable bound $C(1-\log\theta)$ for the absolute logarithm divided by $m$.

Differentiating at $2$ is a different question. The zeros there are simple by reduction of $P_m'$ modulo two. With the all-root comparison polynomial of [TerminalWindow §1](TerminalWindow.md#1-exact-arithmetic-of-the-shorter-periods), put $B_{m,j}=\sum_{i=0}^j 2^i[t^i]\widetilde C_{m+1}(t)$. Then
$$
 \boxed{\displaystyle
  \left.\frac{d}{du}V_m(2e^u)\right|_{u=0}
        =-\frac2m\widetilde C_{m+1}'(2)
        =\frac1m\sum_{j=0}^{m-1}B_{m,j}.}                            \tag{8}
$$
Indeed at each nonzero root $b$, implicit differentiation gives the velocity
$$
        -\frac b{2^m P'_m(b)}\sum_{j=0}^m j 2^j D_{j,m}(b).
$$
Multiply by $\bar b$, sum, and use conjugation symmetry. The omitted zero would contribute zero. Then use $\widetilde C_{m+1}(2)=0$ for the last equality. For $j\ge1$ the quantity $B_{m,j}$ is precisely the plane integral (8) of TerminalWindow. Neither (2) nor (7) permits the conclusion that (8) tends to $a$.

One can average over a fixed neighborhood of $2$ without reaching the origin. For example for every smooth probability density $\rho$ with compact support in $|t|>1$,
$$
        \lim_m \int \rho(t)
                \left.\frac{d}{du}V_m(e^u t)\right|_{u=0}\,dm(t)
           =a.
$$
In fact the logarithmic radial derivatives converge in every local $L^b$, $1\le b<2$, in this region. This follows from (2) by multiplication of the weak gradient by the bounded radial vector on compact sets. The possible difficulty of a pointwise limit at $2$ is concentration near that particular time.
