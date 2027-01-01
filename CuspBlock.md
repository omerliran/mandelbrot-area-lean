# Every octave carries Laurent energy at the real cusp

1 January 2027. Informal proof. Let $\Psi(w)=w+b_0+\sum_{m\ge1}b_m w^{-m}$ be the inverse exterior map of the Mandelbrot set, normalized at infinity. For an absolute $c_*>0$ and all sufficiently large real $M$,
$$
          \boxed{\displaystyle
            \sum_{M<m<2M}m b_m^2\ge\frac{c_*}{\log^6 M}.}          \tag{1}
$$
The endpoints are excluded. The argument uses a rescaling at the main cusp, dyadic symmetry of the limit, and area growth of a univalent map on a vertical strip. In particular, this is a lower estimate on a **block**, with no sign assertion about any one coefficient. Section 4 applies it to the step identities of [FluxHardy](FluxHardy.md).

## 1. A doubling limit for the real derivative

Put $c(t)=\Psi(e^t)$ for $t>0$. We first show
$$
      t c'(t)\asymp(\log(1/t))^{-3},\qquad
             \frac{c'(2t)}{c'(t)}\longrightarrow\frac12
                                  \qquad(t\downarrow0).           \tag{2}
$$
The two arguments of the derivative here are real heights. No differentiation of an asymptotic equivalent is used.

For $c=c(t)=1/4+\epsilon^2$ use $P_0=c,\ P_{j+1}=P_j^2+c,\ D_j=\prod_{i<j}2P_i$, and $S(c)=\sum_{j\ge0}1/D_j$. The real interval $c>1/4$ corresponds to $t>0$ by symmetry and escape, with $\epsilon\downarrow0$ as $t\downarrow0$.

Write $y_j=P_j-1/2$, $a_j=y_j^2+\epsilon^2$ and let $L$ be the first $j$ with $y_j\ge4$. By [CuspSeries (2),(4),(5)](CuspSeries.md),
$$
  L\epsilon\to\pi,\qquad
  \epsilon^3 S(c)\to C_*>0,\qquad
  B_j:=a_j/D_j=a_0\prod_{i<j}\left(1+\frac{a_i}{1+2y_i}\right)
                                     \asymp1 \quad(j\le L).        \tag{3}
$$
In particular $4\le y_L\le21$, $D_L\asymp1$ and $t=2^{-L}g_c(P_L)\asymp2^{-L}$, where $g_c$ is the dynamical Green function. On this real escape interval put $h_c(x)=\partial_x g_c(x)$. This is positive and continuous there, bounded above and below at $P_L$. By [ExteriorDisk (1)](ExteriorDisk.md), using $2\partial_z g_c(x)=\partial_x g_c(x)$ on the real axis,
$$
                 \frac1{c'(t)}
           =2^{-j}D_j(c)S(c) h_c(P_j(c))                          \tag{4}
$$
for any $j$. Taking $j=L$ proves the first assertion of (2).

For the second, let $\tilde c=c(2t)$ and use tildes for its orbit. We have $\tilde\epsilon/\epsilon\to1$ by (3) and $t\asymp2^{-L}$. Compare the point $\tilde P_{L-1}$ with $P_L$ at the **same dynamical height**. Their difference tends to zero by continuity of the real exterior inverse on compact positive height intervals as the parameter tends to $1/4$. Equivalently use compactness, strict monotonicity and continuity of the real escape rate above $1/2$ at $c=1/4$. The terminal factors $h$ in (4) therefore have ratio tending to one.

We also have $\widetilde D_{L-1}/D_L\to1$. To see this, pass along any sequence for which $y_L$ has a limit $v\in[4,21]$. For each fixed $k\ge0$, both $y_{L-k}$ and $\tilde y_{L-1-k}$ tend to the same value $v_k$, obtained from $v$ by $k$ successive inverses of $y\mapsto y+y^2$ on the positive axis. This uses the positive square root for the original orbit. In particular $v_k\downarrow0$. In the products of (3) compare the first and last $K$ factors separately, for fixed $K$. The initial factors agree in the limit by continuity, and so do the final factors by the preceding comparison. In each product the middle part has nonnegative logarithm at most twice the sum of the intervening $a_i$, since $1+2y_i\ge1/2$. This telescopes by $y_{i+1}=y_i+a_i$ and has limsup at most $2(v_K-y_K(1/4))$ for the log bound, where $y_K(1/4)\uparrow0$. Letting $K$ increase gives $\widetilde B_{L-1}/B_L\to1$. The final $a$'s have ratio tending to one. This proves the derivative product comparison, without needing the two chosen terminal times to be first exits simultaneously. Substitution in (4) with $L-1$ and $L$ gives (2).

## 2. What a missing octave would imply

For $M>1$ put
$$
 f_M(z)=(\log M)^3\big(\Psi(e^{z/M})-\Psi(e^{1/M})\big),
                         \qquad \Re z>0.
$$
Every sequence $M\to\infty$ has a subsequence converging locally uniformly to a univalent $f$ on the right half-plane. Indeed on every disk compactly contained in that half-plane the functions are eventually univalent. They vanish at 1 and the derivatives there stay in a compact subinterval of the positive axis by (2). Use the growth theorem on an exhaustion by disks containing 1, then the univalent limit theorem.

Write $g=f'$. For each real $x>0$ equation (2) gives $g(x)\asymp 1/x$ with absolute comparison constants, and $2g(2x)=g(x)$. The latter relation extends by holomorphy. On $\Re z=1$ we have uniformly for large $M$
$$
                    |f_M'(1+i y)|\le C(1+|y|)^4 .                 \tag{5}
$$
Indeed apply disk distortion to $s\mapsto1/\Psi(1/s)$ on the circle of radius $e^{-1/M}$. The ratio of derivatives separated by angle $y/M$ costs at most $C(1+|y|)^4$, as in [FirstFlux §5](FirstFlux.md). The factors converting back to $\Psi$ are bounded above and away from zero since the circle images stay bounded and $M_{\rm set}$ contains a disk around zero. The same bound with a compact-dependent constant holds on vertical strips $0<a\le\Re z\le b<\infty$, using (2) there on the real axis.

Use frequency $\lambda$ for $e^{-i\lambda y}$. In tempered distributions the frequency transform of $f_M'(1+i y)$ is
$$
     \frac{(\log M)^3}{M}
       \left(e^{1/M}\delta_{-1/M}
                    -\sum_{m\ge1}m b_m e^{-m/M}\delta_{m/M}\right).
$$
Normalize the transform to give unit point masses. By (5) this converges on the subsequence to the transform of $g(1+i y)$, now supported on $[0,\infty)$. If (1) is false, choose the original sequence with $\log^6 M\sum_{M<m<2M}m b_m^2\to0$. On any smooth test compactly supported in $(1,2)$ the absolute pairing is bounded by
$$
               C_{\rm test}(\log M)^3
                 \left(\sum_{M<m<2M}m b_m^2\right)^{1/2}
$$
by Cauchy–Schwarz and $\sum_{M<m<2M}m=O(M^2)$. Thus the limiting distribution misses $(1,2)$.

For clarity, if $T_x$ is the transform of $g(x+i y)$ in $y$, the Cauchy–Riemann equations give $\partial_x T_x=-\lambda T_x$. Derivatives in $x$ are justified in distributions by (5) on compact strips and Cauchy's estimate. Thus $U=e^{x\lambda}T_x$ is independent of $x$ on compactly supported smooth tests. For $D_a(\lambda)=a\lambda$, the scaling $g(2z)=g(z)/2$ gives
$$
                       U=\tfrac12(D_{1/2})_* U.                   \tag{6}
$$
It follows that $U$ is supported on $\{0\}\cup\{2^j:j\in\mathbb Z\}$.

## 3. Excluding a spectrum on the powers of two

Near 1 the distribution is a finite sum of derivatives of the unit mass. This elementary point-support fact follows by taking a finite order bound on a compact neighborhood and subtracting the test function's Taylor polynomial through that order multiplied by a cutoff. The remainder gives zero, since restricting it by a smooth cutoff to an interval of radius $\epsilon$ costs $O(\epsilon)$ in that order of norm. Equation (6) therefore forces
$$
           U=\sum_{k=0}^r a_k\sum_{j\in\mathbb Z}
                        2^{(k+1)j}\delta_{2^j}^{(k)} .
$$
Indeed the sum converges on each compact interval by the geometric bound at zero. It matches each positive point by (6). The difference is supported at zero, where the action on $\delta_0^{(k)}$ in (6) is multiplication by $2^{-k-1}$, so the difference vanishes. By Fourier inversion at any $x>0$ we obtain
$$
         g(z)=\sum_{k=0}^r a_k z^k
                \sum_{j\in\mathbb Z}2^{(k+1)j}e^{-2^j z},\qquad
                  \Re z>0,\quad a_r\ne0.                         \tag{7}
$$
Here the inverse series converges locally normally. At least one coefficient is nonzero since $g(1)>0$.

On the rectangle $1\le x\le2,\ R\le y\le2R$, the leading part of (7) implies
$$
                   \iint |g(x+i y)|^2\,dx\,dy\gtrsim R^{2r+1}
                                               \quad(R\to\infty). \tag{8}
$$
In fact the mean square over this $y$ interval of the inner series at $k=r$ tends uniformly in $x$ to
$\sum_j 2^{2(r+1)j}e^{-2^{j+1}x}>0$.
Truncate the uniformly absolutely convergent series first and use the distinct frequencies. The lower powers of $z$ are smaller by at least one power of $R$ in the resulting norm.

On the other hand $\sum_j 2^{(k+1)j}e^{-2^j x}\le C_k x^{-k-1}$ by dyadic scaling. To bound $f$ on the rectangle, integrate $g$ from $1$ to $R$ on the real axis, then vertically at $R$ to $R+i y$, then horizontally to $x+i y$. These three costs are respectively $O(\log R)$, $O(1)$ and $O(R^r+\log R)$, the last by integrating $C_k R^k u^{-k-1}$ over $1\le u\le R$ for each term. Thus the image lies in a disk of radius $O(R^r+\log R)$. By univalence its area is the left side of (8). This contradicts (8), proving (1).

In particular one can even delete small relative neighborhoods of both endpoints in (1) with a fixed sufficiently small width, at the cost of a smaller constant. Otherwise a sequence of widths tending to zero and $M\to\infty$ gives the same vanishing on all compactly supported tests in $(1,2)$. Summing (1) on disjoint octaves gives $\sum_{m>M}m b_m^2\gtrsim(\log M)^{-5}$.

## 4. A change of late steps invisible to the two row identities

Keep the actual $\Psi$ and its coefficients. In [FluxHardy](FluxHardy.md) the step functions $X_j$, written here as functions of $w$, satisfy
$$
       \sum_{j\ge0} X_j=c=\Psi(w),\qquad
       \sum_{j\ge0}2^j X_j=w\Psi'(w)=Z.
$$
For any prescribed real $\lambda$ and arbitrarily late starting index we can change the $X_j$ by real polynomials in $1/w$, leaving both identities exact on the exterior and changing the weighted areas
$$
       A_N=\int\bar c\sum_{j\le N}2^j X_j\,d\omega
$$
by **exactly $\lambda$ for every sufficiently large $N$**. Each fixed-step flux variation tends to zero as the level goes down. Most of the step pairings with $c$ even stay unchanged. These changes do not obey $D_j X_j=X_0$, which would preclude them at once. This is a test of the aggregate identities and size bounds, without a claim about alternative quadratic orbits.

For a large integer $s$ put
$$
    L_s=\lceil s\log^5(s+2)\log\log(s+4)\rceil,\qquad M_s=2^s L_s .
$$
Use the integer indices in $(M_s,2M_s)$ and $(4M_s,8M_s)$ as two blocks. For block $i$ put $B_i=\sum b_m^2$ and $\mu_i=B_i^{-1}\sum m b_m^2$ over that block only. Then $B_i\gtrsim M_s^{-1}s^{-6}$ by (1). Choose $u_1+u_2=1$, $\mu_1u_1+\mu_2u_2=0$. Both $u_i$ are bounded by an absolute constant by the separation. Put
$$
    Q_s(w)=\sum_m a_{s,m}w^{-m},\qquad
           a_{s,m}=2^{-s}u_i b_m/B_i
$$
in block $i$, and zero elsewhere.

This gives
$$
 \begin{aligned}
   \sum b_m a_{s,m}&=2^{-s},&
   \sum m b_m a_{s,m}&=0,\\
   \sum m |b_m a_{s,m}|&\le C L_s,&
   \sum |a_{s,m}|^2&\le C 2^{-s}L_s s^6.                          \tag{9}
 \end{aligned}
$$
For each $s\ge s_0$ add $-2\lambda Q_s$ to steps $s,s-1,s-2$ with coefficients $1,-3,2$, respectively. They sum to zero with weights one and with weights $1,1/2,1/4$. These series converge normally on $|w|>1$ by their support and (9). In particular they do not change the two identities. They also preserve the sum in all finite boundary $L^p$ spaces in the unweighted identity. Indeed $\sum_m|a_{s,m}|\le C L_s s^3$ by Cauchy–Schwarz. Interpolate this polynomial bound with the exponentially small $L^2$ norm from (9). The corrections at step $j$ leave every coefficient through degree $2^j L_j$ unchanged for $j\ge s_0$. This includes any prescribed fixed multiple of $2^j$ for all sufficiently large $j$.

In $A_N$ with $N\ge s_0$, exactly two net contributions remain, from $s=N+1,N+2$. By (9) and the respective weights, they sum to
$$
       -2\lambda\left(-3/2+2/4+2/4\right)=\lambda.
$$
At each single step $j\ge s_0$ the change of $\int \bar c X_j\,d\omega$ is zero because $1-3/2+2/4=0$. Thus even knowing the exact individual pairings for all sufficiently large indices would still leave a constant offset if the earlier pairings were unspecified.

The flux of $Q_s$ alone is
$$
           -\sum_m m b_m a_{s,m} e^{-2mh}.
$$
It vanishes at $h=0$ and has modulus at most $C L_s e^{-2M_s h}$ for $h\ge0$. Therefore the change in every fixed-step flux tends to zero. It satisfies the absolute summability test of [StepResponse (4)](StepResponse.md), even with any fixed log exponent $0\le\alpha<4$. In fact at the three indicated rows the total cost from $Q_s$, up to a constant, is at most
$$
        \frac{(1+\log L_s)^\alpha}{L_s^2}\sum_m m|b_m a_{s,m}|
                        \le C\frac{(1+\log L_s)^\alpha}{L_s}.
$$
This is summable. The same computation after summing in the height index gives [FluxHardy (10)](FluxHardy.md). The change of the row maxima in that paper costs at most $O_\lambda(H\log^5 H\log\log H)$ in $B_H$. In (15) of that paper, for $0\le b\le C_1\log H$ and $H\le n<3H$, the three indices contributing to step $j=n-b$ all have $L_s\asymp T=H\log^5 H\log\log H$. Thus the cost in $V_H(b)$ is at most
$$
              C_\lambda H T\,4^{-b}e^{-c T 2^{-b}}
                         \le C_\lambda H/T .
$$
In particular $(1+b)^4$ times this cost tends uniformly to zero. Even summed for $H=2^q$, $Q\le q<2Q$, $Q\le b\le 6Q$, with one chosen $b$ per $q$, the cost is $O(Q^{-4}/\log Q)$.

## 5. Baselines with all fixed-step flux limits zero

Here is an explicit way of testing the thresholds without assuming any bounds on the actual $\mathcal R_N$ or $B_H$ of FluxHardy. Fix $A\ge8$. Keep the genuine coefficient of $w^{-m}$ in $X_j$ whenever $m\le A2^j$. Keep the entire low-frequency columns $m\le4A$ as well. In each remaining column take the unique $k$ with $A2^k<m\le A2^{k+1}$. The terms with $j>k$ have already been fixed. In the other rows set the coefficients to zero except in rows $k-1,k$. Solve the two linear equations there so that the column totals with weights one and $2^j$ are $b_m,-m b_m$, respectively. The determinant is nonzero. Call the resulting array $Y$.

Write $y_{j,m}=[w^{-m}]Y_j$. Then
$$
                 \sum_{j,m\ge1} m|y_{j,m}|^2<\infty,              \tag{10}
$$
also including $j=0$. Indeed $X_j$ starts at $w^{2-2^j}$. Hence in every changed column the retained and new coefficients have $2^j\asymp_A m$. In the two equations divide the weighted one by $2^k$ to see that the solved coefficients are bounded by a fixed multiple, depending only on $A$, of $|b_m|$ plus the absolute sum of the retained coefficients. Their number is bounded in terms of $A$. For the retained terms use $X_j=Z U_j$ from FluxHardy §6. At height $2^{-j}$ we have $|U_j|\le C 2^{-j}$ by [StepResponse §4](StepResponse.md), so by Parseval
$$
  \sum_{1\le m\le A2^j}m|[w^{-m}]X_j|^2
                      \le C_A 2^{-j}\|Z\|^2_{L^2(|w|=e^{2^{-j}})} .
$$

The right sides sum to a finite number by a second Parseval calculation and $\sum_{m\ge1}m b_m^2<\infty$, since $\sum_{j\ge0}2^{-j}e^{-2m2^{-j}}\le C/m$. Thus (10) holds with row zero included. Each row is a Laurent polynomial. Their $L^2$ norms for large $j$ are $O_A(2^{-j/2})$, hence their supremum norms are bounded by counting the $O_A(2^j)$ frequencies. The first row identity holds in every finite $L^p$ and both identities hold on the exterior. The absolute sum of $m|b_m y_{j,m}|$ over $m\ge1,j\ge0$ is finite by (10) and bounded column counts. Hence the step fluxes at zero height are absolutely summable and the weighted areas tend to $a$. For the latter assertion, sum by columns, using $2^j=O_A(m)$ on the positive indices and retaining the leading contribution one. The column $m=0$ has weighted total zero.

Equation (10) is a property of this preliminary array. It is not imposed after the changes below.

To annul the fluxes at zero height, write them as $f_j$. Solve
$$
         v_j-3v_{j+1}+2v_{j+2}=-f_j,\qquad v_0=v_1=0 .
$$
The solution is bounded since the first differences obey a recursion with multiplier $1/2$ and absolutely summable forcing. For each $s\ge2$ add a polynomial with weights $1,-3,2$ in rows $s,s-1,s-2$ as before. This time choose its coefficients $a_m$ so that
$$
                       \sum b_m a_m=0,\qquad -\sum m b_m a_m=v_s .
$$
Use the same blocks as in (9), raising their frequencies for finitely many initial $s$ to have (1) and preserve all protected indices. Explicitly use opposite multiples of $b_m/B_i$ on the two blocks, with first multiple $v_s/(\mu_2-\mu_1)$.

This adds $v_s$ to the flux before the weights are applied and leaves every pairing with $c$ unchanged. The absolute coefficient cost $\sum m|b_m a_m|$ is now bounded uniformly, with all bounds in (9) reduced by a factor $O(1/L_s)$ in norm for large $s$. Thus the new rows have zero flux at zero height individually and the same area limit $a$. They have bounded individual fluxes on $0\le h\le1/2$. They satisfy (10) of FluxHardy for all $0\le\alpha<4$, and (15) there. Indeed the original $Y$ uses only a bounded number of adjacent octaves per row with summable absolute coefficient costs. At each gap $b\ge0$ these costs are multiplied by $4^{-b}$ in (15). For the added rows repeat the estimate at the end of §4 with the further factor $O(1/T)$. For $j>n$ the lower frequency cutoff gives exponential decay in $2^{j-n}$, with an additional factor in the exponent comparable to $L_j$ for the added rows.

Now apply §4 to this baseline. We obtain all of the following simultaneously.

* The two identities, actual coefficients through any prescribed $A2^j$ in every row, and zero flux limits for every fixed step.
* The summability and block tests just specified, with $B_H=O(H\log^5 H\log\log H)$.
* An ordinary weighted area limit $a+\lambda$ with $\lambda$ arbitrary.

In particular, the fifth power in the test of [FluxHardy §6](FluxHardy.md) for an existing limit cannot be increased by any positive constant using these data alone.

A sparse construction tests the fourth power in the mean convergence criterion. Fix $\lambda\ne0$. Keep the same baseline and add the last change only for
$$
    H_q\le s\le2H_q+2,\qquad H_q=2^{2^q},
    \qquad L_s=\lceil s\log^4(s+2)\log\log(s+4)\rceil
$$
for all sufficiently large integers $q$, using this $L_s$ only for the last change. The absolute cost at exponent $\alpha<4$ on that block is $O(2^{q(\alpha-4)}/q)$, summable. The bound in (15) of FluxHardy persists by the same calculation with $T=H\log^4 H\log\log H$. The contribution to $B_H$ is at most $O(H\log^4 H\log\log H)$. For every $H_q\le N<2H_q$ the two relevant terms $s=N+1,N+2$ are included, so the weighted area changes by $\lambda$. This shows the fourth power cannot be increased by any positive constant for this form of convergence either.

Both examples modify the row functions. They have no bearing on a proposed relation that genuinely uses $D_jX_j=X_0$, such as a recurrence across the steps at each parameter. They show precisely why recovering the area from the two totals, even supplemented by the indicated bounds and arbitrarily long initial frequency ranges proportional to $2^j$, needs additional information.

[Exact checks](check_first_flux.py) solve the two block equations for both types of pairing using small rational Laurent coefficients and verify the constant shift on a finite string of consecutive rows. The asymptotic lower bound (1) uses the analytic proof above.
