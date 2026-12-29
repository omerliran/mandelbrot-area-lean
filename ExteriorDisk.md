# Exact radius of the exterior series

Informal proof for review, 29 December 2026. The two polynomials in [CenterMoments §7](CenterMoments.md#7-the-evaluation-beyond-the-test-disk) have opposite behavior at $t=2$. Here we treat the underlying exterior series, prove its exact Bergman radius and show where the boundary pairing might fail to converge to $a=|M|/\pi$. See [the center comparison](TerminalWindow.md) for the convergence of both polynomials on the full open disk.

Use the notation of [MarkedStability](MarkedStability.md). With $f_c(z)=z^2+c$ put $P_i=f_c^i(c)$, $D_{i,j}=\prod_{i\le b<j}2P_b$, $D_j=D_{0,j}$, $G(c)=g_c(c)$, $dm=dA/\pi$ and $T=T_c(1)=\sum_{j\ge0}1/D_j$ outside $M$. Take $c=\Psi(w)$ and put
$$
 B=1/T,\qquad C_j=B/D_j,\qquad
 S_k=2^k P_k C_k=c\sum_{j=0}^k2^j C_j,\qquad
 F_k(c)=P_k h_c(P_k),\qquad h_c(z)=\partial_z\log\phi_c(z).
$$
Here $\phi_c$ is the direct dynamical Böttcher map. The identities
$$
 S_k=w\Psi'(w) F_k(c),\qquad
 h_c(c)T=2\partial_c G(c),\qquad
 h_c(c)=2^{-j}D_j h_c(P_j)                                      \tag{1}
$$
follow by the chain rule for $P_j$, $P'_j=D_j\sum_{i\le j}1/D_i$, the dynamic Böttcher equation and passage to infinity. In particular $|2\partial_cG|=|\nabla G|$.

Write $E_m=\{2^{-m-1}<G\le2^{-m}\}$, $L=2^{m-k}$ when $m\ge k$, and $Q_n=\exp(C\log^2(n+2))$. Absolute constants and the constant in $Q_n$ can increase in inequalities. Write $\mathcal A=\{1<|w|<2\}$ and
$$
 I_k=\lim_{s\downarrow1}\operatorname{avg}_{|w|=s}
                     \overline{\Psi(w)} S_k(w) .
$$
We will show
$$
 \boxed{\displaystyle
    \int_{E_m}|D_{k,m}/L|\,dm\le Q_m L^{-1/2},\qquad
    \int_{E_m}|D_{k,m}/L|^2\,dm\le Q_m,}                            \tag{2}
$$
$$
                  \|S_k\|_{L^2(\mathcal A)}+|I_k|\le Q_k .           \tag{3}
$$
Thus the series $c\sum_{j\ge0}t^j C_j$ converges in the Bergman space of $\mathcal A$ for $|t|<2$, and the scalar boundary pairing with $\Psi$ is analytic on the same disk. The radius for the vector series is **exactly** two. For every $\lambda>0$ its partial sums $S_k$ at two converge exponentially to $w\Psi'$ in $L^2(\mathcal A,(|w|-1)^\lambda dm)$.

For the unweighted boundary pairing there is an absolute $A$ such that
$$
        I_k-a=-\sum_{0\le b\le A\log^2(k+2)}
                           \int_{E_{k+b}} F_k(c)\,dm(c)+o(1).         \tag{4}
$$
Every fixed finite number of these summands tends to zero. No bound summable in $b$ independently of $k$ has been established.

## 1. An arbitrary suffix at a nonattracting parameter

For $c\notin M$, $|c|\le3$ and $k\ge1$ put
$$
                 y=\min(1,|P_0|,\ldots,|P_{k-1}|).
$$
The key estimate is
$$
                |D_{i,k}|^{-1}\le Q_k/y \qquad(0\le i\le k).       \tag{5}
$$
Here only one inverse power of the minimum is lost with an arbitrary endpoint. This follows by combining the critical-target tree with a localized Cauchy kernel.

Indeed, for $q=k-i\ge1$ the rational function $1/(f_c^q)'(z)$ has simple poles at the preimages of zero through depths $0\le j<q$, with no repetitions. The critical point does not return. At such an $x$, $(f_c^q)''(x)=2D_{q-j-1}((f_c^j)'(x))^2$. Consequently
$$
 \frac1{D_{i,k}}=\sum_{j=0}^{q-1}\frac1{2D_{q-j-1}}
             \sum_{f_c^j(x)=0}\frac{((f_c^j)'(x))^{-2}}{P_i-x}.    \tag{6}
$$
There is no polynomial part. All these roots have modulus at most 4. For fixed $j$ let $\nu_j$ put mass $|(f_c^j)'(x)|^{-2}$ at each $x$. Its total is at most $Q_k$ by [FirstEntry (22)](FirstEntry.md). Also
$$
                     \nu_j(B(P_i,r))\le C r^2/y^2                  \tag{7}
$$
for every $r>0$. Indeed all critical values of $f_c^j$ have modulus at least $y$, so each inverse through $x$ exists on $B(0,y/2)$. These images are disjoint and omit $P_i$ since $|P_{i+j}|\ge y$. Each contains the disk about $x$ of radius $y/(8|(f_c^j)'(x)|)$ by Koebe quarter. When $|x-P_i|<r$ that radius is below $r$ and these disks pack inside $B(P_i,2r)$. The case $j=0$ is included.

Integration of $r^{-2}\min(Q_k,C r^2/y^2)$ over positive $r$ bounds the absolute inner sum in (6) by $C\sqrt{Q_k}/y$. Now $|1/D_h|\le C(k+1)^3$ for $h\le k$ by [Cubic](Cubic.md). This gives (5).

## 2. A parameter disk with small Green function

For $c\in E_m$, $m\ge k\ge1$, write $d=|D_k(c)|$. Assume $m$ large enough that $|c|<3$. All marks through $m$ are bounded. We claim that with a sufficiently large absolute constant in $Q_k$, for every
$$
                      |u|\le y^2/(Q_k d)
$$
one has
$$
 \begin{split}
 |u|&\le y^2,\qquad |P_j(c+u)-P_j(c)|\le y/8\quad(0\le j<k),\\
 |P_k(c+u)-P_k(c)|&\le y^2,\qquad
 G(c+u)\le C2^{-k}(L^{-1}+y).                                   \tag{8}
 \end{split}
$$
For the first three bounds let $v_j=P_j(c+u)-P_j(c)$ and use
$$
 \frac{v_j}{D_j}=u\sum_{b=0}^j\frac1{D_b}
                     +\sum_{i<j}\frac{v_i^2}{D_{i+1}}.
$$
By [Cubic](Cubic.md) the first term is at most $H|u|/2$ with $H=C(k+1)^4$. Induct with $|v_i|\le H|u|\,|D_i|$. The quadratic sum is at most
$$
              H^2|u|^2\sum_{i<k}\frac{|D_i|}{2|P_i|}
                     \le H^2|u|^2 k Q_k^{\rm old} d/(2y^2)
$$
by (5). Taking $Q_k$ much larger than $H(k+1)Q_k^{\rm old}$ proves the inductive bound and all the stated estimates, using $d^{-1}\le C(k+1)^3$ too.

For the Green estimate it matters that $|v_k|$ is quadratic in $y$. Put $\ell=m-k$. By [MarkedStability (14)](MarkedStability.md),
$$
                  |P_{k+j}(c)|\le2+C4^{j-\ell}\quad(0\le j\le\ell).
$$
Hence the products of $2|P_{k+j}|$ on any subinterval are bounded by $C4^{\text{length}}$. Starting at $k$ the difference recurrence gives
$$
            |v_{k+j}|\le C4^j y^2+C\sum_{b<j}4^{j-b}|v_{k+b}|^2.
$$
Induction yields $|v_{k+j}|\le C'4^j y^2$ while $j\le\ell$ and $4^jy^2\le c_0$ for a sufficiently small constant $c_0$. Take the last such $j$, or $j=0$ if already above the threshold. Then $P_{k+j}(c+u)$ is bounded and $2^{-j}\lesssim L^{-1}+y$. The escape identity implies (8). Using only boundedness at step $k$ in this argument would lose an entire factor $y$ when $y\ge L^{-1}$.

## 3. A local energy and the square bound

Fix dyadic bins $r\le y<2r$, $d_*\le d<2d_*$, including $r=1$, and for the moment take $r\gtrsim L^{-1}$. Cover their portion of $E_m$ by occupied mesh squares of side
$$
                        R=c_1 r^2/(Q_k d_*)
$$
with $c_1$ small. Each enlarged square of concentric side $4R$ lies in a disk as in (8) about a point of the bin. In particular on this enlargement $G\lesssim 2^{-k}r$. Also the whole occupied square has some $|P_j|\le3r$ for $j<k$ if $r<1/2$. For $r\le1/4$ this implies $|c|\le2$ there by escape, so [WeakSquare (2)](WeakSquare.md) bounds their union by $C(k+1)^C r^2$. For larger $r$ bounded area suffices. Thus the count is at most
$$
                      C (k+1)^C r^2/R^2 .                         \tag{9}
$$

On each such square $J$ one has
$$
                     \int_{J\cap E_m}|\nabla G|^2dm
                              \lesssim 2^{-m-k}r.                  \tag{10}
$$
Indeed for $s>0$ the positive distributional Laplacian of $(G-s)_+$ is arc length times $|\nabla G|$ on $G=s$, with no other term. Test against a nonnegative smooth cutoff supported on $4J$ equal to one on $J$, with bounded $L^1$ norm of its Laplacian independent of $R$. The resulting upper bound is $C 2^{-k}r$ by (8). Integrate $s$ over the shell and use coarea.

On $E_m$, $g_c(P_m)\in(1/2,1]$ and $g_c(0)\to0$ uniformly as $m\to\infty$. Consequently $|h_c(P_m)|$ is bounded above and below by positive constants, by compactness and conformality above the critical height. Equation (1) and [ReciprocalBounds (3)](ReciprocalBounds.md) give
$$
      |D_{k,m}/L|\le C 2^k |\nabla G| Q_m/d_*,\qquad
      |F_k|\le C |D_{k,m}/L|.                                    \tag{11}
$$
Combining (9), (10) and (11), the integral of $|D_{k,m}/L|^2$ on the bin is bounded by
$$
                         Q_m L^{-1} r^{-1}.                        \tag{12}
$$
There are $O(k+1)$ possible $d_*$ by the cubic lower bound and the elementary upper product bound. The dyadic sum down to $r\asymp L^{-1}$ costs at most $C L$. On $y<L^{-1}$ use $|D_{k,m}/L|\le C L$ from MarkedStability (14) and the same area bound on the minimum. This proves the square assertion of (2).

For the first moment apply Cauchy–Schwarz on each $r$ bin using (12) and the area bound. Its contribution is at most $Q_m L^{-1/2}r^{1/2}$. The smaller $y$ region costs at most $C(k+1)^C L^{-1}$. Summing gives (2). When $k=0$ take $r=d_*=1$, use a fixed mesh and boundedness of $G$ there, and apply the same coarea and gradient identities. Finitely many small $m$ only change the constants.

## 4. Convergence on the disk and the remaining endpoint term

On $1<|w|<2$, (1) and change of variables compare the area integral of $|S_k|^2$ exactly to that of $e^{2G}|F_k|^2$. For $G\ge 2^{-k}$, $|F_k|\le C$ and indeed
$$
               |F_k-1|\le C\exp(-2^{k+1}G).
$$
This follows on large dynamical levels from $zh_c(z)=1+O(|z|^{-2})$ uniformly for bounded $c$, and on the remaining compact part from conformality. For $k\le m\le 3k$ use (2) and (11), giving $Q_k$ after the sum. For $m>3k$ work directly in $w$. The shell has area at most $C2^{-m}$ there and $|S_k|\le Q_m2^k$ by Cubic and ReciprocalBounds. This proves the norm bound in (3). Multiplication by $(|w|-1)^\lambda$ on the part $G\le 2^{-k/2}$ gives an exponentially small norm for the difference $S_k-w\Psi'$, and on the rest the large-level estimate does so directly.

For each fixed $k$ the boundary average exists by the bounded functional proved below. For $k\ge1$ we have the exact identity
$$
           I_k-a=-\int_{\mathbb C\setminus M}(F_k-1)\,dm.         \tag{13}
$$
In detail, the average at radius $s>1$ equals $(2\pi i)^{-1}\int_{\Gamma_s}\bar c F_k(c)\,dc$ on the positively oriented curve $\Gamma_s=\Psi(\{|w|=s\})$. The constant 1 in $F_k$ contributes $m\{G\le\log s\}$. For the rest apply Green's formula from this curve out to a large circle. At infinity $P_k(c)=c^{2^k}(1+O(1/c))$ and $F_k-1=O(c^{1-2^{k+1}})$ by the dynamic expansion. This is integrable for $k\ge1$, and the outer integral vanishes in the limit. Near the inner boundary (2) and (11) give absolute integrability for each fixed $k$. Letting $s\downarrow1$ proves (13).

The contribution of $G>2^{-k}$ in (13) tends to zero by dominated convergence. For the unbounded part one can use the uniform bound $C |c|^{-3}$ for $|c|$ large and all $k\ge1$ from $|P_k|\ge |P_1|$ and the logarithmic derivative expansion. On $0<G\le2^{-k}$, the constant 1 contributes $o(1)$ by continuity of area. For $0\le b=m-k\le k$ the bound on $\int_{E_{k+b}} |F_k|\,dm$ is $Q_{2k}2^{-b/2}$. For $b>k$ the sum of $Q_{k+b}2^{-b/2}$ tends to zero. These estimates prove the second part of (3), and by increasing $A$ also prove (4).

Finally, write $S_{-1}=0$ and $I_{-1}=0$. Then
$$
  c C_j=2^{-j}(S_j-S_{j-1}),\qquad
  \sum_{j\ge0}(t/2)^j(I_j-I_{j-1})
                 =(1-t/2)\sum_{j\ge0}(t/2)^j I_j\quad (|t|<2).
$$
Both the Bergman-valued analytic series and the scalar series are justified by (3). The functional $U\mapsto\lim_{s\downarrow1}\operatorname{avg}_{|w|=s}\overline{\Psi}U$ is bounded on the subspace with powers of $w$ at most one by the ordinary Dirichlet bound for $\Psi$ and coefficient Cauchy–Schwarz. Explicitly the negative-power weights in the annulus norm are comparable to $1/(j+1)$ for $w^{-j}$. Thus the analytic scalar series really pairs the indicated Bergman sum with $\Psi$.

## 5. What would close this route

The square estimate uses two facts together. The Cauchy kernel in (6) costs one inverse power of the smallest mark, and the parameter Green bound in (8) saves one positive power. This is just enough for the bound on the partial sums. A uniform bound $\int_{E_{k+b}}|F_k|\,dm\le C(1+b)^{-1-\eta}$ would remove the remaining window by dominated convergence, since for each fixed $b$ the elementary bound $|F_k|\le C2^b$ suffices. The factor $Q_{k+b}$ in (2) precludes this inference. Even a fixed polynomial in $k$ in its place would only shorten the window in (4) to $O(\log k)$ without another estimate. The area of each shell tends to zero, but there is no rate here sufficient against the elementary $2^b$ bound throughout the window.

## 6. The vector-valued radius is exactly 2

The lower collar bound in MarkedStability (2) also gives a converse for the Bergman-valued series. In fact
$$
                      \|S_k-w\Psi'\|_{L^2(\mathcal A)}
                                       \ge c(k+1)^{-5/2}
$$
for all large $k$. On $0<G<2^{-3k}$ the squared norm of $S_k$ in the $w$ coordinate is at most $2^{-k+o(k)}$ by the direct bound on the deep shells from §4. The squared norm of $w\Psi'$ there is at least $m\{0<G<2^{-3k}\}\gtrsim(k+1)^{-5}$ by change of variables. Apply the reverse triangle inequality.

If the Bergman series $\sum c C_j t^j$ had radius larger than 2, its partial sums at 2 would converge at an exponential rate in $k$. The limit must be $w\Psi'$ by local uniform convergence, contradicting the lower bound. Together with (3) this proves the asserted exact radius. A scalar pairing can in principle have a larger radius, and this argument does not address that possibility.
