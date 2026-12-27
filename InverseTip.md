# What a finite Grunsky inverse adds near the tip

Informal proof, December 27. With $X(w)=w+w^{-1}$ use the dynamical coefficients of [DyadicTipRoots](DyadicTipRoots.md),
$$
  \log\frac{\psi_c(w)-\psi_c(z)}{w-z}
     =-\sum_{m,n\ge1}\frac{A_{mn}(c)}{\sqrt{mn}}w^{-m}z^{-n},
   \qquad A_{11}(c)=-c/2,\qquad A(-2)=I .
$$
Write $S_N(c)$ for the block with $m,n=1,3,\ldots,2N-1$ and $H_N=\det S_N$. We test
$$
                           B_N(c)=-2(S_N(c)^{-1})_{11}.              \tag{1}
$$
The reason to try (1) is [unitarity of the full odd block at almost every parameter angle](AtOne.md#orthogonality-of-the-shifted-dynamical-rows). The corresponding entry of the full inverse gives $\bar c$. Replacing complex conjugation by rational functions could allow residues to evaluate the signed sums in the parameter root problem.

There is a concrete local obstruction. For all sufficiently large $N$ the **first real zero** of $H_N$ to the right of $-2$ is simple, is an actual pole of (1), and obeys
$$
    \boxed{\quad b_N=-2+(u_*+o(1))/N^2,\qquad
       4<u_*<5,\qquad
       \operatorname{Res}_{b_N}B_N=(\beta+o(1))/N^4,\quad\beta>0.\quad}       \tag{2}
$$
Both constants are specified below. The resulting localized contour integral is of order $N^{-4}$, whereas the genuine area contribution there is at most $O(N^{-8})$ by [TipMass](TipMass.md). Even after subtracting the exact residue, the replacement misses the leading local term in (13). This persists for statistics of the original shifted parameter roots in an iterated limit. The obstruction is local. We do not infer nonconvergence for the unlocalized sums or rule out a separate finite expression.

## 1. The limiting operators

All matrix transposes in the holomorphic formulas are bilinear. Take the angles
$$
    \theta=\pi q/2^r\in(0,\pi/2],\quad r\ge1,\quad q\text{ odd},
     \qquad \gamma_r=\sqrt{2/3}\,2^{-r},\qquad
     \rho_\theta=2m_\theta\gamma_r^2\sin^2\theta
$$
where $m_\theta$ is one at $\pi/2$ and two otherwise, grouping the angles $\theta,\pi-\theta$. Then $\sum_\theta\rho_\theta=1/2$. Use one copy of $L^2(0,1)$ per angle, and the entire series $J_0(2\sqrt z)=\sum_{k\ge0}(-z)^k/(k!)^2$. Define
$$
 \begin{aligned}
      l_{\theta,t}(x)&=\sqrt2\gamma_r J_0(2\gamma_r\sqrt{tx}),\\
      K_\theta(u)&=\int_0^u l_{\theta,t}\,l_{\theta,t}^{\,T}\,dt,\qquad
      g_\theta(u)=\sqrt{\rho_\theta}\int_0^u l_{\theta,t}\,dt,\\
      K(u)&=\bigoplus_\theta K_\theta(u),\qquad
      g(u)=\bigoplus_\theta g_\theta(u).
 \end{aligned}                                                       \tag{3}
$$
Here $l l^T$ means the integral operator with kernel $l(x)l(y)$. The series are locally uniformly convergent in trace norm for $K$ and vector norm for $g$, since there are at most $2^r$ angles per level and $\|l\|\le C\gamma_r$ on compact $t$ sets. In particular
$$
            K_\theta(u)(x,y)
                 =2\int_0^{\gamma_r^2 u}
                     J_0(2\sqrt{s x})J_0(2\sqrt{s y})\,ds .
$$

We prove the following limits locally uniformly, the second away from zeros of the limiting determinant:
$$
 \begin{aligned}
       H_N(-2+u/N^2)&\longrightarrow H(u)=\det(I-K(u)),\\
       N^2\big((S_N(-2+u/N^2)^{-1})_{11}-1\big)
            &\longrightarrow R(u)=u/2+g(u)^T(I-K(u))^{-1}g(u).
 \end{aligned}                                                       \tag{4}
$$
For the proof use
$$
      K_N=I-S_N(-2+u/N^2),\quad e=(1,0,\ldots)^T,\quad
      g_N=N K_N e,\quad
      N^2 e^T K_N e=u/2 .
$$
The expression on the left in the second line equals $u/2+g_N^T(I-K_N)^{-1}g_N$ identically. We work with two entire determinants, for $I-K_N$ and for
$$
                    \begin{pmatrix} I-K_N&g_N\\-g_N^T&u/2\end{pmatrix}.          \tag{5}
$$
Their quotient, second over first, gives the desired expression.

For clarity the infinite determinants here can be defined by trace-norm approximation with finite rank operators. For $A=\sum_i v_i w_i^T$ of finite rank, expansion of $\det(I+A)$ is the sum over index subsets of the determinants of the corresponding matrices $(w_i^T v_j)$. Each is bounded by the product of the corresponding vector norms by the exterior power inequality. Using singular value decompositions first for $A$ and then for an added $B$ bounds the determinant by $\exp(\|A\|_1)$, and its change by $\exp(\|A\|_1)(\exp(\|B\|_1)-1)$, with subscript 1 for trace norm. These bounds give existence, continuity and holomorphy in (3)–(5). Multiplicativity follows by approximation. For trace class $K$ a nonzero determinant implies invertibility, by separating a finite rank part from a tail of norm less than one and applying the finite rank identity. A tail of sufficiently small trace norm has determinant close to one. This argument also justifies the block formula where the inverse exists.

## 2. A finite sum for the derivative

Let $L=\lceil\log_2(4N)\rceil$. For this section $|u|\le\eta$ for a small fixed constant, $c=-2+u/N^2$, and $\delta=c+2$. Use **all** angles $\theta=\pi q/2^r$ in $(0,\pi)$ with $q$ odd, $1\le r\le L$. Let $\alpha=\alpha_\theta(c)$ be the inverse of zero by $f_c^{r-1}$ continuing $2\cos\theta$. Set
$$
 \begin{aligned}
   T_j&=\sum_{i=0}^j ((f_c^i)'(c))^{-1},\qquad
   w_\theta(c)=\frac{T_{L-r}}{2((f_c^{r-1})'(\alpha))^2},\\
   v_\theta(c)_m&=\sqrt m\,[w^{-m}]\ \frac{1}{\psi_c(w)-\alpha},
                 \qquad m=1,3,\ldots,2N-1.
 \end{aligned}
$$
In particular the first component of $v_\theta$ is one. We have
$$
                   K_N'(u)=N^{-2}\sum_\theta
                             w_\theta(c)v_\theta(c)v_\theta(c)^T.    \tag{6}
$$

Indeed by the differentiated Böttcher equation,
$$
           \partial_c\psi_c(w)
                  =-\sum_{i\ge1}\frac1{(f_c^i)'(\psi_c(w))}.
$$
Only $i\le L$ can contribute in the block after taking the divided difference in the derivative of the Grunsky logarithm. The omitted Laurent terms start in degree $2^{L+1}-1$ before the divided difference, which raises total negative degree by at least one. In the sum through $L$, take partial fractions in the dynamical variable. At a simple inverse $\alpha$ of depth $r-1$, $f_c^r(z)=c+(f_c^{r-1}(z))^2$, giving residue $-w_\theta(c)$ after summing. The poles are simple because no return of zero occurs through $L$. Taking the divided difference of the negative simple fractions proves (6).

Here are the uniform estimates justifying this formula and its tail bound:
$$
      |w_\theta(c)|\le C4^{-r}\sin^2\theta,\qquad
      \|v_\theta(c)\|\le C N/\sin\theta .                            \tag{7}
$$

* Since $4^L|\delta|\le64\eta$, through step $L$ the critical value orbit differs from $-2,2,2,\ldots$ by at most $2\cdot4^i|\delta|$ at step $i$, by the elementary quadratic error estimate in [CollisionDeterminant §7](CollisionDeterminant.md#7-a-lower-bound-on-what-remains). Thus no return occurs, the $T_j$ are bounded, and $T_{L-r}\to 2/3$ for each fixed $r$.
* To continue the preimages, start from angle $\pi/2$ for zero. In the coordinates $z=2\cos t$ one backward step solves $\cos(2t_{\rm new})=\cos t-\delta/2$. At depth $j$ the base angles have sine at least $2^{-j}$, by their odd numerators. The perturbed angles differ from the base ones by $O(|\delta|2^j)$, and the derivative in the $z$ coordinate of each inverse step differs from its base value by a relative $O(|\delta|4^{j+1})$. For details, the step from a perturbed $t$ uses the chosen affine half-angle branch at $\delta=0$. The correction to that branch is at most $C|\delta|/|\sin t|$, by integrating the derivative of inverse cosine on the segment of length $|\delta|/2$. The segment stays at distance $\gtrsim 4^{-j}$ from the branch points, as long as the angle displacement is at most a small multiple of $2^{-j}$. Thus the new displacement is at most half the previous one plus $C|\delta|2^j$, closing the induction by the bound on $4^L|\delta|$. The step derivative in the $z$ coordinate is $1/(4\cos t_{\rm new})$, and the new base cosine has magnitude at least $c_0 2^{-j-1}$. This proves the relative bound. Multiplying and using the base derivative $2^{r-1}/\sin\theta$ in modulus yields the first part of (7), as well as
$$
           |\alpha-2\cos\theta|\le C|\delta|2^r\sin\theta .          \tag{8}
$$
* The inverse chart is available on $|w|\ge e^{1/N}$ for small $\eta$. Indeed $g_c(0)\le C\sqrt{|\delta|}$ by the ellipse comparison in [TipMass §6](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches), and the inverse is defined above the critical height. On the circle $|w|=e^{1/N}$ we have
$$
             |\psi_c(w)-X(w)|\le C|\delta|N |w-w^{-1}|.
$$
This is the expansion in the proof of [DyadicTipRoots (9)](DyadicTipRoots.md#4-a-gamma-formula-for-the-frequencies). The supremum argument there uses the recurrence only on circles at or above this radius, so it applies also to complex $c$ here. It gives $|Q_c|\le C|\delta|N$ there and beyond. Keeping the numerator $|w-w^{-1}|$ in the expansion gives the displayed refinement.
* On that circle $|X(w)-2\cos\theta|=|w-e^{i\theta}||w-e^{-i\theta}|/|w|$ is at least $c_0 N^{-1}(\sin\theta+|w-w^{-1}|)$. Indeed each factor is at least $1/N$ and the larger controls both the separation of the two unit points and the distance from $w$ to its conjugate, up to an $O(1/N)$ error. Thus by (8) and small $\eta$, $|1/(\psi_c(w)-\alpha)|\le2/|X(w)-2\cos\theta|$. The expansion in [DyadicTipRoots §1](DyadicTipRoots.md#1-an-exact-matrix-at-the-base-parameter) bounds the squared circle norm on the right by $C N/\sin^2\theta$. Parseval gives the second bound in (7). For use of this Laurent expansion the denominator has no zeros on or outside the circle, since the height of $\alpha$ is at most $g_c(0)$.

Consequently the contribution to (6) of $r>h$ is $O(2^{-h})$ in trace norm, uniformly in $N$. The same estimate in vector norm applies to $g_N'$ since $v_\theta^T e=1$.

## 3. Passage to the integral kernels

For each fixed angle in §2 and real $0\le t\le\eta$ take $c=-2+t/N^2$. In Euclidean norm on the odd coordinates, $v_\theta/N$ differs by $o(1)$ from the vector
$$
         \left(\frac{\sqrt m}{N}\frac{\sin(m\theta)}{\sin\theta}
                      J_0(\gamma_r\sqrt t\,m/N)\right)_m .          \tag{9}
$$
We give the Fourier detail. On the circle of §2 write $w=e^{\pm i\theta+(1+iy)/N}$. Then by [DyadicTipRoots (5)](DyadicTipRoots.md#2-energy-on-shrinking-neighborhoods),
$$
     \frac{1}{N(\psi_c(w)-\alpha)}
        \longrightarrow
         \frac{1}{\pm2i\sin\theta}
           \frac{1}{\sqrt{(1+iy)^2+\gamma_r^2 t}} .
$$
Indeed the $O(N^{-2})$ shift of this fixed inverse disappears. Divide the circle between its two marked points by assigning each arc to the nearer one. On either resulting interval in $y$ the moduli are bounded by $C_\theta/(1+|y|)$ by §2. Thus the convergence after extending by zero is in $L^2(dy)$.

The inverse Fourier transform with kernel $e^{ixy}$ and factor $1/(2\pi)$ of the last reciprocal square root is $\mathbf1_{x>0}e^{-x}J_0(\gamma_r\sqrt t\,x)$. This follows by the Laplace integral of $J_0$ from its series, first at sufficiently large real part then by continuation (or directly here for small $\eta$). To pass to the discrete coefficients, first restrict the rescaled arcs to $|y|\le M$. The integrals defining the Fourier coefficients, after the phases $e^{\pm i m\theta}$ are removed, then converge to the truncated transforms uniformly for $0\le m/N\le2$. The omitted pieces have mean squared coefficient error, with factor $1/N$ in the sum over $m$, at most $C_\theta/M$ by circle Parseval and the majorant. On the limiting side the Riemann sums for the squared differences between truncated and full transforms converge, with integral $O_\theta(1/M)$ by line Plancherel. The factors $e^{m/N}$ undoing the circle radius are bounded. Adding the phases gives the sine in (9). This proves the assertion, since $m\le2N$.

For the grouped angles of §1 put
$$
        V_{\theta,N}(t)=\sqrt{m_\theta w_\theta(-2+t/N^2)}\,v_\theta/N
$$
using the positive weight for real $t$ in this range. The paired vectors before grouping are identical on odd indices by symmetry, and $m_\theta w_\theta\to\rho_\theta$. Taking products of (9) gives
$$
      V_{\theta,N}(t)^T V_{\phi,N}(s)
                   \longrightarrow
        \mathbf1_{\theta=\phi}\ l_{\theta,t}^T l_{\theta,s}.          \tag{10}
$$
Indeed on the odd integers the two sines have mean product zero at distinct grouped angles and mean square $1/m_\theta$. Apply Riemann summation in each residue class of their common period with $y=m/(2N)$, then substitute $x=y^2$. The diagonal constant is $2\gamma_r^2$ with respect to $dx$.

Now $K_N(u)$ is the integral of the sums of $V V^T$ and $g_N(u)$ that of $\sqrt{m_\theta w_\theta}\,V$. The tail bound from (7) and (10) give convergence of $\operatorname{tr}(K_N^j)$ and $g_N^T K_N^j g_N$ to the analogous expressions for (3), for each $j\ge1$ in the trace and $j\ge0$ in the second expression. In detail, truncate to a fixed number of levels. Each expression becomes the integral of products of the pairings in (10), with bounded scalar factors, so dominated convergence applies. The tails in the powers are uniformly small by telescoping, using the trace-norm bound for one factor and operator bounds for the rest. For sufficiently small positive $u$ the norms are less than $1/2$, so the convergent series for the log determinant and the resolvent prove convergence of both determinants of §1 there.

## 4. Why the convergence extends to fixed complex neighborhoods

For real $-2\le c\le-1$ the matrix $S_N(c)$ is a symmetric contraction by the Grunsky inequality, or by the mixed area formula in [AtOne](AtOne.md#orthogonality-on-the-dynamical-fibers). Consequently $0\le K_N\le2I$ for $0\le u\le N^2$, and
$$
             \|g_N\|^2\le 2N^2 e^T K_N e=u .
$$
Every entry of $S_N(c)$ is polynomial of degree at most $2N$ by the square recurrence and the Grunsky logarithm. In fact the coefficient of $w^{-m}$ in $\psi_c$ has degree at most $(m+1)/2$ and each product in a Grunsky entry has degree at most $(m+n)/2$. Apply the exterior interval polynomial bound to $K_N(v^2)$ and $g_N(v^2)/v$ on $[-N,N]$, testing against unit vectors. It gives
$$
       \|K_N(u)\|\le 2e^{C\sqrt{|u|}},\qquad
       \|g_N(u)\|\le \sqrt{|u|}\,e^{C\sqrt{|u|}} .
$$
Indeed for degree at most $4N$ the bound follows by writing $v=N(w+w^{-1})/2$ with $|w|\ge1$ and using the maximum principle after division by $w^{4N}$. Here $\log|w|\le\operatorname{arsinh}(|v|/N)\le |v|/N$.

To control determinants we also need trace norm. Write $K_N(u)=\sum_{k\ge1}u^k C_{N,k}$. By Cauchy on $|u|=k^2$ the operator norm of $C_{N,k}$ is at most $(C/k^2)^k$. On the other hand, truncating (6) to levels $r\le h$ and taking the coefficient gives a matrix of rank at most $k2^h$ with trace-norm error at most $C_1^k 2^{-h}$ by §2 and Cauchy on a fixed small circle. The rank estimate holds because each term uses only the first $k$ Taylor vectors of one column. The trace norm beyond the first $k2^h$ singular values is bounded by this error. For example project away the range of the approximating matrix and use singular value interlacing. Taking $2^h$ between $k^k$ and $2 k^k$ yields
$$
                       \|C_{N,k}\|_1\le (C_2/k)^k .
$$
If $h>L$ all available levels already enter. Thus both determinants are locally uniformly bounded by the estimates in §1. The small real interval in §3 identifies their unique subsequential limits by the identity theorem. This proves (4).

## 5. The first pole

For real $0\le u\le 5$ all blocks but the one at $\pi/2$ have trace at most $2\gamma_r^2u\le5/12$, using $|J_0|\le1$ on the real axis from its circular integral. For the first block write $b=u/6$. Its largest eigenvalue is strictly below one through $u=4$. Indeed $J_0(2\sqrt z)$ lies between $1-z$ and $1-z+z^2/4$ for $0\le z\le1$ by the alternating series. Thus for $0\le b\le2/3$ its trace is bounded by
$$
    2\int_0^b\int_0^1 (1-2sx+\tfrac32 s^2 x^2)\,dx\,ds
                         =2b-b^2+b^3/3<1 .
$$
At $b=5/6$ the constant unit vector has Rayleigh quotient at least
$$
                    2\int_0^b(1-s/2)^2\,ds
                                    =2b-b^2+b^3/6>1 .
$$
The kernel is strictly positive for $0<u\le5$, so its top eigenvalue is simple and has a strictly positive eigenfunction. Indeed a maximizing real function can be replaced by its absolute value with strict improvement if it changes sign, and two nonnegative maximizing eigenfunctions cannot be orthogonal. The eigenvalue increases strictly, by testing at the earlier positive eigenfunction against the integral of the additional positive rank-one kernels. Thus it passes through one once at $u_*\in(4,5)$.

Embed the positive unit eigenfunction at this crossing as $v_*$ in the direct sum. Then
$$
       \lambda_*=v_*^T K'(u_*)v_*=(v_*^T l_{\pi/2,u_*})^2>0,\qquad
       \beta=\frac{2(v_*^Tg(u_*))^2}{\lambda_*}>0.                 \tag{11}
$$
Indeed both vectors in the inner products are positive on the first block. On the orthogonal complement of $v_*$ the operator $I-K(u_*)$ is invertible. Taking the Schur complement on the line of $v_*$ gives the scalar $-\lambda_*(u-u_*)+O((u-u_*)^2)$ since the off-diagonal blocks vanish at the crossing. Thus $H$ has a simple zero there and $R$ a simple pole with residue $-\beta/2$.

By (4) there is exactly one zero of the scaled finite determinant in a small fixed disk about $u_*$ for large $N$. It is real by conjugation symmetry, and there are no earlier positive real zeros by uniform convergence off that disk on $[0,u_*]$. The scaled residues converge by integrating on the fixed circle. Undoing the $N^2$ in the entry and in the variable, and multiplying by $-2$, proves (2).

## 6. A test on the actual parameter boundary

Take $\chi$ a smooth real cutoff equal to one near $u_*$ and supported within the disk in §5, with derivative supported away from the crossing. Write $\chi_N(c)=\chi(N^2(c+2))$. Let $M_h=\{G_M\le h\}$ for $h>0$, with boundary positively oriented. For all large $N$,
$$
 \begin{aligned}
   \lim_{h\downarrow0}\frac1{2\pi i}\int_{\partial M_h}
                      \chi_N(c)(\bar c+2)\,dc &= O(N^{-8}),\\
   \lim_{h\downarrow0}\frac1{2\pi i}\int_{\partial M_h}
                      \chi_N(c)(B_N(c)+2)\,dc &=(\beta+o(1))N^{-4}.
 \end{aligned}                                                       \tag{12}
$$
Indeed by Green's formula the first integral is the area integral against $dm$ of the $\bar\partial$ derivative of the test. That derivative is bounded independently of $N$. For the second use the same formula plus the residue at $b_N$, which belongs to the real interval of $M$ by (2). The derivative of the cutoff costs $O(N^2)$ and on its support $B_N+2=O(N^{-2})$ by (4). The regular parts therefore cost $O(N^{-8})$ after $h\downarrow0$ since $m(M\cap B(-2,r))=O(r^4)$. This proves (12) without an assumption on differentiability or length of $\partial M$.

There is also a direct test on the shifted roots. For either integrand $V$ in (12), write $W$ for its ordinary $\bar\partial$ derivative away from the pole, extended by zero near the pole in the meromorphic case. Let $r_N=0$ for the true integrand and $r_N=\operatorname{Res}_{b_N}B_N$ for the replacement. Use
$$
        f_V(w)=2\int_{\mathbb C}\log|w-z|\, W(z)\,dm(z)
                           +2r_N\log|w-b_N| ,
$$
omitting the last term if zero. This is the potential with $\Delta f_V=4\bar\partial V$ distributionally. At fixed large $N$,
$$
   \lim_{m\to\infty}
    \frac{\sum_{P_m(w)=D^2}f_V(w)-\sum_{P_m(w)=D}f_V(w)}
         {2\log D}
                        =\int_M W\,dm+r_N,\qquad D=2^m .
$$
Indeed factor the two monic polynomials in the integrals. The regular term converges by [the shifted log comparison](SymmetricRoots.md#6-a-comparison-with-all-but-the-last-coefficient-unchanged). At $b_N\in M$ the normalized log comparison tends pointwise to one since $|P_m(b_N)|\le2$. The right side is precisely the corresponding limit in (12). Hence the excess residue cannot be discarded at the scale of the true local mass. It would take an additional cancellation or subtraction to use this inversion in the area problem.

## 7. Removing the pole still loses an explicit area term

In (12) one can choose a complex $C^1$ cutoff such that for $N=2^n$ the first line and the second line **after subtracting the exact residue** have the following respective asymptotics:
$$
      \boxed{\qquad
        \left(\frac{2265301966865661855\pi^4}{16101509960919154688}
                  \frac{|M|}{\pi}+o(1)\right)N^{-8},
                   \qquad o(N^{-8}). \qquad}                         \tag{13}
$$
Here is the choice. The real interval $[2,6]$ has just the one limiting zero $u_*$ from §5. Indeed through $u=6$ the first trace is at most $4/3$ by the same quadratic bound, the top eigenvalue stays strictly above one after the crossing, and the other blocks have trace at most $1/2$. Thus the construction of §6 works on a fixed narrow complex neighborhood of this interval, by the same local uniform convergence.

Put $C=3\pi^2/8$. Define $g(y)$ to be one on $[1,19/16]$, zero outside $[7/8,5/4]$, and interpolate at both ends by $10t^3-15t^4+6t^5$ with $t$ affine going from zero at the outer endpoint to one at the inner endpoint. Use the real $C^2$ function $f(x)=g(\sqrt{x/C})$ for $x>0$, zero elsewhere. Its support is inside $(2,6)$ and it is identically one on a neighborhood of $[4,5]$. With a smooth vertical cutoff $\eta$ supported sufficiently near zero and equal to one near zero, take
$$
                  \chi(x+iy)=\eta(y)(f(x)+iy f'(x)).
$$
Then $\bar\partial\chi=0$ on the real axis. Since the rescaled area measures in [TipMass (1)](TipMass.md) converge to a measure **supported on that axis**, both integral terms involving $\bar\partial\chi$ are $o(N^{-8})$. For the replacement use the uniform bound from (4) on the derivative support. Only the derivative of $\bar c+2$ gives a surviving term. In particular the same loss occurs for any meromorphic replacements for which $N^2(B_N+2)$ stays uniformly bounded on the scaled derivative support and the interior pole contributions have been removed as in §6, provided no poles meet the contour.

For the true term [TipMass (1)](TipMass.md) gives the coefficient of $|M|/\pi$ as
$$
        C^2 \sum_{j\ge0}16^{-j}
                \sum_{q>0\ {\rm odd}}(q/2^j)^4 g(q/2^j).
$$
Terms with $j<0$ vanish. For $j<5$ the sum without $C^2$ is $8593772133/8589934592$. For $j\ge5$ each subinterval $[l,r]$ of the three polynomial pieces has even integer endpoints after multiplication by $2^j$. Write $y^4g(y)=\sum_k a_k y^k$ on this piece and $\sum_{0\le i<t}(2i+1)^k=\sum_h d_{kh} t^h$ at integer $t\ge0$. Its tail contribution without $C^2$ is
$$
       \sum_{k,h} a_k d_{kh}
          \left((r/2)^h-(l/2)^h\right)
           \frac{2^{-5(4+k-h)}}{1-2^{-(4+k-h)}}.
$$
Adding gives $251700218540629095/251586093139361792$ before multiplying by $C^2$. The [exact arithmetic](check_inverse_tip.py) uses the polynomial difference equation for the odd power sum. This coefficient measures the local loss relative to the target and does not determine its absolute size without $|M|$.
