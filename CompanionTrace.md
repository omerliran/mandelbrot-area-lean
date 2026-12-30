# A finite companion matrix with the critical orbit as its trace

Informal theorem, December 30, 2026. Put $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $d=2^n$, $a=m(M)$ with $dm=dA/\pi$. Use the parameter exterior maps $\Phi,\Psi=\Phi^{-1}$,
$$
 \Psi(w)=w+\sum_{k\ge0} b_k w^{-k},\qquad B=1+\sum_{k\ge0}|b_k|^2 .
$$

There is a rational polynomial matrix $C_d(c)$ of size $d+1$ such that
$$
 \boxed{\displaystyle
 \operatorname{tr} C_d=P_n,\qquad
 \sum_{n\ge1}\int_M|\operatorname{tr}(C_{2^n}^2)|^2\,dm<\infty .}       \tag{1}
$$
Here and below the trace identity is for $n\ge1$. So the trace alone follows the critical orbit. The trace of the square tends to zero in mean square and almost everywhere on $M$, including without any assumption on the exceptional parameters. Outside $M$ this second trace is asymptotic to $\Phi(c)^{2d}$.

One can also count eigenvalues. For any real $h$ let $N_d(c,h)$ count those of $C_d(c)$ of modulus greater than $e^h$, with multiplicities. Put $G=\log|\Phi|$ on the exterior and zero on $M$. We obtain
$$
 \boxed{\displaystyle
     \sum_{n\ge1}\frac1n\int_{\mathbb C}
        |N_{2^n}(c,h)-\mathbf1_{G(c)>2^{-n}}|\,dm(c)<\infty .}       \tag{2}
$$
[Section 12](#12-removing-the-harmonic-weights-for-the-spectral-count-and-variation) removes the factor $1/n$. The count converges in area and almost everywhere to the indicator of the exterior. The proof also gives the area as the limit of the change in the sum of squared root moduli under a unit change of $h$, divided by two. No averaging in $n$ is needed.

Sections 5–9 connect the determinant to an entire sequence of dynamical Faber polynomials. Section 11 gives a second limit retaining the phase. For example, if $s=e^{h+i\theta}$ with $h\ge0$, and $\psi_c$ is the dynamical exterior inverse, then
$
      \sum_{w^d=s}|\Psi(w)|^2-dB
     =2\int_M\log|\psi_c(s)-P_n(c)|\,dm(c)+o(1)
$
in angular mean square, uniformly in bounded $h$ intervals. All these formulas still require an independent evaluation to give a closed form.

## 1. The matrix and the phase parameter

Use the shift $S e_j=e_{j+1}$ on indices starting at zero. Form the infinite matrix with subdiagonal ones, first row
$$
                    (c-b_0,-b_1,-b_2,\ldots)
$$
and zeros elsewhere. Call it $\Lambda(c)$. For any positive integers $d,L$ put
$$
 C_{d,L}(c)=(\Lambda(c)^d)_{0\le i,j\le Ld},\qquad
 C_d=C_{d,1}.
$$
The upper left $(L+1)d$-square of $\Lambda$ suffices. In a path starting at column $Ld$ or below, no index beyond $(L+1)d-1$ is needed before the last step.

Let $S$ now have size $d$ with last column zero, $E=e_0 e_{d-1}^T$ and
$$
 T=S+\sum_{k=0}^{d-1}b_k(S^T)^k,\qquad
 (J_l)_{ij}=b_{ld+j-i}\quad(0\le i,j<d,\ l\ge1).
$$
For $s\ne0$ put
$$
              W_{d,L}(s)=T+sE+\sum_{l=1}^L s^{-l}J_l .
$$
The precise finite identity is
$$
 \boxed{\displaystyle
        \det(cI-W_{d,L}(s))=-s\det(I-C_{d,L}(c)/s) .}                \tag{3}
$$

Indeed introduce $x_{-Ld},\ldots,x_d$ and impose
$$
 \begin{aligned}
   x_{j+1}&=(c-b_0)x_j-\sum_{k=1}^{Ld+j} b_k x_{j-k}
                                      &&(0\le j<d),\\
   x_{-i}&=s^{-1}x_{d-i}              &&(0\le i\le Ld).
 \end{aligned}
$$
Eliminating $x_1,\ldots,x_d$ by the first equations gives the matrix $I-C_{d,L}/s$ in the second. Alternatively eliminate $x_d=s x_0$, followed by all past entries in order $x_{-1},x_{-2},\ldots$. This gives $cI-W_{d,L}(s)^T$ in the first equations up to row signs. Every pivot is independent of $c$, so the determinants agree up to a factor independent of $c$. For the factor, the second elimination costs one factor $1/s$ up to sign. Determine the sign by $s\to\infty$, since the left side has leading term $-s$ by the unit subdiagonal. This proves (3) with all multiplicities.

Write $F_k$ for the polynomial part of $\Phi^k$ and $q_j=F'_{j+1}/(j+1)$. The generating series are
$$
 A(u)=u(\Psi(1/u)-c),\qquad
 -\log A(u)=\sum_{k\ge1}\frac{F_k(c)}k u^k,\qquad
 A(u)^{-1}=\sum_{j\ge0}q_j(c)u^j.                                  \tag{4}
$$
For instance the last identity follows from [the Faber basis in Balance §1](Balance.md#1-a-basis-that-preserves-the-variable-entry). The logarithmic one follows by expanding at infinity with the zero constant term in $u$, or by changing variables to $\Psi$ in the Laurent integral of its logarithmic derivative.

For $1\le p\le L$ we have
$$
                 \operatorname{tr} C_{d,L}^p=F_{pd}(c).             \tag{5}
$$
To check this, all closed paths of length $pd$ in $\Lambda$ visit zero and stay at indices at most $pd-1$, thus survive the compressions. The determinant of $I-u\Lambda$ on the first $pd$ sites is $A(u)$ through degree $pd$, by expansion in the top row. Taking the formal logarithm proves (5). For $d=2^n$ with $n\ge1$, the orbit expansion gives $F_d=P_n$ by the gap at infinity in [AtOne](AtOne.md#mixed-moments-of-the-critical-orbit).

For $p=2,\ L=1$, a single large jump can be lost. In a closed path of $2d$ steps, a jump from $k$ to zero uses $k+1$ steps including the excursions up to $k$. A lost path must have a jump from $k>d$ and there can be only one. The number of starting positions for this jump for which a time divisible by $d$ hits an index greater than $d$ is $2(k-d)$. The segment above $d$ has $k-d$ sites, with at most $d-1$ such sites. The remaining path from zero to zero of length $2d-1-k$ has total weight $q_{2d-1-k}$, by the ordinary renewal expansion of $1/A$. Subtract these lost contributions to get
$$
 \begin{aligned}
 V_d(c):=\operatorname{tr} C_d(c)^2
    &=F_{2d}(c)+2\sum_{k=d+1}^{2d-1}(k-d)b_k q_{2d-1-k}(c)\\
    &=q_{2d}(c)-\sum_{k=1}^{2d-1}\min(k,2d-k)b_k q_{2d-1-k}(c).       \tag{6}
 \end{aligned}
$$
Here $V_d$ means the trace of the square. The second equality follows from $-uA'/A$ in (4).

## 2. A square-summable error on the full parameter set

The Faber energy estimate reads, for finite sums,
$$
       \int_M\left|\sum_{j\ge0}\alpha_j q_j(c)\right|^2 dm(c)
                    \le\sum_{j\ge0}\frac{|\alpha_j|^2}{j+1}.
$$
Indeed on each equipotential $|w|=r>1$ the exterior expansion of a primitive has positive powers $\sum \alpha_j w^{j+1}/(j+1)$. The integral over the enclosed set is the positive-frequency energy less the absolute negative-frequency energy by Green's formula. Drop the latter and let $r$ decrease to one. Consequently
$$
 \int_M |V_d|^2 dm
   \le\frac1{2d+1}+\sum_{k=1}^{2d-1}
                       \frac{\min(k,2d-k)^2}{2d-k}|b_k|^2 .         \tag{7}
$$
At fixed $k$, at most one dyadic $d$ has $k/2<d<k$, costing at most $k$ in weight. The dyadic $d\ge k$ cost at most $\sum_{d\ge k}k^2/d\le 2k$ with dyadic summation. By the [area formula](AtOne.md#what-lean-proves) $\sum k |b_k|^2=1-a$, proving (1). For arbitrary integers $d\to\infty$ the right side of (7) tends to zero by domination by $k|b_k|^2$.

For one interpretation of (6), with $d=2^n$, define
$$
   U_d=-2\sum_{\ell=1}^{d-1}(d-\ell)b_{2d-\ell}\,q_{\ell-1}.
$$
Then $\deg U_d\le d-2$ and $\sum_{n\ge1}\|P_{n+1}-U_{2^n}\|_{L^2(M)}^2<\infty$. So one can approximate the orbit polynomial of degree $2d$ on all of $M$ with less than half the degree. Only the $d-1$ Laurent coefficients immediately preceding $2d$ enter as the weights, and only lower indices are needed for the basis.

## 3. One large eigenvalue outside

For $c=\Psi(w)$, $|w|>1$, conjugate $\Lambda$ to the same matrix for the disk. Here $S$ again denotes the infinite shift. Put
$$
    g(u)=\frac{A(u)}{1-wu},\qquad D=g(S^*),\qquad
                   \Lambda_0=S+w e_0 e_0^T .
$$
Then $g$ and $1/g$ are bounded analytic functions of $u$ on the disk, using univalence, the simple zero at $1/w$, and the separation of $c$ from $M$. The notation $g(S^*)$ uses the upper triangular matrix with Taylor coefficients on successive diagonals. Its norm is bounded by $\|g\|_\infty$ by taking the adjoint of multiplication in Hardy space with conjugated coefficients. We have
$$
                      D\Lambda=\Lambda_0 D.                          \tag{8}
$$
Indeed $g(S^*)S-Sg(S^*)$ has just the first row of the shifted coefficients of $g$. Now use $(1-wu)g=A$, including $g(0)=1$.

We give uniform details as $c$ ranges in a bounded disk and $|w|-1\ge1/d$. Here $|w|$ has a uniform upper bound by the normalization of $\Psi$. We have
$$
                    \|D\|\le C d,\qquad \|D^{-1}\|\le C d^2.          \tag{9}
$$
For the first bound pass to circles in $u$ limiting to the unit circle. There $|1-wu|$ has limiting lower bound $|w|-1$ and the numerator is uniformly bounded. For the second, $\operatorname{dist}(c,M)\ge (|w|-1)^2/|w|$ by applying the growth theorem to $1/(\Psi(1/u)-p)$ for $p\in M$. All cluster values of $\Psi$ on this circle are in $M$, which gives the stated denominator estimate. The same bounds apply to the finite triangular sections of $D$ and their inverses.

Let $P$ project onto $0,\ldots,d$, $Q=I-P$, $D_d=PDP$ on the truncated space. From triangularity, $D_d^{-1}=PD^{-1}P$ there. Consequently
$$
 \begin{aligned}
 D_d C_d D_d^{-1}
    &=P\Lambda_0^dP-PD QD^{-1}Q S^d P\\
    &=v e_0^T+R,\qquad v=(w^d,w^{d-1},\ldots,1)^T,\qquad
                           \|R\|\le C d^3 .                         \tag{10}
 \end{aligned}
$$
Indeed $\Lambda_0^d-S^d$ has its range in $0,\ldots,d-1$, so the $Q$ term sees just $S^d$. The projection $v e_0^T/w^d$ has norm at most $\sqrt{d+1}$. The resolvent of $v e_0^T$ at $\xi$ therefore has norm at most $C\sqrt d/\operatorname{dist}(\xi,\{0,w^d\})$. By interpolation from $R=0$, whenever $dG(c)\ge10\log d$ and $d$ is large, exactly one eigenvalue is in $|\xi-w^d|\le d^4$ and all others are in $|\xi|\le d^4$. This proves the exterior assertion on $V_d$ by squaring and summing. It also gives the large root with an error small even after taking logarithms.

At a fixed $c$ in the interior the picture is different. Use $w=0$, $g=A$, which has a bounded analytic inverse there. The same calculation gives (10) with $v=e_d$. The operators $PD Q$, when written in the indices $d-i$ and $d+1+j$, are supported on a truncation of the fixed Hankel matrix $(g_{i+j+1})_{i,j\ge0}$ of finite squared Hilbert–Schmidt norm $\sum_{k\ge1}k|g_k|^2$. Thus to any fixed operator norm tolerance the range of the right hand side in (10) is in the last bounded number of coordinates, uniformly in $d$. On inputs supported in those last coordinates this operator tends to zero. In fact $QS^dP$ carries these inputs to the vicinity of $2d$, and the projection of $QD^{-1}Q$ of these vectors onto any fixed number of sites just above $d$ tends to zero, by decay of its Taylor coefficients. Approximate $PD Q$ by a fixed rectangular truncation to conclude. The square of (10) therefore tends to zero in operator norm, locally uniformly in the interior. Uniformity follows from the compact family of bounded analytic symbols there and the Hilbert–Schmidt tail bound, which is independent of $c$ beyond the first coefficient.

In particular the spectral radius of $C_d$ tends to zero at every interior point, while its first trace need not tend to zero. At $c=-1$, for example, the dyadic first trace alternates between $0$ and $-1$.

## 4. Controlling the entire root list

For $W=W_{d,1}(e^{h+i\theta})$ let
$$
 \mathcal L_d(h)=\int_0^{2\pi}\sum_{\lambda\in\operatorname{spec} W}
                           |\lambda|^2\,\frac{d\theta}{2\pi},
   \qquad M_r=\{G\le\log r\},\qquad a_d=m(M_{\exp(1/d)}).
$$
Use algebraic multiplicities. We will show that on every bounded real interval $I$,
$$
     \sum_{n\ge1}\frac1n\sup_{h\in I}
       |\mathcal L_d(h)-dB-2h a_d|<\infty,\qquad d=2^n.              \tag{11}
$$
The appearance of $a_d$ instead of its limit matters in this summability statement.

### 4.1. Upper bound by a diagonal similarity

Conjugate by the diagonal matrix with entries $r^i$ for $0\le i<d$, where $r=e^{h/d}$. The shifted entries then have modulus $r$, including the corner, and a term $b_k$ at either occurrence has modulus $|b_k| r^{-k}$. Integrating the squared Frobenius norm eliminates all the cross terms by their distinct phases. Schur triangularization yields
$$
  \mathcal L_d(h)\le U_d^*(h)=
   d e^{2h/d}+\sum_{0\le k<2d} n_{dk}|b_k|^2 e^{-2hk/d},
 \quad
 n_{dk}=\begin{cases}
    d&0\le k\le d,\\
    2d-k&d<k<2d .
 \end{cases}                                                        \tag{12}
$$
For $h$ in a fixed bounded interval $I$ we have
$$
       \sum_{d=2^n,\ n\ge1}\sup_{h\in I}|U_d^*(h)-dB-2h a_d|<\infty .
$$
For details, the ordinary exterior area formula at the positive height $1/d$ gives $a_d=e^{2/d}-\sum_{k\ge1} k|b_k|^2 e^{-2k/d}$. Subtract $dB+2h a_d$ from (12). The first term has error $O_I(1/d)$. The coefficient of $|b_k|^2$ has error $O_I(k^2/d)$ for $k\le d$ by Taylor expansion and $O_I(d)$ for $k>d$, using $k e^{-2k/d}=O(d)$. At fixed $k>0$ both geometric sums together cost $O_I(k)$ and $\sum k|b_k|^2$ is finite.

### 4.2. Lower bound from the companion eigenvalues

For all $h$ in the interval choose a single large disk $\Omega$ containing $M$, all sets $M_{\exp(1/d)}$ and the spectra of $W$. Indeed $T$ is a finite compression of a bounded Laurent multiplier, and $\|J_1\|_F^2\le\sum k|b_k|^2$. Let $\xi_j$ be the eigenvalues of $C_d(c)$ and set
$$
   L_d(c,h)=h+\sum_j(\log|\xi_j|-h)_+ ,
$$
with zero contribution from a zero eigenvalue. By (3) and Jensen's formula this is the angular mean of $\log|\det(cI-W)|$. Hence
$$
       \frac{\mathcal L_d(h)-dB}2
              =\int_\Omega (L_d(c,h)-dG(c))\,dm(c).                \tag{13}
$$
Here $G(c)=\int_{\mathbb T}\log|c-\Psi(u)|\,d\omega(u)$ uses harmonic probability $d\omega$ and almost everywhere radial values. Its second moment is $B$. Apply the elementary identity $\int_{|c|<R}\log|c-z|\,dm(c)=R^2(\log R-1/2)+|z|^2/2$ for $|z|\le R$, as in [Balance §3](Balance.md#3-the-spectral-lower-estimate). The logarithms have uniformly bounded absolute integrals in this disk. More directly, average $\log|c-\Psi(r u)|$ for $r>1$ to get $\max(G(c),\log r)$ by Jensen's formula in the exterior coordinate. Apply the disk identity at fixed $r$ and let $r\downarrow1$ using the Laurent coefficients. This avoids requiring any boundary limit at a prescribed $c$.

On $dG\ge 10\log d$ the large eigenvalue in (10) shows that $L_d-dG\ge -C d^{-6}$. Elsewhere $L_d\ge h$, giving on the whole disk, for large $d$,
$$
 L_d-dG-h\mathbf1_{dG\le1}
       \ \ge -C_I\big(d^{-6}+dG\mathbf1_{0<dG\le10\log d}\big).     \tag{14}
$$
For the intermediate heights $1<dG\le10\log d$ the constant in this bound absorbs $|h|$. For every $x>0$ we have the uniform estimate
$$
     \sum_{n\ge1}\frac{2^n x}{n}
                       \mathbf1_{2^n x\le10 n\log 2}\le C .
$$
Indeed the ratio of successive terms without the cutoff is at least $4/3$ from $n=2$ onward, and the last retained term is bounded. Integrate with $x=G(c)$, using zero summands on $M$. This proves the required summability of the lower error in (13), and (11) follows. In particular the mean squared departure from normality, namely $U_d^*(h)-\mathcal L_d(h)$ after the indicated similarity, is summable with the same weights. This step used no assumed decay rate for the area of a thin outer neighborhood of $M$.

### 4.3. Recovering an integer count

By (13) the function $\mathcal L_d$ is convex and
$$
                \tfrac12\mathcal L'_{d,+}(h)
                       =\int_\Omega(1-N_d(c,h))\,dm(c).             \tag{15}
$$
The right derivative handles roots on the threshold. For each fixed $d$ differentiation from the right is justified by the bound on the number of roots. Outside $\Omega$ the count is one by the argument principle in (3), since the winding number of $\det(cI-W)$ is zero there by continuation to infinity.

Use the two secant slopes from $h\pm1$ in (11). Their bounds show that the integral of $N_d-\mathbf1_{dG>1}$ has absolute value summable with weights $1/n$. Its negative part before integration is bounded by the indicator of $1<dG\le10\log d$ for large $d$, by (10). This is summable in the same integrated sense by the bound following (14). This proves (2). The argument is uniform on bounded intervals if the supremum in $h$ is taken after integrating the absolute value.

Thus for any fixed $h$,
$$
 \lim_{j\to\infty}
 \frac{\displaystyle\sum_{n=1}^j\frac1n\int_{\mathbb C}
                     (1-N_{2^n}(c,h))\,dm(c)}
      {\displaystyle\sum_{n=1}^j\frac1n}
           =a.                                                       \tag{16}
$$
The same limit holds with the integral replaced by
$(\mathcal L_{2^n}(h+1)-\mathcal L_{2^n}(h))/2$.
In both cases this follows from $a_d\downarrow a$ by continuity of measure from above.

## 5. All powers at the last compression before exact recovery

For each $p\ge1$ let
$$
  V_{d,p}=\operatorname{tr}\big(C_{d,p-1}^p\big),\qquad
  D_{d,p}(c)=-\sum_{j=1}^{d-1}(d-j)b_{pd-j}q_{j-1}(c) .
$$
Here $C_{d,0}$ is just entry $(0,0)$ of $\Lambda^d$, equal to $q_d$. The same path count as in (6) gives
$$
  \boxed{\displaystyle
       \frac{F_{pd}}p=D_{d,p}+\frac{V_{d,p}}p,\qquad
       \sum_{n\ge1}\sum_{p\ge1}
                  \frac{\|V_{2^n,p}\|_{L^2(M)}^2}{p^2}<\infty .}     \tag{17}
$$
For $p\ge2$ only a jump $k>(p-1)d$ can exclude a path. It can occur only once and there are $p(k-(p-1)d)$ positions that put one of the $p$ observations above the cutoff. This gives the first identity on setting $j=pd-k$. For $p=1$ use (4).

To see joint summability, substitute $F_{pd}=q_{pd}-\sum_{k=1}^{pd-1} k b_k q_{pd-1-k}$. After division by $p$ the coefficient of $-b_k q_{j-1}$ in $V_{d,p}/p$, where $j=pd-k$, is $(p-1)j/p$ if $1\le j<d$, and $k/p$ if $j\ge d$. The $q_{pd}$ term costs $1/(p^2(pd+1))$, summable over $p$ and dyadic $d$. Apply the Faber bound to the other terms at fixed $k$.

* For $1\le j<d$ the weight on $|b_k|^2$ is at most $d$, at most once per $d$, and vanishes for $d\ge k$.
* For $j\ge d$ put $t=k/d$. The sum over $p$ of the weights is
$$
                d\sum_{p\ge1+t}\frac{t^2}{p^2(p-t)} .
$$
For $t<1$ this costs $O(dt^2)$ by comparison with $\sum p^{-3}$. For $t\ge1$ split at $2t$ to get $O(d(1+\log t))$ by harmonic summation and the cubic tail.

Summing over dyadic $d$ gives a bound $Ck$, proving (17).

## 6. What the coefficients approximate after summing

For $c\in M$ let $\psi_c$ denote the exterior inverse on the dynamical plane and $F_p^c$ the dynamical Faber polynomials. Define the analytic logarithm tending to zero at infinity by
$$
     J_n(c,s)=-\log\frac{\psi_c(s)-P_n(c)}{s}
                 =\sum_{p\ge1}\frac{F_p^c(P_n(c))}{p}s^{-p},
                          \qquad |s|>1 .
$$
Write $H^2$ for the coefficient square norm space on that exterior disk. We claim
$$
 \boxed{\displaystyle
  \sum_{n\ge1}\int_M
       \left\| J_n(c,\cdot)-\sum_{p\ge1}D_{2^n,p}(c)s^{-p}
       \right\|_{H^2}^2 dm(c)<\infty .}                             \tag{18}
$$
This includes the first power and the **whole** dynamic logarithm. All second terms have parameter degree at most $2^n-2$ despite the unbounded angular indices. For fixed $n$ the series of polynomials is well defined in this norm by $\sum |b_k|^2<\infty$ and the finite set of $q_{j-1}$.

First, as polynomial identities,
$$
      F_{pd}(c)=F_p^c(P_n(c)),\qquad 1\le p\le 2d-2.                \tag{19}
$$
Indeed $\psi_c(v)^2+c=\psi_c(v^2)$ and the Laurent coefficient at $v^{-j}$ in $\psi_c$ has degree at most $(j+1)/2$ by triangular comparison. Thus in $F_p^c(\psi_c(v))=v^p+\sum_{j\ge1} r_{pj}(c)v^{-j}$ one has $\deg r_{pj}\le(p+j)/2$. This follows by canceling lower powers successively with the same weighting of a coefficient of degree $k$ by $2k$. Equivalently assign weights one to the dynamic variable and two to $c$, so that $F_p^c$ has weighted degree at most $p$. Put $v=\Phi(c)^d$ near infinity and use $\psi_c(\Phi(c)^d)=P_n(c)$. Each discarded term has order at most $(p+j)/2-dj<0$ at infinity in the range in (19). These substitutions also work formally since the orders tend to minus infinity. Compare [DyadicSquares §3](DyadicSquares.md#3-critical-orbits-and-the-endpoint-term).

Here is a uniform tail estimate valid for both planes. Let $Z$ be the capacity-one exterior inverse and $x$ a point in its omitted set. Write $-\log((Z(s)-x)/s)=\sum A_p s^{-p}/p$. Then for $D\ge2$,
$$
                \sum_{p\ge D}|A_p/p|^2\le C\frac{\log D}D .          \tag{20}
$$
In fact consider the derivative energy of this logarithm on $|s|\ge e^{1/D}$. On $e^{1/D}\le |s|\le 2$ the $1/s$ term is harmless. Change variables $z=Z(s)$ in the other term. By the schlicht growth theorem on $1/(Z(1/u)-x)$ the image lies in $c_0/D^2\le |z-x|\le 5$, so the integral of $|z-x|^{-2}$ is $O(\log D)$. For $|s|\ge2$ use the removable Taylor expansion in $u=1/s$. The real part of the logarithm is uniformly bounded up to $|u|\le 3/4$ by the same growth estimates, giving a bounded derivative on the half disk by the harmonic gradient estimate. Consequently $\sum_{p\le D}|A_p|^2/p=O(\log D)$ by radial orthogonality. Sum over dyadic intervals beyond $D$ to get (20).

Now (19) and (17) suffice through $2d-2$. For the remaining **dynamical** coefficients use (20) with $Z=\psi_c,x=P_n(c)$ at cost $O(\log(2d)/d)$ for each $n$. For the polynomials $D_{d,p}$ apply the Faber bound directly. This costs
$$
           \sum_{p\ge2d-1}\sum_{j=1}^{d-1}
                         \frac{(d-j)^2}{j}|b_{pd-j}|^2 .
$$
For fixed $k=pd-j$ there is at most one such pair $(p,j)$ per $d$, and $k\ge d^2$. The sum of $d^2$ over dyadics $d\le\sqrt{k}$ is at most $2k$. The area formula now gives joint summability and proves (18). This separate estimate matters because subsampling $F_{pd}/p$ on the parameter plane introduces a factor $d$ in comparison with (20).

## 7. Summation at unit modulus, uniformly in the number of retained turns

Traces can be exact while summing a determinant at the boundary fails. Here one can pass to the determinant on the **actual unit circle**, with a local assumption on the parameter. In this section $c$ lies in the interior of $M$. Write $\tau=e^{i\theta}$ and take all norms in $\theta$ with normalized circle measure. For every positive integer $L$ put
$$
   D_{d,L}^*(c,\tau)=\det(I-\tau C_{d,L}(c)),\qquad
   J_{n,L}(c,\tau)=\sum_{p=1}^L\frac{F_p^c(P_n(c))}{p}\tau^p .
$$
Then
$$
 \boxed{\displaystyle
   \sum_{n\ge1}\sup_{L\ge1}
   \big\|\log|D_{2^n,L}^*(c,\tau)|+\Re J_{n,L}(c,\tau)\big\|_1^2
                         <\infty .}                                \tag{21}
$$
The bound is uniform for $c$ in compact subsets of the interior. In particular if $L=L(n)\to\infty$, the error in replacing $\log|D_{d,L}^*|$ by $\log|\psi_c(1/\tau)-P_n(c)|$ tends to zero in $L^1$, by (20). The finite angular cutoff can grow arbitrarily slowly.

### 7.1. Reduction to consecutive blocks of a single matrix

Put $m=Ld+1$ for the matrix size in this section, and $g=A$, $h_0=1/g$. Both functions are bounded and analytic of finite Dirichlet energy by the separation from the exterior and $\sum k |b_k|^2<\infty$. Define an infinite matrix with indices starting at zero by
$$
             J_{ij}=\sum_{k=0}^j g_{1+i+k}(h_0)_{j-k}.
$$
It is Hilbert–Schmidt by the factorization into the Hankel matrix $(g_{1+i+k})$ and the bounded upper triangular multiplier for $h_0$. It has the second expression
$$
             J_{ij}=-\sum_{k=0}^i g_{i-k}(h_0)_{1+j+k}
$$
by $gh_0=1$. This second expression gives a bound at the other edge.

Use (10) with $w=0$ on $m$ sites. Write $S_m$ for the truncated shift. After similarity the matrix is $S_m^d-Z$, where $Z$ has only its last $d$ columns, with
$$
               Z_{m-1-i,m-d+j}=J_{ij}
               \quad(0\le i<m,\ 0\le j<d).
$$
This follows by multiplying $PD QD^{-1}Q S^dP$ in that order. The determinant of $I-\tau S_m^d$ is one, so factor it off and take the remaining determinant on those last $d$ coordinates. We get
$$
 \begin{aligned}
 D_{d,L}^*&=\det(I+K(\tau)),\\
 K(\tau)&=\sum_{\ell=0}^L \tau^{\ell+1}K_\ell,\qquad
 (K_\ell)_{ij}=J_{\ell d+d-1-i,j}\quad(0\le i,j<d),
 \end{aligned}                                                       \tag{22}
$$
where for this formula only, rows with index at least $m$ are set to zero. Thus $K_L$ has at most one nonzero row.

### 7.2. Two factors are small in trace norm

Let $\|\cdot\|_F$ denote the Frobenius norm and $\|\cdot\|_{\rm tr}$ the sum of singular values. Set
$$
 e_d^2=\sum_{i\ge d/2,\ j<d}|J_{ij}|^2+
               \sum_{i<d,\ d/2\le j<d}|J_{ij}|^2 .
$$
The two representations of $J$ imply
$$
                   \sum_{n\ge1} e_{2^n}^2<\infty .                   \tag{23}
$$
In the first sum, use the bounded upper triangular multiplier on the first $d$ columns. The remaining bound is a constant times $\sum_{k>d/2}\min(k,d)|g_k|^2$. In the second, use the bounded lower triangular multiplier on the first $d$ rows and the analogous bound for $h_0$. For each $k$, the sum of $\min(k,d)$ over dyadic $d<2k$ is at most $4k$. All these bounds are uniform on compact interior sets. Uniform decay of $e_d$ there follows also by compactness of the family of $h_0$ in the Dirichlet norm, from differentiating the reciprocal.

By circle orthogonality, the integral of $\|K-\tau K_0\|_F^2$ is bounded by $e_d^2$, independently of $L$. In $K_0^2$ insert a projection on the first half of the coordinates, plus its complement. The first half costs at most $e_d$ in the last factor since the rows of $K_0$ are reversed. The second half costs at most $e_d$ in the first factor. Since a product has trace norm at most the product of the Frobenius norms, Cauchy–Schwarz gives
$$
             \int\|K(\tau)^2\|_{\rm tr}\,d\omega(\tau)\le C e_d .     \tag{24}
$$
This estimate also holds on every smaller radius. The log determinant satisfies
$$
 \log|\det(I+K)|-\Re\operatorname{tr}K
      \le\tfrac12\sum_{\lambda\in\operatorname{spec}K}|\lambda|^2
      \le\tfrac12\|K^2\|_{\rm tr}.
$$
The first inequality follows from $\log x\le x-1$ on the squared moduli. For the second use Schur triangularization and the sum of the absolute diagonal entries as a lower bound for the trace norm. Since the difference on the left has nonnegative mean by Jensen's formula, (24) bounds its $L^1$ norm by $C e_d$, even when the determinant has zeros on the circle.

### 7.3. The linear trace with all its coefficients

The Fourier coefficients of the real logarithm may involve zeros in the disk. Instead compute the traces in (22) algebraically, regarding all coefficients of $A$ and $1/A$ as polynomials in $c$. These identities hold on the entire parameter plane. For $p\ge2$ set
$$
 R_{d,p}=\sum_{j=1}^{d} b_{pd-j} q_{j-1}(c).
$$
Then
$$
 \begin{aligned}
  \operatorname{tr}K_{p-1}
       &=\sum_{r=0}^{d-1}(d-r)g_{pd-r}(h_0)_r
               &&(1\le p\le L)\\
       &=\begin{cases}
             -F_d(c)&p=1,\\
             -D_{d,p}+R_{d,p}&2\le p\le L,
          \end{cases}\\
  \operatorname{tr}K_L&=R_{d,L+1}.
 \end{aligned}
$$
Use the first formula for $J$ in the diagonal sum and $-u A'/A$ for $p=1$. The last trace uses only row $Ld$ of $J$. By the Faber estimate
$$
    \sum_{p\ge2}\|R_{d,p}\|_{L^2(M)}^2
            \le\sum_{k\ge d}|b_k|^2 .
$$
This is summable in dyadic $d$ by the area theorem. By (18), and $F_d=P_n$ for the first term, it follows that
$$
  \sum_{n\ge1}\int_M\sup_{L\ge1}
       \|\operatorname{tr}K(\tau)+J_{n,L}(c,\tau)\|_2^2\,dm(c)
                         <\infty .                                  \tag{25}
$$
Indeed for each $n$ one can bound the supremum by a constant times the sum of the squared coefficient errors in (18) and of $|R_{d,p}|^2$ over $p\ge2$. Submean on interior disks for these holomorphic coefficients gives the locally uniform version. Combine (25) with (24) to get (21).

## 8. An exact conserved product

At $L=1$ the finite determinant gives
$$
 \det(sI-C_d(c))=(-1)^{d+1}\det(J_1+s(T-cI)+s^2 E).
$$
In particular in **every** dimension $d\ge1$,
$$
 \boxed{\displaystyle
   \det C_d(c)=\det J_1,\qquad 2^{d(2d+1)}\det J_1
                                      \ \text{is an odd integer}.} \tag{26}
$$
Here the arithmetic assertion is specific to this exterior map. To prove it put
$$
 r_j=2^{j+1}-1,\qquad X_j(u)=u^{2^j}P_j(\Psi(1/u)).
$$
Use $X_j=1+O(u^{r_j})$ and $X_j^2=X_{j+1}-u^{r_j}X_0$ as in the [dyadic gap](AtOne.md#area-from-consecutive-high-degrees). Then $Z_j=X_j(4v)-1$ belongs to $2^{2r_j-1}\mathbb Z[[v]]$. Induct on the positive coefficient index, descending in $j$ at each index from the first guaranteed zero. In
$$
            2Z_j=Z_{j+1}-Z_j^2-(4v)^{r_j}(1+Z_0)
$$
the first term already has divisibility by $2^{2r_j}$ and the others use only earlier coefficients with the necessary divisibility. For $Y=Z_0/2$ we get $Y+Y^2=Z_1/4-v(1+2Y)$. Reduction modulo two gives
$$
          Y\equiv\sum_{k\ge0}v^{2^k},\qquad
        2^{2m+1} b_m\equiv\mathbf1_{m+1\text{ a power of two}} .
$$
Reverse the rows of $J_1$ and scale the resulting entries $b_{i+j+1}$ by $2^{2i+2j+3}$. Every term of the determinant acquires the factor in (26). Modulo two the resulting matrix is
$H_d=(\mathbf1_{i+j+2\text{ a power of two}})_{0\le i,j<d}$.
Let $K_d^0$ be the analogous matrix with $i+j+1$. Group even indices first and put $b=\lfloor d/2\rfloor$, $a_0=d-b$. Then $H_d$ has diagonal blocks $K_{a_0}^0,H_b$ and zero off-diagonal blocks. In $K_d^0$ the odd-odd block is zero, the even-even block has just the top-left unit, and the off-diagonal blocks are the $a_0$ by $b$ truncation of the array $K^0$ and its transpose. In even size the determinant is $\det(K_b^0)^2$ modulo two. In odd size the unmatched even row and column force the top-left unit and the remaining determinant is $\det(H_b)^2$. Induct from the size-one and empty cases. This proves (26).

All the eigenvalues are therefore nonzero. Their reciprocals are the eigenvalues of the affine pencil
$$
             \begin{pmatrix}
               J_1^{-1}(cI-T)&-J_1^{-1}e_0\\
               e_{d-1}^T&0
             \end{pmatrix},                                        \tag{27}
$$
by a Schur complement. Thus the negative power traces are polynomials of degree at most the absolute value of the power. But (26) constrains the **sum** of the logarithms of the moduli. Formula (13) needs only the parts above a threshold. The analogous count at the reciprocal threshold in (27) gives the complementary number, with equality cases assigned accordingly.


## 9. A determinant estimate including all parameters in $M$

For $c\in M$, including boundary points, retain the notation of (21) and (22). Both finite identities in (22) extend algebraically since every entry of each finite block is a polynomial in $c$. Then
$$
 \boxed{\displaystyle
  \sum_{n\ge1}\frac1n\int_M\,
    \sup_{L\ge1,\ 0\le r\le1}
     \big\|\log|D_{2^n,L}^*(c,r\tau)|+\Re J_{n,L}(c,r\tau)\big\|_1\,dm(c)
       <\infty .}                                                    \tag{28}
$$
The norm is in $\tau$ alone. The order of operations allows an angular cutoff $L$ and radius $r$ chosen separately at every parameter and level. The estimate keeps the harmonic weights from (2). It needs no boundary area conjecture.

Fix $0<\alpha<1$ and choose $w_i=((i+1)/d)^\alpha$, $0\le i<d$. Conjugate $K$ by the diagonal matrix with entry $\sqrt{w_i}$ at site $d-1-i$. Denote the result by $\widetilde K$. For all these radii and cutoffs,
$$
  \int\|\widetilde K(r\tau)\|_F^2d\omega(\tau)
      \le A_d(c):=
      \sum_{\ell\ge0}\sum_{i,j<d}
          \frac{w_i}{w_{d-1-j}} |J_{\ell d+i,j}(c)|^2 .
$$
This follows by orthogonality of distinct angular powers. We show
$$
 \int_M A_d\,dm
 \le C_\alpha\log(2d)
 \left[d^{-\alpha}
  +\sum_{k\ge1}\min(k,d)\min(1,(k/d)^\alpha)|b_k|^2\right].           \tag{29}
$$

Write $I=\ell d+i$. For $I=0$ use $J_{0j}=-q_{j+1}$. The Faber bound gives a total cost at most $\sum_{j<d}(d-j)^{-\alpha}/(j+2)=O_\alpha(d^{-\alpha}\log(2d))$ by splitting at $d/2$. For $I\ge1$ use
$$
  \int_M |J_{Ij}|^2\,dm
    =\int_M\left|\sum_{u=0}^j b_{I+u}q_{j-u}\right|^2 dm
    \le\sum_{u=0}^j\frac{|b_{I+u}|^2}{j-u+1}.
$$
Fix $k=I+u$. For each $u$ there is one pair $(\ell,i)$. If $k<d/2$ we have $u<k$ and $w_i\le(2k/d)^\alpha$. For each such $u$,
$$
  \sum_{j=u}^{d-1}\frac{(d/(d-j))^\alpha}{j-u+1}
                          \le C_\alpha\log(2d)
$$
by splitting at $3d/4$. For $k\ge d/2$ replace $w_i$ by one and allow all $0\le u\le j<d$. The resulting bound is
$$
  \sum_{j<d}(d/(d-j))^\alpha\sum_{u=0}^j\frac1{j-u+1}
                         \le C_\alpha d\log(2d) .
$$
Together these prove (29). At fixed $k$ the dyadic sum of $\min(k,d)\min(1,(k/d)^\alpha)$ is bounded by $C_\alpha k$. Since $\log(2d)/n$ is bounded, we have $\sum_{n\ge1} n^{-1}\int_M A_{2^n}\,dm<\infty$.

As in §7.2, the positive part of $\log|D_{d,L}^*|-\Re\operatorname{tr}K$ is at most $\|\widetilde K\|_F^2/2$. The trace and determinant are invariant under similarity. The difference has nonnegative angular mean by Jensen, so its angular $L^1$ norm is at most $A_d(c)$ for every $L,r$. For the linear term (25) holds with the additional supremum in radius by Parseval. Use Cauchy–Schwarz over $n$ against $1/n$ and over $M$ to conclude (28).

For instance if $L_n\to\infty$ and $H_N=\sum_{n=1}^N1/n$, then
$$
 \lim_{N\to\infty}\frac1{H_N}
 \sum_{n=1}^N\frac1n\int_M\!\int_{\mathbb T}
 \left|\log|D_{2^n,L_n}^*(c,\tau)|-
            \log|\psi_c(1/\tau)-P_n(c)|\right|d\omega(\tau)\,dm(c)
   =0.
$$
Here the second term uses the radial boundary value, which exists almost everywhere by (20). Indeed its omitted tail costs $O(\sqrt{\log(2L_n)/L_n})$ in angular $L^1$. If $L_n\ge n^\delta$ for any fixed $\delta>0$, the sum even converges before division by $H_N$.

## 10. Splitting the trace at unequal times

A two-variable calculation identifies exactly the energy discarded by the estimate for the trace of the square. In this section $\Pi_r$ is projection onto sites $0,\ldots,r$ and $\beta(x)=\sum_{k\ge0}b_kx^k$. Let
$$
 \begin{aligned}
  v(x)&=(1,x,x^2,\ldots)^T,\qquad
  H=1\oplus(-b_{i+j-1})_{i,j\ge1},\\
  K(x,y)&=v(x)^THv(y)
     =1-xy\frac{\beta(x)-\beta(y)}{x-y}
     =\frac{\Psi(1/x)-\Psi(1/y)}{1/x-1/y},\qquad Q(x)=1/A(x).
 \end{aligned}
$$
The symbol $K(x,y)$ here denotes a scalar divided difference. It is separate from the finite block matrix of §7. Reading off the first rows of powers gives an identity of formal series
$$
      \sum_{r\ge0}x^r\Pi_r\Lambda^r=Q(x)\,v(x)v(x)^T H .             \tag{30}
$$
Indeed in row zero, column zero the coefficients are $q_r$. Starting instead in column $j\ge1$, the first jump to zero contributes $-\sum_{l\ge1} b_{j+l-1}x^l$, followed by the same $Q$. Each higher row $i$ in the series is $x^i$ times row zero. This proves (30), with every coefficient a finite rank operator. The infinite matrix $H$ is Hilbert–Schmidt by the area theorem.

Define $U_{\ell,r}=\operatorname{tr}(\Pi_\ell\Lambda^\ell\Pi_r\Lambda^r\Pi_\ell)$ for $\ell,r\ge0$. Taking traces in (30) yields
$$
 \begin{aligned}
   \sum_{\ell,r\ge0} U_{\ell,r}x^\ell y^r
     &=Q(x)Q(y)K(x,y)^2
       =K(x,y)\frac{xQ(x)-yQ(y)}{x-y},\\
   U_{\ell,r}
     &=q_N-\sum_{\substack{j+k=N\\j,k\ge1}}
           \min(\ell,r,j,k)b_k q_{j-1},\qquad N=\ell+r .             \tag{31}
 \end{aligned}
$$
The last coefficient follows since $xy(x^k-y^k)(x^j-y^j)/(x-y)^2$ has the stated minimum as coefficient at $x^\ell y^r$. In particular $U_{d,d}=V_d$ and $U_{k-1,k+1}-U_{k,k}=b_k q_{k-1}$.

Set $U_N=U_{\lfloor N/2\rfloor,\lceil N/2\rceil}$ and use positive indices for coefficient vectors. For finite vectors $v$ let $\mathcal G v$ be the sequence of negative coefficients of $\sum_{j\ge1}v_jF_j(\Psi(w))/\sqrt j$, multiplying the coefficient at $w^{-l}$ by $\sqrt l$. Keeping the negative frequencies in §2 gives
$$
    \int_M\left|\sum_{j\ge1}\sqrt j\,v_j q_{j-1}\right|^2dm
       +\|\mathcal G v\|_2^2=\|v\|_2^2 .
$$
For each $N\ge1$ set $(v_N)_j=-\min(j,k)b_k/\sqrt j$ if $k=N-j\ge1$ and zero otherwise. Then
$$
 \boxed{\displaystyle
 \sum_{N\ge1}\frac1N\left[
       \int_M|U_N-q_N|^2dm+\|\mathcal G v_N\|_2^2\right]=1-a.}      \tag{32}
$$
Indeed by (31) the bracket is $\|v_N\|_2^2$. At fixed $k$ its total weight on $|b_k|^2$ is $k$, because
$$
 \sum_{j\ge1}\frac{\min(j,k)^2}{jk(j+k)}
  =\sum_{j=1}^k\left(\frac1k-\frac1{j+k}\right)
       +\sum_{j>k}\left(\frac1j-\frac1{j+k}\right)=1 .
$$
Similarly replacing $U_N-q_N$ by $U_N$ and $v_N$ by $v_N+e_{N+1}/\sqrt{N+1}$ yields $2-a$, by orthogonality of the two input vectors. Both are positive decompositions of a known energy. Summing the split times alone has therefore left the same scalar to determine.

## 11. Retaining the phase of the root sum

A stronger form of (11) sees every angular mode, with a cutoff that may grow arbitrarily fast. This is where the dynamics of the quadratic family enter the root sum itself.

Let $d=2^n$, $H>0$ fixed, $L\ge1$, $-H/L\le h\le H$ and $s=e^{h+i\theta}$. Write
$$
 \begin{aligned}
  Y_{d,L}(s)&=\sum_{\lambda\in\operatorname{spec} W_{d,L}(s)}|\lambda|^2-dB,\\
  M_n^*&=M_{\exp(1/d^2)},\qquad a_n^*=m(M_n^*),\\
  I_{n,p}&=\int_{M_n^*} F_{pd}(c)\,dm(c)/p,\qquad
  Z_{n,L}(s)=2h a_n^*-2\Re\sum_{p=1}^{\min(L,d)} I_{n,p}s^{-p}.
 \end{aligned}
$$
The claim, with a normalized angular $L^1$ norm, is
$$
 \boxed{\displaystyle
      \sum_{n\ge1}\frac1n\sup_{L,h}
             \|Y_{d,L}(s)-Z_{n,L}(s)\|_1<\infty .}                  \tag{33}
$$
A norm convergence consequence replaces $Z_{n,L}$ by the analogous expression on $M$, using the first $L$ dynamic terms as in §7. More precisely,
$$
 \lim_{N\to\infty}\frac1{H_N}
  \sum_{n=1}^N\frac1n \sup_{L,h}
  \left\|Y_{d,L}(s)-2ha+2\Re\int_M J_{n,L}(c,1/s)\,dm(c)\right\|_1=0.
                                                                         \tag{34}
$$
The auxiliary collar in (33) will avoid any assumption on the rate of $a_n^*\to a$.

### 11.1. Uniform comparison with a squared Frobenius norm

Use the diagonal similarity of §4.1 and call its squared Frobenius norm $U_{d,L}(s)$. Put $b_{-1}=1$. The conjugated matrix is a normal cyclic Laurent sum for $-1\le k\le Ld$ plus part of the last block for $Ld<k<(L+1)d$. In fact the cyclic shift sends $e_{d-1}$ to $e^{i\theta}e_0$ and the coefficient of its power $-k$ is $b_k e^{-hk/d}$. For $k>Ld$ only $((L+1)d-k)$ entries of that power occur.

The operator norm after conjugation is bounded solely in terms of $H$ and $\Psi$. To see this, the ordinary partial sums of $\sum_{k\ge0} b_k u^k$ on the circle are uniformly bounded. Its Fejér means are bounded since this analytic function is bounded on the disk. Their differences from partial sums through index $m$ are bounded by $\sum_{k=1}^m k|b_k|/(m+1)=O(1)$ by Cauchy–Schwarz and the area theorem. The monotone factors $e^{-hk/d}$ have bounded total variation on the given range, so summation by parts preserves the bound. The partial last block costs at most $e^{2H}(d\sum_{k>Ld}|b_k|^2)^{1/2}$ in Frobenius norm. Thus one disk contains all spectra.

The angular mean of $U_{d,L}$ is as in (12) with multiplicity $d$ through $k=Ld$, then $(L+1)d-k$ up to $(L+1)d-1$. The same dyadic summability estimate applies, since for $k>d$ the coefficient error is still $O_H(d)$. For the lower estimate the projection $P$ in (10) now retains $Ld+1$ coordinates. We have
$$
        P\Lambda_0^dP=PS^dP+(w^d,\ldots,w,0,\ldots)^T e_0^T
$$
on that space, and the error from $PD QD^{-1}Q S^dP$ still costs at most $C d^3$. The spectral projection of the rank-one term at $w^d$ again has norm at most $\sqrt d$. The proof of the large eigenvalue and (14) is unchanged, since only that one eigenvalue was needed. Thus
$$
 \sum_{n\ge1}\frac1n \sup_{L,h}
    \|U_{d,L}-dB-Y_{d,L}\|_1<\infty .                               \tag{35}
$$
Here the integrand before taking the norm is nonnegative, by Schur triangularization.

Replacing $a_d$ in the mean estimate by $a_n^*=a_{d^2}$ costs a summable error with weights $1/n$. In fact $a_{2^n}-a_{2^{2n}}$ is the sum of successive nonnegative decrements from $n$ to $2n-1$, and the total harmonic weight on each decrement is bounded.

### 11.2. An estimate for aliases

Let
$$
   A_{d,p}=d\sum_{k\ge-1} b_k b_{pd+k},\qquad
   E_{d,p}=\sum_{k\ge-1}\min(|k|,d)|b_k b_{pd+k}|\qquad(p\ge1).
$$
Then
$$
 \sum_{n\ge1}\|(E_{d,p})_{p\ge1}\|_{\ell^2}<\infty,\qquad
 \sum_{n\ge1}\|(A_{d,p})_{p>d}\|_{\ell^2}^2<\infty.                 \tag{36}
$$
For $1\le k<d$ use Cauchy–Schwarz in $k$ and disjointness of the shifted intervals over $p$. The cost for the first series at one $d$ is bounded by
$$
  \left(\sum_{1\le k<d}\frac{k^2}d|b_k|^2\right)^{1/2}
  \left(d\sum_{m\ge d}|b_m|^2\right)^{1/2}.
$$
Each parenthesis before the square root is summable in $n$ by the area formula. The $k=-1$ term costs at most $(\sum_{m\ge d-1}|b_m|^2)^{1/2}=O(d^{-1/2})$.

For $k\ge d$ put $x_j=(d\sum_{jd\le k<(j+1)d}|b_k|^2)^{1/2}$ for $j\ge1$, zero otherwise. This portion of $E_{d,p}$ is bounded by $\sum_j x_j x_{j+p}$. By Young's convolution inequality followed by Hölder, its $\ell^2$ cost is at most
$$
      \|x\|_{4/3}^2\le C\sum_{j\ge1}j^{3/4} x_j^2.
$$
At fixed $k$ the sum of the weights over $d\le k$ costs at most $\sum d^{1/4}k^{3/4}=O(k)$ with dyadic summation. This proves the first part. For the second, the same bound treats $k\ge d$. For $-1\le k<d$ the shifted intervals have multiplicity at most two, so the squared cost is bounded by $2B d^2\sum_{m\ge d^2}|b_m|^2$, summable by geometric summation. This proves (36).

For $1\le p\le L$ the coefficient at $e^{-ip\theta}$ of $U_{d,L}$ is
$$
   e^{-ph}\sum_{k\ge-1} \min(d,((L+1-p)d-k)_+)
                      b_k b_{pd+k} e^{-2hk/d}.
$$
Indeed only two contributions with indices differing by $pd$ can pair, with the multiplicity of the higher one. The difference from $e^{-ph}A_{d,p}$ costs at most $C_H E_{d,p}$. For $k<d$ use the mean value theorem and the loss of at most $|k|$ in multiplicity. For $k\ge d$ use the uniform upper bound for the exponential factors on the retained indices. At $p=L+1$ the only pair has $k=-1$ and multiplicity one. Its contribution is bounded by $C_HE_{d,L+1}$. There are no higher modes. Thus (36) and Parseval allow replacement by the coefficients $e^{-ph}A_{d,p}$ for $1\le p\le\min(L,d)$ and zero above, with errors summable in angular $L^2$ with weights $1/n$ by Cauchy–Schwarz.

### 11.3. Comparison with interior moments

We prove the following estimate independent of $h,L$,
$$
           \sum_{n\ge1}\frac1n
                 \|(A_{d,p}+I_{n,p})_{1\le p\le d}\|_{\ell^2}
              <\infty .                                              \tag{37}
$$
For $w$ on $|w|=\rho=\exp(1/d^2)$ Green's formula reads
$$
 I_{n,p}
  =\int\overline{\Psi(w)}\,w\Psi'(w)
               \left(\frac{w^{pd}}p+R_p(w)\right)d\omega,\qquad
        R_p(w)=\frac{F_{pd}(\Psi(w))-w^{pd}}p .
$$
The first term gives
$$
    -\sum_{k\ge-1}(d+k/p)b_k b_{pd+k}\rho^{-2k}.
$$
Changing $\rho^{-2k}$ to one in its $d$ part costs at most $C E_{d,p}$. The $k/p$ term for $k<d$ has the same bound. For $k\ge d$ it costs at most $C T_d/p$ where
$$
 T_d=\sum_{k\ge d/4} k|b_k|^2 e^{-2k/d^2}.
$$
Indeed apply Cauchy–Schwarz and use $pd\le d^2$. We have $\sum_n T_d/n<\infty$. At fixed $k$ the range $\sqrt k\le d\le4k$ has bounded harmonic weight in $n$, and on $d<\sqrt k$ the exponential gives geometric decay or better.

For the remaining term the vector $R=(R_p)_{p=1}^d$ has the following two properties.
* Its norm is bounded uniformly on $|w|>1$. On the inner boundary, (19), (20) and $P_n(c)\in K_c$ for $c\in M$ give this by the triangle inequality in $\ell^2$. Here $K_c$ is the filled Julia set. For fixed $d$, all cluster values of $\Psi$ as $|w|\downarrow1$ lie in $M$, so the maximum principle for every scalar unit projection of $R$ suffices.
* In the variable $u=1/w$ the vector starts in degree at least $d/2$. In the proof of (19) every term has order at most $(p+j)/2-dj\le (1-d)/2$ in $w$ near infinity. The exponent is integral and $d$ is even.

The vector $w\Psi' R$ therefore has powers $w^{-k}$ with $k\ge d/2-1\ge d/4$ for $d\ge4$. For analytic series on the circle $|w|=\rho$ put
$$
     \|f\|_*^2=\sum_{k\ge0}\frac{\|f_k\|^2}{k+1},
              \qquad f=\sum_{k\ge0} f_k(\rho/w)^k .
$$
This is the normalized area norm in the disk variable $\rho/w$, so multiplication by $R$ costs at most its uniform bound. For the part of $w\Psi'$ with $k\ge d/4$ the squared input norm costs $O(T_d)$. For lower frequencies, including $k=-1$, first take the ordinary circle $L^2$ norm after multiplying by $R$, then divide its square by at least $d/4$ using the support. Thus
$$
   \|w\Psi' R\|_*^2\le C(T_d+S_d),\qquad
   S_d=d^{-1}\Big(1+\sum_{1\le k< d/4}k^2|b_k|^2\Big).
$$
Pair with $\overline\Psi$ by Cauchy–Schwarz, charging only frequencies $k\ge d/4$. The total vector norm is $O(\sqrt{T_d}\sqrt{T_d+S_d})$. Since $\sum_n S_d<\infty$, this proves (37). Combining (35)–(37) proves (33).

On $M_n^*$ the vector $(F_{pd}/p)_{p\le d}$ is bounded uniformly by the maximum principle, since on the contour it is $R+(w^{pd}/p)_{p\le d}$ and $|w^{pd}|\le e$. Replacing $M_n^*$ by $M$ in (33) thus costs $O_H(a_n^*-a)$ in angular $L^2$. On $M$ use (19) and append the dynamic tail through $L$ with $L^2$ cost $O_H(\sqrt{\log(2d)/d})$ by (20). This proves (34).

### 11.4. A formula on the full cyclic grid, without averaging the levels

For $0\le h\le H$, with angular radial limits understood at $h=0$, one has
$$
 \boxed{\displaystyle
  \sup_{0\le h\le H}
   \left\|\sum_{w^d=s}|\Psi(w)|^2-dB
            -2\int_M\log|\psi_c(s)-P_n(c)|\,dm(c)\right\|_2
    \longrightarrow0 .}                                             \tag{38}
$$
In fact with $Z_{n,d}(s)$ replacing the logarithmic term including the factor two, the supremum of the error norms is summable with weights $1/n$.

To see this take the full cyclic Laurent sum. Its squared Frobenius norm after diagonal similarity is exactly the grid sum, by unitary diagonalization of the cyclic shift. Equivalently, filter the Fourier series of $|\Psi(e^{h/d}e^{it})|^2$ on the grid. The coefficient of $e^{-ip\theta}$ for $p\ge1$ is
$$
           d e^{-ph}\sum_{k\ge-1} b_k b_{pd+k} e^{-2hk/d}.
$$
Its difference from $e^{-ph}A_{d,p}$ is bounded by $C_H E_{d,p}$ as before, for all $p$. The mean has multiplicity $d$ at every index, still with the estimates of §11.1. Thus (36) and (37) apply directly in angular $L^2$, without (35). The bounds proving (37) also tend to zero without averaging, since $T_d\to0$ by the finite area energy. Together with the collar and tail comparison following (37), this proves (38).


## 12. Removing the harmonic weights for the spectral count and variation

In (2), (11) and (35) the factor $1/n$ can be removed. In particular, for **each fixed** real $h$,
$$
 \boxed{\begin{aligned}
   \sum_{n\ge1}\int_{\mathbb C}
        |N_{2^n}(c,h)-\mathbf 1_{2^nG(c)>1}|\,dm(c)&<\infty,\\
   \lim_{n\to\infty}\int_{\mathbb C}(1-N_{2^n}(c,h))\,dm(c)
    =\lim_{n\to\infty}\frac{\mathcal L_{2^n}(h+1)-\mathcal L_{2^n}(h)}2
     &=a .
 \end{aligned}}                                                     \tag{39}
$$
This also holds for every fixed $L$ in place of one. In particular for almost every $c\in M$ the spectral radius of $C_{2^n,L}(c)$ tends to zero, by using all negative integer thresholds. The full phase comparison (34) becomes ordinary convergence of the displayed supremum to zero. We give details since these improvements need stronger control in a thin exterior region.

### 12.1. An estimate for perturbations of normal matrices

Let $N$ have diagonal entries $z_i$ and no other entries. Let $E$ be any matrix in the same basis, and choose $m_i\ge\sum_j(|E_{ij}|^2+|E_{ji}|^2)$. If $c$ is away from the $z_i$ and
$$
         \sum_{|c-z_i|<R} m_i\le \eta R^2\qquad(R>0)               \tag{40}
$$
for sufficiently small absolute $\eta>0$, then $cI-N-tE$ is invertible for $0\le t\le1$.

Indeed put $r_i=|c-z_i|$. Conjugating $(cI-N)^{-1}E$ by the diagonal of $\sqrt{r_i}$ gives entries of absolute value $|E_{ij}|/\sqrt{r_i r_j}$. Group indices by $2^a\le r_i<2^{a+1}$. The squared Frobenius norm of block $(a,b)$ is bounded by $4\eta\,2^{-|a-b|}$ using row and column mass separately. The operator norm is therefore bounded by $2\sqrt\eta\sum_{j\in\mathbb Z}2^{-|j|/2}$ by convolution on the sequence of block norms. Choose $\eta$ to make this less than one. The same proof works if the distances $r_i$ are replaced in (40) by $r_i^0$ and we know $r_i\ge \lambda r_i^0$, provided the right side is replaced by $\eta\lambda^2R^2$. In that case group by $r_i^0$ and omit points with $r_i^0=0$ from consideration as possible $c$.

### 12.2. A single exceptional set for all phases and cutoffs

Fix $d\ge128$, $K\ge128$ an integer and $K-1\le y\le K+2$. Enumerate the $d$th roots of unity by $\xi_0,\ldots,\xi_{d-1}$. Put
$$
    w_i=e^{(y+\mathrm i\theta)/d}\xi_i,\qquad z_i=\Psi(w_i).
$$
Use the similarity in §11.1 at $s=e^{y+\mathrm i\theta}$, followed by the unitary change of basis diagonalizing the cyclic shift. In that basis the full Laurent sum is $N=\operatorname{diag}(z_i)$, and the finite matrix becomes $N+E$. We can choose row and column bounds $m_i$ for $E$ **independent of $y,\theta,L$** in the above range with
$$
         \sum_i m_i\le C e^{-2K} B_d',\qquad
                       B_d'=d\sum_{k>d}|b_k|^2.                      \tag{41}
$$

Before the unitary change of basis the terms missing from the finite matrix come from blocks $\ell>L$ with entries
$$
               b_k e^{-ky/d}e^{-\mathrm i\ell\theta},
                    \qquad k=\ell d+j-i,\quad 0\le i,j<d .
$$
Each coefficient occurs at most $d$ times per block. Thus the Frobenius norm of block $\ell$ and its derivatives $\partial_y,\partial_\theta,\partial_y\partial_\theta$ is at most
$$
        C(\ell+1)^2 e^{-(\ell-1)(K-1)}\sqrt{B_d'}.
$$
The unitary matrix diagonalizing the cyclic shift has columns $(d^{-1/2}(\xi_j e^{\mathrm i\theta/d})^{-i})_{i<d}$. Its angular derivative has operator norm at most one. Thus the same bounds hold up to an absolute factor after the change of basis. Sum the bounds over $\ell>L$ to get $C(L+2)^2e^{-L(K-1)}\sqrt{B_d'}$. On the fixed-size rectangle in $y,\theta$ the squared supremum of each entry is bounded by a constant times the integrated sum of squares of the entry and the three indicated derivatives. Apply the one-dimensional $H^1$ estimate first in one variable and then in the other. Sum over the entries and then over $L\ge1$. Taking the row and column sums of these squared suprema gives (41).

Let $c=\Psi(v)$ with $x=d\log|v|\in[K,K+1]$, $\delta=e^{-K/4}$ and $y=x-\delta$ or $x+\delta$. Define $w_i^0=e^{K/d}\xi_i$, $z_i^0=\Psi(w_i^0)$. Uniformly for $0\le\theta\le2\pi$,
$$
                    |c-z_i|\ge c_0\delta |c-z_i^0|                 \tag{42}
$$
for some absolute $c_0>0$. Indeed let $r=|w_i|$ and use the disk about $w_i$ of radius $r-1$. We have $r-1\ge \tfrac12 r\min(1,y/d)$ and $|w_i-w_i^0|\le 10r/d\le (r-1)/2$. By the univalent growth theorem,
$$
  |z_i-z_i^0|\le40(r/d)|\Psi'(w_i)|,\qquad
  |c-z_i|\ge \tfrac14|\Psi'(w_i)|\min(|v-w_i|,r-1).
$$
For $v$ outside the disk the latter uses the quarter theorem and injectivity. Since $|v-w_i|\ge r\delta/(2d)$, this proves (42).

Apply (40) to the fixed points $z_i^0$ with $\lambda=c_0\delta$. The excluded parameters have area at most
$$
                    C \delta^{-2}e^{-2K} B_d'= C e^{-3K/2}B_d'.       \tag{43}
$$
This follows from the disk maximal inequality for $\sum_i m_i\delta_{z_i^0}$. Explicitly, select disjoint violating disks whose fivefold dilates cover their centers, and sum their areas using the violation in each disk. We also exclude the finite set of $z_i^0$. For every other parameter of the shell, (42) and §12.1 give invertibility throughout the homotopy, for both circles and all $L$.

The full determinant $\prod_{w^d=s}(c-\Psi(w))$ is single valued on $|s|>1$, has exactly one simple zero at $\Phi(c)^d$ there and grows as $-s$ at infinity. Its winding number at $y=x-\delta$ is zero and at $y=x+\delta$ is one. Since the homotopy is periodic in phase at the determinant level, (3) gives
$$
              N_{d,L}(c,x-\delta)=1,\qquad N_{d,L}(c,x+\delta)=0     \tag{44}
$$
for the count of eigenvalues of $C_{d,L}$ above the indicated log thresholds. Periodicity follows directly in the cyclic basis before unitary diagonalization. In particular no labeling of roots around the circle is required.

### 12.3. Summing the errors

Use §11.1 with any fixed $H$ and take an integer $K_0>H+128$. Denote the mean log determinant at $h$ by $L_{d,L}(c,h)$ as in (13). For $x=dG(c)\ge K_0$ outside (43), (44) gives $L_{d,L}(c,h)\ge x-e^{-\lfloor x\rfloor/4}$, since $h\le H$. On the excluded part the lower bound $h$ suffices, for a total integrated deficit on these shells at most
$$
           C\sum_{K\ge K_0}(K+1+H)e^{-3K/2} B_d'\le C_H B_d'.
$$
The sequence $B_{2^n}'$ is summable by geometric summation at fixed Laurent index.

For $0\le x<K_0$ the deficit relative to $x+h\mathbf1_{x\le1}$ costs at most $(1+H)x$. At each fixed $c$, doubling $x$ on successive levels gives bounded sums of both $x\mathbf1_{x<K_0}$ and $e^{-\lfloor x\rfloor/4}\mathbf1_{x\ge K_0}$. Integrate over the fixed disk $\Omega$. The lower estimate for the mean now has summable errors with no weights, uniformly in $L,h$. The upper estimate in §11.1 already had this property with $a_d$. This proves the unweighted (11) and (35). For each fixed $L$ use (15) and the two secants as in §4.3. The negative part of $N_{d,L}(c,h)-\mathbf1_{x>1}$ is bounded by one on $1<x<K_0$ and the exceptional sets (43), and vanishes elsewhere by (44) and monotonicity. This proves (39). Finally the other comparison errors of §11 all tend to zero before averaging by (36), the estimates proving (37), and $a_n^*\to a$. Together with the unweighted (35) this gives the ordinary convergence in (34).

## What remains

These limits retain the unknown mean. For example the angular mean of $\log|\psi_c(s)-P_n(c)|$ is exactly $h$ for $h\ge0$, by its series. So taking that mean in (38) brings back $2ha$ and the exterior area formula. Even the exact identity for the grids at $s,-s,s^2$ simply pairs the two fibers of squaring. On the dynamical side it follows from $\psi_c(-s)=-\psi_c(s)$ and the quadratic recurrence. The next problem is to relate the nonconstant angular data to the mean by an independent quantitative condition.

[Exact rational checks](check_companion_trace.py) cover (3), (5), (17) at finite indices, (19), (22) with its linear trace, (26), (27), (31) and the phase multiplicities in §11.2. The analytic estimates are paper arguments. The missing step for a closed form is an independent evaluation of the root variation in (39) or of the positive sum in (32). The companion construction and the last summation both extend to general exterior maps. The orbit identities specific to this family enter through the dyadic Faber gap, in particular (19).
