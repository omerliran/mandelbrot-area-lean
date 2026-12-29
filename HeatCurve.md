# Complex heat collisions and their angular distribution

Informal argument, 28 December 2026. Let $Q(X)=\prod_{j=1}^d(X-a_j)$ be monic of degree $d\ge1$ with distinct nonzero complex roots. Attach $N$ zeros and form the polynomial
$$
 h_k(X,t)=\exp(-t\partial_X^2/(2N))X^k,\qquad
 F_N(X,t)=\exp(-t\partial_X^2/(2N))(X^NQ(X)).
$$
Use the usual discriminants in $X$. Count all complex times with multiplicity. Put
$$
 K_N(t)=\frac{\mathrm{Disc}\, F_N}{\mathrm{Disc}\,h_N}
         \frac{N^{Nd+\binom d2}}{\prod_{j=N+1}^{N+d}j^j}.
$$
Then $K_N$ is a monic polynomial of degree $Nd+\binom d2$ whose roots are precisely the nonzero collision times.

The whole limiting measure of those times is explicit. With $\sigma$ uniform probability on the unit circle,
$$
 \boxed{\displaystyle
 \frac1N\sum_{K_N(\tau)=0}\delta_\tau
   \longrightarrow\sum_{j=1}^d
     \int_{\mathbb T}\delta_{a_j^2\zeta}\,(1-\Re\zeta)\,d\sigma(\zeta).
 }                                                        \tag{1}
$$
Weak convergence includes every continuous moment on the common bounded support. In particular the term with $a_j$ has first complex moment $-a_j^2/2$ and first absolute moment $|a_j|^2$. The limit has no atoms, even for real $Q$. A complementary count of real transitions can retain information that has zero mass in (1).

For $J(Q)=\sum_j |a_j|^2$ it follows at once that
$$
  J(Q)=\lim_{N\to\infty}\frac1N\sum_\tau|\tau|
      =\lim_{N\to\infty}\frac{\pi}{2N}\sum_\tau
                             |\Im(e^{i\alpha}\tau)|        \tag{2}
$$
for **every** angle $\alpha$, uniformly in it. Indeed the absolute sine is invariant under a half turn and has mean $2/\pi$. The angular correction is odd under the same turn. Uniformity follows from the common support and equicontinuity. This makes it possible to use an entire real line integral of a discriminant instead of sorting times. The evaluation of that integral for the Mandelbrot comparison is still open.

## 1. A reduced determinant

The monic Hermite recurrence and derivative are
$$
 h_{k+1}=Xh_k-\frac{kt}{N}h_{k-1},\qquad h'_k=k h_{k-1}.
$$
They give $\mathrm{Disc}\,h_k=(t/N)^{\binom k2}\prod_{j=1}^k j^j$ by the ordinary resultant recursion. At infinity in time, scaling $X=\sqrt{t}\,x$ gives $h_{N+d}(x,1)$ as the leading polynomial in $F_N$. At zero time, $N$ roots at the origin have distinct leading terms on the $\sqrt t$ scale, the roots of $h_N(x,1)$. Indeed in that scaling the leading polynomial is $Q(0)h_N(x,1)$. The other roots are simple there. This proves the assertions about $K_N$ before (1).

Use the recurrence to write
$$
 F_N=A h_N+B h_{N+1},\qquad
 C=A^2+XAB+t(1+1/N)B^2+\frac{t}{N}(BA'-AB').
$$
Here and below prime means the $X$ derivative. The polynomial $B$ is monic of degree $d-1$, and $A$ has degree at most $\max(0,d-2)$. Then
$$
 BF'_N=\frac Nt C h_N + (B'-\tfrac Nt A) F_N .              \tag{3}
$$
In fact $\deg C=d$ with leading coefficient $Q(0)$ for every $t$. To see this, take row vectors $v_j$ for $h_{N+j}$ in the basis $(h_N,h_{N+1})$, with the recurrence also giving $v_{-1}=(X,-1)/t$ for $t\ne0$. For $i<j$ with $i\ge-1$, the determinant of $v_i,v_j$ has degree at most $j-i-1$ since consecutive determinants are constant in $X$ and higher separations follow the same recurrence. For $Q=\sum q_j X^j$, use the two rows
$$
  \sum_{j=0}^d (N+j) q_j v_{j-1},\qquad
  \sum_{k=0}^d q_k v_k
$$
for $F'_N,F_N$. Their determinant times $t/N$ is $C$. This can also be verified directly by differentiating the recurrence for the rows with $h_N'=N(Xh_N-h_{N+1})/t$ and $h'_{N+1}=(N+1)h_N$. Only $j=0,k=d$ contributes in degree $d$, since $\det(v_{-1},v_d)$ has leading coefficient $1/t$. Continuity handles $t=0$.

The reduced determinant formula is
$$
 \frac{\mathrm{Disc}\, F_N}{\mathrm{Disc}\, h_N}
   =(-1)^{\binom d2}\left(\frac Nt\right)^d
        \frac{\mathrm{Res}(F_N,C)}{\mathrm{Res}(B,A)} .       \tag{4}
$$
Indeed, multiply (3) at the roots of $F_N$. For $M_0=N+d$ the quotient of resultants that occurs is
$$
 \frac{\mathrm{Res}(F_N,h_N)}{\mathrm{Res}(F_N,B)}
 =(-1)^{M_0N}\frac{\mathrm{Res}(h_N,h_{N+1})}{\mathrm{Res}(B,A)} .
$$
To check it, the factor $\mathrm{Res}(h_N,B)$ from reducing $F_N$ modulo $h_N$ cancels the corresponding factor from reducing $F_N$ modulo $B$. At $h_N=0$ we have $h_{N+1}=-(t/N)h'_N$, giving (4). These are polynomial identities after clearing denominators. One may work first at generic coefficients and nonzero $t$. The denominator $\mathrm{Res}(B,A)$ is nonzero at $t=0$ since $A=Q(0)$ there.

## 2. Evaluating the reduced determinant

Keep $Q$ fixed. The rows $v_j$ for $0\le j\le d$ converge coefficientwise in $X,t$. Denote the limits of $A,B$ by $A_0,B_0$. At $X=w+t/w$ the limiting recurrence gives
$$
  A_0+wB_0=Q(w),\qquad
  C\longrightarrow Q(w)Q(t/w)
  =Q(0)\prod_j(X-a_j-t/a_j).                                \tag{5}
$$
Away from $t=0$, the circles $|t|=|a_j|^2$ and the products $t=a_i a_j$, all roots of $C$ tend to distinct points $x_j=a_j+t/a_j$ off the segment $\sqrt t[-2,2]$, locally uniformly in $t$. At each such point $B_0$ is nonzero since exactly one of $Q(w),Q(t/w)$ is zero. Also $\mathrm{Res}(B_0,A_0)\ne0$ since common roots would be zeros of the product in (5).

On the complement of the segment take $w$ such that $|w|>\sqrt{|t|}$ and $X=w+t/w$. Then locally uniformly
$$
  \frac{h_{N+1}}{h_N}\longrightarrow w,\qquad
  \frac1N\log|h_N(X,t)|\longrightarrow
                \log|w|+\Re\frac{t}{2w^2}.                     \tag{6}
$$
Indeed $h_N$ has its zeros in the segment by the tridiagonal matrix with neighbors $\sqrt{jt/N}$, $1\le j<N$. Thus $g_N=h_N'/(Nh_N)$ is a normal family off the segment. The Hermite equation gives $t(g_N^2+g_N'/N)-Xg_N+1=0$. Every limit solves the quadratic and equals $1/w$ near infinity, hence throughout. The recurrence gives $h_{N+1}/h_N=X-tg_N$. Integrate $g_N$ and take real parts, fixing the constant at infinity by monicity and the support bound. This gives (6), locally uniformly in nonzero $t$ by scaling.

Write $x_{N,j}$ for the roots of $C$, and $G_N=F_N/h_N$. Near $x_j$ we have $G_N\to Q(w)$ with convergence of the $X$ derivative. If $|t|>|a_j|^2$ then $w(x_j)=t/a_j$, so $G_N(x_{N,j})$ has nonzero limit. If $|t|<|a_j|^2$ then $w(x_j)=a_j$ and $G'_N(x_{N,j})$ has nonzero limit. At $x_{N,j}$, (3) gives
$$
 BG_N'=(B'-NA/t-NBg_N)G_N,\qquad
 \frac1N(B'-NA/t-NBg_N)\longrightarrow
             B_0(x_j)\left(\frac{a_j}{t}-\frac1{a_j}\right)\ne0.
$$
Here the limit is for the second case. Thus even then $N^{-1}\log |G_N(x_{N,j})|\to0$, since the magnitude of $G_N$ is comparable to $1/N$. All estimates are locally uniform outside the exceptions above.

The collision times lie in a common bounded disk. To check infinity directly, $C(tu,t)/t^d$ is polynomial in $u,1/t,1/N$. Indeed for $0\le i<j$ the determinant of $v_i,v_j$ is a constant in $X,t$ times $t^i$ times a polynomial of total degree at most $j-i-1$ in $X,t$, by consecutive determinants and the recurrence. For $i=-1$ use $t^{-1}$ times a polynomial of total degree at most $j$. The rows in §1 now give the claim, including the reversed order. At $1/t=1/N=0$, (5) gives $Q(0)\prod_j(u-1/a_j)$. Hence all roots of $C$ have $|X|$ comparable to $|t|$ for large $N$ and large $|t|$. There $h_N\ne0$, $g_N=O(1/|t|)$ by the segment bound, and the recurrence gives $F_N/(X^d h_N)\to1$ uniformly as $|t|\to\infty$. Any collision forces $C=0$ by the two rows since $h_N$ and $h_{N+1}$ have no common root. This excludes large times. The finitely many smaller $N$ cause no problem.

## 3. Identification of the law

The monic normalizing factor for $K_N$ has logarithm $O_d(\log N)$ by expanding $\log(N+j)$. Also
$$
  |\mathrm{Res}(F_N,C)|=|Q(0)|^{N+d}\prod_j|F_N(x_{N,j},t)|.
$$
Consequently outside the exceptional sets above, (4) and (6) give
$$
 \frac1N\log |K_N(t)|\longrightarrow \sum_j
 \begin{cases}
   \log |a_j|^2+\tfrac12\Re(t/a_j^2),& |t|<|a_j|^2,\\
   \log |t|+\tfrac12\Re(a_j^2/t),& |t|>|a_j|^2 .
 \end{cases}                                                 \tag{7}
$$
This is the logarithmic potential of the right hand side of (1), by the constant and first angular coefficients of the logarithm. The convergence holds in local $L^1$. Indeed (7) holds almost everywhere, and uniform local $L^2$ boundedness follows from monicity, bounded total normalized mass, common compact support and the local square integrability of $\log |t|$. Taking distributional Laplacians proves (1).

## 4. Exactly what the directional integral computes

Denote the limiting potential (7) by $V_Q(t)$. If $t=r e^{i\theta}$, its angular form is
$$
 V_Q(t)= 2\int_0^{2\pi} \big(1-\cos(2\phi-\theta)\big)
                 \log |Q(\sqrt r\,e^{i\phi})|\,\frac{d\phi}{2\pi}.   \tag{8}
$$
This follows from the constant and second Fourier coefficients of log distance, with equality at a root radius by continuity. In particular $V_Q(t)+V_Q(-t)=2\sum_j\log\max(r,|a_j|^2)$.

For the Mandelbrot comparison, let $P_0=X$, $P_{m+1}=P_m^2+X$, $D=2^m$ and $Q_j=P_m+jD^2$ for $j=1,2$. For all large $m$ these have simple roots as in [the shifted comparison](RotatedRoot.md). With $K_{N,j}$ the two monic polynomials in time, for every angle $\alpha$ one gets
$$
 \boxed{\displaystyle
 \frac{|M|}{\pi}=\lim_m\lim_N\frac1{4N\log 2}
   \int_{\mathbb R} \log
     \left|\frac{K_{N,2}(e^{i\alpha}x)}
                 {K_{N,1}(e^{i\alpha}x)}\right|\,dx .}              \tag{9}
$$
In fact the symmetric integral of $\log |(x-u)/(x-v)|$ equals $\pi(|\Im u|-|\Im v|)$, by translation and the elementary Poisson integral. The integrand in (9) is integrable at infinity because the two sums of times agree. This last fact follows by expanding the discriminant at infinity. The coefficient one below the leading term depends only on the top two coefficients below the leading term of the input, by scaling $X=\sqrt{t}\,x$. Alternatively take the symmetric integral throughout. Formula (2) gives the inner limit as $(J(Q_2)-J(Q_1))/(2\log 2)$, and the standard exterior grid then gives (9).

There is no loss on using the pointwise potential limit instead. For fixed $m$ the convergence to the difference of (7) holds in $L^1$ on the line. On bounded intervals use the locally uniform bound for the $L^2$ norms of the logarithms of distance on a line, as in §3. Off a common disk the difference has a uniform integrable tail by the equal sums of times. Taking the opposite rays together in (8) gives the original circular log mean. Thus the full complex collision law removes the sorting of the real times but this particular way of integrating it still needs the unknown radial integral.
