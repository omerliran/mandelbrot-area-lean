# The sharp degree threshold at escape radius two

Informal argument, December 27, 2026. Use the [polynomial selection problem](Filter.md). Let $P_n(c)=f_c^n(0)$, $D=2^{n-1}$, and $x_i$ the $D$ points above $2e^{i\theta}$ under $P_n$. For polynomials $S(x,y)$ of degree at most $D+s-1$ in the second variable set
$$
  \delta(S)=\sup_\theta\|[S(x_i,\bar x_j)]_{ij}-I_D\|_{\rm op}.
$$
For $s=s_n\ge0$ an integer we obtain
$$
 \boxed{\quad
 s=o(D^3)\ \Longrightarrow\ \inf_S\delta(S)\to1,\qquad
 \inf_S\delta(S)\to0\ \Longleftrightarrow\ s/D^3\to\infty .
 \quad}                                                             \tag{A}
$$
The same results hold if we impose the degree bound in both variables. The lower bound comes from the square-root behavior close to $-2$. The upper bound uses the explicit Faber block in [Filter, equation (8)](Filter.md) and deformation of a contour to a smaller level joined by real segments. The cubic scale is specific to the escape radius. Even arbitrarily accurate selection still leaves a large error in the area.

## Critical values near the escape radius

There is an explicit limiting list of **all** critical moduli of the escape polynomials within $O(D^{-2})$ of 2. Put
$$
        u_j=\frac{3\pi^2 j^2}{2},\qquad
        d_j=\frac{1+2\cdot 4^{v_2(j)}}{3},\qquad
        L_j=d_j u_j\qquad(j\ge1).
$$
Here $v_2(j)$ is the exponent of two in $j$. For every fixed $A>0$ avoiding the $L_j$, eventually
$$
 \boxed{\quad
  \#\{\xi:P_n'(\xi)=0,\quad |P_n(\xi)|\ge2-A/D^2\}
                 =\#\{j\ge1:L_j<A\} .\quad}                            \tag{I}
$$
The points on the left are simple and real, and each is indexed by its matching $j$ on the right, with
$$
  \xi_{n,j}=-2+(u_j+o(1))/D^2,\qquad
  P_n(\xi_{n,j})=(-1)^j\big(2-(L_j+o(1))/D^2\big).
$$
In particular the unique nearest critical value in modulus is negative real, and
$$
              2-\max_{P_n'(\xi)=0}|P_n(\xi)|
                           \sim \frac{3\pi^2}{2D^2}.                    \tag{II}
$$
The argument below does not assume a priori that every critical point is in $M$.

### The limiting polynomial chart

Set $G_n(u)=P_n(-2+u/D^2)$. The convergence on compact subsets of the plane, including derivatives, is
$$
             G_n(u)\longrightarrow G(u)=2\cos\sqrt{2u/3}.
$$
For a direct proof use
$$
      G_{n+1}(u)=G_n(u/4)^2-2+4^{-n}u,\quad
      G_2(u)=2-\tfrac34u+\tfrac1{16}u^2 .
$$
These polynomials are uniformly bounded on $|u|\le1$. In detail, for a perturbation $c=-2+\epsilon$ with $4^{n-1}|\epsilon|\le1$, set $e_i=|P_i(c)-P_i(-2)|$. Then $e_1=|\epsilon|$ and $e_{i+1}\le4e_i+e_i^2+|\epsilon|$. The bound $e_i\le2\cdot4^{i-1}|\epsilon|$ follows by substituting the preceding bounds in
$$
     e_i\le (4^i-1)|\epsilon|/3+\sum_{l<i}4^{i-1-l} e_l^2 .
$$
After division by $4^{i-1}|\epsilon|$ the resulting upper bound is at most $4/3+4^{i-1}|\epsilon|/3$. The recursion extends local boundedness to every fixed disk. For $n\ge2$, $G_n(0)=2$ and $G_n'(0)=-2/3-1/(3D^2)$. Each Taylor coefficient of degree $j\ge2$ obeys a contraction with ratio $4^{1-j}$ and a polynomial in lower coefficients. Thus all coefficients converge. The stated entire function solves the limiting recurrence and has the resulting constant and first derivative. Local boundedness and unique Taylor limits prove the convergence.

### Localizing the part of $M$ relevant to a high level

If $c_n=-2+v_n/D^2\in M$ with $v_n\to v$ finite, then $|G(4^l v)|\le2$ for every $l\ge0$ by applying the bounded-orbit condition at $n+l$. The complex cosine formula forces $v$ real nonnegative. In particular
$$
              (c+2)/|c+2|\to1\qquad(c\in M,\ c\to-2).
$$
Indeed for each approaching sequence choose indices $n\to\infty$ with $1\le D^2|c+2|<4$ and pass to convergent subsequences.

For any $c\in M$, every orbit point is bounded by $(1+\sqrt{1+4|c|})/2$ by escape comparison. Thus $|P_n(c)|\ge2-A/D^2$ implies $2-|c|\le 3A/D^2$. The only $c\in M$ of modulus 2 is $-2$, by $|c(c+1)|\le2$. The direction just proved gives $|c+2|\sim2-|c|$ on approach. Consequently all limiting scaled coordinates of these high points of $M$ lie in $[0,3A]$ and have $|G(v)|=2$. The possibilities are $v=0$ and $v=u_j\le3A$, a finite list. The same conclusion holds when the threshold coefficient tends to $A$.

### The critical branches and the count

At zero $G'(0)\ne0$. At each $u_j$ the derivative of $G$ has a simple zero. The nearby critical point $v_{n,j}$ of $G_n$ is unique, simple and real by local convergence and conjugation. At odd $j$, $G_{n-1}(v_{n,j}/4)\to0$ while the derivative at this argument has a nonzero limit. The critical equation
$$
     0=\tfrac12 G_{n-1}(v_{n,j}/4)G'_{n-1}(v_{n,j}/4)+D^{-2}
$$
therefore gives $G_{n-1}(v_{n,j}/4)=O(D^{-2})$. Substitution gives the claimed deficit $u_j/D^2+o(D^{-2})$. At even $j$ the first factor tends to $2$ or $-2$, and $v_{n,j}/4$ differs from $v_{n-1,j/2}$ by $O(D^{-2})$, by simplicity. Their values under $G_{n-1}$ differ by $O(D^{-4})$. Squaring in the recursion and using $u_{j/2}=u_j/4$ gives $d_j=4d_{j/2}-1$, hence the stated formula.

For the count choose small disjoint disks about the finitely many scaled coordinates above. In each disk take the portion $U_j$ of the inverse of a sufficiently small fixed disk about $G(u_j)=\pm2$, using $u_0=0$. For all large $n$ these are proper maps for $G_n$ of degree one at zero and two at the other indices. Indeed choose the target disks sufficiently small by the nonvanishing boundary minimum of $|G-G(u_j)|$, then use Rouché and local convergence. Each degree-two inverse region is connected because the simple branch point lies there. The $U_j$ contain fixed neighborhoods of $u_j$ for all large $n$.

Take a regular threshold $r=2-A_n/D^2$ with $A_n\to A$, and let $\Omega=\{|P_n|<r\}$. Adjoin the $U_j$ in parameter coordinates to $\Omega$. Their union with $\Omega$ contains $M$ by localization, and every component of $\Omega$ contains a root and therefore meets $M$. Each $U_j$ meets $\Omega$, so the enlarged open set is connected. The overlap of the two target disks is a nonempty convex lens. Above it the degree-one inverse is connected. A degree-two inverse is connected if its branch value is in the lens, and has two components otherwise. Thus adjoining all these neighborhoods can merge at most $\#\{j:L_j<A\}$ pairs of components. This gives at most $1+\#\{j:L_j<A\}$ components before the adjunction.

Every sublevel component is a disk by the maximum principle at regular radius, and maps properly to the target disk. Riemann–Hurwitz makes the number of critical points outside $\Omega$, counted with multiplicity, exactly the number of components minus one. The listed real critical points already attain the upper bound. To cover a possibly nonregular radius with coefficient exactly $A$, choose the regular thresholds slightly smaller, with $A_n>A$ tending to $A$. The strict inequalities for the listed critical points persist. This proves (I)–(II).

## 1. Why the collar changes the lower bound

Use $P=P_n=f_c^n(0)$, $D=2^{n-1}$, $\rho=2^{1/D}$, $P(\chi(w))=w^D$. Let $\beta_n<0$ be the closest critical value above and put
$$
 \Delta=2+\beta_n\asymp D^{-2},\qquad \tau=\Delta/(2D)\asymp D^{-3}.
$$
The same local convergence gives a uniform holomorphic square-root chart
$$
 P(-2+u/D^2)=\beta_n+\psi_n(u)^2
$$
about the critical point on the $u$ scale. Indeed divide $G_n(u)-\beta_n$ by the square of $u-v_{n,1}$, take the nonzero analytic square root on a fixed small disk, and multiply by $u-v_{n,1}$. The charts converge locally to one with nonzero derivative at $u_1=3\pi^2/2$, so the inverses exist and are uniformly bi-Lipschitz on a fixed smaller disk about zero. Choose $w_0^D=-2$ with
$$
 \chi(w_0)=-2+D^{-2}\psi_n^{-1}(i\sqrt\Delta).
$$
Such a sheet exists since the $D$ exterior arguments give all roots above $-2$. For small $D|\lambda|$ with $\operatorname{Re}\lambda\ge0$, continue this branch by
$$
 \chi(w_0 e^\lambda)=-2+D^{-2}\psi_n^{-1}
       \left(i\sqrt{\Delta+2(e^{D\lambda}-1)}\right).
                                                                    \tag{B}
$$
Use the square root positive for real nonnegative $\lambda$. The radicand does not cross the nonpositive real axis on this small half disk.

Take $A>0$ with $DA$ sufficiently small, put $z_j=\chi(w_0e^{jA})$, $j=1,2$, and use
$$
 H(x)=\log(z_1-x)-\log(z_2-x).
$$
The poles of $H'$ are exterior. Logs exist on a neighborhood of the closed sublevel, for instance by using a slightly larger simply connected sublevel below both exterior points. The argument of [Filter](Filter.md) §4 gives the positive Laurent coefficients
$$
 h_k=-w_0^{-k}(e^{-kA}-e^{-2kA})/k\qquad(k>0),
$$
hence $E_H^+\lesssim1/A$ and $B_H^+\lesssim1$ by the geometric series and splitting at $1/A$. By [Filter](Filter.md) (6),
$$
 (1-\delta^2)E_H\lesssim 1/A+s .                                 \tag{C}
$$

For $s=o(D^3)$ choose $A=c/(D+s)$ with a small fixed $c$. Then $A/\tau\to\infty$. For $w=w_0e^{i\theta}$, $|\theta|\le A$, (B) gives
$$
 |z_1-z_2|\asymp D^{-2}\sqrt{DA},\qquad
 |z_j-\chi(w)|\lesssim D^{-2}\sqrt{DA},\qquad
 |w\chi'(w)|\gtrsim \frac{D^{-1}}{\sqrt{D(\tau+|\theta|)}} .
$$
The first bound follows by subtracting the two positive real square roots in (B), and the last by differentiation. Thus $|w(H\circ\chi)'(w)|^2\gtrsim1/[A(\tau+|\theta|)]$. Integration gives
$$
 E_H\gtrsim A^{-1}\log(1+A/\tau),\qquad
 1-\delta^2\lesssim 1/\log(1+A/\tau).
$$
The zero polynomial finishes the first claim.

## 2. A bounded multiple of $D^3$ cannot give vanishing error

Suppose $s\tau\le C$ and $\delta\to0$ on a subsequence. Use $A=\tau$ in the same test. Write
$$
 F_n(x)=\frac d{dx}H\big(\chi(w_0e^{i\tau x})\big),\qquad x\in\mathbb R.
$$
The scaled chart (B) gives locally uniform convergence on the real line to
$$
 F(x)=\frac d{dx}\log\frac{\sqrt2-\sqrt{1+i x}}{\sqrt3-\sqrt{1+i x}} .
$$
Indeed divide all differences by the common factor $iD^{-2}(\psi_n^{-1})'(0)\sqrt\Delta$ and use $2D\tau=\Delta$. Derivatives converge by the same explicit chart locally in complex neighborhoods of the real line.

The periodic $F_n$ has Fourier coefficients $d_l=i\tau l h_l w_0^l$ at frequencies $\tau l$. By (C) and [Filter](Filter.md) (3),
$$
 \sum_l |d_l|^2=O(\tau),\qquad
 \sum_{l\le-s}|d_l|^2\le \delta^2\tau^2 E_H=o(\tau).
$$
Its integral of $|F_n|^2$ over a whole period $2\pi/\tau$ is bounded. In particular the local convergence implies convergence against Schwartz functions, by uniform bounds on all unit intervals. Test against a Schwartz function whose Fourier transform has compact support in $(-\infty,-C)$. Using the conjugate in the test pairing, only $l\le-s$ contribute. Cauchy–Schwarz and the $O(1/\tau)$ grid bound for the sum of squares of the test coefficients give zero in the limit. Thus $\widehat F$ is supported in $[-C,\infty)$, with Fourier convention $e^{-i\xi x}$.

But $F,F'\in L^2(\mathbb R)$ by the formula, so $\widehat F\in L^1$. The inverse integral over $[-C,\infty)$ would give a holomorphic extension to the entire upper half plane, continuous down to the real line. It agrees with the formula near the real line by reflection of the zero difference. Continuing up the positive imaginary segment contradicts the nonzero inverse square-root singularity of the formula at $x=i$. This proves necessity in the second claim of (A).

The direct upper bound follows from [Filter](Filter.md) (9) at $\rho_0=(2-D^{-2})^{1/D}$, with $\log(\rho/\rho_0)\asymp D^{-3}$. Taking $s=C D^3\log D$ gives any prescribed inverse power of $D$ for the two errors when $C$ is sufficiently large. The block coefficients at 2 are algebraic, with rational approximants at any required accuracy by continuity on the compact circle for each fixed $D$.

## 3. Matching upper bound without a logarithmic loss

In fact $\lambda=s/D^3\to\infty$ **suffices** at 2. The Faber block of [Filter](Filter.md) (8) works. The previous $D^3\log D$ upper bound loses a logarithm by applying a global coefficient estimate at the distance of the single closest branch. The proof below isolates the few branches in the narrow collar.

### 3.1 A slightly growing cosine chart

Use $G_n(u)=P_n(-2+u/D^2)$ and $G(u)=2\cos\sqrt{2u/3}$ as above. For every fixed $C$,
$$
       \sup_{|u|\le C\log D}|G_n(u)-G(u)|=o(1).                      \tag{D}
$$
Here are quantitative details. Write $T_n=G_n-G$ and $a_n=T_n'(0)=O(4^{-n})$. On a small fixed disk $|u|\le r_b$ let $M_n=\sup|(T_n(u)-a_nu)/u^2|$. The recursion gives
$$
 M_{n+1}\le (4+C_0 r_b)M_n/16+C_0 |a_n|.
$$
Indeed $G_n(u/4)+G(u/4)=4+O(|u|)$ by uniform local boundedness, and the linear term cancels. Choose the first multiplier at most $1/3$. Thus $\sup_{|u|\le r_b}|T_n|=O(3^{-n})$. Now start at index $n-m$ with $m$ minimal such that $4^m r_b\ge C\log D$. In each step quadruple the radius. While the previous error is at most 1, the next is at most the previous one times $1+4\exp(C_1\sqrt{4^i r_b})$ at step $i$, plus $O(4^{-(n-m)}4^m r_b)$ from the inhomogeneous term. The product of the multipliers is $\exp(O(m+\sqrt{\log D}))=D^{o(1)}$. The bounds at all steps are therefore $o(1)$, justifying the condition by induction.

Write $g_n(\zeta)=G_n(3\zeta^2/2)$. This converges to $2\cos\zeta$ with derivatives uniformly for $|\zeta|\le C\sqrt{\log D}$ by (D) with enlarged constants. For $1\le j\le C'\sqrt{\log D}$ we have pairwise disjoint uniform local charts on fixed-radius disks at $\pi j$, in which
$$
 x=X_j(v)=-2+\frac{3}{2D^2}(\psi_j^{-1}(v))^2,\qquad
 (-1)^j P(x)=2-\Delta_j-v^2 .
$$
Here $\psi_j$ is real on the real axis, sending the unique real critical point in $\zeta$ to zero. Its inverse is uniformly bi-Lipschitz on $|v|<v_0$ for fixed small $v_0$. This follows by factoring at the simple critical point as in (B), now with translates of the same limiting cosine chart. In particular
$$
 |X_j(v)-X_j(v')|\asymp (j/D^2)|v-v'|,\qquad
 \Delta_j\gtrsim j^2/D^2.                                          \tag{E}
$$
The first follows by factoring the difference of squares. For the second, $X_j(0)$ is in the real interval $[-2,1/4]\subset M$ and $2-|X_j(0)|\asymp j^2/D^2$. The same escape estimate gives $2-|X_j(0)|\le3(2-|P(X_j(0))|)$.

### 3.2 Connecting the smaller level by real segments

Choose $a$ in $[\log D/D^2,2\log D/D^2]$ with $2-a$ regular. Put $\Omega'=\{|P|<2-a\}$. Only the charts of 3.1 and a single univalent chart at $u=0$ are needed to cover $M\setminus\Omega'$. Indeed $2-|c|\le3a$ there, so the real approach direction of $M$ at $-2$ gives $|c+2|=O(\log D/D^2)$. With $3\zeta^2/2=D^2(c+2)$ and $\operatorname{Re}\zeta\ge0$, we have $|\zeta|=O(\sqrt{\log D})$. For every fixed $l\ge0$ the bounded orbit and (D) applied at $n+l$ give
$$
    |\cos(2^l\zeta)|\le1+o(1)
$$
uniformly on this set. Taking $l$ arbitrarily large after the limsup shows $\operatorname{Im}\zeta=o(1)$ by the hyperbolic sine bound. Also $|\cos\zeta|\ge1-o(1)$, so $\operatorname{dist}(\zeta,\pi\mathbb Z)=o(1)$. Take $C'$ above sufficiently large.

Repeat the connectivity argument above with inverse neighborhoods of fixed small disks at $\pm2$ in these charts. They contain the indicated parts of $M$ by uniformity. For clarity the neighborhoods can be taken as the entire preimages in these charts of $|P-(-1)^j2|<d$ for fixed $d\ll v_0^2$, using $\Delta_j=o(1)$ uniformly. Each intersects $\Omega'$ and all together with $\Omega'$ form a connected open set. Each overlap with $\Omega'$ is connected unless the chart has $\Delta_j<a$. In that case the two components of the inverse lens are attached to the two ends of the real segment
$$
 L_j=\{X_j(v): -\sqrt{a-\Delta_j}\le v\le\sqrt{a-\Delta_j}\}.
$$
Indeed just beyond each endpoint on the real line in $v$ one lies in the overlap, on distinct inverse sheets of the convex lens. The neighborhoods are pairwise disjoint. Consequently
$$
       K=\overline{\Omega'}\ \cup\ \bigcup_{\Delta_j<a} L_j
$$
is connected. This follows by replacing the connecting edges between components of $\Omega'$ supplied by the inverse neighborhoods by the corresponding segments. The univalent chart at $u=0$ contributes no edge.

### 3.3 Deforming the Faber integral

Since $K$ is connected and contains every zero of $P$, the branch $\Phi=P^{1/D}$ normalized at infinity exists on the exterior of $K$. A loop there has the same winding number about every zero. Every evaluation root $x_i$ of $P(x_i)=2e^{i\theta}$ lies in this exterior by the maximum principle, since $|P|<2$ throughout $K$. We have $\Phi(x_i)=w_i$ by continuation from infinity. Cauchy's formula at a large circle for the polynomial part $F_k$ gives
$$
 F_k(x_i)-w_i^k
    =\frac1{2\pi i}\int_{\partial K}\frac{\Phi(z)^k}{z-x_i}\,dz ,
$$
using the exterior boundary and both banks of the segments. This follows by shrinking the contour in the exterior. For each fixed $D$ the level is regular and the segments meet it transversely, so small end arcs contribute zero in the limit. We bound the integrals in absolute value after division by $\rho^k$, for $s\le k<s+D$.

On the level $|P|=2-a$ the weight is at most $\exp(-ka/(2D))$. The total length is $O(D)$ since every vertical or horizontal line intersects the degree $2D$ real level at most $2D$ times, and the level stays in a fixed disk. The distance from $x_i$ is at least $a6^{-n}$ up to a constant. Indeed all iterates through $n$ at $x_i$ are bounded by 2, and changing its parameter by $h$ of size at most $6^{-n}$ changes the $n$th iterate by at most $6^n |h|$, by elementary induction. Hence the Euclidean norm over all rows of the level contribution is at most $\operatorname{poly}(D)e^{-\lambda\log D/2}=o(1)$.

On $L_j$ the weight is at most $\exp(-k(\Delta_j+v^2)/(2D))$. At most two roots $x_i$ lie in $X_j(\{|v|<v_0\})$. If $x_i=X_j(v_i)$ is one of them then for real $v$ on the segment
$$
 |v_i-v|(|v_i-v|+2|v|)\ge |v_i^2-v^2|\ge\Delta_j+v^2 .
$$
Here $|2-\Delta_j-v_i^2|=2$. Thus (E) gives $|dz|/|z-x_i|\lesssim |dv|/\sqrt{\Delta_j+v^2}$. For any other row we have $|dz|/|z-x_i|\lesssim |dv|$ by (E) and the uniform gap to the chart boundary. Integrating the Gaussian and using $\Delta_j\gtrsim j^2/D^2$, the row-vector norm of this segment's contribution is bounded by
$$
 C\left(\frac{1}{j\sqrt\lambda}
           +\frac{1}{\sqrt{D\lambda}}\right)e^{-c\lambda j^2}.
$$
Indeed the Gaussian width is at most $C/(D\sqrt\lambda)$, with the two near rows costing $O(D/j)$ extra and all other rows together $O(\sqrt D)$ extra. Summing over $j$ gives $o(1)$ uniformly in $k$ and $\theta$.

Thus before the $D^{-1/2}$ factor the error in each column has Euclidean norm $o(1)$. With this factor the Frobenius norm is $o(1)$, hence the Gram matrix error is $o(1)$. Together with the lower bounds, existence of vanishing-error filters at 2 is equivalent to $s/D^3\to\infty$. The scalar truncation error above $a_n(2)$ also vanishes, directly by the positive tail and the area theorem at $\rho_0=(2-D^{-2})^{1/D}$, which bound it by $\rho_0^2(\rho_0/\rho)^{2s}$. No factor from the growing derivative energy is needed for this last assertion.


## 4. Why the accuracy does not transfer to the limit

The [exact trace identity](Filter.md) gives a normalized area prefix with coefficients of the finite inverse $\chi$. Its excess over $a=|M|/\pi$ equals the nonnegative finite-level coefficient tail plus $a_n(r)-a$, where $\pi a_n(r)$ is the area of $\{|P_n|\le r\}$. For the latter there is even a lower bound $c n^{-5}$ **for every $r\ge2$**. Take $x$ between $b/(2n^2)$ and $b/n^2$ for a sufficiently small fixed $b$, and vary $1/4+x$ by $|z|\le d x^{3/2}$ as in the [real cusp proof](MarkedStability.md#a-real-cusp-supplies-a-lower-bound). The number of steps just through the central interval is at least $c x^{-1/2}>2n$. Hence $P_n(1/4+x)\le1/2+\sqrt x$. The perturbation bound there is $|P_n(1/4+x+z)-P_n(1/4+x)|\le C d p_n$, where $p_n=(P_n(1/4+x)-1/2)^2+x$ is bounded. For $d$ small these perturbed parameters lie in the radius 2 sublevel, yet by the later escape estimate they all escape. The vertical diameters have area bounded below by a constant times $n^{-5}$. The formula for the trace therefore still requires an independent summation argument.
