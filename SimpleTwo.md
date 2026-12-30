# A simple zero at two on every attracting component

Informal mathematics, December 30, 2026. Write $f=f_c$, $f_c(z)=z^2+c$, $x_j=f_c^j(0)$, and let $dm=dA/\pi$. For an initial point $z$ write
$$
   X_j=f_c^j(z),\quad A_j=\prod_{0\le i<j} X_i,\quad
   S_z(t,c)=\sum_{j\ge0}\frac{(t/2)^j}{A_j},\qquad
   S(t,c)=S_c(t,c).
$$
Here $z=c$ in the last function means the critical **value**. We use only the power series near $t=0$ and its meromorphic continuation in $t$. No analytic continuation across the boundary of the Mandelbrot set is assumed. This is the [Ruelle zeta series](CenterResidues.md#the-periodic-orbit-interpretation) for the quadratic family. For the behavior at the unit circle see [OrbitPhase](OrbitPhase.md). The subscript on $S_z$ denotes the starting point, never a derivative.

**Theorem.** On each attracting component of the quadratic family, apart from a countable exceptional set, $S(\cdot,c)$ has a **simple** zero at $t=2$. At every escaping parameter $S(\cdot,c)$ is entire and does not vanish at two. In particular, with the [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean), for almost every parameter
$$
 \boxed{\displaystyle
         \underset{t=2}{\operatorname{Res}}\,
                    \frac{\partial_t S(t,c)}{S(t,c)}
                         =\mathbf1_M(c).}                          \tag{1}
$$
The simplicity statement is about the generic parameter of **each** component. We do not assume the corresponding finite polynomial at its center has a simple zero at two. The arithmetic proof below uses all nearby parameters at once. The criterion also has a finite test using only the polynomial recurrence in characteristic two.

## 1. The remaining factor

Put
$$
       G_z(y,c)=\sum_{j\ge0}\frac{y^j X_j}{A_j}.
$$
By $X_j-c=X_{j-1}^2$ for $j>0$,
$$
       c S_z(2y,c)=(1-y)G_z(y,c)+c-z .                              \tag{2}
$$
For an escaping parameter the series with $z=c$ defining $S$ is entire by growth of the orbit. At $t=2$ its partial sum through $j=m$ is $X_m/(c A_m)$, nonzero with ratio of successive terms $1+c/X_m^2$. These ratios differ from one by an absolutely summable sequence, proving nonvanishing.

On an attracting component of period $d$, write the multiplier as $\lambda$. Away from its center, let $a_r=\lim_{k\to\infty}x_{kd+r}$, extended periodically in $r$. The existence and uniqueness of a center on each such component and the multiplier chart are used as in [SmallTarget](SmallTarget.md). No noncentral critical orbit hits zero. Also $a_r\ne0$. At a starting mark $z$ near $c$, or near one of the $a_r$, the two power series admit meromorphic continuation in time, holomorphic in the parameters locally away from the possible polar graphs
$$
                 (2y)^d=\lambda^{1-k},\qquad k\ge0.                \tag{3}
$$
To see this, take one phase of the orbit after a finite prefix and linearize $f^d$ at its fixed point in this phase. For a small common disk in the linearizing coordinate let $\psi$ denote the inverse, $w$ the coordinate of the mark after the prefix, and $\psi_j=f^j\circ\psi$ for $0\le j<d$. Their derivatives at zero are nonzero. The marks after another $ld+j$ steps are $\psi_j(\lambda^l w)$ and the corresponding spatial derivatives include the factors $\lambda^l\psi'_j(\lambda^l w)$. The omitted factor is independent of $l,j$ and invertible. The local linearizing function can be obtained by taking the locally uniform limit of the iterates centered at the attracting point and divided by $\lambda^l$, on a neighborhood where the contraction factor is less than $\sqrt{|\lambda|}$. The resulting geometric error gives holomorphic dependence locally. Taylor expansion of $1/\psi'_j$ or $\psi_j/\psi'_j$ and geometric summation in $l$ give (3). On any fixed bounded time disk only finitely many Taylor terms need be subtracted to make the rest converge normally.

In particular $G_z(1,c)$ is meromorphic in $c$ away from the center and regular except possibly at a countable discrete list accumulating only at the rim. For small nonzero $|\lambda|$ there is no resonance at $y=1$. Write $g(z)=G_z(1,c)$ on the indicated starting germs, with dependence on $c$ understood. By recurrence of the series and continuation,
$$
       g(f(z))=z g(z)-z^2 .                                         \tag{4}
$$
It is enough to prove that the analytic function $g(c)$ on a punctured neighborhood of each center is not identically zero. Indeed (2) then gives $\partial_t S(2,c)=-g(c)/(2c)$, where the derivative is in the time variable. Meromorphic dependence and connectedness give the claim on the entire punctured component up to a discrete set there.

## 2. Integral series at a center

Let $b$ be any center of exact period $d$, including $b=0$. It is an algebraic integer. Fix a prime above two of $\mathbb Q(b)$ and let $\mathcal O$ be the local ring of integers there. Every $x_j$ for $1\le j<d$ is a unit at $b$ in this ring. Indeed the monic polynomials $x_e$ for $e\mid d$ divide $x_d$ and $x_d'\equiv1$ modulo two. The exact-period factors formed by separating the roots according to first return have integer coefficients by monicity and Galois invariance. A shorter first return on reducing $b$ would therefore give a repeated root of the reduction of $x_d$.

Take $u=a_d$, the point of the attracting cycle near zero. From $f_c^d(u)=u$, the derivative in $c$ of the left side at $(b,0)$ is $x_d'(b)$, a unit in $\mathcal O$. The derivative in $u$ of the left side vanishes there. Hence $c=c(u)$ is an analytic local coordinate change with coefficients in $\mathcal O$ by the implicit series recursion, as are all $a_r=f_c^r(u)$. Put
$$
 A=\prod_{r=1}^d a_r,\qquad \lambda=2^d A .
$$
Thus $A/u$ is an invertible series in $\mathcal O[[u]]$.

For each phase $r$ there is a convergent germ
$$
      h_r(u,v)=g(a_r+u v)\in\mathcal O[[u,v]].                       \tag{5}
$$
At first the right side only refers to nonzero small $u$ and a neighborhood of $v=0$. For a proof set
$$
 F(z)=f^d(z),\quad
 P(z)=\prod_{i=0}^{d-1} f^i(z),\quad
 Q(z)=\sum_{j=0}^{d-1} (f^j(z))^2\prod_{j<i<d} f^i(z).
$$
The $d$ steps of (4) give
$$
 h_r(u,w)=P(a_r+u v)h_r(u,v)-Q(a_r+u v),\qquad
       w=\frac{F(a_r+u v)-a_r}{u}\in u v\mathcal O[[u,v]].           \tag{6}
$$
For $h_r=\sum h_{r,k}(u)v^k$, the constant coefficient is $Q(a_r)/(A-1)$. In degree $k\ge1$ the divisor is $A-\lambda^k$, which is $u$ times a unit in $\mathcal O[[u]]$. Every term on the other side, involving only earlier coefficients, is divisible by $u$ by (6). This proves integrality by induction.

Here are details of analytic convergence. On a small common complex $u$ disk and for all $k\ge1$, $|(A-\lambda^k)/u|$ is bounded below by a positive constant, using $A/u\ne0$ and $\lambda^k/A=2^d\lambda^{k-1}$. The polynomials $(P(a_r+u v)-A)/u$ and $(Q(a_r+u v)-Q(a_r))/u$ are uniformly bounded on $|v|\le1$. The same holds for $w^j/u$ simultaneously for $j\ge1$ by shrinking the $u$ disk and using $w=O(u)$ there. Cauchy's estimate and (6) therefore bound $|h_{r,k}|$ by $C(1+\sum_{i<k}|h_{r,i}|)$ on that disk. The resulting series converges locally and agrees by uniqueness with the germ from §1. On shrinking the common $v$ disk, the phase disks $a_r+u v$ omit zero and $f^d$ maps each strictly inside itself. All their intermediate images also omit zero by choosing the radius sufficiently small, since the only cycle mark near zero is $u$. The continuation argument for (3) applies locally throughout each disk by a finite prefix into a linearization neighborhood. Thus the germs agree throughout these disks, in particular at $x_1=c=a_1-u^2$. Alternatively (4) propagates equality back from the smaller germs since the intermediate factors are nonzero.

Now suppose $g(c)$ vanishes identically. Put
$$
       p_1(c)=0,\qquad p_{n+1}=x_n p_n-x_n^2 .
$$
For every $n\ge1$, $x_n-a_n\in u^2\mathcal O[[u]]$. Hence (4) and (5) give identities of integral series
$$
          h_n\left(u,\frac{x_n-a_n}{u}\right)=p_n(c(u)),            \tag{7}
$$
with phases interpreted modulo $d$.

## 3. Frobenius forces incompatible coefficients

Reduce (7) in the residue field and extend constants to its algebraic closure $K$. Retain the same symbols for reductions. Choose $\alpha$ with $\alpha^2+\alpha=\bar b$ and write $\xi=\alpha+u$. Indeed $f^d_{\bar b}(0)=0$ implies $\alpha^{2^d}=\alpha$. In characteristic two the unique implicit solution is
$$
       c=\xi^2+\xi,\qquad a_n=\xi+\alpha^{2^n},\qquad
       x_n=\xi^{2^n}+\xi,\qquad x_n-a_n=u^{2^n} .
$$
Consequently for $N=2^n$,
$$
          p_n(\xi^2+\xi)\equiv F_r(\xi)\pmod{u^{N-1}},
         \qquad F_r=\frac{Q(a_r)}{A-1},\qquad r=n\bmod d .          \tag{8}
$$
Both the numerator and denominator of $F_r$ have bounded degree, at most $d+1$, since the cycle marks are linear polynomials in $\xi$. The denominator is a unit at $u=0$. Also $\deg_\xi p_n(\xi^2+\xi)\le N$ by the defining recursion. Therefore
$$
        p_n(\xi^2+\xi)=F_r+u^N R_n(\xi)
$$
where $R_n$ has numerator and denominator degrees at most $d+1$, by dividing out the factor $u^{N-1}$ after clearing the denominator.

Translate $\xi$ by one. The left side is unchanged and $u^N$ is sent to $u^N+1$. Hence
$$
  u^N (R_n(\xi+1)+R_n(\xi))
        =F_r(\xi+1)+F_r(\xi)+R_n(\xi+1).                            \tag{9}
$$
Take any odd $n$ with $N>2d+2$. The common denominator before translation is $u(A-1)$ of degree $d+1$. Multiply (9) by this polynomial and its translate. The left is a multiple of $u^N$ while the right has degree at most $2d+2$. Both must vanish. It follows that
$$
             R_n(\xi)=F_r(\xi+1)+F_r(\xi).
$$
The numerator $Q(a_r)$ is monic of degree $d+1$ because the first term has that degree and every later term has smaller degree. Also $A-1$ is monic of degree $d$. Thus $F_r$ is $\xi$ plus a constant and $O(1/\xi)$ at infinity, so $R_n$ tends to one there. This gives $[\xi^N]p_n(\xi^2+\xi)=1$. But this coefficient starts at zero for $n=1$ and toggles at every step by the defining recursion. It vanishes for every odd $n$, a contradiction.

In fact this argument bounds the order of vanishing. Without the assumption $g(c)=0$, the discrepancy in (7) is exactly $g(c)\prod_{j=1}^{n-1}x_j(c)$. The latter product has order $\lfloor(n-1)/d\rfloor$ in $u$, by simplicity of each returning mark at the center. The same contradiction applies as soon as the discrepancy has order at least $N-1$. In particular, taking the least allowed odd $n$ gives
$$
       \operatorname{ord}_{u=0}g(c(u))
          \le 2^n-2-\lfloor(n-1)/d\rfloor < 8(d+1).               \tag{10}
$$
This is a linear bound in the period. This proves (1).

### 3.1. A smaller arithmetic test

For $d\ge3$ the order in (10) is at most $N-1$, where now $N=2^n$ with $n=\lceil\log_2 d\rceil$. There is no oddness requirement for this bound. Write $q=\alpha^N$ and $D=A-1$. The coefficients of $D$ are binary, since the factors of $A$ run through the Frobenius orbit of $\alpha$.

Here is the improvement. In characteristic two let $Y_i$ be the left side of (7), whether or not the vanishing assumption is made. Then $Y_i-F_i$ is divisible by $u^{2^i-1}$. Both sequences satisfy (4) along their respective orbits $x_i$ and $a_i$. Since $n<d$, $x_n$ is a unit. Comparing one more step using $x_n-a_n=u^N$ shows that $Y_n-F_n$ is divisible by $u^N$. Thus an order at least $N$ for $g(c)$ would imply
$$
         D p_n(\xi^2+\xi)=Q(a_n)+(\xi^N+q)R(\xi),
                     \qquad \deg R\le d .
$$
The left side is binary. Compare the coefficients in degrees $N+d-1$ and $d-1$. The first implies $[\xi^{d-1}]R$ is binary since $N\ge4$. The second forces $[\xi^{d-1}]Q(a_n)$ to belong to the binary span of $1,q$ since $d-1<N$.

But, with $T=[\xi^{d-1}]A$ and $J=[\xi^{d-2}]A$, the actual coefficient is
$$
             J+qT+(T+q+q^2)+1.
$$
The first term of $Q(a_n)$ is $(\xi+q)A$, the second is $(\xi+q^2)^2$ times the product omitting the first two phases, the third is monic of degree $d-1$ and all later terms have smaller degree. The displayed value contradicts the span condition because $q$ has degree $d\ge3$ over the field of two elements.

The [exact finite-field check](check_simple_two.py) tests both bounds through period fourteen with python-flint. It factors $X^{2^d}+X$ over the field of two elements, works once for each irreducible degree-$d$ factor, and counts all its conjugates. The field elements $\alpha$ and $\alpha+1$ give the same reduced parameter. For period eight, among 240 elements of degree eight, 232 yield order one and eight yield order two for the reduced $g(c(u))$. Thus the first coefficient alone can vanish after reduction. This computation tests the algebraic part only.

## 4. All time values shared by an open parameter set

Here we strengthen the statement. Fix a complex number $t_0$. On an open attracting component of period $d$, the order in $t$ at $t=t_0$, away from a countable set of parameters depending on $t_0$, is
$$
 \boxed{\displaystyle
        \operatorname{ord}_{t=t_0} S(t,c)
            =\mathbf1_{\{t_0=2\}}-\mathbf1_{\{t_0^d=1\}}.}          \tag{11}
$$
The corresponding order is zero for almost every escaping parameter. Indeed, there $S(t_0,c)$ is holomorphic in $c$, tends to one at infinity, and the exterior is connected. We emphasize the quantifiers. This does not describe the moving zeros and poles at a fixed parameter. For any one $t_0$ it describes the **entire** contribution from fixed zeros and poles, including multiplicities.

The following proof uses a second expansion and a variant of §3. The value $t_0=0$ is immediate, so take $t_0\ne0$. Put
$$
 a=a_1=c+u^2,\qquad E(z)=f_c^{d-1}(z),\quad
 K=E'(a),\quad J=E''(a),\quad
 P(z,t)=\sum_{i=0}^{d-1}\frac{t^i}{(f_c^i)'(z)} .
$$
Here $E(a)=u$, $K\ne0$ near the center and all the derivatives in $z$ are spatial. For $s(z)=S_z(t,c)$ write $T=t^d$, $M(z)=2E(z)E'(z)$ and $F(z)=f_c^d(z)$. Then
$$
              T s(F(z))= M(z)\big(s(z)-P(z,t)\big).                \tag{12}
$$
For $T\ne1$ the function $s(a+u v)$ is analytic on a common small bidisk in $u,v$ near the center. For $T$ near one the same applies to $(T-1)s(a+u v)$. This follows as in (6). The constant-term divisor is $T-\lambda$ and the higher ones are $T\lambda^k-\lambda$ since $M(a)=\lambda=2uK$. After dividing out $u$ the only vanishing divisor is the one in degree one at $T=1$. The right side for the scaled function $(T-1)s$ in this degree contains the corresponding factor. The geometric majorant from §2 applies also to the holomorphic inhomogeneous term $M P$.

Evaluating (12) and its first spatial derivative at $a$ gives
$$
 \begin{aligned}
 s(a)&=-\frac{\lambda P(a,t)}{T-\lambda},\\
 (T-1)s'(a)&=\left(\frac{K}{u}+\frac{J}{K}\right)
                           (s(a)-P(a,t))-P'(a,t).
 \end{aligned}                                                       \tag{13}
$$
Taylor-expand at $v=-u$ to get the marked value at $c$. With $K_b=E'(b)|_{c=b}$ and $P_b(t)=P(b,t)|_{c=b}$ the result is
$$
 (T-1)S(t,c)=u K_b P_b(t)\frac{2-T}{T}+O(u^2),                     \tag{14}
$$
locally uniformly for $t\ne0$. In particular, at $T=1$ the right side has nonzero linear coefficient. For $d=1$ this is direct. Otherwise multiply $P_b(t)$ by $2^{d-1}\prod_{i=1}^{d-1} x_i(b)$. At a prime above two, when $t^d=1$, only the last term is a unit. This proves the claimed simple poles by (3).

For $T\ne1$, a fixed zero throughout an open parameter set would therefore require either $P_b(t)=0$ or $T=2$. It suffices to examine these two possibilities, since the continued expressions are meromorphic in $c$ on the punctured component.

### 4.1. The roots of $P_b$

If $P_b(t)=0$, then $t=2y$ where $y$ is a unit at every prime above two. In fact the polynomial in $y$ has unit leading and constant coefficients and integral intervening coefficients. Enlarge the number field to include $t$. Suppose $t\ne2$. If $S(t,c)$ were identically zero, then by (2) the marked value $G_c(y,c)$ would vanish identically as well.

Set $\sigma=1/y$. For $g(z)=G_z(y,c)$ the corresponding recurrence is
$$
                 g(f(z))=\sigma z(g(z)-z).
$$
The integral-series proof of §2 applies with the factor $A$ in the divisor replaced by $\sigma^d A$, and $Q(z)$ replaced by
$$
    Q^\sigma(z)=\sum_{j=0}^{d-1}
               \sigma^{d-j}(f^j(z))^2\prod_{j<i<d} f^i(z).
$$
Indeed $\sigma$ is a unit at the prime and $T\ne1$. The recurrence for $p_n$ has both terms multiplied by $\sigma$. The proof of (8) and (9) for every sufficiently large $n$ is unchanged with
$$
             F_r=\frac{Q^\sigma(a_r)}{\sigma^d A-1}.
$$
The leading coefficients of numerator and denominator are both $\bar\sigma^d$ in the residue field, so again $R_n$ tends to one at infinity. Thus the leading coefficient $b_n=[\xi^{2^n}]p_n(\xi^2+\xi)$ must equal one for every sufficiently large $n$. But $b_{n+1}=\bar\sigma(b_n+1)$ cannot take value one immediately after a one. This rules out every such fixed zero except $t=2$.

### 4.2. The candidates $t^d=2$

For $d=1$ this is the genuine zero. Let $d>1$. We need one more term because of the cancellation in (14). Differentiate (12) twice in the spatial variable with $T=2$. The terms with $s'(a)$ cancel, leaving
$$
   (2\lambda^2-\lambda)s''(a)
     =M''(a)(s(a)-P(a,t))-2M'(a)P'(a,t)-\lambda P''(a,t).
$$
Consequently $s''(a)=O(1/u)$ and
$$
 \begin{aligned}
 S(t,c)&=s(a)-u^2s'(a)+O(u^3)\\
       &=u^2\left(\frac{J}{K}\frac{P(a,t)}{1-uK}
                       +P'(a,t)\right)+O(u^3).
 \end{aligned}
$$
In the first line terms of order at least three use the scaled disk bound, and the second uses (13). Hence
$$
     \lim_{u\to0}\frac{S(t,c)}{u^2}
             =\frac{1}{K_b}
                \left.\partial_z\big(E'(z) P(z,t)\big)
                             \right|_{z=c=b}.                      \tag{15}
$$
To test nonvanishing, the coefficient of $t^i$ before differentiation in $E' P$ is $\prod_{i\le j<d-1} 2 f^j(z)$. In its derivative a hit on the factor numbered $j$ contributes $2^{d-1-i+j}$ times a unit at any prime above two, since $(f^j)'(b)=2^j$ times a unit for $j\le d-2$. After division by $2^{d-1}$ the term $i=j=0$ survives. Every other term vanishes in the residue field, either by $j>i$ or because $t^d=2$ and $i>0$. This proves (15) is nonzero, finishing (11).

### 4.3. The scalar left after classification

Write $a_d=m(\mathcal H_d)$ for the normalized area of the attracting parameters of exact period $d$, and $a=m(M)$. By (11), for each fixed $t_0$,
$$
    \int_{|c|<3}\operatorname{ord}_{t=t_0} S(t,c)\,dm(c)
     =a\,\mathbf1_{\{t_0=2\}}-\sum_{d\ge1}a_d\mathbf1_{\{t_0^d=1\}}. \tag{16}
$$
Use zero where the continuation is undefined on a null set. In particular the orders at one and two integrate to opposite numbers. The identity counts fixed zero and pole contributions exactly. It does not justify replacing the integral of a residue by a residue of a parameter integral. The domains in time on which a local Laurent expansion is valid can shrink with the parameter.

The companion [signed count](SignedCount.md) gives an integrated error bound with period-dependent radii. Its last section shows that the reciprocal sum over the moving zeros is still needed for a finite evaluation.
