# A linear Laplace recurrence with a finite state at one temperature

1 January 2027. Informal proof. Write $dm=dA/\pi$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, and
$$
    I_n(t)=\int_{\mathbb C}e^{-t|P_n|^2}\,dm,\qquad
    a=m(M_{\rm set}),\qquad t>0,
$$
where $M_{\rm set}$ denotes the Mandelbrot set. The letter $M$ below denotes a matrix.

**Result.** Choose a target depth $N$ and a single $t$ before starting. The recurrence in §§2–5 produces $I_N(t)$ by rational matrix arithmetic and linear differential equations. At depth $n$ use $r=2^{N-n}$ and $d=2^n$. There are two $(d-1)$-square matrices for each of $r$ scalar weights. The starting constants use Gamma values and powers of $t$. No coefficient sign search, angular input, root identification or integration at other temperatures is required. The propagation uses convergent series of unbounded length. Its dimension is $O(2^{N+n})$ at step $n$ and $O(4^N)$ summed over all steps.

Section 1 gives an independent rational linear differential system in $t$ of dimension $d(d-1)$ for a fixed depth. In particular **each $I_n$ is differentially algebraic**. The [independence result](LaplaceIndependence.md) concerns algebraic relations with earlier transforms, a bounded number of derivatives at growing depths, and infinite generating series. The present step uses a new differential equation in the coefficient of $c$ at each depth.

Section 6 asks what survives when $t$ tends to zero with $N$. The recurrence takes us to a specific increasing sequence of rational quadratic forms. Their limit still needs a finite evaluation. [Exact tests](check_heat_system.py) check the algebra.

## 1. The heat equation at one depth

For a monic polynomial $P$ of degree $d\ge2$ use the following column, diagonal matrix and multiplication matrix
$$
    A_j=\frac1j [P^{j/d}]_+,\qquad L_{jj}=j/d,\qquad
    P A'=P'L A+M A',\qquad 1\le j<d.                                \tag{1}
$$
The plus sign retains the polynomial part at infinity, with leading coefficient one before division by $j$. The entries of $A'$ are monic in degrees $0$ through $d-2$. The omitted tails have order $O(c^{-1})$ and their derivatives order $O(c^{-2})$, so the remainder after subtraction in (1) has degree at most $d-2$. Thus $M$ exists uniquely. It acts on the **column** of basis polynomials by multiplication by $P$ modulo $P'$. In particular it is invertible for $P$ with simple zeros.

For a smooth rapidly decreasing weight $w$ on the positive half-line, smooth also at zero, write $x=|P|^2$, $Jw(x)=\int_x^\infty w(y)\,dy$ and
$$
 \begin{aligned}
   U(w)&=\int A'A'^* w(x)\,dm,&
   V(w)&=-\int |P'|^2 A A^* w'(x)\,dm,\\
   W(w)&=\int P'A A'^* w(x)\,dm,&
   Z(w)&=\int A'(P'A)^* w(x)\,dm .
 \end{aligned}
$$
Here the star is conjugate transpose and the derivatives of the weight also decrease rapidly. We use real weights, for which $Z=W^*$. The first entry $U_{11}$ is the scalar integral of the weight. Integration by parts gives
$$
 \begin{aligned}
    M Z(w')&=L V(w)-U(w),\\
    U(xw')&=M U(w')M^*+L V(w)L-L U(w)-U(w)L,\\
    V(xw')&=-U(w).
 \end{aligned}                                                       \tag{2}
$$
Indeed integrate $\partial_{\bar c}(A'A^*w)$ and substitute (1). This proves the first line. Expand $P A'(P A')^*$ by (1) against $w'$ and use the first line on both mixed terms. The last line follows on transferring both derivatives in $\partial_c\partial_{\bar c}w=|P'|^2(xw''+w')$ to $AA^*$. Throughout, the decay at infinity removes the boundary terms.

In particular for the Gaussian $w=e^{-tx}$, with $D=t\partial_t$,
$$
 \boxed{\quad DU=-tM U M^*+L V L-L U-U L,\qquad DV=-U.\quad}         \tag{3}
$$
For real polynomials the matrices $U,V$ are real symmetric by change of variable $c\mapsto\bar c$. Thus the scalar $I_n$ satisfies a homogeneous linear ODE over $\mathbb Q(t)$ of order at most $d(d-1)$ for $n\ge1$, by taking successive derivatives in (3). For $n=0$, $I_0=1/t$. For $P=c^2+c$, $L=1/2$ and $M=-1/4$, giving
$$
       D^2 I_1+(1+t/16)D I_1+(1/4+t/16) I_1=0 .
$$

We record the physical solution. For $1\le j<d$ set $p=j/d$, $v_{j,0}=e_j$ (a coordinate vector) and
$$
   v_{j,k}=(k-p+L)^{-1} M v_{j,k-1}\qquad(k\ge1).
$$
Here and below addition of a scalar to a matrix uses the identity matrix. With $(u)_k=u(u+1)\cdots(u+k-1)$, $(u)_0=1$, the solution is
$$
    V(t)=\sum_{j=1}^{d-1}\frac{d\,\Gamma(1+p)}{j^2}
        t^{-p}\sum_{k=0}^\infty (-1)^k(-p)_k v_{j,k} v_{j,k}^* t^k,
                 \qquad U=-DV .                                    \tag{4}
$$
Indeed, eliminating $U$ in (3) puts $(D+i/d)(D+l/d)$ on entry $(i,l)$ of $V$, and $-t M(DV)M^*$ on the right. The coefficient recursion proves (4) formally and the ratio bound $O_P(1/k)$ on successive term norms gives entire series after removing $t^{-p}$.

To check the initial data, substitute $z=P(c)$ in $V$. Outside a large disk write $z=u^d$, $c=X(u)$ with $X(u)=u+b_0+O(u^{-1})$ the inverse germ. Use all $d$ choices of $u$. Then $A_j(X(u))=u^j/j+O(u^{-1})$. The angular mean retains only equal powers and all terms besides the diagonal leading powers are $o(1)$ as $|z|\to\infty$. The disk contributes $O(t)$ as $t\downarrow0$. Integrating the leading powers gives exactly the $k=0$ terms of (4), with error $o(1)$. Direct differentiation under the same integral with an additional $t|z|^2$ gives the corresponding leading terms and $o(1)$ error for $U$. A solution of (3) tending to zero at $0^+$ vanishes. Indeed the constant matrix at $t=0$ has roots $-i/d,-l/d$ on each entry pair. In log time its exponential decays in forward time, with at most linear polynomial factors. Variation of constants from $-\infty$ bounds the supremum up to log time $s$ by itself times $O_P(e^s)$, proving the assertion for sufficiently negative $s$ and hence everywhere.

## 2. Moving from the square to the next iterate

Take a real monic $B$ of degree $q$ with simple roots. Set $d=2q$ and
$$
     P=B^2+\lambda c,\qquad
     g=\partial_\lambda A=e_{d-1}/d,\qquad
     c A'=C A'+gP',\qquad H=C M^{-1}.                               \tag{5}
$$
Indeed $\partial_\lambda A_j=[cP^{j/d-1}]_+/d$. Thus $A'$ is independent of $\lambda$ and $C$ exists by the leading terms. It represents multiplication by the coordinate modulo $P'$, in the same convention as (1). Use $H$ off the zeros of $\det M$.

Treat $\lambda$ as a complex variable and use the Wirtinger derivative, holding $\bar\lambda$ fixed. Then
$$
 \boxed{\begin{aligned}
   \partial_\lambda V(w)&=-H\big(U(w)-L V(w)\big),\\
   \partial_\lambda U(w)&=C U(w')M^*+(\partial_\lambda V(w))L\\
                        &=H\big(U(xw')+L U(w)\big).
 \end{aligned}}                                                     \tag{6}
$$
The conjugate equations are the adjoints. To see the first identity differentiate the definition of $V$. The derivative of $P'A$ is $A+P'g$. Integrating $\partial_c(c A w')$ against $(P'A)^*$ cancels the derivative of the weight and replaces $-(A+P'g)$ by $c A'-P'g$. This gives $C Z(w')$ and (2) applies. In the derivative of $U$, the $gP'$ term from (5) integrates to zero by $\partial_c w=P'\bar P w'$. Substitute the adjoint of (1) to get the second line, and use (2) for the third.

Use, at this new degree, the list
$$
      w_i(x)=x^i e^{-t x^r}\qquad (0\le i<r).                        \tag{7}
$$
It suffices to evaluate $U(w')$ for each entry of this list in order to close (6). Start with $w_0'=-rt w_{r-1}$. For $i>0$ use
$$
   U(w_i')=U(w_{i-1})+U(x w_{i-1}')
$$
and (2) in increasing order. All the operations for $U(w')$ are linear with coefficients polynomial in $\lambda,\bar\lambda,t$ for fixed $r$ and $B$. Thus each pole in the equations comes from $H$ or its adjoint.

## 3. The singular starting point

At $\lambda=0$ the matrix $M$ is singular since $P$ is a square. Here is why $U,V$ at this one point suffice.

At zero the critical algebra has modulus $2BB'$. Each root $\alpha$ of $B$ gives a simple critical point and a rank-one projector $\Pi_\alpha=v_\alpha\ell_\alpha$ with
$$
   v_\alpha=A'(\alpha),\qquad
   \ell_\alpha A'(c)=p_\alpha(c)=
             \frac{B'(c)B(c)}{(c-\alpha)B'(\alpha)^2}.
$$
This polynomial interpolates the corresponding unit vector at the roots of $B$ and vanishes modulo $B'$. The critical point near $\alpha$ and its value have expansions
$$
   c_\alpha=\alpha-\frac{\lambda}{2B'(\alpha)^2}+O(\lambda^2),
   \qquad P(c_\alpha)=\lambda\alpha-\frac{\lambda^2}{4B'(\alpha)^2}
                         +O(\lambda^3).
$$
The remaining factor deforming $B'$ is coprime to these simple factors and $P$ is invertible on that summand near zero. The projectors extend analytically by the polynomial Chinese remainder theorem, regardless of repeated roots of $B'$. The eigenvalue $c_\alpha/P(c_\alpha)$ therefore gives
$$
   H=\lambda^{-1}H_0+O(1),\qquad
   H_0=\sum_{B(\alpha)=0}m_\alpha\Pi_\alpha,\qquad
   m_\alpha=1+\mathbf1_{\alpha=0}.                                    \tag{8}
$$
Since $\ell_\alpha M(0)=0$, (1) implies $\ell_\alpha L A=Bp_\alpha/(2B')$ at $\lambda=0$. Differentiate in $c$ and evaluate at a root $\beta$ of $B$. This gives
$$
               \ell_\alpha L v_\beta=\tfrac12\mathbf1_{\alpha=\beta}.
$$

In coordinates $Y=U-LV,V$ the residue of (6) is
$$
            \mathcal R(Y,V)=(L H_0Y-H_0 Y L,-H_0Y).
$$
On column $j$ the first diagonal block is $(L-j/d)H_0$. Its nonzero eigenvalues are the nonzero numbers among $m_\alpha(1/2-j/d)$, by reversing the order in the rectangular factorization through the rows $\ell_\alpha$ and columns $v_\alpha$. Thus **no positive integer is an eigenvalue**, including when $\alpha=0$. This holds simultaneously for every weight in (7).

The physical integrals are entire in the two independent variables $\lambda,\mu$ replacing $\lambda,\bar\lambda$. For $w_i$ this follows by domination on compact sets from the leading term $-t|c|^{2dr}$.

Expand the state in powers $\lambda^a\mu^b$. First use (6) with $b=0$. At each $a\ge1$ the new coefficient is obtained by inverting $aI-\mathcal R$, since the regular part uses only smaller $a$. Convert back to $U,V$ and use $U_{0,b}=U_{b,0}^*$ and $V_{0,b}=V_{b,0}^*$ to get the other axis. Now apply the same inversion for increasing $a$ (or total degree) to get the mixed terms. The residue is independent of $\mu$. This determines the entire solution and therefore its value at $(1,1)$ even if the rational coefficients have other poles. Restricting to real $\lambda$ before this argument could introduce resonances.

## 4. How to get the starting matrices

Use lower-case $a_j=[B^{j/q}]_+/j$ for the old basis polynomials and subscript $0$ on the old matrices and integrals. Put $y=|B|^2$ and $f(y)=w(y^2)$. For the moment write the known polynomial changes of basis at $\lambda=0$ as
$$
    A'=T_1\begin{pmatrix} a'\\B'\\B a'\end{pmatrix},\qquad
    A=T_0\begin{pmatrix} a\\ B\\ B a\end{pmatrix}.                   \tag{9}
$$
Section 5 gives the matrices explicitly. With $u=U_0(f)$, $v=V_0(f)$, set
$$
 \begin{aligned}
   b&=q\int_0^\infty f(y)\,dy,\\
   W_f&=\big[M_0^{-1}(U_0(Jf)-L_0 V_0(Jf))\big]^*,\\
   X_f&=M_0 u+L_0 W_f .
 \end{aligned}
$$
Here $M_0$ refers to $B$, distinct from $M(0)$ at $B^2$. It is invertible since $B$ has simple zeros. For $B=P_{n-1}$ simplicity follows by reduction modulo two since $P_{n-1}'\equiv1$. The case $q=1$ uses empty blocks.

The starting values are
$$
 \begin{aligned}
    U(w)&=T_1\begin{pmatrix}
       u&0&X_f^*\\0&b&0\\ X_f&0&U_0(y f)
    \end{pmatrix}T_1^*,\\
    V(w)&=2T_0\begin{pmatrix}
       v&0&W_f^*\\0&b&0\\ W_f&0&V_0(y f)+V_0(J f)
    \end{pmatrix}T_0^* .                                           \tag{10}
 \end{aligned}
$$
For $U$ the lower-left block before the basis change equals $\int B a'a'^* f\,dm=X_f$ by (1), with $W_f=W_0(f)$ by (2). For $V$ use $|P'|^2w'(|P|^2)=2|B'|^2 f'(y)$. The cross term is
$$
    -\int |B'|^2 B a a^* f'(y)\,dm
         =\int B'a a'^* f(y)\,dm=W_f
$$
by integration in $\bar c$. For the last block use $(y f+J f)'=y f'$. The middle diagonal terms follow by substitution under $B$ and $\int_0^\infty -y f'=\int_0^\infty f$. The other middle terms vanish since on regular fibers $B(c)=z$
$$
           \sum_c a(c)=0,\qquad \sum_c a'(c)/B'(c)=0.
$$
The first follows at infinity by summing $a_j(X_B(u))=u^j/j+O(u^{-1})$ over $u^q=z$ and using polynomiality of the sum in $z$. The second follows by differentiation.

There is no need to store the primitive $Jf$. Apply the last two equations of (2) to it to find
$$
 \begin{aligned}
      U_0(J f)&=V_0(y f),\\
      L_0 V_0(J f)L_0
        &=M_0 U_0(f) M_0^*-U_0(y f)+L_0 V_0(y f)+V_0(y f)L_0.
 \end{aligned}
$$
The diagonal $L_0$ is invertible for $q>1$. Denote the preceding list (7), of exponent $2r$, by a tilde. For $w=w_i$ the only two old weights required are
$$
         f(y)=\widetilde w_{2i}(y),\qquad y f(y)=\widetilde w_{2i+1}(y).
$$
The remaining scalar $b$ uses
$$
       J\widetilde w_i(0)=\frac1{2r}\,
                   t^{-(i+1)/(2r)}\Gamma\big((i+1)/(2r)\big).
$$
Thus (10) uses only the previous state and explicit constants. For $B=c$ it yields $U(w)=\int_0^\infty f$ and $V(w)=2\int_0^\infty f$ at $\lambda=0$.

## 5. Updating just the polynomial matrices

The matrices in (1), (5), (9) can be obtained by triangular elimination on polynomials. They also admit a direct update from the previous $M_0$ and the translation $b_0$ in the old inverse germ $X_B(u)=u+b_0+\sum_{m\ge1}b_m u^{-m}$. This translation is zero for $P_0$ and $-1/2$ thereafter.

For a general degree $d$ write $P(X(u))=u^d$ and
$$
          A_i(X(u))=u^i/i+\sum_{m\ge1}\gamma_{i,m}u^{-m}.
$$
Substitute $X$ into (1) and multiply by $X'$. The left side after subtracting the $L$ term is $-\sum_{m\ge1}(i+m)\gamma_{i,m}u^{d-1-m}$. Comparing terms gives
$$
 \begin{aligned}
 M_{ik}&=-(i+d-k)\gamma_{i,d-k},\qquad \gamma_{i,d}=0,\\
 \gamma_{i,d+m}&=\frac{m}{i+d+m}\sum_k M_{ik}\gamma_{k,m}
                              &&(m\ge1).
 \end{aligned}                                                       \tag{11}
$$

In the displacement step, (5) similarly gives $C_{ik}=[u^{k-i}]X(u)$, since multiplying the differentiated tails by $X$ adds no nonnegative powers. At zero $X=X_B$. All required coefficients through $b_{2q-2}$ follow from $b_0$ and (11) at degree $q$ since $\gamma_{1,m}=b_m$ for the old germ. For $q=1$ only $b_0$ is needed. In the step one has
$$
 \partial_\lambda C=-g e_1^\top,\qquad
 \partial_\lambda M=C+[L,C],\qquad [L,C]=LC-CL .                   \tag{12}
$$
The first follows by differentiating (5). For the second, differentiating (1) yields $(\partial_\lambda M)A'=C A'-L A+(I-L)gP'$. After substitution of $X$ and multiplication by $X'$ the last term contributes only in degree $d-1$. Entry $i$ of $L A(X)X'$ contributes $(k-i)C_{ik}/d$ in degree $k-1$ for $k<d$. This proves (12), so the updates are polynomial of degrees at most one and two.

At the start of the step use the $(q-1)$-square matrix
$$
                  R_{ik}=\frac{q-k}{q+i-k}(M_0)_{ik} .
$$
The first $q-1$ entries in (9) are simply $a',a$ and the middle entries are $B'/q,B/q$. For the last $q-1$ entries one has
$$
 \begin{aligned}
   A_{q+i}&=\frac i{q+i}B a_i+
           \sum_k\frac{ik(M_0)_{ik}}{(q+i)(q+i-k)}a_k,\\
   A'_{\rm high}&=(B I-R)a'.
 \end{aligned}                                                       \tag{13}
$$
For the first formula, substitute $X_B$. The unwanted positive powers of $u$ from $B a_i$ cancel by (11) and $\gamma_{i,q}=0$ gives the correct constant term. Equality of these polynomial parts after substitution implies equality of the polynomials. Differentiate and apply (1) for $B$ to get the second formula. Finally, modulo $BB'$ one has $B^2 a'=M_0 B a'$ and $B a'=A'_{\rm high}+R a'$, so
$$
             M(0)=\begin{pmatrix}M_0\\0\\(M_0-R)M_0\end{pmatrix}
                        \begin{pmatrix}R&0&I\end{pmatrix}.           \tag{14}
$$
Together (12)–(14) give all coefficient matrices. In the first step $M(0)=0$ and $M(\lambda)=-\lambda^2/4$.

This finishes the recursion. Start with $P_0$ and the empty state. At each step form (10), solve (6) as in §3 and keep the endpoint matrices for (7). At $n=N$ one has $r=1$ and reads $I_N(t)=U(w_0)_{11}$. This avoids an inversion of the whole scalar transform to recover orientation. A prescribed target depth matters, since intermediate exponents and the lists (7) depend on it.

## 6. What remains in the area

Take $P=P_n$, $d=2^n$. The $k=0$ contribution in (4) to $U_{11}$ is $\Gamma(1+1/d)t^{-1/d}$. The **whole first correction** $k=1$ is
$$
       -\sum_{m=1}^{d-1} \frac m{(1+m)^2}|M_{1,d-m}|^2
                           \Gamma(1-m/d)t^{m/d}.                    \tag{15}
$$
Indeed $m=d-j$ and $(v_{j,1})_1=d M_{1,j}/(1+m)$. Write $b_m$ for the exterior coefficients of $M_{\rm set}$ and $b_{n,m}$ for those of $X$ at this depth. Equation (11) gives $M_{1,d-m}=-(1+m)b_{n,m}$. Also $b_{n,m}=b_m$ for $m\le2d-3$ by [the stabilization formula](LaplaceStep.md#5-what-the-limit-remembers). Thus (15) uses exact stabilized data throughout.

For any sequence $0<t\le C/d$ with $\log(1/t)=o(d)$, (15) alone tends to $a-1$ and all the $k\ge2$ terms tend to zero **in absolute sum**. For the first assertion, the multipliers $\Gamma(1-x)t^x$ are bounded on $0\le x\le1-1/d$ by a constant depending on $C$, by log convexity and the two endpoints. They tend to one at $x=m/d$ for fixed $m$. Apply dominated convergence with the summable masses $m b_m^2$.

For $k\ge2$ the terms are indexed by $m=kd-j$, $1\le j<d$. The scalar coefficient is $-m b_{n,m}^2\Gamma(1-m/d)$ by [the scalar expansion](LaplaceStep.md#1-the-transform-at-zero) and uniqueness of the powers. For $x=m/d>1$ the reflection formula gives
$$
      |\Gamma(1-x)|\le C' d/\Gamma(x).
$$
For $1<x\le3/2$ use stabilization for large $d$. The contribution is bounded by a constant times $dt\sum_{m>d}m b_m^2$, which tends to zero. For $x>3/2$ use the exterior area formula
$$
         \sum_{m\ge1}m b_{n,m}^2 9^{-m/d}\le9^{1/d}.
$$
The inverse is univalent outside $|u|=3^{1/d}$ since the sublevel $|P|\le 3$ is connected and full, as in [PositiveJumps](PositiveJumps.md). The supremum of $d(9t)^x/\Gamma(x)$ for $x>3/2$ is $O(dt^{3/2})=o(1)$. This proves the second assertion.

Only the first row $m_d$ of each $M$ enters the evaluation. Generating the next row in this recursion uses the full previous matrix. The limit is
$$
     a=1-\lim_{n\to\infty}
                   \sum_{k=1}^{d-1}\frac{d-k}{(1+d-k)^2}|(m_d)_k|^2,
                      \qquad d=2^n.                                  \tag{16}
$$
The sums of squares increase with depth. For $q\ge4$ dyadic, (12) and (14) give
$$
     m_{2q}=\left(m_q R-\tfrac12 e_1^\top+
                     (1-\tfrac1{2q})e_2^\top,\quad 0,\quad m_q\right).
                                                                        \tag{17}
$$
Here $e_1,e_2$ in (17) have length $q-1$. This uses just $C_{11}(0)=-1/2$, $C_{12}(0)=1$ in the first row. The elementary forcing has a finite total contribution which can be removed completely. Put $d=2q$, $v=(m_q R,0)$ of length $q$, and $h=(-1/2,1-1/d,0,\ldots,0)$ of length $q$. The update $(v+h,m_q)$ also holds for $q=2$, where $h_2$ is in the middle slot. For the positive diagonal matrix
$$
                 D_{kk}=\frac{d-k}{(1+d-k)^2},\quad 1\le k\le q
$$
one has $hDh^\top=5/(4d)-9/(4d^2)$. Its sum over $d=4,8,\ldots$ is $7/16$. The first step $m_2=(-1/4)$ contributes $1/64$. The unchanged last block retains exactly the previous weights. Thus
$$
 \boxed{\displaystyle
          a=\frac{35}{64}
                  -\sum_{q=2,4,8,\ldots}
                       \big(vDv^\top+2vDh^\top\big).}                \tag{18}
$$
Both series here converge absolutely, since the weighted squares of $v+h$ and $h$ are summable. This removes the entire direct square of the displacement. Its interaction with the earlier rows and the propagated squares remain. For example $q=2$ gives $v=(1/32,0)$ and the term in parentheses is negative. Dropping the interaction would already lose an exact contribution at that step. Substituting (11) in (16) recovers the classical area theorem, so (16) on its own supplies no second equation for the constant.

## 7. A polynomial shift for the individual amplitudes

Before squaring in (4), put $G_k e_j=v_{j,k}$, $G(z)=\sum_{k\ge0}G_k z^k$ and $G_0=I$. The matrix coefficients are polynomials in $\lambda$, and
$$
 \boxed{\qquad
   z\partial_z G=z M G+G L-L G,\qquad
   \partial_\lambda G=z C G .
 \qquad}                                                             \tag{19}
$$
In particular the displacement of a fixed amplitude is computable by finitely many polynomial integrations. This gives a shorter rule if one works with series at zero temperature parameter.

Indeed the first identity just groups the defining recursions. The second says $\partial_\lambda G_k=C G_{k-1}$ for $k\ge1$. For $k=1$ it follows from (12). Differentiate the equation
$$
              k G_k+[L,G_k]=M G_{k-1}.
$$
Using the claim at $k-1$, the new right side for $k\ge2$ is
$$
 (C+[L,C])G_{k-1}+M C G_{k-2}
          =k C G_{k-1}+[L,C G_{k-1}].
$$
This uses $MC=CM$ in the quotient algebra. Uniqueness entry by entry proves (19). The matrix $C$ is affine, so $G_k$ has degree at most $2k$. For example $G_1(\lambda)=G_1(0)+\lambda C(0)-\lambda^2 g e_1^\top/2$ exactly. At $\lambda=0$ one may either use (14) or transport the Laurent coefficients by (13) and
$$
           (G_k)_{ij}=-\frac{d\,\gamma_{i,kd-j}}{(1-j/d)_{k-1}}
                   \qquad(k\ge1),
$$
which is (11) by induction.

There is an exact bilinear conservation law. Let $S$ reverse the coordinates. Then
$$
         G(z)^\top S G(-z)=S,\qquad
         \det G(z)=e^{z\,\operatorname{tr} M}.                       \tag{20}
$$
In fact $\gamma_{ij}=\gamma_{ji}$ for $1\le i,j<d$ by taking the zero residue of $A_i\,dA_j$ after substitution of $X$. Thus $M^\top S=SM$ by (11). Also $L S+S L=S$. The Euler derivative of the first product $E$ in (20) is $L E+E L-E$ by (19). Every entry has exponent strictly below one and $E(0)=S$, so $E=S$. The logarithmic derivative of the determinant follows from (19) near zero and the identity extends by the entire series.

The distinction between (20) and the quadratic form in (16) can be checked already for degree two. For $P=c^2+b$ one has $G(z)=e^{bz}$. The first product is always one, whereas the loss in (16) at that degree is $|b|^2/4$. More generally, even if one preserves both equations of (20), multiplying $G$ on the left by $\exp(zT)$ for any traceless $T$ with $T^\top S=ST$ preserves both products and can change the weighted first row of $G_1$ for $d>2$. For example take $T=e_1e_{d-1}^\top$. These controls need not solve (19). They test precisely the information lost by keeping only the bilinear and determinant identities.

### Cross-check on the square step

For any degree $d$ define $p_s$ as the column of coefficients of $u^{ds-1}$ in $(A(X(u)))'$ with derivative in $u$. For $s=j/d-k$ one has $p_s=(1-j/d)_k G_k e_j$ by (11). At integral $s$ and at $s\ge1$ the columns are zero. Equation (4) can also be written as a sum of $\Gamma(s)t^{-s} p_s p_s^*/d$ for $U$, with an extra $1/s$ for $V$, omitting zero columns.

Using superscripts for the polynomial, the block identities at the square are
$$
 \begin{aligned}
   p_{s/2}^{B^2}
      &=T_1\begin{pmatrix}p_s^B\\ q\mathbf1_{s=1}\\p_{s-1}^B\end{pmatrix},\\
   p_{s/2}^{B^2}/s
      &=T_0\begin{pmatrix}p_s^B/s\\q\mathbf1_{s=1}\\p_{s-1}^B/(s-1)\end{pmatrix}.
 \end{aligned}
$$
Here $s\ne0$ and the quotient at $s=1$ in the last slot denotes zero. These follow directly by (9) after substitution of $X_B$ and explain the factor two in (10). The old columns satisfy
$$
        M_0 p_s^B=(I-L_0/(s-1))p_{s-1}^B\qquad(s\ne1)
$$
by (1). Thus the two adjoining columns in the cross terms can indeed be related by multiplication by $M_0$. The tests check these vector identities separately from (12)–(14), then check (3), (4) and the scalar coefficients against direct Laurent inversion. They also test (17)–(19) up to the indicated orders, with the bilinear part of (20) checked by multiplication.
