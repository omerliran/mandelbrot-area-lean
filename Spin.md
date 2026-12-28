# Two different limits from the same alternating roots

Informal argument, 28 December. Here is a case where the sum over
root choices has an independent finite evaluation. The choices and
weights matter. The signed sum for the area still has an unevaluated
coefficient.

Put $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{k+1}=P_k^2+c$,
and take
$$
 D=2^m,\qquad Q=P_m,\qquad h=2^{\lceil\sqrt D\rceil},\qquad G=Q^2+h^2.
$$
Use $m\ge2$. All finite sums below are algebraic for this choice of $h$.
The proofs also work when $D^{-1/2}\ll s=(\log h)/D=o(1)$
where $\ll$ denotes an upper bound up to a constant. We use
only that $1/s=O(\sqrt D)$ and $R=\exp s\to1$.
All roots of $G$ are simple and none is real, by the
[critical value bound](PrimeBall.md#6-identification-and-the-open-calculation).
Let $E=\{Q=ih\}$ and $O=\{Q=-ih\}$. List all roots alternately
from $E,O$, starting in $E$. Write
$$
 \Delta(S)=\prod_{j<k,\ j,k\in S}(z_k-z_j),
       \qquad L(S)=\sum_{j\in S} z_j .
$$

* Take every $D$-subset $S$ with weight $\Delta(S)\Delta(S^c)$.
  The weights are complex. Normalize by their sum and take
  covariance by the usual algebraic formula. Then
  $\operatorname{Cov}(L,\bar L)\to a$ and
  $\operatorname{Cov}(L,L)=0$ exactly.
* Take just **one root from every conjugate pair** with probability
  proportional to $|\Delta(S)|$. Then
  $$
                 \boxed{\displaystyle
                 \operatorname{Var}(\Im L)\ \longrightarrow\ 7/8.}       \tag{1}
  $$

For example one may list each conjugate pair consecutively with
its member of $E$ first. On the restricted choices the first weight
is then $|\Delta(S)|^2$. Thus (1) changes both the set of choices
and the power of the weight.


[One limit with the original power](Disk.md) treats precisely
this $|\Delta|^2$ law at $R=1+1/\lceil m^{1/100}\rceil$.
For the same algebraic nodes the three limits are $a$, $7/8$
and $7/16$ respectively. [The signed moments](SignedMoments.md)
explains how the area enters a full set of mixed moments.
## 1. The signed calculation

For any function $f$ on the nodes, write $X_E(f)$ for the matrix
of multiplication by $f$ in the basis $1,c,\ldots,c^{D-1}$ on
$E$. Define $X_O$ similarly, $D_f=X_E(f)-X_O(f)$ and
$L_f(S)=\sum_{z\in S}f(z)$. Then
$$
 \left\langle\prod_{z\in S} f(z)\right\rangle
       =2^{-D}\det(X_E(f)+X_O(f)),\qquad
 \operatorname{Cov}(L_f,L_g)=\tfrac14\operatorname{Tr}(D_f D_g).
                                                                    \tag{2}
$$
To see this, let $V_j$ be the row of monomials at $z_j$ starting
with index $j=0$. Expand the determinant with rows
$[V_j\mid(-1)^j f(z_j)V_j]$ along its last $D$ columns.
The signs in each summand cancel up to a common sign. On the other
hand sort the rows by $E,O$ and on the left apply the inverse
Vandermonde matrices separately to the two blocks. This gives
the first formula and shows that the normalizing sum is
$2^D\Delta(E)\Delta(O)$, the overall sign fixed by the term $S=E$.
For the second formula take the mixed derivative at zero of the
log determinant with node function $\exp(sf+tg)$.

For $z$ the coordinate function, $D_z=2ih\,e_0 e_{D-1}^t$ by the
companion matrices. Thus $D_z^2=0$. The last entry of
$X_E(g)e_0$ is the leading interpolation coefficient
$\sum_{z\in E}g(z)/Q'(z)$. It follows that the signed mixed
covariance is
$$
 \mathcal V=\Re\sum_{z\in E}\frac{ih\bar z}{Q'(z)}.                    \tag{3}
$$

The same computation actually evaluates every symmetric polynomial
$H$ in $D$ variables of individual degrees at most $D$,
$$
                   \langle H(S)\rangle=H(\text{roots of }Q).         \tag{4}
$$
Indeed for $f$ a polynomial of degree at most $D$, multiplication
in the quotient by $Q-u$ uses just one polynomial division, since
the product has degree at most $2D-1$. The quotient in the division
is independent of $u$ and the remainder is affine in $u$.
The average of the two matrices in (2) is multiplication modulo
$Q$. The determinant gives (4) for a product of the same
polynomial in all variables. Comparing coefficients of arbitrary
$f$ gives all symmetric monomials in the stated range.

## 2. The exterior samples

Use the exterior function $w=Q(c)^{1/D}$ normalized at infinity,
with inverse $X(w)$ on $|w|>2^{1/D}$. This is a conformal
bijection onto the exterior of $\{|Q|\le2\}$. Indeed for any
regular radius above two the filled sublevel is connected since
each component contains a zero and all zeros belong to $M$
inside that sublevel. It has no holes by the maximum principle.
The normalized exterior map raised to the $D$th power is $Q$
up to the radius factor, by the Green function or uniqueness of
the exterior Dirichlet problem. Take radii decreasing to two.
This argument also gives the critical value bound.

Set $s=(\log h)/D\asymp D^{-1/2}$, $R=e^s$. For $z\in E$, with $z=X(w)$,
$$
                 w^D=ih,\qquad \frac{ih}{Q'(z)}=\frac{wX'(w)}{D}.
$$
On the circle $|w|=R$ the function $w X'(w)\overline{X(w)}$
extends holomorphically by using
$\overline{X(R^2/\bar w)}$ in the second factor.
It is bounded by $O(1/s)$ on $|\log(|w|/R)|\le s/2$.
Indeed $X$ is uniformly bounded even on the larger annulus of
half-width $3s/4$ by the escape estimate, so apply Cauchy's bound.
The mean on the $D$ points thus differs from the circular
mean by $O(s^{-1}e^{-Ds/2})$, by bounding the Laurent coefficients
at nonzero multiples of $D$.
By Green's formula the circular mean is $m\{|Q|\le h\}$.
These indicators tend to $\mathbf1_M$ by boundedness on $M$
and escape elsewhere, with uniformly bounded support.
This proves $\mathcal V\to a$.

List the upper roots of $G$ as
$$
 U_j=X(w_j),\quad w_j=R e^{i\theta_j},\quad
 \theta_j=\frac{(j+1/2)\pi}{D},\quad
 \sigma_j=(-1)^j,\qquad 0\le j<D.
$$
The inverse preserves the upper side by symmetry and univalence.
We have $Q(U_j)=i\sigma_j h$. Put $x_j=\Re U_j$, $y_j=\Im U_j$,
$\mathsf X=\operatorname{diag} x_j$, $Y=\operatorname{diag} y_j$,
$\Sigma=\operatorname{diag}\sigma_j$.

## 3. A real interpolation problem

The next two sections work for any distinct nodes $U_j$ above
the real axis and the monic $G$ with roots $U_j,\bar U_j$.
Choose either square root at each node,
$$
          a_j^2=\frac{i}{G'(U_j)}.
$$
For a real polynomial $f$ define vectors $p(f),q(f)$ by
$p_j(f)+i q_j(f)=a_j f(U_j)$. If $\deg f<D$ then
$$
 \|p(f)\|^2-\|q(f)\|^2=
       \int_{\mathbb R}\frac{f(x)^2\,dx}{2\pi G(x)},
         \qquad p(f)^t q(f)=0.                                    \tag{5}
$$
Close the integral on the upper side and use residues. In
particular $p$ is a real linear isomorphism on these polynomials.
There is a real skew-symmetric matrix $C$ of operator norm strictly
below one such that
$$
                    q(f)=C p(f)\qquad(\deg f<D).
$$
There is a unique real monic $H$ of degree $D$ with $p(H)=0$.
Write $\eta=q(H)$. Equivalently,
$$
         \frac{H(U_j)^2}{G'(U_j)}=i\eta_j^2 .
$$

Multiplication by $c$ gives the identity
$$
            Y+CYC+[\mathsf X,C]=2\eta\eta^t .                        \tag{6}
$$
Indeed the coefficient $\ell$ of $c^{D-1}$ in $f$ is the top
coefficient of $H f$ in degree $2D-1$. Interpolate at all $2D$
roots of $G$ to get
$$
           \ell=2\Re\sum_j \frac{H(U_j) f(U_j)}{G'(U_j)}
                =2\eta^t p(f).
$$
Now apply $q=Cp$ to $cf-\ell H$.

## 4. The positive probability law

Write $S$ as one choice from each pair. Let $\epsilon_j=1$ for the
upper choice and $-1$ for the lower, and $A=\{j:\epsilon_j=-1\}$.
Set $F(c)=\prod_j(c-U_j)$ and $F^*(c)=\overline{F(\bar c)}$.
Define a Hermitian positive definite matrix
$$
           B=(I+iC)(I-iC)^{-1}.
$$
Positivity follows from the norm bound. We have the exact entries
$$
     B_{jk}=\frac{i b_j\bar b_k}{U_j-\bar U_k},
                   \qquad b_j=a_j F^*(U_j).
$$
Indeed $B$ takes the vector $(\bar a_j f(\bar U_j))$ to
$(a_j f(U_j))$ for every real $f$ of degree below $D$, hence for
complex $f$ by linearity. Use Lagrange interpolation on the lower
nodes and $1/(\bar a_k F^{*\,\prime}(\bar U_k))=i\bar b_k$.

Put $\delta_{jk}=|(U_j-U_k)/(U_j-\bar U_k)|$ for $j\ne k$.
Then $B_{jj}=\prod_{k\ne j}\delta_{jk}^{-1}$.
The Cauchy determinant gives
$$
       \det B_{A,A}=\prod_{j\in A}B_{jj}
                   \prod_{j<k,\ j,k\in A}\delta_{jk}^2
            =\prod_{j\in A,\ k\notin A}\delta_{jk}^{-1}
            =\frac{|\Delta(S)|}{|\Delta(\{U_j\})|}.
$$

Consequently the generating polynomial of $A$ is
$\det(I+\operatorname{diag}(t_j)B)/\det(I+B)$. On replacing
$t_j$ by $1+s_j$ it becomes $\det(I+\operatorname{diag}(s_j)K)$
with $K=B(I+B)^{-1}=(I+iC)/2$. Reading terms of degree one and two
gives
$$
          \mathbb E\epsilon_j=0,\qquad
          \mathbb E(\epsilon_j\epsilon_k)=
                         \mathbf1_{j=k}-C_{jk}^2 .
$$
The diagonal of (6) therefore gives
$$
  \mathbb E(\epsilon_j\Im L)=y_j-\sum_k C_{jk}^2 y_k=2\eta_j^2,
             \qquad
  \boxed{\displaystyle
             \operatorname{Var}(\Im L)=2\sum_j y_j\eta_j^2.}        \tag{7}
$$
Every term in the last sum is nonnegative.

## 5. Evaluating the variance

Return to the nodes of §2. We claim
$$
           \sum_j\left|2\eta_j^2-\frac{2R\sin\theta_j}D\right|
                                \longrightarrow0 .                 \tag{8}
$$
Indeed for the exterior variable $w=w(c)$ set
$$
        g_r(c)=w+\frac{r^2}{w},\qquad
        T_r(c)=Q(c)\sqrt{g_r'(c)}.
$$
The square root is one at infinity and holomorphic for
$|w|>r>2^{1/D}$. The derivative is nonzero there and the
exterior including infinity is simply connected. At the upper
nodes the value for $r=R$ is defined by a radial limit.

The important cancellation is
$$
       (a_j T_r(U_j))^2
         = \frac i{2D}\left(w_j-\frac{r^2}{w_j}\right),\qquad
       (a_j T_R(U_j))^2=-\frac{R\sin\theta_j}D .                    \tag{9}
$$
In particular $T_R$ has the right phases, though it need not be a
polynomial. Write $a_j T_R(U_j)=i\eta_j^*$ with $\eta_j^*$ real.
The vector $\eta^*$ is bounded in Euclidean norm.

Put $\delta=20(\log D)/D$, $r=R e^{-\delta}$,
$\rho=R e^{-\delta/2}$. For large $D$ these three radii
are well inside the exterior coordinate chart, with
$\log(r/2^{1/D})\ge s/2$.
By (9) and the continuous choice of square roots,
$$
 \left|a_j T_r(U_j)-i\eta_j^*\right|
             \le\frac{C_0\delta}{\sqrt{D\sin\theta_j}} .
$$
In fact differentiate (9) with respect to $\log r$ for
$r\le R$. The modulus of the right hand side of (9) is at
least $R\sin\theta_j/(2D)$ by its real part. Squaring and
summing the error thus costs $O(\delta^2\log D)$.

Let $H_0$ be the polynomial part of $T_r$ at infinity, real monic
of degree $D$. Here are explicit error bounds for replacing $T_r$
by $H_0$. Uniformly on $\rho\le |w|\le R$,
$$
      |X'(w)|\le C_0\sqrt D,\qquad |w'(c)|\le 2D .
$$
The first bound follows as in §2. For the second we have
$|c|\le 2|w|$ by escape. For example at $|c|>2$,
$|P_j(c)|\ge |c|(|c|-1)^{2^j-1}$ by induction.
Going backwards gives $|P_j|\le2 |w|^{2^j}$ since
$|P_j|^2\le|P_{j+1}|+|c|$. The derivative recursion then gives
$|Q'|\le 2D^2 |w|^{D-1}$ and the bound follows.

On $|w|=\rho$, $|T_r|\le C_0\sqrt D\,hD^{-10}$.
The image curve has length $O(\sqrt D)$ and distance at least
$c_0\delta/D$ from each sample, by Koebe's quarter theorem on
a disk about $w_j$ of radius $(R-\rho)/2$. The exterior Cauchy
integral for $T_r-H_0$ on this curve bounds its value at each
node by $O(h D^{-7})$. Also
$|a_j|^2=|w_j X'(w_j)|/(2D h^2)\le C_0/(h^2\sqrt D)$.

Combining the estimates gives
$$
 \|p(H_0)+i q(H_0)-i\eta^*\|=O(D^{-1}\log^{3/2} D).
$$
Since $\deg(H-H_0)<D$, (5) bounds $\|q(H-H_0)\|$ by
$\|p(H_0)\|$. Thus
$$
             \|\eta-\eta^*\|=O(D^{-1}\log^{3/2}D).                   \tag{10}
$$
This proves (8) by Cauchy–Schwarz.

Finally the leading Laurent terms are
$$
                 X(w)=w-\tfrac12+\tfrac1{8w}+O(w^{-2}).
$$
Indeed $P_1(c)^{1/2}$ has expansion
$c+1/2-1/(8c)+O(c^{-2})$ and the later steps preserve it
through $c^{-1}$. Equations (7) and (8) reduce the variance to
$$
           \frac{2R}{D}\sum_{j=0}^{D-1}
                       \sin\theta_j\,\Im X(w_j)+o(1).
$$
Reflection completes the sum to a full circle average with the
factor $2R$. The same annulus estimate as in §2 replaces the average
by the integral with error $O(e^{-Ds/2})$. Only the two first
harmonics survive, giving $R^2-1/8\to7/8$. This proves (1).

## 6. Returning to the signed weights

There is an exact conversion that uses the same real skew matrix.
Define
$$
         K_0=\Sigma+C\Sigma C,\qquad
         u=h p(1),\qquad v=h q(1)=Cu .
$$
Since $a_j^2=\sigma_j/(2h Q'(U_j))$, (3) gives
$$
         \boxed{\displaystyle
           \mathcal V=4(u^t Y u-v^t Y v),\qquad
           K_0 u=\eta .}                                            \tag{11}
$$
For the first equality subtract the zero sum
$\sum_{z\in E}ih z/Q'(z)$ in (3), and reflect the lower nodes.
For the second apply $q=Cp$ to $H-Q$. Indeed
$p(Q)=-\Sigma v$ and $q(Q)=\Sigma u$.

### An explicit inverse

Let $R_0$ take the coefficient vector of $f$ to $p(f)$ for
$\deg f<D$. Let $J$ be the real symmetric matrix of the form
$$
       (f,g)\longmapsto [c^{-1}]\frac{f(c)g(c)}{Q(c)}
$$
at infinity. Then
$$
 R_0^t K_0 R_0=J/(2h),\qquad
                 K_0^{-1}=2h R_0 J^{-1} R_0^t .                     \tag{12}
$$
Indeed the form on the left equals
$\Re\sum_{z\in E} f(z)g(z)/(2h Q'(z))$ by reflection.
Lagrange interpolation identifies the sum without the factor
$1/(2h)$ with $[c^{-1}]fg/(Q-ih)$, unchanged on dropping $ih$
because $\deg(fg)\le2D-2$.

In this basis $J^{-1}$ is the coefficient matrix of
$$
 B_Q(z,t)=\frac{Q(z)-Q(t)}{z-t}
 =1+\sum_{k=0}^{m-1}\prod_{\ell=k}^{m-1}
                       (P_\ell(z)+P_\ell(t)).
$$
Indeed $[z^{-1}]f(z) B_Q(z,t)/Q(z)=f(t)$, and the last
expression follows by the quadratic recurrence. In particular
$$
 (K_0^{-1})_{jk}=
    h\Re\left(a_j a_k B_Q(U_j,U_k)
        + a_j \bar a_k B_Q(U_j,\bar U_k)\right).                    \tag{13}
$$

### Accuracy after inversion

For each $j$ let $e_j=U_j$ if $\sigma_j=1$, and $\bar U_j$
otherwise. Thus $e_j=X(\xi_j)$ with $\xi_j^D=ih$.
Let $\alpha_{jk}$ be the smaller angle between $\xi_j$
and $\bar\xi_k$. In (13) the diagonal derivative term is
$\sigma_j/2$ on the diagonal. Besides this, at most one
nonzero difference quotient occurs per entry, with modulus
$2h/|e_j-\bar e_k|$. Hence
$$
   \left|(K_0^{-1}-\Sigma/2)_{jk}\right|
                \le \frac{R\sqrt{|X'(\xi_j) X'(\xi_k)|}}
                           {D |e_j-\bar e_k|}
                \le \frac{C_0}{D\min(s,\alpha_{jk})}.
$$
Use disjoint disks about $\xi_j,\bar\xi_k$ of radius
$c_0\min(s,\alpha_{jk})$ and Koebe's quarter theorem.
The angles in each row range over the odd multiples of $\pi/D$
up to $\pi$, with multiplicity at most two.
The absolute row sums are $O(\sqrt D+\log D)$.

Consequently one can replace $\eta$ by $\eta^*$ from (9) in
the inverse equation (11). The cost in $u$ and $v$ in Euclidean
norm is $O(D^{-1/2}\log^{3/2}D)$ by (10). Both vectors have norm
$O(D^{1/4})$ by the bound on $|a_j|$, so the cost in
$\mathcal V$ tends to zero. The signs in $\eta^*$ must match
the choices of $a_j$. They are fixed by
$i\eta_j^*=a_j Q(U_j)\sqrt{g_R'(U_j)}$, continuing the square
root from infinity.

## 7. How far does the change of weights reach?

Here is a test that distinguishes (1) from the desired area using
only the initial Laurent coefficients. In (13) **omit** the real
part to define a complex matrix $T$. The same proof, with the
left $R_0$ in (12) replaced by $(I+iC)R_0$, gives
$$
                  T=(I+iC)K_0^{-1},\qquad T\eta=u+iv.
$$
Compare $T$ with $T^\circ$ from the circular case $Q(c)=c^D$,
keeping the same $R,h,D,\theta_j$. Keep the actual $y_j$ in all
quadratic forms. Match the square roots by
$$
          a^\circ_j=\frac{\sqrt{R/(2D)}}h
               e^{i(\theta_j/2-\pi/4)},\qquad
          a_j=a_j^\circ\sqrt{X'(w_j)},
$$
with the choice from infinity. By (9) the leading vectors agree,
$$
                 \eta_j^*=\sigma_j\sqrt{R\sin\theta_j/D}.
$$
Indeed $\sqrt{1-R^2/w_j^2}$ on the upper semicircle equals
$\sqrt{2\sin\theta_j}\exp(i(\pi/4-\theta_j/2))$.
All the bounds in §§5 and 6 apply also to the circle, where
$X(w)=w$. Consequently $T^\circ\eta^*=h a^\circ+o(1)$ in
Euclidean norm.

Choose **any** $\tau_D=o(D^{-1/2})$. Let $T_{\rm near}$ be
$T^\circ$ plus the entries of $T-T^\circ$ with
$\alpha_{jk}\le\tau_D$, using the angles of §6. Then
$$
      \boxed{\displaystyle
        4\Re\sum_j y_j (T_{\rm near}\eta^*)_j^2
                     \longrightarrow 7/8 .}                       \tag{14}
$$

To see this, set
$$
    S(w,z)=\frac{\sqrt{X'(w)}\sqrt{X'(z)}}{X(w)-X(z)}
                                     -\frac1{w-z}.
$$
For $|z|=R$ it has a removable singularity at $w=z$ with
value zero by Taylor expansion. On $|w-z|=c_0s$, with $c_0$
small and fixed, the two disjoint disks argument of §6 bounds
it by $C_0/s$. Hence for $|w-z|<c_0s$ it is bounded by
$C_0|w-z|/s^2$ using the maximum principle on $S(w,z)/(w-z)$.

In $T-T^\circ$ the diagonal derivative terms cancel. Substituting
the matched square roots in each remaining quotient of (13)
gives an entry of modulus $(R/D)|S(w,z)|$ with $w=w_j$ and
$z=w_k$ or $\bar w_k$, separated in angle by $\alpha_{jk}$.
Thus the retained correction has absolute row and column sums
$O((\tau_D/s)^2)$, counting the odd multiples of $\pi/D$.
Its operator norm tends to zero. Equation (14) follows from the
bounded norm of $h a^\circ$ and the sine calculation of §5.

By contrast the full $T$ gives $a$. There is a strict gap
without using a numerical area estimate. The next coefficient
of $X$ is $-1/4$ at $w^{-2}$ by expanding $P_2^{1/4}$ at
infinity and reverting. Later steps leave it unchanged. Thus
the same circular integral as in §2, keeping just the first two
negative powers in the area theorem, gives
$$
                a\le 1-(1/8)^2-2(1/4)^2=55/64<7/8.                 \tag{15}
$$

## 8. What the evaluation leaves open

The leading vector in (7) is now explicit, and the same vector
can be used for (11) with vanishing error. For (7) its squared
coordinates give a single sine, so only the first harmonics of
$X$ enter the answer. For (11) one must first apply (13).
The remaining quantity is
$$
     4\,(\eta^*)^t K_0^{-1}(Y+CYC)K_0^{-1}\eta^*.
$$
There is a complete cancellation of the binary products on
the exact vector $\eta$. Expand $B_Q(z,t)$ in §6 as a sum of
$B_i(z) B_q(t)$ where $B_i$ is the product of $P_\ell$ over
the set bits of $i$, monic of degree $i$. Each term of $T\eta$
from (13) then has factor
$
          2\eta^t p(B_q)=[c^{D-1}]B_q(c).
$
Only $q=D-1$ survives, with $i=0$. Its left vector is $h a_j$.
This explains why the explicit polynomial inverse by itself
does not evaluate the mixed sum. All the other products
disappear before pairing with the conjugate coordinate.
I have no finite evaluation of the limit of the quadratic form.
Equation (14) shows why treating only the closest pairs as
exceptional would give the wrong answer.

There is also a strict gap on the other side, $a>7/16$.
The main cardioid, parametrized by $\lambda/2-\lambda^2/4$ on
the unit disk, has normalized area $3/8$ by integration.
The period-two disk $|1+c|<1/4$ has area $1/16$ in the same
units. These disjoint open sets are in $M$ by the attracting
cycle criterion, with multipliers $\lambda$ and $4(1+c)$.
Finally $c(c+1)^2+1$ changes sign between $-2$ and $-3/2$.
The critical orbit there has exact period three at a zero, so a
small open neighborhood is also in $M$ by persistence of the
attracting cycle and is disjoint from both sets.

[Exact algebra checks](check_spin.py) include signed sums with
nonreal weights and direct enumeration of positive sums on
conjugate pairs. All asymptotic arguments here are informal.
