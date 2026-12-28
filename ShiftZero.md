# Zeros of the mixed determinant and the ordinary area

Informal proof for review, December 28, 2026. Let $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $D=2^n$ and $a=|M|/\pi$. Our simplest test uses the same target $3$ in every degree. Take $t=(n+1)D$ and $N=9t$. Multiply ordinary monomials of degrees below $N$ by $P_n-3$ and by $P_n-3\zeta$, and take the determinant of their mixed Gaussian inner products. The number of its zeros in $|\zeta|<1$, divided by $t$, tends to $a$. No zero lies on that circle for $n\ge2$. Sections 5 and 7 prove this and give an exact integer sign test. Section 6 gives a version where the counted zeros concentrate at zero.

For the stronger localization result with $P_n$ itself assume
$$
 t/D\longrightarrow\infty,\qquad
 |T|\longrightarrow\infty,\qquad \log|T|=o(D) .
$$
We can take $t=D(n+1)$ and $T=D$. Write $N=\lceil9t\rceil$. In the Gaussian polynomial bases of [Sections](Sections.md) let $A_\zeta$ be multiplication by $P_n/T-\zeta$ on the first $N$ inputs with all $N+D$ outputs. The following is a polynomial in one complex variable of degree at most $N$.
$$
       f_N(\zeta)=\frac{\det(A_1^* A_\zeta)}{\det(A_1^* A_1)} .
$$
We keep the first argument of the determinant fixed when varying the second. The coefficients are rational for the displayed integer choices of $t,T$. Then
$$
 \boxed{\begin{aligned}
    \frac1t\log |f_N(\zeta)|&\longrightarrow a\log|\zeta|
                         &&\text{in local }L^1(\mathbb C),\\
   \frac1t\#\{\zeta:f_N(\zeta)=0,\ |\zeta|<r\}
                      &\longrightarrow a &&(r>0).
 \end{aligned}}                                                       \tag{1}
$$
Zeros count with multiplicity. The same conclusion holds in every fixed bounded domain containing zero, and for the entire function obtained on taking all inputs at each degree. Thus the number in any fixed compact set away from zero is $o(t)$. This leaves the coefficient of the limiting point mass unevaluated.

## 1. A short proof in trace norm

Use the physical Gaussian space with weight $t e^{-t|z|^2} dm(z)$, $dm=dA/\pi$. Let $\mathcal T_h$ denote compression of multiplication by $h$. For $h\in L^1(dm)$ define it by integrating the rank-one orthogonal projections onto normalized coherent vectors against $t h\,dm$. This gives the same sesquilinear form on normalized evaluations and
$$
                   \|\mathcal T_h\|_1\le t\int |h|\,dm ,
$$
where $\|\cdot\|_1$ is the trace norm. Put $\chi=\mathbf1_M$, $Q=P_n/T$, $g=1/(1-Q)$. By Sections §5,
$$
                            \int|g-\chi|\,dm\to0 .
$$
For large $n$ these functions are integrable since $D>2$ and the poles are simple. This is uniform in the angle of $T$.

Let $\Pi$ be the projection onto the range of $A_1$, a subspace of codimension $D$ in the first $N+D$ output monomials. Use $N=\infty$ for the whole Gaussian space, with the closed multiplication map on its natural domain. Let $W$ denote its inverse on the range, extended by zero on the orthogonal complement. Thus $W=-\mathcal T_g\Pi$ since on this range division gives a holomorphic function. For the whole space this equality can be tested first on polynomial multiples, dense in the range. In finite dimension we include the first $N$ inputs back into the full space when writing $W$. In both cases $W$ is trace class for $D>2$.

Let $P$ be the projection onto all $N+D$ outputs, or the identity in the infinite case. We have
$$
 \frac1t\|W+\mathcal T_\chi\|_1
 \le \int |g-\chi|\,dm+\frac Dt+
            \int_M \sqrt{1-\rho_{N+D}(z)/t}\,dm(z)\longrightarrow0.  \tag{2}
$$
Indeed $\mathcal T_\chi$ has norm at most one, while $P-\Pi$ has rank $D$. In the remaining term $\mathcal T_\chi(I-P)$ use the rank-one integral. The squared norm of the discarded part of a normalized coherent vector is the Poisson tail in (2), with $\rho$ defined in Sections §1. This tail tends to zero on $M\subset\{|z|\le2\}$.

The positive contraction $B=\mathcal T_\chi$ has trace $ta$, and
$$
 \frac1t\operatorname{Tr} B^2
       =\iint \chi(z)\chi(w)\,t e^{-t|z-w|^2}\,dm(z)dm(w)\to a .
$$
This follows from approximate identity convergence, or translation continuity in $L^2$. Rounding the eigenvalues at $1/2$ therefore gives an orthogonal projection $P_0$ of rank $m$ satisfying
$$
       \|B-P_0\|_1\le 2\operatorname{Tr} B(I-B)=o(t),\qquad
       m/t\to a,\qquad \|W+P_0\|_1=o(t).                            \tag{3}
$$
No rate of convergence to the boundary is used.

## 2. A comparison valid away from zero

In either case put $f(\zeta)=\det(I-(\zeta-1)W)$, the ordinary determinant on the finite output space when $N$ is finite. In the whole space take the trace-class determinant. In finite dimension its value is exactly $f_N$ by $\det(I+UV)=\det(I+VU)$ and $A_\zeta=A_1-(\zeta-1)I$ with the identity mapping into the output space.

Write $E=\|W+P_0\|_1=o(t)$. Since $I+(\zeta-1)P_0$ has determinant $\zeta^m$ and inverse of norm at most $\max(1,1/|\zeta|)$ for $\zeta\ne0$, factoring it out gives
$$
       v(\zeta)=\log|f(\zeta)|-m\log|\zeta|
                \le |\zeta-1|\max(1,1/|\zeta|)E,\qquad v(1)=0.     \tag{4}
$$
Here we used $|\det(I+K)|\le\exp(\|K\|_1)$. On every compact annulus $A$ away from zero this implies
$$
                         \int_A |v|\,dm\le C_A E .                   \tag{5}
$$
For detail, take a larger connected annulus containing $A$ and $1$ in its interior. By (4), $C E-v$ is nonnegative and superharmonic there for an appropriate constant. Its integral over a small disk about $1$ is at most $C E$ times the area by the mean inequality. Propagate this estimate along a finite chain of equal small disks with consecutive centers at distance less than half their radius, keeping their triples in the annulus. In the central half of each controlled disk some point has value at most eight times the disk average. The mean inequality about that point on twice the radius controls the next disk. Finitely many such chains cover $A$. This proves (5), including the case $E=0$ by the maximum principle.

Since $\Delta\log|f|/(2\pi)$ counts zeros with multiplicity, testing (5) against the Laplacian of a smooth cutoff equal to one near zero gives the count $m+O_r(E)$ in $|\zeta|<r$. More precisely, use nonnegative smooth cutoffs above and below the indicator, constant one close to zero and with supports in a bounded disk. The same argument bounds the number of zeros in compact subsets of the punctured plane by $O_A(E)$.

For completeness, the convergence in (1) extends through zero. The upper bound $\log|f(\zeta)|\le|\zeta-1|\|W\|_1$ is $O(t)$ on $|\zeta|\le2$. By (5) the circular mean at some radius between $1$ and $2$ is bounded below by $-O(t)$. On moving to radius $0<r<1$ the mean can decrease by at most $O(t)\log(2/r)$ by Jensen's formula and the zero count in $|\zeta|<3$. Hence the integral of $t^{-1}|\log|f||$ over the radius $\delta$ disk is $O(\delta^2(1+|\log\delta|))$ uniformly for $0<\delta<1$. This proves the first limit as well.

## 3. Exact evaluation matrices

List the roots of $P_n(x)=\zeta T$ as $x_i$ and the roots for $T$ as $y_i$. Define
$$
    K_N(\zeta)=
       \frac{\det\!\left[\displaystyle\sum_{l<N+D}
                          \frac{(t x_i\bar y_j)^l}{l!}\right]_{i,j=1}^D}
            {\Delta(x)\overline{\Delta(y)}}.
$$
Use derivative evaluations for coincident nodes. Then
$$
                         f_N(\zeta)= K_N(\zeta)/K_N(1) .             \tag{6}
$$
This follows by the complementary minors argument of [Sections](Sections.md) (8) in the two polynomial coefficient matrices separately, with one evaluated at $\zeta T$ and one at $T$. Equivalently polarize that identity by comparing the coefficients of the target and its conjugate as independent variables.

For $N=\infty$ replace each series by $e^{t x_i\bar y_j}$. Indeed for fixed $n,t,T$ the projections onto the ranges of the finite multiplication maps increase strongly to the full range projection by the polynomial core. Thus $W_N\to W_\infty$ in trace norm because $W_N=W_\infty\Pi_N$ with $\Pi_N$ the corresponding range projection. Determinants converge, and the kernels on the right converge with all divided differences, proving the assertion. In particular the zero law also applies at targets where roots collide.

Equation (1) holds for every sequence in the stated regime. In particular, for the nonzero eigenvalues $\mu_j$ of $W$ counted algebraically,
$$
             \frac1t\sum_j|\mu_j|\longrightarrow a,\qquad
 \frac1t\sum_{|\mu_j+1|\ge\epsilon}|\mu_j|\longrightarrow0
                                                \quad(\epsilon>0).   \tag{7}
$$
To see these consequences, the zeros are $1+1/\mu_j$. The proportion in an arbitrarily small disk about zero, normalized by $t$, tends to $a$. These zeros correspond to eigenvalues arbitrarily close to $-1$. The sum of the moduli of all eigenvalues is bounded by the trace norm, which is $ta+o(t)$ by (3). Taking arbitrarily small disks proves both limits.

## 4. The integer count in Layers at arbitrary growing scales

The trace estimate (2) also extends the integer law of [Layers](Layers.md) (2) to the full regime above. Here $N=\infty$ and $E_j$ is the $j$th orthogonal layer for powers of $Q-1$ as in Layers. Denote the diagonal block part by $\mathcal D(X)=\sum_j E_j X E_j$. This operation contracts the trace norm by duality against the diagonal blocks of bounded operators.

We first control the off-diagonal part of $B$. Let $P_{<j}=\sum_{i<j}E_i$ and extend this projection by zero to ambient Gaussian $L^2$. For compactly supported Lipschitz $h$,
$$
    \|[h,P_{<j}]\|_{\rm HS}^2
       \le \operatorname{Lip}(h)^2\|[z,P_{<j}]\|_{\rm HS}^2
       = 2\operatorname{Lip}(h)^2 jD/t.
$$
The inequality follows from the integral kernel. The two off-diagonal blocks for multiplication by $z$ have equal squared norms by normality and the trace identity on the finite compression. The block mapping from the range of the projection has squared norm $jD/t$ by [AllPowers](AllPowers.md) §1 because $z$ preserves holomorphic functions.

Set $K=\lceil4t/D\rceil$ and $P=P_{<K+1}$. Subtracting consecutive commutators and summing the squares gives
$$
 \sum_{j=0}^K\|(I-E_j)\mathcal T_h E_j\|_{\rm HS}^2
                   \le C_h (K+1)^2 D/t=o(t).
$$
The same $o(t)$ estimate holds with $B$ by Lipschitz approximation in $L^2(dm)$ and $\|\mathcal T_h-B\|_{\rm HS}^2\le t\int|h-\chi|^2dm$ from the projection inequality. Multiplying the square root by $\sqrt{(K+1)D}$ bounds $\|(B-\mathcal D B)P\|_1$ by $o(t)$.

For $j>K$ the Hölder estimate at the end of Layers §3 gives $\|W E_j\|\le |T|(et/(jD))^{D/2}$. Thus $\|W(I-P)\|_1=o(t)$ by summation with the rank bound $D$. Equation (2) gives the same for $B(I-P)$. This proves $\|B-\mathcal D B\|_1=o(t)$ and therefore $\|\mathcal D W+B\|_1=o(t)$. In particular the complex zero law in §2 holds also for the direct sum of diagonal blocks.

The positive contraction $B'=\mathcal D B$ has $\operatorname{Tr}(B'-(B')^2)=o(t)$ by the trace norm estimate. Round it above $1/2$ to get a projection $P'$ at trace distance $o(t)$. Let $A=-\Re\mathcal D W$. The difference between the count above $1/2$ for $A$ and the rank of $P'$ on a given block is at most $2\|E_j(A-P')E_j\|_1$, by intersecting the larger spectral subspace with the orthogonal complement of the smaller. Thus for the integers $r_j$ of Layers, with $r_0=0$,
$$
     \sum_j|r_j-\operatorname{Tr} E_j B E_j|=o(t),\qquad
                    \frac1t\sum_j r_j\to a .                        \tag{8}
$$
All counts for $j>K$ vanish by the norm estimate there.

## 5. Fixed targets suffice

In fact there is no need to send the target to infinity for the zero count or for (8). Use $t/D\to\infty$ as above. Let $T$ vary in a fixed compact subset of $|T|>2$ and use either the finite $N$ above or $N=\infty$. For each fixed $S>2$,
$$
       \boxed{\displaystyle
          \frac1t\#\{Y: f_N(Y/T)=0,\ |Y|<S\}\longrightarrow a .}     \tag{9}
$$
The same holds for a closed disk. The count (8) for diagonal blocks holds for these fixed targets as well. In particular one can simply use $T=S=3$ for every degree.

First, uniformly for such $T$,
$$
                 \int_{\mathbb C\setminus M}|g|\,dm\to0 .
$$
The only change from the proof in Sections §5 is the pole estimate. All critical values of $P_n$ have modulus at most two by [UnitLogs](UnitLogs.md) §1. Thus each disk of sufficiently small fixed radius about $T$ has $D$ disjoint holomorphic inverse branches. Their images stay in a common fixed disk by escape. The sum of squared absolute derivatives is subharmonic with bounded integral there. The mean value estimate bounds this sum uniformly on the disk of half the radius. Changing variables gives a uniform $O(\delta)$ bound for the integral of $|g|$ on $|P_n-T|<\delta$. Away from these disks, bounded convergence on compact sets outside $M$ and the escape tail apply.

On $M$, $g$ is bounded uniformly and takes values in the closed disk
$$
       \mathcal B_T=\{T/(T-u): |u|\le2\} .
$$
This is a disk because the pole of the fractional linear map is outside $|u|\le2$. Its leftmost real part is $|T|/(|T|+2)>1/2$. The same argument as for (2) therefore gives
$$
                         \|W+\mathcal T_{\chi g}\|_1=o(t).           \tag{10}
$$

To prove (9), compress to the rank $m$ space of $P_0$ in (3), and put
$$
  K=P_0 B P_0,\qquad
  A=K^{-1/2} P_0 \mathcal T_{\chi g} P_0 K^{-1/2}
$$
on that space. Every unit-vector expectation of $A$ is an average of $g$ on $M$ with a probability weight. Thus its numerical range lies in $\mathcal B_T$. Extending by zero, we have
$$
                       \|W+A\|_1=o(t).
$$
Indeed in the coherent integral for $\mathcal T_{\chi g}$ either omitted factor $I-P_0$ costs at most
$C\sqrt{\operatorname{Tr}(I-P_0)B\cdot\operatorname{Tr}B}=o(t)$
by Cauchy-Schwarz. On the retained space $1/2<K\le1$ and $\|I-K\|_1=o(t)$, so inserting the inverse square roots costs $o(t)$ as well.

The reference polynomial $b(Y)=\det(I+(Y/T-1)A)$ has degree $m$ with all zeros in $|Y|\le2$, since every eigenvalue lies in $\mathcal B_T$. Moreover the operator inside is uniformly invertible on compact subsets of $|Y|>2$. For a unit vector in the retained subspace, its expectation has the form
$$
                  1+(Y/T-1)\frac{T}{T-u}=\frac{Y-u}{T-u}
                           \qquad(|u|\le2),
$$
uniformly bounded away from zero there. On the complementary subspace the operator is identity.

Consequently $\log|f_N(Y/T)|-\log|b(Y)|$ is subharmonic in $|Y|>2$, vanishes at $Y=T$ and is bounded above by $o(t)$ on compact subsets of this exterior by the factorization in (4). The disk argument of (5) applies uniformly since $T$ stays in a compact subset of this connected domain. Testing with cutoffs whose Laplacians are supported outside $|Y|\le2$ proves (9).

For (8) with $T$ fixed, use
$$
      c B\le\Re\mathcal T_{\chi g}\le C B,\qquad c>1/2.
$$
By (10) and the tail bound on $W$, the trace of $B$ on the tail after $K$ layers in §4 is $o(t)$. This suffices in the argument there, since $\|B(I-P)\|_1\le(\operatorname{Tr} B\cdot\operatorname{Tr}(I-P)B)^{1/2}$. The diagonal part $B'$ of $B$ is thus still at trace distance $o(t)$ from its rounded projection $P'$. The Hermitian part $A'=-\Re\mathcal D W$ lies between
$c B'+F$ and $C B'+F$ for the same Hermitian error $F$ of trace norm $o(t)$. Replacing $B'$ by $P'$ in both comparisons costs $o(t)$ in trace norm. On each layer, an excess in count for $A'$ over $\operatorname{rank}P'$ costs at least $1/2$ in the upper error trace norm per dimension, by testing on the kernel of $P'$. A shortfall costs at least $c-1/2$ per dimension in the lower error, by testing on the range. Summing proves (8).

## 6. A fixed shift with concentration at the origin

One can have both the fixed comparison target and the point mass at zero. In the same construction replace $P_n$ by the collision polynomial
$$
      C=P_{m+k}-P_m,\qquad D=2^{m+k},\qquad T=5 .
$$
Take $m\to\infty$ and $k$ eventually divisible by every fixed positive integer, for example $m=k=j!$. Now (1) holds with this fixed integer shift, and the roots counted by the limit are already inside every fixed positive target radius.

Indeed all roots of $C$ are in $M$ by equality of two critical orbit values, and $|C|\le4$ on $M$. All critical values of $C$ therefore have modulus at most four by the same connected-sublevel argument as for $P_n$. Explicitly, at every regular radius above four each component of the open polynomial sublevel maps properly onto the disk and contains a root. All roots are on one connected subset $M$ of this sublevel. The sublevel has no holes by the maximum modulus principle and is thus a disk up to conformal equivalence. Riemann-Hurwitz gives $D-1$ critical points inside, counted with multiplicity. Decrease these regular radii to four. Thus the fixed-size inverse branch argument of §5 applies near $T=5$. The roots lie in $|z|\le2$, so on $|z|>4$ we have $|C(z)|\ge(|z|-2)^D$.

Off $M$, $|C|\to\infty$ by escape. On $M$ we have $C\to0$ almost everywhere. In fact the [joint Lean theorem](swarm/exceptional/ZeroExceptional.lean) removes the nonattracting parameters up to a null set. Once the period divides $k$, both marks approach the same phase of the attracting orbit, uniformly over the finitely many phases at a given parameter. As $|5/(5-C)|\le5$ there, dominated convergence on $M$ and the exterior estimate prove
$$
                 \int\left|\frac{5}{5-C}-\mathbf1_M\right|dm\to0 .
$$
This suffices for §§1 to 4. No derivative estimate at the collision roots themselves is needed.

## 7. Integer signs with no singular pivots

Take $P=P_n$, $T=3$, or use the collision polynomial in §6 with $T=5$. Write $D=2^d$, $d\ge2$. Take any positive integer multiple $t$ of $D$ and any finite $N\ge1$. Write $B_Y$ for the ordinary monomial matrix of multiplication by $P-Y$, and put
$$
 h_i=\frac{i!}{t^i},\qquad
 L=\prod_{j=D}^{D+N-1}\operatorname{oddpart}(j!),\qquad
 F(z)=L\,\frac{\det(B_T^\top\operatorname{diag}(h_i)B_{Tz})}
                             {\prod_{j=D}^{D+N-1}h_j} .
$$
Here $\operatorname{oddpart}$ removes all factors of two. We have $F(1)>0$ and $f_N(z)=F(z)/F(1)$, since basis changes and common scalars cancel. Both polynomials $P$ are monic and integral with zero constant coefficient and coefficient $D/2$ in degree $D-1$. Thus $F$ has degree $N$, since the highest term uses the first $N$ rows and has coefficient $L T^{2N}\prod_{i<N}(h_i/h_{i+D})$. Write $F(z)=\sum a_l z^l$. Then
$$
  F\in\mathbb Z[z],\qquad a_0\equiv L\pmod{2^{d-1}},\qquad
  2^{bl}\mid a_l\quad(1\le l\le N),\qquad
  b=(d-1)(D-\lceil\sqrt D\rceil).                                \tag{11}
$$

Indeed the last $N$ rows in the Cauchy-Binet expansion contribute $L$. For any other term pair the $q$ omitted rows $j\ge D$ with the $q$ newly included rows $i<D$. Each weight ratio $h_i/h_j=t^{j-i}i!/j!$ has odd denominator dividing $\operatorname{oddpart}(j!)$. Its exponent of two is at least
$$
 (d-1)(j-i)+s_2(j)-s_2(i)\ \ge\ (d-1)(j-i-1)
$$
by the factorial valuation formula with binary digit sum $s_2$. The omitted rows are distinct, so $L$ clears all denominators. If every gap is one then the only replacement is $D$ by $D-1$ and both minors are $D/2$, by triangular expansion. This proves the constant congruence.

Put $s=\sum(j-i)$. Distinct rows give $s\ge q^2$ by using the closest possible rows on the two sides. In the second minor the sum of row indices less the sum of column indices is $ND-s$. Each occurrence of $z$ uses a diagonal entry, and every other entry has index difference at most $D$. Thus $s\ge Dl$ in a term of degree $l$. For $l\ge1$ the valuation is at least $(d-1)(s-q)\ge(d-1)(s-\sqrt s)\ge bl$, proving (11).

Define $F^\#(z)=z^N F(1/z)$. As $F\equiv1$ and $F^\#\equiv z^N$ modulo two, their Sylvester determinant is odd. Indeed the rows formed by shifts through $N-1$ give the coordinate vectors modulo two. There are no reciprocal pairs of roots and, since coefficients are real, no unit-circle zeros.

Form the Schur-Cohn matrix and its leading principal minors
$$
 S_{ij}=[x^i y^j]\frac{F(x)F(y)-F^\#(x)F^\#(y)}{1-xy},
 \quad 0\le i,j<N,\qquad
 \delta_l=\det S_{[0,l),[0,l)},\quad \delta_0=1 .
$$
Then $S$ is symmetric and integral and $S\equiv I\bmod2$. In particular **every $\delta_l$ is odd**. The exact disk count is
$$
 k=\#\{z:F(z)=0,\ |z|<1\}
   =\#\{1\le l\le N:\delta_l\delta_{l-1}<0\}.                      \tag{12}
$$
To check the sign, factor $F$ into complex linear factors. Use conjugate reversal on the individual factors and take $y=\bar w$, conjugating the second polynomial evaluation. For $z-\lambda$ the quotient defining the kernel is the constant $|\lambda|^2-1$. For a product $uv$ the kernel is the sum of the kernel for $u$ multiplied by $v(z)\overline{v(w)}$ and the kernel for $v$ multiplied by $u^\#(z)\overline{u^\#(w)}$. Thus $S$ is a sum of $N$ rank-one forms with signs given by $|\lambda|^2-1$. Their vectors form a basis by invertibility. The negative index counts the interior roots, including all multiplicities. Elimination without exchanges gives diagonal entries $\delta_l/\delta_{l-1}$, proving (12).

In particular with $t=(d+1)D$ and $N=9t$ we have $k/t\to a$ in either construction. The signs in (12) are exact. Their asymptotic distribution is still unknown independently of the area.

## 8. Sampling signs without computing principal minors

There is also a version using only evaluations of $F$. Set $t=(d+1)D$, $N=9t$, $J=N/2$ and
$$
     s_j=\operatorname{sgn}\Re F(e^{\pi i j/J}),\qquad 0\le j\le J .
$$
Then each $s_j$ is nonzero and
$$
              \frac1t\#\{j<J:s_{j+1}\ne s_j\}\longrightarrow a .     \tag{13}
$$
For a root of unity $\omega$, $F(\omega)+F(\omega^{-1})$ differs from $2a_0$ by four times an algebraic integer by (11), so it cannot vanish.

Here are details of the sampling error. The elementary bounds $1/16\le a\le1$ follow from the invariant disk of radius $1/2$ at $|c|\le1/4$ and the area theorem for the normalized exterior map of $M$. By (9), or (1) for §6, the roots of $F$ split into $at+o(t)$ roots of modulus at most $3/4$, $(9-a)t+o(t)$ roots of modulus at least $1024$, and $o(t)$ others. For a continuous argument $\psi(\theta)$ of $F(e^{i\theta})$, the contribution of one root $\lambda$ to its derivative is
$$
      \Re\frac{e^{i\theta}}{e^{i\theta}-\lambda}
          =\frac12+\frac{1-|\lambda|^2}{2|e^{i\theta}-\lambda|^2}.
$$
For the first group it is between $4/7$ and $4$, and for the second it has absolute value at most $1/1023$. The integral of its absolute value over the circle is at most $2\pi$ for every root, by the Poisson integral. Thus the sum of the first two groups lies between $t/50$ and $41t/10$ for large $d$, and the remaining terms have $L^1$ norm $o(t)$.

The contribution of the first two groups to each argument increment stays inside $(0,\pi)$ with fixed margins. Consequently all but $o(t)$ steps have $0<\Delta\psi<\pi$, and the total absolute increment on exceptional steps is $o(t)$. On ordinary steps the increase in $\lfloor\psi/\pi+1/2\rfloor$ equals the sign-change indicator. The total discrepancy on exceptional steps is $o(t)$, since it is bounded by $2+|\Delta\psi|/\pi$ per step. Real coefficients give total argument increase $\pi k$ on the upper semicircle. This proves (13).

For rational tests let $L_1=3t+1$ and sample
$$
       z_j=(L_1+ij)/(L_1-ij),\quad 0\le j\le L_1,
$$
then $-\bar z_j$ in reverse order without repeating the midpoint. The angular steps lie in $[1/L_1,2/L_1]$, so the same proof works. Both coordinates have odd denominators in lowest terms, since $L_1$ is odd and a factor two cancels when $j$ is odd. By (11) $\Re F(z_j)$ has odd numerator in lowest terms, and likewise on the second half. Thus the limiting sign count can also use a grid entirely in the Gaussian rationals.

In §6 the proof gives the sharper $\int_0^{2\pi}|\psi'(\theta)-at|\,d\theta=o(t)$ by taking arbitrarily small inner and arbitrarily large outer radii. A summation of these oscillations directly from the quadratic recursion would supply the missing value. Neither the congruences nor the concentration alone give this summation.

[Exact symbolic checks](check_directional.py) include the integer normalization, the pivots, and a comparison with a separate half-plane count after a Cayley transform.
