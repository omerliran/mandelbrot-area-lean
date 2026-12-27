# A positive real transition for the collision polynomials

Informal argument, December 27. Here is a family of finite determinants built directly from the [two root sums](CollisionRoots.md). Write $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$, $dm=dA/\pi$, $a=m(M)$, and take
$$
        F=P_m-P_{m-k},\qquad B=z\prod_{j<m}P_j,\qquad \lambda=m\log 2
$$
where $k=o(m)$ is eventually divisible by every fixed positive integer. We can alternatively use
$$
              F=P_m-D^2,\qquad B=P_m-D,\qquad \lambda=\log D.
$$
In either case we know $(J(F)-J(B))/(2\lambda)\to a$ where $J(Q)=\sum_{Q(x)=0}|x|^2$ including multiplicities.

For a monic integer polynomial $Q=\sum q_j z^j$ of degree $D$, take $N=D^2$ and form the $(D+N)\times N$ coefficient matrix $A_Q$ of $Q,zQ,\ldots,z^{N-1}Q$, numbering from 0. Thus its entries are $q_{i-j}$ with missing coefficients zero. Set
$$
     Y_Q(s)=\sum_{|I|=N}
          \det(A_Q[I,:])^2
          \left(\prod_{i\in I}i!\right)
          s^{ND+N(N-1)/2-\sum_{i\in I}i}.
$$
These are ordinary polynomials with nonnegative integer coefficients, constant term $\prod_{i=0}^{N-1}(D+i)!$ and degree at most $ND$. We show that for $t>0$
$$
      \boxed{\qquad
        \lim_{m\to\infty}\frac1{2tD\lambda}
              \log\frac{Y_F(tD)}{Y_B(tD)}=b(t).
        \qquad}                                                     \tag{1}
$$
The same nondecreasing continuous function works for both pairs, with the following properties. Put $t_-=(1+2^{-20})/e$. Then
$$
 \begin{aligned}
       b(t)&=0 &&(0<t\le t_-),\\
       0\le b(t)&<a,\qquad
       0<a-b(t)<1/t &&(0<t<\infty),\\
       a-b(t)&=o(1/t),\qquad a-b(t)\gtrsim t^{-2} &&(t\to\infty).
 \end{aligned}                                                       \tag{2}
$$
Thus there is a genuine end of the zero interval in $[t_-,1/a)$, and the later values increase in the weak sense to the requested area. Unlike [the two-minor profile](TwoMinors.md), this profile stays below the answer. We also prove the following obstruction for the shifted pair.

* The polynomials agree to order $D-1$ at zero. On each closed subinterval of $(0,t_-]$ the ratio in (1) is $1+O(e^{-cD})$.
* In **every** fixed complex neighborhood of the real segment $[t_-,16/7]$ in the $t$ variable the ratio has at least $c D/\log D$ distinct zeros or poles for all sufficiently large $m$, even after cancellation.

The second assertion locates a set of accumulation on the positive real axis, without identifying every accumulation point or asserting that any finite zero is positive real. The transition prevents analytic continuation of the zero germ from determining the limiting function. These statements do not supply a finite evaluation of $a$.

## 1. The region seen by the determinant

Let $G$ be the Green function of the exterior of $M$ extended by zero and $\mu=\Delta G/(2\pi)$ its harmonic measure from infinity. Thus $G$ is the log potential of $\mu$. For $t>0$ put
$$
     v_t(z)=t|z|^2/2-G(z),\qquad
     p_t=\sup\{u:u\text{ subharmonic on }\mathbb C,\ u\le v_t\},
     \qquad h_t=v_t-p_t,\qquad \Omega_t=\{h_t>0\}.
$$
The formula for the limit in (1) will be
$$
                        b(t)=m(M\setminus\Omega_t).                  \tag{3}
$$

We give the needed facts about the envelope. Smooth $\mu$ by convolution with uniform probability on the disk of radius $t^{-1/2}$, obtaining $\beta\le t\,dm$. Its log potential $U^\beta$ dominates $G$ by the submean property and coincides with it outside the closed $t^{-1/2}$-neighborhood of $\partial M$. Thus $t|z|^2/2-U^\beta$ is admissible, so $h_t$ is bounded and supported in this neighborhood.

In fact $p_t$ is continuous. The function $G$ has a global modulus of continuity $\omega$, by continuity on compact sets and the exterior expansion. For any admissible $u$, so is
$$
          u(z+y)-t\Re(z\bar y)-t|y|^2/2-\omega(|y|).
$$
Take the supremum and then reverse the translation. Taking the supremum in the submean inequality now shows $p_t$ is itself admissible. On $\Omega_t$ it is harmonic, by harmonic replacement on small disks where the gap exceeds the oscillation of $p_t$.

On the contact set $\{h_t=0\}$ the measure $\Delta(p_t+G)/(2\pi)$ is dominated by $t\,dm$. Indeed $\max(p_t+G,t|z|^2/2-\epsilon)$ converges uniformly to $t|z|^2/2$ and equals $p_t+G$ on a neighborhood of contact. Use nonnegative tests against the Laplacians. Therefore $\mu$ gives no mass to contact by [zero boundary area](swarm/exceptional/ZeroExceptional.lean). Also the nonnegative measure
$$
         \eta=t\,dm-\Delta p_t/(2\pi)
                  =\mu+\Delta h_t/(2\pi)
$$
is dominated by $t\,dm$ everywhere and equals it on $\Omega_t$. It vanishes almost everywhere on contact. Indeed off $\partial M$ the nonnegative function $h_t$ has Laplacian $2\pi\eta$ with bounded density. At a zero its disk averages are $O(r^2)$ by Jensen, and so is its supremum on a disk of half the radius by the submean property. At a density point of the zero set the disk averages are consequently $o(r^2)$, implying $\eta(B(z,r/2))=o(r^2)$ by Jensen again. Differentiation gives the assertion.

In particular $\eta=t\mathbf1_{\Omega_t}\,dm$ has mass one by compact support of $h_t$, and
$$
                 m(\Omega_t)=1/t,\qquad
                 \Delta h_t/(2\pi)=t\mathbf1_{\Omega_t}\,dm-\mu.     \tag{4}
$$
Adding $(t'-t)|z|^2/2$ to $p_t$ gives an admissible competitor at $t'>t$, so $h_{t'}\le h_t$. Hence the right side of (3) is nondecreasing and its change is at most $|1/t-1/t'|$.

## 2. A rank count that forces the whole limiting density

Put $s=tD$. Give polynomials the inner product with measure $e^{-s|z|^2}dm(z)$. In the space of polynomials of degree $<D+N$ let $E_Q$ be the subspace of multiples of $Q$, of dimension $N$. For any subspace $E$ write
$$
         K_E(z)=e^{-s|z|^2}\sum_i |f_i(z)|^2
$$
in an orthonormal basis of $E$. Its integral is $\dim E$. Write $K$ for the full space and $K_Q$ for $E_Q$. The monomial formula gives
$$
     0\le K_Q(z)\le K(z)=s e^{-s|z|^2}
             \sum_{i=0}^{D+N-1}\frac{(s|z|^2)^i}{i!}\le s,
         \qquad\int (K-K_Q)\,dm=D .                                 \tag{5}
$$
On fixed disks $K/s\to1$ uniformly by the Poisson tail estimate.

For both pairs of inputs and either $Q$ we have
$$
       D^{-1}\log|Q|\longrightarrow G\quad\text{in local }L^1,
       \qquad D^{-1}\log|Q|\le G+o(1)
$$
with uniform upper error on compact sets. For the collision pair these are the estimates in [CollisionRoots, §§5–6](CollisionRoots.md). For the shifted pair see [SymmetricRoots, §6](SymmetricRoots.md). In particular the same estimates and the component calculation there or in CollisionRoots give
$$
      f_m=\lambda^{-1}\log|F/B|\longrightarrow\mathbf1_M
                                     \quad\text{in local }L^1.       \tag{6}
$$

We claim that $K_Q/s$ is exponentially small in $D$ on each compact subset of $\Omega_t$. Divide the basis vectors for $E_Q$ by $Q$, and form the entire-plane subharmonic function
$$
             u_D=\frac1{2D}\log\left(\frac1s
                               \sum_i |f_i/Q|^2\right).
$$
The upper bound in (5) gives $u_D\le t|z|^2/2-D^{-1}\log|Q|$. In particular these functions are locally uniformly bounded above by submean and the local $L^1$ estimate. Every locally upper regularized upper limit is at most $p_t$. To spell this out, the upper regularization of the supremum over $D$ beyond any fixed index is subharmonic by the submean inequality. These regularizations decrease to a subharmonic function or to $-\infty$. For a sequence of points tending to $z$ and indices tending to infinity, the submean inequality bounds the upper limit by the disk average of $v_t$ around $z$ at any fixed radius, by the $L^1$ convergence of the upper bounds. Shrinking the radius gives $v_t(z)$, hence the regularized limit is admissible or $-\infty$. Consequently on compact subsets of the open gap,
$$
     \frac1{2D}\log(K_Q/s)=u_D+D^{-1}\log|Q|-t|z|^2/2
$$
is eventually bounded above by a strictly negative constant. This also holds uniformly for $t$ in a compact positive interval on any fixed compact set in the gap at the largest parameter. Otherwise extract a sequence with $t$ converging in the interval and apply the same proof at its limit, using nesting in §1.

It follows that $(K-K_Q)/s\to1$ on $\Omega_t$. Its total integral is $1/t$ by (5), **exactly** the area of $\Omega_t$ by (4). Thus
$$
       (K-K_Q)/s\to \mathbf1_{\Omega_t}
                      \quad\text{in } L^1(\mathbb C,dm).             \tag{7}
$$
This avoids any boundary regularity assumption on the unknown region $\Omega_t$.

## 3. Comparing two polynomial weights

Let $Z_Q$ be the Gram determinant for the basis $Q,zQ,\ldots,z^{N-1}Q$. Since the squared norm of $z^i$ is $i!s^{-i-1}$, Cauchy–Binet gives
$$
               Z_Q=s^{-ND-N(N+1)/2}Y_Q(s).
$$
Interpolate the squared weights from $|B|^2$ to $|F|^2$ by $|B|^{2(1-u)}|F|^{2u}$ with $0\le u\le1$, using the first $N$ monomials and the same Gaussian. The logarithm of the resulting Gram determinant is convex in $u$. Indeed the determinant is the integral of the absolute square of the Vandermonde times the $N$ product weights divided by $N!$, by expansion. Apply Hölder. Differentiating the determinant at either endpoint gives the trace of the inverse Gram matrix times the differentiated Gram matrix, or equivalently the integral of $2\lambda f_m$ against $K_Q$ there. All log singularities here are locally integrable and the tails have Gaussian decay for each fixed size. Thus
$$
       \int f_m K_B/s\,dm
           \le\frac{\log(Y_F(s)/Y_B(s))}{2s\lambda}
           \le\int f_m K_F/s\,dm .                                  \tag{8}
$$
On $|z|\le4$ the endpoint integrals converge to (3) by (5)–(7). Outside, the angular mean of $\log|F/B|$ is zero since the two polynomials are monic of equal degree with all roots in $|z|<4$ for large $m$. There $\log|F/B|$ is uniformly bounded. Indeed for $|z|\ge4$ the $P_i$ grow at least as fast as $2(|z|/2)^{2^i}$ and
$$
        \frac{P_m}{B}=\prod_{i=0}^{m-1}(1+z/P_i^2)
$$
by telescoping, with uniformly summable log moduli. The other factors or the shifted comparison are immediate from growth. Thus the radial $K$ contributes zero outside, and replacing it with $K_Q$ costs $O(1/(t\lambda))$ by (5). This proves (1).

The proof also applies for $t=t_m\to\infty$, $t_m=o(D)$, with answer $a$ directly. Indeed no envelope argument is needed then, as the whole integral of $(K-K_Q)/s$ is $1/t_m$ and $K/s\to1$ on bounded disks. Use (6) and (8).

## 4. A strict improvement of the circular test

The gap contains the whole of $M$ for $0<t\le t_-$. For any $z\in M$ apply the submean inequality to $p_t$ composed with a holomorphic disk $f$ centered at $z$. Writing angular means as $\langle\cdot\rangle$, we get
$$
            h_t(z)\ge \langle G(f)\rangle
                              -\frac t2\langle |f-z|^2\rangle.
$$
The circle $z+rw$ gives at least $\log r-tr^2/2$, since $G$ is the log potential of a probability. With $r=\sqrt e$ this suffices up to $t<1/e$. To pass it, the first two complex moments of the actual center law are useful.

For $x$ sampled from $\mu$ set $X=(x-z)/r$. We have $\mathbb E x=-1/2$ and $\mathbb E(x+1/2)^2=1/4$ by Newton sums and weak convergence of the centers, as in [DerivativeArc, §1](DerivativeArc.md) and [SplitCenters, §2](SplitCenters.md). One of $j=1,2$ satisfies $|\mathbb E X^j|\ge1/16$. Indeed use $j=1$ if $|z+1/2|\ge1/4$ and $j=2$ otherwise. Choose $|\alpha|=\epsilon=2^{-16}$ so that $\alpha\mathbb E X^j$ is positive real. Use
$$
                      f(w)=z+r(w+\alpha w^{j+1}).
$$
For each $|X|\le4/r<5/2$ the equation $v+\alpha v^{j+1}=X$ has a unique solution in $|v|<3$ by Rouché. Factoring out $w-v$ leaves constant term $1+\alpha v^j$ in the quotient. Jensen therefore gives
$$
 \left\langle\log|w+\alpha w^{j+1}-X|\right\rangle
        \ge \log|1+\alpha v^j|
        \ge\Re(\alpha X^j)-243\epsilon^2 .
$$
Indeed $|v-X|\le27\epsilon$, $|v^j-X^j|\le162\epsilon$ and the log remainder costs at most $81\epsilon^2$. The integrated lower bound is at least $\epsilon/20$. Consequently
$$
           h_t(z)\ge\frac12+\frac{\epsilon}{20}
                                  -\frac{te}2(1+\epsilon^2)>0
           \qquad (t\le(1+\epsilon/16)/e=t_-).
$$
This proves the first assertion of (2), with a uniform positive gap.

At every finite $t$, $\Omega_t$ is open and carries all of $\mu$ by §1. It therefore meets the exterior. It also contains a center by weak convergence of the center measures, hence meets the interior. This proves both strict inequalities for $a-b(t)$ in (2).

## 5. The error at the large end

For clarity, (4) leads to the same localization estimate as [TwoMinors, §6](TwoMinors.md#6-localizing-the-missing-area). We include the reduction. Given $\varepsilon>0$ take the decomposition $\mu=\mu_g+\mu_b$ there with $\|\mu_b\|\le\varepsilon$. By the covering argument there, based on [Graczyk and Świątek, Theorem 2](https://arxiv.org/pdf/1904.09434#page=6), one may smooth $\mu_g$ by disk probability at radius $r=(C_0/t)^{1/(1+4\gamma)}$ with small fixed $\gamma>0$ to obtain
$$
      \beta\le(t/2)\,dm,\qquad
      t\,m(M\cap F_r)=o(1),\qquad
      F_r=\{z:\operatorname{dist}(z,\operatorname{supp}\mu_g)\le r\}.
$$
Let $g=U^\beta-U^{\mu_g}\ge0$, zero outside $F_r$. For $v=h_t-g$, the positive part satisfies
$$
       \Delta(v_+)/(2\pi)
             \ge\mathbf1_{\{v>0\}}\big((t/2)\,dm-\mu_b\big).
$$
Indeed $\{v>0\}\subset\Omega_t$ and (4) gives this lower bound there. The global assertion follows by smooth convex approximation of the positive part as in the cited argument. The left side has integral zero by compact support. Thus $t\,m(\Omega_t\setminus F_r)\le2\varepsilon$. Sending $t$ to infinity and then $\varepsilon$ to zero proves the last part of (2).

## 6. Uncancelled zeros or poles at a positive real scale

Take the shifted pair. In each term of a nonzero minor in $Y_Q$ the sum of offsets from the leading coefficient of $Q$ is exactly the exponent of $s$ assigned to that minor. Hence no power below $D$ can involve the constant coefficient of $Q$. The two polynomials agree through degree $D-1$.

Write $R_D(t)=Y_F(tD)/Y_B(tD)$. For any closed interval $I\subset(0,t_-]$, choose an open neighborhood of $M$ with compact closure in $\Omega_{t_-}$. There $K_F/s$ and $K_B/s$ are exponentially small in $D$ uniformly on $I$, by §2. On the rest of $|z|\le4$, the orbit estimate and a positive lower bound on $G$ give $|\log|F/B||\le C e^{-cD}$. The same bound holds for $|z|>4$ by the elementary growth estimate. Since $\int K_Q\,dm=N=D^2$, (6) and (8) now give
$$
                 \sup_{t\in I}|\log R_D(t)|\le C_I e^{-c_I D}.       \tag{9}
$$

Let $T=16/7$. By the main cardioid and the period-two disk $a\ge7/16$, so $b(T)>0$ by (2). We prove the zero or pole count in any prescribed open neighborhood of $[t_-,T]$. Choose a fixed small $d>0$ such that the closed complex $3d$-neighborhood of $[t_--2d,T]$ lies there and avoids zero. Write $E=[t_--2d,T]$. On this real interval $R_D$ is positive. Set
$$
                     f=R_D'/R_D .
$$
We have $|f|+|f'|\le C D^6$ on $E$. Indeed the first two derivatives of the logarithm of each polynomial in $\log t$ are the mean and variance of the exponents under weights proportional to the positive monomials, and the degrees are at most $D^3$. In particular $|f|\le C D^3$. By real finite differences applied to (9) and the $f'$ bound, we have $|f|\le e^{-cD}$ on a fixed nondegenerate closed interval $I_0$ in the interior of $[t_--2d,t_-]$.

Let $p$ be the monic polynomial with one simple zero for each distinct zero or pole of the reduced ratio in the closed $2d$-neighborhood of $E$. Write $l=\deg p$. On the open $d$-neighborhood of $E$, $p f$ is holomorphic with modulus at most $C^{l+1}D^3$. This follows from the simple partial fractions of the logarithmic derivative, since the total absolute multiplicity is at most $2D^3$. On $I_0$ the bound improves to $C^l e^{-cD}$. Thus
$$
                   \sup_{[t_-,T]} |pf|\le C_1^{l+1}D^3 e^{-c_1 D}.           \tag{10}
$$
For example, apply the subharmonic maximum principle to $\log|pf|$ on the $d$-neighborhood slit along $I_0$. Harmonic measure of the slit is bounded below by a positive constant on the compact real interval from $t_-$ to $T$. The slit has positive harmonic measure by comparison on a small half disk over its interior and positivity propagates by the minimum principle.

Delete from $[t_-,T]$ the portions within distance $D^{-7}$ of any of the $l$ points used for $p$. Since $l\le2D^3$ and $|f|\le C D^3$, their contribution to $\int |f|$ is $O(D^{-1})$. Elsewhere $|p|\ge D^{-7l}$. But
$$
             \int_{t_-}^T|f(t)|\,dt
                      \ge |\log R_D(T)-\log R_D(t_-)|\ge c_2D\log D
$$
by (1), (9) and $b(T)>0$. Comparison with (10) forces $l\ge c_3D/\log D$ for large $D$.

In particular the singularities obstructing a regular continuation cannot all approach zero or infinity. The argument concerns the parameterized ratio and its limiting function. It does not exclude an isolated formula at infinity, which would still have to determine the coefficient of the original root sum.


## 7. A lower bound on what remains

There is also an absolute $c_0>0$ such that
$$
                     a-b(t)\ge c_0 t^{-2}\qquad(t\ge1).                \tag{11}
$$
We give the criterion behind the estimate. For $z\in M$ let
$$
                 S(z)=\sup_{y\ne z}\frac{G(y)}{|y-z|^2}.
$$
Then
$$
       M\cap\{S>6t\}\ \subset\ M\cap\Omega_t\
                  \subset\ M\cap\{S>t/2\}.
$$
Indeed at a contact point the mean of $G$ over the circle of radius $2|y-z|$ centered there is at most $2t|y-z|^2$ by the submean inequality in §4. The Poisson kernel bounds $G(y)$ by three times this mean. Conversely when $S(z)\le t/2$ the real affine tangent plane to $t|\cdot|^2/2$ at $z$ is a global minorant of $v_t$. In particular these inclusions and (2) give $m(M\cap\{S>t\})=o(1/t)$.

Fix $R>0$ small and $|z+2|\le R$, $z\in M$. We show $S(z)\ge c/R^2$. Take $n$ maximal with $4^n R\le\delta$, for an absolute small constant $\delta>0$. On $|u+2|\le 4^{-n}/10$ the polynomials $P_j$, $0\le j\le n$, are uniformly bounded. In detail, for $e_j=|P_j(u)-P_j(-2)|$ one has $e_{j+1}\le4e_j+e_j^2+|u+2|$. Unrolling this inequality gives $e_j\le2\cdot4^j|u+2|$ by induction, since the linear terms cost at most $(4/3)4^j|u+2|$ and the sum of the quadratic contributions is at most $16^j|u+2|^2/3$. Thus $|P_n''|\le C16^n$ on the concentric disk of half the radius. Since $P_n'(-2)=-(2\cdot4^n+1)/3$ for $n\ge1$, choosing $\delta$ sufficiently small gives
$$
                   \Re P_n'(u)\le-4^n/2 \quad (|u+2|\le2R).
$$
For a large fixed $L$ use $y=z\pm i L R^{3/2}$ with sign chosen so the imaginary part of $P_n$ increases in absolute value. Then $|\Im P_n(y)|\ge L\delta\sqrt R/8$.

Write $H(u)=\operatorname{arccosh}((|u-2|+|u+2|)/4)$, the dynamical Green function for $f_{-2}$. On bounded sets $H(u)\ge c|\Im u|$ by the ellipse formula $u=2\cosh(H(u)+i\theta)$. By the square root modulus of the inverse hyperbolic cosine, $|H(f_y(u))-2H(u)|\le C\sqrt R$ everywhere. Telescope after dividing by powers of two. The dynamical Green function for $f_y$ differs from $H$ by at most $C\sqrt R$, since $H-\log^+|\cdot|$ is bounded. Consequently
$$
                  G(y)\ge 2^{-n}(H(P_n(y))-C\sqrt R)\ge c'R
$$
for large enough fixed $L$ and all sufficiently small $R$. This gives the asserted lower bound for $S$. Now use $R=c''t^{-1/2}$ with a sufficiently small constant. All of $M\cap B(-2,R)$ is in $\Omega_t$, and its normalized area is bounded below by a positive constant times $R^4$ by [the tip mass calculation](TipMass.md). This proves (11).
