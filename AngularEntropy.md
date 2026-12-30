# Where the interior harmonic measures meet an exterior level

Informal proof for review, December 30, 2026. Let $\Phi$ be the exterior map of the Mandelbrot set $M$, $\Psi=\Phi^{-1}$ and $G_M=\log|\Phi|$ outside $M$, zero on $M$. Write $dm=dA/\pi$, $a=m(M)$, $s>0$ and
$$
     E_s=\{G_M<s\},\qquad X_s(\theta)=\Psi(e^{s+i\theta}).
$$
From a point $z\in E_s$ take harmonic probability on the boundary and read its angle in $X_s$ coordinates. Denote the measure by $\gamma_{s,z}$ and put
$$
      \gamma_s=\int_{E_s}\gamma_{s,z}\,dm(z).
$$
This is a measure of mass $m(E_s)\to a$. We prove
$$
 \boxed{\displaystyle
       \frac{\log|\Psi'(e^{s+i\theta})|}{\log(1/s)}
          \longrightarrow 1
             \quad\text{in }L^q(\gamma_s),\quad 1\le q<\infty .}      \tag{1}
$$
The same holds for $\gamma_{s,z}$ for every $z$ in every attracting component. For uniform angular probability $\sigma$, the limit in (1) is zero. The proof for $\gamma_s$ uses [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). The proof at an individual attracting point does not.

On the grid of $2^J$ equal arcs with $J=\lceil\log_2(1/s)\rceil$, all but $o(1)$ of the mass of $\gamma_s$ can be carried by $2^{o(J)}$ arcs. In particular the entropy of the grid probabilities divided by $J$ tends to zero. This concerns moving grids and measures. The dimension of weak limits on the original angle circle is a separate issue.

We also prove that the polynomials of [OrbitAverage](OrbitAverage.md) can tend to one in these interior harmonic measures while tending to zero under uniform angular sampling. Section 5 gives a consequence of (1) for evaluating the area using rational coefficients. The resulting scalar still requires an independent summation.

## 1. Conditional laws inside the filled Julia set

Use $f_c(y)=y^2+c$, $P_l(c)=f_c^l(c)$, and write $K_c$ for the filled Julia set. Fix an attracting component $H$ of period $p$ and its inverse multiplier $g:\mathbb D\to H$. Normalize $b_s:\mathbb D\to E_s$ at $g(0)$ with derivative of the same argument as $g'(0)$. As in [CenterGreen §4](CenterGreen.md#4-observing-the-roots-from-one-component), kernel convergence and the uniform area bound give $b_s\to g$ locally and in boundary $L^2$. Sampling $c_s=b_s(u)$ with $u$ uniform on the circle gives $\gamma_{s,g(0)}$ in exterior angles.

Take $l\to\infty$, $J-l\to\infty$ with $l$ in one residue class modulo $p$. The functions $P_l(b_s)$ converge locally to a phase $\chi$ of the attracting cycle by local uniform attraction. Throughout $\overline E_s$ all iterates through $J$ are uniformly bounded, since
$$
             q_c(P_i(c))=2^i G_M(c)\le2,\qquad i\le J
$$
for the dynamical escape rate $q_c$ of [MiddleOrbit](MiddleOrbit.md#1-the-law). Thus on the circle all fixed holomorphic powers of $P_l(b_s)$ converge weakly in $L^2$ to the corresponding powers of $\chi$.

In any joint subsequential limit of $(u,c_s,P_l(c_s))$, condition on $u$. Almost surely $c=g(u)$, $x=\chi(u)$ satisfy
$$
        f_c^p(x)=x,\qquad (f_c^p)'(x)=u .
$$
The conditional law $\nu$ of the last coordinate lies on $K_c$ since $2^l s\to0$. It represents evaluation at $x$ on polynomials by the weak convergence. Consequently for every continuous subharmonic $h$ on the plane,
$$
         \int h\,d\nu\le\int h\,d\omega,\qquad
         \omega=
         \begin{cases}
          \delta_x & (x\in\partial K_c),\\
          \omega_{U,x} &(x\in U,\text{ a component of }K_c^\circ).
         \end{cases}                                                \tag{2}
$$
Indeed first dominate $h$ by its harmonic extension from the boundary of $\{q_c<t\}$ for $t>0$. This extension is a real part of a holomorphic function, approximable on $K_c$ by polynomial real parts since $K_c$ is full. Thus its integral is its value at $x$. Now let $t\downarrow0$, using the disk convergence in [MiddleOrbit §6](MiddleOrbit.md#6-what-the-two-samples-agree-on). No uniqueness of the conditional law is required.

## 2. Growth along neutral cycles

For $n$ a positive multiple of $p$, the law in (2) satisfies
$$
        \int \log^+ |(f_c^n)'(y)|\,d\nu(y)
                    \le C\sqrt{\log(2+n)} .                          \tag{3}
$$
It suffices to bound the integral under $\omega$ by (2). At a boundary point $x$ it is zero. Otherwise the component $U$ is simply connected by fullness and $f_c^p$ maps it into itself. In a conformal chart $h:\mathbb D\to U$ with $h(0)=x$, it is rotation by $u$ by equality in Schwarz's lemma.

We give details for the bound up to the boundary. For any univalent disk map $h$,
$$
   \left\|\log\left(h'(r\zeta)/h'(0)\right)\right\|_{L^2(d\sigma(\zeta))}
                       \lesssim\sqrt{\log(2/(1-r))}.                \tag{4}
$$
Use the branch through zero. Indeed $|h''/h'|\le C/(1-|z|)$ by distortion. For the logarithm $B$, Parseval gives its squared norm on the circle of radius $r$ as $2\int_{|z|<r}\log(r/|z|)|B'(z)|^2dm(z)$, proving (4).

If $v$ is univalent and omits zero, let $A=\log(v/v(0))$ with the branch through zero. We have
$$
       \|A-A(r\,\cdot)\|_{L^2(d\sigma)}
             \lesssim\sqrt{(1-r)\log(2/(1-r))}.                    \tag{5}
$$
In fact $|v'(0)/v(0)|\le4$ by Koebe and the same holds for $1/v$. Growth for both maps gives $|\Re A|\le C\log(2/(1-r))$ on the disk of radius $r$. The exponential is one-to-one on the image of $A$, so every vertical slice has total length at most $2\pi$. By the area formula $\sum_{j\ge1} j|A_j|^2r^{2j}\le C\log(2/(1-r))$. Taking $r=1-1/K$ bounds the partial weighted sum up to $K$ by $C\log(2K)$ for $K\ge2$. Sum the dyadic tails above $1/(1-r)$ and use $(1-r^j)^2\le j(1-r)$ below it to prove (5), including existence of $L^2$ traces.

Apply (5) to $v=f_c^j\circ h$ for $0\le j<n$. All are univalent and omit zero since $f_c^n$ is an automorphism on $U$. The sum of the real parts of their logarithms $A$ is $\log |(f_c^n)'(h(z))|$ since $|(f_c^n)'(x)|=1$. On $|z|=r$ this function equals
$$
        \log |h'(u^{n/p}z)|-\log |h'(z)|.
$$
Take $1-r=(2+n)^{-2}$. The norm on this circle is $O(\sqrt{\log(2+n)})$ by (4). The sum of all radial errors is of the same order by (5). Since $h$ pushes circle probability to $\omega$ in radial values, this proves (3).

## 3. From the critical orbit to the width of an arc

Keep $n$ fixed as in §2. Every sequence of starting times $l$ as in §1 satisfies
$$
  \limsup_{s\downarrow0}\int \log^+
        |(f_{c_s}^n)'(P_l(c_s))|\,d\sigma(u)
                             \le C\sqrt{\log(2+n)} .
$$
This follows from (3) by compactness and continuity of the fixed test, passing to a residue class if needed. Split $0,\ldots,J-1$ into blocks of length $n$, leaving a possible incomplete last block. In the recurrence
$$
       P_{j+1}'=2P_j P_j'+1
$$
each product in the expansion of $P_J'$ is a suffix of the product of the $2P_j$. Bound each suffix by a constant to the power $2n$ for the two partial blocks, times the product over **all** complete blocks of the maximum of one and the block derivative modulus. Thus
$$
  \limsup_{s\downarrow0}\frac1J
       \int\log(1+|P_J'(c_s)|)\,d\sigma(u)
       \le C\frac{\sqrt{\log(2+n)}}n .
$$
Indeed the number of summands in the derivative expansion costs at most $\log(J+2)$ in the logarithm. The bound on complete blocks applies uniformly after deleting the first and last $\lceil\sqrt J\rceil$ blocks, by the sequential statement, and the deleted fraction tends to zero. Let $n$ increase through multiples of $p$. The left hand side vanishes.

Write $d=2^J$, $w=e^{s+i\theta}$ and $c_s=\Psi(w)$. Now $1\le ds<2$. Differentiate the critical Böttcher identity $P_J(\Psi(w))=\psi_{\Psi(w)}(w^d)$ to get
$$
  \left(P_J'(c_s)-\partial_c\psi_{c_s}(w^d)\right)\Psi'(w)
                        =d w^{d-1}\psi_{c_s}'(w^d).
$$
Here $\psi_c$ is the inverse dynamical Böttcher map. On the indicated compact collar the parameter derivative is bounded and the phase derivative is bounded away from zero by joint holomorphy and univalence, as in [OrbitAverage §1](OrbitAverage.md#1-comparing-the-orbits-in-one-coupling). Thus
$$
       \frac{c_0 d}{1+|P_J'(c_s)|}\le|\Psi'(w)|\le C_0d ,
$$
where the upper bound follows from Cauchy on a disk of radius $s/2$. Since $|P_J'|\le C^J$ on this curve, the normalized logarithms are uniformly bounded. This proves (1) at $g(0)$. At each fixed $z\in H$ the change of harmonic density is bounded uniformly for small $s$ by the disk Poisson kernel and kernel convergence. Bounded convergence in the parameter now proves (1) for $\gamma_s$, since $m(E_s\setminus M)\to0$ and the attracting components exhaust the area.

For the exterior angular probability, apply (4) to $h(v)=1/\Psi(1/v)$ at $r=e^{-s}$. This gives the corresponding $O(\sqrt{\log(1/s)})$ bound for $\log|\Psi'|$ in $L^2$ since $|\Psi|$ stays bounded above and away from zero. The uniform bound on the normalized logarithms finishes the exterior claim.

For any $\epsilon>0$, retain every grid arc containing a point with $|\Psi'|\ge d^{1-\epsilon}$. In a fixed number of color classes the disks of radius $s/4$ around one chosen point per retained arc are disjoint in the $w$ plane. By Koebe their images each contain a disk of radius at least $c d^{-\epsilon}$ in a common bounded region. Thus at most $O(d^{2\epsilon})$ arcs are retained and (1) gives discarded mass tending to zero. Decrease $\epsilon$ slowly to get the stated grid conclusion. The entropy bound follows by splitting the probabilities into the two groups, which costs at most $\log 2$, and bounding conditional entropies by the logarithms of their group sizes.

## 4. A common polynomial test on both sides

Take $S=S_{m,r,N}$ from [OrbitAverage (1)](OrbitAverage.md). Let $m,N\to\infty$, let $r$ eventually be divisible by each fixed positive integer and assume $s2^{m+r+N}\to0$. Then for $1\le q<\infty$,
$$
  \int |S(X_s)-1|^q\,d\gamma_s\to0,\qquad
  \int |S(X_s)|^q\,d\sigma\to0.                                      \tag{6}
$$
For the second limit use the orbit estimates in [OrbitAverage §1](OrbitAverage.md#1-comparing-the-orbits-in-one-coupling). Moving the parameter from the unit circle to radius $e^s$ changes each $P_l$ by $O(\sqrt{s2^l})$ in angular $L^2$ for $l\le m+r+N$. All orbit values here are bounded and the parameters stay away from zero. Thus $S$ changes by $o(1)$ in $L^2$, giving the claim by boundedness.

For the first limit take an independent index $k$ uniform from $m+r$ to $m+r+N-1$, and again $c_s=b_s(u)$. Pass to a joint limit of
$$
       (u,c_s,S(c_s),k\bmod p,P_k(c_s),P_{k-r}(c_s))
                  \longrightarrow (u,c,Z,b,y,z)
$$
in law. The last two marginals given $u,b$ satisfy (2) with the same phase $x$. To see this, average the local convergence of each holomorphic power from §1 over the indices of the given residue. The conditional law of $(Z,y,z)$ is invariant under
$$
             (Z,y,z)\mapsto(Z,F(y),F(z)),\qquad F=f_c^p ,
$$
by shifting $k$ by $p$, since only the endpoints of the index range are lost. Invariance follows by testing against continuous functions also of $u,b$ and then disintegrating.

For almost every $u$ we have
$$
  \frac1B\sum_{j=0}^{B-1} F^j(y)(F^j(y)-F^j(z))\ \longrightarrow\ 0
                            \quad\text{in conditional }L^1.         \tag{7}
$$
If $x\in\partial K_c$ this is immediate from (2) with $|y-x|^2$. Otherwise use $h$ in §2 and take $u$ of infinite order. For either marginal $\nu$, (2) gives a contraction from the $L^2(\omega)$ closure of the polynomials to $L^2(\nu)$, sending each polynomial to itself. In circle coordinates under $\omega$,
$$
      F^j(h(\zeta))=h(u^j\zeta)
           =x+\sum_{l\ge1}h_l u^{jl}\zeta^l .
$$
Each term $h_l\zeta^l$ belongs to the indicated closure after pullback to the circle. Indeed it is the $L^2$ limit of the averages of $u^{-jl}F^j(h(\zeta))$ over $0\le j<B$ by Parseval and infinite order. Transfer this expansion to either marginal by the contraction. The $L^2$ tail beyond order $L$ is at most $(\sum_{l>L}|h_l|^2)^{1/2}$ uniformly in $j$. Thus products can be truncated in joint $L^1$ by Cauchy–Schwarz. In the truncated product in (7) every angular exponent is positive, so its average tends to zero. This proves (7) for any joining with the stated marginals.

Finally the finite average over $k$ gives the exact limit identity
$$
       \mathbb E |Z-1|^2
          =\mathbb E\left[\overline{(Z-1)}\,y(y-z)/c\right].
$$
Average the right side under the invariance just proved. It vanishes by (7) and bounded convergence, since $|c|\ge1/4$. This proves the first limit at the chosen center. The same change of density and exhaustion as in §3 proves (6).

## 5. A logarithmic trace with no constant Fourier mode

Here is a purely rational calculation before division by a logarithm. For integers $b\ge1$ take $d=2^b$, $r=1+1/d$, $s=\log r$ and $K=d^2$. Write $X_s=\sum_{n\le1} y_n e^{in\theta}$, so $y_n=r^n x_n$ in the notation of [OrbitAverage §3](OrbitAverage.md#3-a-finite-sum-using-only-separated-frequencies). Use the monic Faber polynomials $F_i$ of $\Psi$, defined by cancellation of all lower nonnegative powers, and write
$$
          r^{-i} F_i(\Psi(rw))=w^i+\sum_{j\ge1}L_{ij}w^{-j}.
$$
Define $A_1^{(K)},\ldots,A_K^{(K)}$ by the linear equations
$$
       A_k^{(K)}+\sum_{j=1}^K L_{jk}A_j^{(K)}
                               =\sum_{n=-K}^1 y_n y_{n-k}
                          \qquad(1\le k\le K).
$$
Then
$$
 \boxed{\displaystyle
        a=\lim_{b\to\infty}
                \frac2{\log d}
                 \sum_{i,j\ge1,\ i+j\le K} L_{ij} A_{i+j}^{(K)}.}    \tag{8}
$$
The input can be obtained from the Laurent coefficients through $x_{-2K}$, with rational arithmetic. In particular we do not use $\gamma_s$ or its total mass as input. The logarithm in (8) is natural.

### The interior harmonic extension

We supply details to track the factor two. All coefficients are real by reflection. The identity
$$
 \log\frac{\Psi(rw)-\Psi(rv)}{r(w-v)}
           =-\sum_{i,j\ge1}\frac{L_{ij}}i w^{-i}v^{-j}               \tag{9}
$$
follows by expanding first in $1/w$. Indeed the coefficient at $w^{-i}$ of $\log((\Psi(rw)-c)/(rw))$ is a polynomial in $c$ with leading term $-r^{-i}c^i/i$. Substituting $c=\Psi(rv)$ and subtracting $\log(1-v/w)$ leaves only negative powers of $v$, since the divided difference is one at either infinity. This identifies the polynomial as $-r^{-i}F_i/i$. The logarithm through zero at infinity exists by univalence on the product of two exterior disks including their centers at infinity, with the diagonal filled in.

Consequently $\mathcal C_{ij}=\sqrt{j/i}\,L_{ij}$ is symmetric and $\|\mathcal C\|\le e^{-2s}$. At height zero the contraction follows by integrating the squared derivative of a finite sum $\sum_i z_i F_i/\sqrt i$ over the interior of positive levels and decreasing their height to zero, exactly as for $P_l$ in [OrbitAverage §1](OrbitAverage.md#1-comparing-the-orbits-in-one-coupling). The damping $e^{-s(i+j)}$ then gives the bound. This proves invertibility in the finite systems too.

Using untruncated $H_k=\sum_{n\le1}y_n y_{n-k}$ define
$$
    A_k+\sum_{j\ge1}L_{jk} A_j=H_k,\qquad k\ge1 .
$$
After multiplying by $\sqrt k$ the system is $I+\mathcal C$ on $(\sqrt k\,A_k)_k$. The right side has bounded norm by the half-derivative estimate of [OrbitAverage §3](OrbitAverage.md#two-gaps-in-the-spectrum) applied at this level. In particular $\|(\sqrt k\,A_k)_k\|_2=O(1/s)$. Equivalently $2\Re\sum A_i r^{-i}F_i$ extends $|X_s|^2-H_0$ harmonically inside the curve, by the Fourier equations. The series on the boundary converges absolutely at fixed $s$ by exponential decay in the equations.

Put $v_k=\int e^{ik\theta}\,d\gamma_s$ and $R_k=\sum_{n\le1} n y_n y_{n-k}$. For $k>0$ harmonic extension of $r^{-k}F_k$ and Stokes as in [OrbitAverage (5)](OrbitAverage.md#stokes-formula-in-fourier-coefficients) give
$$
     v_k+\sum_j L_{kj}v_j=R_k-kH_k+\sum_j L_{kj}R_j .
$$
Here $v_{-k}=v_k$ by reflection symmetry, and the angle density is smooth at this fixed level. For example in interior disk coordinates it is the Poisson integral in the boundary variable averaged with the smooth area density of the Riemann map, then transported by a smooth circle diffeomorphism. The unique solution after dividing these equations by $\sqrt k$ is
$$
                         v_k=R_k-kA_k,                              \tag{10}
$$
by $jL_{kj}=kL_{jk}$.

### Pairing the diagonal in (9)

Set $w=v=e^{i\theta}$ in (9) and take real parts. Then by (10)
$$
 \int\log|\Psi'(re^{i\theta})|\,d\gamma_s
    =\int\log|\Psi'(re^{i\theta})| W_r\,d\sigma
                   +2\sum_{i,j\ge1} L_{ij} A_{i+j}.
$$
Indeed $W_r$ from [OrbitAverage §3](OrbitAverage.md#stokes-formula-in-fourier-coefficients) has moments $R_k$ for $k\ge1$, and $\log\Psi'$ has no constant term. In the sum the multiplier $(i+j)/i$ can be replaced by $2$ by symmetry of $L_{ij}/i$. Divide by $\log d\sim\log(1/s)$. The left side tends to $a$ by (1). The integral on the right goes to zero after this division, since $W_r$ converges strongly in $L^1$ and the normalized logarithms are uniformly bounded and tend to zero in angular probability.

Finally we bound the cost of the finite calculation. The coefficients $|L_{ij}|$ are at most $\sqrt{i/j}\,e^{-s(i+j)}$ by the undamped contraction. Thus deleting the terms with $i+j>K$ costs $O(d^C e^{-sK})$ for some fixed $C$, using the norm bound on $A$. Replacing $\mathcal C$ by its $K$ by $K$ block padded with zeros costs at most $2e^{-sK}$ in operator norm by diagonal damping. The change from $(\sqrt k\, H_k)$ to the truncated right side padded with zeros is $O(d^C e^{-sK})$ in norm, since $|y_{-j}|\le e^{-sj}$ for positive $j$ and $|y_1|\le2$. Both inverses have norm at most $(1-e^{-2s})^{-1}$. By the resolvent identity the same polynomial times exponential estimate holds for the weighted solution difference, with a possibly larger $C$. In the retained finite sum it still costs $o(1)$, since $sK\sim d$. This proves (8).

The concentration in (1) explains the choice of the logarithm. For a disk the derivative of the affine exterior map is constant, giving a zero normalized trace even for positive area. The quadratic recurrence enters through the bound on all suffixes in §3. To evaluate $a$ one still needs the coefficient of $\log d$ in (8) independently of that argument.

For [exact finite checks](check_orbit_average.py) we compute the Faber rows by triangular elimination, verify (9) on the diagonal by logarithmic differentiation, and solve the two truncated systems independently. The resulting pairing agrees with twice the sum in (8). These checks test the algebra. The convergence argument is informal.
