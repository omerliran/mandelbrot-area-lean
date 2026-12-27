# A difference of two finite root sums

Informal argument, 27 December. Use $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$, so $P_0=c$, and let $A=|M|$ be ordinary area. For a polynomial $H$, write
$$
        J(H)=\sum_{H(a)=0}|a|^2
$$
with multiplicity. Put $m=n+k$, $n\ge0$, $k\ge1$ and define two monic integer polynomials of degree $2^m$,
$$
    F_{n,k}=P_{n+k}-P_n,\qquad B_m=c\prod_{i=0}^{m-1}P_i .
$$
All roots have finite critical orbit. The first polynomial expresses a collision, the second uses only centers. Choose $k=j!$ and $n=k^2$, for example. I obtain
$$
 \boxed{\displaystyle
       \frac{A}{\pi}=\lim_{j\to\infty}
                \frac{J(F_{n,k})-J(B_m)}{2m\log 2}.}                   \tag{1}
$$
More generally require $m\to\infty$, $k/m\to0$ and every fixed positive integer to divide $k$ eventually. The two root counts cancel exactly. The first surviving term has size linear in the iteration time.

The main step is an estimate at the noncentral roots:
$$
                  |F'_{n,k}(a)|\ge e^{-C m}.                         \tag{2}
$$
Here $C$ is absolute, including as the eventual period varies. The prime in (2) is a **parameter** derivative. We prove a uniform integrability result from this and a separate estimate at multiple roots. In fact on every bounded disk and for every $1\le v<\infty$,
$$
          \frac{1}{m}\log\left|\frac{F_{n,k}}{B_m}\right|
                   \longrightarrow (\log 2)\mathbf1_M
                        \quad\text{in }L^v .                          \tag{3}
$$
The ratio is used only almost everywhere. The argument relies on [the cubic derivative bound](Cubic.md), the [common multiplier charts](PeriodTrace.md#2-all-the-weak-multipliers-together) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). The new conclusions here have not been formalized.

## 1. The calculation away from the boundary

On the escaping locus $2^{-i}\log^+|P_i|$ tends to the escape rate $G$, with
$$
              \log^+|P_i|=2^iG+o(1).
$$
Indeed $\log |P_{i+1}|-2\log|P_i|=\log|1+c/P_i^2|\to0$ there and the weighted series telescopes. Thus $\log|F_{n,k}|=2^mG+o(1)$, while $\log|B_m|=(2^m-1)G+o(m)$. The difference divided by $m$ tends to zero.

On an attracting component of period $p$ with multiplier $\lambda\ne0$, exclude the countable set of parameters with finite critical orbit. The critical orbit tends phase by phase to the attracting cycle. No cycle point is zero. Put
$$
                         L(c)=\frac1p\log|\lambda|.
$$
Since $\lambda$ is the product of twice each cycle point,
$$
              m^{-1}\log|B_m|\longrightarrow L(c)-\log 2.             \tag{4}
$$
When $p\mid k$, the two marks in $F_{n,k}$ lie in the same phase. In a linearizing coordinate of $f_c^p$ the difference is a nonzero constant for that phase times $\lambda^{\lfloor n/p\rfloor}(1-\lambda^{k/p})$, for all sufficiently large $n$, absorbing the starting index into the constant. Its modulus is comparable with $|\lambda|^{\lfloor n/p\rfloor}$, since $|1-\lambda^{k/p}|\ge1-|\lambda|$. Returning from this coordinate changes the comparison by bounded factors. For $p\nmid k$ distinct limiting cycle points give upper and positive lower bounds. Hence
$$
 m^{-1}\log|F_{n,k}|
       =\frac nm\mathbf1_{p\mid k}\,L(c)+o(1).                        \tag{5}
$$
The same asymptotic holds if $n$ stays bounded and $m\to\infty$, since no fixed mark is a cycle point. Equations (4) and (5) give (3) pointwise almost everywhere along the stated sequences. Controlling the negative logarithms requires more work.

## 2. A quantitative separation at a parabolic root

Let $b=g_H(1)$ for an attracting component of period $d$, and let $d\mid k$. We claim, with absolute constants,
$$
          |f_b^{j+k}(0)-f_b^j(0)|\ge e^{-C(j+k)}
                         \qquad(j\ge0).                              \tag{6}
$$
Here $g_H$ is the inverse multiplier. Approach along $c=g_H(t)$, $0<t<1$. The immediate basin containing zero has a disk coordinate $\phi$ with $\phi(0)=0$, in which the return $f_c^d$ is a degree-two Blaschke product with critical point zero. Indeed an attracting cycle captures a critical point in its immediate basin cycle. Each immediate component is simply connected by the maximum principle applied to iterates on Jordan curves. The maps between them are proper by complete invariance of the Julia set. If all were unbranched they would be conformal isomorphisms, impossible at the attracting fixed point of the return. Thus one contains zero and has degree two. All the other steps have degree one.

Rotate the disk so the attracting fixed point of the return is at $x\in(0,1)$. The disk map is a disk automorphism applied to $z^2$. That automorphism sends $x^2$ to $x$ and has positive real derivative there, so the map is
$$
       B(z)=\frac{z^2+a}{1+a z^2},
       \qquad a=\frac{x}{1+x+x^2},\qquad t=\frac{2x}{1+x^2}.
$$
Comparing quadratic terms in $f_c^d\circ\phi=\phi\circ B$, with $r=|\phi'(0)|$, gives
$$
       |(f_c^{d-1})'(c)|\,r^2=(1-a^2)|\phi'(a)|
                  \ge r\frac{(1-a)^2}{(1+a)^2}.
$$
The inequality is Koebe distortion. The orbit stays within radius two and $a\le1/3$, so $r\ge4^{-d}$.

For $0\le y<z<1$ the two-point growth bound gives
$$
   |\phi(z)-\phi(y)|\ge \tfrac14 |\phi'(y)|(1-y^2)
                       \frac{z-y}{1-yz}
                  \ge c_0 r(1-y)^2(z-y).
$$
Now take $t\uparrow1$ at any fixed iterate lengths. The real iterates of zero in disk coordinates converge to those of $B_*(z)=(3z^2+1)/(3+z^2)$. For $0\le y<1$,
$$
 B_*(y)-y=(1-y)^3/(3+y^2),\qquad
 1-B_*(y)\ge (2/3)(1-y).
$$
Thus at times $id$ and $id+k$ the physical separation is at least $c_1 4^{-d}(2/3)^{5i}$. Only the inequalities have been passed to the limit. The basin coordinates need not converge. For a general $j$ round up to the next multiple $id$ of $d$ and use the Lipschitz bound four on the bounded critical orbit for each extra step. This proves (6).

## 3. A gap for the eventual multiplier

Now let $a$ be a noncentral root of $F_{n,k}$. Use $x_i=P_i(a)$, $D_i=(f_a^i)'(a)$ and put
$$
                 \mu=(f_a^k)'(x_n)=D_m/D_n.
$$
No $x_i$ is zero. Also the map has no attracting cycle. To see the only possible difficulty, a noncentral attracting cycle cannot contain the critical orbit after a finite number of steps. In the immediate component with zero, send the attracting point to zero in the disk. The return has form $e^{i\theta}z(z-u)/(1-\bar u z)$, $0<|u|<1$. The disk critical point has modulus strictly smaller than $|u|$, and nonzero points in that smaller disk strictly decrease in modulus and never reach zero. This applies to the orbit of the critical point under the return. Consequently the cubic estimate gives $|D_i|\ge(i+1)^{-3}$ for all $i$.

We have
$$
                      |1-\mu^{-1}|\ge e^{-Cm}.                      \tag{7}
$$
It is enough to treat $\mu$ in a fixed small disk about one. Write $p$ for the least period of $x_n$, $\lambda$ for its multiplier and $q=k/p$, so $\mu=\lambda^q$. By the [polynomial factorization on the common sheets](PeriodTrace.md#2-all-the-weak-multipliers-together), $a=g_U(\lambda)$ on some period-$p$ chart. This also holds at a collision by taking nearby generic parameters. Since the point has exact period $p$, points of that period continue to it among the roots of $f^p(z)-z$ and cannot have smaller periods arbitrarily close.

Choose $\xi=\lambda\exp(-\log(\mu)/q)$ with the local logarithm at one. Then $\xi^q=1$ and $|\lambda-\xi|\le C|\mu-1|$. By the uniform derivative bound $|a-b|\le C|\mu-1|$ for $b=g_U(\xi)$. This is the root of $U$ if $\xi=1$, otherwise the root of the [direct satellite](RadialSum.md#the-cancellation-law) of period $p\,\operatorname{ord}(\xi)$. In both cases (6) with $j=n+1$ applies. Since both critical orbits stay in the disk of radius two, the difference of their $i$th marks is at most $C4^i |a-b|$ by the recursion. Comparison of $F_{n,k}(a)=0$ and (6) proves (7).

## 4. Transversality from a polynomial on an outer circle

Use the finite [pushforward identity](EscapeClock.md#3-transversality-with-polynomial-constants)
$$
 Q_l(z)=\sum_{i=0}^{l-1}\frac{1}{D_i(z-x_i)},\quad S_l=\sum_{i=0}^lD_i^{-1},
 \qquad
 f_*Q_l=Q_l+\frac{1}{D_l(z-x_l)}-\frac{S_l}{z-a}.
$$
Here $f=f_a$ and $f_*Q(z)=\sum_{f(y)=z} Q(y)/f'(y)^2$. This identity follows by summing the two square roots, and $P_l'(a)=D_l S_l$ by the chain rule. Set $Q=Q_m-\mu^{-1}Q_n$. The endpoint poles disappear exactly:
$$
          Q-f_*Q=\frac{F_{n,k}'(a)}{D_m(z-a)} .
$$
The norm of the pushforward on the disk of radius 16 is at most the integral of $|Q|$ on its preimage, contained in the disk of radius five. The triangle inequality therefore gives
$$
       \int_{6<|z|<12}|Q|\,dA\le C |F'_{n,k}(a)|/|D_m|.
$$
Rather than estimating $Q$ close to a pole, form the polynomial
$$
                 W(z)=Q(z)\prod_{i=0}^{m-1}(z-x_i).
$$
Repeated factors are allowed. The critical value $a$ never occurs again, so
$$
       |W(a)|=|1-\mu^{-1}|\prod_{i=1}^{m-1}|x_i-a|
             =|1-\mu^{-1}|\,|D_{m-1}|^2/4^{m-1}.
$$
By (7) and the cubic estimate this is at least $e^{-Cm}$. But the mean value bound on the outer circles gives
$$
       |W(a)|\le C 14^m \int_{6<|z|<12}|Q|\,dA .
$$
Together with $|D_m|\ge(m+1)^{-3}$ this proves (2), including simplicity.

## 5. Center disks

We detail a uniform local estimate. Write $z_i(c)=f_c^i(0)$, so $z_{i+1}=P_i$. At a center $a$ of least period $p$, there are absolute constants $K,C$ so that on $|c-a|\le e^{-Kp}$,
$$
 \begin{aligned}
    |B_m(c)|&\ge e^{-Cm}|c-a|^{\lfloor m/p\rfloor+\mathbf1_{a=0}}
                                            &&(p\le m),\\
    |F_{n,k}(c)|&\ge e^{-Cm}|c-a|^{2+\lfloor n/p\rfloor}
                                            &&(p\mid k).
 \end{aligned}                                                       \tag{8}
$$
The disks can be taken disjoint inside their respective attracting components. Indeed the derivative identity for $s=|g'_U(0)|$ is $s^{-1}=2|D_{p-1}|\,|z_p'(a)|$. Both factors have exponential upper bounds by the elementary recursions. Koebe quarter gives the disk assertion and the upper bound on $s$ gives $|z'_p(a)|\ge e^{-Cp}$.

Here are details to keep (8) uniform in the number of laps. For $1\le i<p$,
$$
         \prod_{i=1}^{p-1}|z_i(a)|=2^{1-p}|D_{p-1}|
                    \ge 2^{1-p}p^{-3}.
$$
The cubic estimate applies through $p-1$ since shorter cycles repel. Any partial product is also at least $e^{-Cp}$ since the omitted factors are at most two. Each of $f_c^i(y)$ for $i\le p$ is bounded by three on the bidisk about $(a,0)$ of radius $e^{-C_1p}$, by induction on the orbit difference. Hence its first and second derivatives on the half bidisk are bounded by $e^{C_2p}$ by Cauchy. Its first derivative in $y$ at zero vanishes for $i>0$.

Put $u=z_p(c)$. For large fixed $K$, Taylor estimates give
$$
       \tfrac12|z_p'(a)||c-a|\le |u|\le 2|z_p'(a)||c-a|,
 \qquad |f_c^p(y)-u|\le e^{C_3p}|y|^2\le |u|/10
                    \quad (|y|\le2|u|).
$$
Thus each positive mark at a multiple of $p$ is within $|u|/10$ of $u$. Every other positive mark of residue $i$ modulo $p$ is within $|z_i(a)|/10$ of $z_i(a)$ by the same estimates and the partial product bound. This proves the assertion for $B_m$ by grouping into laps. For $F_{n,k}$ use
$$
 F_{n,k}=z_k^2\prod_{i=1}^n(z_{k+i}+z_i).
$$
If $p\mid k$ the two entries have the **same** comparison value, so there is no cancellation. A complete lap costs at most an exponential in $p$ apart from its single factor $|c-a|$, giving (8). Conversely, a center is a root of $F_{n,k}$ only when $p\mid k$ because the critical orbit is then a cycle from the start. These comparisons also give the exact orders in (8).

## 6. Uniform integrability

Fix a bounded disk in parameter space. For either $H=F_{n,k}$ or $H=B_m$ and any fixed $1\le v<\infty$,
$$
                 \|\log^-|H|\|_{L^v}\le C_v m .                       \tag{9}
$$
On the circles in (8) the lower bounds are at least $e^{-Cm}$, since $p\le m$. For $F_{n,k}$ put disks of radius $e^{-K'm}$ about the noncentral roots. At each such root the orbit up to time $m+1$ is bounded, so the same Cauchy argument as above controls second derivatives by $e^{Cm}$ on a disk of radius $e^{-Cm}$. By (2), for $K'$ large enough the new disks are disjoint, and inside each
$$
                   |F_{n,k}(c)|\ge e^{-Cm}|c-a|.
$$
They may be taken disjoint also from the center disks, by first arranging that twice each center disk lies in its attracting component. No strictly preperiodic parameter lies there. Outside all the indicated disks the minimum modulus principle gives $|H|\ge e^{-Cm}$ since the disks account for all roots. To integrate inside, the new disks contribute at most a constant times $2^m e^{-2K'm}(1+m)^v$ in addition to the uniform bound. At centers use (8) and at most $2^{p-1}$ centers of each period $p$. The extra contribution divided by $m^v$ is bounded by
$$
                 C_v\sum_{p\ge1}2^{p-1}e^{-2Kp}(1+p)^v<\infty .
$$
This proves (9).

To account for large positive logarithms, the bounded-disk inequality
$$
        |\log^+|P_i|-2^i G|\le C
$$
follows by summing the errors in one step of the escape recursion. When $2^mG$ is large, $2^nG\le2^{m-1}G$ implies $|P_n|\le|P_m|/2$ and $\log |F_{n,k}|=2^mG+O(1)$. Otherwise the positive logarithm is bounded. This and (9) control $\log |F_{n,k}|-2^mG$ in $L^v$ by $C_v m$.

For $B_m$ the same assertion holds inside $M$ by (9). Outside $M$ the total negative logarithm of the factors $P_i$, $i<m$, is $O(m)$. Indeed take the prefix through the terms before the first exit past radius two. Its product through length $l$ has modulus $2^{-l}|D_l|\ge 2^{-l}(l+1)^{-3}$ by the cubic bound. Positive logarithms in that prefix are bounded per term and subsequent factors have modulus greater than two. The extra factor $c$ causes no problem since $|c|$ is bounded away from zero outside $M$. Summing the positive logarithms proves the claimed bound after subtracting $2^mG$.

These estimates with exponent $2v$ give uniform integrability for the $v$th powers of the normalized differences. This proves (3).

## 7. The root statistic and a local version

Both polynomials are monic, their degrees agree, and every root lies in $M$. For any disk of radius $R>2$ centered at zero, circular integration gives
$$
  \int_{|c|<R}\log|c-a|\,dA
      =\pi R^2(\log R-\tfrac12)+\tfrac\pi2 |a|^2
                                 \qquad(|a|\le2).
$$
The first terms cancel in the difference, giving (1). In fact for every compactly supported smooth test $h$,
$$
 \lim\frac1m\left(\sum_{F_{n,k}(a)=0} h(a)-\sum_{B_m(a)=0} h(a)\right)
              =\frac{\log 2}{2\pi}\int_M\Delta h\,dA                 \tag{10}
$$
by the distributional Laplacian of (3). The limit here is distributional, with no claim of bounded total variations.

There is also a second term for a prescribed fixed $k$ as $n\to\infty$. Let $\omega=(2\pi)^{-1}\Delta G$. Equations (5) and (9) and the escape estimate prove
$$
 \lim_{n\to\infty}\frac{\sum_{F_{n,k}(a)=0} h(a)-2^{n+k}\int h\,d\omega}{n}
   =\sum_{p\mid k}\frac1p\sum_{p_U=p}
         \left(h(a_U)-\int_0^{2\pi} h(g_U(e^{it}))\frac{dt}{2\pi}\right).  \tag{11}
$$
Indeed the limiting potential is $\log|\lambda|/p$ on the indicated components and zero elsewhere. Change variables in its pairing with $\Delta h$ by each chart and use the disk Green identity. The common extension gives the boundary values directly.

For the [signed correction](RadialSum.md#absolute-convergence-of-the-signed-correction), the value sought is therefore $\pi$ times the limit in (1) less the known contribution $(155X-298Y+143Z)/576$. No evaluation of this root statistic in the finite grammar is claimed. The complex conjugation in $|a|^2$ is essential. In (10), a test holomorphic near $M$ gives zero.

## 8. Which roots survive cancellation?

Along the sequences of (1) one actually has, for every bounded disk $B$ and every complex $z$,
$$
   \int_B\left|\frac{F_{n,k}}{B_m}\right|^{z/m}\!dA
       \longrightarrow |B|+(2^z-1)|M\cap B|,                         \tag{12}
$$
locally uniformly in $z$. The base in this power is the positive modulus almost everywhere. For any compact set of exponents the integrals are defined for all sufficiently large indices. This entire limiting function still has an undetermined coefficient.

Indeed, at a center of least period $p\le m$ the order of the quotient is exactly
$$
 e_p=\begin{cases}
    2-k/p-\mathbf1_{p=1},&p\mid k,\\
    -\lfloor m/p\rfloor,&p\nmid k.
 \end{cases}
$$
In particular every zero of the reduced quotient is simple. Also $\max_{p\le m}|e_p|/m\to0$. For nondivisors use that the least positive integer not dividing $k$ tends to infinity. The comparisons proving (8) are two-sided up to $e^{Cm}$, by the same upper derivative bounds and boundedness of the remaining factors. On a center disk with $p\nmid k$, $F_{n,k}$ has no zeros, has the lower bound from §6, and is bounded above by four. On the small disks at noncentral roots the analogous statement holds for $B_m$ with exponential bounds since these disks miss the center disks. Shrink all small disks as necessary, keeping their radii of the stated exponential form.

Consequently on the exceptional disks the absolute normalized logarithm is bounded by $C+o(1)\log^-(|c-a|)$ uniformly in the disk centers $a$, using the corresponding order one on noncentral disks. On the rest of $B$ it is bounded by a constant. For the last assertion outside $M$, if $|c|\le2$ split the factors at the first exit, as in §6, and otherwise there is no bounded prefix. For any fixed $T$, exponentiating $T$ times this bound costs at most a constant times $1+|c-a|^{-1}$ in each small disk for large indices. The sum of their radii is uniformly bounded since the exponents $K,K'$ can be chosen larger than $\log 2$. This proves uniform exponential integrability at each fixed scale. Apply (3) and this bound at a larger scale to obtain (12), with the supremum of the error on a compact set of exponents taken before integration.

A useful interpretation of this cancellation uses the [inverse derivative series](CenterResidues.md#the-periodic-orbit-interpretation). Its partial sum through $m$ at argument two is
$$
          \sum_{i=0}^m \frac{2^i}{D_i(c)}=\frac{P_m(c)}{B_m(c)}
$$
by the recurrence. Our quotient is exactly this function times $1-P_n/P_m$. That factor approaches one in the exterior. In an attracting component with $p\mid k$ it supplies precisely the term that cancels the dependence on $L(c)$ at scale $m$ in (4) and (5).
