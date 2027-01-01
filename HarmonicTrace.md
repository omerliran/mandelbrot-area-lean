# A single sum on a polynomial level curve

1 January 2027. Informal. Put $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $d=2^n$, $dm=dA/\pi$ and $a=m(M)$ for the Mandelbrot set $M$. For a polynomial $Q$ of degree $d$ and $R>0$ write

$$
   F(z)=-d+(z+d)Q(z)/R,\qquad
   D(Q,R)=d\left(\sum_{F(z)=\bar z}z-\sum_{F(z)=z}z\right).
$$

All sums use **distinct** solutions, with no weights. The [endpoint argument](HarmonicMoments.md) below also covers $R=4$ in the second limit. We prove the following two limits.

$$
 \boxed{\begin{aligned}
  D(P_n,R_n)&\longrightarrow a
       &&(R_n\to\infty,\ \log R_n=o(d)),\\
  D(P_n-P_{m_n},R)&\longrightarrow a
       &&(R>4\text{ fixed}).
 \end{aligned}}                                                     \tag{1}
$$

In the second line choose $m_n\to\infty$, $m_n<n$, so that every positive integer eventually divides $n-m_n$. For instance take $n-m_n$ to be the largest factorial at most $n/2$. This line uses [attraction almost everywhere](swarm/exceptional/ZeroExceptional.lean). The first is independent of that theorem.

In both lines, for large $n$ each sum has $d+1$ terms. Both lists contain $-d$ and **all other points on either list lie on the same curve** $|Q|=R$. The second sum is $-d-d/2$. For real $R$, the first sum can be computed from the real fixed points and certain ordinary cycles of length two of $F$. See [the selection rule](HarmonicPeriod.md).

There is an obstruction to keeping $P_n$ and simply freezing the target. The more general identity, for either choice of $Q$ and $B=2,4$ respectively, is

$$
    D(Q,R)=\int_M \frac{1}{1-Q(z)/R}\,dm(z)+o(1)
      \qquad(R\ge R_0>B,\ \log R=o(d)).                             \tag{2}
$$

The term on the right retains information about which positions the critical orbit visits inside $M$. We give the proof for the single target, without assuming that angular averaging is harmless. [Other observables](HarmonicMoments.md) and [all the time frequencies](PhaseMeasure.md) explore this term. A finite evaluation of $a$ is still open.

## 1. Inverse branches on the outside

Both choices satisfy $|Q|\le B$ on $M$ and have all zeros in $M$. For a difference this follows by exact repetition in the critical orbit. For $|z|\ge3$,
$$
 |P_{j+1}|\ge (2/3)|P_j|^2\ge 2|P_j|,
 \qquad |Q|\ge |P_n|/2\ge (3/4)2^d .
$$
For each $z$ outside $M$ the orbit eventually grows at that rate with a shift of the index and $|Q(z)|/R\to\infty$, uniformly in the choice of $m_n<n$.

As in [TwoExtraRoots](TwoExtraRoots.md#1-the-primitive-and-the-inverse-coordinate), $K_B=\{|Q|\le B\}$ is connected. Indeed $M$ is connected, each component of the open sublevel contains a zero by the minimum principle and the closed sublevel is its closure. The exterior is connected by the maximum principle. In a conformal coordinate on that exterior with infinity fixed, $Q/B$ becomes the $d$th power, by properness and the single pole at infinity. In particular all levels $|Q|=R>B$ are regular analytic Jordan curves.

For $0<4\delta<\log(R_0/B)$ put
$$
   V_j=\{|\log(|Q|/R)|<j\delta\},\quad 1\le j\le4.
$$
These sets lie in the disk $U=\{|z|<3\}$ for large $n$, are disjoint from $M$, and $m(V_4)\to0$ by dominated convergence. On each rectangle
$$
   |\Re v|<4\delta,\qquad |\Im v-\theta|<4\pi
$$
take all $d$ branches $z_j(v)$ of $Q(z_j(v))=R e^v$. Each branch is univalent for $d>4$ by the power coordinate. On the smaller closed rectangle $|\Re v|\le 2\delta$, $|\Im v-\theta|\le 2\pi$,

$$
   \max_{j,v}|z_j'(v)|\le C_\delta \sqrt{m(V_4)}=o(1),\qquad
   \sup_v |z_j'(v)|\le C_\delta \inf_v |z_j'(v)| .                   \tag{3}
$$

The first inequality follows by the area bound and the submean inequality. The second follows from distortion on a fixed rectangle, for instance by a finite chain of disks. Both constants are independent of $\theta$. Up to the edges, the images of the $d$ rectangles $|\Re v|<\delta$, $|\Im v-\theta|<\pi$ partition $V_1$.

## 2. One phase, including the poles

The following extension will also be useful. Take $g$ holomorphic near $\bar U$ with $\sup_U|g'|\le C$, and put
$$
     H=e^{g-\bar g}Q/R,\qquad \lambda=e^{i\theta}.
$$
All $H=\lambda$ points are on $|Q|=R$. In the coordinate $v=x+iy$ from §1 the logarithm is
$$
         \log H=x+i\big(y+2\Im g(z_j(v))\big).
$$
The derivative of its imaginary part in $y$ is $1+o(1)$, uniformly by (3). All solutions have positive real Jacobian, and moving around the curve makes exactly $d$ turns in the image. Thus there are exactly $d$ solutions.

For every $1\le b<2$ the following estimate is uniform in the target angle and in these functions:
$$
    \int_{V_1}\big|1-H/\lambda\big|^{-b}dm\le C_{\delta,b}m(V_1).    \tag{4}
$$
Indeed, pull back to each rectangle, bounding the Jacobian by the supremum of $|z_j'|^2$. At fixed $x$, changing the $y$ variable to the new angle has bounded inverse derivative and covers at most a bounded number of periods. On a full period the only singularity has the integrable form $|x+iy|^{-b}$ in centered coordinates. Then (3) bounds the contribution by a constant times the area of the corresponding image.

Consequently on $U$ we have strong convergence of the difference
$$
    \left\|\frac{1}{1-H/\lambda}
          -\frac{\mathbf1_M}{1-H/\lambda}\right\|_{L^b(U)}
             \longrightarrow0 .                                    \tag{5}
$$
On $V_1$ use (4). On the rest of $U\setminus M$ the integrand is bounded and tends to zero. This proves (5) for arbitrary varying $g,\lambda$ as above.

## 3. A trace identity

For $f$ holomorphic near $\bar U$, write $S_f=\sum_{H=\lambda} f(z)$ and $S^0_f=\sum_{Q=0}f(z)$, the latter with multiplicity. Then
$$
  S_f-S_f^0=\int_U\frac{f'(z)\overline{g'(z)}}{1-H/\lambda}\,dm
    -\frac{1}{2\pi i}\oint_{\partial U}\log(1-\lambda/H) f'(z)\,dz.    \tag{6}
$$

Here $\log(1-\lambda/H)$ is the branch near zero in value, along the outer circle. To prove this apply Stokes to $f\,d\log(H-\lambda)$ away from small disks about the solutions. Each puncture contributes the positively oriented index one. Since
$$
  df\wedge d\log(H-\lambda)
       =-2i f'\,\partial_{\bar z}\log(H-\lambda)\,dA,\qquad
  \partial_{\bar z}\log(H-\lambda)
       =-\overline{g'}+\frac{\overline{g'}}{1-H/\lambda},
$$
the area term in the root sum has the plus sign. In the boundary integral split $d\log(H-\lambda)$ into $d\log Q$, $dg-d\bar g$ and $d\log(1-\lambda/H)$. The first gives $S_f^0$. The second gives $\int_U f'\overline{g'}\,dm$, cancelling the regular term. Integrate by parts in the last one. This proves (6), including its sign.

By the escape estimate on $\partial U$, the boundary term is $O(\|f'\|_\infty R2^{-d})$. For $g=0$ it is in fact zero for polynomials $f$ of degree $<d$, by Newton sums. This gives the stronger comparison with $Q=R\lambda$ directly.

## 4. The two lists

Take $\lambda=1$, $f(z)=z$, $g(z)=\log(1+z/d)$ with $d>3$. On $U$, $H=1$ means $F(z)=\bar z$. Off $U$ this last equation can hold only at $-d$, since elsewhere it implies $|Q|=R$. The common point $-d$ is simple for both equations by $|Q(-d)|>R$. The ordinary equation factors as $(z+d)(Q/R-1)=0$. We have $S_f^0=-d/2$ for $n\ge2$ by the coefficient of degree $d-1$.

Multiplying (6) by $d$, using $d\,\overline{g'}=d/(d+\bar z)$ and (5), gives
$$
   D(Q,R)=\int_M \frac{1}{1+\bar z/d-(1+z/d)Q(z)/R}\,dm+o(1).
$$
The integrand differs from the one in (2) by $O_{R_0}(1/d)$ uniformly on $M$. This proves (2).

For the first limit of (1), $P_n/R_n\to0$ uniformly on $M$. For the second, almost every $z$ in $M$ has an attracting cycle of some period $p$, attracting the critical orbit. Each residue class of the orbit times modulo $p$ converges. As $n\equiv m_n\bmod p$ eventually, $P_n-P_{m_n}\to0$ there. Apply dominated convergence to (2). This is the only step using the exceptional set theorem.
