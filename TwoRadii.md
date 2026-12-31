# Two fixed points and two radii

Informal proof, 31 December 2026. Write $f_c(z)=z^2+c$, $dm=dA/\pi$ and $a=m(M)$. In [RareSwitches](RareSwitches.md) positive order moments could not see an unknown mass at zero. We change the operation to remove that ambiguity. The resulting probability of escape is bounded below by a multiple of the separation of the fixed points, **uniformly over all attracting periods**. We also determine the exact power governing its small values.

For $c$ in an attracting component, write its cycle as $C(c)$ and its two fixed points as $z_1,z_2$. A single test takes a uniformly chosen cycle point $y$, an independently chosen fixed point $z$ with equal probabilities, a radius factor $A$ equal to 2 or 4 with equal probabilities, and an independent uniform angle $\theta$. Put
$$
         \tau(c)=\Pr\{z+A e^{i\theta}(y-z)
                           \text{ escapes under }f_c\}.
$$
Define it arbitrarily and measurably on the null remainder of $M$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Our measures below are on $M$.

## 1. Results

The distribution $\nu=\tau_* (m|_M)$ has total mass $a$. We show
$$
 \boxed{\displaystyle
  \tau(c)\ge\frac{|1-4c|^{1/2}}{180\pi}
                   \quad\text{on every attracting component}.}        \tag{1}
$$
For an absolute $C_1>0$ and $C_2=(180\pi)^4/16$,
$$
             C_1 u^4\le \nu([0,u])\le C_2 u^4,\qquad 0<u\le1.         \tag{2}
$$
The lower bound uses the parabolic fixed point limit in [CuspEscape](CuspEscape.md). Thus no mass is lost at zero. A polynomial in the probability of changing an ordinary step of the orbit, defined below by finite integrations, gives the entire transform
$$
                 D(t)=\int e^{-t u}d\nu(u),\qquad D(0)=a .           \tag{3}
$$
We have $D(t)\asymp t^{-4}$ for $t\ge1$. In [PositiveRecovery](PositiveRecovery.md) we recover $a$ using just the first $N$ **positive order** moments, with error $O(N^{-8})$. These moments still require evaluation. This is a convergence result for the recovery from moments, with no assertion about the cost of obtaining them.

## 2. An escaping arc on one of the circles

Fix an attracting parameter. Take the fixed point $z$ at which the external ray of angle zero lands, and denote the other one by $z'$. Here $K_c$ is connected and the Julia set is hyperbolic. We use the exterior inverse $\psi$ for $K_c$, normalized at infinity. It extends continuously to the circle in this case. In particular $z=\psi(1)$ belongs to the Julia set and is fixed by $\psi(r^2)=f_c(\psi(r))$. For the extension see, for example, [Belk and Forrest §3.2.2](https://link.springer.com/article/10.1007/s00208-025-03238-y). The separation $S=|z-z'|=|1-4c|^{1/2}$ is at most 3.

For any $y$ on the attracting cycle let $d=|y-z|>0$. Of the two radii $2d,4d$, at least one, say $R$, satisfies $|R-S|\ge S/3$. Choose $w=\psi(e^h)$ at distance $R$ from $z$, possible by continuity along the ray. By the factorization at the fixed points,
$$
                   |f_c(w)-w|=|w-z|\,|w-z'|\ge RS/3.               \tag{4}
$$
We claim that $\operatorname{dist}(w,K_c)\ge RS/45$.

If $|w|\ge4$, use $K_c\subset\{|x|\le2\}$ to obtain distance at least $R/3$. Otherwise $h\le\log(|w|+2)\le\log 6$ by the usual escape rate bound, which follows by iterating $|f_c(x)|+2\le(|x|+2)^2$. On the disk of center $3h/2$ and radius $3h/2$, $\zeta\mapsto\psi(e^\zeta)$ is univalent since the disk is in the right half-plane and has diameter less than $2\pi$. In disk coordinates $h,2h$ correspond to $-1/3,1/3$. After a disk automorphism this pair becomes $0,3/5$. The resulting univalent function $F$ on the unit disk has $F(0)=w$, $F(3/5)=f_c(w)$ and image disjoint from $K_c$. Koebe growth and the quarter theorem give
$$
     |f_c(w)-w|\le\frac{3/5}{(1-3/5)^2}|F'(0)|
                          \le15\operatorname{dist}(w,K_c).
$$
This proves the claim.

Every point on the circle of radius $R$ whose angular distance from $w$ is less than $S/45$ consequently escapes. Its relative angular measure is at least $S/(45\pi)$. The specified fixed point and a good choice of radius together have probability at least $1/4$. This proves (1) for each $y$ separately. It implies the upper bound of (2), since $S\le180\pi u$ confines $c$ to a disk of radius $(180\pi u)^2/4$ about $1/4$.

## 3. Circle intersections

For almost every attracting parameter, the Julia set meets **every** nondegenerate circle in a set of zero length. For this we use [MovingMarks §1](MovingMarks.md#1-no-regular-arc-at-almost-every-parameter), which excludes regular arcs for such a parameter.

Indeed let $\gamma(t)$ parametrize a circle with nonzero velocity. At a parameter $t_0$ of length density for $\gamma(t)\in J_c$, set $D_j=(f_c^j)'(\gamma(t_0))$ and $r_n=|D_n|^{-1}$. The functions
$$
                     f_c^n(\gamma(t_0+r_n u))
$$
are uniformly bounded for complex $u$ near zero by expansion and the estimate in [MovingMarks §2](MovingMarks.md#2-rescaling-at-a-density-point). Here the parametrization uses the exponential with its holomorphic extension. The error inequality there has no additive parameter perturbation, and the initial error is $O(r_n |u|)$. Every locally uniform subsequential limit has derivative of modulus $|\gamma'(t_0)|$ at zero. The image of a short real interval is in $J_c$ by density and forward invariance, giving the excluded regular arc. Zero radius in the definition of $\tau$ simply leaves the orbit at an attracting point.

## 4. Finite operations defining the moments

Start at $X_0=0$. At each step independently, use the ordinary map with probability $1-p$, and with probability $p$ use
$$
                 X_{j+1}=z+A e^{i\theta}(f_c(X_j)-z)
$$
with the independent choices in §1. Put
$$
         V_n(p)=\int_{|c|\le2}\Pr\{|X_n|\le8\}\,dm(c).
$$
This is a polynomial in $p$, used by polynomial extension also at complex arguments. Each coefficient requires only finite integrations. For example set $c=(1-s^2)/4$, $z=(1\pm s)/2$ and integrate with $|s|^2 dm(s)/8$ on $|1-s^2|\le8$ by the two sheets. The angle integrals can be written as real rational integrals by the half-angle parameter. Thus each term is given by polynomial inequalities and rational densities up to powers of $\pi$.

For a fixed $k$ the average conditional on exactly $k$ changed steps tends to
$$
                         \int_M(1-\tau(c))^k dm(c).                  \tag{5}
$$
As in [RareSwitches §2](RareSwitches.md#2-a-fixed-number-of-changes), the lengths before each changed step tend to infinity in probability with asymptotically independent uniform residues modulo the period. The final length also tends to infinity. Outside $M$ there is escape already in the initial gap with probability tending to one. Once $|X_j|>8$ the modulus stays above eight and grows under all choices, by $|c|,|z|\le2$ and $A\ge2$.

For almost every attracting parameter, fix the residues before each of the $k$ changes. As the gaps grow, the first ordinary output at a change tends to a prescribed cycle point. For almost every choice of angle the resulting new point either escapes or returns to the attracting basin by §3. Both alternatives, including the returning phase, persist for close initial points. Thus the terminal indicator converges successively through the finitely many changes for almost every tuple of angles. Precisely, induction applies to any sequence of gaps with these residues and minimum tending to infinity. Each return gives convergence to the prescribed phase at the next change by the trapping disks of the cycle. Averaging now over the independent limiting residues makes each ordinary output phase uniform conditional on the preceding survival, giving (5). Boundedness justifies all the averages.

As a consequence
$$
        V_n(t/n)\longrightarrow D(t)
$$
locally uniformly in complex $t$. Indeed the binomial expansion in the conditional averages has dominating terms $4 e^{|t|}|t|^k/k!$ and the limit follows by summing (5). In particular for every fixed integer $j\ge1$,
$$
      M_j:=\int u^j\,d\nu(u)
                 =(-1)^j\lim_{n\to\infty} n^{-j} V_n^{(j)}(0).       \tag{6}
$$
Finally (2) gives the stated order of decay of $D(t)$ by the integral over $u\le1/t$ for the lower bound and integration by parts for the upper bound.

[Exact checks](check_two_radii.py) cover the cubic identities in CuspEscape and the polynomial accelerations and Jacobi moments in PositiveRecovery.
