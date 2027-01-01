# Projective curvature, the Gaussian variance and area

1 January 2027. Informal proof. Use $dm=dA/\pi$, $a=m(M)$, $P_{n+1}=P_n^2+c$, $P_0(c)=c$, $N=2^{n+1}\ge4$. In the notation of [AffineHeat](AffineHeat.md) let
$$
 Q_s(c)=P_n(c)^2/\Lambda_N+s c,\quad
 V_N(w)=\frac1N\sum_{Q_s(c)=w}|c+1/2|^2,\qquad
 v=\int |c+1/2|^2\,d\omega(c).
$$
Here $\Lambda_N\to\infty$, $\log\Lambda_N=o(N)$ and $s$ is fixed. This $v$ is the variance in [the square walk](SquareWalk.md). All source measures and the Laplacian below use the convention that $\Delta |w|^2/4=1$.

**Result.** For each $L\ge0$ the following are probability measures, with the indicated vague limit,
$$
 \boxed{\displaystyle
 d\kappa_{N,L}=\frac{N}4\Delta\log(L+V_N)\,dm
       \ \longrightarrow\ \frac{s_\#m_M}{L+v}.}                         \tag{1}
$$
Here $s_\#$ denotes multiplication by $s$ on measures. If $s\ne0$, convergence holds in total variation on compact subsets. When $s=0$ the limiting measure is $a\delta_0/(L+v)$. No rate for $\Lambda_N\to\infty$ beyond the stated upper bound is required.

In particular we know the total mass **exactly** at each degree. The part of the probability going to exponentially large radii is evaluated in §2. This identifies the remaining scalar issue in using the total mass.

## 1. Positivity and the finite part

The centered holomorphic second moment of a fiber is $1/4$ by the power sums in [SquareWalk §1](SquareWalk.md#1-centering-the-increments). Hence $V_N\ge1/4$. On unbranched disks $L+V_N$ is the squared norm of the holomorphic vector of centered sheets divided by $\sqrt N$, augmented by $\sqrt L$. Thus the logarithm is subharmonic. It extends continuously through branch points and has no atoms in its Laplacian. At a branch of order $k$ the derivatives of the local sheets are $O(|w-w_0|^{1/k-1})$, so their squares are integrable. For each fixed $N$ the growth of the logarithm at infinity is $(2/N)\log|w|+O(1)$. The circular mean formula gives positivity and total mass one.

With $\mu_s=(Q_s)_*m$, change of variables on the sheets gives
$$
   \frac N4\Delta V_N\,dm=\mu_s,\qquad
 d\kappa_{N,L}=\frac{d\mu_s}{L+V_N}
              -\frac{N|\partial_w V_N|^2}{(L+V_N)^2}dm .                \tag{2}
$$
The first term converges vaguely as asserted in (1) by [AffineHeat (5) and (6)](AffineHeat.md#2-a-uniform-root-limit-including-the-small-targets). Here is a way to handle the second term without a rate of convergence. For every compactly supported smooth cutoff $\chi\ge0$,
$$
 \frac N2\int\chi|\nabla V_N|^2\,dm
   =\frac N4\int(V_N-v)^2\Delta\chi\,dm
                      -2\int\chi(V_N-v)\,d\mu_s .
$$
The first term on the right needs care. To bound it, subtract a constant from $V_N$ before squaring. For $w$ in any fixed disk use
$$
  V_N(w)-V_N(0)=
  \frac{2}{N}\int_{\mathbb C}\!
     \big(\log|Q_s(c)-w|-\log|Q_s(c)|\big)\,dm(c)                       \tag{3}
$$
by the logarithmic potential of a disk containing all roots. The linear centering terms cancel by the first power sum. In (3) the integral is supported in the sense of circular averages inside any sufficiently large such disk. The constant $V_N(0)$ can involve very small values of $Q_s$. Use the following averaged version instead.

For a closed disk $D$ containing the support of $\chi$, let $b_N$ be the mean of $V_N$ over $D$. A common disk in $c$ suffices for (3) by the root bound. The local $L^2(D)$ norm of
$$
      w\longmapsto \log|z-w|-\operatorname{mean}_{u\in D}\log|z-u|
$$
is bounded independently of $z$, by log integrability for bounded $z$ and cancellation of $\log|z|$ for large $z$. Consequently $\|V_N-b_N\|_{L^2(D)}=O_D(1/N)$. Replacing $v$ by $b_N$ in the cutoff identity gives $o(1)$, since $V_N-b_N\to0$ uniformly on $D$ and $\mu_s(D)$ stays bounded. This proves (1).

For local total variation when $s\ne0$, the part of $\mu_s$ from outside $M$ tends to zero on compact subsets by escape and dominated convergence. The part from $M$ converges in total variation to $s_\#m_M$. Indeed the exceptional area theorem allows us to exhaust $M$ up to a null set by finite families of disjoint closed disks inside the attracting components, leaving arbitrarily small measure uncovered. On each such disk $P_n$ stays bounded by two in a neighborhood independent of $n$. Cauchy estimates give $Q_s\to sc$ in $C^1$. The maps are eventually injective there by integrating the derivative on segments, their image indicators converge in $L^1$ by convergence of area and containment in shrinking neighborhoods of the limiting disk, and the inverse Jacobians converge uniformly to $|s|^{-2}$. Pushforward does not increase the mass of the discarded part. The subtracted nonnegative term in (2) has mass tending to zero on compacts. This gives the stronger convergence.

## 2. Distribution of the escaping probability

For $h>0$ let $V(h)$ be the centered second moment on $G=h$ with exterior angular measure. With $\Psi(z)=z-1/2+\sum_{j\ge1}b_j z^{-j}$ the inverse exterior map,
$$
 \begin{aligned}
 V(h)&=e^{2h}+\sum_{j\ge1}|b_j|^2e^{-2jh},\\
 V'(h)/2&=e^{2h}-\sum_{j\ge1}j|b_j|^2e^{-2jh}
                        =m\{G\le h\}.
 \end{aligned}
$$
These are Parseval and Green's area formula on the analytic equipotential. Thus $V(0+)=v$ and $V'(0+)/2=a$.

Push $\kappa_{N,L}$ forward by $w\mapsto N^{-1}\log^+|w|$. Its weak limit on $[0,\infty)$ has distribution function
$$
                 F_L(h)=\frac{V'(h)}{2(L+V(h))} \quad(h>0),
                 \qquad F_L(0)=\frac{a}{L+v}.                         \tag{4}
$$
Indeed the circular mean of $\log(L+V_N)$ on the circle of radius $e^{Nh}$ is a convex function of $h$ whose derivative is twice the cumulative probability at $h>0$. The root measures for targets on these circles converge to the equilibrium probability on $G=h$, uniformly in argument. To see this use the monic log potentials as in [AffineHeat §2](AffineHeat.md#2-a-uniform-root-limit-including-the-small-targets). The roots remain bounded for each fixed $h$, and pointwise convergence to $\max(G,h)$ holds off the smooth level. Factoring into logs of distances to bounded roots gives a uniform local $L^2$ bound. Thus the convergence is in local $L^1$, sufficient to take Laplacians. The circular means converge to $\log(L+V(h))$. Convexity gives derivative convergence at every $h>0$ by the secant bounds. The derivative tends to two at infinity, proving (4). The atom equals the full mass in (1). There is no extra probability on an intermediate diverging scale with $\log|w|=o(N)$.

Equation (4) also yields the exact first moment of the limiting height,
$$
                   \int_0^\infty (1-F_L(h))\,dh
                       =\tfrac12\log(L+v).
$$
This mean is also the limit of the prelimit means. For the finite probability at degree $N$ the exact mean is
$
 \tfrac12\operatorname{mean}_{|w|=1}\log(L+V_N(w))
                         -\frac{\log\Lambda_N}{N}
$
by integrating the circular mean derivative and using $V_N(w)\sim(\Lambda_N|w|)^{2/N}$ at infinity. For every $R_N\to\infty$ with $\log R_N=o(N)$ we have
$
                  \kappa_{N,L}(\{|w|\le R_N\})\longrightarrow a/(L+v).
$
Sandwich between a fixed radius greater than $2|s|+1$ and $e^{Nh}$, apply (1) and (4), and send $h$ down to zero. This does not require the whole atom to be at radius at most one.

The total probability and this mean do not evaluate the jump at zero. Integrating the density in (4) from a positive cutoff to infinity gives exactly $1-F_L$ at that cutoff, and its value at zero still uses the entire weighted Laurent energy.

## 3. A control with one changed sign

The exact probability, the first two signed moments and the late quadratic recurrence also occur with a different area. Change only the second step,
$$
 T_0=c,\qquad T_1=c^2+c,\qquad T_2=T_1^2-c,\qquad
                 T_{j+1}=T_j^2+c\quad(j\ge2).
$$
Let $K$ be the set of bounded parameters for this marked orbit. Then
$$
                             m(K)<m(M).
$$
Indeed at $c$ outside $M$ a bounded orbit must lie in the hyperbolic Cantor Julia set of $f_c$. The contact argument of [StepResponse §7](StepResponse.md#7-check-of-the-maximum-principle-in-the-question) gives measure zero for contacts of $T_2$ there. The identity case is impossible. A Julia branch can be followed locally along a path out to infinity in the connected exterior. The identity would continue along it, whereas all Julia points have size $O(\sqrt{|c|})$ and $T_2$ has degree four. In the other direction $P_2$ has a root $c_*$ in $(-2,-3/2)$ by its endpoint signs. The critical orbit is periodic and superattracting there, so a neighborhood lies in $M$ by persistence of a trapping disk. But $T_2(c_*)=-2c_*>3$, and a neighborhood escapes. This proves strict inequality.

The escape potential $\widetilde G=\lim 2^{-n}\log^+|T_n|$ is continuous, zero on $K$, harmonic outside and normalized by $\log|c|+o(1)$ at infinity, by the same logarithmic telescope. Thus $K$ has capacity one, and its equilibrium probability is $(\Delta\widetilde G/2)dm$. The complex first two moments used for the curvature bound are unchanged. The identities (1) and (2) of [AffineHeat](AffineHeat.md) hold for all late steps with the new marks.

For the control take $s=1$ and $\Lambda_N=N^3$. Use $K$, its equilibrium probability and its centered second moment in place of $M,\omega,v$. On $K$ the marks have modulus at most two. If $w_N\to w$, the normalized log of $T_n(c)^2+N^3(c-w_N)$ tends to zero on $K$ except possibly at $c=w$, by dominance of the affine term. Outside $K$ it tends to $\widetilde G$ by escape. Bounded roots give local $L^2$ control as in §2, hence convergence of the root probabilities and locally uniform convergence of $V_N$. On $K$, the polynomial map $c\mapsto c+T_n(c)^2/N^3$ differs from the identity by a function of Lipschitz constant $O(1/N)$, with the same bound for the derivative. Indeed subtract the two marked recurrences, bounding the factor $|T_j(c)+T_j(c')|$ by four, or differentiate with the same bound. This gives $O(4^n)=O(N^2)$ before division by $N^3$. Consequently the map is injective on $K$, its Jacobian tends uniformly to one and the images converge in measure to $K$. The last assertion follows from convergence of area and containment in shrinking neighborhoods. Thus the proof of (1) applies, including convergence in local total variation.

For §2 one can define $V(h)$ as the equilibrium second moment on the compact sublevel $\{\widetilde G\le h\}$. At every regular positive level,
$$
                  V(h)=v+2\int_0^h m\{\widetilde G\le t\}\,dt
$$
by pairing the difference of log potentials $(h-\widetilde G)_+$ with $\Delta |c+1/2|^2=4$ and using layer cake. All positive levels have planar measure zero by harmonicity and nonconstancy, so the formula extends to all $h>0$ by the same argument. This proves (4) also in this case by the convex derivative argument, without assuming connectedness. No claim about the uniform bound on critical values or a common exterior uniformization for the control is needed. The difference in areas shows the cost of replacing the initial orbit by late recurrence identities and the total probability alone.

## 4. A potential limit without disk exhaustion

For another derivation of the vague limit (1), set $d_N=\operatorname{mean}_{|w|=1} V_N(w)$ and put
$$
 U_s(w)=\int_M\big(\log|w-sc|-\log^+|sc|\big)\,dm(c).
$$
For every finite $p\ge1$ we have
$$
  \frac N2(V_N-d_N)\to U_s,\qquad
  \frac N2\log\frac{L+V_N}{L+d_N}\to\frac{U_s}{L+v}
                        \quad\text{in }L^p_{\rm loc}.                 \tag{5}
$$
Indeed take a disk $D$ centered at $-1/2$ containing all roots over a given compact set of targets and the unit circle for large $N$. Enlarge it to contain $M$. The disk potential and Jensen give exactly
$$
 \frac N2(V_N(w)-d_N)=
     \int_D\big(\log|w-Q_s(c)|-\log^+|Q_s(c)|\big)\,dm(c).
$$
As a function of a point $z$ in the Riemann sphere, the kernel $\log|w-z|-\log^+|z|$ is continuous into every local $L^p(dw)$ for finite $p$, with value zero at infinity. This follows from continuity of translations and uniform decay for large $|z|$. The first convergence in (5) follows by dominated convergence. Moreover $d_N\to v$ directly by the disk potential formula, since $N^{-1}\log^+|Q_s|$ tends boundedly to $G$ on $D$, and $(\log \Lambda_N)/N\to0$. The lower bound $V_N\ge1/4$ and the first limit with exponent $2p$ justify linearizing the log in the second assertion. Taking Laplacians proves (1), using positivity. In particular the first correction at $s=0$ is proportional to $U_0(w)=a\log|w|$. This proof of the vague limit uses escape and entirely avoids the exceptional area theorem.
