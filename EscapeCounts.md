# Counting parameter roots at different escape rates

Informal proof for review, December 30, 2026. Use $f_c(z)=z^2+c$, the dynamical Green function $g_c$, the parameter Green function $G(c)=g_c(c)$ and $dm=dA/\pi$. Let $M=\{G=0\}$, $a=m(M)$ and use the probability $\nu_z=\Delta_c g_c(z)/\pi$ from [HorizontalLaw](HorizontalLaw.md). Write $H(z)=\nu_z(M)$. We will give a polynomial calculation of the same limiting density using different relative escape rates. In particular it does not require a membership oracle for $M$.

Set $L_r=2^r$ for $r\ge1$. Consider two monic equations up to the sign of the leading coefficient, with unknown $c$ and fixed target $z$,
$$
    f_c^r(z)=L_r,\qquad
    f_c^r(z)=f_c^r(c).
$$
In either equation count roots with multiplicity satisfying
$$
                         |f_c^{m_r}(0)|\le 2
$$
for an arbitrary sequence of integers $m_r\to\infty$. Call the count divided by $L_r$ respectively $N_r^0(z)$ and $N_r^1(z)$. The degrees in the two equations are $L_r/2$ and $L_r$. Then for $i=0,1$,
$$
       N_r^i(z)\longrightarrow H(z)/2
              \quad\text{almost everywhere and in every finite }L^p,
                \quad 1\le p<\infty,                                \tag{1}
$$
and
$$
     \boxed{\displaystyle
           a=\lim_{r\to\infty}
                    \int_{\mathbb C} (4|z|^2-1)N_r^i(z)\,dm(z).}      \tag{2}
$$
One may also count roots in $M$ itself. The value at zero illustrates why a pointwise exception is essential. For the counts in $M$ or with $m_r\ge r$ we have $H(0)=1$, yet $N_r^1(0)=1$ and $N_r^0(0)=0$ for $r\ge2$. In fact the second equation there gives an eventually fixed critical orbit. In the first one a critical orbit hits $L_r$ at time $r$.

We first prove the assertion about counts **in $M$**, and treat finite tests, including the possibility $m_r<r$, in §4. A family connecting all nonnegative real escape ratios is given in §5.

## 1. Contact with the original parameter set

Write $D_c=\Delta_c/(2\pi)$ acting on functions as a distribution, and let $\omega=D_cG$ be the parameter harmonic probability. For any $b\ge0$ put
$$
      U_{b,z}(c)=\max\{bG(c),g_c(z)\},
              \qquad \tau_{b,z}=D_c U_{b,z}.
$$
Its total mass is $\max(b,1/2)$ by the growth at infinity. We claim that **outside a single area-null set of targets**, for all $b\ge0$,
$$
                  \tau_{b,z}|_M=\tfrac12\nu_z|_M.                   \tag{3}
$$

Here is the contact estimate. If $w\ge0$ is continuous and $D_c w$ is a signed Radon measure, then $(D_c w)|_{\{w=0\}}\ge0$. For a direct proof, let $\eta_\delta$ be a smooth decreasing cutoff on the real line equal to one below $\delta$ and zero above $2\delta$. For a smooth nonnegative $w$ and $E_\delta(x)=\int_0^x\eta_\delta(u)du$ one has $D_c E_\delta(w)\le\eta_\delta(w)D_c w$. This passes locally to continuous $w$ by mollification since the measures after convolution have locally uniformly bounded variation and the cutoffs converge uniformly on compact sets for fixed $\delta$. Then $E_\delta(w)\to0$ uniformly and the right side converges weakly on compactly supported tests to the restriction in question.

Apply this result to $w=U_{b,z}-g_c(z)$ and to $bG-w$. They are nonnegative and vanish on $M$. Thus
$$
        0\le(\tau_{b,z}-\tfrac12\nu_z)|_M\le b\omega.
$$
Moreover the difference on the left is supported where $z\in K_c$, the filled Julia set, since $w$ vanishes locally near any $c\in M$ with $g_c(z)>0$. For $\omega$-almost every $c$, $K_c$ has zero area by [AtOne](AtOne.md#the-mean-filled-julia-area-at-landing-parameters). Fubini gives $\omega\{c:z\in K_c\}=0$ for almost every $z$, which proves (3) simultaneously for every $b$.

## 2. Why the boundary carries no missing mass

Let $\mathcal H$ be the open set of parameters with an attracting cycle. We also need, for almost every $z$,
$$
                  \nu_z(M\setminus\mathcal H)=0 .                   \tag{4}
$$
Area nullity of $M\setminus\mathcal H$ alone need not imply this for measures on individual slices. We prove an integrated identity.

For each $c$, let $K(c)$ be the second absolute moment of the probability $D_z U_{1,z}(c)$. Then
$$
          \tfrac12 D_c K = \int_{\mathbb C}\tau_{1,z}\,dm(z)
$$
as measures. Indeed test the mixed Laplacians in the two variables and use $\Delta_z |z|^2=4$. On each compact parameter region one may cut off the test outside a fixed large disk in $z$, where $g_c(z)>G(c)$ is pluriharmonic. Equivalently the factor follows from $D_z|z|^2=2dm(z)$.

Write $\psi_c(v)=v+\sum_{n\ge1}p_n(c)v^{-n}$ for the dynamical inverse. Then for every $c$
$$
         K(c)=e^{2G(c)}+\sum_{n\ge1}|p_n(c)|^2 e^{-2nG(c)} .          \tag{5}
$$
Indeed for $G>0$ the dynamical measure is uniform in angle at height $G$ above the critical height $G/2$. On $M$ decrease the dynamical height to zero, using weak convergence of the probabilities with bounded supports and monotone convergence of the series terms. The dynamical area theorem gives
$$
             \sum_n n|p_n(c)|^2 e^{-2nG(c)}\le e^{2G(c)} .
$$
This gives locally uniform convergence in (5), and on $\omega$-almost every parameter in $M$ we have equality by dynamical area nullity.

Let $\Phi$ be the exterior parameter map so $G=\log|\Phi|$ outside $M$. For a polynomial $p$ and $n\ge1$ the exact measure identity is
$$
 \begin{split}
 \tfrac12 D_c\big(|p|^2e^{-2nG}\big)
       ={}&\mathbf1_M |p'|^2dm
              +\mathbf1_{\mathbb C\setminus M}|(p/\Phi^n)'|^2dm\\
          &-n |p|^2\omega .                                         \tag{6}
 \end{split}
$$
To verify it replace $G$ by $G_\epsilon=(G-\epsilon)_+$. Across the smooth level curve the jump of the outward normal derivative is $-2n|p|^2|\nabla G|$. Thus (6) holds with $M$ replaced by $\{G\le\epsilon\}$, $\Phi$ replaced on the exterior by $e^{-\epsilon}\Phi$, and $\omega$ replaced by $D_c G_\epsilon$. Let $\epsilon\downarrow0$. Distributional convergence gives the left side and the last term, and the inner term converges by dominated convergence. For the outer term remove the scalar $e^{2n\epsilon}$ and use monotone convergence on nonnegative tests. This also proves local integrability. The leading summand $e^{2G}$ in (5) gives $\mathbf1_{\mathbb C\setminus M}|\Phi'|^2dm+\omega$ after the same operation.

In the partial sums of (5) the term on $\omega$ is now $(1-\sum_{n\le N} n|p_n|^2)\omega$, a positive measure tending to zero by the preceding equality almost everywhere. All the remaining measures increase. Since the potentials converge locally uniformly, their sum accounts for the entire limit. In particular by (3),
$$
 \boxed{\displaystyle
    \tfrac12\int_{\mathbb C}\nu_z|_M\,dm(z)
       = \mathbf1_M\sum_{n\ge1}|p_n'(c)|^2dm(c) .}                   \tag{7}
$$
The [joint Lean result](swarm/exceptional/ZeroExceptional.lean) gives $m(M\setminus\mathcal H)=0$. Applying (7) on this set proves (4). Hence the mass in (3) can also be recovered by testing on the open set $\mathcal H$, for almost every $z$.

## 3. Moving the second orbit

Let $x_j(c)=f_c^j(0)$. For any integers $r\ge1$, $p\ge0$ consider
$$
           P_{r,p}(c,z)=f_c^r(z)+x_p(c),
       \qquad b_{r,p}=2^{p-r-1}.
$$
The sign matters here. The degree in $c$ divided by $L_r$ is $\max(1/2,b_{r,p})$. For each fixed $z$ and any sequence $p=p_r$ with $b_{r,p}\to b<\infty$, one has locally in $L^1(dm(c))$
$$
     \frac1{L_r}\log|P_{r,p}(c,z)|
                           \longrightarrow U_{b,z}(c).             \tag{8}
$$

First consider an attracting parameter without eventually periodic critical orbit. The excluded parameters in the attracting locus are countable by the equations $x_j=x_k$ for $j\ne k$. The closure of the set of all $-x_p$ is a compact subset of the basin of the attracting cycle, disjoint from that cycle. Indeed $f_c(-x_p)=x_{p+1}$. An intersection of a finite negative iterate with the cycle forces eventual periodicity. A limit point is the negative of a cycle point. Two different opposite points of a cycle would have the same image, impossible since the map on the cycle is bijective. The zero point is excluded by the choice of parameter. If $f_c^r(z)$ approaches this compact set along a subsequence then $z$ must be in the attracting basin, in which case the iterates approach the cycle instead. Thus for bounded $z$-orbit the sum in (8) stays bounded and bounded away from zero eventually. For an escaping orbit its first term dominates. This proves pointwise convergence on a full-area subset of $M$.

Now let $G(c)>0$. The limiting rates for the two terms are $g_c(z)$ and $bG(c)$, using $\log^+$ and $\log^+0=0$. If they differ, the larger determines the limit. If both are zero, then $z\in K_c$ and $b=0$. The points $-x_p$ stay a positive distance from $K_c$ since they escape and tend to infinity as $p\to\infty$. This gives the required lower bound even when the second index remains small.

For $b>0$ the positive equality set has zero area unless $b=1/2$ and $z=0$. Indeed on the open locus where both rates are positive they are harmonic. Equality on a component would make that component relatively closed in the connected exterior of $M$ by continuity and positivity of $bG$ there. Equality throughout the exterior forces $b=1/2$ by growth. At infinity one has
$$
                 2g_c(z)-G(c)=\Re(z^2/c)+O_z(|c|^{-2}),
$$
by applying the escape product to $c+z^2$ and $c$, whose first common correction to $\log|c+z^2|$ and $\log|c|$ is $\tfrac12\Re(1/c)$. Hence $z=0$. If equality does not hold identically, real analyticity gives zero area. In the exceptional case $p=r$ eventually, so the polynomial is $2x_r$ and has the asserted limit.

This proves convergence for almost every parameter at each fixed target. The normalized logarithms are locally uniformly bounded above by the uniform escape estimate. Their negative parts are uniformly bounded in local $L^2$. The leading coefficient in $c$ has modulus at least one. Factor the polynomial and use the triangle inequality with the translates of $\log^-|c|$, which have a common finite $L^2$ norm on the plane. The number of factors divided by $L_r$ stays bounded. This proves (8) in local $L^1$.

## 4. Finite orbit tests and uniformity in the orbit index

Apply $D_c$ to (8). The counting measures divided by $L_r$ converge weakly to $\tau_{b,z}$, since convergence on compactly supported tests follows distributionally by bounded mass, and the total masses converge to the mass of the limit. Take a target satisfying (3) and (4). Let $M_j=\{|x_j|\le2\}$ for $j\ge1$, compact nested sets with intersection $M$ by the escape criterion. Counting inside the open set $\mathcal H$ gives a lower limit at least $H(z)/2$. Counting inside any fixed $M_j$ gives an upper limit at most $\tau_{b,z}(M_j)$. Letting $j\to\infty$ squeezes the count in $M$ or in $M_{m_r}$ to $H(z)/2$. In particular writing $N_{r,p}$ for either normalized count from $P_{r,p}$, for each integer $B\ge0$
$$
       \max_{0\le p\le r+B}\left|N_{r,p}(z)-H(z)/2\right|
              \longrightarrow 0.                                    \tag{9}
$$
Indeed along any subsequence choose a maximizing $p$ and pass to a further subsequence with convergent $b_{r,p}$. The same argument permits a different cutoff depth at each $p$ provided the minimum depth tends to infinity.

The limit in (9) also holds in every finite $L^p$, $1\le p<\infty$, in the target plane. The degree bounds are uniform. For all large $r$ the retained parameters satisfy $|c|\le2$. At each root,
$$
             g_c(z)=L_r^{-1} g_c(-x_p)=b_{r,p}G(c).
$$
This is uniformly bounded, so all the counts vanish outside a fixed target disk by uniform growth at infinity. The root counts are measurable by continuity of the multiset of roots, or by integration of compact-set indicators against the counting measures. Thus dominated convergence applies even to the maximum in (9).

The second equation in (1) uses the exact factorization
$$
       f_c^r(z)-f_c^r(c)
          =(z-c)\prod_{j=0}^{r-1}\big(f_c^j(z)+x_{j+1}(c)\big).
$$
The factors with $j\ge1$ use the preceding result with $p=j+1$. Their counts enter with weights $2^{j-r}$ and the same test $M_{m_r}$ at every $j$. For every fixed $l\ge1$, the term $j=r-l$ has the asserted limit for this test. The total normalized contribution for $j<r-L$ is $O(2^{-L})$ uniformly with common bounded support, including the two linear factors. This proves (1) for $i=1$.

For $i=0$ the potential $L_r^{-1}\log|f_c^r(z)-L_r|$ converges pointwise to $g_c(z)$ at every fixed $(c,z)$, since bounded orbits eventually have size less than $L_r/2$ and escaping ones eventually exceed $2L_r$ in modulus. Local $L^1$ convergence follows from the same leading-coefficient argument. Apply the preceding squeeze with $b=0$. The retained roots give $g_c(z)=L_r^{-1}g_c(L_r)=O((1+r)/L_r)$ for $|c|\le2$, again implying bounded support. Finally (2) follows from (1) and [HorizontalLaw (3)](HorizontalLaw.md#1-the-horizontal-and-vertical-formulas). The same integral holds with any index choice allowed by (9).

## 5. One construction for all real ratios

For $r\ge2$ and an integer $0\le k\le Br$ with fixed $B>0$ use
$$
          T_{r,k}(c,z)= f_c^r(z)^r-2^{r^2} f_c^r(c)^k .
$$
An exponent zero is interpreted as one. Normalize the count in $M$ or $M_{m_r}$ by $r2^r$ and denote it by $Z_{r,k}(z)$. Then
$$
        \max_{0\le k\le Br}\left|Z_{r,k}(z)-H(z)/2\right|
                           \longrightarrow0                         \tag{10}
$$
almost everywhere and in every finite $L^p$, $1\le p<\infty$. The grid has step $1/r$ in the ratio $k/r$. Taking $k=\lfloor br\rfloor$ handles any $b\in[0,B]$.

To prove this, take a sequence with $k/r\to b$. The total degree divided by $r2^r$ is $\max(1/2,k/r)$, and the leading coefficient has absolute value at least one even at $k=r/2$. At an attracting parameter without an eventually periodic critical orbit the values of $|f_c^r(c)|$ are bounded above and eventually bounded away from zero. For bounded $z$-orbit the factor $2^{r^2}$ makes the second term dominant without changing its zero limiting logarithmic rate after normalization. For escaping $z$-orbit the first term dominates. On the parameter exterior the two rates again decide the limit when distinct, and simultaneous zero rates cause no cancellation because of $2^{r^2}$ and the escape of $c$.

As in §3 the only positive equality requiring separate attention occurs at $z=0$, $b=1/2$. Write $w=f_c^r(0)$, so $f_c^r(c)=w^2+c$. On the exterior the difference between the logarithms of the moduli of the two terms of $T_{r,k}$ is
$$
               (r-2k)\log|w|-r^2\log 2+o(1).
$$
Since $r-2k$ is an integer and $\log|w|$ grows exponentially in $r$, the absolute difference tends to infinity, including the case $r=2k$. The larger term thus determines the normalized limit on every subsequence. We conclude as in (8) that the logarithm divided by $r2^r$ tends in local $L^1$ to $U_{b,z}$ for each fixed $z$.

The squeeze and compactness argument of §4 now applies. The supports are again uniformly bounded. At a retained root $|c|\le2$ eventually and
$$
           |f_c^r(z)|=2^r |f_c^r(c)|^{k/r},
$$
with the zero exponent convention. Applying the bounded error between $g_c(w)$ and $\log^+|w|$ gives $g_c(z)\le B G(c)+O_B((r+1)/2^r)$. This proves (10) and yields (2) also for any sequence of these ratios.

## 6. Exterior roots and angular sampling

These calculations also give a pointwise valence result for rotations of the exterior coordinate. Let $b=d/e$ with $d,e$ positive integers. Take $c=\Psi(w^e)$, $|w|>1$, and choose any integer $j\ge0$ such that $d2^j>e/2$. Let $V_{d,e,j}(z,\xi)$ be the number of solutions in $|w|>1$, counted with multiplicity, of
$$
                 f_c^j(z)=\psi_c(\xi w^{d2^j}),
             \qquad |\xi|=1 .
$$
Then for almost every $z$, simultaneously for all these choices,
$$
         \boxed{\displaystyle
          \frac1{e2^j}\int_{|\xi|=1} V_{d,e,j}(z,\xi)
                                     \frac{|d\xi|}{2\pi}
                         =\max(b,1/2)-\tfrac12 H(z) .}              \tag{11}
$$
In particular in the range $b\le1/2$ the right side is independent of the ratio. For integer $d\ge1$ take $e=1$ and $j=0$ to get $d-H(z)/2$ for the inverse at $w^d$. The function in $w$ at $d=1$ is precisely the moving dynamical point used in [LagFilter §10](LagFilter.md#10-a-mixed-pair-with-no-correction), up to inversion of the phase.

Indeed the indicated dynamical height is strictly above the critical height. By the potential of the equipotential probability in angle,
$$
 \int \log |f_c^j(z)-\psi_c(\xi w^{d2^j})|\,\frac{|d\xi|}{2\pi}
               =\max\{g_c(f_c^j(z)),2^j bG(c)\}
               =2^j U_{b,z}(c).                                    \tag{12}
$$
The logarithms are of holomorphic functions of $w$ on this exterior. They are locally bounded above and locally integrable jointly in phase and $w$ by (12), so we can take $D_w$ inside the average. Exclude the single target $z=0$. No phase then gives an identically zero function, since that would force equality of the two Green heights everywhere, excluded by §3. Integrate the resulting equality of measures over the exterior by exhaustion. The pullback of the parameter measure counts $e$ sheets, so (3) gives (11).

For power-of-two ratios one can dispense with the integral in (11) using the exact grid of successive inverse images. Take integers $h,j\ge0$, put $d=2^h$, $e=2^j$, $b=2^{h-j}$, and write
$$
     V(z,\xi)=V_{d,e,j}(z,\xi)/e .
$$
This is the multiplicity count in the parameter exterior of
$$
              f_c^j(z)=\psi_c(\xi\Phi(c)^{2^h}).
$$
For $L=2^r$, let $\xi_L$ be the preceding $L$th root of unity in angle, assigning ties to the root itself. Then
$$
 \boxed{\displaystyle
       \int |V(z,\xi_L)-V(z,\xi)|\,\frac{|d\xi|}{2\pi}
                 \longrightarrow0\quad\text{for almost every }z.} \tag{13}
$$
This supplies all bounded angular tests of the sampled valences, including angular restrictions of fixed positive width.

In fact for $z\ne0$ one has
$$
 \frac1L\sum_{\xi^L=1} V(z,\xi)
   =\frac1L\#\{c\notin M:f_c^{r+j}(z)=f_c^{r+h}(c)\}.                 \tag{14}
$$
Each right side equality in the exterior forces $g_c(f_c^j(z))=2^hG(c)$, in the univalent region. The dynamical uniformization now gives precisely the $L$ phases. Alternatively as polynomials in $y$ the monic $f_c^r(y)-f_c^{r+h}(c)$ factors over that exterior with roots $\psi_c(\xi\Phi(c)^{2^h})$. Substitution of $f_c^j(z)$ preserves the multiplicity identity.

Factor the polynomial in (14) into $f_c^j(z)-x_{h+1}(c)$ and the $r$ factors $P_{l+j,l+h+1}(c,z)$ for $0\le l<r$. The initial factor is a nonzero polynomial in $c$ except possibly for finitely many targets, which we exclude. A factor with $l+j=0$ can be grouped with the initial one. After division by $L$ these fixed factors contribute $o(1)$. Each remaining factor has ratio $2^{h-j}$. By (9) the count in $M$ divided by $2^{l+j}$ tends to $H(z)/2$. The total count of that factor divided by $2^{l+j}$ is $\max(b,1/2)$. Geometric summation shows that (14) tends to
$$
               2^j\big(\max(b,1/2)-H(z)/2\big)=\int V(z,\xi)\frac{|d\xi|}{2\pi}
$$
by (11).

For each such $z$, the count $V(z,\xi)$ is lower semicontinuous in the phase by persistence of any finite set of isolated zeros with multiplicities on disjoint small disks. Therefore $\liminf_L V(z,\xi_L)\ge V(z,\xi)$, and the negative part of $V(z,\xi_L)-V(z,\xi)$ tends to zero in $L^1$ by domination by $V(z,\xi)$. Convergence of the integrals proves (13). It holds also in joint $L^1$ on each bounded target disk times the phase circle by the common total degree bound.

## 7. How the original count behaves on small disks

The exceptional target $z=0$ leads to two *different* limiting averages, even for exactly the same polynomial. To distinguish membership in $M$ from testing at a finite time write $N^1_r(z;S)$ for the second count in (1) with parameter set $S$. For each $r\ge2$ and each finite $l\ge1$,
$$
 \begin{aligned}
 \lim_{u\downarrow0}\frac1{u^2}\int_{|z|<u}N_r^1(z;M)\,dm(z)
                                    &=(r+1)2^{-r},\\
 \lim_{u\downarrow0}\frac1{u^2}\int_{|z|<u}N_r^1(z;M_l)\,dm(z)
                                    &=1-2^{-r-1}.                  \tag{15}
 \end{aligned}
$$
The limits move towards zero and one respectively as $r$ increases. If we take $r\to\infty$ first, allowing $l=m_r$ to tend to infinity at any rate, (1) and [the critical disk estimate](HorizontalLaw.md#3-the-original-mass-at-the-marked-critical-point) give zero after shrinking the disk. Here we justify the local parameter fact needed for (15).

### The strictly preperiodic case

If $0$ is strictly preperiodic for $f_b$, then
$$
                      m(M\cap B(b,t))=o(t^2).                       \tag{16}
$$
We give the argument since a statement about total boundary area alone would not imply this. First we need repulsion of the eventual cycle and $m(K_b)=0$ for the dynamical filled set. Let $f=f_b$, $P=\{f^j(0):j\ge1\}$. This is a finite forward invariant set omitting 0. It has at least two members since $b$ has only 0 as a preimage. With exactly two members the second is fixed and equal to $-b$, so $b=-2$. Here $f(w+1/w)=w^2+w^{-2}$ shows directly that $K_b=[-2,2]$ and the fixed point 2 is repelling.

For $|P|\ge3$ let $Q=f^{-1}(P)\setminus\{0\}$. It contains $P$ strictly since $|Q|=2|P|-2$. For $E=P,Q$ use the smooth surface
$$
                     S_E:\quad v^2=\prod_{e\in E}(z-e).
$$
It is hyperbolic by uniformization. The compact double cover has genus $\lfloor(|E|-1)/2\rfloor$ by Riemann–Hurwitz and we remove one or two points at infinity. The hyperbolic metric descends by the involution to a density $\lambda_E$ with $\lambda_E(z)\sim c_E(e)|z-e|^{-1/2}$ at $e\in E$, $c_E(e)>0$. The factorization of $\prod_{p\in P}(f(z)-p)$ as $z^2\prod_{q\in Q}(z-q)$ gives a proper unramified covering
$$
                       S_Q\longrightarrow S_P,\qquad
                    (z,v)\longmapsto(f(z),zv).
$$
At 0, $zv$ is a local coordinate since $v\ne0$. At points over $Q$ use the square-root coordinates on both sides. Thus $\lambda_Q=|f'|\lambda_P\circ f$ away from the special points, with the corresponding limiting values.

The universal disk cover of $S_Q$ projects to a function $Z$ on the disk. It lifts as a map into $S_P$, since the product $\prod_{p\in P}(Z-p)$ has only even zeros. This lift has critical points over $Q\setminus P$. Strict Schwarz–Pick therefore gives $\lambda_Q>\lambda_P$ everywhere in the regular coordinates and $c_Q(e)>c_P(e)$ on $P$. Since
$$
                c_P(f(e))\sqrt{|f'(e)|}=c_Q(e)\qquad(e\in P),
$$
multiplication around any cycle proves repulsion. The expansion ratio $\lambda_Q/\lambda_P$ has a uniform lower bound greater than one on $K_b$, taking the limits on $P$ and allowing divergence at $Q\setminus P$.

Except for the countable backward orbit of $P$, every orbit in $K_b$ stays a fixed positive distance from $P$ along a subsequence. Otherwise its nearest points in $P$ would eventually follow one cycle by separation and continuity. Convergence to a repelling cycle forces a hit. Along such a subsequence the Euclidean derivatives of the iterates tend to infinity by expansion in the preceding metric. The interior of $K_b$ is empty by Cauchy's estimate on any proposed disk. Around the separated targets take disks of fixed small radius avoiding $P$. The indicated inverse branch of each iterate exists there since all critical values lie in $P$. The concentric half disks have complementary area fractions bounded away from zero by compactness and empty interior. Koebe distortion transfers these to missing fractions on disks about the initial point, with radii comparable to the reciprocal derivatives. Thus all the indicated starting points fail to have density one in $K_b$. The density theorem proves $m(K_b)=0$.

For the parameter scaling choose $l$ with $x_l(b)$ on the repelling cycle of period $p$, and a local holomorphic linearizing coordinate $h_c$ for $f_c^p$ at the continued point, with multiplier $\lambda(c)$. Holomorphic dependence follows by linearizing the local contracting inverse uniformly on a smaller neighborhood. The germ $h_c(x_l(c))$ has some finite order $j\ge1$ at $b$, since otherwise the distinct-degree polynomials $x_{l+p}$ and $x_l$ would agree. For any sequence of positive $t\to0$ choose integers $N=N(t)$ so that $|\lambda(b)|^N t^j$ is bounded above and below by small positive constants. On $|u|\le1$, $\lambda(b+tu)^N/\lambda(b)^N\to1$ uniformly since $N=O(\log(1/t))$. By taking the upper constant small enough the orbit remains in the linearizing chart from time $l$ to $l+pN$ at the return indices. Along a further subsequence,
$$
 x_{l+pN}(b+tu)\longrightarrow h_b^{-1}(A u^j)
                 \quad\text{uniformly on }|u|\le1,\qquad A\ne0 .
$$
For $b+tu\in M$ the image lies in $K_{b+tu}$. The filled-set relation is closed. The limit function is nonconstant holomorphic, so its inverse image of the null $K_b$ is null. Bounded convergence and the subsequence criterion prove (16). This argument only uses finite critical orbits and does not use global boundary nullity.

### Parameter roots above the small disk

Suppose $Q(c,z)$ is polynomial, monic in $c$ up to a nonzero constant, no $Q(b,z)$ vanishes identically in $z$, and all the $c$-roots of $Q(c,0)$ have finite critical orbit. Then
$$
  \lim_{u\downarrow0}u^{-2}\int_{|z|<u}
          \sum_{Q(c,z)=0,\ c\in M}\delta_c\,dm(z)
                =\sum_{Q(b,0)=0,\ b\text{ a center}}\delta_b       \tag{17}
$$
weakly, counting both sides with multiplicities. One can also replace $M$ by a fixed finite test $M_l=\{|x_l|\le2\}$, $l\ge1$. Include all roots on the right with full multiplicity in that case, except that $-2$ contributes half its multiplicity.

To see the local fact, over a sufficiently small punctured $z$-disk the distinct roots are holomorphic germs with finite permutation monodromy. Indeed factor in $\mathbb C(z)[c]$, use the square-free product and exclude its finitely many poles and discriminant zeros other than the origin. Repeated factors are retained separately with their multiplicities. After $z=\tau^N$ for a common multiple of the permutation orders, every branch $c(\tau)$ is single-valued holomorphic and bounded by the original monic equation. It therefore extends across zero, with
$$
              c(\tau)=b+A\tau^j+O(\tau^{j+1}),\quad A\ne0,
$$
since no branch is constant. For a strictly preperiodic $b$, the rescaled sets $(M-b)/u^{j/N}$ have area tending to zero on bounded disks by (16). On $\varepsilon<|v|<1$ the maps $(c(u^{1/N}v)-b)/u^{j/N}$ converge in $C^1$ to $Av^j$, so have derivative bounded away from zero and bounded multiplicity there. For example the multiplicity bound follows by a fixed finite disk cover on which all maps are injective for small $u$. Thus the preimages of those small-area sets have area tending to zero. Under $z=\tau^N$ the normalized averaging density in $v$ is $N|v|^{2N-2}dm_v$ per branch. The remaining inner disk is negligible as $\varepsilon\downarrow0$. Center roots instead contribute fully by openness. For $M_l$, if $|x_l(b)|=2$ for $b\in M$, then $|x_{l+1}(b)|\ge4-|b|$ forces $|b|=2$, hence $b=-2$ by the next iterate at 0. At $-2$ all $x_l'$ are nonzero by the recurrence ($x_1'=1,x_2'=-3,x_{l+1}'=4x_l'+1$ for $l\ge2$). The rescaled finite test converges off its tangent line to a half-plane and the radial angular average under $Av^j$ assigns this half-plane weight $1/2$. This proves both claims.

For $P_{r,p}$ at zero the equation $x_r+x_p=0$ forces a finite critical orbit, since applying $f_c$ yields equal iterates when $r\ne p$, and $r=p$ forces a return to zero. At a center the cycle is permuted bijectively, so opposite cycle points must both equal zero. The center roots are exactly the $2^{h-1}$ roots of $x_h$, where $h=\gcd(r,p)$ with $\gcd(r,0)=r$. They are simple in $x_h$ by its monic reduction with derivative 1 modulo two. The chain rule through zero gives $x_r'=x_h'$ and also $x_p'=x_h'$ if $p>0$ there, proving simplicity in the sum. Consequently for the tests on $M$,
$$
 \lim_{u\downarrow0}\frac1{u^2}\int_{|z|<u}N_{r,p}(z)\,dm(z)
                               =2^{h-1-r}.                          \tag{18}
$$
In the product of §4 the two linear terms each contribute one unnormalized root and every $j\ge1$ has $\gcd(j,j+1)=1$. This gives the first line of (15). For the second, $x_r-x_{r+1}$ has a simple zero at $-2$ since $x_r'-x_{r+1}'=-3x_r'-1$ there, and every other root contributes fully.

## 8. Prescribing the exceptional disk mean

In §5 we can vary the limiting disk mean at each ratio throughout its entire possible interval while fixing the degree and the count at zero. For $r\ge2$ write $\ell=2r$, $X=f_c^r(z)$, $C=2^{r^2}$, and choose nonnegative integers $k=O(r)$ with $k/\ell\to b$. Take
$$
 Q(c,z)=
 \begin{cases}
 x_{r+1}^{j}(x_{r+1}+x_r)^{k-j}+C z^2 X^{\ell-1},
              & k\ge r,\quad 0\le j\le k,\\
 X^j(X+x_1)^{\ell-j}+C z^2 x_{r+1}^k,
              & k<r,\quad 0\le j\le\ell .
 \end{cases}                                                        \tag{19}
$$
In both cases $Q$ is monic in $c$ of degree $\max(k,r)2^r$. For every fixed $z$,
$$
          \frac{\log|Q(\cdot,z)|}{\ell 2^r}\longrightarrow U_{b,z}
                      \quad\text{locally in }L^1 .
$$
For $z\ne0$ at an attracting parameter whose critical orbit is not eventually periodic, the marked orbit, if bounded, is eventually bounded away from both $0$ and $-x_1$ as in §3. Hence the term containing $C$ dominates when the marked orbit is bounded there, since the other factors have logarithms $O(r)$ at fixed parameter. When the marked orbit escapes it gives the larger rate. On the parameter exterior, $x_{r+1}+x_r$ has rate $G$ in units of $2^r$, so the same proof by comparison of rates applies. For $b=0$ with both rates zero, $Cz^2x_{r+1}^k$ dominates even at $k=0$. The only positive ties that require attention on a set of positive area were at $z=0$. There the terms containing $z^2$ vanish and the remaining products have the required rate by direct substitution. The proof of local convergence and of the almost-everywhere count limit follows §§3–5. Uniform boundedness of the target supports also follows directly on $|c|\le2$ by comparing the powers of $|X|$ for large $|z|$, where $|X|\ge (|z|/2)^{2^r}$ and $|x_{r+1}|,|x_r|\le 2^{2^{r+1}}$. In particular (2) still holds for the count divided by $\ell 2^r$.

All roots at $z=0$ are in $M$ and there is no constant branch, by the highest power of $z$. For fixed $r$ the two limiting disk means of §7 have the following numerators over $\ell 2^r$,
$$
       \begin{array}{c|cc}
          & M & M_l,\quad l\ge1\\ \hline
         k\ge r & j2^r+(k-j) & k2^r\\
         k<r & j2^{r-1}+(\ell-j) &\ell 2^{r-1}-(\ell-j)/2 .
       \end{array}                                                  \tag{20}
$$
Indeed the extra factors use consecutive periods or period one in (18), and $x_r+x_1$ has a simple root at $-2$ whereas $x_{r+1}+x_r$ does not. Choosing $j=\lfloor\theta k\rfloor$ or $\lfloor\theta\ell\rfloor$ respectively gives any limiting mean $\theta\max(b,1/2)$ on $M$, $0\le\theta\le1$. The finite-test means all tend to $\max(b,1/2)$. Thus neither the exceptional count nor the differential mass near it calibrates the integral in (2).

## 9. The maximum and a region of strict positivity

Some information about the common horizontal count follows without a root-sum evaluation. In particular the critical target is the **only** target attaining maximal horizontal mass. There is also an entire annulus containing the unit circle on which $H$ stays strictly between zero and one, uniformly.

For $s=|z|^2$ put $R=s+1+\sqrt{1+s}$. If the marked orbit is bounded then its first iterate has modulus at most $(1+\sqrt{1+4|c|})/2$ by the escape criterion. Thus $|c|\le s+(1+\sqrt{1+4|c|})/2$ and $|c|\le R$. Write $U=2g_c(z)-G$ and $\nu_z=2D_c g_c(z)$. The logarithmic potentials of the two probabilities $\nu_z,\omega$ are $2g_c(z),G$, each zero on its own support. Symmetry and integration by parts yield
$$
       \int_{\mathbb C}|\nabla U|^2dm=4\int G\,d\nu_z
               \le4\log(R+2)(1-H(z)).
$$
Indeed the energy is $-2\int U\,d(\nu_z-\omega)$ and the two cross terms agree. Smooth by convolution and pass to the limit using continuous potentials on compact sets and the $O(|c|^{-1})$ decay with $O(|c|^{-2})$ derivatives near infinity. The polarized version gives the Cauchy property of the smoothed gradients in $L^2$. The upper bound uses $G(c)=\int\log|c-b|d\omega(b)$ and $|b|\le2$.

On $|c|>R'$ with $R'>R$, $U$ is harmonic with first mode $\Re(z^2/c)$. Indeed $2g_c(z)=g_c(c+z^2)$, and in subtracting $g_c(c)$ the first escape correction $\Re(1/(2c))$ cancels while $\log|1+z^2/c|$ gives the stated mode. That mode has energy $|z|^4/(R')^2$ in the exterior, and its harmonic extension inside has the same energy. Orthogonality and the Dirichlet principle imply the whole-plane energy is at least twice this large. Letting $R'\downarrow R$ gives
$$
        H(z)\le 1-\frac{|z|^4}{2R^2\log(R+2)}.                    \tag{21}
$$
In particular $H(z)=1$ iff $z=0$.

For positivity at $|z|=1$, suppose $\nu_z$ gives zero mass to the open disk $|c|<1/4$ inside the main component. Then $g_c(z)$ is nonnegative harmonic there and zero at $c=0$, hence identically zero. All $X_n(c)=f_c^n(z)$ would be uniformly bounded there and Cauchy's estimates would uniformly bound every fixed Taylor coefficient at 0. But
$$
            X_n'(0)=2^n z^{2^n}\sum_{j=1}^n 2^{-j}z^{-2^j}.
$$
The infinite series must then vanish. Equality in the triangle inequality requires all terms after the first to have the same argument, opposite the first, forcing $z=\pm i$. For these two marks $X_2=1-c+c^2$ while the continued fixed point $\beta(c)$ near 1 is $1-c-c^2+O(c^3)$. The difference $X_n-\beta$ thus has coefficient $2^{n-1}$ at $c^2$ for every $n\ge2$, by multiplying successively by $X_n+\beta$, a contradiction. Hence $\nu_z(\{|c|<1/4\})>0$ everywhere on the unit circle. This quantity is lower semicontinuous in $z$ by weak continuity. Compactness gives a positive uniform lower bound on a whole annulus, and (21) gives the strict upper bound there.

These controls use the actual first critical displacement and marked recurrence. They give no value of the weighted integral of $H$.

The [exact tests](check_escape_counts.py) cover the center and product identities to $r=8$, the degree and multiplicity checks in (19)–(20) to $r=4$ for three starting values, and the two exceptional Taylor coefficients through iterate 39. They do not check the limiting arguments.
