# Reducing the area sum to centers with slow derivative growth

Informal proof for review, 29 December 2026. Put $f_c(z)=z^2+c$, $z_j=f_c^j(0)$, $D_j=\prod_{l=1}^j 2z_l$, $D_0=1$. Write $b:n$ for a center of exact period $n$, and evaluate these quantities at $b$ unless indicated otherwise. Set
$$
       D=D_{n-1},\qquad A=z_n',\qquad \tau=A/D,\qquad
       s_b=\frac{1}{2|D A|}.
$$
The prime in $A$ differentiates in the parameter. The last expression is the conformal radius at $b$ of its component $H_b$ in the attracting locus of the Mandelbrot set $M$. We use $m=dA/\pi$ for planar measure and $a=m(M)$.

**Claim.** For every fixed $\delta>0$ there is $\kappa_\delta>0$ such that for all large $n$,
$$
 \boxed{\displaystyle
   \sum_{\substack{b:n\\|D|\ge \exp(\delta n)}}
           (s_b+|D|^{-2}+|A|^{-2})\le e^{-\kappa_\delta n}.}        \tag{1}
$$
The decay is for the sum of the **absolute** contributions. For any fixed $\delta>0$ we can consequently delete all such centers from [the first multiplier coefficient formula](LinearPhase.md), obtaining
$$
 \boxed{\displaystyle
  a=\lim_{N\to\infty}\frac{-1}{2\log N}
       \sum_{n<N}(1-n/N)
          \sum_{\substack{b:n\\|D|<\exp(\delta n)}}
                           \frac{\bar b}{D A}.}                      \tag{2}
$$
The inner sum needs at most $\exp(2\delta n+o(n))$ terms. In fact there is a choice $\delta_n\downarrow0$ giving (2) with just $\exp(o(n))$ terms at period $n$, see §5. Formula (2) still requires a limit. In particular this proof supplies no finite value of $a$.

The argument uses the exact orbit twice. Coding a few close visits gives separation of parameter roots on the scale $1/|D|$ up to subexponential factors. The derivative $A$ forces parts of the exterior to occupy a definite fraction of boxes at many scales down to nearly that same scale. The combination gives a strict saving in the number of centers.

## 1. Partial products

We use [the cubic estimate](Cubic.md) and [the uniform estimate for the transversality polynomial](OrbitSpectrum.md#7-transversality-at-every-center), giving
$$
   |D_i|\ge(i+1)^{-3}\quad(0\le i<n),\qquad
   e^{-C\sqrt{n\log(2n)}}\le|\tau|\le n^4.                         \tag{3}
$$
Here the chain rule gives $\tau=\sum_{j=0}^{n-1}1/D_j$, the value at one of that polynomial. We also need a bound for **terminal** segments of the orbit.

For every exact period-$n$ center, uniformly over them, the result is
$$
 \inf_{1\le k<n}\log\prod_{i=k}^{n-1}|2z_i|\ \ge\ -o(n).           \tag{4}
$$
Fix $\epsilon>0$ and call $i$ good when every product of length $1\le k\le n-i$ starting at $i$ is at most $e^{-\epsilon k}$. Choose $0<\delta<1$ so $1+\delta/2<e^{\epsilon/2}$. We show $|z_i|\ge\rho_\epsilon>0$ for a good $i$.

Set $R_l=4|z_i|e^{-\epsilon l/2}$ for **positive** $l$ and let $k\ge1$ be the first $l$ with $R_l>\delta|z_{i+l}|$, which exists by $z_n=0$. Start with the disk of radius $2|z_i|$ around $z_i$. The first image's error is at most $8|z_i|^2=4|z_i|\,|2z_i|$. For the remaining steps prior to $k$ the extra multiplicative factor in the error estimate is at most $1+\delta/2$. Thus at every $1\le l\le k$ the error is bounded by
$$
       4|z_i|(1+\delta/2)^{l-1}\prod_{j=i}^{i+l-1}|2z_j|
               \le R_l .
$$
The image at $k$ lies within $(1+1/\delta)R_k$ of zero. For $k$ larger than a fixed $K_\epsilon$ this is strictly less than $|z_i|$, giving the forbidden trap of [the elementary suffix estimate](CenterMeans.md#1-deterministic-suffix-and-log-bounds) since $k<n$. For $k\le K_\epsilon$, use $k<n$ and
$$
 |z_k|\le |z_{i+k}|+4^k|z_i|
                 \le(4/\delta+4^{K_\epsilon})|z_i|.
$$
All $|z_k|$ with $k\le K_\epsilon$, $k<n$, are uniformly bounded below by the elementary small-disk trap at zero in [the proof of the uniform estimate](OrbitSpectrum.md#7-transversality-at-every-center), with shorter period forbidden in place of escape. This proves the claimed lower bound.

Next the number of good starts is uniformly $o_\epsilon(n)$. Otherwise pass to a subsequence with positive limiting lower proportion, $c_n\to c_*$ and
$$
             \frac1{n-1}\sum_{i=1}^{n-1}\delta_{z_i(c_n)}
                        \rightharpoonup\sigma.
$$
This probability is invariant for $f_{c_*}$ by telescoping and compact convergence. By (3) at $i=n-1$ and $|2z_i|\le4$, the average of $\log^-|2z_i|$ is at most $3(\log n)/(n-1)+\log4$. The excluded zero is important here. Lower semicontinuity gives $\log^-|z|\in L^1(\sigma)$.

For each fixed $K$, impose the first $K$ good inequalities on $(c,z)$ using $f_c^j(z)$ in place of $z_{i+j}$. This is a closed condition. Applying the closed-set inequality to the joint empirical measures on $(c_n,z_i(c_n))$, and omitting at most $K$ terminal indices, shows that $\sigma$ gives at least that positive limiting lower proportion to the condition at $c_*$. Intersect over $K$. Almost every point for $\sigma$ is recurrent, belongs to its support, and satisfies
$$
                  |f_{c_*}^l(z)|\ge C(z)e^{-\epsilon l/3}
                                       \quad(l\ge0)
$$
for some positive $C(z)$. For the last property, invariance and log integrability give summability of $\sigma\{|f^l(z)|<e^{-\epsilon l/3}\}$ for $l\ge1$. Borel–Cantelli handles large $l$, and each preimage of zero is null by invariance.

Choose such a point $z$ with every good inequality. The disk of radius $r<\delta C(z)$ about it maps at each step $l$ into the disk of radius $r e^{-\epsilon l/2}$ around $f_{c_*}^l(z)$ by the same quadratic estimate, now starting immediately. Pick a fixed large return time $l$ with center displacement less than $r/3$ and final radius less than $r/3$. The $l$th iterate maps the closed initial disk strictly inside itself, and this persists for $c_n$ sufficiently near $c_*$. Since $z$ lies in the support of $\sigma$, some point of each sufficiently late periodic orbit belongs to the open disk by weak convergence. Such a point is periodic under $f_{c_n}^l$, forcing it to be fixed by that map, impossible for $n>l$. This proves the count bound.

Finally let $b_i=\log|2z_i|+\epsilon$, $S_j=\sum_{i=1}^j b_i$, $S_0=0$, $M_j=\max_{j\le l\le n-1}S_l$. Then $M_{i-1}-M_i$ is zero unless $i$ is good, and in that case is at most $-b_i\le C_\epsilon$ by the lower bound on good starts. Summing yields
$$
     \sum_{i=k}^{n-1}\log|2z_i|
          \ge-\epsilon(n-k)-C_\epsilon\,\#\{\text{good starts}\}.
$$
This proves (4) after taking the large-$n$ limit then $\epsilon\downarrow0$. In particular all prefix products satisfy $|D_i|\le |D_{n-1}|e^{o(n)}$ uniformly over exact centers. Combining with (3) gives a uniform upper bound
$$
       \max_{0\le i\le j<n} |D_j/D_i|\le |D| e^{o(n)}.              \tag{5}
$$

## 2. Separating centers by a finite list of close visits

Fix $\eta>0$. For a center $b$ record the indices $i\in[1,n-1]$ with $|z_i|\le e^{-\eta n}$. There are $O(1/\eta)$ such indices by (3) at $n-1$ and $|2z_i|\le4$. At these indices record the modulus on a logarithmic scale and the argument, both to mesh
$$
                  \xi_n=\exp(-n^{2/3}).
$$
Since $|z_i|\ge n^{-3}4^{-n}$ up to an absolute factor by (3), each logarithm ranges over an interval of length $O(n)$. There are $\exp(o_\eta(n))$ possible records, including the indices. We use a fixed determination of the argument.

For fixed $d>0$, take centers with $|D|\le e^{(d+\eta)n}$. Two distinct centers with the same record must have
$$
                         |b-\tilde b|>e^{-(d+4\eta)n}               \tag{6}
$$
for all sufficiently large $n$. Suppose otherwise. Put $e_i=z_i(\tilde b)-z_i(b)$ and
$$
       M_i=z_i(\tilde b)+z_i(b),\qquad L_j=\prod_{i=1}^j M_i .
$$
We claim $|e_i|\le e^{-2\eta n}$ through step $n$ and $M_i=2z_i(b)(1+O(\xi_n))$ through step $n-1$. Indeed $e_1=\tilde b-b$. At a recorded index the relative estimate follows from the two recorded coordinates. At every other index it follows from the inductive bound and $|z_i|>e^{-\eta n}$. Now
$$
 e_{j+1}=M_j e_j+(\tilde b-b)
   =(\tilde b-b)\sum_{i=0}^j L_j/L_i .
$$
Each product ratio costs at most twice the bound in (5), so the right side has modulus at most $2n e^{-3\eta n+o(n)}$. This closes the induction.

As both orbits return to zero, $e_n=0$ and the final sum forces $\sum_{j=0}^{n-1}1/L_j=0$. Yet
$$
 \left|\tau-\sum_{j=0}^{n-1}1/L_j\right|
       \lesssim n\xi_n\sum_{j=0}^{n-1}|1/D_j|\le n^5 O(\xi_n),
$$
contradicting (3). This proves (6). Ordinary packing already bounds the number of centers in this range by $\exp((2d+8\eta)n+o_\eta(n))$.

## 3. Holes forced by the parameter derivative

Let $G$ be the exterior Green function of $M$, extended by zero. Write $M_x(R)=\max_{|c-x|\le R}G(c)$. For $e^{dn}\le|D|$ we have $|A|\ge e^{dn-o(n)}$ by (3), and Cauchy's estimate for the polynomial $z_n(c)$ at $b$ gives
$$
          M_b(R)\ge 2^{-n}\quad
                    (R\ge e^{-dn/2},\ d\ge\delta) .               \tag{7}
$$
Indeed at radius $e^{-dn/2}$ some parameter of modulus at most three has $|z_n|>10$ for all sufficiently large $n$. Each subsequent step gives $|z_{j+1}|\ge |z_j|^2/2$. Use $G=\lim 2^{1-j}\log^+|z_j|$.

Here is a quantitative form of the geometric fact we use. Suppose $R\le1/8$, $x\in M$ and
$$
                    0<M_x(2R)\le L M_x(R)
$$
with $L\ge1$. Then $B(x,2R)\setminus M$ contains at least $c_1R/r$ disjoint disks of radius $r=cR/(1+\log L)$ for absolute $c,c_1>0$. The same holds on decreasing $c$.

To see this let $y$ be a point with $G(y)>0$ and $\operatorname{dist}(y,M)\le r\le R/16$. There is a probability measure $\sigma$ on $M$ whose distribution of distances from $y$ is uniform on $[r,2r]$. Indeed the distance function assumes all these values by connectedness and diameter. Use a weak limit of equally weighted points at equally spaced radii. Since $\sigma(B(w,v))\le 2v/r$, the potential
$$
                 U(w)=\int\log\frac{4r}{|w-z|}\,d\sigma(z)
$$
is continuous by truncation and bounded above by an absolute constant $C$. It is nonpositive on $|w-y|=8r$ and $U(y)\ge\log 2$. On the boundary of $B(y,8r)\setminus M$ the function $G/M_y(8r)+U/C$ is at most one. The maximum principle now gives $M_y(8r)\ge(1+c_0)G(y)$ with $c_0>0$ absolute.

Take the radii $R+8ir$, $0\le i<\lfloor R/(16r)\rfloor$, about $x$. On each circle take a maximizer of $G$ on the corresponding disk, using subharmonicity. Each time the maximizer has distance at most $r$ to $M$, the next maximum grows by a factor at least $1+c_0$. Thus there are at most $\log L/\log(1+c_0)$ such indices. Choosing $c$ small enough leaves at least half the indices with distance greater than $r$ to $M$. Their disks of radius $r$ are disjoint by radial separation and lie in $B(x,2R)$.

## 4. Counting the surviving squares

Take $0<\delta\le1$, $\delta\le d\le\log 4$ and restrict to $e^{dn}\le |D|\le e^{(d+\eta)n}$. Use
$$
      T=\left\lfloor\frac{dn}{2\log 2}\right\rfloor-5,\qquad
      R_j=2^{-j}/16,\qquad 0\le j<T .
$$
The ratios $M_b(2R_j)/M_b(R_j)$ telescope to at most $C2^n$ by (7). For at least half the indices each ratio is at most $\exp(C_1/\delta)$ for large absolute $C_1$, uniformly over the interval of $d$. At each of these scales §3 supplies $\gtrsim 1/\delta$ disjoint disks of radius $c_4\delta 2^{-j}$ missing $M$ inside $B(b,2R_j)$.

Use nine dyadic grids translated by vectors in $\{0,1/3,2/3\}^2$, with the translation fixed across all levels within each grid. At each depth $j\ge0$ one grid puts $b$ at distance at least $2^{-j}/3$ from all edges of its square. Hence every one of the disks lies inside that square. For
$$
             H=\left\lceil\log_2(C_2/\delta)\right\rceil
$$
with a large absolute $C_2$, each disk contains a descendant $H$ levels down missing $M$ entirely. Thus a fraction at least $\omega=c_5\delta$ of the $4^H$ descendants is missing, with $c_5>0$ absolute. Call such an ancestor deficient.

For each center choose one grid and one residue modulo $H$ for which at least $T/(18H)$ of the depths in $[0,T)$ are deficient ancestors in that grid and that residue class. These blocks of $H$ steps do not overlap. Fix those choices and one record from §2. Use depth
$$
                J=\left\lceil\frac{(d+4\eta)n}{\log 2}\right\rceil+2 .
$$
It exceeds $T+H$ for large $n$, and each square at depth $J$ contains at most one center with this record by (6).

The number of occupied depth-$J$ squares with these choices is at most
$$
                    C 4^J(1-\omega)^{T/(18H)} .                   \tag{8}
$$
To check this, give one unit of mass to each of the boundedly many initial squares meeting $M$. Normally divide by four at each step. At designated depths divide instead by $4^H$ among descendants $H$ levels down, or by $(1-\omega)4^H$ among just the descendants meeting $M$ when the ancestor is deficient. Total mass cannot increase. Each counted leaf receives at least $4^{-J}(1-\omega)^{-T/(18H)}$. This also handles the fact that the deficient levels may vary with the individual paths.

Summing the bounds over grids, residues and records gives
$$
 \#\{b:n,\ e^{dn}\le|D|\le e^{(d+\eta)n}\}
 \le \exp\left((2d+8\eta-\beta_\delta)n+o_{\delta,\eta}(n)\right),
 \quad \beta_\delta=\frac{c_3\delta^2}{1+\log(1/\delta)}.           \tag{9}
$$
Here $c_3$ is an absolute positive constant, since $T\gtrsim\delta n$ and $\omega=c_5\delta$. Take $\eta=\beta_\delta/32$ and cover $[\delta,\log4]$ by finitely many such intervals. By (3) the three summands in (1) are bounded by $e^{-2dn+o(n)}$ on each band. This proves (1), with e.g. $\kappa_\delta=\beta_\delta/2$ for sufficiently large $n$ depending on $\delta$. The estimate for larger $\delta$ follows by inclusion.

## 5. Consequences for the scalar

For all $\delta>0$, (6) with arbitrarily small fixed $\eta$ and $d=\delta$ bounds the number of terms with $|D|<e^{\delta n}$ by $\exp(2\delta n+o(n))$. Also (1) gives
$$
          \limsup_{n\to\infty}\frac1n
             \log\sum_{b:n}(s_b+|A|^{-2}+|D|^{-2})\le0.             \tag{10}
$$
Indeed the terms in the remaining range are individually at most $e^{o(n)}$ by (3), and we can let $\delta\downarrow0$.

The absolute values of the terms deleted from [the first multiplier sum](LinearPhase.md#1-the-result) are at most $2s_b$ including the factor $1/2$ in (2). The sum of these bounds over all discarded centers is finite. Dividing by $\log N$ makes their contribution vanish, proving (2). For the diagonal version, choose strictly increasing integers $n_j$ so late that the discarded sum of $s_b$ with $\delta=1/j$ from $n_j$ on is at most $2^{-j}$. Take $\delta_n=1/j$ on $[n_j,n_{j+1})$, making any finite initial choice. This preserves summability. For each fixed $j$, beyond $n_j$ the upper exponential rate of the retained count is at most $2/j$, as required.

The same deletion works for all multiplier coefficients together on a disk slightly larger than the unit disk. Indeed the [uniform chart bound](PeriodTrace.md) gives $|g_b(v)-b|\le C s_b$ on a common disk $|v|\le1+\epsilon$, so the deleted terms in [the angular version](LinearPhase.md) are absolutely summable on smaller disks even after differentiation. The geometric means in [the center calculation](CenterMeans.md) give a different perspective. By count almost all centers lie in a range that is negligible for (2).

The estimate concerns a linear weighted sum of radii with cancellation. It does not allow any finite set of omitted periods in the ordinary positive area sum to be declared negligible. In particular the centers left in (2) still have unbounded periods.
