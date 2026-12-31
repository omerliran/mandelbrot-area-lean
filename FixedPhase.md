# Two fixed central targets for the full sequence

31 December 2026. Informal. Continue [CriticalOrder](CriticalOrder.md) with $f(z)=z^2+c$, $D=2^n$, $w_y=(f^n)'(y)/D$, $a=m(M)$ and $dm=dA/\pi$. Count points and roots with algebraic multiplicity. Put
$$
  R_n(c,x)=\prod_{f^n(y)=y}(w_y-x),\qquad J_n(x)=\sum_{R_n(c,x)=0}|c|^2 .
$$
There is a single computable real $\alpha\in[1,2]$, determined by algebraic comparisons only, with
$$
             \boxed{\displaystyle
             \lim_{n\to\infty}\frac{J_n(2\alpha)-J_n(\alpha)}{2^n}
                      =a\log 2 .}                                  \tag{1}
$$
The limit is unchanged if $J_n(\alpha)$ is replaced by $J_n(-\alpha)$. The same pair of conclusions holds for every $\alpha\in\mathbb C\setminus\{0\}$ outside a set of Hausdorff dimension zero. We give a rational version with $O(\log n)$ bits as well. The target selection uses counts of critical points of the multiplier on a marked curve. The limit needs no averaging in the target or the iterate, and no assumption on the nonhyperbolic area.

The computable $\alpha$ need not be algebraic, and the argument does not establish the assertions at the specified value $\alpha=1$. Most importantly, it does not evaluate the difference in (1) independently. A closed expression for the area is still missing.

## 1. Uniform control from counting branch points

Consider the algebraic curve and functions
$$
   F=f_c^n(y)-y=0,\qquad W=(f_c^n)'(y)/D,\qquad
               Q=F_y W_c-F_c W_y.
$$
At $W\ne1/D$, $F_y=DW-1\ne0$, so $c$ is a local coordinate. The projection to $W$ is a proper branched cover over any bounded disk missing $1/D$ since large $|c|$ gives a lower bound $\sqrt{|c|-2\sqrt{|c|}}$ for all orbit moduli, and $y$ is bounded when $c$ is bounded. Its degree is $nD/2$ by the monicity of $R_n$ in $c$ and the product over marked points. No component has constant $W$, by the polynomial identity and finiteness of the projection to $c$.

For any target set $E$ missing $1/D$, let $N_n(E)$ count critical points of this projection over $E$ with ramification orders. These are exactly the zeros of $Q$ there with their orders, since $dW/dc=Q/F_y$. They satisfy
$$
                          N_n(E)\le 2nD .                            \tag{2}
$$
Indeed $\operatorname{Res}_y(F,Q)$ is a nonzero polynomial in $c$, by generic separability and nonconstancy on every branch. Along any periodic orbit as $|c|\to\infty$, orbit coordinates are $O(\sqrt{|c|})$, and the two partial derivatives of $f_c^j(y)$ are $O_n(|c|^{j/2})$ by the recursion. Differentiate $W=\prod_{j<n} f_c^j(y)$ to bound its partial derivatives by $O_n(|c|^n)$. Thus $Q=O_n(|c|^{3n/2})$ there. Taking the product over $D$ roots bounds the degree by $2nD$. Simple marked points contribute their full vanishing orders. Remaining factors give no poles, including at collisions of other branches.

Fix a compact annulus of targets. For $n$ sufficiently large and $x$ therein, choose $R$ below a fixed small constant so that $B(x,R)$ misses $1/D$. Take a fixed large parameter disk $B$ containing $M$ and all parameters over all these disks. Let $\nu_n$ be the pushforward to $W$ of $dm(c)$ on $B$ times the uniform marked list. For $0<r\le R/4$,
$$
 \boxed{\displaystyle \int\log^+\frac{r}{|u-x|}\,d\nu_n(u)
              \le C\left(n\frac{r^2}{R^2}+
                         \frac{N_n(B(x,R))}{D}\right).}               \tag{3}
$$
Over $B(x,R)$ every connected component of degree $d>1$ costs at least $d-1$ units of ramification. Indeed the local monodromies around the finitely many branch values generate a transitive action. A cycle of length $l$ decomposes into $l-1$ transpositions, and the resulting graph needs at least $d-1$ edges. Thus the sum of the degrees on these components is at most $2N_n(B(x,R))$.

On each component the sum $J(t)$ of $|c_i(t)|^2$ over its inverse sheets is continuous subharmonic and bounded by $C d$. Off branch values $\Delta J=4\sum_i |c_i'(t)|^2$ with no extra atoms by continuity. The component's contribution to $\nu_n$ is $(4\pi D)^{-1}\Delta J$ by the change of variables in the local coordinate $c$. By Jensen its contribution to the logarithm integral is bounded by $C d/D$. On degree-one components Cauchy bounds $|c_i'|\le C/R$ on the half disk, improving this bound to $C(r/R)^2/D$. Summing proves (3).

## 2. A sufficient condition at a prescribed target

It suffices that at both nonzero targets $x,y$ and some constant $C_0>0$,
$$
             N_n(B(x,n^{-C_0}))=o(D)                               \tag{4}
$$
and similarly at $y$. The same assertion holds for sequences $x_n\to x$ and $y_n\to y$ with counts at their actual positions. In that case
$$
 \frac1D\sum_{f^n(z)=z}
              \log\left|\frac{w_z-x_n}{w_z-y_n}\right|
    \ \xrightarrow{L^1(B)}\ \frac12\log|x/y|\ \mathbf1_M(c).           \tag{5}
$$
Indeed the difference of logarithms clipped below at a fixed small distance from each target is a continuous function on the sphere, vanishing at infinity. The functions converge uniformly as the targets converge. Thus [UniformMultipliers (1)](UniformMultipliers.md) gives (5) for clipped logs by bounded convergence, using the two-point collapse on $M$ except at $0,-2$, and escape elsewhere.

For the discarded part take $R=n^{-C_0}$, $r=R/n^2$ in (3). The depth up to $\log(1/r)$ costs $O(\log n)$ times the fraction in a fixed annulus about zero, which tends to zero in integral even with this factor by [UniformMultipliers (2)](UniformMultipliers.md). The deeper part tends to zero by (3) and (4). When both counts are $O(D/n^2)$, convergence holds also almost everywhere in $c$ since the deeper parts are summable in integral and the moderate estimates hold at each fixed $c\ne0,-2$. By the disk mean formula,
$$
        \frac{J_n(x_n)-J_n(y_n)}D
        =2\int_B\frac1D\sum_{f^n(z)=z}
              \log\left|\frac{w_z-x_n}{w_z-y_n}\right|\,dm(c).
$$
This proves the root-sum assertion with limit $a\log|x/y|$.

## 3. One fixed target and a rational alternative

Start with the leftmost interval of length $2^{-32}$ in $[1,2]$. For $k=64,128,256,\ldots$ divide the current closed dyadic interval into children of length $2^{-k}$ and keep the leftmost child $I$ satisfying
$$
 N_n\{u:\operatorname{dist}(u,dI)\le 2^{-k}\}
              \le D\,2^{-k/8}
       \quad (1\le n\le 2^{k/16},\ d\in\{1,-1,2\}).
$$
For fixed $n,d$ each point is in at most four of the tested neighborhoods. By (2) at most $24\cdot 2^{k/8}\sum_{n\le2^{k/16}}n\le24\cdot 2^{k/4}$ children are excluded, fewer than $2^{k/2}$. All comparisons are algebraic, using the roots of $F,Q$ and orders by differentiation along $F=0$ off $DW=1$. The chosen intervals determine a computable real $\alpha$. For any $n$ take the first level $k\ge16\log_2 n$. The radius $2^{-k}$ then has logarithmic depth $O(\log(2n))$ and the three counts are bounded by $D/n^2$. This proves (1).

Alternatively, for $n\ge3$ test $q_j=1+j/n^5$, $1\le j\le n^3$. For each $d\in\{1,-1,2\}$ the disks $B(d q_j,n^{-6})$ are disjoint as $j$ varies. Choose the first $j$ with the sum of the three counts at most $6D/n^2$, which exists by (2). These rational scales tend to one and use $O(\log n)$ bits. They give (1) with the chosen scale in place of $\alpha$ at each $n$.

## 4. Dimension of the exceptional set

On the compact annulus fix $0<\theta<\epsilon$ from [UniformMultipliers (2)](UniformMultipliers.md). For $R=e^{-n^\theta}$, the set of targets where $N_n(B(x,R))>D/n^2$ can be covered by at most $2n^3$ disks of radius $2R$. Indeed use (2) on a maximal disjoint collection of the radius-$R$ disks. The limsup set has Hausdorff dimension zero by summing every positive power of the covering radii. Outside it the argument in §2 applies with this $R$ and $r=R/n^2$, since even $O(n^\theta)$ times the central fraction tends to zero in integral and pointwise off the two exceptional parameters. Taking a countable exhaustion of the punctured plane and including the dilations needed for both pairs in (1) proves the dimension assertion.

One can even get every finite $L^p(B)$ in (5) for fixed targets outside a dimension-zero set. For an integer $K>1$ consider all integer levels $l\ge K\log_2 n$, and exclude at each level the targets with $N_n(B(x,2^{-l}))>D\,2^{-l/K}$. The same packing argument gives a cover by $2n\,2^{l/K}$ disks of radius $2^{1-l}$. The limsup in $n$ of these unions over $l$ has dimension at most $3/K$ by geometric summation. Off this limsup, at all sufficiently large $n$, (3) with $r=e^{-t}$ and $l=\lfloor t/(2\log2)\rfloor$ costs $O_K(e^{-\delta_K t})$ for $t\ge C_K\log(2n)$ and some $\delta_K>0$. Using the same estimate at $t-1$ bounds the mass at depth at least $t$. Integration of the tails gives all finite moments there. For the shallower part use $O_K(\log(2n))^p$ times the central fraction and (2) of UniformMultipliers. Jensen passes the bound to the averaged functions of $c$. For the pair use the union of the displaced bad sets for each $K$ and then intersect over $K\to\infty$. This still gives dimension zero.

None of these size estimates excludes a given individual target. At the prescribed $\pm1,2$ the sufficient condition (4) remains to be proved or bypassed.

## 5. One univariate polynomial suffices for every test at a given $n$

Define
$$
       A=\mathbb Q[c,y]/(F,Q),\qquad
       P_n(U)=\det(U I_A-\mathrm{mult}_A(W)).
$$
Then
$$
          \deg P_n=(n-1)D,\qquad
          N_n(E)=\#\{P_n(U)=0:U\in E\}\quad (1/D\notin E).            \tag{6}
$$
Thus the construction in §3 needs only a single polynomial over the rationals at each period, counting its roots with multiplicities. This also sharpens (2). A discriminant of the parameter roots could count collisions between distinct marked sheets, so we compute on the marked curve itself.

Indeed $\mathbb Q[c,y]/(F)$ is free of rank $D$ over $\mathbb Q[c]$. Multiplication by $Q$ has nonzero determinant $L(c)=\operatorname{Res}_y(F,Q)$. Its cokernel is $A$, of dimension $\deg L$ over $\mathbb Q$ by Smith normal form. Reduction is finite since $L$ vanishes in $A$ by the adjugate identity.

On any local orbit branch for large $|c|$ write $z_j=f^j(y)$ with indices taken cyclically. The total derivatives satisfy $z_j'=(z_{j+1}'-1)/(2z_j)$. As every $|z_j|\sim \sqrt{|c|}$, bounding the maximum gives $\max_j|z_j'|=O(|c|^{-1/2})$. Now $z_j^2=z_{j+1}-c$ gives $z_j'/z_j=(1+O(|c|^{-1/2}))/(2c)$. Thus
$$
              Q=(DW-1)\frac{dW}{dc}
                 =\frac{nD}2(-1)^n c^{n-1}
                          (1+O_n(|c|^{-1/2})).
$$
Taking the product gives $\deg L=(n-1)D$ and leading coefficient $(nD/2)^D$.

Over $\mathbb C$ the finite algebra splits into local factors. On each, multiplication by $W$ is its value at the point plus a nilpotent operator, so its multiplicity in $P_n$ is the local length. Off $W=1/D$ the curve $F=0$ is a smooth graph over $c$. This length equals the order of $Q$ on the graph, hence the order of $dW/dc$. This proves (6). For example $P_2(U)=U(U-1/4)^3$. On the fixed branch $c=y-y^2$ one has $W=y^2$ and $Q=-2y(2y+1)$. On the other branch $c=-1-y-y^2$, $W=c+1$ and $Q=-(2y+1)^2$. At the intersection the lengths add.
