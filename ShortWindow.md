# A logarithmic window at the area endpoint

Informal proof for review, December 31, 2026. We prove a polynomial estimate for the **absolute** contributions on every escape shell. In [ExteriorDisk](ExteriorDisk.md) the exceptional window for the scalar at $t=2$ had length $O(\log^2 k)$. Here it has length $O(\log k)$. We do not claim the sum on this remaining window tends to zero.

Use $f_c(z)=z^2+c$, the dynamical escape rate $g_c$, its logarithmic derivative $h_c=2\partial_z g_c$ on the escape set, and
$$
 \begin{aligned}
 P_i(c)&=f_c^i(c), &D_{i,j}&=\prod_{i\le v<j}2P_v, &D_j&=D_{0,j},\\
 G(c)&=g_c(c), &T&=\sum_{i\ge0}1/D_i, &F_k&=P_k h_c(P_k).
 \end{aligned}
$$
Primes on $P_i$ mean parameter derivatives. Write $dm=dA/\pi$, $a=m(M)$ and $E_m=\{2^{-m-1}<G\le2^{-m}\}$. In integrals $m$ as an integer subscript is distinct from the normalized measure. For $0\le k\le m$ put $L=2^{m-k}$. The main estimate with absolute constants is
$$
     \boxed{\displaystyle
     \int_{E_m}\frac{|D_{k,m}|}{L}\,dm
                    \le C(m+2)^C L^{-1/1000}.}                      \tag{1}
$$
Section 8 extends (1) to the entire filled sublevel and derives a root-sum estimate in the terminal target variable.

We did not optimize the power. It is also valid with $|F_k|$ in the integrand by [ExteriorDisk (11)](ExteriorDisk.md#3-a-local-energy-and-the-square-bound). The supremum of either integrand is $O(L)$, so e.g. the integral of its power $1+1/2000$ is at most $C(m+2)^C L^{-1/2000}$.

The proof combines a bound for arbitrary suffixes, a cover adapted to **small** parameter derivatives and an exclusion of an exceptional regime by grouping poles. That last step detects rapid growth along a segment of the critical orbit. A bound from the pole at the critical value alone gives no decay at the first moment.

## 1. Shell notation and available bounds

Write $X\lesssim_* Y$ when $X\le C(m+2)^C Y$, with changes in the absolute constants allowed. We may suppose $m$ large. Whenever needed we may also assume $L$ exceeds any one sufficiently large fixed polynomial in $m+2$. Otherwise the trivial bound $O(L)$ gives (1) with an increased polynomial.

The following quantities are defined pointwise on $E_m$, with the minimum of an empty list of orbit moduli taken to be one after clipping:
$$
 \begin{aligned}
 r&=\min(1,|P_i|:0\le i<k), &s&=\min(1,|P_i|:k\le i<m),\\
 z&=\min(r,s),                 &d&=|D_k|,\\
 A&=|D_{k,m}|/L^2,             &\tau&=|T|,\\
 U&=Lz^2,                      &\alpha&=\tau/z^2,\qquad R=r/z.
 \end{aligned}
$$
Use the following estimates:
$$
 \begin{gathered}
   |D_i|^{-1}\lesssim_*1,\qquad |D_{i,j}|\le C4^{j-i}\quad(0\le i\le j\le m),
             \qquad A\le C s,\\
   |D_i|\lesssim_* d/r\quad(0\le i\le k),\qquad
        d^{-1}+\alpha^{-1}+\tau\lesssim_*1,\\
     |D_{k,m}|/L\le C\,2^k|\nabla G|/(d\tau).                       \tag{2}
 \end{gathered}
$$
The first line follows by the cubic lower bound and the upper bound $|P_i|\le2+C4^{i-m}$ in [MarkedStability (14)](MarkedStability.md), retaining a factor at the minimum for the bound on $A$. The first inequality of the second line uses [FreeEndpoint (1)](FreeEndpoint.md) for the segment from $i$ to $k$. The upper bound for $\tau$ follows by the cubic bound and the geometric tail after $m+O(1)$ steps. The last inequality follows from $2\partial_cG=2^{-m}D_m T h_c(P_m)$ since $|h_c(P_m)|$ is uniformly bounded above and below on these levels.

Here is the reciprocal estimate, including the part used again later. On a fixed large dynamical sublevel containing the disk $|w|\le10$ we have
$$
             \mathcal Q(w)=\sum_{i\ge0}\frac{1}{D_i(w-P_i)},\qquad
                     \int|\mathcal Q|\,dm\lesssim_* \tau             \tag{3}
$$
by [MarkedStability (7)](MarkedStability.md#a-reciprocal-series-on-the-exterior). The pole at $P_0=c$ has residue one. The other poles satisfy $|P_j-c|=|P_{j-1}|^2\ge c_1 z^2$ for an absolute $c_1>0$, since from step $m$ on the moduli are bounded away from zero. Integrating over circles of radii below $c_1 z^2$ about $c$ proves $z^2\lesssim_*\tau$.

Split $r,s,d,A,\tau$ into dyadic bins. There are polynomially many bins by (2), since $|P_j|\ge c(m+2)^{-3}4^{-m}$ through $m-1$ and $|D_{k,m}|=|D_m|/d$. When estimating an integral on a bin, use the symbols for any representative values on it, with bounded factors understood. If
$$
             X=\int_{\rm bin}\frac{|D_{k,m}|}{L}\,dm,
$$
then
$$
                 m(\text{bin})\lesssim_* z^2,\qquad
                 X\lesssim_* U A.                                  \tag{4}
$$
Indeed these use [WeakSquare (2)](WeakSquare.md) for the minimum through $m$. A small mark forces $|c|\le2$, and for larger minima bounded area suffices.

## 2. Two available parameter disks

For the rest of the proof assume $U\ge L^{-1/1000}$. We can take $H=1$ in all bins. We can **also** take $H=L^{1/100}$ under the additional conditions
$$
      r=z,\qquad U\le L^{1/100},\qquad \alpha\le L^{1/100},
                      \qquad d\ge L^{1/25}.                         \tag{5}
$$
Fixed constant factors at the thresholds are harmless. With $P$ a sufficiently large polynomial in $m+2$, set
$$
              h=\frac{r^2 H}{P d}.
$$
For every $c$ in the bin and $|u|\le100h$ we claim
$$
 \begin{split}
   |u|&\le \epsilon r^2,\\
   |v_i|&\le r/8\quad(0\le i<k),\quad |v_k|\le\epsilon r^2,
                          \qquad v_i=P_i(c+u)-P_i(c),              \tag{6}
 \end{split}
$$
where $\epsilon>0$ can be chosen arbitrarily small by increasing $P$. The first bound follows from the lower bound for $d$, or (5).

For $H=1$ use [ExteriorDisk §2](ExteriorDisk.md#2-a-parameter-disk-with-small-green-function) with the polynomial suffix bound in (2). Explicitly,
$$
        v_j=P_j' u+D_j\sum_{i<j}v_i^2/D_{i+1}.                     \tag{7}
$$
For a polynomial $B_0$ bounding $2|P'_j/D_j|$ through $k$, induct with $|v_j|\le B_0 |D_j||u|$. The quadratic sum is at most $B_0^2 |u|^2\sum_{i<k}|D_i|/(2|P_i|)\lesssim_* |u|^2 d/r^2$, sufficient by the choice of $P$. This proves (6) with (2).

For the enlargement use [FreeEndpoint (4)](FreeEndpoint.md#3-what-will-be-used-for-the-area) to get $|P_j'|\le |D_j|\tau+B_1/r$ for $0\le j\le k$ with a polynomial $B_1$, since $z=r$. Instead induct with
$$
            |v_j|\le \lambda |D_j| r^2/d + B_1 |u|/r
                         \qquad (0\le j\le k)
$$
where $\lambda$ is a sufficiently small inverse polynomial, chosen before $P$. The induction hypotheses give
$$
 \sum_{i<j}\frac{|v_i|^2}{|D_{i+1}|}
   \lesssim_* \lambda^2 r^2/d + |u|^2/r^2 .
$$
Here use the previous sum for the first term and $|D_{i+1}|^{-1}\lesssim_*1$ for the second. Since $H^2\le d$ and $H\tau\le C L^{-97/100}$ by (5), both this sum and $\tau |u|$ are at most $\lambda r^2/(2d)$ by first fixing $\lambda$ and then $P$. This proves the induction by (7), including its initial case. Now (2) gives (6).

Take $l=k+\lfloor \log_2(1/r)\rfloor$, using a representative radius at most one. We have $l\le m$ since $r\ge z\gtrsim L^{-0.501}$. Throughout the disk in (6), $P_l$ stays uniformly bounded. Indeed all products of consecutive multipliers between $k$ and $m$ are bounded by $C4^{\rm length}$ at the original parameter. The recursion for the difference gives
$$
  |v_{k+j}|\le C4^j\epsilon r^2+
                    C\sum_{i<j}4^{j-i}|v_{k+i}|^2.
$$
Induct with bound $2C4^j\epsilon r^2$ through $l-k$ using $4^{l-k}r^2\le1$ and small $\epsilon$. We will use the same argument also for shorter disks starting at $l$.

## 3. Covering where the parameter derivative is small

We use a simple analytic covering fact. Suppose $g$ is holomorphic on the disk of radius 4 about zero, $|g|\le1$ there and $0<\eta<1/2$. The subset of the unit disk where $|g|\le\eta$ can be covered by at most
$$
                   C(1+\log(1/\eta))^4
$$
disks, centered on the subset and of radii at most $1/8$, such that on their fourfold dilations $|g|\le C\eta$. It also works for any prescribed subset of that set with centers chosen in the prescribed subset.

To prove this, truncate the Taylor series at degree $n\le C(1+\log(1/\eta))$, $n\ge1$, with uniform error at most $\eta$ on the disk of radius 2. Call the polynomial $p$. If constant, use a fixed finite cover. Otherwise put $b(x)$ equal to the distance to its nearest zero, clipped to $[\eta,1]$. On a disk about $x$ of radius $b(x)/(8n)$ the polynomial stays $O(\eta)$ if $|g(x)|\le\eta$. For nearest distance at least $\eta$ this follows by multiplying the bounds $1+1/(8n)$ for the change in modulus of its linear factors. For smaller distance use the Cauchy derivative bound for $g$ itself instead.

Group $b$ dyadically. In a group with upper radius $b_0$ and $b\ge b_0/2$, successive centers separated by at least $b_0/(100n)$ give the required cover by disks of that radius once the set is maximal. There are $O(n^3)$ centers per group by packing: either $b_0$ is comparable to one, or all those centers lie within $b_0$ of the at most $n$ zeros. This proves the fact (using $g$ directly when needed).

Take a mesh of side $h$ and the squares meeting the bin. Their number is
$$
                       \lesssim_* r^2/h^2.                          \tag{8}
$$
For small $r$ this follows from (6): a mark through $k-1$ has modulus at most $3r$ on the entire square, so apply WeakSquare to their union. For $r$ bounded below use bounded area.

On each occupied square, scaled about a bin point by $h$, the function $hP_l'$ is bounded on a disk of radius 10 by the Cauchy estimate from §2. But **at bin points** we have
$$
 h|P_l'| \le h(|D_l|\tau+C(m+2)^C/s)
     \lesssim_* H\left(\tau+\frac{r^2}{sd}\right)=:\eta_0,            \tag{9}
$$
by (4) of FreeEndpoint on the tail starting at $l$ and $|D_l|\le C d/r^2$. Also $h\le\eta_0$ and $\log^+(1/\eta_0)=O(m+1)$ by (2). Apply the covering fact after scaling by twice the mesh size, with a polynomial multiple of $\eta_0$ as threshold, or use the bounded derivative directly if this threshold is large. Each square's bin points are now covered by polynomially many disks $J$, centered at bin points, with
$$
     |P_l(x)-P_l(c_J)|+|x-c_J|\lesssim_*\eta_0 \qquad (x\in 4J)
$$
where $c_J$ denotes the center. In particular we do not pay an inverse power of the small threshold in the number of disks.

## 4. A second estimate on each bin

Now on $4J$,
$$
                    G\lesssim_* 2^{-k}(L^{-1}+r\sqrt{\eta_0}).       \tag{10}
$$
Indeed, using the difference estimate at the end of §2 up to $m-l$ or until $4^j$ times the initial error bound reaches a small constant, the mark at $l+j$ remains bounded. This gives $G\le C2^{-l-j}$. If already above the threshold use $j=0$ and the uniform bound for $P_l$ instead. Since $2^{-l}\asymp 2^{-k}r$, this proves (10).

On each disk $J$ we have
$$
             \int_{J\cap E_m}|\nabla G|^2\,dm
                         \le C2^{-m}\sup_{4J}G .
$$
This is the cutoff and coarea estimate in [ExteriorDisk (10)](ExteriorDisk.md#3-a-local-energy-and-the-square-bound). In detail apply the positive distributional Laplacian of $(G-u)_+$ for $u>0$ to a smooth nonnegative cutoff equal to one on $J$ supported in $4J$. Its Laplacian has bounded integral in absolute value independently of radius. This bounds the arc integral of $|\nabla G|$ on $J\cap\{G=u\}$ by $C\sup_{4J}G$. Integrate in $u$ over the shell.

Use (8), (10), Cauchy–Schwarz and (2), (4) to get
$$
   X\lesssim_* \frac{z\,r}{d\tau h}
           \left(L^{-1}+L^{-1/2} r^{1/2}\eta_0^{1/4}\right).
$$
Substitution gives the second bin estimate
$$
  \boxed{\displaystyle
    X\lesssim_* \frac{1}{UR\alpha H}
      +\frac{1}{H^{3/4}U^{1/2}}
        \left(\frac1{R^{1/2}\alpha^{3/4}}
                  +\frac1{\alpha(sd)^{1/4}}\right).}                \tag{11}
$$

## 5. Reducing to one configuration

Here are all the comparisons with $L^{-1/1000}$. We have $R\ge1$ and $\alpha,d$ are bounded below up to polynomial factors.

* If $U<L^{-1/1000}$ use (4) directly.
* If $U>L^{1/100}$ and $s\le U^{-3/2}$, then $X\lesssim_* U^{-1/2}$ by (4). For $s>U^{-3/2}$ the right side of (11) is at most a polynomial times $U^{-1/8}$, again enough.
* Now $L^{-1/1000}\le U\le L^{1/100}$. If $A<L^{-1/80}$ then $UA\le L^{-1/400}$. Otherwise $s\ge c_2 L^{-1/80}$ and $z=r$, since $z\le L^{-0.495}$.
* If $\alpha>L^{1/100}$ use (11) with $H=1$. Its terms have exponents at most $0.001-0.01$, $0.0005-0.0075$, and $0.0005-0.01+1/320$, respectively.
* If $d\ge L^{1/25}$ in the remaining case, take $H=L^{1/100}$ in (11). Here $sd\gtrsim1$, and all three terms satisfy the required bound.

The remaining configuration therefore has
$$
 \begin{aligned}
 & A\ge L^{-1/80},\qquad s\gtrsim L^{-1/80},\qquad
                 L^{-0.5005}\le z=r\le L^{-0.495},\\
 & d\le L^{0.04},\qquad \tau\le L^{-0.98},\qquad
           |D_i|\lesssim_* L^{0.5405}\quad(0\le i\le k).           \tag{12}
 \end{aligned}
$$
As before constant factors may be inserted at all these thresholds. The last inequality uses (2).

## 6. Rapid expansion forbids the pole cancellation in (12)

Suppose (12) holds, and put
$$
             b=L^{-4/5},\qquad t=\lfloor 0.34\log_2 L\rfloor .
$$
From the lower bound on $A$ and the upper product bound, for every $0\le j\le m-k$,
$$
                     |D_{k,k+j}|\ge c_3 4^j L^{-1/80}.               \tag{13}
$$
We use the poles of (3) near $P_k$.

**Shadowing over $t$ steps.** If $|P_i-P_k|\le2b$, then
$$
               |P_{i+j}-P_{k+j}|\le C4^j b\quad(0\le j\le t).
$$
Indeed this is the same orbit difference estimate with no parameter change, since $4^t b\le L^{-0.12}$. As $|P_{k+j}|\ge s$ for $0\le j<t$, the relative errors through $t-1$ are $O(L^{-0.1075})$. In particular the product of the first $t$ multipliers from $i$ has modulus at least $c_4 L^{0.6675}$. If $i\le k-t$ this is impossible: $|D_{i+t}|\lesssim_* L^{0.5405}$ and $|D_i|^{-1}\lesssim_*1$. We used that $L$ can be taken larger than a sufficiently large fixed polynomial in $m+2$.

**Two visits.** For $i<j$ with both marks at distance at most $2b$ from $P_k$ and $p=j-i\le t$, we claim
$$
                            |D_{i,j}|\ge3^p.                       \tag{14}
$$
Both length-$t$ lists starting at $i,j$ have the above relative error against the list starting at $k$. In the list starting at $i$, the entries $p$ apart therefore have ratios $1+O(L^{-0.1075})$ whenever both are in the list. With $M=p\lfloor t/p\rfloor$ this gives
$$
             |D_{i,j}|^{M/p}\ge(1-o(1))|D_{k,k+M}|
                               \ge c_5 4^M L^{-1/80}.
$$
Indeed one compares each of the first $M$ factors with the corresponding one in the initial block of length $p$, using in all $O(t^2)$ comparisons. Since $M\ge t/2$ and $0.17\log_2(4/3)>1/80$, the last quantity exceeds $3^M$ for large $L$. This proves (14).

**Integration around the cluster.** For any radius $b<\rho<2b$ missing poles on the circle about $P_k$, keep first the enclosed poles of indices $i<k+t$. They include $k$, and their successive gaps are at most $t$ by the first paragraph. Thus the moduli of the residues $1/D_i$ decrease by at least a factor of three between consecutive entries. By the geometric sum their total has modulus at least half that of the first, hence at least $1/(2d)$.

The omitted terms have
$$
                   \sum_{i\ge k+t} |D_i|^{-1}
                       \lesssim_* d^{-1} L^{-0.6675}
$$
by (13) and the geometric tail after $m+O(1)$. This is at most $1/(6d)$ under our polynomial threshold on $L$. Hence on all these circles the enclosed residue sum has modulus at least $1/(3d)$. The circles lie in the domain in (3). Integrating the absolute value around each and then in its radius gives
$$
                    L^{-0.84}\le b/d\lesssim_* \tau
                               \lesssim_* L^{-0.98},
$$
a contradiction. This proves (1) after summing over the polynomial number of bins.

## 7. The endpoint and what remains

Use the inverse parameter map $\Psi$ of [ExteriorDisk](ExteriorDisk.md). With the notation there,
$$
      I_k=\lim_{\rho\downarrow1}\operatorname{avg}_{|w|=\rho}
                \overline{\Psi(w)}\,w\Psi'(w) F_k(\Psi(w)).
$$
By [ExteriorDisk (13)](ExteriorDisk.md#4-convergence-on-the-disk-and-the-remaining-endpoint-term), $I_k-a=-\int_{\mathbb C\setminus M}(F_k-1)\,dm$ for $k\ge1$. The part $G>2^{-k}$ tends to zero by dominated convergence as in that proof. The integral of 1 on $0<G\le2^{-k}$ tends to zero by continuity of area. For an absolute constant $B$ sufficiently large, summing (1) for $m-k>B\log(k+2)$ gives $o(1)$, in fact any prescribed negative power of $k+2$ with $B$ chosen accordingly. Thus
$$
     \boxed{\displaystyle
        I_k-a=-\sum_{0\le j\le B\log(k+2)}
                                  \int_{E_{k+j}}F_k\,dm + o(1).}     \tag{15}
$$
In particular $I_k$ has at most polynomial growth and the scalar coefficients $2^{-k}(I_k-I_{k-1})$ of [ExteriorDisk §4](ExteriorDisk.md#4-convergence-on-the-disk-and-the-remaining-endpoint-term) are bounded by $C(k+2)^C2^{-k}$. The first statement also follows by summing (1) over the entire tail starting at $k$.

Every fixed $j$ term in (15) tends to zero since $|F_k|\le C2^j$ there. A summable bound in $j$ independent of $k$ would suffice for convergence of $I_k$. The polynomial in (1) still prevents this inference. Nor would convergence alone supply a finite expression for $a$. No Lean verification of the present estimates is claimed.


## 8. The filled sublevel and almost every terminal target

For every fixed $B>0$, we also have
$$
       \int_{K_m(B)} |D_{k,m}|/L\,dm\lesssim_{*,B} L^{-1/1000},
             \qquad K_m(B)=\{G\le B2^{-m}\}.                       \tag{16}
$$
This concerns the numerator. In particular (16) does not include division by $P_m$ near a center.

First work on the subset $\mathcal E$ from [FilledDisk §1](FilledDisk.md#1-the-part-with-no-strong-attraction), with its sufficiently large fixed power $N$ of $m+2$. Remove zero and repeated marks, a null set. The upper multiplier bounds and the polynomial prefix bounds in (2) still hold by that section. The new suffix bound still holds by FreeEndpoint. Replace $T$ by $T_m=\sum_{i=0}^m1/D_i$, and make the replacements
$$
             \tau=|T_m|+|P_m/D_m|,\qquad
             \mathcal Q(w)=\sum_{i=0}^m\frac{1}{D_i(w-P_i)} .
$$
Then (3) follows from [FilledDisk (D)](FilledDisk.md#2-a-transversality-test-at-one-separated-endpoint), used before any pole separation requirement. When $|D_m/P_m|$ is below the fixed polynomial threshold in its proof, (3) follows immediately by bounding the integral of each kernel and using the prefix bound. For the lower bound on $\tau$ in (2) the last pole is $P_m$, whose distance to $c$ is $|P_{m-1}|^2$. No bound away from zero for $|P_m|$ is needed.

Use the same bins, parameter disks, derivative cover and estimate (10), with constants allowed to depend on $B$. In (6) and (9) use the finite version of (4) of FreeEndpoint. Replace the gradient inequality in (2) by
$$
        |D_{k,m}|/L=\frac{|P_m'|+|P_m|}{Ld\tau}.
$$
The integral of $(|P_m'|+|P_m|)^2$ over $J\cap K_m(B)$ is bounded by $C_B(1+2^m\sup_{4J}G)$. Indeed $P_m$ is bounded on $K_m(B)$, and
$$
  \Delta\log(1+|P_m|^2)=4 |P_m'|^2/(1+|P_m|^2)^2,\qquad
    \log(1+|P_m|^2)\le C_B+2^{m+1}G
$$
on the respective sets for the cutoff argument. The second inequality follows from the bounded difference of $\log^+|w|$ and $g_c(w)$ for bounded parameters. Consequently the square integral divided by $L^2$ is at most a polynomial times $L^{-2}+L^{-1}r\sqrt{\eta_0}$, exactly as required in §4. This proves (11) in this setting. The exclusion in §6 uses only the finite orbit, with the omitted tail now ending at $m$. Thus (16) follows on $\mathcal E$.

To fill in each omitted attracting component with inverse multiplier chart $g$, apply the nondecreasing circular means of $|D_{k,m}(g(v))g'(v)^2|$ in the unit disk. The outer annulus $1-1/(8N)<|v|<1$ lies in $\mathcal E$, and covering the integral on the disk costs at most $8N$ times the integral on this annulus. Use disjointness as in [FilledDisk §6](FilledDisk.md#6-filling-the-attracting-components). This proves (16). Again the $1+1/2000$ moment costs only a further $L^{1/2000}$ by the supremum bound.

### A shifted root formula

Let $1\le k\le m$, $m\ge2$. For a regular value $u$ of $P_m$ put
$$
          J_{m,k}(u)=\sum_{P_m(x)=u}
                  \bar x\frac{P_k(x)D_{k,m}(x)}{L P_m'(x)}.
$$
For every fixed $R_0>0$ and $1\le p<2$,
$$
 \boxed{\displaystyle
       \|J_{m,k}-I_k\|_{L^p(|u|\le R_0)}
                        \lesssim_{*,R_0,p} L^{-1/1000}.}            \tag{17}
$$
The numerator uses the spatial derivative while the denominator uses the parameter derivative.

Indeed put
$$
           Z(u,c)=\frac{P_k(c)D_{k,m}(c)}{L(P_m(c)-u)} .
$$
By simple fractions,
$$
      J_{m,k}(u)=\int_{\mathbb C}(1-Z(u,c))\,dm(c).
$$
For this formula use $\int_{|c|<R}(c-x)^{-1}dm(c)=-\bar x$ for $R>|x|$, and absolute integrability of $1-Z$ at infinity. The latter follows from $Z(0,c)=\prod_{j=k+1}^m(1-c/P_j)$ and the degree $2^m$ of $P_m$.

On $K_m(B)$ use Minkowski, boundedness of $P_k$, the uniform $L^p$ bound of $(v-u)^{-1}$ as a function of $u$ on the test disk for arbitrary $v$, and (16). Thus the integral of $Z$ there has norm at most the right side of (17). The exterior contribution of $F_k$ in $K_m(B)$ has the same bound by summing (1) and treating any fixed number of extra shells by (1) or the large-height estimate. In the latter case $m-k$ is bounded by a constant depending on $B$.

Take $B$ sufficiently large in terms of $R_0$. On $G>B2^{-m}$ with $|c|$ bounded we have
$$
       Z(u,c)=\frac{F_k}{F_m}\frac{P_m}{P_m-u},\qquad
       |Z(u,c)-F_k|\le C_{R_0}|F_k|\exp(-c_0 2^mG)
$$
by the dynamical chain rule and the expansion at large height. Here $c_0>0$ is an absolute constant for each fixed bound on $|c|$. Sum (1) on the shells whose indices are at least $k$, using the double exponential to absorb the factor $2^{(m-j)/1000}$ at shell $j$. On $G>2^{-k}$ the bound for $F_k$ suffices. For $|c|$ large use $|P_m|\ge 2(|c|/2)^{2^m}$ and $|F_m-1|\le C|c|/|P_m|^2$ as in [TerminalWindow §2](TerminalWindow.md#2-a-plane-integral-for-the-coefficient-error). These are integrable tail estimates with double exponential decay in $m$. Combining with $I_k=a+\int_{\mathbb C\setminus M}(1-F_k)\,dm$ proves (17).

In particular, for almost every fixed $u$ and every prescribed $b>0$, we have $|J_{m,k}(u)-I_k|\le(m+2)^{-b}$ for all sufficiently large $m$ and all $1\le k\le m-C_b\log(m+2)$, choosing the constant sufficiently large. Use Markov's inequality, sum over $k$ and $m$, then exhaust the plane by disks. The exponent of the polynomial loss can be chosen independent of the disk radius by taking $B$ fixed and treating the finitely many extra shells needed for that radius by (16) at smaller indices. Explicitly, for $B>1$ let $v=\lceil\log_2 B\rceil$. When $m\ge v$ use $K_m(B)\subset K_{m-v}(1)$ and the bounded product on the last $v$ steps there. If $k>m-v$ use boundedness, and if $m<v$ there are only finitely many pairs of indices.

At $u=0$ the roots are simple, but (17) does not give a pointwise bound there. For this target the estimate of [TerminalWindow §6](TerminalWindow.md#6-an-exact-formula-for-all-the-partial-sums-at-two) still yields the shorter cutoff $k\le m-C_b\log^2(m+2)$. The stronger cutoff at this specified target and the sum on the remaining window in (15) are separate issues.
