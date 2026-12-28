# Higher reciprocal multipliers from finite transfer determinants

Informal proof for review, December 28, 2026. This is the fixed-order argument used to [isolate the first multiplier coefficient](LinearPhase.md). Use $f_c(z)=z^2+c$, $P_j(c)=f_c^j(c)$, $d_j(x)=(f_c^j)'(x)$ and $D_j(c)=d_j(c)$. The spatial derivative holds $c$ fixed. Let $dm=dA/\pi$. The index $k$ below is the order of the differential, with $k=2$ corresponding to the original reciprocal derivative series. Write $h=\lfloor k/2\rfloor$ and take integers $k\ge2$.

## 1. Statements

There is a determinant of size $h$ with entries in $\mathbb Q(c)[[t]]$ and constant term one, denoted $S^{[k]}$. In particular
$$
 S^{[2]}=\sum_{j\ge0}\frac{t^j}{D_j(c)},\qquad
 S^{[3]}=\sum_{j\ge0}\frac{t^j}{D_j(c)^2}.
$$
For generic parameters let $\Lambda_x=(f_c^n)'(x)$ at a fixed point of $f_c^n$. Then formally
$$
 \boxed{\displaystyle
 \log S^{[k]}(t,c)=
  \sum_{n\ge1}\frac{t^n}{n}
       \sum_{f_c^n(x)=x}\sum_{m=1}^{k-1}\Lambda_x^{-m}.}           \tag{1}
$$
In particular the quotient of two consecutive determinants isolates **one** reciprocal power. This is a holomorphic power throughout, with no conjugation of the dynamical derivative.

For hyperbolic $c$ with no finite superattracting cycle, let $p,\lambda$ be the period and multiplier of its finite attractor if there is one. Put
$$
 \widetilde S^{[k]}=S^{[k]} \prod_{m=1}^{k-1}(1-t^p/\lambda^m)      \tag{2}
$$
with empty product in the escaping case. By (1) the formal log of (2) sums only over repellers. Write $\ell(t,c)=-\log|1-t^p|$ in the attracting case and $0$ in the escaping case. Put $N=(1-|t|)^{-1}$. We will prove, on every fixed parameter disk $B_R$ about zero and for $1\le q<\infty$,
$$
 \big\|\log|\widetilde S^{[k]}(t,\cdot)|-\ell(t,\cdot)\big\|_{L^q(B_R,dm)}
                       =o_k(\log N),                              \tag{3}
$$
$$
 \big\|\log|\widetilde S^{[k]}(t,\cdot)|\big\|_{L^q(B_R,dm)}
                       \le C_{R,q} k^2\log(2kN).                  \tag{4}
$$
The first assertion is uniform in the argument of $t$ as $|t|\to1$. It uses the [Lean theorem on the exceptional set](swarm/exceptional/ZeroExceptional.lean) to discard parameters outside the two cases. The leading logarithm is **independent of the order**. Here is a useful consequence. For $m\ge1$ write
$$
 Q_{n,m}(c)=\frac1n\sum_{\substack{f_c^n(x)=x\\ x\ \mathrm{repelling}}}
                                     \Lambda_x^{-m},\qquad
 \eta_n(c)=\frac pn\mathbf1_{p\mid n}
$$
with $\eta_n=0$ in the escaping case. With $\omega_L(n)=(1-n/L)_+$ we get
$$
 \boxed{\displaystyle
 \sup_{\theta}\left\|\operatorname{Re}\sum_n \omega_L(n)e^{in\theta}
                 \big(Q_{n,m}-\mathbf1_{m=1}\eta_n\big)\right\|_{L^q(B_R,dm)}
                                             =o_m(\log L).}        \tag{5}
$$
These are signed sums. At a general parameter $\Lambda_x$ need not be real. The proof gives the same estimate for Abel weights $e^{-n/L}$.

## 2. The determinant and its inverse

Write $\phi_{u,l}(z)=(z-u)^{-l}$ and
$$
 \mathcal T_k q(z)=\sum_{f_c(y)=z}\frac{q(y)}{(2y)^k}.
$$
For $u\ne0$, direct expansion gives
$$
 \mathcal T_k\phi_{u,1}=(2u)^{1-k}\phi_{f_c(u),1}
      -2^{1-k}\sum_{a=1}^h u^{-(k-2a+1)}\phi_{c,a}.                \tag{6}
$$
Indeed the residue at $f_c(u)$ follows by a local inverse. Near $c$ sum the two expansions at $y=\pm\sqrt{z-c}$, keeping the negative powers. There is no polynomial remainder at infinity. Differentiating $l-1$ times in $u$ and dividing by $(l-1)!$ gives $\mathcal T_k\phi_{u,l}$. The forward part at $f_c(u)$ has order at most $l$ and the returning part at $c$ has order at most $h$.

First take the marks $X_i=P_i(c)$ to be nonzero and pairwise distinct. The rational identities obtained at generic parameters hold over $\mathbb C(c)$. On the columns $\phi_{X_i,l}$ for $i\ge0$, $1\le l\le h$, decompose
$$
                   \mathcal T_k=P+\iota E
$$
where $P$ sends a column at $X_i$ to its forward part at $X_{i+1}$, $\iota$ inserts $h$ columns at $X_0=c$, and $E$ extracts the returning coefficients. The first-return matrices are $M_j=E P^{j-1}\iota$ for $j\ge1$. Explicitly
$$
 (M_j)_{a,l}=-2^{1-k}[v^{l-1}]
      \frac{1}{d_{j-1}(c+v)^{k-1}
                         f_c^{j-1}(c+v)^{k-2a+1}},
        \qquad 1\le a,l\le h.                                     \tag{7}
$$
This uses $P^{j-1}\phi_{u,1}=d_{j-1}(u)^{1-k}\phi_{f_c^{j-1}(u),1}$ for the successive forward parts. Define
$$
             S^{[k]}=\det\left(I_h-\sum_{j\ge1}t^j M_j\right).
$$
For $k=2,3$ one gets precisely the two scalar series in §1, including the initial term and the sign.

All cyclic paths of length $n$ in this matrix use an edge returning to the initial block, so involve only $X_0,\ldots,X_{n-1}$. Truncate to any number of blocks at least $n$ and discard the forward shift from the last block. Then $P$ is nilpotent, and the finite determinant lemma gives
$$
 \det(I-t\mathcal T_k)
   =\det\left(I_h-t E(I-tP)^{-1}\iota\right)
                   \equiv S^{[k]}\pmod{t^{n+1}}.
$$
It follows that $-n[t^n]\log S^{[k]}=\operatorname{tr}\mathcal T_k^n$ with the just specified finite trace.

The same decomposition yields the inverse matrix
$$
 \left(I_h-\sum_{j\ge1}t^jM_j\right)^{-1}
       =I_h+\sum_{n\ge1}t^n U_n,\qquad
   (U_n)_{a,l}=[(z-c)^{-a}]\mathcal T_k^n\phi_{c,l}(z).
$$
This holds by splitting paths at their successive returns. The coefficient notation on the right denotes a Laurent coefficient. For generic $c$ the function $\mathcal T_k^{n-1}\phi_{c,l}$ is holomorphic near zero. At the final pushforward, its coefficient of $z^{k-2a}$ contributes with factor $2^{1-k}$. For $z$ in a small disk about zero, write $\xi$ for the $2^n$ inverse branches of $f_c^n$. Since $\phi_{c,l}(f_c(y))=y^{-2l}$ and $d_n(y)=2y\,d_{n-1}(f_c(y))$, this gives
$$
 \boxed{\displaystyle
       (U_n)_{a,l}=[z^{k-2a}]\sum_{\xi}\xi(z)^{\,k-2l}\xi'(z)^k .} \tag{8}
$$
Indeed the two square-root lifts of each $x$ with $f_c^{n-1}(x)=z$ contribute together $2^{1-k}(x-c)^{-l} d_{n-1}(x)^{-k}$ to the sum in (8). Both exponents in (8) are nonnegative. In particular the reciprocal is $K^{[k]}=1/S^{[k]}=\det(I_h+\sum t^n U_n)$ and (8) uses no coefficientwise division by a small postcritical multiplier.

## 3. Deriving the fixed point formula

Put $G=f_c^n$ and use the meromorphic diagonal function
$$
           J_n(z)=(\mathcal T_k^n\phi_{z,1})(z).
$$
Its finite poles can only be fixed points of $G$ or critical values among $X_0,\ldots,X_{n-1}$. Indeed off these sets the inverse branches exist locally and the denominators are regular. Rationality follows by symmetry over the roots of $G(y)=z$. The function is $O(z^{-2})$ at infinity, since the inverse values there have size comparable to $|z|^{1/2^n}$ and the denominator includes $G'(y)^k(y-z)$. At a simple noncritical fixed point $x$ not on the marked orbit the local inverse gives
$$
 \operatorname{Res}_x J_n
       =\frac{1}{\Lambda_x^k(1/\Lambda_x-1)}
       =-\frac{1}{\Lambda_x^{k-1}(\Lambda_x-1)}.                  \tag{9}
$$

At a generic mark $X$ the residue of the diagonal is the sum of the diagonal entries above this mark. Integrate around a small circle $|z-X|=\rho$. If $G(X)\ne X$, take $\rho$ so small that each $G^{-1}(z)$ lies outside that closed disk. For the finitely many branches, expand
$$
         \frac1{y-z}=\sum_{l\ge1}\frac{(z-X)^{l-1}}{(y-X)^l}
                 \qquad(G(y)=z)
$$
uniformly and absolutely on the circle. Integration gives
$$
 \operatorname{Res}_X J_n
    =\sum_{l\ge1}[(z-X)^{-l}]\mathcal T_k^n\phi_{X,l}(z).          \tag{10}
$$
In the generic situation all terms with $l>h$ vanish. The only part of order potentially above $h$ follows the forward pole through every step and is then located at $G(X)\ne X$. Thus the residue theorem and (9) give
$$
     \operatorname{tr}\mathcal T_k^n
           =\sum_{G(x)=x}\frac{1}{\Lambda_x^{k-1}(\Lambda_x-1)}.
$$
Use $\sum_{G(x)=x}1/(\Lambda_x-1)=0$ from $1/(G(z)-z)$ and subtract the last expression termwise. The result is (1).

## 4. The pointwise logarithm from escaping disks

Fix an escaping or attracting parameter. The boundary of the filled Julia set contains all repelling periodic points, is completely invariant and is disjoint from the postcritical closure. Cover it by finitely many disks $D$ centered on it such that $4D$ avoids the postcritical closure. Thus all inverse branches $h$ of $f_c^n$ exist on $4D$ for every $n$.

Pick a disk $E\subset 2D$ in the escaping set disjoint from every strict forward iterate of itself. Such a disk exists because the forward images of a neighborhood of an escaping point eventually stay far away, and the finitely many earlier returns are excluded by shrinking. For this $D$ the images $h(E)$ are disjoint over **all** branches and all depths. For different depths an intersection, mapped forward by the larger depth, would give a return to $E$. They are contained in a common bounded disk by escape. By Koebe distortion
$$
    \sum_{n\ge1}\sum_{h}\sup_D |h'|^2
              \le C \sum_{n\ge1}\sum_h m(h(E))/m(E)<\infty .
$$
At sufficiently large depths each branch fixes at most one point in $D$ by contraction. Summing over the cover gives
$$
 \sum_{n\ge1}\sum_{\substack{f_c^n(x)=x\\ x\ \mathrm{repelling}}}
                                  |\Lambda_x|^{-2}<\infty .        \tag{11}
$$
In particular the repelling multipliers at depth $n$ tend uniformly to infinity.

At each depth the sum of $1/(\Lambda_x-1)$ over repellers is zero in the escaping case and $p\mathbf1_{p\mid n}/(1-\lambda^{n/p})$ in the attracting case, interpreted as zero for $p\nmid n$. This uses the fixed point identity and absence of neutral cycles at these parameters. For $|\Lambda|\ge2$ the difference of $1/(\Lambda-1)$ from $\sum_{m=1}^{k-1}\Lambda^{-m}$ costs at most $2|\Lambda|^{-2}$. Thus (1), (2) and (11) give
$$
        \log\widetilde S^{[k]}=\sum_{n\ge1}\eta_n t^n
                  +\sum_{n\ge1}e_n t^n,\qquad \sum_n |e_n|<\infty. \tag{12}
$$
Here we also used geometric decay of $|\lambda|^{n/p}$ for the correction to the attracting term. In particular the series defines a holomorphic logarithm on $|t|<1$, and $\log|\widetilde S^{[k]}|-\ell=O_{c,k}(1)$ there. It remains to control the parameter dependence. The constant in this pointwise argument need not be integrable.

## 5. Bounds for the reciprocal and the orbit

The [cubic theorem](Cubic.md), proved as [Visits.cubic](MandelbrotArea/CubicOrbit.lean), gives
$$
          |D_j(c)|^{-1}\le (j+1)^3                                \tag{13}
$$
if there is no attracting cycle of period at most $j$. This covers every $j$ off $M$ and every $j<p$ throughout a period-$p$ component and on its boundary. The boundary assertion uses that an open attracting component of any period cannot meet the boundary of another component.

Let $g_b$ be the inverse multiplier for a component $H_b$ of period $p$ with center $b$, and put $s_b=|g_b'(0)|$. By the [common extension of the inverse multipliers](MultiplierSheets.md) and Cauchy's estimate, for some $R_0>1$,
$$
  \sup_{|v|\le R_0}|g_b'(v)|\le C s_b,\qquad
                \sum_b s_b^2\le m(M).                             \tag{14}
$$
Here $M$ denotes the Mandelbrot set. The last inequality follows by univalence on the unit disk and disjointness of the images.

For the analytic estimate on the inverse series, fix $R$, put $R_n=\min(1,|P_j(c)|:0\le j<n)$, and use $Y$ from [OrbitMinimum (1)](OrbitMinimum.md) extended by zero outside $|c|\le2$. Thus
$$
 R_n\ge e^{-Y(c)}(2n)^{-B},\qquad \int_{|c|<R}e^{\nu Y}dm<\infty
$$
for absolute $B,\nu>0$. Here and below discard a null set when needed for these estimates. Every inverse branch $\xi$ in (8) is univalent over the disk of radius $R_n$ about zero and its image lies in a common bounded disk depending only on $R$. At each $z$ in the half disk, submean and disjointness within that level give
$$
           \sum_\xi|\xi'(z)|^2\le C_R R_n^{-2}.
$$
Consequently the sum of the absolute $k$th powers is at most $(C_R/R_n)^k$. Applying Cauchy in (8) gives $|(U_n)_{a,l}|\le C_R^k R_n^{-2k}$. Summing in $n$ and applying Hadamard to the $h$-dimensional inverse matrix gives
$$
     \log^+|K^{[k]}(t,c)|\le C_R k^2\big(\log(2kN)+Y(c)\big).       \tag{15}
$$
For the elementary summation one may use $\sum_{n\ge1}r^n(n+1)^L\le N^{L+1}(L+1)!$ for integers $L\ge0$, and take $L=\lceil2Bk\rceil$.

## 6. Bounds for the forward determinant

### An inverse disk for a finite segment

Here is an elementary estimate for the matrix entries. For a segment $X_i,\ldots,X_j$ with no critical hit before the endpoint let
$$
 d=\min_{0\le l\le j}|D_l|,\qquad
 R_j=\min(1,|X_0|,\ldots,|X_{j-1}|).
$$
Assume $d>0$, and let $0\le i<j$. An inverse of $f_c^{j-i}$ at $X_j$ taking it to $X_i$ exists on a disk of radius at least
$$
                  c_* R_j^2 d/(j+1)                              \tag{16}
$$
with $c_*>0$ absolute. Start with the unit disk at $X_j$ and pull back along this orbit. At a step with $m<j-i$ inverse iterates already taken, the branch $T$ takes $X_j$ to $X_{j-m}$. If its image contains $c$, shrink the domain radius from $r_0$ to $r=|X_m-X_j|$. Indeed $T(X_m)=c$ by the inverse identity and $X_m\ne X_j$ since $X_{j-m-1}\ne0$, and deleting this one value permits the next square root. In that case $|T'(X_m)|=1/|D_m|$. If $r\le(1-1/(2j))r_0$, Koebe growth centered at $X_m$ gives
$$
  R_j^2\le |X_{j-m-1}|^2
    =|T(X_j)-T(X_m)|
     \le\frac{r}{|D_m|}
                \frac{1+r/r_0}{1-r/r_0}
     \le 4j r/d .
$$
For the middle bound precompose with the automorphism of the rescaled disk carrying zero to the preimage of $X_m$. Its derivative there contributes $1-(r/r_0)^2$. Take the last such significant shrink if present. All subsequent reductions together cost at most a factor two because $(1-1/(2j))^j\ge1/2$. This proves (16).

Fix $n\ge1$. Suppose $\min_{i\le n}|D_i|\ge\frac12(n+1)^{-3}$ and consider $1\le j\le n$. This hypothesis holds at escaping parameters by (13). Use $R_j\ge e^{-Y(c)}(2n)^{-B}$. Take in (16) an inverse through $X_0=c$ for the terminal index $j-1$, on a disk of radius $\sigma=c'(n+1)^{-C}e^{-2Y(c)}$ about $X_{j-1}$. Decrease $c'$ and increase $C$ to ensure $\sigma\le R_j/4$. For $j=1$ take the identity. Quarter and distortion give on $|v|\le c''\sigma/|D_{j-1}|$
$$
 |f_c^{j-1}(c+v)-X_{j-1}|\le\sigma/2,\qquad
                  |d_{j-1}(c+v)|\asymp |D_{j-1}|.
$$
The constants are absolute. Cauchy in (7) for every column $l\le h\le k-1$ thus gives
$$
  |(M_j)_{a,l}|\le C^k |D_{j-1}|^{l-k}
          \sigma^{1-l} R_j^{-(k-2a+1)}
         \le \exp\big(C k(\log(2n)+Y(c))\big)                       \tag{17}
$$
for $a\le h$. This bound uses the gain $k-l\ge1$ to absorb a possibly large $|D_{j-1}|$ from the small Cauchy radius.

### Bounding the coefficients through a component

In a multiplier chart $c=g_b(\lambda)$ of period $p$ one has
$$
       \boxed{\qquad \frac{|\lambda|^{\lfloor i/p\rfloor}}
                             {|D_i(c)|}\le(i+1)^3 .\qquad}        \tag{A}
$$
Indeed $D_i=2^i\prod_{j=0}^{i-1}P_j$ has zeros there only at the center. Exactly $\lfloor i/p\rfloor$ factors vanish and all are simple. The latter follows either from reduction modulo two of the monic orbit polynomial with derivative one modulo two, or from the primitive center derivative and the return rule for its repeats. Thus $\lambda^{\lfloor i/p\rfloor}/D_i(g_b(\lambda))$ is holomorphic across zero with continuous boundary values. Apply (13) on the boundary and the maximum principle. No dependence on $p$ or loss at the rim is necessary.

Let
$$
 b_n(\lambda)=[t^n]\widetilde S^{[k]}(t,g_b(\lambda))
$$
using (2) for any $k\ge2$. Every coefficient is holomorphic in the multiplier disk, including at zero. Indeed the formal logarithm in (2) keeps only the repelling fixed points at each depth. Each continues holomorphically locally through the center by simplicity and nonzero derivative. Exponentiation gives the assertion. Take $n\ge1$ and suppose $\rho=|\lambda|\ge1-1/(2(n+1))$. Then $\rho^{-n}\le 2$. By (A), $\min_{i\le n}|D_i|\ge\frac12(n+1)^{-3}$, and $R_j\ge e^{-Y(c)}(2n)^{-B}$ for $j\le n$. Thus (16) and (17) yield
$$
     |(M_j)_{a,l}|\le \exp(Ck(\log(2n)+Y(c)))\qquad(1\le j\le n).
$$
For the order-$n$ coefficient of the determinant use at most $h!(n+1)^h$ terms from the determinant expansion including the constant entries. In the multiplier correction product only subsets $I\subset\{1,\ldots,k-1\}$ with $|I|p\le n$ contribute. Their factor $\rho^{-\sum_{m\in I}m}$ is at most $\rho^{-kn}\le2^k$. There are at most $2^{k-1}$ subsets. Since $\log(h!)=O(k\log(2k))=O(k^2)$, this proves throughout the indicated annulus
$$
                 \log^+|b_n(\lambda)|
                       \le C k^2(\log(2n)+Y(c)).                   \tag{B}
$$

Put $L_b=s_b^{-2}\int_{H_b} e^{\nu Y}dm$ for any fixed allowed exponent $\nu>0$ in OrbitMinimum (1). On the circle $|\lambda|=1-1/(4(n+1))$ take a disk of radius $1/(8(n+1))$. It lies in the annulus of (B), and throughout it $|g_b'|\gtrsim s_b/(n+1)$ by Koebe. With $\beta=\nu/(C k^2)$ use submean on the subharmonic function $|b_n|^\beta$ and (B). The result is
$$
     |b_n(\lambda)|^\beta
              \le C' (2n)^\nu(n+1)^4 L_b .
$$
The two powers of $n+1$ from the small disk and the two from lower distortion are harmless. This bound propagates to the inner disk by the maximum principle. Combining it with (B) on the outer annulus gives
$$
 \log^+|b_n(\lambda)|\le C k^2(\log(2n)+E(c)),\qquad
    E(c)=Y(c)+\log(1+L_b) \quad(c\in H_b).                          \tag{C}
$$
This weight has a positive exponential moment on the union of all components. Indeed $m(H_b)\le C s_b^2$ by the upper derivative estimate, so $\sum_b m(H_b)L_b\le C\int_M e^{\nu Y}dm$ by disjointness. Combine with the exponential moment of $Y$ by Hölder. Use $E=Y$ off the components. For escaping parameters the same estimate in (C) holds directly for the unregularized determinant, using (13) and (17) with the same determinant expansion.

The factorial summation over coefficients in (C) gives
$$
    \log^+|\widetilde S^{[k]}(t,c)|
              \le C k^2(\log(2kN)+E(c)),
$$
since $\log((\lceil C k^2\rceil+1)!)=O(k^2\log(2k))$. For the negative part use the analytic identity
$$
       \frac1{\widetilde S^{[k]}}
        =K^{[k]}\prod_{m=1}^{k-1}\frac{\lambda^m}{\lambda^m-t^p},
$$
with empty product in the escaping case. This holds first as a germ by (2), then throughout the disk by (12) and (15), with removable singularities. Thus the negative part is bounded by the right side of (15) plus
$$
     \sum_{m=1}^{k-1}\sum_{\zeta^m=t^p}\log^-|\lambda-\zeta|.
$$
Here and below roots are listed with multiplicities. On the unit disk each translated logarithm has bounded $L^q$ norm uniformly in its translation. There are $O(k^2)$ terms per component. Changing variables by (14) and summing the $q$th powers over components proves (4).

Apply (4) with a larger exponent. Since $|\ell|\le\log(2N)$, the normalized difference in (3) is uniformly integrable to power $q$. By (12) it tends pointwise to zero along every sequence approaching the unit circle, at almost every parameter. This proves (3).

## 7. Passing to finite sums

Take the difference between (3) at $k=m+1$ and at $k=m$, with the second determinant set to one at $m=1$ and its comparison term to zero. By (1), (2) and (12) this is exactly the claim (5) for the Abel weights, at $t=e^{-1/L+i\theta}$. To replace them by triangular weights, convolve in the angle with Fourier multipliers $(1-|n|/L)_+e^{|n|/L}$. The resulting periodic kernel has uniformly bounded $L^1$ norm. Indeed it is bounded by $C L$ everywhere and $C/(L\theta^2)$ on $0<|\theta|\le\pi$ by two differences, since the absolute second differences of the multipliers sum to $O(1/L)$. This gives (5) by the integral triangle inequality.

## 8. Exact algebra check

The [check script](check_orders.py) uses rational arithmetic to verify (1) as an identity of rational functions through $n=5$, $2\le k\le8$. Here is why finitely many tests suffice for those cases.

* For $D=2^n$ the fixed algebra has rank $D$ over $\mathbb Q[c]$, with modulus $A(z)=f_c^n(z)-z$. The map $f_c$ permutes its generic roots. Thus the norm of the derivative $(f_c^n)'$ is $2^{nD}P_{n-1}^n$ by multiplying the derivatives along the orbits. Inverse powers through order $k-1$ require at most denominator $P_{n-1}^{n(k-1)}$ up to constants, by the adjugate formula. The trace of a polynomial $V$ is $[z^{D-1}](A' V\bmod A)$ by interpolation.
* In (7) the entry is also $-[v^{l-1}] f_c^{j-1}(c+v)^{2a-2}/d_j(c+v)^{k-1}$. Thus $D_j^{k+h-2}$ suffices as a common denominator. Every product in the degree-$n$ logarithm uses $j$'s summing to $n$. For any center of exact period $p$, the order in $D_j$ is $\lfloor j/p\rfloor$ by (A). Hence the product of these $D_j$ divides $D_n$ up to constants.
* Both sides of (1) vanish coefficientwise at parameter infinity. For the fixed points this follows since every periodic point then has modulus comparable to $\sqrt{|c|}$ by the escape bound. In (7) the forward points and derivatives grow uniformly as $|c|\to\infty$ for $|v|\le1$, with the initial derivative $d_0=1$. Apply Cauchy.
* Consequently the numerator after clearing both denominators has degree strictly smaller than $(D-1)(k+h-2)+(D/2)n(k-1)$, at most 870 tests in the stated range. Positive integral parameters avoid the poles. The script checks the logarithmic derivative version, which is equivalent coefficient by coefficient. This verifies the finite algebra cases only. The general argument is in §§2 and 3.
