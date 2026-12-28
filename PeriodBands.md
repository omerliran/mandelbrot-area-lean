# Recovering the area from disjoint ranges of periods

Informal proof for review, December 28, 2026. Write $dm=dA/\pi$, $a=m(M)$ for the Mandelbrot set $M$, and $a_q$ for the normalized area of the union of the attracting components of exact period $q$. We use the [Lean result on exceptional parameters](swarm/exceptional/ZeroExceptional.lean), so $\sum a_q=a$. The analysis below has not been formalized.

There are two ways to recover $a$ at a **single scale**. One is a sum of logarithms of positive real algebraic units. The other uses products of rational functions. Any fixed number of factors is possible, with all their monic period denominators pairwise coprime even after reduction at every prime. The repeated products matter if one wants to amplify divisibility without changing the limiting coefficient. Neither formula yet evaluates that coefficient in finite closed form.

## 1. The rational functions and the two limits

Let $C$ run over cycles of $z\mapsto z^2+c$, counted once per cycle, with exact period $p_C$ and multiplier $\mu_C$. Put
$$
 U_{p,k}(c)=\sum_{C:p_C=p}\mu_C^{-k},\qquad
 V_n(c)=\sum_{\substack{ph=n\\h\le5}}\frac1h
                             \sum_{1\le l\le5/h} U_{p,hl}(c).
$$
These are rational functions, initially defined at generic $c$. All indices in the sums are positive integers. For an interval $I=(u,v]\subset(1,5/4)$ of positive length and $X\to\infty$ define
$$
 R_I(c)=\frac1{X|I|}\sum_{n/X\in I} n V_n(c),
 \qquad A_{I,b}=\operatorname{Res}_{c=b} R_I(c).
 \tag{1}
$$
The dependence on $X$ is understood. The possible poles are centers $b$ of exact periods $X/5<p_b<5X/4$. In the inverse multiplier chart
$$
 g_b(w)=b+\sum_{k\ge1}u_{b,k}w^k,\qquad H_b=g_b(\mathbb D),
 \qquad s_b=|u_{b,1}|
$$
one has
$$
 A_{I,b}=\frac{p_b}{X|I|}
       \sum_{h:\,p_b h/X\in I}\ \sum_{1\le l\le5/h}hl\,u_{b,hl}.
$$
Indeed $\operatorname{Res}_b U_{p_b,k}=k u_{b,k}$ by substitution. At most one $h\le5$ occurs for any given $p_b$, even over the **whole** interval $(1,5/4)$. The ratio of two different such integers in decreasing order is at least $5/4$.

Take any fixed number $m\ge1$ of mutually disjoint such intervals. Then
$$
 \boxed{\displaystyle
     -\sum_b\bar b\ \operatorname{Res}_{c=b}
                       \prod_{i=1}^m R_{I_i}(c)\ \longrightarrow\ a .}
 \tag{2}
$$
For any two of the intervals one also has
$$
 \boxed{\displaystyle
     -\sum_{b,d} A_{I_1,b}\,\overline{A_{I_2,d}}\,\log |b-d|^2
                                               \ \longrightarrow\ a .}
 \tag{3}
$$
Only possible poles on the respective lists are included. No diagonal, choice of matching, or self-energy subtraction occurs. The finite expressions are real by conjugation. For rational endpoints and rational $X$, the coefficients in (3) are algebraic.

More generally multiply $n V_n$ in (1) by a fixed bounded periodic function $f_i(n)$ for each interval. Let $m_q(f)$ be the mean of $f$ on the positive multiples of $q$. The right sides become
$$
 \sum_{q\ge1}a_q\prod_{i=1}^m m_q(f_i),\qquad
 \sum_{q\ge1}a_q\,m_q(f_1)\overline{m_q(f_2)}
 \tag{4}
$$
respectively. For the normalized Ramanujan sum $f(n)=\varphi(L)^{-1}\sum_{j\bmod L,\ (j,L)=1}\exp(2\pi i j n/L)$ this mean is $\mathbf1_{L\mid q}$ by geometric summation. Products therefore select the least common multiple of the requested divisors.

The proof will give a stronger convergence of functions. It needs [the uniform multiplier sheets](MultiplierSheets.md), [the multiplier polynomial identity](PeriodTrace.md#2-all-the-weak-multipliers-together) and [the packing estimate across periods](CyclePacking.md). In contrast to the approach in [LinearPhase](LinearPhase.md), this proof keeps five fixed coefficients, works on one interval and has no logarithmic average in $X$.

## 2. Arithmetic at every finite prime

Write $x_j=f_c^j(0)$ and $F_p$ for the monic polynomial of centers of exact period $p$. Thus $x_j=\prod_{p\mid j} F_p$. The roots are simple since $x_j'\equiv1\bmod 2$ and $x_j$ is monic. Induction by monic division gives $F_p\in\mathbb Z[c]$.

At every prime of a splitting field a center retains its exact period. If its first reduced return were $r<p$, then $r\mid p$. But the even polynomial $f_c^r(z)$ has constant term $x_r$, giving $x_{lr}=x_r+x_r^2 B_l$ with $B_l\in\mathbb Z[c]$ for all $l\ge1$. At the original center $x_p/x_r=0$, whereas its reduction is one. Thus differences of centers of different periods are algebraic units. This proves the assertion about (3), and $\operatorname{Res}(F_p,F_q)=\pm1$ for $p\ne q$.

Moreover
$$
            2^{pk} F_p^k U_{p,k}\in\mathbb Z[c].                 \tag{5}
$$
Indeed
$$
 Q_p(c,t)=\prod_{C:p_C=p}(\mu_C/2^p-t)\in\mathbb Z[c,t],
 \qquad Q_p(c,0)=\pm F_p(c).
$$
Each $\mu_C/2^p$ is the product of the orbit points, integral over $\mathbb Z[c]$. The coefficients are invariant under field automorphisms over $\mathbb Q(c)$, so use integral closedness. For the constant term, multiply the roots of $f_c^p(z)-z$ and induct on divisors. Now $-[t^{k-1}]\big((\partial_t Q_p)/Q_p\big)=2^{pk}U_{p,k}$.

If $X$ and all the lengths $|I_i|$ are powers of two, and $f_i=1$, the only scalar denominators needed before taking residues of the product in (2) are powers of two. At each period one can take $F_p^5$ as polynomial denominator. Increasing the number of disjoint intervals does not increase this exponent. Residues at roots can still involve $F_p'(b)$, which can fail to be a unit. Also the factor $\bar b$ in (2) singles out complex conjugation in the chosen embedding. The unit property alone does not compute the sums.

## 3. A uniform approximation in every finite mean

For weights $|w(n)|\le1$ supported on $X<n\le2X$ put
$$
 \begin{aligned}
 R(w)&=\sum_n w(n)V_n,\qquad A_b(w)=\operatorname{Res}_b R(w),\\
 K_b(c)&=\frac{\mathbf1_{|c-b|>r_b}}{c-b},\qquad r_b=s_b/8,\\
 Z(w)&=\sum_b A_b(w)K_b,\qquad
 J(w)=\sum_b \mathbf1_{H_b}\sum_{h\ge1}w(p_b h)/h .
 \end{aligned}
$$
Let $T(w)$ denote $R(w)$ with each $U_{p,k}$ replaced by the same sum restricted to repelling cycles. The disks $D_b=D(b,r_b)$ lie in $H_b$ by quarter, and $\sum_b s_b^2\le a$ by the area formula. We claim for each fixed $1<r<\infty$ that
$$
 \boxed{\displaystyle
 \sup_w\big(\|T(w)-J(w)\|_r+\|Z(w)-J(w)\|_r\big)=o(1) .}       \tag{6}
$$
Norms are on the plane. The statement allows any fixed bound in place of one by scaling. It is important to remove the attraction terms or clip the poles before using these norms.

First work on $B=D(0,8)$. We will sum local errors using the following observation. Suppose $E_b$ is supported on $D(b,A s_b)$ for a fixed $A\ge1$ and $\|E_b\|_t\le L s_b^{2/t}$ for some $t>r$. For any finite list $\mathcal B$,
$$
 \left\|\sum_{b\in\mathcal B}E_b\right\|_r
 \le C L\left(\sum_{b\in\mathcal B}s_b^2\right)^{1/r}.          \tag{7}
$$
Test against $F\in L^{r'}$ with norm one. Hölder on the enlarged disk bounds the contribution by a constant times $L$ times the integral over $D_b$ of $(\mathcal M(|F|^{t'}))^{1/t'}$, with $\mathcal M$ the uncentered disk maximal operator. Use disjointness of $D_b$, Hölder and the maximal theorem since $r'/t'>1$. This avoids any overlap assumption for enlarged disks.

## 4. Cancellation at contacts

Fix $1<\rho<R$ with the common extensions analytic on a neighborhood of $|v|\le R$ and $|g_b'|\le Cs_b$ there. By the fixed point residue identity for $f_c^n$,
$$
 \sum_{ph=n}\frac1h\sum_{C:p_C=p}\frac1{\mu_C^h-1}=0 .        \tag{8}
$$
Indeed each cycle has $p$ points and the sum of the residues of $1/(f_c^n(z)-z)$ is zero. Divide by $n$. By partial fractions and the multiplier polynomial identity the left side equals
$$
 \sum_{ph=n}\frac1{h^2}\sum_{b:p_b=p}
                     \sum_{\zeta^h=1}
       \frac{\zeta g_b'(\zeta)}{c-g_b(\zeta)}.
 \tag{9}
$$
Both identities hold as rational functions.

At most two boundary marks with nonzero derivative can map to a common point, over **all** charts together. Each inward image contains a sector of aperture arbitrarily close to $\pi$ with vertex at that point. The interiors from different components are disjoint, and disjoint inward neighborhoods in one chart also have disjoint images by univalence. Thus a nonzero term in (9) cancels exactly one other term at its pole.

If $\zeta$ has exact order $d$, the first index for its term is $p_b d$. The two marks in a cancelling pair have the same first index. Each requires the other at its own first index. Hence (9) still vanishes after deleting each summand on the disk about its pole of radius
$$
 \delta_{b,h,\zeta}=\frac{|g_b'(\zeta)|}{h d}
       =\frac{n}{p_b d}\frac{|g_b'(\zeta)|}{h^2}.                \tag{10}
$$
The last factor is the modulus of the coefficient in (9). These radii are identical within each pair. Terms with zero derivative are zero throughout.

## 5. The terms with $|\mu|<\rho$

Use normalized coordinates $G(v)=(g_b(v)-b)/u_{b,1}$ and $z=(c-b)/u_{b,1}$. The maps are uniformly bounded on $|v|\le R$, and $G(0)=0,\ G'(0)=1$. In these coordinates put
$$
 W_h(z)=\sum_{\substack{G(v)=z\\|v|<\rho}}\frac1{v^h-1},
 \qquad
 C_h(z)=\frac1h\sum_{\zeta^h=1}\frac{\zeta G'(\zeta)}{z-G(\zeta)} .
$$
Write $C_h^*$ for the sum with deletions (10) in scaled coordinates. The sum of $W_h$ over the charts of period $p$ counts exactly the corresponding terms with $|\mu|<\rho$, including the attractor. This follows by the multiplier polynomial identity with multiplicities. All statements in parameter norms ignore null sets of boundary images and exceptional values.

On each fixed bounded disk in $z$, the number of preimages in $|v|\le\rho$ is uniformly bounded. More precisely, on this $v$-disk
$$
 \frac{G'(v)}{G(v)-z}
       =\sum_{j=1}^J \frac1{v-\beta_j}+O(1),\qquad J\le C.        \tag{11}
$$
Take the compact closure of the normalized family on a slightly larger disk, with $z$ in a compact set. No limit of $G-z$ is identically zero. At each limiting pair choose a larger radius avoiding zeros on its circle. In a neighborhood the number of roots inside stays fixed by Rouché and all stay separated from that circle. Subtract their pole terms with multiplicities. The holomorphic remainder is bounded by the maximum principle from the circle. A finite subcover proves (11).

The residue theorem gives
$$
 C_h-W_h=\frac1{2\pi i}\int_{|v|=\rho}
       \frac{G'(v)}{z-G(v)}\frac{dv}{v^h-1}=O(\rho^{-h}).         \tag{12}
$$
In fact each pole term from (11) has zero integral if $|\beta_j|<\rho$, by decay at infinity. If $|\beta_j|>\rho$, the only exterior pole gives the stated bound. This justifies uniformity even arbitrarily close to the contour image.

For a dyadic block $H\le h<2H$ define the local error
$$
 E_H(z)=\sum_{H\le h<2H}\frac{w(p_b h)}h
       \left(W_h+\mathbf1_{G(\mathbb D)}-(C_h-C_h^*)\right).
$$
It is supported in a fixed disk. We show
$$
       \|E_H\|_1\le C/H,\qquad
       \|E_H\|_\infty\le C\log(2H).                               \tag{13}
$$
For the first bound the area formula and the derivative bound give
$$
 \|W_h+\mathbf1_{G(\mathbb D)}\|_1
 \le C\int_{|v|<\rho}\left|\frac1{v^h-1}+
                         \mathbf1_{|v|<1}\right|dm(v)\le C'/h .
$$
Use univalence inside one, then $y=v^h$ there, with majorant $1/(h|y||1-y|)$. Invert $v$ on the outer annulus to get the same bound up to a constant. Each removed part in $C_h$ costs at most $C |G'(\zeta)|^2/(h^2 d)$ in $L^1$. The sum over the $h$ roots is $O(1/h)$. This proves the first bound after division by $h$ and summation.

For the second bound use (12) to replace $W_h-(C_h-C_h^*)$ by $C_h^*$ up to an exponentially small error. Combine all occurrences of a fixed reduced angle of denominator $d<2H$. Its contribution to the absolute sum is bounded by
$$
 C\min\left(1,\frac{|G'(\zeta)|}{H d\,|z-G(\zeta)|}\right).
$$
Indeed there are $O(H/d)$ occurrences, each with weight $O(H^{-2})$ on the unscaled fraction. When retained, (10) bounds the fraction by $h d$. By (11) it suffices, apart from a bounded contribution, to sum
$$
       \min\left(1,\frac{C}{H d\,|\zeta-\beta_j|}\right)
$$
over reduced angles for each of boundedly many $\beta_j$. In $D\le d<2D$ these points on the unit circle have separation at least $c_0 D^{-2}$ by cross multiplication. After the nearest point, the successive distances are bounded below by $c_1 k/D^2$ for the $k$th additional point, since a disk of radius $r$ meets a circular arc of total length $O(r)$. The sum in this block is $O(1+(D/H)\log(2D))$. Dyadic summation proves (13).

For fixed $t>r$, interpolation now gives
$$
             \|E_H\|_t\le C_t H^{-1/t}\log(2H).
$$
On scaling back this gains a factor $s_b^{2/t}$. At fixed $H$ only periods $p_b>X/(2H)$ contribute. By (7) the sum over charts tends to zero in $L^r$, and the dyadic bound is summable. The deleted parts sum to zero by (8)–(10) **after all blocks are combined**. Thus uniformly for the stated weights, on $B$,
$$
 \sum_{p,h}\frac{w(ph)}h
         \sum_{\substack{C:p_C=p\\|\mu_C|<\rho}}
                    \frac1{\mu_C^h-1}
                  = -J(w)+o_{L^r}(1).                             \tag{14}
$$

## 6. Reduction to five powers

By (8) the part with $|\mu|\ge\rho$ equals the negative of (14). Expand it in the convergent geometric series and keep only $hl\le5$. For fixed $h$ the cost before division by $h$ is at most
$$
 C_\rho\,\rho^{-(h-6)_+}
       \sum_{\substack{X/h<p_C\le2X/h\\|\mu_C|\ge\rho}}
                              |\mu_C|^{-6}.
$$
By [CyclePacking (3)](CyclePacking.md#4-the-tail-for-cycles) the sum is bounded uniformly on $B$ and tends to zero in $L^r(B)$ for each fixed $h$. Empty intervals give zero. Summation in $h$ costs $o(1)$. Restoring the terms $1<|\mu|<\rho$ at the retained powers also costs $o(1)$. Indeed each chart contributes a bounded function supported in a fixed enlargement of $D_b$ by bounded valence, and now $p_b>X/5$. Apply (7). This proves the assertion for $T(w)$ on $B$.

At $b:p_b=p$ the principal part of $U_{p,k}$ is that of the inverse $k$th power of the attracting multiplier $\lambda_b(c)$,
$$
 P_{b,k}(c)=\sum_{j=1}^k\frac{r_{b,k,j}}{(c-b)^j},\quad
 r_{b,k,j}=\frac{k}{j}[v^k](g_b(v)-b)^j,\quad
 |r_{b,k,j}|\le C s_b^j .
 \tag{15}
$$
Use the residue substitution for $(c-b)^{j-1}\lambda_b^{-k}$. At large $|c|$ each periodic point has modulus comparable with $\sqrt{|c|}$ by escape, so $U_{p,k}=O_{p,k}(|c|^{-pk/2})$ and is exactly the sum of its principal parts. In particular for large $X$ the residues at each contributing period sum to zero.

On $D_b$ the difference $\lambda_b^{-k}-P_{b,k}$ is bounded uniformly by the maximum principle. On its boundary and throughout $H_b\setminus D_b$, the upper derivative bound on $g_b$ gives a uniform lower bound on $|\lambda_b|$. Thus replacing the repelling sum by all the principal parts cut off on their own disks costs $o(1)$ in $L^r$, by disjointness and the vanishing tail area. For each $2\le j\le k$, the term of order $j$ outside $D_b$, extended by zero inside, is the Beurling transform of
$$
 -\frac{r_{b,k,j}}{r_b^{2j-2}}
                 (\bar c-\bar b)^{j-2}\mathbf1_{D_b}.
$$
Indeed the Cauchy transform of the monomial on the disk without the prefactor equals $(\bar c-\bar b)^{j-1}/(j-1)$ inside and $r_b^{2j-2}(c-b)^{1-j}/(j-1)$ outside, with matching traces. Take the $c$ derivative. The displayed inputs are bounded by (15), supported on disjoint tail disks. The $L^r$ boundedness of the Beurling transform for $1<r<\infty$ therefore gives $o(1)$ for the entire sum at each order. This proves (6) for $Z$ on $B$.

Finally both fields are holomorphic outside radius four and vanish to order at least two at infinity. The mean value bound on $|c|=6$ from $4<|c|<8$ and the maximum principle applied to $c^2$ times the field give $o(1)|c|^{-2}$ outside radius eight. This completes (6).

## 7. Products and logarithms

For a chosen interval $I$ and periodic function $f$ take
$$
 w(n)=\frac{n}{X|I|}\mathbf1_{n/X\in I}\, f(n).
$$
Then $\sum_h w(qh)/h=(q/(X|I|))\sum_{qh/X\in I}f(qh)$ is uniformly bounded and tends to $m_q(f)$ at each fixed $q$. Thus by (6) and dominated convergence both $T$ and $Z$ converge in every indicated $L^r$ to $\sum_b m_{p_b}(f)\mathbf1_{H_b}$. For $f=1$ this is $\mathbf1_M$ almost everywhere.

To prove (2), first take the product of the $T_i$ on $B$. Its integral tends to the first expression in (4) by Hölder. In the product replace the factors by $R_{I_i}$ using circular principal values at all poles. The difference is supported in the high-period components appearing in the lists. On such a component $H_b$ exactly one factor can change. All other factors agree there and are holomorphic. Write $F$ for their product. Its $L^2$ norm over the union of these components for fixed $i$ is bounded by (6) at exponent $2(m-1)$ and Hölder for $m\ge2$, with $F=1$ allowed.

The change in the $i$th factor on $H_b$ is a bounded linear combination of $\lambda_b^{-k}$ for $k\le5$. Off $D_b$ these are bounded. Inside, only (15) needs care as the remainder is bounded. For a term of order $j$ the integral against $F$ on $D_b$ is
$$
 r_{b,k,j}\, r_b^2\,[(c-b)^j]F(c),
$$
by angular integration. Its modulus is at most $C s_b\|F\|_{L^2(D_b)}$ by monomial orthogonality. Cauchy–Schwarz and the shrinking area of all the tail components give total cost $o(1)$.

For a proper rational function $Q$ with all poles in $B$, the resulting circular principal value is exactly
$$
      \operatorname{pv}\int_B Q(c)\,dm(c)
                       =-\sum_b\bar b\operatorname{Res}_b Q .
$$
Apply Stokes to $\bar c Q$. The outer integral vanishes since $\bar c=64/c$ there. Each inner circle uses $\bar c=\bar b+\epsilon^2/(c-b)$ and the second term tends to zero. This proves (2).

For (3) take the inner product of the two $Z$ fields on the plane. For a finite list of charges $A_b$ with sum zero let
$$
         P(c)=\sum_b A_b\log\max(|c-b|^2,r_b^2).
$$
Then $\partial_c P=\sum_b A_b K_b$, while $\bar\partial_c K_b$ is circle probability in the normalized area convention. Integration by parts gives
$$
 \int_{\mathbb C} Z_1\overline{Z_2}\,dm
              =-\sum_{b,d}A_{I_1,b}\,\overline{A_{I_2,d}}\log|b-d|^2.
$$
Indeed the boundary term at infinity vanishes by neutrality, and averaging $P$ of the first list on a circle of the second gives its value at the center by harmonicity and disjointness. One may smooth the circles first or use the continuous traces of $P$. The strong $L^2$ limits give (3) and (4).

## 8. A consequence for individual indices

There is also a mean absolute error estimate. Put $B_n=-\sum_b\bar b\operatorname{Res}_b V_n$. Then
$$
         \sum_{X<n\le2X}
       \left|B_n-\frac1n\sum_{q\mid n}q a_q\right|\longrightarrow0 .
 \tag{16}
$$
Indeed integrate (6) for $Z$ over $B$ with $w(n)$ the signs of the differences. Each $K_b$ integrates to $-\bar b$, since the deleted disk contributes zero by angular symmetry. This proves (16), which does not give a pointwise rate for $n B_n$.

## 9. Construction just from the critical orbit

A short integral calculation gives all the numerators in (5). Fix $p$ and a maximum order $K$ (here $K=5$). Work modulo $F_p^{K+1}$ in $\mathbb Z[c]$. Starting at zero, iterate $f_c$ for $Kp$ steps to get $z$. Form
$$
         A=\frac{\prod_{i=0}^{p-1} f_c^i(z)}{F_p}
                    \pmod {F_p^K}.
$$
The numerator is divisible by $F_p$. The result is a unit even over the integers since
$$
             A\equiv\frac{x_p}{F_p}\prod_{i=1}^{p-1}x_i
                         \pmod {F_p}.
$$
Indeed $z\equiv x_p\bmod F_p^2$ by evenness and the other factors are $x_i$ modulo $F_p$. Use the pairwise unit resultants from §2, then lift the inverse to higher powers of $F_p$. For every $1\le k\le K$,
$$
 \boxed{\displaystyle
   2^{pk}F_p^k U_{p,k}=\operatorname{rem}_{F_p^k}(A^{-k}) .}      \tag{17}
$$
Here the remainder is the unique representative of degree below $k\deg F_p$.

Near any root $b$ of $F_p$, the phase of the continued cycle through zero at $b$ is the analytic fixed point $\beta$ of $f_c^p$ with $\beta(b)=0$. Each application of $f_c^p$ to two germs vanishing at $b$ improves their order of agreement by at least one, by evenness. Thus $z-\beta$ vanishes to order at least $K+1$. It follows that $F_p A$ agrees to that order with $\mu/2^p$ for the continued cycle. The right side of (17) divided by $2^{pk}F_p^k$ therefore has exactly the required principal parts. Both rational functions vanish at infinity, proving equality.

The [exact check](check_bands.py) compares (17) to the [binary pencil](BinaryPencil.md) through period seven and power five. It interpolates the polynomial in $t$ of degree at most $2^p$ using integral finite differences. Removing the smaller divisor factors leaves $Q_p(c,t^p)$ up to its constant sign. The logarithmic derivative in §2 then gives the numerators independently. This checks the finite algebra only. The estimates (6) and the limiting value problem are separate.

A further test for (2) would be an upper and a lower bound sharing a main term for growing numbers of factors. The estimates here are for **each fixed** number of factors. They supply no uniformity in that number, no cancellation over conjugate embeddings, and no independent value for $a$.
