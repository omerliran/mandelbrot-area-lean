# A block of exactly vanishing coefficients for quadratic critical orbits

Informal proof, December 30, 2026. Write $f_c(z)=z^2+c$, $x_j(c)=f_c^j(0)$ and $m(V)=\operatorname{area}(V)/\pi$. Here $m$ without an argument is a positive integer.

Two consequences are an [exact identity using all cycle multipliers](#5-an-exact-sum-over-all-cycles-with-no-cutoff) and a [closed signed sum over every period](#8-a-closed-sum-over-all-periods-for-the-first-component-dependent-coefficient). The former recovers the area through sums of squares. The latter evaluates a signed coefficient of the return maps. The [comparison](#9-what-survives-the-cancellation) explains the remaining gap.

Fix an attracting component $V$ of period $d$, center $a$, and inverse multiplier $c=g(w)$. All the identities of §1 are **local** at the center. They use no area or global information about the component.

## 1. The block and the next two terms

Use the polynomial
$$
 T(X,Y)=\prod_{r=0}^{m-1}(X^r-Y)^2
       =\sum_{i,e}t_{i,e}X^eY^i,\qquad m\ge2 .
$$
Then set
$$
 Z_i(w)=x_{(1+i)md}(g(w)),\quad Y_i(w)=\frac{w Z_i'(w)}{Z_i(w)},\quad
 B(w)=\sum_{i,e} t_{i,e}w^{me}Y_i(w).
$$
Each $Z_i$ has a simple zero at the origin. Indeed $x_d'(a)\ne0$ by the orbit derivative recurrence modulo two at algebraic integers. This derivative is the same at every multiple of $d$ since $f_a^d$ has spatial derivative zero at the critical point. Also $g'(0)\ne0$.

Put
$$
 L=(f_a^{d-1})'(a),\quad J=(f_a^{d-1})''(a),\quad
 \nu=\frac{J}{8 L^3},\qquad
 C_j=\frac1{(j+1)4^j}\binom{2j}{j}.
$$
These two derivatives are spatial, and $L\ne0$ since the center has exact period $d$.

The assertion is
$$
 \boxed{\begin{aligned}
 B(w)&=-\frac m2 w^{m^3}+A_m w^{m^3+m}
               +D_{m,V}w^{m^3+m+1}+O(w^{m^3+m+2}),\\
 A_m&=\frac{3m}{2}+\frac{m+1}{4^{m+1}}\binom{2m}{m},\\
 D_{m,V}&=(m^2+m+1)
       \left(\frac{C_m}{8}+\frac{C_{m-1}}{32}
                           +\frac{\nu C_{m-1}}{2}\right).
 \end{aligned}}                                                     \tag{1}
$$
In particular the first two nonzero terms are independent of the component. The next coefficient already distinguishes the main and period-two charts, where $\nu=0,-1/32$ respectively.

The square in $T$ matters. If all factors occur just once, the first nonzero power for $m\ge2$ is $w^{m^2}$, much earlier than $w^{m^3}$.

## 2. A local change of coordinate

Let $\beta=\beta(w)$ continue the cycle point equal to zero at the center. Put $G_w(s)=f_{g(w)}^{d-1}(g(w)+s)$. Thus
$$
 G_w(\beta^2)=\beta,\qquad 2\beta G_w'(\beta^2)=w,\qquad
 \beta=w/(2L)+O(w^2).
$$
Use $z=x^2/\beta^2-1$ as spatial variable. One return acts as
$$
 z\mapsto P_w(wz),\qquad
 P_w(s)=\left(\frac{G_w(\beta^2+\beta^2s/w)}{\beta}\right)^2-1.
$$
The removable factors extend across zero, with $P_w(0)=0$, $P_w'(0)=1$. Direct Taylor expansion gives
$$
 2\big(\sqrt{1+P_w(s)}-1\big)=s+\nu w s^2+O(w^2)                    \tag{2}
$$
locally in $s$, taking the square root equal to one at zero.

Write $R_w(z)=P_w(wz)$. For small $|w|$ the maps
$$
 K_w(z)=\lim_{l\to\infty}w^{-l}R_w^{\circ l}(z)
$$
converge locally uniformly on $|z|<4$, including the removable values at zero. In fact $R_w(z)=wz+O(w^2z^2)$, so $|R_w^{\circ l}(z)|\le2|w|^l|z|$ by summing the successive errors after division by $w^l$. The errors have size $O(|w|^{l+1}|z|^2)$ for the step from $l$ to $l+1$. Hence $K_w$ tends to the identity as $w\to0$. Its inverse is analytic on $|z|<2$ for sufficiently small $|w|$ by Rouché. Define
$$
 z_w(v)=K_w^{-1}(K_w(-1)v),\qquad
 u_w(v)=\sqrt{1+z_w(v)},\quad u_w(0)=1 .
$$
Here $z_w$ is analytic for $|v|$ slightly larger than one and $z_w(1)=-1$. We take $u_w$ near zero. Conjugacy gives
$$
 z_w(wv)=P_w(w z_w(v)),\qquad x_{ld}(g(w))=\beta u_w(w^l),\quad l\ge1.
$$
Indeed $z=-1$ is the initial value, and the sign follows since after one or more returns $x_{ld}/\beta\to1$ as $w\to0$.

There is an analytic function $H(w,t)$ near $(0,0)$ such that
$$
 u_w(v)^2=(1-v)H(w,wv),\qquad
 H(w,t)=\frac{w+P_w^{-1}(z_w(t))}{w-t}.
$$
Use the local inverse fixing zero. The numerator vanishes at $t=w$ by conjugacy and $z_w(1)=-1$, so the division is analytic. In particular $H(w,0)=1$. With $D(t)=2/(1+\sqrt{1-t})=\sum_{j\ge0} C_jt^j$ one obtains
$$
 H(0,t)=D(t),\qquad
 [w]H(w,t)=\frac{D(t)^2-\sqrt{1-t}}4+\nu t D(t)^2 .                \tag{3}
$$
For the first equality substitute $z_0(t)=-t$ into (2). For the second put $W=(w-t)H-w$. Equation (2) gives
$$
 W+\nu wW^2+O(w^2)=2(u_w(t)-1),\qquad
 u_w(t)=\sqrt{1-t}\left(1+\frac{wt}8+O(w^2)\right).
$$
Compare first powers of $w$ and use $D-1=tD^2/4$.

For $h_j(w)=[v^j]\log u_w(v)$ it follows that
$$
 \begin{aligned}
 h_j(w)&=-\frac1{2j}+\frac{w^j}2[t^j]\log H(w,t)\\
       &=-\frac1{2j}+a_j w^j+b_j w^{j+1}+O(w^{j+2}),\\
 a_j&=\frac{1}{4j\,4^j}\binom{2j}{j},\qquad
 b_j=\frac{C_j}8+\frac{C_{j-1}}{32}+\frac{\nu C_{j-1}}2
                      \quad(j\ge2).
 \end{aligned}                                                       \tag{4}
$$
Here the first line applies also to $j=1$. Use $2tD'/D=(1-t)^{-1/2}-1$ and $\sqrt{1-t}/D=(1+\sqrt{1-t}-t)/2$.

## 3. Cancellation before taking limits

Set $X=w^m$. Using the logarithmic derivative of $Z_i=\beta u_w(X^{1+i})$, the term from $\beta$ cancels by $T(X,1)=0$. The remaining series is
$$
 B(w)=\sum_{j\ge1}X^j\left[
      (w h'_j+mj h_j)T(X,X^j)
        +mj h_j(Y\partial_Y T)(X,X^j)\right].                       \tag{5}
$$
Each fixed coefficient uses only finitely many terms. Both evaluations vanish identically for $j<m$. For $j\ge m$ extract $X^{m(m-1)}$ from the two polynomial evaluations. At $j=m$ the residual polynomials start as $1-2X+O(X^2)$ and $-2X+O(X^2)$, respectively. At $j=m+1$ they start as $1+O(X^2)$ and $O(X^2)$. Thus (4) and (5) give, after division by $w^{m^3}$,
$$
 -\frac m2+\left(2m-\frac m2+(m^2+m)a_m\right)w^m
     +(m^2+m+1)b_m w^{m+1}+O(w^{m+2}).
$$
This is (1).

If the factors are unsquared, at $1\le j<m$ the derivative term in (5) has lowest power $X^{jm-j(j-1)/2}$ including the $X^j$ in front. The terms for $j\ge m$ have order at least $m+m(m-1)/2$ in $X$, meaning the corresponding bound times $m$ in $w$. The leading term therefore comes only from $j=1$ and is $(-1)^m(m/2)w^{m^2}$.

The [finite check](check_multiplier_block.py) works modulo powers of the monic exact-period center polynomial. The multiplier in the parameter coordinate is computed along a sufficiently late full return to approximate $\beta$. Each further full return raises the contact order by at least one since the multiplier vanishes simply. Dividing the orbit polynomials by the center polynomial leaves units over $\mathbb Q$ in the quotient by each such power. Clearing them and changing variables in (1) gives an integer polynomial congruence at all centers simultaneously. The script checks both displayed corrections, including their dependence on $J/L^3$, and the early term in the unsquared control up to its order of vanishing.

## 4. Consecutive returns

For a shorter list of orbit lengths change the shift from $m$ returns to one. The same calculation gives a known correction polynomial in place of the gap in (1). Use
$$
 \begin{aligned}
 \widehat Z_i(w)&=x_{(m+i)d}(g(w)),&
 \widehat B(w)&=\sum_{i,e} t_{i,e}w^e\frac{w\widehat Z_i'}{\widehat Z_i},\\
 H_m&=2m^2-m,&
 U_m(w)&=\prod_{r=1}^m(1-w^r)^2
        \left(1-\frac2m\sum_{r=1}^m\frac{w^r}{1-w^r}\right).
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
 \widehat B(w)=-\frac m2 w^{H_m} U_m(w)+O(w^{H_m+m}).}              \tag{6}
$$
Indeed in (5) keep the initial $X^j=w^{mj}$, replace the two evaluations by $(w,w^j)$ and the factor on the derivative of $T$ by $j h_j$. For $j\ge m$ one has
$$
 \begin{aligned}
 T(w,w^j)&=w^{m(m-1)}\prod_{r=0}^{m-1}(1-w^{j-r})^2,\\
 (Y\partial_Y T)(w,w^j)&=-2 T(w,w^j)\sum_{r=0}^{m-1}\frac{w^{j-r}}{1-w^{j-r}}.
 \end{aligned}
$$
Only $j=m$ can contribute in (6), with $h_m=-1/(2m)+O(w^m)$.

Let $P_m(w)=[1/U_m]_{<m}$ denote Taylor truncation through degree $m-1$. This polynomial has rational coefficients, and their absolute sum is $\le\exp(C\sqrt{m})$. For large $m$ take $|w|=\exp(-1/\sqrt{m})$. The sum in parentheses before multiplication by $2/m$ is $O(\sqrt m\log m)$ by splitting at $\sqrt m$. The reciprocal product costs at most
$$
 \exp\left(2\sum_{k\ge1}\frac1{k(\exp(k/\sqrt m)-1)}\right)
 \le \exp(2\sqrt m\,\zeta(2)).
$$
Cauchy's estimate proves the assertion after changing the constant.

## 5. An exact sum over all cycles, with no cutoff

Put $N_d=\deg A_d^{\rm cen}$, where $A_d^{\rm cen}(c)$ is the monic polynomial of exact-period-$d$ centers. In this section $V$ runs over all the charts of that period, once per center. At an arbitrary center $a$ let $\mathcal L_d(a)$ be the multiset of multipliers of the cycles of exact period $d$ at the parameter $a$, one multiplier per cycle. Discard the zero multiplier when using negative powers.

Fix a polynomial $p(c)$, with
$$
                        2\deg p<d m^2 .
$$
For any integer $s\ge0$ define
$$
 \mathcal T_s(p)=
 \sum_{i,e}t_{i,e}\!\!\sum_{x_{(m+i)d}(a)=0} p(a)
       \sum_{\lambda\in\mathcal L_d(a),\ \lambda\ne0}
                   \lambda^{e-H_m-s}.
$$
Let $P_{m,r}=[w^r]P_m(w)$. For $0\le k<m$ the exact identity is
$$
 \boxed{\displaystyle
   \frac2m\sum_{r=0}^k P_{m,r}\,\mathcal T_{k-r}(p)
                     =[w^k]\sum_V p(g_V(w)).}                       \tag{7}
$$
In particular taking $p=1$ gives $\mathcal T_s(1)=(m/2)N_d[w^s]U_m$ for $0\le s<m$. These sums include cycles with arbitrarily large multiplier. No near-unit selection or averaging is needed.

### Proof of (7)

Over the generic parameter put
$$
 \mathcal C_d(c,w)=\prod_{X:\operatorname{per}X=d}
                          (w-(f_c^d)'(X)).
$$
At $c=0$ the periodic points of $z\mapsto z^2$ are all simple as roots of every corresponding return equation. The generic equations therefore have simple roots too. The product is over cycles and the derivative is taken at any point of the cycle. Galois invariance and integrality give coefficients in $\mathbb Q[c]$, since all the periodic points are integral over $\mathbb Q[c]$. At every center the same product specializes with its exact periods unchanged. Indeed periodic points are algebraic integers there and the multiplier of a return is divisible by two, so it cannot be a root of unity. Thus all the roots of the return equations are simple.

The number $r_d$ of cycles satisfies $d r_d=2N_d$ by inversion of the two divisor sums with totals $2^d$ and $2^{d-1}$. For large $|c|$ all points on all these cycles have modulus $(1+o(1))\sqrt{|c|}$, first by the escape bound and then $z^2=f_c(z)-c$. Thus every multiplier has modulus $(1+o(1))2^d |c|^{d/2}$. As a polynomial in $c$, $\mathcal C_d$ has degree $N_d$ with constant nonzero leading coefficient $b_d$ independent of $w$. At $w=0$ the $N_d$ different centers supply all its roots. Consequently for $w$ near zero,
$$
 \mathcal C_d(c,w)=b_d\prod_V(c-g_V(w)).
$$
For every $l\ge1$ the power sum $\sum_V g_V(w)^l$ is a polynomial in $w$ of degree at most $\lfloor 2l/d\rfloor$. Indeed it is polynomial by Newton sums. The estimate at infinity follows from the same multiplier bound applied to roots in $c$ at arbitrary large $w$. One may first use generic $w$ to avoid the exceptional parameter fibers and then use polynomiality.

Let $X=x_{(m+i)d}$. The sum of $p(a) w\partial_w\log\mathcal C_d(a,w)$ over roots $a$ of $X$ equals
$$
 \sum_V p(g_V) \frac{w(X\circ g_V)'}{X\circ g_V}
    -\sum_{V,a}w g'_V\,\frac{p(a)-p(g_V)}{a-g_V}.                    \tag{8}
$$
The last sum is a polynomial in $w$ of degree at most $\lfloor 2\deg p/d\rfloor$. Expand the divided difference and differentiate the power sums. At each root $a$ the positive coefficient of order $h$ in $w\partial_w\log\mathcal C_d(a,w)$ is $-\sum_{\lambda\ne0}\lambda^{-h}$, including the minus sign. The zero multiplier contributes only to degree zero.

Now multiply (8) by $t_{i,e}w^e$ and sum. Since $e\le m(m-1)$ and $H_m-e\ge m^2$, the polynomial correction is invisible at degrees $H_m+s$, $s\ge0$. By (6),
$$
 \mathcal T_s(p)=\frac m2 [w^s]U_m(w)\sum_V p(g_V(w)),\qquad 0\le s<m.
$$
Triangular inversion proves (7).

## 6. Individual charts and the area

For each $V$ let $E_V(c)$ have degree less than $mN_d$ and satisfy the polynomial congruences
$$
 E_V\equiv1\bmod(c-a_V)^m,\qquad
 E_V\equiv0\bmod(A_d^{\rm cen}(c)/(c-a_V))^m,\qquad a_V=g_V(0).
$$
The Chinese remainder theorem gives this polynomial over $\mathbb Q(a_V)$. No coefficients of $g_V$ beyond the center are needed as input. If $2N_d<dm$, the degree condition in §5 holds for $p_V(c)=cE_V(c)$. By (7),
$$
 G_{V,k}=\frac2m\sum_{r=0}^k P_{m,r}\mathcal T_{k-r}(p_V)
              =[w^k] g_V(w),\qquad 0\le k<m.                        \tag{9}
$$
In particular the high-period sums reconstruct individual components without any multiplier matching. In each $\mathcal T$ all powers are integral and the arguments are nonzero algebraic numbers. The calculation can use Newton sums over the nonzero multipliers and polynomial traces over the centers. Matching conjugate high-period orbits is unnecessary.

For example take $m=2^{n+1}$ and all $d\le n$. With $\mathcal H_d$ the union of the attracting components of period $d$ this gives
$$
 \boxed{\displaystyle
 \sum_{d\le n}\sum_{V:\operatorname{per}V=d}
                 \sum_{k=1}^{m-1} k |G_{V,k}|^2
     =\sum_{d\le n}m(\mathcal H_d)+O(e^{-\eta m})}                    \tag{10}
$$
with some $\eta>0$. In fact the left side is a lower bound. Use the [uniform collar](PeriodTrace.md#2-all-the-weak-multipliers-together), where $|g_V'|\le C|g_V'(0)|$ on a disk of radius greater than one, and the area formula. The tail on one chart is $\le C e^{-\eta m}|g_V'(0)|^2$. Sum using $|g_V'(0)|^2\le m(V)$. There is no error estimate here for the omitted periods. The [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) identifies the limit as $m(M)$.

## 7. The first term from infinity

Suppose $m$ is even and $\ell=dm^2/2$. Precisely one extra term occurs for $p=c^\ell$.
$$
 \boxed{\displaystyle
 \mathcal T_0(c^\ell)-\frac m2\sum_V a_V^\ell
   =2^{md-1}(1-2^d)^2\,\frac{2N_d}{d}\,(-1/4)^\ell .}             \tag{11}
$$
Here the $\mathcal T$ definition is used also at equality in the degree condition. Coefficients with $1\le s<m$ in the formula for $\mathcal T_s$ below (8) are unchanged.

Indeed every point $z$ of the cycle obeys $z^2=-c(1+o(1))$ for large $|c|$. The multiplier therefore satisfies $w^2=(-4c)^d(1+o(1))$. All $N_d$ roots $c$ of $\mathcal C_d(c,w)$ tend to infinity as $|w|\to\infty$. Taking the $m^2/2$ power gives
$$
 [w^{m^2}]\sum_V g_V(w)^\ell=N_d(-1/4)^\ell.
$$
Only the highest term in the divided difference of (8) can reach $w^{m^2}$, and applying $w\partial_w/\ell$ gives the factor $2/d$. It occurs once for each of the $2^{(m+i)d-1}$ centers in row $i$. Only $e=m(m-1)$ can contribute and $[X^{m(m-1)}]T(X,Y)=(1-Y)^2$. This proves (11) with the sign from (8).

The all-cycle part of the checker uses the exact multiplier polynomials at periods one through three. It computes the nonzero multiplier powers using their own recurrence, takes parameter residues against the center polynomials, and compares with power sums of the multiplier equation in the other variable. It checks all monomial weights through degree $dm^2/2$ for $m=2,4$, including the nonzero discrepancy in (11).

## 8. A closed sum over all periods for the first component-dependent coefficient

There is a cancellation for the term containing $\nu$ in (1). Write $d=d(V)$ and use $L,J,\nu$ at each center as in §1. Put $W_V=g_V'(0)L^3$. Then
$$
 \boxed{\displaystyle
   \sum_V W_V(1-8\nu_V)\frac{t^d}{1-t^d}
              =\frac{t(1-8t)}{2(1-4t)} .}                          \tag{12}
$$
The identity holds formally, also as a sum grouped by period for $|t|<1/4$, and absolutely even over individual components for $|t|\le1/8$. Thus the values at $t=1/8,1/16$ are $0,1/48$.

To retain the center positions we prove an identity of rational functions first. Use
$$
 \begin{aligned}
 D_j&=2^{j-1},& L_j(c)&=(f_c^{j-1})'(c)=D_j\prod_{k=1}^{j-1}x_k(c),\\
 Q_j(c)&=L_j(c)/x_j(c),&
 r(n,j)&=1+((n-1)\bmod j).
 \end{aligned}
$$
Define $F_1(c)=1/c$ and $F_n(c)=-4cL_{n-1}(c)^2/x_n(c)$ for $n>1$. We claim
$$
 \boxed{\displaystyle
 \sum_{d\mid n}\sum_{V:\operatorname{per}V=d}
      \frac{2W_V(1-8\nu_V)}{c-a_V}
   = F_n(c)+\sum_{1\le j<n}Q_j(c)
        \left(\frac1{x_{r(n,j)}(c)}-\frac1{x_n(c)}\right).}         \tag{13}
$$
In fact $F_n$ is the proper part of $L_n^2/x_n$, since $x_{n-1}^2=x_n-c$. It has just the exact period-$n$ poles with residues $L^2/x_n'(a)=2W_V$. Use $g_V'(0)=1/(2L x_n'(a))$, which follows from the marked orbit and multiplier equations.

Fix $j<n$ and $r=r(n,j)$. The poles of $Q_j$ are exactly the period-$j$ centers. To compute the principal parts in (13) take a center $a$ of period $e$.

* If $e<j$ then $Q_j(a)=0$ unless $j=2e$, by counting the factors $x_k$ with $e\mid k$. When $j=2e$ either both reciprocals are regular or both have simple poles with the same residue since $e\mid r$ exactly when $e\mid n$. Thus this case contributes no poles.
* If $e=j$ and $r<j$ then $x_n=x_r+O(x_j^2)$ by evenness of the iterates and the return through zero. If $e=j=r$, then $x_n=x_j+L_j x_j^2+O(x_j^3)$ near $a$. This follows by expanding the last full return about zero, using $x_{n-j}=x_j+O(x_j^2)$. The difference of reciprocals in (13) now equals $L_j+O(x_j)$ and the residue of the product is $L^2/x_j'(a)=2W_V$.
* If $e>j$, only $e\mid n$ contributes, with residue $-Q_j(a)/x_e'(a)$.

The sum of the last type of residues at $a$ equals $-J/(Lx_e'(a))=-16W_V\nu_V$. Indeed spatial logarithmic differentiation of the derivative product gives $J/L=\sum_{j<e}Q_j(a)$. Thus the principal parts agree everywhere. Both sides vanish at infinity, proving (13).

The sum on the right of (13) after $F_n$ is $O(1/c^2)$ there. Write $A_n=[c^{-1}]F_n$. The leading coefficients give $A_1=1$ and $A_n=-4^{n-1}$ for $n>1$. Consequently
$$
 \sum_{d\mid n}\sum_{V:\operatorname{per}V=d}
             W_V(1-8\nu_V)=A_n/2,\qquad
 \sum_{V:\operatorname{per}V=n}W_V=A_n/2 .
$$
The first equality gives (12). Möbius inversion bounds the grouped terms by $O(4^d)$ and also gives
$$
 16\sum_{V:\operatorname{per}V=d}W_V\nu_V
        =-\sum_{e\mid d,\ e<d}\mu(d/e)A_e.                          \tag{14}
$$
In particular the left side is exactly one at every prime. Both terms of $D_{m,V}$ after separating its universal part and its multiple of $\nu_V$ can therefore be summed against $W_V$.

### Absolute convergence

At an exact center use the [immediate basin map](OrbitSpectrum.md#2-inner-annuli-and-the-cost-of-moving-poles) $\phi$ normalized by
$$
 \phi(0)=0,\qquad f_a^d(\phi(z))=\phi(z^2).
$$
It exists by the proper degree-two disk return with critical point zero. It is odd because two distinct nearby points mapping to the same value under the return must be opposite, by the local form $G_0(z^2)$ with $G_0'(0)\ne0$. Expanding at orders two and four gives $L\phi(z)=z-2\nu z^3+O(z^5)$. Apply the area theorem to $1/(L\phi(1/z))$ on the exterior disk. This gives $|\nu|\le1/2$.

With $\tau=x_d'(a)/L$ we have $W_V=L/(2\tau)$. The [reciprocal estimate](ReciprocalBounds.md) gives $|1/\tau|\le\exp(C\log^2(2d))$. By [CenterMeans §5.1](CenterMeans.md#51-near-full-growth-on-most-centers), (12) with a fixed sufficiently small tolerance, $|L|\le2^{3d/2}$ except on a fraction $O(e^{-\delta d})$ of the centers for some $\delta>0$. Always $|L|\le4^{d-1}$. Since there are at most $2^{d-1}$ centers, it follows for some $\delta'>0$ that
$$
 \sum_{V:\operatorname{per}V=d}|W_V|(1+8|\nu_V|)
                         \le C'8^d e^{-\delta'd}.
$$
This proves the asserted componentwise absolute convergence.

## 9. What survives the cancellation

For $h\in\mathbb C[c]$ with $\deg h<D_n$ multiply (13) by $h$ and take $[c^{-1}]$ at infinity. In the second term, every contribution containing $Q_j/x_n$ vanishes by degree. The result is
$$
 \begin{aligned}
 2\sum_{d\mid n}\sum_{V:\operatorname{per}V=d}
      h(a_V)W_V(1-8\nu_V)
    &=[c^{-1}]h F_n\\
    &\quad+\sum_{j<n}[c^{-1}]
             \frac{h L_j}{x_j x_{r(n,j)}}.                         \tag{15}
 \end{aligned}
$$
The last sum is zero for $h=1$ and already equals $\sum_{j\mid n-1}D_j$ for $h=c$, $n>1$. In the latter calculation only $r(n,j)=1$ contributes.

For the main chart $g(w)=w/2-w^2/4$, the signed weight $W(1-8\nu)$ is $1/2$ and the normalized area is $3/8$. For the period-two chart $g(w)=-1+w/4$ the signed weight is $-5/2$ and the normalized area is $1/16$. Thus (12) evaluates a different Lambert sum from the one with area weights.

To recover $|g_V'(0)|^2$ individually from $W_V$ by polynomial interpolation use the values $\overline{g'_V(0)}/L^3$. To recover it from the weight $W_V(1-8\nu_V)$ in (15) use $\overline{g'_V(0)}/(L^3-J)$ instead. Section 10 proves that these denominators are nonzero. Such interpolation polynomials exist through any finite cutoff. They already use the matched conjugate data, and their terms in (15) need their own evaluation. Equation (10) recovers the area by applying the matching after (7). The new signed evaluations do not yet determine the squared magnitudes in (10) independently.

The checker also clears (13) by $x_n$ and verifies the resulting numerator modulo each exact-period factor through period eleven. These calculations and the proofs here are informal mathematics with exact arithmetic tests. There is no new Lean claim.

## 10. How much information the squares retain

Take any finite union of full periods. Set
$$
        b_V=2W_V(1-8\nu_V),\qquad S=\sum_V |b_V|^2.
$$
The $b_V$ are nonzero and pairwise distinct. Indeed, fix a prime over two in the splitting field of the center polynomials. All distinct centers of the list remain distinct on reduction. They are roots of $x_l$ for a common multiple $l$ of the positive integers through the cutoff and $x_l'\equiv1$ modulo two. At a center $a$ of period $d>1$ every $x_j(a)$ with $1\le j<d$ is a unit at that prime. This also follows from the critical orbit after reduction, since the only coincidences of the roots of $x_l$ and $x_j$ remain the common roots when both periods divide $l$. Thus
$$
 b_V=\frac{L^2-\sum_{j<d}Q_j(a)}{x_d'(a)}
                      \equiv \frac1a \pmod{\mathfrak p},
$$
since only $Q_1$ survives in the numerator. The potential collision with the period-one label $1$ is at period two only, where the label is $-5$.

Let $K$ be the splitting field, $G$ its Galois group, and $\iota$ complex conjugation in the given embedding. The field $\mathbb Q(S)$ is exactly the fixed field of the centralizer of $\iota$ in $G$. Indeed write $b(a)=b_V$ at $a=a_V$. For $\sigma\in G$,
$$
 \sigma S=\sum_a b(a)b((\sigma\iota\sigma^{-1})a),\qquad
 S-\Re(\sigma S)=\frac12\sum_a
       |b((\sigma\iota\sigma^{-1})a)-b(\iota a)|^2 .
$$
Equality with $S$ forces the permutations to coincide by separation, and the action on the centers is faithful. Conversely any $\sigma$ commuting with $\iota$ fixes $S$. The field claim follows by Galois correspondence.

In particular the left side of (10) belongs to $\mathbb Q(S)$ when the same period list is used. Every Taylor coefficient is computed equivariantly over the center field, for example by (9), and conjugate pairing is preserved by the centralizer. The same argument applies to sums over whole periods of a fixed polynomial with rational coefficients in the chart coefficients and their conjugates, allowing a different polynomial at each period. This field statement concerns a finite list. It does not give a uniform evaluation of $S$ or a finite expression for the limiting area.

### A converse at every period

For any $d\ge2$ the vectors $([w^k]g_V)_{1\le k<d}$ separate the period-$d$ centers. Thus the finite sum in (10) generates **exactly** $\mathbb Q(S)$, by applying the same difference-of-squares argument to the vectors with weights $k$. In fact any strictly positive rational weights depending only on the period and the Taylor index suffice. Extra terms with positive weights preserve the conclusion. The same is true of strictly positive rational weights by period in $S$.

To prove separation suppose two inverse multiplier charts at centers $a,b$ have equal coefficients through degree $d-1$. Use the ring of integers of $K$ localized at a prime $\mathfrak p$ over two. In this paragraph write $[z]$ for reduction to the residue field. Put $x_i=x_i(a)$ and $y_i=x_i(b)$ for $0\le i<d$, continuing the indices cyclically. Each orbit has distinct reduced entries by the exact return property.

The multipliers $\lambda_a(\delta)$ and $\lambda_b(\delta)$ at $a+\delta$ and $b+\delta$ have equal coefficients through the same degree by series inversion in $K$. At $a+X-X^2$ write the marked periodic points as $x_i+X+h_i(X)$, $h_i(0)=0$. They have integral coefficients by the periodic-point equation whose spatial derivative at the center after subtracting the point is $-1$. The recurrence reads
$$
 h_{i+1}=2x_iX+2(x_i+X)h_i+h_i^2 .
$$
Modulo two the cyclic system implies $h_i=h_i^{2^d}$, so the positive order forces $h_i\equiv0$. Substitute back to obtain $h_{i+1}\equiv2x_iX\bmod4$. Thus
$$
       2^{-d}\lambda_a(X-X^2)
       \equiv\prod_{i=0}^{d-1}(x_i+(1+2x_{i-1})X)\pmod4.
$$
The analogous product at $b$ agrees through degree $d-1$ modulo four. Its top coefficient agrees as well, since $1+2\sum_i x_i$ modulo four is determined by the degree $d-1$ coefficient modulo two.

Match the distinct reduced roots by $[y_{\sigma i}]=[x_i]$. Evaluate the two products at $-x_i/(1+2x_{i-1})$. Every factor on the second side except at $\sigma i$ is a unit. Consequently
$$
     \frac{y_{\sigma i}}{1+2y_{\sigma i-1}}
                \equiv\frac{x_i}{1+2x_{i-1}}\pmod4 .
$$
Put $h=b-a$. The reduction of $y_{\sigma i-1}-x_{i-1}$ is constant in $i$ since its square is $[h]$. Lift that constant to $t$ and put $u=1+2t$. Then $y_{\sigma i}\equiv u x_i\bmod 2\mathfrak p$ and $u^2\equiv1\bmod4$. Taking successors gives $y_{\sigma i+1}\equiv x_{i+1}+h\bmod 2\mathfrak p$.

It follows that $z\mapsto u(z+h)$ permutes the $x_i$ modulo $2\mathfrak p$. Modulo $\mathfrak p$ this permutation is translation by $[h]$, of order dividing two. The entries have distinct reductions, so the square fixes each entry modulo $2\mathfrak p$. The square translates by $2(1+t)h$ in this quotient. If $a\ne b$, then $[h]\ne0$, forcing $[t]=1$ and $[h]=1$. In particular $u\equiv-1\bmod 2\mathfrak p$.

The permutation is now $z\mapsto-z-h$. Modulo $\mathfrak p$ it commutes with the successor map $z^2+a$ because translation by one does in characteristic two. Thus it commutes on the orbit modulo $2\mathfrak p$ too, again by distinctness. Subtract the commutation equation at $x_0=0$ from the one at $x_i$ to get $2(x_i^2+h x_i)\equiv0\bmod 2\mathfrak p$. This would force every $[x_i]$ to satisfy $[x_i]^2+[x_i]=0$, impossible for $d>2$. There is just one center at period two.

The checker constructs these products in degree-$d$ extensions modulo four for $2\le d\le10$. Every coefficient list through index $d-1$ separates at modulus four. At modulus two the products give only 5 lists for the 6 centers of period four and 116 lists for the 120 centers of period eight.

### The power series of squares

The argument also gives a contrast at the level of functions. For any sequence of strictly positive rational numbers $q_d$, the formal power series
$$
                   \sum_{d\ge1} q_d\,t^d\sum_{\operatorname{per}V=d}|b_V|^2
$$
satisfies no nonzero polynomial differential equation over $\mathbb C(t)$. To see this it suffices to use periods $d=3^k$. At a prime above two, a Frobenius automorphism acts on their centers with all cycle lengths $d$. Indeed the roots in characteristic two have exact critical period $d$ by simple reduction of $x_d$ and all its divisor factors. The identity $x_j(c)=\sum_{l=0}^{j-1}c^{2^l}$ modulo two shows $c^{2^d}=c$. If $c$ were fixed at a proper divisor $j$ of $d$, then $x_d(c)=(d/j)x_j(c)=x_j(c)$ since $d$ is odd, contradicting exactness.

By [the real center count](CenterResidues.md#much-faster-degree-growth-using-the-real-centers), there are $(2^{3^k-1}-2^{3^{k-1}-1})/3^k$ real centers at this period. This integer is prime to three since $4^{3^{k-1}}-1$ has valuation $k$ at three by successive cubing. A power of Frobenius fixing the sum of squares at this period must commute on these centers with complex conjugation by the separation argument. In particular it preserves the real subset, so the exponent is divisible by $3^k$. Thus the single coefficient has degree at least $3^k$.

The [coefficient argument](CenterResidues.md#why-a-differential-equation-would-contradict-this-bound) now applies. A differential equation for an algebraic-coefficient series descends by linear dependence to a number field. In a relation of least degree in the derivatives including order zero, some partial derivative evaluates to a nonzero series. The first coefficient receiving a linear contribution from the unknown coefficient of order $j$ then has a nonzero polynomial in $j$ as its multiplier, a sum of distinct falling factorials. For large $j$ all quadratic and higher terms in the tail enter later. Thus all coefficients would lie in one finite extension, contradicting the growth just proved.

In particular squaring the individual weights of the cancellation at $1/8$ corresponds, apart from a constant factor, to $q_d=(8^d-1)^{-2}$. Differential transcendence of the generating function does not exclude a closed expression at any specified argument.
