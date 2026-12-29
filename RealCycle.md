# A real-root sum from period two

Informal proof, 29 December 2026. Write $dm=dA/\pi$ for normalized planar measure and $a=m(M)$. Take
$$
 Z_0=0,\quad Z_{j+1}(z)=Z_j(z)^2+z,\qquad
 d=2^{n-1},\quad k=d^2,\quad C=8,
$$
$$
 F(z)=-z-C-Z_n(z)/k,\qquad h(z)=z^2+Cz .
$$
For each unordered two-cycle $\{z,w\}$ of $F$ with $z\ne w$, take the number
$$
                    y=h(z)+h(w)+7 .
$$
Let $R_n$ be the monic polynomial with these numbers as roots. For every $n\ge4$ it has **integer coefficients** and degree $d(d-1)/2$. Its roots are simple and have modulus less than $73$. The $d/2$ real ones come precisely from cycles with $w=\bar z$. Neither point of such a cycle is real. Then
$$
 \boxed{\displaystyle
   a=\lim_{n\to\infty}\sum_{\substack{R_n(y)=0\\ y\in\mathbb R}}y .} \tag{1}
$$
This is just the sum, without weights, normalization or subtraction. The sum of **all** roots is zero. There is another monic integer polynomial of the same degree and with the same first $d/2-1$ power sums, for which the sum of the real roots is exactly zero.

The proof uses the exterior of a critical sublevel and needs no exceptional-set theorem. See [FirstMoment](FirstMoment.md) for the corresponding argument inside the attracting components. Both coordinates satisfy the very same scalar equation
$$
                  Z_n(z)=Z_n(w)=-k(C+z+w).                          \tag{2}
$$
For the real roots of $R_n$ this common target is real and negative. For some $c_0>0$ the sums $S_n$ in (1) satisfy
$$
    S_n-S_{n+1}\ge c_0 n^{-6},\qquad S_n-a\ge (c_0/5)n^{-5}
$$
for all sufficiently large $n$. Thus they eventually decrease strictly to $a$ from above. They are algebraic integers and eventually irrational. The proof gives no irrationality conclusion for $a$.

## 1. The inverse branches

All the zeros of $Z_n$ lie in $M$ and $|Z_n|\le2$ throughout $M$. All its critical values have modulus at most two. Indeed at any regular radius $R>2$, each component of the inverse disk maps properly onto the disk and contains a root. Since $M$ is connected, there is only one component. It is simply connected by the maximum principle on the inside of each Jordan curve in it. The degree formula for a proper disk map accounts for all $d-1$ critical points in this component. Let $R$ decrease to two.

For any solution of (2), both coordinates lie in the disk of radius three. Indeed if $r=|u|\ge3$, then $|Z_2(u)|\ge2r$, $|Z_3(u)|\ge11r$, $|Z_4(u)|\ge362r$, and the modulus at least quadruples thereafter. So $|Z_n(u)|>k(C+2r)$ for all $n\ge4$. Apply this to the coordinate of largest modulus. It follows that $|y|<2(9+24)+7=73$.

Also $F(x)<x$ for every real $x$. For $|x|\le3$ use $C+2x\ge2$ and $Z_n(x)=Z_{n-1}(x)^2+x\ge-3$. For $|x|\ge3$ use the growth bound and positivity of $Z_n(x)$ there. There are no real periodic points.

For $|s|\le6$ let $g_j(s)$ be the $d$ analytic branches of
$$
                Z_n(g_j(s))=-k(C+s).                              \tag{3}
$$
The disk in the target omits all critical values, with room to spare. The same growth bound gives $|g_j|<3$. For each ordered pair of labels $(j,l)$ the equation
$$
                     s=g_j(s)+g_l(s)                              \tag{4}
$$
has one simple root in the disk by Rouché. Thus (2) has $d^2$ distinct ordered solutions including $d$ on the diagonal. It is the system $F(z)=w,\ F(w)=z$. With $F^2=F\circ F$, this proves that $F^2(z)-z$ has only simple roots.

For real $s$ the branches come in conjugate pairs $j,j^*$, with no branch real by (3) and the real bounds just used. The solution of (4) for $l=j^*$ is real by uniqueness and gives $w=\bar z$. Conversely all solutions with $w=\bar z$ occur in this way. Thus
$$
               \mathcal B_n=\{z:F(z)=\bar z\}
$$
has exactly $d$ points. Section 4 will show that distinct unordered pairs give distinct $y$ values. Conjugating an unordered cycle then preserves its value precisely if it preserves the cycle. The real-periodic case has been ruled out, so the number of real roots is $d/2$ as claimed.

## 2. An exact circular average

Set
$$
           W_n=\{z:|Z_n(z)|<k(C+2\Re z)\}.
$$
For large $n$ we have
$$
                       S_n=m(W_n)+O(1/d).                           \tag{5}
$$
Here the exponentially small error in $n$ is to the finite area only.

Take $\psi$ satisfying $Z_n(\psi(t))=t^d$ and $\psi(t)\sim t$ at infinity, univalent on $|t|>2^{1/d}$. Indeed above the exterior of the disk of radius two there is a connected unbranched covering of degree $d$, by the critical-value bound and the single cycle of branches at infinity. Lifting $t\mapsto t^d$ there gives $\psi$. The branches at all $d$ rotations of $t$ are distinct, so it is injective. It respects complex conjugation by normalization.

For $2/k\le|\zeta|^d\le k/2$, $|R-C|\le13/2$, set
$$
        U_\zeta(R)=\psi\big(\zeta(kR)^{1/d}\big),\qquad
        V_\zeta(R)=U_{1/\zeta}(R)
$$
using the principal root. Both are holomorphic on a neighborhood and bounded by three for large $n$. Indeed the $d$th powers of the moduli of their arguments are between $3$ and $8k^2$. The upper bound is eventually less than $2(3/2)^d$, and $|Z_n(u)|\ge2(|u|/2)^d$ on $|u|\ge3$. Rouché now gives a unique simple solution
$$
                R_\zeta=C+U_\zeta(R_\zeta)+V_\zeta(R_\zeta)
$$
in the disk. For $|\zeta|=1$ it is real by uniqueness. The curve
$$
          \Gamma:\quad u=U_\zeta(R_\zeta),\qquad|\zeta|=1
$$
is the image by $\psi$ of a positive radial graph, hence is a simple closed curve. It is smooth and positively oriented, since the argument of the input increases and the exterior map is normalized at infinity.

The region $W_n$ is its interior. Indeed $W_n$ and its boundary lie in the radius-three disk by §1. At every boundary point $u$, $C+2\Re u>2$, so $|Z_n(u)|>2$. Write $u=\psi(t)$ and let $\zeta=t/|t|$. Then $R=C+2\Re u$ solves the displayed equation and $u$ lies on $\Gamma$. Conversely the whole curve satisfies the equality of the two sides in the definition of $W_n$. Now $W_n$ is nonempty and bounded, proving the assertion.

Put $J(\zeta)=h(U_\zeta(R_\zeta))-h(U_\zeta(C))$. The $d$ samples with $\zeta^d=-1$ give the $d$ distinct selected coordinates in $\mathcal B_n$ in the first term and the roots of $Z_n+kC$ in the second. The first and second power sums of the latter roots are $-d/2,d/2$, since these sums start at $-1,1$ for $Z_2$ and double at each squaring. Thus
$$
                   S_n=\sum_{\zeta^d=-1}J(\zeta).
$$
For the continuous average, $Z_n(u)=\zeta^d k(C+2\Re u)$ along $\Gamma$. Apply the logarithmic differential with $\mathrm d$ denoting differentiation. We obtain
$$
 \begin{aligned}
 \frac{d}{2\pi i}\oint_{|\zeta|=1}J(\zeta)\frac{\mathrm d\zeta}{\zeta}
 &=-\frac1{2\pi i}\oint_{\Gamma} h(u)\,\mathrm d\log(C+2\Re u)\\
 &=\int_{W_n}\frac{C+2u}{C+2\Re u}\,dm(u)=m(W_n).                 \tag{6}
 \end{aligned}
$$
Indeed the $\mathrm d\log Z_n$ term cancels the $U_\zeta(C)$ term exactly. Both give the sum of $h$ over the zeros of $Z_n$ by residues, using the level curve $|Z_n|=kC$ for the second. The next equality is Stokes. The integrand has real part one and its imaginary part integrates to zero by conjugation.

On the full annulus $|J|\le66$. By Cauchy's estimate each Laurent coefficient of index $jd$ has modulus at most $66(2/k)^{|j|}$. Only these indices survive the discrete sum. Thus
$$
                 |S_n-m(W_n)|\le \frac{264d}{k-2},
$$
which proves (5). On $M$ one always has $|Z_n|\le2$. At every $z$ outside $M$, once the orbit is sufficiently large it grows by at least squaring and dividing by two at each step. Thus $\liminf_n d^{-1}\log|Z_n(z)|>0$. It follows that $\mathbf1_{W_n}\to\mathbf1_M$ pointwise everywhere. This proves (1) by bounded convergence on the radius-three disk.

## 3. Strict decrease from a disk near the cusp

The sets $W_n$ are nested. For $|z|<3$ outside $W_n$ put $b=k(C+2\Re z)>2k$. Then $|Z_{n+1}(z)|\ge b^2-3>4b$, as needed since $k$ quadruples. We show that $W_n\setminus W_{n+1}$ contains an entire disk of radius at least $c n^{-3}$ for some fixed $c>0$ and all sufficiently large $n$.

Let
$$
        l=\lfloor\log_2 n\rfloor-1,\qquad j=n-l,\qquad
        B=2^{3(n-1)/(2\cdot2^l)} .
$$
Then $7\le B\le64$ for large $n$. There is a unique $x>0$ such that $Z_j(1/4+x)=B$, by monotonicity and growth on this real ray. We have $x\to0$ by escape on the ray.

We include the perturbation estimate from the [real cusp argument](MarkedStability.md#6-what-convergence-of-the-marked-series-forces) at this stopping time. Write
$$
     y_i=Z_i(1/4+x)-1/2,\qquad
     p_i=y_i^2+x,\qquad y_{i+1}=y_i+p_i .
$$
The first step into $[-\sqrt x,\infty)$ lands at most at $-\sqrt x+2x$, by monotonicity of $y+y^2+x$ on $[-1/2,\infty)$. Increments up to $+\sqrt x$ are at most $2x$ on that interval of width $2\sqrt x$. Thus $j\gtrsim x^{-1/2}$, so $x\gtrsim n^{-2}$. For $|v|\le c n^{-3}$ put
$$
          r_i=|Z_i(1/4+x+v)-Z_i(1/4+x)|/p_i .
$$
We have $r_0=0,\ r_1\le |v|/p_1$. For $1\le i<j$,
$$
     p_{i+1}=p_i(1+2y_i+p_i),\qquad
     r_{i+1}\le r_i+|v|/p_{i+1}+2p_i r_i^2 ,
$$
using $1+2y_i\ge1/2$. Since $\sum_{i<j}p_i=B\le64$ and $\sum_{i\le j}1/p_i\lesssim n^3$, induction gives $r_i\le A c$ through time $j$ with a fixed $A$. Indeed choose $A$ twice an upper bound for the coefficient of $c$ in the summed forcing terms and take $128 A^2 c^2\le Ac/2$. As $p_j$ is bounded, we can ensure $B-1/4\le|Z_j(1/4+x+v)|\le B+1/4$.

For each such $z=1/4+x+v$ we have $|z|<1$ and $|Z_i(z)|>6$ for $i\ge j$. Both the initial error in $\log_2|Z_j|$ relative to $\log_2 B$ and each subsequent difference $\log_2|Z_{i+1}|-2\log_2|Z_i|$ have modulus below $1/10$. Hence
$$
   \left|\log_2|Z_n(z)|-\tfrac32(n-1)\right|
                        \le (1/5)2^l\le n/10 .                     \tag{7}
$$
This puts $z$ inside $W_n$ and outside $W_{n+1}$ for large $n$, by comparing with $\log_2 k=2(n-1)$ and squaring once more. Thus the difference of the normalized areas is at least $c^2 n^{-6}$. Equation (5) transfers half this bound to the real-root sums for all sufficiently large $n$. Summing the resulting inequalities gives the lower bound for $S_n-a$.

## 4. Separation modulo four

The same calculation works for both $\tau=k$ and $\tau=0$ in
$$
             Z_n(z)=Z_n(w)=-kC-\tau(z+w).                          \tag{8}
$$
The second choice will provide a comparison. In either case $z,w$ are algebraic integers. Indeed the two equations are monic in their respective variables and all other terms have smaller total degree. Reduction shows the ring they generate over $\mathbb Z$ is finite as a module, spanned by $z^i w^j$ with $0\le i,j<d$. The unordered pairs with unequal coordinates are permuted by every automorphism of the algebraic numbers. Thus the monic polynomial of the $y$ values has integer coefficients.

Take the ring $B$ of integers of a number field containing all the solutions, and a maximal ideal $\mathfrak p$ over two. The two residues modulo $\mathfrak p$ determine the ordered solution uniquely. To see this, suppose $(z,w),(z',w')$ have the same respective residues. The divided differences $D_z,D_w$ of $Z_n$ at each pair of arguments reduce to $1$ modulo $\mathfrak p$, because
$$
          Z_n(X)\equiv T(X)=\sum_{j=0}^{n-1}X^{2^j}\pmod 2
$$
where the exponents are successive powers of two. In particular $T'=1$. Subtract the two systems. The matrix on $(z-z',w-w')$ has diagonal $D_z+\tau,D_w+\tau$ and off-diagonal entries $\tau$. Its determinant is one modulo $\mathfrak p$, hence nonzero. So the coordinates coincide.

We now show that the value $y$ **modulo $4B$** determines these two residues up to order. Write $s=z+w$ and $s'=z'+w'$ for two pairs with $y\equiv y'\bmod 4B$. Since
$$
                  y=s^2-2zw+Cs+7
$$
and $C$ is even, $(s-s')^2$ is zero modulo $2B$. Also $T(s-s')$ is zero there by additivity in characteristic two and (8). Thus $s-s'$ itself is zero modulo $2B$, since all the higher powers in $T$ already vanish. This argument does not require $B/2B$ to be a field.

Consequently $s^2\equiv(s')^2\bmod 4B$ and $Cs\equiv Cs'\bmod 4B$. The formula for $y$ gives $zw\equiv z'w'\bmod 2B$. Reducing sum and product modulo $\mathfrak p$ determines the unordered pair in the residue field. By the preceding uniqueness this proves separation. The argument also separates the diagonal pairs.

Thus $R_n$ is squarefree, and the only real roots are as described in §1. By (1) the sum of the real roots tends to a number strictly between zero and one, using the main cardioid and the exterior area theorem as in [FirstMoment §6](FirstMoment.md#6-why-summing-all-conjugates-loses-information). The finite sums are algebraic integers, so they are irrational for all sufficiently large $n$.

## 5. A comparison invisible to low power sums

Let $R_{n,0}$ be the analogous polynomial over unordered distinct pairs for $\tau=0$ in (8). The inputs now come independently from $Z_n=-kC$. They are simple, have modulus less than three and are all nonreal by §1. By §4 the projected polynomial has the same degree and real-root count as $R_n$. Every input occurs once in a conjugate pair, so the real-root sum is zero by the first two power sums of $Z_n+kC$. Also each input occurs $d-1$ times in the entire list, giving zero there as well.

For general $\tau$, let $M_j(\tau)$ denote the $j$th sum of powers of $y$ over unordered distinct pairs. For $m=d/2$ we have
$$
 \begin{aligned}
 M_j(k)-M_j(0)&=0 &&(1\le j<m),\\
 M_m(k)-M_m(0)&=km\left((2^m-d)((d-1)C-d)+d\right).                \tag{9}
 \end{aligned}
$$
In particular $M_1(k)=0$. To see the agreement, work over $\mathbb C[\tau]$. Multiplication by $y^j$ in the quotient given by (8) has polynomial trace. The quotient is free with basis $z^i w^l$, $0\le i,l<d$, by monic division with relatively prime leading monomials in graded order. Subtract the polynomial trace on the diagonal, where $Z_n(z)+kC+2\tau z=0$, and halve. This gives $M_j(\tau)$ whenever the ordered solutions are simple, in particular near zero and at $k$. The exceptional $\tau$ form a finite set, since the Jacobian is invertible in the quotient at zero and the determinant of multiplication by the Jacobian is polynomial.

As $|\tau|\to\infty$, monicity in (8) at a coordinate of largest modulus gives $|z|+|w|=O_n(|\tau|^{1/(d-1)})$. Therefore the polynomial trace has degree at most $\lfloor2j/(d-1)\rfloor$, proving constancy below $m$ and at most linear dependence at $m$.

Write $Q=Z_n+kC$ and let $x,u$ range over its roots. Put $Y(x,u)=h(x)+h(u)+7$. Differentiate (8) at zero to get $z'(0)=-(x+u)/Q'(x)$ at the ordered solution $(x,u)$. By symmetry,
$$
   M_m'(0)=-m\sum_{x,u}\frac{Y(x,u)^{m-1}(2x+C)(x+u)}{Q'(x)}
        +m\sum_x\frac{Y(x,x)^{m-1}(2x+C)2x}{Q'(x)} .
$$
For any polynomial $P$ of degree at most $d$, the sum of $P(x)/Q'(x)$ is $[X^{d-1}]P-(d/2)[X^d]P$ by partial fractions. For fixed $u$ the first numerator gives $(d-1)C+2u-d$, yielding $d((d-1)C-d-1)$ on summing in $u$. The diagonal numerator gives $2^m((d-1)C-d)$. This proves (9).

## 6. An integer resultant

Set $s=z+w$ and $v=zw=(s^2+Cs+7-y)/2$. Reduce the critical polynomial modulo $X^2-sX+v$ to $A_n X+B_n$. Start at $(A_0,B_0)=(0,0)$ and use
$$
       A_{j+1}=s A_j^2+2A_j B_j+1,\qquad
       B_{j+1}=B_j^2-v A_j^2 .
$$
Then $R_n$ is, up to normalization, the resultant in $s$ of
$$
               A_n,\qquad B_n+k(C+s).                              \tag{10}
$$
Indeed all the distinct roots of $R_n$ occur by (2). A double root $X=z$ of the quadratic in such a solution of (10) would be a fixed point of $F$ with $Z_n'(z)=0$ and $F'(z)=-1$, excluded by simplicity for $F^2$. Thus the common zero set is finite. The weights of $s,y$ are $1,2$, so the weighted degrees in (10) are at most $d-1,d$. The resultant has degree in $y$ at most $d(d-1)/2$. To see this let the actual $s$-degrees be $r,t$. The determinant takes $t$ coefficients from the first polynomial and $r$ from the second with sum of the $s$-exponents $rt$. Its weight is at most
$$
                t(d-1)+rd-rt\le d(d-1).
$$
This proves the resultant assertion. The [test script](check_real_cycle.py) clears denominators before elimination. At $n=4,5,6$ it gives degrees $28,120,496$ with respectively $4,8,16$ simple real roots, using only integer operations. It also checks the comparison polynomials and the first different coefficient predicted by (9).

The evaluation of (1) in the prescribed finite grammar remains open.
