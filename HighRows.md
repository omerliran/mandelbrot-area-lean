# A positive range and exact zeros of reciprocal powers

Informal proof, December 27, 2026. This note proves a sign criterion, constructs nested rational curves from two groups of high coefficients and proves their area convergence in (11). Put $U(t)=t\Phi(1/t)$ and $C(s)=s\Psi(1/s)$ with the ordinary exterior parameter maps. For $N\ge m\ge1$ write
$$
       a_{N,m}=[s^N]\Psi(1/s)^{-m}
          =[s^{N-m}]C(s)^{-m}
          =\frac mN[t^{N-m}]U(t)^N .                              \tag{1}
$$
Here $s\,U(s/C(s))=s/C(s)$, so Lagrange inversion gives the last equality. Write $N=Dq$ with $D=2^h$ the largest power of two dividing $N$, and $q$ odd. Let $\nu(q)$ be its binary digit sum. Then
$$
 \boxed{\begin{array}{ll}
 q<2m+2D-1 :&
       a_{N,m}\ge0,\qquad a_{N,m}>0\ \Longleftrightarrow\ \nu(q)\le m,\\
 q=2m+2D-1 :& a_{N,m}>0 .
 \end{array}}                                                       \tag{2}
$$
In particular all powers are strictly positive for $q\le 2m-1$. This contains the positivity of (9) in [the Gaussian representation](Gaussian.md) when $m+k=N$ is even.

## Expansion

Write $Q_j(t)=t^{2^j}P_j(1/t)$ with $P_0(c)=c$, so $Q_0=1$, $Q_j=Q_{j-1}^2+t^{2^j-1}$. For $j\ge1$, $Q_j$ has strictly positive integral coefficients in every degree from $0$ to $2^j-1$ by induction. As a formal series $U=\lim_J Q_J^{1/2^J}$ via the escape product. Expand downward from high levels to $h+1$ using the binomial theorem at each step.

Use any finitely supported tuple $\ell_i\ge0$ at levels $h+i$ for $i\ge1$. Put
$$
     L=\sum_i\ell_i,\qquad u=q-\sum_i2^i\ell_i,\qquad
     A_i=2^{-i}\left(q-\sum_{j>i}2^j\ell_j\right).
$$
Then
$$
       \frac{N}{m}a_{N,m}=\sum_{\ell}
             [t^{Du+L-m}] Q_h(t)^u\prod_i\binom{A_i}{\ell_i}.          \tag{3}
$$
Only finitely many tuples occur, since $\sum_i(D2^i-1)\ell_i\le N-m$. For $u>0$ one has $A_i\ge\ell_i$, so every factor with positive lower index is strictly positive. The contribution is nonzero exactly when
$$
                u+L\le m\le Du+L.
$$
The least possible $u+L$ among these binary representations of $q$ is $\nu(q)$. Conversely start from the binary expansion and split a term $2^i$, $i>0$, into two of half its size repeatedly. Since $q$ is odd the number $u$ of ones is always positive. The total number of terms runs through every integer from $\nu(q)$ to $q$. Thus for $m$ in this interval one can arrange $u+L=m$. For $q\le m\le Dq$ simply take $u=q$, $L=0$. This proves the assertion for the sum of the terms with $u>0$.

Zero $u$ is impossible by oddness. For $u=-r<0$ one needs $L\ge m+Dr$, but $L\le(q+r)/2$. Hence $q\ge2m+(2D-1)r$. At the first threshold $q=2m+2D-1$ only $r=1$, $\ell_1=m+D$ are possible and the extra contribution to (3) is
$$
             \binom{m+D-1/2}{m+D}>0 .
$$
This proves (2).

## The next range and the first return of the exterior coefficients

Now allow $m$ to be any integer with $m\le N$. Put
$$
 V(s)=C(s)-sC'(s)=\Psi'(1/s),\qquad S=V/C,\qquad
 A_{N,m}=[c^m]\Phi(c)^N=[s^{N-m}]S(s)C(s)^{-m}.
$$
The last identity is the change of variable $c=C(s)/s$ in the Laurent residue. Thus $A_{N,m}=(N/m)a_{N,m}$ for $m>0$, $A_{N,0}=[s^N]S$, and $A_{N,-1}=-N b_N$ for the ordinary exterior coefficient $b_N$. Write $A^+_{N,m}$ for the sum of terms in (3) with $u>0$, now zero for all $m\le0$. Set
$$
     L=(q+1)/2,\quad j=L-D-m,\quad \kappa_L=\frac{p_L}{2L-1},
                     \qquad p_L=4^{-L}\binom{2L}{L}.
$$
The following identity on $0\le j<2D-1$ extends the [Lean reconstruction](AtOne.md#recovering-high-indices-from-lower-degrees) at $m=0,-1$. Use the dynamical inverse Böttcher map $Z_c(w)=w+O(1/w)$ and the functions
$$
 \begin{aligned}
 B(t,s)&=\sqrt{st}\,Z_{\Psi(1/s)}(1/\sqrt{st})
       =\sqrt{1-t}\ G(s,t),\\
 G(s,t)^2&=\frac{st}{1-t}
                 \left(Z_{\Psi(1/s)}(1/(st))-\Psi(1/s)\right).
 \end{aligned}                                                       \tag{4}
$$
All square roots of units are one at the origin. The square of $B$ comes from the dynamical recursion. For $j>0$ the polynomial $[s^j]G(s,t)$ has degree exactly $2j-1$, no constant and leading coefficient $\kappa_j/2$. This is [the polynomial identity for the layers](AtOne.md#a-finite-calculation-at-each-positive-taylor-degree) with $G=\sum s^iR_i$. To see it directly, use
$$
             (1-t)G(s,t)^2=B(st^2,s)-t C(s).
$$
At each degree $j>0$ the right side vanishes at $t=1$ by $B(s,s)=C(s)$ and has degree at most $2j$ with leading coefficient $-\kappa_j$ since $B(t,0)=\sqrt{1-t}$. Divide by $1-t$ and induct.

Then
$$
 \boxed{\displaystyle
  A_{N,m}-A^+_{N,m}
     = -q\,[s^j t^L]\ S(s)C(s)^{-m}\sqrt{1-t}\,G(s,t).}                \tag{5}
$$
Indeed let $\phi_c$ denote the dynamical coordinate inverse to $Z_c$. Expand $\phi_c(z)^q$ in $z$ and substitute $z=P_h(c)$ to get $\Phi(c)^{Dq}$. Expanding the nested iterates gives precisely the powers $z^u$ in (3) with coefficient $\sum_{\ell:u\text{ fixed}}c^{\sum_i\ell_i}\prod_i\binom{A_i}{\ell_i}$. The negative exponent $u=-r$ requires $q\ge 2m+(2D-1)r$, so on this range only $r=1$ can enter. Integration by parts in a Laurent residue gives
$$
     [z^{-1}]\phi_c(z)^q=-q[w^{-q}]Z_c(w).
$$
Set $c=\Psi(1/s)$. The last coefficient is $s^{-L}[t^L] B(t,s)$. The remaining factor $1/P_h(c)$ equals $s^D(1+O(s^{2D-1}))$, since $P_h(c)=Z_c(s^{-D})$. Changing the Laurent residue to $s$ gives (5). For $j<0$ there is no negative contribution at all.

## Rational dependence on the index within a fixed offset

Let $a_0=\max(0,2j-1)$ and $f_{j,k}=[s^j t^k]S C^{-m}G$. For $L>a_0$ we obtain
$$
 \frac{A_{N,m}-A^+_{N,m}}{p_L}
    =R_{m,j}(L):=\sum_{k=0}^{a_0} f_{j,k}
                   \prod_{i=0}^{k-1}\frac{2(L-i)}{2(L-i)-3}.          \tag{6}
$$
This uses $\kappa_{L-k}/\kappa_L$ in the binomial series. For $j\ge1$ the term $k=a_0$ has a genuine pole at $L=a_0+1/2$ by the leading coefficient in (4). No other term has this pole. Thus $R_{m,j}$ is nonzero as a rational function even when its value at infinity is zero. It has at most $a_0$ zeros. For $j=0$ it equals one. Consequently for every fixed integer $m$ and every fixed $j\ge0$ the negative contribution is eventually nonzero and of constant sign along $L=D+m+j$.

For fixed $m\ge1,j\ge0$ the positive part is eventually zero if $1+\nu(2m+2j-1)>m$. Otherwise it has a strictly positive limit. Indeed the unsplit binary expansion of $q=2D+2m+2j-1$ gives one admissible term with all binomial factors at least one, and a positive integral coefficient from $P_h$. Every contributing representation of $q$ has at most $m$ terms, so arises from the binary expansion by at most $m$ splits. Eventually the high digits from $2D$ are separated from the bounded low digits in all these finitely many patterns, and separate high indices translate by one each time $h$ increments. Every high binomial upper entry is then a fixed number plus a constant times $1/D$, while the low entries are fixed. Taylor coefficients of $P_h(c)$ through degree $m$ stabilize by the recurrence, proving the limit assertion. Hence $A_{N,m}$ itself is eventually nonzero with stable sign at every fixed offset. This also holds for $m\le0$ by (6).

For each fixed $m$, nonvanishing holds **simultaneously** through $0\le j\le c\log D/\log\log D$ for large $D$, with sufficiently small $c>0$. Here is a height argument. The $f_{j,k}$ have absolute value at most $\exp(O_m(j+1))$ by analyticity at the origin. Their denominators divide $2^{O_m(j+1)}$. Indeed $C_i=[s^i]C$ satisfies $4^i C_i\in\mathbb Z$ by the formal identity $C(s)=B(s,s)$ or by inversion of $t/U(t)$. For the latter, each factor $(1+t^{2^r-1}Q_{r-1}^{-2})^{1/2^r}$ in $U$ becomes integral after $t\mapsto4t$, because $r+1\le2(2^r-1)$. Reversion of a series tangent to the identity preserves integrality. In the recursion for $[s^i]G$ after division by $1-t$ a new factor two suffices at each product node. More explicitly $2^{4i-1}[s^i]G$ is integral for $i\ge1$ by induction, since $2^{2k}[t^k]\sqrt{1-t}$ is integral and the term with $k\ge1$ in $B(st^2,s)$ uses parameter degree $i-k$. This proves the claimed denominator bound.

Multiply (6) by the common product of its odd linear denominators and the power of two just found. The result is a nonzero integral polynomial in $L$ whose coefficients are bounded by $\exp(O_m((j+1)\log(j+2)))$. Its roots are bounded by one plus this bound. Thus it does not vanish at $L=D+m+j$ in the specified range. There $R_{m,j}(L)$ also has absolute value $\le\exp(O_m(j+1))$ by the product formula, so $p_L R_{m,j}(L)=o(1)$. Whenever $A^+_{N,m}\ne0$ the unsplit pattern as above gives $A^+_{N,m}\ge1$ for such large $D$. This proves the uniform conclusion.

## Recovering the area at high indices

We use just the two high rows $m=0,-1$, the logarithmic and ordinary rows. In these rows $A^+_{N,m}=0$. Use powers $D\ge2$ tending to infinity of two and form two polynomials
$$
 Y_{D,m}(s)=\sum_{j=0}^{2D-2}
       \frac{A_{Dq,m}}{q\,\kappa_{D+m}}s^j,\qquad
                 q=2(D+m+j)-1,\qquad m\in\{0,-1\}.                    \tag{7}
$$
Both constant terms are one. Write
$$
        R_D=Y_{D,-1}/Y_{D,0},\quad
        r_D=\kappa_{D-1}/\kappa_D=\frac{2D}{2D-3},\quad
        E(s)=G(s,1)=\sqrt{Z_{\Psi(1/s)}'(1/s)} .
$$
The prime on $Z_c$ is in the dynamical variable. This $E$ is the [formal square root](AtOne.md#the-square-root-at-the-endpoint) related by $E^2\prod_{i\ge0}s^{2^i}P_i(\Psi(1/s))=1$ to the orbit. Indeed $E^2$ has the stated derivative by (4), and differentiation along the dynamical orbit proves the product.

For $\eta=1-|s|$ and $D\eta\ge K\log D$ with a sufficiently large absolute $K$, uniformly
$$
 \begin{aligned}
  Y_{D,m}(s)&=S(s)C(s)^{-m}E(s)
                 \left(1+O\left(\frac{\log(2/\eta)}{D\eta}\right)\right),\\
  R_D(s)&=C(s/r_D)+O\left(\frac{\log(2/\eta)}{D^2\eta}\,|V(s)|\right),\\
  R_D(s)-sR_D'(s)&=V(s/r_D)
                 \left(1+O\left(\frac{\log(2/\eta)}{D^2\eta^2}\right)\right).
 \end{aligned}                                                       \tag{8}
$$
In particular $Y_{D,0}$ has no zeros on this disk. Dividing the rows before estimating the derivatives cancels the principal common error. The small shift $r_D$ comes from the first moment of an explicit beta density.

### Estimates for the dynamical variable

For $0<|s|<1$ set $c=\Psi(1/s)$. The dynamical map $Z_c$ is univalent on $|w|>R=|s|^{-1/2}$, the region above the critical height, and omits zero there. Thus the second part of (4) is holomorphic and nonvanishing in $|t|<R$ with the indicated removable value at one. With the germ normalized at zero it has a holomorphic square root there. The maps are jointly holomorphic, by the exterior coordinate near infinity followed by continuation above the critical value of the Green function at zero. At $s=0$ use the convergent germs in (4), also on compact $t$-sets. This last extension follows as well by normal bounds using the normalized univalent maps below and the removable-singularity theorem.

Throughout the disk $|C|$ is bounded above and below by positive constants, by the exterior escape estimates and the disk of radius $1/4$ contained in $M$. Apply distortion to $u\mapsto u/C(u)$ and $u\mapsto R/Z_c(R/u)$, both normalized and univalent on the unit disk. Their derivatives at $s$ and $Rs$ are $V(s)/C(s)^2$ and $E(s)^2/C(s)^2$, respectively. Hence
$$
 |V|+1/|V|+|E|+1/|E|\lesssim\eta^{-3},\quad
 |V'/V|+|C'/C|\lesssim 1/\eta,\qquad
 |E'/E|\lesssim \log(2/\eta)/\eta.
$$
For $C'/C$ use boundedness and Cauchy, for $V'/V$ the univalent derivative distortion, and for $E'/E$ the gradient estimate for the harmonic $\log|E|$ in the disk of radius $\eta/2$. Moreover $G(s,t)$ is polynomially bounded in $1/\eta$ on $|t|\le1+c_0\eta$ with an absolute small $c_0>0$. Indeed on the outer circle (4) uses $|Rs t|\le1-\eta/4$, so $|st Z_c(1/(st))|$ is bounded by the growth theorem. Near $t=1$ the divided difference in (4) gives
$$
                G(s,t)/E(s)=1+O(|t-1|/\eta).
$$
Here one may apply ordinary distortion to $Z_c$ on the disk centered at $1/s$ of radius $|s|^{-1}-R$ and then take the continuous square root.

### A single contour for the entire row

Write $U_m=S C^{-m}$, $d=D+m$, and define for $|s|<\rho<1$
$$
 H_{D,m}(s)=-\frac{1}{2\pi i\kappa_d}
        \oint_{|t|=\rho} t^{-d-1}\sqrt{1-t}\,
                    U_m(s/t)G(s/t,t)\,dt .
$$
Expanding in $s$ shows that $Y_{D,m}$ is the Taylor polynomial of $H_{D,m}$ through degree $2D-2$ by (5). For $|s|<|t|<1/|s|$ the only cut is that of $\sqrt{1-t}$, since $|s/t||t|^2<1$. Moving the contour to radius $1+c_0\eta$ gives
$$
 H_{D,m}(s)=
    \int_1^{1+c_0\eta} U_m(s/t)G(s/t,t)\,d\mu_d(t)
        +O(D^{A}e^{-cD\eta}),\qquad
 d\mu_d(t)=\frac{(t-1)^{1/2}t^{-d-1}}{\pi\kappa_d}\,dt,\quad t>1.       \tag{9}
$$
Here $A,c>0$ are absolute, and it suffices to take $D\eta\ge 1$. On the outer circle the estimates above apply since $1-|s/t|\ge\eta$. Thus $H_{D,m}$ is bounded by an absolute power of $D$ on $|s|\le1-\eta/2$ for $D\eta\ge2$. Taylor truncation on this larger disk costs an error of the same form as in (9), so we may replace $H$ there by $Y$. By increasing $K$ this error is $O(D^{-30})$, even after division by any of the products $U_m E$ or $U_m E V$ at $s$.

The beta integral gives total mass one and $\int t\,d\mu_D(t)=r_D$. Moments of $(t-1)^k$ for fixed $0\le k\le 2$ beyond the indicated interval cost $O(D^A e^{-cD\eta})$ for large $D$, by absorbing half the exponent in the tail bound. Inside the interval
$$
    \int_1^{1+c_0\eta} (t-1)^k e^{D(t-1)/4}\,d\mu_D(t)=O_k(D^{-k}),
$$
by $\log t\ge(t-1)/2$ and $\kappa_D\asymp D^{-3/2}$.

For $1\le t\le 1+c_0\eta$ put $W_s(t)=S(s/t)G(s/t,t)/(S(s)E(s))$. The distortion estimates give, taking $K$ large enough,
$$
    |W_s(t)-1|\lesssim
         \frac{\log(2/\eta)}{\eta}(t-1)\exp(D(t-1)/4) .
$$
Indeed integrate the logarithmic derivatives along $s/t$, using $O(\log(2/\eta)/\eta)\le D/4$ for the exponent, then use the divided difference. This also works with $U_m$ in place of $S$ and proves the first line of (8). For the quotient we use the same measure for both rows. Since $d\mu_{D-1}=t\,d\mu_D/r_D$, its numerator after division by $S(s)E(s)$ uses the extra factor $tC(s/t)/r_D$. The exact derivative $(tC(s/t))'=V(s/t)$ gives
$$
     tC(s/t)-r_D C(s/r_D)=(t-r_D)V(s)+
       O\left(\frac{(t-1)^2+(r_D-1)^2}{\eta}|V(s)|\right).
$$
After multiplication by $W_s$ and integration, the linear term with weight one cancels up to the negligible tail. The remaining terms give the second line of (8). Apply Cauchy on the disk centered at $s$ of radius $\eta/4$ to the error there, increasing $K$ once to have the estimate on the whole disk. Distortion gives $|V|\asymp|V(s)|$ there and $|V(s/r_D)|\asymp |V(s)|$. This proves the derivative statement in (8).

## Nested rational curves

Take $\eta_D=K h/D$ with $h=\log_2D$ and $K$ a sufficiently large integer. Put $\rho_D=1-\eta_D$ and
$$
       Z_D(s)=r_D R_D(s)/s,\qquad
       \epsilon_D=C_*\log(2/\eta_D)/(D^2\eta_D)=o(\eta_D)
$$
with sufficiently large absolute $C_*$. For all large $D$, $Z_D$ is univalent on a neighborhood of the closed disk of radius $\rho_D$, considered on the sphere. The compact regions $K_D$ omitted by the images of the open disks contain $M$, decrease strictly with $D$, and converge to $M$. More precisely, if $M_\delta$ denotes the closed Green sublevel of height $\delta$, then
$$
 \boxed{\displaystyle
 M_{\log(r_D/(\rho_D+\epsilon_D))}\subset K_D
                   \subset M_{\log(r_D/(\rho_D-\epsilon_D))}.}          \tag{10}
$$

Indeed (8) gives $|Z_D(s)-\Psi(r_D/s)|\lesssim\epsilon_D |V(s)|$ for $|s|\ge1/2$ through radius $1-\eta_D/2$, taking $K$ large. The function $f(s)=\Psi(r_D/s)$ is univalent on $|s|<r_D$ and $|f'(s)|\asymp |V(s)|$ in this annulus. The Koebe quarter theorem on a disk of radius $\eta_D/4$ about $s$ places $Z_D(s)$ in $f$'s image, with inverse displacement at most $O(\epsilon_D)$ by distortion. On $|s|\le 1/2$ the same conclusion follows in the sphere chart $1/f$: the difference from $1/Z_D$ is $O(D^{-2})$ there, and the derivative of $1/f$ is uniformly separated from zero. Hence $\beta=f^{-1}\circ Z_D$ is holomorphic through that larger disk, with $\beta(0)=0$ and $\sup|\beta(s)-s|\le\epsilon_D$. Cauchy gives $\sup|\beta'-1|=o(1)$ at radius $\rho_D$. Univalence follows by integration along segments on a slightly larger disk. By Rouché the image of the disk of radius $\rho_D$ contains the disk of radius $\rho_D-\epsilon_D$, and is contained in the disk of radius $\rho_D+\epsilon_D$. This proves (10). Both heights are asymptotic to $\eta_D$, which asymptotically halves at the next power of two.

All coefficients in $Z_D$ are rational. With $a=|M|/\pi$, the normalized areas
$$
      a_D=-\frac1{2\pi i}\oint_{|s|=\rho_D}
                    Z_D(\rho_D^2/s)Z_D'(s)\,ds
                =|K_D|/\pi\ \downarrow\ a                             \tag{11}
$$
are rational numbers computable individually by finite rational operations. The sign comes from the clockwise boundary traversal in the physical plane. All poles of the reflected factor are inside the circle, apart from the pole at infinity. The nonzero finite poles of $Z_D'$ lie outside. Thus partial fractions can separate the two groups over the rationals by polynomial division and the Euclidean algorithm, without solving for the individual roots. Read the total inner residue as the $1/s$ coefficient at infinity of the inner part.

An equivalent error statement compares (11) with the actual area of the middle equipotential at $t_D=\log(r_D/\rho_D)$. Its normalized area is
$$
       a(t_D)= e^{2t_D}-\sum_{n\ge1}n |b_n|^2 e^{-2nt_D}.
$$
Since $t a'(t)=o(1)$ as $t\downarrow0$ by summability and dominated convergence, (10) gives $a_D=a(t_D)+o(1/\log D)$. This last error concerns approximation of the moving equipotential. It gives no $1/\log D$ bound for the difference from $a$.

Each curve uses only two finite groups of indices tending to infinity. This is a recovery result for the high coefficients, which themselves encode the low coefficients via (5). The argument has no finite evaluation of (11) at the limit.
