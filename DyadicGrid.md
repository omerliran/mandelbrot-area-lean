# Consecutive roots on a dyadic grid

Informal proof, 29 December 2026. Write $e(x)=\exp(2\pi i x)$ and let $\Psi$ be the inverse parameter exterior chart. Put $m\ge2$, $D=2^m$, $w_j=e(j/D)$ and
$$
          x_j=\Psi(w_j),\qquad F(q)=\Psi(e(q)).
$$
Boundary values here are radial. **Only odd indices $j$ are needed.** At each depth these are distinct roots of one monic integer polynomial, characterized as a set by
$$
      P_0(c)=c,\quad P_{i+1}(c)=P_i(c)^2+c,\qquad
      \boxed{\quad P_m(c)+P_{m-1}(c)=0,\quad
                         \Re P_{m-1}(c)<-1/2 .\quad}                 \tag{1}
$$
Their order in the first formula below is still angular. Define
$$
        A_m=\frac1{2\pi}\sum_{j\ \mathrm{odd}\bmod D}
                     \Im(\overline{x_j}\,x_{j+2}).
$$
We prove
$$
      \boxed{\displaystyle
       \lim_{N\to\infty}\frac1N\sum_{m=N}^{2N-1}
                        \left| A_m-\frac{|M|}{\pi}\right|=0 .}       \tag{2}
$$
This uses the ordinary signed polygon, with no random angle, choice of suffix, or long angular separation. We do not claim convergence at every single depth in (2). A single-depth formula using a wider separation is given in §6. Neither formula evaluates the limit in finite terms.

## 1. The positive ray as a function of the parameter

Use the normalization $G(c)=g_c(c)$ of the parameter Green function, where $g_c$ is the dynamical one. The dynamical exterior inverse $\psi_c(e^s)$ is initially available at heights $s>G(c)/2$. For $c\notin M$,
$$
                   \psi_c(\Phi(c))=c,\qquad \Phi=\Psi^{-1}.
$$
The positive parameter ray is $(1/4,\infty)$ by real symmetry and the real escape criterion. Put
$$
       \Omega=\mathbb C\setminus[1/4,\infty),\quad
       u(c)=\sqrt{1-4c},\quad \beta(c)=(1+u(c))/2
$$
using $\Re u>0$.

For each $s>0$, $\psi_c(e^s)$ extends to a holomorphic function $Y(c,s)$ of $c\in\Omega$, with
$$
        Y(c,2s)=Y(c,s)^2+c,\qquad g_c(Y(c,s))=s .
$$
To see this, work on $V_B=\{G<B\}\cap\Omega$ for any large $B$. It is simply connected since one removes a real segment from the cusp to the Jordan boundary of the equipotential interior. Start at a height $2^k s>B$ with the ordinary inverse. Extend by successive square roots, normalized by $Y(0,h)=e^h$. At the step from $2h$ to $h$ the quantity $Y(c,2h)-c$ cannot vanish. Such a zero would have $G(c)=2h$ by the height identity, so $Y(c,2h)$ would already be the ordinary inverse there. This would give $\Phi(c)=e^{2h}$, on the excluded ray. Thus each square root exists and its height identity follows by doubling. Agreement with the ordinary inverse where $G(c)<2h$ follows by continuation from zero on the connected set $V_{\min(B,2h)}$. Uniqueness gives agreement as $B$ increases.

For $|c|\le4$ in $\Omega$ and $0<s\le1$ there are absolute $C,a>0$ with
$$
                |Y(c,s)-\beta(c)|\le C s^{a\Re u(c)} .                \tag{3}
$$
Indeed $Y$ never equals the fixed point by the height identity. For any fixed bound on $|c|$ the height bound gives a uniform upper bound on $|Y|$ by ordinary escape at infinity. Hence in the coordinate $u$ the function
$$
             \log(C/|Y(c,s)-\beta(c)|),\qquad c=(1-u^2)/4,
$$
is positive harmonic in the half disk $\Re u>0$, $|u|<10$, for $C$ large enough. At $u=1$ it is at least $\log(1/s)$, using $Y(0,s)=e^s$.
For $|u|\le5$ the lower Harnack bound costs at most a factor proportional to $1/\Re u$. For $\Re u\le1$ use the radius-one disk centered at $1+i\Im u$, and compare its center to 1 within a fixed compact subset. For $\Re u\ge1$ use compactness directly. This proves (3). Enlarging the auxiliary half disk gives local uniform convergence $Y(c,s)\to\beta(c)$ on $\Omega$ as $s\downarrow0$.

## 2. Every root on the chosen side occurs

In the coordinate $b=\beta(c)$ the parameter is $c=b-b^2$ with $\Re b>1/2$. The polynomial $P_k(b-b^2)+b$ has degree $2^{k+1}$. On $\Re b=1/2$ we have $c=1/4+(\Im b)^2$ and the real part of that polynomial is positive. At the two ends of this line its argument in the right half plane tends to zero. The argument principle on a large right half disk now gives exactly $2^k$ roots with $\Re b>1/2$, counting multiplicities. Indeed the limiting change of argument on the semicircle is $2^{k+1}\pi$.

These roots are nonzero as parameters and satisfy
$$
       P_k(c)=-\beta(c),\qquad P_{k+1}(c)=\beta(c).
$$
The roots for distinct $k$ are disjoint and all lie in $M$. For $Q_m=P_{m+1}-P_m$ we have
$$
       Q_m=c^2\prod_{k=0}^{m-1}(P_{k+1}+P_k),\qquad
       P_m-\beta=-\beta^2\prod_{k=0}^{m-1}(P_k+\beta).
$$
All nonzero roots of $Q_m$ are simple and
$$
             |Q_m'(x)|\ge\exp(-C m)\qquad(x\ne0,\ Q_m(x)=0)           \tag{4}
$$
by [CollisionRoots (2)](CollisionRoots.md#4-transversality-from-a-polynomial-on-an-outer-circle) with $n=m$, $k=1$. A center among these roots must have period dividing one and hence is zero. In particular all $D-1$ roots of $P_m-\beta$ just counted are simple since $Q_m=(P_m-\beta)(P_m+\beta-1)$.

For an alternative check of simplicity let $S_j=P_j+P_{j-1}$, $j\ge1$. At a root reduce its algebraic integer coordinates modulo any prime over two. For $j\ge2$ equality of $P_j,P_{j-1}$ after reduction implies equality of $P_{j-1},P_{j-2}$ by injectivity of squaring there. But
$$
           S_j'/2=1+P_{j-1}P_{j-1}'+P_{j-2}P_{j-2}'\equiv1
$$
at the root, since all $P_i'\equiv1$. Also $S_1=c(c+2)$. Distinct factors cannot share a nonzero root since the critical orbit becomes fixed upon reaching $P_j$ at a zero of $S_j$.

We can identify the angles without assuming a global landing theorem. For small $s>0$ each of the $D-1$ distinct roots of $P_m-\beta$ in $\Omega$ attracts one nearby solution of
$$
                          P_m(c)=Y(c,s)                              \tag{5}
$$
by local uniform convergence and Rouché. Each solution satisfies $DG(c)=s$ by its height. Thus $Y(c,s)$ agrees with the ordinary exterior inverse. Applying the dynamical Böttcher coordinate gives $\Phi(c)^D=e^s$. Conversely every point
$$
                 c_j(h)=\Psi(e^h w_j),\qquad h=s/D,\quad j\ne0,
$$
satisfies (5). The positive real ray is excluded from $\Omega$.
By counting and continuity each of these $D-1$ curves stays in one of the disjoint root neighborhoods for all sufficiently small $s>0$. Shrinking the neighborhoods proves that the curves land at distinct roots, exhausting them. For odd $j$,
$$
                     P_{m-1}(c_j(h))=-Y(c_j(h),Dh/2)
$$
by oddness of the exterior inverse. Letting $h\downarrow0$ gives precisely $P_{m-1}=-\beta$. Conversely a root of $P_m+P_{m-1}$ with the real-part condition in (1) has $-P_{m-1}$ fixed with real part greater than $1/2$, hence equals $\beta$ there. The count $2^{m-1}$ proves (1). The positive ray lands at $1/4$ separately.

## 3. A barrier near the cusp

For $c$ outside $M$ set $R=|c-1/4|$. We will use the following dichotomy for $|c|\le4$:
$$
        \Re u(c)\ge a_0 R
             \quad\text{or}\quad
        G(c)\ge a_0 \exp(-C_0/\sqrt R),                              \tag{6}
$$
with positive absolute constants. Only parameters in $\Omega$ are needed.

Write $c-1/4=A+ib$. If $A\le R/2$ then $\Re u=\sqrt{2(R-A)}\ge\sqrt R$. Otherwise put $A=a^2>0$. If $|b|\ge\epsilon a^3$ with a fixed small $\epsilon>0$, then $R-A=b^2/(R+A)$ gives the first alternative. It remains to prove escape at the stated speed for $|b|<\epsilon a^3$.

In the coordinate $y=z-1/2$ start at $y_0=-1/2$ and first iterate with $b=0$:
$$
       w_k=y_k^2+a^2,\qquad y_{k+1}=y_k+w_k,\qquad
       w_{k+1}=w_k(1+2y_k+w_k).
$$
The first $k$ with $y_k\ge8$ is at most $C/a$. In $[-a,a]$ there are at most $1+2/a$ steps. In either band $2^j a\le |y|\le2^{j+1}a$ there are at most $1+1/(2^j a)$ steps on each side of zero, by monotonicity and the minimum increment. Sum up to the fixed target, using $a$ bounded above. The value and $w_k$ at the first crossing are absolutely bounded.

For the perturbed orbit $\tilde y_k$ with the extra term $ib$ set $e_k=|\tilde y_k-y_k|/w_k$. As long as $e_k\le1$,
$$
             e_{k+1}\le e_k\frac{1+2y_k+e_k w_k}{1+2y_k+w_k}
                                  +\frac{|b|}{w_{k+1}}
                        \le e_k+|b|/a^2 .
$$
Here $1+2y_k\ge0$. With $\epsilon$ small, induction gives $e_k\le C\epsilon$ up to the crossing and absolute error at the crossing less than one. Hence the perturbed orbit has reached modulus greater than seven, where the dynamical Green function is bounded below by a positive constant uniformly for $|c|\le4$. Doubling of height gives the second alternative in (6).

Every nonzero root $x$ of $Q_m$ satisfies
$$
                        |x-1/4|\ge c_1/m^2 .                          \tag{7}
$$
At $1/4$ the deficits $t_k=1/2-P_k(1/4)$ satisfy $t_{k+1}=t_k-t_k^2$, $t_0=1/4$. Hence $1/t_{k+1}\le1/t_k+2$. If $\delta=c-1/4$ has $|\delta|\le c_1/m^2$, induction gives
$$
                   |P_k(c)-P_k(1/4)|\le2(k+1)|\delta|
                         \quad(0\le k\le m)
$$
for $c_1$ small enough. Indeed the preceding error $E$ gives next error at most $E+E^2+|\delta|$, with $E^2\le |\delta|$. Thus $P_m(c)$ stays farther than $\sqrt{|\delta|}$ from $1/2$, while both fixed points are at exactly that distance. This proves (7).

## 4. How long a radial segment is needed?

Fix $B$ sufficiently large and put $\rho=\exp(-Bm)$. For a suitable larger constant $B'$,
$$
       |Q_m(c)|<\exp(-B'm)
       \ \Longrightarrow\
       |c|<1/16\quad\text{or}\quad |c-x|<\rho
             \ \text{for some nonzero root }x .                      \tag{8}
$$
The disks at nonzero roots can be taken disjoint with $|Q_m|\ge\exp(-B'm)$ on their perimeters. Indeed every root has bounded critical orbit, and on a disk of radius $10^{-m-2}$ there the orbit through time $m+1$ stays bounded by three, by induction on the orbit errors. Cauchy's bound for the Taylor remainder and (4) give domination by the linear term on the circle of radius $3\rho$ and every smaller circle. This gives separation by Rouché and the required lower bound on the circle of radius $\rho$.
On $|c|\le1/8$ the inequalities $|P_i|\le2|c|$, $|P_i-c|\le4|c|^2$ give $|P_i+P_{i+1}|\ge |c|$. The product in §2 therefore gives the lower bound also on $|c|=1/16$ and excludes other roots in $0<|c|\le1/8$. Every component of the bounded polynomial sublevel in (8) contains a zero by the minimum principle. This proves (8).

For a nonzero angle index write
$$
     c(v)=c_j(D^{-1}e^{-v}),\quad R(v)=|c(v)-1/4|,\qquad 0\le v<\infty .
$$
These parameters are outside $M$ and have modulus less than four. For the latter use $|\Psi(z)|\le2|z|$ from the maximum principle at the bounded boundary, or apply it first on equipotentials decreasing to $M$. There is an absolute $A$ so large that
$$
         v R(v)\ge A m
              \quad\Longrightarrow\quad
         |Q_m(c(v))|<e^{-B'm}.                                       \tag{9}
$$
Indeed $G(c(v))=D^{-1}e^{-v}$ excludes the second alternative in (6), since $R$ is bounded and $v\ge Am/R$. Then (3) gives
$$
           |P_m(c(v))-\beta(c(v))|\le C\exp(-a a_0 vR(v))
$$
by (5). The other factor of $Q_m$ is bounded. This proves (9).

Let $v_*$ be the first time $vR(v)=2Am$. It exists since the ray lands off the cusp. By (8)–(9) the point is within $\rho$ of some nonzero root, as $|c|<1/16$ is in $M$. It stays in that disk for all later times. Up to a first exit, (7) and the choice of $B$ give $R(v)\ge3R(v_*)/4$, so (9) contradicts the perimeter lower bound at the exit.
Consequently this is the disk of $x_j$. In particular $|c(v_*)-x_j|\le\rho$. For any fixed $1<p<2$,
$$
          \int_0^{v_*} R(v)^p\,dv
           \le \int_0^\infty \min(5,2Am/v)^p\,dv\le C_p m .           \tag{10}
$$
This weighted estimate is useful even when $v_*$ itself is much larger than $m$.

## 5. A summable sampling error on the odd grids

We prove
$$
      \boxed{\displaystyle
        \sum_{m\ge2}\frac1m
          \sum_{j\ \mathrm{odd}\bmod 2^m}
             |x_j-\Psi(e^{1/D}w_j)|^2 <\infty .}                     \tag{11}
$$
Use Cauchy–Schwarz between (10) and the reciprocal weight. For $h=e^{-v}/D$ this gives
$$
   |x_j-\Psi(e^{1/D}w_j)|^2
      \le 2\rho^2+C_p m
          \int_0^{1/D} h\,
             \frac{|e^h w_j\Psi'(e^h w_j)|^2}
                  {|\Psi(e^h w_j)-1/4|^p}\,dh .                      \tag{12}
$$
In log coordinates $z=\exp(s+i\theta)$, $s>0$, set
$$
              J(s,\theta)=\frac{|z\Psi'(z)|^2}{|\Psi(z)-1/4|^p}.
$$
The function is locally a squared holomorphic modulus since the denominator has no zero. Apply the submean inequality on the disk of radius $h/8$ about $(h,2\pi j/D)$. In the integral in (12) the resulting area integral has weight at most $C\,dh/h$. Any point $(s,\theta)$ in such a disk satisfies $8s/9\le h\le8s/7$ and angular distance less than $s/7$ from its center line. Thus the integrated weight from any one index is bounded. There is at most one contributing odd dyadic index across **all** depths. Indeed $D\le9/(8s)$, so any two distinct dyadic angles of the allowed depths are separated in radians by at least $16\pi s/9$, and odd indices never repeat.

Summing the integrals costs at most
$$
      C\int_0^{1/2}\!\int_0^{2\pi} J(s,\theta)\,d\theta\,ds
           \le C\int_{|y|\le4}|y-1/4|^{-p}\,dA(y)<\infty
$$
by univalence and change of variables. Since $\sum_m D\rho^2<\infty$, this proves (11).

## 6. Consecutive polygons and a single-depth sum

Let $L=D/2$, $I_j$ the cell in turns of length $1/L$ centered at the odd angle $j/D$, and $b_j$ the mean of $F$ there. Put $B_m$ equal to $b_j$ on that cell. Write $a_k$ for the Fourier coefficients of $F$ in the convention $F(q)=\sum_k a_k e(kq)$. We have $\sum |k||a_k|^2<\infty$ by the exterior area theorem.

For odd $j$ let $y_j=\Psi(e^{1/D}w_j)$ and let $Y_m$ be its step interpolant on $I_j$. We use
$$
        \sum_m L\left(\|F-Y_m\|_2^2+
                      \|F(\cdot+1/L)-F\|_2^2\right)<\infty .           \tag{13}
$$
For the shift this follows by Parseval and $\sum_m L\min(1,k^2/L^2)\le C|k|$. For $Y_m$ first replace $F$ by the smooth angular function $\Psi(e^{1/D}e(q))$, at the same summable cost since its multipliers are $e^{k/D}$ for $k\le1$. To pass to the step values use Cauchy–Schwarz on the derivative on each cell. The total cost after weighting by $L$ is bounded by $C\sum_{m,k} k^2 e^{2k/D}|a_k|^2/L$, again finite by geometric summation on either side of $D=|k|$ and exponential decay for $D<|k|$, $k<0$.

In particular $\sum_m L\|F-B_m\|_2^2<\infty$ by optimality of the cell means. Combining (11), (13), projection onto the cells, and the commutation of this projection with translation by $1/L$ gives
$$
        \sum_m\frac{E_m}{m}+\sum_m H_m<\infty,\quad
         E_m=\sum_{j\ \mathrm{odd}}|x_j-b_j|^2,\quad
         H_m=\sum_{j\ \mathrm{odd}}|b_{j+2}-b_j|^2 .                 \tag{14}
$$
Thus the mean of $E_m$ over $N\le m<2N$ tends to zero, since it is bounded by twice a tail in (14).

For $K\ge2$ use
$$
        \mathcal A_K(f)=\frac{K}{2\pi}\Im\int_0^1
                        \overline{f(q)}f(q+1/K)\,dq .
$$
Parseval and dominated convergence give
$$
        \lim_{K\to\infty}\mathcal A_K(F)
               =\sum k|a_k|^2=\frac{|M|}{\pi} .
$$
By orthogonality $|\mathcal A_L(B_m)-\mathcal A_L(F)|\le L\|F-B_m\|_2^2/(2\pi)$, which tends to zero. Expanding the signed products and shifting the index in one cross term gives
$$
        2\pi |A_m-\mathcal A_L(B_m)|
                      \le E_m+2\sqrt{E_m H_m}.
$$
In fact the two cross terms together involve $b_{j+2}-b_{j-2}$. Equation (14) and Cauchy–Schwarz prove (2).

For a single depth, let $K=K_m$ divide $L$, $K\to\infty$, $Km/D=O(1)$. Then
$$
       \boxed{\displaystyle
          \frac{|M|}{\pi}=\lim_{m\to\infty}
           \frac{K}{2\pi L}\sum_{j\ \mathrm{odd}\bmod D}
                         \Im(\overline{x_j}x_{j+D/K}).}              \tag{15}
$$
Indeed, replacing the $b_j$ by $x_j$ gives a quadratic error $O(KE_m/L)$ and a combined linear error $O(\sqrt{KE_m/L})$ since $\|F(\cdot+1/K)-F\|_2^2\le C/K$. Use $E_m=o(m)$ from (14) and the same orthogonality bound at separation $1/K$. With $K=2^{\lfloor m/2\rfloor}$ this compares the displayed value to $\mathcal A_K(F)$ with error $O(\sqrt m\,D^{-1/4})$. The error from $\mathcal A_K(F)$ to the area itself is separate.
