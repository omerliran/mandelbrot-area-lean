# Two logarithms at the same dyadic frequencies

Informal proof for review, December 29, 2026. Let $\Psi(w)=w-1/2+\sum_{k\ge1} b_k w^{-k}$ be the inverse exterior map of the Mandelbrot set $M$. Write $c(s)=\Psi(1/s)$ and $dm=dA/\pi$, $a=m(M)$. Use $s$ inside the disk or radially on its boundary. Compare the logarithms
$$
 \begin{aligned}
    \mathcal L(s)&=\log\Psi'(1/s),\\
    \mathcal P(s)&=-\frac12\sum_{D=2,4,8,\ldots}
             \log\left(s^D\big(c(s^D)-c(s)\big)\right),\\
    z_k&=[s^k](\mathcal L-\mathcal P).
 \end{aligned}                                                       \tag{1}
$$
Branches vanish at zero. The second line converges locally uniformly since $s^D c(s^D)=1+O(s^D)$, and the difference does not vanish by univalence. Neither logarithm uses an angular or a radial smoothing factor.

There are absolute $\epsilon,\eta>0$ such that, for $d=2^n$, $W=\lfloor d^\epsilon\rfloor$,
$$
 \boxed{\displaystyle
       -256\sum_{|k|\le W} k|z_{3d+k}|^2
                  =a+\sum_{k>W} k|b_k|^2+O(d^{-\eta}).}               \tag{2}
$$
In particular the left side tends to $a$. The error to the **truncated** area has a power bound. The displayed tail cannot be included in that bound by [MarkedStability §1](MarkedStability.md#1-what-is-stable). Indeed a power bound on $\sum_{k>W}k|b_k|^2$ would give a power rate in the ordinary exterior area theorem by splitting at $W$ of order $t^{-1/2}$ for height $t$. The displayed widths have bounded consecutive ratios.

In each of the two logarithms the limiting expression at this frequency uses infinitely many Faber polynomials. All but two cancel in the difference. The next theorem explains the cancellation for every odd multiple, and recovers polynomial area moments. These results do not independently evaluate the one-sided term in (2).

## 1. The joint limit

For the dynamical inverse $Z_c$ of $f_c(z)=z^2+c$ and the two monic Faber systems use
$$
 \begin{aligned}
  -\log(x(Z_c(1/x)-z))&=\sum_{L\ge1}F_L^c(z)x^L/L,\\
  -\log(x(c(x)-z))&=\sum_{L\ge1}F_L^M(z)x^L/L,\\
  a_L^T(c)&=F_L^c(c)/(2L),\qquad a_L^P(c)=F_L^M(c)/(2L).
 \end{aligned}
$$
Here $c$ by itself is a parameter and $c(x)=\Psi(1/x)$. For a positive odd integer $q$ put
$$
 g_q=\sum_{r\ge0}a_{q2^r}^T,\qquad
 h_q=\sum_{r\ge0}a_{q2^r}^P,\qquad R_q=g_q-h_q .                       \tag{3}
$$
The series converge uniformly on $M$. A hat denotes a Fourier coefficient in $s$ after evaluating at $c(s)$ with angular probability $d\omega$. In particular $\widehat c(-1)=1$, $\widehat c(0)=-1/2$ and $\widehat c(k)=b_k$ for $k>0$.

Let $\mathcal B=\lambda\mathcal L+\rho\mathcal P$ and $u_q=\lambda g_q+\rho h_q$ for any fixed complex constants. Write $\mathcal B_k=[s^k]\mathcal B$. For $d=2^n$ and sufficiently small absolute $\epsilon>0$,
$$
  \sum_{|k|\le d^\epsilon}(1+|k|)
       |\mathcal B_{qd+k}-\widehat u_q(k)|^2\ll_q d^{-\epsilon}.       \tag{4}
$$
We also prove that the limiting frequencies account for all the energy at these scales. For every Hölder function $\chi$ with compact support inside $(0,\infty)$ and some $\delta>0$,
$$
   \sum_k|\mathcal B_k|^2\chi(k/d)
      =\sum_{q\ {\rm odd},\ j\in\mathbb Z}
            \chi(q2^j)\int |u_q(c(s))|^2d\omega(s)+O_\chi(d^{-\delta}).
                                                                         \tag{5}
$$
All odd indices in this note are positive. Implicit constants may depend on the linear combination.

The polynomial $R_{2m+1}$ has **exact degree $m$**, with leading coefficient
$$
        -\frac{\kappa_{m+1}}2,\qquad
      1-\sqrt{1-x}=\sum_{j\ge1}\kappa_j x^j .
$$
In particular
$$
         R_1=-1/4,\qquad R_3=-c/16-7/48.                               \tag{6}
$$
Thus the $q=1$ comparison loses the area entirely. For $q=3$ and $(\lambda,\rho)=(1,-1)$, use Cauchy–Schwarz with weight $|k|$ in the difference of the squared norms in (4). The weighted norm of the limiting coefficients is finite by the area theorem. This proves (2).

More generally let $p=\sum_q t_q R_q$ be the unique finite expansion of a complex polynomial and put $Z_{d,k}=\sum_q t_q z_{qd+k}$. Then
$$
    -\sum_{|k|\le W} k |Z_{d,k}|^2
       =\int_M |p'|^2dm+\sum_{k>W} k|\widehat p(k)|^2
                        +O_p(d^{-\epsilon/2}) .                        \tag{7}
$$
Indeed for $W\ge\deg p$, only positive indices can be missing, and
$$
        -\sum_{k\in\mathbb Z} k|\widehat p(k)|^2=\int_M |p'|^2dm         \tag{8}
$$
by Green's formula on exterior equipotentials and monotone convergence for the positive indices. Polarization gives the mixed formula.

## 2. Cancellation of the infinite Faber sums

Use $P_0(c)=c$, $P_{j+1}=P_j^2+c$ and put $D=2^r$. Exterior conjugacy gives
$$
        F_{qD}^c(z)=F_q^c(f_c^r(z)),\qquad
        P_r(c(s))=Z_{c(s)}(s^{-D}) .
$$
For the first identity the two monic polynomials have the same positive power and zero constant after composition with $Z_c$. The second holds as a germ at infinity by the parameter coordinate identity. Thus
$$
    F_{qD}^{c(s)}(c(s))=s^{-qD}
              +\sum_{\ell\ {\rm odd}} A_{q,\ell}(c(s))s^{D\ell},\qquad
    A_{q,\ell}(c)=[x^\ell] F_q^c(Z_c(1/x)).
$$
Only odd $\ell$ occur, and $\deg_c A_{q,\ell}\le(q+\ell)/2$. Indeed the coefficient of $x^j$ in $xZ_c(1/x)$ vanishes for odd $j$ and has degree at most $j/2$ otherwise, by
$$
            (xZ_c(1/x))^2=x^2Z_c(1/x^2)-cx^2.
$$
In the Faber logarithm this gives weighted degree at most $q$ with $z$ of weight one and $c$ of weight two. Substituting back proves the bound on $A_{q,\ell}$. All orders tend to infinity in the Laurent series substitutions.

Now $F_{qD}^M(c(s))=s^{-qD}+O(s)$. Thus $F_{qD}^c(c)-F_{qD}^M(c)$ is a polynomial of degree at most $(q+1)/2-D$, the maximum of $(q+\ell)/2-D\ell$. Every $D>(q+1)/2$ disappears. For $q=2m+1$ only $D=\ell=1$ can contribute to degree $m$. By Grunsky symmetry,
$$
              A_{q,1}=q[x^q] Z_c(1/x).
$$
Compare the coefficient of $x^q y$ in the two expansions of $\log((Z_c(1/x)-Z_c(1/y))/(1/x-1/y))$. The top degree part of $xZ_c(1/x)$ is $\sqrt{1-cx^2}$ by the square-root recursion. This proves the leading coefficient assertion. For $q=3$ the nonzero differences are
$$
  F_3^c(c)-F_3^M(c)=-3c/8-11/16,\qquad
  F_6^c(c)-F_6^M(c)=-3/8 ,
$$
by expanding $F_3^c(z)=z^3+3cz/2$ and $c(s)=s^{-1}-1/2+s/8-s^2/4+O(s^3)$. Together they give (6).

## 3. A uniform collision bound for the parameter logarithms

Here is a geometric estimate for (1). For any integer $D\ge2$ and $x\in\mathbb R/\mathbb Z$ put $e(x)=\exp(2\pi i x)$ and $p_x=\Psi(e(x))$ wherever the radial limit exists. Then
$$
     \Pr\{|p_x-p_{Dx}|<r\}\ \le\ C r^{1/2}\log^2(2/r)
                     \qquad(0<r<1/2).                                 \tag{9}
$$
The estimate is uniform in $D$. It uses univalence, boundedness on a collar and $\Pr\{p_x\in D(z,r)\}\le C\sqrt r$. For this last fact let $\mathfrak g$ be the exterior Green function extended by zero. The Koebe distortion theorem on a disk contained in $|w|>1$ and the growth theorem for the inverted map give
$$
   \operatorname{dist}(\Psi(w),M)\gtrsim (|w|-1)^2,\qquad 1<|w|\le2.
$$
Indeed $\zeta\mapsto 1/\Psi(1/\zeta)$ is a normalized univalent disk map and $|\Psi(w)|\ge1/4$ since $M$ contains the disk about zero of radius $1/4$. This gives $|\Psi'(w)|\gtrsim |w|-1$ and then apply Koebe quarter. Thus $\mathfrak g\le C\sqrt r$ within distance $r$ of $M$. The logarithmic potential of the landing distribution is $\mathfrak g$. This follows first on equipotentials by Jensen, with potential $\max(\mathfrak g,t)$ for $\Psi(e^t e(x))$. Passing to the weak limit gives the potential in the sense of distributions, and taking shrinking circle averages gives equality everywhere. Average the potential over a circle of radius $2r$ about $z$ and subtract its value at $z$. If the disk of radius $r$ meets $M$, the mean is $O(\sqrt r)$, while the difference is at least $\log(2)$ times the landing probability in the disk. This proves the bound.

Join each landing to a fixed outer equipotential by its external ray. Choose its height $H$ so large that all the short joining segments lie strictly inside that equipotential. Discard pairs for which either ray has length greater than $r$ below height $r^4$. The probability discarded is $O(r^2)$ by Cauchy–Schwarz, since the mean squared length up to height $h\le1$ is at most
$$
    Ch\int_{1<|w|<\exp h} |\Psi'(w)|^2dm_w\le C'h .
$$
In particular the rays under consideration land and extend continuously to their endpoints.

For any retained ray, the part within distance $r$ of $M$ can be covered by $O(\log(2/r))$ disks of radius $C r$. Below $r^4$ this follows from the length bound. On a height band $[t,2t]\cap(0,H]$, if any ray point is within $r$ of $M$, then $t|\Psi'|\le C r$ there by Koebe quarter. Distortion along the band bounds its whole length by $C_H r$. There are only $O(\log(2/r))$ bands.

Split by $h\le\|(D-1)x\|_{\mathbb R/\mathbb Z}<2h$ for dyadic $h$ down to $r$, allowing one extra band and including the upper endpoint at $1/2$. The rest has measure $O(r)$. For each band cut the circle into intervals of lengths comparable to $h/(10D)$, at most that length. Only $O(D)$ intervals can meet the band, by pulling back the two short arcs under multiplication by $D-1$. Within each interval the endpoints of any two distinct pairs alternate around the equipotential. The shifts from $x$ to $y$ and from $Dx$ to $Dy$ have the same sign and are both at most a tenth of the separation of $x$ and $Dx$.

For a retained collision join the two landings by the straight segment. The two rays and the segment give a path. Two such paths in the same interval intersect by alternation of the endpoints. This follows from the Jordan curve theorem, for instance by approximating disjoint paths by disjoint polygonal paths inside the disk after a homeomorphism, and erasing loops. Distinct external rays are disjoint before landing. Hence the segment for $y$ meets the path for $x$ or conversely. The assertion includes a common landing.

Fix $x$. If the segment for $y$ meets the path for $x$, then $p_{Dy}$ is in a union of $O(\log(2/r))$ disks of radius $C r$ by the ray covering and the length of the segments. Such $y$ have measure at most $C\sqrt r\log(2/r)/D$ in this interval since multiplication by $D$ is injective there. If the measure of retained collisions in the interval is $v$, integration over ordered pairs gives $v^2\le 2Cv\sqrt r\log(2/r)/D$. Sum over the intervals and the bands to prove (9). The proof uses no continuity of the boundary map away from the chosen rays.

## 4. Removing the earlier summands

Here $\Pi_{\ge N}$ means projection to powers of $s$ at least $N$. Write
$$
 \begin{aligned}
  Q_D^P(s)&=-\tfrac12\log\left(s^D(c(s^D)-c(s))\right) &&(D\ge2),\\
  Q_D^T(s)&=-\log\left(s^{D/2}P_j(c(s))\right) &&(D=2^{j+1}),\\
  \mathcal T(c)&=\sum_{j\ge0}\frac{1}{\prod_{i<j}2P_i(c)},\qquad
        B(s)=1/\mathcal T(c(s)).
 \end{aligned}
$$
For dyadic $D\ge2$ we have the identities of germs
$$
 \mathcal L=\log B+\sum_D Q_D^T,\qquad
 Q_D^i(s)=\sum_{L\ge1}s^{DL}a_L^i(c(s))\quad (i=T,P).                 \tag{10}
$$
Indeed $P_j(c(s))^2=Z_{c(s)}(s^{-D})-c(s)$, giving the dynamical expansion. The parameter expansion follows from the definition. The summands have order at least $(D-1)L$. For the derivative identity differentiate
$P_n(\Psi(w))=w^{2^n}+O(w^{1-2^n})$ from §2 for $n\ge1$. Use
$$
         P_n'=\left(\prod_{i<n}2P_i\right)
                      \sum_{j=0}^n\frac1{\prod_{i<j}2P_i}
$$
and divide by $2^n w^{2^n-1}$. Passing coefficient by coefficient to the limit and taking logs gives (10).

There is an absolute $\beta>0$ such that
$$
 \|\Pi_{\ge N}\log B\|_2\ll N^{-\beta},\quad
 \|\Pi_{\ge N}Q_D^i\|_2\ll(D/N)^\beta\quad(N\ge D),\quad
 \sup_{c\in M}\sum_{L\ge N}|a_L^i(c)|^2\ll N^{-2\beta}.                \tag{11}
$$
The first inequality uses [MarkedStability §§2–3](MarkedStability.md#3-a-power-estimate-on-adjacent-circles). The exterior series $\mathcal T$ is nonzero, and at radii $r_N=e^{-1/N}$ for dyadic $N$ the bounds (6), (9) there give
$$
 |B|+1/|B|\le N^{o(1)},\qquad
 \|B(r_Ns)-B(r_{2N}s)\|_2\ll N^{-\beta_0}\quad (|s|=1)
$$
with some $\beta_0>0$. The difference of the real log moduli has norm $O(N^{-\beta_0+o(1)})$. For analytic series with zero constant the full norm equals $\sqrt2$ times that of the real part. Summing consecutive differences and using $1-r_N^k\ge1-e^{-1}$ for $k\ge N$ proves the first inequality. Passing from dyadic to arbitrary $N$ only changes constants.

For clarity we give the log truncation argument used for the other inequalities. Suppose an analytic $U$ has no zeros on the disk, $U(0)=1$, with
$$
 \Pr(|U(s)|<r)\ll r^\gamma,\qquad
 \|U(r_Ns)-U(s)\|_2^2\ll D/N,\qquad
 |U(r_Ns)|\gtrsim (D/N)^b\qquad(|s|=1,\ N\ge D)
$$
for some $\gamma,b>0$. Boundary values are radial. Truncating $\log|U|$ from below at $\log\tau$ costs $O(\tau^{\gamma/2})$ in boundary norm by integrating the exponential tail and costs at most
$$
      C\log(2N/D)(\tau^{\gamma/2}+(D/N)^{1/2}/\tau)
$$
on the inner circle. Indeed a value below $\tau$ requires a boundary value below $2\tau$ or a discrepancy exceeding $\tau$. The truncated logarithm is $1/\tau$-Lipschitz. Choosing $\tau=(D/N)^{1/4}$ and taking real parts as above gives $\|\Pi_{\ge N}\log U\|_2\ll (D/N)^\beta$ for some $\beta>0$. We can instead assume a uniform small-value probability bound at both radii, omitting the pointwise lower bound.

Apply this as follows.

* For $Q_D^P$ take $U=s^D(c(s^D)-c(s))$. Bound the boundary probability by (9). The difference estimate follows by Parseval since $\sum k|U_k|^2\ll D$ by the area theorem for $\Psi$. The radial lower bound follows from $|\mathfrak g(c((r_Ns)^D))-\mathfrak g(c(r_Ns))|=(D-1)/N$ and a Hölder estimate. More explicitly on this bounded collar $\mathfrak g(z)\ll\sqrt{\operatorname{dist}(z,M)}$ from §3 and $|\nabla\mathfrak g(z)|\ll\operatorname{dist}(z,M)^{-1/2}$ outside $M$ by the harmonic gradient bound. These give the exponent $1/2$ by separating distances to $M$ below and above twice the separation of the points.
* For $Q_D^T$ take $U=s^{D/2}P_j(c(s))$. The boundary and inner small-value bounds follow from [MarkedStability (10)](MarkedStability.md#individual-orbit-points-seldom-approach-zero) and Fatou, since $r_N^{D/2}$ is bounded below. The radial estimate again uses $\sum k|U_k|^2\ll D$. Indeed $P_j(c(s))$ has only its leading negative power, its boundary values are bounded by two, and (8) bounds its positive energy by $D/2$.
* For the last bound in (11), use $D=1$ in the log estimate with $U=x(Y(1/x)-c)$, where $Y=\Psi$ or $Z_c$. The capacity is one and the omitted set contains $c$. In either case $x/U$ is normalized and univalent, so $|U|\ge(1-|x|)^2$. The radial difference follows from the area theorem. The small-value probability is $O(\sqrt r)$ by the same potential argument as §3. For the dynamical map one needs uniform constants even if zero is on the boundary. At each exterior point choose an omitted $p$ at least $1/4$ away from that point, possible since $0$ and a fixed point of modulus at least $1/2$ lie in $K_c$ (the two fixed points have sum one). Apply disk distortion to $1/(Z_c(1/x)-p)$ to get the derivative lower bound of §3 at that point. This gives the claimed uniformity.

## 5. Simultaneous frequency windows

The last bound of (11) gives uniform convergence in (3) and, for either family of amplitudes $u_q$,
$$
        \sup_{c\in M}\sum_{q\ge Q}|u_q(c)|^2\ll Q^{-2\beta}.             \tag{12}
$$
Indeed use the triangle inequality in $\ell^2_q$ and sum the geometric bounds for the indices $q2^r$. Also for $a_L=\lambda a_L^T+\rho a_L^P$,
$$
            \sum_{k\in\mathbb Z}|k|\,|\widehat a_L(k)|^2\ll L.          \tag{13}
$$
The negative powers stop at $-L$. Their total energy is at most $L\|a_L\|_\infty^2$, bounded by (11) with $N=1$, and (8) bounds the positive part by the negative one.

Fix $I=[A,B_0]\Subset(0,\infty)$ and restrict the coefficients in (10) to $k/d\in I$, $d=2^n$. Set $H=\lfloor n/8\rfloor$ and $J=\lfloor d 2^{-H}/4\rfloor$. All errors in the following approximation are in $\ell^2$ over this interval. Constants can depend on $I$.

Discard $\log B$ and all $D<d2^{-H}$ at total cost $O(2^{-\beta H})$ by (11). Write $D=d2^{-h}$ for the remaining dyadic indices, $h\le H$. The term $s^{DL}a_L(c(s))$ has order at least $(D-1)L\ge DL/2$, so we may keep just $L\le2B_0\,2^h$. This bounds $h$ below by a fixed constant. Truncate each $\widehat a_L$ to $|k|\le J$. By (13) the error costs at most
$$
          C J^{-1/2}\sum_{h\le H}\sum_{1\le L\le2B_0 2^h}\sqrt L
                \ll d^{-1/2}2^{2H}\ll d^{-1/4}.                         \tag{14}
$$
The different centers $DL$ are multiples of $d2^{-H}$, so their windows are disjoint. Centers below $Ad/2$ have no effect for large $n$.

Put $L=q2^r$ and $u=r-h$. At a given center $d q2^u$ the included indices run from $r=0$ to $r=H+u$. Restore the remaining terms of (3), still keeping only offsets $|k|\le J$. Summed in squared norm over the centers, this costs $O(2^{-2\beta H})$. In fact Cauchy–Schwarz gives the pointwise bound for the sum of squared remainders before the offset truncation,
$$
 C\sum_{\substack{q\ {\rm odd},\,u\ge-H\\ A/2\le q2^u\le2B_0}}
    \sum_{r>H+u} 2^{\beta(r-H-u)} |a_{q2^r}(c)|^2 .
$$
Here $q2^r\asymp_I 2^H2^{r-H-u}$, and a given $q2^r$ occurs only a bounded number of times. Apply (11) in geometric blocks, then integrate. Truncation cannot increase the cost.

Consequently for some $\sigma>0$,
$$
 \sum_{k/d\in I}\left|
   \mathcal B_k-
    \sum_{\substack{q\ {\rm odd},\,u\ge-H\\ A/2\le q2^u\le2B_0}}
       \mathbf1_{\{|k-dq2^u|\le J\}}\,
            \widehat u_q(k-dq2^u)\right|^2
                 =O(d^{-\sigma}).                                    \tag{15}
$$
Choose $I$ containing $q$ in its interior and $0<\epsilon<\min(\sigma/2,1/2)$. The weight on $|k-dq|\le d^\epsilon$ costs at most $1+d^\epsilon$ and only the center $dq$ occurs there. This proves (4).

For (5) take $I$ containing the support of $\chi$ in its interior. The sum of the squared norms of the terms in (15) is bounded by (12) since the windows are disjoint. The error in the quadratic form costs $O(d^{-\sigma/2})$. Replacing $\chi(k/d)$ by $\chi(q2^u)$ costs $O((J/d)^\nu)$ for Hölder exponent $\nu>0$. The total cost in squared norm of the missing offsets $|k|>J$ is $O(d^{-1/2}+2^{-2\beta H})$ by (14) applied to the omitted part followed by the same restoration estimate. Centers with $u<-H$ cost $O(2^{-2\beta H})$ by (12). This proves (5).

## 6. Comparison with other areas

For the unit disk substitute $\Psi(w)=w$. Here $\mathcal L=0$ and $\mathcal P=-\tfrac12\sum_D\log(1-s^{D-1})$. Around $3d$ the negative offsets of $\mathcal P$ include $-3,-6,-12,\ldots$ with respective limiting coefficients $1/6,1/12,1/24,\ldots$. Indeed at offset $-k$ the index $3d-k$ is a multiple of $d/2^r-1$ with quotient $3\cdot 2^r$ when $k=3\cdot2^r$. Positive offsets vanish in the limit by the parameter calculation in (4). Thus the cancellation in (6) uses the critical recurrence.

In fact the disk test in the left side of (2) gives $256\sum_{r\ge0}3\cdot2^r/(6\cdot2^r)^2=128/3$, while its normalized area is one. The single parameter logarithm suffices for this test, and its analogue of (4) follows from §§3–5 with the same estimates for the disk.

### A restriction on combinations of the windows

Suppose a finite matrix $(A_{qp})$ makes
$$
        \sum_{q,p} A_{qp}R'_q(z)\overline{R'_p(z)}=b
$$
constant on an open subset. Then the associated combination of limiting coefficients satisfies, for **each** $k\ne0$,
$$
        \sum_{q,p} A_{qp}\widehat R_q(k)\overline{\widehat R_p(k)}
                        =b|\widehat c(k)|^2.                            \tag{16}
$$
Indeed polynomial identity in the real and imaginary parts gives the polarized identity with $z,\bar w$ independent. Integrate once in each variable. The unused terms are functions of one variable only, so taking $z=c(s),w=c(t)$ and the Fourier coefficient at $(k,-k)$ leaves just (16). Thus constant-density cancellation cannot remove even a single nonzero index of the original tail without also losing the area.

Moreover for any nonconstant polynomial $p$ of degree $m$, the tail in (7) is at least $c_p(\log W)^{-5m}$ for large $W$. Put $U_t=\{0<\mathfrak g\le t\}$ and $h=m(U_t)$, using $m(\cdot)$ for normalized area. By [MarkedStability (2)](MarkedStability.md#1-what-is-stable), $h\gtrsim(\log(1/t))^{-5}$. Remove disks about the roots of $p'$ of radius $\sqrt{h/(2m)}$. On what remains, of measure at least $h/2$, factorization gives $|p'|^2\gtrsim_p h^{m-1}$. By the Green calculation at two heights
$$
   h^m\lesssim_p\int_{U_t}|p'|^2dm
       =\sum_{k<0}|k|(e^{2|k|t}-1)|\widehat p(k)|^2
             +\sum_{k>0} k(1-e^{-2kt})|\widehat p(k)|^2 .
$$
At $t=W^{-2}$ the first sum is $O_p(t)$ and the second through $W$ is $O_p(1/W)$ by (8). The rest is bounded by the tail in (7), as asserted.

### What if the derivative frequencies are all fixed?

For real $|\tau|<1/32$ compose the exterior map with $F_\tau(z)=z+\tau/z$. It is injective for $|z|\ge1/4$ since the divided difference is $1-\tau/(zv)$. Use tildes for quantities belonging to this new exterior. The logarithmic derivative changes by $\log(1-\tau/c(s)^2)$, which has finite Dirichlet integral by conformal change of variables. Thus **every** fixed-offset limit of $\mathcal L$ stays unchanged, even with the weights and growing windows in (4). Indeed the squared coefficient tail past $N$ is $O(1/N)$. Yet
$$
        \frac{\widetilde a_\tau+\widetilde a_{-\tau}}2
               =a-\tau^2\sum_{k\ge1}k|[s^k](1/c(s))|^2 ,
$$
a strict decrease at $\tau\ne0$ since the first coefficient is one.

The parameter logarithm detects this change. Write $\widetilde h_q$ for (3) using the new parameter Faber polynomials. For $c$ on the old boundary,
$$
        \widetilde h_q(F_\tau(c))-h_q(c)
                     =h_q(\tau/c)-h_q(0).                              \tag{17}
$$
This follows term by term by expanding $\log(1-\tau/(c\,c(s)))$ in the two Faber logarithms. Here $\tau/c$ belongs to the original main component. The argument of §§3–5 for $\mathcal P$ applies also to the perturbed set, which is bounded, has capacity one and contains a disk about zero. The last assertion follows, for instance, by mapping the exterior of the radius $1/4$ disk first.

By (3) and (6), $h_1'(0)=1$ and $h_3'(0)=1/16$. Indeed $P_r(0)=0$ and $P_r'(0)=1$ for every $r$, whereas $F_3^c(P_r(c))=P_r^3+3cP_r/2$ vanishes at least quadratically. The derivatives of the sums follow by uniform convergence near zero. Thus at $q=3$ the first variation in (17) exactly matches the one needed to preserve the rule $g_3-\widetilde h_3=-F_\tau(c)/16-7/48$ to first order. At $q=1$ the constant difference rule already fails to first order. The deformed sets are controls for the angular information and do not have the critical recurrence assumed in §2.

The [exact checks](check_log_returns.py) verify the cancellations and leading terms through $q=11$ and compare both logarithms with their coefficient expansions through order 96 by rational arithmetic. These tests do not check the limits. The new cancellation removes an infinite sum over dyadic multiples, but (16) shows that the remaining offset sum still needs a different idea for its finite evaluation.
