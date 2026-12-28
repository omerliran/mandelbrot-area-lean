# Recovering velocities from pairs of shifted roots

Informal argument, 27 December 2026. Put $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, $e(t)=\exp(2\pi i t)$ and $a=|M|/\pi$. I use just one of the two root lists in the [shifted difference](ReproducingTip.md), namely
$$
                            P_m(c)=-D^2 .
$$
For an angle $\theta$, take $x_m(\theta)$ at the nearest mesh angle $(j+1/2)/D$ in the cyclic exterior order. Equivalently use the root near the specified mesh point in exterior coordinates, as detailed below.

Let $U$ be an attracting component of period $p$, let $g_U$ be its inverse multiplier map, and take a reduced internal turn $t=k/q$, $0<k<q$. Write $\zeta=e(t)$ and $b=g_U(\zeta)$. Use the two external angles $\theta^-<\theta^+$ of the satellite at this turn. I obtain, uniformly for $m\ge C(pq)^3$,
$$
 \boxed{\displaystyle
 x_m(\theta^\pm)=b\ \pm\ \frac{2\pi i p}{m q}\,\zeta g'_U(\zeta)
       \left(1+O\left(\sqrt{\frac{(pq)^3}{m}}\right)\right).}        \tag{1}
$$
The proof uses the angular order, two tangent disks and an area estimate in a strip. In particular it does not need a uniform parabolic transit theorem as the period grows.

A consequence is a comparison of three ways of summing **the same pairs**. Take their scaled differences, sample at internal turns and apply a finite Fourier transform as in §1. Use the sum of squared moduli of the modes divided by their positive frequencies.

* Keeping the labels of the parents gives $a$.
* Adding the vectors first within each period gives exactly $7/16$ in the limit.
* Adding the vectors first across all periods gives exactly $11/16$ in the limit.

The two closed evaluations clarify a problem with a trace approach. Even perfect recovery of every period's vector sum leaves the whole contribution of periods three and up to be determined. This does not rule out a finite evaluation by other means.

## 1. The finite sums

Set
$$
 d_m(U,t)=\frac{m q}{4\pi i p}\big(x_m(\theta^+)-x_m(\theta^-)\big),
 \qquad d(U,t)=\zeta g'_U(\zeta).
$$
Use $Q\ge 2$ turns $t_l=(l+1/2)/Q$, $0\le l<Q$, reducing each fraction to obtain its own $q$. For $1\le j\le Q$ take
$$
 V_{U,j}=\frac1Q\sum_{l=0}^{Q-1}e(-jt_l)d_m(U,t_l),\qquad
 \|V\|_*^2=\sum_{j=1}^Q |V_j|^2/j .
$$
Use only parents of period at most $P$. For example let $P=Q\to\infty$ and $m=4^P$. Then
$$
 \boxed{\begin{aligned}
 \sum_U\|V_U\|_*^2 &\longrightarrow a,\\
 \sum_{p=1}^P\left\|\sum_{p(U)=p}V_U\right\|_*^2 &\longrightarrow 7/16,\\
 \left\|\sum_U V_U\right\|_*^2 &\longrightarrow 11/16 .
 \end{aligned}}                                                     \tag{2}
$$
For the **first** limit one can take just $m=P^7$ with $Q=P$. The number of selected roots is at most $2Q\,2^P$, a vanishing fraction of the degree in either construction. Each test uses the ordinary periodic ray labels and a finite list of roots. It needs no values or derivatives of multiplier charts as input.

### Why the answers differ

Write $s_U=|g'_U(0)|$ and $b_{U,j}=[z^j]g_U(z)$. By the [common multiplier sheets](MultiplierSheets.md) and [uniform derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together), for absolute $R>1$ and $C$
$$
 \sup_{|z|\le R}|g'_U(z)|\le C s_U,\qquad
 \sum_U s_U^2\le\sum_U\sum_{j\ge1}j|b_{U,j}|^2=a.                     \tag{3}
$$
The equality uses area change and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Compare $V_U$ with $v_U=(j b_{U,j})_{j\ge1}$, padding with zeros and extending the norm to all positive frequencies. For $m\ge C(2PQ)^3$,
$$
 \|V_U-v_U\|_*\le C s_U\left(\sqrt{(2PQ)^3/m}+R^{-Q}\right).
$$
Indeed (1) and discrete Parseval give the first error even without the factors $1/j$. The samples of $d$ give the coefficients $j b_{U,j}$ plus aliases at $j+hQ$ with signs $(-1)^h$, $h>0$. The sum of absolute values of the omitted coefficients is $O(s_U R^{-Q})$. This proves the first limit with error bounded by a constant times the displayed parenthesis plus the omitted normalized area.

There are at most $2^P$ parents since period-$p$ centers solve $P_{p-1}=0$. Let $V^0_U$ use the exact velocities $d$ on the same grid. By discrete Parseval and Cauchy–Schwarz,
$
   \sum_U \|V_U-V^0_U\|_* \le C\,2^{P/2}\sqrt{(2PQ)^3/m},
$
which tends to zero for $P=Q$, $m=4^P$. We handle the aliases separately. The first two charts are $z/2-z^2/4$ and $-1+z/4$. For every $p\ge3$,
$$
                         \sum_{p(U)=p}g'_U(z)=0.                       \tag{4}
$$
By the [exact-period partial fractions](PeriodTrace.md#2-all-the-weak-multipliers-together) the left side is the $1/c$ coefficient of the sum of $1/(\mu_C(c)-z)$ over exact period-$p$ cycles of multiplier $\mu_C$. At infinity each orbit point has modulus asymptotic to $\sqrt{|c|}$, so each summand is $O_p(|c|^{-p/2})$ for fixed $z$. This proves (4). Thus for $p\ge3$ the sum of the $V^0_U$ in that period vanishes at every grid size, including all aliases. For $p=1,2$ we have $V^0_U=v_U$ since $Q\ge2$. There is no need for $2^{P/2}R^{-Q}$ to tend to zero. The two separate norms squared are $1/4+1/8$ and $1/16$. The combined vector starts with $3/4,-1/2$ and has no further entries. This proves (2).

For each $p\ge3$ the exact signed cross term $\sum_{U\ne U',\ p(U)=p(U')=p}\langle v_U,v_{U'}\rangle_*$ is thus **minus** the normalized area of that period. Discarding it on grounds of cancellation would discard the desired answer.

## 2. Inverting at a contact

Put $A=\zeta g'_U(\zeta)$, and let $V$ be the child of $U$ at $\zeta$. The [contact law](RadialSum.md#the-original-multiplier-up-to-the-boundary) is
$$
                    g_V(1)=b,\qquad g'_V(1)=-A/q^2 .
$$
Here are details of uniformity needed for (1). On the closed unit disk one has
$$
 |g'_U(z)|\asymp s_U |1-z|^{e_U},\qquad e_U\in\{0,1\},              \tag{5}
$$
with $e_U=0$ for a satellite. Indeed $g'_U$ has no zeros in the common larger disk except possibly at $1$. At $w\ne1$ all marked solutions of $f_c^p(y)=y$ with multiplier $w$ are simple in $y$. They are therefore on finitely many analytic branches in $c$ near $g_U(w)$. At least one such branch has multiplier identically $z$ at $c=g_U(z)$ locally, by the polynomial identity for the sheet and the identity theorem. Its derivative gives $g'_U(w)\ne0$. A zero at $1$ can have order at most one by the Koebe lower bound for the derivative on the real radius. Divide the normalized derivative by $(1-z)^{e_U}$. This gives a zero-free normal family on a slightly smaller common disk by (3) and the maximum principle, with modulus one at zero. Hurwitz gives the uniform lower bound. In particular
$$
                |A|\gtrsim s_U/q,\qquad s_V\asymp |A|/q^2 .
$$

A tangent disk in $U$ at $b$ has radius at least $c_0 |A|^2/s_U$, for an absolute $c_0>0$. Indeed $g_U$ is injective on a disk of radius $h=c_1|A|/s_U$ about $\zeta$ by the second derivative bound, for small enough $c_1$. In the coordinate $(g_U-b)/A$ the image of $\zeta(1-h/3+(h/3)\mathbb D)$ contains the disk of radius $h/6$ centered at $-h/6$. On its source boundary with displacement $v=z/\zeta-1$ one has $\Re v=-3|v|^2/(2h)$. The normalized image is $v+O(c_1|v|^2/h)$, so stays outside the asserted open disk, and points just left of zero are in both. Apply the same argument to $V$ to get a disk in the opposite direction of radius at least $c_2|A|/q^2$.

Let $\Psi$ be the inverse exterior uniformization of $M$ with leading term $w$. For either choice $\theta=\theta^\pm$ the function
$$
            H(z)=\frac{A}{\Psi(e(\theta)\exp z)-b},\qquad \Re z>0,
$$
therefore satisfies
$$
          |\Re H|\lesssim q^2,\qquad |H'(z)|\lesssim q^2/\Re z.      \tag{6}
$$
The first bound follows by inversion of the two disks. The second follows from the harmonic gradient estimate. Also $|H(1)|\lesssim q^2$ by applying the strip estimate in the disk coordinate $\exp(-z)$ with $H=0$ at its origin.

We will compare $Y=\Im H$ with values along the parent boundary. A useful additional bound concerns its truncation $T$ to a real interval of length $L$ (projection to the interval). By injectivity for $|\Im z|<\pi$,
$$
              \int_{\Re z>0,\ |\Im z|<\pi}|\nabla T|^2\,dA
                         \lesssim q^2 L.                              \tag{7}
$$
Indeed we count just the area in a rectangle of the image strip. The same argument without truncation would give no finite bound.

## 3. Boundary samples at separated scales

Use $\epsilon=1$ for $\theta^+$, $\epsilon=-1$ for $\theta^-$. Let $(a_0,a_0+W)$ be the wake of $U$, with $(0,1)$ for the main component. Set $B=2^p$, so $1/(B-1)\le W\le1$. An irrational turn $u$ on its boundary has external angle
$$
              \Theta(u)=a_0+W(B-1)^2\sum_{r\ge1} B^{-r}\lfloor ru\rfloor.
$$
Here we use the [wake widths](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=13) and [landing theorem](https://arxiv.org/pdf/math/9902155#page=19) as in [TraceMatch](TraceMatch.md). The two limits at $t$ are $\theta^\pm$. The ray at $\Theta(u)$ lands at $g_U(e(u))$.

Use integers $N$ with $kN\equiv-\epsilon\bmod q$ and $N\ge C q$, and set
$$
          r_N=2\pi W(B-1)^2 B^{-N},\qquad
          u=t+\epsilon\delta,\qquad
          \frac1{qN}<\delta<\frac1{q(N-q)} .
$$
The turn interval has rational endpoints with denominators $N,N-q$ and cross determinant of absolute value one. In the angular series the first changed floor from the appropriate one-sided limit is exactly at $r=N$. Indeed the least positive distance to the next integer on the chosen side is at least $1/q$, with equality just in the selected congruence class. A distance of at least $2/q$ cannot be crossed before $N$. At a tie start with the floor on the chosen side. The later differences are at most $1+r\delta$. Therefore for $y(u)=2\pi(\Theta(u)-\theta)$,
$$
 r_N\le \epsilon y(u)\le C_3 r_N,\qquad
 Y(0^++iy(u))=-\epsilon\,\frac{qN}{2\pi}+O(q^2).                    \tag{8}
$$
The second assertion follows from (5), Taylor expansion giving $A/(g_U(e(u))-b)=1/(2\pi i\epsilon\delta)+O(q)$, and the range of $\delta$.

Take the probability measure $\nu_N$ of $y(u)$ given by linearly interpolating the **numerators and denominators separately** of those two endpoint fractions with a uniform parameter $v\in(0,1)$, then dividing. Denote the least denominator strictly between $v,v'$ by $Q(v,v')$. A rational between them of this denominator maps to one of denominator at most $NQ(v,v')$. Its jump in the angular series gives
$$
             \iint\log\frac{C_4r_N}{|y-y'|}\,d\nu_N(y)d\nu_N(y')
                          \lesssim pN                                 \tag{9}
$$
for fixed large $C_4$. Indeed the integrand is bounded by $O(1+pNQ(v,v'))$, and $Q$ is integrable. To check the latter, the probability $Q>h$ for integer $h\ge1$ is the sum of squares of gaps in the Farey sequence of order $h$. Consecutive denominators $a,b$ are coprime, have $a+b>h$, give gap $1/(ab)$ and determine the ordered neighbors. By symmetry take $b\ge a$ so $b>h/2$, with at most $a$ choices of $b$ for each $a$. This gives $O(\log(2h)/h^2)$.

## 4. From boundary samples to the radial velocity

For each $N$ use a rectangle
$$
    \mathcal B_N=\{x+iy:0<x<3r_N,\ r_N/2<\epsilon y<(C_3+2)r_N\}.
$$
These have bounded overlap by the geometric decrease of the scales. All lie in $|\Im z|<\pi$ if $C$ in the lower cutoff for $N$ is sufficiently large. Average $T$ over the disk of radius $r_N/4$ centered at $r_N(1+i\epsilon)$ and denote this average by $T_N$. Then
$$
       \left|T_N-\int T(0^++iy)\,d\nu_N(y)\right|^2
                  \lesssim pN \int_{\mathcal B_N}|\nabla T|^2\,dA .     \tag{10}
$$
For a fixed sample start at $z_0=x_0+iy$, $0<x_0<r_N/4$. Integrate the change of $T$ along the segments to the averaging disk. Changing variables along these segments bounds the average difference in modulus by
$C\int_{\mathcal B_N}|\nabla T(z)|/|z-z_0|\,dA(z)$.
In fact the interpolation fraction $s$ costs $s^{-2}$ in area and is at least $|z-z_0|/(C r_N)$. Average over $y$ and use Cauchy–Schwarz in $z$. The integral of the product of the two reciprocal distances is at most $C\log(C_4 r_N/|y-y'|)$, by splitting at twice the separation. Now apply (9) and let $x_0$ decrease to zero using the bounded truncation and (8).

Fix an admissible $N_0$, put $Y_0=-\epsilon qN_0/(2\pi)$ and set $E=|Y(r_{N_0})-Y_0|$. We claim
$$
                         E\lesssim p q^{5/2}\sqrt{N_0}.                 \tag{11}
$$
By (6), $E\lesssim p q^2 N_0$. If $E\le C_5 p q^3$ the claim already holds. Otherwise use the **same** truncation to $[Y_0-E,Y_0+E]$ on
$$
         N=N_0+jq,\qquad 0\le j\le c_3 E/(p q^3).
$$
For small absolute $c_3$ these $N$ are at most $2N_0$. By (6) each step in $N$ changes the radial value by $O(p q^3)$, and going from the radial point to anywhere in the averaging disk costs $O(q^2)$. Thus $T_N$ is within $E/4$ of $Y(r_{N_0})$. By (8) the sample values after truncation are within $E/4$ of $Y_0$, on taking $C_5$ large and $c_3$ small. Summing (10), using bounded overlap and (7), yields
$$
               \frac{E}{p q^3}\,E^2\lesssim p N_0\,q^2 E,
$$
which proves (11).

Finally $P_m(\Psi(w))=w^D+O(1)$ uniformly outside the unit disk by the [orbit estimate](OrbitSamples.md). Rouché on circles of radius $10/D^3$ about $w^D=-D^2$ gives exactly one root per circle for large $D$, as in [RotatedRoot](RotatedRoot.md). In log coordinates for the nearest mesh point we thus have
$$
   x_m(\theta)=\Psi(e(\theta)\exp z),\qquad
   \Re z=2m\log(2)/D+O(D^{-3}),\qquad |\Im z|\lesssim 1/D .
$$
Choose $N_0$ in the permitted congruence class nearest to the real solution of $r_N=\Re z$. Then $pN_0=m-\log_2 m+O(pq)$. The change in $Y$ from $r_{N_0}$ to $z$ costs $O(p q^3)$ by (6). Using (6) for the real part and (11) for the imaginary part gives
$$
            H(z)=-\frac{\epsilon i q m}{2\pi p}
                      \left(1+O\left(\sqrt{(pq)^3/m}\right)\right).
$$
Increasing the absolute threshold in (1) makes the relative error at most $1/2$. Taking the reciprocal proves (1).

## 5. Scope

The velocity estimate uses the exact velocity **at each individual attachment**, with its complex direction. For instance the period-two satellite of the cardioid has $\zeta=-1$, $A=-1$. The lower angle $1/3$ approaches $-3/4$ from above with displacement $+\pi i/m+o(1/m)$, and the other angle from below.

The [exact checks](check_velocity_pairs.py) exercise the angle selection and Fourier weights. Neither the estimate nor the limits in this note have been formalized here. The closed evaluations in (2) concern different pairings from the root-sum limit in the first line.
