# One parameter window at the negative half-slope contact

31 December 2026. Informal. We use the notation of [HalfSlope](HalfSlope.md).
Write $dm=dA/\pi$, $f_c(z)=z^2+c$, $E_s=\{c:c/s\in K_c\}$,
$c_*=-3/4$, $h=c-c_*$, $f=f_{c_*}$, $K=K_{c_*}$,
$\alpha=-1/2$, $\beta=3/2$. Write $\Omega,H_2$ for the open main
cardioid and period-two disk. Fix a small neighborhood $V$ of
$c_*$ disjoint from the positive cusp. Let $a=m(M)$.

* For real $s=1/2+\epsilon$ with $\epsilon\downarrow0$, the normalized area of $E_s$ **outside** the closed cardioid is
$$
                 \epsilon^2(B(\epsilon)+o(1))
$$
with a strictly positive continuous function $B(3t)=B(t)$ given by (3) below. Only order $\epsilon^3$ at most lies outside both $\Omega$ and $H_2$. The cubic order is attained on an open range of logarithmic phases.
* Within that smaller region we exhibit individual parameter windows in which the original set $E_s$ converges in area, after rescaling, to the **full Mandelbrot set**. The same windows work for $M$ itself. Varying the slope by an affine function of one more variable recovers the whole family of filled Julia sets in local mean. See (12)–(14).
* The issue is that leaving a local quadratic return disk need not give escape from the original map. In §§6–8 we prove that the area of these extra captures disappears in the limit. The proof uses the [joint exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) on the limiting parameter plane. There is no independent evaluation of $a$ from the known scaling factors alone.

## 1. Localization and strict cone

By [HalfSlope §§1–2](HalfSlope.md), bounded marks outside the closed cardioid can only accumulate at $c_*$ and $1/4$, and the area contributed near $1/4$ is $O(\epsilon^5)$.

Let $\beta(c)$ be the nearby continuation, $\mu(c)=2\beta(c)$,
$\chi_c$ a local Koenigs coordinate at that fixed point, derivative
one. Let $\psi$ be the entire continuation of $\chi_{c_*}^{-1}$
with $\psi(3u)=f(\psi(u))$. The uniform local charts follow by
linearizing the contracting inverse germ. At $c_*$ we have
$$
   \chi_{c_*}(\beta+z)=z-z^2/6+O(z^3),\qquad
   \beta+z\in K\ \Longrightarrow\ \Re z\le-|z|^2/3
$$
since $K$ lies in the disk of radius $3/2$. Thus on one sufficiently
small closed coordinate annulus $r\le|u|\le4r$, membership forces
$\Re u\le-\kappa|u|$ for some $\kappa>0$. This persists for $c$
close to $c_*$, shrinking $\kappa$ by upper semicontinuity. At the
base parameter it holds on the entire set
$$
        Q=\psi^{-1}(K),\qquad 3Q=Q,                                \tag{1}
$$
by multiplication by powers of three. In physical coordinates,
for small $z$ one also has $\Re z\le-\kappa'|z|$ on $K-\beta$.

Use the mark $-c/s$, equivalent after one iterate, and put
$$
 u=\chi_c(-c/s)=-3\epsilon-3h/2+
                 O(\epsilon^2+|h|^2).
$$
If $|h|\ge C_0\epsilon$ with $C_0$ large, $|u|\asymp|h|$.
The first multiplication by $\mu(c)^j$ reaching the above annulus
has $j=O(\log(1/|h|))$ and argument change $O(|h|\log(1/|h|))$.
The orbit therefore forces $\Re u\le-(\kappa/2)|u|$. Outside
$\Omega$ we have $\Re h\le C|h|^2$ from the main multiplier
$-1+h+h^2/4+O(h^3)$. These inequalities are incompatible for
$C_0$ sufficiently large and $h$ small. Consequently
$$
      E_s\cap V\setminus\Omega\ \subset\ \{|h|\le C\epsilon\}.
$$
For $v=\Im h$, the two facing boundaries are
$\Re h=(3/4)v^2+O(v^4)$ and $\Re h=-2v^2+O(v^4)$.
The latter is the circle $|c+1|=1/4$. Hence
$$
      m(E_s\cap V\setminus(\Omega\cup H_2))=O(\epsilon^3).         \tag{2}
$$

## 2. The period-two profile

Take $\epsilon=t3^{-n}$, $t>0$ fixed, $h=\epsilon w$. Then
$$
       f_c^n(-c/s)\ \longrightarrow\ \psi(-t(3+3w/2))
$$
locally uniformly in $w$. Indeed $\mu(c)^n/3^n\to1$ and the
inverse linearization extends on every fixed compact by a fixed
finite number of forward iterates. The same argument applies
when $t_n\to t>0$. For $\Re w<0$ this approaches the parabolic
parameter in a strictly nontangential sector inside $H_2$.
Compact subsets of the open parabolic basin persist in $K_c$
on such approaches by the estimate below. Compact subsets of
the escape set persist by finite escape.

For completeness the parabolic basin covers $K$ up to area zero.
Put $P=\overline{\{f^n(0):n\ge1\}}\cup\{\infty\}$. The critical
orbit tends to $\alpha$ without hitting it, as is also seen from
$f^2(\alpha+z)-\alpha=z-2z^3+z^4$ for $0<z\le1/2$.
An orbit with all cluster points in $P$ must tend to $\alpha$
if bounded, since every cluster point has arbitrarily long
prehistories in the cluster set and each isolated postcritical
point has only finite ones in $P$. Convergence without hitting
$\alpha$ implies entry into a petal by the coordinate
$W=1/(4z^2)$ in centered variables, where $W'=W+1+o(1)$.
A remaining orbit thus returns infinitely often to a compact disk
in $D=\widehat{\mathbb C}\setminus P$. The hyperbolic derivative
of $f$ from $D$ to $D$ at points of $f^{-1}D$ is strictly bigger
than one, as $f^{-1}D$ is a proper subdomain and $f$ is a covering
onto $D$. At returns there is uniform strict expansion by compactness
(use the ratio of densities on $f^{-1}D$ and $D$, which tends to
infinity at the deleted points in a compact disk of $D$).
Hence inverse branches at the return times on a small common disk
about the cluster point have derivative tending to zero. Equivalently
the forward derivatives along those times tend to infinity, so the
starting point cannot be in the interior of $K$. The cluster point
also lies on the Julia set by invariance. Pull a small escaping
subdisk back along these branches. Koebe distortion on a smaller
concentric disk gives a fixed fraction of missing area on shrinking
scales at the starting point. Density excludes positive area of
the remaining set. One can also use the usual parabolic Julia
area-zero theorem here.

Consequently, with normalized area as above, dominated convergence,
(1) and localization give
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\epsilon^{-2}m(E_s\cap V\cap H_2)
    = B(t)=\frac{4}{9t^2}m\{u\in Q:-\Re u<3t\}.}                  \tag{3}
$$
Indeed $\Re w<0$ is precisely the limiting half-plane, and the
preimage of the exceptional null set under the nonconstant
holomorphic map has area zero. This also proves the assertion
along moving $t_n\to t$ and hence uniformly for $1\le t\le3$.

This profile is positive, Lipschitz in $\log t$ and three-periodic
multiplicatively. Positivity follows from the real preimage
$\psi(v_0)=0$, $v_0<0$, constructed in §5, and scaling. For
Lipschitz continuity use the cone to bound the vertical sections.
Its logarithmic mean is
$$
   \frac{1}{\log3}\int_1^3 B(t)\frac{dt}{t}
     =\frac{2}{\log3}\int_{Q:\,1<-\Re u<3}
                               \frac{dm(u)}{(\Re u)^2}.
$$
Integrate by parts using $m(Q\cap\{-\Re u<3R\})=
9m(Q\cap\{-\Re u<R\})$. I have no finite value for this
hyperbolic area or a proof that the profile is constant.

## 3. Local normal form and stability used in §2

Put $\alpha(c)=1-\beta(c)$ and $m_h=2\alpha(c)=-1+h+h^2/4+O(h^3)$.
In a holomorphic local coordinate $y$ tangent to $z-\alpha(c)$
the map $f_c$ has vanishing coefficients at degrees two and four,
by the nonresonance $m_h^k\ne m_h$ for those two degrees. Use
successive near-identity polynomial coordinate changes, real at
$h=0$. Thus $g_h=f_c^2$ takes the form
$$
      y\mapsto r_h y+b_hy^3+d_hy^5+O(y^6),
      \quad r_h=m_h^2,\quad b_0=-2,\quad d_0=1/2 .
$$
The last coefficient follows from the fixed point index $1/8$,
computed before the change from $1/(2z^3-z^4)$, and afterwards
as $d_0/4$. Set
$$
 W=-\frac{r_h^3}{2b_h y^2},\quad a_h=m_h^{-4},\qquad
 W'=a_h W+1+C_h/W+O(|W|^{-3/2}),\quad C_0=C=11/16.              \tag{4}
$$
Indeed $C_0=(12-2d_0)/16$. Both determinations have the same
uniform error estimate. At $h=0$ the two attracting petals have
$W$ with large positive real part, separated by the signs of $y$.

In a closed nontangential sector $\Re h\le-\eta|h|$ one has
$|a_h|\le1-c_\eta|h|$, $|1-a_h|\asymp|h|$. For any fixed point
in a petal first advance a fixed time until $W_0$ has sufficiently
large positive real part and small argument. The linear recursion
from (4) gives
$$
 W_j=a_h^j W_0+(1-a_h^j)/(1-a_h)+
                  \sum_{i<j}a_h^{j-1-i}O(1/|W_i|).
$$
The middle term has modulus at least
$c'_\eta\min(j,1/|h|)$. While $|W_i|\ge R$, the last term costs
at most $C_\eta R^{-1}\min(j,1/|h|)$. Take $R$ large, then
$W_0$ far inside the petal. Up to $j\le C'_\eta |W_0|$ use
continuity for this fixed finite list at $h=0$ and take $h$
sufficiently small. Thereafter the middle term dominates both
others for large $C'_\eta$. This closes induction on $|W_j|\ge R$
and proves boundedness. Fixed preliminary inverse images and
compactness give the required persistence on the full open basin.

## 4. The upper tangential passage at the negative contact

For $g_0=f^2$ let $\phi$ be the incoming Fatou coordinate in the
petal to the right of $\alpha$, extended to a neighborhood of
the critical point $0$. Let $\Psi$ be the entire outgoing
parametrization for the downward petal. The normalizations in (4)
are $W-C\log W+o(1)$ on the incoming side and
$W-C\log(-W)+o(1)$ on the outgoing side, real logarithms on the
respective real rays in $W$. Thus $\Psi(v+1)=g_0(\Psi(v))$.
For instance these coordinates are obtained by summing the
$O(|W|^{-3/2})$ errors in the Abel equation along forward or
inverse orbits on the appropriate half-planes, using real-part
growth of at least $1/2$ per step. The resulting functions differ
from the displayed asymptotics by $O(|\Re W|^{-1/2})$. On smaller
half-planes they have derivative tending uniformly to 1 in $W$
by Cauchy, hence are univalent. Their outgoing inverse extends to
every fixed compact by a sufficiently large integer shift and
forward iteration. At zero
$$
       \phi(z)=\phi(0)+q z^2+O(z^3),\qquad q\ne0,                 \tag{5}
$$
because the first critical passage is simple and the later orbit
avoids critical points.

Use the analytic time and its near-infinity inverse defined by
$$
 T_h=\frac{2\pi i}{\log a_h}
     =\frac{\pi i}{2h}-\frac{3\pi i}{8}+O(h),\qquad
        T_{h_N(\sigma)}=N-\sigma-i\pi C.
$$
For $\sigma$ on a fixed compact set,
$$
 \begin{split}
 \Im h_N&=\pi/(2N)+O(N^{-2}),\qquad h_N'=\pi i/(2N^2)+O(N^{-3}),\\
 \frac{\Re h_N}{(\Im h_N)^2}
        &=-5/8-(2/\pi)\Im\sigma+O(1/N).
 \end{split}                                                       \tag{6}
$$
Thus $|\Im\sigma|<\pi C$ is precisely the limiting gap between
the two components. The passage law is
$$
 \boxed{\displaystyle
    g_{h_N(\sigma)}^{\,N}(z)
            \longrightarrow L_\sigma(z)=\Psi(\phi(z)+\sigma)}
                                                                    \tag{7}
$$
uniformly on compact phase sets and a small closed neighborhood
of zero. Here the maps are expressed back in the original
dynamical plane.

Here is a check of the finite imaginary shift and uniform errors.
Suppress $h$, write $a=a_h$, and fix a large integer $M$ before
letting $N$ increase. In the passage $M\le j\le N-M$ the reference
orbit and its size satisfy, with $s_j=\min(j,N-j)$,
$$
   W_j^0=(1-a^j)/(1-a)
        =e^{\pi i j/N}\frac N\pi\sin(\pi j/N)+O(1),
                 \qquad |W_j^0|\asymp s_j.
$$
At entry, $\Delta_j=a^{-j}(W_j-W_j^0)$ has
$\Delta_M=C\log M+\phi(z)+O(M^{-1/2})+o_N(1)$ by first holding
$M$ fixed. The partial sums of the linearized pole term are
$$
 \sum_{l=M}^{j-1}\frac{a^{-l-1}}{W_l^0}
   =\sum_{l=M}^{j-1}\frac1N
       \frac{\pi e^{-3\pi i l/N}}{\sin(\pi l/N)}+O(1/M)
   =\log(s_j/M)+O(1).
$$
The first error follows by summing $O(1/s_l^2+1/(Ns_l))$.
For the second, subtract the two endpoint poles
$1/x-1/(1-x)$ from the summand function. At $j=N-M$ the sum
is $-i\pi+O(1/M)+o_N(1)$ since the poles cancel up to endpoint
terms and
$\pi e^{-3\pi i x}/\sin(\pi x)
 =-2\pi i(e^{-2\pi i x}+1/(1-e^{2\pi i x}))$ has symmetric
principal integral $-i\pi$.

If $|\Delta_l|\le C'\log(2+s_l)$, the cumulative errors from (4),
including replacing $1/W_l$ by $1/W_l^0$, cost at most
$O(C'\log M/M+M^{-1/2})+O(\log N/N)$. Indeed
$\sum s_l^{-3/2}=O(M^{-1/2})$, and $C_h-C=O(1/N)$.
Choose $C'$ large and then $M$ large. Induction using the displayed
partial sums keeps the logarithmic bound through exit, and in
particular all the intermediate coordinates remain in the chart.
The reference arc goes through the upper half-plane from argument
zero to $\pi$, with relative errors $O(\log M/M)$ uniformly.
The square root in (4) therefore takes the original positive
$y$ determination to the downward one, since each actual quotient
of successive $y$ is close to one. Finally
$W_{N-M}^0=N-M-T_h+o_N(1)$ and $a^{N-M}=1+o_N(1)$.
Together these give
$$
 W_{N-M}=-M+C\log M+\phi(z)+\sigma
                 +O(M^{-1/2}+\log M/M)+o_N(1).
$$
Apply the outgoing coordinate at $h=0$, advance $M$ more iterates,
and then let $M$ increase. The comparison with $h=0$ in these
last $M$ steps is only for fixed $M$. In outgoing coordinates the
error is propagated by a translation followed by $\Psi$ on a
fixed compact set. This proves (7). It also proves compact convergence in the whole right incoming basin. On a compact subset choose a common $l$ sending it strictly into the right petal. First use continuity of $g_h^l$, then the same estimate there with passage length $N-l$ and phase $\sigma-l$. The incoming coordinate gains $l$, which cancels the subtracted phase.

## 5. Two elementary inverse choices

Choose $u_*$ nonreal with negative imaginary part and
$\psi(u_*)=0$. Indeed the entire nonconstant $\psi$ omits no finite
value, since omission would force omission of every backward
iterate under $f$, contradicting Picard. Use a nonreal preimage
of zero under $f^2$ and then advance in $\psi$ by multiplication
by nine, choosing the lower conjugate. Its derivative at $u_*$
is nonzero since every critical value of $\psi$ is postcritical
for $f$ by rescaling into the univalent chart, and zero is not.
By (1), the positive numbers
$$
      t_*=-\Re u_*/3,\qquad y_*=-2\Im u_*/(3t_*)
$$
satisfy
$$
      p(y)=\psi(-t_*(3+3iy/2)),\qquad
                 p(y_*)=0,\quad p'(y_*)\ne0.                     \tag{8}
$$
There is also a negative real $v_0$ with $\psi(v_0)=0$.
Iterate the positive inverse square root $\sqrt{x+3/4}$ from
zero to approach $\beta$, enter the local chart and rescale back.

Choose $\zeta_0$ with $\Psi(\zeta_0)=\beta$. The same Picard
argument with $f^2$ applies to $\Psi$, and it is regular there
since $\beta$ is not postcritical. Importantly
$$
                 |\Im(\zeta_0-\phi(0))|<\pi C .                   \tag{9}
$$
In fact if $|\Im\sigma|>\pi C$, (6) places $c_*+h_N$ in one of
the two components for large $N$. Its critical orbit is bounded,
so (7) implies $\Psi(\phi(0)+\sigma)\in K$. At a preimage of
$\beta$ this excludes strict exterior placement by the open
mapping theorem. Equality would map a local half-disk into $K$
by a map conformal at the endpoint, contradicting the strict
cone at $\beta$ from §1. This verifies a strict margin at both
ends independently of a phase convention.

Put $U(z)=\chi_{c_*}(\Psi(\zeta_0+z))$, so $U(0)=0$ and
$U'(0)\ne0$. For sufficiently large $j$ set
$$
 \begin{aligned}
   B_j&=9^j,\quad z_j=U^{-1}(v_0/B_j),\quad
   \sigma_j=\zeta_0+j+z_j-\phi(0),\\
   d_j&=B_j\psi'(v_0)U'(z_j),\quad
   A_j=q\,d_j,\qquad \delta_j=1/(A_jd_j).
 \end{aligned}                                                      \tag{10}
$$
Thus $A_j/B_j$ has a nonzero limit. In view of
$\Psi(\zeta_0+j+z)=\psi(B_j U(z))$, the unscaled return
$L_{\sigma_j}$ has a superattracting fixed point at zero. The
rescaled maps, for $u$ in any fixed compact set, are
$$
  F_{j,u}(w)=A_j L_{\sigma_j+\delta_j u}(w/A_j)
    =w^2+u+O\left(\frac{(1+|w|)^4}{B_j}\right),
                           \quad |w|\le B_j^{1/2-\eta},           \tag{11}
$$
for each fixed $\eta>0$. This follows by inserting (5) into
$A_j\psi(B_j U(z_j+\delta_j u+\phi(w/A_j)-\phi(0)))$.
The argument shift from $v_0$ is $O((1+|w|)^2/B_j)$, with
quadratic error after multiplying by $A_j$ of the size in (11).
All are fixed finite choices before using the passage $N\to\infty$.

## 6. Single-window limits

With the choices (6), (8), (10), let
$$
 \begin{aligned}
   \epsilon_n&=t_*3^{-n},\qquad
    N_n=\text{a nearest integer to }\pi/(2\epsilon_n y_*),\\
   C_{n,j}(u)&=c_*+h_{N_n}(\sigma_j+\delta_j u),\\
   s_{n,j}(z)&=\frac12+\epsilon_n-\frac{3^{-n}z}{3A_j\psi'(u_*)}.
 \end{aligned}                                                      \tag{12}
$$
Take $j$ large, then $n$ large depending on $j$. Use $L^1_{\rm loc}$ convergence to mean that on each compact set the $\limsup$ of the norm of the error as $n\to\infty$ tends to zero as $j\to\infty$. Then
$$
 \boxed{\begin{aligned}
  \mathbf1_M(C_{n,j}(u))&\longrightarrow\mathbf1_M(u),\\
  \mathbf1_{E_{1/2+\epsilon_n}}(C_{n,j}(u))&\longrightarrow\mathbf1_M(u),\\
  \mathbf1_{E_{s_{n,j}(z)}}(C_{n,j}(u))&\longrightarrow
                        \mathbf1_{K_u}(z).
 \end{aligned}}                                                     \tag{13}
$$
The first two statements are on the $u$ plane. The third is on the product of the $u,z$ planes. Specialization at zero requires the separate argument for the second statement.

The maps $C_{n,j}$ are univalent on every fixed disk for large indices in this order. By (6) and (9) each image lies outside both $\overline\Omega$ and $\overline H_2$. Write $r_{n,j}=\pi|\delta_j|/(2 N_n^2)$. Then $|C'_{n,j}|/r_{n,j}\to1$ locally uniformly as $n\to\infty$ for fixed $j$. On $D_R=\{|u|<R\}$, $R\ge2$, this gives
$$
  \lim_{j\to\infty}\limsup_{n\to\infty}
      \left|\frac{m(E_{1/2+\epsilon_n}\cap C_{n,j}(D_R))}{r_{n,j}^2}
                                      -a\right|=0                  \tag{14}
$$
and likewise for $M$. The absolute value is part of this assertion.

### Capture and a lower bound in the gap

Use $c=C_{n,j}(u)$ and write $s=s_{n,j}(z)$. With $j$ fixed the repelling calculation of §2 applies to the perturbed mark as well,
$$
     A_j f_c^n(-c/s)\longrightarrow
     W_j(z)=A_j\psi\left(u_*+\frac{z}{A_j\psi'(u_*)}\right)
           = z+O_R(B_j^{-1}).
$$
This follows from the Taylor expansion for $\chi_c(-c/s)$ and $3^nh\to i t_* y_*$. The minus sign is harmless by evenness. For the unmarked set simply start at $0$. In this rescaled dynamical coordinate the $2N_n$-step return tends to $F_{j,u}$ by (7). For fixed $u$ with an attracting cycle and $z$ in its basin a finite orbit followed by a strictly trapping disk suffices. First (11), then (7) preserve that test. For either of the first two claims use the same argument starting at zero. By the joint theorem these tests cover almost every $u\in M$. They cover almost every pair with $z\in K_u$ as well. The Julia set at an attracting quadratic parameter has area zero by uniform expansion, and $K_u$ is a null Cantor set for $u\notin M$.

For a quantitative consequence, consider $|u|\le1/8$, so $w^2+u$ maps $|w|\le1/2$ strictly inside that disk. Keep one sufficiently large $j$ fixed. Replace $N_n$ by any integer $N$ satisfying
$$
            \left|\frac{\pi}{2N\epsilon_n}-y_*\right|
                                     <\frac{\rho}{|A_j|}.
$$
For small fixed $\rho>0$ the normalized starting mark at $z=0$ is uniformly $O(\rho)+o_n(1)$ by (8), and the same strict trapping holds. The images of the $u$ disk are disjoint by the $T_h$ coordinate in (6) since their phase radii are less than $1/4$. Each has area $\gtrsim_j\epsilon_n^4$, and there are $\gtrsim_j 1/\epsilon_n$ of them. This proves the cubic lower bound for the gap in (2). It persists on an open interval of values $t$ about $t_*$ in $\epsilon_n=t3^{-n}$, by strict trapping and continuity with $j$ fixed.

## 7. A phase at which almost everything escapes

Write $\sigma_*=\zeta_0-\phi(0)$, and let $\mathcal B_+$ and $\mathcal B_-$ denote all points eventually in the right and left attracting petals under $g_0=f^2$. Thus $f$ exchanges the two basins. We prove that almost every point in the plane can be sent outside $K$ by a finite sequence of $f$ and $L_{\sigma_*}$, using the latter only on $\mathcal B_+$. This is an open condition on the point and phase. We include details because the corresponding assertion for arbitrary phases would be false.

On $S=\mathbb C/\mathbb Z$ set $\tau=[\zeta_0]$ and use the open set
$$
  \mathcal D=\{[t]:\Psi(t)\in\mathcal B_+\cup\mathcal B_-\}.
$$
For $[t]\in\mathcal D$ take $e=0$ or $1$ such that $f^e\Psi(t)\in\mathcal B_+$ and put
$$
         H([t])=[\phi(f^e\Psi(t))+\sigma_*].
$$
These definitions respect translations since $\Psi(t+1)=g_0\Psi(t)$ and $\phi(g_0 z)=\phi(z)+1$. We have $\tau\notin\mathcal D$ by $\Psi(\zeta_0)=\beta$. There is a nonempty open set of escape in $S$ by the open mapping theorem at $\zeta_0$.

### Inverse branches

On $\mathcal Y=\mathcal D\setminus H^{-1}(\tau)$, the map $H$ is an unbranched covering of $X=S\setminus\{\tau\}$, on each component. Here are the continuation details.

1. For $\phi$ on $\mathcal B_+$ the only critical points are preimages of $0$ under $g_0$. Indeed an odd-time preimage of $0$ is on the other side. The critical values are contained in $\phi(0)+\mathbb Z$. Lift any path of values in $\mathbb C$ avoiding that set, starting from any germ of the inverse. Shift the path far to the right by $m$, so its inverse is in the incoming petal and agrees at the start with the $m$-th iterate of the initial point. Follow it by the inverse of $g_0^m$ along the path. The incoming path avoids the forward critical orbit by the exclusion of translates, so this lift exists. It stays on the chosen side. The same proof for $\phi\circ f$ on $\mathcal B_-$ uses one more inverse step.
2. The inverse of $\Psi$ continues along any path avoiding the closed postcritical set $P$ of §2. It suffices to continue on a disk missing $P$, on a compact smaller concentric disk. At a starting value $\Psi(t)$ choose the inverse branch of $g_0^m$ sending it to $\Psi(t-m)$. The latter point is in the outgoing petal at distance comparable to $m^{-1/2}$ from $\alpha$ and from the edge of a fixed smaller sector. The inverse derivative is $O(m^{-3/2})$ by the outgoing expansion and the nonvanishing of $\Psi'(t)$ away from postcritical values. The polynomial inverse exists on the entire disk and distortion makes its variation on the smaller disk $O(m^{-3/2})$. Thus compose with the local outgoing Fatou coordinate and translate by $m$ to obtain the required inverse. Here $m$ can be arbitrarily large at each start.
3. If an output of $H$ avoids $\tau$, the path from step 1 avoids $P$ since all finite postcritical points in the basins go to $\phi(0)$ modulo integers under the corresponding incoming coordinate. Step 2 applies. This proves continuation and local invertibility on $\mathcal Y$, hence the covering assertion by monodromy on simply connected disks. All inverse branches of iterates along surviving orbits likewise extend over such disks of $X$, since $\mathcal Y\subset X$.

### Behavior at the two ends

Both ends of the cylinder are repelling for $H$. With a choice of lift, as $|\Im t|\to\infty$, $0\le\Re t\le1$,
$$
      H(t)=t+\sigma_*-i\pi C\operatorname{sgn}(\Im t)+e/2+o(1),
     \qquad e=\begin{cases}0&\Im t>0,\\1&\Im t<0.\end{cases}        \tag{15}
$$
For clarity about the sectors in the Fatou estimates, set $T=|\Im t|$. Start at $t-m$, $m=\lfloor T\rfloor$, on the outgoing side. There $W=t-m+C\log(-(t-m))+o(1)$. Through the next $2m$ steps, (4) keeps $W$ within $O(\log T)$ of $t-m+l$ at step $l$, by summing $O(1/T)$ errors. The same branch of $W-C\log W$ thus advances by $1+O(T^{-3/2})$ each time.
The upper passage takes the downward branch of the square root to the right incoming petal, the lower one to the left. In the second case the extra $f$ adds $1/2+o(1)$ in $W$ by the normal form in §3. Subtract the original outgoing coordinate, using $\log W-\log(-W)=i\pi\operatorname{sgn}(\Im t)$, and use the translation laws. This proves (15), including that the ends lie in $\mathcal D$. By (9), $|\Im H(t)|\le |\Im t|-b_0$ there for some $b_0>0$.

### A null survivor on the cylinder

Use the curvature $-1$ metric of $X$, the thrice punctured sphere. The derivative norm of $H$ in this metric is strictly greater than one on $\mathcal Y$, since it is the ratio of the densities of $\mathcal Y$ and $X$. The bound is uniformly strict on compact subsets of $X$ intersected with $\mathcal Y$. Indeed $\mathcal Y$ misses a fixed closed disk inside the escape set, so comparison with $X$ minus this disk suffices. Use a disk with a larger closed neighborhood still in the escape set, and strict Schwarz–Pick for the inclusion.

If an infinite orbit returns infinitely often to a compact subset of $X$, the derivatives of the corresponding iterates tend to infinity in modulus there. No such starting point can have a neighborhood in the survivor. Otherwise all iterates would map this neighborhood into $X$, contradicting Schwarz–Pick. By (15), every other infinite orbit tends to $\tau$. Indeed for every large band of bounded imaginary parts there must be visits, and after a visit sufficiently close to $\tau$ the orbit cannot jump into a far end infinitely often without also crossing a fixed compact band on the way back. For the last assertion use (15), which also bounds the change in imaginary part near either end.

At a visit $t_i$ tending to $\tau$, put $r_i=|t_i-\tau|$ in a local coordinate. The disk of radius $r_i$ about $t_i$ is in $X$. It has an escaping subdisk of radius at least $b_1 r_i$ in a concentric disk of radius $(1-b_1)r_i$, for some $b_1>0$. Indeed the cone at $\beta$ in §1 and $\Psi'(\zeta_0)\ne0$ put all nonescaping points near $\tau$ in a cone of aperture strictly less than $\pi$. In the rescaled unit disk about any point on the unit circle there are directions from zero outside this cone. Compactness gives uniform margins. The inverse branch of $H^i$ is univalent there, and its derivative at the center times $r_i$ tends to zero. This follows from expansion in $X$ and the upper bound $O(1/(r_i\log(1/r_i)))$ for the density of $X$ by comparison with a punctured disk. Distortion gives escaping holes on shrinking scales at the starting point. This rules out density as well as interior there.

We have thus excluded interior for the entire survivor. Every open disk contains a subdisk of finite escape. Otherwise the open mapping theorem first puts its entire $\Psi$ image in the interior of $K$, which is the union of the two basins by §2. Iterating the same argument with $H$ shows that the disk survives forever. At compact returns take a subsequence converging to a point of $X$ and a fixed disk about that point with closure in $X$. A smaller disk contains a fixed subdisk of finite escape. Pull it back by the inverse branches whose derivatives tend to zero. Koebe distortion, in a lift of each inverse to the plane, again rules out density. This proves nullity by the density theorem.

An itinerary can also stop at a class where $\Psi$ lies on the Julia set, including $\tau$ itself. The Julia set is null by §2. Each finite pullback of it here is null by local holomorphic nonconstancy of $\Psi$ and of every branch of $H$, and there are countably many stopping times.

The physical-plane conclusion follows by §2 and pulling back the null set by the nonconstant incoming coordinates, including $f$ first when needed. At every finite stage, passing between representatives of a cylinder point does not change escape or the next cylinder point. In particular we have proved **finite escape stable in the phase** for almost every starting point. We have made no uniform estimate on how many limiting returns it takes.

## 8. Escape after the quadratic approximation breaks down

Consider the first two claims of (13) on a compact subset of $u\notin M$. Let $\ell(u)$ be a local logarithm of the exterior parameter map divided by two, so
$$
    \Re\ell>0,\qquad f_u^m(0)=\exp(2^m\ell)(1+o(1)).
$$
For the third claim use compact subsets of $z\notin K_u$ instead. Here take a local logarithm of the normalized dynamical Böttcher function after $l$ escape steps, divided by $2^l$, giving $f_u^m(z)=\exp(2^m\ell)(1+o(1))$. These asymptotics are locally uniform by the germ at infinity. We can partition the argument into coordinate neighborhoods on which $\ell$ is univalent in $u$ for the first two claims and in $z$ for the third, keeping $u$ as a second coordinate. Indeed the parameter exterior map is conformal. In the dynamical case exceptions where the orbit hits zero are null. Equivalently one can discard the critical sets of the nonconstant holomorphic coordinate. In these neighborhoods use compact rectangles of the new coordinates with bounded Jacobians in both directions.

For each $j$ write $B=B_j$ and choose $m$ such that
$$
                 \frac12<\frac{2^m\Re\ell}{\log B}\le1.
$$
On each rectangle there are only boundedly many possibilities. Delete points where the fraction is within $\eta>0$ of either endpoint. This costs $O(\eta)$ area or product volume, uniformly in $j$, by the coordinate bounds. Put $w_i=F_{j,u}^i(w_0)$ with $w_0=0$ or $W_j(z)$ as appropriate. On the retained region
$$
                     w_m=\exp(2^m\ell)(1+o(1)).                     \tag{16}
$$
Indeed earlier reference iterates have modulus $O(B^{(1-\eta)/2})$. As long as relative errors normalized by one plus the reference modulus are at most $1/2$, (11) bounds the next such error by a constant times the current one plus $O(B^{-\eta})$. Use $1+|w|^2\le C(1+|w^2+u|)$ on the reference orbit and a slightly smaller exponent margin in (11). With initial error $O(1/B)$ and $m=O(\log\log B)$ this proves (16).

After these $m$ full passages use a **shortened** passage of length $N_n-j$ in $f_c^2$. Its limiting phase for fixed $j$ is
$$
                  \sigma_{j,u}^0=\sigma_*+z_j+\delta_j u .
$$
In the original dynamical plane its limiting value is $X_j=\Psi(\phi(w_m/A_j)+\sigma_{j,u}^0)$. Since $B^{1/2+\eta}\lesssim |w_m|\lesssim B^{1-\eta}$, (5) and (16) give
$$
  \chi_{c_*}(X_j)
     = \frac{\Psi'(\zeta_0)q}{A_j^2}\exp(2^{m+1}\ell)(1+o(1)).
                                                                    \tag{17}
$$
In particular $z_j=O(1/B)$ is negligible compared with $|w_m/A_j|^2$. Denote the explicit main term by $Z$. Choose an integer $b=b(j,\ell)$ such that $1\le9^b|Z|<9$. It lies between $0$ and $j$ for large $j$ and fixed $\eta$. After $b$ additional iterates of $f^2$ the point is
$$
                       \psi(9^b Z)+o(1)
$$
uniformly, by the repelling functional equation. The number $b$ can vary with the point. All these comparisons refer to the $n\to\infty$ limit at fixed $j$. At fixed $j$ only a finite number of itineraries indexed by $m,b$ is needed.

The points $9^b Z$ have uniformly bounded density on the annulus $1\le|x|\le9$, using ordinary measure on the retained part of the rectangle. In logarithmic coordinates this is the affine map $\ell\mapsto2^{m+1}\ell+\text{constant}$ followed by reduction modulo $\log 9$ and $2\pi i$. Each cell costs a Jacobian $4^{-m-1}$ and only $O(4^m)$ cells are met. This proof also works with the extra coordinate, since its range has bounded area.

By §7 almost every $x$ in the annulus admits a finite escape test from $\psi(x)$ using $f$ and $L_{\sigma_*}$. This follows since $\psi$ is nonconstant and holomorphic. Cover a compact subset of arbitrarily large relative area by finitely many open sets on which the tests persist with uniform margins, by shrinking the neighborhoods before taking the finite subcover. The bounded density controls the omitted inputs. For large $j$, both (17) after the extra iterates and $\sigma_{j,u}^0$ are within the prescribed margins. For fixed such $j$ realize each further $L$ by $N_n-j$ iterates of $f_c^2$, and each $f$ by $f_c$. Convergence (7) and ordinary continuity give actual escape for sufficiently large $n$. This also applies to the earlier passages used in (16), as their finitely many inputs to the passage in the physical plane are in a small disk in the right incoming basin. One may take the escape tests to end beyond a common escape radius.

First send the omitted annulus area and $\eta$ to zero, then exhaust the open escape sets by the rectangles above, up to null sets. Together with capture in §6 and bounded convergence this proves (13).

## 9. What this determines

Equation (14) identifies the limiting **fraction** in an individual window of radius $Rr_{n,j}$ as $a/R^2$. It applies to a single real slope per sample and requires no extra local retention condition on the orbit. The area in the larger asymptotic (3) comes from the period-two locus instead. We have no identity between its coefficient and that window fraction. The proof of (14) transfers the unknown scalar without evaluating it in the requested finite class.
