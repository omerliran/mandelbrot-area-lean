# From a backward critical orbit to attracting disks

26 December 2026. [The attracting-disk conclusion](KB/AttractingDisks.lean) is verified in Lean 4.35 and 4.36. [The application to coverage and nullity](KB/InfiniteCoverage.lean) is verified in Lean 4.35.

## 1. Data

Let $f_u(z)=z^2+u$, $x_i(u)=f_u^i(0)$, and $x_i=x_i(c)$. Suppose compact connected pieces $X_{a,i}$ in the **original** plane are indexed by $i\bmod p_a$, nested by projection of the residues, and mapped onto their successors by $f_c$. They contain $x_i$. Write $D_{a,i}$ for their positive diameters and $r_a=D_{a,0}$. Take $p_0=1$ and $p_{a+1}/p_a\in\{2,\ldots,b\}$. Children have diameter at least $1/A$ of their parent's, descendants after h steps at most half, and distinct pieces at a level have distance at least $\delta$ times the larger diameter. Take $A\ge2,\ 0<\delta\le1$.

The distinct finite marks give positive finite radii
$$
 \rho_n=\max\{R:\ |B_{ij}(u)-1|\le1/4\ \text{for } |u-c|\le R,\ 0\le i<j\le p_n\},
 \qquad B_{ij}(u)=\frac{x_i(u)-x_j(u)}{x_i-x_j}.
$$
Indeed $B_{01}=u/c$ and $c\ne0$. Compactness and continuity give an active pair on the boundary. Assume $\liminf_n\gamma^n\rho_n=0$ for some $\gamma>1$. Take arbitrarily late minimum records, so $\rho_n/\rho_l\le\gamma^{l-n}$ when $l\le n$. On $|u-c|\le\rho_n$ every pair through $p_l$ satisfies $|B_{ij}-1|\le\gamma^{l-n}/4$ by Schwarz.

## 2. A backward radius and a first zero

Let $b_j$ be the unique common point of the nested pieces with residues $-j$. Then $f_c(b_{j+1})=b_j$, the points are distinct, and $b_0=0$. Write $y_0(u)=0$ and continue the branches $y_j(c)=b_j$ with $y_j^2=y_{j-1}-u$. Let $\tau_N$ be the maximal radius on which the first N positive-index branches are nonvanishing and holomorphic on the open disk, with $\tau_0=\infty$. They are distinct there, since any coincidence iterates to zero at a positive index. A zero-free holomorphic function on a disk has a square root with either prescribed sign at the center. Thus a strict drop $\tau_\nu<\tau_{\nu-1}$ is attained at a zero of $y_{\nu-1}(u)-u$ on the smaller circle. The earlier branches extend across that circle. At this parameter $u_*$,
$$
 x_s(u_*)=y_{\nu-s}(u_*)\quad(1\le s\le\nu).
$$
The period of zero is exactly $\nu$. This also proves $\tau_{p_n}\ge\rho_n$ because no positive mark through $p_n$ vanishes on the forward disk.

We need two analytic estimates. Write $p=p_a$, $r=r_a$. At the base, $\delta r/A\le |x_p|,|b_p|\le r$ by the next split. On a disk of radius $D\le\min(\tau_B,\rho_{a+1})$ with $B\ge p$, the quotient $y_p/x_p$ omits 0 and 1, since equality to 1 would give $x_{2p}=0$. For $p\mid j$ through B, the quotients $y_j/y_p$ omit the same values except for the two constant cases. All initial moduli are at most $A/\delta$. Schottky and the forward bound on $x_p$ give
$$
 |y_j(u)|\le C_\theta r \quad (|u-c|\le\theta D,\ 0<\theta<1).
 \tag{1}
$$
The constants depend only on the geometry and $\theta$. Further, if Z is zero-free and bounded by C on $|t|<T$, Harnack for $\log(C/|Z|)$ gives
$$
 |Z(t)|\le C^{1-\omega}|Z(0)|^\omega,\qquad
 \omega=(T-S)/(T+S),\quad |t|\le S<T.
 \tag{2}
$$
For upper bounds the identically zero case also works.

## 3. One family of moving forward charts

There exist $g\ge1,\eta>0,C\ge1$ uniform in a. Let $d\ge a+g$, let $0\le j\le p_d-p$ be a multiple of p and let $1\le i\le p$. For $|u-c|\le\rho_d$ and $|z|<\eta$,
$$
 |f_u^i(x_j(u)+rz)-x_{j+i}(u)|\le C D_{a,i}|z|.
 \tag{3}
$$
For $j=0$ one has $|z|^2$ on the right. For $i=p$ the resulting normalized charts have bounded derivative for $|z|\le\eta/2$ by Cauchy.

Choose a fixed depth l with $(5/4)2^{-\lfloor l/h\rfloor}<\delta/8$ and take $g=l+1$. Use $j'=j+p_{a+l}$ if $j<p_{a+l}$ and $j'=j-p_{a+l}$ otherwise. Both are on the p-grid through $p_d-p$. The disk of radius $\delta D_{a,i}/2$ centered at $x_{j+i}(u)$ misses $x_s(u)$ for $1\le s<i$ by distinct residues and the forward estimate. These exhaust the critical values of $f_u^{i-1}$. Select its inverse taking the center to $x_{j+1}(u)$. It also sends $x_{j'+i}(u)$ to $x_{j'+1}(u)$. At c the connected set $X_{a+l,j+1}$ containing the two inputs maps inside this disk, forcing a common sheet. In moving output coordinates the polynomial equation in the input is monic with simple roots over the product of two open disks. Its roots form a finite covering by the implicit function theorem and constant degree. The product is simply connected and the second output stays in the inner quarter disk, so the sheet persists. The forward estimate extends to the parameter boundary by continuity.

At each of $k=1,i$ the two marks at $j+k,j'+k$ are separated by at least $(3/4)\delta A^{-(l+1)}D_{a,k}$ and at most $(5/4)2^{-\lfloor l/h\rfloor}D_{a,k}$. Koebe gives inverse derivative comparable to $D_{a,1}/D_{a,i}$ at the center. Its image contains a disk of radius comparable to $D_{a,1}$ about $x_{j+1}(u)$. Schwarz bounds forward displacement there. Finally
$$
 (\delta/A)^2 r^2 \le |x_p|^2=|x_{p+1}-x_1|\le D_{a,1}\le 2r^2.
$$
Use $|x_j(u)|\le5r/4$ and the first squaring to get (3).

## 4. Forcing a radius drop

Fix L large, $m=n-L$, $P=p_m$, $R_0=\rho_{m+1}$. We will show $\tau_{p_{n+\ell}}<R_0/2$ for some fixed $\ell\ge1$ chosen after L and every late record n. Suppose the opposite. Set
$$
 N=p_{n+\ell},\quad t=(u-c)/\rho_n,\quad T=\gamma^{L-1}/4>4 .
$$
The backward branches exist through N for $|t|<2T$. On $|t|\le T$, (1) bounds $y_N/r_m$ by a fixed constant. At zero its modulus is at most $2^{-\lfloor(L+\ell)/h\rfloor}$. Thus (2) bounds it on the unit disk by $C'2^{-\lfloor(L+\ell)/h\rfloor/2}$. With $Y_i=y_{N-i}$, apply (3) in successive full blocks of length P, then a last partial block, at horizon $p_n$. For $0\le i\le p_n$ we get
$$
 |Y_i(u)-x_i(u)|\le E D_{m,i},\qquad E=C^{b^L+1} C'2^{-\lfloor(L+\ell)/h\rfloor/2}.
 \tag{4}
$$
Indeed $f_u^v(Y_j)=Y_{j+v}$, and there are at most $b^L$ full blocks. Choose $\ell$ so that $E<\min\{\eta/4,e^{-L}\delta A^{-L-1}/10\}$. This keeps each input inside its chart.

## 5. Recover every complex secant by one reference pair

For a given $i<j\le p_n$, let $a\le m$ be the last level up to m on which they have the same residue. Put $k=i\bmod p_a$, $l=k+p_a$ and $D=D_{a,i}$. All four backward points $Y_v(c)$ belong to $X_{a,i}$, since $N$ is a multiple of $p_{n+1}$. Their mutual distances are at most D. The reference distance between indices k and l is at least $\delta D/A$, by the next split. The original distance between i and j is at least $\Delta D$, $\Delta=\delta A^{-(L+1)}$. Indeed they split at $a+1$ when $a<m$, and at latest at $n+1$ otherwise. The same bounds hold for the forward points at c.

Use the moving reference
$$
 Z_v(t)=\frac{Y_v(u)-Y_k(u)}{Y_l(u)-Y_k(u)}\quad(v=i,j).
$$
The two functions omit 0 and 1 or are the corresponding constants. Their initial moduli are bounded by $A/\delta$. Schottky gives a fixed bound $C_0$ on $|t|\le T$. The difference $Z=Z_i-Z_j$ is zero-free with $|Z(0)|\ge\Delta$. Thus $F=\log(Z/Z(0))$ normalized to vanish at zero has real part below $B=\log(4C_0/\Delta)$. Schwarz on $F/(2B-F)$ gives $|F|\le 2B/(T-1)$ on the unit disk. This tends to zero with L uniformly in n, since $B=O(1+L)$.

The four errors in (4) are at most $ED$ by nesting. Relative to either forward difference at c the error of a pair is at most $2E/\Delta$. This holds also at u with the same denominator. The reference forward ratio satisfies $|B_{kl}-1|\le\gamma^{1-L}/4$ since $l\le 2p_a\le p_{m+1}$. Consequently the reference backward ratio tends uniformly to 1. Multiply it by $e^F$ to get the same for the backward pair i,j. The two errors from (4) at u and c give $B_{ij}=1+o_L(1)$ uniformly. For fixed sufficiently large L and then sufficiently large fixed $\ell$, this contradicts the active pair on the boundary. Hence the radius drop holds. This argument needs only ordinary secants and (3), including its partial blocks.

## 6. A center and its earlier branches

Put $Q=b^{L+\ell}$ and $\lambda=2^{1/Q}-1>0$. The sequence $d_k=\min(\tau_{kP},R_0)$ from $k=1$ to $N/P\le Q$ starts at $R_0$ and ends below $R_0/2$. Take an index with $d_{k-1}\ge(1+\lambda)d_k$, $R=d_k$, $H=(k-1)P$. The first index $\nu>H$ with $\tau_\nu=R$ is at most $kP$. By §2 there is an exact center $u_*$ at distance R with
$$
 x_s(u_*)=y_H(u_*),\qquad s=\nu-H\in[1,P].
$$
Now write $t=(u-c)/R$, $t_*=(u_*-c)/R$. All backward branches through H are nonvanishing at positive indices and distinct on $|t|<1+\lambda$. This disk lies inside the forward disk of radius $\rho_{m+1}$.

Choose another fixed depth $e\ge g$, to be increased below. Put $a=m-e,\ p=p_a,\ r=r_a$. For each positive multiple $j\le H$ of p take its least positive residue $j'$ modulo P and set $i=P-j'$. At c both differences
$$
 (y_j-y_{j'})/r,\quad (y_{j'}-x_i)/r
$$
are bounded in modulus by $2^{-\lfloor e/h\rfloor}$ by the common phase at level m. On $|t|\le1+3\lambda/4$ they are bounded independently of e by (1) and the forward bound. The first is nonvanishing or constant zero. The second cannot vanish, since forwarding $j'$ steps would give $x_P=0$. Applying (2) to both and increasing e makes
$$
 |y_j(u)-x_i(u)|/r<\min(\eta/4,3\delta/4)
 \qquad(|t|\le1+\lambda/2)
$$
simultaneously for all those j. In particular $i=0$ when $j=H$. Now $p\mid s$, since otherwise $|x_s(u_*)|\ge3\delta r/4$ by separation and the forward estimate.

## 7. A uniform disk of attraction

Use coordinates in units r. Follow the forward centers $x_0(u),x_p(u),\ldots,x_s(u)$, then the backward centers $y_H(u),y_{H-p}(u),\ldots,y_0(u)$. Apply (3) with horizon $p_m$ at every forward block. Every needed backward center $y_j$ lies within $\eta r/4$ of the established chart at $x_i$, where $i+p\le P$. Its scaled displacement over p steps is bounded by $C_1|z|$ on $|z|<\eta/4$ by the derivative bound in §3. The first block has quadratic displacement. The join discrepancy $(x_s-y_H)/r$ vanishes at $t_*$ and is bounded on $|t|\le1+\lambda/2$, so is at most $C_2|t-t_*|$ on $|t-t_*|<\lambda/2$ by Schwarz.

There are at most $Q b^e$ blocks. Take K at least two and at least all displacement and join constants, and $M_0=K^{Q b^e+2}$. Every error after the first block, in scaled coordinates, is at most $M_0(|z|^2+|t-t_*|)$ as long as the input errors stay in the charts. Choose
$$
 0<r_*<\min(\eta/4,1/(8M_0)),\qquad
 0<d_*<\min(\lambda/4,1/2,r_*/(8M_0)).
$$
For $|z|\le r_*$ and $|t-t_*|<d_*$ the bound is below $r_*/4$, validating the induction. Hence $f_u^\nu(rz)/r$ maps the closed $r_*$-disk into the $r_*/4$-disk. Cauchy bounds its derivative by $1/2$ on the half disk. Its fixed point there gives an attracting cycle of $f_u$.

The connected disk $B(u_*,d_*R)$ lies in a single attracting component and in $B(c,2R)$. The constants are fixed before taking late records. Since $R\le R_0=\rho_{n-L+1}\to0$, this gives the disks required by Stationary.ample_of_disks at an infinitely returning parameter. No bound on the gaps between record indices is needed.

## 8. Verification status

[The phase transfer](KB/Physical.lean) and [the exponential estimate](KB/RateParameter.lean) give §1 for any uncovered parameter. In §2 the continuation radius is [capped at a finite initial radius](KB/BackOrbit.lean), so a [strict drop](KB/BackCollision.lean) gives an attained center without taking limits of the branches. For smallness on concentric disks the proof uses [Schottky on a normalized zero-free difference](KB/BackSchottky.lean). This supplies a uniform threshold without choosing a numerical Harnack exponent.

In §3 [continuous lifting over the product of disks](KB/MovingPair.lean) keeps both selected marks on the same sheet. The estimate extends to [the closed parameter disk](KB/MovingClosed.lean). In §§4–5 the [shadowing estimate](KB/MovingShadow.lean), [reference pair](KB/SecantReference.lean), [complex logarithmic bound](KB/SecantLog.lean) and [comparison of secants](KB/SecantContradiction.lean) force [a radius drop](KB/SecantDrop.lean).

Finally the [backward grid](KB/BackGrid.lean) and [alignment theorem](KB/BackAlign.lean) prove §6. The [two tracks](KB/TrapTracks.lean) and [join estimate](KB/TrapJoin.lean) yield a [trap](KB/TrapDisk.lean) with radius reduced by a factor of eight. [Contraction on the inner quarter](KB/AttractingDisks.lean) gives the fixed point and its multiplier estimate. The [coverage proof](KB/InfiniteCoverage.lean) uses one connected component containing the entire parameter disk. A finite area formula remains open.
