# Opposite shifts in the dynamical Grunsky matrix

Informal proof for review, December 30, 2026. For $c$ in the Mandelbrot set $M$ write $\psi=\psi_c$ for the dynamical inverse exterior map of $z^2+c$. Its normalized symmetric Grunsky operator $S=S(c)$ has entries
$$
   S_{ij}=\sqrt{ij}\,\gamma_{ij},\qquad
   F_i(\psi(v))/i=v^i/i+\sum_{j\ge1}\gamma_{ij} v^{-j},
$$
where $F_i$ are the Faber polynomials. We use the coordinate vectors $e_j$ on $\ell^2(\mathbb N_{>0})$. Put $D=2^n$.

For every $c\in M\setminus\{-2\}$, every fixed $p\ge1$ and $h\in\mathbb Z$, we have
$$
  \boxed{\displaystyle
    \lim_{D\to\infty}
    \left\| S e_{Dp+h}-\sum_{q\ge1} S_{qp} e_{Dq-h}\right\|_2=0 .}     \tag{1}
$$
Thus there is no loss of norm to other indices. The case $h=0$ is exact at every level by $F_{2p}=F_p\circ f_c$ and the functional equation of $\psi$. At $c=-2$ we have $\psi(v)=v+v^{-1}$, so $S=I$ and the norm for nonzero $h$ is $\sqrt2$. There is no assumption in (1) about the area of the filled Julia set.

## 1. The angular coordinate as a physical function

We use the classical fact that the radial landing map
$L(t)=\psi^*(\exp(2\pi i t))$ is injective on a set of full measure in $\mathbb R/\mathbb Z$, provided $c\ne-2$. See [Zdunik, On biaccessible points in Julia sets of polynomials](https://doi.org/10.4064/fm-163-3-277-286). Here is also a direct argument for the needed quadratic case.

Use the full-measure Borel set of radial landings. No one point has a positive measure of angles by boundary uniqueness for bounded holomorphic functions, applied after inversion and removal of the pole. Distinct pairs landing at different points cannot interlace on the circle by the separation of two landing rays with a common end. Consequently only countably many landing points have three or more angles, by taking disjoint open triangles in the disk. Ignore their angles, and those landing at zero.

If a positive measure of angles had a partner, almost every angle would have exactly one. Indeed doubling sends a pair to a pair unless the two angles are antipodal, in which case oddness forces landing at zero. Use ergodicity and preservation of measure. The set of paired angles is measurable as a projection of a Borel set, and after the countable exceptions the partner map $T$ is measurable by the Borel injection theorem applied to that graph. We have
$$
        T(2t)=2T(t),\qquad T(t+1/2)=T(t)+1/2
                 \qquad\text{almost everywhere}.
$$
The second identity follows also from oddness. Hence $T$ preserves normalized arc measure. Odd Fourier coefficients of its pushforward vanish by the second identity, and the coefficient at an even index reduces by the first identity to the one at half that index.

Cover the paired angles by countably many measurable sets $I\cap T^{-1}I'$ with $I,I'$ disjoint open arcs. On each set $E$ in this cover, $T$ is strictly decreasing in those arc coordinates. For almost every $t\in E$ the relative difference quotient along $E$ tends to $-1$. Indeed $T$ is an involution preserving measure, and the measure of $E$ between two of its points equals the measure of $T(E)$ between their images. Use density at both points $t,T(t)$ and continuity relative to $E$ except for the at most countably many jumps.

Fix rational $h$. For $t$ uniform, the difference
$$
         T(2^n t+h)-T(2^nt)
              =2^n\big(T(t+2^{-n}h)-T(t)\big)
$$
converges to $-h$ in probability on the circle. To see this, use a finite subcover up to arbitrarily small measure. For each of these sets, translation continuity in $L^1$ makes the chance of leaving the set from within tend to zero. Apply the relative difference quotients. The law of the left side is independent of $n$, so $T(t+h)=T(t)-h$ almost everywhere. Invariance under rational translations gives $T(t)=b-t$ almost everywhere, and doubling forces $b=0$. The Fourier coefficients of $L(t)=L(-t)$ then give $\psi(v)=v+1/v$ by oddness and normalization, forcing $c=-2$.

Therefore for every $\epsilon>0$ one can choose a smooth compactly supported complex function $g$ on the plane, $|g|\le1$, with
$$
       \|g(L(t))-\exp(2\pi i h t)\|_{L^2(dt)}<\epsilon.              \tag{2}
$$
For example restrict $L$ to a compact set of injectivity and continuity of arbitrarily large measure, extend continuously to the plane with values in the closed disk and smooth after a cutoff.

## 2. Moving the multiplier across the Beurling transform

Write $\Omega=\mathbb C\setminus K_c$, $\Phi=\psi^{-1}$, $dm=dA/\pi$, and set
$$
  H e_k=H_k=\mathbf1_\Omega \sqrt k\,\Phi'\Phi^{-k-1}.
$$
Thus $H$ is an isometry to $L^2(dm)$, and for the Beurling transform $\mathcal B=\partial\bar\partial^{-1}$,
$$
        \mathbf1_\Omega \mathcal B \overline{H_k}= H S e_k .         \tag{3}
$$
For completeness, take the potential $-F_k(z)/\sqrt{k}$ on and inside the equipotential $|v|=R>1$. In exterior coordinates extend it by
$$
         -R^{2k}\bar v^{-k}/\sqrt k
                     -\sum_{l\ge1}S_{lk}v^{-l}/\sqrt l.
$$
The traces agree, and $\partial$ and $\bar\partial$ of this continuous potential are related by $\mathcal B$ by cutoff at infinity. The latter derivative converges in $L^2$ to $\overline{H_k}$ as $R\downarrow1$, and the former gives the series in (3) on every strictly exterior subdomain, proving (3) including square summability. This also proves $\|S\|\le1$ by applying it to finite linear combinations. See [Response §2](Response.md) for the version in the parameter plane.

The commutator $g\mathcal B-\mathcal B g$ is compact. On $|z-w|<\delta$ its kernel is bounded by $C_g/|z-w|$, giving operator norm $O_g(\delta)$ there by the convolution inequality. On the remaining region the kernel is square integrable since one point has to be in a fixed compact set. Thus on the weakly null $\overline{H_k}$ this commutator tends to zero in norm for fixed $g$.

By (2), as $k\to\infty$,
$$
       \limsup\|g\overline{H_k}-\overline{H_{k+h}}\|_2\le\epsilon,
       \qquad
       \limsup\|g H_k-H_{k-h}\|_2\le\epsilon .
$$
Indeed the measure $|H_k|^2dm$ in exterior coordinates has uniform argument and radial density $2k r^{-2k-1}dr$ for $r>1$. Use radial convergence and note that $\sqrt{(k\pm h)/k}\,r^{\mp h}\to1$ in $L^2$ of this changing density by direct integration. Applying the first bound to $k=Dp$, (3) and compactness give
$$
      \limsup_D\|H S e_{Dp+h}-g H S e_{Dp}\|_2\le\epsilon .
$$
For $S e_{Dp}$ use the exact dyadic identity. Keep only $q\le Q$ in that identity and in (1), at cost bounded in total by $2(\sum_{q>Q}|S_{qp}|^2)^{1/2}$. The second bound costs at most $\epsilon\sqrt Q$ for the retained terms. First let $\epsilon\downarrow0$ at fixed $Q$, then $Q\to\infty$ to prove (1).

## 3. An angular function of growing frequency

The conclusion (1) holds also for **every integer sequence $h=o(D)$**. We will also obtain a continuous interpolation between dyadic ratios. The following uniform construction controls the cost of moving the multiplier.

For fixed $c\ne-2$, $\epsilon>0$ there are constants $C_\epsilon,\sigma_\epsilon>0$ such that for any $L=2^l$ and integer $h$ one can find a smooth $g$ with compact support, $|g|\le1$, satisfying
$$
 \begin{aligned}
    \int |\nabla g|^2\,dm&\le C_\epsilon L,\\
 |g(\psi(e^{u+2\pi i t}))-e^{2\pi i h t}|
          &\le 2\pi |h|/L
      \quad (0<u\le\sigma_\epsilon/L)
 \end{aligned}                                                      \tag{4}
$$
outside a single set of angles of measure $\le\epsilon$.

Here are details. In this section write $\mathcal L$ for the landing map and put $f=f_c$. Choose $K$ with $2^{1-K}<\epsilon/3$. Restrict the angles to a compact set of measure exceeding $1-\epsilon/3$ where landing is injective and continuous, the radial convergence uniform and the limiting images avoid the first $K$ points $f^i(0)$, $1\le i\le K$. Each angle there has an open interval $I$ of length less than one around it, a disk $U$ avoiding those $K$ points, and a height $\sigma>0$ such that

* the rays of all retained angles in $I$, from landing to that height, stay in $U$,
* the entire arc at that height over $I$ lies in $U$.

For the first property use uniform convergence and continuity on the compact set. For the second shrink $I$ after choosing $\sigma$. Take a finite cover and choose disjoint compact pieces $A_j$ within the respective intervals $I_j$ losing at most $\epsilon/3$ more measure. Thus the compact images $\mathcal L(A_j)$ are mutually disjoint. Choose smooth cutoffs $\chi_j$ between zero and one with disjoint compact supports in the respective $U_j$, equal to one near these compact images. The disks themselves can overlap. Take $\sigma_\epsilon$ positive and small enough that the retained rays through this common height are still in the regions with cutoff one, and $\sigma_\epsilon\le\min_j\sigma_j$.

Over each $U_j$ at least $(1-2^{1-K})L$ inverse branches of $f^l$ are univalent. At each inverse step $k$ the images of the surviving branches are disjoint and simply connected. At most one contains $c$, and dropping it costs at most $2^{1-k}$ of all final branches. No failures are possible for $k\le K$ by the excluded values. This argument also covers repeated postcritical values.

On the univalent sheets the arc at height $\sigma_j$ lifts to arcs at height $\sigma_j/L$ with angles $(I_j+k)/L$. This is the exact conjugacy to powering, using real lifts of the intervals. Each sheet gets a different $k$ modulo $L$. On that sheet use
$$
            g(z)=\chi_j(f^l(z))\exp(2\pi i h(t_j+k)/L)
$$
for a fixed $t_j\in I_j$. Take zero elsewhere. The supports are disjoint, each term is smooth through its support boundary, and the energy per sheet equals the cutoff energy by conformal invariance. Continuing along the rays from the arc down to the small common height proves the angle estimate for the whole lifted piece. For each $j$ at most $2^{1-K}$ of the lifts of $A_j$ were lost, proving (4).

## 4. The uniform shift

Let $\mathcal U_k$ be the limiting potential from §2. It is $-F_k/\sqrt k$ on $K_c$ and takes the exterior form
$$
   \mathcal U_k(\psi(v))
       =\frac{v^k-\bar v^{-k}-F_k(\psi(v))}{\sqrt k}.
$$
Directly from the boundary maximum principle for the negative Laurent part and boundedness of $F_k$ on the compact set,
$$
     \|\mathcal U_k\|_\infty
          \le (2+\|F_k\|_{K_c})/\sqrt k .
$$
Indeed at height approaching zero the supremum of $|F_k|$ is at most $\|F_k\|_{K_c}+o(1)$ by continuity. The potentials of §2 converge locally in $L^2$, with both first derivatives converging globally in $L^2$, by the same calculation and uniform boundedness for fixed $k$ near the boundary.

Apply $\partial=\mathcal B\bar\partial$ to $g\mathcal U_k$. By the product rule and (4),
$$
 \|(g\mathcal B-\mathcal B g)\overline{H_k}\|_2
     \le C\|\nabla g\|_2\|\mathcal U_k\|_\infty
     \le C_\epsilon'\sqrt{L/k}\,(2+\|F_k\|_{K_c}).                  \tag{5}
$$
Also for $|h|\le k/2$,
$$
 \|g\overline{H_k}-\overline{H_{k+h}}\|_2+\|g H_k-H_{k-h}\|_2
 \le C\big(\sqrt\epsilon+ |h|/L + |h|/k + e^{-k\sigma_\epsilon/L}\big).
                                                                         \tag{6}
$$
Indeed the tail probability above height $\sigma_\epsilon/L$ is $e^{-2k\sigma_\epsilon/L}$ and the radial factor comparison in §2 now has error $O(|h|/k)$.

Take $k=Dp$ with $p$ fixed. Since $F_{Dp}=F_p\circ f^n$ the supremum in (5) is independent of $D$. Choose $L$ dyadic with $|h|/L\to0$ and $L/D\to0$ whenever $h=o(D)$. Now (5) tends to zero and (6) costs at most $C\sqrt\epsilon$ in the limit. The finite-$Q$ argument of §2 gives (1) for all such shifts.

## 5. A continuous function on each dyadic line

Let $\Lambda=\mathbb Z[1/2]$ and let $b\in\Lambda$ be positive. For $0<x<b$ in $\Lambda$ put
$$
             U_b(x;c)=S_{Dx,D(b-x)}(c)
$$
using any power of two clearing denominators. This is independent of the choice by the dynamical equation. We claim it extends **continuously on $(0,b)$**. No claim is made at either end. For $c=-2$ continuity fails at the midpoint.

### 5.1. One Faber bound

We need only $\|F_j\|_{K_c}=o(\sqrt j)$, a classical estimate of Kövari and Pommerenke (see [the statement in Satz 2.30](https://www.math.uni-sb.de/ag/speicher/mai/MasterThesis.pdf#page=44)). We include an alternative justification from [ThinLevels](ThinLevels.md).

With $r=e^t$, $t>0$ small and normalized arc measure $d\sigma$, we have
$$
         t\int|\psi'(r e^{i\theta})|^2\,d\sigma\le C,\qquad
         \int|\psi'(r e^{i\theta})|\,d\sigma
                           \le C t^{-1/2+\eta}                       \tag{7}
$$
for some $\eta>0$. The first bound follows by thickening rays out to height $2t$ and applying distortion, since this collar maps into a bounded disk. For the second split according to $t|\psi'|\le t^{1/4}$. On the complementary part the first bound gives $O(t^{-1/4})$ in the first absolute moment.

On the small part, thicken as before. The thickened set has $g_c\ge t$ and distance at most $C t^{1/4}$ to $K_c$ by the gradient estimate for positive harmonic functions. Apply the proof of ThinLevels (1) with $K=K_c$, the Green function $g_c$, $N=\log(1/t)$ and $s=N/4-O(1)$. To check its use here, the preliminary upper restriction on $s$ is automatic, so no inner disk is required. All maximizing points in the holes argument have $|y|<5/2$ since $K_c$ lies in the disk of radius two. Thus $g_c(y)\le\log(|y|+2)<\pi/2$ by the escape estimate. The rest of the holes and entropy proof there applies unchanged. The area is $O(t^{2\eta})$ for some $0<\eta\le1/4$. Use the first estimate restricted to these angles and Cauchy–Schwarz to obtain (7).

For $z\in K_c$ the map $Y(\xi)=1/(\psi(1/\xi)-z)$ is univalent and normalized on the disk. Its $1/4$ integral mean is bounded uniformly. Indeed by Green's formula its circular mean of $|Y|^\alpha$, $\alpha=1/4$, at any smaller radius is bounded by a constant times
$$
        \int_{\mathbb D}|Y|^{\alpha-2}|Y'|^2 \log(1/|\xi|)\,dm_\xi .
$$
Near zero use distortion. On $|\xi|>1/2$ we have $|Y|\ge c_0>0$ and $\log(1/|\xi|)\le C |Y|^{-1/2}$ by growth. Changing to the $Y$ variable proves the uniform bound.

Moreover
$$
    \int_{|v|=e^t} \left|\frac{\psi'(v)}{\psi(v)-z}\right|^2d\sigma(v)
                      \le C t^{-1}\log(1/t).
$$
Apply the submean inequality on disks of radius $t/4$, integrate their centers, then change variables by $\psi$ on the enlarged annulus. The resulting integral before the factor $C/t$ is bounded by integrating $1/|w-z|^2$ from distance $c_1 t^2$ to a constant. The lower distance follows from the growth estimate for $Y$.

Take $t=1/j$. The circular integral of $|\psi'/(\psi-z)|$ where $|\psi-z|\ge t^{\eta/2}$ is $O(t^{-1/2+\eta/2})$ by (7). On the remaining set its bound is $O(t^{-1/2+\eta/16}\sqrt{\log(1/t)})$ by Cauchy–Schwarz and the $1/4$ integral mean. Now $F_j(z)$ is the coefficient of $v^{-j-1}$ in $\psi'(v)/(\psi(v)-z)$, giving the required estimate.

### 5.2. Comparing two grids

For dyadic $D$, integers $|h|\le D$, and $p,q$ tending to infinity,
$$
 \sup_{D,\, |h|\le D}|S_{Dp+h,Dq-h}-S_{p,q}|\longrightarrow0.       \tag{8}
$$
To see this take $L=R D$ for a large fixed power of two $R$. In the matrix element from (3) replace $\overline{H_{Dp+h}}$ by $g\overline{H_{Dp}}$ and move $g$ across the transform. The commutator costs at most
$$
        C_\epsilon'\sqrt{R/p}\,(2+\|F_p\|_{K_c})=o(1)
$$
by (5) and §5.1. In the resulting pairing with $H_{Dq-h}$ use $\bar g H_{Dq-h}\approx H_{Dq}$, by (6) for $-h$ and $\bar g$. The two errors from (6) are bounded in the limit by $C(\sqrt\epsilon+1/R)$. The remaining entry is exactly $S_{p,q}$. This proves (8).

For dyadic points $x,y$ inside a fixed compact subinterval of $(0,b)$ with $|x-y|\le 1/M$, take $M$ a large power of two clearing $b$. Round each down to that mesh. The rounded points are equal or adjacent. Comparing each original point with its rounded point uses (8) at the common refinement $M D$, with $p$ and $q$ equal to the two integer coordinates of the mesh point. Comparing adjacent mesh points uses $D=1$ in (8). All three differences tend uniformly to zero. This proves the continuous extension.

## 6. An exact integral

The continuous functions include all entries of the original operator. They have the symmetries
$$
 U_{2b}(2x;c)=U_b(x;c),\qquad U_b(b-x;c)=U_b(x;c).
$$
Write $b=2^r q$, $r\in\mathbb Z$, $q$ positive and odd. Then
$$
 \boxed{\displaystyle
  -\int_0^b \frac{U_b(x;c)}{\sqrt{x(b-x)}}\,dx
       =\sum_{j\ge0}\frac{F_q(P_j(c))}{2^{j+1} q},
       \qquad P_j=f^j(c) .}                                        \tag{9}
$$
Here $F_q$ is the dynamical Faber polynomial at parameter $c$. Thus for instance $U_2(1;c)=-c/2$, while the integral at $b=2$ uses the full critical orbit.

Indeed $|U_b|\le1$ by (3), so that Riemann sums over $x=i/D$, $0<i<Db$, converge in (9). The two endpoint tails are $O_b(\sqrt\delta)$ within distance $\delta$, also for the sums by comparison with $\sum_{i\le D\delta}i^{-1/2}$. Before the minus sign each sum equals
$$
     \sum_{i=1}^{Db-1}\gamma_{i,Db-i}
             =-[v^{-Db}]\log\psi'(v),
$$
by taking the diagonal of the Grunsky logarithm. This uses
$$
  \log\frac{\psi(v)-\psi(w)}{v-w}
           =-\sum_{i,j\ge1}\gamma_{ij}v^{-i} w^{-j},
$$
obtained by expanding first at $v=\infty$ with the Faber generating function.

The functional equation gives
$$
 \log\psi'(v)=\log\psi'(v^2)-\log(\psi(v)/v),\qquad
 -\log(\psi(v)/v)=\sum_{k\ge1}\frac{F_k(c)}{2k}v^{-2k}.
$$
For $Db=2^a q$, $a\ge1$, the coefficient in question is therefore the sum in (9) over $0\le j<a$. Use $F_{2^j q}=F_q\circ f^j$ and pass to the limit, justified by boundedness on $K_c$. At $c=-2$ the function defined on the grid is the indicator of the midpoint. Its integral is zero, as is the orbit expression because the orbit goes from $-2$ to $2$ and $F_q$ is odd.

For almost every harmonic parameter the matrix $S$ is unitary by [AtOne](AtOne.md#orthogonality-on-the-dynamical-fibers). If $x>0$ is dyadic, then
$$
           \sum_{b\in\Lambda,\ b>x}|U_b(x;c)|^2=1 .
$$
Indeed clear the denominator of $x$ first. Every further refinement introduces only zero entries since $S_{ij}=0$ when $i$ and $j$ have different powers of two as exact divisors. For arbitrary positive $x$, continuity gives the upper bound one by first taking any finite subset of that sum.

## 7. No loss on the non-dyadic grids

Assume now $c\ne-2$ and that $\psi_c$ extends continuously to the unit circle. This holds for harmonic-almost every $c$ by [LandingRegular](LandingRegular.md). We prove
$$
   \sup_{\substack{D\text{ a power of two}\\ |h|\le D}}
   \left\|S e_{Dp+h}-
        \sum_{q\ge1,\ Dq>h} S_{qp}\,e_{Dq-h}\right\|_2
                           \longrightarrow0\quad(p\to\infty).        \tag{10}
$$
Unlike (1) the shift here may be a fixed fraction of the spacing between the unshifted outputs.

First refine (4). Since the landing map is continuous, in that proof choose the compact angular pieces entirely among angles with singleton fibers. If $I_j$ is as in §3, then the compact image of the complement of $I_j$ misses $\mathcal L(A_j)$. Shrink the support of $\chi_j$ around the latter set. By uniform convergence at small heights any ray hitting that support there must belong to $I_j$. In making the original intervals and disks one can now require the **full closed rectangle** over $I_j$ up to $\sigma_j$ to map into $U_j$, by continuity. Use cutoffs pulled back to all the good sheets selected in §3. This gives a real function $\chi$ by omitting the phases and satisfies $0\le\chi\le1$, $|g|=\chi$. Then for every angle $t$ and $0<u\le\sigma_\epsilon/L$,
$$
  |g(\psi(e^{u+2\pi i t}))-
          \chi(\psi(e^{u+2\pi i t}))e^{2\pi i ht}|\le2\pi |h|/L .
$$
Indeed above each base support the lifted rectangle identifies the angular sheet even at angles outside the compact pieces. Also $\chi=1$ throughout the retained parts of these thin collars, of angular measure at least $1-\epsilon$. Its energy satisfies the first inequality of (4).

Take $L=RD$ as in §5.2, with $R$ a fixed large power of two. Write $V=H S e_{Dp}$. Both commutator bounds (5) go to zero uniformly as $p\to\infty$. Using (3) and (6) gives
$$
 \begin{aligned}
   \|H S e_{Dp+h}-gV\|_2&\le C(\sqrt\epsilon+1/R)+o(1),\\
   \|(1-\chi)V\|_2&\le\|(1-\chi)\overline{H_{Dp}}\|_2+o(1)
                               \le\sqrt\epsilon+o(1).
 \end{aligned}                                                       \tag{11}
$$
Above the thin collar the squared norm of $V$ is exactly
$$
          \sum_{q\ge1}|S_{qp}|^2e^{-2q\sigma_\epsilon/R}=o(1)
$$
by angular orthogonality and $S_{qp}\to0$ for each fixed $q$. In (11) one can therefore replace $gV$ by $e^{2\pi i ht}V$ in exterior coordinates with extra cost $\sqrt\epsilon+2\pi/R+o(1)$.

Finally compare $e^{2\pi i ht}H_{Dq}$ with $H_{Dq-h}$ on $q\ge2$. The errors are orthogonal in $q$ since the angular factors differ after removal of the common $\Phi'$. Their individual norms are $O(1/q)$ by the radial integral in §2. So their combined error tends to zero, and the $q=1$ term can be dropped since $S_{1p}\to0$. This proves (10) after letting $R\to\infty$ and $\epsilon\to0$.

Now view $U(x)=(U_b(x;c))_{b\in\Lambda}$ on positive dyadic $x$, assigning zero when $b\le x$. On compact positive intervals, the mesh argument of §5.2 works **in $\ell^2(\Lambda)$** by (10). In fact at the rounded point $p/M$ the only possible outputs occur at $b=(p+q)/M$, and at the new input $(pD+h)/(MD)$ their predicted output indices are exactly $qD-h$. Use rounding down, so $0\le h<D$ and no positive output is dropped. For adjacent coarse points one uses $h=D=1$ and the missing term has size $|S_{1p}|=o(1)$. Thus $U$ extends norm continuously to all $x>0$ and its entries for $b\le x$ are still zero, including at $b=x$ by continuity. In particular $U_b$ extends to both ends with value zero, by symmetry.

If also $m(K_c)=0$ then $S$ is unitary by the mixed Faber area theorem and symmetry. Hence
$$
             \boxed{\displaystyle
             \sum_{b\in\Lambda,\ b>x}|U_b(x;c)|^2=1
                         \quad\text{for every }x>0 .}                \tag{12}
$$

More generally, if $a\in\Lambda$ with $x,x+a>0$ then
$$
   \sum_{b\in\Lambda} U_b(x;c)\overline{U_{b+a}(x+a;c)}
                                  =\mathbf1_{a=0}.
$$
This is column orthogonality at dyadic inputs and follows everywhere by norm continuity. Thus on each coset of $\Lambda$, restricted to positive indices, these entries, at row $b-x$ and column $x$, give a unitary matrix to the opposite coset. Indeed by symmetry the rows satisfy the same condition.

## 8. An evaluated norm

Under the hypotheses of (12) put $V_q(x)=U_q(x;c)/\sqrt{x(q-x)}$, $0<x<q$. There is an exact sum
$$
      \boxed{\displaystyle
         \sum_{q\ {\rm odd}>0} q\int_0^q |V_q(x)|^2 dx=2\log 2 .}    \tag{13}
$$
Indeed integrate (12) over $1\le x<2$ against $dx/x$. For each $b=2^j q$ change variables to $2^{-j}x$ and use the scaling symmetry. Summing over all integers $j$ tiles the positive half-line, giving $\sum_q\int_0^q |U_q(x;c)|^2 dx/x=\log2$. Adding the reflected formula proves (13).

## 9. Reconstructing the profiles from the logarithmic derivative

For every positive dyadic $b$ let $g_b$ be the orbit sum on the right of (9), depending only on the odd part of $b$. Put $V_b(x)=U_b(x;c)/\sqrt{x(b-x)}$. The following identity is understood coefficientwise in Taylor order at $t=0$. Use $Z^a Z^d=Z^{a+d}$ for positive dyadic exponents. Then
$$
 \begin{aligned}
 -\int_0^b V_b(x)\exp(t(x-b/2))\,dx
  &=g_b+[Z^b]\log\left(\int_{-1/2}^{1/2}
          \exp\left(\sum_{a>0} (\exp(tsa)-1)g_a Z^a\right)ds\right).
 \end{aligned}                                                       \tag{14}
$$
All sums inside any fixed Taylor coefficient at $Z^b$ are absolutely convergent. The undifferenced sum of the $g_a Z^a$ alone would have infinitely many repeats near zero. Formula (14) gives every polynomial moment and hence determines the integrable density uniquely, including all interior values by continuity at $c\ne-2$.

Indeed take $D$ dyadic with $Db$ integral and use the divided difference
$$
 \log\frac{\psi(v e^{t/(2D)})-\psi(v e^{-t/(2D)})}
               {v(e^{t/(2D)}-e^{-t/(2D)})}.
$$
Its coefficient of $v^{-Db}$ tends to the left side by symmetry and the same Riemann sums as in §6, including after every fixed Taylor differentiation. On the other hand integrating the first derivative along this path gives
$$
  \log\psi'(v)+\log\int_{-1/2}^{1/2}
     \exp\left(-ts/D+\sum_{k\ge1}(\exp(tsk/D)-1)\ell_k v^{-k}\right)ds
           -\log\int_{-1/2}^{1/2} e^{-ts/D}ds ,
$$
where $\ell_k=[v^{-k}]\log\psi'(v)$, using $s\mapsto-s$. For fixed $a$, $\ell_{Da}\to g_a$ by §6.

To justify all products, first note the uniform estimate
$$
          \sum_{q\le Y}|F_q(z)|^2/q\le C\log(2Y)
                 \qquad(z\in K_c,\quad Y\ge1).
$$
Take the Dirichlet integral of $\log((\psi(v)-z)/v)$ on $e^{1/Y}<|v|<e^3$. Its expansion has coefficients $-F_q(z)/q$ at $v^{-q}$, so the first $Y$ terms give the stated sum up to absolute factors. For the upper bound change variables in the derivative term $\psi'/(\psi-z)$. The image lies between distances $c_0 Y^{-2}$ and a constant from $z$ by §5.1. The other derivative term $1/v$ has bounded integral of its square.

Hence for $l_q=g_q$ or $\ell_{2^r q}$ with fixed $r\ge0$,
$$
       \sum_{q\le Y,\ q\ {\rm odd}} q|l_q|^2\le C\log(2Y),
$$
by averaging at the orbit points with weights $2^{-j-1}$. On a denominator level $a=q2^{-n}\in(0,b]$ with odd $q$, $n\ge0$, the entries $a|g_a|$ have squared sum $O_b(2^{-n}(1+n))$ and absolute sum $O_b(\sqrt{1+n})$. So do $a|\ell_{Da}|$ with missing coefficients set to zero. There are only a bounded number of possible negative levels at fixed $b$.

In a product with $m$ positive frequencies adding to $b$, let $n$ be the largest denominator level. If it exceeds the level of $b$, at least two entries have this level by parity. For fixed other entries their convolution at the required sum costs $O_b(2^{-n}(1+n))$ by Cauchy–Schwarz. Each other entry costs $O_b((1+n)^{3/2})$ after summing all allowed levels. Every positive frequency contributes at least one power of itself, by the exponential difference in (14). Extra powers are bounded at fixed order.
 The resulting bounds sum over $n$, uniformly in $D,c$. Passing to the limit proves (14).

## 10. The missing variance

Use ordinary Legendre polynomials $\mathsf P_j$ with $\mathsf P_j(1)=1$ and put
$$
      M_{q,j}(c)=\int_0^q V_q(x)\mathsf P_{2j}(2x/q-1)\,dx
               \qquad(q>0\text{ odd},\quad j\ge0).
$$
The first two terms, by (14), are
$$
          M_{q,0}=-g_q,\qquad M_{q,1}=-\frac1{2q^2}
                         \sum_{0<a<q}a(q-a)g_a g_{q-a}.
$$
For instance the centered second moment of $V_q$ equals
$-(q^2g_q+\sum_{0<a<q}a(q-a)g_ag_{q-a})/12$. All higher terms follow from (14). Under the hypotheses of (12), by (13), symmetry and orthogonality,
$$
 \boxed{\displaystyle
   \sum_{q\ {\rm odd}}\left(
       |g_q|^2+\frac54\left|\sum_{0<a<q}\frac{a(q-a)}{q^2}g_a g_{q-a}\right|^2
        +\sum_{j\ge2}(4j+1)|M_{q,j}|^2\right)=2\log 2 .}           \tag{15}
$$
For every $c\in M$ this holds with $\le$ in place of equality. Indeed for $c\ne-2$ the upper bound from §6 suffices for the tiling in §8. At $-2$ take the profile zero almost everywhere with the isolated midpoint as in §6.

There is a uniform strict gap at the first term alone,
$$
   \boxed{\displaystyle
        \max_{c\in M}\sum_{q\ {\rm odd}}|g_q(c)|^2<2\log2 .}         \tag{16}
$$
For $c\ne0,-2$, the continuous first profile has
$$
       V_1(1/2)=2\gamma_{11}=-c,\qquad
       V_1(1/4)=4\gamma_{13}=-c-c^2/2 .
$$
These follow from the first two negative coefficients of $\psi$ by squaring. Thus the projection on constants is strictly smaller in squared norm. At $0,-2$ the $g_q$ all vanish. Finally the tail beyond $Q$ in (16) is uniformly $O(Q^{-2\eta})$ for some $\eta>0$ by §5.1. Each $g_q$ is continuous on $M$ by uniform convergence of the orbit sum. Compactness proves (16).

In terms of radial boundary values, uniformly for $c\in M$,
$$
 \frac1N\int_0^1\left(\sum_{j=0}^{N-1}\log|L(2^j t)|\right)^2 dt
           =\frac12\sum_{q\ {\rm odd}}|g_q|^2+O(1/N).
$$
Indeed group the coefficients of $-\log(\psi(v)/v)$ at $v^{-2^{r+1}q}$ into vectors $a_r=(F_q(P_r(c))/(2^{r+1}q))_q$. Their norms decay geometrically even just by the uniform bound $\sup_{K_c}|F_q|\le C q^{1/2-\eta}$. Thus the complex traces exist in $L^2$. By real Parseval the left side is
$\frac12\sum_{r,s}(1-|r-s|/N)_+\langle a_r,a_s\rangle$.
Removing the weights gives the claimed error. This is the asymptotic variance of the centered log derivative for the dynamical harmonic measure.

## 11. Point evaluation and the parameter

The full moment vector
$$
             V(c)=(\sqrt{4j+1}\,M_{q,j}(c))_{q,j}
$$
is weakly continuous on $M$ and weakly holomorphic inside. Indeed (14) with its uniform convergence proves these assertions coordinatewise, and (15) gives a uniform norm bound. The vector vanishes both at $0$ and at $-2$.

By contrast, the point evaluation at $x=1/2$ in the first profile recovers $-c$ for every $c\ne-2$. For example, with $\widehat V_1(k)=\int_0^1 V_1(x)e^{-2\pi i kx}\,dx$,
$$
          -c=\lim_{n\to\infty}\sum_{|k|\le n}
             (1-|k|/(n+1))(-1)^k\,\widehat V_1(k).
$$
This follows by Fejér convergence at the interior continuity point. These linear functionals have unbounded norms. There is **no** sequence of uniformly bounded linear functionals on the moment space, even allowing arbitrary additive constants, recovering $c$ in measure for the harmonic measure of $M$.

Indeed the additive constants would necessarily be bounded. Take a subsequence converging almost everywhere to the desired function, then a further subsequence with convergent constants and weakly convergent coefficient vectors. The pointwise limit on all of $M$ is continuous there and holomorphic in its interior. By the full support of harmonic measure it equals $c$ on $\partial M$, hence on $M$ by the maximum principle. But it has identical values at $0$ and $-2$, a contradiction. The same proof works after adjoining any fixed finite list of tensor powers of the vector.

This explains why the evaluated norm of all the moments does not by itself control the point recovery followed by a frequency weight. See [ParameterBands §5](ParameterBands.md) for the weighted calculation with the parameter map.
