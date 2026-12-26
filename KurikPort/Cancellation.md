# A finite cancellation proof for the parameter scale

26 December 2026 UTC. [The contraction theorem](KB/RateAllLevels.lean) and [exponential decay](KB/RateExponential.lean) are proved in Lean. The account below records the mathematical argument. The formal proof uses the local version of the branch construction described at the end. Assume the physical partitions of [the bounded-return argument](Backward.md) at a fixed c. Only their numerical geometry, compact connected pieces, and exact forward images are used here. No invariant-field theorem, differentiable holomorphic motion, parameter holonomy, or straightening differential is assumed.

## 1. Test the velocities with rational quadratic differentials

Write f(z)=z²+c, x_j=f^j(0), v_j=∂_c x_j. Let E_n={x_j | 0≤j<p_n}. The marks are distinct by separation. Put
$$
 Q(z)=\sum_{j<p_n}a_j/(z-x_j),\quad \sum a_j=\sum x_j a_j=0,\quad
 L(Q)=\sum a_j v_j.
$$
These are integrable for area. Push complex quadratic differentials forward by summing $Q(z)/f'(z)^2$ over the two roots. The norm is $N(Q)=\int |Q|$ and the triangle inequality gives $N(f_*Q)\le N(Q)$, also for measurable restrictions. A pole at 0 is killed. A term with pole $x\ne0$ gives
$$
 \frac1{2x}\big((w-f(x))^{-1}-(w-c)^{-1}\big).
$$
The new moment constraints follow immediately. The pairing is preserved because $v_0=0,v_1=1,v_{j+1}=2x_jv_j+1$. Thus $f_*^tQ$ has the same pairing and lies supported on $E_{n+h}$ in the sense of poles when $0\le t\le p_{n+h}-p_n$.

**[Uniform contraction](KB/RateAllLevels.lean).** There exist h and $\kappa<1$ such that
$$
 N((f^{p_{n+h}-p_n})_*Q)\le\kappa N(Q)
$$
for every n and every such Q. This is a uniform loss over a bounded number of renormalization levels. The length of the ordinary iterate depends on n.

**Consequence.** Use just one starting differential, with residues
$$
 (x_1-x_2,\ x_2,\ -x_1)
$$
at $0,x_1,x_2$. Its two moments vanish and its pairing is $x_2-x_1(2c+1)=-c^2\ne0$. Fix $n_0$ with $p_{n_0}\ge3$. For $n=n_0+jh$, the push by $p_n-p_{n_0}$ has norm at most $\kappa^j N(Q)$ by iterating the claim. The pairing is unchanged.

For the radii $\rho_n$ of [the parameter argument](Backward.md), Cauchy's estimate gives
$$
 |v_i-v_j|\le |x_i-x_j|/(4\rho_n),\quad i,j<p_n.
$$
Extend each real coordinate of the velocity assignment to the plane with the same Lipschitz constant by taking the minimum of the finitely many cones. Smooth by convolution. The resulting field V has $\|\bar\partial V\|_\infty\le C/\rho_n$ and at most linear growth. Cauchy–Green for the product of V with any such differential P of residues $a_j$ on $E_n$ gives
$$
 \pi\left|\sum a_j V(x_j)\right|\le (C/\rho_n)N(P).
$$
The outer circle contribution vanishes by $P=O(|z|^{-3})$. The inner circles around the poles give the indicated sum. Let the smoothing scale tend to zero on this finite set. Apply the estimate to the pushed differential. This proves $\rho_{n_0+jh}\le C N(Q)\kappa^j/(\pi |c|^2)$. The radii are nonincreasing so $e^{\alpha n}\rho_n\to0$ for sufficiently small $\alpha>0$. No derivative of a quasiconformal map is required.

## 2. Choose one visible part of a nearly isometric differential

Suppose the claim fails. Take $n_i\ge0$, $h_i\to\infty$, $T_i=p_{n_i+h_i}-p_{n_i}$ and $Q_i$ of norm 1 such that $N((f^{T_i})_*Q_i)\to1$. Let $\sigma_i$ be the conjugate unit phase of the terminal differential (zero at zeros) and pull it back to time t by the remaining $T_i-t$ steps, using the factor $\overline{g'}/g'$ for a pullback by g. Write $\sigma_{i,t}$ for this function at time t. Then
$$
 D_i=|Q_i|-\Re(Q_i\sigma_{i,0})\ge0,\qquad \int D_i=1-N((f^{T_i})_*Q_i)\to0.
$$
This is just change of variables with multiplicities. For any two disjoint inverse branches $u_i,v_i$ of the same $f^t$ over a disk, the integral of
$$
 |A_i|+|B_i|-|A_i+B_i|,\quad
 A_i=(Q_i\circ u_i)(u_i')^2,\quad B_i=(Q_i\circ v_i)(v_i')^2,
$$
is bounded by the integral of $D_i$ on their two images. Indeed on both branches the same $\sigma_{i,t}$ multiplies the two pulled back terms when computing the real part. This estimate works for every $t\le T_i$ with the **same** error density at time 0.

Let $E=E_{n_i}$ and $d(x)=\operatorname{dist}(x,E)$. The probability $|Q_i|\,dA$ has at least half its mass on a fixed disk and outside every $B(x_j,\epsilon D_{n_i,j})$ for $j<p_{n_i}$ with a common small $\epsilon>0$. Indeed these inner disks, enlarged by a fixed large factor (as large as desired by choosing $\epsilon$ small), are pairwise disjoint by separation. For a holomorphic quadratic differential with at most a simple pole at the center of a disk the mass in a concentric disk of radius fraction t is at most t times the total. Integrate the increasing circular means of the absolute value after multiplying the coefficient by the centered variable. The outer tail has the same bound by inversion, since a quadratic differential of order $O(|z|^{-3})$ has at most a simple pole at infinity, and the poles lie in a fixed bounded disk.

For $R\ge2$ use
$$
 W_R(x)=\{z:|z-x|\le R d(x),\ d(z)\ge d(x)/R\}.
$$
Each fixed z with $d(z)>0$ has $\int_{\{x:z\in W_R(x)\}}dA(x)/d(x)^2\le C_R$ since $d(z)/(R+1)\le d(x)\le R d(z)$ and $|z-x|\le R^2d(z)$. Thus under the probability above
$$
 \mathbb E_x\left[\frac{\int_{W_R(x)} G}{d(x)^2 |Q_i(x)|}\right]\le C_R\int G
$$
for $G=|Q_i|$ and $G=D_i$.

Choose one observer $z_i$ on the good half of the mass with $0<|Q_i(z_i)|<\infty$ so that for every fixed integer $R\ge2$ the quantity inside the expectation is bounded for $G=|Q_i|$ and tends to zero for $G=D_i$. Sum the two quantities with weights $2^{-R}/C_R$, dividing the second by $\sqrt{\int D_i}+1/i$, and bound this sum by four times its mean. Write $d_i=d(z_i)$. In the coordinates $w=(z-z_i)/d_i$ pass to a local Hausdorff limit $E^*$ of the finite sets. Its distance from 0 is 1. It is totally disconnected. At each size s, group addresses by first crossing of diameter s, using the infinite partition even for finite marks. Each clump has diameter at most s and distinct clumps have separation at least $\delta s/A$ by separation at the split and the lower step bound. Chains of steps smaller than $\delta s/(2A)$ have diameter at most s, also in the limit. The complement of $E^*$ is connected by planar nonseparation for closed totally disconnected sets (the clumps give bounded clopen neighborhoods and one may add infinity).

On every compact subset of this complement
$$
 q_i(w)=Q_i(z_i+d_iw)/Q_i(z_i)
$$
is eventually holomorphic with uniformly bounded local area norm by taking R large. By the mean inequality and diagonal extraction it converges on compacta along a subsequence to a holomorphic q with $q(0)=1$. The defect $D_i(z_i+d_iw)/|Q_i(z_i)|$ tends to zero in local $L^1$ there. Thus q cannot vanish identically on any such disk. It suffices to produce conflicting inverse branches on one such patch. No control on its norms arbitrarily close to $E^*$ is required.

## 3. Regular inverse branches and a preimage of zero away from all poles

The nested separated sets identify the postcritical set P with the inverse limit of the residue classes by uniform shrinking and density of the orbit addresses. Write $b_s\in P$ for the address $-s$, so $f^s b_s=0$. For $p=p_m$ and $r=r_m$, $|b_p|$ and $|x_p|$ are both comparable to r since their residues differ from zero at level $m+1$. At phase 1, $D_{m,1}\asymp r^2$ by comparing $x_1$ and $x_{p+1}$, whose difference is $x_p^2$. Whenever $a\in P\cap X_{m,0}$ and $|a|\ge c_0r$ for fixed $c_0>0$, the distance of $-a$ from P is at least a fixed positive multiple of r. A point close to $-a$ must be in a different descendant at a fixed depth by decay, while squaring would force the images into the same descendant by separation in phase 1.

For $1\le j<p$, take the inverse branch of $f^{p-j}$ through a mark in phase j centered at its image in phase zero. It is univalent on a disk of radius $\eta r$, with fixed small $\eta>0$, since the critical values $x_1,\ldots,x_{p-j}$ lie in other phases. Its derivative in units r at the output and $D_{m,j}$ at the input is bounded above and below. Take a second mark in the same descendant of sufficiently large fixed depth but a different next child. Its output lies within a quarter of the disk radius. The connected input descendant maps into the disk so the inverse sends this second output to the specified input. Their two distances are comparable to the respective phase sizes by separation and the lower step bound. Apply Koebe.

For the regular tail from phase 1, these bounds and the initial squaring show that $f^p$ in central units has nondegenerate uniformly bounded holomorphic germs on fixed neighborhoods of 0 and of $b_p/r$, with local degrees two and one respectively in every limit. The same holds near $-b_p/r$ by evenness. These statements apply for $m\ge1$.

Let $x_{a_i}$ be nearest to the observer $z_i$. Choose $l_i\le n_i$ so $D_{l_i,a_i}\asymp d_i$ by the lower step bound, $D_{n_i,a_i}\le d_i/\epsilon$ and the fixed bounds on $d_i$ and the initial diameter. Use $j_i=a_i\bmod p_{l_i}$ and $s_i=r_{l_i}$. Take the inverse from the previous paragraph of the regular tail of length $t_i^0=p_{l_i}-j_i$ through $b_{t_i^0}$ over 0, or the identity with time zero for $j_i=0$. This gives univalent maps
$$
 U_i(w)=\frac{(f^{t_i^0})^{-1}(s_i w)-z_i}{d_i}
$$
on a fixed central disk, converging along a subsequence to a univalent U. Indeed $U_i(0)$ is bounded by the common phase and the derivative bounds apply. Extract a local Hausdorff limit of $P/s_i$ named $P^*$. Then $U(w)\notin E^*$ whenever $w\notin P^*$. If $U_i(w)$ approached a normalized mark, applying the forward map in the univalent charts would put its image near w, impossible by forward invariance of P.

Choose a large fixed offset J so $p=p_{l_i+J}$ has $b_p/s_i$ well inside this disk by decay. Then, for each sufficiently large fixed $k>J$ set $p'=p_{l_i+k}$. The points
$$
 w_{i,k}=-b_{p+p'}/s_i
$$
converge after simultaneous extraction to distinct points $w_k$ accumulating at $w_\infty=\lim(-b_p/s_i)$. Indeed the addresses agree down to level $l_i+k$ and differ at the next, with all fixed-offset lower bounds strictly positive in units $s_i$. These points and their accumulation point have positive clearance from $P^*$ by the negative-mark estimate. The maps $f^{p+p'}$ in central units send $w_{i,k}$ to 0 by a regular branch with nondegenerate limit for each fixed k. First use $f^p$ near $-b_p$, where the input is sufficiently close by decay, and then $f^{p'}$ near $b_{p'}$. All changes of scale are bounded for fixed offsets.

Since q has isolated zeros on the complement of $E^*$, choose one fixed k with $q(U(w_k))\ne0$. Composing the regular inverse just obtained with $U_i$ gives a univalent branch $V_i$ over a fixed disk about 0 (central units). Its output is in observer units and it takes 0 to a point converging to $U(w_k)$. Its time $t_i=t_i^0+p+p'$ is bounded by a fixed multiple of $p_{n_i}$. On a smaller closed disk $V_i$ converge to a univalent V with image avoiding $E^*$ and
$$
 J=(q\circ V)(V')^2
$$
holomorphic and nowhere zero.

## 4. One ramified branch and one ordinary branch

Let $\epsilon_i$ be the integral of the normalized defect on a fixed compact disk K in the complement of $E^*$ containing $V(0)$ in its interior. For a smaller input disk $V_i$ maps into K eventually. Choose $L_i\to\infty$ slowly enough that $2L_i\le h_i$ and $A^{2L_i}\epsilon_i\to0$, increasing the step constant A to at least 2 as necessary. Put
$$
 m=l_i+L_i,\qquad p=p_m,\qquad r=r_m,\qquad\theta_i=r/s_i.
$$
The depth upper bound gives $\theta_i\to0$, while $\theta_i\ge A^{-L_i}$ gives $\epsilon_i/\theta_i^2\to0$. The time $t_i+p+1$ is at most $5p_{n_i+L_i}$, less than $T_i$ eventually by doubling.

Write $a_i=x_p/r$ and take $a_i\to a\ne0$ along a subsequence. The critical values of $f^{p-1}$ in units r avoid disks of fixed radius at $a_i$ by phase separation and at $-a_i$ by the negative-mark estimate. Their local limit is totally disconnected by the chain bound of §2. Join a to $-a$ by a simple polygonal arc in its complement and choose a bounded simply connected neighborhood with closure there. All late critical-value sets in units r miss the closure. The inverse branch $\psi_i$ taking $x_p$ to c exists over the corresponding domain in physical coordinates. Thus
$$
 \Psi_i(u)=(\psi_i(ru)-c)/r^2
$$
is univalent, vanishes at $a_i$ and has derivative there bounded above and away from zero by the regular tail estimate in phase 1. Extract a univalent limit $\Psi$ by Koebe along compact chains. It has a simple zero at a and $\Psi(-a)\ne0$.

Take a small disk about a such that its reflection lies in the same domain, and a smaller open disk B with closure in the first disk missing a. On B both $\Psi_i(u)$ and $\Psi_i(-u)$ have analytic square roots eventually. The two branches
$$
 X_i(u)=V_i(\theta_i\sqrt{\Psi_i(u)}),\qquad Y_i(u)=V_i(\theta_i\sqrt{\Psi_i(-u)})
$$
map into K by $\theta_i\to0$. Their physical inputs map under $f^{t_i+p}$ to $ru$ and $-ru$, hence in one more step to $c+r^2u^2$. This target coordinate is injective on B. The images of the branches are disjoint.

Divide the loss estimate of §2 by $|Q_i(z_i)|d_i^2\theta_i^2$ and use the preceding target coordinate. The right side is at most $\epsilon_i/\theta_i^2\to0$. On compact subdisks the two terms in the triangle inequality converge after dropping a common unit phase to
$$
 \frac{J(0)}4\frac{\Psi'(u)^2}{\Psi(u)},\qquad
 \frac{J(0)}4\frac{\Psi'(-u)^2}{\Psi(-u)} .
$$
Here $J(0)\ne0$ is the value from the regular branch in §3, independent of the square-root choices. The loss is continuous and nonnegative, hence zero everywhere in B. The ratio is positive real and holomorphic, hence constant $\lambda$. Clearing denominators gives
$$
 \Psi'(u)^2\Psi(-u)=\lambda\Psi'(-u)^2\Psi(u).
$$
The identity extends through a, where its left side is nonzero and the right side is zero. This contradiction proves contraction. The slow choice of $L_i$ avoids any uniform choice of inverse paths over all depth offsets.

## 5. Implementation in Lean

The [formal proof](KB/RateContradiction.lean) uses two local coordinates in §4. A [finite chain of disks](KB/RateLiftCost.lean) continues the regular inverse from one marked neighborhood to the other. At the first endpoint the normalized local map vanishes, and at the second its value stays [uniformly away from zero](KB/RateEndpoints.lean). The two [limiting maps](KB/RateProfile.lean) need only be defined near their separate endpoints. In a common translated coordinate, exactly one vanishes at zero. A [single smaller disk](KB/RatePatch.lean) supports both square roots. [The normalized pullbacks](KB/RatePullback.lean) have the same nonzero prefactor, and their squared derivatives remove the sign choices. The integrated defect estimate allows a factor of two, which disappears in the limit.

[Uniform loss from level three](KB/RateContraction.lean) gives [loss from every level](KB/RateAllLevels.lean) by first pushing the differential three levels without increasing its mass. The constants are uniform in the starting level and in the differential for one fixed phase family. Neither a universal factor for all families nor an effective numerical value is required.
