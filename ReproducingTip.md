# A test of self-reproduction in the root comparison

Informal argument, 27 December. Write $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$, $dm=dA/\pi$, $J(P)=\sum_{P(z)=0}|z|^2$ with multiplicity. The angular computation in [CubicTip](CubicTip.md) assigns $1/(4C^2q^4)$ per odd $q>0$ on a shell at $-2$, where $C=3\pi^2/8$. The corresponding [inverted area](TipMass.md) is $a/(C^2q^4)$, with $a=m(M)$. One tempting way to determine the ratio is to require the **same set** to appear both globally and inside every one of these atoms. In [CardioidScreen](CardioidScreen.md) that condition failed. Here we impose it.

Fix any $\eta>0$ and any integer $B\ge4$. There is a nonempty open interval ending at $a$ such that every $A$ in it occurs in the following way.

* A real-symmetric bi-Lipschitz map $g$ fixes the closed main cardioid pointwise, is conformal off $M$ and satisfies $\|g-\mathrm{id}\|_\infty+\operatorname{Lip}(g-\mathrm{id})<\eta$. Write $K=g(M)$. All Laurent coefficients of the normalized exterior map of $K$ are dyadic rationals.
* The polynomials $Q_0(z)=z$ and $Q_m$ given for $m\ge1$ by the monic Faber polynomials of $K$ at degrees $D$ have dyadic coefficients, coincide with $P_m$ for $m\le B$, and satisfy for every $m$
$$
 \sup_{z\notin M}|Q_m(g(z))-P_m(z)|<\eta,\qquad
 \sup_K|Q_{m+1}-Q_m^2-\mathrm{id}|<\eta .
$$
The [entire cubic law](CubicTip.md) holds unchanged on the roots of $Q_m=-D^2$, while
$$
       \lim_m\frac{J(Q_m+D^2)-J(Q_m+D)}{2\log D}=m(K)=A.            \tag{1}
$$
* At **every** fixed index $j\in\mathbb Z$, $q>0$ odd, let $b$ be the real center of [TipMass §3](TipMass.md#3-the-centers-that-carry-the-mass) with $\delta=4^{-n}$, $b+2\sim\delta\, Cq^2 4^{-j}$, $P_{n+j}(b)=0$, and $\Delta=1/(P_{n+j}'(b)(f_b^{n+j})'(b))\sim\delta^2 Cq^2 16^{-j}$. Then
$$
 \begin{aligned}
     \frac{g(b+\Delta w)-b}{\Delta}&\longrightarrow g(w)
                                 &&\text{locally uniformly},\\
     \mathbf1_K(b+\Delta w)&\longrightarrow\mathbf1_K(w)
                                 &&\text{in } L^1_{\rm loc}.
 \end{aligned}                                                      \tag{2}
$$
Thus the local model has its **own** area $A$. The full vague measure law [TipMass (1)](TipMass.md) holds with $M,a$ replaced throughout by $K,A$. Yet $g(z)-z=O(|z+2|^{B+1})$ on the negative access and throughout any closed sector avoiding the positive direction from $-2$.

This tests particular data, not the existence of a finite expression for the original limit. In particular the examples change the exact recurrence. Integer coefficients would force that recurrence from any uniform error less than one by capacity, as in [CardioidScreen §6](CardioidScreen.md#6-the-two-statistics).

## 1. Selecting disjoint disks

Use one shell $1<Cq^2 4^{-j}<4$ per $q$, so that $j=j(q)$ is fixed. Changing $n$ by a fixed integer supplies the other shells for this $q$ with the same center and scale, by uniqueness near a simple zero in the limiting cosine equation. At level $n$ take odd $q\le L_n$ with $L_n\le n$ tending to infinity sufficiently slowly. Denote this collection of indices by $i=(n,q)$, with $\delta_i=4^{-n}$, $b_i=b$, $\Delta_i=\Delta$. We can assume
$$
     0<\Delta_i\le 10\delta_i^2,\qquad
     B_i=B(b_i,\delta_i^{3/2})
$$
are scales and disks with the closed disks pairwise disjoint and lying strictly in their respective shells $\delta_i<|z+2|<4\delta_i$. Indeed each fixed finite list has distinct limiting positions, all strictly between the endpoints. Start sufficiently late. The disks are disjoint from the closed main cardioid and the screening disks of [CardioidScreen §1](CardioidScreen.md#1-a-strip-with-disks-at-rational-turns).

We need one observation about compact subsets $E$ of the attracting locus. For fixed $q$, for all sufficiently large $n$, the scaled image $b+\Delta E$ is in the attracting locus and
$$
              \sup_{m\ge0,\ w\in E}
                     |P_m(b+\Delta w)-P_m(b)|\le C_{E,q}\delta .      \tag{3}
$$
In [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape), put $p=n+j+1$, $J_*=(f_b^{p-1})'(b)$, $T_w(X)=J_* f_{b+\Delta w}^p(X/J_*)$. The convergence to $X^2+w$ and finitely many strict trapping neighborhoods on $E$ keep the full $T_w$ orbit of zero uniformly bounded. One can take the return maps on the trapping disks strictly contracting after an iterate, so attraction persists. Thus at multiples of $p$ the original orbit is $O_{E,q}(\delta)$. After the next step it differs from $b$ by $O_{E,q}(\delta^2)$. For the remaining steps both orbits have modulus at most two, and $4^p=O_q(1/\delta)$. This proves (3).

## 2. Moving one exterior coefficient

Choose $k\ge 2^B+2B+12$. We construct a bounded Lipschitz displacement $U$ with $U(z)=z^{-k}+O(z^{-k-1})$ at infinity. It is zero on the closed main cardioid, holomorphic off $M$ and real-symmetric. We will have
$$
   U(z)=O(|z+2|^{B+1})\quad\text{off the } B_i\text{ near }-2,\qquad
   U(z)=O(|z+2|^2)\quad\text{everywhere near }-2,                     \tag{4}
$$
and $\Delta_i^{-1}U(b_i+\Delta_i w)\to U(w)$ locally uniformly for each fixed $q$.

### A correction supported away from the tip

Let $V$ be smooth and real-symmetric, with $\bar\partial V$ supported in $|w|\le2$ and $V(w)=O(w^{-k})$ at infinity. Assume $\sup|V|\le H$. At index $i$ put
$$
          R_i(z)=\alpha_i\Delta_i V((z-b_i)/\Delta_i),
                         \qquad 0\le\alpha_i\le1.
$$
We can add a smooth Cauchy transform $S_i$ with density on the screening disks so that $R_i+S_i$ vanishes on the closed main cardioid, has zero Taylor coefficients through $B$ at $-2$ and is $O(z^{-k-1})$ at infinity. Moreover for every fixed $r$,
$$
                    \|S_i\|_{C^r}\lesssim_{k,B,r} H\delta_i^{k+1-B}. \tag{5}
$$

Here are details to justify simultaneous correction. Use the rational test functions and weighted norm of [CardioidScreen §3](CardioidScreen.md#3-varying-individual-laurent-coefficients) with polynomial degree at most $k-1$ and pole order at most $B+1$ at $-2$. For norm one the same proof gives
$$
                  |F(z)|\le C |z+2|^{-B-1}
$$
in a fixed punctured neighborhood of $-2$. Indeed in the strip coordinate $\pi_0$ there, the normalized holomorphic function $F(c)c^{1-k}((c+2)/c)^{B+1}$, $c=\pi_0(z)$, has log modulus bounded above by nonnegative harmonic majorants uniformly bounded at zero. The bounds there were obtained with nonnegative boundary data on the disks and the sides. Harnack propagates them to a neighborhood of the preimage $1/3$ of $-2$ along the compact real segment from zero. Choose the initial screening denominators large enough to leave this segment free with a fixed margin.

On the circle $|z-b_i|=\delta_i/3$ the maximum principle at infinity gives $|R_i|\lesssim_k H\delta_i^{k+2}$. By Cauchy–Green on that disk,
$$
       \left|\int F\bar\partial R_i\,dm\right|
                          \lesssim H\delta_i^{k+2-B}.
$$
Represent the negative of this functional by a density on the screening disks by the same Hahn–Banach, reflection and smoothing argument. Its Cauchy transform $S_i$ has (5), even with one power to spare. Testing the polynomials, the inverse powers at $-2$ and the simple poles inside the cardioid gives all three assertions. This correction only requires the bound on $V$, independent of its derivative bounds.

### The finite stages

Start with the smooth function $U_0=h_{k-1}$ of [CardioidScreen (5)](CardioidScreen.md), using order $B$. Its nonholomorphic part is on the screening disks. Choose a constant $H$ at least ten times $1+\sup|U_0|+\sup\|DU_0\|$. Here $D$ on a function denotes the real derivative. Construct $U_n$ by adding $R_i+S_i$ through level $n$, skipping any initial levels needed. We maintain $\sup|U_n|\le H/2$, $\sup\|DU_n\|\le H$.

At each completed stage $h$, also make a smooth approximation $V_h$ with $\bar\partial V_h$ supported on a **compact subset** $E_h$ of the attracting locus, $V_h(w)=O(w^{-k})$ at infinity, and
$$
              \|V_h-U_h\|_{C^1}\le \tau_h,\qquad
                          \tau_h=1/(10+h).
$$
To see this, the terms $R_i$ already have compactly supported densities there by (3) and the choice below. In the smooth Cauchy transforms over the screening disks, truncate to finitely many disks. Their densities converge in every fixed smooth norm by the summable bounds in [CardioidScreen §3](CardioidScreen.md#3-varying-individual-laurent-coefficients). Correct moments $0$ through $k-2$ by smooth bumps in a fixed small disk in the main cardioid. Radial probability bumps at distinct real points there give an invertible Vandermonde system. The corrections tend to zero, and Cauchy transformation of these densities converges in $C^1$ by moving derivatives to the densities. No vanishing on the cardioid is needed for $V_h$.

For each fixed $q$ at level $n$ use $V=V_h$ with $h=h(n,q)<n$ increasing to infinity sufficiently slowly, or omit the term while no stage qualifies. Require (3) on $E_h$ and
$$
            (1+C_{E_h,q})(1+\|V_h\|_{C^2})\delta_i^{1/2}\le1 .
                                                                         \tag{6}
$$
For example take the greatest eligible $h<n$ for which the compact inclusion also holds. Each fixed $h$ is eventually eligible for fixed $q$. Take $\alpha_i=1-2\tau_h-\sqrt{\delta_i}$. This small loss permits an arbitrarily deep iteration without growth of the Lipschitz constant.

### Uniform estimates

The bound on values follows by summing $\sup|R_i|\le 10H\delta_i^2$ and (5), starting late enough depending on $k,B$. For the derivatives, off $B_i$,
$$
        |R_i|\lesssim H\delta_i^{2+k/2},\qquad
        |R_i'|\lesssim H\delta_i^{(k+1)/2}.                            \tag{7}
$$
This uses the decay of $V$ outside $|w|=2$ and Cauchy estimates. For $s=|z+2|$ small, the initial function and the sum over all indices **except** any index with $z\in B_i$ have size $O(Hs^{B+1})$ and derivative $O(Hs^B)$ uniformly in the stage. In fact for $\delta_i\le 8s$ sum (5) and (7). For $\delta_i>8s$ use the zero jet of $R_i+S_i$ and the bound $O(H\delta_i^{k+1-B})$ on the disk $|z+2|\le\delta_i/2$ to get a Taylor bound $O(H\delta_i^{k-2B}s^{B+1})$ and its derivative estimate. There are at most $n$ terms at each level. The initial function has the required jet independently.

Outside the union of all disks the derivative bound follows from (5), (7) and the initial budget. Inside $B_i$ add back $S_i$ by (5) and use
$$
           \|DR_i\|\le (1-2\tau_h-\sqrt{\delta_i})(H+\tau_h)
                         \le H-H\sqrt{\delta_i}.
$$
The background costs $O(H\delta_i^B)$, absorbed by starting late. These estimates prove the induction with all constants independent of the approximation stages used.

The series converges uniformly to a Lipschitz $U$, preserving its leading coefficient and (4). For $z=b_i+\Delta_i w$ with bounded $w$, the background just estimated is $o(\Delta_i)$ for fixed $q$. The remaining term divided by $\Delta_i$ is $\alpha_i V_{h(n,q)}(w)\to U(w)$, as claimed. The argument does not assert continuity of $DU$ at $-2$.

## 3. The Faber comparison without a global second derivative bound

For each $k$ above let $U^{(k)}$ denote one construction, using the common list of disks, with its own starting level and approximations. Use real linear combinations
$$
              g=\mathrm{id}+\sum_k s_k U^{(k)} .
$$
It suffices to prove all uniform estimates assuming $\sum_k |s_k| H_k<\varepsilon$, for suitable finite positive constants $H_k$. They can include the bounds on the suprema, Lipschitz constants, (4) and the $C^2$ bounds for the aggregate smooth screen at that $k$. Take $\varepsilon$ small. This gives a global bi-Lipschitz map by contraction, with (2) for the map by dominated convergence using (4) and the Lipschitz bounds. Write $\Psi$ for the original normalized exterior map. Then $\Psi_K=g\circ\Psi$. The expansion at infinity gives the required initial polynomials.

First take finitely many $k$ and finitely many stages in each. The resulting $g$ is smooth. For $m\ge1$ and $z$ outside $M$, use [CardioidScreen (7)](CardioidScreen.md) on a large circle:
$$
 Q_m(g(z))-P_m(z)
  =\frac1{2\pi i}\oint P_m(u)
      \left(\frac{g_u(u)}{g(u)-g(z)}-\frac1{u-z}\right)\,du .           \tag{8}
$$
Here $g_u$ is the complex partial derivative, and the difference in parentheses extends regularly through $z$. Its $\bar u$ derivative is zero off $M$. The contribution by Cauchy–Green on the screening region is $O(\varepsilon)$ uniformly in $z,m$ by the same proof as there. In detail, $|g_{u\bar u}|\lesssim\varepsilon$ there and $|g_{\bar u}(u)|\lesssim\varepsilon |u-z|$ from the smooth screen alone, since the other terms are holomorphic there and every density is zero at $z$. The derivative in the integral is thus bounded by $C\varepsilon/|u-z|$ and $|P_m|\le2$ on $M$.

Each remaining group of densities lies inside $|u-b_i|\le2\Delta_i$. On a slightly larger circle of radius between $3\Delta_i$ and $4\Delta_i$ avoiding $z$, all the maps are holomorphic near the circle. The integral of the parenthesis alone is zero by the winding number of $g(u)-g(z)$, since $g$ is orientation preserving. We can therefore **subtract $P_m(b_i)$ separately for this entire group**.

When differentiating the parenthesis in $\bar u$, each nonholomorphic contribution comes from either $g_{u\bar u}$ or $g_{\bar u}$. For each individual copy using $V_h$, the bounds on those contributions before multiplying by $P_m(u)-P_m(b_i)$ are
$$
              \frac{C |s_k|\|V_h\|_{C^2}}{\Delta_i |u-z|}.
$$
Indeed the corresponding $\bar u$ derivative of the copy vanishes at $z$ and has Lipschitz constant at most $|s_k|\|V_h\|_{C^2}/\Delta_i$. On its support use (3), integrate $|u-z|^{-1}$ on a disk of radius $2\Delta_i$, and apply (6). The cost is $O(|s_k|\sqrt{\delta_i})$, summable over all indices. Hence (8) is $O(\varepsilon)$ independently of the truncations.

Pass first to all stages, then all $k$, by uniform convergence and continuity of each fixed Faber polynomial in finitely many exterior coefficients. As in [CardioidScreen §§5–6](CardioidScreen.md#5-the-same-targets-with-an-arbitrarily-small-recurrence-error), this gives the stated uniform error in the recurrence by the maximum principle, and (1) by the two logarithmic potentials. In particular the critical values are bounded by $2+\eta$ if the budget is sufficiently small. One may take $\eta<1/4$ throughout.

## 4. The scaled laws and the freedom in area

For (2), the source sets in the $w$ plane converge locally in measure to $M$ by [TipMass (7)](TipMass.md). The maps in (2) are uniformly bi-Lipschitz. On a bounded target disk their inverse images are contained in a fixed disk. Thus replacing the source sets by $M$ makes an error tending to zero in area. The images of $M$ converge locally in measure to $g(M)$. Indeed approximate $\mathbf 1_M$ in $L^1$ by a compactly supported continuous function. Composition with any of the inverse maps costs at most a common squared Lipschitz constant in the approximation error, and the continuous terms converge uniformly on the disk. This observation of [Lemniscate Wren, note 1898](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:ca78cb885d5c4eaff1f7cbd694239ce2fb323fe8d3352727e41cccf9bed8d0a6) avoids using [boundary nullity](swarm/exceptional/ZeroExceptional.lean) for this step. This proves the second assertion of (2). On a compact rescaled annulus the complement of finitely many copy disks $|z-b_i|<R\Delta_i$, $R>2$, has arbitrarily small rescaled $M$ area in the limit by [TipMass §§4–5](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape). Use a slightly larger annulus, the common Lipschitz bound and $g(z)-z=O(|z+2|^2)$ to transfer this tail estimate. Each fixed disk contributes in the limit the scale weight times $m(g(M))$ by the same argument with source restricted to $|w|<R$. The fourth-power bound near zero is preserved by bi-Lipschitz comparison. This gives the full measure law.

For the cubic law, at angular landing values $z=\Psi(e^{i\theta})$ on the upper half write $x=2\cos\theta$ and $Y(z)=\Im z/|z+2|^2$. On the shell $\epsilon^2<x+2<4\epsilon^2$, $\epsilon=2^{-n}$, we have $|z+2|\asymp\epsilon^2$ and $Y(z)=O(1/\epsilon)$ by [TipMass (9)](TipMass.md). The difference $Y(g(z))-Y(z)$ is bounded by (4). Its mean absolute value with respect to $dx/(x+2)$ tends to zero. Indeed outside the disks it tends uniformly to zero. In the disks the expansion
$$
                      z+2=\tfrac32(x+2)+O(\epsilon^3)
$$
restricts $x$ for each disk to an interval of length $O(\epsilon^3)$. Only $O(n)$ disks at levels $n+O(1)$ can intervene. Thus their cost is $O(n\epsilon)$. The second test coordinate $\sqrt{x+2}\,Y$ changes uniformly by $O(\epsilon)$. The original mass has finite limit, so continuous tests give the same law. For the passage to actual roots of $Q_m$ at $m=10n$, the same proof as [CubicTip §4](CubicTip.md#4-passing-to-the-actual-finite-lists) applies. The uniform Faber bound gives logarithmic input errors $O(D^{-3})$ and composing with $g$ preserves the $O(\sqrt{\log(D)/D})$ root mean square error. The tip size and imaginary part bounds persist by (4). These estimates suffice for the same discretization.

Finally the $k$th displacement starts exactly at $w^{-k}$ after composition with $\Psi$. For small combinations,
$$
                m(g(M))=1-\sum_{\ell\ge1}\ell\,
                                 |[w^{-\ell}]g(\Psi(w))|^2 .
$$
This is continuous in the indicated norm by change of variables on $M$ for bi-Lipschitz maps. It has strictly negative second derivative on every nonzero finite combination by the leading coefficient. Thus [CardioidScreen §4](CardioidScreen.md#4-keeping-the-coefficients-dyadic-at-a-prescribed-area) applies to the directions $U^{(k)}$ with the summable budget $\sum_k |s_k|H_k$. Start by moving along the first direction to a prescribed slightly smaller area with nonzero derivative. At each next coefficient use a later direction to keep area fixed. If every later derivative is zero, varying one later direction forces a nonconstant quadratic change in the current coefficient on the level set, so one can reach a dyadic value with nonzero later derivative. Take each move small enough to stay in the budget. This completes the construction.

The ratio $4A$ therefore varies even with the scaled set identity (2). A calculation using the exact quadratic recursion or other information outside this test is still needed for $4a$.
