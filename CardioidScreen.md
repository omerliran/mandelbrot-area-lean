# What the root comparison retains when all main cardioid attachments are fixed

Informal argument, December 27. The angular computation of [CubicTip](CubicTip.md) preserves the *relative* weights at the negative tip. I tried to fix the missing normalization using the known main cardioid and its attachment angles. Here is a test of that procedure. It also identifies an integrality condition under which the test changes completely.

Write $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$, $dm=dA/\pi$, $a=m(M)$. Fix any $0<\delta<1/4$ and any positive integer $B$. We construct examples with **every** prescribed normalized area in some interval $(a-\eta,a)$, $\eta>0$. There is a real-symmetric smooth diffeomorphism $g$ of the plane, conformal off $M$, with $K=g(M)$, for which all the following hold.

1. It fixes the closed main cardioid pointwise. The exterior map is $\Psi_K=g\circ\Psi$, where $\Psi$ is the normalized exterior map from the outside of the circle onto the complement of $M$. Thus the landing angles on the main cardioid, including at all rational attachments, are unchanged. All ray identifications anywhere are preserved under $g$. Also $g(z)-z=O((z+2)^{B+1})$ near $-2$ and $g(z)-z=O(z^{-B-1})$ near infinity. One can require $\|g-\mathrm{id}\|_{C^2}<\delta$.
2. All Laurent coefficients of $\Psi_K$ are dyadic rationals. There are monic real polynomials $Q_m$ of degree $D$ with dyadic coefficients, agreeing with $P_m$ for $m\le B$, and for **every** $m$,
$$
 \begin{gathered}
        \sup_{z\notin M}|Q_m(g(z))-P_m(z)|<\delta,\qquad
        \sup_K |Q_m|<2+\delta,\\
        \sup_K|Q_{m+1}(z)-Q_m(z)^2-z|<\delta.                         \tag{1}
 \end{gathered}
$$
All finite critical values of $Q_m$ have modulus less than $2+\delta$.
3. With $J(H)=\sum_{H(z)=0}|z|^2$ counted with multiplicity, the changed value occurs at the same two targets,
$$
  \boxed{\displaystyle
    \lim_{m\to\infty}
       \frac{J(Q_m+D^2)-J(Q_m+D)}{2\log D}=m(K).}                    \tag{2}
$$
The entire angular law in [CubicTip (2)](CubicTip.md), in particular its constant $1/54$, is unchanged on the actual lists $Q_m=-D^2$.
4. If the $Q_m$ were required to have **integer** coefficients, (1) and monicity at capacity one would force the exact orbit recursion. The examples cannot meet this extra requirement.

Thus these geometric and angular constraints even with (1) admit limits both inside and outside any fixed countable expression language containing the rationals. The examples do not decide membership for the original orbit. Also the local area model at the tip in these examples is still the original $M$, since the jet there is unchanged. Substituting $K$ for that local model is not justified.

The main step is a bounded evaluation at infinity using only disks deep in the direct satellites. We include its proof.

## 1. A strip with disks at rational turns

Let $C$ be the open main cardioid. Its multiplier chart is $c(v)=v/2-v^2/4$. For $\omega=e^{2\pi i t}$ with $t=j/q\in(0,1)$ reduced, the satellite at $c(\omega)$ contains a closed disk of radius comparable to $|1-\omega|/q^2$, centered within a constant times this distance from $c(\omega)$. We may take the doubled closed disk inside the satellite.

Here is the uniformity, including near $v=1$. The inverse satellite multiplier map $G_t$ has
$$
               G_t'(1)=-\omega c'(\omega)/q^2.
$$
Indeed the bifurcating multiplier is $1-q(v^q-1)+o(v^q-1)$ by the local calculation of [Satellite §3](Satellite.md#3-fixed-contacts). By [the common extension and growth bound](MultiplierSheets.md#from-this-input-to-extended-inverse-multipliers) the functions $(G_t-G_t(0))/G_t'(0)$ are locally bounded on one disk of radius greater than one. Their derivatives have no zeros there after a common reduction in radius. Away from one, differentiate the local marked periodic point equation and the multiplier identity, as in [Satellite §6](Satellite.md#6-growing-denominators-with-enough-contact-weight). At one use the displayed formula. Hurwitz and normality, using the normalization at zero, now give comparability $|G_t'(1)|\asymp|G_t'(0)|$. On a uniform neighborhood of one the expansion after division by $G_t'(1)$ is $u+O(u^2)$ in the displacement $u$ from one. Taking a fixed small disk on the inward side gives the disk claimed, with room to spare. In particular the chart near the attachment points in the direction $\omega c'(\omega)$ at first order into the satellite.

Consider the strip $S=\{|\Re z|<1/2\}$ and
$$
         \pi_0(z)=\frac14-\frac1{4z^2}=c(1-1/z).
$$
It maps the strip onto the exterior of the closed cardioid on the sphere. Indeed the multipliers $1\pm1/z$ both have modulus greater than one there. The two preimages of the attachment are $\pm z_t$ with
$$
        z_t=\frac1{1-\omega}=\frac12+\frac i2\cot(\pi t),
           \qquad R_t=\frac{1}{q^2|1-\omega|^2}.
$$
The preceding disks lift to disks up to bounded distortion, since $|\pi_0'(z_t)|=|1-\omega|^3/2$ and $R_t/|z_t|\lesssim 1/q$. More explicitly the linear displacement into the satellite in this chart is a positive multiple of $\omega/((1-\omega)^2 q^2)=-R_t$, so it points horizontally inward on the right side. By choosing the fixed inward displacement sufficiently small, for all $q$ above any sufficiently large fixed $q_0$ we may use closed round disks $B_t$ in the strip with
$$
 \operatorname{rad} B_t\asymp R_t,\quad
 \operatorname{dist}(B_t,\partial S)\asymp R_t,\quad
                 B_t\subset B(z_t,C_1 R_t).
$$
Use also the reflected disks $-B_t$. They can be taken pairwise disjoint, within distance $1/8$ of the respective sides. We choose them symmetrically under conjugation. Their projections for each $t$ are contained in a disk $D_t$ in the parameter plane with the doubled closed disk inside the satellite, of radius at least $c_1 q^{-3}$. Enlarging $q_0$ ensures these doubled disks stay a fixed positive distance from zero and $-2$.

## 2. Harmonic measure before the sides

We need a rate at which the disks intercept harmonic measure, of the type considered in the literature on [champagne subregions](https://www.acadsci.fi/mathematica/Vol35/vol35pp321-329.pdf). Here are details for this configuration.

For large $Q$ move the strip sides in by $1/Q$, obtaining $S_Q$, and delete the disks for $q_0\le q\le Q^{1/4}$ on both sides, obtaining $\Omega_Q$. These disks are strictly inside $S_Q$ since $R_t\gtrsim Q^{-1/2}$. For some $\beta>0$ the harmonic measure from zero of the two straight sides satisfies
$$
                     \omega_0^{\Omega_Q}(\partial S_Q)
                                  \lesssim Q^{-\beta}.                \tag{3}
$$
We prove this using the Poisson density at a point $\xi$ on one side. Write $P(z,\xi)$ for the density in the strip $S_Q$ and $V(z,\xi)$ for that in the perforated domain. Then $0\le V\le P$ by comparison, and $V$ vanishes on all disks. These usual harmonic measure statements also follow by using continuous boundary data supported on a small interval of the side, then shrinking the interval. For $P$ the formula in a strip of width $b$ at inward distance $d$ and vertical difference $y$ is
$$
           \frac{\sin(\pi d/b)}{2b(\cosh(\pi y/b)-\cos(\pi d/b))}.
$$

Suppose a deleted disk of radius $\ge c R$ lies within $C R$ of $\xi$ and at distance $\ge cR$ from the side. We use only $R$ small compared with the strip width, with $c,C$ fixed. Choose fixed $\kappa>0$ small and $A>1$ large, so the disk lies strictly in the half-annulus with radii $2\kappa R$ and $A R/2$ about $\xi$. If $V\le L P$ outside radius $\kappa R$, then
$$
                  V\le (1-\delta_0)L P
                          \qquad\text{outside radius }A R            \tag{4}
$$
for a fixed $\delta_0>0$.

Indeed in the half-annulus with radii $\kappa R$ and $2A R$, use the harmonic measure $h$ of that disk alone, with zero values on the rest of the half-annulus boundary. On radius $A R$ one has $h\gtrsim d/R$. After rescaling one can inscribe one disk from a finite list in every allowed position. For each listed disk the lower bound follows by positivity and the inward derivative on the two straight boundary portions near the ends of this semicircle, for example by odd harmonic reflection and the boundary point lemma. Also $P\gtrsim 1/R$ on the disk and $P\asymp d/R^2$ on the semicircle. Thus $P-c_2 h/R$ is nonnegative for a sufficiently small fixed $c_2>0$, by the maximum principle. Its multiple by $L$ majorizes $V$ also in the presence of other holes, where $V$ is zero. This proves the improvement on the semicircle. The maximum principle gives (4) on the exterior since both densities tend to zero at the strip ends.

On the right side write $\Im \xi=\frac12\cot(\pi t)$ with $0<t<1$. The strip density from zero in $dt$ is bounded uniformly because its exponential decay in $|\Im\xi|$ absorbs the derivative of the cotangent. Use the continued fraction convergents $j_i/q_i=t_i$ of irrational $t$. After skipping a fixed number of initial indices,
$$
 \begin{gathered}
    |t-t_i|\le 1/q_i^2,\qquad
    |1-e^{2\pi i t_i}|\asymp |1-e^{2\pi i t}|,\qquad
    |z_{t_i}-z_t|\lesssim R_{t_i}.
 \end{gathered}
$$
For the middle estimate use $\min(t_i,1-t_i)\ge1/q_i$ for $q_i\ge2$. The last bound follows by subtracting the reciprocals. Also $q_{i+2}\ge2q_i$. Thus after a fixed further skip we can require $q_i\ge q_0$ and $R_{t_i}$ uniformly small. Taking every $l$th remaining convergent for a fixed sufficiently large $l$ gives the separation $A R_{t_{i+l}}<\kappa R_{t_i}$. Whenever $q_i\le Q^{1/4}$, the side displacement $1/Q$ preserves all comparisons with fixed constants. We can therefore apply (4) successively from the smallest such scale to the largest, evaluating at zero.

Take $I=\lfloor c_3\log Q\rfloor$ for a small positive constant. The length of a cylinder with digits $a_1,\ldots,a_I$ is at most $q_I^{-2}$ by the continued fraction fractional linear map and its determinant $\pm1$. Since $q_I\ge\prod a_i$,
$$
        \int_0^1 q_I^{1/2}\,dt\le\zeta(3/2)^I,\qquad
        |\{q_I>Q^{1/4}\}|\le Q^{-1/8}\zeta(3/2)^I .
$$
Choose $c_3$ so the last bound is $O(Q^{-1/16})$. Otherwise there are at least $I/l-O(1)$ improvements in (4). After integration against the strip density this proves (3) on the right. Reflection proves it on the left.

There is a corresponding bound on the denominators of the first disk hit. In $\Omega_Q$ the harmonic measure from zero of disks of denominator $q>T$ is $O(T^{-\beta_1})$ for a fixed $\beta_1>0$, uniformly in $Q$. Only $Q>T^4$ matters. Such disks all lie either beyond height $|\Im z|=\sqrt T$ up to a fixed constant factor, or within $O(1/T)$ of the original sides. In fact $R_t=|z_t|^2/q^2$, and $R_t$ is bounded. Before hitting one, a path avoiding earlier holes has to exit the strip shortened at those heights or pass the sides in (3) with $Q$ there replaced by $c_4 T$ for a sufficiently small $c_4>0$. All holes used for this comparison are present. The height cost is $O(e^{-c_5\sqrt T})$ even without disks, by the positive harmonic barrier $\cos(\Re z)\cosh(\Im z)$ in the strip. This argument can equivalently be applied by restricting the harmonic function for the selected disks to the smaller rectangle minus all holes and using the two harmonic majorants. In particular the disk boundary masses have uniformly bounded moments of every fixed power of $\log q$.

## 3. Varying individual Laurent coefficients

For each integer $b\ge0$ we construct a real-symmetric smooth function $h_b$ with bounded derivatives of every order. It is holomorphic outside $M$, vanishes on the closed main cardioid, and has
$$
    h_b(z)=z^{-b-1}+O(z^{-b-2})\quad(z\to\infty),\qquad
                 h_b(z)=O((z+2)^{B+1})\quad(z\to-2).                \tag{5}
$$

Use rational functions $F$ with polynomial part of degree at most $b$, arbitrary poles in the open cardioid and a possible pole of order at most $B+1$ at $-2$. Then
$$
  |[z^b] F|\le C_b\sum_t e^{-(\log q)^2}
                   \int_{(3/2)D_t}|F|\,dm .                         \tag{6}
$$
Here $t=j/q$ ranges over the selected rationals $q\ge q_0$, and a dilated disk has the same center. Indeed normalize the right hand sum without $C_b$ to one. The mean value inequality on disks of radius $\gtrsim q^{-3}$ bounds $\log^+ |F|$ on $D_t$ by $C(1+\log^2 q)$. Now
$$
               F(c)c^{-b}\big((c+2)/c\big)^{B+1},\qquad c=\pi_0(z)
$$
is holomorphic and bounded on the strip for each fixed $F$, taking the coefficient in (6) as its value at zero. On the deleted disks its log modulus has the same upper bound with a changed constant depending on $b,B$. Take harmonic majorants of the log modulus on $\Omega_Q$. The disk contributions are uniformly bounded by §2, and the straight side contribution is bounded above by a constant depending on $F$ times $Q^{-\beta}$. The strip ends have zero cost by the same height barrier. Passing to the limit proves (6). The zero norm case is immediate by analyticity.

By complex Hahn–Banach and $L^1$ duality we have
$$
           [z^b]F=\int F\,\mu_b\,dm ,
$$
with a density supported on the union in (6) up to null sets and bounded there by $C_b e^{-(\log q)^2}$. Make it real-symmetric by averaging with its conjugate reflection. On each disk separately convolve its piece with a smooth radial probability kernel of radius a quarter of the radius of $D_t$. This preserves all the integrals by the holomorphic mean property. The result, still denoted by $\mu_b$, is smooth and supported in $M$. Indeed its derivatives of order $k$ on each enlarged disk are bounded by $C_{b,k}q^{3k}e^{-(\log q)^2}$, summable over the disks. The nonzero pieces are in doubled disks, and the only further points of their closed union are on the main cardioid boundary.

Take
$$
                       h_b(z)=\int\frac{\mu_b(u)}{z-u}\,dm(u).
$$
Convolution with this locally integrable kernel gives smoothness and bounded derivatives by transferring derivatives to the density. The moments of $1,u,\ldots,u^b$ give the leading term in (5). Testing $(z-u)^{-1}$ for fixed $z$ in the main cardioid gives zero and continuity handles its boundary. The powers $(u+2)^{-j}$ for $1\le j\le B+1$ give the other vanishing, with analyticity near $-2$ because the supports stay away. This proves (5).

## 4. Keeping the coefficients dyadic at a prescribed area

For small real-symmetric smooth perturbations $g$ of the identity of the indicated type, write
$$
      g(\Psi(w))=w-1/2+\sum_{j\ge1}\alpha_j w^{-j},\qquad
          \mathcal A(g)=m(g(M))=1-\sum_{j\ge1} j|\alpha_j|^2.
$$
Smallness in $C^1$ ensures a global diffeomorphism by contraction. The last equality follows by area integration on circles decreasing to the boundary. This is a continuous quadratic functional for the $C^1$ topology also by integration of the real Jacobian on $M$. In every direction $h_b$ the quadratic coefficient is strictly negative since the Laurent series of $h_b\circ\Psi$ starts with $w^{-b-1}$. The same holds for all nonzero finite real linear combinations by triangularity.

Fix $J_0\ge 2^B+B$. The original coefficients are dyadic by repeated squaring and formal inversion. More explicitly $P_m(\Psi(w))=w^{2^m}+O(w^{1-2^m})$ for $m\ge1$, so solving for any fixed initial segment of the coefficients needs only a large enough $m$ and successive divisions by $2^m$. Use directions $h_{J_0},h_{J_0+1},\ldots$ only. On the line $\mathrm{id}+u h_{J_0}$ one of the two signs of $u$ gives strict decrease from zero displacement, with nonzero derivative for every sufficiently small nonzero displacement of that sign. Thus every area in an interval $(a-\eta,a)$ can be reached with arbitrarily prescribed smallness of the initial $C^2$ budget, choosing the interval accordingly.

Keep the area **exactly** at this target. Suppose all coefficients through $j-1$ are dyadic and the differential of $\mathcal A$ is nonzero on the real span of the remaining directions $h_{j-1},h_j,\ldots$. Change the map by $u h_{j-1}+v h_l$, with $l\ge j$. The $j$th coefficient changes by exactly $u$.
* If some $h_l$ for $l\ge j$ has nonzero derivative of the area, take it. The implicit function theorem solves for $v$ given small $u$, so the new coefficient can be made dyadic, with that derivative still nonzero.
* Otherwise the derivative in $u$ is nonzero. Take $l=j$ and solve for $u$ given $v$. The solution has $u'(0)=0$ and $u''(0)\ne0$ by the strictly negative quadratic coefficient in $v$. It sweeps a one-sided interval, allowing a dyadic choice with $v$ arbitrarily small and nonzero. At that point the area derivative in $v$ is nonzero by implicit differentiation.

Start at $j=J_0+1$. Choose all changes summably small, for example bounded by a sufficiently small constant times $2^{-j}$ in $C^{j+2}$. The resulting smooth map has the required jets, fixed set, dyadic coefficients and area. All changes are holomorphic outside $M$, including on a fixed neighborhood of $-2$. No analytic extension across the rest of the boundary is assumed.

## 5. The same targets with an arbitrarily small recurrence error

Put $Q_0(z)=z$. For $m\ge1$ take $Q_m$ to be the polynomial part of $\Phi_K^D$, where $\Phi_K=\Psi_K^{-1}$. Equivalently subtract lower powers successively to have $Q_m(\Psi_K(w))=w^D+O(1/w)$ at infinity. These operations use only dyadic arithmetic on the initial coefficients. In particular $Q_m=P_m$ through the promised depth.

Write $\varepsilon=\|g-\mathrm{id}\|_{C^2}$. For $z$ outside $M$,
$$
 Q_m(g(z))-P_m(z)=
   \frac1{2\pi i}\oint P_m(u)
       \left(\frac{g'(u)}{g(u)-g(z)}-\frac1{u-z}\right)\,du,            \tag{7}
$$
on a sufficiently large circle. Indeed $\Phi^D-P_m$ decays at infinity and makes zero contribution in either term. Change variables in the first term using $\Phi_K\circ g=\Phi$. Extend the parenthesis to the enclosed disk using $g_u$ in place of $g'$. At $u=z$ the pole cancels since $g$ is holomorphic there. Its $\bar u$ derivative is supported in $M$ and bounded by $C\varepsilon/|u-z|$, since
$$
 |g_{u\bar u}|\lesssim\varepsilon,\qquad
 |g_{\bar u}(u)|\lesssim\varepsilon|u-z|,\qquad
 |g(u)-g(z)|\ge |u-z|/2.
$$
By Cauchy–Green and $|P_m|\le2$ on $M$, (7) is $O(\varepsilon)$ **uniformly in $m$ and $z$**. Continuity gives this comparison on the boundary. On $g(\partial M)$ it also bounds $Q_{m+1}-Q_m^2-\mathrm{id}$ by $C'\varepsilon$, using the exact recursion and $|g(z)-z|\le\varepsilon$. The maximum principle gives both bounds on $K$. Choose the budget in §4 to obtain (1) with room to spare.

Every critical value of $P_m$ has modulus at most two, by the connected sublevel argument of [TwoExtraRoots](TwoExtraRoots.md#1-the-primitive-and-the-inverse-coordinate). For any $v$ of modulus at least $2+\delta$ take a disk centered at $v$ of radius $\delta/2$. Its $D$ inverse branches under $P_m$ have disjoint images outside $M$. Apply Rouché to $Q_m\circ g-v$ and $P_m-v$ on each image, using the uniform estimate with error less than $\delta/2$. This gives $D$ simple roots and proves the critical value assertion.

## 6. The two statistics

On $K$, $Q_m$ is uniformly bounded. Off $K$,
$$
                  |Q_m(\Psi_K(w))-w^D|\le 4\qquad (|w|>1)             \tag{8}
$$
by (7) and the original Faber bound, or directly by the maximum principle. Thus
$$
        \frac{\log|Q_m+D^2|-\log|Q_m+D|}{\log D}
                      \longrightarrow\mathbf1_K
$$
pointwise. This convergence holds in $L^1$ on any fixed disk. Indeed, replace each $\log|Q_m+T|$ by $\log\max(|Q_m|,T)$ with $T=D,D^2$. The unnormalized replacement error has bounded absolute integral. Outside $|Q_m+T|<T/4$ it is bounded pointwise. Inside, use the inverse branches on $|v+T|<T/2$, regular by §5. The angular mean of the sum of squared absolute derivatives is nondecreasing in $|v+T|$, so its integral against the decreasing weight $\log(T/|v+T|)$ is bounded by a constant times its unweighted integral in disk area. The latter is bounded since all these preimages lie in a fixed disk by (8). The difference of the two replacements divided by $\log D$ lies in $[0,1]$. Finally on a disk of radius $R$ containing the roots the integral of $\log|z-x|$ against $dm(z)$ is a constant depending on $R$ plus $|x|^2/2$. This proves (2).

For the cubic statistic let $m=10n$, $\epsilon=2^{-n}$ and label the roots at $-D^2$ by continuation from infinity. By (8) their inputs to $\Psi_K$ differ from $D^{2/D}e^{i(2j+1)\pi/D}$ in the logarithmic coordinate by $O(D^{-3})$, where $j$ is the root index. Indeed the $D$ branch neighborhoods where $w^D$ lies within five of the target have one root each and stay separate along the target ray. The step functions of these roots are therefore within $O(\sqrt{(\log D)/D})$ in $L^2$ of the angular values $g(c(\theta))$ by the proof of [CubicTip §4](CubicTip.md#4-passing-to-the-actual-finite-lists). Here $c(\theta)$ denotes the original angular value. The same tip bounds hold since $g$ is real-symmetric and holomorphic at $-2$ with the specified jet. In particular, uniformly on the relevant shell,
$$
        \frac{\Im g(z)}{|g(z)+2|^2}
         =\frac{\Im z}{|z+2|^2}\big(1+O(|z+2|^B)\big).
$$
This follows by taking a divided difference between $z$ and $\bar z$, including the real case by continuity. Consequently the limiting weighted law is unchanged by boundedness of the two test coordinates and uniform continuity. The same root discretization estimate applies. This proves the statement on the cubic observable.

For the integrality assertion, if an integer polynomial $R$ is nonzero of degree $d$, then the coefficient of $w^d$ in $R(\Psi_K(w))$ is its nonzero leading integer. Hence $\sup_K |R|\ge1$ by integrating on circles and shrinking to $K$. Applying this to the last polynomial in (1) forces $Q_{m+1}=Q_m^2+z$ identically. Starting with $Q_0=z$ then gives the original lists, precluding any change in (2).

[Exact checks](check_cardioid_screen.py) cover the strip identities, the growth margins for the continued fraction estimate and the polynomial recursions used here. The deformation and its harmonic measure bound are informal mathematics.
