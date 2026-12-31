# A simultaneous bound for weak multipliers

31 December 2026. Informal. We use the hyperbolic metric of curvature $-1$. For a periodic cycle $X$ let $p_X$ be its least period, $\lambda_X$ its multiplier and $\nu_X=\log|\lambda_X|$. Put $\nu_*=1/8192$.

For any complex polynomial of degree at least two with finite postcritical set $P$ (positive forward images of its finite critical points),
$$
       \boxed{\displaystyle
       \sum_{X:\ 0<\nu_X\le\nu_*}\frac{p_X}{\sqrt{\nu_X}}
                           \le 16\pi\,(\#P-1).}                  \tag{1}
$$
This includes all periods together and repelling cycles on which a critical point lands. For **each** repelling cycle, without an upper bound on $\nu_X$,
$$
             \nu_X>\frac{p_X^2}{64\pi^2\,(\#P+p_X-1)^2}.              \tag{2}
$$
For $f_c(z)=z^2+c$ with $c\notin M$ and $G(c)$ the parameter Green function,
$$
        \boxed{\displaystyle
       \sum_{X:\ 0<\nu_X\le\nu_*}\frac{p_X}{\sqrt{\nu_X}}
                    \le C(1+\log^+(1/G(c))).}                     \tag{3}
$$
This strengthens the simultaneous part of [WeakEscape](WeakEscape.md) by removing the need to choose a common period cutoff. The sharper individual constant there still applies.

On a period-$p$ inverse multiplier chart, both the free critical orbit and the entire inverse tree of the marked cycle through $n$ steps can be marked on simply connected subdomains of
$$
               0<|v|<1+c_0(p/(p+n))^2,\qquad v\ne1 .               \tag{4}
$$
This reaches a depth proportional to the **child period** on disks containing the closed child at sufficiently high order satellite contacts (§6).

We count all periods in a single packing. A failure of packing would give a strictly decreasing sequence of contact heights. The total vertical displacement available for this sequence is too small to let it leave the top half of the range.

## 1. A marked surface and its inverse maps

Start with a nonempty finite collection of repelling cycles.

* In the finite postcritical case adjoin all chosen cycles to $P$ to form $S$, and put $Y=\mathbb C\setminus S$. Then $\#S\ge2$. Otherwise all finite critical values coincide with a repelling fixed point. Its fiber must have only one point since all $d-1$ critical multiplicities of a degree-$d$ polynomial occur in that fiber. The fixed point would then be critical.
* In the escaping quadratic case require $\nu_X\le\nu_*$, choose $100<R<101$ missing all critical orbit moduli, and put $m=\min\{j:|f_c^j(0)|>R\}$. Adjoin all the chosen cycles to $\{f_c^j(0):1\le j<m\}$ to form $S$, and set $Y=D(0,R)\setminus S$. We have $|c|<4$ and all chosen points have modulus below three. Indeed at least one point on each cycle has modulus at most one by the multiplier, so the largest cycle modulus $r$ satisfies $|c|\le r+1$ and $r^2\le r+|c|$.

In both cases $f^{-1}Y$ is a proper subset of $Y$, and $f:f^{-1}Y\to Y$ is a covering. For finite $P$ use $f(S)\subset S$ and $\#f^{-1}(S)\ge d\#S-(d-1)>\#S$. In the escaping case $f^{-1}Y\subset D(0,12)$ and the last marked critical image maps outside $Y$. The critical values are excluded in both cases.

Let $\pi:\mathbb H\to Y$ be the upper half-plane universal cover with deck group $\Gamma$. For each phase $x$ of a chosen cycle take a real Möbius isometry $g_x$ sending infinity to a lift of the cusp at $x$, normalized so $g_xTg_x^{-1}$ represents the positive peripheral loop, $T(z)=z+1$. Use also all deck translates of these charts. Thus
$$
            \pi(g_x z)=\Pi_x(e^{2\pi i z}),\qquad
                  \Pi_x(0)=x,\quad \Pi'_x(0)\ne0 .
$$
Indeed small circles at $x$ have hyperbolic lengths tending to zero by comparison with a punctured disk, so the peripheral transformation is parabolic. Its cyclic quotient is the punctured disk. A small punctured neighborhood lifts to this quotient, and the lift extends across the puncture by boundedness with a simple zero by winding number. Its local inverse gives the extension of $\Pi_x$. The stabilizer at the lifted cusp is exactly the cyclic group displayed above. Discreteness rules out dilations since they would give arbitrarily short translations, and winding number one rules out a proper power. Thus a lift endpoint determines its phase and chart up to translation by an integer. Different phases have different endpoint orbits, as seen from winding about the separate punctures.

Put $x^+=f(x)$. The local inverse taking $x^+$ to $x$ induces a map $A_x:\mathbb D\to\mathbb D$ with
$$
 f\circ\Pi_x\circ A_x=\Pi_{x^+},\qquad A_x(0)=0,\qquad
 A_x'(0)=\frac{\Pi_{x^+}'(0)}{f'(x)\Pi_x'(0)}.
$$
The generator of the punctured disk lifts to a loop under the selected inverse since that branch is regular at $x$. Thus $\Pi_{x^+}$ lifts through the covering $f:f^{-1}Y\to Y$. The lifted generator again goes once around $x$, so this map into $Y$ lifts through $\Pi_x$. The germs give the claimed extension at zero, and there are no other zeros. It cannot be a rotation because the projected image is contained in $f^{-1}Y\subsetneq Y$. Therefore
$$
         \delta_x=-\log|A_x'(0)|>0,\qquad
                 \sum_{x\in X}\delta_x=\nu_X.                      \tag{5}
$$
The same proof works for any marked cycle of nonzero multiplier with finite $P$, proving it is repelling.

In half-plane coordinates write the lift as $B_x(z)=z+b_x(z)$, where $b_x(z)$ is periodic and holomorphic in $e^{2\pi i z}$ including zero, by taking a logarithm of $A_x(w)/w$. By Schwarz's lemma $\Im b_x>0$. For some real $\alpha_x$ and every $y>0$,
$$
 \int_0^1\Im b_x(v+iy)\,dv=\frac{\delta_x}{2\pi},\qquad
 |b_x(v+iy)-\alpha_x|\le\frac{\delta_x}{2\pi}
                              \left(1+\frac1{\pi y}\right).          \tag{6}
$$
These follow from the disk mean and the half-plane Schwarz estimate with value $\alpha_x+i\delta_x/(2\pi)$ at zero. The single-step identity we will use for arbitrary charts $g,h$ at $x,x^+$ is
$$
                  f\circ\pi\circ g\circ B_x\circ h^{-1}=\pi .      \tag{7}
$$

## 2. Simultaneous cusp packing

Give each chart $g$ for $x\in X$ the weight $a_g=\sqrt{\nu_X}$. At scale $t$ put an open horoball $g\{\Im z>t a_g\}$ at its endpoint. Count an endpoint only once. The claim is that all these open horoballs are disjoint at
$$
                              K=4 .
$$
For a pair $g_1,g_2$ with distinct endpoints, write
$$
        g_1^{-1}g_2=\begin{pmatrix}a& b\\c& d\end{pmatrix},
        \qquad ad-bc=1,\qquad c\ne0 .
$$
In the first coordinates the second horoball is a disk based at $a/c$ on the real line with diameter $1/(c^2 t a_{g_2})$. Their contact scale is $1/(|c|\sqrt{a_{g_1}a_{g_2}})$. At that scale the vertical coordinates in the two charts equal the defining heights and the horizontal coordinates are $a/c,-d/c$ respectively. Also $|c|\ge2$. The product of the two positive peripheral transformations has trace $2-c^2$ in a choice of lifts and cannot be elliptic.

The greatest contact scale $T_0$ exists. There are pairs since the deck group is noncyclic and stabilizers are cyclic. In a maximizing sequence, $|c|$ is bounded above and below. Integer translations on the left and right reduce $|a/c|,|d/c|$ to at most $1/2$ and then $b$ is bounded by the determinant. This leaves only finitely many matrices by discreteness, since they belong to a finite union of sets $g_x^{-1}\Gamma g_y$. In particular all open horoballs at $T_0$ are disjoint. Write $H_x=T_0\sqrt{\nu_X}$. In what follows the normalized contact height $s$ of a pair means its contact scale divided by $T_0$. Equivalently,
$$
         s=\max_{u\in\mathbb H}\min_{i=1,2}
                          \frac{\Im g_i^{-1}(u)}{H_{x_i}}.
$$
Assume $T_0\ge K$. Choose a pair with $s=1$. On both sides $H_{x_i}\le1$, since the opposing disk in that chart has diameter $H_{x_i}$ and is disjoint from its unit translate. These two heights remain fixed as we advance each phase along its own cycle.

## 3. One step from a contact to a lower contact

For the current pair $g_i$ at phases $x_i$ with $1/2\le s\le1$ write $H_i=H_{x_i}$, and denote its contact point by $u$, with $g_i^{-1}(u)=t_i+\mathrm i s H_i$. Solve
$$
         B_{x_i}(w_i)=t_i+\mathrm i s H_i,\qquad
       |w_i-(t_i-\alpha_{x_i}+\mathrm i s H_i)|<H_i/48 .           \tag{8}
$$
Indeed at height $y\ge23H_i/48$ the bound in (6) is less than $H_i/48$, since
$$
    |b_{x_i}-\alpha_{x_i}|
     \le\frac{\delta_{x_i}}{2\pi H_i}\left(H_i+\frac{48}{23\pi}\right)
     <\frac{\delta_{x_i}}{3H_i}
     \le \frac{H_i}{3K^2}=\frac{H_i}{48}.
$$
Apply Rouché. Write $d_i=\Im b_{x_i}(w_i)>0$.

For charts $h_i$ of the successor phases $x_i^+$, the points $h_i(w_i)$ project to the same point $f(\pi(u))$ of $Y$ by (7). Changing $h_2$ by a deck transformation makes them a common point $v$. The two maps
$$
                           g_i B_{x_i} h_i^{-1}
$$
then agree on the entire half-plane. They take $v$ to $u$, their compositions with $f\circ\pi$ agree by (7), and $f\circ\pi$ is locally injective at $u$ since $f(\pi(u))\in Y$ is a regular value. Use the identity theorem.

The successor endpoints $h_i(\infty)$ are distinct. Otherwise the common map would approach both distinct $g_i(\infty)$ on a vertical approach in the shared cusp, since $b_{x_i}$ is bounded at infinite height. Let $s'$ be their normalized contact height. At $v$ the new heights divided by $H_i$ are $s-d_i/H_i$. Conversely, the common map takes the new contact to a point whose two normalized heights in the old charts are both strictly above $s'$. Hence
$$
                         s-\max_i(d_i/H_i)\le s'<s.                \tag{9}
$$
In particular no common multiple of the two periods is required.

## 4. The total drop is insufficient

Start at $s=1$ and repeat while $s\ge1/2$. Fix a side and a phase $x$ on its cycle, and write $H=H_x$. At every step with this phase, use the same chart on this side by applying a common deck transformation to the pair. In this chart the opposing horoball of the **fixed packing at scale $T_0$** has diameter $s^2 H$ and is based at the current real coordinate $t_i$. Thus these disks have diameters at least $H/4$. All are distinct even modulo unit translations since their diameters strictly decrease. All their translates are disjoint as open disks. Two disks tangent to the real line from above with disjoint interiors have base points separated by at least the geometric mean of their diameters. Consequently the $t_i$ for this phase are $H/4$-separated modulo one. This proves in particular that the chain must cross below $1/2$ after finitely many steps.

By (8) the corresponding $w_i$ have real parts separated by at least $5H/24$ modulo one. The disks of radius $H/10$ around them are disjoint on the cylinder and lie in $3H/8\le\Im w\le9H/8$. The harmonic mean value property and (6) give
$$
       \sum_{\text{steps at }x}d_i
          \le\frac{100}{\pi H^2}\int_{3H/8}^{9H/8}\int_0^1
                    \Im b_x(t+\mathrm i y)\,dt\,dy
          =\frac{75\delta_x}{2\pi^2 H}.
$$
Divide by $H$ and sum over all phases of this side using (5). The cost is at most $75/(2\pi^2T_0^2)$. Counting both sides separately, even if on one cycle, (9) bounds the entire drop by $75/(\pi^2T_0^2)\le75/(16\pi^2)<1/2$. This contradicts passage below $1/2$. We have proved $T_0<K$.

## 5. Area and the escape case

Each chosen phase now has an embedded horoball modulo translations of hyperbolic area $1/(K\sqrt{\nu_X})$ and these images are pairwise disjoint. For finite $P$ the surface area is $2\pi(\#S-1)$ by Gauss–Bonnet, counting infinity as a puncture. As $T_0<K$ we may even decrease $K$ slightly for the finite collection. Thus
$$
       \sum_X\frac{p_X}{\sqrt{\nu_X}}<8\pi\,(\#S-1).
$$
For a single cycle this gives (2). For a collection with $\nu_X\le\nu_*$ use $\#S\le\#P+\sum p_X$ and absorb the latter term at a cost of a factor two. Taking the supremum over finite collections proves (1).

In the escape case the entire surface has infinite area. Nevertheless the selected cusp neighborhoods at height $h_x=K\sqrt{\nu_X}$ project inside $D(0,12)$. Indeed $h_x\le1$ and $\delta_x\le h_x^2/K^2$. The argument of (8) at any height at least $h_x$ shows every point at that height lies in the image of $B_x$. Now (7) puts its projection in $f^{-1}Y\subset D(0,12)$.

The hyperbolic area of $Y\cap D(0,12)$ is at most $2\pi(\#S+C_0)$ for an absolute $C_0$ by [the flux bound in WeakEscape §1](WeakEscape.md#1-upper-bound-on-the-available-area). The additional punctures all have modulus below three, so the same choice of outer circle works. As before absorb $\sum p_X$ and use $G(c)\asymp2^{-m}$ from the escape radius. This proves (3).

## 6. Marking through a fraction of the child period

Take a quadratic component $U$ of period $p$ with inverse multiplier $g_U$. Choose $c_0\le1/8192$ smaller than the uniform extension margin of [MultiplierSheets](MultiplierSheets.md#uniform-regularity). On any simply connected subdomain of (4), for $c=g_U(v)$, we can mark holomorphically without collisions

* the continued $p$-cycle and every point mapped into it within $n$ iterates, identifying repetitions in this inverse tree,
* the critical segment $0,f_c(0),\ldots,f_c^n(0)$ and every point mapped to zero within $n$ steps,
* infinity.

Indeed the marked cycle continues by the regular lift away from multiplier one. It retains its least period since coincidence with a proper subperiod would persist locally by simplicity for the $p$-iterate. A repetition in the critical segment, a return to zero through time $2n$, or a meeting of the critical segment with the inverse tree of the cycle forces $\#P\le 2n+p$. Then $v\ne0$ forces $\log|v|>0$ by §1 and
$$
             \log|v|>\frac{p^2}{8192(p+n)^2}
$$
by (2), a contradiction. These exclusions also keep all the preimages of zero simple and disjoint from the other marks apart from the designated zero itself. Indeed an intersection with the inverse tree would either put zero on the cycle or send zero to the cycle within $n$ steps. Properness of each monic equation over compact parameter subsets and simplicity of roots now give the markings.

At a primitive multiplier $\zeta$ of order $q>1$ the entire closed child is seen, in the parent multiplier plane, within $B(\zeta,C_1/q^2)$ for an absolute $C_1$ and all sufficiently large $q$. Indeed use [UniformContacts (1)–(3)](UniformContacts.md#1-the-check-for-fact-b-and-the-denominator-step). The displacement in parameter is $O(|g_U'(\zeta)|/q^2)$ and $|g_U''|/|g_U'(\zeta)|=O(q)$ nearby since $|1-\zeta|\ge4/q$. The inverse claim follows by the linear approximation and Rouché. With $n=\lfloor Dp\rfloor$ take for the marking disk a radius
$$
              r=\min\left(1/q,\,c_0/(2(1+D)^2)\right).
$$
Thus if $D=o(q)$ every cross-ratio of four distinct marks changes in the hyperbolic metric on $\mathbb C\setminus\{0,1\}$ by
$$
           O\left(q^{-1}+(1+D)^2/q^2\right)=o(1)
$$
throughout the closed child, uniformly in all parents and turns, by Schwarz–Pick. With $D=bq$ for a sufficiently small absolute $b>0$ the disk still contains the closed child in its inner half and the hyperbolic displacement is bounded.

The exponent in (2) is sharp up to constants. The center of the direct order-$q$ satellite of the main component has $\#P=q$ and a repelling fixed point with multiplier within $C_1/q^2$ of $\zeta$, by the same displacement estimate. Also taking the critical segment through the full child period would force repetition at this center. These checks limit what uniform marking alone can supply. No evaluation of the area follows here.

## 7. A bound in exterior harmonic measure

For harmonic probability $\omega=\Delta G/(2\pi)$, $0<\epsilon\le\nu_*$ and any $0<\beta<1/(8\pi)-2\sqrt\epsilon$, we have
$$
  W_\epsilon=\sum_{0<\nu_X\le\epsilon} p_X/\sqrt{\nu_X},
  \qquad \boxed{\quad\omega\{W_\epsilon>T\}\lesssim_{\beta,\epsilon}
                                      2^{-\beta T}.\quad}          \tag{10}
$$
In particular $\beta=1/64$ works at $\epsilon=\nu_*$. The bound uses all periods and does not require regularity of the projection to the multiplier.

For $e$ slightly larger than $\epsilon$ with $\sqrt e<1/(8\pi)$, any finite selection of repelling cycles with $\nu_X\le e$ and total weight $W$ satisfies
$$
                      G(c)\lesssim 2^{-(1/(8\pi)-\sqrt e) W}.       \tag{11}
$$
This is immediate on $M$. At escape the proof of §5 still applies since $K\sqrt e<1$. Use $W\le8\pi(m+C_0+\sum_X p_X)$ before absorption, with $\sum_X p_X\le\sqrt e\,W$.

Write $dm=dA/\pi$. For each period $p$,
$$
 \int_{\mathbb C}\sum_{p_X=p,\ 0<\nu_X<e}p\,|\nabla\nu_X|^2\,dm
                                                 \le 2e p2^{p-1}.  \tag{12}
$$
To see this, count one copy for each marked phase. For fixed $v$ the polynomial in $c$
$$
          Q_p(c,v)=\prod_{z:f_c^p(z)=z}\left(v-(f_c^p)'(z)\right)
$$
has degree $p2^{p-1}$. Polynomiality follows by symmetry, and all phases satisfy $|z|^2=|c|(1+O(|c|^{-1/2}))$ as $c\to\infty$ by the largest-modulus bound. A marked solution of multiplier $v$ in the indicated annulus is simple as a periodic point. Its linear multiplier factor divides the local product, with all simultaneous phases counted. The area formula with $|\nabla\nu|^2=|\lambda'|^2/|\lambda|^2$ gives (12) by integrating $|v|^{-2}\,dm(v)$ over $1<|v|<\exp(e)$.

Choose $0<\delta<1/4$ small and $e=(1+\delta)\epsilon$ so that
$$
           (1/(8\pi)-\sqrt e)(1-\delta)-(1+\delta)\sqrt\epsilon>\beta.
$$
For sufficiently large $D$ take a smooth cutoff $0\le\chi_D\le1$ supported in $((2D)^{-2},e)$, equal to one on $[((1+\delta)D)^{-2},\epsilon]$, with two derivatives bounded polynomially in $D$. Set $u_D(t)=\chi_D(t)t^{-1/4}$ for $t>0$, zero for $t\le0$, and
$$
          V_D(c)=\sum_{X:\ p_X\le(1+\delta)\sqrt\epsilon D,\ \nu_X>0}
                               p_X u_D(\nu_X)^2 .
$$
This is smooth of compact support. The phases and parameters involved stay bounded. The cutoff vanishes near neutrality. At every limit of a contributing phase, simplicity gives analytic continuation and prevents a drop in period. Summation is invariant under permutation of the local branches.

Take a smooth step $\varphi$ equal to zero below $1-\delta$ and one above $1$, with $0\le\varphi\le1$, and set $b_D=\varphi(V_D/D)$. On the support of $\Delta b_D$ we have $(1-\delta)D\le V_D\le D$, so (11) applies with $W\ge(1-\delta)D$. Moreover by Cauchy–Schwarz and harmonicity,
$$
 \begin{aligned}
       |\nabla V_D|^2&\le4V_D\sum_X p_X |u_D'(\nu_X)|^2|\nabla\nu_X|^2,\\
       \Delta V_D&=\sum_X p_X (u_D^2)''(\nu_X)|\nabla\nu_X|^2 .
 \end{aligned}
$$
Thus (12) costs only a single sum over periods and gives
$$
             \int|\Delta b_D|\,dm\lesssim(1+D)^J
                                         2^{(1+\delta)\sqrt\epsilon D}
$$
for an absolute $J$. Therefore
$$
          \omega\{V_D\ge D\}\le\int b_D\,d\omega
                 =\tfrac12\int G\,\Delta b_D\,dm\lesssim2^{-\beta D}.
$$
If $W_\epsilon>T$ and no individual weight exceeds $T$, all are included unaltered in $V_T$. Otherwise a weight belongs to $[D,(1+\delta)D]$ with $D=(1+\delta)^j T$, $j\ge0$, and contributes at least $D$ to $V_D$. Sum over these scales to obtain (10).
