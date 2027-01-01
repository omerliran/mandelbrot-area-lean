# Area lost across the splitting dynamical contours

1 January 2027. Informal proof. This estimate concerns parameters **outside** the Mandelbrot set. The application to the [actual contact trace](FilteredMoments.md) gives a quantitative test for attempts to replace conjugation by a holomorphic observable. It does not decide the value of the area.

Write $f=f_c$, $f_c(z)=z^2+c$. Use the dynamical escape rate
$$
 g(z)=\lim_{j\to\infty}2^{-j}\log^+|f_c^j(z)|,\qquad
                 \gamma=g(c)=G_M(c)>0 .
$$
In particular $g(0)=\gamma/2$. Use ordinary plane area in this note. For $0<\gamma<1/2$ define
$$
 k=\lceil\log_2(1/\gamma)\rceil,\qquad
 B_k=32\pi+128\sqrt2\,k(k+1),\qquad
 \tau=\frac{\log(1+1/B_k)}{k+1}.
$$
Thus $\tau\gtrsim 1/\log^3(2/\gamma)$. Our estimates, uniform for small $\gamma$ and all $m\ge1$, are
$$
 \boxed{\begin{aligned}
 \operatorname{area}\{g<2^{-m}3\gamma/4\}
      &\le C e^{-\tau m},\\
 \sum_{f^m(z)=z}|(f^m)'(z)|^{-2}
      &\le C\gamma^{-6}e^{-\tau m},\\
 |(f^m)'(z)|&\ge e^{\tau m/2}\qquad(f^m(z)=z).
 \end{aligned}}                                                     \tag{1}
$$
In particular the upper exponential growth rate of the absolute squared inverse multiplier sum is at most $-\tau$. The estimates do not use cancellation of complex phases.

## 1. A shell with one saddle per parent

Put
$$
 \Omega_j=\{g<2^{-j}3\gamma/4\},\quad
 A_j=\operatorname{area}(\Omega_j),\quad \Delta_j=A_j-A_{j+1}.
$$
The function $g$ is harmonic in escape with $g\circ f=2g$ and nonvanishing gradient near infinity. These facts follow from the normalized Böttcher coordinate near infinity and iteration. Its critical points in escape are precisely the preimages of zero, each a simple saddle. Indeed one can iterate to near infinity in a neighborhood of any escaping point. The critical factor occurs just once since the critical orbit escapes. The critical heights are $\gamma/2^{j+1}$ for $j\ge0$. Flow from large circles of constant $g$ thus gives a single smooth Jordan level at every height above $\gamma/2$. In particular $\Omega_0$ is a disk in the topological sense.

The critical values of $f^j$ all have height at least $\gamma$. Hence $\Omega_j$ consists of $2^j$ Jordan disks with closures mapped conformally by $f^j$ onto the closure of $\Omega_0$. Indeed the inverse branches exist on a slightly larger disk by absence of critical values. These statements continue to hold if $3\gamma/4$ is replaced by any regular height in $(\gamma/2,\gamma)$.

Fix $n\ge0$. Use the same scaled height $s=2^n g$ on the next $k+1$ levels. Choose one regular contour at each height
$$
             s_l\in 2^{-l}(5\gamma/8,3\gamma/4)
                           \qquad(0\le l\le k).
$$
On smooth portions use its local harmonic conjugate $\theta$ measured in radians. Write $Z(s,\theta)$ for the local inverse of $s+i\theta$. Thus
$$
 |\partial_s Z|=|\partial_\theta Z|,\qquad
                  dA=|\partial_\theta Z|^2\,ds\,d\theta .           \tag{2}
$$
Each loop at level $l$ has total angular length $2\pi\,2^{-l}$, since $f^{n+l}$ maps it once onto an outer loop with conjugate increment $2\pi$ for $g$.

Between consecutive chosen levels each parent encloses just one saddle in the intervening shell and splits into two children. To see this, apply $f^{n+l}$ to the parent at level $l$. The upper height becomes a number in $(5\gamma/8,3\gamma/4)$, and the next becomes one in $(5\gamma/16,3\gamma/8)$. Only zero is critical for $g$ between them. The saddle has two upward and two downward gradient arms, reaching the corresponding boundary loops. Off the arms, following the gradient is a smooth bijection between the cut contours. This uses uniqueness of the flow and compactness of the shell away from its only stationary point. The angular coordinates differ by translation on each matched interval since the conjugate is constant along a gradient line.

The upper loop loses two points. Each lower loop loses one, since a complete uncut circle cannot correspond to one of the two open upper intervals. Thus each child, cut at one point, comes from one connected open arc of its parent. In composing, retain only earlier cuts within that arc and add the one new cut. Consequently each final loop can be partitioned into at most $k+1$ open arcs up to endpoints, even counting an extra coordinate seam. Their maps to **all** intermediate levels are translations on the arcs. Together the arcs of all final loops cover each intermediate contour once except for finitely many endpoints. This argument uses no assumption that a descending arm continues past every later saddle.

## 2. A displacement estimate for successive levels

Write $X_l$ for the complex position on the chosen contours at level $l$. A prime denotes angular derivative. By averaging (2) over the available height interval we can choose each $s_l$ so that
$$
              \int |X_l'|^2\,d\theta\le
                      8\cdot 2^l\Delta_{n+l}/\gamma .                \tag{3}
$$
The integrals sum over all loops. Use the partition of §1 for those choices. For each final arc $I$ measure the earlier $X_l$ in the transported angular coordinate on $I$ and put
$$
 H_l=X_{l+1}-X_l,\qquad
 D_l=\Delta_{n+l}+\Delta_{n+l+1}\qquad(0\le l<k).
$$
On these separate arcs the following two estimates have reciprocal scale factors,
$$
 \begin{aligned}
 \sum_I\|H_l\|_{2,I}^2&\le\gamma 2^{-l}D_l,\\
 \sum_I\|H_l'\|_{2,I}^2
        &\le 16\cdot 2^l(\Delta_{n+l}+2\Delta_{n+l+1})/\gamma .
 \end{aligned}                                                       \tag{4}
$$
The first follows by integrating $\partial_s Z$ on radial segments of length at most $\gamma 2^{-l}$ in the $s$ coordinate and applying Cauchy–Schwarz. The physical shell lies in $\Omega_{n+l}\setminus\Omega_{n+l+2}$, and the matched paths cover the shell once up to the exceptional arms of zero area. Thus (2) gives the bound. The second follows from (3) at the two levels. There is no angular differentiation across a cut. Multiplication and Cauchy–Schwarz give
$$
             \sum_I\|H_l\|_{2,I}\|H_l'\|_{2,I}
                    \le 4\sqrt2\, D_l .                             \tag{5}
$$

We use the interval estimate $\operatorname{diam}(H(I))^2\le8\|H\|_{2,I}\|H'\|_{2,I}$. For any two values project onto the direction of their difference. If the endpoint projections have the same sign, the squared difference is at most the variation of the squared projection. Otherwise split at a zero and use at most twice this variation. The integral estimate for the variation follows by differentiating the square and using Cauchy–Schwarz. This even gives constant four. There is no penalty depending on the shortest arc.

## 3. Loss of area and expansion of periodic orbits

On one final loop the $X_0$ diameters of its arcs sum to at most
$$
     \left(\ell \sum_{I\ \mathrm{on\ loop}}\|X_0'\|_{2,I}^2\right)^{1/2},
                   \qquad\ell=2\pi\,2^{-k}.
$$
On each arc $X_k=X_0+\sum_{l<k}H_l$. Only $X_k$ needs to be continuous across the ends of the arcs to bound the loop diameter by the sum of these arc diameters. Apply the preceding interval estimate and Cauchy–Schwarz over at most $k(k+1)$ pairs $(l,I)$ on this loop. We get
$$
 \operatorname{diam}(\mathrm{loop})^2
 \le 2\ell \sum_{I\ \mathrm{on\ loop}}\|X_0'\|_{2,I}^2+
      16 k(k+1)\sum_{l,I\ \mathrm{on\ loop}}\|H_l\|_{2,I}\|H_l'\|_{2,I}.
$$
A bounding rectangle gives enclosed area at most diameter squared. These lower loops enclose $\Omega_{n+k+1}$. Sum, use (3) and (5), and note $\sum_{l<k} D_l\le 2(A_n-A_{n+k+1})$. Thus
$$
 \boxed{\displaystyle A_{n+k+1}\le
   \frac{32\pi}{2^k\gamma}\Delta_n+
        128\sqrt2\,k(k+1)(A_n-A_{n+k+1}).}                          \tag{6}
$$
Since $2^k\gamma\ge1$ this gives $A_{n+k+1}\le(1+1/B_k)^{-1}A_n$, whence $A_m\le (1+1/B_k) A_0 e^{-\tau m}$ by iteration and monotonicity. For small $\gamma$ one has $|c|\le3$ by compactness of the parameter sublevels and $M\subset\{|c|\le2\}$. In particular $A_0$ is uniformly bounded by the elementary escape estimate outside a large fixed disk.

If $z\in K_c=\{g=0\}$ there is a disk of radius at least $c_0\gamma^3$ centered at $z$ inside $\Omega_0$, for an absolute $c_0>0$. In fact $|f^i(z)|\le3$. For $|w-z|\le7^{-j}$ induction gives $|f^i(w)-f^i(z)|\le7^{i-j}$ through $i=j$. Hence $g(w)\le C2^{-j}$ by the uniform bound on the disk of radius four. Take $j=\lceil\log_2(2C/\gamma)\rceil$ and use $\log_2 7<3$.

For each component $V$ of $\Omega_m$ the inverse branch $h:\Omega_0\to V$ has at most one fixed point, by the disk Schwarz lemma since $V$ is relatively compact in $\Omega_0$. Every periodic point fixed by $f^m$ is obtained in this way. At its point $z$ the disk just proved and submean give
$$
       |(f^m)'(z)|^{-2}=|h'(z)|^2
                 \le C\gamma^{-6}\int_{\Omega_0}|h'|^2\,dA
                 = C\gamma^{-6}\operatorname{area}(V).
$$
Sum to obtain the second inequality of (1). Apply it to the single periodic point at all iterates $jm$ and take $j$th roots with the parameter fixed. The prefactor disappears, giving the last part of (1).

## 4. Two further consequences

For $r\ge2$, (1) implies
$$
 \sum_{f^m(z)=z}|(f^m)'(z)|^{-r}
          \le C\gamma^{-6} e^{-\tau r m/2}.                           \tag{7}
$$
Indeed apply the last part of (1) to the additional $r-2$ powers. In particular the critical orbit determinants of [OrbitOrders (1)](OrbitOrders.md) at each order $j\ge2$ have no zero for $|t|<e^{j\tau/2}$. To see this, at each iterate subtract the vanishing point index. With $\Lambda=(f^m)'(z)$ this gives
$$
 m[t^m]\log S^{[j]}(t,c)
   =-\sum_{f^m(z)=z}\frac{\Lambda^{-j}}{1-\Lambda^{-1}} .
$$
The bound (7) and $|1-\Lambda^{-1}|\ge 1-e^{-\tau m/2}$ prove convergence of the logarithm on the stated disk. The exponential agrees with the determinant germ and continues it without zeros there.

The same argument about areas yields a dimension estimate,
$$
       \dim_{\rm H} K_c\le\frac{2\log2}{\log2+\tau}.                  \tag{8}
$$
Indeed at fixed $c$ the compact set $K_c$ lies in the disk $\Omega_0$. Take a compact connected neighborhood consisting of finitely many closed disks in $\Omega_0$ joined by finitely many polygonal paths there. On this neighborhood submean bounds each inverse derivative $|h'|$ by $C_c\sqrt{\operatorname{area}(V)}$. Integrating along paths of bounded length gives the same bound, up to a constant, for $\operatorname{diam}(h(K_c))$. At depth $m$ these $2^m$ sets cover $K_c$ and the sum of their squared diameters is $O_c(e^{-\tau m})$. For $0<s<2$, Hölder bounds the sum of their $s$th powers by
$$
            C_{c,s}\exp\big(m((1-s/2)\log 2-s\tau/2)\big).
$$
This tends to zero above the right side of (8), proving the claim. This estimate concerns the dynamical set for each escaping parameter. It places no dimension bound on the boundary in parameter space.

## 5. A prefactor polynomial in the logarithm

We can improve the prefactor in the absolute estimate (1). For $L=1+\log(1/\gamma)$ and every $m\ge1$ we obtain
$$
 \boxed{\displaystyle
   \sum_{f^m(z)=z}|(f^m)'(z)|^{-2}
       \le \frac{C L^2}{(1-e^{-\tau m/2})^2}\, e^{-\tau m}.}         \tag{9}
$$
Here $\tau$ is unchanged. Two observations are useful.

First, every step through (6) applies to the areas of $F(\Omega_j)$ for any univalent holomorphic map $F$ defined on a neighborhood of $\overline\Omega_0$. Use $F\circ Z$ in (2). Its angular and height derivative norms agree, and the transformed area is exactly what pays for (3)–(5). The contours are Jordan loops and the arc assignments are unchanged. Thus, with no dependence on $F$,
$$
        \int_{\Omega_j}|F'|^2\,dA
            \le 2e^{-\tau j}\int_{\Omega_0}|F'|^2\,dA.               \tag{10}
$$

Second, let $P=\{f^i(0):i\ge1\}$ and
$$
     d(z)=\min(1,\operatorname{dist}(z,P)),\qquad
     \omega(z)=1+\sum_{x\in P,\ |x|\le10}|z-x|^{-2}.
$$
For $|z|\le4$ we have $\omega(z)\ge d(z)^{-2}$. The finite list has $O(L)$ elements since their Green heights double from $\gamma$. Each mark is at distance at least $e^{-C L}$ from $\overline\Omega_0$.

For the distance claim note that $|g(z)-\log^+|z||\le\log 4$ for $|c|\le3$, by iterating
$$
       \max(1,|z|)^2/4\le \max(1,|f(z)|)\le4\max(1,|z|)^2 .
$$
Take $j$ with $2^j\gamma\in[32,64)$. The image of a mark has modulus at least $\exp(2^j\gamma)/4$, while a point of $\overline\Omega_0$ maps to modulus at most $4\exp(3\cdot 2^j\gamma/4)$. These bounds differ by more than one. The latter orbit stays in a uniformly bounded disk through time $j$. Two starting points at distance smaller than $e^{-C L}$ would therefore remain within one throughout those $j=O(L)$ steps by the difference of squares, for large enough $C$. This proves the separation.

Use (10) for $F(z)=z$ and for branches of $\log(z-x)$ at each listed mark. Such a branch is univalent by exponentiation and exists on a slightly larger Jordan disk with height still below $\gamma$. The initial integral for each mark is $O(L)$ by polar integration and separation. Thus
$$
                \int_{\Omega_j}\omega\,dA
                       \le C L^2 e^{-\tau j}.                       \tag{11}
$$

Put $\delta=1-e^{-\tau m/2}$ and $r_z=\epsilon\delta d(z)$ with a small absolute $\epsilon>0$ at each fixed point $z$ of $f^m$. The inverse branch $h_z$ fixing $z$ exists throughout the disk of radius $d(z)$. On $D(z,10r_z)$ its derivative norm is less than one by Koebe distortion and $|h'_z(z)|\le1-\delta$ from (1). Indeed the distortion factor is at most $1+C\epsilon\delta$ there. Consequently
$$
          V_z=h_z(D(z,r_z))\subset D(z,r_z).
$$
These images are disjoint. If $V_z,V_y$ meet, with $r_z\ge r_y$, then $|z-y|<2r_z$ and $D(y,r_y)\subset D(z,10r_z)$. The inverse branches agree at the forward image of the intersection point and hence agree throughout $D(y,r_y)$. Thus $h_z$ fixes both points in its disk of strict contraction.

On $V_z$ we have $d(w)\asymp d(z)$ by the Lipschitz property of $d$. By submean for the inverse derivative,
$$
       \int_{V_z}\omega\,dA
          \ge c\,d(z)^{-2} \pi r_z^2 |h_z'(z)|^2
          \ge c'\delta^2 |(f^m)'(z)|^{-2}.                         \tag{12}
$$
The image $f^m(V_z)$ lies in a fixed bounded disk, so $g$ there is uniformly bounded. Choose $j_0=O(L)$ such that this bound is less than $2^{j_0}3\gamma/4$. For $m\ge j_0$ the union of the $V_z$ is contained in $\Omega_{m-j_0}$. Use (11) and $\tau j_0=O(1)$. For $m<j_0$ the union is in a fixed bounded disk at distance at least $c e^{-C L}$ from $P$, since the fixed points are in $\Omega_0$. Thus its integral of $\omega$ is again at most $C L^2 e^{-\tau m}$ by polar integration. Sum (12) to prove (9).

The logarithmic prefactor concerns the pointwise absolute trace. Replacing a parameter contour integral by this bound alone would omit the length of that contour.
