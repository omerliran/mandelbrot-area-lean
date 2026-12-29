# The critical value and the gluing of dynamical slit banks

Informal argument, 29 December 2026. This supplies the identification of the limiting slit traces needed for the complex-angle calculation. Section 1 uses only continuity on the relevant dynamical fiber. We use the usual parameter and dynamical Böttcher normalizations of [FiniteCuts §5](FiniteCuts.md) and [LinearCuts §2](LinearCuts.md).

Take $f_c(z)=z^2+c$, with escape rate $g_c$, and let $\Psi$ be the inverse parameter exterior map. Angles are in radians modulo $2\pi$. Write
$$
 R=e^r>1,\qquad W=R^2 e^{2it},\qquad c=\Psi(W),\qquad
         W_*=e^{2it},\qquad c_*=\Psi(W_*).
$$
The last value denotes radial landing, where it exists. For escaping $c$ the top dynamical inverse $\psi_c$ on $|\zeta|>R$ is normalized by $\psi_c(\zeta)/\zeta\to1$. In particular
$$
      \psi_c(W)=c,\qquad g_c(0)=r,\qquad g_c(c)=2r.
$$
Write $\psi_*=\psi_{c_*}$, defined on $|\zeta|>1$. Take $t/\pi$ irrational. This excludes a null set and keeps the different ranks of cuts separate.

**Claims.** For almost every $t$ at which the parameter lands and $\psi_*$ extends continuously to the circle, one has
$$
   \psi_*(e^{2it})=c_*,\qquad
              \psi_*(e^{it})=\psi_*(-e^{it})=0.                    \tag{1}
$$
For every such $t$, every $R>1$, and every pair of slit directions $\alpha,\beta$ identified in the escaping coordinate,
$$
                         \psi_*(e^{i\alpha})=\psi_*(e^{i\beta}).    \tag{2}
$$
The pairings with their orientations are in §3. The slit chart fills the plane up to a planar null set and gives the complete regular equipotentials after gluing the finitely many pairs at that height, by §4. No global continuity assertion for parameter landing is needed.

## 1. Pass to the diagonal in a uniform norm

In [FiniteCuts §5](FiniteCuts.md), for $x=1/W$ and $y=W/\zeta^2$ the holomorphic bidisk function is
$$
                H(x,y)=\psi_c(\zeta)/\zeta,\qquad
                H(x,x)=x\Psi(1/x).
$$
The sign choice of $\zeta$ has no effect by oddness. The equations apply first for $0<|x|,|y|<1$ and extend over the axes. Also $|H|\le4$. Indeed $|c|\le2|W|$ there by the parameter bound in FiniteCuts. At a point $|z|>4|\zeta|$ one has $|z|>4$ and $|c|<|z|^2/8$, so induction using $|f_c(z)|\ge|z|^2/2$ gives $e^{g_c(z)}\ge|z|/2>|\zeta|$. Apply this to exclude such a value for $z=\psi_c(\zeta)$.

For almost every unit $\xi$, the radial parameter limit $c_\xi=\Psi(1/\xi)$ exists by bounded radial convergence of $x\Psi(1/x)$. At each such point, simultaneously for every $y\in\mathbb D$,
$$
 H_\xi(y):=\lim_{q\uparrow1}H(q\xi,y)
       = \psi_{c_\xi}(\zeta_\xi)/\zeta_\xi,\qquad
       \zeta_\xi^2=1/(\xi y),                                      \tag{3}
$$
with value one at $y=0$. Indeed the limiting coordinates have modulus strictly greater than one when $0<|y|<1$. The inverses converge locally uniformly there as the parameters approach $c_\xi$. This follows by the finite inverse construction from high up as in LinearCuts, or by normal families, since on every compact exterior subannulus they are uniformly bounded and eventually defined. Each subsequential limit has normalized leading term $\zeta$ and satisfies the inverse functional equation, so its Laurent germ at infinity is the uniquely normalized one. This also proves convergence at moving coordinates converging inside that domain.

We justify the uniform version of (3) carefully. Fill in zero data on the null set where the parameter does not land. For each polynomial $P$ with rational real and imaginary coefficients, define
$$
        b_P(\xi)=\sup_{y\in\mathbb D}|H_\xi(y)-P(y)|.
$$
This is a bounded Borel function by taking a countable dense set of $y$. Scalar Poisson representation at every fixed $y$ gives
$$
       \sup_{y\in\mathbb D}|H(q\xi,y)-P(y)|
                       \le (\mathcal P_q b_P)(\xi),               \tag{4}
$$
where $\mathcal P_q$ is the circle Poisson average. Outside one null set, $(\mathcal P_q b_P)(\xi)\to b_P(\xi)$ for all these countably many $P$. At every remaining landing where the dynamical inverse is continuous on the closed exterior, (3) belongs to the disk algebra. Approximate it uniformly by these polynomials, for instance by first dilating into the disk then using Taylor polynomials. The triangle inequality in (4) now gives
$$
          \lim_{q\uparrow1}\sup_{y\in\mathbb D}
                  |H(q\xi,y)-H_\xi(y)|=0.                         \tag{5}
$$
This argument does not require continuity of the other boundary fibers. It uses no measure-zero inference from a two-variable almost everywhere statement to a diagonal.

Apply (5) at $\xi=e^{-2it}$, $q=R^{-2}$ and $y=q\xi$. The diagonal identity and continuity of $H_\xi$ give $\xi c_*=H_\xi(\xi)=\xi\psi_*(e^{2it})$. The doubling and reflection in the argument of $\xi$ preserve circle null sets under inverse image. Equation (1) follows from the boundary functional equation $f_{c_*}(\psi_*(\zeta))=\psi_*(\zeta^2)$.

One useful stronger conclusion, by putting $y=W_*/\zeta^2$, is
$$
         \sup_{|\zeta|\ge1}
          \left|\frac{\psi_c(R\zeta)}{R\zeta}
                  -\frac{\psi_*(\zeta)}{\zeta}\right|\longrightarrow0 .
                                                                    \tag{6}
$$
The boundary of the top chart is included by continuity from outside. Indeed on $|z|=R$ the expression $\psi_c(z^2)-c$ is holomorphic nearby and has only the two simple zeros $z=\pm R e^{it}$. The exterior square root extends continuously to the circle with value zero at these tips.

## 2. The radial slit chart

At height $s=\log|\zeta|>0$ delete precisely the following closed-ended segments from the exterior, leaving the unit circle outside the domain.
$$
 \mathcal S_{j,\alpha}=\{e^{s+i\alpha}:0<s\le2^{-j}r\},\qquad
       j\ge0,\qquad 2^j\alpha=t\pmod\pi .                          \tag{7}
$$
They are locally finite. Let $\Omega$ denote the remaining connected open set. Different ranks have different angles since $t/\pi$ is irrational. By LinearCuts §2 the top chart continues to a holomorphic injection $\chi:\Omega\to\{g_c>0\}$ along the unbroken rays, with
$$
    g_c(\chi(\zeta))=\log|\zeta|,\quad
    f_c(\chi(\zeta))=\chi(\zeta^2),\quad
    \chi(-\zeta)=-\chi(\zeta).
$$
In detail, squaring preserves $\Omega$. On successive lower strips take the square root of $\chi(\zeta^2)-c$ determined by continuation down each ray from above. A zero requires height $r$ and direction $t\bmod\pi$ because $\chi(\zeta^2)=c$ then lies in the top chart. Where the doubled angle already has a cut, its pullback at the corresponding heights is excluded. This gives compatible local continuations by holomorphic lifting along the compact ray segments to high level. The negative symmetry holds by continuation from infinity. Injectivity follows by doubling until the top chart. Distinct coordinates with the same image must be opposite at the last distinct step, forcing a zero of $\chi$ there, which has been excluded.

For a rank $j$ slit the angle $2^{j+1}\alpha=2t\bmod 2\pi$ never belongs to a cut. Along either bank at $0<s<2^{-j}r$ the prospective images solve
$$
        f_c^{j+1}(z)=\chi(e^{2^{j+1}s+2it}).                     \tag{8}
$$
The right side has potential $2^{j+1}s<2r$, below every critical value of $f_c^{j+1}$. Thus these bank limits exist and are real analytic in $s$, with holomorphic continuations in a neighborhood of every open bank point. To see the limit locally, invert near each of the finitely many simple roots in (8) and use connectedness of the one-sided neighborhood. At the tip the right side equals $c$, so the prospective tip images are roots of $f_c^j(z)=0$. Each root is simple for $f_c^j$ since $0$ escapes. It is a double root for $f_c^{j+1}(z)=c$, and the doubled-coordinate function on the right has nonzero complex derivative at the tip. Thus the two banks at each tip have the same limiting value there, with ordinary square-root branching. In particular the open banks of a single slit have distinct images near the tip. This also follows by continuing the two local inverse branches around the slit endpoint in a punctured disk with a single radius removed.

## 3. Pair directions and orientations

Use $+$ for the side approaching a slit from larger angles and $-$ for the other side. At rank zero the two tips are both zero. On each rank-zero slit the two banks have opposite images by the two roots in (8), and at opposite directions equal-side values differ by a minus sign by oddness. Therefore the $+$ bank at $t$ is glued to the $-$ bank at $t+\pi$ and conversely.

At rank $j$, each of the $2^j$ simple roots of $f_c^j(z)=0$ is the tip image of precisely two directions. This follows by induction. The two half-angle lifts of any direction at the preceding rank have opposite tip images by oddness and square to the same value after subtracting $c$ from the preceding tip image. That difference is nonzero since no forward orbit of $c$ hits zero. Thus each pair of preceding directions supplies exactly two new pairs, one pair for each of the two distinct preimages.

Pairs at a common tip always glue $+$ to $-$ and $-$ to $+$ throughout the open banks. Indeed doubling preserves the side orientation, and $f_c$ is univalent near every tip image of positive rank. This gives the claim near the tip from the preceding rank, and unique continuation of the simple roots in (8) gives it on the entire interval. All other open-bank values at the same rank are distinct from this pair, by the distinct roots near the tips and the same continuation.

Different ranks cannot give equal values at a common height, including endpoints. For $j<k$ apply $f_c^{k+1}$ to such a coincidence. From rank $k$ one gets the regular direction $2t$, and from rank $j$ the regular direction $2^{k-j}2t$, both at the same height, contradicting injectivity and irrationality. Nor can an image in $\chi(\Omega)$ equal a bank or tip image, since applying $f_c^{j+1}$ as in (8) forces the original direction and height to be excluded by (7).

**Explicit labels.** Two different rank-$j$ directions are paired if and only if
$$
        \operatorname{sgn}\sin(2^l\alpha-t)
             =\operatorname{sgn}\sin(2^l\beta-t)
                       \qquad(0\le l<j).                           \tag{9}
$$
Indeed the two top rays in directions $t,t+\pi$ down to their tips, closed through $0$ and $\infty$, are together a Jordan curve on the sphere, by injectivity and the top chart limits. Every positive-rank ray from infinity down to its tip lies on the side prescribed by its initial sign at infinity. It cannot cross either top ray above height $r$ by injectivity, and below that height it is disjoint by potential. At height $r$ its value is nonzero by the top chart formula. Thus a common tip implies equal signs. Apply the same argument to all earlier forward images, which also give positive-rank common tips. The length-$j$ word in (9) determines exactly two rank-$j$ angles. Start at $t$ or $t+\pi$ and lift back by halving, choosing at each step the unique one of the two choices with the required sign. Ties are excluded by irrationality. Since the geometric classes already have cardinality two, this proves (9) and independence from $R$. In particular the two final doubled angles at step $j$ differ by $\pi$.

## 4. Image, area and equipotentials

First the complement of $\chi(\Omega)$ in $\{g_c>0\}$ has area zero. On the portion $2^n g_c>r$, represent $f_c^n(z)$ by its unique top coordinate. Unless its direction is one of the finite list $2^{n-j}t$ for $0\le j<n$, **all** $2^n$ roots of that coordinate are in $\Omega$. Their images under $\chi$ exhaust the $2^n$ preimages of $f_c^n(z)$, hence include $z$. The exceptional top rays have area zero, as do their polynomial preimages, by local univalence away from finitely many critical points. Take the countable union over $n$.

Consequently every point of $\{g_c>0\}$ is attained by the chart or by the banks and tips. Approximate the point by points in the chart image, possible by the preceding area conclusion. The coordinate moduli converge to the exponential of the positive potential. Take a convergent subsequence of arguments, passing to one side if necessary. Local finiteness and the bank and tip limits above give the claim. Together with §3 this identifies the precise gluing.

For completeness the remaining filled set $K_c=\{g_c=0\}$ has area zero in this escaping case. Write $m$ for planar Lebesgue measure in the following argument. Choose $r<h<2r$ and take $U=\{g_c<h\}$. This is the inside of a top coordinate circle, a bounded Jordan disk by the univalent top chart. It avoids $c$. The two holomorphic inverse branches $h_\pm$ of $f_c$ on $U$ have disjoint images with union $\{g_c<h/2\}$ relatively compact in $U$. In disk coordinates on $U$ choose an intermediate concentric disk $V\Subset U$ containing the closure of that union. For each finite inverse composition $H$, distortion on $V$ is bounded by a common constant. Apply Koebe in the disk coordinate on $U$ and use bounded distortion of that fixed coordinate on $\overline V$. In particular
$$
         m(H(h_+(V)\cup h_-(V)))\le(1-\eta)m(H(V))
$$
for some $\eta>0$ independent of the composition. The omitted piece of $V$ has a fixed positive area. At equal word length the images are disjoint, and their union covers $K_c$. The geometric area decrease proves the assertion. This constant need not be uniform in $R$.

At a regular height $s>0$, meaning $s\ne 2^{-j}r$ for all $j\ge0$, there are finitely many cut directions present. Put $m$ equal to the least integer with $2^m s>r$. When $m>0$, one has $r<2^m s<2r$. Then the entire sublevel at height $s$ is the $m$-fold pullback of a top disk at height $2^m s$ by univalent inverse branches. Every intermediate target disk avoids $c$. The boundary of the sublevel at $s$ consists of $2^m$ disjoint regular analytic Jordan curves, with one curve when $m=0$. Each maps bijectively onto the top circle under $f_c^m$, so its total angular length in the slit coordinates is $2\pi/2^m$ by angle multiplication along the arcs. Equivalently, split the angular circle at all present cut directions and map each open interval by $\chi$. The preceding surjectivity and injectivity statements, together with §3, say these are exactly the boundary arcs once each, with their ends joined by the opposite-side pairings. Holomorphic local coordinates agree at a joined end since both are regular inverses of the same covering in (8) after the angular shift.

Increasing angle on the arcs gives positive orientation around the sublevel components. The outward normal is in the direction $\partial_s\chi(e^{s+iu})$, and the arc length element is $|\partial_s\chi(e^{s+iu})|\,du$. For a continuously differentiable function $v$ near these boundaries,
$$
    \int_{\{g_c=s\}}\partial_{\mathbf n}v\,d\ell
           =\int_0^{2\pi}\partial_s(v\circ\chi)(e^{s+iu})\,du ,
$$
where the derivative on the right acts on the full radial expression. The finitely many endpoints are immaterial to these integrals. Opposite-side matches have identical radial parametrizations along each open slit, by §3.

## 5. Passing a fixed pair to the limit

Fix $t$ as in (1), fix a rank $j>0$ and a rank-$j$ direction $\alpha$. Consider the connected image, including the tip, of the segment
$$
                  e^{s+i\alpha},\qquad 2^{-j}r\le s\le r .
$$
It lies above the cut except for its endpoint. Its $j$-th forward image is given by
$$
                \psi_c(e^{2^j s+i\,2^j\alpha}).
$$
The radius here ranges from $R$ to $R^{2^j}$. By (6), continuity of $\psi_*$ and (1), the entire forward image tends uniformly to zero as $R\downarrow1$, with $j$ fixed. The original segments have uniformly bounded images by escape and boundedness of the parameters. Consequently their images approach the finite set of roots of $f_{c_*}^j(z)=0$, in the sense of the maximum distance to that set. Otherwise a convergent sequence gives a limit contradicting continuity of the fixed iterate.

Take disjoint small neighborhoods of those distinct roots. For every sufficiently small $r$ the whole image stays in one such neighborhood by connectedness. Its initial point at $s=r$ converges to $\psi_*(e^{i\alpha})$ by (6). Shrinking the neighborhoods, the actual tip therefore converges to that same point. This needs no assertion about rates of separation as $j$ grows.

If $\alpha,\beta$ are paired, §3 gives the same pairing for every $R$ with the fixed $t$. Their actual tip images coincide for all those $R$. Letting $R\downarrow1$ proves (2) for this pair. Rank zero follows directly from (1). The argument holds for every fixed rank and direction for the same $t$, with no new exceptional angles. It identifies all pairs used by the escaping gluing, without asserting that these exhaust the identifications in the limiting Julia set.
