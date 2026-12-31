# A discrete part of the dynamical resolvent

Informal argument for review, 31 December 2026. We identify all point masses for a family of positive measures from the dynamical Grunsky matrices of the quadratic family. Pointwise contraction alone would allow many other masses. The main ingredients are injectivity of landing off the Chebyshev case, the two diagonal scale factors, and a uniform estimate near the Chebyshev case which controls frequencies growing to infinity. We also test whether this determines the area.

Use $f_c(z)=z^2+c$, filled Julia set $K_c$, escape rate $g_c$, dynamical inverse Böttcher map $\psi_c$ and monic parameter inverse Böttcher map $\Psi$. Write
$$
 \Psi(w)=w+b_0+\sum_{n\ge1}b_n w^{-n},\qquad
 c(s)=\Psi(1/s),\qquad C(s)=s c(s).
$$
On $H=\ell^2(\mathbb N_{>0})$ let $N=\mathrm{diag}(n)$ and
$\mathcal D=\{x\in H:\sum n|x_n|^2<\infty\}$ with squared norm $\sum n|x_n|^2$. Use inner products linear in the first variable. The symmetric normalized Grunsky matrix $S(c)$ is given by Faber polynomials
$$
 \frac{F_n^c(\psi_c(v))}{\sqrt n}
   =\frac{v^n}{\sqrt n}+\sum_{m\ge1}\frac{S_{mn}(c)}{\sqrt m}v^{-m}.
$$
Define
$$
 U_{mn}(s)=s^{(m+n)/2}S_{mn}(c(s)),\qquad
 E_{mn}(s)=s^{m+n} S_{mn}(c(s)).
$$
The entries with $m+n$ odd vanish. The entries of $S$ are polynomials in $c$ of degree at most $(m+n)/2$, by homogeneity and $\psi_c(v)^2=\psi_c(v^2)-c$. Since $2g_c(0)=g_c(c)=-\log|s|$, the map $v\mapsto\sqrt{s}\,\psi_c(v/\sqrt{s})$ is univalent on $|v|>1$. Thus $U$ is a holomorphic contraction on the disk and
$$
       E=Z U Z,\qquad Z=\mathrm{diag}(s^{n/2}),\qquad \|E\|\le |s| .
$$
Either square root gives the same $E$. These facts also occur in [HalfSize §3](HalfSize.md). The known [fiber orthogonality](AtOne.md#orthogonality-on-the-dynamical-fibers) gives unitary radial limits almost everywhere, though this will not be needed.

For a fixed contraction $V$ on $H$ put
$$
         H_V(s)=2(I-VE(s))^{-1}-I.
$$
It has positive real part and value $I$ at zero. Its representing positive measure $\Sigma_V$ on the unit circle has total mass $I$, in the weak operator sense. The main assertion is
$$
 \boxed{\ \Sigma_V(\{\zeta\})=0\quad(\zeta\ne -1),\qquad
        \Sigma_V(\{-1\})=\tfrac12 J J^*.\ }                      \tag{1}
$$
Here $J$ is the inclusion of the closed subspace $\mathcal D\cap\ker(I-V)$ of $\mathcal D$ into $H$, with the indicated $\mathcal D$ norm on its domain. For instance for $V=I$ the mass is $(2N)^{-1}$. The first coordinate mass is $1/2$ for every contraction fixing $e_1$ and every other atom of this scalar measure vanishes. No assertion about the continuous part being absolutely continuous is implicit.

## 1. A regularity obstruction on a single fiber

For $c\in M$ we have
$$
  y\in\mathcal D,\quad S(c)y\in\mathcal D,\quad
  \|S(c)y\|=\|y\|,\quad y\ne0\quad\Longrightarrow\quad c=-2 .    \tag{2}
$$
Indeed let $L(t)=\psi_c^*(e^{it})$ at radial landings. Write $S=S(c)$ and truncate $y$ to $y^{(d)}$ on indices through $d$. Put
$$
 P_d=\sum_{n\le d} y_n F_n^c/\sqrt n,\qquad
 B_d=P_d(L),\qquad B=\sum_{n\ge1}
       \frac{y_ne^{int}+(S y)_n e^{-int}}{\sqrt n}.
$$
We have $B_d\to B$ in $H^{1/2}$ by contraction of $S$, and $B\in H^1$ in the Sobolev sense. For any smooth compactly supported test $\varphi$,
$$
 \int_0^{2\pi}\varphi(L) B_d'\frac{dt}{2\pi i}
       =\int_{K_c}\bar\partial\varphi\, P_d'\,dm,\qquad dm=dA/\pi .
$$
The left side uses the continuous derivative pairing of two $H^{1/2}$ traces. To verify the identity, take smooth equipotentials of radius $R>1$ then let $R\downarrow1$. The traces of $\psi_c$ and $P_d\circ\psi_c$ converge in $H^{1/2}$ by their Laurent expansions and the area formula. The test composed with the first trace converges weakly in $H^{1/2}$ by the Lipschitz bound in the fractional difference norm and convergence in $L^2$. On the right the interiors decrease to $K_c$.

By the same area formula
$$
 \int_{K_c}|P_d'|^2\,dm
      =\|y^{(d)}\|^2-\|S y^{(d)}\|^2\longrightarrow0 .
$$
Consequently $\int\varphi(L)B'\,dt=0$ for all these tests, with $B'\in L^2$. By [OppositeShifts §1](OppositeShifts.md) the angle variable can be approximated in $L^2$, as can every one of its harmonics, by such tests of $L$ if $c\ne-2$. Then $B'=0$, contradicting $y\ne0$. For $c=-2$ one has $\psi_{-2}(v)=v+v^{-1}$ and $S(-2)=I$.

## 2. Compactness at the possible atoms

The scalar positive harmonic representation applied to each vector, with polarization, gives the measure in (1) and
$$
 H_V(s)=\int\frac{\xi+s}{\xi-s}\,d\Sigma_V(\xi),\qquad
 \Sigma_V(\{\zeta\})=\lim_{r\uparrow1}(1-r)(I-V E(r\zeta))^{-1}
                                                                    \tag{3}
$$
weakly by dominated convergence. Put $\epsilon=1-r$, $E=E(r\zeta)$, and $x_r=\epsilon(I-VE)^{-1}x$. Then $\|x_r\|\le\|x\|$ and
$$
 \begin{split}
 \sum_{n\ge1}(1-r^n)(|(x_r)_n|^2+|(E x_r)_n|^2)
     &\le\|x_r\|^2-\|E x_r\|^2\\
     &\le\|x_r\|^2-\|x_r-\epsilon x\|^2
      \le 2\epsilon\|x\|^2 .                                    \tag{4}
 \end{split}
$$
For the first inequality, take the two losses at $Z$ in $Z U Z$, using $|Z_{nn}|\le1$ at the output.

For every sequence $r\uparrow1$, both vectors are precompact in norm since the limiting upper bound for the squared tail past $m$ is $2\|x\|^2/(m+1)$. Their limits belong to $\mathcal D$. Passing to any subsequence where $c(r\zeta)\to c_*\in\partial M$, the matrices converge entrywise and weakly to $E_* = W S(c_*) W$, $W=\mathrm{diag}(\zeta^n)$. Hence the limits are $x_0=\Sigma_V(\{\zeta\})x$ and $E_*x_0$, with $x_0=V E_*x_0$. Their norms agree. Apply (2) to $W x_0$. If the atom is nonzero then every such $c_*$ equals $-2$.

Here is the ray argument needed to infer $\zeta=-1$. In fact, for any sequence with $c(s)\to-2$ we have $s\to-1$. At $-2$ the dynamical rays of angles $1/3,2/3$ in turns land together at the repelling fixed point $-1$. At angles $t_j=1/2-1/(3\cdot 2^j)$ and $1-t_j$, $j\ge1$, the two rays land together at $2\cos(2\pi t_j)$, an unramified preimage of that fixed point. For each fixed $j$, the rays and their common landing persist continuously for nearby $c$. Indeed take a small disk with contracting inverse branch for $f_c^2$ at the fixed point. On each of the two periodic rays take a compact fundamental segment, potentials $[a,4a]$ for $a>0$ small enough for the segment to lie inside that disk at $-2$. The segments and their next images persist by analyticity at positive potential. The inverse branch matches at their common endpoints by continuity of simple roots. Iterating it produces the remaining arcs continuously down to the fixed point. Pull back a fixed number of times along the unramified preimages to get the stated pairs. For these finite pullbacks the arcs are compact up to their landing points when cut at a large potential, and they avoid the critical value at $-2$ in every image used as an inverse input. The tails at infinity follow from the normalized exterior germ.

The two rays joined through infinity separate $-2$ from the positive real side, with $-2$ on the side of the interval $(t_j,1-t_j)$. This side persists for $c$ close to $-2$, by uniform continuity of the closed curves on the sphere and separation from the marked point. For exterior $c=c(s)$ the critical value $c$ is on the dynamical ray of angle $-\arg s/(2\pi)$, at potential $-\log|s|$. The portion above that point cannot cross either bounding arc. Thus the angle belongs to $(t_j,1-t_j)$ eventually for each fixed $j$, as required.

The same proof also gives a uniform estimate for the inverse defect,
$$
   \lim_{r\uparrow1}\ \sup_{|\zeta|=1,\,|\zeta+1|\ge\delta}
       (1-r)\|(I-E(r\zeta)^*E(r\zeta))^{-1}\|=0,\qquad 0<\delta<2 .
                                                                    \tag{5}
$$
A failure would give unit vectors with loss $O(1-r)$. The compactness argument in (4) applies to the inputs and outputs along a subsequence with converging angles and parameters. Their limiting norms are both one, forcing the limiting parameter $-2$ and the limiting angle $-1$.

## 3. Comparing with the slit at a moving radius

At $s=-r$ write $h=-\log r$ and $c=-X$ with $X>2$. By [TipContraction (2)](TipContraction.md), $X-2=O(h^2)$. Set $\beta^2-\beta=X$, $\beta>2$, and $\lambda=2/\beta$. Then $1-\lambda=O(h^2)$. Write $\psi=\psi_{-X}$.

On $|v|>e^{h/2}$ we can write $\psi(v)=\beta\cosh L(v)$ with $\Re L>0$ and $L(v)-\log v\to\log\lambda$ at infinity. Indeed the real interval $[-\beta,\beta]$ has $g_c\le h/2$. On first exit from that interval a real orbit has to fall in $[-X,-\beta)$, where its potential is at most $h$ by real iteration, and a first exit takes at least one step. Use the normalized inverse of the slit map and take its logarithm on the cover.

The functional equation gives
$$
   \cosh(2L(v))=1+\lambda(\cosh L(v^2)-1) .
$$
Put $w=\cosh L(v^2)$. As $u$ goes from $1$ to $\lambda$, the segment $1+u(w-1)$ avoids $[-1,1]$ by the two endpoints and real scaling. Thus we can continue the inverse hyperbolic cosine starting at $L(v^2)$, reaching $2L(v)$ by continuity from the positive axis. The absolute derivative with respect to $u$ is
$$
        u^{-1/2}|u-2/(1-w)|^{-1/2}.
$$
Its integral is $O(\sqrt{1-\lambda})=O(h)$ uniformly, since replacing the complex pole by its real part only increases the integrand. With $Q(v)=2L(v)-L(v^2)$, summing gives
$$
  L(v)-\log v=\sum_{j\ge0}2^{-j-1} Q(v^{2^j})=O(h) .              \tag{6}
$$
There is the stronger estimate
$$
    \|L(v)-\log v\|_{L^2(dt/2\pi)}=O(h^{3/2}),
              \qquad v=R e^{it},\quad R>e^{h/2},                   \tag{7}
$$
uniformly in $R$. Indeed let $d$ be the distance of $2t$ to the odd multiples of $\pi$. For $d>C h$ with a sufficiently large constant, (6) implies $|1+w|=2|\cosh(L(v^2)/2)|^2\gtrsim d^2$. Consequently $|1-2/(1-w)|\gtrsim d^2$, using $|1-w|\le2+|1+w|$. Throughout the integration interval the derivative is $O(1/d)$ if $C$ is large enough. Thus $|Q(v)|\lesssim h^2/(d+h)$, of $L^2$ norm $O(h^{3/2})$. Each doubled angle is also uniform, proving (7).

In particular on $R=e^{a h}$ for any fixed $a>1/2$,
$$
    \|\psi(v)-(v+v^{-1})\|_2=O_a(h^{3/2}).
$$
For fixed $n$ use the same estimate on $F_n^c(\psi(v))-(v^n+v^{-n})$, since the polynomial coefficients differ from those at $-2$ by $O_n(h^2)$. Parseval at $a=3/4$ gives
$$
    \sum_m e^{-3mh/2}\frac{|S_{mn}(c)-\delta_{mn}|^2}{m}
          =O_n(h^3) .
$$
Since $\sup_m m e^{-mh/2}=O(1/h)$ and $m+n$ is even on the support, this gives
$$
       \|(I-E(-r))e_n\|=O_n(h),\qquad
       \frac{I-E(-r)}{h} e_n\rightharpoonup2n e_n .               \tag{8}
$$
The limit follows on each coordinate by polynomial dependence. In particular moving high modes cannot change the mass at a fixed coordinate for $V=I$. A uniform form bound will allow arbitrary contractions $V$.

## 4. Controlling all modes at the tip

For $T_h=I-E(-r)$ we have
$$
            0\le T_h\le C h N                                      \tag{9}
$$
as forms on $\mathcal D$. Positivity follows by real symmetry and contraction. Here is a proof of the upper bound.

Set $z(v)=e^{L(v)}$ and $b(v)=z(v)-v$. On $1<e^{h/2}<|v|\le2$ the last two estimates (6), (7) give
$$
       \|b\|_\infty\lesssim h,\qquad \|b\|_2\lesssim h^{3/2}
$$
on each circle. Work at $R=e^{K h}$ with a sufficiently large fixed $K$, then take $h$ sufficiently small depending on $K$. Use $v=Re^{it}$ and $w=Re^{iu}$. We claim
$$
 \left\|\log\frac{\psi(v)-\psi(w)}
       {v+v^{-1}-w-w^{-1}}\right\|_{L^2(t,u)}=O_K(h).               \tag{10}
$$
The ratio is the product of $\beta/2$ and
$$
  1+\frac{b(v)-b(w)}{v-w},\qquad
  1+\frac{(vw)^{-1}-(z(v)z(w))^{-1}}{1-(vw)^{-1}} .
$$
The second fraction is $O(1/K)$ uniformly, and its squared integral is $O_K(h^2)$ since its numerator is bounded by $C(|b(v)|+|b(w)|)$ and the mean squared inverse denominator in either variable is $1/(1-R^{-4})$. For the first fraction, when the circular distance of $t,u$ is at least $K h$ use that lower bound to get $O(1/K)$, and integrate the squared inverse distance for the same $O_K(h^2)$ estimate. On the remaining arcs use the angular derivative of $b$, bounded by $O(1/K)$ by Cauchy's estimate at distance proportional to $K h$ from the inner circle. Its $L^2$ norm is $O_K(h^{1/2})$ by Parseval on the circle of radius $e^{K h/2}$ and the Laurent expansion with only one possible positive power. Applying the integral triangle inequality on arcs gives an $L^2(dt)$ bound of $O_K(h^{1/2})$ for the quotient at fixed $u-t$. Integrating over the remaining width $2K h$ suffices. Both log branches near one are valid. The normalized logarithm of the original ratio agrees with the sum of those logs and $\log(\beta/2)$ by continuity from distinct positive real inputs near $R$.

The double Laurent series for the log in (10) has coefficients $-(S_{mn}(c)-\delta_{mn})/\sqrt{mn}$ at $v^{-m}w^{-n}$, by the Grunsky definition. Thus
$$
  \sum_{m,n}\frac{|S_{mn}(c)-\delta_{mn}|^2}{mn} e^{-2K h(m+n)}
                     =O_K(h^2).
$$
On $m,n\le 1/h$ we can replace $K$ by one at fixed cost. By the bound of operator norm by Hilbert–Schmidt norm, this proves (9) on the low block after adding $I-e^{-2hN}\le 2hN$. On the high block $T_h\le2I$ suffices, and positivity controls the cross term by the sum of the two diagonal terms.

## 5. Computing the atom

Use (4) at $-r$ and let $x_0=\Sigma_V(\{-1\})x$. We have $x_r\to x_0$ strongly and $x_0\in\mathcal D\cap\ker(I-V)$, since $E_*=I$. For $y$ in this same space, $V^*y=y$ as well, so
$$
  \langle x,y\rangle=\frac{\langle x_r,T_h y\rangle}{1-r}.
$$
For each finite support test $y'$ the right side with $y'$ tends to $2\langle x_0,y'\rangle_{\mathcal D}$ by (8). To approximate $y$ by such tests, use
$$
   \langle T_h x_r,x_r\rangle=O(h)\|x\|^2 .
$$
Indeed split at $n=1/h$ as in (9) and use $1-r^n\gtrsim\min(n h,1)$ in (4). Thus by (9) and Cauchy–Schwarz for $T_h$, the error is bounded by $C\|x\|\|y-y'\|_{\mathcal D}$. Passing to the limit gives $\langle x,y\rangle=2\langle x_0,y\rangle_{\mathcal D}$, proving (1).

As one coefficient consequence write $H_V(s)=I+\sum_{k\ge1}B_k(V)s^k$. For arbitrary fixed contractions $V,V'$ and vectors $x,y,u,v$,
$$
 \lim_{m\to\infty}\frac1m\sum_{k=1}^m
  \langle B_k(V)x,y\rangle\,\overline{\langle B_k(V')u,v\rangle}
 =\langle JJ^*x,y\rangle\,\overline{\langle J'J'^*u,v\rangle}.     \tag{11}
$$
This follows by inserting the two measures from (3) and averaging the geometric progression on the product circle. The surviving diagonal consists only of the common atom. In particular for $V=I$ the mean square of the first diagonal coefficients equals one.

## 6. Uniform version

The convergence of the scaled resolvent after subtracting its pole is uniform in angle, even in operator norm. For $V$ fixed, put $A=JJ^*/2$. Then
$$
 \sup_{|\zeta|=1}\left\|(1-r)(I-VE(r\zeta))^{-1}
                        -\frac{1-r}{1+r\zeta} A\right\|\to0 .       \tag{12}
$$
Indeed (4) controls the high output coordinates uniformly. For the adjoint put $y=(1-r)(I-E^*V^*)^{-1}x$ and $z=V^*y$. We have
$$
  \|z\|^2-\|E^*z\|^2\le\|y\|^2-\|y-(1-r)x\|^2
           \le2(1-r)\|x\|^2 .
$$
Apply the two scale factors to $E^*z=y-(1-r)x$ to control the high output coordinates of the adjoint as well. The operator $A$ is compact by the weighted inclusion. This reduces (12) to fixed finite blocks. For any finite atomless measure on the circle, the variation in an arc of length $\delta$ tends uniformly to zero with $\delta$, by compactness. Apply this on a short arc centered at $\zeta$ to the transform in (3) after removing the atom. Away from the arc the scaled kernel tends uniformly to zero. This proves (12).

## 7. A test of sufficiency

The first channel is $f(s)=E_{11}(s)=-s C(s)/2$, so with $\|g\|_{\dot D}^2=\sum k|[s^k]g|^2$ the normalized area is
$$
  a=4\sum_{k\ge1}(2-k)|[s^k]f|^2
    =\|C\|_{H^2}^2-\|C\|_{\dot D}^2 .
$$
The point masses (1) for **all** $V$ do not by themselves fix this signed norm, even with inner boundary values and the same two delay factors. Let $q$ be a parabolic disk automorphism fixing $-1$ with derivative one, for instance add an imaginary constant in the coordinate $(1-s)/(1+s)$. Replace $E$ by
$$
                       E^q(s)=Z(s) U(q(s)) Z(s).
$$
Then (1) is unchanged. In §2, away from $-1$ the limiting normalized Grunsky matrix is multiplied on both sides by diagonal phases preserving $\mathcal D$. Indeed $q(\zeta)\ne-1$, so (2) still applies. At $-1$ we have $q(-r)+r=O((1-r)^2)$. For clarity, the comparison there uses **strong** convergence on fixed coordinates. By contractivity and the Cauchy derivative estimate we have
$$
  \|U(q(-r))-U(-r)\|=O(1-r).
$$
After division by $1-r$ this difference tends weakly to zero. On each coordinate this follows from $c(s)=-2+O(|1+s|^2)$ near $-1$ by [InverseMean (8)](InverseMean.md#3-a-quantitative-inverse-square-limit-for-the-parameter-map), and the explicit analytic powers of $s$. With the two scale factors the same weak conclusion holds. Thus in §5 the error after division by $1-r$ pairs to zero against the strongly convergent $x_r$ and a fixed $y$. The old $T_h$ estimates hold for this $x_r$ by (4), which only used the two scale factors. This proves the claim.

But $C$ is replaced by $C\circ q$. Its Dirichlet seminorm is unchanged by conformal invariance, while the squared Hardy norm tends to four as the translation tends to infinity. Indeed $q(e^{it})\to-1$ except on a null set, the parameter function is continuous there from within the disk and $|C|\le2$. Equivalently use the Poisson integral of $|C|^2$ at $q(0)$. The original squared norm is at most $1+1/4+\sum n|b_n|^2\le9/4$. The change of variable in $U$ breaks the original matching of parameter and dynamical scales, in particular the critical identity with the unmodified variable.

Even for a scalar test one must distinguish the full coefficient data from the atom. The scalar functions $f+\eta s^L(1+s)^2$ with real $\eta$ small and $L\ge3$ are Schur functions. On the boundary $1-|f|\gtrsim|1+s|^2$ by [InverseMean (8)](InverseMean.md#3-a-quantitative-inverse-square-limit-for-the-parameter-map) near the tip and compactness away from it. Indeed $-2$ is the only point of $M$ of modulus two. Thus the modified functions preserve any prescribed finite prefix for $L$ large enough, and all scalar feedback masses by their unchanged tip value and derivative. Their signed norms have a strictly negative quadratic coefficient in $\eta$. These scalar controls need not be dynamical Grunsky entries.

## 8. Loading the critical recurrence and comparing two limits

One can impose the critical recurrence by additional equations in the fixed space. This gives two rational sequences whose **individual terms** converge to a specific fractional linear function of the area. We describe it to identify exactly which information the limit uses.

Use the positive series from [JumpMeasure §§1,5](JumpMeasure.md),
$$
 h_0(u)=-1/\Phi(-2/u)=u/(2-Q(u)),\qquad
 p_j=[u^{j+1}]Q(u),\qquad T_{ji}=[u^j] h_0(u)^i .
$$
Here $\Phi=\Psi^{-1}$. These inputs are obtained by finite rational operations from $W_0=u$, $W_{l+1}=u(W_l/(2-W_l))^2$ and $2-Q=2\prod_{l\ge0}(1-W_l/2)^{2^{-l-1}}$ as a Taylor series. The entries $T_{ji}$ vanish for $i>j$. By positivity and $Q(1)=1$, $p_j\le1$. We have $\sum_{i=1}^j T_{ji}\le1$ since these are hitting probabilities at $j$ in disjoint numbers of steps for a sum of independent strictly positive integer variables with generating function $h_0$.

We work in scaled coordinates $y_n=\sqrt n\,x_n$ so $\|x\|_{\mathcal D}^2=\sum|y_n|^2$. Introduce a real parameter $\tau$. Order the labels
$$
       u,\quad v_{1,1},\quad v_{2,1},v_{2,2},
         \quad v_{3,1},v_{3,2},v_{3,3},\quad\ldots .
$$
For each label $w$ with ordinal $l\ge1$ use the coordinates
$$
          w_k=y_{2^{k+1}(2l-1)}\quad(k\ge0),
              \qquad\text{except that }u_0=y_1 .
$$
The unused coordinates have index two or odd index greater than one. Use the following list of homogeneous equations in $y$.

* Each unused coordinate is zero.
* For all labels $w$, impose $w_{k+1}=w_k/2$.
* For each $i\ge1$ set the $i$ initial values $(v_{i,b})_0$, $1\le b\le i$, equal by the $i-1$ adjacent equalities.
* At each level $j\ge1$, impose
$$
           \tau p_j u_j+\sum_{i=1}^j T_{ji}(v_{i,1})_j=0 .
$$

For each equation $\sum_n L_n y_n=0$ form the orthogonal projection $\Pi_L$ in the original $H$ onto $(\sqrt n L_n)_n$. For equations on unused indices use the full projection. Put
$$
    V_\tau= I-\sum_{\rm unused}\Pi_L-\tfrac14\sum_{\rm other}\Pi_L.
$$
This is a positive contraction since the two groups have disjoint supports and each coordinate is in at most three equations of the second group. Indeed the squared norm of each orthogonal projection is bounded on a vector by its squared mass on the support of the defining equation. Each row is finite. In the $y$ coordinates each projection has entries $m L_m L_n/\sum_j j L_j^2$ in row $m$, column $n$, rational for rational $\tau$.

The fixed vectors of $V_\tau$ solve exactly these equations. The solution is unique up to scale since $T_{jj}=2^{-j}$. With $u_0=1$ we get
$$
         u_k=2^{-k},\qquad (v_{i,b})_k=2^{-k}\tau(-1)^i b_i ,
$$
by $\sum_{i\ge1}(-1)^i b_i h_0(u)^i=1/2-Q(u)/u$. Therefore
$$
      \|x\|_{\mathcal D}^2=\frac43\left(1+\tau^2\sum_{i\ge1}i b_i^2\right)
                       =\frac43(1+\tau^2(1-a)) .
$$
So (1) specifies the first diagonal atom. We claim that for **both** $G=E$ and $G=\Delta$ where
$$
      d(s)=-s(1-s)^2/4,\qquad \Delta(s)=\mathrm{diag}(d(s)^n),
$$
we have the ordinary coefficient limit
$$
 \boxed{\displaystyle
   \lim_{k\to\infty}(-1)^k [s^k]
        \left\langle(I-V_\tau G(s))^{-1}e_1,e_1\right\rangle
              =\frac3{8(1+\tau^2(1-a))}.}                          \tag{13}
$$

For $\Delta$ the atom is unchanged. Indeed $d(-r)=1-2(1-r)+O((1-r)^2)$ and $|d(s)|\le |s|$, giving (4), (8), (9) immediately for this diagonal matrix. The resolvent is analytic across every other arc since $|d|<1$ there.

For $G=E$, let $z=(I-V_\tau E(s))^{-1}e_1$. Every odd coordinate except the first vanishes. By parity, dropping the unused coordinates of $E z$ loses at least the squared norm of its odd coordinates above one. The even inputs contract and only the first odd output survives. Thus
$$
       \|z-e_1\|^2 \le \|z\|^2-(1-|f(s)|^2)|z_1|^2 .
$$
It follows that $|z_1|\le2/(1-|f(s)|^2)$, bounded on approach to any closed arc away from $-1$ by §7. Hence the first diagonal measure is absolutely continuous off $-1$ in either case. For instance take a weak limit of the real part of the scalar Herglotz function on circles approaching the boundary and use the local bounds. The remaining absolutely continuous measure has integrable density. The Riemann–Lebesgue lemma proves (13).

For rational $\tau$ all the approximants are rational. In the $y$ coordinates the entries of $E$ have rational Taylor coefficients by the Faber expansion. In the resolvent series of order $k$ with $G=E$, each input index $n$ to $G$ and each output index $m$ costs at least $(m+n)/2$ powers of $s$, so matrix products use only indices through $2k$. Computing an individual projection normalization can involve larger indices from that equation. For $\Delta$, each visit to an index $n$ costs at least $n$ powers. With $\tau=1$, the limit is $3/(8(2-a))$. The sequence with $\Delta$ uses the critical polynomials through the coefficients of $h_0$ only, with $j\le\lfloor\log_2 k\rfloor$ in the last group of equations. It does not require the evaluation of a single Laurent coefficient $b_i$ as input.

The calculation separates what is specific to $E$ from what is forced by the auxiliary equations. Replacing the whole dynamical matrix by rational diagonal polynomials leaves (13) unchanged. The area dependence survives precisely through the unique fixed direction of $V_\tau$. Computing its norm by triangular inversion is the original weighted sum. Thus (13) does not prove an independent evaluation of that norm or a finite closed expression. All arguments here are informal.

## 9. Quantifying the continuous part

The continuous part of the measure in (13) can concentrate strongly despite its Fourier coefficients tending to zero. Let $\mu_G$ denote the first diagonal measure, **including** the atom. Set
$$
          m_\tau(L)=\frac{3}{8(1+\tau^2\sum_{i\le L}i b_i^2)}.
$$
For fixed $\tau$ and $G=E,\Delta$, there are constants $\eta>0$, $C>c>0$ such that for large $L$
$$
 \boxed{\displaystyle
   m_\tau(C L)-O(e^{-\eta L})
    \ \le\ \mu_G\{|\zeta+1|\le e^{-L}\}
    \ \le\ m_\tau(c L)+O(e^{-\eta L}).}                            \tag{14}
$$
By monotonicity the absolute difference of this arc mass from $m_\tau(L)$ is integrable against $dL/L$ for $L\ge1$. For $\tau\ne0$ the absolutely continuous part has at least order $(\log L)^{-5}$ mass on this arc by the main cusp bound. For instance use [InverseTail (2)](InverseTail.md) for the walk residual and [JumpMeasure (9)](JumpMeasure.md#6-a-lower-bound-for-the-cost-of-recovering-the-inverse-moment). Thus the density belongs to no $L^{1+\delta}$, $\delta>0$. This is a statement about the arc mass and the radial limit. It gives no termwise rate in (13).

### Low indices against all indices

Set $h=e^{-L}$, $r=e^{-h}$, $T_h=I-G(-r)$ and $M=\lfloor h^{-1/10}\rfloor$. Uniformly for $\|x\|_h^2=\sum_j \min(j,1/h)|x_j|^2\le1$ we claim
$$
   \frac{\langle T_h x,x\rangle}{h}
    = 2\sum_{j\le M} j|x_j|^2
       +\frac{\langle T_h x_{>M},x_{>M}\rangle}{h}+O(h^{1/4}).       \tag{15}
$$
For $\Delta$ use the diagonal expansion. For $E$ we sharpen (8) as follows, with $K=e^{-2hN}$,
$$
        \sum_m\frac{|((E(-r)-K)e_n)_m|^2}{1-e^{-mh}}
                  \le C n^4 h^2\qquad(n\le M).                     \tag{16}
$$
This gives $|\langle (E(-r)-K)e_n,x\rangle|\le Cn^2 h^{3/2}$. Summing against $x_{\le M}$ costs at most a factor $C M^{5/2}$ on $h^{3/2}$. Apply this also against the high block and use selfadjointness and the diagonal expansion of $K$ to obtain (15).

To show (16) take $P=F_n^{-2}/\sqrt n$, the parameter superscript referring to the slit. We have $|P'|\le Cn^{3/2}$ within distance $O(h)$ of $[-2,2]$. Indeed write $z=t+t^{-1}$ with $|t|\ge1$, so $|t|\le1+C\sqrt h$ there by the quadratic formula. Then $P'(z)=\sqrt n (t^n-t^{-n})/(t-t^{-1})$, a sum of $n$ monomials times $\sqrt n$, with $n\sqrt h$ bounded. On $|v|=e^{3h/4}$ both curves in §3 are within the indicated distance. Thus by (6), (7)
$$
 P(\psi(v))-(v^n+v^{-n})/\sqrt n
      =\sum_{0\le j<n} a_j v^j +\sum_{m\ge1} b_m^* v^{-m}
$$
has squared mean at most $C n^3 h^3$. Here $b_m^*$ are temporary coefficients. The expansion of $P$ in Faber polynomials of $c=-X$ has leading term $F_n^c/\sqrt n$ and coefficients $a_j$ of $F_j^c$ below it, taking $F_0^c=1$. Compare the negative coefficients to get
$$
   ((E(-r)-K)e_n)_m=e^{-h(m+n)}\sqrt m\, b_m^*
               -\sum_{1\le j<n} E_{mj}(-r)\sqrt j e^{-h(n-j)}a_j .
$$
For the first term in (16) use $\sup_m m e^{-mh/2}/(1-e^{-mh})\le C/h$ and Parseval. For the second use contraction and $\sup_m(1-e^{-mh})^{-1}\le C/h$. This proves (16).

### The variational estimate

Restrict to the active coordinates of §8. Let $G$ denote the compression, and $V$ the restriction of $V_\tau$. This preserves the scalar resolvent and $I/4\le V\le I$. Put $W=V^{-1}-G(-r)$ and
$$
       q_h=\min_{x_1=1}\langle W x,x\rangle/h
              =1/(h\langle W^{-1} e_1,e_1\rangle).
$$
The minimum exists since $W\ge(1-r)I$ and the identity follows by Cauchy–Schwarz. Also
$$
      h\langle(I-VG(-r))^{-1}e_1,e_1\rangle=q_h^{-1}+O(h)
$$
by $W^{-1}V^{-1}=I+W^{-1}G(-r)$ and (8). We have $q_h\lesssim1$ by testing on the fixed vector of §8 using (9), which holds for $\Delta$ as well. Thus the minimizer satisfies
$$
         \|x\|_h^2\le C,\qquad \langle (I-V)x,x\rangle\le C h .      \tag{17}
$$
Indeed for $E$ use (4) at the input with $I-E(-r)^2\le 2T_h$ before compression. For $\Delta$ the same lower bound is immediate. For the penalty use $I-V\le V^{-1}-I\le4(I-V)$.

For an upper bound take the fixed vector of §8 with labels $i>b$ set to zero, $b=\lceil 2L\rceil$. Only the equations at levels $j>b$ can be violated. The contribution to $\langle(I-V)x,x\rangle$ is at most the squared $H$ norm on those levels, bounded by $C\sum_{j>b}8^{-j}$ because indices are at least $2^{j+1}$ and squared $y$ mass on a level is $O(4^{-j})$. The retained ordinals are $O((b+1)^2)$, so indices above $M$ occur only at levels $k\ge c_0 L$ for a fixed $c_0>0$. Their total squared $\mathcal D$ norm is exponentially small. By (9), (15) and §8,
$$
                  q_h\le 1/m_\tau(b)+O(e^{-\eta L}).               \tag{18}
$$

For the lower bound take $b=\lfloor c_2 L\rfloor$ with $c_2>0$ small. For labels through $i=b$ and levels through $k=b$ the indices are at most $C(b+1)^2 2^b\le M$. For any equation on these coordinates (17) gives
$$
       \left|\sum_n L_n y_n\right|\le C\sqrt h
               \left(\sum_n n L_n^2\right)^{1/2}\le C_\tau\sqrt{hM},
$$
using the bounds on $p_j,T_{ji}$ from §8. The adjacent equalities cost at most $b$ times this error within each group, and the level recursion propagates errors by a geometric sum. Multiplying the equation at level $j$ by $2^j$ and using $u_0=1$ gives
$$
     \left|\tau p_j+\sum_{i=1}^j T_{ji}(v_{i,1})_0\right|
              \le C_\tau(b+1)2^b\sqrt{hM}\qquad(1\le j\le b).
$$
The triangular inverse has entries $[u^j](h_0^{-1}(u))^i$, with the inverse germ at zero. They are bounded by $C_1^b$ by Cauchy's estimate on a fixed small circle. Choose $c_2$ small enough to absorb this exponential and $2^b$. Thus the indicated coordinates $y_n$ are all within $O(e^{-\eta L})$ of the solution in §8. Their total squared norm is $1/(2m_\tau(b))+O(e^{-\eta' L})$, since the omitted levels of these labels have exponentially small mass. Apply (15) and drop the positive high block and penalty to obtain $q_h\ge 1/m_\tau(b)-O(e^{-\eta' L})$.

Finally, at $s=-r$ the kernel from (3) in $h\Re\langle(I-VG(-r))^{-1}e_1,e_1\rangle$ is
$$
         \frac{h(1-r^2)}{2((1-r)^2+r|\zeta+1|^2)}
$$
besides the additive $h/2$. Its maximum is $1+O(h^2)$. For the upper arc bound use the radial estimates with $h=e^{-L/2}$, when the kernel is at least $1-O(e^{-L})$ on the arc of radius $e^{-L}$. For the lower bound take $h=e^{-2L}$, when it is $O(e^{-2L})$ off the arc. This proves (14), decreasing $\eta$ and adjusting the dilation constants. Both choices of $G$ lead to the same integrated comparison and leave the same total energy to evaluate.
