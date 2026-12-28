# A pair of integers supported on arbitrarily thin prime progressions

Informal mathematics, December 28. The [prime comparison](PrimeBall.md)
discarded small factors by averaging over a high-dimensional ball.
Here two ordinary integers suffice. For any prescribed power of two
we can require **every** prime dividing either integer to be $1$ or $-1$
modulo that power. The approximation to the area is uniform as we
increase the power, with no upper cutoff. We also compute the exact power of two dividing
the difference, and the transition as the prime restriction is relaxed.
A second version gives arbitrarily high dyadic precision
per bit of the real log ratio. The construction uses the
same elliptic curve on both sides. It gives a new way to look for an
independent arithmetic estimate, which I have yet to obtain.

## 1. A finite rule

Use $P_0(c)=c,\ P_{m+1}=P_m^2+c$ and fix $m\ge1$. Set

$$
 D=2^m,\qquad F_r=P_m+r,\qquad r_1=D^2+1,\quad r_2=2D^2+1 .
$$

Take **any** integer $h\ge3m$ and put $T=2^hD^5$, $t=D^6+1$.
For each $j=0,\ldots,2D$ start at
$$
 X_0=T^2,\qquad Y_0=(tc+2j)^2 .
$$
Use $h$ steps of the two polynomial operations
$$
 X_{l+1}=(X_l^2+Y_l^2)^2,\qquad
 Y_{l+1}=-4X_lY_l(X_l^2-Y_l^2).
$$
All operations may be reduced modulo $F_r$. Write $N_{r,j}=\operatorname{Res}_c(F_r,X_h)$.
Take the **same** $j$ on both sides, choosing the least index maximizing
$N_{r_1,j}N_{r_2,j}$. Put
$$
 N_r=N_{r,j},
 \qquad \kappa=\frac{2\Gamma(3/4)^2}{\Gamma(1/4)^2},
 \qquad a=\frac{|M|}{\pi}.
$$
Then
$$
 \boxed{\displaystyle
     \frac{\log_2 N_{r_2}-\log_2 N_{r_1}}{D^2}
                  \ \longrightarrow\ 4\kappa a}                      \tag{1}
$$
uniformly in $h$. Bit lengths can replace the two logarithms, changing
the left side by at most $1/D^2$. At every stage,
$$
 \boxed{\displaystyle
     p\ {\rm prime},\quad p\mid N_{r_1}N_{r_2}
           \quad\Longrightarrow\quad p\equiv\pm1\pmod{2^{h+2-m}}.}  \tag{2}
$$
In fact (2) holds for every entry before choosing the index. Each entry
is an odd positive square, since $t,r$ are odd,
$X_h\equiv c^{2\cdot4^h}\bmod 2$ and
$$
 \operatorname{Res}(F_r,X_h)
    =\left|\operatorname{Res}(F_r,X_{h-1}+iY_{h-1})\right|^4.
$$
The last quantity is the square of a Gaussian integer norm.
In addition we have
$$
    v_2(N_{r_2}-N_{r_1})=2m+2h+1 .                               \tag{3}
$$
See the [exact checks](check_square_tower.py).

Consider, for example, holding $m$ large and taking $h$ much larger
than $D^2$. The ratio $N_{r_2}/N_{r_1}$ lies strictly between one
and the smallest prime permitted in either integer. The numerator
and denominator after cancellation must **both** have a prime
factor. The sparsity alone gives no rounding rule for the ratio.

## 2. Why the prime classes are forced

Write $E:y^2=x^3-x$ with origin $O$ and use $[i](x,y)=(-x,iy)$.
The endomorphism $\varphi=1+[i]$ has
$$
 x(\varphi P)=\frac{x(P)^2-1}{2i x(P)} .
$$
The chord formula gives this at ordinary points, and the projective
map gives it everywhere. In homogeneous coordinates $(X,Y)$ for $x$,
one step is $(X^2-Y^2,2iXY)$. Two steps give exactly the real
recursion above.

Let $p$ be an odd prime divisor of an entry. There is a common root
$\beta$ of $F_r$ and $X_h$ in characteristic $p$.
Set $g=[\mathbb F_p(\beta):\mathbb F_p]\le D$ and work over the
field $k$ of size $q=p^{\operatorname{lcm}(g,2)}$, so $i\in k$.
The homogeneous pair never vanishes simultaneously since $p$ is odd
and $T$ is a unit. In particular $t\beta+2j\ne0$, since otherwise
the orbit would stay at infinity.

Choose $P\in E(\bar k)$ with $x(P)=(T/(t\beta+2j))^2$. Then
$\varphi^{2h}P=(0,0)$, the unique nonidentity point of
$\ker\varphi$. Thus the smallest power of $\varphi$ killing $P$ is
$2h+1$. A point with rational $x$ in this argument is itself
$k$-rational. Indeed the $q$-power Frobenius can only fix or negate
it. It commutes with $\varphi$ and fixes all of $E[\varphi^3]$.
These eight points have $x=\infty,0,\pm1,\pm i$, with
$y^2=\mp2i=(1\mp i)^2$ at the last two values.
Applying $\varphi^{2h-2}$ to $P$ gives an element of this group
which is not killed by $2$, since $\varphi^2=[2i]$. Negation is
therefore impossible.

One more division is available because $x(P)$ is a square.
The two possibilities for $x(Q)$ with $\varphi Q=P$ are
$$
 i x(P)\pm\sqrt{1-x(P)^2}.
$$
They lie in $k$ since $1-x(P)^2=-y(P)^2/x(P)$. The same Frobenius
argument applies to $Q$, now of exact $\varphi$ exponent $2h+2$.

Consequently all of $E[2^{h+1}]$ is rational over $k$. For clarity,
$Q,[i]Q$ are a basis. After multiplication by $2^h$ the first point
is a nonzero element of $E[2]$ not killed by $\varphi$, and the
second is the other such element. Independence modulo two gives the
basis assertion on this free module of rank two.

On $E[2^{h+2}]$ the Frobenius matrix therefore has the form
$I+2^{h+1}B$. Modulo two, $B$ commutes with the action of $[i]$
on $E[2]$, a transposition of the two basis vectors above. Both
diagonal entries of $B$ are equal modulo two. It follows that
$$
 q\equiv\det(I+2^{h+1}B)\equiv1\pmod {2^{h+2}} .
$$
The determinant equality uses the alternating, nondegenerate,
Galois-equivariant [Weil pairing, Theorem 23.23](https://math.mit.edu/classes/18.783/2025/LectureNotes23.pdf#page=10)
on the prime-to-characteristic torsion. In fact the pairing
on a basis has exact order $2^{h+2}$, and Frobenius raises it to
the $q$th power.

For $e=\operatorname{lcm}(g,2)$ we have $1\le v_2(e)\le m$.
Factoring the difference of squares repeatedly gives
$$
 v_2(p^e-1)=v_2(p-1)+v_2(p+1)+v_2(e)-1 .
$$
One of the first two valuations is one, proving (2). The argument
for (2) alone works as soon as $h\ge m\ge1$.

## 3. Multiplicity and the common dyadic residue

For **every** $p$ appearing in an entry with exponent $e$,
$$
                       p^{e/2}\equiv1\bmod 2^{h+2}.
$$
Here are details to include possible repeated roots modulo $p$.
Write $\varepsilon=1$ for $p\equiv1\bmod4$ and $-1$ otherwise.
For an individual common root of degree $g$,
$$
           v_2(p-\varepsilon)+v_2(g)\ge h+2 .
$$
For even $g$ this follows immediately from §2. For odd $g$ and
$\varepsilon=1$ take $q=p^g$ already in the elliptic argument,
since the field contains $i$. For odd $g$ and $\varepsilon=-1$ work
over the field of size $q_0=p^g$. The point $P$ has ordinary order
$2^{h+1}$ and rational $x$ over this field. There is a point
of the same order on $y^2=x^3-d^2x$ over the field, taking $d=1$
if $P$ is rational and otherwise sending $(x,y)$ to
$(dx,d\sqrt d\,y)$ for a nonsquare $d$. The curve has full
rational two-torsion, so the group order is divisible by $2^{h+2}$.
It is $q_0+1$, since negating $x$ cancels the quadratic character
sum. This gives $v_2(p+1)=v_2(q_0+1)\ge h+2$.

Set $B=X_{h-1}^2+Y_{h-1}^2$. The finite abelian group
$\mathbb Z[c]/(F_r,B)$ has order $|\operatorname{Res}(F_r,B)|$
by the multiplication determinant. Its $p$-part has order $p^{e/2}$.
Filter this part by powers of $p$. The successive quotients are
$\mathbb F_p[c]$-modules killed by both $F_r$ and $B$. Thus $e/2$
is a sum of degrees $g$ as above, counting simple factors with their
multiplicities. When $p\equiv3\bmod4$, $e/2$ is even by the
Gaussian norm formula. The valuation inequality and the elementary
formula at the end of §2 give the prime-power assertion.

To prove (3) use $b=tc+2j$, $A_r=t^D F_r(-2j/t)$ and $l\ge1$.
Here $A_r$ is odd and is the resultant with $b$. Directly from
the recursion in $\mathbb Z[c]$,
$$
 Y_l\equiv0\pmod {2^{2h+10m+2l}},\qquad
 X_l\equiv b^{2\cdot4^l}\pmod{2^{4h+20m+2l-1}}.
$$
This holds at $l=1$. Raising a congruence modulo $2^k$, $k\ge2$,
to fourth powers gains two bits, and the error from $Y_l$ in
$X_{l+1}$ is divisible by $2^{4h+20m+4l+1}$. Take multiplication
determinants at $l=h$. Thus
$N_{r,j}\equiv A_r^{2\cdot4^h}\bmod 2^{6h+20m-1}$.
Since $A_{r_2}-A_{r_1}=D^2 t^D$ and $v_2(A_{r_2}+A_{r_1})=1$,
the difference of the two powers has valuation $2m+2h+1$. This
proves (3) for every common index.

## 4. The real coefficient of the height

Use $dm=dA/\pi$ and the probability
$$
 d\mu(z)=\frac{\kappa\,dm(z)}{|z|\,|1-z^2|}.
$$
To check the normalization, changing variables $w=z^2$ leaves
$\frac12\int |w|^{-3/2}|1-w|^{-1}dm(w)$ before multiplication
by $\kappa$. For $s,t>0$ with $s+t<1$,
$$
 \int |w|^{2s-2}|1-w|^{2t-2}\,dm(w)=
 \frac{\Gamma(s)\Gamma(t)\Gamma(1-s-t)}
      {\Gamma(1-s)\Gamma(1-t)\Gamma(s+t)} .
$$
Indeed take the two ordinary Gamma integrals for the inverse powers.
For the resulting parameters $a,b>0$ the Gaussian integral over $w$
is $e^{-ab/(a+b)}/(a+b)$. Integrate first in $a+b$ at fixed
$a/(a+b)$ and then use Euler's beta integral. Apply the formula at
$(s,t)=(1/4,1/2)$.

Put $L(z)=(z^2-1)/(2iz)$. Direct differentiation gives
$$
 \frac{|L'(z)|^2}{|L(z)|\,|1-L(z)^2|}
                 =\frac{2}{|z|\,|1-z^2|}.
$$
Thus $L^*\mu=2\mu$, with preimages counted with multiplicity.
The measure is also invariant under inversion and negation.
Define
$$
 H(X,Y)=\int\log |X-zY|\,d\mu(z),\qquad (X,Y)\ne(0,0).
$$
This function is finite and continuous. For instance the density
against smooth spherical area belongs to $L^{3/2}$, since in each
local coordinate its singularities are at most inverse distance.
Hölder's inequality makes the log singularities uniformly integrable
on $\max(|X|,|Y|)=1$. Scaling now shows that
$$
 |H(X,Y)-\log\max(|X|,|Y|)|\le C .
$$
The identity
$$
 X^2-Y^2-2izXY=\prod_{L(u)=z}(X-uY)
$$
gives $H(X^2-Y^2,2iXY)=2H(X,Y)$. Hence
$H(X_h,Y_h)=4^h H(X_0,Y_0)$.

The local expansion at the starting point is
$$
                 H(1,z)=2\kappa |z|+O(|z|^2).                       \tag{4}
$$
By inversion $H(1,z)=\int\log|z-w|\,d\mu(w)$ and $H(1,0)=0$.
On $|w|<1/2$ subtract the radial density $\kappa/|w|$ against
$dm(w)$. Its contribution to the difference from the value at zero is
$$
               2\kappa\int_0^{|z|}\log(|z|/r)\,dr=2\kappa|z|.
$$
The remaining density near zero is even and $O(|w|)$. For
$|w|>2|z|$ pair $w$ with $-w$ to bound the log difference by
$C|z|^2/|w|^2$, integrable against the remaining absolute density.
On the small disk $|w|\le2|z|$, scaling bounds the contribution by
$O(|z|^3)$. This proves (4).

## 5. The archimedean estimate at all scales

We prove something uniform for **every** $h\ge1$, even at the
transition $h=m$. Write
$$
    s=2^h/D,\qquad U(z)=H(1,z),\qquad f_s(c)=s^2 U(c^2/s^2).
$$
Then with the same maximizing index as in §1,
$$
 \boxed{\displaystyle
 \log N_r=2D\,4^h\log T+
          D^2\sum_{F_r(\beta)=0} f_s(\beta)+O(D\log D).}          \tag{5}
$$
When $h\ge3m$, (4) implies $f_s(\beta)=2\kappa|\beta|^2+O(D^{-4})$
on $|\beta|\le3$. At these heights
$$
    \log N_r=2D\,4^h\log T + 2\kappa D^2 J_r+O(D\log D),
           \qquad J_r=\sum_{F_r(\beta)=0}|\beta|^2 .
$$

First $U$ is globally Lipschitz. Its density as a log potential has
singularities at $0,\pm1$ of the form $C_b/|z-b|+O(1)$. Subtract
each radial singularity on a small disk. Each removed potential is
Lipschitz by angular averaging as in (4). For the remaining bounded,
absolutely integrable density, integration of $1/|z-w|$ is uniformly
bounded in $z$ by splitting at radius one. This gives the claim by
integration along a segment.

Every root $\beta$ has $1/4\le|\beta|\le3$ for large $m$ by
the elementary trapping and escape bounds. For each $j$ put
$w=(t\beta+2j)/T$. Then
$$
 w=\frac{\beta+O(D^{-5})}s,\qquad
 H(X_h(\beta),Y_h(\beta))=
       2\cdot4^h\log T+D^2 f_s(\beta)+O(D^{-3}).
$$
Indeed $4^h=D^2 s^2$, so the Lipschitz bound controls the error
uniformly. This proves the upper bound in (5) for every $j$ by taking
the product of $|X_h(\beta)|$. For the reverse bound we must control
the difference between the log of the first coordinate and the log
of the larger one.

**Choosing the index.** Use the nowhere vanishing differential
$\omega=dx/(2y)$ on $E$. In a chart at $O$ choose $x=w^{-2}$,
$y=-w^{-3}\sqrt{1-w^4}$. Then
$\omega=dw/\sqrt{1-w^4}$ and
$\varphi^*\omega=(1+i)\omega$ by invariance under translation and
the formula for $[i]$. The length formula
$|\omega|=|dw|/\sqrt{|1-w^4|}$ continues along a lifted path,
including the integrable singularities at branch points.

Fix $\beta$ and vary $j$ continuously over $[0,2D]$. Take a
continuous lift of $x=w^{-2}$ to $E$ and apply $\varphi^{2h}$
to it. The terminal path has $x$-coordinate $X_h/Y_h$, and its
length equals $2^h$ times the initial length. The $w$-segment has
length $4D/T$. For $s\ge8$ its lift is near $O$, and the terminal
length is $O(D^{-4})$. For $s<8$ the initial length is at most
$C\sqrt{D/T}$ by integrating the inverse square root at any of
the four branch points. Thus the terminal length here is
$O(D^{-3/2})$ since $2^h<8D$.

Between two distinct integer indices the integral of $\omega$
along the terminal path has modulus at least $c_0 D^{-8}$ for
an absolute $c_0>0$. Use a primitive of $\omega$ as a local
coordinate on the short initial path. The terminal integral is
$(1+i)^{2h}$ times the initial integral. For $s\ge8$, $w$ is
Lipschitz in the local coordinate with a uniform bound on the chart
in use. Hence the claimed modulus is at least a constant times
$2^h/T=D^{-5}$. For $s<8$ use the map from $E$ to the sphere
given by $1/x$ instead. Its chordal distance is bounded by a
constant times the difference in local coordinates. All constants
can be taken uniform by compactness and a finite cover by smaller
coordinate disks. At two points on the segment, $w_1,w_2$, the
chordal distance is
$$
 \frac{|w_1-w_2||w_1+w_2|}
      {\sqrt{1+|w_1|^4}\sqrt{1+|w_2|^4}}
       \ \ge\ c_1 |w_1-w_2|\min(1,s^3)
$$
using $w_i=(\beta+O(D^{-5}))/s$ and $|\beta|\ge1/4$.
Now $s\ge2/D$ and $|w_1-w_2|\ge2/T$ for distinct integer indices.
This gives the required estimate.

Near $(0,0)$ a primitive of $\omega$ vanishing there is a local
coordinate and $x$ has a double zero. If any terminal point has
$|x|<D^{-18}$ the whole short path lies in that chart for large
$D$. Two such integer indices would have coordinate difference
$O(D^{-9})$, contradicting the integral bound. Each root thus
excludes at most one index.

There is a common choice among $2D+1$ indices for the two lists
of $D$ roots. At that choice
$$
 \log |X_h(\beta)|\ge
       H(X_h(\beta),Y_h(\beta))-C-18\log D .
$$
Multiplying over both lists gives the lower bound on the product
of the two integers. Since the upper bound holds individually
for every index, the maximizing index gives the individual lower
bounds in (5) too.

## 6. From weak to strong congruences

Keeping the same finite rule, the following formula holds uniformly
for all $h\ge1$ as $m$ tends to infinity.
$$
 \boxed{\displaystyle
   D^{-2}\log_2(N_{r_2}/N_{r_1})
       =4\kappa \int_M\frac{dm(c)}{|1-(c/s)^4|}+o(1),
            \qquad s=2^h/D .}                                      \tag{6}
$$
In particular at the small end the limiting profile is
$2s^2+O(s^4)$. At the large end it is $4\kappa a+O(s^{-4})$,
giving (1) and also allowing any $h-m\to+\infty$.

Write $\mathcal D=\partial_c\partial_{\bar c}$.
The logarithm kernel has $\mathcal D\log|c|=\frac12\delta_0$
in the $dm$ convention. Therefore
$$
              \mathcal D f_s(c)=\frac{2\kappa}{|1-(c/s)^4|}.
$$
For instance factor the difference of squares in
$s^2\int\log|c^2/s^2-z|\,d\mu(z)$ and change variables on the
two branches. This proves the identity across the branch point too.

Put $V_m=\log|F_{r_2}/F_{r_1}|$. On the disk $|c|<4$,
$$
                    V_m\to(\log2)\mathbf1_M\quad\text{in }L^3 .
$$
This uses the [shifted-target argument](PrimeBall.md#6-identification-and-the-open-calculation)
with the present shifts. On $M$ the convergence is uniform, at
escaping parameters it follows from escape, and off the two preimages
of target disks of radii $r_i/4$ about $-r_i$ the functions are
bounded. Each preimage has area tending to zero. On a target disk
the density of the pushforward of area is subharmonic, since the
inverse branches are univalent by the critical-value bound there.
Its increasing circular means paired with the decreasing cube of
the negative log of normalized radius cost at most the disk mean
of this weight times the preimage area. The mean is finite, proving
the assertion.

The displayed densities $\mathcal D f_s$ are uniformly bounded in
$L^{3/2}$ on this disk. For $s\le8$ scale by $s$ and use integrability
of $|1-z^4|^{-3/2}$ on the plane. For larger $s$ use a constant
bound. Also $f_s$ and its gradient are uniformly bounded there by
the Lipschitz bound and $U(0)=0$.

Use a smooth cutoff $\eta$ supported on that disk, equal to one
on $|c|\le3$. The difference of the root sums of $f_s$, in the
order second minus first, is
$$
             2\int V_m \mathcal D(\eta f_s)\,dm .
$$
This is distributional integration by parts, justified by smoothing
the compactly supported continuous function $\eta f_s$ whose
Laplacian belongs to $L^{3/2}$. The terms with derivatives of $\eta$
vanish in the limit uniformly, and Hölder's inequality on the
other term gives (6) by (5).


For the small end use
$$
              \int_{\mathbb C}\frac{dm(u)}{|1-u^4|}
                       =\frac1{2\kappa}
$$
by $z=u^2$ and §4. The right side of (6), before the $o(1)$,
is exactly
$$
   2s^2-4\kappa s^4
         \int_{\mathbb C\setminus M}
            \frac{dm(c)}{|c|^4 |1-(s/c)^4|}.
$$
Since $|c|\ge1/4$ on the complement, the integral is bounded for
$s\le1/8$. At the other end use $|c|\le2$ on $M$. Both estimates
are for the profile, with the additive $o(1)$ in (6) kept separate.

## 7. Raising the precision without losing the coefficient

Here we remove the leading term that limits the precision in (3).
Choose odd $m$, $h\ge3m$ and a positive integer $K$ all of whose
prime factors are $3$ modulo four. The case $K=1$ is allowed.
Use
$$
 \begin{aligned}
 B&=D^5 2^{\lceil\log_2 K\rceil},\quad T=2^h B,\quad
 t_j=DB+1+2j,\quad 0\le j\le12DK,\\
 g_0(c)&=c^2,\quad g_1(c)=c(c+1),\quad g_2(c)=(c+1)^2 .
 \end{aligned}
$$
For each $g=g_i$ take the product $N_{r,g,j}$ of the resultants
over all $\zeta^K=1$, starting the same recursion at
$$
                 X_0=T^2,\qquad Y_0=(\zeta t_j g(c))^2 .
$$
Choose one common $j$ maximizing the product of all six entries,
again breaking ties by the least index. Drop the $j$ in the notation
and put
$$
        Q_r=\frac{N_{r,g_0}N_{r,g_2}}{N_{r,g_1}^2}.
$$
All six entries are odd positive integers with the prime restriction
(2), and
$$
 \boxed{\displaystyle Q_r\equiv1\pmod {T^{4K}},\qquad
   \frac1{KD^2}\log_2 \frac{Q_{r_2}}{Q_{r_1}}
                          \ \longrightarrow\ 8\kappa a .}           \tag{7}
$$
Congruences of odd fractions use the inverse of the denominator.
The convergence is uniform with **no upper bound on either** $K$
or $h$.

### Arithmetic proof

The product is a resultant with $z^K-1$ of an integer polynomial
in $z$. Each $\beta$ in either list has $\beta,\beta+1$ units
at two since $F_r(0)=F_r(-1)=r$ for odd $m$. Thus the entries
are odd. The factor at $\zeta=1$ is positive by the Gaussian norm
formula, and the others pair under conjugation.

At a prime $p$ dividing a product choose common roots of the two
resultant conditions in characteristic $p$. The possible $\zeta$
have order dividing the prime-to-$p$ part $K'$ of $K$. Their
degrees divide the exponent of $(\mathbb Z/K'\mathbb Z)^\times$,
whose two-part divides two by the condition on the odd primes of
$K$. This follows prime power by prime power and then by least
common multiple. In §2 use the least common multiple of the degrees
of $\beta,\zeta$ and two. Its two-part is still at most $D$.
This proves (2) even if $p$ divides $K$.

Write $\alpha=\zeta t_jg(\beta)$. For $h\ge1$ we have
$$
 X_h=\alpha^{2\cdot4^h} L_h(T^4/\alpha^4),\qquad
                     L_h\in\mathbb Z[z],\quad L_h(0)=1.
$$
Indeed $L_1(z)=(1+z)^2$ and the correspondingly normalized
$Y_1^2$ is $16z(z-1)^2$. Successive normalized $X_l,Y_l^2$
are polynomials in the preceding pair with constant terms one
and zero. Since $K$ is odd,
$$
            \prod_{\zeta^K=1} L_h(\zeta^{-4} z)
                             \ \in\ 1+z^K\mathbb Z[z^K].
$$
The coefficients are rational algebraic integers, and multiplying
$z$ by a $K$th root of unity permutes the factors. Consequently
this product is one modulo $T^{4K}$ when evaluated at
$T^4/(t_jg(\beta))^4$ at every place above two.
The prefactors cancel for each $\beta$ by $g_0 g_2=g_1^2$.
This proves the congruence in (7) at every index.

### Uniform bound over the groups

On our two lists $|g(\beta)|$ is bounded above and bounded away
from zero. Besides the disk about zero, the disk $|c+1|\le1/16$
also lies in $M$. For example, $f_c^2$ sends $|z|\le1/4$ into itself
there by $f_c^2(z)=z^4+2cz^2+c(c+1)$ and the triangle inequality.
For $w=\alpha/T$ we have $|w|=O(D^{-2})$ and
$2^h w=\zeta g(\beta)(D+O(D^{-4}))$. By (4),
$$
 H(X_h(\beta),Y_h(\beta))=2\cdot4^h\log T+
                  2\kappa D^2 |g(\beta)|^2+O(D^{-2}).
$$

For each of the $6DK$ choices of $r,g,\beta,\zeta$ the path in
$j$ starts in the chart at $O$ in §5. Its terminal length is
$O(DK/B)=O(D^{-4})$. Between indices $j,j'$ the terminal integral
of $\omega$ has modulus at least $c_0|j-j'|/B$, since the initial
integrand is $(1+O(D^{-8}))dw$ on the whole segment.

If a terminal path meets a small neighborhood of $(0,0)$, it lies
in a single coordinate disk there. Discard an index of smallest
coordinate modulus for that path. Discarding these indices for all
the paths leaves $J\ge6DK$ choices. For any one such path order
the remaining choices by increasing coordinate modulus. The $k$th
modulus is at least $c_0 k/(2B)$ because a disk containing $k+1$
of the original coordinates contains two whose indices differ by at
least $k$. Count the discarded nearest point in this argument.
Hence the loss $H-\log|X_h|$ at that choice is at most
$C+2\log(CB/k)$ by the double zero of $x$. For paths missing
the neighborhood the loss is bounded above by a constant.

Averaging over the $J$ choices bounds the mean loss per path by
$O(1+\log(B/J))=O(\log D)$ using $\log J!\ge J\log J-J$.
As in (5), the uniform individual upper bounds transfer this
lower estimate for the product to each entry at the maximizing
index. We obtain
$$
 \log N_{r,g}=2KD\,4^h\log T+
   2\kappa KD^2\sum_{F_r(\beta)=0}|g(\beta)|^2+O(KD\log D).
$$
Finally
$$
 |g_0(c)|^2+|g_2(c)|^2-2|g_1(c)|^2=(1+c+\bar c)^2 .
$$
The constant, holomorphic and antiholomorphic terms have identical
root sums for $r_1,r_2$ when $D>2$, by Newton sums. The remaining
term is $2|c|^2$. Since $J_{r_2}-J_{r_1}\to 2a\log 2$ by §6
applied to $|c|^2$, this proves (7).

## 8. Matching the inputs at every finite prime

It is possible to arrange the congruence of (7), **and** exact
agreement of the input valuations as multisets at every finite
place, while retaining a nonzero multiple of the area.
Use the same parameters as in §7, replacing the three polynomials by
$$
                 g_{u,b}(c)=(c+u)(c-b),
               \qquad u=0,1,\quad b=1,7 .
$$
Choose one index maximizing the product of the eight entries over
$0\le j\le16DK$. Use the same notation for $N$ with the two
subscripts $u,b$ in place of $g$, and write
$$
       W_r=\frac{N_{r,0,7}N_{r,1,1}}{N_{r,1,7}N_{r,0,1}} .
$$
Then
$$
 \boxed{\displaystyle W_r\equiv1\pmod {T^{4K}},\qquad
    \frac1{KD^2}\log_2 \frac{W_{r_2}}{W_{r_1}}
                             \ \longrightarrow\ 48\kappa a .}        \tag{8}
$$
All the prime restrictions in (2) apply.

To see the extra matching, fix $b$ and $r$. Both columns $u=0,1$
have product over $\beta$ exactly $rF_r(b)$. Fix any finite place
of a splitting field. If its prime does not divide $r$, both
$\beta$ and $\beta+1$ are units throughout the list, so the
valuations agree term by term. At two also $\beta-b$ is a unit
because $F_r(-1)$ is odd and $b$ is odd.

Suppose $p\mid r$. Neither two nor seven divides $r$, since
$2^3\equiv1\bmod 7$ and $-1$ is not a power of two modulo seven.
Thus $p\nmid b(b+1)$. Modulo $p$ the roots at zero and $-1$
are simple since $P_m'(0)=1,\ P_m'(-1)=-1$. Exactly one
$\beta$ reduces to each of them. The factor $\beta-b$ is a
unit at both. The valuations of the two extra factors $\beta$
and $\beta+1$ on this pair are therefore exchanged, each having
one nonzero value $v(r)$ by the product formula for the roots.
This proves the multiset claim also after multiplying both lists
by $\zeta t_j$. The same permutation works for both $b$ at once. The permutation
can depend on the place.

The proof in §7 applies since the products of the polynomials
match pointwise, and the roots stay away from $1$ and $7$.
Both are escaping parameters, with fixed neighborhoods uniformly
escaping past our targets for large $m$.
Now writing $x=c+\bar c$, the signed sum of the four squared
moduli is
$$
             (-1-x)(48-6x)=6x^2-42x-48 .
$$
Newton sums leave $12(J_{r_2}-J_{r_1})$, giving (8).

## 9. The first surviving bit

In (7), put $d=v_2(T)$. For every common index,
$$
 v_2(Q_r-1)\ge4Kd+2h,\qquad
 \text{equality}\ \Longleftrightarrow\
       K\equiv 2^j\pmod {2D-1}\ \text{for some }0\le j\le m .      \tag{9}
$$
Use the formal logarithm of $L_h$. If $M_l$ is the normalized
$Y_l^2$, then $M_l\in 2^{4l}z\mathbb Z[z]$ for $l\ge1$ by
the recursion. Since
$L_{l+1}=L_l^4(1+M_l/L_l^2)^2$, we have
$$
 \log L_h=2^{2h-1}\log(1+z)+
       \sum_{l=1}^{h-1}2\cdot4^{h-1-l}\log(1+M_l/L_l^2).
$$
The sum has coefficients divisible in $\mathbb Z_2$ by
$2^{2h+1}$. Project onto multiples of $K$ by summing over
$\zeta$. After evaluating at $z=T^4/(t_jg)^4$, the term at $K$
is $2^{4Kd+2h-1}$ times $e(t_jg)^{-4K}$ with the same
$e\equiv1\bmod4$ for every $g$. Terms at $qK$, $q\ge2$,
have at least $4Kd(q-1)-v_2(q)\ge2$ further bits.
These series converge at two and $v_2(\log Q_r)=v_2(Q_r-1)$
by (7) and the log series. Thus the question reduces to whether
$$
       S=\sum_{F_r(\beta)=0}
                  (\beta^{-4K}-(\beta+1)^{-4K})^2
$$
is twice a unit.

Modulo two, $F_r=1+L$ with $L(c)=\sum_{i=0}^m c^{2^i}$.
Its simple roots $b$ pair as $b,b+1$ since $m$ is odd.
They lie in $\mathbb F_{2D}$ by $L^2+L=c+c^{2D}$ and lift
uniquely to the unramified extension at two by the unit derivative.
In each pair the fourth powers of the lifts and the fourth powers
of those lifts plus one exchange modulo eight, by the binomial
theorem. Thus $S$ is even and modulo two
$$
                S/2\equiv\sum_b b^{-8K}=\sum_b b^{-K}
$$
since the sum is fixed by squaring. By logarithmic differentiation
in characteristic two,
$$
       \sum_{k\ge1}\left(\sum_b b^{-k}\right)z^k
                 =\frac z{1+L(z)}=\frac{L(z)}{1+z^{2D-1}}.
$$
This proves (9).

### Calibration

Replace $P_m$ everywhere in §7 by
$$
                 C_m(c)=c+\left(\sum_{i=0}^{m-1}c^{2^i}\right)^2.
$$
This is the same polynomial modulo four, since $P_{m-1}$ agrees
with the sum modulo two. Both the prime restriction and (9)
survive unchanged. The scalar in (7) becomes exactly $8\kappa$.
Indeed all roots of $C_m+r$ have
$1<|\beta|\le\exp(O((\log D)/D))$. For the lower bound use
$|C_m|\le1+m^2$ in the unit disk. For the upper bound put
$R=|\beta|^{D/2}$. The last term of the sum has modulus $R$
and the others total at most $m\sqrt R$, so for $R\ge 4m^2$
we have $R^2/4\le r+R$. Hence the stated bound.

In fact $r\le|\beta|+m^2|\beta|^D$ implies
$|\beta+1|\ge|\beta|-1\ge D^{-1}$ for large $D$.
In the proof of §7 the spacing bound can therefore lose a
factor $D^2$, which still costs only $O(\log D)$ per path.
By the root product,
$$
        \sum|\beta|^2
           =D+2\sum\log|\beta|+O((\log D)^2/D)
           =D+2\log r+o(1).
$$
The Newton cancellation in §7 is unchanged, giving $8\kappa$
as asserted. This differs from (7). The exterior area theorem
for the capacity-one set $M$ gives $a\le1$ with equality only
for a disk of radius one, whereas $-2,1/4\in M$.

## 10. What remains to sum

For (8) take
$$
     e_p=v_p(W_{r_2})-v_p(W_{r_1}).
$$
We need an independent evaluation of
$$
       \lim_{\substack{m\to\infty\\ m\ \mathrm{odd}}}
        \frac1{KD^2}
             \sum_{p\equiv\pm1\bmod 2^{h+2-m}}e_p\log_2 p .
$$
One can choose the growth of both $K$ and $h$. Choosing $h$
much larger than $D^2$ forces more correct bits at two than the
entire real log ratio. The congruence controls the difference of
numerator and denominator, but the denominators can be very large.
The input valuations in §8 do not fix how the **output** factors
are distributed. The calibration in §9 illustrates why the prime
restriction and first bit in (7) alone cannot compute the real
limit. I have no independent evaluation yet.

The [integer checks](check_square_tower.py) cover 182 entries
of the first construction, 91 valuations of their differences,
208 instances of the congruence and bit test in §§7 and 9,
and 268 instances of (8)'s congruence. They check finite algebra.
The limiting arguments above are informal.
