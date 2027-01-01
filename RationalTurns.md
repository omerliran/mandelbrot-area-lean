# Which rational rotations preserve a finite root difference?

Informal proof for review, 27 December 2026. The [shifted root sums](RotatedRoot.md) give a real number $S_m(\ell)$ for any integer $\ell$. The unshifted limit is $a=|M|/\pi$. For a fixed rational $\alpha$ in turns, take $\ell_m$ to be a nearest integer to $D\alpha$, $D=2^m$. Then

* If $\alpha$ is dyadic, $S_m(\ell_m)$ has a finite limit. At $0,1/2$ it equals $a$. At $1/4,3/4$ it is **strictly larger** than $a$.
* For **every other rational** there is $b_\alpha>0$ with
$$
                S_m(\ell_m)\le -b_\alpha m+O_\alpha(1).              \tag{1}
$$
  Even for arbitrary $\ell_m/D\to\alpha$ modulo one the limit is $-\infty$ in this case.

This happens although almost every turn gives a finite limit and the mean converges to a number strictly **below** $a$. There is a dense $G_\delta$ of turns giving $-\infty$. Thus continuation in the rotation from an open interval of finite values cannot compute the unshifted limit. The result does not exclude a formula for the single value at zero.

The main point is a recurrent loss at one **primitive parabolic parameter** chosen using the denominator of the rotation. A putative cancellation makes one repelling Fatou coordinate advance by a constant under multiplying the ray height by $2^h$. We disprove that symmetry by counting accesses at the entire parabolic cycle. Section 6 supplies the local passage calculation used to match the parameter angle exactly.

## 1. Laurent energies

Put $f_c(z)=z^2+c$, $P_m(c)=f_c^m(c)$, $R=D^2$, $dm=dA/\pi$, $e(t)=\exp(2\pi i t)$. Write $\Phi,\Psi$ for the exterior map of $M$ and its inverse and $\psi_c$ for the inverse dynamical Böttcher coordinate. Use
$$
 H_\alpha(w)=e(-\alpha)\,\psi_{\Psi(w)}(e(\alpha)w)
    =w+\beta_0(\alpha)+\sum_{j\ge1}\beta_j(\alpha)w^{-j},\qquad
 S(\alpha)=1-\sum_{j\ge1} j|\beta_j(\alpha)|^2 .
$$
We allow $-\infty$. For $P_m(c)=T$ with $T=R,2R$, the mark $e(\ell/D)H_{\ell/D}(\Phi(c))$ is the dynamical root of $f_c^m(z)=T$ moved $\ell$ places from $z=c$. Subtract the sums of squared moduli of the marks at $2R$ and $R$ in that order and divide by $2\log2$. By [the uniform comparison](RotatedRoot.md#2-a-uniform-comparison),
$$
 S_m(\ell)=1-\sum_{j\ge1} j|\beta_j(\ell/D)|^2 K_{m,j}+o(1),\quad
 e^{-2js_m}\le K_{m,j}\le e^{-2jt_m},\quad
 t_m=\frac{\log R}{D},\quad s_m=\frac{\log(2R)}{D}.                 \tag{2}
$$
The lower bound on the subtracted energy is exactly the integral of $|H_{\ell/D}'-1|^2\,dm$ on $|w|>\exp(s_m)$. In particular a fixed exact rotation converges to $S$ whenever it is available on all sufficiently fine grids. At every point where $S=-\infty$, continuity of the individual coefficients and finite truncation give convergence to $-\infty$ under arbitrary approaching rotations. Also $S$ is upper semicontinuous.

For a fixed dyadic angle with denominator dividing $2^r$, the mark solves $f_c^r(z)=P_r(c)$. Its derivative has finite square integral on bounded subsets of the exterior parameter region. Indeed there are finitely many branch points and all finite branches are bounded near them. Pass to a finite power cover and use removable singularities and conformal invariance. Composing with $\Psi$ gives finiteness in (2), treating infinity separately by the Laurent series. Oddness gives the half-turn case.

For the almost-everywhere assertion, by [the table calculation](RotatedRoot.md#an-upper-bound-from-the-exterior) the $\beta_j$ are trigonometric polynomials of degree at most $2(j+1)$ and
$$
  \int_0^1 S(\alpha)\,d\alpha
   =\sum_{n\ge1}\int_M |Q_n'|^2\,dm < 7/16 < a ,
$$
where $Q_n$ is the coefficient of $w^{1-2n}$ in $\psi_c(w)$. In particular the integral of $1-S$ is finite. On a grid cell the squared difference to the rounded value of $\beta_j$ is at most the cell length times the cell integral of $|\beta_j'|^2$. Thus, writing $\alpha_m=\ell_m/D$, we have
$$
 \int_0^1 \sum_{j\ge1}j K_{m,j}|\beta_j(\alpha_m)-\beta_j(\alpha)|^2\,d\alpha
 \lesssim \sup_{j\ge1}\frac{(j+1)^2 e^{-2jt_m}}{D^2}
                   \int_0^1(1-S)\,d\alpha \ \lesssim\ m^{-2}.
$$
Summability and the triangle inequality in the weighted square norm give almost-everywhere convergence to $S$. They also give convergence in $L^1$ by Cauchy–Schwarz. Once (1) and the proof that $S=-\infty$ at all non-dyadic rationals are established, $\bigcap_{n\ge1}\{S<-n\}$ gives the dense $G_\delta$.

## 2. The quarter-turn goes the other way

After the phase correction the quarter-turn mark is $Z(c)=\sqrt{c(c+2)}$ with $Z\sim c+1$ at infinity. This follows by squaring once, since $f_c(z)=-P_1(c)$. Its branches differ only by a sign. Hence
$$
 S(1/4)=S(3/4)=\int_M\frac{|c+1|^2}{|c(c+2)|}\,dm(c).
$$
Indeed apply Green's formula to $\bar Z\,dZ$ inside a parameter equipotential. The form is single-valued, the small-circle contributions at the two simple branch points vanish, and one can decrease the height to zero.

We compare to the [verified bound reported by Geoffrey Irving](https://github.com/girving/ray-render/blob/9979eff532eed6eec997445810894c6d6338fbb5/README.md), $|M|\le239397/2^{17}$. The main cardioid, parametrized by $c=\lambda/2-\lambda^2/4$, contributes at least
$$
 s=\tfrac12(1+3/8^2+5(17/128)^2).
$$
Indeed $Z=\sqrt\lambda\,\sqrt{(1-\lambda/4)(1-\lambda^2/4)}$. The first three coefficients after the half power are $1,-1/8,-17/128$ and the monomials are orthogonal after differentiation.

Use also the two nonreal period-three centers $z,\bar z$. Write $q(X)=X^3+2X^2+X+1$ and write $-r$ for its real root, $r>7/4$. The multiplier derivative at $z$ is $8z P_1(z)P_2'(z)$ by differentiating the product around the cycle starting at its point zero at the center. The derivative of that point equals $P_2'(z)$ by the fixed point equation. Use just the first coefficient on each multiplier disk, using [the multiplier parametrization](https://arxiv.org/pdf/math/9905169#page=29). Here $P_2=Xq(X)$,
$|z|^2=1/r$, $|z||z+2|=\sqrt{2+1/r^2}$, and $|q'(z)|^2=23/q'(-r)$ by the discriminant. The two contributions together are at least
$$
 \frac{2 r^3 q'(-r)}{64\cdot23\sqrt{2+1/r^2}}.
$$
Adding this to $s$, even replacing $r$ by $7/4$ and the square root by $11/7$, gives more than $291/500$, which exceeds $239397/(2^{17}\pi)$.

## 3. Choosing a primitive root for each rational turn

Let the reduced denominator of $\alpha$ be $2^t q$, $q>1$ odd. Choose
$$
 h\ge t,\quad h\equiv1\pmod{\operatorname{lcm}(q,\varphi(q))},
 \quad d=2^h>128 q^2,
 \qquad \theta=\frac{u}{q(d-1)}
$$
where $u\in(0,2q)$ is odd and $u\equiv-qd\alpha\bmod q$. Thus
$$
          d(\theta+\alpha)=\theta\bmod 1,\qquad
          (1-d)\theta\ \text{has order }q\pmod1.                    \tag{3}
$$
Let $p$ be the exact doubling period of $\theta$. Then $p\mid h\varphi(q)$ since $d^{\varphi(q)}-1$ is divisible by $d-1$ and by $q$, which are coprime since $d\equiv2\bmod q$. In particular
$$
                               q\nmid 2p.                           \tag{4}
$$

The smallest two members of the doubling orbit in $[0,1)$ are $\theta,2\theta$. To see this, the iterate at $kh+j$, $0\le j<h$, has the form $2^j\theta+b/q$ modulo one. Put $L=2^{h-j}$. If $L>4q$, then $2^j\theta<1/q$, so adding the residue $0\le b/q<1$ causes no wrap. If $L\le4q$, the distance of $q\,2^j\theta=u/L+u/(L(d-1))$ to the integers is at least $1/(4q)-2q/(d-1)>1/(5q)$ by oddness of $u$. The resulting angle is greater than $2\theta$. These estimates also show that a return to $\theta$ requires $j=0$, and $d\theta\ne\theta\bmod1$. Thus $p\ge 2h$.

Use [Schleicher's rational parameter ray theorem and the characteristic point description](https://arxiv.org/pdf/math/9711213#page=2) and [Milnor's orbit portrait lemmas 2.6–2.7](https://arxiv.org/pdf/math/9905169#page=11). The parameter ray $\theta$ lands at a parabolic parameter $c_*$. The angle $\theta$ is an endpoint of the characteristic arc. Its interior contains neither zero nor any angle of the portrait. In a satellite portrait all the angles would constitute one doubling orbit. Thus the other endpoint would have to be $2\theta$, by minimality of $\theta$ and the next-angle property. Both rays would land at the same point, which would then be fixed. The permutation of the rays by doubling preserves their cyclic order. Since $\theta$ goes to its successor, every angle would go to its successor. All except the last would be below $1/2$, forcing $\theta=1/(2^p-1)$. This contradicts $p\ge 2h$ and the formula for $\theta$.

The parameter is therefore primitive. Write $b=2^p$, $F_c=f_c^p$, $F=F_{c_*}$. The dynamical ray $\theta$ lands at the simple parabolic point $z_*$ to which $F^n(c_*)$ converges. The set $E$ of all ray angles at this cycle has size $2p$, and doubling permutes it. Let $A$ be the attracting Fatou coordinate on the basin of $z_*$ and $B$ the repelling Fatou coordinate on a repelling petal, both increasing by one under $F$. We use the normalizations of §6.

## 4. A forbidden symmetry in the repelling coordinate

Write
$$
       Z(s)=\psi_{c_*}(e(\theta)\exp(s)),\qquad \Re s>0.
$$
For small $s$ in the right half-plane, $Z(s)$ is in the repelling petal and $B(Z(bs))=B(Z(s))+1$ when both arguments are sufficiently small. We claim that
$$
              B(Z(ds))-B(Z(s))                                     \tag{5}
$$
is **nonconstant** on every sufficiently short initial positive interval.

Here are the details near the bounding rays. The Julia set at $c_*$ is connected and geometrically finite since the critical orbit converges to the parabolic cycle. Thus the exterior map extends continuously by [Tan and Yin](https://math.univ-angers.fr/~tanlei/papers/tymsri.pdf#page=1) and the boundary extension theorem. In the local variable $W$ of §6 the map is $W\mapsto W+1+O(1/W)$. To see the uniform petal assertion use $F(Z(s))=Z(bs)$ and take a small fixed outer shell $\delta/b\le |s|\le\delta$, $\Re s\ge0$. Its image misses $z_*$ since this point has just finitely many accesses, and the whole small half-disk maps into the coordinate neighborhood. The real part of $W$ decreases by at least $1/2$ on each backward step. In particular $\Re W\to-\infty$ uniformly, and along a positive ray the magnitude of $W$ is comparable to $\log(1/s)$ since the increments are also bounded above in modulus. The same argument applies at every access to the cycle.

By (3)–(4) some $\nu\in E$ satisfies
$$
              d\nu+(1-d)\theta\notin E\pmod1 .
$$
Otherwise $E=dE$ is invariant under a translation of order $q$, contradicting (4). Take a large multiple $k$ of $p$ and a preimage $\theta_0$ of $\nu$ under $2^k$, very close to $\theta$ but different. Put $\theta_1=\theta+d(\theta_0-\theta)$, using nearby real lifts. Neither angle is itself in $E$ for a sufficiently close choice. The ray $\theta_0$ eventually lands under iteration on the parabolic cycle, but $\theta_1$ eventually lands on a repelling cycle. Indeed its $2^k$ image is periodic, being a combination of periodic angles, and is outside $E$. Rational ray landing and the absence of another nonrepelling cycle give the assertion.

At $s=2\pi i(\theta_0-\theta)+x$, $x\downarrow0$, the distance of $Z(s)$ from its limit is comparable to $1/\log(1/x)$. This follows from the petal estimate after finitely many forward steps, since the critical point is in the Fatou set. The corresponding distance of $Z(ds)$ is $O(x^\gamma)$ for some $\gamma>0$ by the contraction of the local inverse at the repelling cycle, again followed by a regular pullback. Both limits are inside the repelling coordinate domain by choice of the angles, so applying $B$ preserves these orders. If (5) were constant on an interval, it would be constant throughout a small right half-disk by holomorphic uniqueness, which contradicts the different orders just obtained.

## 5. Passing from the dynamical ray to the parameter grid

For all sufficiently small fixed real $s>0$ set
$$
        w_N(s)=e(\theta)\exp(s/b^N),\qquad c_N(s)=\Psi(w_N(s)).
$$
We first establish the following exact choice of the external angle and phase. Use the parameter coordinate $\mathfrak c(r^2)$ and Fatou coordinates of §6. Then
$$
 c_N(s)=\mathfrak c\big((\pi/(N-\tau_N(s)))^2\big),\qquad
 \tau_N(s)\longrightarrow \tau(s)=B(Z(s))-A(c_*).                    \tag{6}
$$
To prove this, initially solve for a parameter $c$ in this form with unknown phase near $\tau(s)$ by imposing
$$
                     F_c^N(c)=Z_c(s),\qquad
      Z_c(s)=\psi_c(e(\theta)\exp s).
$$
The right side is holomorphic near $c_*$ for fixed $s$ by the exterior inverse above the critical level. The passage formula (10) below gives a simple limiting equation in the phase with the stated solution. Rouché's theorem gives a unique nearby solution for large $N$, continuously for $s$ on each small compact interval of positive heights. The local solutions patch by uniqueness. For this solution $\Phi(c)^{b^N}=e(\theta)\exp s$, since the critical value escapes. Thus the angle $\theta_N$ of $\Phi(c)$ is constant over the interval.

Take an interval $[s_0,bs_0]$ at sufficiently small heights. The solution for $N-1,s_0$ also solves the equation for $N,bs_0$, since $F_c(Z_c(s_0))=Z_c(bs_0)$. Its phase when written at time $N$ increases by one, exactly as $\tau(bs_0)=\tau(s_0)+1$. Hence the nearby solutions coincide by uniqueness. This gives $\theta_N=\theta_{N-1}$ eventually. Write $\alpha$ for this stabilized angle. It is rational since $b^N\alpha=\theta\bmod1$. Its parameter ray has a radial sequence tending to the parabolic parameter $c_*$. By [the rational parameter ray theorem](https://arxiv.org/pdf/math/9711213#page=2), it lands there and must be periodic under doubling, since strictly preperiodic angles land at Misiurewicz parameters. Multiplication by $b$ is invertible on the finite doubling cycle of $\alpha$. Thus $b^N\alpha=b^{N-1}\alpha=\theta\bmod1$ gives $b\alpha=\alpha$ and $\alpha=\theta$ modulo one. This proves (6) on any such interval. The argument does not infer the angle just from the landing point, which has two accesses.

At each fixed $s$ consider, on $\Re y>s/2$,
$$
              V_N(y)=Z_{c_N(s)}(y/b^N).
$$
Every subsequential limit $V$ is holomorphic, by the escape bound and normal families. It is nonconstant since $V(s)=c_*$ and $V(bs)=F(c_*)\ne c_*$. The image is in the filled set by continuity of the escape rate, hence in the immediate parabolic basin containing $c_*$ by openness and connectedness. For $y$ near $s$ we have $F_{c_N(s)}^N(V_N(y))=Z_{c_N(s)}(y)$. Apply (10) and then $B$ to get
$$
                A(V(y))=A(c_*)+B(Z(y))-B(Z(s)).
$$
The identity extends along $[s,ds]$ by holomorphic continuation when $ds$ is sufficiently small. In particular (3) gives
$$
 \begin{aligned}
  f_{c_N(s)}^h\big(e(\alpha)H_\alpha(w_N(s))\big)&=V_N(ds),\\
  A(V(ds)) &= A(c_*) + B(Z(ds))-B(Z(s)).                            \tag{7}
 \end{aligned}
$$

By §4 choose $s_1,s_2$ with distinct right sides in (7). Then for some $\delta>0$ and all large $N$,
$$
 |H_\alpha(w_N(s_1))-H_\alpha(w_N(s_2))|>\delta .                      \tag{8}
$$
Otherwise simultaneous extraction at the two heights gives equal limiting marks. Applying $f_{c_*}^h$ gives equal $V(ds_i)$ and thus equal $A$-values, a contradiction. Subtraction of the leading $w$ term preserves a fixed positive separation.

In the coordinate $w=e(\theta)\exp(s/b^N)$ take a bounded rectangle compactly inside $\Re s>0$ with both test points in its interior. On its image the integral of $|H_\alpha'-1|^2\,dm$ is bounded below independently of large $N$ by (8), conformal invariance, and the mean value bound for a holomorphic derivative along $[s_1,s_2]$. Taking $N$ in a fixed arithmetic progression with sufficiently large step gives disjoint images by their moduli. Thus $S(\alpha)=-\infty$.

For rounded shifts (8) still holds with a smaller constant whenever $b^N/D$ is sufficiently small. Indeed the dynamical arguments have clearance in log modulus $s_i/(2b^N)$ above the critical level and the inverse is uniformly bounded there on disks of half this radius. Cauchy's estimate gives an error $O(b^N/D)$ for the two marks. For $N\le m/(2p)$ the indicated rectangles are above $s_m$ in log modulus for all large $m$. There are at least a fixed positive multiple of $m$ disjoint rectangles available. Equation (2) now proves (1). The same proof gives a loss of at least a positive multiple of
$$
        \log\min\{1/s_m,\ 1/\|\ell_m/D-\alpha\|_{\mathbb R/\mathbb Z}\}
$$
up to an additive constant for arbitrary approaching shifts. Use $b^N$ less than a sufficiently small constant times that minimum.

## 6. Local passage and normalization

We detail the elementary simple-parabolic passage to specify the parameter dependence needed in (6). By [the primitive parabolic case for quadratic maps](https://arxiv.org/pdf/math/9905169#page=24), the two fixed points of $F_c$ near $z_*$ separate to first order in $\sqrt{c-c_*}$ and their multipliers also vary to first order in that variable. Write their mean as $m(c)$, put $\eta=F''(z_*)/2\ne0$ and use $u=\eta(z-m(c))$. Their new positions are $\pm ir$ where $r^2$ is a local holomorphic parameter with nonzero derivative and $c=\mathfrak c(r^2)$. Factoring out the fixed points gives the local form
$$
              g_r(u)=u+(u^2+r^2)(1+a_0u+O(|u|^2+|r|^2)).              \tag{9}
$$
Here the second factor is holomorphic in $u,r^2$. Put $\kappa=1-a_0$, $W=-1/u$. At $r=0$ the map becomes $W\mapsto W+1+O(1/W)$. In the attracting and repelling half-planes $\Re W>R_0$ and $\Re W<-R_0$ take respectively
$$
       H^-(u)=W+\kappa\log(-u),\qquad H^+(u)=W+\kappa\log u
$$
with logs real for positive arguments. Both have increment $1+O(u^2)$. Summing the error gives $A=\lim_{j\to\infty}(H^-\circ g_0^j-j)$ and $B=\lim_{j\to\infty}(H^+\circ g_0^{-j}+j)$ on these petals, using the local inverse. The difference from the respective $H^\pm$ is $O(1/|\Re W|)$. Thus these coordinates are univalent on slightly smaller half-planes by the derivative estimate in $W$ and integration on segments. Continue $A$ to the attracting basin by forward iteration. We write $A,B$ also in the physical $z$ variable.

We need only the following local form of the passage. For $x$ in the attracting basin and $y$ in the repelling petal with $B(y)=A(x)+\tau$, one has
$$
       F_{\mathfrak c(r^2)}^N(x)\longrightarrow B^{-1}(A(x)+\tau),
                \qquad r=\pi/(N-\tau).                             \tag{10}
$$
Convergence is locally uniform in $x,\tau$ around such a pair, with the local inverse taking value $y$.

To check it, start forward from $x$ and backward from an independent point near $y$ which we again call $y$. Use $n=\lfloor N/2\rfloor$ forward and $N-n$ backward steps. After a fixed large $L$ steps on the respective sides, the positions for (9) are represented by
$$
        u=-r\cot(rQ)\quad\text{and}\quad u=r\cot(rQ)
$$
respectively, with $Q=L+O(\log L)$ for large $N$ depending on $L$, by the unperturbed estimates and convergence for fixed times. Take the branches of $Q$ tending to $-1/u$ and $1/u$ on the respective sides. Until the middle step the actual lift at step $j$ satisfies $Q=j+O(\log j)$ and $|u|\le C/j$. Indeed as long as $|Q-j|\le C_1\log j$ we have $|\sin(rQ)|\gtrsim j/N$ and $|u|\lesssim1/j$, with absolute comparison constants once $L$ is large relative to $C_1$. The forward step integrates $du/(u^2+r^2)$ with increment $1+O(1/j)$ and the backward step integrates its negative with the same estimate. For the latter use the local inverse, with increment in $u$ equal to $-(u^2+r^2)(1+O(|u|+|r|^2))$ by factoring its fixed points. On both segments the denominator stays within a relative $O(1/j)$ of its initial value. Summing proves the bounds by induction with $C_1$ chosen first sufficiently large.

Use corrected coordinates on the two sides
$$
 L_r^-=Q+\kappa\log(r/\sin(rQ)),\qquad
 L_r^+=-Q+\kappa\log(r/\sin(rQ)).
$$
The logs use the branches near positive real values. Both have differential $(1+\kappa u)\,du/(u^2+r^2)$. Integrating this differential over a forward increment $(u^2+r^2)S$ in (9) gives
$$
 (1+\kappa u)S-u S^2+O(|u|^2+|r|^2)=1+O(|u|^2+|r|^2).
$$
The backward error has the same bound. Consequently the middle values are $A(x)+n+o(1)$ on the incoming side and $B(y)-(N-n)+o(1)$ on the outgoing side. To see the little-oh, use the fixed $L$ limit first and then the summable bound $O(\sum_{j\ge L}j^{-2})$.

The two middle points are $O(\log N/N^2)$. At the same point in this small disk the coordinates differ by $\pi/r$, since the cotangent arguments are supplementary. The common coordinate after translation is univalent there by its differential, which is $(1+o(1))/r^2$ uniformly. Thus matching the middle values is equivalent to matching the points, and the equation for $y$ becomes
$$
                         A(x)-B(y)+\tau+o(1)=0 .
$$
The estimates hold locally uniformly in the starting values and phase. Rouché's theorem on a small disk about the simple zero gives (10), since the matched point $y$ is precisely the forward image. This proof only uses the local inverse on the outgoing end.

[Exact arithmetic checks](check_rational_turns.py) cover the quarter-turn comparison and sample the general angle construction. The analytic argument and the classification of rational turns are informal. The finite evaluation of the unshifted sum is still open here.
