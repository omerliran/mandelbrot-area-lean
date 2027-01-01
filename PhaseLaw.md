# Exactly how much Gaussian damping preserves the area

Informal argument, 1 January 2027. This continues the [fixed two-variable recurrence](Chirp.md). We use $dm=dA/\pi$, $a=m(M)$, $f_c(z)=z^2+c$, $K_c$ for the filled Julia set of $f_c$ and $H$ for the union of attracting parameter components. The [joint Lean result](swarm/exceptional/ZeroExceptional.lean) gives $m(M\setminus H)=0$. This is the only parameter coverage input. In particular we do not assume any rate for convergence of the areas of successive sublevels.

At each depth $n$, take independent $Z_j$ with plane Cauchy density $(1+|z|^2)^{-3/2}/2$ against $dm$ and set
$$
   T_j=1+\eta Z_j,\qquad Y_0(c)=c,\qquad
                    Y_{j+1}(c)=c+T_jY_j(c)^2 .
$$
This is exactly the Gaussian-damped Fourier update in [Chirp (8)–(11)](Chirp.md). The noise level $\eta=\eta_n$ is constant during those $n$ steps.

For $c\in H$ let $\mathcal O_c$ be the attracting cycle of period $p$. Define
$$
 \boxed{\displaystyle
    h(c)=\frac1p\sum_{z\in\mathcal O_c}
        \frac{|z|^2}{2}
           \int_{\mathbb C\setminus K_c}
                \frac{dm(w)}{|w-f_c(z)|^3}.}                         \tag{1}
$$
The integral is finite because $f_c(z)$ lies in the interior of $K_c$. The average is measurable by local continuation of the cycle and measurability of the escape set.

Take $q_n\downarrow0$ with $\log(1/q_n)=o(2^n)$ and put
$$
       b_n=\log_2(1+\log(1/q_n)),\qquad
                        N_n=n-b_n\longrightarrow\infty .
$$
Then whenever $\eta_n\to0$ and $\eta_n N_n\to\lambda\in[0,+\infty]$,
$$
 \boxed{\displaystyle
  \int_{\mathbb C}\mathbb E e^{-q_n|Y_n(c)|^2}\,dm(c)
       \longrightarrow S(\lambda)=\int_H e^{-\lambda h(c)}\,dm(c),}     \tag{2}
$$
with $S(\infty)=0$. Here $N_n$ is the number of steps during which escape is still visible to the terminal Gaussian, up to an additive uncertainty that is negligible on this scale.

The function $S$ is strictly decreasing, $S(0)=a$, and
$$
                          S(\lambda)\sim 1/\lambda
                                  \qquad(\lambda\to+\infty).          \tag{3}
$$
Consequently the area is preserved **if and only if** $\eta_n N_n\to0$ among vanishing noise levels. Necessity follows by taking subsequences with a positive or infinite limit for the product. For $q_n=1/2^n$ the criterion is simply $n\eta_n\to0$.

This differs from the [cyclic formula with bounded noise](Noise.md), which first takes a large cycle length at a fixed trapping radius. The unbounded Cauchy noise makes large perturbations possible however small its scale.

## 1. Escape and integration at infinity

For $\eta\le1$, $|T_j|<r\le1/2$ has probability at most $4\eta r^2$, since $T_j$ has density
$$
                  \frac{\eta}{2(\eta^2+|v-1|^2)^{3/2}}.
$$
Thus, except with probability $O(\eta)$, all future multipliers after any specified time, including a stopping time, satisfy
$$
                         |T_{j+k}|\ge 2^{-k-1},\qquad k\ge0.         \tag{4}
$$
At a stopping time $j$ the event is conditional on the history through $Y_j$, before drawing $T_j$. Under (4), if $|Y_j|\ge 8L$ with $L\ge1$ and $|c|\le8L$, then
$$
                   |Y_{j+k}|\ge 2^{k+3} L^{2^k}.                     \tag{5}
$$
Indeed $|T_{j+k}||Y_{j+k}|^2\ge2^{k+5} L^{2^{k+1}}$ and subtracting $|c|$ leaves more than half.

For $|c|\ge8$ apply (5) at zero with $L=|c|/8$. On the good event the integral in this region is at most
$$
   64\int_1^\infty e^{-q_n u^{2^n}}du
            \le 64\big(\Gamma(1+2^{-n})q_n^{-2^{-n}}-e^{-q_n}\big)=o(1)
$$
using $u=|c|^2/64$.

On the complementary event use [RieszOrbit (2)](RieszOrbit.md) on each realized polynomial after dividing by its leading coefficient $A_n$. This bounds the *whole-plane* integral by
$$
               \Gamma(1+1/d) q_n^{-1/d}\,|A_n|^{-2/d},
                                \qquad d=2^n .
$$
The last factor has uniformly bounded $3/2$ moment. In fact $\mathbb E|T_j|^{-3/2}$ is bounded uniformly by splitting at radius $1/2$ and using the displayed density. Independence, the product in [Chirp (10)](Chirp.md) and concavity bound $\mathbb E|A_n|^{-3/d}$ by the square of a uniform bound at least one. Hölder gives an exceptional contribution $O(\eta^{1/3})$. This proves uniform control at infinity.

For fixed $c\notin M$, after finitely many noiseless steps the orbit has modulus strictly above $8L$ with $L>\max(1,|c|)$. On that finite segment the noisy orbit converges in probability to the deterministic one. Thus (5) and $\log(1/q_n)=o(2^n)$ give zero as the pointwise limit in (2) outside $M$.

## 2. Attraction for a fixed parameter

Fix $c\in H$. The critical orbit converges to the attracting cycle. We recall explicitly why almost every dynamical point either converges to the cycle or escapes. This also supplies the stability properties needed below.

Choose small closed disks about the cycle, each mapped strictly inside the next. Indeed take numbers $l_i>|f_c'(z_i)|$ with product below one and choose successive radius ratios larger than $l_i$ with product one. Small enough radii then work. For the maps $z\mapsto c+(1+v)z^2$ with $|v|\le\delta$ sufficiently small, the same disks still work. They can be chosen so each full turn has a common Lipschitz bound strictly below one.

For the unperturbed map $f=f_c$ add finitely many small closed disks covering the initial critical orbit starting at zero, and a closed exterior neighborhood of infinity, so that the closed union $U$ maps into its interior. For the finite segment choose the disks backwards by continuity. Put $V=\mathbb C\setminus U$, a bounded open set, and $W=f^{-1}(V)\Subset V$. The map $W\to V$ is an unramified covering since the critical value is in $U$. The set
$$
                       X=\{z:f^k(z)\in V\text{ for all }k\ge0\}
$$
is compact inside $V$, since all its iterates are in $W$ and $\overline W\subset V$. The points outside it converge to the cycle or escape.

For $z\in V$ let $r_V(z)$ be the supremum of $|g'(0)|$ over holomorphic maps $g$ of the unit disk to $V$ with $g(0)=z$. This is bounded above by a constant $C$ by Cauchy's estimate, and bounded below on $X$ by the distance to the complement. Define $r_W$ similarly. For $z\in W$,
$$
    |f'(z)|r_W(z)=r_V(f(z)),\qquad
               r_W(z)\le r_V(z)-\alpha
                            \le (1-\alpha/C)r_V(z),
$$
where $\alpha$ is half the distance from $\overline W$ to the complement of $V$. The equality uses disk lifting. For the inequality add a linear term of modulus $\alpha$ to a map into $W$ with phase aligned with its derivative. It stays in $V$. Hence $|(f^k)'|$ grows at least geometrically on $X$, so $X$ has empty interior by Cauchy's estimate.

Take a fixed $r>0$ so the disks of radius $2r$ about points of $X$ lie in $V$. Every radius-$r$ disk centered on $X$ contains a proportion bounded below of points off $X$, by compactness, empty interior and continuity of the area of intersection under translation. For $z\in X$ pull back the disk of radius $2r$ centered on $f^k(z)$ by the inverse branch of $f^k$ taking its center to $z$. The branch exists by repeated disk lifting. By the [Koebe distortion theorem, Theorem 4.3](https://nesharim.net.technion.ac.il/files/2021/07/MSc.pdf#page=10), on the radius-$r$ disk its derivative has modulus comparable to $1/|(f^k)'(z)|$. The image of this smaller disk lies in a disk centered at $z$ of radius $C' r/|(f^k)'(z)|$ and contains area off $X$ at least a fixed fraction of the latter disk. Indeed inverse images of points outside $X$ cannot belong to $X$. These radii tend to zero. Thus $X$ has no density points and has area zero. The argument is unnecessary if $X$ is empty.

## 3. The first time the orbit reaches a large radius

Let $\tau$ be the first $j$ with $|Y_j|\ge16$. For any integer times $m=m_n\to\infty$ and $\eta=\eta_n\to0$ with $m\eta\to\lambda<\infty$ we have, at our fixed $c\in H$,
$$
                      \Pr(\tau>m)\longrightarrow e^{-\lambda h(c)}.  \tag{6}
$$
This is immediate at $c=0$. For other $c$, choose the disks in §2 inside $|z|<3$ and fix a small $\delta$ with all the stability properties there. Call step $j$ a jump if $|\eta Z_j|>\delta$. Its probability is $\eta/\sqrt{\eta^2+\delta^2}$. Conditional on this event, the variable $v=\eta Z_j$ tends in total variation to the probability
$$
                   \frac{\delta\,\mathbf1_{|v|>\delta}}{2|v|^3}dm(v). \tag{7}
$$
Indeed the densities converge by domination on that region. Conditional on an ordinary step, $v$ tends to zero in probability, and its modulus is at most $\delta$.

The jump count in the first $m$ steps tends to a Poisson variable of mean $\lambda/\delta$ by the binomial formula. Given a fixed count $k$, the ordered times are uniform among increasing $k$-tuples in $\{0,\dots,m-1\}$. With probability tending to one the initial, intervening and final gaps all exceed $\sqrt m$. Their jump times modulo $p$ tend jointly to independent uniform residues. For example, sample $k$ independent uniform indices, then order them. The chance of any two falling in the same length-$p$ block, or an index in a leftover block, is $O_{k,p}(1/m)$. On the complement ordering by blocks leaves independent uniform within-block residues. Conditioning the original indices to be distinct makes a vanishing difference.

After a long gap of ordinary steps started at any point in the attracting basin, the location just before the next jump is asymptotically the corresponding point on the cycle. Here and below one needs this claim for converging initial points and for gaps tending to infinity. First follow a finite segment into the interior of a cycle disk, which is stable under sufficiently small errors. Thereafter *every* ordinary step keeps the correct disk label. For convergence to the cycle point itself take the last $b$ turns. The effect of the initial position is bounded by the disk diameter times the $b$th power of the common contraction factor. With $b$ fixed the errors in these final turns tend to zero in probability. Then let $b$ tend to infinity. Before reaching the disks a deterministic orbit in the basin stays in $K_c\subset\{|z|\le2\}$, so the initial finite segment avoids radius 16 with probability tending to one. If the starting point instead escapes, it reaches modulus strictly greater than 16 in finitely many deterministic steps, so the perturbed segment also hits the threshold with probability tending to one.

It follows that, conditional on $k$, the survival test tends to this finite experiment. At each jump choose a uniform phase $z$ on the cycle and use an independent $v$ of law (7). Kill the experiment if
$$
                            f_c(z)+v z^2\notin K_c .
$$
Otherwise continue. To justify the independence, after a surviving jump the phase offset of the returning orbit is determined by its landing point and the previous jump time modulo $p$. The next jump time modulo $p$ is independently uniform in the limit. The landing point has a density when $z\ne0$, so by §2 it almost surely belongs to the open attracting basin or the open escaping basin. When $z=0$ it equals the next cycle point and is in the attracting basin.

More explicitly couple the finite residues and jump sizes to the limiting ones, using the total variation convergence. For fixed limiting data off the exceptional landing sets one argues by induction over the finitely many gaps, taking any times with the prescribed residues and minimum gap tending to infinity. The deterministic return disk and its entry time are locally stable at each surviving landing by continuity and strict inclusion. The preceding long-gap argument then gives convergence in probability, uniformly for those times. The final gap suffices even to decide an escaping last landing. Integrating the conditional probabilities is justified by bounded convergence.

At a phase $z\ne0$ the change $w=f_c(z)+v z^2$ shows that the conditional killing probability is exactly
$$
                   \frac{\delta |z|^2}{2}
                          \int_{\mathbb C\setminus K_c}|w-f_c(z)|^{-3}dm(w).
$$
All $|v|\le\delta$ were safe by the disk condition. The same formula gives zero at $z=0$. The average killing probability is therefore $\delta h(c)$, and the limiting survival probability at fixed $k$ is $(1-\delta h(c))^k$. Averaging over the tight jump count yields (6).

For $c\ne0$ the rate is strictly positive since at least one cycle point is nonzero. If $m\eta\to\infty$, apply (6) at $\lfloor A/\eta\rfloor\le m$ for fixed $A>0$ and then let $A\to\infty$. The survival probability tends to zero in this case.

## 4. The terminal observable

Take $L_n=\sqrt{N_n}$,
$$
      m_-=\lfloor N_n-L_n\rfloor,\qquad
                     m_+=\min(n,\lceil N_n+L_n\rceil).
$$
Both are asymptotic to $N_n$, so (6) gives the same survival limit at both times.

If $\tau\le m_-$, except with probability $O(\eta)$ the escape estimate (5) applies with $L=2$, since $|c|\le2$. Thus
$$
     \log(q_n |Y_n|^2)
          \ge 1-2^{b_n}+2(\log 2)\,2^{b_n+L_n}\longrightarrow+\infty .
$$
If $\tau>m_+$ and $m_+=n$, the terminal modulus is bounded by 16. Otherwise put $k=n-m_+\le b_n-L_n$. Iterating the elementary upper estimate for the modulus gives
$$
 2^{-k}\log^+ |Y_n|
    \le \log 16+\sum_{i=0}^{k-1}2^{-i-1}
                           \log(3+|T_{m_++i}|).
$$
The right side has uniformly bounded expectation since the Cauchy law has a finite logarithmic moment. These future multipliers are independent of survival up to $m_+$. Hence $\log^+|Y_n|/2^{b_n}$ goes to zero in probability on this event, and $q_n|Y_n|^2\to0$ there. Squeezing between the two survival probabilities proves the pointwise assertion. Apply bounded convergence on the radius-eight disk, using exceptional nullity, and §1 outside to prove (2).

## 5. Calibration near the origin

For $c\in H$ and $z$ on its attracting cycle, every point with $|w-f_c(z)|>4$ lies outside $K_c$, since $K_c$ lies in the disk of radius two. The corresponding radial integral in (1), including its factor $1/2$, is $1/4$. Also $|c|^2\le2|f_c(z)|^2+8|z|^2$. Averaging gives
$$
                          h(c)\ge |c|^2/40 .                         \tag{8}
$$
Near zero the attracting fixed point is $z=c+O(c^2)$, and
$$
       \{|w|\le 1-2|c|\}\subset K_c\subset\{|w|\le1+2|c|\}.
$$
Use forward invariance of the smaller disk and escape outside the larger one. Thus the radial integral centered at $z$ in (1), again including $1/2$, is $1+O(|c|)$. It follows that
$$
                    h(c)=|c|^2(1+O(|c|)).
$$
Substituting $c=u/\sqrt\lambda$ in (2) and dominating by $e^{-|u|^2/40}$ proves (3). Strict decrease follows from positivity off zero. These estimates also give an explicit calibration of the leading mass that is independent of the total area.

## 6. A uniform gap for every other period

There is a stronger lower bound on (1). For $v$ in the attracting cycle define
$$
                J_c(v)=\tfrac12\int_{\mathbb C\setminus K_c}
                                         |w-v|^{-3}\,dm(w).
$$
Then
$$
                         J_c(v)\ \ge\ 1+\tfrac34 |v|^2 .             \tag{9}
$$
To see this, write $\psi_c(\zeta)=\zeta+O(1/\zeta)$ for the inverse exterior coordinate of the dynamical filled Julia set. The needed facts also follow directly. A germ at infinity satisfying $f_c(\psi_c(\zeta))=\psi_c(\zeta^2)$ comes by inverting the escape coordinate there, obtained as the limit of $(f_c^k)^{1/2^k}$ normalized by its leading term. On a sufficiently large exterior disk the logarithmic corrections are given by the normally convergent sum of $2^{-k-1}\log(1+c/(f_c^k)^2)$. Successive square roots of $\psi_c(\zeta^2)-c$ continue the germ to $|\zeta|>1$. The radicand has no zero since $c\in K_c$ and all the constructed images escape. Winding at infinity is two, so the root is single-valued. At each step the map is odd, and injectivity follows by squaring, since two possible preimages differing by sign have opposite nonzero images. Every escaping point belongs to the image by following its orbit to the initial exterior and pulling back both roots at each step.

The odd disk map
$$
       U_{c,v}(r)=(\psi_c(1/r^2)-v)^{-1/2}
             =r+\tfrac12 v r^3+\tfrac18(3v^2+2c)r^5+O(r^7)
$$
is well defined and univalent by the same sign argument. Its image, aside from zero, consists of all $u$ with $v+u^{-2}$ escaping. Its normalized area is $J_c(v)$ since the inverse substitution has two branches, each of squared derivative modulus $|w-v|^{-3}/4$. The area series for the disk map proves (9) and gives the extra lower term $5|3v^2+2c|^2/64$.

If $p>1$, index cycle points $z_i$ cyclically and write brackets for their mean. Then
$$
     \prod_i |z_{i+1}+z_i|
        =\prod_i\frac{|z_{i+2}-z_{i+1}|}{|z_{i+1}-z_i|}=1.
$$
Hence $\langle |z_{i+1}+z_i|^2\rangle\ge1$ by the arithmetic and geometric mean inequality. Let $A=\langle |z_i|^2\rangle$, so $A\ge1/4$ and
$$
       \Re\langle z_i\bar z_{i+1}\rangle\ge1/2-A,\qquad
       \langle |z_{i+1}-z_i|^2\rangle\le4A-1.
$$
Consequently $\Re\langle z_i\bar z_{i+2}\rangle\ge A-2(4A-1)=2-7A$. Also $|c|\le\sqrt A+A$ by averaging $z_{i+1}-z_i^2=c$.

The three area terms at $v=z_{i+1}$ give
$$
 \begin{aligned}
  h(c)&\ge A+\tfrac34\langle |z_i|^2 |z_{i+1}|^2\rangle
                +\tfrac5{64}\langle |z_i|^2 |3z_{i+2}-c|^2\rangle\\
      &\ge A+\tfrac34(1/2-A)_+^2
                +\tfrac5{64}(6-22 A-A^{3/2})_+^2.
 \end{aligned}
$$
For the last term use $\Re\langle z_i\overline{(3z_{i+2}-c)}\rangle\ge3(2-7A)-A-A^{3/2}$ and Cauchy–Schwarz. For $A\ge51/200$ the first two terms together are increasing and already exceed $3/10$. Below that cutoff they are at least $19/64$ and the last positive part exceeds $1/4$, since $(51/200)^{3/2}<7/50$. Hence
$$
                  \boxed{h(c)>3/10\quad\text{for every }p>1.}       \tag{10}
$$
In particular if $S_1$ is the part of (2) from the main cardioid, then
$$
        0<S(\lambda)-S_1(\lambda)
                \le (a-3/8)e^{-3\lambda/10}\quad(0\le\lambda<\infty).
                                                                        \tag{11}
$$
Here $m(H_1)=3/8$ by $c=z-z^2$, $|z|<1/2$, and the period-two disk has positive area. Thus even all coefficients of an asymptotic expansion in inverse powers at infinity leave the other components invisible.

## 7. All inverse powers are rational and computable from the fixed point

In fact
$$
 S(\lambda)\sim \sum_{l\ge0}\frac{C_l}{\lambda^{l+1}},
         \qquad C_0=1,\quad C_1=4/3,\quad C_l\in\mathbb Q.            \tag{12}
$$
Here is a finite arithmetic procedure for every coefficient, including the infinite area series needed for (1).

### Holomorphy near the center

Put $A_c(t)=t\psi_c(1/t)$, so
$$
            A_c(t)^2=A_c(t^2)-ct^2,\qquad A_c(0)=1.
$$
For $|c|\le\rho-\rho^2$, $0<\rho<1/2$, the map
$A\mapsto\sqrt{A(t^2)-ct^2}$ is a contraction on the ball $\|A-1\|_\infty\le\rho$ in bounded holomorphic functions on the disk, with the root near one. Indeed the radicand is within $2\rho-\rho^2$ of one and the root derivative is bounded by $1/(2(1-\rho))$. The image stays inside the ball by the power series of the square root. Starting at one gives a holomorphic function of $c$ in the interior, necessarily the same germ.

With $z$ the attracting fixed point put
$$
       U(z,r)=U_{z-z^2,z}(r)
                 =r\big(A_{z-z^2}(r^2)-z r^2\big)^{-1/2}.
$$
For small $|z|$ this is uniformly bounded on the disk in $r$ and univalent there. Hence the vector of coefficients
$$
              \left(\sqrt{2j+1}\,[r^{2j+1}]U(z,r)\right)_{j\ge0}
$$
is bounded in $\ell^2$ by the area formula. It is holomorphic as a vector, for example by expanding the finite projections on a smaller $z$-disk and using the uniform Cauchy coefficient bounds. Its squared norm $J_{z-z^2}(z)$ is real analytic there.

Write
$$
       r^{-1}U(z,r)=\sum_{k\ge0} z^k B_k(r^2),\qquad
       J_{z-z^2}(z)=\sum_{k,l\ge0} J_{kl} z^k\bar z^l,
       \qquad
       J_{kl}=\sum_{j\ge0}(2j+1)[t^j]B_k(t)\,[t^j]B_l(t).            \tag{13}
$$
All coefficient series in $t$ here are real, and the sums in (13) converge absolutely by Cauchy–Schwarz. We have $B_0=1$ and $B_k(0)=0$ for $k>0$, so the only nonconstant terms of $J$ are mixed.

### Finite evaluation of (13)

Write $A_c=1+\sum_{i\ge1} c^i a_i$. Then
$$
        2a_i(t)=a_i(t^2)-\mathbf1_{i=1}t^2
                           -\sum_{j=1}^{i-1}a_j(t)a_{i-j}(t).        \tag{14}
$$
Every $a_i(0)=0$. For fixed $m$ take the finite list of functions
$$
            t^p\prod_{i=1}^m a_i(t)^{e_i},
                 \qquad 0\le p\le 2m,\quad \sum i e_i\le m.
$$
Their rational span contains every $B_k$ for $k\le m$ by binomial expansion. It is closed under each of the two maps sending a series $(b_j)$ to $(b_{2j+e})$ for $e=0,1$. Indeed (14) recursively expresses $a_i(t)$ in terms of $t^2$ and the $a_j(t^2)$ by a polynomial of weighted degree at most $i$, assigning weight one to $t^2$ and weight $j$ to $a_j(t^2)$. After substitution the reduced power of $t$ is at most $\lfloor p/2\rfloor+m\le2m$, and the weight bound on the list of $a_i$ is unchanged.

Let $v_j$ be the vector of coefficients of $t^j$ in that list. The rule just given supplies rational matrices with $v_{2j+e}=M_e v_j$. The initial $v_0$ is rational. On the doubled vector
$$
             u_j=(v_j\otimes v_j,\ j\,v_j\otimes v_j)
$$
there are again rational matrices $N_e$ such that $u_{2j+e}=N_e u_j$, by applying $M_e\otimes M_e$ to the first block and to twice the second block plus $e$ times the first. Choose a rational row $L$ so $L u_j$ is the summand in (13). Then the sum over $2^b\le j<2^{b+1}$ is $L(N_0+N_1)^b u_1$. Thus
$$
          J_{kl}=L u_0+
             \lim_{x\uparrow1} L(I-x(N_0+N_1))^{-1}u_1.             \tag{15}
$$
This equality is interpreted after cancelling removable poles of the scalar rational function. Indeed its power series converges absolutely on the closed unit disk, since the coefficients are block sums of an absolutely convergent series. Multiplying by the polynomial denominator proves agreement wherever the denominator is nonzero. The finite value at one is therefore rational and determined by finite operations. No convergence of the whole matrix series at one is required.

### Exact coefficient formula

For small $x>0$ the distribution function $F(x)=m\{c\in H:h(c)\le x\}$ receives contributions only near zero by (8). Write $J(z)=J_{z-z^2}(z)$. Then
$$
 \boxed{\displaystyle
        C_l=l!\,[z^l\bar z^l]\,
                      |1-2z|^2 J(z)^{-l-1}.}                        \tag{16}
$$
To prove this, put $z=r e^{i\theta}$ and $y=\sqrt x=r\sqrt{J(z)}$. In each direction this has a real analytic inverse in $y$ near zero, with a uniform radius by the analytic expansion of $J$ and compactness. Integrate $2r|1-2r e^{i\theta}|^2$ up to that inverse, then take the angular mean. By ordinary Lagrange inversion, the coefficient of $y^k$ for $k\ge2$ before angular averaging is
$$
        \frac2k [r^{k-2}]\,|1-2r e^{i\theta}|^2 J(r e^{i\theta})^{-k/2}.
$$
The mean kills odd $k$, and at $k=2l+2$ gives precisely the coefficient in (16) divided by $(l+1)!$. Thus $F$ is analytic at zero from the right, and integrating its derivative against $e^{-\lambda x}$ gives (12) to all orders. Indeed Taylor remainders on a small positive interval have integrals bounded by the next inverse power, and the remaining area contributes exponentially little.

For instance (14) gives $a_1(t)=-\sum_{j\ge0}2^{-j-1}t^{2^{j+1}}$, hence
$$
      B_1(t)=\tfrac12 t+\sum_{j\ge0}2^{-j-2}t^{2^{j+1}},\qquad
      J_{11}=\tfrac34+\sum_{j\ge0}\frac{2^{j+2}+1}{2^{2j+4}}=\tfrac43 .
$$
Thus $C_1=4-2J_{11}=4/3$. In particular the calibration in (3) has a nonzero next correction.

### A shorter arithmetic rule for the checks

One can avoid large tensor matrices. For two monomials $F=t^p\prod a_i$, $G=t^q\prod a_j$ from the list compute both
$$
                L_b(F,G)=\sum_{m\ge0}m^b F_m G_m,\qquad b=0,1
$$
with $0^0=1$. All such sums are absolutely convergent. Indeed $A_c$ has bounded Dirichlet integral locally uniformly for small $c$ by the exterior area theorem applied to $\psi_c$. Its coefficient of $t^j$ for $j\ge2$ uses exterior index $j-1$ and $j\le2(j-1)$. Thus each $a_i$ is bounded and has finite Dirichlet integral by Cauchy estimates in $c$. The same holds for products by the product rule.

If either product is empty, use a single coefficient extraction. Otherwise $F,G$ have fixed parity in $t$ by (14), so distinct parities give zero. For common parity $e$ write $F(t)=t^e F_*(t^2)$ and similarly for $G$. The expansion in (14) yields
$$
   L_0(F,G)=L_0(F_*,G_*),\qquad
   L_1(F,G)=2L_1(F_*,G_*)+eL_0(F,G).
$$
In each product on the right the total index weight either decreases, stays fixed and the number of factors increases, or both data stay fixed and the sum of the powers $p+q$ decreases. The only exception is the original pair when $p=q=0$. With $b$ factors in the two products together, its coefficient in the expansion of $(F_*,G_*)$ is $2^{-b}$, at most $1/4$. Move these terms to the left to solve both equations. This proves termination of the sparse recursion used by the [exact checks](check_phase_law.py).

### An independent check through the third term

Put $D(t)=A_{z-z^2}(t)-zt$, so that
$$
       D(t^2)=D(t)(D(t)+2zt),\qquad
                 D(t)=1-zX(t)+z^2 D_2(t)+O(z^3).
$$
This is the dynamical equation translated to the fixed point. Direct comparison gives
$$
    X(t)=\sum_{j\ge0}2^{-j}t^{2^j},\qquad
    D_2(t)=\tfrac12 D_2(t^2)+\tfrac12 t^2-\tfrac18 X(t^2)^2.
$$
Now $B_1=X/2$, $B_2=3X^2/8-D_2/2$. Iterating the last equation and collecting exponents gives
$$
 \begin{aligned}
   [t^{2^k}] B_2&=2^{-2k-1}                    &&(k\ge1),\\
   [t^{2^k+2^j}] B_2&=2^{-k-j-2}(1+2^{k+1})   &&(0\le k<j),
 \end{aligned}
$$
with all other coefficients zero. Indeed $B_2$ has the correction
$\sum_{l\ge1}2^{-l-3}\big(X(t^{2^l})^2-4t^{2^l}\big)$ to $3X^2/8$. At a sum of two distinct powers the squared terms contribute through $l=k$. At a single power they contribute through $l=k-1$ and the single monomial contributes at $l=k$.

Summing geometric series gives $J_{12}=17/84$ and $J_{22}=3439/1260$. For the latter the two subsums are
$$
      \frac14\sum_{k\ge1}(2^{k+1}+1)16^{-k},\qquad
      \frac1{16}\sum_{k\ge0}
       (1+2^{k+1})^2\,16^{-k}
               \left(\frac{1+2^{k+1}}3+2^{k+1}\right),
$$
where the sum over $j-k>0$ has already been performed. Thus
$$
    C_2=2(-3J_{22}+6J_{11}^2+12J_{12}-12J_{11})=-1553/70.
$$
These computations give two ways to evaluate the first mixed terms. Neither uses statistics of the higher-period components.
