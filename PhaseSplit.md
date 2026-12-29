# A dyadic Hankel test on the actual Mandelbrot row

Informal argument, December 29, 2026. Use the inverse parameter map
$$
        \Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n},\qquad
           b_0=-1/2,\quad b_n\in\mathbb R,\quad |w|>1.
$$
The normalized area problem is to evaluate $1-\sum_{n\ge1}n b_n^2$. Consider on $\ell^2$ the vector $z$, diagonal $H$ and Hankel matrix with weights
$$
      z_n=(n+1)b_n/\sqrt n,\qquad H_n=\left(\frac{n}{n+1}\right)^2,
      \qquad K_a(n,m)=\frac{\sqrt{nm}}{n+m}a_{n+m}.
$$
Thus $\langle z,H z\rangle=\sum n b_n^2$. A promising test asks if a combination of the [exactly summable bilinear forms on dyadic chains](DyadicSquares.md#5-mixed-faber-rows) can act like $H$ on **this one vector** up to explicit smooth terms. For this to work by a bounded operator, with the weight constant on each chain, it is necessary to solve
$$
             K_a z=H z+e,\qquad a_{2l}=a_l.                         \tag{1}
$$
The value $a_1$ can always be set to $a_2$. Coefficients can be complex.

**Claim.** Equation (1) is impossible if $K_a$ is bounded and the trace $\sum e_n w^n/\sqrt n$ is $C^1$ on the circle. In fact it suffices that it be differentiable at the three angles chosen below, in the sense of a linear expansion with $o(|x|)$ error almost everywhere. In particular the claim applies to every error with finite support. Section 7 treats finite mixtures of rows and a weaker regularity condition on a whole arc.

The proof uses a difference between two local rescalings of $\Psi$. It would not apply to a disk or finite Laurent polynomial. It excludes a bounded linear rule recovering the indicated row. It does not preclude a single equality of scalar pairings or a different evaluation of the area.

## 1. The symbol

Let $D=w\partial_w$ on Laurent series. Define
$$
 A(w)=\sum_{n\ge1}\frac{a_n}{n}w^n,\quad
 B(w)=\sum_{n\ge1} b_n w^n,\quad
 J(w)=D\Psi(w).
$$
The first two are disk functions. With Fourier frequencies $e^{inx}$, (1) is exactly
$$
    P_+\big(A(\Psi-b_0-J)\big)
             = B-(1+D)^{-1}B+\sum_{n\ge1} e_n w^n/\sqrt n            \tag{2}
$$
on the circle, where $P_+$ keeps strictly positive frequencies. Indeed $\Psi-b_0-J=\sum_{m\ge1}(m+1)b_m w^{-m}$ has order $H^{-1/2}$ by the area theorem. The symbol $A$ belongs to every $C^\alpha$, $0<\alpha<1$, as proved just below. Thus multiplication is defined by duality with $H^{1/2}$, since $C^\alpha$ multiplies the latter for $\alpha>1/2$ by the fractional difference norm. The coefficient pairing gives $(K_a z)_n/\sqrt n$.

More generally we will also treat the equation
$$
      P_+(A J)=B+E,\qquad E\in C^2,                                \tag{3}
$$
which has no smooth correction in its input. This asks if the angular first variation can reproduce the reversed Laurent coefficients up to smooth terms.

Boundedness of $K_a$ gives bounded $a_n$ by using a nearly central entry. Testing bilinearly on $(\sqrt n\,w^n)$ twice gives
$$
  |(D^3-D)A(w)|\le 6\|K_a\|\frac{|w|^2}{(1-|w|^2)^2}.
$$
Indeed $\sum_{m=1}^{n-1}m(n-m)/n=(n^2-1)/6$. Since $DA=O((1-|w|)^{-1})$ already, radial integration gives $D^2A=O((1-|w|)^{-1})$, then $DA=O(\log(2/(1-|w|)))$. Integrating to the circle gives the asserted regularity.

Put $N=2^j$ and form the real-line traces
$$
 U_{\eta,j}(x)=N\big(A(\eta e^{ix/N})-A(\eta)\big)
                         -ix\,DA(\eta e^{-1/N})
             \qquad(|\eta|=1).
$$
They are precompact locally in $C^\alpha$ for every $\alpha<1$, with uniform growth $O((1+|x|)\log(2+|x|))$. In detail, inside the upper half-plane the second derivative is bounded by $C/y$ at imaginary height $y\le N$, and by $C e^{-y/N}/N$ above. Their first derivatives vanish at $i$. Travel first vertically to height $1+|x|$ and then horizontally, before descending to $x+iy$ below that height. This bounds their derivative there by $C(1+\log(2+|x|)+\log^+(1/y))$. Integrate at height equal to the separation and then vertically for the modulus of continuity, using also $U_{\eta,j}(0)=0$. In particular the local Hölder norms on unit intervals grow at most polynomially. Any subsequential limit has Fourier support in $[0,\infty)$ by tempered convergence.

The dyadic constraint is the exact relation $A(w)+A(-w)=A(w^2)$. It gives
$$
           U_{\eta,j}+U_{-\eta,j}=2U_{\eta^2,j-1}.                  \tag{4}
$$

## 2. Three angles

Write $\xi_k=\exp(2\pi i/2^k)$ for $k\ge2$. At a primitive dyadic angle $\eta$ of order $2^k$ let $c_\eta$ be the ray landing point, $\beta_\eta=f_{c_\eta}^k(c_\eta)$ the repelling fixed point reached by the critical value, and
$$
  \lambda_\eta=2\beta_\eta,\qquad \delta_\eta=\log_2|\lambda_\eta|,
        \qquad \omega_\eta=\lambda_\eta/\overline{\lambda_\eta}.
$$
We use the [rational ray theorem](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4) and the fixed-point wake theorem as in [Valuations §2](Valuations.md#2-why-no-progression-is-identically-zero). These dyadic points have one access and are nonreal. The angle zero is the only ray at its fixed point by cyclic order, and pulling back through noncritical orbit points preserves uniqueness. Reflection therefore rules out a real parameter. The escape bound gives $1<|\lambda_\eta|<4$ since $|c_\eta|<2$.

For arbitrarily large $k$ we may take $\xi=\xi_k$ with
$$
 \begin{aligned}
  &0<\delta_\xi<1,\quad0<\delta_{\xi^2}<1,\qquad 1<\delta_{-\xi}<2,\\
  &\omega_\xi,\ \omega_{\xi^2},\ \omega_{-\xi}
                      \ \text{pairwise distinct}.                    \tag{5}
 \end{aligned}
$$
Indeed $\xi_k$ has turn strictly between $1/(2^{k+1}-1)$ and $2/(2^{k+1}-1)$, the characteristic turns at main rotation $1/(k+1)$ by the [floor sum](VelocityPairs.md#3-boundary-samples-at-separated-scales). The [Yoccoz disk](https://arxiv.org/pdf/0710.4406#page=7) puts the logarithm of the other fixed multiplier within $\log(2)/(k+1)$ of $(2\pi i+\log 2)/(k+1)$.
The multipliers sum to two. Thus $\lambda_{\xi_k}\to1$ with strictly negative imaginary part for large $k$, and $c_{\xi_k}\to1/4$. The phases $\omega_{\xi_k}$ approach one without reaching it, so arbitrarily late consecutive phases differ. In contrast $-\xi_k$ has turn in $(1/2,2/3)$ for large $k$, in the half-limb. The same disk with internal turn $1/2$ gives $\Re\lambda_{-\xi_k}>2$. Since the external ray stays in the lower half-plane by injectivity and reflection, $c_{-\xi_k}$ has negative imaginary part. Now $c=\lambda/2-\lambda^2/4$ gives $\Im\lambda_{-\xi_k}>0$. Thus the phase here lies in the upper half-plane, proving (5).

### Local facts used in the proof

For each fixed angle above let $N=2^j$ and
$$
   F_{\eta,j}(x)=\lambda_\eta^j
               \big(\Psi(\eta\exp(ix/N))-c_\eta\big)
                \quad(\Im x<0).
$$
We use the following facts, proved below.

* For all $w$ approaching $\eta$ from outside the disk, $|\Psi(w)-c_\eta|\asymp_\eta |w-\eta|^{\delta_\eta}$.
* $F_{\eta,j}$ tends locally uniformly in the open lower half-plane to a nonconstant univalent function $F_\eta$, with $F_\eta(2x)=\lambda_\eta F_\eta(x)$. The traces converge weakly in local $H^{1/2}$ with polynomial bounds in the size of the interval. The Fourier support of the trace is in $(-\infty,0]$.
* For $\eta=\xi,\xi^2$ with $k$ large, $|1/F_\eta'(x-iy)|\lesssim_{M,\eta}y^{-\gamma}$ on $|x|\le M$, $0<y<1$, with some $\gamma<1/2$.

## 3. What each angle forces

For tempered distributions write $T\equiv_+S$ when the two Fourier transforms agree on the open positive half-line. In particular polynomials are invisible and so is a polynomial times a trace supported at nonpositive frequencies. The trace of $F_\eta$ cannot be polynomial. Otherwise the Fourier evolution in §5 gives a polynomial inside as well, contradicting nonconstancy and the nonreal dilation eigenvalue. Hence $\overline{F_\eta}\not\equiv_+0$.

Fix $\eta$, abbreviate $F_{\eta,j},\lambda_\eta,\omega_\eta$ by $F_j,\lambda,\omega$ and pass to any subsequence on which $\omega^j\to\chi$ and $U_{\eta,j}\to U$. The factors on the left of (2), at $w=\eta e^{ix/N}$, can be replaced by
$$
  A\ \rightsquigarrow\ U_{\eta,j}/N,\qquad
  \Psi-b_0-J=c_\eta-b_0+\lambda^{-j}(F_j+iN F'_j).                  \tag{6}
$$
For the first replacement under $\equiv_+$ the removed affine function multiplies a distribution with nonpositive Fourier support apart from a possible single mode $1/N$. Such a mode and its derivatives vanish on every fixed compact positive frequency test for all large $N$. The identity for $J$ follows by the chain rule in traces, with the same support convention. The products $U_{\eta,j}F'_j$ converge distributionally, including on Schwartz tests. Indeed $F'_j$ converges weakly in local $H^{-1/2}$ and compactly supported tests times $U_{\eta,j}$ converge strongly in $H^{1/2}$ by the local Hölder estimates with exponent above $1/2$. Polynomial bounds on the integer translates give summable tails.

On the right $B(w)=\overline{\Psi(w)}-w^{-1}-b_0$ almost everywhere on the circle by reality. The remainder $(1+D)^{-1}B$ has a linear expansion with $o(|x|)$ remainder at $\eta$ since it is continuous with angular derivative $i(B-(1+D)^{-1}B)$ in distributions and $B$ has a limiting value there by §2.

For $\eta=\xi,\xi^2$, multiply (2) by $\lambda^j$ and pass to the limit to get
$$
           i U F_\eta'\equiv_+\chi\,\overline{F_\eta}.               \tag{7}
$$
Indeed $|\lambda|^j/N\to0$, so the term $c_\eta-b_0$ disappears on the left while on the right the conjugation gives precisely $\omega^j F_j^*$, with star denoting complex conjugation. For $\eta=-\xi$, multiply instead by $N$. Now $N/|\lambda|^j\to0$ and
$$
                  (c_\eta-b_0)U\equiv_+0.                          \tag{8}
$$
Here smooth constant and linear terms in $x$ on the right give zero in positive tests, and the rescaled remainder tends to zero. These uses of local Taylor expansions are valid on Schwartz tests, since outside a fixed small neighborhood in the original angular variable the tests decay faster than any power of $N$ against the periodic $L^2$ traces. By $c_\eta\ne b_0$ and the nonnegative Fourier support and growth of $U$, (8) makes $U$ affine.

For (3), multiply by $\lambda^j$ at **all three** angles. There is no $c_\eta-b_0$ term, and all the smooth terms are killed since $|\lambda|<4$. Thus
$$
           -i U F_\eta'\equiv_+\chi\,\overline{F_\eta}
                        \qquad(\eta=\xi,\xi^2,-\xi).                \tag{9}
$$

## 4. The incompatibility

Here is a short proof for (2) if the error is $C^1$ on the whole circle. Iteration of (4) gives
$$
 U_{\xi_k,j}=2^{-h}U_{\xi_{k+h},j+h}+
      \sum_{r=1}^h2^{-r}U_{-\xi_{k+r},j+r}.
$$
For every fixed $h$ the last sum has only affine subsequential limits by (8). The first term costs $O(2^{-h})$ in any fixed Schwartz test by the uniform estimate in §1. Testing against functions annihilating affines and then letting $h$ tend to infinity shows that every limit at $\xi_k$ is affine. This contradicts (7).

For the three-angle proof, use the following local uniqueness result proved in §5. At either $\eta=\xi,\xi^2$, if a difference $V$ of linear combinations of limits from §1 satisfies
$$
                     V F_\eta'\equiv_+0 ,
$$
then $V$ is affine. Thus (7) or (9) determines the corresponding limit modulo affines once $\chi$ is specified.

Take joint subsequential limits in (4) with $\eta=\xi$, together with the phases at the corresponding levels. Do this simultaneously for (4) at levels $j,j+1,j+2$. For the two angles $\xi,\xi^2$ the limits at the shifted levels, modulo affines, must equal the initial limits multiplied by $\omega_\eta,\omega_\eta^2$, respectively. For (2) the remaining limit at $-\xi$ is affine, so (4) forces the same nonzero class to advance according to two distinct phases. This is impossible by (5) and (7).

For (3), denote the first limits at $\xi,\xi^2,-\xi$ by $U_1,U_2,U_3$, with $\xi^2$ at level $j-1$. For shift $l=0,1,2$ the limit at $-\xi$ must equal
$$
                 2\omega_{\xi^2}^l U_2-\omega_\xi^l U_1
$$
modulo affines. Multiply by $-i F_{-\xi}'$ and restrict to positive frequencies. By (9) this gives $\chi_{-\xi}\omega_{-\xi}^l\overline{F_{-\xi}}$ there. The three distinct phases give an invertible Vandermonde matrix, so that $\overline{F_{-\xi}}\equiv_+0$, a contradiction. No uniqueness assumption at $-\xi$ was used.

## 5. Uniqueness on the lower half-plane

Let $F=F_\eta$ have the properties in §2 for one of the two angles near the cusp, and use $f$ for its trace. Suppose $V$ has the properties of a limit in §1 and $G=Vf'$ is supported in nonpositive frequencies. Take a Schwartz function $\phi$ with Fourier transform $e^s$ for $s\le0$, extended smoothly to vanish for $s\ge1$, in the convention $\widehat\phi(s)=\int e^{-isx}\phi(x)\,dx$. Put $\phi_y(x)=y^{-1}\phi(x/y)$ and
$$
     Q(x-iy)=\frac{(\phi_y*G)(x)}{F'(x-iy)},\qquad y>0.
$$
The numerator is holomorphic by the Fourier differential equation and the support assumption. The denominator is nonzero by univalence. Both $Q$ and its numerator have at most polynomial growth in $|x|+y+1/y$. For the numerator this follows by the Schwartz bounds and temperedness. For the reciprocal derivative use the Koebe distortion theorem after mapping the half-plane to the disk centered at $-i$. Also $F'(x-iy)=\phi_y*f'(x)$, since $F$ has polynomial growth, has the given trace, and satisfies the same Fourier equation (test first on compact frequency intervals).

### Commuting the multiplication through the kernel

On every compact interval $I$ we have, for $1/2<\alpha<1$,
$$
       \| \phi_y*(Vf')-V(\phi_y*f')\|_{L^2(I)}
                         \lesssim_{I,\alpha} y^{\alpha-1/2}
                        \quad(0<y<1).                              \tag{10}
$$
Here and below we can localize $V,f$ by smooth cutoffs equal to one on a neighborhood of $I$. The contribution away from that neighborhood decays faster than every fixed power of $y$ by temperedness and the kernel bounds.

Use a smooth partition of unity by integer translates in $(u-x)/y$ with the $j$th piece supported in $I_{x,j}=x+y(j+(-2,2))$ and away from the endpoints. Scale this interval to $(-2,2)$. The localized test kernel times $V(u)-V(x)$ then has $C^\alpha$ norm $O_L(y^{\alpha-1}(1+|j|)^{-L})$ for any $L$, by the rapid decay and Hölder continuity. This bounds its $H^{1/2}$ norm after zero extension. Subtract the interval mean from $f$ before differentiating. By fractional Poincaré on the fixed interval and the derivative pairing, the absolute value of this piece is at most
$$
        C_L y^{\alpha-1}(1+|j|)^{-L}[f]_{\dot H^{1/2}(I_{x,j})}.
$$
The seminorm is unchanged by this rescaling. Equivalently use the bounded extension by reflection and cutoff for functions on the fixed interval. The squared seminorm integrates in $x$ to at most $4y[f]_{\dot H^{1/2}(\mathbb R)}^2$, by the double difference integral and Fubini. Summing the $L^2$ bounds proves (10).

Choose $\alpha>\gamma+1/2$. Dividing (10) by the derivative as in §2 shows $Q(\cdot-iy)\to V$ locally in $L^2$.

Every holomorphic function of polynomial growth in $|x|+y+1/y$ on the lower half-plane has a tempered trace with nonpositive frequency support. In fact for $Q$ as above pair $Q(\cdot-iy)$ with a Schwartz test. Any fixed number $k$ of $y$ derivatives can be moved onto this test by holomorphy and integration by parts. The bound near zero for the differentiated pairing is $O(y^{-M})$ with the same $M$ for every $k$. Taylor expansion from height one with integral remainder for $k>M$ gives a limit by domination by a constant times $s^{k-1-M}$ under the integral. The bounds use only Schwartz seminorms. On compact frequency tests the transform at height $y$ is $e^{y s}$ times the transform of the trace by the Fourier equation. Testing it against $e^{-ys}$ times a test supported inside $(0,\infty)$ and sending $y\to\infty$ proves the support assertion.

Consequently $V$, which is the trace of $Q$ by the local calculation, is supported in both frequency half-lines. It is polynomial by the structure of point-supported distributions, hence affine by its growth. This proves uniqueness.

## 6. The local facts

Write $b=c_\eta$, $\lambda=2\beta$, $\delta=\log_2|\lambda|$ for a fixed primitive dyadic angle of order $2^k$, $k\ge2$. Use $P_l(c)=f_c^l(c)$ and let $Z_c$ denote the dynamical inverse Böttcher map at log heights greater than $G(c)/2$, where $G$ is the Green function of $M$.

The inputs on rays are [Schleicher, Rational parameter rays of the Mandelbrot set, Theorem 1.1 and §4](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4), [Milnor, orbit portraits, following Hypothesis 2.2 and Lemma 2.3](https://arxiv.org/pdf/math/9905169#page=8) and [the sector lemma 2.11](https://arxiv.org/pdf/math/9905169#page=14). In particular $b$ is strictly preperiodic, the dynamical ray at $\eta$ lands at $b$, its eventual fixed point is the landing of the ray of turn zero, and the exact preperiod of $b$ is $k$. The last assertion follows since every access to a repelling periodic cycle is periodic. The access at that fixed point is unique since doubling preserves cyclic order on its finite set of accesses, fixes turn zero, and has no other fixed angle. We use continuity of $Z_b$ on the closed exterior from [Tan Lei and Yin Yongcheng, Theorem A](https://math.univ-angers.fr/~tanlei/papers/tymsri.pdf#page=1) and the boundary extension theorem for a locally connected boundary. This is a result at the single postcritically finite **dynamical** parameter $b$.

For clarity, every periodic orbit here is repelling. For the eventual cycle use the Misiurewicz landing theorem. For all others set $\mathcal P=\{P_l(b):l\ge0\}$ and $X=\mathbb C\setminus\mathcal P$. The restriction $f_b:f_b^{-1}(X)\to X$ is an unbranched covering, and $f_b^{-1}(X)\subsetneq X$ since it also omits zero. The strict Schwarz lemma in the hyperbolic metrics gives strict expansion for $f_b$ in the $X$ metric wherever both sides are defined. The other cycles avoid $\mathcal P$, as required. Also $|\beta|\le2$ since $b\in M$. Equality implies $b=-2$ by $|b|=|\beta-\beta^2|\le2$, impossible here by the preperiod. Thus $1<|\lambda|<4$.

Continue the repelling fixed point as $\beta(c)$ with multiplier $\lambda(c)$ and take a normalized Koenigs coordinate $\chi_c$ centered there, $\chi_c'(\beta(c))=1$. Use a ball common to nearby $c$, with joint holomorphic dependence by the usual convergent linearization of a uniformly contracting local inverse. The parameter mark has the form
$$
                \chi_c(P_k(c))=(c-b)A_*(c),\qquad A_*(b)\ne0.             \tag{11}
$$
One elementary proof of simplicity uses the fixed-point coordinate $u=(z-\beta(c))/\beta(c)$. The iterate of zero starts at $u_0=-1$, obeys $u_{l+1}=\beta(c)u_l(2+u_l)$, and has $u_k=-2$ at $b$ by exact preperiod. As a polynomial in $\beta$, $2+u_k$ has degree $2^k-1$, constant term 2, and reduces modulo two to $\beta^{2^k-1}$. It is Eisenstein and hence separable. The change of parameter $c=\beta-\beta^2$ has nonzero derivative, so $u_{k+1}$ has a simple zero and (11) follows.

### Uniformly small dynamical sectors around turn zero

We prove that for every neighborhood $V$ of $\beta$ there are $\eta_0>0$ and a parameter neighborhood $U$ of $b$ with
$$
      c\in U,\qquad |s|<\eta_0,\qquad \Re s>G(c)/2
                      \quad\Longrightarrow\quad Z_c(e^s)\in V.   \tag{12}
$$
The point of (12) is that the admissible heights need have no lower bound relative to the angle.

At $b$ take the other fixed point $\alpha$. It has at least two accesses, since a single access would be fixed by doubling and turn zero already lands at $\beta$. Use the sectors between consecutive rays landing at $\alpha$. By Milnor's Lemma 2.11 the sector containing the critical point has width greater than $1/2$, all others map to sectors of double the width, and the smallest sector contains the critical value $b$. The sector containing **turn zero** must be the long sector, since otherwise its image is a sector containing turn zero and of twice the width, impossible. Hence it misses the critical value even in its closure. In particular there is an angular interval $(a_-,a_+)$ with $a_-<0<a_+$, $a_+-a_-<1$, bounded by two rays landing at $\alpha$, whose sector contains the zero ray but misses $b$. This works in every limb.

At any positive height $T$, close the two rays to a Jordan curve by the equipotential arc over this interval. The bounded side containing the low part of the zero ray misses $b$ in its closure. Pull it back under $f_b$ by the inverse branch fixing $\beta$, which exists on a neighborhood of its closure since the closed Jordan domain avoids the only critical value. The two lifted rays again land together and their turns are $a_\pm/2$, as is seen on the lifted equipotential arc through the zero ray. This new sector also misses $b$ in its closure. Indeed its angular interval lies in the old one, its rays and arc are in the old sector, and the common landing is a preimage of $\alpha$, hence distinct from $b$. Equivalently the ray angle at $b$ is outside the old interval and its endpoints, and leaves no possibility for $b$ in the new closed sector. Repeat. We obtain ray pairs at turns $2^{-l}a_\pm$ landing at preimages of $\alpha$ and height $T/2^l$. Their closures shrink to $\beta$ by continuity of $Z_b$ at 1, since each bounding curve shrinks there and its interior is contained in its convex hull. Each domain contains $\beta$ in its interior, since the zero ray lands there and the boundary avoids it.

Fix a sufficiently deep one of these finitely specified pairs. It persists for $c$ close to $b$, with bounding arc at its same fixed height $T_*>0$. In detail, each periodic ray at $\alpha$ has a compact segment of small positive heights from $r/2^q$ to $r$ in the linearizing neighborhood, where $q$ is its ray period. This segment varies holomorphically for nearby $c$, since its heights are fixed above the critical level. Its endpoints still match under the inverse branch of $f_c^q$ fixing $\alpha(c)$ by uniqueness. Pull back repeatedly with that contracting inverse to get a continuous family of arcs down to height zero, all with common landing $\alpha(c)$. The two preperiodic rays are finite regular pullbacks of these tails, continuing on the same inverse germs because their limiting common endpoint maps to $\alpha$, and the orbit of the unique critical point reaches $\beta$ instead. On a fixed positive-height segment these pullbacks match the actual perturbed rays by continuity of the inverse branches. Above $G(c)/2$ the entire constructed rays agree with $Z_c$ by uniqueness of lifting from such a segment. On the constructed tails $g_c$ equals the prescribed height by the functional equation, even below that critical level.

Here is a detail ensuring that the resulting curve stays Jordan, including if the two chosen rays eventually have the same forward angle. For $\alpha$ the finitely many distinct rays are permuted by doubling and are distinct at every positive height by iteration up to a fixed segment. The two lifted angles have distinct images under their common number $l$ of steps to the **two distinct** rays of the original sector. Thus the two lifted points cannot agree at equal positive height either. Distinct heights are separated by $g_c$ and the only common point is the endpoint at height zero. The top arc is an actual equipotential at a height safely above the critical one. This also shows uniform continuity of the bounding curves in $c$ including their endpoints, by uniform contraction on the tails.

Consequently if the fixed closed domain at $b$ lies in a small ball about $\beta$, the domains remain in a slightly larger ball for nearby parameters. They still contain a fixed smaller ball about $\beta$ by stability of winding number away from the curve. At heights between $G(c)/2$ and $T_*$ the actual rays strictly inside the specified angle interval are in this domain and those outside its closure are outside. One sees this first just below the top arc and then by disjointness from the boundary on the entire indicated range of heights. This proves (12) by taking a small enough height and angle cutoff.

We also obtain the complementary bound for every sufficiently small **fixed** $r>0$. There is $d_r>0$ such that, after shrinking $U$,
$$
   r/2\le |s|\le r,\qquad \Re s>G(c)/2
                    \quad\Longrightarrow\quad
               |Z_c(e^s)-\beta(c)|\ge d_r .                       \tag{13}
$$
For $\Re s\ge r/4$ this follows by the Green height and compactness. For lower heights choose a still smaller sector with endpoints having angular displacement less than $r/4$ in radians. Then $|\Im s|> r/4$ misses its angular interval. Below the top height the points stay out of its fixed inner ball, while above that height use Green height again. This proves (13).


### Bootstrap to the tangential parameter estimate

Choose $V$ in (12) sufficiently small that all the local Koenigs identities and the bounds $\chi_c(z)\asymp z-\beta(c)$ in modulus hold there. Choose a small fixed $r>0$ as in (12)–(13) and a closed parameter disk $\overline U$ about $b$ inside the resulting neighborhoods, shrinking further so $|\lambda(c)|\ge\lambda_0>1$ and $|A_*(c)|$ stays bounded away from zero. For $w=\eta e^t$ with $\Re t>0$ and $|t|$ small, set $c=\Psi(w)$ and let $j$ be the largest integer with $2^{k+j}|t|\le r$.

Initially assume $c\in\overline U$. For $0\le i\le j$ the exact exterior relation gives
$$
               P_{k+i}(c)=Z_c(e^{2^{k+i}t})\in V .
$$
Indeed $G(c)=\Re t$, so every height used is above the critical height, even when $\Re t\ll |t|$. Equations (11)–(13) now give
$$
             |c-b|\ \asymp\ |\lambda(c)|^{-j}.                       \tag{14}
$$
At the upper-bound stage alone this is $O(\lambda_0^{-j})$. Hence the image of the connected small right half-disk $0<|t|<t_0,\ \Re t>0$ cannot hit $\partial U$ once $t_0$ is small enough. It meets $U$ by radial landing. Thus all these parameters belong to $U$. In particular no tangential continuity of $\Psi$ was assumed. The initial bound gives $j|c-b|=o(1)$ uniformly, whence $(\lambda(c)/\lambda)^j=1+o(1)$. Inserting this into (14) and using $2^{-j}\asymp|t|$ proves $|\Psi(w)-b|\asymp |w-\eta|^\delta$ throughout an exterior neighborhood.

### Trace and derivative estimates

On any fixed bounded rectangle in the closed lower half-plane use $c_j=\Psi(\eta\exp(ix/2^j))$ on its open part. Choose a fixed $L$ large enough that $2^{k-L}|x|<r$ throughout. The same proof gives
$$
 F_{\eta,j}(x)=\frac{\lambda^L}{A_*(c_j)}
       \left(\frac{\lambda}{\lambda(c_j)}\right)^{j-L}
                   \chi_{c_j}\big(Z_{c_j}(\exp(i2^{k-L}x))\big).
$$
The prefactor converges uniformly. Inside the open half-plane the terminal argument stays off the unit circle on compact sets. There the inverse maps converge locally uniformly by exterior holomorphic dependence. Thus
$$
      F_\eta(x)=\frac{\lambda^L}{A_*(b)}
                   \chi_b\big(Z_b(\exp(i2^{k-L}x))\big).             \tag{15}
$$
This is consistent as $L$ increases and is univalent on each such rectangle by taking $L$ sufficiently large. The scaling follows by shifting $j$.

On any fixed half-rectangle the $F_{\eta,j}$ for large $j$ are univalent and bounded by $C|x|^\delta$ by (14), so have bounded Dirichlet integrals by area change. Thus there is weak $W^{1,2}$ convergence to the same limit there, hence weak $H^{1/2}$ convergence of the traces. These estimates grow polynomially on intervals $[-M,M]$. For $2^j>C M$ use the same argument on a half-rectangle of height one with width $2M$ and a fixed margin, applying the trace bound on unit pieces. For $2^j\le C M$ use the periodic $H^{1/2}$ trace of $\Psi$ on unit pieces, with scaling factor $|\lambda|^j=O(M^\delta)$. This proves tempered convergence, hence the Fourier support assertion since the one positive mode has frequency $1/N$.

For $\eta=\xi,\xi^2$ choose $k$ sufficiently large that $(1+\sqrt{1+4|b|})/2<R<\sqrt2$ at both landings. The filled Julia set is in the open disk of radius $R$ by the escape inequality. By continuity of the Green function all points at sufficiently small positive log heights are in the same disk. Write $h(s)=Z_b(e^s)$. For $0<\Re s$ small, choose $m$ with $2^m\Re s$ in a fixed small interval $[a,2a]$. Then
$$
    \frac1{|h'(s)|}
      =\frac{|(f_b^m)'(h(s))|}{2^m |h'(2^m s)|}
      \lesssim R^m\lesssim(\Re s)^{-\log_2 R}.
$$
The denominator uses a fixed compact annulus and periodicity. Now (15) gives the reciprocal derivative estimate of §2 with $\gamma=\log_2 R<1/2$. The same bound holds at every fixed primitive dyadic landing $b$ with $|b|<2-\sqrt2$. This completes the proof of the local facts.

## 7. A finite mixture of rows

Let $P_i(w,c)$ and $Q_i(w,c)$ be polynomials in $c$ with finite Laurent polynomial coefficients in $w$. For any finite number of symbols $A_i$ from bounded dyadic matrices as in §1, the equation
$$
 P_+\sum_{i=1}^d A_i(w)
           \big[J(w)P_i(w,\Psi(w))+Q_i(w,\Psi(w))\big]
                              = B+E                              \tag{16}
$$
is impossible if $E\in L^1$ has a Hölder representative of *any* exponent $\tau>0$ on some arc around $w=1$. Take $0<\tau<1$ by reduction. Interpret $J P_i$ by expanding the Laurent coefficients and using $Jp(\Psi)=D q(\Psi)$, $q'=p$. Finite Laurent shifts of the positive projected terms are allowed too, since moving a finite Laurent shift through $P_+$ changes only finitely many modes. Such changes fit in $E$.

### Averages over the inverse images

Choose a root $\xi=\xi_k$ sufficiently near $1$ in this arc with $|c_\xi|<2-\sqrt2$ and $\delta_\xi<\tau$. At any node $\eta$ of depth $h$ in the tree of iterated square roots of $\xi$ take the averages
$$
         \frac1L\sum_{j=1}^L \omega_\xi^{-j} U_{\eta,j+h}^i
                     \quad (1\le i\le d)
$$
for the symbols $A_i$. Extract joint local $C^\alpha$ limits along one subsequence $L\to\infty$ for all the countably many nodes, using §1. Here we may use any $\alpha<1$, by diagonalization. Subtract the affine interpolant at $x=0,1$ from each limit. This changes no positive-frequency equation against a limiting input with nonpositive spectrum. The resulting vectors $U_\eta$ have the same growth and uniform bounds on compact sets and still satisfy by (4)
$$
                 U_\eta=\tfrac12\sum_{\zeta^2=\eta} U_\zeta.        \tag{17}
$$

If $\eta$ belongs to the arc and $\delta_\eta<\tau$, the argument for (9) now gives
$$
 -i\left(\sum_i P_i(\eta,c_\eta)U_\eta^i\right)F_\eta'
        \equiv_+\mathbf1_{\{\omega_\eta=\omega_\xi\}}\,
                         \omega_\eta^h\overline{F_\eta}.            \tag{18}
$$
To see this, set $p=j+h$, $N=2^p$, use the test coordinates of §3 and multiply by $\lambda_\eta^p$. The removed affine parts multiply inputs with a fixed upper frequency bound before rescaling. For each derivative term $J P_i$ first split off the powers $w^l$, which become $\eta^l e^{ilx/N}$ and converge smoothly on compact sets. For the remaining polynomial $p_i(c)$ take a primitive $R_i$. Then
$$
  \lambda_\eta^p\big(R_i(\Psi(\eta e^{ix/N}))-R_i(c_\eta)\big)
              =p_i(c_\eta) F_{\eta,p}(x)+o(1)
$$
locally in $H^{1/2}$ for the error, with polynomial bounds uniform over integer translates. Indeed the higher powers of $F_{\eta,p}$ are bounded in local $H^{1/2}$ by §6, its uniform local sup bounds and the difference norm. They are multiplied by positive powers of $\lambda_\eta^{-p}$. On differentiating in $x$, the factor $N$ in $-iN$ for $Jp_i(\Psi)$ cancels the $1/N$ in the symbol. The $Q_i$ terms disappear since $|\lambda_\eta|^p/N\to0$. The error $E$ after subtracting a constant contributes $O(2^{(\delta_\eta-\tau)p})$ locally in the test, with rapidly decreasing tails by periodic integrability.

For each fixed Schwartz test whose Fourier transform is compactly supported away from zero on the relevant half-line, $F_{\eta,p}'$ can be replaced by $F_\eta'$ with error tending to zero, by weak convergence and precompactness of the multiplying tests as in §3. Thus averaging passes to the left side of (18). On the right the phase average keeps precisely $\omega_\eta=\omega_\xi$, giving (18).

### A maximum argument

First project each $U_\eta$ pointwise onto the orthogonal complement of the common kernel
$
     \mathcal N=\{v\in\mathbb C^d:\ \sum_i P_i(w,c)v_i
                        \text{ is identically zero}\}.
$
This preserves (17) and (18), and the interpolation at $0,1$. Encode each projected vector of functions by all its values at an enumeration $x_l$ of the rationals, multiplied by $2^{-l}/(1+|x_l|)^2$. This gives a precompact family in $\ell^2$ by the uniform bounds, and limits determine continuous functions uniquely by local compactness. Choose nodes whose encodings converge to a vector of maximum norm $m$ in the closure. Write $V$ for the resulting vector of functions.

For any fixed depth $s$, the encodings of the $2^s$ descendants of such nodes also converge to the maximizer. Indeed by (17) their mean squared distance to the parent encoding is at most $m^2$ minus the squared norm of the parent encoding. These descendants are equally spaced on the circle. By first taking $s$ large and then going far enough along the maximizing sequence, we can therefore find nodes approaching any given angle whose functions converge to $V$ locally uniformly.

Use as probes $\gamma_l=\xi_l$ for every sufficiently large $l$. By §2 these lie in the arc and satisfy $|c_{\gamma_l}|<2-\sqrt2$, $\delta_{\gamma_l}<\tau$ and $\omega_{\gamma_l}\ne\omega_\xi$. Each strict condition persists for dyadic nodes sufficiently close to each fixed probe. Indeed §6 gives $c_\eta\to c_{\gamma_l}$ there by taking radial limits. The repelling fixed point at turn zero persists as well, by stability of its fixed ray or the trapping construction (12). By (18) and §5 the function $\sum_i P_i(\eta,c_\eta) U_\eta^i$ is affine at all these nodes, hence zero since its values at $0,1$ vanish. Taking nodes tending to each probe as above gives
$$
                 \sum_i P_i(\gamma_l,c_{\gamma_l})V^i=0 .
$$
For fixed $x$ the Laurent polynomial $R(w,c)=\sum_i P_i(w,c)V^i(x)$ must vanish identically. To see this, clear negative powers, and if nonzero divide out the highest power of $w-1$. The resulting polynomial $S$ has $S(1,c)$ nonzero as a polynomial in $c$ and
$$
         |S(1,c_{\gamma_l})|=O(2^{-l}).
$$
Yet by the Yoccoz disk in §2,
$$
           |c_{\gamma_l}-1/4|=|\lambda_{\gamma_l}-1|^2/4
                           \asymp (l+1)^{-2}.
$$
This follows since the imaginary part of the logarithm of the other multiplier lies between $(2\pi-\log2)/(l+1)$ and $(2\pi+\log2)/(l+1)$. Factoring out the zero of $S(1,c)$ at $1/4$ of order $r\ge0$ gives a lower bound of order $(l+1)^{-2r}$, a contradiction.

Thus $V(x)$ belongs to both $\mathcal N$ and its orthogonal complement. The maximum norm $m$ is zero. In particular the projected vector vanishes at the root, which contradicts (18) since $\overline{F_\xi}\not\equiv_+0$.

### Error threshold on the actual row

With $z_i$ from [the mixed sums](DyadicSquares.md#5-mixed-faber-rows), put $e=\sum_i K_{a^i} z_i-H z_1$. A consequence of (16) is
$$
                 \sum_{n\ge1} n^{2\sigma}|e_n|^2=\infty
                              \qquad\text{for every }\sigma>0.
$$
Indeed any finite such sum gives $\sum n^{\tau-1/2}|e_n|<\infty$ by Cauchy–Schwarz for $0<\tau<\min(\sigma,1)$, hence a Hölder trace of exponent $\tau$. The correction $(1+D)^{-1}B$ in (2) is Lipschitz since $B$ is bounded by the exterior annulus bound and its primitive correction has bounded derivative. This contradicts (16). The same exclusion holds for any diagonal replacing $H$ and differing from it by $O(n^{-\epsilon})$, $\epsilon>0$, since its action on $z_1$ changes the output by a vector with such a weighted square sum. None of these stronger vector statements rules out a scalar evaluation of the area.
