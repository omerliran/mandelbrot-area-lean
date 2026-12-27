# An integer from a resultant

Informal calculation, 27 December 2026. This gives a way of extracting the limit in [CollisionRoots](CollisionRoots.md) from the **position** of a coefficient. It can use an arbitrarily slowly increasing number of positions relative to the original root count, or conversely. No finite evaluation of the limiting position is given.

Use normalized $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$. In this note the only geometric nullity input is [zero boundary area](swarm/exceptional/ZeroExceptional.lean). The connection with collision roots uses the separate argument in that note. [LargestCoefficient](LargestCoefficient.md) gives an integer comparison in which only one monomial is needed. [SymmetricRoots](SymmetricRoots.md) compares the two collision polynomials via their symmetric functions. The proof below can also start from [shifted roots](UnitLogs.md).

## 1. A rational rule

Take any positive integers $s,m$ and put $L=16s$. For independent variables $v_0,\ldots,v_L$, form the integral polynomial
$$
 \begin{aligned}
  \mathcal R_m(t,v)
    &=\operatorname{Res}_z\left(P_m(z)-t,\sum_{j=0}^L v_j z^j\right)\\
    &=\sum_{r=0}^{L}\sum_{|\alpha|=D} A_{r,\alpha}\,t^r v^\alpha.
 \end{aligned}
$$
Here $\alpha=(\alpha_0,\ldots,\alpha_L)$ is a vector of nonnegative integers and $|\alpha|=\sum_j\alpha_j$. Compute
$$
  B_r=\sum_\alpha A_{r,\alpha}^2\prod_{j=0}^L
                  \alpha_j!\left(\frac{s^j}{j!}\right)^{\alpha_j},
  \qquad
  T(R)=\sum_{r=0}^L B_r R^{2r}.
$$
Let $r_*$ be **any** maximizing index for $B_r D^{2r}$. Then
$$
    \boxed{\qquad a=\lim_{s,m\to\infty}\frac{r_*}{s}
          =\lim_{s,m\to\infty}\frac{1}{s\log 4}
                  \log\frac{T(2D)}{T(D)}.\qquad}                      \tag{1}
$$
The limits hold along every simultaneous sequence. In particular there is no requirement that a cutoff in one variable grow fast enough for the other. The number of candidate positions is $16s+1$ regardless of $D$. Computing their weights can still be very expensive.

More precisely, for each fixed $b>0$,
$$
            \frac1s\log\frac{T(bD)}{T(D)}\ \longrightarrow\ 2a\log b.  \tag{2}
$$
After normalizing the weights $B_r D^{2r}$ to have sum one, the mass away from any fixed neighborhood of $r/s=a$ is exponentially small in $s$. Indeed use (2) at $b=2,1/2$ and Markov's inequality. In particular this proves the maximum assertion, including ties. The same argument gives the same answer using the weighted mean instead of the maximum.

## 2. A polynomial on the unit sphere

Use the complex Hilbert space of polynomials $f(z)=\sum_{j=0}^L v_j z^j$ with
$$
               \|f\|_s^2=\sum_{j=0}^L \frac{j!}{s^j}|v_j|^2 .
$$
For unit vectors $f$ let
$$
 J_R(f)=\int_0^{2\pi}\left|\prod_{P_m(x)=R e^{i\theta}}f(x)\right|^2
                                             \frac{d\theta}{2\pi}.
$$
Count all roots with multiplicity. Averaging over the uniform unit sphere gives exactly
$$
                   \mathbb E J_R(f)=\frac{L!}{(D+L)!}T(R).             \tag{3}
$$
Parseval in $\theta$ separates the powers of $t$. In orthonormal coordinates the mixed monomials are orthogonal by separate rotations, and the squared norm of a monomial of degree $D$ under this sphere law is $L!\prod\alpha_j!/(D+L)!$. This follows by integrating independent standard complex Gaussians and dividing by the moment of the radius. The degree assertions in §1 follow also by taking the resultant product over the zeros of $f$.

The rest of the proof explains how the weights in (3) select zeros of $f$ in the parameter plane.

## 3. Which polynomials contribute

Let $\mu$ be harmonic measure of $M$ from infinity and $I=\int |z|^2\,d\mu(z)$. For every fixed $b>0$ the root probabilities of $P_m=bD e^{i\theta}$ converge weakly to $\mu$ uniformly in $\theta$. In fact all roots are eventually in $|z|\le3$, and the logarithmic potentials $D^{-1}\log |P_m-bD e^{i\theta}|$ converge pointwise away from the boundary to the exterior Green function $G$ extended by zero. On $M$ this uses $|P_m|\le 2$, and outside, $D^{-1}\log|P_m|\to G$. Local uniform integrability follows from the common local $L^2$ bound for logarithms of distance to any point in a fixed disk, by averaging. Taking distributional Laplacians proves the assertion for every sequence of angles.

For any unit $f$,
$$
  u_f(z)=s^{-1}\log|f(z)|^2\le |z|^2
$$
by Cauchy–Schwarz. This bound gives
$$
              \frac{\log\mathbb E J_{bD}}{sD}\longrightarrow I.       \tag{4}
$$
For the lower bound, at each $|z|\le3$ the sphere expectation of $\log|f(z)|^2$ is
$$
       \log\left(\sum_{j=0}^L\frac{(s|z|^2)^j}{j!}\right)
                  -\sum_{j=1}^L\frac1j
                    \ \ge\ s|z|^2-O(\log(2s)).
$$
Rotate the evaluation functional to a coordinate. Its squared unit coordinate has density $L(1-x)^{L-1}$ on $[0,1]$, giving the harmonic sum by integration. The truncated exponential contains at least a constant fraction of the full series by the mean bound on a Poisson variable of parameter at most $9s$. Jensen's inequality for the joint sphere and angular average proves (4).

For (2) take the union $\mathcal U$ of the two sets where
$$
             J_R(f)\ge e^{-D}\mathbb E J_R,\qquad R=D,\ bD
$$
respectively. For **both** expectations the omitted part has relative size at most $e^{-D}$. Along any sequence $f\in\mathcal U$ there are choices of $R$ and angle such that
$$
                \int u_f\,d\nu_{m,R,\theta}\longrightarrow I          \tag{5}
$$
where $\nu_{m,R,\theta}$ is the corresponding root probability. Indeed some angle attains at least the angular average. Now use (4) and the common upper bound. The loss from the threshold is at most $1/s$.

## 4. A contact calculation

Use $\lambda_f=s^{-1}\sum_{f(\xi)=0}\delta_\xi$, counting multiplicities. This measure has total mass at most 16. Pass to a subsequence along which the measures converge on the Riemann sphere and write $\lambda$ for the finite-plane part of the weak limit. We claim
$$
 \lambda(\partial M)=0,\qquad
 \lambda(M)=a,\qquad
 \int_M q\,d\lambda=\int_M q\,dm\quad\text{for every harmonic polynomial }q .
                                                                         \tag{6}
$$
In fact the last equality holds separately on every component of the interior.

Here are details. Write
$$
  u_f(z)=c_f+\int \big(\log|z-\xi|^2-2\log^+|\xi|\big)\,d\lambda_f(\xi).
$$
The kernel tends to zero locally uniformly as $\xi\to\infty$, and depends continuously on $\xi$ in local $L^1$ by translation continuity at finite $\xi$. The constants $c_f$ are bounded above by integration on a fixed disk, using $u_f\le |z|^2$. They are bounded below by (5) and the uniform upper bound on this kernel for $|z|\le3$. After another subsequence $c_f$ converges, giving a subharmonic limit $u$ by the same formula. We have $u_f\to u$ in local $L^1$ by the continuity of the kernel into $L^1$ on the compactified parameter sphere, or by finite approximations to that continuous map. In particular $\Delta u=4\pi\lambda$ and $u\le v$ everywhere, where $v(z)=|z|^2$. Use disk averages for the pointwise bound.

Crucially $u=v$ at **every** point of $\partial M$. Indeed the kernel is upper semicontinuous and bounded above on the product of the disk of radius three with the sphere. Take the upper limit in (5) using weak convergence of the product measures. Equivalently one may cut off the kernel below at $-B$, use continuity, then send $B$ to infinity. This gives $\int u\,d\mu\ge I$. Now $v-u$ is nonnegative and lower semicontinuous and $\mu$ has support the full boundary. For the support assertion, if $G$ were harmonic on a disk about a boundary point, its nonnegative minimum of zero there would force it to vanish on that disk.

At any such contact point $z$, Jensen's circular mean formula gives
$$
 2(\log2)\lambda(B(z,r/2))
       \le 2\int_0^r\lambda(B(z,t))\,\frac{dt}{t}
       \le r^2 .
$$
In the second inequality use the upper function $v$ with equality at $z$. The boundary has zero area, so covering by disks gives $\lambda(\partial M)=0$.

Finally replace $u$ by $v$ off $M^\circ$ and call the result $u_1$. This is still subharmonic. At the boundary the value is unchanged while all averages can only increase. Upper semicontinuity holds because $v$ is a continuous majorant. Its Laplacian gives zero mass to the boundary by the same contact argument. Therefore
$$
              \Delta(u_1-v)=4\pi\,\mathbf1_{M^\circ}(\lambda-dm).
$$
The difference on the left inside the Laplacian is compactly supported. Pair with a harmonic polynomial times a cutoff equal to one near $M$. This proves (6), and making the replacement off one component proves the separate assertion. In particular **every** sequence from $\mathcal U$ has asymptotically $s a+o(s)$ zeros in $M$, with only $o(s)$ zeros approaching the boundary in the sense of (6).

## 5. Changing the target radius

For any sequence in $\mathcal U$, pass to a subsequence as in §4. For each small $\epsilon>0$ separate the zeros $\xi$ of $f$ into three lists
* those in $M$ at distance greater than $\epsilon$ from the boundary,
* those outside $M$ at distance greater than $\epsilon$ from it,
* the remaining zeros.

Let $i$ and $j$ be the lengths of the first and third lists. By (6), as $\epsilon\downarrow0$ after taking upper and lower limits along the subsequence, $i/s\to a$ and $j/s\to0$.

Up to a constant independent of $t$, the product over $P_m(x)=t$ of $f(x)$ is
$$
                           \prod_{f(\xi)=0}(t-P_m(\xi)).
$$
For $|t|=R=D$ or $bD$ the first list contributes to its squared modulus $R^{2i}\exp(O_b(s/D))$ uniformly in the angle. On the second list $G$ has a positive lower bound depending on $\epsilon$, so $|P_m(\xi)|\ge\exp(c_\epsilon D)$ eventually, uniformly even for large $\xi$. Thus this part contributes the same constant for both radii up to $\exp(o(s))$, uniformly in the angle. For the remaining list take the angular mean of the squared modulus of a polynomial of degree $j$ in $t$. By Parseval its ratio between $bD$ and $D$ lies between $\min(1,b^{2j})$ and $\max(1,b^{2j})$.

Hence, first taking the subsequential limit and then shrinking $\epsilon$,
$$
              \frac1s\log\frac{J_{bD}(f)}{J_D(f)}
                           \longrightarrow 2a\log b.
$$
The subsequence argument proves uniformity on $\mathcal U$, since any violating sequence would have a subsequence of the type just analyzed. Integrate the two-sided comparison on $\mathcal U$ and use the relative error bound of §3 for its complement. Equation (3) now proves (2).

## 6. What remains

The coefficient positions have a useful interpretation. For a single test polynomial, the zeros of the resultant in the target variable are the critical orbit values of its zeros. In (3) the dominant test polynomials need not have their zeros equidistributed in the plane. Their normalized zero measures do have prescribed **harmonic moments inside each component** by (6). It is this fact that selects a common index scale in (1). It also explains a limitation. The proof computes the location from area. Computing it independently from the recurrence for the integer coefficients $A_{r,\alpha}$ would give a genuinely different input.
