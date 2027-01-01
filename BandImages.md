# A short angular integral that recovers the area without derivatives

Informal proofs, 1 January 2027. Let $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $d=2^n$, $dm=dA/\pi$, $a=m(M)$ and let $\Psi$ be the normalized inverse exterior map. Write
$$
       \Psi(w)=w-\tfrac12+\sum_{j\ge1}b_j w^{-j},\qquad
                 a=1-\sum_{j\ge1} j |b_j|^2 .
$$
For $v\ge0$ take $w=\exp(v/d+it)$ with $t$ uniform modulo $2\pi$. At $v=0$ use radial boundary values almost everywhere. Define
$$
 U_n(v)=\frac{8d}{\pi^2}\Im\int_0^\pi e^{i\theta}
    \mathbb E_t\left[
      P_n(\Psi(e^{i\theta/d}w))\,\overline{P_n(\Psi(w))}
                      \right]d\theta .
$$
This uses separations in external angle no larger than $\pi/d$. We prove
$$
 \boxed{\displaystyle
    U_n(v)\to a e^{-2v}\qquad\text{locally uniformly for }v\ge0.}       \tag{1}
$$
In particular the actual angular correlation on the boundary suffices. No exceptional-area or local connectivity input is needed.

The real Laplace test
$$
       \mathcal L_n(x)=\frac{2x}{d}\int_0^\infty
                   e^{-2(x/d-1)v}U_n(v)\,dv,\qquad x>1
$$
uses the angular integral first. With $B(x)=\int_{\mathbb C} e^{-2xG} dm$ as in [ClockMellin](ClockMellin.md), there is uniform matching on the whole half-line after removal of one explicit pole,
$$
 \boxed{\displaystyle
    \sup_{x>1}\left|\mathcal L_n(x)-B(x)
         -\left(\frac{4d^2}{\pi^2}\sin^2\frac{\pi}{2d}-1\right)
                              \frac{x}{x-1}\right|\to0 .}             \tag{2}
$$
Thus $\mathcal L_n(x_n)\to a$ for every $x_n\to+\infty$. For example at $x=3d$ we obtain the fixed test $6\int_0^\infty e^{-4v}U_n(v)\,dv$. It is absolutely convergent even before performing the angle integration, and has no growing derivative orders. We do not know how to evaluate its limit independently.

## 1. Rotating once at half an orbit turn

Set $\xi=\exp(i\pi/d)$, $c=\Psi(w)$, $c'=\Psi(\xi w)$. For exterior Laurent series with only a linear growing term and no constant define
$$
       \|F\|_*^2=|[w]F|^2+\sum_{j\ge1}|[w^{-j}]F|^2/j.
$$
The main convergence is
$$
 \boxed{\displaystyle
      F_d(w):=\frac{2d}{i\pi}w^d\big(P_n(c)+P_n(c')\big)
                   \longrightarrow J(w)=w\Psi'(w)
                             \quad\text{in }\|\cdot\|_* .}            \tag{3}
$$
The degree-$2d$ terms cancel exactly. Although the arguments in $P_n$ differ by a small rotation in their external labels, the formula uses their **sum**.

Use the dynamical inverse germ
$$
      \psi_c(v)=v+\sum_{k\ge0}p_{2k+1}(c)v^{-2k-1}.
$$
The quadratic equation $\psi_c(v)^2+c=\psi_c(v^2)$ gives oddness, $p_1=-c/2$ and $\deg p_{2k+1}\le k+1$ by comparison of coefficients. Write
$$
       p_{2k+1}(\Psi(w))=\sum_{\ell\ge-k-1} a_{k,\ell}w^{-\ell}.
$$
The relevant consequence of [LagFilter §2](LagFilter.md) is
$$
      \sum_{k\ge0,\ \ell\ge-k-1}
                     (1+k+|\ell|)|a_{k,\ell}|^2<\infty.              \tag{4}
$$
For completeness, on $|w|=r>1$ the dynamical inverse is univalent for $|v|>\sqrt r$ since the critical height is $(\log r)/2$. The exterior area theorem therefore bounds $\sum_k(2k+1)|p_{2k+1}(c)|^2r^{-2k-2}$ by one. Integrate in the angle and let $r\downarrow1$ to sum the part with weight $1+k$. For each polynomial $p$, the signed area integral of its image along the parameter equipotential is nonnegative, since it is the integral of $|p'|^2dm$ on the enclosed set. By Laurent expansion and passage to radius one this gives
$$
       \sum_{\ell>0}\ell|a_{k,\ell}|^2
             \le \sum_{\ell<0}|\ell||a_{k,\ell}|^2
             \le (k+1)\sum_\ell |a_{k,\ell}|^2.
$$
This proves (4).

Now $P_n(c)=\psi_c(w^d)$ and $\xi^d=-1$. Thus as Laurent germs
$$
 F_d(w)=\frac{2d}{i\pi}
          \sum_{k\ge0} w^{-2kd}\big(p_{2k+1}(c)-p_{2k+1}(c')\big).
$$
The first term $L_d=d(c'-c)/(i\pi)$ tends to $J$ in the indicated norm. Each coefficient converges and the difference quotient at exponent $m$ is bounded in modulus by $|m|$, so the area theorem supplies domination. For the remainder $H_d=F_d-L_d$ only negative powers occur, and for $j\ge1$
$$
        [w^{-j}]H_d=\frac{2d}{i\pi}(1-\xi^{-j})
                    \sum_{1\le k\le (j+1)/(2d-1)} a_{k,j-2kd}.       \tag{5}
$$
All terms contributing to one coefficient have precisely the same phase factor.

### Summing the error over depths

In fact for $0\le\alpha<1$,
$$
        \sum_{d=2,4,8,\dots}\sum_{j\ge1}
             \frac{(1+j/d)^\alpha}{j}\,|[w^{-j}]H_d|^2<\infty .      \tag{6}
$$
Take $0<\gamma<1$ with $\alpha+\gamma\le1$. Put $M_\ell=1+|\ell|$ and $\eta_d(\ell)=\min(M_\ell/d,d/M_\ell)^\gamma$. For a nonempty sum in (5) write $j=2dm+r$ with $m\ge1$ the nearest positive integer to $j/(2d)$, choosing the larger one in a tie. Then $|r|\le d$ and $j\asymp dm$. We claim, for $\ell=j-2dk$,
$$
   \frac{d^2|1-\xi^{-j}|^2}{j}
        \sum_{1\le k\le (j+1)/(2d-1)}
                 \frac1{(k+M_\ell)\eta_d(\ell)}
                           \le C_\gamma m^{\gamma-1}.                 \tag{7}
$$

For $k=m$ use $d|1-\xi^{-j}|\le\pi |r|$ and $M_\ell=1+|r|$. Its contribution is at most $C m^{-1}(M_\ell/d)^{1-\gamma}\lesssim1/m$. For $k\ne m$ we have $M_\ell\asymp d|k-m|$ and $k\lesssim m$. Thus the remaining sum before multiplying costs at most
$$
                 \frac C d\sum_{u\le Cm} u^{\gamma-1}
                              \le C_\gamma m^\gamma/d.
$$
Use $|1-\xi^{-j}|\le2$ for this part to get (7).

Apply Cauchy–Schwarz in (5) with weights $(k+M_\ell)\eta_d(\ell)$. After multiplication by $(1+j/d)^\alpha$ the bound (7) stays bounded. In summing the remaining weighted squares, each $(k,\ell)$ occurs only once per depth. The sum $\sum_{d=2,4,\ldots}\eta_d(\ell)$ is uniformly bounded by two geometric series, so (4) proves (6). This implies (3). The square-sum estimate here concerns only $H_d$. Bounding the sum of the squared errors of $L_d$ by coefficientwise domination would require an extra logarithmic weight in the area sum.

## 2. From one rotation to the angular integral

Write $C_h=[w^h]P_n(\Psi(w))$ and $f_{d,m}=[w^m]F_d$. For $m=h+d$ we have
$$
                f_{d,m}=\frac{2d}{i\pi}(1-e^{i\pi m/d})C_{m-d}.
$$
At $m=0$ this is zero. At $m=2d$ it kills the original leading term. By (5) the only positive exponent left is one. Angular orthogonality and then integration in $\theta$ give
$$
 \boxed{\displaystyle U_n(v)=e^{-2v}
             \sum_{m\ne0} \frac{|f_{d,m}|^2}{m}\, e^{2mv/d}.}         \tag{8}
$$
Indeed for $m\ne0$ use
$$
      \Im\int_0^\pi e^{i m\theta/d}d\theta
        =\frac d m(1-\cos(\pi m/d))=\frac d{2m}|1-e^{i\pi m/d}|^2 .
$$
At $m=0$ the imaginary part vanishes. For $v=0$ the Fourier calculation is justified by the bounded boundary values at each fixed depth, equivalently by radial approximation in $L^2$ and then absolute summability of the squared coefficients.

By (3), the sequence $(|f_{d,m}|^2/|m|)_{m\ne0}$ converges in $\ell^1$ to the sequence for $J$, by Cauchy–Schwarz. This proves (1) by taking finitely many terms first, since $e^{2mv/d}$ is bounded on compact intervals of $v\ge0$ uniformly in $m\le1$. In fact (8) also gives $|U_n(v)|\le C e^{-2(1-1/d)v}$.

For $x>1$ integrate (8) absolutely term by term to get
$$
             \mathcal L_n(x)=\sum_{m\ne0}
                   \frac{|f_{d,m}|^2}{m}\frac{x}{x-m}.              \tag{9}
$$
On the negative powers the multiplier is at most one. The positive term has numerator $|f_{d,1}|^2=4d^2\sin^2(\pi/(2d))/\pi^2$. This proves (2), since the corresponding formula for $J$ is
$$
          B(x)=\frac{x}{x-1}
                     -\sum_{j\ge1} j|b_j|^2\frac{x}{x+j}.
$$
The equality follows by integration in the exterior coordinate, as in [DirichletVariance](DirichletVariance.md). For $x=3d$ the original integrals converge absolutely because $|P_n(\Psi(w))|\le2|w|^d$ by the maximum principle.

## 3. A single angular separation

One can keep just the endpoint $\theta=\pi$ if the radial scale changes with depth. Use
$$
    V_n(v)=-\frac{4d}\pi\Im\mathbb E_t
                 [P_n(\Psi(\xi w))\overline{P_n(\Psi(w))}],
    \qquad
    D_n(x)=\frac{2x}{d}\int_0^\infty e^{-2(x/d-1)v}V_n(v)\,dv .
$$
Here $D_n$ denotes this angular test only. We take the average over $t$ and the imaginary part before radial integration. In particular the unprojected complex integrand has a growing term $-e^{2v}$, so its absolute integral fails when $1<x\le 2d$. Write
$$
                   E_q=\int_M |p'_q(c)|^2\,dm(c),\qquad q\text{ odd}.
$$
These are dynamical coefficient energies, distinct from the inverse multiplier entries of [ClockMellin](ClockMellin.md). They satisfy $\sum E_q<\infty$ by (4). In particular $E_1=a/4$.

For $x_n>1$ with $x_n/d\to y\in[0,\infty)$ we obtain
$$
 \boxed{\displaystyle
    D_n(x_n)-B(x_n)
         -\left(\frac d\pi\sin\frac{\pi}{d}-1\right)\frac{x_n}{x_n-1}
           \ \longrightarrow\
             4\sum_{k\ge1} E_{2k+1}\frac{y}{y+2k}.}                   \tag{10}
$$
Thus $D_n(\sqrt d)\to a$. At $x_n=3d$ the single separation has a strictly positive error in the limit. Indeed $p_3=-c/4-c^2/8$ and
$$
                E_3\ge\int_{|c|\le1/4}|1+c|^2\,dm/16\ge1/256,
$$
so the excess is at least $3/320$. This is why replacing the angular average by its endpoint at the same fixed Laplace weight fails.

For each fixed $v>0$ we also have
$$
             V_n(v)\longrightarrow
                  4\sum_{k\ge0} E_{2k+1}e^{-2(2k+1)v}.              \tag{11}
$$
The corresponding moving-radius test is particularly simple,
$$
       \boxed{\displaystyle
             e^{2v_n} V_n(v_n)\to a
                  \quad\text{if }v_n\to\infty,\quad v_n=o(d).}        \tag{12}
$$
This time no integral over the angle separation or the radius remains. One still has the average over $t$, and the parameter angle depends on the depth.

### Proof

The sole growing mode of $P_n(\Psi)$, at index $d$, contributes no imaginary part since $\xi^d=-1$. For the rest write $m=h+d$ as above. Then
$$
 \begin{aligned}
  e^{2v}V_n(v)&=\frac{4d}\pi\sum_{m\le1}
                     |C_{m-d}|^2\sin(\pi m/d)e^{2mv/d},\\
  D_n(x)&=\frac{4d}\pi\sum_{m\le1}
                     |C_{m-d}|^2\sin(\pi m/d)\frac{x}{x-m}.           \tag{13}
 \end{aligned}
$$
These formulas follow by orthogonality and absolute summation at each fixed depth. In fact $C_{m-d}$ for $m\le1$ equals
$$
                   \sum_{k\ge0}a_{k,-m-2kd},
$$
with out-of-range entries understood as zero.

The contribution from $k=0$ alone is given by $a_{0,-m}=-[w^m]\Psi/2$. For negative $m$ use $d|\sin(\pi m/d)|\le\pi |m|$ and the area theorem to pass to the limit. At $m=1$ the coefficient has squared modulus $1/4$. This gives precisely the pole correction displayed in (10), and the $k=0$ assertion in (11)–(12).

To handle the full squared sum, put $j=-m$ on the support of the higher terms, so $j\ge 2d-2$. All multipliers in (13), disregarding the sine and its prefactor, are bounded by $C/(1+j/d)$ there for $x/d$ bounded or $v$ bounded away from zero. For $j=2db+r$ with $|r|\le d$, $b\ge1$, the cost in Cauchy–Schwarz with weights $1+k+|\ell|$ is bounded uniformly,
$$
 \frac{d|\sin(\pi j/d)|}{1+j/d}
       \sum_{1\le k\le(j+1)/(2d-1)}
            \frac1{1+k+|j-2dk|} \le C.
$$
Indeed the nearest term costs at most $C|r|/((1+b)(1+b+|r|))$. The others together cost at most $C\log(2+b)/(1+b)$. For $k=0$ use the previous domination. The quadratic forms in (13) after deleting $m=1$ are consequently bounded uniformly in absolute value on the space with squared norm in (4), also with absolute values on the output weights. By Cauchy–Schwarz this allows approximation of the input by a fixed finite set of pairs $(k,\ell)$, uniformly in the depth.

For finitely many pairs there are no collisions between distinct $k$ at large depth. At $m=-2dk-\ell$ one has $(d/\pi)\sin(\pi m/d)\to-\ell$. For $k\ge1$ the remaining multipliers tend to $y/(y+2k)$ in the second line, and to $e^{-4kv}$ or zero in the first. Finally
$$
                 \sum_{\ell}(-\ell)|a_{k,\ell}|^2=E_{2k+1}
$$
by the signed area computation in (4). This proves (10)–(12). No estimate at $v=0$ is inferred from (11).

## 4. How much angular averaging is necessary?

Consider a finite signed real measure $\mu$ on $[0,\pi]$ that weights the imaginary part in (1), and write
$$
                  W(z)=\int_0^\pi \sin(z\theta)\,d\mu(\theta).
$$
The multiplication by $e^{i\theta}$ is still inside the imaginary part. Suppose the aim is to keep the first dynamical harmonic and remove each of the higher ones separately, with a fixed $v\ge0$. This particular demand forces **uniform angular integration** up to scale and a silent atom at zero.

To see this, consider the single term $p_{2k+1}(\Psi(w))w^{-(2k+1)d}$ by itself, at the normalization $d$ in front of the angle test. Its response, apart from the common factor $e^{-2(2k+1)v}$, is
$$
     d\sum_\ell |a_{k,\ell}|^2 e^{-2\ell v/d} W(-2k-\ell/d).
$$
The mass $\sum_\ell |a_{k,\ell}|^2$ and $E_{2k+1}$ are both positive. Indeed the coefficient of $c^{k+1}$ in $p_{2k+1}$ is $(-1)^{k+1}\binom{1/2}{k+1}$ by the leading part of $\sqrt{\psi_c(u^2)-c}$, since all corrections in the radicand have strictly smaller degree than the power of $u^{-2}$ they cost after division by $u^2$. The polynomial is nonconstant, and $M$ contains a disk.

To have zero limit for $k\ge1$ requires $W(-2k)=0$ by division by $d$. With that constraint the limit above is $W'(-2k) E_{2k+1}$ by (4) and boundedness of $W'$ on the real line. We need $W'(-2k)=0$ as well. Keeping a nonzero first harmonic requires $W'(0)\ne0$.

Since $W(-2k)=0$ for every positive $k$, the measure on the circle of length $\pi$ obtained by identifying the endpoints is invariant under reflection $\theta\mapsto\pi-\theta$ by Fourier uniqueness. The cosine coefficients at all nonzero frequencies of $\theta\,d\mu$ vanish by $W'(-2k)=0$. Hence the reflection average of this last measure on the same circle equals $W'(0)d\theta/\pi$. On the open interval this average is $(\pi/2)d\mu$ by the first symmetry. Its endpoint mass is $\pi\mu(\{\pi\})$, which must vanish. This proves
$$
                d\mu=\frac{2W'(0)}{\pi^2}d\theta
                                    +\mu(\{0\})\,d\delta_0.
$$
Conversely the uniform measure has the stated cancellations, and §2 proves convergence for the full sum, including all cross terms.

There is also an obstruction allowing the locations and weights of a bounded number $J$ of angular samples to vary arbitrarily with depth. For the more stringent task of keeping the multiplier at $m=1$ and suppressing it at **each** $m=1-2kd$, set
$$
        z_{n,k}=\sum_{j=1}^J b_{j,n}
                        \sin((1/d-2k)\theta_{j,n})
$$
with arbitrary real weights including any normalization. Then
$$
            |z_{n,0}|\le (2^{2J}-1)\max_{1\le k\le2J}|z_{n,k}|.
$$
Indeed as a sequence in $k$ it is killed by the shift polynomial with the $2J$ roots $e^{\pm2i\theta_{j,n}}$. The constant coefficient has modulus one and the sum of the absolute values of the remaining coefficients is bounded by the stated binomial sum. No separation assumption on the phases is needed.

Fixed bounded radii in the variable $v$, or the factors $x/(x-m)$ with $x/d$ bounded below by a positive constant, preserve this obstruction since their ratios stay bounded above and below on the indicated finite list. They are taken common to the angular samples in this statement. The choices in (10) and (12) change these ratios. Neither test rules out cancellation after summing distinct harmonics.

Equations (8) and (13) clarify the remaining obstacle. In (3), all surviving coefficients are already supplied by $p_1=-c/2$ through $L_d$. In (12), every $k>0$ is filtered out. Both operations still leave the full signed area of $\Psi$, with no independent evaluation of that first term.


### Cancellation across a range of heights

There is a stronger conclusion for fixed $\mu$ if the whole limit is required to be constant after the common factor is removed. Specifically let
$$
   T_d(v)=d e^{2v}\Im\int e^{i\theta}\mathbb E_t
     [P_n(\Psi(e^{i\theta/d}w))\overline{P_n(\Psi(w))}]\,d\mu(\theta).
$$
If $T_d(v)$ has a common finite limit for a set of positive heights with an accumulation point in $(0,\infty)$, then $\mu$ must have the displayed form, even allowing cancellations between harmonics. In particular a finite atomic $\mu$ can only give zero on such a set.

Indeed for fixed $v>0$ one has
$$
     T_d(v)/d\longrightarrow e^{4v}W(2)
       -\sum_{k\ge1}e^{-4kv}W(2k)\sum_\ell |a_{k,\ell}|^2 .
$$
Use the finite-array approximation of §3 with $W$ in place of $d\sin(\pi\,\cdot)$ in the bounds, which is easier since $W$ is bounded. For each prescribed height this limit vanishes. By the identity theorem in $e^{-4v}$, after multiplication by $e^{-4v}$, all the $W(2k)$ vanish. Now $|dW(j/d)|\le\|W'\|_\infty |j-2db|$ near each $2db$ and we can use exactly the approximation of §3. Thus for fixed positive $v$
$$
          T_d(v)\longrightarrow
              \sum_{k\ge0} e^{-4kv} W'(2k) E_{2k+1}.
$$
The same identity theorem gives $W'(2k)=0$ for $k\ge1$ and we conclude by reflection. We have no such uniqueness result at just one height.

## 5. Two successive iterations at the boundary

For a single phase at $v=0$ the quadratic step supplies a different cancellation. Put $h=\pi L/d$ for positive integers $L=o(d)$, $L\gtrsim\log d$. For instance take $L=n$. Write $c_h=\Psi(e^{ih}w)$ and $c=\Psi(w)$. Then
$$
  \boxed{\displaystyle
     \frac2h\Im\mathbb E_t
      [ P_n(c_h)^2\,\overline{w^{2d}P_{n+1}(c)}]
         \longrightarrow a .}                                      \tag{14}
$$
This also holds for every $v=o(d)$ with $v\ge0$. When $v$ is bounded below by a positive constant, $L=1$ works too. The argument uses the separation into odd and even indices of [LagFilter §10](LagFilter.md#10-a-mixed-pair-with-no-correction).

Let
$$
 \begin{aligned}
     Q_d(w)&=w^d(P_n(c)-w^d)
            =\sum_{k\ge0} w^{-2dk}p_{2k+1}(c),\\
     R_d(w)&=(P_n(c)^2-w^{2d})/2=-c/2+w^{-2d}Q_{2d}(w)/2 .
 \end{aligned}
$$
On the grid $w^{-2dk}$, $Q_{2d}$ has even $k$. The second line has $k=0$ and odd $k$. The two coefficient arrays $u_{k,\ell},z_{k,\ell}$ of $R_d,Q_{2d}$, respectively, in $w^{-2dk-\ell}$ satisfy the support and norm conditions in (4), by these explicit reindexings. They are real.

The argument of §3 now gives
$$
  \frac1h\Im\mathbb E_t
       [R_d(e^{ih}w)\overline{Q_{2d}(w)}]
    =\sum_{k\ge0}e^{-4kv}\sum_\ell (-\ell)u_{k,\ell}z_{k,\ell}+o(1).
$$
Here the multiplier at $w^{-j}$ is $-\sin(hj)e^{-2jv/d}/h$. On any fixed finite input there are eventually no collisions and $\sin(h(2dk+\ell))/h\to\ell$. For uniform approximation use $|\sin(hj)|/h\le |j-2db|$ at the nearest $b$, including $b=0$. For the off-center terms at $b\ge1$ in the proof of (13), the needed bound is
$$
    \frac{d e^{-2bv}}{L}\sum_{1\le u\le Cb}
                  \frac{C}{b+du}
     \ \le\ C'\frac{e^{-2bv}}{L}\log(2+\min(b,d)).
$$
Indeed $j\ge db$ and $1+k+|j-2dk|\gtrsim b+d|k-b|$ for $k\ne b$. The displayed bound is uniform in both ranges asserted. The $k=0$ row can always be handled separately using $|\sin(hj)|/h\le |j|$. The growing term $j=-1$ costs a bounded factor since $v=o(d)$.

Only the pairing of $-c/2$ with itself remains. It equals $a/4$ in the signed sum. The subtractions $w^{2d}$ and $w^{4d}$ have zero correlation with the opposite polynomials by degree, proving (14).

The use of the true doubling step permits a finite phase test at the boundary. It still evaluates the same first coefficient energy. In particular the two-iterate pairing gives no independent value for it.
