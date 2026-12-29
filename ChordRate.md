# Finite paired interpolation and a quantitative angular average

Informal proof for review, 29 December 2026. This gives an error bound for the formula of [Chords](Chords.md), averaged over the angle and a block of depths. In §9 it leads to one sequence of finite sums converging to the normalized area. The bound compares the new sums with classical Laurent truncations. It leaves the error of those truncations unresolved.

Use radians, Haar probability $d\theta/(2\pi)$ and $z=e^{i\theta}$. Write $\|\cdot\|_2$ for the resulting norm. Take $t/\pi$ irrational, and use the pairs of [LandingPairs](LandingPairs.md) through ranks $0,\ldots,n$. Rank $l$ consists of the directions $2^l\alpha=t\bmod\pi$, with two directions per pair and $2^l$ pairs. Put $m=n+1$, $d=2^m$. All $2d-2$ endpoints are distinct. Denote the two angles of pair $i$ by $\alpha_i,\beta_i$ in either order. Write $c_*=\Psi(e^{2it})$ at a parameter landing and
$$
       q_*(z)=\overline{\psi_{c_*}(z)}
                 =z^{-1}+\sum_{k\ge1}a_k z^k,\qquad
       a_1=-\overline{c_*}/2,\qquad
       \sum_{k\ge1}k|a_k|^2\le1.                                      \tag{1}
$$
Here $\psi_{c_*}$ is the usual dynamical inverse Böttcher coordinate, with conjugation taken on the unit circle. Use (1) and the endpoint identities on the common full-measure set supplied by LandingPairs and [LandingRegular](LandingRegular.md). Only the inequality is needed in the area theorem.

Let
$$
  q_d(z)=z^{-1}+\sum_{1\le k<d}x_{k,d}z^k,\qquad
  q_d(e^{i\alpha_i})=q_d(e^{i\beta_i}) \quad(1\le i<d).
$$
The weighted error is
$$
      E_n(t)=\sum_{1\le k<d} \frac{k(d-k)}d |x_{k,d}-a_k|^2.           \tag{2}
$$

**Conclusions.** The system has a unique solution for every irrational $t/\pi$. For almost every $t$ there is a $\rho_t<1$ with $E_n(t)\le C_t \rho_t^n$. With $\mathbb E$ denoting uniform angular probability in $0\le t<2\pi$ and $N\ge2$,
$$
 \boxed{\displaystyle
      \frac1{N+1}\sum_{n=N}^{2N}\mathbb E E_n(t)
                           \le C\frac{\log^5(2N)}N .}                 \tag{3}
$$
In particular $-2$ times the arithmetic average of the first coefficients in this block converges to $\overline{c_*}$ in angular $L^2$, with squared error bounded by the same expression up to a constant. Section 10 gives a slower rate even for the supremum over single depths.

## 1. Positivity and uniqueness

For periodic $H^1$ functions, meaning first-order Sobolev here, define
$$
 B_d(f)=\sum_{k\in\mathbb Z} \frac{k(k-d)}d |f_k|^2
       =\frac{\|f'\|_2^2}d-\int \overline f\,(-i f')
                                      \frac{d\theta}{2\pi}.
$$
The second integral is real by periodicity. If $f$ matches on all pairs then $B_d(f)\ge0$. Indeed the arcs concatenate into $d$ loops of length $2\pi/d$, each traversed in increasing angle, by [LandingPairs §4](LandingPairs.md#4-image-area-and-equipotentials) at any height strictly between $r/2^{n+1}$ and $r/2^n$. Continuity at the joins gives periodic $H^1$ on each loop, without a jump term in its derivative. Both integrals split exactly. Each loop has only frequencies $k=dj$ in its angular-length coordinate, and $dj(j-1)\ge0$ for all integer $j$.

The homogeneous system gives a matched polynomial supported strictly in $0<k<d$, hence zero by strict negativity on that subspace. There are $d-1$ complex equations and as many unknowns, giving existence too. Positivity applied to $q_d$ yields
$$
      \sum_{1\le k<d}\frac{k(d-k)}d |x_{k,d}|^2\le 1+\frac1d,
          \qquad E_n(t)\le 5.                                        \tag{4}
$$
Both include $n=0$. In particular $|x_{1,d}-a_1|^2\le 2E_n(t)$. No positivity on the merely $H^{1/2+\delta}$ function $q_*$ is needed. The solution is measurable by the finite sign rule in LandingPairs and matrix inversion, with arbitrary zero data on discarded angles.

## 2. The correction inequality

Put $w_k=k(k-d)/d$, and consider $P(z)=\sum_{1\le k<d}y_k z^k$ with endpoint errors $\delta_i=P(\alpha_i)-P(\beta_i)$, suppressing the exponential in arguments. If an $H^1$ correction $V$ makes $P+V$ matched, positivity and the triangle inequality give
$$
 \begin{aligned}
 \sum_{1\le k<d}(-w_k)|y_k|^2
   &\le 2\sum_{k\in\mathbb Z}|w_k||V_k|^2 \\
   &\le 2\left(d^{-1}\|V'\|_2^2+\|V'\|_2\|V\|_2\right).              \tag{5}
 \end{aligned}
$$
Indeed the negative part of $B_d(P+V)$ in absolute value is at most the positive part coming solely from $V$. The zero weights at $0,d$ have no effect.

For minimum gap at least $\eta/d$ with $0<\eta\le1$, take tents of half-width $\eta/(3d)$, one at $\alpha_i$ with value $-\delta_i$ and zero at every other endpoint. Their interiors are disjoint. They give the bound $C\eta^{-1}\sum_i|\delta_i|^2$ on the left of (5). For almost every $t$ one can take $\eta=c_t/(n+1)^2$ by [Chords §3](Chords.md#3-pointwise-convergence). For $P=q_d-(z^{-1}+\sum_{1\le k<d}a_k z^k)$, one has $\delta_i=T(\alpha_i)-T(\beta_i)$ with $T=\sum_{k\ge d}a_kz^k$. A matching correction is thus minus an interpolant of $T$.

## 3. A stronger individual-depth estimate

Take $s=1/2+\delta\in(1/2,1)$ with $q_*\in H^s$. This holds almost everywhere by LandingRegular, with the exponent and norm allowed to depend on the angle. Every endpoint gap $I$ has length $\ell\le2\pi/d$ by the last rank. Write
$$
      [T]_{s,I}^2=\iint_{I\times I}
                   \frac{|T(u)-T(v)|^2}{|u-v|^{1+2s}}\,du\,dv.
$$
The interval estimate is $\operatorname{osc}_I T\le C_s\ell^{s-1/2}[T]_{s,I}$. Indeed the mean square about the average on every subinterval of length $h$ is bounded by $h^{2s-1}[T]_{s,I}^2$ by averaging differences. Compare the means on nested dyadic children down to the chosen point and sum the geometric series, using continuity at endpoints.

For $V$ the negative linear interpolant of $T$ on all gaps this gives
$$
       \|V'\|_2^2\le C_s (d/\eta)^{2-2s}\|T\|_{H^s}^2,\qquad
       \|V\|_2^2\le C_s d^{-2s}\|T\|_{H^s}^2.
$$
Sum $\ell^{-1}(\operatorname{osc}_I T)^2$ for the first estimate. Sum $\ell(\operatorname{osc}_I T)^2$ to bound $\|V+T\|_2^2$ for the second, and use the high-frequency support to bound $\|T\|_2^2$. The sum of the squared local seminorms is bounded by the global one by disjointness. Formula (5) gives
$$
       E_n(t)\le C_s d^{-2\delta}\eta^{-(1-2\delta)}
                            \|T\|_{H^s}^2.                            \tag{6}
$$
This proves exponential convergence almost everywhere. For $\eta$ taken as the minimum scaled gap capped at one,
$$
      \Pr\{\eta<u\}\le C(n+1)u\quad(0<u<1),
$$
since comparing ranks $l<k$ implies $\Delta_{k-l}<u$, where
$$
                  \Delta_p=\operatorname{dist}((2^p-1)t,\pi\mathbb Z).
$$
Consequently $\mathbb E\eta^{-(1-2\delta)}\le C_\delta(n+1)^{1-2\delta}$ by integrating the tail. The rest proves (3) without requiring the constants in (6) to be integrable.

## 4. Motion along the critical ray, with quantitative angular exceptions

Use $a_u=\Psi(e^{u+2it})$ for $u>0$ and $a_0=c_*$. This temporary subscript denotes a parameter, distinct from the coefficients $a_k$ in (1). We show that for some absolute $\beta>0$ and all large integers $p$, except for angular probability at most $C2^{-\beta p}$,
$$
        \sup_{0<u\le2^{-p}}
           |\psi_{c_*}(e^{u+2it})-c_*|\le 2^{-p/4},
        \quad
        \sup_{0<u\le2^{-p-1}}
           |\psi_{c_*}(e^{u+it})|\le 2^{-p/8}.                        \tag{7}
$$
The second assertion follows from the first by squaring. By doubling, the angle $2t$ has uniform law. We first prove the first estimate on $2^{-p-1}\le u\le 2^{-p}$.

**Starting points.** Write $P_i(a)=f_a^i(a)$ and $g_a$ for the dynamical Green function. We use the estimates of [HarmonicTip §3](HarmonicTip.md#3-a-test-for-large-times). For some fixed $0<\gamma<1$,
$$
        \Pr\{|P_i(c_*)|<r\}\le C r^\gamma,\qquad
        |g_a(z)-g_a(0)|\le C |z|^\gamma                              \tag{8}
$$
on the bounded disks in question, the first bound uniformly in $i$. Also
$$
  \mathbb E\left(\int_0^{2^{-p}}|\partial_u P_i(a_u)|\,du\right)^2
                       \le C2^{i-p} \qquad (0\le i\le p).             \tag{9}
$$
To see this, $P_i(\Psi(w))$ has leading power $w^{2^i}$ and only nonpositive powers after it. The sum of negative index magnitude times squared coefficient modulus is at most $2^i$, by Green's formula on inner equipotentials, as in HarmonicTip. Thus Parseval gives $\mathbb E|\partial_u P_i(a_u)|^2\le C(2^{2i}+2^i/u)$ for $0<u\le2^{-p}$. Integrate the square root and apply Minkowski. This proves (9), including control of the variation down to the radial limit.

Take $\sigma=1/48$, $r=2^{-\sigma p}$, and $\kappa=\gamma\sigma/2$. Except for angular probability $O(2^{-\beta p})$ for some $\beta>0$, one has
$$
       \min_{\substack{i<p\\2^{-p-1}\le u\le2^{-p}}}|P_i(a_u)|\ge r,
       \qquad \int_0^{2^{-p}}|\partial_v a_v|\,dv\le2^{-p/3}.         \tag{10}
$$
For $i\le(1-\kappa)p$ apply (9) with threshold $2^{-\kappa p/4}$ and (8) with twice that threshold. The sum of exception probabilities is exponentially small. For larger $i$, a failure forces
$$
       2^i u=g_{a_u}(P_i(a_u))\le u/2+C r^\gamma
$$
since $g_{a_u}(0)=u/2$. This contradicts $2^iu\ge 2^{-\kappa p-1}$ for large $p$. The length bound is (9) at $i=0$.

**Following one fixed exterior coordinate.** Fix any $u$ in this band. Along $0<v\le u$ put
$$
       z_i(v)=\psi_{a_v}\!\left(e^{2^i(u+2it)}\right),\quad 0\le i\le p.
$$
These are in the top inverse chart, because $2^i u>v/2$. In particular $z_i(u)=P_i(a_u)$ and $z_{i+1}=z_i^2+a_v$. Each is locally holomorphic in the parameter for fixed coordinate by the finite lift from high potential. All stay in a fixed disk by bounded potential and escape. The derivative with respect to the parameter of $z_p$ is bounded absolutely, since its coordinate potential lies in $[1/2,1]$ and parameter potential tends uniformly to zero here. For example by continuity of the parameter Green function a fixed neighborhood of all these parameters for large $p$ still has critical height below $1/4$. On that neighborhood the top inversion at these terminal coordinates is holomorphic and uniformly bounded by escape, so one can apply Cauchy.

As long as $|z_i(v)|\ge r/2$ for $i<p$, for any $0\le i<j\le p$ we have
$$
      |(f_{a_v}^{j-i})'(z_i(v))|^{-1}
                    \le C(p+1)^7 r^{-2}.                              \tag{11}
$$
Indeed $a_v$ is exterior, with no finite attracting cycle, so [Cubic](Cubic.md) gives $|(f_{a_v}^l)'(a_v)|\ge(l+1)^{-3}$ for all $l$. Apply the inverse alternative (3) of LandingRegular to this orbit segment, with radius $R=c_0 r^2(p+1)^{-7}$ for a small absolute $c_0>0$. Its proof there is independent of membership in $M$. Every $A_l$ is at most $C(p+1)^{7/2}$ for $l<p$, so the bad alternative is impossible since $\sqrt R A_l<r/2$. The full inverse image lies in an absolute bounded disk by escape from a sufficiently large disk containing all targets. Cauchy yields (11).

Denoting derivatives with respect to the parameter at fixed coordinates by dots, differentiate the recurrence and telescope to obtain
$$
       \dot z_i=
          \frac{\dot z_p}{(f_{a_v}^{p-i})'(z_i)}
              -\sum_{j=i+1}^p\frac1{(f_{a_v}^{j-i})'(z_i)}.
$$
Thus $|\dot z_i|\le C(p+1)^8 r^{-2}$. Integrating along the parameter path in (10) bounds the displacement by $C(p+1)^8 2^{-(1/3-2\sigma)p}$, which is less than $r/2$ and is $o(2^{-p/4})$. Starting at $v=u$, a first failure of $|z_i(v)|\ge r/2$ as $v$ decreases is therefore impossible. Send $v\downarrow0$ using continuity of the inverse at fixed positive potential. The bound on $|a_u-c_*|$ from (10) now proves (7) in the band. All estimates used the same exceptional set for every $u$ in that band. Summing over bands $p,p+1,\ldots$ proves (7) as stated.

## 5. A cutoff only polynomially beyond the interpolation degree

Fix $N$ large. In the rest all estimates will hold **simultaneously** for $N\le n\le2N$, outside one set of angular probability $O(N^{-4})$, apart from a single explicit spacing variable in §6. Fix $A>0$ large enough that $\gamma A>6$. By (8),
$$
          \min_{0\le i\le2N}|P_i(c_*)|\ge R_N:=N^{-A}
$$
outside such a set. Take a larger fixed $B$ with $\beta B>6$ and $B/4>2A+10$, and use (7) with $p=\lfloor B\log_2 N\rfloor$. Set $h=1/(dN^B)$ and
$$
 q_h(e^{i\theta})=\overline{\psi_{c_*}(e^{h+i\theta})}
              =e^h e^{-i\theta}+\sum_{k\ge1} a_k e^{-kh}e^{ik\theta}.
$$
For the full endpoint set $S_n$ we claim
$$
             \sum_{\alpha\in S_n}|q_h(\alpha)-q_*(\alpha)|^2
                       \le C N^{1+2A-B/4}\le C N^{-8}.               \tag{12}
$$

At rank $l\le n$, the image under $f_{c_*}^l$ of each radial point of height $0<u\le h$ has coordinate potential $2^l u\le1/(2 N^B)\le2^{-p-1}$ in direction $t$ or $t+\pi$. By (7) and oddness its modulus is $O(N^{-B/8})$, less than $R_N/2$. All critical values of $f_{c_*}^l$ lie in the list $P_0,\ldots,P_{l-1}$, hence every inverse branch $g$ over $B(0,R_N)$ is univalent on the whole disk. Their images are disjoint in $B(0,4)$, so $\sum_g|g'(0)|^2\le16/R_N^2$ by submean and area. This includes the identity when $l=0$.

The entire radial segment lies in a single such branch image by connectedness and its limiting point is $g(0)$. At height $h$ each branch is used at most twice, since for each of the two possible terminal directions all initial points are distinct by exterior injectivity. Koebe growth on the inner half disk bounds each displacement by $C|g'(0)|N^{-B/8}$. Square and sum over branches, then over the $n+1$ ranks to prove (12). No estimate for the pointwise modulus of continuity of the whole landing map is used in this cutoff.

## 6. Removing the loss from almost colliding endpoints

Here we need a spacing bound for only the first $O(\log N)$ differences, even when $n$ is of order $N$. We use the sign observation in [LandingPairs §3](LandingPairs.md#3-pair-directions-and-orientations).

Let $\epsilon_i=\operatorname{sgn}\sin((2^i-1)t)$ for $i\ge1$. Take $L=\lceil C_0\log(2N)\rceil$ for a large absolute $C_0$. With probability at least $1-O(N^{-4})$ the following property holds.
$$
  \#\{1\le i\le L:\epsilon_i\ne\epsilon_{p+i}\}\ge2
                     \qquad(1\le p\le 2N).                            \tag{13}
$$
Here is a proof to account for allowing one mismatch. Set $x=t/(2\pi)\bmod1$ with uniform binary digits. For a prescribed string of $L$ signs, the probability is at most $(5/8)^{\lfloor L/3\rfloor}$. Condition on the first three bits. Each of the constraints at $i=3,6,\ldots,3\lfloor L/3\rfloor$ requires $2^ix\bmod1$ to lie in an arc of length $5/8$ with endpoints on the eighth grid. Indeed the half-circle selected by the sign is translated by $x$ and we enlarge it over the conditioned cell. These are necessary constraints on disjoint triples of fresh bits.

For $p\le L/8$, the first $L$ signs of a failure of (13) are specified by the initial $p$ signs and the position of the possible mismatch. Their probability is at most $(L+1)2^{L/8}(5/8)^{\lfloor L/3\rfloor}$, exponentially small in $L$. For $p>L/8$, let $b=\lfloor L/20\rfloor$. Except on dyadic cells of total length $O(2^{b-p})$, the first $p$ digits determine $\epsilon_i$ for $i\le b$, since the $i$th sign changes at most $2^{i+1}$ times. Condition on such a cell. Among constraints on $\epsilon_{p+i}$ at $i=3,6,\ldots,3\lfloor b/3\rfloor$, at most one may fail. The same independent triple bound gives probability at most $(1+b)(5/8)^{\lfloor b/3\rfloor-1}$. This is again exponentially small in $L$. A union bound over $p$ proves (13).

Define the one remaining spacing variable
$$
            \sigma(t)=\tfrac14\min(1,\Delta_1,\ldots,\Delta_L),
       \qquad \Pr\{\sigma<u\}\le C L u\quad(u>0).                     \tag{14}
$$
Unlike the individual minimum endpoint gap this variable is shared by the whole block. Call a gap between two consecutive endpoints short when its angular length is $<\sigma/d$. Call a pair at rank $l$ old if $n-l\ge L$, recent otherwise.

For a point in an open angular gap, assign the sign word
$$
  \left(\operatorname{sgn}\sin(2^j\theta-t)\right)_{0\le j\le n}.
$$
This word is constant throughout that gap. Each rank-$l$ pair has just two incident words, differing only at bit $l$. Indeed both endpoints have the same prefix of length $l$ by the sign rule, their tails after that bit are the identical string $(\epsilon_1,\ldots,\epsilon_{n-l})$, and the bit at $l$ flips across either endpoint. The prefix and the rank determine the pair uniquely. These facts have the following consequences under (13).

* Two distinct old pairs cannot share an incident word. For different tail lengths, the first $L$ symbols of the shorter tail agree with the corresponding shift of the longer, violating (13). For equal lengths both prefixes agree at that word, giving the same pair.
* A short gap cannot join two recent pairs. Endpoints in the same rank are separated by at least $2\pi/d$. For distinct recent ranks $l<k$, a short gap would give $\Delta_{k-l}\le 2^k\sigma/d\le\sigma/2$ with $k-l\le L$, contrary to (14). In particular every short gap joins one recent pair and one old pair.
* A recent pair can have short gaps to **at most one** old pair. Indeed the old incident words at the two possible contacts coincide or differ at just the bit of the recent pair. For old tails of different lengths this gives at most one mismatch in the first $L$ letters of the shorter against the corresponding shift, excluded by (13). At equal old rank the old prefixes are identical, because the potentially different bit is after that prefix. This again means the same old pair.
* There cannot be two short gaps between the same recent and old pairs. They would have to use distinct endpoints on both pairs by the same-rank spacing. For a pair at rank $l$ the endpoint difference modulo $2\pi$ is an odd multiple of $\pi/2^l$, since the two endpoints have opposite directions after $l$ doublings by the sign rule. For $l<k$ these possible differences at ranks $l,k$, in either orientation, differ by at least $\pi/2^k\ge 2\pi/d$ on the circle, by parity. Two short gaps would put those differences within $2\sigma/d$.

Thus one can prescribe endpoint corrections with differences $-\delta_i$ on the pairs **and zero differences on all short gaps**, with
$$
                         \sum_{\alpha\in S_n}|V(\alpha)|^2
                                       \le C\sum_i|\delta_i|^2.
$$
First assign the old pairs values $-\delta_i,0$. For any linked recent pair assign the linked endpoint the value of its old neighbor, and assign its other value to attain the desired difference. Treat unlinked recent pairs independently. An old pair participates at most four times since each of its two endpoints has two incident gaps. This proves the square bound.

Interpolate these corrected values linearly on the gaps. The derivative vanishes on the short gaps and all gaps have length at most $2\pi/d$. Therefore
$$
       \|V'\|_2^2\le C(d/\sigma)\sum_i|\delta_i|^2,\qquad
       \|V\|_2^2\le C d^{-1}\sum_i|\delta_i|^2 .
$$
By (5) our new stability estimate for any $P$ as in §2 is
$$
              \sum_{1\le k<d}(-w_k)|y_k|^2
                       \le C\sigma(t)^{-1}\sum_i|\delta_i|^2.        \tag{15}
$$
This argument uses neither a lower bound on any old-to-recent gap nor any special cancellation of the errors.

## 7. Sampling a finite range of high frequencies

On one more event of probability at least $1-O(N^{-4})$ we can require $\Delta_i\ge N^{-6}$ for all $1\le i\le2N$, by the union bound. Increase $C_0$ if needed. Each interval of length $1/d$ now contains at most $L+1$ endpoints. Indeed there is at most one per recent rank, and at most one old endpoint in the whole interval. For two old ranks $l<k$, their distance is at least $2^{-k}\Delta_{k-l}\ge2^{L+1}N^{-6}/d>1/d$. Distinct endpoints of one rank are spaced by at least $2\pi/d$.

For any trigonometric polynomial $F$ of degree at most $M$ with $M\ge d$, this gives
$$
            \sum_{\alpha\in S_n}|F(\alpha)|^2\le C L M\|F\|_2^2.    \tag{16}
$$
Indeed take an interval of length $1/M$ centered at each sample. Averaging the fundamental theorem of calculus on it and using Cauchy–Schwarz bounds the squared point value by $C(M\int |F|^2+M^{-1}\int |F'|^2)$ on that interval. Sum by the overlap bound and use Parseval for $F'$.

Now put $Q_{<d}=z^{-1}+\sum_{1\le k<d}a_kz^k$. Use (16) first on the part of $q_h-Q_{<d}$ below degree $d$, where $h$ is as in §5. Its squared $L^2$ norm is at most $C h^2 d$ by $|1-e^{-kh}|\le kh$ and (1), including the change to $e^h z^{-1}$. Thus this part costs at most $C L N^{-2B}$ in squared samples. For the part with $D\le k<2D$, $D=2^j d$ and $j\ge0$, the squared sample cost is at most
$$
              C L e^{-2Dh}\sum_{D\le k<2D}k|a_k|^2.
$$
There are $O_B(\log(2N))$ such blocks with $D\le dN^{B+1}$. Sum their sample norms by Cauchy–Schwarz over those blocks. The remaining norms have sum at most $C\sqrt L e^{-N}$ by (1) and geometric summation of the exponential factors. Together with (12) these estimates give
$$
  \sum_{\alpha\in S_n}|Q_{<d}(\alpha)-q_*(\alpha)|^2
    \le C\left(N^{-8}+\log^2(2N)\,H_n(t)\right),
  \qquad H_n(t)=\sum_{d\le k\le d N^{B+2}} k|a_k|^2 .               \tag{17}
$$
Integer limits in these inequalities are understood by including only integer indices in the indicated intervals. Constants can depend on the fixed $A,B,C_0$. In particular we can and do take $B$ larger than ten.

## 8. Summing over depths first

Apply (15) to $P=q_d-Q_{<d}$. Since $q_d$ and $q_*$ both match, the sum of squared pair errors is at most twice the left side of (17). All the good conditions of §§5–7 hold simultaneously for the whole block, with total excluded probability $O(N^{-4})$. Consequently
$$
              E_n(t)\le C\sigma(t)^{-1}
                          \bigl(N^{-8}+\log^2(2N)H_n(t)\bigr).
$$
At a fixed $t$ the coefficients $a_k$ are **the same for every depth**. Since each $k$ occurs in at most $C_B\log(2N)$ of the windows defining $H_n$,
$$
                     \sum_{n=N}^{2N}H_n(t)\le C_B\log(2N)
$$
by (1). The average of $E_n(t)$ on the good set is therefore bounded by
$$
           \min\left(5,\frac{C\log^3(2N)}{N\,\sigma(t)}\right).        \tag{18}
$$
The constant five comes from (4), which holds even on the exceptional set up to null sets. For $0<u<1$, integration of (14) gives
$$
             \mathbb E\min(1,u/\sigma)
                       \le C L u(1+\log(1/u)).
$$
For instance split at $\sigma=u$, then sum over dyadic bands up to one. Use this with $u$ a constant times $\log^3(2N)/N$ for sufficiently large $N$. The excluded set costs $O(N^{-4})$, proving (3) after enlarging the constant for small $N$. We have needed neither independence between the spacing and the landing map nor a uniform modulus of continuity for the landing map.

## 9. Consequence for a single sequence of area sums

Write $\Psi(w)=w-1/2+\sum_{j\ge1} b_jw^{-j}$ for the standard parameter exterior inverse. Define
$$
   Z_N(t)=-\frac2{N+1}\sum_{n=N}^{2N}x_{1,2^{n+1}}(t),\qquad
   \widetilde b_{j,N}=\int_0^{2\pi}Z_N(t)e^{-2ijt}\frac{dt}{2\pi}.
$$
Then $Z(t)=\overline{\Psi(e^{2it})}$ has coefficient $\bar b_j$ at frequency $2j$. Therefore (3), Jensen and Parseval give
$$
   \sum_{j\ge1}|\widetilde b_{j,N}-\bar b_j|^2
                \le\|Z_N-Z\|_2^2\le C\log^5(2N)/N .
$$
For $K\ge1$ put $A_K=1-\sum_{j=1}^K j|b_j|^2$ and
$\widetilde A_{K,N}=1-\sum_{j=1}^K j|\widetilde b_{j,N}|^2$. By the area theorem $\sum j|b_j|^2\le1$. The triangle inequality in weighted norm gives
$$
 \boxed{\displaystyle
     |\widetilde A_{K,N}-A_K|
          \le C\left(\sqrt{K/N}\log^{5/2}(2N)
                         +(K/N)\log^5(2N)\right).}                   \tag{19}
$$
One can take $N=K^2$ for $K\ge2$. Then $\widetilde A_{K,K^2}\to m(M)$ with normalized planar area $m=dA/\pi$. The error relative to $A_K$ is $O(K^{-1/2}\log^{5/2}(2K))$. Equivalently, for $T_l=\widetilde A_{2^l,4^l}$ at $l\ge1$ one has
$$
        m(M)=T_1+\sum_{l\ge1}(T_{l+1}-T_l)
$$
with absolute convergence, because $A_{2^l}$ is monotone bounded and the errors in (19) are summable in $l$. The bounds are asymptotic with absolute constants. They give **no** rate for the ordinary area theorem tail $\sum_{j>K}j|b_j|^2$.

At each fixed depth the angular integrals defining the coefficients can also be expressed by finite elementary terms. Partition $[0,2\pi]$ at the finitely many resonances $(2^i-1)t\in\pi\mathbb Z$ for $1\le i\le n$, adding both endpoints. For a rank-$l$ direction $(t+\pi p)/2^l$, a tie in an earlier sign at $j<l$ forces $(2^{l-j}-1)t\in\pi\mathbb Z$. Thus the sign labels and all pairings are constant on each open interval. With $v=e^{it/2^n}$ each endpoint coordinate is a root of unity times $v^{2^{n-l}}$. Cramer's rule gives a rational function of $v$ over a cyclotomic field, since the determinant is nonzero for irrational angles. Any apparent poles on the closed integration arc are removable after cancellation by the uniform bound on $x_{1,d}$ from (4), also when approached from just one side. The Fourier factor and $dt=2^n\,dv/(i v)$ preserve rationality. Integrate by partial fractions with algebraic poles and algebraic endpoints, taking logarithms by continuous determination along the arc. Equivalently track an integer multiple of $2\pi i$ in each logarithm by splitting at intersections with a chosen cut. This does not collapse the infinite summation to a finite closed expression.


## 10. An explicit integrated bound even at a single depth

There is also a quantitative bound **without averaging depths**. In fact the following holds for the supremum over all later depths,
$$
 \boxed{\displaystyle
              \mathbb E\left[\sup_{n\ge N} E_n(t)\right]
                       \le C N^{-1/7}\log^{13}(2N).}                   \tag{20}
$$
It is slower than (3). The main extra observation is that (3) of LandingRegular controls the area of a pullback of **any** small set independently of the pullback length, once short returns to the critical point are bounded. We apply this to a small earlier collar, bypassing the dependence of its fixed block length on the expansion constants.

### 10.1. A linear harmonic return bound

We will use the strengthening
$$
                 \Pr\{|P_j(c_*)|<v\}\le C v
                       \qquad(j\ge0,\ v>0).                           \tag{21}
$$
This follows by refining the orbit comparison in [AtOne](AtOne.md#uniform-harmonic-measure-of-critical-returns). Suppose $P_j(b)=y$, $|y|=2v\ll1$. Then $|b|\le2$ and all $P_i(b)$ for $0\le i\le j$ have modulus at most two by escape. Form the periodic reference sequence $b,P_1(b),\ldots,P_j(b),b,\ldots$ of length $j+1$. Its error under one step of $f_b$ is zero except at the cyclic join, where it is $|y|^2$. Start an actual orbit at $f_b(y)=b+y^2$. Its deviation $u_i$ from the reference sequence at step $i$ satisfies
$$
                 u_0=\epsilon:=|y|^2,\qquad
                 u_{i+1}\le 4u_i+u_i^2+\epsilon .
$$
For $4^i\epsilon\le1$ we have $u_i\le2\cdot4^i\epsilon$. Indeed unroll the recurrence under the inductive hypothesis at all earlier steps. After division by $4^i\epsilon$, the linear and constant terms contribute at most $1+1/3$ and the quadratic terms at most $\sum_{k<i}4^k\epsilon\le1/3$. Hence the orbit of $f_b(y)$ stays in the disk of radius four up to $k=\lfloor\log_4(1/\epsilon)\rfloor$, giving
$$
           2^j G(b)=g_b(y)=\tfrac12 g_b(f_b(y))
                                \le C 2^{-k}\le C|y|.
$$
Here $G(b)=g_b(b)$. The uniform bound for $g_b$ on these fixed disks follows by escape estimates. Summing over the $2^j$ roots with multiplicities gives $O(v)$ for their total Green value.

For completeness, at the exterior parameter level $\Psi(e^{h+2it})$ the angular mean of the logarithm of the distance to $b$ is $\max(h,G(b))$ by Jensen. Factor $P_j-y$ and subtract the corresponding formula for $P_j$, whose roots all have zero Green value. Average $y$ over $|y|=2v$. This gives
$$
  \mathbb E\log^+\frac{2v}{|P_j(\Psi(e^{h+2it}))|}
       =\operatorname{avg}_{|y|=2v}\sum_{P_j(b)=y}(G(b)-h)_+
       \le C v .
$$
For fixed $j,h$ one can use Tonelli on each logarithm subtracted from a common upper bound, exactly as in HarmonicTip §3. Fatou as $h\downarrow0$ and the threshold $\log 2$ give (21). The square in the error at the periodic join is essential for this linear estimate.

### 10.2. Bounds uniform through the desired range of depths

Return to $c=c_*$, $f=f_c$, $g=g_c$ and normalized area $\mathfrak m=dA/\pi$. Use the quantities $A_j,W_j$ of LandingRegular and write $S=1+\sum_j W_j$. For each $j$,
$$
          \Pr\{|D_j(c)|<2^{j/20}\}\le C 2^{-\beta_1 j}
$$
for some fixed $\beta_1>0$. For $l=\lfloor15j/16\rfloor$ use the good angles from [HarmonicTip §3](HarmonicTip.md#3-a-test-for-large-times), outside a set of probability $O(2^{-\beta' j})$. With $c'=\Psi(e^{2^{-j}+2it})$ there one has $|P'_j(c')|\ge c_1 2^{j/3}$ and $D_l(c)/D_l(c')=1+o(1)$ uniformly. At $c'$ there is also no finite attracting cycle, so
$$
 |P'_j(c')|\le |D_j(c')|\sum_{i\le j}(i+1)^3,\qquad
 |D_l(c')|\ge12^{-(j-l)} |D_j(c')|.
$$
The second bound uses the common upper bound $|2P_i(c')|<12$ for $i<j$ from the same argument. Since $1/3-(\log_2 12)/16>1/20$, this gives $|D_l(c)|\ge 2^{l/20}$ for all sufficiently large $l$ on these good angles.
Every sufficiently large $l$ occurs at some $j$ of comparable size. This proves the claimed bound at every index, regardless of any earlier failures of the expansion estimate.

For large $N$ take $J=\lceil C_1\log(2N)\rceil$ for a sufficiently large fixed $C_1$. By the displayed bound and (21), outside probability $O(N^{-4}+N^{-1/7}\log(2N))$,
$$
 \begin{array}{ll}
 |D_j|\ge 2^{j/20},\quad |P_j|\ge2^{-j/160} & (j>J),\\
 |P_j|\ge N^{-1/7} & (0\le j\le J).
 \end{array}                                                         \tag{22}
$$
At early times the cubic bound $|D_j|\ge(j+1)^{-3}$ applies on the parameter boundary. At late times $A_j\le 2(j+2)^2 2^{-j/40}$ and $W_j\le2(j+2)^2 2^{-j/80}$. Increasing $C_1$ once, (22) therefore implies
$$
         S\le C N^{2/7}\log^{9/2}(2N)\le C N,\qquad
         \sum_{j>J}A_j\le N^{-16},\qquad
         \sum_j A_j^2\le C\log^8(2N).                                 \tag{23}
$$

For $U_i=f^{-i}B(0,4)$ put
$$
       V_i(v)=\mathfrak m\{z\in U_i:|f^i z|\le v\}.
$$
For $v\le1$ this is the same as in LandingRegular. First $V_i(v)\le C S^4 v$ uniformly in $i,v$. Indeed use its (5), $X_i\le16$, $r_0=(36S)^{-4}$ and induction. Above $r_0$ use $V_i\le16$, and below $r_0$ the bad radii have sum at most $v/4$ while the good cost is at most $64v$. The restriction to $U_i$ keeps the bound true for $v>1$ too.

Improve this estimate by using the **fixed** inverse radius $R_0=N^{-1/7}/4$ for $v\le R_0$. An obstruction must have $|P_j|\le v+2R_0\le3 R_0<N^{-1/7}$, hence $j>J$. By (3) and (4) of LandingRegular the good cost is at most $64R_0^{-2}v^2$ and the bad cost at most $C S^4\sqrt{R_0}\sum_{j>J} A_j$. Consequently, for all $v>0$ and every $i$,
$$
                  V_i(v)\le C\bigl(N^{2/7}v^2+N^{-12}\bigr),          \tag{24}
$$
using the trivial $16$ bound when $v>R_0$.

Now for an arbitrary measurable $E\subset B(0,3)$, $0\le l\le3N$ and $0<R\le1$, apply the same inverse alternative at radius $R$. Points of $f^{-l} E$ belong to $U_i$ for all $i\le l$, so (24) gives
$$
 \begin{aligned}
       \mathfrak m(f^{-l}E)
          &\le64 R^{-2}\mathfrak m(E)+
                       \sum_{j<l}V_{l-1-j}(\sqrt R A_j)\\
          &\le C\left(R^{-2}\mathfrak m(E)
                 +N^{2/7}R\log^8(2N)+N^{-11}\right).
 \end{aligned}                                                       \tag{25}
$$
In particular $R=N^{-3/7}$ gives a bound $C N^{-1/7}\log^8(2N)$ whenever $\mathfrak m(E)\le 10/N$.

### 10.3. Application to dynamical collars and the Fourier band

For $j\ge2$ let $F_j=\{2^{-j-1}<g<2^{-j}\}$. All these disjoint collars lie in $B(0,3)$ because $|z|\ge3$ gives $g(z)\ge\log(|z|/2)>1/4$ by escape. Moreover $F_j=f^{-(j-i)}F_i$ for $2\le i\le j$. Among $F_2,\ldots,F_{N+1}$ one has area at most $9/N$. Pull back that particular collar by (25) to obtain
$$
          \mathfrak m(F_j)\le C N^{-1/7}\log^8(2N)
                          \quad (N+1\le j\le3N).                     \tag{26}
$$
The selected earlier collar can depend on $c$. By Green's area formula with $h=2^{-j}$,
$$
 \mathfrak m(F_j)=e^{2h}-e^h+
                  \sum_{k\ge1}k|a_k|^2(e^{-kh}-e^{-2kh}).
$$
Thus $\sum_{2^j\le k<2^{j+1}}k|a_k|^2\le C\mathfrak m(F_j)$ by positivity and a fixed lower bound for the multiplier in this band. For $N\le n\le2N$, all dyadic bands in $H_n$ of (17) are contained in the index range of (26) for sufficiently large $N$, since the upper index is at most $2N+1+(B+2)\log_2 N$. This gives
$$
                  H_n(t)\le C N^{-1/7}\log^9(2N).
$$
Applying (15), (17) and (4) now bounds the supremum of $E_n$ over the block by
$$
              \min\left(5,\frac{C\log^{11}(2N)}
                                  {N^{1/7}\sigma(t)}\right)
$$
on the good set. Integrating as in §8, and paying $5$ times the excluded probability from (22) and §§5–7, proves (20) for $\sup_{N\le n\le2N}$. Sum that estimate over the dyadic blocks starting at $N,2N,4N,\ldots$ to obtain (20) as stated.

Consequently (19) also holds with $Z_N(t)=-2x_{1,2^{N+1}}(t)$ at one depth, replacing $\log^5(2N)/N$ there by $N^{-1/7}\log^{13}(2N)$ in the squared norm estimate, for example with $N=K^{14}$. The averaged construction remains faster for this comparison.



## 11. The block rate in operator norm for growing Faber matrices

The scalar proof of (3) also controls arbitrary linear combinations with a polynomially growing number of incoming modes, with no dimension factor in the bound. For $j\ge1$ write
$$
   q_{d,j}(z)=z^{-j}+\sum_{k=1}^{d-1}x_{k,d,j} z^k
$$
for the unique matched interpolant, $F_j=F_{j,c_*}$ for the normalized dynamical Faber polynomials, and
$$
   F_j(\psi_{c_*}(w))=w^j+\sum_{k\ge1} b_{j,k}w^{-k},\qquad
   M_{k,j}=\sqrt{k/j}\,\overline{b_{j,k}},\qquad
   M_{d;k,j}=\sqrt{k/j}\,x_{k,d,j}.
$$
Thus $M$ is the conjugated dynamical Grunsky matrix in the normalization of [Chords](Chords.md). Let $P_s$ retain the first $s$ coordinates. For any fixed $\nu>0$ choose $K=\lfloor N^\nu\rfloor$, and for $N\le n\le2N$ let
$$
         D_n=\operatorname{diag}_{k<d}\!\sqrt{1-k/d}\,
                                      (M_d-P_{d-1} M) P_K .
$$
Then
$$
 \boxed{\displaystyle
  \mathbb E\left\|\frac1{N+1}\sum_{n=N}^{2N}D_n^*D_n\right\|_{\rm op}
                   \le C_\nu\frac{\log^5(2N)}N .}                    \tag{27}
$$
In particular
$$
    \mathbb E\left\|\left(
             \frac1{N+1}\sum_{n=N}^{2N}P_{2^N}M_d-P_{2^N}M
                 \right)P_K\right\|_{\rm op}^2
                   \le 2 C_\nu\frac{\log^5(2N)}N                      \tag{28}
$$
by convexity of the squared vector norm and $1-k/d\ge1/2$ on these output rows.

To check (27), for a unit vector $v\in\mathbb C^K$ use the incoming polynomial
$\sum_{j\le K}v_j z^{-j}/\sqrt j$ and the true matched trace
$$
       q_{*,v}(e^{i\theta})
          =\sum_{j\le K} \frac{v_j}{\sqrt j}
                           \overline{F_j(\psi_{c_*}(e^{i\theta}))}.
$$
Its positive coefficients $a_{k,v}$ satisfy $\sqrt{k}a_{k,v}=(Mv)_k$ and $\sum k|a_{k,v}|^2\le1$. The latter follows by Green on the interior of dynamical equipotentials applied to the polynomial $\sum\bar v_j F_j/\sqrt j$, then decreasing the height to zero. The matched polynomial is $\sum v_j q_{d,j}/\sqrt j$. Positivity gives its outgoing weighted norm squared at most $\sum (1+j/d)|v_j|^2\le1+K/d$, bounded by two for large $N$. Thus $\|D_n v\|^2\le6$ for every unit vector at every such angle.

It remains to check the approximation at height $h=1/(dN^B)$ in §§5 and 7. Increase $B$ by a fixed amount depending on $\nu$. The displacement of each dynamical endpoint on the good set of §5 is at most $C N^{A-B/8}$, by the single-branch Koebe estimate there. On the segment between the boundary value and that height the dynamical Green function is at most $C N^{\gamma(A-B/8)}$ by the uniform Hölder estimate of HarmonicTip §3 on bounded disks. Choose $B$ so this is at most $1/K$. For $g(z)\le1/K$ and $j\le K$, the Faber contour formula and integration by parts give
$$
    F_j'(z)=\frac{j}{2\pi i}\int_{|w|=e^{2/K}}
                         \frac{w^{j-1}}{\psi_{c_*}(w)-z}\,dw,
           \qquad |F_j'(z)|\le C j K^{1/\gamma}.
$$
Indeed $F_j$ is the polynomial part of the $j$th power of the forward Böttcher coordinate at infinity, so the Cauchy integral on a large circle gives the Faber formula, and the contour can be deformed to the indicated equipotential. The denominator bound follows since the two potentials differ by at least $1/K$ and the points lie in a fixed disk. Cauchy–Schwarz gives $C K^{1+1/\gamma}$ as a bound on the derivative of the whole polynomial before conjugation. The squared endpoint cost of (12) is therefore at most $C K^{2+2/\gamma}N^{1+2A-B/4}$, still at most $C N^{-8}$ for sufficiently large fixed $B$.

For (16)–(17) the low-frequency change in the incoming coefficients costs
$$
             \sum_{j\le K}|v_j|^2(e^{jh}-1)^2/j
                         \le C K h^2\le C d h^2 ,
$$
and the remaining argument is identical with $a_k$ replaced by $a_{k,v}$. All angular conditions and estimates are now simultaneous over $v$. At each $t$, fix $v$ while summing the depths first, obtaining (18) for $\frac1{N+1}\sum\|D_n v\|^2$ with the cap six and constants depending only on $\nu$. This right side is independent of $v$, so take the supremum over unit vectors before integration. This gives (27), including for vectors chosen as a function of $t$.
