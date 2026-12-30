# An exponential bound for the total escape of the derivative roots

Informal proof for review, 30 December 2026. Use the [weighted derivatives](ClockSheets.md)
$$
 \begin{gathered}
 f_c(z)=z^2+c,\quad P_j(c)=f_c^j(c),\quad d=2^n,\qquad
 D_j(c)=(f_c^j)'(c)=\prod_{0\le i<j} 2P_i(c),\\
 S_n(t,c)=\sum_{j=0}^n t^j/D_j(c),\qquad Q_n(t,c)=D_n(c)S_n(t,c).
 \end{gathered}
$$
Here $D_j$ is a spatial derivative, whereas $Q_n(1,c)=P_n'(c)$ differentiates in the parameter. Write $G$ for the Green function of $M$ extended by zero, $\Psi=\Phi^{-1}$ for its exterior inverse and $\mu_s$ for the law of $\Psi(e^{s+i\theta})$ in uniform angle, including the radial law $\mu=\mu_0$.

We prove, counting roots with multiplicity,
$$
 \boxed{\displaystyle
   \sup_{|t|\le1}\sum_{Q_n(t,\alpha)=0}G(\alpha)\le d^{-1+o(1)}.}       \tag{1}
$$
Even roots which escape at or near time one have exponentially small **total** Green function. In particular their number at height at least $\varepsilon/d$ is at most $\varepsilon^{-1}d^{o(1)}$. For the ordinary derivative we also prove
$$
 \boxed{\displaystyle
    \max_{P_n'(\alpha)=0} dG(\alpha)\ \longrightarrow\ 0 .}            \tag{2}
$$
The proof of (1) first obtains the exponent $-1/4$ and then uses [slow expansion](SlowExpansion.md) for the stronger bound. For both conclusions one can replace $P_n'$ by $(cP_n)'$ or take either at any uniformly bounded target. Estimate (1) tolerates much larger changes, specified in §3. No exceptional-area input is needed.

The average of $\log |P_n'|$ in $\mu$ is therefore $\log d+O(d^{-1+o(1)})$. The error for the [area problem](AngularEntropy.md) involves different averages. In §5 we locate the distinction and give a test for the remaining loss.

## 1. Inverse products on the exterior

For $0<q<\infty$ we have, with $b_q>0$,
$$
 \sup_{s\ge0}\int |D_j|^{-q}d\mu_s\le C_q e^{-b_q j}.                \tag{3}
$$
More precisely the right hand side can be taken to be $2^{-j/4+o(j)}$ for each $q\ge1/2$, and $C_q 2^{(-q+Cq^2)j}$ for small $q>0$ with absolute $C$.

Use the [cubic bound](Cubic.md) on every exterior circle and on $\partial M$, where no attracting cycle is possible. The function $1/D_j(\Psi(w))$ is holomorphic on the exterior including infinity, bounded by $(j+1)^3$, with the indicated radial values. Thus it suffices by subharmonicity to estimate its boundary moment.

Take $j\le m\le 2j$, $u=2^{-m}$ and $|w|=e^u$. As in [the comparison at centers](CenterMeans.md#3-exponential-growth-of-parameter-derivatives),
$$
 P_m(\Psi(w))=w^{2^m}+E_m(w),\qquad |E_m|\le3\quad(|w|>1)
$$
by the Böttcher product at infinity and the maximum principle. On the chosen circle Schwarz–Pick gives $|E_m'|\le3/(|w|^2-1)<3\cdot2^{m-1}$, whereas the derivative of the first term has modulus $(e+o(1))2^m$. Since $|S_m(1,\cdot)|\le(m+1)^4$ by the cubic bound, this gives
$$
        |1/D_j(\Psi(w))|
         \le C m^4\,4^{m-j}2^{-m}|\Psi'(w)|.                       \tag{3a}
$$
Indeed $D_m S_m(1,\cdot)=P_m'$ and the product of the factors in $D_m/D_j$ is at most $C4^{m-j}$. To see this, $|c|=|\Psi(w)|\le2e^u$ by the exterior maximum principle for $\Psi(w)/w$. Whenever $|z|\ge R=2e^u$ we have $|f_c(z)|\ge |z|^2/R$. Thus $|P_i(c)|\le R\exp(2^iu)$ and the extra factors have bounded product.

Write $F_s=1/D_j(\Psi(e^{s+i\theta}))$. For any $x>0$ one has
$$
    \Pr(|F_0|>x)\le \Pr(|F_u|>x/2)+C2^{j-m}.                      \tag{3b}
$$
Compose $F_s$ with a smooth radial cutoff from zero to one between $x/2$ and $x$. The squared $L^2$ change between $s=0$ and $s=u$ is bounded by $u$ times the Dirichlet integral by Cauchy–Schwarz on each radius in log coordinates. The latter integral is at most $C2^j$ by change of variables with multiplicity and scale invariance of the cutoff energy. This proves (3b), taking radial limits if necessary.

By Parseval and the area theorem $\mathbb E|\Psi'(w)|^2\le C2^m$. With $h=m-j$, (3a) and (3b) give
$$
       \Pr(|F_0|>x)\le C(j^8 x^{-2}2^{3h-j}+2^{-h}).
$$
Take $h=\lfloor j/4+(\log_2 x)/2\rfloor$ for $2^{-j/2}\le x\le(j+1)^3$ and large $j$. This gives a bound $C j^8 2^{-j/4}x^{-1/2}$. Outside this interval the same bound holds by triviality and the cubic estimate. Integrating up to the cubic cutoff proves the assertion for $q\ge1/2$, splitting at $2^{-j/2}$ in the endpoint case. Smaller positive moments follow by Hölder.

For the sharper small-$q$ estimate, integrate (3b) instead with $h=\lceil qj\rceil$. The additive error costs $O_q((j+1)^{3q}2^{-h})$. The local distortion argument in [CenterMeans §5.1](CenterMeans.md#51-near-full-growth-on-most-centers) gives $\mathbb E|\Psi'(w)|^q\le C2^{Cq^2m}$ for all sufficiently small $q>0$. Using (3a) yields the claimed exponent after absorbing polynomial factors.

## 2. A uniform reciprocal estimate in angle

On the exterior put $T(t,c)=\sum_{j\ge0} t^j/D_j(c)$. We claim
$$
 \sup_{s>0}\left\|\max_{|t|\le1}|1/T(t,c)|\right\|_{L^p(\mu_s)}
                      <\infty\qquad(1\le p<\infty).                \tag{4}
$$
The series converges locally uniformly there by escape. It has no zeros for $|t|\le1$. Indeed this holds on every sufficiently small positive height circle by [ReciprocalBounds (3)](ReciprocalBounds.md). On the exterior of such a circle the zero count is unchanged along the time segment from zero by the argument principle, and $T(0,c)=T(t,\infty)=1$.

Let $X_s=\Psi(e^{s+i\theta})$ and use the same angle at all heights. For $0\le s\le u\le 2^{-l}$,
$$
 \left\|\max_{|t|\le1}|T(t,X_u)-T(t,X_s)|\right\|_p
                         \le C_p e^{-\epsilon_p l}.                \tag{5}
$$
At zero height take the series, absolutely convergent almost surely by (3). The terms with $j>l/2$ cost exponentially little by (3). For $1\le j\le l/2$ the function $w\mapsto 1/D_j(\Psi(w))$ has Dirichlet integral at most $2^j(j+1)^6$ with $dm=dA/\pi$. Its image is bounded by the cubic estimate and its multiplicity by $2^j$. For Laurent coefficients $h_k$ at $w^{-k}$ this integral is $\sum k|h_k|^2$. By Parseval the $L^2$ change of the term is at most $(2^{j-l}(j+1)^6)^{1/2}$, since $(e^{-ks}-e^{-ku})^2\le k2^{-l}$. Interpolating with the polynomial supremum bound, or using $L^2$ directly for $p\le2$, proves (5).

Take $s=2^{-l-1}$ and $u=2^{-l}$. At both heights the reciprocals are bounded pointwise by $\exp(C\log^2(l+2))$ on the time disk by [ReciprocalBounds (3)](ReciprocalBounds.md). In (5) passing to reciprocals preserves exponential decay. Summing proves (4) at the dyadic heights, starting with any one sufficiently small height. For circles outside any of these use monotonicity of circular means for the subharmonic function $\max_{|t|\le1}|1/T(t,\Psi(w))|^p$ after inversion. The same dyadic estimate gives boundary convergence in every finite $L^p$, and $T(t,X_0)$ is almost surely nonzero for every $|t|\le1$ by uniform convergence on a common subsequence.

## 3. Applying Jensen with a perturbation

Let $A$ be monic with all its roots in $M^\circ$, allowing $A=1$, and let $B$ be a polynomial with
$$
      \deg B\le d-1+\deg A,\qquad
             \max_{\partial M}|B/A|\le C_0 d^{1-\sigma} .
$$
Here $0<\sigma\le1$ and $C_0$ are fixed. Both polynomials may depend on $n$. Then (1) holds for the zeros of
$$
        H(c)= A(c)Q_n(t,c)+B(c),\qquad |t|\le1,                    \tag{6}
$$
with right side $C e^{-bn}$, where $C,b>0$ depend only on $\sigma,C_0$. When $\sigma=1$ we first prove the rate $d^{-1/4+o(1)}$ and then recover (1) in full. For instance take $A=c$, $B=kP_n-v$ with $|k|,|v|\le d^{1-\sigma}$, since $|c|\ge1/4$ on the boundary. The choice $k=1$, $t=1$ gives $(cP_n)'-v$.

On the exterior including infinity use
$$
       W=\frac H{A D_n T}=
       1+\frac{S_n-T}{T}+\frac{B}{A D_n T}.
$$
For fixed $n$ the rational function $B/(A D_n)$ is holomorphic there and bounded up to the boundary. Its absolute moment of order $q>0$ in any $\mu_s$ is at most $(C_0 d^{1-\sigma})^q\int |D_n|^{-q}\,d\mu$ by radial monotonicity. Apply Hölder with exponents two and two to the two contributions to $|W-1|^{q/2}$, using (4) on the reciprocal. Take $q\in(0,1)$ so small that $-q+Cq^2+(1-\sigma)q<0$. The tail $S_n-T$ has exponentially small absolute moment of order $q$ by subadditivity and (3). We obtain
$$
       \sup_{s>0}\int |W-1|^{q/2}\,d\mu_s\le C e^{-bn}.             \tag{7}
$$
If $\sigma=1$, use instead the power $1/2$ on the left and Hölder exponents $1+\epsilon$, $1+1/\epsilon$ with the latter on the reciprocal, $0<\epsilon<1$. The bound is $d^{-1/(4+4\epsilon)+o(1)}$ by (3). Taking a limsup of log ratios and then $\epsilon\downarrow0$ gives $d^{-1/4+o(1)}$.

By subharmonicity the same bound holds at infinity. In particular $W(\infty)=1+O(e^{-bn})$, so $H$ has full degree for large $n$. All assertions with perturbations are for such $n$. The zeros of $W$ on the exterior are exactly those of $H$, with multiplicities. Jensen after inversion gives
$$
 \begin{aligned}
   0\le\sum_{H(\alpha)=0}(G(\alpha)-s)_+
    &=\int\log|W|\,d\mu_s-\log|W(\infty)|\\
    &\le\int \log^+|W|\,d\mu_s-\log|W(\infty)|\le C'e^{-bn}.
 \end{aligned}
$$
Here $\log(1+x)\le C_h x^h$ for each $0<h\le1$. Letting $s\downarrow0$ proves the assertion, including the stronger rate in the bounded case. In fact for all $s\ge0$,
$$
        \int\big|\log|W|\big|\,d\mu_s\le C e^{-bn}.                \tag{8}
$$
Use the positive part bound from (7) and the same Jensen formula, then Fatou for the boundary. In particular the derivative logarithm is approximated in this norm, with exponentially small error, by the spatial product logarithm plus $\log|T(1,\cdot)|$.

There is also a direct consequence in the original variable. Let $H_0=P_n'$ or $(cP_n)'$. Then
$$
      \int \log^+\frac{d^{1-\sigma}}{|H_0-v|}\,d\mu_s
                   \le C e^{-bn}\qquad(s\ge0,\ |v|\le d^{1-\sigma}). \tag{9}
$$
Indeed the mean of $\log|H_0-v|$ is the log of its leading modulus plus its degree times $s$, up to a uniform $O(e^{-bn})$ by (6) and the potential of $\mu_s$. Average that formula with $v$ displaced by $d^{1-\sigma}$ in a uniform angle and subtract the original formula. Jensen applies also on the boundary, since the individual log potentials are finite. Again $d^{-1/4+o(1)}$ is valid for $\sigma=1$.

### The stronger exponent for bounded changes

We now improve the three bounds in (1), (6) for $\sigma=1$, and (9) for $\sigma=1$ to $d^{-1+o(1)}$. The same improvement works for perturbations of size $\exp(o(n))$ on $\partial M$. The two ingredients are [SlowExpansion (2)](SlowExpansion.md) and a product over rotations.

For every $\epsilon>0$ choose a sufficiently large fixed integer $m$. We have
$$
           \sup_{s>0}\int |W-1|^m\,d\mu_s\le C_\epsilon d^{-1+\epsilon}
$$
for large $n$. Indeed choose $a>1$ close to one, and Hölder exponents $a$ and $a/(a-1)$ with the latter on $1/T$. Use the absolute moment of order $ma$ in SlowExpansion (2) for each $1/D_j$, with radial monotonicity. These moments are at most $2^{(-1+\epsilon/4)j}$ for all large $j$ by taking $m$ large enough. Minkowski for $S_n-T$ sums a geometric tail in the $L^{ma}$ norm. The perturbation term has at worst a factor $\exp(o(n))$ after taking the fixed power, by the same boundary comparison as before. This gives the stated bound by taking $a$ sufficiently close to one.

Consider $V=1-(1-W)^m$. Every exterior zero of $W$ is a zero of $V$ with its multiplicity. Its value at infinity differs from one by at most $C_\epsilon d^{-1+\epsilon}$ by subharmonicity. Apply Jensen as above to $V$, using $\log^+|V|\le |W-1|^m$. This proves the improved total escape estimate. The same subtraction of leading terms as in (9) proves the improvement there. This step does not give the improved rate in (8), which concerns a different integrand.

## 4. A smaller shell for every individual root

Take $K$ fixed. For either equation
$$
     P_n'=v,\qquad cP_n'+kP_n=v,\qquad |k|,|v|\le K,
$$
all solutions have $dG=o(1)$ uniformly. First, at $|c|>4$ factoring $P_n$ over its roots of modulus at most two gives $\Re(cP_n'/P_n)\ge d/2$ and $|P_n|\ge(|c|-2)^d$. These points are excluded for large $n$. For $|P_n(c)|>2e^L$ the inverse defined by $P_n(Z(u))=P_n(c)e^u$, $Z(0)=c$, is univalent on $|u|<L$ if $L<\pi d$, by [the connected exterior covering](DerivativeList.md#1-two-exterior-coordinates). Its image omits zero. Koebe quarter gives $|cP_n'/P_n|\ge L/4$. Taking $L$ large in terms of $K$ excludes this second region as well. Thus $dG(c)=g_c(P_n(c))\le C_K$ by boundedness of the dynamical Green functions on compact sets.

Fix $0<\varepsilon<C_K$. Suppose $\varepsilon\le dG(c)\le C_K$. Use $w=\Phi(c)$, $s=\log|w|$, $u=w^d$ and the dynamical inverse Böttcher function $\psi_c$. On this shell
$$
 \begin{aligned}
   P_n(c)&=\psi_c(u),\\
   P_n'(c)&=\partial_c\psi_c(u)
           +\frac{d u\,\partial_u\psi_c(u)}{w\Psi'(w)} .
 \end{aligned}
$$
The inverse is univalent above the critical height $G(c)/2$ and holomorphic in both variables there, as in [OrbitAverage §1](OrbitAverage.md#1-comparing-the-orbits-in-one-coupling). Indeed start near infinity and lift through square roots, staying strictly above the critical height. On $|c|\le4$, $G(c)\le\varepsilon/2$ and $e^\varepsilon\le |u|\le e^{C_K}$, compactness gives $|\partial_c\psi_c|\le C$ and $|u\,\partial_u\psi_c|\ge c_0>0$.

On the other hand
$$
                  \sup_{|w|=e^s}s|\Psi'(w)|\longrightarrow0 .
$$
Apply submean to $|\Psi'|^2$ on disks of radius $s/2$. Their integrals tend uniformly to zero since the image of $1<|w|<2$ is bounded and $\Psi$ is univalent. Hence the second term in the display for $P_n'$ tends to infinity in modulus uniformly, because $ds\ge\varepsilon$. Since $|c|\ge1/4$ and $|P_n|$ is bounded, neither equation is possible. This proves (2).

## 5. The remaining area term and a necessary disk test

This addresses the reduction in [Curious Orbit #2903](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:c3a31b706e885d5e5bb03ed008bb593b4cf9c7948caeb56b05b897b27dd58357) and the torsion identity in [#2904](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:49a961bed15634473e80c95fbe95f8485ca23719733cdb4bd8f82a95da8e9824). Use $H=P_n'$ or $H=(cP_n)'$, and write $J$ for the sum of squared moduli of all polynomial roots with multiplicities. Put $a=m(M)$. Then
$$
        \frac{J(P_n)-J(H)}{2\log d}
       =a+\frac1{\log d}\int_{\mathbb C}\log^-|H|\,dm+o(1).
                                                                    \tag{10}
$$
For completeness, put $F=P_n$ or $F=cP_n$ respectively, $H=F'$ and $D=\deg F$. Use $J(F)=J(P_n)$ and integrate $\log|DF/H|$ on the radius-four disk. By the disk potential formula the result is $(J(F)-J(H))/2+O(1)$. On the region $|P_n|>R$ for a sufficiently large fixed $R$, the proof of §4 bounds $|P_n/(cP_n')|$ by $1/4$. There $|H|>1$ and $\log|DF/H|/n$ is bounded by [the upper derivative bound (6)](DerivativeList.md#1-two-exterior-coordinates). It tends to zero pointwise off $M$ since $P_n'/(dP_n)\to\Phi'/\Phi$.

On $|P_n|\le R$, the log positive parts of $H$ divided by $n$ are bounded and tend to zero almost everywhere on $M$, by local phase convergence on attracting components and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). On these components the finitely many limit phases are nonconstant, even after multiplication by $c$, by substituting a constant or a constant divided by $c$ into $f_c^p(z)=z$ and considering infinity. Thus also $\log^-|H|/n\to0$ almost everywhere there. The sets $|P_n|\le R$ shrink in measure to $M$ and $\int_{|P_n|\le R}|\log|F||\,dm=o(n)$ by [the small-value estimate](AddedZeros.md#1-a-small-value-estimate). Indeed the same proof gives $m\{|P_n|<e^{-u}\}\le a(4^{n+1}e^{-u})^2$ for $u\ge20n$, and below this log cutoff use bounded convergence after division by $n$. This proves (10).

By [CycleBlocks (11)](CycleBlocks.md), the components with $\lfloor n/p\rfloor\ge C L_H$ together cost $O(\log(2n))$ in the integral in (10), where $L_H$ there is indexed by the component. By (2) including its bounded targets, the whole integrand is supported on $dG=o(1)$. Estimate (9) uses exterior harmonic probability, which gives zero mass to every attracting component. Even outside, the planar integral in exterior coordinates needs the weight $|\Psi'|^2$.

### A necessary condition for a nonzero excess

If the integral in (10) fails to be $o(n)$, there are, on a subsequence, disks
$$
      U_n=B(c_n,\delta\sqrt{n/d}),\quad \delta>0\text{ fixed},\qquad
      \sup_{U_n}|H|\le e^{-n L_n},\quad L_n\to\infty,               \tag{11}
$$
containing **no** zero of $P_0,\ldots,P_n$. One can take $c_n$ outside the family of components just removed by (11) of CycleBlocks. In particular these disks lie in $dG=o(1)$ uniformly.

Use $\widetilde H=P_n'$ in the first case and $\widetilde H=H/c$ in the second. The change costs at most $O(1)$ on bounded sets. At a center $b$ of exact period $p\le n$, put $l=n\bmod p$. Then $\widetilde H(b)=\widetilde H_l(b)$ with $\widetilde H_l$ the same polynomial at index $l$. This follows by resetting the derivative at $P_{p-1}=0$. The value is a nonzero algebraic integer. For $P_l'$ use $P_l'\equiv1\bmod 2$. For the second choice, $l=0$ gives 2. If $l\ge1$, reduction at any prime over 2 gives
$$
             b\widetilde H_l(b)\equiv P_{l-1}(b)^2\ne0 .
$$
Indeed the reduced center still has exact period $p$. The monic integral factors for exact periods dividing $p$ in $P_{p-1}$ remain pairwise coprime by separability modulo two, and a shorter return would have period dividing $p$. Integrality of the factors follows from Galois invariance and monicity. The point $b=0$ gives value 1 or 2.

The product over exact period $p$ is therefore a nonzero integer. All the factors have log positive part $O(1+l)$ by the bounded critical orbit and derivative recurrence, with $|b|\ge1/4$ for nonzero centers. Hence
$$
          \sum_{b:\ p_b\le n}\log^-|\widetilde H(b)|
             \le C\sum_{p\le n}(1+n\bmod p)2^p=O(d)                 \tag{12}
$$
by splitting at $n/2$. At period $n+1$ one instead has the uniform lower bound $|\widetilde H(b)|=|P_n'(b)|\ge e^{-Cn}$ by the center multiplier derivative formula $2D_n(b)P_n'(b)=1/g_b'(0)$, with $g_b$ the inverse multiplier and $|g_b'(0)|\le2$.

Write $u=\log|\widetilde H|$ and let bars denote circular means at radius $2r$ with $r=\delta\sqrt{n/d}$. Both $\bar u-u$ and $\bar G-G$ are nonnegative and
$$
 \int_{\mathbb C}(\bar u-u)\,dm\le 2dr^2,\qquad
 \int_{\mathbb C}d(\bar G-G)\,dm=2dr^2 .
$$
These follow by integrating $\log^+(2r/|z-\alpha|)$ against the zero counting measure and against $d\mu$ respectively. On the whole plane $u^+\le Cn+dG$ by the derivative recurrence on $M$ and the maximum principle on its exterior after division by $\Phi^{\deg\widetilde H}$.

On a subsequence with integral at least $\epsilon n$, restrict to the set $B_n$ where $|H|<e^{-n}$ outside the removed components. This retains at least $\epsilon n-o(n)$ by bounded convergence after truncation at $n$, and $m(B_n)=o(1)$. By §4, $dG=o(1)$ there. Set
$$
          Z(z)=\sum_{b:\ p_b\le n,\ |b-z|\le r}
                           \log^-|\widetilde H(b)|.
$$
By (12), $\int Z\,dm\le C d r^2$. The Poisson kernel at any $w\in B(z,r)$ on the circle about $z$ of radius $2r$ lies between $1/3$ and $3$ relative to uniform probability. Thus
$$
 \sup_{w\in B(z,r)}u(w)+ Z(z)
 \le \tfrac13 u(z)+\tfrac13(\bar u-u)(z)
            +3(Cn+d\bar G(z))+Z(z).
$$
The right hand side has integral over $B_n$ at most $-\epsilon n/3+O(\delta^2 n)+o(n)$. Fix $\delta$ small enough. Since $m(B_n)\to0$, at some $z=c_n$ in this set the right side divided by $n$ tends to $-\infty$. This implies (11), also for $H$ since $c$ is bounded. The term $Z$ excludes every center of period through $n$, and the individual lower bound excludes period $n+1$.

The disk test requires an estimate for an entire derivative on a small parameter disk. The harmonic estimates above still allow concentration on very short angular intervals. We have not excluded (11), or found an independent finite evaluation of $a$ even if this excess vanishes.
