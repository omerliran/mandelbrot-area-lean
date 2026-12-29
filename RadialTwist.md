# A polygon of residues at one fixed target

Informal proof for review, December 29, 2026. Use $dm=dA/\pi$ and $a=m(M)$. Write $P=P_m$ for $P_0(c)=c$, $P_{m+1}(c)=P_m(c)^2+c$, and $D=2^m$. For the area algorithm take $m\ge3$ and choose $l=m-h$ where $h$ is the largest factorial at most $m/2$. List all roots $r_j$ of
$$
                  P_m(c)-P_l(c)=64
$$
in the order obtained by following the target inwards from positive infinity, starting at angle zero there and going counterclockwise. Form a closed polygon by taking the successive **edges**
$$
                  \lambda_j=\frac{64}{P_m'(r_j)-P_l'(r_j)} .
$$
If $\mathcal P_m$ is its signed Euclidean area, then
$$
             \boxed{\displaystyle |M|=4\pi^2\lim_{m\to\infty}\mathcal P_m.}
$$
Only algebraic operations and a root ordering are used for $\mathcal P_m$. [Section 4](#4-no-residual-integral-at-fixed-target-in-the-quadratic-family) gives the estimates. Section 5 gives an equivalent rule with one polynomial coefficient, and a real interval test in which varying a fixed target changes the projected length while leaving the limiting area unchanged. The limit has not been evaluated in closed form. See also the [ordered matrix calculation](OrderedInverse.md) and [exact checks](check_ordered_residues.py).

### General setup for the integral

In §§1–3 let $P$ be any monic polynomial of degree $D\ge2$. Fix $T>0$ larger than the modulus of every critical value, $R=T^{1/D}$, $\zeta=e^{2\pi i/D}$ and
$$
 \frac1D<s<1,\qquad
 I(s,T)=\int_{\mathbb C}|1-P(c)/T|^{-2s}dm(c).
$$
The restriction at the left guarantees integrability at infinity. The right one is for the simple roots of $P-T$. The choice $s=1/2$ is allowed when $D>2$.

## 1. An exact finite sum

Take the exterior inverse $\psi$ of $P^{1/D}$ normalized at infinity, writing
$$
 \psi(w)=\sum_{h\le1} d_h w^h,\qquad d_1=1.
$$
This series converges in a neighborhood of $|w|\ge R$. Indeed all inverse branches of the polynomial continue around that exterior, with monodromy the full cycle at infinity, which the covering $w\mapsto w^D$ removes.

Use the $D$ outward arcs $z_j(u)=\psi(R\zeta^j u^{1/D})$, $1\le u<\infty$, with $0\le j<D$. The periods and their discrete Fourier transform are
$$
 L_j=\int_1^\infty (u-1)^{-s}z_j'(u)\,du,\qquad
 \widehat L_r=\frac1D\sum_{j=0}^{D-1}\zeta^{-rj} L_j .
$$
The zero coefficient vanishes since $\sum_j z_j(u)$ is constant by the degree. The result is
$$
 \boxed{\displaystyle
     I(s,T)=\frac{D\sin^2(\pi s)}{\pi}
      \sum_{r=1}^{D-1}
       \left(\cot\frac{\pi r}D-\cot(\pi s)\right)|\widehat L_r|^2 .}   \tag{1}
$$

The arcs are disjoint and their union including infinity is a tree on the sphere, with one edge for each simple root. The slit domain is simply connected. Use the principal power $g=(1-P/T)^{-s}$ there and a primitive $A$ with $A'=g$. At the root at the foot of arc $j$, $A$ has a common finite value $\beta_j$ since $s<1$. At infinity let $A_j$ be its value in the sector from arc $j$ to arc $j+1$ counterclockwise, indices modulo $D$. This limit exists since $Ds>1$. On the left bank of the outward arc the argument of $1-P/T$ tends to $-\pi$, and on the right to $\pi$. Thus
$$
          A_j-\beta_j=e^{i\pi s}L_j,\qquad
          A_{j-1}-\beta_j=e^{-i\pi s}L_j .                          \tag{2}
$$
Write $S=\sin\pi s$ and $C=\cos\pi s$. Green's formula gives
$$
 I(s,T)=\frac{1}{2\pi i}\oint\overline A\,dA
               =\frac{S}{\pi}\sum_{j=0}^{D-1}\overline{\beta_j}L_j.
$$
Indeed the left bank is traversed outwards. The two integrals using $A-\beta_j$ cancel since the opposite phases in (2) have the same modulus. The endpoint circles cost $O(\epsilon^{1-s})$ at radius $\epsilon$ and $O(M^{1-Ds})$ at outer radius $M$. Away from these circles continuation to each bank justifies the boundary limits.

For $1\le r<D$, take the discrete Fourier transform in (2). Then
$$
   \widehat\beta_r=\left(\frac{2iS}{1-\zeta^{-r}}-e^{i\pi s}\right)
                         \widehat L_r
      =\left(S\cot(\pi r/D)-C\right)\widehat L_r .
$$
Apply Parseval and use $\widehat L_0=0$ to obtain (1). In particular the contributions for $r>Ds$ have a **negative** weight even though the integrated density is positive.

## 2. The beta coefficients

The Laurent series and the elementary beta integral give
$$
 \widehat L_r=\sum_{\substack{h\le1\\h\equiv r\bmod D}}
      \frac hD R^h d_h\,
                    \mathrm B(s-h/D,1-s).                           \tag{3}
$$
In fact substitution of $1/u$ proves the integral for each harmonic. The geometric margin in $R$ allows absolute summation of the derivatives against the weight, using $s>1/D$ for the leading term. In particular $d_{-kD}=0$ for $k\ge1$ by the constant trace above.

Average $I$ over target angle by replacing $T$ by $Te^{i\theta}$ and integrating against $d\theta/(2\pi)$. In (3) each $R^h$ acquires the factor $e^{ih\theta/D}$, hence only equal exponents pair after averaging. Write $U(x)=\Gamma(1+x)/\Gamma(1-x)$. Then
$$
 \langle I\rangle=\sum_{\substack{h\le1\\D\nmid h}}
                 h\,W_s(h/D) R^{2h}|d_h|^2,
 \qquad
 W_s(x)=U(x)\frac{\Gamma(s-x)\Gamma(1-s)}
                         {\Gamma(1-s+x)\Gamma(s)} .                 \tag{4}
$$

Indeed $\cot(\pi x)-\cot(\pi s)=\sin(\pi(s-x))/(\sin(\pi x)\sin(\pi s))$. Substitute (3) into (1) and use the reflection formula in these three sines. The reciprocal gamma at a pole is interpreted as zero. In particular the weights have the exact identities
$$
            W_s(x)W_{1-s}(-x)=1,\qquad
            W_{1/2}(x)=2^{4x}\frac{U(x)^2}{U(2x)}
$$
as meromorphic identities by reflection and duplication.

## 3. Removing the beta periods at the endpoint

Let
$$
   \lambda_j=z_j'(1)=\frac{T}{P'(z_j(1))},\qquad
   B_j=\int_0^\infty
        \frac{z_j'(1+t)-\lambda_j\mathbf1_{t<1}}t\,dt .
$$
Then for $\epsilon=1-s\downarrow0$ we obtain
$$
 \begin{aligned}
 I(1-\epsilon,T)
    ={}&\frac{\sum_j|\lambda_j|^2}{\epsilon}
        +2\Re\sum_j\bar\lambda_j B_j\\
       &+\pi D\sum_{r=1}^{D-1}\cot(\pi r/D)|\widehat\lambda_r|^2
        +O_{P,T}(\epsilon).                                        \tag{5}
 \end{aligned}
$$
This follows by using $L_j=\lambda_j/\epsilon+B_j+O_{P,T}(\epsilon)$ from dominated integration of the subtracted integral. The two scalar coefficients multiplying the squared norms in (1), apart from $D$, are $\pi\epsilon^2+O(\epsilon^4)$ for the cotangent depending on $r$ and $\epsilon+O(\epsilon^3)$ for the constant. Apply Parseval.

## 4. No residual integral at fixed target in the quadratic family

There are two choices of polynomial here. Let $P$ be $P_m$, or let
$$
      P=P_m-P_l,\qquad 0\le l<m .
$$
In either case the following estimates hold uniformly for real $T\ge64$ with $\log T=o(D)$. The exponents in §1 are used only before taking the finite part, so they will not be part of the rule below. Put
$$
      t_0=\frac{\log T}D,\qquad
      E_m(T)=m\{0<G< 2t_0\},\qquad
      \mathscr C(P,T)=\pi D\sum_{r=1}^{D-1}
                  \cot(\pi r/D)|\widehat\lambda_r|^2.
$$
Then
$$
 \boxed{\displaystyle
         \mathscr C(P,T)=\int_M|1-P/T|^{-2}dm+O(E_m(T)).}                 \tag{6}
$$
For the uniform assertion this means that the error tends to zero along any such choice of targets and lower marks. For $P=P_m$ one may take $T\to\infty$ and obtain $a$. For $P=P_m-P_l$ one may use **the single target 64**. Take $m-l$ the largest factorial at most $m/2$. The lower mark tends to infinity, $m-l$ is eventually a multiple of each fixed period and so $P_m-P_l\to0$ on every attracting component. Thus by bounded convergence and the [joint exceptional nullity theorem](swarm/exceptional/ZeroExceptional.lean) the limit in (6) equals $a$ on this schedule.

### The collars and the simple inverse branches

On $M$, $|P|\le4$. On writing $c=\Psi(w)$ in the parameter exterior, the [critical comparison](FixedTargetMoments.md#outside-the-mandelbrot-set) gives
$$
                    |P(\Psi(w))-w^D|\le6+|w|^{D/2}.
$$
Every $|b|\ge32$ therefore has $D$ simple preimages. In fact on $|v-b|=|b|/2$ the bound $6+\sqrt{3|b|/2}<|b|/2$ applies on every determination $w=v^{1/D}$. Use Rouché on each disk and observe that their images under the determinations followed by $\Psi$ are disjoint. At these preimages $e^{DG}\le 3|b|/2$. More generally if $c\notin M$, then
$$
                    e^{DG(c)}\le 2|P(c)|+16
$$
by the same comparison. The area of $\{G\le v\}$ is at most $e^{2v}$ by the exterior area formula.

In particular write
$$
       A_m(H)=m\{c\notin M: |P(c)|\le HT\}
              \le m\{0<G\le D^{-1}\log(2HT+16)\}.
$$
For each fixed $H\ge1$ this tends to zero. Uniformly in $H\ge1$ and sufficiently large $m$, it is at most $C H^{2/D}$. We have $A_m(H)\le E_m(T)$ whenever $2HT+16<T^2$.

We will use a relative estimate as well. For $v\ge u>0$, write $F(v)=m\{0<G<v\}$. By the area theorem
$$
 F(v)=e^{2v}-1+\sum_{k\ge1}k b_k^2(1-e^{-2kv})
                \le e^{2v}(v/u)F(u).
$$
Here $1-e^{-2kv}$ is concave and the leading term is bounded by $2v e^{2v}$. Thus for all $H\ge1$
$$
      A_m(H)\le C H^{2/D}(1+\log H/\log T)\,E_m(T).
$$

For $u\ge1$ real, the $D$ inverse branches $z_j$ are univalent on $|\xi-u|<u/4$ by the critical value bound and have disjoint images. Consequently
$$
              \sum_j|z'_j(u)|^2\le C u^{-2} A_m(2u)                 \tag{7}
$$
by the mean value inequality. In particular $\sum|\lambda_j|^2=O(E_m(T))$.

### The two finite parts

Near $u=1$, Cauchy's estimate for the vector of derivatives on concentric disks gives
$$
   \|(z'_j(1+t)-\lambda_j)_j\|_2
              \le C |t|\sqrt{A_m(2)},\qquad |t|\le1/8 .
$$
Indeed the same disk estimate as (7) holds on $|\xi-1|\le3/16$, using smaller disks there. For $t\ge1/8$ apply (7) and the estimate on $\lambda$. The norm of the integrand of the vector $B$ in §3 is therefore bounded by
$$
      C\sqrt{E_m(T)}(1+t)^{-2+1/D}
                    (1+\log(1+t))^{1/2}.
$$
For $D\ge4$ the triangle inequality gives $\sum|B_j|^2=O(E_m(T))$. Hence the second term on the right of (5) is $O(E_m(T))$.

On the plane the interior contribution has at $\epsilon=0$ the ordinary value on the right of (6). On the exterior with $|1-P/T|<1/8$, use the same branches at $1+t$, this time for complex $t$. After subtracting the pole term in (5) the finite part is
$$
 \begin{aligned}
 -2\log(8)\sum_j|\lambda_j|^2+
 \int_{|t|<1/8}\frac{\sum_j(|z'_j(1+t)|^2-|\lambda_j|^2)}{|t|^2}\,dm(t).
 \end{aligned}
$$
It is $O(A_m(2))$ by the displayed difference estimate. On the remaining exterior with $|P|\le 2T$ the integral at $\epsilon=0$ is at most $64 A_m(2)$. The exterior with $|P|>2T$ costs
$$
                C\sum_{j\ge1}4^{-j} A_m(2^{j+1})=O(E_m(T))
$$
by domination. These bounds justify evaluation at zero after subtraction since the decay outside a large disk is integrable also for small positive $\epsilon$. Comparison with (5) proves (6).

## 5. The resulting polygon needs only consecutive sums

Since $\sum_j\lambda_j=0$, form a closed polygon in this order with edge vectors $\lambda_0,\ldots,\lambda_{D-1}$, starting anywhere. Its signed Euclidean area $\mathcal P$ satisfies
$$
             \mathscr C(P,T)=4\pi\mathcal P
                  =2\pi\sum_{0\le j<k<D}
                                      \Im(\overline{\lambda_j}\lambda_k). \tag{8}
$$
Indeed for initial vertices $V_j$ we have $V_{j+1}-V_j=\lambda_j$, so
$$
 \mathcal P=\tfrac12\Im\sum_j\overline{V_j}\lambda_j
       =\frac D4\sum_{r=1}^{D-1}\cot(\pi r/D)|\widehat\lambda_r|^2 .
$$
This formula uses signed area with winding numbers without any simplicity assumption. In particular neither a Fourier transform nor transcendental functions are needed to generate $\mathscr C/\pi$ from algebraic root data. The cyclic order at infinity matters.

For the real polynomials above, $\bar\lambda_j=\lambda_{D-j}$ with indices taken cyclically. Define $\Lambda(X)=\sum_{j=0}^{D-1}\lambda_j X^j$. Then equivalently
$$
           \mathscr C(P,T)=-2\pi\,\Im\left(
             [X^{D-1}]\frac{\Lambda(X)^2}{1-X}\right).             \tag{9}
$$
In (8) the terms with $j=0$ sum to a real number. Changing $j$ to $D-j$ in the remaining terms gives the ordered pairs of indices with sum **greater** than $D$. The terms with sum exactly $D$ are real. Use $\Lambda(1)^2=0$ to take the complement. This is a triangular convolution. It has no conjugates in its calculation, but the upper cutoff has retained the ordering.

### A continuous version and the real interval

Put $f(t)=\Psi(e^t)$ in $\Re t>0$ and $g(t)=f'(t)$. Define
$$
   \mathcal V(t)=\int_0^t f(u)g(t-u)\,du .
$$
Use the real ray for $t>0$. For a general $t$ first go from $0$ to a positive real $\epsilon$, then inside $0<\Re u<\Re t$ to $t-\epsilon$ and finally to $t$ horizontally, with $2\epsilon<\Re t$. This prescription gives a holomorphic function. The endpoint bounds use monotonicity of the real branch on $(0,\infty)$, with finite limit $f(0+)=1/4$. For the final part substitute $v=t-u$ to use local integrability of $g(v)$ on the positive real axis. Independence of the choices follows from simple connectivity of the strip.

Take $x>0$. By periodicity,
$$
 \frac{\mathcal V(2x+2\pi i)-\mathcal V(2x)}{2\pi i}
    =\frac1{2\pi i}\int_x^{x+2\pi i} f(u)g(2x-u)\,du
    =e^{2x}-\sum_{k\ge1} k b_k^2 e^{-2kx}
    =m\{G\le x\}.                                                 \tag{10}
$$
Indeed the first and final horizontal parts cancel and angular integration keeps equal frequencies. As $x\downarrow0$, $\mathcal V(2x)\to0$ by the real endpoint bounds. Hence $\mathcal V(2x+2\pi i)\to 2\pi i a$. For finite $x$ the vertical parameters in this integral can also be triangularly ordered by integrating $f$ once from its initial value. This is the continuous ordering in (9).

There is a simple check on the contribution from the real axis. With the parameter convention at the start of §4 let $Q=T/(T-P)$. For real $T$ let the label $0$ correspond to the positive real exterior root. Then
$$
     \lim\Im\sum_{j=1}^{D/2-1}\lambda_j=\frac{9}{8\pi}              \tag{11}
$$
if $T\to\infty$. For fixed target the corresponding real interval statistic is retained below. Indeed integrate $Q$ in the upper half-plane. The principal value over the real axis is
$$
         -2\pi i\sum_{j=1}^{D/2-1}\lambda_j
                           -\pi i(\lambda_0+\lambda_{D/2}).
$$
The two real roots are simple. The other labels preserve their half-plane from infinity since they cannot meet a real root along these inverse branches.

The real integral outside $[-2,1/4]$ tends to zero in principal value. On $|P|<2T$ away from $|1-P/T|<1/8$ this follows from boundedness and continuity of the real sublevel endpoints as the potential goes to zero. In the two small inverse intervals at the poles write the integral in the variable $t=P/T-1$. The constant derivative contributes zero in principal value and the rest is $o(1)$ by the difference estimate in §4. Real symmetric exclusion at each simple pole gives the same principal value since the two distances in $t$ are asymptotically equal. For $|P|\ge2T$ use the dyadic upper bound as in §4 with real lengths and $2^{-j}$ in place of $4^{-j}$. The length is $O(2^{j/D})$ by $|\Psi(w)-w|\le3$, and tends to zero for each fixed exterior band. This proves
$$
         2\pi\Im\sum_{j=1}^{D/2-1}\lambda_j
                =\int_{-2}^{1/4}\frac{T\,dc}{T-P(c)}+o(1).          \tag{12}
$$
Now (11) follows from uniform boundedness of $P$ on the interval. For the **fixed** target and the synchronized mark, the proof of (6) uses a theorem about planar measure. It does not permit replacing the right side of (12) by the length of the real segment.

### A real correction that survives in the actual quadratic family

In fact the replacement by real length can fail even when the polygon gives exactly the desired area in the limit. Take $T\ge64$ fixed, $h=j!$, $P=P_{l+h}-P_l$. Average first over $1\le l\le N$ and take $N\to\infty$, then $j\to\infty$. Under these operations,
$$
 \begin{aligned}
   \lim_{j\to\infty}\lim_{N\to\infty}
      \frac1N\sum_{l=1}^N \mathscr C(P_{l+j!}-P_l,T)&=a,\\
   \lim_{j\to\infty}\lim_{N\to\infty}
      \frac1N\sum_{l=1}^N
      2\pi\Im\sum_{k=1}^{D/2-1}\lambda_k
                 &=\frac94+\Delta(T),\qquad \Delta(T)>0.            \tag{13}
 \end{aligned}
$$
Here $D=2^{l+j!}$ in the inner sum. The first statement holds because in the attracting basin the orbit approaches a periodic one and the fixed-lag observable has a time average. As soon as the period divides the lag the average is one. Apply (6) and bounded convergence twice using planar exceptional nullity.

For the second statement use [Avila and Moreira, Theorem 2](https://www.numdam.org/article/PMIHES_2005__101__1_0.pdf#page=4) for critical orbit typicality and their [survey, §§1.1–1.3](https://w3.impa.br/~avila/survey.pdf) for the positive length of the nonregular parameters and the mixing return on the finite cycle of intervals. The convention $x\mapsto a-x^2$ there is conjugate to $x\mapsto x^2+c$ by reflection for $a=-c$.

Indeed by (12) we need the time average of $T/(T-f_c^h(x)+x)$ at $x=P_l(c)$. For regular parameters the result in the outer limit is one. For almost every other parameter the inner average is the integral for the absolutely continuous invariant probability. Write it as the average of the cycle of probabilities $\nu_{c,r}$, $0\le r<p(c)$, each invariant and mixing for $f_c^{p(c)}$ on one interval. Mixing passes to each image of the initial interval by the factor map. Along the factorial lags the pairs $(x,f_c^h(x))$ therefore approach the product $\nu_{c,r}\otimes\nu_{c,r}$ on each of these pieces. This follows first for product tests and then by uniform approximation. The integrand is uniformly bounded since $x$ and $y=f_c^h(x)$ have absolute value at most two. Symmetrizing and using bounded convergence gives
$$
       \Delta(T)=
          \int_{\rm nonregular}\frac1{p(c)}
           \sum_{r=0}^{p(c)-1}\iint
                  \frac{(x-y)^2}{T^2-(x-y)^2}
                         \,d\nu_{c,r}(x)d\nu_{c,r}(y)\,dc.           \tag{14}
$$
The integrand as a function of the parameter is measurable up to a null set by the two time limits just established. Each probability is nonatomic, hence the correction is positive on a set of parameters of positive length. In particular $\Delta(T)$ decreases strictly to zero as $T\to\infty$. The two equations are tested here on the original family, without altering planar measure.

## 6. Two independent targets

The diagonal estimate (6) extends to a pairing with different root lists. This removes the subtraction of poles from the argument and tests the effect of changing the target phases before summing. Take either polynomial in §4. For $T\ge64$, $\log T=o(D)$ let
$$
      \eta=T e^{v+i\theta},\quad \xi=T e^{w+i\phi},\qquad
      |v|,|w|\le1/32,\quad |\phi-\theta|\le 2\pi ,
$$
with $v,w,\theta,\phi$ real. Keep the arguments as specified, so a shift by one full turn shifts the ordering by one root. Define
$$
 \begin{aligned}
     z_j^\eta(u)&=\psi(R e^{(v+i\theta)/D}\zeta^j u^{1/D}),&
     \lambda_j^\eta&=(z_j^\eta)'(1),&
     F_\eta(c)&=(1-P(c)/\eta)^{-1},\\
     B(b,d)&=\frac{\pi}{i}\sum_{k<j}(\bar b_k d_j-\bar b_j d_k).
 \end{aligned}
$$
Then uniformly, including coincident targets,
$$
       B(\lambda^\eta,\lambda^\xi)
         =\int_M \overline{F_\eta}\,F_\xi\,dm +O(E_m(T)).            \tag{15}
$$
In particular, for the synchronized lower mark from the introduction, the result tends to $a$ independently of the two phases. No uniform claim is made here for an unbounded number of relative full turns.

### Proof away from coincident directions

First allow $|v|,|w|\le1/16$ and suppose $0<\phi-\theta<2\pi$. On the plane slit along the $\eta$ arcs take a primitive $A$ of $F_\eta$. The residue at $z_j^\eta(1)$ is $-\lambda_j^\eta$, so $A$ has jump $2\pi i\lambda_j^\eta$ from the right to the left bank of slit $j$. Let $H_j$ be its limit at infinity immediately counterclockwise of that slit. Write
$$
   R_j(\eta,\xi)=\int_1^\infty
             \frac{(z_j^\eta)'(u)}{1-u\eta/\xi}\,du.
$$
For some common constant $H_*$,
$$
    H_j=H_*+2\pi i\sum_{k\le j}\lambda_k^\eta,\qquad
    A(z_j^\xi(1))=H_j-R_j(\xi,\eta).
$$
The second identity follows by integration along the $\xi$ arc which ends between the $j$th and $(j+1)$st $\eta$ slits and cannot cross them since their images under $P$ are disjoint.

Use Green's formula on $\overline A F_\xi\,dc$, with small circles removed at the two lists of poles. The integral at infinity vanishes, the $\eta$ circles cost $O(\rho|\log\rho|)$ at radius $\rho$ for fixed distinct targets, and the clockwise circles at the $\xi$ poles contribute $\overline{A(z_j^\xi(1))}\,\lambda_j^\xi$ after division by $2\pi i$. The slit terms come from the conjugate jumps. With $\langle b,d\rangle=\sum_j\bar b_jd_j$, this gives
$$
 \begin{aligned}
 \int_{\mathbb C}\bar F_\eta F_\xi\,dm
    &= -\langle\lambda^\eta,R(\eta,\xi)\rangle
       -\langle R(\xi,\eta),\lambda^\xi\rangle
       -2\pi i\sum_{k\le j}\bar\lambda_k^\eta\lambda_j^\xi\\
    &= B(\lambda^\eta,\lambda^\xi)-\pi i\langle\lambda^\eta,\lambda^\xi\rangle
       -\langle\lambda^\eta,R(\eta,\xi)\rangle
       -\langle R(\xi,\eta),\lambda^\xi\rangle .                     \tag{16}
 \end{aligned}
$$
The last equality uses the zero sum of both lists. For reversed phases take the conjugate with the labels interchanged.

Set $E=E_m(T)$ and $L=1+\log^+(1/|\sin((\phi-\theta)/2)|)$. Estimate (7) applies on the rotated arcs with an absolute change in constants, since the small disks still lie above critical values in modulus. Thus $\|\lambda^\eta\|_2\le C\sqrt E$ and $\|R(\eta,\xi)\|_2\le CL\sqrt E$. In fact on $1\le u\le4$ use $\int_1^4 |1-u\eta/\xi|^{-1}\,du\le CL$. Beyond that interval use the same integrable majorant as for the subtracted terms of §4. This works also with the targets interchanged.

The integral in (16) outside $M$ costs $O(EL)$. To see this, in $3/4<|y|<2$ where $y=P/T$ the density of exterior area in $y$ is at most $CE$ by the disk estimate of (7) on disks of a small fixed radius. The integral of $1/(|y-\eta/T|\,|y-\xi/T|)$ there is $O(L)$ by first integrating in disks of half the separation, then bounding by the sum of inverse squared distances on their complement. For $|y|\le3/4$ both denominators stay away from zero, and for $|y|\ge2$ use the dyadic tail estimate of §4.

### Removing the logarithm

We have proved (15) with $O(EL)$ away from phase coincidences. The difference in (15), without the auxiliary whole-plane integral, is antiholomorphic and holomorphic in the two log targets respectively. The estimate with $L$ also holds almost everywhere for $|\phi-\theta|\le2\pi+1/16$. Indeed a full turn of either argument changes the cyclic labeling by one and changes $B$ by at most $2\pi\|\lambda^\eta\|_2\|\lambda^\xi\|_2$. To check this write
$$
          B(b,d)=-i\pi\sum_j\left(2\sum_{k<j}\bar b_k+\bar b_j\right)d_j
$$
for zero sums and difference the parenthesized factor cyclically. The result is a signed sum of two adjacent entries.

Now apply the disk submean estimate in each log coordinate on small polydisks of fixed radius. The factor $L$ is uniformly locally integrable as a function of the angle difference. This proves (15) with its stated uniform error. By applying the same argument on slightly wider strips and using Cauchy's inequalities, derivatives of each fixed order also have errors $O(E)$.

## 7. What periodic weights can change

Take an arbitrary positive integer $K$, even one growing with $m$, and $\omega=e^{2\pi i/K}$. Replace $P$ by $P^K$ and $T$ by $T^K$. By the chain rule and the order at infinity, the resulting ordered edges at indices $Kj+r$ equal $\lambda_j^{T\omega^r}/K$, with arguments $2\pi r/K$ in the same turn. Weight these edges by any complex vector $c=(c_r)_{0\le r<K}$ on the residue classes. Denote the resulting list by $b[c]$, and let
$$
    C_c=\frac1K\sum_r |c_r|,\qquad
    h_c(y)=\frac1K\sum_r\frac{c_r}{1-\omega^{-r}y},\qquad
    \widehat c_0=\frac1K\sum_r c_r .
$$
Then, with an absolute implied constant,
$$
         B(b[c],b[d])=\int_M\overline{h_c(P/T)}\,h_d(P/T)\,dm
                                     +O(E C_c C_d).                 \tag{17}
$$
Indeed for distinct base indices $j$ the order of the new edges is the order of the base indices. Thus these terms give a weighted sum of (15), with total absolute weight $C_c C_d$. For equal base indices each pair of residue classes adds at most $\pi\|\lambda^{T\omega^r}\|_2\|\lambda^{T\omega^s}\|_2=O(E)$ before the weights, by Cauchy–Schwarz.

Use $|h_c(y)-\widehat c_0|\le C_c |y|/(1-|y|)$. For either schedule yielding $a$ in §4 one obtains
$$
           B(b[c],b[d])= a\,\overline{\widehat c_0}\,\widehat d_0
                                         +o(C_c C_d),               \tag{18}
$$
where the error bound is uniform for nonzero vectors after division by $C_c C_d$. In fact $|P/T|\le1/16$ on $M$ and its integral tends to zero. Thus even a single residue class weighted by $K$ recovers the original area. All mean-zero weights give zero at this scale. These order calculations by themselves do not determine the common scalar.

With $P=P_m$ and fixed $T$ before lower-mark subtraction, choosing $c_r=\omega^{lr}$ gives $h_c(y)=y^l/(1-y^K)$ for $0\le l<K$. This gives the mixed moments of $P_m/T$ over $M$ up to $O(E+16^{-K})$, with the same uniformity in both exponents below $K$.
