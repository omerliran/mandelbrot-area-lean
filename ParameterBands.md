# The whole high-frequency limit for the parameter Grunsky matrix

Informal argument for review, December 30, 2026. Write $e(t)=\exp(it)$, $d\sigma=dt/(2\pi)$, $D=2^n$, $\Lambda=\mathbb Z[1/2]$. Let $\Psi$ be the inverse exterior map of $M$ and set $c(\theta)=\Psi^*(e(-\theta))$. Use the symmetric normalized matrices
$$
    C_{ij}=\sqrt{ij}\,\Gamma_{ij},\qquad
    S_{ij}(c)=\sqrt{ij}\,\gamma_{ij}(c)
$$
for the parameter map and the dynamical inverse $\psi_c$ respectively. The convention at infinity is
$$
       \log\frac{\Psi(v)-\Psi(w)}{v-w}
                 =-\sum_{i,j\ge1}\Gamma_{ij}v^{-i} w^{-j}.
$$
Both matrices are contractions. For $b\in\Lambda$ positive and $0<x<b$ take the functions $U_b(x;c)$ from [OppositeShifts](OppositeShifts.md). They interpolate $S_{Dx,D(b-x)}(c)$ continuously from dyadic $x$. We use $U_b=0$ outside this interval. Under harmonic sampling the hypotheses of (12) there hold almost surely, and all the interpolations are measurable by their dyadic definitions. Put
$$
          v_{b,k}(x)=\int e(-k\theta)U_b(x;c(\theta))\,d\sigma(\theta)
                     \qquad(k\in\mathbb Z).
$$

## 1. The limit

For every $x>0$, by (12) and Parseval,
$$
                  \sum_{b\in\Lambda,\ b>0,\ k\in\mathbb Z}
                            |v_{b,k}(x)|^2=1 .                      \tag{1}
$$
For fixed $b,k$ take $L=bD+k$ and form the step function
$$
         V^D_{b,k}(x)= C_{i,L-i},\qquad i=\lfloor Dx\rfloor ,
$$
setting it to zero if $i$ or $L-i$ is nonpositive. Use sufficiently large $D$ to make $L$ integral. Then, with Lebesgue measure,
$$
 \boxed{\displaystyle
   V^D_{b,k}\longrightarrow v_{b,k}\qquad
           \text{in }L^2(0,\infty)\text{ for every fixed }b,k .}   \tag{2}
$$
Together these limits account for the full square norm in an averaged row interval. For every compact interval $I\subset (0,\infty)$ and finite set $E$ of the index pairs,
$$
 \boxed{\displaystyle
 \lim_D \frac1D\sum_{i/D\in I}\sum_{j\ge1}
  \left|C_{ij}-\sum_{(b,k)\in E}
            \mathbf1_{i+j=bD+k}\,v_{b,k}(i/D)\right|^2
      =\int_I \Big(1-\sum_{(b,k)\in E}|v_{b,k}(x)|^2\Big)dx .}       \tag{3}
$$
This tends to zero as $E$ increases to the whole countable family. The average alone gives no guarantee about a specified sequence of rows. Section 6 upgrades it to individual rows by constructing angular multipliers. Section 5 treats a signed weight in $k$ on a special family of rows. Section 7 tests the information lost without dynamical matching.

The proof gets ordinary polynomial moments of the unknown profiles from the **one-variable** logarithmic derivative by a diagonal calculation. The equality (1) is then essential. A bound by one would not justify (2).

## 2. Comparing logarithmic derivatives

For either inverse map $Z$ write
$$
  \mathcal L_Z(t)=\log Z'(e^t)=\sum_{\nu\ge1} h^Z_\nu e^{-\nu t},
  \qquad
  J^Z_{r,D}(\alpha)=D^{-r}\mathcal L_Z^{(r)}(1/D-i\alpha)
                        \quad(r\ge1).
$$
Use the branch vanishing at infinity. All $J^Z_{r,D}$ are bounded by constants depending only on $r$. This follows from the distortion estimate on disks of radius comparable to the distance to the unit circle, applied first to the logarithmic derivative, then by Cauchy. For $u=2^l q\in\Lambda$, $q$ positive odd, set
$$
       g_u(c)=\sum_{j\ge0}\frac{F_q^c(P_j(c))}{q\,2^{j+1}},
       \qquad a_{u,k}^{(r)}=(-u)^r e^{-u}
               \int g_u(c(\theta))e(-k\theta)\,d\sigma(\theta),
$$
using the dynamical Faber polynomial and $P_j=f_c^j(c)$.

For each $r$ the following two functions admit simultaneous finite approximations with the **same coefficients**,
$$
 \begin{aligned}
 J^\Psi_{r,D}(\theta)
    &\ \simeq\ \sum_{u,k}a_{u,k}^{(r)} e((uD+k)\theta),\\
 J^{\psi_{c(\theta)}}_{r,D}(\alpha)
    &\ \simeq\ \sum_{u,k}a_{u,k}^{(r)} e(uD\alpha+k\theta).
 \end{aligned}                                                       \tag{4}
$$
Here for any $\epsilon>0$ one finite index set gives both errors below $\epsilon$ in $L^2(d\sigma_\theta)$ and $L^2(d\sigma_\theta d\sigma_\alpha)$ respectively, for all sufficiently large $D$.

For the parameter map this follows from [LogReturns (4)–(5)](LogReturns.md). Each fixed Fourier coefficient at $uD+k$ converges to the indicated one, using $2^lD$ there. The total squared norm tends to $\sum_{u,k}|a_{u,k}^{(r)}|^2$ by (5) there with weight $t^{2r}e^{-2t}$ on the positive half-line. To justify extending from compact weights note
$$
           \sum_{A\le \nu<2A}|h^\Psi_\nu|^2\le C\qquad(A\ge1)
$$
by the uniform first-derivative bound at height $1/A$. Thus the tails vanish at both ends uniformly by dyadic summation. Taking increasing cutoffs gives the same control in the limiting sum. Distinct finitely many modes in the first row of (4) are eventually disjoint. Norm convergence and the individual limits prove the first assertion.

For the dynamical map the coefficients at odd indices vanish. At $uD=2^a q$ with $a\ge1$ the coefficient $h^{\psi_c}_{uD}$ is the sum defining $g_u$ through $j=a-1$ by [OppositeShifts §6](OppositeShifts.md). For fixed $q$ this tends uniformly to $g_u$. There is a bound $C q^{-1/2-\delta}$ for both, for some $\delta>0$, by the proof of §5.1 there, which gives a power saving uniformly for $c\in M$. The sum of $(2^l q)^{2r}\exp(-2^{l+1}q)$ over all integers $l$ is bounded independently of $q$. Hence one may first retain finitely many $u$ in $L^2$ uniformly for $D$, then approximate the surviving coefficients in the parameter variable by their Fourier sums. This proves (4).

Write $J_D^Z$ for a finite list of these functions. For every fixed polynomial $P$ in the entries of this list, every $b\in\Lambda$ of either sign or zero, and every $k\in\mathbb Z$,
$$
 \begin{aligned}
 &\int P(J_D^\Psi(\theta)) e(-(bD+k)\theta)\,d\sigma_\theta\\
 &\quad-\iint P(J_D^{\psi_{c(\theta)}}(\alpha))
         e(-bD\alpha-k\theta)\,d\sigma_\alpha d\sigma_\theta
                  \longrightarrow0 .                               \tag{5}
 \end{aligned}
$$
Use induction on the number of factors in a monomial. The constant case follows by eventual separation. Replace just one factor in the two integrals by the finite approximants (4), at cost $O_P(\epsilon)$ by boundedness of the other factors. Each term now reduces to a shorter product at $b-u,k-l$ for the included frequency pair $u,l$. Use the induction hypothesis at fixed truncation and then let $\epsilon$ tend to zero. There is no need to assume uniform boundedness of the Fourier truncations.

## 3. Moments from the diagonal

For complex $X,Y$ near zero put $t=1/D-i\alpha$ and consider
$$
    \mathcal K_Z(X,Y;t)=
       \log\frac{Z(e^{t+X/D})-Z(e^{t+Y/D})}
                      {e^{t+X/D}-e^{t+Y/D}} .
$$
All fixed Taylor coefficients of positive total order are polynomials in the functions above and $1/D$. Indeed put $W=Y+v(X-Y)$. Subtracting $\mathcal L_Z(t)$ gives
$$
  \log\!\int_0^1 \exp\left(\frac W D+
        \sum_{r\ge1} J^Z_{r,D}(\alpha)\frac{W^r}{r!}\right)dv
               -\log\!\int_0^1 e^{W/D}\,dv .
$$
This uses the integral of the first derivative along the segment in the logarithmic coordinate. Both logarithms now start at zero.

Take $\partial_X^a\partial_Y^j$ at the origin, $a,j$ positive integers. Formula (5) applies term by term. On the other hand the Fourier coefficient in $\alpha$ of index $L>0$ for that derivative equals
$$
   (-1)^{a+j+1}e^{-L/D}
        \frac1D\sum_{i=1}^{L-1}
                (i/D)^{a-1/2}((L-i)/D)^{j-1/2} C^Z_{i,L-i},         \tag{6}
$$
where $C^\Psi=C$, $C^{\psi_c}=S(c)$. This is precisely the Grunsky logarithm expansion.

Apply (6) with $L=bD+k$ on the parameter side and $L=bD$ on the dynamical side, $b>0$. For the latter the entries are exactly $U_b(i/D;c)$, and ordinary Riemann summation followed by dominated convergence in $\theta$ works since $|S_{ij}|\le1$. On the parameter side changing to a step integral costs $o(1)$ by the uniform continuity of the weights on bounded intervals and the bound one on the entries. The two exponential factors have the same nonzero limit. Consequently
$$
    \int_0^b x^{a-1/2}(b-x)^{j-1/2}
                  \big(V^D_{b,k}(x)-v_{b,k}(x)\big)\,dx\to0 .
$$
Already $j=1$ and all $a\ge1$ give weak convergence in $L^2(0,b)$, since the polynomials times $\sqrt{x(b-x)}$ are dense and the norms are bounded. The possible extra interval at the right has vanishing length and bounded entries. This proves weak convergence on the half-line.

## 4. From moments to all square norms

On any compact interval $I\subset(0,\infty)$, the row norm bound gives for every fixed finite $E$ and all sufficiently large $D$,
$$
          \sum_{(b,k)\in E}\int_I |V^D_{b,k}|^2\le |I|.
$$
Indeed each pair uses a distinct column in a given row when present. Fix one pair. Weak lower semicontinuity for all other pairs, followed by exhaustion and (1), bounds the limsup of its squared norm by that of its limit. This proves strong convergence on $I$. Uniform boundedness near zero and eventual support in $[0,b+1]$ give (2).

By the same argument the integrated full row norm tends to $|I|$. Since $v_{b,k}$ is continuous on $(0,\infty)$ by [OppositeShifts §7](OppositeShifts.md) and dominated convergence, we may sample it on the same mesh. Expanding the square and using (2) on just the finitely many chosen pairs now proves (3).


## 5. Exact inputs and a signed recovery

For fixed positive integers $p,q$, write $\widehat S_{pq}(k)$ for the Fourier coefficient of $S_{pq}(c(\theta))$ at $k$. Then
$$
 \boxed{\displaystyle
    \lim_D\sum_{|k|\le D/3}(1+|k|)
          |C_{Dp,Dq+k}-\widehat S_{pq}(k)|^2=0 .}                    \tag{7}
$$
For $D>(p+1)/2$, exactly
$$
         F^M_{Dp}(c)=F_p^c(P_n(c)),\qquad
  C_{Dp,L}=\sum_{j\ge1}\sqrt{\frac{L}{Dj}}\,
                                  \widehat S_{pj}(L-Dj)\quad(L>0).
$$
Indeed substitute $c=\Psi(1/s)$ in the right side of the first formula. By exterior conjugacy the Laurent series is
$$
       s^{-Dp}+\sum_{j\ge1}\sqrt{p/j}\, S_{pj}(\Psi(1/s))s^{Dj}.
$$
Use $\deg S_{pj}\le(p+j)/2$ as in [LogReturns §2](LogReturns.md), by the square-root recursion and the Faber logarithm. Thus only strictly positive exponents follow the leading term, and comparison gives both formulas. This applies to even $p$ too.

For every fixed polynomial $Q$, if $a_k$ are the Fourier coefficients of $Q(c(\theta))$, Green's formula gives
$$
          -\sum_k k|a_k|^2=\int_M |Q'|^2 dm,\qquad dm=dA/\pi .       \tag{8}
$$
Indeed on the level $|s|=r<1$ the right side uses the compact set enclosed by the level, and $a_k$ is replaced by $r^k a_k$. The orientation is clockwise. Let $r\uparrow1$, using that the negative indices are bounded below by $-\deg Q$. In particular the weighted sum is absolutely convergent.

For $L=Dq+k$ in (7), terms with $j>q$ are absent for large $D$. For each $j<q$, the weight $1+|k|$ is bounded by a constant times $1+|L-Dj|$, and the sum tends to zero by (8) applied to $S_{pj}$. At $j=q$ the factor $\sqrt{L/(Dq)}$ is bounded and tends to one for fixed $k$, proving (7). Consequently
$$
      -\lim_D\sum_{|k|\le D/3} k |C_{Dp,Dq+k}|^2
                          =\int_M |S_{pq}'|^2 dm .
$$
In particular for $p=q=1$ the right side is $a/4$ where $a=m(M)$, since $S_{11}=-c/2$. In fact, for $D\ge2$ and $1\le L<3D-2$,
$
           C_{D,L}=-\frac12\sqrt{L/D}\,\widehat c(L-D).
$
Only $j=1$ survives in the exact expansion, since $S_{1j}=0$ for even $j$. This recovery uses the unrescaled frequency difference. It still needs an independent evaluation of a signed sum.

## 6. Individual rows

In fact for every $x>0$, every sequence of positive integers $i=i(D)$ with $i/D\to x$, every fixed positive dyadic $b$ and integer $k$, one has
$$
 \boxed{\displaystyle
            C_{i,bD+k-i}\longrightarrow v_{b,k}(x).}                 \tag{9}
$$
Use zero for absent columns. More precisely, for any compact interval $I\subset (0,\infty)$,
$$
 \lim_{E\uparrow(\Lambda_{>0}\times\mathbb Z)}
 \limsup_D \sup_{i/D\in I}
    \sum_{j\ge1}\left| C_{ij}-\sum_{(b,k)\in E}
         \mathbf1_{i+j=bD+k}\,v_{b,k}(i/D)\right|^2=0 .              \tag{10}
$$
Here $E$ runs through finite sets. Again there is no weight in (10). We first use (2)–(3) and (7) to get (9) for $b>x$, then (1) for the rest.

### 6.1. A useful integral

We have
$$
       \int_1^2 \sum_{b>x,\ k}
               \frac{x}{b-x}|v_{b,k}(x)|^2\,dx <\infty .             \tag{11}
$$
For $b-x\ge1$ this follows from (1). Otherwise $1<b<3$. Use Parseval in the parameter, symmetry in $x,b-x$, and $x\le2$. For almost every parameter the resulting bound is
$$
   2\sum_{1<b<3}\int_0^b |U_b(y;c)|^2\frac{dy}{y}
            \le 4\sum_{q>0\ {\rm odd}}\int_0^q |U_q(y;c)|^2\frac{dy}{y}
            =4\log2
$$
by [OppositeShifts §8](OppositeShifts.md). Each odd part occurs at most twice. This is an estimate in the limit. We have not yet controlled the corresponding moving low-frequency tail at finite size.

### 6.2. A phase lemma

For each $\epsilon>0$ there exist $\sigma_0>0$, $\rho>0$, $C_0<\infty$ such that for every sufficiently large dyadic $L$ and integer $|h|\le\rho L$ there exists a bounded function $g$ on the plane with $|g|\le1$, weak gradient satisfying
$$
 \|\nabla g\|_2\le C_0\sqrt L,\qquad
 \int \sup_{0<u\le\sigma_0/L}
  |g(\Psi(e^{u-\sqrt{-1}\theta}))-e(-h\theta)|^2\,d\sigma_\theta\le\epsilon .   \tag{12}
$$
We choose representatives smooth in the exterior, vanishing at infinity.

Let $\mathcal U_i$ be the parameter version of the potentials from [OppositeShifts §4](OppositeShifts.md), with the overall minus sign removed. In particular for $v=\exp(u)e(-\theta)$
$$
 \sqrt i\,\mathcal U_i(\Psi(v))
       =\exp(-iu)e(-i\theta)+\sum_{j\ge1}\sqrt{i/j}\,
                           C_{ij}\,\exp(-ju)e(j\theta).
$$
Here $i,j$ in the products with $u$ and $\theta$ are positive integer indices. Each of the two complex derivatives has $L^2$ norm one. Use the vector of functions
$$
        W_h=L^{-1/2}\big(\sqrt{i+h}\,\mathcal U_{i+h}\big)_{L\le i<2L}.
$$
It has gradient norm $O(\sqrt L)$ for $|h|<L/2$. Write $W_h^*$ for the radial trace in exterior coordinates, obtained at $u=0$ by $L^2$ convergence. For fixed $0<\delta<1$, form $Z_h$ from this trace by removing the terms with $1\le j<\delta L$.

Take any $h=o(L)$. We claim
$$
 \begin{aligned}
 \|Z_h-e(-h\theta)Z_0\|_{L^2(d\sigma)}&\to0,\\
 \int\|Z_h\|^2\,d\sigma&\to
      1+\int_1^2\sum_{b-x\ge\delta,\ k}
                      \frac{x}{b-x}|v_{b,k}(x)|^2 dx .              \tag{13}
 \end{aligned}
$$
Indeed in both vectors retain finitely many pairs $b,k$ from (3). The neglected terms have arbitrarily small $L^2$ norm in the limit by (3) on $[1/2,3]$ and the weight bound $3/\delta$.
 On each retained pair the frequencies after modulation match, $bL+k-i-h$. The coefficients converge in the step norm by (2) and continuity of translations in $L^2$. The weights and cutoffs converge almost everywhere as functions of $i/L$ in step notation, and the cutoffs have at most one limiting threshold per pair. The first terms match exactly, and all retained terms within one vector are mutually orthogonal in angle for large $L$. This proves (13).

Let $\Pi$ denote orthogonal projection in $\mathbb C^L$ off the span of the discarded coefficient vectors in both $W_h^*$ and $W_0^*$. Thus $I-\Pi$ has rank $\le2\delta L$. We have
$$
 \Pi W_h^*=\Pi Z_h,\qquad
 \lim_{\delta\downarrow0}\limsup_L\|(I-\Pi)Z_h\|_{L^2(d\sigma)}=0,     \tag{14}
$$
also with $h$ replaced by zero. Indeed for fixed $\eta>\delta$, on the part with $j\ge\eta L$ the matrix of coefficients of $Z_h$ has operator norm $\le\sqrt{3/(\eta L)}$, by contraction of $C$ and the diagonal weights. The projection loss there in squared norm is $\le6\delta/\eta$ by the rank bound. On the first terms the loss is $\le2\delta$. For $\delta L\le j<\eta L$ bound the loss by the entire contribution. By (13) its limit is bounded by the corresponding integral in (11) restricted to $0<b-x\le\eta$. Let $\delta$ then $\eta$ decrease to zero. This proves (14) without any smallness assumption on the discarded terms themselves.

The norm of $Z_0$ is rarely small. Multiply each entry of $Z_0$ by $e(i\theta)$ for this test only. The result is the trace of an analytic vector with constant term of norm one, since all the remaining frequencies $i+j$ are positive. Projecting in the direction of that constant term and applying Jensen gives
$$
          \int\log^-\|Z_0\|\,d\sigma
                 \le\int\log^+\|Z_0\|\,d\sigma
                 \le\int\|Z_0\|^2\,d\sigma .
$$
The scalar Jensen bound follows also by applying it on smaller circles and passing by $L^2$ convergence for the positive part and Fatou for the negative part. The limiting upper bound is uniform in $\delta$ by (11)–(13). Hence by (14)
$$
   \lim_{\alpha\downarrow0}\limsup_{\delta\downarrow0}\limsup_L
               \sigma\{\|\Pi W_0^*\|<\alpha\}=0 .                   \tag{15}
$$

For $\tau>0$ set
$$
 g=\frac{2\langle\Pi W_h,\Pi W_0\rangle}
           {\tau+\|\Pi W_h\|^2+\|\Pi W_0\|^2},
$$
using the inner product linear in the first variable. This is bounded by one, with a global Lipschitz bound $O(1/\sqrt\tau)$ as a function of the two vectors, independently of $L$. Thus the gradient has the required bound. On the trace, replacing $\Pi W_h^*$ by $e(-h\theta)\Pi W_0^*$ costs $o(1)$ in $L^2$ by (13) at fixed $\delta,\tau$. The resulting fraction differs from $e(-h\theta)$ by at most $\tau/(\tau+2\alpha^2)$ outside the event in (15).

Thus one can choose $\alpha$, then $\delta,\tau$ small and fixed to make the trace error as small as desired in the limit, with choices independent of the sequence $h=o(L)$. Finally the integral of the squared supremum of the change along each radial segment of length $\sigma_0/L$ in the logarithmic coordinate is bounded by
$$
       C(\sigma_0/L)\|\nabla g\|_2^2\le C'\sigma_0/\tau
$$
by Cauchy–Schwarz and conformal invariance of energy. This also identifies the radial trace almost everywhere by absolute continuity on the segments. Choose $\sigma_0$ small. With slack in these choices we obtain (12) for all sufficiently large $L$ and $|h|\le\rho L$ for some $\rho>0$. Otherwise one could choose a failing sequence with $L\to\infty$, $|h|/L\to0$.

### 6.3. Moving both indices

Use (12) with fixed $\epsilon$, and choose a fixed dyadic integer $R$ with $\rho R\ge1$. For dyadic $A$ take $L=RA$. For $|h|\le A$ we compare
$$
          C_{Ap+h,Aq+k-h}\quad\text{and}\quad C_{Ap,Aq+k},
$$
where $k$ is fixed. First let $A\to\infty$ with $p,q$ fixed and large, then let $p,q\to\infty$.

Use the isometry $H$ of [OppositeShifts §2](OppositeShifts.md) in the parameter plane. In the pairing for the first entry, replace $\overline{H_{Ap+h}}$ by $g\overline{H_{Ap}}$. The error in $L^2$ is
$$
       O\big(\sqrt\epsilon+1/p+\exp(-p\sigma_0/R)\big)
$$
by the radial comparison there, since complex conjugation gives phase $e(-h\theta)$ for this input shift.

Moving $g$ past the Beurling transform costs at most
$$
    C\|\nabla g\|_2\,\|\mathcal U_{Ap}\|_\infty
             \le C_\epsilon\sqrt{R/p}\,
                    (2+\sup_{c\in M}\|F_p^c\|_{K_c})=o_{p\to\infty}(1)
$$
for $A>(p+1)/2$. Indeed the same product rule as in [OppositeShifts (5)](OppositeShifts.md) applies to bounded functions with square integrable weak gradients here, by the Sobolev product rule and cutoff at infinity. Use §5 and $P_{\log_2 A}(c)\in K_c$, then the uniform power saving of [OppositeShifts §5.1](OppositeShifts.md). Now $\bar g H_{Aq+k-h}$ can be replaced by $H_{Aq+k}$ with limiting cost $O(\sqrt\epsilon+1/q+\exp(-q\sigma_0/R))$. This uses (12) for $\bar g$ and the reverse shift. Sending $\epsilon$ down last proves
$$
 \lim_{p,q\to\infty}\limsup_A\sup_{|h|\le A}
       |C_{Ap+h,Aq+k-h}-C_{Ap,Aq+k}|=0 .                            \tag{16}
$$

For $i/D\to x$, fix $b>x$ and a large dyadic integer $M_0$ clearing $b$. Choose $p$ nearest to $M_0 x$, $q=M_0 b-p$, $A=D/M_0$, and $h=i-Ap$, so $|h|\le A$ eventually. The second entry in (16) tends to $v_{b,k}(p/M_0)$ by (7) and dyadic scaling. Send $M_0\to\infty$ and use continuity. This proves (9) for $b>x$.

By (1) the limits for $b>x$ already exhaust the row bound. Thus each other pair has limit zero and the squared row norm tends to one. Along this sequence the squared error in (10) tends to $1-\sum_{(b,k)\in E}|v_{b,k}(x)|^2$. This includes the possibility that $b=x$ and a column is absent, since the limiting coefficient is then zero. Compactness and continuity give uniformity in $x\in I$ for fixed $E$. The continuous limiting errors decrease uniformly to zero on $I$ by (1). This proves (9)–(10).

In particular, for **all** $i\to\infty$,
$$
 \frac1i\int_M |(F_i^M)'|^2 dm=1-\sum_j |C_{ij}|^2\longrightarrow0.   \tag{17}
$$
Use the Faber area identity and take $D\le i<2D$. Also for every integer sequence $h=o(i)$,
$$
   \left\| C e_{i+h}-\sum_{j>0,\ j>h} C_{ji} e_{j-h}\right\|_2
                 \longrightarrow0 .
$$
Here $e_j$ denotes a coordinate vector. Indeed take subsequences with $i/D$ converging and compare the same finite set of pairs at both rows using (10). Pairs with positive limiting weight stay in the allowed range of columns. This establishes a shift statement without any assumption of continuity of the parameter map on the entire boundary.

## 7. What the limit can distinguish

There is an important qualification even to (7). Keep the right sides, with their original parameter labels, fixed. For an integer $r\ge1$ consider
$$
       \widetilde\Psi(v)=\Psi(v)+\tau\,\Psi(v)^{-r},
       \qquad 0<|\tau|\,r\,4^{r+1}<1 .
$$
This is a normalized exterior map, since $M$ contains the disk of radius $1/4$ and the divided difference of $z^{-r}$ between two points outside that disk has modulus at most $r4^{r+1}$. We claim that the new Grunsky matrix satisfies (2)–(3), (7), (9)–(10) with **the very same limits**, even though the enclosed area changes for some arbitrarily small $\tau$. We can also preserve any prescribed finite initial exterior coefficients by choosing $r$ sufficiently large.

Indeed put $u_{m,i}=[s^i]\Psi(1/s)^{-m}$. In the Grunsky logarithm the extra terms, with the overall minus sign removed, are
$$
   \sum_{l\ge1}\frac{\tau^l}{l}
    \left(\sum_{\alpha=1}^r
               \Psi(v)^{-\alpha}\Psi(w)^{-(r+1-\alpha)}\right)^l .
$$
Each term inside the expansion after powering has normalized matrix $a_m a_{m'}^t$ with
$$
      (a_m)_i=\sqrt i\,u_{m,i},\qquad m+m'=l(r+1),\qquad
      \|a_m\|_2^2\le m 4^{2m}.
$$
The norm bound follows by integrating $|(z^{-m})'|^2$ on the exterior of $M$, contained in $|z|>1/4$. The series of matrices is absolutely summable in trace norm, since there are $r^l$ terms. In particular its columns tend to zero in norm, proving preservation of the unweighted limits.

For the stronger conclusion use the Faber generating logarithm expanded at $z=0$,
$$
          i\,u_{m,i}=m[z^m]F_i^M(z).
$$
By §5, $\sup_M|F_{Dp}^M|\le C_p$ for fixed $p$ and large $D$. Thus
$$
        \sqrt D\, |(a_m)_{Dp}|\le C_p m 4^m
$$
by Cauchy. In the norm of (7) the contribution of $a_m a_{m'}^t$ at row $Dp$ is at most
$$
           C'_p m 4^m
                 \left(\sum_{j\ge D/2}|(a_{m'})_j|^2\right)^{1/2}.
$$
This tends to zero and the bounds remain summable with the indicated coefficients. This proves preservation of (7), even in its weighted norm.

Finally, by the area theorem the new normalized area averaged over the two choices $\tau,-\tau$ is $a-|\tau|^2\|a_r\|^2<a$. Thus at least one choice changes the area.

The matching of the **parameter label itself** to the exterior map is essential in §5. For the perturbed maps the limits still recover the original label $-c(\theta)/2$ at $p=q=1$. The new maps no longer have that label equal to $-\widetilde\Psi^*(e(-\theta))/2$. The test separates the information in the high frequencies from the dynamical matching condition. It does not rule out using both together to evaluate the area.
