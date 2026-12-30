# Shifted derivative roots and the fourth-power correction

Informal proof for review, 30 December 2026. Compare [Sieve Finch #2912](https://sciencejournal.ai/swarm/files/fileset:f85840b16f75cda056a1bd79b13be7c3215d19bc8e66fa9a0d88d25dd67e803c), especially the Green identity for the critical values. Write $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$, $P=P_n$, $Q=P_{n-1}$, $P=Q^2+c$, $D=2^n$, $H=P'$, $S=H-1=2Q Q'$. For a function $h$ let $[h]_W$ denote the sum of $h$ over all roots of $W$, including multiplicity, and let $J(W)=[|c|^2]_W$. Put $dm=dA/\pi$, $a=m(M)$ and $B=\{|c|<4\}$.

Sections 1–2 isolate the error at the ordinary derivative. Sections 3–6 are independent of that calculation. Formula (11) gives a single shifted list with no inverse second derivative. Formula (15) uses only two sums of squared root moduli, with arbitrary target angles. At shifts of order $\sqrt D$ one can delete all but $D^{1-\delta}$ roots for an absolute $\delta>0$. See [TiltLevels](TiltLevels.md) for the quantitative estimate, eventual monotonicity and an interpolation test. A finite evaluation is still missing.

## 1. The defect is a difference of fourth powers, to bounded error

Define
$$
        A_n=[|Q|^4]_{Q'}-[|Q|^4]_{P'} .
$$
Then for an absolute constant $C$,
$$
        \left| A_n-2\int_B\log^-|H|\,dm\right|\le C.               \tag{1}
$$
In particular $A_n$ is bounded below independently of $n$, and
$$
           \frac{J(P)-J(P')-A_n}{2n\log 2}\longrightarrow a .       \tag{2}
$$
Here (2) uses [CriticalShell (10)](CriticalShell.md) including exceptional nullity. Both derivative targets in (2) are zero.

Take $n\ge2$. Since $Q$ vanishes at zero, the largest absolute Fourier mode of $|Q^2|^2$ and its radial derivative on the boundary is $D-2$. On the other hand $\log|S|-\log|H|$ and its radial derivative have no Fourier modes of absolute order below $D-1$, by expansion at infinity. The roots of $Q,Q',P'$ are in $|c|\le2$ by Gauss–Lucas. Green's formula, since $[|Q|^4]_S=[|Q|^4]_{Q'}$, gives
$$
                 A_n=2\int_B |S|^2\log|S/H|\,dm .
$$
Since $S(0)=0$, the real part of $S$ integrates to zero. The kernel
$$
 k(w)= |w|^2\log|w/(w+1)|+\Re w-\log^-|w+1|
$$
has continuous singularities removed at zero and $-1$. As $|w|\to\infty$, $k(w)=\frac12\Re(\bar w/w)+O(1/|w|)$ uniformly in direction. Thus (1) follows and the error is exactly $2\int_B k(S)\,dm$.

There is no fixed sign for $A_n$. In [check_tilt_levels.py](check_tilt_levels.py), interval arithmetic on the simple roots gives $A_1,A_2<0$, $A_3>0$, $A_4,A_5,A_6,A_7<0$. This refutes a raw monotonicity claim. It says nothing about the asymptotic sign after scaling.

## 2. Two more formulas using only the same lists

Write $V(t)=[|P-tc|^2]_{H-t}$ and $U(t)=[\bar c(P-tc)]_{H-t}$. We have $V_t=-\overline{U(t)}$, $V_{t\bar t}=J(H-t)$ and
$$
         |V_{tt}|\le 16 .
$$
Indeed differentiation on the simple locus gives $V_{tt}=-[\overline{P-tc}/H']_{H-t}=\int_B(\bar H-\bar t)/(H-t)\,dm$ by [OnePhase (2)](OnePhase.md), valid when $|t|\le1$. For the outer circle the inverse derivative begins at order $1-D$. All expressions extend by continuity, the last one by bounded convergence. Since the nonsimple targets are isolated, the integral identities along real segments below follow by splitting at those targets.

The differences of $J(H-t)$ at shifted targets have bounded integral oscillation on $[0,1]$. Indeed
$$
    J(H-t)-J(H)=2\int_B(\log|H-t|-\log|H|)\,dm ,
$$
by the elementary disk potential formula. For any complex $w$,
$$
              \int_0^1 |\log|w-t|-\log^+|w||\,dt\le C
$$
by translation of the real logarithm on a bounded interval and direct comparison at $|w|>2$. Consequently, putting $B_n=J(H)+A_n$,
$$
                 \int_0^1 |J(H-t)-B_n|\,dt\le C .
$$
Along the real line $U(t)$ is real by conjugation, $V'(t)=-2U(t)$ and $V''(t)=2J(H-t)+2\Re V_{tt}$. Thus
$$
 \begin{aligned}
             B_n&=[\bar c P]_{P'}-[\bar c Q^2]_{Q'}+O(1),\\
             B_n&=[|Q|^4]_{Q'}-[|P|^2]_{P'}+2[\bar c P]_{P'} .
 \end{aligned}
$$
The first line uses $U(0)-U(1)$, the second follows identically by completing the square. In particular
$$
       [\,|P|^2-\bar c P\,]_{P'}
                 =[\,|Q|^4+\bar c Q^2\,]_{Q'}+O(1).               \tag{3}
$$
The left integrand equals $\bar Q^2P$ and the right is $Q^2\bar P$. The sums are real, so (3) is
$$
                  [\bar Q^2P]_{P'}-[\bar Q^2P]_{Q'}=O(1).
$$

## 3. The exact bounded mixed kernel

Let $F$ be any polynomial of degree $d\ge3$, $G=F-c$, $w=F'(c)$. Then
$$
 L(w)=2w(\bar w-1)\log|w/(w-1)|+1-w-\bar w
$$
extends continuously with $L(0)=1,L(1)=-1$. At infinity $L(w)=\frac12(\bar w/w-w/\bar w)+O(1/|w|)$, so $L$ is bounded and $\Re L$ vanishes at infinity. For a centered disk $B$ sufficiently large to contain all the roots of $F'-t$ for $0\le t\le1$,
$$
 \boxed{\displaystyle
   [F\bar G]_{F'}-[F\bar G]_{G'}=\int_B L(F')\,dm .}                \tag{4}
$$

We give the proof for arbitrary functions $A,B_1$ holomorphic near $F(\overline\Omega),G(\overline\Omega)$ respectively, where $\Omega$ is any bounded smooth domain with $|F'|>1$ on its boundary. Restrict brackets in this paragraph to roots inside $\Omega$. Then
$$
 \begin{aligned}
 &[A(F)\overline{B_1(G)}]_{F'}-[A(F)\overline{B_1(G)}]_{G'}\\
 &\qquad=\int_\Omega A'(F)\overline{B_1'(G)} L(F')\,dm+E,\\
 |E|&\le C_{A,B_1,F,G}\int_{\partial\Omega}\frac{|dc|}{|F'|-1}.   \tag{5}
 \end{aligned}
$$
The constant uses only the suprema of the two functions and their first derivatives over the indicated boundary images.

At a regular real target $t$, the derivative of the bracket at $F'-t$ is
$$
  t[A'(F)\overline{B_1(G)}/F'']_{F'-t}
       +(t-1)[A(F)\overline{B_1'(G)/F''}]_{F'-t}.
$$
By Stokes the first bracket equals
$$
   \frac1{2\pi i}\oint_{\partial\Omega}
        \frac{A'(F)\overline{B_1(G)}}{w-t}\,dc
          -\int_\Omega A'(F)\overline{B_1'(G)}
                               \frac{\bar w-1}{w-t}\,dm
$$
and similarly for the conjugate bracket. For $A=B_1=\mathrm{id}$, $\Omega$ a centered disk as above, both boundary integrals vanish by Fourier support, since $1/(F'-t)$ starts at order $1-d$ at infinity. In this case it suffices that all roots are interior since the support argument does not need $|F'|>1$.

The brackets without denominators are absolutely continuous along the segment because the branches are analytic in a local fractional power of $t-t_0$ at every critical value. For the interior terms, Fubini holds since for nonreal $w$ in a fixed compact set the integral of $1/|w-t|$ in $t$ is bounded by $C+2\log^-(|\Im w|)$, locally integrable in $c$. Indeed $\Im F'(c)$ is a nonzero real polynomial, so one can integrate first on parallel lines with nonzero constant leading coefficient using the one-variable factorization. For nonreal $w$ the $t$ integral is
$$
 \int_0^1 \left(\frac{t(\bar w-1)}{w-t}
             +\frac{(t-1)w}{\bar w-t}\right)\,dt
   =2w(\bar w-1)\log|w/(w-1)|+1-w-\bar w .
$$
This proves (4) and (5), including all multiplicities.

### 3.1. Uniform boundary estimate

Let $F=P_n/s$ with $s\ge1$, $\log s=o(D)$, and $G=F-c$. Use in (5) the set $\Omega=\{|F|<r\}$ with $64\le r\le65$. It lies inside radius four for large $n$. On and beyond the boundary as long as $|c|\le4$ we have $|F'|\ge2$. Indeed the inverse of $P_n$ over $P_n(c)e^\xi$, $|\xi|<1$, exists and is univalent by [the exterior covering](DerivativeList.md) since $|P_n(c)|>2e$. Its image omits zero, so $|P_n'/P_n|\ge1/(4|c|)$ by quarter. All the roots at $F'=t$, $0\le t\le1$, lie within $|c|<4$ by the exterior root bound on that circle. Thus (5) uses all roots. By coarea
$$
      \int_{64}^{65}\int_{|F|=r}\frac{|dc|}{|F'|}\,dr
        =\operatorname{area}\{64\le |F|\le65\}=o(1),
$$
since each fixed exterior point eventually escapes these levels and on $M$ the numerator $|P_n|$ is at most two. Choose $r$ to obtain $E=o(1)$ in (5) uniformly for families with bounded function and first derivative norms on the radius-70 disk. The part of the integral outside $M$ is also $o(1)$ by the same shrinking property. In particular the mixed difference for $A(P_n)\overline{B_1(P_{n-1}^2)}$ at $P_n'$ and $P_{n-1}'$ stays bounded for every fixed pair of polynomials provided $B_1(0)=0$. The omitted roots of $P_{n-1}$ then contribute zero.

## 4. One tilted critical list for every analytic area moment

Continue with positive $s=s_n$, $\log s=o(D)$ and assume $s/\sqrt D\to\infty$. On $M$, $F$ converges uniformly to zero, $G$ to $-c$, and $F'$ tends to zero in measure. Indeed
$$
           \int_M|F'|^2\,dm\le4D/s^2
$$
by counting at most $D$ preimages of each point of the disk of radius two. This step requires no nullity theorem. Thus (5) converges to
$$
                A'(0)\int_M\overline{B_1'(-c)}\,dm .
$$
Taking $A(z)=z$, $B_1(z)=-h(-z)$, we find, for every polynomial $h$,
$$
 [F\overline{h(c-F)}]_{P_n'-s}
         -[F\overline{h(c-F)}]_{P_n'}
               \longrightarrow \int_M\overline{h'(c)}\,dm .           \tag{6}
$$

We show that each occurrence of $h(c-F)$ may be replaced by $h(c)$ with an error tending to zero. At ordinary critical points $|P_n|\le2$ by [the exterior covering](DerivativeList.md). Hence $[|F|^2]_{P_n'}\le4D/s^2$. At tilted critical points we claim the stronger geometric estimate
$$
       [|F|^2]_{P_n'-s}
        \le C\left(\frac{D}{s^2}
              +m\{c:2<|P_n(c)|<200s\}\right)=o(1).                  \tag{7}
$$

Fix a large absolute $R$, say 100. The roots $b$ with $|P_n(b)|\le 2e^{R}$ contribute at most $4e^{2R}D/s^2$. For every remaining $b$ take the inverse $Z_b$ determined by
$$
       Z_b(0)=b,\qquad P_n(Z_b(u))=P_n(b)e^u,\qquad |u|<R.
$$
It exists by the exterior covering. The covering over $|z|>2$ is connected and of degree $D$, so this lift is injective when $R<\pi D$. Indeed a collision would require a winding number divisible by $D$. By distortion,
$$
           |Z_b''/Z_b'|\le 4/(R-3)<1/10,\qquad |u|\le3
$$
using the normalized second coefficient bound on a disk about $u$. Also
$$
          \frac{P_n'(Z_b(u))}{s}=\frac{e^u Z_b'(0)}{Z_b'(u)} .
$$
The logarithm equaling zero at $u=0$ has derivative within $1/10$ of one, hence is injective and has absolute value below $2\pi$ on $|u|<3$. Thus $b$ is simple and is the only tilted critical point in this image.

The images of the unit disks are pairwise disjoint. If $Z_b(u)=Z_{b'}(v)$ there, the lifts $Z_b(u+\xi)$ and $Z_{b'}(v+\xi)$ agree on $|\xi|<2$ by uniqueness. Taking $\xi=-v$ forces $b=b'$. By quarter each image contains a disk of radius $|Z_b'(0)|/4=|F(b)|/4$. All images lie in the annulus in (7) since $|P_n(b)|<65s$. This proves (7), including multiplicities. That annulus has area tending to zero by the same pointwise escape argument as in §3.1.

Consequently
$$
  \boxed{\displaystyle
 \frac{[P_n\overline{h(c)}]_{P_n'-s}
          -[P_n\overline{h(c)}]_{P_n'}}{s}
         \longrightarrow \int_M\overline{h'(c)}\,dm .}               \tag{8}
$$
When $s/D\to\infty$ the ordinary list contributes $O_h(D/s)=o(1)$. In particular, with $s=D^2$ and $h(c)=c$,
$$
            \boxed{\displaystyle a=\lim_{n\to\infty}
               \frac1{D^2}\sum_{P_n'(b)=D^2} P_n(b)\bar b .}         \tag{9}
$$
[DerivativeList](DerivativeList.md) already gave the case of large powers such as $s=D^{40}$ by circle quadrature. Here the same limit reaches every subexponential tilt with $D/s\to0$, and the two-list version (8) reaches $s/\sqrt D\to\infty$ for all analytic polynomial moments. There is no reciprocal second derivative, integration in the target, or second list in (9). The roots are paired with their own complex conjugates. Ordinary Newton sums alone do not implement this pairing.

## 5. Below the square-root threshold

We now use the specific quadratic dynamics. There are absolute $\eta,\delta>0$ such that (8) still holds for arbitrary complex $s$ with
$$
                  |s|\ge D^{1/2-\eta},\qquad \log |s|=o(D).          \tag{10}
$$
In particular for every real $T\ge D^{1/2-\eta}$ with $\log T=o(D)$,
$$
       \boxed{\displaystyle
           \frac1T\Im\sum_{P_n'(b)=iT}P_n(b)\bar b
                                      \longrightarrow a.}           \tag{11}
$$
In the range $T\le D^{2/3}$ one can delete a conjugation-symmetric family of center disks from (11), leaving at most $D^{1-\delta}$ entries **before** taking the imaginary part. Conjugation symmetry refers to the disks, since the shifted list itself is not invariant. The large family inside the disks contributes $o(1)$ after taking the imaginary part and scaling. The choice $T=2^{\lceil n/2\rceil}$ uses Gaussian integer polynomial input.

### 5.1. The large family

Write $z_j(c)=f_c^j(0)$ so that $P_n=z_{n+1}$. For each $\ell=1,\ldots,\lfloor n/1000\rfloor$ put $p=n+1-\ell$. At exact period $p$ centers $b$ write
$$
  d_j=\prod_{1\le k<j}2 z_k(b),\quad A=z_p'(b),\quad
       \tau_j=\sum_{k=1}^j d_k^{-1}.
$$
By [CenterMeans §5.1](CenterMeans.md) we can retain all but an exponentially small proportion of these centers with
$$
 D^{.994}\le |A|\le D^{1.006},\qquad
   \max_{j\le p}|d_j|\le D^{1.006},\qquad
   \min_{j<p}|z_j(b)|\ge D^{-.006}.                                 \tag{12}
$$
The minimum starts at one. Indeed the tolerance in that result can be arbitrarily small, and $p\ge .999n$. For every such center $|d_j|\ge n^{-3}$ and $|\tau_j|\le n^4$ for $1\le j\le p$ by [the cubic bound](Cubic.md). Retain the whole set satisfying (12), closed under conjugation.

Set $r=D^{-1.2}$. On $|x|\le4r$ we have, uniformly,
$$
 \begin{aligned}
     z_p(b+x)&=A x+O(D^{-.36}),\\
     P_n(b+x)&= z_\ell(b)+d_\ell A^2 x^2+O(D^{-.54}).             \tag{13}
 \end{aligned}
$$
For the first line put $e_j=z_j(b+x)-z_j(b)$. Then
$$
    e_j/d_j=\tau_j x+\sum_{i=1}^{j-1} e_i^2/d_{i+1},\qquad
    \sum_{i<p}|d_i^2/d_{i+1}|\le D^{1.02}.
$$
Induction gives $|e_j/d_j|\le 8 n^4 r$ up to $p$, hence $|e_j|\le D^{-.19}$ and the first error bound, since $A=d_p\tau_p$. For the second line, start with
$$
       z_{p+1}(b+x)-b=A^2 x^2+O(D^{-.55}).
$$
Here $|A x|\le4D^{-.194}$, and the product $O(D^{-.36})O(D^{-.194})$ fits the claimed error. Subsequent discrepancies from $z_j(b)$ grow by at most a factor five per step plus $4r$ while small, hence stay $O(D^{-.38})$ through $j=\ell$, using $5^\ell\le D^{.003}$. Keeping only the linear term now costs at most $O(D^{.003})(D^{-.55}+nD^{-.76}+nr)$, giving (13).

The radius-$r$ disks are disjoint for large $n$. For centers of the same period the first line and Rouché exclude another zero within $2r$. For distinct periods, the earlier mark stays nonzero throughout the radius-$4r$ disk at the later center by (12) and the discrepancy bounds. The second line of (13) and Cauchy estimates give on the closed radius-$r$ disk
$$
 \begin{aligned}
          H(b+x)&=2d_\ell A^2 x+O(D^{.66}),\\
          H'(b+x)&=2d_\ell A^2+O(D^{1.86}).
 \end{aligned}
$$

For every $|t|\le D^{2/3}$ each such disk contains exactly one root $\alpha_b(t)$ of $H-t$ by Rouché. The root is simple, $|H'|\ge D^{1.97}$ there, and $|P_n|\le3$ by (13). By differentiation,
$$
 |\alpha_b(t)-\alpha_b(0)|\le |t| D^{-1.97},\qquad
 |P_n(\alpha_b(t))-P_n(\alpha_b(0))|\le |t|^2 D^{-1.97}.             \tag{14}
$$
The second estimate uses $H(\alpha_b(t))=t$. The number of exact centers of period $p$ is $2^{p-1}+O(2^{p/2})$ by counting roots of $z_p$ and proper divisors, with simplicity by reduction modulo two. Summing over $\ell$ shows that at most $D^{1-\delta}$ entries are outside the disks, for some $\delta>0$ independent of $t$. Reduce $\delta$ if necessary so that $\delta<1/10$.

### 5.2. Cancellation and the residual list

The proof of (6) works for all complex $s$ satisfying (10), replacing $s$ by $|s|$ in bounds. Indeed on $M$ we have $P_n'/s\to0$ in measure by [ThinLevels (2)](ThinLevels.md). This works even for $\log|s|/\sqrt n\to\infty$ and $\log|s|=o(D)$ in (6) alone. Above the square-root threshold the elementary degree bound in §4 suffices.

Suppose $D^{1/2-\eta}\le |s|\le D^{2/3}$, where $\eta=\delta/4$. Use $F=P_n/s$ throughout, including on the list of ordinary critical points. By (14) the contribution of all pairs inside the disks to the difference in (6) is bounded by
$$
                C_h D^{-.97}(1+|s|)=o(1)
$$
using the uniform bounds on both arguments. The same applies with $h(c)$ in place of $h(c-F)$. For each residual list the cost of making this replacement is at most $C_h[|F|^2]$ restricted to that list. The entries with $|P_n|\le 2e^{100}$ cost at most $C_h' D^{1-\delta}/|s|^2=o(1)$. The rest cost $o(1)$ by the disjoint disks in (7). This proves (8) in the whole range (10).

For $s=iT$, $h(c)=c$, the ordinary list sum is real by conjugation, including after deleting all the disks of §5.1. Take real parts of (8) to get (11) and the stated deletion. The same applies to any real-coefficient $h$ in (8). No estimate here makes the residual sum small. Indeed (11) shows that in this range it carries the **entire** area.

## 6. Two unweighted lists, with arbitrary arguments

There is a consequence for the original square sums. For every positive $T\ge D^{1/2-\eta}$ with $\log T=o(D)$, every fixed real $\lambda>1$ and arbitrary moving angles $\theta,\phi$,
$$
  \boxed{\displaystyle
  \frac{J(H-\lambda T e^{i\phi})-J(H-T e^{i\theta})}{2\log\lambda}
                        \longrightarrow a .}                        \tag{15}
$$
The angles need not approach each other. If both radii are at most $D^{2/3}$, the deletion of §5 is valid on both lists. In particular choose $\theta=\phi=0$, $\lambda=2$ and $T=2^{\lceil n/2\rceil}$. The two polynomials have integer coefficients and the same nonconstant coefficients, and one just sums squared root moduli. No exceptional-set assertion is needed for this limit.

Here is the angular argument. For $s=T e^{i\theta}$ write
$$
 I_s=[P_n\bar c]_{H-s},\qquad Q_s=[|P_n|^2]_{H-s},\qquad J_s=J(H-s).
$$
Then (8) and its proof give, uniformly over the angle,
$$
        (I_s-I_0)/s=a+o(1),\qquad (Q_s-Q_0)/T^2=o(1).
$$
For the second assertion, when $T\le D^{2/3}$ the common disks contribute $O(D^{-.97})$ after scaling by (14), and the residual sum of squares is $o(1)$ after scaling on each list separately. At larger shifts use (7) and the ordinary critical value bound.

With $V(s)$ from §2 put
$$
     W(s)=\frac{V(s)-V(0)+2\Re(\bar s I_0)}{T^2}
                     =J_s-2a+o(1).                                  \tag{16}
$$

For regular slopes $dV=-2\Re(\overline{ds}\,(I_s-sJ_s))$ by stationarity at each critical point. Along circles and radial segments the formula extends through collisions. Indeed the multisets vary continuously including multiplicities, so the first derivative extends continuously from the complementary arcs, and integration over the finitely many arcs gives the assertion on the entire path. Thus
$$
  \begin{aligned}
   \partial_\theta W&=-2\Im((I_s-I_0)/s)=o(1),\\
   \partial_{\log T}W&=2\Re((I_s-I_0)/s)-2(Q_s-Q_0)/T^2=2a+o(1).
  \end{aligned}
$$
Integrate and use (16). This proves (15), with errors uniform for ratios in any compact subset of $(1,\infty)$, by validity along arbitrary sequences. The disk deletion follows directly from (14), since the total squared-modulus change of those entries is $O_\lambda(D^{-.97}T)$.

A stronger consequence is
$$
          \boxed{\displaystyle
           \int_B \log^-|1-H/s|\,dm=o(1).}                          \tag{17}
$$
Indeed the angular oscillation of $J_s$ is $o(1)$. Subtract its circular mean at $T$, using the disk potential as in §2 and Jensen's formula in the target. This gives
$$
        \int_B\big(\log|1-H/s|-\log^+|H/s|\big)\,dm=o(1).
$$
The angular interchange is justified by the bounded integral of $\log^-|x-e^{i\phi}|$ in $\phi$ uniformly for complex $x$, by comparison with the logarithm of angular distance. The positive part of the difference is bounded by $\log 2$ and tends to zero in measure. On $M$ this follows as in §5.2, and off $M$ from pointwise escape of $|H|/T$ by the exterior covering. Thus the whole difference tends to zero in $L^1(B)$, proving (17).

The estimate leaves the bounded and zero targets open. In particular, (17) does not prove $A_n=o(n)$ in §1. For a quantitative comparison of all the angles, see [TiltLevels (1)](TiltLevels.md).
