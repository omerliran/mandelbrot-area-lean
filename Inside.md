# How much can a critical orbit expand in parameter area?

Informal mathematics, 27 December 2026. Write
$$
 f(z)=z^2+c,\qquad x_i=P_i(c)=f^i(c),\quad
 D_j=(f^j)'(c)=\prod_{i<j}2x_i,\qquad D_{k,l}=\prod_{k\le i<l}2x_i.
$$
The derivatives in $D_j$ are dynamical. A prime on $P_j$ denotes a parameter derivative. Let $dm=dA/\pi$ and $G(c)=g_c(c)$ for the dynamical Green function $g_c$. For fixed $B\ge0$ and $j\ge1$ put $M_j=\{G\le B2^{-j}\}$. In particular $M_j=M$ is allowed. Define
$$
 V_j=\max_{0\le k\le l\le j}|D_{k,l}|,\qquad
 W_j=\max_{0\le k\le l\le j}\frac{|D_{k,l}|}{|P_l|}.
$$
Values at centers do not affect the integrals. Write $d=2^j$. For fixed $B$ we find
$$
 \boxed{\quad
    \int_{M_j}(V_j+W_j)\,dm\le C_B d^{1/2-\delta},
    \qquad \int_{M_j}V_j^2\,dm\le d^{1+o(1)} .\quad}          \tag{1}
$$
In fact the power in the first estimate can be reduced to $1/4-\delta'$ using the integral means theorem cited in §7. We will also determine the growth exponents for all positive moments of $V_j$ and all moments of $W_j$ of order in $(0,2)$. The exponent two is excluded for the reciprocal estimate even near zero.

## 1. The perturbation question

How large can independent errors be before the orbit changes appreciably? Fix $C>B$ and put
$$
         R(c)=\operatorname{dist}(c,\{G=C/d\})\qquad(c\in M_j).
$$
There exists a uniform $A_j=d^{o(1)}$, depending on $C$, such that any $j+1$ additive errors of size at most $r\le R(c)/A_j$, starting with a perturbation of the initial value, change each orbit point through step $j$ by at most
$$
                         A_j r/R(c).                           \tag{2}
$$
This scale is sharp up to the subexponential factor. Take the same displacement at every step, moving the parameter to a nearest point on $G=C/d$. The Green functions at step $j$ then differ by at least $C-B$. On our bounded sets joint continuity therefore imposes a lower bound on the larger of the parameter displacement and the terminal displacement.

The proof uses the recurrence in both planes. A bound on a dynamical derivative does not follow from an upper bound on the corresponding parameter derivative, since the latter is a sum with possible cancellations. We will show that large relative expansion forces a large logarithmic derivative in the parameter at **some** time through $j$. The proof moves poles of a rational sum to a low positive potential level. If a cancellation persists, we move back to an earlier return while keeping the original precision. Estimates on circles avoiding a controlled number of centers then give (2).

We use standard facts about Green functions and the exterior maps, as in [the estimates for a moving initial value](MarkedStability.md). In particular the orbit on $M_j$ through step $j+1$ is bounded by a constant $H_B\ge 2$, by the escape bound and $g_c(x_{j+1})=2^{j+1}G(c)$. Constants may depend on the fixed cutoff and can change between estimates. Asymptotic estimates are for sufficiently large $j$. No boundary measure theorem is needed.

## 2. Lower bounds and close visits

For §§2–4 let $E_j$ be the parameters in $M_j$ for which no attracting cycle of period at most $j+1$ has multiplier modulus below $1-1/(8(j+1))$. Take $c\in E_j$. We can disregard the countable set of parameters with a repeated or zero orbit point. Uniformly for $0\le i\le j+1$ we have
$$
                 d_i=1/D_i,\qquad |d_i|\le \exp(o(j)).               \tag{3}
$$
Indeed the [bounded-prefix argument](MarkedStability.md#derivative-control-on-bounded-escaping-prefixes) applies with the following modifications. A closed disk mapped into the concentric disk of relative radius $\sigma<1$ by $f^l$, $l\le j+1$, has a fixed point there of multiplier modulus at most $\sigma$ for $f^l$. This follows from Schwarz–Pick after rescaling the target, or from the derivative bound $(\sigma^2-|z|^2)/(\sigma(1-|z|^2))$ at the fixed point in unit coordinates. For $c\in E_j$ such a multiplier must have modulus at least $(1-1/(8(j+1)))^l\ge 7/8$.

In the comparison of successive retained radii in that argument use containment with factor $1/2$, which only changes the constant $c_\delta$ there. For any fixed gap $k$ and drop fraction $\delta>0$, the Taylor contradiction for sufficiently small radii gives a disk sent into the concentric disk with a fixed factor at most $1-\delta/8$. This is also impossible for all sufficiently large $j$ since $(1-1/(8(j+1)))^k\to1$. Thus for each fixed gap there are only boundedly many retained pairs with this gap, exactly as before. The number of retained drops is $o(j)$ uniformly over the prefixes, first at fixed $\delta$, then take $\delta\downarrow0$ to obtain (3) from the telescoping inequalities. The disk about zero argument also gives
$$
                    |f^l(0)|\ge C^{-l}\quad (1\le l\le j+1).
$$
For instance take $C$ large and test the disk of radius $2C^{-l}$. The first step costs $4 C^{-2l}$ and each remaining step costs at most $C'_B$ while the distance is below one. Consequently for $1\le R\le j$ the number of indices $i\in[0,j]$ satisfying $|x_i-c|\le 2e^{-R}$ is at most $C(1+j/R)$. Indeed two such indices at gap $l$ imply
$$
          C^{-2l}\le |f^l(0)|^2=|P_l(c)-c|\le 2((2H_B)^l+1)e^{-R}.
$$
In particular an exponentially small neighborhood of $c$ receives only a bounded number of visits.

We will also use $|D_{k,j}|\le C_B 4^{j-k}$. Indeed for $|c|\le 2$ the positive part of $|x_i|-2$ grows at least fourfold whenever it is positive. If $|c|>2$, all $|x_i|\ge|c|$, and the positive excess above two grows at least threefold. Thus $\sum_{i\le j} (|x_i|-2)_+\le C_B$, giving the claim.

## 3. Relocating the poles

Take
$$
        K=|D_j|,\qquad L=K/|x_j|,\qquad L\ge 2^{s_0 j}
$$
with $s_0>0$ fixed. We have $K\ge \sqrt L\exp(-o(j))$ because $2|x_j|K=|D_{j+1}|\ge\exp(-o(j))$. Moreover $L\le \exp(C_B j)$ by §2. We need to replace each $x_i$, $0\le i\le j$, by a point $y_i$ with
$$
      g_c(y_i)\ge h=2^{-j^2},\qquad
      |y_i-x_i|\le\frac{\exp(o(j))}{L |d_i|},\qquad |y_i|\le C_B .
                                                                  \tag{3a}
$$
A direct application of Cauchy's estimate would give $K$ in place of $L$. The following argument gains the factor $|x_j|$ for small terminal points.

Here is a disk estimate. Suppose $F$ is holomorphic on a disk of radius $R$ centered at $x$, bounded there by a fixed constant $H$. If $R|F'(x)|\ge e^{-C_B j}$ then the image contains the disk of radius $R|F'(x)|/(C'_B j)$ about $F(x)$. Indeed if $F$ omits $y$, with $u=|y-F(x)|\le1$, the positive harmonic function $\log((2H+2)/|F-y|)$ gives by Harnack
$$
                 R|F'(x)|\le 2u\log((2H+2)/u).
$$
At $u$ below the proposed radius this is impossible for large enough fixed $C'_B$, by monotonicity and Cauchy's upper bound on $R|F'(x)|$.

Put $b_j\ge1$ subexponential so $|d_i|\le b_j$ for $i\le j+1$. For a suitable such $b_j$ let $R_0=j^4 b_j/L$. We may increase $b_j$ freely by a fixed power. Suppose that $g_c<h$ throughout the disk at $x_i$ of radius $R_0/|d_i|$. Images through $j^2$ steps remain bounded by a uniform constant by the Green function. Apply the disk estimate to $F=f^{j-i}$, for which $|F'(x_i)|=K|d_i|$. Its image contains a disk of radius
$$
              u=K R_0/(C'_B j) \quad\text{about }x_j .
$$
The lower bound on the derivative times radius follows from $K R_0\ge |x_j|$ and §2. We have $u\ge 2|x_j|$. One further step then covers a disk about $c$ of radius at least $u^2/4$.

At $c$ one can repeat this with $f^j$ followed by $f$. The radii may be taken to evolve by
$$
                 R\longmapsto \frac{K^2 R^2}{4(C'_B j)^2}.
$$
The ratio at $R_0$ is at least $j^2/(8(C'_B)^2)$ by $K^2/L=K|x_j|\ge1/(2 b_j)$. Thereafter the ratios square. Since $R_0\ge e^{-C_B' j}$, after $O_B(\log j)$ repetitions the disk would exceed the uniform bound on the images. Only $O_B(j\log j)<j^2$ iterations were used. This contradiction proves (3a). If an $x_i$ is already above the specified level, leave it unchanged, and otherwise take a closest point of the level.

Write $g=g_c$, fix a large $B_0$ depending on $B$, and put $\|Q\|=\int_{\{g<B_0\}}|Q|\,dm$. The bounded-layer argument [in the proof of (12)](MarkedEscape.md#proof-of-12) gives for any rational sum $R$ of at most $j+1$ simple poles from (3a)
$$
            \int_{\{h/3<g<B_0\}} |R|\,dm\ \ge j^{-C}\|R\|.    \tag{4}
$$
Use $j^2$ for the quantity called $N$ there. The counting bound in (13) is immediate and the separation bound follows by iteration from $g(y_i)\ge h$ and $g(z)\le7h/8$. The interpolation and disk steps then apply unchanged since they only use the pole count and the heights. The constants may depend on $B$. The zero sum also satisfies (4).

Write $e_x(z)=1/(z-x)$. For $0\le l\le j$ and $|t|\le 1+j^{-C_1}$ put
$$
 Q_l=\sum_{i=0}^l t^i d_i e_{x_i},\qquad
 T_l(t)=\sum_{i=0}^l t^i d_i .
$$
Here $C_1$ is sufficiently large. By (3a)
$$
       \left\|Q_l-\sum_{i=0}^l t^i d_i e_{y_i}\right\|
                                       \le L^{-1}\exp(o(j)).   \tag{5}
$$
Indeed $\|e_x-e_y\|\le C u\log(e/u)$ for $u=|x-y|\le1$ by integrating separately on disks of radius $2u$ and elsewhere, and the norm is bounded for larger distances. Use the displacement bound with $\log L=O_B(j)$ and (3). The size of $d_i$ cancels.

With $f_*$ the pushforward of quadratic differentials as in the same reference,
$$
 f_*e_x=\frac{e_{f(x)}-e_c}{2x}\quad(x\ne0),\qquad
     Q_l-t f_*Q_l=T_l(t)e_c-t^{l+1}d_{l+1}(e_{x_{l+1}}-e_c).
$$
The norm of the last term is at most $C_B j |d_{l+1}|\,|x_l|^2$, using $x_{l+1}-c=x_l^2$ and the exponential lower bound for $|x_l|$ in §2. At $l=j$ we have $|d_{j+1}|\,|x_j|^2=1/(2L)$ exactly.

The change of variables inequality gives $\int_{\{g<u\}}|f_*Q_l|\le\int_{\{g<u/2\}}|Q_l|$. Iterate $m=j^2+O_B(1)$ times until $B_0/2^m<h/3$. Apply (4) to the sum with relocated poles, and transfer back by (5). Thus for $E=\|Q_l-t f_*Q_l\|$,
$$
     \|Q_l\|\le |t|^m\big((1-j^{-C})\|Q_l\|+L^{-1}\exp(o(j))\big)+2m E .
$$
Choose $C_1>C+4$. Absorption gives on the disk $|t|\le 1+\eta$, $\eta=j^{-C_1}$,
$$
      \|Q_l\|\le\exp(o(j))\big(|T_l(t)|+L^{-1}+|d_{l+1}|\,|x_l|^2\big).
                                                                  \tag{6}
$$
The relocation contribution remains $L^{-1}\exp(o(j))$ for all earlier indices.

## 4. An earlier index where transversality holds

Here is the dichotomy. Either
$$
                         |P_j'/P_j|\ge L\exp(-o(j)),
$$
or there is $1\le i\le j$ such that
$$
 \begin{split}
        i&\le j-\tfrac12\log_4 L+o(j),\\
        |P_{i-1}(c)|&\le L^{-1/2}\exp(o(j)),\\
        |P_{i-1}'(c)|&\ge L^{1/2}\exp(-o(j)).
 \end{split}                                                     \tag{7}
$$

For the proof, start with $l=j$ in (6). At any later step we will have $|x_l|^2\le L^{-1}\exp(o(j))$. At any such step the defect besides $|T_l(t)|$ in (6) is at most $L^{-1}\exp(o(j))$. If $T_l$ is zero-free on the disk $|t|\le1+\eta$, then
$$
                        |T_l(1)|\ge\exp(-o(j)).                 \tag{8}
$$
Indeed choose a pole-free interval of radii of length $\gtrsim e^{-\sqrt j}/j$ between $e^{-\sqrt j}$ and $2e^{-\sqrt j}$ about $c$. Let $J$ denote the indices of the corresponding sum inside these circles. Integration by residues and averaging in radius gives
$$
           \left|\sum_{i\in J} t^i d_i\right|
                    \le Cj e^{\sqrt j}\|Q_l\|.
$$
Here $0\in J$ and $|J|=O(\sqrt j)$ by §2. With $b=\eta/j^3$ and $Ep(t)=p(e^bt)$, apply $\prod_{i\in J,\ i>0}(E-e^{bi})$ at $1$ to the polynomial on the left. Its value has modulus at least $b^{|J|-1}$ since the constant coefficient is one, and the sum of the absolute coefficients in the operator is at most $3^{|J|-1}$. Thus at some $t=e^{bm}$ with $0\le m<|J|$ the norm is at least $\exp(-O(\sqrt j\log j))$. The error in (6) is exponentially smaller. By (3) we have $\sup|T_l|\le\exp(o(j))$ on the disk. Harnack applied to a positive constant minus $\log|T_l|$ on the disk centered at $1$ of radius $\eta/2$ gives (8) since $|t-1|=o(\eta)$. The constant can be chosen $o(j)$ by the upper estimate.

Otherwise take a zero in this disk. By (6) the corresponding $\|Q_l\|$ is at most $L^{-1}\exp(o(j))$. Take a radius $r$ equal to ten times this upper bound. Integration on circles of radii in $[r,2r]$ about $c$ yields a sum of residues of modulus less than $1/2$ on one such circle. The index zero has residue $1$. Since $|t^i|\le2$ there must be some $1\le i\le l$ among the poles inside, with
$$
          |d_i|\ge 1/(4j),\qquad
          |x_{i-1}|^2=|x_i-c|\le L^{-1}\exp(o(j)).
$$
This gives $\sqrt L\exp(-o(j))\le K\le C_B j\,4^{j-i}$ and $|D_{i-1}|=|D_i|/(2|x_{i-1}|)\ge L^{1/2}\exp(-o(j))$ by (3). Restart at $l=i-1$.

The number of restarts is bounded. Indeed replacing the factor $\exp(o(j))$ by $L^{1/2}$ for the visit count gives only $C_{s_0}$ indices by §2, taking $R=\min(j,(\log L)/2)$. For the first $C_{s_0}+1$ steps all losses in the actual argument stay subexponential, since each step only adds a polynomial factor and at worst the bound from (3). The indices strictly decrease. Thus (8) holds at a reached index. Since $P_l'=D_l T_l(1)$ by the parameter derivative recursion this proves the dichotomy.

## 5. A pointwise bound, including the attracting components

Fix $C>0$, put $\Omega=\{G<C/d\}$, and use $C$ in place of $B$ to define the sets $E_l$ in this section. For $c\in\Omega$ put
$$
 R(c)=\operatorname{dist}(c,\partial\Omega),\qquad
 Z=\bigcup_{l=0}^j\{P_l=0\},\qquad \rho(c)=\operatorname{dist}(c,Z).
$$
We claim, with uniform subexponential factors,
$$
           W_j(c)\le d^{o(1)}\big(R(c)^{-1}+\rho(c)^{-1}\big).
                                                               \tag{9}
$$

On $E_j$ we have
$$
            W_j\le d^{o(1)}\left(1+\max_{0\le l\le j}|P_l'/P_l|\right).
$$
Indeed $E_j\subset E_l$ for $l\le j$. Apply §4 at each terminal time. In (7) the two bounds at the same index give a logarithmic derivative at least $L\exp(-o(j))$. The starting indices cost only (3). Use any fixed small $s_0$ for the discarded values, then let $s_0$ decrease to zero. On the open disk of radius $\min(R,\rho)$ the functions $\log(2H_C/|P_l|)$ are positive harmonic, with center values at most $O_C(1+j)$ by §2. The harmonic gradient estimate proves (9) on these parameters.

Every remaining parameter is in an attracting component of period at most $j+1$. Use the [inverse multiplier coordinate](MultiplierSheets.md) $u$ on the unit disk in such a component, and write $b=u(0)$, $s=|u'(0)|$, $h=1/(8(j+1))$. In $1-h<|v|<1$ the parameters $u(v)$ belong to $E_j$ because there is at most one attracting cycle. Use the circle $|v|=1-h/2$. Here the distance both to $Z$ and to the boundary of $\Omega$ is bounded below by a fixed multiple of $s h^2$, by Koebe distortion and the quarter theorem. Indeed the component lies in $\Omega$ and $b$ is its only center. Thus $W_j(u(v))\le d^{o(1)}/s$ there by (9), extending by continuity across any omitted orbit repetitions.

The roots of $P_l$ are simple, since $P_l$ is monic integral with derivative one modulo two, and they are centers of periods dividing $l+1$. Thus $vD_{k,l}(u(v))/P_l(u(v))$ is holomorphic, after removal. By the maximum principle $W_j(u(v))\le d^{o(1)}/(s|v|)$ inside the circle. Koebe gives $|u(v)-b|\le 4s|v|/h^2$, proving (9) there too. By continuity we now have (9) everywhere off $Z$.

## 6. Removing the poles for perturbations

Let $a\in\Omega$, $R=R(a)$, and $U=D(a,R/16)$. There are $O_C((1+j)^2)$ centers of $Z$ in $2U$. Indeed, if there are at least two, the segment between two of them contains a point $z\in E_j$. The removed open multiplier disks in distinct components are disjoint, and each contains just one center. At $z$, every $|P_l(z)|\ge e^{-C_1(1+j)}$ by §2, whereas $|P_l|\le H_C$ throughout $D(z,R/2)$. Apply Jensen's formula to count the zeros in $D(z,R/4)$, which contains $2U$. This costs $O_C(1+j)$ per index. The bound also holds if the orbit repeats at $z$ because the small-return disk test did not require distinct points.

In particular
$$
 \sup_{t>0} t^2 m\{c\in U: W_j(c)>t\}\le d^{o(1)},\qquad
               \int_U W_j^p\,dm\le d^{o(1)} R^{2-p}\quad(0<p<2).
                                                               \tag{10}
$$
Use (9), covering by disks around the listed centers when $t$ exceeds a subexponential multiple of $1/R$, and otherwise the area of $U$. Integrating the smaller of these two area bounds proves the second estimate.

We can choose a circle about $a$ with radius between $R/32$ and $R/16$ at distance $\gtrsim_C R/(1+j)^2$ from $Z$ by excluding short intervals of radii. On that circle $V_j\le H_C W_j\le d^{o(1)}/R$. By the maximum principle,
$$
                  V_j(a) R(a)\le d^{o(1)}.                     \tag{11}
$$
We get more. For arbitrary complex errors $|e_i|\le r$ put
$$
 y_0=c+e_0,\qquad y_{l+1}=y_l^2+c+e_{l+1},\qquad \Delta_l=y_l-P_l(c).
$$
For some $A_j=d^{o(1)}$ uniform in $a$ and in the errors,
$$
       r\le R(a)/A_j \ \Longrightarrow\
             \max_{l\le j}|\Delta_l(a)|\le A_j r/R(a).
                                                               \tag{11a}
$$
Indeed on the chosen circle
$$
 \Delta_{i+1}=2x_i(1+\Delta_i/(2x_i))\Delta_i+e_{i+1}.
$$
If $(j+1)^2rW_j\le1/4$, induction gives
$|\Delta_l|\le2(j+1)r\max_{k\le l}|D_{k,l}|$. Under this bound at previous times the products of the new factors $1+\Delta_i/(2x_i)$ have modulus at most $\exp((j+1)^2rW_j)<2$. Expand the recurrence to close the induction. Choose $A_j$ large enough to ensure the hypothesis on the whole circle and absorb the prefactors. The differences are polynomials in $c$ for each fixed choice of errors. The maximum principle on the circle proves (11a), even when $a$ itself is a center.

## 7. The exact growth exponent

Write $\Psi$ for the normalized exterior inverse of $M$, and put
$$
 M_b(t)=\frac1{2\pi}\int_0^{2\pi} |\Psi'(e^{t+i\theta})|^b\,d\theta,
 \qquad \beta(b)=\limsup_{t\downarrow0}\frac{\log M_b(t)}{\log(1/t)} .
$$
Here a subscript on $M$ with an argument in parentheses denotes an integral mean. If $B>0$ and $p>0$ then
$$
 \boxed{\qquad
 \limsup_{j\to\infty}\frac1j\log_2\int_{M_j} X_j^p\,dm
                   =p-1+\beta(2-p) .\qquad}                     \tag{12}
$$
This holds for $X_j=V_j,|D_j|,|P_j'|$, and, if $p<2$, also for $X_j=W_j$ or $V_j+W_j$. For $B=0$ we claim the upper bound. The lower bound uses an exterior shell.

### Matching the outer circle

Suppose $B>0$, by enlargement for the upper bound. Fix $C>\max(2B,2)$ to define $\Omega$. Let $u_m=C2^{-m}$, $y_m(\theta)=\Psi(e^{u_m+i\theta})$, and $\lambda_m(\theta)=2^{-m}|\Psi'(e^{u_m+i\theta})|$. Constants may depend on $C$. At each $0\le m\le j$, split the angles into $2^m$ equal intervals $I$ and use center samples $y_{m,I},\lambda_{m,I}$. Distortion gives comparability of $\lambda$ throughout one interval and between adjacent radial samples at fixed angle. Both the arc diameter and the length to the next radial sample are $O(\lambda_m)$. Finitely many coarse levels cause no issue.

Take $c\in M_j$, $R=\operatorname{dist}(c,\{G=C/d\})$, and a nearest $y_j(\theta)$. By Koebe on the disk of radius $e^{u_j}-e^{B/d}$ about its external argument, $\lambda_j(\theta)\lesssim R$. Take the **largest** $m\le j$ with $\lambda_m(\theta)\ge c_0 R$, choosing $c_0>0$ small enough that level zero qualifies. Either $m=j$ or the next sample is smaller. In both cases $\lambda_m\asymp R$. Summing the radial path and one arc shows
$$
 R\asymp\lambda_{m,I},\qquad |c-y_{m,I}|\le C_1(j+1)\lambda_{m,I}
       \quad\text{for some }(m,I).                             \tag{12a}
$$
On each such piece (11), used with outer constant $C$, bounds $V_j$ by $d^{o(1)}/\lambda_{m,I}$. With $M_q(u)=\operatorname{avg}_\theta|\Psi'(e^{u+i\theta})|^q$, summing the areas of the disks gives
$$
 \int_{M_j} V_j^p\,dm
 \le d^{o(1)}\sum_{m,I}\lambda_{m,I}^{2-p}
 \lesssim d^{o(1)}\sum_{m=0}^j 2^{(p-1)m} M_{2-p}(u_m).         \tag{13}
$$
The use of several levels also treats $p<1$. Since $P_j'=\sum_{k=0}^j D_{k,j}$, (13) bounds its moments up to polynomial factors.

For $0<p<2$, cover each piece in (12a) by $O((1+j)^2)$ disks of radius a sufficiently small fixed multiple of $\lambda_{m,I}$, centered on the piece. They may be chosen small enough to use (10) at each center with $R\asymp\lambda_{m,I}$. This proves (13) for $W_j$ too and hence for the sum. At the endpoint one also obtains
$$
 d\le\sup_{t>0} t^2 m\{c\in M:W_j(c)>t\}\le
      \sup_{t>0}t^2 m\{c\in M_j:W_j(c)>t\}\le d^{1+o(1)} .
$$
Indeed the weak square estimate in (10) applies on at most $O((j+1)^2d)$ disks. For the lower bound the rational function $D_j/P_j$ is asymptotic to $d/c$ at infinity. Its residues at the simple poles sum to $d$, so their squared moduli sum to at least $d$. This latter sum is the limit of $t^2m\{|D_j/P_j|>t\}$ as $t\to\infty$, and every pole belongs to the interior of $M$.

For the reverse bound take $N=j+b$ with $b\ge0$ fixed, $2^bB\ge2$. On $G=s2^{-N}$, $1\le s\le2$, the derivative of the leading monomial in $P_N(\Psi(w))$ dominates the derivative of the error by the Schwarz–Pick calculation in [the adjacent circle estimate](MarkedStability.md#comparing-orbit-products). Thus
$$
 |P_N'(\Psi(w))|\gtrsim 2^N/|\Psi'(w)|.
$$
On these escaping parameters $|P_N'|\le e^{o(j)}|D_N|$ by the reciprocal product bound. Also $|D_N|\lesssim_B |D_j|$ and $|P_N'|\lesssim_B 1+|P_j'|$, by the bounded extra iterates. Changing variables in this shell and using distortion gives
$$
 \int_{M_j}|D_j|^p\,dm\ge d^{-o(1)}d^{p-1}M_{2-p}(u_j).
$$
Since $W_j\ge |D_j|/H_B$, this suffices also for the reciprocal tests. For $P_j'$ the same bound initially includes a constant on the left, harmless since $P_j'(0)=1$ and $M$ contains a fixed disk around zero.

Now $\beta(q)=\limsup_{u\downarrow0}\log M_q(u)/\log(1/u)$, unchanged by dyadic sampling by distortion. The quantity $p-1+\beta(2-p)$ is nonnegative. For $p\ge1$ use the fact that $\log|\Psi'|$ has circular mean zero. For $p<1$, $\beta(2)=1$ follows from the cusp lower bound in [the real cusp estimate](MarkedStability.md#a-real-cusp-supplies-a-lower-bound) and $\mathcal A'(u)=2e^{2u}M_2(u)$ together with the area theorem. Since $\sup |\Psi'|\lesssim u^{-1}$, it follows that $\beta(2-p)\ge1-p$. Thus taking the maximum of exponential growth rates over the levels in (13) gives exactly the right side of (12).

### Bounds on the exponents

For $U(z)=\log\Psi'(1/z)$ the univalent derivative distortion estimate on a disk of radius comparable to $|w|-1$ gives $|U'(z)|\le C/(1-|z|)$ on the unit disk, using $\Psi'(w)=1+O(w^{-2})$ near infinity. Put $A(r)$ equal to the circular mean of $\exp(b\Re U)$ for small $b>0$. Its Laplacian satisfies
$$
 A''+A'/r\le C b^2(1-r)^{-2}A,\qquad A(0)=1,\quad A'(0)=0.
$$
The function $(1-r)^{-C b^2}$ satisfies the reverse inequality and has positive initial derivative, so dominates by multiplying by $r$ and integrating twice up to a hypothetical first crossing. Thus $\beta(b)\le C b^2$ near zero. Hölder convexity and $\beta(2)=1$ give $\beta(q)<q/2$ for all $0<q<2$. This proves (1) and gives a strict saving over $d^{p/2}$ for every $0<p<2$.

For a stronger bound we can use [Binder, Ivrii, Prause and Smirnov, Theorem 1.1, v2](https://arxiv.org/pdf/2610.23853v2#page=3) for the bounded univalent disk map $1/\Psi(1/z)$. The derivative near the circle has modulus comparable to that of the exterior map at the inverted argument since $M$ contains a fixed disk. Using this preprint gives $\beta(q)\le q^2/4$ for $|q|\le2$ with strictness if $0<|q|<2$. Hence the exponent in (12) is strictly below $p^2/4$ for $0<p<4$, $p\ne2$. In particular Markov's inequality with $p=2x$ gives
$$
                m\{c\in M_j:W_j(c)\ge d^x\}
                           \le C_{B,x} d^{-x^2-\epsilon_x},\qquad 0<x<1 ,
$$
with $\epsilon_x>0$. For $V_j$ the same holds also for $1<x<2$.

## 8. An orbit product with small harmonic mean and large area mean

Take $0\le n<j$ and set
$$
 H_{n,j-n}(c)=1+\frac{P_n(c)}c\frac{D_{n,j}(c)}{2^{j-n}} .
$$
This is a polynomial. Its constant coefficient in the exterior coordinate has an exact value
$$
                [w^0] H_{n,j-n}(\Psi(w))=1/d.                    \tag{14}
$$
In fact $H_{n,j-n}=1+P_{j-1} A$ with $A$ monic of degree $d/2-1$. The inverse coordinate $\Phi$ satisfies
$\Phi^d=P_j+O(c^{1-d})$ at infinity, by the first omitted term in the dynamical inverse expansion at $\Phi^d$, or by the product for the escape coordinate. Thus the constant in (14) equals
$$
      [c^{-1}]H_{n,j-n}\frac{\Phi'}{\Phi}
      =[c^{-1}]H_{n,j-n}\frac{P_j'}{dP_j}.
$$
Use
$$
       P_{j-1} A\frac{P_j'}{P_j}
          =2AP_{j-1}'+\frac{A(P_{j-1}-2cP_{j-1}')}{P_j}.
$$
The last numerator has degree $d-1$ with leading coefficient $1-d$, proving (14).

By contrast, if $n\le j/2$, the same polynomial differs from one in area mean by an exponentially small amount, even in absolute value. Indeed $P_n/c$ is uniformly bounded on $M_j$, by the maximum principle on $|c|\le1/4$ and the orbit bound elsewhere. By (1),
$$
               \int_{M_j}|H_{n,j-n}-1|\,dm
                 \le C_B 2^{n-j} d^{1/2-\delta}
                 \le C_B d^{-\delta}.                           \tag{15}
$$
With the stronger integral means theorem this works up through $n\le (3/4+\delta'')j$ for some $\delta''>0$ after adjusting the saving.

For $B=0$ we get a formula using only positive indices. Let $F_k$ be the parameter Faber polynomial characterized by $F_k(\Psi(w))=w^k+O(w^{-1})$, and put $h_k=[w^k]H_{n,j-n}(\Psi(w))$. Then $H_{n,j-n}=1/d+\sum_{k=1}^{d-1}h_k F_k$ by triangular elimination. For $a=m(M)$ we have, uniformly in $0\le n\le j/2$,
$$
       \left|(1-1/d)a-\sum_{k=1}^{d-1} h_k\int_M F_k\,dm\right|
                              \le C d^{-\delta}.                  \tag{16}
$$
The coefficients $h_k$ are rational and determined at infinity. The moments in (16) remain infinite area calculations. This estimate alone does not evaluate the scalar. In particular, dropping the negative Laurent powers in a boundary integral against $\overline{\Psi}\,d\Psi$ would require a separate error estimate.

### Which error a rational truncation retains

For a polynomial $Q$ choose a primitive $J_Q$, and put $q_l(Q)=[w^l]J_Q(\Psi(w))$. With $\Psi(w)=w+b_0+\sum_{l\ge1}b_lw^{-l}$ set
$$
             I_L(Q)=q_1(Q)-\sum_{l=1}^L l b_l q_{-l}(Q).
$$
This tends to $\int_M Q\,dm$ by Green's formula. Indeed integrate $\bar c\,dJ_Q(c)/(2\pi i)$ along the images under $\Psi$ of decreasing circles with radii tending to one. The series converges absolutely by Cauchy–Schwarz, because $\sum l b_l^2\le1$ and the negative part of $J_Q\circ\Psi$ has finite Dirichlet integral by change of variables in a bounded collar.

For rational $Q$ each $I_L(Q)$ is rational. But for some absolute $\epsilon,\delta_1>0$ and every $L\ge0$, $0\le n\le\epsilon j$, we have
$$
 \boxed{\quad\sum_{k=1}^{d-1}h_k I_L(F_k)
       =(1-1/d)\left(1-\sum_{l=1}^L l b_l^2\right)+O(d^{-\delta_1}).\quad}
                                                                  \tag{16a}
$$
Indeed for $0\le k\le j/4$, [the primitive estimate](MarkedStability.md#4-from-a-laurent-expansion-to-a-planar-estimate) gives
$$
           \sum_{l>0}l |q_l(D_{k,j}/d)|^2\lesssim d^{-\beta_0}
$$
for some $\beta_0>0$, by the two frequency ranges in that proof. The negative energy is no larger by Green's formula for the nonnegative integral of $|D_{k,j}/d|^2$ on $M$. Now
$$
              H_{n,j-n}-1=\sum_{k=0}^n 2^k D_{k,j}/d
$$
by induction from $P_n=P_{n-1}^2+c$. Hence $|I_L(H_{n,j-n}-1)|\lesssim 2^n d^{-\beta_0/2}$ uniformly. Take $\epsilon<\min(1/4,\beta_0/2)$ to prove (16a).

For every fixed $0<\eta<1/2$, (16a) holds as well when $n\le(1/2-\eta)j$ and $L\ge d^{1-\eta}$, with a saving depending on $\eta$. Write $Q=H_{n,j-n}-1$. With $B=1$ in (1),
$$
  \sum_{l\ge1}l |q_{-l}(Q)|^2(1-e^{-2l/d})
       \le\int_{M_j\setminus M}|Q|^2\,dm\le d^{-2\eta+o(1)}.
$$
The first inequality integrates the negative frequencies of the derivative on the exterior annulus. The second uses $|P_n/c|\lesssim1$. This bounds $\sum_{l>L}l |q_{-l}(Q)|^2$ by $d^{-\eta+o(1)}$. Apply Cauchy–Schwarz to the tail and use (15).

In particular the straightforward rational truncation with $L=d$ still has an error at least a constant times $j^{-5}$ in these ranges. In fact $1-\sum_{l=1}^L l b_l^2-a\gtrsim(\log L)^{-5}$ by the real cusp estimate cited above. Compare the filled area at potential $L^{-2}$ to this partial sum. The changes of the retained terms and of the leading term cost $O(L^{-1})$, and each omitted term decreases the filled area. So the power estimate in (16) concerns the exact moments and does not accelerate this truncation.

## 9. Independent errors at all times and ordinary displacements

Use the errors from §6, now for every $i\ge0$. Put
$$
 G_e(c)=\lim_{l\to\infty}2^{-l}\log^+|y_l(c)|,\quad
 T(t,r)=\{c:\operatorname{dist}(c,\{G=t\})<r\}.
$$
Let $U(t,r)$ consist of the parameters for which the truth of $G_e(c)\le t$ can differ from that of $G(c)\le t$ for some sequence with $|e_i|\le r$. This includes $g_{c+v}(c+u)$ for $e_0=u$, $e_i=v$ thereafter. For $2^{-j}\le t<2^{1-j}$ and $0<r\le 1$ we have, uniformly,
$$
           \boxed{\quad T(t,r)\subset U(t,r)\subset T(t,L_jr),
                        \qquad L_j=2^{o(j)} .\quad}              \tag{17}
$$
Thus even the two areas differ by at most a subexponential factor. Indeed a maximal $r$-separated subset of the level gives disjoint disks of radius $r/2$ in the smaller tube, while disks of radius $(1+L_j)r$ cover the larger one.

The limit exists and is continuous jointly on bounded parameter sets and the compact product of closed error disks. The successive differences are bounded by a uniform constant times $2^{-l}$ by the usual one-step escape estimate. In particular the switching set is measurable by taking extrema. For $T\subset U$ take all errors equal, using the fact that $G$ takes values on both sides in every neighborhood of a point of its positive level.

For the other inclusion the parameters are bounded by uniform escape. In estimating $2^mG_e$ starting at $y_m$ only future errors enter. On a bounded set of initial data the difference from the ordinary potential at $x_m$ tends to zero uniformly with $r+|y_m-x_m|$ by the same uniform convergence. If $g_c(x_m)\ge1/2$ there, the difference is even $O(r+|y_m-x_m|)$ for small errors. Indeed all such ordinary orbits cross a fixed large radius in bounded time. The initial differences grow by a bounded factor until then. Thereafter telescope $g_c(y_{l+1})-2g_c(y_l)$ with the geometric weights. Each unweighted difference is $O(r)$ by the bounded gradient of $g_c$ near infinity.

Take $C=32$, and use $R_m$ and $A_m$ for the distance and factor in (11a) at time $m$. All factors through $j$ can be dominated by a common $2^{o(j)}$. If $G\le t/2$, a switch requires $R_j\lesssim A_j r$ by (11a), since $2^j t-2^jG\ge1/2$. For $r$ bounded below by a fixed positive constant the same statement holds by boundedness. The segment to the nearest point of the outer level must cross $G=t$.

For $2t\le G\le 1$, take $m\le j$ with $1\le2^mG\le2$. Now $2^mG-2^mt\ge1/2$, so $R_m\lesssim A_m r$ again. By Koebe and distortion in the exterior coordinate,
$$
       R_m(c)\asymp 2^{-m}|\Psi'(\Phi(c))|
                      \asymp\operatorname{dist}(c,M)
                       \qquad(1/2\le 2^mG(c)\le4).              \tag{18}
$$
For the lower bounds use a disk of radius comparable to $2^{-m}$ around $\Phi(c)$ staying between the two levels $0$ and $C2^{-m}$. The upper bound for $R_m$ follows along a radial segment, and that for the distance to $M$ follows from the quarter theorem for the inverse on the disk up to $M$, or by inversion to a bounded univalent disk map. A segment to $M$ now crosses $G=t$. For $G>1$ in the bounded parameter set, a switch requires $r$ bounded below by compactness.

Finally if $t/2\le G\le 2t$, use (18) with $m=j$. The distance to the level at the same angle is at most $C_1 R_j|G-t|/t$ by distortion. If $A_jr/R_j$ is bounded below we are done. Otherwise (11a) and the Lipschitz estimate for the terminal potential give $2^j|G-t|\lesssim A_j r/R_j$ whenever membership changes. This proves (17).

### Size of the exceptional set

Use the samples in §7 at $C=32$. Uniformly for $0<r\le1$ the sum
$$
        S_j(r)=\sum_{m=0}^j\sum_I\lambda_{m,I}\min(\lambda_{m,I},r)
$$
satisfies
$$
 (1+j)^{-1}S_j(r)\lesssim m(T(t,r))\lesssim (1+j)^2 S_j(r).    \tag{19}
$$
For the upper bound each arc of the level at the last angular scale has length $O(\lambda_{j,I})$ by distortion. When $\lambda_{j,I}\ge r$ cover its neighborhood by $O(\lambda_{j,I}/r)$ disks of radius $2r$. Otherwise for each point of this arc choose the last radial sample with $\lambda_m(\theta)\ge c_0 r$, taking $c_0>0$ fixed small enough that level zero qualifies. Its size is comparable to $r$ by adjacent distortion, also if $m=j$. The rest of the radial path to the given point, together with the arc to the sample midpoint, costs $O((1+j)r)$ in length. Thus disks of radius $O((1+j)r)$ at those sample midpoints suffice. Each costs $O((1+j)^2)$ times its summand, independently of the number of arcs using it.

For the lower bound the disk of radius $C_1\lambda_{m,I}$ about any sample meets the level for a fixed $C_1$, since the segment to $M$ crosses it and the distance to $M$ is comparable to $\lambda_{m,I}$ by Koebe. A connected arc of the level extends a further distance $\gtrsim\lambda_{m,I}$, since the curve encloses a fixed disk and the sizes are bounded. Packing along successive distances from the first point gives area $\gtrsim\lambda_{m,I}\min(r,\lambda_{m,I})$ in a disk enlarged by a fixed factor. The small concentric disks of radii $c_1\lambda_{m,I}$ are disjoint, by the quarter theorem applied to disjoint disks of radii $c_2 2^{-m}$ in the exterior coordinate. Thus there is bounded overlap of enlarged disks per dyadic size. There are only $O(1+j)$ sizes since $c_3 2^{-2m}\le \lambda_{m,I}\le C_3$ by distortion for $1/\Psi(1/z)$. This proves (19).

As a consequence, for $r=t^\theta$ and fixed $\theta>0$, (17)–(19) and the sum in (13) give for every fixed $0<p\le1$
$$
              m(U(t,r))\le t^{p\theta-(p-1+\beta(2-p))+o(1)}
$$
using $\lambda\min(\lambda,r)\le r^p\lambda^{2-p}$. With the preprint bound in §7 take $p=\min(2\theta,1)$. The exponent is then strictly above $\theta^2$ for $0<\theta\le1/2$ and above $\theta-1/4$ for $\theta\ge1/2$. These bounds concern a tube of a **single positive level**. They do not bound the whole exterior layer $0<G<t$ by a power of $t$.
