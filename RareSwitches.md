# What a finite number of sign changes costs

Informal proof, 31 December 2026. Let $a=|M|/\pi$ and $dm=dA/\pi$. Use the path weights of [SpinSwitch](SpinSwitch.md), or those of the original [GammaGrid](GammaGrid.md) with $B/\log n\to\infty$ and $B\le n^2$. Retain the **ordinary** angular and radial constraints and multiply each path by
$$
                \prod_{j=1}^{n-1}(1-p+pR_j),                        \tag{1}
$$
where $R_j$ is the rational function in [SpinSwitch (1)](SpinSwitch.md#1-the-rational-factor). Call the result $V_n(p)$. It is a polynomial in $p$. For real $0\le p\le1$ this chooses each edge independently with probability $p$ and changes the sign there.

## 1. The law

For a parameter $c\ne0$ in a component of period $d$, put
$$
        f_c(x)=c+x^2,\qquad H_c(x)=c+(c/\bar c)^2\bar x^2 ,
$$
and let $C(c)$ be its attracting cycle. Define the rational number
$$
   \alpha(c)=\frac1d\#\{x\in C(c): H_c(x)\text{ escapes under } f_c\}.
$$
Define $\alpha$ arbitrarily in $[0,1]$ on the remaining null subset of $M$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), taking a measurable choice. We have the entire function limit
$$
          \boxed{\displaystyle
          V_n(t/n)\ \longrightarrow\ L(t)=\int_M e^{-t\alpha(c)}\,dm(c)}
                                                                         \tag{2}
$$
locally uniformly for $t\in\mathbb C$. The measure of $\alpha$ in (2) is purely atomic. In particular both **zero** and **$1/3$** have positive mass. At each fixed nonnegative integer $k$, the uniform average over exactly $k$ changed edges tends to
$$
                         \int_M(1-\alpha(c))^k\,dm(c).              \tag{3}
$$
For any sequence $0\le p_n\le1$ tending to zero, the cost has a sharp threshold,
$$
                  V_n(p_n)\to a \quad\Longleftrightarrow\quad
                                 n p_n\to0 .                         \tag{4}
$$

## 2. A fixed number of changes

Take $\epsilon_1=+1$ and switch the sign precisely at the chosen edges, so edge $j$ changes the coefficient starting at step $j+1$. In the unperturbed signed iteration of SpinSwitch put
$$
    x_0=c,\qquad
    x_j=\begin{cases}
      cY_j,&\epsilon_j=+1,\\
      c\overline{Y_j},&\epsilon_j=-1.
    \end{cases}
$$
Then $x_1=f_c(c)$, and for $1\le j<n$ we have $x_{j+1}=f_c(x_j)$ or $H_c(x_j)$ according as the edge is ordinary or changed. In the integral with the radial and angular shifts, the square term in these formulas is multiplied by $e^{X_{j+1}+i\epsilon_{j+1}\Theta_{j+1}}$.

For clarity, the following reductions are uniform in the choice of the signs. The estimates for copies and large shifts in SpinSwitch §2 and GammaGrid §4 give an $o(1)$ integrated error. After this, all the coefficient perturbations except possibly the last tend to zero in maximum norm with probability tending to one. We may discard the complementary angular event by conditioning on the last angle, as the conditional mean of $|Y_n|^{-4h}$ is at most $1+o(1)$ for either grid. In the original grid this uses [AngularCutoff (3)](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs) and $h\log(2B+1)\to0$. Both grids have integrable majorants on the remaining region as in SpinSwitch. In particular all individual sign sums are bounded by a common constant.

Choose $k$ changes uniformly among the $n-1$ edges and list their positions in increasing order. The gaps including the initial and terminal gaps tend to infinity in probability. For each fixed $d$, the residues of the ordered positions modulo $d$ converge jointly to independent uniform residues. To see this, put the indices in successive full blocks of size $d$. The probability of choosing two in the same block or any in a final incomplete block tends to zero. Conditional on distinct full blocks, the choices within them are independent uniform. The residues of the first $k$ gaps are consequently also asymptotically independent uniform by triangular subtraction. The terminal gap has a determined residue, and we use only its length.

Outside $M$ the initial segment leads to uniform escape with probability tending to one, since after reaching a large scaled modulus either choice of map forces growth. For almost every $c\in M$, the initial orbit converges to an attracting cycle, and [MovingMarks §3](MovingMarks.md#3-the-mark-from-a-sign-switch) shows that every $H_c(x)$ with $x$ on that cycle either escapes or converges back to the cycle. Thus there are no ambiguous return phases to count.

After a long ordinary gap the phase is determined by its length modulo $d$ and by the incoming basin phase. This remains true with the small shifts. More explicitly, take disjoint small neighborhoods of the cycle points whose closures map strictly into the next neighborhoods, possible since the product of the derivative moduli is less than one. For each of the finitely many switched images the ordinary orbit enters one of these neighborhoods or exceeds a fixed large escape radius in finitely many steps. A sufficiently small error at the switch and throughout that finite segment keeps this alternative and the entry phase. Within the neighborhoods long ordinary segments approach the respective cycle points with error tending to zero as the perturbations vanish and the lengths grow. This follows from contraction of the return on smaller disks and a geometric sum of the perturbation errors. The same argument applies to the initial critical orbit.

Consequently each next phase, conditional on the preceding phases having survived, is asymptotically uniform by the fresh gap residue. The survival probability through $k$ switches tends to $(1-\alpha(c))^k$. On survival the last step even at arbitrary angle gives a bounded terminal value for that $c$, so the limiting conditional mean of the negative power is one. On escape, with probability tending to one there are enough further steps for that power to vanish. For example we can insist all gaps exceed $\sqrt n$, with a discarded probability tending to zero at fixed $k$. In particular the escape growth beats the exponent $4/(n+2)$. The uniform last-angle estimate justifies discarding all small probability events decided before the last step. Domination now gives (3).

Let $A_{n,k}$ be this finite average. By (1) and (3),
$$
  V_n(t/n)=\sum_{k=0}^{n-1}
     \binom{n-1}k(t/n)^k(1-t/n)^{n-1-k}A_{n,k}
       \longrightarrow e^{-t}\sum_{k\ge0}
             \frac{t^k}{k!}\int_M(1-\alpha(c))^k\,dm(c).
$$
On compact sets the summands are dominated by $Ce^{|t|}|t|^k/k!$. This proves (2) with the claimed local uniformity.

## 3. An exact loss from period three

On a neighborhood of zero all choices of signs keep the orbit bounded, and $\alpha=0$ there. For instance for $0<|c|<1/4$ the disk $|x|\le2|c|$ is forward invariant under either map and contains the attracting fixed point.

Take the nonreal root $b$ in the upper half-plane of $b^3+2b^2+b+1=0$. The period-three cycle is $0,b,q=b+b^2$. The switched map agrees with the ordinary map at $0,b$. At $q$ it gives
$$
                w=H_b(q)=b-b^2/\bar b
$$
since $q^2=-b$. We claim this point escapes on the next iterations for either subsequent choice of signs. Write $-u$ for the real root. Substitution and differentiation of the cubic give $7/4<u<44/25$ and no other real root. Set
$$
    s=b+\bar b=u-2,\quad r=b\bar b=1/u,\quad
                 D=|w|^2=4r-s^2>11/5 .
$$
Indeed $4/(44/25)-1/16>11/5$. Then
$$
   |f_b(w)|^2=D^2-Ds(s^2-3r)/r+r>3,\qquad
   H_b(w)=b-D .
$$
For the first inequality use $s(s^2-3r)/r<3/4$. Hence either choice gives modulus greater than $\sqrt3$, which is an escape radius for $|b|<1$ since $3-1>\sqrt3$. This proves $\alpha(b)=1/3$. Both the two basin returns and the escape are open conditions, giving an open neighborhood $U$ with the same count. This establishes the two asserted positive masses.

Shrink $U$ if needed so that a **first** change at any edge $j\equiv1\pmod3$ causes escape, independently of subsequent choices. In fact at the center $x_1=q$ already. Strict cyclic neighborhoods around $0,b,q$ can be chosen small enough for the escape just proved. Then all ordinary steps from $x_0=c$ stay in the corresponding neighborhoods for $c\in U$, including with sufficiently small coefficient perturbations. On changing at the designated phase the strict inequalities give growth past a uniform escape radius in bounded time.

For $p_n\to0$ the first fixed segment stays ordinary with probability tending to one, so outside $M$ the limiting contribution is zero. On $M$ the upper density limit is at most one almost everywhere. On $U$ we can deduct the probability of a first switch in the designated phase before the midpoint. This probability is at least
$$
                    \frac{1-(1-p_n)^{3\lfloor n/6\rfloor}}3 ,
$$
by grouping the geometric waiting times into consecutive triples and taking the first in each. It is bounded away from zero on any subsequence with $np_n\ge\eta>0$. This proves necessity in (4). Sufficiency follows from (2), or by the probability of no changes tending to one.

## 4. What remains in the evaluation

The derivatives of the polynomial sums at zero now give all the moments of a measure on rational numbers in $[0,1]$. For example
$$
       -\lim_n V_n'(0)/n=\int_M\alpha(c)\,dm(c)>0 .
$$
Even the values of all positive moments of this measure would miss its atom at zero. That atom contains parameters of several periods, since near every nonzero real superattracting center the cycle is real at the center and $H_c$ then agrees there with the ordinary map. The changes at every phase still return to the basin for all parameters sufficiently close to the center. Thus the atom at zero has positive contributions beyond the fixed component. Controlling these rational factors gives an exact response to the change in constraints, but has not yet given an independent finite evaluation of $L(0)=a$.
