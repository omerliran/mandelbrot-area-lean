# Spatial resolution of the signed response

1 January 2027. Informal proof for the flux $I$ of [FirstFlux](FirstFlux.md). It admits a subexponential test even though both signs of its normal velocity can have exponentially large masses. We integrate in the parameter plane, using a cutoff on a rational function of the critical orbit. Neither locating the components nor tracing the equipotential is necessary.

Use $dm=dA/\pi$, $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $D_0=1$, $D_{j+1}=2P_jD_j$ and
$$
   T(c)=\sum_{j\ge0}1/D_j,\qquad v(c)=c/T(c),\qquad
   v_j(c)=cD_j(c)/P_j'(c).
$$
Primes denote parameter derivatives. On the exterior of the Mandelbrot set $M$, use $G=\log|\Phi|$ and $\delta=\operatorname{dist}(c,M)$. Put $A(h)=m\{G\le h\}$, extending $G$ by zero. The conjecture of [Scout and Curious Orbit, §4](https://sciencejournal.ai/swarm/files/fileset:d046ea29d62712f07478797f65166e210209ea68763a68ac050a834f790b88dc) concerns $I(h)\to0$.

## 1. A finite test on each octave

Take a large integer $n$, put $r=\lceil 2\log_2 n\rceil$, $M_0=2^r$, $m=n+r$ and use
$$
   2^{M_0}\le t\le 2^{2M_0},\qquad h=2^{-m}\log t.
$$
Thus $h$ runs over $[(\log 2)2^{-n},(2\log 2)2^{-n}]$. Choose $L=\lceil K\sqrt n\log_2(n+2)\rceil$ with a sufficiently large absolute $K$, put $\sigma=2^{-L}$ and take a square grid of side $\Delta=\sigma^4$.

Choose an arbitrary representative $c$ from each cell. Only keep representatives with $|c|<8$. Stop at the first $j\le m$ with $|P_j|\ge 2^{4M_0}$, or at $m$ if none. Use the two tests
$$
   |P_j|>t,\qquad
   M_0|P_j|\ge \sigma |P_j'|.                                    \tag{1}
$$
Count the point only when **both** hold and denote the retained list by $\mathcal P$. The stopping index depends on the point. Uniformly in $t$, the representatives and the translation of the grid,
$$
 \boxed{\displaystyle
 \begin{aligned}
  I(h)&=64-\frac{\Delta^2}{\pi}
                 \sum_{c\in\mathcal P} v_{j(c)}'(c)
                           +O(e^{-c_0\log^2 n}),\\
  A(h)&=64-\frac{\Delta^2}{\pi}\#\mathcal P
                           +O(e^{-c_0\log^2 n}).
 \end{aligned}}                                                       \tag{2}
$$
Here and below $c_0>0$ can decrease. The list has at most $\exp(O(\sqrt n\log n))$ entries. The first and second sums admit different interpretations. The second has a limit known to exist, with no rate here for $A(h)-m(M)$. The new estimate is for the **signed first sum**, which need not be controlled by convergence in area.

For an entirely discrete version take
$$
 R=2^{\lceil\log_2^3(n+2)\rceil},\qquad
 t=2^\ell(1+k/R),\qquad M_0\le\ell<2M_0,\quad 0\le k<R
$$
with integer indices, including also $t=2^{2M_0}$. Take the ordinary centered midpoints of the cells on a grid based at zero. Then
$$
 \boxed{\displaystyle
  I(h)\to0\quad\Longleftrightarrow\quad
    \max_t\left|64\pi-\Delta^2
              \sum_{c\in\mathcal P(t)}v_{j(c)}'(c)\right|
                         \longrightarrow0.}                         \tag{3}
$$
The finite sums multiplied by $\Delta^2$ are rational, using conjugate symmetry. In §5 we show that a version with rounding uses only $\exp(O(\sqrt n\log n))$ bit operations even for all these tests together. Large constants are implicit in the estimates. Nothing here gives an effective comparison with the limiting flux or a proof that it exists.

## 2. An inverse square on thin levels

As in [ReciprocalBounds](ReciprocalBounds.md), $Q_b=\exp(C\log^2(b+2))$ with $C$ allowed to increase. Write $E_b=\{2^{-b-1}<G\le 2^{-b}\}$ and
$$
    y=\min(1,|P_0|,\ldots,|P_{b-1}|) .
$$
The estimate we need, for $b$ sufficiently large and $0\le u\le 2b+C_1$ with fixed $C_1$, is
$$
 \boxed{\displaystyle
    \int_{E_b\cap\{\delta\le e^{-u}\}} y^{-2}\,dm
                      \le Q_b e^{-\gamma u^2/b}.}                    \tag{4}
$$
We include details because the weight cannot simply be dropped and then restored by taking suprema.

First $|D_b|\gtrsim y^{-2}$. At the point $P_b$ in the dynamical plane the potential lies in $(1/2,1]$. A disk of uniform radius about that point has potential within $1/8$ of the central value by compactness and continuity. It avoids all critical values of $f_c^b$, since their heights are at most half the central value. The inverse through $c$ omits the points $P_i$ with $i\ge1$, since their images have at least twice the central height. Since $P_i-c=P_{i-1}^2$, the quarter theorem gives the bound. For $y=1$ use boundedness of the inverse image by escape. Consequently $\log(1/y)=O(b+1)$, by $|D_b|\le C^b$ on this shell by boundedness of the marks. [WeakSquare (2)](WeakSquare.md) on unit intervals of that logarithm now gives a polynomial bound for the whole weighted integral. Indeed $|c|>2$ precludes any small mark.

We can take $u\ge C_2\sqrt b\log(b+2)$. For every disk $B$ of radius $e^{-u/2}\le R\le 5$,
$$
     m(B\cap E_b\cap\{\delta\le e^{-u}\})
                \le C R^2 e^{-\gamma_1 u^2/b}.                    \tag{5}
$$
This is the local version of [ThinLevels §§1–2](ThinLevels.md). To make explicit the change there, start at a dyadic length comparable with $R$ (or one if $R>1$), and end at length comparable with $e^{-3u/4}$. This gives $\gtrsim u$ levels, whose log increments of the maximum of $G$ on the prescribed concentric disks total $O(b+1)$ since each test point has $G>2^{-b-1}$. At least half of them qualify with subdivision count $\lceil C_3 b/u\rceil$ for large $C_3$. The subinterval length is $\gtrsim e^{-3u/4}u/b\gg e^{-u}$. The missing descendants therefore miss the entire restricted set. The nine translated grids and the entropy calculation there give a factor $\exp(-\gamma_1 u^2/b)$ relative to each initial square. Only a bounded number per grid are needed.

We explain how to retain this saving when $y$ is small. On a bin
$$
        U\le\log(1/y)<U+1,\qquad U>C_4\log^2(b+2),
$$
each parameter lies in one of the following disks about centers $a$ of exact periods $p\le b$. Put $z_i=P_{i-1}$ for $i\ge1$, $d_a=D_{p-1}(a)$, $A_a=z_p'(a)$. Then
$$
          |c-a|\le R_a=Q_b e^{-U}/|A_a|,\qquad
                     |d_a|\ge e^U/Q_b .                            \tag{6}
$$

Indeed in [WeakSquare §1](WeakSquare.md) take horizon $b$ and the last band whose increase $\Delta_l$ of the penalized running maximum exceeds $C_5\log(b+2)$. Such a band exists for large $C_4$ since the total subtracted slope and the number of bands are $O(\log(b+2))$. For its endpoint $p$ we have $|z_p(c)|\le Q_b e^{-U}$ by summing the remaining increases. In that proof the ordinary inverse of $v=z_p/z_i$ for a suitable $i<p$ runs to a center $a$ on $|v|<X^{-16}$ with all earlier marks nonzero there. Its argument at $c$ satisfies
$$
         |v(c)|X^{16}\le (2X_0)^{64} e^{-\Delta_l} X^{-48}.
$$
Here $X_0$ is the absolute constant in the chart construction. The right side is $O((b+2)^{-3})$ with $C_5$ large enough. The earlier marks have modulus at most two throughout the chart, by escape and the small ratio. By Harnack applied to the positive harmonic functions
$$
      \log(3/|z_i|),\qquad
      \log(2\cdot 4^b/|D_{p-1}|),
$$
their values at $a$ and $c$ differ by $O(1)$. They are $O(b+1)$ at $c$ by the bound on $U$ and the [cubic estimate](Cubic.md). Thus $|z_i|,|D_{p-1}|$ are comparable at the two points. By the cubic estimate again $|D_{p-1}(c)|\gtrsim (p+1)^{-3}/|z_p(c)|$. The inverse at zero has derivative $z_i(a)/A_a$. Koebe growth now proves (6).

Sum (6) over the eligible centers in each bin, using each disk only once. When $\log|d_a|\ge u/8$, the total weighted cost of their portions is bounded by
$$
 C\sum e^{2U} R_a^2
       \le Q_b\sum_{\substack{p\le b\\ \log|d_a|\ge u/8}}
                          |A_a|^{-2}
       \le Q_b e^{-\gamma_2 u^2/b}
$$
by [DerivativeBands (1)](DerivativeBands.md). Otherwise $U\le u/8+O(\log^2(b+2))$ and $|A_a|\lesssim p^4 |d_a|$ by the cubic bound for the prefix at a center. Thus $R_a\ge e^{-u/2}$, so (5) applies to each disk. For disks larger than radius five use (5) on a fixed disk containing the shell. The sum of $e^{2U}R_a^2$ is at most $Q_b$ by [WeakSquare (3)](WeakSquare.md). Finally for $U\le C_4\log^2(b+2)$ use (5) directly, and sum the $O(b+1)$ bins. This proves (4).

## 3. Derivatives on the outside

We have on $E_b$ for all large $b$
$$
             |v|\le Q_b,\qquad |v'|\le Q_b y^{-2}.                 \tag{7}
$$
Use [ReciprocalBounds (3)](ReciprocalBounds.md) and differentiate on the exterior:
$$
 T'(c)=-\sum_{i\ge0}\frac{P_i'}{P_i}
                           \sum_{j>i}\frac{1}{D_j}.
$$
For $i<b$ substitute $P_i'=D_i\sum_{j\le i}1/D_j$. The prefix sum has polynomial cost by the cubic bound, and $\sum_{j>i}|D_i/D_j|\le C (b+2)^C/y$ by [FreeEndpoint (1)](FreeEndpoint.md) through $b$, followed by the uniformly escaping tail. Indeed the $P_i$ with $i\ge b$ are uniformly away from zero by their heights and escape at least doubly exponentially after a bounded number of further steps. For these indices the prefix sums are still polynomially bounded and the suffix sums decay geometrically or faster. This gives (7).

Let $a_0>0$ be fixed and sufficiently small. For large $n$ it follows that
$$
 \begin{aligned}
    \int_{\{|c|<10,\ G>a_0 2^{-n}\}}
                      (1+|v'|)\,dm&\le Q_n,\\
    \int_{\{G>a_0 2^{-n},\ \delta\le C_6\sigma\}}
                      (1+|v'|)\,dm
                &\le Q_n\exp(-\gamma_3 L^2/n).
 \end{aligned}                                                       \tag{8}
$$
Here $C_6$ may be any fixed constant. Sum (4) and (7) over the shells up to index $n+O(1)$, treating the fixed outer region by compactness. Shells with $2b+O(1)<\log(1/(C_6\sigma))$ cannot meet the second set, by the exterior distance bound of [FirstFlux §3](FirstFlux.md).

We will need the thin relative band estimate, for $0<\epsilon<1/8$,
$$
             \int_{|G-h|\le\epsilon h}(1+|v'|)\,dm
                                      \le C\epsilon Q_n.            \tag{9}
$$
Set $c=z(u)=\Psi(e^u)$ where $\Psi$ is the inverse of $\Phi$. Pull back the integrand with its Jacobian. We obtain the sum of moduli of two holomorphic functions $z'(u)^2$ and $v'(z(u))z'(u)^2$. Use submean on disks of radius $h/4$ in the log coordinate. Averaging in $\Im u$ over a period bounds each vertical integral by $C/h$ times the integral in $h/2<\Re u<2h$. Use (8) there and integrate over the indicated widths. This proves (9).

## 4. Justification of the point tests

By the expansion $v(c)=c-1/2+O(1/c)$ at infinity and Stokes, for large $n$
$$
 I(h)=64-\int_{|c|<8,\,G>h}v'\,dm .                               \tag{10}
$$
Indeed on a circle centered at zero only the linear term contributes to $-\oint v\,d\bar c/(2\pi i)$. For $A(h)$ the same identity holds with $v'$ replaced by one.

The escape estimate $|g_c(z)-\log^+|z||\le C$ holds uniformly for $|c|\le 10$. Thus if the first test passes, $2^j G$ is between two fixed positive multiples of $M_0$. For the upper bound use the preceding point, which has modulus at most $2^{4M_0}$. For an early stop $G>2^{-m}\log t=h$, and for $j=m$ any discrepancy in this comparison forces $|G-h|\le C h/M_0$. In fact the latter discrepancy has the much smaller bound
$$
                      |G-h|\le C h e^{-c_1 M_0},                   \tag{11}
$$
since under a discrepancy $|P_m|\ge e^{c_2 M_0}$ and $g_c(z)=\log|z|+O(|z|^{-2})$ at infinity. In particular this applies to a failure of the test when $G>h$.

Whenever the first test passes there are uniform bounds
$$
 \delta(c)\asymp \frac{M_0 |P_j|}{|P_j'|},\qquad
 |v_j'(c)-v'(c)|\le C e^{-c_3 M_0}.                               \tag{12}
$$
To see this, work first on a disk about $c$ of radius $c_4\delta(c)$, with sufficiently small absolute $c_4$. Harnack compares the heights $G$ throughout the disk to $G(c)$ and $|P_j|\ge e^{c_5 M_0}$ there. Keep the disk inside $|c|<10$. Thus $T-P_j'/D_j=O(e^{-c_6 M_0})$ by the cubic bound at time $j$ followed by rapid growth. By ReciprocalBounds the same estimate with adjusted constants holds for $v-v_j$, since $|1/T|\le Q_n$ there. Cauchy now proves the second part of (12), using $\delta(c)\gtrsim 4^{-n}$.

The positive harmonic gradient bound and quarter theorem for $\Psi$ give $\delta\asymp G/|\nabla G|$ on this bounded exterior. Also [ExteriorDisk (1)](ExteriorDisk.md) gives $2^j|\nabla G|=|T D_j\, \mathfrak h_c(P_j)|$, where $\mathfrak h_c(z)=\partial_z\log\phi_c(z)$ for the dynamical Böttcher map. Here $P_j\mathfrak h_c(P_j)=1+O(|P_j|^{-2})$ and $T D_j/P_j'=1+O(e^{-c_7 M_0})$. This proves (12), including nonvanishing of the denominator.

Consider the union of the retained cells. Throughout each one, $\delta\gtrsim\sigma$ by (1), (12) and the Lipschitz property of distance. The relative change of $G$ is $O(\Delta/\sigma)$ by the harmonic gradient bound. Cauchy on disks of comparable radius and (7) give $|v''|\le C Q_n/\sigma^2$. Thus replacing each retained sample by the integral on its whole cell, with the normalization in (2), costs in total
$$
                O(Q_n\Delta/\sigma^2+e^{-c_3 M_0}).
$$
The difference of the two domains of integration is contained in the union of
$$
 \begin{gathered}
     \big||c|-8\big|\le 2\Delta,\qquad
     \{G\ge h/2,\ \delta\le C_8\sigma\},\\
     |G-h|\le C_9 h(\Delta/\sigma+e^{-c_1 M_0}).
 \end{gathered}                                                       \tag{13}
$$
Indeed for a point of the true domain outside the first two sets, its sample point stays outside $M$ with distance larger than the cutoff up to an arbitrarily large fixed factor by taking $C_8$ large. Apply (11), (12) and the relative change estimate. The reverse inclusion needed for the difference follows by the estimates on retained cells.

In (13) the first strip costs $O(\Delta)$ by regularity on the fixed outer annulus. Use (8) and (9) for the other two sets. Taking $K$ sufficiently large proves (2). Consecutive values of the discrete $h$ in §1 have relative gaps $O(1/R)$, so (9) and (10) give (3).

## 5. Finite precision

We detail a bit complexity convention since the degrees $2^j$ exceed the grid size. The proof of (2) tolerates three changes in (1) and the stopping rule.

* When $|\log(|P_j|/2^{4M_0})|\le 1/10$, either stop or take the next step if $j<m$.
* When $\big||P_j|-t\big|\le1$ at the terminal step, either choice in the first test is allowed.
* A factor of two in the second threshold is immaterial.

Indeed these preserve (11) and (12) with adjusted constants. One may also round the derivative on each retained cell to absolute error $2^{-n}$.

For the discrete grid, use dyadic fixed point arithmetic with $n^6$ fractional bits for large $n$. Track $P_j,P_j',P_j'',D_j,D_j'$ using the product rule and the degree two recursion. Through the stopping index the exact moduli are at most $2^{C n^3}$. In fact every $P_i$ with $i<j$ has modulus at most $2^{4M_0+1}$, so the first derivatives and $D_i$ have a bound $(C 2^{4M_0})^{i+1}$ up to an absolute factor. The two further derivatives need at most a fixed power of this last bound by the differentiated recursion. The square of the last preterminal value also satisfies the stated estimate. On the box enlarged by one, each recursion step has Lipschitz constant at most $2^{C' n^3}$. There are $O(n)$ steps, so rounding gives absolute error at most $2^{-n^6/2}$ for large $n$. This is an induction up to the computed stopping index, since the absolute error at each intermediate index justifies the earlier upper bound when continuing. Use squared moduli for the comparisons. The first decision and the stopping decision therefore have the required accuracy.

On passing the first test, $|P_j'|\gtrsim M_0|P_j|$ by (12) and boundedness of $\delta$. This ensures accuracy of the second decision and of the quotient derivative
$$
       v_j'=\frac{D_j+cD_j'}{P_j'}-
                         \frac{cD_j P_j''}{(P_j')^2}.
$$
For example the rational expression on the rounded inputs may first be evaluated exactly and then rounded to $2n$ fractional bits. All these quantities have polynomial bit length. Accumulate the dyadic sums exactly. Integer thresholds can be used for the mesh exponents by taking $L=K\lceil\sqrt n\rceil\lceil\log_2(n+2)\rceil$ with sufficiently large fixed integer $K$, and the exponent of $R$ equal to $\lceil\log_2(n+2)\rceil^3$. The number of grid cells times the number of thresholds is still $\exp(O(\sqrt n\log n))$, as claimed. These statements concern existence of the bound, with no optimized value of $K$.

### What remains

The same test that works for the two limits also works for their difference, replacing $v_j'$ by $v_j'-1$ and dropping the constant. Each retained term is a rational function obtained by a short recursion, and the two tests are elementary comparisons. The grid does not solve the problem of summing these signed contributions. In particular even proving (3) would give one relation among the marked and unmarked coefficient sums, still requiring an independent evaluation for the area.

## 6. Fewer points and fewer heights

In (1)–(3) one may use the larger mesh
$$
     \Delta=\sigma 2^{-\lceil\log_2(n+2)\rceil^3}
$$
and only $O(\log^2 n)$ integer exponents in the maximum in (3). This reduces the total number of cells to $2^{2L+o(L)}$. All the heights use the same orbit data.

Indeed the rough second derivative bound for quadrature in §4 can be replaced, for each $x$ in a retained cell and every $y$ on the segment from $x$ to the sample, by
$$
   |v''(y)|\le C\sigma^{-3}
                   \int_{B(x,c_5\sigma)} |v'|\,dm .
$$
For small fixed $c_5$ these disks stay in $|c|<10$, $G>a_0 2^{-n}$ by (12) and Harnack. Apply Cauchy to $v'$ and submean on slightly smaller disks. Integrating in $x$ and reversing the two integrals costs a factor $O(\sigma^2)$ and leaves (8). Thus the quadrature error from displacement to the tags costs $O(Q_n\Delta/\sigma)$, as does the corresponding error from (13). This proves the mesh assertion.

For the heights put $h_0=(\log 2)2^{-n}$ and write $F(u)=I(h_0(3+u)/2)$. The complex bound [FirstFlux (10)](FirstFlux.md) gives $|F|\le Q_n$ on $|u|\le2$. Thus on $[-1,1]$ the error of Taylor approximation by degree $d=\lceil C_{10}\log^2(n+2)\rceil$ is bounded by $Q_n 2^{-d}$, smaller than $e^{-c_{11}\log^2 n}$ by choice of the constant. The polynomial is used only in this proof.

Take $J=32d$ and use only
$$
 t=2^{k_b},\qquad k_b=\operatorname{round}\left(
         \frac{M_0}{2}(3+\cos(b\pi/J))\right),
                       \qquad b=0,\ldots,J .                     \tag{14}
$$
These give samples at $u_b=2k_b/M_0-3$. Their angles $\arccos u_b$ differ from $b\pi/J$ by $O(M_0^{-1/2})$, by the square root modulus of continuity. For the Taylor polynomial $p$, the derivative of the trigonometric polynomial $p(\cos\theta)$ is bounded in modulus by $d\|p\|_{[-1,1]}$ by Bernstein. Since $d/\sqrt{M_0}\to0$, the supremum is at most twice the maximum of the sampled moduli for all large $n$. Thus with $S_n(t)=64\pi-\Delta^2\sum_{\mathcal P(t)} v_j'$,
$$
    \max_b |S_n(2^{k_b})| - O(e^{-c_0\log^2 n})
     \le \pi\!\sup_{h_0\le h\le 2h_0}|I(h)|
     \le 2\max_b |S_n(2^{k_b})|+O(e^{-c_0\log^2 n}).
$$
Bounded integer errors in the exponents clipped to $[M_0,2M_0]$ are harmless. One can use algebraic cosines, the slightly larger $d=\lceil\log_2(n+2)\rceil^3$ to avoid the unspecified constant, or all $M_0+1$ integer exponents.

## 7. Simultaneous control of all steps

For each $l\ge0$ put
$$
    V_l(c)=v(c)/D_l(c),\qquad
    I_l(h)=-\frac1{2\pi i}\oint_{G=h} V_l\,d\bar c .
$$
By [StepResponse §1](StepResponse.md) these are the individual responses, each equal to minus one half the normalized area derivative at the corresponding step. In particular $I_0=I$ and $\sum_l I_l=A$. Write
$$
   V_{j,l}(c)=
      \begin{cases}\displaystyle
       c\prod_{i=l}^{j-1}(2P_i)/P_j',&0\le l\le j,\\
      0,&l>j,\end{cases}
  \qquad
  \widehat I_l(h)=64\mathbf1_{l=0}-
                   \frac{\Delta^2}{\pi}\sum_{\mathcal P(t)}
                                   V_{j(c),l}'(c).
$$
Then on either mesh
$$
 \boxed{\displaystyle
   \sum_l|I_l(h)-\widehat I_l(h)|\le e^{-c_0\log^2 n},
   \qquad
   \sum_l|I_l(h)|\le Q_n,\qquad
   \sum_l\widehat I_l(h)=64-\frac{\Delta^2}{\pi}\#\mathcal P(t).}    \tag{15}
$$
The last equality is exact before rounding, since the sum of the suffix products through $j$ is $P_j'$ and $\sum_l V_{j,l}=c$.

To check the estimates, the sum of $|D_l|^{-1}$ is polynomially bounded on $E_b$ by the cubic estimate and escape. Also
$$
 \sum_l |(1/D_l)'|
     \le\sum_{i\ge0}\frac{|P_i'|}{|P_i|}
                             \sum_{l>i}\frac1{|D_l|}
     \le C(b+2)^C y^{-2}
$$
by the same suffix calculation as for (7). Thus (7) holds with $\sum_l|V_l|$ and $\sum_l|V_l'|$ respectively on the left. These sums are uniformly bounded on compact exterior sets. The integral estimates (8)–(9) and the proof in §6 with larger cells therefore apply in the sum of moduli.

For $l>0$ the expansion $V_l=O(c^{2-2^l})$ gives zero outer contribution in (10). On the disk in the proof of (12),
$$
   \sum_l |V_{j,l}-V_l|\le
        |v_j-v|\sum_{l\le j}|D_l|^{-1}
                      +|v|\sum_{l>j}|D_l|^{-1}
        \le C e^{-c_{12} M_0}.
$$
Apply Cauchy on the common circle and add absolute values. This proves (15). The same precision suffices in §5 using a reverse pass for the suffixes and their derivatives. The absolute errors permit arbitrary bounded weights on the steps, including weights depending on $n$.

Finally all constants in the stationarity test can be removed. On the centered grid let $B(t)$ be the number of samples inside $|c|<8$ omitted from $\mathcal P(t)$. Then
$$
       C_n(t)=\frac{\sum_{\mathcal P(t)}(v_j'-1)}{B(t)},\qquad
       \frac{\Delta^2 B(t)}{\pi}(1-C_n(t))
                             = I(h)+O(e^{-c_0\log^2 n}).
$$
Indeed the total disk count times $\Delta^2$ is $64\pi+O(\Delta)$, and $\Delta^2B(t)$ is bounded below by counting points in $|c|\le1/8$. Thus the test is $C_n(t)\to1$ uniformly over (14). The numerator counts the signed contribution from the later steps. The denominator is the total, in the same normalization up to the disk grid error. Formula (15) controls errors under addition of steps. It does not determine what fraction remains in the first one.
