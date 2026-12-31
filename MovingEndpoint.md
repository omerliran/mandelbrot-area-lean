# Decay with the critical target zero

Informal proof for review, December 31, 2026. We use a moving inverse with a **fixed endpoint** to obtain decay at the first absolute moment. In [ShortWindow](ShortWindow.md) there is exponential decay if the denominator is omitted or its target is averaged on a disk. For the present bound the pole stays at the prescribed target zero. Section 11 obtains a logarithmic window for the exact zero target and a fixed sample count for interpolating a difference of two root sums. A finite area value remains open. This argument has not been checked in Lean.

Let $f_c(x)=x^2+c$, $P_i(c)=f_c^i(c)$, $D_{i,j}=\prod_{i\le v<j}2P_v$, $D_j=D_{0,j}$, $G(c)=g_c(c)$ and $K_m=\{G\le B2^{-m}\}$ for fixed $B>0$. With $dm=dA/\pi$, use $\lesssim_*$ for losses of a constant times a power of $m+2$, both allowed to depend on $B$. Write $P$ for such a polynomial bound, not necessarily the same one at each occurrence. We prove that for some fixed $\eta>0$, uniformly over $0\le k\le m$,
$$
      \boxed{\displaystyle
       \int_{K_m}
            \frac{|D_{k,m}|}{2^{m-k}|P_m|}\,dm\lesssim_* 2^{-\eta(m-k)}.}         \tag{1}
$$
Thus [FilledDisk (A)](FilledDisk.md) can be replaced by an estimate with a polynomial loss and some exponential decay in the gap $m-k$. In §§1–5 we first obtain the polynomial bound for the maximum, without the exponential decay. In §§6–10 we prove decay by contradiction.

## 1. The orbit and the available bounds

Work first on the set $\mathcal E$ from [FilledDisk §1](FilledDisk.md). Omit the null set of repeated and zero orbit marks. We can take $m$ sufficiently large, since at bounded $m$ the zeros of $P_m$ are simple. On this set $|c|<3$ and the following bounds hold for $0\le i\le j\le m+1$,
$$
  |D_i|^{-1}\lesssim_*1,\qquad
  \prod_{i\le v<j}\max(4,2|P_v|)\le C_B4^{j-i},\qquad
  |D_{i,j}|^{-1}\lesssim_*\frac{1}{\min(\{1\}\cup\{|P_v|:i\le v<j\})}.   \tag{2}
$$
Use [FreeEndpoint](FreeEndpoint.md) for the last bound. Where the starting point has modulus greater than four one can simply use escape. In particular $|P_i|\ge e^{-C_B(m+1)}$ through $i=m$.

Choose an index $k$ maximizing the integrand in (1), resolving ties by the smallest index. Put
$$
\begin{aligned}
 L&=2^{m-k},\quad d=|D_k|,\quad W=|D_{k,m}|,\quad b=|P_m|,\\
 r&=\min(\{1\}\cup\{|P_i|:0\le i<k\}),\qquad
 s=\min(\{1\}\cup\{|P_i|:k\le i<m\}),\\
 z&=\min(r,s),\qquad u=\min(z,b),\\
 T_m&=\sum_{j=0}^m 1/D_j,\qquad
 \tau=|T_m|+b/|D_m|,\qquad M=d\tau,\qquad M_0=\min(1,M).
\end{aligned}
$$
Here $M$ in a formula is a positive number and not the Mandelbrot set. Then
$$
       |D_{k,k+i}|\ge2^i\quad(0\le i\le m-k),\qquad
       W\le C_B s L^2,\qquad
       M W=|P_m'|+b .                                               \tag{3}
$$
These follow from maximality, the clipped product with one mark retained and the derivative formula $P_m'=D_m T_m$.

Use dyadic bins in $r,s,b,d,\tau,W$ and fix $k$. Each variable lies between $e^{-C_B(m+1)}$ and $e^{C_B(m+1)}$ up to adjustment of $C_B$. Thus the number of bins is polynomial. Use the notation of the pointwise quantities also for bin representatives, allowing bounded factors. By [WeakSquare (2)](WeakSquare.md) the area of a bin is $\lesssim_* u^2$. We write
$$
                   Y=\int_{\rm bin}\frac{W}{Lb}\,dm
                          \lesssim_* \frac{W u^2}{L b}
                          \lesssim_* Ls u .                          \tag{4}
$$
Two cases already give $Y\lesssim_* 1/L$. The first is $W\le P/r$. The second is $b/|D_m|\ge z^2/P$, since then $W/(L b)\le P/(L d z^2)$. We may therefore assume
$$
           W> P_1/r,\qquad b/|D_m|<z^2/P_2                         \tag{5}
$$
for any two sufficiently large fixed polynomials. The thresholds can be applied to the bin representatives after enlarging by constants.

## 2. A bound from the expanding part of the orbit

In (5) we have
$$
                       M_0\gtrsim_* r s_*,\qquad s_*=\max(s,\sqrt r).                            \tag{6}
$$
For this use the quadratic differential in coefficient notation
$$
             Q(w)=\sum_{i=0}^m\frac{1}{D_i(w-P_i)} .
$$
Its $L^1$ norm on a sufficiently large fixed dynamical sublevel satisfies $\|Q\|\lesssim_*\tau$ by [FilledDisk (D)](FilledDisk.md) at the endpoint, or by §3 below at the original parameter. Write $t$ for the first positive integer with
$$
               |D_{k,k+t}|\ge P_1/r .
$$
We take $P_1$ large, so $3\le t\le m-k$. Up to and including $t$ the products are bounded by $C_B P_1/r$.
For $0\le j<t$ we have
$$
       2^{j+1}\le 2|P_{k+j}|\min(C_B4^j,P_1/r).
$$
Taking the geometric mean of the two upper bounds on the product gives
$|P_{k+j}|\ge C_B^{-1}\sqrt{r/P_1}$, adjusting the constant. This is where it matters that we need a lower bound only up to the first crossing.

Fix a radius between $\delta=r s_*/P_3$ and $2\delta$ about $P_k$ missing all poles on the circle, for a further large polynomial $P_3$. Let $i$ be the earliest enclosed index, so $i\le k$. We have
$$
        |P_{i+j}-P_{k+j}|\le 4\delta |D_{k,k+j}|
                         \quad(0\le j\le t),\qquad
        D_{i,i+j}/D_{k,k+j}=1+O(m^{-2}).
$$
Indeed each relative error for the shadowing points before step $t$ is at most $C_B P_1^{3/2}/P_3$ by the lower bounds $s$ and $C_B^{-1}\sqrt{r/P_1}$. In the difference recursion the factor compared with the reference derivative is $1+(P_{i+j}-P_{k+j})/(2P_{k+j})$. Taking $P_3$ large after $P_1$ gives both assertions by induction and multiplication.

Relative to the residue at $i$, the residues at $i+j$ for $1\le j\le t$ have moduli at most $(1+O(m^{-2}))2^{-j}$. If $k<i+t$, use this up to $k$ and then maximality at $k$ to keep this same bound through $m$. Otherwise for **every** $i+t<l\le k$ the relative cost is at most
$$
       |D_{i,i+t}|^{-1}|D_{i+t,l}|^{-1}
            \lesssim_* (r/P_1)/r = 1/P_1 ,
$$
with the polynomial cost independent of $P_1$, by (2). This also bounds the tail through $m$ with geometric decay after $k$. Choose $P_1$ so that in this case the sum of all costs after $i+t$ is below $1/100$. In either case $|D_i|\le 2d$. This argument allows the earlier shadow to occur and charges every later residue against its expansion.

The enclosed sum has modulus at least $1/(10|D_i|)$. If either of the next two poles is absent, the remaining terms in the geometric bound cost at most $3/4+o(1)$ besides the possible $1/100$ tail. If both are present, the first three relative residues sum to $1+w+w^2+O(\delta)$ with $w=1/(2P_k)$ and $|w|\le1/2$. Its real part is at least $1-1/8-|w|^2-O(\delta)$ by completing a square. The remaining geometric terms cost at most $1/4+o(1)$, again allowing the additional $1/100$ tail. Integrate the circle bound for $|Q|$ in the radius. We obtain $\tau\gtrsim_*\delta/d$ and hence (6).

## 3. A transversality estimate with a small initial error

Here is the ingredient for the parameter disks. Use a parameter $a$ of modulus at most four, and a finite orbit
$$
 x_{j+1}=x_j^2+a,\qquad 0\le j\le m,\qquad
 E_j=\prod_{i<j}2x_i,\qquad
 \Delta=|x_0-a|,\qquad
 \lambda=|x_m|/|E_m| .
$$
Assume a fixed bound on the orbit through $m+1$ and $|E_j|^{-1}\lesssim_*1$ through $m+1$. We use
$$
  \boxed{\displaystyle
    \left\|\sum_{j=0}^m\frac{e_{x_j}}{E_j}\right\|
       \lesssim_* \left|\sum_{j=0}^m\frac1{E_j}\right|+\lambda+\Delta ,
           \qquad e_y(w)=\frac1{w-y}.}                               \tag{7}
$$
As usual the polynomial in $\lesssim_*$ multiplies the entire right side. The norm is on $\{g_a<B_0\}$ with $B_0$ large enough for a fixed neighborhood of all orbit marks. The polynomial loss in (7) is uniform given the bounds in the assumptions.

We detail the adaptation of [Inside §3](Inside.md) and [FilledDisk §2](FilledDisk.md). Let $b_m\ge1$ be a fixed polynomial bound on $1/|E_j|$, put $h_0=2^{-(m+2)^2}$ and
$$
              R_0=(m+2)^4 b_m(\lambda+\Delta).
$$
Every pole $x_i$ can be moved by at most $R_0 |E_i|$ to a bounded point $y_i$ with $g_a(y_i)\ge h_0$. Indeed, otherwise this whole disk has height below $h_0$, so all its images through $(m+2)^2$ steps are uniformly bounded. Under $f_a^{m-i}$ it covers a disk about $x_m$ of radius
$$
                  \frac{|E_m|R_0}{C(m+2)}\ge 2|x_m|.
$$
Here we used the harmonic disk estimate of Inside, with derivative times source radius $|E_m|R_0\ge |x_m|\ge e^{-C(m+1)}$ by the hypotheses. One more step covers a disk about $a$ of radius $|E_m|^2 R_0^2/(4C^2(m+2)^2)$. We may recenter at $x_0$ at cost at most $\Delta$. The rule can now be repeated from $x_0$ with any obtained radius $R\ge R_0$, giving at least
$$
                \frac{|E_m|^2 R^2}{8C^2(m+2)^2}
$$
after recentering. In fact the ratio to $R$ at $R_0$ is already at least a constant times $(m+2)^2$ since $|E_m|^2\lambda=|E_{m+1}|/2$. The loss $\Delta\le R_0$ is therefore harmless. Starting with the first covering and repeating $O(\log(m+2))$ times gives a contradiction by the squared growth and $R_0\ge e^{-C(m+1)}$. A closest point of the level suffices if a pole needs moving.

Write $\mathcal A=(f_a)_*$ for the pushforward of quadratic differentials and $Q_x$ for the rational function in (7). The total $L^1$ error from moving poles costs $\lesssim_*\lambda+\Delta$, since the kernel difference at separation $\eta\le1$ costs at most $C\eta\log(e/\eta)$ and $R_0 |E_i|\ge e^{-C(m+1)}$. For larger separations use a constant bound. Apply the layer estimate [Inside (4)](Inside.md) to the displaced sum, using the height exponent $(m+2)^2$. Thus the portion of $\|Q_x\|$ on $h_0/3<g_a<B_0$ is at least
$$
                        P^{-1}\|Q_x\|-P(\lambda+\Delta).
$$
Use the exact equation
$$
       Q_x-\mathcal A Q_x
        = \left(\sum_{i=0}^m E_i^{-1}\right)e_a
             + e_{x_0}-e_a - E_{m+1}^{-1}(e_{x_{m+1}}-e_a).
$$
It follows by $\mathcal A e_x=(e_{f_a(x)}-e_a)/(2x)$. The norm of the last term costs $\lesssim_*\lambda$ by $x_{m+1}-a=x_m^2$. For the initial difference use the combined bound $\lesssim_*\lambda+\Delta$ even if $\Delta$ itself is extraordinarily small, since $\lambda\ge e^{-C(m+1)}$. The change of variables inequality gives
$$
          \int_{g_a<b'} |\mathcal A Q_x|\,dm
                 \le \int_{g_a<b'/2}|Q_x|\,dm.
$$
Telescope the equation for $(m+2)^2+O(1)$ steps so that $B_0$ drops below $h_0/3$ under these halvings, and use the layer estimate. This proves (7).

## 4. Fixing the endpoint while moving the parameter

Fix a reference point $c$ satisfying (5). In this section all unmarked orbit quantities refer to $c$. For
$$
                    |a-c|<z^2/P_4
$$
lift **backwards** from $x_m(a)=P_m(c)$, choosing the orbit $x_i(c)=P_i(c)$. We can choose $P_4$ so that all the functions $x_i$ are holomorphic on this disk with
$$
 \max_{i<m}|x_i(a)-P_i(c)|\lesssim_* |a-c|/z,\qquad
 |x_0(a)-P_0(c)|\lesssim_* |a-c|,\qquad
 E_i(a)/D_i=1+O((m+2)^{-2})\quad (0\le i\le m+1).                   \tag{8}
$$
In detail, let $\xi_i=x_i(a)-P_i(c)$. On continuation from $c$ one has
$$
       \xi_i=-\sum_{j=i}^{m-1}\frac{a-c+\xi_j^2}{D_{i,j+1}},
$$
by iterating the difference equation with $\xi_m=0$. By (2) the maximum $X$ of the shifts satisfies
$X\le P(|a-c|+X^2)/z$ for a fixed $P$. On the given disk this prevents $X$ from reaching $z/(2P)$ and implies $X\le2P|a-c|/z$ by taking $P_4$ large. Hence all the square roots stay away from zero and admit continuation along every path. Use monodromy. At $i=0$ the stronger first bound in (2) gives the improvement in (8). All relative errors before $m$ can be made smaller than $(m+2)^{-4}$, and the last mark is fixed. This proves (8).

Put $e(a)=a-x_0(a)$. The key improvement is
$$
     |e(a)|\le C |T_m(c)|\,|a-c|\qquad (|a-c|\le z^2/P_5).           \tag{9}
$$
Indeed $e'(a)=\sum_{i=0}^m E_i(a)^{-1}$ by the fixed terminal value. In (7), $\Delta=|e(a)|\lesssim_* |a-c|$ by (8) and $\lambda\le2b/|D_m|$. All poles except $x_0$ have distance at least $z^2/2$ from $a$ by $x_i-a=x_{i-1}^2$, whereas $x_0$ has distance at most $z^2/8$. Its residue one gives a lower bound by a constant times $z^2$ for the norm, by circle integration. Choose $P_2,P_4$ sufficiently large in (5) and (8). This choice is possible since the polynomial in (7) is fixed using (2) and comparability alone. It follows that throughout the disk
$$
                       z^2/P\le |e'(a)|\le P .
$$
The harmonic function $\log|e'|$ is bounded in absolute value by $C_B(m+1)$, with constants allowed to depend on the fixed polynomials. Its variation is bounded by a constant on reducing the radius by a further factor $2(m+2)$ by the interior gradient estimate. Since $e(c)=0$ and $e'(c)=T_m(c)$ this proves (9).

## 5. Parameter disks and the integral

Take
$$
         H=\frac{z^2}{P_6\max(1,M)}
$$
for a sufficiently large polynomial, using bin representatives. For $|a-c|\le H$ compare the true orbit of $a$ with the lift of §4. Put $v_i=P_i(a)-x_i(a)$. Then
$$
                    v_0=e(a),\qquad v_{i+1}=2x_i v_i+v_i^2.
$$
Through $i=k$ we have $|v_i|\le2|E_i(a)e(a)|$. Indeed for $i<k$ we have $|D_i|\lesssim_* d/r$ by (2), so the proposed bound gives $|v_i|\lesssim_* M H/r$. Since $|x_i|\ge r/2$ and $M H\le r^2/P_6$, multiplication of the factors $1+v_i/(2x_i)$ proves the assertion inductively. Thus
$$
    |P_i(a)-P_i(c)|\le r/2\quad(i<k),\qquad
    |v_k|\le C M H .                                                 \tag{10}
$$
For the rest of the orbit every segment of length $j$ in the lift has derivative bounded by $C_B4^j$ by (2) and (8). Hence $|v_{k+j}|\le C'4^j M H$ while $0\le j\le m-k$ and $4^j M H$ is below a sufficiently small constant. For the induction, take $C'$ twice the constant in the linear bound. Summing the propagated squares gives an error at most
$$
      C_B\sum_{i<j}4^{j-1-i}(C'4^i M H)^2\le C_B(C')^2(4^j M H)^2 .
$$
At the last such index the true orbit is bounded. The escape rate therefore satisfies
$$
       \sup_{B(c,H)}G\lesssim_* 2^{-k}
              \big(L^{-1}+z\sqrt{M_0}\big).                         \tag{11}
$$

Cover the bin by mesh squares of side $H/100$ meeting it, choosing one reference point $c$ of the bin per square. The number of squares is $\lesssim_* r^2/H^2$, by (10) and WeakSquare on the **earlier** minimum, or by boundedness if $r$ is comparable to one. For clarity, WeakSquare stated on $|a|\le2$ also suffices here. A point with $|a|>2$ has $|P_i(a)|>2$ for all $i$.

In each square the integral over its intersection with the bin of $(|P_m'/P_m|+1)^2$ is at most $P(1+2^m\sup_{B(c,H)}G)$. Indeed for a representative $b_*$ of the bin,
$$
   \Delta_a\log(1+|P_m(a)/b_*|^2)
     =\frac{4 b_*^2 |P_m'(a)|^2}{(b_*^2+|P_m(a)|^2)^2}
$$
controls the squared logarithmic derivative on the bin. Use a smooth cutoff equal to one on the square and supported in the disk, with Laplacian of bounded $L^1$ norm. The logarithm is bounded there by $C_B(m+1)+2^{m+1}\sup G$ by the escape rate comparison. Integrate by parts.

By (3), Cauchy–Schwarz, the area estimate before (4) and (11),
$$
 \begin{aligned}
   Y &\lesssim_* \frac{u r}{L M H}\sqrt{1+L z\sqrt{M_0}}\\
     &\lesssim_* \frac{u r}{z^2 M_0}
             \left(L^{-1}+L^{-1/2}z^{1/2}M_0^{1/4}\right).           \tag{12}
 \end{aligned}
$$

Write $V=Lsu$ and $\gamma=rs_*/M_0\lesssim_*1$. Bounds (4) and (12) become
$$
 Y\lesssim_* \min\left\{
   V\frac{u}{b}\frac{W}{sL^2},\
   \frac{\gamma}{V}\left(\frac{u}{z}\right)^2\frac{s}{s_*}
       +\frac{\gamma^{3/4}}{\sqrt V}\left(\frac{u}{z}\right)^{3/2}
              \frac{r^{1/4}s^{1/2}}{s_*^{3/4}}\right\}.             \tag{13}
$$
The coefficient $r^{1/4}s^{1/2}/s_*^{3/4}$ is bounded by $(zs)^{1/12}$. For $r\le s$ use $s_*^{3/4}\ge s^{5/12}r^{1/6}$, and for $s<r$ use $s^{1/2}r^{-1/8}\le s^{3/8}$. Since $(u/z)^{3/2}(zs)^{1/12}\le(us)^{1/12}$, the last term including $V^{-1/2}$ is $\lesssim_* L^{-1/12}V^{-5/12}$. Using the first alternative at $V\le1$ and the second otherwise gives $Y\lesssim_*1$ in all cases.

Sum over the polynomially many bins. To restore the excluded attracting components use [FilledDisk §6](FilledDisk.md). For the inverse multiplier chart $g$ of each component of period at most $N$ and each $k$, the function
$$
       v\,\frac{D_{k,m}(g(v))}{L P_m(g(v))}\,g'(v)^2
$$
is holomorphic on the disk because a possible pole at the center is at most simple. The nondecreasing circular means of its absolute value, integrated against $d|v|$, give the bound by $8N$ times the integral on the annulus $1-1/(8N)<|v|<1$. These annuli lie in $\mathcal E$ up to the omitted null set and are disjoint. Here $N$ is polynomial in $m+2$ as in FilledDisk. Summing over $k$ proves the polynomial bound for the maximum.

## 6. A necessary configuration for failure of decay

To prove (1) we need a bound by $P L^{-\epsilon}$ for some fixed $\epsilon>0$. We first describe what a failure of this bound requires. First, any fixed power $0<p<1$ of the integrand **does** give such decay. On $|P_m|\ge L^{-1/2000}$ apply [ShortWindow (16)](ShortWindow.md) and Hölder. On the remaining set use the polynomial bound just proved, Hölder and WeakSquare to gain $L^{-(1-p)/1000}$. The two estimates are on $K_m$ itself.

For the first power it suffices to have the improvement on bins in $\mathcal E$ with the maximizing $k$. Indeed for a specified $k'$ and a maximizing $k$, write $L'=2^{m-k'}$. Whenever $L\ge(L')^{1/4000}$ the bin improvement for $k$ gives decay in $L'$. Otherwise on $|P_m|\ge(L')^{-1/2000}$ use ShortWindow for $k'$ as before. On the complementary set use $C_B L/|P_m|$ as the majorant and integrate by WeakSquare in dyadic annuli to gain $(L')^{-1/4000}$. Finally fill the components as before for the specified $k'$.

Consequently if there is no such decay there is a sequence of bins satisfying (5) with
$$
    L\longrightarrow\infty,\qquad m+2=L^{o(1)},\qquad Y=L^{o(1)}.
$$
Indeed we may violate the putative bin bound $(m+2)^n L^{-1/n}$ with $n$ tending to infinity and use the polynomial bound already proved. Pass to subsequences. Formula (13) first forces $V=L^{o(1)}$ and then every bounded factor of the first alternative and the first term of the second alternative to be $L^{o(1)}$. We obtain
$$
 \begin{aligned}
   r&=L^{-\rho+o(1)},& s&=L^{-\sigma+o(1)},&
   \rho+\sigma&=1,\qquad 2/3\le\rho\le1,\\
   b&=L^{-\rho+o(1)},& W&=L^{1+\rho+o(1)},&
   M&=L^{-1+o(1)}.                                                  \tag{14}
 \end{aligned}
$$
In fact $s/s_*=L^{o(1)}$ requires $s\ge \sqrt r L^{-o(1)}$ and $s<r$ would force $s,r,u=L^{o(1)}$, impossible. These statements apply uniformly to points of the chosen bins. In particular $|P_m'|=L^{\rho+o(1)}$ there.

## 7. The earlier returns are constrained too

Along any sequence in (14), with $q=\log_2 L=m-k$, we claim
$$
 \boxed{\quad d=L^{2\rho-1+o(1)},\qquad
       \tau=L^{-2\rho+o(1)},\qquad
       |D_m|=L^{3\rho+o(1)}.\quad}                                 \tag{15}
$$
We also obtain a necessary earlier copy of part of the expanding orbit, below. In what follows bounds with $o(1)$ along such sequences are uniform in the indicated indices. Equivalently they can be proved by contradiction along arbitrary choices of the indices.

### Separation on the scale $1/L$

For every fixed $a>0$,
$$
           |P_j-P_k|\ge L^{-1-o(1)}\qquad
                   (0\le j\le k-aq).                               \tag{16}
$$
Otherwise $|P_j-P_k|\le L^{-1-\delta}$ on a subsequence for some fixed $\delta>0$, which may be decreased to be smaller than $1/4$. Such a pole is enclosed by every circle in §2. For the earliest enclosed index $i$ the proof there gives $d/|D_i|\le L^{o(1)}$, since $\tau\gtrsim_* r s_*/|D_i|$ and $M=L^{-1+o(1)}$. Also $|D_j|\ge |D_i|/2$ by the relative residue bounds in §2. Hence $|D_{j,k}|\le L^{o(1)}$.

But the shadow from $P_j$ persists to the first $t'$ with $|D_{k,k+t'}|\ge L^{\rho+\delta/2}$, which exists by (14). Indeed the relative errors before this crossing are $O(L^{-1-\delta} L^{\rho+\delta/2}/s)=L^{-\delta/2+o(1)}$, by the same induction as in §2. If $k-j\le t'$ this forces $|D_{j,k}|\ge 2^{k-j}/2$. Otherwise (2) after $j+t'$ gives $|D_{j,k}|\ge L^{\delta/2-o(1)}$. Either contradicts the upper bound and proves (16).

It follows that for $a q\le v<k$ we have
$$
     |P_v|\,|D_{v,k}|\ge L^{-1-o(1)},\qquad
                  |D_{v,k}|\ge L^{-1/2-o(1)}.                       \tag{17}
$$
Indeed the critical values of $f_c^{k-v}$ belong to the list $P_0,\ldots,P_{k-v-1}$. Its inverse at $P_k$ through $P_v$ thus exists on a disk of radius $L^{-1-o(1)}$ and omits zero. Quarter gives the first estimate. For the second, write $y$ for the minimum capped at one on $v,\ldots,k-1$. By (2) we are done if $y\ge L^{-1/2}$. Otherwise, as in [FreeEndpoint §2](FreeEndpoint.md), stop at the first entry into the last good radius at least $y$. The derivative to this entrance $w$ is at least $L^{-o(1)}$ and $|P_w|\le y L^{o(1)}$. Use the first estimate at $w$ and multiply.

Take $h$ to be the first entrance of $P_0,\ldots,P_{k-1}$ into the last good radius at least $r$, using the fixed width and common horizon $m$ throughout. Then $|P_h|=L^{-\rho+o(1)}$. Since $|D_{h+1}|\ge L^{-o(1)}$ and $|D_h|\le C_B4^h$, we have $h\ge(\rho/2-o(1))q$. Apply (17) at $h$ and use the prefix floor through $h+1$ to obtain
$$
       d=|D_h|\,|D_{h,k}|\ge L^{2\rho-1-o(1)} .
$$
Conversely the residue at $c$ on the disk of radius $z^2/2$ and (7) give $\tau\ge L^{-2\rho-o(1)}$. By (14) this gives the reverse bound on $d$ and proves (15). In particular
$$
              |D_h|=L^{\rho+o(1)},\qquad |D_{h+1}|=L^{o(1)}.         \tag{18}
$$
The same holds at any earlier mark of size $L^{-\rho+o(1)}$ before $k$.

### An earlier expansion with small initial derivative

There must be indices $i,g$ such that
$$
 \begin{gathered}
   0\le i<h\le g<k,\qquad i+g+1=k,\qquad
   |P_i-P_k|=L^{-1+o(1)},\qquad |D_i|=L^{o(1)},\\
   |P_g|=L^{-1/2+o(1)},\qquad
   |D_g|=L^{2\rho-1/2+o(1)},\qquad |D_{g+1,k}|=L^{o(1)}.             \tag{19}
 \end{gathered}
$$

For the proof start with a disk about $P_k$ of radius $R=32 |P_h|\,|D_{h,k}|=L^{-1+o(1)}$. Lift as in the round-cut argument of [FreeEndpoint §1](FreeEndpoint.md) through $k-h$ steps, stopping at the first deep occurrence of $c$. Explicitly use univalent maps $u_j$ on the unit disk with $u_j(0)=P_{k-j}$ and $v_j=f_c^j\circ u_j$ univalent into the starting disk. Start with $u_0(w)=P_k+Rw$. Whenever $c$ is in the image but its preimage has modulus greater than $1-(m+2)^{-2}$, cut it out as in FreeEndpoint at derivative cost a factor at least $1-2(m+2)^{-4}$, then lift. When $c$ is omitted lift directly. Thus $|v_j'(0)|\ge R/2$ throughout.

If there were no deep occurrence before step $k-h$, the final $u_{k-h}$ would omit zero and have derivative modulus at least $R/(2|D_{h,k}|)$, violating quarter at $P_h$. At the stopping step $i<k-h$ we have $u_i(w_0)=c$ with $|w_0|\le1-(m+2)^{-2}$. Put $g=k-i-1$. Then $|P_i-P_k|\le R$ and (16) gives the reverse bound up to $L^{o(1)}$. Distortion at $w_0$ and zero for both maps shows
$$
   |D_i|=|D_{g+1,k}| L^{o(1)},\qquad
   |P_g|^2 |D_{g+1,k}|\le R L^{o(1)}.                               \tag{20}
$$
The first follows by taking ratios of derivatives at the two points. For the second apply growth to $u_i$ using $|u_i(w_0)-u_i(0)|=|P_g|^2$. By (17) at $g$ the second bound in (20) is sharp up to $L^{o(1)}$.

Fix an arbitrarily small $\epsilon>0$. Let $t_\epsilon$ be the first time $|D_{k,k+t_\epsilon}|\ge L^{\rho-\epsilon}$. The orbit from $P_i$ shadows the orbit from $P_k$ through this time. Relative errors before the crossing are $L^{-\epsilon+o(1)}$ by (14), (20) and the induction in §2 using $R$ for the initial separation. If $i+t_\epsilon\le k$, apply (17) to the remaining segment when nonempty, since $t_\epsilon\ge(\rho-\epsilon)q/2-O(1)$. If $i+t_\epsilon>k$, use (3) and $k-i\ge h+1$. In either case
$$
               |D_{i,k}|\ge L^{\rho-1/2-\epsilon-o(1)} .
$$
Hence $|D_i|\le L^{\rho-1/2+o(1)}$ by (15) and arbitrariness of $\epsilon$. By (20) this forces
$$
                |P_g|^2\ge L^{-\rho-1/2-o(1)} .
$$
Quarter and distortion applied to $u_i$ at $w_0$ give a disk about $c$ of radius at least $|P_g|^2 L^{-o(1)}$ on which $f_c^i$ is univalent. Indeed the distance to the edge of the chart at $w_0$ dominates $|u_i(w_0)-u_i(0)|$ up to a polynomial factor. If $i>h$, $f_c^h$ takes this disk univalently into the complement of zero. Quarter and (18) would force the radius to be at most $L^{-2\rho+o(1)}$, impossible since $\rho>1/2$. Also $i=h$ is impossible since $|P_i|\ge 1-o(1)$. Thus $i<h$.

In fact $i+t_\epsilon\le h$, since before this crossing the shadowing marks have modulus at least $s/2\gg |P_h|$. The remaining segment up to $h$ is a first entry at the selected good radius, with derivative at least $L^{-o(1)}$ by the first-entry estimate of FreeEndpoint. Here we can start at any index up to $h$ and use the same list down to that good radius, since no earlier mark is in it. By (18),
$$
       L^{\rho+o(1)}=|D_h|\ge |D_i| L^{\rho-\epsilon-o(1)} .
$$
The prefix floor and arbitrariness of $\epsilon$ give $|D_i|=L^{o(1)}$. Now (20), its sharpness and (15) yield the remaining assertions of (19).


## 8. From the early expansion to all later returns

We now rule out this configuration. This step needs a polynomial horizon $N$ that can be much longer than the given orbit. Use the choice in [FilledDisk §2](FilledDisk.md), increasing the fixed power if necessary. All the polynomial costs in this section are $L^{o(1)}$. We work with the same multiplier restriction defining $\mathcal E$ to that horizon. In particular $|D_j|\ge L^{-o(1)}$ through $N$ by [FilledDisk §1](FilledDisk.md).

Fix $\delta=1/100$. Choose two good radii for [FirstEntry](FirstEntry.md) at fixed width $1024$ and horizon $N$, of sizes
$$
                 A=L^{-\rho+9\delta+o(1)},\qquad
                 B_1=L^{-\rho+3\delta+o(1)} .
$$
This is possible since the total number of excluded scales is $O(\log(N+1))=o(q)$. As before the derivative of a segment to first entrance in either disk from any bounded starting point of modulus at most four is at least $L^{-o(1)}$ by multiplication down to that good scale. The starting point itself may be the entrance.

Let $J$ be the first index with $|P_J|\le A$, so $J\le h$. Then
$$
       |D_J|=L^{\rho+o(1)},\qquad
             |D_j|\le L^{\rho+o(1)} \quad(0\le j\le J).             \tag{21}
$$
The upper bounds hold all the way to $h$ by (18) and first entry to the radius defining $h$. For the lower bound, recall from the proof of (19) that $f_c^i$ is univalent on a disk about $c$ of radius at least $L^{-1-o(1)}$ by (19) and the deep occurrence argument. For each $j<i$, $f_c^j$ maps this disk univalently into the complement of zero. Quarter gives $|P_j|\ge L^{-1-o(1)}|D_j|$, which together with $|D_{j+1}|\ge L^{-o(1)}$ gives $|P_j|\ge L^{-1/2-o(1)}>A$. Here $9\delta<\rho-1/2$. The marks from $i$ up to but excluding $i+t_\epsilon$ have size at least $s/2>A$. Therefore $J\ge i+t_\epsilon$. Apply the first-entry derivative bound from $i+t_\epsilon$ to $J$ and use the shadowing estimate to get
$$
                     |D_J|\ge L^{\rho-\epsilon-o(1)} .
$$
Letting $\epsilon$ decrease proves (21).

The important consequence is
$$
  \boxed{\displaystyle
    0\le j<N,\quad |P_j|\le B_1\qquad\Longrightarrow\qquad
                         |D_j|\ge L^{\rho-o(1)} .}                 \tag{22}
$$
Indeed, for every $|x|\le B_1$ the orbit from $c+x^2$ shadows that from $c$ through $J$ with derivative ratio $1+o(1)$. The bound on relative errors before step $J$ in the induction of §2 is now
$$
             O(B_1^2 L^{\rho+o(1)}/A)=L^{-3\delta+o(1)} .
$$
The orbit is outside $B(0,B_1)$ before step $J$ and bounded by one at step $J$.

If $j$ in (22) is the first such visit, use (21) and the first entry from $J$ to $j$ at $B_1$. Otherwise take the **last** such visit $l<j$. We have $P_{l+1}=c+P_l^2$. Thus $j\ge l+1+J$, and
$$
   |D_j|=|D_{l+1}|\, |D_{l+1,l+1+J}|\, |D_{l+1+J,j}|
                  \ge L^{-o(1)} L^{\rho-o(1)} L^{-o(1)} .
$$
The factors use the prefix floor, the shadowing estimate and first entry at $B_1$, respectively. In particular the losses are paid only once, regardless of the number of previous visits. This proves (22).

## 9. A power saving in the dynamical plane

Write $y=L^{-\rho+2\delta}$. Then
$$
        m_z\{x:\exists\,0\le p\le N,\quad |f_c^p(x)|\le y\}
                             \le L^{-2\delta+o(1)}.                 \tag{23}
$$
We give the argument because a quasipolynomial loss in this step would not suffice.

For an orbit $x_0,\ldots,x_p$ first entering the closed disk of radius $y$ at time $p>0$, start with the disk about $x_p$ of radius $B_1/2$. Use the round-cut construction as in §7 or [FreeEndpoint §1](FreeEndpoint.md), now aiming for an inverse through $x_0$ on a concentric disk of radius $B_1/16$. At each $j<p$ write $u_j(0)=x_{p-j}$, $v_j=f_c^j\circ u_j$ mapping univalently into the starting disk. We have $|u_j(0)-c|\ge y^2$. If $u_j(w)=c$ then $P_j=v_j(w)$ has modulus at most $y+B_1/2<B_1$. By Schwarz–Pick on $v_j$, growth for $u_j$ centered at $w$, and (22),
$$
   (1-|w|)^2
      \le \frac{B_1}{|D_j| y^2}
      \le L^{-\delta+o(1)} .
$$
The total derivative loss in cutting is $o(1)$ since $N=L^{o(1)}$. Thus the final $|v_p'(0)|\ge B_1/4$, and quarter proves the inverse assertion.

Restrict these branches to the common disk $B(0,B_1/32)$ containing the disk of radius $y$. For fixed $p$ the distinct restrictions have disjoint image by uniqueness of inverse germs. All images lie inside the disk of radius four by escape. On every branch the area of the image of the disk of radius $y$ is at most $(32y/B_1)^2$ times the area of its full image, by monotonicity of the mean squared derivative. Summing first at a fixed time and then over $p$, including the initial disk, gives (23).

## 10. Contradiction from the reciprocal coefficients

We finish using [FilledDisk §2](FilledDisk.md), replacing its dynamical area input by (23). Put
$$
       T(t)=\sum_{j=0}^m \frac{t^j}{D_j},\qquad
       Q(t)=\sum_{j=0}^m \frac{t^j e_{P_j}}{D_j},\qquad
       \mathcal D=D_{m+1}^{-1}(e_{P_{m+1}}-e_c).
$$
Then $Q(t)-t\mathcal A Q(t)=T(t)e_c-t^{m+1}\mathcal D$ with $\mathcal A=(f_c)_*$. The quantity $\lambda=b/|D_m|$ equals $L^{-4\rho+o(1)}$ by (14) and (15). Thus
$$
 \|\mathcal D\|\lesssim_* \lambda,\qquad
     \|Q(t)\|\lesssim_* |T(t)|+\lambda
               \quad \text{on } |t|\le1+(m+2)^{-a}
$$
for a sufficiently large fixed $a$, by [FilledDisk (D)](FilledDisk.md). Recall that the norm is on a fixed large dynamical sublevel. This argument does not use the inverse coefficients. In the proof of (7) one simply weights the poles by $t^j$ at the original $c$ and iterates the displayed equation for $O((m+2)^2)$ steps. Choosing $a$ large compared to the polynomial cost of the layer estimate absorbs the excess from the final power of $|t|$.

Set $R_0=r/2$ for this section. The only pole in $B(c,R_0^2)$ is $c$, with residue one. Hence $|T(t)|\ge L^{-2\rho-o(1)}$ on the indicated disk. Use the expansion
$$
                   1/T(t)=\sum_{p\ge0}\alpha_p t^p .
$$
With $N=\lceil(m+2)^{A_0}\rceil$ and $A_0>2a+4$ as in FilledDisk, Cauchy's estimate gives $\sum_{p>N}|\alpha_p|\le1$ for large $m$, since $\log L=O(m)$. The constants to choose $a$ only used the prefix estimates to $m+1$ and the fixed dynamical layer bound, so one may take $A_0$ this large from the start.

For $p\le N$, extract the coefficient of $t^p$ after dividing the pushforward identity by $T(t)$. As in [FilledDisk (E)](FilledDisk.md), apply
$$
            \Lambda(V)=R_0^{-4}\int_{B(c,R_0^2)}(w-c)V(w)\,dm_w .
$$
It has norm at most $R_0^{-2}$ and $\Lambda(Q(t)/T(t))=1/T(t)$. Since $\mathcal A$ is a contraction on the sublevel,
$$
   |\alpha_p|\le |\Lambda(\mathcal A^p e_c)|
          + R_0^{-2}\|\mathcal D\|\sum_{j<p}|\alpha_j| .
$$
Here the second term bounds the sum from indices $j+v=p-m-1$ with terms $\alpha_j\mathcal A^v\mathcal D$ before applying the functional. Using $\mathcal A1=e_c/2$ and (23) gives
$$
 \begin{aligned}
      |\Lambda(\mathcal A^p e_c)|
       &\le 2 R_0^{-2} m_z\{x:f_c^{p+1}(x)\in B(c,R_0^2)\}\\
       &= 2 R_0^{-2} m_z\{x: |f_c^p(x)|<R_0\}
        \le L^{2\rho-2\delta+o(1)} .
 \end{aligned}
$$
Since $N R_0^{-2}\|\mathcal D\|\le L^{-2\rho+o(1)}$, the same upper bound holds for $\max_{p\le N}|\alpha_p|$. Summing at $t=1$ yields
$$
            |T_m|^{-1}\le L^{2\rho-2\delta+o(1)},
$$
contradicting $|T_m|\le \tau=L^{-2\rho+o(1)}$. This proves the decay asserted in (1). No effective choice of the decay exponent is claimed here.

## 11. The two root lists

Here is the consequence at zero in the notation of [ShortWindow §8](ShortWindow.md) and [TerminalWindow](TerminalWindow.md). Set $D=2^m$. For $1\le k\le m$ and $m\ge2$, put
$$
 J_{m,k}(u)=\sum_{P_m(x)=u}\bar x
          \frac{P_k(x)D_{k,m}(x)}{2^{m-k}P_m'(x)},\qquad
 I_k=a+\int_{\mathbb C\setminus M}(1-F_k)\,dm ,
$$
where here $M$ denotes the Mandelbrot set, $a=|M|/\pi$, $h_c=2\partial_z g_c$ on the dynamical escape set and $F_k=P_k h_c(P_k)$. The target $u$ will be regular. For some $\eta>0$, decreasing the one in (1) if necessary,
$$
       \boxed{\displaystyle |J_{m,k}(0)-I_k|
                    \lesssim_* 2^{-\eta(m-k)} .}                     \tag{24}
$$
Indeed use [ShortWindow (17)](ShortWindow.md) at the level of its proof. On $K_m$ with $B$ fixed large, the integral of $|P_k D_{k,m}/(2^{m-k}P_m)|$ now has this bound by (1) since $P_k$ is bounded. The exterior $F_k$ integral in this set and the comparison outside $K_m$ are unchanged, since the extra factor $P_m/(P_m-u)$ used there is exactly one. This proves (24) by the partial fraction identity for $J_{m,k}$. Thus for every $b>0$ the sum of the errors in (24) over $1\le k\le m-C_b\log(m+2)$ is $O((m+2)^{-b})$ for sufficiently large $C_b$.

We also obtain a polynomial bound for the complete reversed discrepancy between **two finite algebraic sums** when $u=D$. More generally take any $|u|=D$ and $m$ sufficiently large. Put
$$
 \begin{aligned}
       C_m(t;u)&=\frac1D\sum_{P_m(x)=u}
               \frac{|x|^2}{P_m'(x)}
                       \sum_{j=0}^m t^j D_{j,m}(x),\\
       Y_m(z;u)&=z^m\big(C_m(2/z;u)-C_m(2/z;0)\big).
 \end{aligned}
$$
All roots in both lists are simple. At the outer target use the fact that all critical values of $P_m$ have modulus at most two by [UnitLogs §1](UnitLogs.md). By $c\sum_{j=0}^m 2^j D_{j,m}=D P_m$, which follows by induction,
$$
           Y_m(1;u)=\sum_{P_m(x)=u}\frac{u\bar x}{P_m'(x)} .
$$
There are absolute $C,\eta>0$ such that
$$
     \boxed{\displaystyle
       |[z^l]Y_m(z;u)|\le C(m+2)^C 2^{-\eta l}\quad(0\le l\le m),
       \qquad Y_m(1;u)\longrightarrow a .}                          \tag{25}
$$
For $u=D$ the value at one is the trace used in [UnitLogs](UnitLogs.md). We include the argument for its convergence.

### Comparing the coefficients

Take $j=m-l$, $L=2^l$ and $H(c)=cD_{j,m}(c)/(L P_m(c))$. By partial fractions
$$
           [z^l]Y_m(z;u)=
            -\int_{\mathbb C} H(c)\frac{u}{P_m(c)-u}\,dm(c).         \tag{26}
$$
Indeed the residues of $H u/(P_m-u)$ are the differences of the two lists before multiplication by $\bar x$. Use the disk integral of $(c-x)^{-1}$, equal to $-\bar x$ on disks centered at zero containing $x$. The product is absolutely integrable even at $j=0$, because of the extra denominator.

On $G\le B/D$ for large fixed $B$, use (1) and boundedness of $|c|$ and $|P_m|$. Next,
$$
              \int_{B/D<G\le 5m/D}|H|\,dm\lesssim_* L^{-1/1000}.   \tag{27}
$$
In fact $H=c h_c(P_j)/F_m$ by the chain rule, and $F_m$ is bounded away from zero. The shells $E_s=\{2^{-s-1}<G\le2^{-s}\}$ involved have $s=m-O(\log(m+2))$. For $s\ge j$ use $|h_c(P_j)|\le C |D_{j,s}|/2^{s-j}$ there and [ShortWindow (1)](ShortWindow.md). For $s<j$ use boundedness of $h_c(P_j)$, since $g_c(P_j)>1$ and $g_c(0)$ is small. In that case $L$ is only polynomial.

Outside $|P_m-u|<D/4$ the factor $u/(P_m-u)$ has modulus at most four. The preimage of $|w-u|\le D/2$ lies in the region of (27), by the escape comparison. On this target disk write $x_\nu(w)$ for the holomorphic inverse branches. The function
$$
                   \sum_\nu |H(x_\nu(w)) x_\nu'(w)^2|
$$
is subharmonic and its integral on the disk is bounded by (27). Its supremum on the half disk is thus bounded by that same estimate times $C D^{-2}$. Since the integral of $|u/(w-u)|$ on the half disk is $O(D^2)$, (27) controls the contribution with the extra pole as well.

On $G>5m/D$ with $|c|\le8$, $|H|\le C L$ by the same shell bound with the clipped product when $s\ge j$, and boundedness at large height otherwise. Also $|u/(P_m-u)|\le C D e^{-5m}$. For $|c|\ge8$ use $|H|\le C$ by the product formula or the large-height expansion and $|P_m|\ge2(|c|/2)^D$ as in [TerminalWindow §2](TerminalWindow.md). This completes the proof of the coefficient bound.

At $z=1$ the sum of the $H$ factors in (26) is identically one. In the outer region $G>5m/D$ the integral tends to zero as just shown. On $0<G\le 5m/D$, the same submean argument with $H=1$ bounds the absolute integral by a constant times the area of this shrinking region, which tends to zero. On $M$, $-u/(P_m-u)$ tends uniformly to one. This proves the convergence in (25), uniformly in the argument of $u$.

### A fixed number of samples below two

In particular, for each $b>0$ some **fixed** positive integer $p$ gives
$$
 \begin{aligned}
   Y_m(1;u)&=\sum_{\nu=1}^p (-1)^{\nu-1}\binom p\nu
         (1+\nu/m)^m\big(C_m(t_\nu;u)-C_m(t_\nu;0)\big)
            + O_b((m+2)^{-b}),\\
   t_\nu&=\frac{2m}{m+\nu}<2 .                                      \tag{28}
 \end{aligned}
$$
Indeed (25) bounds $Y_m$ by $O((m+2)^C)$ on a fixed disk of radius greater than one centered at zero, reducing $\eta$ for this purpose. The $p$-th difference with step $1/m$ is $O_p((m+2)^{C-p})$ by Cauchy's estimate on a fixed neighborhood of one. Take $p>C+b$. The total absolute weight is bounded independently of $m$ for fixed $p$. For $u=D$ every sample in (28) is algebraic.

The estimate in (28) concerns interpolation alone. It gives no such rate for $Y_m(1;u)-a$, and it still uses root lists of increasing size. The two-list difference in (28) is distinct from the sharp Laurent cutoff comparison in [TerminalWindow §5](TerminalWindow.md). For the latter the polynomial estimate for the Laurent side does not follow from (1). In (24) neither convergence of $I_k$ to $a$ nor a finite evaluation of $a$ has been proved.
