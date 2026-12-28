# Where do double and empty pairs change the answer?

Informal proof, December 28. With the orbit roots of [Disk](Disk.md)
write $l(S)$ for the number of conjugate pairs taken twice.
It equals the number of empty pairs. Give every subset of size
$D$ weight
$$
                   t^{2l(S)}\Delta(S)\Delta(S^c),\qquad 0\le t\le1 .
$$
Use the alternating order in [Spin](Spin.md) and write $V_{D,t}$
for the mixed covariance of the sum of selected roots and its
conjugate, normalized by the weight sum. Equivalently this
is $V_D(Dt^2)$ in [Gates](Gates.md). Recall
$$
     D=2^m,\quad R=1+1/\lceil m^{1/100}\rceil,\quad
         s=\log R,\quad Q=P_m,\quad h=R^D.
$$
The nodes are all roots of $Q^2+h^2$. Put
$\lambda_D=Dt^2/(1-t^2)$ with value $\infty$ at $t=1$.
Let $\mathcal V_\lambda(R)$ denote the positive mesh limit
of [Activity](Activity.md), including its infinite-activity
value by continuity. The main estimate is
$$
 \boxed{\displaystyle
   \sup_{0\le t\le1}|V_{D,t}-\mathcal V_{\lambda_D}(R)|
                         \le D^{-1+o(1)} .}                          \tag{1}
$$
In particular the denominators are nonzero for all large $D$.
By [Loops](Loops.md), for every fixed finite $L$,
$$
       \lim_{m\to\infty}\sup_{0\le Dt^2\le L}
              \left|V_{D,t}-\frac7{16}\right|=0.                     \tag{2}
$$
In the other direction, for every fixed $0<\delta<19/20$
we have
$$
       V_{D,t}\longrightarrow a=|M|/\pi
       \quad\text{uniformly for}\quad
           Dt^2\ge \exp((\log D)^{1/20+\delta}).                    \tag{2a}
$$
Thus every bounded range of $Dt^2$ loses the full increment
$a-7/16>0$ and the range in (2a) recovers it.
We do not yet determine this increment independently.

## 1. Circle with two sources

Use the circular comparison in Gates §1 with the extra factor
$t^{2l(S)}$. The weights on this circle are positive for $t>0$.
Use the charges $d_j,\epsilon_j$ of Gates, with normalized
cosine and sine variables $X_k,Y_k$ there. Let $u,v$ be
even and odd analytic functions respectively, with the
constant of $u$ taken zero. Write $Z_{D,t}(u,v)$ for the
normalized generating function with exponent
$\sum_j(d_j u(\theta_j)+\epsilon_j v(\theta_j))$.

With $A,B$ the matrices of Disk (1), $\Sigma_{jj}=(-1)^j$
and $C_v,S_v$ the diagonal $\cosh v,\sinh v$, the exact
formula is
$$
 Z_{D,t}(u,v)=
   \frac{\operatorname{Pf}(C_v A C_v+S_v B S_v+
                           t^2\Sigma \widetilde B(u)\Sigma)}
             {\operatorname{Pf}(A+t^2\Sigma B\Sigma)},\qquad
 \widetilde B(u)_{ij}=B_{ij}\cosh(u(\theta_i)-u(\theta_j)).
                                                                    \tag{3}
$$
Indeed expand over the occupied sites $d_j\ne0$ as in
Activity §4. Each occupied edge has the new multiplier
$t^2$, and each complementary Pfaffian uses the split
sign source from Disk (1).

Divide both matrices by $D$ and work in orthonormal even
cosine coordinates. Denote them by $M,L_t$, respectively.
By the actions in Gates §2, $L_t$ is skew tridiagonal
with subdiagonal
$$
  l_j=\left(1-(1-t^2)(j+1/2)/D\right)/2,\quad 0\le j\le D-2,
$$
multiplying $l_0$ by $\sqrt2$.
In particular on the circle at $t=1$ the probability
generating function of $l(S)$ is a product of Bernoulli
factors with success probabilities $(j+1/2)/D$ over
the even $j$. This follows by taking the ratio of the
denominator of (3) to its value at $t=1$.

For example, on the unit circle the mixed covariance at the
same $t$, with $D\ge4$ even, is exactly
$$
           \frac{D}{2D-1+t^2}+
           \frac{Dt^2}{3+(2D-3)t^2}.
$$
Indeed take second derivatives in the two sources
$v=z\sin\theta$ and $u=z\cos\theta$ separately at $z=0$.
Both matrix first derivatives vanish. In the first case the
second derivative in node coordinates is
$(x_i-x_j)(1+x_i x_j)/D$, so the only nonzero subdiagonals
in cosine coordinates are $1/(2\sqrt2),1/4$ at indices
$0,1$, by $x^2=(1+\cos 2\theta)/2$. In the second case the
entries are $-t^2\sigma_i\sigma_j s_i s_j (x_i-x_j)/D$,
so the only change is $t^2/4$ at index $D-2$, since
$\sigma_i s_i=\cos((D-1)\theta_i)$ and
$\sigma_i s_i x_i=\cos((D-2)\theta_i)/2$.
The two variances follow by dividing each even-index change
by its unperturbed link, using the unique matching of a
tridiagonal. This gives the displayed sum. In the notation
of Gates, where the independent variable is $Dt^2$, the
derivative at zero is $1/3-1/(2D-1)^2$.

## 2. Finite sections at the two ends

From now on let $A_*$ be an upper bound for the moduli of
both sources on the strip $|\Im\theta|\le s/32$.
We allow complex sources. In the notation of Disk §§3–4 and
Activity §3 write
$$
 \mathcal H_v=P_e e^v L e^{-v}|_e-L|_e,\qquad
 H(u)=\tfrac12(e^u L_o e^{-u}+e^{-u}L_o e^u)-L_o.
$$
For $A_*\le s^{-2}\sqrt D$ let $b$ be the least even integer
above $C_1(A_*+\log D)/s$ for a sufficiently large absolute
$C_1$. Use $P_b$ to embed the first $b$ even modes and $Q_b$
to embed the first $b$ sine modes in reversed order by $\Sigma$
at the other end. Put $I_b=[P_b,tQ_b]$. Then
$$
       M=L_t+I_b\Delta I_b^t+E_D,\qquad
       \Delta=\operatorname{diag}((\mathcal H_v)_b,-H(u)_b),
       \qquad\|E_D\|\le D^{-30}.                                   \tag{4}
$$
For the first term this is the localization argument of
Disk §7. For the second use $B/D=-L_{D,o}$ in the sine
basis by Disk §2. The factor $\cosh(u_i-u_j)$ averages the
two conjugations by $e^u$ and $e^{-u}$. Thus exactly the
same affine cancellation away from the zero jump holds.
Fourier truncation at $\lfloor b/10\rfloor$ costs at most
$D^C s^{-C}e^{C A_*-csb}$ as there. The error is skew by
construction.

The bidiagonal argument of Disk §7 gives
$$
          \|L_t^{-1}\|\le C D^2,\qquad
                  |(I_b^t L_t^{-1}I_b)_{ij}|\le C.                \tag{5}
$$
Here are details for the second bound. Remove the factor
$\sqrt2$ at zero in the notation $a_j$ for the subdiagonals.
An inverse entry has modulus at most
$$
         \frac1{a_{2j}}\prod_{k=i}^{j-1}
                           \frac{a_{2k+1}}{a_{2k}}
           \le \frac C{\sqrt{a_{2i}a_{2j}}},\qquad i\le j .
$$
In fact with step $d=(1-t^2)/(2D)$ the square of each
intermediate odd term is $a_{2k}a_{2k+2}+d^2$. The sum of
$d^2/(a_{2k}a_{2k+2})$ telescopes and stays bounded since
the last term of the sequence is $\gtrsim t^2+D^{-1}$.
At the first end $a_j$ stays bounded below, and at the
second end each embedding supplies the factor $t$.
This proves (5).

## 3. Uniform generating function comparison

Let $M_\lambda(u)$ be the limiting cosine generating function
of the unmodified positive mesh in Activity §3, including
$\lambda=\infty$. This corresponds to the limiting random
variables $X$ for (3) of Activity. Take $Y$ in the limit
independent of $X$ with independent real Gaussian coordinates
of variance $1/2$. In this comparison use $A=A_*$ for the
strip bound, with the circle matrix $A$ of §1 no longer in use.
Write
$$
 S(v)=\tfrac14\sum k v_k^2,\quad S_{\rm re}=S(\Re u)+S(\Re v),
 \qquad Z_\lambda^*(u,v)=M_\lambda(u)e^{S(v)}
$$
using the same sum on cosine coefficients for $u$. We will prove
$$
\begin{aligned}
 |Z_{D,t}(u,v)-Z_{\lambda_D}^*(u,v)|
   &\le D^{-1+o(1)}e^{S_{\rm re}}
                && (A\le(\log D)^{3/4}),\\
 \max(|Z_{D,t}(u,v)|,|Z_\lambda^*(u,v)|)
   &\le\exp(S_{\rm re}+\delta s^2 A^2+C_\delta s^{-10})
                &&(\delta>0)
\end{aligned}                                                        \tag{6}
$$
for every $t\in[0,1]$, with the second line valid at every real $\lambda\ge0$ including $\infty$ independently of $t$. The estimates are absolute, which avoids any zero restrictions on the generating functions.

For complex sources the existence of the limiting function as
an expectation follows also by bounding the real part with
Activity (12), then by Fourier cutoff on a smaller strip.

### Complex singular-value bound

Use $\mathcal A_h,J,\mathcal J$ of Activity §3, now with either
even $h=u$ or odd $h=v$. The average defining $\mathcal A_h$
still uses conjugation by the two multipliers $e^{\pm h}$,
without complex conjugation. On either of its two blocks
between opposite parities we claim
$$
          \mathcal J\le 2S(\Re h)+C s^{-2}(1+A).                    \tag{7}
$$
To see this, put $a=\Re h$ on the circle and $g$ its positive
analytic part. Apply the projection conjugation in Activity §3
to $e^a J e^{-a}$ before its constant mode correction. It gives
a unitary equivalent
$\left(\begin{smallmatrix}I&2B\\0&-I\end{smallmatrix}\right)$
with $\det(I+BB^\dagger)=\exp(4S(a))$. For each singular value
$z$ of $B$ the contribution to $\mathcal J$ is
$\operatorname{arsinh}z$, as follows from the two-dimensional
block. Use
$$
        0\le\operatorname{arsinh}z-\tfrac12\log(1+z^2)
                       \le\min(z,\log2).
$$
On half the strip $|g|\le CA/s$. The block
$B=P e^{2g}P e^{-2g}(I-P)$ for $P$ the nonnegative projection
has singular values bounded by $C s^{-C}e^{CA/s-csj}$ in
decreasing index $j$, by truncating the negative-to-positive
block of $e^{-2g}$. Thus the sum of the excess terms is at
most $C(1+A)/s^2$ by splitting at a sufficiently large
multiple of $(1+A)/s^2$. The constant correction costs
$O(1+A)$ by rank one. The same proof works for $-a$.

The two conjugations defining $\mathcal A_h$ are unitarily
equivalent to those for $a,-a$, respectively. Their average is
a compression of the direct sum, so the full $\mathcal J$ is
at most $4 S(a)+C(1+A)/s^2$. The bilateral Fourier transpose
of $\mathcal A_h$ is itself since transposition reverses $h$
and the two conjugations are averaged. Reflection anticommutes
with it, so the opposite-parity blocks have equal singular
values by using the real sum and difference basis. This gives
(7).

### Summing the Pfaffian expansions

Set $d=i\sin\theta$, $x=\cos\theta$. We have
$$
 \mathcal H_v=d(\mathcal A_v-J)|_e+R_v,\quad
 R_v p=x\left(\cosh v\,[\cosh(v)p]_0-[p]_0\right),\qquad
 H(u)=d(\mathcal A_u-J)|_{\rm odd}.
$$
Indeed $L=x\Pi_0+d J$ and the even compression averages the
two conjugations. The correction $R_v$ has rank at most two
and norm $O(e^{2A})$. Each perturbation is thus $N-N_0$ with
$\|N_0\|\le1$ and $\mathcal J(N)$ bounded by the right side of
(7) on increasing the constant, by singular-value interlacing.
Its entries have bounds
$$
                    C s^{-C}\exp(CA-cs(i+j)).                       \tag{8}
$$
For $e^{\pm h}$ use Fourier bounds $e^{A-s|n|/32}$.
In $e^h[J,e^{-h}]$ the commutator requires indices with
opposite signs or a zero index. Summing the geometric bounds
gives (8). The correction has the same estimate directly.

Consider the expansion of Activity (5) with either corner or their direct sum (allowing either sign), and an arbitrary skew matrix in the inverse position with uniformly bounded entries. For sets $I$ of size $k\ge1$, label sum $W$, largest label $L_*$ and bounded label multiplicity, the corresponding term has bounds
$$
\begin{aligned}
 &\exp\big(Ck(B+\log(k+2))-c s W\big),\\
 &\exp\big(S_{\rm re}+C s^{-2}(1+A)+Ck\log(k+2)-c s L_*\big),
   \qquad B=1+A+\log(2/s).
\end{aligned}                                                        \tag{9}
$$
These follow as in the summation in Activity §3, using (8) for one row of the determinant before taking the square root in the second estimate. If two inverse-position matrices differ entrywise by at most $\eta\le1$, the difference of the terms has the same bounds times $\eta$ after enlarging the constants. This follows by differencing one factor at a time in the Pfaffian of the bounded matrix.

The absolute tail with $L_*\ge n$ is bounded by
$$
 \exp\left(S_{\rm re}+C s^{-2}B\log(2B/s)-c' s n\right).           \tag{10}
$$
Indeed for $W>K k(B+\log(k+2))/s$ use half the resulting decay in the first line of (9) for the tail, and sum the rest at cost $\exp(C/s)$ by the product over labels. Otherwise $W\gtrsim k^2-O(k)$ gives $k\le C B/s$, since $ks\le C(B+\log(2+ks))$. Then $W\le C(B/s)^2$. Counting all sets of these sizes costs at most $\exp(C(B/s)\log(2B/s))$, so use the second line. The bound without a tail follows at $n=0$, and the difference version retains the factor $\eta$. In particular for $A\le(\log D)^{3/4}$ the cost beyond $S_{\rm re}$ is $o(\log D)$. For all $A$ it is at most $\delta s^2 A^2+C_\delta s^{-10}$, using $\log(2B/s)\le C(B/s)^{1/4}$ and Young's inequality.

### Comparison

For $A\le s^{-2}\sqrt D$ use (4). Divide the Pfaffian first
by that of $L_t+E_D$. The ratio has the expansion of
Activity (10) with $\Delta$ as perturbation and
$I_b^t(L_t+E_D)^{-1} I_b$ in the inverse position.
By (5) its entries are uniformly bounded and differ by
$O(D^{-26})$ from those obtained using $L_t$. The prefactor
$\operatorname{Pf}(L_t+E_D)/\operatorname{Pf} L_t$ equals
$1+O(D^{-27})$ by the determinant bound and continuity
along the segment. This proves the second line of (6) in this
range by (10). For larger sources use positivity on the circle,
drop the factor $t^{2l(S)}$ from the upper bound and apply
the large-field comparison of Disk §7 to the real source
$\Re(u+v)$. The normalizing mass is at least that of the
all-split event. The centering $\sum_j\Re u(\theta_j)$
is $O(DAe^{-csD})$ by cosine quadrature. The Gram estimate
there applies with $g_k=((\Re u_k)-i(\Re v_k))/2$.
The additional cost in the logarithm is thus at most
$C D+C s^{-3} A^2/D+C DA e^{-csD}$ as required.

For $A\le(\log D)^{3/4}$, dropping $E_D$ costs at most
$D^{-26+o(1)} e^{S_{\rm re}}$ by (10). Now the two end
Pfaffians factor exactly. The unperturbed middle is tridiagonal
and each cut has an even number of indices on either side,
so a perfect matching cannot use the single crossing edge.
At the first end the inverse of the leading block differs from
that for $L|_e$ by $O(b^3/D)$ by the $O(b)$ inverse norms and
the $O(b/D)$ change in couplings. At the reversed end the
unperturbed block divided by $-t^2$ is exactly
$L_{\lambda_D,b}$ of Activity §2 when $t>0$. Its inverse has
entries bounded by two by Activity §3. At $t=0$ this end
contributes one to the ratio.

By (10) the inverse replacement costs
$D^{-1+o(1)}e^{S_{\rm re}}$. The two limiting series tails
with $n=b$ can be made to cost at most $D^{-20}e^{S_{\rm re}}$
together by increasing $C_1$. The infinite series are precisely
$e^{S(v)}$ by Disk §§3–5 and $M_{\lambda_D}(u)$ by Activity
§3. First check the polynomial Taylor coefficients, then use
local uniform convergence from (10) and approximation of analytic
sources on a smaller strip. This proves the first estimate in
(6). The limiting product itself obeys the second one by (10),
since the inverse entries are uniformly bounded in the limit too.

## 4. Uniform absolute Gaussian estimates

For either probability law on $(X,Y)$, the disk law at finite $D,t$ or the limiting product law at any $\lambda$, let
$$
        W_s^2=\sum_{n\ge1}e^{-sn/2}(X_n^2+Y_n^2).
$$
For some absolute $c>0$ the estimate (6) gives
$$
                \mathbb E e^{(1+cs)W_s^2}\le e^{C s^{-10}}.         \tag{11}
$$
Indeed integrate over independent real standard Gaussians $G_n,H_n$ using coefficients
$$
 u_n=\sqrt{2(1+cs)/n}\,e^{-sn/4}G_n,\qquad
 v_n=\sqrt{2(1+cs)/n}\,e^{-sn/4}H_n .
$$
For $Q_*=\sum e^{-sn/4}(G_n^2+H_n^2)$ one has $A\le C s^{-1/2}\sqrt{Q_*}$ by Cauchy–Schwarz on the indicated strip and
$S_{\rm re}\le\tfrac12(1+cs)e^{-s/4}Q_*$. With $c$ and then $\delta$ small the quadratic exponent is at most $(1/2-c's)Q_*$. Its Gaussian expectation is bounded by $\exp(C/s^2)$ by the norm at most one and trace $O(1/s)$ of the coefficient matrix of $Q_*$. First truncate and then use monotone convergence. This proves (11).

Use $C$ for the true Grunsky matrix at $R$ or the orbit-polynomial one at that radius. Both have the sandwich $C=\Lambda C_0\Lambda$, $\Lambda_{nn}=e^{-sn/2}$, $\|C_0\|\le1$ for large $D$. Their leading sections through $K=\lceil40\log D/s\rceil$ agree exactly by Laurent stabilization, since a Grunsky entry of indices $i,j$ uses only Laurent coefficients through $i+j-1$. Indeed $P_{m+1}^{1/(2D)}-P_m^{1/D}=O(c^{2-2D})$ at infinity by the recurrence. The same order holds on reverting these series, whose limit is the exterior map and its inverse by the escape-rate formula. Put $p'=R(I+C)e_1,\ q'=R(I-C)e_1$, and for sources $a,b$ in a fixed bounded complex bidisk use the integrand
$$
 \exp\left((Y+i X)^t C(Y+i X)
                    +(a+b)(p')^t X+i(a-b)(q')^t Y\right).            \tag{12}
$$
By Gates (6), the finite integrand before normalization is
exactly (12), with $a,b$ marking $L,\bar L$. For the limiting
product law integrate the independent Gaussian $Y$ as in Gates
§3. Its unmarked marginal on $X$ is tilted by
$\exp(-X^t C(I-C)^{-1}X)$ and its mixed derivative after
normalization gives
$
 \tfrac12(R^2-1/8)+ R^2 \mathbb E_{\rm tilted}
                  X_1\big((I+2C)e_1\big)^t X ,
$
exactly $\mathcal V_\lambda(R)$ by Activity §5.
The following bounds justify the Gaussian step also with
infinitely many indices.

Both exponents, full and cut to $K$, have real part bounded by $W_s^2+C(1+W_s)$. Their difference is $O(D^{-10}(W_s+W_s^2))$ by $\|\Lambda X_{>K}\|+\|\Lambda Y_{>K}\|\le 2 e^{-sK/4} W_s$. Thus the absolute error after taking expectations in either law is $D^{-10+o(1)}$ by (11). The same bound gives total absolute expectations $D^{o(1)}$.

### Comparing the two integrals

On the common finite section use a standard real Gaussian vector $g$ of length $K$, and set
$$
 z=\big((C_0)_+^{1/2}+i(C_0)_-^{1/2}\big)g,\qquad
 \beta=\sqrt2\,\Lambda z,\qquad Q_*=\sum_{n\le K}e^{-sn/2}|z_n|^2.
$$
Here $\mathbb E\beta\beta^t=2C$. To integrate (12) first use the generating functions in (6) with
$$
 u_n=\big(i\beta_n+(a+b)p'_n\big)/\sqrt n,\qquad
 v_n=\big(\beta_n+i(a-b)q'_n\big)/\sqrt n
$$
up to $K$, and zero later. The interchange of expectations is absolutely justified. For fixed real $X,Y$, Gaussian averaging the absolute linear exponential costs at most $\exp(W_s^2+C(1+W_s))$. In detail the real random linear exponent is
$\sqrt2(g^t(C_0)_+^{1/2}\Lambda Y-g^t(C_0)_-^{1/2}\Lambda X)$. Its variance uses orthogonal spectral ranges and is at most $2(\|\Lambda Y\|^2+\|\Lambda X\|^2)$. Use (11).

Again $Q_*$ has norm at most one and trace $O(1/s)$ as a real Gaussian quadratic form. The sources obey
$$
 A\le C s^{-1/2}(1+\sqrt{Q_*}),\qquad
 S_{\rm re}\le \tfrac12 e^{-s/2}Q_*+C(1+\sqrt{Q_*}).
$$
Indeed the random part of $S_{\rm re}$ uses
$(\Re(i\beta_n))^2+(\Re\beta_n)^2=|\beta_n|^2$ exactly. The two estimates follow by the sandwich bounds for $p',q'$ and Cauchy–Schwarz. The second line of (6) therefore gives an upper bound
$\exp((1/2-c_0s)Q_*+C s^{-10})$ on both integrands for some $c_0>0$. For $A>(\log D)^{3/4}$ one has $Q_*\ge c_1 s(\log D)^{3/2}$, so this part of either integral is at most
$$
                 \exp(C s^{-10}-c_2 s^2(\log D)^{3/2})
$$
by saving half of the Gaussian margin. This is smaller than every inverse power of $D$. On the smaller range the first line of (6) bounds the integrated difference by $D^{-1+o(1)}$. Thus the two unnormalized expectations of (12) differ by $D^{-1+o(1)}$ uniformly on the indicated bidisk.

At $a=b=0$ the limiting-law denominator is
$\det(I-C)^{-1/2}\mathbb E_\lambda e^{-X^t C(I-C)^{-1}X}$.
The determinant factor is at least $e^{-C'/s}$ by the trace norm bound from the sandwich. The second factor is at least $\exp(-C' s^{-11})$ by Jensen, (11), and $|X^t C(I-C)^{-1}X|\le C's^{-1}W_s^2$. The denominator is therefore at least $D^{-o(1)}$ uniformly in $\lambda$. It follows that division by the respective values at zero preserves the absolute error $D^{-1+o(1)}$. Cauchy differentiation at the origin in $a,b$ now proves (1), using the exact complement centering.

Finally put $Dt^2\le L$ with $L$ fixed. For all large $D$,
$\lambda_D\le 2L$. Apply the second limit of Activity (2)
uniformly in this range to obtain (2) here.


## 5. Recovery at growing activities

In an even leading section, write $l_k=(1+(k+1/2)/\lambda)/2$ for the limiting sine links. For the nonzero inverse entry between $2i+1$ and $2j+2$, $0\le i\le j$, the magnitude is
$$
 l_{2j+1}^{-1}\prod_{r=i}^{j-1}(l_{2r+2}/l_{2r+1}).
$$
This lies between $1/l_{2j+1}$ and $1/l_{2i+1}$, by monotonicity and telescoping. Its sign is independent of $\lambda>0$. The entries at infinity have magnitude two on the same support. On indices of maximum label $L_*$ the difference is therefore at most $C(1+L_*)/(1+\lambda)$, also by continuity at zero. Using the difference bound in (9) and spending half the label decay on $1+L_*$ gives
$$
 |Z^*_\lambda(u,v)-Z^*_\infty(u,v)|
 \le \frac{C}{s(1+\lambda)}
   \exp\big(S_{\rm re}+\delta s^2 A^2+C_\delta s^{-10}\big).
$$
There is no source cutoff here. Use (12) on any common finite section and the same Gaussian linearization. The integrated absolute difference is at most $e^{Cs^{-10}}/(1+\lambda)$ on the fixed marking bidisk, uniformly in the section. Then remove the section by (11). The limiting unmarked integral at infinity is exactly one, by (12) and the Gaussian integration in §4 and $I+C(I-C)^{-1}=(I-C)^{-1}$. For $\lambda\ge 2e^{Cs^{-10}}$ the finite-activity denominator is thus at least $1/2$ after increasing the constant. The marked integral at infinity stays bounded on the bidisk by the same Gaussian calculation and $\|C\|\le1$. Cauchy differentiation after division gives
$$
 |\mathcal V_\lambda(R)-\mathcal V_\infty(R)|
       \le \frac{e^{C' s^{-10}}}{1+\lambda}
       \qquad(\lambda\ge 2 e^{C s^{-10}}).
$$
In particular (1) implies the actual area limit whenever $Dt^2\ge\exp((\log D)^{1/10+\delta})$ for any fixed $\delta>0$ in the nonvacuous range. The mere divergence of $Dt^2$ is not established as sufficient.

### Improving the power

Keeping the logarithm instead of the Young bound improves the preceding threshold. Put $J=\log(2/s)$,
$$
 E_s(A)=C s^{-2}(1+A+J)\log\big(2(1+A+J)/s\big).
$$
One may replace $\delta s^2 A^2+C_\delta s^{-10}$ in the last continuum generating-function difference by $E_s(A)$, directly by (10). The same integrable envelope works for both individual continuum generating functions. In both Gaussian linearizations Cauchy–Schwarz gives
$$
 A\le C \sqrt{J}(1+\sqrt{Q_*}),
$$
since the leftover squared coefficient sum is $O(\sum_{k\ge1}e^{-csk}/k)=O(J)$. For every fixed $\eta>0$,
$$
 E_s(A)\le \eta s Q_*+C_\eta s^{-5}J^3.
$$
Indeed write $r=s^3\sqrt{Q_*}/J^{3/2}$. Then $1+A+J\le C s^{-3}J^2(1+r)$, and $(1+r)(1+\log(1+r))\le C_\eta+\eta r^2$ with adjusted constants. The first term on the right of the displayed bound can be absorbed into the Gaussian margin. Thus both occurrences of $s^{-10}$ in the end comparison can be replaced by $s^{-5}\log^3(2/s)$, giving the orbit area limit already for
$$
       Dt^2\ge\exp\big((\log D)^{1/20+\delta}\big)
$$
with any fixed $\delta>0$ in the nonvacuous range.

Here $s^{-5}\log^3(2/s)=O((\log D)^{1/20}(\log\log D)^3)$ and $\lambda_D\ge Dt^2$. This proves (2a), leaving the intervening window open.

[Finite algebra checks](check_transition.py) enumerate the circle
for each power of the weight, the positive mesh Pfaffian and
the matching deletion estimates on test sets. These calculations
and all four arguments here are informal. The difference between
the two limits of Activity (2) remains unevaluated.
