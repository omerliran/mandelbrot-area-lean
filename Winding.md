# A dyadic recursion for the response of a Gaussian determinant

Informal proof, 28 December 2026, following [Sieve Finch #2009](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:84d6a3093278081d5f3e47b0026e1daba64e9d74f8660d53b51e705702e02ca5) and [Reflect](Reflect.md). The determinant of size $2^m$ is computed using $m$ updates on matrices of size at most $k+1$. For the response $k=m^3$ suffices. With a larger polynomial $k$ even the proportion of eigenvalues near one at a **single** endpoint determines the area. No bound on bit complexity is implied.
The open question here is whether the recursion permits evaluation of the
macroscopic response as a **finite expression**. It is important that we differentiate
at the correct scale.

## 1. Exterior derivative

Write $P_0=c$, $P_{i+1}=P_i^2+c$, $D=2^m$, and let $\Psi$ be the inverse
parameter uniformization. Fix $r=\exp u>1$,
$F=P_m-r^D$ and $B_j=\prod_{i:\text{bit }i\text{ of }j=1} P_i$.
Multiplication by $c$ on the basis $r^{-j} B_j$ of $\mathbb C[c]/(F)$ is

$$
 Y e_j=r e_{(j+1)\bmod D}
 -\sum_{h=1,\;2^h\mid j+1}^m r^{2-2^h} e_{j+2-2^h}.
$$

The inverse is

$$
 L e_j=\sum_{h=0,\;2^h\mid j}^m r^{-2^h} e_{(j-2^h)\bmod D}.
$$

Indeed the first is just binary carrying. In solving for the inverse all corrections
to the shift land on odd sites, whose preimages under the shift are even and
have no corrections. In particular $|\det Y|=r^D$.

Take $w_j=(k/16)^j/j!$ for $0\le j\le k$. Define

$$
 p_{m,k}(u)=\frac{1}{kD}\log\det\sum_{j=0}^k w_jY^j(Y^*)^j .
$$

We have, for $u\downarrow0$, $m\to\infty$, $Du\to\infty$,

$$
 p_{m,k}(u)=\frac1{16D}\sum_{b:F(b)=0}|b|^2
 +O\left(\frac{\log(2/u)}{k}\right).
$$

Here are details. The exterior asymptotic
$P_m(\Psi(w))=w^D+O(1)$ holds uniformly on $|w|>1$, by the
maximum principle. Indeed the difference is regular at infinity by
the Faber identity (also used in [Reflect](Reflect.md)), and has boundary
limsup at most three in modulus since every limit point of $\Psi$ there
belongs to $M$, where all the $P_m$ have modulus at most two.
The error derivative with respect to $\log w$ is $O(1/u)$ at $|w|=r$ by Cauchy.
Rouché in the log-coordinate gives one simple root within
$O(1/(Dr^D))$ of each grid point there, and the derivative of $P_m\circ\Psi$ in this
coordinate has modulus at least $Dr^D/2$ at these roots. Using
$|w\Psi'(w)|\ll 1/u$ there, we get
$|\operatorname{disc}F|^{1/D}\gg u Dr^D$.
Let $V_{bj}=r^{-j} B_j(b)$, $G=VV^*$. Thus $(\det G)^{1/D}\gg uD$.
Also $G_{bb}=\prod_{i<m}(1+r^{-2^{i+1}} |P_i(b)|^2)\le D(2/u)^C$
by the same exterior asymptotic at each level. For the large levels the
relative excess over 2 is $O(e^{-2^i u}+2^i/(Dr^D))$.
Conjugating the positive sum by $V,V^*$ gives the entrywise product of $G$
and the Gram matrix of rows $(\sqrt{w_j} b^j)_j$. Its determinant lies
between $\det G$ times the product of squared row norms, and
$\prod_b G_{bb}$ times that product. This follows by Gram–Schmidt on the tensor
rows, using the distance to the full preceding first-factor span tensored with
the entire second space as lower bound. Finally $|b|<3$, so the log squared
norm is $k|b|^2/16+O(1)$ by the Poisson tail bound.

For instance set $u=1/m,\ k=m^3$. The grid error in replacing the root mean by
$E(u)=\int_0^{2\pi}|\Psi(e^{u+i\theta})|^2\,d\theta/(2\pi)$ is $O(1/(Du))=o(u)$.
By the area theorem $E'(0+)=2a$, $a=|M|/\pi$. Hence

$$
 8\,\frac{p_{m,k}(2u)-p_{m,k}(u)}{u}\longrightarrow a.
$$

## 2. Exact recursive elimination

Factor $Y^k$ and its adjoint. Then

$$
 kD(p-2u)-D\log w_k=\log\det \sum_{i=0}^k (w_{k-i}/w_k)L^i(L^*)^i.
$$

Take $\sigma_t=\sqrt{w_{t-1}/w_t}=4\sqrt{t/k}$.
The last positive sum is the covariance of $X_k$ for
$X_0=\xi_0,\ X_t=\sigma_t L X_{t-1}+\xi_t$ with fresh standard complex
Gaussian $D$-vectors $\xi_t$. The reciprocal of its determinant is the
density at $X_k=0$ relative to normalized area $dA/\pi$ in each component.
Regroup the remaining variables by site,
$x_i=(X_{0,i},\ldots,X_{k-1,i})^\mathrm{t}$. Define the $k$-square subdiagonal
$B_{t,t-1}=\sigma_t$ for $1\le t<k$, and $e=\sigma_k e_{k-1}^*$ a row.
The contribution of each site to the integrand is

$$
 \exp(-\|x_i-B y_i\|^2-|e y_i|^2),\qquad
 y_i=\sum_{h=0,\;2^h\mid i}^m r^{-2^h} x_{(i+2^h)\bmod D}.
$$

Split at zero, so the top edge now goes from $0$ to $D$.
Consider all edges contained in an aligned dyadic interval of length
$d=2^n$, with left endpoint $\ell$ and right endpoint $j$.
Use **only** site factors at internal sites, and integrate the internal variables.
For fixed $x_j$ the mass has form $c_n \exp(-x_j^* S_n x_j)$.
The conditional output $y_\ell$ (edges inside the interval only) has mean
$H_n x_j$ and covariance $C_n$. At $n=0$ we have
$H_0=r^{-1}I$, $S_0=C_0=0$, $c_0=1$.

For two children use unsubscripted letters for the old quantities.
Put

$$
 A=(I+S)^{-1},\quad W=AB,\quad K=e^* e+B^*(I-A)B,
 \quad U=(I+CK)^{-1}.
$$

Then

$$
\begin{aligned}
 H'&=r^{-2d} I+H W U H,\\
 C'&=C+H(A+W U C W^*)H^*,\\
 S'&=S+H^* K U H,\\
 c'&=c^2/\left(\det(I+S)\det(I+CK)\right).
\end{aligned}
$$

In fact, for midpoint $i$, the left mass times the midpoint factor
first gives a conditional law of $x_i$ of mean $W y_i$, covariance $A$,
and a multiplier $\exp(-y_i^* K y_i)/\det(I+S)$ apart from the constant $c$.
Reweighting the right output by that exponential gives mean $U H x_j$,
covariance $U C$, cost $H^* K U H$ in addition to $S$, and normalizer
$1/\det(I+CK)$. Now the left output plus the new edge is $H x_i+r^{-2d}x_j$
plus independent noise of covariance $C$. These formulas apply also to
singular covariances by continuity.

Close at $x=x_0=x_D$, inserting the last factor at $0$.
For $V=[B;e]$ and $J=[I;0]$ stacked vertically and $Q=I+V C_m V^*$, the answer is

$$
 kD(p-2u)-D\log w_k=
 -\log c_m+\log\det Q+
 \log\det\left(S_m+(J-VH_m)^*Q^{-1}(J-VH_m)\right).
$$

This follows by taking the expected site factor at fixed $x$, then integrating $x$.
Thus no operation uses a matrix larger than $(k+1)\times(k+1)$.
We also have $V^*V=BB^*+(16/k)I$, a possible source of cancellations.

## 3. A positive polynomial and a sharply located index

Allow $z=r e^{i\theta}$ instead of $r$ in $Y$, i.e. substitute $z$ in
the binary formula including the wrap (and take ordinary Hermitian adjoints).
Call the resulting determinant $Z(z)$. The estimates in §1 are unchanged,
since we now work modulo $P_m-z^D$ in the basis $z^{-j} B_j$.
Cauchy–Binet and angular orthogonality give an exact finite Laurent polynomial

$$
 \int Z(r e^{i\theta})\frac{d\theta}{2\pi}
     =\sum_{s\in\mathbb Z} A_s r^{2s},\qquad A_s\in\mathbb Q_{\ge0}.
$$

In detail choose a set of $D$ columns $(j,l)$ in the concatenated
matrix of the $Y^j$, with $0\le l<D$ the column of its block.
If $m_s$ is the coefficient of $z^s$ in the minor, the contribution to
$A_s$ is $m_s^2\prod w_j$. In particular $(16^k k!)^D A_s$ is an integer.
Also $s\le kD$, since each entry of $Y$ has degree at most one.

Give $s$ probability proportional to $A_s r^{2s}$.
**For every fixed $\epsilon>0$,**

$$
 \Pr\left(\left|\frac{s}{kD}-\frac a{16}\right|>\epsilon\right)
       \le 2\exp(-\epsilon kD u/2)
$$

eventually as $u\downarrow0$, $D u^2\to\infty$, $k u/\log(2/u)\to\infty$.
Indeed the normalized log of the angular mean at $v=u/2,u,3u/2$ is
$E(0)/16+av/8+o(u)$ uniformly at these three arguments. Taking ratios
to the mean at $u$ bounds the generating functions of $e^{\pm us}$.
Markov's inequality gives the claim, and Jensen or convexity gives the
same limit for the normalized mean. This estimates the concentration
around an as yet unevaluated value. The weights depend only on rational
operations if $r$ is rational.

## 4. A single endpoint is enough

Here is a stronger result. It uses a temporal spectral argument developed
jointly with the independent reviewer of §§1–2. For this section and the next take

$$
 u=1/m,\qquad k=m^{40}.
$$

Write $Q=I+V C_m V^*$ as above and define

$$
 R=J^*Q^{-1}J,\quad T=S_m+H_m^*V^*Q^{-1}V H_m,\quad
 F_*=(R+T)^{-1/2} R (R+T)^{-1/2}.
$$

We have $R>0$, $T\ge0$, $0<F_*\le I$. Then

$$
 \frac{\operatorname{Tr} F_*}k\longrightarrow\frac a{16},\qquad
 \frac{n_+(R-T)}{k}\longrightarrow\frac a{16},
$$

where $n_+$ counts strictly positive eigenvalues. More precisely the
fraction of eigenvalues of $F_*$ above $1-e^{-m^2}$ tends to $a/16$,
and the fraction below $e^{-m^2}$ tends to $1-a/16$.
It is still necessary to count one of the groups independently.

### The twisted site and the gap

We will use both the period $D=2^m$ and a smaller dyadic period
$m^{36}\le d<2m^{36}$. Write $N=2^\ell$ for either, and use a
subscript $N$ on the endpoint matrices in case of ambiguity.
Change the quotient to $P_\ell-r^N\eta$ but keep the basis $r^{-j}B_j$
unchanged. This just multiplies the forward wrap entry by $\eta$.
In the inverse it multiplies column zero by $\xi=\eta^{-1}$. Write
$G_N(\eta)$ for the positive sum in §1 with this twist. The precision
of the site Gaussian in §2 is

$$
 \mathcal P_N(\xi)=\mathcal D_N(\xi)^*\mathcal D_N(\xi),\qquad
 \mathcal D_N(\xi)=I_N\otimes J-L_N(\xi)\otimes V.
$$

The right endpoint value for §2 is now $\xi x_0$, so the Schur
complement at site zero is

$$
 K_N(\xi)=R_N+|\xi|^2 T_N-\xi U_N-\bar\xi U_N^*,
 \qquad U_N=J^*Q^{-1}V H_\ell.
$$

Consequently

$$
 \log\frac{\det G_N(\eta)}{\det G_N(1)}
 =2k\log|\eta|+\log\frac{\det K_N(\eta^{-1})}{\det K_N(1)}.       \tag{1}
$$

For $|\xi|=1$ there are constants giving

$$
 \gamma^2 I\le\mathcal P_N(\xi)\le M_0^2 I,\qquad
 \gamma=c_0 u^5/\sqrt k,\qquad M_0=C_0\log(2/u).                 \tag{2}
$$

The upper bound follows from summing the dyadic edge norms.
For the lower bound use the evaluation matrix
$\mathcal V_{bj}=r^{-j}B_j(b)$ at the roots. Its condition number
is $O(u^{-5})$. Indeed in the Laurent series
$B_j(\Psi(w))=\sum_{a\ge0}g_a(j)w^{j-a}$,
$|g_a(j)|\le 2a$ for $a>0$ by [Reflect §1](Reflect.md).
The Fourier matrix at the grid perturbed by $O(e^{-Nu}/N)$ in log
coordinates still has norm $O(\sqrt N)$, by expanding
$e^{j\delta_b}$ and using diagonal row and column scalings on each term.
Each Laurent term with $a>0$ adds a factor at most $2a e^{-au/2}$.
Thus $\|\mathcal V\|\ll\sqrt N/u^2$.
Also

$$
 \mathcal V\,\mathcal J_\eta\,\mathcal V^{\mathrm t}
   =\operatorname{diag}\{r^{-N}b P_\ell'(b)\},
$$

where $\mathcal J_\eta$ reverses sites $1,\ldots,N-1$ and multiplies
coordinate zero by $\eta$. Indeed

$$
 P_\ell(b)+\sum_{j=1}^{N-1}B_j(c)B_{N-j}(b)
    = b\,\frac{P_\ell(c)-P_\ell(b)}{c-b}.
$$

Both sides start at $b$ and on doubling are multiplied by
$P_\ell(c)+P_\ell(b)$ and then increased by $b$.
The diagonal entries have modulus $\gg Nu$ by §1
and $|b|\ge 1/4$. Thus $\|\mathcal V^{-1}\|\ll N^{-1/2}u^{-3}$.
Finally, for each eigenvalue $b$ of the forward matrix,

$$
 (J-b^{-1}V)^*(J-b^{-1}V)
 =|b|^{-2}\left((bI-B)(bI-B)^*+\frac{16}k I\right),
$$

by the last row of $V$. Apply the similarity to obtain (2). The same
bounds hold for $K_N(\xi)$ and hence for $R_N+T_N$.

### Locality, including exponential suppression of the mixed term

For both periods,

$$
 K_D(\xi)-K_d(\xi)=O(e^{-m^3}),\qquad
 K_N(\xi)-K_N(1)=O(e^{-m^3})\quad(|\xi|=1).
$$

To see this, truncate edges to length $L=m^5$. The omitted operator
has norm $O(e^{-m^4})$ by geometric decay. By (2), inversion of the
precision before or after truncation costs at most polynomial factors.
On $[\gamma^2/2,2M_0^2]$ approximate the reciprocal by a polynomial of
degree $h=m^{29}$. The uniform error is at most

$$
  4\gamma^{-2}\exp(-c h\gamma/M_0),
$$

using $(1-\mathcal T_{h+1}((b+a-2x)/(b-a))/
\mathcal T_{h+1}((b+a)/(b-a)))/x$ for this interval $[a,b]$,
with $\mathcal T_j$ the Chebyshev polynomial. This beats $e^{-2m^3}$.
At site zero the polynomial only sees a neighborhood of radius
$(2h+2)L=o(d)$ unwrapped on the line. Within that neighborhood the
dyadic alignments for the two periods agree. A wrap phase occurs exactly
on edges from a negative index to zero, so a unitary gauge constant
on each side removes it. Thus the $00$ blocks of the two inverse
precisions are exponentially close, uniformly in the phase.
By block inversion they are $K_N(\xi)^{-1}$. Invert again to conclude.
In particular $\|U_N\|\ll e^{-m^3}$ by the first Fourier coefficient.

To separate $R_D-R_d$ and $T_D-T_d$, one also needs the modulus
$|\xi|=1/2$. At this modulus (2) remains true with different constants.
In the Fourier expansion of $\mathcal V$ the perturbation of the
log grid is now $O(1/N)$ and $\|\mathcal J_\eta\|\le2$.
The same polynomial approximation compares the two periods at
this *same* twist, without removing its modulus by a unitary.
Subtracting gives

$$
  \|R_D-R_d\|+\|T_D-T_d\|=O(e^{-m^3}).
$$

Thus for $|s|\le 2m^2$ we have, with $F_*$ from the full period,

$$
 \frac1k\log\frac{\det G_d(e^s)}{\det G_d(1)}
  =\frac1k\log\det(I+(e^{2s}-1)F_*)+o(1).                         \tag{3}
$$

In fact $e^{2s} R_D+T_D$ has least eigenvalue at least
$\gamma^2\min(1,e^{2s})$, so all discarded terms in (1) have
exponentially small relative norm.

### Small-period comparison

The tensor-row argument gives

$$
 \frac1k\log\det G_d(e^s)=
   \frac1{16}\sum_{P_\ell(b)=r^d e^s}|b|^2+
     O\left(\frac{d}{k}(\log(2/u)+|s|)\right).
$$

Indeed $v=u+s/d$ is comparable to $u$, and the fixed basis differs
from the one at height $v$ by column factors between $e^{-|s|}$ and
$e^{|s|}$. This accounts for the extra $|s|$ in the error.
Replacing the sum by $d E(v)$ costs $O(e^{-dv}/v+d e^{-dv/2})$.
The grid quadrature error here uses the bounded analytic continuation of
$\Psi(e^{v+i\theta})\Psi(e^{v-i\theta})$ to $|\Im\theta|\le v/2$.
Subtract at $s=0$ in (3) to obtain

$$
  \frac1k\log\det(I+(e^{2s}-1)F_*)=\frac{2sa}{16}+o(m^2).
$$

Take $s=m^2$ and $-m^2$. For each eigenvalue $x$ the sum of the
two log terms is $\log(1+4\sinh^2(s)x(1-x))$. It is nonnegative,
and at least $m^2-O(1)$ on $[e^{-m^2},1-e^{-m^2}]$.
Thus the middle group is negligible. To identify the high fraction
use $s=m^2/4$. Dividing by $2s$, the log term is in $[0,1]$,
uniformly near zero on the low group and near one on the high group.
This proves all assertions since $R-T$ is congruent to $2F_*-I$.

## 5. Removing the conditioning by a rank estimate

For the smaller period $d$ there are $d-1$ internal sites. Dropping only
the final penalties $|e y_i|^2$ at those sites changes the output
covariance by rank at most $d-1$. Indeed the penalties add a positive
form of rank at most $d-1$ to the positive definite internal precision.
This rank bound survives inversion and compression to the output.
Without the penalties $S^0=0$ and

$$
 H^0_n=r^{-2^n} \frac{P_n(B)}B,\qquad
 C^0_{n+1}=C^0_n+H^0_n (I+B C^0_n B^*) (H^0_n)^* .
$$

The quotient means evaluate the polynomial $P_n(c)/c$ at $B$.
By induction, writing $d=2^\ell$,

$$
 W=I+B C^0_\ell B^*=\sum_{j<d} r^{-2j} B_j(B) B_j(B)^*.
$$

In fact each new bit appends the preceding sum conjugated by
$r^{-2^n}P_n(B)$. Also $J^*QJ=I+B C_\ell B^*$, and the inverse of this
compression differs from $J^*Q^{-1}J$ by rank at most one.
Consequently $R_d-W^{-1}$ has rank at most $d$.

By (2), $R_d$ has $k(a/16+o(1))$ eigenvalues above $e^{-m^2/2}$,
and $k(1-a/16+o(1))$ below $e^{-2m^2/3}$. Indeed §4 applies at $d$
too, and the congruence back from $F_*$ only changes ordered eigenvalues
by polynomial factors. By the rank bound and $d=o(k)$ this proves

$$
 \boxed{\quad
 \frac1k\#\{\text{eigenvalues of } W < e^{m^2/2}\}\ \longrightarrow\ \frac a{16}.
 \quad}
$$

The threshold may even be replaced by $k^2$ since
$\gamma^{-2}=O(m^{50})$. There is no assertion of a gap at every
individual eigenvalue, nor of a finite evaluation of the proportion.

## 6. The size of a correction to the trace

Here is a check on an apparent way to sum at the endpoint.
Keep $d=2^\ell$ as in §4 and put $q(z)=r^{-d}P_\ell(z)$, $Z=q(B)$,
$\hbar=16/k$, $t_j=(\hbar^j j!)^{1/2}$.
By partial fractions,

$$
 (I-Z)^{-1}=\sum_{q(b)=1}\frac{(bI-B)^{-1}}{q'(b)}.
$$

For each $b$ let $h_b=\lfloor |b|^2/\hbar\rfloor$.
In the entry of the resolvent at indices $j,i$ split off a rank-one part

$$
 ((bI-B)^{-1})_{ji}
 =\mathbf1_{j\ge h_b}\,\frac{t_j}{t_i b^{j-i+1}}+
 (\mathbf1_{j\ge i}-\mathbf1_{j\ge h_b})\frac{t_j}{t_i b^{j-i+1}}.
$$

All entries of the second term have modulus at most $1/|b|$, by
multiplying the ratios $\sqrt{\hbar n}/|b|$ before the threshold
or their reciprocals afterwards. Use these second terms alone in the
partial fractions and denote the result by $\mathcal R$.
It has polynomial norm and differs from the full inverse by rank at most $d=o(k)$.
But

$$
 \frac{\operatorname{Tr}\mathcal R}{k}
   =\sum_{q(b)=1}\frac{h_b}{k b q'(b)}
   =\frac1{16}\sum_{q(b)=1}\frac{\bar b}{q'(b)}
                      +O(1/(ku))\longrightarrow \frac a{16},
$$

while the full normalized trace is **exactly one** by triangularity.
Indeed $|q'(b)|\gg du$ as in §4. At a root $b=\Psi(w)$,
$q'(b)w\Psi'(w)=d+O(e^{-du}/u)$ by §1. The same grid and strip
estimates as in §4 thus give the angular average of
$\overline{\Psi(w)}w\Psi'(w)$ on $|w|=r$ up to a vanishing error.
That average is $E'(u)/2$ by the Laurent coefficients.

Consequently even an explicit correction of vanishing relative rank
can carry the full difference $1-a/16$ in a normalized trace. The
regularization above depends on $|b|$ and does not evaluate the
endpoint independently. What could work in §§4–5 is a count by
**inertia**, which does tolerate corrections of this rank.

The [exact checks](check_winding.py) use a rationally rescaled time
basis at $0\le m\le4$, $k=1,2,3,5$, $r=1,7/5$ and
$\eta=1,-1,3/2$. They compare the elimination to multiplication by
$c$ in the monic quotient and test the inverse, twist and rank
formulas. They do not test an asymptotic limit.
