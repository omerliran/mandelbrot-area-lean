# What the dynamical Grunsky deficit measures

Informal calculations, December 31, 2026. In [OppositeShifts](OppositeShifts.md) a squared norm of moments equals $2\log 2$ at almost every landing parameter for harmonic measure. The result here identifies the gap at every parameter except the slit $c=-2$. It also gives a positive integral on every filled Julia set, regardless of local connectivity.

Take $f(z)=z^2+c$ for $c\in M$. Write $K=K_c$ for the filled Julia set, $dm=dA/\pi$, $\omega$ for its harmonic probability measure from infinity, and $\psi$ for its normalized exterior inverse. Define
$$
    \varepsilon_n=\frac1n\int_K |F'_n|^2\,dm
                   =1-\sum_{k\ge1}|S_{kn}|^2 ,
$$
where $F_n$ are the dynamical Faber polynomials and $S$ is the normalized dynamical Grunsky contraction. The second equality follows by Green's formula on the equipotentials. Thus $0\le\varepsilon_n\le1$, $\varepsilon_1=m(K)$, and $\varepsilon_{2n}=\varepsilon_n$ since $F_{2n}=F_n\circ f$ and $f$ covers $K$ twice up to a null set.

## 1. A nonnegative integral

For $r>1$ put
$$
          H(r)=\sum_{n\ge1}\frac{\varepsilon_n}n r^{-2n}.
$$
Then
$$
 \begin{aligned}
 D(c)&=\lim_{r\downarrow1}\big(H(r)-H(r^2)\big)\\
     &=\int_K\int
        \left(1-\frac{(|w-c|-|y-c|)^2}{|w-y|^2}\right)
                  \frac{d\omega(y)\,dm(w)}{4|w-c|^2}.               \tag{1}
 \end{aligned}
$$
The integrand at zero denominators may be set to zero. In particular
$$
       0\le D(c)\le\log2,\qquad D(c)>0\ \Longleftrightarrow\ m(K)>0 .
$$
In §§3–5 we relate this to the moment vector, with equality for every hyperbolic parameter.

To prove (1) put $x=\psi(r e^{it})$, with uniform argument. The generating function
$$
          \frac1{\psi(v)-z}=\sum_{n\ge1}\frac{F_n'(z)}n v^{-n}
$$
shows that $H(r)$ is the mean of $\int_K |x-z|^{-2}dm(z)$. For $H(r^2)$ replace $x$ by $f(x)$ and pull the integral back under $f$. Use
$$
     \frac{2z}{f(x)-f(z)}=\frac1{x-z}-\frac1{x+z}.
$$
After the factor $1/2$ for the two sheets the absolute squares cancel by symmetry. Thus
$$
       H(r)-H(r^2)
       =\mathbb E_x\int_K
                \frac{|x|^2-|z|^2}{|x^2-z^2|^2}\,dm(z).            \tag{2}
$$
The upper bound $\log 2$ in the limit follows at once by taking every $\varepsilon_n\le1$ on the left.

We justify passage to boundary values even when zero belongs to the Julia set. The absolute value of the integrand in (2) is bounded by $1/(|x-z||x+z|)$. For $0<|x|\le4$ its integral over $|z|\le2$ is at most $C(1+\log^+(1/|x|))$. Scale within $2|x|$ and integrate an inverse square outside. The signed integral is continuous at each $x\ne0$, by first omitting small disks around the two integrable singularities. Also $\mathbb E_x\log|x|=\log r$ since zero is in $K$. The boundary mean is zero by the continuous logarithmic potential of $\omega$, which equals the escape rate with capacity one. Thus along any $r\downarrow1$ the logarithms converge in $L^1$, by almost everywhere convergence, bounded positive parts and convergence of means. Here radial limits exist almost everywhere by boundedness near the circle. This supplies uniform integrability, and in (2) we may use $x$ of law $\omega$.

Now change variables $w=f(z)$ and $y=f(x)$, using invariance of $\omega$. The result is
$$
              \int_K\!\int\frac{b-a}{2a|y-w|^2}\,d\omega(y)dm(w),
             \qquad a=|w-c|,\quad b=|y-c|.
$$
For almost every $w\in K$ we have $\int (w-y)^{-1}\,d\omega(y)=0$. Indeed this is twice the complex derivative of the potential, which is zero on $K$. The potential is locally in $W^{1,1}$ by the integrability of the gradient of the logarithm, and its gradient vanishes almost everywhere on its zero level by absolute continuity on almost all coordinate lines. Use
$$
    2a(b-a)=|y-w|^2+2\Re((y-w)\overline{w-c})-(b-a)^2 .
$$
The middle term integrates to zero for each such $w\ne c$. This proves (1), with integrability of the nonnegative right side following from (2). If $K$ has positive area, equality in the reverse triangle inequality holds only on a null subset of the $w$ plane for each $y\ne c$. As $\omega$ has no atoms, this proves strict positivity.

## 2. Bounds in terms of the filled area

Let $A=m(K)$. Uniformly on $M$ we have
$$
          \frac{A^3}{64}\ \le\
          \frac{(1-|c|/2)^2 A}{16}\ \le\ D(c)\ \le\ C\sqrt A .     \tag{3}
$$
For the lower bound, write the integrand of (1) as
$$
   \frac{b-\Re((y-c)\overline{(w-c)}/a)}{2a|y-w|^2}.
$$
Since $|y-w|\le4$, $\int y\,d\omega(y)=0$ and $\int b\,d\omega=\int |x|^2\,d\omega(x)$, its mean in $y$ is at least
$$
                \frac{\int|x|^2d\omega(x)-|c|}{32a}.
$$
By $\psi(v)=v-(c/2)v^{-1}+\cdots$, the second moment is at least $1+|c|^2/4$ and $A\le1-|c|^2/4$. Finally $\int_K dm(w)/a=2A$ by the two sheets, giving the claimed bounds.

For the upper bound use the following concentration estimates, with balls of radius $s>0$,
$$
   \omega(B(v,s))\le C\sqrt s,\qquad
   \omega(B(v,s))\le C\sqrt{s(|v|+s)}.                               \tag{4}
$$
Here is a direct verification of the first. For $z\in K$, $|u-z|\le t<1$, the errors $e_j=|f^j(u)-f^j(z)|$ satisfy $e_0\le t$ and $e_{j+1}\le4e_j+e_j^2$. Until $4^n t\le1/4$ one has $e_n\le2\cdot 4^n t$ by induction using the product bound $\exp(\sum_{j<n}e_j/4)$. At the last such $n$ the escape rate of $f^n(u)$ is bounded by an absolute constant, hence the escape rate of $u$ is $O(\sqrt t)$. The larger $t$ in a bounded range are immediate. Take $z$ on the support in $B(v,s)$ if it meets the support. The circle mean of the potential at distance $4s$ from $z$ exceeds the value at $z$ by at least $\omega(B(v,s))\log2$, proving the first estimate for small $s$. The second follows by applying the first to the image ball and using invariance. In particular $\omega(B(0,s))\le Cs$.

Put $h=\sqrt A>0$ and use the bound $1/(|x-z||x+z|)$ in (2) at the boundary. For $|x|\le h$ its integral over $K$ is $O(1+\log(h/|x|))$, by the disk estimate on $|z|\le2h$ followed by the area bound outside. Thus this part is $O(h)$ by (4).

Split $|x|>h$ into shells $r<|x|\le 2r$, $r=2^j h$, $j\ge0$. Where both distances are at least $r/2$ the contribution is at most $C A/r$. For $|z-x|<r/2$ the second distance is at least $r$. On each annulus $s/2<|z-x|\le s$, $s=r/2,r/4,\ldots$, the contribution is at most
$$
          \frac{C}{rs}\min\{s^2 r,\ A\sqrt{sr}\}
              = C\min\{s,\ A/\sqrt{sr}\}.
$$
For the first bound integrate in $z$ first, and for the second use (4) in $x$ since $|z|\le3r$. Summing in $s$ across the crossover at $A^{2/3}r^{-1/3}$ gives $O(A^{2/3}r^{-1/3})$. The region near $-x$ has the same bound. Both resulting geometric sums in $r$ are $O(h)$, as required.

## 3. Energy cannot escape to arbitrarily large frequency ratios on average

In [OppositeShifts §7](OppositeShifts.md#7-no-loss-on-the-non-dyadic-grids) continuity of the external landing map was used to recover a full sum of squares. We remove that assumption for the integrated identity. A first ingredient is
$$
           \lim_{L\to\infty}\ \sup_{N\ge1}
           \frac1N\sum_{N\le n<2N}\ \sum_{k\ge L N}|S_{kn}|^2=0 .    \tag{5}
$$
The supremum is for the individual parameter $c$. This assertion about a whole block is enough. We do not assume a norm limit for every individual column.

Use $g$ for the dynamical escape rate. For $0<t<s$ set $E_t=\{0<g<t\}$, let $x_s=\psi(e^{s+i\theta})$ with uniform argument, and write
$$
 \begin{aligned}
 J(t,s)&=\mathbb E\int_{E_t}|x_s-z|^{-2} dm(z),\\
 B(t,s)&=\mathbb E\int_{E_t} b(x_s,z)\,dm(z),\qquad
 b(x,z)=\frac{|x|^2-|z|^2}{|x^2-z^2|^2}.
 \end{aligned}
$$
The same two-sheet calculation as (2) gives
$$
      J(t,s)-J(2t,2s)=B(t,s),\qquad
      J(t,s)=\sum_{j\ge0} B(2^jt,2^js).                             \tag{6}
$$
Indeed $g(f(z))=2g(z)$, and on going to large heights $|x_s|\asymp e^s$ while $E_t$ is in the disk of radius $C e^t$. The series converges at its large-height end. We claim
$$
          \lim_{\lambda\downarrow0}\ \sup_{s>0}
                 |J(\lambda s,s)-J(\lambda s,2s)|=0 .               \tag{7}
$$

### A summable bound at small heights

For $s\in(0,1/2]$, $0<t<s$,
$$
                  |B(t,s)-B(t,2s)|\le C s^\nu                       \tag{8}
$$
for some absolute $\nu>0$. Here the domain $E_t$ is the same on the two sides. We give details since a bound from the area of $E_t$ alone could cost a divergent sum.

Equipotentials in this bounded height range and the sets they enclose lie in a fixed disk. On coupling $x_s,x_{2s}$ by the same angle one has
$$
                  \mathbb E |x_s-x_{2s}|^2\le C s
$$
by the area theorem and $(e^{-ks}-e^{-2ks})^2\le ks$. The law $\omega_s$ of $x_s$ satisfies $\omega_s(B(v,r))\le C\sqrt r$ uniformly for these heights, by the potential argument in §2. To see this in detail, its log potential is $\max(g,s)$ by the exterior conformal map. The escape rate is uniformly $1/2$-Hölder on the bounded disk, as explained below. Taking circle means at a point of the support gives the assertion.

For the Hölder estimate it suffices to know $g(z)\le C\sqrt{\operatorname{dist}(z,K)}$ locally, proved in §2. At distance $a>0$ from $K$ the harmonic gradient estimate on the disk of radius $a/2$ gives $|\nabla g|\le C/\sqrt a$. Apply this to the segment joining two points if their distance is at most half the distance of the first from $K$. Otherwise use the bound for both values directly.

By the logarithmic bound after (2), $\int_{E_t}|b(x_s,z)|dm(z)$ and the corresponding quantity at $2s$ have uniformly bounded second moments. Set $\rho=s^{1/32}$ and $u=\rho^2$. Discard the event on which either modulus is below $\rho$, costing $O(\rho^{1/4})$ in expectation by Cauchy–Schwarz and the ball bounds. On the remaining event remove the disks of radius $u$ around the two pairs of poles. For either pair at least one distance to its poles is always at least $\rho$, so on the four disks the integral of each absolute value is $O(u/\rho)$ by integrating an inverse distance. Off the disks take the real part of the product $1/((x-z)\overline{(x+z)})$. Subtracting its two values costs at most $2|x_s-x_{2s}|/u^3$ pointwise, with expectation $O(\sqrt{s}/u^3)$. These prove (8), for instance with $\nu=1/128$.

### A bound at every ratio

Subtract the two series (6) in (7). The terms with $2^j s<\epsilon$ cost at most $C\epsilon^\nu$ by (8). For $2^j s>R$ and $\lambda\le1/2$ they cost in total $O(e^{-R})$ for large $R$ by the estimate at infinity. On $\epsilon\le2^j s\le R$ the number of terms is bounded in terms of $\epsilon,R$. Each is bounded by a constant depending on $c,\epsilon,R$ times $m(E_{\lambda R})$ once $\lambda R<\epsilon/2$, by separation of the closed height ranges for both poles. This tends to zero by continuity of measure, proving (7).

Finally Parseval in the angular variable and integration on the annulus $1<|v|<e^t$ give
$$
      J(t,s)=\sum_{n\ge1}\frac{e^{-2ns}}n
         \left(e^{2nt}-1+\sum_{k\ge1}|S_{kn}|^2(1-e^{-2kt})\right).
                                                                    \tag{9}
$$
In fact the squared differential in the $n$th term is that of $F_n/n$, as in §1. In the difference in (7) all terms have positive weights. Take $s=1/N$ and $t=1/(LN)$. For $N\le n<2N$, $k\ge LN$ the coefficient of $|S_{kn}|^2$ in that difference is bounded below by an absolute positive constant times $1/N$. This proves (5).

## 4. Passing to the full array with no continuity hypothesis on landing

Assume $c\ne-2$. Write $\Lambda=\mathbb Z[1/2]$. Use the arrays $U_b(x;c)$ of [OppositeShifts §5](OppositeShifts.md#5-a-continuous-function-on-each-dyadic-line) for $b\in\Lambda$ positive, extended by zero outside $0<x<b$. Thus for dyadic $x$ in that interval, $U_b(x;c)=S_{Nx,N(b-x)}$ whenever $N$ is a power of two clearing both denominators. This is well defined by the exact scaling and the absence of odd-even entries. Only continuity of each individual entry inside the interval is needed from that section.

For dyadic $N$ define a vector $W_N(x)$ on $1\le x<2$ with coordinates indexed by $b$ in the positive part of $\Lambda$. Set $n=\lfloor Nx\rfloor$, and use entry $S_{n,Nb-n}$ if $Nb-n$ is a positive integer and zero otherwise. The result is
$$
      W_N\ \longrightarrow\ (U_b(\cdot;c))_b
                    \quad\text{in }L^2([1,2];\ell^2).             \tag{10}
$$

Here are the shift estimates needed for this argument, recalling the notation of [OppositeShifts §§2–5](OppositeShifts.md#2-moving-the-multiplier-across-the-beurling-transform). Write $H_q$ for the exterior differentials in that note, extended by zero inside. The isometry taking $e_q$ to $H_q$ will be denoted by $\mathcal H$. Fix a large dyadic integer $R$ and $\epsilon>0$. For a dyadic refinement factor $D$ and integer $0\le h<D$ there exists a function $g_h$ on the plane with $|g_h|\le1$ such that
$$
 \begin{aligned}
 \|\mathcal H S e_{Dp+h}-g_h\mathcal H S e_{Dp}\|_2
                  &\le C(\sqrt\epsilon+1/R)+o_{p\to\infty}(1),\\
 \|g_h H_{Dq}-H_{Dq-h}\|_2
                  &\le C(\sqrt\epsilon+1/R)+o_{q\to\infty}(1).
 \end{aligned}                                                       \tag{11}
$$
The errors are uniform in $D,h$ with $R,\epsilon,c$ fixed. Use (3)–(6) of that note at frequency scale $R D$. For the first estimate, the commutator error is at most $C_\epsilon\sqrt{R/p}\,(2+\|F_p\|_K)$ since $F_{Dp}=F_p\circ f^{\log_2 D}$. It tends to zero by §5.1 there. For the second estimate one needs just (6) of that note. In particular this invocation precedes the assumption about continuous landing used in §7 there.

We prove that as $P\to\infty$ through powers of two,
$$
 \sup_{D,h}\frac1P\sum_{P\le p<2P}
       \left\| S e_{Dp+h}-\sum_{q\ge1} S_{qp}e_{Dq-h}\right\|_2^2
                  \longrightarrow0.                               \tag{12}
$$
Use the isometry, the first estimate of (11) and $S e_{Dp}=\sum_q S_{qp}e_{Dq}$. This leaves the error with columns
$$
             \sum_q S_{qp}\left(g_h H_{Dq}-H_{Dq-h}\right).
$$
The array in parentheses as a map from $\ell^2$ has norm at most two. For $q\ge LP$ the mean squared error can therefore be made uniformly small by (5), choosing $L$ large. Likewise $q<\sqrt P$ contributes at most $4/\sqrt P$ since the rows of $S$ have norm at most one. For the middle range the sum of squared column errors over $p$ is at most
$$
          \sum_{\sqrt P\le q<LP}\|g_h H_{Dq}-H_{Dq-h}\|_2^2
$$
by the Hilbert–Schmidt inequality and contractivity of $S$. After division by $P$, (11) bounds its limit superior by $C L(\epsilon+R^{-2})$. With $L$ fixed take $\epsilon$ small and $R$ large to prove (12).

For $x$ in the fine subinterval indexed by $Dp+h$ at scale $PD$, put the coefficients in (12) at their labels $b$. The coarse coefficients occur at $b=(p+q)/P$ in both arrays, since $Dp+h+Dq-h=D(p+q)$. Thus averaging (12) over $h$ proves the Cauchy criterion for $W_P,W_{PD}$ in (10). Convergence of the individual coordinates almost everywhere identifies the limit. This works even if some limit columns could lose norm on an exceptional set of $x$.

## 5. The integrated norm identity

For $c\in M$, $c\ne-2$ the exact answer is
$$
 \boxed{\displaystyle
     \sum_{\substack{q\ge1\\q\ \mathrm{odd}}}
          q\int_0^q \frac{|U_q(x;c)|^2}{x(q-x)}\,dx
                     =2\log2-2D(c).}                               \tag{13}
$$
This is also the squared norm of the vector of Legendre moments in [OppositeShifts §10](OppositeShifts.md#10-the-missing-variance).

In fact $\varepsilon_{\lfloor Nx\rfloor}=1-\|W_N(x)\|^2$ on $[1,2)$ converges in $L^1$ by (10) to
$$
                      e(x)=1-\sum_b |U_b(x;c)|^2 .
$$
This works on every dyadic interval $[2^j,2^{j+1})$ by changing $N$ to $2^j N$ and using $e(2x)=e(x)$. Evaluate (1) at $r=\exp(1/N)$ and use the step functions just described. The boundedness of $\varepsilon_n$ controls the tails towards zero and infinity, using the bounded function $(e^{-2x}-e^{-4x})/x$ with exponential decay at infinity. Thus
$$
        D(c)=\int_0^\infty e(x)(e^{-2x}-e^{-4x})\frac{dx}{x}
                 =\int_1^2 e(x)\frac{dx}{x},
$$
since the dyadic translates of the difference telescope. For the remaining terms use $b=2^j q$ with odd $q$ and change variables by $2^j$. The symmetry $U_q(q-x;c)=U_q(x;c)$ now proves (13). For $c=-2$ the Grunsky operator is the identity and all the mass is at isolated midpoints in the coordinate description. Here $D=0$ but the integrals of the pointwise profiles vanish. This exception is essential.

There is also a closure statement for the scalar column energies. For $c\ne-2$, $\varepsilon_{\lfloor Nx\rfloor}$ converges **uniformly** on compact positive intervals to a continuous function $\widetilde e(x)$ agreeing almost everywhere with $e(x)$ and interpolating all the dyadic values. To see this, restrict the Beurling transform in the proof of (11) to $K$ as well as its complement. Its input on $\overline{H_{Dp+h}}$ has norm one and the two output norms are $\sqrt{\varepsilon_{Dp+h}}$ and $\sqrt{1-\varepsilon_{Dp+h}}$. Both are bounded above by their analogues at $Dp$ plus the error in (11), since $g_h$ is a contraction and restriction cannot increase the error before restriction. Hence
$$
          \sup_{D,\,0\le h\le D}
                      |\varepsilon_{Dp+h}-\varepsilon_p|\to0
                                   \qquad(p\to\infty).
$$
Here $h=D$ is allowed in the input comparison by the same estimates. This gives uniform Cauchy convergence on refining meshes and shows the jumps tend to zero. It proves the stated continuity without asserting a continuous representative for the full vector at every point.

## 6. Along a changing parameter

The deficit detects continuity of the filled area as well as its positivity. If $c_j\to c$ in $M$, then
$$
      D(c_j)\to D(c)
          \quad\Longleftrightarrow\quad
      m(K_{c_j})\to m(K_c).                                        \tag{14}
$$
At $c\ne-2$ this is also equivalent to strong continuity along this sequence of the moment vector, by (13), weak continuity and the Hilbert space norm criterion.

For a proof, write (2) at the boundary as
$$
          D(c)=\int_{K_c} P_c(z)\,dm(z),\qquad
          P_c(z)=\int b(x,z)\,d\omega_c(x).
$$
We have $P_{c_j}\to P_c$ in $L^1$ of the disk of radius two. Indeed $\omega_{c_j}\to\omega_c$ weakly by continuity of the escape functions. This follows also from the uniform convergence of $2^{-n}\log^+|f_c^n(z)|$ on bounded parameter sets, by taking distributional Laplacians. For $x\ne0$ the map $x\mapsto b(x,\cdot)$ is continuous into $L^1$ as in §1. Use a continuous cutoff near zero, approximate on the remaining compact set by a finite partition of unity, and use the logarithmic bound and (4) for the omitted part.

For strictness pass to a weak star limit $\rho$ in $L^\infty$ of a subsequence of the indicators $\mathbf1_{K_{c_j}}$, extended by zero. It satisfies $0\le\rho\le\mathbf1_{K_c}$ by continuity of escape and
$$
                            \rho\circ f_c=\rho\quad\text{a.e.}
$$
For the latter, test the invariances against a continuous compactly supported function $h$. After the quadratic change of variables the test becomes the translate by $c_j$ of
$$
                 \frac{h(\sqrt w)+h(-\sqrt w)}{4|w|},
$$
which is in $L^1$, so translations converge in $L^1$. Consequently the limit of the deficits on this subsequence is $\int \rho P_c\,dm$. Apply the change of variables and cancellation of §1 again, now with the invariant density $\rho$. This gives the right side of (1) with extra factor $\rho(w)$. As its kernel is strictly positive almost everywhere, equality with $D(c)$ holds precisely when $\rho=\mathbf1_{K_c}$ almost everywhere, equivalently when the areas converge on this subsequence to the full area. Testing all subsequences proves (14).

## 7. Does one scalar recover the other?

Write $A(c)=m(K_c)$. Near zero the two germs are
$$
 \begin{aligned}
       D(c)&=\log2-\tfrac12 |c|^2-\tfrac12 |c|^2\Re c+O(|c|^4),\\
       A(c)&=1-\tfrac23 |c|^2-\tfrac47 |c|^2\Re c+O(|c|^4).
 \end{aligned}                                                      \tag{15}
$$
Thus even locally the integrated deficit is not a function of the filled area. Indeed at the two small real parameters on opposite sides having the same $A=1-u$, the difference of the values of $D$ is
$$
                      -\tfrac17(3u/2)^{3/2}+O(u^2)
$$
in positive-minus-negative order. The two branches exist by the expansion and analyticity on the real line. Interchanging the roles gives the analogous failure in the other direction.

To verify (15), the dynamical area theorem bounds the vector of weighted Laurent coefficients holomorphically near zero. Similarly the moment vector in (13) is bounded and weakly holomorphic by [OppositeShifts §§9–11](OppositeShifts.md#9-reconstructing-the-profiles-from-the-logarithmic-derivative). Norm-convergent expansions there follow by the Cauchy formula. Write
$$
        \psi_c(v)=v+c\,u(v)+c^2 h(v)+O(c^3).
$$
The functional equation gives
$$
 u(v)=-\sum_{j\ge1}2^{-j}v^{1-2^j},\quad
 h(v)=\frac{h(v^2)-u(v)^2}{2v},\qquad
             [v^{1-2^j}]h=-2^{-j}+2^{1-2j}\quad(j\ge1).
$$
For the last equality, two powers of two adding to a power of two are equal, so it follows by induction. The linear coefficient vector has squared area norm $\sum_{j\ge1}(2^j-1)2^{-2j}=2/3$ and inner product with the second equal to $\sum_{j\ge1}(2^j-1)(2^{-2j}-2^{1-3j})=2/7$. This proves the second formula.

Differentiating the Grunsky logarithm at zero gives
$$
        S_{ij}'(0)=-\frac{\sqrt{ij}}{i+j}
                 \mathbf1_{\{i+j\text{ a power of two}\}} .
$$
By interpolation the derivatives of $U_q(x;c)/\sqrt{x(q-x)}$ at $c=0$ for odd $q$ are therefore zero except for the constant $-1$ at $q=1$. To pass to nondyadic $x$ use normal families on a small parameter disk and the coordinatewise continuity in $x$ of §4. For each $q$ the dominating function $1/\sqrt{x(q-x)}$ is integrable, so one may also differentiate the fixed moments. In the vector of [OppositeShifts §10](OppositeShifts.md#10-the-missing-variance) just the first coordinate has nonzero derivative. This coordinate equals
$$
            -\sum_{j\ge0}2^{-j-1} f_c^j(c)
                       =-c-c^2/2+O(c^3).
$$
Now use (13), giving the first formula.

## 8. What the parameter integral still needs

Extend $D$ by zero outside $M$. With $a=m(M)$ the result implies
$$
      a=\lim_{n\to\infty}
           \int_{|c|\le2}\!\!\left(1-
                 \left(1-\frac{D(c)}{\log2}\right)^n\right)dm(c).   \tag{16}
$$
In fact each attracting parameter has an open subset in $K_c$, and the remaining parameters of $M$ have area zero by the [joint Lean theorem](swarm/exceptional/ZeroExceptional.lean). Apply monotone convergence with (1). Thus this use of the norm identity only needs detection of positive area. It does not require the value of $A(c)$ from $D(c)$.

Neither (13) nor the bounds yield the integral in (16) in finite form. All the fiber assertions, including (13), would still be true on restricting the family to the central disk $|c|\le1/4$, where the limit of the corresponding integrals would be $1/16$. The relation with the **whole** parameter plane remains necessary. The new conclusions here are the integrated identity without continuous landing, the geometric formula for its gap and the quantitative comparison. They are informal.
