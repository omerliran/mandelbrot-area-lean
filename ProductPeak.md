# One real maximum for the derivative product

Informal proof, 1 January 2027. Let $dm=dA/\pi$, $M$ be the Mandelbrot set, $a=m(M)$ and
$$
    P_0(c)=c,\quad J_0(c)=1,\qquad
    P_{i+1}=P_i^2+c,\quad J_{i+1}=2P_iJ_i.
$$
For $N\ge2$ put $Y=J_N$, $d=\deg Y=2^N-1$. All root lists use multiplicity. Define the real function of a complex variable
$$
                    W_N(y)=\sum_{Y(c)=y}|c|^2.
$$

## 1. A finite algebraic rule

For each $N$ take **any** maximizer
$$
    \boxed{\displaystyle r_N\in\operatorname*{arg\,max}_{0\le r\le8}
                    \left(\sum_{J_N(c)=r}(\Im c)^2-r\right).}        \tag{1}
$$
Then $r_N\to |M|/\pi$. For all sufficiently large $N$, every maximizing target is positive and regular, and satisfies the exact equation
$$
                       \sum_{J_N(c)=r_N}\frac{\bar c}{J_N'(c)}=1 .
                                                                        \tag{2}
$$
Here the prime differentiates the entire parameter polynomial. The argument establishing (2) alone does not prove that every solution of (2) is a maximizer. Selecting the least maximizing target makes (1) an unambiguous real algebraic number. Indeed the root list is specified by comparing coefficients of the product of the linear factors with the given polynomial, over real and imaginary parts. Extremization on a compact interval is then a semialgebraic condition over the rationals. Continuity follows from continuity of the multiset of roots.

Compared with [the real maximum for a single period](ShiftMaximum.md), the input is the unmodified product along the critical orbit. Every sufficiently large integer $N$ participates, with no divisibility condition. In [PairedRoots](PairedRoots.md) we also select a single rational target tending to one and obtain mixed moments at the same time.

There is a uniform extension to all multiplier thresholds. For $s\ge0$ take $R=4^{-\lfloor sN\rfloor}$ and use the equation $Y(c)=Rr$ instead in (1), with the same penalty $r$. Write $r_N(s)$ for a maximizing choice. Define
$$
   \mathcal A(s)=m\!\left(\bigcup_U
            \{c\in U:|\lambda_U(c)|<4^{-s p_U}\}\right),
$$
where $U$ ranges over the attracting components of exact period $p_U$ and $\lambda_U$ is the multiplier. Then
$$
 \boxed{\displaystyle
    \sup_{s\ge0}|r_N(s)-\mathcal A(s)|\to0 .}                        \tag{3}
$$
In particular $\mathcal A(0)=a$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). As in [DerivativeTiming](DerivativeTiming.md#1-a-single-temperature), angular integration on multiplier charts gives
$$
       \mathcal A(s)=\sum_{j\ge1}E_j 16^{-sj},\qquad
       E_j=\sum_{U,k:\ p_U k=j} k |g_{U,k}|^2,
      \quad g_U(w)=\sum_{k\ge0}g_{U,k}w^k
$$
for the inverse multiplier chart $g_U$. Thus $\mathcal A$ is continuous up to $\mathcal A(\infty)=0$. For fixed finite $s$, equation (2) becomes $\sum R\bar c/Y'(c)=1$ on the maximizing list.

## 2. A logarithmic comparison

Newton's identities give $\sum_{Y(c)=y} c^2$ independent of $y$, since $d>2$. Thus (1) is equivalent to maximizing $W_N(r)-2r$, and similarly at the other thresholds. In fact **every** symmetric polynomial of total degree below $d$ in the list of roots is unchanged under the shift. Only the last elementary symmetric function varies, and it has degree $d$. Conjugation in $W_N$ makes a difference. A symmetric polynomial in complex variables without the conjugate variables has no such information in that degree range.

Let $\overline W_N(R)$ denote the mean of $W_N$ on the circle of radius $R$. Then for every finite $y$ and $R>0$,
$$
        W_N(y)-\overline W_N(R)
          =2\int_{\mathbb C}\log\frac{|Y(c)-y|}
                                   {\max(|Y(c)|,R)}\,dm(c).         \tag{4}
$$
For a proof take a disk of radius $B$ enclosing the fibers in use. By circular means the integral of $\log|c-z|$ over the disk is $B^2\log B-B^2/2+|z|^2/2$ for $|z|\le B$. Subtract the formulas for the two root lists, averaging the second target on its circle by Jensen's formula. This gives (4) as $B\to\infty$. Logarithmic singularities are locally integrable, including at multiple roots. The same argument with absolute logarithms on compact sets justifies averaging there. At infinity the difference is absolutely integrable since $d>2$. In particular on $|c|>2$ we have
$$
                |Y(c)|\ge 2\cdot4^{N-2}|c|^3                       \tag{5}
$$
by the first two factors and subsequent escape.

Take any sequence $s_N\to s_*$ in $[0,\infty]$, with finite $s_N\ge0$ and $R=4^{-\lfloor s_N N\rfloor}$. For almost every $c$,
$$
 |Y(c)|/R\longrightarrow
   \begin{cases}
       0 &\text{on the threshold set for }s_*,\\
       \infty&\text{off that set}.
   \end{cases}                                                       \tag{6}
$$
At $s_*=\infty$ use the empty set. Indeed on an attracting component off its center, $|J_N|^{1/N}\to |\lambda_U|^{1/p_U}$ by taking logarithms along the phases of the attracting orbit. Each fixed multiplier level has area zero by conformality. There are only countably many centers, the remaining part of $M$ is null by the theorem used above and outside $M$ the orbit escapes.

For $0<\epsilon<8$ put $u=Y(c)/R$. Uniformly for $\epsilon\le r\le8$,
$$
    2\int\log\frac{\max(|u|,r)}{\max(|u|,1)}\,dm
                          \to 2\mathcal A(s_*)\log r .              \tag{7}
$$
Use (6), bounded convergence and (5), taking the supremum of the pointwise errors on the interval before integration. The difference between (4) at $y=Rr$ and the expression in (7) has integrand
$$
                 2\log\frac{|u-r|}{\max(|u|,r)} .
$$
Its positive part tends to zero after integration, uniformly even if $r$ is replaced by a complex target of the same modulus in the numerator. Indeed it is bounded above by $2\log(1+\min(|u|/r,r/|u|))$. Its absolute value tends to zero in the joint integral with $dr$ on this real interval. When $\epsilon/2\le|u|\le16$, use the uniform integrability in $r$ of the negative logarithm singularity, bounded by a constant plus $2\log^-|r-\Re u|$ where $\log^- x=\max(0,-\log x)$. Elsewhere the absolute logarithm is bounded by $C_\epsilon\min(|u|,1/|u|)$. Use (6) on the parameter disk and (5) outside. Consequently, with $A=\mathcal A(s_*)$,
$$
 \begin{aligned}
  W_N(Rr)-\overline W_N(R)&\le 2A\log r+o(1)
                        &&\text{uniformly on }[\epsilon,8],\\
  W_N(Rr)-\overline W_N(R)&\to 2A\log r
                        &&\text{in }L^1([\epsilon,8],dr).
 \end{aligned}                                                       \tag{8}
$$
The second assertion permits small exceptional sets of targets. It does not assume convergence at any prescribed real target.

## 3. Passing to the maximizing target

The limiting objective $2A\log r-2r$ has its unique maximum at $r=A$ if $A>0$ and is strictly decreasing if $A=0$. We have $A\le4$ by $M\subset\{|c|\le2\}$. At threshold zero we also know $A\ge1/16$ by invariance of $|z|\le1/2$ for $|c|\le1/4$. For finite thresholds positivity follows already from a neighborhood of the attracting fixed point at zero.

On any interval with positive lower endpoint, (8) bounds all upper limits and supplies points approaching the limiting objective in every open subinterval. For $r\le\epsilon$ use the maximum of $W_N$ on $|y|=R\epsilon$, since $W_N$ is subharmonic by (4). The penalty is nonpositive there. Thus the centered objective on this part is at most $2A\log\epsilon+o(1)$ by the complex upper bound. For $A>0$ take $\epsilon$ sufficiently small to exclude this part altogether. For $A=0$, comparison with a fixed small positive $r$ in (8) excludes every fixed interval bounded away from zero. It follows that all maximizing choices converge to $A$. This applies on every convergent subsequence of thresholds in the compactified interval, proving (3) by continuity.

At an interior maximum the fiber is regular. Indeed a root of multiplicity $k\ge2$ has local solutions of the form $\sum_{j\ge0} a_j w^j$ with $w^k=y-y_0$, $a_1\ne0$, by inverting after taking a local $k$th root of a nonvanishing factor. Sum squared moduli over all determinations. The constant and linear terms in $y-y_0,\overline{y-y_0}$ are smooth, and the leading remaining term is
$$
                         k|a_1|^2 |y-y_0|^{2/k}.
$$
The error after these terms is $o(|y-y_0|^{2/k})$, by cancellation of terms whose exponents differ modulo $k$. Taking symmetric increments along the real line, roots of largest multiplicity give a strictly positive leading sum, while every simple root contributes only $O(|y-y_0|^2)$. This contradicts the maximum. Now differentiate $W_N(Rr)-2r$ on the inverse branches. The sum of the complex derivative terms is real by conjugation, giving (2) and its threshold version.

## 4. The whole circle and a stationary flux

This alternative uses the target modulus prescribed in advance. For fixed $s\ge0$, write $R$ as in §1 and choose any $y_N$ maximizing $W_N$ on $|y|=R$. Then
$$
       \sum_{Y(c)=y_N}\frac{y_N\bar c}{Y'(c)}
                     \ \in\mathbb R,\qquad
       \sum_{Y(c)=y_N}\frac{y_N\bar c}{Y'(c)}
                     \longrightarrow \mathcal A(s).                \tag{9}
$$
The angular symmetric increment excludes multiple roots just as in §3. The imaginary part vanishes by angular stationarity. To prove the second assertion consider the maximum on $|y|=Re^u$ as a function of $u$. It is convex by harmonic comparison with affine functions of $\log |y|$ on annuli. After centering by $\overline W_N(R)$ it tends locally uniformly to $2\mathcal A(s)u$. For the lower bound use the circle mean (7), and for the upper bound use the complex estimate following (7), both on any fixed compact range of positive radii after scaling. Twice the real part of the sum in (9) is a subgradient at zero by radial differentiation along the maximizing ray. Secants on either side give the result.

## 5. A single complex target controls every tested derivative

For fixed finite $s$ instead choose any $v_N$ maximizing
$$
                        W_N(Rv)-|v|^2,\qquad |v|\le8.
$$
Then $|v_N|^2\to\mathcal A(s)$ by the same circle argument, now with limiting objective $2\mathcal A(s)\log r-r^2$. The maximizing point is interior and nonzero eventually. With $y_N=R v_N$ put
$$
  s_c=\frac{y_N}{Y'(c)}\quad (Y(c)=y_N),\qquad
                L_N(z)=\frac{y_N}{y_N-Y(z)} .
$$
All roots here are simple by §3. Complex stationarity gives the exact equation $\sum \bar c\,s_c=|v_N|^2$. For every compactly supported continuously differentiable $f$ one has
$$
   \sum_{Y(c)=y_N}s_c f(c)
        =\int_{\mathbb C} L_N\,\bar\partial f\,dm
        \ \longrightarrow\ \int_{\text{threshold set}}\bar\partial f\,dm,
                 \qquad \bar\partial=(\partial_x+i\partial_y)/2 .     \tag{10}
$$
Here the set is the one in §1. The identity follows by integration by parts with small disks removed, since the residue of $L_N$ at $c$ is $-s_c$. For $f(c)=\bar c$ one can let a cutoff grow to infinity using $d>2$. More generally a fixed polynomial in $c,\bar c$ works for all sufficiently large $N$, by the growth at infinity and escape. To recover the moment of $c^j\bar c^k$, take $f=c^j\bar c^{k+1}/(k+1)$.

The estimate that permits the limit is local. Let $\nu=(Y/y_N)_*dm$. For all sufficiently small $r>0$, uniformly in large $N$, the circle comparison at $v_N$ and (4) give
$$
    2\int_0^{2r}\nu(B(1,t))\,\frac{dt}{t}
      = \operatorname{mean}_{|z|=2r}W_N(y_N(1+z))-W_N(y_N)
      \ \le\ 4|v_N|^2 r^2 .
$$
Indeed the penalty has that mean increment. Hence $\nu(B(1,r))\le C r^2$ and $m\{|L_N|>T\}\le C T^{-2}$ for large $T$. By (6) there is pointwise convergence almost everywhere to the threshold indicator. Integrate the tail estimate on bounded disks and use (5) outside to get convergence in $L^p(dm)$ for $1\le p<2$. For fixed polynomial weights on the exterior one can reserve as many initial factors as needed in (5) to obtain integrability, then use the remaining factors for convergence. This proves (10). Strong $L^2$ would already fail at a simple pole.


## 6. What the recurrence would still have to compute

At a real peak at threshold zero let $C(X)$ be the polynomial of degree less than $d$ interpolating $\bar c$ on the list. Then
$$
            [X^{d-1}]C=2^N\sum_{Y(c)=r_N}\frac{\bar c}{Y'(c)}
                     =2^N .
$$
The first equality is Lagrange interpolation, using the leading coefficient of $Y$. Replacing $\bar c$ by $c$ gives zero. There is a more subtle test involving the orbit itself. Differentiation gives
$$
 P_N'=Y+\sum_{j=1}^N\prod_{i=j}^{N-1}2P_i .
$$
On replacing $Y$ by $r$ the only term of degree $d-1$ in $2P_N'$ comes from $j=1$ and has coefficient $2^N$. Thus the analytic replacement $2P_N'(c)$ gives **exactly one** in (2) at **every** regular target. Equivalently $\sum_{Y(c)=r}P_N(c)$ has slope one. The recurrence supplies a witness to the leading coefficient but substituting it makes the stationary equation an identity.

For comparison use $Y=(c/b)^d$ with $0<b\le1$. Here $W=d b^2 r^{2/d}$ for $r\ge0$, and the positive real maximum with penalty $2r$ occurs at $r=b^{2d/(d-2)}\to b^2$. This is the normalized area of the limiting disk for every $b$. The maximum principle is a way of recovering an unknown area. An evaluation still needs a way to determine which conjugate pairing occurs and how its value changes with the target. Neither the low degree invariance nor the analytic replacement above does this.

[Exact checks](check_product_peak.py) include the stationary rule and the analytic replacement on small examples.
