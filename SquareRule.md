# Removing the square root before interpolation

31 December 2026. Informal continuation of [CenterRules](CenterRules.md). We keep a single common block of length $M$, chosen periods $\mathcal P\subseteq\{p:p\mid M\}$, $x_n=f_c^n(0)$, $dm=dA/\pi$, and $H_p$ the exact period-$p$ attracting locus. We obtain an error in **absolute** mean and the full order of interpolation at the centers with a polynomial time horizon.

For integers
$$
       k\ge2,\qquad N\ge k,\qquad
       M\mid D,\qquad D\ge M(N k^2+1)+3
$$
we specify rational polynomials $Z_p$ below. Write
$$
       X_i=x_{Mi},\qquad
       F=x_D-10,\qquad
       T=(10-X_{Nk^2+1})\sum_{p\in\mathcal P} Z_p,\qquad
       R=-T/F .
$$
There are absolute constants $C,B>0$ and $0<\theta<1$ with
$$
 \boxed{\begin{aligned}
    R(c)&\equiv\mathbf1_{p_b\in\mathcal P}\pmod{(c-b)^k}
                                    &&(x_M(b)=0),\\
    \left\|R-\mathbf1_{\bigcup_{p\in\mathcal P}H_p}\right\|_{L^1(\mathbb C,dm)}
        &\le C(2M)^B/k,\\
    \left|\sum_{x_D(\alpha)=10}\bar\alpha\,\frac{T(\alpha)}{x'_D(\alpha)}
                    -\sum_{p\in\mathcal P}m(H_p)\right|
        &\le C\theta^k+C(2M)^B/N .
 \end{aligned}}                                                    \tag{1}
$$
Here $p_b$ is the least period of zero. The times of the iterates are polynomial for $N=k$ and minimal $D$. The **degrees** are exponential in those times. The degree of $T$ is bounded by $3\deg X_{Nk^2+1}$ independent of the last depth $D$. The exact rational rule of CenterRules (2) holds with $J=k$. No tail estimate in the periods or evaluation of the conjugate pairing is implicit.

## 1. The observations and shifts

For each period $p\mid M$ take a multiplier $v$ from the exact period-$p$ multiplier polynomial, once per cycle, and put $\lambda=v^{M/p}$. Define
$$
 \begin{aligned}
   Q_k(z)&=1-\frac{\sum_{j=1}^{k-1}(k-j)^2z^j}{\sum_{j=1}^{k-1}(k-j)^2},
       \qquad Y_i=\frac{X_{i+1}^2-X_i^2}{X_1^2},\\
   1-\prod_{d=1}^k Q_k(\lambda^{-Nd} t)
       &=\sum_{j=1}^{k^2} e_j(\lambda)t^j,\qquad
      Z_p=\sum_{v\in\mathcal C_p(c)}\sum_{j=1}^{k^2}e_j(\lambda)Y_{Nj}.
 \end{aligned}                                                    \tag{2}
$$
Since $X_1$ divides each positive $X_i$, the $Y_i$ are polynomials. In fact $X_1^i\mid Y_i$ by the difference identity of CenterRules §2.

On the attracting chart $g(v)$ let $h_v,I_v$ be as in [CriticalFilter §3](CriticalFilter.md), so
$$
              h_v(s)^2=I_v(vs)-I_v(v),\qquad
                 h_v(\lambda^i)=X_i(g(v)).
$$
The functions $I_v$ are univalent into the disk of radius two. Define
$$
       Y(v,s)=\frac{h_v(\lambda s)^2-h_v(s)^2}{h_v(\lambda)^2}
             =\sum_{\ell\ge1}a_\ell(v)s^\ell,\qquad
       a_\ell(v)=\frac{(\lambda^\ell-1)v^\ell[s^\ell]I_v(s)}
                             {x_M(g(v))^2}.                         \tag{3}
$$
We have $Y_i(g(v))=Y(v,\lambda^i)$ and $Y(v,1)=1$. For the removable continuation at zero and uniform bounds use the equivalent expression
$$
    Y(v,s)=
      \frac{(1-\lambda s)R_v(v\lambda s)^2-(1-s)R_v(vs)^2}
           {(1-\lambda)R_v(v\lambda)^2}.
$$
Thus $Y(0,s)=s$, and $a_\ell(v)$ vanishes to order at least $\ell-1$ at zero. For each fixed $r<1$ the function is uniformly bounded on $|v|\le r$, $|s|\le r_1<1/r$ by the divided difference bounds of CriticalFilter.

The attracting contribution to $Z_p$ is
$$
           1-\sum_{\ell>k}a_\ell(v)
                   \prod_{d=1}^k Q_k(\lambda^{N(\ell-d)}).          \tag{4}
$$
Indeed on the first $k$ modes the product vanishes by $Q_k(1)=0$. For the others the expression is holomorphic and converges normally on compact subdisks. For example on $|v|\le r$ the product is bounded by $\prod_{j\ge1}(1+r^j)$ since $|1-Q_k(z)|\le |z|$ on the unit disk. The tail is $O(r_1^{-k})$ for any fixed $1<r_1<1/r$, and is exactly divisible by $v^k$.

This removes the only candidate poles of the rational trace over multipliers. Thus $Z_p$ is a polynomial over $\mathbb Q$. At infinity its degree is at most $2\deg X_{Nk^2+1}$ since all multipliers grow in modulus. At a center $b$ of $x_M$ all nonzero multiplier terms vanish through order $N-1$ by divisibility of $Y_{Nj}$. The simple vanishing multiplier occurs precisely for $p=p_b$. Since $N\ge k$ and the two marks in $(10-X_{Nk^2+1})/(10-x_D)$ agree through the same order, this proves the first assertion of (1).


For $N>k$ we also get the first omitted term at the selected center in the multiplier coordinate,
$$
        R(g(v))=1-\frac{\binom{2k}k}{4^k(k+1)}v^k+O(v^{k+1}).
$$
Indeed $vY(v,z/v)$ converges on compact $z$ subdisks to $z R_0(z)^2=2(1-\sqrt{1-z})$ by [CriticalFilter (5)](CriticalFilter.md). Thus $[v^{\ell-1}]a_\ell(v)=[z^\ell]2(1-\sqrt{1-z})$. In (4) the only contribution of degree $k$ is from $\ell=k+1$, and the other cycles and terminal ratio are exact through degree $k$.

On a fixed reflected contour $|v|=r<1$ sufficiently near one, the terminal ratio differs from one by $O(r^{Nk^2})$ from the two evaluations of $h_v$. The entire attracting term times that ratio is analytic in the multiplier disk and bounded there for fixed finite data, using (2) directly near the circle. By the reflected integral estimate in [OneExterior §3](OneExterior.md), its signed integral differs from $m(U)$ by $O(s_U^2\theta^k)$ on each component $U$, where $s_U=|g'_U(0)|$. This part of the signed estimate has no loss in $M$ or $N$.

## 2. Why the average of shifts helps

For all $k\ge2$,
$$
                        \|Q_k\|_{\overline{\mathbb D}}\le1+C/k.     \tag{5}
$$
To prove this compare with $A(t)=3\int_0^1(1-x)^2 e^{itx}\,dx$. For real $t$, $|1-A(t)|\le1$. In fact for $t>0$ the expression $t^6(2\Re A-|A|^2)/3$ equals
$$
        t^4-4t^3\sin t-12t^2\cos t+24t\sin t-24(1-\cos t).
$$
It vanishes at zero and its derivative is $4t^3(1-\cos t)$. For $|\alpha|\le\pi$ approximate the weight on the $k$ equal subintervals by its values at their right endpoints, with $L^1$ error $O(1/k)$. Integrating the exponential on each interval gives
$$
     A(k\alpha)=b(\alpha)\frac3k
        \sum_{j=1}^{k-1}(1-j/k)^2 e^{ij\alpha}+O(1/k),
     \qquad b(\alpha)=\int_0^1e^{-i\alpha s}\,ds .
$$
Here $|b|\ge2/\pi$, $|1-b|\le|\alpha|$ and $|A(t)|\le C/(1+|t|)$. Hence replacing $b$ by one costs $O(1/k)$ uniformly. Normalizing the finite average changes it by $O(1/k)$ too. The maximum principle proves (5).

For $w=|\lambda|>1$, use Parseval on $|t|=w^N$ in (2). Every argument of $Q_k$ is in the closed disk, so the full product has norm $O(1)$ by (5). Hence
$$
 \sum_j |e_j(\lambda)|^2 w^{2Nj}\le C,\qquad
 \sum_j |e_j(\lambda)|\le C B_N(w),\qquad
 B_N(w)=\frac{w^{-N}}{\sqrt{1-w^{-2N}}}.                            \tag{6}
$$
The last bound is Cauchy–Schwarz. For a fixed small $\eta_0>0$, $\int_1^{1+\eta_0}B_N(w)w\,dw\lesssim 1/N$ by $u=N\log w$. Also for $0<\eta\le\eta_0$, $N\eta\ge1$, $B_N(1+\eta)\lesssim e^{-cN\eta}$. We will use that $B_N$ is decreasing and has a power series in $1/w$ with nonnegative coefficients.

## 3. A collar estimate for all block lengths

There is an absolute $\eta_*>0$ so small that for $\eta=\eta_*/M^2$,
$$
     \sum_{U:p_U=p}\ \sup_{1/2\le|v|\le1+\eta}
           \frac{|g'_U(v)|^2}{|x_M(g_U(v))|^2}\le C(2M)^B.         \tag{7}
$$
In particular we use a single horizon $M$ even at the shorter periods.

For each chart, $x_M(g_U(v))/v$ is holomorphic and nonzero on $|v|<1+4\eta$. At zero its modulus is
$$
       \frac{1}{2|(f_{b_U}^{p-1})'(b_U)|}\gtrsim 4^{-p}.
$$
Indeed $x_M=x_p+O(x_p^2)$ and we have the center derivative formula. Another zero would give a finite critical orbit of size at most $M$. If $v\ne1$ is nonzero, the marked cycle has exact period $p$ and is repelling in that case. Its multiplier must have $\log|v|>p^2/(64\pi^2(M+p-1)^2)$ by [PhaseCusps (2)](PhaseCusps.md), impossible for small enough $\eta_*$. A hyperbolic center has no indifferent cycles.

The marked critical orbit through time $M$ is uniformly bounded on that disk. Indeed [WeakEscape (6)](WeakEscape.md) gives $G(g_U(v))\le C2^{p-p/\sqrt{4\eta}}$, which is at most $C 2^{-2M}$ for small $\eta_*$. The parameter is bounded by the common chart estimates. A mark exceeding a sufficiently large fixed bound by time $M$ would force $G$ larger by elementary escape. The maximum principle therefore bounds the divided function above. Applying Harnack to the logarithm of a sufficiently large constant divided by its modulus gives
$$
              |x_M(g_U(v))|\ge c e^{-C M^3}
                         \quad(1/4\le|v|\le1+3\eta).
$$
Indeed the Harnack factor is $O(1/\eta)$ and the value at zero is $O(p)$.

Submean on disks of radius $\eta$ bounds the supremum in (7) by $C\eta^{-2}$ times the corresponding area integral over this larger annulus. Change variables by the charts. Their valences are uniformly bounded, with $O(p)$ overlap of the images by [OneExterior §5](OneExterior.md). Thus the full cost is at most
$$
      C p\eta^{-2}\int_{\{|c|\le16,\ |x_M(c)|\ge c_0e^{-C M^3}\}}
                                  |x_M(c)|^{-2}\,dm(c).
$$
The integral is polynomially bounded by [WeakSquare (2)](WeakSquare.md) on $O(1+M^3)$ dyadic levels inside $|c|\le2$, and by $|x_M|\ge|c|$ outside. This proves (7).

## 4. Absolute error on the attracting part

For $|v|\le1/2$ the error of (4) is uniformly exponentially small. In the remaining disk the bound (5) makes the product in (4) at most $C$. The univalent function $I_v$ has image in the disk of radius two, so
$$
                \sum_{\ell\ge1}\ell\,|[s^\ell]I_v(s)|^2\le4 .
$$
Apply Cauchy–Schwarz to (3) and (4). Writing $r=|v|$, the absolute error before the terminal ratio is at most
$$
     \frac{C}{|x_M(g(v))|^2}
        \left(\sum_{\ell>k}\frac{r^{2\ell}}\ell\right)^{1/2}
           \le\frac{C\,r^k}{|x_M(g(v))|^2\sqrt{k(1-r^2)}}.
$$
The radial integral of $r^k/\sqrt{k(1-r^2)}$ is $O(1/k)$ by $r^k\le e^{-k(1-r)}$. Use (7) and sum over $p\mid M$. This proves the asserted power bound for the attracting error.

Multiplication by the terminal ratio is harmless. The ratio is bounded by $3/2$ on the attracting component. Its difference from one is bounded by $C |v|^{Nk^2}$ by the two marks in the Koenigs disk, using Cauchy if $|v|^{Nk^2}\le1/2$ and the absolute bound otherwise. Integrating $|v|^{Nk^2}$ against $|g'_U|^2$ costs $O(s_U^2/(Nk^2))$. This completes the absolute estimate on the attracting terms.

## 5. Repellers and the target disks

On $|c|\le16$ and all the indicated positive times $i\le Nk^2$, write $L=(10-X_{Nk^2+1})/(10-x_D)$. Then
$$
       |Y_i L|\ \le C \min\left(e^{C_1 M},|x_M|^{-2}\right)
                                      (1+|x_D-10|^{-1}).            \tag{8}
$$
The estimate using $|x_M|^{-2}$ follows by reverse escape, since the three factors in the numerator all use marks at most $D-3$. To get the other one it suffices to treat $|x_M|\le e^{-C_2 M}$ for large enough $C_2$. Then all earlier marks are bounded in modulus by four and $f_c^M$ maps $|z|\le2|x_M|$ into itself. Indeed differences after the first critical step are bounded by $|z|^2$ and grow by at most nine per step while below one. This proves the refined bound and in particular excludes such small $|x_M|$ from the exterior.

On $|x_D-10|<2$ every cycle is repelling, and the sum
$$
             S(c)=\sum_{p\in\mathcal P}\sum_{v\in\mathcal C_p(c)}
                            |x_M|^{-2} B_N(|v|^{M/p})
$$
is subharmonic there. Indeed the marked phase labels are locally analytic by simplicity of the periodic equation and the positive series in (6) gives a locally convergent sum of absolute values of holomorphic functions. The disjoint inverse target disks of [OneExterior §4](OneExterior.md) have an especially useful consequence,
$$
             \int_{|x_D-10|<1}\frac{S(c)}{|x_D-10|}\,dm(c)
                   \le C\int_{|x_D-10|<3/2} S(c)\,dm(c).
$$
Apply submean to $S(\chi(w))|\chi'(w)|^2$ in each inverse branch. This works termwise with the absolute-value expansion, then integrate $1/|w-10|$ on the unit disk. Thus the singular contribution of (8) only costs a nonsingular integral, at parameters where the exponential bound on $1/|x_M|$ also holds.

In (8) write $W=\min(e^{C_1M},|x_M|^{-2})$. Its integral on $|c|\le16$ is polynomial in $M$ by [WeakSquare (2)](WeakSquare.md) on $O(M)$ dyadic levels and the bottom sublevel. On the exterior $W=|x_M|^{-2}$. After the preceding submean estimate, split by the size of the repelling multipliers.

* For $|v|\ge1+\eta_0$ with fixed small $\eta_0>0$, we have $B_N(|v|^{M/p})\le C|v|^{-2}/N$ since $N\ge2$ and $N(1+\eta_0)^{2-N}$ is bounded. The strong repeller estimate [PeriodTrace (2)](PeriodTrace.md), divided by $p$ for cycles, bounds the sum for this period by $Cp/N$.
* In $1+\eta\le |v|\le 1+\eta_0$, the packing bound of OneExterior §5 counts $O(p)$ such cycles per parameter, off a null set. Now $B_N(|v|^{M/p})\le C/(N\log|v|)\le CM^2/N$. In these two ranges integrate against $W$.
* For $1<|v|<1+\eta$ change variables in the extended charts, which account for all the multipliers with multiplicity by OneExterior §5. By (6) and (7) the nonsingular integral of their contributions is at most
$$
    C\sum_{p\in\mathcal P}\sum_{U:p_U=p}
          \int_{1<|v|<1+\eta} B_N(|v|)
              \frac{|g'_U(v)|^2}{|x_M(g_U(v))|^2}\,dm(v)
                         \ \lesssim\ (2M)^B/N .
$$
No inverse square is integrated through a center.

Outside $|c|=16$ reverse escape gives $|x_j|\le2|x_D|^{2^{j-D}}$ for $1\le j\le D$, using growth by at least the square divided by two. Each product $Y_i L$ is bounded by $C|x_M|^{-2}\le C|c|^{-2}$. Every periodic phase has modulus at least $\sqrt{|c|/2}$, since the largest phase has modulus at most $(1+\sqrt{1+4|c|})/2$. Thus $|\lambda|\ge |c|^{M/2}$ and summing $O(2^M)$ terms of size $O(|c|^{-2-NM/2})$ gives exponentially small integral even for $N=2$. This proves the repeller estimate on the whole plane.

Combining with §4 proves the middle line of (1), and with the last assertion of §1 gives the signed estimate by Green's formula as in OneExterior §7. All the roots of $F$ are simple and exterior. The degree gap also proves the rational test by summing residues as in CenterRules §2.

The improvement concerns accuracy and the interpolation order. For example one can now use the rational approximation of CenterRules (12) with $J=k$ at these times. Its $1/z$ coefficient is still the truncated sum of component areas, and the improved bounds alone do not evaluate it.
