# Recovering component areas from the phases of a signed root sum

Informal proof for review, December 28, 2026. Write $dm=dA/\pi$, $a=m(M)$ for the normalized area of the Mandelbrot set and $a_p$ for the normalized area of the attracting components of exact period $p$. We use the [Lean proof of exceptional nullity](swarm/exceptional/ZeroExceptional.lean) to identify $\sum_p a_p=a$. The new limits below are paper arguments.

A single sequence $C_n$ of real algebraic numbers has a logarithmic sum giving $a$. Rotation by a primitive $q$th root selects the area from periods divisible by $q$. An arithmetic restriction gives **finite evaluations from high periods alone**, for example $3/8$ and $1/2$ in (4). These cancellations leave the unrestricted finite evaluation open.

## 1. The coefficients and the limits

Use $f_c(z)=z^2+c$, $P_j=f_c^j(c)$ and the spatial derivatives $D_j=(f_c^j)'(c)$. Set
$$
 S(t,c)=\sum_{j\ge0}\frac{t^j}{D_j(c)},\qquad
 L_n(c)=[t^n]\log S(t,c),\qquad
 C_n=-\sum_b\bar b\,\operatorname{Res}_{c=b}L_n(c).
 \tag{1}
$$
Here $n\ge1$, $D_0=1$ and $D_{j+1}=2P_jD_j$. All operations in (1) can be performed on finite series through degree $n$. The recursion for $L_n$ is in [CenterResidues (1)](CenterResidues.md). The sum uses centers $b$ of periods $p_b\mid n$, equivalently the distinct roots of $P_{n-1}$. Nonreal centers occur in conjugate pairs.

Let $H_b$ be the component with center $b$ and $g_b$ its inverse multiplier chart. Write $p=p_b$ in sums over $b$, and
$$
 g_b(v)=b+\sum_{k\ge1}u_{b,k}v^k,\qquad s_b=|u_{b,1}|.
$$
By [CenterResidues (4)](CenterResidues.md), $C_n=-\sum_{p_b\mid n}\bar b\,u_{b,n/p_b}$. This pairs one chart coefficient with its conjugated center. The positive series in that earlier argument uses squares of chart coefficients.

The following approximation is uniform in the angle.
$$
 \boxed{\displaystyle
 \sup_{\theta\in\mathbb R}
 \left|\sum_{1\le n<N}\left(1-\frac nN\right)
      \left(C_n-\frac1n\sum_{p\mid n}p\,a_p\right)\cos(n\theta)\right|
                  =o(\log N).}                                   \tag{2}
$$
The same result holds with weights $r^n$, summing over all $n\ge1$ and replacing $\log N$ by $\log(1/(1-r))$. In particular, for $|\tau|=1$,
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac1{\log N}
       \sum_{n<N}(1-n/N)\,C_n\,\Re(\tau^n)
       =\sum_{p:\,\tau^p=1}a_p.}                                 \tag{3}
$$
At $\tau=1$ this is the [collision root-sum limit](CollisionRoots.md). At a phase of infinite order the value is zero.

Define $C_n^{>J}$ by dropping every center of period at most $J$ in (1). Put $M_J=J!$ and use Euler's totient $\varphi$. For each fixed integer $k\ge1$,
$$
 \boxed{\displaystyle
 \lim_{J\to\infty}\frac{kM_J}{\varphi(M_J)}
 \lim_{N\to\infty}\frac1{\log N}
   \sum_{\substack{kj<N\\(j,M_J)=1}}(1-kj/N)C_{kj}^{>J}
                         =\sum_{p\mid k}p\,a_p .}                  \tag{4}
$$
Thus at $k=1$ the value is $3/8$ and at $k=2$ it is $1/2$, from $g_0(v)=v/2-v^2/4$ and $g_{-1}(v)=-1+v/4$. The order of the limits matters to the proof.

## 2. A series that removes the attracting cycle

Write $K=1/S$ first as a formal series. At an escaping parameter define $T=S$. On $H_b$ with multiplier $\lambda$ define
$$
                  T(t,c)=(1-t^p/\lambda)S(t,c).                   \tag{5}
$$
Take coefficients first and remove their singularities at the center. We claim that in both cases, for $|t|<1$ and $X=(1-|t|)^{-1}$,
$$
          T(t,c)\ne0,\qquad
          |[t^n]T|\le 2(n+1)^3,\qquad |T(t,c)|\le12X^4.           \tag{6}
$$

For the bound use the [cubic estimate](Cubic.md), proved in [CubicOrbit.lean](MandelbrotArea/CubicOrbit.lean). It gives $|1/D_j|\le(j+1)^3$ whenever there is no attracting cycle of period at most $j$. This includes all escaping parameters. For a component use the maximum principle **in the multiplier coordinate at each fixed coefficient**. The cancellation at $\lambda=0$ follows from [CenterResidues (5)](CenterResidues.md), or the [formal regularization in Lean](MandelbrotArea/TreeInverseRegular.lean). On the unit circle the continued chart takes values on the component boundary, where there is no attracting cycle. See [MultiplierSheets](MultiplierSheets.md) for the extension. Thus the cubic estimate bounds both terms of each coefficient on the unit circle. This proves the bounds in (6) even deep inside a component, where the uncorrected series typically has radius less than one.

The [inverse-tree identity](PreimageSeries.md) gives
$$
                 K_n(c)=[t^n]K
                  =\sum_{f_c^n(x)=0}\frac1{((f_c^n)'(x))^2}.       \tag{7}
$$
The squares are complex. For every escaping parameter or attracting noncenter there is a small disk about zero disjoint from all its strict forward images. For large times use escape or a trapping neighborhood of the attracting cycle avoiding zero, then shrink the disk for the remaining finitely many times. The same disk works in a neighborhood of the parameter. All inverse branches over it exist and their images are disjoint, even across different depths. Indeed an intersection across depths would give a return of the disk. They lie in a common bounded region by escape. Submean on squared absolute values of the inverse derivatives gives $\sum_n |K_n(c)|<\infty$, with locally bounded sums. Thus $K$ is holomorphic in the open $t$ disk and bounded there for each such parameter.

On the exterior $TK=1$ by the germ identity. On $H_b$ away from its center, $TK=1-t^p/\lambda$. Any zero of $T$ would have to occur at $\lambda=t^p$. The function $t\mapsto T(t,g_b(t^p))$ is holomorphic in the disk by the coefficient bounds and is one at zero. Away from its isolated zeros, $K(t,g_b(t^p))=0$ for $t\ne0$. By continuity this holds throughout the punctured disk, using local normal convergence of (7). Since the product $TK$ has a simple zero there in the variable $\lambda$, $T$ has none. Finally at the center,
$$
 T(t,b)=B_b(t)\frac{1-t^p/2}{1-t^p},\qquad
 B_b(t)=\sum_{j=0}^{p-1}\frac{t^j}{D_j(b)} .                       \tag{8}
$$
This is the specialization from [CenterResidues](CenterResidues.md). Nonvanishing in the open disk also follows by Hurwitz from parameters approaching $b$ since $T(0,b)=1$.

For use on the unit circle, $B_b$ has no zeros even on $|t|\le1$. Define
$$
 E(t,z)=\sum_{j<p}\frac{t^j}{D_j(b)(z-P_j(b))},\qquad
 \mathcal P h(z)=\sum_{f_b(x)=z}\frac{h(x)}{(2x)^2}.
$$
Partial fractions give $(I-t\mathcal P)E=B_b(t)/(z-b)$. Indeed $\mathcal P(1/z)=0$ and for $u\ne0$ the image of $1/(z-u)$ is $(1/(z-f_b(u))-1/(z-b))/(2u)$. If $B_b(t)=0$, integrate $|E|$ over $|z|<8$. By change of variables and $f_b^{-1}D(0,8)\subset D(0,4)$ the result is at most the integral over $|z|<4$. These integrals are finite, and vanishing on the intervening annulus contradicts the residue one at $z=b$.

## 3. A uniform logarithmic limit

Use the analytic logarithm of $T$ in $t$ vanishing at zero. For every fixed bounded parameter disk $B$ and every finite exponent $1\le h<\infty$ we have
$$
 \boxed{\displaystyle
 \left\|\log|T(t,\cdot)|+
          \sum_b\mathbf1_{H_b}\log|1-t^p|\right\|_{L^h(B,dm)}
                                      =o(\log X)\quad (|t|\to1).} \tag{9}
$$
There is no restriction on $\arg t$.

### Pointwise behavior

For each escaping parameter $S$ is entire in $t$ by double exponential escape. Boundedness of its reciprocal inside the disk excludes zeros on the unit circle.

For an attracting component, first fix $\tau$ with $\tau^p=1$. The zero-free functions $\lambda\mapsto 1/T(t,g_b(\lambda))$ are locally bounded as $t\to\tau$ from inside. On any fixed multiplier circle strictly inside the disk and of positive radius, use (7) and $1/T=K/(1-t^p/\lambda)$, then the maximum principle. By (8) their values at zero tend to zero. By normality and Hurwitz every subsequential limit vanishes identically.

To identify the order, fix a noncenter $c\in H_b$. Write $F=f_c^p$ and let $w=\lim_{l\to\infty}F^l(c)$, with $F'(w)=\lambda\ne0$. Use a Koenigs coordinate $\chi$ near $w$, so $\chi(w)=0$ and $\chi F=\lambda\chi$. Define its germ at $c$ by pulling back along sufficiently many iterates. Its derivative there is nonzero since no critical hit occurs. For $0\le j<p$ and large $l$,
$$
 \frac1{D_{lp+j}(c)}
  =\lambda^{-l}
    \frac{\chi'(\chi^{-1}(\lambda^l\chi(c)))}
         {\chi'(c)(f_c^j)'(\chi^{-1}(\lambda^l\chi(c)))}.
$$
The inverse used here is the one near $w$. The analytic fraction has a Taylor expansion in $\lambda^l$, giving
$$
       D_{lp+j}^{-1}=\alpha_j\lambda^{-l}+\beta_j+O_c(|\lambda|^l).
$$
Summing the geometric terms shows that $T$ continues meromorphically past the closed unit disk with at most simple poles where $t^p=1$. The vanishing of $1/T$ there forces each such pole. At all other points of the unit circle boundedness of $K$ excludes zeros of $T$. Thus $T(1-t^p)$ is holomorphic and nonzero on a neighborhood of the closed disk. The same conclusion at the center follows from (8). This proves pointwise boundedness of the expression inside the norm in (9) as $|t|\to1$ at every attracting and escaping parameter.

### Domination

On $B$ there is a nonnegative $Y$ with an exponential moment and an absolute $A$ such that
$$
 R_n(c)=\min(1,|P_0(c)|,\ldots,|P_{n-1}(c)|)
                         \ge e^{-Y(c)}(2n)^{-A}\quad(n\ge1)
$$
almost everywhere, by [OrbitMinimum (1)](OrbitMinimum.md) and immediate escape for $|c|>2$. All inverse branches of $f_c^n$ exist on the open disk of radius $R_n$ about zero by the critical-value list. For fixed $n$ their images are disjoint and lie in a fixed bounded region. The same submean argument as in (7) gives
$$
 |K_n|\le C_B R_n^{-2},\qquad
 \log^+|K(t,c)|\le C_B(1+\log X)+2Y(c).
$$
Off $M$ this bounds $\log^-|T|$. On a component we have
$$
 \log^-|T|\le \log^+|K|+\log^-|\lambda-t^p|.
$$
Here $\log^\pm u=\max(0,\pm\log u)$. Each fixed power of the last term has bounded disk integral in $\lambda$, uniformly in the translation. Use $|g_b'|\le C s_b$ from the [common chart bound](PeriodTrace.md#2-all-the-weak-multipliers-together) and $\sum_b s_b^2\le\sum_p a_p$ to sum after changing variables. Together with (6) and $1-|t|\le|1-t^p|\le2$, this bounds the expression in (9) divided by $\log X$ in every finite $L^h$ for $X\ge2$. Use a larger exponent and pointwise convergence to zero after division to prove (9), since the remaining exceptional set is null. The same limit holds with $-\log|K|$ in place of $\log|T|$ since on components the extra term $\log|1-t^p/\lambda|$ is uniformly bounded in each of these norms.

## 4. A bounded error from all the charts together

Set $Z_n(c)=[t^n]\log T(t,c)$. For escaping and attracting parameters,
$$
 Z_n(c)=\frac1n
      \sum_{\substack{f_c^n(x)=x\\ |(f_c^n)'(x)|>1}}
                     \frac1{(f_c^n)'(x)},\qquad
 \boxed{\displaystyle |Z_n(c)|\le C\log(2n).}                      \tag{10}
$$
The sum includes points of shorter cycles fixed by the iterate. The formula follows from [CenterResidues (16)](CenterResidues.md) by removing the attracting cycle, with continuity at a center. To bound the signed sum use (6) on $|t|=n/(n+1)$. The real part of $\log T$ has mean zero and upper bound $\log 12+4\log(n+1)$. Its mean absolute value is at most twice this upper bound. Extract the $n$th Fourier coefficient and use $(1+1/n)^n\le e$.

For each fixed $c$ the continuation in §3 gives, for some $\eta_c>0$,
$$
 Z_n(c)=
 \begin{cases}
  \mathbf1_{p\mid n}\,p/n+O_c(e^{-\eta_c n}) & c\in H_b,\\
  O_c(e^{-\eta_c n}) & c\notin M .
 \end{cases}
$$
This follows by taking the logarithm of the nonvanishing analytic factor on a slightly larger disk. Neither the exponential rate nor its prefactor is assumed uniform in $c$.

For the centered disk $B=D(0,R)$ with $R>2$ we get exactly
$$
 \begin{aligned}
 C_n&=\int_B Z_n\,dm+e_n,\\
 e_n&=\sum_{p_b\mid n}\ \sum_{j\ge1}
             (1+j/m)\bar u_{b,j}u_{b,j+m},\qquad m=n/p_b,\\
 &\hspace{10mm}\sum_{n\ge1}|e_n|<\infty .                          \tag{11}
 \end{aligned}
$$
Indeed $Z_n=L_n$ except on the finitely many components with $p_b\mid n$, where $Z_n=L_n-1/(m\lambda^m)$. This cancels all principal parts. Integrate each piece with the boundary primitive $\bar c Z_n(c)\,dc/(2\pi i)$. The outer boundary contributes zero since $L_n$ tends to zero at infinity. To avoid any issue with touching components or cusps first cut at $|\lambda|=r<1$ for each relevant component, using $L_n$ outside these cuts. The change in the total integral tends to zero as $r\uparrow1$, since the discarded subtraction is bounded in each thin annulus. The net inner boundary contribution at the limit is
$$
  -\frac1{2\pi i m}\oint_{|v|=1}
         \overline{g_b(v)}\,v^{-m}g_b'(v)\,dv
     =-\bar b u_{b,m}-\sum_{j\ge1}(1+j/m)\bar u_{b,j}u_{b,j+m}.
$$
By the [extended derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together), $|u_{b,j}|\le C s_b R_0^{-j}$ with a common $R_0>1$. Summing the absolute correction over $j,m$ costs at most $C' s_b^2$. This proves (11). In particular $C_n=o(\log n)$ by (10) and dominated convergence.

Now integrate (9) and use (10) to exchange the interior power series with the integral. The correction from (11) is bounded. Expanding $-\log|1-t^p|$ gives precisely the Abel version of (2). One also gets
$$
                       \sum_{1\le n<N} C_n^2=o((\log N)^2).
$$
Indeed the comparison coefficients $n^{-1}\sum_{p\mid n}p a_p$ have $\ell^2$ norm at most $\sqrt{\zeta(2)}\sum_p a_p$, by the triangle inequality applied one period at a time. Use Parseval on the difference at $r=\exp(-1/N)$, where $r^n\ge1/e$ through $n=N$.

## 5. Finite cutoffs and the arithmetic restriction

In the Abel version of (2), set $r=\exp(-1/N)$. Convolve in the angle with the periodic kernel whose Fourier coefficients are
$$
                   m_n=(1-|n|/N)_+\exp(|n|/N).
$$
Its $L^1$ norm is bounded uniformly. Its absolute value is $O(N)$ by direct summation. Also $\sum_n|\Delta^2m_n|=O(1/N)$ by the bounded first derivatives and piecewise bounded second derivatives of the rescaled profile. Multiplying by $(1-e^{i\theta})^2$ thus gives the alternative bound $O(1/(N\theta^2))$ on the kernel when $0<|\theta|\le\pi$. Integrate using the two bounds to get (2). The same proof works for any even, continuous, compactly supported cutoff equal to one at zero with piecewise bounded first and second derivatives on finitely many intervals. We do not assert a sharp cutoff.

At a fixed phase $\tau$, the comparison term in (2) gives, for each $p$, a harmonic sum with weights $(1-pj/N)_+\Re(\tau^{pj})$ at index $j$. Dividing by $\log N$, it tends to one for $\tau^p=1$ and to zero otherwise, by summation by parts. The ratios are uniformly bounded, so summation against the $a_p$ proves (3).

For (4), with $J$ fixed, the restriction on $n=kj$ is even and periodic modulo $kM_J$. Its indicator is a finite linear combination of cosines. Deleting the finitely many periods through $J$ costs $O_J(1)$ before logarithmic normalization by the geometric Taylor estimate in §4. For a given $p$, the comparison term contributes its area times the logarithmic density in $l$ of
$$
             k\mid pl,\qquad (pl/k,M_J)=1 .
$$
Put $d=(p,k)$. The density is zero if $(p/d,M_J)>1$. Otherwise it is $(d/k)\varphi(M_J)/M_J$, since $l$ must be a multiple of $k/d$ with quotient prime to $M_J$. For a periodic set its ordinary density equals its logarithmic density, unchanged by the triangular cutoff. Thus after the inner limit and its prefactor the result is exactly
$$
            \sum_{p:\,(p/(p,k),M_J)=1}(p,k)a_p .
$$
Domination by $k a_p$ gives (4). The proof also works with the Abel weights $r^{kj}$ and logarithmic normalization.

For example, after the high-period restriction, subtracting the $k=1$ expression from the $k=2$ expression gives exactly $1/8$ in the limit. More generally finite divisor inversion recovers $k a_k$ from (4). The unrestricted sum in (3) needs additional information about the full sequence.

## 6. What happens before and after taking logarithms

There is also an actual product and an actual sum of simple fractions, with absolute convergence for every interior $t$. Put $d_b=D_{p-1}(b)$ and $A_b=P_{p-1}'(b)$, where the last derivative uses the parameter. Thus $A_b=d_b B_b(1)$ and $u_{b,1}=1/(2d_b A_b)$. The two representations are
$$
 \begin{aligned}
 K(t,c)&=\prod_b\frac{c-g_b(t^p)}{c-b}
       =1+\sum_b\frac{\rho_b(t)}{c-b},\\
 \rho_b(t)&=-\frac{t^p(1-t^p)}{d_b A_b B_b(t)(2-t^p)} .             \tag{12}
 \end{aligned}
$$
The formal formulas follow from [CenterResidues](CenterResidues.md) and [PreimageSeries](PreimageSeries.md). For the product compare logarithms in the parameter field. The coefficient of $t^n$ in the negative logarithm of a factor at $b$ has the same principal part as $1/(m\lambda^m)$ when $n=pm$, and is regular there if $p\nmid n$. Indeed the factor divided by $1-t^p/\lambda$ extends as a unit near the center at $t=0$ by taking a divided difference of $g_b$. The coefficients vanish at infinity. For the simple fractions use $K=(1-t^p/\lambda)/T$ and (8). An [integer polynomial check](check_orbit_phase.py) verifies the reciprocal residues simultaneously at all centers through depth ten.

For convergence the added input is [OrbitMinimum (27)](OrbitMinimum.md). For each $0<\eta<2$ it gives
$$
          \sum_b(2p)^{-C_\eta}|d_b|^{-\eta}|A_b|^{-2}<\infty .
$$
Since $|d_b|\le4^{p-1}$ this bounds $\sum_{p_b=p}|A_b|^{-2}$ by $C_\epsilon e^{\epsilon p}$ for every $\epsilon>0$. Also $|B_b(t)|\le p^4$ for $|t|\le1$ by the cubic estimate up to $p-1$. Apply Harnack to $4\log p-\log|B_b|$, nonnegative harmonic with value $4\log p$ at zero. On every fixed disk $|t|\le r<1$ this gives $1/|B_b(t)|\le p^{C_r}$. Consequently, with $r_{b,n}=[t^n]\rho_b$,
$$
 \sum_b r^p s_b<\infty,\qquad
 \sum_{b,n}r^n|r_{b,n}|<\infty                                    \tag{13}
$$
by $1/(d_b A_b)=B_b(1)/A_b^2$ and Cauchy at an intermediate radius.

Now $|g_b(t^p)-b|\le C s_b r^p$. Both sums of the absolute differences from the constant terms in (12), with suprema over $|t|\le r$, are in local parameter $L^h$ for $1\le h<2$, by local integrability of $|c-b|^{-h}$. For the product this refers to the deviations of its individual factors from one. This proves convergence almost everywhere, locally uniform in $t$ by a countable exhaustion. It is normal off the closure of the centers. Taylor comparison proves (12).

The endpoint loses absolute summability in (13). In fact
$$
             \sum_b \rho_b(t)=-t/2,\qquad
             \rho_b(1)=0,\qquad \rho'_b(1)=p/A_b^2.               \tag{14}
$$
The sum follows at infinity, since $D_j$ has degree $2^j-1$ and only $1/D_1$ contributes at order $c^{-1}$. Each fixed $\rho_b$ is regular on a neighborhood of the closed disk by §2. Thus $\sum_n\sum_b r_{b,n}=-1/2$ and $\sum_b\sum_n r_{b,n}=0$. Exchanging the two sums at one would erase a nonzero contribution from periods tending to infinity.

Finally the logarithm of the modulus of the product is absolutely summable in local $L^1$ at fixed $t$. For $|u|,|v|\le2$ the integral of $|\log|c-u|-\log|c-v||$ on a bounded disk is at most a constant times $|u-v|$, by integrating the gradient on a segment. Apply (9) for $-\log|K|$ and $\Delta\log|c-u|=2\pi\delta_u$. For any compactly supported $C^2$ test function $\phi$ we obtain
$$
 \lim_{r\uparrow1}
    \frac{\sum_b\big(\phi(b)-\phi(g_b((r\tau)^p))\big)}
         {\log(1/(1-r))}
     =\frac12\sum_{b:\,\tau^p=1}\int_{H_b}\Delta\phi\,dm .        \tag{15}
$$
For $\phi=|c|^2$ near $M$ this gives twice the right side of (3). The quadratic remainder in linearizing the numerator about the centers is uniformly bounded by $C\sum_b s_b^2$. This explains the single conjugate in (1) and gives another derivation of the radial result. It leaves precisely the signed interaction with that conjugate to evaluate.
