# Opposite critical values and cancellation of two infinite energies

Informal proof for review, December 30, 2026. The logarithm in [LogDegrees](LogDegrees.md) has infinite mean Dirichlet energy. Conditional averages over the first $n$ signs have a precise logarithmic coefficient. The opposite-sign pairing has **absolutely integrable** energy even up to the boundary. We determine the combined value of that pairing and its interior term.

Write $f_c(z)=z^2+c$, $x_n(c)=f_c^n(0)$, $D=2^{n-1}$ for $n\ge1$, $dm=dA/\pi$, $G(c)=g_c(c)$ and $a=m(M)$. Use
$$
     c=\Psi(w^2),\qquad Z=Z_\sigma(w),\qquad t=1/w
$$
with the sign branches of [PairLog §2](PairLog.md#2-the-same-exterior-contribution-from-infinity). The signs are fair and independent. Define two holomorphic logarithms in $|t|<1$, vanishing at zero,
$$
        B_n^\pm(t,\sigma)=\log\big[t^{2D}(x_n(c)\pm Z)\big].
$$
There are no zeros in the punctured disk since $x_n$ and its negative escape while $Z$ stays bounded under the dynamics. In what follows derivatives of $B_n^\pm$ use the variable $t$.

In the interior take the probability $\mu_c$ on the dynamical Julia set and its parameter velocity $L$ as in [AtOne](AtOne.md#the-vertical-trace-and-the-angular-lift). Define
$$
  J_n=\int_M\int
       \Re\left(\frac{x_n'-L}{x_n-z}\,
                   \overline{\frac{x_n'+L}{x_n+z}}\right)d\mu_c(z)\,dm(c),
    \qquad
  I_n=\mathbb E_\sigma\int_{|t|<1}
             \Re\left((B_n^-)' \overline{(B_n^+)'}\right)dm(t).
$$
Then the scalar law is
$$
                     \boxed{2J_n+I_n=-4D\log 2 .}                   \tag{1}
$$
The source of the right side is a measure at the two critical marks. It persists even though the exceptional parameters have zero area.

## 1. A uniform local estimate for the moving denominators

On bounded parameter disks use the measure
$$
             dV=dm(c)d\mu_c(z).
$$
We use $L$ also on the exterior, where it is the parameter derivative of the branch $Z$ at fixed sign. For a smooth function $P(c,z)$ set $\partial_* P=\partial_c P+L\partial_z P$ with complex derivatives, and write $\bar\partial_*=\partial_{\bar c}+\bar L\partial_{\bar z}$. In a second derivative along the vector $(1,L)$ the coefficients of the vector are held fixed. If $QP(c)=\int P(c,z)d\mu_c(z)$, then
$$
    dd^c QP=\pi_{c*}\left(2
         \sum_{i,j} P_{i\bar j}\xi_i\bar\xi_j\,dV\right),
               \quad \xi=(1,L),\qquad dd^c h=\tfrac12(\Delta h)\,dm
                                                                    \tag{2}
$$
in the parameter plane. Here $i,j$ range over $c,z$, and $\pi_c$ projects to $c$.

Indeed in two variables take $T=(i/\pi)\partial\bar\partial g$, where $g(c,z)=g_c(z)$. The identity follows by multiplying the closed current by the complex Hessian of $P$ and integrating by parts, first with cutoffs beyond the bounded vertical support. The vertical slice mass is one. On $M$ the direction formula for the other coefficients of $T$ is exactly [the angular lift](AtOne.md#the-vertical-trace-and-the-angular-lift), by polarization. On the exterior it follows on each simply connected chart from $g_c(z)=\mathbb E\log|z-Z|$ by the zero divisor formula on graphs. This also proves that $L$ is locally square integrable for $V$, since the horizontal coefficient is a locally finite measure. In particular for any holomorphic polynomial $A$ the integrand on the right in (2) for $P=|A|^2$ is $2|\partial_* A|^2$.

Write $A_\pm=x_n\pm z$. We need the estimates, for $0<r<1$ on any fixed compact parameter disk,
$$
  \int_{|A_\pm|<r}|\partial_* A_\pm|^2 dV\lesssim_n r^2,\qquad
               V\{|A_\pm|<r\}\lesssim_n r^\alpha                 \tag{3}
$$
for some $0<\alpha\le1$. Constants may depend on the disk. Indeed under the invertible coordinate change $(c,z)\mapsto(c,u=A_\pm)$, the horizontal coefficient becomes $|\partial_* A_\pm|^2dV$. Equivalently wedge $T$ with the pullback of $dm(u)$. The resulting measure in the new variables is
$$
           dd^c_c\, g_c(x_n(c)-u)\,dm(u)
$$
by evenness of $g_c$ in the dynamical variable. Its mass in $c$ over a fixed compact disk is uniformly bounded for $|u|\le1$ by a smooth cutoff and continuity of $g$. This proves the first estimate. The second follows from the uniform dynamical small-ball bound $\mu_c(B(y,r))\lesssim r^\alpha$ by joint Hölder regularity and the circle formula.

The two $A_\pm$ cannot both approach zero on the support of $V$ in a fixed compact parameter disk. Otherwise a limit gives $x_n(c)=z=0$. But then $c$ is a superattracting center, and a small disk about zero is strictly trapped by $f_c^n$, uniformly for nearby parameters. Thus the Green function vanishes on a product neighborhood and this point is outside the support.

On $r/2\le |A_-|<r$ with $r$ small, the first estimate of (3) bounds the integral of $|\partial_* A_-/A_-|^2$ by a constant. There $|A_+|$ is bounded below and $\partial_* A_+=2x_n'-\partial_* A_-$. Hence the integral of $|\partial_* A_+/A_+|^2$ on the same annulus is $O_n(r^\alpha)$ by both estimates. Cauchy–Schwarz gives $O_n(r^{\alpha/2})$ for the integral of the absolute product. Sum over dyadic annuli and interchange the signs for the other singularity. This proves absolute convergence for $J_n$, including on any compact parameter disk in place of $M$.

It also proves the required exterior assertion near $|t|=1$. Indeed the double cover converts the squared gradients of the raw logarithms of $A_\pm$ to exactly twice the corresponding integrals in $c$ with respect to $V$, by conformal change of variables. The same works for the absolute product. The extra $2D/t$ in each logarithmic derivative is bounded near $|t|=1$. Products of one raw derivative with a bounded function remain integrable there. To see this directly, the exterior measure in $t$ of $|A_\pm|<r$ averaged in $\sigma$ is $O_n(r^\alpha)$ on a bounded annulus in $t$ away from zero, by the dynamical small-ball estimate at each $t$. Use Cauchy–Schwarz and the annular squared bound just proved. On every compact disk inside $|t|<1$ all the normalized logarithmic derivatives are uniformly bounded by compactness of the signs and nonvanishing. This proves absolute integrability for $I_n$.

## 2. The term on the critical marks

Define
$$
            V_n(c)=Q(\log|A_-|\log|A_+|)(c).
$$
The uniform small-ball bound and weak continuity of the slices give continuity of $V_n$, by cutting off the two logarithms. As measures in the parameter plane we have
$$
 \begin{split}
        dd^c V_n
        &=2D\log|2x_n(c)|\,d\mu_M(c)\\
        &\quad+\pi_{c*}\left(\Re\left(
                 \frac{\partial_* A_-}{A_-}
                 \overline{\frac{\partial_* A_+}{A_+}}\right)dV\right).
 \end{split}                                                       \tag{4}
$$

For the proof, in each factor use $\log\sqrt{|A_\pm|^2+\epsilon^2}$. Its $dd^c$ term in (2) before projection is
$$
           \frac{\epsilon^2}{(|A_\pm|^2+\epsilon^2)^2}
                          |\partial_* A_\pm|^2\,dV .
$$
The mixed product term tends in $L^1$ to the one in (4), by the absolute product bound and dominated convergence. The single-factor measures just displayed have uniformly bounded mass on compact disks by (3), are asymptotically concentrated on $A_\pm=0$ and project in the limit to
$$
      dd^c Q\log|A_\pm|=dd^c g_c(x_n(c))=D\,d\mu_M .
$$
The potential identity uses evenness and $g_c(f_c(z))=2g_c(z)$. The other factor on the graph $A_\pm=0$ is $\log|2x_n|$. It is bounded and continuous near the relevant part of the graph by the separation on the support proved above. Away from that graph the single-factor measures are $O(\epsilon^2)$ on compact sets outside any fixed tube, enough even for the possible $O(\log(1/\epsilon))$ size of the other factor. This proves (4).

The integral of $\log|2x_n|$ against $\mu_M$ is $\log2$. Indeed $x_n$ is monic and its zeros lie in $M$, where the logarithmic potential of $\mu_M$ is zero. Thus
$$
                     (dd^c V_n)(M)=2D\log2+J_n .                     \tag{5}
$$

## 3. Evaluation from the parameter exterior

At $G(c)=s>0$, the angular mean in the exterior coordinate satisfies, with $b_{n,j}^\pm=[t^j]B_n^\pm$,
$$
      \langle V_n\rangle_s
          =D^2s^2+\frac12\sum_{j\ge1}e^{-js}
                        \Re\mathbb E[b_{n,j}^-\overline{b_{n,j}^+}] .
$$
Indeed $|t|=e^{-s/2}$ and the two logarithms have real constant term $Ds$. On differentiating in $s$ the left side gives the mass of $dd^c V_n$ on $G\le s$ by Green's formula. The function is smooth in the exterior by the locally uniform analytic branches. One can justify Green's formula by convolution in the bounded interior, since (4) is a locally finite signed measure with no mass on this equipotential. After differentiation the series term is $-1/2$ times the pairing defining $I_n$ on $|t|<e^{-s/2}$, by the Dirichlet integral identity. Its limit exists by the **absolute integral** from §1. Absolute summability of the coefficient products is not needed. Letting $s\downarrow0$ gives $-I_n/2$ for (5), proving (1).

## 4. Averaging over the initial signs

For fixed tail $S^n\sigma$ the $2^n$ branches $Z_\tau$ obtained by varying the first $n$ signs are precisely the roots of $f_c^n(z)=Z_{S^n\sigma}$. Multiplying their normalizations and taking the logarithm with value zero at $t=0$ gives
$$
    \mathbb E[\ell_\sigma(t)\mid S^n\sigma]
              =2^{-n} B_n^-(t,S^n\sigma).
$$
The quadratic recursion also gives
$$
       B_n^-(t,\sigma)+B_n^+(t,\sigma)=B_{n+1}^-(t,S\sigma).
$$
Let $E_n(r)=\mathbb E\int_{|t|<r}|(B_n^-)'|^2dm(t)$ for $r<1$. The two signs give the same energy, so
$$
       \lim_{r\uparrow1}\big[E_{n+1}(r)-2E_n(r)\big]
               =2I_n=-8D\log2-4J_n .                                \tag{6}
$$
In particular, starting with $B_1^-(t,S\sigma)=2\ell_\sigma(t)$ and using [LogDegrees §5](LogDegrees.md#5-an-exact-logarithmic-coefficient-for-one-fixed-series),
$$
         E_n(r)\sim 2^{n+1}\log\frac1{1-r}.
$$
Taking conditional expectation over the first $n$ signs keeps precisely a fraction $2^{1-n}$ of the leading logarithmic coefficient. Equation (6) preserves the finite term lost in that comparison.

## 5. Where the first area term enters

Let $F_l^c$ be the monic dynamical Faber polynomials, so the inverse exterior map $\psi_c$ satisfies
$$
       \log\frac{\psi_c(u)-y}{u}=
                           -\sum_{l\ge1}F_l^c(y)\frac{u^{-l}}{l}.
$$
For $c\in M$ and $y$ in the filled set this holds for $|u|>1$. Write $A_{n,l}(c)=F_l^c(x_n(c))/l$. Then
$$
           J_n=\lim_{h\downarrow0}
                     \sum_{l\ge1}(-1)^l e^{-2lh}
                              \int_M |A_{n,l}'(c)|^2dm(c).          \tag{7}
$$
Here the summation precedes the limit.

For justification, replace $g$ in §1 by $\max(g,h)$ and take its complex Hessian $T_h$. Near $M$ the fiber of this current is given by the holomorphic graphs $z=\psi_c(e^{h+i\theta})$ with normalized angular law. Indeed the inverse continues to this circle for $G(c)<2h$ by the successive square roots, and the logarithmic potential of the image measure is $\max(g,h)$ by the exterior uniformization. Thus on these graphs the direction is given by the parameter derivative of $\psi_c(u)$ with $u$ fixed. Differentiate the Faber expansions for $y=x_n,-x_n$ at fixed $u$ of modulus $e^h$. Local uniform convergence including derivatives follows by first working on the circle of modulus $e^{h/2}$ for parameters sufficiently near the compact set $M$. Oddness of $\psi_c$ gives the sign $(-1)^l$ on replacing $y$ by $-y$. Parseval gives the sum on the right of (7) for the graph pairing.

The currents $T_h$ converge weakly to $T$ by uniform convergence of the potentials. Their pairings with smooth bounded forms on the part over $M$ converge because the trace measure of $T$ gives no mass over $\partial M$, by [AtOne](AtOne.md#the-vertical-trace-and-the-angular-lift) and the [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean). This follows by approximating the restriction with continuous cutoffs, using positivity to dominate all coefficients by trace measures. On these graphs both estimates in (3) are uniform in small $h$, by the same proof using $\max(g,h)$ and positivity of the horizontal coefficient also on a surrounding disk. The trapping neighborhoods have zero $T_h$ mass, uniformly. The annular bounds therefore allow the cutoff of the singular denominators to be removed uniformly. This proves (7).

Since $F_1^c(y)=y$, the first term in $J_1$ tends to $-a$. In particular
$$
      a=2\log2+\tfrac12 I_1+
                \lim_{h\downarrow0}\sum_{l\ge2}(-1)^l e^{-2lh}
                              \int_M |A_{1,l}'(c)|^2dm(c).           \tag{8}
$$
This is a finite signed pairing plus an Abel remainder. One must evaluate their combination independently to obtain the area.

## 6. What summing across time can select

The quadratic recursion gives $F_{2l}^c(y)=F_l^c(f_c(y))$ by adding the two logarithms at $y,-y$. In particular
$$
                    A_{n,l}=D A_{1,Dl}.
$$
Set $M_j=\int_M |A_{1,j}'|^2dm$, so $M_1=a$. Use a common cutoff $h>0$ and in each time-$n$ sum of (7) take the height $Dh$. For any finite set of scalar weights $q_n$ the resulting combination is
$$
   \sum_{j\ge1} e^{-2hj} M_j
       \sum_{n:\ 2^{n-1}\mid j} q_n\,4^{n-1}(-1)^{j/2^{n-1}}.      \tag{9}
$$
The coefficient after the common damping depends only on the exponent of two in $j$. In particular all odd modes have coefficient $-q_1$. This applies also to pointwise limits of these coefficients, since at each $j$ the sum uses only its dyadic divisors. Thus no such diagonal selection separates $M_1$ from all the higher odd terms. For instance $F_3^c(c)=c^3+3c^2/2$ has nonzero derivative on an open subset of the main component, so $M_3>0$. This observation concerns cancellation by coefficients alone. A relation among the actual $M_j$ or between those numbers and the mixed exterior terms could go beyond it.

There is a useful check on (9). If $q_n=2^{1-n}$ for $1\le n\le N$, the undamped coefficient is $-1$ for $2^N\nmid j$ and $2^N-1$ for $2^N\mid j$. Indeed the sum of $1+2+\cdots+2^{v-1}$ minus $2^v$ is $-1$ at valuation $v<N$. Thus this natural summation takes out powers of two, and it leaves **every** odd coefficient with its original weight.

## 7. Summing all the higher angular modes

There is an exact check using *both* remainders of (8). With $\zeta$ in the unit disk, write $c=\Psi(1/\zeta)$ and use the two-variable series of [TwoAngles](TwoAngles.md). Put
$$
    U_\ell(\zeta)=[x^\ell]U(\zeta,x)
           =\frac1{2\ell}-\frac12\zeta^\ell A_{1,\ell}(c),
       \qquad u_{j,\ell}=[\zeta^j]U_\ell .
$$
The constant coefficient of each $U_\ell$ is zero, by the defining equation of $G$ in [MarkContact](MarkContact.md#1-the-two-exterior-maps). All coefficients are real. For $h>0$ put
$$
     K_m(h)=\sum_{j,\ell\ge1}(-1)^\ell m e^{-2\ell h}\,u_{j,\ell}^2
                   \qquad(m=j\ \text{or}\ \ell).
$$
We prove
$$
        \boxed{\displaystyle
              \lim_{h\downarrow0} K_\ell(h)=-\frac{\log2}4,\qquad
              \lim_{h\downarrow0} K_j(h)=\frac18 I_1.}               \tag{10}
$$
Thus the two weights give different information on precisely the same coefficient table.

For $b$ a typical parameter landing and $\mu_{b,h}=dd_z^c\max(g_b,h)$ let
$$
           W(b,h)=\int\log|z-b|\log|z+b|\,d\mu_{b,h}(z).
$$
The same notation applies at $h=0$. With $R_b(z)=\Re(1/((z-b)\overline{(z+b)}))$, integration by parts in the dynamical plane gives
$$
         W(b,h)-W(b,0)
          = 2h\log|2b|+\int (h-g_b(z))_+ R_b(z)\,dm(z).
$$
Indeed the Laplacian of the product gives two point sources at $\pm b$, with $g_b(\pm b)=0$, and the indicated density, using $dd^c$ as in (2). One may smooth both logarithms as in §2. Their product has integrable singularities uniformly against either equipotential measure by the small-ball bound, and the mixed density is dominated by $1/(|z-b||z+b|)$. The marks stay uniformly separated since $0$ is interior to $M$.

Differentiation in $h>0$ replaces $(h-g_b)_+$ by $\mathbf1_{\{g_b<h\}}$. Its contribution tends to zero for $\mu_M$-almost every $b$, by [zero dynamical area at typical landings](AtOne.md#exact-evaluation-of-the-weighted-table). The integrals of the absolute kernel on the bounded level region are uniformly bounded by separation and local integrability. Since $\int\log|b|d\mu_M(b)=0$, the mean derivative therefore tends to $2\log2$.

On the other hand, for $\zeta$ uniform on the unit circle with $b=\Psi^*(1/\zeta)$, Parseval first in the dynamical angle and then in the parameter angle gives
$$
    \int W(b,h)d\mu_M(b)
           =h^2+\frac12\sum_{\ell\ge1}(-1)^\ell e^{-2\ell h}
                      \left(\ell^{-2}+4\sum_{j\ge1}u_{j,\ell}^2\right).
$$
Indeed the two log series on $|u|=e^h$ have constant term $h$ and respective analytic coefficients $-A_{1,\ell}$ and $-(-1)^\ell A_{1,\ell}$. Absolute convergence after one differentiation at positive $h$ follows from square summability in [TwoAngles §2](TwoAngles.md#2-the-limit-through-the-cut-rays). The derivative is $2h+\log(1+e^{-2h})-4K_\ell(h)$, proving the first limit in (10).

For each fixed $\ell$ the signed Laurent area of $A_{1,\ell}(\Psi)$ gives
$$
           M_\ell=\frac1\ell+4\sum_{j\ge1}(\ell-j)u_{j,\ell}^2 .      \tag{11}
$$
Indeed the polynomial $A_{1,\ell}$ on the parameter plane has its Dirichlet integral over $M$ given by integrating $\bar A_{1,\ell}\,dA_{1,\ell}/(2\pi i)$ on exterior parameter circles and decreasing the height to zero. Its Laurent expansion on the exterior is exactly $\zeta^{-\ell}(1/\ell-2U_\ell(\zeta))$. The finitely many positive powers of $1/\zeta$ bound the negative-weight tail by nonnegativity of the integral. In particular
$$
         \sum_j j u_{j,\ell}^2\le 1/(4\ell)+\ell\sum_j u_{j,\ell}^2,
$$
which suffices for absolute convergence after the damping for both series in (10).

Apply (11) to (7) at $n=1$. It gives
$$
               J_1=\lim_{h\downarrow0}
                  \big[-\log(1+e^{-2h})+4K_\ell(h)-4K_j(h)\big].
$$
By (1) and the first limit of (10), the second limit is exactly $I_1/8$. We may now use it to perform the summation in (8) with common damping. All terms $j u_{j,\ell}^2$ with $\ell\ge2$ cancel before removing the damping. The result for the two remainders together is
$$
 \begin{aligned}
    \tfrac12 I_1+\lim_{h\downarrow0}
               \sum_{\ell\ge2}(-1)^\ell e^{-2\ell h} M_\ell
      &=1-\log2+4\left(-\tfrac14\log2+\sum_j u_{j,1}^2\right)
                                         -4\sum_j j u_{j,1}^2\\
      &=1-2\log2-\sum_{j\ge1}(j-1)C_j^2,
 \end{aligned}
$$
where $C_j=[\zeta^j](\zeta\Psi(1/\zeta))$. This removes all higher modes exactly. The expression still contains the entire unknown parameter area through its first angular mode, so it does not give a second scalar equation for $a$.
