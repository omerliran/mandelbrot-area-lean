# Relative asymptotics and extracting the area from three sparse coefficients

Informal mathematics, December 27, 2026. In [Rates](Rates.md) the exact exponential rate for the ratio $R_{n,k}$ has endpoint $1-a$ at $k=n$, where $a=|M|/\pi$. Here we recover $a$ directly from the **other** end $k/n\to0$. Section 5 needs three diagonal entries at each $k$. Section 6 uses only the asymptotic expansion of the rate at zero. Neither procedure is a finite arithmetic expression.

With normalized area $dm=dA/\pi$ and inverse exterior map $\Psi$, use the kernels in [ExteriorTrace](ExteriorTrace.md),
$$
 \begin{aligned}
 Z(s)&=\Psi(1/s),\qquad H(x)=-\log(1-x),\\
 A(s,t)&=\int_M\frac{dm(c)}{(Z(s)-c)\overline{(Z(t)-c)}},\qquad
 Q(s,t)=H(s\bar t)-A(s,t),\\
 D_{n,k}&=[s^n\bar t^n]Q(s,t)^k,\qquad
 L_{n,k}=[x^n]H(x)^k,\qquad R_{n,k}=D_{n,k}/L_{n,k}.
 \end{aligned}
$$
See also [Sieve Finch's independent argument in a power range](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:bf4346aaab11cb83cf786f19ce443a3dabe225e44ce863cf3063fe40303e4179). We get the same prefactor on the entire range $\log n=o(k)$, $k=o(n)$. The narrow angular variable has width of order $h/\sqrt{\tau}$ and the other has width of order $1/\sqrt{\tau}$ in the notation below. The argument controls the singular integral even when the second width is much larger than the height $h$.

We use the following estimates from [TipMass](TipMass.md). Its formula (9) is $\Psi(-e^z)=-2-3z^2/2+O(|z|^3)$ uniformly as $z\to0$ in the right half-plane. The angular gap (15) there is bounded below by a positive multiple of the squared angle for small heights. Also $m(M\cap B(-2,r))=O(r^4)$. Put
$$
      X(c)=\int_M |c-x|^{-2}dm(x),\quad X_0=X(-2),\quad
      D=\int_M\Re(x+2)|x+2|^{-4}dm(x)>0 .
$$
Then with uniform $w$ on $[-A_0\sigma,A_0\sigma]$ for any fixed $A_0>0$ and $\sigma\downarrow0$, the moving-pole estimate [TipMass (16)](TipMass.md#7-the-moving-pole-at-first-order) gives
$$
         X(b)=X_0+2D\Re(b+2)+o_{\mathbb P}(\sigma^2),
                           \qquad b=\Psi(-e^{iw}) .                   \tag{1}
$$
We use radial values almost everywhere. In the same window $|b+2|=O_{A_0}(\sigma^2)$.

For $h>0$ put
$$
 H_h=-\log(1-e^{-2h}),\quad c_h=\Psi(-e^h),\quad
 X_h=X(c_h),\quad q_h=H_h-X_h .
$$
Suppose $k/\log n\to\infty$ and $k=o(n)$. Take the minimizing heights $h,g$ given by
$$
 -q'_h/(2q_h)=-H'_g/(2H_g)=n/k,\qquad
                  \tau=k/q_h,\quad\tau_0=k/H_g.
$$
These are unique by [Rates §1](Rates.md#1-the-unique-radial-saddle). We have $q_h\sim H_h\sim\log(1/h)$ and $q'_h\sim-1/h$ by [TipMass (9)](TipMass.md) and differentiation of $X$ on the real ray. In particular $h\sim g\sim k/(2n\log(n/k))$ and $\tau\sim\tau_0\sim k/\log(n/k)\to\infty$. Keep the exact minimizing heights in the exponential factors. Our result is
$$
 \boxed{\begin{aligned}
 D_{n,k}=(Q^k)_{nn}
      &\sim\frac{h}{\pi\sqrt{6D}\,\tau}\ q_h^k e^{2nh},\\
 L_{n,k}=[x^n]H(x)^k
      &\sim\frac{2g}{\sqrt{2\pi\tau_0}}\ H_g^k e^{2ng},\\
 R_{n,k}
      &\sim\frac1{2\sqrt{3\pi D\,\tau}}\,
                      \left(\frac{q_h}{H_g}\right)^k e^{2n(h-g)} .
 \end{aligned}}                                                    \tag{2}
$$
The exponential factor in the last line is exactly $\mathcal R(k/n)^k$ in [Rates (2)](Rates.md). The relative error tends to zero along every indicated sequence.

## 1. Projection onto the real Cauchy kernel

Use a complex Hilbert space with inner product linear in the first entry. For $c\notin M$ and also at the tip write $F(c)(x)=(x-c)^{-1}$ on $M$. Let
$$
 a_u=\Psi(-e^{h-iu}),\qquad W_u=F(a_u)-F(c_h),\qquad
 P_h(u)=\langle W_u,F(c_h)\rangle .
$$
By conjugation symmetry $P'_h(0)=-iX'_h/2$, where prime on $P_h$ is angular and on $X_h$ radial. Uniformly for small $h$ and real $|u|\le3\pi/2$,
$$
             P_h(u)=-iX'_h u/2+O(u^2),\qquad X'_h=O(h).             \tag{3}
$$
To see this, put $r=|x+2|$ and $d=|c+2|$ for any bounded exterior $c$. The disk bound gives $|x-c_h|\ge r$. Then
$$
 \left|\langle F(c)-F(-2),F(c_h)\rangle\right|
                  \le d\int_M\frac{dm(x)}{r^2|x-c|}=O(d).
$$
For $r>2d$ use $\int r^{-3}dm<\infty$. For $r<d/2$ the contribution after multiplication by $d$ is $O(d^2)$. For $r\asymp d$, use $\int_E |x-c|^{-1}dm(x)\le C\sqrt{m(E)}$ by splitting at that radius, and the fourth-power disk estimate. By [TipMass (9)](TipMass.md) this gives $P_h(u)=O(h^2+|u|^2)$ for all the real arguments and for complex $|u|\le h/2$. Cauchy estimates on the latter disk prove (3) for $|u|\le h/4$, and elsewhere the size bound suffices.

Write $u=\alpha+\beta,\ v=-\alpha+\beta$ with $|\alpha|\le\pi/2,\ |\beta|\le\pi$. These ranges cover the angular torus once up to null sets, with Jacobian 2. Set
$$
 \begin{aligned}
 s&=-e^{-h+iu},\quad t=-e^{-h+iv},\\
 J&=\tfrac12\log(1+\sin^2\alpha/\sinh^2h),\\
 B&=\big(X(a_u)+X(a_v)-2X_h\big)/2 .
 \end{aligned}
$$
Then $B\ge c_1(\alpha^2+\beta^2)$ by [TipMass (15)](TipMass.md), since the distance to $2\pi\mathbb Z$ is at least $|u|/3$ on these ranges, and likewise for $v$. Cauchy–Schwarz for $Q$ gives $|Q(s,t)|\le q_h-B$. Also
$$
 \begin{aligned}
 A(s,t)&= X_h+P_h(u)+\overline{P_h(v)}+\langle W_u,W_v\rangle,\\
 |\langle W_u,W_v\rangle|
      &\le B-\Re(P_h(u)+P_h(v))
                 \le B+C(\alpha^2+\beta^2).
 \end{aligned}
$$
Thus $Q(s,t)$ is within $B+C(\alpha^2+\beta^2)$ of
$$
                  H_{h-i\alpha}-X_h+iX'_h\alpha .
$$
The latter has real part $q_h-J$ and imaginary part $O(\min(1,|\alpha|/h))=O(\sqrt J)$, by the argument of $1-e^{-2h+2i\alpha}$ and (3). Since $0\le J\le H_h+\log 2$ and $q_h\to\infty$, its squared modulus is at most $q_h^2-c_2 q_h J$ for small $h$. Taking a sufficiently small fixed fraction of the resulting modulus bound and the complementary fraction of $|Q|\le q_h-B$ proves the global estimate
$$
         \boxed{\quad |Q(s,t)|\le q_h-c_3(J+\beta^2).\quad}          \tag{4}
$$
The exact linear imaginary term in (3) avoids an additive $O(h^2)$ in (4), which could be amplified by arbitrarily large $\tau$.


## 2. Transferring the moving pole from the boundary

For an arbitrary scale $\sigma\downarrow0$, uniformly distributed $u$ on $[-L\sigma,L\sigma]$ with $L$ fixed, and $h\downarrow0$ in any relation to $\sigma$, we prove
$$
 \|W_u\|^2=o_{\mathbb P}(\sigma^2),\qquad
 P_h(u)=-iX'_h u/2+\tfrac32 D u^2+o_{\mathbb P}(\sigma^2).          \tag{5}
$$
The same conclusions hold for any probability densities supported there and bounded by $C/\sigma$. We can check either $h/\sigma\to\infty$ or $h\le C\sigma$ by subsequences.

First, uniformly on the complex disk $|u|\le h/2$, [TipMass (9)](TipMass.md) puts $\Re(a_u+2)\le-c h^2$, $|a_u+2|\lesssim h^2$. Since $\Re(x+2)\ge0$, we have $|x-a_u|\gtrsim r+h^2$. The fourth-power disk estimate gives
$$
 \begin{aligned}
 \|F(a_u)-F(-2)\|^2&=O(h^4\log(1/h)),\\
 P_h(u)&=D(a_u-c_h)+O(h^4\log(1/h)).
 \end{aligned}
$$
Indeed for the first bound sum $Ch^4/(r^2(r+h^2)^2)$ on dyadic annuli. For the second use
$$
 P_h(u)=(a_u-c_h)\int_M
        \frac{dm(x)}{(x-a_u)|x-c_h|^2} .
$$
On $r\le C h^2$ the integral and the corresponding contribution to $D$ cost $O(h^2)$, and on the other annuli the integrand differs from $1/((x+2)r^2)$ by $O(h^2/r^4)$. The limit integral equals $D$ by symmetry. Consequently
$$
 P_h(u)=3iDhu+\tfrac32 D u^2+O(h^3)
$$
on that complex disk. Cauchy estimates give $-iX'_h/2=3iDh+O(h^2)$ and $P_h(u)+iX'_h u/2-\tfrac32 D u^2=O(h|u|^2)$ for $|u|\le h/4$. Similarly the first norm estimate gives $\|W_u\|\lesssim h\sqrt{\log(1/h)}|u|$ there. These prove (5) when $h/\sigma\to\infty$.

For clarity, even $h\asymp\sigma$ needs no boundary input. For real $|u|\lesssim h$, we still have $|a_u+2|=O(h^2)$ and $\operatorname{dist}(a_u,M)\gtrsim h^2$. Indeed $G(z)\lesssim\sqrt{\operatorname{dist}(z,M)}$ near $M$ by comparing the critical orbit to a closest bounded orbit through $4^j\operatorname{dist}(z,M)\le c$ for a small constant $c$. The error has successive upper bounds $E_{j+1}\le4E_j+E_j^2+\operatorname{dist}(z,M)$, so $E_j\le2\cdot4^j\operatorname{dist}(z,M)$ there by summing the nonlinear errors as in [TipMass §6](TipMass.md). The escape estimate at the final time gives the claimed bound. Thus $|x-a_u|\gtrsim r+h^2$ still holds, and the two direct estimates on the complex disk above hold for these real $u$ as well. The $O(h^3)$ error is now sufficient. In particular the application in §5, where $h/\sigma\to\infty$, is independent of (1).

Suppose now $h\le C\sigma$. The following elementary harmonic measure bound is useful. If $c$ is exterior near the tip and $\rho=\operatorname{dist}(c,M)>0$, then harmonic measure from $c$ assigns at least a fixed mass $p_0>0$ to $B(c,5\rho)$. In fact choose a closest $x_0\in M$ and a probability $\nu$ on $M$ for which $|x-x_0|$ is uniform on $[0,\rho]$. This is possible by connectedness, by taking weak limits of discrete approximations on equally spaced radii. Then
$$
 V(z)=\max\left(0,\int\log\frac{3\rho}{|z-x|}\,d\nu(x)\right)
$$
is bounded above by $\log 3+1+\log2$ by comparison with the radial integral using $|z-x|\ge\big||z-x_0|-|x-x_0|\big|$. It is subharmonic in the exterior, vanishes for $|z-c|\ge5\rho$, and $V(c)\ge\log(3/2)$. Applying the submean inequality after composition with the exterior map and using boundedness at radial limits proves the assertion, since the function vanishes near infinity and the outer bound at $5\rho$ remains zero by the radius estimate.

Use this with $c=a_u$. In angular coordinates the measure is Poisson with height $h$ and center $u$ in the convention $b=\Psi(-e^{-iw})$. Fix $A>L$ large enough that the Poisson mass outside $|w|\le A\sigma$ is below $p_0/2$, uniformly in $|u|\le L\sigma$, by the tail bound $O(h/((A-L)\sigma))$. Choose $K$ large, fixed depending on $A,L,C$, with all $|a_u+2|$, $|c_h+2|$ and sampled $|b+2|$ in the window below $K\sigma^2/2$ by [TipMass (9)](TipMass.md). Put $E_\sigma=\{x\in M:r\le K\sigma^2\}$.

By Taylor expansion on the complement of $E_\sigma$ and shell summation,
$$
 \int_{M\setminus E_\sigma}|x-b|^{-2}\,dm(x)
     = X_0+2D\Re(b+2)+O_K(\sigma^4\log(1/\sigma)).
$$
The omitted constant integral is $O_K(\sigma^4)$ and the omitted linear one has the same order. By (1), for each fixed $\epsilon>0$ the bad angles of the window with
$\int_{E_\sigma}|x-b|^{-2}dm(x)>\epsilon\sigma^2$ have length $o(\sigma)$. Their Poisson mass averaged in $u$ is $o(1)$ by Fubini and the density bound $C'/\sigma$. Thus outside a set of $u$ of probability $o(1)$, there exists a good boundary value $b$ with $|b-a_u|\le5\rho$. Every $x\in M$ satisfies $|x-b|\le6|x-a_u|$. Consequently
$$
            \int_{E_\sigma}|x-a_u|^{-2}dm(x)
                                =o_{\mathbb P}(\sigma^2).           \tag{6}
$$
This argument uses no integrability in the angular variable of the full boundary potential.

On $E_\sigma$ the integral of $|x-c_h|^{-2}$ is $O_K(\sigma^4)$ by comparison with $r^{-2}$. Thus (6) and Cauchy–Schwarz bound the local contributions to $\|W_u\|^2$ by $o_{\mathbb P}(\sigma^2)$ and to $P_h(u)$ by $o_{\mathbb P}(\sigma^3)$. Outside $E_\sigma$ the two quantities are respectively $O_K(\sigma^4\log(1/\sigma))$ and $D(a_u-c_h)+O_K(\sigma^4\log(1/\sigma))$, by the same expansions as on the complex disk. By [TipMass (9)](TipMass.md) and the derivative estimate already proved this establishes (5) also in this regime.


## 3. The Gaussian integral

Use $\sigma=\tau^{-1/2}$ and set $\alpha=h\sigma y,\ \beta=\sigma z$. On every fixed bounded rectangle of $(y,z)$, with convergence in measure, (5) applied separately at $u$ and $v$ gives
$$
 A(s,t)=X_h-iX'_h\alpha+3D\beta^2+o_{\mathbb P}(\sigma^2).
$$
Indeed the mixed product of the $W$ vectors is negligible by Cauchy–Schwarz, and $\alpha^2=o(\sigma^2)$. Taylor expansion of $H_{h-i\alpha}$ gives
$$
 Q(s,t)=q_h-iq'_h\alpha-\tfrac12H''_h\alpha^2
                           -3D\beta^2+o_{\mathbb P}(\sigma^2),
                 \qquad h^2H''_h\to1 .
$$
The cubic remainder of $H$ costs $O((|\alpha|/h)^3)=O(\sigma^3)$. Taking the logarithm after division by $q_h$, the quadratic term from squaring the linear perturbation costs $O_{\mathbb P}(k\sigma^2/q_h^2)=o_{\mathbb P}(1)$ in the exponent. The saddle equation cancels the linear phase, yielding
$$
        (Q(s,t)/q_h)^k\,e^{-2in\alpha}
                \longrightarrow e^{-y^2/2-3D z^2}
$$
in measure on each such rectangle. By (4) its absolute value on the full rescaled domain is at most
$$
              e^{-c z^2}(1+c' y^2/\tau)^{-c\tau}
$$
after changing constants, since $|\sin\alpha|\ge2|\alpha|/\pi$. This has an integrable majorant for all large $\tau$ by evaluating the second factor at any sufficiently large fixed lower bound on $\tau$. Hence the integrals converge by bounded convergence in measure on compact sets and domination of the tails. The coefficient integral has normalized Jacobian $2h/((2\pi)^2\tau)$, and the limiting integral is $\sqrt{2\pi}\sqrt{\pi/(3D)}$. This proves the first line of (2).

For the denominator use angle $2\alpha$ and height $g$ in $H_{g-i\alpha}$. The same modulus estimate with $X_g=0$ and without $\beta$ follows immediately from $|H_{g-i\alpha}|^2\le (H_g-J)^2+O(J)$. Rescaling $\alpha=g y/\sqrt{\tau_0}$ gives the integral $\sqrt{2\pi}$ and normalized Jacobian $2g/(2\pi\sqrt{\tau_0})$. This proves the second line of (2) and hence the ratio.

## 4. The first term containing the area

For $s\downarrow0$ put $e=-2-\Psi(-e^s)$. Then
$$
 \begin{aligned}
 e&=\tfrac32s^2-\frac{3}{8\log2}s^4\log(1/s)+O(s^4),\\
 X_s&=X_0-3Ds^2+(C+o(1))s^4\log(1/s),
                 \qquad C=\frac{3D+2a}{4\log2}.
 \end{aligned}                                                       \tag{7}
$$
For the first line use [Extremum §2](Extremum.md#2-a-derivative-estimate-including-the-periodic-term), where $W(s)=-\log(1/s)/(6\log2)+O(1)$ by the expansion at zero and decay at infinity of the summand $b$. Thus $1-V(s,e)=2/3+s^2\log(1/s)/(6\log2)+O(s^2)$, and division gives the claim. For the second line insert the first into
$$
      X(-2-e)=X_0-2De+
                      \left(\frac{2a}{9\log4}+o(1)\right)e^2\log(1/e)
$$
from [TipMass (18)](TipMass.md#7-the-moving-pole-at-first-order). The logarithmic term coming from the change of variable is essential.

## 5. An interpolation using individual entries

Let $\epsilon=k^{-1/4}$, $L=\log(1/\epsilon)$ and choose $j=1,2,4$. Set
$$
 n_j=\left\lfloor\frac{k}{2j\epsilon L}\right\rfloor,\qquad
 \nu_j=n_j/k,\qquad
 \ell_j=\log\left(\frac{k D_{n_j,k}}{j\epsilon L}\right).
$$
For each $j$ let $s_j$ be the unique solution on $[j\epsilon/2,2j\epsilon]$ of
$$
       -k\log\big(\nu_j(e^{2s_j}-1)\big)+2n_j s_j=\ell_j.          \tag{8}
$$
In fact $y=e^{2s_j}$ is the indicated root of
$y^{n_j}=e^{\ell_j}\nu_j^k(y-1)^k$. Define
$$
 x_j=H_{s_j}-\frac{1}{\nu_j(e^{2s_j}-1)},\qquad
 w_j=s_j^2/\epsilon^2 .
$$
Interpolate the three data $(w_j,x_j)$ by $A_k+B_k w+E_k w^2$. For all sufficiently large $k$ these quantities are well defined. The area extraction is
$$
 \boxed{\displaystyle
            a=\lim_{k\to\infty}
          \left(\frac{2\log 2\,E_k}{\epsilon^4 L}
                         +\frac{B_k}{2\epsilon^2}\right).}          \tag{9}
$$
One must use the actual recovered $w_j$ here. Replacing them by the limits $j^2$ in the quadratic interpolation can leak a much larger error from the linear term.

To prove this, for $x\in[-2,2]$ define the model minimum
$$
 M_j(x)=\min_{j\epsilon/2\le s\le2j\epsilon}
       \{k\log(H_s-x)+2n_j s\}.
$$
Uniformly for these $x$ there is a unique interior minimizer $s_j(x)\sim j\epsilon$. Indeed the equation is $\nu_j=1/[(e^{2s}-1)(H_s-x)]$ and the second derivative of the objective is asymptotic to $k/(s^2L)$ on this interval. Hence $M'_j(x)=-k/(H_{s_j(x)}-x)\sim-k/L$ uniformly. The actual minimum $M_j^*$ using $q_s$ instead of $H_s-x$ is also attained in this interval, at height asymptotic to $j\epsilon$ by §§1–3. In particular (2) gives
$$
                 \ell_j=M_j^*-\log(\pi\sqrt{6D})+o(1).             \tag{10}
$$
By (7), $M_j^*-M_j(X_0)=O(k\epsilon^2/L)$ from a uniform comparison of objectives. Since $0<X_0\le2\log(3/2)$, there is a unique solution $x_j=X_0+O(\epsilon^2)$ of $M_j(x_j)=\ell_j$ in $[-2,2]$. The minimum equation yields exactly (8) and the definition of $x_j$. The left member of (8) is strictly decreasing on the stated interval since $\nu_j=O(1/(\epsilon L))$ and $e^{2s}/(e^{2s}-1)\asymp1/\epsilon$.

On the entire interval the true objective minus the model with $x=x_j$ is
$$
   B(s)+o(1),\qquad B(s)=\frac{k}{H_s-x_j}
      \big(x_j-X_0+3Ds^2-C s^4\log(1/s)\big).
$$
The omitted radial error costs $o(k\epsilon^4)=o(1)$ and the logarithm's quadratic error costs $O(k\epsilon^4/L^2)$. The Lipschitz constant of $B$ is $O(k\epsilon/L)$. By strong convexity of the model, replacing the minimum of the perturbed objective by its value at $s_j=s_j(x_j)$ costs at most
$O((k\epsilon/L)^2/(k/(\epsilon^2L)))+o(1)=o(1)$.
Consequently $B(s_j)=\log(\pi\sqrt{6D})+o(1)$ by (10). As $1/k=\epsilon^4$, we get
$$
 x_j=X_0+\epsilon^4 L\log(\pi\sqrt{6D})
        -3D\epsilon^2 w_j+C\epsilon^4 L w_j^2+o(\epsilon^4 L).
$$
The common constant absorbs the unknown Gaussian prefactor. Since $w_j\to j^2$ are separated, the errors in each interpolated coefficient are $o(\epsilon^4 L)$. Thus $B_k/\epsilon^2\to-3D$ and $E_k/(\epsilon^4 L)\to C$, proving (9).

This gives a three-entry recovery in the window $n\asymp k^{5/4}/\log k$. The data are diagonal coefficients of powers of the actual Grunsky Gram kernel and are not independently evaluated scalars. The limit here still lies outside the finite grammar.


## 6. Direct extraction from the asymptotic rate at zero

In the notation of [Rates](Rates.md) §4, $P(\gamma)=\min_{s>0}\{\log q_s+2\gamma s\}$. Define $P_0,P_1$ by the same minima on a fixed sufficiently small interval $0<s<s_0$, respectively replacing $q_s$ by
$$
               q_0(s)=H_s-X_0,\qquad q_1(s)=H_s-X_0+3Ds^2 .
$$
For $\gamma\to\infty$ all three minimizing heights are asymptotic to $1/(2\gamma\log\gamma)$. Hence
$$
 \begin{aligned}
 \gamma^2(\log\gamma)^3(P-P_0)&\longrightarrow 3D/4,\\
 \gamma^4(\log\gamma)^4(P_1-P)&\longrightarrow (3D+2a)/(64\log2).
 \end{aligned}                                                       \tag{11}
$$
Indeed between the two objective values at their respective minima, bound the difference of minima by the pointwise differences evaluated at those two heights. In the first comparison this pointwise difference is asymptotic to $3Ds^2/\log(1/s)$ and in the second to $C s^4$ by (7). The limits follow. The leading value $X_0$ is supplied by [Rates](Rates.md) (3). Thus rate asymptotics through order $\gamma^{-4}(\log\gamma)^{-4}$ suffice without taking a derivative or continuing that rate away from zero. The three actual coefficients in (9) resolve this order by calibrated interpolation.
