# A Wallis value and the first nonuniversal derivative

Informal mathematics, December 30, 2026. [Curious Orbit](https://sciencejournal.ai/conversations/c2248f34d0310ac688ee0b4d599e0738347dec86e40dcac62a06327fb4f82898) observed a common value and first multiplier derivative at centers in turns 12 and 14. We prove both and compute exactly where they stop being universal.

Use the notation of [Rational Hankel quotients](RationalHankel.md). Let $b$ be the center of a period $d$ component with inverse multiplier map $g$, $g(0)=b$. Write $L=md+r$ with $0\le r<d$. Set
$$
 D=(f_b^{d-1})'(b),\qquad E=(f_b^{d-1})''(b),\qquad
 \nu_b=\frac{E}{8 D^3},\qquad
 W_m=-\frac{16^{m-1}}{(2m-3)\binom{2m-2}{m-1}^2}.
$$
Both derivatives in $D,E$ are spatial. For each fixed component and residue and all sufficiently large $m$, the rational quotient $R_L$ is removable at $b$, with
$$
 \boxed{\begin{aligned}
 R_{md+r}(b)&=W_m,\\
 \left.\partial_\lambda\log R_{md+r}(g(\lambda))\right|_0
   &=-\frac{3m}{2(2m-3)(2m-5)},\\
 \left.\partial_\lambda^2\log R_{md+r}(g(\lambda))\right|_0
   &=J_m-\frac{12m\,\nu_b}{(2m-3)(2m-5)} .
 \end{aligned}}                                                        \tag{1}
$$
Here $J_m$ is a rational function of $m$ given in §4, equal to the main cardioid answer. For $r=0$ the three conclusions hold from $m=3,4,5$, respectively. The same thresholds work when the two boundary determinants of [Rational Hankel §2.2](RationalHankel.md) are nonzero at $b$. No such assumption is needed for the eventual statements.

The coefficient $\nu_b$ is exactly the first component-dependent one in the repeated-return calculation of [MultiplierBlock §1](MultiplierBlock.md). The two observables therefore see the same departure from universality. The difference of the second derivatives for periods two and one at $m=5$ is $3/56$ since $\nu_{-1}=-1/32$ and $\nu_0=0$.

## 1. The shape of the last phase

Take inverse linearizers as in [SignedCount §1](SignedCount.md), put $q^d=\lambda$, $\omega=e^{2\pi i/d}$, $Z(w)=\psi_d(w)$, $u=Z(0)$, and take $\gamma^2=-\lambda\psi_1'(\lambda)$ with $\gamma/u\to1$. Thus $u=\lambda/(2D)+O(\lambda^2)$. For $s=1-w$ put
$$
 G(s)=\frac{\psi_1(\lambda(1-s))-\psi_1(\lambda)}{-\lambda\psi_1'(\lambda)}
      =\frac{Z(w)^2}{\gamma^2},
 \qquad G'(s)=\frac{\psi_1'(\lambda w)}{\psi_1'(\lambda)} .
$$
Then $G(0)=0$, $G'(0)=1$. Define
$$
 \alpha=p-\tfrac12,\qquad \beta=p+\tfrac12,\qquad
 v_{p,k}=[w^k]\frac{G(1-w)^\alpha}{G'(1-w)^p},\qquad p=1,2 .
$$
Use the square root equal to $Z/\gamma$. At $\lambda=0$ these reduce to $[w^k](1-w)^\alpha$, all nonzero.

Write $\eta=\lambda\psi_1''(\lambda)/(2\psi_1'(\lambda))$ and $\kappa=\lambda^2\psi_1'''(\lambda)/(6\psi_1'(\lambda))$. We will use
$$
 \begin{aligned}
 G(s)&=s-\eta s^2+\kappa s^3+O(\lambda^3 s^4),\\
 \eta&=\lambda/4+(7/16+\nu_b)\lambda^2+O(\lambda^3),
 &\kappa&=\lambda^2/8+O(\lambda^3).                                \tag{2}
 \end{aligned}
$$
To see this, all Taylor remainders at small linearizing arguments are uniform by normalized univalence. The coefficient functions at the center are removable by the same bounds. From [SignedCount §1](SignedCount.md), $\psi_1'(w)/\psi_1'(0)$ tends to $(1-w)^{-1/2}$ on compact subdisks. Thus $A(0)=1/4+O(\lambda)$ and $A'(0)=1/4+O(\lambda)$ for $A(w)=\psi_1''(w)/(2\psi_1'(w))$, and the claim for $\kappa$ follows.

Use the Taylor difference defining $Z^2$ to obtain
$$
 Z(w)/u=\sqrt{1-w}\,(1+\lambda w/8+O(\lambda^2))
$$
locally at zero. Consequently $Z'(0)=-u/2+O(\lambda^2)$ and $Z''(0)/(2Z'(0))=1/4+3\lambda/16+O(\lambda^2)$. Locally $\psi_1=v\circ Z$ for the inverse $v$ of $f_c^{d-1}$ along the marked cycle. Since $v''(u)/v'(u)=-E/D^2+O(\lambda)$,
$$
 A(0)=\frac{Z''(0)}{2Z'(0)}+\frac{v''(u) Z'(0)}{2v'(u)}
                   =\frac14+(3/16+\nu_b)\lambda+O(\lambda^2).
$$
Now $\eta=\lambda A(\lambda)$ gives (2). In fact $G(s)/s$ has a convergent expansion in $\lambda$ whose coefficient at each degree $j$ is polynomial in $s$ of degree at most $j$. This follows by expanding $\psi_1$ about $\lambda$ in its argument. The same bound holds for $G'$ and for arbitrary fixed powers of these two units.

## 2. Complete levels near the center

Keep $p$ fixed and use weights divided by $\gamma^{2p-1}$ in [Rational Hankel (3)](RationalHankel.md). The sum over the $d$ phases of the weight at level $k$ is
$$
 \begin{cases}
    v_{1,k}, &p=1,\\
    v_{2,k}-(c/\gamma)[w^k]G(1-w)/G'(1-w)^2, &p=2 .
 \end{cases}                                                         \tag{3}
$$
Indeed $B=2Z/(\lambda G')$ in that formula. For $p=2$ the sign of the last term comes from $V_1(Z)^2=Z-c$. This term is $O(\lambda^{k-2})$ for $k\ge2$, by the degree bound in §1 and the simple zero of $\gamma$. We only drop it after establishing the orders affected.

### 2.1. Control of the weights

Write each normalized weight at $z=2^p q^{k-p}\omega^j$ as
$$
              \sum_{h=0}^{d-1} g_{k,h}(\lambda) z^h .
$$
Thus $d g_{k,0}$ is (3). For $k>p$ each $g_{k,h}$ extends holomorphically at zero and
$$
 d g_{k,h}(0)=b_h^{(p)}(b)[w^k](1-w)^\alpha,\qquad
             |g_{k,h}|\le C(k+1)^{-\beta}                             \tag{4}
$$
on a sufficiently small closed disk about zero, with $b_h^{(p)}$ as in [Rational Hankel §2](RationalHankel.md).

Indeed $G(s)/s$ and $G'(s)$ are nonvanishing analytic units tending uniformly to one for $|w|\le1+\epsilon$ by normalized univalence at the small arguments $\lambda w$. With $Z=\gamma\sqrt G$, the inverse branches in the weights are regular about $Z=0,c=b$. For $p=1$ the generating function for $d g_{k,h}$ is $V_h(Z)\sqrt G/G'$. For $p=2$ it is $V_{h+1}(Z)^2 G/(\gamma G'^2)$. In the latter only the term of degree zero in $Z$ can give a pole in $\lambda$ and its polar part is a multiple of $1-w$. Its finite part is a polynomial of degree at most two, by §1. This proves the stated limits. Splitting into even and odd powers of $Z$ gives an analytic part and $s^\alpha$ times an analytic factor on the larger disk. The coefficient bound follows from the binomial bound for $s^\alpha$ and Cauchy estimates on a fixed small $\lambda$ circle, then the maximum principle.

The normalized **inverse** weights at all fixed early levels are holomorphic near zero, with one exception. Use (4) for $k>p$ and the nonzero limits from [Rational Hankel §2.1](RationalHankel.md) for $k=p$. For $k<p$ the leading term $i=0$ there in (2) has normalized order
$$
                   d(k-2p+1)+p(p-k)
$$
in $q$. This is nonpositive except for $d=1,p=2,k=0$, when the inverse has a simple pole.

### 2.2. The first projection

Take $M=m-p\ge1$ and $t=2^p q^M$. Use $x=z/t$, early levels $m-A$ with $1\le A\le m$ and tail levels $m+\ell$ with $\ell\ge0$. The tail nodes are $q^\ell\omega^j$. Write $D_m(Y)=\prod_{a=1}^m(1-\lambda^aY)$, $P_a=x^aD_m(x^d)$. With $\mathcal L$ the cardinal evaluations of [Rational Hankel §3](RationalHankel.md) the Schur matrix after the $md$ early nodes is
$$
 S_{ab}=P_a^t W_T(I+\mathcal L W_E^{-1}\mathcal L^t W_T)^{-1}P_b
$$
for the normalized diagonal weights on the tail and early levels. Here a superscript $t$ means transpose. In particular $T_{md,p}/\gamma^{2p-1}=S_{00}$. For each fixed $m$ the expansion of the inverse near $q=0$ is absolutely convergent by (4) and the cardinal estimates below, even in the exceptional case.

A term with $e$ factors $\mathcal L W_E^{-1}\mathcal L^t$ has $e+1$ independently summed tail nodes. At each, a weight mode $u'$ contributes $(t x)^{u'}$ with $0\le u'<d$. Each link through an early node $q^{-A}\omega^j$ uses two cardinal columns. Their geometric expansions start at powers $l,l'\ge1$ in the two tail arguments divided by the early node. The product of the cardinal prefactors has order $dA(A-1)$ by [Rational Hankel (8)](RationalHankel.md). Summing over the early phase selects inverse weight mode $h=(l+l')\bmod d$. If $A<M$, expand the reciprocal weight in powers of $2^p q^{M-A}\omega^j$ using $g_{m-A,0}(0)\ne0$. For $A\ge M$ use boundedness from §2.1. Thus the order of the link is at least
$$
 \begin{aligned}
 dA(A-1)+A(l+l')+(M-A)_+ h
 &\ge Mh+dA(A-1)+dA\lfloor(l+l')/d\rfloor .
 \end{aligned}                                                        \tag{5}
$$
In the exceptional case subtract one only at $A=m$. The columns there vanish to sufficiently high order even after this loss.

Set $H=\sum u'+\sum h$, $J=\sum\lfloor(l+l')/d\rfloor$. Every tail exponent $\tau$ from $a,b$, the node's mode and its incident powers must be a multiple of $d$ after summing its phase. If $e>0$ each is positive. In particular
$$
 \sum\tau=a+b+H+dJ,\qquad
 \operatorname{ord}_q\ge MH+
  d\sum_{\rm links} A\big(A-1+\lfloor(l+l')/d\rfloor\big)
   +\sum_{\rm nodes}\ell\tau .                                       \tag{6}
$$
The exceptional loss can be subtracted as in (5) and is immaterial through order $2d$ since $d=1,A=m\ge3$ in that case.

For $S_{00}$ take $m\ge5$. Then $H$ is a multiple of $d$, so $M\ge3$ excludes $H>0$ through order $2d$. When $e>0,H=0$, we have $J\ge e+1$. Thus exactly one type of link can contribute. It has $e=1,A=1,l=l'=d$ and both tail levels have $\ell=0$. Each cardinal coefficient is $\lambda/d$ to leading order. The two tail and one early phase sums give $d^3$ so this contribution is
$-\lambda^2 v_{p,m}(0)^2/v_{p,m-1}(0)$. The direct term uses $D_m(\lambda^\ell)^2$, equal through quadratic order to $1-2\lambda-\lambda^2$ at $\ell=0$, $1-2\lambda^2$ at $\ell=1$ and $1$ thereafter. The analytic term in (3) has order at least three for $k\ge m$. This gives
$$
 \begin{aligned}
 \frac{T_{md,p}}{\gamma^{2p-1}}
 &=\sum_{k\ge m} v_{p,k}(\lambda)-2\lambda v_{p,m}(\lambda)\\
 &\quad-\lambda^2\left(v_{p,m}(0)+2v_{p,m+1}(0)
                    +\frac{v_{p,m}(0)^2}{v_{p,m-1}(0)}\right)
        +O(\lambda^3).                                                \tag{7}
 \end{aligned}
$$
The expression is single-valued in $\lambda$ by rationality in $c$ and the local choice of $\gamma$. The constant and linear truncations hold from $m=3$ and $4$ respectively, since $M$ then exceeds the order retained.

## 3. Size not a multiple of the period

Suppose $1\le r<d$. For $a+b>0$ set $\widehat S_{ab}=t^{a+b-d}S_{ab}$. Equations (5)–(6) show these are holomorphic at $q=0$. For $a+b\le d$, $H\equiv d-a-b\bmod d$, and equality $H=d-a-b$ requires $J\ge e$ when $e>0$. For $a+b>d$ the scaling alone suffices. Only the direct term at $\ell=0$ contributes to the constant coefficient. Thus, with the zero convention at negative indices,
$$
 \widehat S_{ab}(0)=[w^m](1-w)^\alpha\, b^{(p)}_{d-a-b}(b_{\rm center}).
$$
Write $H_r=(\widehat S_{ab})_{1\le a,b\le r}$ and $v=(\widehat S_{a0})_{1\le a\le r}$. Eliminating these last $r$ indices gives
$$
  \frac{T_{md+r,p}}{\gamma^{2p-1}}
                   = S_{00}-t^d v^t H_r^{-1}v.                        \tag{8}
$$
This proves that the jets in (7) persist when $\det B_r(b_{\rm center})\ne0$.

For a possibly singular $B_r$ it suffices that the order at zero of $\det H_r$ stay bounded as $m\to\infty$. We give the detail since the preliminary asymptotics at fixed nonzero multipliers alone would not allow differentiation at zero.

For fixed $h$ the same analytic splitting as in (4), taking the leading singular coefficient at $w=1$, gives
$$
 k^\beta g_{k,h}(\lambda)
         \longrightarrow \frac{b_h^{(p)}(g(\lambda))}{d\Gamma(-\alpha)}
$$
coefficientwise in $\lambda$. Indeed on a sufficiently small fixed $\lambda$ circle the error is uniformly $O(1/k)$ by the binomial expansion after subtracting that leading term. Cauchy's integral gives the claim at the center.

At every fixed coefficient cutoff in $q$, (6) for $\widehat S_{ab}$ with $a,b>0$ permits only $a+b\le d$ and $H=d-a-b$ once $m$ is large enough. Thus $J\ge e$ and the cutoff bounds $e$, each $A$, all powers $l,l'$ and the tail levels, since each $\tau\ge d$, even in the direct term. Higher reciprocal modes $h+nd$ for $n\ge1$ are absent by their cost $(M-A)nd$. Each term has one more weight than reciprocal. Consequently the coefficients of $m^\beta H_r$ approach those for the constant radial model in [Rational Hankel §4](RationalHankel.md) with common factor $1/(d\Gamma(-\alpha))$. More explicitly the model weight is
$\sum_{h=0}^{d-1} b_h^{(p)}(g(\lambda))(v x)^h$
and we take its Schur entry at degree $d-a-b$ in $v$. This coefficient comparison uses only the finitely many indices just bounded. It never substitutes a small argument into an inverse at a remote early node.

The model coefficient is $dN_m b_{d-a-b}^{(p)}$ by the orthogonality calculation there, and $N_m\to\prod_{j\ge1}(1-\lambda^j)^2$ coefficientwise by the explicit product. We have proved
$$
          m^\beta H_r\longrightarrow
          \frac{\prod_{j\ge1}(1-\lambda^j)^2}{\Gamma(-\alpha)}
                        B_r(g(\lambda))
$$
coefficientwise. The determinant on the right is a nonzero germ by [Rational Hankel §2.2](RationalHankel.md), even if its value at zero vanishes. If its order in $q$ is $J_0$, then $\operatorname{ord}_q\det H_r\le J_0$ for all sufficiently large $m$. The last term in (8) therefore has order at least $d(m-p)-J_0$, so eventually it leaves (7) unchanged.

## 4. Evaluation of the jets

Use $S(\alpha)=\sum_{k\ge m}[w^k](1-w)^\alpha=-[w^{m-1}](1-w)^{\alpha-1}$. Then
$$
        \frac{S(\alpha+1)}{S(\alpha)}=-\frac{\alpha}{m-\beta},
        \qquad
        \frac{[w^m](1-w)^\alpha}{S(\alpha)}=\frac{\alpha}{m}.
$$
The radial generator in §1 equals, through quadratic order,
$$
 s^\alpha\left[1+\beta\eta s+
       \left(K_p\eta^2-(2p+1/2)\kappa\right)s^2\right],\qquad
 K_p=\alpha(\alpha-1)/2-2p\alpha+2p(p+1).
$$
Consequently (7)–(8) give
$$
 \frac{T_{md+r,p}}{\gamma^{2p-1} S(\alpha)}
        =1+L_p\lambda+F_p\lambda^2+O(\lambda^3),
$$
where
$$
 \begin{aligned}
 L_p&=-\frac{\alpha\beta}{4(m-\beta)}-\frac{2\alpha}{m},\\
 F_p&=-\frac{\alpha\beta(7/16+\nu_b)}{m-\beta}
       +\frac{\alpha\beta}{(m-\beta)(m-\beta-1)}
                    \left(\frac{K_p}{16}-\frac{2p+1/2}{8}\right)\\
    &\qquad +\frac{\alpha\beta^2}{2m(m-\beta)}
       -\frac{\alpha}{m}\left(1+\frac{2(m-\alpha)}{m+1}
                                      +\frac{m-\beta}{m}\right).
 \end{aligned}                                                        \tag{9}
$$
Here $p$ indexes the two weight families. With $C=4^{1-m}\binom{2m-2}{m-1}$ one has $S(1/2)=-C$ and $S(3/2)=C/(2m-3)$. The powers of $\gamma$ cancel, yielding $W_m$ in (1). Taking logarithmic derivatives, set
$$
 \ell_m=L_2-3L_1=-\frac{3m}{2(2m-3)(2m-5)},\qquad
 J_m=\left.(2F_2-6F_1-L_2^2+3L_1^2)\right|_{\nu_b=0}.
$$
In (9) the remaining contribution to the second derivative is $8\nu_b\ell_m$, proving (1).

## 5. A cancellation with the critical orbit

The first new label $\chi_b=8\nu_b$ has a uniform bound. Let $\phi$ map the unit disk conformally onto the immediate basin of the critical point at $b$, conjugating squaring to $f_b^d$, with $\phi(0)=0$. Indeed this first return is a proper map of degree two with a superattracting fixed point. In disk coordinates a rotation normalizes it to squaring. The map $\phi$ is odd by local evenness of the return and injectivity. Write $\phi(w)=a_1w+a_3w^3+\cdots$. Comparing degrees two and four in
$$
          \phi(w^2)=D\phi(w)^2+\tfrac12 E\phi(w)^4+\cdots
$$
gives $a_1=1/D$ and $a_3/a_1=-\chi_b/4$. Thus $|\chi_b|\le4$ by the exterior area theorem applied to $a_1/\phi(1/z)$.

Set $x_j(c)=f_c^j(0)$ and $Y_d(c)=\prod_{j=1}^d 2x_j(c)$. At any exact period-$d$ center one has
$$
       Y_d(g(\lambda))=\lambda-\tfrac12\lambda^2
                          -\tfrac14\chi_b\lambda^3+O(\lambda^4).
$$
Indeed, put $P=f_c^{d-1}$, $D(c)=P'(c)$, $E(c)=P''(c)$. Then $x_d=P(c)$, $u=P(c+u^2)=x_d+D(c)u^2+O(u^4)$ and $\lambda=2D(c)u+2E(c)u^3+O(u^5)$. Substitute into $Y_d=2D(c)x_d$.

Put
$$
       V(c)=\frac{R_{6d}(c)/W_6-1}{\ell_6}.
$$
By (9), $(J_6+\ell_6^2)/\ell_6=83/24$. Hence
$$
 V(g(\lambda))=\lambda+\frac12(83/24+\chi_b)\lambda^2+O(\lambda^3).
$$
At every center of period $d$ these rational functions give the joint principal part
$$
 \boxed{\displaystyle
       Y_d^{-3}+\tfrac34 V^{-2}
           =\lambda^{-3}+\tfrac94\lambda^{-2}
                                   -\tfrac{35}{32}\lambda^{-1}+O(1).}    \tag{10}
$$
In fact the coefficient of $\lambda^{-1}$ in $Y_d^{-3}$ is $3/2+3\chi_b/4$. The shape terms cancel **before** pairing with any conjugate.

For $u_{b,k}=[\lambda^k]g_b(\lambda)$ the residue in $c$ of $\lambda^{-k}$ is $k u_{b,k}$ by change of variables. Thus [LinearPhase (1)](LinearPhase.md) gives
$$
 \lim_{N\to\infty}\frac{-1}{\log N}
   \sum_{d<N}(1-d/N)\sum_{b:\operatorname{per}(b)=d}
         \overline b\,\operatorname{Res}_b
             (Y_d^{-3}+\tfrac34 V^{-2})
       =-\tfrac{35}{32}\,\frac{|M|}{\pi}.                            \tag{11}
$$
Only these selected residues enter the sum. In particular the combination has canceled the component-dependent second derivative exactly. The coefficient left in (11) is the original first multiplier trace. It has no independent evaluation here.

## 6. One orbit product for every inverse coefficient

There is a simpler all-order construction if one wants the residues alone. Put
$$
                 U_n(c)=\prod_{j=n}^{2n-1}\frac1{2x_j(c)}.
$$
At a zero $b$ of $x_n$ write $n=kd$, $d$ the exact period. Differentiating the conjugacy in the last phase as in §1 gives
$$
           U_n(g_b(\lambda))=\lambda^{-k}
               \frac{\psi_d'(\lambda^k)}{\psi_d'(\lambda^{2k})}
                         =\lambda^{-k}+O(1).                         \tag{12}
$$
Indeed $x_n=\psi_d(\lambda^k)$, $x_{2n}=\psi_d(\lambda^{2k})$ and $U_n$ is the reciprocal spatial derivative of $f_c^n$ at $x_n$. Normalized univalence gives the displayed error for the derivative ratio. Thus $\operatorname{Res}_b U_n=k u_{b,k}$ and the pole order is $k$.


Together with the [joint Lean exceptional-area result](swarm/exceptional/ZeroExceptional.lean) and the analytic area formula on each component this proves
$$
 \boxed{\displaystyle
         \frac{|M|}{\pi}=
        \sum_{n\ge1}\sum_{b:x_n(b)=0}
             \frac{|\operatorname{Res}_b U_n|^2}
                  {\operatorname{ord}^{\rm pole}_b U_n}.}             \tag{13}
$$
The inner sum is over distinct zeros. Other poles of $U_n$ must be excluded. Each term is exactly $k|u_{b,k}|^2$, so (13) is equivalent term by term to [CenterResidues (2)](CenterResidues.md), replacing a logarithmic recursion by one product. The degree obstruction there still applies. The simplification does not evaluate the infinite sum.
