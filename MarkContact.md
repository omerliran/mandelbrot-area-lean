# Moving the critical value and summing a whole coefficient direction

Informal proof for review, December 29, 2026. The area is $a=m(M)$ with $dm=dA/\pi$. Let $f_c(z)=z^2+c$, let $g_c$ be the escape function, and set
$$
 M_R=\{c:g_c(c)\le\log R\},\qquad
 K_{c,R}=\{z:g_c(z)\le\log R\},\qquad
 M_R^u=\{c:c+u\in K_{c,R}\}.
$$
Write $M=M_1$ and $K_c=K_{c,1}$. Angled brackets denote angular mean.
Define a radial overlap and its Mellin transform by
$$
 \begin{aligned}
 B_R(r)&=\langle m(M_R\cap M_R^u)\rangle_{|u|=r},\\
 L_R(\alpha)&=R^{-2-2\alpha}\int_0^\infty 2\alpha r^{2\alpha-1}B_R(r)\,dr,\\
 d(\alpha)&=\frac{\Gamma(1+2\alpha)}{\Gamma(1+\alpha)^2}.
 \end{aligned}                                                     \tag{1}
$$
For $R\ge1$ and real $\alpha>0$,
$$
 R^{2+2\alpha}L_R(\alpha)
    =\int_{M_R}\!\int_{K_{c,R}}\alpha |z-c|^{2\alpha-2}\,dm_z\,dm_c
    =\int_{M_R}\!\int_{K_{c,\sqrt R}}2\alpha |z|^{4\alpha-2}\,dm_z\,dm_c. \tag{2}
$$
The second equality uses the degree and Jacobian of $f_c$. At $R=1$ this gives $L_1(1/2)=L_1(1)$ exactly. Taking $\alpha\downarrow0$ first at any $R>1$ gives $m(M_R)/R^2$. The boundary of $M_R$ is null and the inner integral tends to one in the interior. At $R=1$ this still holds using [the joint result](swarm/exceptional/ZeroExceptional.lean) since almost every $c\in M$ has $c\in\operatorname{int}K_c$. The integrals have a uniform bound near these limits by integration on a fixed disk. For fixed $\alpha>0$, passage $R\downarrow1$ follows directly from decreasing sets.

We compute every coefficient of $L_R(\alpha)/d(\alpha)$ in $R^{-2}$ as a rational function of $\alpha$. Its negative integer poles measure how the inverse map changes when the mark moves. We also determine the whole odd part of the local overlap from the half integers. At $\alpha=0$ the rational functions give the original area series, so this alone does not give a finite area.

The endpoint results are (22), (24) and (25). They remove groups containing all the poles, with a summable error going to zero. Section 10 evaluates and cancels one whole Gamma contribution. The companion proof [ContactWindows](ContactWindows.md) gives ordinary convergence at $R=1$, uniformly on every compact real interval of nonnegative exponents. The [exact checks](check_mark_contact.py) reconstruct the rational rows from positive integer exponents, compare them with the finite formula at fractional exponents, and check the moving coefficients, pole weights and polynomial replacement through $j=10$. These checks concern the finite algebra.

## 1. The two exterior maps

Let $\Psi$ be the inverse exterior map for $M$, let $\Phi$ be its inverse and let $Z_c$ be the inverse dynamical Böttcher map, normalized at infinity by $Z_c(w)\sim w$. Set
$$
 \begin{aligned}
 C(s)&=s\Psi(1/s),\qquad V(s)=C(s)-sC'(s)=\Psi'(1/s),\\
 T_c(q)&=q(Z_c(1/q)-c),\\
 T_{\Psi(1/s)}(st)&=(1-t)\,G(s,t)^2,\qquad E(s)=G(s,1).
 \end{aligned}                                                       \tag{3}
$$
Use branches equal to one at the origin. These are the functions in [HighRows](HighRows.md#the-next-range-and-the-first-return-of-the-exterior-coefficients). For $|s|\le\rho<1$, $G$ is holomorphic and nonzero up to $|t|\le1+\delta_\rho$ with $\delta_\rho>0$ small. Indeed $Z_c$ is univalent for $|w|>\exp(g_c(c)/2)$, and $Z_c(\Phi(c))=c$, so the only zero before division is simple at $t=1$. The expansions extend across $s=0$ since
$$
 T_c(q)+qc=\sqrt{T_c(q^2)}.
$$
For instance the recursion from long finite truncations converges normally when $|s|$ is small and $|t|$ stays bounded, since $c=O(1/s)$ and the first term inside the square root is $1+O(s)$. At $s=0$ the quotient is one. In particular $E(s)^2=Z'_{\Psi(1/s)}(1/s)$, with the prime in the dynamic argument.

For $j\ge1$, $[s^j]G$ is a polynomial in $t$ of degree $2j-1$ with no constant term. Indeed the square-root recursion gives
$$
 (1-t)G(s,t)^2=\sqrt{1-st^2}\,G(s,st^2)-tC(s).
$$
The top power on the right at order $j$ is $-\kappa_j t^{2j}$ with $\kappa_j=4^{-j}\binom{2j}j/(2j-1)$, and division by $1-t$ and induction give the assertion.

## 2. Two area calculations

For a fixed $\alpha>0$ put
$$
 \begin{aligned}
 p_L(c)&=[q^L]T_c(q)^\alpha,\qquad F_j(t)=[s^j]V(s)G(s,t)^{2\alpha},\\
 A_{jL}&=[t^L](1-t)^\alpha F_j(t)=[s^j]V(s)s^L p_L(C(s)/s),\\
 J&=j-1,\qquad
 \Lambda_j(\alpha)=\sum_{L\ge0,\ L\ne J}\frac{1-L/\alpha}{L-J}A_{jL}^2 .
 \end{aligned}
$$
Here $p_L$ is polynomial of degree at most $L$ by the recursion for $T$. The Laurent expansion at infinity of $p_L(\Psi(w))\Psi'(w)$ is the derivative of a single-valued primitive. In particular $A_{L+1,L}=0$. For $R>1$ we have
$$
                  L_R(\alpha)=\sum_{j\ge0}R^{-2j}\Lambda_j(\alpha).    \tag{4}
$$

For $c$ in the interior of $M_R$, apply Green's formula on $\partial K_{c,R}$ to $(z-c)^\alpha$ using $\overline{(z-c)^\alpha}\,d(z-c)^\alpha$, a single-valued form. The small disk about $c$ contributes zero in the limit. The factor on the boundary is $w^\alpha T_c(1/w)^\alpha$, $|w|=R$. Its twisted Fourier modes are mutually orthogonal, so
$$
 \int_{K_{c,R}}\alpha|z-c|^{2\alpha-2}\,dm_z
       = R^{2\alpha}\sum_{L\ge0}(1-L/\alpha)R^{-2L}|p_L(c)|^2 .
$$
We may integrate because only finitely many coefficients have positive weights, the corresponding polynomials are bounded on $M_R$ and the result is nonnegative. Now ordinary Green's formula applied to the primitive of $p_L$ gives
$$
 \int_{M_R}|p_L(c)|^2dm_c
       =\sum_{j\ne L+1}\frac{A_{jL}^2}{L+1-j}R^{2(L+1-j)} .
$$
These identities give (4) with absolute convergence. Indeed choose $1/R<\rho<1$. By (3), Cauchy's bound in $s$ and convolution with the coefficients of $(1-t)^\alpha$ give
$$
                 |A_{jL}|\le C_{\rho,\alpha}\rho^{-j}(1+L)^{-1-\alpha}.
$$
This also justifies local holomorphic dependence on $\Re\alpha>0$ by replacing $\alpha$ in the bound by a positive lower bound for its real part on a compact set.

## 3. A finite primitive

For $j\ge1$ there is a polynomial $Q_j$ of degree $\le2j-2$ such that
$$
 \left[t(1-t)\frac{d}{dt}-J(1-t)-(\alpha+1)t\right]Q_j(t)=F_j(t).    \tag{5}
$$
In fact the operator sends $t^k$ to $(k-J)t^k-(k-J+\alpha+1)t^{k+1}$. Solve for the coefficients below $J$ upwards, and for those from $J$ onwards downwards. The only remaining compatibility condition is $[t^J](1-t)^\alpha F_j(t)=0$, which holds by §2. Equivalently,
$$
 W_j=(1-t)^{\alpha+1}Q_j,\qquad (t\partial_t-J)W_j=(1-t)^\alpha F_j.
$$
For $j=0$ the Laurent polynomial $Q_0=-1/((1+\alpha)t)$ works. Its pole pairs with no nonnegative mode. Let
$$
 H_j=F_j-\frac{t(1-t)}{\alpha}F'_j,\qquad
 c_n(\alpha)=(-1)^n\prod_{k=0}^{n-1}\frac{\alpha-k}{\alpha+k+1}
 \quad(n\ge0).
$$
Then
$$
 \boxed{\displaystyle
 h_j(\alpha):=\frac{\Lambda_j(\alpha)}{d(\alpha)}
   =-\sum_{k,i}[t^k]Q_j\,[t^i]H_j\, c_{|k+1-i|}(\alpha).}             \tag{6}
$$
Indeed the row is the Fourier pairing of $W_j$ with $(1-t\partial_t/\alpha)(1-t)^\alpha F_j=(1-t)^{\alpha-1}H_j$, since the unknown mode at $J$ has no partner. Start at $\alpha>1/2$. On the circle the product of the two powers with conjugation on the second equals $-t|1-t|^{2\alpha}$. The mean of $|1-t|^{2\alpha}$ is $d(\alpha)$ by beta integration. The Fourier coefficients divided by the mean are $c_{|n|}$ by integration by parts. This proves (6) and then continuation gives the other exponents. For example
$$
 h_0=\frac{1}{1+\alpha},\qquad
 h_1=\frac{\alpha(\alpha^2-\alpha-1)}{4(1+\alpha)^2}.
$$

The factor $1/\alpha$ in $H_j$ is removable since $F_j$ is constant in $t$ at zero. In (5) the inverse has at most simple poles at $-1,\ldots,-j$ and the $c_n$ have only simple poles. Away from the nonpositive integers, $|c_n|$ grows at most polynomially in $n$ locally uniformly, by the product. For any $1/R<\rho<1$, each coefficient of $F_j,H_j$ is bounded by a constant times $\rho^{-j}$ on compact sets in $\alpha$. In solving (5) consecutive propagation factors have modulus bounded by $1+O(1/d)$ at distance $d\ge1$ from $J$, away from the poles. Thus $Q_j$ costs at most a polynomial factor in $j$ there. Consequently
$$
                  L_R(\alpha)=d(\alpha)\sum_{j\ge0}R^{-2j}h_j(\alpha) \tag{7}
$$
continues meromorphically to the plane with termwise evaluation of Laurent coefficients on little circles about every pole. There is no assertion of uniformity as $R\downarrow1$.

At zero, $\Lambda_j(0)=(1-j)C_j^2$ where $C_j=[s^j]C$. For example one can take the limit in (7) at all $R>1$ and compare power series with the ordinary exterior area theorem. There is no extra scalar from setting $\alpha=0$ in the finite primitive.

## 4. Even and odd contact

Fix $R>1$. The exterior inverse for $M_R^u$ near $u=0$ is the holomorphic solution $P(w,u)$ of
$$
             Z_{P(w,u)}(w)-P(w,u)=u,\qquad P(w,0)=\Psi(w).
$$
For $|w|=R$ the derivative in the parameter on the left is $-E(1/w)^2/V(1/w)$, by differentiating $Z_{\Psi(w)}(w)=\Psi(w)$. It is nonzero. The same argument applies for $|w|\ge R$ with an ordinary Laurent series at infinity. The entire level is captured since by properness and continuity it lies in a small fixed collar of the old one for small $|u|$, and there the implicit solution gives the whole level. Properness is uniform at infinity because $c+u$ escapes there at a rate asymptotic to $\log|c|$. Consequently the new level is a smooth Jordan curve and $P$ is the normalized exterior map by the argument principle.

The Taylor expansion of $B_R$ at $r=0+$ is convergent. Its even part is
$$
  \frac{m(M_R)+\langle m(M_R^u)\rangle_{|u|=r}}{2},                    \tag{8}
$$
and
$$
 B_R(r)=m(M_R)-\frac{2R}{\pi}
           \left\langle|V(s)/E(s)|^2\right\rangle_{|s|=1/R}\,r
           +O_R(r^2).                                              \tag{9}
$$

To prove this, write the moving curve as a real analytic normal graph over the base curve. At base point $c=\Psi(w)$ with unit outward normal $n$, the normal height is
$$
       -\Re\left(\overline n\frac{V(1/w)}{E(1/w)^2}u\right)+O_R(|u|^2).
$$
Integrating the normal Jacobian from zero to the signed height gives a signed area density $D$ with the same first variation. For $u=re^{i\theta}$, $D/r$ is analytic and has exactly two simple zeros in $\theta$ for all small signed $r$. By compactness the analytic dependence of the zeros and of the integrals split at these zeros is uniform in the base point. The angular mean of $|D/r|$ is analytic and even in $r$, since $-r$ shifts $\theta$ by $\pi$. The symmetric difference therefore contributes only odd powers for $r>0$. This proves (8). The first loss is half the first symmetric difference. Its coefficient is $\pi^{-2}\int_{\partial M_R}|V/E^2|\,|dc|$, which gives (9).

Write $B_R(r)=\sum_{\nu\ge0}B_{R,\nu}r^\nu$ near zero. Integration in (1) yields
$$
    \operatorname{Res}_{\alpha=-\nu/2} L_R(\alpha)
                 =-\frac{\nu}{2}R^{\nu-2}B_{R,\nu}\qquad(\nu\ge1).    \tag{10}
$$
At $\alpha=-k-1/2$, $k\ge0$, we have
$$
 c_n(-k-1/2)=\prod_{i=1}^k\left(1-\frac{4n^2}{(2i-1)^2}\right),
$$
so (6), (7) and (10) give all the odd coefficients from derivatives at $t=1$ of order at most $2k$ of $Q_j,H_j$. In particular $Q_j(1)=-F_j(1)/(\alpha+1)$ and
$$
       h_j(-1/2)=2\left([s^j]V(s)/E(s)\right)^2.
$$
Since $\operatorname{Res}_{-1/2}d=1/(2\pi)$, this recovers (9) independently.

## 5. Every double pole is a marked area coefficient

Put
$$
 Q(s,v)=sP(1/s,v/s)=\sum q_{j\ell}s^jv^\ell,\qquad Q(s,0)=C(s).
$$
Here $Q(s,v)$ is a different function from the primitive polynomials $Q_j(t)$. Equivalently $T_{Q(s,v)/s}(s)=v$. Thus $Q(0,v)=1-v$ and $[s^j]Q(s,v)$ has degree at most $j$ in $v$ for $j\ge1$. Indeed
$$
 Q+v=\sqrt{\sqrt{1-s^3Q+\cdots}-sQ}
$$
where the successive powers of $s$ multiplying $Q$ are $2^k-1$, starting at $1$. For a term of total degree $j$ in $s$, each copy of $Q$ therefore has at least one extra $s$ to pay for its degree in $v$ at order zero. Only the powers of $-sQ(0,v)$ in the outer square root attain degree $j$. In particular $q_{jj}=(-1)^{j+1}\kappa_j$.

Normal convergence near $(0,0)$ follows by the implicit function theorem. For any $R>1$ small $u$ gives $P(w,u)=wQ(1/w,u/w)$ up to $|w|=R$ by continuation. Its exterior area is computed by the Laurent coefficients of $w^{-n}$ with $n\ge1$. On averaging in $u$, terms with different $\ell$ drop out, so (8) gives
$$
 B_{R,2\ell}=-\frac12\sum_{j\ge0}(j+\ell-1)q_{j\ell}^2
                          R^{-2(j+\ell-1)}\qquad(\ell\ge1).         \tag{11}
$$
Since $d(-\ell+\delta)=-\delta/(\ell\binom{2\ell}{\ell})+O(\delta^2)$, comparing (7), (10) and (11) proves
$$
 \boxed{\displaystyle [(\alpha+\ell)^{-2}]h_j(\alpha)=
     -\tfrac12\binom{2\ell}{\ell}(j+\ell-1)\ell^2 q_{j\ell}^2.}        \tag{12}
$$

There is a residue check that needs no moving level. For fixed $s$ near zero use $x=tC(s/t)$ in the inverse-function residue for $[v^\ell]Q$ at $x=C(s)$. Then $dx=V(s/t)\,dt$ and $T_{x/s}(s)=(1-t)G(s/t,t)^2$. Hence
$$
 \ell q_{j\ell}=\operatorname{Res}_{t=1}
     \frac{F_j(t)|_{\alpha=-\ell}}{t^j(1-t)^\ell}
   =[t^{j-1}]_\infty (1-t)^{-\ell}F_j(t)|_{\alpha=-\ell}.           \tag{13}
$$
The residue at zero vanishes by §2, a polynomial identity in $\alpha$ for each fixed coefficient. This identifies the signed entry of the Laurent matrix in (12).

## 6. The inverted variables and a sharp concentration limit

A difficulty with (12) is adding the contributions over $j$. In fact extracting a moving pole before summing can create an exponential divergence. We will remove all double poles simultaneously by keeping together terms that compensate one another. The argument below works at $R=1$ without first damping the high-degree pieces by $R^{-2j}$.

Use a second bidisk with variables $r,x$ and set
$$
 \begin{aligned}
 s&=rx^2,\qquad t=1/x,\qquad
 W(r,x)=(1-x)G(rx^2,1/x)^2,\\
 D&=2r\partial_r-x\partial_x,\qquad
 U_{jh}(\alpha)=[r^jx^h]V(s)W(r,x)^\alpha .
 \end{aligned}                                                       \tag{14}
$$
The use of $r$ here is independent of the real displacement in (1). In this bidisk $W$ is holomorphic, bounded and nonzero. In fact with $c=\Psi(1/s)$, $w=x/s$,
$$
             W=s(c-Z_c(w)),\qquad DW=x Z_c'(w),\qquad Ds=0.          \tag{15}
$$
Off the axes the range is $|s|^{-1/2}<|w|<|s|^{-1}$. This is inside the univalence domain of $Z_c$, and $w\ne\Phi(c)$. To check the axes and boundedness use
$$
             W=C(rx^2)-x\sqrt{1-r}\,G(rx^2,r).
$$
The second term is $sZ_c(w)$, bounded because $|Z_c(w)|\le C_*(|w|+\sqrt{|c|}+1)$ with an absolute constant. For this last bound, above a sufficiently large constant times $1+\sqrt{|c|}$ the orbit escapes at least as fast as repeated $u\mapsto u^2/2$ in modulus, giving $g_c(z)\ge\log(|z|/2)$. This also bounds $C$. On the axes $W(0,x)=1-x$, $W(r,0)=1$. Use the logarithm zero at the origin.

The precise limit is
$$
 \boxed{\displaystyle
  \lim_{\alpha\downarrow0}\sum_{j,h\ge0}
   \frac{(2j-h)^2 |U_{jh}(\alpha)|^2}{\alpha(j+1)(h+1)}
       =\frac12\sum_{j\ge0}\frac{V_j^2}{j+1},\qquad
   V_j=[s^j]V.}                                                      \tag{16}
$$
For every fixed $j$ its contribution tends to the term on the right with this $j$. Each individual pair $j,h$ contributes zero in the limit.

For the proof, Parseval identifies the sum with the squared norm of $D(VW^\alpha)$ on the bidisk divided by $\alpha$. The change $(r,x)\leftrightarrow(s,t)$ has complex Jacobian determinant $-1$. At fixed $s$, put $y=s(c-Z_c(1/(st)))=W$. The annulus $1<|t|<1/\sqrt{|s|}$ maps univalently to a domain $\mathcal U_s$ with a smooth boundary arc through zero at $t=1$. We have $t\partial_t y=xZ_c'(w)$ and therefore the sum equals
$$
 \int_{|s|<1}|V(s)|^2\int_{\mathcal U_s}
      \alpha |y|^{2\alpha-2}|t(y)|^2\,dm_y\,dm_s.                     \tag{17}
$$
For fixed $s\ne0$ the inner integral tends to $1/2$ by angular integration at the smooth boundary point. Away from that point the weight tends to zero in integral. It is bounded by $C/|s|$ for $0<\alpha\le1$ because $|t|^2\le1/|s|$ and $W$ is bounded. This is integrable against $|V|^2$, since $V$ is regular near zero and $\sum V_j^2/(j+1)<\infty$ by the area theorem. This proves the total limit.

At fixed $j$ put $K_j(x)=x^{2j}F_j(1/x)$. This is a polynomial with $K_j(x)=V_jx^{2j}+O_j(\alpha)$ coefficientwise. Its contribution is the disk integral divided by $\alpha(j+1)$ of the squared modulus of
$$
 (2j-x\partial_x)((1-x)^\alpha K_j)
       =(1-x)^\alpha(2j-x\partial_x)K_j+\alpha x(1-x)^{\alpha-1}K_j.
$$
The first summand costs $O_j(\alpha)$ after normalization and the second gives $V_j^2/(2(j+1))$ by the same half-disk argument. The cross term tends to zero by Cauchy–Schwarz. Each fixed coefficient of the expression is $O_{j,h}(\alpha)$.

Nonnegativity now gives
$$
      \lim_{\alpha\downarrow0}\frac1\alpha
                     \sum_{j\ge1}\sum_{0\le h\le j}|U_{jh}(\alpha)|^2=0. \tag{18}
$$
Indeed $(2j-h)^2\ge(j+1)(h+1)/4$ there. The total normalized mass for $j>N$ converges to the corresponding tail in (16). At the remaining finitely many pairs use the individual limit. This step would fail if the fixed-$j$ limits left any part of (16) unaccounted for.

## 7. Removing all double poles together

Let $J=j-1$, $j\ge1$, and $f_{jk}=[t^k]F_j$. For $1\le d\le j$ put
$$
           F_j^{(d)}(t)=\sum_{k\ge J+d} f_{jk} t^k,\qquad
           \sigma_j^2=\sum_{0\le h\le j}|U_{jh}(\alpha)|^2 .
$$
Uniformly for $0<\alpha\le1/4$ and all $d$ we have
$$
         \|(1-t)^\alpha F_j^{(d)}\|_{H^2}\le\sqrt{2}\,\sigma_j.           \tag{19}
$$
Indeed reversing the polynomial on the circle gives the norm of $A(x)P(x)$, where $A(x)=(1-x)^\alpha$ and $P$ is $K_j$ truncated through degree $j+1-d$. Since $\Re A^2\ge\cos(\pi\alpha)|A|^2$,
$$
 \cos(\pi\alpha)\|AP\|_2^2
 \le \Re\langle A^2P,P\rangle
 =\Re\langle A^2 K_j,P\rangle
 \le \sigma_j\,\|AP\|_2 .
$$
The equality holds by the support of $K_j-P$. In the last inequality $AK_j$ can first be truncated through degree $j+1-d\le j$ since all higher modes remain orthogonal to $P$ after multiplication by $A$.

For a polynomial $F$ supported at $k\ge j$ write
$$
  \mathcal N_j(F)^2=\sum_{L\ge j}\frac{L-\alpha}{\alpha (L-J)}
                    |[t^L](1-t)^\alpha F|^2 .
$$
By (19),
$$
      \mathcal N_j(F_j^{(d)})\le \sqrt{\frac2\alpha}
                           \sqrt{1+j/d}\,\sigma_j .                \tag{20}
$$
This would already allow deletion of a square starting at any $d\ge\epsilon j$. To reach the first mode $d=1$ without losing the endpoint estimate, modify the coefficients by polynomials in $\alpha$. Write $(z)_n=z(z+1)\cdots(z+n-1)$ and put
$$
 \begin{aligned}
   \rho_{jn}(\alpha)&=\frac1j
       \frac{(1+\alpha)_n}{n!}\frac{(1-\alpha)_{j-1-n}}{(j-1-n)!}
                     \qquad(0\le n<j),\\
   \widehat F_j&=\sum_{n=0}^{j-1}\rho_{jn}(\alpha) F_j^{(n+1)} .
 \end{aligned}                                                       \tag{21}
$$
These weights sum to one for every complex $\alpha$ by extracting degree $j-1$ in $(1-z)^{-1-\alpha}(1-z)^{-1+\alpha}$. At $\alpha=-\ell$ for a positive integer $\ell$ all weights with $n\ge\ell$ vanish. Consequently at this point the coefficients of $\widehat F_j$ and $F_j$ agree for all $k\ge J+\ell$.

Let $\widehat h_j$ be (6) with input $\widehat F_j$. The compatibility condition holds since this input starts above $J$. Then
$$
 \boxed{\begin{gathered}
            h_j-\widehat h_j\ \text{has at most simple poles},\\
            \lim_{\alpha\downarrow0}\sum_{j\ge1}
                            |\widehat h_j(\alpha)|=0 .
 \end{gathered}}                                                    \tag{22}
$$
In particular no truncation, summation order or bounded choice of multipliers on the **grouped** terms $\widehat h_j$ can give a nonzero contribution in this limit.

Here is the analytic estimate. For $0<\alpha\le1/4$ the weights $\rho_{jn}$ are positive. The products defining them give
$$
            \rho_{jn}\le\frac Cj
                         \left(\frac{n+1}{j-n}\right)^\alpha
$$
by summing the logarithmic inequalities $\log(1\pm\alpha/k)\le\pm\alpha/k$. Hence $\sum_{n=0}^{j-1}\rho_{jn}\sqrt{1+j/(n+1)}$ is bounded absolutely, by splitting at $j/2$. On the lower range use $\rho_{jn}\ll1/j$, and on the upper range use the sum of the weights. By Minkowski in (20),
$$
         d(\alpha)|\widehat h_j(\alpha)|
            =\mathcal N_j(\widehat F_j)^2\le C\sigma_j^2/\alpha .
$$
Now apply (18). The estimate (17) proves absolute convergence for each $0<\alpha\le1/4$ as well.

To see the assertion on poles directly, use (5)–(6) for any polynomial input $F$ with coefficients polynomial in $\alpha$, the same degree bound and the omitted-index condition. At $\alpha=-\ell$, $\ell\ge1$, write
$$
  A(t)=(1-t)^{-\ell}F(-\ell,t),\qquad
  \eta=[t^J]_\infty A(t).
$$
The residue of the primitive polynomial is $\eta t^J(1-t)^{\ell-1}$. Indeed the homogeneous equation first gives this form with an undetermined scalar. The constant term in $\alpha+\ell$ of $t^{-J}(1-t)^{\alpha+1}Q$ is a rational function plus that scalar times $\log(1-t)$. Its derivative is $t^{-J-1}A$, and the residue at one is $\eta$ by the omitted-index condition.

For a Laurent polynomial $Z$, the residue of the normalized pairing $\sum_n [t^n]Z\,c_{|n|}$ at $-\ell$ equals
$$
  -\frac{\ell}2\binom{2\ell}{\ell}
    (\operatorname{CT}_0+\operatorname{CT}_\infty)
             \left((1-t)^{-\ell}(1-1/t)^{-\ell}Z(t)\right).
$$
This follows on each monomial from the product in §3, since the rational weight is $(-1)^\ell t^\ell/(1-t)^{2\ell}$. In (6) take $Z=-t^{-1}H(t)Q(1/t)$, replacing $Q$ by its residue and $H$ by its value. Including the rational weight, this simplifies to
$$
                    \eta\,t^{-J}(1+t\partial_t/\ell)A(t).
$$
The constant term at zero vanishes. The one at infinity is $(1+J/\ell)\eta^2$. Thus the double coefficient is $-\binom{2\ell}{\ell}(J+\ell)\eta^2/2$, as in (12)–(13). Only $k\ge J+\ell$ can enter $\eta$. The agreement following (21) now proves (22).

## 8. Removing every pole and all nonzero frequencies outside a thin band

Here is a second removal, with no need to compute any principal part. Use the original variables of §2. Write
$$
 \begin{aligned}
 e_{jL}(\alpha)&=\frac{L}{\alpha(j+1)} A_{jL}^2,\quad L\ge1,\qquad
 e_j(\alpha)=\sum_{L\ge1}e_{jL}(\alpha),\\
 z_{jL}(\alpha)&=\frac{\alpha-L}{\alpha(L+1-j)}A_{jL}^2,\quad
 z_{L+1,L}=0.
 \end{aligned}
$$
In particular $z_{j0}=(1-j)C_j^2$, independent of $\alpha$. For $0<\alpha<1$,
$$
    \sum_j e_j(\alpha)<\infty,\qquad
    e_j(\alpha)\longrightarrow\frac{V_j^2}{2(j+1)}
         \quad\text{in }\ell^1_j\quad(\alpha\downarrow0).           \tag{23}
$$
Each individual $e_{jL}$ tends to zero.

In fact put $Y_s(t)=T_{\Psi(1/s)}(st)=(1-t)G(s,t)^2$. The exterior map $uY_s(1/u)$ is normalized and univalent on a neighborhood of $|u|\ge1$ and has a simple zero at one. Green's formula on radii decreasing to one, as in §2, gives
$$
  \sum_{L\ge1}(L/\alpha-1)|[t^L]Y_s^\alpha|^2\le1,\qquad
  \frac1\alpha\int_{\mathbb D}|(Y_s^\alpha)'(t)|^2dm_t
           \le\frac1{1-\alpha}.
$$
For fixed $|s|<1$ the second expression tends to $1/2$ by the half-disk calculation in §6. Multiply by $|V(s)|^2$ and integrate over the disk. Parseval gives $\sum_j e_j$, so the total converges to the sum on the right in (23). For a fixed $j$, apply the same calculation to $(1-t)^\alpha F_j(t)$ divided in norm by $\sqrt{\alpha(j+1)}$. Here $F_j(t)=V_j+O_j(\alpha)$ coefficientwise. This proves (23) by positivity. At fixed $j,L$ with $L\ge1$ one has $A_{jL}=O_{jL}(\alpha)$.

Fix $0<\delta\le1/2$. Keep the origin term and the indicated finite band in each row:
$$
 N_j(\alpha)=z_{j0}
       +\sum_{\substack{L\ge1\\0<|L+1-j|<\delta(j+1)}} z_{jL}(\alpha).
$$
Then $\sum_j|\Lambda_j-N_j|$ is finite and tends to zero at $\alpha\downarrow0$. Indeed, even the sum of the absolute values of the discarded terms has this property. Use
$$
              |z_{jL}|\le \frac{j+1}{|L+1-j|}e_{jL}.
$$
On the discarded range the factor is at most $1/\delta$. For fixed $j$ it tends to zero as $L\to\infty$, so (23) and escape at each fixed $j$ give the assertion.

For the normalized function $h_j$, set
$$
      g_j(\alpha)=(2\alpha+1)
          \sum_{k=0}^j(-1)^k\binom\alpha k\int_0^1(1-x+x^2)^k\,dx .
$$
The new terms $g_jN_j$ are polynomials over $\mathbb Q$ of degree $O(j+1)$. This follows from the binomial expansion of $p_L$ and its divisibility by $\alpha$ for $L\ge1$. We obtain
$$
 \boxed{\displaystyle
     \sum_{j\ge0}|h_j-g_jN_j|<\infty,\qquad
     \lim_{\alpha\downarrow0}\sum_{j\ge0}|h_j-g_jN_j|=0.}             \tag{24}
$$
The difference carries **every** principal part of $h_j$, including the simple ones. It includes regular terms too. The assertion does not concern summing the bare principal parts.

Indeed the infinite expansion for $g_j$ equals
$$
          (2\alpha+1)\int_0^1 (x-x^2)^\alpha\,dx=1/d(\alpha).
$$
For $0<\alpha<1$, $k\ge1$, $|\binom{\alpha}k|\le\alpha/k$, and the integral in the sum is bounded by $4/k$ using reflection and $x-x^2\ge x/2$ on the first half. Hence $|g_j-1/d|\le C\alpha/(j+1)$. The total error on $L=0$ is $O(\alpha)$ by the area theorem. At $L\ge1$ the error is bounded by $C\alpha e_{jL}$ even when $|L+1-j|=1$. This gives (24).

One may use a single sequence $\delta_j\downarrow0$ instead of $\delta$. To see this, extend $e_j$ by its limit in (23). The resulting map into $\ell^1$ is continuous on each $[0,b]$ with $b<1$. Away from zero, use the disk integral bound above for the total, continuity of the individual rows from the fixed polynomial expression, and positivity. Choose $b_p\uparrow1$ and strictly increasing $J_p\ge p^2$ with
$$
          \sup_{0\le\alpha\le b_p}\sum_{j\ge J_p}e_j(\alpha)\le2^{-p}.
$$
Take $1/\delta_j=2+\#\{p:J_p\le j\}$. The weighted sequence $e_j/\delta_j$ has uniformly small tails on compact subintervals of $[0,1)$ by summing the estimates over $p$. The same argument gives (24) with band width $o(j)$. No explicit rate is claimed.

## 9. The remaining band cancels on every smooth geometric partition

There is also a signed estimate that keeps all $L>0$. Fix $K>0$ and let $\lambda_j$ be any finitely supported complex sequence with
$$
     |\lambda_j|\le1,\qquad
     |\lambda_{j+1}-\lambda_j|\le K/(j+1).
$$
Uniformly over all such sequences,
$$
 \lim_{\alpha\downarrow0}
  \left|\sum_{j\ge0}\lambda_j
       \left(h_j(\alpha)-(1-j)C_j^2\right)\right|=0.                  \tag{25}
$$
The same conclusion holds with $g_jN_j$ in place of $h_j$.

For fixed $L$, the calculation of §2 gives
$$
      \sum_{j\ge0} z_{jL}=(1-L/\alpha)\int_M |p_L|^2 dm .
$$
To pass to $R=1$, there are only finitely many positive powers of the primitive. The remaining energies increase to a finite limit since the signed area is nonnegative. For $L\ge1$ these column totals are nonpositive, and
$$
       \sum_{L\ge1}\left|\sum_{j\ge0}z_{jL}\right|=a-L_1(\alpha)
                       \longrightarrow0 .                           \tag{26}
$$
Indeed for almost every $c\in M$ the critical value is in the interior of $K_c$. Apply the first Green calculation in §2 on circles decreasing to one and use monotone convergence of the terms with $L\ge1$. Now use (2) and then dominated convergence on $M$ at $\alpha=0$.

Transfer the multiplier to the columns. The absolute error on $L\ge1$ is bounded by
$$
           \sum_{j,L:\,L\ge1,\ L+1\ne j}
            \frac{(j+1)|\lambda_j-\lambda_{L+1}|}{|L+1-j|}e_{jL}.
$$
The factor is at most $\max(4,2K)$ by splitting at distance $(j+1)/2$. At fixed $j$ it tends to zero uniformly as $L\to\infty$. This gives (25) using (23), (26), $d(\alpha)\to1$ and the summability of the origin terms. The polynomial assertion follows from (24).

For example, take any smooth dyadic partition $\chi_p(j+1)$ with bounded overlap, supported where $j+1$ is comparable to $2^p$ with derivative $O(2^{-p})$. By giving each block a phase and applying (25) to finite collections, we obtain
$$
   \lim_{\alpha\downarrow0}\sum_p
         \left|\sum_j \chi_p(j+1)\big(g_j(\alpha)N_j(\alpha)
                                 -(1-j)C_j^2\big)\right|=0.
$$
This is cancellation after grouping. It does not prove absolute convergence with two free indices near $L+1=j$.

## 10. A Gamma value and its compensating terms

Here is an example where individually continuing poles gives a seemingly useful constant. We take the **negative** of $h_j$ so the double coefficient is positive. At $\ell=j$, (12) gives
$$
 D_j=-[(\alpha+j)^{-2}]h_j(\alpha)
      =\frac{4^j p_j^3 j^2}{2(2j-1)},\qquad
          p_j=4^{-j}\binom{2j}j .
$$
In this section $p_j$ is a number, unrelated to the polynomial in §2. Its contribution to $-h_j(0)$ from just that double term is $D_j/j^2$. For
$$
     S(X)=\sum_{j\ge1}\frac{D_j}{j^2}X^j
$$
the radius of convergence is $1/4$, so the endpoint below refers to lateral continuation:
$$
 \boxed{\displaystyle
 \Re S(1\pm i0)=\frac12-\frac{\Gamma(1/3)^2}{12\pi\Gamma(5/6)^2}
              -\frac{6\Gamma(2/3)^2}{\pi\Gamma(1/6)^2}.}            \tag{27}
$$
We first compute the constant, then identify explicit terms that cancel it.

### Evaluation

Use $z=4X$, $\theta=z\partial_z$ and
$$
 f={}_2F_1(1/4,1/4;1;z),\quad y={}_3F_2(-1/2,1/2,1/2;1,1;z).
$$
Comparison of coefficients gives $S=(1-y)/2$. Moreover
$$
 (1-2\theta)y=f^2,\qquad
 y=\tfrac12\left(f^2+(1-z)(f+4\theta f)^2\right).
$$
In fact $(1-2\theta)y$ has coefficients $p_j^3$. These are uniquely specified by the constant one and the equation $\theta^3 H=z(\theta+1/2)^3H$. Differentiating $f^2$ with $\theta^2 f=z(\theta+1/4)^2 f$ gives this equation. Apply $1-2\theta$ to the second displayed expression for $y$ and use the same equation for $f$ to get $f^2$ again.

Put $v=(1-\sqrt{1-z})/2$. Write $K,E$ for the elliptic integrals with parameter $v$, given by integrating $1$ and $1-vt$ against $dt/(2\sqrt{t(1-t)(1-vt)})$ on $[0,1]$. Substitution $z=4v(1-v)$ in the equation for $f$ gives $f=2K/\pi$ by the equation at zero and the constant term. Differentiation under the integral and integration of the derivative of $\sqrt{t(1-t)/(1-vt)}$ give
$$
      2v(1-v)K'=E-(1-v)K,\qquad
      (1-2v)(f+4\theta f)=2(2E-K)/\pi .
$$
Following the upper side to $z=4$ gives $v=e^{i\pi/3}$ and
$$
              S(1+i0)=\frac12-\frac{K^2+(2E-K)^2}{\pi^2}.
$$

At this point the cubic has roots $0,1,\bar v$ with centroid $b=(1+\bar v)/3=3^{-1/2}e^{-i\pi/6}$, so
$$
      t(1-t)(1-vt)=v((t-b)^3+b^3).
$$
Deform the Euler segment to $0,b,1$. No zeros occur in the open triangle and the endpoints are integrable. The square root at $b$ is $\sqrt{vb^3}=3^{-3/4}e^{-i\pi/12}$ by the three principal factors. On either radial leg from $b$ to a vertex, with fractional distance $u$, the denominator has square-root factor $\sqrt{vb^3}\sqrt{1-u^3}$. Let $I_k=\mathrm B((k+1)/3,1/2)/3$, $k=0,1$. The oriented leg integrals give
$$
 K=\frac{I_0}{2\sqrt{vb^3}},\qquad
 2E-K=\frac{-iI_0/\sqrt3+(1-i/\sqrt3)I_1}{2\sqrt{vb^3}}.
$$
The mixed term in the sum of squares is purely imaginary. Its real part drops out and the real part of the sum is $\mathrm B(1/3,1/2)^2/12+\mathrm B(2/3,1/2)^2/6$. The beta identity and conjugation now prove (27).

### Cancellation inside the highest power

By §1, the highest monomial of $F_j$ is $\alpha\kappa_j t^{2j-1}$. It alone supplies the full double coefficient $D_j$ when inserted in the quadratic functional $-h_j$, since only that monomial enters (13) at $\ell=j$. Write its full output as $T_j(\alpha)$. For $q_n=[t^n](1-t)^\alpha$,
$$
      T_j(\alpha)=\alpha\kappa_j^2\left(1+
           (j-1-\alpha)\frac{\sum_{n\ge0} q_n^2/(n+j)}{d(\alpha)}\right).
$$
Indeed $L=n+2j-1$ and $(L-\alpha)/(L-J)=1+(j-1-\alpha)/(n+j)$. Moreover $\sum q_n^2=d(\alpha)$ by Parseval. Hence
$$
      0\le\sum_{j\ge1}T_j(\alpha)
        \le 2\alpha\sum_{j\ge1}\kappa_j^2=2\alpha(4/\pi-1)
                       \qquad(0<\alpha\le1).
$$
The last equality is Parseval for $\sqrt{1-t}$.

The remainder within these same outputs has coefficients $T_j(\alpha)-D_j/(\alpha+j)^2$. To continue it, let
$$
       (I_\alpha S)(X)=\int_0^1 v^{\alpha-1}S(vX)\,dv .
$$
Then the double-pole series at nonzero $\alpha$ is $(1-\alpha I_\alpha)^2S$, by its convergent germ. The lateral values of $I_\alpha S$ and $I_\alpha^2 S$ stay bounded near $\alpha=0$. Indeed $S(vX)=O(v)$ near zero, the squared integral adds only a factor $-\log v$, and the continued expression in $K,E$ is bounded up to and through $X=1/4$ on each side. In the disk along either side of the cut the remainder is the difference of the absolutely convergent $T_j$ series and this continued expression. Its limiting real part at $X=1$ as $\alpha\downarrow0$ is therefore exactly the negative of (27).

## 11. What survives

At positive exponents the identity $L_1(1)=L_1(1/2)$ of §1 does not fix the scale. In §2, the coefficients $p_{2L}$ at exponent one are exactly the $p_L$ at exponent $1/2$, since $T_c(q)=\sqrt{T_c(q^2)}-cq$. The only extra odd index is $L=1$ at exponent one, with weight zero. Thus the equality holds separately on each fiber. As a test, for the map $z\mapsto z^2$ with marked point $c$ the parameter and dynamic sets at level one are both unit disks and $G=V=1$. Equations (4) and (6) then give the disk overlap through $h_0=1/(1+\alpha)$ with no other rows. Here the two moments are $8/(3\pi)$ and $1$. Thus the fiber identity really does exclude this disk test. It follows from the specific critical recurrence, but the reindexing shows why it leaves the scale free. For example, integrating the true fibers only over $|c|\le1/4$ preserves the equality of the two moments, while the zero-exponent limit on that disk is $1/16$ by trapping in $|z|\le1/2$. This tests the fiber equality only. For the whole set $C_2=1/8$ already gives $a\le63/64$.

The removals in §§7–9 account for contributions from infinitely many coefficients, including the poles in (12). At zero the term $z_{j0}$ in each remaining row is exactly $(1-j)C_j^2$. These terms sum to the original $a$ by the area theorem. Thus the method identifies which cancellations are genuine but supplies no independent value for $a$. Nothing here excludes a different finite expression.
